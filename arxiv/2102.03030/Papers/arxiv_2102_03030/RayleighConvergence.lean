module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rudolf Frühwirth, Roman Malina, and Winfried Mitaroff, "A new discrete distribution arising from a
generalised random game and its asymptotic properties", arXiv:2102.03030 (v2),
https://arxiv.org/abs/2102.03030, DOI: 10.9734/AJPAS/2021/v11i330267. Original paper copyright (c)
2021 R. Frühwirth, R. Malina and W. Mitaroff, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, also carrying article notice CC BY 2.0
http://creativecommons.org/licenses/by/2.0), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Probability.Distributions.Rayleigh
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2102_03030.ExpectedGain
public import Papers.arxiv_2102_03030.Unimodality

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Moments.Variance

/-!
# Variance of the Mlynar Gain and Weak Convergence to the Rayleigh Distribution

This module formalizes Section 5 of Fruehwirth, Malina, and Mitaroff (`arXiv:2102.03030v2`):
the closed-form second moment `E[G_n^2] = 2 * n - E[G_n]` and variance
`Var[G_n] = 2 * n - E[G_n] - E[G_n]^2` of the Mlynar gain, the two-term asymptotic expansion
`v(n) = Var[H_n] = 2 - pi / 2 - sqrt(pi / (18 * n)) + O(1 / n)` and limit `v(n) -> 2 - pi / 2`
for the scaled gain `H_n = G_n / sqrt n`, the logarithmic survival convergence
`L(floor(x * sqrt n)) -> -x^2 / 2`, pointwise convergence of the scaled cumulative distribution
function `Q_n(x)` to the unit-scale Rayleigh cumulative distribution function `R(x)`, and weak
convergence in distribution of `H_n` to `ProbabilityTheory.rayleighProbabilityMeasure 1`.

## Main declarations

* `Papers.arxiv_2102_03030.mlynarSecondMoment`,
  `Papers.arxiv_2102_03030.sum_sq_mul_mlynarPMFReal_eq_sum_odd_mul_tailProb`,
  `Papers.arxiv_2102_03030.sum_mul_mlynarTailProb`,
  `Papers.arxiv_2102_03030.mlynarSecondMoment_eq_two_mul_sub`,
  `Papers.arxiv_2102_03030.mlynarVariance`,
  `Papers.arxiv_2102_03030.mlynarVariance_eq_variance`,
  `Papers.arxiv_2102_03030.mlynarVariance_eq`: second moment and variance of `G_n`
  (Proposition 5.1, Eq. ``).
* `Papers.arxiv_2102_03030.mlynarScaledVariance`,
  `Papers.arxiv_2102_03030.mlynarScaledVariance_eq_variance`,
  `Papers.arxiv_2102_03030.mlynarScaledVariance_eq_variance_hyperDieStopTime`,
  `Papers.arxiv_2102_03030.isBigO_mlynarScaledVariance_sub`,
  `Papers.arxiv_2102_03030.tendsto_mlynarScaledVariance`,
  `Papers.arxiv_2102_03030.tendsto_variance_scaled_hyperDieStopTime`,
  `Papers.arxiv_2102_03030.isEquivalent_mlynarScaledVariance`,
  `Papers.arxiv_2102_03030.isEquivalent_mlynarScaledVariance_sub_limit`,
  `Papers.arxiv_2102_03030.tendsto_canonical_variance_scaled_hyperDieStopTime`: scaled variance
  `v(n) = Var[H_n]`, subleading asymptotic `-sqrt(pi / (18 * n))`, and limit `2 - pi / 2`
  (Proposition 5.2, Eq. 5.4).
* `Papers.arxiv_2102_03030.mlynarScaledCDF`,
  `Papers.arxiv_2102_03030.mlynarScaledCDF_eq_mlynarCDF`,
  `Papers.arxiv_2102_03030.mlynarScaledCDF_eq_one_sub_factorial`,
  `Papers.arxiv_2102_03030.mlynarScaledCDF_eq_probReal_hyperDieStopTime`,
  `Papers.arxiv_2102_03030.mlynarLogSurvival`,
  `Papers.arxiv_2102_03030.tendsto_mlynarLogSurvival_floor_sqrt`,
  `Papers.arxiv_2102_03030.tendsto_mlynarLogSurvival_floor_sqrt_of_nonneg`,
  `Papers.arxiv_2102_03030.tendsto_mlynarScaledCDF_of_nonneg`,
  `Papers.arxiv_2102_03030.tendsto_mlynarScaledCDF`: scaled CDF `Q_n(x) = P_n(x * sqrt n)`,
  logarithmic survival `L`, and pointwise convergence to the unit-scale Rayleigh CDF
  (Proposition 5.3, Eqs. ``–``).
* `Papers.arxiv_2102_03030.mlynarScaledProbabilityMeasure`,
  `Papers.arxiv_2102_03030.tendsto_integral_mlynarScaledMeasure`,
  `Papers.arxiv_2102_03030.tendsto_mlynarScaledProbabilityMeasure`,
  `Papers.arxiv_2102_03030.tendsto_law_scaled_hyperDieStopTime`,
  `Papers.arxiv_2102_03030.tendsto_canonical_scaledHyperDieLaw`,
  `Papers.arxiv_2102_03030.tendsto_mlynarScaledExpectation_rayleigh`,
  `Papers.arxiv_2102_03030.tendsto_mlynarScaledVariance_rayleigh`: weak convergence in
  `ProbabilityMeasure ℝ` of the scaled Mlynar gain to the unit-scale Rayleigh law and moment
  convergence to the Rayleigh mean and variance (Proposition 5.3).

## Source correspondence

From `arXiv:2102.03030v2` (`FMM_AJPS_Final.tex`):
* Section 5 (``), Proposition 5.1, Eq. `` and Eqs. (5.2)–(5.3):
  `mlynarSecondMoment`, `sum_sq_mul_mlynarPMFReal_eq_sum_odd_mul_tailProb`,
  `mul_mlynarTailProb_eq_mul_mlynarPMFReal`, `sum_mul_mlynarTailProb`,
  `mlynarSecondMoment_eq_two_mul_sub`, `mlynarVariance`, `mlynarVariance_eq_variance`,
  `mlynarVariance_eq_variance_hyperDieStopTime`, `mlynarVariance_eq`.
* Section 5 (``), Proposition 5.2, Eq. (5.4): `mlynarScaledVariance`,
  `mlynarScaledVariance_eq_variance`, `mlynarScaledVariance_eq_variance_hyperDieStopTime`,
  `mlynarScaledVariance_eq`, `isBigO_mlynarScaledVariance_sub`, `tendsto_mlynarScaledVariance`,
  `tendsto_variance_scaled_hyperDieStopTime`, `isEquivalent_mlynarScaledVariance`,
  `isEquivalent_mlynarScaledVariance_sub_limit`,
  `tendsto_canonical_variance_scaled_hyperDieStopTime`.
* Section 5 (``), Proposition 5.3,
  Eqs. ``–``:
  `mlynarScaledCDF`, `mlynarScaledCDF_eq_mlynarCDF`, `mlynarScaledCDF_eq_one_sub_factorial`,
  `mlynarScaledCDF_eq_probReal_hyperDieStopTime`, `mlynarLogSurvival`,
  `mlynarCDF_natCast_eq_one_sub_exp`, `tendsto_mlynarLogSurvival_floor_sqrt`,
  `tendsto_mlynarLogSurvival_floor_sqrt_of_nonneg`, `tendsto_mlynarScaledCDF_of_nonneg`,
  `tendsto_mlynarScaledCDF`, `mlynarScaledProbabilityMeasure`,
  `tendsto_integral_mlynarScaledMeasure`, `tendsto_mlynarScaledProbabilityMeasure`,
  `tendsto_law_scaled_hyperDieStopTime`, `tendsto_canonical_scaledHyperDieLaw`,
  `tendsto_mlynarScaledExpectation_rayleigh`, `tendsto_mlynarScaledVariance_rayleigh`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_03030

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction Real Topology

/-! ### Part 1: Second moment `E[G_n^2]` and variance `Var[G_n]` (Proposition 5.1) -/

/-- Second moment `E[G_n^2] = sum_{k=1}^n k^2 * p_{k,n}` of the Mlynar distribution with parameter
`n`. -/
def mlynarSecondMoment (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * mlynarPMFReal n k

/-- Unfolding identity for `mlynarSecondMoment`. -/
theorem mlynarSecondMoment_def (n : ℕ) :
    mlynarSecondMoment n = ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * mlynarPMFReal n k := by
  rfl

/-- Exact evaluation `mlynarSecondMoment 0 = 0`. -/
@[simp, grind =]
theorem mlynarSecondMoment_zero : mlynarSecondMoment 0 = 0 := by
  simp [mlynarSecondMoment_def]

/-- Exact evaluation `mlynarSecondMoment 1 = 1`. -/
@[simp, grind =]
theorem mlynarSecondMoment_one : mlynarSecondMoment 1 = 1 := by
  simp [mlynarSecondMoment_def, mlynarPMFReal_one le_rfl]

/-- Nonnegativity of the second Mlynar moment for every `n : ℕ`. -/
theorem mlynarSecondMoment_nonneg (n : ℕ) : 0 ≤ mlynarSecondMoment n := by
  rw [mlynarSecondMoment_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (mlynarPMFReal_nonneg n k)

/-- For `n ≥ 1`, `mlynarSecondMoment n` equals the Bochner integral
`∫ x, x ^ 2 ∂mlynarRealMeasure n`. -/
theorem mlynarSecondMoment_eq_integral {n : ℕ} (hn : 1 ≤ n) :
    mlynarSecondMoment n = ∫ x, x ^ 2 ∂mlynarRealMeasure n := by
  rw [integral_mlynarRealMeasure hn (fun x ↦ x ^ 2), mlynarSecondMoment_def]

/-- For `n ≥ 1`, `mlynarSecondMoment n` equals `∫ ω, (hyperDieStopTime n X ω : ℝ) ^ 2 ∂P` for any
sequence of independent uniform throws on `{1, ..., n}`. -/
theorem mlynarSecondMoment_eq_integral_hyperDieStopTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {X : ℕ → Ω → ℕ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hunif : ∀ k ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, P.real {ω | X k ω = j} = 1 / (n : ℝ)) :
    mlynarSecondMoment n = ∫ ω, (hyperDieStopTime n X ω : ℝ) ^ 2 ∂P := by
  have hlaw := hasLaw_natCast_hyperDieStopTime hn hmeas hindep hunif
  rw [mlynarSecondMoment_eq_integral hn,
    ← hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2)
      (Measurable.pow_const measurable_id 2).aestronglyMeasurable]
  rfl

private lemma sum_Icc_two_mul_sub_one (i : ℕ) :
    ∑ k ∈ Finset.Icc 1 i, (2 * (k : ℝ) - 1) = (i : ℝ) ^ 2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos i), ih]
    push_cast
    ring

/-- Odd-integer Abel summation identity (Eq. 5.2):
`sum_{k=1}^n k^2 * p_{k,n} = sum_{k=1}^n (2 * k - 1) * P_{k,n}`. -/
theorem sum_sq_mul_mlynarPMFReal_eq_sum_odd_mul_tailProb (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * mlynarPMFReal n k =
      ∑ k ∈ Finset.Icc 1 n, (2 * (k : ℝ) - 1) * mlynarTailProb n k := by
  have hrewrite :
      ∑ k ∈ Finset.Icc 1 n, (2 * (k : ℝ) - 1) * mlynarTailProb n k =
        ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 n,
          (if k ≤ i then (2 * (k : ℝ) - 1) * mlynarPMFReal n i else 0) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [mlynarTailProb_def, Finset.mul_sum, ← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_Icc, Finset.mem_filter]
    omega
  rw [hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [← Finset.sum_filter, ← Finset.sum_mul]
  have hfilt : (Finset.Icc 1 n).filter (fun k ↦ k ≤ i) = Finset.Icc 1 i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilt, sum_Icc_two_mul_sub_one]

/-- Exact relation `k * P_{k,n} = n * p_{k,n}` for `1 ≤ k ≤ n`. -/
theorem mul_mlynarTailProb_eq_mul_mlynarPMFReal {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (k : ℝ) * mlynarTailProb n k = (n : ℝ) * mlynarPMFReal n k := by
  rw [mlynarTailProb_eq_factorial hk1 hkn, mlynarPMFReal_of_mem_Icc hk1 hkn]
  have hk_eq : k = (k - 1) + 1 := by omega
  have hpow : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
    conv_lhs => rw [hk_eq, pow_succ]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [hpow]
  field_simp

/-- Tail-weighted sum identity `sum_{k=1}^n k * P_{k,n} = n` for `n ≥ 1` (Eq. 5.3). -/
theorem sum_mul_mlynarTailProb {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * mlynarTailProb n k = (n : ℝ) := by
  calc
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * mlynarTailProb n k
        = ∑ k ∈ Finset.Icc 1 n, (n : ℝ) * mlynarPMFReal n k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          exact mul_mlynarTailProb_eq_mul_mlynarPMFReal hk.1 hk.2
    _ = (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, mlynarPMFReal n k := (Finset.mul_sum _ _ _).symm
    _ = (n : ℝ) := by rw [sum_mlynarPMFReal hn, mul_one]

/-- Closed-form second moment `E[G_n^2] = 2 * n - E[G_n]` for `n ≥ 1` (Eq. 5.3). -/
theorem mlynarSecondMoment_eq_two_mul_sub {n : ℕ} (hn : 1 ≤ n) :
    mlynarSecondMoment n = 2 * (n : ℝ) - mlynarExpectation n := by
  rw [mlynarSecondMoment_def, sum_sq_mul_mlynarPMFReal_eq_sum_odd_mul_tailProb]
  have hsplit :
      ∑ k ∈ Finset.Icc 1 n, (2 * (k : ℝ) - 1) * mlynarTailProb n k =
        2 * (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * mlynarTailProb n k) -
          ∑ k ∈ Finset.Icc 1 n, mlynarTailProb n k := by
    calc
      ∑ k ∈ Finset.Icc 1 n, (2 * (k : ℝ) - 1) * mlynarTailProb n k
          = ∑ k ∈ Finset.Icc 1 n,
              (2 * ((k : ℝ) * mlynarTailProb n k) - mlynarTailProb n k) := by
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (∑ k ∈ Finset.Icc 1 n, 2 * ((k : ℝ) * mlynarTailProb n k)) -
            ∑ k ∈ Finset.Icc 1 n, mlynarTailProb n k :=
          Finset.sum_sub_distrib
            (f := fun k : ℕ ↦ 2 * ((k : ℝ) * mlynarTailProb n k))
            (g := fun k : ℕ ↦ mlynarTailProb n k)
      _ = 2 * (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * mlynarTailProb n k) -
            ∑ k ∈ Finset.Icc 1 n, mlynarTailProb n k := by rw [← Finset.mul_sum]
  rw [hsplit, sum_mul_mlynarTailProb hn, ← mlynarExpectation_eq_sum_tailProb]

/-- Variance `Var[G_n] = E[G_n^2] - E[G_n]^2` of the Mlynar distribution with parameter `n`. -/
def mlynarVariance (n : ℕ) : ℝ :=
  mlynarSecondMoment n - (mlynarExpectation n) ^ 2

/-- Unfolding identity for `mlynarVariance`. -/
theorem mlynarVariance_def (n : ℕ) :
    mlynarVariance n = mlynarSecondMoment n - (mlynarExpectation n) ^ 2 := by
  rfl

/-- Exact evaluation `mlynarVariance 0 = 0`. -/
@[simp, grind =]
theorem mlynarVariance_zero : mlynarVariance 0 = 0 := by
  simp [mlynarVariance_def]

/-- Exact evaluation `mlynarVariance 1 = 0`. -/
@[simp, grind =]
theorem mlynarVariance_one : mlynarVariance 1 = 0 := by
  simp [mlynarVariance_def]

/-- For `n ≥ 1`, `mlynarVariance n` coincides with
`ProbabilityTheory.variance id (mlynarRealMeasure n)`. -/
theorem mlynarVariance_eq_variance {n : ℕ} (hn : 1 ≤ n) :
    mlynarVariance n = ProbabilityTheory.variance id (mlynarRealMeasure n) := by
  have hprob : IsProbabilityMeasure (mlynarRealMeasure n) :=
    isProbabilityMeasure_mlynarRealMeasure hn
  have hLp : MemLp (id : ℝ → ℝ) 2 (mlynarRealMeasure n) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
      (integrable_mlynarRealMeasure fun x ↦ x ^ 2)
  rw [variance_eq_sub hLp, mlynarVariance_def, mlynarSecondMoment_eq_integral hn,
    mlynarExpectation_eq_integral hn]
  simp only [Pi.pow_apply, id_eq]

/-- For `n ≥ 1`, `mlynarVariance n` equals the variance of the hyper-die stopping-time gain
`(hyperDieStopTime n X · : ℝ)` for any sequence of independent uniform throws on `{1, ..., n}`. -/
theorem mlynarVariance_eq_variance_hyperDieStopTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {X : ℕ → Ω → ℕ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hunif : ∀ k ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, P.real {ω | X k ω = j} = 1 / (n : ℝ)) :
    mlynarVariance n =
      ProbabilityTheory.variance (fun ω ↦ (hyperDieStopTime n X ω : ℝ)) P := by
  have hlaw := hasLaw_natCast_hyperDieStopTime hn hmeas hindep hunif
  rw [mlynarVariance_eq_variance hn, ← hlaw.variance_eq]

/-- Nonnegativity of `mlynarVariance n` for every `n : ℕ`. -/
theorem mlynarVariance_nonneg (n : ℕ) : 0 ≤ mlynarVariance n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [mlynarVariance_eq_variance hn]
    exact variance_nonneg _ _

/-- **Proposition 5.1 (``).** For every `n ≥ 1`,
`Var[G_n] = 2 * n - E[G_n] - E[G_n]^2`. -/
theorem mlynarVariance_eq {n : ℕ} (hn : 1 ≤ n) :
    mlynarVariance n = 2 * (n : ℝ) - mlynarExpectation n - (mlynarExpectation n) ^ 2 := by
  rw [mlynarVariance_def, mlynarSecondMoment_eq_two_mul_sub hn]

/-! ### Part 2: Scaled variance `v(n) = Var[H_n]` and asymptotics (Proposition 5.2) -/

/-- Variance `v(n) = Var[H_n] = Var[G_n] / n` of the scaled Mlynar gain `H_n = G_n / sqrt n`. -/
def mlynarScaledVariance (n : ℕ) : ℝ :=
  mlynarVariance n / (n : ℝ)

/-- Unfolding identity for `mlynarScaledVariance`. -/
theorem mlynarScaledVariance_def (n : ℕ) :
    mlynarScaledVariance n = mlynarVariance n / (n : ℝ) := by
  rfl

/-- Exact evaluation `mlynarScaledVariance 0 = 0`. -/
@[simp, grind =]
theorem mlynarScaledVariance_zero : mlynarScaledVariance 0 = 0 := by
  simp [mlynarScaledVariance_def]

/-- Exact evaluation `mlynarScaledVariance 1 = 0`. -/
@[simp, grind =]
theorem mlynarScaledVariance_one : mlynarScaledVariance 1 = 0 := by
  simp [mlynarScaledVariance_def]

/-- Nonnegativity of `mlynarScaledVariance n` for every `n : ℕ`. -/
theorem mlynarScaledVariance_nonneg (n : ℕ) : 0 ≤ mlynarScaledVariance n :=
  div_nonneg (mlynarVariance_nonneg n) (Nat.cast_nonneg n)

/-- For `n ≥ 1`, `mlynarScaledVariance n` coincides with
`ProbabilityTheory.variance id (mlynarScaledMeasure n)`. -/
theorem mlynarScaledVariance_eq_variance {n : ℕ} (hn : 1 ≤ n) :
    mlynarScaledVariance n = ProbabilityTheory.variance id (mlynarScaledMeasure n) := by
  have hprob : IsProbabilityMeasure (mlynarRealMeasure n) :=
    isProbabilityMeasure_mlynarRealMeasure hn
  have hmeas : Measurable (fun x : ℝ ↦ x / √(n : ℝ)) := measurable_id.div_const _
  have hlaw : HasLaw (fun x : ℝ ↦ x / √(n : ℝ)) (mlynarScaledMeasure n) (mlynarRealMeasure n) :=
    { aemeasurable := hmeas.aemeasurable, map_eq := (mlynarScaledMeasure_def n).symm }
  have hvar := variance_const_mul (1 / √(n : ℝ)) (id : ℝ → ℝ) (mlynarRealMeasure n)
  have hfn : (fun ω : ℝ ↦ (1 / √(n : ℝ)) * id ω) = fun x : ℝ ↦ x / √(n : ℝ) := by
    ext x
    simp [div_eq_mul_inv, mul_comm]
  rw [← hlaw.variance_eq, ← hfn, hvar, ← mlynarVariance_eq_variance hn, mlynarScaledVariance_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  rw [one_div, inv_pow, hsq, div_eq_mul_inv, mul_comm]

private lemma hasLaw_scaled_hyperDieStopTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {X : ℕ → Ω → ℕ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hunif : ∀ k ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, P.real {ω | X k ω = j} = 1 / (n : ℝ)) :
    HasLaw (fun ω ↦ (hyperDieStopTime n X ω : ℝ) / √(n : ℝ)) (mlynarScaledMeasure n) P := by
  have hg : Measurable (fun x : ℝ ↦ x / √(n : ℝ)) := measurable_id.div_const _
  have hf : Measurable (fun ω ↦ (hyperDieStopTime n X ω : ℝ)) :=
    Measurable.of_discrete.comp (measurable_hyperDieStopTime hmeas)
  refine ⟨(hg.comp hf).aemeasurable, ?_⟩
  change P.map ((fun x : ℝ ↦ x / √(n : ℝ)) ∘ fun ω ↦ (hyperDieStopTime n X ω : ℝ)) =
    mlynarScaledMeasure n
  rw [← Measure.map_map hg hf,
    map_natCast_hyperDieStopTime_eq_mlynarRealMeasure hn hmeas hindep hunif,
    ← mlynarScaledMeasure_def]

/-- For `n ≥ 1`, `mlynarScaledVariance n` equals the variance of the scaled hyper-die
stopping-time gain `(hyperDieStopTime n X · : ℝ) / √n` for any sequence of independent uniform
throws on `{1, ..., n}`. -/
theorem mlynarScaledVariance_eq_variance_hyperDieStopTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {X : ℕ → Ω → ℕ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hunif : ∀ k ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, P.real {ω | X k ω = j} = 1 / (n : ℝ)) :
    mlynarScaledVariance n =
      ProbabilityTheory.variance (fun ω ↦ (hyperDieStopTime n X ω : ℝ) / √(n : ℝ)) P := by
  have hlaw := hasLaw_scaled_hyperDieStopTime hn hmeas hindep hunif
  rw [mlynarScaledVariance_eq_variance hn, ← hlaw.variance_eq]

/-- Algebraic identity `v(n) = 2 - g(n) / n - h(n)^2` for `n ≥ 1`. -/
theorem mlynarScaledVariance_eq {n : ℕ} (hn : 1 ≤ n) :
    mlynarScaledVariance n =
      2 - mlynarExpectation n / (n : ℝ) - (mlynarScaledExpectation n) ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  rw [mlynarScaledVariance_def, mlynarVariance_eq hn, mlynarScaledExpectation_def, div_pow, hsq]
  field_simp

/-- **Proposition 5.2 (Eq. 5.4, two-term expansion).** As `n → ∞`,
`v(n) - (2 - pi / 2 - sqrt(pi / (18 * n))) = O(1 / n)`. -/
theorem isBigO_mlynarScaledVariance_sub :
    (fun n : ℕ ↦ mlynarScaledVariance n - (2 - Real.pi / 2 - √(Real.pi / (18 * (n : ℝ))))) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  obtain ⟨C₁, hC₁⟩ := isBigO_mlynarExpectation_sub.bound
  obtain ⟨C₂, hC₂⟩ := isBigO_mlynarScaledExpectation_sub.bound
  have hbound_h :
      ∀ᶠ n : ℕ in atTop, |mlynarScaledExpectation n| ≤ √(Real.pi / 2) + |C₂| + 1 := by
    filter_upwards [eventually_ge_atTop 1, hC₂] with n hn hCn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hsn_ge1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hn)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hn_pos)] at hCn
    have h1 : |mlynarScaledExpectation n - (√(Real.pi / 2) - 1 / (3 * √(n : ℝ)))| ≤ |C₂| := by
      calc
        |mlynarScaledExpectation n - (√(Real.pi / 2) - 1 / (3 * √(n : ℝ)))|
            ≤ C₂ * (1 / (n : ℝ)) := hCn
        _ ≤ |C₂| * 1 := mul_le_mul (le_abs_self C₂)
            ((div_le_one hn_pos).2 (Nat.one_le_cast.2 hn)) (by positivity) (abs_nonneg C₂)
        _ = |C₂| := mul_one _
    have h2 : 1 / (3 * √(n : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h2_nonneg : 0 ≤ 1 / (3 * √(n : ℝ)) := by positivity
    have htri := abs_sub_abs_le_abs_sub (mlynarScaledExpectation n)
      (√(Real.pi / 2) - 1 / (3 * √(n : ℝ)))
    have habs_rhs : |√(Real.pi / 2) - 1 / (3 * √(n : ℝ))| ≤ √(Real.pi / 2) + 1 := by
      calc
        |√(Real.pi / 2) - 1 / (3 * √(n : ℝ))|
            ≤ |√(Real.pi / 2)| + |1 / (3 * √(n : ℝ))| := abs_sub _ _
        _ = √(Real.pi / 2) + 1 / (3 * √(n : ℝ)) := by
              rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg h2_nonneg]
        _ ≤ √(Real.pi / 2) + 1 := by linarith
    linarith
  let K : ℝ := |C₁| + 1 / 3 + √(2 * Real.pi) / 24 +
    (√(Real.pi / 2) + |C₂| + 1 + √(Real.pi / 2)) * |C₂| + 1 / 9
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop 1, hC₁, hC₂, hbound_h] with n hn hC₁n hC₂n hhn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
  have hsn_ge1 : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hn)
  have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hn_pos)] at hC₁n hC₂n
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hn_pos)]
  set e₁ := mlynarExpectation n -
    (√(Real.pi * (n : ℝ) / 2) - 1 / 3 + √(2 * Real.pi) / (24 * √(n : ℝ)))
  set e₂ := mlynarScaledExpectation n - (√(Real.pi / 2) - 1 / (3 * √(n : ℝ)))
  have hlead_g : √(Real.pi * (n : ℝ) / 2) = √(Real.pi / 2) * √(n : ℝ) := by
    rw [show Real.pi * (n : ℝ) / 2 = (Real.pi / 2) * (n : ℝ) by ring,
      Real.sqrt_mul (by positivity)]
  have hlead_v : √(Real.pi / (18 * (n : ℝ))) = √(Real.pi / 2) / (3 * √(n : ℝ)) := by
    have h18 : Real.pi / (18 * (n : ℝ)) = (Real.pi / 2) / (9 * (n : ℝ)) := by ring
    rw [h18, Real.sqrt_div (by positivity),
      show (9 : ℝ) * (n : ℝ) = (3 * √(n : ℝ)) ^ 2 by nlinarith [hsq],
      Real.sqrt_sq (by positivity)]
  have hpi_sq : √(Real.pi / 2) ^ 2 = Real.pi / 2 := Real.sq_sqrt (by positivity)
  have hid : mlynarScaledVariance n - (2 - Real.pi / 2 - √(Real.pi / (18 * (n : ℝ)))) =
      -e₁ / (n : ℝ) + 1 / (3 * (n : ℝ)) - √(2 * Real.pi) / (24 * (n : ℝ) * √(n : ℝ)) -
        (mlynarScaledExpectation n + (√(Real.pi / 2) - 1 / (3 * √(n : ℝ)))) * e₂ -
        1 / (9 * (n : ℝ)) := by
    rw [mlynarScaledVariance_eq hn, hlead_v]
    have hg_eq : mlynarExpectation n =
        e₁ + (√(Real.pi / 2) * √(n : ℝ) - 1 / 3 + √(2 * Real.pi) / (24 * √(n : ℝ))) := by
      dsimp [e₁]; rw [hlead_g]; ring
    have hh_eq : mlynarScaledExpectation n =
        e₂ + (√(Real.pi / 2) - 1 / (3 * √(n : ℝ))) := by
      dsimp [e₂]; ring
    rw [hg_eq, hh_eq]
    calc
      2 - (e₁ + (√(Real.pi / 2) * √(n : ℝ) - 1 / 3 + √(2 * Real.pi) / (24 * √(n : ℝ)))) / (n : ℝ) -
          (e₂ + (√(Real.pi / 2) - 1 / (3 * √(n : ℝ)))) ^ 2 -
          (2 - Real.pi / 2 - √(Real.pi / 2) / (3 * √(n : ℝ)))
          = -e₁ / (n : ℝ) + 1 / (3 * (n : ℝ)) - √(2 * Real.pi) / (24 * (n : ℝ) * √(n : ℝ)) -
              (e₂ + (√(Real.pi / 2) - 1 / (3 * √(n : ℝ))) +
                (√(Real.pi / 2) - 1 / (3 * √(n : ℝ)))) * e₂ -
              (√(Real.pi / 2) * √(n : ℝ)) / (n : ℝ) +
              (Real.pi / 2 - √(Real.pi / 2) ^ 2) +
              √(Real.pi / 2) / (3 * √(n : ℝ)) +
              2 * √(Real.pi / 2) * (1 / (3 * √(n : ℝ))) -
              (1 / (3 * √(n : ℝ))) ^ 2 := by ring
      _ = -e₁ / (n : ℝ) + 1 / (3 * (n : ℝ)) - √(2 * Real.pi) / (24 * (n : ℝ) * √(n : ℝ)) -
              (e₂ + (√(Real.pi / 2) - 1 / (3 * √(n : ℝ))) +
                (√(Real.pi / 2) - 1 / (3 * √(n : ℝ)))) * e₂ -
              1 / (9 * (n : ℝ)) := by
            rw [hpi_sq]
            have h1 : √(Real.pi / 2) * √(n : ℝ) / (n : ℝ) = √(Real.pi / 2) / √(n : ℝ) := by
              rw [div_eq_div_iff hn_ne hsn_pos.ne']
              calc
                √(Real.pi / 2) * √(n : ℝ) * √(n : ℝ)
                    = √(Real.pi / 2) * (√(n : ℝ) * √(n : ℝ)) := by ring
                _ = √(Real.pi / 2) * (n : ℝ) := by rw [hsq]
            have h2 : (1 / (3 * √(n : ℝ))) ^ 2 = 1 / (9 * (n : ℝ)) := by
              rw [div_pow, one_pow, mul_pow]
              have hsq' : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
              rw [hsq']
              ring
            rw [h1, h2]
            field_simp [hsn_pos.ne']
            ring
  have hb1 : |-e₁ / (n : ℝ)| ≤ |C₁| * (1 / (n : ℝ)) := by
    rw [abs_div, abs_neg, abs_of_pos hn_pos, div_eq_mul_inv, one_div]
    have he1_le : |e₁| ≤ |C₁| := by
      calc
        |e₁| ≤ C₁ * (1 / (n : ℝ)) := hC₁n
        _ ≤ |C₁| * 1 := mul_le_mul (le_abs_self C₁)
            ((div_le_one hn_pos).2 (Nat.one_le_cast.2 hn)) (by positivity) (abs_nonneg C₁)
        _ = |C₁| := mul_one _
    exact mul_le_mul_of_nonneg_right he1_le (inv_nonneg.2 hn_pos.le)
  have hb2 : |1 / (3 * (n : ℝ))| = (1 / 3) * (1 / (n : ℝ)) := by
    rw [abs_of_pos (by positivity)]; ring
  have hb3 : |√(2 * Real.pi) / (24 * (n : ℝ) * √(n : ℝ))| ≤
      (√(2 * Real.pi) / 24) * (1 / (n : ℝ)) := by
    rw [abs_of_pos (by positivity)]
    have hrew : √(2 * Real.pi) / (24 * (n : ℝ) * √(n : ℝ)) =
        ((√(2 * Real.pi) / 24) * (1 / (n : ℝ))) / √(n : ℝ) := by ring
    rw [hrew]
    exact div_le_self (by positivity) hsn_ge1
  have hb4 : |(mlynarScaledExpectation n + (√(Real.pi / 2) - 1 / (3 * √(n : ℝ)))) * e₂| ≤
      ((√(Real.pi / 2) + |C₂| + 1 + √(Real.pi / 2)) * |C₂|) * (1 / (n : ℝ)) := by
    rw [abs_mul]
    have hsum_abs : |mlynarScaledExpectation n + (√(Real.pi / 2) - 1 / (3 * √(n : ℝ)))| ≤
        √(Real.pi / 2) + |C₂| + 1 + √(Real.pi / 2) := by
      have hsub_le : |√(Real.pi / 2) - 1 / (3 * √(n : ℝ))| ≤ √(Real.pi / 2) := by
        rw [abs_of_nonneg]
        · linarith [show (0 : ℝ) ≤ 1 / (3 * √(n : ℝ)) by positivity]
        · have h1 : 1 / (3 * √(n : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          have h2 : (1 : ℝ) ≤ √(Real.pi / 2) :=
            Real.one_le_sqrt.2 (by linarith [Real.two_le_pi])
          linarith
      calc
        |mlynarScaledExpectation n + (√(Real.pi / 2) - 1 / (3 * √(n : ℝ)))|
            ≤ |mlynarScaledExpectation n| + |√(Real.pi / 2) - 1 / (3 * √(n : ℝ))| := abs_add_le _ _
        _ ≤ (√(Real.pi / 2) + |C₂| + 1) + √(Real.pi / 2) := add_le_add hhn hsub_le
    have he2_le : |e₂| ≤ |C₂| * (1 / (n : ℝ)) :=
      hC₂n.trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity))
    calc
      |mlynarScaledExpectation n + (√(Real.pi / 2) - 1 / (3 * √(n : ℝ)))| * |e₂|
          ≤ (√(Real.pi / 2) + |C₂| + 1 + √(Real.pi / 2)) * (|C₂| * (1 / (n : ℝ))) :=
            mul_le_mul hsum_abs he2_le (abs_nonneg _) (by positivity)
      _ = ((√(Real.pi / 2) + |C₂| + 1 + √(Real.pi / 2)) * |C₂|) * (1 / (n : ℝ)) := by ring
  have hb5 : |1 / (9 * (n : ℝ))| = (1 / 9) * (1 / (n : ℝ)) := by
    rw [abs_of_pos (by positivity)]; ring
  rw [hid]
  calc
    |-e₁ / (n : ℝ) + 1 / (3 * (n : ℝ)) - √(2 * Real.pi) / (24 * (n : ℝ) * √(n : ℝ)) -
        (mlynarScaledExpectation n + (√(Real.pi / 2) - 1 / (3 * √(n : ℝ)))) * e₂ -
        1 / (9 * (n : ℝ))|
        ≤ |-e₁ / (n : ℝ) + 1 / (3 * (n : ℝ)) - √(2 * Real.pi) / (24 * (n : ℝ) * √(n : ℝ)) -
            (mlynarScaledExpectation n + (√(Real.pi / 2) - 1 / (3 * √(n : ℝ)))) * e₂| +
            |1 / (9 * (n : ℝ))| := abs_sub _ _
    _ ≤ |-e₁ / (n : ℝ) + 1 / (3 * (n : ℝ)) - √(2 * Real.pi) / (24 * (n : ℝ) * √(n : ℝ))| +
          |(mlynarScaledExpectation n + (√(Real.pi / 2) - 1 / (3 * √(n : ℝ)))) * e₂| +
          |1 / (9 * (n : ℝ))| := by gcongr; exact abs_sub _ _
    _ ≤ |-e₁ / (n : ℝ) + 1 / (3 * (n : ℝ))| + |√(2 * Real.pi) / (24 * (n : ℝ) * √(n : ℝ))| +
          |(mlynarScaledExpectation n + (√(Real.pi / 2) - 1 / (3 * √(n : ℝ)))) * e₂| +
          |1 / (9 * (n : ℝ))| := by gcongr; exact abs_sub _ _
    _ ≤ |-e₁ / (n : ℝ)| + |1 / (3 * (n : ℝ))| + |√(2 * Real.pi) / (24 * (n : ℝ) * √(n : ℝ))| +
          |(mlynarScaledExpectation n + (√(Real.pi / 2) - 1 / (3 * √(n : ℝ)))) * e₂| +
          |1 / (9 * (n : ℝ))| := by gcongr; exact abs_add_le _ _
    _ ≤ |C₁| * (1 / (n : ℝ)) + (1 / 3) * (1 / (n : ℝ)) + (√(2 * Real.pi) / 24) * (1 / (n : ℝ)) +
          ((√(Real.pi / 2) + |C₂| + 1 + √(Real.pi / 2)) * |C₂|) * (1 / (n : ℝ)) +
          (1 / 9) * (1 / (n : ℝ)) := by linarith
    _ = K * (1 / (n : ℝ)) := by dsimp [K]; ring

/-- **Proposition 5.2 (Eq. 5.4, limit).** The scaled variance `v(n) = Var[H_n]` converges to the
unit-scale Rayleigh variance `2 - pi / 2` as `n → ∞`. -/
theorem tendsto_mlynarScaledVariance :
    Tendsto mlynarScaledVariance atTop (𝓝 (2 - Real.pi / 2)) := by
  have h1 : Tendsto (fun n : ℕ ↦ mlynarExpectation n / (n : ℝ)) atTop (𝓝 0) := by
    have hrew : (fun n : ℕ ↦ mlynarExpectation n / (n : ℝ)) =ᶠ[atTop]
        fun n : ℕ ↦ mlynarScaledExpectation n / √(n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
      rw [mlynarScaledExpectation_def, div_div, Real.mul_self_sqrt hn_pos.le]
    refine (tendsto_mlynarScaledExpectation.div_atTop ?_).congr' hrew.symm
    exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr
      fun x ↦ (Real.sqrt_eq_rpow x).symm).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ ↦ (mlynarScaledExpectation n) ^ 2) atTop
      (𝓝 ((√(Real.pi / 2)) ^ 2)) :=
    tendsto_mlynarScaledExpectation.pow 2
  rw [Real.sq_sqrt (by positivity)] at h2
  have hlim : Tendsto (fun n : ℕ ↦
      2 - mlynarExpectation n / (n : ℝ) - (mlynarScaledExpectation n) ^ 2) atTop
      (𝓝 (2 - 0 - Real.pi / 2)) :=
    (tendsto_const_nhds.sub h1).sub h2
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (mlynarScaledVariance_eq hn).symm

/-- Convergence of the scaled stopping-time variance `Var[τ_n / √n]` to `2 - π / 2` as `n → ∞`
(`n : ℕ+`) for any sequence of independent uniform hyper-die games. -/
theorem tendsto_variance_scaled_hyperDieStopTime
    {Ω : ℕ+ → Type*} [∀ n : ℕ+, MeasurableSpace (Ω n)]
    (P : ∀ n : ℕ+, Measure (Ω n)) [∀ n : ℕ+, IsProbabilityMeasure (P n)]
    (X : ∀ n : ℕ+, ℕ → Ω n → ℕ)
    (hmeas : ∀ n : ℕ+, ∀ k, Measurable (X n k))
    (hindep : ∀ n : ℕ+, iIndepFun (X n) (P n))
    (hunif : ∀ n : ℕ+, ∀ k ∈ Finset.Icc 1 (n : ℕ), ∀ j ∈ Finset.Icc 1 (n : ℕ),
      (P n).real {ω | X n k ω = j} = 1 / ((n : ℕ) : ℝ)) :
    Tendsto
      (fun n : ℕ+ ↦
        ProbabilityTheory.variance
          (fun ω ↦ (hyperDieStopTime (n : ℕ) (X n) ω : ℝ) / √((n : ℕ) : ℝ)) (P n))
      atTop (𝓝 (2 - Real.pi / 2)) := by
  have hval : Tendsto (fun n : ℕ+ ↦ (n : ℕ)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨⟨max b 1, Nat.le_max_right b 1⟩, fun _ hn ↦ (le_max_left b 1).trans hn⟩
  exact (tendsto_mlynarScaledVariance.comp hval).congr fun n ↦
    mlynarScaledVariance_eq_variance_hyperDieStopTime n.pos (hmeas n) (hindep n) (hunif n)

/-- **Proposition 5.2 (Eq. 5.4, asymptotic equivalence).** As `n → ∞`,
`v(n) ~ 2 - pi / 2 - sqrt(pi / (18 * n))`. -/
theorem isEquivalent_mlynarScaledVariance :
    mlynarScaledVariance ~[atTop]
      fun n : ℕ ↦ 2 - Real.pi / 2 - √(Real.pi / (18 * (n : ℝ))) := by
  have hlim_pos : 0 < 2 - Real.pi / 2 := by linarith [Real.pi_lt_four]
  have hdiv : Tendsto (fun n : ℕ ↦ Real.pi / (18 * (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 18))
  have hsqrt : Tendsto (fun n : ℕ ↦ √(Real.pi / (18 * (n : ℝ)))) atTop (𝓝 0) :=
    Real.sqrt_zero ▸ ((Real.continuous_sqrt.tendsto 0).comp hdiv)
  have hden : Tendsto (fun n : ℕ ↦ 2 - Real.pi / 2 - √(Real.pi / (18 * (n : ℝ)))) atTop
      (𝓝 (2 - Real.pi / 2)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hsqrt
  have hne : ∀ᶠ n : ℕ in atTop, 2 - Real.pi / 2 - √(Real.pi / (18 * (n : ℝ))) ≠ 0 :=
    (hden.eventually (lt_mem_nhds hlim_pos)).mono fun _ hn ↦ hn.ne'
  rw [isEquivalent_iff_tendsto_one hne]
  simpa only [Pi.div_def, div_self hlim_pos.ne'] using
    tendsto_mlynarScaledVariance.div hden hlim_pos.ne'

/-- **Proposition 5.2 (Eq. 5.4, subleading asymptotic).** As `n → ∞`,
`v(n) - (2 - pi / 2) ~ -sqrt(pi / (18 * n))`. -/
theorem isEquivalent_mlynarScaledVariance_sub_limit :
    (fun n : ℕ ↦ mlynarScaledVariance n - (2 - Real.pi / 2)) ~[atTop]
      fun n : ℕ ↦ -√(Real.pi / (18 * (n : ℝ))) := by
  have hsub : (fun n : ℕ ↦ mlynarScaledVariance n - (2 - Real.pi / 2)) -
      (fun n : ℕ ↦ -√(Real.pi / (18 * (n : ℝ)))) =
      fun n : ℕ ↦ mlynarScaledVariance n - (2 - Real.pi / 2 - √(Real.pi / (18 * (n : ℝ)))) := by
    ext n; dsimp; ring
  have ho : (fun n : ℕ ↦ 1 / (n : ℝ)) =o[atTop] fun n : ℕ ↦ -√(Real.pi / (18 * (n : ℝ))) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have hsn : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr
          fun y ↦ (Real.sqrt_eq_rpow y).symm).comp tendsto_natCast_atTop_atTop
      refine (tendsto_const_nhds.div_atTop hsn :
          Tendsto (fun n : ℕ ↦ -(1 / √(Real.pi / 18)) / √(n : ℝ)) atTop (𝓝 0)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
      have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
      have hc0 : √(Real.pi / 18) ≠ 0 := (Real.sqrt_pos.2 (div_pos Real.pi_pos (by norm_num))).ne'
      have h18 : Real.pi / (18 * (n : ℝ)) = (Real.pi / 18) * (1 / √(n : ℝ)) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le]; ring
      rw [h18, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      field_simp [hc0, hsn_pos.ne', hn_pos.ne']
      nlinarith [Real.mul_self_sqrt hn_pos.le]
    · filter_upwards [eventually_ge_atTop 1] with n hn h0
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
      exact absurd h0 (neg_ne_zero.2 (Real.sqrt_pos.2 (div_pos Real.pi_pos (by positivity))).ne')
  exact (hsub ▸ isBigO_mlynarScaledVariance_sub.trans_isLittleO ho).isEquivalent

/-- Canonical sample-space specialization of `tendsto_variance_scaled_hyperDieStopTime` on
`ℕ → Fin n` (`n : ℕ+`). -/
theorem tendsto_canonical_variance_scaled_hyperDieStopTime :
    Tendsto
      (fun n : ℕ+ ↦
        ProbabilityTheory.variance
          (fun ω ↦ (hyperDieStopTime (n : ℕ) (hyperDieThrow (n : ℕ)) ω : ℝ) / √((n : ℕ) : ℝ))
          (hyperDieSampleMeasure (n : ℕ)))
      atTop (𝓝 (2 - Real.pi / 2)) := by
  let _ (n : ℕ+) : IsProbabilityMeasure (hyperDieSampleMeasure (n : ℕ)) :=
    isProbabilityMeasure_hyperDieSampleMeasure n.pos
  exact tendsto_variance_scaled_hyperDieStopTime (fun n : ℕ+ ↦ hyperDieSampleMeasure (n : ℕ))
    (fun n : ℕ+ ↦ hyperDieThrow (n : ℕ)) (fun n : ℕ+ ↦ measurable_hyperDieThrow (n : ℕ))
    (fun n : ℕ+ ↦ iIndepFun_hyperDieThrow n.pos)
    (fun (n : ℕ+) k _ _ hj ↦ probReal_hyperDieThrow_eq_one_div n.pos k hj)

/-! ### Part 3: Scaled CDF `Q_n(x)` and pointwise convergence to the Rayleigh CDF -/

/-- Cumulative distribution function `Q_n(x) = P(H_n ≤ x)` of the scaled Mlynar gain
`H_n = G_n / sqrt n`. -/
def mlynarScaledCDF (n : ℕ) (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (mlynarScaledMeasure n) x

/-- Unfolding identity for `mlynarScaledCDF`. -/
theorem mlynarScaledCDF_def (n : ℕ) (x : ℝ) :
    mlynarScaledCDF n x = ProbabilityTheory.cdf (mlynarScaledMeasure n) x := by
  rfl

/-- `mlynarScaledCDF n x` is nonnegative everywhere. -/
theorem mlynarScaledCDF_nonneg (n : ℕ) (x : ℝ) : 0 ≤ mlynarScaledCDF n x :=
  cdf_nonneg (mlynarScaledMeasure n) x

/-- `mlynarScaledCDF n x` never exceeds `1`. -/
theorem mlynarScaledCDF_le_one (n : ℕ) (x : ℝ) : mlynarScaledCDF n x ≤ 1 :=
  cdf_le_one (mlynarScaledMeasure n) x

/-- Scaling identity `Q_n(x) = P_n(x * sqrt n)` for `n ≥ 1` (Eq. ``). -/
theorem mlynarScaledCDF_eq_mlynarCDF {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    mlynarScaledCDF n x = mlynarCDF n (x * √(n : ℝ)) := by
  have hprob1 : IsProbabilityMeasure (mlynarRealMeasure n) :=
    isProbabilityMeasure_mlynarRealMeasure hn
  have hprob2 : IsProbabilityMeasure (mlynarScaledMeasure n) :=
    isProbabilityMeasure_mlynarScaledMeasure hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
  have hmeas : Measurable (fun y : ℝ ↦ y / √(n : ℝ)) := measurable_id.div_const _
  rw [mlynarScaledCDF_def, cdf_eq_real, mlynarScaledMeasure_def,
    map_measureReal_apply hmeas measurableSet_Iic, mlynarCDF_eq_measureReal_Iic hn]
  congr 1
  ext y
  simp only [mem_preimage, mem_Iic, div_le_iff₀ hsn_pos]

/-- For `n ≥ 1` and `x < 0`, `mlynarScaledCDF n x = 0`. -/
theorem mlynarScaledCDF_of_neg {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x < 0) :
    mlynarScaledCDF n x = 0 := by
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  rw [mlynarScaledCDF_eq_mlynarCDF hn]
  exact mlynarCDF_of_lt_one hn (by nlinarith)

/-- For `n ≥ 1`, `mlynarScaledCDF n 0 = 0`. -/
theorem mlynarScaledCDF_zero_point {n : ℕ} (hn : 1 ≤ n) : mlynarScaledCDF n 0 = 0 := by
  rw [mlynarScaledCDF_eq_mlynarCDF hn, zero_mul]
  exact mlynarCDF_of_lt_one hn zero_lt_one

/-- Closed-form factorial expression for `Q_n(x)` on `0 ≤ x < sqrt n` for `n ≥ 1`
(Eq. ``). -/
theorem mlynarScaledCDF_eq_one_sub_factorial {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 ≤ x)
    (hxn : x < √(n : ℝ)) :
    mlynarScaledCDF n x =
      1 - ((n - 1).factorial : ℝ) /
        ((n : ℝ) ^ ⌊x * √(n : ℝ)⌋₊ * ((n - 1 - ⌊x * √(n : ℝ)⌋₊).factorial : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
  have hprod_lt : x * √(n : ℝ) < (n : ℝ) := by
    calc
      x * √(n : ℝ) < √(n : ℝ) * √(n : ℝ) := mul_lt_mul_of_pos_right hxn hsn_pos
      _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  rw [mlynarScaledCDF_eq_mlynarCDF hn]
  exact mlynarCDF_eq_one_sub_factorial hn (mul_nonneg hx0 hsn_pos.le) hprod_lt

/-- For any independent uniform throw sequence `X` on `{1, ..., n}` (`n ≥ 1`), the scaled
cumulative distribution function `mlynarScaledCDF n x` equals
`P {ω | (hyperDieStopTime n X ω : ℝ) / √n ≤ x}`. -/
theorem mlynarScaledCDF_eq_probReal_hyperDieStopTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {X : ℕ → Ω → ℕ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hunif : ∀ k ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, P.real {ω | X k ω = j} = 1 / (n : ℝ))
    (x : ℝ) :
    mlynarScaledCDF n x = P.real {ω | (hyperDieStopTime n X ω : ℝ) / √(n : ℝ) ≤ x} := by
  have hprob : IsProbabilityMeasure (mlynarScaledMeasure n) :=
    isProbabilityMeasure_mlynarScaledMeasure hn
  have hmeas_scaled : Measurable (fun ω ↦ (hyperDieStopTime n X ω : ℝ) / √(n : ℝ)) :=
    (Measurable.of_discrete.comp (measurable_hyperDieStopTime hmeas)).div_const _
  have hlaw := hasLaw_scaled_hyperDieStopTime hn hmeas hindep hunif
  rw [mlynarScaledCDF_def, cdf_eq_real, ← hlaw.map_eq,
    map_measureReal_apply hmeas_scaled measurableSet_Iic]
  rfl

/-- Logarithmic survival function `L(k) = log((n - 1)!) - k * log n - log((n - 1 - k)!)`
appearing in the asymptotic proof of Proposition 5.3 (Eq. 5.8). -/
def mlynarLogSurvival (n k : ℕ) : ℝ :=
  Real.log ((n - 1).factorial : ℝ) - (k : ℝ) * Real.log (n : ℝ) -
    Real.log ((n - 1 - k).factorial : ℝ)

/-- Unfolding identity for `mlynarLogSurvival`. -/
theorem mlynarLogSurvival_def (n k : ℕ) :
    mlynarLogSurvival n k =
      Real.log ((n - 1).factorial : ℝ) - (k : ℝ) * Real.log (n : ℝ) -
        Real.log ((n - 1 - k).factorial : ℝ) := by
  rfl

/-- Representation of `P_n(k)` for `1 ≤ n` and `k ≤ n - 1` as `1 - exp(L(k))` (Eq. 5.8). -/
theorem mlynarCDF_natCast_eq_one_sub_exp {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n - 1) :
    mlynarCDF n (k : ℝ) = 1 - Real.exp (mlynarLogSurvival n k) := by
  have hkn : (k : ℝ) < (n : ℝ) := Nat.cast_lt.2 (by omega)
  rw [mlynarCDF_eq_one_sub_factorial hn (Nat.cast_nonneg k) hkn, Nat.floor_natCast]
  congr 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hfac1_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) :=
    Nat.cast_pos.2 (Nat.factorial_pos _)
  have hfac2_pos : (0 : ℝ) < ((n - 1 - k).factorial : ℝ) :=
    Nat.cast_pos.2 (Nat.factorial_pos _)
  have hexp_k : Real.exp ((k : ℝ) * Real.log (n : ℝ)) = (n : ℝ) ^ k := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hn_pos, Real.rpow_natCast]
  rw [mlynarLogSurvival_def, Real.exp_sub, Real.exp_sub, Real.exp_log hfac1_pos,
    hexp_k, Real.exp_log hfac2_pos, div_div]

private lemma descFactorial_eq_prod_sub {n k : ℕ} (hk : k ≤ n - 1) :
    ∏ j ∈ Finset.Icc 1 k, (((n - j : ℕ) : ℝ) / (n : ℝ)) =
      ((n - 1).factorial : ℝ) / ((n : ℝ) ^ k * ((n - 1 - k).factorial : ℝ)) := by
  induction k with
  | zero =>
    have hfac_ne : ((n - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    simp [hfac_ne]
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), ih (by omega)]
    have h1 : n - (k + 1) = n - 1 - k := by omega
    have h2 : n - 1 - k = (n - 1 - (k + 1)) + 1 := by omega
    rw [h1, h2, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hpow_ne : (n : ℝ) ^ k ≠ 0 := pow_ne_zero _ hn_ne
    have hfac_ne : ((n - 1 - (k + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hstep_ne : (((n - 1 - (k + 1) + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp

/-- Expansion of `mlynarLogSurvival n k` as `sum_{j=1}^k log(1 - j / n)` for `k ≤ n - 1`. -/
theorem mlynarLogSurvival_eq_sum_log {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n - 1) :
    mlynarLogSurvival n k = ∑ j ∈ Finset.Icc 1 k, Real.log (1 - (j : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hfac1_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) :=
    Nat.cast_pos.2 (Nat.factorial_pos _)
  have hfac2_pos : (0 : ℝ) < ((n - 1 - k).factorial : ℝ) :=
    Nat.cast_pos.2 (Nat.factorial_pos _)
  have hlog_eq : mlynarLogSurvival n k =
      Real.log (((n - 1).factorial : ℝ) / ((n : ℝ) ^ k * ((n - 1 - k).factorial : ℝ))) := by
    rw [mlynarLogSurvival_def, Real.log_div hfac1_pos.ne' (by positivity),
      Real.log_mul (pow_ne_zero _ hn_pos.ne') hfac2_pos.ne', Real.log_pow]
    ring
  rw [hlog_eq, ← descFactorial_eq_prod_sub hk, Real.log_prod]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    congr 1
    rw [Nat.cast_sub (by omega), sub_div, div_self hn_pos.ne']
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have hpos : 0 < n - j := by omega
    exact div_ne_zero (Nat.cast_ne_zero.2 hpos.ne') hn_pos.ne'

private lemma neg_sub_sq_le_log_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -t - t ^ 2 ≤ Real.log (1 - t) := by
  have hmono : MonotoneOn (fun s : ℝ ↦ Real.log (1 - s) - (-s - s ^ 2)) (Icc (0 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hs1 : 1 - s ≠ 0 := by linarith [hs.2]
      exact (((hasDerivAt_id s).const_sub 1).log hs1).continuousAt.continuousWithinAt.sub
        (by fun_prop)
    · have hs' : s ∈ Icc (0 : ℝ) (1 / 2) := interior_subset hs
      have hs1 : 1 - s ≠ 0 := by linarith [hs'.2]
      exact ((((hasDerivAt_id s).const_sub 1).log hs1).sub
        (((hasDerivAt_id s).neg).sub (hasDerivAt_pow 2 s))).differentiableAt.differentiableWithinAt
    · have hs' : s ∈ Icc (0 : ℝ) (1 / 2) := interior_subset hs
      have hs1 : 0 < 1 - s := by linarith [hs'.2]
      have hderiv : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u) - (-u - u ^ 2))
          (-1 / (1 - s) - (-1 - 2 * s)) s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s := by
          simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
        have h2 : HasDerivAt (fun u : ℝ ↦ -u - u ^ 2) (-1 - 2 * s) s := by
          have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by
            simpa using hasDerivAt_pow 2 s
          exact (hasDerivAt_id s).neg.sub hp
        convert (h1.log hs1.ne').sub h2 using 1
      rw [hderiv.deriv]
      have hrew : -1 / (1 - s) - (-1 - 2 * s) = s * (1 - 2 * s) / (1 - s) := by
        field_simp [hs1.ne']
        ring
      rw [hrew]
      have h12 : 0 ≤ 1 - 2 * s := by linarith [hs'.2]
      exact div_nonneg (mul_nonneg hs'.1 h12) hs1.le
  have h0 := hmono (left_mem_Icc.2 (by norm_num)) ⟨ht0, ht1⟩ ht0
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    Real.log_one] at h0
  linarith

private lemma sum_Icc_natCast (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (j : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]
    push_cast
    ring

private lemma sum_Icc_natCast_sq (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (j : ℝ) ^ 2 = (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]
    push_cast
    ring

private lemma tendsto_floor_mul_sqrt_div_sqrt (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ (⌊x * √(n : ℝ)⌋₊ : ℝ) / √(n : ℝ)) atTop (𝓝 x) := by
  have hsn : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr
      fun y ↦ (Real.sqrt_eq_rpow y).symm).comp tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun n : ℕ ↦ x - 1 / √(n : ℝ)) atTop (𝓝 (x - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hsn)
  rw [sub_zero] at hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
    have hfl := Nat.lt_floor_add_one (x * √(n : ℝ))
    rw [le_div_iff₀ hsn_pos]
    have hmul : (x - 1 / √(n : ℝ)) * √(n : ℝ) = x * √(n : ℝ) - 1 := by
      field_simp [hsn_pos.ne']
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
    have hfl := Nat.floor_le (mul_nonneg hx hsn_pos.le)
    exact (div_le_iff₀ hsn_pos).2 hfl

/-- **Proposition 5.3 (Eq. ``).** For every `x > 0`, the logarithmic survival
function along `k = floor(x * sqrt n)` converges to `-x^2 / 2` as `n → ∞`. -/
theorem tendsto_mlynarLogSurvival_floor_sqrt {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ mlynarLogSurvival n ⌊x * √(n : ℝ)⌋₊) atTop (𝓝 (-x ^ 2 / 2)) := by
  have hratio := tendsto_floor_mul_sqrt_div_sqrt x hx.le
  have hsn : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr
      fun y ↦ (Real.sqrt_eq_rpow y).symm).comp tendsto_natCast_atTop_atTop
  let lowerSeq : ℕ → ℝ := fun n ↦
    -((⌊x * √(n : ℝ)⌋₊ : ℝ) * ((⌊x * √(n : ℝ)⌋₊ : ℝ) + 1) / (2 * (n : ℝ))) -
      (⌊x * √(n : ℝ)⌋₊ : ℝ) * ((⌊x * √(n : ℝ)⌋₊ : ℝ) + 1) * (2 * (⌊x * √(n : ℝ)⌋₊ : ℝ) + 1) /
        (6 * (n : ℝ) ^ 2)
  let upperSeq : ℕ → ℝ := fun n ↦
    -((⌊x * √(n : ℝ)⌋₊ : ℝ) * ((⌊x * √(n : ℝ)⌋₊ : ℝ) + 1) / (2 * (n : ℝ)))
  have hmain_lim : Tendsto upperSeq atTop (𝓝 (-x ^ 2 / 2)) := by
    have hrew : upperSeq =ᶠ[atTop] fun n : ℕ ↦
        -(1 / 2 * ((⌊x * √(n : ℝ)⌋₊ : ℝ) / √(n : ℝ)) ^ 2 +
          1 / 2 * ((⌊x * √(n : ℝ)⌋₊ : ℝ) / √(n : ℝ)) / √(n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
      have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
      have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      dsimp [upperSeq]
      rw [div_pow, hsq]
      field_simp [hn_pos.ne', hsn_pos.ne']
      rw [hsq]
      ring
    have hlim : Tendsto (fun n : ℕ ↦
        -(1 / 2 * ((⌊x * √(n : ℝ)⌋₊ : ℝ) / √(n : ℝ)) ^ 2 +
          1 / 2 * ((⌊x * √(n : ℝ)⌋₊ : ℝ) / √(n : ℝ)) / √(n : ℝ))) atTop
        (𝓝 (-(1 / 2 * x ^ 2 + 1 / 2 * x / 1 * 0))) := by
      have h1 := (hratio.pow 2).const_mul (1 / 2 : ℝ)
      have h2 := (hratio.const_mul (1 / 2 : ℝ)).div_atTop hsn
      simpa using (h1.add h2).neg
    have hlim' : Tendsto (fun n : ℕ ↦
        -(1 / 2 * ((⌊x * √(n : ℝ)⌋₊ : ℝ) / √(n : ℝ)) ^ 2 +
          1 / 2 * ((⌊x * √(n : ℝ)⌋₊ : ℝ) / √(n : ℝ)) / √(n : ℝ))) atTop (𝓝 (-x ^ 2 / 2)) := by
      convert hlim using 2
      ring
    exact hlim'.congr' hrew.symm
  have herr_lim : Tendsto (fun n : ℕ ↦
      (⌊x * √(n : ℝ)⌋₊ : ℝ) * ((⌊x * √(n : ℝ)⌋₊ : ℝ) + 1) * (2 * (⌊x * √(n : ℝ)⌋₊ : ℝ) + 1) /
        (6 * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
    have hrew : (fun n : ℕ ↦
        (⌊x * √(n : ℝ)⌋₊ : ℝ) * ((⌊x * √(n : ℝ)⌋₊ : ℝ) + 1) * (2 * (⌊x * √(n : ℝ)⌋₊ : ℝ) + 1) /
          (6 * (n : ℝ) ^ 2)) =ᶠ[atTop] fun n : ℕ ↦
        (1 / 6) * ((⌊x * √(n : ℝ)⌋₊ : ℝ) / √(n : ℝ)) *
          (((⌊x * √(n : ℝ)⌋₊ : ℝ) / √(n : ℝ)) + 1 / √(n : ℝ)) *
          (2 * ((⌊x * √(n : ℝ)⌋₊ : ℝ) / √(n : ℝ)) + 1 / √(n : ℝ)) / √(n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
      have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
      have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have hsq4 : (n : ℝ) ^ 2 = √(n : ℝ) ^ 4 := by
        calc
          (n : ℝ) ^ 2 = (√(n : ℝ) ^ 2) ^ 2 := by rw [hsq]
          _ = √(n : ℝ) ^ 4 := by ring
      rw [hsq4]
      field_simp [hsn_pos.ne']
    have hnum := (((hratio.const_mul (1 / 6 : ℝ)).mul
      (hratio.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsn))).mul
      ((hratio.const_mul (2 : ℝ)).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsn)))
    exact (hnum.div_atTop hsn).congr' hrew.symm
  have hlow_lim : Tendsto lowerSeq atTop (𝓝 (-x ^ 2 / 2)) := by
    simpa [lowerSeq, upperSeq] using hmain_lim.sub herr_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hmain_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (Nat.ceil (4 * x ^ 2) + 4)] with n hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
    have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
    have h4x : 4 * x ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
    have h2x_le_sn : 2 * x ≤ √(n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * x)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hfl_le : (⌊x * √(n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) / 2 := by
      calc
        (⌊x * √(n : ℝ)⌋₊ : ℝ) ≤ x * √(n : ℝ) := Nat.floor_le (by positivity)
        _ ≤ (√(n : ℝ) / 2) * √(n : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hsn_pos.le
        _ = (n : ℝ) / 2 := by rw [div_mul_eq_mul_div, Real.mul_self_sqrt hn_pos.le]
    have hk_le : ⌊x * √(n : ℝ)⌋₊ ≤ n - 1 := by
      have hk_lt : (⌊x * √(n : ℝ)⌋₊ : ℝ) < (n : ℝ) := by linarith
      have hk_nat : ⌊x * √(n : ℝ)⌋₊ < n := Nat.cast_lt.1 hk_lt
      omega
    rw [mlynarLogSurvival_eq_sum_log hn1 hk_le]
    have hsum_ge :
        ∑ j ∈ Finset.Icc 1 ⌊x * √(n : ℝ)⌋₊, (-(j : ℝ) / (n : ℝ) - ((j : ℝ) / (n : ℝ)) ^ 2) ≤
          ∑ j ∈ Finset.Icc 1 ⌊x * √(n : ℝ)⌋₊, Real.log (1 - (j : ℝ) / (n : ℝ)) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hj_le : (j : ℝ) ≤ (n : ℝ) / 2 := (Nat.cast_le.2 hj.2).trans hfl_le
      have ht0 : 0 ≤ (j : ℝ) / (n : ℝ) := by positivity
      have ht1 : (j : ℝ) / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hn_pos]
        linarith
      simpa [neg_div] using neg_sub_sq_le_log_one_sub ht0 ht1
    have hsum_eval :
        ∑ j ∈ Finset.Icc 1 ⌊x * √(n : ℝ)⌋₊, (-(j : ℝ) / (n : ℝ) - ((j : ℝ) / (n : ℝ)) ^ 2) =
          lowerSeq n := by
      have h1 : ∑ j ∈ Finset.Icc 1 ⌊x * √(n : ℝ)⌋₊, (-(j : ℝ) / (n : ℝ) - ((j : ℝ) / (n : ℝ)) ^ 2) =
          -(∑ j ∈ Finset.Icc 1 ⌊x * √(n : ℝ)⌋₊, (j : ℝ)) / (n : ℝ) -
            (∑ j ∈ Finset.Icc 1 ⌊x * √(n : ℝ)⌋₊, (j : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
        simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          ← Finset.sum_div, div_pow, neg_div]
      rw [h1, sum_Icc_natCast, sum_Icc_natCast_sq]
      dsimp [lowerSeq]
      ring
    rwa [hsum_eval] at hsum_ge
  · filter_upwards [eventually_ge_atTop (Nat.ceil (4 * x ^ 2) + 4)] with n hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
    have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
    have h4x : 4 * x ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
    have h2x_le_sn : 2 * x ≤ √(n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * x)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hfl_le : (⌊x * √(n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) / 2 := by
      calc
        (⌊x * √(n : ℝ)⌋₊ : ℝ) ≤ x * √(n : ℝ) := Nat.floor_le (by positivity)
        _ ≤ (√(n : ℝ) / 2) * √(n : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hsn_pos.le
        _ = (n : ℝ) / 2 := by rw [div_mul_eq_mul_div, Real.mul_self_sqrt hn_pos.le]
    have hk_le : ⌊x * √(n : ℝ)⌋₊ ≤ n - 1 := by
      have hk_lt : (⌊x * √(n : ℝ)⌋₊ : ℝ) < (n : ℝ) := by linarith
      have hk_nat : ⌊x * √(n : ℝ)⌋₊ < n := Nat.cast_lt.1 hk_lt
      omega
    rw [mlynarLogSurvival_eq_sum_log hn1 hk_le]
    have hsum_le :
        ∑ j ∈ Finset.Icc 1 ⌊x * √(n : ℝ)⌋₊, Real.log (1 - (j : ℝ) / (n : ℝ)) ≤
          ∑ j ∈ Finset.Icc 1 ⌊x * √(n : ℝ)⌋₊, -((j : ℝ) / (n : ℝ)) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hj_le : (j : ℝ) ≤ (n : ℝ) / 2 := (Nat.cast_le.2 hj.2).trans hfl_le
      have hpos : 0 < 1 - (j : ℝ) / (n : ℝ) := by
        rw [sub_pos, div_lt_one hn_pos]
        linarith
      exact Real.log_le_sub_one_of_pos hpos |>.trans_eq (by ring)
    have hsum_eval :
        ∑ j ∈ Finset.Icc 1 ⌊x * √(n : ℝ)⌋₊, -((j : ℝ) / (n : ℝ)) = upperSeq n := by
      rw [Finset.sum_neg_distrib, ← Finset.sum_div, sum_Icc_natCast]
      dsimp [upperSeq]
      ring
    rwa [hsum_eval] at hsum_le

/-- Extension of `tendsto_mlynarLogSurvival_floor_sqrt` to all `x ≥ 0`: the logarithmic survival
function along `k = floor(x * sqrt n)` converges to `-x^2 / 2` as `n → ∞`. -/
theorem tendsto_mlynarLogSurvival_floor_sqrt_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ mlynarLogSurvival n ⌊x * √(n : ℝ)⌋₊) atTop (𝓝 (-x ^ 2 / 2)) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · norm_num [mlynarLogSurvival_def]
  · exact tendsto_mlynarLogSurvival_floor_sqrt hx_pos

/-- **Proposition 5.3 (Eq. ``).** For every `x ≥ 0`, the scaled cumulative
distribution function `Q_n(x)` converges to `1 - exp(-x^2 / 2)` as `n → ∞`. -/
theorem tendsto_mlynarScaledCDF_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ mlynarScaledCDF n x) atTop (𝓝 (1 - Real.exp (-x ^ 2 / 2))) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · norm_num
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (mlynarScaledCDF_zero_point hn).symm
  · have hlim : Tendsto (fun n : ℕ ↦ 1 - Real.exp (mlynarLogSurvival n ⌊x * √(n : ℝ)⌋₊)) atTop
        (𝓝 (1 - Real.exp (-x ^ 2 / 2))) :=
      tendsto_const_nhds.sub (Real.continuous_exp.tendsto _ |>.comp
        (tendsto_mlynarLogSurvival_floor_sqrt hx_pos))
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil (x ^ 2) + 3)] with n hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
    have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
    have hx2_le : x ^ 2 < (n : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.2 (by omega))
    have hx_lt_sn : x < √(n : ℝ) := by
      rw [← Real.sqrt_sq hx_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg x) hx2_le
    have hfl_lt : ⌊x * √(n : ℝ)⌋₊ < n := by
      rw [Nat.floor_lt (by positivity)]
      calc
        x * √(n : ℝ) < √(n : ℝ) * √(n : ℝ) := mul_lt_mul_of_pos_right hx_lt_sn hsn_pos
        _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hcast_eq :
        mlynarCDF n ((⌊x * √(n : ℝ)⌋₊ : ℕ) : ℝ) =
          ∑ i ∈ Finset.Icc 1 ⌊x * √(n : ℝ)⌋₊, mlynarPMFReal n i := by
      rw [mlynarCDF_eq_sum_Icc hn1 (Nat.cast_nonneg _), Nat.floor_natCast]
    rw [mlynarScaledCDF_eq_mlynarCDF hn1, mlynarCDF_eq_sum_Icc hn1 (by positivity),
      ← hcast_eq, mlynarCDF_natCast_eq_one_sub_exp hn1 (by omega)]

/-- Pointwise convergence of `mlynarScaledCDF n x` to the unit-scale Rayleigh cumulative
distribution function `cdf (rayleighMeasure 1) x` for every real `x : ℝ`. -/
theorem tendsto_mlynarScaledCDF (x : ℝ) :
    Tendsto (fun n : ℕ ↦ mlynarScaledCDF n x) atTop
      (𝓝 (ProbabilityTheory.cdf (ProbabilityTheory.rayleighMeasure 1) x)) := by
  rw [ProbabilityTheory.cdf_rayleighMeasure_one x]
  split_ifs with hx
  · exact tendsto_mlynarScaledCDF_of_nonneg hx
  · push Not at hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (mlynarScaledCDF_of_neg hn hx).symm

/-! ### Part 4: Weak convergence in distribution to the Rayleigh law (Proposition 5.3) -/

/-- Bundled `ProbabilityMeasure ℝ` of the scaled Mlynar gain `H_n = G_n / sqrt n` for `n ≥ 1`. -/
def mlynarScaledProbabilityMeasure (n : ℕ) (hn : 1 ≤ n) : ProbabilityMeasure ℝ :=
  ⟨mlynarScaledMeasure n, isProbabilityMeasure_mlynarScaledMeasure hn⟩

/-- Coercion of `mlynarScaledProbabilityMeasure n hn` to `Measure ℝ` equals
`mlynarScaledMeasure n`. -/
@[simp, grind =]
theorem coe_mlynarScaledProbabilityMeasure {n : ℕ} (hn : 1 ≤ n) :
    ((mlynarScaledProbabilityMeasure n hn : ProbabilityMeasure ℝ) : Measure ℝ) =
      mlynarScaledMeasure n := by
  rfl

private lemma mlynarScaledMeasure_Iic_zero {n : ℕ} (hn : 1 ≤ n) :
    mlynarScaledMeasure n (Iic 0) = 0 := by
  have hprob : IsProbabilityMeasure (mlynarScaledMeasure n) :=
    isProbabilityMeasure_mlynarScaledMeasure hn
  have hreal : (mlynarScaledMeasure n).real (Iic 0) = 0 := by
    rw [← cdf_eq_real, ← mlynarScaledCDF_def, mlynarScaledCDF_zero_point hn]
  have hfin : mlynarScaledMeasure n (Iic 0) ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def, hreal, ENNReal.ofReal_zero]

private lemma iUnion_range_Ioc_div_nonneg {R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) (K : ℕ) :
    Iic (0 : ℝ) ∪
      (⋃ j ∈ Finset.range K, Ioc ((j : ℝ) * R / D) (((j + 1 : ℕ) : ℝ) * R / D)) =
      Iic ((K : ℝ) * R / D) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm (Ioc _ _), ← union_assoc, ih,
      Iic_union_Ioc_eq_Iic]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_succ K)) hR) hD

private lemma iUnion_range_Ioc_grid_nonneg {R : ℝ} (hR : 0 ≤ R) (K : ℕ) :
    Iic (0 : ℝ) ∪
      (⋃ j ∈ Finset.range K, Ioc ((j : ℝ) * R / (K : ℝ)) (((j + 1 : ℕ) : ℝ) * R / (K : ℝ))) =
      Iic ((K : ℝ) * R / (K : ℝ)) :=
  iUnion_range_Ioc_div_nonneg hR (Nat.cast_nonneg _) K

private lemma pairwiseDisjoint_range_Ioc_grid {R : ℝ} (hR : 0 ≤ R) (K : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ)
      (fun j ↦ Ioc ((j : ℝ) * R / (K : ℝ)) (((j + 1 : ℕ) : ℝ) * R / (K : ℝ))) := by
  intro a _ b _ hab
  rw [Function.onFun, Set.disjoint_left]
  intro x hxa hxb
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hab1 : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) := Nat.cast_le.2 (Nat.succ_le_of_lt hlt)
    have hle : ((a + 1 : ℕ) : ℝ) * R / (K : ℝ) ≤ (b : ℝ) * R / (K : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hab1 hR) (Nat.cast_nonneg _)
    linarith [hxa.2, hxb.1]
  · have hba1 : ((b + 1 : ℕ) : ℝ) ≤ (a : ℝ) := Nat.cast_le.2 (Nat.succ_le_of_lt hgt)
    have hle : ((b + 1 : ℕ) : ℝ) * R / (K : ℝ) ≤ (a : ℝ) * R / (K : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hba1 hR) (Nat.cast_nonneg _)
    linarith [hxa.1, hxb.2]

private lemma setIntegral_biUnion_Ioc_div (μ : Measure ℝ) {R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D)
    (K : ℕ) (g : ℝ → ℝ) (hg : Integrable g μ) :
    ∫ x in ⋃ j ∈ Finset.range K, Ioc ((j : ℝ) * R / D) (((j + 1 : ℕ) : ℝ) * R / D), g x ∂μ =
      ∑ j ∈ Finset.range K, ∫ x in Ioc ((j : ℝ) * R / D) (((j + 1 : ℕ) : ℝ) * R / D), g x ∂μ := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hdisj_head : Disjoint
        (Ioc ((K : ℝ) * R / D) (((K + 1 : ℕ) : ℝ) * R / D))
        (⋃ j ∈ Finset.range K, Ioc ((j : ℝ) * R / D) (((j + 1 : ℕ) : ℝ) * R / D)) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [mem_iUnion, exists_prop] at hx2
      obtain ⟨j, hj, hxj⟩ := hx2
      rw [Finset.mem_range] at hj
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.2 (Nat.succ_le_of_lt hj)
      have hle : ((j + 1 : ℕ) : ℝ) * R / D ≤ (K : ℝ) * R / D :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hj1 hR) hD
      linarith [hx1.1, hxj.2]
    rw [Finset.range_add_one, Finset.set_biUnion_insert,
      Finset.sum_insert Finset.notMem_range_self,
      setIntegral_union hdisj_head
        (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioc)
        hg.integrableOn hg.integrableOn,
      ih]

private lemma setIntegral_biUnion_Ioc_grid (μ : Measure ℝ) {R : ℝ} (hR : 0 ≤ R) (K : ℕ)
    (g : ℝ → ℝ) (hg : Integrable g μ) :
    ∫ x in ⋃ j ∈ Finset.range K,
        Ioc ((j : ℝ) * R / (K : ℝ)) (((j + 1 : ℕ) : ℝ) * R / (K : ℝ)), g x ∂μ =
      ∑ j ∈ Finset.range K,
        ∫ x in Ioc ((j : ℝ) * R / (K : ℝ)) (((j + 1 : ℕ) : ℝ) * R / (K : ℝ)), g x ∂μ :=
  setIntegral_biUnion_Ioc_div μ hR (Nat.cast_nonneg _) K g hg

private lemma abs_integral_sub_riemannStieltjes_le
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ0 : μ (Iic 0) = 0)
    (f : ℝ →ᵇ ℝ) {R η : ℝ} (hR : 0 < R) (hη : 0 < η)
    {K : ℕ} (hK : 1 ≤ K)
    (hosc : ∀ j ∈ Finset.range K,
      ∀ x ∈ Ioc ((j : ℝ) * R / (K : ℝ)) (((j + 1 : ℕ) : ℝ) * R / (K : ℝ)),
      |f x - f ((j : ℝ) * R / (K : ℝ))| ≤ η) :
    |∫ x, f x ∂μ -
        ∑ j ∈ Finset.range K,
          f ((j : ℝ) * R / (K : ℝ)) *
            (ProbabilityTheory.cdf μ (((j + 1 : ℕ) : ℝ) * R / (K : ℝ)) -
              ProbabilityTheory.cdf μ ((j : ℝ) * R / (K : ℝ)))| ≤
      η + (‖f‖ + 1) * (1 - ProbabilityTheory.cdf μ R) := by
  let t : ℕ → ℝ := fun j ↦ (j : ℝ) * R / (K : ℝ)
  let A : ℕ → Set ℝ := fun j ↦ Ioc (t j) (t (j + 1))
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have htK : t K = R := by
    dsimp [t]
    field_simp
  have hunion : Iic (0 : ℝ) ∪ (⋃ j ∈ Finset.range K, A j) = Iic R := by
    simpa [t, A, htK] using iUnion_range_Ioc_grid_nonneg hR.le K
  have hdisj_grid : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) A :=
    pairwiseDisjoint_range_Ioc_grid hR.le K
  have hdisj_zero : Disjoint (Iic (0 : ℝ)) (⋃ j ∈ Finset.range K, A j) := by
    rw [Set.disjoint_left]
    intro x hx0 hxu
    simp only [mem_Iic] at hx0
    simp only [mem_iUnion, exists_prop] at hxu
    obtain ⟨j, _, hxj⟩ := hxu
    simp only [A, mem_Ioc] at hxj
    have htj : 0 ≤ t j := by dsimp [t]; positivity
    linarith [hx0, hxj.1, htj]
  have hdisj_half : Disjoint (Iic R) (Ioi R) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1 h2
  have hint_f : Integrable (fun x : ℝ ↦ f x) μ := f.integrable μ
  have hsplit_univ : ∫ x, f x ∂μ =
      (∫ x in Iic R, f x ∂μ) + (∫ x in Ioi R, f x ∂μ) := by
    rw [← setIntegral_union hdisj_half measurableSet_Ioi
      hint_f.integrableOn hint_f.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hsplit_Iic : ∫ x in Iic R, f x ∂μ =
      (∫ x in Iic (0 : ℝ), f x ∂μ) + (∫ x in ⋃ j ∈ Finset.range K, A j, f x ∂μ) := by
    rw [← hunion, setIntegral_union hdisj_zero
      (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioc)
      hint_f.integrableOn hint_f.integrableOn]
  have hzero_int : ∫ x in Iic (0 : ℝ), f x ∂μ = 0 := setIntegral_measure_zero _ hμ0
  have hsum_int : ∫ x in ⋃ j ∈ Finset.range K, A j, f x ∂μ =
      ∑ j ∈ Finset.range K, ∫ x in A j, f x ∂μ :=
    setIntegral_biUnion_Ioc_grid μ hR.le K (fun x ↦ f x) hint_f
  have hgrid_bound :
      |∑ j ∈ Finset.range K, ∫ x in A j, f x ∂μ -
          ∑ j ∈ Finset.range K, f (t j) * (cdf μ (t (j + 1)) - cdf μ (t j))| ≤ η := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ j ∈ Finset.range K,
        |(∫ x in A j, f x ∂μ) - f (t j) * (cdf μ (t (j + 1)) - cdf μ (t j))| ≤
          η * μ.real (A j) := by
      intro j hj
      have ht_le : t j ≤ t (j + 1) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_succ j)) hR.le) (Nat.cast_nonneg _)
      have hcdf_eq : cdf μ (t (j + 1)) - cdf μ (t j) = μ.real (A j) :=
        (Measure.measureReal_Ioc_eq_cdf_sub μ ht_le).symm
      rw [hcdf_eq]
      have hconst : f (t j) * μ.real (A j) = ∫ _ in A j, f (t j) ∂μ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [hconst, ← integral_sub hint_f.integrableOn (integrableOn_const (measure_ne_top μ _))]
      have hnorm := norm_integral_le_of_norm_le
        (f := fun x : ℝ ↦ f x - f (t j)) (g := fun _ : ℝ ↦ η)
        (integrableOn_const (measure_ne_top μ _))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hosc j hj x hx)
      rw [setIntegral_const, smul_eq_mul, Real.norm_eq_abs] at hnorm
      linarith [mul_comm (μ.real (A j)) η]
    have hsum_real : ∑ j ∈ Finset.range K, μ.real (A j) ≤ 1 := by
      have hsub_univ : (⋃ j ∈ Finset.range K, A j) ⊆ univ := subset_univ _
      rw [← measureReal_biUnion_finset hdisj_grid (fun _ _ ↦ measurableSet_Ioc)]
      calc
        μ.real (⋃ j ∈ Finset.range K, A j) ≤ μ.real univ := measureReal_mono hsub_univ
        _ = 1 := probReal_univ
    calc
      |∑ j ∈ Finset.range K, ((∫ x in A j, f x ∂μ) - f (t j) * (cdf μ (t (j + 1)) - cdf μ (t j)))|
          ≤ ∑ j ∈ Finset.range K,
              |(∫ x in A j, f x ∂μ) - f (t j) * (cdf μ (t (j + 1)) - cdf μ (t j))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range K, η * μ.real (A j) := Finset.sum_le_sum hterm
      _ = η * ∑ j ∈ Finset.range K, μ.real (A j) := (Finset.mul_sum _ _ _).symm
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left hsum_real hη.le
      _ = η := mul_one _
  have htail_bound : |∫ x in Ioi R, f x ∂μ| ≤ (‖f‖ + 1) * (1 - cdf μ R) := by
    have hnorm := norm_integral_le_of_norm_le
      (f := fun x : ℝ ↦ f x) (g := fun _ : ℝ ↦ ‖f‖ + 1)
      (integrableOn_const (s := Ioi R) (measure_ne_top μ _))
      (Filter.Eventually.of_forall fun x : ℝ ↦ by
        have hfx := f.norm_coe_le_norm x
        linarith)
    rw [setIntegral_const, smul_eq_mul, mul_comm, Real.norm_eq_abs,
      ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
      compl_Iic] at hnorm
    exact hnorm
  rw [hsplit_univ, hsplit_Iic, hzero_int, zero_add, hsum_int]
  have hrew : (∑ j ∈ Finset.range K, ∫ x in A j, f x ∂μ) + (∫ x in Ioi R, f x ∂μ) -
      ∑ j ∈ Finset.range K, f (t j) * (cdf μ (t (j + 1)) - cdf μ (t j)) =
      ((∑ j ∈ Finset.range K, ∫ x in A j, f x ∂μ) -
        ∑ j ∈ Finset.range K, f (t j) * (cdf μ (t (j + 1)) - cdf μ (t j))) +
      (∫ x in Ioi R, f x ∂μ) := by ring
  rw [hrew]
  exact (abs_add_le _ _).trans (add_le_add hgrid_bound htail_bound)

/-- Convergence of expectations `∫ x, f x ∂mlynarScaledMeasure n → ∫ x, f x ∂rayleighMeasure 1`
for every bounded continuous function `f : ℝ →ᵇ ℝ`. -/
theorem tendsto_integral_mlynarScaledMeasure (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ x, f x ∂mlynarScaledMeasure n) atTop
      (𝓝 (∫ x, f x ∂ProbabilityTheory.rayleighMeasure 1)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := ‖f‖ + 1
  have hM : 0 < M := by dsimp [M]; linarith [norm_nonneg f]
  have hR_lim :
      Tendsto (fun R : ℝ ↦ 1 - ProbabilityTheory.cdf (ProbabilityTheory.rayleighMeasure 1) R)
        atTop (𝓝 0) := by
    have h1 := Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ)))
      (tendsto_cdf_atTop (ProbabilityTheory.rayleighMeasure 1))
    rwa [sub_self] at h1
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.1 hR_lim) (ε / (16 * M)) (by positivity)
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hR_tail :
      M * (1 - ProbabilityTheory.cdf (ProbabilityTheory.rayleighMeasure 1) R) < ε / 16 := by
    have hspec := hR₀ R (le_max_left R₀ 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (sub_nonneg.2 (cdf_le_one (ProbabilityTheory.rayleighMeasure 1) R))] at hspec
    calc
      M * (1 - ProbabilityTheory.cdf (ProbabilityTheory.rayleighMeasure 1) R)
          < M * (ε / (16 * M)) := mul_lt_mul_of_pos_left hspec hM
      _ = ε / 16 := by field_simp [hM.ne']
  have huc : UniformContinuousOn f (Icc (0 : ℝ) R) :=
    isCompact_Icc.uniformContinuousOn_of_continuous f.continuous.continuousOn
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 8) (by positivity)
  let K : ℕ := Nat.ceil (R / δ) + 1
  have hK : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  have hstep_lt : R / (K : ℝ) < δ := by
    rw [div_lt_iff₀ hK_pos]
    have h1 : R / δ < (K : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.2 (by omega))
    have h2 : R < (K : ℝ) * δ := (div_lt_iff₀ hδ).1 h1
    linarith [mul_comm (K : ℝ) δ]
  let t : ℕ → ℝ := fun j ↦ (j : ℝ) * R / (K : ℝ)
  have hosc : ∀ j ∈ Finset.range K, ∀ x ∈ Ioc (t j) (t (j + 1)), |f x - f (t j)| ≤ ε / 8 := by
    intro j hj x hx
    rw [Finset.mem_range] at hj
    have htj0 : 0 ≤ t j := by dsimp [t]; positivity
    have htj1 : t (j + 1) ≤ R := by
      dsimp [t]
      rw [div_le_iff₀ hK_pos]
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.2 (by omega)
      nlinarith
    have hx_mem : x ∈ Icc (0 : ℝ) R := ⟨htj0.trans hx.1.le, hx.2.trans htj1⟩
    have htj_mem : t j ∈ Icc (0 : ℝ) R := ⟨htj0, (le_of_lt (by
      dsimp [t]
      exact div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_right (Nat.cast_lt.2 (Nat.lt_succ_self j)) hR) hK_pos)).trans htj1⟩
    have hdist : dist x (t j) < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hx.1)]
      have hdiff : t (j + 1) - t j = R / (K : ℝ) := by
        dsimp [t]; push_cast; ring
      linarith [hx.2]
    exact (hδ_bound x hx_mem (t j) htj_mem hdist).le
  let μR := ProbabilityTheory.rayleighMeasure 1
  have hprobR : IsProbabilityMeasure μR := isProbabilityMeasure_rayleighMeasure zero_lt_one
  have hR_app := abs_integral_sub_riemannStieltjes_le μR (rayleighMeasure_Iic_zero 1)
    f hR (by positivity) hK hosc
  let rsSum : Measure ℝ → ℝ := fun μ ↦
    ∑ j ∈ Finset.range K,
      f (t j) * (ProbabilityTheory.cdf μ (t (j + 1)) - ProbabilityTheory.cdf μ (t j))
  have hrs_lim : Tendsto (fun n : ℕ ↦ rsSum (mlynarScaledMeasure n)) atTop (𝓝 (rsSum μR)) := by
    dsimp [rsSum]
    refine tendsto_finsetSum _ fun j _ ↦ Tendsto.const_mul _ ?_
    exact (tendsto_mlynarScaledCDF (t (j + 1))).sub (tendsto_mlynarScaledCDF (t j))
  have htail_lim : Tendsto (fun n : ℕ ↦ M * (1 - mlynarScaledCDF n R)) atTop
      (𝓝 (M * (1 - ProbabilityTheory.cdf μR R))) :=
    Tendsto.const_mul _ (tendsto_const_nhds.sub (tendsto_mlynarScaledCDF R))
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1 hrs_lim) (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 htail_lim) (ε / 16) (by positivity)
  refine ⟨max 1 (max N₁ N₂), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hnN₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_right 1 _).trans hn)
  have hnN₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_right 1 _).trans hn)
  have hprob_n : IsProbabilityMeasure (mlynarScaledMeasure n) :=
    isProbabilityMeasure_mlynarScaledMeasure hn1
  have hn_app := abs_integral_sub_riemannStieltjes_le (mlynarScaledMeasure n)
    (mlynarScaledMeasure_Iic_zero hn1) f hR (by positivity) hK hosc
  have hrs_diff : |rsSum (mlynarScaledMeasure n) - rsSum μR| < ε / 4 := by
    simpa [Real.dist_eq] using hN₁ n hnN₁
  have htail_n : M * (1 - mlynarScaledCDF n R) < ε / 8 := by
    have hd := hN₂ n hnN₂
    rw [Real.dist_eq] at hd
    have hle := le_abs_self (M * (1 - mlynarScaledCDF n R))
    have habs := abs_sub_abs_le_abs_sub (M * (1 - mlynarScaledCDF n R))
      (M * (1 - ProbabilityTheory.cdf μR R))
    have hpos_R : 0 ≤ M * (1 - ProbabilityTheory.cdf μR R) :=
      mul_nonneg hM.le (sub_nonneg.2 (cdf_le_one μR R))
    rw [abs_of_nonneg hpos_R] at habs
    linarith
  rw [Real.dist_eq]
  have hdecomp :
      (∫ x, f x ∂mlynarScaledMeasure n) - (∫ x, f x ∂μR) =
        ((∫ x, f x ∂mlynarScaledMeasure n) - rsSum (mlynarScaledMeasure n)) +
          (rsSum (mlynarScaledMeasure n) - rsSum μR) -
          ((∫ x, f x ∂μR) - rsSum μR) := by ring
  rw [hdecomp]
  calc
    |((∫ x, f x ∂mlynarScaledMeasure n) - rsSum (mlynarScaledMeasure n)) +
        (rsSum (mlynarScaledMeasure n) - rsSum μR) -
        ((∫ x, f x ∂μR) - rsSum μR)|
        ≤ |((∫ x, f x ∂mlynarScaledMeasure n) - rsSum (mlynarScaledMeasure n)) +
            (rsSum (mlynarScaledMeasure n) - rsSum μR)| +
            |(∫ x, f x ∂μR) - rsSum μR| := abs_sub _ _
    _ ≤ |(∫ x, f x ∂mlynarScaledMeasure n) - rsSum (mlynarScaledMeasure n)| +
          |rsSum (mlynarScaledMeasure n) - rsSum μR| +
          |(∫ x, f x ∂μR) - rsSum μR| := by gcongr; exact abs_add_le _ _
    _ ≤ (ε / 8 + M * (1 - mlynarScaledCDF n R)) +
          |rsSum (mlynarScaledMeasure n) - rsSum μR| +
          (ε / 8 + M * (1 - ProbabilityTheory.cdf μR R)) := add_le_add_three hn_app le_rfl hR_app
    _ < (ε / 8 + ε / 8) + ε / 4 + (ε / 8 + ε / 16) := by linarith
    _ = 11 * ε / 16 := by ring
    _ < ε := by linarith

/-- **Proposition 5.3 (Weak convergence to Rayleigh).** As `n → ∞` (`n : ℕ+`), the scaled Mlynar
probability measures `mlynarScaledProbabilityMeasure n n.pos` converge weakly in
`ProbabilityMeasure ℝ` to the unit-scale Rayleigh distribution
`ProbabilityTheory.rayleighProbabilityMeasure 1 zero_lt_one`. -/
theorem tendsto_mlynarScaledProbabilityMeasure :
    Tendsto (fun n : ℕ+ ↦ mlynarScaledProbabilityMeasure n n.pos) atTop
      (𝓝 (ProbabilityTheory.rayleighProbabilityMeasure 1 zero_lt_one)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hval : Tendsto (fun n : ℕ+ ↦ (n : ℕ)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨⟨max b 1, Nat.le_max_right b 1⟩, fun n hn ↦ (le_max_left b 1).trans hn⟩
  simpa only [Function.comp_def, coe_mlynarScaledProbabilityMeasure,
    coe_rayleighProbabilityMeasure] using (tendsto_integral_mlynarScaledMeasure f).comp hval

/-- Bundled pushforward probability measure on `ℝ` of the scaled hyper-die stopping-time gain
`fun ω ↦ (hyperDieStopTime n X ω : ℝ) / √n`. -/
def scaledHyperDieLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ+) (X : ℕ → Ω → ℕ)
    (hmeas : ∀ k, Measurable (X k)) : ProbabilityMeasure ℝ :=
  ⟨P.map (fun ω ↦ (hyperDieStopTime (n : ℕ) X ω : ℝ) / √((n : ℕ) : ℝ)),
    (Measure.isProbabilityMeasure_map_iff
      ((Measurable.of_discrete.comp (measurable_hyperDieStopTime hmeas)).div_const
        _).aemeasurable).mpr inferInstance⟩

/-- Weak convergence in `ProbabilityMeasure ℝ` for the scaled stopping-time gains
`fun ω ↦ (hyperDieStopTime (n : ℕ) (X n) ω : ℝ) / √(n : ℝ)` of any sequence of independent
uniform hyper-die games. -/
theorem tendsto_law_scaled_hyperDieStopTime
    {Ω : ℕ+ → Type*} [∀ n : ℕ+, MeasurableSpace (Ω n)]
    (P : ∀ n : ℕ+, Measure (Ω n)) [∀ n : ℕ+, IsProbabilityMeasure (P n)]
    (X : ∀ n : ℕ+, ℕ → Ω n → ℕ)
    (hmeas : ∀ n : ℕ+, ∀ k, Measurable (X n k))
    (hindep : ∀ n : ℕ+, iIndepFun (X n) (P n))
    (hunif : ∀ n : ℕ+, ∀ k ∈ Finset.Icc 1 (n : ℕ), ∀ j ∈ Finset.Icc 1 (n : ℕ),
      (P n).real {ω | X n k ω = j} = 1 / ((n : ℕ) : ℝ)) :
    Tendsto
      (fun n : ℕ+ ↦ scaledHyperDieLaw (P n) n (X n) (hmeas n))
      atTop (𝓝 (ProbabilityTheory.rayleighProbabilityMeasure 1 zero_lt_one)) := by
  refine tendsto_mlynarScaledProbabilityMeasure.congr fun n ↦ ?_
  apply Subtype.ext
  dsimp [mlynarScaledProbabilityMeasure, scaledHyperDieLaw]
  have hg : Measurable (fun x : ℝ ↦ x / √((n : ℕ) : ℝ)) := measurable_id.div_const _
  have hf : Measurable (fun ω : Ω n ↦ (hyperDieStopTime (n : ℕ) (X n) ω : ℝ)) :=
    measurable_from_top.comp (measurable_hyperDieStopTime (hmeas n))
  rw [mlynarScaledMeasure_def, ← map_natCast_hyperDieStopTime_eq_mlynarRealMeasure
      n.pos (hmeas n) (hindep n) (hunif n), Measure.map_map hg hf]
  rfl

/-- Canonical sample-space specialization of `tendsto_law_scaled_hyperDieStopTime` on
`ℕ → Fin n` (`n : ℕ+`). -/
theorem tendsto_canonical_scaledHyperDieLaw :
    Tendsto
      (fun n : ℕ+ ↦
        @scaledHyperDieLaw (ℕ → Fin (n : ℕ)) _ (hyperDieSampleMeasure (n : ℕ))
          (isProbabilityMeasure_hyperDieSampleMeasure n.pos) n (hyperDieThrow (n : ℕ))
          (measurable_hyperDieThrow (n : ℕ)))
      atTop (𝓝 (ProbabilityTheory.rayleighProbabilityMeasure 1 zero_lt_one)) := by
  let _ (n : ℕ+) : IsProbabilityMeasure (hyperDieSampleMeasure (n : ℕ)) :=
    isProbabilityMeasure_hyperDieSampleMeasure n.pos
  exact tendsto_law_scaled_hyperDieStopTime
    (fun n : ℕ+ ↦ hyperDieSampleMeasure (n : ℕ))
    (fun n : ℕ+ ↦ hyperDieThrow (n : ℕ))
    (fun n : ℕ+ ↦ measurable_hyperDieThrow (n : ℕ))
    (fun n : ℕ+ ↦ iIndepFun_hyperDieThrow n.pos)
    (fun (n : ℕ+) k _ _ hj ↦ probReal_hyperDieThrow_eq_one_div n.pos k hj)

/-- Convergence of `mlynarScaledExpectation n` to the unit-scale Rayleigh mean
`∫ x, x ∂ProbabilityTheory.rayleighMeasure 1`. -/
theorem tendsto_mlynarScaledExpectation_rayleigh :
    Tendsto mlynarScaledExpectation atTop
      (𝓝 (∫ x, x ∂ProbabilityTheory.rayleighMeasure 1)) := by
  rw [ProbabilityTheory.integral_id_rayleighMeasure_one]
  exact tendsto_mlynarScaledExpectation

/-- Convergence of `mlynarScaledVariance n` to the unit-scale Rayleigh variance
`ProbabilityTheory.variance id (ProbabilityTheory.rayleighMeasure 1)`. -/
theorem tendsto_mlynarScaledVariance_rayleigh :
    Tendsto mlynarScaledVariance atTop
      (𝓝 (ProbabilityTheory.variance id (ProbabilityTheory.rayleighMeasure 1))) := by
  rw [ProbabilityTheory.variance_id_rayleighMeasure_one]
  exact tendsto_mlynarScaledVariance

end Papers.arxiv_2102_03030

end
