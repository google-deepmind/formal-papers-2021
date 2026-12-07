module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adel Javanmard and Mohammad Mehrabi, "Adversarial robustness for latent models: Revisiting the
robust-standard accuracies tradeoff", arXiv:2110.11950 (v2), https://arxiv.org/abs/2110.11950.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Kernel.Disintegration.Integral
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Problem Formulation and Latent Generative Models (`arXiv:2110.11950`)

This module defines the foundational objects and risk metrics from Section 2 of Adel Javanmard and
Mohammad Mehrabi, *"Adversarial robustness for latent models: Revisiting the robust-standard
accuracies tradeoff"* (`arXiv:2110.11950v2`):

1. **Binary sign and classification risks**:
   - `Papers.arxiv_2110_11950.binarySign`: binary threshold decision rule
     `t ↦ if 0 < t then 1 else -1`.
   - `Papers.arxiv_2110_11950.lpNorm` and `Papers.arxiv_2110_11950.lpClosedBall`: `ℓ_p` vector
     norm and closed perturbation balls on `EuclideanSpace ℝ (Fin d)`, together with Hölder's
     comparison `‖x‖ ≤ (d : ℝ) ^ (1 / 2 - 1 / p) * lpNorm p x` for `p ≥ 2`.
   - `Papers.arxiv_2110_11950.standardRisk`, `Papers.arxiv_2110_11950.adversarialRisk`,
     `Papers.arxiv_2110_11950.lpAdversarialRisk`, `Papers.arxiv_2110_11950.boundaryRisk`, and
     `Papers.arxiv_2110_11950.lpBoundaryRisk`: standard risk, `ℓ₂`/`ℓ_p` adversarial risk, and
     boundary risk, together with the exact boundary-risk identity (`\label{eq: BR}`) and
     monotonicity in the perturbation radius.
2. **Coordinatewise monotone manifold maps**:
   - `Papers.arxiv_2110_11950.coordMap` and `Papers.arxiv_2110_11950.coordInv`: entrywise
     application of `φ : ℝ → ℝ` with derivative `φ'(t) ≥ c > 0` and its global `c⁻¹`-Lipschitz
     inverse.
3. **Minimum nonzero singular value and Moore–Penrose pseudoinverse identities**:
   - `Papers.arxiv_2110_11950.minSingularValue`: smallest nonzero singular value `σ_min(W)` of
     a tall full-column-rank matrix `W : Matrix (Fin d) (Fin k) ℝ`, together with the lower bound
     `minSingularValue W * ‖u‖ ≤ ‖W.toEuclideanLin u‖` and Moore–Penrose identities for
     `(W * Wᵀ).pinv * W`.
4. **Data-generating probability laws**:
   - `Papers.arxiv_2110_11950.gmmJointMeasure`: joint probability law of `(x, y)` under the
     latent Gaussian mixture model (`\label{eq: gaussian-mix}`).
   - `Papers.arxiv_2110_11950.glmJointMeasure`: joint probability law of `(x, y)` under the
     latent generalized linear model (`\label{eq: generative}`).

## Source correspondence

- `\label{eq: SR}`, `\label{eq: AR-0}`, `\label{eq: AR}`, `\label{eq: BR}`:
  `Papers.arxiv_2110_11950.standardRisk`, `Papers.arxiv_2110_11950.adversarialRisk`,
  `Papers.arxiv_2110_11950.lpAdversarialRisk`, `Papers.arxiv_2110_11950.boundaryRisk`,
  `Papers.arxiv_2110_11950.lpBoundaryRisk`, `Papers.arxiv_2110_11950.lpBoundaryRisk_eq`,
  `Papers.arxiv_2110_11950.boundaryRisk_eq`.
- `\label{eq: gaussian-mix}`: `Papers.arxiv_2110_11950.gmmJointMeasure`.
- `\label{eq: generative}`: `Papers.arxiv_2110_11950.glmJointMeasure`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2110_11950

/-! ### Binary sign and classification risk metrics -/

section BinarySignAndRisks

/-- Binary sign classifier decision rule returning `1` on `(0, ∞)` and `-1` on `(-∞, 0]`. -/
noncomputable def binarySign (t : ℝ) : ℝ :=
  if 0 < t then 1 else -1

/-- Definitional unfolding of `binarySign`. -/
theorem binarySign_def (t : ℝ) : binarySign t = if 0 < t then 1 else -1 :=
  rfl

@[simp]
theorem binarySign_pos {t : ℝ} (ht : 0 < t) : binarySign t = 1 := by
  simp [binarySign, ht]

@[simp]
theorem binarySign_nonpos {t : ℝ} (ht : t ≤ 0) : binarySign t = -1 := by
  simp [binarySign, ht]

@[simp]
theorem binarySign_eq_one_iff {t : ℝ} : binarySign t = 1 ↔ 0 < t := by
  by_cases ht : 0 < t
  · simp [binarySign, ht]
  · simp only [binarySign, ht, ↓reduceIte, iff_false]
    norm_num

@[simp]
theorem binarySign_eq_neg_one_iff {t : ℝ} : binarySign t = -1 ↔ t ≤ 0 := by
  by_cases ht : 0 < t
  · simp only [binarySign, ht, ↓reduceIte]
    constructor <;> intro h <;> linarith
  · simp [binarySign, ht, not_lt.mp ht]

/-- Every output of `binarySign` lies in `{1, -1}`. -/
theorem binarySign_mem (t : ℝ) : binarySign t = 1 ∨ binarySign t = -1 := by
  by_cases ht : 0 < t
  · exact Or.inl (binarySign_pos ht)
  · exact Or.inr (binarySign_nonpos (not_lt.mp ht))

@[simp]
theorem binarySign_sq (t : ℝ) : binarySign t ^ 2 = 1 := by
  rcases binarySign_mem t with h | h <;> rw [h] <;> norm_num

/-- `binarySign` is Borel measurable. -/
@[fun_prop]
theorem measurable_binarySign : Measurable binarySign :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

/-- The `ℓ_p` vector norm on `EuclideanSpace ℝ (Fin d)` for real `p`. -/
noncomputable def lpNorm (p : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖WithLp.toLp (ENNReal.ofReal p) x.ofLp‖

/-- Definitional unfolding of `lpNorm`. -/
theorem lpNorm_def (p : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x.ofLp‖ :=
  rfl

@[simp]
theorem lpNorm_two_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm 2 x = ‖x‖ := by
  rw [lpNorm_def]
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  rw [h2]

/-- For `0 < p`, `lpNorm p x` equals `(∑ i, |x i| ^ p) ^ (1 / p)`. -/
theorem lpNorm_eq_sum {p : ℝ} (hp : 0 < p) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    lpNorm p x = (∑ i : Fin d, |x i| ^ p) ^ (1 / p) := by
  rw [lpNorm_def, PiLp.norm_eq_sum (by simpa [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs]

@[simp]
theorem lpNorm_zero {d : ℕ} (p : ℝ) :
    lpNorm p (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  by_cases hp : 0 < p
  · rw [lpNorm_eq_sum hp]
    simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]
  · have hp0 : ENNReal.ofReal p = 0 := ENNReal.ofReal_of_nonpos (not_lt.mp hp)
    rw [lpNorm_def, hp0]
    change ‖(0 : PiLp 0 (fun _ : Fin d ↦ ℝ))‖ = 0
    rw [PiLp.norm_eq_card]
    simp

theorem lpNorm_nonneg (p : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ lpNorm p x := by
  by_cases hp : 0 < p
  · rw [lpNorm_eq_sum hp]
    positivity
  · have hp0 : ENNReal.ofReal p = 0 := ENNReal.ofReal_of_nonpos (not_lt.mp hp)
    rw [lpNorm_def, hp0]
    change 0 ≤ ‖WithLp.toLp 0 x.ofLp‖
    rw [PiLp.norm_eq_card]
    exact Nat.cast_nonneg _

theorem lpNorm_sub_comm (p : ℝ) {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    lpNorm p (x - y) = lpNorm p (y - x) := by
  by_cases hp : 0 < p
  · rw [lpNorm_eq_sum hp, lpNorm_eq_sum hp]
    simp only [PiLp.sub_apply, abs_sub_comm]
  · have hp0 : ENNReal.ofReal p = 0 := ENNReal.ofReal_of_nonpos (not_lt.mp hp)
    rw [lpNorm_def, lpNorm_def, hp0]
    change ‖WithLp.toLp 0 (x - y).ofLp‖ = ‖WithLp.toLp 0 (y - x).ofLp‖
    rw [PiLp.norm_eq_card, PiLp.norm_eq_card]
    congr 2
    ext i
    simp [norm_sub_rev]

/-- Coordinate bound `|x i| ≤ lpNorm p x` for `1 ≤ p`. -/
theorem abs_apply_le_lpNorm {p : ℝ} (hp : 1 ≤ p) {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : |x i| ≤ lpNorm p x := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [lpNorm_eq_sum hp0]
  have hterm : |x i| ^ p ≤ ∑ j : Fin d, |x j| ^ p :=
    Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) p) (Finset.mem_univ i)
  have hrpow : (|x i| ^ p) ^ (1 / p) ≤ (∑ j : Fin d, |x j| ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg (x i)) p) hterm (by positivity)
  rwa [← Real.rpow_mul (abs_nonneg (x i)), mul_one_div_cancel hp0.ne', Real.rpow_one] at hrpow

/-- Norm of a standard basis vector in `lpNorm p` for `1 ≤ p`. -/
theorem lpNorm_single {p : ℝ} (hp : 1 ≤ p) {d : ℕ} (i : Fin d) (a : ℝ) :
    lpNorm p (EuclideanSpace.single i a) = |a| := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [lpNorm_eq_sum hp0]
  have hsum : (∑ j : Fin d, |(EuclideanSpace.single i a) j| ^ p) = |a| ^ p := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj, Real.zero_rpow hp0.ne']
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum, ← Real.rpow_mul (abs_nonneg a), mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- Hölder norm comparison between `ℓ₂` and `ℓ_p` for `p ≥ 2`:
`‖x‖ ≤ (d : ℝ) ^ (1 / 2 - 1 / p) * lpNorm p x`. -/
theorem norm_le_rpow_mul_lpNorm {p : ℝ} (hp : 2 ≤ p) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * lpNorm p x := by
  have hp0 : 0 < p := by linarith
  have hq : 1 ≤ p / 2 := by linarith
  have hholder := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ)
    (f := fun i : Fin d ↦ |x i| ^ (2 : ℝ)) hq
    (fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) 2)
  simp only [Finset.card_univ, Fintype.card_fin] at hholder
  have hsum_eq : (∑ i : Fin d, (|x i| ^ (2 : ℝ)) ^ (p / 2)) = ∑ i : Fin d, |x i| ^ p := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (abs_nonneg (x i))]
    ring_nf
  rw [hsum_eq] at hholder
  have hlhs_nn : 0 ≤ (∑ i : Fin d, |x i| ^ (2 : ℝ)) ^ (p / 2) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) 2) _
  have hrpow := Real.rpow_le_rpow hlhs_nn hholder (by positivity : 0 ≤ 1 / p)
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) 2)] at hrpow
  have hexp1 : (p / 2) * (1 / p) = 1 / 2 := by field_simp
  rw [hexp1] at hrpow
  rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) p),
    ← Real.rpow_mul (Nat.cast_nonneg d)] at hrpow
  have hexp2 : (p / 2 - 1) * (1 / p) = 1 / 2 - 1 / p := by field_simp
  rw [hexp2, ← lpNorm_eq_sum hp0] at hrpow
  have hnorm2 : ‖x‖ = (∑ i : Fin d, |x i| ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_eq_rpow]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs]
  rwa [hnorm2]

/-- Closed `ℓ_p` ball of radius `ε` centered at `x`. -/
def lpClosedBall {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (p ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x' | lpNorm p (x' - x) ≤ ε}

@[simp]
theorem mem_lpClosedBall_iff {d : ℕ} {x x' : EuclideanSpace ℝ (Fin d)} {p ε : ℝ} :
    x' ∈ lpClosedBall x p ε ↔ lpNorm p (x' - x) ≤ ε :=
  Iff.rfl

@[simp]
theorem lpClosedBall_two_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    lpClosedBall x 2 ε = Metric.closedBall x ε := by
  ext x'
  simp [Metric.mem_closedBall, dist_eq_norm]

theorem self_mem_lpClosedBall {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (p : ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) : x ∈ lpClosedBall x p ε := by
  simpa [mem_lpClosedBall_iff, sub_self, lpNorm_zero] using hε

/-- For `p ≥ 2`, every closed `ℓ_p` ball of radius `ε` is contained in the closed `ℓ₂` ball of
radius `ε * d ^ (1 / 2 - 1 / p)`. -/
theorem lpClosedBall_subset_closedBall {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {p : ℝ}
    (hp : 2 ≤ p) (ε : ℝ) :
    lpClosedBall x p ε ⊆ Metric.closedBall x (ε * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) := by
  intro x' hx'
  rw [Metric.mem_closedBall, dist_eq_norm]
  have h1 : ‖x' - x‖ ≤ (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * lpNorm p (x' - x) :=
    norm_le_rpow_mul_lpNorm hp (x' - x)
  have h2 : (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * lpNorm p (x' - x) ≤
      (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * ε :=
    mul_le_mul_of_nonneg_left hx' (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  linarith

/-- Standard classification risk `P(h(x) * y ≤ 0)` (`\label{eq: SR}`). -/
noncomputable def standardRisk {E : Type*} [MeasurableSpace E] (P : Measure (E × ℝ))
    (h : E → ℝ) : ℝ :=
  P.real {q | h q.1 * q.2 ≤ 0}

/-- Definitional unfolding of `standardRisk`. -/
theorem standardRisk_def {E : Type*} [MeasurableSpace E] (P : Measure (E × ℝ)) (h : E → ℝ) :
    standardRisk P h = P.real {q | h q.1 * q.2 ≤ 0} :=
  rfl

/-- `standardRisk` depends on `h` only up to `P.fst`-almost-everywhere equality. -/
theorem standardRisk_congr_ae {E : Type*} [MeasurableSpace E] (P : Measure (E × ℝ))
    {h₁ h₂ : E → ℝ} (h : h₁ =ᵐ[P.fst] h₂) :
    standardRisk P h₁ = standardRisk P h₂ := by
  rw [standardRisk_def, standardRisk_def]
  obtain ⟨s, hs_sub, hs_meas, hs_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hpre : P (Prod.fst ⁻¹' s) = 0 := by
    rw [← Measure.fst_apply hs_meas, hs_zero]
  have hae : ∀ᵐ q ∂P, h₁ q.1 = h₂ q.1 := by
    rw [ae_iff]
    refine measure_mono_null (fun q hq ↦ ?_) hpre
    exact hs_sub hq
  exact measureReal_congr (hae.mono fun q hqq ↦ by
    simp [hqq])

/-- Adversarial classification risk under `ℓ₂` perturbations of radius `ε` (`\label{eq: AR}`). -/
noncomputable def adversarialRisk {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure (E × ℝ)) (ε : ℝ) (h : E → ℝ) : ℝ :=
  P.real {q | sInf ((fun x' ↦ h x' * q.2) '' Metric.closedBall q.1 ε) ≤ 0}

/-- Definitional unfolding of `adversarialRisk`. -/
theorem adversarialRisk_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure (E × ℝ)) (ε : ℝ) (h : E → ℝ) :
    adversarialRisk P ε h =
      P.real {q | sInf ((fun x' ↦ h x' * q.2) '' Metric.closedBall q.1 ε) ≤ 0} :=
  rfl

/-- Adversarial classification risk under `ℓ_p` perturbations of radius `ε` (`\label{eq: AR}`). -/
noncomputable def lpAdversarialRisk {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (p ε : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  P.real {q | sInf ((fun x' ↦ h x' * q.2) '' lpClosedBall q.1 p ε) ≤ 0}

/-- Definitional unfolding of `lpAdversarialRisk`. -/
theorem lpAdversarialRisk_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (p ε : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    lpAdversarialRisk P p ε h =
      P.real {q | sInf ((fun x' ↦ h x' * q.2) '' lpClosedBall q.1 p ε) ≤ 0} :=
  rfl

@[simp]
theorem lpAdversarialRisk_two_eq {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ε : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    lpAdversarialRisk P 2 ε h = adversarialRisk P ε h := by
  simp [lpAdversarialRisk_def, adversarialRisk_def]

/-- Boundary risk `AR(h) - SR(h)` under `ℓ₂` perturbations (`\label{eq: BR}`). -/
noncomputable def boundaryRisk {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure (E × ℝ)) (ε : ℝ) (h : E → ℝ) : ℝ :=
  adversarialRisk P ε h - standardRisk P h

/-- Definitional unfolding of `boundaryRisk`. -/
theorem boundaryRisk_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure (E × ℝ)) (ε : ℝ) (h : E → ℝ) :
    boundaryRisk P ε h = adversarialRisk P ε h - standardRisk P h :=
  rfl

/-- Boundary risk `AR_p(h) - SR(h)` under `ℓ_p` perturbations (`\label{eq: BR}`). -/
noncomputable def lpBoundaryRisk {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (p ε : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  lpAdversarialRisk P p ε h - standardRisk P h

/-- Definitional unfolding of `lpBoundaryRisk`. -/
theorem lpBoundaryRisk_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (p ε : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    lpBoundaryRisk P p ε h = lpAdversarialRisk P p ε h - standardRisk P h :=
  rfl

@[simp]
theorem lpBoundaryRisk_two_eq {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ε : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    lpBoundaryRisk P 2 ε h = boundaryRisk P ε h := by
  simp [lpBoundaryRisk_def, boundaryRisk_def]

private lemma sInf_ball_mul_le_zero_iff {E : Type*} {B : Set E} {x : E} (hx : x ∈ B)
    {h : E → ℝ} (hh : ∀ u, h u = 1 ∨ h u = -1) {y : ℝ} (hy : y = 1 ∨ y = -1) :
    sInf ((fun x' ↦ h x' * y) '' B) ≤ 0 ↔ ∃ x' ∈ B, h x' * y ≤ 0 := by
  have hne : ((fun x' ↦ h x' * y) '' B).Nonempty := ⟨h x * y, x, hx, rfl⟩
  have hbdd : BddBelow ((fun x' ↦ h x' * y) '' B) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨x', _, rfl⟩
    dsimp only
    rcases hh x' with hx' | hx' <;> rcases hy with hy' | hy' <;> rw [hx', hy'] <;> norm_num
  constructor
  · intro hinf
    by_contra hnot
    push Not at hnot
    have hge1 : ∀ r ∈ (fun x' ↦ h x' * y) '' B, (1 : ℝ) ≤ r := by
      rintro _ ⟨x', hx', rfl⟩
      have hpos := hnot x' hx'
      dsimp only
      rcases hh x' with hx'1 | hx'1 <;> rcases hy with hy1 | hy1
      · rw [hx'1, hy1]; norm_num
      · exfalso; rw [hx'1, hy1] at hpos; linarith
      · exfalso; rw [hx'1, hy1] at hpos; linarith
      · rw [hx'1, hy1]; norm_num
    have := le_csInf hne hge1
    linarith
  · rintro ⟨x', hx', hx'le⟩
    exact (csInf_le hbdd ⟨x', hx', rfl⟩).trans hx'le

private lemma boundaryRisk_eq_aux {E : Type*} [MeasurableSpace E]
    (P : Measure (E × ℝ)) [IsFiniteMeasure P] (B : E → Set E) (hB : ∀ x, x ∈ B x)
    {h : E → ℝ} (hm : Measurable h) (hh : ∀ x, h x = 1 ∨ h x = -1)
    (hy : ∀ᵐ q ∂P, q.2 = 1 ∨ q.2 = -1) :
    P.real {q | sInf ((fun x' ↦ h x' * q.2) '' B q.1) ≤ 0} - P.real {q | h q.1 * q.2 ≤ 0} =
      P.real {q | 0 ≤ h q.1 * q.2 ∧ sInf ((fun x' ↦ h q.1 * h x') '' B q.1) ≤ 0} := by
  set S₁ : Set (E × ℝ) := {q | h q.1 * q.2 ≤ 0}
  set S₂ : Set (E × ℝ) := {q | sInf ((fun x' ↦ h x' * q.2) '' B q.1) ≤ 0}
  have hS₁ : MeasurableSet S₁ :=
    measurableSet_le ((hm.comp measurable_fst).mul measurable_snd) measurable_const
  have hS₁₂ : S₁ ⊆ S₂ := by
    intro q (hq : h q.1 * q.2 ≤ 0)
    have hbdd : BddBelow ((fun x' ↦ h x' * q.2) '' B q.1) := by
      refine ⟨-|q.2|, ?_⟩
      rintro _ ⟨x', _, rfl⟩
      dsimp only
      rcases hh x' with hx' | hx'
      · rw [hx', one_mul]; exact neg_abs_le q.2
      · rw [hx', neg_one_mul]; exact neg_le_neg (le_abs_self q.2)
    exact (csInf_le hbdd ⟨q.1, hB q.1, rfl⟩).trans hq
  rw [← measureReal_sdiff hS₁₂ hS₁]
  refine measureReal_congr ?_
  filter_upwards [hy] with q hq
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_le, S₁, S₂]
  have hmem : q.1 ∈ B q.1 := hB q.1
  constructor
  · rintro ⟨hinf, hpos⟩
    have hq_eq : q.2 = h q.1 := by
      rcases hh q.1 with hx | hx <;> rcases hq with hy1 | hy1
      · rw [hx, hy1]
      · exfalso; rw [hx, hy1] at hpos; linarith
      · exfalso; rw [hx, hy1] at hpos; linarith
      · rw [hx, hy1]
    refine ⟨hpos.le, ?_⟩
    simp_rw [mul_comm (h q.1)]
    rw [sInf_ball_mul_le_zero_iff hmem hh (hh q.1)]
    rw [sInf_ball_mul_le_zero_iff hmem hh hq] at hinf
    rcases hinf with ⟨x', hx', hx'le⟩
    exact ⟨x', hx', by simpa [hq_eq] using hx'le⟩
  · rintro ⟨hnonneg, hinf⟩
    have hpos : 0 < h q.1 * q.2 := by
      rcases hh q.1 with hx | hx <;> rcases hq with hy1 | hy1
      · rw [hx, hy1]; norm_num
      · exfalso; rw [hx, hy1] at hnonneg; linarith
      · exfalso; rw [hx, hy1] at hnonneg; linarith
      · rw [hx, hy1]; norm_num
    have hq_eq : q.2 = h q.1 := by
      rcases hh q.1 with hx | hx <;> rcases hq with hy1 | hy1
      · rw [hx, hy1]
      · exfalso; rw [hx, hy1] at hpos; linarith
      · exfalso; rw [hx, hy1] at hpos; linarith
      · rw [hx, hy1]
    refine ⟨?_, hpos⟩
    simp_rw [mul_comm (h q.1)] at hinf
    rw [sInf_ball_mul_le_zero_iff hmem hh hq]
    rw [sInf_ball_mul_le_zero_iff hmem hh (hh q.1)] at hinf
    rcases hinf with ⟨x', hx', hx'le⟩
    exact ⟨x', hx', by simpa [hq_eq] using hx'le⟩

/-- Exact boundary risk identity (`\label{eq: BR}`): for any finite measure `P` supported on labels
`±1`, any measurable classifier `h : E → {±1}`, and `ε ≥ 0`,
`BR(h) = P(h(x) * y ≥ 0, inf_{x' ∈ B_ε(x)} h(x) * h(x') ≤ 0)`. -/
theorem boundaryRisk_eq {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure (E × ℝ)) [IsFiniteMeasure P] {ε : ℝ} (hε : 0 ≤ ε)
    {h : E → ℝ} (hm : Measurable h) (hh : ∀ x, h x = 1 ∨ h x = -1)
    (hy : ∀ᵐ q ∂P, q.2 = 1 ∨ q.2 = -1) :
    boundaryRisk P ε h =
      P.real {q | 0 ≤ h q.1 * q.2 ∧
        sInf ((fun x' ↦ h q.1 * h x') '' Metric.closedBall q.1 ε) ≤ 0} := by
  rw [boundaryRisk_def, adversarialRisk_def, standardRisk_def]
  exact boundaryRisk_eq_aux P (fun x ↦ Metric.closedBall x ε)
    (fun _ ↦ Metric.mem_closedBall_self hε) hm hh hy

/-- Exact `ℓ_p` boundary risk identity (`\label{eq: BR}`). -/
theorem lpBoundaryRisk_eq {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [IsFiniteMeasure P] (p : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hm : Measurable h) (hh : ∀ x, h x = 1 ∨ h x = -1)
    (hy : ∀ᵐ q ∂P, q.2 = 1 ∨ q.2 = -1) :
    lpBoundaryRisk P p ε h =
      P.real {q | 0 ≤ h q.1 * q.2 ∧
        sInf ((fun x' ↦ h q.1 * h x') '' lpClosedBall q.1 p ε) ≤ 0} := by
  rw [lpBoundaryRisk_def, lpAdversarialRisk_def, standardRisk_def]
  exact boundaryRisk_eq_aux P (fun x ↦ lpClosedBall x p ε)
    (fun x ↦ self_mem_lpClosedBall x p hε) hm hh hy

/-- Nonnegativity of `lpBoundaryRisk` for `ε ≥ 0`. -/
theorem lpBoundaryRisk_nonneg {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [IsFiniteMeasure P] (p : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hm : Measurable h) (hh : ∀ x, h x = 1 ∨ h x = -1)
    (hy : ∀ᵐ q ∂P, q.2 = 1 ∨ q.2 = -1) :
    0 ≤ lpBoundaryRisk P p ε h := by
  rw [lpBoundaryRisk_eq P p hε hm hh hy]
  exact measureReal_nonneg

/-- For `p ≥ 2`, `ℓ_p` boundary risk of radius `ε` is bounded above by `ℓ₂` boundary risk of
radius `ε * d ^ (1 / 2 - 1 / p)`. -/
theorem lpBoundaryRisk_le_boundaryRisk_mul {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [IsFiniteMeasure P] {p : ℝ} (hp : 2 ≤ p) {ε : ℝ} (hε : 0 ≤ ε)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ∀ x, h x = 1 ∨ h x = -1)
    (hy : ∀ᵐ q ∂P, q.2 = 1 ∨ q.2 = -1) :
    lpBoundaryRisk P p ε h ≤ boundaryRisk P (ε * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) h := by
  rw [lpBoundaryRisk_def, boundaryRisk_def]
  gcongr
  rw [lpAdversarialRisk_def, adversarialRisk_def, measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae (hy.mono fun q hq hinf ↦ ?_))
  simp only [Set.mem_ofPred_eq] at hinf ⊢
  have hmem_p : q.1 ∈ lpClosedBall q.1 p ε := self_mem_lpClosedBall q.1 p hε
  have hε2 : 0 ≤ ε * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) :=
    mul_nonneg hε (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  have hmem_2 : q.1 ∈ Metric.closedBall q.1 (ε * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) :=
    Metric.mem_closedBall_self hε2
  rw [sInf_ball_mul_le_zero_iff hmem_2 hh hq]
  rw [sInf_ball_mul_le_zero_iff hmem_p hh hq] at hinf
  rcases hinf with ⟨x', hx', hx'le⟩
  exact ⟨x', lpClosedBall_subset_closedBall q.1 hp ε hx', hx'le⟩

end BinarySignAndRisks

/-! ### Coordinatewise strictly monotone manifold maps -/

section CoordMap

/-- Entrywise application of `φ : ℝ → ℝ` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def coordMap (φ : ℝ → ℝ) {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ φ (u i))

/-- Definitional unfolding of `coordMap`. -/
theorem coordMap_def (φ : ℝ → ℝ) {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    coordMap φ u = WithLp.toLp 2 (fun i ↦ φ (u i)) :=
  rfl

@[simp]
theorem coordMap_apply (φ : ℝ → ℝ) {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    coordMap φ u i = φ (u i) :=
  rfl

@[simp]
theorem coordMap_id {d : ℕ} : coordMap (id : ℝ → ℝ) = (id : EuclideanSpace ℝ (Fin d) → _) := by
  ext u i
  simp

/-- Scalar inverse of `φ : ℝ → ℝ`. -/
noncomputable def coordInv (φ : ℝ → ℝ) : ℝ → ℝ :=
  Function.invFun φ

/-- Definitional unfolding of `coordInv`. -/
theorem coordInv_def (φ : ℝ → ℝ) : coordInv φ = Function.invFun φ :=
  rfl

@[simp]
theorem coordInv_id : coordInv (id : ℝ → ℝ) = id := by
  ext x
  exact Function.leftInverse_invFun Function.injective_id x

/-- Mean-value slope lower bound when `deriv φ ≥ c` everywhere. -/
theorem mul_sub_le_sub_of_le_deriv {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ}
    (hc : ∀ t, c ≤ deriv φ t) {a b : ℝ} (hab : a ≤ b) :
    c * (b - a) ≤ φ b - φ a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hlt hφ.continuous.continuousOn
    (fun t _ ↦ (hφ t).hasDerivAt)
  have hle : c ≤ (φ b - φ a) / (b - a) := hξ ▸ hc ξ
  have hba : 0 < b - a := sub_pos.mpr hlt
  exact (le_div_iff₀ hba).mp hle

/-- If `deriv φ ≥ c > 0` everywhere, then `φ` is strictly increasing. -/
theorem strictMono_of_le_deriv {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t) : StrictMono φ := by
  intro a b hab
  have h := mul_sub_le_sub_of_le_deriv hφ hc hab.le
  have hpos : 0 < c * (b - a) := mul_pos hc0 (sub_pos.mpr hab)
  linarith

/-- If `deriv φ ≥ c > 0` everywhere, then `φ : ℝ → ℝ` is surjective. -/
theorem surjective_of_le_deriv {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t) : Function.Surjective φ := by
  intro y
  set M : ℝ := |y - φ 0| / c + 1
  have hM : 0 < M := by positivity
  have hlo : φ (-M) ≤ y := by
    have h1 := mul_sub_le_sub_of_le_deriv hφ hc (by linarith : -M ≤ 0)
    have h2 : c * M = |y - φ 0| + c := by
      simp only [M, mul_add, mul_div_cancel₀ _ hc0.ne', mul_one]
    have h3 : φ 0 - y ≤ |y - φ 0| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith
  have hhi : y ≤ φ M := by
    have h1 := mul_sub_le_sub_of_le_deriv hφ hc (by linarith : 0 ≤ M)
    have h2 : c * M = |y - φ 0| + c := by
      simp only [M, mul_add, mul_div_cancel₀ _ hc0.ne', mul_one]
    have h3 : y - φ 0 ≤ |y - φ 0| := le_abs_self _
    linarith
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hφ.continuous.continuousOn
    ⟨hlo, hhi⟩
  exact ⟨t, ht⟩

theorem coordInv_apply_self {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t) (t : ℝ) :
    coordInv φ (φ t) = t :=
  Function.leftInverse_invFun (strictMono_of_le_deriv hφ hc0 hc).injective t

theorem apply_coordInv_self {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t) (y : ℝ) :
    φ (coordInv φ y) = y :=
  Function.rightInverse_invFun (surjective_of_le_deriv hφ hc0 hc) y

theorem coordInv_coordMap {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t) {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    coordMap (coordInv φ) (coordMap φ u) = u := by
  ext i
  simp [coordInv_apply_self hφ hc0 hc]

theorem coordMap_coordInv {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    coordMap φ (coordMap (coordInv φ) x) = x := by
  ext i
  simp [apply_coordInv_self hφ hc0 hc]

/-- `coordInv φ` is `c⁻¹`-Lipschitz on `ℝ`. -/
theorem abs_coordInv_sub_le {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t) (u v : ℝ) :
    |coordInv φ u - coordInv φ v| ≤ c⁻¹ * |u - v| := by
  set a := coordInv φ u
  set b := coordInv φ v
  have ha : φ a = u := apply_coordInv_self hφ hc0 hc u
  have hb : φ b = v := apply_coordInv_self hφ hc0 hc v
  have hmul : c * |a - b| ≤ |u - v| := by
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, ← ha, ← hb, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr ((strictMono_of_le_deriv hφ hc0 hc).monotone hab))]
      exact mul_sub_le_sub_of_le_deriv hφ hc hab
    · rw [abs_of_nonneg (sub_nonneg.mpr hba), ← ha, ← hb, abs_sub_comm,
        abs_of_nonpos (sub_nonpos.mpr ((strictMono_of_le_deriv hφ hc0 hc).monotone hba)), neg_sub]
      exact mul_sub_le_sub_of_le_deriv hφ hc hba
  have hinv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc0.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul] at hinv

theorem continuous_coordInv {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t) : Continuous (coordInv φ) := by
  refine LipschitzWith.continuous (K := Real.toNNReal c⁻¹) ?_
  intro u v
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (inv_nonneg.mpr hc0.le), ← ENNReal.ofReal_mul (inv_nonneg.mpr hc0.le)]
  exact ENNReal.ofReal_le_ofReal (abs_coordInv_sub_le hφ hc0 hc u v)

@[fun_prop]
theorem measurable_coordInv {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t) : Measurable (coordInv φ) :=
  (continuous_coordInv hφ hc0 hc).measurable

theorem continuous_coordMap {φ : ℝ → ℝ} (hφ : Continuous φ) (d : ℕ) :
    Continuous (coordMap φ (d := d)) := by
  have h : coordMap φ (d := d) = fun u ↦ WithLp.toLp 2 (fun i ↦ φ (u i)) := by
    ext u i; rfl
  rw [h]
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ hφ.comp (PiLp.continuous_apply 2 _ i))

@[fun_prop]
theorem measurable_coordMap {φ : ℝ → ℝ} (hφ : Measurable φ) (d : ℕ) :
    Measurable (coordMap φ (d := d)) := by
  have h : coordMap φ (d := d) = fun u ↦ WithLp.toLp 2 (fun i ↦ φ (u i)) := by
    ext u i; rfl
  rw [h]
  exact (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ hφ.comp (PiLp.continuous_apply 2 _ i).measurable)

/-- Entrywise inverse maps an `ℓ₂` ball of radius `ε` into an `ℓ₂` ball of radius `ε / c`. -/
theorem norm_coordMap_coordInv_sub_le {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t) {d : ℕ}
    (u x : EuclideanSpace ℝ (Fin d)) :
    ‖coordMap (coordInv φ) u - coordMap (coordInv φ) x‖ ≤ c⁻¹ * ‖u - x‖ := by
  have hsq : ‖coordMap (coordInv φ) u - coordMap (coordInv φ) x‖ ^ 2 ≤ (c⁻¹ * ‖u - x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change ‖(coordMap (coordInv φ) u - coordMap (coordInv φ) x).ofLp i‖ ^ 2 ≤
      c⁻¹ ^ 2 * ‖(u - x).ofLp i‖ ^ 2
    have h1 : (coordMap (coordInv φ) u - coordMap (coordInv φ) x).ofLp i =
        coordInv φ (u i) - coordInv φ (x i) := rfl
    have h2 : (u - x).ofLp i = u i - x i := rfl
    rw [h1, h2, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_pow]
    have ha : 0 ≤ |coordInv φ (u i) - coordInv φ (x i)| := abs_nonneg _
    have hb : 0 ≤ c⁻¹ * |u i - x i| := mul_nonneg (inv_nonneg.mpr hc0.le) (abs_nonneg _)
    exact sq_le_sq' (by linarith) (abs_coordInv_sub_le hφ hc0 hc (u i) (x i))
  exact le_of_sq_le_sq hsq (mul_nonneg (inv_nonneg.mpr hc0.le) (norm_nonneg _))

end CoordMap

/-! ### Minimum nonzero singular value and Moore–Penrose identities -/

section SingularValueAndPinv

/-- Smallest nonzero singular value `σ_min(W)` of a matrix `W : Matrix (Fin d) (Fin k) ℝ`. -/
noncomputable def minSingularValue {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  (W.toEuclideanLin).singularValues
    (Module.finrank ℝ (LinearMap.range W.toEuclideanLin) - 1)

/-- Definitional unfolding of `minSingularValue`. -/
theorem minSingularValue_def {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) :
    minSingularValue W =
      (W.toEuclideanLin).singularValues
        (Module.finrank ℝ (LinearMap.range W.toEuclideanLin) - 1) :=
  rfl

/-- For an injective (tall full-column-rank) matrix `W`, `W.toEuclideanLin` is injective. -/
theorem injective_toEuclideanLin_of_injective_mulVec {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : Function.Injective W.mulVec) : Function.Injective W.toEuclideanLin := by
  intro u v huv
  ext i
  have h1 : W.mulVec u.ofLp = W.mulVec v.ofLp := by
    simpa [Matrix.toLin'_apply] using congrArg WithLp.ofLp huv
  exact congrFun (hW h1) i

/-- Tall full-column-rank matrix `W : Matrix (Fin d) (Fin k) ℝ` with `k ≥ 1` forces `0 < d`. -/
theorem neZero_rows_of_injective_mulVec {d k : ℕ} [NeZero k] {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : Function.Injective W.mulVec) : NeZero d := by
  refine ⟨fun hd ↦ ?_⟩
  subst hd
  have hinj := injective_toEuclideanLin_of_injective_mulVec hW
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [finrank_euclideanSpace_fin] at hle
  exact absurd hle (not_le_of_gt (NeZero.pos k))

/-- For a tall full-column-rank matrix `W` with `k ≥ 1`, `minSingularValue W > 0`. -/
theorem minSingularValue_pos {d k : ℕ} [NeZero k] {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : Function.Injective W.mulVec) : 0 < minSingularValue W := by
  have hinj : Function.Injective W.toEuclideanLin :=
    injective_toEuclideanLin_of_injective_mulVec hW
  have hrange : Module.finrank ℝ (LinearMap.range W.toEuclideanLin) = k := by
    have := LinearMap.finrank_range_add_finrank_ker W.toEuclideanLin
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, finrank_euclideanSpace_fin] at this
    exact this
  rw [minSingularValue_def, hrange]
  have hk : 0 < k := NeZero.pos k
  exact (LinearMap.injective_iff_forall_lt_finrank_singularValues_pos W.toEuclideanLin).mp hinj
    (k - 1) (by rw [finrank_euclideanSpace_fin]; omega)

/-- Rayleigh quotient lower bound: `minSingularValue W * ‖u‖ ≤ ‖W.toEuclideanLin u‖` for any
tall full-column-rank matrix `W : Matrix (Fin d) (Fin k) ℝ`. -/
theorem minSingularValue_mul_norm_le {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : Function.Injective W.mulVec) (u : EuclideanSpace ℝ (Fin k)) :
    minSingularValue W * ‖u‖ ≤ ‖W.toEuclideanLin u‖ := by
  have hinj : Function.Injective W.toEuclideanLin :=
    injective_toEuclideanLin_of_injective_mulVec hW
  have hrange : Module.finrank ℝ (LinearMap.range W.toEuclideanLin) = k := by
    have := LinearMap.finrank_range_add_finrank_ker W.toEuclideanLin
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, finrank_euclideanSpace_fin] at this
    exact this
  have hmin_eq : minSingularValue W = (W.toEuclideanLin).singularValues (k - 1) := by
    rw [minSingularValue_def, hrange]
  set T := W.toEuclideanLin
  set H := LinearMap.adjoint T ∘ₗ T
  have hH : H.IsSymmetric := T.isSymmetric_adjoint_comp_self
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  set b := hH.eigenvectorBasis hn
  have hsq : (minSingularValue W * ‖u‖) ^ 2 ≤ ‖T u‖ ^ 2 := by
    rw [mul_pow, ← b.repr.norm_map u, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    have hTu_sq : ‖T u‖ ^ 2 = ∑ i : Fin k, hH.eigenvalues hn i * ‖(b.repr u).ofLp i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right]
      have hHu : ⟪u, LinearMap.adjoint T (T u)⟫ = ⟪u, H u⟫ := rfl
      rw [hHu, ← b.repr.inner_map_map u (H u), PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := hH.eigenvectorBasis_apply_self_apply hn u i
      change (b.repr (H u)).ofLp i = hH.eigenvalues hn i * (b.repr u).ofLp i at hi
      simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, hi]
      ring
    rw [hTu_sq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← T.sq_singularValues_fin hn i, hmin_eq]
    have hk : (i : ℕ) ≤ k - 1 := Nat.le_pred_of_lt i.isLt
    exact pow_le_pow_left₀ (T.singularValues_nonneg (k - 1)) (T.singularValues_antitone hk) 2
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- For injective `W.mulVec`, `Wᵀ * W` is invertible (`IsUnit (Wᵀ * W)`). -/
theorem isUnit_transpose_mul_self_of_injective {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : Function.Injective W.mulVec) : IsUnit (Wᵀ * W) := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective W).mpr hW

/-- Full-column-rank pseudoinverse formula `(W * Wᵀ).pinv * W = W * (Wᵀ * W)⁻¹`. -/
theorem pinv_mul_self_mul_eq {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : Function.Injective W.mulVec) :
    (W * Wᵀ).pinv * W = W * (Wᵀ * W)⁻¹ := by
  have hL : W.rank = Fintype.card (Fin k) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card W).mp
      ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective W).mpr hW)
  have hR : Wᵀ.rank = Fintype.card (Fin k) := by
    rw [Matrix.rank_transpose, hL]
  have hmp : Matrix.IsMoorePenroseInverse (W * Wᵀ)
      (Wᵀᴴ * (Wᵀ * Wᵀᴴ)⁻¹ * (Wᴴ * W)⁻¹ * Wᴴ) :=
    Matrix.isMoorePenroseInverse_of_full_rank_mul rfl hL hR
  have hpinv : (W * Wᵀ).pinv = W * (Wᵀ * W)⁻¹ * (Wᵀ * W)⁻¹ * Wᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      hmp.eq_pinv.symm
  have hunit : IsUnit (Wᵀ * W).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_injective hW)
  calc (W * Wᵀ).pinv * W
      = W * (Wᵀ * W)⁻¹ * ((Wᵀ * W)⁻¹ * (Wᵀ * W)) := by
          rw [hpinv]
          simp only [Matrix.mul_assoc]
    _ = W * (Wᵀ * W)⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]

/-- Left-inverse identity `Wᵀ * ((W * Wᵀ).pinv * W) = 1` for tall full-rank `W`. -/
theorem transpose_mul_pinv_mul_self {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : Function.Injective W.mulVec) :
    Wᵀ * ((W * Wᵀ).pinv * W) = 1 := by
  have hunit : IsUnit (Wᵀ * W).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_injective hW)
  rw [pinv_mul_self_mul_eq hW, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit]

/-- Inner product identity `⟪x, ((W * Wᵀ).pinv * W).toEuclideanLin μ⟫ =
⟪((Wᵀ * W)⁻¹ * Wᵀ).toEuclideanLin x, μ⟫` for tall full-rank `W`. -/
theorem inner_pinv_mul_self_mulVec {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : Function.Injective W.mulVec) (x : EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin k)) :
    ⟪x, ((W * Wᵀ).pinv * W).toEuclideanLin μ⟫ =
      ⟪((Wᵀ * W)⁻¹ * Wᵀ).toEuclideanLin x, μ⟫ := by
  have hsymm : (Wᵀ * W).IsSymm := by
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  have hT : ((W * Wᵀ).pinv * W)ᵀ = (Wᵀ * W)⁻¹ * Wᵀ := by
    rw [pinv_mul_self_mul_eq hW, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hsymm.eq]
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, hT]

/-- Norm bound `‖((W * Wᵀ).pinv * W).toEuclideanLin v‖ ≤ ‖v‖ / minSingularValue W` for any
tall full-rank matrix `W : Matrix (Fin d) (Fin k) ℝ` with `k ≥ 1`. -/
theorem norm_pinv_mul_self_mulVec_le {d k : ℕ} [NeZero k] {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : Function.Injective W.mulVec) (v : EuclideanSpace ℝ (Fin k)) :
    ‖((W * Wᵀ).pinv * W).toEuclideanLin v‖ ≤ ‖v‖ / minSingularValue W := by
  set α : EuclideanSpace ℝ (Fin k) := ((Wᵀ * W)⁻¹).toEuclideanLin v
  set γ : EuclideanSpace ℝ (Fin d) := ((W * Wᵀ).pinv * W).toEuclideanLin v
  have hγ_eq : γ = W.toEuclideanLin α := by
    simp only [γ, α, pinv_mul_self_mul_eq hW, Matrix.toLpLin_mul_same 2, LinearMap.comp_apply]
  rcases eq_or_ne α 0 with hα0 | hαne
  · have hγ0 : γ = 0 := by rw [hγ_eq, hα0, map_zero]
    rw [hγ0, norm_zero]
    exact div_nonneg (norm_nonneg v) (minSingularValue_pos hW).le
  · have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hαne
    have hσ_pos : 0 < minSingularValue W := minSingularValue_pos hW
    have hunit : IsUnit (Wᵀ * W).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_injective hW)
    have hWTWα : (Wᵀ * W).toEuclideanLin α = v := by
      simp only [α, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same 2,
        Matrix.mul_nonsing_inv _ hunit, Matrix.toLpLin_one 2, LinearMap.id_apply]
    have hγ_sq : ‖γ‖ ^ 2 ≤ ‖α‖ * ‖v‖ := by
      calc ‖γ‖ ^ 2
          = ⟪W.toEuclideanLin α, W.toEuclideanLin α⟫ := by
              rw [hγ_eq, real_inner_self_eq_norm_sq]
        _ = ⟪α, Wᵀ.toEuclideanLin (W.toEuclideanLin α)⟫ := by
              rw [← Matrix.conjTranspose_eq_transpose_of_trivial W,
                Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
        _ = ⟪α, v⟫ := by
              rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same 2, hWTWα]
        _ ≤ ‖α‖ * ‖v‖ := real_inner_le_norm α v
    have hlower : minSingularValue W * ‖α‖ ≤ ‖γ‖ := by
      simpa [hγ_eq] using minSingularValue_mul_norm_le hW α
    have hα_le : ‖α‖ ≤ ‖v‖ / minSingularValue W ^ 2 := by
      have h1 : minSingularValue W ^ 2 * ‖α‖ ^ 2 ≤ ‖α‖ * ‖v‖ :=
        (mul_pow (minSingularValue W) ‖α‖ 2 ▸ pow_le_pow_left₀
          (mul_nonneg hσ_pos.le (norm_nonneg α)) hlower 2).trans hγ_sq
      have h2 : (minSingularValue W ^ 2 * ‖α‖) * ‖α‖ ≤ ‖v‖ * ‖α‖ := by
        linarith [show (minSingularValue W ^ 2 * ‖α‖) * ‖α‖ = minSingularValue W ^ 2 * ‖α‖ ^ 2
          by ring, show ‖v‖ * ‖α‖ = ‖α‖ * ‖v‖ by ring]
      have h3 : minSingularValue W ^ 2 * ‖α‖ ≤ ‖v‖ := le_of_mul_le_mul_right h2 hα_pos
      exact (le_div_iff₀' (sq_pos_of_pos hσ_pos)).mpr h3
    have hγ_sq2 : ‖γ‖ ^ 2 ≤ (‖v‖ / minSingularValue W) ^ 2 := by
      calc ‖γ‖ ^ 2
          ≤ ‖α‖ * ‖v‖ := hγ_sq
        _ ≤ (‖v‖ / minSingularValue W ^ 2) * ‖v‖ :=
            mul_le_mul_of_nonneg_right hα_le (norm_nonneg v)
        _ = (‖v‖ / minSingularValue W) ^ 2 := by ring
    exact le_of_sq_le_sq hγ_sq2 (div_nonneg (norm_nonneg v) hσ_pos.le)

end SingularValueAndPinv

/-! ### Data-generating probability laws for latent GMM and GLM -/

section GenerativeLaws

/-- Latent Gaussian Markov kernel mapping `y : ℝ` to `N(y • μ, I_k)`. -/
noncomputable def gmmZKernel {k : ℕ} (μ : EuclideanSpace ℝ (Fin k)) :
    ProbabilityTheory.Kernel ℝ (EuclideanSpace ℝ (Fin k)) :=
  ⟨fun y ↦ multivariateGaussian (y • μ) (1 : Matrix (Fin k) (Fin k) ℝ),
    measurable_multivariateGaussian.comp
      ((continuous_id.smul continuous_const).measurable.prodMk measurable_const)⟩

private instance isMarkovKernel_gmmZKernel {k : ℕ} (μ : EuclideanSpace ℝ (Fin k)) :
    ProbabilityTheory.IsMarkovKernel (gmmZKernel μ) :=
  ⟨fun y ↦ by
    change IsProbabilityMeasure (multivariateGaussian (y • μ) (1 : Matrix (Fin k) (Fin k) ℝ))
    infer_instance⟩

/-- Joint probability law of `(x, y)` under the latent Gaussian mixture model
(`\label{eq: gaussian-mix}`): `y ~ Bern(π, {+1, -1})`, `z ~ N(y μ, I_k)`, `x = φ(W z)`. -/
noncomputable def gmmJointMeasure {d k : ℕ} (π : unitInterval) (W : Matrix (Fin d) (Fin k) ℝ)
    (φ : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin k)) :
    Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  ((Ber((1 : ℝ), -1, π) : Measure ℝ) ⊗ₘ gmmZKernel μ).map
    (fun q ↦ (coordMap φ (W.toEuclideanLin q.2), q.1))

/-- Definitional unfolding of `gmmJointMeasure`. -/
theorem gmmJointMeasure_def {d k : ℕ} (π : unitInterval) (W : Matrix (Fin d) (Fin k) ℝ)
    (φ : ℝ → ℝ) (μ : EuclideanSpace ℝ (Fin k)) :
    gmmJointMeasure π W φ μ =
      ((Ber((1 : ℝ), -1, π) : Measure ℝ) ⊗ₘ gmmZKernel μ).map
        (fun q ↦ (coordMap φ (W.toEuclideanLin q.2), q.1)) :=
  rfl

/-- `gmmJointMeasure` is a probability measure whenever `φ` is measurable. -/
theorem isProbabilityMeasure_gmmJointMeasure {d k : ℕ} (π : unitInterval)
    (W : Matrix (Fin d) (Fin k) ℝ) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (μ : EuclideanSpace ℝ (Fin k)) :
    IsProbabilityMeasure (gmmJointMeasure π W φ μ) := by
  have hm : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin k) ↦
      (coordMap φ (W.toEuclideanLin q.2), q.1)) :=
    ((measurable_coordMap hφ d).comp
      ((LinearMap.continuous_of_finiteDimensional W.toEuclideanLin).measurable.comp
        measurable_snd)).prodMk measurable_fst
  refine ⟨?_⟩
  rw [gmmJointMeasure_def, Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]

private lemma measurable_gmmProd {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (y : ℝ) :
    Measurable (fun z : EuclideanSpace ℝ (Fin k) ↦
      (coordMap φ (W.toEuclideanLin z), y)) :=
  ((measurable_coordMap hφ d).comp
    (LinearMap.continuous_of_finiteDimensional W.toEuclideanLin).measurable).prodMk
    measurable_const

/-- Explicit two-component decomposition of `gmmJointMeasure`. -/
theorem gmmJointMeasure_eq {d k : ℕ} (π : unitInterval) (W : Matrix (Fin d) (Fin k) ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (μ : EuclideanSpace ℝ (Fin k)) :
    gmmJointMeasure π W φ μ =
      ENNReal.ofReal (π : ℝ) • (multivariateGaussian μ (1 : Matrix (Fin k) (Fin k) ℝ)).map
        (fun z ↦ (coordMap φ (W.toEuclideanLin z), (1 : ℝ))) +
      ENNReal.ofReal (1 - (π : ℝ)) •
        (multivariateGaussian (-μ) (1 : Matrix (Fin k) (Fin k) ℝ)).map
        (fun z ↦ (coordMap φ (W.toEuclideanLin z), (-1 : ℝ))) := by
  have hW : Measurable W.toEuclideanLin :=
    (LinearMap.continuous_of_finiteDimensional W.toEuclideanLin).measurable
  have hmap : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin k) ↦
      (coordMap φ (W.toEuclideanLin q.2), q.1)) :=
    ((measurable_coordMap hφ d).comp (hW.comp measurable_snd)).prodMk measurable_fst
  have hm1 := measurable_gmmProd W hφ 1
  have hm2 := measurable_gmmProd W hφ (-1)
  have hk1 : gmmZKernel μ 1 = multivariateGaussian μ (1 : Matrix (Fin k) (Fin k) ℝ) := by
    rw [gmmZKernel]
    change multivariateGaussian ((1 : ℝ) • μ) 1 = _
    rw [one_smul]
  have hk2 : gmmZKernel μ (-1) = multivariateGaussian (-μ) (1 : Matrix (Fin k) (Fin k) ℝ) := by
    rw [gmmZKernel]
    change multivariateGaussian ((-1 : ℝ) • μ) 1 = _
    rw [neg_one_smul]
  ext s hs
  rw [gmmJointMeasure_def, Measure.map_apply hmap hs, Measure.compProd_apply (hmap hs)]
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.map_apply hm1 hs, Measure.map_apply hm2 hs]
  rw [bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, ENNReal.smul_def, ENNReal.smul_def,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal]
  simp [hk1, hk2, preimage_preimage, unitInterval.coe_symm_eq]

/-- Almost every label `y` under `gmmJointMeasure` lies in `{1, -1}`. -/
theorem ae_snd_gmmJointMeasure {d k : ℕ} (π : unitInterval) (W : Matrix (Fin d) (Fin k) ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (μ : EuclideanSpace ℝ (Fin k)) :
    ∀ᵐ q ∂gmmJointMeasure π W φ μ, q.2 = 1 ∨ q.2 = -1 := by
  have hm1 := measurable_gmmProd W hφ 1
  have hm2 := measurable_gmmProd W hφ (-1)
  have hs : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × ℝ | ¬ (q.2 = 1 ∨ q.2 = -1)} :=
    ((measurableSet_eq_fun measurable_snd measurable_const).union
      (measurableSet_eq_fun measurable_snd measurable_const)).compl
  rw [ae_iff, gmmJointMeasure_eq π W hφ μ, add_apply, smul_apply, smul_apply,
    Measure.map_apply hm1 hs, Measure.map_apply hm2 hs]
  simp

/-- Measure of a measurable set under `gmmJointMeasure`. -/
theorem measureReal_gmmJointMeasure {d k : ℕ} (π : unitInterval) (W : Matrix (Fin d) (Fin k) ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (μ : EuclideanSpace ℝ (Fin k))
    {S : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hS : MeasurableSet S) :
    (gmmJointMeasure π W φ μ).real S =
      (π : ℝ) * (multivariateGaussian μ (1 : Matrix (Fin k) (Fin k) ℝ)).real
        {z | (coordMap φ (W.toEuclideanLin z), (1 : ℝ)) ∈ S} +
      (1 - (π : ℝ)) * (multivariateGaussian (-μ) (1 : Matrix (Fin k) (Fin k) ℝ)).real
        {z | (coordMap φ (W.toEuclideanLin z), (-1 : ℝ)) ∈ S} := by
  have hm1 := measurable_gmmProd W hφ 1
  have hm2 := measurable_gmmProd W hφ (-1)
  rw [gmmJointMeasure_eq π W hφ μ, measureReal_def]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal π.2.1, ENNReal.toReal_ofReal (sub_nonneg.mpr π.2.2),
    ← measureReal_def, ← measureReal_def,
    map_measureReal_apply hm1 hS, map_measureReal_apply hm2 hS]
  rfl

/-- Conditional distribution of `(φ(W z), y)` given latent vector `z` in the GLM. -/
noncomputable def glmYKernel {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)
    (φ : ℝ → ℝ) (f : ℝ → ℝ) (β : EuclideanSpace ℝ (Fin k))
    (z : EuclideanSpace ℝ (Fin k)) :
    Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (Ber((1 : ℝ), -1, Set.projIcc 0 1 zero_le_one (f ⟪z, β⟫)) : Measure ℝ).map
    (fun y ↦ (coordMap φ (W.toEuclideanLin z), y))

private lemma glmYKernel_eq {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)
    (φ : ℝ → ℝ) (f : ℝ → ℝ) (β : EuclideanSpace ℝ (Fin k))
    (z : EuclideanSpace ℝ (Fin k)) :
    glmYKernel W φ f β z =
      ENNReal.ofReal (Set.projIcc 0 1 zero_le_one (f ⟪z, β⟫) : ℝ) •
        Measure.dirac (coordMap φ (W.toEuclideanLin z), (1 : ℝ)) +
      ENNReal.ofReal (1 - (Set.projIcc 0 1 zero_le_one (f ⟪z, β⟫) : ℝ)) •
        Measure.dirac (coordMap φ (W.toEuclideanLin z), (-1 : ℝ)) := by
  rw [glmYKernel, bernoulliMeasure_def]
  have hm : Measurable (fun y : ℝ ↦ (coordMap φ (W.toEuclideanLin z), y)) :=
    measurable_const.prodMk measurable_id
  have h1 : ((unitInterval.toNNReal (Set.projIcc 0 1 zero_le_one (f ⟪z, β⟫)) : ℝ≥0) : ℝ) =
      (Set.projIcc 0 1 zero_le_one (f ⟪z, β⟫) : ℝ) := rfl
  have h2 : ((unitInterval.toNNReal
      (unitInterval.symm (Set.projIcc 0 1 zero_le_one (f ⟪z, β⟫))) : ℝ≥0) : ℝ) =
      1 - (Set.projIcc 0 1 zero_le_one (f ⟪z, β⟫) : ℝ) :=
    unitInterval.coe_symm_eq _
  rw [Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable, Measure.map_dirac (1 : ℝ),
    Measure.map_dirac (-1 : ℝ), ENNReal.smul_def, ENNReal.smul_def,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, h1, h2]

private lemma measurable_glmYKernel {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {f : ℝ → ℝ} (hf : Measurable f)
    (β : EuclideanSpace ℝ (Fin k)) :
    Measurable (glmYKernel W φ f β) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [glmYKernel_eq, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  have hG : Measurable (fun z : EuclideanSpace ℝ (Fin k) ↦ coordMap φ (W.toEuclideanLin z)) :=
    (measurable_coordMap hφ d).comp
      (LinearMap.continuous_of_finiteDimensional W.toEuclideanLin).measurable
  have hp : Measurable (fun z : EuclideanSpace ℝ (Fin k) ↦
      (Set.projIcc 0 1 zero_le_one (f ⟪z, β⟫) : ℝ)) :=
    continuous_subtype_val.measurable.comp (continuous_projIcc.measurable.comp
      (hf.comp (continuous_id.inner continuous_const).measurable))
  have hi1 : Measurable (fun z : EuclideanSpace ℝ (Fin k) ↦
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (coordMap φ (W.toEuclideanLin z), (1 : ℝ))) :=
    measurable_const.indicator ((hG.prodMk measurable_const) hs)
  have hi2 : Measurable (fun z : EuclideanSpace ℝ (Fin k) ↦
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (coordMap φ (W.toEuclideanLin z), (-1 : ℝ))) :=
    measurable_const.indicator ((hG.prodMk measurable_const) hs)
  exact ((ENNReal.measurable_ofReal.comp hp).mul hi1).add
    ((ENNReal.measurable_ofReal.comp (measurable_const.sub hp)).mul hi2)

/-- Joint probability law of `(x, y)` under the latent generalized linear model
(`\label{eq: generative}`): `z ~ N(0, I_k)`, `x = φ(W z)`, `y = +1` w.p. `f(z^T β)` and
`y = -1` w.p. `1 - f(z^T β)`. -/
noncomputable def glmJointMeasure {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)
    (φ : ℝ → ℝ) (f : ℝ → ℝ) (β : EuclideanSpace ℝ (Fin k)) :
    Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (1 : Matrix (Fin k) (Fin k) ℝ)).bind
    (glmYKernel W φ f β)

/-- Definitional unfolding of `glmJointMeasure`. -/
theorem glmJointMeasure_def {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)
    (φ : ℝ → ℝ) (f : ℝ → ℝ) (β : EuclideanSpace ℝ (Fin k)) :
    glmJointMeasure W φ f β =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (1 : Matrix (Fin k) (Fin k) ℝ)).bind
        (glmYKernel W φ f β) :=
  rfl

/-- `glmJointMeasure` is a probability measure whenever `φ` and `f` are measurable. -/
theorem isProbabilityMeasure_glmJointMeasure {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {f : ℝ → ℝ} (hf : Measurable f)
    (β : EuclideanSpace ℝ (Fin k)) :
    IsProbabilityMeasure (glmJointMeasure W φ f β) := by
  refine ⟨?_⟩
  rw [glmJointMeasure_def, Measure.bind_apply MeasurableSet.univ
    (measurable_glmYKernel W hφ hf β).aemeasurable]
  have huniv : ∀ z : EuclideanSpace ℝ (Fin k), glmYKernel W φ f β z univ = 1 := by
    intro z
    have hm : Measurable (fun y : ℝ ↦ (coordMap φ (W.toEuclideanLin z), y)) :=
      measurable_const.prodMk measurable_id
    rw [glmYKernel, Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]
  simp [huniv]

/-- Almost every label `y` under `glmJointMeasure` lies in `{1, -1}`. -/
theorem ae_snd_glmJointMeasure {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {f : ℝ → ℝ} (hf : Measurable f)
    (β : EuclideanSpace ℝ (Fin k)) :
    ∀ᵐ q ∂glmJointMeasure W φ f β, q.2 = 1 ∨ q.2 = -1 := by
  rw [ae_iff, glmJointMeasure_def]
  have hmeas : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × ℝ | ¬ (q.2 = 1 ∨ q.2 = -1)} :=
    ((measurableSet_eq_fun measurable_snd measurable_const).union
      (measurableSet_eq_fun measurable_snd measurable_const)).compl
  rw [Measure.bind_apply hmeas (measurable_glmYKernel W hφ hf β).aemeasurable]
  have hzero : ∀ z : EuclideanSpace ℝ (Fin k),
      glmYKernel W φ f β z {q : EuclideanSpace ℝ (Fin d) × ℝ | ¬ (q.2 = 1 ∨ q.2 = -1)} = 0 := by
    intro z
    rw [glmYKernel_eq]
    simp
  simp_rw [not_or] at hzero
  simp [hzero]

/-- Real measure of a measurable set under `glmJointMeasure`. -/
theorem measureReal_glmJointMeasure {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {f : ℝ → ℝ} (hf : Measurable f)
    (hf01 : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1) (β : EuclideanSpace ℝ (Fin k))
    {S : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hS : MeasurableSet S) :
    (glmJointMeasure W φ f β).real S =
      ∫ z, (S.indicator (fun _ ↦ f ⟪z, β⟫) (coordMap φ (W.toEuclideanLin z), (1 : ℝ)) +
        S.indicator (fun _ ↦ 1 - f ⟪z, β⟫) (coordMap φ (W.toEuclideanLin z), (-1 : ℝ)))
        ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (1 : Matrix (Fin k) (Fin k) ℝ) := by
  classical
  let μZ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (1 : Matrix (Fin k) (Fin k) ℝ)
  let g1 : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun z ↦ (coordMap φ (W.toEuclideanLin z), (1 : ℝ))
  let g2 : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun z ↦ (coordMap φ (W.toEuclideanLin z), (-1 : ℝ))
  have hG : Measurable (fun z : EuclideanSpace ℝ (Fin k) ↦ coordMap φ (W.toEuclideanLin z)) :=
    (measurable_coordMap hφ d).comp
      (LinearMap.continuous_of_finiteDimensional W.toEuclideanLin).measurable
  have hm1 : Measurable g1 := hG.prodMk measurable_const
  have hm2 : Measurable g2 := hG.prodMk measurable_const
  have hcoe : ∀ t, (Set.projIcc 0 1 zero_le_one (f t) : ℝ) = f t := fun t ↦
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hf01 t))
  rw [measureReal_def, glmJointMeasure_def,
    Measure.bind_apply hS (measurable_glmYKernel W hφ hf β).aemeasurable]
  have hker : ∀ z, glmYKernel W φ f β z S = ENNReal.ofReal
      (S.indicator (fun _ ↦ f ⟪z, β⟫) (coordMap φ (W.toEuclideanLin z), (1 : ℝ)) +
       S.indicator (fun _ ↦ 1 - f ⟪z, β⟫) (coordMap φ (W.toEuclideanLin z), (-1 : ℝ))) := by
    intro z
    rw [glmYKernel_eq, hcoe]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
    by_cases h1 : (coordMap φ (W.toEuclideanLin z), (1 : ℝ)) ∈ S <;>
      by_cases h2 : (coordMap φ (W.toEuclideanLin z), (-1 : ℝ)) ∈ S <;>
      simp [h1, h2, ← ENNReal.ofReal_add (hf01 _).1 (sub_nonneg.mpr (hf01 _).2)]
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin k) ↦
      S.indicator (fun _ ↦ f ⟪z, β⟫) (coordMap φ (W.toEuclideanLin z), (1 : ℝ)) +
      S.indicator (fun _ ↦ 1 - f ⟪z, β⟫) (coordMap φ (W.toEuclideanLin z), (-1 : ℝ))) μZ := by
    refine Integrable.of_bound ?_ 2 (ae_of_all _ fun z ↦ ?_)
    · have hf' : Measurable (fun z : EuclideanSpace ℝ (Fin k) ↦ f ⟪z, β⟫) :=
        hf.comp (continuous_id.inner continuous_const).measurable
      have hm_ind1 : Measurable (fun z : EuclideanSpace ℝ (Fin k) ↦
          S.indicator (fun _ ↦ f ⟪z, β⟫) (coordMap φ (W.toEuclideanLin z), (1 : ℝ))) := by
        have h1 : (fun z : EuclideanSpace ℝ (Fin k) ↦ S.indicator (fun _ ↦ f ⟪z, β⟫)
            (coordMap φ (W.toEuclideanLin z), (1 : ℝ))) =
            (g1 ⁻¹' S).indicator (fun z ↦ f ⟪z, β⟫) := by
          ext z
          simp [Set.indicator_apply, g1]
        rw [h1]
        exact hf'.indicator (hm1 hS)
      have hm_ind2 : Measurable (fun z : EuclideanSpace ℝ (Fin k) ↦
          S.indicator (fun _ ↦ 1 - f ⟪z, β⟫) (coordMap φ (W.toEuclideanLin z), (-1 : ℝ))) := by
        have h2 : (fun z : EuclideanSpace ℝ (Fin k) ↦ S.indicator (fun _ ↦ 1 - f ⟪z, β⟫)
            (coordMap φ (W.toEuclideanLin z), (-1 : ℝ))) =
            (g2 ⁻¹' S).indicator (fun z ↦ 1 - f ⟪z, β⟫) := by
          ext z
          simp [Set.indicator_apply, g2]
        rw [h2]
        exact (measurable_const.sub hf').indicator (hm2 hS)
      exact (hm_ind1.add hm_ind2).aestronglyMeasurable
    · have hlo : 0 ≤ f ⟪z, β⟫ := (hf01 _).1
      have hhi : f ⟪z, β⟫ ≤ 1 := (hf01 _).2
      have ha : ‖S.indicator (fun _ ↦ f ⟪z, β⟫)
          (coordMap φ (W.toEuclideanLin z), (1 : ℝ))‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        by_cases h1 : (coordMap φ (W.toEuclideanLin z), (1 : ℝ)) ∈ S
        · simp only [h1, Set.indicator_of_mem]; exact ⟨by linarith, hhi⟩
        · simp only [h1, not_false_eq_true, Set.indicator_of_notMem]; norm_num
      have hb : ‖S.indicator (fun _ ↦ 1 - f ⟪z, β⟫)
          (coordMap φ (W.toEuclideanLin z), (-1 : ℝ))‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        by_cases h2 : (coordMap φ (W.toEuclideanLin z), (-1 : ℝ)) ∈ S
        · simp only [h2, Set.indicator_of_mem]; exact ⟨by linarith, by linarith⟩
        · simp only [h2, not_false_eq_true, Set.indicator_of_notMem]; norm_num
      rw [Real.norm_eq_abs] at ha hb ⊢
      linarith [abs_add_le
        (S.indicator (fun _ ↦ f ⟪z, β⟫) (coordMap φ (W.toEuclideanLin z), (1 : ℝ)))
        (S.indicator (fun _ ↦ 1 - f ⟪z, β⟫) (coordMap φ (W.toEuclideanLin z), (-1 : ℝ)))]
  have hker_fn : (fun z ↦ glmYKernel W φ f β z S) = fun z ↦ ENNReal.ofReal
      (S.indicator (fun _ ↦ f ⟪z, β⟫) (coordMap φ (W.toEuclideanLin z), (1 : ℝ)) +
       S.indicator (fun _ ↦ 1 - f ⟪z, β⟫) (coordMap φ (W.toEuclideanLin z), (-1 : ℝ))) :=
    funext hker
  rw [hker_fn, ← integral_toReal hint.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun z ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ENNReal.toReal_ofReal ?_)
  have h1 : 0 ≤ S.indicator (fun _ ↦ f ⟪z, β⟫) (coordMap φ (W.toEuclideanLin z), (1 : ℝ)) :=
    Set.indicator_nonneg (fun _ _ ↦ (hf01 _).1) _
  have h2 : 0 ≤ S.indicator (fun _ ↦ 1 - f ⟪z, β⟫)
      (coordMap φ (W.toEuclideanLin z), (-1 : ℝ)) :=
    Set.indicator_nonneg (fun _ _ ↦ sub_nonneg.mpr (hf01 _).2) _
  exact add_nonneg h1 h2

end GenerativeLaws

end Papers.arxiv_2110_11950
