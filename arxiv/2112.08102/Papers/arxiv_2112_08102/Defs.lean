module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olof Zetterqvist, Rebecka Jörnsten, Johan
   Jonasson, "Robust Neural Network Classification via Double Regularization", arXiv:2112.08102
   (v1), https://arxiv.org/abs/2112.08102. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Core Definitions for Double Regularization (DRFit) and Logistic Contamination Models

This module defines the finite-sample double-regularization (DRFit) optimization objective,
class-constrained entropy weights, collapsed log-sum-exp loss, Algorithm 1 weight update operator,
one-dimensional population logistic and weighted-logistic objectives, standing contamination and
symmetry hypotheses, and multivariate Gaussian logistic/DRFit objectives from `arXiv:2112.08102v2`.

## Main declarations

- `Papers.arxiv_2112_08102.classSupport`,
  `Papers.arxiv_2112_08102.drfitFullObjective`,
  `Papers.arxiv_2112_08102.IsClassWeightConstraint`,
  `Papers.arxiv_2112_08102.drfitOptimalWeights`,
  `Papers.arxiv_2112_08102.drfitCollapsedLoss`,
  `Papers.arxiv_2112_08102.drfitAlgoWeightUpdate`
- `Papers.arxiv_2112_08102.logisticPopLogLik`,
  `Papers.arxiv_2112_08102.drfitOneDimExpObj`,
  `Papers.arxiv_2112_08102.drfitOneDimLogObj`,
  `Papers.arxiv_2112_08102.drfitSymmOneDimExp`,
  `Papers.arxiv_2112_08102.drfitGradKernel`,
  `Papers.arxiv_2112_08102.drfitStationaryMoment`,
  `Papers.arxiv_2112_08102.IsContaminatedBinarySetting`,
  `Papers.arxiv_2112_08102.IsSymmetricUniquenessSetting`
- `Papers.arxiv_2112_08102.multivariateCleanLogLik`,
  `Papers.arxiv_2112_08102.multivariateDRFitExpObj`,
  `Papers.arxiv_2112_08102.multivariateDRFitLogObj`,
  `Papers.arxiv_2112_08102.onesVec`,
  `Papers.arxiv_2112_08102.gaussianNormalizedDir`

## Source correspondence

- Section 2 (`\label{ref:min}`, `main.tex:175-180`) and Section 3 (`\label{prop:new_loss}`,
  `main.tex:190-220`): finite-sample DRFit objectives, constraints, and collapsed loss.
- Section 4 (`\label{section_theory}`, `main.tex:261-425, 514-569`): one-dimensional and
  multivariate logistic/DRFit population objectives and standing assumptions.
- Section 5 (`\label{algorithm:cost_weights}`, `main.tex:579-627`): numerical weight update rule.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2112_08102

section FiniteSampleDRFit

variable {ι κ Θ : Type*} [Fintype ι] [DecidableEq κ]

/-- Index finset of training observations assigned observed label `k`. -/
def classSupport (y : ι → κ) (k : κ) : Finset ι :=
  Finset.univ.filter fun i ↦ y i = k

/-- Definitional expansion of `classSupport`. -/
theorem classSupport_def (y : ι → κ) (k : κ) :
    classSupport y k = Finset.univ.filter fun i ↦ y i = k := by rfl

@[simp, grind =]
theorem mem_classSupport_iff (y : ι → κ) (k : κ) (i : ι) :
    i ∈ classSupport y k ↔ y i = k := by
  simp [classSupport_def]

/-- Full doubly regularized training objective
`∑ i, (ω i * L i θ + α * (ω i * log (ω i) - ω i)) + lam * (1 / 2) * ‖θ‖ ^ 2`. -/
noncomputable def drfitFullObjective [NormedAddCommGroup Θ]
    (L : ι → Θ → ℝ) (α lam : ℝ) (θ : Θ) (ω : ι → ℝ) : ℝ :=
  ∑ i : ι, (ω i * L i θ + α * (ω i * Real.log (ω i) - ω i)) + lam * (1 / 2 : ℝ) * ‖θ‖ ^ 2

/-- Definitional expansion of `drfitFullObjective`. -/
theorem drfitFullObjective_def [NormedAddCommGroup Θ]
    (L : ι → Θ → ℝ) (α lam : ℝ) (θ : Θ) (ω : ι → ℝ) :
    drfitFullObjective L α lam θ ω =
      ∑ i : ι, (ω i * L i θ + α * (ω i * Real.log (ω i) - ω i)) +
        lam * (1 / 2 : ℝ) * ‖θ‖ ^ 2 := by rfl

/-- Nonnegativity and per-class weight sum constraint `∑_{i ∈ C_k} ω_i = ρ_k |C_k|`. -/
def IsClassWeightConstraint (y : ι → κ) (ρ : κ → ℝ) (ω : ι → ℝ) : Prop :=
  (∀ i : ι, 0 ≤ ω i) ∧ ∀ k : κ, ∑ i ∈ classSupport y k, ω i = ρ k * ((classSupport y k).card : ℝ)

/-- Definitional characterization of `IsClassWeightConstraint`. -/
@[simp, grind =]
theorem isClassWeightConstraint_iff (y : ι → κ) (ρ : κ → ℝ) (ω : ι → ℝ) :
    IsClassWeightConstraint y ρ ω ↔
      (∀ i : ι, 0 ≤ ω i) ∧
        ∀ k : κ, ∑ i ∈ classSupport y k, ω i = ρ k * ((classSupport y k).card : ℝ) := by rfl

/-- Closed-form optimal observation weights for fixed parameters `θ` in terms of `Finset.softmax`.
-/
noncomputable def drfitOptimalWeights (y : ι → κ) (ρ : κ → ℝ) (L : ι → Θ → ℝ) (α : ℝ)
    (θ : Θ) (i : ι) : ℝ :=
  (ρ (y i) * ((classSupport y (y i)).card : ℝ)) *
    (classSupport y (y i)).softmax (fun j ↦ -(L j θ / α)) i

/-- Definitional expansion of `drfitOptimalWeights`. -/
theorem drfitOptimalWeights_def (y : ι → κ) (ρ : κ → ℝ) (L : ι → Θ → ℝ) (α : ℝ)
    (θ : Θ) :
    drfitOptimalWeights y ρ L α θ = fun i ↦
      (ρ (y i) * ((classSupport y (y i)).card : ℝ)) *
        (classSupport y (y i)).softmax (fun j ↦ -(L j θ / α)) i := by rfl

@[simp, grind =]
theorem drfitOptimalWeights_apply (y : ι → κ) (ρ : κ → ℝ) (L : ι → Θ → ℝ) (α : ℝ)
    (θ : Θ) (i : ι) :
    drfitOptimalWeights y ρ L α θ i =
      (ρ (y i) * ((classSupport y (y i)).card : ℝ)) *
        (classSupport y (y i)).softmax (fun j ↦ -(L j θ / α)) i := by rfl

/-- Collapsed explicit loss `h(θ)` obtained after solving analytically for the weights `ω`. -/
noncomputable def drfitCollapsedLoss [Fintype κ] [NormedAddCommGroup Θ]
    (y : ι → κ) (ρ : κ → ℝ) (L : ι → Θ → ℝ) (α lam : ℝ) (θ : Θ) : ℝ :=
  -α * ∑ k : κ, (ρ k * ((classSupport y k).card : ℝ)) *
      (classSupport y k).logSumExp (fun i ↦ -(L i θ / α)) +
    (lam / 2) * ‖θ‖ ^ 2

/-- Definitional expansion of `drfitCollapsedLoss`. -/
theorem drfitCollapsedLoss_def [Fintype κ] [NormedAddCommGroup Θ]
    (y : ι → κ) (ρ : κ → ℝ) (L : ι → Θ → ℝ) (α lam : ℝ) (θ : Θ) :
    drfitCollapsedLoss y ρ L α lam θ =
      -α * ∑ k : κ, (ρ k * ((classSupport y k).card : ℝ)) *
          (classSupport y k).logSumExp (fun i ↦ -(L i θ / α)) +
        (lam / 2) * ‖θ‖ ^ 2 := by rfl

end FiniteSampleDRFit

section AlgoWeightUpdate

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- One projected-gradient and class-mean-normalized observation weight update step from
Algorithm 1 restricted to a batch `S`. -/
noncomputable def drfitAlgoWeightUpdate (S : Finset ι) (y : ι → κ) (ρ : κ → ℝ)
    (losses gradG : ι → ℝ) (α β : ℝ) (ω : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ S then
    let clipped : ι → ℝ := fun j ↦ max 0 (ω j - β * (losses j + α * gradG j))
    let batchClass : Finset ι := S.filter fun j ↦ y j = y i
    let meanW : ℝ := (∑ j ∈ batchClass, clipped j) / (batchClass.card : ℝ)
    if meanW = 0 then ρ (y i) else (ρ (y i) / meanW) * clipped i
  else ω i

/-- Definitional expansion of `drfitAlgoWeightUpdate`. -/
theorem drfitAlgoWeightUpdate_def (S : Finset ι) (y : ι → κ) (ρ : κ → ℝ)
    (losses gradG : ι → ℝ) (α β : ℝ) (ω : ι → ℝ) (i : ι) :
    drfitAlgoWeightUpdate S y ρ losses gradG α β ω i =
      if i ∈ S then
        let clipped : ι → ℝ := fun j ↦ max 0 (ω j - β * (losses j + α * gradG j))
        let batchClass : Finset ι := S.filter fun j ↦ y j = y i
        let meanW : ℝ := (∑ j ∈ batchClass, clipped j) / (batchClass.card : ℝ)
        if meanW = 0 then ρ (y i) else (ρ (y i) / meanW) * clipped i
      else ω i := by rfl

end AlgoWeightUpdate

section OneDimTheory

/-- One-dimensional population logistic log-likelihood limit
`s * slopeCoeff - E[log(e^{sx} + e^{-sx})]`. -/
noncomputable def logisticPopLogLik (slopeCoeff : ℝ) (μX : Measure ℝ) (s : ℝ) : ℝ :=
  s * slopeCoeff - ∫ x, Real.log (Real.exp (s * x) + Real.exp (-s * x)) ∂μX

/-- Definitional expansion of `logisticPopLogLik`. -/
theorem logisticPopLogLik_def (slopeCoeff : ℝ) (μX : Measure ℝ) (s : ℝ) :
    logisticPopLogLik slopeCoeff μX s =
      s * slopeCoeff - ∫ x, Real.log (Real.exp (s * x) + Real.exp (-s * x)) ∂μX := by rfl

/-- Exponentiated one-dimensional DRFit population objective `ℰ_b(s)`. -/
noncomputable def drfitOneDimExpObj (p₁ p₀ : ℝ) (μ₁ μ₀ : Measure ℝ) (b s : ℝ) : ℝ :=
  (∫ x, (Real.sigmoid (2 * s * x)) ^ b ∂μ₁) ^ p₁ *
    (∫ x, (Real.sigmoid (-2 * s * x)) ^ b ∂μ₀) ^ p₀

/-- Definitional expansion of `drfitOneDimExpObj`. -/
theorem drfitOneDimExpObj_def (p₁ p₀ : ℝ) (μ₁ μ₀ : Measure ℝ) (b s : ℝ) :
    drfitOneDimExpObj p₁ p₀ μ₁ μ₀ b s =
      (∫ x, (Real.sigmoid (2 * s * x)) ^ b ∂μ₁) ^ p₁ *
        (∫ x, (Real.sigmoid (-2 * s * x)) ^ b ∂μ₀) ^ p₀ := by rfl

/-- Logarithmic one-dimensional DRFit population objective `𝒪_b(s)`. -/
noncomputable def drfitOneDimLogObj (p₁ p₀ : ℝ) (μ₁ μ₀ : Measure ℝ) (b s : ℝ) : ℝ :=
  p₁ * Real.log (∫ x, (Real.sigmoid (2 * s * x)) ^ b ∂μ₁) +
    p₀ * Real.log (∫ x, (Real.sigmoid (-2 * s * x)) ^ b ∂μ₀)

/-- Definitional expansion of `drfitOneDimLogObj`. -/
theorem drfitOneDimLogObj_def (p₁ p₀ : ℝ) (μ₁ μ₀ : Measure ℝ) (b s : ℝ) :
    drfitOneDimLogObj p₁ p₀ μ₁ μ₀ b s =
      p₁ * Real.log (∫ x, (Real.sigmoid (2 * s * x)) ^ b ∂μ₁) +
        p₀ * Real.log (∫ x, (Real.sigmoid (-2 * s * x)) ^ b ∂μ₀) := by rfl

/-- Symmetric one-dimensional DRFit population target `E[(1 + e^{-2 s X₁})^{-b}]`. -/
noncomputable def drfitSymmOneDimExp (μ₁ : Measure ℝ) (b s : ℝ) : ℝ :=
  ∫ x, (Real.sigmoid (2 * s * x)) ^ b ∂μ₁

/-- Definitional expansion of `drfitSymmOneDimExp`. -/
theorem drfitSymmOneDimExp_def (μ₁ : Measure ℝ) (b s : ℝ) :
    drfitSymmOneDimExp μ₁ b s = ∫ x, (Real.sigmoid (2 * s * x)) ^ b ∂μ₁ := by rfl

/-- Derivative kernel `g(t, b) = e^{-2t} / (1 + e^{-2t})^(b + 1)`. -/
noncomputable def drfitGradKernel (t b : ℝ) : ℝ :=
  Real.exp (-2 * t) / (1 + Real.exp (-2 * t)) ^ (b + 1)

/-- Definitional expansion of `drfitGradKernel`. -/
theorem drfitGradKernel_def (t b : ℝ) :
    drfitGradKernel t b = Real.exp (-2 * t) / (1 + Real.exp (-2 * t)) ^ (b + 1) := by rfl

/-- First-order stationarity integral `M(b, s) = E[X₁ g(s X₁, b)]`. -/
noncomputable def drfitStationaryMoment (μ₁ : Measure ℝ) (b s : ℝ) : ℝ :=
  ∫ x, x * drfitGradKernel (s * x) b ∂μ₁

/-- Definitional expansion of `drfitStationaryMoment`. -/
theorem drfitStationaryMoment_def (μ₁ : Measure ℝ) (b s : ℝ) :
    drfitStationaryMoment μ₁ b s = ∫ x, x * drfitGradKernel (s * x) b ∂μ₁ := by rfl

/-- Standing one-dimensional contaminated logistic regression assumptions (i)-(iv) of Section 4
(`main.tex:293-317`). -/
def IsContaminatedBinarySetting (p₁s p₀s p₁ p₀ : ℝ) (f₁s f₀s f₁ f₀ : ℝ → ℝ)
    (μ₁s μ₀s μ₁ μ₀ μX : Measure ℝ) : Prop :=
  0 < p₁s ∧ 0 < p₀s ∧ p₁s + p₀s = 1 ∧
  0 < p₁ ∧ 0 < p₀ ∧ p₁ + p₀ = 1 ∧
  (∀ x, 0 ≤ f₁s x) ∧ (∀ x, 0 ≤ f₀s x) ∧ (∀ x, 0 ≤ f₁ x) ∧ (∀ x, 0 ≤ f₀ x) ∧
  μ₁s = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁s x)) ∧
  μ₀s = volume.withDensity (fun x ↦ ENNReal.ofReal (f₀s x)) ∧
  μ₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)) ∧
  μ₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)) ∧
  IsProbabilityMeasure μ₁s ∧ IsProbabilityMeasure μ₀s ∧
  IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₀ ∧
  Integrable id μ₁s ∧ Integrable id μ₀s ∧ Integrable id μ₁ ∧ Integrable id μ₀ ∧
  μX = ENNReal.ofReal p₁s • μ₁s + ENNReal.ofReal p₀s • μ₀s ∧
  0 < ∫ x, x ∂μ₁s ∧ ∫ x, x ∂μ₀s < 0 ∧
  0 < μ₁s (Set.Iio 0) ∧ 0 < μ₀s (Set.Ioi 0) ∧
  ∫ x, x ∂μ₁ ≤ ∫ x, x ∂μ₁s ∧ ∫ x, x ∂μ₀s ≤ ∫ x, x ∂μ₀ ∧
  p₁ * ∫ x, x ∂μ₁ - p₀ * ∫ x, x ∂μ₀ < p₁s * ∫ x, x ∂μ₁s - p₀s * ∫ x, x ∂μ₀s

/-- Definitional expansion of `IsContaminatedBinarySetting`. -/
theorem isContaminatedBinarySetting_def (p₁s p₀s p₁ p₀ : ℝ) (f₁s f₀s f₁ f₀ : ℝ → ℝ)
    (μ₁s μ₀s μ₁ μ₀ μX : Measure ℝ) :
    IsContaminatedBinarySetting p₁s p₀s p₁ p₀ f₁s f₀s f₁ f₀ μ₁s μ₀s μ₁ μ₀ μX ↔
      0 < p₁s ∧ 0 < p₀s ∧ p₁s + p₀s = 1 ∧
      0 < p₁ ∧ 0 < p₀ ∧ p₁ + p₀ = 1 ∧
      (∀ x, 0 ≤ f₁s x) ∧ (∀ x, 0 ≤ f₀s x) ∧ (∀ x, 0 ≤ f₁ x) ∧ (∀ x, 0 ≤ f₀ x) ∧
      μ₁s = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁s x)) ∧
      μ₀s = volume.withDensity (fun x ↦ ENNReal.ofReal (f₀s x)) ∧
      μ₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)) ∧
      μ₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)) ∧
      IsProbabilityMeasure μ₁s ∧ IsProbabilityMeasure μ₀s ∧
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₀ ∧
      Integrable id μ₁s ∧ Integrable id μ₀s ∧ Integrable id μ₁ ∧ Integrable id μ₀ ∧
      μX = ENNReal.ofReal p₁s • μ₁s + ENNReal.ofReal p₀s • μ₀s ∧
      0 < ∫ x, x ∂μ₁s ∧ ∫ x, x ∂μ₀s < 0 ∧
      0 < μ₁s (Set.Iio 0) ∧ 0 < μ₀s (Set.Ioi 0) ∧
      ∫ x, x ∂μ₁ ≤ ∫ x, x ∂μ₁s ∧ ∫ x, x ∂μ₀s ≤ ∫ x, x ∂μ₀ ∧
      p₁ * ∫ x, x ∂μ₁ - p₀ * ∫ x, x ∂μ₀ < p₁s * ∫ x, x ∂μ₁s - p₀s * ∫ x, x ∂μ₀s := by rfl

/-- Symmetry and equal-probability mislabelling assumptions of Proposition 4
(`\label{prop:uniqueness}`, `main.tex:385-387`), combined with the standing Section 4 conditions. -/
def IsSymmetricUniquenessSetting (q : ℝ) (f₁s f₀s f₁ f₀ : ℝ → ℝ)
    (μ₁s μ₀s μ₁ μ₀ μX : Measure ℝ) : Prop :=
  IsContaminatedBinarySetting (1 / 2) (1 / 2) (1 / 2) (1 / 2) f₁s f₀s f₁ f₀ μ₁s μ₀s μ₁ μ₀ μX ∧
  0 ≤ q ∧ q < 1 / 2 ∧
  (∀ x, f₀s x = f₁s (-x)) ∧
  (∀ x > 0, f₁s (-x) < f₁s x) ∧
  (∀ x, f₁ x = (1 - q) * f₁s x + q * f₁s (-x)) ∧
  (∀ x, f₀ x = f₁ (-x))

/-- Definitional expansion of `IsSymmetricUniquenessSetting`. -/
theorem isSymmetricUniquenessSetting_def (q : ℝ) (f₁s f₀s f₁ f₀ : ℝ → ℝ)
    (μ₁s μ₀s μ₁ μ₀ μX : Measure ℝ) :
    IsSymmetricUniquenessSetting q f₁s f₀s f₁ f₀ μ₁s μ₀s μ₁ μ₀ μX ↔
      IsContaminatedBinarySetting (1 / 2) (1 / 2) (1 / 2) (1 / 2)
        f₁s f₀s f₁ f₀ μ₁s μ₀s μ₁ μ₀ μX ∧
      0 ≤ q ∧ q < 1 / 2 ∧
      (∀ x, f₀s x = f₁s (-x)) ∧
      (∀ x > 0, f₁s (-x) < f₁s x) ∧
      (∀ x, f₁ x = (1 - q) * f₁s x + q * f₁s (-x)) ∧
      (∀ x, f₀ x = f₁ (-x)) := by rfl

end OneDimTheory

section MultivariateTheory

/-- The all-ones vector `1` in `EuclideanSpace ℝ ι`. -/
def onesVec (ι : Type*) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

/-- Definitional expansion of `onesVec`. -/
theorem onesVec_def (ι : Type*) :
    onesVec ι = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by rfl

@[simp, grind =]
theorem onesVec_apply {ι : Type*} (i : ι) : onesVec ι i = 1 := by rfl

variable {ι : Type*} [Fintype ι]

/-- Normalized direction vector `u = cov⁻¹ μ / ‖cov⁻¹ μ‖` for a covariance matrix `cov` and
mean vector `μ`. -/
noncomputable def gaussianNormalizedDir [DecidableEq ι] (cov : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ‖cov⁻¹.toEuclideanLin μ‖⁻¹ • cov⁻¹.toEuclideanLin μ

/-- Definitional expansion of `gaussianNormalizedDir`. -/
theorem gaussianNormalizedDir_def [DecidableEq ι] (cov : Matrix ι ι ℝ) (μ : EuclideanSpace ℝ ι) :
    gaussianNormalizedDir cov μ = ‖cov⁻¹.toEuclideanLin μ‖⁻¹ • cov⁻¹.toEuclideanLin μ := by rfl

/-- Clean-data multivariate population logistic log-likelihood under `X₀* =_d -X₁*` and
`p₁* = p₀* = 1 / 2`: `E[log σ(2 ⟨s, X₁*⟩)]`. -/
noncomputable def multivariateCleanLogLik (μ₁ : Measure (EuclideanSpace ℝ ι))
    (s : EuclideanSpace ℝ ι) : ℝ :=
  ∫ x, Real.log (Real.sigmoid (2 * ⟪s, x⟫)) ∂μ₁

/-- Definitional expansion of `multivariateCleanLogLik`. -/
theorem multivariateCleanLogLik_def (μ₁ : Measure (EuclideanSpace ℝ ι)) (s : EuclideanSpace ℝ ι) :
    multivariateCleanLogLik μ₁ s = ∫ x, Real.log (Real.sigmoid (2 * ⟪s, x⟫)) ∂μ₁ := by rfl

/-- Exponentiated multivariate symmetric DRFit objective `E[(1 + e^{-2 ⟨s, X₁⟩})^{-b}]`. -/
noncomputable def multivariateDRFitExpObj (μ₁ : Measure (EuclideanSpace ℝ ι)) (b : ℝ)
    (s : EuclideanSpace ℝ ι) : ℝ :=
  ∫ x, (Real.sigmoid (2 * ⟪s, x⟫)) ^ b ∂μ₁

/-- Definitional expansion of `multivariateDRFitExpObj`. -/
theorem multivariateDRFitExpObj_def (μ₁ : Measure (EuclideanSpace ℝ ι)) (b : ℝ)
    (s : EuclideanSpace ℝ ι) :
    multivariateDRFitExpObj μ₁ b s = ∫ x, (Real.sigmoid (2 * ⟪s, x⟫)) ^ b ∂μ₁ := by rfl

/-- Logarithmic multivariate symmetric DRFit objective `log E[(1 + e^{-2 ⟨s, X₁⟩})^{-b}]`. -/
noncomputable def multivariateDRFitLogObj (μ₁ : Measure (EuclideanSpace ℝ ι)) (b : ℝ)
    (s : EuclideanSpace ℝ ι) : ℝ :=
  Real.log (multivariateDRFitExpObj μ₁ b s)

/-- Definitional expansion of `multivariateDRFitLogObj`. -/
theorem multivariateDRFitLogObj_def (μ₁ : Measure (EuclideanSpace ℝ ι)) (b : ℝ)
    (s : EuclideanSpace ℝ ι) :
    multivariateDRFitLogObj μ₁ b s = Real.log (multivariateDRFitExpObj μ₁ b s) := by rfl

end MultivariateTheory

end Papers.arxiv_2112_08102
