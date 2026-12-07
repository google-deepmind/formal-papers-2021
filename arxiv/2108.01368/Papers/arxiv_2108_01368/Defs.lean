/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajil Jalal, Marius Arvinte, Giannis Daras,
   Eric Price, Alexandros G. Dimakis, Jonathan I. Tamir, "Robust Compressed Sensing MRI with
   Deep Generative Priors", arXiv:2108.01368 (v2), https://arxiv.org/abs/2108.01368. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Core Definitions for Robust Compressed Sensing MRI with Deep Generative Priors

This module defines the mathematical objects of Jalal et al. (`arXiv:2108.01368v2`):

* Multi-coil MRI forward model `mriCoilForward`, `mriCoilMeasurement`, `mriMultiCoilForward`,
  acceleration factor `mriAccelerationFactor`, root-sum-of-squares estimator `rssEstimate`, and
  annealed Langevin drift `annealedLangevinDrift` (Section 2, Eqns. (1) and (4)).
* Normalized `[0, 1]` total variation distance `tvDistHalf` matching the paper's `TV(H_0, H_1)`
  convention (Appendix B.1, Lemmas B.2 and B.3).
* The `(ε, δ)`-approximate covering number `approxCoveringNumber` (Section 3, Definition 3.1,
  `\label{defn: cov}`).
* The `(δ, α)`-`W_∞` divergence `deltaAlphaWassersteinInf` (Section 3, Definition 3.2).
* The Gaussian compressed sensing measurement kernel `gaussianMeasKernel`, Gaussian matrix
  distribution `gaussianMatrixMeasure`, and Gaussian noise distribution `gaussianNoiseMeasure`
  (Section 3, Theorem 3.3, and Appendix B.1, Lemmas B.3–B.4).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MatrixOrder

namespace Papers.arxiv_2108_01368

/-! ### Section 2: Multi-Coil MRI Forward Model and Estimators -/

/-- Noiseless forward linear map `P F S_i x` for the `i`-th MRI receiver coil, where
`S : Matrix (Fin N) (Fin N) ℂ` encodes the spatial sensitivity map, `F` is the discrete
Fourier transform, and `P : Matrix (Fin L) (Fin N) ℂ` is the k-space sampling operator
(Section 2.1, Eqn. (1)). -/
def mriCoilForward {L N : ℕ} (P : Matrix (Fin L) (Fin N) ℂ) (F : Matrix (Fin N) (Fin N) ℂ)
    (S : Matrix (Fin N) (Fin N) ℂ) (x : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin L) :=
  Matrix.toEuclideanLin (P * F * S) x

/-- Noisy measurement `y_i = P F S_i x^* + w_i` acquired by a single MRI receiver coil
(Section 2.1, Eqn. (1)). -/
def mriCoilMeasurement {L N : ℕ} (P : Matrix (Fin L) (Fin N) ℂ) (F : Matrix (Fin N) (Fin N) ℂ)
    (S : Matrix (Fin N) (Fin N) ℂ) (x : EuclideanSpace ℂ (Fin N))
    (noise : EuclideanSpace ℂ (Fin L)) : EuclideanSpace ℂ (Fin L) :=
  mriCoilForward P F S x + noise

/-- Stacked noiseless forward operator across `Nc` receiver coils sharing a common k-space
sampling operator `P` and Fourier transform `F` (Section 2.1, Eqn. (1)). -/
def mriMultiCoilForward {Nc L N : ℕ} (P : Matrix (Fin L) (Fin N) ℂ)
    (F : Matrix (Fin N) (Fin N) ℂ) (S : Fin Nc → Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) : Fin Nc → EuclideanSpace ℂ (Fin L) :=
  fun i => mriCoilForward P F (S i) x

/-- True k-space acceleration factor `R = N / L` (Section 2.1). -/
def mriAccelerationFactor (N L : ℕ) : ℝ :=
  (N : ℝ) / (L : ℝ)

/-- Pixel-wise root-sum-of-squares (RSS) reference reconstruction
`x_RSS(p) = sqrt(∑_{i=1}^{N_c} |(F^H y_i)(p)|^2)` from fully sampled multi-coil k-space data
(Section 2.1). -/
def rssEstimate {Nc N : ℕ} (FH : Matrix (Fin N) (Fin N) ℂ)
    (y : Fin Nc → EuclideanSpace ℂ (Fin N)) (p : Fin N) : ℝ :=
  Real.sqrt (∑ i : Fin Nc, ‖Matrix.toEuclideanLin FH (y i) p‖ ^ 2)

/-- Posterior score drift `f(x_t; β_t) + A^H (y - A x_t) / (γ_t^2 + σ^2)` used in the
annealed Langevin dynamics update (Section 2.2, Eqn. (4)). -/
def annealedLangevinDrift {M N : ℕ} (score : EuclideanSpace ℂ (Fin N))
    (A : Matrix (Fin M) (Fin N) ℂ) (y : EuclideanSpace ℂ (Fin M))
    (xCurr : EuclideanSpace ℂ (Fin N)) (σ γ : ℝ) : EuclideanSpace ℂ (Fin N) :=
  score + ((1 / (γ ^ 2 + σ ^ 2) : ℝ) •
    Matrix.toEuclideanLin A.conjTranspose (y - Matrix.toEuclideanLin A xCurr))

@[simp]
theorem mriCoilForward_apply {L N : ℕ} (P : Matrix (Fin L) (Fin N) ℂ)
    (F : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    mriCoilForward P F S x = Matrix.toEuclideanLin (P * F * S) x := by
  simp only [mriCoilForward]

@[simp]
theorem mriCoilMeasurement_apply {L N : ℕ} (P : Matrix (Fin L) (Fin N) ℂ)
    (F : Matrix (Fin N) (Fin N) ℂ) (S : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) (noise : EuclideanSpace ℂ (Fin L)) :
    mriCoilMeasurement P F S x noise = mriCoilForward P F S x + noise := by
  simp only [mriCoilMeasurement]

@[simp]
theorem mriMultiCoilForward_apply {Nc L N : ℕ} (P : Matrix (Fin L) (Fin N) ℂ)
    (F : Matrix (Fin N) (Fin N) ℂ) (S : Fin Nc → Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) (i : Fin Nc) :
    mriMultiCoilForward P F S x i = mriCoilForward P F (S i) x := by
  simp only [mriMultiCoilForward]

theorem rssEstimate_nonneg {Nc N : ℕ} (FH : Matrix (Fin N) (Fin N) ℂ)
    (y : Fin Nc → EuclideanSpace ℂ (Fin N)) (p : Fin N) :
    0 ≤ rssEstimate FH y p :=
  Real.sqrt_nonneg _

/-! ### Section 3: Total Variation, Approximate Covering Number, and `(δ, α)`-`W_∞` Divergence -/

/-- Normalized `[0, 1]` total variation distance `TV(μ, ν) = (1 / 2) * tvDist μ ν` between two
measures, matching the `[0, 1]` normalization in Lemmas B.2 and B.3 of `arXiv:2108.01368v2`. -/
def tvDistHalf {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν

theorem tvDistHalf_def {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    tvDistHalf μ ν = (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν := by
  simp only [tvDistHalf]

@[simp]
theorem tvDistHalf_self {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    tvDistHalf μ μ = 0 := by
  simp [tvDistHalf]

theorem tvDistHalf_comm {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    tvDistHalf μ ν = tvDistHalf ν μ := by
  simp [tvDistHalf, MeasureTheory.tvDist_comm]

theorem tvDistHalf_nonneg {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    0 ≤ tvDistHalf μ ν := by
  unfold tvDistHalf
  have h : 0 ≤ MeasureTheory.tvDist μ ν := MeasureTheory.tvDist_nonneg
  positivity

theorem tvDistHalf_le_one {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDistHalf μ ν ≤ 1 := by
  unfold tvDistHalf
  have h : MeasureTheory.tvDist μ ν ≤ μ.real Set.univ + ν.real Set.univ :=
    MeasureTheory.tvDist_le_add
  simp only [probReal_univ] at h
  linarith

/-- Definition 3.1 (`\label{defn: cov}`): the `(ε, δ)`-approximate covering number
`Cov_{ε, δ}(μ)` of a measure `μ`, defined as the smallest number `k` of closed `ε`-balls
whose union has `μ`-measure at least `1 - δ`. -/
def approxCoveringNumber {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (ε δ : ℝ) (μ : Measure E) : ℕ∞ :=
  ⨅ (k : ℕ) (x : Fin k → E)
    (_ : ENNReal.ofReal (1 - δ) ≤ μ (⋃ i, Metric.closedBall (x i) ε)), (k : ℕ∞)

theorem approxCoveringNumber_le_of_exists {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    {ε δ : ℝ} {μ : Measure E} {k : ℕ} (x : Fin k → E)
    (hx : ENNReal.ofReal (1 - δ) ≤ μ (⋃ i, Metric.closedBall (x i) ε)) :
    approxCoveringNumber ε δ μ ≤ k :=
  iInf₂_le_of_le k x (iInf_le _ hx)

theorem exists_centers_of_approxCoveringNumber_le {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] {ε δ : ℝ} {μ : Measure E} {k : ℕ}
    (hk : approxCoveringNumber ε δ μ ≤ k) :
    ∃ (m : ℕ), m ≤ k ∧ ∃ x : Fin m → E,
      ENNReal.ofReal (1 - δ) ≤ μ (⋃ i, Metric.closedBall (x i) ε) := by
  have hlt : approxCoveringNumber ε δ μ < (k + 1 : ℕ∞) :=
    lt_of_le_of_lt hk (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k))
  unfold approxCoveringNumber at hlt
  rw [iInf_lt_iff] at hlt
  obtain ⟨m, hm⟩ := hlt
  rw [iInf_lt_iff] at hm
  obtain ⟨x, hx⟩ := hm
  rw [iInf_lt_iff] at hx
  obtain ⟨hcov, hmk⟩ := hx
  exact ⟨m, Nat.lt_succ_iff.mp (WithTop.coe_lt_coe.mp hmk), x, hcov⟩

/-- Definition 3.2: the `(δ, α)`-`W_∞` divergence between probability distributions `μ` and `ν`,
defined as the infimum of `ε ≥ 0` such that `μ = (1 - δ) μ' + δ μ''` and
`ν = (1 - α) ν' + α ν''` for probability distributions `μ', μ'', ν', ν''` with
`W_∞(μ', ν') = ε`. -/
def deltaAlphaWassersteinInf {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (δ α : ℝ) (μ ν : Measure E) : ℝ≥0∞ :=
  ⨅ (ε : ℝ) (_ : 0 ≤ ε)
    (μ' : Measure E) (_ : IsProbabilityMeasure μ')
    (μ'' : Measure E) (_ : IsProbabilityMeasure μ'')
    (ν' : Measure E) (_ : IsProbabilityMeasure ν')
    (ν'' : Measure E) (_ : IsProbabilityMeasure ν'')
    (_ : μ = ENNReal.ofReal (1 - δ) • μ' + ENNReal.ofReal δ • μ'')
    (_ : ν = ENNReal.ofReal (1 - α) • ν' + ENNReal.ofReal α • ν'')
    (_ : TauCeti.wassersteinEDist ⊤ μ' ν' = ENNReal.ofReal ε),
    ENNReal.ofReal ε

theorem deltaAlphaWassersteinInf_def {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (δ α : ℝ) (μ ν : Measure E) :
    deltaAlphaWassersteinInf δ α μ ν =
      ⨅ (ε : ℝ) (_ : 0 ≤ ε)
        (μ' : Measure E) (_ : IsProbabilityMeasure μ')
        (μ'' : Measure E) (_ : IsProbabilityMeasure μ'')
        (ν' : Measure E) (_ : IsProbabilityMeasure ν')
        (ν'' : Measure E) (_ : IsProbabilityMeasure ν'')
        (_ : μ = ENNReal.ofReal (1 - δ) • μ' + ENNReal.ofReal δ • μ'')
        (_ : ν = ENNReal.ofReal (1 - α) • ν' + ENNReal.ofReal α • ν'')
        (_ : TauCeti.wassersteinEDist ⊤ μ' ν' = ENNReal.ofReal ε),
        ENNReal.ofReal ε := by
  simp only [deltaAlphaWassersteinInf]

/-- Any decomposition `μ = (1 - δ) μ' + δ μ''`, `ν = (1 - α) ν' + α ν''` with
`W_∞(μ', ν') ≤ ε` bounds `deltaAlphaWassersteinInf δ α μ ν` by `ε`. -/
theorem deltaAlphaWassersteinInf_le_of_decomp {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] {δ α ε : ℝ} {μ ν μ' μ'' ν' ν'' : Measure E}
    [hμ' : IsProbabilityMeasure μ'] [hμ'' : IsProbabilityMeasure μ'']
    [hν' : IsProbabilityMeasure ν'] [hν'' : IsProbabilityMeasure ν'']
    (hμ : μ = ENNReal.ofReal (1 - δ) • μ' + ENNReal.ofReal δ • μ'')
    (hν : ν = ENNReal.ofReal (1 - α) • ν' + ENNReal.ofReal α • ν'')
    (hW : TauCeti.wassersteinEDist ⊤ μ' ν' ≤ ENNReal.ofReal ε) :
    deltaAlphaWassersteinInf δ α μ ν ≤ ENNReal.ofReal ε := by
  have hW_ne_top : TauCeti.wassersteinEDist ⊤ μ' ν' ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
  set ε₀ : ℝ := (TauCeti.wassersteinEDist ⊤ μ' ν').toReal
  have hε₀_nonneg : 0 ≤ ε₀ := ENNReal.toReal_nonneg
  have hε₀_eq : TauCeti.wassersteinEDist ⊤ μ' ν' = ENNReal.ofReal ε₀ :=
    (ENNReal.ofReal_toReal hW_ne_top).symm
  have hle : ENNReal.ofReal ε₀ ≤ ENNReal.ofReal ε := hε₀_eq ▸ hW
  refine le_trans ?_ hle
  unfold deltaAlphaWassersteinInf
  exact iInf₂_le_of_le ε₀ hε₀_nonneg
    (iInf₂_le_of_le μ' hμ'
      (iInf₂_le_of_le μ'' hμ''
        (iInf₂_le_of_le ν' hν'
          (iInf₂_le_of_le ν'' hν''
            (iInf_le_of_le hμ
              (iInf_le_of_le hν
                (iInf_le _ hε₀_eq)))))))

/-! ### Section 3 & Appendix B.1: Gaussian Measurement Process -/

/-- Per-entry variance `1 / M` of the `M × N` Gaussian measurement matrix `A`
(Section 3, Theorem 3.3). -/
def matrixEntryVariance (M : ℕ) : ℝ≥0 :=
  ⟨1 / (M : ℝ), by positivity⟩

theorem matrixEntryVariance_def (M : ℕ) :
    matrixEntryVariance M = ⟨1 / (M : ℝ), by positivity⟩ := by
  simp only [matrixEntryVariance]
  rfl

/-- Distribution of the `M × N` Gaussian measurement matrix `A` with i.i.d. entries
`A_{ij} ~ N(0, 1 / M)` (Section 3, Theorem 3.3). -/
def gaussianMatrixMeasure (M N : ℕ) : Measure (Matrix (Fin M) (Fin N) ℝ) :=
  (Measure.pi (fun _ : Fin M × Fin N =>
    ProbabilityTheory.gaussianReal 0 (matrixEntryVariance M))).map
    (fun f => Matrix.of fun i j => f (i, j))

theorem gaussianMatrixMeasure_def (M N : ℕ) :
    gaussianMatrixMeasure M N =
      (Measure.pi (fun _ : Fin M × Fin N =>
        ProbabilityTheory.gaussianReal 0 (matrixEntryVariance M))).map
        (fun f => Matrix.of fun i j => f (i, j)) := by
  simp only [gaussianMatrixMeasure]

instance isProbabilityMeasure_gaussianMatrixMeasure (M N : ℕ) :
    IsProbabilityMeasure (gaussianMatrixMeasure M N) := by
  unfold gaussianMatrixMeasure
  have hm : Measurable (fun f : Fin M × Fin N → ℝ => Matrix.of fun i j => f (i, j)) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  exact ⟨by
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, Measure.pi_univ]
    exact Finset.prod_eq_one fun _ _ => measure_univ⟩

/-- Distribution of the `M`-dimensional additive Gaussian measurement noise
`w ~ N(0, (σ^2 / M) I_M)` (Section 3, Theorem 3.3). -/
def gaussianNoiseMeasure (M : ℕ) (σ : ℝ) : Measure (EuclideanSpace ℝ (Fin M)) :=
  ProbabilityTheory.multivariateGaussian 0
    ((σ ^ 2 / (M : ℝ)) • (1 : Matrix (Fin M) (Fin M) ℝ))

theorem gaussianNoiseMeasure_def (M : ℕ) (σ : ℝ) :
    gaussianNoiseMeasure M σ =
      ProbabilityTheory.multivariateGaussian 0
        ((σ ^ 2 / (M : ℝ)) • (1 : Matrix (Fin M) (Fin M) ℝ)) := by
  simp only [gaussianNoiseMeasure]

instance isProbabilityMeasure_gaussianNoiseMeasure (M : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (gaussianNoiseMeasure M σ) := by
  unfold gaussianNoiseMeasure
  infer_instance

/-- Markov kernel `x ↦ N(A x, (σ^2 / M) I_M)` representing the Gaussian linear measurement
channel `y = A x + w` for a fixed matrix `A : Matrix (Fin M) (Fin N) ℝ` and noise scale `σ`
(Section 3, Theorem 3.3). -/
def gaussianMeasKernel {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (σ : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M)) where
  toFun x := ProbabilityTheory.multivariateGaussian
    (Matrix.toEuclideanLin A x)
    ((σ ^ 2 / (M : ℝ)) • (1 : Matrix (Fin M) (Fin M) ℝ))
  measurable' := ProbabilityTheory.measurable_multivariateGaussian.comp
    ((Matrix.toEuclideanLin A).toContinuousLinearMap.continuous.measurable.prodMk measurable_const)

instance isMarkovKernel_gaussianMeasKernel {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (σ : ℝ) :
    IsMarkovKernel (gaussianMeasKernel A σ) where
  isProbabilityMeasure _ := by
    simp only [gaussianMeasKernel]
    change IsProbabilityMeasure (ProbabilityTheory.multivariateGaussian _ _)
    infer_instance

theorem gaussianMeasKernel_apply {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    gaussianMeasKernel A σ x = ProbabilityTheory.multivariateGaussian
      (Matrix.toEuclideanLin A x)
      ((σ ^ 2 / (M : ℝ)) • (1 : Matrix (Fin M) (Fin M) ℝ)) := by
  simp only [gaussianMeasKernel]
  rfl

end Papers.arxiv_2108_01368
