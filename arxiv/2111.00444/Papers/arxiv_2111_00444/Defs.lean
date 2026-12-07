module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jieao Zhu, Zijian Zhang, Zhongzhichao Wan,
   Linglong Dai, "Finite-Time Capacity: Making Exceed-Shannon Possible?", arXiv:2111.00444 (v3),
   https://arxiv.org/abs/2111.00444. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.MercerInterval
public import PaperLib.InformationTheory.KullbackLeibler.GaussianMutualInfo
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section II and Section III-A Definitions: Finite-Time Gaussian Capacity and Mercer Kernels

This module formalizes the core definitions, sampling grids, colored-noise Shannon capacity, AWGN
rectangular-pulse filter discretization, and Mercer kernel expansion predicates from Sections II,
III-A, and Appendix A of Jieao Zhu, Zijian Zhang, Zhongzhichao Wan, and Linglong Dai,
*"Finite-Time Capacity: Making Exceed-Shannon Possible?"* (`arXiv:2111.00444v3`,
`journal.tex`).

## Main declarations

- `Papers.arxiv_2111_00444.processAutocorr`,
  `Papers.arxiv_2111_00444.IsZeroMeanGaussianProcess`,
  `Papers.arxiv_2111_00444.IsStationaryGaussianProcess`,
  `Papers.arxiv_2111_00444.receivedProcess`,
  `Papers.arxiv_2111_00444.IsAdditiveGaussianChannel`: Section II-A (`L100–133`) stationary
  Gaussian signal/noise processes and independent additive waveform channel model.
- `Papers.arxiv_2111_00444.sampleVec`, `Papers.arxiv_2111_00444.sampleCovMatrix`,
  `Papers.arxiv_2111_00444.sampleMutualInfo` (Eq. (1)),
  `Papers.arxiv_2111_00444.windowSampleSup`,
  `Papers.arxiv_2111_00444.HasFiniteTimeMutualInfo`,
  `Papers.arxiv_2111_00444.finiteTimeMutualInfo` (Eq. (2)),
  `Papers.arxiv_2111_00444.sampleTransmissionRate`,
  `Papers.arxiv_2111_00444.finiteTimeRate`,
  `Papers.arxiv_2111_00444.HasAsymptoticCapacity`,
  `Papers.arxiv_2111_00444.uniformGrid`: Section II-A & II-B (`L103–130`) finite-sample and
  finite-time mutual information, transmission rates, and uniform discretization grid.
- `Papers.arxiv_2111_00444.shannonColoredCapacity` (Eq. (6)),
  `Papers.arxiv_2111_00444.shannonAngularCapacity`,
  `Papers.arxiv_2111_00444.shannonColoredCapacity_eq_shannonAngularCapacity`,
  `Papers.arxiv_2111_00444.bandlimitedSincAutocorr`,
  `Papers.arxiv_2111_00444.bandlimitedRectPSD`,
  `Papers.arxiv_2111_00444.expNoiseAutocorr`,
  `Papers.arxiv_2111_00444.expNoisePSD`: Section II-C (`L152–172`) colored-noise Shannon capacity
  and Eq. (7) band-limited `sinc` / exponential noise example.
- `Papers.arxiv_2111_00444.rectPulseFilter`,
  `Papers.arxiv_2111_00444.awgnFilteredSampleVariance`,
  `Papers.arxiv_2111_00444.awgnSampleMutualInfo`,
  `Papers.arxiv_2111_00444.IsMercerExpansionOnWindow`,
  `Papers.arxiv_2111_00444.exists_isMercerExpansionOnWindow`,
  `Papers.arxiv_2111_00444.exists_nat_isMercerExpansionOnWindow_of_isStrictlyPosDef`,
  `Papers.arxiv_2111_00444.mercerSeriesMutualInfo`,
  `Papers.arxiv_2111_00444.mercerSeriesRate`: Section III-A Eqs. (8)–(10) (`L188–205`) and
  Appendix A rectangular-pulse filtered AWGN discretization (`L415–430`).
-/

public section

noncomputable section

open Filter Finset Function InformationTheory MeasureTheory ProbabilityTheory Real Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2111_00444

/-! ### 1. Gaussian stochastic processes and additive Gaussian waveform channels (Section II-A) -/

/-- Autocorrelation function `R_X(t₁, t₂) := E[X(t₁) X(t₂)]` of a real-valued stochastic process
`X : ℝ → Ω → ℝ` under measure `P` (`journal.tex`, `L128`). -/
def processAutocorr {Ω : Type*} [MeasurableSpace Ω] (X : ℝ → Ω → ℝ) (P : Measure Ω)
    (t₁ t₂ : ℝ) : ℝ :=
  ∫ ω, X t₁ ω * X t₂ ω ∂P

@[simp]
theorem processAutocorr_apply {Ω : Type*} [MeasurableSpace Ω] (X : ℝ → Ω → ℝ) (P : Measure Ω)
    (t₁ t₂ : ℝ) : processAutocorr X P t₁ t₂ = ∫ ω, X t₁ ω * X t₂ ω ∂P := by
  rfl

theorem processAutocorr_def {Ω : Type*} [MeasurableSpace Ω] (X : ℝ → Ω → ℝ) (P : Measure Ω) :
    processAutocorr X P = fun t₁ t₂ ↦ ∫ ω, X t₁ ω * X t₂ ω ∂P := by
  rfl

/-- A real-valued stochastic process `X : ℝ → Ω → ℝ` is a measurable zero-mean Gaussian process
under `P` (`journal.tex`, `L101`). -/
structure IsZeroMeanGaussianProcess {Ω : Type*} [MeasurableSpace Ω] (X : ℝ → Ω → ℝ)
    (P : Measure Ω) : Prop where
  measurable : ∀ t, Measurable (X t)
  isGaussianProcess : IsGaussianProcess X P
  integral_eq_zero : ∀ t, ∫ ω, X t ω ∂P = 0

/-- A real-valued stochastic process `X : ℝ → Ω → ℝ` is a zero-mean wide-sense stationary
Gaussian process with lag autocorrelation profile `r : ℝ → ℝ` (`R_X(t₁, t₂) = r(t₁ - t₂)`,
`journal.tex`, `L101`, `L250`). -/
structure IsStationaryGaussianProcess {Ω : Type*} [MeasurableSpace Ω] (X : ℝ → Ω → ℝ)
    (P : Measure Ω) (r : ℝ → ℝ) : Prop where
  zeroMean : IsZeroMeanGaussianProcess X P
  autocorr_eq : ∀ t₁ t₂, processAutocorr X P t₁ t₂ = r (t₁ - t₂)

/-- Received waveform `Y(t) := X(t) + N(t)` (`journal.tex`, `L101`). -/
def receivedProcess {Ω : Type*} (X N : ℝ → Ω → ℝ) : ℝ → Ω → ℝ :=
  fun t ω ↦ X t ω + N t ω

@[simp]
theorem receivedProcess_apply {Ω : Type*} (X N : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    receivedProcess X N t ω = X t ω + N t ω := by
  rfl

theorem receivedProcess_def {Ω : Type*} (X N : ℝ → Ω → ℝ) :
    receivedProcess X N = fun t ω ↦ X t ω + N t ω := by
  rfl

/-- Independent zero-mean additive Gaussian waveform channel `(X, N)` (`journal.tex`, `L101–102`):
both `X` and `N` are measurable zero-mean Gaussian processes and their path maps `ω ↦ (X · ω)` and
`ω ↦ (N · ω)` are independent under `P`. -/
structure IsAdditiveGaussianChannel {Ω : Type*} [MeasurableSpace Ω] (X N : ℝ → Ω → ℝ)
    (P : Measure Ω) : Prop where
  signal : IsZeroMeanGaussianProcess X P
  noise : IsZeroMeanGaussianProcess N P
  indepFun : IndepFun (fun ω t ↦ X t ω) (fun ω t ↦ N t ω) P

/-! ### 2. Finite-sample vectors, covariances, and finite-time capacity (Section II-A & II-B) -/

/-- Sample vector `𝐗(t₁ⁿ) := (X(t₁), …, X(tₙ))` at `n` instants `t : Fin n → ℝ`
(`journal.tex`, `L103`). -/
def sampleVec {Ω : Type*} (X : ℝ → Ω → ℝ) {n : ℕ} (t : Fin n → ℝ) (ω : Ω) : Fin n → ℝ :=
  fun i ↦ X (t i) ω

@[simp]
theorem sampleVec_apply {Ω : Type*} (X : ℝ → Ω → ℝ) {n : ℕ} (t : Fin n → ℝ) (ω : Ω)
    (i : Fin n) : sampleVec X t ω i = X (t i) ω := by
  rfl

theorem sampleVec_def {Ω : Type*} (X : ℝ → Ω → ℝ) {n : ℕ} (t : Fin n → ℝ) :
    sampleVec X t = fun ω i ↦ X (t i) ω := by
  rfl

/-- Sample covariance matrix `(𝐊_X)_{i,j} = R(t_i, t_j)` on `n` instants `t : Fin n → ℝ`
(`journal.tex`, `L128–130`). -/
def sampleCovMatrix (R : ℝ → ℝ → ℝ) {n : ℕ} (t : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ R (t i) (t j)

@[simp]
theorem sampleCovMatrix_apply (R : ℝ → ℝ → ℝ) {n : ℕ} (t : Fin n → ℝ) (i j : Fin n) :
    sampleCovMatrix R t i j = R (t i) (t j) := by
  rfl

theorem sampleCovMatrix_def (R : ℝ → ℝ → ℝ) {n : ℕ} (t : Fin n → ℝ) :
    sampleCovMatrix R t = Matrix.of fun i j ↦ R (t i) (t j) := by
  rfl

/-- Positive semidefiniteness of `sampleCovMatrix R t` for any covariance kernel `R`. -/
theorem posSemidef_sampleCovMatrix_of_isCovarianceKernel {R : ℝ → ℝ → ℝ}
    (hR : IsCovarianceKernel R) {n : ℕ} (t : Fin n → ℝ) :
    (sampleCovMatrix R t).PosSemidef := by
  classical
  let I : Finset ℝ := Finset.univ.image t
  have hI : (Matrix.of fun a b : I ↦ R a b).PosSemidef := hR I
  let g : Fin n → I := fun i ↦ ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩
  have hsub : sampleCovMatrix R t = (Matrix.of fun a b : I ↦ R a b).submatrix g g := by
    ext i j; simp [sampleCovMatrix_apply, g]
  rw [hsub]
  exact hI.submatrix g

/-- **Eq. (1)** (`\label{eq_sample_capacity}`, `L105`): mutual information
`I(t₁ⁿ) = I(𝐗(t₁ⁿ); 𝐘(t₁ⁿ))` (in nats) on `n` sampling instants `t : Fin n → ℝ`. -/
def sampleMutualInfo {Ω : Type*} [MeasurableSpace Ω] (X Y : ℝ → Ω → ℝ) (P : Measure Ω)
    {n : ℕ} (t : Fin n → ℝ) : ℝ :=
  (mutualInfoRV (sampleVec X t) (sampleVec Y t) P).toReal

@[simp]
theorem sampleMutualInfo_apply {Ω : Type*} [MeasurableSpace Ω] (X Y : ℝ → Ω → ℝ) (P : Measure Ω)
    {n : ℕ} (t : Fin n → ℝ) :
    sampleMutualInfo X Y P t = (mutualInfoRV (sampleVec X t) (sampleVec Y t) P).toReal := by
  rfl

theorem sampleMutualInfo_def {Ω : Type*} [MeasurableSpace Ω] (X Y : ℝ → Ω → ℝ) (P : Measure Ω)
    {n : ℕ} (t : Fin n → ℝ) :
    sampleMutualInfo X Y P t = (mutualInfoRV (sampleVec X t) (sampleVec Y t) P).toReal := by
  rfl

/-- Supremum `sup_{t₁ⁿ ⊂ [0, T]} I(t₁ⁿ)` over `n`-sample configurations in `[0, T]`
(`journal.tex`, Eq. (2), `L110`). -/
def windowSampleSup {Ω : Type*} [MeasurableSpace Ω] (X Y : ℝ → Ω → ℝ) (P : Measure Ω)
    (T : ℝ) (n : ℕ) : ℝ :=
  ⨆ t : Fin n → Set.Icc (0 : ℝ) T, sampleMutualInfo X Y P (fun i ↦ (t i : ℝ))

theorem windowSampleSup_def {Ω : Type*} [MeasurableSpace Ω] (X Y : ℝ → Ω → ℝ) (P : Measure Ω)
    (T : ℝ) (n : ℕ) :
    windowSampleSup X Y P T n =
      ⨆ t : Fin n → Set.Icc (0 : ℝ) T, sampleMutualInfo X Y P (fun i ↦ (t i : ℝ)) := by
  rfl

/-- **Eq. (2)** (`\label{eq_finite_time_capacity}`, `L110`) convergence predicate:
`I(T) = lim_{n → ∞} sup_{t₁ⁿ ⊂ [0, T]} I(t₁ⁿ)`. -/
def HasFiniteTimeMutualInfo {Ω : Type*} [MeasurableSpace Ω] (X Y : ℝ → Ω → ℝ) (P : Measure Ω)
    (T I_T : ℝ) : Prop :=
  Tendsto (windowSampleSup X Y P T) atTop (𝓝 I_T)

@[simp]
theorem hasFiniteTimeMutualInfo_iff {Ω : Type*} [MeasurableSpace Ω] {X Y : ℝ → Ω → ℝ}
    {P : Measure Ω} {T I_T : ℝ} :
    HasFiniteTimeMutualInfo X Y P T I_T ↔ Tendsto (windowSampleSup X Y P T) atTop (𝓝 I_T) := by
  rfl

/-- **Eq. (2)** (`\label{eq_finite_time_capacity}`, `L110`) value functional:
`finiteTimeMutualInfo X Y P T = lim_{n → ∞} sup_{t₁ⁿ ⊂ [0, T]} I(t₁ⁿ)`. -/
def finiteTimeMutualInfo {Ω : Type*} [MeasurableSpace Ω] (X Y : ℝ → Ω → ℝ) (P : Measure Ω)
    (T : ℝ) : ℝ :=
  limUnder atTop (windowSampleSup X Y P T)

theorem finiteTimeMutualInfo_def {Ω : Type*} [MeasurableSpace Ω] (X Y : ℝ → Ω → ℝ) (P : Measure Ω)
    (T : ℝ) : finiteTimeMutualInfo X Y P T = limUnder atTop (windowSampleSup X Y P T) := by
  rfl

theorem HasFiniteTimeMutualInfo.finiteTimeMutualInfo_eq {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℝ → Ω → ℝ} {P : Measure Ω} {T I_T : ℝ} (h : HasFiniteTimeMutualInfo X Y P T I_T) :
    finiteTimeMutualInfo X Y P T = I_T := by
  exact h.limUnder_eq

/-- **Eq. (3)** (`journal.tex`, `L117`): finite-sample transmission rate `C(t₁ⁿ) = I(t₁ⁿ) / T`. -/
def sampleTransmissionRate {Ω : Type*} [MeasurableSpace Ω] (X Y : ℝ → Ω → ℝ) (P : Measure Ω)
    (T : ℝ) {n : ℕ} (t : Fin n → ℝ) : ℝ :=
  sampleMutualInfo X Y P t / T

@[simp]
theorem sampleTransmissionRate_apply {Ω : Type*} [MeasurableSpace Ω] (X Y : ℝ → Ω → ℝ)
    (P : Measure Ω) (T : ℝ) {n : ℕ} (t : Fin n → ℝ) :
    sampleTransmissionRate X Y P T t = sampleMutualInfo X Y P t / T := by
  rfl

/-- **Eq. (3)** (`journal.tex`, `L118`): finite-time transmission rate `C(T) = I(T) / T`. -/
def finiteTimeRate (I_T T : ℝ) : ℝ :=
  I_T / T

@[simp]
theorem finiteTimeRate_apply (I_T T : ℝ) : finiteTimeRate I_T T = I_T / T := by
  rfl

/-- Asymptotic infinite-window capacity predicate `C(∞) = lim_{T → ∞} C(T)` (`journal.tex`, `L121`).
-/
def HasAsymptoticCapacity (C_fn : ℝ → ℝ) (C_inf : ℝ) : Prop :=
  Tendsto C_fn atTop (𝓝 C_inf)

@[simp]
theorem hasAsymptoticCapacity_iff {C_fn : ℝ → ℝ} {C_inf : ℝ} :
    HasAsymptoticCapacity C_fn C_inf ↔ Tendsto C_fn atTop (𝓝 C_inf) := by
  rfl

/-- Uniform discretization grid `t_i = (i - 1) T / n` (`1 ≤ i ≤ n`), represented in `0`-indexed
`Fin n` as `i * T / n` (`journal.tex`, `L125`, `L395`). -/
def uniformGrid (T : ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  (i : ℝ) * T / (n : ℝ)

@[simp]
theorem uniformGrid_apply (T : ℝ) (n : ℕ) (i : Fin n) :
    uniformGrid T n i = (i : ℝ) * T / (n : ℝ) := by
  rfl

theorem uniformGrid_def (T : ℝ) (n : ℕ) :
    uniformGrid T n = fun i : Fin n ↦ (i : ℝ) * T / (n : ℝ) := by
  rfl

theorem uniformGrid_mem_Icc {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (i : Fin n) :
    uniformGrid T n i ∈ Set.Icc (0 : ℝ) T := by
  rw [uniformGrid_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Fin.pos i).ne')
  have hi_le : (i : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 i.isLt.le
  refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) hT) hn_pos.le, ?_⟩
  rw [div_le_iff₀ hn_pos, mul_comm T (n : ℝ)]
  exact mul_le_mul_of_nonneg_right hi_le hT

/-! ### 3. Colored-noise Shannon capacity and Section II-C example (Eqs. (6)–(7)) -/

/-- **Eq. (6)** (`\label{eq_shannon_formula}`, `L166`): classical colored-noise Shannon capacity
(in `nat/s`) integrated over ordinary frequency `f ∈ ℝ`:
`C_sh := (1 / 2) ∫_{-∞}^{+∞} log (1 + S_X(f) / S_N(f)) df`. -/
def shannonColoredCapacity (S_X S_N : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ f : ℝ, Real.log (1 + S_X f / S_N f)

@[simp]
theorem shannonColoredCapacity_apply (S_X S_N : ℝ → ℝ) :
    shannonColoredCapacity S_X S_N = (1 / 2 : ℝ) * ∫ f : ℝ, Real.log (1 + S_X f / S_N f) := by
  rfl

/-- Angular-frequency (`ω = 2 π f`) AWGN Shannon capacity (`journal.tex`, Eq. (18), `L300–302`):
`C_sh = (1 / (4 π)) ∫_{-∞}^{+∞} log (1 + S_X(ω) / (n₀ / 2)) dω`. -/
def shannonAngularCapacity (S_X_ang : ℝ → ℝ) (n₀ : ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * ∫ ω : ℝ, Real.log (1 + S_X_ang ω / (n₀ / 2))

@[simp]
theorem shannonAngularCapacity_apply (S_X_ang : ℝ → ℝ) (n₀ : ℝ) :
    shannonAngularCapacity S_X_ang n₀ =
      (1 / (4 * Real.pi)) * ∫ ω : ℝ, Real.log (1 + S_X_ang ω / (n₀ / 2)) := by
  rfl

/-- Equivalence between ordinary-frequency `shannonColoredCapacity` and angular-frequency
`shannonAngularCapacity` under `ω = 2 π f` (`journal.tex`, `L88–89`, `L166`, `L301`). -/
theorem shannonColoredCapacity_eq_shannonAngularCapacity (S_X_ang : ℝ → ℝ) (n₀ : ℝ) :
    shannonColoredCapacity (fun f ↦ S_X_ang (2 * Real.pi * f)) (fun _ ↦ n₀ / 2) =
      shannonAngularCapacity S_X_ang n₀ := by
  rw [shannonColoredCapacity_apply, shannonAngularCapacity_apply]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hchg := Measure.integral_comp_mul_left
    (fun ω : ℝ ↦ Real.log (1 + S_X_ang ω / (n₀ / 2))) (2 * Real.pi)
  rw [abs_inv, abs_of_pos h2pi, smul_eq_mul] at hchg
  rw [hchg]
  ring

/-- **Eq. (7)** (`\label{eq_correlation_examples_1}`, `L155`, `L162`): band-limited signal
autocorrelation `R_X(t₁, t₂) = sinc(10 (t₁ - t₂))` with normalized `sinc(x) = sin(π x) / (π x)`. -/
def bandlimitedSincAutocorr (t₁ t₂ : ℝ) : ℝ :=
  Real.sinc (Real.pi * (10 * (t₁ - t₂)))

@[simp]
theorem bandlimitedSincAutocorr_apply (t₁ t₂ : ℝ) :
    bandlimitedSincAutocorr t₁ t₂ = Real.sinc (Real.pi * (10 * (t₁ - t₂))) := by
  rfl

/-- **Eq. (7)** (`\label{eq_correlation_examples_1}`, `L157`): rectangular signal PSD
`S_X(f) = 0.1 × 1_{[-5, 5]}(f)`. -/
def bandlimitedRectPSD (f : ℝ) : ℝ :=
  Set.indicator (Set.Icc (-5 : ℝ) 5) (fun _ ↦ (1 / 10 : ℝ)) f

@[simp]
theorem bandlimitedRectPSD_apply (f : ℝ) :
    bandlimitedRectPSD f = Set.indicator (Set.Icc (-5 : ℝ) 5) (fun _ ↦ (1 / 10 : ℝ)) f := by
  rfl

/-- **Eq. (7)** (`\label{eq_correlation_examples_1}`, `L156`): exponential noise autocorrelation
`R_N(t₁, t₂) = exp(-|t₁ - t₂|)`. -/
def expNoiseAutocorr (t₁ t₂ : ℝ) : ℝ :=
  Real.exp (-|t₁ - t₂|)

@[simp]
theorem expNoiseAutocorr_apply (t₁ t₂ : ℝ) :
    expNoiseAutocorr t₁ t₂ = Real.exp (-|t₁ - t₂|) := by
  rfl

/-- **Eq. (7)** (`\label{eq_correlation_examples_1}`, `L158`): Lorentzian noise PSD
`S_N(f) = 2 / (1 + (2 π f)²)`. -/
def expNoisePSD (f : ℝ) : ℝ :=
  2 / (1 + (2 * Real.pi * f) ^ 2)

@[simp]
theorem expNoisePSD_apply (f : ℝ) :
    expNoisePSD f = 2 / (1 + (2 * Real.pi * f) ^ 2) := by
  rfl

/-! ### 4. AWGN rectangular-pulse discretization and Mercer expansion (Section III-A & App. A) -/

/-- Rectangular-pulse sampling filter `ξ(t)` of width `T / n` and gain `n / T` (`journal.tex`,
Appendix A, `L415`). -/
def rectPulseFilter (T : ℝ) (n : ℕ) : ℝ → ℝ :=
  Set.indicator (Set.Icc (0 : ℝ) (T / (n : ℝ))) (fun _ ↦ (n : ℝ) / T)

@[simp]
theorem rectPulseFilter_of_mem {T : ℝ} {n : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (T / (n : ℝ))) :
    rectPulseFilter T n t = (n : ℝ) / T := by
  exact Set.indicator_of_mem ht _

/-- **Appendix A AWGN filtered sample variance (`journal.tex`, `L417–423`)**: passing white noise
of two-sided PSD `n₀ / 2` through the rectangular filter `rectPulseFilter T n` yields variance
`(n₀ / 2) ∫_0^{T/n} ξ(t)² dt = (n₀ / 2) * (n / T)`. -/
theorem awgnFilteredSampleVariance {T n₀ : ℝ} {n : ℕ} (hT : 0 < T) (hn : 0 < n) :
    (n₀ / 2) * (∫ t in (0 : ℝ)..(T / (n : ℝ)), rectPulseFilter T n t ^ 2) =
      (n₀ / 2) * ((n : ℝ) / T) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hlen : 0 ≤ T / (n : ℝ) := div_nonneg hT.le hn_pos.le
  have hcongr : ∫ t in (0 : ℝ)..(T / (n : ℝ)), rectPulseFilter T n t ^ 2 =
      ∫ _ in (0 : ℝ)..(T / (n : ℝ)), ((n : ℝ) / T) ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hlen] at ht
    simp [rectPulseFilter_of_mem ht]
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [hT.ne', hn_pos.ne']

/-- Discretized AWGN finite-sample mutual information on the uniform grid `uniformGrid T n`:
`(1 / 2) log det (I_n + (2 T / (n n₀)) 𝐊_X)` (`journal.tex`, Appendix A, Eq. (25), `L428–429`). -/
def awgnSampleMutualInfo (R_X : ℝ → ℝ → ℝ) (T n₀ : ℝ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.log
    ((1 + ((2 * T) / ((n : ℝ) * n₀)) • sampleCovMatrix R_X (uniformGrid T n)).det)

@[simp]
theorem awgnSampleMutualInfo_apply (R_X : ℝ → ℝ → ℝ) (T n₀ : ℝ) (n : ℕ) :
    awgnSampleMutualInfo R_X T n₀ n =
      (1 / 2 : ℝ) * Real.log
        ((1 + ((2 * T) / ((n : ℝ) * n₀)) • sampleCovMatrix R_X (uniformGrid T n)).det) := by
  rfl

/-- **Section III-A Mercer expansion on `[0, T]` (`journal.tex`, Eqs. (8)–(10), `L188–204`)**:
`(lam, φ)` is a positive `L²([0, T])`-orthonormal eigenpair expansion of `R_X` on `[0, T]` with
pointwise, absolute, and uniform convergence on `[0, T] × [0, T]`. -/
structure IsMercerExpansionOnWindow (R_X : ℝ → ℝ → ℝ) (T : ℝ) {ι : Type*} [DecidableEq ι]
    (lam : ι → ℝ) (φ : ι → C(ℝ, ℝ)) : Prop where
  lam_pos : ∀ k, 0 < lam k
  lam_summable : Summable lam
  orthonormal : ∀ i j, (∫ t in (0 : ℝ)..T, φ i t * φ j t) = if i = j then 1 else 0
  eigenpair : ∀ k, ∀ t₁ ∈ Set.Icc (0 : ℝ) T,
    (∫ t₂ in (0 : ℝ)..T, R_X t₁ t₂ * φ k t₂) = lam k * φ k t₁
  hasSum : ∀ t₁ ∈ Set.Icc (0 : ℝ) T, ∀ t₂ ∈ Set.Icc (0 : ℝ) T,
    HasSum (fun k ↦ lam k * φ k t₁ * φ k t₂) (R_X t₁ t₂)
  abs_summable : ∀ t₁ ∈ Set.Icc (0 : ℝ) T, ∀ t₂ ∈ Set.Icc (0 : ℝ) T,
    Summable (fun k ↦ |lam k * φ k t₁ * φ k t₂|)
  tendstoUniformlyOn : TendstoUniformlyOn
    (fun f : Finset ι ↦ fun p : ℝ × ℝ ↦ ∑ k ∈ f, lam k * φ k p.1 * φ k p.2)
    (fun p : ℝ × ℝ ↦ R_X p.1 p.2) atTop (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T)

/-- Existence of a countable Mercer expansion on `[0, T]` (`T > 0`) for any continuous
positive-semidefinite autocorrelation kernel `R_X`, deduced directly from
`MeasureTheory.exists_mercerExpansion_Icc`. -/
theorem exists_isMercerExpansionOnWindow {R_X : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hR_cont : Continuous fun p : ℝ × ℝ ↦ R_X p.1 p.2)
    (hR_psd : IsCovarianceKernel R_X) :
    ∃ (ι : Type) (_ : Countable ι) (_ : DecidableEq ι) (lam : ι → ℝ) (φ : ι → C(ℝ, ℝ)),
      IsMercerExpansionOnWindow R_X T lam φ ∧
      (∑' k, lam k = ∫ t in (0 : ℝ)..T, R_X t t) ∧
      (∑' k, lam k ^ 2 = ∫ t₁ in (0 : ℝ)..T, ∫ t₂ in (0 : ℝ)..T, R_X t₁ t₂ ^ 2) := by
  let K : C(Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T, ℝ) :=
    ⟨fun p ↦ R_X p.1.1 p.2.1,
      hR_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))⟩
  have hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) T),
      (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef := fun n x ↦
    posSemidef_sampleCovMatrix_of_isCovarianceKernel hR_psd (fun i ↦ (x i : ℝ))
  obtain ⟨ι, hc, hd, lam, φ, hpos, hsum, htr, hhs, horth, heig, hhas, habs, hunif⟩ :=
    exists_mercerExpansion_Icc hT hK_psd (K' := R_X) (fun _ _ ↦ rfl)
  exact ⟨ι, hc, hd, lam, φ, ⟨hpos, hsum, horth, heig, hhas, habs, hunif⟩, htr, hhs⟩

/-- Existence of a `ℕ`-indexed nonincreasing Mercer expansion on `[0, T]` (`T > 0`) for any
continuous strictly positive-definite autocorrelation kernel `R_X`, deduced from
`MeasureTheory.exists_nat_mercerExpansion_Icc_of_isStrictlyPosDef`. -/
theorem exists_nat_isMercerExpansionOnWindow_of_isStrictlyPosDef {R_X : ℝ → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hR_cont : Continuous fun p : ℝ × ℝ ↦ R_X p.1 p.2)
    (hR_spd : Matrix.IsStrictlyPosDef R_X) :
    ∃ (lam : ℕ → ℝ) (φ : ℕ → C(ℝ, ℝ)),
      Antitone lam ∧
      IsMercerExpansionOnWindow R_X T lam φ ∧
      (∑' k, lam k = ∫ t in (0 : ℝ)..T, R_X t t) ∧
      (∑' k, lam k ^ 2 = ∫ t₁ in (0 : ℝ)..T, ∫ t₂ in (0 : ℝ)..T, R_X t₁ t₂ ^ 2) := by
  let K : C(Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T, ℝ) :=
    ⟨fun p ↦ R_X p.1.1 p.2.1,
      hR_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))⟩
  have hK_spd : Matrix.IsStrictlyPosDef fun x y : Set.Icc (0 : ℝ) T ↦ K (x, y) :=
    hR_spd.comp_injective Subtype.coe_injective
  have hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) T),
      (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef := fun n x ↦
    hK_spd.posSemidef.submatrix x
  obtain ⟨lam, φ, hpos, hanti, hsum, htr, hhs, horth, heig, hhas, habs, _⟩ :=
    exists_nat_mercerExpansion_Icc_of_isStrictlyPosDef hT hK_spd (K' := R_X) (fun _ _ ↦ rfl)
  obtain ⟨_, _, _, _, hunif_fin⟩ :=
    mercer_completeness_Icc_of_tsum_eq hT (K := K) (K' := R_X)
      hK_psd (fun _ _ ↦ rfl) lam φ hpos horth heig htr
  exact ⟨lam, φ, hanti, ⟨hpos, hsum, horth, heig, hhas, habs, hunif_fin⟩, htr, hhs⟩

/-- Mercer spectral series `(1 / 2) ∑_k log (1 + λ_k / (n₀ / 2))` (`journal.tex`, Theorem 1,
Eq. (11), `L211`). -/
def mercerSeriesMutualInfo (n₀ : ℝ) {ι : Type*} (lam : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' k : ι, Real.log (1 + lam k / (n₀ / 2))

@[simp]
theorem mercerSeriesMutualInfo_apply (n₀ : ℝ) {ι : Type*} (lam : ι → ℝ) :
    mercerSeriesMutualInfo n₀ lam = (1 / 2 : ℝ) * ∑' k : ι, Real.log (1 + lam k / (n₀ / 2)) := by
  rfl

/-- Mercer spectral rate `(1 / (2 T)) ∑_k log (1 + λ_k / (n₀ / 2))` (`journal.tex`, Theorem 2,
Eq. (19), `L317`). -/
def mercerSeriesRate (T n₀ : ℝ) {ι : Type*} (lam : ι → ℝ) : ℝ :=
  (1 / (2 * T)) * ∑' k : ι, Real.log (1 + lam k / (n₀ / 2))

@[simp]
theorem mercerSeriesRate_apply (T n₀ : ℝ) {ι : Type*} (lam : ι → ℝ) :
    mercerSeriesRate T n₀ lam = (1 / (2 * T)) * ∑' k : ι, Real.log (1 + lam k / (n₀ / 2)) := by
  rfl

theorem mercerSeriesRate_eq_div (T n₀ : ℝ) {ι : Type*} (lam : ι → ℝ) :
    mercerSeriesRate T n₀ lam = finiteTimeRate (mercerSeriesMutualInfo n₀ lam) T := by
  simp only [mercerSeriesRate_apply, finiteTimeRate_apply, mercerSeriesMutualInfo_apply]
  ring

end Papers.arxiv_2111_00444

end
