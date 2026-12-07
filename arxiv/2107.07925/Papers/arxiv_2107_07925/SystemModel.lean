module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangda Zhi, Cunhua Pan, Hong Ren, Kezhi
   Wang, "Ergodic Rate Analysis of Reconfigurable Intelligent Surface-Aided Massive MIMO Systems
   with ZF Detectors", arXiv:2107.07925 (v2), https://arxiv.org/abs/2107.07925. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# RIS-Aided Massive MIMO System Model and Zero-Forcing Ergodic Rate Bound

Formalization of the uplink reconfigurable intelligent surface (RIS)-aided massive MIMO system
model, channel matrices, statistical channel state information (CSI) covariance matrices,
zero-forcing (ZF) detector, post-ZF noise covariance, signal-to-interference-plus-noise ratio
(SINR), and Jensen ergodic rate lower bound from Zhi, Pan, Ren, and Wang (`arXiv:2107.07925v2`).

## Main declarations

* `Papers.arxiv_2107_07925.uspaArrayResponse`,
  `Papers.arxiv_2107_07925.uspaArrayResponseVec`: two-dimensional uniform squared planar array
  (USPA) steering vector on `Fin s × Fin s` and `Fin (s * s)`, with entrywise unit modulus
  (`norm_uspaArrayResponse`) and squared-norm inner product (`dotProduct_star_uspaArrayResponse`).
* `Papers.arxiv_2107_07925.directPathLossMatrix`,
  `Papers.arxiv_2107_07925.directPathLossCov`, `Papers.arxiv_2107_07925.uspaChannelH1`,
  `Papers.arxiv_2107_07925.losChannelH2Bar`, `Papers.arxiv_2107_07925.phaseShiftMatrix`,
  `Papers.arxiv_2107_07925.phaseShiftMatrixOfVec`,
  `Papers.arxiv_2107_07925.ricianChannelH2`, `Papers.arxiv_2107_07925.directChannelD`,
  `Papers.arxiv_2107_07925.cascadedChannelG`, `Papers.arxiv_2107_07925.aggregatedChannelQ`:
  direct Rayleigh path-loss matrices, LoS user-RIS USPA channel, rank-one LoS RIS-BS channel,
  unitary RIS phase-shift matrices, Rician RIS-BS channel, cascaded channel, and aggregated
  channel.
* `Papers.arxiv_2107_07925.lambdaMatrix`,
  `Papers.arxiv_2107_07925.aggregatedChannelCov`,
  `Papers.arxiv_2107_07925.effectiveWishartScale`: statistical CSI matrices together with
  positive definiteness (`posDef_lambdaMatrix`, `posDef_aggregatedChannelCov`,
  `posDef_effectiveWishartScale`).
* `Papers.arxiv_2107_07925.zfDetector`, `Papers.arxiv_2107_07925.zfDetectedSignal`,
  `Papers.arxiv_2107_07925.zfNoiseCovariance_eq`, `Papers.arxiv_2107_07925.zfSINR`,
  `Papers.arxiv_2107_07925.ergodicRate`, `Papers.arxiv_2107_07925.convexOn_logb_one_add_div`,
  `Papers.arxiv_2107_07925.ergodicRate_jensen_lower_bound`: ZF detector orthogonality,
  interference-free detected symbol decomposition, proper complex Gaussian post-ZF noise law and
  covariance entry, convexity of `x ↦ log₂(1 + c / x)` on `(0, ∞)`, and Jensen's ergodic rate
  lower bound.

## Source correspondence

* `IRS_ZF.tex` (`arXiv:2107.07925v2`):
  * Section II, `\label{D}`: `directPathLossMatrix`, `directPathLossCov`, `directChannelD`,
    `directPathLossMatrix_conjTranspose_mul_self`.
  * Section II, `\label{H1}` and `\label{USPA}`: `uspaArrayResponse`, `uspaArrayResponseVec`,
    `norm_uspaArrayResponse`, `dotProduct_star_uspaArrayResponse`, `uspaChannelH1`.
  * Section II, `\label{H2}`: `losChannelH2Bar`, `losChannelH2Bar_conjTranspose_mul_self`,
    `phaseShiftMatrix`, `phaseShiftMatrixOfVec`, `ricianChannelH2`, `cascadedChannelG`,
    `aggregatedChannelQ`.
  * Section II, `\label{lb}`: `zfDetector`,
    `zfDetector_conjTranspose_mul`, `zfDetectedSignal`, `zfDetectedSignal_eq`,
    `zfNoiseCovariance_eq`, `zfSINR`, `ergodicRate`, `convexOn_logb_one_add_div`,
    `ergodicRate_jensen_lower_bound`.
  * Section III, `\label{rate}`: `lambdaMatrix`, `aggregatedChannelCov`,
    `effectiveWishartScale`, `posDef_lambdaMatrix`, `posDef_aggregatedChannelCov`,
    `posDef_effectiveWishartScale`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2107_07925

/-! ### Uniform Squared Planar Array (USPA) Steering Vectors -/

/-- Two-dimensional Uniform Squared Planar Array (USPA) steering vector on a `s × s` grid
with element spacing `d`, carrier wavelength `lam`, azimuth angle `thetaA`, and elevation angle
`thetaE`. -/
def uspaArrayResponse (s : ℕ) (d lam thetaA thetaE : ℝ) : Fin s × Fin s → ℂ :=
  fun (x, y) ↦ Complex.exp (Complex.I * (2 * Real.pi * (d / lam) *
    ((x : ℝ) * Real.sin thetaE * Real.sin thetaA + (y : ℝ) * Real.cos thetaE)))

@[simp, grind =]
theorem uspaArrayResponse_apply (s : ℕ) (d lam thetaA thetaE : ℝ) (x y : Fin s) :
    uspaArrayResponse s d lam thetaA thetaE (x, y) = Complex.exp (Complex.I *
      (2 * Real.pi * (d / lam) *
        ((x : ℝ) * Real.sin thetaE * Real.sin thetaA + (y : ℝ) * Real.cos thetaE))) := rfl

/-- Flattened USPA steering vector of length `s * s` indexed by `Fin (s * s)`. -/
def uspaArrayResponseVec (s : ℕ) (d lam thetaA thetaE : ℝ) : Fin (s * s) → ℂ :=
  uspaArrayResponse s d lam thetaA thetaE ∘ finProdFinEquiv.symm

@[simp, grind =]
theorem uspaArrayResponseVec_apply (s : ℕ) (d lam thetaA thetaE : ℝ) (n : Fin (s * s)) :
    uspaArrayResponseVec s d lam thetaA thetaE n =
      uspaArrayResponse s d lam thetaA thetaE (finProdFinEquiv.symm n) := rfl

/-- Every entry of a USPA steering vector has unit complex modulus. -/
theorem norm_uspaArrayResponse (s : ℕ) (d lam thetaA thetaE : ℝ) (idx : Fin s × Fin s) :
    ‖uspaArrayResponse s d lam thetaA thetaE idx‖ = 1 := by
  rcases idx with ⟨x, y⟩
  have hre : Complex.I * (2 * Real.pi * (d / lam) *
      ((x : ℝ) * Real.sin thetaE * Real.sin thetaA + (y : ℝ) * Real.cos thetaE)) =
      ((2 * Real.pi * (d / lam) * ((x : ℝ) * Real.sin thetaE * Real.sin thetaA +
        (y : ℝ) * Real.cos thetaE) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [uspaArrayResponse_apply, hre]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Every entry of a flattened USPA steering vector has unit complex modulus. -/
theorem norm_uspaArrayResponseVec (s : ℕ) (d lam thetaA thetaE : ℝ) (n : Fin (s * s)) :
    ‖uspaArrayResponseVec s d lam thetaA thetaE n‖ = 1 :=
  norm_uspaArrayResponse s d lam thetaA thetaE (finProdFinEquiv.symm n)

private theorem star_mul_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def]; simpa [hz] using Complex.conj_mul' z

private theorem mul_star_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [mul_comm]; exact star_mul_self_of_norm_eq_one hz

/-- The Hermitian inner product of a `s × s` USPA steering vector with itself equals `s * s`. -/
theorem dotProduct_star_uspaArrayResponse (s : ℕ) (d lam thetaA thetaE : ℝ) :
    star (uspaArrayResponse s d lam thetaA thetaE) ⬝ᵥ
        uspaArrayResponse s d lam thetaA thetaE = ((s * s : ℕ) : ℂ) := by
  have hterm : ∀ idx : Fin s × Fin s, star (uspaArrayResponse s d lam thetaA thetaE idx) *
      uspaArrayResponse s d lam thetaA thetaE idx = 1 :=
    fun idx ↦ star_mul_self_of_norm_eq_one (norm_uspaArrayResponse s d lam thetaA thetaE idx)
  simp_rw [dotProduct, Pi.star_apply, hterm]; simp

/-- The Hermitian inner product of a flattened `Fin (s * s)` USPA steering vector with itself
equals `s * s`. -/
theorem dotProduct_star_uspaArrayResponseVec (s : ℕ) (d lam thetaA thetaE : ℝ) :
    star (uspaArrayResponseVec s d lam thetaA thetaE) ⬝ᵥ
        uspaArrayResponseVec s d lam thetaA thetaE = ((s * s : ℕ) : ℂ) := by
  have hterm : ∀ n : Fin (s * s), star (uspaArrayResponseVec s d lam thetaA thetaE n) *
      uspaArrayResponseVec s d lam thetaA thetaE n = 1 :=
    fun n ↦ star_mul_self_of_norm_eq_one (norm_uspaArrayResponseVec s d lam thetaA thetaE n)
  simp_rw [dotProduct, Pi.star_apply, hterm]; simp

/-! ### RIS-Aided Massive MIMO Channels and Statistical CSI Matrices -/

/-- Square-root direct-link path-loss matrix `Ω_d^{1/2} = diag(√γ₁, ..., √γ_K)`. -/
def directPathLossMatrix {K : ℕ} (γ : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal fun k ↦ (√(γ k) : ℂ)

@[simp, grind =]
theorem directPathLossMatrix_apply {K : ℕ} (γ : Fin K → ℝ) (i j : Fin K) :
    directPathLossMatrix γ i j = if i = j then (√(γ i) : ℂ) else 0 :=
  Matrix.diagonal_apply _ i j

/-- Direct-link path-loss covariance matrix `Ω_d = diag(γ₁, ..., γ_K)`. -/
def directPathLossCov {K : ℕ} (γ : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal fun k ↦ (γ k : ℂ)

theorem directPathLossCov_def {K : ℕ} (γ : Fin K → ℝ) :
    directPathLossCov γ = Matrix.diagonal fun k ↦ (γ k : ℂ) := rfl

@[simp, grind =]
theorem directPathLossCov_apply {K : ℕ} (γ : Fin K → ℝ) (i j : Fin K) :
    directPathLossCov γ i j = if i = j then (γ i : ℂ) else 0 :=
  Matrix.diagonal_apply _ i j

/-- `directPathLossMatrix γ` is Hermitian for any real path-loss profile `γ`. -/
theorem isHermitian_directPathLossMatrix {K : ℕ} (γ : Fin K → ℝ) :
    (directPathLossMatrix γ).IsHermitian := by
  ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]

/-- When all path-loss coefficients `γ k` are nonnegative, `(Ω_d^{1/2})ᴴ * Ω_d^{1/2} = Ω_d`. -/
theorem directPathLossMatrix_conjTranspose_mul_self {K : ℕ} {γ : Fin K → ℝ}
    (hγ : ∀ k, 0 ≤ γ k) :
    (directPathLossMatrix γ)ᴴ * directPathLossMatrix γ = directPathLossCov γ := by
  rw [(isHermitian_directPathLossMatrix γ).eq, directPathLossMatrix, directPathLossCov,
    Matrix.diagonal_mul_diagonal]
  congr 1; ext k; exact_mod_cast Real.mul_self_sqrt (hγ k)

/-- `directPathLossCov γ` is positive semidefinite when `∀ k, 0 ≤ γ k`. -/
theorem posSemidef_directPathLossCov {K : ℕ} {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) :
    (directPathLossCov γ).PosSemidef :=
  Matrix.PosSemidef.diagonal fun k ↦ Complex.zero_le_real.mpr (hγ k)

/-- `directPathLossCov γ` is positive definite when `∀ k, 0 < γ k`. -/
theorem posDef_directPathLossCov {K : ℕ} {γ : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) :
    (directPathLossCov γ).PosDef :=
  Matrix.PosDef.diagonal fun k ↦ Complex.zero_lt_real.mpr (hγ k)

/-- User-to-RIS LoS channel matrix `H₁ ∈ ℂ^{(sN*sN) × K}` with `k`-th column
`√(α k) • a_{sN²}(φa k, φe k)`. -/
def uspaChannelH1 (sN K : ℕ) (d lam : ℝ) (α φa φe : Fin K → ℝ) :
    Matrix (Fin (sN * sN)) (Fin K) ℂ :=
  Matrix.of fun n k ↦ (√(α k) : ℂ) * uspaArrayResponseVec sN d lam (φa k) (φe k) n

@[simp, grind =]
theorem uspaChannelH1_apply (sN K : ℕ) (d lam : ℝ) (α φa φe : Fin K → ℝ)
    (n : Fin (sN * sN)) (k : Fin K) :
    uspaChannelH1 sN K d lam α φa φe n k =
      (√(α k) : ℂ) * uspaArrayResponseVec sN d lam (φa k) (φe k) n := rfl

/-- The `k`-th diagonal entry of `H₁ᴴ * H₁` equals `α k * (sN * sN)` when `0 ≤ α k`. -/
theorem conjTranspose_mul_uspaChannelH1_diag (sN K : ℕ) (d lam : ℝ)
    (α φa φe : Fin K → ℝ) (k : Fin K) (hα : 0 ≤ α k) :
    ((uspaChannelH1 sN K d lam α φa φe)ᴴ * uspaChannelH1 sN K d lam α φa φe) k k =
      ((α k * (sN * sN : ℕ) : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, uspaChannelH1_apply, star_mul,
    Complex.star_def, Complex.conj_ofReal]
  have hsqrt : (√(α k) : ℂ) * (√(α k) : ℂ) = (α k : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hα
  have hsum :
      (∑ x : Fin (sN * sN),
        ((starRingEnd ℂ) (uspaArrayResponseVec sN d lam (φa k) (φe k) x) * (√(α k) : ℂ)) *
          ((√(α k) : ℂ) * uspaArrayResponseVec sN d lam (φa k) (φe k) x)) =
        (α k : ℂ) * (star (uspaArrayResponseVec sN d lam (φa k) (φe k)) ⬝ᵥ
          uspaArrayResponseVec sN d lam (φa k) (φe k)) := by
    simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_assoc, ← mul_assoc (√(α k) : ℂ), hsqrt]
    dsimp only [Complex.star_def]
    ring
  rw [hsum, dotProduct_star_uspaArrayResponseVec]
  push_cast; ring

/-- The Gram matrix `H₁ᴴ * H₁` of `uspaChannelH1` is always positive semidefinite. -/
theorem posSemidef_conjTranspose_mul_uspaChannelH1 (sN K : ℕ) (d lam : ℝ)
    (α φa φe : Fin K → ℝ) :
    ((uspaChannelH1 sN K d lam α φa φe)ᴴ * uspaChannelH1 sN K d lam α φa φe).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

/-- Rank-one LoS RIS-to-BS channel matrix `H̄₂ = a_M * a_Nᴴ`. -/
def losChannelH2Bar (M N : ℕ) (aM : Fin M → ℂ) (aN : Fin N → ℂ) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.vecMulVec aM (star aN)

@[simp, grind =]
theorem losChannelH2Bar_apply (M N : ℕ) (aM : Fin M → ℂ) (aN : Fin N → ℂ)
    (m : Fin M) (n : Fin N) :
    losChannelH2Bar M N aM aN m n = aM m * star (aN n) :=
  rfl

/-- When `a_Mᴴ a_M = M`, the rank-one LoS product satisfies `H̄₂ᴴ * H̄₂ = M • (a_N * a_Nᴴ)`. -/
theorem losChannelH2Bar_conjTranspose_mul_self (M N : ℕ) {aM : Fin M → ℂ} (aN : Fin N → ℂ)
    (haM : star aM ⬝ᵥ aM = (M : ℂ)) :
    (losChannelH2Bar M N aM aN)ᴴ * losChannelH2Bar M N aM aN =
      (M : ℂ) • Matrix.vecMulVec aN (star aN) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, losChannelH2Bar_apply, star_mul,
    star_star, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  have hsum :
      (∑ m : Fin M, (aN i * star (aM m)) * (aM m * star (aN j))) =
        (star aM ⬝ᵥ aM) * (aN i * star (aN j)) := by
    simp only [dotProduct, Pi.star_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsum, haM]

/-- Diagonal RIS phase-shift matrix `Φ = diag(exp(i θ₁), ..., exp(i θ_N))`. -/
def phaseShiftMatrix {N : ℕ} (θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n ↦ Complex.exp (Complex.I * θ n)

@[simp, grind =]
theorem phaseShiftMatrix_apply {N : ℕ} (θ : Fin N → ℝ) (i j : Fin N) :
    phaseShiftMatrix θ i j = if i = j then Complex.exp (Complex.I * θ i) else 0 :=
  Matrix.diagonal_apply _ i j

/-- Unitarity of `phaseShiftMatrix θ`: `Φᴴ * Φ = 1`. -/
theorem phaseShiftMatrix_conjTranspose_mul_self {N : ℕ} (θ : Fin N → ℝ) :
    (phaseShiftMatrix θ)ᴴ * phaseShiftMatrix θ = 1 := by
  rw [phaseShiftMatrix, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1; ext n
  refine star_mul_self_of_norm_eq_one ?_
  dsimp only; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

/-- Unitarity of `phaseShiftMatrix θ`: `Φ * Φᴴ = 1`. -/
theorem phaseShiftMatrix_mul_conjTranspose_self {N : ℕ} (θ : Fin N → ℝ) :
    phaseShiftMatrix θ * (phaseShiftMatrix θ)ᴴ = 1 := by
  rw [phaseShiftMatrix, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1; ext n
  exact mul_star_self_of_norm_eq_one (by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _)

/-- Diagonal RIS phase-shift matrix parameterized by `v` via `Φ = diag(vᴴ)`. -/
def phaseShiftMatrixOfVec {N : ℕ} (v : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (star v)

@[simp, grind =]
theorem phaseShiftMatrixOfVec_apply {N : ℕ} (v : Fin N → ℂ) (i j : Fin N) :
    phaseShiftMatrixOfVec v i j = if i = j then star (v i) else 0 :=
  Matrix.diagonal_apply _ i j

/-- Unitarity of `phaseShiftMatrixOfVec v` under unit-modulus constraints: `Φᴴ * Φ = 1`. -/
theorem phaseShiftMatrixOfVec_conjTranspose_mul_self {N : ℕ} {v : Fin N → ℂ}
    (hv : ∀ n, ‖v n‖ = 1) : (phaseShiftMatrixOfVec v)ᴴ * phaseShiftMatrixOfVec v = 1 := by
  rw [phaseShiftMatrixOfVec, Matrix.diagonal_conjTranspose, star_star,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext n; exact mul_star_self_of_norm_eq_one (hv n)

/-- Unitarity of `phaseShiftMatrixOfVec v` under unit-modulus constraints: `Φ * Φᴴ = 1`. -/
theorem phaseShiftMatrixOfVec_mul_conjTranspose_self {N : ℕ} {v : Fin N → ℂ}
    (hv : ∀ n, ‖v n‖ = 1) : phaseShiftMatrixOfVec v * (phaseShiftMatrixOfVec v)ᴴ = 1 := by
  rw [phaseShiftMatrixOfVec, Matrix.diagonal_conjTranspose, star_star,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext n; exact star_mul_self_of_norm_eq_one (hv n)

/-- Action of `(phaseShiftMatrixOfVec v)ᴴ` on `a_N`: `Φᴴ *ᵥ a_N = diag(a_N) *ᵥ v`. -/
theorem phaseShiftMatrixOfVec_conjTranspose_mulVec {N : ℕ} (v aN : Fin N → ℂ) :
    (phaseShiftMatrixOfVec v)ᴴ *ᵥ aN = Matrix.diagonal aN *ᵥ v := by
  rw [phaseShiftMatrixOfVec, Matrix.diagonal_conjTranspose, star_star]
  ext n; simp [Matrix.mulVec_diagonal, mul_comm]

/-- Rician RIS-to-BS channel `H₂ = √(β δ / (δ + 1)) • H̄₂ + √(β / (δ + 1)) • H̃₂`. -/
def ricianChannelH2 {M N : ℕ} (β δ : ℝ) (Hbar2 Htilde2 : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin M) (Fin N) ℂ :=
  (√(β * δ / (δ + 1)) : ℂ) • Hbar2 + (√(β / (δ + 1)) : ℂ) • Htilde2

theorem ricianChannelH2_def {M N : ℕ} (β δ : ℝ) (Hbar2 Htilde2 : Matrix (Fin M) (Fin N) ℂ) :
    ricianChannelH2 β δ Hbar2 Htilde2 =
      (√(β * δ / (δ + 1)) : ℂ) • Hbar2 + (√(β / (δ + 1)) : ℂ) • Htilde2 := rfl

/-- Direct user-to-BS Rayleigh channel `D = D̃ * Ω_d^{1/2}`. -/
def directChannelD {M K : ℕ} (Dtilde : Matrix (Fin M) (Fin K) ℂ) (γ : Fin K → ℝ) :
    Matrix (Fin M) (Fin K) ℂ := Dtilde * directPathLossMatrix γ

theorem directChannelD_def {M K : ℕ} (Dtilde : Matrix (Fin M) (Fin K) ℂ) (γ : Fin K → ℝ) :
    directChannelD Dtilde γ = Dtilde * directPathLossMatrix γ := rfl

/-- Cascaded user-RIS-BS channel `G = H₂ * Φ * H₁`. -/
def cascadedChannelG {M N K : ℕ} (H2 : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (H1 : Matrix (Fin N) (Fin K) ℂ) :
    Matrix (Fin M) (Fin K) ℂ := H2 * Φ * H1

theorem cascadedChannelG_def {M N K : ℕ} (H2 : Matrix (Fin M) (Fin N) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (H1 : Matrix (Fin N) (Fin K) ℂ) :
    cascadedChannelG H2 Φ H1 = H2 * Φ * H1 := rfl

/-- Aggregated uplink channel `Q = G + D`. -/
def aggregatedChannelQ {M K : ℕ} (G D : Matrix (Fin M) (Fin K) ℂ) :
    Matrix (Fin M) (Fin K) ℂ := G + D

theorem aggregatedChannelQ_def {M K : ℕ} (G D : Matrix (Fin M) (Fin K) ℂ) :
    aggregatedChannelQ G D = G + D := rfl

/-- Conjugate-transpose expansion of the aggregated Rician-Rayleigh channel `Qᴴ`. -/
theorem aggregatedChannelQ_conjTranspose {M N K : ℕ} (β δ : ℝ)
    (Hbar2 Htilde2 : Matrix (Fin M) (Fin N) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (Dtilde : Matrix (Fin M) (Fin K) ℂ) (γ : Fin K → ℝ) :
    (aggregatedChannelQ
        (cascadedChannelG (ricianChannelH2 β δ Hbar2 Htilde2) Φ H1)
        (directChannelD Dtilde γ))ᴴ =
      (√(β * δ / (δ + 1)) : ℂ) • (H1ᴴ * Φᴴ * Hbar2ᴴ) +
        (√(β / (δ + 1)) : ℂ) • (H1ᴴ * Φᴴ * Htilde2ᴴ) +
        directPathLossMatrix γ * Dtildeᴴ := by
  simp only [aggregatedChannelQ, cascadedChannelG, ricianChannelH2, directChannelD,
    Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, (isHermitian_directPathLossMatrix γ).eq,
    Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Statistical CSI matrix `Λ = β • (H₁ᴴ * H₁) + (δ + 1) • Ω_d`. -/
def lambdaMatrix {N K : ℕ} (β δ : ℝ) (H1 : Matrix (Fin N) (Fin K) ℂ) (γ : Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℂ := (β : ℂ) • (H1ᴴ * H1) + ((δ + 1 : ℝ) : ℂ) • directPathLossCov γ

theorem lambdaMatrix_def {N K : ℕ} (β δ : ℝ) (H1 : Matrix (Fin N) (Fin K) ℂ) (γ : Fin K → ℝ) :
    lambdaMatrix β δ H1 γ = (β : ℂ) • (H1ᴴ * H1) + ((δ + 1 : ℝ) : ℂ) • directPathLossCov γ := rfl

/-- Aggregated channel NLoS covariance matrix `Σ₀ = (β / (δ + 1)) • (H₁ᴴ * H₁) + Ω_d`. -/
def aggregatedChannelCov {N K : ℕ} (β δ : ℝ) (H1 : Matrix (Fin N) (Fin K) ℂ) (γ : Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℂ := ((β / (δ + 1) : ℝ) : ℂ) • (H1ᴴ * H1) + directPathLossCov γ

theorem aggregatedChannelCov_def {N K : ℕ} (β δ : ℝ) (H1 : Matrix (Fin N) (Fin K) ℂ)
    (γ : Fin K → ℝ) :
    aggregatedChannelCov β δ H1 γ =
      ((β / (δ + 1) : ℝ) : ℂ) • (H1ᴴ * H1) + directPathLossCov γ := rfl

/-- Effective Wishart scale matrix
`Σ_eff = Σ₀ + (β δ / (δ + 1)) • (H₁ᴴ * Φᴴ * a_N * a_Nᴴ * Φ * H₁)`. -/
def effectiveWishartScale {N K : ℕ} (β δ : ℝ) (H1 : Matrix (Fin N) (Fin K) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (aN : Fin N → ℂ) (γ : Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℂ :=
  aggregatedChannelCov β δ H1 γ +
    ((β * δ / (δ + 1) : ℝ) : ℂ) • (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1)

theorem effectiveWishartScale_def {N K : ℕ} (β δ : ℝ) (H1 : Matrix (Fin N) (Fin K) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (aN : Fin N → ℂ) (γ : Fin K → ℝ) :
    effectiveWishartScale β δ H1 Φ aN γ =
      aggregatedChannelCov β δ H1 γ +
        ((β * δ / (δ + 1) : ℝ) : ℂ) • (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1) := rfl

/-- Scaling identity relating `Σ_eff` and `Λ`:
`Σ_eff = (δ + 1)⁻¹ • (Λ + β δ • (H₁ᴴ * Φᴴ * a_N * a_Nᴴ * Φ * H₁))` when `0 ≤ δ`. -/
theorem effectiveWishartScale_eq_inv_smul_lambdaMatrix {N K : ℕ} (β : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (aN : Fin N → ℂ) (γ : Fin K → ℝ) :
    effectiveWishartScale β δ H1 Φ aN γ =
      (((δ + 1)⁻¹ : ℝ) : ℂ) •
        (lambdaMatrix β δ H1 γ +
          ((β * δ : ℝ) : ℂ) • (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1)) := by
  have hne : δ + 1 ≠ 0 := by linarith
  simp only [effectiveWishartScale, aggregatedChannelCov, lambdaMatrix, smul_add, smul_smul]
  norm_cast
  rw [show (δ + 1)⁻¹ * β = β / (δ + 1) by field_simp, inv_mul_cancel₀ hne,
    show (δ + 1)⁻¹ * (β * δ) = β * δ / (δ + 1) by field_simp, one_smul, add_assoc]

/-- `lambdaMatrix β δ H1 γ` is positive definite when `0 ≤ β`, `0 ≤ δ`, and `∀ k, 0 < γ k`. -/
theorem posDef_lambdaMatrix {N K : ℕ} {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) {γ : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) :
    (lambdaMatrix β δ H1 γ).PosDef :=
  Matrix.PosDef.posSemidef_add
    ((Matrix.posSemidef_conjTranspose_mul_self H1).smul (Complex.zero_le_real.mpr hβ))
    ((posDef_directPathLossCov hγ).smul (Complex.zero_lt_real.mpr (by linarith)))

/-- `aggregatedChannelCov β δ H1 γ` is positive definite when `0 ≤ β`, `0 ≤ δ`, and
`∀ k, 0 < γ k`. -/
theorem posDef_aggregatedChannelCov {N K : ℕ} {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) {γ : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) :
    (aggregatedChannelCov β δ H1 γ).PosDef :=
  Matrix.PosDef.posSemidef_add
    ((Matrix.posSemidef_conjTranspose_mul_self H1).smul
      (Complex.zero_le_real.mpr (div_nonneg hβ (by linarith))))
    (posDef_directPathLossCov hγ)

/-- `effectiveWishartScale β δ H1 Φ aN γ` is positive definite when `0 ≤ β`, `0 ≤ δ`, and
`∀ k, 0 < γ k`. -/
theorem posDef_effectiveWishartScale {N K : ℕ} {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (H1 : Matrix (Fin N) (Fin K) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (aN : Fin N → ℂ) {γ : Fin K → ℝ} (hγ : ∀ k, 0 < γ k) :
    (effectiveWishartScale β δ H1 Φ aN γ).PosDef := by
  have hrank1 : (H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1).PosSemidef := by
    rw [show H1ᴴ * Φᴴ * Matrix.vecMulVec aN (star aN) * Φ * H1 =
      (Φ * H1)ᴴ * Matrix.vecMulVec aN (star aN) * (Φ * H1) by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]]
    exact (Matrix.posSemidef_vecMulVec_self_star aN).conjTranspose_mul_mul_same (Φ * H1)
  exact Matrix.PosDef.add_posSemidef (posDef_aggregatedChannelCov hβ hδ H1 hγ)
    (hrank1.smul (Complex.zero_le_real.mpr (div_nonneg (mul_nonneg hβ hδ) (by linarith))))

/-! ### Zero-Forcing (ZF) Detector, Post-ZF Noise, SINR, and Jensen Rate Bound -/

/-- Zero-forcing (ZF) linear detector `A = Q (Qᴴ Q)⁻¹`. -/
def zfDetector {M K : ℕ} (Q : Matrix (Fin M) (Fin K) ℂ) : Matrix (Fin M) (Fin K) ℂ :=
  Q * (Qᴴ * Q)⁻¹

/-- Left-inverse property `(zfDetector Q)ᴴ * Q = 1` when `Qᴴ * Q` is positive definite. -/
theorem zfDetector_conjTranspose_mul {M K : ℕ} {Q : Matrix (Fin M) (Fin K) ℂ}
    (hQ : (Qᴴ * Q).PosDef) : (zfDetector Q)ᴴ * Q = 1 := by
  rw [zfDetector, Matrix.conjTranspose_mul, hQ.inv.isHermitian.eq, Matrix.mul_assoc]
  let _ := hQ.isUnit.invertible
  exact Matrix.inv_mul_of_invertible (Qᴴ * Q)

/-- Detected symbol vector `r = Aᴴ (√p Q x + n)` at the base station. -/
def zfDetectedSignal {M K : ℕ} (Q : Matrix (Fin M) (Fin K) ℂ) (p : ℝ)
    (x : Fin K → ℂ) (n : Fin M → ℂ) : Fin K → ℂ :=
  (zfDetector Q)ᴴ *ᵥ ((√p : ℂ) • (Q *ᵥ x) + n)

/-- Interference-free decomposition `r = √p x + (Qᴴ Q)⁻¹ Qᴴ n` when `Qᴴ * Q` is positive
definite. -/
theorem zfDetectedSignal_eq {M K : ℕ} {Q : Matrix (Fin M) (Fin K) ℂ}
    (hQ : (Qᴴ * Q).PosDef) (p : ℝ) (x : Fin K → ℂ) (n : Fin M → ℂ) :
    zfDetectedSignal Q p x n = (√p : ℂ) • x + (Qᴴ * Q)⁻¹ *ᵥ (Qᴴ *ᵥ n) := by
  rw [zfDetectedSignal, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    zfDetector_conjTranspose_mul hQ, Matrix.one_mulVec]
  congr 1
  rw [zfDetector, Matrix.conjTranspose_mul, hQ.inv.isHermitian.eq, ← Matrix.mulVec_mulVec]

/-- Post-ZF noise law and covariance: when `Qᴴ * Q` is positive definite and
`n ~ 𝒞𝒩(0, σ² I_M)`, the processed noise `(Qᴴ Q)⁻¹ Qᴴ n` has law `𝒞𝒩(0, σ² (Qᴴ Q)⁻¹)` and
its `(k, k)` covariance entry equals `σ² [(Qᴴ Q)⁻¹]_{k, k}`. -/
theorem zfNoiseCovariance_eq {M K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Matrix (Fin M) (Fin K) ℂ} (hQ : (Qᴴ * Q).PosDef)
    {n : Ω → Fin M → ℂ} {σ : ℝ}
    (hn : HasLaw n (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
      ((σ ^ 2 : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P)
    (k : Fin K) :
    HasLaw (fun ω ↦ (Qᴴ * Q)⁻¹ *ᵥ (Qᴴ *ᵥ n ω))
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K → ℂ)
        ((σ ^ 2 : ℂ) • (Qᴴ * Q)⁻¹)) P ∧
    ∫ ω, ((Qᴴ * Q)⁻¹ *ᵥ (Qᴴ *ᵥ n ω)) k * star (((Qᴴ * Q)⁻¹ *ᵥ (Qᴴ *ᵥ n ω)) k) ∂P =
      (σ ^ 2 : ℂ) * (Qᴴ * Q)⁻¹ k k := by
  have hσ2 : (0 : ℂ) ≤ (σ ^ 2 : ℂ) := by exact_mod_cast sq_nonneg σ
  let L : Matrix (Fin K) (Fin M) ℂ := (Qᴴ * Q)⁻¹ * Qᴴ
  have hcov : L * ((σ ^ 2 : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) * Lᴴ =
      (σ ^ 2 : ℂ) • (Qᴴ * Q)⁻¹ := by
    have hLL : L * Lᴴ = (Qᴴ * Q)⁻¹ := by
      dsimp [L]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQ.inv.isHermitian.eq,
        ← Matrix.mul_assoc, Matrix.mul_assoc (Qᴴ * Q)⁻¹ Qᴴ Q]
      let _ := hQ.isUnit.invertible
      rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hLL]
  have hlaw :
      HasLaw (fun ω ↦ (Qᴴ * Q)⁻¹ *ᵥ (Qᴴ *ᵥ n ω))
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K → ℂ)
          ((σ ^ 2 : ℂ) • (Qᴴ * Q)⁻¹)) P := by
    have haff := hn.affine_properComplexGaussianMeasure (Matrix.PosSemidef.one.smul hσ2) L 0
    rw [show L *ᵥ (0 : Fin M → ℂ) + 0 = 0 by simp, hcov] at haff
    simpa only [L, ← Matrix.mulVec_mulVec, add_zero] using haff
  refine ⟨hlaw, ?_⟩
  have hmeas : AEStronglyMeasurable (fun z : Fin K → ℂ ↦ (z k - 0) * star (z k - 0))
      (Measure.map (fun ω ↦ (Qᴴ * Q)⁻¹ *ᵥ (Qᴴ *ᵥ n ω)) P) := by fun_prop
  have hint :
      ∫ ω, ((Qᴴ * Q)⁻¹ *ᵥ (Qᴴ *ᵥ n ω)) k * star (((Qᴴ * Q)⁻¹ *ᵥ (Qᴴ *ᵥ n ω)) k) ∂P =
        ∫ z : Fin K → ℂ, (z k - (0 : Fin K → ℂ) k) * star (z k - (0 : Fin K → ℂ) k)
          ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K → ℂ)
            ((σ ^ 2 : ℂ) • (Qᴴ * Q)⁻¹) := by
    rw [← hlaw.map_eq]
    simpa only [Pi.zero_apply, sub_zero] using (integral_map hlaw.aemeasurable hmeas).symm
  rw [hint, TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure 0
    (hQ.inv.posSemidef.smul hσ2) k k]
  simp

/-- Post-ZF SINR of user `k`: `p / (σSq * ((Qᴴ * Q)⁻¹ k k).re)`. -/
def zfSINR {M K : ℕ} (p σSq : ℝ) (Q : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) : ℝ :=
  p / (σSq * ((Qᴴ * Q)⁻¹ k k).re)

private lemma pos_re_inv_conjTranspose_mul_self {M K : ℕ} {Q : Matrix (Fin M) (Fin K) ℂ}
    (hQ : (Qᴴ * Q).PosDef) (k : Fin K) : 0 < ((Qᴴ * Q)⁻¹ k k).re :=
  (Complex.pos_iff.mp hQ.inv.diag_pos).1

/-- When `0 < p`, `0 < σSq`, and `Qᴴ * Q` is positive definite, the ZF SINR is strictly positive. -/
theorem zfSINR_pos {M K : ℕ} {p σSq : ℝ} (hp : 0 < p) (hσ : 0 < σSq)
    {Q : Matrix (Fin M) (Fin K) ℂ} (hQ : (Qᴴ * Q).PosDef) (k : Fin K) :
    0 < zfSINR p σSq Q k :=
  div_pos hp (mul_pos hσ (pos_re_inv_conjTranspose_mul_self hQ k))

/-- Ergodic achievable rate `R_k = 𝔼[log₂(1 + SINR_k)]` of user `k` under probability measure
`P`. -/
def ergodicRate {M K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Q : Ω → Matrix (Fin M) (Fin K) ℂ) (p σSq : ℝ) (k : Fin K) : ℝ :=
  ∫ ω, Real.logb 2 (1 + zfSINR p σSq (Q ω) k) ∂P

private lemma hasDerivAt_logb_one_add_div {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.logb 2 (1 + c / t))
      (-c / (Real.log 2 * (x ^ 2 + c * x))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + c / t) (-c / x ^ 2) x := by
    simpa using ((hasDerivAt_const x c).fun_div (hasDerivAt_id x) hx.ne').const_add 1
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + c / t)) ((-c / x ^ 2) / (1 + c / x)) x :=
    h1.log (by positivity)
  have h3 : HasDerivAt (fun t : ℝ ↦ Real.logb 2 (1 + c / t))
      (((-c / x ^ 2) / (1 + c / x)) / Real.log 2) x := by
    simpa only [Real.logb] using h2.div_const (Real.log 2)
  have hxc : x + c ≠ 0 := by linarith
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  convert h3 using 1; field_simp

private lemma hasDerivAt_deriv_logb_one_add_div {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ -c / (Real.log 2 * (t ^ 2 + c * t)))
      (c * (2 * x + c) / (Real.log 2 * (x ^ 2 + c * x) ^ 2)) x := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hden : HasDerivAt (fun t : ℝ ↦ Real.log 2 * (t ^ 2 + c * t))
      (Real.log 2 * (2 * x + c)) x := by
    simpa using ((hasDerivAt_pow 2 x).fun_add ((hasDerivAt_id x).const_mul c)).const_mul
      (Real.log 2)
  have hxc : x + c ≠ 0 := by linarith
  have hlog2 : Real.log 2 ≠ 0 := hlog2_pos.ne'
  convert (hasDerivAt_const x (-c)).fun_div hden (by positivity) using 1
  field_simp; ring

/-- For any `c > 0`, the function `x ↦ log₂(1 + c / x)` is convex on `(0, ∞)`, proved via its
strictly positive second derivative on `(0, ∞)`. -/
theorem convexOn_logb_one_add_div {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x ↦ Real.logb 2 (1 + c / x)) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_logb_one_add_div hc hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_logb_one_add_div hc (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ (hasDerivAt_deriv_logb_one_add_div hc (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have hx_pos : 0 < x := interior_subset hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  positivity

/-- Jensen's inequality lower bound on the user ergodic rate:
`log₂(1 + p / (σSq * 𝔼[((Qᴴ Q)⁻¹)_{k, k}.re])) ≤ R_k`. -/
theorem ergodicRate_jensen_lower_bound {M K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Ω → Matrix (Fin M) (Fin K) ℂ) {p σSq : ℝ} (hp : 0 < p) (hσ : 0 < σSq)
    (k : Fin K)
    (hQ : ∀ᵐ ω ∂P, ((Q ω)ᴴ * Q ω).PosDef)
    (hIntInv : Integrable (fun ω ↦ (((Q ω)ᴴ * Q ω)⁻¹ k k).re) P)
    (hIntRate : Integrable (fun ω ↦ Real.logb 2 (1 + zfSINR p σSq (Q ω) k)) P) :
    Real.logb 2 (1 + p / (σSq * ∫ ω, (((Q ω)ᴴ * Q ω)⁻¹ k k).re ∂P)) ≤
      ergodicRate P Q p σSq k := by
  let f : Ω → ℝ := fun ω ↦ (((Q ω)ᴴ * Q ω)⁻¹ k k).re
  change Integrable f P at hIntInv
  let c : ℝ := p / σSq
  have hc : 0 < c := div_pos hp hσ
  let g : ℝ → ℝ := fun x ↦ Real.logb 2 (1 + c / x)
  have hg_conv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) g := convexOn_logb_one_add_div hc
  have hf_pos : ∀ᵐ ω ∂P, 0 < f ω :=
    hQ.mono fun ω hQω ↦ pos_re_inv_conjTranspose_mul_self hQω k
  have hsupp : 0 < P (Function.support f) := by
    rw [pos_iff_ne_zero]
    intro hzero
    have hzero_ae : ∀ᵐ ω ∂P, f ω = 0 := by
      rw [ae_iff]; exact measure_mono_null (fun _ h ↦ h) hzero
    have huniv : P Set.univ = 0 := by
      have h := ae_iff.mp ((hf_pos.and hzero_ae).mono fun _ ⟨h1, h2⟩ ↦ h1.ne' h2)
      simp at h
    exact one_ne_zero (IsProbabilityMeasure.measure_univ.symm.trans huniv)
  set x₀ : ℝ := ∫ ω, f ω ∂P
  have hx₀ : 0 < x₀ :=
    (integral_pos_iff_support_of_nonneg_ae (hf_pos.mono fun _ h ↦ h.le) hIntInv).mpr hsupp
  have hg_diff : DifferentiableAt ℝ g x₀ := (hasDerivAt_logb_one_add_div hc hx₀).differentiableAt
  have hsupport_line : ∀ y ∈ Set.Ioi (0 : ℝ), g x₀ + deriv g x₀ * (y - x₀) ≤ g y := by
    intro y hy
    rcases lt_trichotomy x₀ y with hxy | rfl | hyx
    · have hslope := hg_conv.deriv_le_slope hx₀ hy hxy hg_diff
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hslope; linarith
    · simp
    · have hslope := hg_conv.slope_le_deriv hy hx₀ hyx hg_diff
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hyx)] at hslope; linarith
  have hint_lhs : Integrable (fun ω ↦ g x₀ + deriv g x₀ * (f ω - x₀)) P :=
    (integrable_const (g x₀)).add ((hIntInv.sub (integrable_const x₀)).const_mul (deriv g x₀))
  have hint_rhs : Integrable (fun ω ↦ g (f ω)) P := by
    simpa only [g, c, f, zfSINR, div_div] using hIntRate
  have hineq := integral_mono_ae hint_lhs hint_rhs
    (hf_pos.mono fun ω hω ↦ hsupport_line (f ω) hω)
  have hlin : ∫ ω, (g x₀ + deriv g x₀ * (f ω - x₀)) ∂P = g x₀ := by
    have hadd := integral_add (integrable_const (g x₀))
      ((hIntInv.sub (integrable_const x₀)).const_mul (deriv g x₀))
    have hsub := integral_sub hIntInv (integrable_const x₀)
    dsimp only [Pi.sub_apply] at hadd hsub
    rw [hadd, integral_const_mul, hsub]; simp [x₀]
  rw [hlin] at hineq
  simpa only [g, c, f, x₀, zfSINR, ergodicRate, div_div] using hineq

/-! ### Non-Vacuity Benchmark Checks -/

/-- Non-vacuity benchmark: for a 4-element (`2 × 2`) RIS serving `K = 2` users with positive direct
path losses `γ = ![1, 2]`, unit Rician parameters `β = 1`, `δ = 1`, and a nontrivial USPA channel
`H₁`, all three statistical CSI matrices (`Λ`, `Σ₀`, `Σ_eff`) are positive definite. -/
theorem benchmark_statCSI_posDef :
    let γ : Fin 2 → ℝ := ![1, 2]
    let H1 := uspaChannelH1 2 2 (1 / 2) 1 ![1, 1] ![0, Real.pi / 4] ![Real.pi / 3, Real.pi / 6]
    let Φ := phaseShiftMatrix ![0, Real.pi / 2, Real.pi, 0]
    let aN := uspaArrayResponseVec 2 (1 / 2) 1 0 (Real.pi / 4)
    (lambdaMatrix 1 1 H1 γ).PosDef ∧ (aggregatedChannelCov 1 1 H1 γ).PosDef ∧
      (effectiveWishartScale 1 1 H1 Φ aN γ).PosDef := by
  have hγ : ∀ k : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) k := fun k ↦ by fin_cases k <;> norm_num
  exact ⟨posDef_lambdaMatrix zero_le_one zero_le_one _ hγ,
    posDef_aggregatedChannelCov zero_le_one zero_le_one _ hγ,
    posDef_effectiveWishartScale zero_le_one zero_le_one _ _ _ hγ⟩

/-- Non-vacuity benchmark: for `M = 4` BS antennas and `K = 2` users, an orthogonal-column
deterministic channel `Q` satisfies `(Qᴴ * Q).PosDef`, `(zfDetector Q)ᴴ * Q = 1`, unit ergodic
rate, and the Jensen lower bound on the Dirac probability measure. -/
theorem benchmark_zf_jensen_nonvacuous :
    let Q : Matrix (Fin 4) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
    let Qrand : Unit → Matrix (Fin 4) (Fin 2) ℂ := fun _ ↦ Q
    (Qᴴ * Q).PosDef ∧ (zfDetector Q)ᴴ * Q = 1 ∧
      ergodicRate (Measure.dirac ()) Qrand 1 1 0 = 1 ∧
      Real.logb 2 (1 + (1 : ℝ) / (1 * ∫ ω, (((Qrand ω)ᴴ * Qrand ω)⁻¹ 0 0).re ∂Measure.dirac ())) ≤
        ergodicRate (Measure.dirac ()) Qrand 1 1 0 := by
  intro Q Qrand
  have hQQ : Qᴴ * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_four]
  have hQ : (Qᴴ * Q).PosDef := hQQ ▸ Matrix.PosDef.one
  have hrate : ergodicRate (Measure.dirac ()) Qrand 1 1 0 = 1 := by
    simp only [ergodicRate, zfSINR, Qrand, hQQ, integral_dirac, inv_one, Matrix.one_apply_eq,
      Complex.one_re, mul_one, div_one]; norm_num
  exact ⟨hQ, zfDetector_conjTranspose_mul hQ, hrate,
    ergodicRate_jensen_lower_bound (Measure.dirac ()) Qrand zero_lt_one zero_lt_one 0
      (ae_of_all _ fun _ ↦ hQ) Integrable.of_finite Integrable.of_finite⟩

end Papers.arxiv_2107_07925
