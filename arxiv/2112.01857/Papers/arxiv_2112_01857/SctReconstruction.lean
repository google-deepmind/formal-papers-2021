module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyu Chen, Hau-Tieng Wu, "Disentangling
   modes with crossover instantaneous frequencies by synchrosqueezed chirplet transforms, from
   theory to application", arXiv:2112.01857 (v2), https://arxiv.org/abs/2112.01857, DOI:
   https://doi.org/10.1016/j.acha.2022.08.004. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.ShortTimeFourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2112_01857.SctAlgorithm

/-!
# SST Comparison, Mode Reconstruction, Discrete SCT, and Inverse SCT Set

This module formalizes the comparison between SCT and first- and second-order synchrosqueezed
transforms (Remark 1), the mode-reconstruction linear system and ridge spectral-clustering
affinity matrix (Section 3.3), the discrete CT/SCT discretization (Section 3.4), and the inverse
SCT neighborhood set (Section 4) of Chen and Wu (`arXiv:2112.01857v2`).

## Main declarations

* `stftTransform`, `stftTransform_integrable_eq_gabor_stftFun`, `sst1FreqReassign`,
  `sst1Transform`, `sst2TimeReassign`, `sst2ChirpReassign`, `sst2ChirpReassign_eq_logDeriv`,
  `sst2FreqReassign`, `sst2Transform`, `sst2FreqReassign_eq_sctFreqReassign_zero`: STFT,
  1st-order SST, and 2nd-order SST comparison.
* `sstReconstruction`, `windowChirpTransform`, `chirpletSampleVec`, `chirpletMixingMatrix`,
  `sctModeReconstruct`, `sctModeReconstruct_eq_of_linearSys`,
  `chirpletMixingMatrix_det_ne_zero_two`, `gaussianAffinityMatrix`:
  mode reconstruction and ridge spectral-clustering affinity matrix.
* `zeroPadSignal`, `discreteWindowMulT`, `discreteWindowMulTSq`, `discreteChirpletTransform`,
  `discreteLambda`, `discreteChirpRateReassign`, `discreteFreqReassign`, `discreteSct`,
  `inverseSctSet`: discrete CT/SCT operators and inverse SCT neighborhood set.

## Source correspondence

* `arxiv.tex` (`arXiv:2112.01857v2`), Section 3 Remark 1
  (`arxiv.tex:496-526`), Section 3.3 (`\label{reconstruction section}`, `arxiv.tex:738-807`),
  Section 3.4 (`\label{sec:numericalSCT}`, `arxiv.tex:813-851`), and Section 4
  (`arxiv.tex:938-941`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_01857

open Complex Filter MeasureTheory SchwartzMap Topology
open scoped Real

/-! ### Remark 1: STFT, 1st-order SST, and 2nd-order SST -/

/-- The short-time Fourier transform (STFT) `W_f^{(g)}(t, ξ) = T_f^{(g)}(t, ξ, 0)` of a
tempered distribution `f : 𝓢'(ℝ, ℂ)` (`Remark 1`, `arxiv.tex:499`). -/
def stftTransform (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ : ℝ) : ℂ := chirpletTransform f g t ξ 0

/-- Definitional equation for `stftTransform`. -/
@[simp]
theorem stftTransform_def (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ : ℝ) :
    stftTransform f g t ξ = chirpletTransform f g t ξ 0 := by rw [stftTransform]

/-- Relation between `stftTransform` for an integrable function `f : ℝ → ℂ` and `Gabor.stftFun`,
accounting for the `exp (2π i ξ t)` phase convention (`arxiv.tex:499`). -/
theorem stftTransform_integrable_eq_gabor_stftFun {f : ℝ → ℂ} (hf : Integrable f volume)
    (g : 𝓢(ℝ, ℂ)) (t ξ : ℝ) :
    stftTransform
        (MeasureTheory.Lp.toTemperedDistribution
          ((MeasureTheory.memLp_one_iff_integrable.mpr hf).toLp f))
        g t ξ =
      Complex.exp (2 * Real.pi * Complex.I * ξ * t) * Gabor.stftFun g f t ξ := by
  rw [stftTransform_def, chirpletTransform_integrable_apply hf, Gabor.stftFun_apply,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hexp : Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
      Real.pi * Complex.I * (0 : ℝ) * (x - t) ^ 2) =
      Complex.exp (2 * Real.pi * Complex.I * ξ * t) *
        Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

/-- Magnitude equality between `stftTransform` and `Gabor.stftFun` for an integrable function. -/
theorem norm_stftTransform_integrable_eq_norm_gabor_stftFun {f : ℝ → ℂ} (hf : Integrable f volume)
    (g : 𝓢(ℝ, ℂ)) (t ξ : ℝ) :
    ‖stftTransform
        (MeasureTheory.Lp.toTemperedDistribution
          ((MeasureTheory.memLp_one_iff_integrable.mpr hf).toLp f))
        g t ξ‖ = ‖Gabor.stftFun g f t ξ‖ := by
  rw [stftTransform_integrable_eq_gabor_stftFun hf, norm_mul, Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)).re = 0 := by
    have h1 : (2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ) : ℂ) =
        ((2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [hre, Real.exp_zero, one_mul]

/-- The 1st-order SST frequency reassignment operator `ω_f^{1,(g)}(t, ξ)` (`arxiv.tex:509`). -/
def sst1FreqReassign (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ : ℝ) : ℝ :=
  (deriv (fun s : ℝ ↦ stftTransform f g s ξ) t /
    (2 * Real.pi * Complex.I * stftTransform f g t ξ)).re

/-- Definitional equation for `sst1FreqReassign`. -/
theorem sst1FreqReassign_def (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ : ℝ) :
    sst1FreqReassign f g t ξ =
      (deriv (fun s : ℝ ↦ stftTransform f g s ξ) t /
        (2 * Real.pi * Complex.I * stftTransform f g t ξ)).re := by rw [sst1FreqReassign]

/-- The STFT-based 1st-order synchrosqueezed transform `S_f^{1,(g, α)}(t, ξ)` (`arxiv.tex:505`). -/
def sst1Transform (f : 𝓢'(ℝ, ℂ)) (g h : 𝓢(ℝ, ℂ)) (α t ξ : ℝ) : ℂ :=
  ∫ eta : ℝ, stftTransform f g t eta * approxDelta h α (ξ - sst1FreqReassign f g t eta)

/-- Definitional equation for `sst1Transform`. -/
theorem sst1Transform_def (f : 𝓢'(ℝ, ℂ)) (g h : 𝓢(ℝ, ℂ)) (α t ξ : ℝ) :
    sst1Transform f g h α t ξ =
      ∫ eta : ℝ, stftTransform f g t eta * approxDelta h α (ξ - sst1FreqReassign f g t eta) := by
  rw [sst1Transform]

/-- The 2nd-order SST local time reassignment operator `t̃_f(t, ξ)` (`arxiv.tex:522`). -/
def sst2TimeReassign (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ : ℝ) : ℝ :=
  ((t : ℂ) - deriv (fun ξ' : ℝ ↦ stftTransform f g t ξ') ξ /
    (2 * Real.pi * Complex.I * stftTransform f g t ξ)).re

/-- Definitional equation for `sst2TimeReassign`. -/
theorem sst2TimeReassign_def (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ : ℝ) :
    sst2TimeReassign f g t ξ =
      ((t : ℂ) - deriv (fun ξ' : ℝ ↦ stftTransform f g t ξ') ξ /
        (2 * Real.pi * Complex.I * stftTransform f g t ξ)).re := by rw [sst2TimeReassign]

/-- The 2nd-order SST chirp-rate reassignment operator `q̃_f(t, ξ)` (`arxiv.tex:523`). -/
def sst2ChirpReassign (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ : ℝ) : ℝ :=
  chirpRateReassign f g t ξ 0

/-- Definitional equation for `sst2ChirpReassign`. -/
@[simp]
theorem sst2ChirpReassign_def (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ : ℝ) :
    sst2ChirpReassign f g t ξ = chirpRateReassign f g t ξ 0 := by rw [sst2ChirpReassign]

/-- Logarithmic-derivative representation of the 2nd-order SST chirp-rate reassignment operator
`q̃_f(t, ξ)` (`arxiv.tex:523`). -/
theorem sst2ChirpReassign_eq_logDeriv (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ : ℝ)
    (hW : stftTransform f g t ξ ≠ 0)
    (hden : 2 * Real.pi * Complex.I -
      deriv (fun s : ℝ ↦
        deriv (fun ξ' : ℝ ↦ stftTransform f g s ξ') ξ /
        stftTransform f g s ξ) t ≠ 0) :
    sst2ChirpReassign f g t ξ =
      (deriv (fun s : ℝ ↦
        deriv (fun r : ℝ ↦ stftTransform f g r ξ) s /
        stftTransform f g s ξ) t /
      (2 * Real.pi * Complex.I -
        deriv (fun s : ℝ ↦
          deriv (fun ξ' : ℝ ↦ stftTransform f g s ξ') ξ /
          stftTransform f g s ξ) t)).re := by
  simp only [sst2ChirpReassign_def, stftTransform_def] at hW hden ⊢
  exact chirpRateReassign_eq_logDeriv f g t ξ 0 hW hden

/-- The 2nd-order SST frequency reassignment operator `ω_f^{2,(g)}(t, ξ)` (`arxiv.tex:518`). -/
def sst2FreqReassign (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ : ℝ) : ℝ :=
  sst1FreqReassign f g t ξ + sst2ChirpReassign f g t ξ * (t - sst2TimeReassign f g t ξ)

/-- Definitional equation for `sst2FreqReassign`. -/
theorem sst2FreqReassign_def (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ : ℝ) :
    sst2FreqReassign f g t ξ =
      sst1FreqReassign f g t ξ + sst2ChirpReassign f g t ξ * (t - sst2TimeReassign f g t ξ) := by
  rw [sst2FreqReassign]

/-- The STFT-based 2nd-order synchrosqueezed transform `S_f^{2,(g, α)}(t, ξ)` (`arxiv.tex:514`). -/
def sst2Transform (f : 𝓢'(ℝ, ℂ)) (g h : 𝓢(ℝ, ℂ)) (α t ξ : ℝ) : ℂ :=
  ∫ eta : ℝ, stftTransform f g t eta * approxDelta h α (ξ - sst2FreqReassign f g t eta)

/-- Definitional equation for `sst2Transform`. -/
theorem sst2Transform_def (f : 𝓢'(ℝ, ℂ)) (g h : 𝓢(ℝ, ℂ)) (α t ξ : ℝ) :
    sst2Transform f g h α t ξ =
      ∫ eta : ℝ, stftTransform f g t eta * approxDelta h α (ξ - sst2FreqReassign f g t eta) := by
  rw [sst2Transform]

/-- Exact equivalence between the 2nd-order SST frequency reassignment operator `ω_f^{2,(g)}(t, ξ)`
and the SCT frequency reassignment operator `ω_f^{(g)}(t, ξ, 0)` at zero chirp rate
(`arxiv.tex:525`). -/
theorem sst2FreqReassign_eq_sctFreqReassign_zero (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t ξ : ℝ) :
    sst2FreqReassign f g t ξ = freqReassign f g t ξ 0 := by
  rw [sst2FreqReassign_def, sst1FreqReassign_def, sst2ChirpReassign_def, sst2TimeReassign_def,
    freqReassign_def]
  simp only [stftTransform_def, Complex.sub_re, Complex.ofReal_re, sub_sub_cancel]
  rw [deriv_chirpletTransform_xi f g t ξ 0]
  set q : ℝ := chirpRateReassign f g t ξ 0
  set z₁ : ℂ := deriv (fun s : ℝ ↦ chirpletTransform f g s ξ 0) t /
    (2 * Real.pi * Complex.I * chirpletTransform f g t ξ 0)
  set z₂ : ℂ := (-2 * Real.pi * Complex.I * chirpletTransform f (mulXSchwartz 1 g) t ξ 0) /
    (2 * Real.pi * Complex.I * chirpletTransform f g t ξ 0)
  have hreal : q * z₂.re = ((q : ℂ) * z₂).re := by simp
  rw [hreal, ← Complex.add_re]; congr 1; simp only [z₁, z₂]; ring

/-! ### Section 3.3: Mode reconstruction and spectral clustering affinity -/

/-- The SST reconstruction formula `f̃(x) = g(0)⁻¹ ∫_{|ξ - ifEst| ≤ δ} S(x, ξ) dξ`
(`arxiv.tex:742`). -/
def sstReconstruction (g : 𝓢(ℝ, ℂ)) (S : ℝ → ℝ → ℂ) (ifEst δ x : ℝ) : ℂ :=
  (g 0)⁻¹ * ∫ xi in Metric.closedBall ifEst δ, S x xi

/-- Definitional equation for `sstReconstruction`. -/
theorem sstReconstruction_def (g : 𝓢(ℝ, ℂ)) (S : ℝ → ℝ → ℂ) (ifEst δ x : ℝ) :
    sstReconstruction g S ifEst δ x =
      (g 0)⁻¹ * ∫ xi in Metric.closedBall ifEst δ, S x xi := by rw [sstReconstruction]

/-- The 2D chirp-Fourier transform `ǧ(ξ, λ) = ∫ g(x) exp(-2π i ξ x - π i λ x^2) dx` of a window
`g : 𝓢(ℝ, ℂ)` (`arxiv.tex:565`, `786`). -/
def windowChirpTransform (g : 𝓢(ℝ, ℂ)) (ξ lam : ℝ) : ℂ :=
  ∫ x : ℝ, g x * Complex.exp (-2 * Real.pi * Complex.I * ξ * x -
    Real.pi * Complex.I * lam * x ^ 2)

/-- Definitional equation for `windowChirpTransform`. -/
theorem windowChirpTransform_def (g : 𝓢(ℝ, ℂ)) (ξ lam : ℝ) :
    windowChirpTransform g ξ lam =
      ∫ x : ℝ, g x * Complex.exp (-2 * Real.pi * Complex.I * ξ * x -
        Real.pi * Complex.I * lam * x ^ 2) := by rw [windowChirpTransform]

/-- Closed-form evaluation of `windowChirpTransform` for `gaussianWindow hα` (`arxiv.tex:787`). -/
theorem windowChirpTransform_gaussianWindow {α : ℝ} (hα : 0 < α) (ξ lam : ℝ) :
    windowChirpTransform (gaussianWindow hα) ξ lam =
      (Real.pi / (Real.pi * ((α : ℂ) + Complex.I * lam))) ^ (1 / 2 : ℂ) *
        Complex.exp (-Real.pi * (ξ : ℂ) ^ 2 / ((α : ℂ) + Complex.I * lam)) := by
  have hct := chirpletTransform_linearChirp_gaussian hα 0 0 0 ξ lam
  rw [chirpletTransform_hasTemperateGrowth_apply] at hct
  simp only [sub_zero, Complex.ofReal_zero] at hct
  have hlhs : windowChirpTransform (gaussianWindow hα) ξ lam =
      ∫ x : ℝ, linearChirp 0 0 x * star (gaussianWindow hα x) *
        Complex.exp (-2 * Real.pi * Complex.I * ξ * x -
          Real.pi * Complex.I * lam * x ^ 2) := by
    rw [windowChirpTransform_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hstar : star (gaussianWindow hα x) = gaussianWindow hα x := by
      rw [gaussianWindow_apply, Complex.star_def, ← Complex.exp_conj]
      congr 1
      have hreal : (-Real.pi * α * (x : ℂ) ^ 2 : ℂ) = ((-Real.pi * α * x ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hreal, Complex.conj_ofReal]
    rw [hstar, linearChirp_apply]; simp
  rw [hlhs, hct]; simp

/-- The sampled chirplet vector `X̂_t ∈ ℂ^K` along the `K` estimated ridges `(ω_i, μ_i)`
(`arxiv.tex:764`). -/
def chirpletSampleVec {K : ℕ} (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t : ℝ)
    (ω μ : Fin K → ℝ) : Fin K → ℂ :=
  fun i ↦ chirpletTransform f g t (ω i) (μ i)

/-- Definitional equation for `chirpletSampleVec`. -/
theorem chirpletSampleVec_def {K : ℕ} (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t : ℝ)
    (ω μ : Fin K → ℝ) :
    chirpletSampleVec f g t ω μ = fun i ↦ chirpletTransform f g t (ω i) (μ i) := by
  funext i; rw [chirpletSampleVec]

/-- Pointwise evaluation of `chirpletSampleVec`. -/
@[simp]
theorem chirpletSampleVec_apply {K : ℕ} (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t : ℝ)
    (ω μ : Fin K → ℝ) (i : Fin K) :
    chirpletSampleVec f g t ω μ i = chirpletTransform f g t (ω i) (μ i) := by
  rw [chirpletSampleVec_def]

/-- The `K × K` chirplet mixing matrix `A_t` with entries `a_{i,j} = ǧ(ω_i - ω_j, μ_i - μ_j)`
(`arxiv.tex:771`). -/
def chirpletMixingMatrix {K : ℕ} (g : 𝓢(ℝ, ℂ)) (ω μ : Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun i j ↦ windowChirpTransform g (ω i - ω j) (μ i - μ j)

/-- Definitional equation for `chirpletMixingMatrix`. -/
theorem chirpletMixingMatrix_def {K : ℕ} (g : 𝓢(ℝ, ℂ)) (ω μ : Fin K → ℝ) :
    chirpletMixingMatrix g ω μ =
      Matrix.of fun i j ↦ windowChirpTransform g (ω i - ω j) (μ i - μ j) := by
  rw [chirpletMixingMatrix]

/-- Entry evaluation of `chirpletMixingMatrix`. -/
@[simp]
theorem chirpletMixingMatrix_apply {K : ℕ} (g : 𝓢(ℝ, ℂ)) (ω μ : Fin K → ℝ) (i j : Fin K) :
    chirpletMixingMatrix g ω μ i j = windowChirpTransform g (ω i - ω j) (μ i - μ j) := by
  rw [chirpletMixingMatrix_def, Matrix.of_apply]

/-- Reconstruction of the `k`-th mode `e_k^T A_t⁻¹ X̂_t` at time `t` (`arxiv.tex:791`). -/
def sctModeReconstruct {K : ℕ} (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t : ℝ)
    (ω μ : Fin K → ℝ) (k : Fin K) : ℂ :=
  (chirpletMixingMatrix g ω μ)⁻¹.mulVec (chirpletSampleVec f g t ω μ) k

/-- Definitional equation for `sctModeReconstruct`. -/
theorem sctModeReconstruct_def {K : ℕ} (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t : ℝ)
    (ω μ : Fin K → ℝ) (k : Fin K) :
    sctModeReconstruct f g t ω μ k =
      (chirpletMixingMatrix g ω μ)⁻¹.mulVec (chirpletSampleVec f g t ω μ) k := by
  rw [sctModeReconstruct]

/-- Exact mode recovery `e_k^T A_t⁻¹ X̂_t = X_k` from the chirplet mixing linear system
`X̂_t = A_t X_t` when `det A_t ≠ 0` (`arxiv.tex:760, 791`). -/
theorem sctModeReconstruct_eq_of_linearSys {K : ℕ} (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (t : ℝ)
    (ω μ : Fin K → ℝ) (X : Fin K → ℂ)
    (hsys : chirpletSampleVec f g t ω μ = (chirpletMixingMatrix g ω μ).mulVec X)
    (hdet : (chirpletMixingMatrix g ω μ).det ≠ 0) (k : Fin K) :
    sctModeReconstruct f g t ω μ k = X k := by
  rw [sctModeReconstruct_def, hsys, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

/-- Norm of `windowChirpTransform (gaussianWindow hα) ξ lam`. -/
private theorem norm_windowChirpTransform_gaussianWindow {α : ℝ} (hα : 0 < α) (ξ lam : ℝ) :
    ‖windowChirpTransform (gaussianWindow hα) ξ lam‖ =
      (α ^ 2 + lam ^ 2) ^ (-(1 / 4 : ℝ)) *
        Real.exp (-Real.pi * α * ξ ^ 2 / (α ^ 2 + lam ^ 2)) := by
  rw [windowChirpTransform_gaussianWindow hα, norm_mul]
  set z : ℂ := (α : ℂ) + Complex.I * lam
  have hz_re : z.re = α := by simp [z]
  have hz_im : z.im = lam := by simp [z]
  have hz_ne : z ≠ 0 := by intro hz; rw [hz, Complex.zero_re] at hz_re; linarith
  have hnormSq : Complex.normSq z = α ^ 2 + lam ^ 2 := by
    rw [Complex.normSq_apply, hz_re, hz_im]; ring
  have hsum_pos : 0 < α ^ 2 + lam ^ 2 := by positivity
  have hdiv : (Real.pi : ℂ) / (Real.pi * z) = z⁻¹ := by
    rw [div_mul_eq_div_div, div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), one_div]
  have h1 : ‖(Real.pi / (Real.pi * z)) ^ (1 / 2 : ℂ)‖ =
      (α ^ 2 + lam ^ 2) ^ (-(1 / 4 : ℝ)) := by
    rw [hdiv, Complex.norm_cpow_of_ne_zero (inv_ne_zero hz_ne)]
    have hre : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    have him : (1 / 2 : ℂ).im = 0 := by norm_num
    rw [hre, him, mul_zero, Real.exp_zero, div_one, norm_inv]
    have hznorm : ‖z‖ = (α ^ 2 + lam ^ 2) ^ (1 / 2 : ℝ) := by
      have hsq : ‖z‖ ^ 2 = α ^ 2 + lam ^ 2 := by rw [← Complex.normSq_eq_norm_sq, hnormSq]
      rw [← hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg z)]
    rw [hznorm, ← Real.rpow_neg_one, ← Real.rpow_mul hsum_pos.le, ← Real.rpow_mul hsum_pos.le]
    congr 1; norm_num
  have h2 : ‖Complex.exp (-Real.pi * (ξ : ℂ) ^ 2 / z)‖ =
      Real.exp (-Real.pi * α * ξ ^ 2 / (α ^ 2 + lam ^ 2)) := by
    rw [Complex.norm_exp]; congr 1
    have hnum : (-Real.pi * (ξ : ℂ) ^ 2 : ℂ) = ((-Real.pi * ξ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hnum, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re, hz_re, hnormSq]; ring
  rw [h1, h2]

/-- Non-degeneracy of the `2 × 2` chirplet mixing matrix `A_t` for a Gaussian window whenever the
two estimated ridges `(ω 0, μ 0)` and `(ω 1, μ 1)` are distinct (`arxiv.tex:771`). -/
theorem chirpletMixingMatrix_det_ne_zero_two {α : ℝ} (hα : 0 < α) (ω μ : Fin 2 → ℝ)
    (hsep : ω 0 ≠ ω 1 ∨ μ 0 ≠ μ 1) :
    (chirpletMixingMatrix (gaussianWindow hα) ω μ).det ≠ 0 := by
  rw [Matrix.det_fin_two]; simp only [chirpletMixingMatrix_apply, sub_self]; intro hzero
  have hnorm_eq := congrArg norm (sub_eq_zero.mp hzero)
  rw [norm_mul, norm_mul, norm_windowChirpTransform_gaussianWindow hα 0 0,
    norm_windowChirpTransform_gaussianWindow hα (ω 0 - ω 1) (μ 0 - μ 1),
    norm_windowChirpTransform_gaussianWindow hα (ω 1 - ω 0) (μ 1 - μ 0)] at hnorm_eq
  set δω : ℝ := ω 0 - ω 1
  set δμ : ℝ := μ 0 - μ 1
  have hδω_neg : ω 1 - ω 0 = -δω := by simp only [δω]; ring
  have hδμ_neg : μ 1 - μ 0 = -δμ := by simp only [δμ]; ring
  rw [hδω_neg, hδμ_neg, neg_sq, neg_sq] at hnorm_eq
  have hlhs_val : ((α ^ 2 + (0 : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) *
      Real.exp (-Real.pi * α * (0 : ℝ) ^ 2 / (α ^ 2 + (0 : ℝ) ^ 2))) *
      ((α ^ 2 + (0 : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) *
        Real.exp (-Real.pi * α * (0 : ℝ) ^ 2 / (α ^ 2 + (0 : ℝ) ^ 2))) = α⁻¹ := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero,
      zero_div, Real.exp_zero, mul_one]
    rw [← Real.rpow_natCast α 2, ← Real.rpow_mul hα.le, ← Real.rpow_add hα]
    have hexp : (↑(2 : ℕ) : ℝ) * -(1 / 4 : ℝ) + (↑(2 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
  have hsum_pos : 0 < α ^ 2 + δμ ^ 2 := by positivity
  have hrhs_val : ((α ^ 2 + δμ ^ 2) ^ (-(1 / 4 : ℝ)) *
      Real.exp (-Real.pi * α * δω ^ 2 / (α ^ 2 + δμ ^ 2))) *
      ((α ^ 2 + δμ ^ 2) ^ (-(1 / 4 : ℝ)) *
        Real.exp (-Real.pi * α * δω ^ 2 / (α ^ 2 + δμ ^ 2))) =
      (α ^ 2 + δμ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-2 * Real.pi * α * δω ^ 2 / (α ^ 2 + δμ ^ 2)) := by
    calc _ = ((α ^ 2 + δμ ^ 2) ^ (-(1 / 4 : ℝ)) * (α ^ 2 + δμ ^ 2) ^ (-(1 / 4 : ℝ))) *
            (Real.exp (-Real.pi * α * δω ^ 2 / (α ^ 2 + δμ ^ 2)) *
              Real.exp (-Real.pi * α * δω ^ 2 / (α ^ 2 + δμ ^ 2))) := by ring
      _ = _ := by rw [← Real.rpow_add hsum_pos, ← Real.exp_add]; congr 2 <;> [norm_num; ring]
  rw [hlhs_val, hrhs_val] at hnorm_eq
  have hα_inv : α⁻¹ = (α ^ 2) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast α 2, ← Real.rpow_mul hα.le]
    have hexp : (↑(2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
  have hpow_le : (α ^ 2 + δμ ^ 2) ^ (-(1 / 2 : ℝ)) ≤ α⁻¹ := by
    rw [hα_inv]
    exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hα) (by linarith [sq_nonneg δμ]) (by norm_num)
  have hexp_le : Real.exp (-2 * Real.pi * α * δω ^ 2 / (α ^ 2 + δμ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) hα.le) (sq_nonneg δω)) hsum_pos.le
  rcases hsep with hω | hμ
  · have hexp_lt : Real.exp (-2 * Real.pi * α * δω ^ 2 / (α ^ 2 + δμ ^ 2)) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (by linarith [Real.pi_pos]) hα) (sq_pos_of_ne_zero (sub_ne_zero.mpr hω))) hsum_pos
    have hlt := (mul_lt_mul_of_pos_left hexp_lt (Real.rpow_pos_of_pos hsum_pos _)).trans_le
      (by simpa using hpow_le)
    linarith
  · have hpow_lt : (α ^ 2 + δμ ^ 2) ^ (-(1 / 2 : ℝ)) < α⁻¹ := by
      rw [hα_inv]; exact Real.rpow_lt_rpow_of_neg (sq_pos_of_pos hα)
        (by linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hμ)]) (by norm_num)
    have hlt := (mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hsum_pos.le _)).trans_lt
      (by simpa using hpow_lt)
    linarith

/-- The Gaussian affinity matrix `W_{i,j} = exp(-‖x_i - x_j‖_2^2 / (2 σ^2))` for ridge spectral
clustering in `ℝ^3` (`arxiv.tex:801`). -/
def gaussianAffinityMatrix {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 3)) (σ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.exp (-‖x i - x j‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional equation for `gaussianAffinityMatrix`. -/
theorem gaussianAffinityMatrix_def {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 3)) (σ : ℝ) :
    gaussianAffinityMatrix x σ =
      Matrix.of fun i j ↦ Real.exp (-‖x i - x j‖ ^ 2 / (2 * σ ^ 2)) := by
  rw [gaussianAffinityMatrix]

/-- Entry evaluation of `gaussianAffinityMatrix`. -/
@[simp]
theorem gaussianAffinityMatrix_apply {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 3))
    (σ : ℝ) (i j : Fin n) :
    gaussianAffinityMatrix x σ i j = Real.exp (-‖x i - x j‖ ^ 2 / (2 * σ ^ 2)) := by
  rw [gaussianAffinityMatrix_def, Matrix.of_apply]

/-- Symmetry of `gaussianAffinityMatrix`. -/
theorem gaussianAffinityMatrix_isSymm {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 3)) (σ : ℝ) :
    (gaussianAffinityMatrix x σ).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, norm_sub_rev]

/-- Entrywise nonnegativity of `gaussianAffinityMatrix`. -/
theorem gaussianAffinityMatrix_nonneg {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 3))
    (σ : ℝ) (i j : Fin n) :
    0 ≤ gaussianAffinityMatrix x σ i j := by
  rw [gaussianAffinityMatrix_apply]; exact Real.exp_nonneg _

/-! ### Section 3.4 & Section 4: Discrete CT/SCT and Inverse SCT Set -/

/-- Zero-padded extension of a discrete signal `f : Fin N → ℂ` to `ℤ` (`arxiv.tex:829`). -/
def zeroPadSignal {N : ℕ} (f : Fin N → ℂ) (idx : ℤ) : ℂ :=
  if h : 0 ≤ idx ∧ idx < N then f ⟨idx.toNat, by omega⟩ else 0

/-- Definitional equation for `zeroPadSignal`. -/
theorem zeroPadSignal_def {N : ℕ} (f : Fin N → ℂ) (idx : ℤ) :
    zeroPadSignal f idx = if h : 0 ≤ idx ∧ idx < N then f ⟨idx.toNat, by omega⟩ else 0 := by
  rw [zeroPadSignal]

/-- Evaluation of `zeroPadSignal` on in-range indices `i : Fin N`. -/
@[simp]
theorem zeroPadSignal_apply_fin {N : ℕ} (f : Fin N → ℂ) (i : Fin N) :
    zeroPadSignal f (i : ℤ) = f i := by simp [zeroPadSignal_def, i.isLt]

/-- Discrete window multiplied by centered sample coordinate `t(k) = k - K` (`arxiv.tex:823`). -/
def discreteWindowMulT {K : ℕ} (h : Fin (2 * K + 1) → ℂ) (k : Fin (2 * K + 1)) : ℂ :=
  (((k : ℤ) - (K : ℤ) : ℤ) : ℂ) * h k

/-- Pointwise evaluation of `discreteWindowMulT`. -/
@[simp]
theorem discreteWindowMulT_apply {K : ℕ} (h : Fin (2 * K + 1) → ℂ) (k : Fin (2 * K + 1)) :
    discreteWindowMulT h k = (((k : ℤ) - (K : ℤ) : ℤ) : ℂ) * h k := by rw [discreteWindowMulT]

/-- Discrete window multiplied by squared centered coordinate `t^2(k) = (k - K)^2`
(`arxiv.tex:823`). -/
def discreteWindowMulTSq {K : ℕ} (h : Fin (2 * K + 1) → ℂ) (k : Fin (2 * K + 1)) : ℂ :=
  (((k : ℤ) - (K : ℤ) : ℤ) : ℂ) ^ 2 * h k

/-- Pointwise evaluation of `discreteWindowMulTSq`. -/
@[simp]
theorem discreteWindowMulTSq_apply {K : ℕ} (h : Fin (2 * K + 1) → ℂ) (k : Fin (2 * K + 1)) :
    discreteWindowMulTSq h k = (((k : ℤ) - (K : ℤ) : ℤ) : ℂ) ^ 2 * h k := by
  rw [discreteWindowMulTSq]

/-- Discrete chirplet transform `T_f^h(l, m, n)` (`arxiv.tex:827`), where `l : Fin (2 * M)`
indexes signed chirp bins `l_signed = l - M + 1 ∈ {-(M - 1), ..., M}`, `m : Fin (M + 1)` indexes
frequency bins `0, ..., M`, and `n : Fin N` indexes time samples. -/
def discreteChirpletTransform {N K : ℕ} (M : ℕ) (f : Fin N → ℂ) (h : Fin (2 * K + 1) → ℂ)
    (l : Fin (2 * M)) (m : Fin (M + 1)) (n : Fin N) : ℂ :=
  let chirpIdx : ℤ := (l : ℤ) - (M : ℤ) + 1
  ∑ k : Fin (2 * K + 1),
    zeroPadSignal f ((n : ℤ) + (k : ℤ) - (K : ℤ)) * h k *
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (2 * (M : ℂ))) *
      Complex.exp (-Real.pi * Complex.I * (chirpIdx : ℂ) * (k : ℂ) ^ 2 / (4 * (M : ℂ) ^ 2))

/-- Definitional equation for `discreteChirpletTransform`. -/
theorem discreteChirpletTransform_def {N K : ℕ} (M : ℕ) (f : Fin N → ℂ)
    (h : Fin (2 * K + 1) → ℂ) (l : Fin (2 * M)) (m : Fin (M + 1)) (n : Fin N) :
    discreteChirpletTransform M f h l m n =
      ∑ k : Fin (2 * K + 1),
        zeroPadSignal f ((n : ℤ) + (k : ℤ) - (K : ℤ)) * h k *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (2 * (M : ℂ))) *
          Complex.exp (-Real.pi * Complex.I * (((l : ℤ) - (M : ℤ) + 1 : ℤ) : ℂ) *
            (k : ℂ) ^ 2 / (4 * (M : ℂ) ^ 2)) := by rw [discreteChirpletTransform]

/-- Complex auxiliary ratio `λ_f(l, m, n)` used in the discrete reassignment operators
(`arxiv.tex:831-836`). -/
def discreteLambda {N K : ℕ} (M : ℕ) (f : Fin N → ℂ)
    (h h' h'' : Fin (2 * K + 1) → ℂ) (l : Fin (2 * M)) (m : Fin (M + 1)) (n : Fin N) : ℂ :=
  let chirpIdx : ℂ := (((l : ℤ) - (M : ℤ) + 1 : ℤ) : ℂ)
  let c : ℂ := chirpIdx / (4 * (M : ℂ) ^ 2)
  let Th := discreteChirpletTransform M f h l m n
  let Th' := discreteChirpletTransform M f h' l m n
  let Th'' := discreteChirpletTransform M f h'' l m n
  let Tth := discreteChirpletTransform M f (discreteWindowMulT h) l m n
  let Tth' := discreteChirpletTransform M f (discreteWindowMulT h') l m n
  let Tt2h := discreteChirpletTransform M f (discreteWindowMulTSq h) l m n
  (1 / (2 * Real.pi)) *
    (Th * Th'' - 4 * Real.pi * Complex.I * c * Th * Tth' - 2 * Real.pi * Complex.I * c * Th ^ 2 +
      (2 * Real.pi * Complex.I * c) ^ 2 * Th * Tt2h - Th' ^ 2 -
      (2 * Real.pi * Complex.I * c) ^ 2 * Tth ^ 2 + 4 * Real.pi * Complex.I * c * Th' * Tth) *
    (-Th * Tth' + 2 * Real.pi * Complex.I * c * Th * Tt2h + Tth * Th' -
      2 * Real.pi * Complex.I * c * Tth ^ 2)⁻¹

/-- Definitional equation for `discreteLambda`. -/
theorem discreteLambda_def {N K : ℕ} (M : ℕ) (f : Fin N → ℂ)
    (h h' h'' : Fin (2 * K + 1) → ℂ) (l : Fin (2 * M)) (m : Fin (M + 1)) (n : Fin N) :
    discreteLambda M f h h' h'' l m n =
      let chirpIdx : ℂ := (((l : ℤ) - (M : ℤ) + 1 : ℤ) : ℂ)
      let c : ℂ := chirpIdx / (4 * (M : ℂ) ^ 2)
      let Th := discreteChirpletTransform M f h l m n
      let Th' := discreteChirpletTransform M f h' l m n
      let Th'' := discreteChirpletTransform M f h'' l m n
      let Tth := discreteChirpletTransform M f (discreteWindowMulT h) l m n
      let Tth' := discreteChirpletTransform M f (discreteWindowMulT h') l m n
      let Tt2h := discreteChirpletTransform M f (discreteWindowMulTSq h) l m n
      (1 / (2 * Real.pi)) *
        (Th * Th'' - 4 * Real.pi * Complex.I * c * Th * Tth' -
          2 * Real.pi * Complex.I * c * Th ^ 2 + (2 * Real.pi * Complex.I * c) ^ 2 * Th * Tt2h -
          Th' ^ 2 - (2 * Real.pi * Complex.I * c) ^ 2 * Tth ^ 2 +
          4 * Real.pi * Complex.I * c * Th' * Tth) *
        (-Th * Tth' + 2 * Real.pi * Complex.I * c * Th * Tt2h + Tth * Th' -
          2 * Real.pi * Complex.I * c * Tth ^ 2)⁻¹ := by rw [discreteLambda]

/-- Thresholded discrete chirp-rate reassignment `μ_f(l, m, n) ∈ ℝ ∪ {-∞}` (`WithBot ℝ`),
returning `⊥` (`-∞`) when `‖T_f^h(l, m, n)‖ ≤ ν` (`arxiv.tex:840`, `847`). -/
def discreteChirpRateReassign {N K : ℕ} (M : ℕ) (ν : ℝ) (f : Fin N → ℂ)
    (h h' h'' : Fin (2 * K + 1) → ℂ) (l : Fin (2 * M)) (m : Fin (M + 1)) (n : Fin N) :
    WithBot ℝ :=
  if ν < ‖discreteChirpletTransform M f h l m n‖ then
    ((4 * (M : ℝ) ^ 2 * (discreteLambda M f h h' h'' l m n).im : ℝ) : WithBot ℝ)
  else ⊥

/-- Definitional equation for `discreteChirpRateReassign`. -/
theorem discreteChirpRateReassign_def {N K : ℕ} (M : ℕ) (ν : ℝ) (f : Fin N → ℂ)
    (h h' h'' : Fin (2 * K + 1) → ℂ) (l : Fin (2 * M)) (m : Fin (M + 1)) (n : Fin N) :
    discreteChirpRateReassign M ν f h h' h'' l m n =
      if ν < ‖discreteChirpletTransform M f h l m n‖ then
        ((4 * (M : ℝ) ^ 2 * (discreteLambda M f h h' h'' l m n).im : ℝ) : WithBot ℝ)
      else ⊥ := by
  classical
  rw [discreteChirpRateReassign]

/-- Thresholded discrete frequency reassignment `ω_f(l, m, n) ∈ ℝ ∪ {-∞}` (`WithBot ℝ`),
returning `⊥` (`-∞`) when `‖T_f^h(l, m, n)‖ ≤ ν` (`arxiv.tex:844`, `847`). -/
def discreteFreqReassign {N K : ℕ} (M : ℕ) (ν : ℝ) (f : Fin N → ℂ)
    (h h' h'' : Fin (2 * K + 1) → ℂ) (l : Fin (2 * M)) (m : Fin (M + 1)) (n : Fin N) :
    WithBot ℝ :=
  let Th := discreteChirpletTransform M f h l m n
  let Th' := discreteChirpletTransform M f h' l m n
  let Tth := discreteChirpletTransform M f (discreteWindowMulT h) l m n
  let chirpIdx : ℂ := (((l : ℤ) - (M : ℤ) + 1 : ℤ) : ℂ)
  let lamF := discreteLambda M f h h' h'' l m n
  if ν < ‖Th‖ then
    ((((m : ℝ) + 1) - (2 * (M : ℝ)) *
      ((-Th' / (2 * Real.pi * Th) -
        ((Complex.I * chirpIdx / (4 * (M : ℂ) ^ 2) - lamF) * Tth) / Th).im) : ℝ) : WithBot ℝ)
  else ⊥

/-- Definitional equation for `discreteFreqReassign`. -/
theorem discreteFreqReassign_def {N K : ℕ} (M : ℕ) (ν : ℝ) (f : Fin N → ℂ)
    (h h' h'' : Fin (2 * K + 1) → ℂ) (l : Fin (2 * M)) (m : Fin (M + 1)) (n : Fin N) :
    discreteFreqReassign M ν f h h' h'' l m n =
      let Th := discreteChirpletTransform M f h l m n
      let Th' := discreteChirpletTransform M f h' l m n
      let Tth := discreteChirpletTransform M f (discreteWindowMulT h) l m n
      let chirpIdx : ℂ := (((l : ℤ) - (M : ℤ) + 1 : ℤ) : ℂ)
      let lamF := discreteLambda M f h h' h'' l m n
      if ν < ‖Th‖ then
        ((((m : ℝ) + 1) - (2 * (M : ℝ)) *
          ((-Th' / (2 * Real.pi * Th) -
            ((Complex.I * chirpIdx / (4 * (M : ℂ) ^ 2) - lamF) * Tth) / Th).im) : ℝ) : WithBot ℝ)
      else ⊥ := by
  classical
  rw [discreteFreqReassign]

/-- Discrete synchrosqueezed chirplet transform `S_f(l, m, n)` summing `T_f^h(r, j, n)` over all
bins `(r, j)` reassigned to chirp bin `l` and frequency bin `m` (`arxiv.tex:849`). -/
def discreteSct {N K : ℕ} (M : ℕ) (ν : ℝ) (f : Fin N → ℂ)
    (h h' h'' : Fin (2 * K + 1) → ℂ) (l : Fin (2 * M)) (m : Fin (M + 1)) (n : Fin N) : ℂ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin (2 * M) × Fin (M + 1) ↦
      (WithBot.recBotCoe (C := fun _ ↦ Bool) false
          (fun μVal ↦ decide (round μVal + (M : ℤ) = (l : ℤ) + 1))
          (discreteChirpRateReassign M ν f h h' h'' p.1 p.2 n) &&
        WithBot.recBotCoe (C := fun _ ↦ Bool) false
          (fun ωVal ↦ decide (round ωVal = (m : ℤ) + 1))
          (discreteFreqReassign M ν f h h' h'' p.1 p.2 n)) = true),
    discreteChirpletTransform M f h p.1 p.2 n

/-- Definitional equation for `discreteSct`. -/
theorem discreteSct_def {N K : ℕ} (M : ℕ) (ν : ℝ) (f : Fin N → ℂ)
    (h h' h'' : Fin (2 * K + 1) → ℂ) (l : Fin (2 * M)) (m : Fin (M + 1)) (n : Fin N) :
    discreteSct M ν f h h' h'' l m n =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (2 * M) × Fin (M + 1) ↦
          (WithBot.recBotCoe (C := fun _ ↦ Bool) false
              (fun μVal ↦ decide (round μVal + (M : ℤ) = (l : ℤ) + 1))
              (discreteChirpRateReassign M ν f h h' h'' p.1 p.2 n) &&
            WithBot.recBotCoe (C := fun _ ↦ Bool) false
              (fun ωVal ↦ decide (round ωVal = (m : ℤ) + 1))
              (discreteFreqReassign M ν f h h' h'' p.1 p.2 n)) = true),
        discreteChirpletTransform M f h p.1 p.2 n := by
  rw [discreteSct]

/-- The inverse SCT neighborhood set `Q_{ε₁, ε₂}(t, ξ, λ)` of points `(t, η, γ)` within
frequency tolerance `ε₁` and chirp-rate tolerance `ε₂` (`arxiv.tex:940`). -/
def inverseSctSet (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (ε₁ ε₂ t ξ lam : ℝ) :
    Set (ℝ × ℝ × ℝ) :=
  {p | p.1 = t ∧ |freqReassign f g t p.2.1 p.2.2 - ξ| < ε₁ ∧
    |chirpRateReassign f g t p.2.1 p.2.2 - lam| < ε₂}

/-- Definitional equation for `inverseSctSet`. -/
theorem inverseSctSet_def (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (ε₁ ε₂ t ξ lam : ℝ) :
    inverseSctSet f g ε₁ ε₂ t ξ lam =
      {p | p.1 = t ∧ |freqReassign f g t p.2.1 p.2.2 - ξ| < ε₁ ∧
        |chirpRateReassign f g t p.2.1 p.2.2 - lam| < ε₂} := by rw [inverseSctSet]

/-- Membership characterization for `inverseSctSet`. -/
@[simp]
theorem mem_inverseSctSet_iff (f : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) (ε₁ ε₂ t ξ lam : ℝ)
    (p : ℝ × ℝ × ℝ) :
    p ∈ inverseSctSet f g ε₁ ε₂ t ξ lam ↔
      p.1 = t ∧ |freqReassign f g t p.2.1 p.2.2 - ξ| < ε₁ ∧
        |chirpRateReassign f g t p.2.1 p.2.2 - lam| < ε₂ := by
  rw [inverseSctSet_def]; rfl

end Papers.arxiv_2112_01857
