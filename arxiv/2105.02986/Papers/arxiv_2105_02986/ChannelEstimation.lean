module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bayan Al-Nahhas, Mohanad Obeed, Anas
   Chaaban, Md. Jahangir Hossain, "RIS-Aided Cell-Free Massive MIMO: Performance Analysis and
   Competitiveness", arXiv:2105.02986 (v2), https://arxiv.org/abs/2105.02986. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02986.ChannelModel

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Uplink Pilot Reception and Scalar MMSE Channel Estimation

This module formalizes Section III of `arXiv:2105.02986v2`: synchronous uplink pilot reception,
orthonormal pilot projection, linear minimum mean-square error (MMSE) channel estimation,
estimation-error orthogonality and statistical independence, and $L^2$ MMSE optimality over
measurable pilot estimators under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2105.02986».uplinkPilotSignal`, `Papers.«arxiv-2105.02986».projectedPilotSignal`,
  `Papers.«arxiv-2105.02986».projectedPilotSignal_uplinkPilotSignal`,
  `Papers.«arxiv-2105.02986».hasLaw_dotProduct_pilot_noise`:
  uplink pilot signal $\mathbf{y}_m$, despread projection $\tilde{y}_{m,k} =
  \boldsymbol{\phi}_k^H \mathbf{y}_m$, multi-user pilot interference cancellation under
  orthonormal pilots, and $\mathcal{CN}(0, 1)$ projected noise law.
* `Papers.«arxiv-2105.02986».mmseWeight`, `Papers.«arxiv-2105.02986».mmseChannelEstimate`,
  `Papers.«arxiv-2105.02986».mmseEstimateVar`, `Papers.«arxiv-2105.02986».mmseEstimationError`,
  `Papers.«arxiv-2105.02986».hasLaw_mmseChannelEstimate`,
  `Papers.«arxiv-2105.02986».hasLaw_mmseEstimationError`,
  `Papers.«arxiv-2105.02986».indepFun_mmseEstimationError_estimate`,
  `Papers.«arxiv-2105.02986».uncorrelated_mmseEstimationError_estimate`,
  `Papers.«arxiv-2105.02986».mse_mmseChannelEstimate_le`:
  MMSE channel estimate $\hat{g}_{m,k} \sim \mathcal{CN}(0, \gamma_{m,k})$, estimation error
  $\tilde{g}_{m,k} \sim \mathcal{CN}(0, \rho_{m,k} - \gamma_{m,k})$, statistical independence
  and orthogonality between $\tilde{g}_{m,k}$ and $\hat{g}_{m,k}$, and $L^2$ mean-square
  optimality over measurable pilot estimators.

## Source correspondence

* Section III (`ICC_B_arxiv.tex`, lines 96–120, Section III,
  Eqs. (2), (3), (5), and Appendix A line 287):
  `uplinkPilotSignal`, `projectedPilotSignal`, `projectedPilotSignal_uplinkPilotSignal`,
  `mmseWeight`, `mmseChannelEstimate`, `mmseEstimateVar`, `mmseEstimationError`,
  `hasLaw_mmseChannelEstimate`, `hasLaw_mmseEstimationError`,
  `uncorrelated_mmseEstimationError_estimate`, `indepFun_mmseEstimationError_estimate`,
  `mse_mmseChannelEstimate_le`.

-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ComplexOrder Matrix

namespace Papers.arxiv_2105_02986

/-! ### Section III: Uplink pilot reception and MMSE channel estimation -/
/-- Uplink pilot vector $\mathbf{y}_m(\omega) = \sqrt{\tau_c p_c} \sum_{k=1}^K g_{m,k}(\omega)
\boldsymbol{\phi}_k + \mathbf{w}_m(\omega) \in \mathbb{C}^{\tau_c}$ received at access point $m$. -/
noncomputable def uplinkPilotSignal {Ω : Type*} {M K τc : ℕ} (pc : ℝ)
    (g : Fin M → Fin K → Ω → ℂ) (φ : Fin K → Fin τc → ℂ)
    (w : Fin M → Ω → Fin τc → ℂ) (m : Fin M) (ω : Ω) : Fin τc → ℂ :=
  (Real.sqrt (τc * pc) : ℂ) • (∑ k : Fin K, g m k ω • φ k) + w m ω
theorem uplinkPilotSignal_def {Ω : Type*} {M K τc : ℕ} :
    uplinkPilotSignal (Ω := Ω) (M := M) (K := K) (τc := τc) =
      fun pc g φ w m ω ↦ (Real.sqrt (τc * pc) : ℂ) • (∑ k : Fin K, g m k ω • φ k) + w m ω := by
  rfl
@[simp, grind =] theorem uplinkPilotSignal_apply {Ω : Type*} {M K τc : ℕ} (pc : ℝ)
    (g : Fin M → Fin K → Ω → ℂ) (φ : Fin K → Fin τc → ℂ)
    (w : Fin M → Ω → Fin τc → ℂ) (m : Fin M) (ω : Ω) (t : Fin τc) :
    uplinkPilotSignal pc g φ w m ω t =
      (Real.sqrt (τc * pc) : ℂ) * (∑ k : Fin K, g m k ω * φ k t) + w m ω t := by
  simp [uplinkPilotSignal, Finset.sum_apply, Finset.mul_sum]
/-- Despread scalar pilot observation $\tilde{y}_{m,k}(\omega) = \boldsymbol{\phi}_k^H
\mathbf{y}_m(\omega)$ obtained by projecting $\mathbf{y}_m(\omega)$ onto user $k$'s pilot. -/
def projectedPilotSignal {Ω : Type*} {τc : ℕ} (φk : Fin τc → ℂ)
    (ym : Ω → Fin τc → ℂ) (ω : Ω) : ℂ := star φk ⬝ᵥ ym ω
theorem projectedPilotSignal_def {Ω : Type*} {τc : ℕ} :
    projectedPilotSignal (Ω := Ω) (τc := τc) = fun φk ym ω ↦ star φk ⬝ᵥ ym ω := by rfl
@[simp, grind =] theorem projectedPilotSignal_apply {Ω : Type*} {τc : ℕ} (φk : Fin τc → ℂ)
    (ym : Ω → Fin τc → ℂ) (ω : Ω) : projectedPilotSignal φk ym ω = star φk ⬝ᵥ ym ω := by rfl
/-- Under unit-norm pilot $\boldsymbol{\phi}_k^H \boldsymbol{\phi}_k = 1$ orthogonal to all
interfering user pilots $\boldsymbol{\phi}_{k'}$ ($k' \ne k$), projecting `uplinkPilotSignal`
eliminates multi-user pilot interference. -/
theorem projectedPilotSignal_uplinkPilotSignal {Ω : Type*} {M K τc : ℕ} (pc : ℝ)
    (g : Fin M → Fin K → Ω → ℂ) (φ : Fin K → Fin τc → ℂ)
    (w : Fin M → Ω → Fin τc → ℂ) (m : Fin M) (k : Fin K)
    (hnorm : star (φ k) ⬝ᵥ φ k = 1) (horth : ∀ k', k' ≠ k → star (φ k) ⬝ᵥ φ k' = 0) (ω : Ω) :
    projectedPilotSignal (φ k) (uplinkPilotSignal pc g φ w m) ω =
      (Real.sqrt (τc * pc) : ℂ) * g m k ω + star (φ k) ⬝ᵥ w m ω := by
  rw [projectedPilotSignal_apply, uplinkPilotSignal_def]
  simp only [dotProduct_add, dotProduct_smul, dotProduct_sum, smul_eq_mul]
  congr 1; rw [Finset.sum_eq_single k]
  · rw [hnorm, mul_one]
  · intro k' _ hk'; rw [horth k' hk', mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk
/-- Projecting a standard circularly symmetric Gaussian noise vector
$\mathbf{w}_m \sim \mathcal{CN}(0, I_{\tau_c})$ onto a unit-norm pilot $\boldsymbol{\phi}_k$
yields scalar noise $\boldsymbol{\phi}_k^H \mathbf{w}_m \sim \mathcal{CN}(0, 1)$. -/
theorem hasLaw_dotProduct_pilot_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τc : ℕ} {φk : Fin τc → ℂ} (hnorm : star φk ⬝ᵥ φk = 1)
    {wm : Ω → Fin τc → ℂ} (hw : HasLaw wm (properComplexGaussianMeasure 0 1) P) :
    HasLaw (fun ω ↦ star φk ⬝ᵥ wm ω) (complexGaussian1D 0 1) P := by
  let L : Matrix Unit (Fin τc) ℂ := Matrix.of fun _ t ↦ star (φk t)
  have h1_psd : (1 : Matrix (Fin τc) (Fin τc) ℂ).PosSemidef := Matrix.PosSemidef.one
  have haff := hw.affine_properComplexGaussianMeasure h1_psd L 0
  have hcov : L * (1 : Matrix (Fin τc) (Fin τc) ℂ) * Lᴴ =
      Matrix.of (fun _ _ : Unit ↦ ((1 : ℝ) : ℂ)) := by
    ext ⟨⟩ ⟨⟩; rw [Matrix.mul_one, Matrix.mul_apply]; simpa [L, dotProduct] using hnorm
  rw [Matrix.mulVec_zero, add_zero, hcov] at haff
  have heval : HasLaw (fun u : Unit → ℂ ↦ u ()) (complexGaussian1D 0 1)
      (properComplexGaussianMeasure 0 (Matrix.of fun _ _ : Unit ↦ ((1 : ℝ) : ℂ))) := by
    refine ⟨(measurable_pi_apply ()).aemeasurable, ?_⟩; rw [complexGaussian1D_def]; rfl
  convert heval.fun_comp haff using 1; funext ω; simp [L, Matrix.mulVec, dotProduct]
/-- Linear MMSE scalar weighting factor $\frac{\sqrt{\tau_c p_c}\,\rho}{\tau_c p_c \rho + 1}$. -/
noncomputable def mmseWeight (τc : ℕ) (pc ρ : ℝ) : ℝ :=
  Real.sqrt (τc * pc) * ρ / (τc * pc * ρ + 1)
theorem mmseWeight_def :
    mmseWeight = fun (τc : ℕ) (pc ρ : ℝ) ↦ Real.sqrt (τc * pc) * ρ / (τc * pc * ρ + 1) := by rfl
@[simp, grind =] theorem mmseWeight_apply (τc : ℕ) (pc ρ : ℝ) :
    mmseWeight τc pc ρ = Real.sqrt (τc * pc) * ρ / (τc * pc * ρ + 1) := by rfl
/-- Scalar MMSE channel estimate $\hat{g}_{m,k}(\omega) =
\frac{\sqrt{\tau_c p_c}\,\rho_{m,k}}{\tau_c p_c \rho_{m,k} + 1}\,\tilde{y}_{m,k}(\omega)$. -/
noncomputable def mmseChannelEstimate {Ω : Type*} (τc : ℕ) (pc ρ : ℝ)
    (yTilde : Ω → ℂ) (ω : Ω) : ℂ := (mmseWeight τc pc ρ : ℂ) * yTilde ω
theorem mmseChannelEstimate_def {Ω : Type*} :
    mmseChannelEstimate (Ω := Ω) = fun τc pc ρ yTilde ω ↦ (mmseWeight τc pc ρ : ℂ) * yTilde ω := by
  rfl
@[simp, grind =]
theorem mmseChannelEstimate_apply {Ω : Type*} (τc : ℕ) (pc ρ : ℝ) (yTilde : Ω → ℂ) (ω : Ω) :
    mmseChannelEstimate τc pc ρ yTilde ω = (mmseWeight τc pc ρ : ℂ) * yTilde ω := by rfl
/-- Variance $\gamma_{m,k} = \frac{\tau_c p_c \rho_{m,k}^2}{\tau_c p_c \rho_{m,k} + 1}$ of the
MMSE channel estimate $\hat{g}_{m,k}$. -/
noncomputable def mmseEstimateVar (τc : ℕ) (pc ρ : ℝ) : ℝ := τc * pc * ρ ^ 2 / (τc * pc * ρ + 1)
theorem mmseEstimateVar_def :
    mmseEstimateVar = fun (τc : ℕ) (pc ρ : ℝ) ↦ τc * pc * ρ ^ 2 / (τc * pc * ρ + 1) := by rfl
@[simp, grind =] theorem mmseEstimateVar_apply (τc : ℕ) (pc ρ : ℝ) :
    mmseEstimateVar τc pc ρ = τc * pc * ρ ^ 2 / (τc * pc * ρ + 1) := by rfl
/-- Complex-conjugate form $\gamma_{m,k} = \frac{\tau_c p_c \rho_{m,k} \rho_{m,k}^*}
{\tau_c p_c \rho_{m,k} + 1}$ for real variance $\rho_{m,k}$. -/
theorem mmseEstimateVar_coe_eq_mul_star (τc : ℕ) (pc ρ : ℝ) : (mmseEstimateVar τc pc ρ : ℂ) =
      (τc : ℂ) * (pc : ℂ) * (ρ : ℂ) * star (ρ : ℂ) / ((τc : ℂ) * (pc : ℂ) * (ρ : ℂ) + 1) := by
  rw [mmseEstimateVar_apply, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
/-- Channel estimation error $\tilde{g}_{m,k}(\omega) = g_{m,k}(\omega) - \hat{g}_{m,k}(\omega)$. -/
def mmseEstimationError {Ω : Type*} (g gHat : Ω → ℂ) (ω : Ω) : ℂ := g ω - gHat ω
theorem mmseEstimationError_def {Ω : Type*} :
    mmseEstimationError (Ω := Ω) = fun g gHat ω ↦ g ω - gHat ω := by rfl
@[simp, grind =] theorem mmseEstimationError_apply {Ω : Type*} (g gHat : Ω → ℂ) (ω : Ω) :
    mmseEstimationError g gHat ω = g ω - gHat ω := by rfl
/-- Nonnegativity of `mmseEstimateVar τc pc ρ` for `0 ≤ pc` and `0 ≤ ρ`. -/
theorem mmseEstimateVar_nonneg (τc : ℕ) {pc ρ : ℝ} (hpc : 0 ≤ pc) (hρ : 0 ≤ ρ) :
    0 ≤ mmseEstimateVar τc pc ρ := by rw [mmseEstimateVar_apply]; positivity
/-- Closed-form estimation error variance $\rho - \gamma = \frac{\rho}{\tau_c p_c \rho + 1}$. -/
theorem sub_mmseEstimateVar (τc : ℕ) {pc ρ : ℝ} (hpc : 0 ≤ pc) (hρ : 0 ≤ ρ) :
    ρ - mmseEstimateVar τc pc ρ = ρ / (τc * pc * ρ + 1) := by
  have hden : (τc : ℝ) * pc * ρ + 1 ≠ 0 := by positivity
  rw [mmseEstimateVar_apply]; field_simp [hden]; ring
/-- The MMSE estimate variance never exceeds the true channel variance: $\gamma_{m,k} \le
\rho_{m,k}$. -/
theorem mmseEstimateVar_le_self (τc : ℕ) {pc ρ : ℝ} (hpc : 0 ≤ pc) (hρ : 0 ≤ ρ) :
    mmseEstimateVar τc pc ρ ≤ ρ := by
  have hsub : 0 ≤ ρ - mmseEstimateVar τc pc ρ := by rw [sub_mmseEstimateVar τc hpc hρ]; positivity
  linarith
private lemma hasLaw_mmseError_and_yTilde {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (τc : ℕ) {pc ρ : ℝ} (hpc : 0 ≤ pc) (hρ : 0 ≤ ρ) {g_mk w_tilde yTilde : Ω → ℂ}
    (hg : HasLaw g_mk (complexGaussian1D 0 ρ) P) (hw : HasLaw w_tilde (complexGaussian1D 0 1) P)
    (hind : g_mk ⟂ᵢ[P] w_tilde)
    (hyTilde : ∀ ω, yTilde ω = (Real.sqrt (τc * pc) : ℂ) * g_mk ω + w_tilde ω) :
    HasLaw (fun ω ↦ (mmseEstimationError g_mk (mmseChannelEstimate τc pc ρ yTilde) ω, yTilde ω))
      ((complexGaussian1D 0 (ρ - mmseEstimateVar τc pc ρ)).prod
        (complexGaussian1D 0 (τc * pc * ρ + 1))) P := by
  have : IsProbabilityMeasure P := hg.isProbabilityMeasure
  let dIn : Fin 2 → ℝ := fun i ↦ if i = 0 then ρ else 1
  have hdIn : ∀ i, 0 ≤ dIn i := fun i ↦ by fin_cases i <;> simp [dIn, hρ]
  have hpair_in : HasLaw (fun ω ↦ (g_mk ω, w_tilde ω))
      ((complexGaussian1D 0 (dIn 0)).prod (complexGaussian1D 0 (dIn 1))) P := hind.hasLaw_prod hg hw
  have hmp_in := (measurePreserving_piFinTwo (α := fun _ : Fin 2 ↦ ℂ)
    (fun i ↦ complexGaussian1D 0 (dIn i))).symm
  let inVec : Ω → Fin 2 → ℂ := fun ω i ↦ if i = 0 then g_mk ω else w_tilde ω
  have hvec_in : HasLaw inVec
      (properComplexGaussianMeasure 0 (Matrix.diagonal fun i ↦ (dIn i : ℂ))) P := by
    rw [properComplexGaussianMeasure_zero_diagonal_eq_pi hdIn]
    convert hmp_in.fun_comp_hasLaw hpair_in using 1; funext ω; ext i; fin_cases i <;> rfl
  have hDin_psd : (Matrix.diagonal fun i : Fin 2 ↦ (dIn i : ℂ)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ Complex.nonneg_iff.mpr ⟨hdIn i, rfl⟩
  let c := mmseWeight τc pc ρ
  let s := Real.sqrt (τc * pc)
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then ((1 - c * s : ℝ) : ℂ) else ((-c : ℝ) : ℂ))
    else (if j = 0 then (s : ℂ) else 1)
  have haff := hvec_in.affine_properComplexGaussianMeasure hDin_psd A 0
  let dOut : Fin 2 → ℝ := fun i ↦
    if i = 0 then ρ - mmseEstimateVar τc pc ρ else τc * pc * ρ + 1
  have hdOut : ∀ i, 0 ≤ dOut i := by
    intro i; fin_cases i
    · dsimp [dOut]; linarith [mmseEstimateVar_le_self τc hpc hρ]
    · dsimp [dOut]; positivity
  have hs_sq : Real.sqrt (τc * pc) ^ 2 = τc * pc := Real.sq_sqrt (by positivity)
  have hden : (τc : ℝ) * pc * ρ + 1 ≠ 0 := by positivity
  have hmul_entry : ∀ i j : Fin 2,
      (A * Matrix.diagonal (fun k ↦ (dIn k : ℂ)) * Aᴴ) i j =
        A i 0 * (dIn 0 : ℂ) * star (A j 0) + A i 1 * (dIn 1 : ℂ) * star (A j 1) := by
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp
  have hcov_out : A * Matrix.diagonal (fun i ↦ (dIn i : ℂ)) * Aᴴ =
      Matrix.diagonal (fun i ↦ (dOut i : ℂ)) := by
    ext i j; rw [hmul_entry]; fin_cases i <;> fin_cases j
    · dsimp [A, dIn, dOut]
      rw [Matrix.diagonal_apply_eq, Complex.conj_ofReal, Complex.conj_ofReal]
      simp only [↓reduceIte]
      norm_cast; simp only [c, s, mmseWeight_apply, mmseEstimateVar_apply]
      field_simp [hden]; rw [hs_sq]; ring
    · dsimp [A, dIn, dOut]
      rw [Matrix.diagonal_apply_ne _ Fin.zero_ne_one, Complex.conj_ofReal, map_one]
      norm_cast; simp only [c, s, mmseWeight_apply]; field_simp [hden]; rw [hs_sq]; ring
    · dsimp [A, dIn, dOut]
      rw [Matrix.diagonal_apply_ne _ Fin.zero_ne_one.symm, Complex.conj_ofReal, Complex.conj_ofReal]
      norm_cast; simp only [c, s, mmseWeight_apply]; field_simp [hden]; rw [hs_sq]; ring
    · dsimp [A, dIn, dOut]
      rw [Matrix.diagonal_apply_eq, Complex.conj_ofReal, map_one]
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
      norm_cast; push_cast; simp only [s]
      calc Real.sqrt (τc * pc) * ρ * Real.sqrt (τc * pc) + 1
          = Real.sqrt (τc * pc) ^ 2 * ρ + 1 := by ring
        _ = τc * pc * ρ + 1 := by rw [hs_sq]
  rw [Matrix.mulVec_zero, add_zero, hcov_out,
    properComplexGaussianMeasure_zero_diagonal_eq_pi hdOut] at haff
  have hmp_out := measurePreserving_piFinTwo (α := fun _ : Fin 2 ↦ ℂ)
    (fun i ↦ complexGaussian1D 0 (dOut i))
  convert hmp_out.fun_comp_hasLaw haff using 1
  · funext ω
    simp only [MeasurableEquiv.piFinTwo_apply, add_zero, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, A, inVec, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
      mmseEstimationError_apply, mmseChannelEstimate_apply, hyTilde ω, Prod.mk.injEq, c, s]
    constructor <;> push_cast <;> ring
  · rfl
/-- Proper complex Gaussian law $\hat{g}_{m,k} \sim \mathcal{CN}(0, \gamma_{m,k})$ of the MMSE
channel estimate. -/
theorem hasLaw_mmseChannelEstimate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (τc : ℕ) {pc ρ : ℝ} (hpc : 0 ≤ pc) (hρ : 0 ≤ ρ) {g_mk w_tilde yTilde : Ω → ℂ}
    (hg : HasLaw g_mk (complexGaussian1D 0 ρ) P) (hw : HasLaw w_tilde (complexGaussian1D 0 1) P)
    (hind : g_mk ⟂ᵢ[P] w_tilde)
    (hyTilde : ∀ ω, yTilde ω = (Real.sqrt (τc * pc) : ℂ) * g_mk ω + w_tilde ω) :
    HasLaw (mmseChannelEstimate τc pc ρ yTilde)
      (complexGaussian1D 0 (mmseEstimateVar τc pc ρ)) P := by
  have hy_law : HasLaw yTilde (complexGaussian1D 0 (τc * pc * ρ + 1)) P :=
    measurePreserving_snd.fun_comp_hasLaw (hasLaw_mmseError_and_yTilde τc hpc hρ hg hw hind hyTilde)
  have hmul : HasLaw (fun z : ℂ ↦ (mmseWeight τc pc ρ : ℂ) * z)
      (complexGaussian1D 0 (mmseEstimateVar τc pc ρ))
      (complexGaussian1D 0 (τc * pc * ρ + 1)) := by
    refine ⟨(by fun_prop : Measurable fun z : ℂ ↦ (mmseWeight τc pc ρ : ℂ) * z).aemeasurable, ?_⟩
    rw [map_const_mul_complexGaussian1D (mmseWeight τc pc ρ : ℂ) 0 (by positivity), mul_zero]
    congr 1
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mmseWeight_apply, mmseEstimateVar_apply]
    have hden : (τc : ℝ) * pc * ρ + 1 ≠ 0 := by positivity
    have hs_sq : Real.sqrt (τc * pc) ^ 2 = τc * pc := Real.sq_sqrt (by positivity)
    field_simp [hden]; rw [hs_sq]; ring
  exact hmul.fun_comp hy_law
/-- Proper complex Gaussian law $\tilde{g}_{m,k} \sim \mathcal{CN}(0, \rho_{m,k} - \gamma_{m,k})$
of the MMSE channel estimation error. -/
theorem hasLaw_mmseEstimationError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (τc : ℕ) {pc ρ : ℝ} (hpc : 0 ≤ pc) (hρ : 0 ≤ ρ) {g_mk w_tilde yTilde : Ω → ℂ}
    (hg : HasLaw g_mk (complexGaussian1D 0 ρ) P) (hw : HasLaw w_tilde (complexGaussian1D 0 1) P)
    (hind : g_mk ⟂ᵢ[P] w_tilde)
    (hyTilde : ∀ ω, yTilde ω = (Real.sqrt (τc * pc) : ℂ) * g_mk ω + w_tilde ω) :
    HasLaw (mmseEstimationError g_mk (mmseChannelEstimate τc pc ρ yTilde))
      (complexGaussian1D 0 (ρ - mmseEstimateVar τc pc ρ)) P :=
  measurePreserving_fst.fun_comp_hasLaw (hasLaw_mmseError_and_yTilde τc hpc hρ hg hw hind hyTilde)
/-- Statistical independence $\tilde{g}_{m,k} \perp \hat{g}_{m,k}$ between the MMSE estimation
error and the MMSE channel estimate for proper complex Gaussian channels and pilot noise. -/
theorem indepFun_mmseEstimationError_estimate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (τc : ℕ) {pc ρ : ℝ} (hpc : 0 ≤ pc) (hρ : 0 ≤ ρ) {g_mk w_tilde yTilde : Ω → ℂ}
    (hg : HasLaw g_mk (complexGaussian1D 0 ρ) P) (hw : HasLaw w_tilde (complexGaussian1D 0 1) P)
    (hind : g_mk ⟂ᵢ[P] w_tilde)
    (hyTilde : ∀ ω, yTilde ω = (Real.sqrt (τc * pc) : ℂ) * g_mk ω + w_tilde ω) :
    mmseEstimationError g_mk (mmseChannelEstimate τc pc ρ yTilde) ⟂ᵢ[P]
      mmseChannelEstimate τc pc ρ yTilde := by
  have : IsProbabilityMeasure P := hg.isProbabilityMeasure
  have hpair := hasLaw_mmseError_and_yTilde τc hpc hρ hg hw hind hyTilde
  have herr_law := measurePreserving_fst.fun_comp_hasLaw hpair
  have hy_law := measurePreserving_snd.fun_comp_hasLaw hpair
  exact ((indepFun_iff_hasLaw_prodMk_prod herr_law hy_law).mpr hpair).comp measurable_id
    (by fun_prop : Measurable fun z : ℂ ↦ (mmseWeight τc pc ρ : ℂ) * z)
/-- Orthogonality $\mathbb{E}[\tilde{g}_{m,k} \hat{g}_{m,k}^*] = 0$ between the MMSE channel
estimation error and the MMSE channel estimate. -/
theorem uncorrelated_mmseEstimationError_estimate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (τc : ℕ) {pc ρ : ℝ} (hpc : 0 ≤ pc) (hρ : 0 ≤ ρ) {g_mk w_tilde yTilde : Ω → ℂ}
    (hg : HasLaw g_mk (complexGaussian1D 0 ρ) P) (hw : HasLaw w_tilde (complexGaussian1D 0 1) P)
    (hind : g_mk ⟂ᵢ[P] w_tilde)
    (hyTilde : ∀ ω, yTilde ω = (Real.sqrt (τc * pc) : ℂ) * g_mk ω + w_tilde ω) :
    ∫ ω, mmseEstimationError g_mk (mmseChannelEstimate τc pc ρ yTilde) ω *
      star (mmseChannelEstimate τc pc ρ yTilde ω) ∂P = 0 := by
  have herr_law := hasLaw_mmseEstimationError τc hpc hρ hg hw hind hyTilde
  have hest_law := hasLaw_mmseChannelEstimate τc hpc hρ hg hw hind hyTilde
  have hind_star : mmseEstimationError g_mk (mmseChannelEstimate τc pc ρ yTilde) ⟂ᵢ[P]
      (fun ω ↦ star (mmseChannelEstimate τc pc ρ yTilde ω)) :=
    (indepFun_mmseEstimationError_estimate τc hpc hρ hg hw hind hyTilde).comp
      measurable_id continuous_star.measurable
  rw [hind_star.integral_fun_mul_eq_mul_integral herr_law.aemeasurable.aestronglyMeasurable
    (continuous_star.measurable.comp_aemeasurable hest_law.aemeasurable).aestronglyMeasurable,
    herr_law.integral_eq, integral_id_complexGaussian1D, zero_mul]
/-- Mean-square optimality of `mmseChannelEstimate`: among all measurable estimators
$f(\tilde{y}_{m,k}) \in L^2(P)$, the linear estimator $\hat{g}_{m,k}$ minimizes
$\mathbb{E}[\|g_{m,k} - f(\tilde{y}_{m,k})\|^2]$. -/
theorem mse_mmseChannelEstimate_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (τc : ℕ) {pc ρ : ℝ} (hpc : 0 ≤ pc) (hρ : 0 ≤ ρ) {g_mk w_tilde yTilde : Ω → ℂ}
    (hg : HasLaw g_mk (complexGaussian1D 0 ρ) P) (hw : HasLaw w_tilde (complexGaussian1D 0 1) P)
    (hind : g_mk ⟂ᵢ[P] w_tilde)
    (hyTilde : ∀ ω, yTilde ω = (Real.sqrt (τc * pc) : ℂ) * g_mk ω + w_tilde ω)
    {f : ℂ → ℂ} (hf_meas : Measurable f) (hf_lp : MemLp (fun ω ↦ f (yTilde ω)) 2 P) :
    ∫ ω, ‖g_mk ω - mmseChannelEstimate τc pc ρ yTilde ω‖ ^ 2 ∂P ≤
      ∫ ω, ‖g_mk ω - f (yTilde ω)‖ ^ 2 ∂P := by
  have : IsProbabilityMeasure P := hg.isProbabilityMeasure
  let e : Ω → ℂ := mmseEstimationError g_mk (mmseChannelEstimate τc pc ρ yTilde)
  let d : Ω → ℂ := fun ω ↦ mmseChannelEstimate τc pc ρ yTilde ω - f (yTilde ω)
  have hpair := hasLaw_mmseError_and_yTilde τc hpc hρ hg hw hind hyTilde
  have he_law : HasLaw e (complexGaussian1D 0 (ρ - mmseEstimateVar τc pc ρ)) P :=
    measurePreserving_fst.fun_comp_hasLaw hpair
  have hy_law : HasLaw yTilde (complexGaussian1D 0 (τc * pc * ρ + 1)) P :=
    measurePreserving_snd.fun_comp_hasLaw hpair
  have hest_law := hasLaw_mmseChannelEstimate τc hpc hρ hg hw hind hyTilde
  have he_lp : MemLp e 2 P := he_law.memLp (memLp_id_complexGaussian1D 0 _ 2 (by simp))
  have hd_lp : MemLp d 2 P :=
    (hest_law.memLp (memLp_id_complexGaussian1D 0 _ 2 (by simp))).sub hf_lp
  have hind_ed : e ⟂ᵢ[P] (fun ω ↦ star (d ω)) :=
    ((indepFun_iff_hasLaw_prodMk_prod he_law hy_law).mpr hpair).comp measurable_id
      (continuous_star.measurable.comp (((measurable_const.mul measurable_id)).sub hf_meas))
  have hint_e : Integrable (fun ω ↦ ‖e ω‖ ^ 2) P := he_lp.integrable_norm_pow (by norm_num)
  have hint_d : Integrable (fun ω ↦ ‖d ω‖ ^ 2) P := hd_lp.integrable_norm_pow (by norm_num)
  have hint_cross : Integrable (fun ω ↦ e ω * star (d ω)) P := he_lp.integrable_mul hd_lp.star
  have hint_re : Integrable (fun ω ↦ 2 * (e ω * star (d ω)).re) P :=
    (Complex.reCLM.integrable_comp hint_cross).const_mul 2
  have hcross_zero : ∫ ω, 2 * (e ω * star (d ω)).re ∂P = 0 := by
    have hre : ∫ ω, (e ω * star (d ω)).re ∂P = (∫ ω, e ω * star (d ω) ∂P).re :=
      Complex.reCLM.integral_comp_comm hint_cross
    rw [integral_const_mul, hre,
      hind_ed.integral_fun_mul_eq_mul_integral he_lp.aestronglyMeasurable
        hd_lp.star.aestronglyMeasurable,
      he_law.integral_eq, integral_id_complexGaussian1D, zero_mul, Complex.zero_re, mul_zero]
  have hpyth : ∀ ω, ‖g_mk ω - f (yTilde ω)‖ ^ 2 =
      ‖e ω‖ ^ 2 + ‖d ω‖ ^ 2 + 2 * (e ω * star (d ω)).re := by
    intro ω
    have hsplit : g_mk ω - f (yTilde ω) = e ω + d ω := by simp [e, d, mmseEstimationError_apply]
    rw [hsplit, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]; ring
  simp_rw [hpyth]
  rw [integral_add (hint_e.fun_add hint_d) hint_re, integral_add hint_e hint_d, hcross_zero,
    add_zero]
  have hd_nonneg : 0 ≤ ∫ ω, ‖d ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  change ∫ ω, ‖e ω‖ ^ 2 ∂P ≤ ∫ ω, ‖e ω‖ ^ 2 ∂P + ∫ ω, ‖d ω‖ ^ 2 ∂P; linarith

end Papers.arxiv_2105_02986
