module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sina Rezaei Aghdam, Ehsan Amid, Marija
   Furdek, Alexandre Graell i Amat, "Privacy-Preserving Wireless Federated Learning Exploiting
   Inherent Hardware Impairments", arXiv:2102.10639 (v2), https://arxiv.org/abs/2102.10639.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10639.AdaptivePrivacy
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Gradient Recovery MSE and Peak-Power Characterization

This module formalizes the first half of Section IV of Sina Rezaei Aghdam, Ehsan Amid, Marija
Furdek, and Alexandre Graell i Amat (`arXiv:2102.10639v2`), deriving the server's gradient recovery
MSE under channel-inversion alignment, the exact peak-power feasibility threshold, the
unconstrained MSE-optimal aligned amplitude $\tilde{\lambda}^{(t)}$, and the distinction between
heterogeneous and homogeneous hardware impairment levels.

## Main declarations

- `Papers.«arxiv-2102.10639».gradientRecoveryError`, `IsGradientAligned`,
  `gradientRecoveryError_eq_scaled_noise_of_aligned`, `gradientRecoveryError_norm_sq_eq_rhs`,
  `gradientRecoveryError_eq_recovered_sub_globalGrad_of_unitNorm`,
  `gradientRecoveryError_ne_recovered_sub_globalGrad`: normalized gradient estimation error,
  exact Eq. (25) right-hand side expansion, unit-norm equivalence with
  $\widehat{\nabla F} - \nabla F$, non-unit-norm discrepancy counterexample, and exact bias
  cancellation under $\sqrt{\rho_k^{(t)}} \lvert h_k^{(t)} \rvert = \lambda$.
- `Papers.«arxiv-2102.10639».integral_norm_sq_multivariateGaussian_isotropic`, `unbiasedMSE`,
  `unbiasedMSE_eq_expected_scaled_effectiveNoise`,
  `expected_gradientRecoveryError_sq_eq_unbiasedMSE`,
  `expected_gradientRecoveryError_ne_printed_mse`, `unbiasedMSE_strictAnti`:
  expected squared gradient recovery error over thermal noise $\otimes$ `deviceDistortionLaw`,
  refutation of the printed unbiased MSE numerator on $d = 1$ and $d = 2$ channels, and strict
  anti-monotonicity in $\lambda > 0$.
- `Papers.«arxiv-2102.10639».IsPeakPowerBounded`, `alignedPower`, `peakAlignedAmplitude`,
  `alignedPower_peakPower_iff`, `alignedPower_peakPower_iff_le_peakAlignedAmplitude`,
  `peakAlignedAmplitude_unconstrained_optimal`,
  `heterogeneous_kappa_weakest_channel_not_peakPowerBounded`,
  `homogeneous_kappa_weakest_channel_iff`: per-device peak power constraint, concrete peak-limited
  amplitude $\tilde{\lambda}^{(t)}$, unconstrained MSE optimality, heterogeneous-$\kappa_k$
  counterexample, and homogeneous-$\kappa$ weakest-channel reduction.

## Source correspondence

From `CAMAD_v1.tex` (`arXiv:2102.10639v2`, Section IV,
compiled Eqs. (25)–(26) and (28)–(31)):

- Eqs. (25), (28)–(29) (`\label{eq:MSE}`, `\label{eq:no_bias}`, `\label{eq:MSE_nobias}`,
  lines 410–417, 429–437): `gradientRecoveryError`, `IsGradientAligned`,
  `gradientRecoveryError_eq_scaled_noise_of_aligned`, `gradientRecoveryError_norm_sq_eq_rhs`,
  `gradientRecoveryError_eq_recovered_sub_globalGrad_of_unitNorm`,
  `gradientRecoveryError_ne_recovered_sub_globalGrad`,
  `integral_norm_sq_multivariateGaussian_isotropic`, `unbiasedMSE`,
  `unbiasedMSE_eq_expected_scaled_effectiveNoise`,
  `expected_gradientRecoveryError_sq_eq_unbiasedMSE`,
  `expected_gradientRecoveryError_ne_printed_mse`, `unbiasedMSE_strictAnti`.
- Eqs. (26), (30)–(31) (`\label{eq:MaxPower}`, `\label{eq:Opt_Pow_noPriv}`, line 444,
  lines 418–421, 439–449): `IsPeakPowerBounded`, `alignedPower`, `peakAlignedAmplitude`,
  `alignedPower_peakPower_iff`, `alignedPower_peakPower_iff_le_peakAlignedAmplitude`,
  `peakAlignedAmplitude_unconstrained_optimal`,
  `heterogeneous_kappa_weakest_channel_not_peakPowerBounded`,
  `homogeneous_kappa_weakest_channel_iff`.

## Formalization notes

- **Eq. (25) (`\label{eq:MSE}`, line 412)**: subtracts normalized gradient directions
  $\sum_{k=1}^K \boldsymbol{g}_k^{(t)} / \lVert \boldsymbol{g}_k^{(t)} \rVert$ rather than
  local empirical gradients $\nabla F_k(\boldsymbol{\theta}^{(t)}) =
  \boldsymbol{g}_k^{(t)} / \lvert \mathcal{B}_k \rvert$; this coincides with
  $\widehat{\nabla F}(\boldsymbol{\theta}^{(t)}) - \nabla F(\boldsymbol{\theta}^{(t)})$
  when $\lVert \nabla F_k(\boldsymbol{\theta}^{(t)}) \rVert = 1$
  (`gradientRecoveryError_eq_recovered_sub_globalGrad_of_unitNorm`) and differs in general
  when local gradients are unnormalized (`gradientRecoveryError_ne_recovered_sub_globalGrad`).
- **Eq. (29) (`\label{eq:MSE_nobias}`, line 436)**: prints numerator
  $N_0 + \sum_{k=1}^K \kappa_k \lambda^{(t)}$ instead of
  $d\bigl(N_0 + \sum_{k=1}^K \kappa_k (\lambda^{(t)})^2\bigr)$
  (`expected_gradientRecoveryError_sq_eq_unbiasedMSE`,
  `expected_gradientRecoveryError_ne_printed_mse`).
- **Eqs. (30)–(31) (`\label{eq:Opt_Pow_noPriv}` & line 445)**: selects
  $j = \mathrm{arg\,min}_k \lvert h_k^{(t)} \rvert$, which can violate peak power when
  $\kappa_k$ varies across devices (`heterogeneous_kappa_weakest_channel_not_peakPowerBounded`),
  and coincides with $\mathrm{arg\,min}_k \frac{\lvert h_k^{(t)} \rvert^2}{1 + \kappa_k}$
  when $\kappa_k \equiv \kappa$ (`homogeneous_kappa_weakest_channel_iff`).
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2102_10639

public section

/-! ### Gradient recovery, alignment, and unbiased MSE -/

section GradientRecoveryMSE

/-- Server gradient estimation error
$\widehat{\nabla F}(\boldsymbol{\theta}^{(t)}) - \frac{1}{K} \sum_{k=1}^K
\frac{\boldsymbol{g}_k^{(t)}}{\lVert \boldsymbol{g}_k^{(t)} \rVert}$ for normalized local gradients
with server normalization factor $\xi$. -/
@[expose] noncomputable def gradientRecoveryError {K d : ℕ} (ρ_t hAbs_t : Fin K → ℝ)
    (g_t e_t : Fin K → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (ξ : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  recoveredGradient K d ξ
      (receivedSignal hAbs_t (fun k ↦ transmittedSignal (ρ_t k) (g_t k) (e_t k)) w) -
    (K : ℝ)⁻¹ • ∑ k : Fin K, ‖g_t k‖⁻¹ • g_t k

/-- Unfolding formula for `gradientRecoveryError`. -/
lemma gradientRecoveryError_def {K d : ℕ} (ρ_t hAbs_t : Fin K → ℝ)
    (g_t e_t : Fin K → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (ξ : ℝ) :
    gradientRecoveryError ρ_t hAbs_t g_t e_t w ξ =
      recoveredGradient K d ξ
          (receivedSignal hAbs_t (fun k ↦ transmittedSignal (ρ_t k) (g_t k) (e_t k)) w) -
        (K : ℝ)⁻¹ • ∑ k : Fin K, ‖g_t k‖⁻¹ • g_t k := rfl

/-- Gradient alignment condition $\sqrt{\rho_k^{(t)}} \lvert h_k^{(t)} \rvert = \lambda$ across all
$K$ edge devices. -/
@[expose] def IsGradientAligned {K : ℕ} (ρ_t hAbs_t : Fin K → ℝ) (lam : ℝ) : Prop :=
  ∀ k : Fin K, Real.sqrt (ρ_t k) * hAbs_t k = lam

/-- Unfolding characterization of `IsGradientAligned`. -/
@[simp] lemma isGradientAligned_iff {K : ℕ} (ρ_t hAbs_t : Fin K → ℝ) (lam : ℝ) :
    IsGradientAligned ρ_t hAbs_t lam ↔ ∀ k : Fin K, Real.sqrt (ρ_t k) * hAbs_t k = lam := Iff.rfl

/-- Under gradient alignment $\sqrt{\rho_k^{(t)}} \lvert h_k^{(t)} \rvert = \lambda > 0$ with
nonzero gradients $\boldsymbol{g}_k^{(t)} \neq \mathbf{0}$ and $\xi = \lambda$, the deterministic
signal bias cancels identically and the recovery error equals
$\frac{1}{K \lambda} \boldsymbol{w}_{\mathrm{eff}}^{(t)}$. -/
theorem gradientRecoveryError_eq_scaled_noise_of_aligned {K d : ℕ}
    {ρ_t hAbs_t : Fin K → ℝ} (hρ : ∀ k, 0 ≤ ρ_t k)
    {g_t e_t : Fin K → EuclideanSpace ℝ (Fin d)} (hg : ∀ k, g_t k ≠ 0)
    (w : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    (hAlign : IsGradientAligned ρ_t hAbs_t lam) :
    gradientRecoveryError ρ_t hAbs_t g_t e_t w lam =
      ((K : ℝ) * lam)⁻¹ • effectiveNoise hAbs_t e_t w := by
  rw [gradientRecoveryError_def, recoveredGradient_def,
    receivedSignal_eq_signal_plus_effectiveNoise, smul_add, smul_add,
    add_sub_right_comm, ← smul_sub, Finset.smul_sum, ← Finset.sum_sub_distrib]
  have hzero :
      (∑ k : Fin K,
        (lam⁻¹ • ((amplitudeScale (ρ_t k) ‖g_t k‖ * hAbs_t k) • g_t k) -
          ‖g_t k‖⁻¹ • g_t k)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hgn : 0 < ‖g_t k‖ := norm_pos_iff.mpr (hg k)
    have hcoeff : amplitudeScale (ρ_t k) ‖g_t k‖ * hAbs_t k = lam * ‖g_t k‖⁻¹ := by
      calc
        amplitudeScale (ρ_t k) ‖g_t k‖ * hAbs_t k
          = (amplitudeScale (ρ_t k) ‖g_t k‖ * ‖g_t k‖) * hAbs_t k * ‖g_t k‖⁻¹ := by
              field_simp [hgn.ne']
        _ = (Real.sqrt (ρ_t k) * hAbs_t k) * ‖g_t k‖⁻¹ := by
              rw [amplitudeScale_mul_norm (hρ k) hgn]
        _ = lam * ‖g_t k‖⁻¹ := by rw [hAlign k]
    rw [hcoeff, smul_smul, inv_mul_cancel_left₀ hlam.ne', sub_self]
  rw [hzero, smul_zero, zero_add, smul_smul, mul_inv]

/-- Algebraic identity matching Eq. (25) right-hand side: for any $\rho_k^{(t)} \ge 0$, nonzero
vectors $\boldsymbol{g}_k^{(t)} \neq \mathbf{0}$, and $\xi \in \mathbb{R}$,
$$\lVert \mathrm{gradientRecoveryError} \rVert^2 =
\frac{1}{K^2} \left\lVert \sum_{k=1}^K \frac{\sqrt{\rho_k^{(t)}} \lvert h_k^{(t)} \rvert
\boldsymbol{g}_k^{(t)}}{\xi \lVert \boldsymbol{g}_k^{(t)} \rVert} +
\frac{\boldsymbol{w}_{\mathrm{eff}}^{(t)}}{\xi} -
\sum_{k=1}^K \frac{\boldsymbol{g}_k^{(t)}}
{\lVert \boldsymbol{g}_k^{(t)} \rVert} \right\rVert^2.$$ -/
theorem gradientRecoveryError_norm_sq_eq_rhs {K d : ℕ}
    {ρ_t hAbs_t : Fin K → ℝ} (hρ : ∀ k, 0 ≤ ρ_t k)
    {g_t e_t : Fin K → EuclideanSpace ℝ (Fin d)} (hg : ∀ k, g_t k ≠ 0)
    (w : EuclideanSpace ℝ (Fin d)) (ξ : ℝ) :
    ‖gradientRecoveryError ρ_t hAbs_t g_t e_t w ξ‖ ^ 2 =
      ((K : ℝ) ^ 2)⁻¹ *
        ‖(∑ k : Fin K, ((Real.sqrt (ρ_t k) * hAbs_t k) / (ξ * ‖g_t k‖)) • g_t k) +
            ξ⁻¹ • effectiveNoise hAbs_t e_t w -
          ∑ k : Fin K, ‖g_t k‖⁻¹ • g_t k‖ ^ 2 := by
  have hvec : gradientRecoveryError ρ_t hAbs_t g_t e_t w ξ =
      (K : ℝ)⁻¹ • ((∑ k : Fin K,
          ((Real.sqrt (ρ_t k) * hAbs_t k) / (ξ * ‖g_t k‖)) • g_t k) +
        ξ⁻¹ • effectiveNoise hAbs_t e_t w - ∑ k : Fin K, ‖g_t k‖⁻¹ • g_t k) := by
    rw [gradientRecoveryError_def, recoveredGradient_def,
      receivedSignal_eq_signal_plus_effectiveNoise, ← smul_sub, smul_add, Finset.smul_sum]
    congr 3
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hgn : 0 < ‖g_t k‖ := norm_pos_iff.mpr (hg k)
    rw [smul_smul]
    congr 1
    by_cases hξ : ξ = 0
    · simp [hξ]
    · calc
        ξ⁻¹ * (amplitudeScale (ρ_t k) ‖g_t k‖ * hAbs_t k)
          = (amplitudeScale (ρ_t k) ‖g_t k‖ * ‖g_t k‖) * hAbs_t k / (ξ * ‖g_t k‖) := by
              field_simp [hξ, hgn.ne']
        _ = (Real.sqrt (ρ_t k) * hAbs_t k) / (ξ * ‖g_t k‖) := by
              rw [amplitudeScale_mul_norm (hρ k) hgn]
  rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]

/-- Exact Eq. (25) LHS-to-RHS equality when local datasets are nonempty and local empirical
gradients have unit Euclidean norm ($\lVert \nabla F_k(\boldsymbol{\theta}) \rVert = 1$): with
$\boldsymbol{g}_k^{(t)} = \mathrm{scaledLocalGrad}\,\nabla F\,\mathcal{B}_k\,\boldsymbol{\theta}$,
`gradientRecoveryError` equals $\widehat{\nabla F}(\boldsymbol{\theta}) -
\nabla F(\boldsymbol{\theta})$ and its squared norm equals the Eq. (25) right-hand side. -/
theorem gradientRecoveryError_eq_recovered_sub_globalGrad_of_unitNorm {K d : ℕ} {Sample : Type*}
    (gradF : EuclideanSpace ℝ (Fin d) → Sample → EuclideanSpace ℝ (Fin d))
    (D : Fin K → Finset Sample) (θ : EuclideanSpace ℝ (Fin d))
    (hD : ∀ k : Fin K, (D k).Nonempty)
    (hUnit : ∀ k : Fin K, ‖localGrad gradF (D k) θ‖ = 1)
    {ρ_t hAbs_t : Fin K → ℝ} (hρ : ∀ k, 0 ≤ ρ_t k)
    (e_t : Fin K → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (ξ : ℝ) :
    let g_t : Fin K → EuclideanSpace ℝ (Fin d) := fun k ↦ scaledLocalGrad gradF (D k) θ
    gradientRecoveryError ρ_t hAbs_t g_t e_t w ξ =
        recoveredGradient K d ξ
            (receivedSignal hAbs_t (fun k ↦ transmittedSignal (ρ_t k) (g_t k) (e_t k)) w) -
          globalGrad gradF D θ ∧
      ‖recoveredGradient K d ξ
          (receivedSignal hAbs_t (fun k ↦ transmittedSignal (ρ_t k) (g_t k) (e_t k)) w) -
        globalGrad gradF D θ‖ ^ 2 =
        ((K : ℝ) ^ 2)⁻¹ *
          ‖(∑ k : Fin K, ((Real.sqrt (ρ_t k) * hAbs_t k) / (ξ * ‖g_t k‖)) • g_t k) +
              ξ⁻¹ • effectiveNoise hAbs_t e_t w -
            ∑ k : Fin K, ‖g_t k‖⁻¹ • g_t k‖ ^ 2 := by
  intro g_t
  have hnorm_g : ∀ k : Fin K, ‖g_t k‖ = ((D k).card : ℝ) := fun k ↦ by
    dsimp [g_t]
    rw [scaledLocalGrad_def, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), hUnit k, mul_one]
  have hunit_eq : ∀ k : Fin K, ‖g_t k‖⁻¹ • g_t k = localGrad gradF (D k) θ := fun k ↦ by
    have hc : ((D k).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hD k).card_pos.ne'
    dsimp [g_t]
    rw [hnorm_g k, scaledLocalGrad_def, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hvec :
      gradientRecoveryError ρ_t hAbs_t g_t e_t w ξ =
        recoveredGradient K d ξ
            (receivedSignal hAbs_t (fun k ↦ transmittedSignal (ρ_t k) (g_t k) (e_t k)) w) -
          globalGrad gradF D θ := by
    rw [gradientRecoveryError_def, globalGrad_def]
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ hunit_eq k
  have hg_ne : ∀ k : Fin K, g_t k ≠ 0 := fun k ↦ by
    have hc : (0 : ℝ) < (D k).card := Nat.cast_pos.mpr (hD k).card_pos
    rw [← norm_pos_iff, hnorm_g k]
    exact hc
  refine ⟨hvec, ?_⟩
  rw [← hvec]
  exact gradientRecoveryError_norm_sq_eq_rhs hρ hg_ne w ξ

/-- Counterexample showing that Eq. (25)'s unit-normalized error `gradientRecoveryError`
does not equal $\widehat{\nabla F} - \nabla F$ when local gradients do not have unit norm: for
$K = 1, d = 1$ with $\nabla F_0(\boldsymbol{\theta}) = 2 e_0$, $\rho_0 = \lvert h_0 \rvert =
\xi = 1$, and zero noise, $\lVert \widehat{\nabla F} - \nabla F \rVert^2 = 1 \neq 0 =
\lVert \mathrm{gradientRecoveryError} \rVert^2$. -/
theorem gradientRecoveryError_ne_recovered_sub_globalGrad :
    let gradF : EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ EuclideanSpace.single 0 (2 : ℝ)
    let D : Fin 1 → Finset Bool := fun _ ↦ {true}
    let θ : EuclideanSpace ℝ (Fin 1) := 0
    let g_t : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun k ↦ scaledLocalGrad gradF (D k) θ
    let ρ_t : Fin 1 → ℝ := fun _ ↦ 1
    let hAbs_t : Fin 1 → ℝ := fun _ ↦ 1
    let e_t : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let w : EuclideanSpace ℝ (Fin 1) := 0
    let ξ : ℝ := 1
    let y := receivedSignal hAbs_t (fun k ↦ transmittedSignal (ρ_t k) (g_t k) (e_t k)) w
    ‖recoveredGradient 1 1 ξ y - globalGrad gradF D θ‖ ^ 2 = 1 ∧
      ‖gradientRecoveryError ρ_t hAbs_t g_t e_t w ξ‖ ^ 2 = 0 := by
  intro gradF D θ g_t ρ_t hAbs_t e_t w ξ y
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have h2e₀ : EuclideanSpace.single 0 (2 : ℝ) = (2 : ℝ) • e₀ := by
    ext i; fin_cases i; simp [e₀]
  have hloc : localGrad gradF (D 0) θ = (2 : ℝ) • e₀ := by
    rw [localGrad_def]
    dsimp [D, gradF]
    simp only [Finset.card_singleton, Nat.cast_one, inv_one, Finset.sum_singleton, one_smul]
    exact h2e₀
  have hg0 : g_t 0 = (2 : ℝ) • e₀ := by
    dsimp [g_t]
    rw [scaledLocalGrad_def, hloc]
    dsimp [D]
    simp
  have hg_norm : ‖g_t 0‖ = 2 := by
    rw [hg0, norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
  have hy : y = e₀ := by
    dsimp [y]
    rw [receivedSignal_def, Fin.sum_univ_one, transmittedSignal_def, amplitudeScale_def, hg_norm]
    dsimp [ρ_t, hAbs_t, e_t, w]
    rw [hg0, smul_smul]
    have h4 : Real.sqrt (1 / (2 : ℝ) ^ 2) = 1 / 2 := by
      rw [show (1 / (2 : ℝ) ^ 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    simp
  have hrec : recoveredGradient 1 1 ξ y = e₀ := by
    rw [recoveredGradient_def, hy]
    dsimp [ξ]
    simp
  have hglob : globalGrad gradF D θ = (2 : ℝ) • e₀ := by
    rw [globalGrad_def, Fin.sum_univ_one, hloc]
    simp
  have hAlign : IsGradientAligned ρ_t hAbs_t ξ := fun _ ↦ by
    dsimp [ρ_t, hAbs_t, ξ]
    simp
  have hg_ne : ∀ k : Fin 1, g_t k ≠ 0 := fun k hk ↦ by
    rw [Fin.fin_one_eq_zero k] at hk
    have h0 : ‖g_t 0‖ = 0 := by rw [hk, norm_zero]
    linarith [hg_norm]
  constructor
  · rw [hrec, hglob]
    have hdiff : e₀ - (2 : ℝ) • e₀ = (-1 : ℝ) • e₀ := by module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul, he₀_norm, one_pow]
  · rw [gradientRecoveryError_eq_scaled_noise_of_aligned (fun _ ↦ by norm_num [ρ_t])
      hg_ne w (by norm_num [ξ]) hAlign, effectiveNoise_def]
    dsimp [w, e_t]
    simp

private lemma integral_coord_sq_stdGaussian {d : ℕ} (i : Fin d) :
    (∫ g : EuclideanSpace ℝ (Fin d), (g.ofLp i) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = 1 := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
  have hL_apply : ∀ g : EuclideanSpace ℝ (Fin d), L g = g.ofLp i := fun g ↦ by
    simp [L, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have hL_norm : ‖L‖ = 1 := by
    rw [innerSL_apply_norm, PiLp.norm_single, norm_one]
  have hvar := variance_dual_stdGaussian (E := EuclideanSpace ℝ (Fin d)) L
  rw [variance_eq_integral L.continuous.aemeasurable, integral_strongDual_stdGaussian,
    hL_norm] at hvar
  simpa [hL_apply] using hvar

/-- Expected squared Euclidean norm under an isotropic $d$-dimensional Gaussian
$\mathcal{N}(\mathbf{0}, \sigma^2 \mathbf{I}_d)$:
$$\int_{\mathbb{R}^d} \lVert \boldsymbol{w} \rVert^2 \,
\mathrm{d}\mathcal{N}(\mathbf{0}, \sigma^2 \mathbf{I}_d)(\boldsymbol{w}) = d \, \sigma^2.$$ -/
theorem integral_norm_sq_multivariateGaussian_isotropic (d : ℕ) {σ2 : ℝ} (hσ2 : 0 ≤ σ2) :
    ∫ w : EuclideanSpace ℝ (Fin d), ‖w‖ ^ 2 ∂
      multivariateGaussian 0 (σ2 • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (d : ℝ) * σ2 := by
  have hlin := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one
    (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt σ2)
  simp only [zero_add, smul_zero, multivariateGaussian_zero_one] at hlin
  have hsq : Real.sqrt σ2 ^ 2 = σ2 := Real.sq_sqrt hσ2
  rw [hsq] at hlin
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ 2) := by fun_prop
  rw [← hlin, integral_map (by fun_prop) hcont.aestronglyMeasurable]
  have hexpand : ∀ g : EuclideanSpace ℝ (Fin d),
      ‖Real.sqrt σ2 • g‖ ^ 2 = ∑ i : Fin d, σ2 * (g.ofLp i) ^ 2 := fun g ↦ by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg σ2), mul_pow, hsq,
      PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq]
  simp_rw [hexpand]
  have hint_sq : ∀ i : Fin d,
      Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ (g.ofLp i) ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    intro i
    by_contra hnot
    have hzero : (∫ g : EuclideanSpace ℝ (Fin d), (g.ofLp i) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = 0 := integral_undef hnot
    linarith [integral_coord_sq_stdGaussian i]
  have hint_coord : ∀ i : Fin d,
      Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ σ2 * (g.ofLp i) ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun i ↦ (hint_sq i).const_mul σ2
  have hsum_int : ∀ s : Finset (Fin d),
      Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ s, σ2 * (g.ofLp i) ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      (∫ g : EuclideanSpace ℝ (Fin d), ∑ i ∈ s, σ2 * (g.ofLp i) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∑ i ∈ s, ∫ g : EuclideanSpace ℝ (Fin d), σ2 * (g.ofLp i) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨by simp, by simp⟩
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hint_coord a).add ih.1,
        by rw [integral_add (hint_coord a) ih.1, ih.2]⟩
  rw [(hsum_int Finset.univ).2]
  have hterm : ∀ i : Fin d,
      (∫ g : EuclideanSpace ℝ (Fin d), σ2 * (g.ofLp i) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = σ2 := fun i ↦ by
    rw [integral_const_mul, integral_coord_sq_stdGaussian i, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Closed-form unbiased mean squared error under gradient alignment
$\sqrt{\rho_k^{(t)}} \lvert h_k^{(t)} \rvert = \lambda$:
$$\mathrm{MSE}^{(t)}(\lambda) =
\frac{d \left(N_0 + \sum_{k=1}^K \kappa_k \lambda^2\right)}{K^2 \lambda^2}.$$ -/
@[expose] noncomputable def unbiasedMSE (d K : ℕ) (N₀ : ℝ) (κ : Fin K → ℝ) (lam : ℝ) : ℝ :=
  (d : ℝ) * (N₀ + ∑ k : Fin K, κ k * lam ^ 2) / ((K : ℝ) ^ 2 * lam ^ 2)

/-- Unfolding formula for `unbiasedMSE`. -/
lemma unbiasedMSE_def (d K : ℕ) (N₀ : ℝ) (κ : Fin K → ℝ) (lam : ℝ) :
    unbiasedMSE d K N₀ κ lam =
      (d : ℝ) * (N₀ + ∑ k : Fin K, κ k * lam ^ 2) / ((K : ℝ) ^ 2 * lam ^ 2) := rfl

/-- Exact expectation identity proving that `unbiasedMSE` equals
$\mathbb{E}[\lVert \boldsymbol{w}_{\mathrm{eff}}^{(t)} / (K \lambda) \rVert^2]$ when
$\sqrt{\rho_k^{(t)}} \lvert h_k^{(t)} \rvert = \lambda$. -/
theorem unbiasedMSE_eq_expected_scaled_effectiveNoise {K T : ℕ} (d : ℕ)
    (C : FadingUplinkChannel K T) (t : Fin T) {lam : ℝ}
    (hAlign : IsGradientAligned (C.ρ t) (C.hAbs t) lam) :
    (∫ w : EuclideanSpace ℝ (Fin d), ‖((K : ℝ) * lam)⁻¹ • w‖ ^ 2 ∂
      multivariateGaussian 0 ((effectiveNoiseStd C t) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      unbiasedMSE d K C.N₀ C.κ lam := by
  have hnorm_sq : ∀ w : EuclideanSpace ℝ (Fin d),
      ‖((K : ℝ) * lam)⁻¹ • w‖ ^ 2 = (((K : ℝ) * lam)⁻¹) ^ 2 * ‖w‖ ^ 2 := fun w ↦ by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hnorm_sq, integral_const_mul]
  rw [integral_norm_sq_multivariateGaussian_isotropic d (sq_nonneg _), effectiveNoiseStd_sq]
  have hsum : (∑ k : Fin K, C.κ k * C.ρ t k * (C.hAbs t k) ^ 2) =
      ∑ k : Fin K, C.κ k * lam ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsq : C.ρ t k * (C.hAbs t k) ^ 2 = lam ^ 2 := by
      calc
        C.ρ t k * (C.hAbs t k) ^ 2
          = (Real.sqrt (C.ρ t k) * C.hAbs t k) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (C.hρ_nonneg t k)]
        _ = lam ^ 2 := by rw [hAlign k]
    rw [mul_assoc, hsq]
  rw [hsum]
  unfold unbiasedMSE
  ring

/-- End-to-end MSE identity chaining `effectiveNoiseLaw_eq_multivariateGaussian`,
`gradientRecoveryError_eq_scaled_noise_of_aligned`, and
`unbiasedMSE_eq_expected_scaled_effectiveNoise`: under gradient alignment with $\lambda > 0$ and
nonzero local gradients, the expected squared recovery error over receiver thermal noise
$\mathcal{N}(\mathbf{0}, N_0 \mathbf{I}_d)$ and independent per-device distortion
`deviceDistortionLaw` equals `unbiasedMSE d K C.N₀ C.κ lam`. -/
theorem expected_gradientRecoveryError_sq_eq_unbiasedMSE {K T d : ℕ}
    (C : FadingUplinkChannel K T) (t : Fin T)
    {g_t : Fin K → EuclideanSpace ℝ (Fin d)} (hg : ∀ k, g_t k ≠ 0)
    {lam : ℝ} (hlam : 0 < lam)
    (hAlign : IsGradientAligned (C.ρ t) (C.hAbs t) lam) :
    (∫ p : EuclideanSpace ℝ (Fin d) × (Fin K → EuclideanSpace ℝ (Fin d)),
        ‖gradientRecoveryError (C.ρ t) (C.hAbs t) g_t p.2 p.1 lam‖ ^ 2 ∂
          ((multivariateGaussian 0 (C.N₀ • (1 : Matrix (Fin d) (Fin d) ℝ))).prod
            (deviceDistortionLaw d (fun k ↦ C.κ k * C.ρ t k)))) =
      unbiasedMSE d K C.N₀ C.κ lam := by
  have hpoint : ∀ p : EuclideanSpace ℝ (Fin d) × (Fin K → EuclideanSpace ℝ (Fin d)),
      ‖gradientRecoveryError (C.ρ t) (C.hAbs t) g_t p.2 p.1 lam‖ ^ 2 =
        ‖((K : ℝ) * lam)⁻¹ • effectiveNoise (C.hAbs t) p.2 p.1‖ ^ 2 := fun p ↦ by
    rw [gradientRecoveryError_eq_scaled_noise_of_aligned (C.hρ_nonneg t) hg p.1 hlam hAlign]
  simp_rw [hpoint]
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖((K : ℝ) * lam)⁻¹ • w‖ ^ 2) := by
    fun_prop
  rw [← integral_map (measurable_effectiveNoise (C.hAbs t)).aemeasurable
    hcont.aestronglyMeasurable, effectiveNoiseLaw_eq_multivariateGaussian d C t,
    unbiasedMSE_eq_expected_scaled_effectiveNoise d C t hAlign]

/-- Counterexample evaluated directly on the Gaussian expectation of `gradientRecoveryError` on a
concrete `FadingUplinkChannel`: for $K = 1, T = 1, N_0 = 1, \kappa_0 = 1/2, \lvert h_0 \rvert = 1,
\rho_0 = 16, \lambda = 4$, the printed expression $(N_0 + \sum_k \kappa_k \lambda)/(K^2 \lambda^2)$
evaluates to $3/16$, whereas the actual expected squared recovery error equals $9/16$ at $d = 1$
(missing $\lambda$ factor) and $9/8$ at $d = 2$ (missing both $\lambda$ and dimension $d$). -/
theorem expected_gradientRecoveryError_ne_printed_mse :
    let C : FadingUplinkChannel 1 1 :=
      { ρ := fun _ _ ↦ 16
        hAbs := fun _ _ ↦ 1
        κ := fun _ ↦ 1 / 2
        N₀ := 1
        hρ_nonneg := fun _ _ ↦ by norm_num
        hhAbs_nonneg := fun _ _ ↦ by norm_num
        hκ_nonneg := fun _ ↦ by norm_num
        hκ_lt_one := fun _ ↦ by norm_num
        hN₀_pos := by norm_num }
    let lam : ℝ := 4
    let g₁ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
    let g₂ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
    let printed : ℝ := (C.N₀ + ∑ k : Fin 1, C.κ k * lam) / ((1 : ℝ) ^ 2 * lam ^ 2)
    IsGradientAligned (C.ρ 0) (C.hAbs 0) lam ∧
      printed = 3 / 16 ∧
      (∫ p : EuclideanSpace ℝ (Fin 1) × (Fin 1 → EuclideanSpace ℝ (Fin 1)),
        ‖gradientRecoveryError (C.ρ 0) (C.hAbs 0) g₁ p.2 p.1 lam‖ ^ 2 ∂
          ((multivariateGaussian 0 (C.N₀ • (1 : Matrix (Fin 1) (Fin 1) ℝ))).prod
            (deviceDistortionLaw 1 (fun k ↦ C.κ k * C.ρ 0 k)))) = 9 / 16 ∧
      (∫ p : EuclideanSpace ℝ (Fin 2) × (Fin 1 → EuclideanSpace ℝ (Fin 2)),
        ‖gradientRecoveryError (C.ρ 0) (C.hAbs 0) g₂ p.2 p.1 lam‖ ^ 2 ∂
          ((multivariateGaussian 0 (C.N₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ))).prod
            (deviceDistortionLaw 2 (fun k ↦ C.κ k * C.ρ 0 k)))) = 9 / 8 := by
  intro C lam g₁ g₂ printed
  have hAlign : IsGradientAligned (C.ρ 0) (C.hAbs 0) lam := by
    intro k
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp [C, lam, h16]
  have hg₁ : ∀ k : Fin 1, g₁ k ≠ 0 := fun k h ↦ by
    have h0 : ‖g₁ k‖ = 0 := by simp [h]
    dsimp [g₁] at h0
    rw [PiLp.norm_single, norm_one] at h0
    norm_num at h0
  have hg₂ : ∀ k : Fin 1, g₂ k ≠ 0 := fun k h ↦ by
    have h0 : ‖g₂ k‖ = 0 := by simp [h]
    dsimp [g₂] at h0
    rw [PiLp.norm_single, norm_one] at h0
    norm_num at h0
  refine ⟨hAlign, by norm_num [printed, C, lam], ?_, ?_⟩
  · rw [expected_gradientRecoveryError_sq_eq_unbiasedMSE C 0 hg₁ (by norm_num) hAlign]
    norm_num [unbiasedMSE, C, lam]
  · rw [expected_gradientRecoveryError_sq_eq_unbiasedMSE C 0 hg₂ (by norm_num) hAlign]
    norm_num [unbiasedMSE, C, lam]

/-- Strict anti-monotonicity of `unbiasedMSE` in $\lambda > 0$ whenever $d \ge 1$, $K \ge 1$, and
$N_0 > 0$: increasing the aligned signal amplitude $\lambda$ strictly decreases MSE. -/
theorem unbiasedMSE_strictAnti {d K : ℕ} (hd : 0 < d) (hK : 0 < K)
    {N₀ : ℝ} (hN₀ : 0 < N₀) {κ : Fin K → ℝ}
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlt : lam₁ < lam₂) :
    unbiasedMSE d K N₀ κ lam₂ < unbiasedMSE d K N₀ κ lam₁ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hK2_pos : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hK)
  have hlam₂ : 0 < lam₂ := lt_trans hlam₁ hlt
  have hdecomp : ∀ l : ℝ, l ≠ 0 →
      unbiasedMSE d K N₀ κ l =
        ((d : ℝ) / (K : ℝ) ^ 2) * (N₀ / l ^ 2 + ∑ k : Fin K, κ k) := fun l hl ↦ by
    unfold unbiasedMSE
    field_simp [hK2_pos.ne', hl]
    rw [← Finset.sum_mul]
    ring
  rw [hdecomp lam₂ hlam₂.ne', hdecomp lam₁ hlam₁.ne']
  have hdiv : N₀ / lam₂ ^ 2 < N₀ / lam₁ ^ 2 :=
    div_lt_div_of_pos_left hN₀ (sq_pos_of_pos hlam₁)
      (sq_lt_sq.mpr (by rw [abs_of_pos hlam₁, abs_of_pos hlam₂]; exact hlt))
  have hadd : N₀ / lam₂ ^ 2 + ∑ k : Fin K, κ k < N₀ / lam₁ ^ 2 + ∑ k : Fin K, κ k := by
    linarith
  exact mul_lt_mul_of_pos_left hadd (div_pos hd_pos hK2_pos)

end GradientRecoveryMSE

/-! ### Peak power constraint, concrete $\tilde{\lambda}^{(t)}$, and unconstrained optimality -/

section PeakPowerConstraint

/-- Per-device peak transmit power constraint $(1 + \kappa_k) \rho_k^{(t)} \le \rho_{\max}$ across
all rounds and edge devices. -/
@[expose] def IsPeakPowerBounded {K T : ℕ} (C : FadingUplinkChannel K T) (ρ_max : ℝ) : Prop :=
  ∀ (t : Fin T) (k : Fin K), (1 + C.κ k) * C.ρ t k ≤ ρ_max

/-- Unfolding characterization of `IsPeakPowerBounded`. -/
@[simp] lemma isPeakPowerBounded_iff {K T : ℕ} (C : FadingUplinkChannel K T) (ρ_max : ℝ) :
    IsPeakPowerBounded C ρ_max ↔ ∀ (t : Fin T) (k : Fin K), (1 + C.κ k) * C.ρ t k ≤ ρ_max :=
  Iff.rfl

/-- Channel-inversion power allocation
$\rho_k^{(t)}(\lambda) = \lambda^2 / \lvert h_k^{(t)} \rvert^2$ achieving gradient alignment
$\sqrt{\rho_k^{(t)}} \lvert h_k^{(t)} \rvert = \lambda$ for $\lambda \ge 0$ and
$\lvert h_k^{(t)} \rvert > 0$. -/
@[expose] noncomputable def alignedPower (h_kt lam : ℝ) : ℝ :=
  lam ^ 2 / h_kt ^ 2

/-- Unfolding formula for `alignedPower`. -/
lemma alignedPower_def (h_kt lam : ℝ) :
    alignedPower h_kt lam = lam ^ 2 / h_kt ^ 2 := rfl

/-- Verification that `alignedPower` satisfies
$\sqrt{\rho_k^{(t)}} \lvert h_k^{(t)} \rvert = \lambda$ for $\lambda \ge 0$ and
$\lvert h_k^{(t)} \rvert > 0$. -/
lemma sqrt_alignedPower_mul_hAbs {h_kt lam : ℝ} (hh : 0 < h_kt) (hlam : 0 ≤ lam) :
    Real.sqrt (alignedPower h_kt lam) * h_kt = lam := by
  rw [alignedPower, Real.sqrt_div (sq_nonneg lam), Real.sqrt_sq hlam, Real.sqrt_sq hh.le,
    div_mul_cancel₀ _ hh.ne']

/-- Exact peak-power feasibility characterization for aligned power control:
$(1 + \kappa_k) (\lambda^2 / \lvert h_k^{(t)} \rvert^2) \le \rho_{\max}$ holds for all $k$ if and
only if $\lambda^2 \le \frac{\rho_{\max} \lvert h_k^{(t)} \rvert^2}{1 + \kappa_k}$ for all $k$. -/
theorem alignedPower_peakPower_iff {K : ℕ} {hAbs_t κ : Fin K → ℝ}
    (hh : ∀ k, 0 < hAbs_t k) (hκ : ∀ k, 0 ≤ κ k) (ρ_max lam : ℝ) :
    (∀ k : Fin K, (1 + κ k) * alignedPower (hAbs_t k) lam ≤ ρ_max) ↔
      ∀ k : Fin K, lam ^ 2 ≤ ρ_max * (hAbs_t k) ^ 2 / (1 + κ k) := by
  refine forall_congr' fun k ↦ ?_
  have hh2 : 0 < (hAbs_t k) ^ 2 := sq_pos_of_pos (hh k)
  have h1κ : 0 < 1 + κ k := by linarith [hκ k]
  unfold alignedPower
  have heq : (1 + κ k) * (lam ^ 2 / (hAbs_t k) ^ 2) =
      lam ^ 2 * (1 + κ k) / (hAbs_t k) ^ 2 := by ring
  rw [heq, le_div_iff₀ h1κ, div_le_iff₀ hh2]

/-- Concrete peak-power-limited aligned signal amplitude
$\tilde{\lambda}^{(t)} = \sqrt{\min_{k \in \mathrm{Fin}\,K}
\frac{\rho_{\max} \lvert h_k^{(t)} \rvert^2}{1 + \kappa_k}}$ for $K \ge 1$. -/
@[expose] noncomputable def peakAlignedAmplitude {K : ℕ} (hK : 0 < K)
    (ρ_max : ℝ) (hAbs_t κ : Fin K → ℝ) : ℝ :=
  Real.sqrt ((Finset.univ : Finset (Fin K)).inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
    fun k ↦ ρ_max * (hAbs_t k) ^ 2 / (1 + κ k))

/-- Unfolding formula for `peakAlignedAmplitude`. -/
lemma peakAlignedAmplitude_def {K : ℕ} (hK : 0 < K) (ρ_max : ℝ) (hAbs_t κ : Fin K → ℝ) :
    peakAlignedAmplitude hK ρ_max hAbs_t κ =
      Real.sqrt ((Finset.univ : Finset (Fin K)).inf'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
        fun k ↦ ρ_max * (hAbs_t k) ^ 2 / (1 + κ k)) := rfl

/-- Strict positivity of `peakAlignedAmplitude` when $\rho_{\max} > 0$,
$\lvert h_k^{(t)} \rvert > 0$, and $\kappa_k \ge 0$. -/
lemma peakAlignedAmplitude_pos {K : ℕ} (hK : 0 < K) {ρ_max : ℝ} (hρ_max : 0 < ρ_max)
    {hAbs_t κ : Fin K → ℝ} (hh : ∀ k, 0 < hAbs_t k) (hκ : ∀ k, 0 ≤ κ k) :
    0 < peakAlignedAmplitude hK ρ_max hAbs_t κ := by
  rw [peakAlignedAmplitude_def, Real.sqrt_pos]
  refine (Finset.lt_inf'_iff _).mpr fun k _ ↦ ?_
  have h1κ : 0 < 1 + κ k := by linarith [hκ k]
  exact div_pos (mul_pos hρ_max (sq_pos_of_pos (hh k))) h1κ

/-- For $\lambda \ge 0$ and $\rho_{\max} \ge 0$, aligned channel inversion satisfies the per-device
peak-power bound $\rho_{\max}$ if and only if $\lambda \le \tilde{\lambda}^{(t)}$. -/
theorem alignedPower_peakPower_iff_le_peakAlignedAmplitude {K : ℕ} (hK : 0 < K)
    {ρ_max : ℝ} (hρ_max : 0 ≤ ρ_max)
    {hAbs_t κ : Fin K → ℝ} (hh : ∀ k, 0 < hAbs_t k) (hκ : ∀ k, 0 ≤ κ k)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ k : Fin K, (1 + κ k) * alignedPower (hAbs_t k) lam ≤ ρ_max) ↔
      lam ≤ peakAlignedAmplitude hK ρ_max hAbs_t κ := by
  let hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
  let Smin : ℝ := (Finset.univ : Finset (Fin K)).inf' hne
    fun k ↦ ρ_max * (hAbs_t k) ^ 2 / (1 + κ k)
  have hSmin_nonneg : 0 ≤ Smin := by
    dsimp [Smin]
    refine (Finset.le_inf'_iff hne _).mpr fun k _ ↦ ?_
    have h1κ : 0 < 1 + κ k := by linarith [hκ k]
    exact div_nonneg (mul_nonneg hρ_max (sq_nonneg _)) h1κ.le
  rw [alignedPower_peakPower_iff hh hκ, peakAlignedAmplitude_def]
  change (∀ k : Fin K, lam ^ 2 ≤ ρ_max * (hAbs_t k) ^ 2 / (1 + κ k)) ↔ lam ≤ Real.sqrt Smin
  have hinf : (∀ k : Fin K, lam ^ 2 ≤ ρ_max * (hAbs_t k) ^ 2 / (1 + κ k)) ↔ lam ^ 2 ≤ Smin := by
    dsimp [Smin]
    rw [Finset.le_inf'_iff]
    exact ⟨fun h k _ ↦ h k, fun h k ↦ h k (Finset.mem_univ k)⟩
  have hsq_iff : lam ^ 2 ≤ Smin ↔ lam ≤ Real.sqrt Smin := by
    conv_lhs => rw [← Real.sq_sqrt hSmin_nonneg]
    rw [sq_le_sq, abs_of_nonneg hlam, abs_of_nonneg (Real.sqrt_nonneg Smin)]
  exact hinf.trans hsq_iff

/-- Unconstrained (no-privacy) MSE optimality of `peakAlignedAmplitude`: $\tilde{\lambda}^{(t)}$
is strictly positive, achieves gradient alignment and peak-power feasibility, and strictly
minimizes `unbiasedMSE` among all peak-power-feasible aligned amplitudes $a > 0$. -/
theorem peakAlignedAmplitude_unconstrained_optimal {d K : ℕ} (hd : 0 < d) (hK : 0 < K)
    {N₀ ρ_max : ℝ} (hN₀ : 0 < N₀) (hρ_max : 0 < ρ_max)
    {hAbs_t κ : Fin K → ℝ} (hh : ∀ k, 0 < hAbs_t k) (hκ : ∀ k, 0 ≤ κ k) :
    let lamTilde := peakAlignedAmplitude hK ρ_max hAbs_t κ
    0 < lamTilde ∧
      IsGradientAligned (fun k ↦ alignedPower (hAbs_t k) lamTilde) hAbs_t lamTilde ∧
      (∀ k : Fin K, (1 + κ k) * alignedPower (hAbs_t k) lamTilde ≤ ρ_max) ∧
      ∀ a : ℝ, 0 < a →
        (∀ k : Fin K, (1 + κ k) * alignedPower (hAbs_t k) a ≤ ρ_max) →
        unbiasedMSE d K N₀ κ lamTilde ≤ unbiasedMSE d K N₀ κ a := by
  intro lamTilde
  have hPos : 0 < lamTilde := peakAlignedAmplitude_pos hK hρ_max hh hκ
  have hAlign : IsGradientAligned (fun k ↦ alignedPower (hAbs_t k) lamTilde) hAbs_t lamTilde :=
    fun k ↦ sqrt_alignedPower_mul_hAbs (hh k) hPos.le
  have hPeak : ∀ k : Fin K, (1 + κ k) * alignedPower (hAbs_t k) lamTilde ≤ ρ_max :=
    (alignedPower_peakPower_iff_le_peakAlignedAmplitude hK hρ_max.le hh hκ hPos.le).mpr le_rfl
  refine ⟨hPos, hAlign, hPeak, fun a ha haPeak ↦ ?_⟩
  have haLe : a ≤ lamTilde :=
    (alignedPower_peakPower_iff_le_peakAlignedAmplitude hK hρ_max.le hh hκ ha.le).mp haPeak
  rcases eq_or_lt_of_le haLe with rfl | hlt
  · exact le_rfl
  · exact (unbiasedMSE_strictAnti hd hK hN₀ ha hlt).le

/-- Counterexample stated directly on `IsPeakPowerBounded` for a concrete 2-device
`FadingUplinkChannel` under heterogeneous hardware impairments: with $\rho_{\max} = 10$,
$(\lvert h_0 \rvert, \kappa_0) = (2, 0)$, and $(\lvert h_1 \rvert, \kappa_1) = (9/4, 1/2)$, device
$0$ has the weakest channel ($\lvert h_0 \rvert < \lvert h_1 \rvert$), yet allocating power from
index $j = 0$ via $\tilde{\rho}_k = \frac{\rho_{\max} \lvert h_0 \rvert^2}{(1 + \kappa_0)
\lvert h_k \rvert^2}$ violates `IsPeakPowerBounded`, whereas `peakAlignedAmplitude` satisfies
`IsPeakPowerBounded`. -/
theorem heterogeneous_kappa_weakest_channel_not_peakPowerBounded :
    let ρ_max : ℝ := 10
    let hVec : Fin 2 → ℝ := ![2, 9 / 4]
    let κVec : Fin 2 → ℝ := ![0, 1 / 2]
    let lamNaive : ℝ := Real.sqrt (ρ_max * (hVec 0) ^ 2 / (1 + κVec 0))
    let C_naive : FadingUplinkChannel 2 1 :=
      { ρ := fun _ k ↦ alignedPower (hVec k) lamNaive
        hAbs := fun _ k ↦ hVec k
        κ := κVec
        N₀ := 1
        hρ_nonneg := fun _ k ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
        hhAbs_nonneg := fun _ k ↦ by fin_cases k <;> norm_num [hVec]
        hκ_nonneg := fun k ↦ by fin_cases k <;> norm_num [κVec]
        hκ_lt_one := fun k ↦ by fin_cases k <;> norm_num [κVec]
        hN₀_pos := by norm_num }
    let lamTrue : ℝ := peakAlignedAmplitude (by decide) ρ_max hVec κVec
    let C_true : FadingUplinkChannel 2 1 :=
      { ρ := fun _ k ↦ alignedPower (hVec k) lamTrue
        hAbs := fun _ k ↦ hVec k
        κ := κVec
        N₀ := 1
        hρ_nonneg := fun _ k ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
        hhAbs_nonneg := fun _ k ↦ by fin_cases k <;> norm_num [hVec]
        hκ_nonneg := fun k ↦ by fin_cases k <;> norm_num [κVec]
        hκ_lt_one := fun k ↦ by fin_cases k <;> norm_num [κVec]
        hN₀_pos := by norm_num }
    hVec 0 < hVec 1 ∧
      ¬ IsPeakPowerBounded C_naive ρ_max ∧
      IsPeakPowerBounded C_true ρ_max := by
  intro ρ_max hVec κVec lamNaive C_naive lamTrue C_true
  refine ⟨by norm_num [hVec], ?_, ?_⟩
  · intro hPeak
    have h1 := hPeak 0 1
    have hsq : lamNaive ^ 2 = 40 := by
      dsimp [lamNaive]
      rw [Real.sq_sqrt (by norm_num [ρ_max, hVec, κVec])]
      norm_num [ρ_max, hVec, κVec]
    dsimp [C_naive, alignedPower] at h1
    rw [hsq] at h1
    norm_num [hVec, κVec, ρ_max] at h1
  · intro t k
    fin_cases t
    have hh : ∀ j : Fin 2, 0 < hVec j := fun j ↦ by fin_cases j <;> norm_num [hVec]
    have hκ : ∀ j : Fin 2, 0 ≤ κVec j := fun j ↦ by fin_cases j <;> norm_num [κVec]
    have hPos : 0 < lamTrue :=
      peakAlignedAmplitude_pos (by decide) (by norm_num [ρ_max]) hh hκ
    exact (alignedPower_peakPower_iff_le_peakAlignedAmplitude (by decide)
      (by norm_num [ρ_max]) hh hκ hPos.le).mpr le_rfl k

/-- Under homogeneous hardware impairments ($\kappa_k = \kappa$ for all $k$), comparing
$\frac{\rho_{\max} \lvert h_j \rvert^2}{1 + \kappa} \le
\frac{\rho_{\max} \lvert h_k \rvert^2}{1 + \kappa}$ for $\rho_{\max} > 0$ and
$\lvert h_j \rvert, \lvert h_k \rvert \ge 0$ is equivalent to $\lvert h_j \rvert \le
\lvert h_k \rvert$, recovering the weakest-channel index characterization. -/
theorem homogeneous_kappa_weakest_channel_iff {ρ_max κ h_j h_k : ℝ}
    (hρ : 0 < ρ_max) (hκ : 0 ≤ κ) (hhj : 0 ≤ h_j) (hhk : 0 ≤ h_k) :
    ρ_max * h_j ^ 2 / (1 + κ) ≤ ρ_max * h_k ^ 2 / (1 + κ) ↔ h_j ≤ h_k := by
  have h1κ : 0 < 1 + κ := by linarith
  rw [div_le_div_iff_of_pos_right h1κ, mul_le_mul_iff_of_pos_left hρ,
    sq_le_sq, abs_of_nonneg hhj, abs_of_nonneg hhk]

end PeakPowerConstraint

end

end Papers.arxiv_2102_10639
