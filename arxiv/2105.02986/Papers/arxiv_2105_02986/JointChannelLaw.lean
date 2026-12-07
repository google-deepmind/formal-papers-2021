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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2105_02986.ChannelEstimation

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Joint Proper Complex Gaussian Law of True Channels and MMSE Estimates

This module proves the joint proper complex Gaussian distribution and positive-semidefinite block
covariance structure of the stacked vector of all true channels $g_{m,k}$ and MMSE channel
estimates $\hat{g}_{m,k}$ across all $M$ access points and $K$ users under mutually orthogonal
unit-norm pilots, both for the exact Section II cascaded RIS model (where shared user-to-RIS links
induce cross-AP covariance $c_{m,m',k}$) and for mutually independent channels across access points
and users, all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2105.02986».systemChannelEstimate`,
  `Papers.«arxiv-2105.02986».jointChannelEstimateCov`,
  `Papers.«arxiv-2105.02986».jointChannelEstimateCov_indep_of_phase`,
  `Papers.«arxiv-2105.02986».hasLaw_joint_totalChannel_and_estimate`:
  system-level MMSE estimate $\hat{g}_{m,k}$, joint block covariance matrix on
  `(Fin M × Fin K) ⊕ (Fin M × Fin K)` with RIS phase-shift invariance under $\alpha_n = 1$, and
  joint proper complex Gaussian law of $(g, \hat{g})$.
* `Papers.«arxiv-2105.02986».independentChannelEstimate`,
  `Papers.«arxiv-2105.02986».jointIndependentChannelEstimateCov`,
  `Papers.«arxiv-2105.02986».jointChannelEstimateCov_eq_independent_of_cov_eq_zero`,
  `Papers.«arxiv-2105.02986».hasLaw_joint_independentChannel_and_estimate`:
  specialization and joint proper complex Gaussian law when channels $g_{m,k}$ have vanishing
  cross-AP covariance ($c_{m,m',k} = 0$ for $m \ne m'$) or are mutually independent across all
  access points and users.

## Source correspondence

* Section II & Section III (`ICC_B_arxiv.tex`, lines 90–120,
  Eqs. (1)–(3), (5), and Section IV lines
  166–168): `systemChannelEstimate`, `jointChannelEstimateCov`,
  `jointChannelEstimateCov_indep_of_phase`, `hasLaw_joint_totalChannel_and_estimate`,
  `independentChannelEstimate`, `jointIndependentChannelEstimateCov`,
  `jointChannelEstimateCov_eq_independent_of_cov_eq_zero`,
  `hasLaw_joint_independentChannel_and_estimate`.

## Formalization notes

None in the joint covariance matrices and distributions proved in this module; see
`README.md#formalization-notes` for how nonzero off-diagonal entries $c_{m,m',k}$ ($m \ne m'$)
enter the downlink beamforming uncertainty and multi-user interference variances.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ComplexOrder Matrix

namespace Papers.arxiv_2105_02986

/-! ### Joint proper complex Gaussian law across all access points and users -/
/-- System-level MMSE channel estimate $\hat{g}_{m,k}(\omega)$ at access point $m$ for user $k$,
formed from the cascaded RIS-plus-direct channels via uplink pilot transmission, pilot projection,
and scalar MMSE weighting. -/
noncomputable def systemChannelEstimate {Ω : Type*} {M K S N τc : ℕ}
    (β₂ : Fin S → Fin K → ℝ) (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (βd : Fin M → Fin K → ℝ) (pc : ℝ)
    (φ : Fin K → Fin τc → ℂ) (h₂ : Fin S → Fin K → Ω → Fin N → ℂ)
    (hd : Fin M → Fin K → Ω → ℂ) (w : Fin M → Ω → Fin τc → ℂ) (m : Fin M) (k : Fin K) (ω : Ω) : ℂ :=
  mmseChannelEstimate τc pc (totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k))
    (projectedPilotSignal (φ k) (uplinkPilotSignal pc (totalChannelRV h₁ Θ h₂ hd) φ w m)) ω
theorem systemChannelEstimate_def {Ω : Type*} {M K S N τc : ℕ} :
    systemChannelEstimate (Ω := Ω) (M := M) (K := K) (S := S) (N := N) (τc := τc) =
      fun β₂ h₁ Θ βd pc φ h₂ hd w m k ω ↦
        mmseChannelEstimate τc pc (totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k))
          (projectedPilotSignal (φ k)
            (uplinkPilotSignal pc (totalChannelRV h₁ Θ h₂ hd) φ w m)) ω := by rfl
@[simp, grind =] theorem systemChannelEstimate_apply {Ω : Type*} {M K S N τc : ℕ}
    (β₂ : Fin S → Fin K → ℝ) (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (βd : Fin M → Fin K → ℝ) (pc : ℝ)
    (φ : Fin K → Fin τc → ℂ) (h₂ : Fin S → Fin K → Ω → Fin N → ℂ)
    (hd : Fin M → Fin K → Ω → ℂ) (w : Fin M → Ω → Fin τc → ℂ) (m : Fin M) (k : Fin K) (ω : Ω) :
    systemChannelEstimate β₂ h₁ Θ βd pc φ h₂ hd w m k ω =
      mmseChannelEstimate τc pc (totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k))
        (projectedPilotSignal (φ k)
          (uplinkPilotSignal pc (totalChannelRV h₁ Θ h₂ hd) φ w m)) ω := by rfl
/-- Joint covariance matrix of the stacked channel-and-estimate vector
`Sum.elim (fun (m, k) ↦ g_{m,k}) (fun (m, k) ↦ ĝ_{m,k})` on
`(Fin M × Fin K) ⊕ (Fin M × Fin K)` under orthonormal pilots. -/
noncomputable def jointChannelEstimateCov {M K S N : ℕ} (τc : ℕ)
    (β₂ : Fin S → Fin K → ℝ) (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (βd : Fin M → Fin K → ℝ) (pc : ℝ) :
    Matrix ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ℂ :=
  let ρ : Fin M × Fin K → ℝ := fun p ↦ totalChannelVar (fun s ↦ β₂ s p.2) (h₁ p.1) Θ (βd p.1 p.2)
  Matrix.fromBlocks
    (Matrix.of fun p q ↦ if p.2 = q.2 then totalChannelCov β₂ h₁ Θ βd p.1 q.1 p.2 else 0)
    (Matrix.of fun p q ↦ if p.2 = q.2 then
      ((mmseWeight τc pc (ρ q) * Real.sqrt (τc * pc) : ℝ) : ℂ) *
        totalChannelCov β₂ h₁ Θ βd p.1 q.1 p.2 else 0)
    (Matrix.of fun p q ↦ if p.2 = q.2 then
      ((mmseWeight τc pc (ρ p) * Real.sqrt (τc * pc) : ℝ) : ℂ) *
        totalChannelCov β₂ h₁ Θ βd p.1 q.1 p.2 else 0)
    (Matrix.of fun p q ↦
      (if p.2 = q.2 then
        ((mmseWeight τc pc (ρ p) * mmseWeight τc pc (ρ q) * (τc * pc) : ℝ) : ℂ) *
          totalChannelCov β₂ h₁ Θ βd p.1 q.1 p.2 else 0) +
      if p = q then ((mmseWeight τc pc (ρ p) ^ 2 : ℝ) : ℂ) else 0)
theorem jointChannelEstimateCov_def {M K S N : ℕ} :
    jointChannelEstimateCov (M := M) (K := K) (S := S) (N := N) =
      fun τc β₂ h₁ Θ βd pc ↦
        let ρ : Fin M × Fin K → ℝ :=
          fun p ↦ totalChannelVar (fun s ↦ β₂ s p.2) (h₁ p.1) Θ (βd p.1 p.2)
        Matrix.fromBlocks
          (Matrix.of fun p q ↦ if p.2 = q.2 then totalChannelCov β₂ h₁ Θ βd p.1 q.1 p.2 else 0)
          (Matrix.of fun p q ↦ if p.2 = q.2 then
            ((mmseWeight τc pc (ρ q) * Real.sqrt (τc * pc) : ℝ) : ℂ) *
              totalChannelCov β₂ h₁ Θ βd p.1 q.1 p.2 else 0)
          (Matrix.of fun p q ↦ if p.2 = q.2 then
            ((mmseWeight τc pc (ρ p) * Real.sqrt (τc * pc) : ℝ) : ℂ) *
              totalChannelCov β₂ h₁ Θ βd p.1 q.1 p.2 else 0)
          (Matrix.of fun p q ↦
            (if p.2 = q.2 then
              ((mmseWeight τc pc (ρ p) * mmseWeight τc pc (ρ q) * (τc * pc) : ℝ) : ℂ) *
                totalChannelCov β₂ h₁ Θ βd p.1 q.1 p.2 else 0) +
            if p = q then ((mmseWeight τc pc (ρ p) ^ 2 : ℝ) : ℂ) else 0) := by rfl
/-- Top-left `(g, g)` covariance block entry of `jointChannelEstimateCov`. -/
@[simp, grind =] theorem jointChannelEstimateCov_inl_inl {M K S N : ℕ} (τc : ℕ)
    (β₂ : Fin S → Fin K → ℝ) (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (βd : Fin M → Fin K → ℝ) (pc : ℝ) (p q : Fin M × Fin K) :
    jointChannelEstimateCov τc β₂ h₁ Θ βd pc (Sum.inl p) (Sum.inl q) =
      if p.2 = q.2 then totalChannelCov β₂ h₁ Θ βd p.1 q.1 p.2 else 0 := by rfl
/-- Top-right `(g, ĝ)` cross-covariance block entry of `jointChannelEstimateCov`. -/
@[simp, grind =] theorem jointChannelEstimateCov_inl_inr {M K S N : ℕ} (τc : ℕ)
    (β₂ : Fin S → Fin K → ℝ) (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (βd : Fin M → Fin K → ℝ) (pc : ℝ) (p q : Fin M × Fin K) :
    jointChannelEstimateCov τc β₂ h₁ Θ βd pc (Sum.inl p) (Sum.inr q) =
      if p.2 = q.2 then
        ((mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s q.2) (h₁ q.1) Θ (βd q.1 q.2)) *
          Real.sqrt (τc * pc) : ℝ) : ℂ) * totalChannelCov β₂ h₁ Θ βd p.1 q.1 p.2
      else 0 := by rfl
/-- Bottom-left `(ĝ, g)` cross-covariance block entry of `jointChannelEstimateCov`. -/
@[simp, grind =] theorem jointChannelEstimateCov_inr_inl {M K S N : ℕ} (τc : ℕ)
    (β₂ : Fin S → Fin K → ℝ) (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (βd : Fin M → Fin K → ℝ) (pc : ℝ) (p q : Fin M × Fin K) :
    jointChannelEstimateCov τc β₂ h₁ Θ βd pc (Sum.inr p) (Sum.inl q) =
      if p.2 = q.2 then
        ((mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s p.2) (h₁ p.1) Θ (βd p.1 p.2)) *
          Real.sqrt (τc * pc) : ℝ) : ℂ) * totalChannelCov β₂ h₁ Θ βd p.1 q.1 p.2
      else 0 := by rfl
/-- Bottom-right `(ĝ, ĝ)` covariance block entry of `jointChannelEstimateCov`. -/
@[simp, grind =] theorem jointChannelEstimateCov_inr_inr {M K S N : ℕ} (τc : ℕ)
    (β₂ : Fin S → Fin K → ℝ) (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (βd : Fin M → Fin K → ℝ) (pc : ℝ) (p q : Fin M × Fin K) :
    jointChannelEstimateCov τc β₂ h₁ Θ βd pc (Sum.inr p) (Sum.inr q) =
      (if p.2 = q.2 then
        ((mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s p.2) (h₁ p.1) Θ (βd p.1 p.2)) *
          mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s q.2) (h₁ q.1) Θ (βd q.1 q.2)) *
          (τc * pc) : ℝ) : ℂ) * totalChannelCov β₂ h₁ Θ βd p.1 q.1 p.2
      else 0) +
      if p = q then
        ((mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s p.2) (h₁ p.1) Θ (βd p.1 p.2)) ^ 2 :
          ℝ) : ℂ)
      else 0 := by rfl
/-- Diagonal `(g_{m,k}, ĝ_{m,k})` cross-covariance entry simplifies to `γ_{m,k}` for `0 ≤ pc`. -/
theorem jointChannelEstimateCov_inl_inr_self {M K S N : ℕ} (τc : ℕ)
    (β₂ : Fin S → Fin K → ℝ) (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (βd : Fin M → Fin K → ℝ)
    {pc : ℝ} (hpc : 0 ≤ pc) (p : Fin M × Fin K) :
    jointChannelEstimateCov τc β₂ h₁ Θ βd pc (Sum.inl p) (Sum.inr p) =
      (mmseEstimateVar τc pc
        (totalChannelVar (fun s ↦ β₂ s p.2) (h₁ p.1) Θ (βd p.1 p.2)) : ℂ) := by
  rw [jointChannelEstimateCov_inl_inr]; simp only [↓reduceIte, totalChannelCov_self]; norm_cast
  rw [mmseWeight_apply, mmseEstimateVar_apply]
  have hs : Real.sqrt (τc * pc) * Real.sqrt (τc * pc) = τc * pc :=
    Real.mul_self_sqrt (by positivity)
  calc
    Real.sqrt (τc * pc) * totalChannelVar (fun s ↦ β₂ s p.2) (h₁ p.1) Θ (βd p.1 p.2) /
        (τc * pc * totalChannelVar (fun s ↦ β₂ s p.2) (h₁ p.1) Θ (βd p.1 p.2) + 1) *
        Real.sqrt (τc * pc) * totalChannelVar (fun s ↦ β₂ s p.2) (h₁ p.1) Θ (βd p.1 p.2)
      = (Real.sqrt (τc * pc) * Real.sqrt (τc * pc)) *
          totalChannelVar (fun s ↦ β₂ s p.2) (h₁ p.1) Θ (βd p.1 p.2) ^ 2 /
          (τc * pc * totalChannelVar (fun s ↦ β₂ s p.2) (h₁ p.1) Θ (βd p.1 p.2) + 1) := by ring
    _ = _ := by rw [hs]
/-- Diagonal `(ĝ_{m,k}, g_{m,k})` cross-covariance entry simplifies to `γ_{m,k}` for `0 ≤ pc`. -/
theorem jointChannelEstimateCov_inr_inl_self {M K S N : ℕ} (τc : ℕ)
    (β₂ : Fin S → Fin K → ℝ) (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (βd : Fin M → Fin K → ℝ)
    {pc : ℝ} (hpc : 0 ≤ pc) (p : Fin M × Fin K) :
    jointChannelEstimateCov τc β₂ h₁ Θ βd pc (Sum.inr p) (Sum.inl p) =
      (mmseEstimateVar τc pc
        (totalChannelVar (fun s ↦ β₂ s p.2) (h₁ p.1) Θ (βd p.1 p.2)) : ℂ) := by
  simpa only [jointChannelEstimateCov_inl_inr, jointChannelEstimateCov_inr_inl] using
    jointChannelEstimateCov_inl_inr_self τc β₂ h₁ Θ βd hpc p
/-- Diagonal `(ĝ_{m,k}, ĝ_{m,k})` variance entry simplifies to `γ_{m,k}` for `0 ≤ pc` and
`0 ≤ ρ_{m,k}`. -/
theorem jointChannelEstimateCov_inr_inr_self {M K S N : ℕ} (τc : ℕ)
    {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    {βd : Fin M → Fin K → ℝ} (hβd : ∀ m k, 0 ≤ βd m k) {pc : ℝ} (hpc : 0 ≤ pc) (p : Fin M × Fin K) :
    jointChannelEstimateCov τc β₂ h₁ Θ βd pc (Sum.inr p) (Sum.inr p) =
      (mmseEstimateVar τc pc
        (totalChannelVar (fun s ↦ β₂ s p.2) (h₁ p.1) Θ (βd p.1 p.2)) : ℂ) := by
  rw [jointChannelEstimateCov_inr_inr]; simp only [↓reduceIte, totalChannelCov_self]; norm_cast
  let r := totalChannelVar (fun s ↦ β₂ s p.2) (h₁ p.1) Θ (βd p.1 p.2)
  have hr : 0 ≤ r := totalChannelVar_nonneg (fun s ↦ hβ₂ s p.2) (h₁ p.1) Θ (hβd p.1 p.2)
  have hden : (τc : ℝ) * pc * r + 1 ≠ 0 := by positivity
  have hs_sq : Real.sqrt (τc * pc) ^ 2 = τc * pc := Real.sq_sqrt (by positivity)
  change mmseWeight τc pc r * mmseWeight τc pc r * (τc * pc) * r +
      mmseWeight τc pc r ^ 2 = mmseEstimateVar τc pc r
  rw [mmseWeight_apply, mmseEstimateVar_apply]; field_simp [hden]; rw [hs_sq]
/-- Under unit RIS reflection amplitudes $\alpha_n = 1$, the entire joint covariance matrix
`jointChannelEstimateCov` is independent of the RIS phase shifts $\theta$. -/
theorem jointChannelEstimateCov_indep_of_phase {M K S N : ℕ} (τc : ℕ)
    (β₂ : Fin S → Fin K → ℝ) (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ)
    {α : Fin N → ℝ} (hα : ∀ n, α n = 1) (θ : Fin N → ℝ) (βd : Fin M → Fin K → ℝ) (pc : ℝ) :
    jointChannelEstimateCov τc β₂ h₁ (risPhaseShiftMatrix α θ) βd pc =
      jointChannelEstimateCov τc β₂ h₁ 1 βd pc := by
  ext i j; rcases i with p | p <;> rcases j with q | q <;>
    simp only [jointChannelEstimateCov_inl_inl, jointChannelEstimateCov_inl_inr,
      jointChannelEstimateCov_inr_inl, jointChannelEstimateCov_inr_inr,
      totalChannelVar_indep_of_phase _ _ hα θ, totalChannelCov_indep_of_phase _ _ hα θ]
/-- Joint proper complex Gaussian law and positive-semidefiniteness of the stacked vector of all
true cascaded channels $g_{m,k}$ and MMSE channel estimates $\hat{g}_{m,k}$ across all $M$ access
points and $K$ users under mutually orthogonal unit-norm pilots. -/
theorem hasLaw_joint_totalChannel_and_estimate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M K S N τc : ℕ}
    {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    {βd : Fin M → Fin K → ℝ} (hβd : ∀ m k, 0 ≤ βd m k) {pc : ℝ} (hpc : 0 ≤ pc)
    {φ : Fin K → Fin τc → ℂ} (hφ_norm : ∀ k, star (φ k) ⬝ᵥ φ k = 1)
    (hφ_orth : Pairwise fun k k' ↦ star (φ k) ⬝ᵥ φ k' = 0)
    {h₂ : Fin S → Fin K → Ω → Fin N → ℂ} {hd : Fin M → Fin K → Ω → ℂ} {w : Fin M → Ω → Fin τc → ℂ}
    (hh₂_law : ∀ s k, HasLaw (h₂ s k) (properComplexGaussianMeasure 0 ((β₂ s k : ℂ) • 1)) P)
    (hhd_law : ∀ m k, HasLaw (hd m k) (complexGaussian1D 0 (βd m k)) P)
    (hw_law : ∀ m, HasLaw (w m) (properComplexGaussianMeasure 0 1) P)
    (hh₂_indep : iIndepFun (fun p : Fin S × Fin K ↦ h₂ p.1 p.2) P)
    (hhd_indep : iIndepFun (fun p : Fin M × Fin K ↦ hd p.1 p.2) P) (hw_indep : iIndepFun w P)
    (hh₂_hd : (fun ω (p : Fin S × Fin K) ↦ h₂ p.1 p.2 ω) ⟂ᵢ[P]
      (fun ω (p : Fin M × Fin K) ↦ hd p.1 p.2 ω))
    (hh_w : (fun ω ↦ (fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω)) ⟂ᵢ[P] (fun ω m ↦ w m ω)) :
    (jointChannelEstimateCov τc β₂ h₁ Θ βd pc).PosSemidef ∧
      HasLaw (fun ω ↦ Sum.elim
        (fun p : Fin M × Fin K ↦ totalChannelRV h₁ Θ h₂ hd p.1 p.2 ω)
        (fun p : Fin M × Fin K ↦ systemChannelEstimate β₂ h₁ Θ βd pc φ h₂ hd w p.1 p.2 ω))
        (properComplexGaussianMeasure 0 (jointChannelEstimateCov τc β₂ h₁ Θ βd pc)) P := by
  have hh₂_pi : ∀ p : Fin S × Fin K,
      HasLaw (h₂ p.1 p.2) (Measure.pi fun _ : Fin N ↦ complexGaussian1D 0 (β₂ p.1 p.2)) P := by
    intro p
    have hdiag : ((β₂ p.1 p.2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) =
        Matrix.diagonal (fun _ : Fin N ↦ (β₂ p.1 p.2 : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [← properComplexGaussianMeasure_zero_diagonal_eq_pi (fun _ : Fin N ↦ hβ₂ p.1 p.2), ← hdiag]
    exact hh₂_law p.1 p.2
  have hh₂_flat : HasLaw (fun ω (q : (Fin S × Fin K) × Fin N) ↦ h₂ q.1.1 q.1.2 ω q.2)
      (Measure.pi fun q : (Fin S × Fin K) × Fin N ↦ complexGaussian1D 0 (β₂ q.1.1 q.1.2)) P :=
    (measurePreserving_uncurry_pi
      (fun (p : Fin S × Fin K) (_ : Fin N) ↦ complexGaussian1D 0 (β₂ p.1 p.2))).fun_comp_hasLaw
      (hh₂_indep.hasLaw_pi hh₂_pi)
  have hhd_flat : HasLaw (fun ω (p : Fin M × Fin K) ↦ hd p.1 p.2 ω)
      (Measure.pi fun p : Fin M × Fin K ↦ complexGaussian1D 0 (βd p.1 p.2)) P :=
    hhd_indep.hasLaw_pi fun p ↦ hhd_law p.1 p.2
  have hw_pi : ∀ m : Fin M,
      HasLaw (w m) (Measure.pi fun _ : Fin τc ↦ complexGaussian1D 0 1) P := by
    intro m
    have hdiag1 : (1 : Matrix (Fin τc) (Fin τc) ℂ) =
        Matrix.diagonal (fun _ : Fin τc ↦ ((1 : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [← properComplexGaussianMeasure_zero_diagonal_eq_pi (fun _ : Fin τc ↦ zero_le_one), ← hdiag1]
    exact hw_law m
  have hw_flat : HasLaw (fun ω (q : Fin M × Fin τc) ↦ w q.1 ω q.2)
      (Measure.pi fun _ : Fin M × Fin τc ↦ complexGaussian1D 0 1) P :=
    (measurePreserving_uncurry_pi
      (fun (_ : Fin M) (_ : Fin τc) ↦ complexGaussian1D 0 1)).fun_comp_hasLaw
      (hw_indep.hasLaw_pi hw_pi)
  have hind_h₂_hd : (fun ω (q : (Fin S × Fin K) × Fin N) ↦ h₂ q.1.1 q.1.2 ω q.2) ⟂ᵢ[P]
      (fun ω (p : Fin M × Fin K) ↦ hd p.1 p.2 ω) :=
    hh₂_hd.comp
      (by fun_prop : Measurable fun (f : Fin S × Fin K → Fin N → ℂ)
        (q : (Fin S × Fin K) × Fin N) ↦ f q.1 q.2) measurable_id
  let d₁₂ : ((Fin S × Fin K) × Fin N) ⊕ (Fin M × Fin K) → ℝ :=
    Sum.elim (fun q ↦ β₂ q.1.1 q.1.2) (fun p ↦ βd p.1 p.2)
  have hh₁₂_law := hasLaw_sumElim_complexGaussian1D hind_h₂_hd hh₂_flat hhd_flat
  have hind_all : (fun ω ↦ Sum.elim (fun q : (Fin S × Fin K) × Fin N ↦ h₂ q.1.1 q.1.2 ω q.2)
        (fun p : Fin M × Fin K ↦ hd p.1 p.2 ω)) ⟂ᵢ[P]
      (fun ω (q : Fin M × Fin τc) ↦ w q.1 ω q.2) := by
    let f₁ : (Fin S × Fin K → Fin N → ℂ) × (Fin M × Fin K → ℂ) →
        (((Fin S × Fin K) × Fin N) ⊕ (Fin M × Fin K) → ℂ) :=
      fun x ↦ Sum.elim (fun q ↦ x.1 q.1 q.2) x.2
    have hf₁ : Measurable f₁ := by
      have hm1 : Measurable fun x : (Fin S × Fin K → Fin N → ℂ) × (Fin M × Fin K → ℂ) ↦
          (fun q : (Fin S × Fin K) × Fin N ↦ x.1 q.1 q.2) := by fun_prop
      exact measurable_pi_iff.mpr fun idx ↦ by
        rcases idx with q | p
        · exact (measurable_pi_apply q).comp hm1
        · exact (measurable_pi_apply p).comp measurable_snd
    exact hh_w.comp hf₁
      (by fun_prop : Measurable fun (f : Fin M → Fin τc → ℂ) (q : Fin M × Fin τc) ↦ f q.1 q.2)
  let Prim := (((Fin S × Fin K) × Fin N) ⊕ (Fin M × Fin K)) ⊕ (Fin M × Fin τc)
  let d : Prim → ℝ := Sum.elim d₁₂ (fun _ ↦ 1)
  have hd_nonneg : ∀ idx : Prim, 0 ≤ d idx := by
    rintro ((q | p) | _); exacts [hβ₂ q.1.1 q.1.2, hβd p.1 p.2, zero_le_one]
  let D : Matrix Prim Prim ℂ := Matrix.diagonal fun idx ↦ (d idx : ℂ)
  have hD_psd : D.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun idx ↦ Complex.nonneg_iff.mpr ⟨hd_nonneg idx, rfl⟩
  let Z : Ω → Prim → ℂ := fun ω ↦
    Sum.elim
      (Sum.elim (fun q : (Fin S × Fin K) × Fin N ↦ h₂ q.1.1 q.1.2 ω q.2)
        (fun p : Fin M × Fin K ↦ hd p.1 p.2 ω))
      (fun q : Fin M × Fin τc ↦ w q.1 ω q.2)
  have hZ_law : HasLaw Z (properComplexGaussianMeasure 0 D) P := by
    rw [properComplexGaussianMeasure_zero_diagonal_eq_pi hd_nonneg]
    exact hasLaw_sumElim_complexGaussian1D hind_all hh₁₂_law hw_flat
  let ρ : Fin M × Fin K → ℝ := fun p ↦ totalChannelVar (fun s ↦ β₂ s p.2) (h₁ p.1) Θ (βd p.1 p.2)
  let L_g : Fin M × Fin K → Prim → ℂ := fun p ↦
    Sum.elim
      (Sum.elim
        (fun q : (Fin S × Fin K) × Fin N ↦
          if q.1.2 = p.2 then (h₁ p.1 q.1.1 * Θ) () q.2 else 0)
        (fun p' : Fin M × Fin K ↦ if p' = p then 1 else 0))
      (fun _ : Fin M × Fin τc ↦ 0)
  let L : Matrix ((Fin M × Fin K) ⊕ (Fin M × Fin K)) Prim ℂ :=
    Matrix.of fun out idx ↦
      match out with
      | Sum.inl p => L_g p idx
      | Sum.inr p =>
          (mmseWeight τc pc (ρ p) : ℂ) *
            ((Real.sqrt (τc * pc) : ℂ) * L_g p idx +
              Sum.elim (fun _ ↦ 0)
                (fun q : Fin M × Fin τc ↦ if q.1 = p.1 then star (φ p.2 q.2) else 0) idx)
  have hLg_cov : ∀ p q : Fin M × Fin K,
      (∑ idx : Prim, L_g p idx * (d idx : ℂ) * star (L_g q idx)) =
        if p.2 = q.2 then totalChannelCov β₂ h₁ Θ βd p.1 q.1 p.2 else 0 := by
    intro p q; rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hnoise0 : ∑ x : Fin M × Fin τc, L_g p (Sum.inr x) * (d (Sum.inr x) : ℂ) *
        star (L_g q (Sum.inr x)) = 0 := by simp [L_g]
    rw [hnoise0, add_zero]
    have hhd_part : ∑ p' : Fin M × Fin K, L_g p (Sum.inl (Sum.inr p')) *
        (d (Sum.inl (Sum.inr p')) : ℂ) * star (L_g q (Sum.inl (Sum.inr p'))) =
        if p = q then (βd p.1 p.2 : ℂ) else 0 := by
      rw [Finset.sum_eq_single p]
      · by_cases hpq : p = q <;> simp [L_g, d, d₁₂, hpq]
      · intro p' _ hp'; simp [L_g, hp']
      · intro hp; exact absurd (Finset.mem_univ p) hp
    rw [hhd_part]
    by_cases hk : p.2 = q.2
    · simp only [hk, ↓reduceIte, totalChannelCov_apply]
      have hpq_iff : (p = q) ↔ (p.1 = q.1) := by
        rcases p with ⟨m₁, k₁⟩; rcases q with ⟨m₂, k₂⟩
        simp only [Prod.mk.injEq] at hk ⊢; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hk⟩⟩
      simp only [hpq_iff]; congr 1
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hassoc : h₁ p.1 s * Θ * Θᴴ * (h₁ q.1 s)ᴴ = (h₁ p.1 s * Θ) * (h₁ q.1 s * Θ)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      rw [hassoc, Finset.sum_eq_single p.2]
      · simp only [L_g, d, d₁₂, Sum.elim_inl, ↓reduceIte, hk, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Complex.star_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by ring
      · intro k' _ hk'; simp [L_g, hk']
      · intro hp2; exact absurd (Finset.mem_univ p.2) hp2
    · have hpq_ne : p ≠ q := fun h ↦ hk (congrArg Prod.snd h)
      simp only [hk, hpq_ne, ↓reduceIte, add_zero]
      refine Finset.sum_eq_zero fun q' _ ↦ ?_
      by_cases h1 : q'.1.2 = p.2 <;> simp [L_g, h1, hk]
  have hcov_eq : L * D * Lᴴ = jointChannelEstimateCov τc β₂ h₁ Θ βd pc := by
    ext i j; rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal, D, Matrix.conjTranspose_apply]
    rcases i with p | p <;> rcases j with q | q
    · simpa [L] using hLg_cov p q
    · have hsplit : (∑ idx : Prim, L (Sum.inl p) idx * (d idx : ℂ) * star (L (Sum.inr q) idx)) =
          ((mmseWeight τc pc (ρ q) * Real.sqrt (τc * pc) : ℝ) : ℂ) *
            ∑ idx : Prim, L_g p idx * (d idx : ℂ) * star (L_g q idx) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rcases idx with (q' | p') | w'
        · simp only [L, L_g, Matrix.of_apply, Sum.elim_inl, star_mul', add_zero, Complex.star_def,
            Complex.conj_ofReal, Complex.ofReal_mul]; ring
        · simp only [L, L_g, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, star_mul', add_zero,
            Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]; ring
        · simp [L, L_g]
      rw [hsplit, hLg_cov p q, jointChannelEstimateCov_inl_inr]; split_ifs <;> simp [ρ]
    · have hsplit : (∑ idx : Prim, L (Sum.inr p) idx * (d idx : ℂ) * star (L (Sum.inl q) idx)) =
          ((mmseWeight τc pc (ρ p) * Real.sqrt (τc * pc) : ℝ) : ℂ) *
            ∑ idx : Prim, L_g p idx * (d idx : ℂ) * star (L_g q idx) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rcases idx with (q' | p') | w'
        · simp only [L, L_g, Matrix.of_apply, Sum.elim_inl, add_zero, Complex.ofReal_mul]; ring
        · simp only [L, L_g, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, add_zero,
            Complex.ofReal_mul]; ring
        · simp [L, L_g]
      rw [hsplit, hLg_cov p q, jointChannelEstimateCov_inr_inl]; split_ifs <;> simp [ρ]
    · rw [Fintype.sum_sum_type]
      have hsig : ∑ x : ((Fin S × Fin K) × Fin N) ⊕ (Fin M × Fin K),
          L (Sum.inr p) (Sum.inl x) * (d (Sum.inl x) : ℂ) * star (L (Sum.inr q) (Sum.inl x)) =
          ((mmseWeight τc pc (ρ p) * mmseWeight τc pc (ρ q) * (τc * pc) : ℝ) : ℂ) *
            (∑ idx : Prim, L_g p idx * (d idx : ℂ) * star (L_g q idx)) := by
        have hs_sq : Real.sqrt (τc * pc) ^ 2 = τc * pc := Real.sq_sqrt (by positivity)
        have hprim : (∑ idx : Prim, L_g p idx * (d idx : ℂ) * star (L_g q idx)) =
            ∑ x : ((Fin S × Fin K) × Fin N) ⊕ (Fin M × Fin K),
              L_g p (Sum.inl x) * (d (Sum.inl x) : ℂ) * star (L_g q (Sum.inl x)) := by
          rw [Fintype.sum_sum_type]
          have htail0 : ∑ y : Fin M × Fin τc, L_g p (Sum.inr y) * (d (Sum.inr y) : ℂ) *
              star (L_g q (Sum.inr y)) = 0 := by simp [L_g]
          rw [htail0, add_zero]
        rw [← hs_sq, hprim, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [L, Matrix.of_apply, Sum.elim_inl, add_zero, star_mul', Complex.star_def,
          Complex.conj_ofReal]; push_cast; ring
      have hnoise : ∑ y : Fin M × Fin τc,
          L (Sum.inr p) (Sum.inr y) * (d (Sum.inr y) : ℂ) * star (L (Sum.inr q) (Sum.inr y)) =
          if p = q then ((mmseWeight τc pc (ρ p) ^ 2 : ℝ) : ℂ) else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
        · by_cases hm : p.1 = q.1
          · have hinner : ∑ t : Fin τc, L (Sum.inr p) (Sum.inr (p.1, t)) *
                (d (Sum.inr (p.1, t)) : ℂ) * star (L (Sum.inr q) (Sum.inr (p.1, t))) =
                ((mmseWeight τc pc (ρ p) * mmseWeight τc pc (ρ q) : ℝ) : ℂ) *
                  (star (φ p.2) ⬝ᵥ φ q.2) := by
              simp only [L, L_g, d, Matrix.of_apply, Sum.elim_inr, mul_zero, zero_add, ↓reduceIte,
                hm, star_mul', star_star, dotProduct, Finset.mul_sum, Pi.star_apply]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
            rw [hinner]
            by_cases hk : p.2 = q.2
            · have hpq : p = q := Prod.ext hm hk
              subst hpq
              simp only [↓reduceIte, hφ_norm p.2, mul_one]; push_cast; ring
            · have hpq : p ≠ q := fun h ↦ hk (congrArg Prod.snd h)
              simp only [hpq, ↓reduceIte, hφ_orth hk, mul_zero]
          · have hpq : p ≠ q := fun h ↦ hm (congrArg Prod.fst h)
            simp only [hpq, ↓reduceIte]; exact Finset.sum_eq_zero fun t _ ↦ by simp [L, L_g, hm]
        · intro m' _ hm'; exact Finset.sum_eq_zero fun t _ ↦ by simp [L, L_g, hm']
        · intro hp1; exact absurd (Finset.mem_univ p.1) hp1
      rw [hsig, hLg_cov p q, hnoise, jointChannelEstimateCov_inr_inr]; split_ifs <;> simp [ρ]
  have hJ_psd : (jointChannelEstimateCov τc β₂ h₁ Θ βd pc).PosSemidef := by
    rw [← hcov_eq]; exact hD_psd.mul_mul_conjTranspose_same L
  refine ⟨hJ_psd, ?_⟩
  have haff := hZ_law.affine_properComplexGaussianMeasure hD_psd L 0
  rw [Matrix.mulVec_zero, add_zero, hcov_eq] at haff
  convert haff using 1; funext ω; ext out
  have hLg_eval : ∀ p : Fin M × Fin K,
      (∑ idx : Prim, L_g p idx * Z ω idx) = totalChannelRV h₁ Θ h₂ hd p.1 p.2 ω := by
    intro p; rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h0 : ∑ y : Fin M × Fin τc, L_g p (Sum.inr y) * Z ω (Sum.inr y) = 0 := by simp [L_g]
    rw [h0, add_zero]
    have hhd_eval : ∑ p' : Fin M × Fin K,
        L_g p (Sum.inl (Sum.inr p')) * Z ω (Sum.inl (Sum.inr p')) = hd p.1 p.2 ω := by
      rw [Finset.sum_eq_single p]
      · simp [L_g, Z]
      · intro p' _ hp'; simp [L_g, hp']
      · intro hp; exact absurd (Finset.mem_univ p) hp
    rw [hhd_eval, totalChannelRV_apply]; congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single p.2]
    · simp [L_g, Z, Matrix.mulVec, dotProduct]
    · intro k' _ hk'; simp [L_g, hk']
    · intro hp2; exact absurd (Finset.mem_univ p.2) hp2
  rcases out with p | p
  · simp only [Sum.elim_inl, add_zero, Matrix.mulVec, dotProduct, Matrix.of_apply, L]
    exact (hLg_eval p).symm
  · simp only [Sum.elim_inr, systemChannelEstimate_apply,
      projectedPilotSignal_uplinkPilotSignal pc (totalChannelRV h₁ Θ h₂ hd) φ w p.1 p.2
        (hφ_norm p.2) (fun k' hk' ↦ hφ_orth hk'.symm) ω,
      mmseChannelEstimate_apply, add_zero, Matrix.mulVec, dotProduct, Matrix.of_apply, L]
    have hw_eval : ∑ idx : Prim,
        Sum.elim (fun _ ↦ (0 : ℂ))
          (fun q : Fin M × Fin τc ↦ if q.1 = p.1 then star (φ p.2 q.2) else 0) idx *
          Z ω idx = star (φ p.2) ⬝ᵥ w p.1 ω := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, zero_mul, Finset.sum_const_zero, zero_add, Sum.elim_inr, Z]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
      · simp [dotProduct]
      · intro m' _ hm'; simp [hm']
      · intro hp1; exact absurd (Finset.mem_univ p.1) hp1
    have hrhs : ∑ idx : Prim,
        (mmseWeight τc pc (ρ p) : ℂ) *
          ((Real.sqrt (τc * pc) : ℂ) * L_g p idx +
            Sum.elim (fun _ ↦ 0)
              (fun q : Fin M × Fin τc ↦ if q.1 = p.1 then star (φ p.2 q.2) else 0) idx) *
          Z ω idx =
        (mmseWeight τc pc (ρ p) : ℂ) *
          ((Real.sqrt (τc * pc) : ℂ) * (∑ idx : Prim, L_g p idx * Z ω idx) +
            star (φ p.2) ⬝ᵥ w p.1 ω) := by
      rw [← hw_eval, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun idx _ ↦ by ring
    rw [hrhs, hLg_eval p]; rfl
/-- Channel estimate $\hat{g}_{m,k}(\omega)$ formed from an abstract family of channels
$g_{m,k}$ with variances $\rho_{m,k}$ via uplink pilot transmission, pilot projection, and scalar
MMSE weighting. -/
noncomputable def independentChannelEstimate {Ω : Type*} {M K τc : ℕ}
    (ρ : Fin M → Fin K → ℝ) (pc : ℝ) (φ : Fin K → Fin τc → ℂ)
    (g : Fin M → Fin K → Ω → ℂ) (w : Fin M → Ω → Fin τc → ℂ) (m : Fin M) (k : Fin K) (ω : Ω) : ℂ :=
  mmseChannelEstimate τc pc (ρ m k)
    (projectedPilotSignal (φ k) (uplinkPilotSignal pc g φ w m)) ω
theorem independentChannelEstimate_def {Ω : Type*} {M K τc : ℕ} :
    independentChannelEstimate (Ω := Ω) (M := M) (K := K) (τc := τc) =
      fun ρ pc φ g w m k ω ↦
        mmseChannelEstimate τc pc (ρ m k)
          (projectedPilotSignal (φ k) (uplinkPilotSignal pc g φ w m)) ω := by rfl
@[simp, grind =] theorem independentChannelEstimate_apply {Ω : Type*} {M K τc : ℕ}
    (ρ : Fin M → Fin K → ℝ) (pc : ℝ) (φ : Fin K → Fin τc → ℂ)
    (g : Fin M → Fin K → Ω → ℂ) (w : Fin M → Ω → Fin τc → ℂ) (m : Fin M) (k : Fin K) (ω : Ω) :
    independentChannelEstimate ρ pc φ g w m k ω =
      mmseChannelEstimate τc pc (ρ m k)
        (projectedPilotSignal (φ k) (uplinkPilotSignal pc g φ w m)) ω := by rfl
/-- Joint covariance matrix of `(g, ĝ)` on `(Fin M × Fin K) ⊕ (Fin M × Fin K)` when all channels
$g_{m,k}$ are mutually independent across both access points and users. -/
noncomputable def jointIndependentChannelEstimateCov {M K : ℕ} (τc : ℕ)
    (ρ : Fin M → Fin K → ℝ) (pc : ℝ) :
    Matrix ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ℂ :=
  Matrix.fromBlocks
    (Matrix.diagonal fun p ↦ (ρ p.1 p.2 : ℂ))
    (Matrix.diagonal fun p ↦ (mmseEstimateVar τc pc (ρ p.1 p.2) : ℂ))
    (Matrix.diagonal fun p ↦ (mmseEstimateVar τc pc (ρ p.1 p.2) : ℂ))
    (Matrix.diagonal fun p ↦ (mmseEstimateVar τc pc (ρ p.1 p.2) : ℂ))
theorem jointIndependentChannelEstimateCov_def {M K : ℕ} :
    jointIndependentChannelEstimateCov (M := M) (K := K) = fun τc ρ pc ↦
      Matrix.fromBlocks
        (Matrix.diagonal fun p ↦ (ρ p.1 p.2 : ℂ))
        (Matrix.diagonal fun p ↦ (mmseEstimateVar τc pc (ρ p.1 p.2) : ℂ))
        (Matrix.diagonal fun p ↦ (mmseEstimateVar τc pc (ρ p.1 p.2) : ℂ))
        (Matrix.diagonal fun p ↦ (mmseEstimateVar τc pc (ρ p.1 p.2) : ℂ)) := by rfl
/-- Top-left `(g, g)` block entry of `jointIndependentChannelEstimateCov`. -/
@[simp, grind =] theorem jointIndependentChannelEstimateCov_inl_inl {M K : ℕ} (τc : ℕ)
    (ρ : Fin M → Fin K → ℝ) (pc : ℝ) (p q : Fin M × Fin K) :
    jointIndependentChannelEstimateCov τc ρ pc (Sum.inl p) (Sum.inl q) =
      if p = q then (ρ p.1 p.2 : ℂ) else 0 := by
  simp [jointIndependentChannelEstimateCov, Matrix.diagonal_apply]
/-- Top-right `(g, ĝ)` block entry of `jointIndependentChannelEstimateCov`. -/
@[simp, grind =] theorem jointIndependentChannelEstimateCov_inl_inr {M K : ℕ} (τc : ℕ)
    (ρ : Fin M → Fin K → ℝ) (pc : ℝ) (p q : Fin M × Fin K) :
    jointIndependentChannelEstimateCov τc ρ pc (Sum.inl p) (Sum.inr q) =
      if p = q then (mmseEstimateVar τc pc (ρ p.1 p.2) : ℂ) else 0 := by
  simp [jointIndependentChannelEstimateCov, Matrix.diagonal_apply]
/-- Bottom-left `(ĝ, g)` block entry of `jointIndependentChannelEstimateCov`. -/
@[simp, grind =] theorem jointIndependentChannelEstimateCov_inr_inl {M K : ℕ} (τc : ℕ)
    (ρ : Fin M → Fin K → ℝ) (pc : ℝ) (p q : Fin M × Fin K) :
    jointIndependentChannelEstimateCov τc ρ pc (Sum.inr p) (Sum.inl q) =
      if p = q then (mmseEstimateVar τc pc (ρ p.1 p.2) : ℂ) else 0 := by
  simp [jointIndependentChannelEstimateCov, Matrix.diagonal_apply]
/-- Bottom-right `(ĝ, ĝ)` block entry of `jointIndependentChannelEstimateCov`. -/
@[simp, grind =] theorem jointIndependentChannelEstimateCov_inr_inr {M K : ℕ} (τc : ℕ)
    (ρ : Fin M → Fin K → ℝ) (pc : ℝ) (p q : Fin M × Fin K) :
    jointIndependentChannelEstimateCov τc ρ pc (Sum.inr p) (Sum.inr q) =
      if p = q then (mmseEstimateVar τc pc (ρ p.1 p.2) : ℂ) else 0 := by
  simp [jointIndependentChannelEstimateCov, Matrix.diagonal_apply]
/-- When all distinct-AP channel covariances `totalChannelCov β₂ h₁ Θ βd m m' k` vanish ($m \ne
m'$) and `0 ≤ pc`, `jointChannelEstimateCov` reduces to `jointIndependentChannelEstimateCov`. -/
theorem jointChannelEstimateCov_eq_independent_of_cov_eq_zero {M K S N : ℕ} (τc : ℕ)
    {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    {βd : Fin M → Fin K → ℝ} (hβd : ∀ m k, 0 ≤ βd m k) {pc : ℝ} (hpc : 0 ≤ pc)
    (hcov0 : ∀ m m' k, m ≠ m' → totalChannelCov β₂ h₁ Θ βd m m' k = 0) :
    jointChannelEstimateCov τc β₂ h₁ Θ βd pc =
      jointIndependentChannelEstimateCov τc
        (fun m k ↦ totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k)) pc := by
  ext i j; rcases i with p | p <;> rcases j with q | q
  · by_cases hpq : p = q
    · subst hpq
      simp only [jointIndependentChannelEstimateCov_inl_inl, jointChannelEstimateCov_inl_inl,
        ↓reduceIte, totalChannelCov_self]
    · simp only [jointIndependentChannelEstimateCov_inl_inl, hpq, ↓reduceIte,
        jointChannelEstimateCov_inl_inl]
      split_ifs with hk
      · exact hcov0 p.1 q.1 p.2 fun h ↦ hpq (Prod.ext h hk)
      · rfl
  · by_cases hpq : p = q
    · subst hpq; simp only [jointIndependentChannelEstimateCov_inl_inr, ↓reduceIte]
      exact jointChannelEstimateCov_inl_inr_self τc β₂ h₁ Θ βd hpc p
    · simp only [jointIndependentChannelEstimateCov_inl_inr, hpq, ↓reduceIte,
        jointChannelEstimateCov_inl_inr]
      split_ifs with hk
      · rw [hcov0 p.1 q.1 p.2 fun h ↦ hpq (Prod.ext h hk), mul_zero]
      · rfl
  · by_cases hpq : p = q
    · subst hpq; simp only [jointIndependentChannelEstimateCov_inr_inl, ↓reduceIte]
      exact jointChannelEstimateCov_inr_inl_self τc β₂ h₁ Θ βd hpc p
    · simp only [jointIndependentChannelEstimateCov_inr_inl, hpq, ↓reduceIte,
        jointChannelEstimateCov_inr_inl]
      split_ifs with hk
      · rw [hcov0 p.1 q.1 p.2 fun h ↦ hpq (Prod.ext h hk), mul_zero]
      · rfl
  · by_cases hpq : p = q
    · subst hpq; simp only [jointIndependentChannelEstimateCov_inr_inr, ↓reduceIte]
      exact jointChannelEstimateCov_inr_inr_self τc hβ₂ h₁ Θ hβd hpc p
    · simp only [jointIndependentChannelEstimateCov_inr_inr, hpq, ↓reduceIte,
        jointChannelEstimateCov_inr_inr, add_zero]
      split_ifs with hk
      · rw [hcov0 p.1 q.1 p.2 fun h ↦ hpq (Prod.ext h hk), mul_zero]
      · rfl
/-- Joint proper complex Gaussian law and positive-semidefiniteness of `(g, ĝ)` when the channels
$g_{m,k} \sim \mathcal{CN}(0, \rho_{m,k})$ are mutually independent across all access points and
users (for example when $S = 0$ or RIS cross-AP covariances vanish). -/
theorem hasLaw_joint_independentChannel_and_estimate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M K τc : ℕ}
    {ρ : Fin M → Fin K → ℝ} (hρ : ∀ m k, 0 ≤ ρ m k) {pc : ℝ} (hpc : 0 ≤ pc)
    {φ : Fin K → Fin τc → ℂ} (hφ_norm : ∀ k, star (φ k) ⬝ᵥ φ k = 1)
    (hφ_orth : Pairwise fun k k' ↦ star (φ k) ⬝ᵥ φ k' = 0)
    {g : Fin M → Fin K → Ω → ℂ} {w : Fin M → Ω → Fin τc → ℂ}
    (hg_law : ∀ m k, HasLaw (g m k) (complexGaussian1D 0 (ρ m k)) P)
    (hw_law : ∀ m, HasLaw (w m) (properComplexGaussianMeasure 0 1) P)
    (hg_indep : iIndepFun (fun p : Fin M × Fin K ↦ g p.1 p.2) P) (hw_indep : iIndepFun w P)
    (hg_w : (fun ω (p : Fin M × Fin K) ↦ g p.1 p.2 ω) ⟂ᵢ[P] (fun ω m ↦ w m ω)) :
    (jointIndependentChannelEstimateCov τc ρ pc).PosSemidef ∧
      HasLaw (fun ω ↦ Sum.elim
        (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
        (fun p : Fin M × Fin K ↦ independentChannelEstimate ρ pc φ g w p.1 p.2 ω))
        (properComplexGaussianMeasure 0 (jointIndependentChannelEstimateCov τc ρ pc)) P := by
  let h₁₀ : Fin M → Fin 0 → Matrix Unit (Fin 0) ℂ := fun _ s ↦ Fin.elim0 s
  let β₂₀ : Fin 0 → Fin K → ℝ := fun s ↦ Fin.elim0 s
  let h₂₀ : Fin 0 → Fin K → Ω → Fin 0 → ℂ := fun s ↦ Fin.elim0 s
  have hh₂_indep0 : iIndepFun (fun p : Fin 0 × Fin K ↦ h₂₀ p.1 p.2) P := by
    have : IsEmpty (Fin 0 × Fin K) := ⟨fun p ↦ Fin.elim0 p.1⟩
    rw [iIndepFun_iff_hasLaw_pi_pi (μ := fun _ : Fin 0 × Fin K ↦ Measure.dirac 0)
      (fun p ↦ Fin.elim0 p.1)]
    refine ⟨by fun_prop, ?_⟩; rw [Measure.pi_of_empty]
    simpa [Subsingleton.elim (isEmptyElim : Fin 0 × Fin K → Fin 0 → ℂ) default] using
      (hasLaw_dirac_of_ae_eq (P := P) (Filter.Eventually.of_forall fun ω ↦ by
        ext p; exact Fin.elim0 p.1)).map_eq
  have hh₂_hd0 : (fun ω (p : Fin 0 × Fin K) ↦ h₂₀ p.1 p.2 ω) ⟂ᵢ[P]
      (fun ω (p : Fin M × Fin K) ↦ g p.1 p.2 ω) := by
    have hc : (fun ω (p : Fin 0 × Fin K) ↦ h₂₀ p.1 p.2 ω) =
        fun _ : Ω ↦ (fun p : Fin 0 × Fin K ↦ Fin.elim0 p.1) := by funext ω p; exact Fin.elim0 p.1
    rw [hc]; exact indepFun_const_left _ _
  have hh_w0 : (fun ω ↦ (fun p : Fin 0 × Fin K ↦ h₂₀ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ g p.1 p.2 ω)) ⟂ᵢ[P] (fun ω m ↦ w m ω) := by
    have heq : (fun ω ↦ (fun p : Fin 0 × Fin K ↦ h₂₀ p.1 p.2 ω,
        fun p : Fin M × Fin K ↦ g p.1 p.2 ω)) =
        (fun x : Fin M × Fin K → ℂ ↦ (fun p : Fin 0 × Fin K ↦ Fin.elim0 p.1, x)) ∘
          (fun ω (p : Fin M × Fin K) ↦ g p.1 p.2 ω) := by
      funext ω; ext p
      · exact Fin.elim0 p.1
      · rfl
    rw [heq]; exact hg_w.comp (measurable_const.prodMk measurable_id) measurable_id
  have hmain := hasLaw_joint_totalChannel_and_estimate (S := 0) (N := 0) (τc := τc)
    (β₂ := β₂₀) (h₂ := h₂₀) (fun s _ ↦ Fin.elim0 s) h₁₀ 1 hρ hpc hφ_norm hφ_orth
    (fun s _ ↦ Fin.elim0 s) hg_law hw_law hh₂_indep0 hg_indep hw_indep hh₂_hd0 hh_w0
  have hvar0 : ∀ m k, totalChannelVar (fun s : Fin 0 ↦ β₂₀ s k) (h₁₀ m) 1 (ρ m k) = ρ m k :=
    fun m k ↦ by simp [totalChannelVar_apply]
  have hcov0 : ∀ m m' k, m ≠ m' → totalChannelCov β₂₀ h₁₀ 1 ρ m m' k = 0 :=
    fun m m' k hmm' ↦ by simp [totalChannelCov_apply, hmm']
  have hmat_eq : jointChannelEstimateCov τc β₂₀ h₁₀ 1 ρ pc =
      jointIndependentChannelEstimateCov τc ρ pc := by
    rw [jointChannelEstimateCov_eq_independent_of_cov_eq_zero τc (fun s _ ↦ Fin.elim0 s)
      h₁₀ 1 hρ hpc hcov0]
    congr 2; funext m k; exact hvar0 m k
  rw [hmat_eq] at hmain; refine ⟨hmain.1, ?_⟩; convert hmain.2 using 1; funext ω; ext out
  have hg0 : totalChannelRV h₁₀ 1 h₂₀ g = g := by funext m k ω'; simp [totalChannelRV_apply]
  rcases out with p | p
  · simp [hg0]
  · simp [systemChannelEstimate_apply, independentChannelEstimate_apply, hg0]

end Papers.arxiv_2105_02986
