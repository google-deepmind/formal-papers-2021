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

public import Papers.arxiv_2105_02986.SystemSpace

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments

/-!
# Counterexamples for Shared-RIS Cross-AP Correlation and Intended-Domain Witnesses

This module uses the canonical product probability space `RisSystemSpace` and measure
`risSystemMeasure` from `SystemSpace.lean` to formalize:

1. Compiling genuine-carrier counterexamples refuting the independence claim in Appendix A
   (line 306), the closed-form beamforming uncertainty equation (Eq. (18), line 300), the
   closed-form multi-user interference variance equation (Eq. (20), line 308), and Theorem 1
   (Eq. (12), line 156) under shared user-to-RIS Rayleigh links.
2. Multi-AP, multi-user, multi-RIS/multi-element intended-domain non-vacuity witnesses establishing
   joint satisfiability of every theorem hypothesis in `DownlinkRate.lean` together with positive
   rates and feasible AP power constraints, both with nonzero cross-AP RIS correlation and with
   orthogonal AP-to-RIS line-of-sight channels where `closedFormRateCascaded` reduces strictly to
   `closedFormRateUncorrelated`.

## Main declarations

* `Papers.«arxiv-2105.02986».not_indepFun_totalChannelRV_across_aps`,
  `Papers.«arxiv-2105.02986».counterexample_beamformingUncertainty_pr2`,
  `Papers.«arxiv-2105.02986».counterexample_multiUserInterference_pr3`,
  `Papers.«arxiv-2105.02986».counterexample_theorem1_ach_v`:
  compiling counterexamples under all standing assumptions of `arXiv:2105.02986v2`.
* `Papers.«arxiv-2105.02986».intendedDomain_cascaded_ris_witness`,
  `Papers.«arxiv-2105.02986».intendedDomain_orthogonal_los_ris_witness`:
  multi-AP, multi-user, multi-RIS/multi-element joint non-vacuity witnesses.

## Source correspondence

* Appendix A & Section IV (`ICC_B_arxiv.tex`, lines 151–160,
  280–310, Theorem 1, Eq. (12), Eq. (18), Eq. (20)):
  counterexamples and intended-domain specializations.

## Formalization notes

See `README.md#formalization-notes` for full documentation of the shared-RIS cross-AP
correlation discrepancy demonstrated by the four counterexamples in this module.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ComplexOrder Matrix

namespace Papers.arxiv_2105_02986

/-! ### Counterexample and witness system configurations -/

/-- Counterexample LoS row channels (`h₁ m s = [1]` for $M = 2, S = 1, N = 1$). -/
def cexH1 : Fin 2 → Fin 1 → Matrix Unit (Fin 1) ℂ :=
  fun _ _ ↦ Matrix.of fun _ _ ↦ 1

/-- Counterexample unit-amplitude zero-phase RIS matrix $\boldsymbol{\Theta} = I_1$. -/
noncomputable def cexTheta : Matrix (Fin 1) (Fin 1) ℂ :=
  risPhaseShiftMatrix (fun _ ↦ 1) (fun _ ↦ 0)

/-- Standard orthonormal identity pilot vectors $\boldsymbol{\phi}_0 = e_0, \boldsymbol{\phi}_1 =
e_1 \in \mathbb{C}^2$. -/
def cexPhi : Fin 2 → Fin 2 → ℂ :=
  fun k t ↦ if k = t then 1 else 0

private lemma cexPhi_norm (k : Fin 2) : star (cexPhi k) ⬝ᵥ cexPhi k = 1 := by
  fin_cases k <;> simp [cexPhi, dotProduct]

private lemma cexPhi_orth : Pairwise fun k k' : Fin 2 ↦ star (cexPhi k) ⬝ᵥ cexPhi k' = 0 := by
  intro k k' hne; fin_cases k <;> fin_cases k' <;> simp_all [cexPhi, dotProduct]

/-- Counterexample user-to-RIS large-scale fading $\beta_{2,k}^s = 1$. -/
def cexBeta2 : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1

/-- Counterexample direct-link large-scale fading $\beta_{d,k}^m = 1$. -/
def cexBetad : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1

/-- Counterexample feasible downlink power-control coefficients $\eta_{m,k} = 1/4$. -/
noncomputable def cexEta : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 4

private lemma cexTheta_mul_conjTranspose : cexTheta * cexThetaᴴ = 1 :=
  risPhaseShiftMatrix_mul_conjTranspose_of_unit (fun _ ↦ rfl) (fun _ ↦ 0)

private lemma cex_var_eq (m k : Fin 2) :
    totalChannelVar (fun s ↦ cexBeta2 s k) (cexH1 m) cexTheta (cexBetad m k) = 2 := by
  rw [totalChannelVar_apply, Fin.sum_univ_one, Matrix.mul_assoc (cexH1 m 0) cexTheta cexThetaᴴ,
    cexTheta_mul_conjTranspose]
  simp [cexBeta2, cexBetad, cexH1, Matrix.mul_apply]; norm_num

private lemma cex_cov_eq (m m' k : Fin 2) :
    totalChannelCov cexBeta2 cexH1 cexTheta cexBetad m m' k = if m = m' then 2 else 1 := by
  by_cases hm : m = m'
  · subst hm
    simp only [totalChannelCov_self, ↓reduceIte, cex_var_eq]
    norm_num
  · rw [totalChannelCov_apply, Fin.sum_univ_one,
      Matrix.mul_assoc (cexH1 m 0) cexTheta cexThetaᴴ, cexTheta_mul_conjTranspose]
    simp [hm, cexBeta2, cexH1, Matrix.mul_apply]

private lemma cex_gamma_eq (m k : Fin 2) :
    mmseEstimateVar 2 1
        (totalChannelVar (fun s ↦ cexBeta2 s k) (cexH1 m) cexTheta (cexBetad m k)) =
      8 / 5 := by
  rw [cex_var_eq, mmseEstimateVar_apply]; norm_num

private lemma cex_weight_eq (m k : Fin 2) :
    mmseWeight 2 1
        (totalChannelVar (fun s ↦ cexBeta2 s k) (cexH1 m) cexTheta (cexBetad m k)) =
      2 * Real.sqrt 2 / 5 := by
  rw [cex_var_eq, mmseWeight_apply]; norm_num; ring

private lemma cex_power_budget (m : Fin 2) :
    (∑ k : Fin 2, cexEta m k *
      mmseEstimateVar 2 1
        (totalChannelVar (fun s ↦ cexBeta2 s k) (cexH1 m) cexTheta (cexBetad m k))) ≤ 1 := by
  simp_rw [cex_gamma_eq, cexEta]; norm_num

private lemma cex_hasLaw_joint :
    (jointChannelEstimateCov 2 cexBeta2 cexH1 cexTheta cexBetad 1).PosSemidef ∧
      HasLaw (fun ω ↦ Sum.elim
        (fun p : Fin 2 × Fin 2 ↦
          totalChannelRV cexH1 cexTheta
            (sysH2 (M := 2) (K := 2) (S := 1) (N := 1) (τc := 2))
            (sysHd (M := 2) (K := 2) (S := 1) (N := 1) (τc := 2)) p.1 p.2 ω)
        (fun p : Fin 2 × Fin 2 ↦
          systemChannelEstimate cexBeta2 cexH1 cexTheta cexBetad 1 cexPhi
            sysH2 sysHd sysW p.1 p.2 ω))
        (properComplexGaussianMeasure 0
          (jointChannelEstimateCov 2 cexBeta2 cexH1 cexTheta cexBetad 1))
        (risSystemMeasure (M := 2) (K := 2) (S := 1) (N := 1) (τc := 2) cexBeta2 cexBetad) :=
  hasLaw_joint_totalChannel_and_estimate (β₂ := cexBeta2) (βd := cexBetad)
    (fun _ _ ↦ by norm_num [cexBeta2]) cexH1 cexTheta (fun _ _ ↦ by norm_num [cexBetad])
    zero_le_one cexPhi_norm cexPhi_orth (hasLaw_sysH2 cexBeta2 cexBetad)
    (hasLaw_sysHd cexBeta2 cexBetad) (hasLaw_sysW cexBeta2 cexBetad)
    (iIndepFun_sysH2 cexBeta2 cexBetad) (iIndepFun_sysHd cexBeta2 cexBetad)
    (iIndepFun_sysW cexBeta2 cexBetad) (indepFun_sysH2_sysHd cexBeta2 cexBetad)
    (indepFun_sysH_sysW cexBeta2 cexBetad)

/-! ### Compiling counterexamples for `arXiv:2105.02986v2` under all standing assumptions -/

/-- **Counterexample 1 (Appendix A, line 306)**: under shared user-to-RIS Rayleigh fading
($M = 2, K = 2, S = 1, N = 1, \beta_1 = \beta_2 = \beta_d = 1, \alpha_0 = 1$), the total channels
$g_{0,0}$ and $g_{1,0}$ at distinct APs are **not** independent: their covariance is $1 \ne 0$,
refuting the Appendix A independence claim `(g_{m',k}, g_{m,k})` for `m' ≠ m`. -/
theorem not_indepFun_totalChannelRV_across_aps :
    let P : Measure (RisSystemSpace 2 2 1 1 2) := risSystemMeasure cexBeta2 cexBetad
    let g := totalChannelRV cexH1 cexTheta (sysH2 (τc := 2)) (sysHd (τc := 2))
    ¬ (g 0 0 ⟂ᵢ[P] g 1 0) := by
  intro P g hind
  obtain ⟨hC, hjoint⟩ := cex_hasLaw_joint
  let gHat := systemChannelEstimate cexBeta2 cexH1 cexTheta cexBetad 1 cexPhi sysH2 sysHd sysW
  have hg_mem : ∀ m : Fin 2, MemLp (g m 0) 2 P := fun m ↦
    memLp_channel_of_hasLaw_joint (g := g) (gHat := gHat) hjoint m 0
  have hg_mean : ∀ m : Fin 2, ∫ ω, g m 0 ω ∂P = 0 := fun m ↦ by
    have hh₂_0 : iIndepFun
        (fun s : Fin 1 ↦ sysH2 (M := 2) (K := 2) (S := 1) (N := 1) (τc := 2) s 0) P :=
      (iIndepFun_sysH2 cexBeta2 cexBetad).precomp (g := fun s : Fin 1 ↦ (s, (0 : Fin 2)))
        fun a b h ↦ by simpa using h
    have hm := (hasLaw_totalChannelRV cexH1 cexTheta (β₂ := cexBeta2) (βd := cexBetad)
      (h₂ := sysH2) (hd := sysHd) m 0
      (fun _ ↦ by norm_num [cexBeta2]) (by norm_num [cexBetad])
      (fun s ↦ hasLaw_sysH2 cexBeta2 cexBetad s 0) (hasLaw_sysHd cexBeta2 cexBetad m 0) hh₂_0
      ((indepFun_sysH2_sysHd cexBeta2 cexBetad).comp
        (by fun_prop : Measurable fun f : Fin 1 × Fin 2 → Fin 1 → ℂ ↦ fun s ↦ f (s, 0))
        (measurable_pi_apply (m, 0)))).integral_eq
    rw [hm, integral_id_complexGaussian1D]
  have hind_star : g 0 0 ⟂ᵢ[P] (fun ω ↦ star (g 1 0 ω)) :=
    hind.comp measurable_id continuous_star.measurable
  have hzero : ∫ ω, g 0 0 ω * star (g 1 0 ω) ∂P = 0 := by
    rw [hind_star.integral_fun_mul_eq_mul_integral (hg_mem 0).aestronglyMeasurable
      (continuous_star.measurable.comp_aemeasurable (hg_mem 1).aemeasurable).aestronglyMeasurable,
      hg_mean 0, zero_mul]
  have hcov : ∫ ω, g 0 0 ω * star (g 1 0 ω) ∂P = 1 := by
    let f : ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) → ℂ) → ℂ :=
      fun z ↦
        (z (Sum.inl (0, 0)) - (0 : ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) → ℂ)) (Sum.inl (0, 0))) *
          star (z (Sum.inl (1, 0)) -
            (0 : ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) → ℂ)) (Sum.inl (1, 0)))
    have hf_meas : AEStronglyMeasurable f
        (properComplexGaussianMeasure 0
          (jointChannelEstimateCov 2 cexBeta2 cexH1 cexTheta cexBetad 1)) :=
      (by fun_prop : Continuous f).aestronglyMeasurable
    have hf_eq : (fun ω ↦ g 0 0 ω * star (g 1 0 ω)) =
        f ∘ fun ω ↦ Sum.elim (fun p : Fin 2 × Fin 2 ↦ g p.1 p.2 ω)
          (fun p : Fin 2 × Fin 2 ↦ gHat p.1 p.2 ω) := by
      funext ω; simp [f]
    rw [hf_eq, hjoint.integral_comp hf_meas]
    dsimp only [f]
    rw [integral_mul_conj_sub_properComplexGaussianMeasure 0 hC (Sum.inl (0, 0)) (Sum.inl (1, 0)),
      jointChannelEstimateCov_inl_inl]
    simp only [↓reduceIte, cex_cov_eq, zero_ne_one]
  rw [hcov] at hzero; exact one_ne_zero hzero

/-- **Counterexample 2 (Eq. (18), Appendix A line 300)**: under all standing
assumptions ($M = 2, K = 2, S = 1, N = 1, \tau_c = 2, p_c = p_d = 1, \eta_{m,k} = 1/4$,
feasible AP power $\sum_k \eta_{m,k}\gamma_{m,k} = 4/5 \le 1$), the true beamforming uncertainty
variance satisfies
$\mathbb{E}[\|\mathcal{B}_0\|^2] = 48/25 = 8/5 + 8/25 > 8/5 =
p_d \sum_m \eta_{m,0}\gamma_{m,0}\rho_{m,0}$,
strictly violating Eq. (18). -/
theorem counterexample_beamformingUncertainty_pr2 :
    let P : Measure (RisSystemSpace 2 2 1 1 2) := risSystemMeasure cexBeta2 cexBetad
    let g := totalChannelRV cexH1 cexTheta sysH2 sysHd
    let gHat := systemChannelEstimate cexBeta2 cexH1 cexTheta cexBetad 1 cexPhi sysH2 sysHd sysW
    let ρ : Fin 2 → Fin 2 → ℝ := fun m k ↦
      totalChannelVar (fun s ↦ cexBeta2 s k) (cexH1 m) cexTheta (cexBetad m k)
    let γ : Fin 2 → Fin 2 → ℝ := fun m k ↦ mmseEstimateVar 2 1 (ρ m k)
    (∀ m : Fin 2, ∑ k : Fin 2, cexEta m k * γ m k ≤ 1) ∧
      1 * (∑ m : Fin 2, cexEta m 0 * γ m 0 * ρ m 0) = 8 / 5 ∧
      ∫ ω, ‖beamformingUncertainty P 1 cexEta g gHat 0 ω‖ ^ 2 ∂P = 48 / 25 ∧
      1 * (∑ m : Fin 2, cexEta m 0 * γ m 0 * ρ m 0) <
        ∫ ω, ‖beamformingUncertainty P 1 cexEta g gHat 0 ω‖ ^ 2 ∂P := by
  obtain ⟨hC, hjoint⟩ := cex_hasLaw_joint
  have hdiag :
      1 * (∑ m : Fin 2, cexEta m 0 *
        mmseEstimateVar 2 1
          (totalChannelVar (fun s ↦ cexBeta2 s 0) (cexH1 m) cexTheta (cexBetad m 0)) *
        totalChannelVar (fun s ↦ cexBeta2 s 0) (cexH1 m) cexTheta (cexBetad m 0)) = 8 / 5 := by
    simp_rw [cex_gamma_eq, cex_var_eq, cexEta]; norm_num
  have hval : ∫ ω, ‖beamformingUncertainty (risSystemMeasure cexBeta2 cexBetad) 1 cexEta
      (totalChannelRV cexH1 cexTheta sysH2 sysHd)
      (systemChannelEstimate cexBeta2 cexH1 cexTheta cexBetad 1 cexPhi sysH2 sysHd sysW)
      0 ω‖ ^ 2 ∂risSystemMeasure cexBeta2 cexBetad = 48 / 25 := by
    rw [integral_norm_sq_beamformingUncertainty_eq_of_jointLaw 2 (β₂ := cexBeta2) (βd := cexBetad)
      (fun _ _ ↦ by norm_num [cexBeta2]) cexH1 cexTheta (fun _ _ ↦ by norm_num [cexBetad])
      zero_le_one zero_le_one (η := cexEta) (fun _ _ ↦ by norm_num [cexEta]) hC hjoint 0]
    have hs : ∀ m : Fin 2, Real.sqrt (cexEta m 0) = 1 / 2 := fun m ↦ by
      rw [cexEta, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [cex_gamma_eq, cex_weight_eq, hs, cex_cov_eq, Fin.sum_univ_two,
      Finset.mem_univ, Finset.sum_erase_eq_sub, ↓reduceIte, zero_ne_one, one_ne_zero, norm_one,
      one_pow, mul_one]
    simp only [cex_var_eq, cexEta]
    push_cast
    ring_nf
    rw [Real.sq_sqrt zero_le_two]
    norm_num
  refine ⟨cex_power_budget, hdiag, hval, ?_⟩
  rw [hdiag, hval]
  norm_num

/-- **Counterexample 3 (Eq. (20), Appendix A line 308)**: under all standing
assumptions ($M = 2, K = 2, S = 1, N = 1, \tau_c = 2, p_c = p_d = 1, \eta_{m,k} = 1/4$,
feasible AP power $\sum_k \eta_{m,k}\gamma_{m,k} = 4/5 \le 1$), the true multi-user interference
power at $k = 0, k' = 1$ satisfies
$\mathbb{E}[\|\mathcal{U}_{0,1}\|^2] = 48/25 = 8/5 + 8/25 > 8/5 =
p_d \sum_m \eta_{m,1}\rho_{m,0}\gamma_{m,1}$,
strictly violating Eq. (20). -/
theorem counterexample_multiUserInterference_pr3 :
    let P : Measure (RisSystemSpace 2 2 1 1 2) := risSystemMeasure cexBeta2 cexBetad
    let g := totalChannelRV cexH1 cexTheta sysH2 sysHd
    let gHat := systemChannelEstimate cexBeta2 cexH1 cexTheta cexBetad 1 cexPhi sysH2 sysHd sysW
    let ρ : Fin 2 → Fin 2 → ℝ := fun m k ↦
      totalChannelVar (fun s ↦ cexBeta2 s k) (cexH1 m) cexTheta (cexBetad m k)
    let γ : Fin 2 → Fin 2 → ℝ := fun m k ↦ mmseEstimateVar 2 1 (ρ m k)
    (∀ m : Fin 2, ∑ k : Fin 2, cexEta m k * γ m k ≤ 1) ∧
      1 * (∑ m : Fin 2, cexEta m 1 * ρ m 0 * γ m 1) = 8 / 5 ∧
      ∫ ω, ‖multiUserInterference 1 cexEta g gHat 0 1 ω‖ ^ 2 ∂P = 48 / 25 ∧
      1 * (∑ m : Fin 2, cexEta m 1 * ρ m 0 * γ m 1) <
        ∫ ω, ‖multiUserInterference 1 cexEta g gHat 0 1 ω‖ ^ 2 ∂P := by
  obtain ⟨hC, hjoint⟩ := cex_hasLaw_joint
  have hdiag :
      1 * (∑ m : Fin 2, cexEta m 1 *
        totalChannelVar (fun s ↦ cexBeta2 s 0) (cexH1 m) cexTheta (cexBetad m 0) *
        mmseEstimateVar 2 1
          (totalChannelVar (fun s ↦ cexBeta2 s 1) (cexH1 m) cexTheta (cexBetad m 1))) = 8 / 5 := by
    simp_rw [cex_gamma_eq, cex_var_eq, cexEta]; norm_num
  have hval : ∫ ω, ‖multiUserInterference 1 cexEta (totalChannelRV cexH1 cexTheta sysH2 sysHd)
      (systemChannelEstimate cexBeta2 cexH1 cexTheta cexBetad 1 cexPhi sysH2 sysHd sysW)
      0 1 ω‖ ^ 2 ∂risSystemMeasure cexBeta2 cexBetad = 48 / 25 := by
    rw [integral_norm_sq_multiUserInterference_eq_of_jointLaw 2 (β₂ := cexBeta2) (βd := cexBetad)
      (fun _ _ ↦ by norm_num [cexBeta2]) cexH1 cexTheta (fun _ _ ↦ by norm_num [cexBetad])
      zero_le_one zero_le_one (η := cexEta) (fun _ _ ↦ by norm_num [cexEta]) hC hjoint 0 1
      (by decide)]
    have hs : ∀ m : Fin 2, Real.sqrt (cexEta m 1) = 1 / 2 := fun m ↦ by
      rw [cexEta, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [cex_gamma_eq, cex_weight_eq, hs, cex_cov_eq, Fin.sum_univ_two,
      Finset.mem_univ, Finset.sum_erase_eq_sub, ↓reduceIte, zero_ne_one, one_ne_zero, star_one,
      mul_one, Complex.one_re]
    simp only [cex_var_eq, cexEta]
    push_cast
    ring_nf
    rw [Real.sq_sqrt zero_le_two]
    norm_num
  refine ⟨cex_power_budget, hdiag, hval, ?_⟩
  rw [hdiag, hval]
  norm_num

/-- **Counterexample 4 (Theorem 1 / Eq. (12), line 156)**: under
all standing assumptions ($M = 2, K = 2, S = 1, N = 1, \tau_c = 2, p_c = p_d = 1, \eta_{m,k} = 1/4$,
feasible AP power $\mathbb{E}[\|x_m\|^2] \le 1$, unit RIS amplitude $\alpha_0 = 1$), the true
downlink achievable rate satisfies
`achievableRate = closedFormRateCascaded < closedFormRateUncorrelated`, strictly refuting
Eq. (12) as stated for general cascaded RIS links. -/
theorem counterexample_theorem1_ach_v :
    let P : Measure (RisSystemSpace 2 2 1 1 2) := risSystemMeasure cexBeta2 cexBetad
    let g := totalChannelRV cexH1 cexTheta sysH2 sysHd
    let gHat := systemChannelEstimate cexBeta2 cexH1 cexTheta cexBetad 1 cexPhi sysH2 sysHd sysW
    (∀ m : Fin 2, ∫ ω, ‖downlinkTransmitSignal 1 cexEta gHat sysS m ω‖ ^ 2 ∂P ≤ 1) ∧
      achievableRate P 1 cexEta g gHat sysS sysN 0 =
        closedFormRateCascaded 2 1 1 cexEta cexBeta2 cexH1 cexTheta cexBetad 0 ∧
      achievableRate P 1 cexEta g gHat sysS sysN 0 <
        closedFormRateUncorrelated 2 1 1 cexEta
          (fun m k ↦ totalChannelVar (fun s ↦ cexBeta2 s k) (cexH1 m) cexTheta (cexBetad m k))
          0 := by
  have hpow : ∀ m : Fin 2, ∫ ω, ‖downlinkTransmitSignal 1 cexEta
      (systemChannelEstimate cexBeta2 cexH1 cexTheta cexBetad 1 cexPhi sysH2 sysHd sysW)
      sysS m ω‖ ^ 2 ∂risSystemMeasure cexBeta2 cexBetad ≤ 1 := fun m ↦
    (integral_norm_sq_downlinkTransmitSignal_system_le_iff (β₂ := cexBeta2) (βd := cexBetad)
      (fun _ _ ↦ by norm_num [cexBeta2]) cexH1 cexTheta (fun _ _ ↦ by norm_num [cexBetad])
      zero_le_one zero_lt_one cexPhi_norm cexPhi_orth (η := cexEta) m
      (fun _ ↦ by norm_num [cexEta]) (hasLaw_sysH2 cexBeta2 cexBetad)
      (hasLaw_sysHd cexBeta2 cexBetad) (hasLaw_sysW cexBeta2 cexBetad)
      (iIndepFun_sysH2 cexBeta2 cexBetad) (iIndepFun_sysHd cexBeta2 cexBetad)
      (iIndepFun_sysW cexBeta2 cexBetad) (indepFun_sysH2_sysHd cexBeta2 cexBetad)
      (indepFun_sysH_sysW cexBeta2 cexBetad) (memLp_sysS cexBeta2 cexBetad)
      (integral_sysS cexBeta2 cexBetad) (integral_norm_sq_sysS cexBeta2 cexBetad)
      (iIndepFun_sysS cexBeta2 cexBetad) (indepFun_sysHW_sysS cexBeta2 cexBetad)).mpr
      (cex_power_budget m)
  have hr : achievableRate (risSystemMeasure cexBeta2 cexBetad) 1 cexEta
      (totalChannelRV cexH1 cexTheta sysH2 sysHd)
      (systemChannelEstimate cexBeta2 cexH1 cexTheta cexBetad 1 cexPhi sysH2 sysHd sysW)
      sysS sysN 0 = closedFormRateCascaded 2 1 1 cexEta cexBeta2 cexH1 cexTheta cexBetad 0 :=
    achievableRate_system_eq_closedFormRateCascaded (β₂ := cexBeta2) (βd := cexBetad)
      (fun _ _ ↦ by norm_num [cexBeta2]) cexH1 cexTheta (fun _ _ ↦ by norm_num [cexBetad])
      zero_le_one zero_le_one cexPhi_norm cexPhi_orth (η := cexEta)
      (fun _ _ ↦ by norm_num [cexEta]) 0 (hasLaw_sysH2 cexBeta2 cexBetad)
      (hasLaw_sysHd cexBeta2 cexBetad) (hasLaw_sysW cexBeta2 cexBetad)
      (iIndepFun_sysH2 cexBeta2 cexBetad) (iIndepFun_sysHd cexBeta2 cexBetad)
      (iIndepFun_sysW cexBeta2 cexBetad) (indepFun_sysH2_sysHd cexBeta2 cexBetad)
      (indepFun_sysH_sysW cexBeta2 cexBetad) (memLp_sysS cexBeta2 cexBetad)
      (integral_sysS cexBeta2 cexBetad) (integral_norm_sq_sysS cexBeta2 cexBetad)
      (iIndepFun_sysS cexBeta2 cexBetad) (hasLaw_sysN cexBeta2 cexBetad 0)
      (indepFun_sysHW_sysS cexBeta2 cexBetad) (indepFun_sysHWS_sysN cexBeta2 cexBetad 0)
  refine ⟨hpow, hr, ?_⟩
  rw [hr, closedFormRateCascaded_apply, closedFormRateUncorrelated_apply]
  have hpen : 0 < crossApRatePenalty 2 1 1 cexEta cexBeta2 cexH1 cexTheta cexBetad 0 := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hs : ∀ m k' : Fin 2, Real.sqrt (cexEta m k') = 1 / 2 := fun m k' ↦ by
      rw [cexEta, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [crossApRatePenalty_apply, cex_weight_eq, hs, cex_cov_eq, Fin.sum_univ_two,
      Finset.mem_univ, Finset.sum_erase_eq_sub, ↓reduceIte, zero_ne_one, one_ne_zero, star_one,
      mul_one, Complex.one_re]
    nlinarith [h2]
  have hnum_pos : 0 < 1 * (∑ m : Fin 2, Real.sqrt (cexEta m 0) *
      mmseEstimateVar 2 1
        (totalChannelVar (fun s ↦ cexBeta2 s 0) (cexH1 m) cexTheta (cexBetad m 0))) ^ 2 := by
    have hm : ∀ m : Fin 2, Real.sqrt (cexEta m 0) * mmseEstimateVar 2 1
        (totalChannelVar (fun s ↦ cexBeta2 s 0) (cexH1 m) cexTheta (cexBetad m 0)) = 4 / 5 := by
      intro m; rw [cex_gamma_eq, cexEta, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; norm_num
    simp_rw [hm, Fin.sum_univ_two]; norm_num
  have hdiag_nn : 0 ≤ 1 * ∑ k' : Fin 2, ∑ m : Fin 2, cexEta m k' *
      mmseEstimateVar 2 1
        (totalChannelVar (fun s ↦ cexBeta2 s k') (cexH1 m) cexTheta (cexBetad m k')) *
      totalChannelVar (fun s ↦ cexBeta2 s 0) (cexH1 m) cexTheta (cexBetad m 0) :=
    mul_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg (by norm_num [cexEta])
        (mmseEstimateVar_nonneg 2 zero_le_one (totalChannelVar_nonneg
          (fun _ ↦ by norm_num [cexBeta2]) _ _ (by norm_num [cexBetad]))))
        (totalChannelVar_nonneg (fun _ ↦ by norm_num [cexBeta2]) _ _ (by norm_num [cexBetad])))
  refine Real.logb_lt_logb one_lt_two (by positivity) ?_
  gcongr
  linarith

/-! ### Multi-AP, multi-user, multi-RIS intended-domain joint non-vacuity witnesses -/

/-- Correlated 2-element AP-to-RIS LoS rows (`[1, 1]` at both APs) for $M = 2, S = 2, N = 2$,
producing nonzero cross-AP RIS correlation ($c_{0,1,k} = 4$). -/
def wit2CorrH1 : Fin 2 → Fin 2 → Matrix Unit (Fin 2) ℂ :=
  fun _ _ ↦ Matrix.of fun _ _ ↦ 1

/-- Orthogonal 2-element AP-to-RIS LoS rows (`[1, 1]` at AP `0`, `[1, -1]` at AP `1`) for
$M = 2, S = 2, N = 2$. -/
def wit2H1 : Fin 2 → Fin 2 → Matrix Unit (Fin 2) ℂ :=
  fun m _ ↦ Matrix.of fun _ n ↦ if m.val = 0 then 1 else (if n.val = 0 then 1 else -1)

/-- Witness user-to-RIS large-scale fading $\beta_{2,k}^s = 1$. -/
def wit2Beta2 : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1

/-- Witness direct-link large-scale fading $\beta_{d,k}^m = 1$. -/
def wit2Betad : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1

/-- Witness feasible downlink power-control coefficients $\eta_{m,k} = 1/16$. -/
noncomputable def wit2Eta : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 16

/-- Witness unit RIS reflection amplitudes $\alpha_n = 1$. -/
def wit2Alpha : Fin 2 → ℝ := fun _ ↦ 1

/-- Witness nontrivial RIS phase shifts $\theta_0 = 0, \theta_1 = \pi/3$. -/
noncomputable def wit2Theta : Fin 2 → ℝ := fun n ↦ if n.val = 0 then 0 else Real.pi / 3

private lemma wit2Corr_var_one (m k : Fin 2) :
    totalChannelVar (fun s ↦ wit2Beta2 s k) (wit2CorrH1 m) 1 (wit2Betad m k) = 5 := by
  rw [totalChannelVar_apply, Fin.sum_univ_two]
  simp [wit2CorrH1, wit2Beta2, wit2Betad, Matrix.mul_apply]; norm_num

private lemma wit2Corr_cov_one (m m' k : Fin 2) (hmm' : m ≠ m') :
    totalChannelCov wit2Beta2 wit2CorrH1 1 wit2Betad m m' k = 4 := by
  rw [totalChannelCov_apply, Fin.sum_univ_two]
  simp [hmm', wit2CorrH1, wit2Beta2, Matrix.mul_apply]; norm_num

private lemma wit2_row_mul (m m' : Fin 2) :
    (wit2H1 m 0 * (wit2H1 m' 0)ᴴ) () () = if m = m' then 2 else 0 := by
  fin_cases m <;> fin_cases m' <;>
    simp [wit2H1, Matrix.mul_apply, Matrix.conjTranspose_apply]
  norm_num

private lemma wit2_var_one (m k : Fin 2) :
    totalChannelVar (fun s ↦ wit2Beta2 s k) (wit2H1 m) 1 (wit2Betad m k) = 5 := by
  rw [totalChannelVar_apply, Fin.sum_univ_two]
  have h0 := wit2_row_mul m m
  simp only [↓reduceIte] at h0
  have heq : ∀ s : Fin 2, wit2H1 m s * (1 : Matrix (Fin 2) (Fin 2) ℂ) * 1ᴴ * (wit2H1 m s)ᴴ =
      wit2H1 m 0 * (wit2H1 m 0)ᴴ := fun s ↦ by simp [wit2H1]
  simp only [heq, h0, wit2Beta2, wit2Betad]
  norm_num

private lemma wit2_cov_one (m m' k : Fin 2) (hmm' : m ≠ m') :
    totalChannelCov wit2Beta2 wit2H1 1 wit2Betad m m' k = 0 := by
  rw [totalChannelCov_apply, Fin.sum_univ_two]
  have h0 := wit2_row_mul m m'
  simp only [hmm', ↓reduceIte] at h0
  have h1 : (wit2H1 m 1 * (wit2H1 m' 1)ᴴ) () () = (wit2H1 m 0 * (wit2H1 m' 0)ᴴ) () () := rfl
  simp [hmm', h1, h0]

private lemma wit2_cov_theta (m m' k : Fin 2) (hmm' : m ≠ m') :
    totalChannelCov wit2Beta2 wit2H1 (risPhaseShiftMatrix wit2Alpha wit2Theta) wit2Betad m m' k =
      0 := by
  rw [totalChannelCov_indep_of_phase _ _ (α := wit2Alpha) (fun _ ↦ rfl) wit2Theta]
  exact wit2_cov_one m m' k hmm'

/-- **Intended-domain witness 1 (correlated multi-AP, multi-user, multi-RIS cascaded system)**:
for $M = 2$ APs, $K = 2$ users, $S = 2$ RISs, $N = 2$ reflecting elements per RIS, pilot length
$\tau_c = 2$, coherence period $\tau = 200$, non-orthogonal AP-to-RIS LoS rows `[1, 1]`, unit
amplitudes $\alpha_n = 1$, nontrivial phase shifts $\theta = (0, \pi/3)$, orthonormal pilots, and
power control $\eta_{m,k} = 1/16$, all hypotheses of `DownlinkRate.lean` hold **jointly**,
certifying strictly positive cross-AP penalty `0 < crossApRatePenalty`, strictly positive
`achievableRate = closedFormRateCascaded ≤ I(s_k; r_k) / log 2`, phase-shift invariance, and
strictly positive `sumRate` and `minUserRate`. -/
theorem intendedDomain_cascaded_ris_witness :
    let P : Measure (RisSystemSpace 2 2 2 2 2) := risSystemMeasure wit2Beta2 wit2Betad
    let Θ := risPhaseShiftMatrix wit2Alpha wit2Theta
    let g := totalChannelRV wit2CorrH1 Θ sysH2 sysHd
    let gHat := systemChannelEstimate wit2Beta2 wit2CorrH1 Θ wit2Betad 1 cexPhi sysH2 sysHd sysW
    let R : Fin 2 → ℝ := fun k ↦ achievableRate P 1 wit2Eta g gHat sysS sysN k
    (∀ m : Fin 2, ∫ ω, ‖downlinkTransmitSignal 1 wit2Eta gHat sysS m ω‖ ^ 2 ∂P ≤ 1) ∧
      (∀ k : Fin 2,
        0 < crossApRatePenalty 2 1 1 wit2Eta wit2Beta2 wit2CorrH1 Θ wit2Betad k ∧
        0 < R k ∧
        R k = closedFormRateCascaded 2 1 1 wit2Eta wit2Beta2 wit2CorrH1 1 wit2Betad k ∧
        R k ≤ (mutualInfoRV (sysS k)
          (downlinkReceivedSignal 1 wit2Eta g gHat sysS sysN k) P).toReal / Real.log 2) ∧
      0 < sumRate 2 200 R ∧
      0 < minUserRate (K := 2) Finset.univ_nonempty R := by
  let Θ := risPhaseShiftMatrix wit2Alpha wit2Theta
  let P : Measure (RisSystemSpace 2 2 2 2 2) := risSystemMeasure wit2Beta2 wit2Betad
  have hvarΘ : ∀ m k : Fin 2,
      totalChannelVar (fun s ↦ wit2Beta2 s k) (wit2CorrH1 m) Θ (wit2Betad m k) = 5 := fun m k ↦ by
    rw [totalChannelVar_indep_of_phase _ _ (α := wit2Alpha) (fun _ ↦ rfl) wit2Theta,
      wit2Corr_var_one m k]
  have hgamΘ : ∀ m k : Fin 2, mmseEstimateVar 2 1
      (totalChannelVar (fun s ↦ wit2Beta2 s k) (wit2CorrH1 m) Θ (wit2Betad m k)) = 50 / 11 := by
    intro m k; rw [hvarΘ m k, mmseEstimateVar_apply]; norm_num
  have hpow : ∀ m : Fin 2, ∫ ω, ‖downlinkTransmitSignal 1 wit2Eta
      (systemChannelEstimate wit2Beta2 wit2CorrH1 Θ wit2Betad 1 cexPhi sysH2 sysHd sysW)
      sysS m ω‖ ^ 2 ∂P ≤ 1 := by
    intro m
    refine (integral_norm_sq_downlinkTransmitSignal_system_le_iff
      (β₂ := wit2Beta2) (βd := wit2Betad) (fun _ _ ↦ by norm_num [wit2Beta2]) wit2CorrH1
      Θ (fun _ _ ↦ by norm_num [wit2Betad]) zero_le_one zero_lt_one cexPhi_norm cexPhi_orth
      (η := wit2Eta) m (fun _ ↦ by norm_num [wit2Eta]) (hasLaw_sysH2 wit2Beta2 wit2Betad)
      (hasLaw_sysHd wit2Beta2 wit2Betad) (hasLaw_sysW wit2Beta2 wit2Betad)
      (iIndepFun_sysH2 wit2Beta2 wit2Betad) (iIndepFun_sysHd wit2Beta2 wit2Betad)
      (iIndepFun_sysW wit2Beta2 wit2Betad) (indepFun_sysH2_sysHd wit2Beta2 wit2Betad)
      (indepFun_sysH_sysW wit2Beta2 wit2Betad) (memLp_sysS wit2Beta2 wit2Betad)
      (integral_sysS wit2Beta2 wit2Betad) (integral_norm_sq_sysS wit2Beta2 wit2Betad)
      (iIndepFun_sysS wit2Beta2 wit2Betad) (indepFun_sysHW_sysS wit2Beta2 wit2Betad)).mpr ?_
    simp_rw [hgamΘ, wit2Eta]; norm_num
  have huser : ∀ k : Fin 2,
      0 < crossApRatePenalty 2 1 1 wit2Eta wit2Beta2 wit2CorrH1 Θ wit2Betad k ∧
      0 < achievableRate P 1 wit2Eta (totalChannelRV wit2CorrH1 Θ sysH2 sysHd)
        (systemChannelEstimate wit2Beta2 wit2CorrH1 Θ wit2Betad 1 cexPhi sysH2 sysHd sysW)
        sysS sysN k ∧
      achievableRate P 1 wit2Eta (totalChannelRV wit2CorrH1 Θ sysH2 sysHd)
        (systemChannelEstimate wit2Beta2 wit2CorrH1 Θ wit2Betad 1 cexPhi sysH2 sysHd sysW)
        sysS sysN k =
        closedFormRateCascaded 2 1 1 wit2Eta wit2Beta2 wit2CorrH1 1 wit2Betad k ∧
      achievableRate P 1 wit2Eta (totalChannelRV wit2CorrH1 Θ sysH2 sysHd)
        (systemChannelEstimate wit2Beta2 wit2CorrH1 Θ wit2Betad 1 cexPhi sysH2 sysHd sysW)
        sysS sysN k ≤
        (mutualInfoRV (sysS k) (downlinkReceivedSignal 1 wit2Eta
          (totalChannelRV wit2CorrH1 Θ sysH2 sysHd)
          (systemChannelEstimate wit2Beta2 wit2CorrH1 Θ wit2Betad 1 cexPhi sysH2 sysHd sysW)
          sysS sysN k) P).toReal / Real.log 2 := by
    intro k
    have hphase := achievableRate_system_indep_of_phase (β₂ := wit2Beta2) (βd := wit2Betad)
      (fun _ _ ↦ by norm_num [wit2Beta2]) wit2CorrH1 (α := wit2Alpha) (fun _ ↦ rfl) wit2Theta
      (fun _ _ ↦ by norm_num [wit2Betad]) zero_le_one zero_le_one cexPhi_norm cexPhi_orth
      (η := wit2Eta) (fun _ _ ↦ by norm_num [wit2Eta]) k (hasLaw_sysH2 wit2Beta2 wit2Betad)
      (hasLaw_sysHd wit2Beta2 wit2Betad) (hasLaw_sysW wit2Beta2 wit2Betad)
      (iIndepFun_sysH2 wit2Beta2 wit2Betad) (iIndepFun_sysHd wit2Beta2 wit2Betad)
      (iIndepFun_sysW wit2Beta2 wit2Betad) (indepFun_sysH2_sysHd wit2Beta2 wit2Betad)
      (indepFun_sysH_sysW wit2Beta2 wit2Betad) (memLp_sysS wit2Beta2 wit2Betad)
      (integral_sysS wit2Beta2 wit2Betad) (integral_norm_sq_sysS wit2Beta2 wit2Betad)
      (iIndepFun_sysS wit2Beta2 wit2Betad) (hasLaw_sysN wit2Beta2 wit2Betad k)
      (indepFun_sysHW_sysS wit2Beta2 wit2Betad) (indepFun_sysHWS_sysN wit2Beta2 wit2Betad k)
    have hmi := closedFormRateCascaded_le_mutualInfoRV_div_log_two
      (β₂ := wit2Beta2) (βd := wit2Betad) (fun _ _ ↦ by norm_num [wit2Beta2]) wit2CorrH1
      Θ (fun _ _ ↦ by norm_num [wit2Betad]) zero_le_one zero_le_one cexPhi_norm cexPhi_orth
      (η := wit2Eta) (fun _ _ ↦ by norm_num [wit2Eta]) k (hasLaw_sysH2 wit2Beta2 wit2Betad)
      (hasLaw_sysHd wit2Beta2 wit2Betad) (hasLaw_sysW wit2Beta2 wit2Betad)
      (iIndepFun_sysH2 wit2Beta2 wit2Betad) (iIndepFun_sysHd wit2Beta2 wit2Betad)
      (iIndepFun_sysW wit2Beta2 wit2Betad) (indepFun_sysH2_sysHd wit2Beta2 wit2Betad)
      (indepFun_sysH_sysW wit2Beta2 wit2Betad) (hasLaw_sysS wit2Beta2 wit2Betad)
      (iIndepFun_sysS wit2Beta2 wit2Betad) (hasLaw_sysN wit2Beta2 wit2Betad k)
      (indepFun_sysHW_sysS wit2Beta2 wit2Betad) (indepFun_sysHWS_sysN wit2Beta2 wit2Betad k)
    have hpen_one :
        0 < crossApRatePenalty 2 1 1 wit2Eta wit2Beta2 wit2CorrH1 1 wit2Betad k := by
      have hw : ∀ m k', mmseWeight 2 1
          (totalChannelVar (fun s ↦ wit2Beta2 s k') (wit2CorrH1 m) 1 (wit2Betad m k')) =
          5 * Real.sqrt 2 / 11 := by
        intro m k'; rw [wit2Corr_var_one m k', mmseWeight_apply]; norm_num; ring
      have hs : ∀ m k', Real.sqrt (wit2Eta m k') = 1 / 4 := fun m k' ↦ by
        rw [wit2Eta, show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hcov : ∀ m m' k' : Fin 2, m ≠ m' →
          totalChannelCov wit2Beta2 wit2CorrH1 1 wit2Betad m m' k' = 4 := wit2Corr_cov_one
      simp only [crossApRatePenalty_apply, hw, hs, Fin.sum_univ_two, Finset.mem_univ,
        Finset.sum_erase_eq_sub]
      rw [hcov 0 1 k zero_ne_one, hcov 0 1 0 zero_ne_one, hcov 0 1 1 zero_ne_one,
        hcov 1 0 k one_ne_zero, hcov 1 0 0 one_ne_zero, hcov 1 0 1 one_ne_zero]
      norm_num
    have hpen_Θ :
        0 < crossApRatePenalty 2 1 1 wit2Eta wit2Beta2 wit2CorrH1 Θ wit2Betad k := by
      rwa [crossApRatePenalty_indep_of_phase 2 1 1 wit2Eta wit2Beta2 wit2CorrH1
        (α := wit2Alpha) (fun _ ↦ rfl) wit2Theta wit2Betad k]
    have hr_pos : 0 < closedFormRateCascaded 2 1 1 wit2Eta wit2Beta2 wit2CorrH1 1 wit2Betad k := by
      rw [closedFormRateCascaded_apply]
      have hnum_pos : 0 < 1 * (∑ m : Fin 2, Real.sqrt (wit2Eta m k) *
          mmseEstimateVar 2 1
            (totalChannelVar (fun s ↦ wit2Beta2 s k) (wit2CorrH1 m) 1 (wit2Betad m k))) ^ 2 := by
        have hgam1 : ∀ m, mmseEstimateVar 2 1
            (totalChannelVar (fun s ↦ wit2Beta2 s k) (wit2CorrH1 m) 1 (wit2Betad m k)) =
            50 / 11 := by
          intro m; rw [wit2Corr_var_one m k, mmseEstimateVar_apply]; norm_num
        have heta : ∀ m, Real.sqrt (wit2Eta m k) = 1 / 4 := fun m ↦ by
          rw [wit2Eta, show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        simp_rw [hgam1, heta, Fin.sum_univ_two]; norm_num
      have hden_pos : 0 < 1 * (∑ k' : Fin 2, ∑ m : Fin 2, wit2Eta m k' *
            mmseEstimateVar 2 1
              (totalChannelVar (fun s ↦ wit2Beta2 s k') (wit2CorrH1 m) 1 (wit2Betad m k')) *
            totalChannelVar (fun s ↦ wit2Beta2 s k) (wit2CorrH1 m) 1 (wit2Betad m k)) +
          crossApRatePenalty 2 1 1 wit2Eta wit2Beta2 wit2CorrH1 1 wit2Betad k + 1 := by
        have hterm_nn : ∀ m k' : Fin 2, 0 ≤ wit2Eta m k' *
            mmseEstimateVar 2 1
              (totalChannelVar (fun s ↦ wit2Beta2 s k') (wit2CorrH1 m) 1 (wit2Betad m k')) *
            totalChannelVar (fun s ↦ wit2Beta2 s k) (wit2CorrH1 m) 1 (wit2Betad m k) :=
          fun m k' ↦ by
            rw [wit2Corr_var_one m k', wit2Corr_var_one m k, mmseEstimateVar_apply]
            norm_num [wit2Eta]
        have hsum_nn : 0 ≤ ∑ k' : Fin 2, ∑ m : Fin 2, wit2Eta m k' *
            mmseEstimateVar 2 1
              (totalChannelVar (fun s ↦ wit2Beta2 s k') (wit2CorrH1 m) 1 (wit2Betad m k')) *
            totalChannelVar (fun s ↦ wit2Beta2 s k) (wit2CorrH1 m) 1 (wit2Betad m k) :=
          Finset.sum_nonneg fun k' _ ↦ Finset.sum_nonneg fun m _ ↦ hterm_nn m k'
        linarith
      exact Real.logb_pos one_lt_two (lt_add_of_pos_right 1 (div_pos hnum_pos hden_pos))
    refine ⟨hpen_Θ, hphase.symm ▸ hr_pos, hphase, ?_⟩
    rwa [hphase, ← closedFormRateCascaded_indep_of_phase 2 1 1 wit2Eta wit2Beta2 wit2CorrH1
      (α := wit2Alpha) (fun _ ↦ rfl) wit2Theta wit2Betad k]
  refine ⟨hpow, huser, ?_, ?_⟩
  · rw [sumRate_apply]
    exact mul_pos (by norm_num) (Finset.sum_pos (fun k _ ↦ (huser k).2.1) Finset.univ_nonempty)
  · rw [minUserRate_apply]
    exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ (huser k).2.1

/-- **Intended-domain witness 2 (active RIS with orthogonal AP-to-RIS LoS rows)**: with
$M = 2$ APs, $K = 2$ users, $S = 2$ active RISs ($\beta_{2,k}^s = 1 > 0$), $N = 2$ elements, and
orthogonal AP-to-RIS LoS rows $[1, 1]$ and $[1, -1]$, the cross-AP channel covariance vanishes
($c_{0,1,k} = 0$) while the RIS array gain remains strictly active ($\rho_{m,k} = 5 >
\beta_{d,k}^m = 1$), achieving strictly positive
`achievableRate = closedFormRateUncorrelated ≤ I(s_k; r_k) / log 2`. -/
theorem intendedDomain_orthogonal_los_ris_witness :
    let P : Measure (RisSystemSpace 2 2 2 2 2) := risSystemMeasure wit2Beta2 wit2Betad
    let Θ := risPhaseShiftMatrix wit2Alpha wit2Theta
    let g := totalChannelRV wit2H1 Θ sysH2 sysHd
    let gHat := systemChannelEstimate wit2Beta2 wit2H1 Θ wit2Betad 1 cexPhi sysH2 sysHd sysW
    let ρ : Fin 2 → Fin 2 → ℝ := fun m k ↦
      totalChannelVar (fun s ↦ wit2Beta2 s k) (wit2H1 m) Θ (wit2Betad m k)
    (∀ m m' k : Fin 2, m ≠ m' → totalChannelCov wit2Beta2 wit2H1 Θ wit2Betad m m' k = 0) ∧
      (∀ m k : Fin 2, wit2Betad m k < ρ m k) ∧
      (∀ k : Fin 2,
        0 < achievableRate P 1 wit2Eta g gHat sysS sysN k ∧
        achievableRate P 1 wit2Eta g gHat sysS sysN k =
          closedFormRateUncorrelated 2 1 1 wit2Eta ρ k ∧
        closedFormRateUncorrelated 2 1 1 wit2Eta ρ k ≤
          (mutualInfoRV (sysS k)
            (downlinkReceivedSignal 1 wit2Eta g gHat sysS sysN k) P).toReal / Real.log 2) := by
  let Θ := risPhaseShiftMatrix wit2Alpha wit2Theta
  let P : Measure (RisSystemSpace 2 2 2 2 2) := risSystemMeasure wit2Beta2 wit2Betad
  have hcov0 : ∀ m m' k : Fin 2, m ≠ m' →
      totalChannelCov wit2Beta2 wit2H1 Θ wit2Betad m m' k = 0 := fun m m' k hmm' ↦
    wit2_cov_theta m m' k hmm'
  have hrho_gt : ∀ m k : Fin 2,
      wit2Betad m k < totalChannelVar (fun s ↦ wit2Beta2 s k) (wit2H1 m) Θ (wit2Betad m k) := by
    intro m k
    rw [totalChannelVar_indep_of_phase _ _ (α := wit2Alpha) (fun _ ↦ rfl) wit2Theta,
      wit2_var_one m k, wit2Betad]
    norm_num
  refine ⟨hcov0, hrho_gt, fun k ↦ ?_⟩
  have hunc := achievableRate_system_eq_closedFormRateUncorrelated_of_cov_eq_zero
    (β₂ := wit2Beta2) (βd := wit2Betad) (fun _ _ ↦ by norm_num [wit2Beta2]) wit2H1 Θ
    (fun _ _ ↦ by norm_num [wit2Betad]) zero_le_one zero_le_one
    cexPhi_norm cexPhi_orth (η := wit2Eta) (fun _ _ ↦ by norm_num [wit2Eta]) k
    (hasLaw_sysH2 wit2Beta2 wit2Betad) (hasLaw_sysHd wit2Beta2 wit2Betad)
    (hasLaw_sysW wit2Beta2 wit2Betad) (iIndepFun_sysH2 wit2Beta2 wit2Betad)
    (iIndepFun_sysHd wit2Beta2 wit2Betad) (iIndepFun_sysW wit2Beta2 wit2Betad)
    (indepFun_sysH2_sysHd wit2Beta2 wit2Betad) (indepFun_sysH_sysW wit2Beta2 wit2Betad)
    (memLp_sysS wit2Beta2 wit2Betad) (integral_sysS wit2Beta2 wit2Betad)
    (integral_norm_sq_sysS wit2Beta2 wit2Betad) (iIndepFun_sysS wit2Beta2 wit2Betad)
    (hasLaw_sysN wit2Beta2 wit2Betad k) (indepFun_sysHW_sysS wit2Beta2 wit2Betad)
    (indepFun_sysHWS_sysN wit2Beta2 wit2Betad k) fun m m' hmm' ↦ hcov0 m m' k hmm'
  have hmi := closedFormRateUncorrelated_le_mutualInfoRV_div_log_two_of_cov_eq_zero
    (β₂ := wit2Beta2) (βd := wit2Betad) (fun _ _ ↦ by norm_num [wit2Beta2]) wit2H1 Θ
    (fun _ _ ↦ by norm_num [wit2Betad]) zero_le_one zero_le_one
    cexPhi_norm cexPhi_orth (η := wit2Eta) (fun _ _ ↦ by norm_num [wit2Eta]) k
    (hasLaw_sysH2 wit2Beta2 wit2Betad) (hasLaw_sysHd wit2Beta2 wit2Betad)
    (hasLaw_sysW wit2Beta2 wit2Betad) (iIndepFun_sysH2 wit2Beta2 wit2Betad)
    (iIndepFun_sysHd wit2Beta2 wit2Betad) (iIndepFun_sysW wit2Beta2 wit2Betad)
    (indepFun_sysH2_sysHd wit2Beta2 wit2Betad) (indepFun_sysH_sysW wit2Beta2 wit2Betad)
    (hasLaw_sysS wit2Beta2 wit2Betad) (iIndepFun_sysS wit2Beta2 wit2Betad)
    (hasLaw_sysN wit2Beta2 wit2Betad k) (indepFun_sysHW_sysS wit2Beta2 wit2Betad)
    (indepFun_sysHWS_sysN wit2Beta2 wit2Betad k) fun m m' hmm' ↦ hcov0 m m' k hmm'
  have hpos : 0 < closedFormRateUncorrelated 2 1 1 wit2Eta
      (fun m k' ↦ totalChannelVar (fun s ↦ wit2Beta2 s k') (wit2H1 m) Θ (wit2Betad m k')) k := by
    rw [closedFormRateUncorrelated_indep_of_phase 2 1 1 wit2Eta wit2Beta2 wit2H1
      (α := wit2Alpha) (fun _ ↦ rfl) wit2Theta wit2Betad k, closedFormRateUncorrelated_apply]
    simp_rw [wit2_var_one, mmseEstimateVar_apply, wit2Eta]
    refine Real.logb_pos one_lt_two ?_
    have hs4 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [Fin.sum_univ_two, hs4]
    norm_num
  exact ⟨hunc.symm ▸ hpos, hunc, hmi⟩

end Papers.arxiv_2105_02986
