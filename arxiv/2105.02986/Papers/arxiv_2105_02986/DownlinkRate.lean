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

public import Papers.arxiv_2105_02986.DownlinkMoments
public import Papers.arxiv_2105_02986.DownlinkSignal

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments

/-!
# Closed-Form Downlink Achievable Rate Theorems for RIS-Aided Cell-Free Massive MIMO

This module assembles the Section II cascaded RIS channel model, the Section III uplink MMSE
channel estimation protocol, the Section IV conjugate-beamforming signal decomposition and Shannon
mutual-information lower bound, and the Appendix A fourth-moment evaluations into end-to-end
closed-form downlink rate theorems for `arXiv:2105.02986v2` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2105.02986».uncorrelated_beamformingUncertainty_multiUserInterference`,
  `Papers.«arxiv-2105.02986».uncorrelated_multiUserInterference_of_ne`:
  pairwise orthogonality between $\mathcal{B}_k$ and $\mathcal{U}_{kk'}$ ($k' \ne k$) and between
  distinct multi-user interference coefficients $\mathcal{U}_{kk_1}, \mathcal{U}_{kk_2}$
  ($k_1 \ne k_2$) under `jointChannelEstimateCov`.
* `Papers.«arxiv-2105.02986».integral_norm_sq_downlinkTransmitSignal_system_eq`,
  `Papers.«arxiv-2105.02986».integral_norm_sq_downlinkTransmitSignal_system_le_iff`:
  end-to-end AP transmit power identity and constraint equivalence $\mathbb{E}[\|x_m\|^2] \le p_d
  \iff \sum_{k=1}^K \eta_{m,k} \gamma_{m,k} \le 1$ on `systemChannelEstimate`.
* `Papers.«arxiv-2105.02986».effectiveNoiseVar_system_eq`,
  `Papers.«arxiv-2105.02986».achievableRate_system_eq_closedFormRateCascaded`,
  `Papers.«arxiv-2105.02986».closedFormRateCascaded_le_mutualInfoRV_div_log_two`,
  `Papers.«arxiv-2105.02986».achievableRate_system_indep_of_phase`:
  sharp closed-form evaluation of `effectiveNoiseVar` and `achievableRate` in the Section II
  cascaded RIS-CF-mMIMO system, end-to-end Shannon mutual-information lower bound
  $R_k \le I(s_k; r_k) / \log 2$, and invariance of `achievableRate` under unit-amplitude RIS
  phase shifts $\theta$.
* `Papers.«arxiv-2105.02986».achievableRate_system_eq_closedFormRateUncorrelated_of_cov_eq_zero`,
  `Papers.«arxiv-2105.02986».closedFormRateUncorrelated_le_mutualInfoRV_div_log_two_of_cov_eq_zero`,
  `Papers.«arxiv-2105.02986».achievableRate_independent_eq_closedFormRateUncorrelated`,
  `Papers.«arxiv-2105.02986».closedFormRateUncorrelated_le_mutualInfoRV_div_log_two_independent`:
  exact specialization to `closedFormRateUncorrelated` (Eq. (12)) when cross-AP channel
  covariances vanish ($c_{m,m',k} = 0$ for $m \ne m'$) or when channels $g_{m,k}$ are mutually
  independent across access points and users.

## Source correspondence

* Section IV & Appendix A (`ICC_B_arxiv.tex`, lines 124–168 and
  280–310, Eqs. (9)–(12), Theorem 1, Eqs. (17), (18), (20)):
  `integral_norm_sq_downlinkTransmitSignal_system_le_iff`,
  `uncorrelated_beamformingUncertainty_multiUserInterference`,
  `uncorrelated_multiUserInterference_of_ne`,
  `effectiveNoiseVar_system_eq`, `achievableRate_system_eq_closedFormRateCascaded`,
  `closedFormRateCascaded_le_mutualInfoRV_div_log_two`,
  `achievableRate_system_indep_of_phase`,
  `achievableRate_system_eq_closedFormRateUncorrelated_of_cov_eq_zero`,
  `achievableRate_independent_eq_closedFormRateUncorrelated`.

## Formalization notes

In the cascaded RIS channel model of Section II, shared user-to-RIS links $\mathbf{h}_{2,k}^s$
couple $g_{m,k}$ and $g_{m',k}$ across distinct access points $m \ne m'$ with covariance
$c_{m,m',k}$. Consequently, `achievableRate_system_eq_closedFormRateCascaded` includes the
exact cross-AP variance term `crossApRatePenalty`, reducing to Eq. (12)
(`closedFormRateUncorrelated`) when $c_{m,m',k} = 0$ ($m \ne m'$) or under mutually independent
channels; see `README.md#formalization-notes` and `Counterexamples.lean`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ComplexOrder Matrix

namespace Papers.arxiv_2105_02986

/-! ### Internal measurable channel-and-estimate map helpers -/

private noncomputable def cascadedChannelEstMap {M K S N τc : ℕ}
    (β₂ : Fin S → Fin K → ℝ) (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (βd : Fin M → Fin K → ℝ) (pc : ℝ)
    (φ : Fin K → Fin τc → ℂ)
    (x : ((Fin S × Fin K → Fin N → ℂ) × (Fin M × Fin K → ℂ)) × (Fin M → Fin τc → ℂ)) :
    (Fin M → Fin K → ℂ) × (Fin M → Fin K → ℂ) :=
  let gVal : Fin M → Fin K → ℂ := fun m k ↦
    (∑ s : Fin S, ((h₁ m s * Θ) *ᵥ x.1.1 (s, k)) ()) + x.1.2 (m, k)
  let gHatVal : Fin M → Fin K → ℂ := fun m k ↦
    (mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s k) (h₁ m) Θ (βd m k)) : ℂ) *
      (star (φ k) ⬝ᵥ ((Real.sqrt (τc * pc) : ℂ) • (∑ j : Fin K, gVal m j • φ j) + x.2 m))
  (gVal, gHatVal)

private lemma measurable_cascadedChannelEstMap {M K S N τc : ℕ}
    (β₂ : Fin S → Fin K → ℝ) (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (βd : Fin M → Fin K → ℝ) (pc : ℝ)
    (φ : Fin K → Fin τc → ℂ) :
    Measurable (cascadedChannelEstMap β₂ h₁ Θ βd pc φ) := by
  have hg : ∀ m k, Measurable
      (fun x : ((Fin S × Fin K → Fin N → ℂ) × (Fin M × Fin K → ℂ)) × (Fin M → Fin τc → ℂ) ↦
        (∑ s : Fin S, ((h₁ m s * Θ) *ᵥ x.1.1 (s, k)) ()) + x.1.2 (m, k)) := by
    intro m k
    refine (Finset.measurable_sum _ fun s _ ↦ ?_).add
      ((measurable_pi_apply (m, k)).comp (measurable_snd.comp measurable_fst))
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun n _ ↦ measurable_const.mul
      ((measurable_pi_apply n).comp
        ((measurable_pi_apply (s, k)).comp (measurable_fst.comp measurable_fst)))
  refine (measurable_pi_iff.mpr fun m ↦ measurable_pi_iff.mpr fun k ↦ hg m k).prodMk
    (measurable_pi_iff.mpr fun m ↦ measurable_pi_iff.mpr fun k ↦ ?_)
  refine measurable_const.mul ?_
  simp only [dotProduct, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  refine Finset.measurable_sum _ fun t _ ↦ measurable_const.mul ?_
  refine (measurable_const.mul
      (Finset.measurable_sum _ fun j _ ↦ (hg m j).mul measurable_const)).add
    ((measurable_pi_apply t).comp ((measurable_pi_apply m).comp measurable_snd))

private lemma cascadedChannelEstMap_comp_eq {Ω : Type*} {M K S N τc : ℕ}
    (β₂ : Fin S → Fin K → ℝ) (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (βd : Fin M → Fin K → ℝ) (pc : ℝ)
    (φ : Fin K → Fin τc → ℂ) (h₂ : Fin S → Fin K → Ω → Fin N → ℂ)
    (hd : Fin M → Fin K → Ω → ℂ) (w : Fin M → Ω → Fin τc → ℂ) :
    (fun ω ↦ (fun m j ↦ totalChannelRV h₁ Θ h₂ hd m j ω,
      fun m j ↦ systemChannelEstimate β₂ h₁ Θ βd pc φ h₂ hd w m j ω)) =
      cascadedChannelEstMap β₂ h₁ Θ βd pc φ ∘
        fun ω ↦ ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
          fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω) := by
  funext ω
  simp [cascadedChannelEstMap, totalChannelRV_apply, systemChannelEstimate_apply,
    mmseChannelEstimate_apply, projectedPilotSignal_apply, uplinkPilotSignal_def]

private noncomputable def independentChannelEstMap {M K τc : ℕ}
    (ρ : Fin M → Fin K → ℝ) (pc : ℝ) (φ : Fin K → Fin τc → ℂ)
    (x : (Fin M × Fin K → ℂ) × (Fin M → Fin τc → ℂ)) :
    (Fin M → Fin K → ℂ) × (Fin M → Fin K → ℂ) :=
  (fun m k ↦ x.1 (m, k), fun m k ↦
    (mmseWeight τc pc (ρ m k) : ℂ) *
      (star (φ k) ⬝ᵥ ((Real.sqrt (τc * pc) : ℂ) • (∑ j : Fin K, x.1 (m, j) • φ j) + x.2 m)))

private lemma measurable_independentChannelEstMap {M K τc : ℕ}
    (ρ : Fin M → Fin K → ℝ) (pc : ℝ) (φ : Fin K → Fin τc → ℂ) :
    Measurable (independentChannelEstMap ρ pc φ) := by
  have hg : ∀ m k, Measurable (fun x : (Fin M × Fin K → ℂ) × (Fin M → Fin τc → ℂ) ↦ x.1 (m, k)) :=
    fun m k ↦ (measurable_pi_apply (m, k)).comp measurable_fst
  refine (measurable_pi_iff.mpr fun m ↦ measurable_pi_iff.mpr fun k ↦ hg m k).prodMk
    (measurable_pi_iff.mpr fun m ↦ measurable_pi_iff.mpr fun k ↦ ?_)
  refine measurable_const.mul ?_
  simp only [dotProduct, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  refine Finset.measurable_sum _ fun t _ ↦ measurable_const.mul ?_
  refine (measurable_const.mul
      (Finset.measurable_sum _ fun j _ ↦ (hg m j).mul measurable_const)).add
    ((measurable_pi_apply t).comp ((measurable_pi_apply m).comp measurable_snd))

private lemma independentChannelEstMap_comp_eq {Ω : Type*} {M K τc : ℕ}
    (ρ : Fin M → Fin K → ℝ) (pc : ℝ) (φ : Fin K → Fin τc → ℂ)
    (g : Fin M → Fin K → Ω → ℂ) (w : Fin M → Ω → Fin τc → ℂ) :
    (fun ω ↦ (fun m j ↦ g m j ω,
      fun m j ↦ independentChannelEstimate ρ pc φ g w m j ω)) =
      independentChannelEstMap ρ pc φ ∘
        fun ω ↦ (fun p : Fin M × Fin K ↦ g p.1 p.2 ω, fun m ↦ w m ω) := by
  funext ω
  simp [independentChannelEstMap, independentChannelEstimate_apply, mmseChannelEstimate_apply,
    projectedPilotSignal_apply, uplinkPilotSignal_def]

/-! ### Appendix A pairwise orthogonality of $\mathcal{B}_k$ and $\mathcal{U}_{kk'}$ -/

private lemma integral_four_pair_of_hasLaw_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M K : ℕ}
    {C : Matrix ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ((Fin M × Fin K) ⊕ (Fin M × Fin K)) ℂ}
    (hC : C.PosSemidef) {g gHat : Fin M → Fin K → Ω → ℂ}
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω)) (properComplexGaussianMeasure 0 C) P)
    (m m' : Fin M) (k k₁ k₂ : Fin K) :
    ∫ ω, (g m k ω * star (gHat m k₁ ω)) * star (g m' k ω * star (gHat m' k₂ ω)) ∂P =
      C (Sum.inl (m, k)) (Sum.inr (m, k₁)) * C (Sum.inr (m', k₂)) (Sum.inl (m', k)) +
        C (Sum.inl (m, k)) (Sum.inl (m', k)) * C (Sum.inr (m', k₂)) (Sum.inr (m, k₁)) := by
  let i : (Fin M × Fin K) ⊕ (Fin M × Fin K) := Sum.inl (m, k)
  let j : (Fin M × Fin K) ⊕ (Fin M × Fin K) := Sum.inr (m, k₁)
  let k₀ : (Fin M × Fin K) ⊕ (Fin M × Fin K) := Sum.inr (m', k₂)
  let l₀ : (Fin M × Fin K) ⊕ (Fin M × Fin K) := Sum.inl (m', k)
  let a : Fin 2 → ((Fin M × Fin K) ⊕ (Fin M × Fin K)) := ![i, k₀]
  let b : Fin 2 → ((Fin M × Fin K) ⊕ (Fin M × Fin K)) := ![j, l₀]
  let f : (((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℂ) → ℂ := fun z ↦
    (∏ r : Fin 2, (z (a r) - (0 : ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℂ) (a r))) *
      (∏ r : Fin 2, star (z (b r) - (0 : ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℂ) (b r)))
  have hf_meas : AEStronglyMeasurable f (properComplexGaussianMeasure 0 C) :=
    (by fun_prop : Continuous f).aestronglyMeasurable
  have hf_eq : (fun ω ↦ (g m k ω * star (gHat m k₁ ω)) * star (g m' k ω * star (gHat m' k₂ ω))) =
      f ∘ fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
        (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω) := by
    funext ω
    simp only [Function.comp_apply, f, Fin.prod_univ_two]
    change (g m k ω * star (gHat m k₁ ω)) * star (g m' k ω * star (gHat m' k₂ ω)) =
      (g m k ω - 0) * (gHat m' k₂ ω - 0) * (star (gHat m k₁ ω - 0) * star (g m' k ω - 0))
    simp only [sub_zero, star_mul', star_star]; ring
  rw [hf_eq, hjoint.integral_comp hf_meas,
    integral_prod_mul_prod_conj_sub_properComplexGaussianMeasure 0 hC a b]
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    rcases h01 (σ 0) with h0 | h0 <;> rcases h01 (σ 1) with h1 | h1
    · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    · left; ext x; fin_cases x <;> simp [h0, h1]
    · right; ext x; fin_cases x <;> simp [h0, h1]
    · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  rw [hperm, Finset.sum_pair (by intro h; have := Equiv.congr_fun h 0; simp at this)]
  simp only [Fin.prod_univ_two, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  rfl

/-- Under `jointChannelEstimateCov`, the beamforming gain uncertainty $\mathcal{B}_k$ is orthogonal
to every interfering-user coefficient $\mathcal{U}_{kk'}$ ($k' \ne k$):
$\int \mathcal{B}_k(\omega)\,\overline{\mathcal{U}_{kk'}(\omega)}\,dP = 0$. -/
theorem uncorrelated_beamformingUncertainty_multiUserInterference
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M K S N : ℕ} (τc : ℕ)
    (β₂ : Fin S → Fin K → ℝ) (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (βd : Fin M → Fin K → ℝ) (pc pd : ℝ)
    (η : Fin M → Fin K → ℝ) {g gHat : Fin M → Fin K → Ω → ℂ}
    (hC : (jointChannelEstimateCov τc β₂ h₁ Θ βd pc).PosSemidef)
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω))
      (properComplexGaussianMeasure 0 (jointChannelEstimateCov τc β₂ h₁ Θ βd pc)) P)
    {k k' : Fin K} (hk' : k' ≠ k) :
    ∫ ω, beamformingUncertainty P pd η g gHat k ω *
      star (multiUserInterference pd η g gHat k k' ω) ∂P = 0 := by
  have : IsProbabilityMeasure P := hjoint.isProbabilityMeasure
  have hU_mean : ∫ ω, star (multiUserInterference pd η g gHat k k' ω) ∂P = 0 := by
    simp only [Complex.star_def, integral_conj]
    rw [multiUserInterference_def, integral_const_mul]
    have hsum_int : ∀ m ∈ (Finset.univ : Finset (Fin M)),
        Integrable (fun ω ↦ (Real.sqrt (η m k') : ℂ) * g m k ω * star (gHat m k' ω)) P :=
      fun m _ ↦ by
        simpa [mul_assoc] using
          ((memLp_mul_star_of_hasLaw_joint hjoint m k m k').integrable one_le_two).const_mul _
    rw [integral_finsetSum Finset.univ hsum_int]
    have hz : (∑ m : Fin M,
        ∫ ω, (Real.sqrt (η m k') : ℂ) * g m k ω * star (gHat m k' ω) ∂P) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      simp only [mul_assoc, integral_const_mul, integral_mul_star_of_hasLaw_joint hC hjoint,
        jointChannelEstimateCov_inl_inr, hk'.symm, ↓reduceIte, mul_zero]
    rw [hz, mul_zero, map_zero]
  let S_B : Ω → ℂ := fun ω ↦ ∑ m : Fin M, (Real.sqrt (η m k) : ℂ) * g m k ω * star (gHat m k ω)
  let μ_B : ℂ := ∫ ω', S_B ω' ∂P
  have hrew : (fun ω ↦ beamformingUncertainty P pd η g gHat k ω *
        star (multiUserInterference pd η g gHat k k' ω)) =
      fun ω ↦ (Real.sqrt pd : ℂ) * (S_B ω * star (multiUserInterference pd η g gHat k k' ω)) -
        ((Real.sqrt pd : ℂ) * μ_B) * star (multiUserInterference pd η g gHat k k' ω) := by
    funext ω; rw [beamformingUncertainty_apply]; dsimp only [S_B, μ_B]; ring
  have hSB_mem : MemLp S_B 2 P := memLp_finsetSum Finset.univ fun m _ ↦ by
    simpa [mul_assoc] using
      (memLp_mul_star_of_hasLaw_joint hjoint m k m k).const_mul (Real.sqrt (η m k) : ℂ)
  have hU_star_mem : MemLp (fun ω ↦ star (multiUserInterference pd η g gHat k k' ω)) 2 P :=
    (memLp_multiUserInterference pd η k k' fun m ↦
      memLp_mul_star_of_hasLaw_joint hjoint m k m k').star
  have hint₁ : Integrable
      (fun ω ↦ (Real.sqrt pd : ℂ) * (S_B ω * star (multiUserInterference pd η g gHat k k' ω))) P :=
    (hSB_mem.integrable_mul hU_star_mem).const_mul _
  have hint₂ : Integrable
      (fun ω ↦ ((Real.sqrt pd : ℂ) * μ_B) * star (multiUserInterference pd η g gHat k k' ω)) P :=
    (hU_star_mem.integrable one_le_two).const_mul _
  rw [hrew, integral_sub hint₁ hint₂,
    integral_const_mul, integral_const_mul, hU_mean, mul_zero, sub_zero]
  have hexp : (fun ω ↦ S_B ω * star (multiUserInterference pd η g gHat k k' ω)) =
      fun ω ↦ ∑ m : Fin M, ∑ m' : Fin M,
        ((Real.sqrt (η m k) : ℂ) * star (Real.sqrt pd : ℂ) * star (Real.sqrt (η m' k') : ℂ)) *
          ((g m k ω * star (gHat m k ω)) * star (g m' k ω * star (gHat m' k' ω))) := by
    funext ω
    dsimp only [S_B]
    rw [multiUserInterference_apply, star_mul', star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    simp only [star_mul', mul_assoc, mul_left_comm, mul_comm]
  have h4_int : ∀ m m' : Fin M, Integrable (fun ω ↦
      ((Real.sqrt (η m k) : ℂ) * star (Real.sqrt pd : ℂ) * star (Real.sqrt (η m' k') : ℂ)) *
        ((g m k ω * star (gHat m k ω)) * star (g m' k ω * star (gHat m' k' ω)))) P :=
    fun m m' ↦ (((memLp_mul_star_of_hasLaw_joint hjoint m k m k).integrable_mul
      (memLp_mul_star_of_hasLaw_joint hjoint m' k m' k').star).const_mul _)
  rw [hexp, integral_finsetSum Finset.univ fun m _ ↦
    integrable_finsetSum Finset.univ fun m' _ ↦ h4_int m m']
  have hzero : (∑ m : Fin M, ∫ ω, ∑ m' : Fin M,
      ((Real.sqrt (η m k) : ℂ) * star (Real.sqrt pd : ℂ) * star (Real.sqrt (η m' k') : ℂ)) *
        ((g m k ω * star (gHat m k ω)) * star (g m' k ω * star (gHat m' k' ω))) ∂P) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun m' _ ↦ h4_int m m']
    refine Finset.sum_eq_zero fun m' _ ↦ ?_
    rw [integral_const_mul, integral_four_pair_of_hasLaw_joint hC hjoint m m' k k k']
    have hneq : (m', k') ≠ (m, k) := fun h ↦ hk' (congrArg Prod.snd h)
    simp [jointChannelEstimateCov_inr_inl, jointChannelEstimateCov_inr_inr, hk', hneq]
  rw [hzero, mul_zero]

/-- Under `jointChannelEstimateCov`, distinct multi-user interference coefficients
$\mathcal{U}_{kk_1}$ and $\mathcal{U}_{kk_2}$ ($k_1 \ne k_2$, $k_1 \ne k$) are orthogonal:
$\int \mathcal{U}_{kk_1}(\omega)\,\overline{\mathcal{U}_{kk_2}(\omega)}\,dP = 0$. -/
theorem uncorrelated_multiUserInterference_of_ne
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M K S N : ℕ} (τc : ℕ)
    (β₂ : Fin S → Fin K → ℝ) (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (βd : Fin M → Fin K → ℝ) (pc pd : ℝ)
    (η : Fin M → Fin K → ℝ) {g gHat : Fin M → Fin K → Ω → ℂ}
    (hC : (jointChannelEstimateCov τc β₂ h₁ Θ βd pc).PosSemidef)
    (hjoint : HasLaw (fun ω ↦ Sum.elim (fun p : Fin M × Fin K ↦ g p.1 p.2 ω)
      (fun p : Fin M × Fin K ↦ gHat p.1 p.2 ω))
      (properComplexGaussianMeasure 0 (jointChannelEstimateCov τc β₂ h₁ Θ βd pc)) P)
    {k k₁ k₂ : Fin K} (hk₁ : k₁ ≠ k) (hk₁₂ : k₁ ≠ k₂) :
    ∫ ω, multiUserInterference pd η g gHat k k₁ ω *
      star (multiUserInterference pd η g gHat k k₂ ω) ∂P = 0 := by
  have hexp : (fun ω ↦ multiUserInterference pd η g gHat k k₁ ω *
        star (multiUserInterference pd η g gHat k k₂ ω)) =
      fun ω ↦ ∑ m : Fin M, ∑ m' : Fin M,
        ((Real.sqrt pd : ℂ) * (Real.sqrt (η m k₁) : ℂ) *
          star (Real.sqrt pd : ℂ) * star (Real.sqrt (η m' k₂) : ℂ)) *
          ((g m k ω * star (gHat m k₁ ω)) * star (g m' k ω * star (gHat m' k₂ ω))) := by
    funext ω
    rw [multiUserInterference_apply, multiUserInterference_apply, star_mul', star_sum,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    simp only [star_mul', mul_assoc, mul_left_comm, mul_comm]
  have h4_int : ∀ m m' : Fin M, Integrable (fun ω ↦
      ((Real.sqrt pd : ℂ) * (Real.sqrt (η m k₁) : ℂ) *
        star (Real.sqrt pd : ℂ) * star (Real.sqrt (η m' k₂) : ℂ)) *
        ((g m k ω * star (gHat m k₁ ω)) * star (g m' k ω * star (gHat m' k₂ ω)))) P :=
    fun m m' ↦ (((memLp_mul_star_of_hasLaw_joint hjoint m k m k₁).integrable_mul
      (memLp_mul_star_of_hasLaw_joint hjoint m' k m' k₂).star).const_mul _)
  rw [hexp, integral_finsetSum Finset.univ fun m _ ↦
    integrable_finsetSum Finset.univ fun m' _ ↦ h4_int m m']
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun m' _ ↦ h4_int m m']
  refine Finset.sum_eq_zero fun m' _ ↦ ?_
  rw [integral_const_mul, integral_four_pair_of_hasLaw_joint hC hjoint m m' k k₁ k₂]
  have hneq : (m', k₂) ≠ (m, k₁) := fun h ↦ hk₁₂ (congrArg Prod.snd h).symm
  simp [jointChannelEstimateCov_inl_inr, jointChannelEstimateCov_inr_inr, hk₁.symm, hk₁₂.symm,
    hneq]

/-! ### End-to-end AP transmit power constraint on `systemChannelEstimate` -/

/-- End-to-end AP average transmit power
$\mathbb{E}[\|x_m\|^2] = p_d \sum_{k=1}^K \eta_{m,k} \gamma_{m,k}$ in the Section II–IV
RIS-CF-mMIMO system. -/
theorem integral_norm_sq_downlinkTransmitSignal_system_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M K S N τc : ℕ} {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    {βd : Fin M → Fin K → ℝ} (hβd : ∀ m k, 0 ≤ βd m k)
    {pc pd : ℝ} (hpc : 0 ≤ pc) (hpd : 0 ≤ pd)
    {φ : Fin K → Fin τc → ℂ} (hφ_norm : ∀ k, star (φ k) ⬝ᵥ φ k = 1)
    (hφ_orth : Pairwise fun k k' ↦ star (φ k) ⬝ᵥ φ k' = 0)
    {η : Fin M → Fin K → ℝ} (m : Fin M) (hη : ∀ k, 0 ≤ η m k)
    {h₂ : Fin S → Fin K → Ω → Fin N → ℂ} {hd : Fin M → Fin K → Ω → ℂ}
    {w : Fin M → Ω → Fin τc → ℂ} {s : Fin K → Ω → ℂ}
    (hh₂_law : ∀ s k, HasLaw (h₂ s k) (properComplexGaussianMeasure 0 ((β₂ s k : ℂ) • 1)) P)
    (hhd_law : ∀ m' k, HasLaw (hd m' k) (complexGaussian1D 0 (βd m' k)) P)
    (hw_law : ∀ m', HasLaw (w m') (properComplexGaussianMeasure 0 1) P)
    (hh₂_indep : iIndepFun (fun p : Fin S × Fin K ↦ h₂ p.1 p.2) P)
    (hhd_indep : iIndepFun (fun p : Fin M × Fin K ↦ hd p.1 p.2) P) (hw_indep : iIndepFun w P)
    (hh₂_hd : (fun ω (p : Fin S × Fin K) ↦ h₂ p.1 p.2 ω) ⟂ᵢ[P]
      (fun ω (p : Fin M × Fin K) ↦ hd p.1 p.2 ω))
    (hh_w : (fun ω ↦ (fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω)) ⟂ᵢ[P] (fun ω m' ↦ w m' ω))
    (hs_mem : ∀ k, MemLp (s k) 2 P) (hs_mean : ∀ k, ∫ ω, s k ω ∂P = 0)
    (hs_var : ∀ k, ∫ ω, ‖s k ω‖ ^ 2 ∂P = 1) (hs_indep : iIndepFun s P)
    (hhw_s : (fun ω ↦ ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m' ↦ w m' ω)) ⟂ᵢ[P] (fun ω k ↦ s k ω)) :
    ∫ ω, ‖downlinkTransmitSignal pd η
        (systemChannelEstimate β₂ h₁ Θ βd pc φ h₂ hd w) s m ω‖ ^ 2 ∂P =
      pd * ∑ k : Fin K, η m k *
        mmseEstimateVar τc pc (totalChannelVar (fun s' ↦ β₂ s' k) (h₁ m) Θ (βd m k)) := by
  obtain ⟨hC, hjoint⟩ := hasLaw_joint_totalChannel_and_estimate hβ₂ h₁ Θ hβd hpc hφ_norm hφ_orth
    hh₂_law hhd_law hw_law hh₂_indep hhd_indep hw_indep hh₂_hd hh_w
  have hgHat_s : (fun ω k ↦ systemChannelEstimate β₂ h₁ Θ βd pc φ h₂ hd w m k ω) ⟂ᵢ[P]
      (fun ω k ↦ s k ω) := by
    have hcomp : (fun ω k ↦ systemChannelEstimate β₂ h₁ Θ βd pc φ h₂ hd w m k ω) =
        ((fun q : (Fin M → Fin K → ℂ) × (Fin M → Fin K → ℂ) ↦ q.2 m) ∘
          cascadedChannelEstMap β₂ h₁ Θ βd pc φ) ∘
          fun ω ↦ ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
            fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m' ↦ w m' ω) := by
      have h := cascadedChannelEstMap_comp_eq β₂ h₁ Θ βd pc φ h₂ hd w
      funext ω; exact congrArg (fun q : (Fin M → Fin K → ℂ) × (Fin M → Fin K → ℂ) ↦ q.2 m)
        (congrFun h ω)
    rw [hcomp]
    exact hhw_s.comp (((measurable_pi_apply m).comp measurable_snd).comp
      (measurable_cascadedChannelEstMap β₂ h₁ Θ βd pc φ)) measurable_id
  exact integral_norm_sq_downlinkTransmitSignal hpd hη
    (fun k ↦ memLp_estimate_of_hasLaw_joint hjoint m k)
    (fun k ↦ integral_norm_sq_estimate_eq_mmseEstimateVar τc hβ₂ h₁ Θ hβd hpc hC hjoint m k)
    hs_mem hs_mean hs_var hs_indep hgHat_s

/-- End-to-end AP transmit power constraint equivalence
$\mathbb{E}[\|x_m\|^2] \le p_d \iff \sum_{k=1}^K \eta_{m,k} \gamma_{m,k} \le 1$ for $p_d > 0$ in
the Section II–IV RIS-CF-mMIMO system. -/
theorem integral_norm_sq_downlinkTransmitSignal_system_le_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M K S N τc : ℕ} {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    {βd : Fin M → Fin K → ℝ} (hβd : ∀ m k, 0 ≤ βd m k)
    {pc pd : ℝ} (hpc : 0 ≤ pc) (hpd : 0 < pd)
    {φ : Fin K → Fin τc → ℂ} (hφ_norm : ∀ k, star (φ k) ⬝ᵥ φ k = 1)
    (hφ_orth : Pairwise fun k k' ↦ star (φ k) ⬝ᵥ φ k' = 0)
    {η : Fin M → Fin K → ℝ} (m : Fin M) (hη : ∀ k, 0 ≤ η m k)
    {h₂ : Fin S → Fin K → Ω → Fin N → ℂ} {hd : Fin M → Fin K → Ω → ℂ}
    {w : Fin M → Ω → Fin τc → ℂ} {s : Fin K → Ω → ℂ}
    (hh₂_law : ∀ s k, HasLaw (h₂ s k) (properComplexGaussianMeasure 0 ((β₂ s k : ℂ) • 1)) P)
    (hhd_law : ∀ m' k, HasLaw (hd m' k) (complexGaussian1D 0 (βd m' k)) P)
    (hw_law : ∀ m', HasLaw (w m') (properComplexGaussianMeasure 0 1) P)
    (hh₂_indep : iIndepFun (fun p : Fin S × Fin K ↦ h₂ p.1 p.2) P)
    (hhd_indep : iIndepFun (fun p : Fin M × Fin K ↦ hd p.1 p.2) P) (hw_indep : iIndepFun w P)
    (hh₂_hd : (fun ω (p : Fin S × Fin K) ↦ h₂ p.1 p.2 ω) ⟂ᵢ[P]
      (fun ω (p : Fin M × Fin K) ↦ hd p.1 p.2 ω))
    (hh_w : (fun ω ↦ (fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω)) ⟂ᵢ[P] (fun ω m' ↦ w m' ω))
    (hs_mem : ∀ k, MemLp (s k) 2 P) (hs_mean : ∀ k, ∫ ω, s k ω ∂P = 0)
    (hs_var : ∀ k, ∫ ω, ‖s k ω‖ ^ 2 ∂P = 1) (hs_indep : iIndepFun s P)
    (hhw_s : (fun ω ↦ ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m' ↦ w m' ω)) ⟂ᵢ[P] (fun ω k ↦ s k ω)) :
    ∫ ω, ‖downlinkTransmitSignal pd η
        (systemChannelEstimate β₂ h₁ Θ βd pc φ h₂ hd w) s m ω‖ ^ 2 ∂P ≤ pd ↔
      ∑ k : Fin K, η m k *
        mmseEstimateVar τc pc (totalChannelVar (fun s' ↦ β₂ s' k) (h₁ m) Θ (βd m k)) ≤ 1 := by
  rw [integral_norm_sq_downlinkTransmitSignal_system_eq hβ₂ h₁ Θ hβd hpc hpd.le hφ_norm hφ_orth
    m hη hh₂_law hhd_law hw_law hh₂_indep hhd_indep hw_indep hh₂_hd hh_w hs_mem hs_mean hs_var
    hs_indep hhw_s]
  nth_rw 2 [← mul_one pd]
  exact mul_le_mul_iff_right₀ hpd

/-! ### Theorem 1: End-to-end closed-form downlink achievable rate theorems -/

private lemma indepFun_cascaded_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ) (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (βd : Fin M → Fin K → ℝ) (pc : ℝ)
    (φ : Fin K → Fin τc → ℂ) {h₂ : Fin S → Fin K → Ω → Fin N → ℂ}
    {hd : Fin M → Fin K → Ω → ℂ} {w : Fin M → Ω → Fin τc → ℂ} {s n : Fin K → Ω → ℂ} (k : Fin K)
    (hhw_s : (fun ω ↦ ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω)) ⟂ᵢ[P] (fun ω k' ↦ s k' ω))
    (hhws_n : (fun ω ↦ (((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω), fun k' ↦ s k' ω)) ⟂ᵢ[P] n k) :
    ((fun ω ↦ (fun m j ↦ totalChannelRV h₁ Θ h₂ hd m j ω,
        fun m j ↦ systemChannelEstimate β₂ h₁ Θ βd pc φ h₂ hd w m j ω)) ⟂ᵢ[P]
        (fun ω j ↦ s j ω)) ∧
      ((fun ω ↦ ((fun m j ↦ totalChannelRV h₁ Θ h₂ hd m j ω,
        fun m j ↦ systemChannelEstimate β₂ h₁ Θ βd pc φ h₂ hd w m j ω),
        fun j ↦ s j ω)) ⟂ᵢ[P] n k) := by
  have hmap := cascadedChannelEstMap_comp_eq β₂ h₁ Θ βd pc φ h₂ hd w
  have hmeas := measurable_cascadedChannelEstMap β₂ h₁ Θ βd pc φ
  refine ⟨hmap ▸ hhw_s.comp hmeas measurable_id, ?_⟩
  have hcomp2 : (fun ω ↦ ((fun m j ↦ totalChannelRV h₁ Θ h₂ hd m j ω,
      fun m j ↦ systemChannelEstimate β₂ h₁ Θ βd pc φ h₂ hd w m j ω), fun j ↦ s j ω)) =
      Prod.map (cascadedChannelEstMap β₂ h₁ Θ βd pc φ) id ∘
        fun ω ↦ (((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
          fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω), fun k' ↦ s k' ω) := by
    funext ω; exact Prod.ext (congrFun hmap ω) rfl
  exact hcomp2 ▸ hhws_n.comp (hmeas.prodMap measurable_id) measurable_id

private lemma moments_of_hasLaw_unit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K : ℕ}
    {s : Fin K → Ω → ℂ} (hs_law : ∀ k', HasLaw (s k') (complexGaussian1D 0 1) P) :
    (∀ k', MemLp (s k') 2 P) ∧ (∀ k', ∫ ω, s k' ω ∂P = 0) ∧ (∀ k', ∫ ω, ‖s k' ω‖ ^ 2 ∂P = 1) := by
  refine ⟨fun k' ↦ (hs_law k').memLp (memLp_id_complexGaussian1D 0 1 2 (by simp)),
    fun k' ↦ by rw [(hs_law k').integral_eq, integral_id_complexGaussian1D], fun k' ↦ ?_⟩
  simpa [Function.comp_def] using
    ((hs_law k').integral_comp (f := fun z : ℂ ↦ ‖z‖ ^ 2)
      (by fun_prop : Continuous fun z : ℂ ↦ ‖z‖ ^ 2).aestronglyMeasurable).trans
    (integral_norm_sq_complexGaussian1D zero_le_one)

/-- Exact closed-form evaluation of the effective downlink noise variance $\mathrm{Var}(E_k)$ in
the Section II–IV cascaded RIS-CF-mMIMO system. -/
theorem effectiveNoiseVar_system_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M K S N τc : ℕ} {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    {βd : Fin M → Fin K → ℝ} (hβd : ∀ m k, 0 ≤ βd m k)
    {pc pd : ℝ} (hpc : 0 ≤ pc) (hpd : 0 ≤ pd)
    {φ : Fin K → Fin τc → ℂ} (hφ_norm : ∀ k, star (φ k) ⬝ᵥ φ k = 1)
    (hφ_orth : Pairwise fun k k' ↦ star (φ k) ⬝ᵥ φ k' = 0)
    {η : Fin M → Fin K → ℝ} (hη : ∀ m k, 0 ≤ η m k)
    {h₂ : Fin S → Fin K → Ω → Fin N → ℂ} {hd : Fin M → Fin K → Ω → ℂ}
    {w : Fin M → Ω → Fin τc → ℂ} {s n : Fin K → Ω → ℂ} (k : Fin K)
    (hh₂_law : ∀ s k', HasLaw (h₂ s k') (properComplexGaussianMeasure 0 ((β₂ s k' : ℂ) • 1)) P)
    (hhd_law : ∀ m k', HasLaw (hd m k') (complexGaussian1D 0 (βd m k')) P)
    (hw_law : ∀ m, HasLaw (w m) (properComplexGaussianMeasure 0 1) P)
    (hh₂_indep : iIndepFun (fun p : Fin S × Fin K ↦ h₂ p.1 p.2) P)
    (hhd_indep : iIndepFun (fun p : Fin M × Fin K ↦ hd p.1 p.2) P) (hw_indep : iIndepFun w P)
    (hh₂_hd : (fun ω (p : Fin S × Fin K) ↦ h₂ p.1 p.2 ω) ⟂ᵢ[P]
      (fun ω (p : Fin M × Fin K) ↦ hd p.1 p.2 ω))
    (hh_w : (fun ω ↦ (fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω)) ⟂ᵢ[P] (fun ω m ↦ w m ω))
    (hs_mem : ∀ k', MemLp (s k') 2 P) (hs_mean : ∀ k', ∫ ω, s k' ω ∂P = 0)
    (hs_var : ∀ k', ∫ ω, ‖s k' ω‖ ^ 2 ∂P = 1) (hs_indep : iIndepFun s P)
    (hn_law : HasLaw (n k) (complexGaussian1D 0 1) P)
    (hhw_s : (fun ω ↦ ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω)) ⟂ᵢ[P] (fun ω k' ↦ s k' ω))
    (hhws_n : (fun ω ↦ (((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω), fun k' ↦ s k' ω)) ⟂ᵢ[P] n k) :
    effectiveNoiseVar P pd η (totalChannelRV h₁ Θ h₂ hd)
        (systemChannelEstimate β₂ h₁ Θ βd pc φ h₂ hd w) s n k =
      pd * (∑ k' : Fin K, ∑ m : Fin M,
          η m k' *
            mmseEstimateVar τc pc (totalChannelVar (fun s' ↦ β₂ s' k') (h₁ m) Θ (βd m k')) *
            totalChannelVar (fun s' ↦ β₂ s' k) (h₁ m) Θ (βd m k)) +
        crossApRatePenalty τc pc pd η β₂ h₁ Θ βd k + 1 := by
  obtain ⟨hC, hjoint⟩ := hasLaw_joint_totalChannel_and_estimate hβ₂ h₁ Θ hβd hpc hφ_norm hφ_orth
    hh₂_law hhd_law hw_law hh₂_indep hhd_indep hw_indep hh₂_hd hh_w
  obtain ⟨hgh_s, hghs_n⟩ := indepFun_cascaded_pair β₂ h₁ Θ βd pc φ k hhw_s hhws_n
  rw [effectiveNoiseVar_eq_decomp pd η k
    (fun m k' ↦ memLp_mul_star_of_hasLaw_joint hjoint m k m k') hs_mem hs_mean hs_var hs_indep
    hn_law hgh_s hghs_n,
    sum_beamforming_and_interference_eq_of_jointLaw τc hβ₂ h₁ Θ hβd hpc hpd hη hC hjoint k]

/-- **Theorem 1 (exact cascaded RIS-CF-mMIMO system)**: under the Section II–IV cascaded RIS
channel model, orthonormal uplink pilots, scalar MMSE estimation, and conjugate downlink
beamforming, the achievable rate $R_k$ of user $k$ equals `closedFormRateCascaded`. -/
theorem achievableRate_system_eq_closedFormRateCascaded
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M K S N τc : ℕ} {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    {βd : Fin M → Fin K → ℝ} (hβd : ∀ m k, 0 ≤ βd m k)
    {pc pd : ℝ} (hpc : 0 ≤ pc) (hpd : 0 ≤ pd)
    {φ : Fin K → Fin τc → ℂ} (hφ_norm : ∀ k, star (φ k) ⬝ᵥ φ k = 1)
    (hφ_orth : Pairwise fun k k' ↦ star (φ k) ⬝ᵥ φ k' = 0)
    {η : Fin M → Fin K → ℝ} (hη : ∀ m k, 0 ≤ η m k)
    {h₂ : Fin S → Fin K → Ω → Fin N → ℂ} {hd : Fin M → Fin K → Ω → ℂ}
    {w : Fin M → Ω → Fin τc → ℂ} {s n : Fin K → Ω → ℂ} (k : Fin K)
    (hh₂_law : ∀ s k', HasLaw (h₂ s k') (properComplexGaussianMeasure 0 ((β₂ s k' : ℂ) • 1)) P)
    (hhd_law : ∀ m k', HasLaw (hd m k') (complexGaussian1D 0 (βd m k')) P)
    (hw_law : ∀ m, HasLaw (w m) (properComplexGaussianMeasure 0 1) P)
    (hh₂_indep : iIndepFun (fun p : Fin S × Fin K ↦ h₂ p.1 p.2) P)
    (hhd_indep : iIndepFun (fun p : Fin M × Fin K ↦ hd p.1 p.2) P) (hw_indep : iIndepFun w P)
    (hh₂_hd : (fun ω (p : Fin S × Fin K) ↦ h₂ p.1 p.2 ω) ⟂ᵢ[P]
      (fun ω (p : Fin M × Fin K) ↦ hd p.1 p.2 ω))
    (hh_w : (fun ω ↦ (fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω)) ⟂ᵢ[P] (fun ω m ↦ w m ω))
    (hs_mem : ∀ k', MemLp (s k') 2 P) (hs_mean : ∀ k', ∫ ω, s k' ω ∂P = 0)
    (hs_var : ∀ k', ∫ ω, ‖s k' ω‖ ^ 2 ∂P = 1) (hs_indep : iIndepFun s P)
    (hn_law : HasLaw (n k) (complexGaussian1D 0 1) P)
    (hhw_s : (fun ω ↦ ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω)) ⟂ᵢ[P] (fun ω k' ↦ s k' ω))
    (hhws_n : (fun ω ↦ (((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω), fun k' ↦ s k' ω)) ⟂ᵢ[P] n k) :
    achievableRate P pd η (totalChannelRV h₁ Θ h₂ hd)
        (systemChannelEstimate β₂ h₁ Θ βd pc φ h₂ hd w) s n k =
      closedFormRateCascaded τc pc pd η β₂ h₁ Θ βd k := by
  obtain ⟨hC, hjoint⟩ := hasLaw_joint_totalChannel_and_estimate hβ₂ h₁ Θ hβd hpc hφ_norm hφ_orth
    hh₂_law hhd_law hw_law hh₂_indep hhd_indep hw_indep hh₂_hd hh_w
  rw [achievableRate_apply,
    norm_sq_desiredSignalGain_eq_of_jointLaw τc β₂ h₁ Θ βd hpc hpd η hC hjoint k,
    effectiveNoiseVar_system_eq hβ₂ h₁ Θ hβd hpc hpd hφ_norm hφ_orth hη k hh₂_law hhd_law
      hw_law hh₂_indep hhd_indep hw_indep hh₂_hd hh_w hs_mem hs_mean hs_var hs_indep hn_law
      hhw_s hhws_n,
    closedFormRateCascaded_apply]

/-- **End-to-end Shannon mutual-information lower bound** for the cascaded RIS-CF-mMIMO system: for
i.i.d. $\mathcal{CN}(0, 1)$ message symbols $s_{k'}$, `closedFormRateCascaded` lower-bounds
$I(s_k; r_k) / \log 2$ in bits per channel use. -/
theorem closedFormRateCascaded_le_mutualInfoRV_div_log_two
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M K S N τc : ℕ} {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    {βd : Fin M → Fin K → ℝ} (hβd : ∀ m k, 0 ≤ βd m k)
    {pc pd : ℝ} (hpc : 0 ≤ pc) (hpd : 0 ≤ pd)
    {φ : Fin K → Fin τc → ℂ} (hφ_norm : ∀ k, star (φ k) ⬝ᵥ φ k = 1)
    (hφ_orth : Pairwise fun k k' ↦ star (φ k) ⬝ᵥ φ k' = 0)
    {η : Fin M → Fin K → ℝ} (hη : ∀ m k, 0 ≤ η m k)
    {h₂ : Fin S → Fin K → Ω → Fin N → ℂ} {hd : Fin M → Fin K → Ω → ℂ}
    {w : Fin M → Ω → Fin τc → ℂ} {s n : Fin K → Ω → ℂ} (k : Fin K)
    (hh₂_law : ∀ s k', HasLaw (h₂ s k') (properComplexGaussianMeasure 0 ((β₂ s k' : ℂ) • 1)) P)
    (hhd_law : ∀ m k', HasLaw (hd m k') (complexGaussian1D 0 (βd m k')) P)
    (hw_law : ∀ m, HasLaw (w m) (properComplexGaussianMeasure 0 1) P)
    (hh₂_indep : iIndepFun (fun p : Fin S × Fin K ↦ h₂ p.1 p.2) P)
    (hhd_indep : iIndepFun (fun p : Fin M × Fin K ↦ hd p.1 p.2) P) (hw_indep : iIndepFun w P)
    (hh₂_hd : (fun ω (p : Fin S × Fin K) ↦ h₂ p.1 p.2 ω) ⟂ᵢ[P]
      (fun ω (p : Fin M × Fin K) ↦ hd p.1 p.2 ω))
    (hh_w : (fun ω ↦ (fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω)) ⟂ᵢ[P] (fun ω m ↦ w m ω))
    (hs_law : ∀ k', HasLaw (s k') (complexGaussian1D 0 1) P) (hs_indep : iIndepFun s P)
    (hn_law : HasLaw (n k) (complexGaussian1D 0 1) P)
    (hhw_s : (fun ω ↦ ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω)) ⟂ᵢ[P] (fun ω k' ↦ s k' ω))
    (hhws_n : (fun ω ↦ (((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω), fun k' ↦ s k' ω)) ⟂ᵢ[P] n k) :
    closedFormRateCascaded τc pc pd η β₂ h₁ Θ βd k ≤
      (mutualInfoRV (s k)
        (downlinkReceivedSignal pd η (totalChannelRV h₁ Θ h₂ hd)
          (systemChannelEstimate β₂ h₁ Θ βd pc φ h₂ hd w) s n k) P).toReal / Real.log 2 := by
  obtain ⟨_, hjoint⟩ := hasLaw_joint_totalChannel_and_estimate hβ₂ h₁ Θ hβd hpc hφ_norm hφ_orth
    hh₂_law hhd_law hw_law hh₂_indep hhd_indep hw_indep hh₂_hd hh_w
  obtain ⟨hs_mem, hs_mean, hs_var⟩ := moments_of_hasLaw_unit hs_law
  obtain ⟨hgh_s, hghs_n⟩ := indepFun_cascaded_pair β₂ h₁ Θ βd pc φ k hhw_s hhws_n
  rw [← achievableRate_system_eq_closedFormRateCascaded hβ₂ h₁ Θ hβd hpc hpd hφ_norm hφ_orth hη k
    hh₂_law hhd_law hw_law hh₂_indep hhd_indep hw_indep hh₂_hd hh_w hs_mem hs_mean hs_var
    hs_indep hn_law hhw_s hhws_n]
  exact achievableRate_le_mutualInfoRV_div_log_two pd η k
    (fun m k' ↦ memLp_mul_star_of_hasLaw_joint hjoint m k m k') hs_law hs_indep hn_law hgh_s hghs_n

/-- **End-to-end RIS phase-shift invariance**: under unit RIS reflection amplitudes
$\alpha_n = 1$, the user-$k$ achievable rate `achievableRate` at $\boldsymbol{\Theta} =
\mathrm{diag}(\alpha_n e^{j \theta_n})$ equals `closedFormRateCascaded` at $\boldsymbol{\Theta} =
I_N$, independent of all RIS phase shifts $\theta$. -/
theorem achievableRate_system_indep_of_phase
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M K S N τc : ℕ} {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) {α : Fin N → ℝ} (hα : ∀ n, α n = 1)
    (θ : Fin N → ℝ) {βd : Fin M → Fin K → ℝ} (hβd : ∀ m k, 0 ≤ βd m k)
    {pc pd : ℝ} (hpc : 0 ≤ pc) (hpd : 0 ≤ pd)
    {φ : Fin K → Fin τc → ℂ} (hφ_norm : ∀ k, star (φ k) ⬝ᵥ φ k = 1)
    (hφ_orth : Pairwise fun k k' ↦ star (φ k) ⬝ᵥ φ k' = 0)
    {η : Fin M → Fin K → ℝ} (hη : ∀ m k, 0 ≤ η m k)
    {h₂ : Fin S → Fin K → Ω → Fin N → ℂ} {hd : Fin M → Fin K → Ω → ℂ}
    {w : Fin M → Ω → Fin τc → ℂ} {s n : Fin K → Ω → ℂ} (k : Fin K)
    (hh₂_law : ∀ s k', HasLaw (h₂ s k') (properComplexGaussianMeasure 0 ((β₂ s k' : ℂ) • 1)) P)
    (hhd_law : ∀ m k', HasLaw (hd m k') (complexGaussian1D 0 (βd m k')) P)
    (hw_law : ∀ m, HasLaw (w m) (properComplexGaussianMeasure 0 1) P)
    (hh₂_indep : iIndepFun (fun p : Fin S × Fin K ↦ h₂ p.1 p.2) P)
    (hhd_indep : iIndepFun (fun p : Fin M × Fin K ↦ hd p.1 p.2) P) (hw_indep : iIndepFun w P)
    (hh₂_hd : (fun ω (p : Fin S × Fin K) ↦ h₂ p.1 p.2 ω) ⟂ᵢ[P]
      (fun ω (p : Fin M × Fin K) ↦ hd p.1 p.2 ω))
    (hh_w : (fun ω ↦ (fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω)) ⟂ᵢ[P] (fun ω m ↦ w m ω))
    (hs_mem : ∀ k', MemLp (s k') 2 P) (hs_mean : ∀ k', ∫ ω, s k' ω ∂P = 0)
    (hs_var : ∀ k', ∫ ω, ‖s k' ω‖ ^ 2 ∂P = 1) (hs_indep : iIndepFun s P)
    (hn_law : HasLaw (n k) (complexGaussian1D 0 1) P)
    (hhw_s : (fun ω ↦ ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω)) ⟂ᵢ[P] (fun ω k' ↦ s k' ω))
    (hhws_n : (fun ω ↦ (((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω), fun k' ↦ s k' ω)) ⟂ᵢ[P] n k) :
    achievableRate P pd η (totalChannelRV h₁ (risPhaseShiftMatrix α θ) h₂ hd)
        (systemChannelEstimate β₂ h₁ (risPhaseShiftMatrix α θ) βd pc φ h₂ hd w) s n k =
      closedFormRateCascaded τc pc pd η β₂ h₁ 1 βd k := by
  rw [achievableRate_system_eq_closedFormRateCascaded hβ₂ h₁ (risPhaseShiftMatrix α θ) hβd hpc hpd
    hφ_norm hφ_orth hη k hh₂_law hhd_law hw_law hh₂_indep hhd_indep hw_indep hh₂_hd hh_w hs_mem
    hs_mean hs_var hs_indep hn_law hhw_s hhws_n,
    closedFormRateCascaded_indep_of_phase τc pc pd η β₂ h₁ hα θ βd k]

/-- **Theorem 1 specialization (`c_{m,m',k} = 0` for `m ≠ m'`)**: when all distinct-AP channel
covariances at user $k$ vanish (for instance when $S = 0$ or AP-RIS line-of-sight channels are
mutually orthogonal), `achievableRate` equals the displayed expression
`closedFormRateUncorrelated` (Eq. (12)). -/
theorem achievableRate_system_eq_closedFormRateUncorrelated_of_cov_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M K S N τc : ℕ} {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    {βd : Fin M → Fin K → ℝ} (hβd : ∀ m k, 0 ≤ βd m k)
    {pc pd : ℝ} (hpc : 0 ≤ pc) (hpd : 0 ≤ pd)
    {φ : Fin K → Fin τc → ℂ} (hφ_norm : ∀ k, star (φ k) ⬝ᵥ φ k = 1)
    (hφ_orth : Pairwise fun k k' ↦ star (φ k) ⬝ᵥ φ k' = 0)
    {η : Fin M → Fin K → ℝ} (hη : ∀ m k, 0 ≤ η m k)
    {h₂ : Fin S → Fin K → Ω → Fin N → ℂ} {hd : Fin M → Fin K → Ω → ℂ}
    {w : Fin M → Ω → Fin τc → ℂ} {s n : Fin K → Ω → ℂ} (k : Fin K)
    (hh₂_law : ∀ s k', HasLaw (h₂ s k') (properComplexGaussianMeasure 0 ((β₂ s k' : ℂ) • 1)) P)
    (hhd_law : ∀ m k', HasLaw (hd m k') (complexGaussian1D 0 (βd m k')) P)
    (hw_law : ∀ m, HasLaw (w m) (properComplexGaussianMeasure 0 1) P)
    (hh₂_indep : iIndepFun (fun p : Fin S × Fin K ↦ h₂ p.1 p.2) P)
    (hhd_indep : iIndepFun (fun p : Fin M × Fin K ↦ hd p.1 p.2) P) (hw_indep : iIndepFun w P)
    (hh₂_hd : (fun ω (p : Fin S × Fin K) ↦ h₂ p.1 p.2 ω) ⟂ᵢ[P]
      (fun ω (p : Fin M × Fin K) ↦ hd p.1 p.2 ω))
    (hh_w : (fun ω ↦ (fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω)) ⟂ᵢ[P] (fun ω m ↦ w m ω))
    (hs_mem : ∀ k', MemLp (s k') 2 P) (hs_mean : ∀ k', ∫ ω, s k' ω ∂P = 0)
    (hs_var : ∀ k', ∫ ω, ‖s k' ω‖ ^ 2 ∂P = 1) (hs_indep : iIndepFun s P)
    (hn_law : HasLaw (n k) (complexGaussian1D 0 1) P)
    (hhw_s : (fun ω ↦ ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω)) ⟂ᵢ[P] (fun ω k' ↦ s k' ω))
    (hhws_n : (fun ω ↦ (((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω), fun k' ↦ s k' ω)) ⟂ᵢ[P] n k)
    (hcov0 : ∀ m m', m ≠ m' → totalChannelCov β₂ h₁ Θ βd m m' k = 0) :
    achievableRate P pd η (totalChannelRV h₁ Θ h₂ hd)
        (systemChannelEstimate β₂ h₁ Θ βd pc φ h₂ hd w) s n k =
      closedFormRateUncorrelated τc pc pd η
        (fun m k' ↦ totalChannelVar (fun s' ↦ β₂ s' k') (h₁ m) Θ (βd m k')) k := by
  rw [achievableRate_system_eq_closedFormRateCascaded hβ₂ h₁ Θ hβd hpc hpd hφ_norm hφ_orth hη k
    hh₂_law hhd_law hw_law hh₂_indep hhd_indep hw_indep hh₂_hd hh_w hs_mem hs_mean hs_var
    hs_indep hn_law hhw_s hhws_n,
    closedFormRateCascaded_eq_closedFormRateUncorrelated_of_cov_eq_zero τc pc pd η β₂ h₁ Θ βd k
      hcov0]

/-- **Shannon mutual-information lower bound** for the Section II–IV cascaded system when
distinct-AP channel covariances at user $k$ vanish ($c_{m,m',k} = 0$ for $m \ne m'$). -/
theorem closedFormRateUncorrelated_le_mutualInfoRV_div_log_two_of_cov_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M K S N τc : ℕ} {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    {βd : Fin M → Fin K → ℝ} (hβd : ∀ m k, 0 ≤ βd m k)
    {pc pd : ℝ} (hpc : 0 ≤ pc) (hpd : 0 ≤ pd)
    {φ : Fin K → Fin τc → ℂ} (hφ_norm : ∀ k, star (φ k) ⬝ᵥ φ k = 1)
    (hφ_orth : Pairwise fun k k' ↦ star (φ k) ⬝ᵥ φ k' = 0)
    {η : Fin M → Fin K → ℝ} (hη : ∀ m k, 0 ≤ η m k)
    {h₂ : Fin S → Fin K → Ω → Fin N → ℂ} {hd : Fin M → Fin K → Ω → ℂ}
    {w : Fin M → Ω → Fin τc → ℂ} {s n : Fin K → Ω → ℂ} (k : Fin K)
    (hh₂_law : ∀ s k', HasLaw (h₂ s k') (properComplexGaussianMeasure 0 ((β₂ s k' : ℂ) • 1)) P)
    (hhd_law : ∀ m k', HasLaw (hd m k') (complexGaussian1D 0 (βd m k')) P)
    (hw_law : ∀ m, HasLaw (w m) (properComplexGaussianMeasure 0 1) P)
    (hh₂_indep : iIndepFun (fun p : Fin S × Fin K ↦ h₂ p.1 p.2) P)
    (hhd_indep : iIndepFun (fun p : Fin M × Fin K ↦ hd p.1 p.2) P) (hw_indep : iIndepFun w P)
    (hh₂_hd : (fun ω (p : Fin S × Fin K) ↦ h₂ p.1 p.2 ω) ⟂ᵢ[P]
      (fun ω (p : Fin M × Fin K) ↦ hd p.1 p.2 ω))
    (hh_w : (fun ω ↦ (fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω)) ⟂ᵢ[P] (fun ω m ↦ w m ω))
    (hs_law : ∀ k', HasLaw (s k') (complexGaussian1D 0 1) P) (hs_indep : iIndepFun s P)
    (hn_law : HasLaw (n k) (complexGaussian1D 0 1) P)
    (hhw_s : (fun ω ↦ ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω)) ⟂ᵢ[P] (fun ω k' ↦ s k' ω))
    (hhws_n : (fun ω ↦ (((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω), fun k' ↦ s k' ω)) ⟂ᵢ[P] n k)
    (hcov0 : ∀ m m', m ≠ m' → totalChannelCov β₂ h₁ Θ βd m m' k = 0) :
    closedFormRateUncorrelated τc pc pd η
        (fun m k' ↦ totalChannelVar (fun s' ↦ β₂ s' k') (h₁ m) Θ (βd m k')) k ≤
      (mutualInfoRV (s k)
        (downlinkReceivedSignal pd η (totalChannelRV h₁ Θ h₂ hd)
          (systemChannelEstimate β₂ h₁ Θ βd pc φ h₂ hd w) s n k) P).toReal / Real.log 2 := by
  rw [← closedFormRateCascaded_eq_closedFormRateUncorrelated_of_cov_eq_zero τc pc pd η β₂ h₁ Θ βd k
    hcov0]
  exact closedFormRateCascaded_le_mutualInfoRV_div_log_two hβ₂ h₁ Θ hβd hpc hpd hφ_norm hφ_orth hη k
    hh₂_law hhd_law hw_law hh₂_indep hhd_indep hw_indep hh₂_hd hh_w hs_law hs_indep hn_law
    hhw_s hhws_n

private lemma indepFun_independent_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M K τc : ℕ} (ρ : Fin M → Fin K → ℝ) (pc : ℝ) (φ : Fin K → Fin τc → ℂ)
    {g : Fin M → Fin K → Ω → ℂ} {w : Fin M → Ω → Fin τc → ℂ} {s n : Fin K → Ω → ℂ} (k : Fin K)
    (hgw_s : (fun ω ↦ (fun p : Fin M × Fin K ↦ g p.1 p.2 ω, fun m ↦ w m ω)) ⟂ᵢ[P]
      (fun ω k' ↦ s k' ω))
    (hgws_n : (fun ω ↦ ((fun p : Fin M × Fin K ↦ g p.1 p.2 ω, fun m ↦ w m ω),
      fun k' ↦ s k' ω)) ⟂ᵢ[P] n k) :
    ((fun ω ↦ (fun m j ↦ g m j ω,
        fun m j ↦ independentChannelEstimate ρ pc φ g w m j ω)) ⟂ᵢ[P] (fun ω j ↦ s j ω)) ∧
      ((fun ω ↦ ((fun m j ↦ g m j ω,
        fun m j ↦ independentChannelEstimate ρ pc φ g w m j ω), fun j ↦ s j ω)) ⟂ᵢ[P] n k) := by
  have hmap := independentChannelEstMap_comp_eq ρ pc φ g w
  have hmeas := measurable_independentChannelEstMap ρ pc φ
  refine ⟨hmap ▸ hgw_s.comp hmeas measurable_id, ?_⟩
  have hcomp2 : (fun ω ↦ ((fun m j ↦ g m j ω,
      fun m j ↦ independentChannelEstimate ρ pc φ g w m j ω), fun j ↦ s j ω)) =
      Prod.map (independentChannelEstMap ρ pc φ) id ∘
        fun ω ↦ ((fun p : Fin M × Fin K ↦ g p.1 p.2 ω, fun m ↦ w m ω), fun k' ↦ s k' ω) := by
    funext ω; exact Prod.ext (congrFun hmap ω) rfl
  exact hcomp2 ▸ hgws_n.comp (hmeas.prodMap measurable_id) measurable_id

/-- **Theorem 1 specialization (mutually independent channels across APs and users)**: when
$g_{m,k} \sim \mathcal{CN}(0, \rho_{m,k})$ are mutually independent across all access points and
users, `achievableRate` equals `closedFormRateUncorrelated` (Eq. (12)). -/
theorem achievableRate_independent_eq_closedFormRateUncorrelated
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M K τc : ℕ} {ρ : Fin M → Fin K → ℝ} (hρ : ∀ m k, 0 ≤ ρ m k)
    {pc pd : ℝ} (hpc : 0 ≤ pc) (hpd : 0 ≤ pd)
    {φ : Fin K → Fin τc → ℂ} (hφ_norm : ∀ k, star (φ k) ⬝ᵥ φ k = 1)
    (hφ_orth : Pairwise fun k k' ↦ star (φ k) ⬝ᵥ φ k' = 0)
    {η : Fin M → Fin K → ℝ} (hη : ∀ m k, 0 ≤ η m k)
    {g : Fin M → Fin K → Ω → ℂ} {w : Fin M → Ω → Fin τc → ℂ}
    {s n : Fin K → Ω → ℂ} (k : Fin K)
    (hg_law : ∀ m k', HasLaw (g m k') (complexGaussian1D 0 (ρ m k')) P)
    (hw_law : ∀ m, HasLaw (w m) (properComplexGaussianMeasure 0 1) P)
    (hg_indep : iIndepFun (fun p : Fin M × Fin K ↦ g p.1 p.2) P) (hw_indep : iIndepFun w P)
    (hg_w : (fun ω (p : Fin M × Fin K) ↦ g p.1 p.2 ω) ⟂ᵢ[P] (fun ω m ↦ w m ω))
    (hs_mem : ∀ k', MemLp (s k') 2 P) (hs_mean : ∀ k', ∫ ω, s k' ω ∂P = 0)
    (hs_var : ∀ k', ∫ ω, ‖s k' ω‖ ^ 2 ∂P = 1) (hs_indep : iIndepFun s P)
    (hn_law : HasLaw (n k) (complexGaussian1D 0 1) P)
    (hgw_s : (fun ω ↦ (fun p : Fin M × Fin K ↦ g p.1 p.2 ω, fun m ↦ w m ω)) ⟂ᵢ[P]
      (fun ω k' ↦ s k' ω))
    (hgws_n : (fun ω ↦ ((fun p : Fin M × Fin K ↦ g p.1 p.2 ω, fun m ↦ w m ω),
      fun k' ↦ s k' ω)) ⟂ᵢ[P] n k) :
    achievableRate P pd η g (independentChannelEstimate ρ pc φ g w) s n k =
      closedFormRateUncorrelated τc pc pd η ρ k := by
  obtain ⟨hC, hjoint⟩ := hasLaw_joint_independentChannel_and_estimate hρ hpc hφ_norm hφ_orth
    hg_law hw_law hg_indep hw_indep hg_w
  obtain ⟨hgh_s, hghs_n⟩ := indepFun_independent_pair ρ pc φ k hgw_s hgws_n
  rw [achievableRate_apply,
    norm_sq_desiredSignalGain_eq_of_independentJointLaw τc ρ pc hpd η hC hjoint k,
    effectiveNoiseVar_eq_decomp pd η k
      (fun m k' ↦ memLp_mul_star_of_hasLaw_joint hjoint m k m k') hs_mem hs_mean hs_var hs_indep
      hn_law hgh_s hghs_n,
    sum_beamforming_and_interference_eq_of_independentJointLaw τc ρ pc hpd hη hC hjoint k,
    closedFormRateUncorrelated_apply]

/-- **Shannon mutual-information lower bound** for mutually independent channels across access
points and users: `closedFormRateUncorrelated` (Eq. (12)) lower-bounds
$I(s_k; r_k) / \log 2$ in bits per channel use. -/
theorem closedFormRateUncorrelated_le_mutualInfoRV_div_log_two_independent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M K τc : ℕ} {ρ : Fin M → Fin K → ℝ} (hρ : ∀ m k, 0 ≤ ρ m k)
    {pc pd : ℝ} (hpc : 0 ≤ pc) (hpd : 0 ≤ pd)
    {φ : Fin K → Fin τc → ℂ} (hφ_norm : ∀ k, star (φ k) ⬝ᵥ φ k = 1)
    (hφ_orth : Pairwise fun k k' ↦ star (φ k) ⬝ᵥ φ k' = 0)
    {η : Fin M → Fin K → ℝ} (hη : ∀ m k, 0 ≤ η m k)
    {g : Fin M → Fin K → Ω → ℂ} {w : Fin M → Ω → Fin τc → ℂ}
    {s n : Fin K → Ω → ℂ} (k : Fin K)
    (hg_law : ∀ m k', HasLaw (g m k') (complexGaussian1D 0 (ρ m k')) P)
    (hw_law : ∀ m, HasLaw (w m) (properComplexGaussianMeasure 0 1) P)
    (hg_indep : iIndepFun (fun p : Fin M × Fin K ↦ g p.1 p.2) P) (hw_indep : iIndepFun w P)
    (hg_w : (fun ω (p : Fin M × Fin K) ↦ g p.1 p.2 ω) ⟂ᵢ[P] (fun ω m ↦ w m ω))
    (hs_law : ∀ k', HasLaw (s k') (complexGaussian1D 0 1) P) (hs_indep : iIndepFun s P)
    (hn_law : HasLaw (n k) (complexGaussian1D 0 1) P)
    (hgw_s : (fun ω ↦ (fun p : Fin M × Fin K ↦ g p.1 p.2 ω, fun m ↦ w m ω)) ⟂ᵢ[P]
      (fun ω k' ↦ s k' ω))
    (hgws_n : (fun ω ↦ ((fun p : Fin M × Fin K ↦ g p.1 p.2 ω, fun m ↦ w m ω),
      fun k' ↦ s k' ω)) ⟂ᵢ[P] n k) :
    closedFormRateUncorrelated τc pc pd η ρ k ≤
      (mutualInfoRV (s k)
        (downlinkReceivedSignal pd η g (independentChannelEstimate ρ pc φ g w) s n k)
          P).toReal / Real.log 2 := by
  obtain ⟨_, hjoint⟩ := hasLaw_joint_independentChannel_and_estimate hρ hpc hφ_norm hφ_orth
    hg_law hw_law hg_indep hw_indep hg_w
  obtain ⟨hs_mem, hs_mean, hs_var⟩ := moments_of_hasLaw_unit hs_law
  obtain ⟨hgh_s, hghs_n⟩ := indepFun_independent_pair ρ pc φ k hgw_s hgws_n
  rw [← achievableRate_independent_eq_closedFormRateUncorrelated hρ hpc hpd hφ_norm hφ_orth hη k
    hg_law hw_law hg_indep hw_indep hg_w hs_mem hs_mean hs_var hs_indep hn_law hgw_s hgws_n]
  exact achievableRate_le_mutualInfoRV_div_log_two pd η k
    (fun m k' ↦ memLp_mul_star_of_hasLaw_joint hjoint m k m k') hs_law hs_indep hn_law hgh_s hghs_n

end Papers.arxiv_2105_02986
