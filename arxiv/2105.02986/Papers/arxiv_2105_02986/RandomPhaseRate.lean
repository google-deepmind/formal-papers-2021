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
# End-to-End Downlink Rate Theorems under Random RIS Phase Shifts

This module extends the Section II–IV deterministic-phase analysis of `DownlinkRate.lean` to
random RIS phase-shift vectors $\boldsymbol{\theta}(\omega) \in \mathbb{R}^N$ satisfying unit
reflection amplitudes $\alpha_n = 1$ ($\forall n$) and independence from the small-scale channels,
uplink pilot noise, downlink symbols, and receiver noise, as specified in Sections III and IV of
`arXiv:2105.02986v2`. Using Fubini-style disintegration over the phase law $\mu_\theta$, we prove
that the unconditional joint distribution of $(g, \hat{g})$ remains exact proper complex Gaussian
with covariance `jointChannelEstimateCov τc β₂ h₁ 1 βd pc` independent of the distribution of
$\boldsymbol{\theta}$, yielding the random-phase power constraint equivalence, closed-form
achievable rate, Shannon mutual-information lower bound, and zero-covariance specialization under
standard Lean axioms. For the canonical i.i.d. $\mathrm{Unif}[0, 2\pi]$ phase space and joint
witness, see `RandomPhaseWitness.lean`.

## Main declarations

* `Papers.«arxiv-2105.02986».hasLaw_joint_totalChannel_and_estimate_randomPhase`:
  unconditional joint proper complex Gaussian law of $(g, \hat{g})$ under random RIS phases
  $\boldsymbol{\theta}(\omega)$ and unit amplitudes $\alpha_n = 1$.
* End-to-end random-phase theorems (`namespace Papers.«arxiv-2105.02986»`):
  `integral_norm_sq_downlinkTransmitSignal_randomPhase_eq`,
  `integral_norm_sq_downlinkTransmitSignal_randomPhase_le_iff`,
  `effectiveNoiseVar_randomPhase_eq`, `achievableRate_randomPhase_eq_closedFormRateCascaded`,
  `closedFormRateCascaded_le_mutualInfoRV_div_log_two_randomPhase`,
  `achievableRate_randomPhase_eq_closedFormRateUncorrelated_of_cov_eq_zero`,
  `closedFormRateUncorrelated_le_mutualInfoRV_div_log_two_randomPhase_of_cov_eq_zero`:
  end-to-end AP transmit power constraint, effective noise variance, closed-form rate, Shannon
  mutual-information lower bound, and zero-covariance reduction under random RIS phase shifts.

## Source correspondence

* Section III & Section IV (`ICC_B_arxiv.tex`, lines 97–168,
  Section III, Theorem 1, Eq. (12)):
  all declarations in this module.

## Formalization notes

Under shared user-to-RIS Rayleigh fading links, random unit-modulus RIS phase shifts preserve both
the diagonal channel variances $\rho_{m,k}$ and the nonzero cross-AP covariances $c_{m,m',k}$;
consequently `achievableRate_randomPhase_eq_closedFormRateCascaded` retains `crossApRatePenalty` and
reduces to `closedFormRateUncorrelated` when $c_{m,m',k} = 0$ ($m \ne m'$); see
`README.md#formalization-notes`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ComplexOrder Matrix

namespace Papers.arxiv_2105_02986

/-! ### Internal measurable random-phase channel-and-estimate map helpers -/

private noncomputable def randCascadedEstMap {M K S N τc : ℕ}
    (β₂ : Fin S → Fin K → ℝ) (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ)
    (α : Fin N → ℝ) (βd : Fin M → Fin K → ℝ) (pc : ℝ) (φ : Fin K → Fin τc → ℂ)
    (q : (Fin N → ℝ) ×
      (((Fin S × Fin K → Fin N → ℂ) × (Fin M × Fin K → ℂ)) × (Fin M → Fin τc → ℂ))) :
    ((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℂ :=
  let Θ := risPhaseShiftMatrix α q.1
  let gVal : Fin M → Fin K → ℂ := fun m k ↦
    (∑ s : Fin S, ((h₁ m s * Θ) *ᵥ q.2.1.1 (s, k)) ()) + q.2.1.2 (m, k)
  let gHatVal : Fin M → Fin K → ℂ := fun m k ↦
    (mmseWeight τc pc (totalChannelVar (fun s ↦ β₂ s k) (h₁ m) 1 (βd m k)) : ℂ) *
      (star (φ k) ⬝ᵥ ((Real.sqrt (τc * pc) : ℂ) • (∑ j : Fin K, gVal m j • φ j) + q.2.2 m))
  Sum.elim (fun p : Fin M × Fin K ↦ gVal p.1 p.2) (fun p : Fin M × Fin K ↦ gHatVal p.1 p.2)

private lemma measurable_randCascadedEstMap {M K S N τc : ℕ}
    (β₂ : Fin S → Fin K → ℝ) (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ)
    (α : Fin N → ℝ) (βd : Fin M → Fin K → ℝ) (pc : ℝ) (φ : Fin K → Fin τc → ℂ) :
    Measurable (randCascadedEstMap β₂ h₁ α βd pc φ) := by
  have hΘ : ∀ l n : Fin N, Measurable fun q : (Fin N → ℝ) ×
      (((Fin S × Fin K → Fin N → ℂ) × (Fin M × Fin K → ℂ)) × (Fin M → Fin τc → ℂ)) ↦
        risPhaseShiftMatrix α q.1 l n := by
    intro l n
    by_cases hln : l = n
    · subst hln
      simp only [risPhaseShiftMatrix_apply, Matrix.diagonal_apply_eq, risReflectionVec_apply,
        risReflectionEntry_apply]
      refine measurable_const.mul (Complex.continuous_exp.measurable.comp (measurable_const.mul ?_))
      exact Complex.continuous_ofReal.measurable.comp
        ((measurable_pi_apply l).comp measurable_fst)
    · simp [hln]
  have hg : ∀ m k, Measurable fun q : (Fin N → ℝ) ×
      (((Fin S × Fin K → Fin N → ℂ) × (Fin M × Fin K → ℂ)) × (Fin M → Fin τc → ℂ)) ↦
        (∑ s : Fin S, ((h₁ m s * risPhaseShiftMatrix α q.1) *ᵥ q.2.1.1 (s, k)) ()) +
          q.2.1.2 (m, k) := by
    intro m k
    refine (Finset.measurable_sum _ fun s _ ↦ ?_).add
      ((measurable_pi_apply (m, k)).comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    refine Finset.measurable_sum _ fun n _ ↦ Measurable.mul
      (Finset.measurable_sum _ fun l _ ↦ measurable_const.mul (hΘ l n)) ?_
    exact (measurable_pi_apply n).comp
      ((measurable_pi_apply (s, k)).comp
        (measurable_fst.comp (measurable_fst.comp measurable_snd)))
  refine measurable_pi_iff.mpr fun out ↦ ?_
  rcases out with p | p
  · exact hg p.1 p.2
  · simp only [randCascadedEstMap, Sum.elim_inr]
    refine measurable_const.mul ?_
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    refine Finset.measurable_sum _ fun t _ ↦ measurable_const.mul ?_
    refine (measurable_const.mul
        (Finset.measurable_sum _ fun j _ ↦ (hg p.1 j).mul measurable_const)).add ?_
    exact (measurable_pi_apply t).comp ((measurable_pi_apply p.1).comp
      (measurable_snd.comp measurable_snd))

private lemma randCascadedEstMap_comp_eq {Ω : Type*} {M K S N τc : ℕ}
    (β₂ : Fin S → Fin K → ℝ) (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ)
    {α : Fin N → ℝ} (hα : ∀ n, α n = 1) (θ : Ω → Fin N → ℝ)
    (βd : Fin M → Fin K → ℝ) (pc : ℝ) (φ : Fin K → Fin τc → ℂ)
    (h₂ : Fin S → Fin K → Ω → Fin N → ℂ) (hd : Fin M → Fin K → Ω → ℂ)
    (w : Fin M → Ω → Fin τc → ℂ) :
    (fun ω ↦ Sum.elim
        (fun p : Fin M × Fin K ↦ totalChannelRV h₁ (risPhaseShiftMatrix α (θ ω)) h₂ hd p.1 p.2 ω)
        (fun p : Fin M × Fin K ↦
          systemChannelEstimate β₂ h₁ (risPhaseShiftMatrix α (θ ω)) βd pc φ h₂ hd w p.1 p.2 ω)) =
      randCascadedEstMap β₂ h₁ α βd pc φ ∘
        fun ω ↦ (θ ω, ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
          fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω)) := by
  funext ω
  ext out
  rcases out with p | p
  · simp [randCascadedEstMap, totalChannelRV_apply]
  · simp only [Function.comp_apply, randCascadedEstMap, Sum.elim_inr, systemChannelEstimate_apply,
      mmseChannelEstimate_apply, projectedPilotSignal_apply, uplinkPilotSignal_def,
      totalChannelRV_apply]
    rw [totalChannelVar_indep_of_phase _ _ hα (θ ω)]

private lemma indepFun_randomPhase_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ) (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ)
    {α : Fin N → ℝ} (hα : ∀ n, α n = 1) (θ : Ω → Fin N → ℝ)
    (βd : Fin M → Fin K → ℝ) (pc : ℝ) (φ : Fin K → Fin τc → ℂ)
    {h₂ : Fin S → Fin K → Ω → Fin N → ℂ} {hd : Fin M → Fin K → Ω → ℂ}
    {w : Fin M → Ω → Fin τc → ℂ} {s n : Fin K → Ω → ℂ} (k : Fin K)
    (hθhw_s : (fun ω ↦ (θ ω, ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω))) ⟂ᵢ[P] (fun ω k' ↦ s k' ω))
    (hθhws_n : (fun ω ↦ ((θ ω, ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω)), fun k' ↦ s k' ω)) ⟂ᵢ[P] n k) :
    ((fun ω ↦ (fun m j ↦ totalChannelRV h₁ (risPhaseShiftMatrix α (θ ω)) h₂ hd m j ω,
        fun m j ↦ systemChannelEstimate β₂ h₁ (risPhaseShiftMatrix α (θ ω)) βd pc φ
          h₂ hd w m j ω)) ⟂ᵢ[P] (fun ω j ↦ s j ω)) ∧
      ((fun ω ↦ ((fun m j ↦ totalChannelRV h₁ (risPhaseShiftMatrix α (θ ω)) h₂ hd m j ω,
          fun m j ↦ systemChannelEstimate β₂ h₁ (risPhaseShiftMatrix α (θ ω)) βd pc φ
            h₂ hd w m j ω), fun j ↦ s j ω)) ⟂ᵢ[P] n k) := by
  let split : (((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℂ) →
      (Fin M → Fin K → ℂ) × (Fin M → Fin K → ℂ) :=
    fun z ↦ (fun m j ↦ z (Sum.inl (m, j)), fun m j ↦ z (Sum.inr (m, j)))
  have hsplit_meas : Measurable split :=
    (measurable_pi_iff.mpr fun m ↦ measurable_pi_iff.mpr fun j ↦
      measurable_pi_apply (Sum.inl (m, j))).prodMk
      (measurable_pi_iff.mpr fun m ↦ measurable_pi_iff.mpr fun j ↦
        measurable_pi_apply (Sum.inr (m, j)))
  let F := split ∘ randCascadedEstMap β₂ h₁ α βd pc φ
  have hF_meas : Measurable F := hsplit_meas.comp (measurable_randCascadedEstMap β₂ h₁ α βd pc φ)
  have hcomp := congrArg (fun fn ω ↦ split (fn ω))
    (randCascadedEstMap_comp_eq β₂ h₁ hα θ βd pc φ h₂ hd w)
  dsimp only at hcomp
  have h1 : (fun ω ↦ (fun m j ↦ totalChannelRV h₁ (risPhaseShiftMatrix α (θ ω)) h₂ hd m j ω,
      fun m j ↦ systemChannelEstimate β₂ h₁ (risPhaseShiftMatrix α (θ ω)) βd pc φ
        h₂ hd w m j ω)) =
      F ∘ fun ω ↦ (θ ω, ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
        fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω)) := hcomp
  refine ⟨h1 ▸ hθhw_s.comp hF_meas measurable_id, ?_⟩
  have h2 : (fun ω ↦ ((fun m j ↦ totalChannelRV h₁ (risPhaseShiftMatrix α (θ ω)) h₂ hd m j ω,
      fun m j ↦ systemChannelEstimate β₂ h₁ (risPhaseShiftMatrix α (θ ω)) βd pc φ
        h₂ hd w m j ω), fun j ↦ s j ω)) =
      Prod.map F id ∘ fun ω ↦ ((θ ω, ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
        fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω)), fun k' ↦ s k' ω) := by
    funext ω; exact Prod.ext (congrFun h1 ω) rfl
  exact h2 ▸ hθhws_n.comp (hF_meas.prodMap measurable_id) measurable_id

/-! ### Unconditional joint law and end-to-end downlink rate under random RIS phase shifts -/

/-- **Unconditional joint proper complex Gaussian law under random RIS phase shifts**: when unit-
amplitude RIS phase shifts $\boldsymbol{\theta}(\omega)$ are measurable and independent of
$(\mathbf{h}_{2,k}^s, h_{d,k}^m, \mathbf{w}_m)$, the joint channel-and-estimate vector $(g,
\hat{g})$ has the exact same proper complex Gaussian law
$\mathcal{CN}(\mathbf{0}, \mathrm{jointChannelEstimateCov}\;\tau_c\;\beta_2\;\mathbf{h}_1\;
I_N\;\beta_d\;p_c)$ regardless of the distribution of $\boldsymbol{\theta}$. -/
theorem hasLaw_joint_totalChannel_and_estimate_randomPhase {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M K S N τc : ℕ}
    {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) {α : Fin N → ℝ} (hα : ∀ n, α n = 1)
    {θ : Ω → Fin N → ℝ} (hθ_meas : AEMeasurable θ P)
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
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω)) ⟂ᵢ[P] (fun ω m ↦ w m ω))
    (hθ_indep : θ ⟂ᵢ[P] (fun ω ↦ ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω))) :
    (jointChannelEstimateCov τc β₂ h₁ 1 βd pc).PosSemidef ∧
      HasLaw (fun ω ↦ Sum.elim
        (fun p : Fin M × Fin K ↦ totalChannelRV h₁ (risPhaseShiftMatrix α (θ ω)) h₂ hd p.1 p.2 ω)
        (fun p : Fin M × Fin K ↦
          systemChannelEstimate β₂ h₁ (risPhaseShiftMatrix α (θ ω)) βd pc φ h₂ hd w p.1 p.2 ω))
        (properComplexGaussianMeasure 0 (jointChannelEstimateCov τc β₂ h₁ 1 βd pc)) P := by
  let μθ : Measure (Fin N → ℝ) := P.map θ
  have hθ_law : HasLaw θ μθ P := hasLaw_map hθ_meas
  have : IsProbabilityMeasure μθ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hθ_meas MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  let μh₂ : Measure (Fin S × Fin K → Fin N → ℂ) :=
    Measure.pi fun p ↦ properComplexGaussianMeasure 0 ((β₂ p.1 p.2 : ℂ) • 1)
  let μhd : Measure (Fin M × Fin K → ℂ) := Measure.pi fun p ↦ complexGaussian1D 0 (βd p.1 p.2)
  let μw : Measure (Fin M → Fin τc → ℂ) := Measure.pi fun _ ↦ properComplexGaussianMeasure 0 1
  let μW := (μh₂.prod μhd).prod μw
  have hW_law : HasLaw (fun ω ↦ ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω)) μW P :=
    hh_w.hasLaw_prod (hh₂_hd.hasLaw_prod (hh₂_indep.hasLaw_pi fun p ↦ hh₂_law p.1 p.2)
      (hhd_indep.hasLaw_pi fun p ↦ hhd_law p.1 p.2)) (hw_indep.hasLaw_pi hw_law)
  have hpair_law : HasLaw (fun ω ↦ (θ ω, ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω))) (μθ.prod μW) P :=
    hθ_indep.hasLaw_prod hθ_law hW_law
  let F := randCascadedEstMap β₂ h₁ α βd pc φ
  have hF_meas : Measurable F := measurable_randCascadedEstMap β₂ h₁ α βd pc φ
  let target := properComplexGaussianMeasure 0 (jointChannelEstimateCov τc β₂ h₁ 1 βd pc)
  let h₂W : Fin S → Fin K →
      ((Fin S × Fin K → Fin N → ℂ) × (Fin M × Fin K → ℂ)) × (Fin M → Fin τc → ℂ) →
      Fin N → ℂ := fun s k x ↦ x.1.1 (s, k)
  let hdW : Fin M → Fin K →
      ((Fin S × Fin K → Fin N → ℂ) × (Fin M × Fin K → ℂ)) × (Fin M → Fin τc → ℂ) →
      ℂ := fun m k x ↦ x.1.2 (m, k)
  let wW : Fin M →
      ((Fin S × Fin K → Fin N → ℂ) × (Fin M × Fin K → ℂ)) × (Fin M → Fin τc → ℂ) →
      Fin τc → ℂ := fun m x ↦ x.2 m
  have mp_hhdW : MeasurePreserving (fun x :
      ((Fin S × Fin K → Fin N → ℂ) × (Fin M × Fin K → ℂ)) × (Fin M → Fin τc → ℂ) ↦ x.1)
      μW (μh₂.prod μhd) := measurePreserving_fst
  have mp_h₂W := measurePreserving_fst.comp mp_hhdW
  have mp_hdW := measurePreserving_snd.comp mp_hhdW
  have mp_wW : MeasurePreserving (fun x :
      ((Fin S × Fin K → Fin N → ℂ) × (Fin M × Fin K → ℂ)) × (Fin M → Fin τc → ℂ) ↦ x.2)
      μW μw := measurePreserving_snd
  have hh₂W : ∀ s k, HasLaw (h₂W s k) (properComplexGaussianMeasure 0 ((β₂ s k : ℂ) • 1)) μW :=
    fun s k ↦ ((measurePreserving_eval _ (s, k)).comp mp_h₂W).hasLaw
  have hhdW : ∀ m k, HasLaw (hdW m k) (complexGaussian1D 0 (βd m k)) μW :=
    fun m k ↦ ((measurePreserving_eval _ (m, k)).comp mp_hdW).hasLaw
  have hwW : ∀ m, HasLaw (wW m) (properComplexGaussianMeasure 0 1) μW :=
    fun m ↦ ((measurePreserving_eval _ m).comp mp_wW).hasLaw
  have hslice_psd : (jointChannelEstimateCov τc β₂ h₁ 1 βd pc).PosSemidef ∧
      ∀ ϑ : Fin N → ℝ, μW.map (fun x ↦ F (ϑ, x)) = target := by
    have hjointW : ∀ Θ, (jointChannelEstimateCov τc β₂ h₁ Θ βd pc).PosSemidef ∧
        HasLaw (fun x ↦ Sum.elim (fun p : Fin M × Fin K ↦ totalChannelRV h₁ Θ h₂W hdW p.1 p.2 x)
          (fun p : Fin M × Fin K ↦ systemChannelEstimate β₂ h₁ Θ βd pc φ h₂W hdW wW p.1 p.2 x))
          (properComplexGaussianMeasure 0 (jointChannelEstimateCov τc β₂ h₁ Θ βd pc)) μW :=
      fun Θ ↦ hasLaw_joint_totalChannel_and_estimate hβ₂ h₁ Θ hβd hpc hφ_norm hφ_orth
        hh₂W hhdW hwW
        ((iIndepFun_iff_hasLaw_pi_pi (fun p : Fin S × Fin K ↦ hh₂W p.1 p.2)).mpr mp_h₂W.hasLaw)
        ((iIndepFun_iff_hasLaw_pi_pi (fun p : Fin M × Fin K ↦ hhdW p.1 p.2)).mpr mp_hdW.hasLaw)
        ((iIndepFun_iff_hasLaw_pi_pi hwW).mpr mp_wW.hasLaw)
        ((indepFun_iff_hasLaw_prodMk_prod mp_h₂W.hasLaw mp_hdW.hasLaw).mpr mp_hhdW.hasLaw)
        ((indepFun_iff_hasLaw_prodMk_prod mp_hhdW.hasLaw mp_wW.hasLaw).mpr HasLaw.id)
    refine ⟨(hjointW 1).1, fun ϑ ↦ ?_⟩
    have hϑ := hjointW (risPhaseShiftMatrix α ϑ)
    rw [jointChannelEstimateCov_indep_of_phase τc β₂ h₁ hα ϑ βd pc] at hϑ
    have heq : (fun x ↦ F (ϑ, x)) = fun x ↦ Sum.elim
        (fun p : Fin M × Fin K ↦ totalChannelRV h₁ (risPhaseShiftMatrix α ϑ) h₂W hdW p.1 p.2 x)
        (fun p : Fin M × Fin K ↦
          systemChannelEstimate β₂ h₁ (risPhaseShiftMatrix α ϑ) βd pc φ h₂W hdW wW p.1 p.2 x) := by
      funext x; ext out
      rcases out with p | p
      · simp [F, randCascadedEstMap, totalChannelRV_apply, h₂W, hdW]
      · simp only [F, randCascadedEstMap, Sum.elim_inr, systemChannelEstimate_apply,
          mmseChannelEstimate_apply, projectedPilotSignal_apply, uplinkPilotSignal_def,
          totalChannelRV_apply, h₂W, hdW, wW]
        rw [totalChannelVar_indep_of_phase _ _ hα ϑ]
    rw [heq]
    exact hϑ.2.map_eq
  have hF_law : HasLaw F target (μθ.prod μW) := by
    refine ⟨hF_meas.aemeasurable, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply hF_meas hA, Measure.prod_apply (hF_meas hA)]
    have hsec : ∀ ϑ : Fin N → ℝ, μW (Prod.mk ϑ ⁻¹' (F ⁻¹' A)) = target A := by
      intro ϑ
      have hm_sec : Measurable fun x ↦ F (ϑ, x) :=
        hF_meas.comp (measurable_const.prodMk measurable_id)
      rw [← hslice_psd.2 ϑ, Measure.map_apply hm_sec hA]; rfl
    simp_rw [hsec]; simp
  refine ⟨hslice_psd.1, ?_⟩
  rw [randCascadedEstMap_comp_eq β₂ h₁ hα θ βd pc φ h₂ hd w]
  exact hF_law.fun_comp hpair_law

/-- End-to-end AP average transmit power identity under random unit-amplitude RIS phase shifts
$\boldsymbol{\theta}(\omega)$. -/
theorem integral_norm_sq_downlinkTransmitSignal_randomPhase_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M K S N τc : ℕ} {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) {α : Fin N → ℝ} (hα : ∀ n, α n = 1)
    {θ : Ω → Fin N → ℝ} (hθ_meas : AEMeasurable θ P)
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
    (hθ_indep : θ ⟂ᵢ[P] (fun ω ↦ ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m' ↦ w m' ω)))
    (hs_mem : ∀ k, MemLp (s k) 2 P) (hs_mean : ∀ k, ∫ ω, s k ω ∂P = 0)
    (hs_var : ∀ k, ∫ ω, ‖s k ω‖ ^ 2 ∂P = 1) (hs_indep : iIndepFun s P)
    (hθhw_s : (fun ω ↦ (θ ω, ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m' ↦ w m' ω))) ⟂ᵢ[P] (fun ω k ↦ s k ω)) :
    ∫ ω, ‖downlinkTransmitSignal pd η (fun m' k' ω' ↦
        systemChannelEstimate β₂ h₁ (risPhaseShiftMatrix α (θ ω')) βd pc φ h₂ hd w m' k' ω')
        s m ω‖ ^ 2 ∂P =
      pd * ∑ k : Fin K, η m k *
        mmseEstimateVar τc pc (totalChannelVar (fun s' ↦ β₂ s' k) (h₁ m) 1 (βd m k)) := by
  let g : Fin M → Fin K → Ω → ℂ :=
    fun m' k' ω' ↦ totalChannelRV h₁ (risPhaseShiftMatrix α (θ ω')) h₂ hd m' k' ω'
  let gHat : Fin M → Fin K → Ω → ℂ := fun m' k' ω' ↦
    systemChannelEstimate β₂ h₁ (risPhaseShiftMatrix α (θ ω')) βd pc φ h₂ hd w m' k' ω'
  obtain ⟨hC, hjoint⟩ := hasLaw_joint_totalChannel_and_estimate_randomPhase hβ₂ h₁ hα hθ_meas hβd
    hpc hφ_norm hφ_orth hh₂_law hhd_law hw_law hh₂_indep hhd_indep hw_indep hh₂_hd hh_w hθ_indep
  have hgHat_s : (fun ω k ↦ gHat m k ω) ⟂ᵢ[P] (fun ω k ↦ s k ω) := by
    let splitEst : (((Fin M × Fin K) ⊕ (Fin M × Fin K)) → ℂ) → Fin K → ℂ :=
      fun z k ↦ z (Sum.inr (m, k))
    have hm_split : Measurable splitEst :=
      measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (Sum.inr (m, k))
    have hcomp : (fun ω k ↦ gHat m k ω) =
        (splitEst ∘ randCascadedEstMap β₂ h₁ α βd pc φ) ∘
          fun ω ↦ (θ ω, ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
            fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m' ↦ w m' ω)) :=
      congrArg (fun fn ω ↦ splitEst (fn ω))
        (randCascadedEstMap_comp_eq β₂ h₁ hα θ βd pc φ h₂ hd w)
    rw [hcomp]
    exact hθhw_s.comp (hm_split.comp (measurable_randCascadedEstMap β₂ h₁ α βd pc φ)) measurable_id
  exact integral_norm_sq_downlinkTransmitSignal hpd hη
    (fun k ↦ memLp_estimate_of_hasLaw_joint (g := g) (gHat := gHat) hjoint m k)
    (fun k ↦ integral_norm_sq_estimate_eq_mmseEstimateVar τc hβ₂ h₁ 1 hβd hpc hC
      (g := g) (gHat := gHat) hjoint m k)
    hs_mem hs_mean hs_var hs_indep hgHat_s

/-- End-to-end AP transmit power constraint equivalence under random unit-amplitude RIS phase
shifts $\boldsymbol{\theta}(\omega)$ for $p_d > 0$. -/
theorem integral_norm_sq_downlinkTransmitSignal_randomPhase_le_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M K S N τc : ℕ} {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) {α : Fin N → ℝ} (hα : ∀ n, α n = 1)
    {θ : Ω → Fin N → ℝ} (hθ_meas : AEMeasurable θ P)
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
    (hθ_indep : θ ⟂ᵢ[P] (fun ω ↦ ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m' ↦ w m' ω)))
    (hs_mem : ∀ k, MemLp (s k) 2 P) (hs_mean : ∀ k, ∫ ω, s k ω ∂P = 0)
    (hs_var : ∀ k, ∫ ω, ‖s k ω‖ ^ 2 ∂P = 1) (hs_indep : iIndepFun s P)
    (hθhw_s : (fun ω ↦ (θ ω, ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m' ↦ w m' ω))) ⟂ᵢ[P] (fun ω k ↦ s k ω)) :
    ∫ ω, ‖downlinkTransmitSignal pd η (fun m' k' ω' ↦
        systemChannelEstimate β₂ h₁ (risPhaseShiftMatrix α (θ ω')) βd pc φ h₂ hd w m' k' ω')
        s m ω‖ ^ 2 ∂P ≤ pd ↔
      ∑ k : Fin K, η m k *
        mmseEstimateVar τc pc (totalChannelVar (fun s' ↦ β₂ s' k) (h₁ m) 1 (βd m k)) ≤ 1 := by
  rw [integral_norm_sq_downlinkTransmitSignal_randomPhase_eq hβ₂ h₁ hα hθ_meas hβd hpc hpd.le
    hφ_norm hφ_orth m hη hh₂_law hhd_law hw_law hh₂_indep hhd_indep hw_indep hh₂_hd hh_w hθ_indep
    hs_mem hs_mean hs_var hs_indep hθhw_s]
  nth_rw 2 [← mul_one pd]
  exact mul_le_mul_iff_right₀ hpd

/-- Exact closed-form evaluation of the effective downlink noise variance $\mathrm{Var}(E_k)$
under random unit-amplitude RIS phase shifts $\boldsymbol{\theta}(\omega)$. -/
theorem effectiveNoiseVar_randomPhase_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M K S N τc : ℕ} {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) {α : Fin N → ℝ} (hα : ∀ n, α n = 1)
    {θ : Ω → Fin N → ℝ} (hθ_meas : AEMeasurable θ P)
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
    (hθ_indep : θ ⟂ᵢ[P] (fun ω ↦ ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω)))
    (hs_mem : ∀ k', MemLp (s k') 2 P) (hs_mean : ∀ k', ∫ ω, s k' ω ∂P = 0)
    (hs_var : ∀ k', ∫ ω, ‖s k' ω‖ ^ 2 ∂P = 1) (hs_indep : iIndepFun s P)
    (hn_law : HasLaw (n k) (complexGaussian1D 0 1) P)
    (hθhw_s : (fun ω ↦ (θ ω, ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω))) ⟂ᵢ[P] (fun ω k' ↦ s k' ω))
    (hθhws_n : (fun ω ↦ ((θ ω, ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω)), fun k' ↦ s k' ω)) ⟂ᵢ[P] n k) :
    effectiveNoiseVar P pd η
        (fun m j ω ↦ totalChannelRV h₁ (risPhaseShiftMatrix α (θ ω)) h₂ hd m j ω)
        (fun m j ω ↦
          systemChannelEstimate β₂ h₁ (risPhaseShiftMatrix α (θ ω)) βd pc φ h₂ hd w m j ω)
        s n k =
      pd * (∑ k' : Fin K, ∑ m : Fin M,
          η m k' *
            mmseEstimateVar τc pc (totalChannelVar (fun s' ↦ β₂ s' k') (h₁ m) 1 (βd m k')) *
            totalChannelVar (fun s' ↦ β₂ s' k) (h₁ m) 1 (βd m k)) +
        crossApRatePenalty τc pc pd η β₂ h₁ 1 βd k + 1 := by
  let g : Fin M → Fin K → Ω → ℂ :=
    fun m j ω ↦ totalChannelRV h₁ (risPhaseShiftMatrix α (θ ω)) h₂ hd m j ω
  let gHat : Fin M → Fin K → Ω → ℂ :=
    fun m j ω ↦ systemChannelEstimate β₂ h₁ (risPhaseShiftMatrix α (θ ω)) βd pc φ h₂ hd w m j ω
  obtain ⟨hC, hjoint⟩ := hasLaw_joint_totalChannel_and_estimate_randomPhase hβ₂ h₁ hα hθ_meas hβd
    hpc hφ_norm hφ_orth hh₂_law hhd_law hw_law hh₂_indep hhd_indep hw_indep hh₂_hd hh_w hθ_indep
  obtain ⟨hgh_s, hghs_n⟩ :=
    indepFun_randomPhase_pair β₂ h₁ hα θ βd pc φ k hθhw_s hθhws_n
  rw [effectiveNoiseVar_eq_decomp (g := g) (gHat := gHat) pd η k
    (fun m k' ↦ memLp_mul_star_of_hasLaw_joint (g := g) (gHat := gHat) hjoint m k m k')
    hs_mem hs_mean hs_var hs_indep hn_law hgh_s hghs_n,
    sum_beamforming_and_interference_eq_of_jointLaw τc hβ₂ h₁ 1 hβd hpc hpd hη hC
      (g := g) (gHat := gHat) hjoint k]

/-- **Theorem 1 under random RIS phase shifts**: for arbitrary measurable random phase shifts
$\boldsymbol{\theta}(\omega)$ independent of the fading links and noise and unit reflection
amplitudes $\alpha_n = 1$, the achievable rate `achievableRate` equals `closedFormRateCascaded`
evaluated at $\boldsymbol{\Theta} = I_N$, independent of the distribution of
$\boldsymbol{\theta}$. -/
theorem achievableRate_randomPhase_eq_closedFormRateCascaded
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M K S N τc : ℕ} {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) {α : Fin N → ℝ} (hα : ∀ n, α n = 1)
    {θ : Ω → Fin N → ℝ} (hθ_meas : AEMeasurable θ P)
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
    (hθ_indep : θ ⟂ᵢ[P] (fun ω ↦ ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω)))
    (hs_mem : ∀ k', MemLp (s k') 2 P) (hs_mean : ∀ k', ∫ ω, s k' ω ∂P = 0)
    (hs_var : ∀ k', ∫ ω, ‖s k' ω‖ ^ 2 ∂P = 1) (hs_indep : iIndepFun s P)
    (hn_law : HasLaw (n k) (complexGaussian1D 0 1) P)
    (hθhw_s : (fun ω ↦ (θ ω, ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω))) ⟂ᵢ[P] (fun ω k' ↦ s k' ω))
    (hθhws_n : (fun ω ↦ ((θ ω, ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω)), fun k' ↦ s k' ω)) ⟂ᵢ[P] n k) :
    achievableRate P pd η
        (fun m j ω ↦ totalChannelRV h₁ (risPhaseShiftMatrix α (θ ω)) h₂ hd m j ω)
        (fun m j ω ↦
          systemChannelEstimate β₂ h₁ (risPhaseShiftMatrix α (θ ω)) βd pc φ h₂ hd w m j ω)
        s n k =
      closedFormRateCascaded τc pc pd η β₂ h₁ 1 βd k := by
  let g : Fin M → Fin K → Ω → ℂ :=
    fun m j ω ↦ totalChannelRV h₁ (risPhaseShiftMatrix α (θ ω)) h₂ hd m j ω
  let gHat : Fin M → Fin K → Ω → ℂ :=
    fun m j ω ↦ systemChannelEstimate β₂ h₁ (risPhaseShiftMatrix α (θ ω)) βd pc φ h₂ hd w m j ω
  obtain ⟨hC, hjoint⟩ := hasLaw_joint_totalChannel_and_estimate_randomPhase hβ₂ h₁ hα hθ_meas hβd
    hpc hφ_norm hφ_orth hh₂_law hhd_law hw_law hh₂_indep hhd_indep hw_indep hh₂_hd hh_w hθ_indep
  rw [achievableRate_apply,
    norm_sq_desiredSignalGain_eq_of_jointLaw τc β₂ h₁ 1 βd hpc hpd η hC
      (g := g) (gHat := gHat) hjoint k,
    effectiveNoiseVar_randomPhase_eq hβ₂ h₁ hα hθ_meas hβd hpc hpd hφ_norm hφ_orth hη k
      hh₂_law hhd_law hw_law hh₂_indep hhd_indep hw_indep hh₂_hd hh_w hθ_indep hs_mem hs_mean
      hs_var hs_indep hn_law hθhw_s hθhws_n,
    closedFormRateCascaded_apply]

/-- **End-to-end Shannon mutual-information lower bound under random RIS phase shifts**: for
i.i.d. $\mathcal{CN}(0, 1)$ symbols $s_{k'}$, `closedFormRateCascaded` at $\boldsymbol{\Theta} =
I_N$ lower-bounds $I(s_k; r_k) / \log 2$ under random unit-amplitude RIS phase shifts
$\boldsymbol{\theta}(\omega)$. -/
theorem closedFormRateCascaded_le_mutualInfoRV_div_log_two_randomPhase
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M K S N τc : ℕ} {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) {α : Fin N → ℝ} (hα : ∀ n, α n = 1)
    {θ : Ω → Fin N → ℝ} (hθ_meas : AEMeasurable θ P)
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
    (hθ_indep : θ ⟂ᵢ[P] (fun ω ↦ ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω)))
    (hs_law : ∀ k', HasLaw (s k') (complexGaussian1D 0 1) P) (hs_indep : iIndepFun s P)
    (hn_law : HasLaw (n k) (complexGaussian1D 0 1) P)
    (hθhw_s : (fun ω ↦ (θ ω, ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω))) ⟂ᵢ[P] (fun ω k' ↦ s k' ω))
    (hθhws_n : (fun ω ↦ ((θ ω, ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω)), fun k' ↦ s k' ω)) ⟂ᵢ[P] n k) :
    closedFormRateCascaded τc pc pd η β₂ h₁ 1 βd k ≤
      (mutualInfoRV (s k)
        (downlinkReceivedSignal pd η
          (fun m j ω ↦ totalChannelRV h₁ (risPhaseShiftMatrix α (θ ω)) h₂ hd m j ω)
          (fun m j ω ↦
            systemChannelEstimate β₂ h₁ (risPhaseShiftMatrix α (θ ω)) βd pc φ h₂ hd w m j ω)
          s n k) P).toReal / Real.log 2 := by
  let g : Fin M → Fin K → Ω → ℂ :=
    fun m j ω ↦ totalChannelRV h₁ (risPhaseShiftMatrix α (θ ω)) h₂ hd m j ω
  let gHat : Fin M → Fin K → Ω → ℂ :=
    fun m j ω ↦ systemChannelEstimate β₂ h₁ (risPhaseShiftMatrix α (θ ω)) βd pc φ h₂ hd w m j ω
  obtain ⟨_, hjoint⟩ := hasLaw_joint_totalChannel_and_estimate_randomPhase hβ₂ h₁ hα hθ_meas hβd
    hpc hφ_norm hφ_orth hh₂_law hhd_law hw_law hh₂_indep hhd_indep hw_indep hh₂_hd hh_w hθ_indep
  have hs_mem : ∀ k', MemLp (s k') 2 P :=
    fun k' ↦ (hs_law k').memLp (memLp_id_complexGaussian1D 0 1 2 (by simp))
  have hs_mean : ∀ k', ∫ ω, s k' ω ∂P = 0 :=
    fun k' ↦ by rw [(hs_law k').integral_eq, integral_id_complexGaussian1D]
  have hs_var : ∀ k', ∫ ω, ‖s k' ω‖ ^ 2 ∂P = 1 := fun k' ↦ by
    simpa [Function.comp_def] using
      ((hs_law k').integral_comp (f := fun z : ℂ ↦ ‖z‖ ^ 2)
        (by fun_prop : Continuous fun z : ℂ ↦ ‖z‖ ^ 2).aestronglyMeasurable).trans
      (integral_norm_sq_complexGaussian1D zero_le_one)
  obtain ⟨hgh_s, hghs_n⟩ :=
    indepFun_randomPhase_pair β₂ h₁ hα θ βd pc φ k hθhw_s hθhws_n
  rw [← achievableRate_randomPhase_eq_closedFormRateCascaded hβ₂ h₁ hα hθ_meas hβd hpc hpd
    hφ_norm hφ_orth hη k hh₂_law hhd_law hw_law hh₂_indep hhd_indep hw_indep hh₂_hd hh_w hθ_indep
    hs_mem hs_mean hs_var hs_indep hn_law hθhw_s hθhws_n]
  exact achievableRate_le_mutualInfoRV_div_log_two pd η k
    (fun m k' ↦ memLp_mul_star_of_hasLaw_joint (g := g) (gHat := gHat) hjoint m k m k')
    hs_law hs_indep hn_law hgh_s hghs_n

/-- **Random-phase specialization (`c_{m,m',k} = 0` for `m ≠ m'`)**: when all distinct-AP
channel covariances at $\boldsymbol{\Theta} = I_N$ vanish, the random-phase achievable rate equals
`closedFormRateUncorrelated` (Eq. (12)). -/
theorem achievableRate_randomPhase_eq_closedFormRateUncorrelated_of_cov_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M K S N τc : ℕ} {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) {α : Fin N → ℝ} (hα : ∀ n, α n = 1)
    {θ : Ω → Fin N → ℝ} (hθ_meas : AEMeasurable θ P)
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
    (hθ_indep : θ ⟂ᵢ[P] (fun ω ↦ ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω)))
    (hs_mem : ∀ k', MemLp (s k') 2 P) (hs_mean : ∀ k', ∫ ω, s k' ω ∂P = 0)
    (hs_var : ∀ k', ∫ ω, ‖s k' ω‖ ^ 2 ∂P = 1) (hs_indep : iIndepFun s P)
    (hn_law : HasLaw (n k) (complexGaussian1D 0 1) P)
    (hθhw_s : (fun ω ↦ (θ ω, ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω))) ⟂ᵢ[P] (fun ω k' ↦ s k' ω))
    (hθhws_n : (fun ω ↦ ((θ ω, ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω)), fun k' ↦ s k' ω)) ⟂ᵢ[P] n k)
    (hcov0 : ∀ m m', m ≠ m' → totalChannelCov β₂ h₁ 1 βd m m' k = 0) :
    achievableRate P pd η
        (fun m j ω ↦ totalChannelRV h₁ (risPhaseShiftMatrix α (θ ω)) h₂ hd m j ω)
        (fun m j ω ↦
          systemChannelEstimate β₂ h₁ (risPhaseShiftMatrix α (θ ω)) βd pc φ h₂ hd w m j ω)
        s n k =
      closedFormRateUncorrelated τc pc pd η
        (fun m k' ↦ totalChannelVar (fun s' ↦ β₂ s' k') (h₁ m) 1 (βd m k')) k := by
  rw [achievableRate_randomPhase_eq_closedFormRateCascaded hβ₂ h₁ hα hθ_meas hβd hpc hpd
    hφ_norm hφ_orth hη k hh₂_law hhd_law hw_law hh₂_indep hhd_indep hw_indep hh₂_hd hh_w hθ_indep
    hs_mem hs_mean hs_var hs_indep hn_law hθhw_s hθhws_n,
    closedFormRateCascaded_eq_closedFormRateUncorrelated_of_cov_eq_zero τc pc pd η β₂ h₁ 1 βd k
      hcov0]

/-- **Random-phase Shannon lower bound (`c_{m,m',k} = 0` for `m ≠ m'`)**: when distinct-AP
channel covariances at $\boldsymbol{\Theta} = I_N$ vanish, `closedFormRateUncorrelated`
(Eq. (12)) lower-bounds $I(s_k; r_k) / \log 2$ under random unit-amplitude RIS phase shifts
$\boldsymbol{\theta}(\omega)$. -/
theorem closedFormRateUncorrelated_le_mutualInfoRV_div_log_two_randomPhase_of_cov_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M K S N τc : ℕ} {β₂ : Fin S → Fin K → ℝ} (hβ₂ : ∀ s k, 0 ≤ β₂ s k)
    (h₁ : Fin M → Fin S → Matrix Unit (Fin N) ℂ) {α : Fin N → ℝ} (hα : ∀ n, α n = 1)
    {θ : Ω → Fin N → ℝ} (hθ_meas : AEMeasurable θ P)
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
    (hθ_indep : θ ⟂ᵢ[P] (fun ω ↦ ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω)))
    (hs_law : ∀ k', HasLaw (s k') (complexGaussian1D 0 1) P) (hs_indep : iIndepFun s P)
    (hn_law : HasLaw (n k) (complexGaussian1D 0 1) P)
    (hθhw_s : (fun ω ↦ (θ ω, ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω))) ⟂ᵢ[P] (fun ω k' ↦ s k' ω))
    (hθhws_n : (fun ω ↦ ((θ ω, ((fun p : Fin S × Fin K ↦ h₂ p.1 p.2 ω,
      fun p : Fin M × Fin K ↦ hd p.1 p.2 ω), fun m ↦ w m ω)), fun k' ↦ s k' ω)) ⟂ᵢ[P] n k)
    (hcov0 : ∀ m m', m ≠ m' → totalChannelCov β₂ h₁ 1 βd m m' k = 0) :
    closedFormRateUncorrelated τc pc pd η
        (fun m k' ↦ totalChannelVar (fun s' ↦ β₂ s' k') (h₁ m) 1 (βd m k')) k ≤
      (mutualInfoRV (s k)
        (downlinkReceivedSignal pd η
          (fun m j ω ↦ totalChannelRV h₁ (risPhaseShiftMatrix α (θ ω)) h₂ hd m j ω)
          (fun m j ω ↦
            systemChannelEstimate β₂ h₁ (risPhaseShiftMatrix α (θ ω)) βd pc φ h₂ hd w m j ω)
          s n k) P).toReal / Real.log 2 := by
  rw [← closedFormRateCascaded_eq_closedFormRateUncorrelated_of_cov_eq_zero τc pc pd η β₂ h₁ 1 βd k
    hcov0]
  exact closedFormRateCascaded_le_mutualInfoRV_div_log_two_randomPhase hβ₂ h₁ hα hθ_meas hβd hpc hpd
    hφ_norm hφ_orth hη k hh₂_law hhd_law hw_law hh₂_indep hhd_indep hw_indep hh₂_hd hh_w hθ_indep
    hs_law hs_indep hn_law hθhw_s hθhws_n

end Papers.arxiv_2105_02986
