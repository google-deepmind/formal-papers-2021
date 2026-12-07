module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, Siva Theja Maguluri, Sanjay
   Shakkottai, Karthikeyan Shanmugam, "A Lyapunov Theory for Finite-Sample Guarantees of
   Asynchronous Q-Learning and TD-Learning Variants", arXiv:2102.01567 (v4),
   https://arxiv.org/abs/2102.01567. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2102_01567.RL.QLearning.Operators
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake
/-!
# Off-Policy Control: Asynchronous Q-Learning Convergence and Sample Complexity

Finite-sample convergence guarantees and sample complexity for asynchronous Q-learning under
constant and diminishing step sizes, plus Appendix B.4 comparison with high-probability bounds
(`arXiv:2102.01567v4`, §3.1 and Appendix B, under standard Lean axioms).

## Main declarations
* `qLearning_constStep_bound`, `qLearning_constStep_threshold`,
  `qLearning_constStep_bound_subsingleton`.
* `qLearning_linearStep_lt_one_bound`, `qLearning_linearStep_eq_one_bound`,
  `qLearning_linearStep_gt_one_bound`, `qLearning_polyStep_bound`.
* `qLearningSampleConst`, `qLearning_sampleComplexity`, `exists_qLearning_sampleComplexity`.
* `integral_le_gaussian_tail`, `qLearning_expected_error_le_of_uniform_concentration`,
  `qLearning_expected_error_le_of_pointwise_concentration`, `tendsto_one_sub_div_sq_pow`.

## Source correspondence
`arXiv.tex` (`arXiv:2102.01567v4`): `\label{thm:Q}` (359), `\label{pf:thm:Q}` (1333),
`\label{thm:Q1}` (1357), `\label{co:Q}` (373), `\label{pf:co:Q}` (1384),
`\label{ap:Q:dimension}` (1399), `\label{eq:70}` (1447), `\label{eq:71}` (1461).

## Formalization notes
* `\label{thm:Q1}` (2) (line 1378) omits `\alpha` in the variance numerator and exponent `\xi`
  on `k + h` in the denominator (restored here to match `\label{thm:sa1}`).
-/
@[expose] public section
namespace Papers.arxiv_2102_01567
open Filter Finset Matrix MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix NNReal

/-! ### 3. Theorem 3.1: Finite-Sample Constant-Step Bounds -/

section ConstantStepBounds

private lemma nontrivial_stepWindow_one_of_two_le_card {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] (hd : 2 ≤ Fintype.card (S × A)) : Nontrivial (StepWindow S A 1) := by
  have hcard : 2 ≤ Fintype.card (S × (Fin 1 → A × S)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_one, Fintype.card_prod,
      ← mul_assoc]
    rw [Fintype.card_prod] at hd; exact hd.trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  change 2 ≤ Fintype.card (StepWindow S A 1) at hcard
  exact Fintype.one_lt_card_iff_nontrivial.mp (Nat.lt_of_lt_of_le one_lt_two hcard)

private lemma min_phi2_div_phi3_eq {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    let φ₂ := (1 - β) / 2; let φ₃ := 456 * Real.exp 1 * Real.log d / (1 - β)
    min (φ₂ / (φ₃ * (effLip 2 0) ^ 2)) (1 / (4 * effLip 2 0)) =
      (1 - β) ^ 2 / (8208 * Real.exp 1 * Real.log (d : ℝ)) := by
  intro φ₂ φ₃; have h1β0 : 0 < 1 - β := sub_pos.mpr hβ.2
  have h1β1 : 1 - β < 1 := by linarith [hβ.1]
  have hlog : 1 / 2 < Real.log (d : ℝ) := (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) <
    Real.log 2).trans_le (Real.log_le_log zero_lt_two (Nat.ofNat_le_cast.mpr hd))
  have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  rw [show φ₂ / (φ₃ * (effLip 2 0) ^ 2) = (1 - β) ^ 2 / (8208 * Real.exp 1 * Real.log d) from by
    dsimp only [φ₂, φ₃]; rw [effLip_def]; field_simp [h1β0.ne']; ring]
  refine min_eq_left ?_; rw [effLip_def]
  exact (div_le_div₀ zero_le_one (by nlinarith : (1 - β) ^ 2 ≤ 1) (by positivity)
    (by nlinarith : (12 : ℝ) ≤ 8208 * Real.exp 1 * Real.log (d : ℝ))).trans_eq (by norm_num)

private lemma sq_saConstC1_le {S A : Type*} [Fintype S] [Fintype A]
    (Q₀ QStar : EuclideanSpace ℝ (S × A)) :
    saConstC1 (linftySeminorm (S × A)) Q₀ QStar (effLip 2 0) (effBound 1 0) ≤
      (linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀ + 1) ^ 2 := by
  rw [saConstC1_def, effLip_def, effBound_def]
  have := apply_nonneg (linftySeminorm (S × A)) (Q₀ - QStar)
  have := apply_nonneg (linftySeminorm (S × A)) Q₀
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

private lemma c1_pre_post_le {S A : Type*} [Fintype S] [Fintype A]
    (Q₀ QStar : EuclideanSpace ℝ (S × A)) {r : ℝ} (hr : 0 ≤ r) :
    3 * saConstC1 (linftySeminorm (S × A)) Q₀ QStar (effLip 2 0) (effBound 1 0) * r ≤
      3 * (linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀ + 1) ^ 2 * r :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sq_saConstC1_le Q₀ QStar) (by norm_num))
    hr

private lemma saConstC2_qLearning_eq {S A : Type*} [Fintype S] [Fintype A]
    (QStar : EuclideanSpace ℝ (S × A)) : saConstC2 (linftySeminorm (S × A)) QStar (effLip 2 0)
      (effBound 1 0) = (3 * linftySeminorm (S × A) QStar + 1) ^ 2 := by
  rw [saConstC2_def, effLip_def, effBound_def]; ring_nf

section ConstStepTheorems
variable {S A Ω : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
  [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
  [Nonempty S] [Nonempty A] {mΩ : MeasurableSpace Ω}

/-- Theorem 3.1 (`\label{thm:Q}`): finite-sample pre-burn-in and post-burn-in mean-square error
bounds for constant-step asynchronous Q-learning. -/
theorem qLearning_constStep_bound {P : S → A → S → ℝ} {π_b : Matrix S A ℝ}
    (hErg : IsQLearningErgodic P π_b) (hd : 2 ≤ Fintype.card (S × A)) {𝒢 : Filtration ℕ mΩ}
    {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT : IsMDPTrajectory P π_b 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (Q₀ : EuclideanSpace ℝ (S × A)) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hstep : α * ((stepWindowMatrix P π_b 1).mixingTime
        (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1) α : ℝ) ≤
        (1 - qContractionFactor P π_b γ) ^ 2 /
          (8208 * Real.exp 1 * Real.log (Fintype.card (S × A)))) :
    let β₁ := qContractionFactor P π_b γ
    let t_α := (stepWindowMatrix P π_b 1).mixingTime
      (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1) α
    let Q := qLearningIterate R γ (fun _ ↦ α) S_seq A_seq Q₀
    let QStar : EuclideanSpace ℝ (S × A) := WithLp.toLp 2 (optimalRewardQValue P R γ)
    (∀ k ≤ t_α, ∀ ω, (linftySeminorm (S × A) (Q k ω - QStar)) ^ 2 ≤
      (linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀ + 1) ^ 2) ∧
    ∀ k ≥ t_α, ∫ ω, (linftySeminorm (S × A) (Q k ω - QStar)) ^ 2 ∂μ ≤
      3 * (linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀ + 1) ^ 2 *
        (1 - (1 - β₁) * α / 2) ^ (k - t_α) +
      912 * Real.exp 1 * (3 * linftySeminorm (S × A) QStar + 1) ^ 2 *
        (Real.log (Fintype.card (S × A)) / (1 - β₁) ^ 2) * α * (t_α : ℝ) := by
  let _ : Nontrivial (StepWindow S A 1) := nontrivial_stepWindow_one_of_two_le_card hd
  intro β₁ t_α Q QStar; have hβ := qContractionFactor_mem_Ioo hErg hγ
  have h1β0 : 0 < 1 - β₁ := sub_pos.mpr hβ.2
  obtain ⟨_, _, _, _, _, hS, hL, hθ, hℓ, hu, hg, hℓ_le, hu_le, _, hφ₁, _, hφ₂, _, _, hφ₃⟩ :=
    exists_linfty_moreau_constants (S × A) hd hβ
  obtain ⟨_, _, _, _, hMC, _⟩ := hasGeometricTVMixing_qLearningStepWindow hErg
  let φ₂ := (1 - β₁) / 2; let φ₃ := 456 * Real.exp 1 * Real.log (Fintype.card (S × A)) / (1 - β₁)
  have hcond : α * (t_α : ℝ) ≤ min (φ₂ / (φ₃ * (effLip 2 0) ^ 2)) (1 / (4 * effLip 2 0)) := by
    rwa [min_phi2_div_phi3_eq hd hβ]
  have hbd := sa_bound_constStep_literal (fun _ ↦ eq_zero_of_linftySeminorm_eq_zero) hS hθ hL hℓ hu
    hℓ_le hu_le hg (isUniformlyLipschitzBounded_qLearningOp hR hγ) hMC
    (isMarkovChain_trajStepWindow hErg.1 hErg.2.1 hT (n := 1) le_rfl)
    (isExpectedContraction_expectedOp_qLearningOp hErg R hγ) hφ₁ hφ₃ (half_pos h1β0) hφ₂
    (isAffineBoundedMartingaleDiff_zero (linftySeminorm (S × A)) (filtrationShift 𝒢 1) μ
      (saIterate (qLearningOp R γ) (fun _ ↦ α) (trajStepWindow S_seq A_seq 1) 0 Q₀))
    hα.1 hα.2 hcond
  have hfix := saFixedPoint_expectedOp_qLearningOp_eq hErg R hγ
  have hterm2 : φ₃ * saConstC2 (linftySeminorm (S × A)) QStar (effLip 2 0) (effBound 1 0) / φ₂ *
      α * (t_α : ℝ) = 912 * Real.exp 1 * (3 * linftySeminorm (S × A) QStar + 1) ^ 2 *
        (Real.log (Fintype.card (S × A)) / (1 - β₁) ^ 2) * α * (t_α : ℝ) := by
    rw [saConstC2_qLearning_eq]; dsimp only [φ₂, φ₃]; field_simp [h1β0.ne']; ring
  refine ⟨fun k hk ω ↦ ?_, fun k hk ↦ ?_⟩
  · dsimp only [Q]; rw [qLearningIterate_eq_saIterate]; exact (hfix ▸ hbd.1 k hk ω).trans
      (sq_saConstC1_le Q₀ QStar)
  · dsimp only [Q]; simp_rw [qLearningIterate_eq_saIterate]; have hk' := hbd.2 k hk
    rw [hfix] at hk'
    have hpow_nn := pow_nonneg (show 0 ≤ 1 - (1 - β₁) * α / 2 by
      nlinarith [hα.1, hα.2, hβ.1, hβ.2]) (k - t_α)
    rw [show φ₂ * α = (1 - β₁) * α / 2 from by dsimp only [φ₂]; ring, hterm2] at hk'
    exact hk'.trans (add_le_add (c1_pre_post_le Q₀ QStar hpow_nn) le_rfl)

/-- Step-size threshold existence for constant-step asynchronous Q-learning (`\label{thm:Q}`). -/
theorem qLearning_constStep_threshold {P : S → A → S → ℝ} {π_b : Matrix S A ℝ}
    (hErg : IsQLearningErgodic P π_b) (hd : 2 ≤ Fintype.card (S × A)) {𝒢 : Filtration ℕ mΩ}
    {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT : IsMDPTrajectory P π_b 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (Q₀ : EuclideanSpace ℝ (S × A)) :
    let β₁ := qContractionFactor P π_b γ
    let QStar : EuclideanSpace ℝ (S × A) := WithLp.toLp 2 (optimalRewardQValue P R γ)
    ∃ α_bar ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ α ∈ Set.Ioo (0 : ℝ) α_bar,
      let t_α := (stepWindowMatrix P π_b 1).mixingTime
        (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1) α
      let Q := qLearningIterate R γ (fun _ ↦ α) S_seq A_seq Q₀
      α * (t_α : ℝ) ≤ (1 - β₁) ^ 2 / (8208 * Real.exp 1 * Real.log (Fintype.card (S × A))) ∧
      (∀ k ≤ t_α, ∀ ω, (linftySeminorm (S × A) (Q k ω - QStar)) ^ 2 ≤
        (linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀ + 1) ^ 2) ∧
      ∀ k ≥ t_α, ∫ ω, (linftySeminorm (S × A) (Q k ω - QStar)) ^ 2 ∂μ ≤
        3 * (linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀ + 1) ^ 2 *
          (1 - (1 - β₁) * α / 2) ^ (k - t_α) +
        912 * Real.exp 1 * (3 * linftySeminorm (S × A) QStar + 1) ^ 2 *
          (Real.log (Fintype.card (S × A)) / (1 - β₁) ^ 2) * α * (t_α : ℝ) := by
  let _ : Nontrivial (StepWindow S A 1) := nontrivial_stepWindow_one_of_two_le_card hd
  intro β₁ QStar; have hβ := qContractionFactor_mem_Ioo hErg hγ
  have h1β0 : 0 < 1 - β₁ := sub_pos.mpr hβ.2
  obtain ⟨_, _, _, _, hMC, _⟩ := hasGeometricTVMixing_qLearningStepWindow hErg
  have hlog : 0 < Real.log (Fintype.card (S × A)) := Real.log_pos (by exact_mod_cast hd)
  obtain ⟨α_b, hα_b, hth⟩ := hMC.exists_constStep_threshold (half_pos h1β0)
    (show 0 < 456 * Real.exp 1 * Real.log (Fintype.card (S × A)) / (1 - β₁) by positivity)
    (show 0 < effLip 2 0 by rw [effLip_def]; norm_num)
  refine ⟨min α_b (1 / 4), ⟨lt_min hα_b.1 (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩, fun α hα ↦ ?_⟩
  have hα' : α ∈ Set.Ioo 0 (1 / 2) := ⟨hα.1, hα.2.trans_le ((min_le_right _ _).trans (by norm_num))⟩
  have hprod := (hth α ⟨hα.1, hα.2.trans_le (min_le_left _ _)⟩).1
  rw [max_eq_left (hMC.one_le_mixingTime hα'.1 hα'.2), min_phi2_div_phi3_eq hd hβ] at hprod
  exact ⟨hprod, qLearning_constStep_bound hErg hd hT hR hγ Q₀ hα' hprod⟩

/-- Subsingleton fallback (`Fintype.card (S × A) = 1`) for Theorem 3.1 via the $\ell_2$ Moreau
envelope and `sa_constStep_from_lag`. -/
theorem qLearning_constStep_bound_subsingleton {P : S → A → S → ℝ} {π_b : Matrix S A ℝ}
    (hErg : IsQLearningErgodic P π_b) (hcard : Fintype.card (S × A) = 1) {𝒢 : Filtration ℕ mΩ}
    {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT : IsMDPTrajectory P π_b 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (Q₀ : EuclideanSpace ℝ (S × A)) {α : ℝ} (hα : 0 < α)
    (hstep : α ≤ (1 - qContractionFactor P π_b γ) / 2052) :
    let β₁ := qContractionFactor P π_b γ
    let Q := qLearningIterate R γ (fun _ ↦ α) S_seq A_seq Q₀
    let QStar : EuclideanSpace ℝ (S × A) := WithLp.toLp 2 (optimalRewardQValue P R γ)
    (∀ k ≤ 1, ∀ ω, (linftySeminorm (S × A) (Q k ω - QStar)) ^ 2 ≤
      (linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀ + 1) ^ 2) ∧
    ∀ k ≥ 1, ∫ ω, (linftySeminorm (S × A) (Q k ω - QStar)) ^ 2 ∂μ ≤
      (linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀ + 1) ^ 2 *
        (1 - (1 - β₁) * α) ^ (k - 1) +
      228 * (3 * linftySeminorm (S × A) QStar + 1) ^ 2 / (1 - β₁) * α := by
  let _ : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp (by
    have := Fintype.card_prod S A ▸ hcard; nlinarith [Fintype.card_pos (α := A)])
  let _ : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by
    have := Fintype.card_prod S A ▸ hcard; nlinarith [Fintype.card_pos (α := S)])
  let _ : Subsingleton (StepWindow S A 1) :=
    ⟨fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) (funext fun _ ↦ Subsingleton.elim _ _)⟩
  intro β₁ Q QStar; let sa₀ : S × A := Classical.arbitrary (S × A)
  have hl2_eq (x : EuclideanSpace ℝ (S × A)) : l2Seminorm (S × A) x = linftySeminorm (S × A) x :=
    le_antisymm (by rw [l2Seminorm_apply, EuclideanSpace.norm_eq, Fintype.sum_subsingleton _ sa₀,
        Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]; exact abs_ofLp_le_linftySeminorm x sa₀)
      ((linftySeminorm_le_iff (apply_nonneg _ _)).mpr fun i ↦ by
        simpa [Real.norm_eq_abs, l2Seminorm_apply] using PiLp.norm_apply_le x i)
  have hβ := qContractionFactor_mem_Ioo hErg hγ; have h1β0 : 0 < 1 - β₁ := sub_pos.mpr hβ.2
  have h1β1 : 1 - β₁ < 1 := by linarith [hβ.1]
  obtain ⟨_, _, _, _, _, hS, hL, hθ, hℓ, hu, hg, hℓ_le, hu_le, _, hφ₁, hφ₂, hφ₃⟩ :=
    exists_l2_moreau_constants (S × A) hβ
  obtain ⟨_, _, _, _, hMC, _⟩ := hasGeometricTVMixing_qLearningStepWindow hErg
  have hF : IsUniformlyLipschitzBounded (l2Seminorm (S × A)) (qLearningOp R γ) 2 1 := by
    simpa only [isUniformlyLipschitzBounded_iff, hl2_eq] using
      isUniformlyLipschitzBounded_qLearningOp hR hγ
  have hbarF : IsExpectedContraction (l2Seminorm (S × A)) (expectedOp (qLearningOp R γ)
      (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1)) β₁ := by
    simpa only [isExpectedContraction_iff, hl2_eq] using
      isExpectedContraction_expectedOp_qLearningOp hErg R hγ
  have hw := isAffineBoundedMartingaleDiff_zero (l2Seminorm (S × A)) (filtrationShift 𝒢 1) μ
    (saIterate (qLearningOp R γ) (fun _ ↦ α) (trajStepWindow S_seq A_seq 1) 0 Q₀)
  have htv : (stepWindowMatrix P π_b 1).maxTvDist
      (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1) 1 ≤ α :=
    maxTvDist_le_of_forall hα.le fun ν hν ↦ by
      rw [show ν ᵥ* stepWindowMatrix P π_b 1 ^ 1 =
          stepWindowStationary P π_b (qBehaviorStationary P π_b) 1 from by
        ext y
        have h1 := ((isStochasticMatrix_stepWindowMatrix hErg.1 hErg.2.1 1).pow
          1).vecMul_isProbDist hν |>.sum_eq_one
        have h2 := (isProbDist_stepWindowStationary hErg.1 hErg.2.1
          (isProbDist_qBehaviorStationary hErg) 1).sum_eq_one
        rw [Fintype.sum_subsingleton _ y] at h1 h2; linarith, tvDistVec_self]
      exact hα.le
  have hcond : α * ((1 : ℕ) : ℝ) ≤
      min ((1 - β₁) / (228 * (effLip 2 0) ^ 2)) (1 / (4 * effLip 2 0)) := by
    rw [Nat.cast_one, mul_one, effLip_def, min_eq_left (div_le_div₀ (by positivity) (by linarith)
      (by norm_num) (by norm_num : (4 * (2 + 0 + 1) : ℝ) ≤ 228 * (2 + 0 + 1) ^ 2))]; linarith
  have hfix : saFixedPoint (l2Seminorm (S × A)) (expectedOp (qLearningOp R γ)
      (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1)) = QStar :=
    (hbarF.eq_saFixedPoint (fun _ ↦ eq_zero_of_l2Seminorm_eq_zero)
      (expectedOp_qLearningOp_optimalRewardQValue hErg R hγ)).symm
  have hc1 : saConstC1 (l2Seminorm (S × A)) Q₀ QStar (effLip 2 0) (effBound 1 0) ≤
      (linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀ + 1) ^ 2 := by
    simp only [saConstC1_def, hl2_eq]; exact sq_saConstC1_le Q₀ QStar
  refine ⟨fun k hk ω ↦ ?_, fun k hk ↦ ?_⟩
  · dsimp only [Q]; rw [qLearningIterate_eq_saIterate, ← hl2_eq]
    exact (hfix ▸ sq_normC_saIterate_sub_le_saConstC1 hF hw.2.1 hw.2.2.1 hw.2.2.2 (fun _ ↦ hα.le)
      (saFixedPoint (l2Seminorm (S × A)) (expectedOp (qLearningOp R γ)
        (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1)))
      (by simp [effLip_def]; linarith) hk ω).trans hc1
  · dsimp only [Q]; simp_rw [qLearningIterate_eq_saIterate]
    have hk' := sa_constStep_from_lag (fun _ ↦ eq_zero_of_l2Seminorm_eq_zero) hS hθ hL hℓ hu
      hℓ_le hu_le hg hF hMC (isMarkovChain_trajStepWindow hErg.1 hErg.2.1 hT (n := 1) le_rfl)
      hbarF hφ₁.le hφ₃.le h1β0 hφ₂.symm.le hw hα le_rfl htv hcond hk
    rw [hfix, show saConstC2 (l2Seminorm (S × A)) QStar (effLip 2 0) (effBound 1 0) =
        (3 * linftySeminorm (S × A) QStar + 1) ^ 2 by
      simp only [saConstC2_def, effLip_def, effBound_def, hl2_eq]; ring_nf, one_mul,
      Nat.cast_one, mul_one] at hk'
    have hmul := mul_le_mul_of_nonneg_right hc1 (pow_nonneg (show 0 ≤ 1 - (1 - β₁) * α by
      nlinarith) (k - 1))
    simpa only [hl2_eq] using hk'.trans (add_le_add hmul le_rfl)

end ConstStepTheorems
end ConstantStepBounds

/-! ### 4. Theorem B.1: Finite-Sample Diminishing-Step Bounds -/

section DiminishingStepBounds
variable {S A Ω : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
  [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
  [Nonempty S] [Nonempty A] {mΩ : MeasurableSpace Ω}

private lemma qLearning_linearStep_aux {P : S → A → S → ℝ} {π_b : Matrix S A ℝ}
    (hErg : IsQLearningErgodic P π_b) (hd : 2 ≤ Fintype.card (S × A)) {𝒢 : Filtration ℕ mΩ}
    {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT : IsMDPTrajectory P π_b 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (Q₀ : EuclideanSpace ℝ (S × A)) {α₀ : ℝ} (hα₀ : 0 < α₀) :
    let β₁ := qContractionFactor P π_b γ; let φ₂ := (1 - β₁) / 2
    let QStar : EuclideanSpace ℝ (S × A) := WithLp.toLp 2 (optimalRewardQValue P R γ)
    let C₁ := 3 * (linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀ + 1) ^ 2
    let C₂ := 3648 * Real.exp 1 * (3 * linftySeminorm (S × A) QStar + 1) ^ 2
    ∃ h_bar ≥ (1 : ℝ), ∀ h ≥ h_bar, ∃ K₀ ≥ 1,
      let α := polyStepSeq α₀ h 1; let Q := qLearningIterate R γ α S_seq A_seq Q₀
      (∀ k ≤ K₀, ∀ ω, (linftySeminorm (S × A) (Q k ω - QStar)) ^ 2 ≤
        (linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀ + 1) ^ 2) ∧
      (φ₂ * α₀ < 1 → ∀ k ≥ K₀, ∫ ω, (linftySeminorm (S × A) (Q k ω - QStar)) ^ 2 ∂μ ≤
        C₁ * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) ^ (φ₂ * α₀) +
        (α₀ ^ 2 * C₂ * (Real.log (Fintype.card (S × A)) / (1 - β₁)) / (1 - φ₂ * α₀)) *
          (((stepWindowMatrix P π_b 1).mixingTime
            (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1) (α k) : ℝ) /
            ((k : ℝ) + h) ^ (φ₂ * α₀))) ∧
      (φ₂ * α₀ = 1 → ∀ k ≥ K₀, ∫ ω, (linftySeminorm (S × A) (Q k ω - QStar)) ^ 2 ∂μ ≤
        C₁ * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) +
        α₀ ^ 2 * C₂ * (Real.log (Fintype.card (S × A)) / (1 - β₁)) *
          (((stepWindowMatrix P π_b 1).mixingTime
            (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1) (α k) : ℝ) *
            Real.log ((k : ℝ) + h) / ((k : ℝ) + h))) ∧
      (1 < φ₂ * α₀ → φ₂ * α₀ ≤ 2 → ∀ k ≥ K₀,
        ∫ ω, (linftySeminorm (S × A) (Q k ω - QStar)) ^ 2 ∂μ ≤
        C₁ * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) ^ (φ₂ * α₀) +
        (α₀ ^ 2 * C₂ * (Real.log (Fintype.card (S × A)) / (1 - β₁)) / (φ₂ * α₀ - 1)) *
          (((stepWindowMatrix P π_b 1).mixingTime
            (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1) (α k) : ℝ) /
            ((k : ℝ) + h))) := by
  let _ : Nontrivial (StepWindow S A 1) := nontrivial_stepWindow_one_of_two_le_card hd
  intro β₁ φ₂ QStar C₁ C₂; have hβ := qContractionFactor_mem_Ioo hErg hγ
  have h1β0 : 0 < 1 - β₁ := sub_pos.mpr hβ.2
  obtain ⟨_, _, _, _, _, hS, hL, hθ, hℓ, hu, hg, hℓ_le, hu_le, _, hφ₁, _, hφ₂, _, _, hφ₃⟩ :=
    exists_linfty_moreau_constants (S × A) hd hβ
  obtain ⟨_, _, _, _, hMC, _⟩ := hasGeometricTVMixing_qLearningStepWindow hErg
  let φ₃ := 456 * Real.exp 1 * Real.log (Fintype.card (S × A)) / (1 - β₁)
  have hlog : 0 < Real.log (Fintype.card (S × A)) := Real.log_pos (by exact_mod_cast hd)
  have hφ₃p : 0 < φ₃ := by dsimp only [φ₃]; positivity
  have hM : 0 < min (φ₂ / (φ₃ * (effLip 2 0) ^ 2)) (1 / (4 * effLip 2 0)) := by
    have : 0 < effLip 2 0 := by rw [effLip_def]; norm_num
    positivity
  obtain ⟨h_bar, hh_bar, hth⟩ := exists_polyStep_lag_threshold hMC hM hα₀ zero_lt_one le_rfl 0
  refine ⟨h_bar, hh_bar, fun h hh ↦ ?_⟩; have hh1 := le_trans hh_bar hh
  have hh0 := zero_lt_one.trans_le hh1; obtain ⟨hα0_lt, K₀, hK₀, hinit, hpost⟩ := hth h hh
  have hpos := polyStepSeq_pos hα₀ hh0 1; have hanti := polyStepSeq_antitone hα₀.le hh0 zero_le_one
  have ht1 j := hMC.one_le_mixingTime (hpos j) ((hanti (Nat.zero_le j)).trans_lt hα0_lt)
  obtain ⟨hpre, hlt, heq, _, hgt2⟩ := sa_linearStep_from_lag_bound
    (fun _ ↦ eq_zero_of_linftySeminorm_eq_zero) hS hθ hL hℓ hu hℓ_le hu_le hg
    (isUniformlyLipschitzBounded_qLearningOp hR hγ) hMC
    (isMarkovChain_trajStepWindow hErg.1 hErg.2.1 hT (n := 1) le_rfl)
    (isExpectedContraction_expectedOp_qLearningOp hErg R hγ) hφ₁ hφ₃
    (isAffineBoundedMartingaleDiff_zero (linftySeminorm (S × A)) (filtrationShift 𝒢 1) μ
      (saIterate (qLearningOp R γ) (polyStepSeq α₀ h 1) (trajStepWindow S_seq A_seq 1) 0 Q₀))
    (half_pos h1β0) (by linarith) hα₀ hh1
    (fun _ j hij ↦ hMC.mixingTime_antitone_on (hpos j) (hanti hij)) (fun j _ ↦ ht1 j)
    (fun j hj ↦ by have := (hpost j hj).1; omega)
    (fun j _ ↦ hMC.maxTvDist_mixingTime_le (hpos j))
    (fun j hj ↦ by have hp := (hpost j hj).2.1; rwa [Nat.add_zero, max_eq_left (ht1 j)] at hp)
    (hinit.trans (min_le_right _ _)) fun j hj ↦ by
      have hwj := (hpost j hj).2.2; rw [Nat.add_zero, max_eq_left (ht1 j)] at hwj
      exact hwj.trans (min_le_min_right _ (div_le_div_of_nonneg_right
        (by dsimp only [φ₂]; linarith) (by positivity)))
  have hfix := saFixedPoint_expectedOp_qLearningOp_eq hErg R hγ
  have hcoeff : 8 * α₀ ^ 2 * φ₃ * saConstC2 (linftySeminorm (S × A)) QStar (effLip 2 0)
      (effBound 1 0) = α₀ ^ 2 * C₂ * (Real.log (Fintype.card (S × A)) / (1 - β₁)) := by
    rw [saConstC2_qLearning_eq]; dsimp only [φ₃, C₂]; ring
  refine ⟨K₀, hK₀, fun k hk ω ↦ ?_, fun hlt_c k hk ↦ ?_, fun heq_c k hk ↦ ?_,
    fun hgt_c hle2 k hk ↦ ?_⟩
  · rw [qLearningIterate_eq_saIterate]; have h1 := hpre k hk ω; rw [hfix] at h1
    exact h1.trans (sq_saConstC1_le Q₀ QStar)
  · simp_rw [qLearningIterate_eq_saIterate]; have hk' := hlt hlt_c k hk; rw [hfix, hcoeff] at hk'
    exact hk'.trans (add_le_add (c1_pre_post_le Q₀ QStar (Real.rpow_nonneg (by positivity) _))
      le_rfl)
  · simp_rw [qLearningIterate_eq_saIterate]; have hk' := heq heq_c k hk; rw [hfix, hcoeff] at hk'
    exact hk'.trans (add_le_add (c1_pre_post_le Q₀ QStar (by positivity)) le_rfl)
  · simp_rw [qLearningIterate_eq_saIterate]; have hk' := hgt2 hgt_c hle2 k hk
    rw [hfix, hcoeff] at hk'
    exact hk'.trans (add_le_add (c1_pre_post_le Q₀ QStar (Real.rpow_nonneg (by positivity) _))
      le_rfl)

/-- Theorem B.1 (1)(a): linear diminishing steps $\alpha_k = \frac{1}{(1 - \beta_1)(k + h)}$. -/
theorem qLearning_linearStep_lt_one_bound {P : S → A → S → ℝ} {π_b : Matrix S A ℝ}
    (hErg : IsQLearningErgodic P π_b) (hd : 2 ≤ Fintype.card (S × A)) {𝒢 : Filtration ℕ mΩ}
    {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT : IsMDPTrajectory P π_b 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (Q₀ : EuclideanSpace ℝ (S × A)) :
    let β₁ := qContractionFactor P π_b γ
    let QStar : EuclideanSpace ℝ (S × A) := WithLp.toLp 2 (optimalRewardQValue P R γ)
    let cQ1 := 3 * (linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀ + 1) ^ 2
    let cQ2 := 3648 * Real.exp 1 * (3 * linftySeminorm (S × A) QStar + 1) ^ 2
    ∃ h_bar ≥ (1 : ℝ), ∀ h ≥ h_bar, ∃ K₀ ≥ 1, let α := polyStepSeq (1 / (1 - β₁)) h 1;
      let Q := qLearningIterate R γ α S_seq A_seq Q₀
      (∀ k ≤ K₀, ∀ ω, (linftySeminorm (S × A) (Q k ω - QStar)) ^ 2 ≤
        (linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀ + 1) ^ 2) ∧
      ∀ k ≥ K₀, ∫ ω, (linftySeminorm (S × A) (Q k ω - QStar)) ^ 2 ∂μ ≤
        cQ1 * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) ^ (1 / 2 : ℝ) +
        2 * cQ2 * (Real.log (Fintype.card (S × A)) / (1 - β₁) ^ 3) *
          (((stepWindowMatrix P π_b 1).mixingTime
            (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1) (α k) : ℝ) /
            ((k : ℝ) + h)) := by
  let _ : Nontrivial (StepWindow S A 1) := nontrivial_stepWindow_one_of_two_le_card hd
  intro β₁ QStar cQ1 cQ2
  have hβ := qContractionFactor_mem_Ioo hErg hγ
  have h1β0 : 0 < 1 - β₁ := sub_pos.mpr hβ.2
  have hα₀ : 0 < 1 / (1 - β₁) := one_div_pos.mpr h1β0
  obtain ⟨_, _, θ, ℓ_cs, u_cs, hS, hL, hθ, hℓ, hu, hg, hℓ_le, hu_le, _, hφ₁, _, _, hgap, _,
      hφ₃_le⟩ := exists_linfty_moreau_constants (S × A) hd hβ
  obtain ⟨C₁, hC₁, σ₁, ⟨hσ₀, hσ₁⟩, hMC, _⟩ := hasGeometricTVMixing_qLearningStepWindow hErg
  let α₀ := 1 / (1 - β₁); let φ₂ := (7 / 20 : ℝ) * (1 - β₁); let ψ₂ := (3 / 4 : ℝ) * (1 - β₁)
  let φ₃ := 456 * Real.exp 1 * Real.log (Fintype.card (S × A)) / (1 - β₁)
  have hlog : 0 < Real.log (Fintype.card (S × A)) := Real.log_pos (by exact_mod_cast hd)
  have hφ₃p : 0 < φ₃ := by dsimp only [φ₃]; positivity
  have hM : 0 < min (φ₂ / (φ₃ * (effLip 2 0) ^ 2)) (1 / (4 * effLip 2 0)) := by
    have : 0 < effLip 2 0 := by rw [effLip_def]; norm_num
    positivity
  obtain ⟨h_b, hh_b, hth⟩ := exists_polyStep_lag_threshold hMC hM hα₀ zero_lt_one le_rfl 0
  let C := max 1 C₁ / σ₁
  have hC0 : 0 < C := div_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 C₁)) hσ₀
  have hlogσ : 0 < Real.log (1 / σ₁) := Real.log_pos (one_lt_one_div hσ₀ hσ₁)
  let A_log : ℝ := 1 / Real.log (1 / σ₁)
  let B_log : ℝ := max 0 ((Real.log (1 / α₀) + Real.log (C / σ₁)) / Real.log (1 / σ₁))
  let Cvar : ℝ := 8 * α₀ ^ 2 * φ₃ *
    saConstC2 (linftySeminorm (S × A)) QStar (effLip 2 0) (effBound 1 0) / (1 - 3 / 4)
  have hA_log : 0 ≤ A_log := by positivity
  have hB_log : 0 ≤ B_log := le_max_left _ _
  have hCvar : 0 ≤ Cvar := by dsimp only [Cvar]; rw [saConstC2_def]; positivity
  let M_const : ℝ := Cvar * (4 * A_log + B_log)
  have hM_const : 0 ≤ M_const := by positivity
  refine ⟨max h_b ((3 / 8 * M_const) ^ 2 + 1), hh_b.trans (le_max_left _ _), fun h hh ↦ ?_⟩
  have hh_b_le : h_b ≤ h := (le_max_left _ _).trans hh
  have hh_sq : (3 / 8 * M_const) ^ 2 ≤ h := by
    linarith [(le_max_right h_b ((3 / 8 * M_const) ^ 2 + 1)).trans hh]
  have hh1 : 1 ≤ h := hh_b.trans hh_b_le
  have hh0 : 0 < h := zero_lt_one.trans_le hh1
  obtain ⟨hα0_lt, K₀, hK₀, hinit, hpost⟩ := hth h hh_b_le
  have hpos := polyStepSeq_pos hα₀ hh0 1
  have hanti := polyStepSeq_antitone hα₀.le hh0 zero_le_one
  have ht1 j := hMC.one_le_mixingTime (hpos j) ((hanti (Nat.zero_le j)).trans_lt hα0_lt)
  have hψ₂_pos : 0 < ψ₂ := by dsimp only [ψ₂]; positivity
  have hψ₂_lt : ψ₂ < 2 * moreauPhi2 β₁ θ ℓ_cs u_cs := by dsimp only [ψ₂]; linarith
  obtain ⟨hpre, hlt, _⟩ := sa_linearStep_from_lag_bound
    (fun _ ↦ eq_zero_of_linftySeminorm_eq_zero) hS hθ hL hℓ hu hℓ_le hu_le hg
    (isUniformlyLipschitzBounded_qLearningOp hR hγ) hMC
    (isMarkovChain_trajStepWindow hErg.1 hErg.2.1 hT (n := 1) le_rfl)
    (isExpectedContraction_expectedOp_qLearningOp hErg R hγ) hφ₁ hφ₃_le
    (isAffineBoundedMartingaleDiff_zero (linftySeminorm (S × A)) (filtrationShift 𝒢 1) μ
      (saIterate (qLearningOp R γ) (polyStepSeq α₀ h 1) (trajStepWindow S_seq A_seq 1) 0 Q₀))
    hψ₂_pos hψ₂_lt hα₀ hh1
    (fun _ j hij ↦ hMC.mixingTime_antitone_on (hpos j) (hanti hij)) (fun j _ ↦ ht1 j)
    (fun j hj ↦ by have := (hpost j hj).1; omega)
    (fun j _ ↦ hMC.maxTvDist_mixingTime_le (hpos j))
    (fun j hj ↦ by have hp := (hpost j hj).2.1; rwa [Nat.add_zero, max_eq_left (ht1 j)] at hp)
    (hinit.trans (min_le_right _ _)) fun j hj ↦ by
      have hwj := (hpost j hj).2.2; rw [Nat.add_zero, max_eq_left (ht1 j)] at hwj
      exact hwj.trans (min_le_min_right _ (div_le_div_of_nonneg_right
        (by dsimp only [φ₂, ψ₂]; linarith) (by positivity)))
  have hfix := saFixedPoint_expectedOp_qLearningOp_eq hErg R hγ
  have hprod : ψ₂ * α₀ = 3 / 4 := by dsimp only [ψ₂, α₀]; field_simp [h1β0.ne']
  refine ⟨K₀, hK₀, fun k hk ω ↦ ?_, fun k hk ↦ ?_⟩
  · rw [qLearningIterate_eq_saIterate]; have h1 := hpre k hk ω; rw [hfix] at h1
    exact h1.trans (sq_saConstC1_le Q₀ QStar)
  · simp_rw [qLearningIterate_eq_saIterate]
    have hk' := hlt (by rw [hprod]; norm_num) k hk
    rw [hfix, hprod] at hk'
    set x := (k : ℝ) + h
    set r := ((K₀ : ℝ) + h) / x
    have hx1 : 1 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hx0 : 0 < x := by positivity
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 := div_le_one_of_le₀ (by dsimp only [x]; gcongr) hx0.le
    have hbias : 3 * saConstC1 (linftySeminorm (S × A)) Q₀ QStar (effLip 2 0) (effBound 1 0) *
        r ^ (3 / 4 : ℝ) ≤
        3 * saConstC1 (linftySeminorm (S × A)) Q₀ QStar (effLip 2 0) (effBound 1 0) *
          r ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by norm_num))
        (by rw [saConstC1_def]; positivity)
    have htk_log : ((stepWindowMatrix P π_b 1).mixingTime
        (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1) (polyStepSeq α₀ h 1 k) : ℝ) ≤
        A_log * Real.log x + B_log := by
      refine (hMC.mixingTime_le_max_log (hpos k)).trans ?_
      have hαk : polyStepSeq (1 / (1 - β₁)) h 1 k = α₀ / x := by
        simp [polyStepSeq_apply, α₀, x]
      rw [hαk, one_div_div, div_eq_mul_one_div x α₀,
        Real.log_mul hx0.ne' (one_div_pos.mpr hα₀).ne']
      have hsub : (Real.log x + Real.log (1 / α₀) + Real.log (max 1 C₁ / σ₁ / σ₁)) /
          Real.log (1 / σ₁) =
          A_log * Real.log x + (Real.log (1 / α₀) + Real.log (C / σ₁)) / Real.log (1 / σ₁) := by
        dsimp only [A_log, C]; ring
      rw [hsub]
      exact max_le (add_nonneg (mul_nonneg hA_log (Real.log_nonneg hx1)) hB_log)
        (add_le_add le_rfl (le_max_right 0 _))
    have hqx : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have hlog_x : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hqx
      rw [Real.log_rpow hx0] at h1
      linarith only [h1]
    have h1_le : 1 ≤ x ^ (1 / 4 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have htk_pow : ((stepWindowMatrix P π_b 1).mixingTime
        (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1) (polyStepSeq α₀ h 1 k) : ℝ) ≤
        (4 * A_log + B_log) * x ^ (1 / 4 : ℝ) := by
      have h1 : A_log * Real.log x ≤ A_log * (4 * x ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_x hA_log
      have h2 : B_log * 1 ≤ B_log * x ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left h1_le hB_log
      linarith only [htk_log, h1, h2]
    have hM_le : M_const ≤ (8 / 3 : ℝ) * ((K₀ : ℝ) + h) ^ (1 / 2 : ℝ) := by
      have hM_sq : (3 / 8 * M_const) ^ 2 ≤ (K₀ : ℝ) + h := by
        have hK0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg K₀
        linarith only [hh_sq, hK0]
      have hsq : 3 / 8 * M_const ≤ ((K₀ : ℝ) + h) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (show 0 ≤ 3 / 8 * M_const by positivity)]
        exact Real.sqrt_le_sqrt hM_sq
      linarith only [hsq]
    have hx_split : x ^ (3 / 4 : ℝ) = x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    have hvar : Cvar * (((stepWindowMatrix P π_b 1).mixingTime
        (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1) (polyStepSeq α₀ h 1 k) : ℝ) /
        x ^ (3 / 4 : ℝ)) ≤ (8 / 3 : ℝ) * r ^ (1 / 2 : ℝ) := by
      calc Cvar * (((stepWindowMatrix P π_b 1).mixingTime
            (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1)
            (polyStepSeq α₀ h 1 k) : ℝ) / x ^ (3 / 4 : ℝ))
          ≤ Cvar * (((4 * A_log + B_log) * x ^ (1 / 4 : ℝ)) / x ^ (3 / 4 : ℝ)) := by gcongr
        _ = M_const * x ^ (1 / 4 : ℝ) / x ^ (3 / 4 : ℝ) := by dsimp only [M_const]; ring
        _ ≤ ((8 / 3 : ℝ) * ((K₀ : ℝ) + h) ^ (1 / 2 : ℝ)) * x ^ (1 / 4 : ℝ) / x ^ (3 / 4 : ℝ) := by
            gcongr
        _ = (8 / 3 : ℝ) * r ^ (1 / 2 : ℝ) := by
            rw [hx_split, show ((8 / 3 : ℝ) * ((K₀ : ℝ) + h) ^ (1 / 2 : ℝ)) * x ^ (1 / 4 : ℝ) /
                (x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ)) =
                (8 / 3 : ℝ) * (((K₀ : ℝ) + h) ^ (1 / 2 : ℝ) / x ^ (1 / 2 : ℝ)) by
              field_simp [hqx.ne'],
              ← Real.div_rpow (by positivity) hx0.le]
    have hslack : 3 * saConstC1 (linftySeminorm (S × A)) Q₀ QStar (effLip 2 0) (effBound 1 0) +
        8 / 3 ≤ cQ1 := by
      rw [saConstC1_def, effLip_def, effBound_def]; dsimp only [cQ1]
      have hdiff : 3 * (linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀ + 1) ^ 2 -
          (3 * (linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀ +
            (1 + 0) / (2 + 0 + 1)) ^ 2 + 8 / 3) =
          4 * (linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀) := by ring
      have ha := apply_nonneg (linftySeminorm (S × A)) (Q₀ - QStar)
      have hb := apply_nonneg (linftySeminorm (S × A)) Q₀
      linarith only [hdiff, ha, hb]
    have hcomb : 3 * saConstC1 (linftySeminorm (S × A)) Q₀ QStar (effLip 2 0) (effBound 1 0) *
        r ^ (1 / 2 : ℝ) + (8 / 3 : ℝ) * r ^ (1 / 2 : ℝ) ≤ cQ1 * r ^ (1 / 2 : ℝ) :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hslack (Real.rpow_nonneg hr0.le _))
    have hpos_tail : 0 ≤ 2 * cQ2 * (Real.log (Fintype.card (S × A)) / (1 - β₁) ^ 3) *
        (((stepWindowMatrix P π_b 1).mixingTime
          (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1)
          (polyStepSeq α₀ h 1 k) : ℝ) / x) := by
      have hcQ2 : 0 ≤ cQ2 := by dsimp only [cQ2]; positivity
      positivity
    have hk_bd : 3 * saConstC1 (linftySeminorm (S × A)) Q₀ QStar (effLip 2 0) (effBound 1 0) *
        r ^ (3 / 4 : ℝ) +
        Cvar * (((stepWindowMatrix P π_b 1).mixingTime
          (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1)
          (polyStepSeq α₀ h 1 k) : ℝ) / x ^ (3 / 4 : ℝ)) ≤
        cQ1 * r ^ (1 / 2 : ℝ) +
        2 * cQ2 * (Real.log (Fintype.card (S × A)) / (1 - β₁) ^ 3) *
          (((stepWindowMatrix P π_b 1).mixingTime
            (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1)
            (polyStepSeq α₀ h 1 k) : ℝ) / x) := by
      linarith only [hbias, hvar, hcomb, hpos_tail]
    exact hk'.trans hk_bd

/-- Theorem B.1 (1)(b): linear diminishing steps $\alpha_k = \frac{2}{(1 - \beta_1)(k + h)}$. -/
theorem qLearning_linearStep_eq_one_bound {P : S → A → S → ℝ} {π_b : Matrix S A ℝ}
    (hErg : IsQLearningErgodic P π_b) (hd : 2 ≤ Fintype.card (S × A)) {𝒢 : Filtration ℕ mΩ}
    {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT : IsMDPTrajectory P π_b 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (Q₀ : EuclideanSpace ℝ (S × A)) :
    let β₁ := qContractionFactor P π_b γ
    let QStar : EuclideanSpace ℝ (S × A) := WithLp.toLp 2 (optimalRewardQValue P R γ)
    let cQ1 := 3 * (linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀ + 1) ^ 2
    let cQ2 := 3648 * Real.exp 1 * (3 * linftySeminorm (S × A) QStar + 1) ^ 2
    ∃ h_bar ≥ (1 : ℝ), ∀ h ≥ h_bar, ∃ K₀ ≥ 1, let α := polyStepSeq (2 / (1 - β₁)) h 1;
      let Q := qLearningIterate R γ α S_seq A_seq Q₀
      (∀ k ≤ K₀, ∀ ω, (linftySeminorm (S × A) (Q k ω - QStar)) ^ 2 ≤
        (linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀ + 1) ^ 2) ∧
      ∀ k ≥ K₀, ∫ ω, (linftySeminorm (S × A) (Q k ω - QStar)) ^ 2 ∂μ ≤
        cQ1 * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) +
        4 * cQ2 * (Real.log (Fintype.card (S × A)) / (1 - β₁) ^ 3) *
          (((stepWindowMatrix P π_b 1).mixingTime
            (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1) (α k) : ℝ) *
            Real.log ((k : ℝ) + h) / ((k : ℝ) + h)) := by
  intro β₁ QStar cQ1 cQ2; dsimp only [β₁, QStar, cQ1, cQ2]
  have h1β0 : 0 < 1 - qContractionFactor P π_b γ :=
    sub_pos.mpr (qContractionFactor_mem_Ioo hErg hγ).2
  obtain ⟨h_bar, hh_bar, haux⟩ :=
    qLearning_linearStep_aux hErg hd hT hR hγ Q₀ (div_pos two_pos h1β0)
  refine ⟨h_bar, hh_bar, fun h hh ↦ ?_⟩; obtain ⟨K₀, hK₀, hpre, _, heq, _⟩ := haux h hh
  have heq_c : (1 - qContractionFactor P π_b γ) / 2 *
      (2 / (1 - qContractionFactor P π_b γ)) = 1 := by field_simp [h1β0.ne']
  refine ⟨K₀, hK₀, hpre, fun k hk ↦ (heq heq_c k hk).trans_eq ?_⟩
  have hkh : (k : ℝ) + h ≠ 0 := by linarith [hh_bar.trans hh, Nat.cast_nonneg (α := ℝ) k]
  field_simp [h1β0.ne', hkh]; ring

/-- Theorem B.1 (1)(c): linear diminishing steps $\alpha_k = \frac{4}{(1 - \beta_1)(k + h)}$. -/
theorem qLearning_linearStep_gt_one_bound {P : S → A → S → ℝ} {π_b : Matrix S A ℝ}
    (hErg : IsQLearningErgodic P π_b) (hd : 2 ≤ Fintype.card (S × A)) {𝒢 : Filtration ℕ mΩ}
    {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT : IsMDPTrajectory P π_b 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (Q₀ : EuclideanSpace ℝ (S × A)) :
    let β₁ := qContractionFactor P π_b γ
    let QStar : EuclideanSpace ℝ (S × A) := WithLp.toLp 2 (optimalRewardQValue P R γ)
    let cQ1 := 3 * (linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀ + 1) ^ 2
    let cQ2 := 3648 * Real.exp 1 * (3 * linftySeminorm (S × A) QStar + 1) ^ 2
    ∃ h_bar ≥ (1 : ℝ), ∀ h ≥ h_bar, ∃ K₀ ≥ 1, let α := polyStepSeq (4 / (1 - β₁)) h 1;
      let Q := qLearningIterate R γ α S_seq A_seq Q₀
      (∀ k ≤ K₀, ∀ ω, (linftySeminorm (S × A) (Q k ω - QStar)) ^ 2 ≤
        (linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀ + 1) ^ 2) ∧
      ∀ k ≥ K₀, ∫ ω, (linftySeminorm (S × A) (Q k ω - QStar)) ^ 2 ∂μ ≤
        cQ1 * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) ^ 2 +
        16 * cQ2 * (Real.log (Fintype.card (S × A)) / (1 - β₁) ^ 3) *
          (((stepWindowMatrix P π_b 1).mixingTime
            (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1) (α k) : ℝ) /
            ((k : ℝ) + h)) := by
  intro β₁ QStar cQ1 cQ2; dsimp only [β₁, QStar, cQ1, cQ2]
  have h1β0 : 0 < 1 - qContractionFactor P π_b γ :=
    sub_pos.mpr (qContractionFactor_mem_Ioo hErg hγ).2
  obtain ⟨h_bar, hh_bar, haux⟩ :=
    qLearning_linearStep_aux hErg hd hT hR hγ Q₀ (div_pos (by norm_num : (0 : ℝ) < 4) h1β0)
  refine ⟨h_bar, hh_bar, fun h hh ↦ ?_⟩; obtain ⟨K₀, hK₀, hpre, _, _, hgt2⟩ := haux h hh
  have hprod : (1 - qContractionFactor P π_b γ) / 2 *
      (4 / (1 - qContractionFactor P π_b γ)) = 2 := by field_simp [h1β0.ne']; norm_num
  refine ⟨K₀, hK₀, hpre, fun k hk ↦ (hgt2 (by linarith) (by linarith) k hk).trans_eq ?_⟩
  have hkh : (k : ℝ) + h ≠ 0 := by linarith [hh_bar.trans hh, Nat.cast_nonneg (α := ℝ) k]
  rw [hprod, Real.rpow_two]; field_simp [h1β0.ne', hkh]; ring

/-- Theorem B.1 (2): polynomial diminishing steps $\alpha_k = \frac{\alpha}{(k + h)^\xi}$ for
$\xi \in (0, 1)$ and $\alpha > 0$. -/
theorem qLearning_polyStep_bound {P : S → A → S → ℝ} {π_b : Matrix S A ℝ}
    (hErg : IsQLearningErgodic P π_b) (hd : 2 ≤ Fintype.card (S × A)) {𝒢 : Filtration ℕ mΩ}
    {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT : IsMDPTrajectory P π_b 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (Q₀ : EuclideanSpace ℝ (S × A)) {α₀ ξ : ℝ} (hα₀ : 0 < α₀) (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    let β₁ := qContractionFactor P π_b γ
    let QStar : EuclideanSpace ℝ (S × A) := WithLp.toLp 2 (optimalRewardQValue P R γ)
    let cQ1 := 3 * (linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀ + 1) ^ 2
    let cQ2 := 3648 * Real.exp 1 * (3 * linftySeminorm (S × A) QStar + 1) ^ 2
    ∃ h_bar ≥ (4 * ξ / ((1 - β₁) * α₀)) ^ (1 / (1 - ξ)), ∀ h ≥ h_bar, ∃ K₀ ≥ 1,
      let α := polyStepSeq α₀ h ξ; let Q := qLearningIterate R γ α S_seq A_seq Q₀
      (∀ k ≤ K₀, ∀ ω, (linftySeminorm (S × A) (Q k ω - QStar)) ^ 2 ≤
        (linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀ + 1) ^ 2) ∧
      ∀ k ≥ K₀, ∫ ω, (linftySeminorm (S × A) (Q k ω - QStar)) ^ 2 ∂μ ≤
        cQ1 * Real.exp (-((1 - β₁) * α₀ / (2 * (1 - ξ))) *
          (((k : ℝ) + h) ^ (1 - ξ) - ((K₀ : ℝ) + h) ^ (1 - ξ))) +
        cQ2 * α₀ * (Real.log (Fintype.card (S × A)) / (1 - β₁) ^ 2) *
          (((stepWindowMatrix P π_b 1).mixingTime
            (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1) (α k) : ℝ) /
            ((k : ℝ) + h) ^ ξ) := by
  let _ : Nontrivial (StepWindow S A 1) := nontrivial_stepWindow_one_of_two_le_card hd
  intro β₁ QStar cQ1 cQ2; have hβ := qContractionFactor_mem_Ioo hErg hγ
  have h1β0 : 0 < 1 - β₁ := sub_pos.mpr hβ.2
  obtain ⟨_, _, _, _, _, hS, hL, hθ, hℓ, hu, hg, hℓ_le, hu_le, _, hφ₁, _, hφ₂, _, _, hφ₃⟩ :=
    exists_linfty_moreau_constants (S × A) hd hβ
  obtain ⟨_, _, _, _, hMC, _⟩ := hasGeometricTVMixing_qLearningStepWindow hErg
  let φ₂ := (1 - β₁) / 2; let φ₃ := 456 * Real.exp 1 * Real.log (Fintype.card (S × A)) / (1 - β₁)
  obtain ⟨h_bar, hh_bar, hpol⟩ := sa_convergence_polyStep
    (fun _ ↦ eq_zero_of_linftySeminorm_eq_zero) hS hθ hL hℓ hu hℓ_le hu_le hg
    (isUniformlyLipschitzBounded_qLearningOp hR hγ) hMC
    (isMarkovChain_trajStepWindow hErg.1 hErg.2.1 hT (n := 1) le_rfl)
    (isExpectedContraction_expectedOp_qLearningOp hErg R hγ) hφ₁ hφ₃ (half_pos h1β0) hφ₂ le_rfl
    hα₀ hξ
  have hh_eq : (2 * ξ / (φ₂ * α₀)) ^ (1 / (1 - ξ)) = (4 * ξ / ((1 - β₁) * α₀)) ^ (1 / (1 - ξ))
      := by dsimp only [φ₂]; congr 1; field_simp [h1β0.ne', hα₀.ne']; ring
  refine ⟨h_bar, hh_eq ▸ hh_bar, fun h hh ↦ ?_⟩; obtain ⟨K₀, hK₀, himpl⟩ := hpol h hh
  obtain ⟨hpre, hpost⟩ := himpl (isAffineBoundedMartingaleDiff_zero (linftySeminorm (S × A))
    (filtrationShift 𝒢 1) μ (saIterate (qLearningOp R γ) (polyStepSeq α₀ h ξ)
      (trajStepWindow S_seq A_seq 1) 0 Q₀))
  have hfix := saFixedPoint_expectedOp_qLearningOp_eq hErg R hγ
  refine ⟨K₀, hK₀, fun k hk ω ↦ ?_, fun k hk ↦ ?_⟩
  · rw [qLearningIterate_eq_saIterate]; have h1 := hpre k hk ω; rw [hfix] at h1
    exact h1.trans (sq_saConstC1_le Q₀ QStar)
  · simp_rw [qLearningIterate_eq_saIterate]; have hk' := hpost k hk; rw [hfix] at hk'
    have hexp_eq : φ₂ * α₀ / (1 - ξ) = (1 - β₁) * α₀ / (2 * (1 - ξ)) := by
      dsimp only [φ₂]; field_simp [sub_ne_zero.mpr hξ.2.ne']
    have hcoeff : 4 * φ₃ * saConstC2 (linftySeminorm (S × A)) QStar (effLip 2 0) (effBound 1 0) *
        α₀ / φ₂ = cQ2 * α₀ * (Real.log (Fintype.card (S × A)) / (1 - β₁) ^ 2) := by
      rw [saConstC2_qLearning_eq]; dsimp only [φ₂, φ₃, cQ2]; field_simp [h1β0.ne']; ring
    rw [hexp_eq, hcoeff] at hk'; dsimp only [cQ1]
    exact hk'.trans (add_le_add (c1_pre_post_le Q₀ QStar (Real.exp_pos _).le) le_rfl)

end DiminishingStepBounds

/-! ### 5. Corollary 3.1.1: Sample Complexity -/

section SampleComplexity

/-- Explicit polylogarithmic multiplier in Corollary 3.1.1 (`\label{co:Q}`), depending only on
`(C₁, σ₁, |S||A|, ‖Q₀‖_∞, log(1/(1-γ)), log(1/N_min))`. -/
noncomputable def qLearningSampleConst (C₁ σ₁ : ℝ) (d : ℕ)
    (q₀Norm logInvOneSubGamma logInvNMin : ℝ) : ℝ :=
  let L := max 1 ((1 + Real.log (max 1 C₁ / σ₁ ^ 2)) / Real.log (1 / σ₁))
  let Uτ := 43776 * Real.exp 1 * Real.log (d : ℝ)
  let logT := Real.log (16 * L * (Uτ + 1)) + 4 * logInvOneSubGamma + 2 * logInvNMin + 4
  let logZ := Real.log (6 * (2 * q₀Norm + 2) ^ 2 + 2) + 2 * logInvOneSubGamma + 2
  128 * L * logT * logZ * (87552 * Real.exp 1 * Real.log (d : ℝ)) + 8

/-- Unfolding formula for `qLearningSampleConst`. -/
theorem qLearningSampleConst_def (C₁ σ₁ : ℝ) (d : ℕ) (q₀Norm logInvOneSubGamma logInvNMin : ℝ) :
    qLearningSampleConst C₁ σ₁ d q₀Norm logInvOneSubGamma logInvNMin =
      let L := max 1 ((1 + Real.log (max 1 C₁ / σ₁ ^ 2)) / Real.log (1 / σ₁))
      let Uτ := 43776 * Real.exp 1 * Real.log (d : ℝ)
      let logT := Real.log (16 * L * (Uτ + 1)) + 4 * logInvOneSubGamma + 2 * logInvNMin + 4
      let logZ := Real.log (6 * (2 * q₀Norm + 2) ^ 2 + 2) + 2 * logInvOneSubGamma + 2
      128 * L * logT * logZ * (87552 * Real.exp 1 * Real.log (d : ℝ)) + 8 := rfl

/-- Strict positivity of `qLearningSampleConst` in the valid MDP mixing regime. -/
theorem qLearningSampleConst_pos (C₁ σ₁ : ℝ) {d : ℕ} (hd : 2 ≤ d) (q₀Norm : ℝ)
    {logInvOneSubGamma logInvNMin : ℝ} (hg : 0 ≤ logInvOneSubGamma) (hn : 0 ≤ logInvNMin) :
    0 < qLearningSampleConst C₁ σ₁ d q₀Norm logInvOneSubGamma logInvNMin := by
  rw [qLearningSampleConst_def]
  have hlogd : (0 : ℝ) < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast hd)
  have hL : (1 : ℝ) ≤ max 1 ((1 + Real.log (max 1 C₁ / σ₁ ^ 2)) / Real.log (1 / σ₁)) :=
    le_max_left _ _
  have hUτ : 0 < 43776 * Real.exp 1 * Real.log (d : ℝ) := by positivity
  have hlT : 0 < Real.log (16 * max 1 ((1 + Real.log (max 1 C₁ / σ₁ ^ 2)) / Real.log (1 / σ₁)) *
      (43776 * Real.exp 1 * Real.log (d : ℝ) + 1)) := Real.log_pos (by nlinarith)
  have hlZ : 0 < Real.log (6 * (2 * q₀Norm + 2) ^ 2 + 2) :=
    Real.log_pos (by nlinarith [sq_nonneg (2 * q₀Norm + 2)])
  positivity

private lemma linftySeminorm_optimalRewardQValue_le {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    linftySeminorm (S × A) (WithLp.toLp 2 (optimalRewardQValue P R γ)) ≤ 1 / (1 - γ) := by
  have hden : 0 < 1 - γ := sub_pos.mpr hγ.2; rw [linftySeminorm_le_iff (by positivity)]
  intro sa; rw [WithLp.ofLp_toLp, abs_of_nonneg (optimalRewardQValue_nonneg hP (fun s a ↦
    (hR s a).1) hγ.1.le hγ.2 sa)]
  exact optimalRewardQValue_le_inv_one_sub hP (fun s a ↦ (hR s a).2) hγ.1.le hγ.2 sa

private lemma qLearning_integrable_linfty_err {S A Ω : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [Nonempty A] {mΩ : MeasurableSpace Ω}
    {P : S → A → S → ℝ} {π_b : Matrix S A ℝ} (hErg : IsQLearningErgodic P π_b)
    {𝒢 : Filtration ℕ mΩ} {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hT : IsMDPTrajectory P π_b 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (Q₀ : EuclideanSpace ℝ (S × A)) (α : ℝ) (k : ℕ) :
    let QStar : EuclideanSpace ℝ (S × A) := WithLp.toLp 2 (optimalRewardQValue P R γ)
    let f : Ω → ℝ := fun ω ↦
      linftySeminorm (S × A) (qLearningIterate R γ (fun _ ↦ α) S_seq A_seq Q₀ k ω - QStar)
    Integrable f μ ∧ Integrable (fun ω ↦ (f ω) ^ 2) μ := by
  intro QStar f; have hChain := isMarkovChain_trajStepWindow hErg.1 hErg.2.1 hT (n := 1) le_rfl
  have hF := isUniformlyLipschitzBounded_qLearningOp hR hγ
  have hw := isAffineBoundedMartingaleDiff_zero (linftySeminorm (S × A)) (filtrationShift 𝒢 1) μ
    (saIterate (qLearningOp R γ) (fun _ ↦ α) (trajStepWindow S_seq A_seq 1) 0 Q₀)
  have hQeq ω := qLearningIterate_eq_saIterate R γ (fun _ ↦ α) S_seq A_seq Q₀ k ω
  obtain ⟨M, _, hM⟩ := hF.exists_seminorm_saIterate_le (fun _ ↦ α) (trajStepWindow S_seq A_seq 1)
    hw.2.1 hw.2.2.1 hw.2.2.2 k
  have hsm : StronglyMeasurable (fun ω ↦ qLearningIterate R γ (fun _ ↦ α) S_seq A_seq Q₀ k ω -
      QStar) := by
    simp_rw [hQeq]; exact ((hF.stronglyMeasurable_saIterate
      (fun _ ↦ eq_zero_of_linftySeminorm_eq_zero) (fun _ ↦ α) hChain.adapted
      hw.1.stronglyMeasurable_succ Q₀ k).mono ((filtrationShift 𝒢 1).le k)).sub
      stronglyMeasurable_const
  have hc : Continuous (linftySeminorm (S × A)) := (LipschitzWith.of_dist_le_mul (K := 1)
    fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
      have ha := map_add_le_add (linftySeminorm (S × A)) (x - y) y
      have hb := map_add_le_add (linftySeminorm (S × A)) (y - x) x
      rw [sub_add_cancel] at ha hb; rw [map_sub_rev] at hb
      have hxy : linftySeminorm (S × A) (x - y) ≤ ‖x - y‖ :=
        (linftySeminorm_le_iff (norm_nonneg _)).mpr fun i ↦ by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
      exact ⟨by linarith, by linarith⟩).continuous
  have hf_bdd ω : f ω ≤ M + linftySeminorm (S × A) QStar := by
    dsimp only [f]; rw [hQeq ω]
    exact (map_sub_le_add (linftySeminorm (S × A)) _ _).trans (add_le_add (hM ω) le_rfl)
  exact ⟨Integrable.of_bound (hc.comp_stronglyMeasurable hsm).aestronglyMeasurable _
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (apply_nonneg _ _)]; exact hf_bdd ω),
    Integrable.of_bound ((hc.pow 2).comp_stronglyMeasurable hsm).aestronglyMeasurable _
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (apply_nonneg _ _) (hf_bdd ω) 2)⟩

private lemma mixingTime_stepWindow_le_L {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    [DecidableEq A] [Nonempty S] [Nonempty A] {P : S → A → S → ℝ} {π_b : Matrix S A ℝ}
    (hErg : IsQLearningErgodic P π_b) {C₁ σ₁ : ℝ} (hσ₁ : σ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ k : ℕ, (mdpPolicyTransitionMatrix P π_b).maxTvDist
      (qBehaviorStationary P π_b) k ≤ C₁ * σ₁ ^ k) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ((stepWindowMatrix P π_b 1).mixingTime
      (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1) α : ℝ) ≤
      max 1 ((1 + Real.log (max 1 C₁ / σ₁ ^ 2)) / Real.log (1 / σ₁)) *
        (Real.log (1 / α) + 1) := by
  have hbd := (hasGeometricTVMixing_stepWindowMatrix_of_mixing hErg hσ₁.1 hσ₁.2
    hmix).mixingTime_le_max_log hα.1
  have hlogσ : 0 < Real.log (1 / σ₁) := Real.log_pos (one_lt_one_div hσ₁.1 hσ₁.2)
  have hlogα : 0 ≤ Real.log (1 / α) := Real.log_nonneg (one_le_one_div hα.1 (by linarith [hα.2]))
  have hlogC : 0 ≤ Real.log (max 1 C₁ / σ₁ ^ 2) := Real.log_nonneg
    ((one_le_div (pow_pos hσ₁.1 2)).mpr ((pow_le_one₀ hσ₁.1.le hσ₁.2.le).trans (le_max_left 1 C₁)))
  rw [show max 1 C₁ / σ₁ / σ₁ = max 1 C₁ / σ₁ ^ 2 by rw [div_div, sq]] at hbd
  set a := Real.log (1 / α); set b := Real.log (max 1 C₁ / σ₁ ^ 2)
  have h1 : (a + b) / Real.log (1 / σ₁) ≤ (1 + b) / Real.log (1 / σ₁) * (a + 1) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hlogα hlogC]) hlogσ.le
  exact hbd.trans (max_le (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (by linarith))
    (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))))

section SampleComplexityTheorems
variable {S A Ω : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
  [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
  [Nonempty S] [Nonempty A] {mΩ : MeasurableSpace Ω}

private lemma qLearning_sampleComplexity_core {P : S → A → S → ℝ} {π_b : Matrix S A ℝ}
    (hErg : IsQLearningErgodic P π_b) (hd : 2 ≤ Fintype.card (S × A)) {𝒢 : Filtration ℕ mΩ}
    {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT : IsMDPTrajectory P π_b 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (Q₀ : EuclideanSpace ℝ (S × A)) {C₁ σ₁ : ℝ} (hσ₁ : σ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ k : ℕ, (mdpPolicyTransitionMatrix P π_b).maxTvDist
      (qBehaviorStationary P π_b) k ≤ C₁ * σ₁ ^ k) :
    let β₁ := qContractionFactor P π_b γ
    let QStar : EuclideanSpace ℝ (S × A) := WithLp.toLp 2 (optimalRewardQValue P R γ)
    let z₀ := 3 * (linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀ + 1) ^ 2
    let τ₁ := (1 - β₁) / 2
    let τ₂' := 3 * (912 * Real.exp 1 * (3 * linftySeminorm (S × A) QStar + 1) ^ 2 *
      (Real.log (Fintype.card (S × A)) / (1 - β₁) ^ 2))
    let L := max 1 ((1 + Real.log (max 1 C₁ / σ₁ ^ 2)) / Real.log (1 / σ₁))
    ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ α ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ K : ℕ,
      (stepWindowMatrix P π_b 1).mixingTime
        (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1) α ≤ K ∧
      (K : ℝ) ≤ sampleComplexityConst z₀ τ₂' L (1 / 2) * (τ₂' / τ₁) *
        (Real.log (1 / ε)) ^ 2 / ε ^ 2 ∧
      ∀ k ≥ K, ∫ ω, linftySeminorm (S × A)
        (qLearningIterate R γ (fun _ ↦ α) S_seq A_seq Q₀ k ω - QStar) ∂μ ≤ ε := by
  intro β₁ QStar z₀ τ₁ τ₂' L ε hε; have hβ := qContractionFactor_mem_Ioo hErg hγ
  have h1β0 : 0 < 1 - β₁ := sub_pos.mpr hβ.2
  have hlogd : (1 / 2 : ℝ) < Real.log (Fintype.card (S × A)) := (by linarith [Real.log_two_gt_d9] :
    (1 / 2 : ℝ) < Real.log 2).trans_le (Real.log_le_log zero_lt_two (Nat.ofNat_le_cast.mpr hd))
  let t_α := fun α : ℝ ↦ (stepWindowMatrix P π_b 1).mixingTime
    (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1) α
  let M : ℝ := (1 - β₁) ^ 2 / (8208 * Real.exp 1 * Real.log (Fintype.card (S × A)))
  have h13 : (1 / 3 : ℝ) ≤ τ₂' * M := by
    rw [show τ₂' * M = (3 * linftySeminorm (S × A) QStar + 1) ^ 2 / 3 by
      dsimp only [τ₂', M]
      field_simp [h1β0.ne', (by linarith : Real.log (Fintype.card (S × A)) ≠ 0)]
      ring]
    exact div_le_div_of_nonneg_right
      (by have := apply_nonneg (linftySeminorm (S × A)) QStar; nlinarith) (by norm_num)
  let z' : ℝ → ℕ → ℝ := fun α k ↦ if α * (t_α α : ℝ) ≤ M then ∫ ω, (linftySeminorm (S × A)
      (qLearningIterate R γ (fun _ ↦ α) S_seq A_seq Q₀ k ω - QStar)) ^ 2 ∂μ else (1 / 4 : ℝ)
  have hτ₁0 : 0 < τ₁ := half_pos h1β0; have hτ₁1 : τ₁ ≤ 1 := by dsimp only [τ₁]; linarith [hβ.1]
  have hτ₂' : 0 < τ₂' := by
    have := apply_nonneg (linftySeminorm (S × A)) QStar; dsimp only [τ₂']; positivity
  have hz₀ : 0 ≤ z₀ := by dsimp only [z₀]; positivity
  have hz_bd α (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) k (hk : t_α α ≤ k) :
      z' α k ≤ z₀ * (1 - τ₁ * α) ^ (k - t_α α) + τ₂' * α * (t_α α : ℝ) := by
    dsimp only [z']; split_ifs with hstep
    · have hbd := (qLearning_constStep_bound hErg hd hT hR hγ Q₀ hα hstep).2 k hk
      rw [show (1 - β₁) * α / 2 = τ₁ * α from by dsimp only [τ₁]; ring] at hbd
      have hnn : 0 ≤ 912 * Real.exp 1 * (3 * linftySeminorm (S × A) QStar + 1) ^ 2 *
          (Real.log (Fintype.card (S × A)) / (1 - β₁) ^ 2) * α * (t_α α : ℝ) := by
        have := apply_nonneg (linftySeminorm (S × A)) QStar; have := hα.1; positivity
      exact hbd.trans (add_le_add le_rfl (by dsimp only [τ₂']; linarith))
    · push Not at hstep
      have hr : 0 ≤ z₀ * (1 - τ₁ * α) ^ (k - t_α α) := mul_nonneg hz₀ (pow_nonneg
        (show 0 ≤ 1 - τ₁ * α by dsimp only [τ₁]; nlinarith [hα.1, hα.2, hβ.1, hβ.2]) _)
      have hmul : τ₂' * M ≤ τ₂' * α * (t_α α : ℝ) :=
        (mul_le_mul_of_nonneg_left hstep.le hτ₂'.le).trans_eq (mul_assoc _ _ _).symm
      linarith
  obtain ⟨α, hα, K, htK, hK_bd, hzK⟩ := exists_sampleComplexity_explicit hτ₁0 hτ₁1 hτ₂' hz₀
    (le_max_left _ _) (by norm_num) le_rfl hz_bd
    (fun α hα ↦ mixingTime_stepWindow_le_L hErg hσ₁ hmix hα) hε
  have hstep : α * (t_α α : ℝ) ≤ M := by
    by_contra! hgt; have hz := hzK K le_rfl; dsimp only [z'] at hz
    simp only [hgt.not_ge, ↓reduceIte] at hz; nlinarith [hε.1, hε.2]
  refine ⟨α, hα, K, htK, hK_bd, fun k hk ↦ ?_⟩
  obtain ⟨hint1, hint2⟩ := qLearning_integrable_linfty_err hErg hT hR hγ Q₀ α k
  exact integral_seminorm_le_of_sq_le (linftySeminorm (S × A)) hε.1.le hint1 hint2
    (by have hz := hzK k hk; dsimp only [z'] at hz; simpa only [hstep, ↓reduceIte] using hz)

/-- Corollary 3.1.1 (`\label{co:Q}`): explicit finite-sample sample complexity bound
`O(1 / ((1 - γ)^5 * N_min^3) * log^2(1/ε) / ε^2)` with polylogarithmic constant
`qLearningSampleConst` depending only on `(C₁, σ₁, |S||A|, ‖Q₀‖_∞, log(1/(1-γ)), log(1/N_min))`. -/
theorem qLearning_sampleComplexity {P : S → A → S → ℝ} {π_b : Matrix S A ℝ}
    (hErg : IsQLearningErgodic P π_b) (hd : 2 ≤ Fintype.card (S × A)) {𝒢 : Filtration ℕ mΩ}
    {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT : IsMDPTrajectory P π_b 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (Q₀ : EuclideanSpace ℝ (S × A)) {C₁ σ₁ : ℝ} (hσ₁ : σ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ k : ℕ, (mdpPolicyTransitionMatrix P π_b).maxTvDist
      (qBehaviorStationary P π_b) k ≤ C₁ * σ₁ ^ k) :
    let N_min := qStateActionMinWeight P π_b
    let C_Q := qLearningSampleConst C₁ σ₁ (Fintype.card (S × A)) (linftySeminorm (S × A) Q₀)
      (Real.log (1 / (1 - γ))) (Real.log (1 / N_min))
    let QStar : EuclideanSpace ℝ (S × A) := WithLp.toLp 2 (optimalRewardQValue P R γ)
    0 < C_Q ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ α ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ K : ℕ,
      (stepWindowMatrix P π_b 1).mixingTime
        (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1) α ≤ K ∧
      (K : ℝ) ≤ C_Q * (1 / ((1 - γ) ^ 5 * N_min ^ 3)) * (Real.log (1 / ε)) ^ 2 / ε ^ 2 ∧
      ∀ k ≥ K, ∫ ω, linftySeminorm (S × A)
        (qLearningIterate R γ (fun _ ↦ α) S_seq A_seq Q₀ k ω - QStar) ∂μ ≤ ε := by
  intro N_min C_Q QStar
  have h1γ0 : 0 < 1 - γ := sub_pos.mpr hγ.2; have h1γ1 : 1 - γ < 1 := by linarith [hγ.1]
  have hN0 : 0 < N_min := qStateActionMinWeight_pos hErg
  have hN1 : N_min ≤ 1 := qStateActionMinWeight_le_one hErg
  refine ⟨qLearningSampleConst_pos C₁ σ₁ hd _ (Real.log_nonneg (one_le_one_div h1γ0 h1γ1.le))
    (Real.log_nonneg (one_le_one_div hN0 hN1)), fun ε hε ↦ ?_⟩
  obtain ⟨α, hα, K, htK, hK_bd, hK_err⟩ :=
    qLearning_sampleComplexity_core hErg hd hT hR hγ Q₀ hσ₁ hmix ε hε
  let β₁ := qContractionFactor P π_b γ; let τ₁ := (1 - β₁) / 2
  let z₀ := 3 * (linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀ + 1) ^ 2
  let τ₂' := 3 * (912 * Real.exp 1 * (3 * linftySeminorm (S × A) QStar + 1) ^ 2 *
    (Real.log (Fintype.card (S × A)) / (1 - β₁) ^ 2))
  let L := max 1 ((1 + Real.log (max 1 C₁ / σ₁ ^ 2)) / Real.log (1 / σ₁))
  let dR : ℝ := Fintype.card (S × A)
  change (K : ℝ) ≤ sampleComplexityConst z₀ τ₂' L (1 / 2) * (τ₂' / τ₁) *
    (Real.log (1 / ε)) ^ 2 / ε ^ 2 at hK_bd
  refine ⟨α, hα, K, htK, hK_bd.trans ?_, hK_err⟩
  have hinv1 : 1 ≤ 1 / (1 - γ) := (one_le_div h1γ0).mpr h1γ1.le
  have h1β_eq : 1 - β₁ = N_min * (1 - γ) := by dsimp only [β₁]; rw [qContractionFactor_def]; ring
  have hβ := qContractionFactor_mem_Ioo hErg hγ; have h1β0 : 0 < 1 - β₁ := sub_pos.mpr hβ.2
  have hQStar_bd := linftySeminorm_optimalRewardQValue_le hErg.1 hR hγ
  have hQ3_sq : (3 * linftySeminorm (S × A) QStar + 1) ^ 2 ≤ 16 / (1 - γ) ^ 2 :=
    (pow_le_pow_left₀ (by have := apply_nonneg (linftySeminorm (S × A)) QStar; positivity)
      (show 3 * linftySeminorm (S × A) QStar + 1 ≤ 4 / (1 - γ) by
        rw [show (4 : ℝ) / (1 - γ) = 3 * (1 / (1 - γ)) + 1 / (1 - γ) by ring]; linarith)
      2).trans_eq (by field_simp [h1γ0.ne']; ring)
  have hlogd : (1 / 2 : ℝ) < Real.log dR := (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) <
    Real.log 2).trans_le (Real.log_le_log zero_lt_two (Nat.ofNat_le_cast.mpr hd))
  have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hτ₂'_gt1 : 1 < τ₂' := by
    have h1 : 1 ≤ (3 * linftySeminorm (S × A) QStar + 1) ^ 2 := by
      have := apply_nonneg (linftySeminorm (S × A)) QStar; nlinarith
    have h2 : (1 - β₁) ^ 2 ≤ 1 := by nlinarith [hβ.1, hβ.2]
    have h3 : 1 < Real.exp 1 * Real.log dR := by nlinarith
    dsimp only [τ₂', dR] at h3 ⊢
    rw [mul_div_assoc', mul_div_assoc', lt_div_iff₀ (sq_pos_of_pos h1β0)]; nlinarith
  let Uτ := 43776 * Real.exp 1 * Real.log dR
  let logT := Real.log (16 * L * (Uτ + 1)) + 4 * Real.log (1 / (1 - γ)) +
    2 * Real.log (1 / N_min) + 4
  let logZ := Real.log (6 * (2 * linftySeminorm (S × A) Q₀ + 2) ^ 2 + 2) +
    2 * Real.log (1 / (1 - γ)) + 2
  have hτ₂'_le : τ₂' ≤ Uτ / ((1 - γ) ^ 4 * N_min ^ 2) := by
    dsimp only [τ₂', Uτ, dR]; rw [h1β_eq]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      hQ3_sq (by positivity)) (by positivity)) (by norm_num)).trans_eq
      (by field_simp [h1γ0.ne', hN0.ne']; ring)
  have h42_le : (1 - γ) ^ 4 * N_min ^ 2 ≤ 1 := (mul_le_mul (pow_le_one₀ h1γ0.le h1γ1.le)
    (pow_le_one₀ hN0.le hN1) (by positivity) zero_le_one).trans_eq (one_mul 1)
  have hL_ge1 : 1 ≤ L := le_max_left _ _
  have hlogT : Real.log (16 * L * (τ₂' + 1)) + 4 ≤ logT := by
    have hinv42 : 1 ≤ 1 / ((1 - γ) ^ 4 * N_min ^ 2) := (one_le_div (by positivity)).mpr h42_le
    have hl := Real.log_le_log (by positivity) ((mul_le_mul_of_nonneg_left
      ((add_le_add hτ₂'_le hinv42).trans_eq (add_div _ _ _).symm) (by positivity)).trans_eq
      (by field_simp [h1γ0.ne', hN0.ne'] :
        16 * L * ((Uτ + 1) / ((1 - γ) ^ 4 * N_min ^ 2)) =
        16 * L * (Uτ + 1) * (1 / (1 - γ)) ^ 4 * (1 / N_min) ^ 2))
    rw [Real.log_mul (by positivity) (pow_ne_zero 2 (one_div_ne_zero hN0.ne')),
      Real.log_mul (by positivity) (pow_ne_zero 4 (one_div_ne_zero h1γ0.ne')),
      Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hl
    dsimp only [logT]; linarith
  have hlogZ : Real.log (2 * (z₀ + 1)) + 2 ≤ logZ := by
    have hz₀_le : z₀ ≤ 3 * (2 * linftySeminorm (S × A) Q₀ + 2) ^ 2 / (1 - γ) ^ 2 := by
      have hs : linftySeminorm (S × A) (Q₀ - QStar) + linftySeminorm (S × A) Q₀ + 1 ≤
          (2 * linftySeminorm (S × A) Q₀ + 2) / (1 - γ) := (le_div_iff₀ h1γ0).mpr (by
        nlinarith [map_sub_le_add (linftySeminorm (S × A)) Q₀ QStar,
          apply_nonneg (linftySeminorm (S × A)) Q₀, (le_div_iff₀' h1γ0).mp hQStar_bd])
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
        have := apply_nonneg (linftySeminorm (S × A)) (Q₀ - QStar); positivity) hs 2)
        (by norm_num)).trans_eq (by rw [div_pow]; ring)
    have hinv2 : 1 ≤ 1 / (1 - γ) ^ 2 := (one_le_div (sq_pos_of_pos h1γ0)).mpr (by nlinarith)
    have hl := Real.log_le_log (by positivity) ((mul_le_mul_of_nonneg_left
      ((add_le_add hz₀_le hinv2).trans_eq (add_div _ _ _).symm) zero_le_two).trans_eq
      (by field_simp [h1γ0.ne']; ring : 2 * ((3 * (2 * linftySeminorm (S × A) Q₀ + 2) ^ 2 + 1) /
        (1 - γ) ^ 2) = (6 * (2 * linftySeminorm (S × A) Q₀ + 2) ^ 2 + 2) * (1 / (1 - γ)) ^ 2))
    rw [Real.log_mul (by positivity) (pow_ne_zero 2 (one_div_ne_zero h1γ0.ne')),
      Real.log_pow, Nat.cast_ofNat] at hl
    dsimp only [logZ]; linarith
  have hratio : τ₂' / τ₁ ≤ 87552 * Real.exp 1 * Real.log dR * (1 / ((1 - γ) ^ 5 * N_min ^ 3))
      := by
    rw [show τ₂' / τ₁ = 2 * τ₂' / ((1 - γ) * N_min) by
      dsimp only [τ₁]; rw [h1β_eq]; field_simp [h1β0.ne', h1γ0.ne', hN0.ne']]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτ₂'_le zero_le_two)
      (by positivity)).trans_eq (by dsimp only [Uτ]; field_simp [h1γ0.ne', hN0.ne']; ring)
  have h4τ₁ : (4 / τ₂') * (τ₂' / τ₁) ≤ 8 * (1 / ((1 - γ) ^ 5 * N_min ^ 3)) := by
    have hpow : (1 - γ) ^ 5 * N_min ^ 3 ≤ (1 - γ) * N_min := by
      rw [show (1 - γ) ^ 5 * N_min ^ 3 = ((1 - γ) * N_min) * ((1 - γ) ^ 4 * N_min ^ 2) by ring]
      exact (mul_le_mul_of_nonneg_left h42_le (mul_pos h1γ0 hN0).le).trans_eq (mul_one _)
    rw [show (4 / τ₂') * (τ₂' / τ₁) = 8 / ((1 - γ) * N_min) by
      dsimp only [τ₁]; rw [h1β_eq]; field_simp [hτ₂'_gt1.ne', h1β0.ne', h1γ0.ne', hN0.ne']; ring,
      show 8 * (1 / ((1 - γ) ^ 5 * N_min ^ 3)) = 8 / ((1 - γ) ^ 5 * N_min ^ 3) by ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
  have hsc : sampleComplexityConst z₀ τ₂' L (1 / 2) * (τ₂' / τ₁) ≤
      C_Q * (1 / ((1 - γ) ^ 5 * N_min ^ 3)) := by
    rw [sampleComplexityConst_def, one_div_one_div, add_mul,
      show C_Q = 128 * L * logT * logZ * (87552 * Real.exp 1 * Real.log dR) + 8 from rfl]
    have hlt1 : 0 ≤ Real.log (16 * L * (τ₂' + 1)) + 4 := add_nonneg (Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le (by linarith) (le_add_of_nonneg_of_le (by linarith) le_rfl)))
      (by norm_num)
    have hlz1 : 0 ≤ Real.log (2 * (z₀ + 1)) + 2 := add_nonneg (Real.log_nonneg (by
      have : 0 ≤ z₀ := by dsimp only [z₀]; positivity
      linarith)) (by norm_num)
    have hlg := Real.log_nonneg hinv1; have hln := Real.log_nonneg (one_le_one_div hN0 hN1)
    have hlq : 0 ≤ Real.log (6 * (2 * linftySeminorm (S × A) Q₀ + 2) ^ 2 + 2) := Real.log_nonneg
      (le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num))
    have hUτ0 : 0 ≤ Uτ := by dsimp only [Uτ]; positivity
    have hlU : 0 ≤ Real.log (16 * L * (Uτ + 1)) := Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le (by linarith) (le_add_of_nonneg_of_le hUτ0 le_rfl))
    have hlogT0 : 0 ≤ logT := by dsimp only [logT]; positivity
    have hlogZ0 : 0 ≤ logZ := by dsimp only [logZ]; positivity
    have hprod_le := mul_le_mul (mul_le_mul (mul_le_mul (show 1 + 1 / τ₂' ≤ 2 by
      linarith [div_le_self zero_le_one hτ₂'_gt1.le]) hlogT hlt1 zero_le_two) hlogZ hlz1
      (by positivity)) hratio (by positivity) (by positivity)
    rw [show 32 * L * (1 + 1 / τ₂') * (Real.log (16 * L * (τ₂' + 1)) + 4) * 2 *
          (Real.log (2 * (z₀ + 1)) + 2) * (τ₂' / τ₁) = 64 * L * ((1 + 1 / τ₂') *
          (Real.log (16 * L * (τ₂' + 1)) + 4) * (Real.log (2 * (z₀ + 1)) + 2) * (τ₂' / τ₁)) by
        ring]
    exact (add_le_add (mul_le_mul_of_nonneg_left hprod_le (by positivity)) h4τ₁).trans_eq (by ring)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsc (sq_nonneg _)) (sq_nonneg _)

/-- Existential sample-complexity guarantee for a fixed MDP `(P, π_b, R, γ, Q₀)` without
explicit mixing parameters `(C₁, σ₁)`. -/
theorem exists_qLearning_sampleComplexity {P : S → A → S → ℝ} {π_b : Matrix S A ℝ}
    (hErg : IsQLearningErgodic P π_b) (hd : 2 ≤ Fintype.card (S × A)) {𝒢 : Filtration ℕ mΩ}
    {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT : IsMDPTrajectory P π_b 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (Q₀ : EuclideanSpace ℝ (S × A)) :
    let N_min := qStateActionMinWeight P π_b
    let QStar : EuclideanSpace ℝ (S × A) := WithLp.toLp 2 (optimalRewardQValue P R γ)
    ∃ C_Q > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ α ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ K : ℕ,
      (stepWindowMatrix P π_b 1).mixingTime
        (stepWindowStationary P π_b (qBehaviorStationary P π_b) 1) α ≤ K ∧
      (K : ℝ) ≤ C_Q * (1 / ((1 - γ) ^ 5 * N_min ^ 3)) * (Real.log (1 / ε)) ^ 2 / ε ^ 2 ∧
      ∀ k ≥ K, ∫ ω, linftySeminorm (S × A)
        (qLearningIterate R γ (fun _ ↦ α) S_seq A_seq Q₀ k ω - QStar) ∂μ ≤ ε := by
  obtain ⟨C₁, _, σ₁, hσ₁, _, hmix⟩ := hasGeometricTVMixing_qLearningStepWindow hErg
  exact ⟨_, qLearning_sampleComplexity hErg hd hT hR hγ Q₀ hσ₁ fun k ↦ by
    rw [← maxTvDist_stepWindowMatrix_add hErg.1 hErg.2.1 _ le_rfl k]; exact hmix k⟩

end SampleComplexityTheorems
end SampleComplexity

/-! ### 6. Appendix B.4: High-Probability to Mean-Error Comparison -/

section HighProbabilityComparison

/-- Tail-integral expectation bound: if $\mathbb{P}(X > m + x) \le 6 C e^{-(x/s)^2}$ for all
$x > 0$, then $\mathbb{E}[X] \le m + 3\sqrt{\pi}\,C\,s$. -/
theorem integral_le_gaussian_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ) {m C s : ℝ} (_hC : 0 ≤ C)
    (hs : 0 < s) (htail : ∀ x : ℝ, 0 < x → μ.real {ω | m + x < X ω} ≤ 6 * C * Real.exp
      (- (x / s) ^ 2)) :
    ∫ ω, X ω ∂μ ≤ m + 3 * Real.sqrt Real.pi * C * s := by
  let Y : Ω → ℝ := fun ω ↦ max (X ω - m) 0
  have hY_int : Integrable Y μ := (hX.sub (integrable_const m)).pos_part
  have hXY : ∫ ω, X ω ∂μ ≤ m + ∫ ω, Y ω ∂μ := (integral_mono hX ((integrable_const m).add hY_int)
    fun ω ↦ by change X ω ≤ m + max (X ω - m) 0; linarith [le_max_left (X ω - m) 0]).trans_eq
    (by change ∫ ω, (m + Y ω) ∂μ = _; rw [integral_add (integrable_const m) hY_int,
      integral_const, probReal_univ, one_smul])
  rw [hY_int.integral_eq_integral_meas_lt (Eventually.of_forall fun _ ↦ le_max_right _ _)] at hXY
  let b : ℝ := 1 / s ^ 2; have hb : 0 < b := by positivity
  let f : ℝ → ℝ := fun x ↦ μ.real {ω | x < Y ω}
  let g : ℝ → ℝ := fun x ↦ 6 * C * Real.exp (-b * x ^ 2)
  have hg_int : IntegrableOn g (Set.Ioi 0) volume := (integrableOn_rpow_mul_exp_neg_mul_sq hb
    (by norm_num : (-1 : ℝ) < 0)).congr_fun (fun x _ ↦ by simp [Real.rpow_zero])
    measurableSet_Ioi |>.const_mul (6 * C)
  have hf_le x (hx : x ∈ Set.Ioi (0 : ℝ)) : f x ≤ g x := by
    have hset : {ω | x < Y ω} = {ω | m + x < X ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, Y, lt_max_iff, not_lt.mpr (le_of_lt hx), or_false]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    dsimp only [f, g]; rw [hset, show -b * x ^ 2 = -(x / s) ^ 2 by dsimp only [b]; ring]
    exact htail x hx
  have hf_int : IntegrableOn f (Set.Ioi 0) volume := hg_int.mono'
    (Antitone.measurable fun _ _ hst ↦ ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun _ h ↦ lt_of_le_of_lt hst h)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact hf_le x hx)
  have hg_val : ∫ x in Set.Ioi (0 : ℝ), g x = 3 * Real.sqrt Real.pi * C * s := by
    dsimp only [g]; rw [integral_const_mul, integral_gaussian_Ioi b, show Real.sqrt (Real.pi / b) =
      Real.sqrt Real.pi * s by dsimp only [b]; rw [one_div, div_inv_eq_mul,
        Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hs.le]]; ring
  linarith [setIntegral_mono_on hf_int hg_int measurableSet_Ioi hf_le]

private lemma expected_error_le_of_tail_factor {S A Ω : Type*} [Fintype S] [Fintype A]
    [Nonempty A] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    {c α ρ : ℝ} (hc : 0 < c) (hα : 0 < α) (k : ℕ) {M_tail : ℝ} (hM : 0 ≤ M_tail)
    (Q₀ : EuclideanSpace ℝ (S × A)) (Q_t : Ω → EuclideanSpace ℝ (S × A))
    (hQ : Integrable (fun ω ↦ linftySeminorm (S × A)
      (Q_t ω - WithLp.toLp 2 (optimalRewardQValue P R γ))) μ) (ε : ℝ)
    (htail : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      let QStar : EuclideanSpace ℝ (S × A) := WithLp.toLp 2 (optimalRewardQValue P R γ)
      let VStar : S → ℝ := fun s ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ optimalRewardQValue P R γ (s, a))
      μ.real {ω | (1 - ρ) ^ k * linftySeminorm (S × A) (Q₀ - QStar) / (1 - γ) +
        (c * γ / (1 - γ)) * ‖VStar‖ * Real.sqrt (α * Real.log (M_tail / δ)) + ε <
        linftySeminorm (S × A) (Q_t ω - QStar)} ≤ 6 * δ) :
    let QStar : EuclideanSpace ℝ (S × A) := WithLp.toLp 2 (optimalRewardQValue P R γ)
    ∫ ω, linftySeminorm (S × A) (Q_t ω - QStar) ∂μ ≤
      (1 - ρ) ^ k * linftySeminorm (S × A) (Q₀ - QStar) / (1 - γ) +
        3 * Real.sqrt Real.pi * M_tail * (c * Real.sqrt α / (1 - γ) ^ 2) + ε := by
  intro QStar; let VStar : S → ℝ := fun s ↦ Finset.univ.sup' Finset.univ_nonempty
    (fun a ↦ optimalRewardQValue P R γ (s, a))
  let m : ℝ := (1 - ρ) ^ k * linftySeminorm (S × A) (Q₀ - QStar) / (1 - γ) + ε
  let s : ℝ := c * γ * ‖VStar‖ * Real.sqrt α / (1 - γ)
  have hγ0 : 0 < γ := hγ.1; have h1γ0 : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hV_bd : ‖VStar‖ ≤ 1 / (1 - γ) := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun u ↦ by
    rw [Real.norm_of_nonneg (le_sup'_of_le _ (mem_univ (Classical.arbitrary A))
      (optimalRewardQValue_nonneg hP (fun s a ↦ (hR s a).1) hγ.1.le hγ.2 _))]
    exact sup'_le _ _ fun a _ ↦ optimalRewardQValue_le_inv_one_sub hP (fun s a ↦ (hR s a).2)
      hγ.1.le hγ.2 _
  have hs_le : s ≤ c * Real.sqrt α / (1 - γ) ^ 2 := ((mul_le_mul_of_nonneg_left
    ((mul_le_mul hγ.2.le hV_bd (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    (by positivity : 0 ≤ c * Real.sqrt α / (1 - γ))).trans_eq
    (by field_simp [h1γ0.ne'])).trans_eq' (by dsimp only [s]; ring)
  by_cases hs0 : s = 0 ∨ M_tail = 0
  · have hm_le : ∫ ω, linftySeminorm (S × A) (Q_t ω - QStar) ∂μ ≤ m := by
      simpa only [mul_zero, zero_mul, add_zero] using
        integral_le_gaussian_tail hQ (m := m) le_rfl zero_lt_one fun x hx ↦ by
          simp only [mul_zero, zero_mul]
          set p := μ.real {ω | m + x < linftySeminorm (S × A) (Q_t ω - QStar)}; by_contra! hpos
          have hzero δ : (c * γ / (1 - γ)) * ‖VStar‖ * Real.sqrt (α * Real.log (M_tail / δ)) =
              0 := by rcases hs0 with h | rfl <;> [simp [show ‖VStar‖ = 0 by
                contrapose! h; dsimp only [s]; positivity]; simp]
          have hδ : min (1 / 2 : ℝ) (p / 12) ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
          have hle : p ≤ 6 * min (1 / 2 : ℝ) (p / 12) := (measureReal_mono fun ω hω ↦ by
            simp only [Set.mem_ofPred_eq] at hω ⊢; rw [hzero]; dsimp only [m] at hω
            linarith).trans (htail _ hδ)
          linarith [min_le_right (1 / 2 : ℝ) (p / 12)]
    dsimp only [m] at hm_le
    linarith [show 0 ≤ 3 * Real.sqrt Real.pi * M_tail * (c * Real.sqrt α / (1 - γ) ^ 2) by
      positivity]
  · push Not at hs0
    have hs_pos : 0 < s := lt_of_le_of_ne (by dsimp only [s]; positivity) (Ne.symm hs0.1)
    have hM_pos : 0 < M_tail := lt_of_le_of_ne hM (Ne.symm hs0.2)
    have hbd := integral_le_gaussian_tail hQ (m := m) hM hs_pos fun x hx ↦ ?_
    · have := mul_le_mul_of_nonneg_left hs_le (by positivity : 0 ≤ 3 * Real.sqrt Real.pi * M_tail)
      dsimp only [m] at hbd; linarith
    · let δ := M_tail * Real.exp (-(x / s) ^ 2)
      by_cases hδ1 : 1 ≤ δ
      · have h1 : μ.real {ω | m + x < linftySeminorm (S × A) (Q_t ω - QStar)} ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        dsimp only [δ] at hδ1; linarith
      · push Not at hδ1
        have hVn : ‖VStar‖ ≠ 0 := fun h0 ↦ hs_pos.ne' (by dsimp only [s]; simp [h0])
        have hdiv : M_tail / δ = Real.exp ((x / s) ^ 2) := by
          dsimp only [δ]; rw [← div_div, div_self hM_pos.ne', one_div, ← Real.exp_neg, neg_neg]
        have hsqrt : (c * γ / (1 - γ)) * ‖VStar‖ * Real.sqrt (α * Real.log (M_tail / δ)) = x := by
          rw [hdiv, Real.log_exp, Real.sqrt_mul hα.le, Real.sqrt_sq (div_nonneg hx.le hs_pos.le)]
          dsimp only [s]
          field_simp [h1γ0.ne', hs_pos.ne', hγ0.ne', hc.ne', (Real.sqrt_pos.mpr hα).ne', hVn]
        have ht := htail δ ⟨mul_pos hM_pos (Real.exp_pos _), hδ1⟩
        rw [show m + x = (1 - ρ) ^ k * linftySeminorm (S × A) (Q₀ - QStar) / (1 - γ) +
            (c * γ / (1 - γ)) * ‖VStar‖ * Real.sqrt (α * Real.log (M_tail / δ)) + ε by
          rw [hsqrt]; dsimp only [m]; ring]
        exact ht.trans_eq (by dsimp only [δ]; ring)

/-- Appendix B.4 (`\label{eq:70}`): mean-error bound implied by the uniform-in-`T` concentration
inequality of Li et al. -/
theorem qLearning_expected_error_le_of_uniform_concentration {S A Ω : Type*} [Fintype S]
    [Fintype A] [Nonempty A] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    {c α ρ : ℝ} (hc : 0 < c) (hα : 0 < α) (k T : ℕ) (Q₀ : EuclideanSpace ℝ (S × A))
    (Q_t : Ω → EuclideanSpace ℝ (S × A))
    (hQ : Integrable (fun ω ↦ linftySeminorm (S × A)
      (Q_t ω - WithLp.toLp 2 (optimalRewardQValue P R γ))) μ) (ε : ℝ)
    (htail : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      let QStar : EuclideanSpace ℝ (S × A) := WithLp.toLp 2 (optimalRewardQValue P R γ)
      let VStar : S → ℝ := fun s ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ optimalRewardQValue P R γ (s, a))
      μ.real {ω | (1 - ρ) ^ k * linftySeminorm (S × A) (Q₀ - QStar) / (1 - γ) +
        (c * γ / (1 - γ)) * ‖VStar‖ *
          Real.sqrt (α * Real.log ((Fintype.card S * Fintype.card A * T : ℝ) / δ)) + ε <
        linftySeminorm (S × A) (Q_t ω - QStar)} ≤ 6 * δ) :
    let QStar : EuclideanSpace ℝ (S × A) := WithLp.toLp 2 (optimalRewardQValue P R γ)
    ∫ ω, linftySeminorm (S × A) (Q_t ω - QStar) ∂μ ≤
      (1 - ρ) ^ k * linftySeminorm (S × A) (Q₀ - QStar) / (1 - γ) +
        3 * Real.sqrt Real.pi * (Fintype.card S * Fintype.card A * T : ℝ) *
          (c * Real.sqrt α / (1 - γ) ^ 2) + ε :=
  expected_error_le_of_tail_factor hP hR hγ hc hα k (by positivity) Q₀ Q_t hQ ε htail

/-- Appendix B.4 (`\label{eq:71}`): mean-error bound implied by the conjectured pointwise
concentration inequality without `T` inside the logarithm. -/
theorem qLearning_expected_error_le_of_pointwise_concentration {S A Ω : Type*} [Fintype S]
    [Fintype A] [Nonempty A] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    {c α ρ : ℝ} (hc : 0 < c) (hα : 0 < α) (k : ℕ) (Q₀ : EuclideanSpace ℝ (S × A))
    (Q_t : Ω → EuclideanSpace ℝ (S × A))
    (hQ : Integrable (fun ω ↦ linftySeminorm (S × A)
      (Q_t ω - WithLp.toLp 2 (optimalRewardQValue P R γ))) μ) (ε : ℝ)
    (htail : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      let QStar : EuclideanSpace ℝ (S × A) := WithLp.toLp 2 (optimalRewardQValue P R γ)
      let VStar : S → ℝ := fun s ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ optimalRewardQValue P R γ (s, a))
      μ.real {ω | (1 - ρ) ^ k * linftySeminorm (S × A) (Q₀ - QStar) / (1 - γ) +
        (c * γ / (1 - γ)) * ‖VStar‖ *
          Real.sqrt (α * Real.log ((Fintype.card S * Fintype.card A : ℝ) / δ)) + ε <
        linftySeminorm (S × A) (Q_t ω - QStar)} ≤ 6 * δ) :
    let QStar : EuclideanSpace ℝ (S × A) := WithLp.toLp 2 (optimalRewardQValue P R γ)
    ∫ ω, linftySeminorm (S × A) (Q_t ω - QStar) ∂μ ≤
      (1 - ρ) ^ k * linftySeminorm (S × A) (Q₀ - QStar) / (1 - γ) +
        3 * Real.sqrt Real.pi * (Fintype.card S * Fintype.card A : ℝ) *
          (c * Real.sqrt α / (1 - γ) ^ 2) + ε :=
  expected_error_le_of_tail_factor hP hR hγ hc hα k (by positivity) Q₀ Q_t hQ ε htail

private lemma eventually_abs_div_sq_le_half (c : ℝ) :
    ∀ᶠ T : ℕ in atTop, 0 < (T : ℝ) ∧ |c| / (T : ℝ) ^ 2 ≤ 1 / 2 := by
  filter_upwards [eventually_ge_atTop (Nat.ceil (2 * |c|) + 1)] with T hT
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega : Nat.ceil (2 * |c|) ≤ T))
  exact ⟨hT0, (div_le_iff₀ (sq_pos_of_pos hT0)).mpr (by nlinarith)⟩

/-- Asymptotic obstruction in Appendix B.4: `(1 - c / (T : ℝ) ^ 2) ^ T → 1` as `T → ∞`. -/
theorem tendsto_one_sub_div_sq_pow (c : ℝ) :
    Tendsto (fun T : ℕ ↦ (1 - c / (T : ℝ) ^ 2) ^ T) atTop (𝓝 1) := by
  have h0 : Tendsto (fun T : ℕ ↦ (T : ℝ) * Real.log (1 - c / (T : ℝ) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun T : ℕ ↦ 2 * |c| / (T : ℝ)) atTop (𝓝 0))
    filter_upwards [eventually_abs_div_sq_le_half c] with T ⟨hT0, hdiv⟩
    have hc_le := div_le_div_of_nonneg_right (le_abs_self c) (sq_nonneg (T : ℝ))
    have hx_le : c / (T : ℝ) ^ 2 ≤ 1 / 2 := hc_le.trans hdiv
    have hpos : 0 < 1 - c / (T : ℝ) ^ 2 := by linarith
    have hlo : -(2 * (|c| / (T : ℝ) ^ 2)) ≤ Real.log (1 - c / (T : ℝ) ^ 2) := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos); rw [Real.log_inv] at h
      have hinv : (1 - c / (T : ℝ) ^ 2)⁻¹ - 1 = (c / (T : ℝ) ^ 2) / (1 - c / (T : ℝ) ^ 2) :=
        (eq_div_iff hpos.ne').mpr (by rw [sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']; ring)
      rw [hinv] at h
      have hdiv2 : (c / (T : ℝ) ^ 2) / (1 - c / (T : ℝ) ^ 2) ≤ 2 * (|c| / (T : ℝ) ^ 2) :=
        (div_le_iff₀ hpos).mpr (by nlinarith [div_nonneg (abs_nonneg c) (sq_nonneg (T : ℝ))])
      linarith
    have hhi : Real.log (1 - c / (T : ℝ) ^ 2) ≤ 2 * (|c| / (T : ℝ) ^ 2) := by
      have := (neg_le_abs (c / (T : ℝ) ^ 2)).trans_eq
        (by rw [abs_div, abs_of_nonneg (sq_nonneg (T : ℝ))])
      linarith [Real.log_le_sub_one_of_pos hpos, div_nonneg (abs_nonneg c) (sq_nonneg (T : ℝ))]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hT0.le]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hlo, hhi⟩) hT0.le).trans_eq
      (by field_simp [hT0.ne'])
  have hexp : Tendsto (Real.exp ∘ fun T : ℕ ↦ (T : ℝ) * Real.log (1 - c / (T : ℝ) ^ 2))
      atTop (𝓝 1) := by
    simpa only [Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp h0
  refine hexp.congr' ?_; filter_upwards [eventually_abs_div_sq_le_half c] with T ⟨_, hdiv⟩
  have hx_le := (div_le_div_of_nonneg_right (le_abs_self c) (sq_nonneg (T : ℝ))).trans hdiv
  rw [Function.comp_apply, Real.exp_nat_mul, Real.exp_log (by linarith)]

/-- When `0 ≤ ρ T ≤ c / T^2` and `k T ≤ T`, `(1 - ρ T) ^ (k T) → 1` as `T → ∞`. -/
theorem tendsto_one_sub_pow_eq_one_of_le_div_sq {c : ℝ} {ρ : ℕ → ℝ} {k : ℕ → ℕ}
    (hρ0 : ∀ T, 0 ≤ ρ T) (hρc : ∀ T, ρ T ≤ c / (T : ℝ) ^ 2) (hkT : ∀ T, k T ≤ T) :
    Tendsto (fun T : ℕ ↦ (1 - ρ T) ^ k T) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_one_sub_div_sq_pow c)
    tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_abs_div_sq_le_half c] with T ⟨_, hdiv⟩ <;>
    have hlo : 0 ≤ 1 - c / (T : ℝ) ^ 2 := by
      linarith [(div_le_div_of_nonneg_right (le_abs_self c) (sq_nonneg (T : ℝ))).trans hdiv]
  · exact (pow_le_pow_of_le_one hlo (by linarith [hρc T, hρ0 T]) (hkT T)).trans
      (pow_le_pow_left₀ hlo (by linarith [hρc T]) (k T))
  · exact pow_le_one₀ (by linarith [hρc T]) (by linarith [hρ0 T])

end HighProbabilityComparison

end Papers.arxiv_2102_01567
end
