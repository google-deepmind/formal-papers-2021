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
public import Papers.arxiv_2102_01567.RL.NStepTD
public import Papers.arxiv_2102_01567.RL.QLearning
public import Papers.arxiv_2102_01567.RL.TDLambda
public import Papers.arxiv_2102_01567.RL.VTrace

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Joint Intended-Domain Non-Vacuity Witness and Source Discrepancy Counterexamples

Non-vacuity inhabitation of all main finite-sample convergence theorems on an explicit
non-degenerate 2-state, 2-action MDP (`arXiv:2102.01567v4`), together with compiling
counterexamples on genuine canonical carriers for the source discrepancies documented in
`README.md#formalization-notes`
(with the `TD(λ)` Lemma E.2(2) counterexample in `Counterexamples.TDLambdaLag`).
-/

@[expose] public section
namespace Papers.arxiv_2102_01567
open Filter Finset Matrix MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

/-! ### 1. Joint Intended-Domain Non-Vacuity Witness -/

section JointNonVacuity

/-- Non-degenerate 2-state, 2-action transition kernel `Bool → Bool → Bool → ℝ`. -/
noncomputable def exKernel (_ : Bool) (a s' : Bool) : ℝ :=
  if a then (if s' then 2 / 3 else 1 / 3) else (if s' then 1 / 3 else 2 / 3)

/-- Asymmetric target policy `π(true|s) = 3/4`, `π(false|s) = 1/4`. -/
noncomputable def exTargetPi : Matrix Bool Bool ℝ := Matrix.of fun _ a ↦ if a then 3 / 4 else 1 / 4

/-- Uniform behavior policy `π_b(a|s) = 1/2`. -/
noncomputable def exBehavPi : Matrix Bool Bool ℝ := Matrix.of fun _ _ ↦ 1 / 2

/-- State-action dependent bounded reward `R(s, a) = 1_{s = a} ∈ [0, 1]`. -/
def exReward (s a : Bool) : ℝ := if s = a then 1 else 0

/-- Transition kernel validity for `exKernel`. -/
lemma isMDPTransitionKernel_exKernel : IsMDPTransitionKernel exKernel :=
  fun a ↦ ⟨fun _ s' ↦ by cases a <;> cases s' <;> simp [exKernel] <;> norm_num,
    fun _ ↦ by cases a <;> simp [exKernel] <;> norm_num⟩

/-- Row-stochasticity of `exTargetPi`. -/
lemma isStochasticMatrix_exTargetPi : IsStochasticMatrix exTargetPi := by
  refine ⟨fun s a ↦ ?_, fun s ↦ ?_⟩
  · cases a <;> simp [exTargetPi]; norm_num
  · simp [exTargetPi]; norm_num

/-- Row-stochasticity of `exBehavPi`. -/
lemma isStochasticMatrix_exBehavPi : IsStochasticMatrix exBehavPi :=
  ⟨fun _ _ ↦ by simp [exBehavPi], fun _ ↦ by simp [exBehavPi]⟩

/-- Strict positivity of `exBehavPi`. -/
lemma exBehavPi_pos (s a : Bool) : 0 < exBehavPi s a := by simp [exBehavPi]

/-- Coverage bound `exTargetPi ≤ 2 * exBehavPi`. -/
lemma exTargetPi_le_two_behav (s a : Bool) : exTargetPi s a ≤ 2 * exBehavPi s a := by
  cases a <;> simp [exTargetPi, exBehavPi] <;> norm_num

/-- Boundedness of `exReward` in `[0, 1]`. -/
lemma exReward_mem_Icc (s a : Bool) : exReward s a ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : s = a <;> simp [exReward, h]

private lemma irred_aperiodic_of_pos {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hpos : ∀ i j, 0 < M i j) : M.IsIrreducible ∧ M.IsAperiodic := by
  have hp : M.IsPrimitive :=
    ⟨fun i j ↦ (hpos i j).le, 1, one_pos, fun i j ↦ by simpa using hpos i j⟩
  exact ⟨hp.isIrreducible, ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic M).mp hp).2⟩

/-- Uniform state-transition entries under `exBehavPi`. -/
lemma exBehavChain_apply (s s' : Bool) :
    mdpPolicyTransitionMatrix exKernel exBehavPi s s' = 1 / 2 := by
  cases s' <;> simp [mdpPolicyTransitionMatrix_apply, exKernel, exBehavPi] <;> norm_num

/-- State-transition entries under `exTargetPi`. -/
lemma exTargetChain_apply (s s' : Bool) :
    mdpPolicyTransitionMatrix exKernel exTargetPi s s' = if s' then 7 / 12 else 5 / 12 := by
  cases s' <;> simp [mdpPolicyTransitionMatrix_apply, exKernel, exTargetPi] <;> norm_num

/-- Q-learning ergodicity of `(exKernel, exBehavPi)`. -/
lemma ex_isQLearningErgodic : IsQLearningErgodic exKernel exBehavPi := by
  have hia := irred_aperiodic_of_pos (M := mdpPolicyTransitionMatrix exKernel exBehavPi)
    fun s s' ↦ by rw [exBehavChain_apply]; norm_num
  exact ⟨isMDPTransitionKernel_exKernel, isStochasticMatrix_exBehavPi, exBehavPi_pos, hia.1, hia.2⟩

/-- V-trace ergodicity of `(exKernel, exTargetPi, exBehavPi)`. -/
lemma ex_isVTraceErgodic : IsVTraceErgodic exKernel exTargetPi exBehavPi := by
  have hia := irred_aperiodic_of_pos (M := mdpPolicyTransitionMatrix exKernel exBehavPi)
    fun s s' ↦ by rw [exBehavChain_apply]; norm_num
  exact ⟨isMDPTransitionKernel_exKernel, isStochasticMatrix_exTargetPi,
    isStochasticMatrix_exBehavPi, fun s a _ ↦ exBehavPi_pos s a, hia.1, hia.2⟩

/-- `n`-step TD ergodicity of `(exKernel, exTargetPi)`. -/
lemma ex_isNStepTDErgodic : IsNStepTDErgodic exKernel exTargetPi := by
  have hia := irred_aperiodic_of_pos (M := mdpPolicyTransitionMatrix exKernel exTargetPi)
    fun s s' ↦ by rw [exTargetChain_apply]; split_ifs <;> norm_num
  exact ⟨isMDPTransitionKernel_exKernel, isStochasticMatrix_exTargetPi, hia.1, hia.2⟩

/-- On-policy TD(λ) ergodicity of `(exKernel, exTargetPi)`. -/
lemma ex_isOnPolicyErgodic : IsOnPolicyErgodic exKernel exTargetPi := by
  have hia := irred_aperiodic_of_pos (M := mdpPolicyTransitionMatrix exKernel exTargetPi)
    fun s s' ↦ by rw [exTargetChain_apply]; split_ifs <;> norm_num
  exact ⟨isMDPTransitionKernel_exKernel, isStochasticMatrix_exTargetPi, hia.1, hia.2⟩

private lemma two_state_stationary_eq {M : Matrix Bool Bool ℝ} {κ : Bool → ℝ}
    (hStat : IsStationaryMeasure M κ) (hProb : IsProbDist κ) (p0 p1 : ℝ)
    (hM : ∀ s s', M s s' = if s' then p1 else p0) : κ = fun s ↦ if s then p1 else p0 := by
  ext s
  have hs := congr_fun hStat s
  simp only [vecMul, dotProduct, hM] at hs
  rw [← sum_mul, hProb.sum_eq_one, one_mul] at hs
  exact hs.symm

private lemma mixingTime_eq_one_of_const_rows {M : Matrix Bool Bool ℝ} {κ : Bool → ℝ}
    (_hS : IsStochasticMatrix M) (hStat : IsStationaryMeasure M κ) (hProb : IsProbDist κ)
    {p0 p1 : ℝ} (hp : p0 + p1 = 1) (hp0 : p0 ∈ Set.Ioo (0 : ℝ) 1)
    (hM : ∀ s s', M s s' = if s' then p1 else p0) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < min p0 p1) : M.mixingTime κ δ = 1 := by
  have hκ : κ = fun s ↦ if s then p1 else p0 := two_state_stationary_eq hStat hProb p0 p1 hM
  have h1 : M.maxTvDist κ 1 ≤ δ := maxTvDist_le_of_forall hδ0.le fun ν hν ↦ by
    have hrow : ν ᵥ* M ^ 1 = κ := by
      ext s; simp only [pow_one, vecMul, dotProduct, hM, hκ, ← sum_mul, hν.sum_eq_one, one_mul]
    rw [hrow, tvDistVec_self]; exact hδ0.le
  have h0 : ¬ M.maxTvDist κ 0 ≤ δ := by
    push Not
    have hnu : IsProbDist (fun b : Bool ↦ if b = false then (1 : ℝ) else 0) :=
      ⟨fun b ↦ by cases b <;> norm_num, by simp⟩
    have htv := tvDistVec_vecMul_pow_le_maxTvDist M κ 0 hnu
    have hp1 : 0 < p1 := by linarith [hp0.2]
    have hval : tvDistVec ((fun b : Bool ↦ if b = false then (1 : ℝ) else 0) ᵥ* M ^ 0) κ = p1 := by
      rw [pow_zero, vecMul_one, tvDistVec_apply, Fintype.sum_bool, hκ]
      simp [abs_of_pos hp1, abs_of_pos (sub_pos.mpr hp0.2)]
      linarith
    linarith [min_le_right p0 p1]
  refine le_antisymm (mixingTime_le_of_le h1) ?_
  by_contra! hlt
  have hle : M.mixingTime κ δ = 0 := by omega
  exact h0 (hle ▸ maxTvDist_mixingTime_le ⟨1, h1⟩)

/-- Joint intended-domain non-vacuity: instantiates the constant-step finite-sample bounds for
Markovian SA, Q-learning, V-trace, $n$-step TD, and $\mathrm{TD}(\lambda)$ on the canonical
2-state, 2-action MDP `(Bool, Bool, exKernel, exReward, exTargetPi, exBehavPi)`. -/
theorem joint_intended_domain_nonvacuity :
    ∃ (μb μt : Measure (ℕ → Bool × Bool)),
      IsProbabilityMeasure μb ∧ IsProbabilityMeasure μt ∧
      (let S_b := fun k (ω : ℕ → Bool × Bool) ↦ (ω k).2
       let A_b := fun k (ω : ℕ → Bool × Bool) ↦ (ω (k + 1)).1
       let S_t := fun k (ω : ℕ → Bool × Bool) ↦ (ω k).2
       let A_t := fun k (ω : ℕ → Bool × Bool) ↦ (ω (k + 1)).1
       let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ Bool × Bool)
       IsMDPTrajectory exKernel exBehavPi ℱ S_b A_b μb ∧
       IsMDPTrajectory exKernel exTargetPi ℱ S_t A_t μt ∧
       (∃ α_SA > 0, ∀ k ≥ 2,
         ∫ ω, (linftySeminorm (Bool × Bool)
           (saIterate (qLearningOp exReward (1 / 2)) (fun _ ↦ α_SA)
             (trajStepWindow S_b A_b 1) 0 0 k ω -
             WithLp.toLp 2 (optimalRewardQValue exKernel exReward (1 / 2)))) ^ 2 ∂μb ≤
           3 * saConstC1 (linftySeminorm (Bool × Bool)) 0
             (WithLp.toLp 2 (optimalRewardQValue exKernel exReward (1 / 2)))
             (effLip 2 0) (effBound 1 0) *
             (1 - (1 - qContractionFactor exKernel exBehavPi (1 / 2)) / 2 * α_SA) ^ (k - 2) +
           ((456 * Real.exp 1 * Real.log 4 /
               (1 - qContractionFactor exKernel exBehavPi (1 / 2))) *
             saConstC2 (linftySeminorm (Bool × Bool))
               (WithLp.toLp 2 (optimalRewardQValue exKernel exReward (1 / 2)))
               (effLip 2 0) (effBound 1 0) /
             ((1 - qContractionFactor exKernel exBehavPi (1 / 2)) / 2)) * α_SA * 2) ∧
       (∃ α_Q > 0, ∀ k ≥ 2,
         ∫ ω, (linftySeminorm (Bool × Bool)
           (qLearningIterate exReward (1 / 2) (fun _ ↦ α_Q) S_b A_b 0 k ω -
             WithLp.toLp 2 (optimalRewardQValue exKernel exReward (1 / 2)))) ^ 2 ∂μb ≤
           3 * (linftySeminorm (Bool × Bool)
             ((0 : EuclideanSpace ℝ (Bool × Bool)) -
               WithLp.toLp 2 (optimalRewardQValue exKernel exReward (1 / 2))) + 1) ^ 2 *
             (1 - (1 - qContractionFactor exKernel exBehavPi (1 / 2)) * α_Q / 2) ^ (k - 2) +
           912 * Real.exp 1 * (3 * linftySeminorm (Bool × Bool)
             (WithLp.toLp 2 (optimalRewardQValue exKernel exReward (1 / 2))) + 1) ^ 2 *
             (Real.log 4 / (1 - qContractionFactor exKernel exBehavPi (1 / 2)) ^ 2) * α_Q * 2) ∧
       (∃ α_V > 0, ∀ k ≥ 3,
         ∫ ω, (linftySeminorm Bool
           (vTraceIterate exReward (1 / 2) exTargetPi exBehavPi 1 2 2 (fun _ ↦ α_V)
             S_b A_b 0 k ω -
             WithLp.toLp 2 (mdpPolicyValue exKernel exReward (1 / 2)
               (vTracePolicyRho exTargetPi exBehavPi 2)))) ^ 2 ∂μb ≤
           3 * (linftySeminorm Bool ((0 : EuclideanSpace ℝ Bool) -
             WithLp.toLp 2 (mdpPolicyValue exKernel exReward (1 / 2)
               (vTracePolicyRho exTargetPi exBehavPi 2))) + 1) ^ 2 *
             (1 - (1 - vTraceContractionFactor exKernel exTargetPi exBehavPi (1 / 2) 1 2 2) *
               α_V / 2) ^ (k - 3) +
           3648 * Real.exp 1 * (linftySeminorm Bool (WithLp.toLp 2 (mdpPolicyValue exKernel exReward
             (1 / 2) (vTracePolicyRho exTargetPi exBehavPi 2))) + 1) ^ 2 *
             (Real.log 2 / (1 - vTraceContractionFactor exKernel exTargetPi exBehavPi
               (1 / 2) 1 2 2) ^ 2) * (2 + 1) ^ 2 * vTraceEta (1 / 2) 1 2 ^ 2 * α_V * 3) ∧
       (∃ α_N > 0, ∀ k ≥ 3,
         ∫ ω, ‖nStepTDIterate exReward (1 / 2) 2 (fun _ ↦ α_N) S_t A_t 0 k ω -
           WithLp.toLp 2 (mdpPolicyValue exKernel exReward (1 / 2) exTargetPi)‖ ^ 2 ∂μt ≤
           nStepTDConstC1 (1 / 2) 0
             (WithLp.toLp 2 (mdpPolicyValue exKernel exReward (1 / 2) exTargetPi)) *
             (1 - (1 - nStepContractionFactor exKernel exTargetPi (1 / 2) 2) * α_N) ^ (k - 3) +
           nStepTDConstC2 (1 / 2)
             (WithLp.toLp 2 (mdpPolicyValue exKernel exReward (1 / 2) exTargetPi)) * (α_N * 3) /
             ((1 - 1 / 2) ^ 2 * (1 - nStepContractionFactor exKernel exTargetPi (1 / 2) 2))) ∧
       (∃ α_L > 0, ∀ k ≥ 18,
         ∫ ω, ‖tdLambdaIterate exReward (1 / 2) (1 / 2) (fun _ ↦ α_L) S_t A_t 0 k ω -
           WithLp.toLp 2 (mdpPolicyValue exKernel exReward (1 / 2) exTargetPi)‖ ^ 2 ∂μt ≤
           tdLambdaConstC1 0
             (WithLp.toLp 2 (mdpPolicyValue exKernel exReward (1 / 2) exTargetPi)) *
             (1 - (1 - tdLambdaContractionFactor exKernel exTargetPi (1 / 2) (1 / 2)
               (tdLambdaTruncLevel (1 / 2) (1 / 2) α_L)) * α_L) ^
               (k - (1 + 2 * tdLambdaTruncLevel (1 / 2) (1 / 2) α_L + 1)) +
           tdLambdaConstC2 (WithLp.toLp 2 (mdpPolicyValue exKernel exReward (1 / 2) exTargetPi)) *
             (α_L * ((1 + tdLambdaTruncLevel (1 / 2) (1 / 2) α_L + 1 : ℕ) : ℝ)) /
             ((1 - 1 / 2 * (1 / 2)) ^ 2 *
               (1 - tdLambdaContractionFactor exKernel exTargetPi (1 / 2) (1 / 2)
                 (tdLambdaTruncLevel (1 / 2) (1 / 2) α_L))))) := by
  let κ₀ : Bool → ℝ := fun _ ↦ 1 / 2
  have hκ₀ : IsProbDist κ₀ := ⟨fun _ ↦ by norm_num, by simp [κ₀]⟩
  obtain ⟨μb, hμb, hTb, _⟩ := exists_canonical_mdpTrajectory isMDPTransitionKernel_exKernel
    isStochasticMatrix_exBehavPi hκ₀
  obtain ⟨μt, hμt, hTt, _⟩ := exists_canonical_mdpTrajectory isMDPTransitionKernel_exKernel
    isStochasticMatrix_exTargetPi hκ₀
  have hγ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hsw_mix_le : ∀ {α : ℝ}, 0 < α → α < 1 / 2 →
      (stepWindowMatrix exKernel exBehavPi 1).mixingTime
        (stepWindowStationary exKernel exBehavPi (qBehaviorStationary exKernel exBehavPi) 1)
        α ≤ 2 := fun hα0 hα_half ↦ by
    have hM : ∀ s s' : Bool,
        mdpPolicyTransitionMatrix exKernel exBehavPi s s' = if s' then 1 / 2 else 1 / 2 :=
      fun _ _ ↦ by rw [exBehavChain_apply]; split_ifs <;> rfl
    have hmx := mixingTime_eq_one_of_const_rows
      (isStochasticMatrix_mdpPolicyTransitionMatrix isMDPTransitionKernel_exKernel
        isStochasticMatrix_exBehavPi)
      (isStationaryMeasure_qBehaviorStationary ex_isQLearningErgodic)
      (isProbDist_qBehaviorStationary ex_isQLearningErgodic)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1) ⟨by norm_num, by norm_num⟩ hM
      hα0 (hα_half.trans_le (le_min le_rfl le_rfl))
    exact (mixingTime_stepWindowMatrix_le isMDPTransitionKernel_exKernel
      isStochasticMatrix_exBehavPi (qBehaviorStationary exKernel exBehavPi) (n := 1) le_rfl
      ⟨1, maxTvDist_le_of_forall hα0.le fun ν hν ↦ by
        have hκ := two_state_stationary_eq
          (isStationaryMeasure_qBehaviorStationary ex_isQLearningErgodic)
          (isProbDist_qBehaviorStationary ex_isQLearningErgodic) (1 / 2) (1 / 2) hM
        have hrow : ν ᵥ* mdpPolicyTransitionMatrix exKernel exBehavPi ^ 1 =
            qBehaviorStationary exKernel exBehavPi := by
          ext s; simp only [pow_one, vecMul, dotProduct, hM, hκ, ← sum_mul, hν.sum_eq_one,
            one_mul]
        rw [hrow, tvDistVec_self]; exact hα0.le⟩).trans_eq (by rw [hmx])
  refine ⟨μb, μt, hμb, hμt, hTb, hTt, ?_, ?_, ?_, ?_, ?_⟩
  · have hd : 2 ≤ Fintype.card (Bool × Bool) := by simp
    have hcard_sw : 2 ≤ Fintype.card (StepWindow Bool Bool 1) := by simp
    let _ : Nontrivial (StepWindow Bool Bool 1) := Fintype.one_lt_card_iff_nontrivial.mp hcard_sw
    have hβ := qContractionFactor_mem_Ioo ex_isQLearningErgodic hγ
    have h1β0 : 0 < 1 - qContractionFactor exKernel exBehavPi (1 / 2) := sub_pos.mpr hβ.2
    obtain ⟨normS, L, θ, ℓ_cs, u_cs, hS, hL, hθ, hℓ, hu, hg, hℓ_le, hu_le, _, hφ₁, _, hφ₂, _, _,
      hφ₃⟩ := exists_linfty_moreau_constants (Bool × Bool) hd hβ
    obtain ⟨_, _, _, _, hMC, _⟩ := hasGeometricTVMixing_qLearningStepWindow ex_isQLearningErgodic
    have hChain := isMarkovChain_trajStepWindow isMDPTransitionKernel_exKernel
      isStochasticMatrix_exBehavPi hTb (n := 1) le_rfl
    have hF := isUniformlyLipschitzBounded_qLearningOp (S := Bool) (A := Bool) exReward_mem_Icc hγ
    have hbarF := isExpectedContraction_expectedOp_qLearningOp ex_isQLearningErgodic exReward hγ
    obtain ⟨α_b, hα_b, hSA⟩ := sa_convergence_constStep
      (fun _ ↦ eq_zero_of_linftySeminorm_eq_zero) hS hθ hL hℓ hu hℓ_le hu_le hg hF hMC hChain
      hbarF hφ₁ hφ₃ (half_pos h1β0) hφ₂ (w := 0) (x₀ := 0) le_rfl
    let α := min (α_b / 2) (1 / 4)
    have hα_pos : 0 < α := lt_min (half_pos hα_b.1) (by norm_num)
    have hα_lt : α < α_b := (min_le_left _ _).trans_lt (half_lt_self hα_b.1)
    have hα_half : α < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    have hw := isAffineBoundedMartingaleDiff_zero (linftySeminorm (Bool × Bool))
      (filtrationShift (Filtration.piLE (X := fun _ : ℕ ↦ Bool × Bool)) 1) μb
      (saIterate (qLearningOp exReward (1 / 2)) (fun _ ↦ α)
        (trajStepWindow (fun k ω ↦ (ω k).2) (fun k ω ↦ (ω (k + 1)).1) 1) 0 0)
    have ht_eq := hsw_mix_le hα_pos hα_half
    have hbd := (hSA α ⟨hα_pos, hα_lt⟩ hw).2
    have hfix := saFixedPoint_expectedOp_qLearningOp_eq ex_isQLearningErgodic exReward hγ
    rw [hfix] at hbd
    set t_α := (stepWindowMatrix exKernel exBehavPi 1).mixingTime
      (stepWindowStationary exKernel exBehavPi (qBehaviorStationary exKernel exBehavPi) 1) α
    refine ⟨α, hα_pos, fun k hk ↦ ?_⟩
    have hpost := hbd k (ht_eq.trans hk)
    have hr_nn : 0 ≤ 1 - (1 - qContractionFactor exKernel exBehavPi (1 / 2)) / 2 * α := by
      nlinarith [hβ.1, hβ.2, hα_pos, hα_half]
    have hpow := pow_le_pow_of_le_one hr_nn (by nlinarith [hβ.1, hβ.2, hα_pos])
      (Nat.sub_le_sub_left ht_eq k)
    have hcard : (Fintype.card (Bool × Bool) : ℝ) = 4 := by norm_num
    rw [hcard] at hpost
    have ht_cast : (t_α : ℝ) ≤ 2 := by exact_mod_cast ht_eq
    have hc1 := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 3 * saConstC1 (linftySeminorm
      (Bool × Bool)) 0 (WithLp.toLp 2 (optimalRewardQValue exKernel exReward (1 / 2)))
      (effLip 2 0) (effBound 1 0) by rw [saConstC1_def]; positivity)
    have hc2 : ((456 * Real.exp 1 * Real.log 4 /
        (1 - qContractionFactor exKernel exBehavPi (1 / 2))) *
        saConstC2 (linftySeminorm (Bool × Bool))
          (WithLp.toLp 2 (optimalRewardQValue exKernel exReward (1 / 2)))
          (effLip 2 0) (effBound 1 0) /
        ((1 - qContractionFactor exKernel exBehavPi (1 / 2)) / 2)) * α * (t_α : ℝ) ≤
        ((456 * Real.exp 1 * Real.log 4 /
          (1 - qContractionFactor exKernel exBehavPi (1 / 2))) *
          saConstC2 (linftySeminorm (Bool × Bool))
            (WithLp.toLp 2 (optimalRewardQValue exKernel exReward (1 / 2)))
            (effLip 2 0) (effBound 1 0) /
          ((1 - qContractionFactor exKernel exBehavPi (1 / 2)) / 2)) * α * 2 := by
      have : 0 ≤ saConstC2 (linftySeminorm (Bool × Bool))
          (WithLp.toLp 2 (optimalRewardQValue exKernel exReward (1 / 2)))
          (effLip 2 0) (effBound 1 0) := by rw [saConstC2_def]; positivity
      have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      gcongr
    linarith
  · have hd : 2 ≤ Fintype.card (Bool × Bool) := by simp
    obtain ⟨α_bar, hα_b, hQ⟩ := qLearning_constStep_threshold ex_isQLearningErgodic hd hTb
      exReward_mem_Icc hγ 0
    let α := min (α_bar / 2) (1 / 4)
    have hα_pos : 0 < α := lt_min (half_pos hα_b.1) (by norm_num)
    have hα_lt : α < α_bar := (min_le_left _ _).trans_lt (half_lt_self hα_b.1)
    have hα_half : α < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    have ht_eq := hsw_mix_le hα_pos hα_half
    refine ⟨α, hα_pos, fun k hk ↦ ?_⟩
    obtain ⟨_, _, hpost⟩ := hQ α ⟨hα_pos, hα_lt⟩
    set t_α := (stepWindowMatrix exKernel exBehavPi 1).mixingTime
      (stepWindowStationary exKernel exBehavPi (qBehaviorStationary exKernel exBehavPi) 1) α
    have hbd := hpost k (ht_eq.trans hk)
    have h1β := qContractionFactor_mem_Ioo ex_isQLearningErgodic hγ
    have hr_nn : 0 ≤ 1 - (1 - qContractionFactor exKernel exBehavPi (1 / 2)) * α / 2 := by
      nlinarith [h1β.1, h1β.2, hα_pos, hα_half]
    have hpow := pow_le_pow_of_le_one hr_nn
      (by nlinarith [h1β.1, h1β.2, hα_pos]) (Nat.sub_le_sub_left ht_eq k)
    have ht_cast : (t_α : ℝ) ≤ 2 := by exact_mod_cast ht_eq
    have hcard : (Fintype.card (Bool × Bool) : ℝ) = 4 := by norm_num
    simp only [map_zero, add_zero] at hbd ⊢
    have hc1 := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ 3 * (linftySeminorm (Bool × Bool) (0 - WithLp.toLp 2
        (optimalRewardQValue exKernel exReward (1 / 2))) + 1) ^ 2 by positivity)
    have hc2 : 912 * Real.exp 1 * (3 * linftySeminorm (Bool × Bool)
        (WithLp.toLp 2 (optimalRewardQValue exKernel exReward (1 / 2))) + 1) ^ 2 *
        (Real.log 4 / (1 - qContractionFactor exKernel exBehavPi (1 / 2)) ^ 2) * α * (t_α : ℝ) ≤
        912 * Real.exp 1 * (3 * linftySeminorm (Bool × Bool)
          (WithLp.toLp 2 (optimalRewardQValue exKernel exReward (1 / 2))) + 1) ^ 2 *
          (Real.log 4 / (1 - qContractionFactor exKernel exBehavPi (1 / 2)) ^ 2) * α * 2 := by
      gcongr
    rw [hcard] at hbd; linarith
  · have hd : 2 ≤ Fintype.card Bool := by simp
    have hβ := vTraceContractionFactor_mem_Ioo (cbar := 1) (rhobar := 2) (n := 2)
      ex_isVTraceErgodic hγ le_rfl (by norm_num) (by norm_num)
    have h1β : 0 < 1 - vTraceContractionFactor exKernel exTargetPi exBehavPi (1 / 2) 1 2 2 :=
      sub_pos.mpr hβ.2
    let η := vTraceEta (1 / 2) 1 2
    let C := (1 - vTraceContractionFactor exKernel exTargetPi exBehavPi (1 / 2) 1 2 2) ^ 2 /
      (7296 * Real.exp 1 * (2 + 1) ^ 2 * η ^ 2 * Real.log (Fintype.card Bool))
    have hC : 0 < C := by
      have : 0 < Real.log (Fintype.card Bool) := Real.log_pos (by norm_num)
      have hη : 1 ≤ η := one_le_vTraceEta (by norm_num) (by norm_num)
      dsimp [C]; positivity
    let α := min (C / 4) (1 / 4)
    have hα_pos : 0 < α := lt_min (by positivity) (by norm_num)
    have ht_eq : (mdpPolicyTransitionMatrix exKernel exBehavPi).mixingTime
        (vTraceStationary exKernel exBehavPi) α = 1 :=
      mixingTime_eq_one_of_const_rows
        (isStochasticMatrix_mdpPolicyTransitionMatrix isMDPTransitionKernel_exKernel
          isStochasticMatrix_exBehavPi)
        (isStationaryMeasure_vTraceStationary ex_isVTraceErgodic)
        (isProbDist_vTraceStationary ex_isVTraceErgodic)
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1) ⟨by norm_num, by norm_num⟩
        (fun _ _ ↦ by rw [exBehavChain_apply]; split_ifs <;> rfl)
        hα_pos ((min_le_right _ _).trans_lt (by norm_num))
    have hstep : α * (((mdpPolicyTransitionMatrix exKernel exBehavPi).mixingTime
        (vTraceStationary exKernel exBehavPi) α + 2 : ℕ) : ℝ) ≤ C := by
      rw [ht_eq]; norm_num; linarith [min_le_left (C / 4) (1 / 4)]
    have hbd := (vTrace_constStep_bound ex_isVTraceErgodic hd hTb exReward_mem_Icc hγ le_rfl
      (by norm_num) (n := 2) (by norm_num) 0 hα_pos hstep).2
    refine ⟨α, hα_pos, fun k hk ↦ ?_⟩
    have hk' := hbd k (by omega)
    rw [ht_eq] at hk'
    simpa [map_zero, add_zero, show (Fintype.card Bool : ℝ) = 2 by norm_num] using hk'
  · have hβ := nStepContractionFactor_mem_Ioo ex_isNStepTDErgodic hγ (n := 2) (by norm_num)
    have h1β : 0 < 1 - nStepContractionFactor exKernel exTargetPi (1 / 2) 2 := sub_pos.mpr hβ.2
    let α := min ((1 - nStepContractionFactor exKernel exTargetPi (1 / 2) 2) / 8208) (1 / 4)
    have hα_pos : 0 < α := lt_min (by positivity) (by norm_num)
    have ht_eq : (mdpPolicyTransitionMatrix exKernel exTargetPi).mixingTime
        (nStepStationary exKernel exTargetPi) α = 1 :=
      mixingTime_eq_one_of_const_rows
        (isStochasticMatrix_mdpPolicyTransitionMatrix isMDPTransitionKernel_exKernel
          isStochasticMatrix_exTargetPi)
        (isStationaryMeasure_nStepStationary ex_isNStepTDErgodic)
        (isProbDist_nStepStationary ex_isNStepTDErgodic)
        (by norm_num : (5 / 12 : ℝ) + 7 / 12 = 1) ⟨by norm_num, by norm_num⟩ exTargetChain_apply
        hα_pos ((min_le_right _ _).trans_lt (by norm_num))
    have hstep : α * (((mdpPolicyTransitionMatrix exKernel exTargetPi).mixingTime
        (nStepStationary exKernel exTargetPi) α + 2 : ℕ) : ℝ) ≤
        (1 - nStepContractionFactor exKernel exTargetPi (1 / 2) 2) / 2052 := by
      rw [ht_eq]; norm_num
      linarith [min_le_left ((1 - nStepContractionFactor exKernel exTargetPi (1 / 2) 2) / 8208)
        (1 / 4)]
    refine ⟨α, hα_pos, fun k hk ↦ ?_⟩
    have hbd := nStepTD_constStep_bound ex_isNStepTDErgodic hTt exReward_mem_Icc hγ (n := 2)
      (by norm_num) hα_pos 0 hstep (k := k) (by omega)
    rw [ht_eq] at hbd; simpa using hbd
  · have hlam : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    let α : ℝ := 1 / 200000
    have hα_pos : 0 < α := by norm_num [α]
    have ht_eq : (mdpPolicyTransitionMatrix exKernel exTargetPi).mixingTime
        (onPolicyStationary exKernel exTargetPi) α = 1 :=
      mixingTime_eq_one_of_const_rows
        (isStochasticMatrix_mdpPolicyTransitionMatrix isMDPTransitionKernel_exKernel
          isStochasticMatrix_exTargetPi)
        (isStationaryMeasure_onPolicyStationary ex_isOnPolicyErgodic)
        (isProbDist_onPolicyStationary ex_isOnPolicyErgodic)
        (by norm_num : (5 / 12 : ℝ) + 7 / 12 = 1) ⟨by norm_num, by norm_num⟩ exTargetChain_apply
        hα_pos (by norm_num [α])
    have hτ : tdLambdaTruncLevel (1 / 2) (1 / 2) α = 8 := by
      rw [tdLambdaTruncLevel_def]
      refine le_antisymm (Nat.sInf_le (by norm_num [α])) (le_csInf
        ⟨8, by norm_num [α]⟩ fun m hm ↦ ?_)
      by_contra! hm8
      have hpow : ((1 / 2 : ℝ) * (1 / 2)) ^ 8 ≤ ((1 / 2 : ℝ) * (1 / 2)) ^ (m + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hm' : ((1 / 2 : ℝ) * (1 / 2)) ^ (m + 1) ≤ α := hm
      linarith [hm', hpow, show α < ((1 / 2 : ℝ) * (1 / 2)) ^ 8 by norm_num [α]]
    have hκ : onPolicyStationary exKernel exTargetPi = fun s ↦ if s then 7 / 12 else 5 / 12 :=
      two_state_stationary_eq (isStationaryMeasure_onPolicyStationary ex_isOnPolicyErgodic)
        (isProbDist_onPolicyStationary ex_isOnPolicyErgodic) (5 / 12) (7 / 12) exTargetChain_apply
    have hKmin : onPolicyMinStationary exKernel exTargetPi = 5 / 12 := by
      change univ.inf' univ_nonempty (onPolicyStationary exKernel exTargetPi) = 5 / 12
      simp only [hκ, Fintype.univ_bool]
      norm_num
    have hstep : α * (((mdpPolicyTransitionMatrix exKernel exTargetPi).mixingTime
        (onPolicyStationary exKernel exTargetPi) α +
          2 * tdLambdaTruncLevel (1 / 2) (1 / 2) α + 1 : ℕ) : ℝ) ≤
        (1 / 782) * (1 - tdLambdaContractionFactor exKernel exTargetPi (1 / 2) (1 / 2)
          (tdLambdaTruncLevel (1 / 2) (1 / 2) α)) * (1 - 1 / 2 * (1 / 2)) ^ 2 := by
      rw [ht_eq, hτ]
      change α * ((1 + 2 * 8 + 1 : ℕ) : ℝ) ≤
        (1 / 782) * (1 - (1 - onPolicyMinStationary exKernel exTargetPi *
          ((1 - (1 / 2 : ℝ)) * (1 - ((1 / 2 : ℝ) * (1 / 2)) ^ (8 + 1)) /
            (1 - (1 / 2 : ℝ) * (1 / 2))))) * (1 - 1 / 2 * (1 / 2)) ^ 2
      rw [hKmin]
      norm_num [α]
    refine ⟨α, hα_pos, fun k hk ↦ ?_⟩
    have hbd := tdLambda_finite_sample_bound ex_isOnPolicyErgodic hTt exReward_mem_Icc hγ hlam
      hα_pos 0 hstep (k := k) (by rw [ht_eq, hτ]; omega)
    rwa [ht_eq] at hbd
end JointNonVacuity

/-! ### 2. Erratum 1: Markovian SA Empty Mixing Window (`t_k = 0`) -/

section Erratum1EmptyWindow

/-- Uniform 2-state transition matrix `P ≡ 1/2` for Erratum 1 (`t_k = 0`). -/
noncomputable def saEx1Mat : Matrix Bool Bool ℝ := Matrix.of fun _ _ ↦ 1 / 2

/-- Uniform stationary distribution `μ_stat ≡ 1/2` for `saEx1Mat`. -/
noncomputable def saEx1Stat : Bool → ℝ := fun _ ↦ 1 / 2

/-- Contractive SA operator `F(x, b) = (1/2)x ± 1` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def saEx1F (x : EuclideanSpace ℝ (Fin 1)) (b : Bool) : EuclideanSpace ℝ (Fin 1) :=
  (1 / 2 : ℝ) • x + WithLp.toLp 2 (fun _ ↦ if b then (1 : ℝ) else -1)

/-- Row-stochasticity of `saEx1Mat`. -/
lemma saEx1_isStochastic : IsStochasticMatrix saEx1Mat :=
  ⟨fun _ _ ↦ by simp [saEx1Mat], fun _ ↦ by simp [saEx1Mat]⟩

private lemma saEx1_isProb : IsProbDist saEx1Stat :=
  ⟨fun _ ↦ by simp [saEx1Stat], by simp [saEx1Stat]⟩

private lemma saEx1_isStat : IsStationaryMeasure saEx1Mat saEx1Stat :=
  (isStationaryMeasure_iff _ _).mpr <| funext fun _ ↦ by
    simp [vecMul, dotProduct, saEx1Mat, saEx1Stat]

private lemma saEx1_maxTv_zero : saEx1Mat.maxTvDist saEx1Stat 0 = 1 / 2 := by
  refine le_antisymm (maxTvDist_le_of_forall (by norm_num) fun ν hν ↦ ?_) ?_
  · rw [pow_zero, vecMul_one, tvDistVec_apply, Fintype.sum_bool]
    have h0 := hν.nonneg false; have h1 := hν.nonneg true
    have hs : ν true + ν false = 1 := by simpa [Fintype.sum_bool] using hν.sum_eq_one
    rw [show saEx1Stat true = 1 / 2 from rfl, show saEx1Stat false = 1 / 2 from rfl]
    rcases le_or_gt (ν true) (1 / 2) with ht | ht <;>
      [rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)];
       rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]] <;> linarith
  · have hν : IsProbDist (fun b : Bool ↦ if b = false then (1 : ℝ) else 0) :=
      ⟨fun b ↦ by cases b <;> norm_num, by simp⟩
    have htv := tvDistVec_vecMul_pow_le_maxTvDist saEx1Mat saEx1Stat 0 hν
    have heq : tvDistVec ((fun b : Bool ↦ if b = false then (1 : ℝ) else 0) ᵥ* saEx1Mat ^ 0)
        saEx1Stat = 1 / 2 := by
      rw [pow_zero, vecMul_one, tvDistVec_apply, Fintype.sum_bool]
      simp [saEx1Stat]; norm_num
    linarith

private lemma saEx1_mixingTime_half : saEx1Mat.mixingTime saEx1Stat (1 / 2) = 0 :=
  Nat.eq_zero_of_le_zero (mixingTime_le_of_le saEx1_maxTv_zero.le)

/-- Compiling counterexample for `\label{con1:stepsize}` (line 752), `\label{le:recursion}`
(line 864), and `\label{thm:main}` (lines 757–767): on `Y = Bool` with `P ≡ 1/2` and `α ≡ 1/2`,
`t_k = 0` makes `IsLiteralStepSeq` hold vacuously (`α_{k,k-1} = 0`), while both the `k = 0`
one-step Moreau inequality (`le:recursion`) and the `k = 1` MSE bound (`thm:main`) fail. -/
theorem sa_erratum_empty_window_counterexample :
    ∃ (μ : Measure (ℕ → Bool)), IsProbabilityMeasure μ ∧
      let Y_seq := fun k (ω : ℕ → Bool) ↦ ω k
      let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ Bool)
      let κ := rowStochastic.toKernel saEx1_isStochastic.toRowStochastic
      let normC := l2Seminorm (Fin 1)
      let x := saIterate saEx1F (fun _ ↦ 1 / 2) Y_seq (fun _ _ ↦ 0) 0
      IsUniformlyLipschitzBounded normC saEx1F 10 1 ∧
      IsExpectedContraction normC (expectedOp saEx1F saEx1Stat) (1 / 2) ∧
      HasGeometricTVMixing saEx1Mat saEx1Stat 1 (1 / 2) ∧
      IsMarkovChain ℱ Y_seq κ μ ∧
      (0 : ℝ) < 1 ∧ IsAffineBoundedMartingaleDiff normC ℱ μ x 0 1 1 ∧
      IsLiteralStepSeq saEx1Mat saEx1Stat (1 / 2) 228 (effLip 10 1) (fun _ ↦ 1 / 2) ∧
      saEx1Mat.mixingTime saEx1Stat (1 / 2) = 0 ∧
      saBurnIn saEx1Mat saEx1Stat (fun _ ↦ 1 / 2) = 0 ∧
      (let xStar := saFixedPoint normC (expectedOp saEx1F saEx1Stat)
       let M := moreauEnvelope normC normC 1
       let c₁ := saConstC1 normC 0 xStar (effLip 10 1) (effBound 1 1)
       (1 - 2 * (1 / 2) * (1 / 2) + 228 * (effLip 10 1) ^ 2 * (1 / 2) *
           windowStepSum (fun _ ↦ 1 / 2) 0 0) * (∫ ω, M (x 0 ω - xStar) ∂μ) +
         228 * saConstC2 normC xStar (effLip 10 1) (effBound 1 1) * (1 / 2) *
           windowStepSum (fun _ ↦ 1 / 2) 0 0 / (2 * (1 + 1 * 1 ^ 2)) <
         ∫ ω, M (x 1 ω - xStar) ∂μ ∧
       1 * c₁ * (∏ _ ∈ Ico 0 1, (1 - (1 / 2) * (1 / 2 : ℝ))) +
         228 * saConstC2 normC xStar (effLip 10 1) (effBound 1 1) * ∑ i ∈ Ico 0 1,
           (1 / 2 : ℝ) * windowStepSum (fun _ ↦ 1 / 2) 0 i *
             ∏ _ ∈ Ico (i + 1) 1, (1 - (1 / 2) * (1 / 2 : ℝ)) <
         ∫ ω, (normC (x 1 ω - xStar)) ^ 2 ∂μ) := by
  let κ := rowStochastic.toKernel saEx1_isStochastic.toRowStochastic
  let ν : Measure Bool := saEx1_isProb.toPMF.toMeasure
  have : IsProbabilityMeasure ν :=
    inferInstanceAs (IsProbabilityMeasure (saEx1_isProb.toPMF.toMeasure))
  let μ := markovChainLaw ν κ
  let normC := l2Seminorm (Fin 1)
  have hF : IsUniformlyLipschitzBounded normC saEx1F 10 1 := by
    refine ⟨by norm_num, by norm_num, fun x₁ x₂ b ↦ ?_, fun b ↦ ?_⟩
    · have hd : saEx1F x₁ b - saEx1F x₂ b = (1 / 2 : ℝ) • (x₁ - x₂) := by
        ext i; simp [saEx1F]; ring
      rw [hd, l2Seminorm_apply, l2Seminorm_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [norm_nonneg (x₁ - x₂)]
    · rw [saEx1F, smul_zero, zero_add, l2Seminorm_apply, EuclideanSpace.norm_eq]
      cases b <;> norm_num
  have hbar_eq (u : EuclideanSpace ℝ (Fin 1)) :
      expectedOp saEx1F saEx1Stat u = (1 / 2 : ℝ) • u := by
    ext i; simp [expectedOp_apply, saEx1Stat, saEx1F]; ring
  have hbarF : IsExpectedContraction normC (expectedOp saEx1F saEx1Stat) (1 / 2) :=
    ⟨by norm_num, by norm_num, fun x₁ x₂ ↦ by
      rw [hbar_eq, hbar_eq, ← smul_sub, l2Seminorm_apply, norm_smul,
        Real.norm_of_nonneg (by norm_num)]; rfl⟩
  have hMC : HasGeometricTVMixing saEx1Mat saEx1Stat 1 (1 / 2) := by
    refine ⟨saEx1_isStochastic, saEx1_isProb, saEx1_isStat, fun ν' hν' hs' ↦ ?_, by norm_num,
      by norm_num, by norm_num, fun k ↦ ?_⟩
    · ext b
      have hb := congr_fun hs' b
      simp only [vecMul, dotProduct, saEx1Mat, Matrix.of_apply] at hb
      rw [← sum_mul, hν'.sum_eq_one, one_mul] at hb
      exact hb.symm
    · cases k with
      | zero => simpa [saEx1_maxTv_zero] using (by norm_num : (1 / 2 : ℝ) ≤ 1)
      | succ m =>
        refine maxTvDist_le_of_forall (by positivity) fun ν' hν' ↦ ?_
        have hr : ν' ᵥ* saEx1Mat ^ (m + 1) = saEx1Stat := by
          ext b; rw [pow_succ, ← vecMul_vecMul]
          change ∑ x, (ν' ᵥ* saEx1Mat ^ m) x * saEx1Mat x b = saEx1Stat b
          simp_rw [show ∀ x, saEx1Mat x b = 1 / 2 from fun _ ↦ rfl]
          rw [← sum_mul, ((saEx1_isStochastic.pow m).vecMul_isProbDist hν').sum_eq_one, one_mul]
          rfl
        rw [hr, tvDistVec_self]; positivity
  have hw : IsAffineBoundedMartingaleDiff normC (Filtration.piLE (X := fun _ : ℕ ↦ Bool)) μ
      (saIterate saEx1F (fun _ ↦ 1 / 2) (fun k ω ↦ ω k) (fun _ _ ↦ 0) 0) 0 1 1 :=
    ⟨isMartingaleDifference_zero _ μ, zero_le_one, zero_le_one, fun _ _ ↦ by
      simp only [Pi.zero_apply, map_zero, one_mul]; exact add_nonneg (apply_nonneg _ _) zero_le_one⟩
  have hlit : IsLiteralStepSeq saEx1Mat saEx1Stat (1 / 2) 228 (effLip 10 1) (fun _ ↦ 1 / 2) :=
    ⟨fun _ ↦ by norm_num, antitone_const, fun k _ ↦ by
      rw [saEx1_mixingTime_half, windowStepSum_zero_left, effLip_def]; norm_num⟩
  have hburn : saBurnIn saEx1Mat saEx1Stat (fun _ ↦ 1 / 2) = 0 :=
    Nat.eq_zero_of_le_zero (Nat.sInf_le (by dsimp; rw [saEx1_mixingTime_half]))
  have hxStar : saFixedPoint normC (expectedOp saEx1F saEx1Stat) = 0 :=
    (hbarF.eq_saFixedPoint (fun _ ↦ eq_zero_of_l2Seminorm_eq_zero)
      (by rw [hbar_eq, smul_zero])).symm
  have hx1 (ω : ℕ → Bool) :
      normC (saIterate saEx1F (fun _ ↦ 1 / 2) (fun k ω' ↦ ω' k) (fun _ _ ↦ 0) 0 1 ω - 0) =
        1 / 2 := by
    rw [saIterate_succ, saIterate_zero, sub_zero, zero_add, sub_zero, saEx1F, smul_zero, zero_add,
      l2Seminorm_apply, norm_smul, Real.norm_of_nonneg (by norm_num), EuclideanSpace.norm_eq]
    cases ω 0 <;> norm_num
  have hM_eq (z : EuclideanSpace ℝ (Fin 1)) :
      moreauEnvelope normC normC 1 z = (1 / 4) * ‖z‖ ^ 2 := by
    refine le_antisymm ?_ (le_csInf ⟨_, 0, trivial, rfl⟩ ?_)
    · have h1 := moreauEnvelope_le_apply normC normC zero_le_one z ((1 / 2 : ℝ) • z)
      rw [show z - (1 / 2 : ℝ) • z = (1 / 2 : ℝ) • z by module, map_smul_eq_mul, l2Seminorm_apply,
        Real.norm_of_nonneg (by norm_num)] at h1
      linarith [h1]
    · rintro _ ⟨u, _, rfl⟩
      have htri : ‖z‖ ≤ normC u + normC (z - u) := by
        dsimp only [normC]; simp only [l2Seminorm_apply]
        simpa [add_sub_cancel] using norm_add_le u (z - u)
      have hsq : ‖z‖ ^ 2 ≤ (normC u + normC (z - u)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg z) htri 2
      nlinarith [sq_nonneg (normC u - normC (z - u))]
  have hM0 : (∫ ω, moreauEnvelope normC normC 1 (saIterate saEx1F (fun _ ↦ 1 / 2)
      (fun k (ω' : ℕ → Bool) ↦ ω' k) (fun _ _ ↦ 0) 0 0 ω - 0) ∂μ) = 0 := by simp [hM_eq]
  have hM1 : (∫ ω, moreauEnvelope normC normC 1 (saIterate saEx1F (fun _ ↦ 1 / 2)
      (fun k (ω' : ℕ → Bool) ↦ ω' k) (fun _ _ ↦ 0) 0 1 ω - 0) ∂μ) = 1 / 16 := by
    have heq : (fun ω : ℕ → Bool ↦ moreauEnvelope normC normC 1 (saIterate saEx1F (fun _ ↦ 1 / 2)
        (fun k (ω' : ℕ → Bool) ↦ ω' k) (fun _ _ ↦ 0) 0 1 ω - 0)) = fun _ ↦ (1 / 16 : ℝ) :=
      funext fun ω ↦ by rw [hM_eq, ← l2Seminorm_apply (Fin 1), hx1 ω]; norm_num
    rw [heq, integral_const, probReal_univ, one_smul]
  have hN1 : (∫ ω, (normC (saIterate saEx1F (fun _ ↦ 1 / 2) (fun k (ω' : ℕ → Bool) ↦ ω' k)
      (fun _ _ ↦ 0) 0 1 ω - 0)) ^ 2 ∂μ) = 1 / 4 := by
    have heq : (fun ω : ℕ → Bool ↦ (normC (saIterate saEx1F (fun _ ↦ 1 / 2)
        (fun k (ω' : ℕ → Bool) ↦ ω' k) (fun _ _ ↦ 0) 0 1 ω - 0)) ^ 2) = fun _ ↦ (1 / 4 : ℝ) :=
      funext fun ω ↦ by rw [hx1 ω]; norm_num
    rw [heq, integral_const, probReal_univ, one_smul]
  refine ⟨μ, inferInstance, hF, hbarF, hMC, isMarkovChain_markovChainLaw ν κ, zero_lt_one, hw,
    hlit, saEx1_mixingTime_half, hburn, ?_, ?_⟩
  · change _ < ∫ ω, moreauEnvelope normC normC 1 _ ∂μ
    rw [hxStar, hM0, hM1]; norm_num [windowStepSum_zero_left]
  · change _ < ∫ ω, (normC _) ^ 2 ∂μ
    rw [hxStar, hN1]
    simp only [saConstC1_def, effLip_def, effBound_def, map_zero, sub_zero, zero_add,
      windowStepSum_zero_left, mul_zero]; norm_num

end Erratum1EmptyWindow

/-! ### 3. Erratum 2: `Theorem B.1 (2)` Missing `α` and `(k + h)^ξ` Exponent (`arXiv.tex` 1378) -/

section Erratum2QLearningPoly

/-- Uniform 2-state, 1-action transition kernel `qEx2P ≡ 1/2` for Erratum 2. -/
noncomputable def qEx2P (_ : Bool) (_ : Fin 1) (_ : Bool) : ℝ := 1 / 2

/-- Deterministic 1-action policy `qEx2Pi ≡ 1` for Erratum 2. -/
def qEx2Pi : Matrix Bool (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

/-- State-indicator reward `qEx2R(true, 0) = 1`, `qEx2R(false, 0) = 0` for Erratum 2. -/
def qEx2R (s : Bool) (_ : Fin 1) : ℝ := if s then 1 else 0

private lemma qEx2_erg : IsQLearningErgodic qEx2P qEx2Pi := by
  have hP : IsMDPTransitionKernel qEx2P :=
    fun _ ↦ ⟨fun _ _ ↦ by simp [qEx2P], fun _ ↦ by simp [qEx2P]⟩
  have hpi : IsStochasticMatrix qEx2Pi :=
    ⟨fun _ _ ↦ by simp [qEx2Pi], fun _ ↦ by simp [qEx2Pi]⟩
  have hM (s s' : Bool) : mdpPolicyTransitionMatrix qEx2P qEx2Pi s s' = 1 / 2 := by
    simp [mdpPolicyTransitionMatrix_apply, qEx2P, qEx2Pi]
  have hia := irred_aperiodic_of_pos (M := mdpPolicyTransitionMatrix qEx2P qEx2Pi)
    fun s s' ↦ by rw [hM]; norm_num
  exact ⟨hP, hpi, fun _ _ ↦ by simp [qEx2Pi], hia.1, hia.2⟩

private lemma qEx2_QStar_eq :
    optimalRewardQValue qEx2P qEx2R (1 / 2) = fun sa ↦ if sa.1 then 3 / 2 else 1 / 2 := by
  refine (eq_optimalRewardQValue_of_fixedPt qEx2_erg.1 qEx2R (by norm_num) (by norm_num) ?_).symm
  ext ⟨s, a⟩
  simp only [bellmanRewardQOp_apply, qEx2P, qEx2R, Fintype.sum_bool]
  have hsup (u : Bool) :
      univ.sup' univ_nonempty (fun _ : Fin 1 ↦ if u then (3 / 2 : ℝ) else 1 / 2) =
        if u then 3 / 2 else 1 / 2 := by simp
  simp only [hsup]
  cases s <;> norm_num

private lemma qEx2_mixingTime_le (δ : ℝ) (hδ : 0 < δ) :
    (stepWindowMatrix qEx2P qEx2Pi 1).mixingTime
      (stepWindowStationary qEx2P qEx2Pi (qBehaviorStationary qEx2P qEx2Pi) 1) δ ≤ 2 := by
  have hM (s s' : Bool) :
      mdpPolicyTransitionMatrix qEx2P qEx2Pi s s' = if s' then 1 / 2 else 1 / 2 := by
    simp [mdpPolicyTransitionMatrix_apply, qEx2P, qEx2Pi]
  have hreach : ∃ t : ℕ, (mdpPolicyTransitionMatrix qEx2P qEx2Pi).maxTvDist
      (qBehaviorStationary qEx2P qEx2Pi) t ≤ δ := ⟨1, maxTvDist_le_of_forall hδ.le fun ν hν ↦ by
    have hκ := two_state_stationary_eq (isStationaryMeasure_qBehaviorStationary qEx2_erg)
      (isProbDist_qBehaviorStationary qEx2_erg) (1 / 2) (1 / 2) hM
    have hrow : ν ᵥ* mdpPolicyTransitionMatrix qEx2P qEx2Pi ^ 1 =
        qBehaviorStationary qEx2P qEx2Pi := by
      ext s; simp only [pow_one, vecMul, dotProduct, hM, hκ, ← sum_mul, hν.sum_eq_one, one_mul]
    rw [hrow, tvDistVec_self]; exact hδ.le⟩
  have h1 : (mdpPolicyTransitionMatrix qEx2P qEx2Pi).mixingTime
      (qBehaviorStationary qEx2P qEx2Pi) δ ≤ 1 := by
    refine mixingTime_le_of_le (maxTvDist_le_of_forall hδ.le fun ν hν ↦ ?_)
    have hκ := two_state_stationary_eq (isStationaryMeasure_qBehaviorStationary qEx2_erg)
      (isProbDist_qBehaviorStationary qEx2_erg) (1 / 2) (1 / 2) hM
    have hrow : ν ᵥ* mdpPolicyTransitionMatrix qEx2P qEx2Pi ^ 1 =
        qBehaviorStationary qEx2P qEx2Pi := by
      ext s; simp only [pow_one, vecMul, dotProduct, hM, hκ, ← sum_mul, hν.sum_eq_one, one_mul]
    rw [hrow, tvDistVec_self]; exact hδ.le
  exact (mixingTime_stepWindowMatrix_le qEx2_erg.1 qEx2_erg.2.1 _ (n := 1) le_rfl hreach).trans
    (by omega)

private lemma sm_qEx2_iterate {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℕ mΩ} {S_seq : ℕ → Ω → Bool} {A_seq : ℕ → Ω → Fin 1}
    (hS : ∀ k, Measurable[𝒢 k] (S_seq k)) (hA : ∀ k, Measurable[𝒢 (k + 1)] (A_seq k))
    (α : ℕ → ℝ) :
    ∀ k : ℕ, StronglyMeasurable[𝒢 k] (qLearningIterate qEx2R (1 / 2) α S_seq A_seq 0 k)
  | 0 => stronglyMeasurable_const
  | k + 1 => by
    have ih := sm_qEx2_iterate hS hA α k
    have hk := ih.mono (𝒢.mono (Nat.le_succ k))
    have hY : Measurable[𝒢 (k + 1)] (trajStepWindow S_seq A_seq 1 k) :=
      ((hS k).mono (𝒢.mono (Nat.le_succ k)) le_rfl).prodMk <|
        (@measurable_pi_iff _ _ _ (𝒢 (k + 1)) _ _).mpr fun i ↦ by
          rw [Subsingleton.elim i 0]; exact (hA k).prodMk (hS (k + 1))
    have hF := isUniformlyLipschitzBounded_qLearningOp (S := Bool) (A := Fin 1) (R := qEx2R)
      (fun s _ ↦ by cases s <;> simp [qEx2R]) (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by norm_num)
    have hterm (y : StepWindow Bool (Fin 1) 1) : StronglyMeasurable[𝒢 (k + 1)] (fun ω ↦
        ({y} : Set (StepWindow Bool (Fin 1) 1)).indicator (fun _ ↦ (1 : ℝ))
          (trajStepWindow S_seq A_seq 1 k ω) •
        qLearningOp qEx2R (1 / 2) (qLearningIterate qEx2R (1 / 2) α S_seq A_seq 0 k ω) y) := by
      have hm1 : Measurable[𝒢 (k + 1)] (fun ω ↦
          ({y} : Set (StepWindow Bool (Fin 1) 1)).indicator (fun _ ↦ (1 : ℝ))
            (trajStepWindow S_seq A_seq 1 k ω)) :=
        (measurable_const.indicator .of_discrete).comp hY
      exact hm1.stronglyMeasurable.smul
        ((hF.continuous_apply (fun _ ↦ eq_zero_of_linftySeminorm_eq_zero) y).measurable.comp
          hk.measurable).stronglyMeasurable
    have hsum (s : Finset (StepWindow Bool (Fin 1) 1)) : StronglyMeasurable[𝒢 (k + 1)]
        (fun ω ↦ ∑ y ∈ s,
          ({y} : Set (StepWindow Bool (Fin 1) 1)).indicator (fun _ ↦ (1 : ℝ))
            (trajStepWindow S_seq A_seq 1 k ω) •
          qLearningOp qEx2R (1 / 2) (qLearningIterate qEx2R (1 / 2) α S_seq A_seq 0 k ω) y) := by
      induction s using Finset.induction_on with
      | empty => simpa using (stronglyMeasurable_const :
          StronglyMeasurable[𝒢 (k + 1)] fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Bool × Fin 1)))
      | insert y s hy ihs => simp_rw [Finset.sum_insert hy]; exact (hterm y).add ihs
    have hFeval : StronglyMeasurable[𝒢 (k + 1)] (fun ω ↦
        qLearningOp qEx2R (1 / 2) (qLearningIterate qEx2R (1 / 2) α S_seq A_seq 0 k ω)
          (trajStepWindow S_seq A_seq 1 k ω)) := by
      have heq : (fun ω ↦ qLearningOp qEx2R (1 / 2)
          (qLearningIterate qEx2R (1 / 2) α S_seq A_seq 0 k ω)
            (trajStepWindow S_seq A_seq 1 k ω)) =
          fun ω ↦ ∑ y : StepWindow Bool (Fin 1) 1,
            ({y} : Set (StepWindow Bool (Fin 1) 1)).indicator (fun _ ↦ (1 : ℝ))
              (trajStepWindow S_seq A_seq 1 k ω) •
            qLearningOp qEx2R (1 / 2) (qLearningIterate qEx2R (1 / 2) α S_seq A_seq 0 k ω) y := by
        ext ω; simp [Set.indicator_apply]
      exact heq ▸ hsum univ
    have hstep : qLearningIterate qEx2R (1 / 2) α S_seq A_seq 0 (k + 1) =
        fun ω ↦ qLearningIterate qEx2R (1 / 2) α S_seq A_seq 0 k ω + α k •
          (qLearningOp qEx2R (1 / 2) (qLearningIterate qEx2R (1 / 2) α S_seq A_seq 0 k ω)
            (trajStepWindow S_seq A_seq 1 k ω) -
            qLearningIterate qEx2R (1 / 2) α S_seq A_seq 0 k ω) := by
      ext ω; rw [qLearningIterate_eq_saIterate, saIterate_succ, qLearningIterate_eq_saIterate]
      simp
    rw [hstep]
    exact hk.add ((hFeval.sub hk).const_smul (α k))

private lemma qEx2_int {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒢 : Filtration ℕ mΩ} {S_seq : ℕ → Ω → Bool} {A_seq : ℕ → Ω → Fin 1}
    (hT : IsMDPTrajectory qEx2P qEx2Pi 𝒢 S_seq A_seq μ) {h : ℝ} (_hh : 0 < h) (k : ℕ) :
    Integrable (fun ω ↦ (linftySeminorm (Bool × Fin 1) (qLearningIterate qEx2R (1 / 2)
      (polyStepSeq 1 h (1 / 4)) S_seq A_seq 0 k ω -
        WithLp.toLp 2 (optimalRewardQValue qEx2P qEx2R (1 / 2)))) ^ 2) μ := by
  have hChain := isMarkovChain_trajStepWindow qEx2_erg.1 qEx2_erg.2.1 hT (n := 1) le_rfl
  have hF := isUniformlyLipschitzBounded_qLearningOp (S := Bool) (A := Fin 1) (R := qEx2R)
    (fun s _ ↦ by cases s <;> simp [qEx2R]) (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by norm_num)
  have hw := isAffineBoundedMartingaleDiff_zero (linftySeminorm (Bool × Fin 1))
    (filtrationShift 𝒢 1) μ (saIterate (qLearningOp qEx2R (1 / 2)) (polyStepSeq 1 h (1 / 4))
      (trajStepWindow S_seq A_seq 1) 0 0)
  obtain ⟨M, _, hM⟩ := hF.exists_seminorm_saIterate_le (polyStepSeq 1 h (1 / 4))
    (trajStepWindow S_seq A_seq 1) hw.2.1 hw.2.2.1 hw.2.2.2 k
  have hQeq (ω) := qLearningIterate_eq_saIterate qEx2R (1 / 2) (polyStepSeq 1 h (1 / 4)) S_seq A_seq
    0 k ω
  have hsm : StronglyMeasurable (fun ω ↦ qLearningIterate qEx2R (1 / 2) (polyStepSeq 1 h (1 / 4))
      S_seq A_seq 0 k ω - WithLp.toLp 2 (optimalRewardQValue qEx2P qEx2R (1 / 2))) := by
    simp_rw [hQeq]
    exact ((hF.stronglyMeasurable_saIterate (fun _ ↦ eq_zero_of_linftySeminorm_eq_zero) _
      hChain.adapted hw.1.stronglyMeasurable_succ 0 k).mono ((filtrationShift 𝒢 1).le k)).sub
      stronglyMeasurable_const
  have hc : Continuous (linftySeminorm (Bool × Fin 1)) := (LipschitzWith.of_dist_le_mul (K := 1)
    fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
      have ha := map_add_le_add (linftySeminorm (Bool × Fin 1)) (x - y) y
      have hb := map_add_le_add (linftySeminorm (Bool × Fin 1)) (y - x) x
      rw [sub_add_cancel] at ha hb; rw [map_sub_rev] at hb
      have hxy : linftySeminorm (Bool × Fin 1) (x - y) ≤ ‖x - y‖ :=
        (linftySeminorm_le_iff (norm_nonneg _)).mpr fun i ↦ by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
      exact ⟨by linarith, by linarith⟩).continuous
  let QStar : EuclideanSpace ℝ (Bool × Fin 1) :=
    WithLp.toLp 2 (optimalRewardQValue qEx2P qEx2R (1 / 2))
  refine Integrable.of_bound ((hc.pow 2).comp_stronglyMeasurable hsm).aestronglyMeasurable
    ((M + linftySeminorm (Bool × Fin 1) QStar) ^ 2) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hbd : linftySeminorm (Bool × Fin 1)
      (qLearningIterate qEx2R (1 / 2) (polyStepSeq 1 h (1 / 4)) S_seq A_seq 0 k ω - QStar) ≤
      M + linftySeminorm (Bool × Fin 1) QStar := by
    rw [hQeq ω]; exact (map_sub_le_add (linftySeminorm (Bool × Fin 1)) _ _).trans (add_le_add (hM ω)
      le_rfl)
  exact pow_le_pow_left₀ (apply_nonneg _ _) hbd 2

private lemma qEx2_pair_lb {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ mΩ} {S_seq : ℕ → Ω → Bool}
    {A_seq : ℕ → Ω → Fin 1} (hT : IsMDPTrajectory qEx2P qEx2Pi 𝒢 S_seq A_seq μ) {h : ℝ}
    (hh : 0 < h) {k : ℕ} (hk : 1 ≤ k) :
    let α := polyStepSeq 1 h (1 / 4)
    let Q := qLearningIterate qEx2R (1 / 2) α S_seq A_seq 0
    let QStar : EuclideanSpace ℝ (Bool × Fin 1) :=
      WithLp.toLp 2 (optimalRewardQValue qEx2P qEx2R (1 / 2))
    (α k) ^ 2 / 64 ≤
      ∫ ω, (linftySeminorm (Bool × Fin 1) (Q k ω - QStar)) ^ 2 ∂μ +
        ∫ ω, (linftySeminorm (Bool × Fin 1) (Q (k + 1) ω - QStar)) ^ 2 ∂μ := by
  intro α Q QStar
  have hF := isUniformlyLipschitzBounded_qLearningOp (S := Bool) (A := Fin 1) (R := qEx2R)
    (fun s _ ↦ by cases s <;> simp [qEx2R]) (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by norm_num)
  have hw := isAffineBoundedMartingaleDiff_zero (linftySeminorm (Bool × Fin 1))
    (filtrationShift 𝒢 1) μ (saIterate (qLearningOp qEx2R (1 / 2)) α
      (trajStepWindow S_seq A_seq 1) 0 0)
  obtain ⟨M, _, hM⟩ := hF.exists_seminorm_saIterate_le α (trajStepWindow S_seq A_seq 1)
    hw.2.1 hw.2.2.1 hw.2.2.2 k
  have hQk_bd ω : linftySeminorm (Bool × Fin 1) (Q k ω) ≤ M := by
    dsimp [Q]; rw [qLearningIterate_eq_saIterate]; exact hM ω
  have hsmQ := sm_qEx2_iterate hT.1 hT.2.1 α k
  let val (s' : Bool) (ω : Ω) : ℝ := (Q k ω).ofLp (S_seq k ω, 0) +
    α k * (qEx2R (S_seq k ω) 0 + (1 / 2 : ℝ) * (Q k ω).ofLp (s', 0) -
      (Q k ω).ofLp (S_seq k ω, 0)) - QStar.ofLp (S_seq k ω, 0)
  have hval_sm (s' : Bool) : StronglyMeasurable[𝒢 k] (fun ω ↦ (val s' ω) ^ 2) := by
    have hq (b : Bool) : StronglyMeasurable[𝒢 k] (fun ω ↦ (Q k ω).ofLp (b, 0)) :=
      ((PiLp.continuous_apply 2 (fun _ : Bool × Fin 1 ↦ ℝ) (b, 0)).measurable.comp
        hsmQ.measurable).stronglyMeasurable
    have hqS : StronglyMeasurable[𝒢 k] (fun ω ↦ (Q k ω).ofLp (S_seq k ω, 0)) := by
      have heq : (fun ω ↦ (Q k ω).ofLp (S_seq k ω, 0)) =
          fun ω ↦ if S_seq k ω then (Q k ω).ofLp (true, 0) else (Q k ω).ofLp (false, 0) := by
        ext ω; cases S_seq k ω <;> rfl
      exact heq ▸ StronglyMeasurable.ite ((MeasurableSet.of_discrete (s := {true})).preimage
        (hT.1 k)) (hq true) (hq false)
    have hrS : StronglyMeasurable[𝒢 k] (fun ω ↦ qEx2R (S_seq k ω) 0) :=
      ((Measurable.of_discrete (f := fun s ↦ qEx2R s 0)).comp (hT.1 k)).stronglyMeasurable
    have hqsS : StronglyMeasurable[𝒢 k] (fun ω ↦ QStar.ofLp (S_seq k ω, 0)) :=
      ((Measurable.of_discrete (f := fun s ↦ QStar.ofLp (s, 0))).comp (hT.1 k)).stronglyMeasurable
    exact (((hqS.add (((hrS.add ((hq s').const_mul _)).sub hqS).const_smul (α k))).sub hqsS).pow
      2)
  have hval_bd (s' : Bool) : ∃ C : ℝ, ∀ ω, |(val s' ω) ^ 2| ≤ C := by
    refine ⟨(M + |α k| * (1 + (1 / 2) * M + M) + 3 / 2) ^ 2, fun ω ↦ ?_⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    have hb1 : |(Q k ω).ofLp (S_seq k ω, 0)| ≤ M :=
      (abs_ofLp_le_linftySeminorm (Q k ω) _).trans (hQk_bd ω)
    have hb2 : |(Q k ω).ofLp (s', 0)| ≤ M := (abs_ofLp_le_linftySeminorm (Q k ω) _).trans (hQk_bd ω)
    have hr : |qEx2R (S_seq k ω) 0| ≤ 1 := by cases S_seq k ω <;> norm_num [qEx2R]
    have hqs : |QStar.ofLp (S_seq k ω, 0)| ≤ 3 / 2 := by
      change |(WithLp.toLp 2 (optimalRewardQValue qEx2P qEx2R (1 / 2))).ofLp (S_seq k ω, 0)| ≤
        3 / 2
      rw [WithLp.ofLp_toLp, qEx2_QStar_eq]
      cases S_seq k ω <;> norm_num
    have hab : |val s' ω| ≤ M + |α k| * (1 + (1 / 2) * M + M) + 3 / 2 := by
      dsimp [val]
      have h1 : |qEx2R (S_seq k ω) 0 + (1 / 2 : ℝ) * (Q k ω).ofLp (s', 0) -
          (Q k ω).ofLp (S_seq k ω, 0)| ≤ 1 + (1 / 2) * M + M := by
        have htri := abs_sub (qEx2R (S_seq k ω) 0 + (1 / 2 : ℝ) * (Q k ω).ofLp (s', 0))
          ((Q k ω).ofLp (S_seq k ω, 0))
        have htri2 := abs_add_le (qEx2R (S_seq k ω) 0) ((1 / 2 : ℝ) * (Q k ω).ofLp (s', 0))
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri2; linarith
      have htri3 := abs_sub
        ((Q k ω).ofLp (S_seq k ω, 0) + α k *
          (qEx2R (S_seq k ω) 0 + (1 / 2 : ℝ) * (Q k ω).ofLp (s', 0) -
            (Q k ω).ofLp (S_seq k ω, 0)))
        (QStar.ofLp (S_seq k ω, 0))
      have htri4 := abs_add_le ((Q k ω).ofLp (S_seq k ω, 0))
        (α k * (qEx2R (S_seq k ω) 0 + (1 / 2 : ℝ) * (Q k ω).ofLp (s', 0) -
          (Q k ω).ofLp (S_seq k ω, 0)))
      rw [abs_mul] at htri4
      linarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (α k))]
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
  let ind (s' : Bool) : Ω → ℝ := ({ω | A_seq k ω = 0 ∧ S_seq (k + 1) ω = s'}).indicator 1
  have hind_m (s' : Bool) : MeasurableSet ({ω | A_seq k ω = 0 ∧ S_seq (k + 1) ω = s'}) :=
    ((𝒢.le _) _ ((MeasurableSet.of_discrete (s := {0})).preimage (hT.2.1 k))).inter
      ((𝒢.le _) _ ((MeasurableSet.of_discrete (s := {s'})).preimage (hT.1 (k + 1))))
  have hind_int (s' : Bool) : Integrable (ind s') μ :=
    (integrable_const (1 : ℝ)).indicator (hind_m s')
  have hprod_int (s' : Bool) : Integrable (fun ω ↦ (val s' ω) ^ 2 * ind s' ω) μ := by
    obtain ⟨C, hC⟩ := hval_bd s'
    exact (hind_int s').bdd_mul ((hval_sm s').mono (𝒢.le k)).aestronglyMeasurable
      (Eventually.of_forall hC)
  have hce_s (s' : Bool) :
      μ[fun ω ↦ (val s' ω) ^ 2 * ind s' ω | 𝒢 k] =ᵐ[μ] fun ω ↦ (val s' ω) ^ 2 * (1 / 2 : ℝ) := by
    filter_upwards
      [condExp_mul_of_stronglyMeasurable_left (hval_sm s') (hprod_int s') (hind_int s'),
       hT.2.2 k 0 s'] with ω h1 h2
    rw [Pi.mul_apply] at h1
    change μ[(fun x ↦ (val s' x) ^ 2) * ind s' | 𝒢 k] ω = _
    rw [h1, h2]; simp [qEx2Pi, qEx2P]
  have hint_eq (s' : Bool) :
      ∫ ω, (val s' ω) ^ 2 * ind s' ω ∂μ = ∫ ω, (val s' ω) ^ 2 * (1 / 2 : ℝ) ∂μ := by
    rw [← integral_condExp (𝒢.le k), integral_congr_ae (hce_s s')]
  have hnext_le (ω : Ω) :
      (val true ω) ^ 2 * ind true ω + (val false ω) ^ 2 * ind false ω ≤
        (linftySeminorm (Bool × Fin 1) (Q (k + 1) ω - QStar)) ^ 2 := by
    have ha0 : A_seq k ω = 0 := Subsingleton.elim _ _
    have hcoord : (Q (k + 1) ω - QStar).ofLp (S_seq k ω, 0) =
        val (S_seq (k + 1) ω) ω := by
      dsimp only [Q, val]
      rw [WithLp.ofLp_sub, Pi.sub_apply, qLearningIterate_succ, WithLp.ofLp_toLp]
      simp [ha0, qTemporalDiff_apply]
    have hlhs : (val true ω) ^ 2 * ind true ω + (val false ω) ^ 2 * ind false ω =
        (val (S_seq (k + 1) ω) ω) ^ 2 := by
      cases hs : S_seq (k + 1) ω <;> simp [ind, ha0, hs]
    rw [hlhs, ← hcoord, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_ofLp_le_linftySeminorm _ _) 2
  have h12 : (∫ ω, (val true ω) ^ 2 * (1 / 2 : ℝ) ∂μ) + ∫ ω, (val false ω) ^ 2 * (1 / 2 : ℝ) ∂μ ≤
      ∫ ω, (linftySeminorm (Bool × Fin 1) (Q (k + 1) ω - QStar)) ^ 2 ∂μ := by
    rw [← hint_eq true, ← hint_eq false, ← integral_add (hprod_int true) (hprod_int false)]
    exact integral_mono ((hprod_int true).add (hprod_int false)) (qEx2_int hT hh (k + 1)) hnext_le
  have hint_val (s' : Bool) : Integrable (fun ω ↦ (val s' ω) ^ 2 * (1 / 2 : ℝ)) μ := by
    obtain ⟨C, hC⟩ := hval_bd s'
    exact Integrable.of_bound
      ((((hval_sm s').mono (𝒢.le k)).mul_const _).aestronglyMeasurable) (C * (1 / 2))
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact mul_le_mul_of_nonneg_right (hC ω) (by norm_num))
  have hα_pos : 0 < α k := polyStepSeq_pos one_pos hh (1 / 4) k
  have hα_le1 : α k ≤ 1 := by
    dsimp only [α]
    rw [polyStepSeq_apply]; refine div_le_one_of_le₀ ?_ (by positivity)
    exact Real.one_le_rpow (by linarith [(show (1 : ℝ) ≤ k by exact_mod_cast hk)]) (by norm_num)
  have hpt_lb (ω : Ω) :
      (α k) ^ 2 / 64 ≤ (linftySeminorm (Bool × Fin 1) (Q k ω - QStar)) ^ 2 +
        ((val true ω) ^ 2 * (1 / 2 : ℝ) + (val false ω) ^ 2 * (1 / 2 : ℝ)) := by
    by_cases hd : 1 / 4 ≤ linftySeminorm (Bool × Fin 1) (Q k ω - QStar)
    · have hsq : (1 / 16 : ℝ) ≤ (linftySeminorm (Bool × Fin 1) (Q k ω - QStar)) ^ 2 :=
        (by norm_num : (1 / 16 : ℝ) = (1 / 4) ^ 2).symm ▸ pow_le_pow_left₀ (by norm_num) hd 2
      have hα2 : (α k) ^ 2 / 64 ≤ 1 / 16 := by nlinarith [sq_nonneg (α k)]
      have hnn : 0 ≤ (val true ω) ^ 2 * (1 / 2 : ℝ) + (val false ω) ^ 2 * (1 / 2 : ℝ) := by
        positivity
      linarith
    · push Not at hd
      have ht : |(Q k ω - QStar).ofLp (true, 0)| < 1 / 4 :=
        (abs_ofLp_le_linftySeminorm (Q k ω - QStar) (true, 0)).trans_lt hd
      have hf : |(Q k ω - QStar).ofLp (false, 0)| < 1 / 4 :=
        (abs_ofLp_le_linftySeminorm (Q k ω - QStar) (false, 0)).trans_lt hd
      have hqs_diff : QStar.ofLp (true, 0) - QStar.ofLp (false, 0) = 1 := by
        change optimalRewardQValue qEx2P qEx2R (1 / 2) (true, 0) -
          optimalRewardQValue qEx2P qEx2R (1 / 2) (false, 0) = 1
        rw [qEx2_QStar_eq]; norm_num
      have hq_diff : (Q k ω).ofLp (true, 0) - (Q k ω).ofLp (false, 0) =
          1 + (Q k ω - QStar).ofLp (true, 0) - (Q k ω - QStar).ofLp (false, 0) := by
        simp only [WithLp.ofLp_sub, Pi.sub_apply]; linarith
      have hge_half : 1 / 2 ≤ |(Q k ω).ofLp (true, 0) - (Q k ω).ofLp (false, 0)| := by
        rw [hq_diff]; linarith [abs_lt.mp ht, abs_lt.mp hf, le_abs_self (1 + (Q k ω - QStar).ofLp
          (true, 0) - (Q k ω - QStar).ofLp (false, 0))]
      have hv_diff : val true ω - val false ω =
          (α k / 2) * ((Q k ω).ofLp (true, 0) - (Q k ω).ofLp (false, 0)) := by
        dsimp [val]; ring
      have hv_sq : (α k) ^ 2 / 64 ≤ ((val true ω - val false ω) ^ 2) / 4 := by
        have hge_sq : (1 / 2 : ℝ) ^ 2 ≤
            ((Q k ω).ofLp (true, 0) - (Q k ω).ofLp (false, 0)) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (by norm_num) hge_half 2
        rw [hv_diff, mul_pow]
        nlinarith [hge_sq, sq_nonneg (α k)]
      have havg : (val true ω - val false ω) ^ 2 / 4 ≤
          (val true ω) ^ 2 * (1 / 2 : ℝ) + (val false ω) ^ 2 * (1 / 2 : ℝ) := by
        nlinarith [sq_nonneg (val true ω + val false ω)]
      linarith [sq_nonneg (linftySeminorm (Bool × Fin 1) (Q k ω - QStar))]
  have hint_pt := integral_mono (integrable_const _)
    ((qEx2_int hT hh k).add ((hint_val true).add (hint_val false))) hpt_lb
  have hadd1 := integral_add (qEx2_int hT hh k) ((hint_val true).add (hint_val false))
  have hadd2 := integral_add (hint_val true) (hint_val false)
  rw [integral_const, probReal_univ, one_smul] at hint_pt
  change _ ≤ ∫ ω, (linftySeminorm (Bool × Fin 1) (Q k ω - QStar)) ^ 2 +
    (val true ω ^ 2 * (1 / 2 : ℝ) + val false ω ^ 2 * (1 / 2 : ℝ)) ∂μ at hint_pt
  dsimp only [Q, QStar, Pi.add_apply] at hadd1 hadd2 hint_pt
  rw [hadd1, hadd2] at hint_pt
  dsimp only [Q, QStar] at h12
  linarith

/-- Compiling counterexample for `\label{thm:Q1}` (2) (`arXiv.tex` line 1378): on the 2-state,
1-action uniform MDP `(qEx2P, qEx2Pi, qEx2R, γ = 1/2)` with polynomial step size `ξ = 1/4`,
`α₀ = 1`, `Q₀ = 0`, for every `h > 0` and every `K₁' : ℝ`, there exists `k ≥ K₁'` where the
literal `arXiv.tex` line 1378 bound is strictly smaller than `𝔼[‖Q_k - Q*‖_∞^2]`. -/
theorem qEx2_polyStep_counterexample :
    ∃ μ : Measure (ℕ → Fin 1 × Bool), IsProbabilityMeasure μ ∧
      let S_seq := fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω k).2
      let A_seq := fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω (k + 1)).1
      let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ Fin 1 × Bool)
      IsQLearningErgodic qEx2P qEx2Pi ∧
      IsMDPTrajectory qEx2P qEx2Pi ℱ S_seq A_seq μ ∧
      let β₁ := qContractionFactor qEx2P qEx2Pi (1 / 2)
      let QStar : EuclideanSpace ℝ (Bool × Fin 1) :=
        WithLp.toLp 2 (optimalRewardQValue qEx2P qEx2R (1 / 2))
      let cQ1' := 3 * (linftySeminorm (Bool × Fin 1) (0 - QStar) +
        linftySeminorm (Bool × Fin 1) 0 + 1) ^ 2
      let cQ2' := 3648 * Real.exp 1 * (3 * linftySeminorm (Bool × Fin 1) QStar + 1) ^ 2
      ∀ h > (0 : ℝ), ∀ K₁' : ℝ, ∃ k : ℕ, K₁' ≤ (k : ℝ) ∧
        let α := polyStepSeq 1 h (1 / 4)
        let t_k := (stepWindowMatrix qEx2P qEx2Pi 1).mixingTime
          (stepWindowStationary qEx2P qEx2Pi (qBehaviorStationary qEx2P qEx2Pi) 1) (α k)
        cQ1' * Real.exp (-((1 - β₁) * 1 / (2 * (1 - (1 / 4 : ℝ)))) *
            (((k : ℝ) + h) ^ (1 - (1 / 4 : ℝ)) - (K₁' + h) ^ (1 - (1 / 4 : ℝ)))) +
          cQ2' * (Real.log (Fintype.card (Bool × Fin 1)) / (1 - β₁) ^ 2) *
            ((t_k : ℝ) / ((k : ℝ) + h)) <
          ∫ ω, (linftySeminorm (Bool × Fin 1)
            (qLearningIterate qEx2R (1 / 2) α S_seq A_seq 0 k ω - QStar)) ^ 2 ∂μ := by
  let κ₀ : Bool → ℝ := fun _ ↦ 1 / 2
  have hκ₀ : IsProbDist κ₀ := ⟨fun _ ↦ by norm_num, by simp [κ₀]⟩
  obtain ⟨μ, hμ, hT, _⟩ := exists_canonical_mdpTrajectory qEx2_erg.1 qEx2_erg.2.1 hκ₀
  let S_seq := fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω k).2
  let A_seq := fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω (k + 1)).1
  refine ⟨μ, hμ, qEx2_erg, hT, fun h hh K₁' ↦ ?_⟩
  set β₁ := qContractionFactor qEx2P qEx2Pi (1 / 2)
  set QStar : EuclideanSpace ℝ (Bool × Fin 1) :=
    WithLp.toLp 2 (optimalRewardQValue qEx2P qEx2R (1 / 2))
  set cQ1' := 3 * (linftySeminorm (Bool × Fin 1) (0 - QStar) +
    linftySeminorm (Bool × Fin 1) 0 + 1) ^ 2
  set cQ2' := 3648 * Real.exp 1 * (3 * linftySeminorm (Bool × Fin 1) QStar + 1) ^ 2
  have hγ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hβ := qContractionFactor_mem_Ioo qEx2_erg hγ
  have h1β : 0 < 1 - β₁ := sub_pos.mpr hβ.2
  let r : ℝ := (1 - β₁) * 1 / (2 * (1 - (1 / 4 : ℝ)))
  have hr : 0 < r := by dsimp [r]; positivity
  let C₁ : ℝ := 2 * cQ1' * Real.exp (r * (K₁' + h) ^ (1 - (1 / 4 : ℝ))) / r ^ 2
  let C₂ : ℝ := 2 * cQ2' * (Real.log (Fintype.card (Bool × Fin 1)) / (1 - β₁) ^ 2)
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁, cQ1']; positivity
  have hC₂ : 0 ≤ C₂ := by
    have : 0 ≤ Real.log (Fintype.card (Bool × Fin 1)) := Real.log_nonneg (by norm_num)
    dsimp [C₂, cQ2']; positivity
  let N : ℕ := max 1 (max ⌈K₁'⌉₊ ⌈(128 * (C₁ + C₂) + 1) ^ 2⌉₊)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hNK : K₁' ≤ (N : ℝ) := (Nat.le_ceil K₁').trans
    (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hNC : (128 * (C₁ + C₂) + 1) ^ 2 ≤ (N : ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hbound (m : ℕ) (hm : N ≤ m) :
      let α := polyStepSeq 1 h (1 / 4)
      let t_m := (stepWindowMatrix qEx2P qEx2Pi 1).mixingTime
        (stepWindowStationary qEx2P qEx2Pi (qBehaviorStationary qEx2P qEx2Pi) 1) (α m)
      cQ1' * Real.exp (-r * (((m : ℝ) + h) ^ (1 - (1 / 4 : ℝ)) - (K₁' + h) ^ (1 - (1 / 4 : ℝ)))) +
          cQ2' * (Real.log (Fintype.card (Bool × Fin 1)) / (1 - β₁) ^ 2) *
            ((t_m : ℝ) / ((m : ℝ) + h)) < (α N) ^ 2 / 128 := by
    intro α t_m
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + h := by
      have : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
      linarith [(show (1 : ℝ) ≤ N by exact_mod_cast hN1)]
    have hNu : ((N : ℝ) + h) ≤ (m : ℝ) + h := by
      have : (N : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith
    have hN1_real : (1 : ℝ) ≤ (N : ℝ) + h :=
      by linarith [(show (1 : ℝ) ≤ N by exact_mod_cast hN1)]
    have hm_pos : 0 < (m : ℝ) + h := by positivity
    have hx_nn : 0 ≤ r * ((m : ℝ) + h) ^ (1 - (1 / 4 : ℝ)) := by positivity
    have hexp_ge : (r * ((m : ℝ) + h) ^ (1 - (1 / 4 : ℝ))) ^ 2 / 2 ≤
        Real.exp (r * ((m : ℝ) + h) ^ (1 - (1 / 4 : ℝ))) := by
      have hs := Real.sum_le_exp_of_nonneg hx_nn 3
      have hval : ∑ i ∈ range 3, (r * ((m : ℝ) + h) ^ (1 - (1 / 4 : ℝ))) ^ i / (i.factorial : ℝ) =
          1 + r * ((m : ℝ) + h) ^ (1 - (1 / 4 : ℝ)) +
            (r * ((m : ℝ) + h) ^ (1 - (1 / 4 : ℝ))) ^ 2 / 2 := by
        simp [Finset.sum_range_succ, Nat.factorial]
      linarith
    have hrpow_sq : (m : ℝ) + h ≤ (((m : ℝ) + h) ^ (1 - (1 / 4 : ℝ))) ^ 2 := by
      have hpow_eq : (((m : ℝ) + h) ^ (1 - (1 / 4 : ℝ))) ^ 2 = ((m : ℝ) + h) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hm_pos.le]; norm_num
      rw [hpow_eq]; simpa using Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    have hexp_inv : Real.exp (-(r * ((m : ℝ) + h) ^ (1 - (1 / 4 : ℝ)))) ≤
        2 / (r ^ 2 * ((m : ℝ) + h)) := by
      rw [Real.exp_neg, ← one_div]
      refine (one_div_le_one_div_of_le (by positivity) hexp_ge).trans ?_
      rw [one_div_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hrpow_sq (sq_nonneg r))
    have ht1 : cQ1' * Real.exp (-r * (((m : ℝ) + h) ^ (1 - (1 / 4 : ℝ)) -
        (K₁' + h) ^ (1 - (1 / 4 : ℝ)))) ≤ C₁ / ((m : ℝ) + h) := by
      rw [show -r * (((m : ℝ) + h) ^ (1 - (1 / 4 : ℝ)) - (K₁' + h) ^ (1 - (1 / 4 : ℝ))) =
          r * (K₁' + h) ^ (1 - (1 / 4 : ℝ)) + -(r * ((m : ℝ) + h) ^ (1 - (1 / 4 : ℝ))) by ring,
        Real.exp_add, ← mul_assoc]
      have hnn : 0 ≤ cQ1' * Real.exp (r * (K₁' + h) ^ (1 - (1 / 4 : ℝ))) := by
        dsimp [cQ1']; positivity
      exact (mul_le_mul_of_nonneg_left hexp_inv hnn).trans_eq (by dsimp [C₁]; field_simp)
    have htm_le : (t_m : ℝ) ≤ 2 := by
      exact_mod_cast qEx2_mixingTime_le (α m) (polyStepSeq_pos one_pos hh (1 / 4) m)
    have ht2 : cQ2' * (Real.log (Fintype.card (Bool × Fin 1)) / (1 - β₁) ^ 2) *
        ((t_m : ℝ) / ((m : ℝ) + h)) ≤ C₂ / ((m : ℝ) + h) := by
      have hnn : 0 ≤ cQ2' * (Real.log (Fintype.card (Bool × Fin 1)) / (1 - β₁) ^ 2) := by
        have : 0 ≤ Real.log (Fintype.card (Bool × Fin 1)) := Real.log_nonneg (by norm_num)
        dsimp [cQ2']; positivity
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htm_le hm_pos.le)
        hnn).trans_eq (by dsimp [C₂]; ring)
    have hsum_le : (C₁ + C₂) / ((m : ℝ) + h) ≤ (C₁ + C₂) / ((N : ℝ) + h) :=
      div_le_div_of_nonneg_left (add_nonneg hC₁ hC₂) (by positivity) hNu
    have hsq_N : 128 * (C₁ + C₂) < ((N : ℝ) + h) ^ (1 / 2 : ℝ) := by
      have hlt : (128 * (C₁ + C₂)) ^ 2 < (N : ℝ) + h := by
        have hpos : 0 ≤ 128 * (C₁ + C₂) := by positivity
        nlinarith
      rw [← Real.sqrt_eq_rpow]
      exact Real.lt_sqrt_of_sq_lt hlt
    have hα_eq : (α N) ^ 2 / 128 = 1 / (128 * ((N : ℝ) + h) ^ (1 / 2 : ℝ)) := by
      dsimp only [α]
      rw [polyStepSeq_apply, one_div, inv_pow, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (by positivity), show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num]
      ring
    have hlt_rhs : (C₁ + C₂) / ((N : ℝ) + h) < 1 / (128 * ((N : ℝ) + h) ^ (1 / 2 : ℝ)) := by
      have hrp : ((N : ℝ) + h) ^ (1 / 2 : ℝ) * ((N : ℝ) + h) ^ (1 / 2 : ℝ) = (N : ℝ) + h := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      have hp0 : 0 < ((N : ℝ) + h) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_lt_mul_of_pos_right hsq_N hp0]
    linarith [add_le_add ht1 ht2, (add_div C₁ C₂ ((m : ℝ) + h)).symm]
  have hpair := qEx2_pair_lb hT hh hN1
  rcases le_or_gt ((polyStepSeq 1 h (1 / 4) N) ^ 2 / 128)
      (∫ ω, (linftySeminorm (Bool × Fin 1) (qLearningIterate qEx2R (1 / 2)
        (polyStepSeq 1 h (1 / 4)) S_seq A_seq 0 N ω - QStar)) ^ 2 ∂μ) with hge | hlt
  · refine ⟨N, hNK, ?_⟩
    have hb := hbound N le_rfl
    exact hb.trans_le hge
  · refine ⟨N + 1, hNK.trans (by exact_mod_cast Nat.le_succ N), ?_⟩
    have hb := hbound (N + 1) (Nat.le_succ N)
    have he : (polyStepSeq 1 h (1 / 4) N) ^ 2 / 128 ≤
        ∫ ω, (linftySeminorm (Bool × Fin 1) (qLearningIterate qEx2R (1 / 2)
          (polyStepSeq 1 h (1 / 4)) S_seq A_seq 0 (N + 1) ω - QStar)) ^ 2 ∂μ := by
      dsimp only [S_seq, A_seq] at hlt ⊢; linarith
    exact hb.trans_le he

end Erratum2QLearningPoly

/-! ### 4. Erratum 3: V-Trace Zero-Vector Norm Bound (`arXiv.tex` 1503) -/

section Erratum3VTraceZeroNorm

/-- Asymmetric behavior policy `vtExBehavPi` (`π_b(true | s) = 1/4`) for Erratum 3. -/
noncomputable def vtExBehavPi : Matrix Bool Bool ℝ :=
  Matrix.of fun _ a ↦ if a then 1 / 4 else 3 / 4

/-- Compiling counterexample for `\label{ap:V-trace}` (`arXiv.tex` line 1503): omitting $\bar{\rho}$
in $\|F(\mathbf{0}, y)\|_\infty \le \eta(\gamma, \bar{c})$ fails on the non-degenerate 2-state,
2-action MDP `(Bool, Bool, exKernel, fun _ _ ↦ 1, exTargetPi, vtExBehavPi)` with $\bar{\rho} = 2$,
$\bar{c} = 1$, $n = 1$, $\gamma = 1/2$, where $\|F(\mathbf{0}, y)\|_\infty = 2 > 1 = \eta$. -/
theorem vTrace_erratum_zero_norm_bound :
    let R : Bool → Bool → ℝ := fun _ _ ↦ 1
    let γ : ℝ := 1 / 2
    let cbar : ℝ := 1
    let rhobar : ℝ := 2
    let n : ℕ := 1
    let y : StepWindow Bool Bool 1 := (true, fun _ ↦ (true, true))
    IsVTraceErgodic exKernel exTargetPi vtExBehavPi ∧
    (∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) ∧ γ ∈ Set.Ioo (0 : ℝ) 1 ∧
    1 ≤ cbar ∧ cbar ≤ rhobar ∧ 1 ≤ n ∧
    vTraceEta γ cbar n = 1 ∧
    linftySeminorm Bool (vTraceOp R γ exTargetPi vtExBehavPi cbar rhobar n 0 y) = 2 ∧
    vTraceEta γ cbar n < linftySeminorm Bool
      (vTraceOp R γ exTargetPi vtExBehavPi cbar rhobar n 0 y) := by
  have hpi : IsStochasticMatrix vtExBehavPi :=
    ⟨fun _ a ↦ by cases a <;> simp [vtExBehavPi]; norm_num,
     fun _ ↦ by simp [vtExBehavPi]; norm_num⟩
  have hM (s s' : Bool) : 0 < mdpPolicyTransitionMatrix exKernel vtExBehavPi s s' := by
    cases s' <;> simp [mdpPolicyTransitionMatrix_apply, exKernel, vtExBehavPi] <;> norm_num
  have hia := irred_aperiodic_of_pos (M := mdpPolicyTransitionMatrix exKernel vtExBehavPi) hM
  have hErg : IsVTraceErgodic exKernel exTargetPi vtExBehavPi :=
    ⟨isMDPTransitionKernel_exKernel, isStochasticMatrix_exTargetPi, hpi,
     fun _ a _ ↦ by cases a <;> simp [vtExBehavPi], hia.1, hia.2⟩
  let y : StepWindow Bool Bool 1 := (true, fun _ ↦ (true, true))
  have hval (b : Bool) : (vTraceOp (fun _ _ ↦ 1) (1 / 2) exTargetPi vtExBehavPi 1 2 1 0 y).ofLp b =
      if b = true then 2 else 0 := by
    rw [vTraceOp_apply]
    cases b <;> simp [y, vTraceRho_apply, exTargetPi, vtExBehavPi]; norm_num
  have hnorm : linftySeminorm Bool
      (vTraceOp (fun _ _ ↦ 1) (1 / 2) exTargetPi vtExBehavPi 1 2 1 0 y) = 2 := by
    refine le_antisymm ((linftySeminorm_le_iff (by norm_num)).mpr fun b ↦ ?_) ?_
    · rw [hval b]; cases b <;> norm_num
    · have := abs_ofLp_le_linftySeminorm
        (vTraceOp (fun _ _ ↦ 1) (1 / 2) exTargetPi vtExBehavPi 1 2 1 0 y) true
      rw [hval true] at this; simpa using this
  have heta : vTraceEta (1 / 2) 1 1 = 1 := by simp [vTraceEta_def]
  exact ⟨hErg, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, ⟨by norm_num, by norm_num⟩,
    le_rfl, by norm_num, le_rfl, heta, hnorm, by linarith⟩

end Erratum3VTraceZeroNorm

/-! ### 5. Erratum 4: $n$-Step TD Constants $\hat{c}_1$, $|\mathcal{S}|$ Scaling,
and $n_{\mathrm{optimal}}$ -/

section Erratum4NStepTD

/-- Uniform 2-state, 1-action transition kernel `tdExP ≡ 1/2` for Errata 4 and 5. -/
noncomputable def tdExP (_ : Bool) (_ : Fin 1) (_ : Bool) : ℝ := 1 / 2

/-- Deterministic 1-action policy `tdExPi ≡ 1` for Errata 4 and 5. -/
def tdExPi : Matrix Bool (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

/-- Constant unit reward `tdExR ≡ 1` for Errata 4 and 5. -/
def tdExR (_ : Bool) (_ : Fin 1) : ℝ := 1

private lemma tdEx_erg : IsNStepTDErgodic tdExP tdExPi := by
  have hP : IsMDPTransitionKernel tdExP :=
    fun _ ↦ ⟨fun _ _ ↦ by simp [tdExP], fun _ ↦ by simp [tdExP]⟩
  have hpi : IsStochasticMatrix tdExPi :=
    ⟨fun _ _ ↦ by simp [tdExPi], fun _ ↦ by simp [tdExPi]⟩
  have hia := irred_aperiodic_of_pos (M := mdpPolicyTransitionMatrix tdExP tdExPi)
    fun s s' ↦ by simp [mdpPolicyTransitionMatrix_apply, tdExP, tdExPi]
  exact ⟨hP, hpi, hia.1, hia.2⟩

/-- Counterexample for `\label{thm:TDn}` and `\label{thm:TDn-diminishing}` (`arXiv.tex` lines 595,
1679, 1707): at $\gamma = 31/32$, `(‖V₀ - Vπ‖ + ‖V₀‖ + 4) ^ 2` is strictly smaller than both
`nStepTDConstC1 γ V₀ Vπ` ($B/A = \frac{1}{3(1-\gamma)}$) and
`(‖V₀ - Vπ‖ + ‖V₀‖ + (1 / (1 - γ)) / 4) ^ 2` ($B/A = \frac{1}{4(1-\gamma)}$). -/
theorem nStepTD_erratum_c1_counterexample :
    let γ : ℝ := 31 / 32
    let V₀ : EuclideanSpace ℝ Bool := 0
    let Vπ : EuclideanSpace ℝ Bool := WithLp.toLp 2 (mdpPolicyValue tdExP tdExR γ tdExPi)
    IsNStepTDErgodic tdExP tdExPi ∧
    (‖V₀ - Vπ‖ + ‖V₀‖ + 4) ^ 2 < nStepTDConstC1 γ V₀ Vπ ∧
    (‖V₀ - Vπ‖ + ‖V₀‖ + (1 / (1 - γ)) / 4) ^ 2 < nStepTDConstC1 γ V₀ Vπ ∧
    (‖V₀ - Vπ‖ + ‖V₀‖ + 4) ^ 2 < (‖V₀ - Vπ‖ + ‖V₀‖ + (1 / (1 - γ)) / 4) ^ 2 := by
  intro γ V₀ Vπ
  have hnorm_pos : 0 ≤ ‖V₀ - Vπ‖ := norm_nonneg _
  have hv0 : ‖V₀‖ = 0 := norm_zero
  have hc1 : nStepTDConstC1 γ V₀ Vπ = (‖V₀ - Vπ‖ + ‖V₀‖ + 32 / 3) ^ 2 := by
    rw [nStepTDConstC1_def]; congr 1; norm_num [γ]
  have hc4 : (1 / (1 - γ)) / 4 = 8 := by norm_num [γ]
  refine ⟨tdEx_erg, ?_, ?_, ?_⟩
  · rw [hc1, hv0]; nlinarith
  · rw [hc1, hc4, hv0]; nlinarith
  · rw [hc4, hv0]; nlinarith

/-- Linear $|\mathcal{S}|$ scaling of $\hat{c}_2$ in the $n$-step TD sample-complexity corollary
(`arXiv.tex` lines 609, 613): on the uniform chain on `Fin d` ($d \ge 1$) with $R \equiv 1$ and
$\gamma = 1/2$, $3648\,d < \hat{c}_2$. -/
theorem nStepTD_erratum_c2_linear_card (d : ℕ) (hd : 1 ≤ d) :
    let P : Fin d → Fin 1 → Fin d → ℝ := fun _ _ _ ↦ (d : ℝ)⁻¹
    let π : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let R : Fin d → Fin 1 → ℝ := fun _ _ ↦ 1
    let γ : ℝ := 1 / 2
    let Vπ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (mdpPolicyValue P R γ π)
    IsNStepTDErgodic P π ∧ 3648 * (d : ℝ) < nStepTDConstC2 γ Vπ := by
  intro P π R γ Vπ
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hP : IsMDPTransitionKernel P :=
    fun _ ↦ ⟨fun _ _ ↦ by dsimp [P]; positivity, fun _ ↦ by simp [P, hd_pos.ne']⟩
  have hpi : IsStochasticMatrix π :=
    ⟨fun _ _ ↦ by simp [π], fun _ ↦ by simp [π]⟩
  have hia := irred_aperiodic_of_pos (M := mdpPolicyTransitionMatrix P π) fun s s' ↦ by
    simp only [mdpPolicyTransitionMatrix_apply, univ_unique, Fin.default_eq_zero, Fin.isValue,
      sum_singleton, Matrix.of_apply, P, π]
    positivity
  have hVπ : mdpPolicyValue P R γ π = fun _ ↦ 2 := by
    refine (eq_mdpPolicyValue_of_fixedPt hP R (γ := γ) (by norm_num [γ]) (by norm_num [γ]) hpi
      (funext fun s ↦ ?_)).symm
    simp [mdpPolicyBellmanOp_apply, mdpPolicyCost_apply, mdpPolicyTransitionMatrix_apply, P, R,
      π, γ, hd_pos.ne']; ring
  have hnorm : ‖Vπ‖ = 2 * Real.sqrt (d : ℝ) := by
    have hsq : ‖Vπ‖ ^ 2 = (2 * Real.sqrt (d : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Vπ, hVπ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.norm_eq_abs]
      rw [mul_pow, Real.sq_sqrt hd_pos.le]; norm_num; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hc2 : nStepTDConstC2 γ Vπ = 228 * (4 * Real.sqrt (d : ℝ) + 1) ^ 2 := by
    rw [nStepTDConstC2_def, hnorm]; congr 2; norm_num [γ]; ring
  have hsqd : (4 * Real.sqrt (d : ℝ)) ^ 2 = 16 * (d : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hd_pos.le]; norm_num
  have hlt : 3648 * (d : ℝ) < 228 * (4 * Real.sqrt (d : ℝ) + 1) ^ 2 := by
    have h1 : 16 * (d : ℝ) < (4 * Real.sqrt (d : ℝ) + 1) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (d : ℝ)]
    linarith
  exact ⟨⟨hP, hpi, hia.1, hia.2⟩, hc2 ▸ hlt⟩

/-- Disproof of the literal `min(1, round(1 / log(1 / γ)))` formula (`arXiv.tex` line 617) at
$\gamma = 1/10$ (where it evaluates to `0`, outside $n \ge 1$) and $\gamma = 9/10$ (where it
evaluates to `1`, whereas $n = 2$ has strictly smaller $n / (1 - \gamma^n)^2$). -/
theorem nStepTD_erratum_optimal_n_formula :
    min (1 : ℤ) (round (1 / Real.log (1 / (1 / 10 : ℝ)))) = 0 ∧
    min (1 : ℤ) (round (1 / Real.log (1 / (9 / 10 : ℝ)))) = 1 ∧
    (2 : ℝ) / (1 - (9 / 10 : ℝ) ^ 2) ^ 2 < 1 / (1 - (9 / 10 : ℝ)) ^ 2 := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have := Real.add_one_lt_exp (show -(1 / 2 : ℝ) ≠ 0 by norm_num); rw [Real.exp_neg] at this
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mp (by linarith)
  have hlog10 : 2 < Real.log (1 / (1 / 10 : ℝ)) := by
    have h10 : (1 / (1 / 10 : ℝ)) = 10 := by norm_num
    have he2 : Real.exp 2 < 10 := by
      rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
      have hl : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      nlinarith [Real.exp_pos 1]
    rw [h10]; exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he2
  have hdiv10_lt : 1 / Real.log (1 / (1 / 10 : ℝ)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hdiv10_pos : 0 < 1 / Real.log (1 / (1 / 10 : ℝ)) := by positivity
  have hr0 : round (1 / Real.log (1 / (1 / 10 : ℝ))) = 0 := by
    rw [round_eq, Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩]
  have hlog9 : Real.log (1 / (9 / 10 : ℝ)) < 1 / 2 := by
    rw [show (1 / (9 / 10 : ℝ)) = 10 / 9 by norm_num, Real.log_lt_iff_lt_exp (by norm_num)]
    have hlow : (10 / 9 : ℝ) < (1 / 2 : ℝ) + 1 := by norm_num
    exact hlow.trans (Real.add_one_lt_exp (show (1 / 2 : ℝ) ≠ 0 by norm_num))
  have hlog9_pos : 0 < Real.log (1 / (9 / 10 : ℝ)) := Real.log_pos (by norm_num)
  have hdiv9_gt : 2 < 1 / Real.log (1 / (9 / 10 : ℝ)) := by
    rw [lt_div_iff₀ hlog9_pos]; linarith
  have hr9 : 1 ≤ round (1 / Real.log (1 / (9 / 10 : ℝ))) := by
    rw [round_eq]; exact Int.le_floor.mpr (by push_cast; linarith)
  refine ⟨by rw [hr0]; simp, by rw [min_eq_left hr9], ?_⟩
  norm_num

end Erratum4NStepTD

/-! ### 6. Erratum 5(a): $\mathrm{TD}(\lambda)$ Term `(6)` Factor $2\alpha$ vs $2\alpha^2$
(`arXiv.tex` 1833) -/

section Erratum5Term6

/-- Compiling counterexample for `\label{eq:TDlambda:composition}` (`arXiv.tex` line 1833):
on the 2-state, 1-action uniform MDP `(tdExP, tdExPi, tdExR)` with $\gamma = 1/2$,
$\lambda = 1/20000$, $\alpha = 1/10000$,
$\tau = \mathrm{tdLambdaTruncLevel}(\gamma,\lambda,\alpha) = 0$,
and step-size bound satisfied, at $k = 2 \ge t_\alpha + 2\tau + 1$ along the constant `false`
trajectory, `2 * α^2 * inner < 2 * α * inner` and the literal linear-error identity fails. -/
theorem tdLambda_erratum_term6_counterexample :
    ∃ μ : Measure (ℕ → Fin 1 × Bool), IsProbabilityMeasure μ ∧
      let S_seq := fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω k).2
      let A_seq := fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω (k + 1)).1
      let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ Fin 1 × Bool)
      let γ : ℝ := 1 / 2
      let lam : ℝ := 1 / 20000
      let α : ℝ := 1 / 10000
      let τ := tdLambdaTruncLevel γ lam α
      let t_α := (mdpPolicyTransitionMatrix tdExP tdExPi).mixingTime
        (onPolicyStationary tdExP tdExPi) α
      let β₄ := tdLambdaContractionFactor tdExP tdExPi γ lam τ
      let k : ℕ := 2
      IsOnPolicyErgodic tdExP tdExPi ∧ IsMDPTrajectory tdExP tdExPi ℱ S_seq A_seq μ ∧
      τ = 0 ∧ t_α = 1 ∧ t_α + 2 * τ + 1 ≤ k ∧
      α * ((t_α + 2 * τ + 1 : ℕ) : ℝ) ≤ (1 / 782) * (1 - β₄) * (1 - γ * lam) ^ 2 ∧
      let E : Set (ℕ → Fin 1 × Bool) := {ω | ∀ i ≤ k + 1, (ω i).2 = false}
      0 < μ.real E ∧ ∀ ω ∈ E,
        let V := tdLambdaIterate tdExR γ lam (fun _ ↦ α) S_seq A_seq 0
        let Vπ : EuclideanSpace ℝ Bool := WithLp.toLp 2 (mdpPolicyValue tdExP tdExR γ tdExPi)
        let Ffull := tdLambdaFullOp tdExR γ lam k (V k ω) (trajFullWindow S_seq A_seq k ω)
        let Ftrunc := tdLambdaTruncOp tdExR γ lam τ (V k ω) (trajTraceWindow S_seq A_seq τ k ω)
        let barF := expectedOp (tdLambdaTruncOp tdExR γ lam τ)
          (traceWindowStationary tdExP tdExPi (onPolicyStationary tdExP tdExPi) τ) (V k ω)
        2 * α ^ 2 * inner ℝ (Ftrunc - V k ω) (Ffull - Ftrunc) <
          2 * α * inner ℝ (Ftrunc - V k ω) (Ffull - Ftrunc) ∧
        ‖V (k + 1) ω - Vπ‖ ^ 2 <
          ‖V k ω - Vπ‖ ^ 2 + 2 * α * inner ℝ (V k ω - Vπ) (barF - V k ω) +
            2 * α * inner ℝ (V k ω - Vπ) (Ftrunc - barF) + α ^ 2 * ‖Ftrunc - V k ω‖ ^ 2 +
            α ^ 2 * ‖Ffull - Ftrunc‖ ^ 2 + 2 * α * inner ℝ (V k ω - Vπ) (Ffull - Ftrunc) +
            2 * α * inner ℝ (Ftrunc - V k ω) (Ffull - Ftrunc) := by
  let κ₀ : Bool → ℝ := fun _ ↦ 1 / 2
  have hκ₀ : IsProbDist κ₀ := ⟨fun _ ↦ by norm_num, by simp [κ₀]⟩
  obtain ⟨μ, hμ, hT, hInit⟩ := exists_canonical_mdpTrajectory tdEx_erg.1 tdEx_erg.2.1 hκ₀
  let γ : ℝ := 1 / 2
  let lam : ℝ := 1 / 20000
  let α : ℝ := 1 / 10000
  have hOn : IsOnPolicyErgodic tdExP tdExPi := tdEx_erg
  have hτ : tdLambdaTruncLevel γ lam α = 0 := by
    rw [tdLambdaTruncLevel_def]
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le (by norm_num [γ, lam, α]))
  have hM : ∀ s s' : Bool,
      mdpPolicyTransitionMatrix tdExP tdExPi s s' = if s' then 1 / 2 else 1 / 2 :=
    fun _ _ ↦ by simp [mdpPolicyTransitionMatrix_apply, tdExP, tdExPi]
  have ht_α : (mdpPolicyTransitionMatrix tdExP tdExPi).mixingTime
      (onPolicyStationary tdExP tdExPi) α = 1 :=
    mixingTime_eq_one_of_const_rows
      (isStochasticMatrix_mdpPolicyTransitionMatrix tdEx_erg.1 tdEx_erg.2.1)
      (isStationaryMeasure_onPolicyStationary hOn) (isProbDist_onPolicyStationary hOn)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1) ⟨by norm_num, by norm_num⟩ hM
      (by norm_num [α]) (by norm_num [α])
  have hκ_eq : onPolicyStationary tdExP tdExPi = fun s ↦ if s then 1 / 2 else 1 / 2 :=
    two_state_stationary_eq (isStationaryMeasure_onPolicyStationary hOn)
      (isProbDist_onPolicyStationary hOn) (1 / 2) (1 / 2) hM
  have hKmin : onPolicyMinStationary tdExP tdExPi = 1 / 2 := by
    change univ.inf' univ_nonempty (onPolicyStationary tdExP tdExPi) = 1 / 2
    simp only [hκ_eq, Fintype.univ_bool]; norm_num
  have hstep : α * ((1 + 2 * tdLambdaTruncLevel γ lam α + 1 : ℕ) : ℝ) ≤
      (1 / 782) * (1 - tdLambdaContractionFactor tdExP tdExPi γ lam
        (tdLambdaTruncLevel γ lam α)) * (1 - γ * lam) ^ 2 := by
    rw [hτ]
    change α * ((1 + 2 * 0 + 1 : ℕ) : ℝ) ≤ (1 / 782) * (1 - (1 - onPolicyMinStationary tdExP
      tdExPi * ((1 - γ) * (1 - (γ * lam) ^ (0 + 1)) / (1 - γ * lam)))) * (1 - γ * lam) ^ 2
    rw [hKmin]; norm_num [γ, lam, α]
  let S_seq := fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω k).2
  let A_seq := fun k (ω : ℕ → Fin 1 × Bool) ↦ (ω (k + 1)).1
  let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ Fin 1 × Bool)
  let E : Set (ℕ → Fin 1 × Bool) := {ω | ∀ i ≤ 3, (ω i).2 = false}
  have hE_meas (m : ℕ) : MeasurableSet[ℱ m] {ω : ℕ → Fin 1 × Bool | ∀ i ≤ m, (ω i).2 = false} := by
    induction m with
    | zero =>
      have heq : {ω : ℕ → Fin 1 × Bool | ∀ i ≤ 0, (ω i).2 = false} =
          {ω | (ω 0).2 = false} := by ext ω; simp
      exact heq ▸ ((MeasurableSet.of_discrete (s := {false})).preimage (hT.1 0))
    | succ m ih =>
      have heq : {ω : ℕ → Fin 1 × Bool | ∀ i ≤ m + 1, (ω i).2 = false} =
          {ω | ∀ i ≤ m, (ω i).2 = false} ∩ {ω | (ω (m + 1)).2 = false} := by
        ext ω; simp [Nat.le_succ_iff_eq_or_le, and_comm]
      rw [heq]
      exact (ℱ.mono (Nat.le_succ m) _ ih).inter
        ((MeasurableSet.of_discrete (s := {false})).preimage (hT.1 (m + 1)))
  have hE_prob : ∀ m : ℕ, μ.real {ω | ∀ i ≤ m, (ω i).2 = false} = (1 / 2 : ℝ) ^ (m + 1) := by
    intro m
    induction m with
    | zero =>
      have heq : {ω : ℕ → Fin 1 × Bool | ∀ i ≤ 0, (ω i).2 = false} =
          {ω | (ω 0).2 = false} := by ext ω; simp
      rw [heq, hInit false]; norm_num [κ₀]
    | succ m ih =>
      let Am : Set (ℕ → Fin 1 × Bool) := {ω | ∀ i ≤ m, (ω i).2 = false}
      let Bm : Set (ℕ → Fin 1 × Bool) := {ω | A_seq m ω = 0 ∧ S_seq (m + 1) ω = false}
      let bInd : (ℕ → Fin 1 × Bool) → ℝ := Bm.indicator 1
      have hBm_eq : Bm = {ω | (ω (m + 1)).2 = false} := by
        ext ω; simp [Bm, A_seq, S_seq, Subsingleton.elim ((ω (m + 1)).1) 0]
      have hset : {ω : ℕ → Fin 1 × Bool | ∀ i ≤ m + 1, (ω i).2 = false} = Am ∩ Bm := by
        ext ω; rw [hBm_eq]; simp [Am, Nat.le_succ_iff_eq_or_le, and_comm]
      have hAm_meas : MeasurableSet[ℱ m] Am := hE_meas m
      have hAm_mΩ : MeasurableSet Am := (ℱ.le m) _ hAm_meas
      have hBm_mΩ : MeasurableSet Bm :=
        hBm_eq ▸ (ℱ.le (m + 1)) _
          ((MeasurableSet.of_discrete (s := {false})).preimage (hT.1 (m + 1)))
      have hBm_int : Integrable bInd μ := (integrable_const (1 : ℝ)).indicator hBm_mΩ
      have hind_eq : μ.real (Am ∩ Bm) = ∫ ω in Am, bInd ω ∂μ := by
        simp only [bInd, setIntegral_indicator hBm_mΩ, Pi.one_apply, setIntegral_const,
          smul_eq_mul, mul_one]
      have hce : ∫ ω in Am, μ[bInd | ℱ m] ω ∂μ = ∫ ω in Am, (1 / 2 : ℝ) ∂μ := by
        refine setIntegral_congr_ae hAm_mΩ ?_
        filter_upwards [hT.2.2 m 0 false] with ω hω _
        rw [hω]; simp [tdExPi, tdExP]
      rw [hset, hind_eq, ← setIntegral_condExp (ℱ.le m) hBm_int hAm_meas, hce,
        setIntegral_const, smul_eq_mul, ih, pow_succ]; ring
  have hE_pos : 0 < μ.real E := by rw [hE_prob 3]; norm_num
  refine ⟨μ, hμ, hOn, hT, hτ, ht_α, by rw [hτ, ht_α], by rwa [ht_α], hE_pos, fun ω hω ↦ ?_⟩
  have hs0 : S_seq 0 ω = false := hω 0 (by omega)
  have hs1 : S_seq 1 ω = false := hω 1 (by omega)
  have hs2 : S_seq 2 ω = false := hω 2 (by omega)
  have hs3 : S_seq 3 ω = false := hω 3 (by omega)
  have ha2 : A_seq 2 ω = 0 := Subsingleton.elim _ _
  let V := tdLambdaIterate tdExR γ lam (fun _ ↦ α) S_seq A_seq 0
  let Vπ : EuclideanSpace ℝ Bool := WithLp.toLp 2 (mdpPolicyValue tdExP tdExR γ tdExPi)
  let Ffull := tdLambdaFullOp tdExR γ lam 2 (V 2 ω) (trajFullWindow S_seq A_seq 2 ω)
  let Ftrunc := tdLambdaTruncOp tdExR γ lam (tdLambdaTruncLevel γ lam α) (V 2 ω)
    (trajTraceWindow S_seq A_seq (tdLambdaTruncLevel γ lam α) 2 ω)
  let barF := expectedOp (tdLambdaTruncOp tdExR γ lam (tdLambdaTruncLevel γ lam α))
    (traceWindowStationary tdExP tdExPi (onPolicyStationary tdExP tdExPi)
      (tdLambdaTruncLevel γ lam α)) (V 2 ω)
  have hFtrunc_eq : Ftrunc =
      tdLambdaTruncOp tdExR γ lam 0 (V 2 ω) (trajTraceWindow S_seq A_seq 0 2 ω) :=
    congrArg (fun t ↦ tdLambdaTruncOp tdExR γ lam t (V 2 ω) (trajTraceWindow S_seq A_seq t 2 ω)) hτ
  have hV2_pos : 0 < (V 2 ω).ofLp false ∧ (V 2 ω).ofLp false < 1 / 2 := by
    have hV1 : (V 1 ω).ofLp false = α := by
      dsimp only [V]
      rw [tdLambdaIterate_succ, WithLp.ofLp_toLp, tdLambdaIterate_zero]
      have het0 : eligibilityTrace γ lam S_seq 0 ω false = 1 := by
        rw [eligibilityTrace_apply, sum_range_one, hs0]; simp
      rw [het0, tdTemporalDiff_apply, hs0, hs1]; simp [tdExR]
    have hV2 : (V 2 ω).ofLp false = α + α * (1 + γ * lam) * (1 - (1 - γ) * α) := by
      dsimp only [V]
      rw [tdLambdaIterate_succ, WithLp.ofLp_toLp]
      have het1 : eligibilityTrace γ lam S_seq 1 ω false = 1 + γ * lam := by
        rw [eligibilityTrace_apply, sum_range_succ, sum_range_one, hs0, hs1]; simp; ring
      have hV1_S2 : (tdLambdaIterate tdExR γ lam (fun _ ↦ α) S_seq A_seq 0 1 ω).ofLp
          (S_seq (1 + 1) ω) = α := by
        rw [show (1 + 1 : ℕ) = 2 from rfl, hs2]; exact hV1
      have hV1' : (tdLambdaIterate tdExR γ lam (fun _ ↦ α) S_seq A_seq 0 1 ω).ofLp false = α :=
        hV1
      rw [het1, hs1, tdTemporalDiff_apply, hV1_S2, hV1']
      dsimp only [tdExR]; ring
    rw [hV2]; constructor <;> norm_num [γ, lam, α]
  have htd_pos : 0 < tdTemporalDiff tdExR γ (V 2 ω).ofLp false 0 false := by
    dsimp only [γ]; simp only [tdTemporalDiff_apply, tdExR]; nlinarith [hV2_pos.1, hV2_pos.2]
  have hinner_pos : 0 < inner ℝ (Ftrunc - V 2 ω) (Ffull - Ftrunc) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool]
    have htw : trajTraceWindow S_seq A_seq 0 2 ω = (fun _ ↦ false, 0, false) :=
      Prod.ext (funext fun i ↦ by have hi : i = 0 := Fin.ext (by omega); rw [hi]; exact hs2)
        (Prod.ext ha2 hs3)
    have hFt_f : (Ftrunc - V 2 ω).ofLp false =
        tdTemporalDiff tdExR γ (V 2 ω).ofLp false 0 false := by
      rw [hFtrunc_eq, htw]; simp [tdLambdaTruncOp_apply]
    have hFt_t : (Ftrunc - V 2 ω).ofLp true = 0 := by
      rw [hFtrunc_eq, htw]; simp [tdLambdaTruncOp_apply]
    have hFf_f : (Ffull - Ftrunc).ofLp false =
        tdTemporalDiff tdExR γ (V 2 ω).ofLp false 0 false * (γ * lam + (γ * lam) ^ 2) := by
      rw [hFtrunc_eq, htw]
      simp [Ffull, tdLambdaFullOp_apply, tdLambdaTruncOp_apply, trajFullWindow_apply, hs0, hs1,
        hs2, hs3, ha2, Fin.sum_univ_three]; ring
    have hFf_t : (Ffull - Ftrunc).ofLp true = 0 := by
      rw [hFtrunc_eq, htw]
      simp [Ffull, tdLambdaFullOp_apply, tdLambdaTruncOp_apply, trajFullWindow_apply, hs0, hs1,
        hs2, hs3, ha2, Fin.sum_univ_three]
    change _ * ((Ftrunc - V 2 ω).ofLp true) + _ * ((Ftrunc - V 2 ω).ofLp false) > 0
    simp only [hFt_t, hFt_f, hFf_t, hFf_f, mul_zero, zero_add]
    have hgl : 0 < γ * lam + (γ * lam) ^ 2 := by norm_num [γ, lam]
    positivity
  have hgap : 2 * α ^ 2 * inner ℝ (Ftrunc - V 2 ω) (Ffull - Ftrunc) <
      2 * α * inner ℝ (Ftrunc - V 2 ω) (Ffull - Ftrunc) := by
    have hα_lt : α ^ 2 < α := by norm_num [α]
    nlinarith
  have hdecomp := tdLambda_lyapunov_decomp (V 2 ω) Vπ Ffull Ftrunc barF α
  have hV3_eq : V 3 ω = V 2 ω + α • (Ftrunc - V 2 ω) + α • (Ffull - Ftrunc) :=
    tdLambdaIterate_succ_eq_truncOp_add tdExR γ lam (fun _ ↦ α) S_seq A_seq 0
      (tdLambdaTruncLevel γ lam α) 2 ω
  rw [← hV3_eq] at hdecomp
  refine ⟨hgap, ?_⟩
  dsimp only [V, Vπ, Ffull, Ftrunc, barF, γ, lam, α] at hdecomp hgap
  linarith
end Erratum5Term6
end Papers.arxiv_2102_01567
end
