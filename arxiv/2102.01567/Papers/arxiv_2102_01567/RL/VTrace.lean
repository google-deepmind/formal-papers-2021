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
public import Papers.arxiv_2102_01567.RL.VTrace.Operators
import Mathlib.Analysis.Complex.ExponentialBounds
/-! # Off-Policy Prediction: V-Trace Finite-Sample Bounds and Sample Complexity
Formalization of off-policy V-trace (`arXiv:2102.01567v4`, Section 3.2 and Appendix C):
constant-step finite-sample MSE bound (`thm:Vtrace`, plus `|S| = 1` $\ell_2$ fallback), unbiased
sample complexity (`co:sc:Vtrace`), and linear diminishing-step bound (`thm:V-trace-diminishing`).
Tacit `2 ≤ |S|` is made explicit wherever `log |S| > 0` is used.
## Formalization notes
* `\label{ap:V-trace}` (1503) omits $\bar{\rho}$ in $\|F(\mathbf{0}, y)\|_\infty \le \bar{\rho}
  \eta(\gamma, \bar{c})$; Proposition `\ref{prop:Vtrace}` (475) states the right-hand side.
-/
@[expose] public section
namespace Papers.arxiv_2102_01567
open Filter Finset Matrix MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix NNReal

/-! ### 4. Theorem 3.2: Constant-Step Finite-Sample Convergence Bounds -/

section ConstantStepBounds
variable {S A Ω : Type*} [Fintype S] [Fintype A]

private lemma vTrace_effLip_le {rhobar η : ℝ} (hη : 1 ≤ η) :
    effLip ((2 * rhobar + 1) * η) 0 ≤ 2 * (rhobar + 1) * η := by rw [effLip_def]; linarith

private lemma vTrace_c1_le (V₀ Vπr : EuclideanSpace ℝ S) {rhobar η : ℝ} (hr : 1 ≤ rhobar)
    (hη : 1 ≤ η) :
    saConstC1 (linftySeminorm S) V₀ Vπr (effLip ((2 * rhobar + 1) * η) 0)
        (effBound (rhobar * η) 0) ≤
      (linftySeminorm S (V₀ - Vπr) + linftySeminorm S V₀ + 1) ^ 2 := by
  rw [saConstC1_def, effLip_def, effBound_def]
  have hba : (rhobar * η + 0) / ((2 * rhobar + 1) * η + 0 + 1) ≤ 1 :=
    (div_le_one (by nlinarith)).mpr (by nlinarith)
  exact pow_le_pow_left₀ (by positivity)
    (by linarith [apply_nonneg (linftySeminorm S) (V₀ - Vπr), apply_nonneg (linftySeminorm S) V₀]) 2

private lemma vTrace_c2_le (Vπr : EuclideanSpace ℝ S) {rhobar η : ℝ} (hr : 0 ≤ rhobar)
    (hη : 1 ≤ η) :
    saConstC2 (linftySeminorm S) Vπr (effLip ((2 * rhobar + 1) * η) 0)
        (effBound (rhobar * η) 0) ≤
      4 * (rhobar + 1) ^ 2 * η ^ 2 * (linftySeminorm S Vπr + 1) ^ 2 := by
  rw [saConstC2_def, effBound_def]; have hn := apply_nonneg (linftySeminorm S) Vπr
  have hA := vTrace_effLip_le (rhobar := rhobar) hη
  have h1 : effLip ((2 * rhobar + 1) * η) 0 * linftySeminorm S Vπr + (rhobar * η + 0) ≤
      2 * (rhobar + 1) * η * (linftySeminorm S Vπr + 1) := by nlinarith
  exact (pow_le_pow_left₀ (add_nonneg (mul_nonneg (by rw [effLip_def]; nlinarith) hn)
    (by nlinarith)) h1 2).trans_eq (by ring)

omit [Fintype A] in
private lemma vTrace_min_cond (hd : 2 ≤ Fintype.card S) {β₂ rhobar η : ℝ}
    (hβ : β₂ ∈ Set.Ioo (0 : ℝ) 1) (hr : 1 ≤ rhobar) (hη : 1 ≤ η) :
    (1 - β₂) ^ 2 / (7296 * Real.exp 1 * (rhobar + 1) ^ 2 * η ^ 2 * Real.log (Fintype.card S)) ≤
      min (((1 - β₂) / 2) / ((456 * Real.exp 1 * Real.log (Fintype.card S) / (1 - β₂)) *
          (effLip ((2 * rhobar + 1) * η) 0) ^ 2)) (1 / (4 * effLip ((2 * rhobar + 1) * η) 0)) := by
  have h1β0 : 0 < 1 - β₂ := sub_pos.mpr hβ.2; have h1β1 : 1 - β₂ < 1 := by linarith [hβ.1]
  have hlog : (1 / 2 : ℝ) < Real.log (Fintype.card S) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log zero_lt_two (Nat.ofNat_le_cast.mpr hd))
  have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hA0 : 0 < effLip ((2 * rhobar + 1) * η) 0 := by rw [effLip_def]; nlinarith
  have hA := vTrace_effLip_le (rhobar := rhobar) hη
  refine le_min ?_ ?_
  · rw [show ((1 - β₂) / 2) / ((456 * Real.exp 1 * Real.log (Fintype.card S) / (1 - β₂)) *
        (effLip ((2 * rhobar + 1) * η) 0) ^ 2) = (1 - β₂) ^ 2 / (912 * Real.exp 1 *
          Real.log (Fintype.card S) * (effLip ((2 * rhobar + 1) * η) 0) ^ 2) by
      field_simp [h1β0.ne']; ring]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by nlinarith [pow_le_pow_left₀ hA0.le hA 2,
        show (0 : ℝ) ≤ Real.exp 1 * Real.log (Fintype.card S) by positivity,
        show (0 : ℝ) ≤ (rhobar + 1) ^ 2 * η ^ 2 by positivity])
  · have h1 : 1 ≤ Real.exp 1 * Real.log (Fintype.card S) := by nlinarith
    have h2 : 1 ≤ (rhobar + 1) * η := by nlinarith
    have h3 : 1 ≤ (rhobar + 1) * η * (Real.exp 1 * Real.log (Fintype.card S)) := by nlinarith
    exact div_le_div₀ zero_le_one (by nlinarith) (by positivity) (by nlinarith)

/-- Theorem 3.2 (`\label{thm:Vtrace}`): finite-sample pre-burn-in and post-burn-in mean-square
error bounds for constant-step asynchronous V-trace (`2 ≤ Fintype.card S`). -/
theorem vTrace_constStep_bound [DecidableEq S] [Nonempty S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {mΩ : MeasurableSpace Ω} {P : S → A → S → ℝ} {π π_b : Matrix S A ℝ}
    (hErg : IsVTraceErgodic P π π_b) (hd : 2 ≤ Fintype.card S) {𝒢 : Filtration ℕ mΩ}
    {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT : IsMDPTrajectory P π_b 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ cbar rhobar : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hcbar : 1 ≤ cbar) (hcr : cbar ≤ rhobar) {n : ℕ} (hn : 1 ≤ n)
    (V₀ : EuclideanSpace ℝ S) {α : ℝ} (hα : 0 < α)
    (hstep : α * (((mdpPolicyTransitionMatrix P π_b).mixingTime
        (vTraceStationary P π_b) α + n : ℕ) : ℝ) ≤
      (1 - vTraceContractionFactor P π π_b γ cbar rhobar n) ^ 2 /
        (7296 * Real.exp 1 * (rhobar + 1) ^ 2 * vTraceEta γ cbar n ^ 2 *
          Real.log (Fintype.card S))) :
    let β₂ := vTraceContractionFactor P π π_b γ cbar rhobar n
    let η := vTraceEta γ cbar n
    let t_α := (mdpPolicyTransitionMatrix P π_b).mixingTime (vTraceStationary P π_b) α
    let V := vTraceIterate R γ π π_b cbar rhobar n (fun _ ↦ α) S_seq A_seq V₀
    let Vπr : EuclideanSpace ℝ S :=
      WithLp.toLp 2 (mdpPolicyValue P R γ (vTracePolicyRho π π_b rhobar))
    (∀ k ≤ t_α + n, ∀ ω, (linftySeminorm S (V k ω - Vπr)) ^ 2 ≤
      (linftySeminorm S (V₀ - Vπr) + linftySeminorm S V₀ + 1) ^ 2) ∧
    ∀ k ≥ t_α + n, ∫ ω, (linftySeminorm S (V k ω - Vπr)) ^ 2 ∂μ ≤
      3 * (linftySeminorm S (V₀ - Vπr) + linftySeminorm S V₀ + 1) ^ 2 *
        (1 - (1 - β₂) * α / 2) ^ (k - (t_α + n)) +
      3648 * Real.exp 1 * (linftySeminorm S Vπr + 1) ^ 2 *
        (Real.log (Fintype.card S) / (1 - β₂) ^ 2) * (rhobar + 1) ^ 2 * η ^ 2 *
        α * ((t_α + n : ℕ) : ℝ) := by
  classical
  intro β₂ η t_α V Vπr
  let _ : Nonempty A := univ_nonempty_iff.mp <|
    nonempty_of_sum_ne_zero (hErg.2.2.1.row_sum (Classical.arbitrary S) ▸ one_ne_zero)
  have hc0 : 0 < cbar := zero_lt_one.trans_le hcbar
  have hr1 : 1 ≤ rhobar := hcbar.trans hcr; have hr0 : 0 < rhobar := zero_lt_one.trans_le hr1
  have hη : 1 ≤ η := one_le_vTraceEta (mul_nonneg hγ.1.le hc0.le) hn
  have hβ := vTraceContractionFactor_mem_Ioo hErg hγ hcbar hcr hn
  have h1β0 : 0 < 1 - β₂ := sub_pos.mpr hβ.2
  obtain ⟨_, _, _, _, _, hS, hL, hθ, hℓ, hu, hg, hℓ_le, hu_le, _, hφ₁, _, hφ₂, _, _, hφ₃⟩ :=
    exists_linfty_moreau_constants S hd hβ
  obtain ⟨_, _, _, _, hMC, _⟩ := hasGeometricTVMixing_stepWindowMatrix_vTrace hErg hn
  obtain ⟨_, _, _, _, hMC_S⟩ := hasGeometricTVMixing_vTrace_policy hErg
  have hF := isUniformlyLipschitzBounded_vTraceOp hErg.2.1 hErg.2.2.1 hR hγ.1.le hγ.2.le
    hc0.le hr0 hn
  have hw := isAffineBoundedMartingaleDiff_zero (linftySeminorm S) (filtrationShift 𝒢 n) μ
    (saIterate (vTraceOp R γ π π_b cbar rhobar n) (fun _ ↦ α)
      (trajStepWindow S_seq A_seq n) 0 V₀)
  let φ₂ := (1 - β₂) / 2; let φ₃ := 456 * Real.exp 1 * Real.log (Fintype.card S) / (1 - β₂)
  have hcond := hstep.trans (vTrace_min_cond hd hβ hr1 hη)
  have hsum0 : ∑ _j ∈ Ico 0 (t_α + n), α ≤ 1 / (4 * effLip ((2 * rhobar + 1) * η) 0) := by
    rw [sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul, mul_comm]
    exact hcond.trans (min_le_right _ _)
  have htv : (stepWindowMatrix P π_b n).maxTvDist
      (stepWindowStationary P π_b (vTraceStationary P π_b) n) (t_α + n) ≤ α := by
    rw [maxTvDist_stepWindowMatrix_add hErg.1 hErg.2.2.1 _ hn]
    exact hMC_S.maxTvDist_mixingTime_le hα
  have hpost {k : ℕ} (hk : t_α + n ≤ k) := sa_constStep_from_lag
    (fun _ ↦ eq_zero_of_linftySeminorm_eq_zero) hS hθ hL hℓ hu hℓ_le hu_le hg hF hMC
    (isMarkovChain_trajStepWindow hErg.1 hErg.2.2.1 hT hn)
    (isExpectedContraction_expectedOp_vTraceOp hErg R hγ hcbar hcr hn)
    hφ₁ hφ₃ (half_pos h1β0) hφ₂ hw hα (by omega) htv hcond hk
  have hfix : saFixedPoint (linftySeminorm S) (expectedOp (vTraceOp R γ π π_b cbar rhobar n)
      (stepWindowStationary P π_b (vTraceStationary P π_b) n)) = Vπr :=
    saFixedPoint_vTraceOp_eq hErg R hγ hcbar hcr hn
  have hVeq k ω : V k ω = saIterate (vTraceOp R γ π π_b cbar rhobar n) (fun _ ↦ α)
      (trajStepWindow S_seq A_seq n) 0 V₀ k ω :=
    vTraceIterate_eq_saIterate R γ π π_b cbar rhobar n (fun _ ↦ α) S_seq A_seq V₀ k ω
  refine ⟨fun k hk ω ↦ ?_, fun k hk ↦ ?_⟩
  · rw [hVeq k ω]
    exact (sq_normC_saIterate_sub_le_saConstC1 hF hw.2.1 hw.2.2.1 hw.2.2.2 (fun _ ↦ hα.le) Vπr
      hsum0 hk ω).trans (vTrace_c1_le V₀ Vπr hr1 hη)
  · simp_rw [hVeq k]; have hk' := hpost hk; rw [hfix] at hk'
    have hA1 : 1 ≤ effLip ((2 * rhobar + 1) * η) 0 := by rw [effLip_def]; nlinarith
    have hαn : α ≤ 1 / 4 :=
      ((le_mul_of_one_le_right hα.le (by exact_mod_cast (show 1 ≤ t_α + n by omega))).trans
        (hcond.trans (min_le_right _ _))).trans
        (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
    have hpow_nn := pow_nonneg
      (show 0 ≤ 1 - (1 - β₂) * α / 2 by nlinarith [hα.le, hαn, hβ.1, hβ.2]) (k - (t_α + n))
    rw [show φ₂ * α = (1 - β₂) * α / 2 from by dsimp [φ₂]; ring] at hk'
    have hc1 : 3 * saConstC1 (linftySeminorm S) V₀ Vπr (effLip ((2 * rhobar + 1) * η) 0)
          (effBound (rhobar * η) 0) * (1 - (1 - β₂) * α / 2) ^ (k - (t_α + n)) ≤
        3 * (linftySeminorm S (V₀ - Vπr) + linftySeminorm S V₀ + 1) ^ 2 *
          (1 - (1 - β₂) * α / 2) ^ (k - (t_α + n)) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (vTrace_c1_le V₀ Vπr hr1 hη)
        (by norm_num)) hpow_nn).trans_eq (by ring)
    have hc2 : 456 * Real.exp 1 * Real.log (Fintype.card S) / (1 - β₂) *
          saConstC2 (linftySeminorm S) Vπr (effLip ((2 * rhobar + 1) * η) 0)
            (effBound (rhobar * η) 0) / ((1 - β₂) / 2) * α * ((t_α + n : ℕ) : ℝ) ≤
        3648 * Real.exp 1 * (linftySeminorm S Vπr + 1) ^ 2 *
          (Real.log (Fintype.card S) / (1 - β₂) ^ 2) * (rhobar + 1) ^ 2 * η ^ 2 *
          α * ((t_α + n : ℕ) : ℝ) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (vTrace_c2_le Vπr hr0.le hη) (by positivity))
        (half_pos h1β0).le) hα.le) (Nat.cast_nonneg (t_α + n))).trans_eq
        (by field_simp [h1β0.ne']; ring)
    dsimp only [β₂, η] at hk' hc1 hc2 ⊢
    linarith [hk', hc1, hc2]

/-- Single-state (`Fintype.card S = 1`) $\ell_2$ fallback for Theorem 3.2 via
`sa_constStep_from_lag`. -/
theorem vTrace_constStep_bound_card_one [DecidableEq S] [Nonempty S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {mΩ : MeasurableSpace Ω} {P : S → A → S → ℝ} {π π_b : Matrix S A ℝ}
    (hErg : IsVTraceErgodic P π π_b) (hcard : Fintype.card S = 1) {𝒢 : Filtration ℕ mΩ}
    {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT : IsMDPTrajectory P π_b 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ cbar rhobar : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hcbar : 1 ≤ cbar) (hcr : cbar ≤ rhobar) {n : ℕ} (hn : 1 ≤ n)
    (V₀ : EuclideanSpace ℝ S) {α : ℝ} (hα : 0 < α)
    (hstep : α * (n : ℝ) ≤ (1 - vTraceContractionFactor P π π_b γ cbar rhobar n) /
      (912 * (rhobar + 1) ^ 2 * vTraceEta γ cbar n ^ 2)) :
    let β₂ := vTraceContractionFactor P π π_b γ cbar rhobar n
    let η := vTraceEta γ cbar n
    let V := vTraceIterate R γ π π_b cbar rhobar n (fun _ ↦ α) S_seq A_seq V₀
    let Vπr : EuclideanSpace ℝ S :=
      WithLp.toLp 2 (mdpPolicyValue P R γ (vTracePolicyRho π π_b rhobar))
    (∀ k ≤ n, ∀ ω, (linftySeminorm S (V k ω - Vπr)) ^ 2 ≤
      (linftySeminorm S (V₀ - Vπr) + linftySeminorm S V₀ + 1) ^ 2) ∧
    ∀ k ≥ n, ∫ ω, (linftySeminorm S (V k ω - Vπr)) ^ 2 ∂μ ≤
      (linftySeminorm S (V₀ - Vπr) + linftySeminorm S V₀ + 1) ^ 2 *
        (1 - (1 - β₂) * α) ^ (k - n) +
      912 * (linftySeminorm S Vπr + 1) ^ 2 * (rhobar + 1) ^ 2 * η ^ 2 / (1 - β₂) *
        α * (n : ℝ) := by
  classical
  let _ : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  let _ : Nonempty A := univ_nonempty_iff.mp <|
    nonempty_of_sum_ne_zero (hErg.2.2.1.row_sum (Classical.arbitrary S) ▸ one_ne_zero)
  intro β₂ η V Vπr; let s₀ : S := Classical.arbitrary S
  have hl2_eq (x : EuclideanSpace ℝ S) : l2Seminorm S x = linftySeminorm S x :=
    le_antisymm (by rw [l2Seminorm_apply, EuclideanSpace.norm_eq, Fintype.sum_subsingleton _ s₀,
        Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]; exact abs_ofLp_le_linftySeminorm x s₀)
      ((linftySeminorm_le_iff (apply_nonneg _ _)).mpr fun i ↦ by
        simpa [Real.norm_eq_abs, l2Seminorm_apply] using PiLp.norm_apply_le x i)
  have hc0 : 0 < cbar := zero_lt_one.trans_le hcbar
  have hr1 : 1 ≤ rhobar := hcbar.trans hcr; have hr0 : 0 < rhobar := zero_lt_one.trans_le hr1
  have hη : 1 ≤ η := one_le_vTraceEta (mul_nonneg hγ.1.le hc0.le) hn
  have hβ := vTraceContractionFactor_mem_Ioo hErg hγ hcbar hcr hn
  have h1β0 : 0 < 1 - β₂ := sub_pos.mpr hβ.2
  obtain ⟨_, _, _, _, _, hS, hL, hθ, hℓ, hu, hg, hℓ_le, hu_le, _, hφ₁, hφ₂, hφ₃⟩ :=
    exists_l2_moreau_constants S hβ
  obtain ⟨_, _, _, _, hMC, _⟩ := hasGeometricTVMixing_stepWindowMatrix_vTrace hErg hn
  have hF : IsUniformlyLipschitzBounded (l2Seminorm S) (vTraceOp R γ π π_b cbar rhobar n)
      ((2 * rhobar + 1) * η) (rhobar * η) := by
    simpa only [isUniformlyLipschitzBounded_iff, hl2_eq] using
      isUniformlyLipschitzBounded_vTraceOp hErg.2.1 hErg.2.2.1 hR hγ.1.le hγ.2.le hc0.le hr0 hn
  have hbarF : IsExpectedContraction (l2Seminorm S) (expectedOp (vTraceOp R γ π π_b cbar rhobar n)
      (stepWindowStationary P π_b (vTraceStationary P π_b) n)) β₂ := by
    simpa only [isExpectedContraction_iff, hl2_eq] using
      isExpectedContraction_expectedOp_vTraceOp hErg R hγ hcbar hcr hn
  have hw := isAffineBoundedMartingaleDiff_zero (l2Seminorm S) (filtrationShift 𝒢 n) μ
    (saIterate (vTraceOp R γ π π_b cbar rhobar n) (fun _ ↦ α)
      (trajStepWindow S_seq A_seq n) 0 V₀)
  have htv : (stepWindowMatrix P π_b n).maxTvDist
      (stepWindowStationary P π_b (vTraceStationary P π_b) n) n ≤ α := by
    have h0 : (stepWindowMatrix P π_b n).maxTvDist
        (stepWindowStationary P π_b (vTraceStationary P π_b) n) n =
        (stepWindowMatrix P π_b n).maxTvDist
          (stepWindowStationary P π_b (vTraceStationary P π_b) n) (0 + n) := by rw [zero_add]
    rw [h0, maxTvDist_stepWindowMatrix_add hErg.1 hErg.2.2.1 _ hn]
    refine maxTvDist_le_of_forall hα.le fun ν hν ↦ ?_
    have hνeq : ν ᵥ* mdpPolicyTransitionMatrix P π_b ^ 0 = vTraceStationary P π_b := by
      ext s; rw [pow_zero, vecMul_one]
      have h1 := hν.sum_eq_one; have h2 := (isProbDist_vTraceStationary hErg).sum_eq_one
      rw [Fintype.sum_subsingleton _ s] at h1 h2; linarith
    rw [hνeq, tvDistVec_self]; exact hα.le
  have hA := vTrace_effLip_le (rhobar := rhobar) hη
  have hA0 : 0 < effLip ((2 * rhobar + 1) * η) 0 := by rw [effLip_def]; nlinarith
  have hcond : α * (n : ℝ) ≤
      min ((1 - β₂) / (228 * (effLip ((2 * rhobar + 1) * η) 0) ^ 2))
        (1 / (4 * effLip ((2 * rhobar + 1) * η) 0)) := by
    refine hstep.trans (le_min (div_le_div_of_nonneg_left h1β0.le (by positivity)
      (by nlinarith [pow_le_pow_left₀ hA0.le hA 2])) ?_)
    have h1 : 1 ≤ (rhobar + 1) * η := by nlinarith
    exact div_le_div₀ zero_le_one (by linarith [hβ.1]) (by positivity) (by nlinarith)
  have hsum0 : ∑ _j ∈ Ico 0 n, α ≤ 1 / (4 * effLip ((2 * rhobar + 1) * η) 0) := by
    rw [sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul, mul_comm]
    exact hcond.trans (min_le_right _ _)
  have hpost {k : ℕ} (hk : n ≤ k) := sa_constStep_from_lag (fun _ ↦ eq_zero_of_l2Seminorm_eq_zero)
    hS hθ hL hℓ hu hℓ_le hu_le hg hF hMC (isMarkovChain_trajStepWindow hErg.1 hErg.2.2.1 hT hn)
    hbarF hφ₁.le hφ₃.le h1β0 hφ₂.ge hw hα hn htv hcond hk
  have hfix : saFixedPoint (l2Seminorm S) (expectedOp (vTraceOp R γ π π_b cbar rhobar n)
      (stepWindowStationary P π_b (vTraceStationary P π_b) n)) = Vπr :=
    (hbarF.eq_saFixedPoint (fun _ ↦ eq_zero_of_l2Seminorm_eq_zero)
      (expectedOp_vTraceOp_mdpPolicyValue hErg R hγ hcbar hcr n)).symm
  have hVeq k ω : V k ω = saIterate (vTraceOp R γ π π_b cbar rhobar n) (fun _ ↦ α)
      (trajStepWindow S_seq A_seq n) 0 V₀ k ω :=
    vTraceIterate_eq_saIterate R γ π π_b cbar rhobar n (fun _ ↦ α) S_seq A_seq V₀ k ω
  have hc1 : saConstC1 (l2Seminorm S) V₀ Vπr (effLip ((2 * rhobar + 1) * η) 0)
      (effBound (rhobar * η) 0) ≤ (linftySeminorm S (V₀ - Vπr) + linftySeminorm S V₀ + 1) ^ 2 := by
    simp only [saConstC1_def, hl2_eq]; exact vTrace_c1_le V₀ Vπr hr1 hη
  refine ⟨fun k hk ω ↦ ?_, fun k hk ↦ ?_⟩
  · rw [hVeq k ω, ← hl2_eq]
    exact (sq_normC_saIterate_sub_le_saConstC1 hF hw.2.1 hw.2.2.1 hw.2.2.2 (fun _ ↦ hα.le) Vπr
      hsum0 hk ω).trans hc1
  · simp_rw [hVeq k]; have hk' := hpost hk; rw [hfix, one_mul] at hk'
    simp_rw [hl2_eq] at hk'
    have hA1 : 1 ≤ effLip ((2 * rhobar + 1) * η) 0 := by rw [effLip_def]; nlinarith
    have hαn : α ≤ 1 / 4 := ((le_mul_of_one_le_right hα.le (Nat.one_le_cast.mpr hn)).trans
      (hcond.trans (min_le_right _ _))).trans
      (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
    have hpow := mul_le_mul_of_nonneg_right hc1
      (pow_nonneg (show 0 ≤ 1 - (1 - β₂) * α by nlinarith [hα.le, hαn, hβ.1, hβ.2]) (k - n))
    have h2 : saConstC2 (l2Seminorm S) Vπr (effLip ((2 * rhobar + 1) * η) 0)
        (effBound (rhobar * η) 0) ≤
        4 * (rhobar + 1) ^ 2 * η ^ 2 * (linftySeminorm S Vπr + 1) ^ 2 := by
      simpa only [saConstC2_def, hl2_eq] using vTrace_c2_le Vπr hr0.le hη
    have hc2 : 228 * saConstC2 (l2Seminorm S) Vπr (effLip ((2 * rhobar + 1) * η) 0)
          (effBound (rhobar * η) 0) / (1 - β₂) * α * (n : ℝ) ≤
        912 * (linftySeminorm S Vπr + 1) ^ 2 * (rhobar + 1) ^ 2 * η ^ 2 / (1 - β₂) *
          α * (n : ℝ) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2 (by norm_num)) h1β0.le) hα.le)
        (Nat.cast_nonneg n)).trans_eq (by ring)
    linarith [hk', hpow, hc2]

end ConstantStepBounds

/-! ### 5. Corollary 3.2.1: Unbiasedness and Sample Complexity -/

section SampleComplexity
variable {S A Ω : Type*} [Fintype S] [Fintype A]

omit [Fintype S] in
/-- When $\pi(a \mid s) \le \bar{\rho}\,\pi_b(a \mid s)$ for all $(s, a)$, $D(s) = 1$. -/
theorem vTraceWeightRho_eq_one_of_le {π π_b : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    {rhobar : ℝ} (hrho : ∀ s a, π s a ≤ rhobar * π_b s a) (s : S) :
    vTraceWeightRho π π_b rhobar s = 1 := by
  simp_rw [vTraceWeightRho_def, min_eq_right (hrho s _)]; exact hπ.row_sum s

/-- When $\pi(a \mid s) \le \bar{\rho}\,\pi_b(a \mid s)$ for all $(s, a)$, $D_{\min} = 1$. -/
theorem vTraceMinD_eq_one_of_le [Nonempty S] {π π_b : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    {rhobar : ℝ} (hrho : ∀ s a, π s a ≤ rhobar * π_b s a) : vTraceMinD π π_b rhobar = 1 := by
  simp_rw [vTraceMinD_def, vTraceWeightRho_eq_one_of_le hπ hrho]; simp

omit [Fintype S] in
/-- When $\pi(a \mid s) \le \bar{\rho}\,\pi_b(a \mid s)$ for all $(s, a)$,
$\pi_{\bar{\rho}} = \pi$. -/
theorem vTracePolicyRho_eq_of_le {π π_b : Matrix S A ℝ} (hπ : IsStochasticMatrix π) {rhobar : ℝ}
    (hrho : ∀ s a, π s a ≤ rhobar * π_b s a) : vTracePolicyRho π π_b rhobar = π := by
  ext s a; rw [vTracePolicyRho_apply, vTraceWeightRho_eq_one_of_le hπ hrho s, div_one,
    min_eq_right (hrho s a)]

/-- When $\pi_b > 0$ everywhere, setting $\bar{\rho} = 1 / \min_{s,a}\pi_b(a \mid s)$ ensures
$1 \le \bar{\rho}$ and $\pi(a \mid s) \le \bar{\rho}\,\pi_b(a \mid s)$ for all $(s, a)$. -/
theorem one_le_inv_min_and_mul_of_pos [Nonempty S] [Nonempty A] {π π_b : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix π_b) (hb : ∀ s a, 0 < π_b s a) :
    let m := (univ : Finset (S × A)).inf' univ_nonempty (fun p ↦ π_b p.1 p.2)
    1 ≤ 1 / m ∧ ∀ s a, π s a ≤ (1 / m) * π_b s a := by
  intro m; have hm0 : 0 < m := (lt_inf'_iff univ_nonempty).mpr fun p _ ↦ hb p.1 p.2
  let s₀ := Classical.arbitrary S; let a₀ := Classical.arbitrary A
  have hb1 : m ≤ 1 := (inf'_le _ (mem_univ (s₀, a₀))).trans
    ((single_le_sum (fun b _ ↦ hπb.nonneg s₀ b) (mem_univ a₀)).trans_eq (hπb.row_sum s₀))
  refine ⟨(one_le_div hm0).mpr hb1, fun s a ↦ ?_⟩
  exact ((single_le_sum (fun b _ ↦ hπ.nonneg s b) (mem_univ a)).trans_eq (hπ.row_sum s)).trans
    ((one_div_mul_cancel hm0.ne').symm.trans_le (mul_le_mul_of_nonneg_left
      (inf'_le (fun p : S × A ↦ π_b p.1 p.2) (mem_univ (s, a))) (one_div_pos.mpr hm0).le))

/-- Explicit polylogarithmic multiplier in Corollary 3.2.1 (`\label{co:sc:Vtrace}`). -/
noncomputable def vTraceSampleConst (C₂ σ₂ : ℝ) (d : ℕ)
    (v₀Norm logN logRhobar logEta logInvOneSubGamma logInvKMin : ℝ) : ℝ :=
  let L_S := max 1 ((1 + max 0 (Real.log (C₂ / σ₂))) / Real.log (1 / σ₂))
  let Uτ := 58368 * Real.exp 1 * Real.log (d : ℝ)
  let logT := Real.log (32 * L_S * (Uτ + 1)) + logN + 2 * logRhobar + 2 * logEta +
    4 * logInvOneSubGamma + 2 * logInvKMin + 4
  let logZ := Real.log (6 * (2 * v₀Norm + 2) ^ 2 + 2) + 2 * logInvOneSubGamma + 2
  29884416 * L_S * Real.exp 1 * Real.log (d : ℝ) * logT * logZ + 8

/-- Unfolding formula for `vTraceSampleConst`. -/
theorem vTraceSampleConst_def (C₂ σ₂ : ℝ) (d : ℕ)
    (v₀Norm logN logRhobar logEta logInvOneSubGamma logInvKMin : ℝ) :
    vTraceSampleConst C₂ σ₂ d v₀Norm logN logRhobar logEta logInvOneSubGamma logInvKMin =
      let L_S := max 1 ((1 + max 0 (Real.log (C₂ / σ₂))) / Real.log (1 / σ₂))
      let Uτ := 58368 * Real.exp 1 * Real.log (d : ℝ)
      let logT := Real.log (32 * L_S * (Uτ + 1)) + logN + 2 * logRhobar + 2 * logEta +
        4 * logInvOneSubGamma + 2 * logInvKMin + 4
      let logZ := Real.log (6 * (2 * v₀Norm + 2) ^ 2 + 2) + 2 * logInvOneSubGamma + 2
      29884416 * L_S * Real.exp 1 * Real.log (d : ℝ) * logT * logZ + 8 := rfl

/-- Strict positivity of `vTraceSampleConst` in the valid MDP mixing regime. -/
theorem vTraceSampleConst_pos (C₂ σ₂ : ℝ) {d : ℕ} (hd : 2 ≤ d) (v₀Norm : ℝ)
    {logN logRhobar logEta logInvOneSubGamma logInvKMin : ℝ} (hn : 0 ≤ logN) (hr : 0 ≤ logRhobar)
    (he : 0 ≤ logEta) (hg : 0 ≤ logInvOneSubGamma) (hk : 0 ≤ logInvKMin) :
    0 < vTraceSampleConst C₂ σ₂ d v₀Norm logN logRhobar logEta logInvOneSubGamma logInvKMin := by
  rw [vTraceSampleConst_def]
  have hlogd : (0 : ℝ) < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast hd)
  have hL : (1 : ℝ) ≤ max 1 ((1 + max 0 (Real.log (C₂ / σ₂))) / Real.log (1 / σ₂)) :=
    le_max_left _ _
  have hel := mul_pos (Real.exp_pos 1) hlogd
  have hlT : 0 < Real.log (32 * max 1 ((1 + max 0 (Real.log (C₂ / σ₂))) / Real.log (1 / σ₂)) *
      (58368 * Real.exp 1 * Real.log (d : ℝ) + 1)) := Real.log_pos (by nlinarith)
  have hlZ : 0 < Real.log (6 * (2 * v₀Norm + 2) ^ 2 + 2) :=
    Real.log_pos (by nlinarith [sq_nonneg (2 * v₀Norm + 2)])
  positivity

private lemma vTraceIterate_integrable [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {mΩ : MeasurableSpace Ω} {P : S → A → S → ℝ} {π π_b : Matrix S A ℝ}
    (hErg : IsVTraceErgodic P π π_b) {𝒢 : Filtration ℕ mΩ} {S_seq : ℕ → Ω → S}
    {A_seq : ℕ → Ω → A} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT : IsMDPTrajectory P π_b 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ cbar rhobar : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hcbar : 1 ≤ cbar) (hcr : cbar ≤ rhobar) {n : ℕ} (hn : 1 ≤ n)
    (V₀ Vπ : EuclideanSpace ℝ S) (α : ℝ) (k : ℕ) :
    let f : Ω → ℝ := fun ω ↦ linftySeminorm S
      (vTraceIterate R γ π π_b cbar rhobar n (fun _ ↦ α) S_seq A_seq V₀ k ω - Vπ)
    Integrable f μ ∧ Integrable (fun ω ↦ (f ω) ^ 2) μ := by
  classical
  intro f
  have hF := isUniformlyLipschitzBounded_vTraceOp hErg.2.1 hErg.2.2.1 hR hγ.1.le hγ.2.le
    (zero_lt_one.trans_le hcbar).le (zero_lt_one.trans_le (hcbar.trans hcr)) hn
  have hw := isAffineBoundedMartingaleDiff_zero (linftySeminorm S) (filtrationShift 𝒢 n) μ
    (saIterate (vTraceOp R γ π π_b cbar rhobar n) (fun _ ↦ α) (trajStepWindow S_seq A_seq n) 0 V₀)
  have hVeq ω := vTraceIterate_eq_saIterate R γ π π_b cbar rhobar n (fun _ ↦ α) S_seq A_seq V₀ k ω
  obtain ⟨M, _, hM⟩ := hF.exists_seminorm_saIterate_le (fun _ ↦ α) (trajStepWindow S_seq A_seq n)
    hw.2.1 hw.2.2.1 hw.2.2.2 k
  have hsm : StronglyMeasurable (fun ω ↦
      vTraceIterate R γ π π_b cbar rhobar n (fun _ ↦ α) S_seq A_seq V₀ k ω - Vπ) := by
    simp_rw [hVeq]
    exact ((hF.stronglyMeasurable_saIterate (fun _ ↦ eq_zero_of_linftySeminorm_eq_zero)
      (fun _ ↦ α) (isMarkovChain_trajStepWindow hErg.1 hErg.2.2.1 hT hn).adapted
      hw.1.stronglyMeasurable_succ V₀ k).mono ((filtrationShift 𝒢 n).le k)).sub
      stronglyMeasurable_const
  have hc : Continuous (linftySeminorm S) := (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    have h1 := map_add_le_add (linftySeminorm S) (x - y) y
    have h2 := map_add_le_add (linftySeminorm S) (y - x) x
    rw [sub_add_cancel] at h1 h2; rw [map_sub_rev] at h2
    exact (abs_le.mpr ⟨by linarith, by linarith⟩ :
        |linftySeminorm S x - linftySeminorm S y| ≤ linftySeminorm S (x - y)).trans
      ((linftySeminorm_le_iff (norm_nonneg _)).mpr fun i ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i)).continuous
  have hfb ω : ‖f ω‖ ≤ M + linftySeminorm S Vπ := by
    dsimp only [f]; rw [Real.norm_of_nonneg (apply_nonneg _ _), hVeq ω]
    exact (map_sub_le_add (linftySeminorm S) _ _).trans (add_le_add (hM ω) le_rfl)
  exact ⟨Integrable.of_bound (hc.comp_stronglyMeasurable hsm).aestronglyMeasurable
      (M + linftySeminorm S Vπ) (Eventually.of_forall hfb),
    Integrable.of_bound ((hc.pow 2).comp_stronglyMeasurable hsm).aestronglyMeasurable
      ((M + linftySeminorm S Vπ) ^ 2) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (hfb ω) 2)⟩

private lemma vTrace_sampleConst_le {C₂ σ₂ γ rhobar η C_min K_min β₂ v₀Norm vπNorm diffNorm : ℝ}
    {d n : ℕ} (hd : 2 ≤ d) (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hr1 : 1 ≤ rhobar) (hη : 1 ≤ η)
    (hn : 1 ≤ n) (hK0 : 0 < K_min) (hK1 : K_min ≤ 1) (hC0 : 0 < C_min) (hC1 : C_min ≤ 1)
    (hβ : β₂ ∈ Set.Ioo (0 : ℝ) 1) (hq_eta : (1 - (γ * C_min) ^ n) / (1 - γ * C_min) ≤ η)
    (h1β_eq : 1 - β₂ = K_min * ((1 - γ) * (1 - (γ * C_min) ^ n) / (1 - γ * C_min)))
    (hv₀0 : 0 ≤ v₀Norm) (hvπ0 : 0 ≤ vπNorm) (hvπ_bd : vπNorm ≤ 1 / (1 - γ))
    (hdiff0 : 0 ≤ diffNorm) (hdiff_le : diffNorm ≤ v₀Norm + vπNorm) :
    let L_S := max 1 ((1 + max 0 (Real.log (C₂ / σ₂))) / Real.log (1 / σ₂))
    let τ₁ := (1 - β₂) / 2
    let τ₂ := 3648 * Real.exp 1 * (vπNorm + 1) ^ 2 * (Real.log (d : ℝ) / (1 - β₂) ^ 2) *
      (rhobar + 1) ^ 2 * η ^ 2
    let z₀ := 3 * (diffNorm + v₀Norm + 1) ^ 2
    1 < τ₂ ∧ sampleComplexityConst z₀ τ₂ (2 * L_S * n) (1 / 2) * (τ₂ / τ₁) ≤
      vTraceSampleConst C₂ σ₂ d v₀Norm (Real.log n) (Real.log rhobar) (Real.log η)
        (Real.log (1 / (1 - γ))) (Real.log (1 / K_min)) * ((1 / (1 - γ) ^ 5) *
        ((n : ℝ) * rhobar ^ 2 * η ^ 2 * (1 - γ * C_min) ^ 3 / (1 - (γ * C_min) ^ n) ^ 3) *
        K_min ^ (-3 : ℝ)) := by
  intro L_S τ₁ τ₂ z₀
  have h1γ0 : 0 < 1 - γ := sub_pos.mpr hγ.2; have h1γ1 : 1 - γ < 1 := by linarith only [hγ.1]
  have h1β0 : 0 < 1 - β₂ := sub_pos.mpr hβ.2; have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hLS : 1 ≤ L_S := le_max_left _ _
  have hL1 : 1 ≤ 2 * L_S * (n : ℝ) := by nlinarith only [hLS, hn1]
  have hlogd : (1 / 2 : ℝ) < Real.log (d : ℝ) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log zero_lt_two (Nat.ofNat_le_cast.mpr hd))
  have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have h2e : 1 < Real.exp 1 * Real.log (d : ℝ) := by nlinarith only [hexp, hlogd]
  have hτ₂_gt1 : 1 < τ₂ := by
    have h1 : 1 ≤ (vπNorm + 1) ^ 2 := by nlinarith only [hvπ0]
    have h2 : (1 - β₂) ^ 2 ≤ 1 := by nlinarith only [hβ.1, hβ.2]
    have h3 : 1 ≤ (rhobar + 1) ^ 2 * η ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hr1])) (one_le_pow₀ hη)
    have h4 : 1 < 3648 * Real.exp 1 * (vπNorm + 1) ^ 2 * Real.log (d : ℝ) := by
      nlinarith only [h1, h2e]
    rw [show τ₂ = 3648 * Real.exp 1 * (vπNorm + 1) ^ 2 * Real.log (d : ℝ) *
        ((rhobar + 1) ^ 2 * η ^ 2) / (1 - β₂) ^ 2 by dsimp [τ₂]; ring,
      one_lt_div (sq_pos_of_pos h1β0)]
    exact h2.trans_lt (h4.trans_le (le_mul_of_one_le_right (by positivity) h3))
  refine ⟨hτ₂_gt1, ?_⟩
  have h1 : (1 : ℝ) ≤ 1 / (1 - γ) := (one_le_div h1γ0).mpr h1γ1.le
  have hVsq : (vπNorm + 1) ^ 2 ≤ 4 / (1 - γ) ^ 2 :=
    (pow_le_pow_left₀ (by linarith only [hvπ0])
      (by linarith only [hvπ_bd, h1] : vπNorm + 1 ≤ 2 * (1 / (1 - γ))) 2).trans_eq
      (by rw [mul_pow, div_pow, one_pow]; ring)
  have hr_sq : (rhobar + 1) ^ 2 ≤ 4 * rhobar ^ 2 :=
    (pow_le_pow_left₀ (by linarith only [hr1]) (by linarith only [hr1] : rhobar + 1 ≤ 2 * rhobar)
      2).trans_eq (by ring)
  set q := γ * C_min
  have hq0 : 0 < q := mul_pos hγ.1 hC0
  have hq1 : q < 1 := (mul_le_of_le_one_right hγ.1.le hC1).trans_lt hγ.2
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1qn : 0 < 1 - q ^ n := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))
  have h1β_inv : 1 / (1 - β₂) ^ 2 ≤ 1 / ((1 - γ) ^ 2 * K_min ^ 2) := by
    have hq_le : 1 - q ≤ 1 - q ^ n :=
      sub_le_sub_left ((pow_le_pow_of_le_one hq0.le hq1.le hn).trans_eq (pow_one q)) 1
    have hle : K_min * (1 - γ) ≤ 1 - β₂ := by
      rw [h1β_eq]; exact (le_mul_of_one_le_right (mul_nonneg hK0.le h1γ0.le)
        ((one_le_div h1q).mpr hq_le)).trans_eq (by ring)
    exact (one_div_le_one_div_of_le (sq_pos_of_pos (mul_pos hK0 h1γ0))
      (pow_le_pow_left₀ (mul_nonneg hK0.le h1γ0.le) hle 2)).trans_eq (by ring)
  let Uτ := 58368 * Real.exp 1 * Real.log (d : ℝ)
  have hτ₂_le : τ₂ ≤ Uτ * rhobar ^ 2 * η ^ 2 / ((1 - γ) ^ 4 * K_min ^ 2) := by
    have hm : τ₂ ≤ 3648 * Real.exp 1 * (4 / (1 - γ) ^ 2) * Real.log (d : ℝ) *
        (1 / ((1 - γ) ^ 2 * K_min ^ 2)) * (4 * rhobar ^ 2) * η ^ 2 := by
      rw [show τ₂ = 3648 * Real.exp 1 * (vπNorm + 1) ^ 2 * Real.log (d : ℝ) * (1 / (1 - β₂) ^ 2) *
          (rhobar + 1) ^ 2 * η ^ 2 by dsimp [τ₂]; ring]; gcongr
    exact hm.trans_eq (by dsimp [Uτ]; field_simp [h1γ0.ne', hK0.ne']; ring)
  have hlogT : Real.log (16 * (2 * L_S * (n : ℝ)) * (τ₂ + 1)) + 4 ≤
      Real.log (32 * L_S * (Uτ + 1)) + Real.log n + 2 * Real.log rhobar + 2 * Real.log η +
        4 * Real.log (1 / (1 - γ)) + 2 * Real.log (1 / K_min) + 4 := by
    have hinv_prod : 1 ≤ rhobar ^ 2 * η ^ 2 / ((1 - γ) ^ 4 * K_min ^ 2) :=
      (one_le_div (by positivity)).mpr ((mul_le_of_le_one_left (pow_nonneg hK0.le 2)
        (pow_le_one₀ h1γ0.le h1γ1.le)).trans (pow_le_one₀ hK0.le hK1) |>.trans
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr1) (one_le_pow₀ hη)))
    have hmul : 16 * (2 * L_S * (n : ℝ)) * (τ₂ + 1) ≤ 32 * L_S * (Uτ + 1) * (n : ℝ) * rhobar ^ 2 *
        η ^ 2 * (1 / (1 - γ)) ^ 4 * (1 / K_min) ^ 2 := by
      have hsum : τ₂ + 1 ≤ (Uτ + 1) * rhobar ^ 2 * η ^ 2 / ((1 - γ) ^ 4 * K_min ^ 2) :=
        (add_le_add hτ₂_le hinv_prod).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
        (by field_simp [h1γ0.ne', hK0.ne']; ring)
    have hl := Real.log_le_log (by positivity) hmul
    rw [Real.log_mul (by positivity) (pow_ne_zero 2 (one_div_ne_zero hK0.ne')),
      Real.log_mul (by positivity) (pow_ne_zero 4 (one_div_ne_zero h1γ0.ne')),
      Real.log_mul (by positivity) (pow_ne_zero 2 (by positivity)),
      Real.log_mul (by positivity) (pow_ne_zero 2 (by positivity)),
      Real.log_mul (by positivity) (zero_lt_one.trans_le hn1).ne', Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_pow] at hl; linarith only [hl]
  have hz₀_le : z₀ ≤ 3 * (2 * v₀Norm + 2) ^ 2 * (1 / (1 - γ)) ^ 2 := by
    have h0 : 2 * v₀Norm ≤ 2 * v₀Norm * (1 / (1 - γ)) := le_mul_of_one_le_right (by positivity) h1
    have hs : diffNorm + v₀Norm + 1 ≤ (2 * v₀Norm + 2) * (1 / (1 - γ)) := by
      rw [add_mul]; linarith only [hdiff_le, hvπ_bd, h1, h0]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hdiff0, hv₀0]) hs 2)
      (by norm_num)).trans_eq (by ring)
  have hlogZ : Real.log (2 * (z₀ + 1)) + 2 ≤
      Real.log (6 * (2 * v₀Norm + 2) ^ 2 + 2) + 2 * Real.log (1 / (1 - γ)) + 2 := by
    have hmul : 2 * (z₀ + 1) ≤ (6 * (2 * v₀Norm + 2) ^ 2 + 2) * (1 / (1 - γ)) ^ 2 := by
      rw [add_mul]; linarith only [hz₀_le, one_le_pow₀ h1 (n := 2)]
    have hl := Real.log_le_log (by positivity) hmul
    rw [Real.log_mul (by positivity) (pow_ne_zero 2 (one_div_ne_zero h1γ0.ne')), Real.log_pow,
      Nat.cast_ofNat] at hl; linarith only [hl]
  have hKpow : K_min ^ (-3 : ℝ) = 1 / K_min ^ 3 := by
    rw [← Real.rpow_natCast K_min 3, Real.rpow_neg hK0.le, Nat.cast_ofNat, one_div]
  set B := (1 / (1 - γ) ^ 5) * ((n : ℝ) * rhobar ^ 2 * η ^ 2 * (1 - q) ^ 3 / (1 - q ^ n) ^ 3) *
    K_min ^ (-3 : ℝ)
  have hLτ : (2 * L_S * (n : ℝ)) * (τ₂ / τ₁) ≤
      (233472 * L_S * Real.exp 1 * Real.log (d : ℝ)) * B := by
    have heq : τ₂ / τ₁ = 7296 * Real.exp 1 * (vπNorm + 1) ^ 2 * Real.log (d : ℝ) *
        (rhobar + 1) ^ 2 * η ^ 2 * (1 / (1 - β₂) ^ 3) := by
      dsimp [τ₁, τ₂]; field_simp [h1β0.ne']; ring
    have h1β3 : 1 / (1 - β₂) ^ 3 = (1 - q) ^ 3 / ((1 - q ^ n) ^ 3 * (1 - γ) ^ 3 * K_min ^ 3) := by
      rw [h1β_eq]; field_simp [h1γ0.ne', hK0.ne', h1q.ne', h1qn.ne']
    rw [heq]; refine (mul_le_mul_of_nonneg_left (by gcongr) (by positivity) : (2 * L_S * n) * _ ≤
      (2 * L_S * n) * (7296 * Real.exp 1 * (4 / (1 - γ) ^ 2) * Real.log (d : ℝ) *
        (4 * rhobar ^ 2) * η ^ 2 * (1 / (1 - β₂) ^ 3))).trans_eq ?_
    dsimp only [B]; rw [h1β3, hKpow]; field_simp [h1γ0.ne', hK0.ne', h1qn.ne']; ring
  have h4τ₁ : (4 / τ₂) * (τ₂ / τ₁) ≤ 8 * B := by
    have heq : (4 / τ₂) * (τ₂ / τ₁) = 8 * ((1 - q) / (1 - q ^ n)) / (K_min * (1 - γ)) := by
      dsimp only [τ₁]; rw [h1β_eq]
      field_simp [(zero_lt_one.trans hτ₂_gt1).ne', h1β0.ne', h1γ0.ne', hK0.ne', h1q.ne', h1qn.ne']
      ring
    have hq_bd : (1 - q) / (1 - q ^ n) ≤
        n * rhobar ^ 2 * η ^ 2 * (1 - q) ^ 3 / (1 - q ^ n) ^ 3 := by
      rw [show (1 - q) / (1 - q ^ n) = ((1 - q ^ n) / (1 - q)) ^ 2 * (1 - q) ^ 3 / (1 - q ^ n) ^ 3
          by field_simp [h1q.ne', h1qn.ne']]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (by positivity) hq_eta 2).trans (le_mul_of_one_le_left (by positivity)
          (one_le_mul_of_one_le_of_one_le hn1 (one_le_pow₀ hr1 (n := 2))))) (by positivity))
        (by positivity)).trans_eq (by ring)
    have hden : K_min ^ 3 * (1 - γ) ^ 5 ≤ K_min * (1 - γ) :=
      (mul_le_of_le_one_left (by positivity) ((mul_le_of_le_one_left (pow_nonneg h1γ0.le 4)
        (pow_le_one₀ hK0.le hK1 (n := 2))).trans (pow_le_one₀ h1γ0.le h1γ1.le (n := 4)))).trans_eq'
        (by ring)
    rw [heq]; dsimp only [B]; rw [hKpow]
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hq_bd (by positivity))
      (by positivity) hden).trans_eq (by field_simp [h1γ0.ne', hK0.ne', h1qn.ne'])
  rw [sampleComplexityConst_def, one_div_one_div, add_mul]
  have hlt1 : 0 ≤ Real.log (16 * (2 * L_S * (n : ℝ)) * (τ₂ + 1)) + 4 :=
    add_nonneg (Real.log_nonneg (by nlinarith only [hL1, hτ₂_gt1])) (by norm_num)
  have hlz1 : 0 ≤ Real.log (2 * (z₀ + 1)) + 2 :=
    add_nonneg (Real.log_nonneg (by dsimp [z₀]; nlinarith only [hdiff0, hv₀0])) (by norm_num)
  have htau : 1 + 1 / τ₂ ≤ 2 := by linarith only [div_le_self zero_le_one hτ₂_gt1.le]
  have hprod := mul_le_mul (mul_le_mul (mul_le_mul htau hlogT hlt1 zero_le_two) hlogZ hlz1
    (mul_nonneg zero_le_two (hlt1.trans hlogT))) hLτ
    (mul_nonneg (by positivity) (div_nonneg (zero_lt_one.trans hτ₂_gt1).le (half_pos h1β0).le))
    (mul_nonneg (mul_nonneg zero_le_two (hlt1.trans hlogT)) (hlz1.trans hlogZ))
  have ht1 : 32 * (2 * L_S * (n : ℝ)) * (1 + 1 / τ₂) *
      (Real.log (16 * (2 * L_S * (n : ℝ)) * (τ₂ + 1)) + 4) * 2 * (Real.log (2 * (z₀ + 1)) + 2) *
      (τ₂ / τ₁) ≤ 29884416 * L_S * Real.exp 1 * Real.log (d : ℝ) *
      (Real.log (32 * L_S * (Uτ + 1)) + Real.log n + 2 * Real.log rhobar + 2 * Real.log η +
        4 * Real.log (1 / (1 - γ)) + 2 * Real.log (1 / K_min) + 4) *
      (Real.log (6 * (2 * v₀Norm + 2) ^ 2 + 2) + 2 * Real.log (1 / (1 - γ)) + 2) * B :=
    (show _ = 64 * ((1 + 1 / τ₂) * (Real.log (16 * (2 * L_S * (n : ℝ)) * (τ₂ + 1)) + 4) *
      (Real.log (2 * (z₀ + 1)) + 2) * ((2 * L_S * (n : ℝ)) * (τ₂ / τ₁))) by ring).trans_le
      ((mul_le_mul_of_nonneg_left hprod (by norm_num)).trans_eq (by ring))
  exact (add_le_add ht1 h4τ₁).trans_eq (by rw [vTraceSampleConst_def]; dsimp only [Uτ, L_S]; ring)

/-- Corollary 3.2.1 (`\label{co:sc:Vtrace}`): explicit constant-step sample complexity of
unbiased off-policy V-trace (`π ≤ rhobar • π_b`). -/
theorem vTrace_sampleComplexity [DecidableEq S] [Nonempty S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {mΩ : MeasurableSpace Ω} {P : S → A → S → ℝ} {π π_b : Matrix S A ℝ}
    (hErg : IsVTraceErgodic P π π_b) (hd : 2 ≤ Fintype.card S) {𝒢 : Filtration ℕ mΩ}
    {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT : IsMDPTrajectory P π_b 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ cbar rhobar : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hcbar : 1 ≤ cbar) (hcr : cbar ≤ rhobar) (hrho : ∀ s a, π s a ≤ rhobar * π_b s a)
    {n : ℕ} (hn : 1 ≤ n) (V₀ : EuclideanSpace ℝ S) {C₂ σ₂ : ℝ} (hσ₂ : σ₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ k : ℕ, (mdpPolicyTransitionMatrix P π_b).maxTvDist
      (vTraceStationary P π_b) k ≤ C₂ * σ₂ ^ k) :
    let Vπ : EuclideanSpace ℝ S := WithLp.toLp 2 (mdpPolicyValue P R γ π)
    let K_min := vTraceMinStationary P π_b
    let C_min := vTraceMinC π π_b cbar
    let η := vTraceEta γ cbar n
    let C_V := vTraceSampleConst C₂ σ₂ (Fintype.card S) (linftySeminorm S V₀) (Real.log n)
      (Real.log rhobar) (Real.log η) (Real.log (1 / (1 - γ))) (Real.log (1 / K_min))
    0 < C_V ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ α ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ K : ℕ,
      (mdpPolicyTransitionMatrix P π_b).mixingTime (vTraceStationary P π_b) α + n ≤ K ∧
      (K : ℝ) ≤ C_V * (Real.log (1 / ε) ^ 2 / ε ^ 2) * (1 / (1 - γ) ^ 5) *
        ((n : ℝ) * rhobar ^ 2 * η ^ 2 * (1 - γ * C_min) ^ 3 /
          (1 - (γ * C_min) ^ n) ^ 3) * K_min ^ (-3 : ℝ) ∧
      ∀ k ≥ K, ∫ ω, linftySeminorm S
        (vTraceIterate R γ π π_b cbar rhobar n (fun _ ↦ α) S_seq A_seq V₀ k ω - Vπ) ∂μ ≤ ε := by
  classical
  intro Vπ K_min C_min η C_V
  have h1γ0 : 0 < 1 - γ := sub_pos.mpr hγ.2; have h1γ1 : 1 - γ < 1 := by linarith only [hγ.1]
  have hr1 : 1 ≤ rhobar := hcbar.trans hcr; have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hη : 1 ≤ η := one_le_vTraceEta (mul_nonneg hγ.1.le (zero_lt_one.trans_le hcbar).le) hn
  have hK0 : 0 < K_min := vTraceMinStationary_pos hErg
  have hK1 : K_min ≤ 1 := vTraceMinStationary_le_one hErg
  obtain ⟨hC0, hCD, hD1⟩ := vTraceMinC_pos_le_vTraceMinD hErg hcbar hcr
  have hC1 : C_min ≤ 1 := hCD.trans hD1
  refine ⟨vTraceSampleConst_pos C₂ σ₂ hd _ (Real.log_nonneg hn1) (Real.log_nonneg hr1)
    (Real.log_nonneg hη) (Real.log_nonneg (one_le_one_div h1γ0 h1γ1.le))
    (Real.log_nonneg (one_le_one_div hK0 hK1)), fun ε hε ↦ ?_⟩
  let β₂ := vTraceContractionFactor P π π_b γ cbar rhobar n
  have hβ := vTraceContractionFactor_mem_Ioo hErg hγ hcbar hcr hn
  have h1β0 : 0 < 1 - β₂ := sub_pos.mpr hβ.2
  have hlogd : (1 / 2 : ℝ) < Real.log (Fintype.card S) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log zero_lt_two (Nat.ofNat_le_cast.mpr hd))
  let t_α α := (mdpPolicyTransitionMatrix P π_b).mixingTime (vTraceStationary P π_b) α + n
  let M := (1 - β₂) ^ 2 /
    (7296 * Real.exp 1 * (rhobar + 1) ^ 2 * η ^ 2 * Real.log (Fintype.card S))
  let τ₁ := (1 - β₂) / 2
  let τ₂ := 3648 * Real.exp 1 * (linftySeminorm S Vπ + 1) ^ 2 *
    (Real.log (Fintype.card S) / (1 - β₂) ^ 2) * (rhobar + 1) ^ 2 * η ^ 2
  let z₀ := 3 * (linftySeminorm S (V₀ - Vπ) + linftySeminorm S V₀ + 1) ^ 2
  let L_S := max 1 ((1 + max 0 (Real.log (C₂ / σ₂))) / Real.log (1 / σ₂))
  let L := 2 * L_S * (n : ℝ)
  have hLS : 1 ≤ L_S := le_max_left _ _
  have hL1 : 1 ≤ L := by nlinarith only [hLS, hn1]
  obtain ⟨_, _, _, _, hMC_S⟩ := hasGeometricTVMixing_vTrace_policy hErg
  have hC₂_pos : 0 < C₂ := by
    have h0 := hmix 0; rw [pow_zero, mul_one] at h0
    let _ : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le ((half_le_maxTvDist_zero
      (mdpPolicyTransitionMatrix P π_b) (isProbDist_vTraceStationary hErg)).trans h0)
  have ht_bd α (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) : (t_α α : ℝ) ≤ L * (Real.log (1 / α) + 1) := by
    have hMC_fix : HasGeometricTVMixing (mdpPolicyTransitionMatrix P π_b)
        (vTraceStationary P π_b) C₂ σ₂ :=
      ⟨hMC_S.1, hMC_S.2.1, hMC_S.2.2.1, hMC_S.2.2.2.1, hC₂_pos, hσ₂.1, hσ₂.2, hmix⟩
    have hlogα : 0 ≤ Real.log (1 / α) := Real.log_nonneg (one_le_one_div hα.1 (by linarith [hα.2]))
    have hnum : Real.log (1 / α) + Real.log (C₂ / σ₂) ≤
        (1 + max 0 (Real.log (C₂ / σ₂))) * (Real.log (1 / α) + 1) := by
      nlinarith only [hlogα, le_max_left (0 : ℝ) (Real.log (C₂ / σ₂)),
        le_max_right (0 : ℝ) (Real.log (C₂ / σ₂))]
    have hmix_α : ((mdpPolicyTransitionMatrix P π_b).mixingTime (vTraceStationary P π_b) α : ℝ) ≤
        L_S * (Real.log (1 / α) + 1) :=
      (hMC_fix.mixingTime_le_max_log hα.1).trans (max_le (mul_nonneg (by positivity) (by linarith))
        (((div_le_div_of_nonneg_right hnum (Real.log_pos (one_lt_one_div hσ₂.1 hσ₂.2)).le).trans_eq
          (div_mul_eq_mul_div ..).symm).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))))
    have h1 : L_S * (Real.log (1 / α) + 1) ≤ L_S * n * (Real.log (1 / α) + 1) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hn1)
        (by linarith only [hlogα])
    have h2 : (n : ℝ) ≤ L_S * n * (Real.log (1 / α) + 1) :=
      (le_mul_of_one_le_right (Nat.cast_nonneg n)
        (one_le_mul_of_one_le_of_one_le hLS (le_add_of_nonneg_left hlogα))).trans_eq (by ring)
    rw [show (t_α α : ℝ) = _ + n from by dsimp [t_α]; push_cast; rfl]
    dsimp [L]; linarith only [hmix_α, h1, h2]
  have hτ₂M : 1 / 2 ≤ τ₂ * M := by
    have heq : τ₂ * M = (linftySeminorm S Vπ + 1) ^ 2 / 2 := by
      dsimp only [τ₂, M]
      field_simp [h1β0.ne', (by linarith only [hlogd] : Real.log (Fintype.card S) ≠ 0)]; ring
    rw [heq]; exact div_le_div_of_nonneg_right
      (by nlinarith only [apply_nonneg (linftySeminorm S) Vπ]) (by norm_num)
  have hVπ_bd : linftySeminorm S Vπ ≤ 1 / (1 - γ) :=
    (linftySeminorm_le_iff (by positivity)).mpr fun s ↦ by
      rw [WithLp.ofLp_toLp]
      exact abs_mdpPolicyValue_le_inv_one_sub hErg.1 hR hγ.1.le hγ.2 hErg.2.1 s
  have hq1 : γ * C_min < 1 := (mul_le_of_le_one_right hγ.1.le hC1).trans_lt hγ.2
  have hq_eta : (1 - (γ * C_min) ^ n) / (1 - γ * C_min) ≤ η := by
    dsimp only [η]; rw [← neg_sub (γ * C_min) 1, ← neg_sub ((γ * C_min) ^ n) 1, neg_div_neg_eq,
      ← geom_sum_eq hq1.ne, vTraceEta_def]
    exact sum_le_sum fun i _ ↦ pow_le_pow_left₀ (mul_nonneg hγ.1.le hC0.le)
      (mul_le_mul_of_nonneg_left (hC1.trans hcbar) hγ.1.le) i
  have h1β_eq : 1 - β₂ = K_min * ((1 - γ) * (1 - (γ * C_min) ^ n) / (1 - γ * C_min)) := by
    dsimp only [β₂, K_min, C_min]; rw [vTraceContractionFactor_def]
    rw [vTraceMinD_eq_one_of_le hErg.2.1 hrho, mul_one]; ring
  obtain ⟨hτ₂_gt1, hsc⟩ := vTrace_sampleConst_le (C₂ := C₂) (σ₂ := σ₂) hd hγ hr1 hη hn hK0 hK1 hC0
    hC1 hβ hq_eta h1β_eq (apply_nonneg _ _) (apply_nonneg _ _) hVπ_bd (apply_nonneg _ _)
    (map_sub_le_add (linftySeminorm S) V₀ Vπ)
  let z' : ℝ → ℕ → ℝ := fun α k ↦ if α * (t_α α : ℝ) ≤ M then ∫ ω, (linftySeminorm S
      (vTraceIterate R γ π π_b cbar rhobar n (fun _ ↦ α) S_seq A_seq V₀ k ω - Vπ)) ^ 2 ∂μ
    else (1 / 2 : ℝ)
  have hz_bd α (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) k (hk : t_α α ≤ k) :
      z' α k ≤ z₀ * (1 - τ₁ * α) ^ (k - t_α α) + τ₂ * α * (t_α α : ℝ) := by
    dsimp only [z']; split_ifs with hstep
    · have hbd := (vTrace_constStep_bound hErg hd hT hR hγ hcbar hcr hn V₀ hα.1 hstep).2 k hk
      rw [vTracePolicyRho_eq_of_le hErg.2.1 hrho] at hbd
      dsimp only [z₀, τ₁, τ₂, t_α, β₂, Vπ]
      simpa only [show (1 - vTraceContractionFactor P π π_b γ cbar rhobar n) / 2 * α =
        (1 - vTraceContractionFactor P π π_b γ cbar rhobar n) * α / 2 by ring] using hbd
    · push Not at hstep
      have hr : 0 ≤ z₀ * (1 - τ₁ * α) ^ (k - t_α α) := mul_nonneg (by dsimp [z₀]; positivity)
        (pow_nonneg (by dsimp only [τ₁]; nlinarith only [hα.1, hα.2, hβ.1, hβ.2]) _)
      have hmul : τ₂ * M ≤ τ₂ * α * (t_α α : ℝ) :=
        (mul_le_mul_of_nonneg_left hstep.le (by positivity)).trans_eq (mul_assoc _ _ _).symm
      linarith only [hτ₂M, hr, hmul]
  obtain ⟨α, hα, K, htK, hK_bd, hzK⟩ := exists_sampleComplexity_explicit (half_pos h1β0)
    (by linarith only [hβ.1]) (zero_lt_one.trans hτ₂_gt1) (by dsimp [z₀]; positivity)
    hL1 (by norm_num) le_rfl hz_bd ht_bd hε
  have hstep : α * (t_α α : ℝ) ≤ M := by
    by_contra! hgt; have hz := hzK K le_rfl; dsimp only [z'] at hz
    simp only [hgt.not_ge, ↓reduceIte] at hz; nlinarith only [hε.1, hε.2, hz]
  refine ⟨α, hα, K, htK, hK_bd.trans ?_, fun k hk ↦ ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right hsc (show 0 ≤ Real.log (1 / ε) ^ 2 / ε ^ 2 by positivity)
    rw [← mul_div_assoc] at h1; exact h1.trans_eq (by ring)
  · have hsq : ∫ ω, (linftySeminorm S (vTraceIterate R γ π π_b cbar rhobar n (fun _ ↦ α)
        S_seq A_seq V₀ k ω - Vπ)) ^ 2 ∂μ ≤ ε ^ 2 := by
      have hz := hzK k hk; dsimp only [z'] at hz; simpa only [hstep, ↓reduceIte] using hz
    obtain ⟨hint1, hint2⟩ := vTraceIterate_integrable hErg hT hR hγ hcbar hcr hn V₀ Vπ α k
    exact integral_seminorm_le_of_sq_le (linftySeminorm S) hε.1.le hint1 hint2 hsq

/-- Existential Corollary 3.2.1 (`\label{co:sc:Vtrace}`) without explicit mixing parameters. -/
theorem exists_vTrace_sampleComplexity [DecidableEq S] [Nonempty S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {mΩ : MeasurableSpace Ω} {P : S → A → S → ℝ} {π π_b : Matrix S A ℝ}
    (hErg : IsVTraceErgodic P π π_b) (hd : 2 ≤ Fintype.card S) {𝒢 : Filtration ℕ mΩ}
    {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT : IsMDPTrajectory P π_b 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ cbar rhobar : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hcbar : 1 ≤ cbar) (hcr : cbar ≤ rhobar) (hrho : ∀ s a, π s a ≤ rhobar * π_b s a)
    {n : ℕ} (hn : 1 ≤ n) (V₀ : EuclideanSpace ℝ S) :
    ∃ C_V > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ α ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ K : ℕ,
      (mdpPolicyTransitionMatrix P π_b).mixingTime (vTraceStationary P π_b) α + n ≤ K ∧
      (K : ℝ) ≤ C_V * (Real.log (1 / ε) ^ 2 / ε ^ 2) * (1 / (1 - γ) ^ 5) *
        ((n : ℝ) * rhobar ^ 2 * vTraceEta γ cbar n ^ 2 * (1 - γ * vTraceMinC π π_b cbar) ^ 3 /
          (1 - (γ * vTraceMinC π π_b cbar) ^ n) ^ 3) *
        vTraceMinStationary P π_b ^ (-3 : ℝ) ∧
      ∀ k ≥ K, ∫ ω, linftySeminorm S (vTraceIterate R γ π π_b cbar rhobar n (fun _ ↦ α)
        S_seq A_seq V₀ k ω - WithLp.toLp 2 (mdpPolicyValue P R γ π)) ∂μ ≤ ε :=
  let ⟨_, _, _, hσ₂, hMC⟩ := hasGeometricTVMixing_vTrace_policy hErg
  ⟨_, vTrace_sampleComplexity hErg hd hT hR hγ hcbar hcr hrho hn V₀ hσ₂ hMC.2.2.2.2.2.2.2⟩

/-- Literal Corollary 3.2.1 with $\bar{\rho} = 1 / \min_{s,a}\pi_b(a \mid s)$ when
$\pi_b > 0$ everywhere. -/
theorem vTrace_sampleComplexity_of_inv_min [DecidableEq S] [Nonempty S] [Nonempty A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {mΩ : MeasurableSpace Ω} {P : S → A → S → ℝ} {π π_b : Matrix S A ℝ}
    (hErg : IsVTraceErgodic P π π_b) (hb : ∀ s a, 0 < π_b s a) (hd : 2 ≤ Fintype.card S)
    {𝒢 : Filtration ℕ mΩ} {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hT : IsMDPTrajectory P π_b 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ cbar : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hcbar : 1 ≤ cbar)
    (hcr : cbar ≤ 1 / (univ : Finset (S × A)).inf' univ_nonempty (fun p ↦ π_b p.1 p.2))
    {n : ℕ} (hn : 1 ≤ n) (V₀ : EuclideanSpace ℝ S) :
    let rhobar := 1 / (univ : Finset (S × A)).inf' univ_nonempty (fun p ↦ π_b p.1 p.2)
    ∃ C_V > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ α ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ K : ℕ,
      (mdpPolicyTransitionMatrix P π_b).mixingTime (vTraceStationary P π_b) α + n ≤ K ∧
      (K : ℝ) ≤ C_V * (Real.log (1 / ε) ^ 2 / ε ^ 2) * (1 / (1 - γ) ^ 5) *
        ((n : ℝ) * rhobar ^ 2 * vTraceEta γ cbar n ^ 2 * (1 - γ * vTraceMinC π π_b cbar) ^ 3 /
          (1 - (γ * vTraceMinC π π_b cbar) ^ n) ^ 3) *
        vTraceMinStationary P π_b ^ (-3 : ℝ) ∧
      ∀ k ≥ K, ∫ ω, linftySeminorm S (vTraceIterate R γ π π_b cbar rhobar n (fun _ ↦ α)
        S_seq A_seq V₀ k ω - WithLp.toLp 2 (mdpPolicyValue P R γ π)) ∂μ ≤ ε :=
  exists_vTrace_sampleComplexity hErg hd hT hR hγ hcbar hcr
    (one_le_inv_min_and_mul_of_pos hErg.2.1 hErg.2.2.1 hb).2 hn V₀

end SampleComplexity

/-! ### 6. Theorem C.1: Linear Diminishing-Step Finite-Sample Bound -/

section DiminishingStepBounds
variable {S A Ω : Type*} [Fintype S] [Fintype A]

/-- Theorem C.1 (`\label{thm:V-trace-diminishing}`): finite-sample MSE bound for off-policy
V-trace with linear diminishing steps $\alpha_k = \frac{4}{(1 - \beta_2)(k + h)}$. -/
theorem vTrace_linearStep_bound [DecidableEq S] [Nonempty S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {mΩ : MeasurableSpace Ω} {P : S → A → S → ℝ} {π π_b : Matrix S A ℝ}
    (hErg : IsVTraceErgodic P π π_b) (hd : 2 ≤ Fintype.card S) {𝒢 : Filtration ℕ mΩ}
    {S_seq : ℕ → Ω → S} {A_seq : ℕ → Ω → A} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT : IsMDPTrajectory P π_b 𝒢 S_seq A_seq μ) {R : S → A → ℝ}
    (hR : ∀ s a, R s a ∈ Set.Icc (0 : ℝ) 1) {γ cbar rhobar : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hcbar : 1 ≤ cbar) (hcr : cbar ≤ rhobar) {n : ℕ} (hn : 1 ≤ n)
    (V₀ : EuclideanSpace ℝ S) :
    let β₂ := vTraceContractionFactor P π π_b γ cbar rhobar n
    let η := vTraceEta γ cbar n
    let α₀ := 4 / (1 - β₂)
    let Vπr : EuclideanSpace ℝ S :=
      WithLp.toLp 2 (mdpPolicyValue P R γ (vTracePolicyRho π π_b rhobar))
    let cV1' := 3 * (linftySeminorm S (V₀ - Vπr) + linftySeminorm S V₀ + 1) ^ 2
    let cV2' := 233472 * Real.exp 1 ^ 2 * (linftySeminorm S Vπr + 1) ^ 2
    ∃ h_bar ≥ (1 : ℝ), ∀ h ≥ h_bar, ∃ K₀ ≥ 1,
      let α := polyStepSeq α₀ h 1
      let V := vTraceIterate R γ π π_b cbar rhobar n α S_seq A_seq V₀
      (∀ k ≤ K₀, ∀ ω, (linftySeminorm S (V k ω - Vπr)) ^ 2 ≤
        (linftySeminorm S (V₀ - Vπr) + linftySeminorm S V₀ + 1) ^ 2) ∧
      ∀ k ≥ K₀, ∫ ω, (linftySeminorm S (V k ω - Vπr)) ^ 2 ∂μ ≤
        cV1' * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) +
        cV2' * (Real.log (Fintype.card S) / (1 - β₂) ^ 3) * (rhobar + 1) ^ 2 * η ^ 2 *
          (((mdpPolicyTransitionMatrix P π_b).mixingTime (vTraceStationary P π_b) (α k) +
            n : ℕ) : ℝ) / ((k : ℝ) + h) := by
  classical
  intro β₂ η α₀ Vπr cV1' cV2'
  let _ : Nonempty A := univ_nonempty_iff.mp <|
    nonempty_of_sum_ne_zero (hErg.2.2.1.row_sum (Classical.arbitrary S) ▸ one_ne_zero)
  have hc0 : 0 < cbar := zero_lt_one.trans_le hcbar
  have hr1 : 1 ≤ rhobar := hcbar.trans hcr; have hr0 : 0 < rhobar := zero_lt_one.trans_le hr1
  have hη : 1 ≤ η := one_le_vTraceEta (mul_nonneg hγ.1.le hc0.le) hn
  have hβ := vTraceContractionFactor_mem_Ioo hErg hγ hcbar hcr hn
  have h1β0 : 0 < 1 - β₂ := sub_pos.mpr hβ.2; have hα₀ : 0 < α₀ := div_pos (by norm_num) h1β0
  obtain ⟨_, _, _, _, _, hS, hL, hθ, hℓ, hu, hg, hℓ_le, hu_le, _, hφ₁, _, hφ₂, _, _, hφ₃⟩ :=
    exists_linfty_moreau_constants S hd hβ
  obtain ⟨_, _, _, _, hMC, _⟩ := hasGeometricTVMixing_stepWindowMatrix_vTrace hErg hn
  obtain ⟨_, _, _, _, hMC_S⟩ := hasGeometricTVMixing_vTrace_policy hErg
  let φ₃ := 456 * Real.exp 1 * Real.log (Fintype.card S) / (1 - β₂)
  have hlog : 0 < Real.log (Fintype.card S) := Real.log_pos (by exact_mod_cast hd)
  let M : ℝ := (1 - β₂) ^ 2 /
    (7296 * Real.exp 1 * (rhobar + 1) ^ 2 * η ^ 2 * Real.log (Fintype.card S))
  obtain ⟨h_bar, hh1, hth⟩ :=
    exists_polyStep_lag_threshold hMC_S (by positivity : 0 < M) hα₀ zero_lt_one le_rfl n
  refine ⟨h_bar, hh1, fun h hh ↦ ?_⟩; have hh_1 : 1 ≤ h := hh1.trans hh
  obtain ⟨_, K₀, hK₀1, hinit, hpost⟩ := hth h hh
  let α := polyStepSeq α₀ h 1
  let T : ℕ → ℕ := fun j ↦
    (mdpPolicyTransitionMatrix P π_b).mixingTime (vTraceStationary P π_b) (α j) + n
  have hT_max j : max (T j) 1 = T j := max_eq_left (by dsimp [T]; omega)
  have hpos := polyStepSeq_pos hα₀ (zero_lt_one.trans_le hh_1) 1
  have hanti := polyStepSeq_antitone hα₀.le (zero_lt_one.trans_le hh_1) zero_le_one
  have htv j (_ : K₀ ≤ j) : (stepWindowMatrix P π_b n).maxTvDist
      (stepWindowStationary P π_b (vTraceStationary P π_b) n) (T j) ≤ α j := by
    dsimp [T]; rw [maxTvDist_stepWindowMatrix_add hErg.1 hErg.2.2.1 _ hn]
    exact hMC_S.maxTvDist_mixingTime_le (hpos j)
  have hw := isAffineBoundedMartingaleDiff_zero (linftySeminorm S) (filtrationShift 𝒢 n) μ
    (saIterate (vTraceOp R γ π π_b cbar rhobar n) α (trajStepWindow S_seq A_seq n) 0 V₀)
  have hM_le := vTrace_min_cond hd hβ hr1 hη
  have hF := isUniformlyLipschitzBounded_vTraceOp hErg.2.1 hErg.2.2.1 hR hγ.1.le hγ.2.le
    hc0.le hr0 hn
  have hbd := sa_linearStep_from_lag_bound (fun _ ↦ eq_zero_of_linftySeminorm_eq_zero) hS hθ hL hℓ
    hu hℓ_le hu_le hg hF hMC (isMarkovChain_trajStepWindow hErg.1 hErg.2.2.1 hT hn)
    (isExpectedContraction_expectedOp_vTraceOp hErg R hγ hcbar hcr hn) hφ₁ hφ₃ hw
    (half_pos h1β0) (by linarith) hα₀ hh_1
    (fun _ _ hij ↦ Nat.add_le_add_right (hMC_S.mixingTime_antitone_on (hpos _) (hanti hij)) n)
    (fun j _ ↦ by dsimp [T]; omega)
    (fun j hj ↦ by have hp := (hpost j hj).1; change max (T j) 1 ≤ j at hp; rwa [hT_max j] at hp)
    htv
    (fun j hj ↦ by
      have hp := (hpost j hj).2.1; change α (j - max (T j) 1) ≤ 2 * α j at hp
      rwa [hT_max j] at hp)
    (hinit.trans (hM_le.trans (min_le_right _ _)))
    (fun j hj ↦ by
      have hp := (hpost j hj).2.2
      change windowStepSum α (max (T j) 1) j ≤ _ at hp; rw [hT_max j] at hp
      exact (hp.trans hM_le).trans
        (min_le_min_right _ (div_le_div_of_nonneg_right (by linarith) (by positivity))))
  have hfix : saFixedPoint (linftySeminorm S) (expectedOp (vTraceOp R γ π π_b cbar rhobar n)
      (stepWindowStationary P π_b (vTraceStationary P π_b) n)) = Vπr :=
    saFixedPoint_vTraceOp_eq hErg R hγ hcbar hcr hn
  have hVeq k ω : vTraceIterate R γ π π_b cbar rhobar n (polyStepSeq α₀ h 1) S_seq A_seq V₀ k ω =
      saIterate (vTraceOp R γ π π_b cbar rhobar n) α
        (trajStepWindow S_seq A_seq n) 0 V₀ k ω :=
    vTraceIterate_eq_saIterate R γ π π_b cbar rhobar n α S_seq A_seq V₀ k ω
  refine ⟨K₀, hK₀1, fun k hk ω ↦ ?_, fun k hk ↦ ?_⟩
  · rw [hVeq k ω]; exact (hfix ▸ hbd.1 k hk ω).trans (vTrace_c1_le V₀ Vπr hr1 hη)
  · simp_rw [hVeq k]
    have hprod : (1 - β₂) / 2 * α₀ = 2 := by dsimp [α₀]; field_simp [h1β0.ne']; norm_num
    have hk' := hbd.2.2.2.1 (by linarith [hprod]) k hk
    rw [hfix, hprod, Real.rpow_two] at hk'
    have hkh : 0 < (k : ℝ) + h := by positivity
    have hsq : (((K₀ : ℝ) + h) / ((k : ℝ) + h)) ^ 2 ≤ ((K₀ : ℝ) + h) / ((k : ℝ) + h) :=
      (sq _).trans_le (mul_le_of_le_one_left (div_nonneg (by positivity) hkh.le)
        ((div_le_one hkh).mpr (add_le_add (Nat.cast_le.mpr hk) le_rfl)))
    have hc1 : 3 * saConstC1 (linftySeminorm S) V₀ Vπr (effLip ((2 * rhobar + 1) * η) 0)
        (effBound (rhobar * η) 0) * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) ^ 2 ≤
        cV1' * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (vTrace_c1_le V₀ Vπr hr1 hη) (by norm_num))
        hsq (sq_nonneg _) (by positivity)
    have hc2 : 8 * Real.exp 1 * α₀ ^ 2 * φ₃ * saConstC2 (linftySeminorm S) Vπr
          (effLip ((2 * rhobar + 1) * η) 0) (effBound (rhobar * η) 0) / (2 - 1) *
          ((T k : ℝ) / ((k : ℝ) + h)) ≤
        cV2' * (Real.log (Fintype.card S) / (1 - β₂) ^ 3) * (rhobar + 1) ^ 2 * η ^ 2 *
          (T k : ℝ) / ((k : ℝ) + h) :=
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (vTrace_c2_le Vπr hr0.le hη) (by dsimp [φ₃]; positivity)) (by norm_num))
        (by positivity)).trans_eq (by
          dsimp only [α₀, φ₃, cV2']; field_simp [h1β0.ne', hkh.ne']; ring)
    exact hk'.trans (add_le_add hc1 hc2)

end DiminishingStepBounds

end Papers.arxiv_2102_01567
end
