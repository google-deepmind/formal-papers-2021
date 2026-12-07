module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen G. Hart, Kevin R. Olding, A. M. G.
   Cox, Olga Isupova, J. H. P. Dawes, "Using Echo State Networks to Approximate Value Functions
   for Control", arXiv:2102.06258 (v2), https://arxiv.org/abs/2102.06258. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06258.BeeWorld
public import Papers.arxiv_2102_06258.Counterexamples
public import Papers.arxiv_2102_06258.Defs
public import Papers.arxiv_2102_06258.ErgodicTikhonov
public import Papers.arxiv_2102_06258.MarketMaking
public import Papers.arxiv_2102_06258.OfflineTraining
public import Papers.arxiv_2102_06258.OnlineLearning
public import Papers.arxiv_2102_06258.RandomESNApprox

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.InfinitePi

/-!
# Intended-Domain Joint Non-Vacuity Witnesses

This module verifies that the hypotheses of every main theorem in the formalization of
*Using Echo State Networks to Approximate Value Functions for Control* (`arXiv:2102.06258v2`)
are jointly satisfiable on concrete, non-degenerate intended-domain objects:

- `nonvacuity_general_ESN_approximation_theorem`: inhabits Theorem 2.6
  (`general_ESN_approximation_theorem`) on `rademacherSeqMeasure` with `R(z) = z 0 0`.
- `nonvacuity_ergodic_theorem`: inhabits Theorem 3.3 (`ergodic_theorem_process`) on
  `rademacherSeqMeasure`.
- `nonvacuity_generalised_training_theorem`: inhabits Theorem 3.4 (`generalised_training_theorem`)
  on `rademacherSeqMeasure`.
- `nonvacuity_stationary_iid_clt`: inhabits the repaired Theorem 3.5
  (`exists_covMatrix_stationary_iid_multivariate_clt`) on `rademacherSeqMeasure`.
- `ma1SeqMeasure`, `nonvacuity_stationary_mDependent_clt`,
  `nonvacuity_stationary_alphaMixing_clt`: inhabit the dependent and strongly mixing
  generalizations of Theorem 3.5 (`exists_covMatrix_stationary_mDependent_multivariate_clt`,
  `exists_covMatrix_stationary_alphaMixing_multivariate_clt`) on a genuinely non-i.i.d.
  (`1`-dependent, not `0`-dependent, `α(n) = 0` for `n ≥ 2`, compactly supported, stationary
  ergodic) `MA(1)` Rademacher process with nonzero long-run variance `S = !![4]`.
- `isDeterministicProcess_alternatingSeqMeasure`, `nonvacuity_offline_q_learning_deterministic`,
  `nonvacuity_offline_q_learning_stochastic`: inhabit Theorem 3.6 on both the non-trivial
  deterministic stationary ergodic two-cycle `alternatingSeqMeasure` (at `γ = 1/2 > 0`) and the
  stochastic process `rademacherSeqMeasure` (TD-loss optimality and Bellman-residual regression).
- `nonvacuity_online_ode_exp_conv`, `nonvacuity_esn_online_ode_exp_conv`: inhabit Lemma 3.7
  (`online_ode_exp_conv` and `esn_online_ode_exp_conv`) on `rademacherSeqMeasure`.
- `nonvacuity_bee_eulerLagrange_iff_ode`: inhabits Section 4 (`bee_eulerLagrange_iff_ode` and
  `bee_eulerLagrange_deriv_iff_ode`) at `c = 1/10`, `ε = 1/100`, `ω = 1`, `γ = 1/2`.
- `nonvacuity_marketMaking`: inhabits Section 5 (`mmCont_hjb_eq_iff`, `mmDisc_bellman_eq_iff`,
  and `mmTransitionOp_mmStationaryDensity`) at `α = 1`, `β = 1`, `δ = 1`, `γ = 1/2`, `σ = 1`,
  `r = 0`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2102_06258

public section

/-! ### Section 2 & 3 Non-Vacuity Witnesses -/

/-- Non-vacuity witness inhabiting `general_ESN_approximation_theorem` (Theorem 2.6) on
`rademacherSeqMeasure` with causal target `R(z) = z 0 0`. -/
theorem nonvacuity_general_ESN_approximation_theorem :
    ∃ (N T₀ : ℕ) (R M : ℝ),
      0 < R ∧ 0 < M ∧
      (∀ k : ℤ, ∀ᵐ z ∂rademacherSeqMeasure, ‖pastWindowVec 1 T₀ ((timeShift 1 ^ k) z)‖ ≤ M) ∧
      1 - (1 / 10 : ℝ) ≤ (procWeightMeasure 1 N T₀ R M).real
        {ω | ∃ W : EuclideanSpace ℝ (Fin (esnDim 1 N T₀)),
          Real.sqrt (∫ z, (esnOutputFunctional (procESNParams 1 N T₀ ω.1 ω.2)
            (procESN_hasCausalESP 1 N T₀ ω.1 ω.2) W z - z 0 0) ^ 2
            ∂rademacherSeqMeasure) < 1 / 10} := by
  have : IsProbabilityMeasure rademacherSeqMeasure := isProbabilityMeasure_rademacherSeqMeasure
  have hcausal : IsCausalFunctional (fun z : SeqSpace 1 ↦ z 0 0) :=
    isCausalFunctional_iff.mpr fun z y hzy ↦ by rw [hzy 0 le_rfl]
  have hcont : Continuous (fun z : SeqSpace 1 ↦ z 0 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp (continuous_apply (0 : ℤ))
  exact general_ESN_approximation_theorem (Set.Finite.isCompact (by simp))
    supportedInSet_rademacherSeqMeasure hcausal hcont.measurable
    (memLp_of_continuous_rademacher hcont)
    (by norm_num : (0 : ℝ) < 1 / 10) ⟨by norm_num, by norm_num⟩

/-- Non-vacuity witness inhabiting `ergodic_theorem_process` (Theorem 3.3) on
`rademacherSeqMeasure`. -/
theorem nonvacuity_ergodic_theorem :
    ∀ᵐ z ∂rademacherSeqMeasure,
      Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ)⁻¹ • ∑ k ∈ Finset.range ℓ, z (0 + k))
        atTop (𝓝 (∫ y, y 0 ∂rademacherSeqMeasure)) := by
  have : IsProbabilityMeasure rademacherSeqMeasure := isProbabilityMeasure_rademacherSeqMeasure
  exact ergodic_theorem_process isErgodicProcess_rademacherSeqMeasure
    (integrable_eval_zero_of_supportedIn_isCompact (Set.Finite.isCompact (by simp))
      supportedInSet_rademacherSeqMeasure) 0

/-- Non-vacuity witness inhabiting `generalised_training_theorem` (Theorem 3.4) on
`rademacherSeqMeasure` with causal target `R(z) = z 0 0`. -/
theorem nonvacuity_generalised_training_theorem :
    ∃ (N T₀ : ℕ) (R M : ℝ), 0 < N ∧ 0 < R ∧ 0 < M ∧
      (∀ k : ℤ, ∀ᵐ z ∂rademacherSeqMeasure, ‖pastWindowVec 1 T₀ ((timeShift 1 ^ k) z)‖ ≤ M) ∧
      ∀ᵐ z ∂rademacherSeqMeasure, ∃ (lamStar : ℝ) (L₀ : ℕ), 0 < lamStar ∧
        ∀ ℓ : ℕ, L₀ ≤ ℓ → 0 < ℓ → ∀ lam ∈ Set.Ioo (0 : ℝ) lamStar,
          1 - (1 / 10 : ℝ) ≤ (procWeightMeasure 1 N T₀ R M).real {ω : ProcSampleSpace 1 N T₀ |
            let Wstar := empTikhonovMinimizer (procFullState 1 N T₀ ω.1 ω.2)
              (fun y : SeqSpace 1 ↦ y 0 0) ℓ lam z
            ∫ y, (esnOutputFunctional (procESNParams 1 N T₀ ω.1 ω.2)
              (procESN_hasCausalESP 1 N T₀ ω.1 ω.2) Wstar y - y 0 0) ^ 2
                ∂rademacherSeqMeasure < 1 / 10} := by
  have : IsProbabilityMeasure rademacherSeqMeasure := isProbabilityMeasure_rademacherSeqMeasure
  have hcausal : IsCausalFunctional (fun z : SeqSpace 1 ↦ z 0 0) :=
    isCausalFunctional_iff.mpr fun z y hzy ↦ by rw [hzy 0 le_rfl]
  have hcont : Continuous (fun z : SeqSpace 1 ↦ z 0 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp (continuous_apply (0 : ℤ))
  exact generalised_training_theorem (Set.Finite.isCompact (by simp))
    supportedInSet_rademacherSeqMeasure isErgodicProcess_rademacherSeqMeasure
    hcausal hcont.measurable (memLp_of_continuous_rademacher hcont)
    (by norm_num : (0 : ℝ) < 1 / 10) ⟨by norm_num, by norm_num⟩

/-- Non-vacuity witness inhabiting the repaired multivariate Central Limit Theorem (Theorem 3.5)
on `rademacherSeqMeasure`. -/
theorem nonvacuity_stationary_iid_clt :
    let _ : IsProbabilityMeasure rademacherSeqMeasure := isProbabilityMeasure_rademacherSeqMeasure
    ∃ S : Matrix (Fin 1) (Fin 1) ℝ, S.PosSemidef ∧
      ∀ i : ℤ, TendstoInDistribution
        (fun (ℓ : ℕ) (z : SeqSpace 1) ↦
          (Real.sqrt (ℓ : ℝ))⁻¹ •
            ∑ k ∈ Finset.range ℓ, (z (i + (k : ℤ)) - ∫ z', z' i ∂rademacherSeqMeasure))
        atTop id (fun _ ↦ rademacherSeqMeasure) (multivariateGaussian 0 S) := by
  intro _
  exact exists_covMatrix_stationary_iid_multivariate_clt
    isStationaryProcess_rademacherSeqMeasure iIndepFun_rademacherSeqMeasure
    (memLp_of_continuous_rademacher (continuous_apply (0 : ℤ)))

/-- Deterministic lag-`1` moving-average map `z ↦ (k ↦ z k + z (k - 1))` on `SeqSpace 1`. -/
def ma1Map (z : SeqSpace 1) : SeqSpace 1 := fun k ↦ z k + z (k - 1)

/-- Definitional equation for `ma1Map`. -/
theorem ma1Map_def : ma1Map = fun z k ↦ z k + z (k - 1) := by rfl

@[simp]
lemma ma1Map_apply (z : SeqSpace 1) (k : ℤ) : ma1Map z k = z k + z (k - 1) := by rfl

private lemma continuous_ma1Map : Continuous ma1Map :=
  continuous_pi fun k ↦ (continuous_apply k).add (continuous_apply (k - 1))

private lemma measurable_ma1Map : Measurable ma1Map := continuous_ma1Map.measurable

private lemma ma1Map_timeShift (z : SeqSpace 1) :
    ma1Map (timeShift 1 z) = timeShift 1 (ma1Map z) := by
  ext k j
  simp only [ma1Map_apply, timeShift_apply, PiLp.add_apply, sub_add_cancel, add_sub_cancel_right]

/-- Stationary ergodic `MA(1)` Rademacher process `Z_k = ε_k + ε_{k-1}` on `SeqSpace 1`,
pushforward of `rademacherSeqMeasure` under `ma1Map`. -/
noncomputable def ma1SeqMeasure : Measure (SeqSpace 1) :=
  rademacherSeqMeasure.map ma1Map

/-- Definitional equation for `ma1SeqMeasure`. -/
theorem ma1SeqMeasure_def : ma1SeqMeasure = rademacherSeqMeasure.map ma1Map := by rfl

/-- `ma1SeqMeasure` is a probability measure on `SeqSpace 1`. -/
theorem isProbabilityMeasure_ma1SeqMeasure : IsProbabilityMeasure ma1SeqMeasure := by
  have : IsProbabilityMeasure rademacherSeqMeasure := isProbabilityMeasure_rademacherSeqMeasure
  rw [ma1SeqMeasure_def]
  exact ⟨by rw [Measure.map_apply measurable_ma1Map MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

/-- Every coordinate of `ma1SeqMeasure` lies almost surely in the compact closed ball of radius
`2` centered at `0`. -/
theorem supportedInSet_ma1SeqMeasure :
    SupportedInSet ma1SeqMeasure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) := by
  rw [supportedInSet_iff]
  intro k
  have hmeas :
      MeasurableSet {z : SeqSpace 1 | z k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2} :=
    measurableSet_closedBall.preimage (measurable_pi_apply k)
  rw [ae_iff, ma1SeqMeasure_def]
  change (rademacherSeqMeasure.map ma1Map)
    ({z : SeqSpace 1 | z k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2}ᶜ) = 0
  rw [Measure.map_apply measurable_ma1Map hmeas.compl]
  have hae : ∀ᵐ z ∂rademacherSeqMeasure,
      ma1Map z k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 := by
    filter_upwards [supportedInSet_iff.mp supportedInSet_rademacherSeqMeasure k,
      supportedInSet_iff.mp supportedInSet_rademacherSeqMeasure (k - 1)] with z hzk hzk1
    simp only [Metric.mem_closedBall, dist_zero_right, ma1Map_apply]
    have hnorm : ∀ {x : EuclideanSpace ℝ (Fin 1)},
        x ∈ ({rademacherVec true, rademacherVec false} : Set (EuclideanSpace ℝ (Fin 1))) →
          ‖x‖ = 1 := by
      intro x hx
      rcases hx with rfl | rfl <;> exact norm_rademacherVec _
    calc
      ‖z k + z (k - 1)‖ ≤ ‖z k‖ + ‖z (k - 1)‖ := norm_add_le _ _
      _ = 1 + 1 := by rw [hnorm hzk, hnorm hzk1]
      _ = 2 := by norm_num
  exact ae_iff.mp hae

/-- `ma1SeqMeasure` is an admissible input process. -/
theorem isAdmissibleProcess_ma1SeqMeasure : IsAdmissibleProcess ma1SeqMeasure :=
  isAdmissibleProcess_of_supportedIn_isCompact (isCompact_closedBall 0 2)
    supportedInSet_ma1SeqMeasure

/-- Every `Lᵖ(ma1SeqMeasure)` space contains every coordinate projection `z ↦ z k`. -/
theorem memLp_ma1SeqMeasure_coord (k : ℤ) (p : ℝ≥0∞) :
    MemLp (fun z : SeqSpace 1 ↦ z k) p ma1SeqMeasure := by
  have : IsProbabilityMeasure ma1SeqMeasure := isProbabilityMeasure_ma1SeqMeasure
  refine MemLp.of_bound (measurable_pi_apply k).aestronglyMeasurable 2 ?_
  filter_upwards [supportedInSet_iff.mp supportedInSet_ma1SeqMeasure k] with z hz
  simpa [Metric.mem_closedBall, dist_zero_right] using hz

/-- Every `Lᵖ(ma1SeqMeasure)` space contains the coordinate projection `z ↦ z 0`. -/
theorem memLp_ma1SeqMeasure (p : ℝ≥0∞) :
    MemLp (fun z : SeqSpace 1 ↦ z 0) p ma1SeqMeasure :=
  memLp_ma1SeqMeasure_coord 0 p

/-- The `MA(1)` Rademacher process `ma1SeqMeasure` is ergodic under `timeShift 1`. -/
theorem isErgodicProcess_ma1SeqMeasure : IsErgodicProcess ma1SeqMeasure := by
  rw [isErgodicProcess_iff]
  have hcomm : (timeShift 1 : SeqSpace 1 → SeqSpace 1) ∘ ma1Map = ma1Map ∘ timeShift 1 :=
    funext fun z ↦ (ma1Map_timeShift z).symm
  have hmp_rad := isStationaryProcess_iff.mp isStationaryProcess_rademacherSeqMeasure
  have hmp_ma1 : MeasurePreserving (timeShift 1) ma1SeqMeasure ma1SeqMeasure := by
    refine ⟨(timeShift 1).continuous.measurable, ?_⟩
    rw [ma1SeqMeasure_def, Measure.map_map (timeShift 1).continuous.measurable measurable_ma1Map,
      hcomm, ← Measure.map_map measurable_ma1Map (timeShift 1).continuous.measurable,
      hmp_rad.map_eq]
  refine Ergodic.of_preimage_eq hmp_ma1 fun s hs hpre ↦ ?_
  have hs' : MeasurableSet (ma1Map ⁻¹' s) := hs.preimage measurable_ma1Map
  have hpre' : (timeShift 1) ⁻¹' (ma1Map ⁻¹' s) = ma1Map ⁻¹' s := by
    rw [← Set.preimage_comp, ← hcomm, Set.preimage_comp, hpre]
  have hpre_ae :
      (timeShift 1 ⁻¹' (ma1Map ⁻¹' s) : Set (SeqSpace 1)) =ᵐ[rademacherSeqMeasure]
        (ma1Map ⁻¹' s) := by
    rw [hpre']
  have h_alt :=
    (isErgodicProcess_iff.mp isErgodicProcess_rademacherSeqMeasure).measure_self_or_compl_eq_zero
      hs'.nullMeasurableSet hpre_ae
  rw [eventuallyEmptyOrUniv_iff']
  rcases h_alt with h | h
  · left
    rw [ae_eq_empty, ma1SeqMeasure_def, Measure.map_apply measurable_ma1Map hs]
    exact h
  · right
    rw [ae_eq_univ, ma1SeqMeasure_def, Measure.map_apply measurable_ma1Map hs.compl]
    exact h

/-- The `MA(1)` Rademacher process `ma1SeqMeasure` is stationary under `timeShift 1`. -/
theorem isStationaryProcess_ma1SeqMeasure : IsStationaryProcess ma1SeqMeasure :=
  isErgodicProcess_ma1SeqMeasure.isStationaryProcess

private lemma indep_map_of_comap_le {α β : Type*}
    {m₁ m₂ : MeasurableSpace β} {n₁ n₂ : MeasurableSpace α}
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : Measurable f)
    (hm₁ : m₁ ≤ mβ) (hm₂ : m₂ ≤ mβ)
    (hn₁ : m₁.comap f ≤ n₁) (hn₂ : m₂.comap f ≤ n₂)
    (hind : Indep n₁ n₂ μ) :
    Indep m₁ m₂ (μ.map f) := by
  rw [Indep_iff] at hind ⊢
  intro s t hs ht
  rw [Measure.map_apply hf ((hm₁ s hs).inter (hm₂ t ht)),
    Measure.map_apply hf (hm₁ s hs), Measure.map_apply hf (hm₂ t ht), Set.preimage_inter]
  exact hind (f ⁻¹' s) (f ⁻¹' t) (hn₁ _ ⟨s, hs, rfl⟩) (hn₂ _ ⟨t, ht, rfl⟩)

private lemma comap_ma1Map_blockSigma_Icc_le (u v : ℤ) :
    (TauCeti.Probability.blockSigma (fun (k : ℤ) (z : SeqSpace 1) ↦ z k)
      (Set.Icc u v)).comap ma1Map ≤
      TauCeti.Probability.blockSigma (fun (k : ℤ) (z : SeqSpace 1) ↦ z k)
        (Set.Icc (u - 1) v) := by
  refine MeasurableSpace.comap_le_iff_le_map.mpr ?_
  rw [TauCeti.Probability.blockSigma_le_iff]
  intro t ht A hA
  simp only [Set.mem_Icc] at ht
  have ht0 :
      Measurable[TauCeti.Probability.blockSigma
        (fun (k : ℤ) (z : SeqSpace 1) ↦ z k) (Set.Icc (u - 1) v)]
        (fun z : SeqSpace 1 ↦ z t) :=
    TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun (k : ℤ) (z : SeqSpace 1) ↦ z k) (Set.mem_Icc.mpr ⟨by omega, ht.2⟩)
  have ht1 :
      Measurable[TauCeti.Probability.blockSigma
        (fun (k : ℤ) (z : SeqSpace 1) ↦ z k) (Set.Icc (u - 1) v)]
        (fun z : SeqSpace 1 ↦ z (t - 1)) :=
    TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun (k : ℤ) (z : SeqSpace 1) ↦ z k) (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
  exact (ht0.add ht1) hA

/-- `ma1SeqMeasure` is `1`-dependent. -/
theorem isMDependentProcess_ma1SeqMeasure :
    IsMDependentProcess (fun k : ℤ ↦ fun z : SeqSpace 1 ↦ z k) ma1SeqMeasure 1 := by
  rw [isMDependentProcess_iff]
  intro a b c d _ _ hsep
  have hdisj : Disjoint (Set.Icc (a - 1) b) (Set.Icc (c - 1) d) := by
    rw [Set.disjoint_left]
    intro s hs1 hs2
    simp only [Set.mem_Icc] at hs1 hs2
    omega
  rw [ma1SeqMeasure_def]
  exact indep_map_of_comap_le measurable_ma1Map
    (TauCeti.Probability.blockSigma_le _ fun k _ ↦ measurable_pi_apply k)
    (TauCeti.Probability.blockSigma_le _ fun k _ ↦ measurable_pi_apply k)
    (comap_ma1Map_blockSigma_Icc_le a b) (comap_ma1Map_blockSigma_Icc_le c d)
    (TauCeti.Probability.indep_blockSigma_of_disjoint iIndepFun_rademacherSeqMeasure
      (fun k ↦ measurable_pi_apply k) hdisj)

private lemma comap_ma1Map_pastSigma_le (t : ℤ) :
    (pastSigma (fun (k : ℤ) (z : SeqSpace 1) ↦ z k) t).comap ma1Map ≤
      TauCeti.Probability.blockSigma (fun (k : ℤ) (z : SeqSpace 1) ↦ z k) (Set.Iic t) := by
  refine MeasurableSpace.comap_le_iff_le_map.mpr ?_
  rw [pastSigma_def]
  refine sSup_le ?_
  rintro _ ⟨s, hs, rfl⟩ A ⟨B, hB, rfl⟩
  have hs0 :
      Measurable[TauCeti.Probability.blockSigma
        (fun (k : ℤ) (z : SeqSpace 1) ↦ z k) (Set.Iic t)]
        (fun z : SeqSpace 1 ↦ z s) :=
    TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun (k : ℤ) (z : SeqSpace 1) ↦ z k) (Set.mem_Iic.mpr hs)
  have hs1 :
      Measurable[TauCeti.Probability.blockSigma
        (fun (k : ℤ) (z : SeqSpace 1) ↦ z k) (Set.Iic t)]
        (fun z : SeqSpace 1 ↦ z (s - 1)) :=
    TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun (k : ℤ) (z : SeqSpace 1) ↦ z k) (Set.mem_Iic.mpr (by omega))
  exact (hs0.add hs1) hB

private lemma comap_ma1Map_futureSigma_le (u : ℤ) :
    (futureSigma (fun (k : ℤ) (z : SeqSpace 1) ↦ z k) u).comap ma1Map ≤
      TauCeti.Probability.blockSigma (fun (k : ℤ) (z : SeqSpace 1) ↦ z k) (Set.Ici (u - 1)) := by
  refine MeasurableSpace.comap_le_iff_le_map.mpr ?_
  rw [futureSigma_def]
  refine sSup_le ?_
  rintro _ ⟨s, hs, rfl⟩ A ⟨B, hB, rfl⟩
  have hs0 :
      Measurable[TauCeti.Probability.blockSigma
        (fun (k : ℤ) (z : SeqSpace 1) ↦ z k) (Set.Ici (u - 1))]
        (fun z : SeqSpace 1 ↦ z s) :=
    TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun (k : ℤ) (z : SeqSpace 1) ↦ z k) (Set.mem_Ici.mpr (by omega))
  have hs1 :
      Measurable[TauCeti.Probability.blockSigma
        (fun (k : ℤ) (z : SeqSpace 1) ↦ z k) (Set.Ici (u - 1))]
        (fun z : SeqSpace 1 ↦ z (s - 1)) :=
    TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun (k : ℤ) (z : SeqSpace 1) ↦ z k) (Set.mem_Ici.mpr (by omega))
  exact (hs0.add hs1) hB

/-- The strong mixing coefficients of `ma1SeqMeasure` vanish identically for lag `n ≥ 2`. -/
theorem processAlphaMixing_ma1SeqMeasure_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    processAlphaMixing (fun k : ℤ ↦ fun z : SeqSpace 1 ↦ z k) ma1SeqMeasure n = 0 := by
  have : IsProbabilityMeasure ma1SeqMeasure := isProbabilityMeasure_ma1SeqMeasure
  refine le_antisymm (processAlphaMixing_le_iff.mpr fun t ↦ ?_) (processAlphaMixing_nonneg _ _ _)
  refine le_of_eq (alphaMixing_eq_zero_iff_indep.mpr ?_)
  have hdisj : Disjoint (Set.Iic t) (Set.Ici (t + (n : ℤ) - 1)) := by
    rw [Set.disjoint_left]
    intro s hs1 hs2
    simp only [Set.mem_Iic, Set.mem_Ici] at hs1 hs2
    omega
  rw [ma1SeqMeasure_def]
  exact indep_map_of_comap_le measurable_ma1Map
    (pastSigma_le (fun k ↦ measurable_pi_apply k) t)
    (futureSigma_le (fun k ↦ measurable_pi_apply k) (t + (n : ℤ)))
    (comap_ma1Map_pastSigma_le t) (comap_ma1Map_futureSigma_le (t + (n : ℤ)))
    (TauCeti.Probability.indep_blockSigma_of_disjoint iIndepFun_rademacherSeqMeasure
      (fun k ↦ measurable_pi_apply k) hdisj)

/-- Consequently `ma1SeqMeasure` satisfies the polynomial `α`-mixing decay rate `α(n) = O(n⁻⁵)`. -/
theorem processAlphaMixing_ma1SeqMeasure_isBigO :
    (processAlphaMixing (fun k : ℤ ↦ fun z : SeqSpace 1 ↦ z k) ma1SeqMeasure) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨0, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [processAlphaMixing_ma1SeqMeasure_eq_zero hn]
  simp

private lemma integral_ma1SeqMeasure_eval_coord (k : ℤ) :
    ∫ z : SeqSpace 1, z k 0 ∂ma1SeqMeasure = 0 := by
  have : IsProbabilityMeasure rademacherSeqMeasure := isProbabilityMeasure_rademacherSeqMeasure
  have hmeas : Measurable (fun z : SeqSpace 1 ↦ z k 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp (measurable_pi_apply k)
  rw [ma1SeqMeasure_def, integral_map measurable_ma1Map.aemeasurable hmeas.aestronglyMeasurable]
  have hcont1 : Continuous (fun z : SeqSpace 1 ↦ z k 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (continuous_apply k)
  have hcont2 : Continuous (fun z : SeqSpace 1 ↦ z (k - 1) 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (continuous_apply (k - 1))
  have hint1 : Integrable (fun z : SeqSpace 1 ↦ z k 0) rademacherSeqMeasure :=
    (memLp_of_continuous_rademacher hcont1).integrable one_le_two
  have hint2 : Integrable (fun z : SeqSpace 1 ↦ z (k - 1) 0) rademacherSeqMeasure :=
    (memLp_of_continuous_rademacher hcont2).integrable one_le_two
  simp only [ma1Map_apply, PiLp.add_apply]
  rw [integral_add hint1 hint2, integral_rademacher_eval k, integral_rademacher_eval (k - 1),
    add_zero]

private lemma cov_ma1SeqMeasure_eval_coord (j k : ℤ) :
    cov[fun z : SeqSpace 1 ↦ z j 0, fun z : SeqSpace 1 ↦ z k 0; ma1SeqMeasure] =
      ∫ z : SeqSpace 1,
        (z j 0 + z (j - 1) 0) * (z k 0 + z (k - 1) 0) ∂rademacherSeqMeasure := by
  have hj_meas : Measurable (fun z : SeqSpace 1 ↦ z j 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp (measurable_pi_apply j)
  have hk_meas : Measurable (fun z : SeqSpace 1 ↦ z k 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp (measurable_pi_apply k)
  have hprod_meas : Measurable (fun z : SeqSpace 1 ↦ z j 0 * z k 0) := hj_meas.mul hk_meas
  rw [covariance, integral_ma1SeqMeasure_eval_coord j, integral_ma1SeqMeasure_eval_coord k]
  simp only [sub_zero, ma1SeqMeasure_def]
  rw [integral_map measurable_ma1Map.aemeasurable hprod_meas.aestronglyMeasurable]
  simp only [ma1Map_apply, PiLp.add_apply]

private lemma integral_rademacher_eval_mul (a b : ℤ) :
    ∫ z : SeqSpace 1, z a 0 * z b 0 ∂rademacherSeqMeasure = if a = b then 1 else 0 := by
  split_ifs with hab
  · subst hab
    simpa only [sq] using integral_rademacher_eval_sq a
  · exact integral_rademacher_eval_mul_ne hab

private lemma cov_ma1SeqMeasure_formula (j k : ℤ) :
    cov[fun z : SeqSpace 1 ↦ z j 0, fun z : SeqSpace 1 ↦ z k 0; ma1SeqMeasure] =
      (if j = k then 1 else 0) + (if j = k - 1 then 1 else 0) +
        (if j - 1 = k then 1 else 0) + (if j - 1 = k - 1 then 1 else 0) := by
  have : IsProbabilityMeasure rademacherSeqMeasure := isProbabilityMeasure_rademacherSeqMeasure
  rw [cov_ma1SeqMeasure_eval_coord j k]
  have hint_prod (a b : ℤ) :
      Integrable (fun z : SeqSpace 1 ↦ z a 0 * z b 0) rademacherSeqMeasure :=
    (memLp_of_continuous_rademacher
      (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (continuous_apply a)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp (continuous_apply b)))).integrable
      one_le_two
  have hint12 :
      Integrable (fun z : SeqSpace 1 ↦ z j 0 * z k 0 + z j 0 * z (k - 1) 0)
        rademacherSeqMeasure :=
    (hint_prod j k).add (hint_prod j (k - 1))
  have hint123 :
      Integrable (fun z : SeqSpace 1 ↦
        (z j 0 * z k 0 + z j 0 * z (k - 1) 0) + z (j - 1) 0 * z k 0)
        rademacherSeqMeasure :=
    hint12.add (hint_prod (j - 1) k)
  have hexp :
      (fun z : SeqSpace 1 ↦ (z j 0 + z (j - 1) 0) * (z k 0 + z (k - 1) 0)) =
        fun z ↦ ((z j 0 * z k 0 + z j 0 * z (k - 1) 0) + z (j - 1) 0 * z k 0) +
          z (j - 1) 0 * z (k - 1) 0 := by
    ext z; ring
  rw [hexp, integral_add hint123 (hint_prod (j - 1) (k - 1)),
    integral_add hint12 (hint_prod (j - 1) k),
    integral_add (hint_prod j k) (hint_prod j (k - 1)),
    integral_rademacher_eval_mul j k, integral_rademacher_eval_mul j (k - 1),
    integral_rademacher_eval_mul (j - 1) k, integral_rademacher_eval_mul (j - 1) (k - 1)]

/-- `ma1SeqMeasure` has lag-`1` covariance `1 ≠ 0` between times `0` and `1`. -/
theorem cov_ma1SeqMeasure_zero_one :
    cov[fun z : SeqSpace 1 ↦ z 0 0, fun z : SeqSpace 1 ↦ z 1 0; ma1SeqMeasure] = 1 := by
  rw [cov_ma1SeqMeasure_formula]; norm_num

/-- `ma1SeqMeasure` is not `0`-dependent. -/
theorem not_isMDependentProcess_zero_ma1SeqMeasure :
    ¬ IsMDependentProcess (fun k : ℤ ↦ fun z : SeqSpace 1 ↦ z k) ma1SeqMeasure 0 := by
  intro h0
  have hind : IndepFun (fun z : SeqSpace 1 ↦ z 0) (fun z : SeqSpace 1 ↦ z 1) ma1SeqMeasure :=
    h0.indepFun_of_lt (by norm_num : (0 : ℤ) < |(0 : ℤ) - 1|)
  have hproj : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hind0 :
      IndepFun (fun z : SeqSpace 1 ↦ z 0 0) (fun z : SeqSpace 1 ↦ z 1 0) ma1SeqMeasure :=
    hind.comp hproj hproj
  have hz0 : MemLp (fun z : SeqSpace 1 ↦ z 0 0) 2 ma1SeqMeasure :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp_memLp'
      (memLp_ma1SeqMeasure_coord 0 2)
  have hz1 : MemLp (fun z : SeqSpace 1 ↦ z 1 0) 2 ma1SeqMeasure :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp_memLp'
      (memLp_ma1SeqMeasure_coord 1 2)
  have hcov : cov[fun z : SeqSpace 1 ↦ z 0 0, fun z : SeqSpace 1 ↦ z 1 0; ma1SeqMeasure] = 0 :=
    hind0.covariance_eq_zero hz0 hz1
  rw [cov_ma1SeqMeasure_zero_one] at hcov
  exact one_ne_zero hcov

/-- `ma1SeqMeasure` is not mutually independent across time indices. -/
theorem not_iIndepFun_ma1SeqMeasure :
    ¬ iIndepFun (fun k : ℤ ↦ fun z : SeqSpace 1 ↦ z k) ma1SeqMeasure := by
  intro hi
  have hind : IndepFun (fun z : SeqSpace 1 ↦ z 0) (fun z : SeqSpace 1 ↦ z 1) ma1SeqMeasure :=
    hi.indepFun (by decide : (0 : ℤ) ≠ 1)
  have hproj : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hind0 :
      IndepFun (fun z : SeqSpace 1 ↦ z 0 0) (fun z : SeqSpace 1 ↦ z 1 0) ma1SeqMeasure :=
    hind.comp hproj hproj
  have hz0 : MemLp (fun z : SeqSpace 1 ↦ z 0 0) 2 ma1SeqMeasure :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp_memLp'
      (memLp_ma1SeqMeasure_coord 0 2)
  have hz1 : MemLp (fun z : SeqSpace 1 ↦ z 1 0) 2 ma1SeqMeasure :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp_memLp'
      (memLp_ma1SeqMeasure_coord 1 2)
  have hcov : cov[fun z : SeqSpace 1 ↦ z 0 0, fun z : SeqSpace 1 ↦ z 1 0; ma1SeqMeasure] = 0 :=
    hind0.covariance_eq_zero hz0 hz1
  rw [cov_ma1SeqMeasure_zero_one] at hcov
  exact one_ne_zero hcov

/-- Exact long-run covariance matrix `alphaMixingCovMatrix ma1SeqMeasure = !![(4 : ℝ)] ≠ 0`. -/
theorem alphaMixingCovMatrix_ma1SeqMeasure_eq :
    alphaMixingCovMatrix ma1SeqMeasure = !![(4 : ℝ)] := by
  ext a b
  obtain rfl := Subsingleton.elim a 0
  obtain rfl := Subsingleton.elim b 0
  simp only [alphaMixingCovMatrix_apply, Matrix.of_apply, Matrix.cons_val_fin_one]
  have h00 : cov[fun z : SeqSpace 1 ↦ z 0 0, fun z : SeqSpace 1 ↦ z 0 0; ma1SeqMeasure] = 2 := by
    rw [cov_ma1SeqMeasure_formula]; norm_num
  have hsum :
      (∑' k : ℕ, cov[fun z : SeqSpace 1 ↦ z 0 0, fun z : SeqSpace 1 ↦ z ((k : ℤ) + 1) 0;
        ma1SeqMeasure]) = 1 := by
    rw [tsum_eq_single (0 : ℕ)]
    · simpa using cov_ma1SeqMeasure_zero_one
    · intro k hk
      rw [cov_ma1SeqMeasure_formula]
      split_ifs <;> first | (norm_num; done) | omega
  rw [h00, hsum]; norm_num

/-- Non-vacuity witness inhabiting `stationary_mDependent_multivariate_clt` and
`exists_covMatrix_stationary_mDependent_multivariate_clt` on the genuinely non-i.i.d.
(`1`-dependent, not `0`-dependent, stationary ergodic admissible) `MA(1)` process `ma1SeqMeasure`
with nonzero asymptotic covariance `S = !![(4 : ℝ)]`. -/
theorem nonvacuity_stationary_mDependent_clt :
    let _ : IsProbabilityMeasure ma1SeqMeasure := isProbabilityMeasure_ma1SeqMeasure
    IsErgodicProcess ma1SeqMeasure ∧
    IsAdmissibleProcess ma1SeqMeasure ∧
    IsMDependentProcess (fun k : ℤ ↦ fun z : SeqSpace 1 ↦ z k) ma1SeqMeasure 1 ∧
    ¬ IsMDependentProcess (fun k : ℤ ↦ fun z : SeqSpace 1 ↦ z k) ma1SeqMeasure 0 ∧
    ¬ iIndepFun (fun k : ℤ ↦ fun z : SeqSpace 1 ↦ z k) ma1SeqMeasure ∧
    (!![(4 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ∧
    ∀ i : ℤ, TendstoInDistribution
      (fun (ℓ : ℕ) (z : SeqSpace 1) ↦
        (Real.sqrt (ℓ : ℝ))⁻¹ •
          ∑ k ∈ Finset.range ℓ, (z (i + (k : ℤ)) - ∫ z', z' i ∂ma1SeqMeasure))
      atTop id (fun _ ↦ ma1SeqMeasure) (multivariateGaussian 0 !![(4 : ℝ)]) := by
  intro _
  have hS : ∀ a b : Fin 1, (!![(4 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) a b =
      ∑ r ∈ Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ),
        cov[fun z : SeqSpace 1 ↦ z r a, fun z : SeqSpace 1 ↦ z 0 b; ma1SeqMeasure] := by
    intro a b
    obtain rfl := Subsingleton.elim a 0
    obtain rfl := Subsingleton.elim b 0
    have hIcc : Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ) = {-1, 0, 1} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Matrix.of_apply, Matrix.cons_val_fin_one]
    rw [cov_ma1SeqMeasure_formula (-1) 0, cov_ma1SeqMeasure_formula 0 0,
      cov_ma1SeqMeasure_formula 1 0]
    norm_num
  have hdiag :
      (!![(4 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ : Fin 1 ↦ (4 : ℝ)) := by
    ext a b
    obtain rfl := Subsingleton.elim a 0
    obtain rfl := Subsingleton.elim b 0
    rfl
  have hS_psd : (!![(4 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := by
    rw [hdiag]
    exact Matrix.PosSemidef.diagonal (fun _ ↦ by norm_num)
  refine ⟨isErgodicProcess_ma1SeqMeasure, isAdmissibleProcess_ma1SeqMeasure,
    isMDependentProcess_ma1SeqMeasure, not_isMDependentProcess_zero_ma1SeqMeasure,
    not_iIndepFun_ma1SeqMeasure, hS_psd, fun i ↦ ?_⟩
  exact stationary_mDependent_multivariate_clt isStationaryProcess_ma1SeqMeasure
    isMDependentProcess_ma1SeqMeasure (memLp_ma1SeqMeasure 2) i !![(4 : ℝ)] hS HasLaw.id

/-- Non-vacuity witness inhabiting `stationary_alphaMixing_multivariate_clt` and
`exists_covMatrix_stationary_alphaMixing_multivariate_clt` on the genuinely non-i.i.d.
(`1`-dependent, `α(n) = O(n⁻⁵)`, `L¹²`, stationary ergodic admissible) `MA(1)` process
`ma1SeqMeasure` with nonzero long-run covariance
`alphaMixingCovMatrix ma1SeqMeasure = !![(4 : ℝ)]`. -/
theorem nonvacuity_stationary_alphaMixing_clt :
    let _ : IsProbabilityMeasure ma1SeqMeasure := isProbabilityMeasure_ma1SeqMeasure
    IsErgodicProcess ma1SeqMeasure ∧
    IsAdmissibleProcess ma1SeqMeasure ∧
    MemLp (fun z : SeqSpace 1 ↦ z 0) 12 ma1SeqMeasure ∧
    ((processAlphaMixing (fun k : ℤ ↦ fun z : SeqSpace 1 ↦ z k) ma1SeqMeasure) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ)) ∧
    ¬ iIndepFun (fun k : ℤ ↦ fun z : SeqSpace 1 ↦ z k) ma1SeqMeasure ∧
    alphaMixingCovMatrix ma1SeqMeasure = !![(4 : ℝ)] ∧
    (alphaMixingCovMatrix ma1SeqMeasure).PosSemidef ∧
    ∀ i : ℤ, TendstoInDistribution
      (fun (ℓ : ℕ) (z : SeqSpace 1) ↦
        (Real.sqrt (ℓ : ℝ))⁻¹ •
          ∑ k ∈ Finset.range ℓ, (z (i + (k : ℤ)) - ∫ z', z' i ∂ma1SeqMeasure))
      atTop id (fun _ ↦ ma1SeqMeasure)
      (multivariateGaussian 0 (alphaMixingCovMatrix ma1SeqMeasure)) := by
  intro _
  refine ⟨isErgodicProcess_ma1SeqMeasure, isAdmissibleProcess_ma1SeqMeasure,
    memLp_ma1SeqMeasure 12, processAlphaMixing_ma1SeqMeasure_isBigO,
    not_iIndepFun_ma1SeqMeasure, alphaMixingCovMatrix_ma1SeqMeasure_eq,
    posSemidef_alphaMixingCovMatrix isStationaryProcess_ma1SeqMeasure (memLp_ma1SeqMeasure 12)
      processAlphaMixing_ma1SeqMeasure_isBigO,
    fun i ↦ stationary_alphaMixing_multivariate_clt isStationaryProcess_ma1SeqMeasure
      (memLp_ma1SeqMeasure 12) processAlphaMixing_ma1SeqMeasure_isBigO i HasLaw.id⟩

/-- The non-trivial stationary ergodic two-cycle `alternatingSeqMeasure` is deterministic:
`timeShift 1 z` agrees almost surely with the `pastSigmaAlgebra 1`-measurable map
`z ↦ (fun k ↦ if k % 2 = 0 then -(z 0) else z 0)`. -/
theorem isDeterministicProcess_alternatingSeqMeasure :
    IsDeterministicProcess alternatingSeqMeasure := by
  let f : SeqSpace 1 → SeqSpace 1 := fun z k ↦ if k % 2 = 0 then -(z 0) else z 0
  refine isDeterministicProcess_of_shift_measurable ⟨f, ?_, ?_⟩
  · refine @measurable_pi_iff _ _ _ (pastSigmaAlgebra 1) _ _ |>.mpr fun k ↦ ?_
    dsimp only [f]
    split_ifs
    · exact (measurable_past_eval 1 le_rfl).neg
    · exact measurable_past_eval 1 le_rfl
  · have hf_cont : Continuous f :=
      continuous_pi fun k ↦ by
        dsimp only [f]
        split_ifs
        · exact (continuous_apply (0 : ℤ)).neg
        · exact continuous_apply (0 : ℤ)
    have hmeas : MeasurableSet {z : SeqSpace 1 | ¬ timeShift 1 z = f z} :=
      (isClosed_eq (timeShift 1).continuous hf_cont).measurableSet.compl
    have hpos : timeShift 1 altSeqPos = f altSeqPos := by
      ext k i; simp only [timeShift_apply, altSeqPos_apply, f]
      by_cases hk : k % 2 = 0
      · have h1 : (k + 1) % 2 ≠ 0 := by omega
        simp [hk, h1]
      · have h1 : (k + 1) % 2 = 0 := by omega
        simp [hk, h1]
    have hneg : timeShift 1 altSeqNeg = f altSeqNeg := by
      ext k i; simp only [timeShift_apply, altSeqNeg_apply, f]
      by_cases hk : k % 2 = 0
      · have h1 : (k + 1) % 2 ≠ 0 := by omega
        simp [hk, h1]
      · have h1 : (k + 1) % 2 = 0 := by omega
        simp [hk, h1]
    change ∀ᵐ z ∂alternatingSeqMeasure, timeShift 1 z = f z
    rw [ae_iff, alternatingSeqMeasure_def, smul_apply, add_apply, smul_eq_mul,
      Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hmeas]
    simp [hpos, hneg]

/-- Non-vacuity witness inhabiting the repaired deterministic Theorem 3.6
(`offline_q_learning_deterministic`) on the non-trivial two-cycle `alternatingSeqMeasure` with
strictly positive discount factor `γ = 1 / 2` and causal reward `R(z) = z 0 0`. -/
theorem nonvacuity_offline_q_learning_deterministic :
    let hprob : IsProbabilityMeasure alternatingSeqMeasure :=
      isProbabilityMeasure_alternatingSeqMeasure
    let hD : IsCompact ({rademacherVec true, rademacherVec false} :
      Set (EuclideanSpace ℝ (Fin 1))) := Set.Finite.isCompact (by simp)
    let hR_causal : IsCausalFunctional (fun z : SeqSpace 1 ↦ z 0 0) :=
      isCausalFunctional_iff.mpr fun z y hzy ↦ by rw [hzy 0 le_rfl]
    let hcont : Continuous (fun z : SeqSpace 1 ↦ z 0 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp (continuous_apply (0 : ℤ))
    ∃ (hR_L2 : MemLp (fun z : SeqSpace 1 ↦ z 0 0) 2 alternatingSeqMeasure)
      (N T₀ : ℕ) (R M : ℝ), 0 < N ∧ 0 < R ∧ 0 < M ∧
      (∀ k : ℤ, ∀ᵐ z ∂alternatingSeqMeasure, ‖pastWindowVec 1 T₀ ((timeShift 1 ^ k) z)‖ ≤ M) ∧
      ∀ᵐ z ∂alternatingSeqMeasure, ∃ (lamStar : ℝ) (L₀ : ℕ), 0 < lamStar ∧
        ∀ ℓ : ℕ, L₀ ≤ ℓ → 0 < ℓ → ∀ lam ∈ Set.Ioo (0 : ℝ) lamStar,
          1 - (1 / 10 : ℝ) ≤ (procWeightMeasure 1 N T₀ R M).real {ω : ProcSampleSpace 1 N T₀ |
            let Wstar := empTikhonovMinimizer (tdFeature 1 N T₀ (1 / 2) ω)
              (fun y : SeqSpace 1 ↦ y 0 0) ℓ lam z
            ∫ y, (esnOutputFunctional (procESNParams 1 N T₀ ω.1 ω.2)
                (procESN_hasCausalESP 1 N T₀ ω.1 ω.2) Wstar y -
              ((bellmanOperator alternatingSeqMeasure
                isErgodicProcess_alternatingSeqMeasure.isStationaryProcess (1 / 2)
                (toLpMeasOfCausal hR_causal hcont.measurable hR_L2)
                (procESNOutputLpMeas hD supportedInSet_alternatingSeqMeasure ω Wstar) :
                Lp ℝ 2 alternatingSeqMeasure) : SeqSpace 1 → ℝ) y) ^ 2
              ∂alternatingSeqMeasure < 1 / 10} := by
  intro hprob hD hR_causal hcont
  have hR_L2 : MemLp (fun z : SeqSpace 1 ↦ z 0 0) 2 alternatingSeqMeasure := by
    refine MemLp.of_bound hcont.aestronglyMeasurable 1 ?_
    filter_upwards [supportedInSet_iff.mp supportedInSet_alternatingSeqMeasure 0] with z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with h | h <;> simp [h]
  obtain ⟨N, T₀, R, M, hN, hR, hM, hae_M, hmain⟩ :=
    offline_q_learning_deterministic hD supportedInSet_alternatingSeqMeasure
      isErgodicProcess_alternatingSeqMeasure (γ := 1 / 2) ⟨by norm_num, by norm_num⟩
      (Or.inr isDeterministicProcess_alternatingSeqMeasure) hR_causal hcont.measurable hR_L2
      (ε := 1 / 10) (δ := 1 / 10) (by norm_num) ⟨by norm_num, by norm_num⟩
  exact ⟨hR_L2, N, T₀, R, M, hN, hR, hM, hae_M, hmain⟩

/-- Non-vacuity witness inhabiting both stochastic generalizations of Theorem 3.6
(`offline_q_learning_td_loss_optimal` and `offline_q_learning_bellman_residual`) on
`rademacherSeqMeasure` at `γ = 1 / 2` with causal reward `R(z) = z 0 0`. -/
theorem nonvacuity_offline_q_learning_stochastic :
    let hprob : IsProbabilityMeasure rademacherSeqMeasure :=
      isProbabilityMeasure_rademacherSeqMeasure
    let hD : IsCompact ({rademacherVec true, rademacherVec false} :
      Set (EuclideanSpace ℝ (Fin 1))) := Set.Finite.isCompact (by simp)
    let hR_causal : IsCausalFunctional (fun z : SeqSpace 1 ↦ z 0 0) :=
      isCausalFunctional_iff.mpr fun z y hzy ↦ by rw [hzy 0 le_rfl]
    let hcont : Continuous (fun z : SeqSpace 1 ↦ z 0 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp (continuous_apply (0 : ℤ))
    let hR_L2 : MemLp (fun z : SeqSpace 1 ↦ z 0 0) 2 rademacherSeqMeasure :=
      memLp_of_continuous_rademacher hcont
    (∃ (N T₀ : ℕ) (R M : ℝ), 0 < N ∧ 0 < R ∧ 0 < M ∧
      (∀ k : ℤ, ∀ᵐ z ∂rademacherSeqMeasure, ‖pastWindowVec 1 T₀ ((timeShift 1 ^ k) z)‖ ≤ M) ∧
      ∀ᵐ z ∂rademacherSeqMeasure, ∃ (lamStar : ℝ) (L₀ : ℕ), 0 < lamStar ∧
        ∀ ℓ : ℕ, L₀ ≤ ℓ → 0 < ℓ → ∀ lam ∈ Set.Ioo (0 : ℝ) lamStar,
          1 - (1 / 10 : ℝ) ≤ (procWeightMeasure 1 N T₀ R M).real {ω : ProcSampleSpace 1 N T₀ |
            let Wstar := empTikhonovMinimizer (tdFeature 1 N T₀ (1 / 2) ω)
              (fun y : SeqSpace 1 ↦ y 0 0) ℓ lam z
            ∫ y, (esnOutputFunctional (procESNParams 1 N T₀ ω.1 ω.2)
                  (procESN_hasCausalESP 1 N T₀ ω.1 ω.2) Wstar y -
                (1 / 2 : ℝ) * esnOutputFunctional (procESNParams 1 N T₀ ω.1 ω.2)
                  (procESN_hasCausalESP 1 N T₀ ω.1 ω.2) Wstar (timeShift 1 y) -
                y 0 0) ^ 2 ∂rademacherSeqMeasure <
              (⨅ H : lpMeas ℝ ℝ (pastSigmaAlgebra 1) 2 rademacherSeqMeasure,
                tdPopLoss rademacherSeqMeasure
                  isErgodicProcess_rademacherSeqMeasure.isStationaryProcess (1 / 2)
                  (toLpMeasOfCausal hR_causal hcont.measurable hR_L2) H) + 1 / 10}) ∧
    (∃ (N T₀ : ℕ) (R M : ℝ), 0 < N ∧ 0 < R ∧ 0 < M ∧
      (∀ k : ℤ, ∀ᵐ z ∂rademacherSeqMeasure, ‖pastWindowVec 1 T₀ ((timeShift 1 ^ k) z)‖ ≤ M) ∧
      ∀ᵐ z ∂rademacherSeqMeasure, ∃ (lamStar : ℝ) (L₀ : ℕ), 0 < lamStar ∧
        ∀ ℓ : ℕ, L₀ ≤ ℓ → 0 < ℓ → ∀ lam ∈ Set.Ioo (0 : ℝ) lamStar,
          1 - (1 / 10 : ℝ) ≤ (procWeightMeasure 1 N T₀ R M).real {ω : ProcSampleSpace 1 N T₀ |
            let Wstar := empTikhonovMinimizer (bellmanFeature rademacherSeqMeasure N T₀ (1 / 2) ω)
              (fun y : SeqSpace 1 ↦ y 0 0) ℓ lam z
            ∫ y, (esnOutputFunctional (procESNParams 1 N T₀ ω.1 ω.2)
                (procESN_hasCausalESP 1 N T₀ ω.1 ω.2) Wstar y -
              ((bellmanOperator rademacherSeqMeasure
                isErgodicProcess_rademacherSeqMeasure.isStationaryProcess (1 / 2)
                (toLpMeasOfCausal hR_causal hcont.measurable hR_L2)
                (procESNOutputLpMeas hD supportedInSet_rademacherSeqMeasure ω Wstar) :
                Lp ℝ 2 rademacherSeqMeasure) : SeqSpace 1 → ℝ) y) ^ 2
              ∂rademacherSeqMeasure < 1 / 10}) := by
  intro hprob hD hR_causal hcont hR_L2
  exact ⟨offline_q_learning_td_loss_optimal hD supportedInSet_rademacherSeqMeasure
      isErgodicProcess_rademacherSeqMeasure (γ := 1 / 2) ⟨by norm_num, by norm_num⟩
      hR_causal hcont.measurable hR_L2 (by norm_num : (0 : ℝ) < 1 / 10) ⟨by norm_num, by norm_num⟩,
    offline_q_learning_bellman_residual hD supportedInSet_rademacherSeqMeasure
      isErgodicProcess_rademacherSeqMeasure (γ := 1 / 2) ⟨by norm_num, by norm_num⟩
      hR_causal hcont.measurable hR_L2 (by norm_num : (0 : ℝ) < 1 / 10) ⟨by norm_num, by norm_num⟩⟩

/-! ### Lemma 3.7 Online Learning Non-Vacuity Witnesses -/

private lemma integral_rademacher_comp_eval_pair {j k : ℤ} (hjk : j ≠ k)
    {f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ} (hf : Continuous f) :
    ∫ z : SeqSpace 1, f (z j, z k) ∂rademacherSeqMeasure =
      (f (rademacherVec true, rademacherVec true) +
        f (rademacherVec true, rademacherVec false) +
        f (rademacherVec false, rademacherVec true) +
        f (rademacherVec false, rademacherVec false)) / 4 := by
  have : IsProbabilityMeasure rademacherOneMeasure := isProbabilityMeasure_rademacherOneMeasure
  have hmap : rademacherSeqMeasure.map (fun z : SeqSpace 1 ↦ (z j, z k)) =
      rademacherOneMeasure.prod rademacherOneMeasure := by
    rw [rademacherSeqMeasure_def]
    exact Measure.infinitePi_map_eval_prod hjk
  have hpair : Measurable (fun z : SeqSpace 1 ↦ (z j, z k)) :=
    (measurable_pi_apply j).prodMk (measurable_pi_apply k)
  have hprod : rademacherOneMeasure.prod rademacherOneMeasure =
      (4⁻¹ : ℝ≥0∞) •
        ((Measure.dirac (rademacherVec true, rademacherVec true) +
          Measure.dirac (rademacherVec true, rademacherVec false)) +
        (Measure.dirac (rademacherVec false, rademacherVec true) +
          Measure.dirac (rademacherVec false, rademacherVec false))) := by
    rw [rademacherOneMeasure_def, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      Measure.add_prod, Measure.prod_add, Measure.prod_add,
      Measure.dirac_prod_dirac, Measure.dirac_prod_dirac,
      Measure.dirac_prod_dirac, Measure.dirac_prod_dirac]
    congr 1
    rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  have hint_dirac : ∀ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      Integrable f (Measure.dirac p) := fun _ ↦ integrable_dirac (by simp)
  calc ∫ z : SeqSpace 1, f (z j, z k) ∂rademacherSeqMeasure
      = ∫ p, f p ∂(rademacherSeqMeasure.map (fun z : SeqSpace 1 ↦ (z j, z k))) :=
        (integral_map (φ := fun z : SeqSpace 1 ↦ (z j, z k)) hpair.aemeasurable
          hf.aestronglyMeasurable).symm
    _ = ∫ p, f p ∂(rademacherOneMeasure.prod rademacherOneMeasure) := by rw [hmap]
    _ = (4⁻¹ : ℝ≥0∞).toReal •
          ((∫ p, f p ∂Measure.dirac (rademacherVec true, rademacherVec true) +
            ∫ p, f p ∂Measure.dirac (rademacherVec true, rademacherVec false)) +
          (∫ p, f p ∂Measure.dirac (rademacherVec false, rademacherVec true) +
            ∫ p, f p ∂Measure.dirac (rademacherVec false, rademacherVec false))) := by
        rw [hprod, integral_smul_measure,
          integral_add_measure ((hint_dirac _).add_measure (hint_dirac _))
            ((hint_dirac _).add_measure (hint_dirac _)),
          integral_add_measure (hint_dirac _) (hint_dirac _),
          integral_add_measure (hint_dirac _) (hint_dirac _)]
    _ = (f (rademacherVec true, rademacherVec true) +
          f (rademacherVec true, rademacherVec false) +
          f (rademacherVec false, rademacherVec true) +
          f (rademacherVec false, rademacherVec false)) / 4 := by
        simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
        ring

private lemma autocorr_two_dim_diag_props {μ : Measure (SeqSpace 1)}
    {H : SeqSpace 1 → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hmat : autocorrMatrix μ H = Matrix.diagonal ![a, b]) :
    (autocorrMatrix μ H).PosDef ∧
    minEig μ H zero_lt_two = min a b ∧
    maxEig μ H zero_lt_two = max a b ∧
    (autocorrMatrix μ H).l2CondNumber = max a b / min a b := by
  have hPos : (autocorrMatrix μ H).PosDef := by
    rw [hmat, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i
    · simpa using ha
    · simpa using hb
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  have he₀_norm : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [e₀, Fin.sum_univ_two]
  have he₁_norm : ‖e₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [e₁, Fin.sum_univ_two]
  have he₀_quad : e₀.ofLp ⬝ᵥ (autocorrMatrix μ H *ᵥ e₀.ofLp) = a := by
    rw [hmat]; simp [e₀, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  have he₁_quad : e₁.ofLp ⬝ᵥ (autocorrMatrix μ H *ᵥ e₁.ofLp) = b := by
    rw [hmat]; simp [e₁, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  have hmin_le_a : minEig μ H zero_lt_two ≤ a := by
    have h := minEig_mul_norm_sq_le_autocorr μ H zero_lt_two e₀
    rwa [he₀_norm, mul_one, he₀_quad] at h
  have hmin_le_b : minEig μ H zero_lt_two ≤ b := by
    have h := minEig_mul_norm_sq_le_autocorr μ H zero_lt_two e₁
    rwa [he₁_norm, mul_one, he₁_quad] at h
  have ha_le_max : a ≤ maxEig μ H zero_lt_two := by
    have h := autocorr_le_maxEig_mul_norm_sq μ H zero_lt_two e₀
    rwa [he₀_norm, mul_one, he₀_quad] at h
  have hb_le_max : b ≤ maxEig μ H zero_lt_two := by
    have h := autocorr_le_maxEig_mul_norm_sq μ H zero_lt_two e₁
    rwa [he₁_norm, mul_one, he₁_quad] at h
  have hA := isHermitian_autocorrMatrix μ H
  have heig_bounds : ∀ i : Fin 2, min a b ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ max a b := by
    intro i
    let v : EuclideanSpace ℝ (Fin 2) := hA.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    have hv_sq : (v 0) ^ 2 + (v 1) ^ 2 = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by rw [hv_norm]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      simpa [dotProduct, Fin.sum_univ_two, sq] using hv_sq
    have hv_eig : v.ofLp ⬝ᵥ (autocorrMatrix μ H *ᵥ v.ofLp) = hA.eigenvalues i := by
      change v.ofLp ⬝ᵥ (autocorrMatrix μ H *ᵥ (hA.eigenvectorBasis i).ofLp) = _
      rw [hA.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
    have hv_diag : v.ofLp ⬝ᵥ (autocorrMatrix μ H *ᵥ v.ofLp) = a * (v 0) ^ 2 + b * (v 1) ^ 2 := by
      rw [hmat]; simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      change v 0 * (a * v 0) + v 1 * (b * v 1) = a * (v 0) ^ 2 + b * (v 1) ^ 2
      ring
    constructor
    · nlinarith [min_le_left a b, min_le_right a b, sq_nonneg (v 0), sq_nonneg (v 1)]
    · nlinarith [le_max_left a b, le_max_right a b, sq_nonneg (v 0), sq_nonneg (v 1)]
  have hmin_eq : minEig μ H zero_lt_two = min a b :=
    le_antisymm (le_min hmin_le_a hmin_le_b)
      (by rw [minEig_def, Finset.le_inf'_iff]; exact fun i _ ↦ (heig_bounds i).1)
  have hmax_eq : maxEig μ H zero_lt_two = max a b :=
    le_antisymm
      (by rw [maxEig_def, Finset.sup'_le_iff]; exact fun i _ ↦ (heig_bounds i).2)
      (max_le ha_le_max hb_le_max)
  refine ⟨hPos, hmin_eq, hmax_eq, ?_⟩
  rw [l2CondNumber_autocorrMatrix_eq zero_lt_two hPos, hmin_eq, hmax_eq]

/-- An affine scaling operator `f ↦ b + c • f` on `Lp ℝ 2 μ` with `0 ≤ c < 1` is a
`c`-contraction. -/
lemma contractingWith_affine_smul {μ : Measure (SeqSpace 1)} (b : Lp ℝ 2 μ)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ContractingWith ⟨c, hc0⟩ (fun f : Lp ℝ 2 μ ↦ b + c • f) := by
  refine ⟨Subtype.mk_lt_mk.mpr hc1, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hc0]
  rfl

private lemma onlineDrift_affine_smul {μ : Measure (SeqSpace 1)}
    {H : SeqSpace 1 → EuclideanSpace ℝ (Fin 2)} (hH : MemLp H 2 μ)
    (b : Lp ℝ 2 μ) (c : ℝ) (W : EuclideanSpace ℝ (Fin 2)) :
    onlineDrift μ H hH (fun f ↦ b + c • f) W =
      (1 - c) • WithLp.toLp 2 (autocorrMatrix μ H *ᵥ W.ofLp) - crossCorr μ H b := by
  ext i
  rw [onlineDrift_def]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, crossCorr_apply]
  have hcc :
      ∫ z, H z i * ((b + c • linReadoutLp μ H hH W : Lp ℝ 2 μ) : SeqSpace 1 → ℝ) z ∂μ =
        (∫ z, H z i * (b : SeqSpace 1 → ℝ) z ∂μ) +
          c * ∫ z, H z i * (linReadoutLp μ H hH W : SeqSpace 1 → ℝ) z ∂μ := by
    have hcongr :
        (fun z ↦ H z i * ((b + c • linReadoutLp μ H hH W : Lp ℝ 2 μ) : SeqSpace 1 → ℝ) z) =ᵐ[μ]
          fun z ↦ H z i * (b : SeqSpace 1 → ℝ) z +
            c * (H z i * (linReadoutLp μ H hH W : SeqSpace 1 → ℝ) z) := by
      filter_upwards [Lp.coeFn_add b (c • linReadoutLp μ H hH W),
        Lp.coeFn_smul c (linReadoutLp μ H hH W)] with z hadd hsmul
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]
      ring
    have hint1 : Integrable (fun z ↦ H z i * (b : SeqSpace 1 → ℝ) z) μ :=
      (memLp_coord hH i).integrable_mul (Lp.memLp b)
    have hint2 : Integrable (fun z ↦ c * (H z i * (linReadoutLp μ H hH W : SeqSpace 1 → ℝ) z)) μ :=
      ((memLp_coord hH i).integrable_mul (Lp.memLp (linReadoutLp μ H hH W))).const_mul c
    rw [integral_congr_ae hcongr, integral_add hint1 hint2, integral_const_mul]
  have hlin : ∫ z, H z i * (linReadoutLp μ H hH W : SeqSpace 1 → ℝ) z ∂μ =
      (autocorrMatrix μ H *ᵥ W.ofLp) i := by
    have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (crossCorr_linReadoutLp hH W)
    simpa [crossCorr_apply] using h
  rw [hcc, hlin]
  change (autocorrMatrix μ H *ᵥ W.ofLp) i -
      ((∫ z, H z i * (b : SeqSpace 1 → ℝ) z ∂μ) + c * (autocorrMatrix μ H *ᵥ W.ofLp) i) =
    (1 - c) * (autocorrMatrix μ H *ᵥ W.ofLp) i - ∫ z, H z i * (b : SeqSpace 1 → ℝ) z ∂μ
  ring

private lemma hasDerivAt_toLp_two_exp (w₀ w₁ r₀ r₁ t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ WithLp.toLp 2 ![w₀ + Real.exp (-r₀ * s), w₁ + Real.exp (-r₁ * s)])
      (WithLp.toLp 2 ![-r₀ * Real.exp (-r₀ * t), -r₁ * Real.exp (-r₁ * t)]) t := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  have h0 : HasDerivAt (fun s : ℝ ↦ w₀ + Real.exp (-r₀ * s)) (-r₀ * Real.exp (-r₀ * t)) t := by
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-r₀ * s)) (-r₀ * Real.exp (-r₀ * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-r₀)).exp
    simpa using he.const_add w₀
  have h1 : HasDerivAt (fun s : ℝ ↦ w₁ + Real.exp (-r₁ * s)) (-r₁ * Real.exp (-r₁ * t)) t := by
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-r₁ * s)) (-r₁ * Real.exp (-r₁ * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-r₁)).exp
    simpa using he.const_add w₁
  convert (h0.smul_const e₀).add (h1.smul_const e₁) using 1
  · ext s i; fin_cases i <;> simp [e₀, e₁]
  · ext i; fin_cases i <;> simp [e₀, e₁]

/-- Non-vacuity witness inhabiting `online_ode_exp_conv` on `rademacherSeqMeasure` with
`2`-dimensional feature map `H z = (2 z₀, z_{-1})` (`Σ = diag(4, 1)`, `κ₂(Σ) = 4 > 1`),
inhomogeneous contraction `Φ f = z₀ + (1 / 8) • f`, nonzero fixed point `W* = (4 / 7, 0)`, and
non-constant ODE solution `W t = (4 / 7 + exp(-7 t / 2), exp(-7 t / 8))`. -/
theorem nonvacuity_online_ode_exp_conv :
    let H : SeqSpace 1 → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 ![2 * z 0 0, z (-1) 0]
    let rLp : Lp ℝ 2 rademacherSeqMeasure :=
      (memLp_of_continuous_rademacher
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
          (continuous_apply (0 : ℤ)))).toLp (fun z : SeqSpace 1 ↦ z 0 0)
    let Φ : Lp ℝ 2 rademacherSeqMeasure → Lp ℝ 2 rademacherSeqMeasure :=
      fun f ↦ rLp + (1 / 8 : ℝ) • f
    let W : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 ![4 / 7 + Real.exp (-(7 / 2 : ℝ) * t), Real.exp (-(7 / 8 : ℝ) * t)]
    ∃ (hH : MemLp H 2 rademacherSeqMeasure)
      (hPos : (autocorrMatrix rademacherSeqMeasure H).PosDef),
      let W_star := projectedBellmanFixedPoint rademacherSeqMeasure H hH hPos
        (contractingWith_affine_smul rLp (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num))
      let δ := minEig rademacherSeqMeasure H zero_lt_two -
        (1 / 8 : ℝ) * maxEig rademacherSeqMeasure H zero_lt_two
      1 < (autocorrMatrix rademacherSeqMeasure H).l2CondNumber ∧
      W_star ≠ 0 ∧
      W 0 ≠ W_star ∧
      0 < δ ∧
      (∀ t, HasDerivAt W (-onlineDrift rademacherSeqMeasure H hH Φ (W t)) t) ∧
      (∀ t, 0 ≤ t → ‖W t - W_star‖ ≤ Real.exp (-δ * t) * ‖W 0 - W_star‖) ∧
      Tendsto W atTop (𝓝 W_star) := by
  intro H rLp Φ W
  have hcont_eval : ∀ k : ℤ, Continuous (fun z : SeqSpace 1 ↦ z k 0) := fun k ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp (continuous_apply k)
  have hH_cont : Continuous H :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const.mul (hcont_eval 0)
      · exact hcont_eval (-1))
  have hH : MemLp H 2 rademacherSeqMeasure := memLp_of_continuous_rademacher hH_cont
  have hmat : autocorrMatrix rademacherSeqMeasure H = Matrix.diagonal ![(4 : ℝ), 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [autocorrMatrix_apply, H]
    · change ∫ z : SeqSpace 1, (2 * z 0 0) * (2 * z 0 0) ∂rademacherSeqMeasure = 4
      have heq : (fun z : SeqSpace 1 ↦ 2 * z 0 0 * (2 * z 0 0)) =
          fun z ↦ 4 * (z 0 0) ^ 2 := by ext z; ring
      rw [heq, integral_const_mul, integral_rademacher_eval_sq 0]; ring
    · change ∫ z : SeqSpace 1, (2 * z 0 0) * z (-1) 0 ∂rademacherSeqMeasure = 0
      have heq : (fun z : SeqSpace 1 ↦ 2 * z 0 0 * z (-1) 0) =
          fun z ↦ 2 * (z 0 0 * z (-1) 0) := by ext z; ring
      rw [heq, integral_const_mul, integral_rademacher_eval_mul_ne (by decide : (0 : ℤ) ≠ -1)]
      ring
    · change ∫ z : SeqSpace 1, z (-1) 0 * (2 * z 0 0) ∂rademacherSeqMeasure = 0
      have heq : (fun z : SeqSpace 1 ↦ z (-1) 0 * (2 * z 0 0)) =
          fun z ↦ 2 * (z (-1) 0 * z 0 0) := by ext z; ring
      rw [heq, integral_const_mul, integral_rademacher_eval_mul_ne (by decide : (-1 : ℤ) ≠ 0)]
      ring
    · change ∫ z : SeqSpace 1, z (-1) 0 * z (-1) 0 ∂rademacherSeqMeasure = 1
      simpa [sq] using integral_rademacher_eval_sq (-1)
  obtain ⟨hPos, _, _, hcond⟩ :=
    autocorr_two_dim_diag_props (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1) hmat
  have hcond_eq : (autocorrMatrix rademacherSeqMeasure H).l2CondNumber = 4 := by
    rw [hcond]; norm_num
  have hcond_gt : 1 < (autocorrMatrix rademacherSeqMeasure H).l2CondNumber := by
    rw [hcond_eq]; norm_num
  have hΦ := contractingWith_affine_smul rLp (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
  have hτ : ((⟨1 / 8, by norm_num⟩ : ℝ≥0) : ℝ) <
      (autocorrMatrix rademacherSeqMeasure H).l2CondNumber⁻¹ := by
    rw [hcond_eq]; norm_num
  have hcc_rLp : crossCorr rademacherSeqMeasure H rLp = WithLp.toLp 2 ![(2 : ℝ), 0] := by
    ext i; fin_cases i <;> simp only [crossCorr_apply, H]
    · change ∫ z : SeqSpace 1, (2 * z 0 0) * (rLp : SeqSpace 1 → ℝ) z ∂rademacherSeqMeasure = 2
      have hcongr : (fun z : SeqSpace 1 ↦ 2 * z 0 0 * (rLp : SeqSpace 1 → ℝ) z) =ᵐ[
          rademacherSeqMeasure] fun z ↦ 2 * (z 0 0) ^ 2 := by
        filter_upwards [(memLp_of_continuous_rademacher (hcont_eval 0)).coeFn_toLp] with z hz
        rw [hz]; ring
      rw [integral_congr_ae hcongr, integral_const_mul, integral_rademacher_eval_sq 0]
      norm_num
    · change ∫ z : SeqSpace 1, z (-1) 0 * (rLp : SeqSpace 1 → ℝ) z ∂rademacherSeqMeasure = 0
      have hcongr : (fun z : SeqSpace 1 ↦ z (-1) 0 * (rLp : SeqSpace 1 → ℝ) z) =ᵐ[
          rademacherSeqMeasure] fun z ↦ z (-1) 0 * z 0 0 := by
        filter_upwards [(memLp_of_continuous_rademacher (hcont_eval 0)).coeFn_toLp] with z hz
        rw [hz]
      rw [integral_congr_ae hcongr, integral_rademacher_eval_mul_ne (by decide : (-1 : ℤ) ≠ 0)]
  have hdrift : ∀ V : EuclideanSpace ℝ (Fin 2),
      onlineDrift rademacherSeqMeasure H hH Φ V =
        WithLp.toLp 2 ![(7 / 2 : ℝ) * V 0 - 2, (7 / 8 : ℝ) * V 1] := by
    intro V
    rw [onlineDrift_affine_smul hH rLp (1 / 8) V, hmat, hcc_rLp]
    ext i; fin_cases i
    · change (1 - (1 / 8 : ℝ)) * (Matrix.diagonal ![(4 : ℝ), 1] *ᵥ V.ofLp) 0 - 2 =
        (7 / 2 : ℝ) * V 0 - 2
      simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero]; ring
    · change (1 - (1 / 8 : ℝ)) * (Matrix.diagonal ![(4 : ℝ), 1] *ᵥ V.ofLp) 1 - 0 =
        (7 / 8 : ℝ) * V 1
      simp only [Matrix.mulVec_diagonal, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have hW : ∀ t, HasDerivAt W (-onlineDrift rademacherSeqMeasure H hH Φ (W t)) t := by
    intro t
    have hd := hasDerivAt_toLp_two_exp (4 / 7) 0 (7 / 2) (7 / 8) t
    convert hd using 1
    · ext s i; fin_cases i <;> simp [W]
    · rw [hdrift]; ext i; fin_cases i
      · simp [W]; ring
      · simp [W]
  obtain ⟨hδ, h0_star, _, _, hexp, htend⟩ :=
    online_ode_exp_conv hH zero_lt_two hPos hΦ hτ hW
  let W₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(4 / 7 : ℝ), 0]
  have hW₀_zero : onlineDrift rademacherSeqMeasure H hH Φ W₀ = 0 := by
    rw [hdrift]; ext i; fin_cases i
    · simp [W₀]; norm_num
    · simp [W₀]
  have hWstar_eq : projectedBellmanFixedPoint rademacherSeqMeasure H hH hPos hΦ = W₀ := by
    obtain ⟨_, _, huniq⟩ := existsUnique_onlineDrift_eq_zero hH hPos hΦ
    exact (huniq _ h0_star).trans (huniq _ hW₀_zero).symm
  have hWstar_ne : projectedBellmanFixedPoint rademacherSeqMeasure H hH hPos hΦ ≠ 0 := by
    rw [hWstar_eq]
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [W₀] at h0
  have hW0_ne : W 0 ≠ projectedBellmanFixedPoint rademacherSeqMeasure H hH hPos hΦ := by
    rw [hWstar_eq]
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [W, W₀] at h0
  exact ⟨hH, hPos, hcond_gt, hWstar_ne, hW0_ne, hδ, hW, hexp, htend⟩

/-- Non-vacuity witness inhabiting `esn_online_ode_exp_conv` on `rademacherSeqMeasure` with a
genuinely recurrent `2`-dimensional ReLU ESN (`A = !![0, 0; 1 / 4, 0] ≠ 0`, `C = !![2; -1]`,
`ζ = 0`, giving `Σ = diag(2, 13 / 16)`, `κ₂(Σ) = 32 / 13 > 1`), inhomogeneous contraction
`Φ f = 1 + (1 / 4) • f`, nonzero fixed point `W* = (2 / 3, 40 / 39)`, and non-constant ODE
solution `W t = (2 / 3 + exp(-3 t / 2), 40 / 39 + exp(-39 t / 64))`. -/
theorem nonvacuity_esn_online_ode_exp_conv :
    let p : ESNParams 2 1 :=
      { A := !![(0 : ℝ), 0; 1 / 4, 0]
        C := !![(2 : ℝ); -1]
        zeta := 0 }
    let constOneLp : Lp ℝ 2 rademacherSeqMeasure :=
      (memLp_of_continuous_rademacher continuous_const).toLp (fun _ : SeqSpace 1 ↦ (1 : ℝ))
    let Φ : Lp ℝ 2 rademacherSeqMeasure → Lp ℝ 2 rademacherSeqMeasure :=
      fun f ↦ constOneLp + (1 / 4 : ℝ) • f
    let W : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2
        ![2 / 3 + Real.exp (-(3 / 2 : ℝ) * t), 40 / 39 + Real.exp (-(39 / 64 : ℝ) * t)]
    ∃ (hESP : HasCausalESP p.update)
      (hH : MemLp (esnFunctional p hESP) 2 rademacherSeqMeasure)
      (hPos : (autocorrMatrix rademacherSeqMeasure (esnFunctional p hESP)).PosDef),
      let W_star := projectedBellmanFixedPoint rademacherSeqMeasure (esnFunctional p hESP) hH hPos
        (contractingWith_affine_smul constOneLp (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
      let δ := minEig rademacherSeqMeasure (esnFunctional p hESP) zero_lt_two -
        (1 / 4 : ℝ) * maxEig rademacherSeqMeasure (esnFunctional p hESP) zero_lt_two
      p.A ≠ 0 ∧
      1 < (autocorrMatrix rademacherSeqMeasure (esnFunctional p hESP)).l2CondNumber ∧
      W_star ≠ 0 ∧
      W 0 ≠ W_star ∧
      0 < δ ∧
      (∀ t, HasDerivAt W (-onlineDrift rademacherSeqMeasure (esnFunctional p hESP) hH Φ (W t)) t) ∧
      (∀ t, 0 ≤ t → ‖W t - W_star‖ ≤ Real.exp (-δ * t) * ‖W 0 - W_star‖) ∧
      Tendsto W atTop (𝓝 W_star) := by
  intro p constOneLp Φ W
  have hA_ne : p.A ≠ 0 := by
    intro h
    have h10 := congr_fun (congr_fun h 1) 0
    norm_num [p] at h10
  have hupd0 : ∀ (x : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 1)),
      p.update x v 0 = Real.relu (2 * v 0) := by
    intro x v
    simp [p, ESNParams.update_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hupd1 : ∀ (x : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 1)),
      p.update x v 1 = Real.relu ((1 / 4 : ℝ) * x 0 - v 0) := by
    intro x v
    simp only [p, ESNParams.update_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, PiLp.zero_apply, zero_mul, add_zero]
    congr 1; ring
  let stateOf : SeqSpace 1 → SeqSpace 2 := fun z k ↦
    WithLp.toLp 2 ![Real.relu (2 * z k 0), Real.relu ((1 / 4 : ℝ) * Real.relu (2 * z (k - 1) 0) -
      z k 0)]
  have hstate_step : ∀ (z : SeqSpace 1) (k : ℤ),
      stateOf z k = p.update (stateOf z (k - 1)) (z k) := fun z k ↦ by
    ext i; fin_cases i
    · change Real.relu (2 * z k 0) = p.update (stateOf z (k - 1)) (z k) 0
      rw [hupd0]
    · change Real.relu ((1 / 4 : ℝ) * Real.relu (2 * z (k - 1) 0) - z k 0) =
        p.update (stateOf z (k - 1)) (z k) 1
      rw [hupd1]; rfl
  have hESP : HasCausalESP p.update := hasCausalESP_iff.mpr fun z ↦ by
    refine ⟨stateOf z, hstate_step z, fun y hy ↦ ?_⟩
    have hy0 : ∀ k : ℤ, y k 0 = Real.relu (2 * z k 0) := fun k ↦ by
      rw [hy k, hupd0]
    ext k i; fin_cases i
    · change y k 0 = Real.relu (2 * z k 0); exact hy0 k
    · change y k 1 = Real.relu ((1 / 4 : ℝ) * Real.relu (2 * z (k - 1) 0) - z k 0)
      rw [hy k, hupd1, hy0 (k - 1)]
  have hfun : esnFunctional p hESP = fun z ↦
      WithLp.toLp 2 ![Real.relu (2 * z 0 0),
        Real.relu ((1 / 4 : ℝ) * Real.relu (2 * z (-1) 0) - z 0 0)] := by
    ext z i
    rw [esnFunctional_def, causalReservoirFunctional_apply]
    have huniq := causalReservoirFilter_unique hESP (z := z) (x := stateOf z) (hstate_step z)
    rw [← huniq]
    fin_cases i <;> simp [stateOf]
  have hcont_eval : ∀ k : ℤ, Continuous (fun z : SeqSpace 1 ↦ z k 0) := fun k ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp (continuous_apply k)
  have hH_cont : Continuous (esnFunctional p hESP) := by
    rw [hfun]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact Real.continuous_relu.comp (continuous_const.mul (hcont_eval 0))
    · exact Real.continuous_relu.comp
        ((continuous_const.mul
          (Real.continuous_relu.comp (continuous_const.mul (hcont_eval (-1))))).sub
          (hcont_eval 0))
  have hH : MemLp (esnFunctional p hESP) 2 rademacherSeqMeasure :=
    memLp_of_continuous_rademacher hH_cont
  have hcont_v0 : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)
  have hcont_p1 : Continuous (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      q.1 0) := hcont_v0.comp continuous_fst
  have hcont_p2 : Continuous (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      q.2 0) := hcont_v0.comp continuous_snd
  have hcont_x0p : Continuous (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      Real.relu (2 * q.1 0)) := Real.continuous_relu.comp (continuous_const.mul hcont_p1)
  have hcont_x1p : Continuous (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      Real.relu ((1 / 4 : ℝ) * Real.relu (2 * q.2 0) - q.1 0)) :=
    Real.continuous_relu.comp
      ((continuous_const.mul (Real.continuous_relu.comp (continuous_const.mul hcont_p2))).sub
        hcont_p1)
  have hmat : autocorrMatrix rademacherSeqMeasure (esnFunctional p hESP) =
      Matrix.diagonal ![(2 : ℝ), 13 / 16] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [autocorrMatrix_apply, hfun]
    · change ∫ z : SeqSpace 1, Real.relu (2 * z 0 0) * Real.relu (2 * z 0 0)
          ∂rademacherSeqMeasure = 2
      rw [integral_rademacher_comp_eval_pair (by decide : (0 : ℤ) ≠ -1)
        (f := fun q ↦ Real.relu (2 * q.1 0) * Real.relu (2 * q.1 0))
        (hcont_x0p.mul hcont_x0p)]
      simp only [rademacherVec_apply, ↓reduceIte, Bool.false_eq_true, Real.relu_def]
      norm_num
    · change ∫ z : SeqSpace 1,
          Real.relu (2 * z 0 0) * Real.relu ((1 / 4 : ℝ) * Real.relu (2 * z (-1) 0) - z 0 0)
          ∂rademacherSeqMeasure = 0
      rw [integral_rademacher_comp_eval_pair (by decide : (0 : ℤ) ≠ -1)
        (f := fun q ↦ Real.relu (2 * q.1 0) *
          Real.relu ((1 / 4 : ℝ) * Real.relu (2 * q.2 0) - q.1 0))
        (hcont_x0p.mul hcont_x1p)]
      simp only [rademacherVec_apply, ↓reduceIte, Bool.false_eq_true, Real.relu_def]
      norm_num
    · change ∫ z : SeqSpace 1,
          Real.relu ((1 / 4 : ℝ) * Real.relu (2 * z (-1) 0) - z 0 0) * Real.relu (2 * z 0 0)
          ∂rademacherSeqMeasure = 0
      rw [integral_rademacher_comp_eval_pair (by decide : (0 : ℤ) ≠ -1)
        (f := fun q ↦ Real.relu ((1 / 4 : ℝ) * Real.relu (2 * q.2 0) - q.1 0) *
          Real.relu (2 * q.1 0))
        (hcont_x1p.mul hcont_x0p)]
      simp only [rademacherVec_apply, ↓reduceIte, Bool.false_eq_true, Real.relu_def]
      norm_num
    · change ∫ z : SeqSpace 1,
          Real.relu ((1 / 4 : ℝ) * Real.relu (2 * z (-1) 0) - z 0 0) *
            Real.relu ((1 / 4 : ℝ) * Real.relu (2 * z (-1) 0) - z 0 0)
          ∂rademacherSeqMeasure = 13 / 16
      rw [integral_rademacher_comp_eval_pair (by decide : (0 : ℤ) ≠ -1)
        (f := fun q ↦ Real.relu ((1 / 4 : ℝ) * Real.relu (2 * q.2 0) - q.1 0) *
          Real.relu ((1 / 4 : ℝ) * Real.relu (2 * q.2 0) - q.1 0))
        (hcont_x1p.mul hcont_x1p)]
      simp only [rademacherVec_apply, ↓reduceIte, Bool.false_eq_true, Real.relu_def]
      norm_num
  obtain ⟨hPos, _, _, hcond⟩ :=
    autocorr_two_dim_diag_props (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 13 / 16) hmat
  have hcond_eq : (autocorrMatrix rademacherSeqMeasure (esnFunctional p hESP)).l2CondNumber =
      32 / 13 := by
    rw [hcond]; norm_num
  have hcond_gt :
      1 < (autocorrMatrix rademacherSeqMeasure (esnFunctional p hESP)).l2CondNumber := by
    rw [hcond_eq]; norm_num
  have hΦ := contractingWith_affine_smul constOneLp (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  have hτ : ((⟨1 / 4, by norm_num⟩ : ℝ≥0) : ℝ) <
      (autocorrMatrix rademacherSeqMeasure (esnFunctional p hESP)).l2CondNumber⁻¹ := by
    rw [hcond_eq]; norm_num
  have hconst_ae : (constOneLp : SeqSpace 1 → ℝ) =ᵐ[rademacherSeqMeasure] fun _ ↦ (1 : ℝ) :=
    (memLp_of_continuous_rademacher
      (f := fun _ : SeqSpace 1 ↦ (1 : ℝ)) continuous_const).coeFn_toLp
  have hcc_one : crossCorr rademacherSeqMeasure (esnFunctional p hESP) constOneLp =
      WithLp.toLp 2 ![(1 : ℝ), 5 / 8] := by
    ext i; fin_cases i <;> simp only [crossCorr_apply, hfun]
    · change ∫ z : SeqSpace 1, Real.relu (2 * z 0 0) * (constOneLp : SeqSpace 1 → ℝ) z
          ∂rademacherSeqMeasure = 1
      have hcongr : (fun z : SeqSpace 1 ↦
          Real.relu (2 * z 0 0) * (constOneLp : SeqSpace 1 → ℝ) z) =ᵐ[rademacherSeqMeasure]
          fun z ↦ Real.relu (2 * z 0 0) := by
        filter_upwards [hconst_ae] with z hz
        rw [hz, mul_one]
      rw [integral_congr_ae hcongr,
        integral_rademacher_comp_eval_pair (by decide : (0 : ℤ) ≠ -1) hcont_x0p]
      simp only [rademacherVec_apply, ↓reduceIte, Bool.false_eq_true, Real.relu_def]
      norm_num
    · change ∫ z : SeqSpace 1,
          Real.relu ((1 / 4 : ℝ) * Real.relu (2 * z (-1) 0) - z 0 0) *
            (constOneLp : SeqSpace 1 → ℝ) z ∂rademacherSeqMeasure = 5 / 8
      have hcongr : (fun z : SeqSpace 1 ↦
          Real.relu ((1 / 4 : ℝ) * Real.relu (2 * z (-1) 0) - z 0 0) *
            (constOneLp : SeqSpace 1 → ℝ) z) =ᵐ[rademacherSeqMeasure]
          fun z ↦ Real.relu ((1 / 4 : ℝ) * Real.relu (2 * z (-1) 0) - z 0 0) := by
        filter_upwards [hconst_ae] with z hz
        rw [hz, mul_one]
      rw [integral_congr_ae hcongr,
        integral_rademacher_comp_eval_pair (by decide : (0 : ℤ) ≠ -1) hcont_x1p]
      simp only [rademacherVec_apply, ↓reduceIte, Bool.false_eq_true, Real.relu_def]
      norm_num
  have hdrift : ∀ V : EuclideanSpace ℝ (Fin 2),
      onlineDrift rademacherSeqMeasure (esnFunctional p hESP) hH Φ V =
        WithLp.toLp 2 ![(3 / 2 : ℝ) * V 0 - 1, (39 / 64 : ℝ) * V 1 - 5 / 8] := by
    intro V
    rw [onlineDrift_affine_smul hH constOneLp (1 / 4) V, hmat, hcc_one]
    ext i; fin_cases i
    · change (1 - (1 / 4 : ℝ)) * (Matrix.diagonal ![(2 : ℝ), 13 / 16] *ᵥ V.ofLp) 0 - 1 =
        (3 / 2 : ℝ) * V 0 - 1
      simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero]; ring
    · change (1 - (1 / 4 : ℝ)) * (Matrix.diagonal ![(2 : ℝ), 13 / 16] *ᵥ V.ofLp) 1 - 5 / 8 =
        (39 / 64 : ℝ) * V 1 - 5 / 8
      simp only [Matrix.mulVec_diagonal, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have hW : ∀ t,
      HasDerivAt W (-onlineDrift rademacherSeqMeasure (esnFunctional p hESP) hH Φ (W t)) t := by
    intro t
    have hd := hasDerivAt_toLp_two_exp (2 / 3) (40 / 39) (3 / 2) (39 / 64) t
    convert hd using 1
    · rw [hdrift]; ext i; fin_cases i <;> simp [W] <;> ring
  obtain ⟨hδ, h0_star, _, _, _, hexp, htend⟩ :=
    esn_online_ode_exp_conv p hESP hH zero_lt_two hPos hΦ hτ hW
  let W₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 / 3 : ℝ), 40 / 39]
  have hW₀_zero : onlineDrift rademacherSeqMeasure (esnFunctional p hESP) hH Φ W₀ = 0 := by
    rw [hdrift]; ext i; fin_cases i
    · simp [W₀]
    · simp [W₀]; norm_num
  have hWstar_eq :
      projectedBellmanFixedPoint rademacherSeqMeasure (esnFunctional p hESP) hH hPos hΦ = W₀ := by
    obtain ⟨_, _, huniq⟩ := existsUnique_onlineDrift_eq_zero hH hPos hΦ
    exact (huniq _ h0_star).trans (huniq _ hW₀_zero).symm
  have hWstar_ne :
      projectedBellmanFixedPoint rademacherSeqMeasure (esnFunctional p hESP) hH hPos hΦ ≠ 0 := by
    rw [hWstar_eq]
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [W₀] at h0
  have hW0_ne :
      W 0 ≠ projectedBellmanFixedPoint rademacherSeqMeasure (esnFunctional p hESP) hH hPos hΦ := by
    rw [hWstar_eq]
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [W, W₀] at h0
  exact ⟨hESP, hH, hPos, hA_ne, hcond_gt, hWstar_ne, hW0_ne, hδ, hW, hexp, htend⟩

/-! ### Sections 4 & 5 Non-Vacuity Witnesses -/

/-- Non-vacuity witness inhabiting `bee_eulerLagrange_iff_ode` and
`bee_eulerLagrange_deriv_iff_ode` at `c = 1 / 10, ε = 1 / 100, ω = 1, γ = 1 / 2, t = 0, y = 0,
v = 0` with nonzero optimal acceleration `a₀ = -8 / π`. -/
theorem nonvacuity_bee_eulerLagrange_iff_ode :
    let a₀ : ℝ := beeOptimalAccel (1 / 10) (1 / 100) 1 (1 / 2) 0 0 0
    let y : ℝ → ℝ := fun s ↦ (1 / 2) * a₀ * s ^ 2
    let v : ℝ → ℝ := fun s ↦ a₀ * s
    a₀ = -(8 / Real.pi) ∧
    (deriv (fun s ↦ deriv (fun u ↦ beeLagrangian (1 / 10) (1 / 100) 1 (1 / 2) s (y s) u) (v s)) 0 -
      deriv (fun w ↦ beeLagrangian (1 / 10) (1 / 100) 1 (1 / 2) 0 w (v 0)) (y 0) = 0) ∧
    (deriv (fun s ↦ deriv (fun u ↦
        beeLagrangian (1 / 10) (1 / 100) 1 (1 / 2) s (y s) u) (deriv y s)) 0 -
      deriv (fun w ↦ beeLagrangian (1 / 10) (1 / 100) 1 (1 / 2) 0 w (deriv y 0)) (y 0) = 0) := by
  intro a₀ y v
  have ha₀ : a₀ = -(8 / Real.pi) := by
    dsimp only [a₀]; rw [beeOptimalAccel_apply]
    simp only [mul_zero, zero_div, Real.cos_zero, Real.tan_zero, mul_one, add_zero]; ring
  have hv0 : v 0 ∈ Set.Ioo (-(1 / 10 : ℝ)) (1 / 10) := by
    simp only [v, mul_zero, Set.mem_Ioo]; norm_num
  have hva : HasDerivAt v a₀ 0 := by simpa [v] using (hasDerivAt_id (0 : ℝ)).const_mul a₀
  have hy : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt y (v s) s :=
    Filter.Eventually.of_forall fun s ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      convert h1.const_mul ((1 / 2 : ℝ) * a₀) using 1; dsimp only [v]; ring
  have h1 := (bee_eulerLagrange_iff_ode (c := 1 / 10) (ε := 1 / 100) (ω := 1) (γ := 1 / 2)
    (t := 0) (a := a₀) (y := y) (v := v) (by norm_num) (by norm_num) (by norm_num) hv0 hva).mpr
    (by simp [y, v, a₀])
  have h2 := (bee_eulerLagrange_deriv_iff_ode (c := 1 / 10) (ε := 1 / 100) (ω := 1) (γ := 1 / 2)
    (t := 0) (a := a₀) (y := y) (v := v) (by norm_num) (by norm_num) (by norm_num) hv0 hy hva).mpr
    (by simp [y, v, a₀])
  exact ⟨ha₀, h1, h2⟩

/-- Non-vacuity witness inhabiting `mmCont_hjb_eq_iff`, `mmDisc_bellman_eq_iff`, and
`mmTransitionOp_mmStationaryDensity` at `α = 1, β = 1, δ = 1, γ = 1 / 2, σ = 1, r = 0`. -/
theorem nonvacuity_marketMaking :
    mmContHJB 1 1 1 0 (mmContValue 1 1 1 1 0) 1 (mmContControl 1 1 1 1) =
      1 * mmContValue 1 1 1 1 0 1 ∧
    1 * (0 - 1 * (mmDiscControl 1 1 (1 / 2) 1 1) ^ 2 - 1 * 1 ^ 2) +
        (1 / 2 : ℝ) * ∫ w, mmDiscValue 1 1 (1 / 2) 1 0 1
            (1 + 1 * mmDiscControl 1 1 (1 / 2) 1 1 + 1 * Real.sqrt 1 * w)
          ∂(ProbabilityTheory.gaussianReal 0 1) =
      mmDiscValue 1 1 (1 / 2) 1 0 1 1 ∧
    mmTransitionOp (mmDiscGain 1 1 (1 / 2) 1) 1
        (mmStationaryDensity (mmDiscGain 1 1 (1 / 2) 1) 1) 1 =
      mmStationaryDensity (mmDiscGain 1 1 (1 / 2) 1) 1 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (mmCont_hjb_eq_iff zero_lt_one zero_lt_one zero_lt_one 1 0 1 _).mpr rfl
  · exact (mmDisc_bellman_eq_iff zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      zero_lt_one 1 0 1 _).mpr rfl
  · exact mmTransitionOp_mmStationaryDensity
      (mmDiscGain_one_mem_Ioo zero_lt_one zero_lt_one (by norm_num)) zero_lt_one 1

end

end Papers.arxiv_2102_06258
