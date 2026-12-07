module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilip Arumugam, Benjamin Van Roy, "The
   Value of Information When Deciding What to Learn", arXiv:2110.13973 (v1),
   https://arxiv.org/abs/2110.13973. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13973.InformationDirectedSampling

import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Posterior-Sample BLAIDS, Infinite-Slope IDS Recovery, and Target Optimality

Posterior-sample variance-BLAIDS equivalence, infinite-slope ($\beta \to \infty$) Blahut–Arimoto
concentration on optimal actions (both in the general tied-optimal-arms case and for a unique
optimal arm), exact recovery of Information-Directed Sampling (IDS) and sample-based variance-IDS,
rate-distortion dominance over $\varepsilon$-satisficing hand-crafted target actions, and joint
non-vacuous discrete and continuous-observation Gaussian bandit witnesses for `arXiv:2110.13973v1`
(*The Value of Information When Deciding What to Learn*, Dilip Arumugam and Benjamin Van Roy),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_13973.BanditRewardModel.optimalActions`,
  `Papers.arxiv_2110_13973.blaidsRewardVariance_uniformSample_eq_sampleRewardVarianceBlaids`,
  `Papers.arxiv_2110_13973.tendsto_baChannelStep_general`,
  `Papers.arxiv_2110_13973.tendsto_baChannelStep_optimal_action`,
  `Papers.arxiv_2110_13973.blaidsActionRegret_pure`,
  `Papers.arxiv_2110_13973.blaidsInfoRatio_pure_eq_idsInfoRatio`,
  `Papers.arxiv_2110_13973.sum_pure_opt_eq_card_optSampleSet`,
  `Papers.arxiv_2110_13973.sampleInducedMarginal_pure_eq`,
  `Papers.arxiv_2110_13973.sampleRewardVarianceBlaids_pure_eq_sampleRewardVarianceIds`.
- `Papers.arxiv_2110_13973.satisficingTargetChannel`,
  `Papers.arxiv_2110_13973.expectedDistortion_satisficingTargetChannel_le`,
  `Papers.arxiv_2110_13973.rateDistortion_expectedDistortion_le_satisficingTargetChannel`,
  `Papers.arxiv_2110_13973.rateDistortion_sq_le_satisficingTargetChannel`,
  `Papers.arxiv_2110_13973.exists_bernoulliBandit_rateDistortion_lt_satisficingTargetChannel`,
  `Papers.arxiv_2110_13973.exists_intendedDomain_bandit_witness`,
  `Papers.arxiv_2110_13973.exists_gaussianBandit_measVarianceBlaids_witness`,
  `Papers.arxiv_2110_13973.exists_gaussian_measSeqDecisionEnv_witness`.

## Source correspondence

In `neurips_arxiv.tex` (`arXiv:2110.13973v1`):
- Sections 2.1, 2.4, 3.2 & Section 4 (`fig:bern_gauss`, continuous Gaussian bandits):
  `BanditRewardModel.optimalActions`,
  `blaidsRewardVariance_uniformSample_eq_sampleRewardVarianceBlaids`,
  `tendsto_baChannelStep_general`, `tendsto_baChannelStep_optimal_action`,
  `blaidsActionRegret_pure`, `blaidsInfoRatio_pure_eq_idsInfoRatio`,
  `sum_pure_opt_eq_card_optSampleSet`, `sampleInducedMarginal_pure_eq`,
  `sampleRewardVarianceBlaids_pure_eq_sampleRewardVarianceIds`,
  `exists_gaussianBandit_measVarianceBlaids_witness`,
  `exists_gaussian_measSeqDecisionEnv_witness`.
- Appendix D (lines 546–552): `satisficingTargetChannel`,
  `expectedDistortion_satisficingTargetChannel_le`,
  `rateDistortion_expectedDistortion_le_satisficingTargetChannel`,
  `rateDistortion_sq_le_satisficingTargetChannel`,
  `exists_bernoulliBandit_rateDistortion_lt_satisficingTargetChannel`,
  `exists_intendedDomain_bandit_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Set Filter

namespace Papers.arxiv_2110_13973

private lemma sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have h := p.tsum_coe; rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a), h, ENNReal.toReal_one]

section SampleBlaidsAndIdsLimit

/-- Viewing `z > 0` posterior environment samples `eSample : Fin z → Θ` under the uniform index
source `PMF.uniformFintype (Fin z)`, exact `blaidsRewardVariance` equals
`sampleRewardVarianceBlaids`. -/
theorem blaidsRewardVariance_uniformSample_eq_sampleRewardVarianceBlaids
    {Θ A O : Type*} [Fintype A] [Fintype O] {z : ℕ} (hz : 0 < z)
    (M : BanditRewardModel Θ A O) (eSample : Fin z → Θ) (W_sample : Fin z → PMF A) (a : A) :
    blaidsRewardVariance ⟨fun i ↦ M.obsDist (eSample i), M.obsReward⟩
      (@PMF.uniformFintype (Fin z) _ ⟨⟨0, hz⟩⟩) W_sample a =
      sampleRewardVarianceBlaids M eSample W_sample a := by
  let _ : Nonempty (Fin z) := ⟨⟨0, hz⟩⟩
  let M' : BanditRewardModel (Fin z) A O := ⟨fun i ↦ M.obsDist (eSample i), M.obsReward⟩
  have hmean_eq : ∀ i : Fin z, M'.meanReward i a = M.meanReward (eSample i) a := fun i ↦ by
    rw [BanditRewardModel.meanReward_def, BanditRewardModel.meanReward_def]
  have hp_apply : ∀ i : Fin z, (PMF.uniformFintype (Fin z) i).toReal = (z : ℝ)⁻¹ := fun i ↦ by
    rw [PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hq_eq : ∀ a_tar : A,
      (InformationTheory.channelOutputPMF (PMF.uniformFintype (Fin z)) W_sample a_tar).toReal =
        sampleInducedMarginal W_sample a_tar := fun a_tar ↦ by
    rw [InformationTheory.toReal_channelOutputPMF_apply, sampleInducedMarginal_def]
    simp_rw [hp_apply, ← Finset.mul_sum]
  have huncond : blaidsUncondMeanReward M' (PMF.uniformFintype (Fin z)) a =
      (z : ℝ)⁻¹ * ∑ i : Fin z, M.meanReward (eSample i) a := by
    rw [blaidsUncondMeanReward_def]; simp_rw [hp_apply, hmean_eq, ← Finset.mul_sum]
  change blaidsRewardVariance M' (PMF.uniformFintype (Fin z)) W_sample a = _
  rw [blaidsRewardVariance_def, sampleRewardVarianceBlaids_def]
  refine Finset.sum_congr rfl fun a_tar _ ↦ ?_
  rw [hq_eq a_tar, huncond]
  by_cases hq0 : sampleInducedMarginal W_sample a_tar = 0
  · simp [hq0]
  · congr 2
    rw [blaidsCondMeanReward_def, hq_eq a_tar, ite_eq_right_iff.mpr fun h ↦ absurd h hq0]
    simp_rw [hp_apply, hmean_eq, mul_assoc, ← Finset.mul_sum, div_mul_eq_mul_div, ← Finset.sum_div]
    ring

/-- Finite set of optimal arms achieving `M.optimalMeanReward e` in environment `e`. -/
def BanditRewardModel.optimalActions {Θ A O : Type*} [Fintype A] [Nonempty A] [Fintype O]
    (M : BanditRewardModel Θ A O) (e : Θ) : Finset A :=
  @Finset.filter A (fun a ↦ M.meanReward e a = M.optimalMeanReward e)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `BanditRewardModel.optimalActions`. -/
lemma BanditRewardModel.optimalActions_def {Θ A O : Type*} [Fintype A] [Nonempty A] [Fintype O]
    (M : BanditRewardModel Θ A O) (e : Θ) :
    M.optimalActions e =
      @Finset.filter A (fun a ↦ M.meanReward e a = M.optimalMeanReward e)
        (Classical.decPred _) Finset.univ := by rfl

/-- An arm belongs to `M.optimalActions e` if and only if its mean reward equals
`M.optimalMeanReward e`. -/
@[simp, grind =]
theorem BanditRewardModel.mem_optimalActions_iff {Θ A O : Type*} [Fintype A] [Nonempty A]
    [Fintype O] (M : BanditRewardModel Θ A O) (e : Θ) (a : A) :
    a ∈ M.optimalActions e ↔ M.meanReward e a = M.optimalMeanReward e := by
  rw [BanditRewardModel.optimalActions_def M e]
  simp [Finset.mem_filter]

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun β : ℝ ↦ ∑ i ∈ s, f i β) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    simp_rw [Finset.sum_insert hxs]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- General infinite-slope limit for Blahut–Arimoto target-action channels (allowing tied optimal
arms): when `M.optimalActions e` carries positive reference weight under `q`,
`(InformationTheory.baChannelStep M.targetActionDistortion β q e a).toReal` converges as
$\beta \to \infty$ to the `q`-restricted conditional mass on `M.optimalActions e`, vanishing on
every suboptimal arm. -/
theorem tendsto_baChannelStep_general {Θ A O : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    [Fintype O] (M : BanditRewardModel Θ A O) (q : PMF A) (e : Θ)
    (hq_opt : 0 < ∑ a' ∈ M.optimalActions e, (q a').toReal) (a : A) :
    Filter.Tendsto
      (fun β : ℝ ↦ (InformationTheory.baChannelStep M.targetActionDistortion β q e a).toReal)
      Filter.atTop
      (nhds ((if a ∈ M.optimalActions e then (q a).toReal else 0) /
        ∑ a' ∈ M.optimalActions e, (q a').toReal)) := by
  have hterm : ∀ a' : A, Filter.Tendsto
      (fun β : ℝ ↦ (q a').toReal * Real.exp (-β * M.targetActionDistortion e a'))
      Filter.atTop
      (nhds (if a' ∈ M.optimalActions e then (q a').toReal else 0)) := by
    intro a'
    by_cases hopt : a' ∈ M.optimalActions e
    · have hd0 : M.targetActionDistortion e a' = 0 :=
        (M.targetActionDistortion_eq_zero_iff e a').mpr
          ((M.mem_optimalActions_iff e a').mp hopt)
      simp only [hopt, ↓reduceIte, hd0, mul_zero, Real.exp_zero, mul_one]
      exact tendsto_const_nhds
    · simp only [hopt, ↓reduceIte]
      have hne : M.meanReward e a' ≠ M.optimalMeanReward e :=
        fun h ↦ hopt ((M.mem_optimalActions_iff e a').mpr h)
      have hlt : M.meanReward e a' < M.optimalMeanReward e :=
        lt_of_le_of_ne (M.meanReward_le_optimalMeanReward e a') hne
      have hd_pos : 0 < M.targetActionDistortion e a' := by
        rw [BanditRewardModel.targetActionDistortion_def]
        exact sq_pos_of_pos (by linarith)
      have h1 : Filter.Tendsto (fun β : ℝ ↦ β * M.targetActionDistortion e a')
          Filter.atTop Filter.atTop := Filter.Tendsto.atTop_mul_const hd_pos Filter.tendsto_id
      have hlin : Filter.Tendsto (fun β : ℝ ↦ -β * M.targetActionDistortion e a')
          Filter.atTop Filter.atBot :=
        (Filter.tendsto_neg_atTop_atBot.comp h1).congr fun β ↦ by simp [neg_mul]
      have hmul := (tendsto_const_nhds (x := (q a').toReal)).mul
        (Real.tendsto_exp_atBot.comp hlin)
      rwa [mul_zero] at hmul
  have hsum_eq : ∑ a' ∈ M.optimalActions e, (q a').toReal =
      ∑ a' : A, if a' ∈ M.optimalActions e then (q a').toReal else 0 := by
    rw [← Finset.sum_filter (M := ℝ)]
    congr 1; ext a'; simp
  have hZ : Filter.Tendsto
      (fun β : ℝ ↦ InformationTheory.baPartitionFn M.targetActionDistortion β q e)
      Filter.atTop (nhds (∑ a' ∈ M.optimalActions e, (q a').toReal)) := by
    rw [hsum_eq]
    simp_rw [InformationTheory.baPartitionFn_def]
    exact tendsto_sum_finset Finset.univ fun a' _ ↦ hterm a'
  simp_rw [InformationTheory.toReal_baChannelStep_apply]
  exact (hterm a).div hZ hq_opt.ne'

/-- As $\beta \to \infty$, `InformationTheory.baChannelStep` concentrates all mass on the unique
optimal action `aStar` of environment `e` whenever `q aStar ≠ 0`. -/
theorem tendsto_baChannelStep_optimal_action {Θ A O : Type*} [Fintype A] [Nonempty A]
    [DecidableEq A] [Fintype O] (M : BanditRewardModel Θ A O) (q : PMF A) (e : Θ) (aStar : A)
    (ha_opt : M.meanReward e aStar = M.optimalMeanReward e)
    (ha_unique : ∀ a' : A, a' ≠ aStar → M.meanReward e a' < M.optimalMeanReward e)
    (hq : q aStar ≠ 0) (a : A) :
    Filter.Tendsto
      (fun β : ℝ ↦ (InformationTheory.baChannelStep M.targetActionDistortion β q e a).toReal)
      Filter.atTop (nhds (if a = aStar then 1 else 0)) := by
  have hopt_eq : M.optimalActions e = {aStar} := by
    ext a'
    simp only [BanditRewardModel.mem_optimalActions_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ by by_contra hne; exact (ha_unique a' hne).ne h, fun h ↦ h ▸ ha_opt⟩
  have hq_pos : 0 < (q aStar).toReal := ENNReal.toReal_pos hq (q.apply_ne_top aStar)
  have hgen := tendsto_baChannelStep_general M q e
    (by rw [hopt_eq, Finset.sum_singleton]; exact hq_pos) a
  simp only [hopt_eq, Finset.sum_singleton, Finset.mem_singleton] at hgen
  have hrhs : (if a = aStar then (q a).toReal else 0) / (q aStar).toReal =
      if a = aStar then 1 else 0 := by
    by_cases ha : a = aStar
    · subst ha; simp [div_self hq_pos.ne']
    · simp [ha]
  rwa [hrhs] at hgen

/-- Under `fun e ↦ PMF.pure (aStar e)`, `blaidsActionRegret` equals posterior expected arm regret
relative to `aStar`. -/
theorem blaidsActionRegret_pure {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ) (aStar : Θ → A) (a : A) :
    blaidsActionRegret M p (fun e ↦ PMF.pure (aStar e)) a =
      ∑ e : Θ, (p e).toReal * (M.meanReward e (aStar e) - M.meanReward e a) := by
  classical
  rw [blaidsActionRegret_def M p (fun e ↦ PMF.pure (aStar e)) a]
  exact Finset.sum_congr rfl fun e _ ↦ by simp [PMF.pure_apply, apply_ite ENNReal.toReal]

/-- Under `fun e ↦ PMF.pure (aStar e)`, `blaidsInfoRatio` coincides with `idsInfoRatio`. -/
theorem blaidsInfoRatio_pure_eq_idsInfoRatio {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O]
    [MeasurableSpace A] [MeasurableSpace O] (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (aStar : Θ → A) (π : PMF A) :
    blaidsInfoRatio M p (fun e ↦ PMF.pure (aStar e)) π = idsInfoRatio M p aStar π := by
  exact (idsInfoRatio_def M p aStar π).symm

/-- Summing deterministic optimal-action indicators across posterior samples counts
`optSampleSet`. -/
theorem sum_pure_opt_eq_card_optSampleSet {Θ A : Type*} [DecidableEq A] {z : ℕ}
    (eSample : Fin z → Θ) (aStar : Θ → A) (a_tar : A) :
    ∑ i : Fin z, ((PMF.pure (aStar (eSample i)) : PMF A) a_tar).toReal =
      ((optSampleSet eSample aStar a_tar).card : ℝ) := by
  rw [optSampleSet_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : aStar (eSample i) = a_tar
  · simp [PMF.pure_apply, h]
  · simp [PMF.pure_apply, h, Ne.symm h]

/-- For deterministic optimal-action channels on posterior samples, `sampleInducedMarginal` equals
`z⁻¹ * (optSampleSet eSample aStar a_tar).card`. -/
theorem sampleInducedMarginal_pure_eq {Θ A : Type*} [DecidableEq A] {z : ℕ}
    (eSample : Fin z → Θ) (aStar : Θ → A) (a_tar : A) :
    sampleInducedMarginal (fun i ↦ PMF.pure (aStar (eSample i))) a_tar =
      (z : ℝ)⁻¹ * ((optSampleSet eSample aStar a_tar).card : ℝ) := by
  rw [sampleInducedMarginal_def, sum_pure_opt_eq_card_optSampleSet]

/-- When per-sample target channels are deterministic at `aStar (eSample i)`,
`sampleRewardVarianceBlaids` recovers `sampleRewardVarianceIds`. -/
theorem sampleRewardVarianceBlaids_pure_eq_sampleRewardVarianceIds
    {Θ A O : Type*} [Fintype A] [DecidableEq A] [Fintype O] {z : ℕ}
    (M : BanditRewardModel Θ A O) (eSample : Fin z → Θ) (aStar : Θ → A) (a : A) :
    sampleRewardVarianceBlaids M eSample (fun i ↦ PMF.pure (aStar (eSample i))) a =
      sampleRewardVarianceIds M eSample aStar a := by
  rw [sampleRewardVarianceBlaids_def, sampleRewardVarianceIds_def]
  refine Finset.sum_congr rfl fun a_tar _ ↦ ?_
  rw [sampleInducedMarginal_pure_eq]
  set c : ℝ := ((optSampleSet eSample aStar a_tar).card : ℝ)
  by_cases hc : c = 0
  · simp [hc]
  · obtain ⟨i₀, _⟩ : (optSampleSet eSample aStar a_tar).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hc (by simp [c, hemp])
    have hz_ne : (z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i₀).ne'
    have hfilt : (∑ i ∈ optSampleSet eSample aStar a_tar, M.meanReward (eSample i) a) =
        ∑ i : Fin z, if aStar (eSample i) = a_tar then M.meanReward (eSample i) a else 0 := by
      rw [optSampleSet_def]
      exact Finset.sum_filter (fun i : Fin z ↦ aStar (eSample i) = a_tar)
        (fun i ↦ M.meanReward (eSample i) a)
    rw [show (z : ℝ)⁻¹ * c = c / (z : ℝ) by ring]
    congr 2; congr 1
    rw [hfilt]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : aStar (eSample i) = a_tar
    · simp only [PMF.pure_apply, h, ↓reduceIte, ENNReal.toReal_one]; field_simp
    · simp [PMF.pure_apply, h, Ne.symm h]

end SampleBlaidsAndIdsLimit

section SatisficingComparisonAndWitness

/-- Deterministic discrete channel induced by `BanditRewardModel.satisficingTargetAction`. -/
def satisficingTargetChannel {Θ A O : Type*} [Fintype A] [Nonempty A] [LinearOrder A] [Fintype O]
    (M : BanditRewardModel Θ A O) {ε : ℝ} (hε : 0 ≤ ε) :
    InformationTheory.DiscreteChannel Θ A :=
  fun e ↦ PMF.pure (M.satisficingTargetAction hε e)

/-- Definitional expansion of `satisficingTargetChannel`. -/
lemma satisficingTargetChannel_def {Θ A O : Type*} [Fintype A] [Nonempty A] [LinearOrder A]
    [Fintype O] (M : BanditRewardModel Θ A O) {ε : ℝ} (hε : 0 ≤ ε) :
    satisficingTargetChannel M hε = fun e ↦ PMF.pure (M.satisficingTargetAction hε e) := by rfl

/-- Pointwise action distribution of `satisficingTargetChannel` on environment `e`. -/
@[simp, grind =]
theorem satisficingTargetChannel_apply {Θ A O : Type*} [Fintype A] [Nonempty A] [LinearOrder A]
    [Fintype O] (M : BanditRewardModel Θ A O) {ε : ℝ} (hε : 0 ≤ ε) (e : Θ) :
    satisficingTargetChannel M hε e = PMF.pure (M.satisficingTargetAction hε e) := by rfl

/-- Expected squared-regret distortion of `satisficingTargetChannel` is at most `ε ^ 2`. -/
theorem expectedDistortion_satisficingTargetChannel_le {Θ A O : Type*} [Fintype Θ] [Fintype A]
    [Nonempty A] [LinearOrder A] [Fintype O] (M : BanditRewardModel Θ A O) (p : PMF Θ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    InformationTheory.expectedDistortion p (satisficingTargetChannel M hε)
      M.targetActionDistortion ≤ ε ^ 2 := by
  classical
  rw [InformationTheory.expectedDistortion_def]
  have hrow : ∀ e : Θ, ∑ a : A,
      (p e).toReal * (satisficingTargetChannel M hε e a).toReal * M.targetActionDistortion e a =
        (p e).toReal * M.targetActionDistortion e (M.satisficingTargetAction hε e) := fun e ↦ by
    simp [satisficingTargetChannel_apply, PMF.pure_apply, apply_ite ENNReal.toReal]
  simp_rw [hrow]
  exact (Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left
    (M.targetActionDistortion_satisficingTargetAction_le hε e) ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul])

/-- Rate-distortion at the expected distortion of `satisficingTargetChannel` never exceeds the
mutual information of `satisficingTargetChannel`. -/
theorem rateDistortion_expectedDistortion_le_satisficingTargetChannel {Θ A O : Type*}
    [Fintype Θ] [Fintype A] [Nonempty A] [LinearOrder A] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ) {ε : ℝ} (hε : 0 ≤ ε) :
    InformationTheory.rateDistortion p M.targetActionDistortion
        (InformationTheory.expectedDistortion p (satisficingTargetChannel M hε)
          M.targetActionDistortion) ≤
      InformationTheory.channelMutualInfoNat p (satisficingTargetChannel M hε) := by
  exact InformationTheory.rateDistortion_le_of_mem_rdFeasibleChannels
    (InformationTheory.mem_rdFeasibleChannels_iff.mpr
      (le_refl (InformationTheory.expectedDistortion p (satisficingTargetChannel M hε)
        M.targetActionDistortion)))

/-- Rate-distortion at distortion budget `ε ^ 2` never exceeds the mutual information of
`satisficingTargetChannel`. -/
theorem rateDistortion_sq_le_satisficingTargetChannel {Θ A O : Type*}
    [Fintype Θ] [Fintype A] [Nonempty A] [LinearOrder A] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ) {ε : ℝ} (hε : 0 ≤ ε) :
    InformationTheory.rateDistortion p M.targetActionDistortion (ε ^ 2) ≤
      InformationTheory.channelMutualInfoNat p (satisficingTargetChannel M hε) := by
  exact InformationTheory.rateDistortion_le_of_mem_rdFeasibleChannels
    (InformationTheory.mem_rdFeasibleChannels_iff.mpr
      (expectedDistortion_satisficingTargetChannel_le M p hε))

private lemma toReal_uniformFintype_bool (b : Bool) :
    (PMF.uniformFintype Bool b).toReal = 2⁻¹ := by
  rw [PMF.uniformFintype_apply, Fintype.card_bool, ENNReal.toReal_inv]
  norm_num

/-- There exists a 2-environment, 2-arm Bernoulli bandit with `[0, 1]` rewards and uniform prior
where `satisficingTargetChannel` requires strictly more nats of mutual information than the
rate-distortion limit at both its own expected distortion and at `ε ^ 2`. -/
theorem exists_bernoulliBandit_rateDistortion_lt_satisficingTargetChannel :
    ∃ (M : BanditRewardModel Bool Bool Bool) (p : PMF Bool) (ε : ℝ) (hε : 0 ≤ ε),
      (∀ a o, M.obsReward a o ∈ Set.Icc (0 : ℝ) 1) ∧
      0 < InformationTheory.expectedDistortion p (satisficingTargetChannel M hε)
        M.targetActionDistortion ∧
      InformationTheory.rateDistortion p M.targetActionDistortion
        (InformationTheory.expectedDistortion p (satisficingTargetChannel M hε)
          M.targetActionDistortion) <
        InformationTheory.channelMutualInfoNat p (satisficingTargetChannel M hε) ∧
      InformationTheory.rateDistortion p M.targetActionDistortion (ε ^ 2) <
        InformationTheory.channelMutualInfoNat p (satisficingTargetChannel M hε) := by
  let M : BanditRewardModel Bool Bool Bool :=
    { obsDist := fun e a ↦ match e, a with
        | false, false => PMF.uniformFintype Bool
        | false, true => PMF.pure true
        | true, false => PMF.pure false
        | true, true => PMF.pure true
      obsReward := fun _ o ↦ if o then 1 else 0 }
  let p : PMF Bool := PMF.uniformFintype Bool
  have hp : ∀ b : Bool, (p b).toReal = 2⁻¹ := toReal_uniformFintype_bool
  have hε : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hmean_ff : M.meanReward false false = 1 / 2 := by
    rw [BanditRewardModel.meanReward_def, Fintype.sum_bool]
    simp only [M, toReal_uniformFintype_bool]
    norm_num
  have hmean_ft : M.meanReward false true = 1 := by
    rw [BanditRewardModel.meanReward_def, Fintype.sum_bool]; simp [M]
  have hmean_tf : M.meanReward true false = 0 := by
    rw [BanditRewardModel.meanReward_def, Fintype.sum_bool]; simp [M]
  have hmean_tt : M.meanReward true true = 1 := by
    rw [BanditRewardModel.meanReward_def, Fintype.sum_bool]; simp [M]
  have hopt_f : M.optimalMeanReward false = 1 := by
    refine le_antisymm ?_ (hmean_ft ▸ M.meanReward_le_optimalMeanReward false true)
    rw [BanditRewardModel.optimalMeanReward_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun b _ ↦ ?_
    cases b <;> linarith [hmean_ff, hmean_ft]
  have hopt_t : M.optimalMeanReward true = 1 := by
    refine le_antisymm ?_ (hmean_tt ▸ M.meanReward_le_optimalMeanReward true true)
    rw [BanditRewardModel.optimalMeanReward_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun b _ ↦ ?_
    cases b <;> linarith [hmean_tf, hmean_tt]
  have hsts_f : M.satisficingTargetAction hε false = false :=
    (M.satisficingTargetAction_eq_iff hε false false).mpr
      ⟨by linarith [hopt_f, hmean_ff], fun b _ ↦ Bool.false_le b⟩
  have hsts_t : M.satisficingTargetAction hε true = true :=
    (M.satisficingTargetAction_eq_iff hε true true).mpr
      ⟨by linarith [hopt_t, hmean_tt], fun b hb ↦ by
        cases b; · exfalso; linarith [hopt_t, hmean_tf]
        · exact le_rfl⟩
  have hsts_eq : satisficingTargetChannel M hε = fun e ↦ PMF.pure e := by
    ext e a; cases e <;> [rw [satisficingTargetChannel_apply, hsts_f];
      rw [satisficingTargetChannel_apply, hsts_t]]
  have hD_sts : InformationTheory.expectedDistortion p (satisficingTargetChannel M hε)
      M.targetActionDistortion = 1 / 8 := by
    rw [hsts_eq, InformationTheory.expectedDistortion_idChannel, Fintype.sum_bool, hp, hp,
      BanditRewardModel.targetActionDistortion_def, BanditRewardModel.targetActionDistortion_def,
      hopt_f, hopt_t, hmean_ff, hmean_tt]
    norm_num
  have hd0 : InformationTheory.expectedDistortion p (fun _ : Bool ↦ PMF.pure true)
      M.targetActionDistortion = 0 := by
    rw [InformationTheory.expectedDistortion_def, Fintype.sum_bool, Fintype.sum_bool,
      Fintype.sum_bool]
    simp [PMF.pure_apply, BanditRewardModel.targetActionDistortion_def, hopt_f, hopt_t, hmean_ft,
      hmean_tt]
  have hI0 : InformationTheory.channelMutualInfoNat p (fun _ : Bool ↦ PMF.pure true) = 0 := by
    rw [InformationTheory.channelMutualInfoNat_eq_sub_pmfShannonEntropyReal]
    have hout : InformationTheory.channelOutputPMF p (fun _ : Bool ↦ PMF.pure true) =
        PMF.pure true := by
      ext b
      have hr : (InformationTheory.channelOutputPMF p (fun _ : Bool ↦ PMF.pure true) b).toReal =
          ((PMF.pure true : PMF Bool) b).toReal := by
        rw [InformationTheory.toReal_channelOutputPMF_apply, Fintype.sum_bool, hp, hp]
        cases b <;> simp [PMF.pure_apply]; norm_num
      rw [← ENNReal.ofReal_toReal ((InformationTheory.channelOutputPMF p _).apply_ne_top b),
        ← ENNReal.ofReal_toReal ((PMF.pure true : PMF Bool).apply_ne_top b), hr]
    rw [hout]; simp [InformationTheory.pmfShannonEntropyReal_pure]
  have hI_sts : InformationTheory.channelMutualInfoNat p (satisficingTargetChannel M hε) =
      Real.log 2 := by
    rw [hsts_eq, InformationTheory.channelMutualInfoNat_idChannel]
    change InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype Bool) = Real.log 2
    rw [(InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr
      rfl, Fintype.card_bool, Nat.cast_ofNat]
  have hrd_le : ∀ {D : ℝ}, 0 ≤ D →
      InformationTheory.rateDistortion p M.targetActionDistortion D ≤ 0 := fun hD ↦
    hI0 ▸ InformationTheory.rateDistortion_le_of_mem_rdFeasibleChannels
      (InformationTheory.mem_rdFeasibleChannels_iff.mpr (hd0.trans_le hD))
  refine ⟨M, p, 1 / 2, hε, fun a o ↦ by cases o <;> simp [M], by linarith [hD_sts], ?_, ?_⟩
  · linarith [hrd_le (by linarith [hD_sts] : 0 ≤ InformationTheory.expectedDistortion p
      (satisficingTargetChannel M hε) M.targetActionDistortion), hI_sts,
      Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  · linarith [hrd_le (by positivity : (0 : ℝ) ≤ (1 / 2) ^ 2), hI_sts,
      Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Joint intended-domain multi-armed bandit witness: an explicit 2-arm Bernoulli bandit with
uniform prior and uniform exploration policy simultaneously satisfying `[0, 1]` reward boundedness,
nonempty positive-distortion support, positive `posteriorMinPosDistortion`, strict distortion
feasibility at `D = 1 / 4`, strictly positive BLAIDS reward variance, information gain, and
non-trivial `blaidsInfoRatio ≤ varianceBlaidsRatio`. -/
theorem exists_intendedDomain_bandit_witness :
    ∃ (M : BanditRewardModel Bool Bool Bool) (p π : PMF Bool)
      (W : InformationTheory.DiscreteChannel Bool Bool),
      (∀ a o, M.obsReward a o ∈ Set.Icc (0 : ℝ) 1) ∧
      (posteriorPosDistortionPairs p M.targetActionDistortion).Nonempty ∧
      0 < posteriorMinPosDistortion p M.targetActionDistortion ∧
      (∃ W₀ : InformationTheory.DiscreteChannel Bool Bool,
        InformationTheory.expectedDistortion p W₀ M.targetActionDistortion < 1 / 4) ∧
      0 < ∑ a : Bool, (π a).toReal * blaidsRewardVariance M p W a ∧
      0 < blaidsInfoGain M p W π ∧
      0 < blaidsInfoRatio M p W π ∧
      blaidsInfoRatio M p W π ≤ varianceBlaidsRatio M p W π := by
  let M : BanditRewardModel Bool Bool Bool :=
    { obsDist := fun e a ↦ PMF.pure (a == e), obsReward := fun _ o ↦ if o then 1 else 0 }
  let p : PMF Bool := PMF.uniformFintype Bool
  let π : PMF Bool := PMF.uniformFintype Bool
  let W : InformationTheory.DiscreteChannel Bool Bool := fun e ↦ PMF.pure e
  have hp : ∀ b : Bool, (p b).toReal = 2⁻¹ := toReal_uniformFintype_bool
  have hπ : ∀ b : Bool, (π b).toReal = 2⁻¹ := toReal_uniformFintype_bool
  have hW : ∀ e : Bool, W e = PMF.pure e := fun _ ↦ rfl
  have hmean : ∀ e a : Bool, M.meanReward e a = if a = e then 1 else 0 := fun e a ↦ by
    rw [BanditRewardModel.meanReward_def, Fintype.sum_bool]; cases e <;> cases a <;> simp [M]
  have hopt : ∀ e : Bool, M.optimalMeanReward e = 1 := fun e ↦ by
    refine le_antisymm ?_
      (by have h1 := M.meanReward_le_optimalMeanReward e e; simpa [hmean] using h1)
    rw [BanditRewardModel.optimalMeanReward_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
    rw [hmean e a]; split_ifs <;> norm_num
  have hdist : ∀ e a : Bool, M.targetActionDistortion e a = if a = e then 0 else 1 := fun e a ↦ by
    rw [BanditRewardModel.targetActionDistortion_def, hopt e, hmean e a]; split_ifs <;> norm_num
  have hR : ∀ a o : Bool, M.obsReward a o ∈ Set.Icc (0 : ℝ) 1 := fun a o ↦ by
    cases o <;> simp [M]
  have hne : (posteriorPosDistortionPairs p M.targetActionDistortion).Nonempty :=
    ⟨(false, true), by
      rw [mem_posteriorPosDistortionPairs_iff, hdist]; simp [p, PMF.uniformFintype_apply]⟩
  have hout : ∀ b : Bool, (InformationTheory.channelOutputPMF p W b).toReal = 2⁻¹ := fun b ↦ by
    rw [InformationTheory.toReal_channelOutputPMF_apply, Fintype.sum_bool, hp, hp, hW, hW]
    cases b <;> simp [PMF.pure_apply]
  have huncond : ∀ a : Bool, blaidsUncondMeanReward M p a = 2⁻¹ := fun a ↦ by
    rw [blaidsUncondMeanReward_def, Fintype.sum_bool, hp, hp]
    cases a <;> simp [hmean]
  have hcond : ∀ a_tar a : Bool, blaidsCondMeanReward M p W a_tar a =
      if a = a_tar then 1 else 0 := fun a_tar a ↦ by
    rw [blaidsCondMeanReward_def, hout a_tar]
    simp only [inv_eq_zero, OfNat.ofNat_ne_zero, ↓reduceIte, Fintype.sum_bool, hp, hW]
    cases a_tar <;> cases a <;> simp [hmean, PMF.pure_apply]
  have hvar : 0 < ∑ a : Bool, (π a).toReal * blaidsRewardVariance M p W a := by
    simp only [Fintype.sum_bool, hπ, blaidsRewardVariance_def, hout, hcond, huncond]
    norm_num
  have hgain : 0 < blaidsInfoGain M p W π :=
    lt_of_lt_of_le (by positivity) (two_mul_blaidsRewardVariance_le_blaidsInfoGain M p W π hR)
  have hreg : 0 < blaidsExpectedRegret M p W π := by
    rw [blaidsExpectedRegret_def, Fintype.sum_bool]
    change 0 < (π true).toReal * blaidsActionRegret M p (fun e ↦ PMF.pure e) true +
      (π false).toReal * blaidsActionRegret M p (fun e ↦ PMF.pure e) false
    rw [blaidsActionRegret_pure, blaidsActionRegret_pure, Fintype.sum_bool, Fintype.sum_bool]
    simp only [hp, hπ, hmean]
    norm_num
  refine ⟨M, p, π, W, hR, hne, posteriorMinPosDistortion_pos hne, ⟨W, ?_⟩, hvar, hgain, ?_,
    blaidsInfoRatio_le_varianceBlaidsRatio M p W π hR hvar⟩
  · rw [InformationTheory.expectedDistortion_idChannel, Fintype.sum_bool, hdist, hdist]; norm_num
  · rw [blaidsInfoRatio_def]; exact div_pos (sq_pos_of_pos hreg) hgain

private lemma gaussian_prob_Ici_zero_lt_one :
    (gaussianReal 0 1).real (Set.Ici 0) < (gaussianReal 1 1).real (Set.Ici 0) := by
  have hmap : gaussianReal (1 : ℝ) 1 = (gaussianReal 0 1).map (fun x ↦ x + 1) := by
    rw [gaussianReal_map_add_const, zero_add]
  have hpre : (fun x : ℝ ↦ x + 1) ⁻¹' Set.Ici 0 = Set.Ici (-1 : ℝ) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ici]; constructor <;> intro h <;> linarith
  have hEq_Ici : gaussianReal (1 : ℝ) 1 (Set.Ici 0) =
      gaussianReal (0 : ℝ) 1 (Set.Ico (-1) 0) + gaussianReal (0 : ℝ) 1 (Set.Ici 0) := by
    rw [hmap, Measure.map_apply (measurable_add_const (1 : ℝ)) measurableSet_Ici, hpre,
      show Set.Ici (-1 : ℝ) = Set.Ico (-1 : ℝ) 0 ∪ Set.Ici 0 by
        ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ico]; constructor <;>
          intro hx <;> [exact lt_or_ge x 0 |>.imp (fun hlt ↦ ⟨hx, hlt⟩) id;
            rcases hx with ⟨h1, _⟩ | h2 <;> linarith],
      measure_union (Set.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Set.mem_Ico, Set.mem_Ici] at h1 h2; linarith) measurableSet_Ici]
  have hReal_Ici : (gaussianReal 1 1).real (Set.Ici 0) =
      (gaussianReal 0 1).real (Set.Ico (-1) 0) + (gaussianReal 0 1).real (Set.Ici 0) := by
    rw [Measure.real_def, hEq_Ici, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rfl
  have hpos_ico : 0 < (gaussianReal 0 1).real (Set.Ico (-1) 0) := by
    have hv1 : (1 : NNReal) ≠ 0 := one_ne_zero
    rw [Measure.real_def, gaussianReal_apply_eq_integral 0 hv1]
    let c : ℝ := (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ * Real.exp (-(1 : ℝ) / 2)
    have hc_pos : 0 < c := by positivity
    have hInt_ge : c ≤ ∫ x in Set.Ico (-1 : ℝ) 0, gaussianPDFReal 0 1 x := by
      have hvol : (MeasureTheory.volume : Measure ℝ).real (Set.Ico (-1 : ℝ) 0) = 1 := by
        rw [Measure.real_def, Real.volume_Ico]; norm_num
      have hc_int : c = ∫ _ in Set.Ico (-1 : ℝ) 0, c := by
        rw [setIntegral_const, hvol, smul_eq_mul, one_mul]
      rw [hc_int]
      refine setIntegral_mono_on
        (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
        (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ico fun x hx ↦ ?_
      rw [gaussianPDFReal_def]
      dsimp only [c]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hx1 : -1 ≤ x := hx.1
      have hx0 : x ≤ 0 := hx.2.le
      have hsq : x ^ 2 ≤ 1 := by nlinarith
      have hdiv : (-(x - 0) ^ 2) / (2 * ((1 : NNReal) : ℝ)) ≥ -(1 : ℝ) / 2 := by
        push_cast; linarith
      linarith
    rw [ENNReal.toReal_ofReal (hc_pos.le.trans hInt_ge)]
    exact hc_pos.trans_le hInt_ge
  linarith

/-- Continuous-observation Gaussian multi-armed bandit witness on `O = ℝ`: with threshold
`[0, 1]` reward `1_{0 ≤ o}` under unit-variance `gaussianReal` observations, uniform prior `P_E`,
uniform exploration `π`, and identity target kernel `W`, all hypotheses of the measurable-space
Pinsker variance-BLAIDS bounds hold jointly with strictly positive variance, information gain, and
information ratio. -/
theorem exists_gaussianBandit_measVarianceBlaids_witness :
    ∃ (M : MeasBanditRewardModel Bool Bool ℝ) (P_E π : Measure Bool) (W : Kernel Bool Bool),
      IsProbabilityMeasure P_E ∧
      IsProbabilityMeasure π ∧
      IsMarkovKernel W ∧
      (∀ a o, M.obsReward a o ∈ Set.Icc (0 : ℝ) 1) ∧
      0 < ∑ a : Bool, π.real {a} * measBlaidsRewardVariance M P_E W a ∧
      0 < measBlaidsInfoGain M P_E W π ∧
      0 < measBlaidsInfoRatio M P_E W π ∧
      measBlaidsInfoRatio M P_E W π ≤ measVarianceBlaidsRatio M P_E W π / 2 ∧
      measBlaidsInfoRatio M P_E W π ≤ measVarianceBlaidsRatio M P_E W π := by
  let obsK : Kernel (Bool × Bool) ℝ :=
    ⟨fun p ↦ ProbabilityTheory.gaussianReal (if p.2 = p.1 then 1 else 0) 1,
      Measurable.of_discrete⟩
  let M : MeasBanditRewardModel Bool Bool ℝ :=
    { obsDist := obsK
      isMarkov_obsDist :=
        ⟨fun _ ↦ by change IsProbabilityMeasure (gaussianReal _ _); infer_instance⟩
      obsReward := fun _ o ↦ if 0 ≤ o then 1 else 0
      measurable_obsReward :=
        Measurable.ite (measurableSet_Ici.preimage measurable_snd)
          measurable_const measurable_const }
  let P_E : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let π : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let W : Kernel Bool Bool := Kernel.deterministic id measurable_id
  let _ : IsProbabilityMeasure P_E := PMF.toMeasure.isProbabilityMeasure _
  let _ : IsProbabilityMeasure π := PMF.toMeasure.isProbabilityMeasure _
  let _ : IsMarkovKernel W := inferInstance
  let p₀ : ℝ := (gaussianReal 0 1).real (Set.Ici 0)
  let p₁ : ℝ := (gaussianReal 1 1).real (Set.Ici 0)
  have hmean_val : ∀ (μ : ℝ) (v : NNReal),
      ∫ o, (if 0 ≤ o then (1 : ℝ) else 0) ∂(gaussianReal μ v) =
        (gaussianReal μ v).real (Set.Ici 0) := fun μ v ↦ by
    have hind : (fun o : ℝ ↦ if 0 ≤ o then (1 : ℝ) else 0) =
        (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext o; simp [Set.indicator, Set.mem_Ici]
    rw [hind, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]
  have hmean : ∀ e a : Bool, M.meanReward e a = if a = e then p₁ else p₀ := fun e a ↦ by
    rw [MeasBanditRewardModel.meanReward_def]
    change ∫ o, (if 0 ≤ o then (1 : ℝ) else 0) ∂gaussianReal (if a = e then 1 else 0) 1 = _
    rw [hmean_val]; split_ifs <;> rfl
  have hp₀_lt_p₁ : p₀ < p₁ := gaussian_prob_Ici_zero_lt_one
  have hp_real : ∀ b : Bool, P_E.real {b} = 2⁻¹ := fun b ↦ by
    rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      toReal_uniformFintype_bool]
  have hπ_real : ∀ b : Bool, π.real {b} = 2⁻¹ := hp_real
  let diag : Bool → Bool × Bool := fun e ↦ (e, e)
  have hdiag : Measurable diag := Measurable.of_discrete
  have hcp_eq : P_E.compProd W = P_E.map diag := by
    refine Measure.ext fun s hs ↦ ?_
    classical
    rw [Measure.compProd_apply hs, Measure.map_apply hdiag hs,
      ← lintegral_indicator_one (hdiag hs), lintegral_fintype, lintegral_fintype]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    congr 1
    change Kernel.deterministic id measurable_id e (Prod.mk e ⁻¹' s) = _
    rw [Kernel.deterministic_apply' measurable_id _ (measurable_prodMk_left hs),
      Set.indicator_apply, Set.indicator_apply]
    simp only [Set.mem_preimage, id_eq, Pi.one_apply, diag]
  have hR' : ∀ a : Bool, ∀ o : ℝ, M.obsReward a o ∈ Set.Icc (0 : ℝ) 1 := fun a o ↦ by
    dsimp [M]; split_ifs <;> simp
  have hcomp_snd : (P_E.compProd W).snd = P_E := by
    rw [hcp_eq, Measure.snd, Measure.map_map measurable_snd hdiag]
    have hcomp_id : Prod.snd ∘ diag = id := rfl
    rw [hcomp_id, Measure.map_id]
  have huncond : ∀ a : Bool, measBlaidsUncondMeanReward M P_E a = (p₁ + p₀) / 2 := fun a ↦ by
    rw [measBlaidsUncondMeanReward_def, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [smul_eq_mul, hp_real, hmean]
    cases a <;> simp <;> ring
  have hcond : ∀ a_tar a : Bool, measBlaidsCondMeanReward M P_E W a_tar a =
      if a = a_tar then p₁ else p₀ := fun a_tar a ↦ by
    rw [measBlaidsCondMeanReward_def, hcomp_snd, hp_real a_tar]
    simp only [inv_eq_zero, OfNat.ofNat_ne_zero, ↓reduceIte, hcp_eq]
    rw [Measure.restrict_map hdiag ((MeasurableSet.univ).prod (measurableSet_singleton a_tar)),
      integral_map hdiag.aemeasurable AEStronglyMeasurable.of_discrete]
    have hpre : diag ⁻¹' (Set.univ ×ˢ {a_tar}) = {a_tar} := by
      ext e; simp [diag]
    rw [hpre, ← integral_indicator (measurableSet_singleton a_tar),
      integral_fintype Integrable.of_finite, Fintype.sum_bool]
    cases a_tar <;> cases a <;> simp [diag, hp_real, hmean] <;> field_simp
  have hvar : 0 < ∑ a : Bool, π.real {a} * measBlaidsRewardVariance M P_E W a := by
    simp only [Fintype.sum_bool, hπ_real, measBlaidsRewardVariance_def, hcomp_snd, hp_real, hcond,
      huncond]
    norm_num
    have hd : p₁ - p₀ ≠ 0 := sub_ne_zero.mpr hp₀_lt_p₁.ne'
    have hsq : 0 < (p₁ - p₀) ^ 2 := sq_pos_of_ne_zero hd
    nlinarith
  have hgain : 0 < measBlaidsInfoGain M P_E W π :=
    lt_of_lt_of_le (by positivity)
      (two_mul_measBlaidsRewardVariance_le_measBlaidsInfoGain M P_E W π hR')
  have hreg : 0 < measBlaidsExpectedRegret M P_E W π := by
    rw [measBlaidsExpectedRegret_def, Fintype.sum_bool]
    have hact : ∀ a : Bool, measBlaidsActionRegret M P_E W a = 2⁻¹ * (p₁ - p₀) := fun a ↦ by
      rw [measBlaidsActionRegret_def, hcp_eq,
        integral_map hdiag.aemeasurable AEStronglyMeasurable.of_discrete,
        integral_fintype Integrable.of_finite, Fintype.sum_bool]
      simp only [smul_eq_mul, hp_real, diag, hmean]
      cases a <;> simp
    rw [hact true, hact false, hπ_real true, hπ_real false]
    linarith
  refine ⟨M, P_E, π, W, inferInstance, inferInstance, inferInstance, hR', hvar, hgain, ?_,
    measBlaidsInfoRatio_le_half_measVarianceBlaidsRatio M P_E W π hR' hvar,
    measBlaidsInfoRatio_le_measVarianceBlaidsRatio M P_E W π hR' hvar⟩
  rw [measBlaidsInfoRatio_def]
  exact div_pos (sq_pos_of_pos hreg) hgain

/-- Non-vacuous continuous-observation (`O = ℝ`) `MeasSeqDecisionEnv` witness: uniform random
play in a Gaussian bandit incurs strictly positive value shortfall and squared-advantage
`measRlPolicyDistortion`, while `measOptimalClassValue` attains `measOptimalValueFrom`. -/
theorem exists_gaussian_measSeqDecisionEnv_witness :
    ∃ (env : MeasSeqDecisionEnv Bool ℝ) (π : MeasAgentPolicy Bool ℝ),
      measExpectedReturn env 2 π < measOptimalValueFrom env 2 0 Fin.elim0 ∧
      measOptimalClassValue env 2 Set.univ = measOptimalValueFrom env 2 0 Fin.elim0 ∧
      0 < measRlPolicyDistortion env 2 0 Fin.elim0 π ∧
      measRlPolicyDistortion env 2 0 Fin.elim0 π =
        measExpectedAdvantageSum env π 2 0 Fin.elim0 ^ 2 := by
  let ν : Kernel Bool ℝ :=
    ⟨fun a ↦ gaussianReal (if a then 1 else 0) 1, Measurable.of_discrete⟩
  let _ : IsMarkovKernel ν :=
    ⟨fun _ ↦ by change IsProbabilityMeasure (gaussianReal _ _); infer_instance⟩
  let r : Bool → ℝ → ℝ := fun _ o ↦ if 0 ≤ o then 1 else 0
  have hr : Measurable (Function.uncurry r) :=
    Measurable.ite (measurableSet_Ici.preimage measurable_snd) measurable_const measurable_const
  let env : MeasSeqDecisionEnv Bool ℝ := MeasSeqDecisionEnv.ofBandit ν r hr
  let μ : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let _ : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  let π : MeasAgentPolicy Bool ℝ := ⟨fun _ ↦ Kernel.const _ μ, fun _ ↦ inferInstance⟩
  have hB_r : ∀ a o, |r a o| ≤ (1 : ℝ) := fun _ o ↦ by
    dsimp [r]; split_ifs <;> norm_num
  have hB : ∀ t h a o, |env.reward t h a o| ≤ (1 : ℝ) := fun _ _ a o ↦ by
    rw [MeasSeqDecisionEnv.reward_ofBandit]; exact hB_r a o
  let p₀ : ℝ := (gaussianReal 0 1).real (Set.Ici 0)
  let p₁ : ℝ := (gaussianReal 1 1).real (Set.Ici 0)
  have hp₀_lt_p₁ : p₀ < p₁ := gaussian_prob_Ici_zero_lt_one
  have hr_int : ∀ a : Bool, ∫ o, r a o ∂(ν a) = if a then p₁ else p₀ := fun a ↦ by
    have hind : (fun o : ℝ ↦ if 0 ≤ o then (1 : ℝ) else 0) =
        (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext o; simp [Set.indicator, Set.mem_Ici]
    have hval : ∀ μr : ℝ, ∫ o, r a o ∂(gaussianReal μr 1) = (gaussianReal μr 1).real (Set.Ici 0) :=
      fun μr ↦ by
        change ∫ o, (if 0 ≤ o then (1 : ℝ) else 0) ∂(gaussianReal μr 1) = _
        rw [hind, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]
    cases a <;> exact hval _
  have hμ_real : ∀ b : Bool, μ.real {b} = 2⁻¹ := fun b ↦ by
    rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      toReal_uniformFintype_bool]
  have hret : measExpectedReturn env 2 π = p₁ + p₀ := by
    rw [measExpectedReturn_ofBandit_const ν r hr hB_r μ 2,
      integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [smul_eq_mul, hμ_real, hr_int, ↓reduceIte, Bool.false_eq_true]
    ring
  have hopt_val : measOptimalValueFrom env 2 0 Fin.elim0 = 2 * p₁ := by
    rw [measOptimalValueFrom_ofBandit ν r hr hB_r 2]
    have hsup : ⨆ a : Bool, ∫ o, r a o ∂(ν a) = p₁ := by
      refine le_antisymm (ciSup_le fun a ↦ by rw [hr_int]; cases a <;> simp [hp₀_lt_p₁.le]) ?_
      have h1 := le_ciSup
        (Set.Finite.bddAbove (Set.finite_range (fun a : Bool ↦ ∫ o, r a o ∂(ν a)))) true
      rw [hr_int true] at h1
      exact h1
    rw [hsup]; norm_num
  have hopt_meas := measurable_measOptimalValueFrom_of_countable env hB
  refine ⟨env, π, ?_,
    measOptimalClassValue_univ_eq_measOptimalValueFrom_of_countable env 2 hB, ?_,
    measRlPolicyDistortion_eq_sq_expectedAdvantageSum env π hB hopt_meas 2 0 Fin.elim0⟩
  · linarith
  · rw [measRlPolicyDistortion_def, ← measExpectedReturn_def, hret, hopt_val]
    exact sq_pos_of_ne_zero (by linarith)

end SatisficingComparisonAndWitness

end Papers.arxiv_2110_13973

end

end
