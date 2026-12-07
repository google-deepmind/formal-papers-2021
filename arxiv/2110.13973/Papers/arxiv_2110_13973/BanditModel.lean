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

public import Papers.arxiv_2110_13973.SequentialDecision
public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.Kernel.Integral
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Multi-Armed Bandit Learning Targets, BLAIDS, and Variance-BLAIDS Carriers

Multi-armed bandit reward models, squared-regret target-action distortion, $\varepsilon$-satisficing
target actions, and exact and sample-based Blahut–Arimoto Information-Directed Sampling (BLAIDS)
and Information-Directed Sampling (IDS) quantities—both in discrete finite-alphabet form and on
arbitrary measurable environment and observation spaces `(Θ, O)` (covering continuous observation
models)—for `arXiv:2110.13973v1` (*The Value of Information When Deciding What to Learn*, Dilip
Arumugam and Benjamin Van Roy), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_13973.BanditRewardModel`,
  `Papers.arxiv_2110_13973.BanditRewardModel.toSeqDecisionEnv`,
  `Papers.arxiv_2110_13973.BanditRewardModel.meanReward`,
  `Papers.arxiv_2110_13973.BanditRewardModel.optimalMeanReward`,
  `Papers.arxiv_2110_13973.BanditRewardModel.targetActionDistortion`,
  `Papers.arxiv_2110_13973.BanditRewardModel.satisficingTargetAction`.
- `Papers.arxiv_2110_13973.blaidsActionRegret`,
  `Papers.arxiv_2110_13973.blaidsExpectedRegret`,
  `Papers.arxiv_2110_13973.blaidsTargetObsJointPMF`,
  `Papers.arxiv_2110_13973.blaidsInfoGain`,
  `Papers.arxiv_2110_13973.blaidsInfoRatio`, `Papers.arxiv_2110_13973.idsInfoRatio`.
- `Papers.arxiv_2110_13973.blaidsCondMeanReward`,
  `Papers.arxiv_2110_13973.blaidsUncondMeanReward`,
  `Papers.arxiv_2110_13973.blaidsRewardVariance`,
  `Papers.arxiv_2110_13973.varianceBlaidsRatio`,
  `Papers.arxiv_2110_13973.sampleInducedMarginal`,
  `Papers.arxiv_2110_13973.sampleRewardVarianceBlaids`,
  `Papers.arxiv_2110_13973.optSampleSet`,
  `Papers.arxiv_2110_13973.sampleRewardVarianceIds`.
- General measurable environment and observation spaces (`[MeasurableSpace Θ]`,
  `[MeasurableSpace O]`): `Papers.arxiv_2110_13973.MeasBanditRewardModel`,
  `Papers.arxiv_2110_13973.measBlaidsActionRegret`,
  `Papers.arxiv_2110_13973.measBlaidsExpectedRegret`,
  `Papers.arxiv_2110_13973.measBlaidsTargetObsJoint`,
  `Papers.arxiv_2110_13973.measBlaidsInfoGain`,
  `Papers.arxiv_2110_13973.measBlaidsInfoRatio`, `Papers.arxiv_2110_13973.measIdsInfoRatio`,
  `Papers.arxiv_2110_13973.measBlaidsCondMeanReward`,
  `Papers.arxiv_2110_13973.measBlaidsUncondMeanReward`,
  `Papers.arxiv_2110_13973.measBlaidsRewardVariance`,
  `Papers.arxiv_2110_13973.measVarianceBlaidsRatio`,
  `Papers.arxiv_2110_13973.two_mul_sq_integral_sub_le_klDiv`,
  `Papers.arxiv_2110_13973.measActionObsJoint`,
  `Papers.arxiv_2110_13973.measActionObsMutualInfo`.

## Source correspondence

In `neurips_arxiv.tex` (`arXiv:2110.13973v1`):
- Section 3.2 (lines 278–293): `BanditRewardModel` / `MeasBanditRewardModel`,
  `blaidsActionRegret` / `measBlaidsActionRegret`,
  `blaidsExpectedRegret` / `measBlaidsExpectedRegret`,
  `blaidsTargetObsJointPMF` / `measBlaidsTargetObsJoint`,
  `blaidsInfoGain` / `measBlaidsInfoGain`, `blaidsInfoRatio` / `measBlaidsInfoRatio`,
  `idsInfoRatio` / `measIdsInfoRatio`, `blaidsCondMeanReward` / `measBlaidsCondMeanReward`,
  `blaidsUncondMeanReward` / `measBlaidsUncondMeanReward`,
  `blaidsRewardVariance` / `measBlaidsRewardVariance`,
  `varianceBlaidsRatio` / `measVarianceBlaidsRatio`, `sampleInducedMarginal`,
  `sampleRewardVarianceBlaids`, `optSampleSet`, `sampleRewardVarianceIds`.
- Appendix D (lines 546–552): `BanditRewardModel.satisficingTargetAction`,
  `BanditRewardModel.targetActionDistortion_satisficingTargetAction_le`,
  `MeasBanditRewardModel.satisficingTargetAction`,
  `MeasBanditRewardModel.targetActionDistortion_satisficingTargetAction_le`.

## Formalization Notes

`MeasBanditRewardModel` and its BLAIDS quantities support arbitrary measurable environment and
observation spaces `(Θ, O)` (including continuous observation models); the discrete `PMF`
specializations (`BanditRewardModel`) are preserved alongside bridge conversions.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2110_13973

section BanditModel

/-- Parametric multi-armed bandit reward model associating each environment realization `e : Θ`
and action `a : A` with an observation law `obsDist e a : PMF O` and reward `obsReward a o`. -/
@[ext]
structure BanditRewardModel (Θ A O : Type*) where
  /-- Environment-conditioned next-observation distribution for each arm. -/
  obsDist : Θ → A → PMF O
  /-- Reward function mapping action and observation to a real payoff. -/
  obsReward : A → O → ℝ

/-- Embed an environment realization `e : Θ` of a `BanditRewardModel` as a stationary
`SeqDecisionEnv`. -/
def BanditRewardModel.toSeqDecisionEnv {Θ A O : Type*} (M : BanditRewardModel Θ A O) (e : Θ) :
    SeqDecisionEnv A O :=
  SeqDecisionEnv.ofBandit (M.obsDist e) M.obsReward

lemma BanditRewardModel.toSeqDecisionEnv_def {Θ A O : Type*} (M : BanditRewardModel Θ A O)
    (e : Θ) :
    M.toSeqDecisionEnv e = SeqDecisionEnv.ofBandit (M.obsDist e) M.obsReward := by rfl

@[simp, grind =]
theorem BanditRewardModel.obsKernel_toSeqDecisionEnv {Θ A O : Type*}
    (M : BanditRewardModel Θ A O) (e : Θ) (t : ℕ) (h : ActionObsHistory A O t) (a : A) :
    (M.toSeqDecisionEnv e).obsKernel t h a = M.obsDist e a := by
  rw [BanditRewardModel.toSeqDecisionEnv_def M e, SeqDecisionEnv.obsKernel_ofBandit]

@[simp, grind =]
theorem BanditRewardModel.reward_toSeqDecisionEnv {Θ A O : Type*}
    (M : BanditRewardModel Θ A O) (e : Θ) (t : ℕ) (h : ActionObsHistory A O t) (a : A) (o : O) :
    (M.toSeqDecisionEnv e).reward t h a o = M.obsReward a o := by
  rw [BanditRewardModel.toSeqDecisionEnv_def M e, SeqDecisionEnv.reward_ofBandit]

/-- The sequential environment induced by a `BanditRewardModel` is a bandit environment. -/
theorem BanditRewardModel.isBandit_toSeqDecisionEnv {Θ A O : Type*}
    (M : BanditRewardModel Θ A O) (e : Θ) :
    (M.toSeqDecisionEnv e).IsBandit := by
  exact SeqDecisionEnv.isBandit_ofBandit (M.obsDist e) M.obsReward

/-- Mean arm reward $\overline{R}_e(a) = \sum_{o \in \mathcal{O}} \mathbb{P}(O = o \mid e, a)
\, r(a, o)$ in environment `e`. -/
def BanditRewardModel.meanReward {Θ A O : Type*} [Fintype O] (M : BanditRewardModel Θ A O)
    (e : Θ) (a : A) : ℝ :=
  ∑ o : O, (M.obsDist e a o).toReal * M.obsReward a o

lemma BanditRewardModel.meanReward_def {Θ A O : Type*} [Fintype O] (M : BanditRewardModel Θ A O)
    (e : Θ) (a : A) :
    M.meanReward e a = ∑ o : O, (M.obsDist e a o).toReal * M.obsReward a o := by rfl

/-- Optimal mean arm reward $\overline{R}^\star_e = \max_{a \in \mathcal{A}} \overline{R}_e(a)$
in environment `e`. -/
def BanditRewardModel.optimalMeanReward {Θ A O : Type*} [Fintype A] [Nonempty A] [Fintype O]
    (M : BanditRewardModel Θ A O) (e : Θ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (M.meanReward e)

lemma BanditRewardModel.optimalMeanReward_def {Θ A O : Type*} [Fintype A] [Nonempty A]
    [Fintype O] (M : BanditRewardModel Θ A O) (e : Θ) :
    M.optimalMeanReward e = Finset.univ.sup' Finset.univ_nonempty (M.meanReward e) := by rfl

/-- Every arm's mean reward is at most `optimalMeanReward`. -/
theorem BanditRewardModel.meanReward_le_optimalMeanReward {Θ A O : Type*} [Fintype A]
    [Nonempty A] [Fintype O] (M : BanditRewardModel Θ A O) (e : Θ) (a : A) :
    M.meanReward e a ≤ M.optimalMeanReward e := by
  exact Finset.le_sup' (M.meanReward e) (Finset.mem_univ a)

/-- Over a finite nonempty arm set, some arm achieves `optimalMeanReward`. -/
theorem BanditRewardModel.exists_meanReward_eq_optimalMeanReward {Θ A O : Type*} [Fintype A]
    [Nonempty A] [Fintype O] (M : BanditRewardModel Θ A O) (e : Θ) :
    ∃ a : A, M.meanReward e a = M.optimalMeanReward e := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (M.meanReward e)
  exact ⟨a, ha.symm⟩

/-- Squared-regret target-action distortion $d(e, a) = (\overline{R}^\star_e -
\overline{R}_e(a))^2$ for multi-armed bandits. -/
def BanditRewardModel.targetActionDistortion {Θ A O : Type*} [Fintype A] [Nonempty A]
    [Fintype O] (M : BanditRewardModel Θ A O) (e : Θ) (a : A) : ℝ :=
  (M.optimalMeanReward e - M.meanReward e a) ^ 2

lemma BanditRewardModel.targetActionDistortion_def {Θ A O : Type*} [Fintype A] [Nonempty A]
    [Fintype O] (M : BanditRewardModel Θ A O) (e : Θ) (a : A) :
    M.targetActionDistortion e a = (M.optimalMeanReward e - M.meanReward e a) ^ 2 := by rfl

/-- Target-action distortion is always nonnegative. -/
theorem BanditRewardModel.targetActionDistortion_nonneg {Θ A O : Type*} [Fintype A] [Nonempty A]
    [Fintype O] (M : BanditRewardModel Θ A O) (e : Θ) (a : A) :
    0 ≤ M.targetActionDistortion e a := by
  exact sq_nonneg (M.optimalMeanReward e - M.meanReward e a)

/-- Target-action distortion vanishes if and only if arm `a` achieves `optimalMeanReward`. -/
theorem BanditRewardModel.targetActionDistortion_eq_zero_iff {Θ A O : Type*} [Fintype A]
    [Nonempty A] [Fintype O] (M : BanditRewardModel Θ A O) (e : Θ) (a : A) :
    M.targetActionDistortion e a = 0 ↔ M.meanReward e a = M.optimalMeanReward e := by
  rw [BanditRewardModel.targetActionDistortion_def M e a, sq_eq_zero_iff, sub_eq_zero, eq_comm]

/-- At least one arm achieves mean reward within `ε` of `optimalMeanReward` when `0 ≤ ε`. -/
theorem BanditRewardModel.satisficingFilter_nonempty {Θ A O : Type*} [Fintype A] [Nonempty A]
    [Fintype O] (M : BanditRewardModel Θ A O) {ε : ℝ} (hε : 0 ≤ ε) (e : Θ) :
    (@Finset.filter A (fun a ↦ M.optimalMeanReward e - ε ≤ M.meanReward e a)
      (Classical.decPred _) Finset.univ).Nonempty := by
  obtain ⟨a, ha⟩ := M.exists_meanReward_eq_optimalMeanReward e
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, by linarith⟩⟩

/-- Hand-crafted satisficing target action $\chi = \min\{a \in \mathcal{A} \mid
\overline{R}_e(a) \ge \overline{R}^\star_e - \varepsilon\}$ with respect to a linear order on
arms. -/
def BanditRewardModel.satisficingTargetAction {Θ A O : Type*} [Fintype A] [Nonempty A]
    [LinearOrder A] [Fintype O] (M : BanditRewardModel Θ A O) {ε : ℝ} (hε : 0 ≤ ε) (e : Θ) :
    A :=
  (@Finset.filter A (fun a ↦ M.optimalMeanReward e - ε ≤ M.meanReward e a)
    (Classical.decPred _) Finset.univ).min' (M.satisficingFilter_nonempty hε e)

lemma BanditRewardModel.satisficingTargetAction_def {Θ A O : Type*} [Fintype A] [Nonempty A]
    [LinearOrder A] [Fintype O] (M : BanditRewardModel Θ A O) {ε : ℝ} (hε : 0 ≤ ε) (e : Θ) :
    M.satisficingTargetAction hε e =
      (@Finset.filter A (fun a ↦ M.optimalMeanReward e - ε ≤ M.meanReward e a)
        (Classical.decPred _) Finset.univ).min' (M.satisficingFilter_nonempty hε e) := by rfl

/-- The satisficing target action achieves mean reward within `ε` of `optimalMeanReward`. -/
theorem BanditRewardModel.optimalMeanReward_sub_le_meanReward_satisficingTargetAction
    {Θ A O : Type*} [Fintype A] [Nonempty A] [LinearOrder A] [Fintype O]
    (M : BanditRewardModel Θ A O) {ε : ℝ} (hε : 0 ≤ ε) (e : Θ) :
    M.optimalMeanReward e - ε ≤ M.meanReward e (M.satisficingTargetAction hε e) := by
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (M.satisficingFilter_nonempty hε e))).2

/-- The satisficing target action is the least arm in the linear order achieving mean reward at
least `M.optimalMeanReward e - ε`. -/
theorem BanditRewardModel.satisficingTargetAction_le_of_ge {Θ A O : Type*} [Fintype A]
    [Nonempty A] [LinearOrder A] [Fintype O] (M : BanditRewardModel Θ A O) {ε : ℝ} (hε : 0 ≤ ε)
    (e : Θ) {a : A} (ha : M.optimalMeanReward e - ε ≤ M.meanReward e a) :
    M.satisficingTargetAction hε e ≤ a := by
  exact Finset.min'_le _ a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)

/-- Order characterization of `BanditRewardModel.satisficingTargetAction`. -/
theorem BanditRewardModel.satisficingTargetAction_eq_iff {Θ A O : Type*} [Fintype A]
    [Nonempty A] [LinearOrder A] [Fintype O] (M : BanditRewardModel Θ A O) {ε : ℝ} (hε : 0 ≤ ε)
    (e : Θ) (a : A) :
    M.satisficingTargetAction hε e = a ↔
      M.optimalMeanReward e - ε ≤ M.meanReward e a ∧
        ∀ b : A, M.optimalMeanReward e - ε ≤ M.meanReward e b → a ≤ b := by
  constructor
  · rintro rfl
    exact ⟨M.optimalMeanReward_sub_le_meanReward_satisficingTargetAction hε e,
      fun b hb ↦ M.satisficingTargetAction_le_of_ge hε e hb⟩
  · rintro ⟨ha, hmin⟩
    exact le_antisymm (M.satisficingTargetAction_le_of_ge hε e ha)
      (hmin _ (M.optimalMeanReward_sub_le_meanReward_satisficingTargetAction hε e))

/-- Squared-regret distortion of `satisficingTargetAction` is at most `ε ^ 2`. -/
theorem BanditRewardModel.targetActionDistortion_satisficingTargetAction_le {Θ A O : Type*}
    [Fintype A] [Nonempty A] [LinearOrder A] [Fintype O] (M : BanditRewardModel Θ A O) {ε : ℝ}
    (hε : 0 ≤ ε) (e : Θ) :
    M.targetActionDistortion e (M.satisficingTargetAction hε e) ≤ ε ^ 2 := by
  rw [BanditRewardModel.targetActionDistortion_def]
  have hge := M.optimalMeanReward_sub_le_meanReward_satisficingTargetAction hε e
  have hle := M.meanReward_le_optimalMeanReward e (M.satisficingTargetAction hε e)
  nlinarith

end BanditModel

section BlaidsAndIds

/-- Expected target-action regret $\Delta_t(a) = \mathbb{E}_{\mathcal{E}, \chi}[\overline{R}(\chi)
- \overline{R}(a)]$ of arm `a` under posterior `p` and target channel `W`. -/
def blaidsActionRegret {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a : A) : ℝ :=
  ∑ e : Θ, ∑ a_tar : A,
    (p e).toReal * (W e a_tar).toReal * (M.meanReward e a_tar - M.meanReward e a)

lemma blaidsActionRegret_def {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a : A) :
    blaidsActionRegret M p W a =
      ∑ e : Θ, ∑ a_tar : A,
        (p e).toReal * (W e a_tar).toReal * (M.meanReward e a_tar - M.meanReward e a) := by rfl

/-- Policy-averaged expected target regret $\mathbb{E}_\pi[\Delta_t(A_t)]$. -/
def blaidsExpectedRegret {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) : ℝ :=
  ∑ a : A, (π a).toReal * blaidsActionRegret M p W a

lemma blaidsExpectedRegret_def {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) :
    blaidsExpectedRegret M p W π = ∑ a : A, (π a).toReal * blaidsActionRegret M p W a := by rfl

@[simp, grind =]
theorem blaidsExpectedRegret_pure {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a : A) :
    blaidsExpectedRegret M p W (PMF.pure a) = blaidsActionRegret M p W a := by
  classical
  rw [blaidsExpectedRegret_def M p W (PMF.pure a)]
  simp [PMF.pure_apply, apply_ite ENNReal.toReal]

/-- Joint probability mass function of $(\chi, (A_t, O_{t+1}))$ under posterior `p`, target
channel `W`, action distribution `π` (conditionally independent of $(\mathcal{E}, \chi)$), and
observation law `M.obsDist`. -/
def blaidsTargetObsJointPMF {Θ A O : Type*} (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) : PMF (A × (A × O)) :=
  (InformationTheory.channelJointPMF p W).bind fun ez ↦
    π.bind fun a ↦ (M.obsDist ez.1 a).map fun o ↦ (ez.2, (a, o))

lemma blaidsTargetObsJointPMF_def {Θ A O : Type*} (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) :
    blaidsTargetObsJointPMF M p W π =
      (InformationTheory.channelJointPMF p W).bind fun ez ↦
        π.bind fun a ↦ (M.obsDist ez.1 a).map fun o ↦ (ez.2, (a, o)) := by rfl

/-- First marginal of `blaidsTargetObsJointPMF` equals the induced target marginal
`InformationTheory.channelOutputPMF p W`. -/
theorem map_fst_blaidsTargetObsJointPMF {Θ A O : Type*} (M : BanditRewardModel Θ A O)
    (p : PMF Θ) (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) :
    (blaidsTargetObsJointPMF M p W π).map Prod.fst = InformationTheory.channelOutputPMF p W := by
  rw [blaidsTargetObsJointPMF_def, PMF.map_bind]
  have hinner : ∀ ez : Θ × A,
      (π.bind fun a ↦ (M.obsDist ez.1 a).map fun o ↦ (ez.2, (a, o))).map Prod.fst =
        PMF.pure ez.2 := by
    intro ez
    ext a'
    rw [PMF.map_bind]
    simp only [PMF.bind_apply, PMF.map_comp, Function.comp_def, PMF.pure_apply]
    by_cases ha' : a' = ez.2
    · subst ha'
      have h1 : ∀ a : A, ((M.obsDist ez.1 a).map fun _ ↦ ez.2) ez.2 = 1 := by
        intro a
        rw [PMF.map_apply]
        simp only [↓reduceIte]
        exact (M.obsDist ez.1 a).tsum_coe
      simp_rw [h1, mul_one]
      simp only [↓reduceIte]
      exact π.tsum_coe
    · split_ifs
      refine tsum_eq_zero_iff.mpr fun a ↦ ?_
      rw [mul_eq_zero]; right
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun _ ↦ ?_
      split_ifs
      rfl
  simp_rw [hinner]
  ext a_tar
  rw [← InformationTheory.map_snd_channelJointPMF p W, PMF.map_apply]
  simp [PMF.bind_apply, PMF.pure_apply]

@[simp, grind =]
theorem toReal_blaidsTargetObsJointPMF_apply {Θ A O : Type*} [Fintype Θ]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) (a_tar a : A) (o : O) :
    (blaidsTargetObsJointPMF M p W π (a_tar, (a, o))).toReal =
      ∑ e : Θ,
        (p e).toReal * (W e a_tar).toReal * (π a).toReal * (M.obsDist e a o).toReal := by
  have hF_zero : ∀ ez : Θ × A, ez.2 ≠ a_tar →
      (π.bind fun a₁ ↦ (M.obsDist ez.1 a₁).map fun o₁ ↦ (ez.2, (a₁, o₁)))
        (a_tar, (a, o)) = 0 := by
    intro ez hez
    rw [PMF.bind_apply]
    refine tsum_eq_zero_iff.mpr fun a₁ ↦ ?_
    rw [mul_eq_zero]; right
    rw [PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun o₁ ↦ ?_
    split_ifs with h
    · exact absurd (Prod.mk.inj h).1.symm hez
    · rfl
  have hF_eq : ∀ e : Θ,
      (π.bind fun a₁ ↦ (M.obsDist e a₁).map fun o₁ ↦ (a_tar, (a₁, o₁))) (a_tar, (a, o)) =
        π a * M.obsDist e a o := by
    intro e
    rw [PMF.bind_apply, tsum_eq_single a]
    · congr 1
      rw [PMF.map_apply, tsum_eq_single o]
      · simp
      · intro o₁ ho₁
        split_ifs with h
        · exact absurd (Prod.mk.inj (Prod.mk.inj h).2).2.symm ho₁
        · rfl
    · intro a₁ ha₁
      rw [mul_eq_zero]; right
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun o₁ ↦ ?_
      split_ifs with h
      · exact absurd (Prod.mk.inj (Prod.mk.inj h).2).1.symm ha₁
      · rfl
  have hval : blaidsTargetObsJointPMF M p W π (a_tar, (a, o)) =
      ∑ e : Θ, p e * W e a_tar * (π a * M.obsDist e a o) := by
    rw [blaidsTargetObsJointPMF_def, InformationTheory.channelJointPMF_def,
      PMF.bind_bind, PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [mul_assoc]
    congr 1
    rw [PMF.bind_apply, tsum_eq_single (e, a_tar)]
    · rw [hF_eq e]
      congr 1
      rw [PMF.map_apply, tsum_eq_single a_tar]
      · simp
      · intro a' ha'
        split_ifs with h
        · exact absurd (Prod.mk.inj h).2.symm ha'
        · rfl
    · intro ez hez
      by_cases h2 : ez.2 = a_tar
      · rw [mul_eq_zero]; left
        rw [PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun a' ↦ ?_
        split_ifs with h
        · exact absurd (Prod.ext (Prod.mk.inj h).1 h2) hez
        · rfl
      · rw [hF_zero ez h2, mul_zero]
  rw [hval, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [ENNReal.toReal_mul, mul_assoc]
  · intro e _
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (p.apply_ne_top e) ((W e).apply_ne_top a_tar))
      (ENNReal.mul_ne_top (π.apply_ne_top a) ((M.obsDist e a).apply_ne_top o))

/-- Expected information gain $\mathbb{I}(\chi; A_t, O_{t+1} \mid H_t)$ (in nats) under
posterior `p`, target channel `W`, and action distribution `π`. -/
def blaidsInfoGain {Θ A O : Type*} [MeasurableSpace A] [MeasurableSpace O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) : ℝ :=
  (InformationTheory.mutualInfo (blaidsTargetObsJointPMF M p W π).toMeasure).toReal

lemma blaidsInfoGain_def {Θ A O : Type*} [MeasurableSpace A] [MeasurableSpace O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) :
    blaidsInfoGain M p W π =
      (InformationTheory.mutualInfo (blaidsTargetObsJointPMF M p W π).toMeasure).toReal := by rfl

/-- Information gain `blaidsInfoGain` is always nonnegative. -/
theorem blaidsInfoGain_nonneg {Θ A O : Type*} [MeasurableSpace A] [MeasurableSpace O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) :
    0 ≤ blaidsInfoGain M p W π := by
  rw [blaidsInfoGain_def M p W π]
  exact ENNReal.toReal_nonneg

/-- Blahut–Arimoto Information-Directed Sampling ratio
$\Psi_t(\pi) = \mathbb{E}_\pi[\Delta_t(A_t)]^2 / \mathbb{I}(\chi; A_t, O_{t+1} \mid H_t)$. -/
def blaidsInfoRatio {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O] [MeasurableSpace A]
    [MeasurableSpace O] (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) : ℝ :=
  blaidsExpectedRegret M p W π ^ 2 / blaidsInfoGain M p W π

lemma blaidsInfoRatio_def {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O] [MeasurableSpace A]
    [MeasurableSpace O] (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) :
    blaidsInfoRatio M p W π =
      blaidsExpectedRegret M p W π ^ 2 / blaidsInfoGain M p W π := by rfl

/-- Standard Information-Directed Sampling ratio with deterministic optimal-action selector
`aStar : Θ → A`, realized as `blaidsInfoRatio` for the pure channel
`fun e ↦ PMF.pure (aStar e)`. -/
def idsInfoRatio {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O] [MeasurableSpace A]
    [MeasurableSpace O] (M : BanditRewardModel Θ A O) (p : PMF Θ) (aStar : Θ → A)
    (π : PMF A) : ℝ :=
  blaidsInfoRatio M p (fun e ↦ PMF.pure (aStar e)) π

lemma idsInfoRatio_def {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O] [MeasurableSpace A]
    [MeasurableSpace O] (M : BanditRewardModel Θ A O) (p : PMF Θ) (aStar : Θ → A)
    (π : PMF A) :
    idsInfoRatio M p aStar π = blaidsInfoRatio M p (fun e ↦ PMF.pure (aStar e)) π := by rfl

/-- Target-conditioned mean reward $\mathbb{E}[\overline{R}(a) \mid \chi = \tilde{a}, H_t]$
under posterior `p` and target channel `W` (`0` outside the support of the induced target
marginal). -/
def blaidsCondMeanReward {Θ A O : Type*} [Fintype Θ] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a_tar a : A) : ℝ :=
  if (InformationTheory.channelOutputPMF p W a_tar).toReal = 0 then 0
  else (∑ e : Θ, (p e).toReal * (W e a_tar).toReal * M.meanReward e a) /
    (InformationTheory.channelOutputPMF p W a_tar).toReal

lemma blaidsCondMeanReward_def {Θ A O : Type*} [Fintype Θ] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a_tar a : A) :
    blaidsCondMeanReward M p W a_tar a =
      if (InformationTheory.channelOutputPMF p W a_tar).toReal = 0 then 0
      else (∑ e : Θ, (p e).toReal * (W e a_tar).toReal * M.meanReward e a) /
        (InformationTheory.channelOutputPMF p W a_tar).toReal := by rfl

/-- Multiplying `blaidsCondMeanReward` by the target marginal probability recovers the joint
environment-weighted reward sum unconditionally. -/
theorem mul_blaidsCondMeanReward {Θ A O : Type*} [Fintype Θ] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a_tar a : A) :
    (InformationTheory.channelOutputPMF p W a_tar).toReal * blaidsCondMeanReward M p W a_tar a =
      ∑ e : Θ, (p e).toReal * (W e a_tar).toReal * M.meanReward e a := by
  rw [blaidsCondMeanReward_def M p W a_tar a]
  split_ifs with h0
  · rw [mul_zero]
    have hsum : ∑ e : Θ, (p e).toReal * (W e a_tar).toReal = 0 := by
      have h1 : (InformationTheory.channelOutputPMF p W a_tar).toReal =
          ∑ e : Θ, (p e).toReal * (W e a_tar).toReal := by
        rw [InformationTheory.channelOutputPMF_apply_fintype, ENNReal.toReal_sum]
        · simp [ENNReal.toReal_mul]
        · intro e _
          exact ENNReal.mul_ne_top (p.apply_ne_top e) ((W e).apply_ne_top a_tar)
      exact h1.symm.trans h0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hsum
    symm
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [hall e he, zero_mul]
  · exact mul_div_cancel₀ _ h0

/-- Posterior mean reward $\mathbb{E}[\overline{R}(a) \mid H_t]$ of arm `a`. -/
def blaidsUncondMeanReward {Θ A O : Type*} [Fintype Θ] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ) (a : A) : ℝ :=
  ∑ e : Θ, (p e).toReal * M.meanReward e a

lemma blaidsUncondMeanReward_def {Θ A O : Type*} [Fintype Θ] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ) (a : A) :
    blaidsUncondMeanReward M p a = ∑ e : Θ, (p e).toReal * M.meanReward e a := by rfl

/-- Variance $v_t(a) = \mathbb{V}[\mathbb{E}[\overline{R}(a) \mid \chi, H_t] \mid H_t]$ of the
target-conditioned mean reward of arm `a`. -/
def blaidsRewardVariance {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a : A) : ℝ :=
  ∑ a_tar : A, (InformationTheory.channelOutputPMF p W a_tar).toReal *
    (blaidsCondMeanReward M p W a_tar a - blaidsUncondMeanReward M p a) ^ 2

lemma blaidsRewardVariance_def {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a : A) :
    blaidsRewardVariance M p W a =
      ∑ a_tar : A, (InformationTheory.channelOutputPMF p W a_tar).toReal *
        (blaidsCondMeanReward M p W a_tar a - blaidsUncondMeanReward M p a) ^ 2 := by rfl

/-- Target-conditioned mean reward variance `blaidsRewardVariance` is always nonnegative. -/
theorem blaidsRewardVariance_nonneg {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (a : A) :
    0 ≤ blaidsRewardVariance M p W a := by
  rw [blaidsRewardVariance_def M p W a]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Variance-BLAIDS surrogate information ratio
$\mathbb{E}_\pi[\Delta_t(A_t)]^2 / \mathbb{E}_\pi[v_t(A_t)]$. -/
def varianceBlaidsRatio {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) : ℝ :=
  blaidsExpectedRegret M p W π ^ 2 / ∑ a : A, (π a).toReal * blaidsRewardVariance M p W a

lemma varianceBlaidsRatio_def {Θ A O : Type*} [Fintype Θ] [Fintype A] [Fintype O]
    (M : BanditRewardModel Θ A O) (p : PMF Θ)
    (W : InformationTheory.DiscreteChannel Θ A) (π : PMF A) :
    varianceBlaidsRatio M p W π =
      blaidsExpectedRegret M p W π ^ 2 /
        ∑ a : A, (π a).toReal * blaidsRewardVariance M p W a := by rfl

/-- Sample-induced marginal target weight $q(\tilde{a}) = \frac{1}{z} \sum_{i=1}^z
p(\tilde{a} \mid e_i)$ across `z` posterior samples. -/
def sampleInducedMarginal {A : Type*} {z : ℕ} (W_sample : Fin z → PMF A) (a_tar : A) : ℝ :=
  (z : ℝ)⁻¹ * ∑ i : Fin z, (W_sample i a_tar).toReal

lemma sampleInducedMarginal_def {A : Type*} {z : ℕ} (W_sample : Fin z → PMF A) (a_tar : A) :
    sampleInducedMarginal W_sample a_tar =
      (z : ℝ)⁻¹ * ∑ i : Fin z, (W_sample i a_tar).toReal := by rfl

/-- Sample-induced target marginal weights are nonnegative. -/
theorem sampleInducedMarginal_nonneg {A : Type*} {z : ℕ} (W_sample : Fin z → PMF A)
    (a_tar : A) :
    0 ≤ sampleInducedMarginal W_sample a_tar := by
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

/-- Over a finite arm set and positive sample count `0 < z`, `sampleInducedMarginal` sums to
`1`. -/
theorem sum_sampleInducedMarginal {A : Type*} [Fintype A] {z : ℕ} (hz : 0 < z)
    (W_sample : Fin z → PMF A) :
    ∑ a_tar : A, sampleInducedMarginal W_sample a_tar = 1 := by
  simp_rw [sampleInducedMarginal_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ i : Fin z, ∑ a_tar : A, (W_sample i a_tar).toReal = 1 := by
    intro i
    have htsum := (W_sample i).tsum_coe
    rw [tsum_fintype] at htsum
    rw [← ENNReal.toReal_sum (fun a _ ↦ (W_sample i).apply_ne_top a), htsum, ENNReal.toReal_one]
  simp [h1, Nat.cast_ne_zero.mpr hz.ne']

/-- Sample-based variance-BLAIDS reward variance estimator across `z` posterior environment
samples `eSample` with per-sample target channels `W_sample`. -/
def sampleRewardVarianceBlaids {Θ A O : Type*} [Fintype A] [Fintype O] {z : ℕ}
    (M : BanditRewardModel Θ A O) (eSample : Fin z → Θ) (W_sample : Fin z → PMF A) (a : A) :
    ℝ :=
  ∑ a_tar : A, sampleInducedMarginal W_sample a_tar *
    ((z : ℝ)⁻¹ * (∑ i : Fin z,
        (W_sample i a_tar).toReal / sampleInducedMarginal W_sample a_tar *
          M.meanReward (eSample i) a) -
      (z : ℝ)⁻¹ * ∑ i : Fin z, M.meanReward (eSample i) a) ^ 2

lemma sampleRewardVarianceBlaids_def {Θ A O : Type*} [Fintype A] [Fintype O] {z : ℕ}
    (M : BanditRewardModel Θ A O) (eSample : Fin z → Θ) (W_sample : Fin z → PMF A) (a : A) :
    sampleRewardVarianceBlaids M eSample W_sample a =
      ∑ a_tar : A, sampleInducedMarginal W_sample a_tar *
        ((z : ℝ)⁻¹ * (∑ i : Fin z,
            (W_sample i a_tar).toReal / sampleInducedMarginal W_sample a_tar *
              M.meanReward (eSample i) a) -
          (z : ℝ)⁻¹ * ∑ i : Fin z, M.meanReward (eSample i) a) ^ 2 := by rfl

/-- Sample-based variance-BLAIDS reward variance is always nonnegative. -/
theorem sampleRewardVarianceBlaids_nonneg {Θ A O : Type*} [Fintype A] [Fintype O] {z : ℕ}
    (M : BanditRewardModel Θ A O) (eSample : Fin z → Θ) (W_sample : Fin z → PMF A) (a : A) :
    0 ≤ sampleRewardVarianceBlaids M eSample W_sample a := by
  rw [sampleRewardVarianceBlaids_def M eSample W_sample a]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sampleInducedMarginal_nonneg _ _) (sq_nonneg _)

/-- Partition cell $\mathcal{E}^\star_{\tilde{a}} = \{i \in \{0, \dots, z - 1\} \mid
a^\star(e_i) = \tilde{a}\}$ of sample indices where `aStar` selects `a_tar`. -/
def optSampleSet {Θ A : Type*} [DecidableEq A] {z : ℕ} (eSample : Fin z → Θ) (aStar : Θ → A)
    (a_tar : A) : Finset (Fin z) :=
  Finset.univ.filter fun i : Fin z ↦ aStar (eSample i) = a_tar

lemma optSampleSet_def {Θ A : Type*} [DecidableEq A] {z : ℕ} (eSample : Fin z → Θ)
    (aStar : Θ → A) (a_tar : A) :
    optSampleSet eSample aStar a_tar =
      Finset.univ.filter fun i : Fin z ↦ aStar (eSample i) = a_tar := by rfl

@[simp, grind =]
theorem mem_optSampleSet_iff {Θ A : Type*} [DecidableEq A] {z : ℕ} {eSample : Fin z → Θ}
    {aStar : Θ → A} {a_tar : A} {i : Fin z} :
    i ∈ optSampleSet eSample aStar a_tar ↔ aStar (eSample i) = a_tar := by
  simp [optSampleSet]

/-- Sample-based variance-IDS reward variance estimator partitioning posterior samples by their
optimal action `aStar`. -/
def sampleRewardVarianceIds {Θ A O : Type*} [Fintype A] [DecidableEq A] [Fintype O] {z : ℕ}
    (M : BanditRewardModel Θ A O) (eSample : Fin z → Θ) (aStar : Θ → A) (a : A) : ℝ :=
  ∑ a_tar : A,
    ((optSampleSet eSample aStar a_tar).card : ℝ) / (z : ℝ) *
      (((optSampleSet eSample aStar a_tar).card : ℝ)⁻¹ *
          (∑ i ∈ optSampleSet eSample aStar a_tar, M.meanReward (eSample i) a) -
        (z : ℝ)⁻¹ * ∑ i : Fin z, M.meanReward (eSample i) a) ^ 2

lemma sampleRewardVarianceIds_def {Θ A O : Type*} [Fintype A] [DecidableEq A] [Fintype O]
    {z : ℕ} (M : BanditRewardModel Θ A O) (eSample : Fin z → Θ) (aStar : Θ → A) (a : A) :
    sampleRewardVarianceIds M eSample aStar a =
      ∑ a_tar : A,
        ((optSampleSet eSample aStar a_tar).card : ℝ) / (z : ℝ) *
          (((optSampleSet eSample aStar a_tar).card : ℝ)⁻¹ *
              (∑ i ∈ optSampleSet eSample aStar a_tar, M.meanReward (eSample i) a) -
            (z : ℝ)⁻¹ * ∑ i : Fin z, M.meanReward (eSample i) a) ^ 2 := by rfl

/-- Sample-based variance-IDS reward variance is always nonnegative. -/
theorem sampleRewardVarianceIds_nonneg {Θ A O : Type*} [Fintype A] [DecidableEq A] [Fintype O]
    {z : ℕ} (M : BanditRewardModel Θ A O) (eSample : Fin z → Θ) (aStar : Θ → A) (a : A) :
    0 ≤ sampleRewardVarianceIds M eSample aStar a := by
  rw [sampleRewardVarianceIds_def M eSample aStar a]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (sq_nonneg _)

end BlaidsAndIds

section MeasBanditModel

/-- General measurable-space multi-armed bandit reward model with Markov observation kernel
`obsDist : Kernel (Θ × A) O` and jointly measurable reward function `obsReward : A → O → ℝ`,
supporting continuous environment and observation spaces `(Θ, O)`. -/
structure MeasBanditRewardModel (Θ A O : Type*) [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace O] where
  /-- Environment- and arm-conditioned Markov observation kernel on `O`. -/
  obsDist : Kernel (Θ × A) O
  /-- Each observation distribution is a Markov kernel. -/
  isMarkov_obsDist : IsMarkovKernel obsDist
  /-- Reward function mapping action and observation to a real payoff. -/
  obsReward : A → O → ℝ
  /-- Joint measurability of `obsReward` on `A × O`. -/
  measurable_obsReward : Measurable (Function.uncurry obsReward)

attribute [instance] MeasBanditRewardModel.isMarkov_obsDist

/-- Embed an environment realization `e : Θ` of a `MeasBanditRewardModel` as a stationary
`MeasSeqDecisionEnv`. -/
def MeasBanditRewardModel.toMeasSeqDecisionEnv {Θ A O : Type*} [MeasurableSpace Θ]
    [MeasurableSpace A] [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (e : Θ) :
    MeasSeqDecisionEnv A O :=
  MeasSeqDecisionEnv.ofBandit
    (M.obsDist.comap (fun a ↦ (e, a)) (measurable_const.prodMk measurable_id))
    M.obsReward M.measurable_obsReward

lemma MeasBanditRewardModel.toMeasSeqDecisionEnv_def {Θ A O : Type*} [MeasurableSpace Θ]
    [MeasurableSpace A] [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (e : Θ) :
    M.toMeasSeqDecisionEnv e =
      MeasSeqDecisionEnv.ofBandit
        (M.obsDist.comap (fun a ↦ (e, a)) (measurable_const.prodMk measurable_id))
        M.obsReward M.measurable_obsReward := by rfl

/-- Mean arm reward $\overline{R}_e(a) = \int r(a, o) \, d\nu_{e,a}(o)$ in environment `e`. -/
def MeasBanditRewardModel.meanReward {Θ A O : Type*} [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (e : Θ) (a : A) : ℝ :=
  ∫ o, M.obsReward a o ∂(M.obsDist (e, a))

lemma MeasBanditRewardModel.meanReward_def {Θ A O : Type*} [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (e : Θ) (a : A) :
    M.meanReward e a = ∫ o, M.obsReward a o ∂(M.obsDist (e, a)) := by rfl

/-- Optimal mean arm reward $\overline{R}^\star_e = \max_{a \in \mathcal{A}} \overline{R}_e(a)$
for a `MeasBanditRewardModel` over a finite nonempty arm set `A`. -/
def MeasBanditRewardModel.optimalMeanReward {Θ A O : Type*} [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace O] [Fintype A] [Nonempty A] (M : MeasBanditRewardModel Θ A O) (e : Θ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (M.meanReward e)

lemma MeasBanditRewardModel.optimalMeanReward_def {Θ A O : Type*} [MeasurableSpace Θ]
    [MeasurableSpace A] [MeasurableSpace O] [Fintype A] [Nonempty A]
    (M : MeasBanditRewardModel Θ A O) (e : Θ) :
    M.optimalMeanReward e = Finset.univ.sup' Finset.univ_nonempty (M.meanReward e) := by rfl

/-- Every arm's mean reward is at most `MeasBanditRewardModel.optimalMeanReward`. -/
theorem MeasBanditRewardModel.meanReward_le_optimalMeanReward {Θ A O : Type*} [MeasurableSpace Θ]
    [MeasurableSpace A] [MeasurableSpace O] [Fintype A] [Nonempty A]
    (M : MeasBanditRewardModel Θ A O) (e : Θ) (a : A) :
    M.meanReward e a ≤ M.optimalMeanReward e :=
  Finset.le_sup' (M.meanReward e) (Finset.mem_univ a)

/-- Squared-regret target-action distortion $d(e, a) = (\overline{R}^\star_e -
\overline{R}_e(a))^2$ for a `MeasBanditRewardModel`. -/
def MeasBanditRewardModel.targetActionDistortion {Θ A O : Type*} [MeasurableSpace Θ]
    [MeasurableSpace A] [MeasurableSpace O] [Fintype A] [Nonempty A]
    (M : MeasBanditRewardModel Θ A O) (e : Θ) (a : A) : ℝ :=
  (M.optimalMeanReward e - M.meanReward e a) ^ 2

lemma MeasBanditRewardModel.targetActionDistortion_def {Θ A O : Type*} [MeasurableSpace Θ]
    [MeasurableSpace A] [MeasurableSpace O] [Fintype A] [Nonempty A]
    (M : MeasBanditRewardModel Θ A O) (e : Θ) (a : A) :
    M.targetActionDistortion e a = (M.optimalMeanReward e - M.meanReward e a) ^ 2 := by rfl

/-- Target-action distortion for a `MeasBanditRewardModel` is always nonnegative. -/
theorem MeasBanditRewardModel.targetActionDistortion_nonneg {Θ A O : Type*} [MeasurableSpace Θ]
    [MeasurableSpace A] [MeasurableSpace O] [Fintype A] [Nonempty A]
    (M : MeasBanditRewardModel Θ A O) (e : Θ) (a : A) :
    0 ≤ M.targetActionDistortion e a :=
  sq_nonneg (M.optimalMeanReward e - M.meanReward e a)

/-- At least one arm achieves mean reward within `ε` of `optimalMeanReward` when `0 ≤ ε`. -/
theorem MeasBanditRewardModel.satisficingFilter_nonempty {Θ A O : Type*} [MeasurableSpace Θ]
    [MeasurableSpace A] [MeasurableSpace O] [Fintype A] [Nonempty A]
    (M : MeasBanditRewardModel Θ A O) {ε : ℝ} (hε : 0 ≤ ε) (e : Θ) :
    (@Finset.filter A (fun a ↦ M.optimalMeanReward e - ε ≤ M.meanReward e a)
      (Classical.decPred _) Finset.univ).Nonempty := by
  obtain ⟨a, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (M.meanReward e)
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a,
    by rw [MeasBanditRewardModel.optimalMeanReward_def, ← ha.2]; linarith⟩⟩

/-- Hand-crafted satisficing target action for a `MeasBanditRewardModel`. -/
def MeasBanditRewardModel.satisficingTargetAction {Θ A O : Type*} [MeasurableSpace Θ]
    [MeasurableSpace A] [MeasurableSpace O] [Fintype A] [Nonempty A] [LinearOrder A]
    (M : MeasBanditRewardModel Θ A O) {ε : ℝ} (hε : 0 ≤ ε) (e : Θ) : A :=
  (@Finset.filter A (fun a ↦ M.optimalMeanReward e - ε ≤ M.meanReward e a)
    (Classical.decPred _) Finset.univ).min' (M.satisficingFilter_nonempty hε e)

lemma MeasBanditRewardModel.satisficingTargetAction_def {Θ A O : Type*} [MeasurableSpace Θ]
    [MeasurableSpace A] [MeasurableSpace O] [Fintype A] [Nonempty A] [LinearOrder A]
    (M : MeasBanditRewardModel Θ A O) {ε : ℝ} (hε : 0 ≤ ε) (e : Θ) :
    M.satisficingTargetAction hε e =
      (@Finset.filter A (fun a ↦ M.optimalMeanReward e - ε ≤ M.meanReward e a)
        (Classical.decPred _) Finset.univ).min' (M.satisficingFilter_nonempty hε e) := by rfl

/-- Squared-regret distortion of `MeasBanditRewardModel.satisficingTargetAction` is at most
`ε ^ 2`. -/
theorem MeasBanditRewardModel.targetActionDistortion_satisficingTargetAction_le {Θ A O : Type*}
    [MeasurableSpace Θ] [MeasurableSpace A] [MeasurableSpace O] [Fintype A] [Nonempty A]
    [LinearOrder A] (M : MeasBanditRewardModel Θ A O) {ε : ℝ} (hε : 0 ≤ ε) (e : Θ) :
    M.targetActionDistortion e (M.satisficingTargetAction hε e) ≤ ε ^ 2 := by
  have h1 : M.optimalMeanReward e - ε ≤ M.meanReward e (M.satisficingTargetAction hε e) :=
    (Finset.mem_filter.mp (Finset.min'_mem _ (M.satisficingFilter_nonempty hε e))).2
  have h2 : M.meanReward e (M.satisficingTargetAction hε e) ≤ M.optimalMeanReward e :=
    M.meanReward_le_optimalMeanReward e _
  rw [MeasBanditRewardModel.targetActionDistortion_def]
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- Expected target-action regret $\Delta_t(a) = \mathbb{E}_{\mathcal{E}, \chi}[\overline{R}(\chi)
- \overline{R}(a)]$ under general posterior measure `P_E` and Markov target kernel `W`. -/
def measBlaidsActionRegret {Θ A O : Type*} [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    (W : Kernel Θ A) (a : A) : ℝ :=
  ∫ p : Θ × A, (M.meanReward p.1 p.2 - M.meanReward p.1 a) ∂(P_E.compProd W)

lemma measBlaidsActionRegret_def {Θ A O : Type*} [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    (W : Kernel Θ A) (a : A) :
    measBlaidsActionRegret M P_E W a =
      ∫ p : Θ × A, (M.meanReward p.1 p.2 - M.meanReward p.1 a) ∂(P_E.compProd W) := by rfl

/-- Policy-averaged expected target regret $\mathbb{E}_\pi[\Delta_t(A_t)]$ under action
probability measure `π` on finite arm space `A`. -/
def measBlaidsExpectedRegret {Θ A O : Type*} [MeasurableSpace Θ] [Fintype A] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    (W : Kernel Θ A) (π : Measure A) : ℝ :=
  ∑ a : A, π.real {a} * measBlaidsActionRegret M P_E W a

lemma measBlaidsExpectedRegret_def {Θ A O : Type*} [MeasurableSpace Θ] [Fintype A]
    [MeasurableSpace A] [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    (W : Kernel Θ A) (π : Measure A) :
    measBlaidsExpectedRegret M P_E W π =
      ∑ a : A, π.real {a} * measBlaidsActionRegret M P_E W a := by rfl

/-- Joint probability measure of $(\chi, (A_t, O_{t+1}))$ on `A × (A × O)` under posterior
`P_E`, Markov target kernel `W`, action distribution `π`, and observation kernel `M.obsDist`. -/
def measBlaidsTargetObsJoint {Θ A O : Type*} [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    (W : Kernel Θ A) (π : Measure A) : Measure (A × (A × O)) :=
  (((P_E.compProd W).prod π).compProd
    (M.obsDist.comap (fun z : (Θ × A) × A ↦ (z.1.1, z.2))
      (measurable_fst.fst.prodMk measurable_snd))).map
    (fun z ↦ (z.1.1.2, (z.1.2, z.2)))

lemma measBlaidsTargetObsJoint_def {Θ A O : Type*} [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    (W : Kernel Θ A) (π : Measure A) :
    measBlaidsTargetObsJoint M P_E W π =
      (((P_E.compProd W).prod π).compProd
        (M.obsDist.comap (fun z : (Θ × A) × A ↦ (z.1.1, z.2))
          (measurable_fst.fst.prodMk measurable_snd))).map
        (fun z ↦ (z.1.1.2, (z.1.2, z.2))) := by rfl

/-- `measBlaidsTargetObsJoint` is a probability measure whenever `P_E`, `π` are probability
measures and `W` is a Markov kernel. -/
instance instIsProbabilityMeasureMeasBlaidsTargetObsJoint {Θ A O : Type*} [MeasurableSpace Θ]
    [MeasurableSpace A] [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O)
    (P_E : Measure Θ) [IsProbabilityMeasure P_E] (W : Kernel Θ A) [IsMarkovKernel W]
    (π : Measure A) [IsProbabilityMeasure π] :
    IsProbabilityMeasure (measBlaidsTargetObsJoint M P_E W π) := by
  rw [measBlaidsTargetObsJoint_def]
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- Expected information gain $\mathbb{I}(\chi; A_t, O_{t+1} \mid H_t)$ (in nats) on general
measurable environment and observation spaces `(Θ, O)`. -/
def measBlaidsInfoGain {Θ A O : Type*} [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    (W : Kernel Θ A) (π : Measure A) : ℝ :=
  (InformationTheory.mutualInfo (measBlaidsTargetObsJoint M P_E W π)).toReal

lemma measBlaidsInfoGain_def {Θ A O : Type*} [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    (W : Kernel Θ A) (π : Measure A) :
    measBlaidsInfoGain M P_E W π =
      (InformationTheory.mutualInfo (measBlaidsTargetObsJoint M P_E W π)).toReal := by rfl

/-- `measBlaidsInfoGain` is always nonnegative. -/
theorem measBlaidsInfoGain_nonneg {Θ A O : Type*} [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    (W : Kernel Θ A) (π : Measure A) :
    0 ≤ measBlaidsInfoGain M P_E W π := by
  rw [measBlaidsInfoGain_def M P_E W π]; exact ENNReal.toReal_nonneg

/-- General measurable-space Blahut–Arimoto Information-Directed Sampling ratio $\Psi_t(\pi)$. -/
def measBlaidsInfoRatio {Θ A O : Type*} [MeasurableSpace Θ] [Fintype A] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    (W : Kernel Θ A) (π : Measure A) : ℝ :=
  measBlaidsExpectedRegret M P_E W π ^ 2 / measBlaidsInfoGain M P_E W π

lemma measBlaidsInfoRatio_def {Θ A O : Type*} [MeasurableSpace Θ] [Fintype A] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    (W : Kernel Θ A) (π : Measure A) :
    measBlaidsInfoRatio M P_E W π =
      measBlaidsExpectedRegret M P_E W π ^ 2 / measBlaidsInfoGain M P_E W π := by rfl

/-- Standard IDS information ratio with measurable optimal-action selector `aStar : Θ → A`. -/
def measIdsInfoRatio {Θ A O : Type*} [MeasurableSpace Θ] [Fintype A] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    {aStar : Θ → A} (haStar : Measurable aStar) (π : Measure A) : ℝ :=
  measBlaidsInfoRatio M P_E (Kernel.deterministic aStar haStar) π

lemma measIdsInfoRatio_def {Θ A O : Type*} [MeasurableSpace Θ] [Fintype A] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    {aStar : Θ → A} (haStar : Measurable aStar) (π : Measure A) :
    measIdsInfoRatio M P_E haStar π =
      measBlaidsInfoRatio M P_E (Kernel.deterministic aStar haStar) π := by rfl

/-- Target-conditioned mean reward $\mathbb{E}[\overline{R}(a) \mid \chi = \tilde{a}, H_t]$
on general measurable spaces `(Θ, O)`. -/
def measBlaidsCondMeanReward {Θ A O : Type*} [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    (W : Kernel Θ A) (a_tar a : A) : ℝ :=
  if (P_E.compProd W).snd.real {a_tar} = 0 then 0
  else (∫ p in (Set.univ ×ˢ {a_tar} : Set (Θ × A)), M.meanReward p.1 a ∂(P_E.compProd W)) /
    (P_E.compProd W).snd.real {a_tar}

lemma measBlaidsCondMeanReward_def {Θ A O : Type*} [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    (W : Kernel Θ A) (a_tar a : A) :
    measBlaidsCondMeanReward M P_E W a_tar a =
      if (P_E.compProd W).snd.real {a_tar} = 0 then 0
      else (∫ p in (Set.univ ×ˢ {a_tar} : Set (Θ × A)), M.meanReward p.1 a ∂(P_E.compProd W)) /
        (P_E.compProd W).snd.real {a_tar} := by rfl

/-- Posterior mean reward $\mathbb{E}[\overline{R}(a) \mid H_t]$ on general measurable spaces
`(Θ, O)`. -/
def measBlaidsUncondMeanReward {Θ A O : Type*} [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ) (a : A) : ℝ :=
  ∫ e, M.meanReward e a ∂P_E

lemma measBlaidsUncondMeanReward_def {Θ A O : Type*} [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ) (a : A) :
    measBlaidsUncondMeanReward M P_E a = ∫ e, M.meanReward e a ∂P_E := by rfl

/-- Target-conditioned reward variance
$v_t(a) = \mathbb{V}[\mathbb{E}[\overline{R}(a) \mid \chi, H_t] \mid H_t]$ on general
measurable spaces `(Θ, O)`. -/
def measBlaidsRewardVariance {Θ A O : Type*} [MeasurableSpace Θ] [Fintype A]
    [MeasurableSpace A] [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O)
    (P_E : Measure Θ) (W : Kernel Θ A) (a : A) : ℝ :=
  ∑ a_tar : A, (P_E.compProd W).snd.real {a_tar} *
    (measBlaidsCondMeanReward M P_E W a_tar a - measBlaidsUncondMeanReward M P_E a) ^ 2

lemma measBlaidsRewardVariance_def {Θ A O : Type*} [MeasurableSpace Θ] [Fintype A]
    [MeasurableSpace A] [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O)
    (P_E : Measure Θ) (W : Kernel Θ A) (a : A) :
    measBlaidsRewardVariance M P_E W a =
      ∑ a_tar : A, (P_E.compProd W).snd.real {a_tar} *
        (measBlaidsCondMeanReward M P_E W a_tar a -
          measBlaidsUncondMeanReward M P_E a) ^ 2 := by rfl

/-- `measBlaidsRewardVariance` is always nonnegative. -/
theorem measBlaidsRewardVariance_nonneg {Θ A O : Type*} [MeasurableSpace Θ] [Fintype A]
    [MeasurableSpace A] [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O)
    (P_E : Measure Θ) (W : Kernel Θ A) (a : A) :
    0 ≤ measBlaidsRewardVariance M P_E W a := by
  rw [measBlaidsRewardVariance_def M P_E W a]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- General measurable-space variance-BLAIDS surrogate information ratio. -/
def measVarianceBlaidsRatio {Θ A O : Type*} [MeasurableSpace Θ] [Fintype A] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    (W : Kernel Θ A) (π : Measure A) : ℝ :=
  measBlaidsExpectedRegret M P_E W π ^ 2 /
    ∑ a : A, π.real {a} * measBlaidsRewardVariance M P_E W a

lemma measVarianceBlaidsRatio_def {Θ A O : Type*} [MeasurableSpace Θ] [Fintype A]
    [MeasurableSpace A] [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O)
    (P_E : Measure Θ) (W : Kernel Θ A) (π : Measure A) :
    measVarianceBlaidsRatio M P_E W π =
      measBlaidsExpectedRegret M P_E W π ^ 2 /
        ∑ a : A, π.real {a} * measBlaidsRewardVariance M P_E W a := by rfl

/-- Lift a finite-alphabet `BanditRewardModel` to a `MeasBanditRewardModel`. -/
def BanditRewardModel.toMeasBanditRewardModel {Θ A O : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Finite O] [MeasurableSpace O] [MeasurableSingletonClass O]
    (M : BanditRewardModel Θ A O) : MeasBanditRewardModel Θ A O where
  obsDist := ⟨fun p ↦ (M.obsDist p.1 p.2).toMeasure, Measurable.of_discrete⟩
  isMarkov_obsDist := ⟨fun p ↦ PMF.toMeasure.isProbabilityMeasure (M.obsDist p.1 p.2)⟩
  obsReward := M.obsReward
  measurable_obsReward := Measurable.of_discrete

/-- On finite measurable singleton alphabets, `MeasBanditRewardModel.meanReward` agrees with
`BanditRewardModel.meanReward`. -/
theorem measMeanReward_toMeas {Θ A O : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype O] [MeasurableSpace O] [MeasurableSingletonClass O]
    (M : BanditRewardModel Θ A O) (e : Θ) (a : A) :
    M.toMeasBanditRewardModel.meanReward e a = M.meanReward e a := by
  rw [MeasBanditRewardModel.meanReward_def, BanditRewardModel.meanReward_def]
  change ∫ o, M.obsReward a o ∂(M.obsDist e a).toMeasure = _
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  simp only [smul_eq_mul, Measure.real_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- General Pinsker expectation inequality on arbitrary measurable spaces `(O, ℱ)`: for any
probability measures `u, v : Measure O` with `klDiv u v ≠ ⊤` and measurable `[0, 1]`-valued
`f : O → ℝ`, twice the squared expectation difference is bounded by `(klDiv u v).toReal`. -/
theorem two_mul_sq_integral_sub_le_klDiv {O : Type*} [MeasurableSpace O] (u v : Measure O)
    [IsProbabilityMeasure u] [IsProbabilityMeasure v] {f : O → ℝ} (hf_meas : Measurable f)
    (hf : ∀ o, f o ∈ Set.Icc (0 : ℝ) 1) (hkl : InformationTheory.klDiv u v ≠ ⊤) :
    2 * ((∫ o, f o ∂u) - ∫ o, f o ∂v) ^ 2 ≤ (InformationTheory.klDiv u v).toReal := by
  have hac : u ≪ v := by
    by_contra hnot
    exact hkl (InformationTheory.klDiv_of_not_ac hnot)
  let g : O → ℝ := fun o ↦ f o - 1 / 2
  have hg_meas : Measurable g := hf_meas.sub measurable_const
  have hg_bd : ∀ o, |g o| ≤ 1 / 2 := fun o ↦
    abs_le.mpr ⟨by dsimp [g]; linarith [(hf o).1], by dsimp [g]; linarith [(hf o).2]⟩
  have hf_int (μ : Measure O) [IsProbabilityMeasure μ] : Integrable f μ :=
    (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
      (ae_of_all _ fun o ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf o).1]; exact (hf o).2)
  have hg_int_u : Integrable g u := (hf_int u).sub (integrable_const _)
  have hg_int_v : Integrable g v := (hf_int v).sub (integrable_const _)
  have hshift : (∫ o, f o ∂u) - ∫ o, f o ∂v = (∫ o, g o ∂u) - ∫ o, g o ∂v := by
    rw [integral_sub (hf_int u) (integrable_const _), integral_sub (hf_int v) (integrable_const _)]
    simp
  have hrn_int : Integrable (fun o ↦ (u.rnDeriv v o).toReal) v := Measure.integrable_toReal_rnDeriv
  have hgrn_int : Integrable (fun o ↦ (u.rnDeriv v o).toReal * g o) v := by
    have h1 := hrn_int.bdd_mul (c := (1 / 2 : ℝ)) hg_meas.aestronglyMeasurable
      (ae_of_all _ fun o ↦ by simpa [Real.norm_eq_abs] using hg_bd o)
    simpa [mul_comm] using h1
  have hu_rn : ∫ o, g o ∂u = ∫ o, (u.rnDeriv v o).toReal * g o ∂v := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq u v hac]
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (Measure.measurable_rnDeriv u v).aemeasurable (Measure.rnDeriv_lt_top u v)]
    rfl
  let S : Set O := {o : O | 1 ≤ (u.rnDeriv v o).toReal}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (Measure.measurable_rnDeriv u v).ennreal_toReal
  have hdiff_int : Integrable (fun o ↦ (u.rnDeriv v o).toReal - 1) v :=
    hrn_int.sub (integrable_const _)
  have hdiff_zero : ∫ o, ((u.rnDeriv v o).toReal - 1) ∂v = 0 := by
    rw [integral_sub hrn_int (integrable_const _), Measure.integral_toReal_rnDeriv hac]
    simp [Measure.real_def]
  have hsplit : (∫ o in S, ((u.rnDeriv v o).toReal - 1) ∂v) +
      ∫ o in Sᶜ, ((u.rnDeriv v o).toReal - 1) ∂v = 0 := by
    rw [integral_add_compl hS hdiff_int, hdiff_zero]
  have hcompl : ∫ o in Sᶜ, (1 - (u.rnDeriv v o).toReal) ∂v =
      ∫ o in S, ((u.rnDeriv v o).toReal - 1) ∂v := by
    have hneg : ∫ o in Sᶜ, (1 - (u.rnDeriv v o).toReal) ∂v =
        -∫ o in Sᶜ, ((u.rnDeriv v o).toReal - 1) ∂v := by
      rw [← integral_neg]; congr 1; ext o; ring
    linarith
  have hS_real : ∫ o in S, ((u.rnDeriv v o).toReal - 1) ∂v = u.real S - v.real S := by
    rw [integral_sub hrn_int.integrableOn (integrable_const _).integrableOn]
    have h1 : ∫ o in S, (u.rnDeriv v o).toReal ∂v = u.real S := by
      have hwd := setIntegral_withDensity_eq_setIntegral_toReal_smul₀ (E := ℝ)
        (Measure.measurable_rnDeriv u v).aemeasurable.restrict
        ((Measure.rnDeriv_lt_top u v).filter_mono ae_restrict_le) (fun _ ↦ (1 : ℝ)) hS
      rw [Measure.withDensity_rnDeriv_eq u v hac] at hwd
      simpa [Measure.real_def] using hwd.symm
    have h2 : ∫ _ in S, (1 : ℝ) ∂v = v.real S := by simp [Measure.real_def]
    rw [h1, h2]
  have habs_int : ∫ o, |(u.rnDeriv v o).toReal - 1| ∂v = 2 * (u.real S - v.real S) := by
    rw [← integral_add_compl hS hdiff_int.abs]
    have hS_eq : ∫ o in S, |(u.rnDeriv v o).toReal - 1| ∂v =
        ∫ o in S, ((u.rnDeriv v o).toReal - 1) ∂v :=
      setIntegral_congr_fun hS fun o ho ↦ abs_of_nonneg (sub_nonneg.mpr ho)
    have hSc_eq : ∫ o in Sᶜ, |(u.rnDeriv v o).toReal - 1| ∂v =
        ∫ o in Sᶜ, (1 - (u.rnDeriv v o).toReal) ∂v :=
      setIntegral_congr_fun hS.compl fun o ho ↦ by
        rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge ho))]; ring
    rw [hS_eq, hSc_eq, hcompl, hS_real]; ring
  have hdiff : |(∫ o, f o ∂u) - ∫ o, f o ∂v| ≤ u.real S - v.real S := by
    rw [hshift, hu_rn, ← integral_sub hgrn_int hg_int_v]
    have hrewrite : (fun o ↦ (u.rnDeriv v o).toReal * g o - g o) =
        fun o ↦ ((u.rnDeriv v o).toReal - 1) * g o := by ext o; ring
    rw [hrewrite]
    calc |∫ o, ((u.rnDeriv v o).toReal - 1) * g o ∂v|
        ≤ ∫ o, |((u.rnDeriv v o).toReal - 1) * g o| ∂v := abs_integral_le_integral_abs
      _ ≤ ∫ o, |(u.rnDeriv v o).toReal - 1| * (1 / 2 : ℝ) ∂v := by
          have hint_lhs : Integrable (fun o ↦ |((u.rnDeriv v o).toReal - 1) * g o|) v :=
            (hdiff_int.abs.mul_const (1 / 2 : ℝ)).mono'
              (continuous_abs.comp_aestronglyMeasurable
                (hdiff_int.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable))
              (ae_of_all _ fun o ↦ by
                rw [Real.norm_eq_abs, abs_abs, abs_mul]
                exact mul_le_mul_of_nonneg_left (hg_bd o) (abs_nonneg _))
          refine integral_mono hint_lhs (hdiff_int.abs.mul_const _) fun o ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hg_bd o) (abs_nonneg _)
      _ = (∫ o, |(u.rnDeriv v o).toReal - 1| ∂v) * (1 / 2 : ℝ) := integral_mul_const _ _
      _ = u.real S - v.real S := by rw [habs_int]; ring
  have habs_sq : ((∫ o, f o ∂u) - ∫ o, f o ∂v) ^ 2 ≤ (u.real S - v.real S) ^ 2 := by
    rw [← sq_abs ((∫ o, f o ∂u) - ∫ o, f o ∂v)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have hpinsker : 2 * (u.real S - v.real S) ^ 2 ≤ (InformationTheory.klDiv u v).toReal := by
    have hle := ENNReal.toReal_mono hkl
      (TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := u) (ν := v) hS)
    rwa [ENNReal.toReal_ofReal (by positivity)] at hle
  linarith

/-- Joint probability measure of $(\chi, O_{t+1})$ under posterior `P_E`, Markov target kernel
`W`, and fixed action `a` on arbitrary measurable spaces `(Θ, O)`. -/
def measActionObsJoint {Θ A O : Type*} [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    (W : Kernel Θ A) (a : A) : Measure (A × O) :=
  ((P_E.compProd W).compProd
    (M.obsDist.comap (fun p : Θ × A ↦ (p.1, a)) (measurable_fst.prodMk measurable_const))).map
    (fun z ↦ (z.1.2, z.2))

lemma measActionObsJoint_def {Θ A O : Type*} [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    (W : Kernel Θ A) (a : A) :
    measActionObsJoint M P_E W a = ((P_E.compProd W).compProd
      (M.obsDist.comap (fun p : Θ × A ↦ (p.1, a)) (measurable_fst.prodMk measurable_const))).map
      (fun z ↦ (z.1.2, z.2)) := by rfl

/-- `measActionObsJoint` is a probability measure whenever `P_E` is a probability measure and
`W` is a Markov kernel. -/
instance instIsProbabilityMeasureMeasActionObsJoint {Θ A O : Type*} [MeasurableSpace Θ]
    [MeasurableSpace A] [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O)
    (P_E : Measure Θ) [IsProbabilityMeasure P_E] (W : Kernel Θ A) [IsMarkovKernel W] (a : A) :
    IsProbabilityMeasure (measActionObsJoint M P_E W a) := by
  rw [measActionObsJoint_def]
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- Action-conditioned mutual information $\mathbb{I}(\chi; O_{t+1} \mid A_t = a, H_t)$ (in nats)
on arbitrary measurable spaces `(Θ, O)`. -/
def measActionObsMutualInfo {Θ A O : Type*} [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    (W : Kernel Θ A) (a : A) : ℝ :=
  (InformationTheory.mutualInfo (measActionObsJoint M P_E W a)).toReal

lemma measActionObsMutualInfo_def {Θ A O : Type*} [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    (W : Kernel Θ A) (a : A) :
    measActionObsMutualInfo M P_E W a =
      (InformationTheory.mutualInfo (measActionObsJoint M P_E W a)).toReal := by rfl

/-- `measActionObsMutualInfo` is always nonnegative. -/
theorem measActionObsMutualInfo_nonneg {Θ A O : Type*} [MeasurableSpace Θ] [MeasurableSpace A]
    [MeasurableSpace O] (M : MeasBanditRewardModel Θ A O) (P_E : Measure Θ)
    (W : Kernel Θ A) (a : A) :
    0 ≤ measActionObsMutualInfo M P_E W a := by
  rw [measActionObsMutualInfo_def M P_E W a]; exact ENNReal.toReal_nonneg

end MeasBanditModel

end Papers.arxiv_2110_13973

end

end
