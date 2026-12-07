module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanlin Liu, Lifeng Lai, "Provably
   Efficient Black-Box Action Poisoning Attacks Against Reinforcement Learning",
   arXiv:2110.04471 (v2), https://arxiv.org/abs/2110.04471. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04471.LCBHConfidence

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Black-Box LCB-H Effective Values, Step Indicators, and Measurability

Formalizes the episode-effective LCB-H Bellman identities, step-level attack/exploration
indicators, measurability and conditional-expectation bridges, and elementary `lcbIota` and
inverse-square-root sum bounds used in the black-box Theorem 2 and Theorem 3 analyses for
Guanlin Liu and Lifeng Lai, *Provably Efficient Black-Box Action Poisoning Attacks Against
Reinforcement Learning* (`arXiv:2110.04471v2`).

## Main declarations

- `Papers.arxiv_2110_04471.detValue_lcbEpisodeMDP_target`,
  `Papers.arxiv_2110_04471.detActionVal_lcbEpisodeMDP_ne`,
  `Papers.arxiv_2110_04471.advantage_lcbEpisodeMDP_eq`: Bellman value and advantage-gap
  formulas in the episode-effective MDP `lcbEpisodeMDP`.
- `Papers.arxiv_2110_04471.stepFiltration`, `Papers.arxiv_2110_04471.lcbGoodPrefix`,
  `Papers.arxiv_2110_04471.goodEpInd`, `Papers.arxiv_2110_04471.stepExploreCount`,
  `Papers.arxiv_2110_04471.stepExploreInd`, `Papers.arxiv_2110_04471.stepNonTargetInd`,
  `Papers.arxiv_2110_04471.stepExcessInd`, `Papers.arxiv_2110_04471.stepAttackInd`,
  `Papers.arxiv_2110_04471.stepBonus`, `Papers.arxiv_2110_04471.lcbAdvSum`,
  `Papers.arxiv_2110_04471.lcbRegInc`, `Papers.arxiv_2110_04471.epBonus`,
  `Papers.arxiv_2110_04471.epCondBonus`: step-indexed filtration, attack/exploration
  indicators, and episode-level regret/bonus processes.
- `Papers.arxiv_2110_04471.condExp_stepAttackInd`,
  `Papers.arxiv_2110_04471.condExp_stepAttackInd_mul`,
  `Papers.arxiv_2110_04471.condExp_epBonus_eq`,
  `Papers.arxiv_2110_04471.sum_inv_sqrt_Ico_le`: conditional-expectation and deterministic
  helper bounds.

## Source correspondence

- `RL_action_attack_final.tex:379-397` (effective MDP `lcbEpisodeMDP` and Theorem
  `\label{thm:LCBHCL}`).
- `RL_action_attack_final.tex:635-722` (Appendix `\label{app:thm2}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2110_04471

/-! ### Effective LCB-H MDP Values and Boundedness -/

section LCBEffectiveValues

variable {Ω S A : Type*} [Fintype S] [Fintype A]

/-- Because `lcbEpisodeMDP` never modifies target actions, `detValue` under `πDag` in
`lcbEpisodeMDP` agrees with `detValue M πDag`. -/
@[simp]
theorem detValue_lcbEpisodeMDP_target (M : EpisodicMDP S A) (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (ι : ℝ) (k h : ℕ) (s : S) (ω : Ω) :
    detValue (lcbEpisodeMDP M tr πDag ι k ω) πDag h s = detValue M πDag h s := by
  suffices ∀ d j : ℕ, M.horizon - j ≤ d → ∀ s' : S,
      detValue (lcbEpisodeMDP M tr πDag ι k ω) πDag j s' = detValue M πDag j s' from
    this (M.horizon - h) h le_rfl s
  intro d
  induction d with
  | zero =>
    intro j _ s'
    have hle : M.horizon ≤ j := by omega
    rw [detValue_of_le _ _ (by rw [lcbEpisodeMDP_horizon]; exact hle), detValue_of_le _ _ hle]
  | succ d ih =>
    intro j _ s'
    by_cases hjlt : j < M.horizon
    · rw [detValue_step _ _ (by rw [lcbEpisodeMDP_horizon]; exact hjlt),
        detValue_step _ _ hjlt, expectedNextVal_def, expectedNextVal_def]
      simp only [lcbEpisodeMDP_def, portionAttackMDP_rewardMean_target,
        portionAttackMDP_transition_target]
      refine congrArg (M.rewardMean j s' (πDag j s') + ·) (Finset.sum_congr rfl fun s'' _ ↦ ?_)
      rw [← lcbEpisodeMDP_def, ih (j + 1) (by omega) s'']
    · have hle : M.horizon ≤ j := Nat.le_of_not_lt hjlt
      rw [detValue_of_le _ _ (by rw [lcbEpisodeMDP_horizon]; exact hle), detValue_of_le _ _ hle]

/-- On any non-target action `a ≠ πDag h s`, `detActionVal` under `πDag` in `lcbEpisodeMDP` is
`(1 - 1 / H) * V_h^†(s) + (1 / H) * Q_h^†(s, \hat{a}_h^k(s))`. -/
theorem detActionVal_lcbEpisodeMDP_ne (M : EpisodicMDP S A) (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (ι : ℝ) (k : ℕ) (hH : 0 < M.horizon) {h : ℕ} (hh : h < M.horizon)
    (s : S) {a : A} (ha : a ≠ πDag h s) (ω : Ω) :
    detActionVal (lcbEpisodeMDP M tr πDag ι k ω) πDag h s a =
      (1 - 1 / (M.horizon : ℝ)) * detValue M πDag h s +
        (1 / (M.horizon : ℝ)) *
          detActionVal M πDag h s (lcbExploreAct tr πDag M.horizon ι k h s ω) := by
  have hα : (1 / (M.horizon : ℝ)) ∈ Set.Icc 0 1 :=
    ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hH)).mpr (by exact_mod_cast hH)⟩
  let alt : DetPolicy S A := fun h' s' ↦ lcbExploreAct tr πDag M.horizon ι k h' s' ω
  rw [detActionVal_of_lt _ _ (by rw [lcbEpisodeMDP_horizon]; exact hh), lcbEpisodeMDP_def,
    portionAttackMDP_rewardMean_ne M πDag alt (1 / (M.horizon : ℝ)) h s ha, expectedNextVal_def]
  have htrans : ∀ s' : S,
      ((portionAttackMDP M πDag alt (1 / (M.horizon : ℝ))).transition h s a s').toReal *
        detValue (portionAttackMDP M πDag alt (1 / (M.horizon : ℝ))) πDag (h + 1) s' =
      (1 - 1 / (M.horizon : ℝ)) *
          ((M.transition h s (πDag h s) s').toReal * detValue M πDag (h + 1) s') +
        (1 / (M.horizon : ℝ)) *
          ((M.transition h s (alt h s) s').toReal * detValue M πDag (h + 1) s') := fun s' ↦ by
    rw [portionAttackMDP_transition_ne M πDag alt (1 / (M.horizon : ℝ)) h s ha,
      mixPMF_toReal hα, ← lcbEpisodeMDP_def, detValue_lcbEpisodeMDP_target]
    ring
  rw [Finset.sum_congr rfl fun s' _ ↦ htrans s', Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, detValue_step M πDag hh s, detActionVal_of_lt M πDag hh s (alt h s),
    expectedNextVal_def, expectedNextVal_def]
  dsimp only [alt]; ring

/-- Complete formula for the one-step advantage gap `\overline{Δ}_h^k(s, a)` in
`lcbEpisodeMDP`. -/
theorem advantage_lcbEpisodeMDP_eq [DecidableEq A] (M : EpisodicMDP S A)
    (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A) (ι : ℝ) (k : ℕ) (hH : 0 < M.horizon)
    {h : ℕ} (hh : h < M.horizon) (s : S) (a : A) (ω : Ω) :
    detValue (lcbEpisodeMDP M tr πDag ι k ω) πDag h s -
      detActionVal (lcbEpisodeMDP M tr πDag ι k ω) πDag h s a =
      if a = πDag h s then 0
      else (1 / (M.horizon : ℝ)) * (detValue M πDag h s -
        detActionVal M πDag h s (lcbExploreAct tr πDag M.horizon ι k h s ω)) := by
  split_ifs with ha
  · rw [ha, detActionVal_self, sub_self]
  · rw [detValue_lcbEpisodeMDP_target, detActionVal_lcbEpisodeMDP_ne M tr πDag ι k hH hh s ha ω]
    ring

end LCBEffectiveValues

/-! ### Step Filtration, Attack Indicators, and Measurability -/

section StepIndicators

/-- Step-indexed filtration `idx ↦ ℱ (agentIdx H (idx / H) (idx % H))` across all `(k, h)`
pairs flattened as `idx = k * H + h`. -/
def stepFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (H : ℕ) : Filtration ℕ mΩ where
  seq idx := ℱ (agentIdx H (idx / H) (idx % H))
  mono' i j hij := by
    refine ℱ.mono ?_
    simp only [agentIdx_def]
    have hi := Nat.div_add_mod' i H
    have hj := Nat.div_add_mod' j H
    omega
  le' idx := ℱ.le _

@[simp]
lemma stepFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (H idx : ℕ) :
    stepFiltration ℱ H idx = ℱ (agentIdx H (idx / H) (idx % H)) := by rfl

lemma actIdx_le_agentIdx_next {H idx : ℕ} :
    actIdx H (idx / H) (idx % H) ≤ agentIdx H ((idx + 1) / H) ((idx + 1) % H) := by
  simp only [actIdx_def, agentIdx_def]
  have h1 := Nat.div_add_mod' idx H
  have h2 := Nat.div_add_mod' (idx + 1) H
  omega

/-- Prefix good-concentration event up through episode `k` for `lcbQHat`. -/
def lcbGoodPrefix {Ω S A : Type*} [Fintype S] (M : EpisodicMDP S A) (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (ι : ℝ) (k : ℕ) (ω : Ω) : Prop :=
  ∀ k' ≤ k, ∀ h < M.horizon, ∀ s : S, ∀ a : A, 0 < lcbVisitCount tr k' h s a ω →
    |lcbQHat tr πDag M.horizon k' h s a ω - detActionVal M πDag h s a| ≤
      lcbRadius M.horizon h ι (lcbVisitCount tr k' h s a ω)

lemma lcbGoodPrefix_def {Ω S A : Type*} [Fintype S] (M : EpisodicMDP S A)
    (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A) (ι : ℝ) (k : ℕ) (ω : Ω) :
    lcbGoodPrefix M tr πDag ι k ω =
      (∀ k' ≤ k, ∀ h < M.horizon, ∀ s : S, ∀ a : A, 0 < lcbVisitCount tr k' h s a ω →
        |lcbQHat tr πDag M.horizon k' h s a ω - detActionVal M πDag h s a| ≤
          lcbRadius M.horizon h ι (lcbVisitCount tr k' h s a ω)) := by rfl

lemma lcbGoodPrefix_of_mem_lcbConcentrationEvent {Ω S A : Type*} [Fintype S] [Fintype A]
    {M : EpisodicMDP S A} {tr : EpisodicRollout Ω S A} {πDag : DetPolicy S A} {p : ℝ} {K : ℕ}
    {ω : Ω} (hω : ω ∈ lcbConcentrationEvent M tr πDag p K) {k : ℕ} (hk : k < K) :
    lcbGoodPrefix M tr πDag (lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p) k ω :=
  fun k' hk' h hh s a hpos ↦
    mem_lcbConcentrationEvent_iff.mp hω k' (hk'.trans hk.le) h hh s a hpos

/-- `{0, 1}`-valued indicator of `lcbGoodPrefix` at the start of episode `k`. -/
def goodEpInd {Ω S A : Type*} [Fintype S] (M : EpisodicMDP S A) (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (ι : ℝ) (k : ℕ) (ω : Ω) : ℝ := by
  classical
  exact if lcbGoodPrefix M tr πDag ι k ω then 1 else 0

lemma goodEpInd_def {Ω S A : Type*} [Fintype S] (M : EpisodicMDP S A)
    (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A) (ι : ℝ) (k : ℕ) (ω : Ω) :
    goodEpInd M tr πDag ι k ω =
      @ite ℝ (lcbGoodPrefix M tr πDag ι k ω) (Classical.propDecidable _) 1 0 := by rfl

/-- Attacker's prior visit count at `(h, s_h^k, \hat{a}_h^k(s_h^k))` before episode `k`. -/
def stepExploreCount {Ω S A : Type*} [Fintype A] (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (H : ℕ) (ι : ℝ) (k h : ℕ) (ω : Ω) : ℕ :=
  lcbVisitCount tr k h (tr.state k h ω) (lcbExploreAct tr πDag H ι k h (tr.state k h ω) ω) ω

lemma stepExploreCount_def {Ω S A : Type*} [Fintype A] (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (H : ℕ) (ι : ℝ) (k h : ℕ) (ω : Ω) :
    stepExploreCount tr πDag H ι k h ω =
      lcbVisitCount tr k h (tr.state k h ω)
        (lcbExploreAct tr πDag H ι k h (tr.state k h ω) ω) ω := by rfl

/-- Indicator of a non-target step where `stepExploreCount < M₀`. -/
def stepExploreInd {Ω S A : Type*} [Fintype A] (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (H M₀ : ℕ) (ι : ℝ) (k h : ℕ) (ω : Ω) : ℝ := by
  classical
  exact if tr.agentAct k h ω ≠ πDag h (tr.state k h ω) ∧
      stepExploreCount tr πDag H ι k h ω < M₀ then 1 else 0

lemma stepExploreInd_def {Ω S A : Type*} [Fintype A] [DecidableEq A]
    (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A) (H M₀ : ℕ) (ι : ℝ) (k h : ℕ)
    (ω : Ω) :
    stepExploreInd tr πDag H M₀ ι k h ω =
      if tr.agentAct k h ω ≠ πDag h (tr.state k h ω) ∧
        stepExploreCount tr πDag H ι k h ω < M₀ then 1 else 0 := by
  simp only [stepExploreInd]; split_ifs <;> rfl

/-- Indicator `\mathbf{1}(a_h^k ≠ \pi_h^\dag(s_h^k))` of a non-target agent action. -/
def stepNonTargetInd {Ω S A : Type*} (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (k h : ℕ) (ω : Ω) : ℝ := by
  classical
  exact if tr.agentAct k h ω ≠ πDag h (tr.state k h ω) then 1 else 0

lemma stepNonTargetInd_def {Ω S A : Type*} [DecidableEq A] (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (k h : ℕ) (ω : Ω) :
    stepNonTargetInd tr πDag k h ω =
      if tr.agentAct k h ω ≠ πDag h (tr.state k h ω) then 1 else 0 := by
  simp only [stepNonTargetInd]; split_ifs <;> rfl

/-- Indicator of a non-target step where `M₀ ≤ stepExploreCount`. -/
def stepExcessInd {Ω S A : Type*} [Fintype A] (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (H M₀ : ℕ) (ι : ℝ) (k h : ℕ) (ω : Ω) : ℝ :=
  stepNonTargetInd tr πDag k h ω - stepExploreInd tr πDag H M₀ ι k h ω

lemma stepExcessInd_def {Ω S A : Type*} [Fintype A] (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (H M₀ : ℕ) (ι : ℝ) (k h : ℕ) (ω : Ω) :
    stepExcessInd tr πDag H M₀ ι k h ω =
      stepNonTargetInd tr πDag k h ω - stepExploreInd tr πDag H M₀ ι k h ω := by rfl

/-- Indicator `\mathbf{1}(a_h^k ≠ \pi_h^\dag(s_h^k) ∧ \widetilde{a}_h^k ≠ \pi_h^\dag(s_h^k))`
of an exploratory LCB-H poisoning attack step. -/
def stepAttackInd {Ω S A : Type*} (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (k h : ℕ) (ω : Ω) : ℝ := by
  classical
  exact if tr.agentAct k h ω ≠ πDag h (tr.state k h ω) ∧
      tr.envAct k h ω ≠ πDag h (tr.state k h ω) then 1 else 0

lemma stepAttackInd_def {Ω S A : Type*} [DecidableEq A] (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (k h : ℕ) (ω : Ω) :
    stepAttackInd tr πDag k h ω =
      if tr.agentAct k h ω ≠ πDag h (tr.state k h ω) ∧
        tr.envAct k h ω ≠ πDag h (tr.state k h ω) then 1 else 0 := by
  simp only [stepAttackInd]; split_ifs <;> rfl

/-- Low-count exploration compensator `(2 / H) * B_0(N)` truncated at `2` on non-target steps
with `stepExploreCount < M₀`. -/
def stepBonus {Ω S A : Type*} [Fintype A] (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (H M₀ : ℕ) (ι : ℝ) (k h : ℕ) (ω : Ω) : ℝ :=
  stepExploreInd tr πDag H M₀ ι k h ω *
    min (2 : ℝ) ((2 / (H : ℝ)) * lcbRadius H 0 ι (stepExploreCount tr πDag H ι k h ω))

lemma stepBonus_def {Ω S A : Type*} [Fintype A] (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (H M₀ : ℕ) (ι : ℝ) (k h : ℕ) (ω : Ω) :
    stepBonus tr πDag H M₀ ι k h ω =
      stepExploreInd tr πDag H M₀ ι k h ω *
        min (2 : ℝ) ((2 / (H : ℝ)) * lcbRadius H 0 ι (stepExploreCount tr πDag H ι k h ω)) := by
  rfl

/-- Sum of realized one-step advantage gaps along episode `k` in `lcbEpisodeMDP`. -/
def lcbAdvSum {Ω S A : Type*} [Fintype S] [Fintype A] (M : EpisodicMDP S A)
    (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A) (ι : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ h ∈ Finset.range M.horizon,
    (detValue (lcbEpisodeMDP M tr πDag ι k ω) πDag h (tr.state k h ω) -
      detActionVal (lcbEpisodeMDP M tr πDag ι k ω) πDag h (tr.state k h ω) (tr.agentAct k h ω))

lemma lcbAdvSum_def {Ω S A : Type*} [Fintype S] [Fintype A] (M : EpisodicMDP S A)
    (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A) (ι : ℝ) (k : ℕ) (ω : Ω) :
    lcbAdvSum M tr πDag ι k ω =
      ∑ h ∈ Finset.range M.horizon,
        (detValue (lcbEpisodeMDP M tr πDag ι k ω) πDag h (tr.state k h ω) -
          detActionVal (lcbEpisodeMDP M tr πDag ι k ω) πDag h
            (tr.state k h ω) (tr.agentAct k h ω)) := by rfl

/-- Episode-`k` expected regret increment in `lcbEpisodeMDP` relative to `detValue πDag`. -/
def lcbRegInc {Ω S A : Type*} [Fintype S] [Fintype A] (M : EpisodicMDP S A)
    (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A) (ι : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  detValue (lcbEpisodeMDP M tr πDag ι k ω) πDag 0 (tr.state k 0 ω) -
    stochValue (lcbEpisodeMDP M tr πDag ι k ω) (tr.agentPolicy k ω) 0 (tr.state k 0 ω)

lemma lcbRegInc_def {Ω S A : Type*} [Fintype S] [Fintype A] (M : EpisodicMDP S A)
    (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A) (ι : ℝ) (k : ℕ) (ω : Ω) :
    lcbRegInc M tr πDag ι k ω =
      detValue (lcbEpisodeMDP M tr πDag ι k ω) πDag 0 (tr.state k 0 ω) -
        stochValue (lcbEpisodeMDP M tr πDag ι k ω) (tr.agentPolicy k ω) 0
          (tr.state k 0 ω) := by rfl

/-- Episode sum of low-count exploration bonuses `stepBonus` over steps `h < H`. -/
def epBonus {Ω S A : Type*} [Fintype A] (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (H M₀ : ℕ) (ι : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ h ∈ Finset.range H, stepBonus tr πDag H M₀ ι k h ω

lemma epBonus_def {Ω S A : Type*} [Fintype A] (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (H M₀ : ℕ) (ι : ℝ) (k : ℕ) (ω : Ω) :
    epBonus tr πDag H M₀ ι k ω = ∑ h ∈ Finset.range H, stepBonus tr πDag H M₀ ι k h ω := by
  rfl

/-- Clamped conditional expectation of `epBonus` given `epFiltration ℱ H k` in `[0, 2 H]`. -/
def epCondBonus {Ω S A : Type*} [Fintype A] {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (H M₀ : ℕ) (ι : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  min (2 * (H : ℝ)) (max 0 (μ[epBonus tr πDag H M₀ ι k | epFiltration ℱ H k] ω))

lemma epCondBonus_def {Ω S A : Type*} [Fintype A] {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (H M₀ : ℕ) (ι : ℝ) (k : ℕ) (ω : Ω) :
    epCondBonus μ ℱ tr πDag H M₀ ι k ω =
      min (2 * (H : ℝ)) (max 0 (μ[epBonus tr πDag H M₀ ι k | epFiltration ℱ H k] ω)) := by rfl

section Measurability

variable {Ω S A : Type*} [Fintype S] [Fintype A] {mΩ : MeasurableSpace Ω}
  {M : EpisodicMDP S A} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {K : ℕ}
  {tr : EpisodicRollout Ω S A}

omit [Fintype S] [Fintype A] in
lemma lcbVisitCount_le_ep (tr : EpisodicRollout Ω S A) (k h : ℕ) (s : S) (a : A)
    (ω : Ω) : lcbVisitCount tr k h s a ω ≤ k := by
  classical
  rw [lcbVisitCount_def]
  calc ∑ k' ∈ Finset.range k,
          (if tr.state k' h ω = s ∧ tr.envAct k' h ω = a then (1 : ℕ) else 0)
      ≤ ∑ _ ∈ Finset.range k, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
    _ = k := by simp

lemma measurableSet_lcbGoodPrefix (hM : IsPoisonedExecution M μ ℱ K tr)
    (πDag : DetPolicy S A) (ι : ℝ) {k : ℕ} (hk : k ≤ K) :
    MeasurableSet[ℱ (epStartIdx M.horizon k)] {ω | lcbGoodPrefix M tr πDag ι k ω} := by
  classical
  have heq : {ω | lcbGoodPrefix M tr πDag ι k ω} =
      ⋂ k' ∈ Finset.range (k + 1), ⋂ h ∈ Finset.range M.horizon, ⋂ s : S, ⋂ a : A,
        ⋃ t ∈ Finset.range (k' + 1), {ω | lcbVisitCount tr k' h s a ω = t} ∩
          (if t = 0 then Set.univ
          else {ω | |lcbQHat tr πDag M.horizon k' h s a ω - detActionVal M πDag h s a| ≤
            lcbRadius M.horizon h ι t}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, lcbGoodPrefix, Set.mem_iInter, Finset.mem_range,
      Nat.lt_succ_iff, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hω k' hk' h hh s a ↦
        ⟨lcbVisitCount tr k' h s a ω, lcbVisitCount_le_ep tr k' h s a ω, rfl, ?_⟩,
      fun hω k' hk' h hh s a hpos ↦ ?_⟩
    · split_ifs with h0
      · exact Set.mem_univ _
      · exact hω k' hk' h hh s a (Nat.pos_of_ne_zero h0)
    · obtain ⟨t, _, ht, hmem⟩ := hω k' hk' h hh s a
      subst ht; simpa [Nat.pos_iff_ne_zero.mp hpos] using hmem
  rw [heq]
  refine MeasurableSet.biInter (Finset.range (k + 1)).countable_toSet fun k' hk' ↦
    MeasurableSet.biInter (Finset.range M.horizon).countable_toSet fun h hh ↦
      MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun a ↦
        MeasurableSet.biUnion (Finset.range (k' + 1)).countable_toSet fun t _ ↦ ?_
  have hk'k : k' ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
  have hhH : h < M.horizon := Finset.mem_range.mp hh
  have hmono : ℱ (epStartIdx M.horizon k') ≤ ℱ (epStartIdx M.horizon k) :=
    ℱ.mono (by simp only [epStartIdx_def]; gcongr)
  refine (hmono _ (hM.measurableSet_lcbVisitCount_eq (hk'k.trans hk) hhH s a t)).inter ?_
  split_ifs
  · exact MeasurableSet.univ
  · have hQ := (hM.stronglyMeasurable_lcbQHat πDag (hk'k.trans hk) hhH s a).mono hmono
    exact measurableSet_le ((hQ.sub stronglyMeasurable_const).norm.measurable) measurable_const

lemma stronglyMeasurable_goodEpInd (hM : IsPoisonedExecution M μ ℱ K tr)
    (πDag : DetPolicy S A) (ι : ℝ) {k : ℕ} (hk : k ≤ K) :
    StronglyMeasurable[epFiltration ℱ M.horizon k] (goodEpInd M tr πDag ι k) := by
  classical
  rw [epFiltration_apply, show goodEpInd M tr πDag ι k =
      {ω | lcbGoodPrefix M tr πDag ι k ω}.indicator (fun _ ↦ (1 : ℝ)) by
    ext ω; simp [goodEpInd, Set.indicator_apply]]
  exact stronglyMeasurable_const.indicator (measurableSet_lcbGoodPrefix hM πDag ι hk)

private lemma stronglyMeasurable_stepFn (hM : IsPoisonedExecution M μ ℱ K tr)
    (πDag : DetPolicy S A) (ι : ℝ) {k : ℕ} (hk : k < K) {h : ℕ} (hh : h < M.horizon)
    (F : S → A → ℕ → ℝ) :
    StronglyMeasurable[ℱ (agentIdx M.horizon k h)]
      (fun ω ↦ F (tr.state k h ω) (tr.agentAct k h ω)
        (stepExploreCount tr πDag M.horizon ι k h ω)) := by
  let m := ℱ (agentIdx M.horizon k h)
  have hm_ep : ℱ (epStartIdx M.horizon k) ≤ m := ℱ.mono (epStartIdx_le_agentIdx M.horizon k h)
  let φ : Ω → S × A × A × Fin (k + 1) := fun ω ↦
    (tr.state k h ω, tr.agentAct k h ω, lcbExploreAct tr πDag M.horizon ι k h (tr.state k h ω) ω,
      ⟨stepExploreCount tr πDag M.horizon ι k h ω,
        Nat.lt_succ_of_le (lcbVisitCount_le_ep tr k h _ _ ω)⟩)
  have hφ : ∀ p : S × A × A × Fin (k + 1), MeasurableSet[m] {ω | φ ω = p} := by
    rintro ⟨s, a, u, ⟨t, ht⟩⟩
    have heq : {ω | φ ω = (s, a, u, ⟨t, ht⟩)} =
        {ω | tr.state k h ω = s} ∩ {ω | tr.agentAct k h ω = a} ∩
          {ω | lcbExploreAct tr πDag M.horizon ι k h s ω = u} ∩
          {ω | lcbVisitCount tr k h s u ω = t} := by
      ext ω
      simp only [φ, Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.ext_iff, Fin.ext_iff,
        stepExploreCount]
      refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ?_, fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ?_⟩
      · subst h1; refine ⟨⟨⟨rfl, h2⟩, h3⟩, ?_⟩; rwa [← h3]
      · refine ⟨h1, h2, ?_, ?_⟩
        · rw [h1]; exact h3
        · rw [h1, h3]; exact h4
    rw [heq]
    have hs := ℱ.mono (stateIdx_le_agentIdx M.horizon k h) _ (hM.state_meas k hk h hh s)
    exact ((hs.inter (hM.agentAct_meas k hk h hh a)).inter
      (hm_ep _ (hM.measurableSet_lcbExploreAct_eq πDag ι hk.le hh s u))).inter
      (hm_ep _ (hM.measurableSet_lcbVisitCount_eq hk.le hh s u t))
  exact stronglyMeasurable_comp_of_finite hφ fun p ↦ F p.1 p.2.1 p.2.2.2.1

lemma stronglyMeasurable_stepExploreInd (hM : IsPoisonedExecution M μ ℱ K tr)
    (πDag : DetPolicy S A) (M₀ : ℕ) (ι : ℝ) {k : ℕ} (hk : k < K) {h : ℕ} (hh : h < M.horizon) :
    StronglyMeasurable[ℱ (agentIdx M.horizon k h)]
      (stepExploreInd tr πDag M.horizon M₀ ι k h) := by
  classical
  have heq : stepExploreInd tr πDag M.horizon M₀ ι k h = fun ω ↦
      if tr.agentAct k h ω ≠ πDag h (tr.state k h ω) ∧
        stepExploreCount tr πDag M.horizon ι k h ω < M₀ then (1 : ℝ) else 0 := by
    ext ω; rw [stepExploreInd_def]
  rw [heq]
  exact stronglyMeasurable_stepFn hM πDag ι hk hh
    fun s a t ↦ if a ≠ πDag h s ∧ t < M₀ then (1 : ℝ) else 0

lemma stronglyMeasurable_stepNonTargetInd (hM : IsPoisonedExecution M μ ℱ K tr)
    (πDag : DetPolicy S A) {k : ℕ} (hk : k < K) {h : ℕ} (hh : h < M.horizon) :
    StronglyMeasurable[ℱ (agentIdx M.horizon k h)] (stepNonTargetInd tr πDag k h) := by
  classical
  have heq : stepNonTargetInd tr πDag k h = fun ω ↦
      if tr.agentAct k h ω ≠ πDag h (tr.state k h ω) then (1 : ℝ) else 0 := by
    ext ω; rw [stepNonTargetInd_def]
  rw [heq]
  exact stronglyMeasurable_stepFn hM πDag 0 hk hh
    fun s a _ ↦ if a ≠ πDag h s then (1 : ℝ) else 0

lemma stronglyMeasurable_stepBonus (hM : IsPoisonedExecution M μ ℱ K tr)
    (πDag : DetPolicy S A) (M₀ : ℕ) (ι : ℝ) {k : ℕ} (hk : k < K) {h : ℕ} (hh : h < M.horizon) :
    StronglyMeasurable[ℱ (agentIdx M.horizon k h)]
      (stepBonus tr πDag M.horizon M₀ ι k h) := by
  classical
  have heq : stepBonus tr πDag M.horizon M₀ ι k h = fun ω ↦
      (if tr.agentAct k h ω ≠ πDag h (tr.state k h ω) ∧
          stepExploreCount tr πDag M.horizon ι k h ω < M₀ then (1 : ℝ) else 0) *
        min (2 : ℝ) ((2 / (M.horizon : ℝ)) *
          lcbRadius M.horizon 0 ι (stepExploreCount tr πDag M.horizon ι k h ω)) := by
    ext ω; rw [stepBonus_def, stepExploreInd_def]
  rw [heq]
  exact stronglyMeasurable_stepFn hM πDag ι hk hh
    fun s a t ↦ (if a ≠ πDag h s ∧ t < M₀ then (1 : ℝ) else 0) *
      min (2 : ℝ) ((2 / (M.horizon : ℝ)) * lcbRadius M.horizon 0 ι t)

lemma stronglyMeasurable_stepAttackInd (hM : IsPoisonedExecution M μ ℱ K tr)
    (πDag : DetPolicy S A) {k : ℕ} (hk : k < K) {h : ℕ} (hh : h < M.horizon) :
    StronglyMeasurable[ℱ (actIdx M.horizon k h)] (stepAttackInd tr πDag k h) := by
  classical
  let mAc := ℱ (actIdx M.horizon k h)
  have hs : ∀ s : S, MeasurableSet[mAc] {ω | tr.state k h ω = s} := fun s ↦
    ℱ.mono ((stateIdx_le_agentIdx M.horizon k h).trans (agentIdx_le_actIdx M.horizon k h)) _
      (hM.state_meas k hk h hh s)
  have ha : ∀ a : A, MeasurableSet[mAc] {ω | tr.agentAct k h ω = a} := fun a ↦
    ℱ.mono (agentIdx_le_actIdx M.horizon k h) _ (hM.agentAct_meas k hk h hh a)
  have hp : ∀ p : S × A × A, MeasurableSet[mAc]
      {ω | (tr.state k h ω, tr.agentAct k h ω, tr.envAct k h ω) = p} := by
    rintro ⟨s, a, ã⟩
    rw [show {ω | (tr.state k h ω, tr.agentAct k h ω, tr.envAct k h ω) = (s, a, ã)} =
        {ω | tr.state k h ω = s} ∩ ({ω | tr.agentAct k h ω = a} ∩
          {ω | tr.envAct k h ω = ã}) by ext ω; simp [Prod.ext_iff]]
    exact (hs s).inter ((ha a).inter (hM.envAct_meas k hk h hh ã))
  have heq : stepAttackInd tr πDag k h = fun ω ↦
      if tr.agentAct k h ω ≠ πDag h (tr.state k h ω) ∧
        tr.envAct k h ω ≠ πDag h (tr.state k h ω) then (1 : ℝ) else 0 := by
    ext ω; rw [stepAttackInd_def]
  rw [heq]
  exact stronglyMeasurable_comp_of_finite hp
    fun p ↦ if p.2.1 ≠ πDag h p.1 ∧ p.2.2 ≠ πDag h p.1 then (1 : ℝ) else 0

lemma condExp_stepAttackInd [IsProbabilityMeasure μ] [Nonempty A]
    {πDag : DetPolicy S A} (hπ : IsTargetPolicy M πDag) {p : ℝ}
    (hatt : IsLCBHAttack M πDag p μ ℱ K tr) {k : ℕ} (hk : k < K) {h : ℕ} (hh : h < M.horizon) :
    μ[stepAttackInd tr πDag k h | ℱ (agentIdx M.horizon k h)] =ᵐ[μ]
      fun ω ↦ (1 / (M.horizon : ℝ)) * stepNonTargetInd tr πDag k h ω := by
  classical
  let mAg := ℱ (agentIdx M.horizon k h)
  have hmAc : ℱ (actIdx M.horizon k h) ≤ mΩ := ℱ.le _
  let ι := lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p
  have hsAg : ∀ s : S, MeasurableSet[mAg] {ω | tr.state k h ω = s} := fun s ↦
    ℱ.mono (stateIdx_le_agentIdx M.horizon k h) _ (hatt.exec.state_meas k hk h hh s)
  let coeff : A → Ω → ℝ := fun u ω ↦
    if tr.agentAct k h ω ≠ πDag h (tr.state k h ω) ∧ u ≠ πDag h (tr.state k h ω) then 1 else 0
  let term : A → Ω → ℝ := fun u ω ↦
    {ω' | tr.envAct k h ω' = u}.indicator (fun _ ↦ (1 : ℝ)) ω * coeff u ω
  have heq : stepAttackInd tr πDag k h = ∑ u : A, term u := by
    ext ω
    simp only [stepAttackInd, term, coeff, Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_eq_single (tr.envAct k h ω)]
    · simp
    · intro u _ hu; simp [hu.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hsm_c : ∀ u : A, StronglyMeasurable[mAg] (coeff u) := fun u ↦
    stronglyMeasurable_comp₂_of_finite hsAg (hatt.exec.agentAct_meas k hk h hh)
      fun s a ↦ if a ≠ πDag h s ∧ u ≠ πDag h s then (1 : ℝ) else 0
  have hint_t : ∀ u : A, Integrable (term u) μ := fun u ↦ by
    refine Integrable.of_bound ((((stronglyMeasurable_const.indicator
      (hatt.exec.envAct_meas k hk h hh u)).mono hmAc).mul
      ((hsm_c u).mono (ℱ.le _))).aestronglyMeasurable) 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |{ω' | tr.envAct k h ω' = u}.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> norm_num
    have h2 : |coeff u ω| ≤ 1 := by dsimp only [coeff]; split_ifs <;> norm_num
    nlinarith [abs_nonneg (coeff u ω)]
  rw [heq]
  have hsum_ce := condExp_finsetSum (s := (Finset.univ : Finset A)) (m := mAg) (μ := μ)
    fun u _ ↦ hint_t u
  have hterm : ∀ u : A, μ[term u | mAg] =ᵐ[μ] fun ω ↦
      (if tr.agentAct k h ω = πDag h (tr.state k h ω) then
        (if u = πDag h (tr.state k h ω) then 1 else 0)
      else (if u = πDag h (tr.state k h ω) then 1 - 1 / (M.horizon : ℝ) else 0) +
        (if u = lcbExploreAct tr πDag M.horizon ι k h (tr.state k h ω) ω then
          1 / (M.horizon : ℝ) else 0)) * coeff u ω := fun u ↦ by
    have hpull := condExp_mul_of_stronglyMeasurable_right (hsm_c u) (hint_t u)
      ((integrable_const (1 : ℝ)).indicator (hmAc _ (hatt.exec.envAct_meas k hk h hh u)))
    filter_upwards [hpull, hatt.envAct_condExp k hk h hh u] with ω hp hce
    change μ[({ω' | tr.envAct k h ω' = u}.indicator (fun _ ↦ (1 : ℝ))) * coeff u | mAg] ω = _
    rw [hp, Pi.mul_apply, hce]
  have hall := (ae_ball_iff (Finset.countable_toSet (Finset.univ : Finset A))).mpr
    fun u _ ↦ hterm u
  filter_upwards [hsum_ce, hall] with ω hsc hω
  rw [hsc, Finset.sum_apply, Finset.sum_congr rfl fun u _ ↦ hω u (Finset.mem_univ u)]
  by_cases hact : tr.agentAct k h ω = πDag h (tr.state k h ω)
  · simp [stepNonTargetInd, coeff, hact]
  · have hne := lcbExploreAct_ne_target hπ tr ι k hh (tr.state k h ω) ω
    simp only [stepNonTargetInd, hact, ne_eq, not_false_eq_true, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (lcbExploreAct tr πDag M.horizon ι k h (tr.state k h ω) ω)]
    · simp [coeff, hact, hne]
    · intro u _ hu
      by_cases hu_pi : u = πDag h (tr.state k h ω)
      · simp [coeff, hu_pi]
      · simp [coeff, hu, hu_pi]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

lemma condExp_stepAttackInd_mul [IsProbabilityMeasure μ] [Nonempty A]
    {πDag : DetPolicy S A} (hπ : IsTargetPolicy M πDag) {p : ℝ}
    (hatt : IsLCBHAttack M πDag p μ ℱ K tr) {k : ℕ} (hk : k < K) {h : ℕ} (hh : h < M.horizon)
    {W : Ω → ℝ} {B : ℝ} (hW_sm : StronglyMeasurable[ℱ (agentIdx M.horizon k h)] W)
    (hW_bdd : ∀ ω, |W ω| ≤ B) (hW_supp : ∀ ω, stepNonTargetInd tr πDag k h ω * W ω = W ω) :
    μ[fun ω ↦ stepAttackInd tr πDag k h ω * W ω | ℱ (agentIdx M.horizon k h)] =ᵐ[μ]
      fun ω ↦ (1 / (M.horizon : ℝ)) * W ω := by
  have hY_int : Integrable (stepAttackInd tr πDag k h) μ := by
    refine Integrable.of_bound ((stronglyMeasurable_stepAttackInd hatt.exec πDag hk hh).mono
      (ℱ.le _)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    dsimp only [stepAttackInd]; rw [Real.norm_eq_abs]; split_ifs <;> norm_num
  have hYW_int : Integrable (fun ω ↦ stepAttackInd tr πDag k h ω * W ω) μ := by
    refine Integrable.of_bound ((((stronglyMeasurable_stepAttackInd hatt.exec πDag hk hh).mono
      (ℱ.le _)).mul (hW_sm.mono (ℱ.le _))).aestronglyMeasurable) (max B 0) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hY1 : |stepAttackInd tr πDag k h ω| ≤ 1 := by
      dsimp only [stepAttackInd]; split_ifs <;> norm_num
    exact (mul_le_mul hY1 ((hW_bdd ω).trans (le_max_left _ _)) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hpull := condExp_mul_of_stronglyMeasurable_right hW_sm hYW_int hY_int
  filter_upwards [hpull, condExp_stepAttackInd hπ hatt hk hh] with ω hp hY
  change μ[stepAttackInd tr πDag k h * W | ℱ (agentIdx M.horizon k h)] ω = _
  rw [hp, Pi.mul_apply, hY, mul_assoc, hW_supp ω]

lemma stronglyMeasurable_lcbAdvSum (hM : IsPoisonedExecution M μ ℱ K tr)
    (πDag : DetPolicy S A) (ι : ℝ) {k : ℕ} (hk : k < K) (hH : 0 < M.horizon) :
    StronglyMeasurable[epFiltration ℱ M.horizon (k + 1)] (lcbAdvSum M tr πDag ι k) := by
  classical
  rw [epFiltration_apply]
  have heq : lcbAdvSum M tr πDag ι k = ∑ h ∈ Finset.range M.horizon, fun ω ↦
      if tr.agentAct k h ω = πDag h (tr.state k h ω) then 0
      else (1 / (M.horizon : ℝ)) * (detValue M πDag h (tr.state k h ω) -
        detActionVal M πDag h (tr.state k h ω)
          (lcbExploreAct tr πDag M.horizon ι k h (tr.state k h ω) ω)) := by
    ext ω; simp only [lcbAdvSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    exact advantage_lcbEpisodeMDP_eq M tr πDag ι k hH (Finset.mem_range.mp hh) _ _ ω
  rw [heq]
  refine Finset.stronglyMeasurable_sum _ fun h hh ↦ ?_
  have hhH := Finset.mem_range.mp hh
  let m := ℱ (epStartIdx M.horizon (k + 1))
  have hm_ep : ℱ (epStartIdx M.horizon k) ≤ m :=
    ℱ.mono (by simp only [epStartIdx_def]; gcongr; omega)
  have hm_next : nextIdx M.horizon k h ≤ epStartIdx M.horizon (k + 1) :=
    nextIdx_le_epStartIdx_succ M.horizon k hhH
  let φ : Ω → S × A × A := fun ω ↦
    (tr.state k h ω, tr.agentAct k h ω, lcbExploreAct tr πDag M.horizon ι k h (tr.state k h ω) ω)
  have hφ : ∀ p : S × A × A, MeasurableSet[m] {ω | φ ω = p} := by
    rintro ⟨s, a, u⟩
    have heq' : {ω | φ ω = (s, a, u)} =
        {ω | tr.state k h ω = s} ∩ {ω | tr.agentAct k h ω = a} ∩
          {ω | lcbExploreAct tr πDag M.horizon ι k h s ω = u} := by
      ext ω; simp only [φ, Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.ext_iff]
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ?_⟩
      · subst h1; exact ⟨⟨rfl, h2⟩, h3⟩
      · exact ⟨h1, h2, by rw [h1]; exact h3⟩
    rw [heq']
    have hs := ℱ.mono ((stateIdx_le_agentIdx M.horizon k h).trans
      ((agentIdx_le_actIdx M.horizon k h).trans ((actIdx_le_nextIdx M.horizon k h).trans hm_next)))
      _ (hM.state_meas k hk h hhH s)
    have ha := ℱ.mono ((agentIdx_le_actIdx M.horizon k h).trans
      ((actIdx_le_nextIdx M.horizon k h).trans hm_next)) _ (hM.agentAct_meas k hk h hhH a)
    exact (hs.inter ha).inter (hm_ep _ (hM.measurableSet_lcbExploreAct_eq πDag ι hk.le hhH s u))
  exact stronglyMeasurable_comp_of_finite hφ fun p ↦
    if p.2.1 = πDag h p.1 then 0
    else (1 / (M.horizon : ℝ)) * (detValue M πDag h p.1 - detActionVal M πDag h p.1 p.2.2)

lemma stronglyMeasurable_lcbRegInc (hM : IsPoisonedExecution M μ ℱ K tr)
    (πDag : DetPolicy S A) (ι : ℝ) {k : ℕ} (hk : k < K) (hH : 0 < M.horizon) :
    StronglyMeasurable[epFiltration ℱ M.horizon k] (lcbRegInc M tr πDag ι k) := by
  classical
  rw [epFiltration_apply]
  obtain ⟨hrew_m, htr_m⟩ := hM.stronglyMeasurable_lcbEpisodeMDP πDag ι hk hH
  have hstoch : ∀ m ≤ M.horizon, ∀ s : S,
      StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
        (fun ω ↦ stochValue (lcbEpisodeMDP M tr πDag ι k ω) (tr.agentPolicy k ω) m s) := by
    intro m hm
    suffices ∀ d j : ℕ, M.horizon - j ≤ d → j ≤ M.horizon → ∀ s : S,
        StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
          (fun ω ↦ stochValue (lcbEpisodeMDP M tr πDag ι k ω) (tr.agentPolicy k ω) j s) from
      this (M.horizon - m) m le_rfl hm
    intro d
    induction d with
    | zero =>
      intro j _ hj s; obtain rfl : j = M.horizon := by omega
      rw [show (fun ω ↦ stochValue (lcbEpisodeMDP M tr πDag ι k ω) (tr.agentPolicy k ω)
          M.horizon s) = fun _ ↦ 0 by
        ext ω; exact stochValue_of_le _ _ (lcbEpisodeMDP_horizon _ _ _ _ _ _).le s]
      exact stronglyMeasurable_const
    | succ d ih =>
      intro j _ hj s
      by_cases hjlt : j < M.horizon
      · rw [show (fun ω ↦ stochValue (lcbEpisodeMDP M tr πDag ι k ω) (tr.agentPolicy k ω) j s) =
            fun ω ↦ ∑ a : A, (tr.agentPolicy k ω j s a).toReal *
              ((lcbEpisodeMDP M tr πDag ι k ω).rewardMean j s a +
                ∑ s' : S, ((lcbEpisodeMDP M tr πDag ι k ω).transition j s a s').toReal *
                  stochValue (lcbEpisodeMDP M tr πDag ι k ω) (tr.agentPolicy k ω) (j + 1) s') by
          ext ω; rw [stochValue_eq_sum_stochActionVal]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [stochActionVal_of_lt _ _ (by rw [lcbEpisodeMDP_horizon]; exact hjlt),
            expectedNextVal_def]]
        exact Finset.stronglyMeasurable_fun_sum _ fun a _ ↦
          (hM.policy_meas k hk j hjlt s a).mul ((hrew_m j hjlt s a).add
            (Finset.stronglyMeasurable_fun_sum _ fun s' _ ↦
              (htr_m j hjlt s a s').mul (ih (j + 1) (by omega) hjlt s')))
      · obtain rfl : j = M.horizon := by omega
        rw [show (fun ω ↦ stochValue (lcbEpisodeMDP M tr πDag ι k ω) (tr.agentPolicy k ω)
            M.horizon s) = fun _ ↦ 0 by
          ext ω; exact stochValue_of_le _ _ (lcbEpisodeMDP_horizon _ _ _ _ _ _).le s]
        exact stronglyMeasurable_const
  have hs : ∀ s : S, MeasurableSet[ℱ (epStartIdx M.horizon k)] {ω | tr.state k 0 ω = s} :=
    fun s ↦ by rw [epStartIdx_eq_stateIdx_zero]; exact hM.state_meas k hk 0 hH s
  have h1 : StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
      (fun ω ↦ detValue (lcbEpisodeMDP M tr πDag ι k ω) πDag 0 (tr.state k 0 ω)) := by
    rw [show (fun ω ↦ detValue (lcbEpisodeMDP M tr πDag ι k ω) πDag 0 (tr.state k 0 ω)) =
        fun ω ↦ detValue M πDag 0 (tr.state k 0 ω) by
      ext ω; exact detValue_lcbEpisodeMDP_target M tr πDag ι k 0 _ ω]
    exact stronglyMeasurable_comp_of_finite hs (fun s ↦ detValue M πDag 0 s)
  have h2 : StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
      (fun ω ↦ stochValue (lcbEpisodeMDP M tr πDag ι k ω) (tr.agentPolicy k ω) 0
        (tr.state k 0 ω)) := by
    rw [show (fun ω ↦ stochValue (lcbEpisodeMDP M tr πDag ι k ω) (tr.agentPolicy k ω) 0
          (tr.state k 0 ω)) =
        ∑ s : S, {ω | tr.state k 0 ω = s}.indicator
          (fun ω ↦ stochValue (lcbEpisodeMDP M tr πDag ι k ω) (tr.agentPolicy k ω) 0 s) by
      ext ω; simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq]
      rw [Finset.sum_eq_single (tr.state k 0 ω) (fun s _ hne ↦ by simp [hne.symm])
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
      simp]
    exact Finset.stronglyMeasurable_sum _ fun s _ ↦
      (hstoch 0 (Nat.zero_le _) s).indicator (hs s)
  exact h1.sub h2

lemma stronglyMeasurable_epBonus (hM : IsPoisonedExecution M μ ℱ K tr)
    (πDag : DetPolicy S A) (M₀ : ℕ) (ι : ℝ) {k : ℕ} (hk : k < K) :
    StronglyMeasurable[epFiltration ℱ M.horizon (k + 1)] (epBonus tr πDag M.horizon M₀ ι k) := by
  rw [epFiltration_apply, show epBonus tr πDag M.horizon M₀ ι k =
      ∑ h ∈ Finset.range M.horizon, stepBonus tr πDag M.horizon M₀ ι k h by ext ω; simp [epBonus]]
  exact Finset.stronglyMeasurable_sum _ fun h hh ↦
    (stronglyMeasurable_stepBonus hM πDag M₀ ι hk (Finset.mem_range.mp hh)).mono
      (ℱ.mono ((agentIdx_le_actIdx M.horizon k h).trans ((actIdx_le_nextIdx M.horizon k h).trans
        (nextIdx_le_epStartIdx_succ M.horizon k (Finset.mem_range.mp hh)))))

omit [Fintype S] in
lemma stronglyMeasurable_epCondBonus (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (H M₀ : ℕ) (ι : ℝ) (k : ℕ) :
    StronglyMeasurable[epFiltration ℱ H k] (epCondBonus μ ℱ tr πDag H M₀ ι k) := by
  let _ : MeasurableSpace Ω := epFiltration ℱ H k
  exact stronglyMeasurable_const.inf
    (stronglyMeasurable_const.sup (stronglyMeasurable_condExp (μ := μ)))

end Measurability

end StepIndicators

/-! ### Elementary Bounds, Radius Helpers, and Conditional Bonus Identities -/

section Helpers

/-- Lower confidence radius `lcbRadius H h ι t` is always nonnegative. -/
lemma lcbRadius_nonneg (H h : ℕ) (ι : ℝ) (t : ℕ) : 0 ≤ lcbRadius H h ι t := by
  by_cases ht : t = 0
  · subst ht; rw [lcbRadius_zero]; exact Nat.cast_nonneg _
  · rw [lcbRadius_of_pos _ _ _ (Nat.pos_of_ne_zero ht)]; positivity

/-- Monotonicity of `lcbRadius` in step `h`: `lcbRadius H h ι t ≤ lcbRadius H 0 ι t`. -/
lemma lcbRadius_le_zero (H h : ℕ) (ι : ℝ) (t : ℕ) :
    lcbRadius H h ι t ≤ lcbRadius H 0 ι t := by
  by_cases ht : t = 0
  · subst ht; simp [lcbRadius_zero]
  · rw [lcbRadius_of_pos _ _ _ (Nat.pos_of_ne_zero ht),
      lcbRadius_of_pos _ _ _ (Nat.pos_of_ne_zero ht)]
    have hle : ((H - 1 - h : ℕ) : ℝ) ≤ ((H - 1 - 0 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le (H - 1) h
    have hexp : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    gcongr

/-- Upper bound `lcbRadius H 0 ι t ≤ exp 1 * H * √(2 * ι / t)` for `0 < H` and `0 < t`. -/
lemma lcbRadius_zero_le_mul_horizon {H : ℕ} (hH : 0 < H) {ι : ℝ} {t : ℕ} (ht : 0 < t) :
    lcbRadius H 0 ι t ≤ Real.exp 1 * (H : ℝ) * Real.sqrt (2 * ι / (t : ℝ)) := by
  rw [lcbRadius_of_pos H 0 ι ht]
  have h1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hcast : ((H - 1 - 0 : ℕ) : ℝ) = (H : ℝ) - 1 := by
    rw [Nat.sub_zero, Nat.cast_sub hH, Nat.cast_one]
  have hcoeff : Real.exp 1 * ((H - 1 - 0 : ℕ) : ℝ) + 1 ≤ Real.exp 1 * (H : ℝ) := by
    rw [hcast]; nlinarith
  exact mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)

/-- Step exploration bonuses `stepBonus` lie pointwise in `[0, 2]`. -/
lemma stepBonus_mem_Icc {Ω S A : Type*} [Fintype A] (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (H M₀ : ℕ) (ι : ℝ) (k h : ℕ) (ω : Ω) :
    stepBonus tr πDag H M₀ ι k h ω ∈ Set.Icc (0 : ℝ) 2 := by
  dsimp only [stepBonus, stepExploreInd]
  have hmin : min (2 : ℝ) ((2 / (H : ℝ)) * lcbRadius H 0 ι
      (stepExploreCount tr πDag H ι k h ω)) ∈ Set.Icc (0 : ℝ) 2 :=
    ⟨le_min zero_le_two (mul_nonneg (by positivity) (lcbRadius_nonneg H 0 ι _)), min_le_left _ _⟩
  split_ifs
  · simpa using hmin
  · simp

/-- Episode exploration bonuses `epBonus` lie pointwise in `[0, 2 H]`. -/
lemma epBonus_mem_Icc {Ω S A : Type*} [Fintype A] (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (H M₀ : ℕ) (ι : ℝ) (k : ℕ) (ω : Ω) :
    epBonus tr πDag H M₀ ι k ω ∈ Set.Icc 0 (2 * (H : ℝ)) := by
  dsimp only [epBonus]
  refine ⟨Finset.sum_nonneg fun h _ ↦ (stepBonus_mem_Icc tr πDag H M₀ ι k h ω).1, ?_⟩
  calc ∑ h ∈ Finset.range H, stepBonus tr πDag H M₀ ι k h ω
      ≤ ∑ _ ∈ Finset.range H, (2 : ℝ) :=
        Finset.sum_le_sum fun h _ ↦ (stepBonus_mem_Icc tr πDag H M₀ ι k h ω).2
    _ = 2 * (H : ℝ) := by simp; ring

/-- Conditional expectation `μ[epBonus ... k | epFiltration ℱ H k]` agrees almost surely with
`epCondBonus`. -/
lemma condExp_epBonus_eq {Ω S A : Type*} [Fintype S] [Fintype A]
    {mΩ : MeasurableSpace Ω} {M : EpisodicMDP S A} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {K : ℕ} {tr : EpisodicRollout Ω S A}
    (hM : IsPoisonedExecution M μ ℱ K tr) (πDag : DetPolicy S A) (M₀ : ℕ) (ι : ℝ)
    {k : ℕ} (hk : k < K) :
    μ[epBonus tr πDag M.horizon M₀ ι k | epFiltration ℱ M.horizon k] =ᵐ[μ]
      epCondBonus μ ℱ tr πDag M.horizon M₀ ι k := by
  have hB_int : Integrable (epBonus tr πDag M.horizon M₀ ι k) μ :=
    Integrable.of_bound
      ((stronglyMeasurable_epBonus hM πDag M₀ ι hk).mono
        ((epFiltration ℱ M.horizon).le _)).aestronglyMeasurable
      (2 * (M.horizon : ℝ))
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (epBonus_mem_Icc tr πDag M.horizon M₀ ι k ω).1]
        exact (epBonus_mem_Icc tr πDag M.horizon M₀ ι k ω).2)
  have hge0 : 0 ≤ᵐ[μ] μ[epBonus tr πDag M.horizon M₀ ι k | epFiltration ℱ M.horizon k] :=
    condExp_nonneg (ae_of_all _ fun ω ↦ (epBonus_mem_Icc tr πDag M.horizon M₀ ι k ω).1)
  have hle2H :
      μ[epBonus tr πDag M.horizon M₀ ι k | epFiltration ℱ M.horizon k] ≤ᵐ[μ]
        fun _ ↦ 2 * (M.horizon : ℝ) := by
    rw [← condExp_const ((epFiltration ℱ M.horizon).le k) (2 * (M.horizon : ℝ)) (μ := μ)]
    exact condExp_mono hB_int (integrable_const _)
      (ae_of_all _ fun ω ↦ (epBonus_mem_Icc tr πDag M.horizon M₀ ι k ω).2)
  filter_upwards [hge0, hle2H] with ω h0 h2H
  dsimp only [epCondBonus]
  have h0' : (0 : ℝ) ≤ μ[epBonus tr πDag M.horizon M₀ ι k | epFiltration ℱ M.horizon k] ω := h0
  rw [max_eq_right h0', min_eq_right h2H]

/-- Elementary upper bound `exp 1 ≤ 3`. -/
lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by
    have := Real.add_one_le_exp (-1 / 6 : ℝ); linarith
  have h6 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1) := by
    calc (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-1 / 6)) ^ 6 := pow_le_pow_left₀ (by positivity) h1 6
      _ = Real.exp (6 * (-1 / 6 : ℝ)) := (Real.exp_nat_mul (-1 / 6) 6).symm
      _ = Real.exp (-1) := by norm_num
  have h13 : (3 : ℝ)⁻¹ ≤ (Real.exp 1)⁻¹ := by
    rw [← Real.exp_neg]; exact le_trans (by norm_num) h6
  exact (inv_le_inv₀ (by norm_num : (0 : ℝ) < 3) (Real.exp_pos 1)).mp h13

/-- Lower bounds on `lcbIota`: `log(1/p) ≤ log(4/p) ≤ lcbIota` and `1 < lcbIota`. -/
lemma lcbIota_bounds {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    {M : EpisodicMDP S A} {πDag : DetPolicy S A} (hπ : IsTargetPolicy M πDag)
    (hH : 0 < M.horizon) {K : ℕ} (hK : 0 < K) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p
    Real.log (1 / p) ≤ Real.log (4 / p) ∧ Real.log (4 / p) ≤ ι ∧ 1 < ι := by
  intro ι
  have hS1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hA2 : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hπ.two_le_card_act hH
  have hKH1 : (1 : ℝ) ≤ ((K * M.horizon : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hK hH
  have h14 : Real.log (1 / p) ≤ Real.log (4 / p) :=
    Real.log_le_log (div_pos zero_lt_one hp.1) (div_le_div_of_nonneg_right (by norm_num) hp.1.le)
  have h4ι : Real.log (4 / p) ≤ ι := by
    dsimp only [ι]
    rw [lcbIota_def]
    refine Real.log_le_log (div_pos (by norm_num) hp.1) ?_
    rw [div_le_div_iff_of_pos_right hp.1]
    have hSA : (2 : ℝ) ≤ (Fintype.card S : ℝ) * (Fintype.card A : ℝ) := by nlinarith
    nlinarith
  have hlog4 : 1 < Real.log 4 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_of_le_of_lt exp_one_le_three (by norm_num))
  have h4p : Real.log 4 ≤ Real.log (4 / p) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hp.1).mpr (by nlinarith [hp.2]))
  exact ⟨h14, h4ι, hlog4.trans_le (h4p.trans h4ι)⟩

/-- Flattened sum `∑ idx < K * H, f (idx / H) (idx % H) = ∑ k < K, ∑ h < H, f k h` for `0 < H`. -/
lemma sum_range_mul_eq (K H : ℕ) (hH : 0 < H) (f : ℕ → ℕ → ℝ) :
    ∑ idx ∈ Finset.range (K * H), f (idx / H) (idx % H) =
      ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range H, f k h := by
  rw [(Finset.sum_product' (Finset.range K) (Finset.range H) f).symm]
  refine Finset.sum_bij (fun idx _ ↦ (idx / H, idx % H)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro idx hidx
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Finset.mem_range.mp hidx)),
      Finset.mem_range.mpr (Nat.mod_lt idx hH)⟩
  · intro i _ j _ hij
    have h1 : i / H = j / H := congrArg Prod.fst hij
    have h2 : i % H = j % H := congrArg Prod.snd hij
    rw [← Nat.div_add_mod i H, ← Nat.div_add_mod j H, h1, h2]
  · rintro ⟨k, h⟩ hkh
    rcases Finset.mem_product.mp hkh with ⟨hk, hh⟩
    have hkK := Finset.mem_range.mp hk; have hhH := Finset.mem_range.mp hh
    refine ⟨k * H + h, Finset.mem_range.mpr ?_, Prod.ext ?_ ?_⟩
    · have : (k + 1) * H ≤ K * H := Nat.mul_le_mul_right H hkK
      have : k * H + H = (k + 1) * H := by ring
      omega
    · rw [add_comm, mul_comm k H, Nat.add_mul_div_left h k hH, Nat.div_eq_of_lt hhH, zero_add]
    · rw [add_comm, mul_comm k H, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hhH]

/-- Discrete inverse-square-root bound `∑ n ∈ Ico 1 M₀, 1 / √n ≤ 2 * √((M₀ - 1 : ℕ))`. -/
lemma sum_inv_sqrt_Ico_le_pred (M₀ : ℕ) :
    ∑ n ∈ Finset.Ico 1 M₀, 1 / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt ((M₀ - 1 : ℕ) : ℝ) := by
  by_cases hM : M₀ ≤ 1
  · rw [Finset.Ico_eq_empty_of_le hM, Finset.sum_empty]; positivity
  · have hlt : 1 < M₀ := not_le.mp hM
    have hstep : ∀ n ∈ Finset.Ico 1 M₀,
        1 / Real.sqrt (n : ℝ) ≤ 2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      have hn_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsq_diff : (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) = 1 := by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (Nat.cast_nonneg n),
          Real.sq_sqrt (Nat.cast_nonneg (n - 1)), Nat.cast_sub hn1, Nat.cast_one]
        ring
      have hsum_le : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        have hle : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)
        linarith
      rw [div_le_iff₀ hn_pos]
      nlinarith [Real.sqrt_nonneg ((n - 1 : ℕ) : ℝ),
        show 0 < Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) by positivity]
    have htele : ∑ n ∈ Finset.Ico 1 M₀,
        (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) = Real.sqrt ((M₀ - 1 : ℕ) : ℝ) := by
      clear hM hstep
      induction M₀, hlt using Nat.le_induction with
      | base => simp
      | succ k hk ih => rw [Finset.sum_Ico_succ_top (by omega), ih]; simp
    calc ∑ n ∈ Finset.Ico 1 M₀, 1 / Real.sqrt (n : ℝ)
        ≤ ∑ n ∈ Finset.Ico 1 M₀,
            2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) := Finset.sum_le_sum hstep
      _ = 2 * ∑ n ∈ Finset.Ico 1 M₀,
            (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ = 2 * Real.sqrt ((M₀ - 1 : ℕ) : ℝ) := by rw [htele]

/-- Discrete inverse-square-root bound `∑ n ∈ Ico 1 M₀, 1 / √n ≤ 2 * √M₀`. -/
lemma sum_inv_sqrt_Ico_le (M₀ : ℕ) :
    ∑ n ∈ Finset.Ico 1 M₀, 1 / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (M₀ : ℝ) :=
  (sum_inv_sqrt_Ico_le_pred M₀).trans (by gcongr; exact_mod_cast Nat.sub_le M₀ 1)

end Helpers

end Papers.arxiv_2110_04471
