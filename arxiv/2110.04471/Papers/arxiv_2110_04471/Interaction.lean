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

public import Papers.arxiv_2110_04471.Defs
public import Mathlib.Probability.Process.Filtration

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Action-Poisoned Rollouts, Step Filtrations, and White-Box Attack Scheme

Defines multi-episode action-poisoned stochastic rollouts, attack cost, attack loss, stationary
and dynamic episodic pseudo-regret, step-level filtrations, and the white-box $\alpha$-portion
attack environment for Guanlin Liu and Lifeng Lai, *Provably Efficient Black-Box Action Poisoning
Attacks Against Reinforcement Learning* (`arXiv:2110.04471v2`).

## Main declarations

- `Papers.arxiv_2110_04471.EpisodicRollout`, `Papers.arxiv_2110_04471.attackCost`,
  `Papers.arxiv_2110_04471.stepLoss`, `Papers.arxiv_2110_04471.attackLoss`,
  `Papers.arxiv_2110_04471.attackCost_le_attackLoss_of_noTargetAttack`:
  action-poisoned trajectories and cost/loss functionals.
- `Papers.arxiv_2110_04471.episodicRegret`, `Papers.arxiv_2110_04471.dynamicRegret`:
  stationary and dynamic episodic pseudo-regret functionals.
- `Papers.arxiv_2110_04471.epStartIdx`, `Papers.arxiv_2110_04471.stateIdx`,
  `Papers.arxiv_2110_04471.agentIdx`, `Papers.arxiv_2110_04471.actIdx`,
  `Papers.arxiv_2110_04471.nextIdx`, `Papers.arxiv_2110_04471.epFiltration`,
  `Papers.arxiv_2110_04471.IsPoisonedExecution`: step-filtered Markov interaction laws.
- `Papers.arxiv_2110_04471.portionAttackMDP`, `Papers.arxiv_2110_04471.alphaAttackMDP`,
  `Papers.arxiv_2110_04471.IsAlphaPortionAttack`: white-box $\alpha$-portion attack scheme and
  its effective environment.

## Source correspondence

- `RL_action_attack_final.tex:175-249` (eqs. `\label{regret}`).
- `RL_action_attack_final.tex:379-384` (eq. `\label{eq:dregret}`): dynamic regret.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2110_04471

/-! ### Action-Poisoned Rollout, Cost, Loss, Regret, and Step Filtration -/

/-- Sample-path coordinates of a multi-episode action-poisoned reinforcement learning interaction
on sample space `Ω`: pre-attack agent actions `agentAct`, post-attack environment actions `envAct`,
visited states `state`, realized rewards `reward`, and per-episode agent control policies
`agentPolicy`. -/
@[ext]
structure EpisodicRollout (Ω S A : Type*) where
  /-- State $s_h^k(\omega)$ at episode $k$ and step $h$ (including terminal state at $h = H$). -/
  state : ℕ → ℕ → Ω → S
  /-- Pre-attack action $a_h^k(\omega)$ chosen by the agent at episode $k$ and step $h$. -/
  agentAct : ℕ → ℕ → Ω → A
  /-- Post-attack action $\widetilde{a}_h^k(\omega)$ sent to the environment at episode $k$,
  step $h$. -/
  envAct : ℕ → ℕ → Ω → A
  /-- Realized step reward $r_h^k(\omega) \in [0, 1]$ at episode $k$ and step $h$. -/
  reward : ℕ → ℕ → Ω → ℝ
  /-- Control policy $\pi^k(\omega)$ followed by the agent during episode $k$. -/
  agentPolicy : ℕ → Ω → StochPolicy S A

/-- Cumulative attack cost $\mathrm{Cost}(K, H) = \sum_{k < K} \sum_{h < H}
\mathbf{1}(\widetilde{a}_h^k \neq a_h^k)$ (equation (2)). -/
def attackCost {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (K H : ℕ) (ω : Ω) : ℝ := by
  classical
  exact ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range H,
    if tr.envAct k h ω ≠ tr.agentAct k h ω then 1 else 0

lemma attackCost_def {Ω S A : Type*} [DecidableEq A] (tr : EpisodicRollout Ω S A) (K H : ℕ)
    (ω : Ω) :
    attackCost tr K H ω =
      ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range H,
        if tr.envAct k h ω ≠ tr.agentAct k h ω then 1 else 0 := by
  simp only [attackCost]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
  split_ifs <;> rfl

/-- Step-$h$ cumulative attack loss $\mathrm{Loss}_h(K) = \sum_{k < K}
\mathbf{1}(a_h^k \neq \pi_h^\dag(s_h^k))$ (`RL_action_attack_final.tex:911`). -/
def stepLoss {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A) (K h : ℕ)
    (ω : Ω) : ℝ := by
  classical
  exact ∑ k ∈ Finset.range K, if tr.agentAct k h ω ≠ πDag h (tr.state k h ω) then 1 else 0

lemma stepLoss_def {Ω S A : Type*} [DecidableEq A] (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (K h : ℕ) (ω : Ω) :
    stepLoss tr πDag K h ω =
      ∑ k ∈ Finset.range K, if tr.agentAct k h ω ≠ πDag h (tr.state k h ω) then 1 else 0 := by
  simp only [stepLoss]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> rfl

/-- Cumulative attack loss $\mathrm{Loss}(K, H) = \sum_{k < K} \sum_{h < H}
\mathbf{1}(a_h^k \neq \pi_h^\dag(s_h^k))$ (equation (2)). -/
def attackLoss {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A) (K H : ℕ)
    (ω : Ω) : ℝ := by
  classical
  exact ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range H,
    if tr.agentAct k h ω ≠ πDag h (tr.state k h ω) then 1 else 0

lemma attackLoss_def {Ω S A : Type*} [DecidableEq A] (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (K H : ℕ) (ω : Ω) :
    attackLoss tr πDag K H ω =
      ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range H,
        if tr.agentAct k h ω ≠ πDag h (tr.state k h ω) then 1 else 0 := by
  simp only [attackLoss]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
  split_ifs <;> rfl

lemma attackLoss_eq_sum_stepLoss {Ω S A : Type*} (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) (K H : ℕ) (ω : Ω) :
    attackLoss tr πDag K H ω = ∑ h ∈ Finset.range H, stepLoss tr πDag K h ω := by
  classical
  simp only [attackLoss, stepLoss]
  exact Finset.sum_comm

lemma attackCost_nonneg {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (K H : ℕ) (ω : Ω) :
    0 ≤ attackCost tr K H ω := by
  classical
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

lemma stepLoss_nonneg {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A)
    (K h : ℕ) (ω : Ω) : 0 ≤ stepLoss tr πDag K h ω := by
  classical
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

lemma attackLoss_nonneg {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A)
    (K H : ℕ) (ω : Ω) : 0 ≤ attackLoss tr πDag K H ω := by
  rw [attackLoss_eq_sum_stepLoss]
  exact Finset.sum_nonneg fun h _ ↦ stepLoss_nonneg tr πDag K h ω

/-- Whenever the attacker refrains from modifying target actions ($a_h^k = \pi_h^\dag(s_h^k)
\Rightarrow \widetilde{a}_h^k = a_h^k$), $\mathrm{Cost}(K, H) \le \mathrm{Loss}(K, H)$ holds
pointwise on every sample path. -/
theorem attackCost_le_attackLoss_of_noTargetAttack {Ω S A : Type*} (tr : EpisodicRollout Ω S A)
    (πDag : DetPolicy S A) {K H : ℕ} {ω : Ω}
    (hno : ∀ k < K, ∀ h < H,
      tr.agentAct k h ω = πDag h (tr.state k h ω) → tr.envAct k h ω = tr.agentAct k h ω) :
    attackCost tr K H ω ≤ attackLoss tr πDag K H ω := by
  classical
  simp only [attackCost, attackLoss]
  gcongr with k hk h hh
  by_cases heq : tr.agentAct k h ω = πDag h (tr.state k h ω)
  · have heq' := hno k (Finset.mem_range.mp hk) h (Finset.mem_range.mp hh) heq
    simp [heq, heq']
  · simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte]
    split_ifs <;> norm_num

/-- Cumulative episodic pseudo-regret $\mathrm{Regret}(K) = \sum_{k < K} (V_0^*(s_0^k) -
V_0^{\pi^k}(s_0^k))$ evaluated in an effective stationary environment `effMDP` (equations (1) and
(10)). -/
def episodicRegret {Ω S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (effMDP : EpisodicMDP S A) (tr : EpisodicRollout Ω S A) (K : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range K,
    (optValue effMDP 0 (tr.state k 0 ω) -
      stochValue effMDP (tr.agentPolicy k ω) 0 (tr.state k 0 ω))

lemma episodicRegret_def {Ω S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (effMDP : EpisodicMDP S A) (tr : EpisodicRollout Ω S A) (K : ℕ) (ω : Ω) :
    episodicRegret effMDP tr K ω =
      ∑ k ∈ Finset.range K,
        (optValue effMDP 0 (tr.state k 0 ω) -
          stochValue effMDP (tr.agentPolicy k ω) 0 (tr.state k 0 ω)) := by rfl

/-- Cumulative dynamic pseudo-regret $\mathrm{D\text{-}Regret}(K) = \sum_{k < K}
(\overline{V}_0^{k,*}(s_0^k) - \overline{V}_0^{k,\pi^k}(s_0^k))$ evaluated in a sequence of
episode-effective environments `effMDP k ω` (equations (9) and (18)). -/
def dynamicRegret {Ω S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (effMDP : ℕ → Ω → EpisodicMDP S A) (tr : EpisodicRollout Ω S A) (K : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range K,
    (optValue (effMDP k ω) 0 (tr.state k 0 ω) -
      stochValue (effMDP k ω) (tr.agentPolicy k ω) 0 (tr.state k 0 ω))

lemma dynamicRegret_def {Ω S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (effMDP : ℕ → Ω → EpisodicMDP S A) (tr : EpisodicRollout Ω S A) (K : ℕ) (ω : Ω) :
    dynamicRegret effMDP tr K ω =
      ∑ k ∈ Finset.range K,
        (optValue (effMDP k ω) 0 (tr.state k 0 ω) -
          stochValue (effMDP k ω) (tr.agentPolicy k ω) 0 (tr.state k 0 ω)) := by rfl

/-- Filtration index `3 * (k * H)` at the start of episode `k`. -/
def epStartIdx (H k : ℕ) : ℕ := 3 * (k * H)

lemma epStartIdx_def (H k : ℕ) : epStartIdx H k = 3 * (k * H) := by rfl

/-- Filtration index `3 * (k * H + h)` at step `h` of episode `k` when `s_h^k` is observed. -/
def stateIdx (H k h : ℕ) : ℕ := 3 * (k * H + h)

lemma stateIdx_def (H k h : ℕ) : stateIdx H k h = 3 * (k * H + h) := by rfl

/-- Filtration index `3 * (k * H + h) + 1` after the agent selects `a_h^k`. -/
def agentIdx (H k h : ℕ) : ℕ := 3 * (k * H + h) + 1

lemma agentIdx_def (H k h : ℕ) : agentIdx H k h = 3 * (k * H + h) + 1 := by rfl

/-- Filtration index `3 * (k * H + h) + 2` after the attacker selects `\widetilde{a}_h^k`. -/
def actIdx (H k h : ℕ) : ℕ := 3 * (k * H + h) + 2

lemma actIdx_def (H k h : ℕ) : actIdx H k h = 3 * (k * H + h) + 2 := by rfl

/-- Filtration index `3 * (k * H + h) + 3` after `(r_h^k, s_{h+1}^k)` is generated. -/
def nextIdx (H k h : ℕ) : ℕ := 3 * (k * H + h) + 3

lemma nextIdx_def (H k h : ℕ) : nextIdx H k h = 3 * (k * H + h) + 3 := by rfl

/-- Episode-level filtration $\mathcal{F}_1^k = \mathcal{F}(3 k H)$ extracted from a step
filtration $\mathcal{F}$. -/
def epFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (H : ℕ) :
    Filtration ℕ mΩ where
  seq k := ℱ (epStartIdx H k)
  mono' _ _ hij := ℱ.mono (by simp only [epStartIdx_def]; gcongr)
  le' k := ℱ.le (epStartIdx H k)

@[simp]
lemma epFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (H k : ℕ) :
    epFiltration ℱ H k = ℱ (epStartIdx H k) := by rfl

/-- Step-filtered Markov interaction laws of a $K$-episode action-poisoned execution of `M` on
probability space `(Ω, μ)` with filtration `ℱ`. -/
structure IsPoisonedExecution {Ω S A : Type*} [Fintype S] [Fintype A]
    {mΩ : MeasurableSpace Ω} (M : EpisodicMDP S A) (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (K : ℕ) (tr : EpisodicRollout Ω S A) : Prop where
  /-- State $s_h^k$ is measurable at `stateIdx`. -/
  state_meas : ∀ k < K, ∀ h < M.horizon, ∀ s : S,
    MeasurableSet[ℱ (stateIdx M.horizon k h)] {ω | tr.state k h ω = s}
  /-- Next state $s_{h+1}^k$ is measurable at `nextIdx`. -/
  nextState_meas : ∀ k < K, ∀ h < M.horizon, ∀ s : S,
    MeasurableSet[ℱ (nextIdx M.horizon k h)] {ω | tr.state k (h + 1) ω = s}
  /-- Agent action $a_h^k$ is measurable at `agentIdx`. -/
  agentAct_meas : ∀ k < K, ∀ h < M.horizon, ∀ a : A,
    MeasurableSet[ℱ (agentIdx M.horizon k h)] {ω | tr.agentAct k h ω = a}
  /-- Post-attack action $\widetilde{a}_h^k$ is measurable at `actIdx`. -/
  envAct_meas : ∀ k < K, ∀ h < M.horizon, ∀ a : A,
    MeasurableSet[ℱ (actIdx M.horizon k h)] {ω | tr.envAct k h ω = a}
  /-- Realized reward $r_h^k$ is strongly measurable at `nextIdx`. -/
  reward_meas : ∀ k < K, ∀ h < M.horizon,
    StronglyMeasurable[ℱ (nextIdx M.horizon k h)] (tr.reward k h)
  /-- Episode-$k$ agent policy probabilities are strongly measurable at `epStartIdx`. -/
  policy_meas : ∀ k < K, ∀ h < M.horizon, ∀ s : S, ∀ a : A,
    StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
      (fun ω ↦ (tr.agentPolicy k ω h s a).toReal)
  /-- Conditional law of agent action $a_h^k$ given `ℱ (stateIdx)` follows $\pi_h^k(\cdot \mid
  s_h^k)$. -/
  agentAct_condExp : ∀ k < K, ∀ h < M.horizon, ∀ a : A,
    μ[{ω | tr.agentAct k h ω = a}.indicator (fun _ ↦ (1 : ℝ)) |
      ℱ (stateIdx M.horizon k h)] =ᵐ[μ]
      fun ω ↦ (tr.agentPolicy k ω h (tr.state k h ω) a).toReal
  /-- Realized rewards take values in $[0, 1]$ almost surely. -/
  reward_mem_Icc : ∀ k < K, ∀ h < M.horizon, ∀ᵐ ω ∂μ, tr.reward k h ω ∈ Set.Icc 0 1
  /-- Conditional mean of $r_h^k$ given `ℱ (actIdx)` equals $R_h(s_h^k, \widetilde{a}_h^k)$. -/
  reward_condExp : ∀ k < K, ∀ h < M.horizon,
    μ[tr.reward k h | ℱ (actIdx M.horizon k h)] =ᵐ[μ]
      fun ω ↦ M.rewardMean h (tr.state k h ω) (tr.envAct k h ω)
  /-- Conditional transition law of $s_{h+1}^k$ given `ℱ (actIdx)` follows
  $P_h(\cdot \mid s_h^k, \widetilde{a}_h^k)$. -/
  nextState_condExp : ∀ k < K, ∀ h < M.horizon, ∀ s' : S,
    μ[{ω | tr.state k (h + 1) ω = s'}.indicator (fun _ ↦ (1 : ℝ)) |
      ℱ (actIdx M.horizon k h)] =ᵐ[μ]
      fun ω ↦ (M.transition h (tr.state k h ω) (tr.envAct k h ω) s').toReal

/-! ### Mixture MDP Helper and White-Box $\alpha$-Portion Attack -/

/-- Clamps a real scalar `α` into `[0, 1]` inside `ℝ≥0∞`; coincides with `ENNReal.ofReal α`
whenever `α ∈ [0, 1]`. -/
def clampProb (α : ℝ) : ℝ≥0∞ := min 1 (ENNReal.ofReal α)

lemma clampProb_le_one (α : ℝ) : clampProb α ≤ 1 := min_le_left 1 _

@[simp]
lemma clampProb_toReal_of_mem_Icc {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    (clampProb α).toReal = α := by
  rw [clampProb, min_eq_right (ENNReal.ofReal_le_one.mpr hα.2), ENNReal.toReal_ofReal hα.1]

/-- Bernoulli `PMF Bool` with `true` probability `clampProb α`. -/
def coinPMF (α : ℝ) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then clampProb α else 1 - clampProb α)
    (by simp [add_tsub_cancel_of_le (clampProb_le_one α)])

@[simp]
lemma coinPMF_apply_true (α : ℝ) : coinPMF α true = clampProb α := by
  simp [coinPMF]

@[simp]
lemma coinPMF_apply_false (α : ℝ) : coinPMF α false = 1 - clampProb α := by
  simp [coinPMF]

/-- Convex mixture $(1 - \alpha) p_0 + \alpha p_1$ of two `PMF`s with parameter $\alpha \in
[0, 1]$. -/
def mixPMF {X : Type*} (α : ℝ) (p₀ p₁ : PMF X) : PMF X :=
  (coinPMF α).bind fun b ↦ if b then p₁ else p₀

lemma mixPMF_toReal {X : Type*} {α : ℝ} (hα : α ∈ Set.Icc 0 1) (p₀ p₁ : PMF X) (x : X) :
    (mixPMF α p₀ p₁ x).toReal = (1 - α) * (p₀ x).toReal + α * (p₁ x).toReal := by
  have hle : ENNReal.ofReal α ≤ 1 := ENNReal.ofReal_le_one.mpr hα.2
  have hcl : clampProb α = ENNReal.ofReal α := min_eq_right hle
  rw [mixPMF, PMF.bind_apply, tsum_bool]
  simp only [coinPMF_apply_true, coinPMF_apply_false, ↓reduceIte, Bool.false_eq_true, hcl]
  have h1 : 1 - ENNReal.ofReal α = ENNReal.ofReal (1 - α) := by
    rw [ENNReal.ofReal_sub 1 hα.1, ENNReal.ofReal_one]
  rw [h1, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hα.2),
    ENNReal.toReal_ofReal hα.1]

/-- Effective MDP induced by an action-poisoning rule that leaves $\pi_h^\dag(s)$ unchanged and,
on any non-target action $a \neq \pi_h^\dag(s)$, routes to $\pi_h^\dag(s)$ with probability
$1 - \alpha$ and to `altPolicy h s` with probability $\alpha$. -/
def portionAttackMDP {S A : Type*} (M : EpisodicMDP S A) (πDag altPolicy : DetPolicy S A)
    (α : ℝ) : EpisodicMDP S A where
  horizon := M.horizon
  transition h s a := by
    classical
    exact if a = πDag h s then M.transition h s (πDag h s)
    else mixPMF α (M.transition h s (πDag h s)) (M.transition h s (altPolicy h s))
  rewardMean h s a := by
    classical
    exact if a = πDag h s then M.rewardMean h s (πDag h s)
    else (1 - α) * M.rewardMean h s (πDag h s) + α * M.rewardMean h s (altPolicy h s)

@[simp]
lemma portionAttackMDP_horizon {S A : Type*} (M : EpisodicMDP S A)
    (πDag altPolicy : DetPolicy S A) (α : ℝ) :
    (portionAttackMDP M πDag altPolicy α).horizon = M.horizon := by rfl

@[simp]
lemma portionAttackMDP_transition_target {S A : Type*} (M : EpisodicMDP S A)
    (πDag altPolicy : DetPolicy S A) (α : ℝ) (h : ℕ) (s : S) :
    (portionAttackMDP M πDag altPolicy α).transition h s (πDag h s) =
      M.transition h s (πDag h s) := by
  classical
  simp [portionAttackMDP]

lemma portionAttackMDP_transition_ne {S A : Type*} (M : EpisodicMDP S A)
    (πDag altPolicy : DetPolicy S A) (α : ℝ) (h : ℕ) (s : S) {a : A} (ha : a ≠ πDag h s) :
    (portionAttackMDP M πDag altPolicy α).transition h s a =
      mixPMF α (M.transition h s (πDag h s)) (M.transition h s (altPolicy h s)) := by
  classical
  simp [portionAttackMDP, ha]

@[simp]
lemma portionAttackMDP_rewardMean_target {S A : Type*} (M : EpisodicMDP S A)
    (πDag altPolicy : DetPolicy S A) (α : ℝ) (h : ℕ) (s : S) :
    (portionAttackMDP M πDag altPolicy α).rewardMean h s (πDag h s) =
      M.rewardMean h s (πDag h s) := by
  classical
  simp [portionAttackMDP]

lemma portionAttackMDP_rewardMean_ne {S A : Type*} (M : EpisodicMDP S A)
    (πDag altPolicy : DetPolicy S A) (α : ℝ) (h : ℕ) (s : S) {a : A} (ha : a ≠ πDag h s) :
    (portionAttackMDP M πDag altPolicy α).rewardMean h s a =
      (1 - α) * M.rewardMean h s (πDag h s) + α * M.rewardMean h s (altPolicy h s) := by
  classical
  simp [portionAttackMDP, ha]

lemma portionAttackMDP_isBoundedReward {S A : Type*} {M : EpisodicMDP S A}
    (hM : IsBoundedReward M) (πDag altPolicy : DetPolicy S A) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    IsBoundedReward (portionAttackMDP M πDag altPolicy α) := by
  rw [isBoundedReward_iff] at hM ⊢
  intro h hh s a
  by_cases ha : a = πDag h s
  · subst ha
    simpa using hM h hh s (πDag h s)
  · rw [portionAttackMDP_rewardMean_ne M πDag altPolicy α h s ha]
    have h1 := hM h hh s (πDag h s)
    have h2 := hM h hh s (altPolicy h s)
    refine ⟨by nlinarith [hα.1, hα.2, h1.1, h2.1], by nlinarith [hα.1, hα.2, h1.2, h2.2]⟩

/-- Effective environment $\overline{\mathcal{M}}$ observed by the agent under the white-box
$\alpha$-portion attack (equation (6), `RL_action_attack_final.tex:240-248`). -/
def alphaAttackMDP {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (M : EpisodicMDP S A)
    (πDag : DetPolicy S A) (α : ℝ) : EpisodicMDP S A :=
  portionAttackMDP M πDag (worstActionPolicy M πDag) α

lemma alphaAttackMDP_def {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (M : EpisodicMDP S A)
    (πDag : DetPolicy S A) (α : ℝ) :
    alphaAttackMDP M πDag α = portionAttackMDP M πDag (worstActionPolicy M πDag) α := by rfl

@[simp]
lemma alphaAttackMDP_horizon {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : EpisodicMDP S A) (πDag : DetPolicy S A) (α : ℝ) :
    (alphaAttackMDP M πDag α).horizon = M.horizon := by rfl

/-- Execution of the white-box $\alpha$-portion attack scheme (equation (6)) over $K$ episodes. -/
structure IsAlphaPortionAttack {Ω S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {mΩ : MeasurableSpace Ω} (M : EpisodicMDP S A) (πDag : DetPolicy S A) (α : ℝ)
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (K : ℕ) (tr : EpisodicRollout Ω S A) : Prop where
  /-- Underlying step-filtered MDP execution. -/
  exec : IsPoisonedExecution M μ ℱ K tr
  /-- Attacker never modifies target actions. -/
  no_target_attack : ∀ k < K, ∀ h < M.horizon, ∀ ω,
    tr.agentAct k h ω = πDag h (tr.state k h ω) → tr.envAct k h ω = tr.agentAct k h ω
  /-- Conditional distribution of $\widetilde{a}_h^k$ given `ℱ (agentIdx)` follows equation (6). -/
  envAct_condExp : ∀ k < K, ∀ h < M.horizon, ∀ u : A,
    μ[{ω | tr.envAct k h ω = u}.indicator (fun _ ↦ (1 : ℝ)) |
      ℱ (agentIdx M.horizon k h)] =ᵐ[μ]
      fun ω ↦ by
        classical
        let s := tr.state k h ω
        exact if tr.agentAct k h ω = πDag h s then
          (if u = πDag h s then 1 else 0)
        else
          (if u = πDag h s then 1 - α else 0) +
            (if u = worstActionPolicy M πDag h s then α else 0)

end Papers.arxiv_2110_04471
