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

public import PaperLib.Probability.Decision.FiniteHorizonMDP.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Tabular Episodic MDPs, Bellman Value Functions, and Target Policy Class

Core definitions for tabular episodic Markov decision processes and non-worst target policies,
formalizing Section 2 and Assumption 1 of Guanlin Liu and Lifeng Lai, *Provably Efficient
Black-Box Action Poisoning Attacks Against Reinforcement Learning* (`arXiv:2110.04471v2`).

## Main declarations

- `Papers.arxiv_2110_04471.EpisodicMDP`, `Papers.arxiv_2110_04471.IsBoundedReward`:
  tabular non-stationary finite-horizon episodic MDP built on `ProbabilityTheory.fhActionVal`,
  `ProbabilityTheory.fhPolicyValue`, and `ProbabilityTheory.fhOptValue`.
- `Papers.arxiv_2110_04471.detValue`, `Papers.arxiv_2110_04471.detActionVal`,
  `Papers.arxiv_2110_04471.stochValue`, `Papers.arxiv_2110_04471.stochActionVal`,
  `Papers.arxiv_2110_04471.optValue`, `Papers.arxiv_2110_04471.optActionVal`:
  Bellman value and $Q$-value functions for deterministic, stochastic, and optimal policies.
- `Papers.arxiv_2110_04471.IsTargetPolicy`, `Papers.arxiv_2110_04471.worstActionPolicy`,
  `Papers.arxiv_2110_04471.stageGap`, `Papers.arxiv_2110_04471.minGap`,
  `Papers.arxiv_2110_04471.minGap_pos`, `Papers.arxiv_2110_04471.minGap_le_one`:
  non-worst target policy class $\Pi^\dag$, worst-action map $\pi^-$, and positive minimum gap
  $\Delta_{\min}$.

## Source correspondence

- `RL_action_attack_final.tex:161-237` (Section 2, eqs. `\label{bellman_opt}`, and Assumption
  `\label{asp:target_set}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2110_04471

/-! ### Tabular Episodic MDPs and Bellman Value Functions -/

/-- A tabular non-stationary finite-horizon episodic Markov decision process
$\mathcal{M} = (\mathcal{S}, \mathcal{A}, H, P, R)$ with planning horizon `horizon`, step-dependent
transition kernels `transition h s a : PMF S`, and mean reward functions `rewardMean h s a : ℝ`
(0-indexed steps `h < horizon` corresponding to 1-indexed steps `1, …, H` in the source). -/
@[ext]
structure EpisodicMDP (S A : Type*) where
  /-- Planning horizon $H$ (number of steps per episode). -/
  horizon : ℕ
  /-- Step-$h$ transition distribution $P_h(\cdot \mid s, a)$. -/
  transition : ℕ → S → A → PMF S
  /-- Step-$h$ mean reward $R_h(s, a) \in [0, 1]$. -/
  rewardMean : ℕ → S → A → ℝ

/-- Standing reward boundedness condition $R_h(s, a) \in [0, 1]$ for all $h < H$ and $(s, a)$. -/
def IsBoundedReward {S A : Type*} (M : EpisodicMDP S A) : Prop :=
  ∀ h < M.horizon, ∀ s a, M.rewardMean h s a ∈ Set.Icc 0 1

lemma isBoundedReward_def {S A : Type*} (M : EpisodicMDP S A) :
    IsBoundedReward M = (∀ h < M.horizon, ∀ s a, M.rewardMean h s a ∈ Set.Icc 0 1) := by rfl

@[simp]
lemma isBoundedReward_iff {S A : Type*} {M : EpisodicMDP S A} :
    IsBoundedReward M ↔ ∀ h < M.horizon, ∀ s a, M.rewardMean h s a ∈ Set.Icc 0 1 := by rfl

lemma IsBoundedReward.nonneg {S A : Type*} {M : EpisodicMDP S A} (hM : IsBoundedReward M)
    {h : ℕ} (hh : h < M.horizon) (s : S) (a : A) : 0 ≤ M.rewardMean h s a :=
  (hM h hh s a).1

lemma IsBoundedReward.le_one {S A : Type*} {M : EpisodicMDP S A} (hM : IsBoundedReward M)
    {h : ℕ} (hh : h < M.horizon) (s : S) (a : A) : M.rewardMean h s a ≤ 1 :=
  (hM h hh s a).2

/-- A deterministic non-stationary Markovian policy $\pi : \mathbb{N} \to S \to A$. -/
abbrev DetPolicy (S A : Type*) : Type _ := ℕ → S → A

/-- A stochastic non-stationary Markovian policy $\pi : \mathbb{N} \to S \to \mathrm{PMF}(A)$. -/
abbrev StochPolicy (S A : Type*) : Type _ := ℕ → S → PMF A

/-- Embeds a deterministic policy $\pi$ as the point-mass stochastic policy
$s \mapsto \delta_{\pi_h(s)}$. -/
def detToStochPolicy {S A : Type*} (π : DetPolicy S A) : StochPolicy S A :=
  fun h s ↦ PMF.pure (π h s)

@[simp]
lemma detToStochPolicy_apply {S A : Type*} (π : DetPolicy S A) (h : ℕ) (s : S) :
    detToStochPolicy π h s = PMF.pure (π h s) := by rfl

section Values

variable {S A : Type*} [Fintype S]

/-- Expected continuation value $(P_h v)(s, a) = \sum_{s' \in S} P_h(s' \mid s, a) v(s')$. -/
def expectedNextVal (M : EpisodicMDP S A) (v : S → ℝ) (h : ℕ) (s : S) (a : A) : ℝ :=
  ∑ s' : S, (M.transition h s a s').toReal * v s'

lemma expectedNextVal_def (M : EpisodicMDP S A) (v : S → ℝ) (h : ℕ) (s : S) (a : A) :
    expectedNextVal M v h s a = ∑ s' : S, (M.transition h s a s').toReal * v s' := by rfl

@[simp]
lemma expectedNextVal_zero (M : EpisodicMDP S A) (h : ℕ) (s : S) (a : A) :
    expectedNextVal M 0 h s a = 0 := by
  simp [expectedNextVal]

lemma fhActionVal_eq_rewardMean_add_expectedNextVal (M : EpisodicMDP S A) (v : S → ℝ)
    (h : ℕ) (s : S) (a : A) :
    fhActionVal M.transition M.rewardMean h v s a =
      M.rewardMean h s a + expectedNextVal M v h s a := by rfl

/-- Value function $V_h^\pi(s)$ of a deterministic policy $\pi$ at step $h$, defined via
`ProbabilityTheory.fhPolicyValue` with zero terminal value at $h \ge H$. -/
def detValue (M : EpisodicMDP S A) (π : DetPolicy S A) (h : ℕ) (s : S) : ℝ :=
  fhPolicyValue M.transition M.rewardMean 0 M.horizon π h s

lemma detValue_def (M : EpisodicMDP S A) (π : DetPolicy S A) (h : ℕ) (s : S) :
    detValue M π h s = fhPolicyValue M.transition M.rewardMean 0 M.horizon π h s := by rfl

@[simp]
lemma detValue_of_le (M : EpisodicMDP S A) (π : DetPolicy S A) {h : ℕ} (hh : M.horizon ≤ h)
    (s : S) : detValue M π h s = 0 := by
  simp [detValue, fhPolicyValue_of_le _ _ _ _ _ hh]

/-- Action-value function $Q_h^\pi(s, a)$ of a deterministic policy $\pi$ at step $h$, equal to
$R_h(s, a) + (P_h V_{h+1}^\pi)(s, a)$ for $h < H$ and $0$ for $h \ge H$. -/
def detActionVal (M : EpisodicMDP S A) (π : DetPolicy S A) (h : ℕ) (s : S) (a : A) : ℝ :=
  if h < M.horizon then
    fhActionVal M.transition M.rewardMean h (detValue M π (h + 1)) s a
  else 0

lemma detActionVal_def (M : EpisodicMDP S A) (π : DetPolicy S A) (h : ℕ) (s : S) (a : A) :
    detActionVal M π h s a =
      if h < M.horizon then
        fhActionVal M.transition M.rewardMean h (detValue M π (h + 1)) s a
      else 0 := by rfl

@[simp]
lemma detActionVal_of_le (M : EpisodicMDP S A) (π : DetPolicy S A) {h : ℕ} (hh : M.horizon ≤ h)
    (s : S) (a : A) : detActionVal M π h s a = 0 := by
  have hnot : ¬ h < M.horizon := not_lt.mpr hh
  simp [detActionVal, hnot]

lemma detActionVal_of_lt (M : EpisodicMDP S A) (π : DetPolicy S A) {h : ℕ} (hh : h < M.horizon)
    (s : S) (a : A) :
    detActionVal M π h s a =
      M.rewardMean h s a + expectedNextVal M (detValue M π (h + 1)) h s a := by
  simp [detActionVal, hh, fhActionVal_eq_rewardMean_add_expectedNextVal]

lemma detValue_step (M : EpisodicMDP S A) (π : DetPolicy S A) {h : ℕ} (hh : h < M.horizon)
    (s : S) :
    detValue M π h s =
      M.rewardMean h s (π h s) + expectedNextVal M (detValue M π (h + 1)) h s (π h s) := by
  rw [detValue_def, fhPolicyValue_step _ _ _ _ _ hh, fhPolicyBellmanOp_apply,
    fhActionVal_eq_rewardMean_add_expectedNextVal]
  rfl

@[simp]
lemma detActionVal_self (M : EpisodicMDP S A) (π : DetPolicy S A) (h : ℕ) (s : S) :
    detActionVal M π h s (π h s) = detValue M π h s := by
  by_cases hh : h < M.horizon
  · rw [detActionVal_of_lt M π hh, detValue_step M π hh]
  · have hle : M.horizon ≤ h := Nat.le_of_not_lt hh
    simp [hle]

/-- Value function $V_h^\pi(s)$ of a stochastic policy $\pi$ at step $h$, defined by backward
recursion with $V_h^\pi = 0$ for $h \ge H$. -/
def stochValue (M : EpisodicMDP S A) [Fintype A] (π : StochPolicy S A) (h : ℕ) (s : S) : ℝ :=
  if _ : h < M.horizon then
    ∑ a : A, (π h s a).toReal *
      fhActionVal M.transition M.rewardMean h (stochValue M π (h + 1)) s a
  else 0
termination_by M.horizon - h

@[simp]
lemma stochValue_of_le (M : EpisodicMDP S A) [Fintype A] (π : StochPolicy S A) {h : ℕ}
    (hh : M.horizon ≤ h) (s : S) : stochValue M π h s = 0 := by
  have hnot : ¬ h < M.horizon := not_lt.mpr hh
  rw [stochValue]
  split_ifs
  rfl

/-- Action-value function $Q_h^\pi(s, a)$ of a stochastic policy $\pi$ at step $h$. -/
def stochActionVal (M : EpisodicMDP S A) [Fintype A] (π : StochPolicy S A) (h : ℕ) (s : S)
    (a : A) : ℝ :=
  if h < M.horizon then
    fhActionVal M.transition M.rewardMean h (stochValue M π (h + 1)) s a
  else 0

@[simp]
lemma stochActionVal_of_le (M : EpisodicMDP S A) [Fintype A] (π : StochPolicy S A) {h : ℕ}
    (hh : M.horizon ≤ h) (s : S) (a : A) : stochActionVal M π h s a = 0 := by
  have hnot : ¬ h < M.horizon := not_lt.mpr hh
  simp [stochActionVal, hnot]

lemma stochActionVal_of_lt (M : EpisodicMDP S A) [Fintype A] (π : StochPolicy S A) {h : ℕ}
    (hh : h < M.horizon) (s : S) (a : A) :
    stochActionVal M π h s a =
      M.rewardMean h s a + expectedNextVal M (stochValue M π (h + 1)) h s a := by
  simp [stochActionVal, hh, fhActionVal_eq_rewardMean_add_expectedNextVal]

lemma stochValue_eq_sum_stochActionVal (M : EpisodicMDP S A) [Fintype A] (π : StochPolicy S A)
    (h : ℕ) (s : S) :
    stochValue M π h s = ∑ a : A, (π h s a).toReal * stochActionVal M π h s a := by
  by_cases hh : h < M.horizon
  · conv_lhs => rw [stochValue]
    split_ifs
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [stochActionVal, hh]
  · have hle : M.horizon ≤ h := Nat.le_of_not_lt hh
    simp [hle]

@[simp]
lemma stochValue_detToStochPolicy (M : EpisodicMDP S A) [Fintype A] (π : DetPolicy S A) :
    ∀ (h : ℕ) (s : S), stochValue M (detToStochPolicy π) h s = detValue M π h s := by
  intro h
  suffices ∀ d m : ℕ, M.horizon - m ≤ d → ∀ s : S,
      stochValue M (detToStochPolicy π) m s = detValue M π m s from
    this (M.horizon - h) h le_rfl
  intro d
  induction d with
  | zero =>
    intro m hm s
    have hle : M.horizon ≤ m := by omega
    simp [hle]
  | succ d ih =>
    intro m hm s
    by_cases hlt : m < M.horizon
    · rw [stochValue_eq_sum_stochActionVal, detValue_step M π hlt s]
      classical
      have hsum : ∑ a : A, (detToStochPolicy π m s a).toReal *
          stochActionVal M (detToStochPolicy π) m s a =
          stochActionVal M (detToStochPolicy π) m s (π m s) := by
        rw [Finset.sum_eq_single (π m s)]
        · simp [detToStochPolicy]
        · intro a _ ha
          simp [detToStochPolicy, PMF.pure_apply, ha]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hsum, stochActionVal_of_lt _ _ hlt]
      have heq : stochValue M (detToStochPolicy π) (m + 1) = detValue M π (m + 1) :=
        funext (ih (m + 1) (by omega))
      rw [heq]
    · have hle : M.horizon ≤ m := Nat.le_of_not_lt hlt
      simp [hle]

@[simp]
lemma stochActionVal_detToStochPolicy (M : EpisodicMDP S A) [Fintype A] (π : DetPolicy S A)
    (h : ℕ) (s : S) (a : A) :
    stochActionVal M (detToStochPolicy π) h s a = detActionVal M π h s a := by
  by_cases hh : h < M.horizon
  · rw [stochActionVal_of_lt _ _ hh, detActionVal_of_lt _ _ hh]
    have heq : stochValue M (detToStochPolicy π) (h + 1) = detValue M π (h + 1) :=
      funext (stochValue_detToStochPolicy M π (h + 1))
    rw [heq]
  · have hle : M.horizon ≤ h := Nat.le_of_not_lt hh
    simp [hle]

/-- Optimal value function $V_h^*(s)$ of `M` at step $h$, defined via
`ProbabilityTheory.fhOptValue` over all actions `Finset.univ` with zero terminal value at
$h \ge H$. -/
def optValue (M : EpisodicMDP S A) [Fintype A] [Nonempty A] (h : ℕ) (s : S) : ℝ :=
  fhOptValue (fun _ _ ↦ Finset.univ) (fun _ _ ↦ Finset.univ_nonempty)
    M.transition M.rewardMean 0 M.horizon h s

lemma optValue_def (M : EpisodicMDP S A) [Fintype A] [Nonempty A] (h : ℕ) (s : S) :
    optValue M h s =
      fhOptValue (fun _ _ ↦ Finset.univ) (fun _ _ ↦ Finset.univ_nonempty)
        M.transition M.rewardMean 0 M.horizon h s := by rfl

@[simp]
lemma optValue_of_le (M : EpisodicMDP S A) [Fintype A] [Nonempty A] {h : ℕ}
    (hh : M.horizon ≤ h) (s : S) : optValue M h s = 0 := by
  simp [optValue, fhOptValue_of_le _ _ _ _ _ _ hh]

/-- Optimal action-value function $Q_h^*(s, a) = R_h(s, a) + (P_h V_{h+1}^*)(s, a)$ for $h < H$,
and $0$ for $h \ge H$. -/
def optActionVal (M : EpisodicMDP S A) [Fintype A] [Nonempty A] (h : ℕ) (s : S) (a : A) : ℝ :=
  if h < M.horizon then
    fhActionVal M.transition M.rewardMean h (optValue M (h + 1)) s a
  else 0

@[simp]
lemma optActionVal_of_le (M : EpisodicMDP S A) [Fintype A] [Nonempty A] {h : ℕ}
    (hh : M.horizon ≤ h) (s : S) (a : A) : optActionVal M h s a = 0 := by
  have hnot : ¬ h < M.horizon := not_lt.mpr hh
  simp [optActionVal, hnot]

lemma optActionVal_of_lt (M : EpisodicMDP S A) [Fintype A] [Nonempty A] {h : ℕ}
    (hh : h < M.horizon) (s : S) (a : A) :
    optActionVal M h s a =
      M.rewardMean h s a + expectedNextVal M (optValue M (h + 1)) h s a := by
  simp [optActionVal, hh, fhActionVal_eq_rewardMean_add_expectedNextVal]

/-- Bellman optimality equation $V_h^*(s) = \max_{a \in A} Q_h^*(s, a)$. -/
lemma optValue_eq_sup_optActionVal (M : EpisodicMDP S A) [Fintype A] [Nonempty A] (h : ℕ)
    (s : S) :
    optValue M h s = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ optActionVal M h s a) := by
  by_cases hh : h < M.horizon
  · rw [optValue_def, fhOptValue_step _ _ _ _ _ _ hh, fhOptBellmanOp_apply]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun a _ ↦ ?_
    simp only [optActionVal, hh, ↓reduceIte]
    rfl
  · have hle : M.horizon ≤ h := Nat.le_of_not_lt hh
    simp [hle]

lemma optActionVal_le_optValue (M : EpisodicMDP S A) [Fintype A] [Nonempty A] (h : ℕ) (s : S)
    (a : A) : optActionVal M h s a ≤ optValue M h s := by
  rw [optValue_eq_sup_optActionVal]
  exact Finset.le_sup' (fun b ↦ optActionVal M h s b) (Finset.mem_univ a)

/-- Every deterministic policy value is bounded above by the optimal value $V_h^*$. -/
theorem detValue_le_optValue (M : EpisodicMDP S A) [Fintype A] [Nonempty A] (π : DetPolicy S A)
    (h : ℕ) (s : S) : detValue M π h s ≤ optValue M h s :=
  fhPolicyValue_le_fhOptValue (fun _ _ ↦ Finset.univ) (fun _ _ ↦ Finset.univ_nonempty)
    M.transition M.rewardMean 0 M.horizon (fun _ _ _ ↦ Finset.mem_univ _) h s

/-- Every stochastic policy value is bounded above by the optimal value $V_h^*$. -/
theorem stochValue_le_optValue (M : EpisodicMDP S A) [Fintype A] [Nonempty A]
    (π : StochPolicy S A) :
    ∀ (h : ℕ) (s : S), stochValue M π h s ≤ optValue M h s := by
  intro h
  suffices ∀ d m : ℕ, M.horizon - m ≤ d → ∀ s : S, stochValue M π m s ≤ optValue M m s from
    this (M.horizon - h) h le_rfl
  intro d
  induction d with
  | zero =>
    intro m hm s
    have hle : M.horizon ≤ m := by omega
    simp [hle]
  | succ d ih =>
    intro m hm s
    by_cases hlt : m < M.horizon
    · rw [stochValue_eq_sum_stochActionVal]
      have hmono : stochValue M π (m + 1) ≤ optValue M (m + 1) := ih (m + 1) (by omega)
      have hact : ∀ a : A, stochActionVal M π m s a ≤ optValue M m s := fun a ↦ by
        have h1 := fhActionVal_mono M.transition M.rewardMean m hmono s a
        have h2 : stochActionVal M π m s a =
            fhActionVal M.transition M.rewardMean m (stochValue M π (m + 1)) s a := by
          simp [stochActionVal, hlt]
        have h3 : fhActionVal M.transition M.rewardMean m (optValue M (m + 1)) s a =
            optActionVal M m s a := by simp [optActionVal, hlt]
        exact h2.trans_le (h1.trans (h3.trans_le (optActionVal_le_optValue M m s a)))
      calc ∑ a : A, (π m s a).toReal * stochActionVal M π m s a
          ≤ ∑ a : A, (π m s a).toReal * optValue M m s := by
            gcongr with a
            exact hact a
        _ = (∑ a : A, (π m s a).toReal) * optValue M m s := (Finset.sum_mul _ _ _).symm
        _ = optValue M m s := by rw [PMF.sum_toReal_eq_one, one_mul]
    · have hle : M.horizon ≤ m := Nat.le_of_not_lt hlt
      simp [hle]

/-- Under $[0, 1]$-bounded mean rewards, $0 \le V_h^\pi(s) \le H - h$ for every deterministic
policy $\pi$. -/
lemma detValue_mem_Icc_of_isBoundedReward {M : EpisodicMDP S A}
    (hM : IsBoundedReward M) (π : DetPolicy S A) :
    ∀ (h : ℕ) (s : S), detValue M π h s ∈ Set.Icc 0 ((M.horizon - h : ℕ) : ℝ) := by
  intro h
  suffices ∀ d m : ℕ, M.horizon - m ≤ d → ∀ s : S,
      detValue M π m s ∈ Set.Icc 0 ((M.horizon - m : ℕ) : ℝ) from
    this (M.horizon - h) h le_rfl
  intro d
  induction d with
  | zero =>
    intro m hm s
    have hle : M.horizon ≤ m := by omega
    have hsub : M.horizon - m = 0 := by omega
    simp [hle, hsub]
  | succ d ih =>
    intro m hm s
    by_cases hlt : m < M.horizon
    · rw [detValue_step M π hlt]
      have hr := hM m hlt s (π m s)
      have hnext := ih (m + 1) (by omega)
      have hexp0 : 0 ≤ expectedNextVal M (detValue M π (m + 1)) m s (π m s) :=
        Finset.sum_nonneg fun s' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hnext s').1
      have hexp1 : expectedNextVal M (detValue M π (m + 1)) m s (π m s) ≤
          ((M.horizon - (m + 1) : ℕ) : ℝ) := by
        calc ∑ s' : S, (M.transition m s (π m s) s').toReal * detValue M π (m + 1) s'
            ≤ ∑ s' : S, (M.transition m s (π m s) s').toReal *
                ((M.horizon - (m + 1) : ℕ) : ℝ) := by
              gcongr with s'
              exact (hnext s').2
          _ = (∑ s' : S, (M.transition m s (π m s) s').toReal) *
                ((M.horizon - (m + 1) : ℕ) : ℝ) := (Finset.sum_mul _ _ _).symm
          _ = ((M.horizon - (m + 1) : ℕ) : ℝ) := by rw [PMF.sum_toReal_eq_one, one_mul]
      have hcast : (1 : ℝ) + ((M.horizon - (m + 1) : ℕ) : ℝ) = ((M.horizon - m : ℕ) : ℝ) := by
        have : M.horizon - m = (M.horizon - (m + 1)) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
        ring
      exact ⟨by linarith [hr.1], by linarith [hr.2, hcast]⟩
    · have hle : M.horizon ≤ m := Nat.le_of_not_lt hlt
      have hsub : M.horizon - m = 0 := by omega
      simp [hle, hsub]

lemma detActionVal_mem_Icc_of_isBoundedReward {M : EpisodicMDP S A}
    (hM : IsBoundedReward M) (π : DetPolicy S A) (h : ℕ) (s : S) (a : A) :
    detActionVal M π h s a ∈ Set.Icc 0 ((M.horizon - h : ℕ) : ℝ) := by
  by_cases hlt : h < M.horizon
  · rw [detActionVal_of_lt M π hlt]
    have hr := hM h hlt s a
    have hnext := detValue_mem_Icc_of_isBoundedReward hM π (h + 1)
    have hexp0 : 0 ≤ expectedNextVal M (detValue M π (h + 1)) h s a :=
      Finset.sum_nonneg fun s' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hnext s').1
    have hexp1 : expectedNextVal M (detValue M π (h + 1)) h s a ≤
        ((M.horizon - (h + 1) : ℕ) : ℝ) := by
      calc ∑ s' : S, (M.transition h s a s').toReal * detValue M π (h + 1) s'
          ≤ ∑ s' : S, (M.transition h s a s').toReal * ((M.horizon - (h + 1) : ℕ) : ℝ) := by
            gcongr with s'
            exact (hnext s').2
        _ = (∑ s' : S, (M.transition h s a s').toReal) *
              ((M.horizon - (h + 1) : ℕ) : ℝ) := (Finset.sum_mul _ _ _).symm
        _ = ((M.horizon - (h + 1) : ℕ) : ℝ) := by rw [PMF.sum_toReal_eq_one, one_mul]
    have hcast : (1 : ℝ) + ((M.horizon - (h + 1) : ℕ) : ℝ) = ((M.horizon - h : ℕ) : ℝ) := by
      have : M.horizon - h = (M.horizon - (h + 1)) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]
      ring
    exact ⟨by linarith [hr.1], by linarith [hr.2, hcast]⟩
  · have hle : M.horizon ≤ h := Nat.le_of_not_lt hlt
    have hsub : M.horizon - h = 0 := by omega
    simp [hle, hsub]

/-- Under $[0, 1]$-bounded mean rewards, $0 \le V_h^\pi(s) \le H - h$ for every stochastic policy
$\pi$. -/
theorem stochValue_mem_Icc_of_isBoundedReward {M : EpisodicMDP S A} [Fintype A]
    (hM : IsBoundedReward M) (π : StochPolicy S A) :
    ∀ (h : ℕ) (s : S), stochValue M π h s ∈ Set.Icc 0 ((M.horizon - h : ℕ) : ℝ) := by
  intro h
  suffices ∀ d m : ℕ, M.horizon - m ≤ d → ∀ s : S,
      stochValue M π m s ∈ Set.Icc 0 ((M.horizon - m : ℕ) : ℝ) from
    this (M.horizon - h) h le_rfl
  intro d
  induction d with
  | zero =>
    intro m hm s
    have hle : M.horizon ≤ m := by omega
    have hsub : M.horizon - m = 0 := by omega
    simp [hle, hsub]
  | succ d ih =>
    intro m hm s
    by_cases hlt : m < M.horizon
    · have hnext := ih (m + 1) (by omega)
      have hq : ∀ a : A,
          stochActionVal M π m s a ∈ Set.Icc 0 ((M.horizon - m : ℕ) : ℝ) := fun a ↦ by
        rw [stochActionVal_of_lt M π hlt]
        have hr := hM m hlt s a
        have hexp0 : 0 ≤ expectedNextVal M (stochValue M π (m + 1)) m s a :=
          Finset.sum_nonneg fun s' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hnext s').1
        have hexp1 : expectedNextVal M (stochValue M π (m + 1)) m s a ≤
            ((M.horizon - (m + 1) : ℕ) : ℝ) := by
          calc ∑ s' : S, (M.transition m s a s').toReal * stochValue M π (m + 1) s'
              ≤ ∑ s' : S, (M.transition m s a s').toReal * ((M.horizon - (m + 1) : ℕ) : ℝ) := by
                gcongr with s'
                exact (hnext s').2
            _ = (∑ s' : S, (M.transition m s a s').toReal) *
                  ((M.horizon - (m + 1) : ℕ) : ℝ) := (Finset.sum_mul _ _ _).symm
            _ = ((M.horizon - (m + 1) : ℕ) : ℝ) := by rw [PMF.sum_toReal_eq_one, one_mul]
        have hcast : (1 : ℝ) + ((M.horizon - (m + 1) : ℕ) : ℝ) = ((M.horizon - m : ℕ) : ℝ) := by
          have : M.horizon - m = (M.horizon - (m + 1)) + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one]
          ring
        exact ⟨by linarith [hr.1], by linarith [hr.2, hcast]⟩
      rw [stochValue_eq_sum_stochActionVal]
      refine ⟨Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (hq a).1, ?_⟩
      calc ∑ a : A, (π m s a).toReal * stochActionVal M π m s a
          ≤ ∑ a : A, (π m s a).toReal * ((M.horizon - m : ℕ) : ℝ) := by
            gcongr with a
            exact (hq a).2
        _ = (∑ a : A, (π m s a).toReal) * ((M.horizon - m : ℕ) : ℝ) := (Finset.sum_mul _ _ _).symm
        _ = ((M.horizon - m : ℕ) : ℝ) := by rw [PMF.sum_toReal_eq_one, one_mul]
    · have hle : M.horizon ≤ m := Nat.le_of_not_lt hlt
      have hsub : M.horizon - m = 0 := by omega
      simp [hle, hsub]

lemma optValue_mem_Icc_of_isBoundedReward {M : EpisodicMDP S A} [Fintype A] [Nonempty A]
    (hM : IsBoundedReward M) (h : ℕ) (s : S) :
    optValue M h s ∈ Set.Icc 0 ((M.horizon - h : ℕ) : ℝ) := by
  obtain ⟨π, _, hπ⟩ := exists_fhGreedyPolicy_eq_fhOptValue
    (fun _ _ ↦ Finset.univ) (fun _ _ ↦ Finset.univ_nonempty)
    M.transition M.rewardMean 0 M.horizon
  by_cases hle : h ≤ M.horizon
  · have heq : optValue M h s = detValue M π h s := (congr_fun (hπ h hle) s).symm
    rw [heq]
    exact detValue_mem_Icc_of_isBoundedReward hM π h s
  · have hge : M.horizon ≤ h := by omega
    have hsub : M.horizon - h = 0 := by omega
    simp [hge, hsub]

end Values

/-! ### Target Policy Class $\Pi^\dag$, Worst Action $\pi^-$, and Minimum Gap $\Delta_{\min}$ -/

section TargetPolicy

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- Minimum action-value $\min_{a \in A} Q_h^{\pi^\dag}(s, a)$ under target policy $\pi^\dag$. -/
def minTargetActionVal (M : EpisodicMDP S A) (πDag : DetPolicy S A) (h : ℕ) (s : S) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun a ↦ detActionVal M πDag h s a)

lemma minTargetActionVal_def (M : EpisodicMDP S A) (πDag : DetPolicy S A) (h : ℕ) (s : S) :
    minTargetActionVal M πDag h s =
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ detActionVal M πDag h s a) := by rfl

lemma minTargetActionVal_le (M : EpisodicMDP S A) (πDag : DetPolicy S A) (h : ℕ) (s : S) (a : A) :
    minTargetActionVal M πDag h s ≤ detActionVal M πDag h s a :=
  Finset.inf'_le (fun b ↦ detActionVal M πDag h s b) (Finset.mem_univ a)

/-- Worst-action policy $\pi_h^-(s) \in \arg\min_{a \in A} Q_h^{\pi^\dag}(s, a)$ associated to
target policy $\pi^\dag$. -/
def worstActionPolicy (M : EpisodicMDP S A) (πDag : DetPolicy S A) : DetPolicy S A :=
  fun h s ↦ (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun a ↦ detActionVal M πDag h s a)).choose

@[simp]
lemma detActionVal_worstActionPolicy (M : EpisodicMDP S A) (πDag : DetPolicy S A) (h : ℕ)
    (s : S) :
    detActionVal M πDag h s (worstActionPolicy M πDag h s) = minTargetActionVal M πDag h s :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun a ↦ detActionVal M πDag h s a)).choose_spec.2.symm

lemma detActionVal_worstActionPolicy_le (M : EpisodicMDP S A) (πDag : DetPolicy S A) (h : ℕ)
    (s : S) (a : A) :
    detActionVal M πDag h s (worstActionPolicy M πDag h s) ≤ detActionVal M πDag h s a := by
  rw [detActionVal_worstActionPolicy]
  exact minTargetActionVal_le M πDag h s a

/-- Stagewise gap $\Delta_h(s) = V_h^{\pi^\dag}(s) - \min_{a \in A} Q_h^{\pi^\dag}(s, a)$. -/
def stageGap (M : EpisodicMDP S A) (πDag : DetPolicy S A) (h : ℕ) (s : S) : ℝ :=
  detValue M πDag h s - minTargetActionVal M πDag h s

lemma stageGap_def (M : EpisodicMDP S A) (πDag : DetPolicy S A) (h : ℕ) (s : S) :
    stageGap M πDag h s = detValue M πDag h s - minTargetActionVal M πDag h s := by rfl

lemma stageGap_eq_sub_worst (M : EpisodicMDP S A) (πDag : DetPolicy S A) (h : ℕ) (s : S) :
    stageGap M πDag h s =
      detActionVal M πDag h s (πDag h s) -
        detActionVal M πDag h s (worstActionPolicy M πDag h s) := by
  rw [stageGap, detActionVal_self, detActionVal_worstActionPolicy]

lemma stageGap_nonneg (M : EpisodicMDP S A) (πDag : DetPolicy S A) (h : ℕ) (s : S) :
    0 ≤ stageGap M πDag h s := by
  rw [stageGap, sub_nonneg, ← detActionVal_self]
  exact minTargetActionVal_le M πDag h s (πDag h s)

/-- Non-worst target policy condition $\pi^\dag \in \Pi^\dag$ (Assumption 1):
$V_h^{\pi^\dag}(s) > \min_{a \in A} Q_h^{\pi^\dag}(s, a)$ for all $h < H$ and $s \in S$. -/
def IsTargetPolicy (M : EpisodicMDP S A) (πDag : DetPolicy S A) : Prop :=
  ∀ h < M.horizon, ∀ s : S, minTargetActionVal M πDag h s < detValue M πDag h s

lemma isTargetPolicy_def (M : EpisodicMDP S A) (πDag : DetPolicy S A) :
    IsTargetPolicy M πDag =
      (∀ h < M.horizon, ∀ s : S, minTargetActionVal M πDag h s < detValue M πDag h s) := by rfl

@[simp]
lemma isTargetPolicy_iff {M : EpisodicMDP S A} {πDag : DetPolicy S A} :
    IsTargetPolicy M πDag ↔
      ∀ h < M.horizon, ∀ s : S, minTargetActionVal M πDag h s < detValue M πDag h s := by rfl

lemma IsTargetPolicy.stageGap_pos {M : EpisodicMDP S A} {πDag : DetPolicy S A}
    (hπ : IsTargetPolicy M πDag) {h : ℕ} (hh : h < M.horizon) (s : S) :
    0 < stageGap M πDag h s :=
  sub_pos.mpr (hπ h hh s)

lemma IsTargetPolicy.worst_ne_target {M : EpisodicMDP S A} {πDag : DetPolicy S A}
    (hπ : IsTargetPolicy M πDag) {h : ℕ} (hh : h < M.horizon) (s : S) :
    worstActionPolicy M πDag h s ≠ πDag h s := by
  intro heq
  have hlt := hπ h hh s
  rw [← detActionVal_worstActionPolicy, heq, detActionVal_self] at hlt
  exact lt_irrefl _ hlt

lemma IsTargetPolicy.two_le_card_act [Nonempty S] {M : EpisodicMDP S A} {πDag : DetPolicy S A}
    (hH : 0 < M.horizon) (hπ : IsTargetPolicy M πDag) : 2 ≤ Fintype.card A := by
  classical
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hne := hπ.worst_ne_target hH s₀
  exact Fintype.one_lt_card_iff.mpr ⟨worstActionPolicy M πDag 0 s₀, πDag 0 s₀, hne⟩

/-- Minimum stagewise gap $\Delta_{\min} = \min_{h < H, s \in S} \Delta_h(s)$ (equation (5)). -/
def minGap [Nonempty S] (M : EpisodicMDP S A) (πDag : DetPolicy S A) : ℝ :=
  if hH : 0 < M.horizon then
    ((Finset.range M.horizon) ×ˢ (Finset.univ : Finset S)).inf'
      ((Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hH)).product Finset.univ_nonempty)
      (fun hs ↦ stageGap M πDag hs.1 hs.2)
  else 0

lemma minGap_def [Nonempty S] (M : EpisodicMDP S A) (πDag : DetPolicy S A) :
    minGap M πDag =
      if hH : 0 < M.horizon then
        ((Finset.range M.horizon) ×ˢ (Finset.univ : Finset S)).inf'
          ((Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hH)).product
            Finset.univ_nonempty)
          (fun hs ↦ stageGap M πDag hs.1 hs.2)
      else 0 := by rfl

lemma le_minGap_of_forall [Nonempty S] (M : EpisodicMDP S A) (πDag : DetPolicy S A)
    (hH : 0 < M.horizon) {c : ℝ} (hc : ∀ h < M.horizon, ∀ s : S, c ≤ stageGap M πDag h s) :
    c ≤ minGap M πDag := by
  rw [minGap]
  split_ifs
  rw [Finset.le_inf'_iff]
  rintro ⟨h, s⟩ hm
  exact hc h (Finset.mem_range.mp (Finset.mem_product.mp hm).1) s

lemma minGap_le_stageGap [Nonempty S] (M : EpisodicMDP S A) (πDag : DetPolicy S A)
    {h : ℕ} (hh : h < M.horizon) (s : S) :
    minGap M πDag ≤ stageGap M πDag h s := by
  have hH : 0 < M.horizon := Nat.zero_lt_of_lt hh
  rw [minGap]
  split_ifs
  have hmem : (h, s) ∈ (Finset.range M.horizon) ×ˢ (Finset.univ : Finset S) :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hh, Finset.mem_univ s⟩
  exact Finset.inf'_le (fun hs : ℕ × S ↦ stageGap M πDag hs.1 hs.2) hmem

/-- Under Assumption 1 (`IsTargetPolicy`) and positive horizon $H > 0$, the minimum gap satisfies
$\Delta_{\min} > 0$. -/
theorem minGap_pos [Nonempty S] {M : EpisodicMDP S A} {πDag : DetPolicy S A}
    (hH : 0 < M.horizon) (hπ : IsTargetPolicy M πDag) : 0 < minGap M πDag := by
  rw [minGap]
  split_ifs
  rw [Finset.lt_inf'_iff]
  rintro ⟨h, s⟩ hmem
  exact hπ.stageGap_pos (Finset.mem_range.mp (Finset.mem_product.mp hmem).1) s

/-- Under $[0, 1]$-bounded mean rewards and $H > 0$, $\Delta_{\min} \le 1$ (since at the final
step $h = H - 1$, continuation values vanish and $Q_{H-1}^\dag \in [0, 1]$). -/
theorem minGap_le_one [Nonempty S] {M : EpisodicMDP S A} (hM : IsBoundedReward M)
    (πDag : DetPolicy S A) : minGap M πDag ≤ 1 := by
  by_cases hH : 0 < M.horizon
  · obtain ⟨s₀⟩ := ‹Nonempty S›
    have hlt : M.horizon - 1 < M.horizon := by omega
    have hle := minGap_le_stageGap M πDag hlt s₀
    have hv := detValue_mem_Icc_of_isBoundedReward hM πDag (M.horizon - 1) s₀
    have hq := detActionVal_mem_Icc_of_isBoundedReward hM πDag (M.horizon - 1) s₀
      (worstActionPolicy M πDag (M.horizon - 1) s₀)
    have hsub : M.horizon - (M.horizon - 1) = 1 := by omega
    rw [hsub, Nat.cast_one] at hv
    rw [stageGap_eq_sub_worst, detActionVal_self] at hle
    linarith [hv.2, hq.1]
  · simp [minGap, hH]

end TargetPolicy

end Papers.arxiv_2110_04471
