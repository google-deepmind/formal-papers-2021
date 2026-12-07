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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Probability.Kernel.Composition.KernelLemmas
import Mathlib.Probability.Kernel.Integral
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Horizon Sequential Decision-Making and Target-Policy Distortion

Sequential decision-making environment, agent policy, finite-horizon Bellman value and optimal
value recursions, cumulative advantage sums, and target-policy squared-regret distortion—both
on general measurable spaces `(A, O)` (via Markov kernels and Bochner integrals) and in discrete
finite-alphabet specialization—for `arXiv:2110.13973v1` (*The Value of Information When Deciding
What to Learn*, Dilip Arumugam and Benjamin Van Roy), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_13973.ActionObsHistory`, `Papers.arxiv_2110_13973.appendHistory`,
  `Papers.arxiv_2110_13973.measurable_appendHistory`.
- General measurable spaces (`[MeasurableSpace A] [MeasurableSpace O]`):
  `Papers.arxiv_2110_13973.MeasSeqDecisionEnv`,
  `Papers.arxiv_2110_13973.MeasSeqDecisionEnv.IsMarkovian`,
  `Papers.arxiv_2110_13973.MeasSeqDecisionEnv.IsBandit`,
  `Papers.arxiv_2110_13973.MeasSeqDecisionEnv.ofBandit`,
  `Papers.arxiv_2110_13973.MeasAgentPolicy`, `Papers.arxiv_2110_13973.measPolicyValueFrom`,
  `Papers.arxiv_2110_13973.measPolicyQValueFrom`, `Papers.arxiv_2110_13973.measExpectedReturn`,
  `Papers.arxiv_2110_13973.measOptimalClassValue`,
  `Papers.arxiv_2110_13973.measOptimalValueFrom`,
  `Papers.arxiv_2110_13973.measOptimalQValueFrom`,
  `Papers.arxiv_2110_13973.measExpectedAdvantageSum`,
  `Papers.arxiv_2110_13973.measRlPolicyDistortion`,
  `Papers.arxiv_2110_13973.measPolicyValueFrom_le_measOptimalValueFrom`,
  `Papers.arxiv_2110_13973.measOptimalClassValue_univ_eq_measOptimalValueFrom`,
  `Papers.arxiv_2110_13973.measOptimalClassValue_univ_eq_measOptimalValueFrom_of_countable`,
  `Papers.arxiv_2110_13973.measExpectedReturn_ofBandit_const`,
  `Papers.arxiv_2110_13973.measOptimalValueFrom_ofBandit`,
  `Papers.arxiv_2110_13973.measExpectedAdvantageSum_eq_optimalValue_sub_policyValue`,
  `Papers.arxiv_2110_13973.measRlPolicyDistortion_eq_sq_expectedAdvantageSum`.
- Discrete finite-alphabet specialization (`[Fintype A] [Fintype O]`):
  `Papers.arxiv_2110_13973.SeqDecisionEnv`,
  `Papers.arxiv_2110_13973.SeqDecisionEnv.IsMarkovian`,
  `Papers.arxiv_2110_13973.SeqDecisionEnv.IsBandit`,
  `Papers.arxiv_2110_13973.SeqDecisionEnv.ofBandit`, `Papers.arxiv_2110_13973.AgentPolicy`,
  `Papers.arxiv_2110_13973.policyValueFrom`, `Papers.arxiv_2110_13973.policyQValueFrom`,
  `Papers.arxiv_2110_13973.expectedReturn`, `Papers.arxiv_2110_13973.optimalClassValue`,
  `Papers.arxiv_2110_13973.optimalValueFrom`, `Papers.arxiv_2110_13973.optimalQValueFrom`,
  `Papers.arxiv_2110_13973.expectedAdvantageSum`, `Papers.arxiv_2110_13973.rlPolicyDistortion`.

## Source correspondence

In `neurips_arxiv.tex` (`arXiv:2110.13973v1`):
- Section 2.1 (lines 140–156): `ActionObsHistory`, `appendHistory`,
  `MeasSeqDecisionEnv` / `SeqDecisionEnv` (`IsMarkovian`, `IsBandit`, `ofBandit`),
  `MeasAgentPolicy` / `AgentPolicy`, `measPolicyValueFrom` / `policyValueFrom`,
  `measPolicyQValueFrom` / `policyQValueFrom`, `measExpectedReturn` / `expectedReturn`,
  `measOptimalClassValue` / `optimalClassValue`,
  `measPolicyValueFrom_le_measOptimalValueFrom`,
  `measOptimalClassValue_univ_eq_measOptimalValueFrom`,
  `measExpectedReturn_ofBandit_const`, `measOptimalValueFrom_ofBandit`.
- Section 2.4 (lines 231–244): `measOptimalValueFrom` / `optimalValueFrom`,
  `measOptimalQValueFrom` / `optimalQValueFrom`,
  `measExpectedAdvantageSum` / `expectedAdvantageSum`,
  `measRlPolicyDistortion` / `rlPolicyDistortion`,
  `measExpectedAdvantageSum_eq_optimalValue_sub_policyValue`,
  `measRlPolicyDistortion_eq_sq_expectedAdvantageSum`.

## Formalization Notes

`MeasSeqDecisionEnv`, `MeasAgentPolicy`, and their Bellman value and policy-distortion operators
handle arbitrary measurable action and observation spaces `(A, O)` (matching Section 2.1 and
Section 2.4 of `neurips_arxiv.tex`), with uniform reward-bound and Bellman-measurability guards;
the finite-alphabet `PMF` specializations (`SeqDecisionEnv`, `AgentPolicy`) are retained alongside
bridge conversions. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Set

namespace Papers.arxiv_2110_13973

section SeqEnvBasic

variable {A O : Type*}

/-- Action-observation history $H_t = (A_0, O_1, \dots, A_{t-1}, O_t)$ of length `t`. -/
abbrev ActionObsHistory (A O : Type*) (t : ℕ) : Type _ := Fin t → A × O

/-- Append a single action-observation pair `(a, o)` to a length-`t` history. -/
def appendHistory {t : ℕ} (h : ActionObsHistory A O t) (a : A) (o : O) :
    ActionObsHistory A O (t + 1) :=
  Fin.snoc h (a, o)

lemma appendHistory_def {t : ℕ} (h : ActionObsHistory A O t) (a : A) (o : O) :
    appendHistory h a o = Fin.snoc h (a, o) := by rfl

@[simp, grind =]
theorem appendHistory_castSucc {t : ℕ} (h : ActionObsHistory A O t) (a : A) (o : O) (i : Fin t) :
    appendHistory h a o i.castSucc = h i := by
  simp [appendHistory]

@[simp, grind =]
theorem appendHistory_last {t : ℕ} (h : ActionObsHistory A O t) (a : A) (o : O) :
    appendHistory h a o (Fin.last t) = (a, o) := by
  simp [appendHistory]

/-- Sequential decision-making environment $\mathcal{E} = \langle \mathcal{A}, \mathcal{O},
\rho, r \rangle$ specifying history-conditioned next-observation distributions and rewards. -/
@[ext]
structure SeqDecisionEnv (A O : Type*) where
  /-- History-conditioned next-observation kernel $\rho(\cdot \mid H_t, A_t)$. -/
  obsKernel : (t : ℕ) → ActionObsHistory A O t → A → PMF O
  /-- Per-step reward function $r(H_t, A_t, O_{t+1})$. -/
  reward : (t : ℕ) → ActionObsHistory A O t → A → O → ℝ

/-- A sequential environment is Markovian when at every positive step `t + 1`, next-observation
laws and rewards depend on the history `h` only through the most recent observation `O_t`. -/
def SeqDecisionEnv.IsMarkovian (env : SeqDecisionEnv A O) : Prop :=
  ∀ (t : ℕ) (h₁ h₂ : ActionObsHistory A O (t + 1)),
    (h₁ (Fin.last t)).2 = (h₂ (Fin.last t)).2 →
    ∀ a : A, env.obsKernel (t + 1) h₁ a = env.obsKernel (t + 1) h₂ a ∧
      ∀ o : O, env.reward (t + 1) h₁ a o = env.reward (t + 1) h₂ a o

lemma SeqDecisionEnv.isMarkovian_def (env : SeqDecisionEnv A O) :
    env.IsMarkovian =
      ∀ (t : ℕ) (h₁ h₂ : ActionObsHistory A O (t + 1)),
        (h₁ (Fin.last t)).2 = (h₂ (Fin.last t)).2 →
        ∀ a : A, env.obsKernel (t + 1) h₁ a = env.obsKernel (t + 1) h₂ a ∧
          ∀ o : O, env.reward (t + 1) h₁ a o = env.reward (t + 1) h₂ a o := by rfl

@[simp, grind =]
theorem SeqDecisionEnv.isMarkovian_iff (env : SeqDecisionEnv A O) :
    env.IsMarkovian ↔
      ∀ (t : ℕ) (h₁ h₂ : ActionObsHistory A O (t + 1)),
        (h₁ (Fin.last t)).2 = (h₂ (Fin.last t)).2 →
        ∀ a : A, env.obsKernel (t + 1) h₁ a = env.obsKernel (t + 1) h₂ a ∧
          ∀ o : O, env.reward (t + 1) h₁ a o = env.reward (t + 1) h₂ a o := by rfl

/-- A sequential environment is a multi-armed bandit when next-observation laws and rewards
depend exclusively on the most recent action `A_t`, independent of time and history. -/
def SeqDecisionEnv.IsBandit (env : SeqDecisionEnv A O) : Prop :=
  ∃ (ν : A → PMF O) (r : A → O → ℝ),
    (∀ t h a, env.obsKernel t h a = ν a) ∧ (∀ t h a o, env.reward t h a o = r a o)

lemma SeqDecisionEnv.isBandit_def (env : SeqDecisionEnv A O) :
    env.IsBandit =
      ∃ (ν : A → PMF O) (r : A → O → ℝ),
        (∀ t h a, env.obsKernel t h a = ν a) ∧ (∀ t h a o, env.reward t h a o = r a o) := by rfl

@[simp, grind =]
theorem SeqDecisionEnv.isBandit_iff (env : SeqDecisionEnv A O) :
    env.IsBandit ↔
      ∃ (ν : A → PMF O) (r : A → O → ℝ),
        (∀ t h a, env.obsKernel t h a = ν a) ∧ (∀ t h a o, env.reward t h a o = r a o) := by rfl

/-- Every stationary multi-armed bandit environment satisfies the Markovian property. -/
theorem SeqDecisionEnv.IsBandit.isMarkovian {env : SeqDecisionEnv A O} (hb : env.IsBandit) :
    env.IsMarkovian := by
  rcases hb with ⟨ν, r, hν, hr⟩
  intro t h₁ h₂ _ a
  exact ⟨by rw [hν, hν], fun o ↦ by rw [hr, hr]⟩

/-- Construct a stationary multi-armed bandit `SeqDecisionEnv` from an arm observation kernel
`ν : A → PMF O` and reward function `r : A → O → ℝ`. -/
def SeqDecisionEnv.ofBandit (ν : A → PMF O) (r : A → O → ℝ) : SeqDecisionEnv A O where
  obsKernel := fun _ _ a ↦ ν a
  reward := fun _ _ a o ↦ r a o

lemma SeqDecisionEnv.ofBandit_def (ν : A → PMF O) (r : A → O → ℝ) :
    SeqDecisionEnv.ofBandit ν r = ⟨fun _ _ a ↦ ν a, fun _ _ a o ↦ r a o⟩ := by rfl

@[simp, grind =]
theorem SeqDecisionEnv.obsKernel_ofBandit (ν : A → PMF O) (r : A → O → ℝ) (t : ℕ)
    (h : ActionObsHistory A O t) (a : A) :
    (SeqDecisionEnv.ofBandit ν r).obsKernel t h a = ν a := by rfl

@[simp, grind =]
theorem SeqDecisionEnv.reward_ofBandit (ν : A → PMF O) (r : A → O → ℝ) (t : ℕ)
    (h : ActionObsHistory A O t) (a : A) (o : O) :
    (SeqDecisionEnv.ofBandit ν r).reward t h a o = r a o := by rfl

/-- Any environment built via `SeqDecisionEnv.ofBandit` satisfies `SeqDecisionEnv.IsBandit`. -/
theorem SeqDecisionEnv.isBandit_ofBandit (ν : A → PMF O) (r : A → O → ℝ) :
    (SeqDecisionEnv.ofBandit ν r).IsBandit := by
  exact ⟨ν, r, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- History-dependent stochastic agent policy $\pi : \mathcal{H} \to \Delta(\mathcal{A})$. -/
abbrev AgentPolicy (A O : Type*) : Type _ := (t : ℕ) → ActionObsHistory A O t → PMF A

end SeqEnvBasic

section SeqPolicyEvaluation

variable {A O : Type*} [Fintype A] [Fintype O]

/-- Expected cumulative reward from step `t` at history `h` over `rem` remaining steps under
environment `env` and policy `π`. -/
def policyValueFrom (env : SeqDecisionEnv A O) (π : AgentPolicy A O) :
    (rem t : ℕ) → ActionObsHistory A O t → ℝ
  | 0, _, _ => 0
  | rem + 1, t, h =>
    ∑ a : A, (π t h a).toReal *
      ∑ o : O, (env.obsKernel t h a o).toReal *
        (env.reward t h a o + policyValueFrom env π rem (t + 1) (appendHistory h a o))

@[simp, grind =]
theorem policyValueFrom_zero (env : SeqDecisionEnv A O) (π : AgentPolicy A O) (t : ℕ)
    (h : ActionObsHistory A O t) :
    policyValueFrom env π 0 t h = 0 := by rfl

@[simp, grind =]
theorem policyValueFrom_succ (env : SeqDecisionEnv A O) (π : AgentPolicy A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) :
    policyValueFrom env π (rem + 1) t h =
      ∑ a : A, (π t h a).toReal *
        ∑ o : O, (env.obsKernel t h a o).toReal *
          (env.reward t h a o + policyValueFrom env π rem (t + 1) (appendHistory h a o)) := by rfl

/-- Action-value $Q^\pi(H_t, a)$ from step `t` with `rem` steps remaining after the immediate
transition. -/
def policyQValueFrom (env : SeqDecisionEnv A O) (π : AgentPolicy A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) (a : A) : ℝ :=
  ∑ o : O, (env.obsKernel t h a o).toReal *
    (env.reward t h a o + policyValueFrom env π rem (t + 1) (appendHistory h a o))

lemma policyQValueFrom_def (env : SeqDecisionEnv A O) (π : AgentPolicy A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) (a : A) :
    policyQValueFrom env π rem t h a =
      ∑ o : O, (env.obsKernel t h a o).toReal *
        (env.reward t h a o + policyValueFrom env π rem (t + 1) (appendHistory h a o)) := by rfl

/-- Bellman expectation relation expressing `policyValueFrom` at horizon `rem + 1` via
`policyQValueFrom`. -/
theorem policyValueFrom_succ_eq_sum_policyQValueFrom (env : SeqDecisionEnv A O)
    (π : AgentPolicy A O) (rem t : ℕ) (h : ActionObsHistory A O t) :
    policyValueFrom env π (rem + 1) t h =
      ∑ a : A, (π t h a).toReal * policyQValueFrom env π rem t h a := by rfl

/-- Finite-horizon expected return $\overline{V}^\pi = \mathbb{E}[\sum_{t=0}^{T-1} R_{t+1}
\mid \mathcal{E}]$ starting from the empty history `Fin.elim0`. -/
def expectedReturn (env : SeqDecisionEnv A O) (T : ℕ) (π : AgentPolicy A O) : ℝ :=
  policyValueFrom env π T 0 Fin.elim0

lemma expectedReturn_def (env : SeqDecisionEnv A O) (T : ℕ) (π : AgentPolicy A O) :
    expectedReturn env T π = policyValueFrom env π T 0 Fin.elim0 := by rfl

@[simp, grind =]
theorem expectedReturn_zero (env : SeqDecisionEnv A O) (π : AgentPolicy A O) :
    expectedReturn env 0 π = 0 := by rfl

/-- Optimal value $\overline{V}^\star = \sup_{\pi \in \Pi} \overline{V}^\pi$ over a policy class
`policyClass`. -/
def optimalClassValue (env : SeqDecisionEnv A O) (T : ℕ)
    (policyClass : Set (AgentPolicy A O)) : ℝ :=
  sSup (expectedReturn env T '' policyClass)

lemma optimalClassValue_def (env : SeqDecisionEnv A O) (T : ℕ)
    (policyClass : Set (AgentPolicy A O)) :
    optimalClassValue env T policyClass = sSup (expectedReturn env T '' policyClass) := by rfl

end SeqPolicyEvaluation

section SeqOptimalValue

variable {A O : Type*} [Fintype A] [Nonempty A] [Fintype O]

/-- Optimal finite-horizon value $V^\star(H_t)$ from step `t` with `rem` remaining steps, defined
by backward Bellman optimality induction. -/
def optimalValueFrom (env : SeqDecisionEnv A O) : (rem t : ℕ) → ActionObsHistory A O t → ℝ
  | 0, _, _ => 0
  | rem + 1, t, h =>
    Finset.univ.sup' Finset.univ_nonempty fun a ↦
      ∑ o : O, (env.obsKernel t h a o).toReal *
        (env.reward t h a o + optimalValueFrom env rem (t + 1) (appendHistory h a o))

@[simp, grind =]
theorem optimalValueFrom_zero (env : SeqDecisionEnv A O) (t : ℕ) (h : ActionObsHistory A O t) :
    optimalValueFrom env 0 t h = 0 := by rfl

@[simp, grind =]
theorem optimalValueFrom_succ (env : SeqDecisionEnv A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) :
    optimalValueFrom env (rem + 1) t h =
      Finset.univ.sup' Finset.univ_nonempty fun a ↦
        ∑ o : O, (env.obsKernel t h a o).toReal *
          (env.reward t h a o + optimalValueFrom env rem (t + 1) (appendHistory h a o)) := by rfl

/-- Optimal action-value $Q^\star(H_t, a)$ from step `t` with `rem` steps remaining after the
current transition. -/
def optimalQValueFrom (env : SeqDecisionEnv A O) (rem t : ℕ) (h : ActionObsHistory A O t)
    (a : A) : ℝ :=
  ∑ o : O, (env.obsKernel t h a o).toReal *
    (env.reward t h a o + optimalValueFrom env rem (t + 1) (appendHistory h a o))

lemma optimalQValueFrom_def (env : SeqDecisionEnv A O) (rem t : ℕ) (h : ActionObsHistory A O t)
    (a : A) :
    optimalQValueFrom env rem t h a =
      ∑ o : O, (env.obsKernel t h a o).toReal *
        (env.reward t h a o + optimalValueFrom env rem (t + 1) (appendHistory h a o)) := by rfl

/-- Bellman optimality relation expressing `optimalValueFrom` at `rem + 1` as the maximum of
`optimalQValueFrom` over actions. -/
theorem optimalValueFrom_succ_eq_sup_optimalQValueFrom (env : SeqDecisionEnv A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) :
    optimalValueFrom env (rem + 1) t h =
      Finset.univ.sup' Finset.univ_nonempty (optimalQValueFrom env rem t h) := by rfl

/-- Every action's `optimalQValueFrom` is bounded above by `optimalValueFrom` at `rem + 1`. -/
theorem optimalQValueFrom_le_optimalValueFrom_succ (env : SeqDecisionEnv A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) (a : A) :
    optimalQValueFrom env rem t h a ≤ optimalValueFrom env (rem + 1) t h := by
  rw [optimalValueFrom_succ_eq_sup_optimalQValueFrom]
  exact Finset.le_sup' (optimalQValueFrom env rem t h) (Finset.mem_univ a)

/-- Some action attains `optimalValueFrom env (rem + 1) t h`. -/
theorem exists_optimalQValueFrom_eq_optimalValueFrom_succ (env : SeqDecisionEnv A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) :
    ∃ a : A, optimalQValueFrom env rem t h a = optimalValueFrom env (rem + 1) t h := by
  rw [optimalValueFrom_succ_eq_sup_optimalQValueFrom]
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (optimalQValueFrom env rem t h)
  exact ⟨a, ha.symm⟩

/-- Expected cumulative suboptimality gap
$\mathbb{E}_\pi[\sum_{t'=t}^{t + \mathrm{rem} - 1} (V^\star(H_{t'}) - Q^\star(H_{t'}, A_{t'}))
\mid \mathcal{E}, H_t = h]$ along trajectories generated by `π` in `env`. -/
def expectedAdvantageSum (env : SeqDecisionEnv A O) (π : AgentPolicy A O) :
    (rem t : ℕ) → ActionObsHistory A O t → ℝ
  | 0, _, _ => 0
  | rem + 1, t, h =>
    ∑ a : A, (π t h a).toReal *
      ((optimalValueFrom env (rem + 1) t h - optimalQValueFrom env rem t h a) +
        ∑ o : O, (env.obsKernel t h a o).toReal *
          expectedAdvantageSum env π rem (t + 1) (appendHistory h a o))

@[simp, grind =]
theorem expectedAdvantageSum_zero (env : SeqDecisionEnv A O) (π : AgentPolicy A O) (t : ℕ)
    (h : ActionObsHistory A O t) :
    expectedAdvantageSum env π 0 t h = 0 := by rfl

@[simp, grind =]
theorem expectedAdvantageSum_succ (env : SeqDecisionEnv A O) (π : AgentPolicy A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) :
    expectedAdvantageSum env π (rem + 1) t h =
      ∑ a : A, (π t h a).toReal *
        ((optimalValueFrom env (rem + 1) t h - optimalQValueFrom env rem t h a) +
          ∑ o : O, (env.obsKernel t h a o).toReal *
            expectedAdvantageSum env π rem (t + 1) (appendHistory h a o)) := by rfl

/-- Squared value-shortfall distortion $(V^\star(H_t) - V^{\pi_\chi}(H_t))^2$ of a target policy
`π_χ` in environment `env` at history `h` with `rem` steps remaining. -/
def rlPolicyDistortion (env : SeqDecisionEnv A O) (rem t : ℕ) (h : ActionObsHistory A O t)
    (π_χ : AgentPolicy A O) : ℝ :=
  (optimalValueFrom env rem t h - policyValueFrom env π_χ rem t h) ^ 2

lemma rlPolicyDistortion_def (env : SeqDecisionEnv A O) (rem t : ℕ) (h : ActionObsHistory A O t)
    (π_χ : AgentPolicy A O) :
    rlPolicyDistortion env rem t h π_χ =
      (optimalValueFrom env rem t h - policyValueFrom env π_χ rem t h) ^ 2 := by rfl

@[simp, grind =]
theorem rlPolicyDistortion_zero (env : SeqDecisionEnv A O) (t : ℕ) (h : ActionObsHistory A O t)
    (π_χ : AgentPolicy A O) :
    rlPolicyDistortion env 0 t h π_χ = 0 := by
  rw [rlPolicyDistortion_def env 0 t h π_χ, optimalValueFrom_zero, policyValueFrom_zero,
    sub_self, zero_pow two_ne_zero]

/-- Reinforcement-learning policy distortion is always nonnegative. -/
theorem rlPolicyDistortion_nonneg (env : SeqDecisionEnv A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) (π_χ : AgentPolicy A O) :
    0 ≤ rlPolicyDistortion env rem t h π_χ := by
  rw [rlPolicyDistortion_def env rem t h π_χ]
  exact sq_nonneg _

end SeqOptimalValue

section MeasSeqEnv

open MeasureTheory ProbabilityTheory

/-- History-appending map `(h, a, o) ↦ appendHistory h a o` is measurable on product measurable
spaces. -/
theorem measurable_appendHistory {A O : Type*} [MeasurableSpace A] [MeasurableSpace O] (t : ℕ) :
    Measurable (fun z : (ActionObsHistory A O t × A) × O ↦ appendHistory z.1.1 z.1.2 z.2) := by
  refine measurable_pi_iff.mpr fun i ↦ Fin.lastCases ?_ ?_ i
  · simp only [appendHistory_last]; fun_prop
  · intro j
    simp only [appendHistory_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst.fst

/-- General measurable-space sequential decision-making environment
$\mathcal{E} = \langle \mathcal{A}, \mathcal{O}, \rho, r \rangle$ with Markov observation
kernels $\rho : \mathcal{H}_t \times \mathcal{A} \to \Delta(\mathcal{O})$ and measurable reward
functions $r : \mathcal{H}_t \times \mathcal{A} \times \mathcal{O} \to \mathbb{R}$. -/
structure MeasSeqDecisionEnv (A O : Type*) [MeasurableSpace A] [MeasurableSpace O] where
  /-- History-conditioned Markov observation kernel $\rho(\cdot \mid H_t, A_t)$. -/
  obsKernel : (t : ℕ) → Kernel (ActionObsHistory A O t × A) O
  /-- Each observation kernel is a Markov kernel. -/
  isMarkov_obsKernel : ∀ t, IsMarkovKernel (obsKernel t)
  /-- Per-step reward function $r(H_t, A_t, O_{t+1})$. -/
  reward : (t : ℕ) → ActionObsHistory A O t → A → O → ℝ
  /-- Joint measurability of the per-step reward on `(H_t × A) × O`. -/
  measurable_reward : ∀ t, Measurable (fun z : (ActionObsHistory A O t × A) × O ↦
    reward t z.1.1 z.1.2 z.2)

attribute [instance] MeasSeqDecisionEnv.isMarkov_obsKernel

/-- A measurable sequential environment is Markovian when at every step `t + 1`, observation
distributions and rewards depend on history only through the most recent observation `O_t`. -/
def MeasSeqDecisionEnv.IsMarkovian {A O : Type*} [MeasurableSpace A] [MeasurableSpace O]
    (env : MeasSeqDecisionEnv A O) : Prop :=
  ∀ (t : ℕ) (h₁ h₂ : ActionObsHistory A O (t + 1)),
    (h₁ (Fin.last t)).2 = (h₂ (Fin.last t)).2 →
    ∀ a : A, env.obsKernel (t + 1) (h₁, a) = env.obsKernel (t + 1) (h₂, a) ∧
      ∀ o : O, env.reward (t + 1) h₁ a o = env.reward (t + 1) h₂ a o

lemma MeasSeqDecisionEnv.isMarkovian_def {A O : Type*} [MeasurableSpace A] [MeasurableSpace O]
    (env : MeasSeqDecisionEnv A O) :
    env.IsMarkovian =
      ∀ (t : ℕ) (h₁ h₂ : ActionObsHistory A O (t + 1)),
        (h₁ (Fin.last t)).2 = (h₂ (Fin.last t)).2 →
        ∀ a : A, env.obsKernel (t + 1) (h₁, a) = env.obsKernel (t + 1) (h₂, a) ∧
          ∀ o : O, env.reward (t + 1) h₁ a o = env.reward (t + 1) h₂ a o := by rfl

/-- A measurable sequential environment is a stationary multi-armed bandit when observation laws
and rewards depend solely on the selected action `A_t`. -/
def MeasSeqDecisionEnv.IsBandit {A O : Type*} [MeasurableSpace A] [MeasurableSpace O]
    (env : MeasSeqDecisionEnv A O) : Prop :=
  ∃ (ν : Kernel A O) (_ : IsMarkovKernel ν) (r : A → O → ℝ),
    Measurable (Function.uncurry r) ∧
      (∀ t h a, env.obsKernel t (h, a) = ν a) ∧
      (∀ t h a o, env.reward t h a o = r a o)

lemma MeasSeqDecisionEnv.isBandit_def {A O : Type*} [MeasurableSpace A] [MeasurableSpace O]
    (env : MeasSeqDecisionEnv A O) :
    env.IsBandit =
      ∃ (ν : Kernel A O) (_ : IsMarkovKernel ν) (r : A → O → ℝ),
        Measurable (Function.uncurry r) ∧
          (∀ t h a, env.obsKernel t (h, a) = ν a) ∧
          (∀ t h a o, env.reward t h a o = r a o) := by rfl

/-- Every stationary multi-armed bandit `MeasSeqDecisionEnv` is Markovian. -/
theorem MeasSeqDecisionEnv.IsBandit.isMarkovian {A O : Type*} [MeasurableSpace A]
    [MeasurableSpace O] {env : MeasSeqDecisionEnv A O} (hb : env.IsBandit) :
    env.IsMarkovian := by
  rcases hb with ⟨ν, _, r, _, hobs, hrew⟩
  intro t h₁ h₂ _ a
  exact ⟨by rw [hobs, hobs], fun o ↦ by rw [hrew, hrew]⟩

/-- Construct a stationary multi-armed bandit `MeasSeqDecisionEnv` from an arm observation
Markov kernel `ν : Kernel A O` and measurable reward function `r : A → O → ℝ`. -/
def MeasSeqDecisionEnv.ofBandit {A O : Type*} [MeasurableSpace A] [MeasurableSpace O]
    (ν : Kernel A O) [IsMarkovKernel ν] (r : A → O → ℝ)
    (hr : Measurable (Function.uncurry r)) : MeasSeqDecisionEnv A O where
  obsKernel := fun _ ↦ ν.comap Prod.snd measurable_snd
  isMarkov_obsKernel := fun _ ↦ inferInstance
  reward := fun _ _ a o ↦ r a o
  measurable_reward := fun _ ↦ hr.comp (measurable_fst.snd.prodMk measurable_snd)

lemma MeasSeqDecisionEnv.ofBandit_def {A O : Type*} [MeasurableSpace A] [MeasurableSpace O]
    (ν : Kernel A O) [IsMarkovKernel ν] (r : A → O → ℝ)
    (hr : Measurable (Function.uncurry r)) :
    MeasSeqDecisionEnv.ofBandit ν r hr =
      ⟨fun _ ↦ ν.comap Prod.snd measurable_snd, fun _ ↦ inferInstance,
        fun _ _ a o ↦ r a o, fun _ ↦ hr.comp (measurable_fst.snd.prodMk measurable_snd)⟩ := by rfl

@[simp, grind =]
theorem MeasSeqDecisionEnv.obsKernel_ofBandit {A O : Type*} [MeasurableSpace A]
    [MeasurableSpace O] (ν : Kernel A O) [IsMarkovKernel ν] (r : A → O → ℝ)
    (hr : Measurable (Function.uncurry r)) (t : ℕ) (h : ActionObsHistory A O t) (a : A) :
    (MeasSeqDecisionEnv.ofBandit ν r hr).obsKernel t (h, a) = ν a := by
  rfl

@[simp, grind =]
theorem MeasSeqDecisionEnv.reward_ofBandit {A O : Type*} [MeasurableSpace A] [MeasurableSpace O]
    (ν : Kernel A O) [IsMarkovKernel ν] (r : A → O → ℝ)
    (hr : Measurable (Function.uncurry r)) (t : ℕ) (h : ActionObsHistory A O t)
    (a : A) (o : O) :
    (MeasSeqDecisionEnv.ofBandit ν r hr).reward t h a o = r a o := by
  rfl

/-- Any environment built via `MeasSeqDecisionEnv.ofBandit` satisfies `IsBandit`. -/
theorem MeasSeqDecisionEnv.isBandit_ofBandit {A O : Type*} [MeasurableSpace A]
    [MeasurableSpace O] (ν : Kernel A O) [IsMarkovKernel ν] (r : A → O → ℝ)
    (hr : Measurable (Function.uncurry r)) :
    (MeasSeqDecisionEnv.ofBandit ν r hr).IsBandit :=
  ⟨ν, inferInstance, r, hr, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- History-dependent stochastic agent policy $\pi : \mathcal{H} \to \Delta(\mathcal{A})$
represented by Markov action kernels over arbitrary measurable spaces `(A, O)`. -/
structure MeasAgentPolicy (A O : Type*) [MeasurableSpace A] [MeasurableSpace O] where
  /-- History-conditioned Markov action selection kernel $\pi(\cdot \mid H_t)$. -/
  actKernel : (t : ℕ) → Kernel (ActionObsHistory A O t) A
  /-- Each action selection kernel is a Markov kernel. -/
  isMarkov_actKernel : ∀ t, IsMarkovKernel (actKernel t)

attribute [instance] MeasAgentPolicy.isMarkov_actKernel

section MeasSeqPolicyEvaluation

variable {A O : Type*} [MeasurableSpace A] [MeasurableSpace O]

/-- Expected cumulative reward from step `t` at history `h` over `rem` remaining steps under
measurable environment `env` and policy `π`. -/
def measPolicyValueFrom (env : MeasSeqDecisionEnv A O) (π : MeasAgentPolicy A O) :
    (rem t : ℕ) → ActionObsHistory A O t → ℝ
  | 0, _, _ => 0
  | rem + 1, t, h =>
    ∫ a, (∫ o, env.reward t h a o +
      measPolicyValueFrom env π rem (t + 1) (appendHistory h a o) ∂(env.obsKernel t (h, a)))
      ∂(π.actKernel t h)

@[simp, grind =]
theorem measPolicyValueFrom_zero (env : MeasSeqDecisionEnv A O) (π : MeasAgentPolicy A O)
    (t : ℕ) (h : ActionObsHistory A O t) :
    measPolicyValueFrom env π 0 t h = 0 := by rfl

@[simp, grind =]
theorem measPolicyValueFrom_succ (env : MeasSeqDecisionEnv A O) (π : MeasAgentPolicy A O)
    (rem t : ℕ) (h : ActionObsHistory A O t) :
    measPolicyValueFrom env π (rem + 1) t h =
      ∫ a, (∫ o, env.reward t h a o +
        measPolicyValueFrom env π rem (t + 1) (appendHistory h a o) ∂(env.obsKernel t (h, a)))
        ∂(π.actKernel t h) := by rfl

/-- Action-value $Q^\pi(H_t, a)$ on general measurable spaces `(A, O)`. -/
def measPolicyQValueFrom (env : MeasSeqDecisionEnv A O) (π : MeasAgentPolicy A O)
    (rem t : ℕ) (h : ActionObsHistory A O t) (a : A) : ℝ :=
  ∫ o, env.reward t h a o +
    measPolicyValueFrom env π rem (t + 1) (appendHistory h a o) ∂(env.obsKernel t (h, a))

lemma measPolicyQValueFrom_def (env : MeasSeqDecisionEnv A O) (π : MeasAgentPolicy A O)
    (rem t : ℕ) (h : ActionObsHistory A O t) (a : A) :
    measPolicyQValueFrom env π rem t h a =
      ∫ o, env.reward t h a o +
        measPolicyValueFrom env π rem (t + 1) (appendHistory h a o)
          ∂(env.obsKernel t (h, a)) := by rfl

/-- Bellman expectation relation expressing `measPolicyValueFrom` via `measPolicyQValueFrom`. -/
theorem measPolicyValueFrom_succ_eq_integral_measPolicyQValueFrom
    (env : MeasSeqDecisionEnv A O) (π : MeasAgentPolicy A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) :
    measPolicyValueFrom env π (rem + 1) t h =
      ∫ a, measPolicyQValueFrom env π rem t h a ∂(π.actKernel t h) := by rfl

/-- Finite-horizon expected return $\overline{V}^\pi$ on general measurable spaces `(A, O)`
starting from the empty history `Fin.elim0`. -/
def measExpectedReturn (env : MeasSeqDecisionEnv A O) (T : ℕ) (π : MeasAgentPolicy A O) : ℝ :=
  measPolicyValueFrom env π T 0 Fin.elim0

lemma measExpectedReturn_def (env : MeasSeqDecisionEnv A O) (T : ℕ)
    (π : MeasAgentPolicy A O) :
    measExpectedReturn env T π = measPolicyValueFrom env π T 0 Fin.elim0 := by rfl

@[simp, grind =]
theorem measExpectedReturn_zero (env : MeasSeqDecisionEnv A O) (π : MeasAgentPolicy A O) :
    measExpectedReturn env 0 π = 0 := by rfl

/-- Optimal value $\overline{V}^\star = \sup_{\pi \in \Pi} \overline{V}^\pi$ over a policy class
`policyClass` of measurable agent policies. -/
def measOptimalClassValue (env : MeasSeqDecisionEnv A O) (T : ℕ)
    (policyClass : Set (MeasAgentPolicy A O)) : ℝ :=
  sSup (measExpectedReturn env T '' policyClass)

lemma measOptimalClassValue_def (env : MeasSeqDecisionEnv A O) (T : ℕ)
    (policyClass : Set (MeasAgentPolicy A O)) :
    measOptimalClassValue env T policyClass =
      sSup (measExpectedReturn env T '' policyClass) := by rfl

/-- Optimal finite-horizon value $V^\star(H_t)$ on general measurable spaces `(A, O)`, defined by
backward Bellman optimality induction via `iSup` over `A`. -/
def measOptimalValueFrom (env : MeasSeqDecisionEnv A O) :
    (rem t : ℕ) → ActionObsHistory A O t → ℝ
  | 0, _, _ => 0
  | rem + 1, t, h =>
    ⨆ a : A, ∫ o, env.reward t h a o +
      measOptimalValueFrom env rem (t + 1) (appendHistory h a o) ∂(env.obsKernel t (h, a))

@[simp, grind =]
theorem measOptimalValueFrom_zero (env : MeasSeqDecisionEnv A O) (t : ℕ)
    (h : ActionObsHistory A O t) :
    measOptimalValueFrom env 0 t h = 0 := by rfl

@[simp, grind =]
theorem measOptimalValueFrom_succ (env : MeasSeqDecisionEnv A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) :
    measOptimalValueFrom env (rem + 1) t h =
      ⨆ a : A, ∫ o, env.reward t h a o +
        measOptimalValueFrom env rem (t + 1) (appendHistory h a o)
          ∂(env.obsKernel t (h, a)) := by rfl

/-- Optimal action-value $Q^\star(H_t, a)$ on general measurable spaces `(A, O)`. -/
def measOptimalQValueFrom (env : MeasSeqDecisionEnv A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) (a : A) : ℝ :=
  ∫ o, env.reward t h a o +
    measOptimalValueFrom env rem (t + 1) (appendHistory h a o) ∂(env.obsKernel t (h, a))

lemma measOptimalQValueFrom_def (env : MeasSeqDecisionEnv A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) (a : A) :
    measOptimalQValueFrom env rem t h a =
      ∫ o, env.reward t h a o +
        measOptimalValueFrom env rem (t + 1) (appendHistory h a o)
          ∂(env.obsKernel t (h, a)) := by rfl

/-- Bellman optimality relation expressing `measOptimalValueFrom` via `measOptimalQValueFrom`. -/
theorem measOptimalValueFrom_succ_eq_iSup_measOptimalQValueFrom
    (env : MeasSeqDecisionEnv A O) (rem t : ℕ) (h : ActionObsHistory A O t) :
    measOptimalValueFrom env (rem + 1) t h =
      ⨆ a : A, measOptimalQValueFrom env rem t h a := by rfl

/-- Expected cumulative suboptimality gap
$\mathbb{E}_\pi[\sum_{t'=t}^{t + \mathrm{rem} - 1} (V^\star(H_{t'}) - Q^\star(H_{t'}, A_{t'}))
\mid \mathcal{E}, H_t = h]$ along trajectories generated by `π` in `env`. -/
def measExpectedAdvantageSum (env : MeasSeqDecisionEnv A O) (π : MeasAgentPolicy A O) :
    (rem t : ℕ) → ActionObsHistory A O t → ℝ
  | 0, _, _ => 0
  | rem + 1, t, h =>
    ∫ a, ((measOptimalValueFrom env (rem + 1) t h - measOptimalQValueFrom env rem t h a) +
      ∫ o, measExpectedAdvantageSum env π rem (t + 1) (appendHistory h a o)
        ∂(env.obsKernel t (h, a))) ∂(π.actKernel t h)

@[simp, grind =]
theorem measExpectedAdvantageSum_zero (env : MeasSeqDecisionEnv A O) (π : MeasAgentPolicy A O)
    (t : ℕ) (h : ActionObsHistory A O t) :
    measExpectedAdvantageSum env π 0 t h = 0 := by rfl

@[simp, grind =]
theorem measExpectedAdvantageSum_succ (env : MeasSeqDecisionEnv A O) (π : MeasAgentPolicy A O)
    (rem t : ℕ) (h : ActionObsHistory A O t) :
    measExpectedAdvantageSum env π (rem + 1) t h =
      ∫ a, ((measOptimalValueFrom env (rem + 1) t h - measOptimalQValueFrom env rem t h a) +
        ∫ o, measExpectedAdvantageSum env π rem (t + 1) (appendHistory h a o)
          ∂(env.obsKernel t (h, a))) ∂(π.actKernel t h) := by rfl

/-- Squared value-shortfall distortion $(V^\star(H_t) - V^{\pi_\chi}(H_t))^2$ of a measurable
target policy `π_χ` in environment `env`. -/
def measRlPolicyDistortion (env : MeasSeqDecisionEnv A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) (π_χ : MeasAgentPolicy A O) : ℝ :=
  (measOptimalValueFrom env rem t h - measPolicyValueFrom env π_χ rem t h) ^ 2

lemma measRlPolicyDistortion_def (env : MeasSeqDecisionEnv A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) (π_χ : MeasAgentPolicy A O) :
    measRlPolicyDistortion env rem t h π_χ =
      (measOptimalValueFrom env rem t h - measPolicyValueFrom env π_χ rem t h) ^ 2 := by rfl

@[simp, grind =]
theorem measRlPolicyDistortion_zero (env : MeasSeqDecisionEnv A O) (t : ℕ)
    (h : ActionObsHistory A O t) (π_χ : MeasAgentPolicy A O) :
    measRlPolicyDistortion env 0 t h π_χ = 0 := by
  rw [measRlPolicyDistortion_def env 0 t h π_χ, measOptimalValueFrom_zero,
    measPolicyValueFrom_zero, sub_self, zero_pow two_ne_zero]

/-- Measurable reinforcement-learning policy distortion is always nonnegative. -/
theorem measRlPolicyDistortion_nonneg (env : MeasSeqDecisionEnv A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) (π_χ : MeasAgentPolicy A O) :
    0 ≤ measRlPolicyDistortion env rem t h π_χ := by
  rw [measRlPolicyDistortion_def env rem t h π_χ]
  exact sq_nonneg _

lemma integrable_of_abs_le_seq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Integrable f μ := by
  refine (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  simpa [Real.norm_eq_abs] using hB x

lemma measurable_integral_kernel_of_bound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] {f : α × β → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x y, |f (x, y)| ≤ B) :
    Measurable (fun x ↦ ∫ y, f (x, y) ∂(κ x)) ∧ ∀ x, |∫ y, f (x, y) ∂(κ x)| ≤ B := by
  constructor
  · have hpos : Measurable (fun z : α × β ↦ ENNReal.ofReal (f z + B)) :=
      (hf.add_const B).ennreal_ofReal
    have heq : (fun x ↦ ∫ y, f (x, y) ∂(κ x)) =
        fun x ↦ (∫⁻ y, ENNReal.ofReal (f (x, y) + B) ∂(κ x)).toReal - B := by
      ext x
      have hint : Integrable (fun y ↦ f (x, y)) (κ x) :=
        integrable_of_abs_le_seq (κ x) (hf.comp (measurable_const.prodMk measurable_id)) (hB x)
      have hintB : Integrable (fun y ↦ f (x, y) + B) (κ x) := hint.add (integrable_const B)
      have hnn : ∀ᵐ y ∂(κ x), 0 ≤ f (x, y) + B := ae_of_all _ fun y ↦ by
        linarith [(abs_le.mp (hB x y)).1]
      rw [← integral_eq_lintegral_of_nonneg_ae hnn hintB.aestronglyMeasurable,
        integral_add hint (integrable_const B), integral_const]
      simp [measureReal_def]
    rw [heq]
    exact (hpos.lintegral_kernel_prod_right'.ennreal_toReal).sub_const B
  · intro x
    have hint : Integrable (fun y ↦ f (x, y)) (κ x) :=
      integrable_of_abs_le_seq (κ x) (hf.comp (measurable_const.prodMk measurable_id)) (hB x)
    calc |∫ y, f (x, y) ∂(κ x)| ≤ ∫ y, |f (x, y)| ∂(κ x) := abs_integral_le_integral_abs
      _ ≤ ∫ _, B ∂(κ x) := integral_mono hint.abs (integrable_const B) (fun y ↦ hB x y)
      _ = B := by simp [measureReal_def]

/-- Under uniformly bounded rewards, `measPolicyValueFrom` is measurable in the history and
bounded in magnitude by `rem * B`. -/
theorem measurable_and_abs_le_measPolicyValueFrom (env : MeasSeqDecisionEnv A O)
    (π : MeasAgentPolicy A O) {B : ℝ} (hB : ∀ t h a o, |env.reward t h a o| ≤ B) :
    ∀ (rem t : ℕ), Measurable (measPolicyValueFrom env π rem t) ∧
      ∀ h, |measPolicyValueFrom env π rem t h| ≤ (rem : ℝ) * B
  | 0, _ => ⟨measurable_const, fun h ↦ by simp⟩
  | rem + 1, t => by
    have ih := measurable_and_abs_le_measPolicyValueFrom env π hB rem (t + 1)
    let g : (ActionObsHistory A O t × A) × O → ℝ := fun z ↦
      env.reward t z.1.1 z.1.2 z.2 +
        measPolicyValueFrom env π rem (t + 1) (appendHistory z.1.1 z.1.2 z.2)
    have hg_meas : Measurable g :=
      (env.measurable_reward t).add (ih.1.comp (measurable_appendHistory t))
    have hg_bdd : ∀ (p : ActionObsHistory A O t × A) (o : O), |g (p, o)| ≤ B + (rem : ℝ) * B :=
      fun p o ↦ (abs_add_le _ _).trans (add_le_add (hB t p.1 p.2 o) (ih.2 _))
    have hq := measurable_integral_kernel_of_bound (env.obsKernel t) hg_meas hg_bdd
    have hv := measurable_integral_kernel_of_bound (π.actKernel t) hq.1 (fun h a ↦ hq.2 (h, a))
    refine ⟨hv.1, fun h ↦ ?_⟩
    calc |measPolicyValueFrom env π (rem + 1) t h| ≤ B + (rem : ℝ) * B := hv.2 h
      _ = ((rem + 1 : ℕ) : ℝ) * B := by push_cast; ring

private lemma nonempty_obs_of_env [Nonempty A] (env : MeasSeqDecisionEnv A O) : Nonempty O := by
  by_contra hO
  have huniv : (Set.univ : Set O) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun o _ ↦ hO ⟨o⟩
  have hp := (env.isMarkov_obsKernel 0).isProbabilityMeasure (Fin.elim0, Classical.arbitrary A)
  have h1 := hp.measure_univ
  rw [huniv, measure_empty] at h1
  exact zero_ne_one h1

/-- Under uniformly bounded rewards on a nonempty action space, `measOptimalValueFrom` is bounded
in magnitude by `rem * B`, and every `measOptimalQValueFrom` shares the same bound. -/
theorem abs_measOptimalValueFrom_le [Nonempty A] (env : MeasSeqDecisionEnv A O) {B : ℝ}
    (hB : ∀ t h a o, |env.reward t h a o| ≤ B) :
    ∀ (rem t : ℕ) (h : ActionObsHistory A O t),
      |measOptimalValueFrom env rem t h| ≤ (rem : ℝ) * B
  | 0, _, _ => by simp
  | rem + 1, t, h => by
    have : Nonempty O := nonempty_obs_of_env env
    have hB0 : 0 ≤ B :=
      (abs_nonneg _).trans (hB t h (Classical.arbitrary A) (Classical.arbitrary O))
    have hq_bdd : ∀ a : A, |measOptimalQValueFrom env rem t h a| ≤ ((rem + 1 : ℕ) : ℝ) * B := by
      intro a
      rw [measOptimalQValueFrom_def, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := B + (rem : ℝ) * B)
        (ae_of_all _ fun o ↦ ?_)).trans_eq (by simp [measureReal_def]; ring)
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (add_le_add (hB t h a o)
        (abs_measOptimalValueFrom_le env hB rem (t + 1) _))
    rw [measOptimalValueFrom_succ_eq_iSup_measOptimalQValueFrom, abs_le]
    refine ⟨?_, ?_⟩
    · have ha0 : -(((rem + 1 : ℕ) : ℝ) * B) ≤
          measOptimalQValueFrom env rem t h (Classical.arbitrary A) :=
        (abs_le.mp (hq_bdd (Classical.arbitrary A))).1
      exact ha0.trans (le_ciSup (⟨((rem + 1 : ℕ) : ℝ) * B,
        fun _ ⟨a, ha⟩ ↦ ha ▸ (abs_le.mp (hq_bdd a)).2⟩) (Classical.arbitrary A))
    · exact ciSup_le fun a ↦ (abs_le.mp (hq_bdd a)).2

/-- Under uniformly bounded rewards, `measOptimalQValueFrom` is bounded in magnitude by
`(rem + 1) * B`. -/
theorem abs_measOptimalQValueFrom_le [Nonempty A] (env : MeasSeqDecisionEnv A O) {B : ℝ}
    (hB : ∀ t h a o, |env.reward t h a o| ≤ B) (rem t : ℕ) (h : ActionObsHistory A O t)
    (a : A) :
    |measOptimalQValueFrom env rem t h a| ≤ ((rem + 1 : ℕ) : ℝ) * B := by
  rw [measOptimalQValueFrom_def, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := B + (rem : ℝ) * B)
    (ae_of_all _ fun o ↦ ?_)).trans_eq (by simp [measureReal_def]; ring)
  rw [Real.norm_eq_abs]
  exact (abs_add_le _ _).trans (add_le_add (hB t h a o)
    (abs_measOptimalValueFrom_le env hB rem (t + 1) _))

/-- Under uniformly bounded rewards on a nonempty action space, every action's
`measOptimalQValueFrom` is bounded above by `measOptimalValueFrom` at `rem + 1`. -/
theorem measOptimalQValueFrom_le_measOptimalValueFrom_succ [Nonempty A]
    (env : MeasSeqDecisionEnv A O) {B : ℝ} (hB : ∀ t h a o, |env.reward t h a o| ≤ B)
    (rem t : ℕ) (h : ActionObsHistory A O t) (a : A) :
    measOptimalQValueFrom env rem t h a ≤ measOptimalValueFrom env (rem + 1) t h := by
  rw [measOptimalValueFrom_succ_eq_iSup_measOptimalQValueFrom]
  refine le_ciSup ⟨((rem + 1 : ℕ) : ℝ) * B, fun _ ⟨a', ha'⟩ ↦ ?_⟩ a
  exact ha' ▸ (abs_le.mp (abs_measOptimalQValueFrom_le env hB rem t h a')).2

/-- When the action space `A` is countable and rewards are uniformly bounded,
`measOptimalValueFrom` is measurable in the history for all `rem` and `t`. -/
theorem measurable_measOptimalValueFrom_of_countable [Countable A] [Nonempty A]
    (env : MeasSeqDecisionEnv A O) {B : ℝ} (hB : ∀ t h a o, |env.reward t h a o| ≤ B) :
    ∀ (rem t : ℕ), Measurable (measOptimalValueFrom env rem t)
  | 0, _ => measurable_const
  | rem + 1, t => by
    have ih := measurable_measOptimalValueFrom_of_countable env hB rem (t + 1)
    let g : (ActionObsHistory A O t × A) × O → ℝ := fun z ↦
      env.reward t z.1.1 z.1.2 z.2 +
        measOptimalValueFrom env rem (t + 1) (appendHistory z.1.1 z.1.2 z.2)
    have hg_meas : Measurable g :=
      (env.measurable_reward t).add (ih.comp (measurable_appendHistory t))
    have hg_bdd : ∀ (p : ActionObsHistory A O t × A) (o : O), |g (p, o)| ≤ B + (rem : ℝ) * B :=
      fun p o ↦ (abs_add_le _ _).trans (add_le_add (hB t p.1 p.2 o)
        (abs_measOptimalValueFrom_le env hB rem (t + 1) _))
    have hq := (measurable_integral_kernel_of_bound (env.obsKernel t) hg_meas hg_bdd).1
    have hqa : ∀ a : A, Measurable (fun h ↦ measOptimalQValueFrom env rem t h a) := fun a ↦
      hq.comp (measurable_id.prodMk measurable_const)
    have heq : measOptimalValueFrom env (rem + 1) t =
        fun h ↦ ⨆ a : A, measOptimalQValueFrom env rem t h a := rfl
    rw [heq]
    exact Measurable.iSup hqa

/-- Under uniformly bounded rewards and measurability of `measOptimalValueFrom`,
`measExpectedAdvantageSum` is measurable in the history and bounded in magnitude by
`(rem * (rem + 1)) * B`. -/
theorem measurable_and_abs_le_measExpectedAdvantageSum [Nonempty A]
    (env : MeasSeqDecisionEnv A O) (π : MeasAgentPolicy A O) {B : ℝ}
    (hB : ∀ t h a o, |env.reward t h a o| ≤ B)
    (hopt : ∀ rem t, Measurable (measOptimalValueFrom env rem t)) :
    ∀ (rem t : ℕ), Measurable (measExpectedAdvantageSum env π rem t) ∧
      ∀ h, |measExpectedAdvantageSum env π rem t h| ≤ ((rem * (rem + 1) : ℕ) : ℝ) * B
  | 0, _ => ⟨measurable_const, fun h ↦ by simp⟩
  | rem + 1, t => by
    have : Nonempty O := nonempty_obs_of_env env
    have ih := measurable_and_abs_le_measExpectedAdvantageSum env π hB hopt rem (t + 1)
    have hq_meas : Measurable (fun p : ActionObsHistory A O t × A ↦
        measOptimalQValueFrom env rem t p.1 p.2) := by
      let g : (ActionObsHistory A O t × A) × O → ℝ := fun z ↦
        env.reward t z.1.1 z.1.2 z.2 +
          measOptimalValueFrom env rem (t + 1) (appendHistory z.1.1 z.1.2 z.2)
      have hg_meas : Measurable g :=
        (env.measurable_reward t).add ((hopt rem (t + 1)).comp (measurable_appendHistory t))
      have hg_bdd : ∀ (p : ActionObsHistory A O t × A) (o : O), |g (p, o)| ≤ B + (rem : ℝ) * B :=
        fun p o ↦ (abs_add_le _ _).trans (add_le_add (hB t p.1 p.2 o)
          (abs_measOptimalValueFrom_le env hB rem (t + 1) _))
      exact (measurable_integral_kernel_of_bound (env.obsKernel t) hg_meas hg_bdd).1
    have htail_meas : Measurable (fun p : ActionObsHistory A O t × A ↦
        ∫ o, measExpectedAdvantageSum env π rem (t + 1) (appendHistory p.1 p.2 o)
          ∂(env.obsKernel t p)) := by
      let f : (ActionObsHistory A O t × A) × O → ℝ := fun z ↦
        measExpectedAdvantageSum env π rem (t + 1) (appendHistory z.1.1 z.1.2 z.2)
      have hf_meas : Measurable f := ih.1.comp (measurable_appendHistory t)
      have hf_bdd : ∀ (p : ActionObsHistory A O t × A) (o : O),
          |f (p, o)| ≤ ((rem * (rem + 1) : ℕ) : ℝ) * B :=
        fun p o ↦ ih.2 _
      exact (measurable_integral_kernel_of_bound (env.obsKernel t) hf_meas hf_bdd).1
    have hintegrand_meas : Measurable (fun p : ActionObsHistory A O t × A ↦
        (measOptimalValueFrom env (rem + 1) t p.1 - measOptimalQValueFrom env rem t p.1 p.2) +
          ∫ o, measExpectedAdvantageSum env π rem (t + 1) (appendHistory p.1 p.2 o)
            ∂(env.obsKernel t p)) :=
      (((hopt (rem + 1) t).comp measurable_fst).sub hq_meas).add htail_meas
    have hB0 : 0 ≤ B :=
      (abs_nonneg _).trans (hB 0 Fin.elim0 (Classical.arbitrary A) (Classical.arbitrary O))
    have hintegrand_bdd : ∀ (h : ActionObsHistory A O t) (a : A),
        |(measOptimalValueFrom env (rem + 1) t h - measOptimalQValueFrom env rem t h a) +
          ∫ o, measExpectedAdvantageSum env π rem (t + 1) (appendHistory h a o)
            ∂(env.obsKernel t (h, a))| ≤ (((rem + 1) * (rem + 2) : ℕ) : ℝ) * B := by
      intro h a
      have h1 : |measOptimalValueFrom env (rem + 1) t h| ≤ ((rem + 1 : ℕ) : ℝ) * B :=
        abs_measOptimalValueFrom_le env hB (rem + 1) t h
      have h2 : |measOptimalQValueFrom env rem t h a| ≤ ((rem + 1 : ℕ) : ℝ) * B :=
        abs_measOptimalQValueFrom_le env hB rem t h a
      have h3 : |∫ o, measExpectedAdvantageSum env π rem (t + 1) (appendHistory h a o)
          ∂(env.obsKernel t (h, a))| ≤ ((rem * (rem + 1) : ℕ) : ℝ) * B := by
        have hint : Integrable (fun o ↦
            measExpectedAdvantageSum env π rem (t + 1) (appendHistory h a o))
            (env.obsKernel t (h, a)) :=
          integrable_of_abs_le_seq _
            (ih.1.comp ((measurable_appendHistory t).comp
              ((measurable_const (a := (h, a))).prodMk measurable_id)))
            (fun o ↦ ih.2 _)
        calc |∫ o, measExpectedAdvantageSum env π rem (t + 1) (appendHistory h a o)
              ∂(env.obsKernel t (h, a))|
            ≤ ∫ o, |measExpectedAdvantageSum env π rem (t + 1) (appendHistory h a o)|
                ∂(env.obsKernel t (h, a)) := abs_integral_le_integral_abs
          _ ≤ ∫ _, ((rem * (rem + 1) : ℕ) : ℝ) * B ∂(env.obsKernel t (h, a)) :=
              integral_mono hint.abs (integrable_const _) (fun o ↦ ih.2 _)
          _ = ((rem * (rem + 1) : ℕ) : ℝ) * B := by simp [measureReal_def]
      calc |(measOptimalValueFrom env (rem + 1) t h - measOptimalQValueFrom env rem t h a) +
            ∫ o, measExpectedAdvantageSum env π rem (t + 1) (appendHistory h a o)
              ∂(env.obsKernel t (h, a))|
          ≤ |measOptimalValueFrom env (rem + 1) t h - measOptimalQValueFrom env rem t h a| +
            |∫ o, measExpectedAdvantageSum env π rem (t + 1) (appendHistory h a o)
              ∂(env.obsKernel t (h, a))| := abs_add_le _ _
        _ ≤ (|measOptimalValueFrom env (rem + 1) t h| + |measOptimalQValueFrom env rem t h a|) +
            ((rem * (rem + 1) : ℕ) : ℝ) * B := add_le_add (abs_sub _ _) h3
        _ ≤ (((rem + 1 : ℕ) : ℝ) * B + ((rem + 1 : ℕ) : ℝ) * B) +
            ((rem * (rem + 1) : ℕ) : ℝ) * B :=
            add_le_add (add_le_add h1 h2) le_rfl
        _ = (((rem + 1) * (rem + 2) : ℕ) : ℝ) * B := by push_cast; ring
    have hv := measurable_integral_kernel_of_bound (π.actKernel t) hintegrand_meas hintegrand_bdd
    exact ⟨hv.1, fun h ↦ by simpa [Nat.add_assoc] using hv.2 h⟩

end MeasSeqPolicyEvaluation

section FiniteToMeasBridge

open MeasureTheory ProbabilityTheory

/-- Lift a finite-alphabet `SeqDecisionEnv` to a `MeasSeqDecisionEnv` via `PMF.toMeasure`. -/
def SeqDecisionEnv.toMeasSeqDecisionEnv {A O : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Finite O] [MeasurableSpace O] [MeasurableSingletonClass O]
    (env : SeqDecisionEnv A O) : MeasSeqDecisionEnv A O where
  obsKernel := fun t ↦
    ⟨fun p ↦ (env.obsKernel t p.1 p.2).toMeasure, Measurable.of_discrete⟩
  isMarkov_obsKernel := fun _ ↦
    ⟨fun p ↦ PMF.toMeasure.isProbabilityMeasure (env.obsKernel _ p.1 p.2)⟩
  reward := env.reward
  measurable_reward := fun _ ↦ Measurable.of_discrete

/-- Lift a finite-alphabet `AgentPolicy` to a `MeasAgentPolicy` via `PMF.toMeasure`. -/
def AgentPolicy.toMeasAgentPolicy {A O : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Finite O] [MeasurableSpace O] [MeasurableSingletonClass O]
    (π : AgentPolicy A O) : MeasAgentPolicy A O where
  actKernel := fun t ↦ ⟨fun h ↦ (π t h).toMeasure, Measurable.of_discrete⟩
  isMarkov_actKernel := fun _ ↦ ⟨fun h ↦ PMF.toMeasure.isProbabilityMeasure (π _ h)⟩

/-- On finite measurable singleton alphabets, `measPolicyValueFrom` agrees with `policyValueFrom`.
-/
theorem measPolicyValueFrom_toMeas {A O : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype O] [MeasurableSpace O] [MeasurableSingletonClass O]
    (env : SeqDecisionEnv A O) (π : AgentPolicy A O) :
    ∀ (rem t : ℕ) (h : ActionObsHistory A O t),
      measPolicyValueFrom env.toMeasSeqDecisionEnv π.toMeasAgentPolicy rem t h =
        policyValueFrom env π rem t h := by
  intro rem
  induction rem with
  | zero => intro _ _; rfl
  | succ rem ih =>
    intro t h
    rw [measPolicyValueFrom_succ, policyValueFrom_succ]
    change ∫ a, (∫ o, env.reward t h a o +
        measPolicyValueFrom env.toMeasSeqDecisionEnv π.toMeasAgentPolicy rem (t + 1)
          (appendHistory h a o) ∂(env.obsKernel t h a).toMeasure) ∂(π t h).toMeasure = _
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [smul_eq_mul, Measure.real_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    congr 1
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    simp only [smul_eq_mul, Measure.real_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ih (t + 1) (appendHistory h a o)]

end FiniteToMeasBridge

section MeasSeqOptimalityAndDistortion

variable {A O : Type*} [MeasurableSpace A] [MeasurableSpace O]

private lemma measPolicyQValueFrom_measurable_of_bound (env : MeasSeqDecisionEnv A O)
    (π : MeasAgentPolicy A O) {B : ℝ} (hB : ∀ t h a o, |env.reward t h a o| ≤ B)
    (rem t : ℕ) (h : ActionObsHistory A O t) :
    Measurable (measPolicyQValueFrom env π rem t h) ∧
      ∀ a : A, |measPolicyQValueFrom env π rem t h a| ≤ B + (rem : ℝ) * B := by
  have hm_pi := measurable_and_abs_le_measPolicyValueFrom env π hB rem (t + 1)
  have hf : Measurable (fun z : A × O ↦ env.reward t h z.1 z.2 +
      measPolicyValueFrom env π rem (t + 1) (appendHistory h z.1 z.2)) :=
    ((env.measurable_reward t).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).add
      (hm_pi.1.comp ((measurable_appendHistory t).comp
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)))
  have hbd : ∀ a o, |env.reward t h a o +
      measPolicyValueFrom env π rem (t + 1) (appendHistory h a o)| ≤ B + (rem : ℝ) * B :=
    fun a o ↦ (abs_add_le _ _).trans (add_le_add (hB t h a o) (hm_pi.2 _))
  exact measurable_integral_kernel_of_bound
    ((env.obsKernel t).comap (fun a ↦ (h, a)) (measurable_const.prodMk measurable_id)) hf hbd

private lemma abs_integral_reward_le {env : MeasSeqDecisionEnv A O} {B : ℝ}
    (hB : ∀ t h a o, |env.reward t h a o| ≤ B) {t : ℕ} {h : ActionObsHistory A O t}
    {a : A} : Integrable (fun o ↦ env.reward t h a o) (env.obsKernel t (h, a)) :=
  integrable_of_abs_le_seq _
    ((env.measurable_reward t).comp
      ((measurable_const.prodMk measurable_const).prodMk measurable_id))
    (fun o ↦ hB t h a o)

/-- On arbitrary measurable spaces `(A, O)` with uniformly bounded rewards and measurable optimal
values, every measurable policy's continuation value is at most `measOptimalValueFrom`. -/
theorem measPolicyValueFrom_le_measOptimalValueFrom [Nonempty A] (env : MeasSeqDecisionEnv A O)
    (π : MeasAgentPolicy A O) {B : ℝ} (hB : ∀ t h a o, |env.reward t h a o| ≤ B)
    (hopt : ∀ rem t, Measurable (measOptimalValueFrom env rem t)) :
    ∀ (rem t : ℕ) (h : ActionObsHistory A O t),
      measPolicyValueFrom env π rem t h ≤ measOptimalValueFrom env rem t h
  | 0, _, _ => by rw [measPolicyValueFrom_zero, measOptimalValueFrom_zero]
  | rem + 1, t, h => by
    have hm_pi := measurable_and_abs_le_measPolicyValueFrom env π hB rem (t + 1)
    obtain ⟨hq_meas, hq_bd⟩ := measPolicyQValueFrom_measurable_of_bound env π hB rem t h
    rw [measPolicyValueFrom_succ_eq_integral_measPolicyQValueFrom]
    have hq_le : ∀ a : A, measPolicyQValueFrom env π rem t h a ≤
        measOptimalValueFrom env (rem + 1) t h := by
      intro a
      have h_int_pi : Integrable (fun o ↦ env.reward t h a o +
          measPolicyValueFrom env π rem (t + 1) (appendHistory h a o))
          (env.obsKernel t (h, a)) :=
        integrable_of_abs_le_seq _
          (((env.measurable_reward t).comp
            ((measurable_const.prodMk measurable_const).prodMk measurable_id)).add
            (hm_pi.1.comp ((measurable_appendHistory t).comp
              ((measurable_const.prodMk measurable_const).prodMk measurable_id))))
          (fun o ↦ (abs_add_le _ _).trans (add_le_add (hB t h a o) (hm_pi.2 _)))
      have h_int_opt : Integrable (fun o ↦ env.reward t h a o +
          measOptimalValueFrom env rem (t + 1) (appendHistory h a o))
          (env.obsKernel t (h, a)) :=
        integrable_of_abs_le_seq _
          (((env.measurable_reward t).comp
            ((measurable_const.prodMk measurable_const).prodMk measurable_id)).add
            ((hopt rem (t + 1)).comp ((measurable_appendHistory t).comp
              ((measurable_const.prodMk measurable_const).prodMk measurable_id))))
          (fun o ↦ (abs_add_le _ _).trans
            (add_le_add (hB t h a o) (abs_measOptimalValueFrom_le env hB rem (t + 1) _)))
      have hq_step : measPolicyQValueFrom env π rem t h a ≤
          measOptimalQValueFrom env rem t h a := by
        rw [measPolicyQValueFrom_def, measOptimalQValueFrom_def]
        exact integral_mono h_int_pi h_int_opt fun o ↦ add_le_add_right
          (measPolicyValueFrom_le_measOptimalValueFrom env π hB hopt rem (t + 1) _) _
      exact hq_step.trans (measOptimalQValueFrom_le_measOptimalValueFrom_succ env hB rem t h a)
    calc ∫ a, measPolicyQValueFrom env π rem t h a ∂(π.actKernel t h)
        ≤ ∫ _ : A, measOptimalValueFrom env (rem + 1) t h ∂(π.actKernel t h) :=
          integral_mono (integrable_of_abs_le_seq _ hq_meas hq_bd) (integrable_const _) hq_le
      _ = measOptimalValueFrom env (rem + 1) t h := by simp

/-- On countable action spaces `[Countable A]` with uniformly bounded rewards,
`measPolicyValueFrom ≤ measOptimalValueFrom` without a separate measurability hypothesis. -/
theorem measPolicyValueFrom_le_measOptimalValueFrom_of_countable [Countable A] [Nonempty A]
    (env : MeasSeqDecisionEnv A O) (π : MeasAgentPolicy A O) {B : ℝ}
    (hB : ∀ t h a o, |env.reward t h a o| ≤ B) (rem t : ℕ) (h : ActionObsHistory A O t) :
    measPolicyValueFrom env π rem t h ≤ measOptimalValueFrom env rem t h :=
  measPolicyValueFrom_le_measOptimalValueFrom env π hB
    (measurable_measOptimalValueFrom_of_countable env hB) rem t h

/-- Finite-horizon expected return of any measurable policy is at most `measOptimalValueFrom`
from `Fin.elim0`. -/
theorem measExpectedReturn_le_measOptimalValueFrom [Nonempty A] (env : MeasSeqDecisionEnv A O)
    (T : ℕ) (π : MeasAgentPolicy A O) {B : ℝ} (hB : ∀ t h a o, |env.reward t h a o| ≤ B)
    (hopt : ∀ rem t, Measurable (measOptimalValueFrom env rem t)) :
    measExpectedReturn env T π ≤ measOptimalValueFrom env T 0 Fin.elim0 := by
  rw [measExpectedReturn_def]
  exact measPolicyValueFrom_le_measOptimalValueFrom env π hB hopt T 0 Fin.elim0

/-- Unconstrained optimal class value `measOptimalClassValue env T Set.univ` equals
`measOptimalValueFrom env T 0 Fin.elim0` whenever $\varepsilon$-optimal measurable policies exist.
-/
theorem measOptimalClassValue_univ_eq_measOptimalValueFrom [Nonempty A]
    (env : MeasSeqDecisionEnv A O) (T : ℕ) {B : ℝ} (hB : ∀ t h a o, |env.reward t h a o| ≤ B)
    (hopt : ∀ rem t, Measurable (measOptimalValueFrom env rem t))
    (heps : ∀ ε : ℝ, 0 < ε → ∃ π : MeasAgentPolicy A O,
      measOptimalValueFrom env T 0 Fin.elim0 - ε ≤ measExpectedReturn env T π) :
    measOptimalClassValue env T Set.univ = measOptimalValueFrom env T 0 Fin.elim0 := by
  have hupper : ∀ y ∈ measExpectedReturn env T '' Set.univ,
      y ≤ measOptimalValueFrom env T 0 Fin.elim0 := by
    rintro _ ⟨π, _, rfl⟩
    exact measExpectedReturn_le_measOptimalValueFrom env T π hB hopt
  have hbdd : BddAbove (measExpectedReturn env T '' Set.univ) := ⟨_, hupper⟩
  have hne : (measExpectedReturn env T '' Set.univ).Nonempty := by
    let a₀ := Classical.arbitrary A
    exact ⟨_, ⟨⟨fun _ ↦ Kernel.const _ (Measure.dirac a₀), fun _ ↦ inferInstance⟩,
      Set.mem_univ _, rfl⟩⟩
  rw [measOptimalClassValue_def]
  refine le_antisymm (csSup_le hne hupper) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨π, hπ⟩ := heps ε hε
  linarith [le_csSup hbdd ⟨π, Set.mem_univ _, rfl⟩]

private lemma measurable_eps_policy_value_ge [Countable A] [Nonempty A]
    (env : MeasSeqDecisionEnv A O) (T : ℕ) {B : ℝ} (hB : ∀ t h a o, |env.reward t h a o| ≤ B)
    (hopt : ∀ rem t, Measurable (measOptimalValueFrom env rem t)) {δ : ℝ}
    (enum : ℕ → A)
    (hex : ∀ rem t (h : ActionObsHistory A O t),
      ∃ n : ℕ, measOptimalValueFrom env (rem + 1) t h - δ <
        measOptimalQValueFrom env rem t h (enum n))
    (idx : (t : ℕ) → ActionObsHistory A O t → ℕ)
    (hidx_def : ∀ t h, idx t h = Nat.find (hex (T - t - 1) t h))
    (π : MeasAgentPolicy A O)
    (hπ_def : ∀ t h, π.actKernel t h = Measure.dirac (enum (idx t h))) :
    ∀ (rem t : ℕ) (h : ActionObsHistory A O t), rem + t = T →
      measOptimalValueFrom env rem t h - (rem : ℝ) * δ ≤ measPolicyValueFrom env π rem t h
  | 0, _, _, _ => by simp
  | rem + 1, t, h, hT => by
    have hrem : T - t - 1 = rem := by omega
    let aStar : A := enum (idx t h)
    have haStar : measOptimalValueFrom env (rem + 1) t h - δ <
        measOptimalQValueFrom env rem t h aStar := by
      have hsp := Nat.find_spec (hex (T - t - 1) t h)
      rw [← hidx_def t h] at hsp
      simpa [aStar, hrem] using hsp
    have hm_pi := measurable_and_abs_le_measPolicyValueFrom env π hB rem (t + 1)
    obtain ⟨hq_meas, _⟩ := measPolicyQValueFrom_measurable_of_bound env π hB rem t h
    rw [measPolicyValueFrom_succ_eq_integral_measPolicyQValueFrom, hπ_def t h,
      integral_dirac' _ aStar hq_meas.stronglyMeasurable, measPolicyQValueFrom_def]
    have hr_int := abs_integral_reward_le hB (t := t) (h := h) (a := aStar)
    have hopt_int : Integrable (fun o ↦
        measOptimalValueFrom env rem (t + 1) (appendHistory h aStar o))
        (env.obsKernel t (h, aStar)) :=
      integrable_of_abs_le_seq _
        ((hopt rem (t + 1)).comp ((measurable_appendHistory t).comp
          ((measurable_const.prodMk measurable_const).prodMk measurable_id)))
        (fun o ↦ abs_measOptimalValueFrom_le env hB rem (t + 1) _)
    have hpi_int : Integrable (fun o ↦
        measPolicyValueFrom env π rem (t + 1) (appendHistory h aStar o))
        (env.obsKernel t (h, aStar)) :=
      integrable_of_abs_le_seq _
        (hm_pi.1.comp ((measurable_appendHistory t).comp
          ((measurable_const.prodMk measurable_const).prodMk measurable_id)))
        (fun o ↦ hm_pi.2 _)
    have hmono : ∫ o, (measOptimalValueFrom env rem (t + 1) (appendHistory h aStar o) -
          (rem : ℝ) * δ) ∂(env.obsKernel t (h, aStar)) ≤
        ∫ o, measPolicyValueFrom env π rem (t + 1) (appendHistory h aStar o)
          ∂(env.obsKernel t (h, aStar)) :=
      integral_mono (hopt_int.sub (integrable_const _)) hpi_int fun o ↦
        measurable_eps_policy_value_ge env T hB hopt enum hex idx hidx_def π hπ_def rem (t + 1) _
          (by omega)
    rw [integral_sub hopt_int (integrable_const _), integral_const, smul_eq_mul,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul] at hmono
    rw [integral_add hr_int hpi_int]
    rw [measOptimalQValueFrom_def, integral_add hr_int hopt_int] at haStar
    push_cast
    linarith

/-- On countable nonempty action spaces with uniformly bounded rewards, `measOptimalClassValue`
over all measurable policies equals `measOptimalValueFrom env T 0 Fin.elim0`. -/
theorem measOptimalClassValue_univ_eq_measOptimalValueFrom_of_countable
    [Countable A] [Nonempty A] (env : MeasSeqDecisionEnv A O) (T : ℕ)
    {B : ℝ} (hB : ∀ t h a o, |env.reward t h a o| ≤ B) :
    measOptimalClassValue env T Set.univ = measOptimalValueFrom env T 0 Fin.elim0 := by
  have hopt := measurable_measOptimalValueFrom_of_countable env hB
  refine measOptimalClassValue_univ_eq_measOptimalValueFrom env T hB hopt fun ε hε ↦ ?_
  let δ : ℝ := ε / ((T : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨enum, henum⟩ := exists_surjective_nat A
  have hmeas_q : ∀ rem t n, Measurable (fun h : ActionObsHistory A O t ↦
      measOptimalQValueFrom env rem t h (enum n)) := by
    intro rem t n
    have hf : Measurable (fun z : ActionObsHistory A O t × O ↦ env.reward t z.1 (enum n) z.2 +
        measOptimalValueFrom env rem (t + 1) (appendHistory z.1 (enum n) z.2)) :=
      ((env.measurable_reward t).comp
        ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).add
        ((hopt rem (t + 1)).comp ((measurable_appendHistory t).comp
          ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)))
    exact (measurable_integral_kernel_of_bound
      ((env.obsKernel t).comap (fun h ↦ (h, enum n)) (measurable_id.prodMk measurable_const)) hf
      (fun h o ↦ (abs_add_le _ _).trans
        (add_le_add (hB t h (enum n) o) (abs_measOptimalValueFrom_le env hB rem (t + 1) _)))).1
  have hex_eps : ∀ rem t (h : ActionObsHistory A O t),
      ∃ n : ℕ, measOptimalValueFrom env (rem + 1) t h - δ <
        measOptimalQValueFrom env rem t h (enum n) := by
    intro rem t h
    have hlt : measOptimalValueFrom env (rem + 1) t h - δ <
        ⨆ a : A, measOptimalQValueFrom env rem t h a := by
      rw [← measOptimalValueFrom_succ_eq_iSup_measOptimalQValueFrom]; linarith
    obtain ⟨a, ha⟩ := exists_lt_of_lt_ciSup hlt
    obtain ⟨n, rfl⟩ := henum a
    exact ⟨n, ha⟩
  classical
  let idx : (t : ℕ) → ActionObsHistory A O t → ℕ := fun t h ↦ Nat.find (hex_eps (T - t - 1) t h)
  have hidx_meas : ∀ t, Measurable (idx t) := by
    intro t s _
    rw [← Set.biUnion_preimage_singleton (idx t) s]
    refine MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ ?_
    have hpre : idx t ⁻¹' {n} =
        {h : ActionObsHistory A O t | measOptimalValueFrom env (T - t - 1 + 1) t h - δ <
          measOptimalQValueFrom env (T - t - 1) t h (enum n)} ∩
          ⋂ (k : ℕ) (_ : k < n), {h : ActionObsHistory A O t |
            measOptimalQValueFrom env (T - t - 1) t h (enum k) ≤
              measOptimalValueFrom env (T - t - 1 + 1) t h - δ} := by
      ext h
      simp only [idx, Set.mem_preimage, Set.mem_singleton_iff, Nat.find_eq_iff,
        Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, not_lt]
    rw [hpre]
    exact (measurableSet_lt ((hopt (T - t - 1 + 1) t).sub measurable_const)
      (hmeas_q (T - t - 1) t n)).inter
      (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le (hmeas_q (T - t - 1) t k)
          ((hopt (T - t - 1 + 1) t).sub measurable_const))
  let π : MeasAgentPolicy A O :=
    { actKernel := fun t ↦ Kernel.deterministic (fun h ↦ enum (idx t h))
        (Measurable.of_discrete.comp (hidx_meas t))
      isMarkov_actKernel := fun _ ↦ inferInstance }
  have hT_le := measurable_eps_policy_value_ge env T hB hopt enum hex_eps idx
    (fun _ _ ↦ rfl) π (fun _ _ ↦ rfl) T 0 Fin.elim0 (Nat.add_zero T)
  have hδ_le : (T : ℝ) * δ ≤ ε := by
    rw [show (T : ℝ) * δ = ε * ((T : ℝ) / ((T : ℝ) + 1)) by dsimp [δ]; ring]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).mpr (by linarith))
  refine ⟨π, ?_⟩
  rw [measExpectedReturn_def]
  linarith

/-- Stationary policy continuation value in `MeasSeqDecisionEnv.ofBandit ν r hr`. -/
theorem measPolicyValueFrom_ofBandit_const (ν : Kernel A O) [IsMarkovKernel ν]
    (r : A → O → ℝ) (hr : Measurable (Function.uncurry r)) {B : ℝ}
    (hB : ∀ a o, |r a o| ≤ B) (μ : Measure A) [IsProbabilityMeasure μ] :
    ∀ (rem t : ℕ) (h : ActionObsHistory A O t),
      measPolicyValueFrom (MeasSeqDecisionEnv.ofBandit ν r hr)
        ⟨fun _ ↦ Kernel.const _ μ, fun _ ↦ inferInstance⟩ rem t h =
        (rem : ℝ) * ∫ a, (∫ o, r a o ∂(ν a)) ∂μ
  | 0, _, _ => by simp
  | rem + 1, t, h => by
    let π : MeasAgentPolicy A O := ⟨fun _ ↦ Kernel.const _ μ, fun _ ↦ inferInstance⟩
    have hih : ∀ a o, measPolicyValueFrom (MeasSeqDecisionEnv.ofBandit ν r hr) π rem (t + 1)
        (appendHistory h a o) = (rem : ℝ) * ∫ a', (∫ o', r a' o' ∂(ν a')) ∂μ :=
      fun a o ↦ measPolicyValueFrom_ofBandit_const ν r hr hB μ rem (t + 1) (appendHistory h a o)
    have hmean_meas : Measurable (fun a : A ↦ ∫ o, r a o ∂(ν a)) :=
      (measurable_integral_kernel_of_bound ν hr hB).1
    have hmean_int : Integrable (fun a : A ↦ ∫ o, r a o ∂(ν a)) μ := by
      refine integrable_of_abs_le_seq _ hmean_meas (B := B) fun a ↦
        (abs_integral_le_integral_abs).trans <|
          (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (integrable_const _) (ae_of_all _ fun o ↦ hB a o)).trans_eq (by
              simp only [integral_const, smul_eq_mul, Measure.real_def, measure_univ,
                ENNReal.toReal_one, one_mul])
    rw [measPolicyValueFrom_succ]
    simp only [MeasSeqDecisionEnv.obsKernel_ofBandit, MeasSeqDecisionEnv.reward_ofBandit,
      Kernel.const_apply]
    have hstep : ∀ a : A,
        (∫ o, r a o + measPolicyValueFrom (MeasSeqDecisionEnv.ofBandit ν r hr) π rem (t + 1)
            (appendHistory h a o) ∂(ν a)) =
          (∫ o, r a o ∂(ν a)) + (rem : ℝ) * ∫ a', (∫ o', r a' o' ∂(ν a')) ∂μ := fun a ↦ by
      simp_rw [hih a]
      have hr_int : Integrable (fun o ↦ r a o) (ν a) :=
        integrable_of_abs_le_seq _ (hr.comp (measurable_const.prodMk measurable_id))
          fun o ↦ hB a o
      rw [integral_add hr_int (integrable_const _), integral_const, smul_eq_mul,
        Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
    have houter : (∫ a, (∫ o, r a o + measPolicyValueFrom (MeasSeqDecisionEnv.ofBandit ν r hr)
        π rem (t + 1) (appendHistory h a o) ∂(ν a)) ∂μ) =
        ∫ a, ((∫ o, r a o ∂(ν a)) + (rem : ℝ) * ∫ a', (∫ o', r a' o' ∂(ν a')) ∂μ) ∂μ :=
      integral_congr_ae (ae_of_all _ hstep)
    rw [houter, integral_add hmean_int (integrable_const _), integral_const, smul_eq_mul,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- Expected `T`-step return of a stationary policy `μ` in a stationary measurable bandit. -/
theorem measExpectedReturn_ofBandit_const (ν : Kernel A O) [IsMarkovKernel ν]
    (r : A → O → ℝ) (hr : Measurable (Function.uncurry r)) {B : ℝ}
    (hB : ∀ a o, |r a o| ≤ B) (μ : Measure A) [IsProbabilityMeasure μ] (T : ℕ) :
    measExpectedReturn (MeasSeqDecisionEnv.ofBandit ν r hr) T
        ⟨fun _ ↦ Kernel.const _ μ, fun _ ↦ inferInstance⟩ =
      (T : ℝ) * ∫ a, (∫ o, r a o ∂(ν a)) ∂μ := by
  rw [measExpectedReturn_def]
  exact measPolicyValueFrom_ofBandit_const ν r hr hB μ T 0 Fin.elim0

/-- Optimal continuation value over `rem` steps in a stationary measurable multi-armed bandit. -/
theorem measOptimalValueFrom_ofBandit_any [Nonempty A] (ν : Kernel A O) [IsMarkovKernel ν]
    (r : A → O → ℝ) (hr : Measurable (Function.uncurry r)) {B : ℝ} (hB : ∀ a o, |r a o| ≤ B) :
    ∀ (rem t : ℕ) (h : ActionObsHistory A O t),
      measOptimalValueFrom (MeasSeqDecisionEnv.ofBandit ν r hr) rem t h =
        (rem : ℝ) * ⨆ a : A, ∫ o, r a o ∂(ν a)
  | 0, _, _ => by simp
  | rem + 1, t, h => by
    have hih : ∀ a o, measOptimalValueFrom (MeasSeqDecisionEnv.ofBandit ν r hr) rem (t + 1)
        (appendHistory h a o) = (rem : ℝ) * ⨆ a' : A, ∫ o', r a' o' ∂(ν a') :=
      fun a o ↦ measOptimalValueFrom_ofBandit_any ν r hr hB rem (t + 1) (appendHistory h a o)
    have hstep : ∀ a : A,
        (∫ o, r a o + measOptimalValueFrom (MeasSeqDecisionEnv.ofBandit ν r hr) rem (t + 1)
            (appendHistory h a o) ∂(ν a)) =
          (∫ o, r a o ∂(ν a)) + (rem : ℝ) * ⨆ a' : A, ∫ o', r a' o' ∂(ν a') := fun a ↦ by
      simp_rw [hih a]
      have hr_int : Integrable (fun o ↦ r a o) (ν a) :=
        integrable_of_abs_le_seq _ (hr.comp (measurable_const.prodMk measurable_id))
          fun o ↦ hB a o
      rw [integral_add hr_int (integrable_const _), integral_const, smul_eq_mul,
        Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
    rw [measOptimalValueFrom_succ]
    simp only [MeasSeqDecisionEnv.obsKernel_ofBandit, MeasSeqDecisionEnv.reward_ofBandit]
    simp_rw [hstep]
    have hle_B : ∀ a : A, ∫ o, r a o ∂(ν a) ≤ B := fun a ↦
      (le_abs_self _).trans <| (abs_integral_le_integral_abs).trans <|
        (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (integrable_const _) (ae_of_all _ fun o ↦ hB a o)).trans_eq (by
            simp only [integral_const, smul_eq_mul, Measure.real_def, measure_univ,
              ENNReal.toReal_one, one_mul])
    have hbdd : BddAbove (Set.range fun a : A ↦ ∫ o, r a o ∂(ν a)) :=
      ⟨B, fun _ ⟨a, ha⟩ ↦ ha ▸ hle_B a⟩
    have hbdd' : BddAbove (Set.range fun a : A ↦
        (∫ o, r a o ∂(ν a)) + (rem : ℝ) * ⨆ a' : A, ∫ o', r a' o' ∂(ν a')) :=
      ⟨B + (rem : ℝ) * ⨆ a' : A, ∫ o', r a' o' ∂(ν a'),
        fun _ ⟨a, ha⟩ ↦ ha ▸ add_le_add (hle_B a) le_rfl⟩
    refine le_antisymm (ciSup_le fun a ↦ by push_cast; linarith [le_ciSup hbdd a]) ?_
    have hsup : ⨆ a : A, ∫ o, r a o ∂(ν a) ≤
        (⨆ a : A, (∫ o, r a o ∂(ν a)) + (rem : ℝ) * ⨆ a' : A, ∫ o', r a' o' ∂(ν a')) -
          (rem : ℝ) * ⨆ a' : A, ∫ o', r a' o' ∂(ν a') :=
      ciSup_le fun a ↦ by have h1 := le_ciSup hbdd' a; linarith
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

/-- Optimal `T`-step value from `Fin.elim0` in a stationary measurable multi-armed bandit. -/
theorem measOptimalValueFrom_ofBandit [Nonempty A] (ν : Kernel A O) [IsMarkovKernel ν]
    (r : A → O → ℝ) (hr : Measurable (Function.uncurry r)) {B : ℝ} (hB : ∀ a o, |r a o| ≤ B)
    (T : ℕ) :
    measOptimalValueFrom (MeasSeqDecisionEnv.ofBandit ν r hr) T 0 Fin.elim0 =
      (T : ℝ) * ⨆ a : A, ∫ o, r a o ∂(ν a) :=
  measOptimalValueFrom_ofBandit_any ν r hr hB T 0 Fin.elim0

/-- General measurable-space finite-horizon performance-difference identity: under bounded rewards
and measurable optimal values, `measExpectedAdvantageSum` equals
`measOptimalValueFrom env rem t h - measPolicyValueFrom env π_χ rem t h`. -/
theorem measExpectedAdvantageSum_eq_optimalValue_sub_policyValue [Nonempty A]
    (env : MeasSeqDecisionEnv A O) (π_χ : MeasAgentPolicy A O) {B : ℝ}
    (hB : ∀ t h a o, |env.reward t h a o| ≤ B)
    (hopt : ∀ rem t, Measurable (measOptimalValueFrom env rem t)) :
    ∀ (rem t : ℕ) (h : ActionObsHistory A O t),
      measExpectedAdvantageSum env π_χ rem t h =
        measOptimalValueFrom env rem t h - measPolicyValueFrom env π_χ rem t h
  | 0, _, _ => by rw [measExpectedAdvantageSum_zero, measOptimalValueFrom_zero,
      measPolicyValueFrom_zero, sub_self]
  | rem + 1, t, h => by
    have hm_pi := measurable_and_abs_le_measPolicyValueFrom env π_χ hB rem (t + 1)
    obtain ⟨hq_meas, hq_bd⟩ := measPolicyQValueFrom_measurable_of_bound env π_χ hB rem t h
    rw [measExpectedAdvantageSum_succ, measPolicyValueFrom_succ]
    have hinner : ∀ a : A,
        (measOptimalValueFrom env (rem + 1) t h - measOptimalQValueFrom env rem t h a) +
          ∫ o, measExpectedAdvantageSum env π_χ rem (t + 1) (appendHistory h a o)
            ∂(env.obsKernel t (h, a)) =
          measOptimalValueFrom env (rem + 1) t h -
            measPolicyQValueFrom env π_χ rem t h a := by
      intro a
      have hr_int := abs_integral_reward_le hB (t := t) (h := h) (a := a)
      have hopt_int : Integrable (fun o ↦
          measOptimalValueFrom env rem (t + 1) (appendHistory h a o)) (env.obsKernel t (h, a)) :=
        integrable_of_abs_le_seq _
          ((hopt rem (t + 1)).comp ((measurable_appendHistory t).comp
            ((measurable_const.prodMk measurable_const).prodMk measurable_id)))
          (fun o ↦ abs_measOptimalValueFrom_le env hB rem (t + 1) _)
      have hpi_int : Integrable (fun o ↦
          measPolicyValueFrom env π_χ rem (t + 1) (appendHistory h a o))
          (env.obsKernel t (h, a)) :=
        integrable_of_abs_le_seq _
          (hm_pi.1.comp ((measurable_appendHistory t).comp
            ((measurable_const.prodMk measurable_const).prodMk measurable_id)))
          (fun o ↦ hm_pi.2 _)
      have heq_adv : ∫ o, measExpectedAdvantageSum env π_χ rem (t + 1) (appendHistory h a o)
            ∂(env.obsKernel t (h, a)) =
          (∫ o, measOptimalValueFrom env rem (t + 1) (appendHistory h a o)
            ∂(env.obsKernel t (h, a))) -
            ∫ o, measPolicyValueFrom env π_χ rem (t + 1) (appendHistory h a o)
              ∂(env.obsKernel t (h, a)) := by
        rw [← integral_sub hopt_int hpi_int]
        exact integral_congr_ae (ae_of_all _ fun o ↦
          measExpectedAdvantageSum_eq_optimalValue_sub_policyValue env π_χ hB hopt rem (t + 1) _)
      rw [heq_adv, measOptimalQValueFrom_def, measPolicyQValueFrom_def,
        integral_add hr_int hopt_int, integral_add hr_int hpi_int]
      ring
    simp_rw [hinner]
    rw [integral_sub (integrable_const _) (integrable_of_abs_le_seq _ hq_meas hq_bd)]
    simp [measPolicyQValueFrom_def]

/-- General measurable-space reinforcement-learning target-policy distortion equals the squared
expected cumulative optimal-advantage sum along `π_χ`. -/
theorem measRlPolicyDistortion_eq_sq_expectedAdvantageSum [Nonempty A]
    (env : MeasSeqDecisionEnv A O) (π_χ : MeasAgentPolicy A O) {B : ℝ}
    (hB : ∀ t h a o, |env.reward t h a o| ≤ B)
    (hopt : ∀ rem t, Measurable (measOptimalValueFrom env rem t))
    (rem t : ℕ) (h : ActionObsHistory A O t) :
    measRlPolicyDistortion env rem t h π_χ = measExpectedAdvantageSum env π_χ rem t h ^ 2 := by
  rw [measRlPolicyDistortion_def env rem t h π_χ,
    measExpectedAdvantageSum_eq_optimalValue_sub_policyValue env π_χ hB hopt]

end MeasSeqOptimalityAndDistortion

end MeasSeqEnv

end Papers.arxiv_2110_13973

end

end
