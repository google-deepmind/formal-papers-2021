module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behzad Chitsaz, Ahmad Khonsari, Masoumeh
   Moradian, Aresh Dadlani, Mohammad Sadegh Talebi, "Scaling Power Management in Cloud Data
   Centers: A Multi-Level Continuous-Time MDP Approach", arXiv:2108.01292 (v2),
   https://arxiv.org/abs/2108.01292, DOI: https://doi.org/10.1109/TSC.2024.3354202. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.AverageCost
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2108_01292.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic CTMDP Conservation, Uniformized Value Iteration, and Per-Step Complexity

Action-space inclusions, transition-rate conservation, Puterman uniformization into a
row-stochastic discrete-time Markov decision process, tabular Bellman sweep operations, and
asymptotic per-iteration value-iteration complexity for the exact cloud data center CTMDP $M$.

## Main declarations

- `Papers.arxiv_2108_01292.zero_mem_basicFullActionSet`,
  `Papers.arxiv_2108_01292.basicActionSet_subset_basicFullActionSet`,
  `Papers.arxiv_2108_01292.staggeredActionSet_subset_basicFullActionSet`,
  `Papers.arxiv_2108_01292.staggeredActionSet_nonempty_iff`: action-set inclusions and
  nonemptiness.
- `Papers.arxiv_2108_01292.basicRate_nonneg`,
  `Papers.arxiv_2108_01292.basicRate_eq_zero_of_not_mem`,
  `Papers.arxiv_2108_01292.sum_basicRate_eq_basicOutRate`,
  `Papers.arxiv_2108_01292.basicOutRate_pos`,
  `Papers.arxiv_2108_01292.basicOutRate_le_uniformBound`,
  `Papers.arxiv_2108_01292.basicReward_nonpos`: rate conservation and uniformization bounds.
- `Papers.arxiv_2108_01292.BasicStateSub`, `Papers.arxiv_2108_01292.basicActionRateKernel`,
  `Papers.arxiv_2108_01292.isUniformizationBound_basicActionRateKernel`,
  `Papers.arxiv_2108_01292.isRowStochasticKernel_uniformized_basicPolicy`,
  `Papers.arxiv_2108_01292.basicUniformizedReward`, `Papers.arxiv_2108_01292.basicBellmanStep`,
  `Papers.arxiv_2108_01292.basicBellmanSweepSet`,
  `Papers.arxiv_2108_01292.basicBellmanSweepOps`: uniformized discrete-time MDP and Bellman sweep.
- `Papers.arxiv_2108_01292.card_basicStateSpace_real`,
  `Papers.arxiv_2108_01292.sum_card_basicActionSet_neg`,
  `Papers.arxiv_2108_01292.six_mul_sum_card_basicActionSet_pos`,
  `Papers.arxiv_2108_01292.basicBellmanSweepOps_le_poly`,
  `Papers.arxiv_2108_01292.basicBellmanSweepOps_isBigO`,
  `Papers.arxiv_2108_01292.basicBellmanSweepOps_isBigO_pow_five`: exact state/action counts and
  $O(C^2(Q + C^2)(Q + C))$ / $O(C^5)$ complexity bounds.

## Source correspondence

Formalizes Section 3 and the Section 4 complexity motivation of `ArXiv_TSC_submission.tex`
(`arXiv:2108.01292v2`): action spaces (`177-180`, `383-388`), transition rates and rewards
(`184-269`, `\eqref{eq11}`, `\eqref{eq1}`, `\eqref{eq4}`), Puterman Ch. 11 uniformization (`271`),
Lemma 1 (`274-286`, ``), and the $O(C^5)$ moderate-$Q$ bound (`364`).

## Formalization Notes

In the proof of `` (`ArXiv_TSC_submission.tex:282-285`), at the $Q + 1 + C$
boundary states with $b + i^+ = C$, the bulk-setup action $C - b - i^+ = 0$ coincides with $0$,
reducing $|\mathcal{A}_s|$ by $1$ (`sum_card_basicActionSet_neg_ne_paper_at_two_one`,
`sum_card_basicActionSet_pos_ne_paper_at_two_one`); see `README.md#formalization-notes`. The
source polynomial remains an upper bound (`basicBellmanSweepOps_le_poly`), preserving Lemma 1.
-/

public section
noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2108_01292

/-! ### Action-Set Inclusion, Nonemptiness, and Feasibility -/

/-- The origin $(0, 0)$ belongs to `basicStateSpace C Q` for all $C, Q \in \mathbb{N}$. -/
theorem zero_mem_basicStateSpace (C Q : ℕ) : ((0 : ℤ), (0 : ℤ)) ∈ basicStateSpace C Q := by simp

/-- The finite state space `basicStateSpace C Q` is nonempty for all $C, Q \in \mathbb{N}$. -/
theorem basicStateSpace_nonempty (C Q : ℕ) : (basicStateSpace C Q).Nonempty := by
  exact ⟨(0, 0), zero_mem_basicStateSpace C Q⟩

/-- Action $0$ belongs to `basicFullActionSet C s` for every state $s \in \mathcal{S}$. -/
theorem zero_mem_basicFullActionSet {C Q : ℕ} {s : ℤ × ℤ} (hs : s ∈ basicStateSpace C Q) :
    (0 : ℤ) ∈ basicFullActionSet C s := by
  rw [mem_basicStateSpace_iff] at hs; rw [mem_basicFullActionSet_iff]; omega

/-- The full action set `basicFullActionSet C s` is nonempty at every state $s \in \mathcal{S}$. -/
theorem basicFullActionSet_nonempty {C Q : ℕ} {s : ℤ × ℤ} (hs : s ∈ basicStateSpace C Q) :
    (basicFullActionSet C s).Nonempty := by exact ⟨0, zero_mem_basicFullActionSet hs⟩

/-- Action $0$ belongs to the bulk-setup reduced action set `basicActionSet C s`. -/
theorem zero_mem_basicActionSet (C : ℕ) (s : ℤ × ℤ) : (0 : ℤ) ∈ basicActionSet C s := by simp

/-- The bulk-setup reduced action set `basicActionSet C s` is always nonempty. -/
theorem basicActionSet_nonempty (C : ℕ) (s : ℤ × ℤ) : (basicActionSet C s).Nonempty := by
  exact ⟨0, zero_mem_basicActionSet C s⟩

/-- At every $s \in \mathcal{S}$, `basicActionSet C s` is a subset of `basicFullActionSet C s`. -/
theorem basicActionSet_subset_basicFullActionSet {C Q : ℕ} {s : ℤ × ℤ}
    (hs : s ∈ basicStateSpace C Q) : basicActionSet C s ⊆ basicFullActionSet C s := by
  intro a ha; rw [mem_basicStateSpace_iff] at hs; rw [mem_basicActionSet_iff] at ha
  rw [mem_basicFullActionSet_iff]; omega

/-- For every $C$ and $s$, `staggeredActionSet C s` is a subset of `basicFullActionSet C s`. -/
theorem staggeredActionSet_subset_basicFullActionSet (C : ℕ) (s : ℤ × ℤ) :
    staggeredActionSet C s ⊆ basicFullActionSet C s := by
  intro a ha; rw [mem_staggeredActionSet_iff] at ha; rw [mem_basicFullActionSet_iff]; omega

/-- `staggeredActionSet C s` is nonempty iff $s_1 + \max(-s_2, 0) \le C$. -/
theorem staggeredActionSet_nonempty_iff (C : ℕ) (s : ℤ × ℤ) :
    (staggeredActionSet C s).Nonempty ↔ s.1 + max (-s.2) 0 ≤ (C : ℤ) := by
  rw [staggeredActionSet_def, Finset.nonempty_Icc]; omega

/-! ### Piecewise Transition-Rate Evaluations, Closure, and Conservation -/

/-- For $a < 0, s_2 + a > 0$, arrival sends $s$ to $(s_1 + 1, s_2 + a - 1)$ at rate $\lambda$. -/
theorem basicRate_neg_arrival_idle (Q : ℕ) (lam mu gam : ℝ) {s : ℤ × ℤ} {a : ℤ}
    (ha : a < 0) (hi : 0 < s.2 + a) :
    basicRate Q lam mu gam s a (s.1 + 1, s.2 + a - 1) = lam := by
  rw [basicRate_def, ite_eq_left ha, ite_eq_left ⟨hi, rfl⟩]

/-- For $a < 0$ and $s_2 + a = 0$, arrival transitions $s$ to $(s_1, -1)$ at rate $\lambda$. -/
theorem basicRate_neg_arrival_queue (Q : ℕ) (lam mu gam : ℝ) {s : ℤ × ℤ} {a : ℤ}
    (ha : a < 0) (hi : s.2 + a = 0) : basicRate Q lam mu gam s a (s.1, -1) = lam := by
  rcases s with ⟨b, i⟩; dsimp only at hi ⊢; rw [basicRate_def, ite_eq_left ha]; dsimp only
  simp only [Prod.mk.injEq, and_true]; split_ifs <;> first | (exfalso; omega) | rfl

/-- For $a < 0$ and $s_1 > 0$, service completion transitions $s$ to $(s_1 - 1, s_2 + a + 1)$ at
rate $s_1 \mu$. -/
theorem basicRate_neg_departure (Q : ℕ) (lam mu gam : ℝ) {s : ℤ × ℤ} {a : ℤ}
    (ha : a < 0) (hb : 0 < s.1) :
    basicRate Q lam mu gam s a (s.1 - 1, s.2 + a + 1) = (s.1 : ℝ) * mu := by
  rcases s with ⟨b, i⟩; dsimp only at hb ⊢; rw [basicRate_def, ite_eq_left ha]; dsimp only
  simp only [Prod.mk.injEq, and_true]; split_ifs <;> first | (exfalso; omega) | rfl

/-- For $a \ge 0$ and $s_2 > 0$, arrival sends $s$ to $(s_1 + 1, s_2 - 1)$ at rate $\lambda$. -/
theorem basicRate_nonneg_arrival_idle (Q : ℕ) (lam mu gam : ℝ) {s : ℤ × ℤ} {a : ℤ}
    (ha : 0 ≤ a) (hi : 0 < s.2) : basicRate Q lam mu gam s a (s.1 + 1, s.2 - 1) = lam := by
  rw [basicRate_def, ite_eq_right (not_lt.mpr ha), ite_eq_left ⟨hi, rfl⟩]

/-- For $a \ge 0$ and $-Q < s_2 \le 0$, arrival sends $s$ to $(s_1, s_2 - 1)$ at rate $\lambda$. -/
theorem basicRate_nonneg_arrival_queue (Q : ℕ) (lam mu gam : ℝ) {s : ℤ × ℤ} {a : ℤ}
    (ha : 0 ≤ a) (hQ : -(Q : ℤ) < s.2) (hi : s.2 ≤ 0) :
    basicRate Q lam mu gam s a (s.1, s.2 - 1) = lam := by
  rcases s with ⟨b, i⟩; dsimp only at hQ hi ⊢; rw [basicRate_def, ite_eq_right (not_lt.mpr ha)]
  dsimp only; simp only [Prod.mk.injEq, and_true, true_and]
  split_ifs <;> first | (exfalso; omega) | rfl

/-- For $a \ge 0$ and $s_2 = -Q$, a dropped arrival self-transitions $s$ at rate $\lambda$. -/
theorem basicRate_nonneg_arrival_drop (Q : ℕ) (lam mu gam : ℝ) {s : ℤ × ℤ} {a : ℤ}
    (ha : 0 ≤ a) (hi : s.2 = -(Q : ℤ)) : basicRate Q lam mu gam s a (s.1, s.2) = lam := by
  rcases s with ⟨b, i⟩; dsimp only at hi ⊢; rw [basicRate_def, ite_eq_right (not_lt.mpr ha)]
  dsimp only; simp only [Prod.mk.injEq, and_true, true_and]
  split_ifs <;> first | (exfalso; omega) | rfl

/-- For $a \ge 0, s_2 \ge 0$, departure sends $s$ to $(s_1 - 1, s_2 + 1)$ at rate $s_1 \mu$. -/
theorem basicRate_nonneg_departure_idle (Q : ℕ) (lam mu gam : ℝ) {s : ℤ × ℤ} {a : ℤ}
    (ha : 0 ≤ a) (hi : 0 ≤ s.2) :
    basicRate Q lam mu gam s a (s.1 - 1, s.2 + 1) = (s.1 : ℝ) * mu := by
  rcases s with ⟨b, i⟩; dsimp only at hi ⊢; rw [basicRate_def, ite_eq_right (not_lt.mpr ha)]
  dsimp only; simp only [Prod.mk.injEq, and_true]; split_ifs <;> first | (exfalso; omega) | rfl

/-- For $a \ge 0$ and $s_2 < 0$, departure sends $s$ to $(s_1, s_2 + 1)$ at rate $s_1 \mu$. -/
theorem basicRate_nonneg_departure_waiting (Q : ℕ) (lam mu gam : ℝ) {s : ℤ × ℤ} {a : ℤ}
    (ha : 0 ≤ a) (hi : s.2 < 0) :
    basicRate Q lam mu gam s a (s.1, s.2 + 1) = (s.1 : ℝ) * mu := by
  rcases s with ⟨b, i⟩; dsimp only at hi ⊢; rw [basicRate_def, ite_eq_right (not_lt.mpr ha)]
  dsimp only; simp only [Prod.mk.injEq, and_true, true_and]
  split_ifs <;> first | (exfalso; omega) | rfl

/-- For $a \ge 0$ and $s_2 \ge 0$, setup sends $s$ to $(s_1, s_2 + 1)$ at rate $a \gamma$. -/
theorem basicRate_nonneg_setup_idle (Q : ℕ) (lam mu gam : ℝ) {s : ℤ × ℤ} {a : ℤ}
    (ha : 0 ≤ a) (hi : 0 ≤ s.2) : basicRate Q lam mu gam s a (s.1, s.2 + 1) = (a : ℝ) * gam := by
  rcases s with ⟨b, i⟩; dsimp only at hi ⊢; rw [basicRate_def, ite_eq_right (not_lt.mpr ha)]
  dsimp only; simp only [Prod.mk.injEq, and_true, true_and]
  split_ifs <;> first | (exfalso; omega) | rfl

/-- For $a \ge 0$ and $s_2 < 0$, setup sends $s$ to $(s_1 + 1, s_2 + 1)$ at rate $a \gamma$. -/
theorem basicRate_nonneg_setup_waiting (Q : ℕ) (lam mu gam : ℝ) {s : ℤ × ℤ} {a : ℤ}
    (ha : 0 ≤ a) (hi : s.2 < 0) :
    basicRate Q lam mu gam s a (s.1 + 1, s.2 + 1) = (a : ℝ) * gam := by
  rcases s with ⟨b, i⟩; dsimp only at hi ⊢; rw [basicRate_def, ite_eq_right (not_lt.mpr ha)]
  dsimp only; simp only [Prod.mk.injEq, and_true, true_and]
  split_ifs <;> first | (exfalso; omega) | rfl

/-- Diagonal transition rate $q(s \mid s, a)$: equals $\lambda$ when $a \ge 0$ and $s_2 = -Q$, and
$0$ otherwise. -/
theorem basicRate_self (Q : ℕ) (lam mu gam : ℝ) (s : ℤ × ℤ) (a : ℤ) :
    basicRate Q lam mu gam s a s = if 0 ≤ a ∧ s.2 = -(Q : ℤ) then lam else 0 := by
  rcases s with ⟨b, i⟩; rw [basicRate_def]; dsimp only
  simp only [Prod.mk.injEq, and_true, true_and]
  by_cases ha : a < 0
  · rw [ite_eq_left ha]; split_ifs <;> first | (exfalso; omega) | rfl
  · rw [ite_eq_right ha]; split_ifs <;> first | (exfalso; omega) | rfl

/-- Transition rates `basicRate Q lam mu gam s a s'` are nonnegative when $\lambda, \mu, \gamma,
s_1 \ge 0$. -/
theorem basicRate_nonneg (Q : ℕ) {lam mu gam : ℝ} {s : ℤ × ℤ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hgam : 0 ≤ gam) (hb : 0 ≤ s.1) (a : ℤ) (s' : ℤ × ℤ) :
    0 ≤ basicRate Q lam mu gam s a s' := by
  rw [basicRate_def]; have hb0 : 0 ≤ (s.1 : ℝ) := by exact_mod_cast hb
  by_cases ha : a < 0
  · rw [ite_eq_left ha]; split_ifs <;> positivity
  · have ha0 : 0 ≤ (a : ℝ) := by exact_mod_cast not_lt.mp ha
    rw [ite_eq_right ha]; split_ifs <;> positivity

/-- State-space closure of `basicStateSpace C Q`: for $Q \ge 1$, $s \in \mathcal{S}$, and
$a \in \mathcal{A}_s^{\mathrm{full}}$, transition rates to states $s' \notin \mathcal{S}$ vanish. -/
theorem basicRate_eq_zero_of_not_mem {C Q : ℕ} (hQ : 1 ≤ Q) (lam mu gam : ℝ) {s s' : ℤ × ℤ}
    {a : ℤ} (hs : s ∈ basicStateSpace C Q) (ha : a ∈ basicFullActionSet C s)
    (hs' : s' ∉ basicStateSpace C Q) : basicRate Q lam mu gam s a s' = 0 := by
  rcases s with ⟨b, i⟩; rcases s' with ⟨b', i'⟩
  rw [mem_basicStateSpace_iff] at hs hs'; rw [mem_basicFullActionSet_iff] at ha
  dsimp only at hs ha hs'; rw [basicRate_def]; dsimp only; simp only [Prod.mk.injEq]
  split_ifs; all_goals first
    | rfl | (exfalso; omega) | (rw [show b = 0 by omega]; simp) | (rw [show a = 0 by omega]; simp)

private lemma basicRate_eq_sum_neg (Q : ℕ) (lam mu gam : ℝ) (s : ℤ × ℤ) {a : ℤ}
    (ha : a < 0) (s' : ℤ × ℤ) :
    basicRate Q lam mu gam s a s' =
      (if 0 < s.2 + a ∧ s' = (s.1 + 1, s.2 + a - 1) then lam else 0) +
        (if s.2 + a = 0 ∧ s' = (s.1, -1) then lam else 0) +
        (if 0 < s.1 ∧ s' = (s.1 - 1, s.2 + a + 1) then (s.1 : ℝ) * mu else 0) := by
  rcases s with ⟨b, i⟩; rcases s' with ⟨b', i'⟩
  rw [basicRate_def, ite_eq_left ha]; dsimp only; simp only [Prod.mk.injEq]
  split_ifs <;> first | (exfalso; omega) | ring

private lemma basicRate_eq_sum_nonneg (Q : ℕ) (lam mu gam : ℝ) (s : ℤ × ℤ) {a : ℤ}
    (ha : 0 ≤ a) (s' : ℤ × ℤ) :
    basicRate Q lam mu gam s a s' =
      (if 0 < s.2 ∧ s' = (s.1 + 1, s.2 - 1) then lam else 0) +
        (if -(Q : ℤ) < s.2 ∧ s.2 ≤ 0 ∧ s' = (s.1, s.2 - 1) then lam else 0) +
        (if s.2 = -(Q : ℤ) ∧ s' = (s.1, s.2) then lam else 0) +
        (if 0 ≤ s.2 ∧ s' = (s.1 - 1, s.2 + 1) then (s.1 : ℝ) * mu else 0) +
        (if s.2 < 0 ∧ s' = (s.1, s.2 + 1) then (s.1 : ℝ) * mu else 0) +
        (if 0 ≤ s.2 ∧ s' = (s.1, s.2 + 1) then (a : ℝ) * gam else 0) +
        (if s.2 < 0 ∧ s' = (s.1 + 1, s.2 + 1) then (a : ℝ) * gam else 0) := by
  rcases s with ⟨b, i⟩; rcases s' with ⟨b', i'⟩
  rw [basicRate_def, ite_eq_right (not_lt.mpr ha)]; dsimp only; simp only [Prod.mk.injEq]
  by_cases hi : 0 < i
  · have hn2 : ∀ P : Prop, ¬ (-(Q : ℤ) < i ∧ i ≤ 0 ∧ P) := fun _ h ↦ by omega
    have hn3 : i ≠ -(Q : ℤ) := by omega
    have hn5 : ¬ i < 0 := by omega
    simp only [hi, hn2, hn3, hn5, hi.le, true_and, false_and, ite_false]
    split_ifs <;> first | (exfalso; omega) | ring
  · simp only [hi, not_lt.mp hi, true_and, false_and, ite_false]
    by_cases hi0 : 0 ≤ i
    · simp only [hi0, not_lt.mpr hi0, true_and, false_and, ite_false]
      split_ifs <;> first | (exfalso; omega) | ring
    · simp only [hi0, not_le.mp hi0, true_and, false_and, ite_false]
      split_ifs <;> first | (exfalso; omega) | ring

private lemma sum_ite_and_eq {α : Type*} [DecidableEq α] (S : Finset α) (P : Prop) [Decidable P]
    (x : α) (v : ℝ) (h : P → (x ∈ S ∨ v = 0)) :
    (∑ y ∈ S, if P ∧ y = x then v else 0) = if P then v else 0 := by
  by_cases hP : P
  · simp only [hP, true_and, ite_true]; rcases h hP with hx | rfl <;> simp [*]
  · simp [hP]

/-- Transition-rate conservation: for $Q \ge 1$, $s \in \mathcal{S}$, and
$a \in \mathcal{A}_s^{\mathrm{full}}$, $\sum_{s' \in \mathcal{S}} q(s' \mid s, a) = \Psi(s, a)$. -/
theorem sum_basicRate_eq_basicOutRate {C Q : ℕ} (hQ : 1 ≤ Q) (lam mu gam : ℝ) {s : ℤ × ℤ}
    {a : ℤ} (hs : s ∈ basicStateSpace C Q) (ha : a ∈ basicFullActionSet C s) :
    ∑ s' ∈ basicStateSpace C Q, basicRate Q lam mu gam s a s' = basicOutRate lam mu gam s a := by
  rw [mem_basicStateSpace_iff] at hs; rw [mem_basicFullActionSet_iff] at ha
  by_cases ha_neg : a < 0
  · simp_rw [basicRate_eq_sum_neg Q lam mu gam s ha_neg, Finset.sum_add_distrib]
    rw [sum_ite_and_eq _ _ _ _ (fun _ ↦ Or.inl (by rw [mem_basicStateSpace_iff]; omega)),
      sum_ite_and_eq _ _ _ _ (fun _ ↦ Or.inl (by rw [mem_basicStateSpace_iff]; omega)),
      sum_ite_and_eq _ _ _ _ (fun _ ↦ Or.inl (by rw [mem_basicStateSpace_iff]; omega)),
      basicOutRate_def, max_eq_right ha_neg.le]
    have hsa : (if 0 < s.2 + a then lam else 0) + (if s.2 + a = 0 then lam else 0) = lam := by
      by_cases hpos : 0 < s.2 + a
      · rw [ite_eq_left hpos, ite_eq_right (by omega), add_zero]
      · rw [ite_eq_right hpos, ite_eq_left (by omega), zero_add]
    have hb : (if 0 < s.1 then (s.1 : ℝ) * mu else 0) = (s.1 : ℝ) * mu := by
      by_cases hb0 : 0 < s.1
      · simp [hb0]
      · rw [ite_eq_right hb0, show s.1 = 0 by omega]; simp
    rw [hsa, hb]; ring
  · have ha0 : 0 ≤ a := not_lt.mp ha_neg
    simp_rw [basicRate_eq_sum_nonneg Q lam mu gam s ha0, ← and_assoc, Finset.sum_add_distrib]
    rw [sum_ite_and_eq _ _ _ _ (fun _ ↦ Or.inl (by rw [mem_basicStateSpace_iff]; omega)),
      sum_ite_and_eq _ _ _ _ (fun _ ↦ Or.inl (by rw [mem_basicStateSpace_iff]; omega)),
      sum_ite_and_eq _ _ _ _ (fun _ ↦ Or.inl (by rw [mem_basicStateSpace_iff]; exact hs)),
      sum_ite_and_eq _ _ _ _ (fun _ ↦ by
        by_cases hb : 0 < s.1
        · exact Or.inl (by rw [mem_basicStateSpace_iff]; omega)
        · exact Or.inr (by rw [show s.1 = 0 by omega]; simp)),
      sum_ite_and_eq _ _ _ _ (fun _ ↦ Or.inl (by rw [mem_basicStateSpace_iff]; omega)),
      sum_ite_and_eq _ _ _ _ (fun _ ↦ by
        by_cases hap : 0 < a
        · exact Or.inl (by rw [mem_basicStateSpace_iff]; omega)
        · exact Or.inr (by rw [show a = 0 by omega]; simp)),
      sum_ite_and_eq _ _ _ _ (fun _ ↦ by
        by_cases hap : 0 < a
        · exact Or.inl (by rw [mem_basicStateSpace_iff]; omega)
        · exact Or.inr (by rw [show a = 0 by omega]; simp)),
      basicOutRate_def, max_eq_left ha0]
    have hlam_sum : (if 0 < s.2 then lam else 0) + (if -(Q : ℤ) < s.2 ∧ s.2 ≤ 0 then lam else 0) +
        (if s.2 = -(Q : ℤ) then lam else 0) = lam := by
      by_cases hi : 0 < s.2
      · rw [ite_eq_left hi, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
      · by_cases hiQ : s.2 = -(Q : ℤ)
        · rw [ite_eq_right hi, ite_eq_right (by omega), ite_eq_left hiQ]; ring
        · rw [ite_eq_right hi, ite_eq_left (by omega), ite_eq_right hiQ]; ring
    have hmu_sum : (if 0 ≤ s.2 then (s.1 : ℝ) * mu else 0) +
        (if s.2 < 0 then (s.1 : ℝ) * mu else 0) = (s.1 : ℝ) * mu := by
      by_cases hi0 : 0 ≤ s.2 <;> simp [hi0, not_lt.mpr, not_le.mp]
    have hgam_sum : (if 0 ≤ s.2 then (a : ℝ) * gam else 0) +
        (if s.2 < 0 then (a : ℝ) * gam else 0) = (a : ℝ) * gam := by
      by_cases hi0 : 0 ≤ s.2 <;> simp [hi0, not_lt.mpr, not_le.mp]
    linarith

/-- When $\lambda > 0$, $\mu \ge 0$, $\gamma \ge 0$, and $s \in \mathcal{S}$,
`basicOutRate lam mu gam s a` is strictly positive. -/
theorem basicOutRate_pos {C Q : ℕ} {lam mu gam : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hgam : 0 ≤ gam) {s : ℤ × ℤ} (hs : s ∈ basicStateSpace C Q) (a : ℤ) :
    0 < basicOutRate lam mu gam s a := by
  rw [mem_basicStateSpace_iff] at hs; rw [basicOutRate_def]
  have hb : 0 ≤ (s.1 : ℝ) := by exact_mod_cast hs.1
  have ha : 0 ≤ ((max a 0 : ℤ) : ℝ) := by exact_mod_cast le_max_right a 0
  positivity

/-- Uniform upper bound $\Psi(s, a) \le C \gamma + C \mu + \lambda$ for $\mu, \gamma \ge 0$,
$s \in \mathcal{S}$, and $a \in \mathcal{A}_s^{\mathrm{full}}$. -/
theorem basicOutRate_le_uniformBound {C Q : ℕ} (lam : ℝ) {mu gam : ℝ} (hmu : 0 ≤ mu)
    (hgam : 0 ≤ gam) {s : ℤ × ℤ} (hs : s ∈ basicStateSpace C Q) {a : ℤ}
    (ha : a ∈ basicFullActionSet C s) :
    basicOutRate lam mu gam s a ≤ (C : ℝ) * gam + (C : ℝ) * mu + lam := by
  rw [mem_basicStateSpace_iff] at hs; rw [mem_basicFullActionSet_iff] at ha; rw [basicOutRate_def]
  have hbC : (s.1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast (by omega : s.1 ≤ (C : ℤ))
  have haC : ((max a 0 : ℤ) : ℝ) ≤ (C : ℝ) := by exact_mod_cast (by omega : max a 0 ≤ (C : ℤ))
  linarith [mul_le_mul_of_nonneg_right haC hgam, mul_le_mul_of_nonneg_right hbC hmu]

/-- Nonpositivity of `basicReward` under $\lambda > 0$ and nonnegative rates and penalty weights. -/
theorem basicReward_nonpos {C Q : ℕ} {lam mu gam cPerf cPower cPowerSetup : ℝ} (hlam : 0 < lam)
    (hmu : 0 ≤ mu) (hgam : 0 ≤ gam) (hcPerf : 0 ≤ cPerf) (hcPower : 0 ≤ cPower)
    (hcPowerSetup : 0 ≤ cPowerSetup) {s : ℤ × ℤ} (hs : s ∈ basicStateSpace C Q) (a : ℤ) :
    basicReward lam mu gam cPerf cPower cPowerSetup s a ≤ 0 := by
  have hpsi : 0 < basicOutRate lam mu gam s a := basicOutRate_pos hlam hmu hgam hs a
  rw [basicReward_def]
  have hi_pos : 0 ≤ ((max s.2 0 : ℤ) : ℝ) := by exact_mod_cast le_max_right s.2 0
  have ha_pos : 0 ≤ ((max a 0 : ℤ) : ℝ) := by exact_mod_cast le_max_right a 0
  exact mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hpsi.le) (by positivity)

/-! ### Uniformized Discrete-Time MDP and Bellman Value-Iteration Operator -/

/-- Finite subtype `{s : ℤ × ℤ // s ∈ basicStateSpace C Q}` of valid states of $M$. -/
abbrev BasicStateSub (C Q : ℕ) : Type := {s : ℤ × ℤ // s ∈ basicStateSpace C Q}

/-- `BasicStateSub C Q` is nonempty for all $C, Q \in \mathbb{N}$. -/
instance instNonemptyBasicStateSub (C Q : ℕ) : Nonempty (BasicStateSub C Q) :=
  ⟨⟨(0, 0), zero_mem_basicStateSpace C Q⟩⟩

/-- Action-indexed transition rate kernel on `BasicStateSub C Q` induced by `basicRate`. -/
def basicActionRateKernel {C : ℕ} (Q : ℕ) (lam mu gam : ℝ) (a : ℤ)
    (x y : BasicStateSub C Q) : ℝ := basicRate Q lam mu gam x.1 a y.1

/-- Explicit definition of `basicActionRateKernel`. -/
theorem basicActionRateKernel_def {C : ℕ} (Q : ℕ) (lam mu gam : ℝ) (a : ℤ)
    (x y : BasicStateSub C Q) :
    basicActionRateKernel Q lam mu gam a x y = basicRate Q lam mu gam x.1 a y.1 := by rfl

/-- Evaluation of `basicActionRateKernel` at state subtypes $x, y$. -/
@[simp] theorem basicActionRateKernel_apply {C : ℕ} (Q : ℕ) (lam mu gam : ℝ) (a : ℤ)
    (x y : BasicStateSub C Q) :
    basicActionRateKernel Q lam mu gam a x y = basicRate Q lam mu gam x.1 a y.1 := by rfl

/-- For $\lambda, \mu, \gamma \ge 0$, `basicActionRateKernel` has nonnegative off-diagonal rates. -/
theorem isNonnegOffDiag_basicActionRateKernel {C Q : ℕ} {lam mu gam : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 ≤ mu) (hgam : 0 ≤ gam) (a : ℤ) :
    ProbabilityTheory.IsNonnegOffDiag (basicActionRateKernel (C := C) Q lam mu gam a) := by
  rw [ProbabilityTheory.isNonnegOffDiag_iff]
  exact fun x y _ ↦ basicRate_nonneg Q hlam hmu hgam (mem_basicStateSpace_iff.mp x.2).1 a y.1

/-- Decomposition of $\Psi(x, a)$ into off-diagonal `outgoingRate` plus diagonal self-rate. -/
theorem outgoingRate_basicActionRateKernel_add_self {C Q : ℕ} (hQ : 1 ≤ Q) (lam mu gam : ℝ)
    (x : BasicStateSub C Q) {a : ℤ} (ha : a ∈ basicFullActionSet C x.1) :
    ProbabilityTheory.outgoingRate (basicActionRateKernel Q lam mu gam a) x +
      basicRate Q lam mu gam x.1 a x.1 = basicOutRate lam mu gam x.1 a := by
  have htot : ∑ y : BasicStateSub C Q, basicActionRateKernel Q lam mu gam a x y =
      basicOutRate lam mu gam x.1 a := by
    rw [← sum_basicRate_eq_basicOutRate hQ lam mu gam x.2 ha]
    exact Finset.sum_coe_sort (basicStateSpace C Q) (fun s' ↦ basicRate Q lam mu gam x.1 a s')
  rw [ProbabilityTheory.outgoingRate_def, add_comm,
    ← basicActionRateKernel_apply Q lam mu gam a x x,
    Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), htot]

/-- For $Q \ge 1$, $\lambda \ge 0$, and $a \in \mathcal{A}_x^{\mathrm{full}}$, `outgoingRate` is at
most `basicOutRate lam mu gam x.1 a`. -/
theorem outgoingRate_basicActionRateKernel_le {C Q : ℕ} {lam : ℝ} (hQ : 1 ≤ Q) (hlam : 0 ≤ lam)
    (mu gam : ℝ) (x : BasicStateSub C Q) {a : ℤ} (ha : a ∈ basicFullActionSet C x.1) :
    ProbabilityTheory.outgoingRate (basicActionRateKernel Q lam mu gam a) x ≤
      basicOutRate lam mu gam x.1 a := by
  have h0 : 0 ≤ basicRate Q lam mu gam x.1 a x.1 := by rw [basicRate_self]; split_ifs <;> linarith
  linarith [outgoingRate_basicActionRateKernel_add_self hQ lam mu gam x ha]

/-- Any $\nu \ge C \gamma + C \mu + \lambda$ with $Q \ge 1$, $\lambda > 0$, and $\mu, \gamma \ge 0$
is a valid uniformization bound for the CTMC rate kernel of any policy in `basicFullActionSet`. -/
theorem isUniformizationBound_basicActionRateKernel {C Q : ℕ} {lam mu gam ν : ℝ} (hQ : 1 ≤ Q)
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hgam : 0 ≤ gam)
    (hν : (C : ℝ) * gam + (C : ℝ) * mu + lam ≤ ν)
    (π : (x : BasicStateSub C Q) → {a : ℤ // a ∈ basicFullActionSet C x.1}) :
    ProbabilityTheory.IsUniformizationBound
      (fun x y : BasicStateSub C Q ↦ basicRate Q lam mu gam x.1 (π x).1 y.1) ν := by
  rw [ProbabilityTheory.isUniformizationBound_iff]
  refine ⟨by linarith [show 0 < (C : ℝ) * gam + (C : ℝ) * mu + lam by positivity], fun x ↦ ?_⟩
  rw [show ProbabilityTheory.outgoingRate
      (fun u y : BasicStateSub C Q ↦ basicRate Q lam mu gam u.1 (π u).1 y.1) x =
      ProbabilityTheory.outgoingRate (basicActionRateKernel Q lam mu gam (π x).1) x by
    simp only [ProbabilityTheory.outgoingRate_def, basicActionRateKernel_apply]]
  exact (outgoingRate_basicActionRateKernel_le hQ hlam.le mu gam x (π x).2).trans
    ((basicOutRate_le_uniformBound lam hmu hgam x.2 (π x).2).trans hν)

/-- For $Q \ge 1$, $\lambda > 0$, $\mu, \gamma \ge 0$, and $\nu \ge C \gamma + C \mu + \lambda$,
the uniformized transition matrix of any policy in `basicFullActionSet` is row-stochastic. -/
theorem isRowStochasticKernel_uniformized_basicPolicy {C Q : ℕ} {lam mu gam ν : ℝ} (hQ : 1 ≤ Q)
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hgam : 0 ≤ gam)
    (hν : (C : ℝ) * gam + (C : ℝ) * mu + lam ≤ ν)
    (π : (x : BasicStateSub C Q) → {a : ℤ // a ∈ basicFullActionSet C x.1}) :
    ProbabilityTheory.IsRowStochasticKernel (ProbabilityTheory.uniformizedMatrix
      (fun x y : BasicStateSub C Q ↦ basicRate Q lam mu gam x.1 (π x).1 y.1) ν) := by
  refine ProbabilityTheory.isRowStochasticKernel_uniformizedMatrix ?_
    (isUniformizationBound_basicActionRateKernel hQ hlam hmu hgam hν π)
  rw [ProbabilityTheory.isNonnegOffDiag_iff]
  exact fun x y _ ↦
    basicRate_nonneg Q hlam.le hmu hgam (mem_basicStateSpace_iff.mp x.2).1 (π x).1 y.1

/-- Uniformized discrete-time per-step reward $\hat{r}(s, a) = r(s, a)\,\Psi(s, a) / \nu$. -/
def basicUniformizedReward (lam mu gam cPerf cPower cPowerSetup ν : ℝ) (s : ℤ × ℤ) (a : ℤ) : ℝ :=
  basicReward lam mu gam cPerf cPower cPowerSetup s a * basicOutRate lam mu gam s a / ν

/-- Explicit definition of `basicUniformizedReward`. -/
theorem basicUniformizedReward_def (lam mu gam cPerf cPower cPowerSetup ν : ℝ) (s : ℤ × ℤ)
    (a : ℤ) : basicUniformizedReward lam mu gam cPerf cPower cPowerSetup ν s a =
    basicReward lam mu gam cPerf cPower cPowerSetup s a * basicOutRate lam mu gam s a / ν := by rfl

/-- For $\Psi(s, a) > 0$, `basicUniformizedReward` simplifies to
$-(c_{\mathrm{perf}}|i^-| + c_{\mathrm{power}} i^+ + c'_{\mathrm{power}} a^+) / \nu$. -/
theorem basicUniformizedReward_eq_of_outRate_pos {lam mu gam cPerf cPower cPowerSetup : ℝ} (ν : ℝ)
    {s : ℤ × ℤ} {a : ℤ} (hPsi : 0 < basicOutRate lam mu gam s a) :
    basicUniformizedReward lam mu gam cPerf cPower cPowerSetup ν s a =
      -(cPerf * |((min s.2 0 : ℤ) : ℝ)| + cPower * ((max s.2 0 : ℤ) : ℝ) +
        cPowerSetup * ((max a 0 : ℤ) : ℝ)) / ν := by
  rw [basicUniformizedReward_def, basicReward_def]; have hne := hPsi.ne'; field_simp [hne]

/-- On `basicStateSpace C Q` with $\lambda > 0$ and $\mu, \gamma \ge 0$, `basicUniformizedReward`
equals the $\nu$-rescaled instantaneous penalty rate. -/
theorem basicUniformizedReward_eq_of_mem {C Q : ℕ} {lam mu gam : ℝ}
    (cPerf cPower cPowerSetup ν : ℝ) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hgam : 0 ≤ gam)
    {s : ℤ × ℤ} (hs : s ∈ basicStateSpace C Q) (a : ℤ) :
    basicUniformizedReward lam mu gam cPerf cPower cPowerSetup ν s a =
      -(cPerf * |((min s.2 0 : ℤ) : ℝ)| + cPower * ((max s.2 0 : ℤ) : ℝ) +
        cPowerSetup * ((max a 0 : ℤ) : ℝ)) / ν := by
  exact basicUniformizedReward_eq_of_outRate_pos ν (basicOutRate_pos hlam hmu hgam hs a)

/-- One synchronous Bellman value-iteration backup on the uniformized discrete-time MDP of $M$,
maximizing $\hat{r}(s, a) + \sum_{s' \in \mathcal{S}} P_{\nu}(s' \mid s, a)\,V(s')$ over
$a \in \mathcal{A}_s$. -/
def basicBellmanStep {C : ℕ} (Q : ℕ) (lam mu gam cPerf cPower cPowerSetup ν : ℝ)
    (V : BasicStateSub C Q → ℝ) (x : BasicStateSub C Q) : ℝ :=
  (basicActionSet C x.1).sup' (basicActionSet_nonempty C x.1) fun a ↦
    basicUniformizedReward lam mu gam cPerf cPower cPowerSetup ν x.1 a +
      ∑ y : BasicStateSub C Q,
        ProbabilityTheory.uniformizedMatrix (basicActionRateKernel Q lam mu gam a) ν x y * V y

/-- Explicit definition of `basicBellmanStep`. -/
theorem basicBellmanStep_def {C : ℕ} (Q : ℕ) (lam mu gam cPerf cPower cPowerSetup ν : ℝ)
    (V : BasicStateSub C Q → ℝ) (x : BasicStateSub C Q) :
    basicBellmanStep Q lam mu gam cPerf cPower cPowerSetup ν V x =
      (basicActionSet C x.1).sup' (basicActionSet_nonempty C x.1) fun a ↦
        basicUniformizedReward lam mu gam cPerf cPower cPowerSetup ν x.1 a +
          ∑ y : BasicStateSub C Q,
            ProbabilityTheory.uniformizedMatrix (basicActionRateKernel Q lam mu gam a) ν x y *
              V y := by rfl

/-- Finite set $\{(s, a, s') \mid s \in \mathcal{S},\; a \in \mathcal{A}_s,\; s' \in \mathcal{S}\}$
of state-action-next-state triples traversed by one tabular Bellman value-iteration sweep. -/
def basicBellmanSweepSet (C Q : ℕ) : Finset ((ℤ × ℤ) × ℤ × (ℤ × ℤ)) :=
  (basicStateSpace C Q).biUnion fun s ↦
    (basicActionSet C s ×ˢ basicStateSpace C Q).map ⟨fun p ↦ (s, p), fun _ _ h ↦ (Prod.mk.inj h).2⟩

/-- Explicit definition of `basicBellmanSweepSet`. -/
theorem basicBellmanSweepSet_def (C Q : ℕ) :
    basicBellmanSweepSet C Q = (basicStateSpace C Q).biUnion fun s ↦
      (basicActionSet C s ×ˢ basicStateSpace C Q).map
        ⟨fun p ↦ (s, p), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by rfl

/-- Membership characterization of `basicBellmanSweepSet C Q`. -/
@[simp] theorem mem_basicBellmanSweepSet_iff {C Q : ℕ} {t : (ℤ × ℤ) × ℤ × (ℤ × ℤ)} :
    t ∈ basicBellmanSweepSet C Q ↔
      t.1 ∈ basicStateSpace C Q ∧ t.2.1 ∈ basicActionSet C t.1 ∧ t.2.2 ∈ basicStateSpace C Q := by
  rcases t with ⟨s, a, s'⟩; rw [basicBellmanSweepSet_def]
  simp only [Finset.mem_biUnion, Finset.mem_map, Finset.mem_product]
  constructor
  · rintro ⟨s₀, hs₀, ⟨a₀, s₀'⟩, ⟨ha₀, hs₀'⟩, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, heq'⟩
    rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩; exact ⟨hs₀, ha₀, hs₀'⟩
  · rintro ⟨hs, ha, hs'⟩; exact ⟨s, hs, (a, s'), ⟨ha, hs'⟩, rfl⟩

/-- Elementary state-action-state inner-loop operation count of one tabular Bellman sweep. -/
def basicBellmanSweepOps (C Q : ℕ) : ℕ := (basicBellmanSweepSet C Q).card

/-- Explicit definition of `basicBellmanSweepOps`. -/
theorem basicBellmanSweepOps_def (C Q : ℕ) :
    basicBellmanSweepOps C Q = (basicBellmanSweepSet C Q).card := by rfl

/-- Exact factorization $|\mathcal{S}| \sum_{s \in \mathcal{S}} |\mathcal{A}_s|$ of
`basicBellmanSweepOps C Q`. -/
theorem basicBellmanSweepOps_eq (C Q : ℕ) :
    basicBellmanSweepOps C Q =
      (basicStateSpace C Q).card * ∑ s ∈ basicStateSpace C Q, (basicActionSet C s).card := by
  rw [basicBellmanSweepOps_def, basicBellmanSweepSet_def, Finset.card_biUnion]
  · simp only [Finset.card_map, Finset.card_product]; rw [← Finset.sum_mul, mul_comm]
  · intro s₁ _ s₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_map, Finset.mem_product]
    rintro _ ⟨⟨_, _⟩, -, rfl⟩ ⟨⟨_, _⟩, -, heq⟩; exact hne (Prod.mk.inj heq).1.symm

/-! ### State/Action Cardinalities, Boundary Discrepancy, and Per-Step Complexity -/

/-- `basicStateSpaceNeg C Q` and `basicStateSpacePos C Q` are disjoint. -/
theorem disjoint_basicStateSpaceNeg_pos (C Q : ℕ) :
    Disjoint (basicStateSpaceNeg C Q) (basicStateSpacePos C Q) := by
  rw [basicStateSpaceNeg_def, basicStateSpacePos_def]
  exact Finset.disjoint_filter.mpr fun _ _ hle hlt ↦ not_lt_of_ge hle hlt

/-- Partition of `basicStateSpace C Q` into `basicStateSpaceNeg C Q` and
`basicStateSpacePos C Q`. -/
theorem basicStateSpace_eq_neg_union_pos (C Q : ℕ) :
    basicStateSpace C Q = basicStateSpaceNeg C Q ∪ basicStateSpacePos C Q := by
  ext s; simp only [Finset.mem_union, mem_basicStateSpace_iff, mem_basicStateSpaceNeg_iff,
    mem_basicStateSpacePos_iff]; omega

/-- Additive decomposition $|\mathcal{S}| = |\mathcal{S}_-| + |\mathcal{S}_+|$. -/
theorem card_basicStateSpace_eq_add (C Q : ℕ) :
    (basicStateSpace C Q).card =
      (basicStateSpaceNeg C Q).card + (basicStateSpacePos C Q).card := by
  rw [basicStateSpace_eq_neg_union_pos,
    Finset.card_union_of_disjoint (disjoint_basicStateSpaceNeg_pos C Q)]

private lemma basicStateSpaceNeg_eq_product (C Q : ℕ) :
    basicStateSpaceNeg C Q = Finset.Icc (0 : ℤ) (C : ℤ) ×ˢ Finset.Icc (-(Q : ℤ)) 0 := by
  ext s; simp only [mem_basicStateSpaceNeg_iff, Finset.mem_product, Finset.mem_Icc]; omega

/-- Exact cardinality $|\mathcal{S}_-| = (Q + 1)(C + 1)$ of the nonpositive-I/W state subset. -/
theorem card_basicStateSpaceNeg (C Q : ℕ) :
    (basicStateSpaceNeg C Q).card = (Q + 1) * (C + 1) := by
  rw [basicStateSpaceNeg_eq_product, Finset.card_product, Int.card_Icc, Int.card_Icc]
  rw [show ((C : ℤ) + 1 - 0).toNat = C + 1 by omega,
    show (0 + 1 - -(Q : ℤ)).toNat = Q + 1 by omega, mul_comm]

private def posStatePairs (C : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range C).biUnion fun k ↦
    (Finset.range (C - k)).map ⟨fun b ↦ (b, k), fun _ _ h ↦ (Prod.mk.inj h).1⟩

private def posPairEmb : (ℕ × ℕ) ↪ (ℤ × ℤ) where
  toFun p := ((p.1 : ℤ), (p.2 : ℤ) + 1)
  inj' p q h := by
    rcases p with ⟨b₁, k₁⟩; rcases q with ⟨b₂, k₂⟩
    simp only [Prod.mk.injEq] at h; ext <;> omega

private lemma basicStateSpacePos_eq_map (C Q : ℕ) :
    basicStateSpacePos C Q = (posStatePairs C).map posPairEmb := by
  ext ⟨b, i⟩
  simp only [mem_basicStateSpacePos_iff, posStatePairs, Finset.mem_map, Finset.mem_biUnion,
    Finset.mem_range, posPairEmb]
  constructor
  · rintro ⟨hb, hi, hsum⟩
    refine ⟨(b.toNat, (i - 1).toNat), ⟨(i - 1).toNat, by omega, b.toNat, by omega, rfl⟩, ?_⟩
    change ((b.toNat : ℤ), ((i - 1).toNat : ℤ) + 1) = (b, i); ext <;> omega
  · rintro ⟨⟨b₀, k₀⟩, ⟨k, hk, b', hb', hpair⟩, himg⟩
    change ((b₀ : ℤ), (k₀ : ℤ) + 1) = (b, i) at himg
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    rcases Prod.mk.inj himg with ⟨rfl, rfl⟩; omega

private lemma sum_basicStateSpacePos_eq (C Q : ℕ) (f : (ℤ × ℤ) → ℕ) :
    ∑ s ∈ basicStateSpacePos C Q, f s =
      ∑ k ∈ Finset.range C, ∑ b ∈ Finset.range (C - k), f ((b : ℤ), (k : ℤ) + 1) := by
  rw [basicStateSpacePos_eq_map, Finset.sum_map, posStatePairs, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_map]; rfl
  · intro k₁ _ k₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_map, Finset.mem_range]
    rintro _ ⟨_, -, rfl⟩ ⟨_, -, heq⟩; exact hne (Prod.mk.inj heq).2.symm

private lemma two_mul_sum_range_sub (C : ℕ) :
    2 * ∑ k ∈ Finset.range C, (C - k) = C * (C + 1) := by
  induction C with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel_left]
    have hstep : ∑ k ∈ Finset.range n, (n + 1 - k) = (∑ k ∈ Finset.range n, (n - k)) + n := by
      rw [Finset.sum_congr rfl fun k hk ↦ show n + 1 - k = (n - k) + 1 by
        have := Finset.mem_range.mp hk; omega,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rw [hstep, mul_add, mul_add, ih]; ring

/-- Twice the cardinality of `basicStateSpacePos C Q` satisfies $2 |\mathcal{S}_+| = C (C + 1)$. -/
theorem two_mul_card_basicStateSpacePos (C Q : ℕ) :
    2 * (basicStateSpacePos C Q).card = C * (C + 1) := by
  rw [show (basicStateSpacePos C Q).card = ∑ k ∈ Finset.range C, (C - k) by
    rw [Finset.card_eq_sum_ones, sum_basicStateSpacePos_eq]; simp, two_mul_sum_range_sub]

/-- Real-valued exact cardinality $|\mathcal{S}| = (C + 1)(Q + C / 2 + 1)$ of `basicStateSpace C Q`.
-/
theorem card_basicStateSpace_real (C Q : ℕ) :
    ((basicStateSpace C Q).card : ℝ) = ((C : ℝ) + 1) * ((Q : ℝ) + (C : ℝ) / 2 + 1) := by
  have hpos : (2 : ℝ) * ((basicStateSpacePos C Q).card : ℝ) = (C : ℝ) * ((C : ℝ) + 1) := by
    exact_mod_cast two_mul_card_basicStateSpacePos C Q
  rw [card_basicStateSpace_eq_add, Nat.cast_add, card_basicStateSpaceNeg]; push_cast; linarith

/-- On `basicStateSpaceNeg C Q`, `(basicActionSet C s).card` is $1$ if $s_1 = C$ and $2$ if
$s_1 < C$. -/
theorem card_basicActionSet_of_mem_neg {C Q : ℕ} {s : ℤ × ℤ} (hs : s ∈ basicStateSpaceNeg C Q) :
    (basicActionSet C s).card = if s.1 = (C : ℤ) then 1 else 2 := by
  rw [mem_basicStateSpaceNeg_iff] at hs
  rw [basicActionSet_def, max_eq_right hs.2.2.2, neg_zero, Finset.Icc_self, sub_zero]
  split_ifs with hC
  · rw [show (C : ℤ) - s.1 = 0 by omega]; simp
  · exact Finset.card_pair (by omega)

/-- Exact total action count $\sum_{s \in \mathcal{S}_-} |\mathcal{A}_s| = (Q + 1)(2 C + 1)$. -/
theorem sum_card_basicActionSet_neg (C Q : ℕ) :
    ∑ s ∈ basicStateSpaceNeg C Q, (basicActionSet C s).card = (Q + 1) * (2 * C + 1) := by
  rw [Finset.sum_congr rfl fun s hs ↦ card_basicActionSet_of_mem_neg hs,
    basicStateSpaceNeg_eq_product, Finset.sum_product, Finset.sum_comm]
  have hinner : ∀ x : ℤ,
      (∑ b ∈ Finset.Icc (0 : ℤ) (C : ℤ), if (b, x).1 = (C : ℤ) then 1 else 2) = 2 * C + 1 := by
    intro _; have hmem : (C : ℤ) ∈ Finset.Icc (0 : ℤ) (C : ℤ) := by simp
    rw [← Finset.add_sum_erase _ _ hmem]; simp only [↓reduceIte]
    rw [Finset.sum_congr rfl fun b hb ↦ ite_eq_right (Finset.ne_of_mem_erase hb),
      Finset.sum_const, Finset.card_erase_of_mem hmem, Int.card_Icc, smul_eq_mul]; omega
  simp_rw [hinner]; rw [Finset.sum_const, Int.card_Icc, smul_eq_mul]
  rw [show (0 + 1 - -(Q : ℤ)).toNat = Q + 1 by omega]

/-- Counterexample at $C = 2, Q = 1$: $\sum_{s \in \mathcal{S}_-} |\mathcal{A}_s| = 10 \ne 12$. -/
theorem sum_card_basicActionSet_neg_ne_paper_at_two_one :
    ∑ s ∈ basicStateSpaceNeg 2 1, (basicActionSet 2 s).card ≠ 2 * (1 + 1) * (2 + 1) := by
  rw [sum_card_basicActionSet_neg]; omega

/-- On `basicStateSpacePos C Q`, `(basicActionSet C s).card` is $s_2 + 1$ when $s_1 + s_2 = C$ and
$s_2 + 2$ when $s_1 + s_2 < C$. -/
theorem card_basicActionSet_of_mem_pos {C Q : ℕ} {s : ℤ × ℤ} (hs : s ∈ basicStateSpacePos C Q) :
    (basicActionSet C s).card =
      if s.1 + s.2 = (C : ℤ) then s.2.toNat + 1 else s.2.toNat + 2 := by
  rw [mem_basicStateSpacePos_iff] at hs; rw [basicActionSet_def, max_eq_left (by omega : 0 ≤ s.2)]
  split_ifs with hbd
  · rw [Finset.insert_eq_of_mem (by rw [Finset.mem_Icc]; omega), Int.card_Icc]; omega
  · rw [Finset.card_insert_of_notMem (by rw [Finset.mem_Icc]; omega), Int.card_Icc]; omega

private lemma six_mul_sum_pos_aux (C : ℕ) :
    6 * (∑ k ∈ Finset.range C, ((C - 1 - k) * (k + 3) + (k + 2))) + 6 * C =
      C * (C + 1) * (C + 8) := by
  induction C with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]; simp only [Nat.add_sub_cancel, Nat.sub_self, zero_mul, zero_add]
    have hsplit : ∑ k ∈ Finset.range n, ((n - k) * (k + 3) + (k + 2)) =
        (∑ k ∈ Finset.range n, ((n - 1 - k) * (k + 3) + (k + 2))) +
          ∑ k ∈ Finset.range n, (k + 3) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [show n - k = (n - 1 - k) + 1 by have := Finset.mem_range.mp hk; omega]; ring
    have hlin : 2 * ∑ k ∈ Finset.range n, (k + 3) = n * (n + 5) := by
      clear ih hsplit; induction n with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, mul_add, ihm]; ring
    calc 6 * ((∑ k ∈ Finset.range n, ((n - k) * (k + 3) + (k + 2))) + (n + 2)) + 6 * (n + 1)
        = (6 * (∑ k ∈ Finset.range n, ((n - 1 - k) * (k + 3) + (k + 2))) + 6 * n) +
            6 * (∑ k ∈ Finset.range n, (k + 3)) + 6 * (n + 2) + 6 := by rw [hsplit]; ring
      _ = n * (n + 1) * (n + 8) + 3 * (n * (n + 5)) + 6 * (n + 2) + 6 := by
          rw [ih, show 6 * ∑ k ∈ Finset.range n, (k + 3) = 3 * (n * (n + 5)) by linarith]
      _ = (n + 1) * (n + 1 + 1) * (n + 1 + 8) := by ring

private lemma sum_card_basicActionSet_pos_eq_range (C Q : ℕ) :
    ∑ s ∈ basicStateSpacePos C Q, (basicActionSet C s).card =
      ∑ k ∈ Finset.range C, ((C - 1 - k) * (k + 3) + (k + 2)) := by
  rw [Finset.sum_congr rfl fun s hs ↦ card_basicActionSet_of_mem_pos hs, sum_basicStateSpacePos_eq]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkC : k < C := Finset.mem_range.mp hk
  rw [show C - k = (C - 1 - k) + 1 by omega, Finset.sum_range_succ, ite_eq_left (by omega)]
  have hinit : ∑ b ∈ Finset.range (C - 1 - k),
      (if (b : ℤ) + ((k : ℤ) + 1) = (C : ℤ) then
        ((k : ℤ) + 1).toNat + 1 else ((k : ℤ) + 1).toNat + 2) = (C - 1 - k) * (k + 3) := by
    rw [Finset.sum_congr rfl fun b hb ↦ show _ = k + 3 by
      have := Finset.mem_range.mp hb; rw [ite_eq_right (by omega)]; omega,
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hinit]; omega

/-- Integer identity $6 \sum_{s \in \mathcal{S}_+} |\mathcal{A}_s| = C(C + 1)(C + 8) - 6 C$. -/
theorem six_mul_sum_card_basicActionSet_pos (C Q : ℕ) :
    6 * ∑ s ∈ basicStateSpacePos C Q, (basicActionSet C s).card =
      C * (C + 1) * (C + 8) - 6 * C := by
  have h := six_mul_sum_pos_aux C; rw [← sum_card_basicActionSet_pos_eq_range C Q] at h; omega

/-- Real-valued exact identity $\sum_{s \in \mathcal{S}_+} |\mathcal{A}_s| =
C(C + 1)(C / 6 + 4 / 3) - C$. -/
theorem sum_card_basicActionSet_pos_real (C Q : ℕ) :
    ((∑ s ∈ basicStateSpacePos C Q, (basicActionSet C s).card : ℕ) : ℝ) =
      (C : ℝ) * ((C : ℝ) + 1) * ((C : ℝ) / 6 + 4 / 3) - (C : ℝ) := by
  have hnat := six_mul_sum_pos_aux C; rw [← sum_card_basicActionSet_pos_eq_range C Q] at hnat
  have h : (6 : ℝ) * ((∑ s ∈ basicStateSpacePos C Q, (basicActionSet C s).card : ℕ) : ℝ) +
      6 * (C : ℝ) = (C : ℝ) * ((C : ℝ) + 1) * ((C : ℝ) + 8) := by exact_mod_cast hnat
  linarith

/-- Counterexample at $C = 2, Q = 1$: $\sum_{s \in \mathcal{S}_+} |\mathcal{A}_s| = 8 \ne 10$. -/
theorem sum_card_basicActionSet_pos_ne_paper_at_two_one :
    ((∑ s ∈ basicStateSpacePos 2 1, (basicActionSet 2 s).card : ℕ) : ℝ) ≠
      (2 : ℝ) * ((2 : ℝ) + 1) * ((2 : ℝ) / 6 + 4 / 3) := by
  rw [sum_card_basicActionSet_pos_real]; norm_num

/-- Exact total action count across $\mathcal{S}$:
$(C + 1)(C^2 / 6 + 4 C / 3 + 2 Q + 2) - (C + Q + 1)$. -/
theorem sum_card_basicActionSet_real (C Q : ℕ) :
    ((∑ s ∈ basicStateSpace C Q, (basicActionSet C s).card : ℕ) : ℝ) =
      ((C : ℝ) + 1) * ((C : ℝ) ^ 2 / 6 + 4 * (C : ℝ) / 3 + 2 * (Q : ℝ) + 2) -
        ((C : ℝ) + (Q : ℝ) + 1) := by
  rw [basicStateSpace_eq_neg_union_pos, Finset.sum_union (disjoint_basicStateSpaceNeg_pos C Q),
    Nat.cast_add, sum_card_basicActionSet_pos_real, sum_card_basicActionSet_neg]; push_cast; ring

/-- Polynomial upper bound `basicBellmanSweepOps C Q` $\le
(C + 1)^2 (Q + C / 2 + 1)(C^2 / 6 + 4 C / 3 + 2 Q + 2)$. -/
theorem basicBellmanSweepOps_le_poly (C Q : ℕ) :
    (basicBellmanSweepOps C Q : ℝ) ≤ ((C : ℝ) + 1) ^ 2 * ((Q : ℝ) + (C : ℝ) / 2 + 1) *
      ((C : ℝ) ^ 2 / 6 + 4 * (C : ℝ) / 3 + 2 * (Q : ℝ) + 2) := by
  rw [basicBellmanSweepOps_eq, Nat.cast_mul, card_basicStateSpace_real,
    sum_card_basicActionSet_real]
  have hS_nonneg : 0 ≤ ((C : ℝ) + 1) * ((Q : ℝ) + (C : ℝ) / 2 + 1) := by positivity
  have hA_le : ((C : ℝ) + 1) * ((C : ℝ) ^ 2 / 6 + 4 * (C : ℝ) / 3 + 2 * (Q : ℝ) + 2) -
      ((C : ℝ) + (Q : ℝ) + 1) ≤
      ((C : ℝ) + 1) * ((C : ℝ) ^ 2 / 6 + 4 * (C : ℝ) / 3 + 2 * (Q : ℝ) + 2) := by
    linarith [show 0 ≤ (C : ℝ) + (Q : ℝ) + 1 by positivity]
  exact (mul_le_mul_of_nonneg_left hA_le hS_nonneg).trans_eq (by ring)

private lemma basicBellmanSweepOps_le_const_mul {C : ℕ} (hC : 1 ≤ C) (Q : ℕ) :
    (basicBellmanSweepOps C Q : ℝ) ≤
      32 * ((C : ℝ) ^ 2 * ((Q : ℝ) + (C : ℝ) ^ 2) * ((Q : ℝ) + (C : ℝ))) := by
  have h1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hCsq : (C : ℝ) ≤ (C : ℝ) ^ 2 := by nlinarith
  have h12 := mul_le_mul (show ((C : ℝ) + 1) ^ 2 ≤ 4 * (C : ℝ) ^ 2 by nlinarith)
    (show (Q : ℝ) + (C : ℝ) / 2 + 1 ≤ 2 * ((Q : ℝ) + (C : ℝ)) by linarith)
    (by positivity) (by positivity)
  have h123 := mul_le_mul h12 (show (C : ℝ) ^ 2 / 6 + 4 * (C : ℝ) / 3 + 2 * (Q : ℝ) + 2 ≤
    4 * ((Q : ℝ) + (C : ℝ) ^ 2) by linarith) (by positivity) (by positivity)
  exact (basicBellmanSweepOps_le_poly C Q).trans (h123.trans_eq (by ring))

/-- Asymptotic per-step value-iteration complexity: as $(C, Q) \to \infty$ along `Filter.atTop` on
$\mathbb{N} \times \mathbb{N}$, `basicBellmanSweepOps C Q` is $O(C^2 (Q + C^2)(Q + C))$. -/
theorem basicBellmanSweepOps_isBigO :
    (fun p : ℕ × ℕ ↦ (basicBellmanSweepOps p.1 p.2 : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 2 * ((p.2 : ℝ) + (p.1 : ℝ) ^ 2) * ((p.2 : ℝ) + (p.1 : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound 32 (Filter.eventually_atTop.mpr ⟨(1, 0), fun p hp ↦ ?_⟩)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact basicBellmanSweepOps_le_const_mul hp.1 p.2

/-- Moderate-queue complexity specialization: for any $Q : \mathbb{N} \to \mathbb{N}$ satisfying
$Q(C) = O(C)$ as $C \to \infty$, `basicBellmanSweepOps C (Q C)` is $O(C^5)$. -/
theorem basicBellmanSweepOps_isBigO_pow_five {Q : ℕ → ℕ}
    (hQ : (fun C : ℕ ↦ (Q C : ℝ)) =O[Filter.atTop] (fun C : ℕ ↦ (C : ℝ))) :
    (fun C ↦ (basicBellmanSweepOps C (Q C) : ℝ)) =O[Filter.atTop] (fun C ↦ (C : ℝ) ^ 5) := by
  obtain ⟨M, hM_pos, hM⟩ := Asymptotics.isBigO_iff'.mp hQ
  obtain ⟨C₀, hC₀⟩ := Filter.eventually_atTop.mp hM
  refine Asymptotics.IsBigO.of_bound (32 * (M + 1) ^ 2)
    (Filter.eventually_atTop.mpr ⟨max C₀ 1, fun C hC ↦ ?_⟩)
  have hC1 : 1 ≤ C := (le_max_right C₀ 1).trans hC
  have hQC : (Q C : ℝ) ≤ M * (C : ℝ) := by
    have h := hC₀ C ((le_max_left C₀ 1).trans hC)
    rwa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  have h1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC1
  have hCsq : (C : ℝ) ≤ (C : ℝ) ^ 2 := by nlinarith
  have hprod : ((Q C : ℝ) + (C : ℝ) ^ 2) * ((Q C : ℝ) + (C : ℝ)) ≤
      ((M + 1) * (C : ℝ) ^ 2) * ((M + 1) * (C : ℝ)) :=
    mul_le_mul (by nlinarith) (by linarith) (by positivity) (by positivity)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  calc (basicBellmanSweepOps C (Q C) : ℝ)
      ≤ 32 * ((C : ℝ) ^ 2 * ((Q C : ℝ) + (C : ℝ) ^ 2) * ((Q C : ℝ) + (C : ℝ))) :=
        basicBellmanSweepOps_le_const_mul hC1 (Q C)
    _ = 32 * (C : ℝ) ^ 2 * (((Q C : ℝ) + (C : ℝ) ^ 2) * ((Q C : ℝ) + (C : ℝ))) := by ring
    _ ≤ 32 * (C : ℝ) ^ 2 * (((M + 1) * (C : ℝ) ^ 2) * ((M + 1) * (C : ℝ))) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 32 * (M + 1) ^ 2 * (C : ℝ) ^ 5 := by ring

end Papers.arxiv_2108_01292
