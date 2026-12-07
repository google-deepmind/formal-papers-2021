module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jixiang Zhang and Yinfei Xu, "Age of Information in Relay-Assisted Status Updating Systems",
arXiv:2107.01833 (v2), https://arxiv.org/abs/2107.01833. Original paper copyright (c) 2021 Jixiang
Zhang and Yinfei Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2107_01833.Defs

/-!
# Bufferless Preemptive Relay AoI Markov Chain ($AoI_{NB}^P$): Transitions and Stationary Law

This module formalizes the two-dimensional discrete-time Age of Information (AoI) Markov chain
$AoI_{NB}^P = \{(n_k, m_k) : n_k > m_k \ge 0\}$ of Section III-A (Tables I–II, Theorems 1–2) and
Appendix A (Equations (33)–(48)) of `arXiv:2107.01833v2` under standard Lean axioms, for a
bufferless relay-assisted status updating system in which newly arriving packets at the relay
preempt any currently stored relay packet.

## Main declarations

* Microscopic transitions and canonical Markov transition kernel (Tables I and II):
  `nextStateNBP`, `isValidState2D_nextStateNBP`, `stepNBP`, `stepNBP_coe`, `transProbNBP`,
  `transProbNBP_eq_sum_channelOutcomeProb`, `hasSum_transProbNBP`, `tsum_transProbNBP`,
  `innovationTransition_stepNBP_eq_transProbNBP`, `kernelNBP`, `instIsMarkovKernelNBP`,
  `kernelNBP_real_singleton`.
* Stationary balance equations and canonical invariance bridges (Theorem 1, Equation (1)):
  `IsStationaryNBP`, `tsum_stateSpace2D_eq`, `isStationaryNBP_iff_markov_balance`,
  `invariant_kernelNBP_iff`, `measurePreserving_shift_markovChainLaw_kernelNBP_iff`.
* Resonance-free stationary distribution and closed forms (Theorem 2, Equations (2)–(3),
  Appendix A):
  `pi21NBP`, `piNBPColOne`, `piNBP`, `piNBP_zero`, `piNBP_of_le`, `piNBP_one_zero`,
  `piNBP_two_one`, `piNBP_eq_colOne_mul_pow`, `piNBP_succ_eq_mul_delta₁`, `piNBPColOne_succ`,
  `piNBP_pos`, `hasSum_piNBP_col`, `total_sum_piNBP`, `hasSum_piNBP_state2D`,
  `isStationaryNBP_piNBP`, `eq_piNBP_of_isStationaryNBP`, `stationaryPMFNBP`,
  `invariant_kernelNBP_stationaryPMFNBP`, `eq_stationaryPMFNBP_of_invariant`,
  `piNBP_pos_right`, `piNBP_pos_right_resonant`.

## Source correspondence

* Section III-A, Table I and Table II: microscopic state
  transitions and transition probabilities of $AoI_{NB}^P$.
* Section III-A, Theorem 1, Equation (1): system of stationary balance equations for $\pi_{(n,m)}$.
* Section III-A, Theorem 2, Equations (2)–(3) and Appendix A, Equations (33)–(48): explicit
  stationary state probabilities $\pi_{(n,m)}$, column sums, and uniqueness.

## Formalization Notes

* In Theorem 2, Equation (3) (and Appendix A, Equations (47)–(48)) of `arXiv:2107.01833v2`, the
  closed-form fraction divides by $\delta - (1 - p P_1)(1 - P_3)$, which vanishes on the resonant
  parameter locus $\delta = (1 - p P_1)(1 - P_3)$ inside $(0, 1)^4$. Defining `piNBP` directly via
  the division-free convolution sum of Appendix A, Equation (46) (`piNBPColOne`) makes positivity,
  normalization, stationarity, and uniqueness hold unconditionally on $(0, 1)^4$, while yielding
  both Equation (3) (`piNBP_pos_right`) when $\delta \ne (1 - p P_1)(1 - P_3)$ and the resonant
  closed form (`piNBP_pos_right_resonant`) when $\delta = (1 - p P_1)(1 - P_3)$.
-/

public section

namespace Papers.arxiv_2107_01833

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### Microscopic Step and Canonical Markov Transition Kernel (Tables I and II) -/

/-- One-slot microscopic state transition $(n, m) \mapsto (n', m')$ of the bufferless preemptive
relay AoI process $AoI_{NB}^P$ given Boolean slot indicators `A`, `T_sd`, `T_sR`, and `T_Rd`. -/
def nextStateNBP (s : ℕ × ℕ) (A T_sd T_sR T_Rd : Bool) : ℕ × ℕ :=
  if s.2 = 0 then
    if !A then (s.1 + 1, 0)
    else if T_sd then (1, 0) else if T_sR then (s.1 + 1, 1) else (s.1 + 1, 0)
  else
    if !A then (if T_Rd then (s.2 + 1, 0) else (s.1 + 1, s.2 + 1))
    else if T_sd then (1, 0)
    else if T_sR then (if T_Rd then (s.2 + 1, 1) else (s.1 + 1, 1))
    else (if T_Rd then (s.2 + 1, 0) else (s.1 + 1, s.2 + 1))

/-- Definitional unfolding of `nextStateNBP`. -/
lemma nextStateNBP_def (s : ℕ × ℕ) (A T_sd T_sR T_Rd : Bool) :
    nextStateNBP s A T_sd T_sR T_Rd =
      if s.2 = 0 then
        if !A then (s.1 + 1, 0)
        else if T_sd then (1, 0) else if T_sR then (s.1 + 1, 1) else (s.1 + 1, 0)
      else
        if !A then (if T_Rd then (s.2 + 1, 0) else (s.1 + 1, s.2 + 1))
        else if T_sd then (1, 0)
        else if T_sR then (if T_Rd then (s.2 + 1, 1) else (s.1 + 1, 1))
        else (if T_Rd then (s.2 + 1, 0) else (s.1 + 1, s.2 + 1)) := by rfl

/-- `nextStateNBP` preserves the valid state space $S_1 = \{(n, m) : m < n\}$. -/
theorem isValidState2D_nextStateNBP {s : ℕ × ℕ} (hs : IsValidState2D s)
    (A T_sd T_sR T_Rd : Bool) : IsValidState2D (nextStateNBP s A T_sd T_sR T_Rd) := by
  rw [isValidState2D_iff] at hs ⊢; unfold nextStateNBP
  by_cases h : s.2 = 0 <;> cases A <;> cases T_sd <;> cases T_sR <;> cases T_Rd <;>
    simp [h] <;> omega

/-- Bundled one-slot transition map on the canonical state space `State2D` for $AoI_{NB}^P$. -/
def stepNBP (s : State2D) (x : Bool × Bool × Bool × Bool) : State2D :=
  ⟨nextStateNBP s.1 x.1 x.2.1 x.2.2.1 x.2.2.2,
    isValidState2D_nextStateNBP s.2 x.1 x.2.1 x.2.2.1 x.2.2.2⟩

/-- Definitional unfolding of `stepNBP`. -/
lemma stepNBP_def (s : State2D) (x : Bool × Bool × Bool × Bool) :
    stepNBP s x = ⟨nextStateNBP s.1 x.1 x.2.1 x.2.2.1 x.2.2.2,
      isValidState2D_nextStateNBP s.2 x.1 x.2.1 x.2.2.1 x.2.2.2⟩ := by rfl

/-- Coercion of `stepNBP` to `ℕ × ℕ` evaluates to `nextStateNBP`. -/
@[simp, grind =]
lemma stepNBP_coe (s : State2D) (x : Bool × Bool × Bool × Bool) :
    (stepNBP s x : ℕ × ℕ) = nextStateNBP s.1 x.1 x.2.1 x.2.2.1 x.2.2.2 := by rfl

/-- Single-step Markov transition probability $P_{s, t}$ of the bufferless preemptive relay AoI
process $AoI_{NB}^P$. -/
def transProbNBP (p P₁ P₂ P₃ : ℝ) (s t : ℕ × ℕ) : ℝ :=
  if s.2 < s.1 then
    if s.2 = 0 then
      if t = (s.1 + 1, 0) then (1 - p) + p * (1 - P₁) * (1 - P₂)
      else if t = (s.1 + 1, 1) then p * (1 - P₁) * P₂
      else if t = (1, 0) then p * P₁ else 0
    else
      if t = (s.1 + 1, s.2 + 1) then (1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₂) * (1 - P₃)
      else if t = (s.2 + 1, 0) then (1 - p) * P₃ + p * (1 - P₁) * (1 - P₂) * P₃
      else if t = (s.1 + 1, 1) then p * (1 - P₁) * P₂ * (1 - P₃)
      else if t = (s.2 + 1, 1) then p * (1 - P₁) * P₂ * P₃
      else if t = (1, 0) then p * P₁ else 0
  else 0

/-- Definitional unfolding of `transProbNBP`. -/
lemma transProbNBP_def (p P₁ P₂ P₃ : ℝ) (s t : ℕ × ℕ) :
    transProbNBP p P₁ P₂ P₃ s t =
      if s.2 < s.1 then
        if s.2 = 0 then
          if t = (s.1 + 1, 0) then (1 - p) + p * (1 - P₁) * (1 - P₂)
          else if t = (s.1 + 1, 1) then p * (1 - P₁) * P₂
          else if t = (1, 0) then p * P₁ else 0
        else
          if t = (s.1 + 1, s.2 + 1) then (1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₂) * (1 - P₃)
          else if t = (s.2 + 1, 0) then (1 - p) * P₃ + p * (1 - P₁) * (1 - P₂) * P₃
          else if t = (s.1 + 1, 1) then p * (1 - P₁) * P₂ * (1 - P₃)
          else if t = (s.2 + 1, 1) then p * (1 - P₁) * P₂ * P₃
          else if t = (1, 0) then p * P₁ else 0
      else 0 := by rfl

private lemma ite_three_eq_add {Q₁ Q₂ Q₃ : Prop} [Decidable Q₁] [Decidable Q₂] [Decidable Q₃]
    (h12 : Q₁ → ¬Q₂) (h13 : Q₁ → ¬Q₃) (h23 : Q₂ → ¬Q₃) (a₁ a₂ a₃ : ℝ) :
    (if Q₁ then a₁ else if Q₂ then a₂ else if Q₃ then a₃ else 0) =
      (if Q₁ then a₁ else 0) + (if Q₂ then a₂ else 0) + (if Q₃ then a₃ else 0) := by
  by_cases h1 : Q₁; · simp [h1, h12 h1, h13 h1]
  by_cases h2 : Q₂; · simp [h1, h2, h23 h2]
  by_cases h3 : Q₃ <;> simp [h1, h2, h3]

private lemma ite_five_eq_add {Q₁ Q₂ Q₃ Q₄ Q₅ : Prop}
    [Decidable Q₁] [Decidable Q₂] [Decidable Q₃] [Decidable Q₄] [Decidable Q₅]
    (h12 : Q₁ → ¬Q₂) (h13 : Q₁ → ¬Q₃) (h14 : Q₁ → ¬Q₄) (h15 : Q₁ → ¬Q₅)
    (h23 : Q₂ → ¬Q₃) (h24 : Q₂ → ¬Q₄) (h25 : Q₂ → ¬Q₅)
    (h34 : Q₃ → ¬Q₄) (h35 : Q₃ → ¬Q₅) (h45 : Q₄ → ¬Q₅) (a₁ a₂ a₃ a₄ a₅ : ℝ) :
    (if Q₁ then a₁ else if Q₂ then a₂ else if Q₃ then a₃ else if Q₄ then a₄ else
      if Q₅ then a₅ else 0) =
      (if Q₁ then a₁ else 0) + (if Q₂ then a₂ else 0) + (if Q₃ then a₃ else 0) +
        (if Q₄ then a₄ else 0) + (if Q₅ then a₅ else 0) := by
  by_cases h1 : Q₁; · simp [h1, h12 h1, h13 h1, h14 h1, h15 h1]
  by_cases h2 : Q₂; · simp [h1, h2, h23 h2, h24 h2, h25 h2]
  by_cases h3 : Q₃; · simp [h1, h2, h3, h34 h3, h35 h3]
  by_cases h4 : Q₄; · simp [h1, h2, h3, h4, h45 h4]
  by_cases h5 : Q₅ <;> simp [h1, h2, h3, h4, h5]

private lemma transProbNBP_eq_add_ite {s : ℕ × ℕ} (hs : IsValidState2D s)
    (p P₁ P₂ P₃ : ℝ) (t : ℕ × ℕ) :
    transProbNBP p P₁ P₂ P₃ s t =
      if s.2 = 0 then
        (if t = (s.1 + 1, 0) then (1 - p) + p * (1 - P₁) * (1 - P₂) else 0) +
          (if t = (s.1 + 1, 1) then p * (1 - P₁) * P₂ else 0) +
          (if t = (1, 0) then p * P₁ else 0)
      else
        (if t = (s.1 + 1, s.2 + 1) then
          (1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₂) * (1 - P₃) else 0) +
          (if t = (s.2 + 1, 0) then (1 - p) * P₃ + p * (1 - P₁) * (1 - P₂) * P₃ else 0) +
          (if t = (s.1 + 1, 1) then p * (1 - P₁) * P₂ * (1 - P₃) else 0) +
          (if t = (s.2 + 1, 1) then p * (1 - P₁) * P₂ * P₃ else 0) +
          (if t = (1, 0) then p * P₁ else 0) := by
  rw [isValidState2D_iff] at hs; rw [transProbNBP_def]; simp only [hs, ↓reduceIte]
  by_cases hs2 : s.2 = 0 <;> simp only [hs2, ↓reduceIte]
  · refine ite_three_eq_add ?_ ?_ ?_ _ _ _ <;> (rintro rfl h; injection h; omega)
  · refine ite_five_eq_add ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ <;>
      (rintro rfl h; injection h; omega)

private def indEq {α : Type*} [DecidableEq α] (t a : α) : ℝ := if t = a then 1 else 0

private lemma ite_eq_mul_indEq {α : Type*} [DecidableEq α] (t a : α) (x : ℝ) :
    (if t = a then x else 0) = indEq t a * x := by
  unfold indEq; by_cases h : t = a <;> simp [h]

private lemma indEq_comm {α : Type*} [DecidableEq α] (a t : α) : indEq a t = indEq t a := by
  unfold indEq; by_cases h : a = t; · subst h; rfl
  · simp [h, Ne.symm h]

/-- `transProbNBP` equals the total probability of all microscopic Boolean channel outcomes
`(A, T_sd, T_sR, T_Rd)` for which `nextStateNBP` transitions from `s` to `t`. -/
theorem transProbNBP_eq_sum_channelOutcomeProb {s : ℕ × ℕ} (hs : IsValidState2D s)
    (p P₁ P₂ P₃ : ℝ) (t : ℕ × ℕ) :
    transProbNBP p P₁ P₂ P₃ s t =
      ∑ x : Bool × Bool × Bool × Bool with nextStateNBP s x.1 x.2.1 x.2.2.1 x.2.2.2 = t,
        channelOutcomeProb p P₁ P₂ P₃ x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [transProbNBP_eq_add_ite hs, Finset.sum_filter]
  simp only [nextStateNBP_def, channelOutcomeProb_def, Fintype.sum_prod_type, Fintype.sum_bool,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  by_cases hs2 : s.2 = 0 <;>
    simp only [hs2, ↓reduceIte, ite_eq_mul_indEq, indEq_comm _ t] <;> ring

/-- The transition probabilities `transProbNBP p P₁ P₂ P₃ s t` out of any valid state `s` sum to
$1$ over all target states $t \in \mathbb{N}^2$. -/
theorem hasSum_transProbNBP {s : ℕ × ℕ} (hs : IsValidState2D s) (p P₁ P₂ P₃ : ℝ) :
    HasSum (fun t : ℕ × ℕ ↦ transProbNBP p P₁ P₂ P₃ s t) 1 := by
  by_cases hs2 : s.2 = 0
  · have hsum :=
      ((hasSum_ite_eq (s.1 + 1, 0) ((1 - p) + p * (1 - P₁) * (1 - P₂))).add
        (hasSum_ite_eq (s.1 + 1, 1) (p * (1 - P₁) * P₂))).add (hasSum_ite_eq (1, 0) (p * P₁))
    rw [show ((1 - p) + p * (1 - P₁) * (1 - P₂)) + p * (1 - P₁) * P₂ + p * P₁ = 1 by ring] at hsum
    exact hsum.congr_fun fun t ↦ by rw [transProbNBP_eq_add_ite hs]; simp only [hs2, ↓reduceIte]
  · have hsum :=
      ((((hasSum_ite_eq (s.1 + 1, s.2 + 1)
          ((1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₂) * (1 - P₃))).add
        (hasSum_ite_eq (s.2 + 1, 0) ((1 - p) * P₃ + p * (1 - P₁) * (1 - P₂) * P₃))).add
        (hasSum_ite_eq (s.1 + 1, 1) (p * (1 - P₁) * P₂ * (1 - P₃)))).add
        (hasSum_ite_eq (s.2 + 1, 1) (p * (1 - P₁) * P₂ * P₃))).add (hasSum_ite_eq (1, 0) (p * P₁))
    have hval : ((1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₂) * (1 - P₃)) +
        ((1 - p) * P₃ + p * (1 - P₁) * (1 - P₂) * P₃) + p * (1 - P₁) * P₂ * (1 - P₃) +
        p * (1 - P₁) * P₂ * P₃ + p * P₁ = 1 := by ring
    rw [hval] at hsum
    exact hsum.congr_fun fun t ↦ by rw [transProbNBP_eq_add_ite hs]; simp only [hs2, ↓reduceIte]

/-- `tsum` version of `hasSum_transProbNBP`. -/
theorem tsum_transProbNBP {s : ℕ × ℕ} (hs : IsValidState2D s) (p P₁ P₂ P₃ : ℝ) :
    (∑' t : ℕ × ℕ, transProbNBP p P₁ P₂ P₃ s t) = 1 :=
  (hasSum_transProbNBP hs p P₁ P₂ P₃).tsum_eq

/-- Agreement between `ProbabilityTheory.innovationTransition` for `stepNBP` on `State2D` and the
explicit transition matrix `transProbNBP`. -/
theorem innovationTransition_stepNBP_eq_transProbNBP (p P₁ P₂ P₃ : ℝ) (s t : State2D) :
    innovationTransition stepNBP (channelOutcomeWeight p P₁ P₂ P₃) s t =
      transProbNBP p P₁ P₂ P₃ s.1 t.1 := by
  rw [innovationTransition_eq_sum_ite, transProbNBP_eq_sum_channelOutcomeProb s.2,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by simp only [Subtype.ext_iff, stepNBP_coe,
    channelOutcomeWeight_apply]

/-- Canonical Markov transition kernel on `State2D` for the process $AoI_{NB}^P$. -/
noncomputable def kernelNBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1) (hP₂₀ : 0 ≤ P₂) (hP₂₁ : P₂ ≤ 1)
    (hP₃₀ : 0 ≤ P₃) (hP₃₁ : P₃ ≤ 1) : Kernel State2D State2D :=
  innovationKernel stepNBP (channelOutcomeWeight p P₁ P₂ P₃)
    (channelOutcomeWeightsValid hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)

/-- Definitional unfolding of `kernelNBP`. -/
lemma kernelNBP_def {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1) (hP₂₀ : 0 ≤ P₂) (hP₂₁ : P₂ ≤ 1)
    (hP₃₀ : 0 ≤ P₃) (hP₃₁ : P₃ ≤ 1) :
    kernelNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ =
      innovationKernel stepNBP (channelOutcomeWeight p P₁ P₂ P₃)
        (channelOutcomeWeightsValid hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁) := by rfl

/-- `kernelNBP` is a Markov transition kernel on `State2D`. -/
instance instIsMarkovKernelNBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1) (hP₂₀ : 0 ≤ P₂) (hP₂₁ : P₂ ≤ 1)
    (hP₃₀ : 0 ≤ P₃) (hP₃₁ : P₃ ≤ 1) :
    IsMarkovKernel (kernelNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁) := by
  delta kernelNBP; infer_instance

/-- Extended-real singleton transition mass of `kernelNBP`. -/
@[simp, grind =]
lemma kernelNBP_apply_singleton {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1) (hP₂₀ : 0 ≤ P₂) (hP₂₁ : P₂ ≤ 1)
    (hP₃₀ : 0 ≤ P₃) (hP₃₁ : P₃ ≤ 1) (s t : State2D) :
    kernelNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ s {t} =
      ENNReal.ofReal (transProbNBP p P₁ P₂ P₃ s.1 t.1) := by
  rw [kernelNBP_def, innovationKernel_apply_singleton,
    innovationTransition_stepNBP_eq_transProbNBP]

/-- Real singleton transition probability of `kernelNBP`. -/
@[simp, grind =]
lemma kernelNBP_real_singleton {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1) (hP₂₀ : 0 ≤ P₂) (hP₂₁ : P₂ ≤ 1)
    (hP₃₀ : 0 ≤ P₃) (hP₃₁ : P₃ ≤ 1) (s t : State2D) :
    (kernelNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ s).real {t} =
      transProbNBP p P₁ P₂ P₃ s.1 t.1 := by
  rw [kernelNBP_def, innovationKernel_real_singleton,
    innovationTransition_stepNBP_eq_transProbNBP]

/-! ### Stationary Equations (Theorem 1, Equation (1)) and Canonical Invariance Bridges -/

/-- The five-branch system of stationary balance equations for a state distribution
$\pi : \mathbb{N}^2 \to \mathbb{R}$ of $AoI_{NB}^P$, together with support validity ($\pi(n, m) = 0$
for $n \le m$). -/
def IsStationaryNBP (p P₁ P₂ P₃ : ℝ) (π : ℕ × ℕ → ℝ) : Prop :=
  (∀ n m, n ≤ m → π (n, m) = 0) ∧
  (∀ n m, 2 ≤ m → m < n →
    π (n, m) = π (n - 1, m - 1) * ((1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₂) * (1 - P₃))) ∧
  (∀ n, 3 ≤ n →
    π (n, 1) = π (n - 1, 0) * (p * (1 - P₁) * P₂) +
      (∑ j ∈ Finset.Ico 1 (n - 1), π (n - 1, j) * (p * (1 - P₁) * P₂ * (1 - P₃))) +
      (∑' k : ℕ, π (k + n, n - 1) * (p * (1 - P₁) * P₂ * P₃))) ∧
  (π (2, 1) = π (1, 0) * (p * (1 - P₁) * P₂) +
    (∑' k : ℕ, π (k + 2, 1) * (p * (1 - P₁) * P₂ * P₃))) ∧
  (∀ n, 2 ≤ n →
    π (n, 0) = π (n - 1, 0) * ((1 - p) + p * (1 - P₁) * (1 - P₂)) +
      (∑' k : ℕ, π (k + n, n - 1) * ((1 - p) * P₃ + p * (1 - P₁) * (1 - P₂) * P₃))) ∧
  (π (1, 0) =
    ((∑' n : ℕ, π (n + 1, 0)) + (∑' m : ℕ, ∑' k : ℕ, π (k + m + 2, m + 1))) * (p * P₁))

/-- Definitional unfolding of `IsStationaryNBP`. -/
lemma isStationaryNBP_def (p P₁ P₂ P₃ : ℝ) (π : ℕ × ℕ → ℝ) :
    IsStationaryNBP p P₁ P₂ P₃ π ↔
      (∀ n m, n ≤ m → π (n, m) = 0) ∧
      (∀ n m, 2 ≤ m → m < n →
        π (n, m) =
          π (n - 1, m - 1) * ((1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₂) * (1 - P₃))) ∧
      (∀ n, 3 ≤ n →
        π (n, 1) = π (n - 1, 0) * (p * (1 - P₁) * P₂) +
          (∑ j ∈ Finset.Ico 1 (n - 1), π (n - 1, j) * (p * (1 - P₁) * P₂ * (1 - P₃))) +
          (∑' k : ℕ, π (k + n, n - 1) * (p * (1 - P₁) * P₂ * P₃))) ∧
      (π (2, 1) = π (1, 0) * (p * (1 - P₁) * P₂) +
        (∑' k : ℕ, π (k + 2, 1) * (p * (1 - P₁) * P₂ * P₃))) ∧
      (∀ n, 2 ≤ n →
        π (n, 0) = π (n - 1, 0) * ((1 - p) + p * (1 - P₁) * (1 - P₂)) +
          (∑' k : ℕ, π (k + n, n - 1) * ((1 - p) * P₃ + p * (1 - P₁) * (1 - P₂) * P₃))) ∧
      (π (1, 0) =
        ((∑' n : ℕ, π (n + 1, 0)) + (∑' m : ℕ, ∑' k : ℕ, π (k + m + 2, m + 1))) * (p * P₁)) := by
  rfl

/-- Total sum decomposition over $\mathbb{N}^2$ for any summable function $\pi$ vanishing on
$\{(n, m) : n \le m\}$. -/
lemma tsum_stateSpace2D_eq {π : ℕ × ℕ → ℝ} (hπ_sum : Summable π)
    (hπ_zero : ∀ n m, n ≤ m → π (n, m) = 0) :
    (∑' s : ℕ × ℕ, π s) =
      (∑' n : ℕ, π (n + 1, 0)) + (∑' m : ℕ, ∑' k : ℕ, π (k + m + 2, m + 1)) := by
  have hg : Summable (fun s : ℕ × ℕ ↦ π (s.2, s.1)) :=
    hπ_sum.comp_injective (Equiv.prodComm ℕ ℕ).injective
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq π]
  change (∑' s : ℕ × ℕ, (fun p : ℕ × ℕ ↦ π (p.2, p.1)) s) = _
  rw [hg.tsum_prod, hg.prod.tsum_eq_zero_add]
  congr 1
  · rw [(hg.prod_factor 0).tsum_eq_zero_add, hπ_zero 0 0 le_rfl, zero_add]
  · refine tsum_congr fun m ↦ ?_
    rw [← (hg.prod_factor (m + 1)).sum_add_tsum_nat_add (m + 2),
      Finset.sum_eq_zero (fun i hi ↦ hπ_zero i (m + 1) (by
        have := Finset.mem_range.mp hi; omega)),
      zero_add]
    exact tsum_congr fun k ↦ by rw [Nat.add_assoc]

private lemma tsum_mul_transProbNBP_of_two_le (p P₁ P₂ P₃ : ℝ) (π : ℕ × ℕ → ℝ)
    {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    (∑' s : ℕ × ℕ, π s * transProbNBP p P₁ P₂ P₃ s (n, m)) =
      π (n - 1, m - 1) * ((1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₂) * (1 - P₃)) := by
  have hcongr : (fun s : ℕ × ℕ ↦ π s * transProbNBP p P₁ P₂ P₃ s (n, m)) =
      fun s ↦ if s = (n - 1, m - 1) then
        π (n - 1, m - 1) * ((1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₂) * (1 - P₃)) else 0 := by
    ext ⟨i, j⟩; simp only [transProbNBP_def]
    by_cases h : (i, j) = (n - 1, m - 1)
    · rcases Prod.mk.injEq _ _ _ _ |>.mp h with ⟨rfl, rfl⟩
      have hnm : (n, m) = (n - 1 + 1, m - 1 + 1) := by ext <;> dsimp <;> omega
      simp [show m - 1 < n - 1 by omega, show m - 1 ≠ 0 by omega, ← hnm]
    · have hne4 : (n, m) ≠ (i + 1, j + 1) := fun hEq ↦ h (by
        rcases Prod.mk.injEq _ _ _ _ |>.mp hEq with ⟨_, _⟩; ext <;> dsimp <;> omega)
      simp [h, hne4, show (n, m) ≠ (i + 1, 0) by rw [Ne, Prod.mk.injEq]; omega,
        show (n, m) ≠ (i + 1, 1) by rw [Ne, Prod.mk.injEq]; omega,
        show (n, m) ≠ (1, 0) by rw [Ne, Prod.mk.injEq]; omega,
        show (n, m) ≠ (j + 1, 0) by rw [Ne, Prod.mk.injEq]; omega,
        show (n, m) ≠ (j + 1, 1) by rw [Ne, Prod.mk.injEq]; omega]
  rw [hcongr, tsum_ite_eq]

private lemma tsum_mul_transProbNBP_one_zero (p P₁ P₂ P₃ : ℝ) {π : ℕ × ℕ → ℝ}
    (hπ_sum : Summable π) (hπ_zero : ∀ n m, n ≤ m → π (n, m) = 0) :
    (∑' s : ℕ × ℕ, π s * transProbNBP p P₁ P₂ P₃ s (1, 0)) =
      ((∑' n : ℕ, π (n + 1, 0)) + (∑' m : ℕ, ∑' k : ℕ, π (k + m + 2, m + 1))) * (p * P₁) := by
  have hcongr : (fun s : ℕ × ℕ ↦ π s * transProbNBP p P₁ P₂ P₃ s (1, 0)) =
      fun s ↦ π s * (p * P₁) := by
    ext ⟨i, j⟩
    by_cases hij : j < i
    · by_cases hj0 : j = 0
      · subst hj0; simp [transProbNBP_def, hij,
          show (1, 0) ≠ (i + 1, 0) by rw [Ne, Prod.mk.injEq]; omega,
          show (1, 0) ≠ (i + 1, 1) by rw [Ne, Prod.mk.injEq]; omega]
      · simp [transProbNBP_def, hij, hj0,
          show (1, 0) ≠ (i + 1, 1) by rw [Ne, Prod.mk.injEq]; omega,
          show (1, 0) ≠ (i + 1, j + 1) by rw [Ne, Prod.mk.injEq]; omega,
          show (1, 0) ≠ (j + 1, 0) by rw [Ne, Prod.mk.injEq]; omega,
          show (1, 0) ≠ (j + 1, 1) by rw [Ne, Prod.mk.injEq]; omega]
    · simp [transProbNBP_def, hij, hπ_zero i j (Nat.le_of_not_lt hij)]
  rw [hcongr, tsum_mul_right, tsum_stateSpace2D_eq hπ_sum hπ_zero]

private lemma tsum_eq_tsum_of_injective_of_eq_zero {g : ℕ → ℕ × ℕ} (hg : Function.Injective g)
    {f : ℕ × ℕ → ℝ} (hzero : ∀ i j, ((i, j) ∈ Set.range g → False) → f (i, j) = 0) :
    (∑' s : ℕ × ℕ, f s) = ∑' m : ℕ, f (g m) :=
  (hg.tsum_eq fun ⟨i, j⟩ hne ↦ by by_contra hs; exact hne (hzero i j hs)).symm

private lemma summable_col_mul {π : ℕ × ℕ → ℝ} (hπ_sum : Summable π) (n m : ℕ) (c : ℝ) :
    Summable (fun k : ℕ ↦ π (k + n, m) * c) :=
  (hπ_sum.comp_injective fun _ _ hab ↦ by
    rcases Prod.mk.injEq _ _ _ _ |>.mp hab with ⟨h1, _⟩; omega).mul_right c

private lemma tsum_mul_transProbNBP_zero_of_two_le (p P₁ P₂ P₃ : ℝ) {π : ℕ × ℕ → ℝ}
    (hπ_sum : Summable π) {n : ℕ} (hn : 2 ≤ n) :
    (∑' s : ℕ × ℕ, π s * transProbNBP p P₁ P₂ P₃ s (n, 0)) =
      π (n - 1, 0) * ((1 - p) + p * (1 - P₁) * (1 - P₂)) +
        (∑' k : ℕ, π (k + n, n - 1) * ((1 - p) * P₃ + p * (1 - P₁) * (1 - P₂) * P₃)) := by
  let g : ℕ → ℕ × ℕ := fun m ↦ if m = 0 then (n - 1, 0) else (m - 1 + n, n - 1)
  have hg : Function.Injective g := fun a b hab ↦ by
    dsimp [g] at hab; by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
      simp only [ha, hb, ↓reduceIte, Prod.mk.injEq] at hab <;> omega
  have hEq : (n, 0) = (n - 1 + 1, 0) := by rw [Prod.mk.injEq]; omega
  rw [tsum_eq_tsum_of_injective_of_eq_zero hg]
  · have htail : ∀ k : ℕ, π (g (k + 1)) * transProbNBP p P₁ P₂ P₃ (g (k + 1)) (n, 0) =
        π (k + n, n - 1) * ((1 - p) * P₃ + p * (1 - P₁) * (1 - P₂) * P₃) := fun k ↦ by
      dsimp [g]
      simp [transProbNBP_def, show n - 1 < k + n by omega, show n - 1 ≠ 0 by omega,
        show (n, 0) ≠ (k + n + 1, n - 1 + 1) by rw [Ne, Prod.mk.injEq]; omega, ← hEq]
    have hsum_g : Summable (fun m : ℕ ↦ π (g m) * transProbNBP p P₁ P₂ P₃ (g m) (n, 0)) := by
      rw [← summable_nat_add_iff 1]
      exact (summable_col_mul hπ_sum n (n - 1) _).congr fun k ↦ (htail k).symm
    rw [hsum_g.tsum_eq_zero_add]
    congr 1
    · dsimp [g]; simp [transProbNBP_def, show 0 < n - 1 by omega, ← hEq]
    · exact tsum_congr htail
  · intro i j hs
    by_cases hij : j < i
    · by_cases hj0 : j = 0
      · subst hj0
        have hne1 : (n, 0) ≠ (i + 1, 0) := fun hE ↦ hs ⟨0, by
          rcases Prod.mk.injEq _ _ _ _ |>.mp hE; dsimp [g]; rw [Prod.mk.injEq]; omega⟩
        simp [transProbNBP_def, hij, hne1, show (n, 0) ≠ (1, 0) by rw [Ne, Prod.mk.injEq]; omega]
      · have hne2 : (n, 0) ≠ (j + 1, 0) := fun hE ↦ hs ⟨i - n + 1, by
          rcases Prod.mk.injEq _ _ _ _ |>.mp hE; dsimp [g]; rw [Prod.mk.injEq]; omega⟩
        simp [transProbNBP_def, hij, hj0, hne2,
          show (n, 0) ≠ (i + 1, j + 1) by rw [Ne, Prod.mk.injEq]; omega,
          show (n, 0) ≠ (1, 0) by rw [Ne, Prod.mk.injEq]; omega]
    · simp [transProbNBP_def, hij]

private lemma tsum_mul_transProbNBP_two_one (p P₁ P₂ P₃ : ℝ) {π : ℕ × ℕ → ℝ}
    (hπ_sum : Summable π) :
    (∑' s : ℕ × ℕ, π s * transProbNBP p P₁ P₂ P₃ s (2, 1)) =
      π (1, 0) * (p * (1 - P₁) * P₂) +
        (∑' k : ℕ, π (k + 2, 1) * (p * (1 - P₁) * P₂ * P₃)) := by
  let g : ℕ → ℕ × ℕ := fun m ↦ if m = 0 then (1, 0) else (m + 1, 1)
  have hg : Function.Injective g := fun a b hab ↦ by
    dsimp [g] at hab; by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
      simp only [ha, hb, ↓reduceIte, Prod.mk.injEq] at hab <;> omega
  rw [tsum_eq_tsum_of_injective_of_eq_zero hg]
  · have hsum_g : Summable (fun m : ℕ ↦ π (g m) * transProbNBP p P₁ P₂ P₃ (g m) (2, 1)) := by
      rw [← summable_nat_add_iff 1]
      exact summable_col_mul hπ_sum 2 1 (p * (1 - P₁) * P₂ * P₃)
    rw [hsum_g.tsum_eq_zero_add]; rfl
  · intro i j hs
    by_cases hij : j < i
    · by_cases hj0 : j = 0
      · subst hj0
        have hne : (2, 1) ≠ (i + 1, 1) := fun hE ↦ hs ⟨0, by
          rcases Prod.mk.injEq _ _ _ _ |>.mp hE; dsimp [g]; rw [Prod.mk.injEq]; omega⟩
        simp [transProbNBP_def, hij, hne]
      · have hne4 : (2, 1) ≠ (j + 1, 1) := fun hE ↦ hs ⟨i - 1, by
          rcases Prod.mk.injEq _ _ _ _ |>.mp hE
          dsimp [g]; simp only [show i - 1 ≠ 0 by omega, ↓reduceIte]; rw [Prod.mk.injEq]; omega⟩
        simp [transProbNBP_def, hij, hj0, hne4,
          show (2, 1) ≠ (i + 1, j + 1) by rw [Ne, Prod.mk.injEq]; omega,
          show (2, 1) ≠ (i + 1, 1) by rw [Ne, Prod.mk.injEq]; omega]
    · simp [transProbNBP_def, hij]

private lemma tsum_mul_transProbNBP_one_of_three_le (p P₁ P₂ P₃ : ℝ) {π : ℕ × ℕ → ℝ}
    (hπ_sum : Summable π) {n : ℕ} (hn : 3 ≤ n) :
    (∑' s : ℕ × ℕ, π s * transProbNBP p P₁ P₂ P₃ s (n, 1)) =
      π (n - 1, 0) * (p * (1 - P₁) * P₂) +
        (∑ j ∈ Finset.Ico 1 (n - 1), π (n - 1, j) * (p * (1 - P₁) * P₂ * (1 - P₃))) +
        (∑' k : ℕ, π (k + n, n - 1) * (p * (1 - P₁) * P₂ * P₃)) := by
  let g : ℕ → ℕ × ℕ := fun m ↦ if m < n - 1 then (n - 1, m) else (m - (n - 1) + n, n - 1)
  have hg : Function.Injective g := fun a b hab ↦ by
    dsimp [g] at hab; by_cases ha : a < n - 1 <;> by_cases hb : b < n - 1 <;>
      simp only [ha, hb, ↓reduceIte, Prod.mk.injEq] at hab <;> omega
  have hEq : (n, 1) = (n - 1 + 1, 1) := by rw [Prod.mk.injEq]; omega
  rw [tsum_eq_tsum_of_injective_of_eq_zero hg]
  swap
  · intro i j hs
    by_cases hij : j < i
    · by_cases hj0 : j = 0
      · subst hj0
        have hne : (n, 1) ≠ (i + 1, 1) := fun hE ↦ hs ⟨0, by
          rcases Prod.mk.injEq _ _ _ _ |>.mp hE
          dsimp [g]; simp only [show 0 < n - 1 by omega, ↓reduceIte]; rw [Prod.mk.injEq]; omega⟩
        simp [transProbNBP_def, hij, hne]
      · have hne3 : (n, 1) ≠ (i + 1, 1) := fun hE ↦ hs ⟨j, by
          rcases Prod.mk.injEq _ _ _ _ |>.mp hE
          dsimp [g]; simp only [show j < n - 1 by omega, ↓reduceIte]; rw [Prod.mk.injEq]; omega⟩
        have hne4 : (n, 1) ≠ (j + 1, 1) := fun hE ↦ hs ⟨i - n + (n - 1), by
          rcases Prod.mk.injEq _ _ _ _ |>.mp hE; dsimp [g]
          simp only [show ¬(i - n + (n - 1) < n - 1) by omega, ↓reduceIte]
          rw [Prod.mk.injEq]; omega⟩
        simp [transProbNBP_def, hij, hj0, hne3, hne4,
          show (n, 1) ≠ (i + 1, j + 1) by rw [Ne, Prod.mk.injEq]; omega]
    · simp [transProbNBP_def, hij]
  have htail : ∀ k : ℕ, π (g (k + (n - 1))) * transProbNBP p P₁ P₂ P₃ (g (k + (n - 1))) (n, 1) =
      π (k + n, n - 1) * (p * (1 - P₁) * P₂ * P₃) := fun k ↦ by
    dsimp [g]; simp only [show ¬(k + (n - 1) < n - 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
    simp [transProbNBP_def, show n - 1 < k + n by omega, show n - 1 ≠ 0 by omega,
      show (n, 1) ≠ (k + n + 1, n - 1 + 1) by rw [Ne, Prod.mk.injEq]; omega,
      show (n, 1) ≠ (k + n + 1, 1) by rw [Ne, Prod.mk.injEq]; omega, ← hEq]
  have hsum_g : Summable (fun m : ℕ ↦ π (g m) * transProbNBP p P₁ P₂ P₃ (g m) (n, 1)) := by
    rw [← summable_nat_add_iff (n - 1)]
    exact (summable_col_mul hπ_sum n (n - 1) _).congr fun k ↦ (htail k).symm
  rw [← hsum_g.sum_add_tsum_nat_add (n - 1)]
  congr 1
  · have hpos : 0 < n - 1 := by omega
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hpos]
    congr 1
    · dsimp [g]; simp [transProbNBP_def, hpos, ← hEq]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_Ico.mp hj
      dsimp [g]; simp only [hj'.2, ↓reduceIte]
      simp [transProbNBP_def, hj'.2, show j ≠ 0 by omega,
        show (n, 1) ≠ (n - 1 + 1, j + 1) by rw [Ne, Prod.mk.injEq]; omega, ← hEq]
  · exact tsum_congr htail

/-- For any summable distribution $\pi : \mathbb{N}^2 \to \mathbb{R}$ vanishing on
$\{(n, m) : n \le m\}$, `IsStationaryNBP p P₁ P₂ P₃ π` holds if and only if $\pi$ satisfies the
global Markov balance equations $\pi(t) = \sum_{s \in \mathbb{N}^2} \pi(s) P_{s, t}$ for every
valid state $t \in S_1$. -/
theorem isStationaryNBP_iff_markov_balance (p P₁ P₂ P₃ : ℝ) {π : ℕ × ℕ → ℝ}
    (hπ_sum : Summable π) (hπ_zero : ∀ n m, n ≤ m → π (n, m) = 0) :
    IsStationaryNBP p P₁ P₂ P₃ π ↔
      ∀ t, IsValidState2D t → π t = ∑' s : ℕ × ℕ, π s * transProbNBP p P₁ P₂ P₃ s t := by
  rw [isStationaryNBP_def]
  constructor
  · rintro ⟨_, h1, h2, h3, h4, h5⟩ ⟨n, m⟩ ht
    rw [isValidState2D_iff] at ht; dsimp at ht
    by_cases hm0 : m = 0
    · subst hm0
      by_cases hn1 : n = 1
      · subst hn1; rw [tsum_mul_transProbNBP_one_zero p P₁ P₂ P₃ hπ_sum hπ_zero, h5]
      · rw [tsum_mul_transProbNBP_zero_of_two_le p P₁ P₂ P₃ hπ_sum (by omega), h4 n (by omega)]
    · by_cases hm1 : m = 1
      · subst hm1
        by_cases hn2 : n = 2
        · subst hn2; rw [tsum_mul_transProbNBP_two_one p P₁ P₂ P₃ hπ_sum, h3]
        · rw [tsum_mul_transProbNBP_one_of_three_le p P₁ P₂ P₃ hπ_sum (by omega), h2 n (by omega)]
      · rw [tsum_mul_transProbNBP_of_two_le p P₁ P₂ P₃ π (by omega) ht, h1 n m (by omega) ht]
  · intro hbal
    refine ⟨hπ_zero, fun n m hm hmn ↦ ?_, fun n hn ↦ ?_, ?_, fun n hn ↦ ?_, ?_⟩
    · rw [hbal (n, m) (by rw [isValidState2D_iff]; exact hmn),
        tsum_mul_transProbNBP_of_two_le p P₁ P₂ P₃ π hm hmn]
    · rw [hbal (n, 1) (by rw [isValidState2D_iff]; dsimp; omega),
        tsum_mul_transProbNBP_one_of_three_le p P₁ P₂ P₃ hπ_sum hn]
    · rw [hbal (2, 1) (by rw [isValidState2D_iff]; decide),
        tsum_mul_transProbNBP_two_one p P₁ P₂ P₃ hπ_sum]
    · rw [hbal (n, 0) (by rw [isValidState2D_iff]; dsimp; omega),
        tsum_mul_transProbNBP_zero_of_two_le p P₁ P₂ P₃ hπ_sum hn]
    · rw [hbal (1, 0) (by rw [isValidState2D_iff]; decide),
        tsum_mul_transProbNBP_one_zero p P₁ P₂ P₃ hπ_sum hπ_zero]

private lemma not_mem_range_subtype_state2D {x : ℕ × ℕ}
    (hx : x ∉ Set.range (Subtype.val : State2D → ℕ × ℕ)) : ¬IsValidState2D x :=
  fun hv ↦ hx ⟨⟨x, hv⟩, rfl⟩

private def extendState2D (f : State2D → ℝ) (s : ℕ × ℕ) : ℝ :=
  if h : IsValidState2D s then f ⟨s, h⟩ else 0

private lemma extendState2D_of_valid (f : State2D → ℝ) {s : ℕ × ℕ} (hs : IsValidState2D s) :
    extendState2D f s = f ⟨s, hs⟩ :=
  dite_eq_left hs

private lemma extendState2D_of_not_valid (f : State2D → ℝ) {s : ℕ × ℕ} (hs : ¬IsValidState2D s) :
    extendState2D f s = 0 :=
  dite_eq_right hs

private lemma extendState2D_comp_val (f : State2D → ℝ) :
    extendState2D f ∘ (Subtype.val : State2D → ℕ × ℕ) = f := by
  ext ⟨s, hs⟩; exact extendState2D_of_valid f hs

private lemma extendState2D_of_le (f : State2D → ℝ) {n m : ℕ} (hnm : n ≤ m) :
    extendState2D f (n, m) = 0 :=
  extendState2D_of_not_valid f (by rw [isValidState2D_iff]; dsimp; omega)

private lemma tsum_mul_transProbNBP_extendState2D (p P₁ P₂ P₃ : ℝ) (f : State2D → ℝ)
    (t : ℕ × ℕ) :
    (∑' s : State2D, f s * transProbNBP p P₁ P₂ P₃ s.1 t) =
      ∑' s : ℕ × ℕ, extendState2D f s * transProbNBP p P₁ P₂ P₃ s t := by
  have hlhs : (∑' s : State2D, f s * transProbNBP p P₁ P₂ P₃ s.1 t) =
      ∑' s : State2D, extendState2D f s.1 * transProbNBP p P₁ P₂ P₃ s.1 t :=
    tsum_congr fun ⟨s, hs⟩ ↦ by rw [extendState2D_of_valid f hs]
  rw [hlhs]
  exact Subtype.val_injective.tsum_eq (f := fun s ↦ extendState2D f s * transProbNBP p P₁ P₂ P₃ s t)
    fun x hx ↦ by
      by_contra hnr
      exact hx (by
        dsimp only
        rw [extendState2D_of_not_valid f (not_mem_range_subtype_state2D hnr), zero_mul])

/-- Canonical `Kernel.Invariant` characterization: a finite measure `ν` on `State2D` is invariant
under `kernelNBP` if and only if its zero-extended real singleton masses satisfy the stationary
balance system `IsStationaryNBP`. -/
theorem invariant_kernelNBP_iff {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1) (hP₂₀ : 0 ≤ P₂) (hP₂₁ : P₂ ≤ 1)
    (hP₃₀ : 0 ≤ P₃) (hP₃₁ : P₃ ≤ 1) (ν : Measure State2D) [IsFiniteMeasure ν] :
    (kernelNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).Invariant ν ↔
      IsStationaryNBP p P₁ P₂ P₃
        (fun s ↦ if h : IsValidState2D s then ν.real {⟨s, h⟩} else 0) := by
  change (kernelNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).Invariant ν ↔
    IsStationaryNBP p P₁ P₂ P₃ (extendState2D fun s ↦ ν.real {s})
  have hsum_ν : Summable (fun s : State2D ↦ ν.real {s}) := by
    have h_tsum : (∑' s : State2D, ν {s}) = ν Set.univ := by
      simpa using Measure.tsum_indicator_apply_singleton ν Set.univ MeasurableSet.univ
    exact ENNReal.summable_toReal (h_tsum ▸ measure_ne_top ν Set.univ)
  have hπ_sum : Summable (extendState2D fun s : State2D ↦ ν.real {s}) := by
    rw [← Subtype.val_injective.summable_iff fun x hx ↦
      extendState2D_of_not_valid _ (not_mem_range_subtype_state2D hx), extendState2D_comp_val]
    exact hsum_ν
  rw [kernelNBP_def, invariant_innovationKernel_iff_tsum, isStationaryNBP_iff_markov_balance
    p P₁ P₂ P₃ hπ_sum (fun _ _ h ↦ extendState2D_of_le _ h)]
  simp_rw [innovationTransition_stepNBP_eq_transProbNBP]
  constructor
  · intro h t ht
    have h' := h ⟨t, ht⟩
    rw [tsum_mul_transProbNBP_extendState2D] at h'
    rw [extendState2D_of_valid _ ht]
    exact h'.symm
  · intro h ⟨t, ht⟩
    rw [tsum_mul_transProbNBP_extendState2D, ← h t ht, extendState2D_of_valid _ ht]

/-- Canonical path-space stationarity characterization: the one-sided shift on `ℕ → State2D`
preserves `markovChainLaw ν (kernelNBP ...)` if and only if `ν` is `kernelNBP`-invariant. -/
theorem measurePreserving_shift_markovChainLaw_kernelNBP_iff {p P₁ P₂ P₃ : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1)
    (hP₂₀ : 0 ≤ P₂) (hP₂₁ : P₂ ≤ 1) (hP₃₀ : 0 ≤ P₃) (hP₃₁ : P₃ ≤ 1)
    (ν : Measure State2D) [IsFiniteMeasure ν] :
    MeasurePreserving (shift State2D)
      (markovChainLaw ν (kernelNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁))
      (markovChainLaw ν (kernelNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)) ↔
      (kernelNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).Invariant ν :=
  Measure.measurePreserving_shift_markovChainLaw_iff ν
    (kernelNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)

/-! ### Explicit Stationary Distribution (Theorem 2, Equations (2)–(3), Appendix A) -/

/-- Stationary probability $\pi_{(2,1)} = p^2 (1 - P_1) P_2 (P_1 + (1 - P_1) P_2 P_3)$ of state
$(2, 1)$ in the bufferless preemptive relay AoI process $AoI_{NB}^P$. -/
def pi21NBP (p P₁ P₂ P₃ : ℝ) : ℝ :=
  p ^ 2 * (1 - P₁) * P₂ * (P₁ + (1 - P₁) * P₂ * P₃)

/-- Definitional unfolding of `pi21NBP`. -/
lemma pi21NBP_def (p P₁ P₂ P₃ : ℝ) :
    pi21NBP p P₁ P₂ P₃ = p ^ 2 * (1 - P₁) * P₂ * (P₁ + (1 - P₁) * P₂ * P₃) := by rfl

/-- Division-free finite-convolution formula for the column-one stationary probability
$\pi_{(k, 1)}$ of $AoI_{NB}^P$, valid unconditionally across all parameter regimes (including
$\delta = (1 - p P_1)(1 - P_3)$). -/
def piNBPColOne (p P₁ P₂ P₃ : ℝ) (k : ℕ) : ℝ :=
  pi21NBP p P₁ P₂ P₃ * ((1 - p * P₁) * (1 - P₃)) ^ (k - 2) +
    p * (1 - P₁) * P₂ * P₃ * (1 - delta p P₁ P₂) * delta p P₁ P₂ *
      ∑ j ∈ Finset.range (k - 2),
        ((1 - p * P₁) * (1 - P₃)) ^ j * (delta p P₁ P₂) ^ (k - 3 - j)

/-- Definitional unfolding of `piNBPColOne`. -/
lemma piNBPColOne_def (p P₁ P₂ P₃ : ℝ) (k : ℕ) :
    piNBPColOne p P₁ P₂ P₃ k =
      pi21NBP p P₁ P₂ P₃ * ((1 - p * P₁) * (1 - P₃)) ^ (k - 2) +
        p * (1 - P₁) * P₂ * P₃ * (1 - delta p P₁ P₂) * delta p P₁ P₂ *
          ∑ j ∈ Finset.range (k - 2),
            ((1 - p * P₁) * (1 - P₃)) ^ j * (delta p P₁ P₂) ^ (k - 3 - j) := by rfl

/-- Stationary state distribution $\pi_{(n,m)}$ of $AoI_{NB}^P$ on $\mathbb{N}^2$, defined without
division via `piNBPColOne`. -/
def piNBP (p P₁ P₂ P₃ : ℝ) (s : ℕ × ℕ) : ℝ :=
  if s.2 < s.1 then
    if s.2 = 0 then
      (1 - delta p P₁ P₂) * (delta p P₁ P₂) ^ (s.1 - 1) -
        p * (1 - P₁) * P₂ * ((1 - P₃) * delta p P₁ P₂) ^ (s.1 - 1)
    else
      piNBPColOne p P₁ P₂ P₃ (s.1 - s.2 + 1) * (delta₁ p P₁ P₂ P₃) ^ (s.2 - 1)
  else 0

/-- Definitional unfolding of `piNBP`. -/
lemma piNBP_def (p P₁ P₂ P₃ : ℝ) (s : ℕ × ℕ) :
    piNBP p P₁ P₂ P₃ s =
      if s.2 < s.1 then
        if s.2 = 0 then
          (1 - delta p P₁ P₂) * (delta p P₁ P₂) ^ (s.1 - 1) -
            p * (1 - P₁) * P₂ * ((1 - P₃) * delta p P₁ P₂) ^ (s.1 - 1)
        else
          piNBPColOne p P₁ P₂ P₃ (s.1 - s.2 + 1) * (delta₁ p P₁ P₂ P₃) ^ (s.2 - 1)
      else 0 := by rfl

/-- Closed-form expression for the empty-relay stationary probability $\pi_{(n,0)}$ ($n \ge 1$). -/
theorem piNBP_zero (p P₁ P₂ P₃ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    piNBP p P₁ P₂ P₃ (n, 0) =
      (1 - delta p P₁ P₂) * (delta p P₁ P₂) ^ (n - 1) -
        p * (1 - P₁) * P₂ * ((1 - P₃) * delta p P₁ P₂) ^ (n - 1) := by
  simp [piNBP_def, show 0 < n by omega]

/-- `piNBP` vanishes on invalid states `(n, m)` with `n ≤ m`. -/
theorem piNBP_of_le (p P₁ P₂ P₃ : ℝ) {n m : ℕ} (hnm : n ≤ m) :
    piNBP p P₁ P₂ P₃ (n, m) = 0 := by
  simp [piNBP_def, Nat.not_lt.mpr hnm]

/-- Evaluation $\pi_{(1,0)} = p P_1$. -/
theorem piNBP_one_zero (p P₁ P₂ P₃ : ℝ) : piNBP p P₁ P₂ P₃ (1, 0) = p * P₁ := by
  rw [piNBP_zero p P₁ P₂ P₃ le_rfl]; simp only [Nat.sub_self, pow_zero, mul_one, delta_def]; ring

/-- Diagonal-factorization formula $\pi_{(n,m)} = \mathrm{piNBPColOne}(n - m + 1) \, \delta_1^{m-1}$
for $1 \le m < n$. -/
theorem piNBP_eq_colOne_mul_pow (p P₁ P₂ P₃ : ℝ) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    piNBP p P₁ P₂ P₃ (n, m) =
      piNBPColOne p P₁ P₂ P₃ (n - m + 1) * (delta₁ p P₁ P₂ P₃) ^ (m - 1) := by
  simp [piNBP_def, hmn, show m ≠ 0 by omega]

/-- Evaluation $\pi_{(n,1)} = \mathrm{piNBPColOne}(n)$ for $n \ge 2$. -/
theorem piNBP_one (p P₁ P₂ P₃ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    piNBP p P₁ P₂ P₃ (n, 1) = piNBPColOne p P₁ P₂ P₃ n := by
  rw [piNBP_eq_colOne_mul_pow p P₁ P₂ P₃ le_rfl (by omega : 1 < n)]
  simp [show n - 1 + 1 = n by omega]

/-- Evaluation $\pi_{(2,1)} = p^2 (1 - P_1) P_2 (P_1 + (1 - P_1) P_2 P_3)$. -/
theorem piNBP_two_one (p P₁ P₂ P₃ : ℝ) : piNBP p P₁ P₂ P₃ (2, 1) = pi21NBP p P₁ P₂ P₃ := by
  rw [piNBP_one p P₁ P₂ P₃ le_rfl, piNBPColOne_def]; simp

/-- Geometric decay along diagonals: $\pi_{(n,m)} = \pi_{(n-m+1, 1)} \delta_1^{m-1}$ for
$1 \le m < n$. -/
theorem piNBP_eq_mul_delta₁_pow (p P₁ P₂ P₃ : ℝ) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    piNBP p P₁ P₂ P₃ (n, m) =
      piNBP p P₁ P₂ P₃ (n - m + 1, 1) * (delta₁ p P₁ P₂ P₃) ^ (m - 1) := by
  rw [piNBP_eq_colOne_mul_pow p P₁ P₂ P₃ hm hmn, piNBP_one p P₁ P₂ P₃ (by omega : 2 ≤ n - m + 1)]

/-- Single-step diagonal recurrence $\pi_{(n,m)} = \pi_{(n-1,m-1)} \delta_1$ for $2 \le m < n$. -/
theorem piNBP_succ_eq_mul_delta₁ (p P₁ P₂ P₃ : ℝ) {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    piNBP p P₁ P₂ P₃ (n, m) = piNBP p P₁ P₂ P₃ (n - 1, m - 1) * delta₁ p P₁ P₂ P₃ := by
  rw [piNBP_eq_colOne_mul_pow p P₁ P₂ P₃ (by omega) hmn,
    piNBP_eq_colOne_mul_pow p P₁ P₂ P₃ (by omega) (by omega : m - 1 < n - 1),
    show n - 1 - (m - 1) + 1 = n - m + 1 by omega]
  have hpow : (delta₁ p P₁ P₂ P₃) ^ (m - 1) =
      (delta₁ p P₁ P₂ P₃) ^ (m - 1 - 1) * delta₁ p P₁ P₂ P₃ := by
    rw [← pow_succ, show m - 1 - 1 + 1 = m - 1 by omega]
  rw [hpow]; ring

/-- Linear first-column recurrence $\pi_{(k+3, 1)} = \pi_{(k+2, 1)} (1 - p P_1)(1 - P_3) +
p (1 - P_1) P_2 (1 - \delta) P_3 \delta^{k+1}$ for `piNBPColOne`. -/
theorem piNBPColOne_succ (p P₁ P₂ P₃ : ℝ) (k : ℕ) :
    piNBPColOne p P₁ P₂ P₃ (k + 3) =
      piNBPColOne p P₁ P₂ P₃ (k + 2) * ((1 - p * P₁) * (1 - P₃)) +
        p * (1 - P₁) * P₂ * (1 - delta p P₁ P₂) * P₃ * (delta p P₁ P₂) ^ (k + 1) := by
  rw [piNBPColOne_def p P₁ P₂ P₃ (k + 3), piNBPColOne_def p P₁ P₂ P₃ (k + 2),
    show k + 3 - 2 = k + 1 by omega, show k + 2 - 2 = k by omega,
    show k + 3 - 3 = k by omega, show k + 2 - 3 = k - 1 by omega, Finset.sum_range_succ']
  simp only [Nat.sub_zero, pow_zero, one_mul]
  have hsum :
      (∑ i ∈ Finset.range k,
          ((1 - p * P₁) * (1 - P₃)) ^ (i + 1) * (delta p P₁ P₂) ^ (k - (i + 1))) =
        ((1 - p * P₁) * (1 - P₃)) *
          ∑ i ∈ Finset.range k, ((1 - p * P₁) * (1 - P₃)) ^ i * (delta p P₁ P₂) ^ (k - 1 - i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show k - (i + 1) = k - 1 - i by omega, pow_succ]; ring
  rw [hsum, pow_succ ((1 - p * P₁) * (1 - P₃)) k, pow_succ (delta p P₁ P₂) k]; ring

/-- Strict positivity of `piNBPColOne` on $(0, 1)^4$. -/
theorem piNBPColOne_pos {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) (k : ℕ) :
    0 < piNBPColOne p P₁ P₂ P₃ k := by
  rw [piNBPColOne_def]
  have hpi21 : 0 < pi21NBP p P₁ P₂ P₃ := by
    rw [pi21NBP_def]
    exact mul_pos (mul_pos (mul_pos (pow_pos hp₀ 2) (sub_pos.mpr hP₁₁)) hP₂₀)
      (add_pos hP₁₀ (mul_pos (mul_pos (sub_pos.mpr hP₁₁) hP₂₀) hP₃₀))
  have hq : 0 < (1 - p * P₁) * (1 - P₃) := one_sub_p_mul_one_sub_pos hp₀ hp₁ hP₁₁ hP₃₁
  have hδ : 0 < delta p P₁ P₂ := delta_pos hp₀ hp₁ hP₁₁ hP₂₁
  have h1δ : 0 < 1 - delta p P₁ P₂ := one_sub_delta_pos hp₀ hP₁₀ hP₁₁ hP₂₀
  have hcoeff : 0 ≤ p * (1 - P₁) * P₂ * P₃ * (1 - delta p P₁ P₂) * delta p P₁ P₂ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp₀.le (sub_nonneg.mpr hP₁₁.le))
      hP₂₀.le) hP₃₀.le) h1δ.le) hδ.le
  exact add_pos_of_pos_of_nonneg (mul_pos hpi21 (pow_pos hq _))
    (mul_nonneg hcoeff (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (pow_nonneg hq.le _) (pow_nonneg hδ.le _)))

/-- Unconditional strict positivity: every valid state $s \in S_1$ has strictly positive stationary
probability $\pi_{(n,m)} > 0$ for all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem piNBP_pos {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    {s : ℕ × ℕ} (hs : IsValidState2D s) : 0 < piNBP p P₁ P₂ P₃ s := by
  rcases s with ⟨n, m⟩; rw [isValidState2D_iff] at hs; dsimp at hs
  by_cases hm0 : m = 0
  · subst hm0; rw [piNBP_zero p P₁ P₂ P₃ (by omega : 1 ≤ n)]
    have hsplit : (1 - delta p P₁ P₂) * (delta p P₁ P₂) ^ (n - 1) -
        p * (1 - P₁) * P₂ * ((1 - P₃) * delta p P₁ P₂) ^ (n - 1) =
        (p * P₁ + p * (1 - P₁) * P₂ * (1 - (1 - P₃) ^ (n - 1))) * (delta p P₁ P₂) ^ (n - 1) := by
      rw [mul_pow, delta_def]; ring
    rw [hsplit]
    have hpow_le : (1 - P₃) ^ (n - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    exact mul_pos (add_pos_of_pos_of_nonneg (mul_pos hp₀ hP₁₀)
      (mul_nonneg (mul_nonneg (mul_nonneg hp₀.le (by linarith)) hP₂₀.le) (by linarith)))
      (pow_pos (delta_pos hp₀ hp₁ hP₁₁ hP₂₁) (n - 1))
  · rw [piNBP_eq_colOne_mul_pow p P₁ P₂ P₃ (by omega : 1 ≤ m) hs]
    exact mul_pos (piNBPColOne_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ _)
      (pow_pos (delta₁_pos hp₀ hp₁ hP₁₁ hP₂₁ hP₃₁) (m - 1))

/-- Nonnegativity of `piNBP p P₁ P₂ P₃ s` on $\mathbb{N}^2$ for $(p, P_1, P_2, P_3) \in (0, 1)^4$.
-/
theorem piNBP_nonneg {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (s : ℕ × ℕ) : 0 ≤ piNBP p P₁ P₂ P₃ s := by
  rcases s with ⟨n, m⟩
  by_cases hmn : m < n
  · exact (piNBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
      (by rw [isValidState2D_iff]; exact hmn)).le
  · rw [piNBP_of_le p P₁ P₂ P₃ (Nat.le_of_not_lt hmn)]

/-- First-column summation identity $\sum_{k=0}^{\infty} \mathrm{piNBPColOne}(k + 2) =
p (1 - P_1) P_2$, proved unconditionally on $(0, 1)^4$ by dominating `piNBPColOne` with an
arithmetico-geometric series and summing `piNBPColOne_succ`. -/
theorem hasSum_piNBPColOne {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    HasSum (fun k : ℕ ↦ piNBPColOne p P₁ P₂ P₃ (k + 2)) (p * (1 - P₁) * P₂) := by
  set q := (1 - p * P₁) * (1 - P₃); set δ := delta p P₁ P₂
  have hq_pos : 0 < q := one_sub_p_mul_one_sub_pos hp₀ hp₁ hP₁₁ hP₃₁
  have hδ_pos : 0 < δ := delta_pos hp₀ hp₁ hP₁₁ hP₂₁
  have h1δ_pos : 0 < 1 - δ := one_sub_delta_pos hp₀ hP₁₀ hP₁₁ hP₂₀
  let r := max q δ
  have hr_pos : 0 < r := lt_of_lt_of_le hq_pos (le_max_left q δ)
  have hr_abs : |r| < 1 := by
    rw [abs_of_pos hr_pos]
    exact max_lt (one_sub_p_mul_one_sub_lt_one hp₀ hP₁₀ hP₃₀ hP₃₁)
      (delta_lt_one hp₀ hP₁₀ hP₁₁ hP₂₀)
  let M := pi21NBP p P₁ P₂ P₃ + p * (1 - P₁) * P₂ * P₃ * (1 - δ)
  have hsumm : Summable (fun k : ℕ ↦ piNBPColOne p P₁ P₂ P₃ (k + 2)) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ (piNBPColOne_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (k + 2)).le) (fun k ↦ ?_)
      ((hasSum_succ_mul_pow hr_abs).summable.mul_left M)
    rw [piNBPColOne_def, show k + 2 - 2 = k by omega, show k + 2 - 3 = k - 1 by omega]
    have hpi21_nn : 0 ≤ pi21NBP p P₁ P₂ P₃ := by rw [pi21NBP_def]; positivity
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have h1 : pi21NBP p P₁ P₂ P₃ * q ^ k ≤ pi21NBP p P₁ P₂ P₃ * (((k + 1 : ℕ) : ℝ) * r ^ k) :=
      mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hq_pos.le (le_max_left q δ) k).trans
        (le_mul_of_one_le_left (pow_nonneg hr_pos.le k) hk1)) hpi21_nn
    have hsum_le : δ * (∑ j ∈ Finset.range k, q ^ j * δ ^ (k - 1 - j)) ≤
        ((k + 1 : ℕ) : ℝ) * r ^ k := by
      rw [Finset.mul_sum]
      calc (∑ j ∈ Finset.range k, δ * (q ^ j * δ ^ (k - 1 - j)))
          ≤ ∑ _j ∈ Finset.range k, r ^ k := Finset.sum_le_sum fun j hj ↦ by
            have hjk := Finset.mem_range.mp hj
            have hprod := mul_le_mul (pow_le_pow_left₀ hq_pos.le (le_max_left q δ) j)
              (pow_le_pow_left₀ hδ_pos.le (le_max_right q δ) (k - 1 - j))
              (pow_nonneg hδ_pos.le _) (pow_nonneg hr_pos.le _)
            calc δ * (q ^ j * δ ^ (k - 1 - j))
                ≤ r * (r ^ j * r ^ (k - 1 - j)) := mul_le_mul (le_max_right q δ) hprod
                  (mul_nonneg (pow_nonneg hq_pos.le _) (pow_nonneg hδ_pos.le _)) hr_pos.le
              _ = r ^ (1 + j + (k - 1 - j)) := by rw [pow_add, pow_add, pow_one]; ring
              _ = r ^ k := by congr 1; omega
        _ = (k : ℝ) * r ^ k := by simp
        _ ≤ ((k + 1 : ℕ) : ℝ) * r ^ k :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (pow_nonneg hr_pos.le k)
    have hC_nn : 0 ≤ p * (1 - P₁) * P₂ * P₃ * (1 - δ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp₀.le (sub_nonneg.mpr hP₁₁.le)) hP₂₀.le)
        hP₃₀.le) h1δ_pos.le
    have h2 : p * (1 - P₁) * P₂ * P₃ * (1 - δ) * δ *
        (∑ j ∈ Finset.range k, q ^ j * δ ^ (k - 1 - j)) ≤
        (p * (1 - P₁) * P₂ * P₃ * (1 - δ)) * (((k + 1 : ℕ) : ℝ) * r ^ k) := by
      rw [mul_assoc (p * (1 - P₁) * P₂ * P₃ * (1 - δ)) δ]
      exact mul_le_mul_of_nonneg_left hsum_le hC_nn
    dsimp [M]; linarith
  set S := ∑' k : ℕ, piNBPColOne p P₁ P₂ P₃ (k + 2)
  have hrec_sum : HasSum (fun k : ℕ ↦ piNBPColOne p P₁ P₂ P₃ (k + 3))
      (S * q + p * (1 - P₁) * P₂ * (1 - δ) * P₃ * δ * (1 / (1 - δ))) := by
    refine (hsumm.hasSum.mul_right q |>.add
      ((hasSum_pow_of_abs_lt_one (abs_delta_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁)).mul_left
        (p * (1 - P₁) * P₂ * (1 - δ) * P₃ * δ))).congr_fun fun k ↦ ?_
    rw [piNBPColOne_succ p P₁ P₂ P₃ k, pow_succ' δ k]; ring
  have hshift := hsumm.tsum_eq_zero_add
  have hf0 : piNBPColOne p P₁ P₂ P₃ (0 + 2) = pi21NBP p P₁ P₂ P₃ := by rw [piNBPColOne_def]; simp
  have htail : (∑' k : ℕ, piNBPColOne p P₁ P₂ P₃ (k + 1 + 2)) =
      S * q + p * (1 - P₁) * P₂ * P₃ * δ := by
    have h1δ_ne : 1 - δ ≠ 0 := ne_of_gt h1δ_pos
    have hEq : (∑' k : ℕ, piNBPColOne p P₁ P₂ P₃ (k + 1 + 2)) =
        S * q + p * (1 - P₁) * P₂ * (1 - δ) * P₃ * δ * (1 / (1 - δ)) := by
      simpa only [Nat.add_assoc] using hrec_sum.tsum_eq
    rw [hEq]; congr 1; field_simp
  rw [hf0, htail] at hshift
  have hpoly : pi21NBP p P₁ P₂ P₃ + p * (1 - P₁) * P₂ * P₃ * δ = p * (1 - P₁) * P₂ * (1 - q) := by
    dsimp [q, δ]; rw [pi21NBP_def, delta_def]; ring
  have h1q_pos : 0 < 1 - q := one_sub_one_sub_p_mul_one_sub_pos hp₀ hP₁₀ hP₃₀ hP₃₁
  have hS_eq : S = p * (1 - P₁) * P₂ := by
    rcases mul_eq_zero.mp (show (S - p * (1 - P₁) * P₂) * (1 - q) = 0 by linarith) with h0 | h0 <;>
      linarith
  exact hS_eq ▸ hsumm.hasSum

/-- Unconditional column summation identity (`HasSum` form):
$\sum_{k=0}^{\infty} \pi_{(k+n, n-1)} = p(1 - P_1)P_2 \delta_1^{n-2}$ for all $n \ge 2$ and
$(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem hasSum_piNBP_col {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    {n : ℕ} (hn : 2 ≤ n) :
    HasSum (fun k : ℕ ↦ piNBP p P₁ P₂ P₃ (k + n, n - 1))
      (p * (1 - P₁) * P₂ * (delta₁ p P₁ P₂ P₃) ^ (n - 2)) := by
  refine ((hasSum_piNBPColOne hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).mul_right
    ((delta₁ p P₁ P₂ P₃) ^ (n - 2))).congr_fun fun k ↦ ?_
  rw [piNBP_eq_colOne_mul_pow p P₁ P₂ P₃ (by omega) (by omega : n - 1 < k + n),
    show k + n - (n - 1) + 1 = k + 2 by omega, show n - 1 - 1 = n - 2 by omega]

/-- Infinite-series `tsum` evaluation of the column sum $\sum_{k=0}^{\infty} \pi_{(k+n, n-1)}$
for $n \ge 2$. -/
theorem tsum_piNBP_col {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    {n : ℕ} (hn : 2 ≤ n) :
    (∑' k : ℕ, piNBP p P₁ P₂ P₃ (k + n, n - 1)) =
      p * (1 - P₁) * P₂ * (delta₁ p P₁ P₂ P₃) ^ (n - 2) :=
  (hasSum_piNBP_col hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hn).tsum_eq

/-- Unconditional total probability identity
$\sum_{n=1}^{\infty} \pi_{(n,0)} + \sum_{m=1}^{\infty} \sum_{n=m+1}^{\infty} \pi_{(n,m)} = 1$. -/
theorem total_sum_piNBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∑' n : ℕ, piNBP p P₁ P₂ P₃ (n + 1, 0)) +
      (∑' m : ℕ, ∑' k : ℕ, piNBP p P₁ P₂ P₃ (k + m + 2, m + 1)) = 1 := by
  have hd := (hasSum_pow_of_abs_lt_one
    (abs_delta_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁)).mul_left (1 - delta p P₁ P₂)
  have hd1 := (hasSum_pow_of_abs_lt_one
    (abs_delta₁_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)).mul_left (p * (1 - P₁) * P₂)
  have hcol0 : HasSum (fun n : ℕ ↦ piNBP p P₁ P₂ P₃ (n + 1, 0))
      ((1 - delta p P₁ P₂) * (1 / (1 - delta p P₁ P₂)) -
        p * (1 - P₁) * P₂ * (1 / (1 - delta₁ p P₁ P₂ P₃))) :=
    (hd.sub hd1).congr_fun fun n ↦ by
      rw [piNBP_zero p P₁ P₂ P₃ (by omega : 1 ≤ n + 1), Nat.add_sub_cancel, delta₁_def]
  have hcols : (∑' m : ℕ, ∑' k : ℕ, piNBP p P₁ P₂ P₃ (k + m + 2, m + 1)) =
      p * (1 - P₁) * P₂ * (1 / (1 - delta₁ p P₁ P₂ P₃)) := by
    rw [show (fun m : ℕ ↦ ∑' k : ℕ, piNBP p P₁ P₂ P₃ (k + m + 2, m + 1)) =
      fun m : ℕ ↦ p * (1 - P₁) * P₂ * (delta₁ p P₁ P₂ P₃) ^ m from funext fun m ↦ by
        rw [show (∑' k : ℕ, piNBP p P₁ P₂ P₃ (k + m + 2, m + 1)) =
          ∑' k : ℕ, piNBP p P₁ P₂ P₃ (k + (m + 2), (m + 2) - 1) from
            tsum_congr fun k ↦ by rw [Nat.add_assoc]; rfl,
          tsum_piNBP_col hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (by omega), Nat.add_sub_cancel],
      hd1.tsum_eq]
  have h1_delta : 1 - delta p P₁ P₂ ≠ 0 := ne_of_gt (one_sub_delta_pos hp₀ hP₁₀ hP₁₁ hP₂₀)
  rw [hcol0.tsum_eq, hcols]; field_simp; ring

/-- `piNBP p P₁ P₂ P₃` is summable on $\mathbb{N}^2$ for all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem summable_piNBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    Summable (piNBP p P₁ P₂ P₃) := by
  have hnonneg := piNBP_nonneg hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  have hrow : ∀ m : ℕ, Summable (fun n : ℕ ↦ piNBP p P₁ P₂ P₃ (n, m)) := fun m ↦ by
    rcases m with _ | m
    · rw [← summable_nat_add_iff 1]
      have hd := (hasSum_pow_of_abs_lt_one
        (abs_delta_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁)).mul_left (1 - delta p P₁ P₂)
      have hd1 := (hasSum_pow_of_abs_lt_one
        (abs_delta₁_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)).mul_left (p * (1 - P₁) * P₂)
      exact (hd.sub hd1).summable.congr fun n ↦ by
        rw [piNBP_zero p P₁ P₂ P₃ (by omega : 1 ≤ n + 1), Nat.add_sub_cancel, delta₁_def]
    · rw [← summable_nat_add_iff (m + 2)]
      exact (hasSum_piNBP_col hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (by omega)).summable
  rw [← (Equiv.prodComm ℕ ℕ).summable_iff]
  change Summable (fun s : ℕ × ℕ ↦ piNBP p P₁ P₂ P₃ (s.2, s.1))
  rw [summable_prod_of_nonneg (fun s ↦ hnonneg (s.2, s.1))]
  refine ⟨hrow, ?_⟩
  rw [← summable_nat_add_iff 1]
  refine ((hasSum_pow_of_abs_lt_one (abs_delta₁_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁
    hP₃₀ hP₃₁)).mul_left (p * (1 - P₁) * P₂)).summable.congr fun m ↦ ?_
  rw [← (hrow (m + 1)).sum_add_tsum_nat_add (m + 2),
    Finset.sum_eq_zero (fun i hi ↦ piNBP_of_le p P₁ P₂ P₃ (by
      have := Finset.mem_range.mp hi; omega)),
    zero_add]
  have hEq :=
    (hasSum_piNBP_col hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (by omega : 2 ≤ m + 2)).tsum_eq
  simp only [Nat.add_sub_cancel] at hEq; exact hEq.symm

/-- Global `HasSum` normalization of `piNBP` over $\mathbb{N}^2$. -/
theorem hasSum_piNBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    HasSum (piNBP p P₁ P₂ P₃) 1 := by
  have hs := summable_piNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  have htot := tsum_stateSpace2D_eq hs (fun _ _ h ↦ piNBP_of_le p P₁ P₂ P₃ h)
  rw [total_sum_piNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁] at htot
  exact htot ▸ hs.hasSum

/-- Normalization `HasSum` of `piNBP` restricted to the canonical state space `State2D`. -/
theorem hasSum_piNBP_state2D {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    HasSum (fun s : State2D ↦ piNBP p P₁ P₂ P₃ s.1) 1 := by
  change HasSum (piNBP p P₁ P₂ P₃ ∘ (Subtype.val : State2D → ℕ × ℕ)) 1
  rw [Subtype.val_injective.hasSum_iff fun ⟨n, m⟩ hx ↦ by
    have hnv := not_mem_range_subtype_state2D hx; rw [isValidState2D_iff] at hnv
    exact piNBP_of_le p P₁ P₂ P₃ (Nat.le_of_not_lt hnv)]
  exact hasSum_piNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁

private lemma piNBPColOne_eq_balance_sum (p P₁ P₂ P₃ : ℝ) (m : ℕ) :
    piNBPColOne p P₁ P₂ P₃ (m + 2) =
      p * (1 - P₁) * P₂ * (1 - delta p P₁ P₂) * (delta p P₁ P₂) ^ m -
        (p * (1 - P₁) * P₂) ^ 2 * (1 - P₃) * (delta₁ p P₁ P₂ P₃) ^ m +
        p * (1 - P₁) * P₂ * (1 - P₃) *
          ∑ j ∈ Finset.Ico 1 (m + 1),
            piNBPColOne p P₁ P₂ P₃ (m + 2 - j) * (delta₁ p P₁ P₂ P₃) ^ (j - 1) := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero, pow_zero,
      mul_one, piNBPColOne_def, Nat.sub_self, Finset.range_zero, pi21NBP_def, delta_def]
    ring
  | succ k ih =>
    have hsplit : (∑ j ∈ Finset.Ico 1 (k + 2),
        piNBPColOne p P₁ P₂ P₃ (k + 3 - j) * (delta₁ p P₁ P₂ P₃) ^ (j - 1)) =
        piNBPColOne p P₁ P₂ P₃ (k + 2) + delta₁ p P₁ P₂ P₃ *
          ∑ i ∈ Finset.Ico 1 (k + 1),
            piNBPColOne p P₁ P₂ P₃ (k + 2 - i) * (delta₁ p P₁ P₂ P₃) ^ (i - 1) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 2),
        show k + 3 - 1 = k + 2 by omega, Nat.sub_self, pow_zero, mul_one]
      congr 1
      have hbij : (∑ j ∈ Finset.Ico 2 (k + 2),
          piNBPColOne p P₁ P₂ P₃ (k + 3 - j) * (delta₁ p P₁ P₂ P₃) ^ (j - 1)) =
          ∑ i ∈ Finset.Ico 1 (k + 1),
            piNBPColOne p P₁ P₂ P₃ (k + 3 - (i + 1)) * (delta₁ p P₁ P₂ P₃) ^ i :=
        Finset.sum_bij (fun j _ ↦ j - 1)
          (fun j hj ↦ by
            have := Finset.mem_Ico.mp hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          (fun j₁ hj₁ j₂ hj₂ hE ↦ by
            have := Finset.mem_Ico.mp hj₁; have := Finset.mem_Ico.mp hj₂; omega)
          (fun i hi ↦ by
            have := Finset.mem_Ico.mp hi
            exact ⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun j hj ↦ by
            have := Finset.mem_Ico.mp hj; rw [show j - 1 + 1 = j by omega])
      rw [hbij, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hpow : (delta₁ p P₁ P₂ P₃) ^ i =
          (delta₁ p P₁ P₂ P₃) ^ (i - 1) * delta₁ p P₁ P₂ P₃ := by
        rw [← pow_succ, Nat.sub_add_cancel hi1]
      rw [show k + 3 - (i + 1) = k + 2 - i by omega, hpow]; ring
    have hsum_ih : p * (1 - P₁) * P₂ * (1 - P₃) *
        (∑ i ∈ Finset.Ico 1 (k + 1),
          piNBPColOne p P₁ P₂ P₃ (k + 2 - i) * (delta₁ p P₁ P₂ P₃) ^ (i - 1)) =
        piNBPColOne p P₁ P₂ P₃ (k + 2) -
          p * (1 - P₁) * P₂ * (1 - delta p P₁ P₂) * (delta p P₁ P₂) ^ k +
          (p * (1 - P₁) * P₂) ^ 2 * (1 - P₃) * (delta₁ p P₁ P₂ P₃) ^ k := by linarith [ih]
    have hrhs : p * (1 - P₁) * P₂ * (1 - P₃) *
        (∑ j ∈ Finset.Ico 1 (k + 2),
          piNBPColOne p P₁ P₂ P₃ (k + 3 - j) * (delta₁ p P₁ P₂ P₃) ^ (j - 1)) =
        p * (1 - P₁) * P₂ * (1 - P₃) * piNBPColOne p P₁ P₂ P₃ (k + 2) +
          delta₁ p P₁ P₂ P₃ * (piNBPColOne p P₁ P₂ P₃ (k + 2) -
            p * (1 - P₁) * P₂ * (1 - delta p P₁ P₂) * (delta p P₁ P₂) ^ k +
            (p * (1 - P₁) * P₂) ^ 2 * (1 - P₃) * (delta₁ p P₁ P₂ P₃) ^ k) := by
      rw [hsplit]; linear_combination delta₁ p P₁ P₂ P₃ * hsum_ih
    change piNBPColOne p P₁ P₂ P₃ (k + 3) =
      p * (1 - P₁) * P₂ * (1 - delta p P₁ P₂) * (delta p P₁ P₂) ^ (k + 1) -
        (p * (1 - P₁) * P₂) ^ 2 * (1 - P₃) * (delta₁ p P₁ P₂ P₃) ^ (k + 1) +
        p * (1 - P₁) * P₂ * (1 - P₃) *
          ∑ j ∈ Finset.Ico 1 (k + 2),
            piNBPColOne p P₁ P₂ P₃ (k + 3 - j) * (delta₁ p P₁ P₂ P₃) ^ (j - 1)
    rw [hrhs, piNBPColOne_succ p P₁ P₂ P₃ k, pow_succ (delta p P₁ P₂) k,
      pow_succ (delta₁ p P₁ P₂ P₃) k, delta₁_def, delta_def]; ring

/-- Unconditional stationarity: `piNBP p P₁ P₂ P₃` satisfies the stationary balance system
`IsStationaryNBP p P₁ P₂ P₃` for all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem isStationaryNBP_piNBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    IsStationaryNBP p P₁ P₂ P₃ (piNBP p P₁ P₂ P₃) := by
  rw [isStationaryNBP_def]
  refine ⟨fun _ _ hnm ↦ piNBP_of_le p P₁ P₂ P₃ hnm,
    fun n m hm hmn ↦ by rw [piNBP_succ_eq_mul_delta₁ p P₁ P₂ P₃ hm hmn, delta₁_eq],
    ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [piNBP_one p P₁ P₂ P₃ (by omega), piNBP_zero p P₁ P₂ P₃ (by omega), tsum_mul_right,
      tsum_piNBP_col hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (by omega : 2 ≤ m + 3),
      show m + 3 - 1 - 1 = m + 1 by omega, show m + 3 - 2 = m + 1 by omega,
      show m + 3 - 1 = m + 2 by omega, ← delta₁_def]
    have hsum_eq : (∑ j ∈ Finset.Ico 1 (m + 2),
        piNBP p P₁ P₂ P₃ (m + 2, j) * (p * (1 - P₁) * P₂ * (1 - P₃))) =
        p * (1 - P₁) * P₂ * (1 - P₃) * ∑ j ∈ Finset.Ico 1 (m + 2),
          piNBPColOne p P₁ P₂ P₃ (m + 3 - j) * (delta₁ p P₁ P₂ P₃) ^ (j - 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_Ico.mp hj
      rw [piNBP_eq_colOne_mul_pow p P₁ P₂ P₃ hj'.1 hj'.2, show m + 2 - j + 1 = m + 3 - j by omega]
      ring
    rw [hsum_eq]
    have hbal := piNBPColOne_eq_balance_sum p P₁ P₂ P₃ (m + 1)
    rw [show m + 1 + 2 = m + 3 by omega] at hbal; linarith
  · rw [piNBP_two_one, piNBP_one_zero, tsum_mul_right,
      tsum_piNBP_col hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (by decide : 2 ≤ 2),
      Nat.sub_self, pow_zero, mul_one, pi21NBP_def]; ring
  · intro n hn
    rw [piNBP_zero p P₁ P₂ P₃ (by omega), piNBP_zero p P₁ P₂ P₃ (by omega : 1 ≤ n - 1),
      tsum_mul_right, tsum_piNBP_col hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hn,
      show n - 1 - 1 = n - 2 by omega]
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ (delta p P₁ P₂),
      pow_succ ((1 - P₃) * delta p P₁ P₂)]
    rw [delta₁_def, delta_def]; ring
  · rw [piNBP_one_zero, total_sum_piNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁, one_mul]

/-- Unconditional uniqueness of the stationary state distribution: for all
$(p, P_1, P_2, P_3) \in (0, 1)^4$, any $\pi : \mathbb{N}^2 \to \mathbb{R}$ satisfying
`IsStationaryNBP p P₁ P₂ P₃ π` and the normalization condition equals `piNBP p P₁ P₂ P₃`. -/
theorem eq_piNBP_of_isStationaryNBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃)
    (hP₃₁ : P₃ < 1) {π : ℕ × ℕ → ℝ} (hstat : IsStationaryNBP p P₁ P₂ P₃ π)
    (htot : (∑' n : ℕ, π (n + 1, 0)) + (∑' m : ℕ, ∑' k : ℕ, π (k + m + 2, m + 1)) = 1) :
    π = piNBP p P₁ P₂ P₃ := by
  rcases (isStationaryNBP_def p P₁ P₂ P₃ π).mp hstat with ⟨hzero, h1, h2, h3, h4, h5⟩
  rcases (isStationaryNBP_def p P₁ P₂ P₃ (piNBP p P₁ P₂ P₃)).mp
    (isStationaryNBP_piNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁) with ⟨_, _, h2_pi, _, _, _⟩
  have hdiag : ∀ m ≥ 1, ∀ n > m, π (n, m) = π (n - m + 1, 1) * (delta₁ p P₁ P₂ P₃) ^ (m - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro n hn; simp [show n - 1 + 1 = n by omega]
    | succ k hk ih =>
      intro n hn
      rw [h1 n (k + 1) (by omega) hn, ← delta₁_eq, Nat.add_sub_cancel, ih (n - 1) (by omega),
        show n - 1 - k + 1 = n - (k + 1) + 1 by omega,
        show (delta₁ p P₁ P₂ P₃) ^ k = (delta₁ p P₁ P₂ P₃) ^ (k - 1) * delta₁ p P₁ P₂ P₃ by
          rw [← pow_succ, Nat.sub_add_cancel hk]]; ring
  have hpi10 : π (1, 0) = p * P₁ := by rw [h5, htot, one_mul]
  let S : ℝ := ∑' k : ℕ, π (k + 2, 1)
  have hcol_S : ∀ n ≥ 2, (∑' k : ℕ, π (k + n, n - 1)) = S * (delta₁ p P₁ P₂ P₃) ^ (n - 2) := by
    intro n hn
    rw [show (fun k : ℕ ↦ π (k + n, n - 1)) =
      fun k ↦ π (k + 2, 1) * (delta₁ p P₁ P₂ P₃) ^ (n - 2) from funext fun k ↦ by
        rw [hdiag (n - 1) (by omega) (k + n) (by omega),
          show k + n - (n - 1) + 1 = k + 2 by omega, show n - 1 - 1 = n - 2 by omega],
      tsum_mul_right]
  have hpi_n0 : ∀ n : ℕ,
      π (n + 1, 0) = (p * P₁ + S) * (delta p P₁ P₂) ^ n - S * (delta₁ p P₁ P₂ P₃) ^ n := by
    intro n; induction n with
    | zero => simp [hpi10]
    | succ k ih =>
      rw [h4 (k + 2) (by omega), tsum_mul_right, hcol_S (k + 2) (by omega), Nat.add_sub_cancel]
      change π (k + 1, 0) * ((1 - p) + p * (1 - P₁) * (1 - P₂)) +
        S * (delta₁ p P₁ P₂ P₃) ^ k * ((1 - p) * P₃ + p * (1 - P₁) * (1 - P₂) * P₃) = _
      rw [ih, ← delta_eq, ← delta₃_eq, delta₃_def, delta₁_def]; ring
  have hS_eq : S = p * (1 - P₁) * P₂ := by
    have hd := (hasSum_pow_of_abs_lt_one
      (abs_delta_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁)).mul_left (p * P₁ + S)
    have hd1 := (hasSum_pow_of_abs_lt_one
      (abs_delta₁_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)).mul_left S
    have hsum0 : (∑' n : ℕ, π (n + 1, 0)) =
        (p * P₁ + S) * (1 / (1 - delta p P₁ P₂)) - S * (1 / (1 - delta₁ p P₁ P₂ P₃)) := by
      rw [funext hpi_n0]; exact (hd.sub hd1).tsum_eq
    have hsum1 : (∑' m : ℕ, ∑' k : ℕ, π (k + m + 2, m + 1)) =
        S * (1 / (1 - delta₁ p P₁ P₂ P₃)) := by
      rw [show (fun m : ℕ ↦ ∑' k : ℕ, π (k + m + 2, m + 1)) =
        fun m ↦ S * (delta₁ p P₁ P₂ P₃) ^ m from funext fun m ↦ by
          rw [show (∑' k : ℕ, π (k + m + 2, m + 1)) =
            ∑' k : ℕ, π (k + (m + 2), (m + 2) - 1) from
              tsum_congr fun k ↦ by rw [Nat.add_assoc]; rfl,
            hcol_S (m + 2) (by omega), Nat.add_sub_cancel], hd1.tsum_eq]
    rw [hsum0, hsum1, show ((p * P₁ + S) * (1 / (1 - delta p P₁ P₂)) -
      S * (1 / (1 - delta₁ p P₁ P₂ P₃))) + S * (1 / (1 - delta₁ p P₁ P₂ P₃)) =
      (p * P₁ + S) / (1 - delta p P₁ P₂) by ring,
      div_eq_one_iff_eq (ne_of_gt (one_sub_delta_pos hp₀ hP₁₀ hP₁₁ hP₂₀)), delta_def] at htot
    linarith
  have h_eq_zero : ∀ n ≥ 1, π (n, 0) = piNBP p P₁ P₂ P₃ (n, 0) := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 1 k, hpi_n0 k, hS_eq, piNBP_zero p P₁ P₂ P₃ (by omega), Nat.add_sub_cancel,
      delta₁_def, delta_def]; ring
  have hpi21 : π (2, 1) = piNBP p P₁ P₂ P₃ (2, 1) := by
    rw [h3, hpi10, tsum_mul_right, show (∑' k : ℕ, π (k + 2, 1)) = S from rfl, hS_eq,
      piNBP_two_one, pi21NBP_def]; ring
  have h_eq_one : ∀ n ≥ 2, π (n, 1) = piNBP p P₁ P₂ P₃ (n, 1) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn; rcases eq_or_lt_of_le hn with rfl | hn3
      · exact hpi21
      · rw [h2 n hn3, h2_pi n hn3, h_eq_zero (n - 1) (by omega), tsum_mul_right, tsum_mul_right,
          hcol_S n (by omega), hS_eq,
          tsum_piNBP_col hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (by omega : 2 ≤ n)]
        congr 2; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' := Finset.mem_Ico.mp hj
        rw [hdiag j hj'.1 (n - 1) hj'.2, piNBP_eq_mul_delta₁_pow p P₁ P₂ P₃ hj'.1 hj'.2,
          ih (n - 1 - j + 1) (by omega) (by omega)]
  ext ⟨n, m⟩
  by_cases hmn : m < n
  · by_cases hm0 : m = 0
    · subst hm0; exact h_eq_zero n (by omega)
    · rw [hdiag m (by omega) n hmn, piNBP_eq_mul_delta₁_pow p P₁ P₂ P₃ (by omega) hmn,
        h_eq_one (n - m + 1) (by omega)]
  · rw [hzero n m (Nat.le_of_not_lt hmn), piNBP_of_le p P₁ P₂ P₃ (Nat.le_of_not_lt hmn)]

/-! ### Canonical `PMF State2D`, Invariance, and Uniqueness -/

/-- Canonical stationary `PMF State2D` of the bufferless preemptive relay AoI Markov chain
$AoI_{NB}^P$ for $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
noncomputable def stationaryPMFNBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) : PMF State2D :=
  pmfOfWeights (fun s : State2D ↦ piNBP p P₁ P₂ P₃ s.1)
    (fun s ↦ (piNBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ s.2).le)
    (hasSum_piNBP_state2D hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)

/-- Definitional unfolding of `stationaryPMFNBP`. -/
lemma stationaryPMFNBP_def {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    stationaryPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ =
      pmfOfWeights (fun s : State2D ↦ piNBP p P₁ P₂ P₃ s.1)
        (fun s ↦ (piNBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ s.2).le)
        (hasSum_piNBP_state2D hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁) := by rfl

/-- Pointwise evaluation of `stationaryPMFNBP`. -/
@[simp, grind =]
lemma stationaryPMFNBP_apply {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) (s : State2D) :
    stationaryPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ s =
      ENNReal.ofReal (piNBP p P₁ P₂ P₃ s.1) := by
  rw [stationaryPMFNBP_def, pmfOfWeights_apply]

/-- Real singleton mass of `(stationaryPMFNBP ...).toMeasure`. -/
@[simp, grind =]
lemma toMeasure_stationaryPMFNBP_real_singleton {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) (s : State2D) :
    (stationaryPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure.real {s} =
      piNBP p P₁ P₂ P₃ s.1 := by
  rw [stationaryPMFNBP_def, toMeasure_pmfOfWeights_real_singleton]

/-- `(stationaryPMFNBP ...).toMeasure` is invariant under `kernelNBP`. -/
theorem invariant_kernelNBP_stationaryPMFNBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (kernelNBP hp₀.le hp₁.le hP₁₀.le hP₁₁.le hP₂₀.le hP₂₁.le hP₃₀.le hP₃₁.le).Invariant
      (stationaryPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure := by
  rw [invariant_kernelNBP_iff]
  have heq : (fun s ↦ if h : IsValidState2D s then
      (stationaryPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure.real {⟨s, h⟩}
    else 0) = piNBP p P₁ P₂ P₃ := by
    ext ⟨n, m⟩
    by_cases h : IsValidState2D (n, m)
    · rw [dite_eq_left h, toMeasure_stationaryPMFNBP_real_singleton]
    · have hle : n ≤ m := by rw [isValidState2D_iff] at h; dsimp at h; omega
      rw [dite_eq_right h, piNBP_of_le p P₁ P₂ P₃ hle]
  rw [heq]; exact isStationaryNBP_piNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁

/-- The homogeneous Markov chain started from `(stationaryPMFNBP ...).toMeasure` has a
shift-invariant path law under `markovChainLaw`. -/
theorem measurePreserving_shift_markovChainLaw_stationaryPMFNBP {p P₁ P₂ P₃ : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1)
    (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    MeasurePreserving (shift State2D)
      (markovChainLaw (stationaryPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure
        (kernelNBP hp₀.le hp₁.le hP₁₀.le hP₁₁.le hP₂₀.le hP₂₁.le hP₃₀.le hP₃₁.le))
      (markovChainLaw (stationaryPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure
        (kernelNBP hp₀.le hp₁.le hP₁₀.le hP₁₁.le hP₂₀.le hP₂₁.le hP₃₀.le hP₃₁.le)) :=
  (invariant_kernelNBP_stationaryPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁
    hP₃₀ hP₃₁).measurePreserving_shift_markovChainLaw

/-- `(stationaryPMFNBP ...).toMeasure` is the unique `kernelNBP`-invariant probability measure on
`State2D` for all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem eq_stationaryPMFNBP_of_invariant {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) {ν : Measure State2D} [IsProbabilityMeasure ν]
    (hinv : (kernelNBP hp₀.le hp₁.le hP₁₀.le hP₁₁.le
      hP₂₀.le hP₂₁.le hP₃₀.le hP₃₁.le).Invariant ν) :
    ν = (stationaryPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure := by
  rw [stationaryPMFNBP_def]; rw [kernelNBP_def] at hinv
  refine eq_toMeasure_pmfOfWeights_of_invariant stepNBP
    (channelOutcomeWeightsValid hp₀.le hp₁.le hP₁₀.le hP₁₁.le hP₂₀.le hP₂₁.le hP₃₀.le hP₃₁.le)
    (fun s ↦ (piNBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ s.2).le)
    (hasSum_piNBP_state2D hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)
    (fun f _ hf_sum hf_bal ↦ ?_) hinv
  have hπ_hasSum : HasSum (extendState2D f) 1 := by
    rw [← Subtype.val_injective.hasSum_iff fun x hx ↦
      extendState2D_of_not_valid f (not_mem_range_subtype_state2D hx), extendState2D_comp_val]
    exact hf_sum
  have hstat : IsStationaryNBP p P₁ P₂ P₃ (extendState2D f) := by
    rw [isStationaryNBP_iff_markov_balance p P₁ P₂ P₃ hπ_hasSum.summable
      (fun _ _ h ↦ extendState2D_of_le f h)]
    intro t ht
    have hbal_t := hf_bal ⟨t, ht⟩
    simp_rw [innovationTransition_stepNBP_eq_transProbNBP] at hbal_t
    rw [← tsum_mul_transProbNBP_extendState2D, hbal_t, extendState2D_of_valid f ht]
  have htot : (∑' n : ℕ, extendState2D f (n + 1, 0)) +
      (∑' m : ℕ, ∑' k : ℕ, extendState2D f (k + m + 2, m + 1)) = 1 := by
    rw [← tsum_stateSpace2D_eq hπ_hasSum.summable (fun _ _ h ↦ extendState2D_of_le f h)]
    exact hπ_hasSum.tsum_eq
  have hπ_eq := eq_piNBP_of_isStationaryNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hstat htot
  ext ⟨s, hs⟩
  have hs_eq := congrFun hπ_eq s
  rwa [extendState2D_of_valid f hs] at hs_eq

/-! ### Non-Resonant (Theorem 2, Equation (3)) and Resonant Closed-Form Expressions -/

/-- Non-resonant geometric-difference closed form for `piNBPColOne` when
$\delta \ne (1 - p P_1)(1 - P_3)$. -/
theorem piNBPColOne_eq_of_ne {p P₁ P₂ P₃ : ℝ}
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) (k : ℕ) :
    piNBPColOne p P₁ P₂ P₃ k =
      pi21NBP p P₁ P₂ P₃ * ((1 - p * P₁) * (1 - P₃)) ^ (k - 2) +
        (p * (1 - P₁) * P₂ * P₃ * (1 - delta p P₁ P₂) * delta p P₁ P₂ /
            (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) *
          ((delta p P₁ P₂) ^ (k - 2) - ((1 - p * P₁) * (1 - P₃)) ^ (k - 2)) := by
  have hsub : delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) ≠ 0 := sub_ne_zero.mpr hden
  have hsub' : (1 - p * P₁) * (1 - P₃) - delta p P₁ P₂ ≠ 0 := sub_ne_zero.mpr hden.symm
  rw [piNBPColOne_def, show (∑ j ∈ Finset.range (k - 2),
      ((1 - p * P₁) * (1 - P₃)) ^ j * (delta p P₁ P₂) ^ (k - 3 - j)) =
    ∑ j ∈ Finset.range (k - 2),
      ((1 - p * P₁) * (1 - P₃)) ^ j * (delta p P₁ P₂) ^ (k - 2 - 1 - j) from
      Finset.sum_congr rfl fun j _ ↦ by rw [show k - 3 - j = k - 2 - 1 - j by omega],
    sum_pow_mul_pow_range _ _ hden.symm (k - 2)]
  congr 1; field_simp; ring

/-- Closed-form expression for the occupied-relay stationary probability $\pi_{(n,m)}$
($1 \le m < n$) in the non-resonant regime $\delta \ne (1 - p P_1)(1 - P_3)$ with
$1 - p P_1 \ne 0$. -/
theorem piNBP_pos_right {p P₁ P₂ P₃ : ℝ} (hp1 : 1 - p * P₁ ≠ 0)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    piNBP p P₁ P₂ P₃ (n, m) =
      pi21NBP p P₁ P₂ P₃ * ((1 - p * P₁) * (1 - P₃)) ^ (n - 2) *
          (delta p P₁ P₂ / (1 - p * P₁)) ^ (m - 1) +
        (p * (1 - P₁) * P₂ * P₃ * (1 - delta p P₁ P₂) * delta p P₁ P₂ /
            (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) *
          ((delta p P₁ P₂) ^ (n - 2) * (1 - P₃) ^ (m - 1) -
            ((1 - p * P₁) * (1 - P₃)) ^ (n - 2) *
              (delta p P₁ P₂ / (1 - p * P₁)) ^ (m - 1)) := by
  rw [piNBP_eq_colOne_mul_pow p P₁ P₂ P₃ hm hmn, piNBPColOne_eq_of_ne hden,
    show n - m + 1 - 2 = n - m - 1 by omega, show n - 2 = (n - m - 1) + (m - 1) by omega,
    pow_add ((1 - p * P₁) * (1 - P₃)), pow_add (delta p P₁ P₂)]
  have hmul1 : ((1 - p * P₁) * (1 - P₃)) ^ (m - 1) * (delta p P₁ P₂ / (1 - p * P₁)) ^ (m - 1) =
      (delta₁ p P₁ P₂ P₃) ^ (m - 1) := by
    rw [← mul_pow]; congr 1; rw [delta₁_def]; field_simp
  have hmul2 : (delta p P₁ P₂) ^ (m - 1) * (1 - P₃) ^ (m - 1) = (delta₁ p P₁ P₂ P₃) ^ (m - 1) := by
    rw [← mul_pow, delta₁_def, mul_comm]
  linear_combination (pi21NBP p P₁ P₂ P₃ * ((1 - p * P₁) * (1 - P₃)) ^ (n - m - 1) -
    p * (1 - P₁) * P₂ * P₃ * (1 - delta p P₁ P₂) * delta p P₁ P₂ /
      (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃)) * ((1 - p * P₁) * (1 - P₃)) ^ (n - m - 1)) *
    hmul1.symm +
    (p * (1 - P₁) * P₂ * P₃ * (1 - delta p P₁ P₂) * delta p P₁ P₂ /
      (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃)) * (delta p P₁ P₂) ^ (n - m - 1)) * hmul2.symm

/-- Resonant closed form for `piNBPColOne` when $\delta = (1 - p P_1)(1 - P_3)$. -/
theorem piNBPColOne_eq_of_eq {p P₁ P₂ P₃ : ℝ}
    (hres : delta p P₁ P₂ = (1 - p * P₁) * (1 - P₃)) (k : ℕ) :
    piNBPColOne p P₁ P₂ P₃ k =
      (pi21NBP p P₁ P₂ P₃ +
          p * (1 - P₁) * P₂ * P₃ * (1 - delta p P₁ P₂) * ((k - 2 : ℕ) : ℝ)) *
        (delta p P₁ P₂) ^ (k - 2) := by
  rw [piNBPColOne_def, ← hres]
  rcases h : k - 2 with _ | d
  · simp
  · rw [show (∑ j ∈ Finset.range (d + 1),
        (delta p P₁ P₂) ^ j * (delta p P₁ P₂) ^ (k - 3 - j)) =
      ∑ j ∈ Finset.range (d + 1), (delta p P₁ P₂) ^ j * (delta p P₁ P₂) ^ (d + 1 - 1 - j) from
      Finset.sum_congr rfl fun j _ ↦ by rw [show k - 3 - j = d + 1 - 1 - j by omega],
      sum_pow_mul_pow_range_eq (delta p P₁ P₂) (d + 1), Nat.add_sub_cancel,
      pow_succ (delta p P₁ P₂) d]; ring

/-- Resonant closed-form expression for $\pi_{(n,m)}$ ($1 \le m < n$) on the resonant locus
$\delta = (1 - p P_1)(1 - P_3)$. -/
theorem piNBP_pos_right_resonant {p P₁ P₂ P₃ : ℝ}
    (hres : delta p P₁ P₂ = (1 - p * P₁) * (1 - P₃)) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    piNBP p P₁ P₂ P₃ (n, m) =
      (pi21NBP p P₁ P₂ P₃ +
          p * (1 - P₁) * P₂ * P₃ * (1 - delta p P₁ P₂) * ((n - m - 1 : ℕ) : ℝ)) *
        (delta p P₁ P₂) ^ (n - 2) * (1 - P₃) ^ (m - 1) := by
  rw [piNBP_eq_colOne_mul_pow p P₁ P₂ P₃ hm hmn, piNBPColOne_eq_of_eq hres,
    show n - m + 1 - 2 = n - m - 1 by omega, show n - 2 = (n - m - 1) + (m - 1) by omega,
    pow_add (delta p P₁ P₂), delta₁_def, mul_pow]; ring

end Papers.arxiv_2107_01833

end
