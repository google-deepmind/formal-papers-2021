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
# Three-Dimensional Relay AoI Markov Chain With Size-1 Buffer ($AoI_B^P$): Transitions and Balance

This module formalizes the microscopic transitions, canonical Markov kernel, and six-equation
stationary balance system of Section IV (Tables V–VI, Theorem 7, Equation (14)) of
`arXiv:2107.01833v2` under standard Lean axioms, for the three-dimensional discrete-time Age of
Information (AoI) Markov chain $AoI_B^P$ on the canonical countable state space `State3D`.

## Main declarations

* Microscopic 3D transitions and canonical `Kernel State3D State3D`:
  `nextStateBP`, `nextStateBP_def`, `isValidState3D_nextStateBP`, `stepBP`, `stepBP_def`,
  `stepBP_coe`, `transProbBP`, `transProbBP_def`, `transProbBP_eq_sum_channelOutcomeProb`,
  `innovationTransition_stepBP_eq_transProbBP`, `hasSum_transProbBP`, `tsum_transProbBP`,
  `kernelBP`, `kernelBP_def`, `instIsMarkovKernelBP`, `kernelBP_real_singleton`.
* Stationary balance equations and canonical `Kernel.Invariant` / `markovChainLaw` bridges:
  `IsStationaryBP`, `isStationaryBP_def`, `tsum_stateSpace3D_fiber`, `tsum_stateSpace3D_eq`,
  `isStationaryBP_iff_markov_balance`, `invariant_kernelBP_iff_isStationaryBP`,
  `measurePreserving_shift_markovChainLaw_kernelBP_iff`.

## Source correspondence

* Section IV, Table V and Table VI: microscopic 3D
  age-state transitions and transition probabilities of $AoI_B^P$.
* Section IV, Theorem 7, Equation (14): system of six stationary balance equations for
  $\pi_{(n,m,l)}$ and equivalence with global Markov invariance.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2107_01833

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### Microscopic 3D Transitions and Canonical `Kernel State3D State3D` (Tables V–VI) -/

/-- One-slot microscopic age-state transition $(n, m, l) \mapsto (n', m', l')$ of the size-1
buffer preemptive relay AoI process $AoI_B^P$ given Boolean slot indicators `A` (packet generation
at source), `T_sd` (direct source-to-destination success), `T_sR` (source-to-relay success), and
`T_Rd` (relay-to-destination success). -/
def nextStateBP (s : ℕ × ℕ × ℕ) (A T_sd T_sR T_Rd : Bool) : ℕ × ℕ × ℕ :=
  let n := s.1
  let m := s.2.1
  let l := s.2.2
  if m = 0 then
    if !A then (n + 1, 0, 0)
    else if T_sd then (1, 0, 0)
    else if T_sR then (n + 1, 1, 0)
    else (n + 1, 0, 0)
  else if l = 0 then
    if !A then (if T_Rd then (m + 1, 0, 0) else (n + 1, m + 1, 0))
    else if T_sd then (1, 0, 0)
    else if T_sR then (if T_Rd then (m + 1, 1, 0) else (n + 1, m + 1, 1))
    else (if T_Rd then (m + 1, 0, 0) else (n + 1, m + 1, 0))
  else
    if !A then (if T_Rd then (m + 1, l + 1, 0) else (n + 1, m + 1, l + 1))
    else if T_sd then (1, 0, 0)
    else if T_sR then (if T_Rd then (m + 1, 1, 0) else (n + 1, m + 1, 1))
    else (if T_Rd then (m + 1, l + 1, 0) else (n + 1, m + 1, l + 1))

/-- Definitional unfolding of `nextStateBP`. -/
lemma nextStateBP_def (s : ℕ × ℕ × ℕ) (A T_sd T_sR T_Rd : Bool) :
    nextStateBP s A T_sd T_sR T_Rd =
      if s.2.1 = 0 then
        if !A then (s.1 + 1, 0, 0)
        else if T_sd then (1, 0, 0)
        else if T_sR then (s.1 + 1, 1, 0)
        else (s.1 + 1, 0, 0)
      else if s.2.2 = 0 then
        if !A then (if T_Rd then (s.2.1 + 1, 0, 0) else (s.1 + 1, s.2.1 + 1, 0))
        else if T_sd then (1, 0, 0)
        else if T_sR then (if T_Rd then (s.2.1 + 1, 1, 0) else (s.1 + 1, s.2.1 + 1, 1))
        else (if T_Rd then (s.2.1 + 1, 0, 0) else (s.1 + 1, s.2.1 + 1, 0))
      else
        if !A then (if T_Rd then (s.2.1 + 1, s.2.2 + 1, 0) else (s.1 + 1, s.2.1 + 1, s.2.2 + 1))
        else if T_sd then (1, 0, 0)
        else if T_sR then (if T_Rd then (s.2.1 + 1, 1, 0) else (s.1 + 1, s.2.1 + 1, 1))
        else (if T_Rd then (s.2.1 + 1, s.2.2 + 1, 0)
          else (s.1 + 1, s.2.1 + 1, s.2.2 + 1)) := by rfl

/-- The microscopic transition `nextStateBP` preserves the valid three-dimensional age-state space
`IsValidState3D`. -/
theorem isValidState3D_nextStateBP {s : ℕ × ℕ × ℕ} (hs : IsValidState3D s)
    (A T_sd T_sR T_Rd : Bool) : IsValidState3D (nextStateBP s A T_sd T_sR T_Rd) := by
  rw [isValidState3D_iff] at hs ⊢
  unfold nextStateBP
  by_cases hm : s.2.1 = 0 <;> by_cases hl : s.2.2 = 0 <;>
    cases A <;> cases T_sd <;> cases T_sR <;> cases T_Rd <;>
    simp [hm, hl] <;> omega

/-- Bundled one-slot microscopic transition map on the canonical state space `State3D`. -/
def stepBP (s : State3D) (x : Bool × Bool × Bool × Bool) : State3D :=
  ⟨nextStateBP s.1 x.1 x.2.1 x.2.2.1 x.2.2.2,
    isValidState3D_nextStateBP s.2 x.1 x.2.1 x.2.2.1 x.2.2.2⟩

/-- Definitional unfolding of `stepBP`. -/
lemma stepBP_def (s : State3D) (x : Bool × Bool × Bool × Bool) :
    stepBP s x =
      ⟨nextStateBP s.1 x.1 x.2.1 x.2.2.1 x.2.2.2,
        isValidState3D_nextStateBP s.2 x.1 x.2.1 x.2.2.1 x.2.2.2⟩ := by rfl

/-- Underlying tuple projection of `stepBP`. -/
@[simp, grind =]
lemma stepBP_coe (s : State3D) (x : Bool × Bool × Bool × Bool) :
    (stepBP s x).1 = nextStateBP s.1 x.1 x.2.1 x.2.2.1 x.2.2.2 := by rfl

/-- Single-step Markov transition probability $P_{s, t}$ of the 3D process $AoI_B^P$ from state
`s` to state `t` under parameters `(p, P₁, P₂, P₃)`, vanishing when `s` is outside
`IsValidState3D`. -/
def transProbBP (p P₁ P₂ P₃ : ℝ) (s t : ℕ × ℕ × ℕ) : ℝ :=
  if 1 ≤ s.1 ∧ s.2.1 < s.1 ∧ (s.2.2 < s.2.1 ∨ (s.2.1 = 0 ∧ s.2.2 = 0)) then
    if s.2.1 = 0 then
      if t = (s.1 + 1, 0, 0) then (1 - p) + p * (1 - P₁) * (1 - P₂)
      else if t = (s.1 + 1, 1, 0) then p * (1 - P₁) * P₂
      else if t = (1, 0, 0) then p * P₁
      else 0
    else if s.2.2 = 0 then
      if t = (s.1 + 1, s.2.1 + 1, 0) then
        (1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₂) * (1 - P₃)
      else if t = (s.2.1 + 1, 0, 0) then
        (1 - p) * P₃ + p * (1 - P₁) * (1 - P₂) * P₃
      else if t = (s.1 + 1, s.2.1 + 1, 1) then p * (1 - P₁) * P₂ * (1 - P₃)
      else if t = (s.2.1 + 1, 1, 0) then p * (1 - P₁) * P₂ * P₃
      else if t = (1, 0, 0) then p * P₁
      else 0
    else
      if t = (s.1 + 1, s.2.1 + 1, s.2.2 + 1) then
        (1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₂) * (1 - P₃)
      else if t = (s.2.1 + 1, s.2.2 + 1, 0) then
        (1 - p) * P₃ + p * (1 - P₁) * (1 - P₂) * P₃
      else if t = (s.1 + 1, s.2.1 + 1, 1) then p * (1 - P₁) * P₂ * (1 - P₃)
      else if t = (s.2.1 + 1, 1, 0) then p * (1 - P₁) * P₂ * P₃
      else if t = (1, 0, 0) then p * P₁
      else 0
  else 0

/-- Definitional unfolding of `transProbBP`. -/
lemma transProbBP_def (p P₁ P₂ P₃ : ℝ) (s t : ℕ × ℕ × ℕ) :
    transProbBP p P₁ P₂ P₃ s t =
      if 1 ≤ s.1 ∧ s.2.1 < s.1 ∧ (s.2.2 < s.2.1 ∨ (s.2.1 = 0 ∧ s.2.2 = 0)) then
        if s.2.1 = 0 then
          if t = (s.1 + 1, 0, 0) then (1 - p) + p * (1 - P₁) * (1 - P₂)
          else if t = (s.1 + 1, 1, 0) then p * (1 - P₁) * P₂
          else if t = (1, 0, 0) then p * P₁
          else 0
        else if s.2.2 = 0 then
          if t = (s.1 + 1, s.2.1 + 1, 0) then
            (1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₂) * (1 - P₃)
          else if t = (s.2.1 + 1, 0, 0) then
            (1 - p) * P₃ + p * (1 - P₁) * (1 - P₂) * P₃
          else if t = (s.1 + 1, s.2.1 + 1, 1) then p * (1 - P₁) * P₂ * (1 - P₃)
          else if t = (s.2.1 + 1, 1, 0) then p * (1 - P₁) * P₂ * P₃
          else if t = (1, 0, 0) then p * P₁
          else 0
        else
          if t = (s.1 + 1, s.2.1 + 1, s.2.2 + 1) then
            (1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₂) * (1 - P₃)
          else if t = (s.2.1 + 1, s.2.2 + 1, 0) then
            (1 - p) * P₃ + p * (1 - P₁) * (1 - P₂) * P₃
          else if t = (s.1 + 1, s.2.1 + 1, 1) then p * (1 - P₁) * P₂ * (1 - P₃)
          else if t = (s.2.1 + 1, 1, 0) then p * (1 - P₁) * P₂ * P₃
          else if t = (1, 0, 0) then p * P₁
          else 0
      else 0 := by rfl

private lemma ite_three_eq_add {Q₁ Q₂ Q₃ : Prop} [Decidable Q₁] [Decidable Q₂] [Decidable Q₃]
    (h12 : Q₁ → ¬Q₂) (h13 : Q₁ → ¬Q₃) (h23 : Q₂ → ¬Q₃) (a₁ a₂ a₃ : ℝ) :
    (if Q₁ then a₁ else if Q₂ then a₂ else if Q₃ then a₃ else 0) =
      (if Q₁ then a₁ else 0) + (if Q₂ then a₂ else 0) + (if Q₃ then a₃ else 0) := by
  by_cases h1 : Q₁
  · simp [h1, h12 h1, h13 h1]
  · by_cases h2 : Q₂
    · simp [h1, h2, h23 h2]
    · by_cases h3 : Q₃ <;> simp [h1, h2, h3]

private lemma ite_five_eq_add {Q₁ Q₂ Q₃ Q₄ Q₅ : Prop}
    [Decidable Q₁] [Decidable Q₂] [Decidable Q₃] [Decidable Q₄] [Decidable Q₅]
    (h12 : Q₁ → ¬Q₂) (h13 : Q₁ → ¬Q₃) (h14 : Q₁ → ¬Q₄) (h15 : Q₁ → ¬Q₅)
    (h23 : Q₂ → ¬Q₃) (h24 : Q₂ → ¬Q₄) (h25 : Q₂ → ¬Q₅)
    (h34 : Q₃ → ¬Q₄) (h35 : Q₃ → ¬Q₅) (h45 : Q₄ → ¬Q₅)
    (a₁ a₂ a₃ a₄ a₅ : ℝ) :
    (if Q₁ then a₁ else if Q₂ then a₂ else if Q₃ then a₃ else if Q₄ then a₄ else
      if Q₅ then a₅ else 0) =
      (if Q₁ then a₁ else 0) + (if Q₂ then a₂ else 0) + (if Q₃ then a₃ else 0) +
        (if Q₄ then a₄ else 0) + (if Q₅ then a₅ else 0) := by
  by_cases h1 : Q₁
  · simp [h1, h12 h1, h13 h1, h14 h1, h15 h1]
  · by_cases h2 : Q₂
    · simp [h1, h2, h23 h2, h24 h2, h25 h2]
    · by_cases h3 : Q₃
      · simp [h1, h2, h3, h34 h3, h35 h3]
      · by_cases h4 : Q₄
        · simp [h1, h2, h3, h4, h45 h4]
        · by_cases h5 : Q₅ <;> simp [h1, h2, h3, h4, h5]

private lemma transProbBP_eq_add_ite {s : ℕ × ℕ × ℕ} (hs : IsValidState3D s)
    (p P₁ P₂ P₃ : ℝ) (t : ℕ × ℕ × ℕ) :
    transProbBP p P₁ P₂ P₃ s t =
      if s.2.1 = 0 then
        (if t = (s.1 + 1, 0, 0) then (1 - p) + p * (1 - P₁) * (1 - P₂) else 0) +
          (if t = (s.1 + 1, 1, 0) then p * (1 - P₁) * P₂ else 0) +
          (if t = (1, 0, 0) then p * P₁ else 0)
      else if s.2.2 = 0 then
        (if t = (s.1 + 1, s.2.1 + 1, 0) then
          (1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₂) * (1 - P₃) else 0) +
          (if t = (s.2.1 + 1, 0, 0) then
            (1 - p) * P₃ + p * (1 - P₁) * (1 - P₂) * P₃ else 0) +
          (if t = (s.1 + 1, s.2.1 + 1, 1) then p * (1 - P₁) * P₂ * (1 - P₃) else 0) +
          (if t = (s.2.1 + 1, 1, 0) then p * (1 - P₁) * P₂ * P₃ else 0) +
          (if t = (1, 0, 0) then p * P₁ else 0)
      else
        (if t = (s.1 + 1, s.2.1 + 1, s.2.2 + 1) then
          (1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₂) * (1 - P₃) else 0) +
          (if t = (s.2.1 + 1, s.2.2 + 1, 0) then
            (1 - p) * P₃ + p * (1 - P₁) * (1 - P₂) * P₃ else 0) +
          (if t = (s.1 + 1, s.2.1 + 1, 1) then p * (1 - P₁) * P₂ * (1 - P₃) else 0) +
          (if t = (s.2.1 + 1, 1, 0) then p * (1 - P₁) * P₂ * P₃ else 0) +
          (if t = (1, 0, 0) then p * P₁ else 0) := by
  rw [isValidState3D_iff] at hs
  rw [transProbBP_def]
  simp only [hs]
  by_cases hm : s.2.1 = 0
  · simp only [hm, ↓reduceIte]
    refine ite_three_eq_add ?_ ?_ ?_ _ _ _ <;>
      (rintro rfl h; simp only [Prod.mk.injEq] at h; omega)
  · simp only [hm, ↓reduceIte]
    by_cases hl : s.2.2 = 0
    · simp only [hl, ↓reduceIte]
      refine ite_five_eq_add ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ <;>
        (rintro rfl h; simp only [Prod.mk.injEq] at h; omega)
    · simp only [hl, ↓reduceIte]
      refine ite_five_eq_add ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ <;>
        (rintro rfl h; simp only [Prod.mk.injEq] at h; omega)

private def indEq {α : Type*} [DecidableEq α] (t a : α) : ℝ :=
  if t = a then 1 else 0

private lemma ite_eq_mul_indEq {α : Type*} [DecidableEq α] (t a : α) (x : ℝ) :
    (if t = a then x else 0) = indEq t a * x := by
  unfold indEq
  by_cases h : t = a <;> simp [h]

private lemma indEq_comm {α : Type*} [DecidableEq α] (a t : α) :
    indEq a t = indEq t a := by
  unfold indEq
  by_cases h : a = t
  · subst h; rfl
  · have h' : t ≠ a := Ne.symm h
    simp [h, h']

/-- The transition kernel `transProbBP` on a valid state `s` equals the total probability of all
microscopic Boolean channel outcomes `(A, T_sd, T_sR, T_Rd)` driving `nextStateBP` from `s` to
`t`. -/
theorem transProbBP_eq_sum_channelOutcomeProb {s : ℕ × ℕ × ℕ} (hs : IsValidState3D s)
    (p P₁ P₂ P₃ : ℝ) (t : ℕ × ℕ × ℕ) :
    transProbBP p P₁ P₂ P₃ s t =
      ∑ x : Bool × Bool × Bool × Bool with nextStateBP s x.1 x.2.1 x.2.2.1 x.2.2.2 = t,
        channelOutcomeProb p P₁ P₂ P₃ x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [transProbBP_eq_add_ite hs, Finset.sum_filter]
  simp only [nextStateBP_def, channelOutcomeProb_def, Fintype.sum_prod_type, Fintype.sum_bool,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  by_cases hm : s.2.1 = 0 <;> by_cases hl : s.2.2 = 0 <;>
    simp only [hm, hl, ↓reduceIte, ite_eq_mul_indEq, indEq_comm _ t] <;> ring

/-- Agreement between `ProbabilityTheory.innovationTransition` for `stepBP` on `State3D` and
`transProbBP` on the underlying triples. -/
theorem innovationTransition_stepBP_eq_transProbBP (p P₁ P₂ P₃ : ℝ) (s t : State3D) :
    innovationTransition stepBP (channelOutcomeWeight p P₁ P₂ P₃) s t =
      transProbBP p P₁ P₂ P₃ s.1 t.1 := by
  classical
  rw [innovationTransition_eq_sum_ite, transProbBP_eq_sum_channelOutcomeProb s.2,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have heq : (stepBP s x = t) ↔ nextStateBP s.1 x.1 x.2.1 x.2.2.1 x.2.2.2 = t.1 := by
    rw [Subtype.ext_iff, stepBP_coe]
  simp only [heq, channelOutcomeWeight_apply]

/-- The outgoing transition probabilities `transProbBP p P₁ P₂ P₃ s t` from any valid state `s`
sum to $1$ over all target triples $t \in \mathbb{N}^3$. -/
theorem hasSum_transProbBP {s : ℕ × ℕ × ℕ} (hs : IsValidState3D s) (p P₁ P₂ P₃ : ℝ) :
    HasSum (fun t : ℕ × ℕ × ℕ ↦ transProbBP p P₁ P₂ P₃ s t) 1 := by
  by_cases hm : s.2.1 = 0
  · have hsum :=
      ((hasSum_ite_eq (s.1 + 1, 0, 0) ((1 - p) + p * (1 - P₁) * (1 - P₂))).add
        (hasSum_ite_eq (s.1 + 1, 1, 0) (p * (1 - P₁) * P₂))).add
        (hasSum_ite_eq (1, 0, 0) (p * P₁))
    have hval : ((1 - p) + p * (1 - P₁) * (1 - P₂)) + p * (1 - P₁) * P₂ + p * P₁ = 1 := by ring
    rw [hval] at hsum
    refine hsum.congr_fun fun t ↦ ?_
    rw [transProbBP_eq_add_ite hs]
    simp only [hm, ↓reduceIte]
  · by_cases hl : s.2.2 = 0
    · have hsum :=
        ((((hasSum_ite_eq (s.1 + 1, s.2.1 + 1, 0)
            ((1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₂) * (1 - P₃))).add
          (hasSum_ite_eq (s.2.1 + 1, 0, 0)
            ((1 - p) * P₃ + p * (1 - P₁) * (1 - P₂) * P₃))).add
          (hasSum_ite_eq (s.1 + 1, s.2.1 + 1, 1) (p * (1 - P₁) * P₂ * (1 - P₃)))).add
          (hasSum_ite_eq (s.2.1 + 1, 1, 0) (p * (1 - P₁) * P₂ * P₃))).add
          (hasSum_ite_eq (1, 0, 0) (p * P₁))
      have hval :
          ((1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₂) * (1 - P₃)) +
            ((1 - p) * P₃ + p * (1 - P₁) * (1 - P₂) * P₃) +
            p * (1 - P₁) * P₂ * (1 - P₃) + p * (1 - P₁) * P₂ * P₃ + p * P₁ = 1 := by ring
      rw [hval] at hsum
      refine hsum.congr_fun fun t ↦ ?_
      rw [transProbBP_eq_add_ite hs]
      simp only [hm, hl, ↓reduceIte]
    · have hsum :=
        ((((hasSum_ite_eq (s.1 + 1, s.2.1 + 1, s.2.2 + 1)
            ((1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₂) * (1 - P₃))).add
          (hasSum_ite_eq (s.2.1 + 1, s.2.2 + 1, 0)
            ((1 - p) * P₃ + p * (1 - P₁) * (1 - P₂) * P₃))).add
          (hasSum_ite_eq (s.1 + 1, s.2.1 + 1, 1) (p * (1 - P₁) * P₂ * (1 - P₃)))).add
          (hasSum_ite_eq (s.2.1 + 1, 1, 0) (p * (1 - P₁) * P₂ * P₃))).add
          (hasSum_ite_eq (1, 0, 0) (p * P₁))
      have hval :
          ((1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₂) * (1 - P₃)) +
            ((1 - p) * P₃ + p * (1 - P₁) * (1 - P₂) * P₃) +
            p * (1 - P₁) * P₂ * (1 - P₃) + p * (1 - P₁) * P₂ * P₃ + p * P₁ = 1 := by ring
      rw [hval] at hsum
      refine hsum.congr_fun fun t ↦ ?_
      rw [transProbBP_eq_add_ite hs]
      simp only [hm, hl, ↓reduceIte]

/-- `tsum` version of `hasSum_transProbBP`. -/
theorem tsum_transProbBP {s : ℕ × ℕ × ℕ} (hs : IsValidState3D s) (p P₁ P₂ P₃ : ℝ) :
    (∑' t : ℕ × ℕ × ℕ, transProbBP p P₁ P₂ P₃ s t) = 1 :=
  (hasSum_transProbBP hs p P₁ P₂ P₃).tsum_eq

/-- Canonical Markov transition kernel `Kernel State3D State3D` of the 3D size-1 buffer AoI Markov
chain $AoI_B^P$ for $(p, P_1, P_2, P_3) \in [0, 1]^4$. -/
noncomputable def kernelBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1) (hP₂₀ : 0 ≤ P₂) (hP₂₁ : P₂ ≤ 1)
    (hP₃₀ : 0 ≤ P₃) (hP₃₁ : P₃ ≤ 1) : Kernel State3D State3D :=
  innovationKernel stepBP (channelOutcomeWeight p P₁ P₂ P₃)
    (channelOutcomeWeightsValid hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)

/-- Definitional unfolding of `kernelBP`. -/
lemma kernelBP_def {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1) (hP₂₀ : 0 ≤ P₂) (hP₂₁ : P₂ ≤ 1)
    (hP₃₀ : 0 ≤ P₃) (hP₃₁ : P₃ ≤ 1) :
    kernelBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ =
      innovationKernel stepBP (channelOutcomeWeight p P₁ P₂ P₃)
        (channelOutcomeWeightsValid hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁) := by rfl

/-- `kernelBP` is a Markov kernel on `State3D`. -/
instance instIsMarkovKernelBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1) (hP₂₀ : 0 ≤ P₂) (hP₂₁ : P₂ ≤ 1)
    (hP₃₀ : 0 ≤ P₃) (hP₃₁ : P₃ ≤ 1) :
    IsMarkovKernel (kernelBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁) :=
  inferInstanceAs (IsMarkovKernel (innovationKernel _ _ _))

/-- Real singleton transition mass of `kernelBP`. -/
@[simp, grind =]
lemma kernelBP_real_singleton {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1) (hP₂₀ : 0 ≤ P₂) (hP₂₁ : P₂ ≤ 1)
    (hP₃₀ : 0 ≤ P₃) (hP₃₁ : P₃ ≤ 1) (s t : State3D) :
    (kernelBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ s).real {t} =
      transProbBP p P₁ P₂ P₃ s.1 t.1 := by
  rw [kernelBP_def, innovationKernel_real_singleton, innovationTransition_stepBP_eq_transProbBP]

/-! ### Stationary Equations of $AoI_B^P$ and `Kernel.Invariant` Equivalence (Theorem 7) -/

/-- The six-equation stationary balance system for a state distribution $\pi : \mathbb{N}^3 \to
\mathbb{R}$ of the 3D size-1 buffer AoI Markov chain $AoI_B^P$, together with support validity
($\pi(s) = 0$ outside `IsValidState3D`). -/
def IsStationaryBP (p P₁ P₂ P₃ : ℝ) (π : ℕ × ℕ × ℕ → ℝ) : Prop :=
  (∀ s, ¬IsValidState3D s → π s = 0) ∧
  (∀ n m l, 2 ≤ l → l < m → m < n →
    π (n, m, l) = π (n - 1, m - 1, l - 1) * (delta p P₁ P₂ * (1 - P₃))) ∧
  (∀ n m, 2 ≤ m → m < n →
    π (n, m, 1) = (∑ j ∈ Finset.range (m - 1), π (n - 1, m - 1, j)) * (eta p P₁ P₂ * (1 - P₃))) ∧
  (∀ n m, 2 ≤ m → m < n →
    π (n, m, 0) =
      π (n - 1, m - 1, 0) * (delta p P₁ P₂ * (1 - P₃)) +
        (∑' k : ℕ, π (k + n, n - 1, m - 1)) * (delta p P₁ P₂ * P₃)) ∧
  (∀ n, 2 ≤ n →
    π (n, 1, 0) =
      π (n - 1, 0, 0) * eta p P₁ P₂ +
        (∑' k : ℕ, ∑ j ∈ Finset.range (n - 1), π (k + n, n - 1, j)) * (eta p P₁ P₂ * P₃)) ∧
  (∀ n, 2 ≤ n →
    π (n, 0, 0) =
      π (n - 1, 0, 0) * delta p P₁ P₂ +
        (∑' k : ℕ, π (k + n, n - 1, 0)) * (delta p P₁ P₂ * P₃)) ∧
  (π (1, 0, 0) =
    ((∑' n : ℕ, π (n + 1, 0, 0)) +
      (∑' n : ℕ, ∑ m ∈ Finset.Ico 1 (n + 2), π (n + 2, m, 0)) +
      (∑' n : ℕ, ∑ m ∈ Finset.Ico 2 (n + 3), ∑ l ∈ Finset.Ico 1 m, π (n + 3, m, l))) *
      (p * P₁))

/-- Definitional unfolding of `IsStationaryBP`. -/
lemma isStationaryBP_def (p P₁ P₂ P₃ : ℝ) (π : ℕ × ℕ × ℕ → ℝ) :
    IsStationaryBP p P₁ P₂ P₃ π ↔
      (∀ s, ¬IsValidState3D s → π s = 0) ∧
      (∀ n m l, 2 ≤ l → l < m → m < n →
        π (n, m, l) = π (n - 1, m - 1, l - 1) * (delta p P₁ P₂ * (1 - P₃))) ∧
      (∀ n m, 2 ≤ m → m < n →
        π (n, m, 1) =
          (∑ j ∈ Finset.range (m - 1), π (n - 1, m - 1, j)) * (eta p P₁ P₂ * (1 - P₃))) ∧
      (∀ n m, 2 ≤ m → m < n →
        π (n, m, 0) =
          π (n - 1, m - 1, 0) * (delta p P₁ P₂ * (1 - P₃)) +
            (∑' k : ℕ, π (k + n, n - 1, m - 1)) * (delta p P₁ P₂ * P₃)) ∧
      (∀ n, 2 ≤ n →
        π (n, 1, 0) =
          π (n - 1, 0, 0) * eta p P₁ P₂ +
            (∑' k : ℕ, ∑ j ∈ Finset.range (n - 1), π (k + n, n - 1, j)) * (eta p P₁ P₂ * P₃)) ∧
      (∀ n, 2 ≤ n →
        π (n, 0, 0) =
          π (n - 1, 0, 0) * delta p P₁ P₂ +
            (∑' k : ℕ, π (k + n, n - 1, 0)) * (delta p P₁ P₂ * P₃)) ∧
      (π (1, 0, 0) =
        ((∑' n : ℕ, π (n + 1, 0, 0)) +
          (∑' n : ℕ, ∑ m ∈ Finset.Ico 1 (n + 2), π (n + 2, m, 0)) +
          (∑' n : ℕ, ∑ m ∈ Finset.Ico 2 (n + 3), ∑ l ∈ Finset.Ico 1 m, π (n + 3, m, l))) *
          (p * P₁)) := by rfl

/-- Fixed-first-coordinate fiber sum decomposition over $(m, l) \in \mathbb{N}^2$ for any function
$\pi : \mathbb{N}^3 \to \mathbb{R}$ vanishing outside `IsValidState3D`. -/
lemma tsum_stateSpace3D_fiber {π : ℕ × ℕ × ℕ → ℝ} (hπ_zero : ∀ s, ¬IsValidState3D s → π s = 0)
    (n : ℕ) :
    (∑' ml : ℕ × ℕ, π (n, ml.1, ml.2)) =
      if n = 0 then 0
      else π (n, 0, 0) + (∑ m ∈ Finset.Ico 1 n, π (n, m, 0)) +
        (∑ m ∈ Finset.Ico 2 n, ∑ l ∈ Finset.Ico 1 m, π (n, m, l)) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [↓reduceIte]
    have hzero : ∀ ml : ℕ × ℕ, π (0, ml.1, ml.2) = 0 := fun ⟨m, l⟩ ↦
      hπ_zero (0, m, l) (by rw [isValidState3D_iff]; dsimp; omega)
    simp [hzero]
  · simp only [hn, ↓reduceIte]
    let S : Finset (ℕ × ℕ) :=
      Finset.filter (fun ml : ℕ × ℕ ↦ IsValidState3D (n, ml.1, ml.2))
        (Finset.range n ×ˢ Finset.range n)
    have hsupport : ∀ ml : ℕ × ℕ, ml ∉ S → π (n, ml.1, ml.2) = 0 := by
      intro ⟨m, l⟩ hml
      refine hπ_zero (n, m, l) fun hval ↦ hml ?_
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      rw [isValidState3D_iff] at hval
      dsimp at hval
      refine ⟨⟨hval.2.1, ?_⟩, ?_⟩
      · rcases hval.2.2 with h | ⟨rfl, rfl⟩ <;> omega
      · rw [isValidState3D_iff]; exact hval
    rw [tsum_eq_sum hsupport]
    let f₀ : ℕ ↪ ℕ × ℕ :=
      ⟨fun m ↦ (m, 0), fun a b h ↦ (Prod.mk.injEq _ _ _ _ |>.mp h).1⟩
    let f₁ : ℕ → ℕ ↪ ℕ × ℕ := fun m ↦
      ⟨fun l ↦ (m, l), fun a b h ↦ (Prod.mk.injEq _ _ _ _ |>.mp h).2⟩
    have hsplit : S = insert (0, 0)
        ((Finset.Ico 1 n).map f₀ ∪
          (Finset.Ico 2 n).biUnion fun m ↦ (Finset.Ico 1 m).map (f₁ m)) := by
      ext ⟨m, l⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
        Finset.mem_union, Finset.mem_map, Finset.mem_biUnion, Finset.mem_Ico, Prod.mk.injEq,
        isValidState3D_iff, f₀, f₁]
      constructor
      · rintro ⟨⟨hm, hl⟩, _, _, hml⟩
        rcases hml with h | ⟨rfl, rfl⟩
        · by_cases hl0 : l = 0
          · subst hl0
            right; left
            refine ⟨m, ⟨by omega, hm⟩, rfl⟩
          · right; right
            refine ⟨m, ⟨by omega, hm⟩, l, ⟨by omega, h⟩, rfl⟩
        · left; exact ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨m', hm', hEq⟩ | ⟨m', hm', l', hl', hEq⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega, by omega, Or.inr ⟨rfl, rfl⟩⟩
        · rcases Prod.mk.injEq _ _ _ _ |>.mp hEq with ⟨rfl, rfl⟩
          exact ⟨⟨hm'.2, by omega⟩, by omega, hm'.2, Or.inl hm'.1⟩
        · rcases Prod.mk.injEq _ _ _ _ |>.mp hEq with ⟨rfl, rfl⟩
          exact ⟨⟨hm'.2, by omega⟩, by omega, hm'.2, Or.inl hl'.2⟩
    have hdisj_bi : (Finset.Ico 2 n : Set ℕ).PairwiseDisjoint
        (fun m ↦ (Finset.Ico 1 m).map (f₁ m)) := by
      intro m₁ _ m₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_map, Finset.mem_Ico, f₁] at h1 h2
      obtain ⟨l₁, _, hEq1⟩ := h1
      obtain ⟨l₂, _, hEq2⟩ := h2
      rcases Prod.mk.injEq _ _ _ _ |>.mp hEq1 with ⟨rfl, _⟩
      rcases Prod.mk.injEq _ _ _ _ |>.mp hEq2 with ⟨hm, _⟩
      exact hne hm.symm
    have hdisj_union :
        Disjoint ((Finset.Ico 1 n).map f₀)
          ((Finset.Ico 2 n).biUnion fun m ↦ (Finset.Ico 1 m).map (f₁ m)) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_map, Finset.mem_Ico, f₀] at h1
      simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_map, f₁] at h2
      obtain ⟨m₁, _, hEq1⟩ := h1
      obtain ⟨m₂, _, l₂, hl₂, hEq2⟩ := h2
      rcases Prod.mk.injEq _ _ _ _ |>.mp hEq1 with ⟨rfl, rfl⟩
      rcases Prod.mk.injEq _ _ _ _ |>.mp hEq2 with ⟨_, hl0⟩
      omega
    have hnotmem : (0, 0) ∉
        ((Finset.Ico 1 n).map f₀ ∪
          (Finset.Ico 2 n).biUnion fun m ↦ (Finset.Ico 1 m).map (f₁ m)) := by
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_Ico, Finset.mem_biUnion,
        not_or, not_exists, not_and, f₀, f₁]
      refine ⟨fun m hm1 hEq ↦ ?_, fun m hm2 l hl1 hEq ↦ ?_⟩
      · rcases Prod.mk.injEq _ _ _ _ |>.mp hEq with ⟨hm0, _⟩
        omega
      · rcases Prod.mk.injEq _ _ _ _ |>.mp hEq with ⟨hm0, _⟩
        omega
    rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_union hdisj_union, Finset.sum_map,
      Finset.sum_biUnion hdisj_bi]
    simp only [Finset.sum_map, f₀, f₁]
    change π (n, 0, 0) + ((∑ m ∈ Finset.Ico 1 n, π (n, m, 0)) +
      ∑ m ∈ Finset.Ico 2 n, ∑ l ∈ Finset.Ico 1 m, π (n, m, l)) = _
    ring

/-- Total sum decomposition over $\mathbb{N}^3$ for any summable function $\pi$ vanishing outside
`IsValidState3D`. -/
theorem tsum_stateSpace3D_eq {π : ℕ × ℕ × ℕ → ℝ} (hπ_sum : Summable π)
    (hπ_zero : ∀ s, ¬IsValidState3D s → π s = 0) :
    (∑' s : ℕ × ℕ × ℕ, π s) =
      (∑' n : ℕ, π (n + 1, 0, 0)) +
        (∑' n : ℕ, ∑ m ∈ Finset.Ico 1 (n + 2), π (n + 2, m, 0)) +
        (∑' n : ℕ, ∑ m ∈ Finset.Ico 2 (n + 3), ∑ l ∈ Finset.Ico 1 m, π (n + 3, m, l)) := by
  classical
  have hrow : ∀ n : ℕ, Summable (fun ml : ℕ × ℕ ↦ π (n, ml.1, ml.2)) :=
    fun n ↦ hπ_sum.prod_factor n
  have h1 : Summable (fun n : ℕ ↦ ∑' ml : ℕ × ℕ, π (n, ml.1, ml.2)) :=
    hπ_sum.prod
  have htsum : (∑' s : ℕ × ℕ × ℕ, π s) = ∑' n : ℕ, ∑' ml : ℕ × ℕ, π (n, ml.1, ml.2) :=
    hπ_sum.tsum_prod' hrow
  rw [htsum]
  have hsum_tail :
      Summable (fun n : ℕ ↦
        π (n + 1, 0, 0) + (∑ m ∈ Finset.Ico 1 (n + 1), π (n + 1, m, 0)) +
          (∑ m ∈ Finset.Ico 2 (n + 1), ∑ l ∈ Finset.Ico 1 m, π (n + 1, m, l))) := by
    rw [← summable_nat_add_iff 1] at h1
    refine h1.congr fun n ↦ ?_
    rw [tsum_stateSpace3D_fiber hπ_zero]
    simp
  have h0_sum : Summable (fun n : ℕ ↦ π (n + 1, 0, 0)) := by
    have hinj : Function.Injective (fun n : ℕ ↦ (n + 1, (0, 0))) := by
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      omega
    exact hπ_sum.comp_injective hinj
  have h1_sum : Summable (fun n : ℕ ↦ ∑ m ∈ Finset.Ico 1 (n + 1), π (n + 1, m, 0)) := by
    have hsub : ∀ n : ℕ, (∑ m ∈ Finset.Ico 1 (n + 1), π (n + 1, m, 0)) =
        ∑' m : ℕ, if m ∈ Finset.Ico 1 (n + 1) then π (n + 1, m, 0) else 0 := by
      intro n
      rw [tsum_eq_sum (s := Finset.Ico 1 (n + 1))]
      · exact Finset.sum_congr rfl fun m hm ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hm h).symm
      · intro m hm; exact ite_eq_right_iff.mpr fun h ↦ absurd h hm
    have h_pair : Summable (fun p : ℕ × ℕ ↦ π (p.1 + 1, p.2, 0)) := by
      have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2, 0)) := by
        intro a b hab
        simp only [Prod.mk.injEq] at hab
        ext <;> omega
      exact hπ_sum.comp_injective hinj
    have h_abs : Summable (fun p : ℕ × ℕ ↦
        ‖if p.2 ∈ Finset.Ico 1 (p.1 + 1) then π (p.1 + 1, p.2, 0) else 0‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) h_pair.abs
      split_ifs
      · exact le_rfl
      · simp
    have h_prod : Summable (fun p : ℕ × ℕ ↦
        if p.2 ∈ Finset.Ico 1 (p.1 + 1) then π (p.1 + 1, p.2, 0) else 0) :=
      h_abs.of_norm
    refine h_prod.prod.congr fun n ↦ (hsub n).symm
  have h2_sum : Summable (fun n : ℕ ↦
      ∑ m ∈ Finset.Ico 2 (n + 1), ∑ l ∈ Finset.Ico 1 m, π (n + 1, m, l)) := by
    have heq : (fun n : ℕ ↦
        ∑ m ∈ Finset.Ico 2 (n + 1), ∑ l ∈ Finset.Ico 1 m, π (n + 1, m, l)) =
        fun n ↦ (π (n + 1, 0, 0) + (∑ m ∈ Finset.Ico 1 (n + 1), π (n + 1, m, 0)) +
          (∑ m ∈ Finset.Ico 2 (n + 1), ∑ l ∈ Finset.Ico 1 m, π (n + 1, m, l))) -
          (π (n + 1, 0, 0) + (∑ m ∈ Finset.Ico 1 (n + 1), π (n + 1, m, 0))) := by
      ext n; ring
    rw [heq]
    exact hsum_tail.sub (h0_sum.add h1_sum)
  have hzero_fib : (∑' ml : ℕ × ℕ, π (0, ml.1, ml.2)) = 0 := by
    rw [tsum_stateSpace3D_fiber hπ_zero 0]
    simp
  rw [h1.tsum_eq_zero_add, hzero_fib, zero_add]
  have hcongr : (fun n : ℕ ↦ ∑' ml : ℕ × ℕ, π (n + 1, ml.1, ml.2)) =
      fun n : ℕ ↦ π (n + 1, 0, 0) + (∑ m ∈ Finset.Ico 1 (n + 1), π (n + 1, m, 0)) +
        (∑ m ∈ Finset.Ico 2 (n + 1), ∑ l ∈ Finset.Ico 1 m, π (n + 1, m, l)) := by
    ext n
    rw [tsum_stateSpace3D_fiber hπ_zero (n + 1),
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n)]
  rw [hcongr, (h0_sum.add h1_sum).tsum_add h2_sum, h0_sum.tsum_add h1_sum]
  have h1_shift :
      (∑' n : ℕ, ∑ m ∈ Finset.Ico 1 (n + 1), π (n + 1, m, 0)) =
        ∑' n : ℕ, ∑ m ∈ Finset.Ico 1 (n + 2), π (n + 2, m, 0) := by
    rw [h1_sum.tsum_eq_zero_add]
    simp
  have h2_shift :
      (∑' n : ℕ, ∑ m ∈ Finset.Ico 2 (n + 1), ∑ l ∈ Finset.Ico 1 m, π (n + 1, m, l)) =
        ∑' n : ℕ, ∑ m ∈ Finset.Ico 2 (n + 3), ∑ l ∈ Finset.Ico 1 m, π (n + 3, m, l) := by
    rw [← h2_sum.sum_add_tsum_nat_add 2]
    have hz : (∑ i ∈ Finset.range 2,
        ∑ m ∈ Finset.Ico 2 (i + 1), ∑ l ∈ Finset.Ico 1 m, π (i + 1, m, l)) = 0 := by
      simp [Finset.sum_range_succ]
    rw [hz, zero_add]
  rw [h1_shift, h2_shift]

private lemma tsum_eq_tsum_of_injective_of_eq_zero {g : ℕ → ℕ × ℕ × ℕ}
    (hg : Function.Injective g) {f : ℕ × ℕ × ℕ → ℝ}
    (hzero : ∀ s : ℕ × ℕ × ℕ, (s ∈ Set.range g → False) → f s = 0) :
    (∑' s : ℕ × ℕ × ℕ, f s) = ∑' m : ℕ, f (g m) :=
  (hg.tsum_eq fun s hne ↦ by by_contra hs; exact hne (hzero s hs)).symm

private lemma summable_col3_mul {π : ℕ × ℕ × ℕ → ℝ} (hπ_sum : Summable π) (n m l : ℕ)
    (c : ℝ) : Summable (fun k : ℕ ↦ π (k + n, m, l) * c) := by
  have h_inj : Function.Injective (fun k : ℕ ↦ (k + n, m, l)) := by
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    omega
  exact (hπ_sum.comp_injective h_inj).mul_right c

private lemma prod_mk_inj3_ne {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h : a₁ ≠ a₂ ∨ b₁ ≠ b₂ ∨ c₁ ≠ c₂) : (a₁, b₁, c₁) ≠ (a₂, b₂, c₂) := by
  intro hEq
  simp only [Prod.mk.injEq] at hEq
  rcases h with h1 | h2 | h3
  · exact h1 hEq.1
  · exact h2 hEq.2.1
  · exact h3 hEq.2.2

private lemma prod_mk_eq3 {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    (a₁, b₁, c₁) = (a₂, b₂, c₂) := by
  subst ha hb hc; rfl

private lemma transProbBP_of_not_valid {s : ℕ × ℕ × ℕ} (hs : ¬IsValidState3D s)
    (p P₁ P₂ P₃ : ℝ) (t : ℕ × ℕ × ℕ) :
    transProbBP p P₁ P₂ P₃ s t = 0 := by
  rw [isValidState3D_iff] at hs
  rw [transProbBP_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs]

private lemma tsum_mul_transProbBP_nml (p P₁ P₂ P₃ : ℝ) (π : ℕ × ℕ × ℕ → ℝ)
    {n m l : ℕ} (hl : 2 ≤ l) (hlm : l < m) (hmn : m < n) :
    (∑' s : ℕ × ℕ × ℕ, π s * transProbBP p P₁ P₂ P₃ s (n, m, l)) =
      π (n - 1, m - 1, l - 1) * (delta p P₁ P₂ * (1 - P₃)) := by
  have hcongr :
      (fun s : ℕ × ℕ × ℕ ↦ π s * transProbBP p P₁ P₂ P₃ s (n, m, l)) =
        fun s : ℕ × ℕ × ℕ ↦
          if s = (n - 1, m - 1, l - 1) then
            π (n - 1, m - 1, l - 1) * (delta p P₁ P₂ * (1 - P₃))
          else 0 := by
    ext ⟨i, j, r⟩
    rw [transProbBP_def]
    by_cases h : (i, j, r) = (n - 1, m - 1, l - 1)
    · rcases Prod.mk.injEq _ _ _ _ |>.mp h with ⟨rfl, hjr⟩
      rcases Prod.mk.injEq _ _ _ _ |>.mp hjr with ⟨rfl, rfl⟩
      have hnm : (n, m, l) = (n - 1 + 1, m - 1 + 1, l - 1 + 1) := by
        simp only [Prod.mk.injEq]; omega
      simp only [↓reduceIte, show 1 ≤ n - 1 by omega, show m - 1 < n - 1 by omega,
        show l - 1 < m - 1 by omega, show m - 1 ≠ 0 by omega, show l - 1 ≠ 0 by omega,
        Or.inl, and_self, ← hnm, delta_def]
      ring
    · have hne_l : ∀ a b, (n, m, l) ≠ (a, b, 0) :=
        fun _ _ ↦ prod_mk_inj3_ne (Or.inr (Or.inr (by omega)))
      have hne_1 : ∀ a b, (n, m, l) ≠ (a, b, 1) :=
        fun _ _ ↦ prod_mk_inj3_ne (Or.inr (Or.inr (by omega)))
      have hne9 : (n, m, l) ≠ (i + 1, j + 1, r + 1) := by
        intro hEq; simp only [Prod.mk.injEq] at hEq; apply h; simp only [Prod.mk.injEq]; omega
      simp only [h, ↓reduceIte, hne_l, hne_1, hne9]
      split_ifs <;> ring
  rw [hcongr, tsum_ite_eq]

private lemma tsum_mul_transProbBP_nm1 (p P₁ P₂ P₃ : ℝ) (π : ℕ × ℕ × ℕ → ℝ)
    {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    (∑' s : ℕ × ℕ × ℕ, π s * transProbBP p P₁ P₂ P₃ s (n, m, 1)) =
      (∑ j ∈ Finset.range (m - 1), π (n - 1, m - 1, j)) * (eta p P₁ P₂ * (1 - P₃)) := by
  have hne_0 : ∀ a b, (n, m, 1) ≠ (a, b, 0) :=
    fun _ _ ↦ prod_mk_inj3_ne (Or.inr (Or.inr (by decide)))
  have hsupport : ∀ s : ℕ × ℕ × ℕ,
      s ∉ ((Finset.range (m - 1)).image fun j ↦ (n - 1, m - 1, j)) →
      π s * transProbBP p P₁ P₂ P₃ s (n, m, 1) = 0 := by
    intro ⟨i, j, r⟩ hs
    by_cases hval : IsValidState3D (i, j, r)
    · have hval' := (isValidState3D_iff (i, j, r)).mp hval
      dsimp only at hval'
      rw [transProbBP_eq_add_ite hval]
      dsimp only
      by_cases hj0 : j = 0
      · simp [hj0, hne_0]
      · have hne6 : (n, m, 1) ≠ (i + 1, j + 1, 1) := by
          intro hEq
          simp only [Prod.mk.injEq] at hEq
          have hrj : r < j := by rcases hval'.2.2 with h | ⟨h, _⟩ <;> omega
          exact hs (Finset.mem_image.mpr
            ⟨r, Finset.mem_range.mpr (by omega), prod_mk_eq3 (by omega) (by omega) rfl⟩)
        by_cases hr0 : r = 0
        · simp [hj0, hr0, hne_0, hne6]
        · have hne9 : (n, m, 1) ≠ (i + 1, j + 1, r + 1) :=
            prod_mk_inj3_ne (Or.inr (Or.inr (by omega)))
          simp [hj0, hr0, hne_0, hne6, hne9]
    · rw [transProbBP_of_not_valid hval, mul_zero]
  rw [tsum_eq_sum hsupport, Finset.sum_image, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < m - 1 := Finset.mem_range.mp hj
    have hval : IsValidState3D (n - 1, m - 1, j) := by rw [isValidState3D_iff]; dsimp; omega
    have hm0 : m - 1 ≠ 0 := by omega
    have hEq : (n, m, 1) = (n - 1 + 1, m - 1 + 1, 1) :=
      prod_mk_eq3 (by omega) (by omega) rfl
    rw [transProbBP_eq_add_ite hval]
    dsimp only
    by_cases hj0 : j = 0
    · simp only [hm0, hj0, ↓reduceIte, hne_0, ← hEq, eta_def]; ring
    · have hne3 : (n, m, 1) ≠ (n - 1 + 1, m - 1 + 1, j + 1) :=
        prod_mk_inj3_ne (Or.inr (Or.inr (by omega)))
      simp only [hm0, hj0, ↓reduceIte, hne_0, hne3, ← hEq, eta_def]; ring
  · intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    exact hab.2.2

private lemma tsum_mul_transProbBP_nm0 (p P₁ P₂ P₃ : ℝ) {π : ℕ × ℕ × ℕ → ℝ}
    (hπ_sum : Summable π) {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    (∑' s : ℕ × ℕ × ℕ, π s * transProbBP p P₁ P₂ P₃ s (n, m, 0)) =
      π (n - 1, m - 1, 0) * (delta p P₁ P₂ * (1 - P₃)) +
        (∑' k : ℕ, π (k + n, n - 1, m - 1)) * (delta p P₁ P₂ * P₃) := by
  let g : ℕ → ℕ × ℕ × ℕ := fun k ↦ if k = 0 then (n - 1, m - 1, 0) else (k - 1 + n, n - 1, m - 1)
  have hg : Function.Injective g := by
    intro a b hab; dsimp [g] at hab
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
      simp only [ha, hb, ↓reduceIte, Prod.mk.injEq] at hab <;> omega
  have heval_pos : ∀ k : ℕ,
      π (k + n, n - 1, m - 1) * transProbBP p P₁ P₂ P₃ (k + n, n - 1, m - 1) (n, m, 0) =
        π (k + n, n - 1, m - 1) * (delta p P₁ P₂ * P₃) := by
    intro k
    have hval : IsValidState3D (k + n, n - 1, m - 1) := by rw [isValidState3D_iff]; dsimp; omega
    have hn0 : n - 1 ≠ 0 := by omega
    have hm0 : m - 1 ≠ 0 := by omega
    have hne1 : (n, m, 0) ≠ (k + n + 1, n - 1 + 1, m - 1 + 1) :=
      prod_mk_inj3_ne (Or.inr (Or.inr (by omega)))
    have hne2 : (n, m, 0) ≠ (k + n + 1, n - 1 + 1, 1) :=
      prod_mk_inj3_ne (Or.inr (Or.inr (by decide)))
    have hne3 : (n, m, 0) ≠ (n - 1 + 1, 1, 0) :=
      prod_mk_inj3_ne (Or.inr (Or.inl (by omega)))
    have hne4 : (n, m, 0) ≠ (1, 0, 0) :=
      prod_mk_inj3_ne (Or.inr (Or.inl (by omega)))
    have hEq2 : (n, m, 0) = (n - 1 + 1, m - 1 + 1, 0) :=
      prod_mk_eq3 (by omega) (by omega) rfl
    rw [transProbBP_eq_add_ite hval]
    dsimp only
    simp only [hn0, hm0, ↓reduceIte, hne1, hne2, hne3, hne4, ← hEq2, delta_def]
    ring
  rw [tsum_eq_tsum_of_injective_of_eq_zero hg]
  · have hsum_g : Summable (fun k : ℕ ↦ π (g k) * transProbBP p P₁ P₂ P₃ (g k) (n, m, 0)) := by
      rw [← summable_nat_add_iff 1]
      refine (summable_col3_mul hπ_sum n (n - 1) (m - 1) (delta p P₁ P₂ * P₃)).congr fun k ↦ ?_
      dsimp [g]
      exact (heval_pos k).symm
    rw [hsum_g.tsum_eq_zero_add, ← tsum_mul_right]
    congr 1
    · dsimp [g]
      have hval : IsValidState3D (n - 1, m - 1, 0) := by rw [isValidState3D_iff]; dsimp; omega
      have hm0 : m - 1 ≠ 0 := by omega
      have hEq1 : (n, m, 0) = (n - 1 + 1, m - 1 + 1, 0) :=
        prod_mk_eq3 (by omega) (by omega) rfl
      have hne1 : (n, m, 0) ≠ (m - 1 + 1, 0, 0) :=
        prod_mk_inj3_ne (Or.inr (Or.inl (by omega)))
      have hne2 : (n, m, 0) ≠ (n - 1 + 1, m - 1 + 1, 1) :=
        prod_mk_inj3_ne (Or.inr (Or.inr (by decide)))
      have hne3 : (n, m, 0) ≠ (m - 1 + 1, 1, 0) :=
        prod_mk_inj3_ne (Or.inr (Or.inl (by omega)))
      have hne4 : (n, m, 0) ≠ (1, 0, 0) :=
        prod_mk_inj3_ne (Or.inr (Or.inl (by omega)))
      rw [transProbBP_eq_add_ite hval]
      dsimp only
      simp only [hm0, ↓reduceIte, ← hEq1, hne1, hne2, hne3, hne4, delta_def]
      ring
    · refine tsum_congr fun k ↦ ?_
      dsimp [g]
      exact heval_pos k
  · intro ⟨i, j, r⟩ hs
    by_cases hval : IsValidState3D (i, j, r)
    · have hval' := (isValidState3D_iff (i, j, r)).mp hval
      dsimp only at hval'
      rw [transProbBP_eq_add_ite hval]
      dsimp only
      have hne_0 : ∀ a, (n, m, 0) ≠ (a, 0, 0) :=
        fun _ ↦ prod_mk_inj3_ne (Or.inr (Or.inl (by omega)))
      have hne_1 : ∀ a, (n, m, 0) ≠ (a, 1, 0) :=
        fun _ ↦ prod_mk_inj3_ne (Or.inr (Or.inl (by omega)))
      by_cases hj0 : j = 0
      · simp [hj0, hne_0, hne_1]
      · have hne6 : (n, m, 0) ≠ (i + 1, j + 1, 1) :=
          prod_mk_inj3_ne (Or.inr (Or.inr (by decide)))
        by_cases hr0 : r = 0
        · have hne4 : (n, m, 0) ≠ (i + 1, j + 1, 0) := fun hEq ↦ hs ⟨0, by
            simp only [Prod.mk.injEq] at hEq
            dsimp [g]
            exact prod_mk_eq3 (by omega) (by omega) hr0.symm⟩
          simp [hj0, hr0, hne_0, hne_1, hne4, hne6]
        · have hne8 : (n, m, 0) ≠ (i + 1, j + 1, r + 1) :=
            prod_mk_inj3_ne (Or.inr (Or.inr (by omega)))
          have hne9 : (n, m, 0) ≠ (j + 1, r + 1, 0) := fun hEq ↦ hs ⟨i - n + 1, by
            simp only [Prod.mk.injEq] at hEq
            dsimp [g]
            exact prod_mk_eq3 (by omega) (by omega) (by omega)⟩
          simp [hj0, hr0, hne_0, hne_1, hne6, hne8, hne9]
    · rw [transProbBP_of_not_valid hval, mul_zero]

private lemma tsum_mul_transProbBP_n10 (p P₁ P₂ P₃ : ℝ) {π : ℕ × ℕ × ℕ → ℝ}
    (hπ_sum : Summable π) {n : ℕ} (hn : 2 ≤ n) :
    (∑' s : ℕ × ℕ × ℕ, π s * transProbBP p P₁ P₂ P₃ s (n, 1, 0)) =
      π (n - 1, 0, 0) * eta p P₁ P₂ +
        (∑' k : ℕ, ∑ j ∈ Finset.range (n - 1), π (k + n, n - 1, j)) * (eta p P₁ P₂ * P₃) := by
  have hsplit_eq : (∑' s : ℕ × ℕ × ℕ, π s * transProbBP p P₁ P₂ P₃ s (n, 1, 0)) =
      π (n - 1, 0, 0) * eta p P₁ P₂ +
        ∑' k : ℕ, ∑ j ∈ Finset.range (n - 1), π (k + n, n - 1, j) * (eta p P₁ P₂ * P₃) := by
    let e : ℕ × Fin (n - 1) → ℕ × ℕ × ℕ := fun kj ↦ (kj.1 + n, n - 1, kj.2.1)
    let g : Unit ⊕ (ℕ × Fin (n - 1)) → ℕ × ℕ × ℕ := Sum.elim (fun _ ↦ (n - 1, 0, 0)) e
    have hg : Function.Injective g := by
      rintro (_ | ⟨k₁, j₁⟩) (_ | ⟨k₂, j₂⟩) hab
      · rfl
      · simp only [g, Sum.elim_inl, Sum.elim_inr, e, Prod.mk.injEq] at hab; omega
      · simp only [g, Sum.elim_inr, Sum.elim_inl, e, Prod.mk.injEq] at hab; omega
      · simp only [g, Sum.elim_inr, e, Prod.mk.injEq] at hab
        have h1 : k₁ = k₂ := by omega
        have h2 : j₁ = j₂ := Fin.ext (by omega)
        subst h1 h2; rfl
    have hne_0 : ∀ a, (n, 1, 0) ≠ (a, 0, 0) :=
      fun _ ↦ prod_mk_inj3_ne (Or.inr (Or.inl (by decide)))
    have hzero : ∀ s : ℕ × ℕ × ℕ, (s ∈ Set.range g → False) →
        π s * transProbBP p P₁ P₂ P₃ s (n, 1, 0) = 0 := by
      intro ⟨i, j, r⟩ hs
      by_cases hval : IsValidState3D (i, j, r)
      · have hval' := (isValidState3D_iff (i, j, r)).mp hval
        dsimp only at hval'
        rw [transProbBP_eq_add_ite hval]
        dsimp only
        by_cases hj0 : j = 0
        · have hr0 : r = 0 := by rcases hval'.2.2 with h | ⟨_, h⟩ <;> omega
          have hne2 : (n, 1, 0) ≠ (i + 1, 1, 0) := fun hEq ↦ hs ⟨Sum.inl (), by
            simp only [Prod.mk.injEq] at hEq
            dsimp [g]
            exact prod_mk_eq3 (by omega) hj0.symm hr0.symm⟩
          simp [hj0, hne_0, hne2]
        · have hrj : r < j := by rcases hval'.2.2 with h | ⟨h, _⟩ <;> omega
          have hne4 : (n, 1, 0) ≠ (i + 1, j + 1, 0) :=
            prod_mk_inj3_ne (Or.inr (Or.inl (by omega)))
          have hne6 : (n, 1, 0) ≠ (i + 1, j + 1, 1) :=
            prod_mk_inj3_ne (Or.inr (Or.inr (by decide)))
          have hne9 : (n, 1, 0) ≠ (j + 1, 1, 0) := fun hEq ↦ hs ⟨Sum.inr (i - n, ⟨r, by
            simp only [Prod.mk.injEq] at hEq; omega⟩), by
            simp only [Prod.mk.injEq] at hEq
            dsimp [g, e]
            exact prod_mk_eq3 (by omega) (by omega) rfl⟩
          by_cases hr0 : r = 0
          · simp [hj0, hr0, hne_0, hne4, hne6, hne9]
          · have hne7 : (n, 1, 0) ≠ (i + 1, j + 1, r + 1) :=
              prod_mk_inj3_ne (Or.inr (Or.inr (by omega)))
            have hne8 : (n, 1, 0) ≠ (j + 1, r + 1, 0) :=
              prod_mk_inj3_ne (Or.inr (Or.inl (by omega)))
            simp [hj0, hr0, hne_0, hne6, hne7, hne8, hne9]
      · rw [transProbBP_of_not_valid hval, mul_zero]
    have hsum_inr : Summable (fun kj : ℕ × Fin (n - 1) ↦
        π (kj.1 + n, n - 1, kj.2.1) * (eta p P₁ P₂ * P₃)) := by
      have he_inj : Function.Injective e := fun a b hab ↦
        Sum.inr.inj (hg (by simpa [g] using hab))
      exact (hπ_sum.comp_injective he_inj).mul_right _
    have hsum_inl : Summable (fun _ : Unit ↦ π (n - 1, 0, 0) * eta p P₁ P₂) :=
      HasSum.summable (hasSum_fintype _)
    have hsum_range :
        (∑' s : ℕ × ℕ × ℕ, π s * transProbBP p P₁ P₂ P₃ s (n, 1, 0)) =
          (∑' _ : Unit, π (n - 1, 0, 0) * eta p P₁ P₂) +
            ∑' kj : ℕ × Fin (n - 1), π (kj.1 + n, n - 1, kj.2.1) * (eta p P₁ P₂ * P₃) := by
      rw [← (hg.tsum_eq fun s hne ↦ by by_contra hs; exact hne (hzero s hs))]
      have hcongr : (fun x : Unit ⊕ (ℕ × Fin (n - 1)) ↦
          π (g x) * transProbBP p P₁ P₂ P₃ (g x) (n, 1, 0)) =
          Sum.elim (fun _ : Unit ↦ π (n - 1, 0, 0) * eta p P₁ P₂)
            (fun kj : ℕ × Fin (n - 1) ↦
              π (kj.1 + n, n - 1, kj.2.1) * (eta p P₁ P₂ * P₃)) := by
        ext x
        rcases x with _ | ⟨k, j⟩
        · dsimp [g]
          have hval : IsValidState3D (n - 1, 0, 0) := by rw [isValidState3D_iff]; dsimp; omega
          have hEq2 : (n, 1, 0) = (n - 1 + 1, 1, 0) := prod_mk_eq3 (by omega) rfl rfl
          rw [transProbBP_eq_add_ite hval]
          dsimp only
          simp only [↓reduceIte, hne_0, ← hEq2, eta_def]
          ring
        · dsimp [g, e]
          have hjlt : j.1 < n - 1 := j.2
          have hval : IsValidState3D (k + n, n - 1, j.1) := by
            rw [isValidState3D_iff]; dsimp; omega
          have hn0 : n - 1 ≠ 0 := by omega
          have hne3 : (n, 1, 0) ≠ (k + n + 1, n - 1 + 1, 1) :=
            prod_mk_inj3_ne (Or.inr (Or.inr (by decide)))
          have hEq : (n, 1, 0) = (n - 1 + 1, 1, 0) := prod_mk_eq3 (by omega) rfl rfl
          rw [transProbBP_eq_add_ite hval]
          dsimp only
          by_cases hj0 : j.1 = 0
          · have hne1 : (n, 1, 0) ≠ (k + n + 1, n - 1 + 1, 0) :=
              prod_mk_inj3_ne (Or.inr (Or.inl (by omega)))
            simp only [hn0, hj0, ↓reduceIte, hne1, hne_0, hne3, ← hEq, eta_def]
            ring
          · have hne4 : (n, 1, 0) ≠ (k + n + 1, n - 1 + 1, j.1 + 1) :=
              prod_mk_inj3_ne (Or.inr (Or.inr (by omega)))
            have hne5 : (n, 1, 0) ≠ (n - 1 + 1, j.1 + 1, 0) :=
              prod_mk_inj3_ne (Or.inr (Or.inl (by omega)))
            simp only [hn0, hj0, ↓reduceIte, hne4, hne5, hne_0, hne3, ← hEq, eta_def]
            ring
      rw [hcongr]
      exact hsum_inl.tsum_sum hsum_inr
    rw [hsum_range, tsum_fintype, Fintype.sum_unique]
    congr 1
    rw [hsum_inr.tsum_prod' (fun _ ↦ HasSum.summable (hasSum_fintype _))]
    refine tsum_congr fun k ↦ ?_
    dsimp only
    rw [tsum_fintype]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ π (k + n, n - 1, j) * (eta p P₁ P₂ * P₃)) (n - 1)
  rw [hsplit_eq]
  simp_rw [← Finset.sum_mul, tsum_mul_right]

private lemma tsum_mul_transProbBP_n00 (p P₁ P₂ P₃ : ℝ) {π : ℕ × ℕ × ℕ → ℝ}
    (hπ_sum : Summable π) {n : ℕ} (hn : 2 ≤ n) :
    (∑' s : ℕ × ℕ × ℕ, π s * transProbBP p P₁ P₂ P₃ s (n, 0, 0)) =
      π (n - 1, 0, 0) * delta p P₁ P₂ +
        (∑' k : ℕ, π (k + n, n - 1, 0)) * (delta p P₁ P₂ * P₃) := by
  let g : ℕ → ℕ × ℕ × ℕ := fun k ↦ if k = 0 then (n - 1, 0, 0) else (k - 1 + n, n - 1, 0)
  have hg : Function.Injective g := by
    intro a b hab; dsimp [g] at hab
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
      simp only [ha, hb, ↓reduceIte, Prod.mk.injEq] at hab <;> omega
  have hne_pos2 : ∀ a b c, b ≠ 0 → (n, 0, 0) ≠ (a, b, c) :=
    fun _ _ _ hb ↦ prod_mk_inj3_ne (Or.inr (Or.inl hb.symm))
  have hne_100 : (n, 0, 0) ≠ (1, 0, 0) := prod_mk_inj3_ne (Or.inl (by omega))
  have heval_pos : ∀ k : ℕ,
      π (k + n, n - 1, 0) * transProbBP p P₁ P₂ P₃ (k + n, n - 1, 0) (n, 0, 0) =
        π (k + n, n - 1, 0) * (delta p P₁ P₂ * P₃) := by
    intro k
    have hval : IsValidState3D (k + n, n - 1, 0) := by rw [isValidState3D_iff]; dsimp; omega
    have hn0 : n - 1 ≠ 0 := by omega
    have hne1 : (n, 0, 0) ≠ (k + n + 1, n - 1 + 1, 0) :=
      hne_pos2 _ _ _ (by omega)
    have hne2 : (n, 0, 0) ≠ (k + n + 1, n - 1 + 1, 1) :=
      hne_pos2 _ _ _ (by omega)
    have hne3 : (n, 0, 0) ≠ (n - 1 + 1, 1, 0) :=
      hne_pos2 _ _ _ (by decide)
    have hEq2 : (n, 0, 0) = (n - 1 + 1, 0, 0) := prod_mk_eq3 (by omega) rfl rfl
    rw [transProbBP_eq_add_ite hval]
    dsimp only
    simp only [hn0, ↓reduceIte, hne1, hne2, hne3, hne_100, ← hEq2, delta_def]
    ring
  rw [tsum_eq_tsum_of_injective_of_eq_zero hg]
  · have hsum_g : Summable (fun k : ℕ ↦ π (g k) * transProbBP p P₁ P₂ P₃ (g k) (n, 0, 0)) := by
      rw [← summable_nat_add_iff 1]
      refine (summable_col3_mul hπ_sum n (n - 1) 0 (delta p P₁ P₂ * P₃)).congr fun k ↦ ?_
      dsimp [g]
      exact (heval_pos k).symm
    rw [hsum_g.tsum_eq_zero_add, ← tsum_mul_right]
    congr 1
    · dsimp [g]
      have hval : IsValidState3D (n - 1, 0, 0) := by rw [isValidState3D_iff]; dsimp; omega
      have hEq1 : (n, 0, 0) = (n - 1 + 1, 0, 0) := prod_mk_eq3 (by omega) rfl rfl
      have hne1 : (n, 0, 0) ≠ (n - 1 + 1, 1, 0) := hne_pos2 _ _ _ (by decide)
      rw [transProbBP_eq_add_ite hval]
      dsimp only
      simp only [↓reduceIte, ← hEq1, hne1, hne_100, delta_def]
      ring
    · refine tsum_congr fun k ↦ ?_
      dsimp [g]
      exact heval_pos k
  · intro ⟨i, j, r⟩ hs
    by_cases hval : IsValidState3D (i, j, r)
    · have hval' := (isValidState3D_iff (i, j, r)).mp hval
      dsimp only at hval'
      rw [transProbBP_eq_add_ite hval]
      dsimp only
      by_cases hj0 : j = 0
      · have hr0 : r = 0 := by rcases hval'.2.2 with h | ⟨_, h⟩ <;> omega
        have hne1 : (n, 0, 0) ≠ (i + 1, 0, 0) := fun hEq ↦ hs ⟨0, by
          simp only [Prod.mk.injEq] at hEq
          dsimp [g]
          exact prod_mk_eq3 (by omega) hj0.symm hr0.symm⟩
        have hne2 : (n, 0, 0) ≠ (i + 1, 1, 0) := hne_pos2 _ _ _ (by decide)
        simp [hj0, hne1, hne2, hne_100]
      · have hne4 : (n, 0, 0) ≠ (i + 1, j + 1, 0) := hne_pos2 _ _ _ (by omega)
        have hne6 : (n, 0, 0) ≠ (i + 1, j + 1, 1) := hne_pos2 _ _ _ (by omega)
        have hne7 : (n, 0, 0) ≠ (j + 1, 1, 0) := hne_pos2 _ _ _ (by decide)
        by_cases hr0 : r = 0
        · have hne5 : (n, 0, 0) ≠ (j + 1, 0, 0) := fun hEq ↦ hs ⟨i - n + 1, by
            simp only [Prod.mk.injEq] at hEq
            dsimp [g]
            exact prod_mk_eq3 (by omega) (by omega) hr0.symm⟩
          simp [hj0, hr0, hne4, hne5, hne6, hne7, hne_100]
        · have hne8 : (n, 0, 0) ≠ (i + 1, j + 1, r + 1) := hne_pos2 _ _ _ (by omega)
          have hne9 : (n, 0, 0) ≠ (j + 1, r + 1, 0) := hne_pos2 _ _ _ (by omega)
          simp [hj0, hr0, hne6, hne7, hne8, hne9, hne_100]
    · rw [transProbBP_of_not_valid hval, mul_zero]

private lemma tsum_mul_transProbBP_100 (p P₁ P₂ P₃ : ℝ) {π : ℕ × ℕ × ℕ → ℝ}
    (hπ_sum : Summable π) (hπ_zero : ∀ s, ¬IsValidState3D s → π s = 0) :
    (∑' s : ℕ × ℕ × ℕ, π s * transProbBP p P₁ P₂ P₃ s (1, 0, 0)) =
      ((∑' n : ℕ, π (n + 1, 0, 0)) +
        (∑' n : ℕ, ∑ m ∈ Finset.Ico 1 (n + 2), π (n + 2, m, 0)) +
        (∑' n : ℕ, ∑ m ∈ Finset.Ico 2 (n + 3), ∑ l ∈ Finset.Ico 1 m, π (n + 3, m, l))) *
        (p * P₁) := by
  have hcongr : (fun s : ℕ × ℕ × ℕ ↦ π s * transProbBP p P₁ P₂ P₃ s (1, 0, 0)) =
      fun s : ℕ × ℕ × ℕ ↦ π s * (p * P₁) := by
    ext ⟨i, j, r⟩
    by_cases hval : IsValidState3D (i, j, r)
    · have hval' := (isValidState3D_iff (i, j, r)).mp hval
      dsimp only at hval'
      rw [transProbBP_eq_add_ite hval]
      dsimp only
      have hne_fst : ∀ b c, (1, 0, 0) ≠ (i + 1, b, c) :=
        fun _ _ ↦ prod_mk_inj3_ne (Or.inl (by omega))
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte, hne_fst]; ring
      · have hne_j : ∀ b c, (1, 0, 0) ≠ (j + 1, b, c) :=
          fun _ _ ↦ prod_mk_inj3_ne (Or.inl (by omega))
        by_cases hr0 : r = 0 <;> simp only [hj0, hr0, ↓reduceIte, hne_fst, hne_j] <;> ring
    · have hz : π (i, j, r) = 0 := hπ_zero (i, j, r) hval
      simp [hz]
  rw [hcongr, tsum_mul_right, tsum_stateSpace3D_eq hπ_sum hπ_zero]

/-- For any summable distribution $\pi : \mathbb{N}^3 \to \mathbb{R}$ supported on
`IsValidState3D`, the system `IsStationaryBP p P₁ P₂ P₃ π` holds if and only if $\pi$ satisfies
the global Markov balance equations $\pi(t) = \sum_{s \in \mathbb{N}^3} \pi(s) P_{s, t}$ for every
valid state $t \in S_2$. -/
theorem isStationaryBP_iff_markov_balance (p P₁ P₂ P₃ : ℝ) {π : ℕ × ℕ × ℕ → ℝ}
    (hπ_sum : Summable π) (hπ_zero : ∀ s, ¬IsValidState3D s → π s = 0) :
    IsStationaryBP p P₁ P₂ P₃ π ↔
      ∀ t, IsValidState3D t → π t = ∑' s : ℕ × ℕ × ℕ, π s * transProbBP p P₁ P₂ P₃ s t := by
  rw [isStationaryBP_def]
  constructor
  · rintro ⟨_, h1, h2, h3, h4, h5, h6⟩ ⟨n, m, l⟩ ht
    rw [isValidState3D_iff] at ht
    dsimp at ht
    by_cases hm0 : m = 0
    · have hl0 : l = 0 := by rcases ht.2.2 with h | ⟨_, h⟩ <;> omega
      subst hm0 hl0
      by_cases hn1 : n = 1
      · subst hn1
        rw [tsum_mul_transProbBP_100 p P₁ P₂ P₃ hπ_sum hπ_zero, h6]
      · have hn2 : 2 ≤ n := by omega
        rw [tsum_mul_transProbBP_n00 p P₁ P₂ P₃ hπ_sum hn2, h5 n hn2]
    · have hlm : l < m := by rcases ht.2.2 with h | ⟨h, _⟩ <;> omega
      by_cases hm1 : m = 1
      · subst hm1
        have hl0 : l = 0 := by omega
        subst hl0
        have hn2 : 2 ≤ n := by omega
        rw [tsum_mul_transProbBP_n10 p P₁ P₂ P₃ hπ_sum hn2, h4 n hn2]
      · have hm2 : 2 ≤ m := by omega
        have hmn : m < n := ht.2.1
        by_cases hl0 : l = 0
        · subst hl0
          rw [tsum_mul_transProbBP_nm0 p P₁ P₂ P₃ hπ_sum hm2 hmn, h3 n m hm2 hmn]
        · by_cases hl1 : l = 1
          · subst hl1
            rw [tsum_mul_transProbBP_nm1 p P₁ P₂ P₃ π hm2 hmn, h2 n m hm2 hmn]
          · have hl2 : 2 ≤ l := by omega
            rw [tsum_mul_transProbBP_nml p P₁ P₂ P₃ π hl2 hlm hmn, h1 n m l hl2 hlm hmn]
  · intro hbal
    refine ⟨hπ_zero, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n m l hl hlm hmn
      rw [hbal (n, m, l) (by rw [isValidState3D_iff]; dsimp; omega),
        tsum_mul_transProbBP_nml p P₁ P₂ P₃ π hl hlm hmn]
    · intro n m hm hmn
      rw [hbal (n, m, 1) (by rw [isValidState3D_iff]; dsimp; omega),
        tsum_mul_transProbBP_nm1 p P₁ P₂ P₃ π hm hmn]
    · intro n m hm hmn
      rw [hbal (n, m, 0) (by rw [isValidState3D_iff]; dsimp; omega),
        tsum_mul_transProbBP_nm0 p P₁ P₂ P₃ hπ_sum hm hmn]
    · intro n hn
      rw [hbal (n, 1, 0) (by rw [isValidState3D_iff]; dsimp; omega),
        tsum_mul_transProbBP_n10 p P₁ P₂ P₃ hπ_sum hn]
    · intro n hn
      rw [hbal (n, 0, 0) (by rw [isValidState3D_iff]; dsimp; omega),
        tsum_mul_transProbBP_n00 p P₁ P₂ P₃ hπ_sum hn]
    · rw [hbal (1, 0, 0) (by rw [isValidState3D_iff]; dsimp; omega),
        tsum_mul_transProbBP_100 p P₁ P₂ P₃ hπ_sum hπ_zero]

private lemma support_subset_range_state3D {F : ℕ × ℕ × ℕ → ℝ}
    (hF : ∀ s, ¬IsValidState3D s → F s = 0) :
    Function.support F ⊆ Set.range (Subtype.val : State3D → ℕ × ℕ × ℕ) := by
  intro s hs
  rw [Set.mem_range]
  by_cases hv : IsValidState3D s
  · exact ⟨⟨s, hv⟩, rfl⟩
  · exact absurd (hF s hv) hs

private lemma summable_state3D_iff {F : ℕ × ℕ × ℕ → ℝ}
    (hF : ∀ s, ¬IsValidState3D s → F s = 0) :
    Summable (fun s : State3D ↦ F s.1) ↔ Summable F :=
  Subtype.val_injective.summable_iff fun _ hs ↦ by
    by_contra hne
    exact hs (support_subset_range_state3D hF hne)

private lemma tsum_state3D_eq {F : ℕ × ℕ × ℕ → ℝ}
    (hF : ∀ s, ¬IsValidState3D s → F s = 0) :
    (∑' s : State3D, F s.1) = ∑' s : ℕ × ℕ × ℕ, F s :=
  Subtype.val_injective.tsum_eq (support_subset_range_state3D hF)

/-- Canonical equivalence between `(kernelBP ...).Invariant ν` on `State3D` and the six-equation
system `IsStationaryBP` for the singleton mass extension of any finite measure `ν`. -/
theorem invariant_kernelBP_iff_isStationaryBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1) (hP₂₀ : 0 ≤ P₂) (hP₂₁ : P₂ ≤ 1)
    (hP₃₀ : 0 ≤ P₃) (hP₃₁ : P₃ ≤ 1) (ν : Measure State3D) [IsFiniteMeasure ν] :
    (kernelBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).Invariant ν ↔
      IsStationaryBP p P₁ P₂ P₃
        (fun s ↦ if h : IsValidState3D s then ν.real {⟨s, h⟩} else 0) := by
  let π : ℕ × ℕ × ℕ → ℝ := fun s ↦ if h : IsValidState3D s then ν.real {⟨s, h⟩} else 0
  have hπ_zero : ∀ s, ¬IsValidState3D s → π s = 0 := fun s hs ↦ by
    simp only [π, hs, ↓reduceDIte]
  have hcoe : ∀ s : State3D, π s.1 = ν.real {s} := fun ⟨_, hs⟩ ↦ by
    simp only [π, hs, ↓reduceDIte]
  have hπ_sum : Summable π := (summable_state3D_iff hπ_zero).mp (by
    simp_rw [hcoe]
    have h_tsum : (∑' s : State3D, ν {s}) = ν Set.univ := by
      simpa using Measure.tsum_indicator_apply_singleton ν Set.univ MeasurableSet.univ
    exact ENNReal.summable_toReal (by rw [h_tsum]; exact measure_ne_top ν Set.univ))
  change (kernelBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).Invariant ν ↔
    IsStationaryBP p P₁ P₂ P₃ π
  rw [kernelBP_def, invariant_innovationKernel_iff_tsum,
    isStationaryBP_iff_markov_balance p P₁ P₂ P₃ hπ_sum hπ_zero]
  constructor
  · intro h t ht
    have hbal := h ⟨t, ht⟩
    simp_rw [innovationTransition_stepBP_eq_transProbBP, ← hcoe] at hbal
    rw [tsum_state3D_eq (F := fun x ↦ π x * transProbBP p P₁ P₂ P₃ x t)
      (fun x hx ↦ by rw [hπ_zero x hx, zero_mul])] at hbal
    exact hbal.symm
  · intro h ⟨t, ht⟩
    simp_rw [innovationTransition_stepBP_eq_transProbBP, ← hcoe]
    rw [tsum_state3D_eq (F := fun x ↦ π x * transProbBP p P₁ P₂ P₃ x t)
      (fun x hx ↦ by rw [hπ_zero x hx, zero_mul])]
    exact (h t ht).symm

/-- Shift-invariance of the canonical Markov path law `markovChainLaw ν (kernelBP ...)` is
equivalent to `(kernelBP ...).Invariant ν`. -/
theorem measurePreserving_shift_markovChainLaw_kernelBP_iff {p P₁ P₂ P₃ : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1) (hP₂₀ : 0 ≤ P₂) (hP₂₁ : P₂ ≤ 1)
    (hP₃₀ : 0 ≤ P₃) (hP₃₁ : P₃ ≤ 1) (ν : Measure State3D) [IsFiniteMeasure ν] :
    MeasurePreserving (shift State3D)
        (markovChainLaw ν (kernelBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁))
        (markovChainLaw ν (kernelBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)) ↔
      (kernelBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).Invariant ν :=
  Measure.measurePreserving_shift_markovChainLaw_iff ν _

end Papers.arxiv_2107_01833

end
