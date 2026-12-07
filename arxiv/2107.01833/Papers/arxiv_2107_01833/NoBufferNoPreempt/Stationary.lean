module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jixiang Zhang and Yinfei Xu, "Age of Information in Relay-Assisted Status Updating Systems",
arXiv:2107.01833 (v2), https://arxiv.org/abs/2107.01833. Original paper copyright (c) 2021 Jixiang
Zhang and Yinfei Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2107_01833.Defs
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Stationary Markov Chain Without Relay Buffer and Without Preemption ($AoI_{NB}^{NP}$)

This module formalizes the two-dimensional Age of Information Markov chain $AoI_{NB}^{NP}$ for the
single-relay status updating system without a relay buffer and without packet preemption in
Section III-B (Tables III–IV, Theorems 4–5, Equations (6)–(10)) and Appendix C (Equations (55)–(62))
of Jixiang Zhang and Yinfei Xu, "Age of Information in Relay-Assisted Status Updating Systems"
(`arXiv:2107.01833v2`), under standard Lean axioms:

1. Microscopic one-slot age-state transition `nextStateNBNP` and valid-state step `stepNBNP` on
   `State2D`, transition weights `transProbNBNP`, row-stochasticity, agreement with
   `ProbabilityTheory.innovationTransition`, and the canonical Markov kernel
   `kernelNBNP : Kernel State2D State2D`.
2. The stationary balance system `IsStationaryNBNP`, global Markov balance equivalence
   (`isStationaryNBNP_iff_markov_balance`), and bridges to `ProbabilityTheory.Kernel.Invariant` and
   shift-invariance of `TauCeti.Probability.markovChainLaw`.
3. Resonance-free stationary distribution `piNBNP` (via `sumZeroNBNP` and the finite homogeneous
   convolution `piNBNPZero` from Appendix C, Equations (56) and (60)), unconditional positivity,
   normalization, stationarity, and uniqueness across all $(p, P_1, P_2, P_3) \in (0, 1)^4$
   (including the resonant regime $\delta = (1 - p P_1)(1 - P_3)$), together with the canonical
   invariant probability mass function `stationaryPMFNBNP : PMF State2D` and uniqueness
   `eq_stationaryPMFNBNP_of_invariant`.
4. Non-resonant closed forms (`piNBNP_zero`, `piNBNP_pos_right`, `sum_piNBNP_Ico`) with
   coefficients `beta1NBNP` and `beta2NBNP`, resonant closed forms (`piNBNP_zero_resonant`,
   `piNBNP_pos_right_resonant`), and counterexamples documenting Equation (8) and resonant
   Equation (7).

## Main declarations

* Microscopic transitions and canonical Markov kernel:
  `nextStateNBNP`, `isValidState2D_nextStateNBNP`, `stepNBNP`, `stepNBNP_coe`, `transProbNBNP`,
  `transProbNBNP_eq_sum_channelOutcomeProb`, `hasSum_transProbNBNP`, `tsum_transProbNBNP`,
  `innovationTransition_stepNBNP_eq_transProbNBNP`, `kernelNBNP`, `instIsMarkovKernelNBNP`,
  `kernelNBNP_real_singleton`.
* Stationary equations and `Kernel.Invariant` / `markovChainLaw` equivalences:
  `IsStationaryNBNP`, `isStationaryNBNP_iff_markov_balance`,
  `invariant_kernelNBNP_iff_isStationaryNBNP`,
  `measurePreserving_shift_markovChainLaw_kernelNBNP_iff`.
* Resonance-free stationary distribution, canonical `PMF`, and closed forms:
  `sumZeroNBNP`, `piNBNPZero`, `piNBNP`, `beta2NBNP`, `beta1NBNP`, `beta1NBNP_add_beta2NBNP`,
  `piNBNP_of_le`, `piNBNP_one_zero`, `piNBNP_eq_mul_pow`, `piNBNPZero_succ`, `piNBNP_pos`,
  `hasSum_piNBNP_zero`, `tsum_piNBNP_zero`, `hasSum_sum_piNBNP_Ico`, `total_sum_piNBNP`,
  `hasSum_piNBNP_state2D`, `isStationaryNBNP_piNBNP`, `eq_piNBNP_of_isStationaryNBNP`,
  `stationaryPMFNBNP`, `invariant_kernelNBNP_stationaryPMFNBNP`,
  `eq_stationaryPMFNBNP_of_invariant`, `piNBNP_zero`, `piNBNP_pos_right`, `sum_piNBNP_Ico`,
  `piNBNP_zero_resonant`, `piNBNP_pos_right_resonant`.
* Discrepancy witnesses for Equations (7) and (8):
  `piNBNPEq8Literal`, `piNBNPEq8Literal_ne_piNBNP_benchmark`,
  `piNBNPEq8Literal_not_stationary_benchmark`,
  `delta_eq_resonant_benchmark`, `not_exists_eq7_geometric_nbnp_resonant`.

## Source correspondence

* Section III-B, Table III: `nextStateNBNP`, `isValidState2D_nextStateNBNP`,
  `stepNBNP`.
* Section III-B, Table IV: `transProbNBNP`,
  `transProbNBNP_eq_sum_channelOutcomeProb`, `hasSum_transProbNBNP`, `tsum_transProbNBNP`,
  `innovationTransition_stepNBNP_eq_transProbNBNP`, `kernelNBNP`.
* Section III-B, Theorem 4, Equation (6): `IsStationaryNBNP`,
  `isStationaryNBNP_iff_markov_balance`, `invariant_kernelNBNP_iff_isStationaryNBNP`,
  `measurePreserving_shift_markovChainLaw_kernelNBNP_iff`.
* Section III-B, Theorem 5, Equations (7)–(10) and Appendix C, Equations (55)–(62):
  `sumZeroNBNP`, `piNBNPZero`, `piNBNP`, `beta2NBNP`, `beta1NBNP`, `piNBNP_eq_mul_pow`,
  `piNBNPZero_succ`, `piNBNP_pos`, `hasSum_piNBNP_zero`, `total_sum_piNBNP`,
  `hasSum_piNBNP_state2D`, `isStationaryNBNP_piNBNP`, `eq_piNBNP_of_isStationaryNBNP`,
  `stationaryPMFNBNP`, `invariant_kernelNBNP_stationaryPMFNBNP`,
  `eq_stationaryPMFNBNP_of_invariant`, `piNBNP_zero`, `piNBNP_pos_right`,
  `piNBNP_zero_resonant`, `piNBNP_pos_right_resonant`.

## Formalization Notes

* In `arXiv:2107.01833v2`, Section III-B, Theorem 5, Equation (8) prints
  $\frac{(1 - p P_1)(1 - P_3)^{m - 1}}{\delta}$ inside $\pi_{(n, m)}$ for $n > m \ge 1$, whereas
  Appendix C, Equation (62) derives $\left(\frac{(1 - p P_1)(1 - P_3)}{\delta}\right)^{m - 1}$.
  `piNBNPEq8Literal_ne_piNBNP_benchmark` and `piNBNPEq8Literal_not_stationary_benchmark` verify at
  $(p, P_1, P_2, P_3) = (2/5, 1/4, 1/3, 1/3)$ and $(n, m) = (4, 3)$ that the literal Equation (8)
  expression differs from the unique stationary distribution and violates Equation (6).
* In `arXiv:2107.01833v2`, Section III-B, Theorem 5, Equations (7)–(10) and Appendix C,
  Equation (60) divide by $(1 - p P_1)(1 - P_3) - \delta$ without noting the non-resonance
  condition $\delta \ne (1 - p P_1)(1 - P_3)$. `piNBNP` is defined via the pre-division convolution
  in Appendix C, Equations (56) and (60), so stationarity and uniqueness hold on all of $(0, 1)^4$;
  `not_exists_eq7_geometric_nbnp_resonant` shows at $(4/7, 1/8, 1/2, 7/26)$
  ($0 < P_1 < P_3 < P_2 < 1$) that no real $(b_1, b_2)$ represents $\pi_{(n, 0)}$ in the pure
  two-exponential form of Equation (7).
-/

public section

namespace Papers.arxiv_2107_01833

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### Microscopic Transitions and Canonical Markov Kernel -/

/-- Microscopic one-slot age-state transition map on `(n, m) ∈ ℕ × ℕ` for the single-relay system
without relay buffer and without relay preemption, driven by `(A, T_sd, T_sR, T_Rd)`. -/
def nextStateNBNP (s : ℕ × ℕ) (A T_sd T_sR T_Rd : Bool) : ℕ × ℕ :=
  if s.2 = 0 then
    if !A then (s.1 + 1, 0)
    else if T_sd then (1, 0)
    else if T_sR then (s.1 + 1, 1)
    else (s.1 + 1, 0)
  else
    if !A then (if T_Rd then (s.2 + 1, 0) else (s.1 + 1, s.2 + 1))
    else if T_sd then (1, 0)
    else (if T_Rd then (s.2 + 1, 0) else (s.1 + 1, s.2 + 1))

/-- Definitional unfolding of `nextStateNBNP`. -/
lemma nextStateNBNP_def (s : ℕ × ℕ) (A T_sd T_sR T_Rd : Bool) :
    nextStateNBNP s A T_sd T_sR T_Rd =
      if s.2 = 0 then
        if !A then (s.1 + 1, 0) else if T_sd then (1, 0)
        else if T_sR then (s.1 + 1, 1) else (s.1 + 1, 0)
      else
        if !A then (if T_Rd then (s.2 + 1, 0) else (s.1 + 1, s.2 + 1))
        else if T_sd then (1, 0)
        else (if T_Rd then (s.2 + 1, 0) else (s.1 + 1, s.2 + 1)) := by rfl

/-- `nextStateNBNP` preserves the valid two-dimensional state space `IsValidState2D` (`m < n`). -/
theorem isValidState2D_nextStateNBNP {s : ℕ × ℕ} (hs : IsValidState2D s)
    (A T_sd T_sR T_Rd : Bool) : IsValidState2D (nextStateNBNP s A T_sd T_sR T_Rd) := by
  rw [isValidState2D_iff] at hs ⊢; unfold nextStateNBNP; split_ifs <;> simp <;> omega

/-- Bundled one-slot microscopic transition step on `State2D`. -/
def stepNBNP (s : State2D) (x : Bool × Bool × Bool × Bool) : State2D :=
  ⟨nextStateNBNP s.1 x.1 x.2.1 x.2.2.1 x.2.2.2,
    isValidState2D_nextStateNBNP s.2 x.1 x.2.1 x.2.2.1 x.2.2.2⟩

/-- Definitional unfolding of `stepNBNP`. -/
lemma stepNBNP_def (s : State2D) (x : Bool × Bool × Bool × Bool) :
    stepNBNP s x = ⟨nextStateNBNP s.1 x.1 x.2.1 x.2.2.1 x.2.2.2,
      isValidState2D_nextStateNBNP s.2 x.1 x.2.1 x.2.2.1 x.2.2.2⟩ := by rfl

/-- Underlying pair coordinates of `stepNBNP`. -/
@[simp, grind =]
lemma stepNBNP_coe (s : State2D) (x : Bool × Bool × Bool × Bool) :
    (stepNBNP s x : ℕ × ℕ) = nextStateNBNP s.1 x.1 x.2.1 x.2.2.1 x.2.2.2 := by rfl

/-- One-step Markov transition probability weight `P(s → t)` on `ℕ × ℕ` for the single-relay
system without buffer and without preemption with parameters `(p, P₁, P₂, P₃)`. -/
def transProbNBNP (p P₁ P₂ P₃ : ℝ) (s t : ℕ × ℕ) : ℝ :=
  if s.2 < s.1 then
    if s.2 = 0 then
      if t = (s.1 + 1, 0) then (1 - p) + p * (1 - P₁) * (1 - P₂)
      else if t = (s.1 + 1, 1) then p * (1 - P₁) * P₂
      else if t = (1, 0) then p * P₁
      else 0
    else
      if t = (s.1 + 1, s.2 + 1) then (1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₃)
      else if t = (s.2 + 1, 0) then (1 - p) * P₃ + p * (1 - P₁) * P₃
      else if t = (1, 0) then p * P₁
      else 0
  else 0

/-- Definitional unfolding of `transProbNBNP`. -/
lemma transProbNBNP_def (p P₁ P₂ P₃ : ℝ) (s t : ℕ × ℕ) :
    transProbNBNP p P₁ P₂ P₃ s t =
      if s.2 < s.1 then
        if s.2 = 0 then
          if t = (s.1 + 1, 0) then (1 - p) + p * (1 - P₁) * (1 - P₂)
          else if t = (s.1 + 1, 1) then p * (1 - P₁) * P₂
          else if t = (1, 0) then p * P₁ else 0
        else
          if t = (s.1 + 1, s.2 + 1) then (1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₃)
          else if t = (s.2 + 1, 0) then (1 - p) * P₃ + p * (1 - P₁) * P₃
          else if t = (1, 0) then p * P₁ else 0
      else 0 := by rfl

/-- For every valid state `s` (`s.2 < s.1`) and target state `t`, `transProbNBNP p P₁ P₂ P₃ s t`
equals the total probability of all Boolean channel outcomes mapping `s` to `t`. -/
theorem transProbNBNP_eq_sum_channelOutcomeProb (p P₁ P₂ P₃ : ℝ) {s : ℕ × ℕ}
    (hs : IsValidState2D s) (t : ℕ × ℕ) :
    transProbNBNP p P₁ P₂ P₃ s t =
      ∑ x : Bool × Bool × Bool × Bool with nextStateNBNP s x.1 x.2.1 x.2.2.1 x.2.2.2 = t,
        channelOutcomeProb p P₁ P₂ P₃ x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [isValidState2D_iff] at hs; rw [Finset.sum_filter]; unfold transProbNBNP nextStateNBNP
  simp only [channelOutcomeProb_def, hs, ↓reduceIte]
  by_cases hs2 : s.2 = 0
  · simp only [hs2, ↓reduceIte, Fintype.sum_prod_type, Fintype.sum_bool,
      Bool.not_true, Bool.not_false, Bool.false_eq_true]
    by_cases ht1 : t = (s.1 + 1, 0)
    · subst ht1
      simp only [show ¬((1, 0) = (s.1 + 1, 0)) by simp; omega,
        show ¬((s.1 + 1, 1) = (s.1 + 1, 0)) by simp, ↓reduceIte]; ring
    · by_cases ht2 : t = (s.1 + 1, 1)
      · subst ht2
        simp only [show ¬((s.1 + 1, 1) = (s.1 + 1, 0)) by simp,
          show ¬((s.1 + 1, 0) = (s.1 + 1, 1)) by simp,
          show ¬((1, 0) = (s.1 + 1, 1)) by simp, ↓reduceIte]; ring
      · by_cases ht3 : t = (1, 0)
        · subst ht3
          simp only [show ¬((1, 0) = (s.1 + 1, 0)) by simp; omega,
            show ¬((1, 0) = (s.1 + 1, 1)) by simp,
            show ¬((s.1 + 1, 0) = (1, 0)) by simp; omega,
            show ¬((s.1 + 1, 1) = (1, 0)) by simp, ↓reduceIte]; ring
        · simp [ht1, ht2, ht3, Ne.symm ht1, Ne.symm ht2, Ne.symm ht3]
  · simp only [hs2, ↓reduceIte, Fintype.sum_prod_type, Fintype.sum_bool,
      Bool.not_true, Bool.not_false, Bool.false_eq_true]
    by_cases ht1 : t = (s.1 + 1, s.2 + 1)
    · subst ht1
      simp only [show ¬((1, 0) = (s.1 + 1, s.2 + 1)) by simp,
        show ¬((s.2 + 1, 0) = (s.1 + 1, s.2 + 1)) by simp, ↓reduceIte]; ring
    · by_cases ht2 : t = (s.2 + 1, 0)
      · subst ht2
        simp only [show ¬((s.2 + 1, 0) = (s.1 + 1, s.2 + 1)) by simp,
          show ¬((s.1 + 1, s.2 + 1) = (s.2 + 1, 0)) by simp,
          show ¬((1, 0) = (s.2 + 1, 0)) by simp; omega, ↓reduceIte]; ring
      · by_cases ht3 : t = (1, 0)
        · subst ht3
          simp only [show ¬((1, 0) = (s.1 + 1, s.2 + 1)) by simp,
            show ¬((1, 0) = (s.2 + 1, 0)) by simp; omega,
            show ¬((s.1 + 1, s.2 + 1) = (1, 0)) by simp,
            show ¬((s.2 + 1, 0) = (1, 0)) by simp; omega, ↓reduceIte]; ring
        · simp [ht1, ht2, ht3, Ne.symm ht1, Ne.symm ht2, Ne.symm ht3]

/-- Out of any valid state `s` (`s.2 < s.1`), `transProbNBNP p P₁ P₂ P₃ s` sums to `1`. -/
theorem hasSum_transProbNBNP (p P₁ P₂ P₃ : ℝ) {s : ℕ × ℕ} (hs : IsValidState2D s) :
    HasSum (transProbNBNP p P₁ P₂ P₃ s) 1 := by
  rw [isValidState2D_iff] at hs
  by_cases hs2 : s.2 = 0
  · have hsum :=
      ((hasSum_ite_eq (s.1 + 1, 0) ((1 - p) + p * (1 - P₁) * (1 - P₂))).add
        (hasSum_ite_eq (s.1 + 1, 1) (p * (1 - P₁) * P₂))).add (hasSum_ite_eq (1, 0) (p * P₁))
    rw [show (1 - p) + p * (1 - P₁) * (1 - P₂) + p * (1 - P₁) * P₂ + p * P₁ = 1 by ring] at hsum
    refine hsum.congr_fun fun t ↦ ?_
    unfold transProbNBNP; simp only [hs, ↓reduceIte]; simp only [hs2, ↓reduceIte]
    by_cases ht1 : t = (s.1 + 1, 0)
    · subst ht1; simp [show ¬((s.1 + 1, 0) = (s.1 + 1, 1)) by simp,
        show ¬((s.1 + 1, 0) = (1, 0)) by simp; omega]
    · by_cases ht2 : t = (s.1 + 1, 1)
      · subst ht2; simp [ht1, show ¬((s.1 + 1, 1) = (1, 0)) by simp]
      · by_cases ht3 : t = (1, 0)
        · subst ht3; simp [ht1, ht2]
        · simp [ht1, ht2, ht3]
  · have hsum :=
      ((hasSum_ite_eq (s.1 + 1, s.2 + 1) ((1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₃))).add
        (hasSum_ite_eq (s.2 + 1, 0) ((1 - p) * P₃ + p * (1 - P₁) * P₃))).add
        (hasSum_ite_eq (1, 0) (p * P₁))
    rw [show (1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₃) +
        ((1 - p) * P₃ + p * (1 - P₁) * P₃) + p * P₁ = 1 by ring] at hsum
    refine hsum.congr_fun fun t ↦ ?_
    unfold transProbNBNP; simp only [hs, ↓reduceIte]; simp only [hs2, ↓reduceIte]
    by_cases ht1 : t = (s.1 + 1, s.2 + 1)
    · subst ht1; simp [show ¬((s.1 + 1, s.2 + 1) = (s.2 + 1, 0)) by simp,
        show ¬((s.1 + 1, s.2 + 1) = (1, 0)) by simp]
    · by_cases ht2 : t = (s.2 + 1, 0)
      · subst ht2; simp [ht1, show ¬((s.2 + 1, 0) = (1, 0)) by simp; omega]
      · by_cases ht3 : t = (1, 0)
        · subst ht3; simp [ht1, ht2]
        · simp [ht1, ht2, ht3]

/-- `tsum` version of `hasSum_transProbNBNP`. -/
theorem tsum_transProbNBNP (p P₁ P₂ P₃ : ℝ) {s : ℕ × ℕ} (hs : IsValidState2D s) :
    (∑' t : ℕ × ℕ, transProbNBNP p P₁ P₂ P₃ s t) = 1 :=
  (hasSum_transProbNBNP p P₁ P₂ P₃ hs).tsum_eq

/-- Agreement between `ProbabilityTheory.innovationTransition` for `stepNBNP` on `State2D` and
`transProbNBNP` on the underlying `ℕ × ℕ` coordinates. -/
theorem innovationTransition_stepNBNP_eq_transProbNBNP (p P₁ P₂ P₃ : ℝ) (s t : State2D) :
    innovationTransition stepNBNP (channelOutcomeWeight p P₁ P₂ P₃) s t =
      transProbNBNP p P₁ P₂ P₃ s.1 t.1 := by
  rw [innovationTransition_eq_sum_ite, transProbNBNP_eq_sum_channelOutcomeProb p P₁ P₂ P₃ s.2 t.1,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by
    simp only [Subtype.ext_iff, stepNBNP_coe, channelOutcomeWeight_apply]

/-- Canonical countable-state Markov transition kernel on `State2D` for the single-relay system
without relay buffer and without preemption. -/
noncomputable def kernelNBNP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1) (hP₂₀ : 0 ≤ P₂) (hP₂₁ : P₂ ≤ 1)
    (hP₃₀ : 0 ≤ P₃) (hP₃₁ : P₃ ≤ 1) : Kernel State2D State2D :=
  innovationKernel stepNBNP (channelOutcomeWeight p P₁ P₂ P₃)
    (channelOutcomeWeightsValid hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)

/-- Definitional unfolding of `kernelNBNP`. -/
lemma kernelNBNP_def {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1) (hP₂₀ : 0 ≤ P₂) (hP₂₁ : P₂ ≤ 1)
    (hP₃₀ : 0 ≤ P₃) (hP₃₁ : P₃ ≤ 1) :
    kernelNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ =
      innovationKernel stepNBNP (channelOutcomeWeight p P₁ P₂ P₃)
        (channelOutcomeWeightsValid hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁) := by rfl

/-- `kernelNBNP` is a Markov kernel on `State2D`. -/
instance instIsMarkovKernelNBNP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1) (hP₂₀ : 0 ≤ P₂) (hP₂₁ : P₂ ≤ 1)
    (hP₃₀ : 0 ≤ P₃) (hP₃₁ : P₃ ≤ 1) :
    IsMarkovKernel (kernelNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁) :=
  inferInstanceAs (IsMarkovKernel (innovationKernel _ _ _))

/-- Real singleton transition mass of `kernelNBNP` at `(s, {t})`. -/
@[simp, grind =]
lemma kernelNBNP_real_singleton {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1) (hP₂₀ : 0 ≤ P₂) (hP₂₁ : P₂ ≤ 1)
    (hP₃₀ : 0 ≤ P₃) (hP₃₁ : P₃ ≤ 1) (s t : State2D) :
    (kernelNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ s).real {t} =
      transProbNBNP p P₁ P₂ P₃ s.1 t.1 := by
  rw [kernelNBNP_def, innovationKernel_real_singleton,
    innovationTransition_stepNBNP_eq_transProbNBNP]

/-! ### Stationary Balance Equations and `Kernel.Invariant` / `markovChainLaw` Equivalence -/

/-- Stationary distribution predicate for the non-preemptive bufferless single-relay Markov chain,
encoding support on `{(n, m) : m < n}` together with the four stationary balance equations. -/
def IsStationaryNBNP (p P₁ P₂ P₃ : ℝ) (π : ℕ × ℕ → ℝ) : Prop :=
  (∀ n m, n ≤ m → π (n, m) = 0) ∧
  (∀ n m, 2 ≤ m → m < n →
    π (n, m) = π (n - 1, m - 1) * ((1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₃))) ∧
  (∀ n, 2 ≤ n → π (n, 1) = π (n - 1, 0) * (p * (1 - P₁) * P₂)) ∧
  (∀ n, 2 ≤ n →
    π (n, 0) = π (n - 1, 0) * ((1 - p) + p * (1 - P₁) * (1 - P₂)) +
      (∑' k : ℕ, π (k + n, n - 1)) * ((1 - p) * P₃ + p * (1 - P₁) * P₃)) ∧
  π (1, 0) = ((∑' n : ℕ, π (n + 1, 0)) +
    (∑' n : ℕ, ∑ m ∈ Finset.Ico 1 (n + 2), π (n + 2, m))) * (p * P₁)

/-- Definitional unfolding of `IsStationaryNBNP`. -/
lemma isStationaryNBNP_def (p P₁ P₂ P₃ : ℝ) (π : ℕ × ℕ → ℝ) :
    IsStationaryNBNP p P₁ P₂ P₃ π ↔
      (∀ n m, n ≤ m → π (n, m) = 0) ∧
      (∀ n m, 2 ≤ m → m < n →
        π (n, m) = π (n - 1, m - 1) * ((1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₃))) ∧
      (∀ n, 2 ≤ n → π (n, 1) = π (n - 1, 0) * (p * (1 - P₁) * P₂)) ∧
      (∀ n, 2 ≤ n →
        π (n, 0) = π (n - 1, 0) * ((1 - p) + p * (1 - P₁) * (1 - P₂)) +
          (∑' k : ℕ, π (k + n, n - 1)) * ((1 - p) * P₃ + p * (1 - P₁) * P₃)) ∧
      π (1, 0) = ((∑' n : ℕ, π (n + 1, 0)) +
        (∑' n : ℕ, ∑ m ∈ Finset.Ico 1 (n + 2), π (n + 2, m))) * (p * P₁) := by rfl

private lemma support_subset_range_state2D {F : ℕ × ℕ → ℝ} (hF : ∀ n m, n ≤ m → F (n, m) = 0) :
    Function.support F ⊆ Set.range (Subtype.val : State2D → ℕ × ℕ) := by
  rintro ⟨n, m⟩ hx; rw [Set.mem_range]
  have hlt : IsValidState2D (n, m) := by
    rw [isValidState2D_iff]; by_contra hnot; exact hx (hF n m (not_lt.mp hnot))
  exact ⟨⟨(n, m), hlt⟩, rfl⟩

private lemma hasSum_state2D_iff {F : ℕ × ℕ → ℝ} (hF : ∀ n m, n ≤ m → F (n, m) = 0) {a : ℝ} :
    HasSum (fun s : State2D ↦ F s.1) a ↔ HasSum F a :=
  Subtype.val_injective.hasSum_iff fun _ hs ↦ by
    by_contra hne; exact hs (support_subset_range_state2D hF hne)

private lemma summable_state2D_iff {F : ℕ × ℕ → ℝ} (hF : ∀ n m, n ≤ m → F (n, m) = 0) :
    Summable (fun s : State2D ↦ F s.1) ↔ Summable F :=
  Subtype.val_injective.summable_iff fun _ hs ↦ by
    by_contra hne; exact hs (support_subset_range_state2D hF hne)

private lemma tsum_state2D_eq {F : ℕ × ℕ → ℝ} (hF : ∀ n m, n ≤ m → F (n, m) = 0) :
    (∑' s : State2D, F s.1) = ∑' s : ℕ × ℕ, F s :=
  Subtype.val_injective.tsum_eq (support_subset_range_state2D hF)

private lemma tsum_mul_transProbNBNP_of_two_le (p P₁ P₂ P₃ : ℝ) (π : ℕ × ℕ → ℝ)
    {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    (∑' s : ℕ × ℕ, π s * transProbNBNP p P₁ P₂ P₃ s (n, m)) =
      π (n - 1, m - 1) * ((1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₃)) := by
  refine ((hasSum_ite_eq (n - 1, m - 1)
    (π (n - 1, m - 1) * ((1 - p) * (1 - P₃) + p * (1 - P₁) * (1 - P₃)))).congr_fun
    fun s ↦ ?_).tsum_eq
  unfold transProbNBNP
  by_cases hs : s = (n - 1, m - 1)
  · subst hs; simp [show m - 1 < n - 1 by omega, show m - 1 ≠ 0 by omega,
      show (n, m) = (n - 1 + 1, m - 1 + 1) by ext <;> simp <;> omega]
  · simp only [hs, ↓reduceIte]
    have h1 : (n, m) ≠ (s.1 + 1, 0) := by intro h; have := congrArg Prod.snd h; dsimp at this; omega
    have h2 : (n, m) ≠ (s.1 + 1, 1) := by intro h; have := congrArg Prod.snd h; dsimp at this; omega
    have h3 : (n, m) ≠ (1, 0) := by intro h; have := congrArg Prod.snd h; dsimp at this; omega
    have h4 : (n, m) ≠ (s.2 + 1, 0) := by intro h; have := congrArg Prod.snd h; dsimp at this; omega
    have h5 : (n, m) ≠ (s.1 + 1, s.2 + 1) := by
      intro h; apply hs; ext
      · have := congrArg Prod.fst h; dsimp at this; omega
      · have := congrArg Prod.snd h; dsimp at this; omega
    simp [h1, h2, h3, h4, h5]

private lemma tsum_mul_transProbNBNP_one (p P₁ P₂ P₃ : ℝ) (π : ℕ × ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (∑' s : ℕ × ℕ, π s * transProbNBNP p P₁ P₂ P₃ s (n, 1)) =
      π (n - 1, 0) * (p * (1 - P₁) * P₂) := by
  refine ((hasSum_ite_eq (n - 1, 0) (π (n - 1, 0) * (p * (1 - P₁) * P₂))).congr_fun
    fun s ↦ ?_).tsum_eq
  unfold transProbNBNP
  by_cases hs : s = (n - 1, 0)
  · subst hs; simp [show 0 < n - 1 by omega, show (n, 1) = (n - 1 + 1, 1) by ext <;> simp; omega]
  · simp only [hs, ↓reduceIte]
    by_cases hs2 : s.2 = 0
    · have h4 : (n, 1) ≠ (s.1 + 1, 1) := by
        intro h; apply hs; ext
        · have := congrArg Prod.fst h; dsimp at this; omega
        · exact hs2
      simp [hs2, h4]
    · have h5 : (n, 1) ≠ (s.1 + 1, s.2 + 1) := by
        intro h; have := congrArg Prod.snd h; dsimp at this; omega
      simp [hs2, h5]

private lemma tsum_mul_transProbNBNP_zero (p P₁ P₂ P₃ : ℝ) (π : ℕ × ℕ → ℝ)
    (hπ_sum : Summable π) {n : ℕ} (hn : 2 ≤ n) :
    (∑' s : ℕ × ℕ, π s * transProbNBNP p P₁ P₂ P₃ s (n, 0)) =
      π (n - 1, 0) * ((1 - p) + p * (1 - P₁) * (1 - P₂)) +
        (∑' k : ℕ, π (k + n, n - 1)) * ((1 - p) * P₃ + p * (1 - P₁) * P₃) := by
  have hf1 := hasSum_ite_eq (n - 1, 0) (π (n - 1, 0) * ((1 - p) + p * (1 - P₁) * (1 - P₂)))
  let g : ℕ → ℕ × ℕ := fun k ↦ (k + n, n - 1)
  have hg : Function.Injective g := fun _ _ h ↦ by
    have := congrArg Prod.fst h; dsimp [g] at this; omega
  let f2 : ℕ × ℕ → ℝ := fun s ↦
    if n ≤ s.1 ∧ s.2 = n - 1 then π s * ((1 - p) * P₃ + p * (1 - P₁) * P₃) else 0
  have hf2 : HasSum f2 ((∑' k : ℕ, π (k + n, n - 1)) * ((1 - p) * P₃ + p * (1 - P₁) * P₃)) := by
    rw [← hg.hasSum_iff fun s hs ↦ by
      dsimp [f2]; rw [ite_eq_right]
      rintro ⟨h1, h2⟩; exact absurd ⟨s.1 - n, by ext <;> [(dsimp [g]; omega); exact h2.symm]⟩ hs]
    exact ((hπ_sum.comp_injective hg).hasSum.mul_right _).congr_fun fun k ↦ by
      dsimp [f2, g]; simp [show n ≤ k + n by omega]
  refine ((hf1.add hf2).congr_fun fun s ↦ ?_).tsum_eq
  dsimp [f2]; unfold transProbNBNP
  by_cases hs1 : s = (n - 1, 0)
  · subst hs1; simp [show 0 < n - 1 by omega, show ¬(n ≤ n - 1 ∧ 0 = n - 1) by omega,
      show (n, 0) = (n - 1 + 1, 0) by ext <;> simp; omega]
  · simp only [hs1, ↓reduceIte, zero_add]
    by_cases hs2 : n ≤ s.1 ∧ s.2 = n - 1
    · rcases hs2 with ⟨h1, h2⟩
      simp only [show s.2 < s.1 by omega, show s.2 ≠ 0 by omega,
        show (n, 0) ≠ (s.1 + 1, s.2 + 1) by simp, ↓reduceIte]
      simp only [show (n, 0) = (s.2 + 1, 0) by ext <;> simp; omega, h1, h2, and_self, ↓reduceIte]
    · simp only [hs2, ↓reduceIte]
      have hne_10 : (n, 0) ≠ (1, 0) := by
        intro h; have := congrArg Prod.fst h; dsimp at this; omega
      by_cases hlt : s.2 < s.1
      · simp only [hlt, ↓reduceIte]
        by_cases hz : s.2 = 0
        · have hne_n0 : (n, 0) ≠ (s.1 + 1, 0) := by
            intro h; apply hs1; ext
            · have := congrArg Prod.fst h; dsimp at this; omega
            · exact hz
          simp only [hz, hne_n0, show (n, 0) ≠ (s.1 + 1, 1) by simp, hne_10, ↓reduceIte, mul_zero]
        · have hne_s2 : (n, 0) ≠ (s.2 + 1, 0) := by
            intro h; apply hs2
            have h_eq : s.2 = n - 1 := by have := congrArg Prod.fst h; dsimp at this; omega
            exact ⟨by omega, h_eq⟩
          simp only [hz, show (n, 0) ≠ (s.1 + 1, s.2 + 1) by simp, hne_s2, hne_10,
            ↓reduceIte, mul_zero]
      · simp only [hlt, ↓reduceIte, mul_zero]

private lemma tsum_prod_eq_valid_decomposition (π : ℕ × ℕ → ℝ)
    (hπ_supp : ∀ n m, n ≤ m → π (n, m) = 0) (hπ_sum : Summable π) :
    (∑' s : ℕ × ℕ, π s) =
      (∑' n : ℕ, π (n + 1, 0)) + (∑' n : ℕ, ∑ m ∈ Finset.Ico 1 (n + 2), π (n + 2, m)) := by
  have hrow_hasSum : HasSum (fun a : ℕ ↦ ∑ b ∈ Finset.range a, π (a, b)) (∑' s : ℕ × ℕ, π s) :=
    (hπ_sum.hasSum.prod_fiberwise fun a ↦ (hπ_sum.prod_factor a).hasSum).congr_fun fun a ↦
      (tsum_eq_sum fun b hb ↦ hπ_supp a b (by simpa only [Finset.mem_range, not_lt] using hb)).symm
  have hrow_succ : HasSum (fun n : ℕ ↦ ∑ b ∈ Finset.range (n + 1), π (n + 1, b))
      (∑' s : ℕ × ℕ, π s) := by
    simpa only [Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, sub_zero]
      using (hasSum_nat_add_iff' 1).mpr hrow_hasSum
  have hcol0_sum : Summable (fun n : ℕ ↦ π (n + 1, 0)) :=
    hπ_sum.comp_injective fun _ _ h ↦ by have := congrArg Prod.fst h; dsimp at this; omega
  have hico_hasSum : HasSum (fun n : ℕ ↦ ∑ m ∈ Finset.Ico 1 (n + 1), π (n + 1, m))
      ((∑' s : ℕ × ℕ, π s) - (∑' n : ℕ, π (n + 1, 0))) := by
    refine (hrow_succ.sub hcol0_sum.hasSum).congr_fun fun n ↦ ?_
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]; ring
  have hico_succ : HasSum (fun n : ℕ ↦ ∑ m ∈ Finset.Ico 1 (n + 2), π (n + 2, m))
      ((∑' s : ℕ × ℕ, π s) - (∑' n : ℕ, π (n + 1, 0))) := by
    simpa only [Finset.sum_range_one, zero_add, Finset.Ico_self, Finset.sum_empty, sub_zero]
      using (hasSum_nat_add_iff' 1).mpr hico_hasSum
  linarith [hico_succ.tsum_eq]

private lemma tsum_mul_transProbNBNP_one_zero (p P₁ P₂ P₃ : ℝ) (π : ℕ × ℕ → ℝ)
    (hπ_supp : ∀ n m, n ≤ m → π (n, m) = 0) (hπ_sum : Summable π) :
    (∑' s : ℕ × ℕ, π s * transProbNBNP p P₁ P₂ P₃ s (1, 0)) =
      ((∑' n : ℕ, π (n + 1, 0)) +
        (∑' n : ℕ, ∑ m ∈ Finset.Ico 1 (n + 2), π (n + 2, m))) * (p * P₁) := by
  have hcongr : ∀ s : ℕ × ℕ, π s * transProbNBNP p P₁ P₂ P₃ s (1, 0) = π s * (p * P₁) := by
    intro s; unfold transProbNBNP
    by_cases hs : s.2 < s.1
    · simp only [hs, ↓reduceIte]
      by_cases hs2 : s.2 = 0
      · have h1 : (1, 0) ≠ (s.1 + 1, 0) := by
          intro h; have := congrArg Prod.fst h; dsimp at this; omega
        simp only [hs2, h1, show (1, 0) ≠ (s.1 + 1, 1) by simp, ↓reduceIte]
      · have h2 : (1, 0) ≠ (s.2 + 1, 0) := by
          intro h; have := congrArg Prod.fst h; dsimp at this; omega
        simp only [hs2, show (1, 0) ≠ (s.1 + 1, s.2 + 1) by simp, h2, ↓reduceIte]
    · simp only [hs, hπ_supp s.1 s.2 (not_lt.mp hs), ↓reduceIte, mul_zero, zero_mul]
  simp_rw [hcongr, tsum_mul_right, tsum_prod_eq_valid_decomposition π hπ_supp hπ_sum]

/-- For any summable distribution `π : ℕ × ℕ → ℝ` vanishing outside `{s | s.2 < s.1}`,
`IsStationaryNBNP p P₁ P₂ P₃ π` holds if and only if `π` satisfies the global Markov balance
equations `π t = ∑' s : ℕ × ℕ, π s * transProbNBNP p P₁ P₂ P₃ s t` for all valid `t`. -/
theorem isStationaryNBNP_iff_markov_balance (p P₁ P₂ P₃ : ℝ) (π : ℕ × ℕ → ℝ)
    (hπ_supp : ∀ n m, n ≤ m → π (n, m) = 0) (hπ_sum : Summable π) :
    IsStationaryNBNP p P₁ P₂ P₃ π ↔
      ∀ t : ℕ × ℕ, IsValidState2D t → π t = ∑' s : ℕ × ℕ, π s * transProbNBNP p P₁ P₂ P₃ s t := by
  constructor
  · rintro ⟨_, h1, h2, h3, h4⟩ ⟨n, m⟩ ht
    rw [isValidState2D_iff] at ht; dsimp at ht
    rcases m with _ | _ | m'
    · rcases n with _ | _ | n'
      · omega
      · rw [tsum_mul_transProbNBNP_one_zero p P₁ P₂ P₃ π hπ_supp hπ_sum, h4]
      · rw [tsum_mul_transProbNBNP_zero p P₁ P₂ P₃ π hπ_sum (by omega), h3 (n' + 2) (by omega)]
    · rw [tsum_mul_transProbNBNP_one p P₁ P₂ P₃ π (by omega), h2 n (by omega)]
    · rw [tsum_mul_transProbNBNP_of_two_le p P₁ P₂ P₃ π (by omega) ht, h1 n (m' + 2) (by omega) ht]
  · intro hbal; refine ⟨hπ_supp, ?_, ?_, ?_, ?_⟩
    · intro n m hm hmn
      rw [hbal (n, m) ((isValidState2D_iff _).mpr hmn),
        tsum_mul_transProbNBNP_of_two_le p P₁ P₂ P₃ π hm hmn]
    · intro n hn
      rw [hbal (n, 1) (by rw [isValidState2D_iff]; dsimp; omega),
        tsum_mul_transProbNBNP_one p P₁ P₂ P₃ π hn]
    · intro n hn
      rw [hbal (n, 0) (by rw [isValidState2D_iff]; dsimp; omega),
        tsum_mul_transProbNBNP_zero p P₁ P₂ P₃ π hπ_sum hn]
    · rw [hbal (1, 0) (by rw [isValidState2D_iff]; dsimp; omega),
        tsum_mul_transProbNBNP_one_zero p P₁ P₂ P₃ π hπ_supp hπ_sum]

/-- Invariance of a finite measure `ν` on `State2D` under `kernelNBNP` is equivalent to
`IsStationaryNBNP` for the zero-extended singleton weights of `ν` on `ℕ × ℕ`. -/
theorem invariant_kernelNBNP_iff_isStationaryNBNP {p P₁ P₂ P₃ : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1)
    (hP₂₀ : 0 ≤ P₂) (hP₂₁ : P₂ ≤ 1) (hP₃₀ : 0 ≤ P₃) (hP₃₁ : P₃ ≤ 1)
    (ν : Measure State2D) [IsFiniteMeasure ν] :
    (kernelNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).Invariant ν ↔
      IsStationaryNBNP p P₁ P₂ P₃
        (fun s ↦ if h : IsValidState2D s then ν.real {⟨s, h⟩} else 0) := by
  let πν : ℕ × ℕ → ℝ := fun s ↦ if h : IsValidState2D s then ν.real {⟨s, h⟩} else 0
  have hsupp : ∀ n m, n ≤ m → πν (n, m) = 0 := fun n m hnm ↦ by
    have hnot : ¬IsValidState2D (n, m) := by rw [isValidState2D_iff]; dsimp; omega
    simp only [πν, hnot, ↓reduceDIte]
  have hcoe : ∀ s : State2D, πν s.1 = ν.real {s} := fun ⟨_, hs⟩ ↦ by simp only [πν, hs, ↓reduceDIte]
  have hsum : Summable πν := (summable_state2D_iff hsupp).mp (by
    simp_rw [hcoe]
    have h_tsum : (∑' s : State2D, ν {s}) = ν Set.univ := by
      simpa using Measure.tsum_indicator_apply_singleton ν Set.univ MeasurableSet.univ
    exact ENNReal.summable_toReal (by rw [h_tsum]; exact measure_ne_top ν Set.univ))
  rw [kernelNBNP_def, invariant_innovationKernel_iff_tsum,
    isStationaryNBNP_iff_markov_balance p P₁ P₂ P₃ πν hsupp hsum]
  constructor
  · intro h t ht
    have hbal := h ⟨t, ht⟩
    simp_rw [innovationTransition_stepNBNP_eq_transProbNBNP, ← hcoe] at hbal
    rw [tsum_state2D_eq (F := fun x ↦ πν x * transProbNBNP p P₁ P₂ P₃ x t)
      (fun n m hnm ↦ by rw [hsupp n m hnm, zero_mul])] at hbal
    exact hbal.symm
  · intro h ⟨t, ht⟩
    simp_rw [innovationTransition_stepNBNP_eq_transProbNBNP, ← hcoe]
    rw [tsum_state2D_eq (F := fun x ↦ πν x * transProbNBNP p P₁ P₂ P₃ x t)
      (fun n m hnm ↦ by rw [hsupp n m hnm, zero_mul])]
    exact (h t ht).symm

/-- Shift-invariance of `markovChainLaw ν (kernelNBNP ...)` on `ℕ → State2D` is equivalent to
invariance of the finite initial measure `ν` under `kernelNBNP`. -/
theorem measurePreserving_shift_markovChainLaw_kernelNBNP_iff {p P₁ P₂ P₃ : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hP₁₀ : 0 ≤ P₁) (hP₁₁ : P₁ ≤ 1)
    (hP₂₀ : 0 ≤ P₂) (hP₂₁ : P₂ ≤ 1) (hP₃₀ : 0 ≤ P₃) (hP₃₁ : P₃ ≤ 1)
    (ν : Measure State2D) [IsFiniteMeasure ν] :
    MeasurePreserving (shift State2D)
      (markovChainLaw ν (kernelNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁))
      (markovChainLaw ν (kernelNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)) ↔
      (kernelNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).Invariant ν :=
  Measure.measurePreserving_shift_markovChainLaw_iff ν _

/-! ### Resonance-Free Stationary Distribution, Uniqueness, and Closed Forms -/

/-- Total stationary probability $\sum_{k=1}^{\infty} \pi_{(k, 0)}$ of the empty-relay states. -/
noncomputable def sumZeroNBNP (p P₁ P₂ P₃ : ℝ) : ℝ :=
  (1 - (1 - p * P₁) * (1 - P₃)) / (1 - (1 - p * P₁) * (1 - P₃) + p * (1 - P₁) * P₂)

/-- Definitional unfolding of `sumZeroNBNP`. -/
lemma sumZeroNBNP_def (p P₁ P₂ P₃ : ℝ) :
    sumZeroNBNP p P₁ P₂ P₃ =
      (1 - (1 - p * P₁) * (1 - P₃)) / (1 - (1 - p * P₁) * (1 - P₃) + p * (1 - P₁) * P₂) := by rfl

/-- Strict positivity of `sumZeroNBNP` on `(0, 1)⁴`. -/
lemma sumZeroNBNP_pos {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1)
    (hP₂₀ : 0 < P₂) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) : 0 < sumZeroNBNP p P₁ P₂ P₃ := by
  unfold sumZeroNBNP
  have hnum := one_sub_one_sub_p_mul_one_sub_pos hp₀ hP₁₀ hP₃₀ hP₃₁
  exact div_pos hnum (add_pos hnum (mul_pos (mul_pos hp₀ (sub_pos.mpr hP₁₁)) hP₂₀))

/-- Resonance-free finite homogeneous convolution formula for $\pi_{(n, 0)}$, valid on all of
$(0, 1)^4$ including $\delta = (1 - p P_1)(1 - P_3)$. -/
noncomputable def piNBNPZero (p P₁ P₂ P₃ : ℝ) (n : ℕ) : ℝ :=
  p * P₁ * (delta p P₁ P₂) ^ (n - 1) +
    sumZeroNBNP p P₁ P₂ P₃ * (p * (1 - P₁) * P₂) * ((1 - p * P₁) * P₃) *
      ∑ j ∈ Finset.range (n - 1),
        (delta p P₁ P₂) ^ j * ((1 - p * P₁) * (1 - P₃)) ^ (n - 2 - j)

/-- Definitional unfolding of `piNBNPZero`. -/
lemma piNBNPZero_def (p P₁ P₂ P₃ : ℝ) (n : ℕ) :
    piNBNPZero p P₁ P₂ P₃ n =
      p * P₁ * (delta p P₁ P₂) ^ (n - 1) +
        sumZeroNBNP p P₁ P₂ P₃ * (p * (1 - P₁) * P₂) * ((1 - p * P₁) * P₃) *
          ∑ j ∈ Finset.range (n - 1),
            (delta p P₁ P₂) ^ j * ((1 - p * P₁) * (1 - P₃)) ^ (n - 2 - j) := by rfl

/-- Resonance-free stationary distribution $\pi_{(n, m)}$ for the single-relay system without
buffer and without preemption, supported on $S_1 = \{(n, m) : m < n\}$. -/
noncomputable def piNBNP (p P₁ P₂ P₃ : ℝ) (s : ℕ × ℕ) : ℝ :=
  if s.2 < s.1 then
    if s.2 = 0 then piNBNPZero p P₁ P₂ P₃ s.1
    else
      piNBNPZero p P₁ P₂ P₃ (s.1 - s.2) * (p * (1 - P₁) * P₂) *
        ((1 - p * P₁) * (1 - P₃)) ^ (s.2 - 1)
  else 0

/-- Definitional unfolding of `piNBNP`. -/
lemma piNBNP_def (p P₁ P₂ P₃ : ℝ) (s : ℕ × ℕ) :
    piNBNP p P₁ P₂ P₃ s =
      if s.2 < s.1 then
        if s.2 = 0 then piNBNPZero p P₁ P₂ P₃ s.1
        else
          piNBNPZero p P₁ P₂ P₃ (s.1 - s.2) * (p * (1 - P₁) * P₂) *
            ((1 - p * P₁) * (1 - P₃)) ^ (s.2 - 1)
      else 0 := by rfl

/-- Second geometric coefficient $\beta_2$ for the non-resonant closed form of $\pi_{(n, 0)}$. -/
noncomputable def beta2NBNP (p P₁ P₂ P₃ : ℝ) : ℝ :=
  ((1 - (1 - p * P₁) * (1 - P₃)) * p * (1 - P₁) * P₂ * P₃ /
    (1 - (1 - p * P₁) * (1 - P₃) + p * (1 - P₁) * P₂)) *
    ((1 - p * P₁) / ((1 - p * P₁) * (1 - P₃) - delta p P₁ P₂))

/-- Definitional unfolding of `beta2NBNP`. -/
lemma beta2NBNP_def (p P₁ P₂ P₃ : ℝ) :
    beta2NBNP p P₁ P₂ P₃ =
      ((1 - (1 - p * P₁) * (1 - P₃)) * p * (1 - P₁) * P₂ * P₃ /
        (1 - (1 - p * P₁) * (1 - P₃) + p * (1 - P₁) * P₂)) *
        ((1 - p * P₁) / ((1 - p * P₁) * (1 - P₃) - delta p P₁ P₂)) := by rfl

/-- First geometric coefficient $\beta_1 = p P_1 - \beta_2$ for the non-resonant closed form. -/
noncomputable def beta1NBNP (p P₁ P₂ P₃ : ℝ) : ℝ := p * P₁ - beta2NBNP p P₁ P₂ P₃

/-- Definitional unfolding of `beta1NBNP`. -/
lemma beta1NBNP_def (p P₁ P₂ P₃ : ℝ) :
    beta1NBNP p P₁ P₂ P₃ = p * P₁ - beta2NBNP p P₁ P₂ P₃ := by rfl

/-- The coefficients $\beta_1$ and $\beta_2$ sum to $p P_1$. -/
lemma beta1NBNP_add_beta2NBNP (p P₁ P₂ P₃ : ℝ) :
    beta1NBNP p P₁ P₂ P₃ + beta2NBNP p P₁ P₂ P₃ = p * P₁ := by unfold beta1NBNP; ring

/-- `piNBNP` vanishes outside the valid state space (`n ≤ m`). -/
lemma piNBNP_of_le (p P₁ P₂ P₃ : ℝ) {n m : ℕ} (h : n ≤ m) : piNBNP p P₁ P₂ P₃ (n, m) = 0 := by
  unfold piNBNP; simp [not_lt.mpr h]

/-- On empty-relay states `(n, 0)` with `1 ≤ n`, `piNBNP` coincides with `piNBNPZero`. -/
lemma piNBNP_zero_eq_piNBNPZero (p P₁ P₂ P₃ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    piNBNP p P₁ P₂ P₃ (n, 0) = piNBNPZero p P₁ P₂ P₃ n := by
  unfold piNBNP; simp [show 0 < n by omega]

/-- At state `(1, 0)`, `piNBNP` equals `p * P₁`. -/
@[simp]
lemma piNBNP_one_zero (p P₁ P₂ P₃ : ℝ) : piNBNP p P₁ P₂ P₃ (1, 0) = p * P₁ := by
  rw [piNBNP_zero_eq_piNBNPZero p P₁ P₂ P₃ le_rfl]; unfold piNBNPZero; simp

/-- Multiplicative representation of `piNBNP` on occupied-relay states (`1 ≤ m < n`). -/
theorem piNBNP_eq_mul_pow (p P₁ P₂ P₃ : ℝ) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    piNBNP p P₁ P₂ P₃ (n, m) =
      piNBNP p P₁ P₂ P₃ (n - m, 0) * (p * (1 - P₁) * P₂) *
        ((1 - p * P₁) * (1 - P₃)) ^ (m - 1) := by
  unfold piNBNP; simp [hmn, show m ≠ 0 by omega, show 0 < n - m by omega]

/-- First-order linear recurrence for `piNBNPZero` on $n \ge 1$, valid for all parameter values. -/
theorem piNBNPZero_succ (p P₁ P₂ P₃ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    piNBNPZero p P₁ P₂ P₃ (n + 1) =
      piNBNPZero p P₁ P₂ P₃ n * delta p P₁ P₂ +
        sumZeroNBNP p P₁ P₂ P₃ * (p * (1 - P₁) * P₂) * ((1 - p * P₁) * P₃) *
          ((1 - p * P₁) * (1 - P₃)) ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold piNBNPZero
  simp only [Nat.add_sub_cancel, show k + 1 + 1 - 2 = k by omega]
  rw [Finset.sum_range_succ']; simp only [pow_zero, one_mul, Nat.sub_zero]
  have hcongr :
      (∑ i ∈ Finset.range k,
          (delta p P₁ P₂) ^ (i + 1) * ((1 - p * P₁) * (1 - P₃)) ^ (k - (i + 1))) =
        delta p P₁ P₂ *
          ∑ i ∈ Finset.range k,
            (delta p P₁ P₂) ^ i * ((1 - p * P₁) * (1 - P₃)) ^ (k + 1 - 2 - i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    rw [show k - (i + 1) = k + 1 - 2 - i by omega, pow_succ]; ring
  rw [hcongr, pow_succ (delta p P₁ P₂) k]; ring

/-- On every valid state `s` (`s.2 < s.1`), `piNBNP p P₁ P₂ P₃ s` is strictly positive for all
`(p, P₁, P₂, P₃) ∈ (0, 1)⁴` (including the resonant regime). -/
theorem piNBNP_pos {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    {s : ℕ × ℕ} (hs : IsValidState2D s) : 0 < piNBNP p P₁ P₂ P₃ s := by
  have hδ : 0 < delta p P₁ P₂ := delta_pos hp₀ hp₁ hP₁₁ hP₂₁
  have hq : 0 < (1 - p * P₁) * (1 - P₃) := one_sub_p_mul_one_sub_pos hp₀ hp₁ hP₁₁ hP₃₁
  have hη : 0 < p * (1 - P₁) * P₂ := mul_pos (mul_pos hp₀ (sub_pos.mpr hP₁₁)) hP₂₀
  have hS : 0 < sumZeroNBNP p P₁ P₂ P₃ := sumZeroNBNP_pos hp₀ hP₁₀ hP₁₁ hP₂₀ hP₃₀ hP₃₁
  have hpP₃ : 0 < (1 - p * P₁) * P₃ := mul_pos (one_sub_p_mul_pos hp₀ hp₁ hP₁₁) hP₃₀
  have hzero_pos : ∀ n : ℕ, 0 < piNBNPZero p P₁ P₂ P₃ n := fun n ↦ by
    unfold piNBNPZero
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hp₀ hP₁₀) (pow_pos hδ (n - 1)))
      (mul_nonneg (mul_nonneg (mul_nonneg hS.le hη.le) hpP₃.le)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hδ.le j) (pow_nonneg hq.le _)))
  rcases s with ⟨n, m⟩; rw [isValidState2D_iff] at hs; dsimp at hs
  unfold piNBNP; simp only [hs, ↓reduceIte]
  split_ifs
  · exact hzero_pos n
  · exact mul_pos (mul_pos (hzero_pos (n - m)) hη) (pow_pos hq (m - 1))

/-- Nonnegativity of `piNBNP p P₁ P₂ P₃ s` on `ℕ × ℕ` for `(p, P₁, P₂, P₃) ∈ (0, 1)⁴`. -/
lemma piNBNP_nonneg {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (s : ℕ × ℕ) : 0 ≤ piNBNP p P₁ P₂ P₃ s := by
  by_cases hs : IsValidState2D s
  · exact (piNBNP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hs).le
  · rw [isValidState2D_iff] at hs; exact (piNBNP_of_le p P₁ P₂ P₃ (not_lt.mp hs)).ge

private lemma hasSum_sum_range_pow_mul_pow {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) :
    HasSum (fun k : ℕ ↦ ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j))
      ((1 / (1 - a)) * (1 / (1 - b))) := by
  have ha' : |(|a|)| < 1 := by rwa [abs_abs]
  have hb' : |(|b|)| < 1 := by rwa [abs_abs]
  have hfa : Summable (fun j : ℕ ↦ ‖a ^ j‖) := by
    simp_rw [norm_pow, Real.norm_eq_abs]; exact (hasSum_pow_of_abs_lt_one ha').summable
  have hfb : Summable (fun j : ℕ ↦ ‖b ^ j‖) := by
    simp_rw [norm_pow, Real.norm_eq_abs]; exact (hasSum_pow_of_abs_lt_one hb').summable
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hfa hfb
  rw [tsum_pow_of_abs_lt_one ha, tsum_pow_of_abs_lt_one hb] at hcauchy
  rw [← hasSum_nat_add_iff' 1]
  simpa only [Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, sub_zero,
    Nat.add_sub_cancel] using hcauchy

/-- The empty-relay stationary probabilities `piNBNP p P₁ P₂ P₃ (k + 1, 0)` sum to
`sumZeroNBNP p P₁ P₂ P₃` for all `(p, P₁, P₂, P₃) ∈ (0, 1)⁴`. -/
theorem hasSum_piNBNP_zero {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    HasSum (fun k : ℕ ↦ piNBNP p P₁ P₂ P₃ (k + 1, 0)) (sumZeroNBNP p P₁ P₂ P₃) := by
  have hδ_abs := abs_delta_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁
  have hq_abs := abs_one_sub_p_mul_one_sub_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₃₀ hP₃₁
  let C := sumZeroNBNP p P₁ P₂ P₃ * (p * (1 - P₁) * P₂) * ((1 - p * P₁) * P₃)
  have hsum := ((hasSum_pow_of_abs_lt_one hδ_abs).mul_left (p * P₁)).add
    ((hasSum_sum_range_pow_mul_pow hδ_abs hq_abs).mul_left C)
  have h1δ : 1 - delta p P₁ P₂ ≠ 0 := ne_of_gt (one_sub_delta_pos hp₀ hP₁₀ hP₁₁ hP₂₀)
  have h1q : 1 - (1 - p * P₁) * (1 - P₃) ≠ 0 :=
    ne_of_gt (one_sub_one_sub_p_mul_one_sub_pos hp₀ hP₁₀ hP₃₀ hP₃₁)
  have hden : 1 - (1 - p * P₁) * (1 - P₃) + p * (1 - P₁) * P₂ ≠ 0 :=
    ne_of_gt (add_pos (one_sub_one_sub_p_mul_one_sub_pos hp₀ hP₁₀ hP₃₀ hP₃₁)
      (mul_pos (mul_pos hp₀ (sub_pos.mpr hP₁₁)) hP₂₀))
  have hS : sumZeroNBNP p P₁ P₂ P₃ * (1 - (1 - p * P₁) * (1 - P₃) + p * (1 - P₁) * P₂) =
      1 - (1 - p * P₁) * (1 - P₃) := div_mul_cancel₀ _ hden
  have hval : p * P₁ * (1 / (1 - delta p P₁ P₂)) +
      C * ((1 / (1 - delta p P₁ P₂)) * (1 / (1 - (1 - p * P₁) * (1 - P₃)))) =
      sumZeroNBNP p P₁ P₂ P₃ := by
    apply mul_right_cancel₀ (mul_ne_zero h1δ h1q)
    have hclear : (p * P₁ * (1 / (1 - delta p P₁ P₂)) +
        C * ((1 / (1 - delta p P₁ P₂)) * (1 / (1 - (1 - p * P₁) * (1 - P₃))))) *
        ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃))) =
        p * P₁ * (1 - (1 - p * P₁) * (1 - P₃)) + C := by field_simp
    rw [hclear]; dsimp [C]; rw [delta_def]; linear_combination -p * P₁ * hS
  rw [hval] at hsum; refine hsum.congr_fun fun k ↦ ?_
  rw [piNBNP_zero_eq_piNBNPZero p P₁ P₂ P₃ (by omega : 1 ≤ k + 1)]
  unfold piNBNPZero; rw [Nat.add_sub_cancel, show k + 1 - 2 = k - 1 by omega]

/-- `tsum` version of `hasSum_piNBNP_zero`. -/
theorem tsum_piNBNP_zero {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∑' k : ℕ, piNBNP p P₁ P₂ P₃ (k + 1, 0)) = sumZeroNBNP p P₁ P₂ P₃ :=
  (hasSum_piNBNP_zero hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).tsum_eq

/-- Unconditional `HasSum` of the occupied-relay row sums $\sum_{m=1}^{n+1} \pi_{(n+2, m)}$ over
$n \ge 0$ for all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem hasSum_sum_piNBNP_Ico {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    HasSum (fun n : ℕ ↦ ∑ m ∈ Finset.Ico 1 (n + 2), piNBNP p P₁ P₂ P₃ (n + 2, m))
      ((p * (1 - P₁) * P₂) / (1 - (1 - p * P₁) * (1 - P₃) + p * (1 - P₁) * P₂)) := by
  let q := (1 - p * P₁) * (1 - P₃); let η := p * (1 - P₁) * P₂
  let g : ℕ → ℝ := fun j ↦ η * q ^ j; let f : ℕ → ℝ := fun l ↦ piNBNP p P₁ P₂ P₃ (l + 1, 0)
  have hq_pos : 0 < q := one_sub_p_mul_one_sub_pos hp₀ hp₁ hP₁₁ hP₃₁
  have hη_pos : 0 < η := mul_pos (mul_pos hp₀ (sub_pos.mpr hP₁₁)) hP₂₀
  have hg_hasSum : HasSum g (η * (1 / (1 - q))) :=
    (hasSum_pow_of_abs_lt_one
      (abs_one_sub_p_mul_one_sub_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₃₀ hP₃₁)).mul_left η
  have hf_hasSum : HasSum f (sumZeroNBNP p P₁ P₂ P₃) :=
    hasSum_piNBNP_zero hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  have hcauchy := hasSum_sum_range_mul_of_summable_norm
    (hg_hasSum.summable.congr fun j ↦
      (Real.norm_of_nonneg (mul_nonneg hη_pos.le (pow_nonneg hq_pos.le j))).symm)
    (hf_hasSum.summable.congr fun l ↦
      (Real.norm_of_nonneg (piNBNP_nonneg hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ (l + 1, 0))).symm)
  rw [hg_hasSum.tsum_eq, hf_hasSum.tsum_eq] at hcauchy
  have h1q : 1 - q ≠ 0 := ne_of_gt (one_sub_one_sub_p_mul_one_sub_pos hp₀ hP₁₀ hP₃₀ hP₃₁)
  have hden : 1 - q + η ≠ 0 :=
    ne_of_gt (add_pos (one_sub_one_sub_p_mul_one_sub_pos hp₀ hP₁₀ hP₃₀ hP₃₁) hη_pos)
  rw [show η * (1 / (1 - q)) * sumZeroNBNP p P₁ P₂ P₃ = η / (1 - q + η) by
    unfold sumZeroNBNP; dsimp [q, η] at h1q hden ⊢; field_simp] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_
  rw [Finset.sum_Ico_eq_sum_range, show n + 2 - 1 = n + 1 by omega]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n + 1 := Finset.mem_range.mp hj
  rw [piNBNP_eq_mul_pow p P₁ P₂ P₃ (by omega) (by omega),
    show n + 2 - (1 + j) = n - j + 1 by omega, show 1 + j - 1 = j by omega]
  dsimp [g, f, q, η]; ring

/-- Total probability normalization of `piNBNP` over all valid states, unconditional on `(0, 1)⁴`.
-/
theorem total_sum_piNBNP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∑' n : ℕ, piNBNP p P₁ P₂ P₃ (n + 1, 0)) +
      (∑' n : ℕ, ∑ m ∈ Finset.Ico 1 (n + 2), piNBNP p P₁ P₂ P₃ (n + 2, m)) = 1 := by
  rw [tsum_piNBNP_zero hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁,
    (hasSum_sum_piNBNP_Ico hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).tsum_eq]
  unfold sumZeroNBNP
  have hden : 1 - (1 - p * P₁) * (1 - P₃) + p * (1 - P₁) * P₂ ≠ 0 :=
    ne_of_gt (add_pos (one_sub_one_sub_p_mul_one_sub_pos hp₀ hP₁₀ hP₃₀ hP₃₁)
      (mul_pos (mul_pos hp₀ (sub_pos.mpr hP₁₁)) hP₂₀))
  field_simp

/-- Unconditional normalization of `piNBNP` on the canonical state space `State2D`. -/
theorem hasSum_piNBNP_state2D {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    HasSum (fun s : State2D ↦ piNBNP p P₁ P₂ P₃ s.1) 1 := by
  rw [hasSum_state2D_iff (fun n m h ↦ piNBNP_of_le p P₁ P₂ P₃ h)]
  have hrow_hasSum : ∀ a : ℕ, HasSum (fun b : ℕ ↦ piNBNP p P₁ P₂ P₃ (a, b))
      (∑ b ∈ Finset.range a, piNBNP p P₁ P₂ P₃ (a, b)) := fun a ↦
    hasSum_sum_of_ne_finset_zero fun b hb ↦
      piNBNP_of_le p P₁ P₂ P₃ (by simpa only [Finset.mem_range, not_lt] using hb)
  have hico_shift :
      HasSum (fun n : ℕ ↦ ∑ m ∈ Finset.Ico 1 (n + 1), piNBNP p P₁ P₂ P₃ (n + 1, m))
        ((p * (1 - P₁) * P₂) / (1 - (1 - p * P₁) * (1 - P₃) + p * (1 - P₁) * P₂)) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa only [Finset.sum_range_one, zero_add, Finset.Ico_self, Finset.sum_empty, sub_zero]
      using hasSum_sum_piNBNP_Ico hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  have htot_succ :
      HasSum (fun n : ℕ ↦ ∑ b ∈ Finset.range (n + 1), piNBNP p P₁ P₂ P₃ (n + 1, b)) 1 := by
    have hadd := (hasSum_piNBNP_zero hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).add hico_shift
    rw [show sumZeroNBNP p P₁ P₂ P₃ +
        (p * (1 - P₁) * P₂) / (1 - (1 - p * P₁) * (1 - P₃) + p * (1 - P₁) * P₂) = 1 by
      rw [← tsum_piNBNP_zero hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁,
        ← (hasSum_sum_piNBNP_Ico hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).tsum_eq]
      exact total_sum_piNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁] at hadd
    refine hadd.congr_fun fun n ↦ ?_
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
  have htot : HasSum (fun a : ℕ ↦ ∑ b ∈ Finset.range a, piNBNP p P₁ P₂ P₃ (a, b)) 1 := by
    rw [← hasSum_nat_add_iff' 1]
    simpa only [Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, sub_zero]
      using htot_succ
  have hprod_sum : Summable (piNBNP p P₁ P₂ P₃) := by
    rw [summable_prod_of_nonneg (fun s ↦ piNBNP_nonneg hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ s)]
    exact ⟨fun a ↦ (hrow_hasSum a).summable,
      htot.summable.congr fun a ↦ ((hrow_hasSum a).tsum_eq).symm⟩
  have htsum : (∑' s : ℕ × ℕ, piNBNP p P₁ P₂ P₃ s) = 1 := by
    rw [tsum_prod_eq_valid_decomposition _ (fun n m h ↦ piNBNP_of_le p P₁ P₂ P₃ h) hprod_sum]
    exact total_sum_piNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  exact htsum ▸ hprod_sum.hasSum

/-- The resonance-free distribution `piNBNP p P₁ P₂ P₃` satisfies `IsStationaryNBNP p P₁ P₂ P₃`
for every `(p, P₁, P₂, P₃) ∈ (0, 1)⁴`. -/
theorem isStationaryNBNP_piNBNP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hP₁₀ : 0 < P₁)
    (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    IsStationaryNBNP p P₁ P₂ P₃ (piNBNP p P₁ P₂ P₃) := by
  refine ⟨fun n m h ↦ piNBNP_of_le p P₁ P₂ P₃ h, ?_, ?_, ?_, ?_⟩
  · intro n m hm hmn
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    rw [piNBNP_eq_mul_pow p P₁ P₂ P₃ (n := n) (m := k + 2) (by omega) hmn,
      show k + 2 - 1 = k + 1 from rfl,
      piNBNP_eq_mul_pow p P₁ P₂ P₃ (n := n - 1) (m := k + 1) (by omega) (by omega),
      show n - 1 - (k + 1) = n - (k + 2) by omega, show k + 1 - 1 = k from rfl, pow_succ]; ring
  · intro n hn; rw [piNBNP_eq_mul_pow p P₁ P₂ P₃ le_rfl (by omega)]; simp
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hcongr : (∑' j : ℕ, piNBNP p P₁ P₂ P₃ (j + (k + 2), k + 2 - 1)) =
        (∑' j : ℕ, piNBNP p P₁ P₂ P₃ (j + 1, 0)) *
          ((p * (1 - P₁) * P₂) * ((1 - p * P₁) * (1 - P₃)) ^ k) := by
      rw [← tsum_mul_right]; congr 1; ext j
      rw [piNBNP_eq_mul_pow p P₁ P₂ P₃ (by omega) (by omega),
        show j + (k + 2) - (k + 2 - 1) = j + 1 by omega,
        show k + 2 - 1 - 1 = k by omega, mul_assoc]
    rw [hcongr, tsum_piNBNP_zero hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁,
      piNBNP_zero_eq_piNBNPZero p P₁ P₂ P₃ (by omega : 1 ≤ k + 2), show k + 2 - 1 = k + 1 from rfl,
      piNBNP_zero_eq_piNBNPZero p P₁ P₂ P₃ (by omega : 1 ≤ k + 1),
      piNBNPZero_succ p P₁ P₂ P₃ (by omega : 1 ≤ k + 1), Nat.add_sub_cancel, ← delta_eq]; ring
  · rw [total_sum_piNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁, piNBNP_one_zero, one_mul]

/-- Unconditional uniqueness of the stationary distribution on `(0, 1)⁴` (including resonance). -/
theorem eq_piNBNP_of_isStationaryNBNP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    {π : ℕ × ℕ → ℝ} (hstat : IsStationaryNBNP p P₁ P₂ P₃ π)
    (htotal : (∑' n : ℕ, π (n + 1, 0)) +
      (∑' n : ℕ, ∑ m ∈ Finset.Ico 1 (n + 2), π (n + 2, m)) = 1) :
    π = piNBNP p P₁ P₂ P₃ := by
  rcases hstat with ⟨hsupp, h1, h2, h3, h4⟩
  have hπ10 : π (1, 0) = p * P₁ := by rw [h4, htotal, one_mul]
  let q : ℝ := (1 - p * P₁) * (1 - P₃); let δ : ℝ := delta p P₁ P₂
  have hmul : ∀ m n : ℕ, 1 ≤ m → m < n →
      π (n, m) = π (n - m, 0) * (p * (1 - P₁) * P₂) * q ^ (m - 1) := by
    intro m; induction m with
    | zero => intro n hm; omega
    | succ m ih =>
      intro n _ hmn; rcases m with _ | m'
      · simp [h2 n (by omega)]
      · rw [h1 n (m' + 2) (by omega) hmn, show m' + 2 - 1 = m' + 1 from rfl,
          ih (n - 1) (by omega) (by omega), show n - 1 - (m' + 1) = n - (m' + 2) by omega,
          show m' + 1 - 1 = m' from rfl, pow_succ q m']; dsimp [q]; ring
  let S : ℝ := ∑' k : ℕ, π (k + 1, 0); let C : ℝ := S * (p * (1 - P₁) * P₂) * ((1 - p * P₁) * P₃)
  have hconv : ∀ k : ℕ,
      π (k + 1, 0) = p * P₁ * δ ^ k + C * ∑ j ∈ Finset.range k, δ ^ j * q ^ (k - 1 - j) := by
    intro k; induction k with
    | zero => simp [hπ10]
    | succ k ih =>
      have hsum_k : (∑' j : ℕ, π (j + (k + 2), k + 2 - 1)) =
          S * ((p * (1 - P₁) * P₂) * q ^ k) := by
        dsimp [S]; rw [← tsum_mul_right]; congr 1; ext j
        rw [hmul (k + 1) (j + (k + 2)) (by omega) (by omega),
          show j + (k + 2) - (k + 1) = j + 1 by omega, show k + 1 - 1 = k from rfl, mul_assoc]
      rw [h3 (k + 2) (by omega), hsum_k, show k + 2 - 1 = k + 1 from rfl, ih,
        ← delta_eq, show (1 - p) * P₃ + p * (1 - P₁) * P₃ = (1 - p * P₁) * P₃ by ring,
        Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
      have hcongr : (∑ i ∈ Finset.range k, δ ^ (i + 1) * q ^ (k - (i + 1))) =
          δ * ∑ i ∈ Finset.range k, δ ^ i * q ^ (k - 1 - i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i < k := Finset.mem_range.mp hi
        rw [show k - (i + 1) = k - 1 - i by omega, pow_succ δ i]; ring
      rw [hcongr, pow_succ δ k]; dsimp [C, δ]; ring
  have hδ_abs := abs_delta_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁
  have hq_abs := abs_one_sub_p_mul_one_sub_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₃₀ hP₃₁
  have hS_eq : S = p * P₁ * (1 / (1 - δ)) + C * ((1 / (1 - δ)) * (1 / (1 - q))) :=
    ((((hasSum_pow_of_abs_lt_one hδ_abs).mul_left (p * P₁)).add
      ((hasSum_sum_range_pow_mul_pow hδ_abs hq_abs).mul_left C)).congr_fun hconv).tsum_eq
  have h1δ : 1 - δ ≠ 0 := ne_of_gt (one_sub_delta_pos hp₀ hP₁₀ hP₁₁ hP₂₀)
  have h1q : 1 - q ≠ 0 := ne_of_gt (one_sub_one_sub_p_mul_one_sub_pos hp₀ hP₁₀ hP₃₀ hP₃₁)
  have hden : 1 - q + p * (1 - P₁) * P₂ ≠ 0 :=
    ne_of_gt (add_pos (one_sub_one_sub_p_mul_one_sub_pos hp₀ hP₁₀ hP₃₀ hP₃₁)
      (mul_pos (mul_pos hp₀ (sub_pos.mpr hP₁₁)) hP₂₀))
  have hS_val : S = sumZeroNBNP p P₁ P₂ P₃ := by
    have hlin : S * (p * P₁ * (1 - q + p * (1 - P₁) * P₂)) = p * P₁ * (1 - q) := by
      have h1 : S * (p * P₁ * (1 - q + p * (1 - P₁) * P₂)) - p * P₁ * (1 - q) =
          (S - (p * P₁ * (1 / (1 - δ)) + C * ((1 / (1 - δ)) * (1 / (1 - q))))) *
            ((1 - δ) * (1 - q)) := by
        dsimp [C, q, δ] at h1δ h1q ⊢; rw [delta_def] at h1δ ⊢; field_simp; ring
      rw [sub_eq_zero.mpr hS_eq, zero_mul] at h1; linarith
    unfold sumZeroNBNP; dsimp [q] at hden hlin; rw [eq_div_iff hden]
    exact mul_left_cancel₀ (ne_of_gt (mul_pos hp₀ hP₁₀)) (by linarith)
  have hzero_eq : ∀ k : ℕ, π (k + 1, 0) = piNBNP p P₁ P₂ P₃ (k + 1, 0) := fun k ↦ by
    rw [hconv k, piNBNP_zero_eq_piNBNPZero p P₁ P₂ P₃ (by omega : 1 ≤ k + 1)]
    unfold piNBNPZero; dsimp [C, q, δ]; rw [hS_val, show k + 1 - 2 = k - 1 by omega]
  ext ⟨n, m⟩
  by_cases hmn : m < n
  · rcases m with _ | m'
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; exact hzero_eq k
    · rw [hmul (m' + 1) n (Nat.succ_pos m') hmn,
        piNBNP_eq_mul_pow p P₁ P₂ P₃ (Nat.succ_pos m') hmn]
      obtain ⟨k, hk⟩ : ∃ k, n - (m' + 1) = k + 1 := ⟨n - (m' + 1) - 1, by omega⟩
      rw [hk, hzero_eq k]
  · rw [hsupp n m (not_lt.mp hmn), piNBNP_of_le p P₁ P₂ P₃ (not_lt.mp hmn)]

/-- Canonical stationary probability mass function on `State2D` for the bufferless non-preemptive
single-relay Markov chain. -/
noncomputable def stationaryPMFNBNP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) : PMF State2D :=
  pmfOfWeights (fun s : State2D ↦ piNBNP p P₁ P₂ P₃ s.1)
    (fun s ↦ (piNBNP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ s.2).le)
    (hasSum_piNBNP_state2D hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)

/-- Pointwise evaluation of `stationaryPMFNBNP`. -/
@[simp, grind =]
lemma stationaryPMFNBNP_apply {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) (s : State2D) :
    stationaryPMFNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ s =
      ENNReal.ofReal (piNBNP p P₁ P₂ P₃ s.1) :=
  pmfOfWeights_apply _ _ _ s

/-- Real singleton mass of `(stationaryPMFNBNP ...).toMeasure`. -/
@[simp, grind =]
lemma toMeasure_stationaryPMFNBNP_real_singleton {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) (s : State2D) :
    (stationaryPMFNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure.real {s} =
      piNBNP p P₁ P₂ P₃ s.1 :=
  toMeasure_pmfOfWeights_real_singleton _ _ _ s

/-- `(stationaryPMFNBNP ...).toMeasure` is invariant under `kernelNBNP` on `(0, 1)⁴`. -/
theorem invariant_kernelNBNP_stationaryPMFNBNP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (kernelNBNP hp₀.le hp₁.le hP₁₀.le hP₁₁.le hP₂₀.le hP₂₁.le hP₃₀.le hP₃₁.le).Invariant
      (stationaryPMFNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure := by
  rw [invariant_kernelNBNP_iff_isStationaryNBNP]
  have heq : (fun s : ℕ × ℕ ↦
      if h : IsValidState2D s then
        (stationaryPMFNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure.real {⟨s, h⟩}
      else 0) = piNBNP p P₁ P₂ P₃ := by
    ext ⟨n, m⟩
    by_cases h : IsValidState2D (n, m)
    · simp only [h, ↓reduceDIte, toMeasure_stationaryPMFNBNP_real_singleton]
    · simp only [h, ↓reduceDIte]
      exact (piNBNP_of_le p P₁ P₂ P₃ (not_lt.mp (mt (isValidState2D_iff _).mpr h))).symm
  rw [heq]; exact isStationaryNBNP_piNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁

/-- `(stationaryPMFNBNP ...).toMeasure` is the unique `kernelNBNP`-invariant probability measure on
`State2D` for all `(p, P₁, P₂, P₃) ∈ (0, 1)⁴`. -/
theorem eq_stationaryPMFNBNP_of_invariant {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) {ν : Measure State2D} [IsProbabilityMeasure ν]
    (hinv : (kernelNBNP hp₀.le hp₁.le hP₁₀.le hP₁₁.le hP₂₀.le hP₂₁.le hP₃₀.le hP₃₁.le).Invariant
      ν) :
    ν = (stationaryPMFNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure := by
  refine eq_toMeasure_pmfOfWeights_of_invariant stepNBNP
    (channelOutcomeWeightsValid hp₀.le hp₁.le hP₁₀.le hP₁₁.le hP₂₀.le hP₂₁.le hP₃₀.le hP₃₁.le)
    (fun s ↦ (piNBNP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ s.2).le)
    (hasSum_piNBNP_state2D hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)
    (fun f _ hf_sum hf_bal ↦ ?_) hinv
  let πf : ℕ × ℕ → ℝ := fun s ↦ if h : IsValidState2D s then f ⟨s, h⟩ else 0
  have hsupp : ∀ n m, n ≤ m → πf (n, m) = 0 := fun n m hnm ↦ by
    have hnot : ¬IsValidState2D (n, m) := by rw [isValidState2D_iff]; dsimp; omega
    simp only [πf, hnot, ↓reduceDIte]
  have hcoe : ∀ s : State2D, πf s.1 = f s := fun ⟨_, hs⟩ ↦ by simp only [πf, hs, ↓reduceDIte]
  have hπf_hasSum : HasSum πf 1 := (hasSum_state2D_iff hsupp).mp (hf_sum.congr_fun hcoe)
  have htot : (∑' n : ℕ, πf (n + 1, 0)) +
      (∑' n : ℕ, ∑ m ∈ Finset.Ico 1 (n + 2), πf (n + 2, m)) = 1 := by
    rw [← tsum_prod_eq_valid_decomposition πf hsupp hπf_hasSum.summable]; exact hπf_hasSum.tsum_eq
  have hstat : IsStationaryNBNP p P₁ P₂ P₃ πf := by
    rw [isStationaryNBNP_iff_markov_balance p P₁ P₂ P₃ πf hsupp hπf_hasSum.summable]
    intro t ht; have hb := hf_bal ⟨t, ht⟩
    simp_rw [innovationTransition_stepNBNP_eq_transProbNBNP, ← hcoe] at hb
    rw [tsum_state2D_eq (F := fun x ↦ πf x * transProbNBNP p P₁ P₂ P₃ x t)
      (fun n m hnm ↦ by rw [hsupp n m hnm, zero_mul])] at hb
    exact hb.symm
  have heq := eq_piNBNP_of_isStationaryNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hstat htot
  ext s; rw [← hcoe s, heq]

/-- Non-resonant two-exponential closed form for `piNBNP` on empty-relay states `(n, 0)` (`1 ≤ n`)
when `delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)`. -/
theorem piNBNP_zero (p P₁ P₂ P₃ : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    piNBNP p P₁ P₂ P₃ (n, 0) =
      beta1NBNP p P₁ P₂ P₃ * (delta p P₁ P₂) ^ (n - 1) +
        beta2NBNP p P₁ P₂ P₃ * ((1 - p * P₁) * (1 - P₃)) ^ (n - 1) := by
  rw [piNBNP_zero_eq_piNBNPZero p P₁ P₂ P₃ hn]; unfold piNBNPZero
  have hexp : (∑ j ∈ Finset.range (n - 1),
      (delta p P₁ P₂) ^ j * ((1 - p * P₁) * (1 - P₃)) ^ (n - 2 - j)) =
      ∑ j ∈ Finset.range (n - 1),
        (delta p P₁ P₂) ^ j * ((1 - p * P₁) * (1 - P₃)) ^ (n - 1 - 1 - j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [show n - 2 - j = n - 1 - 1 - j by omega]
  rw [hexp, sum_pow_mul_pow_range _ _ hden (n - 1)]
  have hsub1 : delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) ≠ 0 := sub_ne_zero.mpr hden
  have hsub2 : (1 - p * P₁) * (1 - P₃) - delta p P₁ P₂ ≠ 0 := sub_ne_zero.mpr hden.symm
  let S := sumZeroNBNP p P₁ P₂ P₃
  have hb2 : beta2NBNP p P₁ P₂ P₃ = S * (p * (1 - P₁) * P₂) * P₃ *
      ((1 - p * P₁) / ((1 - p * P₁) * (1 - P₃) - delta p P₁ P₂)) := by
    dsimp [S]; unfold sumZeroNBNP beta2NBNP; rw [div_mul_eq_mul_div, div_mul_eq_mul_div]; ring
  rw [beta1NBNP_def, hb2]
  change p * P₁ * (delta p P₁ P₂) ^ (n - 1) + S * (p * (1 - P₁) * P₂) * ((1 - p * P₁) * P₃) *
    (((delta p P₁ P₂) ^ (n - 1) - ((1 - p * P₁) * (1 - P₃)) ^ (n - 1)) /
      (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) = _
  field_simp; ring

/-- Non-resonant closed-form evaluation of `piNBNP` on occupied-relay states `(n, m)` (`1 ≤ m < n`)
when `delta p P₁ P₂ ≠ 0` and `delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)`. -/
theorem piNBNP_pos_right (p P₁ P₂ P₃ : ℝ) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hδ : delta p P₁ P₂ ≠ 0) (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    piNBNP p P₁ P₂ P₃ (n, m) =
      p * (1 - P₁) * P₂ *
        (beta1NBNP p P₁ P₂ P₃ * (delta p P₁ P₂) ^ (n - 2) *
          (((1 - p * P₁) * (1 - P₃)) / delta p P₁ P₂) ^ (m - 1) +
        beta2NBNP p P₁ P₂ P₃ * ((1 - p * P₁) * (1 - P₃)) ^ (n - 2)) := by
  rw [piNBNP_eq_mul_pow p P₁ P₂ P₃ hm hmn, piNBNP_zero p P₁ P₂ P₃ (by omega) hden,
    show n - 2 = (n - m - 1) + (m - 1) by omega, pow_add, pow_add, div_pow]
  have hδm : (delta p P₁ P₂) ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) hδ
  field_simp

/-- Closed-form finite sum of occupied-relay stationary probabilities
$\sum_{m=1}^{n-1} \pi_{(n, m)}$ for $n \ge 1$ in the non-resonant case. -/
theorem sum_piNBNP_Ico (p P₁ P₂ P₃ : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hδ : delta p P₁ P₂ ≠ 0) (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    (∑ m ∈ Finset.Ico 1 n, piNBNP p P₁ P₂ P₃ (n, m)) =
      (p * (1 - P₁) * P₂ * beta1NBNP p P₁ P₂ P₃ /
        (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) *
        ((delta p P₁ P₂) ^ (n - 1) - ((1 - p * P₁) * (1 - P₃)) ^ (n - 1)) +
      p * (1 - P₁) * P₂ * beta2NBNP p P₁ P₂ P₃ * ((n - 1 : ℕ) : ℝ) *
        ((1 - p * P₁) * (1 - P₃)) ^ (n - 2) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hcongr : (∑ m ∈ Finset.Ico 1 n, piNBNP p P₁ P₂ P₃ (n, m)) =
        ∑ m ∈ Finset.Ico 1 n,
          (p * (1 - P₁) * P₂ * beta1NBNP p P₁ P₂ P₃ * (delta p P₁ P₂) ^ (n - 2) *
            (((1 - p * P₁) * (1 - P₃)) / delta p P₁ P₂) ^ (m - 1) +
          p * (1 - P₁) * P₂ * beta2NBNP p P₁ P₂ P₃ * ((1 - p * P₁) * (1 - P₃)) ^ (n - 2)) :=
      Finset.sum_congr rfl fun m hm ↦ by
        rcases Finset.mem_Ico.mp hm with ⟨hm1, hmn⟩
        rw [piNBNP_pos_right p P₁ P₂ P₃ hm1 hmn hδ hden]; ring
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hr : ((1 - p * P₁) * (1 - P₃)) / delta p P₁ P₂ ≠ 1 :=
      fun h ↦ hden ((div_eq_one_iff_eq hδ).mp h).symm
    rw [sum_geom_Ico_one _ hr hn, div_pow, show n - 1 = (n - 2) + 1 by omega,
      pow_succ (delta p P₁ P₂)]
    have hδ_pow : (delta p P₁ P₂) ^ (n - 2) ≠ 0 := pow_ne_zero (n - 2) hδ
    have hsub : delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) ≠ 0 := sub_ne_zero.mpr hden
    have h1sub : 1 - ((1 - p * P₁) * (1 - P₃)) / delta p P₁ P₂ ≠ 0 := sub_ne_zero.mpr hr.symm
    field_simp

/-- Resonant arithmetico-geometric closed form for `piNBNP` on empty-relay states `(n, 0)` (`1 ≤ n`)
when `delta p P₁ P₂ = (1 - p * P₁) * (1 - P₃)`. -/
theorem piNBNP_zero_resonant (p P₁ P₂ P₃ : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hres : delta p P₁ P₂ = (1 - p * P₁) * (1 - P₃)) :
    piNBNP p P₁ P₂ P₃ (n, 0) =
      p * P₁ * (delta p P₁ P₂) ^ (n - 1) +
        sumZeroNBNP p P₁ P₂ P₃ * (p * (1 - P₁) * P₂) * ((1 - p * P₁) * P₃) *
          ((n - 1 : ℕ) : ℝ) * (delta p P₁ P₂) ^ (n - 2) := by
  rw [piNBNP_zero_eq_piNBNPZero p P₁ P₂ P₃ hn]; unfold piNBNPZero
  have hcongr :
      (∑ j ∈ Finset.range (n - 1),
          (delta p P₁ P₂) ^ j * ((1 - p * P₁) * (1 - P₃)) ^ (n - 2 - j)) =
        ∑ j ∈ Finset.range (n - 1),
          (delta p P₁ P₂) ^ j * (delta p P₁ P₂) ^ (n - 1 - 1 - j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [← hres, show n - 2 - j = n - 1 - 1 - j by omega]
  rw [hcongr, sum_pow_mul_pow_range_eq (delta p P₁ P₂) (n - 1), show n - 1 - 1 = n - 2 by omega]
  ring

/-- Resonant closed form for `piNBNP` on occupied-relay states `(n, m)` (`1 ≤ m < n`) when
`delta p P₁ P₂ = (1 - p * P₁) * (1 - P₃)`. -/
theorem piNBNP_pos_right_resonant (p P₁ P₂ P₃ : ℝ) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (hres : delta p P₁ P₂ = (1 - p * P₁) * (1 - P₃)) :
    piNBNP p P₁ P₂ P₃ (n, m) =
      p * (1 - P₁) * P₂ *
        (p * P₁ * (delta p P₁ P₂) ^ (n - 2) +
          sumZeroNBNP p P₁ P₂ P₃ * (p * (1 - P₁) * P₂) * ((1 - p * P₁) * P₃) *
            ((n - m - 1 : ℕ) : ℝ) * (delta p P₁ P₂) ^ (n - 3)) := by
  rw [piNBNP_eq_mul_pow p P₁ P₂ P₃ hm hmn, piNBNP_zero_resonant p P₁ P₂ P₃ (by omega) hres,
    ← hres]
  rcases eq_or_lt_of_le (show m + 1 ≤ n by omega) with rfl | hmn2
  · simp only [Nat.add_sub_self_left, le_refl, Nat.sub_eq_zero_of_le, Nat.cast_zero, mul_zero,
      zero_mul, add_zero]
    rw [show m + 1 - 2 = m - 1 by omega]; ring
  · rw [show n - 2 = (n - m - 1) + (m - 1) by omega,
      show n - 3 = (n - m - 2) + (m - 1) by omega, pow_add, pow_add]; ring

/-! ### Discrepancy Witnesses for Printed Occupied-Relay and Resonant Formulas -/

/-- The literal expression where the exponent `m - 1` is placed only on `1 - P₃` rather than on the
full ratio `((1 - p * P₁) * (1 - P₃)) / delta p P₁ P₂`. -/
noncomputable def piNBNPEq8Literal (p P₁ P₂ P₃ : ℝ) (n m : ℕ) : ℝ :=
  p * (1 - P₁) * P₂ *
    (beta1NBNP p P₁ P₂ P₃ * (delta p P₁ P₂) ^ (n - 2) *
      ((1 - p * P₁) * (1 - P₃) ^ (m - 1) / delta p P₁ P₂) +
    beta2NBNP p P₁ P₂ P₃ * ((1 - p * P₁) * (1 - P₃)) ^ (n - 2))

/-- Definitional unfolding of `piNBNPEq8Literal`. -/
lemma piNBNPEq8Literal_def (p P₁ P₂ P₃ : ℝ) (n m : ℕ) :
    piNBNPEq8Literal p P₁ P₂ P₃ n m =
      p * (1 - P₁) * P₂ *
        (beta1NBNP p P₁ P₂ P₃ * (delta p P₁ P₂) ^ (n - 2) *
          ((1 - p * P₁) * (1 - P₃) ^ (m - 1) / delta p P₁ P₂) +
        beta2NBNP p P₁ P₂ P₃ * ((1 - p * P₁) * (1 - P₃)) ^ (n - 2)) := by rfl

/-- At `(p, P₁, P₂, P₃) = (2/5, 1/4, 1/3, 1/3)` (with `0 < P₁ < P₂ = P₃ < 1`) and valid state
`(4, 3)`, `piNBNPEq8Literal` differs from the unique stationary probability `piNBNP`. -/
theorem piNBNPEq8Literal_ne_piNBNP_benchmark :
    piNBNPEq8Literal (2 / 5) (1 / 4) (1 / 3) (1 / 3) 4 3 ≠
      piNBNP (2 / 5) (1 / 4) (1 / 3) (1 / 3) (4, 3) := by
  unfold piNBNPEq8Literal piNBNP piNBNPZero sumZeroNBNP beta1NBNP beta2NBNP
  rw [delta_def]; norm_num

/-- At `(p, P₁, P₂, P₃) = (2/5, 1/4, 1/3, 1/3)` and valid state `(4, 3)`, `piNBNPEq8Literal`
violates the first interior stationary recurrence of `IsStationaryNBNP`. -/
theorem piNBNPEq8Literal_not_stationary_benchmark :
    piNBNPEq8Literal (2 / 5) (1 / 4) (1 / 3) (1 / 3) 4 3 ≠
      piNBNPEq8Literal (2 / 5) (1 / 4) (1 / 3) (1 / 3) 3 2 *
        ((1 - (2 / 5 : ℝ)) * (1 - (1 / 3 : ℝ)) +
          (2 / 5 : ℝ) * (1 - (1 / 4 : ℝ)) * (1 - (1 / 3 : ℝ))) := by
  unfold piNBNPEq8Literal beta1NBNP beta2NBNP; rw [delta_def]; norm_num

/-- Exact resonance `delta p P₁ P₂ = (1 - p * P₁) * (1 - P₃) = 19 / 28` at the valid interior
parameter tuple `(p, P₁, P₂, P₃) = (4/7, 1/8, 1/2, 7/26)` (`0 < P₁ < P₃ < P₂ < 1`). -/
lemma delta_eq_resonant_benchmark :
    delta (4 / 7) (1 / 8) (1 / 2) = (1 - (4 / 7 : ℝ) * (1 / 8)) * (1 - 7 / 26) := by
  rw [delta_def]; norm_num

/-- At the resonant parameter tuple `(p, P₁, P₂, P₃) = (4/7, 1/8, 1/2, 7/26)` (`0 < p < 1` and
`0 < P₁ < P₃ < P₂ < 1`), no pair of real coefficients `(b₁, b₂)` represents the unique stationary
distribution `piNBNP` on empty-relay states `(n, 0)` (`1 ≤ n`) in the pure two-exponential form
`b₁ * δ ^ (n - 1) + b₂ * ((1 - p * P₁) * (1 - P₃)) ^ (n - 1)`. -/
theorem not_exists_eq7_geometric_nbnp_resonant :
    ¬ ∃ b₁ b₂ : ℝ, ∀ n : ℕ, 1 ≤ n →
      piNBNP (4 / 7) (1 / 8) (1 / 2) (7 / 26) (n, 0) =
        b₁ * (delta (4 / 7) (1 / 8) (1 / 2)) ^ (n - 1) +
          b₂ * ((1 - (4 / 7 : ℝ) * (1 / 8)) * (1 - 7 / 26)) ^ (n - 1) := by
  rintro ⟨b₁, b₂, h⟩
  have h1 := h 1 le_rfl; have h2 := h 2 (by omega)
  unfold piNBNP piNBNPZero sumZeroNBNP at h1 h2
  rw [delta_def] at h1 h2; norm_num [Finset.sum_range_one] at h1 h2; linarith

end Papers.arxiv_2107_01833

end
