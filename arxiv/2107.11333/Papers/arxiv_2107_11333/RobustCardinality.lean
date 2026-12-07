module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, "Robust Adaptive Submodular
   Maximization", arXiv:2107.11333 (v4), https://arxiv.org/abs/2107.11333. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11333.WorstCaseGreedy
public import PaperLib.Optimization.AdaptiveSubmodular.CardinalityGreedy

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Adaptive Submodular Maximization under Cardinality Constraints

This module formalizes Section 5.1 of Shaojie Tang, "Robust Adaptive Submodular Maximization"
(`arXiv:2107.11333v4`), covering Algorithms 4 and 5, Theorem 4, and the `1 - e^{-1/2}`
asymptotic limit:

* **Algorithm 4 (`avgCardGreedyDet`)**: adaptive average-case greedy policy running
  `(k + 1) / 2` (`= ⌈k / 2⌉`) steps under cardinality budget `k`, together with feasibility and
  the average-case prefix guarantee `(eq:lastlast)`
  (`one_sub_exp_mul_avgCaseOpt_le_avgCardGreedyDet`).
* **Algorithm 5 (`hybridCardDet`, `hybridCardPolicy`)**: adaptive hybrid policy
  `π^h = π^g_{\lfloor k/2 \rfloor} @ π^a` concatenating the `⌊k / 2⌋`-step truncation of the
  worst-case greedy policy with `avgCardGreedyDet`, together with unconditional feasibility
  (`isFeasiblePolicy_hybridCardPolicy`).
* **Theorem 4 (`thm:4`)**: the worst-case bound `(eq:end)`
  (`worstCaseUtility_hybridCardPolicy_ge`), the average-case bound `(eq:end2)`
  (`expectedUtility_hybridCardPolicy_ge`), the division-free simultaneous approximation theorem
  (`hybridCardPolicy_simultaneous_approx`), and the robustness ratio theorem
  (`robustnessRatio_hybridCardPolicy_ge`).
* **Asymptotics**: quantitative sandwich bounds (`one_sub_exp_half_sub_le`,
  `one_sub_exp_div_le_one_sub_exp_half`) and `Filter.Tendsto` limit `1 - e^{-1/2}` as `k → ∞`
  (`tendsto_hybridCard_ratio`).

## Standard axioms

All definitions and theorems in this module rely only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2107_11333

open AdaptiveSubmodular

section Helpers

private lemma ofDet_concat {E O : Type*} (d₁ d₂ : DetPolicy E O) :
    (AdaptivePolicy.ofDet d₁).concat (AdaptivePolicy.ofDet d₂) =
      AdaptivePolicy.ofDet (d₁.concat d₂) := by
  ext : 1
  simp [AdaptivePolicy.law_concat, AdaptivePolicy.law_ofDet, PMF.pure_map]

private lemma detWorstCaseUtility_le_concat_left_aux {E O : Type*} [Fintype E] [Fintype O]
    [DecidableEq E] {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hwm : IsWorstCaseMonotone f p) (hmd : IsMinimalDependent f p) (d₁ d₂ : DetPolicy E O) :
    detWorstCaseUtility f p d₁ ≤ detWorstCaseUtility f p (d₁.concat d₂) := by
  refine le_detWorstCaseUtility_iff.mpr fun φ hφ ↦ ?_
  refine (detWorstCaseUtility_le f d₁ hφ).trans ((hwm.isPointwiseMonotone hmd) φ hφ ?_)
  rw [DetPolicy.selectedSet_concat]
  exact Finset.subset_union_left

end Helpers

section AvgCardGreedy

variable {E O : Type*} [Fintype E] [Fintype O]

/-! ### Algorithm 4: Adaptive average-case greedy policy for cardinality constraints -/

/-- Algorithm 4 (`π^a`): adaptive average-case greedy policy running `(k + 1) / 2`
(`= ⌈k / 2⌉`) steps for cardinality budget `k`. -/
noncomputable def avgCardGreedyDet (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (k : ℕ) :
    DetPolicy E O :=
  cardGreedyDet f p ((k + 1) / 2)

/-- Definitional formula for `avgCardGreedyDet`. -/
theorem avgCardGreedyDet_def (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (k : ℕ) :
    avgCardGreedyDet f p k = cardGreedyDet f p ((k + 1) / 2) := by
  unfold avgCardGreedyDet
  rfl

/-- At budget `k = 0`, `avgCardGreedyDet f p 0` equals `DetPolicy.done`. -/
@[simp]
theorem avgCardGreedyDet_zero (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    avgCardGreedyDet f p 0 = .done := by
  rw [avgCardGreedyDet_def]
  exact cardGreedyDet_zero f p

/-- Along every realization `φ`, `avgCardGreedyDet f p k` selects at most `(k + 1) / 2` items. -/
theorem card_selectedSet_avgCardGreedyDet_le (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (k : ℕ) (φ : E → O) :
    ((avgCardGreedyDet f p k).selectedSet φ).card ≤ (k + 1) / 2 := by
  rw [avgCardGreedyDet_def]
  exact card_selectedSet_cardGreedyDet_le f p ((k + 1) / 2) φ

/-- `avgCardGreedyDet f p k` is a feasible deterministic policy for `{S : Finset E | S.card ≤ k}`.
-/
theorem isFeasibleDetPolicy_avgCardGreedyDet (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (k : ℕ) :
    IsFeasibleDetPolicy {S : Finset E | S.card ≤ k} p (avgCardGreedyDet f p k) := by
  rw [isFeasibleDetPolicy_iff]
  intro φ _
  have hle : (k + 1) / 2 ≤ k := by omega
  exact (card_selectedSet_avgCardGreedyDet_le f p k φ).trans hle

/-- `AdaptivePolicy.ofDet (avgCardGreedyDet f p k)` is feasible for
`{S : Finset E | S.card ≤ k}`. -/
theorem isFeasiblePolicy_avgCardGreedyDet (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (k : ℕ) :
    (AdaptivePolicy.ofDet (avgCardGreedyDet f p k)).IsFeasiblePolicy
      {S : Finset E | S.card ≤ k} p := by
  rw [isFeasiblePolicy_ofDet_iff]
  exact isFeasibleDetPolicy_avgCardGreedyDet f p k

/-- Equation `(eq:lastlast)`: under adaptive monotonicity, adaptive submodularity, and pointwise
nonnegativity of `f`, `avgCardGreedyDet f p k` achieves at least
`1 - exp (- ((k + 1) / 2 : ℕ) / k)` of `avgCaseOpt {S : Finset E | S.card ≤ k} f p`. -/
theorem one_sub_exp_mul_avgCaseOpt_le_avgCardGreedyDet {f : Finset E → (E → O) → ℝ}
    {p : PMF (E → O)} (hf0 : ∀ S φ, 0 ≤ f S φ) (ham : IsAdaptiveMonotone f p)
    (has : IsAdaptiveSubmodular f p) (k : ℕ) :
    (1 - Real.exp (- (((k + 1) / 2 : ℕ) : ℝ) / (k : ℝ))) *
        avgCaseOpt {S : Finset E | S.card ≤ k} f p ≤
      (AdaptivePolicy.ofDet (avgCardGreedyDet f p k)).expectedUtility f p := by
  have h0 : (∅ : Finset E) ∈ {S : Finset E | S.card ≤ k} := by simp
  obtain ⟨π_opt, hopt, heq⟩ := exists_isOptimalPolicy_avgCaseOpt_eq h0 f p
  rw [← heq, avgCardGreedyDet_def]
  exact mul_expectedUtility_le_cardGreedyDet_of_nonneg has ham hf0 ((k + 1) / 2) hopt.1

end AvgCardGreedy

section HybridCard

variable {E O : Type*} [Fintype E] [Fintype O] [DecidableEq E]

/-! ### Algorithm 5: Adaptive hybrid policy and Theorem 4 -/

/-- Deterministic hybrid cardinality policy `π^g_{\lfloor k/2 \rfloor} @ π^a`. -/
noncomputable def hybridCardDet (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (k : ℕ) :
    DetPolicy E O :=
  ((wcCardGreedyDet f p k).truncate (k / 2)).concat (avgCardGreedyDet f p k)

/-- Definitional formula for `hybridCardDet`. -/
theorem hybridCardDet_def (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (k : ℕ) :
    hybridCardDet f p k =
      ((wcCardGreedyDet f p k).truncate (k / 2)).concat (avgCardGreedyDet f p k) := by
  unfold hybridCardDet
  rfl

/-- Algorithm 5 (`π^h`): adaptive hybrid policy for cardinality constraints. -/
noncomputable def hybridCardPolicy (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (k : ℕ) :
    AdaptivePolicy E O :=
  .ofDet (hybridCardDet f p k)

/-- Definitional formula for `hybridCardPolicy`. -/
theorem hybridCardPolicy_def (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (k : ℕ) :
    hybridCardPolicy f p k = .ofDet (hybridCardDet f p k) := by
  unfold hybridCardPolicy
  rfl

/-- At budget `k = 0`, `hybridCardDet f p 0` equals `DetPolicy.done`. -/
@[simp]
theorem hybridCardDet_zero (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    hybridCardDet f p 0 = .done := by
  rw [hybridCardDet_def, show (0 : ℕ) / 2 = 0 by norm_num, DetPolicy.truncate_zero,
    avgCardGreedyDet_zero]
  ext : 1
  rfl

/-- `hybridCardDet f p k` is always a feasible deterministic policy for
`{S : Finset E | S.card ≤ k}`. -/
theorem isFeasibleDetPolicy_hybridCardDet (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (k : ℕ) :
    IsFeasibleDetPolicy {S : Finset E | S.card ≤ k} p (hybridCardDet f p k) := by
  rw [isFeasibleDetPolicy_iff]
  intro φ _
  rw [hybridCardDet_def, DetPolicy.selectedSet_concat]
  have h1 := DetPolicy.card_selectedSet_truncate_le (wcCardGreedyDet f p k) (k / 2) φ
  have h2 := card_selectedSet_avgCardGreedyDet_le f p k φ
  have hsum : k / 2 + (k + 1) / 2 ≤ k := by omega
  exact (Finset.card_union_le _ _).trans ((add_le_add h1 h2).trans hsum)

/-- Algorithm 5 (`hybridCardPolicy f p k`) is always a feasible adaptive policy for
`{S : Finset E | S.card ≤ k}`. -/
theorem isFeasiblePolicy_hybridCardPolicy (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (k : ℕ) :
    (hybridCardPolicy f p k).IsFeasiblePolicy {S : Finset E | S.card ≤ k} p := by
  rw [hybridCardPolicy_def, isFeasiblePolicy_ofDet_iff]
  exact isFeasibleDetPolicy_hybridCardDet f p k

/-- Equation `(eq:end)`: under worst-case monotonicity, worst-case submodularity, minimal
dependency, and pointwise nonnegativity of `f`, `hybridCardPolicy f p k` achieves at least
`1 - exp (- (k / 2 : ℕ) / k)` of `worstCaseOpt {S : Finset E | S.card ≤ k} f p`. -/
theorem worstCaseUtility_hybridCardPolicy_ge {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf0 : ∀ S φ, 0 ≤ f S φ) (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (hmd : IsMinimalDependent f p) (k : ℕ) :
    (1 - Real.exp (- ((k / 2 : ℕ) : ℝ) / (k : ℝ))) *
        worstCaseOpt {S : Finset E | S.card ≤ k} f p ≤
      worstCaseUtility f p (hybridCardPolicy f p k) := by
  have hbound := one_sub_exp_mul_worstCaseOpt_le_wcCardGreedyDet hf0 hwm hws hmd k (k / 2)
  have htrunc : (wcCardGreedyDet f p k).truncate (k / 2) = wcCardGreedyDet f p (k / 2) :=
    truncate_wcCardGreedyDet_of_le f p (Nat.div_le_self k 2)
  have hconcat :
      detWorstCaseUtility f p (wcCardGreedyDet f p (k / 2)) ≤
        worstCaseUtility f p (hybridCardPolicy f p k) := by
    rw [hybridCardPolicy_def, worstCaseUtility_ofDet, hybridCardDet_def, htrunc]
    exact detWorstCaseUtility_le_concat_left_aux hwm hmd _ _
  exact hbound.trans hconcat

/-- Equation `(eq:end2)`: under worst-case monotonicity, adaptive submodularity, and pointwise
nonnegativity of `f`, `hybridCardPolicy f p k` achieves at least
`1 - exp (- ((k + 1) / 2 : ℕ) / k)` of `avgCaseOpt {S : Finset E | S.card ≤ k} f p`. -/
theorem expectedUtility_hybridCardPolicy_ge {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf0 : ∀ S φ, 0 ≤ f S φ) (hwm : IsWorstCaseMonotone f p) (has : IsAdaptiveSubmodular f p)
    (k : ℕ) :
    (1 - Real.exp (- (((k + 1) / 2 : ℕ) : ℝ) / (k : ℝ))) *
        avgCaseOpt {S : Finset E | S.card ≤ k} f p ≤
      (hybridCardPolicy f p k).expectedUtility f p := by
  have ham : IsAdaptiveMonotone f p := hwm.isAdaptiveMonotone
  have havg := one_sub_exp_mul_avgCaseOpt_le_avgCardGreedyDet hf0 ham has k
  have hconcat :
      (AdaptivePolicy.ofDet (avgCardGreedyDet f p k)).expectedUtility f p ≤
        (hybridCardPolicy f p k).expectedUtility f p := by
    rw [hybridCardPolicy_def, hybridCardDet_def, ← ofDet_concat]
    exact ham.expectedUtility_le_concat_right _ _
  exact havg.trans hconcat

/-- **Theorem 4 (`thm:4`, division-free simultaneous form)**: under worst-case monotonicity,
worst-case submodularity, adaptive submodularity, minimal dependency, and pointwise nonnegativity
of `f`, `hybridCardPolicy f p k` simultaneously guarantees a `1 - exp (- (k / 2 : ℕ) / k)`
fraction of both `worstCaseOpt` and `avgCaseOpt`. -/
theorem hybridCardPolicy_simultaneous_approx {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf0 : ∀ S φ, 0 ≤ f S φ) (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (has : IsAdaptiveSubmodular f p) (hmd : IsMinimalDependent f p) (k : ℕ) :
    (1 - Real.exp (- ((k / 2 : ℕ) : ℝ) / (k : ℝ))) *
        worstCaseOpt {S : Finset E | S.card ≤ k} f p ≤
      worstCaseUtility f p (hybridCardPolicy f p k) ∧
    (1 - Real.exp (- ((k / 2 : ℕ) : ℝ) / (k : ℝ))) *
        avgCaseOpt {S : Finset E | S.card ≤ k} f p ≤
      (hybridCardPolicy f p k).expectedUtility f p := by
  refine ⟨worstCaseUtility_hybridCardPolicy_ge hf0 hwm hws hmd k, ?_⟩
  have h0 : (∅ : Finset E) ∈ {S : Finset E | S.card ≤ k} := by simp
  have havg_nn : 0 ≤ avgCaseOpt {S : Finset E | S.card ≤ k} f p :=
    avgCaseOpt_nonneg h0 hf0 p
  have hdiv :
      (((k / 2 : ℕ) : ℝ) / (k : ℝ)) ≤ ((((k + 1) / 2 : ℕ) : ℝ) / (k : ℝ)) := by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg k)
    exact_mod_cast (by omega : k / 2 ≤ (k + 1) / 2)
  have hexp :
      Real.exp (- (((k + 1) / 2 : ℕ) : ℝ) / (k : ℝ)) ≤
        Real.exp (- ((k / 2 : ℕ) : ℝ) / (k : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div]
    exact neg_le_neg hdiv
  have hcoeff :
      1 - Real.exp (- ((k / 2 : ℕ) : ℝ) / (k : ℝ)) ≤
        1 - Real.exp (- (((k + 1) / 2 : ℕ) : ℝ) / (k : ℝ)) :=
    sub_le_sub_left hexp 1
  exact (mul_le_mul_of_nonneg_right hcoeff havg_nn).trans
    (expectedUtility_hybridCardPolicy_ge hf0 hwm has k)

/-- **Theorem 4 (`thm:4`, robustness-ratio form)**: whenever both `worstCaseOpt` and `avgCaseOpt`
are strictly positive, `robustnessRatio` of `hybridCardPolicy f p k` is at least
`1 - exp (- (k / 2 : ℕ) / k)`. -/
theorem robustnessRatio_hybridCardPolicy_ge {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf0 : ∀ S φ, 0 ≤ f S φ) (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (has : IsAdaptiveSubmodular f p) (hmd : IsMinimalDependent f p) (k : ℕ)
    (hwcOpt : 0 < worstCaseOpt {S : Finset E | S.card ≤ k} f p)
    (havgOpt : 0 < avgCaseOpt {S : Finset E | S.card ≤ k} f p) :
    1 - Real.exp (- ((k / 2 : ℕ) : ℝ) / (k : ℝ)) ≤
      robustnessRatio {S : Finset E | S.card ≤ k} f p (hybridCardPolicy f p k) := by
  obtain ⟨hwc, havg⟩ := hybridCardPolicy_simultaneous_approx hf0 hwm hws has hmd k
  rw [robustnessRatio_def, le_min_iff]
  exact ⟨(le_div_iff₀ hwcOpt).mpr hwc, (le_div_iff₀ havgOpt).mpr havg⟩

end HybridCard

section Asymptotics

/-! ### Quantitative bounds and `1 - e^{-1/2}` asymptotic limit -/

/-- Upper bound for the Theorem 4 guarantee: `1 - exp (- (k / 2 : ℕ) / k) ≤ 1 - exp (- (1 / 2))`
for all `k : ℕ`. -/
theorem one_sub_exp_div_le_one_sub_exp_half (k : ℕ) :
    1 - Real.exp (- ((k / 2 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 - Real.exp (- (1 / 2 : ℝ)) := by
  have hdiv : ((k / 2 : ℕ) : ℝ) / (k : ℝ) ≤ 1 / 2 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hmul : (2 : ℝ) * ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (by omega : 2 * (k / 2) ≤ k)
      rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
  have hexp : Real.exp (- (1 / 2 : ℝ)) ≤ Real.exp (- ((k / 2 : ℕ) : ℝ) / (k : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div]
    exact neg_le_neg hdiv
  linarith

/-- Quantitative lower bound for the Theorem 4 guarantee when `1 ≤ k`:
`1 - exp (- (1 / 2) + 1 / (2 * k)) ≤ 1 - exp (- (k / 2 : ℕ) / k)`. -/
theorem one_sub_exp_half_sub_le {k : ℕ} (hk : 1 ≤ k) :
    1 - Real.exp (- (1 / 2 : ℝ) + 1 / (2 * (k : ℝ))) ≤
      1 - Real.exp (- ((k / 2 : ℕ) : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hmul : (k : ℝ) - 1 ≤ 2 * ((k / 2 : ℕ) : ℝ) := by
    have h1 : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : k ≤ 2 * (k / 2) + 1)
    linarith
  have hdiv : 1 / 2 - 1 / (2 * (k : ℝ)) ≤ ((k / 2 : ℕ) : ℝ) / (k : ℝ) := by
    have hrew : 1 / 2 - 1 / (2 * (k : ℝ)) = ((k : ℝ) - 1) / (2 * (k : ℝ)) := by
      field_simp [hk_pos.ne']
    rw [hrew, div_le_div_iff₀ h2k_pos hk_pos]
    nlinarith
  have hexp :
      Real.exp (- ((k / 2 : ℕ) : ℝ) / (k : ℝ)) ≤
        Real.exp (- (1 / 2 : ℝ) + 1 / (2 * (k : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div]
    linarith
  linarith

/-- Asymptotics of Theorem 4: `1 - exp (- (k / 2 : ℕ) / k)` converges to `1 - exp (- (1 / 2))`
as `k → ∞`. -/
theorem tendsto_hybridCard_ratio :
    Filter.Tendsto (fun k : ℕ ↦ 1 - Real.exp (- ((k / 2 : ℕ) : ℝ) / (k : ℝ)))
      Filter.atTop (nhds (1 - Real.exp (- (1 / 2 : ℝ)))) := by
  have hdiv_upper : ∀ k : ℕ, ((k / 2 : ℕ) : ℝ) / (k : ℝ) ≤ 1 / 2 := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hmul : (2 : ℝ) * ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (by omega : 2 * (k / 2) ≤ k)
      rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
  have hdiv_lower : ∀ᶠ k : ℕ in Filter.atTop,
      (1 / 2 : ℝ) - 1 / (2 * (k : ℝ)) ≤ ((k / 2 : ℕ) : ℝ) / (k : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have h1 : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : k ≤ 2 * (k / 2) + 1)
    have hrew : (1 / 2 : ℝ) - 1 / (2 * (k : ℝ)) = ((k : ℝ) - 1) / (2 * (k : ℝ)) := by
      field_simp [hk_pos.ne']
    rw [hrew, div_le_div_iff₀ h2k_pos hk_pos]
    nlinarith
  have hlim_inv :
      Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) - 1 / (2 * (k : ℝ)))
        Filter.atTop (nhds (1 / 2 : ℝ)) := by
    have hinv : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hhalf_inv :
        Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * (k : ℝ)⁻¹)
          Filter.atTop (nhds ((1 / 2 : ℝ) - (1 / 2 : ℝ) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
    have hfun :
        (fun k : ℕ ↦ (1 / 2 : ℝ) - 1 / (2 * (k : ℝ))) =
          fun k : ℕ ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * (k : ℝ)⁻¹ :=
      funext fun k ↦ by ring
    rw [hfun]
    simpa using hhalf_inv
  have hlim_div :
      Filter.Tendsto (fun k : ℕ ↦ ((k / 2 : ℕ) : ℝ) / (k : ℝ))
        Filter.atTop (nhds (1 / 2 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_inv tendsto_const_nhds hdiv_lower
      (Filter.Eventually.of_forall hdiv_upper)
  have hlim_neg :
      Filter.Tendsto (fun k : ℕ ↦ - ((k / 2 : ℕ) : ℝ) / (k : ℝ))
        Filter.atTop (nhds (- (1 / 2 : ℝ))) := by
    simpa only [neg_div] using hlim_div.neg
  exact tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp hlim_neg)

end Asymptotics

end Papers.arxiv_2107_11333
