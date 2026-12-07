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

public import PaperLib.Optimization.AdaptiveSubmodular.IndepFamily
public import PaperLib.Optimization.AdaptiveSubmodular.Policy

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Worst-Case and Robust Adaptive Submodular Maximization

This module defines the paper-specific worst-case and robust adaptive submodular maximization
concepts from Sections 3.2, 3.3, 4.2, and 5.3 of Shaojie Tang, "Robust Adaptive Submodular
Maximization" (`arXiv:2107.11333v4`), built directly on `AdaptiveSubmodular` carriers:

* **Positive-probability support (`posSupport`)** and **conditional outcome sets
  (`condOutcomeSet`, `condOutcomes`)**: $U^+ = \{\phi \mid p(\phi) > 0\}$ and
  $O(e, \psi) = \{o \in O \mid \exists \phi \in U^+, \phi \sim \psi \wedge \phi(e) = o\}$.
* **Conditional expected utility (`condUtility`)** and **minimal dependency
  (`IsMinimalDependent`)**: $f(S, \psi) = \mathbb{E}[f(S, \Phi) \mid \Phi \sim \psi]$ and
  $f(\mathrm{dom}(\psi), \psi) = f(\mathrm{dom}(\psi), \phi)$ for $\phi \in U^+$ with
  $\phi \sim \psi$.
* **Worst-case marginal utility and structural properties**: `worstCaseMarginal`
  ($f_{\mathrm{wc}}(e \mid \psi)$), `IsWorstCaseSubmodular`, `IsWorstCaseMonotone`, and the
  monotonicity bridges `worstCaseMarginal_le_condMarginal`,
  `IsWorstCaseMonotone.isAdaptiveMonotone`, and `IsWorstCaseMonotone.isPointwiseMonotone`.
* **Worst-case utilities, optima, and robustness ratios**: `detWorstCaseUtility`,
  `worstCaseUtility`, `IsFeasibleDetPolicy`, `worstCaseOpt`, `avgCaseOpt`, `robustnessRatio`,
  and `weightedRobustnessRatio`.

## Standard axioms

All definitions and theorems in this module rely only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2107_11333

open AdaptiveSubmodular

private lemma toReal_apply_eq_zero_iff {α : Type*} (p : PMF α) (a : α) :
    (p a).toReal = 0 ↔ a ∉ p.support := by
  rw [ENNReal.toReal_eq_zero_iff, or_iff_left (p.apply_ne_top a), PMF.mem_support_iff, not_not]

private lemma extend_val_of_mem {E O : Type*} {ψ : PartialRealization E O} {e : E}
    (he : e ∈ ψ.dom) :
    ψ.extend e (ψ.val ⟨e, he⟩) = ψ := by
  classical
  let φ : E → O := fun x ↦ if hx : x ∈ ψ.dom then ψ.val ⟨x, hx⟩ else ψ.val ⟨e, he⟩
  have hψ : ψ = PartialRealization.ofRestrict ψ.dom φ := by
    refine PartialRealization.eq_of_dom_eq rfl fun x ↦ ?_
    rw [PartialRealization.val_ofRestrict]
    simp [φ, x.2]
  have hφe : φ e = ψ.val ⟨e, he⟩ := by simp [φ, he]
  calc
    ψ.extend e (ψ.val ⟨e, he⟩)
        = (PartialRealization.ofRestrict ψ.dom φ).extend e (φ e) := by rw [← hψ, hφe]
    _ = PartialRealization.ofRestrict (insert e ψ.dom) φ :=
        PartialRealization.extend_eq_ofRestrict ψ.dom φ e
    _ = PartialRealization.ofRestrict ψ.dom φ := by rw [Finset.insert_eq_of_mem he]
    _ = ψ := hψ.symm

section SupportAndOutcomes

variable {E O : Type*} [Fintype E] [Fintype O]

/-! ### Positive-probability support and conditional outcome sets -/

/-- The finite set `U^+` of full realizations `φ : E → O` having positive prior probability under
`p`. -/
noncomputable def posSupport (p : PMF (E → O)) : Finset (E → O) := by
  classical
  exact Finset.univ.filter (fun φ ↦ p φ ≠ 0)

/-- Membership in `posSupport p` holds if and only if `φ ∈ p.support`. -/
@[simp]
theorem mem_posSupport_iff {p : PMF (E → O)} {φ : E → O} :
    φ ∈ posSupport p ↔ φ ∈ p.support := by
  unfold posSupport
  classical
  simp [PMF.mem_support_iff]

/-- Every probability mass function `p` on `E → O` has nonempty positive support
`posSupport p`. -/
theorem posSupport_nonempty (p : PMF (E → O)) : (posSupport p).Nonempty := by
  obtain ⟨φ, hφ⟩ := p.support_nonempty
  exact ⟨φ, mem_posSupport_iff.mpr hφ⟩

end SupportAndOutcomes

section CondOutcomeSet

variable {E O : Type*}

/-- The set `O(e, ψ)` of possible outcomes of item `e` conditioned on partial realization `ψ`
under prior `p`. -/
def condOutcomeSet (p : PMF (E → O)) (e : E) (ψ : PartialRealization E O) : Set O :=
  {o : O | ∃ φ ∈ p.support, ψ.ConsistentWith φ ∧ φ e = o}

/-- Definitional formula for `condOutcomeSet`. -/
theorem condOutcomeSet_def (p : PMF (E → O)) (e : E) (ψ : PartialRealization E O) :
    condOutcomeSet p e ψ = {o : O | ∃ φ ∈ p.support, ψ.ConsistentWith φ ∧ φ e = o} := by
  unfold condOutcomeSet
  rfl

/-- Membership characterization for `condOutcomeSet`. -/
@[simp]
theorem mem_condOutcomeSet_iff {p : PMF (E → O)} {e : E} {ψ : PartialRealization E O} {o : O} :
    o ∈ condOutcomeSet p e ψ ↔ ∃ φ ∈ p.support, ψ.ConsistentWith φ ∧ φ e = o := by
  unfold condOutcomeSet
  rfl

end CondOutcomeSet

section CondOutcomes

variable {E O : Type*} [Fintype E] [Fintype O]

/-- The finite set `O(e, ψ)` of possible outcomes of item `e` conditioned on partial realization
`ψ` under prior `p`. -/
noncomputable def condOutcomes (p : PMF (E → O)) (e : E) (ψ : PartialRealization E O) :
    Finset O := by
  classical
  exact ((posSupport p).filter (fun φ ↦ ψ.ConsistentWith φ)).image (fun φ ↦ φ e)

/-- Membership characterization for `condOutcomes`. -/
@[simp]
theorem mem_condOutcomes_iff {p : PMF (E → O)} {e : E} {ψ : PartialRealization E O} {o : O} :
    o ∈ condOutcomes p e ψ ↔ ∃ φ ∈ p.support, ψ.ConsistentWith φ ∧ φ e = o := by
  unfold condOutcomes
  classical
  simp [PMF.mem_support_iff, and_assoc]

/-- Coercing `condOutcomes p e ψ` to `Set O` equals `condOutcomeSet p e ψ`. -/
@[simp]
theorem coe_condOutcomes (p : PMF (E → O)) (e : E) (ψ : PartialRealization E O) :
    (condOutcomes p e ψ : Set O) = condOutcomeSet p e ψ := by
  ext o
  simp

/-- When `0 < probConsistent p ψ`, the conditional outcome set `condOutcomes p e ψ` is
nonempty. -/
theorem condOutcomes_nonempty {p : PMF (E → O)} (e : E) {ψ : PartialRealization E O}
    (hψ : 0 < probConsistent p ψ) : (condOutcomes p e ψ).Nonempty := by
  obtain ⟨φ, hφ, hcons⟩ := probConsistent_pos_iff.mp hψ
  exact ⟨φ e, mem_condOutcomes_iff.mpr ⟨φ, hφ, hcons, rfl⟩⟩

/-- Conditional outcome sets are antitone along the sub-realization order `ψ ≤ ψ'`. -/
theorem condOutcomes_anti (p : PMF (E → O)) (e : E) {ψ ψ' : PartialRealization E O}
    (hle : ψ ≤ ψ') : condOutcomes p e ψ' ⊆ condOutcomes p e ψ := by
  intro o ho
  obtain ⟨φ, hφ, hcons, heq⟩ := mem_condOutcomes_iff.mp ho
  exact mem_condOutcomes_iff.mpr ⟨φ, hφ, hcons.of_le hle, heq⟩

/-- For an unobserved item `e ∉ ψ.dom`, `o ∈ condOutcomes p e ψ` if and only if extending `ψ` by
`(e, o)` retains strictly positive consistency probability. -/
theorem mem_condOutcomes_iff_probConsistent_extend_pos {p : PMF (E → O)}
    {ψ : PartialRealization E O} {e : E} (he : e ∉ ψ.dom) {o : O} :
    o ∈ condOutcomes p e ψ ↔ 0 < probConsistent p (ψ.extend e o) := by
  rw [mem_condOutcomes_iff, probConsistent_pos_iff]
  simp_rw [PartialRealization.extend_consistentWith_iff he]

/-- For an already-observed item `e ∈ ψ.dom` with `0 < probConsistent p ψ`, `condOutcomes p e ψ`
is the singleton `{ψ.val ⟨e, he⟩}`. -/
theorem condOutcomes_of_mem {p : PMF (E → O)} {ψ : PartialRealization E O}
    (hψ : 0 < probConsistent p ψ) {e : E} (he : e ∈ ψ.dom) :
    condOutcomes p e ψ = {ψ.val ⟨e, he⟩} := by
  classical
  ext o
  rw [mem_condOutcomes_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨φ, _, hcons, rfl⟩
    exact (hcons ⟨e, he⟩).symm
  · rintro rfl
    obtain ⟨φ, hφ, hcons⟩ := probConsistent_pos_iff.mp hψ
    exact ⟨φ, hφ, hcons, (hcons ⟨e, he⟩).symm⟩

/-- At the empty partial realization `⊥`, `o ∈ condOutcomes p e ⊥` if and only if some realization
in `p.support` assigns `o` to `e`. -/
theorem condOutcomes_bot_iff {p : PMF (E → O)} {e : E} {o : O} :
    o ∈ condOutcomes p e ⊥ ↔ ∃ φ ∈ p.support, φ e = o := by
  simp

/-- `condOutcomes p e ψ` is empty if and only if `probConsistent p ψ = 0`. -/
theorem condOutcomes_eq_empty_iff {p : PMF (E → O)} (e : E) {ψ : PartialRealization E O} :
    condOutcomes p e ψ = ∅ ↔ probConsistent p ψ = 0 := by
  rw [Finset.eq_empty_iff_forall_notMem, probConsistent_eq_zero_iff]
  simp only [mem_condOutcomes_iff, not_exists, not_and]
  exact ⟨fun h φ hφ hcons ↦ h (φ e) φ hφ hcons rfl, fun h _ φ hφ hcons _ ↦ h φ hφ hcons⟩

end CondOutcomes

section CondUtilityAndMinDep

variable {E O : Type*} [Fintype E] [Fintype O]

/-! ### Conditional expected utility and minimal dependency -/

/-- Conditional expected utility `f(S, ψ) = 𝔼_{Φ ∼ p}[f(S, Φ) ∣ Φ ∼ ψ]`, defaulting to `0` by
real division when `probConsistent p ψ = 0`. -/
noncomputable def condUtility (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (S : Finset E)
    (ψ : PartialRealization E O) : ℝ := by
  classical
  exact (∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal * f S φ else 0) /
    probConsistent p ψ

/-- Definitional finite-sum formula for `condUtility`. -/
theorem condUtility_def [DecidableEq E] (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (S : Finset E) (ψ : PartialRealization E O) :
    condUtility f p S ψ =
      (∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal * f S φ else 0) /
        probConsistent p ψ := by
  unfold condUtility
  convert rfl

/-- Unconditional division-free identity for `probConsistent p ψ * condUtility f p S ψ`. -/
theorem probConsistent_mul_condUtility [DecidableEq E] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (S : Finset E) (ψ : PartialRealization E O) :
    probConsistent p ψ * condUtility f p S ψ =
      ∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal * f S φ else 0 := by
  rw [condUtility_def]
  by_cases h0 : probConsistent p ψ = 0
  · rw [h0, zero_mul]
    symm
    refine Finset.sum_eq_zero fun φ _ ↦ ?_
    by_cases hcons : ψ.ConsistentWith φ
    · have hnsupp : φ ∉ p.support := fun hφ ↦ probConsistent_eq_zero_iff.mp h0 φ hφ hcons
      simp only [hcons, ↓reduceIte, (toReal_apply_eq_zero_iff p φ).mpr hnsupp, zero_mul]
    · simp only [hcons, ↓reduceIte]
  · exact mul_div_cancel₀ _ h0

/-- Nonnegativity of `condUtility` whenever `f` is everywhere nonnegative. -/
theorem condUtility_nonneg {f : Finset E → (E → O) → ℝ} (hf : ∀ S φ, 0 ≤ f S φ)
    (p : PMF (E → O)) (S : Finset E) (ψ : PartialRealization E O) :
    0 ≤ condUtility f p S ψ := by
  classical
  rw [condUtility_def]
  refine div_nonneg (Finset.sum_nonneg fun φ _ ↦ ?_) (probConsistent_nonneg p ψ)
  split_ifs
  · exact mul_nonneg ENNReal.toReal_nonneg (hf S φ)
  · exact le_rfl

/-- Minimal dependency of `f` under prior `p`: for any partial realization `ψ` and realization
`φ ∈ p.support` consistent with `ψ`, `condUtility f p ψ.dom ψ = f ψ.dom φ`. -/
def IsMinimalDependent (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) : Prop :=
  ∀ ⦃ψ : PartialRealization E O⦄ ⦃φ : E → O⦄,
    φ ∈ p.support → ψ.ConsistentWith φ → condUtility f p ψ.dom ψ = f ψ.dom φ

/-- Definitional formula for `IsMinimalDependent`. -/
theorem isMinimalDependent_def (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    IsMinimalDependent f p =
      (∀ ⦃ψ : PartialRealization E O⦄ ⦃φ : E → O⦄,
        φ ∈ p.support → ψ.ConsistentWith φ → condUtility f p ψ.dom ψ = f ψ.dom φ) := by
  unfold IsMinimalDependent
  rfl

/-- Quantifier characterization of `IsMinimalDependent`. -/
@[simp]
theorem isMinimalDependent_iff {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} :
    IsMinimalDependent f p ↔
      ∀ ⦃ψ : PartialRealization E O⦄ ⦃φ : E → O⦄,
        φ ∈ p.support → ψ.ConsistentWith φ → condUtility f p ψ.dom ψ = f ψ.dom φ := by
  unfold IsMinimalDependent
  exact Iff.rfl

/-- Equivalent characterization of `IsMinimalDependent`: on `p.support`, `f S φ` depends only on
the restriction of `φ` to `S`. -/
theorem isMinimalDependent_iff_eq_on_support {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} :
    IsMinimalDependent f p ↔
      ∀ ⦃S : Finset E⦄ ⦃φ₁ φ₂ : E → O⦄,
        φ₁ ∈ p.support → φ₂ ∈ p.support → (∀ e ∈ S, φ₁ e = φ₂ e) → f S φ₁ = f S φ₂ := by
  classical
  constructor
  · intro hmd S φ₁ φ₂ h₁ h₂ heq
    let ψ := PartialRealization.ofRestrict S φ₁
    have hc₁ : ψ.ConsistentWith φ₁ := PartialRealization.ofRestrict_consistentWith_self S φ₁
    have hc₂ : ψ.ConsistentWith φ₂ :=
      PartialRealization.ofRestrict_consistentWith_iff.mpr heq
    have hdom : ψ.dom = S := PartialRealization.dom_ofRestrict S φ₁
    rw [isMinimalDependent_iff] at hmd
    calc
      f S φ₁ = condUtility f p S ψ := by simpa [hdom] using (hmd h₁ hc₁).symm
      _ = f S φ₂ := by simpa [hdom] using hmd h₂ hc₂
  · intro heq
    rw [isMinimalDependent_iff]
    intro ψ φ hφ hcons
    have hpos : 0 < probConsistent p ψ := probConsistent_pos_iff.mpr ⟨φ, hφ, hcons⟩
    have hnum :
        (∑ φ' : E → O, if ψ.ConsistentWith φ' then (p φ').toReal * f ψ.dom φ' else 0) =
          probConsistent p ψ * f ψ.dom φ := by
      rw [probConsistent_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun φ' _ ↦ ?_
      by_cases hcons' : ψ.ConsistentWith φ'
      · by_cases hφ' : φ' ∈ p.support
        · have hag : ∀ e ∈ ψ.dom, φ' e = φ e := fun e he ↦
            ((PartialRealization.consistentWith_iff_forall_mem.mp hcons') e he).symm.trans
              ((PartialRealization.consistentWith_iff_forall_mem.mp hcons) e he)
          simp only [hcons', ↓reduceIte, heq hφ' hφ hag]
        · have hz : (p φ').toReal = 0 := (toReal_apply_eq_zero_iff p φ').mpr hφ'
          simp only [hcons', ↓reduceIte, hz, zero_mul]
      · simp only [hcons', ↓reduceIte, zero_mul]
    rw [condUtility_def, hnum, mul_div_cancel_left₀ _ hpos.ne']

/-- Eliminate `IsMinimalDependent` at any consistent partial realization `ψ`. -/
theorem IsMinimalDependent.condUtility_eq {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hmd : IsMinimalDependent f p) {ψ : PartialRealization E O} {φ : E → O}
    (hφ : φ ∈ p.support) (hcons : ψ.ConsistentWith φ) :
    condUtility f p ψ.dom ψ = f ψ.dom φ :=
  (isMinimalDependent_iff.mp hmd) hφ hcons

/-- Eliminate `IsMinimalDependent` on a restriction `PartialRealization.ofRestrict S φ`. -/
theorem IsMinimalDependent.condUtility_ofRestrict {f : Finset E → (E → O) → ℝ}
    {p : PMF (E → O)} (hmd : IsMinimalDependent f p) (S : Finset E) {φ : E → O}
    (hφ : φ ∈ p.support) :
    condUtility f p S (PartialRealization.ofRestrict S φ) = f S φ := by
  have h := hmd.condUtility_eq hφ (PartialRealization.ofRestrict_consistentWith_self S φ)
  simpa only [PartialRealization.dom_ofRestrict] using h

/-- Eliminate `IsMinimalDependent` to deduce equality of `f S φ₁` and `f S φ₂` when `φ₁` and
`φ₂` belong to `p.support` and agree on `S`. -/
theorem IsMinimalDependent.eq_on_support {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hmd : IsMinimalDependent f p) {S : Finset E} {φ₁ φ₂ : E → O}
    (h₁ : φ₁ ∈ p.support) (h₂ : φ₂ ∈ p.support) (heq : ∀ e ∈ S, φ₁ e = φ₂ e) :
    f S φ₁ = f S φ₂ :=
  isMinimalDependent_iff_eq_on_support.mp hmd h₁ h₂ heq

end CondUtilityAndMinDep

section WorstCaseMarginal

variable {E O : Type*} [Fintype E] [Fintype O] [DecidableEq E]

/-! ### Worst-case marginal utility, submodularity, and monotonicity -/

/-- Worst-case marginal utility `f_{wc}(e ∣ ψ)` of item `e` given partial realization `ψ` under
prior `p`, defaulting to `0` when `condOutcomes p e ψ` is empty. -/
noncomputable def worstCaseMarginal (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (e : E)
    (ψ : PartialRealization E O) : ℝ :=
  if h : (condOutcomes p e ψ).Nonempty then
    (condOutcomes p e ψ).inf' h (fun o ↦
      condUtility f p (insert e ψ.dom) (ψ.extend e o) - condUtility f p ψ.dom ψ)
  else 0

/-- Definitional formula for `worstCaseMarginal`. -/
theorem worstCaseMarginal_def (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (e : E)
    (ψ : PartialRealization E O) :
    worstCaseMarginal f p e ψ =
      if h : (condOutcomes p e ψ).Nonempty then
        (condOutcomes p e ψ).inf' h (fun o ↦
          condUtility f p (insert e ψ.dom) (ψ.extend e o) - condUtility f p ψ.dom ψ)
      else 0 := by
  unfold worstCaseMarginal
  rfl

/-- When `0 < probConsistent p ψ`, `worstCaseMarginal f p e ψ` equals the finite minimum over
`condOutcomes p e ψ`. -/
theorem worstCaseMarginal_eq_inf' (f : Finset E → (E → O) → ℝ) {p : PMF (E → O)} (e : E)
    {ψ : PartialRealization E O} (hψ : 0 < probConsistent p ψ) :
    worstCaseMarginal f p e ψ =
      (condOutcomes p e ψ).inf' (condOutcomes_nonempty e hψ) (fun o ↦
        condUtility f p (insert e ψ.dom) (ψ.extend e o) - condUtility f p ψ.dom ψ) := by
  rw [worstCaseMarginal_def]
  simp only [condOutcomes_nonempty e hψ, ↓reduceDIte]

/-- `worstCaseMarginal f p e ψ` is bounded above by the marginal gain at any outcome
`o ∈ condOutcomes p e ψ`. -/
theorem worstCaseMarginal_le_of_mem_condOutcomes (f : Finset E → (E → O) → ℝ) {p : PMF (E → O)}
    {e : E} {ψ : PartialRealization E O} {o : O} (ho : o ∈ condOutcomes p e ψ) :
    worstCaseMarginal f p e ψ ≤
      condUtility f p (insert e ψ.dom) (ψ.extend e o) - condUtility f p ψ.dom ψ := by
  have hne : (condOutcomes p e ψ).Nonempty := ⟨o, ho⟩
  rw [worstCaseMarginal_def]
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le _ ho

/-- When `0 < probConsistent p ψ`, `worstCaseMarginal f p e ψ` is attained at some outcome
`o ∈ condOutcomes p e ψ`. -/
theorem exists_mem_condOutcomes_worstCaseMarginal_eq (f : Finset E → (E → O) → ℝ)
    {p : PMF (E → O)} (e : E) {ψ : PartialRealization E O} (hψ : 0 < probConsistent p ψ) :
    ∃ o ∈ condOutcomes p e ψ,
      worstCaseMarginal f p e ψ =
        condUtility f p (insert e ψ.dom) (ψ.extend e o) - condUtility f p ψ.dom ψ := by
  rw [worstCaseMarginal_eq_inf' f e hψ]
  obtain ⟨o, ho, heq⟩ := Finset.exists_mem_eq_inf' (condOutcomes_nonempty e hψ)
    (fun o ↦ condUtility f p (insert e ψ.dom) (ψ.extend e o) - condUtility f p ψ.dom ψ)
  exact ⟨o, ho, heq⟩

/-- For any already-observed item `e ∈ ψ.dom`, the worst-case marginal utility vanishes. -/
@[simp]
theorem worstCaseMarginal_of_mem (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    {ψ : PartialRealization E O} {e : E} (he : e ∈ ψ.dom) :
    worstCaseMarginal f p e ψ = 0 := by
  by_cases hψ : 0 < probConsistent p ψ
  · rw [worstCaseMarginal_eq_inf' f e hψ]
    have hsing : condOutcomes p e ψ = {ψ.val ⟨e, he⟩} := condOutcomes_of_mem hψ he
    have hext : ψ.extend e (ψ.val ⟨e, he⟩) = ψ := extend_val_of_mem he
    have hins : insert e ψ.dom = ψ.dom := Finset.insert_eq_of_mem he
    simp_rw [hsing, Finset.inf'_singleton, hins, hext, sub_self]
  · have hzero : probConsistent p ψ = 0 :=
      le_antisymm (le_of_not_gt hψ) (probConsistent_nonneg p ψ)
    have hempty : condOutcomes p e ψ = ∅ := (condOutcomes_eq_empty_iff e).mpr hzero
    rw [worstCaseMarginal_def]
    simp [hempty]

/-- Worst-case submodularity of `f` under prior `p`: for all `ψ ≤ ψ'` with
`0 < probConsistent p ψ'` and `e ∉ ψ'.dom`,
`worstCaseMarginal f p e ψ' ≤ worstCaseMarginal f p e ψ`. -/
def IsWorstCaseSubmodular (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) : Prop :=
  ∀ ⦃ψ ψ' : PartialRealization E O⦄, ψ ≤ ψ' → 0 < probConsistent p ψ' →
    ∀ ⦃e : E⦄, e ∉ ψ'.dom → worstCaseMarginal f p e ψ' ≤ worstCaseMarginal f p e ψ

/-- Definitional formula for `IsWorstCaseSubmodular`. -/
theorem isWorstCaseSubmodular_def (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    IsWorstCaseSubmodular f p =
      (∀ ⦃ψ ψ' : PartialRealization E O⦄, ψ ≤ ψ' → 0 < probConsistent p ψ' →
        ∀ ⦃e : E⦄, e ∉ ψ'.dom → worstCaseMarginal f p e ψ' ≤ worstCaseMarginal f p e ψ) := by
  unfold IsWorstCaseSubmodular
  rfl

/-- Quantifier characterization of `IsWorstCaseSubmodular`. -/
@[simp]
theorem isWorstCaseSubmodular_iff {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} :
    IsWorstCaseSubmodular f p ↔
      ∀ ⦃ψ ψ' : PartialRealization E O⦄, ψ ≤ ψ' → 0 < probConsistent p ψ' →
        ∀ ⦃e : E⦄, e ∉ ψ'.dom → worstCaseMarginal f p e ψ' ≤ worstCaseMarginal f p e ψ := by
  unfold IsWorstCaseSubmodular
  exact Iff.rfl

/-- Eliminate `IsWorstCaseSubmodular` to obtain diminishing worst-case marginal returns. -/
theorem IsWorstCaseSubmodular.worstCaseMarginal_le {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hws : IsWorstCaseSubmodular f p) {ψ ψ' : PartialRealization E O} (hle : ψ ≤ ψ')
    (hψ' : 0 < probConsistent p ψ') {e : E} (he : e ∉ ψ'.dom) :
    worstCaseMarginal f p e ψ' ≤ worstCaseMarginal f p e ψ :=
  (isWorstCaseSubmodular_iff.mp hws) hle hψ' he

/-- Worst-case monotonicity of `f` under prior `p`: for every `ψ` with `0 < probConsistent p ψ`
and every unobserved `e ∉ ψ.dom`, `0 ≤ worstCaseMarginal f p e ψ`. -/
def IsWorstCaseMonotone (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) : Prop :=
  ∀ ⦃ψ : PartialRealization E O⦄, 0 < probConsistent p ψ →
    ∀ ⦃e : E⦄, e ∉ ψ.dom → 0 ≤ worstCaseMarginal f p e ψ

/-- Definitional formula for `IsWorstCaseMonotone`. -/
theorem isWorstCaseMonotone_def (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    IsWorstCaseMonotone f p =
      (∀ ⦃ψ : PartialRealization E O⦄, 0 < probConsistent p ψ →
        ∀ ⦃e : E⦄, e ∉ ψ.dom → 0 ≤ worstCaseMarginal f p e ψ) := by
  unfold IsWorstCaseMonotone
  rfl

/-- Quantifier characterization of `IsWorstCaseMonotone`. -/
@[simp]
theorem isWorstCaseMonotone_iff {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} :
    IsWorstCaseMonotone f p ↔
      ∀ ⦃ψ : PartialRealization E O⦄, 0 < probConsistent p ψ →
        ∀ ⦃e : E⦄, e ∉ ψ.dom → 0 ≤ worstCaseMarginal f p e ψ := by
  unfold IsWorstCaseMonotone
  exact Iff.rfl

/-- Eliminate `IsWorstCaseMonotone` for any item `e : E` (including `e ∈ ψ.dom`). -/
theorem IsWorstCaseMonotone.worstCaseMarginal_nonneg {f : Finset E → (E → O) → ℝ}
    {p : PMF (E → O)} (hwm : IsWorstCaseMonotone f p) {ψ : PartialRealization E O}
    (hψ : 0 < probConsistent p ψ) (e : E) :
    0 ≤ worstCaseMarginal f p e ψ := by
  by_cases he : e ∈ ψ.dom
  · rw [worstCaseMarginal_of_mem f p he]
  · exact (isWorstCaseMonotone_iff.mp hwm) hψ he

/-- Every worst-case marginal utility is bounded above by the conditional expected marginal
utility at any positive-probability partial realization `ψ`. -/
theorem worstCaseMarginal_le_condMarginal (f : Finset E → (E → O) → ℝ) {p : PMF (E → O)} (e : E)
    {ψ : PartialRealization E O} (hψ : 0 < probConsistent p ψ) :
    worstCaseMarginal f p e ψ ≤ condMarginal f p e ψ := by
  by_cases he : e ∈ ψ.dom
  · rw [worstCaseMarginal_of_mem f p he, condMarginal_of_mem f p he]
  · have hsum_ext :
        (∑ o : O, probConsistent p (ψ.extend e o) *
          condUtility f p (insert e ψ.dom) (ψ.extend e o)) =
          ∑ φ : E → O,
            if ψ.ConsistentWith φ then (p φ).toReal * f (insert e ψ.dom) φ else 0 := by
      classical
      simp_rw [probConsistent_mul_condUtility]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      simp only [PartialRealization.extend_consistentWith_iff he]
      by_cases hcons : ψ.ConsistentWith φ
      · simp only [hcons, true_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      · simp only [hcons, false_and, ↓reduceIte, Finset.sum_const_zero]
    have hmul_cond :
        probConsistent p ψ * condMarginal f p e ψ =
          ∑ o : O, probConsistent p (ψ.extend e o) *
            (condUtility f p (insert e ψ.dom) (ψ.extend e o) - condUtility f p ψ.dom ψ) := by
      rw [probConsistent_mul_condMarginal]
      have hsplit :
          (∑ φ : E → O,
            if ψ.ConsistentWith φ then (p φ).toReal * (f (insert e ψ.dom) φ - f ψ.dom φ)
            else 0) =
            (∑ φ : E → O,
              if ψ.ConsistentWith φ then (p φ).toReal * f (insert e ψ.dom) φ else 0) -
              ∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal * f ψ.dom φ else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun φ _ ↦ ?_
        split_ifs <;> ring
      rw [hsplit, ← hsum_ext, ← probConsistent_mul_condUtility,
        ← sum_probConsistent_extend p he, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun o _ ↦ by ring
    have hmul_wc :
        probConsistent p ψ * worstCaseMarginal f p e ψ ≤
          probConsistent p ψ * condMarginal f p e ψ := by
      rw [hmul_cond, ← sum_probConsistent_extend p he, Finset.sum_mul]
      refine Finset.sum_le_sum fun o _ ↦ ?_
      by_cases ho : o ∈ condOutcomes p e ψ
      · exact mul_le_mul_of_nonneg_left (worstCaseMarginal_le_of_mem_condOutcomes f ho)
          (probConsistent_nonneg p (ψ.extend e o))
      · have hnotpos : ¬ 0 < probConsistent p (ψ.extend e o) := by
          rwa [← mem_condOutcomes_iff_probConsistent_extend_pos he]
        have hzero : probConsistent p (ψ.extend e o) = 0 :=
          le_antisymm (le_of_not_gt hnotpos) (probConsistent_nonneg p (ψ.extend e o))
        simp [hzero]
    exact le_of_mul_le_mul_left hmul_wc hψ

/-- Worst-case monotonicity implies adaptive monotonicity. -/
theorem IsWorstCaseMonotone.isAdaptiveMonotone {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hwm : IsWorstCaseMonotone f p) : IsAdaptiveMonotone f p := by
  intro ψ hψ e
  exact (hwm.worstCaseMarginal_nonneg hψ e).trans (worstCaseMarginal_le_condMarginal f e hψ)

/-- Worst-case monotonicity together with minimal dependency implies pointwise monotonicity on
`p.support`. -/
theorem IsWorstCaseMonotone.isPointwiseMonotone {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hwm : IsWorstCaseMonotone f p) (hmd : IsMinimalDependent f p) : IsPointwiseMonotone f p := by
  intro φ hφ
  refine monotone_iff_marginalReturn_nonneg.mpr fun S e he ↦ ?_
  rw [marginalReturn_def]
  let ψ := PartialRealization.ofRestrict S φ
  have hcons : ψ.ConsistentWith φ := PartialRealization.ofRestrict_consistentWith_self S φ
  have hpos : 0 < probConsistent p ψ := probConsistent_pos_iff.mpr ⟨φ, hφ, hcons⟩
  have hdom : ψ.dom = S := PartialRealization.dom_ofRestrict S φ
  have heψ : e ∉ ψ.dom := hdom ▸ he
  have h0 : 0 ≤ worstCaseMarginal f p e ψ := (isWorstCaseMonotone_iff.mp hwm) hpos heψ
  have ho : φ e ∈ condOutcomes p e ψ := mem_condOutcomes_iff.mpr ⟨φ, hφ, hcons, rfl⟩
  have hle := h0.trans (worstCaseMarginal_le_of_mem_condOutcomes f ho)
  have hext : ψ.extend e (φ e) = PartialRealization.ofRestrict (insert e S) φ :=
    PartialRealization.extend_eq_ofRestrict S φ e
  rw [hdom, hext, hmd.condUtility_ofRestrict (insert e S) hφ,
    hmd.condUtility_ofRestrict S hφ] at hle
  exact hle

end WorstCaseMarginal

section FeasibleDet

variable {E O : Type*}

/-! ### Feasible deterministic policies -/

/-- Feasibility of a deterministic policy `d` with respect to `ℐ` on `p.support`. -/
def IsFeasibleDetPolicy (ℐ : Set (Finset E)) (p : PMF (E → O)) (d : DetPolicy E O) : Prop :=
  ∀ φ ∈ p.support, d.selectedSet φ ∈ ℐ

/-- Definitional formula for `IsFeasibleDetPolicy`. -/
theorem isFeasibleDetPolicy_def (ℐ : Set (Finset E)) (p : PMF (E → O)) (d : DetPolicy E O) :
    IsFeasibleDetPolicy ℐ p d = (∀ φ ∈ p.support, d.selectedSet φ ∈ ℐ) := by
  unfold IsFeasibleDetPolicy
  rfl

/-- Characterization of `IsFeasibleDetPolicy`. -/
@[simp]
theorem isFeasibleDetPolicy_iff {ℐ : Set (Finset E)} {p : PMF (E → O)} {d : DetPolicy E O} :
    IsFeasibleDetPolicy ℐ p d ↔ ∀ φ ∈ p.support, d.selectedSet φ ∈ ℐ := by
  unfold IsFeasibleDetPolicy
  exact Iff.rfl

/-- An embedded deterministic policy `AdaptivePolicy.ofDet d` is feasible if and only if
`IsFeasibleDetPolicy ℐ p d`. -/
theorem isFeasiblePolicy_ofDet_iff {ℐ : Set (Finset E)} {p : PMF (E → O)}
    {d : DetPolicy E O} :
    (AdaptivePolicy.ofDet d).IsFeasiblePolicy ℐ p ↔ IsFeasibleDetPolicy ℐ p d := by
  simp [AdaptivePolicy.isFeasiblePolicy_iff, AdaptivePolicy.law_ofDet]

/-- `DetPolicy.done` is feasible whenever `∅ ∈ ℐ`. -/
theorem isFeasibleDetPolicy_done {ℐ : Set (Finset E)} (h0 : ∅ ∈ ℐ) (p : PMF (E → O)) :
    IsFeasibleDetPolicy ℐ p DetPolicy.done := by
  intro φ _
  simpa only [DetPolicy.selectedSet_done] using h0

end FeasibleDet

section WorstCaseUtilitiesAndRatios

variable {E O : Type*} [Fintype E] [Fintype O]

/-! ### Worst-case utilities, optimal baselines, and robustness ratios -/

/-- Worst-case utility `f_{wc}(d)` of a deterministic policy `d` over all positive-probability
realizations `posSupport p`. -/
noncomputable def detWorstCaseUtility (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (d : DetPolicy E O) : ℝ :=
  (posSupport p).inf' (posSupport_nonempty p) (fun φ ↦ f (d.selectedSet φ) φ)

/-- Definitional formula for `detWorstCaseUtility`. -/
theorem detWorstCaseUtility_def (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (d : DetPolicy E O) :
    detWorstCaseUtility f p d =
      (posSupport p).inf' (posSupport_nonempty p) (fun φ ↦ f (d.selectedSet φ) φ) := by
  unfold detWorstCaseUtility
  rfl

/-- `detWorstCaseUtility f p d` is bounded above by `f (d.selectedSet φ) φ` for every
`φ ∈ p.support`. -/
theorem detWorstCaseUtility_le (f : Finset E → (E → O) → ℝ) {p : PMF (E → O)}
    (d : DetPolicy E O) {φ : E → O} (hφ : φ ∈ p.support) :
    detWorstCaseUtility f p d ≤ f (d.selectedSet φ) φ := by
  rw [detWorstCaseUtility_def]
  exact Finset.inf'_le _ (mem_posSupport_iff.mpr hφ)

/-- `detWorstCaseUtility f p d` is attained at some realization `φ ∈ p.support`. -/
theorem exists_mem_support_detWorstCaseUtility_eq (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (d : DetPolicy E O) :
    ∃ φ ∈ p.support, detWorstCaseUtility f p d = f (d.selectedSet φ) φ := by
  rw [detWorstCaseUtility_def]
  obtain ⟨φ, hφ, heq⟩ :=
    Finset.exists_mem_eq_inf' (posSupport_nonempty p) (fun φ ↦ f (d.selectedSet φ) φ)
  exact ⟨φ, mem_posSupport_iff.mp hφ, heq⟩

/-- Lower-bound characterization for `detWorstCaseUtility f p d`. -/
theorem le_detWorstCaseUtility_iff {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    {d : DetPolicy E O} {c : ℝ} :
    c ≤ detWorstCaseUtility f p d ↔ ∀ φ ∈ p.support, c ≤ f (d.selectedSet φ) φ := by
  rw [detWorstCaseUtility_def, Finset.le_inf'_iff]
  simp_rw [mem_posSupport_iff]

/-- Nonnegativity of `detWorstCaseUtility` when `f` is everywhere nonnegative. -/
theorem detWorstCaseUtility_nonneg {f : Finset E → (E → O) → ℝ} (hf : ∀ S φ, 0 ≤ f S φ)
    (p : PMF (E → O)) (d : DetPolicy E O) : 0 ≤ detWorstCaseUtility f p d :=
  le_detWorstCaseUtility_iff.mpr fun φ _ ↦ hf _ φ

/-- Expected worst-case utility `\tilde{f}_{wc}(π)` of an adaptive policy `π`, minimizing the
policy-averaged utility `𝔼_{D ∼ π.law}[f(D.selectedSet φ, φ)]` over `φ ∈ posSupport p`. -/
noncomputable def worstCaseUtility (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (π : AdaptivePolicy E O) : ℝ :=
  (posSupport p).inf' (posSupport_nonempty p)
    (fun φ ↦ ∑ d : DetPolicy E O, (π.law d).toReal * f (d.selectedSet φ) φ)

/-- Definitional formula for `worstCaseUtility`. -/
theorem worstCaseUtility_def (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (π : AdaptivePolicy E O) :
    worstCaseUtility f p π =
      (posSupport p).inf' (posSupport_nonempty p)
        (fun φ ↦ ∑ d : DetPolicy E O, (π.law d).toReal * f (d.selectedSet φ) φ) := by
  unfold worstCaseUtility
  rfl

/-- On a deterministic policy `.ofDet d`, `worstCaseUtility` reduces to `detWorstCaseUtility`. -/
@[simp]
theorem worstCaseUtility_ofDet (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (d : DetPolicy E O) :
    worstCaseUtility f p (.ofDet d) = detWorstCaseUtility f p d := by
  classical
  rw [worstCaseUtility_def, detWorstCaseUtility_def]
  refine Finset.inf'_congr (posSupport_nonempty p) rfl fun φ _ ↦ ?_
  have hterm : ∀ d' : DetPolicy E O,
      ((AdaptivePolicy.ofDet d).law d').toReal * f (d'.selectedSet φ) φ =
        if d' = d then f (d.selectedSet φ) φ else 0 := fun d' ↦ by
    by_cases hd : d' = d
    · subst hd; simp
    · simp [PMF.pure_apply, hd]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- `worstCaseUtility f p π` is bounded above by the policy-averaged utility at every
`φ ∈ p.support`. -/
theorem worstCaseUtility_le (f : Finset E → (E → O) → ℝ) {p : PMF (E → O)}
    (π : AdaptivePolicy E O) {φ : E → O} (hφ : φ ∈ p.support) :
    worstCaseUtility f p π ≤ ∑ d : DetPolicy E O, (π.law d).toReal * f (d.selectedSet φ) φ := by
  rw [worstCaseUtility_def]
  exact Finset.inf'_le _ (mem_posSupport_iff.mpr hφ)

/-- `worstCaseUtility f p π` is attained at some realization `φ ∈ p.support`. -/
theorem exists_mem_support_worstCaseUtility_eq (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (π : AdaptivePolicy E O) :
    ∃ φ ∈ p.support,
      worstCaseUtility f p π = ∑ d : DetPolicy E O, (π.law d).toReal * f (d.selectedSet φ) φ := by
  rw [worstCaseUtility_def]
  obtain ⟨φ, hφ, heq⟩ := Finset.exists_mem_eq_inf' (posSupport_nonempty p)
    (fun φ ↦ ∑ d : DetPolicy E O, (π.law d).toReal * f (d.selectedSet φ) φ)
  exact ⟨φ, mem_posSupport_iff.mp hφ, heq⟩

/-- Lower-bound characterization for `worstCaseUtility f p π`. -/
theorem le_worstCaseUtility_iff {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    {π : AdaptivePolicy E O} {c : ℝ} :
    c ≤ worstCaseUtility f p π ↔
      ∀ φ ∈ p.support, c ≤ ∑ d : DetPolicy E O, (π.law d).toReal * f (d.selectedSet φ) φ := by
  rw [worstCaseUtility_def, Finset.le_inf'_iff]
  simp_rw [mem_posSupport_iff]

/-- Nonnegativity of `worstCaseUtility` when `f` is everywhere nonnegative. -/
theorem worstCaseUtility_nonneg {f : Finset E → (E → O) → ℝ} (hf : ∀ S φ, 0 ≤ f S φ)
    (p : PMF (E → O)) (π : AdaptivePolicy E O) : 0 ≤ worstCaseUtility f p π :=
  le_worstCaseUtility_iff.mpr fun φ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf _ φ)

private noncomputable def feasibleDetFinset (ℐ : Set (Finset E)) (p : PMF (E → O)) :
    Finset (DetPolicy E O) := by
  classical
  exact Finset.univ.filter (fun d ↦ IsFeasibleDetPolicy ℐ p d)

private lemma mem_feasibleDetFinset_iff {ℐ : Set (Finset E)} {p : PMF (E → O)}
    {d : DetPolicy E O} :
    d ∈ feasibleDetFinset ℐ p ↔ IsFeasibleDetPolicy ℐ p d := by
  unfold feasibleDetFinset
  classical
  simp

/-- Optimal worst-case utility `f_{wc}(π^*_{wc})` over feasible deterministic policies in `ℐ`,
defaulting to `0` when no feasible deterministic policy exists. -/
noncomputable def worstCaseOpt (ℐ : Set (Finset E)) (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) : ℝ :=
  if h : (feasibleDetFinset ℐ p).Nonempty then
    (feasibleDetFinset ℐ p).sup' h (detWorstCaseUtility f p)
  else 0

/-- Every feasible deterministic policy has `detWorstCaseUtility` at most `worstCaseOpt`. -/
theorem detWorstCaseUtility_le_worstCaseOpt {ℐ : Set (Finset E)}
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} {d : DetPolicy E O}
    (hd : IsFeasibleDetPolicy ℐ p d) :
    detWorstCaseUtility f p d ≤ worstCaseOpt ℐ f p := by
  unfold worstCaseOpt
  have hdmem : d ∈ feasibleDetFinset ℐ p := mem_feasibleDetFinset_iff.mpr hd
  have hne : (feasibleDetFinset ℐ p).Nonempty := ⟨d, hdmem⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (detWorstCaseUtility f p) hdmem

/-- Whenever `∅ ∈ ℐ`, `worstCaseOpt ℐ f p` is attained by some feasible deterministic policy. -/
theorem exists_isFeasibleDetPolicy_worstCaseOpt_eq {ℐ : Set (Finset E)} (h0 : ∅ ∈ ℐ)
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    ∃ d : DetPolicy E O,
      IsFeasibleDetPolicy ℐ p d ∧ detWorstCaseUtility f p d = worstCaseOpt ℐ f p := by
  unfold worstCaseOpt
  have hdone : DetPolicy.done ∈ feasibleDetFinset ℐ p :=
    mem_feasibleDetFinset_iff.mpr (isFeasibleDetPolicy_done h0 p)
  have hne : (feasibleDetFinset ℐ p).Nonempty := ⟨DetPolicy.done, hdone⟩
  simp only [hne, ↓reduceDIte]
  obtain ⟨d, hdmem, heq⟩ := Finset.exists_mem_eq_sup' hne (detWorstCaseUtility f p)
  exact ⟨d, mem_feasibleDetFinset_iff.mp hdmem, heq.symm⟩

/-- Upper bound on `worstCaseOpt` from a uniform upper bound on all feasible deterministic
policies when `∅ ∈ ℐ`. -/
theorem worstCaseOpt_le_of_forall {ℐ : Set (Finset E)} (h0 : ∅ ∈ ℐ)
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} {c : ℝ}
    (hc : ∀ d : DetPolicy E O, IsFeasibleDetPolicy ℐ p d → detWorstCaseUtility f p d ≤ c) :
    worstCaseOpt ℐ f p ≤ c := by
  obtain ⟨d, hd, heq⟩ := exists_isFeasibleDetPolicy_worstCaseOpt_eq h0 f p
  exact heq ▸ hc d hd

/-- Nonnegativity of `worstCaseOpt` whenever `∅ ∈ ℐ` and `f` is everywhere nonnegative. -/
theorem worstCaseOpt_nonneg {ℐ : Set (Finset E)} (h0 : ∅ ∈ ℐ) {f : Finset E → (E → O) → ℝ}
    (hf : ∀ S φ, 0 ≤ f S φ) (p : PMF (E → O)) :
    0 ≤ worstCaseOpt ℐ f p :=
  (detWorstCaseUtility_nonneg hf p DetPolicy.done).trans
    (detWorstCaseUtility_le_worstCaseOpt (isFeasibleDetPolicy_done h0 p))

/-- Optimal average-case expected utility `f_{avg}(π^*_{avg})` over feasible policies in `ℐ`,
defined as the supremum of `(AdaptivePolicy.ofDet d).expectedUtility f p` over feasible
deterministic policies (and `0` if none exist). -/
noncomputable def avgCaseOpt (ℐ : Set (Finset E)) (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) : ℝ :=
  if h : (feasibleDetFinset ℐ p).Nonempty then
    (feasibleDetFinset ℐ p).sup' h (fun d ↦ (AdaptivePolicy.ofDet d).expectedUtility f p)
  else 0

/-- Every feasible deterministic policy has expected utility at most `avgCaseOpt`. -/
theorem expectedUtility_ofDet_le_avgCaseOpt {ℐ : Set (Finset E)}
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} {d : DetPolicy E O}
    (hd : IsFeasibleDetPolicy ℐ p d) :
    (AdaptivePolicy.ofDet d).expectedUtility f p ≤ avgCaseOpt ℐ f p := by
  unfold avgCaseOpt
  have hdmem : d ∈ feasibleDetFinset ℐ p := mem_feasibleDetFinset_iff.mpr hd
  have hne : (feasibleDetFinset ℐ p).Nonempty := ⟨d, hdmem⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun d ↦ (AdaptivePolicy.ofDet d).expectedUtility f p) hdmem

/-- Every feasible randomized adaptive policy `π` has expected utility at most `avgCaseOpt`. -/
theorem expectedUtility_le_avgCaseOpt {ℐ : Set (Finset E)} {f : Finset E → (E → O) → ℝ}
    {p : PMF (E → O)} {π : AdaptivePolicy E O} (hπ : π.IsFeasiblePolicy ℐ p) :
    π.expectedUtility f p ≤ avgCaseOpt ℐ f p := by
  rw [AdaptivePolicy.expectedUtility_eq_sum_ofDet]
  let M := avgCaseOpt ℐ f p
  calc
    ∑ d : DetPolicy E O, (π.law d).toReal * (AdaptivePolicy.ofDet d).expectedUtility f p
        ≤ ∑ d : DetPolicy E O, (π.law d).toReal * M := by
      refine Finset.sum_le_sum fun d _ ↦ ?_
      by_cases hsupp : d ∈ π.law.support
      · have hd : IsFeasibleDetPolicy ℐ p d := fun φ hφ ↦
          (AdaptivePolicy.isFeasiblePolicy_iff.mp hπ) d hsupp φ hφ
        exact mul_le_mul_of_nonneg_left (expectedUtility_ofDet_le_avgCaseOpt hd)
          ENNReal.toReal_nonneg
      · rw [(toReal_apply_eq_zero_iff π.law d).mpr hsupp, zero_mul, zero_mul]
    _ = (∑ d : DetPolicy E O, (π.law d).toReal) * M := by rw [← Finset.sum_mul]
    _ = M := by rw [PMF.sum_toReal_eq_one, one_mul]

/-- Whenever `∅ ∈ ℐ`, `avgCaseOpt ℐ f p` is attained by some feasible deterministic policy. -/
theorem exists_isFeasibleDetPolicy_avgCaseOpt_eq {ℐ : Set (Finset E)} (h0 : ∅ ∈ ℐ)
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    ∃ d : DetPolicy E O,
      IsFeasibleDetPolicy ℐ p d ∧
        (AdaptivePolicy.ofDet d).expectedUtility f p = avgCaseOpt ℐ f p := by
  unfold avgCaseOpt
  have hdone : DetPolicy.done ∈ feasibleDetFinset ℐ p :=
    mem_feasibleDetFinset_iff.mpr (isFeasibleDetPolicy_done h0 p)
  have hne : (feasibleDetFinset ℐ p).Nonempty := ⟨DetPolicy.done, hdone⟩
  simp only [hne, ↓reduceDIte]
  obtain ⟨d, hdmem, heq⟩ :=
    Finset.exists_mem_eq_sup' hne (fun d ↦ (AdaptivePolicy.ofDet d).expectedUtility f p)
  exact ⟨d, mem_feasibleDetFinset_iff.mp hdmem, heq.symm⟩

/-- Whenever `∅ ∈ ℐ`, there exists an optimal adaptive policy `π_opt` whose expected utility
equals `avgCaseOpt ℐ f p`. -/
theorem exists_isOptimalPolicy_avgCaseOpt_eq {ℐ : Set (Finset E)} (h0 : ∅ ∈ ℐ)
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    ∃ π_opt : AdaptivePolicy E O,
      π_opt.IsOptimalPolicy ℐ f p ∧ π_opt.expectedUtility f p = avgCaseOpt ℐ f p := by
  obtain ⟨d, hd, heq⟩ := exists_isFeasibleDetPolicy_avgCaseOpt_eq h0 f p
  refine ⟨AdaptivePolicy.ofDet d, ⟨isFeasiblePolicy_ofDet_iff.mpr hd, fun π hπ ↦ ?_⟩, heq⟩
  exact (expectedUtility_le_avgCaseOpt hπ).trans_eq heq.symm

/-- Every optimal adaptive policy has expected utility equal to `avgCaseOpt ℐ f p` when
`∅ ∈ ℐ`. -/
theorem isOptimalPolicy_expectedUtility_eq_avgCaseOpt {ℐ : Set (Finset E)} (h0 : ∅ ∈ ℐ)
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} {π_opt : AdaptivePolicy E O}
    (hopt : π_opt.IsOptimalPolicy ℐ f p) :
    π_opt.expectedUtility f p = avgCaseOpt ℐ f p := by
  obtain ⟨d, hd, heq⟩ := exists_isFeasibleDetPolicy_avgCaseOpt_eq h0 f p
  exact le_antisymm (expectedUtility_le_avgCaseOpt hopt.1)
    (heq ▸ hopt.2 (AdaptivePolicy.ofDet d) (isFeasiblePolicy_ofDet_iff.mpr hd))

/-- Nonnegativity of `avgCaseOpt` whenever `∅ ∈ ℐ` and `f` is everywhere nonnegative. -/
theorem avgCaseOpt_nonneg {ℐ : Set (Finset E)} (h0 : ∅ ∈ ℐ) {f : Finset E → (E → O) → ℝ}
    (hf : ∀ S φ, 0 ≤ f S φ) (p : PMF (E → O)) :
    0 ≤ avgCaseOpt ℐ f p :=
  (AdaptivePolicy.expectedUtility_nonneg hf p (AdaptivePolicy.ofDet DetPolicy.done)).trans
    (expectedUtility_ofDet_le_avgCaseOpt (isFeasibleDetPolicy_done h0 p))

/-- Unweighted robustness ratio
`α(π) = min (worstCaseUtility f p π / worstCaseOpt ℐ f p)`
`(π.expectedUtility f p / avgCaseOpt ℐ f p)`. -/
noncomputable def robustnessRatio (ℐ : Set (Finset E)) (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (π : AdaptivePolicy E O) : ℝ :=
  min (worstCaseUtility f p π / worstCaseOpt ℐ f p)
    (π.expectedUtility f p / avgCaseOpt ℐ f p)

/-- Definitional formula for `robustnessRatio`. -/
theorem robustnessRatio_def (ℐ : Set (Finset E)) (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (π : AdaptivePolicy E O) :
    robustnessRatio ℐ f p π =
      min (worstCaseUtility f p π / worstCaseOpt ℐ f p)
        (π.expectedUtility f p / avgCaseOpt ℐ f p) := by
  unfold robustnessRatio
  rfl

/-- Weighted `β`-robustness ratio
`α^β(π) = min (β * (worstCaseUtility f p π / worstCaseOpt ℐ f p))`
`((1 - β) * (π.expectedUtility f p / avgCaseOpt ℐ f p))`. -/
noncomputable def weightedRobustnessRatio (β : ℝ) (ℐ : Set (Finset E))
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (π : AdaptivePolicy E O) : ℝ :=
  min (β * (worstCaseUtility f p π / worstCaseOpt ℐ f p))
    ((1 - β) * (π.expectedUtility f p / avgCaseOpt ℐ f p))

/-- Definitional formula for `weightedRobustnessRatio`. -/
theorem weightedRobustnessRatio_def (β : ℝ) (ℐ : Set (Finset E))
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (π : AdaptivePolicy E O) :
    weightedRobustnessRatio β ℐ f p π =
      min (β * (worstCaseUtility f p π / worstCaseOpt ℐ f p))
        ((1 - β) * (π.expectedUtility f p / avgCaseOpt ℐ f p)) := by
  unfold weightedRobustnessRatio
  rfl

/-- At `β = 1 / 2`, `weightedRobustnessRatio (1 / 2) ℐ f p π` equals
`(1 / 2) * robustnessRatio ℐ f p π`. -/
theorem weightedRobustnessRatio_half (ℐ : Set (Finset E)) (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (π : AdaptivePolicy E O) :
    weightedRobustnessRatio (1 / 2) ℐ f p π = (1 / 2) * robustnessRatio ℐ f p π := by
  rw [weightedRobustnessRatio_def, robustnessRatio_def]
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, ← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]

end WorstCaseUtilitiesAndRatios

end Papers.arxiv_2107_11333
