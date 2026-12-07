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

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Separation of Pointwise and Worst-Case Submodularity and Non-Adaptive Reduction

This module formalizes Section 4.3 (`sec:doesnot`, `def:121`, Table 1 `rrr`) and Section 4.5
(deterministic non-adaptive hardness reduction) of Shaojie Tang, "Robust Adaptive Submodular
Maximization" (`arXiv:2107.11333v4`):

* **Three-item separation instance (`tableOnePhi1`, `tableOnePhi2`, `tableOnePhi3`,
  `tableOnePrior`, `tableOneUtility`)**: a modular-per-realization utility on `Fin 3` and `Bool`
  that is nonnegative, pointwise submodular, pointwise monotone, worst-case monotone, and
  minimally dependent, yet fails worst-case submodularity
  (`not_isWorstCaseSubmodular_tableOneUtility`) and forces the adaptive worst-case cardinality
  greedy policy `wcCardGreedyDet` at budget `k = 2` to achieve worst-case utility `ε` against
  optimal worst-case utility `1` (`detWorstCaseUtility_wcCardGreedyDet_tableOne`,
  `worstCaseOpt_tableOne`, `wcCardGreedyDet_ratio_tableOne`,
  `pointwise_not_worstCaseSubmodular_and_arbitrary_gap`).
* **Deterministic non-adaptive embedding (`liftDetUtility`)**: under a Dirac prior `PMF.pure φ₀`,
  lifting any classical set function `fHat : Finset E → ℝ` yields a minimally dependent objective
  whose worst-case marginals, worst-case monotonicity, worst-case submodularity, worst-case policy
  utility, expected utility, and optimal worst-case value reduce to their classical deterministic
  counterparts (`isMinimalDependent_liftDetUtility`, `worstCaseMarginal_liftDetUtility`,
  `isWorstCaseMonotone_liftDetUtility_iff`, `isWorstCaseSubmodular_liftDetUtility_iff`,
  `detWorstCaseUtility_liftDetUtility`, `detWorstCaseUtility_eq_expectedUtility_pure`,
  `worstCaseOpt_liftDetUtility_eq_sup`).

## Standard axioms

All definitions and theorems in this module rely only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2107_11333

open AdaptiveSubmodular

section InternalHelpers

private def constDetTree {E O : Type*} : List E → DetTree E O
  | [] => .done
  | e :: l => .pick e (fun _ ↦ constDetTree l)

private lemma selectedSet_constDetTree {E O : Type*} [DecidableEq E] (l : List E) (φ : E → O) :
    (constDetTree l : DetTree E O).selectedSet φ = l.toFinset := by
  induction l with
  | nil => simp [constDetTree]
  | cons e l ih =>
    simp only [constDetTree, DetTree.selectedSet_pick, ih, List.toFinset_cons]

private lemma isReduced_constDetTree {E O : Type*} :
    ∀ {l : List E}, l.Nodup → ∀ {ψ : PartialRealization E O},
      (∀ x ∈ l, x ∉ ψ.dom) → (constDetTree l : DetTree E O).IsReduced ψ
  | [], _, ψ, _ => DetTree.isReduced_done ψ
  | e :: l, hl, ψ, hdisj => by
    obtain ⟨he_not_l, hl_nodup⟩ := List.nodup_cons.mp hl
    refine ⟨hdisj e List.mem_cons_self,
      fun o ↦ isReduced_constDetTree hl_nodup fun x hx hmem ↦ ?_⟩
    rcases PartialRealization.mem_dom_extend_iff.mp hmem with rfl | hxψ
    · exact he_not_l hx
    · exact hdisj x (List.mem_cons_of_mem e hx) hxψ

private noncomputable def constDetPolicy {E O : Type*} (S : Finset E) : DetPolicy E O :=
  ⟨constDetTree S.toList,
    isReduced_constDetTree S.nodup_toList (fun x _ ↦ Finset.notMem_empty x)⟩

private lemma selectedSet_constDetPolicy {E O : Type*} (S : Finset E) (φ : E → O) :
    (constDetPolicy S : DetPolicy E O).selectedSet φ = S := by
  classical
  rw [DetPolicy.selectedSet_def, constDetPolicy, selectedSet_constDetTree]
  ext x
  simp

private lemma worstCaseMarginal_le_of_isMinimalDependent {E O : Type*} [Fintype E] [Fintype O]
    [DecidableEq E] {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hmd : IsMinimalDependent f p)
    {ψ : PartialRealization E O} {φ : E → O} (hφ : φ ∈ p.support) (hcons : ψ.ConsistentWith φ)
    {e : E} (he : e ∉ ψ.dom) :
    worstCaseMarginal f p e ψ ≤ f (insert e ψ.dom) φ - f ψ.dom φ := by
  have ho : φ e ∈ condOutcomes p e ψ := mem_condOutcomes_iff.mpr ⟨φ, hφ, hcons, rfl⟩
  have hle := worstCaseMarginal_le_of_mem_condOutcomes f ho
  have hcons' : (ψ.extend e (φ e)).ConsistentWith φ :=
    (PartialRealization.extend_consistentWith_iff he).mpr ⟨hcons, rfl⟩
  have h1 : condUtility f p (insert e ψ.dom) (ψ.extend e (φ e)) = f (insert e ψ.dom) φ := by
    simpa only [PartialRealization.dom_extend] using hmd.condUtility_eq hφ hcons'
  rw [h1, hmd.condUtility_eq hφ hcons] at hle
  exact hle

private lemma exists_worstCaseMarginal_eq_of_isMinimalDependent {E O : Type*} [Fintype E]
    [Fintype O] [DecidableEq E] {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hmd : IsMinimalDependent f p) {ψ : PartialRealization E O} (hψ : 0 < probConsistent p ψ)
    {e : E} (he : e ∉ ψ.dom) :
    ∃ φ ∈ p.support, ψ.ConsistentWith φ ∧
      worstCaseMarginal f p e ψ = f (insert e ψ.dom) φ - f ψ.dom φ := by
  obtain ⟨o, ho, heq⟩ := exists_mem_condOutcomes_worstCaseMarginal_eq f e hψ
  obtain ⟨φ, hφ, hcons, rfl⟩ := mem_condOutcomes_iff.mp ho
  have hcons' : (ψ.extend e (φ e)).ConsistentWith φ :=
    (PartialRealization.extend_consistentWith_iff he).mpr ⟨hcons, rfl⟩
  have h1 : condUtility f p (insert e ψ.dom) (ψ.extend e (φ e)) = f (insert e ψ.dom) φ := by
    simpa only [PartialRealization.dom_extend] using hmd.condUtility_eq hφ hcons'
  rw [h1, hmd.condUtility_eq hφ hcons] at heq
  exact ⟨φ, hφ, hcons, heq⟩

private lemma worstCaseMarginal_eq_of_isMinimalDependent {E O : Type*} [Fintype E] [Fintype O]
    [DecidableEq E] {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hmd : IsMinimalDependent f p)
    {ψ : PartialRealization E O} {e : E} (he : e ∉ ψ.dom) {c : ℝ}
    (hwit : ∃ φ ∈ p.support, ψ.ConsistentWith φ ∧ f (insert e ψ.dom) φ - f ψ.dom φ ≤ c)
    (hlow : ∀ φ ∈ p.support, ψ.ConsistentWith φ → c ≤ f (insert e ψ.dom) φ - f ψ.dom φ) :
    worstCaseMarginal f p e ψ = c := by
  obtain ⟨φ₀, hφ₀, hcons₀, hle_c⟩ := hwit
  have hpos : 0 < probConsistent p ψ := probConsistent_pos_iff.mpr ⟨φ₀, hφ₀, hcons₀⟩
  obtain ⟨φ₁, hφ₁, hcons₁, heq⟩ := exists_worstCaseMarginal_eq_of_isMinimalDependent hmd hpos he
  exact le_antisymm
    ((worstCaseMarginal_le_of_isMinimalDependent hmd hφ₀ hcons₀ he).trans hle_c)
    (heq ▸ hlow φ₁ hφ₁ hcons₁)

end InternalHelpers

section TableOneCounterexample

/-! ### Three-item separation instance and greedy inapproximability -/

/-- First positive-probability realization `{(e₁, o₁), (e₂, o₂), (e₃, o₂)}` on `Fin 3`, encoding
`o₁` as `true` and `o₂` as `false`. -/
def tableOnePhi1 : Fin 3 → Bool := ![true, false, false]

/-- Second positive-probability realization `{(e₁, o₂), (e₂, o₁), (e₃, o₂)}` on `Fin 3`. -/
def tableOnePhi2 : Fin 3 → Bool := ![false, true, false]

/-- Third positive-probability realization `{(e₁, o₂), (e₂, o₂), (e₃, o₁)}` on `Fin 3`. -/
def tableOnePhi3 : Fin 3 → Bool := ![false, false, true]

/-- Evaluation of `tableOnePhi1` at ground item `0`. -/
@[simp] theorem tableOnePhi1_zero : tableOnePhi1 0 = true := by unfold tableOnePhi1; rfl

/-- Evaluation of `tableOnePhi1` at ground item `1`. -/
@[simp] theorem tableOnePhi1_one : tableOnePhi1 1 = false := by unfold tableOnePhi1; rfl

/-- Evaluation of `tableOnePhi1` at ground item `2`. -/
@[simp] theorem tableOnePhi1_two : tableOnePhi1 2 = false := by unfold tableOnePhi1; rfl

/-- Evaluation of `tableOnePhi2` at ground item `0`. -/
@[simp] theorem tableOnePhi2_zero : tableOnePhi2 0 = false := by unfold tableOnePhi2; rfl

/-- Evaluation of `tableOnePhi2` at ground item `1`. -/
@[simp] theorem tableOnePhi2_one : tableOnePhi2 1 = true := by unfold tableOnePhi2; rfl

/-- Evaluation of `tableOnePhi2` at ground item `2`. -/
@[simp] theorem tableOnePhi2_two : tableOnePhi2 2 = false := by unfold tableOnePhi2; rfl

/-- Evaluation of `tableOnePhi3` at ground item `0`. -/
@[simp] theorem tableOnePhi3_zero : tableOnePhi3 0 = false := by unfold tableOnePhi3; rfl

/-- Evaluation of `tableOnePhi3` at ground item `1`. -/
@[simp] theorem tableOnePhi3_one : tableOnePhi3 1 = false := by unfold tableOnePhi3; rfl

/-- Evaluation of `tableOnePhi3` at ground item `2`. -/
@[simp] theorem tableOnePhi3_two : tableOnePhi3 2 = true := by unfold tableOnePhi3; rfl

private lemma tableOnePhi1_ne_phi2 : tableOnePhi1 ≠ tableOnePhi2 := by
  intro h; have h0 := congr_fun h 0; simp at h0

private lemma tableOnePhi1_ne_phi3 : tableOnePhi1 ≠ tableOnePhi3 := by
  intro h; have h0 := congr_fun h 0; simp at h0

private lemma tableOnePhi2_ne_phi3 : tableOnePhi2 ≠ tableOnePhi3 := by
  intro h; have h1 := congr_fun h 1; simp at h1

/-- Uniform prior over `{tableOnePhi1, tableOnePhi2, tableOnePhi3}`, assigning probability mass
`1 / 3` to each of the three realizations. -/
noncomputable def tableOnePrior : PMF (Fin 3 → Bool) :=
  PMF.ofFinset
    (fun φ ↦
      if φ = tableOnePhi1 ∨ φ = tableOnePhi2 ∨ φ = tableOnePhi3 then ((3⁻¹ : ℝ≥0) : ℝ≥0∞)
      else 0)
    {tableOnePhi1, tableOnePhi2, tableOnePhi3}
    (by
      have h1 : tableOnePhi1 ∉ ({tableOnePhi2, tableOnePhi3} : Finset (Fin 3 → Bool)) := by
        simp [tableOnePhi1_ne_phi2, tableOnePhi1_ne_phi3]
      have h2 : tableOnePhi2 ∉ ({tableOnePhi3} : Finset (Fin 3 → Bool)) := by
        simp [tableOnePhi2_ne_phi3]
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
      simp only [true_or, or_true, ↓reduceIte]
      norm_cast
      norm_num)
    (fun φ hφ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hφ
      simp [hφ])

/-- Membership in `tableOnePrior.support` characterizes the three realizations `tableOnePhi1`,
`tableOnePhi2`, and `tableOnePhi3`. -/
theorem mem_support_tableOnePrior_iff {φ : Fin 3 → Bool} :
    φ ∈ tableOnePrior.support ↔
      φ = tableOnePhi1 ∨ φ = tableOnePhi2 ∨ φ = tableOnePhi3 := by
  unfold tableOnePrior
  rw [PMF.mem_support_iff, PMF.ofFinset_apply]
  by_cases h : φ = tableOnePhi1 ∨ φ = tableOnePhi2 ∨ φ = tableOnePhi3 <;> simp [h]

private lemma phi1_mem_support : tableOnePhi1 ∈ tableOnePrior.support :=
  mem_support_tableOnePrior_iff.mpr (Or.inl rfl)

private lemma phi2_mem_support : tableOnePhi2 ∈ tableOnePrior.support :=
  mem_support_tableOnePrior_iff.mpr (Or.inr (Or.inl rfl))

private lemma phi3_mem_support : tableOnePhi3 ∈ tableOnePrior.support :=
  mem_support_tableOnePrior_iff.mpr (Or.inr (Or.inr rfl))

/-- The support of `tableOnePrior` is `{tableOnePhi1, tableOnePhi2, tableOnePhi3}`. -/
theorem support_tableOnePrior :
    tableOnePrior.support = {tableOnePhi1, tableOnePhi2, tableOnePhi3} := by
  ext φ
  rw [mem_support_tableOnePrior_iff]
  simp

/-- The finite positive-probability support `posSupport tableOnePrior` consists of `tableOnePhi1`,
`tableOnePhi2`, and `tableOnePhi3`. -/
theorem posSupport_tableOnePrior :
    posSupport tableOnePrior = {tableOnePhi1, tableOnePhi2, tableOnePhi3} := by
  ext φ
  rw [mem_posSupport_iff, mem_support_tableOnePrior_iff]
  simp

/-- Real-valued probability mass of `tableOnePrior` at each of its three support realizations. -/
theorem tableOnePrior_toReal :
    (tableOnePrior tableOnePhi1).toReal = 1 / 3 ∧
      (tableOnePrior tableOnePhi2).toReal = 1 / 3 ∧
      (tableOnePrior tableOnePhi3).toReal = 1 / 3 := by
  unfold tableOnePrior
  refine ⟨?_, ?_, ?_⟩ <;> {
    rw [PMF.ofFinset_apply]
    simp only [true_or, or_true, ↓reduceIte, ENNReal.coe_toReal, NNReal.coe_inv,
      NNReal.coe_ofNat]
    norm_num }

/-- Additive-per-realization counterexample utility function on `Fin 3` and `Bool` parameterized by
`ε : ℝ`: item `0` always contributes `ε`, while items `1` and `2` contribute `1` precisely when
their realized state is `false`. -/
def tableOneUtility (ε : ℝ) (S : Finset (Fin 3)) (φ : Fin 3 → Bool) : ℝ :=
  (if (0 : Fin 3) ∈ S then ε else 0) +
    (if (1 : Fin 3) ∈ S ∧ φ 1 = false then 1 else 0) +
    (if (2 : Fin 3) ∈ S ∧ φ 2 = false then 1 else 0)

/-- Unapplied definitional equality for `tableOneUtility`. -/
theorem tableOneUtility_def (ε : ℝ) :
    tableOneUtility ε = fun S φ ↦
      (if (0 : Fin 3) ∈ S then ε else 0) +
        (if (1 : Fin 3) ∈ S ∧ φ 1 = false then 1 else 0) +
        (if (2 : Fin 3) ∈ S ∧ φ 2 = false then 1 else 0) := by
  unfold tableOneUtility
  rfl

/-- Applied definitional formula for `tableOneUtility`. -/
@[simp]
theorem tableOneUtility_apply (ε : ℝ) (S : Finset (Fin 3)) (φ : Fin 3 → Bool) :
    tableOneUtility ε S φ =
      (if (0 : Fin 3) ∈ S then ε else 0) +
        (if (1 : Fin 3) ∈ S ∧ φ 1 = false then 1 else 0) +
        (if (2 : Fin 3) ∈ S ∧ φ 2 = false then 1 else 0) := by
  unfold tableOneUtility
  rfl

/-- Explicit verification of all 24 `(S, φ_j)` entries of `tableOneUtility ε` across the eight
subsets of `Fin 3` and the three realizations `tableOnePhi1`, `tableOnePhi2`, and
`tableOnePhi3`. -/
theorem tableOneUtility_table_entries (ε : ℝ) :
    (tableOneUtility ε ∅ tableOnePhi1 = 0 ∧
      tableOneUtility ε ∅ tableOnePhi2 = 0 ∧
      tableOneUtility ε ∅ tableOnePhi3 = 0) ∧
    (tableOneUtility ε {0} tableOnePhi1 = ε ∧
      tableOneUtility ε {0} tableOnePhi2 = ε ∧
      tableOneUtility ε {0} tableOnePhi3 = ε) ∧
    (tableOneUtility ε {1} tableOnePhi1 = 1 ∧
      tableOneUtility ε {1} tableOnePhi2 = 0 ∧
      tableOneUtility ε {1} tableOnePhi3 = 1) ∧
    (tableOneUtility ε {2} tableOnePhi1 = 1 ∧
      tableOneUtility ε {2} tableOnePhi2 = 1 ∧
      tableOneUtility ε {2} tableOnePhi3 = 0) ∧
    (tableOneUtility ε {0, 1} tableOnePhi1 = 1 + ε ∧
      tableOneUtility ε {0, 1} tableOnePhi2 = ε + 0 ∧
      tableOneUtility ε {0, 1} tableOnePhi3 = 1 + ε) ∧
    (tableOneUtility ε {1, 2} tableOnePhi1 = 1 + 1 ∧
      tableOneUtility ε {1, 2} tableOnePhi2 = 1 + 0 ∧
      tableOneUtility ε {1, 2} tableOnePhi3 = 1 + 0) ∧
    (tableOneUtility ε {0, 2} tableOnePhi1 = 1 + ε ∧
      tableOneUtility ε {0, 2} tableOnePhi2 = 1 + ε ∧
      tableOneUtility ε {0, 2} tableOnePhi3 = ε + 0) ∧
    (tableOneUtility ε {0, 1, 2} tableOnePhi1 = 1 + 1 + ε ∧
      tableOneUtility ε {0, 1, 2} tableOnePhi2 = 1 + ε ∧
      tableOneUtility ε {0, 1, 2} tableOnePhi3 = 1 + ε) := by
  simp only [tableOneUtility_apply, Finset.notMem_empty, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, or_false, false_or, false_and, true_and,
    tableOnePhi1_one, tableOnePhi1_two, tableOnePhi2_one, tableOnePhi2_two,
    tableOnePhi3_one, tableOnePhi3_two, Bool.true_eq_false, ↓reduceIte]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> ring

private lemma fin_three_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

private def tableOneItemWeight (ε : ℝ) (φ : Fin 3 → Bool) : Fin 3 → ℝ
  | 0 => ε
  | 1 => if φ 1 = false then 1 else 0
  | 2 => if φ 2 = false then 1 else 0

private lemma tableOneUtility_eq_sum (ε : ℝ) (S : Finset (Fin 3)) (φ : Fin 3 → Bool) :
    tableOneUtility ε S φ = ∑ i ∈ S, tableOneItemWeight ε φ i := by
  have hsub : ∑ i ∈ S, tableOneItemWeight ε φ i =
      ∑ i : Fin 3, if i ∈ S then tableOneItemWeight ε φ i else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsub, Fin.sum_univ_three, tableOneUtility_apply]
  dsimp only [tableOneItemWeight]
  by_cases h0 : (0 : Fin 3) ∈ S <;>
    by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S <;>
    by_cases hf1 : φ 1 = false <;>
    by_cases hf2 : φ 2 = false <;>
    simp [h0, h1, h2, hf1, hf2]

/-- Nonnegativity of `tableOneUtility ε` whenever `0 ≤ ε`. -/
theorem tableOneUtility_nonneg {ε : ℝ} (hε : 0 ≤ ε) (S : Finset (Fin 3)) (φ : Fin 3 → Bool) :
    0 ≤ tableOneUtility ε S φ := by
  rw [tableOneUtility_apply]
  have h0 : 0 ≤ if (0 : Fin 3) ∈ S then ε else 0 := by split_ifs <;> linarith
  have h1 : 0 ≤ if (1 : Fin 3) ∈ S ∧ φ 1 = false then (1 : ℝ) else 0 := by split_ifs <;> norm_num
  have h2 : 0 ≤ if (2 : Fin 3) ∈ S ∧ φ 2 = false then (1 : ℝ) else 0 := by split_ifs <;> norm_num
  linarith

/-- For every `ε : ℝ`, `tableOneUtility ε` is pointwise submodular under `tableOnePrior`. -/
theorem isPointwiseSubmodular_tableOneUtility (ε : ℝ) :
    IsPointwiseSubmodular (tableOneUtility ε) tableOnePrior := by
  rw [isPointwiseSubmodular_iff]
  intro φ _
  have hfun : (fun S ↦ tableOneUtility ε S φ) = fun S ↦ ∑ i ∈ S, tableOneItemWeight ε φ i := by
    funext S
    exact tableOneUtility_eq_sum ε S φ
  rw [hfun]
  exact TauCeti.isSubmodular_finsetSum (tableOneItemWeight ε φ)

/-- Whenever `0 ≤ ε`, `tableOneUtility ε` is pointwise monotone under `tableOnePrior`. -/
theorem isPointwiseMonotone_tableOneUtility {ε : ℝ} (hε : 0 ≤ ε) :
    IsPointwiseMonotone (tableOneUtility ε) tableOnePrior := by
  rw [isPointwiseMonotone_iff]
  intro φ _ A B hAB
  dsimp only
  rw [tableOneUtility_eq_sum, tableOneUtility_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg hAB fun i _ _ ↦ ?_
  fin_cases i <;> simp only [tableOneItemWeight]
  · exact hε
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num

/-- For every `ε : ℝ`, `tableOneUtility ε` satisfies minimal dependency under `tableOnePrior`. -/
theorem isMinimalDependent_tableOneUtility (ε : ℝ) :
    IsMinimalDependent (tableOneUtility ε) tableOnePrior := by
  rw [isMinimalDependent_iff_eq_on_support]
  intro S φ₁ φ₂ _ _ heq
  simp only [tableOneUtility_apply]
  have h1 : ((1 : Fin 3) ∈ S ∧ φ₁ 1 = false) ↔ ((1 : Fin 3) ∈ S ∧ φ₂ 1 = false) :=
    ⟨fun ⟨hm, hf⟩ ↦ ⟨hm, heq 1 hm ▸ hf⟩, fun ⟨hm, hf⟩ ↦ ⟨hm, (heq 1 hm).symm ▸ hf⟩⟩
  have h2 : ((2 : Fin 3) ∈ S ∧ φ₁ 2 = false) ↔ ((2 : Fin 3) ∈ S ∧ φ₂ 2 = false) :=
    ⟨fun ⟨hm, hf⟩ ↦ ⟨hm, heq 2 hm ▸ hf⟩, fun ⟨hm, hf⟩ ↦ ⟨hm, (heq 2 hm).symm ▸ hf⟩⟩
  simp only [h1, h2]

/-- Whenever `0 ≤ ε`, `tableOneUtility ε` is worst-case monotone under `tableOnePrior`. -/
theorem isWorstCaseMonotone_tableOneUtility {ε : ℝ} (hε : 0 ≤ ε) :
    IsWorstCaseMonotone (tableOneUtility ε) tableOnePrior := by
  rw [isWorstCaseMonotone_iff]
  intro ψ hpos e he
  obtain ⟨φ, hφ, _, heq⟩ :=
    exists_worstCaseMarginal_eq_of_isMinimalDependent (isMinimalDependent_tableOneUtility ε)
      hpos he
  rw [heq, sub_nonneg]
  exact (isPointwiseMonotone_iff.mp (isPointwiseMonotone_tableOneUtility hε)) φ hφ
    (Finset.subset_insert e ψ.dom)

/-- Prior worst-case marginal utilities at the empty partial realization `⊥` for `tableOneUtility`:
item `0` has worst-case marginal `ε`, while items `1` and `2` have worst-case marginal `0`. -/
theorem worstCaseMarginal_tableOne_bot (ε : ℝ) :
    worstCaseMarginal (tableOneUtility ε) tableOnePrior 0 ⊥ = ε ∧
      worstCaseMarginal (tableOneUtility ε) tableOnePrior 1 ⊥ = 0 ∧
      worstCaseMarginal (tableOneUtility ε) tableOnePrior 2 ⊥ = 0 := by
  have hmd := isMinimalDependent_tableOneUtility ε
  refine ⟨?_, ?_, ?_⟩
  · refine worstCaseMarginal_eq_of_isMinimalDependent hmd (by simp)
      ⟨tableOnePhi1, phi1_mem_support, PartialRealization.bot_consistentWith _, by simp⟩ ?_
    rintro φ hφ _
    rcases mem_support_tableOnePrior_iff.mp hφ with rfl | rfl | rfl <;> simp
  · refine worstCaseMarginal_eq_of_isMinimalDependent hmd (by simp)
      ⟨tableOnePhi2, phi2_mem_support, PartialRealization.bot_consistentWith _, by simp⟩ ?_
    rintro φ hφ _
    rcases mem_support_tableOnePrior_iff.mp hφ with rfl | rfl | rfl <;> simp
  · refine worstCaseMarginal_eq_of_isMinimalDependent hmd (by simp)
      ⟨tableOnePhi3, phi3_mem_support, PartialRealization.bot_consistentWith _, by simp⟩ ?_
    rintro φ hφ _
    rcases mem_support_tableOnePrior_iff.mp hφ with rfl | rfl | rfl <;> simp

/-- Conditional worst-case marginal utilities of items `1` and `2` after observing item `0`:
both equal `1` when item `0` realizes to `true`, and both equal `0` when item `0` realizes to
`false`. -/
theorem worstCaseMarginal_tableOne_extend_zero (ε : ℝ) :
    (worstCaseMarginal (tableOneUtility ε) tableOnePrior 1
        ((⊥ : PartialRealization (Fin 3) Bool).extend 0 true) = 1 ∧
      worstCaseMarginal (tableOneUtility ε) tableOnePrior 2
        ((⊥ : PartialRealization (Fin 3) Bool).extend 0 true) = 1) ∧
    (worstCaseMarginal (tableOneUtility ε) tableOnePrior 1
        ((⊥ : PartialRealization (Fin 3) Bool).extend 0 false) = 0 ∧
      worstCaseMarginal (tableOneUtility ε) tableOnePrior 2
        ((⊥ : PartialRealization (Fin 3) Bool).extend 0 false) = 0) := by
  have hmd := isMinimalDependent_tableOneUtility ε
  have he0 : (0 : Fin 3) ∉ (⊥ : PartialRealization (Fin 3) Bool).dom := by simp
  have h1_not : ∀ o : Bool,
      (1 : Fin 3) ∉ ((⊥ : PartialRealization (Fin 3) Bool).extend 0 o).dom := by simp
  have h2_not : ∀ o : Bool,
      (2 : Fin 3) ∉ ((⊥ : PartialRealization (Fin 3) Bool).extend 0 o).dom := by simp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine worstCaseMarginal_eq_of_isMinimalDependent hmd (h1_not true)
      ⟨tableOnePhi1, phi1_mem_support,
        (PartialRealization.extend_consistentWith_iff he0).mpr
          ⟨PartialRealization.bot_consistentWith _, rfl⟩,
        by simp [PartialRealization.dom_extend]⟩ ?_
    intro φ hφ hcons
    have hφ0 : φ 0 = true := ((PartialRealization.extend_consistentWith_iff he0).mp hcons).2
    rcases mem_support_tableOnePrior_iff.mp hφ with rfl | rfl | rfl
    · simp [PartialRealization.dom_extend]
    · simp at hφ0
    · simp at hφ0
  · refine worstCaseMarginal_eq_of_isMinimalDependent hmd (h2_not true)
      ⟨tableOnePhi1, phi1_mem_support,
        (PartialRealization.extend_consistentWith_iff he0).mpr
          ⟨PartialRealization.bot_consistentWith _, rfl⟩,
        by simp [PartialRealization.dom_extend]⟩ ?_
    intro φ hφ hcons
    have hφ0 : φ 0 = true := ((PartialRealization.extend_consistentWith_iff he0).mp hcons).2
    rcases mem_support_tableOnePrior_iff.mp hφ with rfl | rfl | rfl
    · simp [PartialRealization.dom_extend]
    · simp at hφ0
    · simp at hφ0
  · refine worstCaseMarginal_eq_of_isMinimalDependent hmd (h1_not false)
      ⟨tableOnePhi2, phi2_mem_support,
        (PartialRealization.extend_consistentWith_iff he0).mpr
          ⟨PartialRealization.bot_consistentWith _, rfl⟩,
        by simp [PartialRealization.dom_extend]⟩ ?_
    intro φ hφ _
    rcases mem_support_tableOnePrior_iff.mp hφ with rfl | rfl | rfl <;>
      simp [PartialRealization.dom_extend]
  · refine worstCaseMarginal_eq_of_isMinimalDependent hmd (h2_not false)
      ⟨tableOnePhi3, phi3_mem_support,
        (PartialRealization.extend_consistentWith_iff he0).mpr
          ⟨PartialRealization.bot_consistentWith _, rfl⟩,
        by simp [PartialRealization.dom_extend]⟩ ?_
    intro φ hφ _
    rcases mem_support_tableOnePrior_iff.mp hφ with rfl | rfl | rfl <;>
      simp [PartialRealization.dom_extend]

/-- For every `ε : ℝ`, `tableOneUtility ε` fails worst-case submodularity under `tableOnePrior`,
because observing item `0` in state `true` strictly increases the worst-case marginal utility of
item `1` from `0` to `1`. -/
theorem not_isWorstCaseSubmodular_tableOneUtility (ε : ℝ) :
    ¬ IsWorstCaseSubmodular (tableOneUtility ε) tableOnePrior := by
  intro hws
  let ψ' := (⊥ : PartialRealization (Fin 3) Bool).extend 0 true
  have he0 : (0 : Fin 3) ∉ (⊥ : PartialRealization (Fin 3) Bool).dom := by simp
  have hcons1 : ψ'.ConsistentWith tableOnePhi1 :=
    (PartialRealization.extend_consistentWith_iff he0).mpr
      ⟨PartialRealization.bot_consistentWith _, rfl⟩
  have hpos : 0 < probConsistent tableOnePrior ψ' :=
    probConsistent_pos_iff.mpr ⟨tableOnePhi1, phi1_mem_support, hcons1⟩
  have he1 : (1 : Fin 3) ∉ ψ'.dom := by simp [ψ']
  have hle := hws.worstCaseMarginal_le (bot_le : ⊥ ≤ ψ') hpos he1
  rw [(worstCaseMarginal_tableOne_extend_zero ε).1.1,
    (worstCaseMarginal_tableOne_bot ε).2.1] at hle
  linarith

/-- Whenever `0 < ε`, the adaptive worst-case cardinality greedy policy `wcCardGreedyDet` with
budget `2` achieves worst-case utility `ε` on `(tableOneUtility ε, tableOnePrior)`. -/
theorem detWorstCaseUtility_wcCardGreedyDet_tableOne {ε : ℝ} (hε0 : 0 < ε) :
    detWorstCaseUtility (tableOneUtility ε) tableOnePrior
        (wcCardGreedyDet (tableOneUtility ε) tableOnePrior 2) = ε := by
  let f := tableOneUtility ε
  let p := tableOnePrior
  have hne0 : (Finset.univ \ (⊥ : PartialRealization (Fin 3) Bool).dom).Nonempty :=
    ⟨0, by simp⟩
  let e₀ := argmaxScore (fun x ↦ worstCaseMarginal f p x ⊥)
    (Finset.univ \ (⊥ : PartialRealization (Fin 3) Bool).dom) hne0
  have he₀ : e₀ = 0 := by
    have hscore := score_le_argmaxScore (fun x ↦ worstCaseMarginal f p x ⊥)
      (Finset.univ \ (⊥ : PartialRealization (Fin 3) Bool).dom) hne0 (by simp : (0 : Fin 3) ∈ _)
    change worstCaseMarginal f p 0 ⊥ ≤ worstCaseMarginal f p e₀ ⊥ at hscore
    obtain ⟨hw0, hw1, hw2⟩ := worstCaseMarginal_tableOne_bot ε
    rcases fin_three_cases e₀ with h0 | h1 | h2
    · exact h0
    · rw [h1] at hscore; dsimp only [f, p] at hscore; linarith
    · rw [h2] at hscore; dsimp only [f, p] at hscore; linarith
  let ψ_b : Bool → PartialRealization (Fin 3) Bool := fun b ↦
    (⊥ : PartialRealization (Fin 3) Bool).extend 0 b
  have hne1 : ∀ b : Bool, (Finset.univ \ (ψ_b b).dom).Nonempty := fun _ ↦
    ⟨1, by simp [ψ_b]⟩
  let c : Bool → Fin 3 := fun b ↦
    argmaxScore (fun x ↦ worstCaseMarginal f p x (ψ_b b)) (Finset.univ \ (ψ_b b).dom) (hne1 b)
  have hc_cases : ∀ b : Bool, c b = 1 ∨ c b = 2 := fun b ↦ by
    have hmem := argmaxScore_mem (fun x ↦ worstCaseMarginal f p x (ψ_b b))
      (Finset.univ \ (ψ_b b).dom) (hne1 b)
    change c b ∈ Finset.univ \ (ψ_b b).dom at hmem
    simp only [ψ_b, PartialRealization.dom_extend, PartialRealization.dom_bot,
      Finset.insert_empty, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
      true_and] at hmem
    rcases fin_three_cases (c b) with h0 | h12
    · exact False.elim (hmem h0)
    · exact h12
  have hsel : ∀ φ : Fin 3 → Bool,
      (wcCardGreedyDet f p 2).selectedSet φ = {0, c (φ 0)} := fun φ ↦ by
    rw [DetPolicy.selectedSet_def, tree_wcCardGreedyDet, wcCardGreedyTree_succ f p 1 ⊥]
    simp only [hne0, ↓reduceDIte]
    change (DetTree.pick e₀ (fun o ↦ wcCardGreedyTree f p 1
        ((⊥ : PartialRealization (Fin 3) Bool).extend e₀ o))).selectedSet φ = _
    rw [he₀, DetTree.selectedSet_pick, wcCardGreedyTree_succ f p 0 (ψ_b (φ 0))]
    simp only [hne1 (φ 0), ↓reduceDIte, DetTree.selectedSet_pick, wcCardGreedyTree_zero,
      DetTree.selectedSet_done, Finset.insert_empty]
    rfl
  have hphi1 : ε ≤ f ((wcCardGreedyDet f p 2).selectedSet tableOnePhi1) tableOnePhi1 := by
    rw [hsel tableOnePhi1, tableOnePhi1_zero]
    rcases hc_cases true with h1 | h2
    · rw [h1]; simp [f]
    · rw [h2]; simp [f]
  rcases hc_cases false with hf1 | hf2
  · refine le_antisymm ?_ (le_detWorstCaseUtility_iff.mpr fun φ hφ ↦ ?_)
    · have hle := detWorstCaseUtility_le f (wcCardGreedyDet f p 2) phi2_mem_support
      rw [hsel tableOnePhi2, tableOnePhi2_zero, hf1] at hle
      simpa [f] using hle
    · rcases mem_support_tableOnePrior_iff.mp hφ with rfl | rfl | rfl
      · exact hphi1
      · rw [hsel tableOnePhi2, tableOnePhi2_zero, hf1]; simp
      · rw [hsel tableOnePhi3, tableOnePhi3_zero, hf1]; simp
  · refine le_antisymm ?_ (le_detWorstCaseUtility_iff.mpr fun φ hφ ↦ ?_)
    · have hle := detWorstCaseUtility_le f (wcCardGreedyDet f p 2) phi3_mem_support
      rw [hsel tableOnePhi3, tableOnePhi3_zero, hf2] at hle
      simpa [f] using hle
    · rcases mem_support_tableOnePrior_iff.mp hφ with rfl | rfl | rfl
      · exact hphi1
      · rw [hsel tableOnePhi2, tableOnePhi2_zero, hf2]; simp
      · rw [hsel tableOnePhi3, tableOnePhi3_zero, hf2]; simp

private lemma not_mem_both_of_mem_of_card_le_two {S : Finset (Fin 3)} (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∈ S) (hcard : S.card ≤ 2) :
    b ∉ S ∨ c ∉ S := by
  by_contra hnot
  push Not at hnot
  have hsub : ({a, b, c} : Finset (Fin 3)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hnot.1
    · exact hnot.2
  have h3 : ({a, b, c} : Finset (Fin 3)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hle := Finset.card_le_card hsub
  omega

private lemma tableOneUtility_phi2_le_one {ε : ℝ} (hε1 : ε ≤ 1)
    {S : Finset (Fin 3)} (h : (0 : Fin 3) ∉ S ∨ (2 : Fin 3) ∉ S) :
    tableOneUtility ε S tableOnePhi2 ≤ 1 := by
  rw [tableOneUtility_apply]
  rcases h with h0 | h2
  · simp only [h0, tableOnePhi2_one, tableOnePhi2_two, Bool.true_eq_false, and_false, and_true,
      ↓reduceIte]
    split_ifs <;> linarith
  · simp only [h2, tableOnePhi2_one, Bool.true_eq_false, and_false, false_and, ↓reduceIte]
    split_ifs <;> linarith

private lemma tableOneUtility_phi3_le_one {ε : ℝ} (hε1 : ε ≤ 1)
    {S : Finset (Fin 3)} (h : (0 : Fin 3) ∉ S ∨ (1 : Fin 3) ∉ S) :
    tableOneUtility ε S tableOnePhi3 ≤ 1 := by
  rw [tableOneUtility_apply]
  rcases h with h0 | h1
  · simp only [h0, tableOnePhi3_one, tableOnePhi3_two, Bool.true_eq_false, and_false, and_true,
      ↓reduceIte]
    split_ifs <;> linarith
  · simp only [h1, tableOnePhi3_two, Bool.true_eq_false, and_false, false_and, ↓reduceIte]
    split_ifs <;> linarith

/-- Whenever `ε < 1`, the optimal worst-case utility under cardinality budget `2` on
`(tableOneUtility ε, tableOnePrior)` equals `1`, attained by deterministically selecting `{1, 2}`.
-/
theorem worstCaseOpt_tableOne {ε : ℝ} (hε1 : ε < 1) :
    worstCaseOpt {S : Finset (Fin 3) | S.card ≤ 2} (tableOneUtility ε) tableOnePrior = 1 := by
  let ℐ : Set (Finset (Fin 3)) := {S : Finset (Fin 3) | S.card ≤ 2}
  have h0 : (∅ : Finset (Fin 3)) ∈ ℐ := by simp [ℐ]
  refine le_antisymm (worstCaseOpt_le_of_forall h0 fun d hfeas ↦ ?_) ?_
  · have hc2 : (d.selectedSet tableOnePhi2).card ≤ 2 :=
      (isFeasibleDetPolicy_iff.mp hfeas) tableOnePhi2 phi2_mem_support
    have hc3 : (d.selectedSet tableOnePhi3).card ≤ 2 :=
      (isFeasibleDetPolicy_iff.mp hfeas) tableOnePhi3 phi3_mem_support
    cases htr : d.tree with
    | done =>
      have hle := detWorstCaseUtility_le (tableOneUtility ε) d phi1_mem_support
      rw [DetPolicy.selectedSet_def, htr, DetTree.selectedSet_done] at hle
      simp only [tableOneUtility_apply, Finset.notMem_empty, false_and, ↓reduceIte,
        add_zero] at hle
      linarith
    | pick e next =>
      rcases fin_three_cases e with rfl | rfl | rfl
      · cases hn : next false with
        | done =>
          have h2_not : (2 : Fin 3) ∉ d.selectedSet tableOnePhi2 := by
            simp [DetPolicy.selectedSet_def, htr, hn]
          exact (detWorstCaseUtility_le (tableOneUtility ε) d phi2_mem_support).trans
            (tableOneUtility_phi2_le_one hε1.le (Or.inr h2_not))
        | pick e₂ next₂ =>
          rcases fin_three_cases e₂ with rfl | rfl | rfl
          · have hred := d.reduced
            rw [htr, DetTree.isReduced_pick_iff] at hred
            have hred_f := hred.2 false
            rw [hn, DetTree.isReduced_pick_iff] at hred_f
            exact False.elim (hred_f.1 (by simp))
          · have h0_mem : (0 : Fin 3) ∈ d.selectedSet tableOnePhi2 := by
              simp [DetPolicy.selectedSet_def, htr]
            have h1_mem : (1 : Fin 3) ∈ d.selectedSet tableOnePhi2 := by
              simp [DetPolicy.selectedSet_def, htr, hn]
            have h2_not : (2 : Fin 3) ∉ d.selectedSet tableOnePhi2 := by
              rcases not_mem_both_of_mem_of_card_le_two 0 1 2 (by decide) (by decide) (by decide)
                h0_mem hc2 with h1_not | h2_not
              · exact False.elim (h1_not h1_mem)
              · exact h2_not
            exact (detWorstCaseUtility_le (tableOneUtility ε) d phi2_mem_support).trans
              (tableOneUtility_phi2_le_one hε1.le (Or.inr h2_not))
          · have h0_mem : (0 : Fin 3) ∈ d.selectedSet tableOnePhi3 := by
              simp [DetPolicy.selectedSet_def, htr]
            have h2_mem : (2 : Fin 3) ∈ d.selectedSet tableOnePhi3 := by
              simp [DetPolicy.selectedSet_def, htr, hn]
            have h1_not : (1 : Fin 3) ∉ d.selectedSet tableOnePhi3 := by
              rcases not_mem_both_of_mem_of_card_le_two 0 1 2 (by decide) (by decide) (by decide)
                h0_mem hc3 with h1_not | h2_not
              · exact h1_not
              · exact False.elim (h2_not h2_mem)
            exact (detWorstCaseUtility_le (tableOneUtility ε) d phi3_mem_support).trans
              (tableOneUtility_phi3_le_one hε1.le (Or.inr h1_not))
      · have h1_mem : (1 : Fin 3) ∈ d.selectedSet tableOnePhi2 := by
          simp [DetPolicy.selectedSet_def, htr]
        have hnot := not_mem_both_of_mem_of_card_le_two 1 0 2 (by decide) (by decide) (by decide)
          h1_mem hc2
        exact (detWorstCaseUtility_le (tableOneUtility ε) d phi2_mem_support).trans
          (tableOneUtility_phi2_le_one hε1.le hnot)
      · have h2_mem : (2 : Fin 3) ∈ d.selectedSet tableOnePhi3 := by
          simp [DetPolicy.selectedSet_def, htr]
        have hnot := not_mem_both_of_mem_of_card_le_two 2 0 1 (by decide) (by decide) (by decide)
          h2_mem hc3
        exact (detWorstCaseUtility_le (tableOneUtility ε) d phi3_mem_support).trans
          (tableOneUtility_phi3_le_one hε1.le hnot)
  · let d₂₃ : DetPolicy (Fin 3) Bool := constDetPolicy {1, 2}
    have hfeas₂₃ : IsFeasibleDetPolicy ℐ tableOnePrior d₂₃ := by
      rw [isFeasibleDetPolicy_iff]
      intro φ _
      simp [d₂₃, selectedSet_constDetPolicy, ℐ]
    have hval₂₃ : (1 : ℝ) ≤ detWorstCaseUtility (tableOneUtility ε) tableOnePrior d₂₃ := by
      rw [le_detWorstCaseUtility_iff]
      intro φ hφ
      rw [selectedSet_constDetPolicy]
      rcases mem_support_tableOnePrior_iff.mp hφ with rfl | rfl | rfl <;> simp
    exact hval₂₃.trans (detWorstCaseUtility_le_worstCaseOpt hfeas₂₃)

/-- Whenever `0 < ε` and `ε < 1`, the worst-case approximation ratio of `wcCardGreedyDet` at
cardinality budget `2` on `(tableOneUtility ε, tableOnePrior)` equals `ε`. -/
theorem wcCardGreedyDet_ratio_tableOne {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    detWorstCaseUtility (tableOneUtility ε) tableOnePrior
        (wcCardGreedyDet (tableOneUtility ε) tableOnePrior 2) /
      worstCaseOpt {S : Finset (Fin 3) | S.card ≤ 2} (tableOneUtility ε) tableOnePrior = ε := by
  rw [detWorstCaseUtility_wcCardGreedyDet_tableOne hε0, worstCaseOpt_tableOne hε1, div_one]

/-- **Separation and Arbitrary Greedy Inapproximability**: for every `δ > 0`, there exist an
everywhere-nonnegative utility `f` and prior `p` on `Fin 3` and `Bool` that are pointwise
submodular, pointwise monotone, worst-case monotone, and minimally dependent, yet fail worst-case
submodularity and force `wcCardGreedyDet` at cardinality budget `2` below a `δ`-fraction of
`worstCaseOpt`. -/
theorem pointwise_not_worstCaseSubmodular_and_arbitrary_gap {δ : ℝ} (hδ : 0 < δ) :
    ∃ (f : Finset (Fin 3) → (Fin 3 → Bool) → ℝ) (p : PMF (Fin 3 → Bool)),
      (∀ S φ, 0 ≤ f S φ) ∧
      IsPointwiseSubmodular f p ∧
      IsPointwiseMonotone f p ∧
      IsWorstCaseMonotone f p ∧
      IsMinimalDependent f p ∧
      ¬ IsWorstCaseSubmodular f p ∧
      detWorstCaseUtility f p (wcCardGreedyDet f p 2) <
        δ * worstCaseOpt {S : Finset (Fin 3) | S.card ≤ 2} f p := by
  let ε : ℝ := min (δ / 2) (1 / 2)
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hεδ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨tableOneUtility ε, tableOnePrior, tableOneUtility_nonneg hε0.le,
    isPointwiseSubmodular_tableOneUtility ε, isPointwiseMonotone_tableOneUtility hε0.le,
    isWorstCaseMonotone_tableOneUtility hε0.le, isMinimalDependent_tableOneUtility ε,
    not_isWorstCaseSubmodular_tableOneUtility ε, ?_⟩
  rw [detWorstCaseUtility_wcCardGreedyDet_tableOne hε0, worstCaseOpt_tableOne hε1, mul_one]
  exact hεδ

end TableOneCounterexample

section DeterministicReduction

/-! ### Deterministic non-adaptive reduction under a Dirac prior -/

/-- Lift a classical deterministic set function `fHat : Finset E → ℝ` to a realization-independent
adaptive utility `Finset E → (E → O) → ℝ`. -/
def liftDetUtility {E O : Type*} (fHat : Finset E → ℝ) (S : Finset E) : (E → O) → ℝ :=
  fun _ ↦ fHat S

/-- Unapplied definitional equality for `liftDetUtility`. -/
theorem liftDetUtility_def {E O : Type*} (fHat : Finset E → ℝ) :
    liftDetUtility (O := O) fHat = fun S _ ↦ fHat S := by
  unfold liftDetUtility
  rfl

/-- Evaluation of `liftDetUtility` ignores the realization argument and returns `fHat S`. -/
@[simp]
theorem liftDetUtility_apply {E O : Type*} (fHat : Finset E → ℝ) (S : Finset E) (φ : E → O) :
    liftDetUtility fHat S φ = fHat S := by
  unfold liftDetUtility
  rfl

private lemma mem_support_pure_self {α : Type*} (a : α) : a ∈ (PMF.pure a).support := by
  simp [PMF.support_pure]

private lemma eq_of_mem_support_pure {α : Type*} {a b : α} (h : b ∈ (PMF.pure a).support) :
    b = a := by
  simpa [PMF.support_pure] using h

/-- Every lifted deterministic set function `liftDetUtility fHat` satisfies minimal dependency
under any Dirac prior `PMF.pure φ₀`. -/
theorem isMinimalDependent_liftDetUtility {E O : Type*} [Fintype E] [Fintype O]
    (fHat : Finset E → ℝ) (φ₀ : E → O) :
    IsMinimalDependent (liftDetUtility fHat) (PMF.pure φ₀) := by
  rw [isMinimalDependent_iff_eq_on_support]
  intro S _ _ _ _ _
  simp

/-- Under `PMF.pure φ₀`, the worst-case marginal utility of any unobserved item `e ∉ ψ.dom` at a
partial realization `ψ` consistent with `φ₀` reduces to the classical marginal return
`fHat (insert e ψ.dom) - fHat ψ.dom`. -/
theorem worstCaseMarginal_liftDetUtility {E O : Type*} [Fintype E] [Fintype O] [DecidableEq E]
    (fHat : Finset E → ℝ) (φ₀ : E → O) {ψ : PartialRealization E O} (hψ : ψ.ConsistentWith φ₀)
    {e : E} (he : e ∉ ψ.dom) :
    worstCaseMarginal (liftDetUtility fHat) (PMF.pure φ₀) e ψ =
      fHat (insert e ψ.dom) - fHat ψ.dom := by
  refine worstCaseMarginal_eq_of_isMinimalDependent (isMinimalDependent_liftDetUtility fHat φ₀) he
    ⟨φ₀, mem_support_pure_self φ₀, hψ, by simp⟩ ?_
  intro φ _ _
  simp

/-- Under `PMF.pure φ₀`, worst-case monotonicity of `liftDetUtility fHat` is equivalent to
classical monotonicity `Monotone fHat`. -/
theorem isWorstCaseMonotone_liftDetUtility_iff {E O : Type*} [Fintype E] [Fintype O]
    [DecidableEq E] (fHat : Finset E → ℝ) (φ₀ : E → O) :
    IsWorstCaseMonotone (liftDetUtility fHat) (PMF.pure φ₀) ↔ Monotone fHat := by
  constructor
  · intro hwm
    have hpm := hwm.isPointwiseMonotone (isMinimalDependent_liftDetUtility fHat φ₀)
    have hm := (isPointwiseMonotone_iff.mp hpm) φ₀ (mem_support_pure_self φ₀)
    simpa using hm
  · intro hmono
    rw [isWorstCaseMonotone_iff]
    intro ψ hpos e he
    obtain ⟨φ, hφ, hcons⟩ := probConsistent_pos_iff.mp hpos
    rw [eq_of_mem_support_pure hφ] at hcons
    rw [worstCaseMarginal_liftDetUtility fHat φ₀ hcons he, sub_nonneg]
    exact hmono (Finset.subset_insert e ψ.dom)

/-- Under `PMF.pure φ₀`, worst-case submodularity of `liftDetUtility fHat` is equivalent to
classical submodularity `TauCeti.IsSubmodular fHat`. -/
theorem isWorstCaseSubmodular_liftDetUtility_iff {E O : Type*} [Fintype E] [Fintype O]
    [DecidableEq E] (fHat : Finset E → ℝ) (φ₀ : E → O) :
    IsWorstCaseSubmodular (liftDetUtility fHat) (PMF.pure φ₀) ↔ TauCeti.IsSubmodular fHat := by
  rw [isSubmodular_iff_marginalReturn_antitone]
  simp only [marginalReturn_def]
  constructor
  · intro hws S T hST e he
    let ψ := PartialRealization.ofRestrict S φ₀
    let ψ' := PartialRealization.ofRestrict T φ₀
    have hle : ψ ≤ ψ' := PartialRealization.ofRestrict_mono φ₀ hST
    have hc : ψ.ConsistentWith φ₀ := PartialRealization.ofRestrict_consistentWith_self S φ₀
    have hc' : ψ'.ConsistentWith φ₀ := PartialRealization.ofRestrict_consistentWith_self T φ₀
    have hpos : 0 < probConsistent (PMF.pure φ₀) ψ' :=
      probConsistent_pos_iff.mpr ⟨φ₀, mem_support_pure_self φ₀, hc'⟩
    have he' : e ∉ ψ'.dom := by simpa [ψ'] using he
    have he₀ : e ∉ ψ.dom := fun hmem ↦ he' (PartialRealization.dom_mono hle hmem)
    have hbound := hws.worstCaseMarginal_le hle hpos he'
    rw [worstCaseMarginal_liftDetUtility fHat φ₀ hc' he',
      worstCaseMarginal_liftDetUtility fHat φ₀ hc he₀] at hbound
    simpa [ψ, ψ'] using hbound
  · intro hsub
    rw [isWorstCaseSubmodular_iff]
    intro ψ ψ' hle hpos e he'
    obtain ⟨φ, hφ, hc'⟩ := probConsistent_pos_iff.mp hpos
    rw [eq_of_mem_support_pure hφ] at hc'
    have hc : ψ.ConsistentWith φ₀ := hc'.of_le hle
    have he : e ∉ ψ.dom := fun hmem ↦ he' (PartialRealization.dom_mono hle hmem)
    rw [worstCaseMarginal_liftDetUtility fHat φ₀ hc' he',
      worstCaseMarginal_liftDetUtility fHat φ₀ hc he]
    exact hsub (PartialRealization.dom_mono hle) he'

private lemma detWorstCaseUtility_pure {E O : Type*} [Fintype E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (φ₀ : E → O) (d : DetPolicy E O) :
    detWorstCaseUtility f (PMF.pure φ₀) d = f (d.selectedSet φ₀) φ₀ := by
  have hsupp : posSupport (PMF.pure φ₀) = {φ₀} := by
    ext φ
    simp [PMF.support_pure]
  rw [detWorstCaseUtility_def]
  simp_rw [hsupp, Finset.inf'_singleton]

/-- Under `PMF.pure φ₀`, the worst-case utility of any deterministic policy `d` for
`liftDetUtility fHat` equals `fHat (d.selectedSet φ₀)`. -/
theorem detWorstCaseUtility_liftDetUtility {E O : Type*} [Fintype E] [Fintype O]
    (fHat : Finset E → ℝ) (φ₀ : E → O) (d : DetPolicy E O) :
    detWorstCaseUtility (liftDetUtility fHat) (PMF.pure φ₀) d = fHat (d.selectedSet φ₀) := by
  rw [detWorstCaseUtility_pure, liftDetUtility_apply]

/-- Under `PMF.pure φ₀`, the worst-case utility and the average-case expected utility of any
deterministic policy `d` coincide. -/
theorem detWorstCaseUtility_eq_expectedUtility_pure {E O : Type*} [Fintype E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (φ₀ : E → O) (d : DetPolicy E O) :
    detWorstCaseUtility f (PMF.pure φ₀) d =
      (AdaptivePolicy.ofDet d).expectedUtility f (PMF.pure φ₀) := by
  classical
  rw [detWorstCaseUtility_pure, AdaptivePolicy.expectedUtility_ofDet]
  have hterm : ∀ φ : E → O,
      ((PMF.pure φ₀ : PMF (E → O)) φ).toReal * f (d.selectedSet φ) φ =
        if φ = φ₀ then f (d.selectedSet φ₀) φ₀ else 0 := fun φ ↦ by
    by_cases h : φ = φ₀
    · subst h; simp
    · simp [PMF.pure_apply, h]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Under `PMF.pure φ₀` and any constraint family `ℐ` containing `∅`, the optimal adaptive
worst-case value `worstCaseOpt ℐ (liftDetUtility fHat) (PMF.pure φ₀)` equals the classical
non-adaptive maximum of `fHat S` over `S ∈ ℐ`. -/
theorem worstCaseOpt_liftDetUtility_eq_sup {E O : Type*} [Fintype E] [Fintype O]
    {ℐ : Set (Finset E)} [DecidablePred (· ∈ ℐ)] (h0 : ∅ ∈ ℐ) (fHat : Finset E → ℝ)
    (φ₀ : E → O) :
    worstCaseOpt ℐ (liftDetUtility fHat) (PMF.pure φ₀) =
      (Finset.univ.filter (fun S : Finset E ↦ S ∈ ℐ)).sup'
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, h0⟩⟩ fHat := by
  refine le_antisymm
    (worstCaseOpt_le_of_forall h0 fun d hfeas ↦ ?_)
    (Finset.sup'_le _ fHat fun S hS ↦ ?_)
  · rw [detWorstCaseUtility_liftDetUtility]
    have hmem : d.selectedSet φ₀ ∈ Finset.univ.filter (fun S : Finset E ↦ S ∈ ℐ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isFeasibleDetPolicy_iff.mp hfeas) φ₀ (mem_support_pure_self φ₀)⟩
    exact Finset.le_sup' fHat hmem
  · have hSℐ : S ∈ ℐ := (Finset.mem_filter.mp hS).2
    let d : DetPolicy E O := constDetPolicy S
    have hfeas : IsFeasibleDetPolicy ℐ (PMF.pure φ₀) d := by
      rw [isFeasibleDetPolicy_iff]
      intro φ _
      simpa only [d, selectedSet_constDetPolicy] using hSℐ
    calc
      fHat S = detWorstCaseUtility (liftDetUtility fHat) (PMF.pure φ₀) d := by
        rw [detWorstCaseUtility_liftDetUtility, selectedSet_constDetPolicy]
      _ ≤ worstCaseOpt ℐ (liftDetUtility fHat) (PMF.pure φ₀) :=
        detWorstCaseUtility_le_worstCaseOpt hfeas

end DeterministicReduction

end Papers.arxiv_2107_11333
