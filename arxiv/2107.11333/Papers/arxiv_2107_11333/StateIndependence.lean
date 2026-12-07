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

public import Papers.arxiv_2107_11333.Defs
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Outcome-Set Invariance, State Independence, and Stochastic Submodular Applications

This module formalizes Sections 4.4.2, 5.4, and Appendix A.3 of Shaojie Tang, "Robust Adaptive
Submodular Maximization" (`arXiv:2107.11333v4`):

* **Outcome-set invariance (`IsOutcomeInvariant`) and Proposition 2**: the condition
  `O(e, ψ) = O(e, ∅)` for realizable `ψ` and `e ∉ ψ.dom`, proving worst-case monotonicity
  (`isWorstCaseMonotone_of_pointwise_of_minimalDependent`), worst-case submodularity
  (`isWorstCaseSubmodular_of_outcomeInvariant`), and combined Proposition 2
  (`proposition_two_outcomeInvariant`).
* **Item state independence (`IsStateIndependent`) and independent priors**: conditional outcome
  independence `Pr[φ(e) = o ∣ φ ∼ ψ] = Pr[φ(e) = o]`, implication `IsOutcomeInvariant`,
  bridge to `ProbabilityTheory.prodPMF` (`isStateIndependent_prodPMF`), adaptive submodularity
  (`isAdaptiveSubmodular_of_stateIndependent`), and the Section 5.4 four-condition proposition
  (`stateIndependent_robust_conditions`, `prodPMF_robust_conditions`).
* **Three stochastic submodular maximization applications**:
  1. Unreliable sensor selection (`sensorUtility`, `sensorUtility_robust_conditions`).
  2. Stochastic maximum $k$-cover (`stochasticCoverUtility`,
     `stochasticCoverUtility_robust_conditions`).
  3. Adaptive match-making on an undirected `SimpleGraph` (`matchMakingUtility`,
     `matchMakingFeasible`, `matchMakingUtility_robust_conditions`,
     `matchMakingUtility_simpleGraph_robust_conditions`).
* **Non-degenerate witness**: `exists_nondegenerate_sensorUtility_robust` instantiating
  `sensorUtility` on `Fin 2` with a fair independent prior and strictly submodular objective.

## Standard axioms

All definitions and theorems in this module rely only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2107_11333

open AdaptiveSubmodular

section OutcomeInvarianceAndPropTwo

variable {E O : Type*}

/-! ### Outcome-set invariance and Proposition 2 -/

/-- Outcome-set invariance condition `O(e, ψ) = O(e, ∅)`: for every positive-probability partial
realization `ψ` and every unobserved item `e ∉ ψ.dom`, the conditional set of possible outcomes of
`e` given `ψ` equals its unconditional set of possible outcomes given `⊥`. -/
def IsOutcomeInvariant [Fintype E] [Fintype O] (p : PMF (E → O)) : Prop :=
  ∀ ⦃e : E⦄ ⦃ψ : PartialRealization E O⦄,
    0 < probConsistent p ψ → e ∉ ψ.dom → condOutcomes p e ψ = condOutcomes p e ⊥

/-- Definitional formula for `IsOutcomeInvariant`. -/
theorem isOutcomeInvariant_def [Fintype E] [Fintype O] (p : PMF (E → O)) :
    IsOutcomeInvariant p =
      (∀ ⦃e : E⦄ ⦃ψ : PartialRealization E O⦄,
        0 < probConsistent p ψ → e ∉ ψ.dom → condOutcomes p e ψ = condOutcomes p e ⊥) := by
  unfold IsOutcomeInvariant; rfl

/-- Quantifier characterization of `IsOutcomeInvariant`. -/
@[simp]
theorem isOutcomeInvariant_iff [Fintype E] [Fintype O] {p : PMF (E → O)} :
    IsOutcomeInvariant p ↔
      ∀ ⦃e : E⦄ ⦃ψ : PartialRealization E O⦄,
        0 < probConsistent p ψ → e ∉ ψ.dom → condOutcomes p e ψ = condOutcomes p e ⊥ := by
  unfold IsOutcomeInvariant; exact Iff.rfl

/-- Eliminate `IsOutcomeInvariant` at any positive-probability `ψ` and `e ∉ ψ.dom`. -/
theorem IsOutcomeInvariant.condOutcomes_eq [Fintype E] [Fintype O] {p : PMF (E → O)}
    (hoi : IsOutcomeInvariant p) {e : E} {ψ : PartialRealization E O}
    (hψ : 0 < probConsistent p ψ) (he : e ∉ ψ.dom) :
    condOutcomes p e ψ = condOutcomes p e ⊥ :=
  (isOutcomeInvariant_iff.mp hoi) hψ he

/-- Under `IsOutcomeInvariant p`, any ordered pair `ψ ≤ ψ'` with `0 < probConsistent p ψ'` and
`e ∉ ψ'.dom` satisfies `condOutcomes p e ψ' = condOutcomes p e ψ`. -/
theorem IsOutcomeInvariant.condOutcomes_eq_of_le [Fintype E] [Fintype O] {p : PMF (E → O)}
    (hoi : IsOutcomeInvariant p) {ψ ψ' : PartialRealization E O} (hle : ψ ≤ ψ')
    (hψ' : 0 < probConsistent p ψ') {e : E} (he : e ∉ ψ'.dom) :
    condOutcomes p e ψ' = condOutcomes p e ψ := by
  have hψ : 0 < probConsistent p ψ := hψ'.trans_le (probConsistent_anti p hle)
  have heψ : e ∉ ψ.dom := fun h ↦ he (PartialRealization.dom_mono hle h)
  exact (hoi.condOutcomes_eq hψ' he).trans (hoi.condOutcomes_eq hψ heψ).symm

/-- Appendix A.3 inequality `(eq:d)`: under pointwise submodularity and minimal dependency, for
any `ψ ≤ ψ'`, `e ∉ ψ'.dom`, and `o ∈ condOutcomes p e ψ'`, the marginal gain on top of
`ψ' ∪ {(e, o)}` is at most that on top of `ψ ∪ {(e, o)}`. -/
private lemma condUtility_sub_le_of_le [Fintype E] [Fintype O] [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hpw_sub : IsPointwiseSubmodular f p)
    (hmd : IsMinimalDependent f p) {ψ ψ' : PartialRealization E O} (hle : ψ ≤ ψ')
    {e : E} (he : e ∉ ψ'.dom) {o : O} (ho' : o ∈ condOutcomes p e ψ') :
    condUtility f p (insert e ψ'.dom) (ψ'.extend e o) - condUtility f p ψ'.dom ψ' ≤
      condUtility f p (insert e ψ.dom) (ψ.extend e o) - condUtility f p ψ.dom ψ := by
  obtain ⟨φ', hφ', hcons', hφ'e⟩ := mem_condOutcomes_iff.mp ho'
  have heψ : e ∉ ψ.dom := fun h ↦ he (PartialRealization.dom_mono hle h)
  have hcons : ψ.ConsistentWith φ' := hcons'.of_le hle
  have hext' : (ψ'.extend e o).ConsistentWith φ' :=
    (PartialRealization.extend_consistentWith_iff he).mpr ⟨hcons', hφ'e⟩
  have hext : (ψ.extend e o).ConsistentWith φ' :=
    (PartialRealization.extend_consistentWith_iff heψ).mpr ⟨hcons, hφ'e⟩
  have hcu_ext' : condUtility f p (insert e ψ'.dom) (ψ'.extend e o) = f (insert e ψ'.dom) φ' := by
    simpa only [PartialRealization.dom_extend] using hmd.condUtility_eq hφ' hext'
  have hcu_ext : condUtility f p (insert e ψ.dom) (ψ.extend e o) = f (insert e ψ.dom) φ' := by
    simpa only [PartialRealization.dom_extend] using hmd.condUtility_eq hφ' hext
  rw [hcu_ext', hmd.condUtility_eq hφ' hcons', hcu_ext, hmd.condUtility_eq hφ' hcons]
  exact isPointwiseSubmodular_iff_marginal.mp hpw_sub φ' hφ'
    (PartialRealization.dom_mono hle) he

/-- Pointwise monotonicity together with minimal dependency implies worst-case monotonicity. -/
theorem isWorstCaseMonotone_of_pointwise_of_minimalDependent [Fintype E] [Fintype O]
    [DecidableEq E] {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hpw_mono : IsPointwiseMonotone f p) (hmd : IsMinimalDependent f p) :
    IsWorstCaseMonotone f p := by
  rw [isWorstCaseMonotone_iff]
  intro ψ hψ e he
  obtain ⟨o, ho, hwc⟩ := exists_mem_condOutcomes_worstCaseMarginal_eq f e hψ
  obtain ⟨φ', hφ', hcons', hφ'e⟩ := mem_condOutcomes_iff.mp ho
  have hext : (ψ.extend e o).ConsistentWith φ' :=
    (PartialRealization.extend_consistentWith_iff he).mpr ⟨hcons', hφ'e⟩
  have hcu_ext : condUtility f p (insert e ψ.dom) (ψ.extend e o) = f (insert e ψ.dom) φ' := by
    simpa only [PartialRealization.dom_extend] using hmd.condUtility_eq hφ' hext
  rw [hwc, hcu_ext, hmd.condUtility_eq hφ' hcons', sub_nonneg]
  exact hpw_mono φ' hφ' (Finset.subset_insert e ψ.dom)

/-- Outcome-set invariance together with pointwise submodularity and minimal dependency implies
worst-case submodularity (Proposition 2, second part). -/
theorem isWorstCaseSubmodular_of_outcomeInvariant [Fintype E] [Fintype O] [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hoi : IsOutcomeInvariant p)
    (hpw_sub : IsPointwiseSubmodular f p) (hmd : IsMinimalDependent f p) :
    IsWorstCaseSubmodular f p := by
  rw [isWorstCaseSubmodular_iff]
  intro ψ ψ' hle hψ' e he
  have hψ : 0 < probConsistent p ψ := hψ'.trans_le (probConsistent_anti p hle)
  obtain ⟨o', ho', hwc⟩ := exists_mem_condOutcomes_worstCaseMarginal_eq f e hψ
  have ho'' : o' ∈ condOutcomes p e ψ' := (hoi.condOutcomes_eq_of_le hle hψ' he) ▸ ho'
  calc
    worstCaseMarginal f p e ψ'
        ≤ condUtility f p (insert e ψ'.dom) (ψ'.extend e o') - condUtility f p ψ'.dom ψ' :=
          worstCaseMarginal_le_of_mem_condOutcomes f ho''
    _ ≤ condUtility f p (insert e ψ.dom) (ψ.extend e o') - condUtility f p ψ.dom ψ :=
          condUtility_sub_le_of_le hpw_sub hmd hle he ho''
    _ = worstCaseMarginal f p e ψ := hwc.symm

/-- **Proposition 2** (`pro:2`): under outcome-set invariance, pointwise submodularity, pointwise
monotonicity, and minimal dependency, the objective `f` is worst-case monotone, worst-case
submodular, and minimal-dependent under `p`. -/
theorem proposition_two_outcomeInvariant [Fintype E] [Fintype O] [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hoi : IsOutcomeInvariant p)
    (hpw_sub : IsPointwiseSubmodular f p) (hpw_mono : IsPointwiseMonotone f p)
    (hmd : IsMinimalDependent f p) :
    IsWorstCaseMonotone f p ∧ IsWorstCaseSubmodular f p ∧ IsMinimalDependent f p :=
  ⟨isWorstCaseMonotone_of_pointwise_of_minimalDependent hpw_mono hmd,
    isWorstCaseSubmodular_of_outcomeInvariant hoi hpw_sub hmd, hmd⟩

end OutcomeInvarianceAndPropTwo

section StateIndependence

variable {E O : Type*}

/-! ### Item state independence, product distributions, and Section 5.4 -/

/-- Item state independence under `p`: for every realizable partial realization `ψ`, every
unobserved item `e ∉ ψ.dom`, and every outcome `o : O`, the conditional probability
`Pr[φ(e) = o ∣ φ ∼ ψ]` equals the unconditional marginal probability `Pr[φ(e) = o]`. -/
def IsStateIndependent [Fintype E] [Fintype O] (p : PMF (E → O)) : Prop :=
  ∀ ⦃e : E⦄ ⦃ψ : PartialRealization E O⦄,
    0 < probConsistent p ψ → e ∉ ψ.dom →
      ∀ o : O, probConsistent p (ψ.extend e o) / probConsistent p ψ =
        probConsistent p (PartialRealization.ofRestrict {e} (fun _ ↦ o))

/-- Definitional formula for `IsStateIndependent`. -/
theorem isStateIndependent_def [Fintype E] [Fintype O] (p : PMF (E → O)) :
    IsStateIndependent p =
      (∀ ⦃e : E⦄ ⦃ψ : PartialRealization E O⦄,
        0 < probConsistent p ψ → e ∉ ψ.dom →
          ∀ o : O, probConsistent p (ψ.extend e o) / probConsistent p ψ =
            probConsistent p (PartialRealization.ofRestrict {e} (fun _ ↦ o))) := by
  unfold IsStateIndependent; rfl

/-- Quantifier characterization of `IsStateIndependent`. -/
@[simp]
theorem isStateIndependent_iff [Fintype E] [Fintype O] {p : PMF (E → O)} :
    IsStateIndependent p ↔
      ∀ ⦃e : E⦄ ⦃ψ : PartialRealization E O⦄,
        0 < probConsistent p ψ → e ∉ ψ.dom →
          ∀ o : O, probConsistent p (ψ.extend e o) / probConsistent p ψ =
            probConsistent p (PartialRealization.ofRestrict {e} (fun _ ↦ o)) := by
  unfold IsStateIndependent; exact Iff.rfl

private lemma bot_extend_eq_ofRestrict_singleton (e : E) (o : O) :
    (⊥ : PartialRealization E O).extend e o = PartialRealization.ofRestrict {e} (fun _ ↦ o) := by
  classical
  calc
    (⊥ : PartialRealization E O).extend e o
        = (PartialRealization.ofRestrict (∅ : Finset E) (fun _ ↦ o)).extend e o := by
          rw [PartialRealization.ofRestrict_empty]
    _ = PartialRealization.ofRestrict (insert e (∅ : Finset E)) (fun _ ↦ o) :=
          PartialRealization.extend_eq_ofRestrict ∅ (fun _ ↦ o) e
    _ = PartialRealization.ofRestrict {e} (fun _ ↦ o) := by rw [Finset.insert_empty]

/-- State independence implies outcome-set invariance `O(e, ψ) = O(e, ∅)`. -/
theorem IsStateIndependent.isOutcomeInvariant [Fintype E] [Fintype O] {p : PMF (E → O)}
    (hind : IsStateIndependent p) : IsOutcomeInvariant p := by
  rw [isOutcomeInvariant_iff]
  intro e ψ hψ he
  classical
  ext o
  rw [mem_condOutcomes_iff_probConsistent_extend_pos he,
    mem_condOutcomes_iff_probConsistent_extend_pos (Finset.notMem_empty e),
    bot_extend_eq_ofRestrict_singleton, ← (isStateIndependent_iff.mp hind) hψ he o,
    div_pos_iff_of_pos_right hψ]

/-- Extending a partial realization `ψ` at an unobserved item `e ∉ ψ.dom` scales `probConsistent`
under `ProbabilityTheory.prodPMF P` by the marginal probability `(P e o).toReal`. -/
theorem probConsistent_prodPMF_extend [Fintype E] [Fintype O] (P : E → PMF O)
    {ψ : PartialRealization E O} {e : E} (he : e ∉ ψ.dom) (o : O) :
    probConsistent (ProbabilityTheory.prodPMF P) (ψ.extend e o) =
      (P e o).toReal * probConsistent (ProbabilityTheory.prodPMF P) ψ := by
  classical
  let Θ : E → Type _ := fun _ ↦ O
  let F : ∀ i : E, Θ i → ℝ := fun i ↦ (P i).toProbDist
  let C : ProbabilityTheory.OtherTypes Θ e → Prop :=
    fun φo ↦ ∀ x : ψ.dom, ψ.val x = φo ⟨x.1, fun h ↦ he (h ▸ x.2)⟩
  let S₀ : ℝ := ∑ φo : ProbabilityTheory.OtherTypes Θ e,
    if C φo then ProbabilityTheory.otherTypeDist F e φo else 0
  have hcons_ext : ∀ (o' : O) (φo : ProbabilityTheory.OtherTypes Θ e),
      ψ.ConsistentWith (ProbabilityTheory.extendProfile e o' φo) ↔ C φo := by
    intro o' φo
    refine forall_congr' fun x ↦ ?_
    have hxne : x.1 ≠ e := fun h ↦ he (h ▸ x.2)
    rw [ProbabilityTheory.extendProfile_ne hxne o' φo]
  have hterm : ∀ (o' : O) (φo : ProbabilityTheory.OtherTypes Θ e),
      ((ProbabilityTheory.prodPMF P) (ProbabilityTheory.extendProfile e o' φo)).toReal =
        (P e o').toReal * ProbabilityTheory.otherTypeDist F e φo := fun o' φo ↦ by
    rw [← PMF.toProbDist_apply, ProbabilityTheory.toProbDist_prodPMF,
      ProbabilityTheory.prodTypeDist_extendProfile]
    rfl
  have hslice : ∀ o' : O,
      (∑ φo : ProbabilityTheory.OtherTypes Θ e,
        if C φo then (P e o').toReal * ProbabilityTheory.otherTypeDist F e φo else 0) =
        (P e o').toReal * S₀ := fun o' ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun φo _ ↦ by split_ifs <;> simp
  have hlhs :
      probConsistent (ProbabilityTheory.prodPMF P) (ψ.extend e o) = (P e o).toReal * S₀ := by
    rw [probConsistent_def, ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes e]
    simp_rw [PartialRealization.extend_consistentWith_iff he, hcons_ext,
      ProbabilityTheory.extendProfile_self, hterm]
    rw [Finset.sum_eq_single o]
    · simp_rw [and_true]; exact hslice o
    · intro o' _ ho'; exact Finset.sum_eq_zero fun φo _ ↦ by simp [ho']
    · simp
  have hrhs : probConsistent (ProbabilityTheory.prodPMF P) ψ = S₀ := by
    rw [probConsistent_def, ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes e]
    simp_rw [hcons_ext, hterm]
    rw [Finset.sum_congr rfl fun o' _ ↦ hslice o', ← Finset.sum_mul, PMF.sum_toReal_eq_one,
      one_mul]
  rw [hlhs, hrhs]

/-- Under `ProbabilityTheory.prodPMF P`, the consistency probability of a singleton observation
`{(e, o)}` equals the marginal probability `(P e o).toReal`. -/
@[simp]
theorem probConsistent_prodPMF_singleton [Fintype E] [Fintype O] (P : E → PMF O) (e : E) (o : O) :
    probConsistent (ProbabilityTheory.prodPMF P)
      (PartialRealization.ofRestrict {e} (fun _ ↦ o)) = (P e o).toReal := by
  rw [← bot_extend_eq_ofRestrict_singleton,
    probConsistent_prodPMF_extend P (Finset.notMem_empty e) o, probConsistent_bot, mul_one]

/-- Every independent product prior `ProbabilityTheory.prodPMF P` satisfies item state
independence `IsStateIndependent`. -/
theorem isStateIndependent_prodPMF [Fintype E] [Fintype O] (P : E → PMF O) :
    IsStateIndependent (ProbabilityTheory.prodPMF P) := by
  rw [isStateIndependent_iff]
  intro e ψ hψ he o
  rw [probConsistent_prodPMF_extend P he o, mul_div_cancel_right₀ _ hψ.ne',
    probConsistent_prodPMF_singleton]

private lemma condMarginal_eq_sum_extend [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) {ψ : PartialRealization E O}
    (hψ : 0 < probConsistent p ψ) {e : E} (he : e ∉ ψ.dom) :
    condMarginal f p e ψ =
      ∑ o : O, (probConsistent p (ψ.extend e o) / probConsistent p ψ) *
        (condUtility f p (insert e ψ.dom) (ψ.extend e o) - condUtility f p ψ.dom ψ) := by
  classical
  have hsum_ext :
      (∑ o : O, probConsistent p (ψ.extend e o) *
        condUtility f p (insert e ψ.dom) (ψ.extend e o)) =
        ∑ φ : E → O,
          if ψ.ConsistentWith φ then (p φ).toReal * f (insert e ψ.dom) φ else 0 := by
    simp_rw [probConsistent_mul_condUtility]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    simp only [PartialRealization.extend_consistentWith_iff he]
    by_cases hcons : ψ.ConsistentWith φ
    · simp only [hcons, true_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · simp only [hcons, false_and, ↓reduceIte, Finset.sum_const_zero]
  have hsplit :
      (∑ φ : E → O,
        if ψ.ConsistentWith φ then (p φ).toReal * (f (insert e ψ.dom) φ - f ψ.dom φ) else 0) =
        (∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal * f (insert e ψ.dom) φ else 0) -
          ∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal * f ψ.dom φ else 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun φ _ ↦ by split_ifs <;> ring
  have hmul :
      probConsistent p ψ * condMarginal f p e ψ =
        ∑ o : O, probConsistent p (ψ.extend e o) *
          (condUtility f p (insert e ψ.dom) (ψ.extend e o) - condUtility f p ψ.dom ψ) := by
    rw [probConsistent_mul_condMarginal, hsplit, ← hsum_ext, ← probConsistent_mul_condUtility,
      ← sum_probConsistent_extend p he, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun o _ ↦ by ring
  refine mul_left_cancel₀ hψ.ne' ?_
  rw [hmul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun o _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ hψ.ne']

/-- Under item state independence, pointwise submodularity, and minimal dependency, `f` is
adaptive submodular with respect to `p`. -/
theorem isAdaptiveSubmodular_of_stateIndependent [Fintype E] [Fintype O]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hind : IsStateIndependent p)
    (hpw_sub : IsPointwiseSubmodular f p) (hmd : IsMinimalDependent f p) :
    IsAdaptiveSubmodular f p := by
  classical
  rw [isAdaptiveSubmodular_iff]
  intro ψ ψ' hle hψ' e he'
  have hψ : 0 < probConsistent p ψ := hψ'.trans_le (probConsistent_anti p hle)
  have he : e ∉ ψ.dom := fun h ↦ he' (PartialRealization.dom_mono hle h)
  rw [condMarginal_eq_sum_extend f p hψ' he', condMarginal_eq_sum_extend f p hψ he]
  refine Finset.sum_le_sum fun o _ ↦ ?_
  rw [(isStateIndependent_iff.mp hind) hψ' he' o, (isStateIndependent_iff.mp hind) hψ he o]
  by_cases ho' : o ∈ condOutcomes p e ψ'
  · exact mul_le_mul_of_nonneg_left (condUtility_sub_le_of_le hpw_sub hmd hle he' ho')
      (probConsistent_nonneg p _)
  · have hnotpos : ¬ 0 < probConsistent p (ψ'.extend e o) := by
      rwa [← mem_condOutcomes_iff_probConsistent_extend_pos he']
    have hzero : probConsistent p (ψ'.extend e o) = 0 :=
      le_antisymm (not_lt.mp hnotpos) (probConsistent_nonneg p _)
    have hmarg0 : probConsistent p (PartialRealization.ofRestrict {e} (fun _ ↦ o)) = 0 := by
      rw [← (isStateIndependent_iff.mp hind) hψ' he' o, hzero, zero_div]
    rw [hmarg0, zero_mul, zero_mul]

/-- **Section 5.4 Proposition**: under item state independence, pointwise submodularity, pointwise
monotonicity, and minimal dependency, the objective `f` satisfies all four robust adaptive
submodular maximization conditions under `p`. -/
theorem stateIndependent_robust_conditions [Fintype E] [Fintype O] [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hind : IsStateIndependent p)
    (hpw_sub : IsPointwiseSubmodular f p) (hpw_mono : IsPointwiseMonotone f p)
    (hmd : IsMinimalDependent f p) :
    IsWorstCaseMonotone f p ∧ IsWorstCaseSubmodular f p ∧
      IsAdaptiveSubmodular f p ∧ IsMinimalDependent f p :=
  ⟨isWorstCaseMonotone_of_pointwise_of_minimalDependent hpw_mono hmd,
    isWorstCaseSubmodular_of_outcomeInvariant hind.isOutcomeInvariant hpw_sub hmd,
    isAdaptiveSubmodular_of_stateIndependent hind hpw_sub hmd, hmd⟩

/-- Corollary of Section 5.4 for an independent product prior `ProbabilityTheory.prodPMF P`. -/
theorem prodPMF_robust_conditions [Fintype E] [Fintype O] [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} (P : E → PMF O)
    (hpw_sub : IsPointwiseSubmodular f (ProbabilityTheory.prodPMF P))
    (hpw_mono : IsPointwiseMonotone f (ProbabilityTheory.prodPMF P))
    (hmd : IsMinimalDependent f (ProbabilityTheory.prodPMF P)) :
    IsWorstCaseMonotone f (ProbabilityTheory.prodPMF P) ∧
      IsWorstCaseSubmodular f (ProbabilityTheory.prodPMF P) ∧
      IsAdaptiveSubmodular f (ProbabilityTheory.prodPMF P) ∧
      IsMinimalDependent f (ProbabilityTheory.prodPMF P) :=
  stateIndependent_robust_conditions (isStateIndependent_prodPMF P) hpw_sub hpw_mono hmd

end StateIndependence

section Applications

/-! ### Three concrete stochastic submodular maximization applications -/

section UnreliableSensorSelection

variable {E : Type*}

/-- Utility function of Unreliable Sensor Selection: given informativeness `g : Finset E → ℝ`,
subset `S`, and sensor statuses `φ : E → Bool` (`true` = working, `false` = failed), returns
`g (S.filter (fun e ↦ φ e = true))`. -/
def sensorUtility (g : Finset E → ℝ) (S : Finset E) (φ : E → Bool) : ℝ :=
  g (S.filter (fun e ↦ φ e = true))

/-- Definitional formula for `sensorUtility`. -/
theorem sensorUtility_def (g : Finset E → ℝ) :
    sensorUtility g = fun S φ ↦ g (S.filter (fun e ↦ φ e = true)) := by
  unfold sensorUtility; rfl

/-- Evaluation formula for `sensorUtility`. -/
@[simp]
theorem sensorUtility_apply (g : Finset E → ℝ) (S : Finset E) (φ : E → Bool) :
    sensorUtility g S φ = g (S.filter (fun e ↦ φ e = true)) := by
  unfold sensorUtility; rfl

/-- Nonnegativity of `sensorUtility g` when `0 ≤ g ∅` and `g` is monotone. -/
theorem sensorUtility_nonneg {g : Finset E → ℝ} (hg0 : 0 ≤ g ∅) (hg_mono : Monotone g)
    (S : Finset E) (φ : E → Bool) : 0 ≤ sensorUtility g S φ := by
  rw [sensorUtility_apply]; exact hg0.trans (hg_mono (Finset.empty_subset _))

/-- Pointwise monotonicity of `sensorUtility g` when `g` is monotone. -/
theorem sensorUtility_pointwiseMonotone {g : Finset E → ℝ} (hg_mono : Monotone g)
    (p : PMF (E → Bool)) : IsPointwiseMonotone (sensorUtility g) p := by
  intro φ _ S T hST
  dsimp only; rw [sensorUtility_apply, sensorUtility_apply]
  exact hg_mono (Finset.filter_subset_filter _ hST)

/-- Pointwise submodularity of `sensorUtility g` when `g` is submodular. -/
theorem sensorUtility_pointwiseSubmodular [DecidableEq E] {g : Finset E → ℝ}
    (hg_sub : TauCeti.IsSubmodular g) (p : PMF (E → Bool)) :
    IsPointwiseSubmodular (sensorUtility g) p := by
  rw [isPointwiseSubmodular_iff]
  intro φ _
  rw [TauCeti.isSubmodular_def]
  intro A B
  change sensorUtility g (A ∪ B) φ + sensorUtility g (A ∩ B) φ ≤
    sensorUtility g A φ + sensorUtility g B φ
  simp only [sensorUtility_apply, Finset.filter_union, Finset.filter_inter_distrib]
  exact hg_sub.apply _ _

/-- Minimal dependency of `sensorUtility g` under any prior `p`. -/
theorem sensorUtility_minimalDependent [Fintype E] (g : Finset E → ℝ) (p : PMF (E → Bool)) :
    IsMinimalDependent (sensorUtility g) p := by
  rw [isMinimalDependent_iff_eq_on_support]
  intro S φ₁ φ₂ _ _ heq
  rw [sensorUtility_apply, sensorUtility_apply]
  exact congrArg g (Finset.filter_congr fun e he ↦ by rw [heq e he])

/-- Under independent sensor priors `P : E → PMF Bool` and monotone submodular `g`,
`sensorUtility g` satisfies all four robust adaptive submodular maximization conditions. -/
theorem sensorUtility_robust_conditions [Fintype E] [DecidableEq E] {g : Finset E → ℝ}
    (hg_mono : Monotone g) (hg_sub : TauCeti.IsSubmodular g) (P : E → PMF Bool) :
    IsWorstCaseMonotone (sensorUtility g) (ProbabilityTheory.prodPMF P) ∧
      IsWorstCaseSubmodular (sensorUtility g) (ProbabilityTheory.prodPMF P) ∧
      IsAdaptiveSubmodular (sensorUtility g) (ProbabilityTheory.prodPMF P) ∧
      IsMinimalDependent (sensorUtility g) (ProbabilityTheory.prodPMF P) :=
  prodPMF_robust_conditions P (sensorUtility_pointwiseSubmodular hg_sub _)
    (sensorUtility_pointwiseMonotone hg_mono _) (sensorUtility_minimalDependent g _)

end UnreliableSensorSelection

section StochasticMaxKCover

variable {E U : Type*}

/-- Utility function of Stochastic Maximum $k$-Cover: given realization `φ : E → Finset U`
assigning covered elements of `U` to each item in `E`, returns `((S.biUnion φ).card : ℝ)`. -/
def stochasticCoverUtility [DecidableEq U] (S : Finset E) (φ : E → Finset U) : ℝ :=
  ((S.biUnion φ).card : ℝ)

/-- Definitional formula for `stochasticCoverUtility`. -/
theorem stochasticCoverUtility_def [DecidableEq U] :
    (stochasticCoverUtility : Finset E → (E → Finset U) → ℝ) =
      fun S φ ↦ ((S.biUnion φ).card : ℝ) := by
  unfold stochasticCoverUtility; rfl

/-- Evaluation formula for `stochasticCoverUtility`. -/
@[simp]
theorem stochasticCoverUtility_apply [DecidableEq U] (S : Finset E) (φ : E → Finset U) :
    stochasticCoverUtility S φ = ((S.biUnion φ).card : ℝ) := by
  unfold stochasticCoverUtility; rfl

/-- Nonnegativity of `stochasticCoverUtility`. -/
theorem stochasticCoverUtility_nonneg [DecidableEq U] (S : Finset E) (φ : E → Finset U) :
    0 ≤ stochasticCoverUtility S φ := by
  rw [stochasticCoverUtility_apply]; exact Nat.cast_nonneg _

/-- Pointwise monotonicity of `stochasticCoverUtility` under any prior `p`. -/
theorem stochasticCoverUtility_pointwiseMonotone [DecidableEq U] (p : PMF (E → Finset U)) :
    IsPointwiseMonotone stochasticCoverUtility p := by
  intro φ _ S T hST
  dsimp only; rw [stochasticCoverUtility_apply, stochasticCoverUtility_apply, Nat.cast_le]
  exact Finset.card_le_card
    (Finset.biUnion_subset.mpr fun e he ↦ Finset.subset_biUnion_of_mem φ (hST he))

/-- Pointwise submodularity of `stochasticCoverUtility` under any prior `p`. -/
theorem stochasticCoverUtility_pointwiseSubmodular [DecidableEq U] (p : PMF (E → Finset U)) :
    IsPointwiseSubmodular stochasticCoverUtility p := by
  classical
  rw [isPointwiseSubmodular_iff]
  intro φ _
  rw [TauCeti.isSubmodular_def]
  intro A B
  change stochasticCoverUtility (A ∪ B) φ + stochasticCoverUtility (A ∩ B) φ ≤
    stochasticCoverUtility A φ + stochasticCoverUtility B φ
  simp only [stochasticCoverUtility_apply]
  have hinter : (A ∩ B).biUnion φ ⊆ A.biUnion φ ∩ B.biUnion φ := fun u hu ↦ by
    obtain ⟨e, he, hue⟩ := Finset.mem_biUnion.mp hu
    rcases Finset.mem_inter.mp he with ⟨heA, heB⟩
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨e, heA, hue⟩, Finset.mem_biUnion.mpr ⟨e, heB, hue⟩⟩
  have hnat : ((A ∪ B).biUnion φ).card + ((A ∩ B).biUnion φ).card ≤
      (A.biUnion φ).card + (B.biUnion φ).card := by
    rw [Finset.union_biUnion, ← Finset.card_union_add_card_inter (A.biUnion φ) (B.biUnion φ)]
    exact Nat.add_le_add_left (Finset.card_le_card hinter) _
  exact_mod_cast hnat

/-- Minimal dependency of `stochasticCoverUtility` under any prior `p`. -/
theorem stochasticCoverUtility_minimalDependent [Fintype E] [Fintype U] [DecidableEq U]
    (p : PMF (E → Finset U)) : IsMinimalDependent stochasticCoverUtility p := by
  rw [isMinimalDependent_iff_eq_on_support]
  intro S φ₁ φ₂ _ _ heq
  rw [stochasticCoverUtility_apply, stochasticCoverUtility_apply]
  congr 2; exact Finset.biUnion_congr rfl fun e he ↦ heq e he

/-- Under independent covered-subset priors `P : E → PMF (Finset U)`, `stochasticCoverUtility`
satisfies all four robust adaptive submodular maximization conditions. -/
theorem stochasticCoverUtility_robust_conditions [Fintype E] [DecidableEq E] [Fintype U]
    [DecidableEq U] (P : E → PMF (Finset U)) :
    IsWorstCaseMonotone stochasticCoverUtility (ProbabilityTheory.prodPMF P) ∧
      IsWorstCaseSubmodular stochasticCoverUtility (ProbabilityTheory.prodPMF P) ∧
      IsAdaptiveSubmodular stochasticCoverUtility (ProbabilityTheory.prodPMF P) ∧
      IsMinimalDependent stochasticCoverUtility (ProbabilityTheory.prodPMF P) :=
  prodPMF_robust_conditions P
    (stochasticCoverUtility_pointwiseSubmodular (ProbabilityTheory.prodPMF P))
    (stochasticCoverUtility_pointwiseMonotone (ProbabilityTheory.prodPMF P))
    (stochasticCoverUtility_minimalDependent (ProbabilityTheory.prodPMF P))

end StochasticMaxKCover

section AdaptiveMatchMaking

/-- Utility function of Adaptive Match-Making: given matching-score function `score : O → ℝ`,
selected edge set `S : Finset E`, and realized edge states `φ : E → O`, returns
`∑ e ∈ S, score (φ e)`. -/
def matchMakingUtility {E O : Type*} (score : O → ℝ) (S : Finset E) (φ : E → O) : ℝ :=
  ∑ e ∈ S, score (φ e)

/-- Definitional formula for `matchMakingUtility`. -/
theorem matchMakingUtility_def {E O : Type*} (score : O → ℝ) :
    (matchMakingUtility score : Finset E → (E → O) → ℝ) = fun S φ ↦ ∑ e ∈ S, score (φ e) := by
  unfold matchMakingUtility; rfl

/-- Evaluation formula for `matchMakingUtility`. -/
@[simp]
theorem matchMakingUtility_apply {E O : Type*} (score : O → ℝ) (S : Finset E) (φ : E → O) :
    matchMakingUtility score S φ = ∑ e ∈ S, score (φ e) := by
  unfold matchMakingUtility; rfl

/-- Nonnegativity of `matchMakingUtility` when matching scores are nonnegative. -/
theorem matchMakingUtility_nonneg {E O : Type*} {score : O → ℝ} (hscore : ∀ o, 0 ≤ score o)
    (S : Finset E) (φ : E → O) : 0 ≤ matchMakingUtility score S φ := by
  rw [matchMakingUtility_apply]; exact Finset.sum_nonneg fun e _ ↦ hscore (φ e)

/-- Pointwise monotonicity of `matchMakingUtility` when matching scores are nonnegative. -/
theorem matchMakingUtility_pointwiseMonotone {E O : Type*} {score : O → ℝ}
    (hscore : ∀ o, 0 ≤ score o) (p : PMF (E → O)) :
    IsPointwiseMonotone (matchMakingUtility score) p := by
  intro φ _ S T hST
  dsimp only; rw [matchMakingUtility_apply, matchMakingUtility_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg hST fun e _ _ ↦ hscore (φ e)

/-- Pointwise submodularity of `matchMakingUtility` under any prior `p`. -/
theorem matchMakingUtility_pointwiseSubmodular {E O : Type*} (score : O → ℝ)
    (p : PMF (E → O)) : IsPointwiseSubmodular (matchMakingUtility score) p := by
  classical
  rw [isPointwiseSubmodular_iff]
  intro φ _
  simpa only [matchMakingUtility_def] using TauCeti.isSubmodular_finsetSum (fun e ↦ score (φ e))

/-- Minimal dependency of `matchMakingUtility` under any prior `p`. -/
theorem matchMakingUtility_minimalDependent {E O : Type*} [Fintype E] [Fintype O] (score : O → ℝ)
    (p : PMF (E → O)) : IsMinimalDependent (matchMakingUtility score) p := by
  rw [isMinimalDependent_iff_eq_on_support]
  intro S φ₁ φ₂ _ _ heq
  rw [matchMakingUtility_apply, matchMakingUtility_apply]
  exact Finset.sum_congr rfl fun e he ↦ congrArg score (heq e he)

/-- Under independent edge-state priors `P : E → PMF O` and nonnegative matching scores,
`matchMakingUtility score` satisfies all four robust adaptive submodular maximization
conditions. -/
theorem matchMakingUtility_robust_conditions {E O : Type*} [Fintype E] [Fintype O] [DecidableEq E]
    {score : O → ℝ} (hscore : ∀ o, 0 ≤ score o) (P : E → PMF O) :
    IsWorstCaseMonotone (matchMakingUtility score) (ProbabilityTheory.prodPMF P) ∧
      IsWorstCaseSubmodular (matchMakingUtility score) (ProbabilityTheory.prodPMF P) ∧
      IsAdaptiveSubmodular (matchMakingUtility score) (ProbabilityTheory.prodPMF P) ∧
      IsMinimalDependent (matchMakingUtility score) (ProbabilityTheory.prodPMF P) :=
  prodPMF_robust_conditions P
    (matchMakingUtility_pointwiseSubmodular score (ProbabilityTheory.prodPMF P))
    (matchMakingUtility_pointwiseMonotone hscore (ProbabilityTheory.prodPMF P))
    (matchMakingUtility_minimalDependent score (ProbabilityTheory.prodPMF P))

/-- Degree-constrained edge sets on an undirected compatibility graph `G : SimpleGraph V` where
each participant `v : V` accepts at most `cap v` matches. -/
def matchMakingFeasible {V : Type*} [DecidableEq V] (G : SimpleGraph V) (cap : V → ℕ) :
    Set (Finset G.edgeSet) :=
  {S | ∀ v : V, (S.filter (fun e ↦ v ∈ e.1)).card ≤ cap v}

/-- Definitional formula for `matchMakingFeasible`. -/
theorem matchMakingFeasible_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) (cap : V → ℕ) :
    matchMakingFeasible G cap = {S | ∀ v : V, (S.filter (fun e ↦ v ∈ e.1)).card ≤ cap v} := by
  unfold matchMakingFeasible; rfl

/-- Membership characterization for `matchMakingFeasible`. -/
@[simp]
theorem matchMakingFeasible_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) (cap : V → ℕ)
    {S : Finset G.edgeSet} :
    S ∈ matchMakingFeasible G cap ↔ ∀ v : V, (S.filter (fun e ↦ v ∈ e.1)).card ≤ cap v := by
  unfold matchMakingFeasible; exact Iff.rfl

/-- The degree-cap constraint `matchMakingFeasible G cap` is a hereditary independence family. -/
theorem isHereditaryFamily_matchMakingFeasible {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (cap : V → ℕ) : IsHereditaryFamily (matchMakingFeasible G cap) := by
  refine ⟨(matchMakingFeasible_iff G cap).mpr fun v ↦ by simp, fun A B hBA hA ↦ ?_⟩
  exact (matchMakingFeasible_iff G cap).mpr fun v ↦
    (Finset.card_le_card (Finset.filter_subset_filter _ hBA)).trans
      ((matchMakingFeasible_iff G cap).mp hA v)

/-- Adaptive match-making specialized directly to the edge set `G.edgeSet` of an undirected graph
`G : SimpleGraph V` with independent edge-state priors `P : G.edgeSet → PMF O` and nonnegative
scores. -/
theorem matchMakingUtility_simpleGraph_robust_conditions {V O : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] [Fintype O] [DecidableEq G.edgeSet] {score : O → ℝ}
    (hscore : ∀ o, 0 ≤ score o) (P : G.edgeSet → PMF O) :
    IsWorstCaseMonotone (matchMakingUtility score) (ProbabilityTheory.prodPMF P) ∧
      IsWorstCaseSubmodular (matchMakingUtility score) (ProbabilityTheory.prodPMF P) ∧
      IsAdaptiveSubmodular (matchMakingUtility score) (ProbabilityTheory.prodPMF P) ∧
      IsMinimalDependent (matchMakingUtility score) (ProbabilityTheory.prodPMF P) :=
  matchMakingUtility_robust_conditions hscore P

end AdaptiveMatchMaking

end Applications

section SanityWitness

/-! ### Non-degenerate concrete sanity witness instantiating `sensorUtility` -/

private def sensorCoverOne (S : Finset (Fin 2)) : ℝ :=
  if S.Nonempty then 1 else 0

private lemma sensorCoverOne_monotone : Monotone sensorCoverOne := by
  intro A B hAB
  dsimp only [sensorCoverOne]
  split_ifs with hA hB
  · exact le_rfl
  · exact absurd (hA.mono hAB) hB
  · exact zero_le_one
  · exact le_rfl

private lemma sensorCoverOne_submodular : TauCeti.IsSubmodular sensorCoverOne := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  dsimp only [sensorCoverOne]
  by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
  · have hAB : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
    simp only [hAB, hA, hB, ↓reduceIte]
    split_ifs <;> norm_num
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    subst hB; simp [hA]
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA; simp [hB]
  · rw [Finset.not_nonempty_iff_eq_empty] at hA hB
    subst hA; subst hB; simp

private noncomputable def fairBoolPMF : PMF Bool :=
  PMF.ofFintype (fun _ ↦ ((2⁻¹ : ℝ≥0) : ℝ≥0∞)) (by rw [Fintype.sum_bool]; norm_cast; norm_num)

/-- Non-degenerate concrete instantiation of `sensorUtility` on two unreliable sensors with fair
independent Bernoulli priors and a strictly submodular nonnegative monotone informativeness
function. -/
theorem exists_nondegenerate_sensorUtility_robust :
    ∃ (g : Finset (Fin 2) → ℝ) (P : Fin 2 → PMF Bool),
      0 ≤ g ∅ ∧ Monotone g ∧ TauCeti.IsSubmodular g ∧
      g ({0} ∪ {1}) + g ({0} ∩ {1}) < g {0} + g {1} ∧
      (∀ φ : Fin 2 → Bool, 0 < (ProbabilityTheory.prodPMF P φ).toReal) ∧
      (∀ S φ, 0 ≤ sensorUtility g S φ) ∧
      IsWorstCaseMonotone (sensorUtility g) (ProbabilityTheory.prodPMF P) ∧
      IsWorstCaseSubmodular (sensorUtility g) (ProbabilityTheory.prodPMF P) ∧
      IsAdaptiveSubmodular (sensorUtility g) (ProbabilityTheory.prodPMF P) ∧
      IsMinimalDependent (sensorUtility g) (ProbabilityTheory.prodPMF P) := by
  have hg0 : 0 ≤ sensorCoverOne ∅ := by simp [sensorCoverOne]
  refine ⟨sensorCoverOne, fun _ ↦ fairBoolPMF, hg0, sensorCoverOne_monotone,
    sensorCoverOne_submodular, ?_, ?_,
    sensorUtility_nonneg hg0 sensorCoverOne_monotone,
    sensorUtility_robust_conditions sensorCoverOne_monotone sensorCoverOne_submodular _⟩
  · have hinter : ({0} ∩ {1} : Finset (Fin 2)) = ∅ := by decide
    simp only [sensorCoverOne, hinter, Finset.not_nonempty_empty, ↓reduceIte,
      Finset.union_nonempty, Finset.singleton_nonempty, or_self]
    norm_num
  · intro φ
    rw [ProbabilityTheory.toReal_prodPMF_apply]
    refine Finset.prod_pos fun i _ ↦ ?_
    simp only [fairBoolPMF, PMF.ofFintype_apply, ENNReal.coe_toReal, NNReal.coe_inv,
      NNReal.coe_ofNat]
    norm_num

end SanityWitness

end Papers.arxiv_2107_11333
