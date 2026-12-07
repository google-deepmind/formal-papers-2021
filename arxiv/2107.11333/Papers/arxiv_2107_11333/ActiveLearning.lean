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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pool-Based Active Learning and Generalized Binary Search

This module formalizes the pool-based active learning (generalized binary search) application from
Sections 4.3.1 (eq. (10), Proposition 1), 5.4 (Proposition 4), and Appendix A.2 of Shaojie Tang,
"Robust Adaptive Submodular Maximization" (`arXiv:2107.11333v4`).

* **Active learning setup (`activeLearningPrior`, `activeVersionSpace`, `versionSpaceMass`,
  `activeLearningUtility`)**: given a finite hypothesis class `H`, labeling map
  `label : H → E → O`, and prior `pH : PMF H`, we push forward `pH` to `E → O`, define the
  consistent version space `ℋ(ψ)` and its probability mass
  `p_H(ℋ(ψ)) = probConsistent (pH.map label) ψ`, and define the version-space-reduction utility
  `f(S, φ) = 1 - p_H(ℋ(φ|_S))` (with direct specialization to `H = (E → O)` and `label = id`).
* **Exact marginals and structural guarantees**: minimal dependency
  (`isMinimalDependent_activeLearningUtility`), conditional expected utility
  (`condUtility_activeLearningUtility`), worst-case monotonicity
  (`isWorstCaseMonotone_activeLearningUtility`), worst-case submodularity
  (`isWorstCaseSubmodular_activeLearningUtility`), Golovin–Krause adaptive submodularity
  (`isAdaptiveSubmodular_activeLearningUtility`), the combined four-property proposition
  (`activeLearningUtility_robust_conditions`, `activeLearningUtility_id_robust_conditions`), and a
  concrete non-degenerate three-hypothesis witness on `Fin 2 → Bool`.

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

private lemma ofRestrict_dom_eq_of_consistentWith {E O : Type*} {ψ : PartialRealization E O}
    {φ : E → O} (hcons : ψ.ConsistentWith φ) :
    PartialRealization.ofRestrict ψ.dom φ = ψ := by
  refine PartialRealization.eq_of_dom_eq (PartialRealization.dom_ofRestrict ψ.dom φ) fun x ↦ ?_
  rw [PartialRealization.val_ofRestrict]
  have hx : x.1 ∈ ψ.dom := by simpa [PartialRealization.dom_ofRestrict] using x.2
  exact ((PartialRealization.consistentWith_iff_forall_mem.mp hcons) x.1 hx).symm

section ActiveLearningSetup

/-! ### Active learning prior, version space, and utility -/

/-- Induced prior distribution `p(φ) = ℙ_{H ∼ pH}[label H = φ]` on full realizations `E → O`. -/
noncomputable def activeLearningPrior {E O H : Type*} (label : H → (E → O)) (pH : PMF H) :
    PMF (E → O) :=
  pH.map label

/-- Definitional formula for `activeLearningPrior`. -/
theorem activeLearningPrior_def {E O H : Type*} (label : H → (E → O)) (pH : PMF H) :
    activeLearningPrior label pH = pH.map label := by
  unfold activeLearningPrior
  rfl

/-- Under `H = (E → O)` and `label = id`, `activeLearningPrior` recovers `p`. -/
@[simp]
theorem activeLearningPrior_id {E O : Type*} (p : PMF (E → O)) :
    activeLearningPrior (id : (E → O) → (E → O)) p = p := by
  rw [activeLearningPrior_def, PMF.map_id]

/-- Support characterization for `activeLearningPrior`. -/
theorem activeLearningPrior_support {E O H : Type*} (label : H → (E → O)) (pH : PMF H) :
    (activeLearningPrior label pH).support = label '' pH.support := by
  rw [activeLearningPrior_def, PMF.support_map]

/-- Membership in the support of `activeLearningPrior`. -/
theorem mem_activeLearningPrior_support_iff {E O H : Type*} {label : H → (E → O)} {pH : PMF H}
    {φ : E → O} :
    φ ∈ (activeLearningPrior label pH).support ↔ ∃ h ∈ pH.support, label h = φ := by
  rw [activeLearningPrior_support, Set.mem_image]

/-- Version space `ℋ(ψ)` consisting of all hypotheses `h : H` whose labeling `label h` is
consistent with the partial realization `ψ`. -/
noncomputable def activeVersionSpace {E O H : Type*} [Fintype H] (label : H → (E → O))
    (ψ : PartialRealization E O) : Finset H := by
  classical
  exact Finset.univ.filter (fun h ↦ ψ.ConsistentWith (label h))

/-- Membership characterization for `activeVersionSpace`. -/
@[simp]
theorem mem_activeVersionSpace_iff {E O H : Type*} [Fintype H] {label : H → (E → O)}
    {ψ : PartialRealization E O} {h : H} :
    h ∈ activeVersionSpace label ψ ↔ ψ.ConsistentWith (label h) := by
  unfold activeVersionSpace
  classical
  simp

/-- At the empty partial realization `⊥`, the version space contains every hypothesis in `H`. -/
@[simp]
theorem activeVersionSpace_bot {E O H : Type*} [Fintype H] (label : H → (E → O)) :
    activeVersionSpace label (⊥ : PartialRealization E O) = Finset.univ := by
  ext h
  simp

/-- Version spaces are antitone along the sub-realization order `ψ ≤ ψ'`. -/
theorem activeVersionSpace_anti {E O H : Type*} [Fintype H] (label : H → (E → O))
    {ψ ψ' : PartialRealization E O} (hle : ψ ≤ ψ') :
    activeVersionSpace label ψ' ⊆ activeVersionSpace label ψ := by
  intro h hh
  exact mem_activeVersionSpace_iff.mpr ((mem_activeVersionSpace_iff.mp hh).of_le hle)

/-- Membership in the version space of an extended partial realization `ψ.extend e o` for
`e ∉ ψ.dom`. -/
theorem mem_activeVersionSpace_extend_iff {E O H : Type*} [Fintype H] {label : H → (E → O)}
    {ψ : PartialRealization E O} {e : E} (he : e ∉ ψ.dom) {o : O} {h : H} :
    h ∈ activeVersionSpace label (ψ.extend e o) ↔
      h ∈ activeVersionSpace label ψ ∧ label h e = o := by
  simp only [mem_activeVersionSpace_iff, PartialRealization.extend_consistentWith_iff he]

/-- Extending an unobserved item shrinks the version space. -/
theorem activeVersionSpace_extend_subset {E O H : Type*} [Fintype H] (label : H → (E → O))
    {ψ : PartialRealization E O} {e : E} (he : e ∉ ψ.dom) (o : O) :
    activeVersionSpace label (ψ.extend e o) ⊆ activeVersionSpace label ψ :=
  activeVersionSpace_anti label (PartialRealization.le_extend_of_notMem he o)

/-- Probability mass `p_H(ℋ(ψ))` of the version space under hypothesis prior `pH`. -/
noncomputable def versionSpaceMass {E O H : Type*} [Fintype H] (label : H → (E → O))
    (pH : PMF H) (ψ : PartialRealization E O) : ℝ :=
  ∑ h ∈ activeVersionSpace label ψ, (pH h).toReal

/-- Definitional formula for `versionSpaceMass`. -/
theorem versionSpaceMass_def {E O H : Type*} [Fintype H] (label : H → (E → O)) (pH : PMF H)
    (ψ : PartialRealization E O) :
    versionSpaceMass label pH ψ = ∑ h ∈ activeVersionSpace label ψ, (pH h).toReal := by
  unfold versionSpaceMass
  rfl

/-- At `⊥`, the version space probability mass equals `1`. -/
@[simp]
theorem versionSpaceMass_bot {E O H : Type*} [Fintype H] (label : H → (E → O)) (pH : PMF H) :
    versionSpaceMass label pH (⊥ : PartialRealization E O) = 1 := by
  rw [versionSpaceMass_def, activeVersionSpace_bot, PMF.sum_toReal_eq_one]

/-- Every version space probability mass is nonnegative. -/
theorem versionSpaceMass_nonneg {E O H : Type*} [Fintype H] (label : H → (E → O)) (pH : PMF H)
    (ψ : PartialRealization E O) : 0 ≤ versionSpaceMass label pH ψ := by
  rw [versionSpaceMass_def]
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Version space probability mass is antitone along `ψ ≤ ψ'`. -/
theorem versionSpaceMass_anti {E O H : Type*} [Fintype H] (label : H → (E → O)) (pH : PMF H) :
    Antitone (versionSpaceMass (E := E) (O := O) label pH) := by
  intro ψ ψ' hle
  rw [versionSpaceMass_def, versionSpaceMass_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (activeVersionSpace_anti label hle)
    fun _ _ _ ↦ ENNReal.toReal_nonneg

/-- Every version space probability mass is at most `1`. -/
theorem versionSpaceMass_le_one {E O H : Type*} [Fintype H] (label : H → (E → O)) (pH : PMF H)
    (ψ : PartialRealization E O) : versionSpaceMass label pH ψ ≤ 1 :=
  (versionSpaceMass_anti label pH bot_le).trans_eq (versionSpaceMass_bot label pH)

/-- Key bridge: version space mass under `pH` equals consistency probability under the
pushed-forward realization prior `activeLearningPrior label pH`. -/
theorem versionSpaceMass_eq_probConsistent {E O H : Type*} [Fintype E] [Fintype O] [Fintype H]
    (label : H → (E → O)) (pH : PMF H) (ψ : PartialRealization E O) :
    versionSpaceMass label pH ψ = probConsistent (activeLearningPrior label pH) ψ := by
  classical
  rw [versionSpaceMass_def, probConsistent_def, activeLearningPrior_def]
  have hmap : ∀ φ : E → O,
      ((pH.map label) φ).toReal = ∑ h : H, if φ = label h then (pH h).toReal else 0 := by
    intro φ
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun h _ ↦ by split_ifs <;> simp [pH.apply_ne_top h])]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hmap]
  have hpush : ∀ φ : E → O,
      (if ψ.ConsistentWith φ then ∑ h : H, (if φ = label h then (pH h).toReal else 0) else 0) =
        ∑ h : H,
          if φ = label h then (if ψ.ConsistentWith (label h) then (pH h).toReal else 0)
          else 0 := by
    intro φ
    by_cases hcons : ψ.ConsistentWith φ
    · simp only [hcons, ↓reduceIte]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      by_cases heq : φ = label h
      · have hcons' : ψ.ConsistentWith (label h) := heq ▸ hcons
        simp only [heq, hcons', ↓reduceIte]
      · simp only [heq, ↓reduceIte]
    · simp only [hcons, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun h _ ↦ ?_
      by_cases heq : φ = label h
      · have hcons' : ¬ ψ.ConsistentWith (label h) := heq ▸ hcons
        simp only [heq, hcons', ↓reduceIte]
      · simp only [heq, ↓reduceIte]
  simp_rw [hpush]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext h
  simp

/-- Specialization of `versionSpaceMass_eq_probConsistent` to `H = (E → O)` and `label = id`. -/
@[simp]
theorem versionSpaceMass_id {E O : Type*} [Fintype E] [DecidableEq E] [Fintype O]
    (p : PMF (E → O)) (ψ : PartialRealization E O) :
    versionSpaceMass (id : (E → O) → (E → O)) p ψ = probConsistent p ψ := by
  rw [versionSpaceMass_eq_probConsistent, activeLearningPrior_id]

/-- Version-space-reduction utility `f(S, φ) = 1 - p_H(ℋ(φ|_S))` for pool-based active
learning. -/
noncomputable def activeLearningUtility {E O H : Type*} [Fintype H] (label : H → (E → O))
    (pH : PMF H) (S : Finset E) (φ : E → O) : ℝ :=
  1 - versionSpaceMass label pH (PartialRealization.ofRestrict S φ)

/-- Definitional formula for `activeLearningUtility`. -/
theorem activeLearningUtility_def {E O H : Type*} [Fintype H] (label : H → (E → O))
    (pH : PMF H) (S : Finset E) (φ : E → O) :
    activeLearningUtility label pH S φ =
      1 - versionSpaceMass label pH (PartialRealization.ofRestrict S φ) := by
  unfold activeLearningUtility
  rfl

/-- Active learning utility is normalized: `f ∅ φ = 0`. -/
@[simp]
theorem activeLearningUtility_empty {E O H : Type*} [Fintype H] (label : H → (E → O))
    (pH : PMF H) (φ : E → O) :
    activeLearningUtility label pH ∅ φ = 0 := by
  rw [activeLearningUtility_def, PartialRealization.ofRestrict_empty, versionSpaceMass_bot,
    sub_self]

/-- Active learning utility is everywhere nonnegative. -/
theorem activeLearningUtility_nonneg {E O H : Type*} [Fintype H] (label : H → (E → O))
    (pH : PMF H) (S : Finset E) (φ : E → O) :
    0 ≤ activeLearningUtility label pH S φ :=
  sub_nonneg.mpr (versionSpaceMass_le_one label pH _)

/-- Active learning utility is everywhere bounded above by `1`. -/
theorem activeLearningUtility_le_one {E O H : Type*} [Fintype H] (label : H → (E → O))
    (pH : PMF H) (S : Finset E) (φ : E → O) :
    activeLearningUtility label pH S φ ≤ 1 :=
  sub_le_self 1 (versionSpaceMass_nonneg label pH _)

/-- For every fixed realization `φ`, active learning utility is monotone in the queried set
`S`. -/
theorem activeLearningUtility_mono {E O H : Type*} [Fintype H] (label : H → (E → O))
    (pH : PMF H) (φ : E → O) :
    Monotone (fun S ↦ activeLearningUtility label pH S φ) := fun _ _ hST ↦
  sub_le_sub_left (versionSpaceMass_anti label pH (PartialRealization.ofRestrict_mono φ hST)) 1

/-- Specialization of `activeLearningUtility` to `H = (E → O)` and `label = id`. -/
theorem activeLearningUtility_id {E O : Type*} [Fintype E] [DecidableEq E] [Fintype O]
    (p : PMF (E → O)) (S : Finset E) (φ : E → O) :
    activeLearningUtility (id : (E → O) → (E → O)) p S φ =
      1 - probConsistent p (PartialRealization.ofRestrict S φ) := by
  rw [activeLearningUtility_def, versionSpaceMass_id]

end ActiveLearningSetup

section ActiveLearningProperties

/-! ### Minimal dependency, worst-case properties, and adaptive submodularity -/

/-- The active learning utility satisfies minimal dependency under `activeLearningPrior`. -/
theorem isMinimalDependent_activeLearningUtility {E O H : Type*} [Fintype E] [Fintype O]
    [Fintype H] (label : H → (E → O)) (pH : PMF H) :
    IsMinimalDependent (activeLearningUtility label pH) (activeLearningPrior label pH) := by
  refine isMinimalDependent_iff_eq_on_support.mpr fun S φ₁ φ₂ _ _ heq ↦ ?_
  have hrestrict : PartialRealization.ofRestrict S φ₁ = PartialRealization.ofRestrict S φ₂ := by
    refine PartialRealization.eq_of_dom_eq rfl fun x ↦ ?_
    simp only [PartialRealization.val_ofRestrict]
    exact heq x.1 x.2
  simp only [activeLearningUtility_def, hrestrict]

/-- At any positive-probability partial realization `ψ`, the conditional expected utility of
`ψ.dom` equals `1 - versionSpaceMass label pH ψ`. -/
theorem condUtility_activeLearningUtility {E O H : Type*} [Fintype E] [Fintype O] [Fintype H]
    (label : H → (E → O)) (pH : PMF H) {ψ : PartialRealization E O}
    (hψ : 0 < probConsistent (activeLearningPrior label pH) ψ) :
    condUtility (activeLearningUtility label pH) (activeLearningPrior label pH) ψ.dom ψ =
      1 - versionSpaceMass label pH ψ := by
  obtain ⟨φ, hφ, hcons⟩ := probConsistent_pos_iff.mp hψ
  rw [(isMinimalDependent_activeLearningUtility label pH).condUtility_eq hφ hcons,
    activeLearningUtility_def, ofRestrict_dom_eq_of_consistentWith hcons]

/-- Exact finite-minimum formula for the worst-case marginal utility of an unobserved item `e`
on top of a positive-probability partial realization `ψ`. -/
theorem worstCaseMarginal_activeLearningUtility_eq {E O H : Type*} [Fintype E] [Fintype O]
    [DecidableEq E] [Fintype H] (label : H → (E → O)) (pH : PMF H)
    {ψ : PartialRealization E O} (hψ : 0 < probConsistent (activeLearningPrior label pH) ψ)
    {e : E} (he : e ∉ ψ.dom) :
    worstCaseMarginal (activeLearningUtility label pH) (activeLearningPrior label pH) e ψ =
      (condOutcomes (activeLearningPrior label pH) e ψ).inf' (condOutcomes_nonempty e hψ)
        (fun o ↦ versionSpaceMass label pH ψ - versionSpaceMass label pH (ψ.extend e o)) := by
  rw [worstCaseMarginal_eq_inf' _ e hψ]
  refine Finset.inf'_congr (condOutcomes_nonempty e hψ) rfl fun o ho ↦ ?_
  have ho_pos : 0 < probConsistent (activeLearningPrior label pH) (ψ.extend e o) :=
    (mem_condOutcomes_iff_probConsistent_extend_pos he).mp ho
  rw [← PartialRealization.dom_extend ψ e o,
    condUtility_activeLearningUtility label pH ho_pos,
    condUtility_activeLearningUtility label pH hψ]
  ring

/-- The active learning utility is worst-case monotone under `activeLearningPrior`. -/
theorem isWorstCaseMonotone_activeLearningUtility {E O H : Type*} [Fintype E] [Fintype O]
    [DecidableEq E] [Fintype H] (label : H → (E → O)) (pH : PMF H) :
    IsWorstCaseMonotone (activeLearningUtility label pH) (activeLearningPrior label pH) := by
  refine isWorstCaseMonotone_iff.mpr fun ψ hψ e he ↦ ?_
  rw [worstCaseMarginal_activeLearningUtility_eq label pH hψ he, Finset.le_inf'_iff]
  intro o _
  exact sub_nonneg.mpr
    (versionSpaceMass_anti label pH (PartialRealization.le_extend_of_notMem he o))

private lemma versionSpaceMass_sub_extend {E O H : Type*} [Fintype H] (label : H → (E → O))
    (pH : PMF H) {ψ : PartialRealization E O} {e : E} (he : e ∉ ψ.dom) (o : O) :
    versionSpaceMass label pH ψ - versionSpaceMass label pH (ψ.extend e o) =
      ∑ h ∈ (by classical exact
        activeVersionSpace label ψ \ activeVersionSpace label (ψ.extend e o)),
        (pH h).toReal := by
  classical
  rw [versionSpaceMass_def, versionSpaceMass_def,
    ← Finset.sum_sdiff (activeVersionSpace_extend_subset label he o)]
  ring

/-- The active learning utility is worst-case submodular under `activeLearningPrior`. -/
theorem isWorstCaseSubmodular_activeLearningUtility {E O H : Type*} [Fintype E] [Fintype O]
    [DecidableEq E] [Fintype H] (label : H → (E → O)) (pH : PMF H) :
    IsWorstCaseSubmodular (activeLearningUtility label pH) (activeLearningPrior label pH) := by
  classical
  refine isWorstCaseSubmodular_iff.mpr fun ψ ψ' hle hψ' e he' ↦ ?_
  let p := activeLearningPrior label pH
  let f := activeLearningUtility label pH
  have he : e ∉ ψ.dom := fun hmem ↦ he' (PartialRealization.dom_mono hle hmem)
  have hψ : 0 < probConsistent p ψ := hψ'.trans_le (probConsistent_anti p hle)
  have hwc : worstCaseMarginal f p e ψ =
      (condOutcomes p e ψ).inf' (condOutcomes_nonempty e hψ)
        (fun o ↦ versionSpaceMass label pH ψ - versionSpaceMass label pH (ψ.extend e o)) :=
    worstCaseMarginal_activeLearningUtility_eq label pH hψ he
  obtain ⟨o', ho', ho'_eq⟩ := Finset.exists_mem_eq_inf' (condOutcomes_nonempty e hψ)
    (fun o ↦ versionSpaceMass label pH ψ - versionSpaceMass label pH (ψ.extend e o))
  have hwc_eq : worstCaseMarginal f p e ψ =
      versionSpaceMass label pH ψ - versionSpaceMass label pH (ψ.extend e o') :=
    hwc.trans ho'_eq
  change worstCaseMarginal f p e ψ' ≤ worstCaseMarginal f p e ψ
  rw [hwc_eq]
  by_cases ho'mem : o' ∈ condOutcomes p e ψ'
  · have hwc'_le : worstCaseMarginal f p e ψ' ≤
        versionSpaceMass label pH ψ' - versionSpaceMass label pH (ψ'.extend e o') := by
      rw [worstCaseMarginal_activeLearningUtility_eq label pH hψ' he']
      exact Finset.inf'_le _ ho'mem
    refine hwc'_le.trans ?_
    rw [versionSpaceMass_sub_extend label pH he' o', versionSpaceMass_sub_extend label pH he o']
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh ↦ ?_) fun _ _ _ ↦ ENNReal.toReal_nonneg
    rw [Finset.mem_sdiff] at hh ⊢
    refine ⟨activeVersionSpace_anti label hle hh.1, fun hmem ↦ hh.2 ?_⟩
    have hlab : label h e = o' := (mem_activeVersionSpace_extend_iff he).mp hmem |>.2
    exact (mem_activeVersionSpace_extend_iff he').mpr ⟨hh.1, hlab⟩
  · obtain ⟨o₀, ho₀⟩ := condOutcomes_nonempty (p := p) e hψ'
    have hwc'_le : worstCaseMarginal f p e ψ' ≤ versionSpaceMass label pH ψ' := by
      rw [worstCaseMarginal_activeLearningUtility_eq label pH hψ' he']
      have h1 : (condOutcomes p e ψ').inf' (condOutcomes_nonempty e hψ')
          (fun o ↦ versionSpaceMass label pH ψ' - versionSpaceMass label pH (ψ'.extend e o)) ≤
          versionSpaceMass label pH ψ' - versionSpaceMass label pH (ψ'.extend e o₀) :=
        Finset.inf'_le _ ho₀
      exact h1.trans (sub_le_self _ (versionSpaceMass_nonneg label pH _))
    refine hwc'_le.trans ?_
    rw [versionSpaceMass_def, versionSpaceMass_sub_extend label pH he o',
      ← Finset.univ_inter (activeVersionSpace label ψ'),
      ← Finset.univ_inter (activeVersionSpace label ψ \ activeVersionSpace label (ψ.extend e o')),
      ← Finset.sum_ite_mem, ← Finset.sum_ite_mem]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    by_cases h1 : h ∈ activeVersionSpace label ψ'
    · by_cases h2 : h ∈ activeVersionSpace label (ψ.extend e o')
      · have hlab : label h e = o' := (mem_activeVersionSpace_extend_iff he).mp h2 |>.2
        have hnsupp : h ∉ pH.support := fun hsupp ↦ ho'mem <|
          mem_condOutcomes_iff.mpr
            ⟨label h, mem_activeLearningPrior_support_iff.mpr ⟨h, hsupp, rfl⟩,
              mem_activeVersionSpace_iff.mp h1, hlab⟩
        simp only [h1, ↓reduceIte, (toReal_apply_eq_zero_iff pH h).mpr hnsupp]
        split_ifs <;> positivity
      · have hsdiff : h ∈ activeVersionSpace label ψ \ activeVersionSpace label (ψ.extend e o') :=
          Finset.mem_sdiff.mpr ⟨activeVersionSpace_anti label hle h1, h2⟩
        simp only [h1, hsdiff, ↓reduceIte, le_rfl]
    · simp only [h1, ↓reduceIte]
      split_ifs <;> positivity

/-- Exact formula for the conditional expected marginal gain of `activeLearningUtility` at an
unobserved item `e ∉ ψ.dom` with `0 < probConsistent (activeLearningPrior label pH) ψ`. -/
theorem condMarginal_activeLearningUtility_eq {E O H : Type*} [Fintype E] [Fintype O] [Fintype H]
    (label : H → (E → O)) (pH : PMF H) {ψ : PartialRealization E O}
    (hψ : 0 < probConsistent (activeLearningPrior label pH) ψ) {e : E} (he : e ∉ ψ.dom) :
    condMarginal (activeLearningUtility label pH) (activeLearningPrior label pH) e ψ =
      probConsistent (activeLearningPrior label pH) ψ -
        (∑ o : O, probConsistent (activeLearningPrior label pH) (ψ.extend e o) ^ 2) /
          probConsistent (activeLearningPrior label pH) ψ := by
  classical
  let p := activeLearningPrior label pH
  let f := activeLearningUtility label pH
  have hmul : probConsistent p ψ * condMarginal f p e ψ =
      probConsistent p ψ ^ 2 - ∑ o : O, probConsistent p (ψ.extend e o) ^ 2 := by
    rw [probConsistent_mul_condMarginal]
    have hdiff : ∀ φ : E → O, ψ.ConsistentWith φ →
        f (insert e ψ.dom) φ - f ψ.dom φ =
          probConsistent p ψ - probConsistent p (ψ.extend e (φ e)) := by
      intro φ hcons
      have hψ_eq : PartialRealization.ofRestrict ψ.dom φ = ψ :=
        ofRestrict_dom_eq_of_consistentWith hcons
      have hext_eq : PartialRealization.ofRestrict (insert e ψ.dom) φ = ψ.extend e (φ e) := by
        rw [← PartialRealization.extend_eq_ofRestrict ψ.dom φ e, hψ_eq]
      simp only [f, activeLearningUtility_def, hψ_eq, hext_eq, versionSpaceMass_eq_probConsistent]
      ring
    have hsplit :
        (∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal * (f (insert e ψ.dom) φ - f ψ.dom φ)
          else 0) =
          (∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal * probConsistent p ψ else 0) -
            ∑ φ : E → O,
              if ψ.ConsistentWith φ then (p φ).toReal * probConsistent p (ψ.extend e (φ e))
              else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      by_cases hcons : ψ.ConsistentWith φ
      · simp only [hcons, ↓reduceIte, hdiff φ hcons, mul_sub]
      · simp only [hcons, ↓reduceIte, sub_zero]
    have hfirst :
        (∑ φ : E → O, if ψ.ConsistentWith φ then (p φ).toReal * probConsistent p ψ else 0) =
          probConsistent p ψ ^ 2 := by
      have hite : ∀ φ : E → O,
          (if ψ.ConsistentWith φ then (p φ).toReal * probConsistent p ψ else 0) =
            (if ψ.ConsistentWith φ then (p φ).toReal else 0) * probConsistent p ψ := fun φ ↦ by
        split_ifs <;> ring
      simp_rw [hite, ← Finset.sum_mul, ← probConsistent_def, sq]
    have hsecond :
        (∑ φ : E → O,
          if ψ.ConsistentWith φ then (p φ).toReal * probConsistent p (ψ.extend e (φ e)) else 0) =
          ∑ o : O, probConsistent p (ψ.extend e o) ^ 2 := by
      have hfib : ∀ φ : E → O,
          (if ψ.ConsistentWith φ then (p φ).toReal * probConsistent p (ψ.extend e (φ e)) else 0) =
            ∑ o : O,
              if (ψ.extend e o).ConsistentWith φ then
                (p φ).toReal * probConsistent p (ψ.extend e o)
              else 0 := by
        intro φ
        simp_rw [PartialRealization.extend_consistentWith_iff he]
        by_cases hcons : ψ.ConsistentWith φ
        · simp only [hcons, true_and, ↓reduceIte]
          symm
          rw [Finset.sum_eq_single (φ e)]
          · simp
          · intro o _ ho
            simp [ho.symm]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
        · simp only [hcons, false_and, ↓reduceIte, Finset.sum_const_zero]
      simp_rw [hfib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      have hite : ∀ φ : E → O,
          (if (ψ.extend e o).ConsistentWith φ then
            (p φ).toReal * probConsistent p (ψ.extend e o) else 0) =
            (if (ψ.extend e o).ConsistentWith φ then (p φ).toReal else 0) *
              probConsistent p (ψ.extend e o) := fun φ ↦ by
        split_ifs <;> ring
      simp_rw [hite, ← Finset.sum_mul, ← probConsistent_def, sq]
    rw [hsplit, hfirst, hsecond]
  have hne : probConsistent p ψ ≠ 0 := hψ.ne'
  have hdiv : condMarginal f p e ψ =
      (probConsistent p ψ ^ 2 - ∑ o : O, probConsistent p (ψ.extend e o) ^ 2) /
        probConsistent p ψ := by
    rw [eq_div_iff hne, mul_comm, hmul]
  change condMarginal f p e ψ =
    probConsistent p ψ - (∑ o : O, probConsistent p (ψ.extend e o) ^ 2) / probConsistent p ψ
  rw [hdiv, sub_div, sq, mul_div_cancel_right₀ _ hne]

private lemma step_sum_sub_sum_sq_div {O : Type*} [Fintype O] [DecidableEq O] (a : O → ℝ) (o₀ : O)
    {t : ℝ} (ht : 0 ≤ t) (hA : 0 < ∑ o : O, a o) :
    (∑ o : O, a o) - (∑ o : O, a o ^ 2) / (∑ o : O, a o) ≤
      (∑ o : O, if o = o₀ then a o₀ + t else a o) -
        (∑ o : O, (if o = o₀ then a o₀ + t else a o) ^ 2) /
          (∑ o : O, if o = o₀ then a o₀ + t else a o) := by
  let A : ℝ := ∑ o : O, a o
  let R : ℝ := ∑ o ∈ Finset.univ.erase o₀, a o ^ 2
  have hb_sum : (∑ o : O, if o = o₀ then a o₀ + t else a o) = A + t := by
    have hsplit : ∀ o : O,
        (if o = o₀ then a o₀ + t else a o) = a o + if o = o₀ then t else 0 := fun o ↦ by
      split_ifs with h
      · subst h; rfl
      · ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp [A]
  have ha_sq : (∑ o : O, a o ^ 2) = a o₀ ^ 2 + R :=
    (Finset.add_sum_erase Finset.univ (fun o ↦ a o ^ 2) (Finset.mem_univ o₀)).symm
  have hb_sq : (∑ o : O, (if o = o₀ then a o₀ + t else a o) ^ 2) = (a o₀ + t) ^ 2 + R := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun o ↦ (if o = o₀ then a o₀ + t else a o) ^ 2) (Finset.mem_univ o₀)]
    simp only [↓reduceIte, add_right_inj]
    refine Finset.sum_congr rfl fun o ho ↦ ?_
    simp only [Finset.ne_of_mem_erase ho, ↓reduceIte]
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hAt : 0 < A + t := add_pos_of_pos_of_nonneg hA ht
  have hdiff :
      (A + t) - ((a o₀ + t) ^ 2 + R) / (A + t) - (A - (a o₀ ^ 2 + R) / A) =
        t * ((A - a o₀) ^ 2 + R) / (A * (A + t)) := by
    have hA0 : A ≠ 0 := hA.ne'
    have hAt0 : A + t ≠ 0 := hAt.ne'
    field_simp
    ring
  rw [hb_sum, ha_sq, hb_sq, ← sub_nonneg]
  change 0 ≤ (A + t) - ((a o₀ + t) ^ 2 + R) / (A + t) - (A - (a o₀ ^ 2 + R) / A)
  rw [hdiff]
  positivity

private lemma sum_sub_sum_sq_div_mono {O : Type*} [Fintype O] {a b : O → ℝ}
    (hab : ∀ o : O, a o ≤ b o) (hA : 0 < ∑ o : O, a o) :
    (∑ o : O, a o) - (∑ o : O, a o ^ 2) / (∑ o : O, a o) ≤
      (∑ o : O, b o) - (∑ o : O, b o ^ 2) / (∑ o : O, b o) := by
  classical
  let vec : Finset O → O → ℝ := fun s o ↦ if o ∈ s then b o else a o
  have h_ind : ∀ s : Finset O,
      (∑ o : O, a o) - (∑ o : O, a o ^ 2) / (∑ o : O, a o) ≤
        (∑ o : O, vec s o) - (∑ o : O, vec s o ^ 2) / (∑ o : O, vec s o) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [vec]
    | @insert o₀ s ho₀ ih =>
      have hvec_ge : ∀ o : O, a o ≤ vec s o := fun o ↦ by
        dsimp only [vec]
        split_ifs
        · exact hab o
        · exact le_rfl
      have hpos_s : 0 < ∑ o : O, vec s o :=
        hA.trans_le (Finset.sum_le_sum fun o _ ↦ hvec_ge o)
      have hstep := step_sum_sub_sum_sq_div (vec s) o₀ (sub_nonneg.mpr (hab o₀)) hpos_s
      have hrew : ∀ o : O,
          (if o = o₀ then vec s o₀ + (b o₀ - a o₀) else vec s o) = vec (insert o₀ s) o := by
        intro o
        dsimp only [vec]
        by_cases heq : o = o₀
        · subst heq
          simp only [ho₀, ↓reduceIte, Finset.mem_insert, true_or]
          ring
        · simp only [heq, ↓reduceIte, Finset.mem_insert, false_or]
      simp_rw [hrew] at hstep
      exact ih.trans hstep
  have huniv : vec Finset.univ = b := by
    ext o
    simp [vec]
  simpa only [huniv] using h_ind Finset.univ

private lemma probConsistent_extend_anti {E O : Type*} [Fintype E] [Fintype O]
    (p : PMF (E → O)) {ψ ψ' : PartialRealization E O} (hle : ψ ≤ ψ') {e : E}
    (he' : e ∉ ψ'.dom) (o : O) :
    probConsistent p (ψ'.extend e o) ≤ probConsistent p (ψ.extend e o) := by
  classical
  have he : e ∉ ψ.dom := fun hmem ↦ he' (PartialRealization.dom_mono hle hmem)
  rw [probConsistent_def, probConsistent_def]
  refine Finset.sum_le_sum fun φ _ ↦ ?_
  by_cases hcons' : (ψ'.extend e o).ConsistentWith φ
  · have hpair := (PartialRealization.extend_consistentWith_iff he').mp hcons'
    have hcons : (ψ.extend e o).ConsistentWith φ :=
      (PartialRealization.extend_consistentWith_iff he).mpr ⟨hpair.1.of_le hle, hpair.2⟩
    simp only [hcons', hcons, ↓reduceIte, le_rfl]
  · simp only [hcons', ↓reduceIte]
    split_ifs <;> positivity

/-- The active learning utility is Golovin–Krause adaptive submodular under
`activeLearningPrior`. -/
theorem isAdaptiveSubmodular_activeLearningUtility {E O H : Type*} [Fintype E] [Fintype O]
    [Fintype H] (label : H → (E → O)) (pH : PMF H) :
    IsAdaptiveSubmodular (activeLearningUtility label pH) (activeLearningPrior label pH) := by
  refine isAdaptiveSubmodular_iff.mpr fun ψ ψ' hle hψ' e he' ↦ ?_
  let p := activeLearningPrior label pH
  have he : e ∉ ψ.dom := fun hmem ↦ he' (PartialRealization.dom_mono hle hmem)
  have hψ : 0 < probConsistent p ψ := hψ'.trans_le (probConsistent_anti p hle)
  change condMarginal (activeLearningUtility label pH) p e ψ' ≤
    condMarginal (activeLearningUtility label pH) p e ψ
  rw [condMarginal_activeLearningUtility_eq label pH hψ' he',
    condMarginal_activeLearningUtility_eq label pH hψ he,
    ← sum_probConsistent_extend p he', ← sum_probConsistent_extend p he]
  refine sum_sub_sum_sq_div_mono (fun o ↦ probConsistent_extend_anti p hle he' o) ?_
  rwa [sum_probConsistent_extend p he']

/-- Combined structural theorem: pool-based active learning utility is simultaneously worst-case
monotone, worst-case submodular, adaptive submodular, and minimal dependent under
`activeLearningPrior`. -/
theorem activeLearningUtility_robust_conditions {E O H : Type*} [Fintype E] [Fintype O]
    [DecidableEq E] [Fintype H] (label : H → (E → O)) (pH : PMF H) :
    IsWorstCaseMonotone (activeLearningUtility label pH) (activeLearningPrior label pH) ∧
      IsWorstCaseSubmodular (activeLearningUtility label pH) (activeLearningPrior label pH) ∧
      IsAdaptiveSubmodular (activeLearningUtility label pH) (activeLearningPrior label pH) ∧
      IsMinimalDependent (activeLearningUtility label pH) (activeLearningPrior label pH) :=
  ⟨isWorstCaseMonotone_activeLearningUtility label pH,
    isWorstCaseSubmodular_activeLearningUtility label pH,
    isAdaptiveSubmodular_activeLearningUtility label pH,
    isMinimalDependent_activeLearningUtility label pH⟩

/-- Direct specialization of `activeLearningUtility_robust_conditions` when hypotheses are full
realizations `H = (E → O)` with `label = id`. -/
theorem activeLearningUtility_id_robust_conditions {E O : Type*} [Fintype E] [Fintype O]
    [DecidableEq E] (p : PMF (E → O)) :
    IsWorstCaseMonotone (activeLearningUtility (id : (E → O) → (E → O)) p) p ∧
      IsWorstCaseSubmodular (activeLearningUtility (id : (E → O) → (E → O)) p) p ∧
      IsAdaptiveSubmodular (activeLearningUtility (id : (E → O) → (E → O)) p) p ∧
      IsMinimalDependent (activeLearningUtility (id : (E → O) → (E → O)) p) p := by
  have h := activeLearningUtility_robust_conditions (id : (E → O) → (E → O)) p
  rwa [activeLearningPrior_id] at h

end ActiveLearningProperties

section ConcreteWitness

/-! ### Non-degenerate concrete three-hypothesis instance on `Fin 2 → Bool` -/

private def sampleLabel : Fin 3 → (Fin 2 → Bool)
  | 0 => fun i ↦ decide (i = 0)
  | 1 => fun i ↦ decide (i = 1)
  | 2 => fun _ ↦ false

private lemma sampleLabel_injective : Function.Injective sampleLabel := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exact False.elim (by simpa [sampleLabel] using congrFun hab 0)
  · exact False.elim (by simpa [sampleLabel] using congrFun hab 0)
  · exact False.elim (by simpa [sampleLabel] using congrFun hab 0)
  · rfl
  · exact False.elim (by simpa [sampleLabel] using congrFun hab 1)
  · exact False.elim (by simpa [sampleLabel] using congrFun hab 0)
  · exact False.elim (by simpa [sampleLabel] using congrFun hab 1)
  · rfl

private noncomputable def uniformFinThreePMF : PMF (Fin 3) :=
  PMF.ofFintype (fun _ ↦ ((3⁻¹ : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fin.sum_univ_three]
    norm_cast
    norm_num)

private lemma versionSpaceMass_sample_bot_extend (e : Fin 2) (o : Bool) :
    versionSpaceMass sampleLabel uniformFinThreePMF
        ((⊥ : PartialRealization (Fin 2) Bool).extend e o) =
      if o then 1 / 3 else 2 / 3 := by
  have he : e ∉ (⊥ : PartialRealization (Fin 2) Bool).dom := by
    rw [PartialRealization.dom_bot]
    exact Finset.notMem_empty e
  rw [versionSpaceMass_def, ← Finset.univ_inter (activeVersionSpace sampleLabel _),
    ← Finset.sum_ite_mem, Fin.sum_univ_three]
  simp only [mem_activeVersionSpace_extend_iff he, activeVersionSpace_bot, Finset.mem_univ,
    true_and]
  fin_cases e <;> cases o <;> simp [sampleLabel, uniformFinThreePMF] <;> norm_num

/-- Non-degenerate three-hypothesis active learning instance on `Fin 2 → Bool` satisfying all
four robust structural conditions with strictly positive worst-case and conditional expected
marginals for every item at `⊥`. -/
theorem exists_activeLearning_finTwo_bool_pos_marginals :
    ∃ (label : Fin 3 → (Fin 2 → Bool)) (pH : PMF (Fin 3)),
      Function.Injective label ∧
      (∀ h, 0 < (pH h).toReal) ∧
      IsWorstCaseMonotone (activeLearningUtility label pH) (activeLearningPrior label pH) ∧
      IsWorstCaseSubmodular (activeLearningUtility label pH) (activeLearningPrior label pH) ∧
      IsAdaptiveSubmodular (activeLearningUtility label pH) (activeLearningPrior label pH) ∧
      IsMinimalDependent (activeLearningUtility label pH) (activeLearningPrior label pH) ∧
      (∀ e : Fin 2,
        0 < worstCaseMarginal (activeLearningUtility label pH)
            (activeLearningPrior label pH) e ⊥ ∧
        0 < condMarginal (activeLearningUtility label pH) (activeLearningPrior label pH) e ⊥ ∧
        worstCaseMarginal (activeLearningUtility label pH) (activeLearningPrior label pH) e ⊥ =
          1 / 3 ∧
        condMarginal (activeLearningUtility label pH) (activeLearningPrior label pH) e ⊥ =
          4 / 9) := by
  refine ⟨sampleLabel, uniformFinThreePMF, sampleLabel_injective, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    simp [uniformFinThreePMF]
  · exact isWorstCaseMonotone_activeLearningUtility sampleLabel uniformFinThreePMF
  · exact isWorstCaseSubmodular_activeLearningUtility sampleLabel uniformFinThreePMF
  · exact isAdaptiveSubmodular_activeLearningUtility sampleLabel uniformFinThreePMF
  · exact isMinimalDependent_activeLearningUtility sampleLabel uniformFinThreePMF
  · intro e
    let p := activeLearningPrior sampleLabel uniformFinThreePMF
    have hbot : 0 < probConsistent p (⊥ : PartialRealization (Fin 2) Bool) := by
      rw [probConsistent_bot]
      exact zero_lt_one
    have he_bot : e ∉ (⊥ : PartialRealization (Fin 2) Bool).dom := by
      rw [PartialRealization.dom_bot]
      exact Finset.notMem_empty e
    have hmem : true ∈ condOutcomes p e ⊥ ∧ false ∈ condOutcomes p e ⊥ := by
      have hsup0 : sampleLabel 0 ∈ p.support :=
        mem_activeLearningPrior_support_iff.mpr ⟨0, by simp [uniformFinThreePMF], rfl⟩
      have hsup1 : sampleLabel 1 ∈ p.support :=
        mem_activeLearningPrior_support_iff.mpr ⟨1, by simp [uniformFinThreePMF], rfl⟩
      fin_cases e
      · exact ⟨mem_condOutcomes_iff.mpr ⟨_, hsup0, PartialRealization.bot_consistentWith _, rfl⟩,
          mem_condOutcomes_iff.mpr ⟨_, hsup1, PartialRealization.bot_consistentWith _, rfl⟩⟩
      · exact ⟨mem_condOutcomes_iff.mpr ⟨_, hsup1, PartialRealization.bot_consistentWith _, rfl⟩,
          mem_condOutcomes_iff.mpr ⟨_, hsup0, PartialRealization.bot_consistentWith _, rfl⟩⟩
    have huniv : condOutcomes p e ⊥ = Finset.univ := by
      ext o
      cases o <;> simp [hmem.1, hmem.2]
    have hwc : worstCaseMarginal (activeLearningUtility sampleLabel uniformFinThreePMF) p e ⊥ =
        1 / 3 := by
      rw [worstCaseMarginal_activeLearningUtility_eq sampleLabel uniformFinThreePMF hbot he_bot]
      rw [Finset.inf'_congr (condOutcomes_nonempty e hbot) huniv (fun _ _ ↦ rfl)]
      refine le_antisymm ?_ ?_
      · refine (Finset.inf'_le (fun o ↦ versionSpaceMass sampleLabel uniformFinThreePMF ⊥ -
          versionSpaceMass sampleLabel uniformFinThreePMF
            ((⊥ : PartialRealization (Fin 2) Bool).extend e o))
          (Finset.mem_univ false)).trans ?_
        rw [versionSpaceMass_bot, versionSpaceMass_sample_bot_extend]
        norm_num
      · rw [Finset.le_inf'_iff]
        intro o _
        rw [versionSpaceMass_bot, versionSpaceMass_sample_bot_extend]
        cases o <;> norm_num
    have havg : condMarginal (activeLearningUtility sampleLabel uniformFinThreePMF) p e ⊥ =
        4 / 9 := by
      rw [condMarginal_activeLearningUtility_eq sampleLabel uniformFinThreePMF hbot he_bot]
      simp_rw [← versionSpaceMass_eq_probConsistent]
      rw [versionSpaceMass_bot, Fintype.sum_bool,
        versionSpaceMass_sample_bot_extend e true,
        versionSpaceMass_sample_bot_extend e false]
      norm_num
    exact ⟨by linarith, by linarith, hwc, havg⟩

end ConcreteWitness

end Papers.arxiv_2107_11333
