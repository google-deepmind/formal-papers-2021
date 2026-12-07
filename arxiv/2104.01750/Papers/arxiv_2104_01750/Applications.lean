module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, Jing Yuan, "Optimal Sampling
   Gaps for Adaptive Submodular Maximization", arXiv:2104.01750 (v5),
   https://arxiv.org/abs/2104.01750. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2104_01750.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Policy-Adaptive Submodularity, Pool-Based Active Learning, and Independent Items

This module formalizes Section 5 (up to Application 2) and the Appendix proof of Lemma `lem:2` of
Tang and Yuan (`arXiv:2104.01750v5`):

1. **Lemma `lem:2`**: Policy-adaptive submodularity implies both adaptive submodularity
   (`IsPolicyAdaptiveSubmodular.isAdaptiveSubmodular`) and policywise submodularity with respect to
   every hereditary independence family (`IsPolicyAdaptiveSubmodular.isPolicywiseSubmodular`),
   packaged in `lem2_policyAdaptive_imp_adaptive_and_policywise`.
2. **Application 1 — Pool-Based Active Learning**: Bayesian version-space setup
   (`activeLearningPrior`, `versionSpace`, `versionSpaceMass`, `activeLearningUtility`), a
   self-contained proof of Fujii–Kashima (2016) Proposition A.1
   (`activeLearningUtility_isPolicyAdaptiveSubmodular`), and Proposition 1
   (`prop1_activeLearning_isPolicywiseSubmodular`).
3. **Application 2 — Independent Item States**: Product priors (`productPrior`, `IsProductPrior`)
   with equivalence to Mathlib's `ProbabilityTheory.iIndepFun` on coordinate projections
   (`isProductPrior_iff_iIndepFun`), a self-contained structural-induction proof of Fujii–Kashima
   (2016) Proposition A.5 (`IsAdaptiveSubmodular.isPolicyAdaptiveSubmodular_of_isProductPrior`), and
   Proposition 2 (`prop2_independent_adaptiveSubmodular_isPolicywiseSubmodular`,
   `prop2_iIndepFun_adaptiveSubmodular_isPolicywiseSubmodular`).

## Main declarations

* `Papers.arxiv_2104_01750.IsPolicyAdaptiveSubmodular.isAdaptiveSubmodular`
* `Papers.arxiv_2104_01750.IsPolicyAdaptiveSubmodular.isPolicywiseSubmodular`
* `Papers.arxiv_2104_01750.lem2_policyAdaptive_imp_adaptive_and_policywise`
* `Papers.arxiv_2104_01750.activeLearningPrior`, `Papers.arxiv_2104_01750.versionSpace`,
  `Papers.arxiv_2104_01750.versionSpaceMass`,
  `Papers.arxiv_2104_01750.versionSpaceMass_eq_probConsistent`,
  `Papers.arxiv_2104_01750.activeLearningUtility`
* `Papers.arxiv_2104_01750.activeLearningUtility_isPolicyAdaptiveSubmodular`,
  `Papers.arxiv_2104_01750.activeLearningUtility_isAdaptiveSubmodular`,
  `Papers.arxiv_2104_01750.prop1_activeLearning_isPolicywiseSubmodular`
* `Papers.arxiv_2104_01750.productPrior`, `Papers.arxiv_2104_01750.IsProductPrior`,
  `Papers.arxiv_2104_01750.isProductPrior_iff_forall_eq_prod_marginal`,
  `Papers.arxiv_2104_01750.isProductPrior_iff_iIndepFun`
* `Papers.arxiv_2104_01750.IsAdaptiveSubmodular.isPolicyAdaptiveSubmodular_of_isProductPrior`,
  `Papers.arxiv_2104_01750.prop2_independent_adaptiveSubmodular_isPolicywiseSubmodular`,
  `Papers.arxiv_2104_01750.prop2_iIndepFun_adaptiveSubmodular_isPolicywiseSubmodular`

## Source correspondence

* `online-nonmonotone.tex` (`arXiv:2104.01750v5`):
  * Section 5 and Appendix
    (`\subsection{Proof of Lemma \ref{lem:2}}`):
    `IsPolicyAdaptiveSubmodular.isAdaptiveSubmodular`,
    `IsPolicyAdaptiveSubmodular.isPolicywiseSubmodular`,
    `lem2_policyAdaptive_imp_adaptive_and_policywise`.
  * Section 5, Application 1 (`\label{eq:10}`, Proposition 1): `activeLearningPrior`,
    `versionSpace`, `versionSpaceMass`, `versionSpaceMass_eq_probConsistent`,
    `activeLearningUtility`, `activeLearningUtility_isPolicyAdaptiveSubmodular`,
    `activeLearningUtility_isAdaptiveSubmodular`, `prop1_activeLearning_isPolicywiseSubmodular`.
  * Section 5, Application 2 (Proposition 2): `productPrior`, `IsProductPrior`,
    `isProductPrior_iff_iIndepFun`,
    `IsAdaptiveSubmodular.isPolicyAdaptiveSubmodular_of_isProductPrior`,
    `prop2_independent_adaptiveSubmodular_isPolicywiseSubmodular`,
    `prop2_iIndepFun_adaptiveSubmodular_isPolicywiseSubmodular`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open scoped BigOperators NNReal ENNReal
open AdaptiveSubmodular

namespace Papers.arxiv_2104_01750

private lemma toReal_eq_zero_iff_notMem_support {α : Type*} (p : PMF α) (a : α) :
    (p a).toReal = 0 ↔ a ∉ p.support := by
  rw [ENNReal.toReal_eq_zero_iff, or_iff_left (p.apply_ne_top a), PMF.mem_support_iff, not_not]

/-! ### Policy-adaptive submodularity implies adaptive and policywise submodularity -/

section LemmaTwo

/-- Policy-adaptive submodularity implies adaptive submodularity by testing against singleton
deterministic policies. -/
theorem IsPolicyAdaptiveSubmodular.isAdaptiveSubmodular
    {V O : Type*} [Fintype V] [Fintype O]
    {f : Finset V → (V → O) → ℝ} {p : PMF (V → O)}
    (hf : IsPolicyAdaptiveSubmodular f p) :
    IsAdaptiveSubmodular f p := by
  intro ψa ψb hle hψb e he
  rw [← condPolicyMarginal_singleton f p e ψb, ← condPolicyMarginal_singleton f p e ψa]
  refine hf hle hψb ?_
  intro d hd φ _
  have hsing : (AdaptivePolicy.singleton e : AdaptivePolicy V O) =
      AdaptivePolicy.ofDet (DetPolicy.singleton e) := rfl
  rw [hsing, AdaptivePolicy.law_ofDet, PMF.support_pure, Set.mem_singleton_iff] at hd
  subst hd
  rw [DetPolicy.selectedSet_singleton, Finset.disjoint_singleton_left]
  exact he

/-- Policy-adaptive submodularity implies policywise submodularity with respect to every
hereditary independence family `(V, ℐ)`. -/
theorem IsPolicyAdaptiveSubmodular.isPolicywiseSubmodular
    {V O : Type*} [Fintype V] [Fintype O] [DecidableEq V]
    {f : Finset V → (V → O) → ℝ} {p : PMF (V → O)}
    (hf : IsPolicyAdaptiveSubmodular f p) {ℐ : Set (Finset V)} (hℐ : IsHereditaryFamily ℐ) :
    IsPolicywiseSubmodular f p ℐ := by
  intro ψa ψb hle hdom hψb R hdisj
  let ℱ' : Set (Finset V) := restrictIndep ℐ R ψb.dom
  have hℱ' : IsHereditaryFamily ℱ' := restrictIndep_isHereditaryFamily hℐ hdom
  have hempty : ∅ ∈ ℱ' := hℱ'.empty_mem
  let πb : AdaptivePolicy V O := optCondPolicy ℱ' f p ψb
  have hfeas : πb.IsFeasiblePolicy ℱ' p := optCondPolicy_isFeasible hempty f p ψb
  have hstep : condPolicyMarginal f p πb ψb ≤ condPolicyMarginal f p πb ψa := by
    refine hf hle hψb fun d hd φ hφ ↦ ?_
    have hmem : d.selectedSet φ ∈ ℱ' := hfeas d hd φ hφ
    exact Finset.disjoint_of_subset_left (mem_restrictIndep_iff.mp hmem).2 hdisj
  exact hstep.trans (condPolicyMarginal_le_optCondPolicy hempty f p ψa hfeas)

/-- Policy-adaptive submodularity implies both adaptive submodularity and policywise submodularity
over every hereditary independence family `(V, ℐ)`. -/
theorem lem2_policyAdaptive_imp_adaptive_and_policywise
    {V O : Type*} [Fintype V] [Fintype O] [DecidableEq V]
    {f : Finset V → (V → O) → ℝ} {p : PMF (V → O)}
    (hf : IsPolicyAdaptiveSubmodular f p) :
    IsAdaptiveSubmodular f p ∧
      ∀ ℐ : Set (Finset V), IsHereditaryFamily ℐ → IsPolicywiseSubmodular f p ℐ :=
  ⟨hf.isAdaptiveSubmodular, fun _ hℐ ↦ hf.isPolicywiseSubmodular hℐ⟩

end LemmaTwo

/-! ### Application 1: Pool-based active learning -/

section ActiveLearning

/-- Induced prior distribution over full realizations `V → O` from a hypothesis prior `pH` on `H`
and a realization assignment `labelOf : H → (V → O)`. -/
noncomputable def activeLearningPrior {H V O : Type*} (pH : PMF H) (labelOf : H → (V → O)) :
    PMF (V → O) :=
  pH.map labelOf

/-- Definitional equality for `activeLearningPrior`. -/
theorem activeLearningPrior_def {H V O : Type*} (pH : PMF H) (labelOf : H → (V → O)) :
    activeLearningPrior pH labelOf = pH.map labelOf := by
  unfold activeLearningPrior
  rfl

/-- Real probability mass assigned to realization `φ` by `activeLearningPrior pH labelOf`. -/
@[simp]
theorem activeLearningPrior_apply_toReal {H V O : Type*} [Fintype H] [DecidableEq (V → O)]
    (pH : PMF H) (labelOf : H → (V → O)) (φ : V → O) :
    (activeLearningPrior pH labelOf φ).toReal =
      ∑ h : H, if labelOf h = φ then (pH h).toReal else 0 := by
  rw [activeLearningPrior_def, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun h _ ↦ by
      split_ifs
      · exact pH.apply_ne_top h
      · exact ENNReal.zero_ne_top]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  by_cases heq : labelOf h = φ
  · simp only [heq, ↓reduceIte]
  · simp only [heq, Ne.symm heq, ↓reduceIte, ENNReal.toReal_zero]

/-- The version space `\mathcal{H}(\psi)` of hypotheses `h : H` consistent with partial
realization `ψ`. -/
def versionSpace {H V O : Type*} (labelOf : H → (V → O)) (ψ : PartialRealization V O) : Set H :=
  {h : H | ψ.ConsistentWith (labelOf h)}

/-- Definitional equality for `versionSpace`. -/
theorem versionSpace_def {H V O : Type*} (labelOf : H → (V → O)) (ψ : PartialRealization V O) :
    versionSpace labelOf ψ = {h : H | ψ.ConsistentWith (labelOf h)} := by
  unfold versionSpace
  rfl

/-- Membership characterization for `versionSpace`. -/
@[simp, grind =]
theorem mem_versionSpace_iff {H V O : Type*} {labelOf : H → (V → O)}
    {ψ : PartialRealization V O} {h : H} :
    h ∈ versionSpace labelOf ψ ↔ ψ.ConsistentWith (labelOf h) := by
  rw [versionSpace_def, Set.mem_ofPred_eq]

/-- Total prior mass `p_H(\mathcal{H}(\psi))` of hypotheses consistent with `ψ`. -/
noncomputable def versionSpaceMass {H V O : Type*} [Fintype H]
    (pH : PMF H) (labelOf : H → (V → O)) (ψ : PartialRealization V O) : ℝ :=
  ∑ h : H, if ψ.ConsistentWith (labelOf h) then (pH h).toReal else 0

/-- Definitional formula for `versionSpaceMass`. -/
theorem versionSpaceMass_def {H V O : Type*} [Fintype H]
    (pH : PMF H) (labelOf : H → (V → O)) (ψ : PartialRealization V O) :
    versionSpaceMass pH labelOf ψ =
      ∑ h : H, if ψ.ConsistentWith (labelOf h) then (pH h).toReal else 0 := by
  unfold versionSpaceMass
  rfl

/-- Version-space mass under `(pH, labelOf)` equals `probConsistent` under the induced prior
`activeLearningPrior pH labelOf`. -/
theorem versionSpaceMass_eq_probConsistent {H V O : Type*} [Fintype H] [Fintype V] [Fintype O]
    (pH : PMF H) (labelOf : H → (V → O)) (ψ : PartialRealization V O) :
    versionSpaceMass pH labelOf ψ = probConsistent (activeLearningPrior pH labelOf) ψ := by
  classical
  rw [versionSpaceMass_def, probConsistent_def]
  simp_rw [activeLearningPrior_apply_toReal]
  have hswap : (∑ φ : V → O, if ψ.ConsistentWith φ then
      ∑ h : H, if labelOf h = φ then (pH h).toReal else 0 else 0) =
      ∑ φ : V → O, ∑ h : H,
        if labelOf h = φ then (if ψ.ConsistentWith φ then (pH h).toReal else 0) else 0 := by
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    by_cases hψ : ψ.ConsistentWith φ
    · simp only [hψ, ↓reduceIte]
    · simp only [hψ, ↓reduceIte, ite_self, Finset.sum_const_zero]
  rw [hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hinner : ∀ φ : V → O,
      (if labelOf h = φ then (if ψ.ConsistentWith φ then (pH h).toReal else 0) else 0) =
        if φ = labelOf h then (if ψ.ConsistentWith (labelOf h) then (pH h).toReal else 0)
        else 0 := fun φ ↦ by
    by_cases heq : φ = labelOf h
    · subst heq; simp
    · simp only [heq, Ne.symm heq, ↓reduceIte]
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Version-space mass is nonnegative. -/
theorem versionSpaceMass_nonneg {H V O : Type*} [Fintype H]
    (pH : PMF H) (labelOf : H → (V → O)) (ψ : PartialRealization V O) :
    0 ≤ versionSpaceMass pH labelOf ψ := by
  rw [versionSpaceMass_def]
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- Version-space mass is at most `1`. -/
theorem versionSpaceMass_le_one {H V O : Type*} [Fintype H]
    (pH : PMF H) (labelOf : H → (V → O)) (ψ : PartialRealization V O) :
    versionSpaceMass pH labelOf ψ ≤ 1 := by
  rw [versionSpaceMass_def, ← PMF.sum_toReal_eq_one pH]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

/-- At the empty partial realization `⊥`, `versionSpaceMass` equals `1`. -/
@[simp]
theorem versionSpaceMass_bot {H V O : Type*} [Fintype H]
    (pH : PMF H) (labelOf : H → (V → O)) :
    versionSpaceMass pH labelOf ⊥ = 1 := by
  rw [versionSpaceMass_def]
  simp only [PartialRealization.bot_consistentWith, ↓reduceIte, PMF.sum_toReal_eq_one]

/-- Generalized binary search utility `f(S, φ) = 1 - p_H(\mathcal{H}(φ(S)))` for Bayesian
pool-based active learning. -/
noncomputable def activeLearningUtility {H V O : Type*} [Fintype H]
    (pH : PMF H) (labelOf : H → (V → O)) (S : Finset V) (φ : V → O) : ℝ :=
  1 - versionSpaceMass pH labelOf (PartialRealization.ofRestrict S φ)

/-- Definitional formula for `activeLearningUtility`. -/
theorem activeLearningUtility_def {H V O : Type*} [Fintype H]
    (pH : PMF H) (labelOf : H → (V → O)) (S : Finset V) (φ : V → O) :
    activeLearningUtility pH labelOf S φ =
      1 - versionSpaceMass pH labelOf (PartialRealization.ofRestrict S φ) := by
  unfold activeLearningUtility
  rfl

/-- Expression for `activeLearningUtility` in terms of `probConsistent` under
`activeLearningPrior`. -/
theorem activeLearningUtility_eq {H V O : Type*} [Fintype H] [Fintype V] [Fintype O]
    (pH : PMF H) (labelOf : H → (V → O)) (S : Finset V) (φ : V → O) :
    activeLearningUtility pH labelOf S φ =
      1 - probConsistent (activeLearningPrior pH labelOf)
        (PartialRealization.ofRestrict S φ) := by
  rw [activeLearningUtility_def, versionSpaceMass_eq_probConsistent]

/-- At the empty subset `∅`, `activeLearningUtility` vanishes identically. -/
@[simp]
theorem activeLearningUtility_empty {H V O : Type*} [Fintype H]
    (pH : PMF H) (labelOf : H → (V → O)) (φ : V → O) :
    activeLearningUtility pH labelOf ∅ φ = 0 := by
  rw [activeLearningUtility_def, PartialRealization.ofRestrict_empty, versionSpaceMass_bot,
    sub_self]

/-- `activeLearningUtility` is always nonnegative. -/
theorem activeLearningUtility_nonneg {H V O : Type*} [Fintype H]
    (pH : PMF H) (labelOf : H → (V → O)) (S : Finset V) (φ : V → O) :
    0 ≤ activeLearningUtility pH labelOf S φ :=
  sub_nonneg.mpr (versionSpaceMass_le_one pH labelOf _)

/-- `activeLearningUtility` is always at most `1`. -/
theorem activeLearningUtility_le_one {H V O : Type*} [Fintype H]
    (pH : PMF H) (labelOf : H → (V → O)) (S : Finset V) (φ : V → O) :
    activeLearningUtility pH labelOf S φ ≤ 1 :=
  sub_le_self 1 (versionSpaceMass_nonneg pH labelOf _)

/-- `activeLearningUtility` is monotone in the queried subset `S` for every realization `φ`. -/
theorem activeLearningUtility_mono {H V O : Type*} [Fintype H]
    (pH : PMF H) (labelOf : H → (V → O)) (φ : V → O) :
    Monotone (fun S ↦ activeLearningUtility pH labelOf S φ) := by
  intro S₁ S₂ hsub
  dsimp only
  rw [activeLearningUtility_def, activeLearningUtility_def]
  refine sub_le_sub_left ?_ 1
  rw [versionSpaceMass_def, versionSpaceMass_def]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  by_cases hc₂ : (PartialRealization.ofRestrict S₂ φ).ConsistentWith (labelOf h)
  · have hc₁ : (PartialRealization.ofRestrict S₁ φ).ConsistentWith (labelOf h) :=
      hc₂.of_le (PartialRealization.ofRestrict_mono φ hsub)
    simp only [hc₁, hc₂, ↓reduceIte, le_rfl]
  · simp only [hc₂, ↓reduceIte]
    split_ifs <;> positivity

private lemma ofRestrict_dom_eq_of_consistentWith {V O : Type*}
    {ψ : PartialRealization V O} {φ : V → O} (hψ : ψ.ConsistentWith φ) :
    PartialRealization.ofRestrict ψ.dom φ = ψ :=
  PartialRealization.eq_of_dom_eq (PartialRealization.dom_ofRestrict ψ.dom φ)
    fun x ↦ (PartialRealization.val_ofRestrict ψ.dom φ x).trans (hψ x).symm

private lemma ofRestrict_union_selectedSet_consistentWith_iff {V O : Type*} [DecidableEq V]
    {ψ : PartialRealization V O} {d : DetPolicy V O} {φ φ' : V → O}
    (hψ : ψ.ConsistentWith φ) :
    (PartialRealization.ofRestrict (ψ.dom ∪ d.selectedSet φ) φ).ConsistentWith φ' ↔
      ψ.ConsistentWith φ' ∧ d.finalObs φ' = d.finalObs φ := by
  constructor
  · intro hc
    rw [PartialRealization.ofRestrict_consistentWith_iff] at hc
    have hψ' : ψ.ConsistentWith φ' := by
      rw [PartialRealization.consistentWith_iff_forall_mem]
      intro e he
      exact (hψ ⟨e, he⟩).trans (hc e (Finset.mem_union_left _ he))
    have hfin : (d.finalObs φ).ConsistentWith φ' := by
      rw [PartialRealization.consistentWith_iff_forall_mem]
      intro e he
      have he_sel : e ∈ d.selectedSet φ := by
        rwa [← DetPolicy.dom_finalObs d φ]
      have hself : (d.finalObs φ).val ⟨e, he⟩ = φ e :=
        d.finalObs_consistentWith_self φ ⟨e, he⟩
      exact hself.trans (hc e (Finset.mem_union_right _ he_sel))
    exact ⟨hψ', (d.finalObs_eq_iff_consistentWith.mpr hfin).symm⟩
  · rintro ⟨hψ', hfin⟩
    rw [PartialRealization.ofRestrict_consistentWith_iff]
    intro e he
    rcases Finset.mem_union.mp he with heψ | hed
    · exact (hψ ⟨e, heψ⟩).symm.trans (hψ' ⟨e, heψ⟩)
    · have hcons : (d.finalObs φ).ConsistentWith φ' :=
        d.finalObs_eq_iff_consistentWith.mp hfin.symm
      have he_dom : e ∈ (d.finalObs φ).dom := by
        rwa [DetPolicy.dom_finalObs]
      exact (d.finalObs_consistentWith_self φ ⟨e, he_dom⟩).symm.trans (hcons ⟨e, he_dom⟩)

private noncomputable def classMass {V O : Type*} [Fintype V] [Fintype O] [DecidableEq V]
    (p : PMF (V → O)) (ψ : PartialRealization V O) (d : DetPolicy V O)
    (θ : PartialRealization V O) : ℝ :=
  ∑ φ : V → O,
    @ite ℝ (ψ.ConsistentWith φ ∧ d.finalObs φ = θ)
      (Classical.propDecidable _) (p φ).toReal 0

private lemma classMass_def {V O : Type*} [Fintype V] [Fintype O] [DecidableEq V]
    (p : PMF (V → O)) (ψ : PartialRealization V O) (d : DetPolicy V O)
    (θ : PartialRealization V O) :
    classMass p ψ d θ =
      ∑ φ : V → O,
        @ite ℝ (ψ.ConsistentWith φ ∧ d.finalObs φ = θ)
          (Classical.propDecidable _) (p φ).toReal 0 := rfl

private lemma classMass_nonneg {V O : Type*} [Fintype V] [Fintype O] [DecidableEq V]
    (p : PMF (V → O)) (ψ : PartialRealization V O) (d : DetPolicy V O)
    (θ : PartialRealization V O) :
    0 ≤ classMass p ψ d θ := by
  classical
  rw [classMass_def]
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

private lemma sum_classMass_eq_probConsistent {V O : Type*} [Fintype V] [Fintype O] [DecidableEq V]
    (p : PMF (V → O)) (ψ : PartialRealization V O) (d : DetPolicy V O) :
    ∑ θ : PartialRealization V O, classMass p ψ d θ = probConsistent p ψ := by
  classical
  simp_rw [classMass_def]
  rw [Finset.sum_comm, probConsistent_def]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  by_cases hψ : ψ.ConsistentWith φ
  · simp only [hψ, true_and]
    have hterm : ∀ θ : PartialRealization V O,
        (if d.finalObs φ = θ then (p φ).toReal else 0) =
          if θ = d.finalObs φ then (p φ).toReal else 0 := fun θ ↦ by
      by_cases h : θ = d.finalObs φ
      · subst h; simp
      · simp only [h, Ne.symm h, ↓reduceIte]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp
  · simp only [hψ, false_and, ↓reduceIte, Finset.sum_const_zero]

private lemma condPolicyMarginal_probReduction_ofDet {V O : Type*} [Fintype V] [Fintype O]
    [DecidableEq V]
    (p : PMF (V → O)) (d : DetPolicy V O) {ψ : PartialRealization V O}
    (hψ : 0 < probConsistent p ψ) :
    condPolicyMarginal (fun S φ ↦ 1 - probConsistent p (PartialRealization.ofRestrict S φ))
        p (AdaptivePolicy.ofDet d) ψ =
      probConsistent p ψ -
        (∑ θ : PartialRealization V O, classMass p ψ d θ ^ 2) / probConsistent p ψ := by
  classical
  rw [condPolicyMarginal_ofDet]
  have hnum : (∑ φ : V → O, if ψ.ConsistentWith φ then (p φ).toReal *
      ((1 - probConsistent p (PartialRealization.ofRestrict (ψ.dom ∪ d.selectedSet φ) φ)) -
        (1 - probConsistent p (PartialRealization.ofRestrict ψ.dom φ))) else 0) =
      probConsistent p ψ * probConsistent p ψ -
        ∑ θ : PartialRealization V O, classMass p ψ d θ ^ 2 := by
    have hterm : ∀ φ : V → O,
        (if ψ.ConsistentWith φ then (p φ).toReal *
          ((1 - probConsistent p (PartialRealization.ofRestrict (ψ.dom ∪ d.selectedSet φ) φ)) -
            (1 - probConsistent p (PartialRealization.ofRestrict ψ.dom φ))) else 0) =
        (if ψ.ConsistentWith φ then (p φ).toReal * probConsistent p ψ else 0) -
          (if ψ.ConsistentWith φ then
            (p φ).toReal * classMass p ψ d (d.finalObs φ) else 0) := by
      intro φ
      by_cases hc : ψ.ConsistentWith φ
      · have hdom : PartialRealization.ofRestrict ψ.dom φ = ψ :=
          ofRestrict_dom_eq_of_consistentWith hc
        have hcls : probConsistent p (PartialRealization.ofRestrict (ψ.dom ∪ d.selectedSet φ) φ) =
            classMass p ψ d (d.finalObs φ) := by
          rw [probConsistent_def, classMass_def]
          refine Finset.sum_congr rfl fun φ' _ ↦ ?_
          by_cases h1 :
              (PartialRealization.ofRestrict (ψ.dom ∪ d.selectedSet φ) φ).ConsistentWith φ'
          · have h2 := (ofRestrict_union_selectedSet_consistentWith_iff hc).mp h1
            simp only [h1, h2.1, h2.2, and_self, ↓reduceIte]
          · have h2 : ¬ (ψ.ConsistentWith φ' ∧ d.finalObs φ' = d.finalObs φ) :=
              fun h ↦ h1 ((ofRestrict_union_selectedSet_consistentWith_iff hc).mpr h)
            simp only [h1, h2, ↓reduceIte]
        simp only [hc, ↓reduceIte, hdom, hcls]
        ring
      · simp only [hc, ↓reduceIte, sub_zero]
    simp_rw [hterm, Finset.sum_sub_distrib]
    congr 1
    · rw [probConsistent_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      split_ifs <;> ring
    · have hsq : (∑ φ : V → O, if ψ.ConsistentWith φ then
          (p φ).toReal * classMass p ψ d (d.finalObs φ) else 0) =
          ∑ φ : V → O, ∑ θ : PartialRealization V O,
            if ψ.ConsistentWith φ ∧ d.finalObs φ = θ then
              (p φ).toReal * classMass p ψ d θ else 0 := by
        refine Finset.sum_congr rfl fun φ _ ↦ ?_
        by_cases hc : ψ.ConsistentWith φ
        · simp only [hc, true_and, ↓reduceIte]
          have hf : ∀ θ : PartialRealization V O,
              (if d.finalObs φ = θ then (p φ).toReal * classMass p ψ d θ else 0) =
                if θ = d.finalObs φ then (p φ).toReal * classMass p ψ d θ else 0 := fun θ ↦ by
            by_cases h : θ = d.finalObs φ
            · subst h; simp
            · simp only [h, Ne.symm h, ↓reduceIte]
          simp_rw [hf]
          rw [Finset.sum_ite_eq']
          simp
        · simp only [hc, false_and, ↓reduceIte, Finset.sum_const_zero]
      rw [hsq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      rw [sq, classMass_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      split_ifs <;> ring
  rw [hnum, sub_div, mul_div_cancel_right₀ _ hψ.ne']

private lemma sum_sq_div_anti_aux {ι : Type*} [Fintype ι] {b c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hB : 0 < ∑ i : ι, b i) :
    (∑ i : ι, b i) - (∑ i : ι, b i ^ 2) / (∑ i : ι, b i) ≤
      (∑ i : ι, (b i + c i)) - (∑ i : ι, (b i + c i) ^ 2) / (∑ i : ι, (b i + c i)) := by
  let B : ℝ := ∑ i : ι, b i
  let C : ℝ := ∑ i : ι, c i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ hc i
  have hA_eq : ∑ i : ι, (b i + c i) = B + C := Finset.sum_add_distrib
  have hA : 0 < B + C := add_pos_of_pos_of_nonneg hB hC
  have hBC : 0 < B * (B + C) := mul_pos hB hA
  have hB0 : B ≠ 0 := hB.ne'
  have hA0 : B + C ≠ 0 := hA.ne'
  rw [hA_eq, ← sub_nonneg, ← mul_nonneg_iff_of_pos_left hBC]
  have hclear : B * (B + C) *
      (((B + C) - (∑ i : ι, (b i + c i) ^ 2) / (B + C)) -
        (B - (∑ i : ι, b i ^ 2) / B)) =
      B * (B + C) * C - B * ∑ i : ι, (b i + c i) ^ 2 + (B + C) * ∑ i : ι, b i ^ 2 := by
    field_simp
    ring
  have hid : B * (B + C) * C - B * ∑ i : ι, (b i + c i) ^ 2 + (B + C) * ∑ i : ι, b i ^ 2 =
      B * (C ^ 2 - ∑ i : ι, c i ^ 2) + ∑ i : ι, c i * (B - b i) ^ 2 +
        ∑ i : ι, c i * ((∑ j : ι, b j ^ 2) - b i ^ 2) := by
    have h1 : ∑ i : ι, (b i + c i) ^ 2 =
        (∑ i : ι, b i ^ 2) + 2 * (∑ i : ι, b i * c i) + ∑ i : ι, c i ^ 2 := by
      have hadd : ∀ i, (b i + c i) ^ 2 = b i ^ 2 + 2 * (b i * c i) + c i ^ 2 := fun i ↦ by ring
      simp_rw [hadd, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ i : ι, c i * (B - b i) ^ 2 =
        B ^ 2 * C - 2 * B * (∑ i : ι, b i * c i) + ∑ i : ι, c i * b i ^ 2 := by
      have hsub : ∀ i, c i * (B - b i) ^ 2 =
          c i * B ^ 2 - 2 * B * (b i * c i) + c i * b i ^ 2 := fun i ↦ by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum]
      dsimp only [C]
      ring
    have h3 : ∑ i : ι, c i * ((∑ j : ι, b j ^ 2) - b i ^ 2) =
        C * (∑ j : ι, b j ^ 2) - ∑ i : ι, c i * b i ^ 2 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      dsimp only [C]
    rw [h1, h2, h3]
    ring
  rw [hclear, hid]
  have ht1 : 0 ≤ B * (C ^ 2 - ∑ i : ι, c i ^ 2) := by
    refine mul_nonneg hB.le (sub_nonneg.mpr ?_)
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [sq]
    have hle : c i ≤ C :=
      Finset.single_le_sum (fun j _ ↦ hc j) (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_left hle (hc i)
  have ht2 : 0 ≤ ∑ i : ι, c i * (B - b i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (sq_nonneg _)
  have ht3 : 0 ≤ ∑ i : ι, c i * ((∑ j : ι, b j ^ 2) - b i ^ 2) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (sub_nonneg.mpr
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (b j)) (Finset.mem_univ i)))
  exact add_nonneg (add_nonneg ht1 ht2) ht3

private lemma probReduction_condPolicyMarginal_le {V O : Type*} [Fintype V] [Fintype O]
    (p : PMF (V → O)) {ψa ψb : PartialRealization V O} (hle : ψa ≤ ψb)
    (hψb : 0 < probConsistent p ψb) (π : AdaptivePolicy V O) :
    condPolicyMarginal (fun S φ ↦ 1 - probConsistent p (PartialRealization.ofRestrict S φ))
        p π ψb ≤
      condPolicyMarginal (fun S φ ↦ 1 - probConsistent p (PartialRealization.ofRestrict S φ))
        p π ψa := by
  classical
  have hψa : 0 < probConsistent p ψa := hψb.trans_le (probConsistent_anti p hle)
  rw [condPolicyMarginal_eq_sum_ofDet, condPolicyMarginal_eq_sum_ofDet]
  refine Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [condPolicyMarginal_probReduction_ofDet p d hψb,
    condPolicyMarginal_probReduction_ofDet p d hψa]
  let b : PartialRealization V O → ℝ := classMass p ψb d
  let c : PartialRealization V O → ℝ := fun θ ↦
    ∑ φ : V → O, if (ψa.ConsistentWith φ ∧ ¬ ψb.ConsistentWith φ) ∧ d.finalObs φ = θ
      then (p φ).toReal else 0
  have hc_nonneg : ∀ θ, 0 ≤ c θ := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hsplit_θ : ∀ θ : PartialRealization V O, b θ + c θ = classMass p ψa d θ := fun θ ↦ by
    dsimp only [b, c]
    rw [classMass_def, classMass_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    by_cases hθ : d.finalObs φ = θ
    · by_cases hbφ : ψb.ConsistentWith φ
      · have haφ : ψa.ConsistentWith φ := hbφ.of_le hle
        simp only [hbφ, haφ, hθ, and_true, not_true_eq_false, and_false, ↓reduceIte,
          add_zero]
      · by_cases haφ : ψa.ConsistentWith φ
        · simp only [hbφ, haφ, hθ, and_true, not_false_eq_true, ↓reduceIte, zero_add]
        · simp only [hbφ, haφ, hθ, false_and, ↓reduceIte, add_zero]
    · simp only [hθ, and_false, ↓reduceIte, add_zero]
  have hsum_b : ∑ θ : PartialRealization V O, b θ = probConsistent p ψb :=
    sum_classMass_eq_probConsistent p ψb d
  have hsum_a : ∑ θ : PartialRealization V O, (b θ + c θ) = probConsistent p ψa := by
    simp_rw [hsplit_θ]
    exact sum_classMass_eq_probConsistent p ψa d
  have hsq_a : ∑ θ : PartialRealization V O, (b θ + c θ) ^ 2 =
      ∑ θ : PartialRealization V O, classMass p ψa d θ ^ 2 := by
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [hsplit_θ θ]
  have hB : 0 < ∑ θ : PartialRealization V O, b θ := hsum_b ▸ hψb
  have hineq := sum_sq_div_anti_aux hc_nonneg hB
  rwa [hsum_b, hsum_a, hsq_a] at hineq

/-- **Fujii–Kashima (2016), Proposition A.1**: the Bayesian generalized binary search utility for
pool-based active learning is policy-adaptive submodular with respect to `activeLearningPrior`. -/
theorem activeLearningUtility_isPolicyAdaptiveSubmodular {H V O : Type*}
    [Fintype H] [Fintype V] [Fintype O] (pH : PMF H) (labelOf : H → (V → O)) :
    IsPolicyAdaptiveSubmodular (activeLearningUtility pH labelOf)
      (activeLearningPrior pH labelOf) := by
  intro ψa ψb hle hψb π _
  have hfun : activeLearningUtility pH labelOf =
      fun S φ ↦ 1 - probConsistent (activeLearningPrior pH labelOf)
        (PartialRealization.ofRestrict S φ) := by
    funext S φ
    exact activeLearningUtility_eq pH labelOf S φ
  rw [hfun]
  exact probReduction_condPolicyMarginal_le (activeLearningPrior pH labelOf) hle hψb π

/-- The Bayesian generalized binary search utility for pool-based active learning is adaptive
submodular with respect to `activeLearningPrior`. -/
theorem activeLearningUtility_isAdaptiveSubmodular {H V O : Type*}
    [Fintype H] [Fintype V] [Fintype O] (pH : PMF H) (labelOf : H → (V → O)) :
    IsAdaptiveSubmodular (activeLearningUtility pH labelOf)
      (activeLearningPrior pH labelOf) :=
  (activeLearningUtility_isPolicyAdaptiveSubmodular pH labelOf).isAdaptiveSubmodular

/-- **Proposition 1 (Pool-based Active Learning)**: the utility function `activeLearningUtility` is
policywise submodular with respect to `activeLearningPrior pH labelOf` and every hereditary
independence family `(V, ℐ)`. -/
theorem prop1_activeLearning_isPolicywiseSubmodular {H V O : Type*}
    [Fintype H] [Fintype V] [Fintype O] [DecidableEq V]
    (pH : PMF H) (labelOf : H → (V → O))
    {ℐ : Set (Finset V)} (hℐ : IsHereditaryFamily ℐ) :
    IsPolicywiseSubmodular (activeLearningUtility pH labelOf)
      (activeLearningPrior pH labelOf) ℐ :=
  (activeLearningUtility_isPolicyAdaptiveSubmodular pH labelOf).isPolicywiseSubmodular hℐ

end ActiveLearning

/-! ### Application 2: The case of independent items -/

section IndependentItems

open scoped MeasureTheory

/-- Product probability distribution over full realizations `V → O` with independent item
marginals `μ : V → PMF O`. -/
noncomputable def productPrior {V O : Type*} [Fintype V] [Fintype O] (μ : V → PMF O) :
    PMF (V → O) := by
  classical
  exact PMF.ofFintype (fun φ : V → O ↦ ∏ e : V, μ e (φ e)) (by
    have hsum : (∑ φ : V → O, ∏ e : V, μ e (φ e)) = ∏ e : V, ∑ o : O, μ e o :=
      (Fintype.prod_sum fun e o ↦ μ e o).symm
    rw [hsum]
    refine Finset.prod_eq_one fun e _ ↦ ?_
    exact (tsum_fintype fun o : O ↦ μ e o).symm.trans (μ e).tsum_coe)

/-- Pointwise evaluation of `productPrior μ` at a full realization `φ`. -/
@[simp]
theorem productPrior_apply {V O : Type*} [Fintype V] [Fintype O]
    (μ : V → PMF O) (φ : V → O) :
    productPrior μ φ = ∏ e : V, μ e (φ e) := by
  classical
  change PMF.ofFintype (fun φ : V → O ↦ ∏ e : V, μ e (φ e)) _ φ = _
  rw [PMF.ofFintype_apply]

/-- Function-level definitional equality for `productPrior`. -/
theorem productPrior_def {V O : Type*} [Fintype V] [Fintype O] (μ : V → PMF O) :
    (productPrior μ : (V → O) → ℝ≥0∞) = fun φ ↦ ∏ e : V, μ e (φ e) := by
  ext φ
  exact productPrior_apply μ φ

/-- Real probability mass assigned to `φ` by `productPrior μ`. -/
theorem productPrior_apply_toReal {V O : Type*} [Fintype V] [Fintype O]
    (μ : V → PMF O) (φ : V → O) :
    (productPrior μ φ).toReal = ∏ e : V, (μ e (φ e)).toReal := by
  rw [productPrior_apply, ENNReal.toReal_prod]

/-- Support characterization for `productPrior μ`. -/
theorem mem_support_productPrior_iff {V O : Type*} [Fintype V] [Fintype O]
    {μ : V → PMF O} {φ : V → O} :
    φ ∈ (productPrior μ).support ↔ ∀ e : V, φ e ∈ (μ e).support := by
  simp only [PMF.mem_support_iff, productPrior_apply, Finset.prod_ne_zero_iff,
    Finset.mem_univ, forall_true_left]

/-- Each coordinate marginal of `productPrior μ` at item `e` equals `μ e`. -/
@[simp]
theorem productPrior_map_eval {V O : Type*} [Fintype V] [Fintype O]
    (μ : V → PMF O) (e : V) :
    (productPrior μ).map (fun φ ↦ φ e) = μ e := by
  classical
  ext o
  rw [PMF.map_apply, tsum_fintype]
  have hfactor : ∀ φ : V → O,
      (if o = φ e then productPrior μ φ else 0) =
        ∏ x : V, (if x = e then (if o = φ x then μ x (φ x) else 0) else μ x (φ x)) := by
    intro φ
    rw [productPrior_apply]
    by_cases ho : o = φ e
    · simp only [ho, ↓reduceIte]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      by_cases hxe : x = e
      · subst hxe
        simp
      · simp [hxe]
    · simp only [ho, ↓reduceIte]
      refine (Finset.prod_eq_zero (Finset.mem_univ e) ?_).symm
      simp [ho]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun x a ↦ if x = e then (if o = a then μ x a else 0) else μ x a)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
  have hmain : (∑ a : O, if e = e then (if o = a then μ e a else 0) else μ e a) = μ e o := by
    simp only [↓reduceIte]
    have hswap : ∀ a : O, (if o = a then μ e a else 0) = if a = o then μ e o else 0 := fun a ↦ by
      by_cases h : a = o
      · subst h; simp
      · simp [h, Ne.symm h]
    simp only [hswap, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hrest : ∏ x ∈ Finset.univ.erase e,
      (∑ a : O, if x = e then (if o = a then μ x a else 0) else μ x a) = 1 := by
    refine Finset.prod_eq_one fun x hx ↦ ?_
    have hne : x ≠ e := (Finset.mem_erase.mp hx).1
    simp only [hne, ↓reduceIte]
    exact (tsum_fintype fun a : O ↦ μ x a).symm.trans (μ x).tsum_coe
  rw [hmain, hrest, mul_one]

/-- A prior `p : PMF (V → O)` is a product prior (independent item states) if it arises as
`productPrior μ` for some family of item marginals `μ : V → PMF O`. -/
def IsProductPrior {V O : Type*} [Fintype V] [Fintype O] (p : PMF (V → O)) : Prop :=
  ∃ μ : V → PMF O, p = productPrior μ

/-- Definitional equality for `IsProductPrior`. -/
theorem isProductPrior_def {V O : Type*} [Fintype V] [Fintype O] (p : PMF (V → O)) :
    IsProductPrior p = (∃ μ : V → PMF O, p = productPrior μ) := by
  unfold IsProductPrior
  rfl

/-- Characterization of `IsProductPrior`. -/
@[simp, grind =]
theorem isProductPrior_iff {V O : Type*} [Fintype V] [Fintype O] {p : PMF (V → O)} :
    IsProductPrior p ↔ ∃ μ : V → PMF O, p = productPrior μ := by
  unfold IsProductPrior
  exact Iff.rfl

/-- Every `productPrior μ` is a product prior. -/
theorem isProductPrior_productPrior {V O : Type*} [Fintype V] [Fintype O] (μ : V → PMF O) :
    IsProductPrior (productPrior μ) :=
  ⟨μ, rfl⟩

/-- `IsProductPrior p` holds if and only if `p` equals the product of its coordinate marginals. -/
theorem isProductPrior_iff_forall_eq_prod_marginal {V O : Type*} [Fintype V] [Fintype O]
    (p : PMF (V → O)) :
    IsProductPrior p ↔ ∀ φ : V → O, p φ = ∏ e : V, p.map (fun ψ ↦ ψ e) (φ e) := by
  constructor
  · rintro ⟨μ, rfl⟩ φ
    simp_rw [productPrior_map_eval]
    exact productPrior_apply μ φ
  · intro h
    refine ⟨fun e ↦ p.map (fun ψ ↦ ψ e), ?_⟩
    ext φ
    rw [productPrior_apply, h φ]

/-- Equivalence between `IsProductPrior p` and mutual independence
`ProbabilityTheory.iIndepFun` of the coordinate projections `φ ↦ φ e` under `p.toMeasure`. -/
theorem isProductPrior_iff_iIndepFun {V O : Type*} [Fintype V] [Fintype O]
    [MeasurableSpace O] [MeasurableSingletonClass O] (p : PMF (V → O)) :
    IsProductPrior p ↔
      ProbabilityTheory.iIndepFun (fun (e : V) (φ : V → O) ↦ φ e) p.toMeasure := by
  classical
  constructor
  · rintro ⟨μ, rfl⟩
    rw [ProbabilityTheory.iIndepFun_iff]
    intro s E hE
    have hU : ∀ i : V, ∃ U : Set O,
        (i ∈ s → MeasurableSet U ∧ (fun φ : V → O ↦ φ i) ⁻¹' U = E i) := fun i ↦ by
      by_cases hi : i ∈ s
      · rcases hE i hi with ⟨U, hUm, hUeq⟩
        exact ⟨U, fun _ ↦ ⟨hUm, hUeq⟩⟩
      · exact ⟨Set.univ, fun h ↦ False.elim (hi h)⟩
    choose U hU using hU
    have h_inter : (⋂ i ∈ s, E i) = {φ : V → O | ∀ i ∈ s, φ i ∈ U i} := by
      ext φ
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      refine forall₂_congr fun i hi ↦ ?_
      rw [← (hU i hi).2]
      rfl
    have h_meas_rect : ∀ (T : Finset V) (W : V → Set O),
        (productPrior μ).toMeasure {φ : V → O | ∀ i ∈ T, φ i ∈ W i} =
          ∏ i ∈ T, ∑ o : O, if o ∈ W i then μ i o else 0 := by
      intro T W
      rw [PMF.toMeasure_apply_fintype]
      have hfac : ∀ φ : V → O,
          {φ : V → O | ∀ i ∈ T, φ i ∈ W i}.indicator (productPrior μ) φ =
            ∏ i : V, (if i ∈ T then (if φ i ∈ W i then μ i (φ i) else 0) else μ i (φ i)) := by
        intro φ
        by_cases hmem : φ ∈ {φ : V → O | ∀ i ∈ T, φ i ∈ W i}
        · rw [Set.indicator_of_mem hmem, productPrior_apply]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          split_ifs with hiT hiW
          · rfl
          · exact False.elim (hiW (hmem i hiT))
          · rfl
        · rw [Set.indicator_of_notMem hmem]
          simp only [Set.mem_ofPred_eq, not_forall] at hmem
          rcases hmem with ⟨i₀, hi₀T, hi₀W⟩
          exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀T, hi₀W])).symm
      simp_rw [hfac]
      rw [← Fintype.prod_sum (fun i o ↦ if i ∈ T then (if o ∈ W i then μ i o else 0) else μ i o),
        ← Finset.prod_sdiff (Finset.subset_univ T)]
      have hcompl : ∏ i ∈ Finset.univ \ T,
          (∑ o : O, if i ∈ T then (if o ∈ W i then μ i o else 0) else μ i o) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hnot : i ∉ T := (Finset.mem_sdiff.mp hi).2
        simp only [hnot, ↓reduceIte]
        exact (tsum_fintype fun o : O ↦ μ i o).symm.trans (μ i).tsum_coe
      rw [hcompl, one_mul]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp only [hi, ↓reduceIte]
    rw [h_inter, h_meas_rect s U]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hEi : E i = {φ : V → O | ∀ j ∈ ({i} : Finset V), φ j ∈ U j} := by
      ext φ
      simp only [Finset.mem_singleton, forall_eq, Set.mem_ofPred_eq]
      rw [← (hU i hi).2]
      rfl
    rw [hEi, h_meas_rect {i} U, Finset.prod_singleton]
  · intro hindep
    rw [isProductPrior_iff_forall_eq_prod_marginal]
    intro φ₀
    have hs : {φ₀} = ⋂ e : V, (fun φ : V → O ↦ φ e) ⁻¹' {φ₀ e} := by
      ext φ
      simp [funext_iff]
    have hm : ∀ e : V,
        MeasurableSet[(inferInstance : MeasurableSpace O).comap (fun φ : V → O ↦ φ e)]
          ((fun φ : V → O ↦ φ e) ⁻¹' {φ₀ e}) := fun e ↦
      ⟨{φ₀ e}, measurableSet_singleton _, rfl⟩
    have hprod := hindep.meas_iInter hm
    rw [← hs, PMF.toMeasure_apply_singleton p φ₀ (measurableSet_singleton φ₀)] at hprod
    rw [hprod]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [← PMF.toMeasure_map_apply (fun φ : V → O ↦ φ e) p {φ₀ e}
      (measurable_pi_apply e) (measurableSet_singleton (φ₀ e)),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private noncomputable def condTreeMarginal {V O : Type*} [Fintype V] [Fintype O] [DecidableEq V]
    (f : Finset V → (V → O) → ℝ) (p : PMF (V → O)) (t : DetTree V O)
    (ψ : PartialRealization V O) : ℝ :=
  (∑ φ : V → O, if ψ.ConsistentWith φ then
    (p φ).toReal * (f (ψ.dom ∪ t.selectedSet φ) φ - f ψ.dom φ) else 0) / probConsistent p ψ

private lemma condPolicyMarginal_ofDet_eq_condTreeMarginal {V O : Type*}
    [Fintype V] [Fintype O] [DecidableEq V]
    (f : Finset V → (V → O) → ℝ) (p : PMF (V → O)) (d : DetPolicy V O)
    (ψ : PartialRealization V O) :
    condPolicyMarginal f p (AdaptivePolicy.ofDet d) ψ = condTreeMarginal f p d.tree ψ := by
  rw [condPolicyMarginal_ofDet, condTreeMarginal]
  simp only [DetPolicy.selectedSet_def]

private lemma condTreeMarginal_done {V O : Type*} [Fintype V] [Fintype O] [DecidableEq V]
    (f : Finset V → (V → O) → ℝ) (p : PMF (V → O)) (ψ : PartialRealization V O) :
    condTreeMarginal f p .done ψ = 0 := by
  simp [condTreeMarginal]

private lemma notMem_selectedSet_of_isReduced {V O : Type*} :
    ∀ {t : DetTree V O} {S : PartialRealization V O}, t.IsReduced S →
      ∀ {x : V}, x ∈ S.dom → ∀ φ : V → O, x ∉ t.selectedSet φ
  | .done, _, _, _, _, _ => by simp
  | .pick e next, S, ⟨heS, hnext⟩, x, hxS, φ => by
      rw [DetTree.mem_selectedSet_pick_iff]
      rintro (rfl | hx_next)
      · exact heS hxS
      · exact notMem_selectedSet_of_isReduced (hnext (φ e))
          (PartialRealization.mem_dom_extend_iff.mpr (Or.inr hxS)) φ hx_next

private lemma probConsistent_productPrior_eq_prod {V O : Type*} [Fintype V] [Fintype O]
    [DecidableEq V] (μ : V → PMF O) (ψ : PartialRealization V O) :
    probConsistent (productPrior μ) ψ =
      ∏ x : V, if hx : x ∈ ψ.dom then (μ x (ψ.val ⟨x, hx⟩)).toReal else 1 := by
  classical
  rw [probConsistent_def]
  have hfac : ∀ φ : V → O,
      (if ψ.ConsistentWith φ then (productPrior μ φ).toReal else 0) =
        ∏ x : V, if hx : x ∈ ψ.dom then
          (if ψ.val ⟨x, hx⟩ = φ x then (μ x (φ x)).toReal else 0)
        else (μ x (φ x)).toReal := by
    intro φ
    by_cases hc : ψ.ConsistentWith φ
    · simp only [hc, ↓reduceIte, productPrior_apply_toReal]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      split_ifs with hx hval
      · rfl
      · exact False.elim (hval (hc ⟨x, hx⟩))
      · rfl
    · simp only [hc, ↓reduceIte]
      rw [PartialRealization.consistentWith_iff, not_forall] at hc
      rcases hc with ⟨⟨x₀, hx₀⟩, hne⟩
      refine (Finset.prod_eq_zero (Finset.mem_univ x₀) ?_).symm
      simp only [hx₀, ↓reduceDIte, hne, ↓reduceIte]
  simp_rw [hfac]
  rw [← Fintype.prod_sum (fun x o ↦
    if hx : x ∈ ψ.dom then (if ψ.val ⟨x, hx⟩ = o then (μ x o).toReal else 0)
    else (μ x o).toReal)]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ ψ.dom
  · simp only [hx, ↓reduceDIte]
    have hswap : ∀ o : O,
        (if ψ.val ⟨x, hx⟩ = o then (μ x o).toReal else 0) =
          if o = ψ.val ⟨x, hx⟩ then (μ x (ψ.val ⟨x, hx⟩)).toReal else 0 := fun o ↦ by
      by_cases h : o = ψ.val ⟨x, hx⟩
      · subst h; simp
      · simp [h, Ne.symm h]
    simp only [hswap, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [hx, ↓reduceDIte, PMF.sum_toReal_eq_one]

private lemma probConsistent_productPrior_extend {V O : Type*} [Fintype V] [Fintype O]
    (μ : V → PMF O) {ψ : PartialRealization V O} {e : V} (he : e ∉ ψ.dom)
    (o : O) :
    probConsistent (productPrior μ) (ψ.extend e o) =
      (μ e o).toReal * probConsistent (productPrior μ) ψ := by
  classical
  let φ_ext : V → O := fun x ↦ if hx : x ∈ ψ.dom then ψ.val ⟨x, hx⟩ else o
  have hψ_ext : ψ.ConsistentWith φ_ext := fun x ↦ by
    simp only [φ_ext, x.2, ↓reduceDIte]
  have hφ_e : φ_ext e = o := by
    simp only [φ_ext, he, ↓reduceDIte]
  have hext_cons : (ψ.extend e o).ConsistentWith φ_ext :=
    (PartialRealization.extend_consistentWith_iff he).mpr ⟨hψ_ext, hφ_e⟩
  have hle_ext : ψ ≤ ψ.extend e o := PartialRealization.le_extend_of_notMem he o
  rw [probConsistent_productPrior_eq_prod, probConsistent_productPrior_eq_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
  have he_mem : e ∈ (ψ.extend e o).dom :=
    PartialRealization.mem_dom_extend_iff.mpr (Or.inl rfl)
  have hhead_ext :
      (if hx : e ∈ (ψ.extend e o).dom then (μ e ((ψ.extend e o).val ⟨e, hx⟩)).toReal else 1) =
        (μ e o).toReal := by
    simp only [he_mem, ↓reduceDIte]
    rw [hext_cons ⟨e, he_mem⟩, hφ_e]
  have hhead_ψ : (if hx : e ∈ ψ.dom then (μ e (ψ.val ⟨e, hx⟩)).toReal else 1) = 1 := by
    simp only [he, ↓reduceDIte]
  rw [hhead_ext, hhead_ψ, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  have hne : x ≠ e := (Finset.mem_erase.mp hx).1
  by_cases hx_ψ : x ∈ ψ.dom
  · have hx_ext : x ∈ (ψ.extend e o).dom := hle_ext.1 hx_ψ
    simp only [hx_ψ, hx_ext, ↓reduceDIte]
    rw [← hle_ext.2 ⟨x, hx_ψ⟩]
  · have hx_not_ext : x ∉ (ψ.extend e o).dom := by
      rw [PartialRealization.mem_dom_extend_iff]
      tauto
    simp only [hx_ψ, hx_not_ext, ↓reduceDIte]

private lemma condTreeMarginal_productPrior_pick {V O : Type*}
    [Fintype V] [Fintype O] [DecidableEq V]
    (f : Finset V → (V → O) → ℝ) (μ : V → PMF O) (e : V) (next : O → DetTree V O)
    {ψ : PartialRealization V O} (he : e ∉ ψ.dom)
    (hψ : 0 < probConsistent (productPrior μ) ψ) :
    condTreeMarginal f (productPrior μ) (.pick e next) ψ =
      condMarginal f (productPrior μ) e ψ +
        ∑ o : O, (μ e o).toReal *
          condTreeMarginal f (productPrior μ) (next o) (ψ.extend e o) := by
  classical
  let p : PMF (V → O) := productPrior μ
  have hsplit : (∑ φ : V → O, if ψ.ConsistentWith φ then
      (p φ).toReal * (f (ψ.dom ∪ (DetTree.pick e next).selectedSet φ) φ - f ψ.dom φ) else 0) =
      (∑ φ : V → O, if ψ.ConsistentWith φ then
        (p φ).toReal * (f (insert e ψ.dom) φ - f ψ.dom φ) else 0) +
      ∑ φ : V → O, if ψ.ConsistentWith φ then
        (p φ).toReal * (f ((ψ.extend e (φ e)).dom ∪ (next (φ e)).selectedSet φ) φ -
          f (ψ.extend e (φ e)).dom φ) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    by_cases hc : ψ.ConsistentWith φ
    · have hdom : ψ.dom ∪ (DetTree.pick e next).selectedSet φ =
          (ψ.extend e (φ e)).dom ∪ (next (φ e)).selectedSet φ := by
        rw [DetTree.selectedSet_pick, PartialRealization.dom_extend, Finset.union_insert,
          Finset.insert_union]
      simp only [hc, ↓reduceIte, hdom, PartialRealization.dom_extend]
      ring
    · simp only [hc, ↓reduceIte, add_zero]
  have hpart : (∑ φ : V → O, if ψ.ConsistentWith φ then
      (p φ).toReal * (f ((ψ.extend e (φ e)).dom ∪ (next (φ e)).selectedSet φ) φ -
        f (ψ.extend e (φ e)).dom φ) else 0) =
      ∑ o : O, ∑ φ : V → O, if (ψ.extend e o).ConsistentWith φ then
        (p φ).toReal * (f ((ψ.extend e o).dom ∪ (next o).selectedSet φ) φ -
          f (ψ.extend e o).dom φ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    by_cases hψc : ψ.ConsistentWith φ
    · simp only [PartialRealization.extend_consistentWith_iff he, hψc, true_and]
      have hswap : ∀ o : O,
          (if φ e = o then
            (p φ).toReal * (f ((ψ.extend e o).dom ∪ (next o).selectedSet φ) φ -
              f (ψ.extend e o).dom φ)
          else 0) =
          if o = φ e then
            (p φ).toReal * (f ((ψ.extend e (φ e)).dom ∪ (next (φ e)).selectedSet φ) φ -
              f (ψ.extend e (φ e)).dom φ)
          else 0 := fun o ↦ by
        by_cases h : o = φ e
        · subst h; simp
        · simp only [h, Ne.symm h, ↓reduceIte]
      simp only [hswap, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [PartialRealization.extend_consistentWith_iff he, hψc, false_and, ↓reduceIte,
        Finset.sum_const_zero]
  have htail_div : (∑ o : O, ∑ φ : V → O, if (ψ.extend e o).ConsistentWith φ then
      (p φ).toReal * (f ((ψ.extend e o).dom ∪ (next o).selectedSet φ) φ -
        f (ψ.extend e o).dom φ) else 0) / probConsistent p ψ =
      ∑ o : O, (μ e o).toReal * condTreeMarginal f p (next o) (ψ.extend e o) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    by_cases hμ0 : (μ e o).toReal = 0
    · rw [hμ0, zero_mul, div_eq_zero_iff]
      left
      refine Finset.sum_eq_zero fun φ _ ↦ ?_
      by_cases hc : (ψ.extend e o).ConsistentWith φ
      · have hφe : φ e = o := ((PartialRealization.extend_consistentWith_iff he).mp hc).2
        have hp0 : (p φ).toReal = 0 := by
          rw [productPrior_apply_toReal]
          exact Finset.prod_eq_zero (Finset.mem_univ e) (by rw [hφe, hμ0])
        simp only [hc, ↓reduceIte, hp0, zero_mul]
      · simp only [hc, ↓reduceIte]
    · have hμpos : 0 < (μ e o).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ0)
      have hprob_ext : probConsistent p (ψ.extend e o) = (μ e o).toReal * probConsistent p ψ :=
        probConsistent_productPrior_extend μ he o
      have hprob_pos : 0 < probConsistent p (ψ.extend e o) :=
        hprob_ext ▸ mul_pos hμpos hψ
      have hsum_eq : (∑ φ : V → O, if (ψ.extend e o).ConsistentWith φ then
          (p φ).toReal * (f ((ψ.extend e o).dom ∪ (next o).selectedSet φ) φ -
            f (ψ.extend e o).dom φ) else 0) =
          probConsistent p (ψ.extend e o) * condTreeMarginal f p (next o) (ψ.extend e o) := by
        rw [condTreeMarginal, mul_div_cancel₀ _ hprob_pos.ne']
      rw [hsum_eq, hprob_ext, mul_assoc, mul_comm (probConsistent p ψ), ← mul_assoc,
        mul_div_cancel_right₀ _ hψ.ne']
  rw [condTreeMarginal, hsplit, add_div, ← condMarginal_def, hpart, htail_div]

private lemma condTreeMarginal_productPrior_le {V O : Type*}
    [Fintype V] [Fintype O] [DecidableEq V]
    {f : Finset V → (V → O) → ℝ} (μ : V → PMF O)
    (hf : IsAdaptiveSubmodular f (productPrior μ)) :
    ∀ (t : DetTree V O) {S_seen ψa ψb : PartialRealization V O},
      t.IsReduced S_seen →
      ψa ≤ ψb →
      0 < probConsistent (productPrior μ) ψb →
      (∀ φ ∈ (productPrior μ).support, ψa.ConsistentWith φ →
        Disjoint (t.selectedSet φ) ψb.dom) →
      condTreeMarginal f (productPrior μ) t ψb ≤ condTreeMarginal f (productPrior μ) t ψa
  | .done, _, ψa, ψb, _, _, _, _ => by
      rw [condTreeMarginal_done, condTreeMarginal_done]
  | .pick e next, S_seen, ψa, ψb, ht, hle, hψb, hdisj => by
      let p : PMF (V → O) := productPrior μ
      rcases ht with ⟨_, hnext⟩
      obtain ⟨φ₀, hφ₀_supp, hφ₀_cons⟩ := probConsistent_pos_iff.mp hψb
      have hdisj₀ : Disjoint ((DetTree.pick e next).selectedSet φ₀) ψb.dom :=
        hdisj φ₀ hφ₀_supp (hφ₀_cons.of_le hle)
      have he_mem₀ : e ∈ (DetTree.pick e next).selectedSet φ₀ :=
        DetTree.mem_selectedSet_pick_iff.mpr (Or.inl rfl)
      have he_not_b : e ∉ ψb.dom := Finset.disjoint_left.mp hdisj₀ he_mem₀
      have he_not_a : e ∉ ψa.dom := fun ha ↦ he_not_b (PartialRealization.dom_mono hle ha)
      have hψa : 0 < probConsistent p ψa := hψb.trans_le (probConsistent_anti p hle)
      rw [condTreeMarginal_productPrior_pick f μ e next he_not_b hψb,
        condTreeMarginal_productPrior_pick f μ e next he_not_a hψa]
      refine add_le_add (hf.condMarginal_le hle hψb he_not_b) (Finset.sum_le_sum fun o _ ↦ ?_)
      by_cases hμ0 : (μ e o).toReal = 0
      · rw [hμ0, zero_mul, zero_mul]
      · have hμpos : 0 < (μ e o).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ0)
        have hprob_ext : 0 < probConsistent p (ψb.extend e o) := by
          rw [probConsistent_productPrior_extend μ he_not_b o]
          exact mul_pos hμpos hψb
        have hle_ext : ψa.extend e o ≤ ψb.extend e o := by
          obtain ⟨φ₁, _, hφ₁_cons⟩ := probConsistent_pos_iff.mp hprob_ext
          obtain ⟨hφ₁_b, hφ₁_e⟩ :=
            (PartialRealization.extend_consistentWith_iff he_not_b).mp hφ₁_cons
          have hφ₁_a_ext : (ψa.extend e o).ConsistentWith φ₁ :=
            (PartialRealization.extend_consistentWith_iff he_not_a).mpr
              ⟨hφ₁_b.of_le hle, hφ₁_e⟩
          have hdom_sub : (ψa.extend e o).dom ⊆ (ψb.extend e o).dom := by
            rw [PartialRealization.dom_extend, PartialRealization.dom_extend]
            exact Finset.insert_subset_insert e (PartialRealization.dom_mono hle)
          exact PartialRealization.le_of_dom_subset_of_consistentWith
            hdom_sub hφ₁_a_ext hφ₁_cons
        refine mul_le_mul_of_nonneg_left
          (condTreeMarginal_productPrior_le μ hf (next o) (hnext o) hle_ext hprob_ext
            fun φ hφ_supp hφ_cons ↦ ?_) ENNReal.toReal_nonneg
        obtain ⟨hφ_a, hφ_e⟩ :=
          (PartialRealization.extend_consistentWith_iff he_not_a).mp hφ_cons
        have hdisj_pick : Disjoint ((DetTree.pick e next).selectedSet φ) ψb.dom :=
          hdisj φ hφ_supp hφ_a
        rw [DetTree.selectedSet_pick, hφ_e] at hdisj_pick
        have he_not_next : e ∉ (next o).selectedSet φ :=
          notMem_selectedSet_of_isReduced (hnext o)
            (PartialRealization.mem_dom_extend_iff.mpr (Or.inl rfl)) φ
        rw [PartialRealization.dom_extend, Finset.disjoint_insert_right]
        exact ⟨he_not_next, Finset.disjoint_of_subset_left
          (Finset.subset_insert e _) hdisj_pick⟩

/-- **Fujii–Kashima (2016), Proposition A.5**: if item outcomes are independent (`IsProductPrior p`)
and `f` is adaptive submodular with respect to `p`, then `f` is policy-adaptive submodular with
respect to `p`. -/
theorem IsAdaptiveSubmodular.isPolicyAdaptiveSubmodular_of_isProductPrior
    {V O : Type*} [Fintype V] [Fintype O]
    {f : Finset V → (V → O) → ℝ} {p : PMF (V → O)}
    (hp : IsProductPrior p) (hf : IsAdaptiveSubmodular f p) :
    IsPolicyAdaptiveSubmodular f p := by
  classical
  rcases hp with ⟨μ, rfl⟩
  intro ψa ψb hle hψb π hdisj
  rw [condPolicyMarginal_eq_sum_ofDet, condPolicyMarginal_eq_sum_ofDet]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  by_cases hd : d ∈ π.law.support
  · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [condPolicyMarginal_ofDet_eq_condTreeMarginal,
      condPolicyMarginal_ofDet_eq_condTreeMarginal]
    refine condTreeMarginal_productPrior_le μ hf d.tree d.reduced hle hψb fun φ hφ _ ↦ ?_
    simpa only [DetPolicy.selectedSet_def] using hdisj d hd φ hφ
  · have h0 : (π.law d).toReal = 0 := (toReal_eq_zero_iff_notMem_support π.law d).mpr hd
    rw [h0, zero_mul, zero_mul]

/-- **Proposition 2 (Independent Items)**: if item states follow a product prior
(`IsProductPrior p`) and `f` is adaptive submodular with respect to `p`, then `f` is policywise
submodular with respect to `p` and every hereditary independence family `(V, ℐ)`. -/
theorem prop2_independent_adaptiveSubmodular_isPolicywiseSubmodular
    {V O : Type*} [Fintype V] [Fintype O] [DecidableEq V]
    {f : Finset V → (V → O) → ℝ} {p : PMF (V → O)}
    (hp : IsProductPrior p) (hf : IsAdaptiveSubmodular f p)
    {ℐ : Set (Finset V)} (hℐ : IsHereditaryFamily ℐ) :
    IsPolicywiseSubmodular f p ℐ :=
  (IsAdaptiveSubmodular.isPolicyAdaptiveSubmodular_of_isProductPrior hp hf).isPolicywiseSubmodular
    hℐ

/-- **Proposition 2 (`ProbabilityTheory.iIndepFun` form)**: if the coordinate random variables
`φ ↦ φ e` are mutually independent under `p.toMeasure` and `f` is adaptive submodular with respect
to `p`, then `f` is policywise submodular with respect to `p` and every hereditary independence
family `(V, ℐ)`. -/
theorem prop2_iIndepFun_adaptiveSubmodular_isPolicywiseSubmodular
    {V O : Type*} [Fintype V] [Fintype O] [DecidableEq V]
    [MeasurableSpace O] [MeasurableSingletonClass O]
    {f : Finset V → (V → O) → ℝ} {p : PMF (V → O)}
    (hp : ProbabilityTheory.iIndepFun (fun (e : V) (φ : V → O) ↦ φ e) p.toMeasure)
    (hf : IsAdaptiveSubmodular f p)
    {ℐ : Set (Finset V)} (hℐ : IsHereditaryFamily ℐ) :
    IsPolicywiseSubmodular f p ℐ :=
  prop2_independent_adaptiveSubmodular_isPolicywiseSubmodular
    ((isProductPrior_iff_iIndepFun p).mpr hp) hf hℐ

end IndependentItems

/-! ### Non-vacuity and separation sanity checks -/

section NonVacuity

private def boolPairToFinTwo (q : Bool × Bool) : Fin 2 → Bool :=
  fun i ↦ if i = 0 then q.1 else q.2

private def boolPairEquivFinTwo : (Bool × Bool) ≃ (Fin 2 → Bool) where
  toFun := boolPairToFinTwo
  invFun φ := (φ 0, φ 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv φ := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

private lemma sum_finTwo_bool {M : Type*} [AddCommMonoid M] (g : (Fin 2 → Bool) → M) :
    ∑ φ : Fin 2 → Bool, g φ =
      g (boolPairToFinTwo (false, false)) +
      g (boolPairToFinTwo (false, true)) +
      g (boolPairToFinTwo (true, false)) +
      g (boolPairToFinTwo (true, true)) := by
  rw [← boolPairEquivFinTwo.sum_comp]
  simp only [boolPairEquivFinTwo, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool]
  ac_rfl

private noncomputable def unifBoolPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ ((2⁻¹ : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]
    norm_cast
    norm_num)

private noncomputable def correlatedFinTwoBoolPMF : PMF (Fin 2 → Bool) :=
  PMF.ofFintype (fun φ ↦ (((if φ 0 = φ 1 then (2⁻¹ : ℝ≥0) else 0) : ℝ≥0) : ℝ≥0∞)) (by
    rw [sum_finTwo_bool]
    have hff : boolPairToFinTwo (false, false) 0 = boolPairToFinTwo (false, false) 1 := rfl
    have hft : boolPairToFinTwo (false, true) 0 ≠ boolPairToFinTwo (false, true) 1 := by decide
    have htf : boolPairToFinTwo (true, false) 0 ≠ boolPairToFinTwo (true, false) 1 := by decide
    have htt : boolPairToFinTwo (true, true) 0 = boolPairToFinTwo (true, true) 1 := rfl
    simp only [hff, hft, htf, htt, ↓reduceIte, ENNReal.coe_zero, add_zero]
    norm_cast
    norm_num)

/-- Nontrivial witness for Proposition 1 on `Fin 2` with binary labels: `activeLearningUtility`
is policy-adaptive submodular, adaptive submodular, and policywise submodular on `{S | S.card ≤ 1}`
with `emptyExpected = 0`. -/
theorem exists_nontrivial_activeLearning_isPolicywiseSubmodular :
    ∃ (pH : PMF (Fin 2 → Bool)) (ℐ : Set (Finset (Fin 2))),
      IsHereditaryFamily ℐ ∧
      IsPolicyAdaptiveSubmodular (activeLearningUtility pH id) (activeLearningPrior pH id) ∧
      IsAdaptiveSubmodular (activeLearningUtility pH id) (activeLearningPrior pH id) ∧
      IsPolicywiseSubmodular (activeLearningUtility pH id) (activeLearningPrior pH id) ℐ ∧
      emptyExpected (activeLearningUtility pH id) (activeLearningPrior pH id) = 0 := by
  let pH : PMF (Fin 2 → Bool) := productPrior (fun _ : Fin 2 ↦ unifBoolPMF)
  let ℐ : Set (Finset (Fin 2)) := {S : Finset (Fin 2) | S.card ≤ 1}
  have hℐ : IsHereditaryFamily ℐ :=
    ⟨by simp [ℐ], fun _ _ hBA hA ↦ (Finset.card_le_card hBA).trans hA⟩
  refine ⟨pH, ℐ, hℐ, activeLearningUtility_isPolicyAdaptiveSubmodular pH id,
    activeLearningUtility_isAdaptiveSubmodular pH id,
    prop1_activeLearning_isPolicywiseSubmodular pH id hℐ, ?_⟩
  rw [emptyExpected_def]
  simp only [activeLearningUtility_empty, mul_zero, Finset.sum_const_zero]

/-- Nontrivial separation witness for `IsProductPrior` on `Fin 2 → Bool`: the uniform prior over
`Fin 2 → Bool` is a product prior, whereas the perfectly correlated diagonal prior is not. -/
theorem exists_nontrivial_productPrior_and_nonProductPrior :
    ∃ p₁ p₂ : PMF (Fin 2 → Bool), IsProductPrior p₁ ∧ ¬ IsProductPrior p₂ := by
  let p₁ : PMF (Fin 2 → Bool) := productPrior (fun _ : Fin 2 ↦ unifBoolPMF)
  refine ⟨p₁, correlatedFinTwoBoolPMF, isProductPrior_productPrior _, ?_⟩
  rw [isProductPrior_iff_forall_eq_prod_marginal]
  intro h
  have hval : correlatedFinTwoBoolPMF (boolPairToFinTwo (true, false)) =
      ∏ e : Fin 2, (correlatedFinTwoBoolPMF.map (fun ψ ↦ ψ e))
        (boolPairToFinTwo (true, false) e) := h (boolPairToFinTwo (true, false))
  have heval : correlatedFinTwoBoolPMF (boolPairToFinTwo (true, false)) = 0 := by
    simp [correlatedFinTwoBoolPMF, PMF.ofFintype_apply, boolPairToFinTwo]
  have hm0 :
      (correlatedFinTwoBoolPMF.map (fun ψ : Fin 2 → Bool ↦ ψ 0)) true =
        ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [PMF.map_apply, tsum_fintype, sum_finTwo_bool]
    simp [correlatedFinTwoBoolPMF, PMF.ofFintype_apply, boolPairToFinTwo]
  have hm1 :
      (correlatedFinTwoBoolPMF.map (fun ψ : Fin 2 → Bool ↦ ψ 1)) false =
        ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [PMF.map_apply, tsum_fintype, sum_finTwo_bool]
    simp [correlatedFinTwoBoolPMF, PMF.ofFintype_apply, boolPairToFinTwo]
  have h0 : boolPairToFinTwo (true, false) 0 = true := rfl
  have h1 : boolPairToFinTwo (true, false) 1 = false := rfl
  rw [heval, Fin.prod_univ_two, h0, h1, hm0, hm1] at hval
  norm_cast at hval
  norm_num at hval

end NonVacuity

end Papers.arxiv_2104_01750
