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

public import Papers.arxiv_2104_01750.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditioned Policywise Submodularity, Branching Policy, and Inductive Sampling Bound

This module proves the core structural ingredients for the sampling-gap upper bound in Section 4.1
and the Appendix of Tang and Yuan (`arXiv:2104.01750v5`):

1. **Conditioned utility & preservation of policywise submodularity (`lem:5`)**:
   `condUtility`, `condPolicyMarginal_condUtility_eq`, and `IsPolicywiseSubmodular.condUtility`.
2. **Branching restricted policy (`lem:1`)**: `sampledBranchDetPolicy`, `sampledBranchPolicy`,
   and `sampledBranchPolicy_isRestrictedPolicy`.
3. **Inductive sampling lower bound for exact marginal rate (`thm:1`)**:
   `thm1_expectedSampleOptUtility_ge`.

## Main declarations

* `Papers.arxiv_2104_01750.condUtility`,
  `Papers.arxiv_2104_01750.condPolicyMarginal_condUtility_eq`,
  `Papers.arxiv_2104_01750.IsPolicywiseSubmodular.condUtility`
* `Papers.arxiv_2104_01750.sampledBranchDetPolicy`,
  `Papers.arxiv_2104_01750.sampledBranchPolicy`,
  `Papers.arxiv_2104_01750.sampledBranchPolicy_isRestrictedPolicy`
* `Papers.arxiv_2104_01750.thm1_expectedSampleOptUtility_ge`

## Source correspondence

* `online-nonmonotone.tex` (`arXiv:2104.01750v5`):
  * Section 4.1 & Appendix: `condUtility`,
    `condPolicyMarginal_condUtility_eq`, `IsPolicywiseSubmodular.condUtility`.
  * Section 4.1 & Appendix: `sampledBranchDetPolicy`,
    `sampledBranchPolicy`, `sampledBranchPolicy_isRestrictedPolicy`.
  * Section 4.1: `thm1_expectedSampleOptUtility_ge` (for exact marginal rate `r`; minimum-rate
    coupling, corollaries, and tightness lower bound follow in `MainTheorem.lean`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open scoped BigOperators NNReal ENNReal
open AdaptiveSubmodular

namespace Papers.arxiv_2104_01750

/-! ### Conditioned utility and Lemma `lem:5` -/

section CondUtility
variable {V O : Type*} [DecidableEq V]

/-- Conditioned utility `f(S, φ \mid ψ) = f(S \cup \mathrm{dom}(\psi), φ) - f(\mathrm{dom}(\psi),
φ)` relative to a partial realization `ψ`. -/
noncomputable def condUtility (f : Finset V → (V → O) → ℝ) (ψ : PartialRealization V O)
    (S : Finset V) (φ : V → O) : ℝ :=
  f (S ∪ ψ.dom) φ - f ψ.dom φ

/-- Definitional formula for `condUtility`. -/
theorem condUtility_def (f : Finset V → (V → O) → ℝ) (ψ : PartialRealization V O)
    (S : Finset V) (φ : V → O) :
    condUtility f ψ S φ = f (S ∪ ψ.dom) φ - f ψ.dom φ := by
  unfold condUtility
  rfl

/-- Evaluating `condUtility` at `∅` yields `0`. -/
@[simp]
theorem condUtility_empty (f : Finset V → (V → O) → ℝ) (ψ : PartialRealization V O)
    (φ : V → O) :
    condUtility f ψ ∅ φ = 0 := by
  simp [condUtility_def]

/-- Expected empty-set utility of `condUtility f ψ` under any prior is `0`. -/
@[simp]
theorem emptyExpected_condUtility [Fintype V] [Fintype O] (f : Finset V → (V → O) → ℝ)
    (ψ : PartialRealization V O) (p : PMF (V → O)) :
    emptyExpected (condUtility f ψ) p = 0 := by
  rw [emptyExpected_def]
  simp [condUtility_empty]

private lemma probConsistent_condPrior_joinConsistent [Fintype V] [Fintype O]
    (p : PMF (V → O)) {ψ ψ₀ : PartialRealization V O} (hψ : 0 < probConsistent p ψ)
    {φ₀ : V → O} (hψc : ψ.ConsistentWith φ₀) (hψ₀c : ψ₀.ConsistentWith φ₀) :
    probConsistent (condPrior p ψ hψ) ψ₀ =
      probConsistent p (PartialRealization.joinConsistent ψ ψ₀ φ₀) / probConsistent p ψ := by
  rw [probConsistent_def, probConsistent_def]
  have hterm : ∀ φ : V → O,
      (if ψ₀.ConsistentWith φ then (condPrior p ψ hψ φ).toReal else 0) =
        (if (PartialRealization.joinConsistent ψ ψ₀ φ₀).ConsistentWith φ then
          (p φ).toReal else 0) / probConsistent p ψ := by
    intro φ
    rw [condPrior_apply_toReal]
    have hjoin := PartialRealization.joinConsistent_consistentWith_iff hψc hψ₀c (φ' := φ)
    by_cases h1 : ψ.ConsistentWith φ <;> by_cases h2 : ψ₀.ConsistentWith φ
    · have h3 : (PartialRealization.joinConsistent ψ ψ₀ φ₀).ConsistentWith φ :=
        hjoin.mpr ⟨h1, h2⟩
      simp only [h1, h2, h3, ↓reduceIte]
    · have h3 : ¬ (PartialRealization.joinConsistent ψ ψ₀ φ₀).ConsistentWith φ :=
        fun hc ↦ h2 (hjoin.mp hc).2
      simp only [h2, h3, ↓reduceIte, zero_div]
    · have h3 : ¬ (PartialRealization.joinConsistent ψ ψ₀ φ₀).ConsistentWith φ :=
        fun hc ↦ h1 (hjoin.mp hc).1
      simp only [h1, h2, h3, ↓reduceIte, zero_div]
    · have h3 : ¬ (PartialRealization.joinConsistent ψ ψ₀ φ₀).ConsistentWith φ :=
        fun hc ↦ h1 (hjoin.mp hc).1
      simp only [h2, h3, ↓reduceIte, zero_div]
  simp_rw [hterm, ← Finset.sum_div]

private lemma condPolicyMarginal_condUtility_joinConsistent [Fintype V] [Fintype O]
    (f : Finset V → (V → O) → ℝ) (p : PMF (V → O)) {ψ ψ₀ : PartialRealization V O}
    (hψ : 0 < probConsistent p ψ) {φ₀ : V → O} (hψc : ψ.ConsistentWith φ₀)
    (hψ₀c : ψ₀.ConsistentWith φ₀) (π : AdaptivePolicy V O) :
    condPolicyMarginal (condUtility f ψ) (condPrior p ψ hψ) π ψ₀ =
      condPolicyMarginal f p π (PartialRealization.joinConsistent ψ ψ₀ φ₀) := by
  rw [condPolicyMarginal_def, condPolicyMarginal_def,
    probConsistent_condPrior_joinConsistent p hψ hψc hψ₀c]
  have hnum : (∑ d : DetPolicy V O, (π.law d).toReal *
      ∑ φ : V → O, if ψ₀.ConsistentWith φ then (condPrior p ψ hψ φ).toReal *
        (condUtility f ψ (ψ₀.dom ∪ d.selectedSet φ) φ - condUtility f ψ ψ₀.dom φ) else 0) =
      (∑ d : DetPolicy V O, (π.law d).toReal *
        ∑ φ : V → O, if (PartialRealization.joinConsistent ψ ψ₀ φ₀).ConsistentWith φ then
          (p φ).toReal *
            (f ((PartialRealization.joinConsistent ψ ψ₀ φ₀).dom ∪ d.selectedSet φ) φ -
              f (PartialRealization.joinConsistent ψ ψ₀ φ₀).dom φ) else 0) /
        probConsistent p ψ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [mul_div_assoc]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [condPrior_apply_toReal]
    have hjoin := PartialRealization.joinConsistent_consistentWith_iff hψc hψ₀c (φ' := φ)
    by_cases h1 : ψ.ConsistentWith φ <;> by_cases h2 : ψ₀.ConsistentWith φ
    · have h3 : (PartialRealization.joinConsistent ψ ψ₀ φ₀).ConsistentWith φ :=
        hjoin.mpr ⟨h1, h2⟩
      have hdom1 : (ψ₀.dom ∪ d.selectedSet φ) ∪ ψ.dom =
          (PartialRealization.joinConsistent ψ ψ₀ φ₀).dom ∪ d.selectedSet φ := by
        rw [PartialRealization.dom_joinConsistent]
        ext x
        simp only [Finset.mem_union]
        tauto
      have hdom2 : ψ₀.dom ∪ ψ.dom = (PartialRealization.joinConsistent ψ ψ₀ φ₀).dom := by
        rw [PartialRealization.dom_joinConsistent, Finset.union_comm]
      simp only [h1, h2, h3, ↓reduceIte, condUtility_def, hdom1, hdom2]
      ring
    · have h3 : ¬ (PartialRealization.joinConsistent ψ ψ₀ φ₀).ConsistentWith φ :=
        fun hc ↦ h2 (hjoin.mp hc).2
      simp only [h2, h3, ↓reduceIte, zero_div]
    · have h3 : ¬ (PartialRealization.joinConsistent ψ ψ₀ φ₀).ConsistentWith φ :=
        fun hc ↦ h1 (hjoin.mp hc).1
      simp only [h1, h3, ↓reduceIte, zero_div, zero_mul, ite_self]
    · have h3 : ¬ (PartialRealization.joinConsistent ψ ψ₀ φ₀).ConsistentWith φ :=
        fun hc ↦ h1 (hjoin.mp hc).1
      simp only [h2, h3, ↓reduceIte, zero_div]
  rw [hnum]
  exact div_div_div_cancel_right₀ hψ.ne' _ _

/-- **Equation `\label{eq:1}`**: for `ψ ≤ ψ'` with `0 < probConsistent p ψ` and any adaptive
policy `π`, the conditional marginal utility of `π` under `(condUtility f ψ, condPrior p ψ hψ)`
given `ψ'` equals `condPolicyMarginal f p π ψ'`. -/
theorem condPolicyMarginal_condUtility_eq [Fintype V] [Fintype O]
    (f : Finset V → (V → O) → ℝ) (p : PMF (V → O)) {ψ ψ' : PartialRealization V O}
    (hle : ψ ≤ ψ') (hψ : 0 < probConsistent p ψ) (π : AdaptivePolicy V O) :
    condPolicyMarginal (condUtility f ψ) (condPrior p ψ hψ) π ψ' =
      condPolicyMarginal f p π ψ' := by
  rw [condPolicyMarginal_def, condPolicyMarginal_def, probConsistent_condPrior p hle hψ]
  have hsub : ψ.dom ⊆ ψ'.dom := PartialRealization.dom_mono hle
  have hnum : (∑ d : DetPolicy V O, (π.law d).toReal *
      ∑ φ : V → O, if ψ'.ConsistentWith φ then (condPrior p ψ hψ φ).toReal *
        (condUtility f ψ (ψ'.dom ∪ d.selectedSet φ) φ - condUtility f ψ ψ'.dom φ) else 0) =
      (∑ d : DetPolicy V O, (π.law d).toReal *
        ∑ φ : V → O, if ψ'.ConsistentWith φ then
          (p φ).toReal * (f (ψ'.dom ∪ d.selectedSet φ) φ - f ψ'.dom φ) else 0) /
        probConsistent p ψ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [mul_div_assoc]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [condPrior_apply_toReal]
    by_cases h' : ψ'.ConsistentWith φ
    · have h : ψ.ConsistentWith φ := h'.of_le hle
      have hdom1 : (ψ'.dom ∪ d.selectedSet φ) ∪ ψ.dom = ψ'.dom ∪ d.selectedSet φ :=
        Finset.union_eq_left.mpr (hsub.trans Finset.subset_union_left)
      have hdom2 : ψ'.dom ∪ ψ.dom = ψ'.dom := Finset.union_eq_left.mpr hsub
      simp only [h', h, ↓reduceIte, condUtility_def, hdom1, hdom2]
      ring
    · simp only [h', ↓reduceIte, zero_div]
  rw [hnum]
  exact div_div_div_cancel_right₀ hψ.ne' _ _

private noncomputable def restrictTree
    (ℱ : Set (Finset V)) (acc : Finset V) : DetTree V O → DetTree V O
  | .done => .done
  | .pick e next => by
      classical
      exact if insert e acc ∈ ℱ then
        .pick e (fun o ↦ restrictTree ℱ (insert e acc) (next o))
      else .done

private lemma isReduced_restrictTree (t : DetTree V O)
    (ℱ : Set (Finset V)) (acc : Finset V) (ψ : PartialRealization V O)
    (ht : t.IsReduced ψ) : (restrictTree ℱ acc t).IsReduced ψ := by
  induction t generalizing acc ψ with
  | done => exact trivial
  | pick e next ih =>
    rw [restrictTree]
    split_ifs
    · exact ⟨ht.1, fun o ↦ ih o (insert e acc) (ψ.extend e o) (ht.2 o)⟩
    · exact trivial

private lemma union_selectedSet_restrictTree_mem
    (t : DetTree V O) (ℱ : Set (Finset V)) (acc : Finset V) (φ : V → O) (hacc : acc ∈ ℱ) :
    acc ∪ (restrictTree ℱ acc t).selectedSet φ ∈ ℱ := by
  induction t generalizing acc with
  | done => simpa [restrictTree] using hacc
  | pick e next ih =>
    rw [restrictTree]
    split_ifs with hins
    · rw [DetTree.selectedSet_pick, Finset.union_insert, ← Finset.insert_union]
      exact ih (φ e) (insert e acc) hins
    · simpa using hacc

private lemma selectedSet_restrictTree_eq_of_mem
    {ℱ : Set (Finset V)} (hℱ : IsHereditaryFamily ℱ) (t : DetTree V O) (acc : Finset V)
    (φ : V → O) (hmem : acc ∪ t.selectedSet φ ∈ ℱ) :
    (restrictTree ℱ acc t).selectedSet φ = t.selectedSet φ := by
  induction t generalizing acc with
  | done => rfl
  | pick e next ih =>
    rw [DetTree.selectedSet_pick] at hmem ⊢
    have hsub : insert e acc ⊆ acc ∪ insert e ((next (φ e)).selectedSet φ) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx_acc
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_left _ hx_acc
    have hins : insert e acc ∈ ℱ := hℱ.subset hsub hmem
    have hmem' : insert e acc ∪ (next (φ e)).selectedSet φ ∈ ℱ := by
      rwa [Finset.insert_union, ← Finset.union_insert]
    rw [restrictTree]
    split_ifs
    rw [DetTree.selectedSet_pick, ih (φ e) (insert e acc) hmem']

private noncomputable def restrictDetPolicy
    (ℱ : Set (Finset V)) (d : DetPolicy V O) : DetPolicy V O :=
  ⟨restrictTree ℱ ∅ d.tree, isReduced_restrictTree d.tree ℱ ∅ ⊥ d.reduced⟩

private lemma selectedSet_restrictDetPolicy_mem
    {ℱ : Set (Finset V)} (hℱ0 : ∅ ∈ ℱ) (d : DetPolicy V O) (φ : V → O) :
    (restrictDetPolicy ℱ d).selectedSet φ ∈ ℱ := by
  simpa [restrictDetPolicy, DetPolicy.selectedSet_def] using
    union_selectedSet_restrictTree_mem d.tree ℱ ∅ φ hℱ0

private lemma selectedSet_restrictDetPolicy_eq_of_mem
    {ℱ : Set (Finset V)} (hℱ : IsHereditaryFamily ℱ) (d : DetPolicy V O) {φ : V → O}
    (hmem : d.selectedSet φ ∈ ℱ) :
    (restrictDetPolicy ℱ d).selectedSet φ = d.selectedSet φ := by
  rw [restrictDetPolicy, DetPolicy.selectedSet_def, DetPolicy.selectedSet_def]
  exact selectedSet_restrictTree_eq_of_mem hℱ d.tree ∅ φ
    (by simpa [DetPolicy.selectedSet_def] using hmem)

/-- **Lemma `lem:5`**: if `(V, ℐ)` is an independence system, `f` is policywise submodular w.r.t.
`p` and `ℐ`, and `0 < probConsistent p ψ`, then `condUtility f ψ` is policywise submodular w.r.t.
`condPrior p ψ hψ` and `restrictIndep ℐ (Finset.univ \ ψ.dom) ψ.dom`. -/
theorem IsPolicywiseSubmodular.condUtility [Fintype V] [Fintype O]
    {f : Finset V → (V → O) → ℝ} {p : PMF (V → O)} {ℐ : Set (Finset V)}
    (hℐ : IsHereditaryFamily ℐ) (hf : IsPolicywiseSubmodular f p ℐ)
    {ψ : PartialRealization V O} (hψ : 0 < probConsistent p ψ) :
    IsPolicywiseSubmodular (Papers.arxiv_2104_01750.condUtility f ψ) (condPrior p ψ hψ)
      (restrictIndep ℐ (Finset.univ \ ψ.dom) ψ.dom) := by
  intro ψa ψb hle hψb_dom hψb_pos R hR_disj
  rcases probConsistent_pos_iff.mp hψb_pos with ⟨φ₀, hφ₀_supp, hψb_cons⟩
  rcases (mem_support_condPrior_iff p ψ hψ φ₀).mp hφ₀_supp with ⟨hφ₀_p, hψ_cons⟩
  have hψa_cons : ψa.ConsistentWith φ₀ := hψb_cons.of_le hle
  let ψa' := PartialRealization.joinConsistent ψ ψa φ₀
  let ψb' := PartialRealization.joinConsistent ψ ψb φ₀
  have hle' : ψa' ≤ ψb' := by
    refine PartialRealization.le_of_dom_subset_of_consistentWith ?_
      (PartialRealization.ofRestrict_consistentWith_self _ φ₀)
      (PartialRealization.ofRestrict_consistentWith_self _ φ₀)
    simp only [ψa', ψb', PartialRealization.dom_joinConsistent]
    exact Finset.union_subset_union_right (PartialRealization.dom_mono hle)
  rcases mem_restrictIndep_iff.mp hψb_dom with ⟨hψb_union, hψb_sub⟩
  have hψb'_dom : ψb'.dom ∈ ℐ := by
    simpa only [ψb', PartialRealization.dom_joinConsistent, Finset.union_comm] using hψb_union
  have hψb'_pos : 0 < probConsistent p ψb' :=
    probConsistent_pos_iff.mpr
      ⟨φ₀, hφ₀_p, PartialRealization.ofRestrict_consistentWith_self _ φ₀⟩
  have hR'_disj : Disjoint (R \ ψ.dom) ψb'.dom := by
    rw [PartialRealization.dom_joinConsistent, Finset.disjoint_union_right]
    exact ⟨disjoint_sdiff_self_left, hR_disj.mono_left Finset.sdiff_subset⟩
  have hfam : restrictIndep (restrictIndep ℐ (Finset.univ \ ψ.dom) ψ.dom) R ψb.dom =
      restrictIndep ℐ (R \ ψ.dom) ψb'.dom := by
    ext A
    simp only [mem_restrictIndep_iff, ψb', PartialRealization.dom_joinConsistent]
    constructor
    · rintro ⟨⟨hAℐ, hA_compl⟩, hAR⟩
      have hunion : A ∪ (ψ.dom ∪ ψb.dom) = A ∪ ψb.dom ∪ ψ.dom := by
        ext x; simp only [Finset.mem_union]; tauto
      refine ⟨hunion ▸ hAℐ, fun x hxA ↦ Finset.mem_sdiff.mpr ⟨hAR hxA, ?_⟩⟩
      exact (Finset.mem_sdiff.mp (hA_compl (Finset.mem_union_left _ hxA))).2
    · rintro ⟨hAℐ, hAR_diff⟩
      have hunion : A ∪ ψb.dom ∪ ψ.dom = A ∪ (ψ.dom ∪ ψb.dom) := by
        ext x; simp only [Finset.mem_union]; tauto
      refine ⟨⟨hunion ▸ hAℐ, Finset.union_subset (fun x hxA ↦ ?_) hψb_sub⟩,
        hAR_diff.trans Finset.sdiff_subset⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp (hAR_diff hxA)).2⟩
  let ℱ := restrictIndep ℐ (R \ ψ.dom) ψb'.dom
  have hℱ : IsHereditaryFamily ℱ := restrictIndep_isHereditaryFamily hℐ hψb'_dom
  have hm_eq : ∀ {ψ₀ ψ₀' : PartialRealization V O},
      (∀ π : AdaptivePolicy V O,
        condPolicyMarginal (Papers.arxiv_2104_01750.condUtility f ψ) (condPrior p ψ hψ) π ψ₀ =
          condPolicyMarginal f p π ψ₀') →
      condPolicyMarginal (Papers.arxiv_2104_01750.condUtility f ψ) (condPrior p ψ hψ)
        (optCondPolicy ℱ (Papers.arxiv_2104_01750.condUtility f ψ)
          (condPrior p ψ hψ) ψ₀) ψ₀ =
      condPolicyMarginal f p (optCondPolicy ℱ f p ψ₀') ψ₀' := by
    intro ψ₀ ψ₀' hπ_eq
    refine le_antisymm ?_ ?_
    · let dc := optCondDetPolicy ℱ (Papers.arxiv_2104_01750.condUtility f ψ)
        (condPrior p ψ hψ) ψ₀
      let dc' := restrictDetPolicy ℱ dc
      have hdc_feas := optCondPolicy_isFeasible hℱ.empty_mem
        (Papers.arxiv_2104_01750.condUtility f ψ) (condPrior p ψ hψ) ψ₀
      have hdc'_eq :
          condPolicyMarginal (Papers.arxiv_2104_01750.condUtility f ψ) (condPrior p ψ hψ)
            (AdaptivePolicy.ofDet dc) ψ₀ =
          condPolicyMarginal (Papers.arxiv_2104_01750.condUtility f ψ) (condPrior p ψ hψ)
            (AdaptivePolicy.ofDet dc') ψ₀ := by
        rw [condPolicyMarginal_ofDet, condPolicyMarginal_ofDet]
        congr 1
        refine Finset.sum_congr rfl fun φ _ ↦ ?_
        by_cases hcons : ψ₀.ConsistentWith φ
        · by_cases hsupp : φ ∈ (condPrior p ψ hψ).support
          · have hmem : dc.selectedSet φ ∈ ℱ := by
              refine hdc_feas dc ?_ φ hsupp
              rw [optCondPolicy_def, AdaptivePolicy.law_ofDet, PMF.support_pure,
                Set.mem_singleton_iff]
            have hsel : dc'.selectedSet φ = dc.selectedSet φ :=
              selectedSet_restrictDetPolicy_eq_of_mem hℱ dc hmem
            simp only [hcons, ↓reduceIte, hsel]
          · have hz : condPrior p ψ hψ φ = 0 := by
              rwa [PMF.mem_support_iff, not_not] at hsupp
            simp only [hcons, ↓reduceIte, hz, ENNReal.toReal_zero, zero_mul]
        · simp only [hcons, ↓reduceIte]
      have hdc'_feas : (AdaptivePolicy.ofDet dc').IsFeasiblePolicy ℱ p := by
        intro d hd φ _
        rw [AdaptivePolicy.law_ofDet, PMF.support_pure, Set.mem_singleton_iff] at hd
        subst hd
        exact selectedSet_restrictDetPolicy_mem hℱ.empty_mem dc φ
      rw [optCondPolicy_def]
      change condPolicyMarginal (Papers.arxiv_2104_01750.condUtility f ψ) (condPrior p ψ hψ)
        (AdaptivePolicy.ofDet dc) ψ₀ ≤ _
      rw [hdc'_eq, hπ_eq]
      exact condPolicyMarginal_le_optCondPolicy hℱ.empty_mem f p ψ₀' hdc'_feas
    · have hfeas_p := optCondPolicy_isFeasible hℱ.empty_mem f p ψ₀'
      have hfeas_c : (optCondPolicy ℱ f p ψ₀').IsFeasiblePolicy ℱ (condPrior p ψ hψ) :=
        fun d hd φ hφ ↦ hfeas_p d hd φ ((mem_support_condPrior_iff p ψ hψ φ).mp hφ).1
      rw [← hπ_eq]
      exact condPolicyMarginal_le_optCondPolicy hℱ.empty_mem
        (Papers.arxiv_2104_01750.condUtility f ψ) (condPrior p ψ hψ) ψ₀ hfeas_c
  rw [hfam]
  rw [hm_eq (fun π ↦ condPolicyMarginal_condUtility_joinConsistent f p hψ hψ_cons hψb_cons π),
    hm_eq (fun π ↦ condPolicyMarginal_condUtility_joinConsistent f p hψ hψ_cons hψa_cons π)]
  exact hf hle' hψb'_dom hψb'_pos hR'_disj

end CondUtility

/-! ### Branching policy `\pi_T` and Lemma `lem:1` -/

section SampledBranchPolicy
variable {V O : Type*} [Fintype V] [Fintype O] [DecidableEq V]

omit [Fintype V] [Fintype O] in
private noncomputable def pruneLocal (ψ : PartialRealization V O) : DetTree V O → DetTree V O
  | .done => .done
  | .pick e next => by
      classical
      exact if h : e ∈ ψ.dom then pruneLocal ψ (next (ψ.val ⟨e, h⟩))
        else .pick e (fun o ↦ pruneLocal (ψ.extend e o) (next o))

omit [Fintype V] [Fintype O] in
private lemma pruneLocal_pick_of_mem {ψ : PartialRealization V O} {e : V} (he : e ∈ ψ.dom)
    (next : O → DetTree V O) :
    pruneLocal ψ (.pick e next) = pruneLocal ψ (next (ψ.val ⟨e, he⟩)) := by
  classical
  change (if h : e ∈ ψ.dom then pruneLocal ψ (next (ψ.val ⟨e, h⟩)) else _) = _
  simp only [he, ↓reduceDIte]

omit [Fintype V] [Fintype O] in
private lemma pruneLocal_pick_of_notMem {ψ : PartialRealization V O} {e : V} (he : e ∉ ψ.dom)
    (next : O → DetTree V O) :
    pruneLocal ψ (.pick e next) = .pick e (fun o ↦ pruneLocal (ψ.extend e o) (next o)) := by
  classical
  change (if h : e ∈ ψ.dom then pruneLocal ψ (next (ψ.val ⟨e, h⟩)) else _) = _
  simp only [he, ↓reduceDIte]

omit [Fintype V] [Fintype O] in
private lemma isReduced_pruneLocal (ψ : PartialRealization V O) (t : DetTree V O) :
    (pruneLocal ψ t).IsReduced ψ := by
  induction t generalizing ψ with
  | done => exact trivial
  | pick e next ih =>
    by_cases he : e ∈ ψ.dom
    · rw [pruneLocal_pick_of_mem he]; exact ih (ψ.val ⟨e, he⟩) ψ
    · rw [pruneLocal_pick_of_notMem he]; exact ⟨he, fun o ↦ ih o (ψ.extend e o)⟩

/-- Policy `\pi_T` from Theorem `thm:1`: if `s ∈ T`, first pick `s` and then run the optimal
`\mathcal{I}^{T \setminus \{s\}}_{\{s\}}`-restricted policy conditioned on `(s, \Phi(s))`; if
`s ∉ T`, run the optimal `\mathcal{I}^T_{\{s\}}`-restricted policy from `⊥`. -/
noncomputable def sampledBranchDetPolicy (ℐ : Set (Finset V))
    (f : Finset V → (V → O) → ℝ) (p : PMF (V → O)) (s : V) (T : Finset V) :
    DetPolicy V O :=
  if s ∈ T then
    ⟨DetTree.pick s (fun o ↦
      pruneLocal ((⊥ : PartialRealization V O).extend s o)
        (optCondDetPolicy (restrictIndep ℐ (T.erase s) {s}) f p
          ((⊥ : PartialRealization V O).extend s o)).tree),
      ⟨Finset.notMem_empty s, fun _ ↦ isReduced_pruneLocal _ _⟩⟩
  else
    optCondDetPolicy (restrictIndep ℐ T {s}) f p ⊥

/-- Randomized wrapper for `sampledBranchDetPolicy`. -/
noncomputable def sampledBranchPolicy (ℐ : Set (Finset V))
    (f : Finset V → (V → O) → ℝ) (p : PMF (V → O)) (s : V) (T : Finset V) :
    AdaptivePolicy V O :=
  AdaptivePolicy.ofDet (sampledBranchDetPolicy ℐ f p s T)

/-- Definitional formula for `sampledBranchPolicy`. -/
theorem sampledBranchPolicy_def (ℐ : Set (Finset V))
    (f : Finset V → (V → O) → ℝ) (p : PMF (V → O)) (s : V) (T : Finset V) :
    sampledBranchPolicy ℐ f p s T =
      AdaptivePolicy.ofDet (sampledBranchDetPolicy ℐ f p s T) := by
  unfold sampledBranchPolicy
  rfl

omit [Fintype V] [Fintype O] in
private lemma dom_union_selectedSet_prune_local (t : DetTree V O)
    {ψ : PartialRealization V O} {φ : V → O} (hψ : ψ.ConsistentWith φ) :
    ψ.dom ∪ (pruneLocal ψ t).selectedSet φ = ψ.dom ∪ t.selectedSet φ := by
  induction t generalizing ψ with
  | done => simp [pruneLocal]
  | pick e next ih =>
    by_cases he : e ∈ ψ.dom
    · have hval : ψ.val ⟨e, he⟩ = φ e := hψ ⟨e, he⟩
      rw [pruneLocal_pick_of_mem he, hval, ih (φ e) hψ, DetTree.selectedSet_pick,
        Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left _ he)]
    · have hext : (ψ.extend e (φ e)).ConsistentWith φ :=
        (PartialRealization.extend_consistentWith_iff he).mpr ⟨hψ, rfl⟩
      have step := ih (φ e) hext
      rw [PartialRealization.dom_extend] at step
      rw [pruneLocal_pick_of_notMem he, DetTree.selectedSet_pick, DetTree.selectedSet_pick,
        Finset.union_insert, Finset.union_insert, ← Finset.insert_union, step, Finset.insert_union]

omit [Fintype V] [Fintype O] in
private lemma selectedSet_prune_extend_bot (t : DetTree V O) (s : V) (φ : V → O) :
    insert s ((pruneLocal ((⊥ : PartialRealization V O).extend s (φ s)) t).selectedSet φ) =
      insert s (t.selectedSet φ) := by
  let ψs := (⊥ : PartialRealization V O).extend s (φ s)
  have hcons : ψs.ConsistentWith φ :=
    (PartialRealization.extend_consistentWith_iff (Finset.notMem_empty s)).mpr
      ⟨PartialRealization.bot_consistentWith φ, rfl⟩
  have hdom : ψs.dom = {s} := by
    simp [ψs]
  have hunion : {s} ∪ (pruneLocal ψs t).selectedSet φ = {s} ∪ t.selectedSet φ := by
    rw [← hdom]
    exact dom_union_selectedSet_prune_local t hcons
  simpa only [Finset.singleton_union] using hunion

/-- **Lemma `lem:1`**: when `(V, ℐ)` is an independence system and `{s} ∈ ℐ`,
`sampledBranchPolicy ℐ f p s T` is a feasible `\mathcal{I}^T_\emptyset`-restricted policy. -/
theorem sampledBranchPolicy_isRestrictedPolicy {ℐ : Set (Finset V)}
    (hℐ : IsHereditaryFamily ℐ) (f : Finset V → (V → O) → ℝ) (p : PMF (V → O))
    {s : V} (hs : {s} ∈ ℐ) (T : Finset V) :
    IsRestrictedPolicy ℐ T ∅ p (sampledBranchPolicy ℐ f p s T) := by
  intro d hd φ hφ
  rw [sampledBranchPolicy_def, AdaptivePolicy.law_ofDet, PMF.support_pure,
    Set.mem_singleton_iff] at hd
  subst hd
  by_cases hsT : s ∈ T
  · simp only [sampledBranchDetPolicy, hsT, ↓reduceIte, DetPolicy.selectedSet_def,
      DetTree.selectedSet_pick]
    rw [selectedSet_prune_extend_bot]
    have h0 : ∅ ∈ restrictIndep ℐ (T.erase s) {s} := by
      simp [mem_restrictIndep_iff, hs]
    have hfeas : (optCondPolicy (restrictIndep ℐ (T.erase s) {s}) f p
        ((⊥ : PartialRealization V O).extend s (φ s))).IsFeasiblePolicy
          (restrictIndep ℐ (T.erase s) {s}) p :=
      optCondPolicy_isFeasible h0 f p _
    have hmem : (optCondDetPolicy (restrictIndep ℐ (T.erase s) {s}) f p
        ((⊥ : PartialRealization V O).extend s (φ s))).selectedSet φ ∈
          restrictIndep ℐ (T.erase s) {s} := by
      refine hfeas _ ?_ φ hφ
      rw [optCondPolicy_def, AdaptivePolicy.law_ofDet, PMF.support_pure, Set.mem_singleton_iff]
    rcases mem_restrictIndep_iff.mp hmem with ⟨hAℐ, hAT⟩
    rw [DetPolicy.selectedSet_def] at hAℐ hAT
    refine mem_restrictIndep_iff.mpr ⟨?_, ?_⟩
    · simpa [Finset.union_empty, Finset.union_comm, Finset.singleton_union] using hAℐ
    · exact Finset.insert_subset hsT (hAT.trans (Finset.erase_subset s T))
  · simp only [sampledBranchDetPolicy, hsT, ↓reduceIte]
    have h0 : ∅ ∈ restrictIndep ℐ T {s} := by
      simp [mem_restrictIndep_iff, hs]
    have hfeas := optCondPolicy_isFeasible h0 f p ⊥
    have hmem : (optCondDetPolicy (restrictIndep ℐ T {s}) f p ⊥).selectedSet φ ∈
        restrictIndep ℐ T {s} := by
      refine hfeas _ ?_ φ hφ
      rw [optCondPolicy_def, AdaptivePolicy.law_ofDet, PMF.support_pure, Set.mem_singleton_iff]
    exact restrictIndep_mono_left hℐ (Finset.empty_subset {s}) hmem

end SampledBranchPolicy

/-! ### Theorem `thm:1`: inductive sampling lower bound -/

section TheoremOne
variable {V O : Type*} [Fintype V] [Fintype O] [DecidableEq V]

omit [Fintype V] [Fintype O] [DecidableEq V] in
private lemma isReduced_of_dom_subset :
    ∀ {t : DetTree V O} {ψ₁ ψ₂ : PartialRealization V O},
      ψ₁.dom ⊆ ψ₂.dom → t.IsReduced ψ₂ → t.IsReduced ψ₁
  | .done, _, _, _, _ => trivial
  | .pick e next, ψ₁, ψ₂, hsub, ⟨he, hnext⟩ => by
      refine ⟨fun hm ↦ he (hsub hm), fun o ↦ isReduced_of_dom_subset ?_ (hnext o)⟩
      intro x hx
      rw [PartialRealization.mem_dom_extend_iff] at hx ⊢
      exact hx.imp_right fun h ↦ hsub h

omit [Fintype V] [Fintype O] [DecidableEq V] in
private lemma notMem_selectedSet_of_isReduced :
    ∀ {t : DetTree V O} {ψ : PartialRealization V O} {x : V} {φ : V → O},
      t.IsReduced ψ → x ∈ ψ.dom → x ∉ t.selectedSet φ
  | .done, _, _, _, _, _ => by simp
  | .pick e next, ψ, x, φ, ⟨he, hnext⟩, hx => by
      rw [DetTree.mem_selectedSet_pick_iff]
      rintro (rfl | hrec)
      · exact he hx
      · have hx' : x ∈ (ψ.extend e (φ e)).dom :=
          PartialRealization.mem_dom_extend_iff.mpr (Or.inr hx)
        exact notMem_selectedSet_of_isReduced (hnext (φ e)) hx' hrec

omit [Fintype O] in
private lemma restrictIndep_singleton_compl_eq (ℐ : Set (Finset V)) (s : V) (T : Finset V) :
    restrictIndep (restrictIndep ℐ (Finset.univ.erase s) {s}) T ∅ =
      restrictIndep ℐ (T.erase s) {s} := by
  ext A
  simp only [mem_restrictIndep_iff, Finset.union_empty]
  constructor
  · rintro ⟨⟨hAℐ, hA_erase⟩, hAT⟩
    exact ⟨hAℐ, Finset.subset_erase.mpr ⟨hAT, fun hsA ↦ (Finset.mem_erase.mp (hA_erase hsA)).1 rfl⟩⟩
  · rintro ⟨hAℐ, hAT_erase⟩
    refine ⟨⟨hAℐ, fun x hx ↦ Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp (hAT_erase hx)).1, Finset.mem_univ x⟩⟩,
      hAT_erase.trans (Finset.erase_subset s T)⟩

private lemma condPolicyMarginal_eq_condUtility (f : Finset V → (V → O) → ℝ)
    (p : PMF (V → O)) (π : AdaptivePolicy V O) (ψ : PartialRealization V O)
    (hψ : 0 < probConsistent p ψ) :
    condPolicyMarginal f p π ψ =
      π.expectedUtility (condUtility f ψ) (condPrior p ψ hψ) := by
  rw [condPolicyMarginal_eq_condPrior f p π ψ hψ]
  congr 1
  funext S φ
  rw [condUtility_def, Finset.union_comm]

private lemma optCondPolicy_condUtility_eq {ℐ : Set (Finset V)} (hℐ : IsHereditaryFamily ℐ)
    (f : Finset V → (V → O) → ℝ) (p : PMF (V → O)) {s : V} (hs : {s} ∈ ℐ) (T : Finset V)
    (o : O) (ho : 0 < probConsistent p ((⊥ : PartialRealization V O).extend s o)) :
    (optCondPolicy (restrictIndep (restrictIndep ℐ (Finset.univ.erase s) {s}) T ∅)
        (condUtility f ((⊥ : PartialRealization V O).extend s o))
        (condPrior p ((⊥ : PartialRealization V O).extend s o) ho) ⊥).expectedUtility
          (condUtility f ((⊥ : PartialRealization V O).extend s o))
          (condPrior p ((⊥ : PartialRealization V O).extend s o) ho) =
      condPolicyMarginal f p (optCondPolicy (restrictIndep ℐ (T.erase s) {s}) f p
        ((⊥ : PartialRealization V O).extend s o))
        ((⊥ : PartialRealization V O).extend s o) := by
  let ψo := (⊥ : PartialRealization V O).extend s o
  let ℱ := restrictIndep ℐ (T.erase s) {s}
  have hℱ : IsHereditaryFamily ℱ := restrictIndep_isHereditaryFamily hℐ hs
  rw [restrictIndep_singleton_compl_eq ℐ s T]
  refine le_antisymm ?_ ?_
  · let dc := optCondDetPolicy ℱ (condUtility f ψo) (condPrior p ψo ho) ⊥
    let dc' := restrictDetPolicy ℱ dc
    have hdc_feas := optCondPolicy_isFeasible hℱ.empty_mem (condUtility f ψo) (condPrior p ψo ho) ⊥
    have hdc'_eq :
        (AdaptivePolicy.ofDet dc).expectedUtility (condUtility f ψo) (condPrior p ψo ho) =
        (AdaptivePolicy.ofDet dc').expectedUtility (condUtility f ψo) (condPrior p ψo ho) := by
      rw [AdaptivePolicy.expectedUtility_ofDet, AdaptivePolicy.expectedUtility_ofDet]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      by_cases hsupp : φ ∈ (condPrior p ψo ho).support
      · have hmem : dc.selectedSet φ ∈ ℱ := by
          refine hdc_feas dc ?_ φ hsupp
          rw [optCondPolicy_def, AdaptivePolicy.law_ofDet, PMF.support_pure,
            Set.mem_singleton_iff]
        rw [selectedSet_restrictDetPolicy_eq_of_mem hℱ dc hmem]
      · have hz : condPrior p ψo ho φ = 0 := by rwa [PMF.mem_support_iff, not_not] at hsupp
        simp [hz]
    have hdc'_feas : (AdaptivePolicy.ofDet dc').IsFeasiblePolicy ℱ p := by
      intro d hd φ _
      rw [AdaptivePolicy.law_ofDet, PMF.support_pure, Set.mem_singleton_iff] at hd
      subst hd
      exact selectedSet_restrictDetPolicy_mem hℱ.empty_mem dc φ
    rw [optCondPolicy_def]
    change (AdaptivePolicy.ofDet dc).expectedUtility (condUtility f ψo) (condPrior p ψo ho) ≤ _
    rw [hdc'_eq, ← condPolicyMarginal_eq_condUtility f p (AdaptivePolicy.ofDet dc') ψo ho]
    exact condPolicyMarginal_le_optCondPolicy hℱ.empty_mem f p ψo hdc'_feas
  · have hfeas_p := optCondPolicy_isFeasible hℱ.empty_mem f p ψo
    have hfeas_c : (optCondPolicy ℱ f p ψo).IsFeasiblePolicy ℱ (condPrior p ψo ho) :=
      fun d hd φ hφ ↦ hfeas_p d hd φ ((mem_support_condPrior_iff p ψo ho φ).mp hφ).1
    rw [condPolicyMarginal_eq_condUtility f p (optCondPolicy ℱ f p ψo) ψo ho]
    exact expectedUtility_le_optCondPolicy_bot hℱ.empty_mem (condUtility f ψo)
      (condPrior p ψo ho) hfeas_c

private lemma sum_extend_bot_partition (s : V) (g : O → (V → O) → ℝ) :
    (∑ φ : V → O, g (φ s) φ) =
      ∑ o : O, ∑ φ : V → O,
        if ((⊥ : PartialRealization V O).extend s o).ConsistentWith φ then g o φ else 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  have hiff : ∀ o : O,
      ((⊥ : PartialRealization V O).extend s o).ConsistentWith φ ↔ φ s = o := by
    intro o
    rw [PartialRealization.extend_consistentWith_iff (Finset.notMem_empty s)]
    simp
  have hite : ∀ o : O,
      (if ((⊥ : PartialRealization V O).extend s o).ConsistentWith φ then g o φ else 0) =
        if o = φ s then g (φ s) φ else 0 := by
    intro o
    by_cases ho : o = φ s
    · subst ho
      have hc := (hiff (φ s)).mpr rfl
      simp only [hc, ↓reduceIte]
    · have hnc : ¬ ((⊥ : PartialRealization V O).extend s o).ConsistentWith φ :=
        fun hc ↦ ho ((hiff o).mp hc).symm
      simp only [hnc, ho, ↓reduceIte]
  simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma expectedUtility_sampledBranchPolicy_of_mem {ℐ : Set (Finset V)}
    (hℐ : IsHereditaryFamily ℐ) (f : Finset V → (V → O) → ℝ) (p : PMF (V → O))
    {s : V} (hs : {s} ∈ ℐ) {T : Finset V} (hsT : s ∈ T) :
    (sampledBranchPolicy ℐ f p s T).expectedUtility f p =
      emptyExpected f p + condMarginal f p s ⊥ +
        ∑ o : O, if ho : 0 < probConsistent p ((⊥ : PartialRealization V O).extend s o) then
          probConsistent p ((⊥ : PartialRealization V O).extend s o) *
            (optCondPolicy (restrictIndep (restrictIndep ℐ (Finset.univ.erase s) {s}) T ∅)
              (condUtility f ((⊥ : PartialRealization V O).extend s o))
              (condPrior p ((⊥ : PartialRealization V O).extend s o) ho) ⊥).expectedUtility
                (condUtility f ((⊥ : PartialRealization V O).extend s o))
                (condPrior p ((⊥ : PartialRealization V O).extend s o) ho)
        else 0 := by
  classical
  let ψs : O → PartialRealization V O := fun o ↦ (⊥ : PartialRealization V O).extend s o
  let dsub : O → DetPolicy V O := fun o ↦
    optCondDetPolicy (restrictIndep ℐ (T.erase s) {s}) f p (ψs o)
  have hsel : ∀ φ : V → O,
      (sampledBranchDetPolicy ℐ f p s T).selectedSet φ =
        insert s ((dsub (φ s)).selectedSet φ) := by
    intro φ
    unfold sampledBranchDetPolicy
    simp only [hsT, ↓reduceIte, DetPolicy.selectedSet_def, DetTree.selectedSet_pick]
    exact selectedSet_prune_extend_bot (dsub (φ s)).tree s φ
  have hexp : (sampledBranchPolicy ℐ f p s T).expectedUtility f p =
      (∑ φ : V → O, (p φ).toReal * f ∅ φ) +
      (∑ φ : V → O, (p φ).toReal * (f {s} φ - f ∅ φ)) +
      (∑ φ : V → O, (p φ).toReal *
        (f (insert s ((dsub (φ s)).selectedSet φ)) φ - f {s} φ)) := by
    rw [sampledBranchPolicy_def, AdaptivePolicy.expectedUtility_ofDet,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [hsel φ]
    ring
  have h1 : (∑ φ : V → O, (p φ).toReal * f ∅ φ) = emptyExpected f p :=
    (emptyExpected_def f p).symm
  have h2 : (∑ φ : V → O, (p φ).toReal * (f {s} φ - f ∅ φ)) = condMarginal f p s ⊥ := by
    rw [condMarginal_bot, singletonExpected_def, emptyExpected_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun φ _ ↦ by ring
  have h3 : (∑ φ : V → O, (p φ).toReal *
      (f (insert s ((dsub (φ s)).selectedSet φ)) φ - f {s} φ)) =
      ∑ o : O, if ho : 0 < probConsistent p (ψs o) then
        probConsistent p (ψs o) *
          (optCondPolicy (restrictIndep (restrictIndep ℐ (Finset.univ.erase s) {s}) T ∅)
            (condUtility f (ψs o)) (condPrior p (ψs o) ho) ⊥).expectedUtility
              (condUtility f (ψs o)) (condPrior p (ψs o) ho)
      else 0 := by
    rw [sum_extend_bot_partition s
      (fun o φ ↦ (p φ).toReal * (f (insert s ((dsub o).selectedSet φ)) φ - f {s} φ))]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    have hdom : (ψs o).dom = {s} := by simp [ψs]
    have hmul : (∑ φ : V → O, if (ψs o).ConsistentWith φ then
        (p φ).toReal * (f (insert s ((dsub o).selectedSet φ)) φ - f {s} φ) else 0) =
        probConsistent p (ψs o) *
          condPolicyMarginal f p (AdaptivePolicy.ofDet (dsub o)) (ψs o) := by
      rw [probConsistent_mul_condPolicyMarginal]
      have hlaw : ∀ d' : DetPolicy V O,
          ((AdaptivePolicy.ofDet (dsub o)).law d').toReal *
            (∑ φ : V → O, if (ψs o).ConsistentWith φ then
              (p φ).toReal * (f ((ψs o).dom ∪ d'.selectedSet φ) φ - f (ψs o).dom φ) else 0) =
          if d' = dsub o then
            ∑ φ : V → O, if (ψs o).ConsistentWith φ then
              (p φ).toReal * (f (insert s ((dsub o).selectedSet φ)) φ - f {s} φ) else 0
          else 0 := fun d' ↦ by
        by_cases hd : d' = dsub o
        · subst hd
          simp [AdaptivePolicy.law_ofDet, hdom, Finset.singleton_union]
        · simp [AdaptivePolicy.law_ofDet, PMF.pure_apply, hd]
      simp only [hlaw, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hmul]
    by_cases ho : 0 < probConsistent p (ψs o)
    · simp only [ho, ↓reduceDIte]
      rw [optCondPolicy_condUtility_eq hℐ f p hs T o ho, optCondPolicy_def]
    · have hz : probConsistent p (ψs o) = 0 :=
        le_antisymm (not_lt.mp ho) (probConsistent_nonneg p (ψs o))
      simp only [hz, lt_irrefl, ↓reduceDIte, zero_mul]
  rw [hexp, h1, h2, h3]

private lemma expectedUtility_sampledBranchPolicy_of_notMem {ℐ : Set (Finset V)}
    (hℐ : IsHereditaryFamily ℐ) {f : Finset V → (V → O) → ℝ} {p : PMF (V → O)}
    (hf : IsPolicywiseSubmodular f p ℐ) {s : V} (hs : {s} ∈ ℐ)
    {T : Finset V} (hsT : s ∉ T) :
    emptyExpected f p +
      ∑ o : O, (if ho : 0 < probConsistent p ((⊥ : PartialRealization V O).extend s o) then
        probConsistent p ((⊥ : PartialRealization V O).extend s o) *
          (optCondPolicy (restrictIndep (restrictIndep ℐ (Finset.univ.erase s) {s}) T ∅)
            (condUtility f ((⊥ : PartialRealization V O).extend s o))
            (condPrior p ((⊥ : PartialRealization V O).extend s o) ho) ⊥).expectedUtility
              (condUtility f ((⊥ : PartialRealization V O).extend s o))
              (condPrior p ((⊥ : PartialRealization V O).extend s o) ho)
      else 0) ≤
    (sampledBranchPolicy ℐ f p s T).expectedUtility f p := by
  let ψs : O → PartialRealization V O := fun o ↦ (⊥ : PartialRealization V O).extend s o
  rw [sampledBranchPolicy_def]
  unfold sampledBranchDetPolicy
  simp only [hsT, ↓reduceIte]
  rw [← optCondPolicy_def, ← sub_add_cancel
      ((optCondPolicy (restrictIndep ℐ T {s}) f p ⊥).expectedUtility f p) (emptyExpected f p),
    ← condPolicyMarginal_bot, add_comm]
  refine add_le_add_left ?_ _
  have hsum1 : ∑ o : O, probConsistent p (ψs o) = 1 := by
    simpa [probConsistent_bot] using sum_probConsistent_extend p (ψ := ⊥) (Finset.notMem_empty s)
  have hbound : ∑ o : O, (if ho : 0 < probConsistent p (ψs o) then
        probConsistent p (ψs o) *
          (optCondPolicy (restrictIndep (restrictIndep ℐ (Finset.univ.erase s) {s}) T ∅)
            (condUtility f (ψs o)) (condPrior p (ψs o) ho) ⊥).expectedUtility
              (condUtility f (ψs o)) (condPrior p (ψs o) ho)
      else 0) ≤
      ∑ o : O, probConsistent p (ψs o) *
        condPolicyMarginal f p (optCondPolicy (restrictIndep ℐ T {s}) f p ⊥) ⊥ := by
    refine Finset.sum_le_sum fun o _ ↦ ?_
    by_cases ho : 0 < probConsistent p (ψs o)
    · simp only [ho, ↓reduceDIte]
      rw [optCondPolicy_condUtility_eq hℐ f p hs T o ho, Finset.erase_eq_of_notMem hsT]
      have hdom : (ψs o).dom = {s} := by simp [ψs]
      have hdom_mem : (ψs o).dom ∈ ℐ := hdom ▸ hs
      have hdisj : Disjoint T (ψs o).dom := hdom ▸ Finset.disjoint_singleton_right.mpr hsT
      have hpw := hf (bot_le : ⊥ ≤ ψs o) hdom_mem ho hdisj
      rw [hdom] at hpw
      exact mul_le_mul_of_nonneg_left hpw ho.le
    · have hz : probConsistent p (ψs o) = 0 :=
        le_antisymm (not_lt.mp ho) (probConsistent_nonneg p (ψs o))
      simp only [hz, lt_irrefl, ↓reduceDIte, zero_mul, le_rfl]
  refine hbound.trans_eq ?_
  rw [← Finset.sum_mul, hsum1, one_mul]

private lemma thm1_expectedSampleOptUtility_ge_aux {𝒟 : PMF (Finset V)} {r : ℝ}
    (hr0 : 0 ≤ r) (h𝒟 : HasExactSamplingRate 𝒟 r) :
    ∀ (l : ℕ) (ℐ : Set (Finset V)) (f : Finset V → (V → O) → ℝ) (p : PMF (V → O)),
      upperRank ℐ ≤ l → IsHereditaryFamily ℐ → IsPolicywiseSubmodular f p ℐ →
      (1 - r) * emptyExpected f p + r * optFullUtility ℐ f p ≤
        expectedSampleOptUtility ℐ f p 𝒟 := by
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro ℐ f p hrank hℐ hf
    by_cases hr0_rank : upperRank ℐ = 0
    · have hall : ∀ I ∈ ℐ, I = ∅ := (upperRank_eq_zero_iff hℐ.empty_mem).mp hr0_rank
      have hfull : optFullUtility ℐ f p = emptyExpected f p := by
        rw [optFullUtility_def, restrictIndep_univ_empty, AdaptivePolicy.expectedUtility_def,
          emptyExpected_def]
        have hfeas := optCondPolicy_isFeasible hℐ.empty_mem f p ⊥
        have hsum_d : ∀ d : DetPolicy V O,
            ((optCondPolicy ℐ f p ⊥).law d).toReal *
              (∑ φ : V → O, (p φ).toReal * f (d.selectedSet φ) φ) =
            ((optCondPolicy ℐ f p ⊥).law d).toReal *
              (∑ φ : V → O, (p φ).toReal * f ∅ φ) := by
          intro d
          by_cases hd : d ∈ (optCondPolicy ℐ f p ⊥).law.support
          · congr 1
            refine Finset.sum_congr rfl fun φ _ ↦ ?_
            by_cases hφ : φ ∈ p.support
            · rw [hall _ (hfeas d hd φ hφ)]
            · have hz : p φ = 0 := by rwa [PMF.mem_support_iff, not_not] at hφ
              simp [hz]
          · have hz : (optCondPolicy ℐ f p ⊥).law d = 0 := by
              rwa [PMF.mem_support_iff, not_not] at hd
            simp [hz]
        simp_rw [hsum_d, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      have hsamp : expectedSampleOptUtility ℐ f p 𝒟 = emptyExpected f p := by
        rw [expectedSampleOptUtility_def]
        have hterm : ∀ T : Finset V,
            (optCondPolicy (restrictIndep ℐ T ∅) f p ⊥).expectedUtility f p =
              emptyExpected f p := by
          intro T
          have h0 : ∅ ∈ restrictIndep ℐ T ∅ := by simp [mem_restrictIndep_iff, hℐ.empty_mem]
          have hfeas := optCondPolicy_isFeasible h0 f p ⊥
          rw [AdaptivePolicy.expectedUtility_def, emptyExpected_def]
          have hsum_d : ∀ d : DetPolicy V O,
              ((optCondPolicy (restrictIndep ℐ T ∅) f p ⊥).law d).toReal *
                (∑ φ : V → O, (p φ).toReal * f (d.selectedSet φ) φ) =
              ((optCondPolicy (restrictIndep ℐ T ∅) f p ⊥).law d).toReal *
                (∑ φ : V → O, (p φ).toReal * f ∅ φ) := by
            intro d
            by_cases hd : d ∈ (optCondPolicy (restrictIndep ℐ T ∅) f p ⊥).law.support
            · congr 1
              refine Finset.sum_congr rfl fun φ _ ↦ ?_
              by_cases hφ : φ ∈ p.support
              · rw [hall _ (restrictIndep_subset hℐ T ∅ (hfeas d hd φ hφ))]
              · have hz : p φ = 0 := by rwa [PMF.mem_support_iff, not_not] at hφ
                simp [hz]
            · have hz : (optCondPolicy (restrictIndep ℐ T ∅) f p ⊥).law d = 0 := by
                rwa [PMF.mem_support_iff, not_not] at hd
              simp [hz]
          simp_rw [hsum_d, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        simp_rw [hterm, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      rw [hfull, hsamp]
      linarith
    · have hrank_pos : 0 < upperRank ℐ := Nat.pos_of_ne_zero hr0_rank
      let d_opt := optCondDetPolicy (restrictIndep ℐ Finset.univ ∅) f p ⊥
      cases htree : d_opt.tree with
      | done =>
        have hfull : optFullUtility ℐ f p = emptyExpected f p := by
          rw [optFullUtility_def, optCondPolicy_def]
          change (AdaptivePolicy.ofDet d_opt).expectedUtility f p = emptyExpected f p
          rw [AdaptivePolicy.expectedUtility_ofDet, emptyExpected_def]
          refine Finset.sum_congr rfl fun φ _ ↦ ?_
          have hsel : d_opt.selectedSet φ = ∅ := by
            rw [DetPolicy.selectedSet_def, htree, DetTree.selectedSet_done]
          rw [hsel]
        have hsamp : emptyExpected f p ≤ expectedSampleOptUtility ℐ f p 𝒟 := by
          rw [expectedSampleOptUtility_def]
          calc
            emptyExpected f p = ∑ T : Finset V, (𝒟 T).toReal * emptyExpected f p := by
              rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
            _ ≤ ∑ T : Finset V, (𝒟 T).toReal *
                (optCondPolicy (restrictIndep ℐ T ∅) f p ⊥).expectedUtility f p := by
              refine Finset.sum_le_sum fun T _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              have h0 : ∅ ∈ restrictIndep ℐ T ∅ := by simp [mem_restrictIndep_iff, hℐ.empty_mem]
              have hdone : (AdaptivePolicy.done : AdaptivePolicy V O).IsFeasiblePolicy
                  (restrictIndep ℐ T ∅) p := by
                intro d hd φ _
                have hd_eq : (AdaptivePolicy.done : AdaptivePolicy V O) =
                    AdaptivePolicy.ofDet DetPolicy.done := rfl
                rw [hd_eq, AdaptivePolicy.law_ofDet, PMF.support_pure,
                  Set.mem_singleton_iff] at hd
                subst hd
                simpa using h0
              simpa [AdaptivePolicy.expectedUtility_done] using
                expectedUtility_le_optCondPolicy_bot h0 f p hdone
        rw [hfull]
        linarith
      | pick s next =>
        have hsupp_ne : p.support.Nonempty := by
          by_contra hne
          rw [Set.not_nonempty_iff_eq_empty] at hne
          have hsum0 : ∑ φ : V → O, (p φ).toReal = 0 := by
            refine Finset.sum_eq_zero fun φ _ ↦ ?_
            have hnot : φ ∉ p.support := by
              rw [hne]
              exact Set.notMem_empty φ
            rw [PMF.mem_support_iff, not_not] at hnot
            simp [hnot]
          linarith [PMF.sum_toReal_eq_one p]
        obtain ⟨φ₀, hφ₀⟩ := hsupp_ne
        have hfeas_full := optCondPolicy_isFeasible
          (by simp [hℐ.empty_mem] : ∅ ∈ restrictIndep ℐ Finset.univ ∅) f p ⊥
        have hmem_φ₀ : d_opt.selectedSet φ₀ ∈ restrictIndep ℐ Finset.univ ∅ := by
          refine hfeas_full d_opt ?_ φ₀ hφ₀
          rw [optCondPolicy_def, AdaptivePolicy.law_ofDet, PMF.support_pure,
            Set.mem_singleton_iff]
        rw [restrictIndep_univ_empty] at hmem_φ₀
        have hs_mem_sel : s ∈ d_opt.selectedSet φ₀ := by
          rw [DetPolicy.selectedSet_def, htree, DetTree.mem_selectedSet_pick_iff]
          exact Or.inl rfl
        have hs : {s} ∈ ℐ := hℐ.subset (Finset.singleton_subset_iff.mpr hs_mem_sel) hmem_φ₀
        let ℐ' := restrictIndep ℐ (Finset.univ.erase s) {s}
        have hℐ' : IsHereditaryFamily ℐ' :=
          restrictIndep_singleton_compl_isHereditaryFamily hℐ hs
        have hrank' : upperRank ℐ' < upperRank ℐ :=
          upperRank_restrictIndep_singleton_compl_lt hℐ hrank_pos hs
        have hrank'_le : upperRank ℐ' ≤ upperRank ℐ - 1 := Nat.le_pred_of_lt hrank'
        have hlt_l : upperRank ℐ - 1 < l := by omega
        let ψs : O → PartialRealization V O := fun o ↦ (⊥ : PartialRealization V O).extend s o
        have hfull_le : optFullUtility ℐ f p ≤ emptyExpected f p + condMarginal f p s ⊥ +
            ∑ o : O, if ho : 0 < probConsistent p (ψs o) then
              probConsistent p (ψs o) * optFullUtility ℐ' (condUtility f (ψs o))
                (condPrior p (ψs o) ho)
            else 0 := by
          have hexp_opt : optFullUtility ℐ f p = emptyExpected f p + condMarginal f p s ⊥ +
              ∑ o : O, ∑ φ : V → O, if (ψs o).ConsistentWith φ then
                (p φ).toReal * (f ((ψs o).dom ∪ (next o).selectedSet φ) φ - f (ψs o).dom φ)
              else 0 := by
            rw [optFullUtility_def, optCondPolicy_def]
            change (AdaptivePolicy.ofDet d_opt).expectedUtility f p = _
            rw [AdaptivePolicy.expectedUtility_ofDet]
            have hsel_eq : ∀ φ : V → O,
                d_opt.selectedSet φ = insert s ((next (φ s)).selectedSet φ) :=
              fun φ ↦ by rw [DetPolicy.selectedSet_def, htree, DetTree.selectedSet_pick]
            have hsplit : (∑ φ : V → O, (p φ).toReal * f (d_opt.selectedSet φ) φ) =
                (∑ φ : V → O, (p φ).toReal * f ∅ φ) +
                (∑ φ : V → O, (p φ).toReal * (f {s} φ - f ∅ φ)) +
                (∑ φ : V → O, (p φ).toReal *
                  (f (insert s ((next (φ s)).selectedSet φ)) φ - f {s} φ)) := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun φ _ ↦ ?_
              rw [hsel_eq φ]
              ring
            rw [hsplit]
            have h1 : (∑ φ : V → O, (p φ).toReal * f ∅ φ) = emptyExpected f p :=
              (emptyExpected_def f p).symm
            have h2 : (∑ φ : V → O, (p φ).toReal * (f {s} φ - f ∅ φ)) = condMarginal f p s ⊥ := by
              rw [condMarginal_bot, singletonExpected_def, emptyExpected_def,
                ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun φ _ ↦ by ring
            have h3 : (∑ φ : V → O, (p φ).toReal *
                (f (insert s ((next (φ s)).selectedSet φ)) φ - f {s} φ)) =
                ∑ o : O, ∑ φ : V → O, if (ψs o).ConsistentWith φ then
                  (p φ).toReal * (f ((ψs o).dom ∪ (next o).selectedSet φ) φ - f (ψs o).dom φ)
                else 0 := by
              rw [sum_extend_bot_partition s (fun o φ ↦ (p φ).toReal *
                (f (insert s ((next o).selectedSet φ)) φ - f {s} φ))]
              rfl
            rw [h1, h2, h3]
          rw [hexp_opt]
          refine add_le_add_right (Finset.sum_le_sum fun o _ ↦ ?_) _
          have hred_next : (next o).IsReduced (ψs o) := by
            have hred := d_opt.reduced
            rw [htree, DetTree.isReduced_pick_iff] at hred
            exact hred.2 o
          let d_next : DetPolicy V O :=
            ⟨next o, isReduced_of_dom_subset (Finset.empty_subset _) hred_next⟩
          have hprob_eq : (∑ φ : V → O, if (ψs o).ConsistentWith φ then
              (p φ).toReal * (f ((ψs o).dom ∪ (next o).selectedSet φ) φ - f (ψs o).dom φ) else 0) =
              probConsistent p (ψs o) *
                condPolicyMarginal f p (AdaptivePolicy.ofDet d_next) (ψs o) := by
            classical
            rw [probConsistent_mul_condPolicyMarginal]
            have hlaw : ∀ d' : DetPolicy V O,
                ((AdaptivePolicy.ofDet d_next).law d').toReal *
                  (∑ φ : V → O, if (ψs o).ConsistentWith φ then
                    (p φ).toReal * (f ((ψs o).dom ∪ d'.selectedSet φ) φ - f (ψs o).dom φ)
                    else 0) =
                if d' = d_next then
                  ∑ φ : V → O, if (ψs o).ConsistentWith φ then
                    (p φ).toReal * (f ((ψs o).dom ∪ (next o).selectedSet φ) φ - f (ψs o).dom φ)
                    else 0
                else 0 := fun d' ↦ by
              by_cases hd : d' = d_next
              · subst hd; simp [d_next, DetPolicy.selectedSet_def]
              · simp [AdaptivePolicy.law_ofDet, PMF.pure_apply, hd]
            simp only [hlaw, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hprob_eq]
          by_cases ho : 0 < probConsistent p (ψs o)
          · simp only [ho, ↓reduceDIte]
            refine mul_le_mul_of_nonneg_left ?_ ho.le
            let d_sub := restrictDetPolicy ℐ' d_next
            have hd_eq : condPolicyMarginal f p (AdaptivePolicy.ofDet d_next) (ψs o) =
                condPolicyMarginal f p (AdaptivePolicy.ofDet d_sub) (ψs o) := by
              rw [condPolicyMarginal_ofDet, condPolicyMarginal_ofDet]
              congr 1
              refine Finset.sum_congr rfl fun φ _ ↦ ?_
              by_cases hcons : (ψs o).ConsistentWith φ
              · by_cases hsupp : φ ∈ p.support
                · have hφs : φ s = o := by
                    have h := (PartialRealization.extend_consistentWith_iff
                      (Finset.notMem_empty s)).mp hcons
                    exact h.2
                  have hdopt_mem : d_opt.selectedSet φ ∈ ℐ := by
                    have hm := hfeas_full d_opt (by
                      rw [optCondPolicy_def, AdaptivePolicy.law_ofDet, PMF.support_pure,
                        Set.mem_singleton_iff]) φ hsupp
                    simpa [restrictIndep_univ_empty] using hm
                  have hnext_mem : d_next.selectedSet φ ∈ ℐ' := by
                    have hns : s ∉ (next o).selectedSet φ :=
                      notMem_selectedSet_of_isReduced hred_next (by simp [ψs])
                    have hunion : d_next.selectedSet φ ∪ {s} = d_opt.selectedSet φ := by
                      rw [DetPolicy.selectedSet_def, DetPolicy.selectedSet_def, htree,
                        DetTree.selectedSet_pick, hφs, Finset.union_singleton]
                    refine mem_restrictIndep_iff.mpr ⟨hunion.symm ▸ hdopt_mem, ?_⟩
                    intro x hx
                    exact Finset.mem_erase.mpr ⟨fun hxs ↦ hns (hxs ▸ hx), Finset.mem_univ x⟩
                  rw [selectedSet_restrictDetPolicy_eq_of_mem hℐ' d_next hnext_mem]
                · have hz : p φ = 0 := by rwa [PMF.mem_support_iff, not_not] at hsupp
                  simp [hz]
              · simp only [hcons, ↓reduceIte]
            have hfeas_sub : (AdaptivePolicy.ofDet d_sub).IsFeasiblePolicy
                (restrictIndep ℐ' Finset.univ ∅) (condPrior p (ψs o) ho) := by
              intro d hd φ _
              rw [AdaptivePolicy.law_ofDet, PMF.support_pure, Set.mem_singleton_iff] at hd
              subst hd
              rw [restrictIndep_univ_empty]
              exact selectedSet_restrictDetPolicy_mem hℐ'.empty_mem d_next φ
            rw [hd_eq, condPolicyMarginal_eq_condUtility f p (AdaptivePolicy.ofDet d_sub) (ψs o) ho,
              optFullUtility_def]
            exact expectedUtility_le_optCondPolicy_bot
              (by simp [hℐ'.empty_mem]) (condUtility f (ψs o))
              (condPrior p (ψs o) ho) hfeas_sub
          · have hz : probConsistent p (ψs o) = 0 :=
              le_antisymm (not_lt.mp ho) (probConsistent_nonneg p (ψs o))
            simp only [hz, lt_irrefl, ↓reduceDIte, zero_mul, le_rfl]
        have hsamp_ge : emptyExpected f p + r * condMarginal f p s ⊥ +
            (∑ o : O, if ho : 0 < probConsistent p (ψs o) then
              probConsistent p (ψs o) *
                expectedSampleOptUtility ℐ' (condUtility f (ψs o)) (condPrior p (ψs o) ho) 𝒟
            else 0) ≤ expectedSampleOptUtility ℐ f p 𝒟 := by
          have hT_ge : ∀ T : Finset V,
              emptyExpected f p + (if s ∈ T then condMarginal f p s ⊥ else 0) +
                (∑ o : O, if ho : 0 < probConsistent p (ψs o) then
                  probConsistent p (ψs o) *
                    (optCondPolicy (restrictIndep ℐ' T ∅) (condUtility f (ψs o))
                      (condPrior p (ψs o) ho) ⊥).expectedUtility
                        (condUtility f (ψs o)) (condPrior p (ψs o) ho)
                else 0) ≤
              (optCondPolicy (restrictIndep ℐ T ∅) f p ⊥).expectedUtility f p := by
            intro T
            have h0 : ∅ ∈ restrictIndep ℐ T ∅ := by simp [mem_restrictIndep_iff, hℐ.empty_mem]
            have hopt_ge := expectedUtility_le_optCondPolicy_bot h0 f p
              (sampledBranchPolicy_isRestrictedPolicy hℐ f p hs T)
            by_cases hsT : s ∈ T
            · simp only [hsT, ↓reduceIte]
              rw [← expectedUtility_sampledBranchPolicy_of_mem hℐ f p hs hsT]
              exact hopt_ge
            · simp only [hsT, ↓reduceIte, add_zero]
              exact (expectedUtility_sampledBranchPolicy_of_notMem hℐ hf hs hsT).trans hopt_ge
          have hsum_T : (∑ T : Finset V, (𝒟 T).toReal *
              (emptyExpected f p + (if s ∈ T then condMarginal f p s ⊥ else 0) +
                (∑ o : O, if ho : 0 < probConsistent p (ψs o) then
                  probConsistent p (ψs o) *
                    (optCondPolicy (restrictIndep ℐ' T ∅) (condUtility f (ψs o))
                      (condPrior p (ψs o) ho) ⊥).expectedUtility
                        (condUtility f (ψs o)) (condPrior p (ψs o) ho)
                else 0))) ≤ expectedSampleOptUtility ℐ f p 𝒟 := by
            rw [expectedSampleOptUtility_def]
            exact Finset.sum_le_sum fun T _ ↦
              mul_le_mul_of_nonneg_left (hT_ge T) ENNReal.toReal_nonneg
          refine le_trans ?_ hsum_T
          have hE1 : (∑ T : Finset V, (𝒟 T).toReal * emptyExpected f p) = emptyExpected f p := by
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
          have hE2 : (∑ T : Finset V, (𝒟 T).toReal * (if s ∈ T then condMarginal f p s ⊥ else 0)) =
              r * condMarginal f p s ⊥ := by
            have hterm : ∀ T : Finset V,
                (𝒟 T).toReal * (if s ∈ T then condMarginal f p s ⊥ else 0) =
                  (if s ∈ T then (𝒟 T).toReal else 0) * condMarginal f p s ⊥ := fun T ↦ by
              split_ifs <;> ring
            simp_rw [hterm, ← Finset.sum_mul, h𝒟 s]
          have hE3 : (∑ T : Finset V, (𝒟 T).toReal *
              (∑ o : O, if ho : 0 < probConsistent p (ψs o) then
                probConsistent p (ψs o) *
                  (optCondPolicy (restrictIndep ℐ' T ∅) (condUtility f (ψs o))
                    (condPrior p (ψs o) ho) ⊥).expectedUtility
                      (condUtility f (ψs o)) (condPrior p (ψs o) ho)
              else 0)) =
              ∑ o : O, if ho : 0 < probConsistent p (ψs o) then
                probConsistent p (ψs o) *
                  expectedSampleOptUtility ℐ' (condUtility f (ψs o)) (condPrior p (ψs o) ho) 𝒟
              else 0 := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun o _ ↦ ?_
            by_cases ho : 0 < probConsistent p (ψs o)
            · simp only [ho, ↓reduceDIte, expectedSampleOptUtility_def, Finset.mul_sum]
              refine Finset.sum_congr rfl fun T _ ↦ ?_
              ring
            · simp only [ho, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
          have hsplit : (∑ T : Finset V, (𝒟 T).toReal *
              (emptyExpected f p + (if s ∈ T then condMarginal f p s ⊥ else 0) +
                (∑ o : O, if ho : 0 < probConsistent p (ψs o) then
                  probConsistent p (ψs o) *
                    (optCondPolicy (restrictIndep ℐ' T ∅) (condUtility f (ψs o))
                      (condPrior p (ψs o) ho) ⊥).expectedUtility
                        (condUtility f (ψs o)) (condPrior p (ψs o) ho)
                else 0))) =
              (∑ T : Finset V, (𝒟 T).toReal * emptyExpected f p) +
              (∑ T : Finset V, (𝒟 T).toReal * (if s ∈ T then condMarginal f p s ⊥ else 0)) +
              (∑ T : Finset V, (𝒟 T).toReal *
                (∑ o : O, if ho : 0 < probConsistent p (ψs o) then
                  probConsistent p (ψs o) *
                    (optCondPolicy (restrictIndep ℐ' T ∅) (condUtility f (ψs o))
                      (condPrior p (ψs o) ho) ⊥).expectedUtility
                        (condUtility f (ψs o)) (condPrior p (ψs o) ho)
                else 0)) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            ring
          rw [hsplit, hE1, hE2, hE3]
        have hih_sum : r * (∑ o : O, if ho : 0 < probConsistent p (ψs o) then
              probConsistent p (ψs o) * optFullUtility ℐ' (condUtility f (ψs o))
                (condPrior p (ψs o) ho)
            else 0) ≤
            ∑ o : O, if ho : 0 < probConsistent p (ψs o) then
              probConsistent p (ψs o) *
                expectedSampleOptUtility ℐ' (condUtility f (ψs o)) (condPrior p (ψs o) ho) 𝒟
            else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun o _ ↦ ?_
          by_cases ho : 0 < probConsistent p (ψs o)
          · simp only [ho, ↓reduceDIte]
            have hpw :
                IsPolicywiseSubmodular (condUtility f (ψs o)) (condPrior p (ψs o) ho) ℐ' := by
              have hdom : (ψs o).dom = {s} := by simp [ψs]
              have heq_fam : restrictIndep ℐ (Finset.univ \ (ψs o).dom) (ψs o).dom = ℐ' := by
                rw [hdom, Finset.sdiff_singleton_eq_erase]
              rw [← heq_fam]
              exact hf.condUtility hℐ ho
            have hih := ih (upperRank ℐ - 1) hlt_l ℐ' (condUtility f (ψs o))
              (condPrior p (ψs o) ho) hrank'_le hℐ' hpw
            rw [emptyExpected_condUtility, mul_zero, zero_add] at hih
            calc
              r * (probConsistent p (ψs o) *
                  optFullUtility ℐ' (condUtility f (ψs o)) (condPrior p (ψs o) ho))
                = probConsistent p (ψs o) *
                    (r * optFullUtility ℐ' (condUtility f (ψs o)) (condPrior p (ψs o) ho)) := by
                  ring
              _ ≤ probConsistent p (ψs o) *
                    expectedSampleOptUtility ℐ' (condUtility f (ψs o))
                      (condPrior p (ψs o) ho) 𝒟 :=
                  mul_le_mul_of_nonneg_left hih ho.le
          · simp only [ho, ↓reduceDIte, mul_zero, le_rfl]
        have hr_full := mul_le_mul_of_nonneg_left hfull_le hr0
        linarith

/-- **Theorem `thm:1` (Exact Marginal Rate)**: if `(V, ℐ)` is an independence system, `f` is
policywise submodular w.r.t. `p` and `ℐ`, and `𝒟` has exact marginal sampling rate `r ≥ 0`,
then `\mathbb{E}_{T \sim \mathcal{D}}[f_{\mathrm{avg}}(\pi^*_T)] \ge (1 - r) f(\emptyset) +
r f_{\mathrm{avg}}(\pi^*_V)`. -/
theorem thm1_expectedSampleOptUtility_ge {ℐ : Set (Finset V)} (hℐ : IsHereditaryFamily ℐ)
    {f : Finset V → (V → O) → ℝ} {p : PMF (V → O)} (hf : IsPolicywiseSubmodular f p ℐ)
    {𝒟 : PMF (Finset V)} {r : ℝ} (hr0 : 0 ≤ r) (h𝒟 : HasExactSamplingRate 𝒟 r) :
    (1 - r) * emptyExpected f p + r * optFullUtility ℐ f p ≤
      expectedSampleOptUtility ℐ f p 𝒟 :=
  thm1_expectedSampleOptUtility_ge_aux hr0 h𝒟 (upperRank ℐ) ℐ f p le_rfl hℐ hf

end TheoremOne

end Papers.arxiv_2104_01750
