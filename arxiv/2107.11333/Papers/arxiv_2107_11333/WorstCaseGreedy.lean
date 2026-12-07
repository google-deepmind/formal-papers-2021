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

public import Papers.arxiv_2107_11333.Adversarial
public import PaperLib.Optimization.AdaptiveSubmodular.Partition
public import PaperLib.Optimization.AdaptiveSubmodular.Truncation
public import PaperLib.Optimization.AdaptiveSubmodular.GreedyCore

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Worst-Case Greedy Policies for $p$-System and Cardinality Constraints

This module formalizes Section 4.1–4.2 of Shaojie Tang, "Robust Adaptive Submodular Maximization"
(`arXiv:2107.11333v4`), covering Algorithms 1 and 2 and their approximation guarantees:

* **Algorithm 1 (`wcPSystemGreedyDet`)**: adaptive worst-case greedy policy for a $p$-system
  constraint (`IsKIndepFamily p_sys ℐ`), selecting at each step an item maximizing
  `worstCaseMarginal f p x ψ` among feasible extensions `wcFeasibleCandidates ℐ ψ`, together with
  feasibility (`isFeasibleDetPolicy_wcPSystemGreedyDet`), maximality upon termination
  (`insert_notMem_of_wcPSystemGreedyDet`), and the `1 / (p_sys + 1)` approximation guarantee of
  Theorem 1 (`detWorstCaseUtility_le_mul_wcPSystemGreedyDet`,
  `worstCaseOpt_div_le_wcPSystemGreedyDet`).
* **Algorithm 2 (`wcCardGreedyDet`)**: adaptive worst-case greedy policy for a cardinality
  constraint `{S : Finset E | S.card ≤ k}`, truncation laws (`truncate_wcCardGreedyDet`,
  `truncate_wcCardGreedyDet_of_le`), feasibility (`card_selectedSet_wcCardGreedyDet_le`,
  `isFeasibleDetPolicy_wcCardGreedyDet`), the one-step recurrence
  (`worstCaseOpt_sub_le_mul_wcCardGreedyDet_step`), the `l`-step exponential prefix bound
  (`one_sub_exp_mul_worstCaseOpt_le_wcCardGreedyDet`), and the `1 - e⁻¹` approximation guarantee
  of Theorem 2 (`one_sub_inv_exp_mul_worstCaseOpt_le_wcCardGreedyDet`).

## Standard axioms

All definitions and theorems in this module rely only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2107_11333

open AdaptiveSubmodular

section Helpers

private lemma ofRestrict_dom_eq_of_consistentWith {E O : Type*}
    {ψ : PartialRealization E O} {φ : E → O} (hc : ψ.ConsistentWith φ) :
    PartialRealization.ofRestrict ψ.dom φ = ψ := by
  refine PartialRealization.eq_of_dom_eq (PartialRealization.dom_ofRestrict _ _) fun x ↦ ?_
  rw [PartialRealization.val_ofRestrict]
  exact (hc ⟨x.1, x.2⟩).symm

end Helpers

section PSystemGreedy

variable {E O : Type*}

/-! ### Algorithm 1: Adaptive worst-case greedy policy for $p$-system constraints -/

/-- Feasible candidate items extending `ψ.dom` inside constraint family `ℐ`. -/
noncomputable def wcFeasibleCandidates [Fintype E] [DecidableEq E] (ℐ : Set (Finset E))
    (ψ : PartialRealization E O) : Finset E := by
  classical
  exact (Finset.univ \ ψ.dom).filter (fun e ↦ insert e ψ.dom ∈ ℐ)

/-- Membership characterization for `wcFeasibleCandidates`. -/
@[simp]
theorem mem_wcFeasibleCandidates_iff [Fintype E] [DecidableEq E] {ℐ : Set (Finset E)}
    {ψ : PartialRealization E O} {e : E} :
    e ∈ wcFeasibleCandidates ℐ ψ ↔ e ∉ ψ.dom ∧ insert e ψ.dom ∈ ℐ := by
  unfold wcFeasibleCandidates
  classical
  simp

/-- Fuel-bounded adaptive worst-case greedy decision tree for constraint family `ℐ`. -/
noncomputable def wcPSystemGreedyTree [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ℐ : Set (Finset E)) :
    ℕ → PartialRealization E O → DetTree E O
  | 0, _ => .done
  | n + 1, ψ =>
    if hne : (wcFeasibleCandidates ℐ ψ).Nonempty then
      let e := argmaxScore (fun x ↦ worstCaseMarginal f p x ψ) (wcFeasibleCandidates ℐ ψ) hne
      .pick e (fun o ↦ wcPSystemGreedyTree f p ℐ n (ψ.extend e o))
    else .done

private lemma isReduced_wcPSystemGreedyTree [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ℐ : Set (Finset E)) :
    ∀ (n : ℕ) (ψ : PartialRealization E O),
      (wcPSystemGreedyTree f p ℐ n ψ).IsReduced ψ
  | 0, ψ => DetTree.isReduced_done ψ
  | n + 1, ψ => by
    rw [wcPSystemGreedyTree.eq_2]
    by_cases hne : (wcFeasibleCandidates ℐ ψ).Nonempty
    · simp only [hne, ↓reduceDIte, DetTree.isReduced_pick_iff]
      have he : argmaxScore (fun x ↦ worstCaseMarginal f p x ψ)
          (wcFeasibleCandidates ℐ ψ) hne ∉ ψ.dom :=
        (mem_wcFeasibleCandidates_iff.mp (argmaxScore_mem _ _ hne)).1
      exact ⟨he, fun o ↦ isReduced_wcPSystemGreedyTree f p ℐ n (ψ.extend _ o)⟩
    · simp only [hne, ↓reduceDIte, DetTree.isReduced_done]

/-- Adaptive worst-case greedy deterministic policy (`Algorithm 1`) for constraint family `ℐ`. -/
noncomputable def wcPSystemGreedyDet [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ℐ : Set (Finset E)) : DetPolicy E O :=
  ⟨wcPSystemGreedyTree f p ℐ (Fintype.card E) ⊥,
    isReduced_wcPSystemGreedyTree f p ℐ (Fintype.card E) ⊥⟩

private lemma dom_union_selectedSet_wcPSystemGreedyTree_mem [Fintype E] [Fintype O]
    [DecidableEq E] (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ℐ : Set (Finset E))
    (φ : E → O) :
    ∀ (n : ℕ) (ψ : PartialRealization E O), ψ.dom ∈ ℐ →
      ψ.dom ∪ (wcPSystemGreedyTree f p ℐ n ψ).selectedSet φ ∈ ℐ
  | 0, ψ, hψ => by simp [wcPSystemGreedyTree.eq_1, hψ]
  | n + 1, ψ, hψ => by
    rw [wcPSystemGreedyTree.eq_2]
    by_cases hne : (wcFeasibleCandidates ℐ ψ).Nonempty
    · simp only [hne, ↓reduceDIte, DetTree.selectedSet_pick]
      let e := argmaxScore (fun x ↦ worstCaseMarginal f p x ψ) (wcFeasibleCandidates ℐ ψ) hne
      have he_mem : insert e ψ.dom ∈ ℐ :=
        (mem_wcFeasibleCandidates_iff.mp (argmaxScore_mem _ _ hne)).2
      have ih := dom_union_selectedSet_wcPSystemGreedyTree_mem f p ℐ φ n (ψ.extend e (φ e))
        (by simpa only [PartialRealization.dom_extend] using he_mem)
      rwa [PartialRealization.dom_extend, Finset.insert_union, ← Finset.union_insert] at ih
    · simp only [hne, ↓reduceDIte, DetTree.selectedSet_done, Finset.union_empty, hψ]

/-- Whenever `∅ ∈ ℐ`, `wcPSystemGreedyDet f p ℐ` is a feasible deterministic policy for `ℐ`. -/
theorem isFeasibleDetPolicy_wcPSystemGreedyDet [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) {ℐ : Set (Finset E)} (h0 : ∅ ∈ ℐ) :
    IsFeasibleDetPolicy ℐ p (wcPSystemGreedyDet f p ℐ) := by
  rw [isFeasibleDetPolicy_iff]
  intro φ _
  have h := dom_union_selectedSet_wcPSystemGreedyTree_mem f p ℐ φ (Fintype.card E) ⊥
    (by simpa using h0)
  simpa [wcPSystemGreedyDet, DetPolicy.selectedSet_def] using h

private lemma insert_notMem_dom_union_wcPSystemGreedyTree [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ℐ : Set (Finset E)) (φ : E → O) (x : E) :
    ∀ (n : ℕ) (ψ : PartialRealization E O),
      (Finset.univ \ ψ.dom).card ≤ n →
      x ∉ ψ.dom ∪ (wcPSystemGreedyTree f p ℐ n ψ).selectedSet φ →
      insert x (ψ.dom ∪ (wcPSystemGreedyTree f p ℐ n ψ).selectedSet φ) ∉ ℐ
  | 0, ψ, hcard, hx => by
    have hempty : Finset.univ \ ψ.dom = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hxdom : x ∈ ψ.dom := by
      by_contra hnot
      exact Finset.notMem_empty x (hempty ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩)
    exact False.elim (hx (Finset.mem_union_left _ hxdom))
  | n + 1, ψ, hcard, hx => by
    rw [wcPSystemGreedyTree.eq_2] at hx ⊢
    by_cases hne : (wcFeasibleCandidates ℐ ψ).Nonempty
    · simp only [hne, ↓reduceDIte, DetTree.selectedSet_pick] at hx ⊢
      let e := argmaxScore (fun x ↦ worstCaseMarginal f p x ψ) (wcFeasibleCandidates ℐ ψ) hne
      have he_not : e ∉ ψ.dom :=
        (mem_wcFeasibleCandidates_iff.mp (argmaxScore_mem _ _ hne)).1
      have he_sdiff : e ∈ Finset.univ \ ψ.dom :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he_not⟩
      have hsdiff : Finset.univ \ (ψ.extend e (φ e)).dom = (Finset.univ \ ψ.dom).erase e := by
        ext y
        simp only [PartialRealization.dom_extend, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, not_or, Finset.mem_erase, ne_eq]
      have hcard' : (Finset.univ \ (ψ.extend e (φ e)).dom).card ≤ n := by
        rw [hsdiff, Finset.card_erase_of_mem he_sdiff]
        omega
      have hunion :
          ψ.dom ∪ insert e ((wcPSystemGreedyTree f p ℐ n (ψ.extend e (φ e))).selectedSet φ) =
            (ψ.extend e (φ e)).dom ∪
              (wcPSystemGreedyTree f p ℐ n (ψ.extend e (φ e))).selectedSet φ := by
        rw [PartialRealization.dom_extend, Finset.union_insert, Finset.insert_union]
      rw [hunion] at hx ⊢
      exact insert_notMem_dom_union_wcPSystemGreedyTree f p ℐ φ x n (ψ.extend e (φ e)) hcard' hx
    · simp only [hne, ↓reduceDIte, DetTree.selectedSet_done, Finset.union_empty] at hx ⊢
      have hnot_cand : x ∉ wcFeasibleCandidates ℐ ψ := fun hmem ↦ hne ⟨x, hmem⟩
      rw [mem_wcFeasibleCandidates_iff, not_and] at hnot_cand
      exact hnot_cand hx

/-- Maximality at termination: no unselected item `x` can be added to the selected set of
`wcPSystemGreedyDet f p ℐ` while remaining in `ℐ`. -/
theorem insert_notMem_of_wcPSystemGreedyDet [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ℐ : Set (Finset E)) {φ : E → O} {x : E}
    (hx : x ∉ (wcPSystemGreedyDet f p ℐ).selectedSet φ) :
    insert x ((wcPSystemGreedyDet f p ℐ).selectedSet φ) ∉ ℐ := by
  have hcard : (Finset.univ \ (⊥ : PartialRealization E O).dom).card ≤ Fintype.card E := by
    simp
  have hx' :
      x ∉ (⊥ : PartialRealization E O).dom ∪
        (wcPSystemGreedyTree f p ℐ (Fintype.card E) ⊥).selectedSet φ := by
    simpa [wcPSystemGreedyDet, DetPolicy.selectedSet_def] using hx
  have hres := insert_notMem_dom_union_wcPSystemGreedyTree f p ℐ φ x (Fintype.card E) ⊥ hcard hx'
  simpa [wcPSystemGreedyDet, DetPolicy.selectedSet_def] using hres

private lemma wcPSystemGreedyTree_trace_spec [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ℐ : Set (Finset E)) (φ : E → O) :
    ∀ (n : ℕ) (ψ : PartialRealization E O), ψ.ConsistentWith φ →
      ∀ (t : ℕ) (ht : t < (detTraceTree (wcPSystemGreedyTree f p ℐ n ψ) φ).length),
        let ψ_t := PartialRealization.ofRestrict
          (ψ.dom ∪ ((detTraceTree (wcPSystemGreedyTree f p ℐ n ψ) φ).take t).toFinset) φ
        ∀ x : E, x ∉ ψ_t.dom → insert x ψ_t.dom ∈ ℐ →
          worstCaseMarginal f p x ψ_t ≤
            worstCaseMarginal f p ((detTraceTree (wcPSystemGreedyTree f p ℐ n ψ) φ)[t]) ψ_t
  | 0, ψ, _ => by
    intro t ht
    simp [wcPSystemGreedyTree.eq_1] at ht
  | n + 1, ψ, hψ => by
    have htree :
        wcPSystemGreedyTree f p ℐ (n + 1) ψ =
          if hne : (wcFeasibleCandidates ℐ ψ).Nonempty then
            let e := argmaxScore (fun x ↦ worstCaseMarginal f p x ψ)
              (wcFeasibleCandidates ℐ ψ) hne
            .pick e (fun o ↦ wcPSystemGreedyTree f p ℐ n (ψ.extend e o))
          else .done := by
      rw [wcPSystemGreedyTree.eq_2]
    by_cases hne : (wcFeasibleCandidates ℐ ψ).Nonempty
    · simp only [hne, ↓reduceDIte] at htree
      let e := argmaxScore (fun x ↦ worstCaseMarginal f p x ψ) (wcFeasibleCandidates ℐ ψ) hne
      let next := wcPSystemGreedyTree f p ℐ n (ψ.extend e (φ e))
      have hL : detTraceTree (wcPSystemGreedyTree f p ℐ (n + 1) ψ) φ =
          e :: detTraceTree next φ := by
        rw [htree, detTraceTree_pick]
      have he_not : e ∉ ψ.dom :=
        (mem_wcFeasibleCandidates_iff.mp (argmaxScore_mem _ _ hne)).1
      have hψ' : (ψ.extend e (φ e)).ConsistentWith φ :=
        (PartialRealization.extend_consistentWith_iff he_not).mpr ⟨hψ, rfl⟩
      have ih := wcPSystemGreedyTree_trace_spec f p ℐ φ n (ψ.extend e (φ e)) hψ'
      rw [hL]
      intro t ht ψ_t x hx_not hx_mem
      cases t with
      | zero =>
        have hψ_t : ψ_t = ψ := by
          dsimp only [ψ_t]
          rw [List.take_zero, List.toFinset_nil, Finset.union_empty,
            ofRestrict_dom_eq_of_consistentWith hψ]
        rw [hψ_t] at hx_not hx_mem ⊢
        exact score_le_argmaxScore (fun x ↦ worstCaseMarginal f p x ψ) _ hne
          (mem_wcFeasibleCandidates_iff.mpr ⟨hx_not, hx_mem⟩)
      | succ j =>
        have hdom :
            ψ.dom ∪ ((e :: detTraceTree next φ).take (j + 1)).toFinset =
              (ψ.extend e (φ e)).dom ∪ ((detTraceTree next φ).take j).toFinset := by
          rw [List.take_succ_cons, List.toFinset_cons, PartialRealization.dom_extend,
            Finset.union_insert, Finset.insert_union]
        have hψ_eq :
            ψ_t =
              PartialRealization.ofRestrict
                ((ψ.extend e (φ e)).dom ∪ ((detTraceTree next φ).take j).toFinset) φ := by
          dsimp only [ψ_t]
          rw [hdom]
        rw [hψ_eq] at hx_not hx_mem ⊢
        exact ih j (by simpa using ht) x hx_not hx_mem
    · simp only [hne, ↓reduceDIte] at htree
      intro t ht
      rw [htree, detTraceTree_done, List.length_nil] at ht
      exact absurd ht (Nat.not_lt_zero t)

private lemma wcPSystemGreedyDet_trace_spec [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ℐ : Set (Finset E)) (φ : E → O) :
    ∀ (t : ℕ) (_ht : t < (detTrace (wcPSystemGreedyDet f p ℐ) φ).length),
      let ψ_t := tracePrefixObs (wcPSystemGreedyDet f p ℐ) φ t
      ∀ x : E, x ∉ ψ_t.dom → insert x ψ_t.dom ∈ ℐ →
        worstCaseMarginal f p x ψ_t ≤
          worstCaseMarginal f p ((detTrace (wcPSystemGreedyDet f p ℐ) φ)[t]) ψ_t := by
  have hspec := wcPSystemGreedyTree_trace_spec f p ℐ φ (Fintype.card E) ⊥
    (PartialRealization.bot_consistentWith φ)
  have hL : detTraceTree (wcPSystemGreedyTree f p ℐ (Fintype.card E) ⊥) φ =
      detTrace (wcPSystemGreedyDet f p ℐ) φ :=
    (detTrace_def (wcPSystemGreedyDet f p ℐ) φ).symm
  rw [hL] at hspec
  intro t ht ψ_t x hx_not hx_mem
  have hψ_t :
      ψ_t =
        PartialRealization.ofRestrict
          ((⊥ : PartialRealization E O).dom ∪
            ((detTrace (wcPSystemGreedyDet f p ℐ) φ).take t).toFinset) φ := by
    dsimp only [ψ_t]
    rw [tracePrefixObs_def, tracePrefixSet_def, PartialRealization.dom_bot, Finset.empty_union]
  have hres := hspec t ht x (by rwa [← hψ_t]) (by rwa [← hψ_t])
  rwa [← hψ_t] at hres

/-- **Theorem 1** (`detWorstCaseUtility` form): against any feasible deterministic policy `d_star`
for a $p$-system `ℐ` (`IsKIndepFamily p_sys ℐ`), `wcPSystemGreedyDet f p ℐ` achieves a
`1 / (p_sys + 1)` approximation of `detWorstCaseUtility f p d_star`. -/
theorem detWorstCaseUtility_le_mul_wcPSystemGreedyDet [Fintype E] [Fintype O] [DecidableEq E]
    {p_sys : ℕ} {ℐ : Set (Finset E)} (hp : IsKIndepFamily p_sys ℐ)
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf0 : ∀ S φ, 0 ≤ f S φ)
    (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (hmd : IsMinimalDependent f p) {d_star : DetPolicy E O}
    (hfeas : IsFeasibleDetPolicy ℐ p d_star) :
    detWorstCaseUtility f p d_star ≤
      ((p_sys : ℝ) + 1) * detWorstCaseUtility f p (wcPSystemGreedyDet f p ℐ) := by
  let d := wcPSystemGreedyDet f p ℐ
  obtain ⟨φ', hφ', hdet_eq⟩ := exists_mem_support_detWorstCaseUtility_eq f p d
  have hc_final : (d.finalObs φ').ConsistentWith φ' := d.finalObs_consistentWith_self φ'
  obtain ⟨φ_star, hφs, _, hbound⟩ :=
    exists_selectedSet_detWorstCaseUtility_sub_le hwm hws hmd hφ' hc_final d_star
  have hSstar : d_star.selectedSet φ_star ∈ ℐ := (isFeasibleDetPolicy_iff.mp hfeas) φ_star hφs
  have hL_mem : (detTrace d φ').toFinset ∈ ℐ := by
    rw [toFinset_detTrace]
    exact (isFeasibleDetPolicy_iff.mp
      (isFeasibleDetPolicy_wcPSystemGreedyDet f p hp.isHereditaryFamily.empty_mem)) φ' hφ'
  have hMax :
      ∀ x ∈ d_star.selectedSet φ_star \ (detTrace d φ').toFinset,
        insert x (detTrace d φ').toFinset ∉ ℐ := by
    intro x hx
    rw [Finset.mem_sdiff, toFinset_detTrace] at hx
    rw [toFinset_detTrace]
    exact insert_notMem_of_wcPSystemGreedyDet f p ℐ hx.2
  obtain ⟨M, _, hM_disj, hM_biU, hM_card, hM_ext⟩ :=
    exists_partition_of_list hp (detTrace d φ') hL_mem hSstar hMax
  have hpos_final : 0 < probConsistent p (d.finalObs φ') :=
    probConsistent_pos_iff.mpr ⟨φ', hφ', hc_final⟩
  have hblock :
      ∀ t : Fin (detTrace d φ').length,
        ∑ x ∈ M t, worstCaseMarginal f p x (d.finalObs φ') ≤
          (p_sys : ℝ) *
            worstCaseMarginal f p ((detTrace d φ')[t.val]) (tracePrefixObs d φ' t.val) := by
    intro t
    have hc_t : (tracePrefixObs d φ' t.val).ConsistentWith φ' :=
      tracePrefixObs_consistentWith_self d φ' t.val
    have hpos_t : 0 < probConsistent p (tracePrefixObs d φ' t.val) :=
      probConsistent_pos_iff.mpr ⟨φ', hφ', hc_t⟩
    have hwc_nonneg :
        0 ≤ worstCaseMarginal f p ((detTrace d φ')[t.val]) (tracePrefixObs d φ' t.val) :=
      hwm.worstCaseMarginal_nonneg hpos_t _
    have hterm :
        ∀ x ∈ M t,
          worstCaseMarginal f p x (d.finalObs φ') ≤
            worstCaseMarginal f p ((detTrace d φ')[t.val]) (tracePrefixObs d φ' t.val) := by
      intro x hxM
      have h1 :
          worstCaseMarginal f p x (d.finalObs φ') ≤
            worstCaseMarginal f p x (tracePrefixObs d φ' t.val) :=
        worstCaseMarginal_joinConsistent_le hwm hws (tracePrefixObs_le_finalObs d φ' t.val)
          hpos_final x
      have h2 :
          worstCaseMarginal f p x (tracePrefixObs d φ' t.val) ≤
            worstCaseMarginal f p ((detTrace d φ')[t.val]) (tracePrefixObs d φ' t.val) := by
        by_cases hxdom : x ∈ (tracePrefixObs d φ' t.val).dom
        · rw [worstCaseMarginal_of_mem f p hxdom]
          exact hwc_nonneg
        · have hins_mem : insert x (tracePrefixObs d φ' t.val).dom ∈ ℐ := by
            rw [dom_tracePrefixObs, tracePrefixSet_def]
            exact hM_ext t x hxM
          exact wcPSystemGreedyDet_trace_spec f p ℐ φ' t.val t.isLt x hxdom hins_mem
      exact h1.trans h2
    calc
      ∑ x ∈ M t, worstCaseMarginal f p x (d.finalObs φ')
          ≤ ∑ _ ∈ M t, worstCaseMarginal f p ((detTrace d φ')[t.val])
              (tracePrefixObs d φ' t.val) :=
            Finset.sum_le_sum hterm
      _ = ((M t).card : ℝ) *
            worstCaseMarginal f p ((detTrace d φ')[t.val]) (tracePrefixObs d φ' t.val) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p_sys : ℝ) *
            worstCaseMarginal f p ((detTrace d φ')[t.val]) (tracePrefixObs d φ' t.val) :=
          mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr (hM_card t)) hwc_nonneg
  have hsum_all :
      (∑ x ∈ d_star.selectedSet φ_star, worstCaseMarginal f p x (d.finalObs φ')) ≤
        (p_sys : ℝ) * detWorstCaseUtility f p d := by
    calc
      ∑ x ∈ d_star.selectedSet φ_star, worstCaseMarginal f p x (d.finalObs φ')
          = ∑ x ∈ Finset.univ.biUnion M, worstCaseMarginal f p x (d.finalObs φ') := by
            rw [hM_biU]
      _ = ∑ t : Fin (detTrace d φ').length,
            ∑ x ∈ M t, worstCaseMarginal f p x (d.finalObs φ') :=
          Finset.sum_biUnion fun i _ j _ hij ↦ hM_disj hij
      _ ≤ ∑ t : Fin (detTrace d φ').length,
            (p_sys : ℝ) *
              worstCaseMarginal f p ((detTrace d φ')[t.val]) (tracePrefixObs d φ' t.val) :=
          Finset.sum_le_sum fun t _ ↦ hblock t
      _ = (p_sys : ℝ) *
            ∑ t : Fin (detTrace d φ').length,
              worstCaseMarginal f p ((detTrace d φ')[t.val]) (tracePrefixObs d φ' t.val) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (p_sys : ℝ) * f (d.selectedSet φ') φ' :=
          mul_le_mul_of_nonneg_left (sum_worstCaseMarginal_le_f_selectedSet hmd hf0 d hφ')
            (Nat.cast_nonneg p_sys)
      _ = (p_sys : ℝ) * detWorstCaseUtility f p d := by rw [← hdet_eq]
  rw [DetPolicy.dom_finalObs, ← hdet_eq] at hbound
  linarith

/-- **Theorem 1** (`worstCaseOpt` form): for any $p$-system `ℐ` (`IsKIndepFamily p_sys ℐ`),
`wcPSystemGreedyDet f p ℐ` achieves at least `1 / (p_sys + 1)` of `worstCaseOpt ℐ f p`. -/
theorem worstCaseOpt_div_le_wcPSystemGreedyDet [Fintype E] [Fintype O] [DecidableEq E]
    {p_sys : ℕ} {ℐ : Set (Finset E)} (hp : IsKIndepFamily p_sys ℐ)
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf0 : ∀ S φ, 0 ≤ f S φ)
    (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (hmd : IsMinimalDependent f p) :
    (1 / ((p_sys : ℝ) + 1)) * worstCaseOpt ℐ f p ≤
      detWorstCaseUtility f p (wcPSystemGreedyDet f p ℐ) := by
  have hopt_le :
      worstCaseOpt ℐ f p ≤
        ((p_sys : ℝ) + 1) * detWorstCaseUtility f p (wcPSystemGreedyDet f p ℐ) :=
    worstCaseOpt_le_of_forall hp.isHereditaryFamily.empty_mem fun _ hfeas ↦
      detWorstCaseUtility_le_mul_wcPSystemGreedyDet hp hf0 hwm hws hmd hfeas
  have hpos : (0 : ℝ) < (p_sys : ℝ) + 1 := by positivity
  rw [one_div, inv_mul_le_iff₀ hpos]
  exact hopt_le

end PSystemGreedy

section CardGreedy

variable {E O : Type*}

/-! ### Algorithm 2: Adaptive worst-case greedy policy for cardinality constraints -/

/-- Fuel-bounded adaptive worst-case greedy decision tree for cardinality constraints
(`Algorithm 2`), taking `t` greedy steps without constraint filtering. -/
noncomputable def wcCardGreedyTree [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    ℕ → PartialRealization E O → DetTree E O
  | 0, _ => .done
  | t + 1, ψ =>
    if h : (Finset.univ \ ψ.dom).Nonempty then
      let e := argmaxScore (fun x ↦ worstCaseMarginal f p x ψ) (Finset.univ \ ψ.dom) h
      .pick e (fun o ↦ wcCardGreedyTree f p t (ψ.extend e o))
    else .done

private lemma isReduced_wcCardGreedyTree [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    ∀ (t : ℕ) (ψ : PartialRealization E O),
      (wcCardGreedyTree f p t ψ).IsReduced ψ
  | 0, ψ => DetTree.isReduced_done ψ
  | t + 1, ψ => by
    rw [wcCardGreedyTree.eq_2]
    by_cases h : (Finset.univ \ ψ.dom).Nonempty
    · simp only [h, ↓reduceDIte, DetTree.isReduced_pick_iff]
      have he : argmaxScore (fun x ↦ worstCaseMarginal f p x ψ)
          (Finset.univ \ ψ.dom) h ∉ ψ.dom :=
        (Finset.mem_sdiff.mp (argmaxScore_mem _ _ h)).2
      exact ⟨he, fun o ↦ isReduced_wcCardGreedyTree f p t (ψ.extend _ o)⟩
    · simp only [h, ↓reduceDIte, DetTree.isReduced_done]

/-- Adaptive worst-case greedy deterministic policy (`Algorithm 2`) with cardinality budget
`k`. -/
noncomputable def wcCardGreedyDet [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (k : ℕ) : DetPolicy E O :=
  ⟨wcCardGreedyTree f p k ⊥, isReduced_wcCardGreedyTree f p k ⊥⟩

/-- At horizon `0`, `wcCardGreedyDet f p 0` equals `DetPolicy.done`. -/
@[simp]
theorem wcCardGreedyDet_zero [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    wcCardGreedyDet f p 0 = .done := by
  ext : 1
  rfl

/-- At horizon `0`, `wcCardGreedyTree` terminates immediately with `.done`. -/
@[simp]
theorem wcCardGreedyTree_zero [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (ψ : PartialRealization E O) :
    wcCardGreedyTree f p 0 ψ = .done := by
  rw [wcCardGreedyTree.eq_1]

/-- One-step greedy unfolding formula for `wcCardGreedyTree` at horizon `t + 1`. -/
theorem wcCardGreedyTree_succ [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (t : ℕ) (ψ : PartialRealization E O) :
    wcCardGreedyTree f p (t + 1) ψ =
      if h : (Finset.univ \ ψ.dom).Nonempty then
        let e := argmaxScore (fun x ↦ worstCaseMarginal f p x ψ) (Finset.univ \ ψ.dom) h
        .pick e (fun o ↦ wcCardGreedyTree f p t (ψ.extend e o))
      else .done := by
  rw [wcCardGreedyTree.eq_2]

/-- Underlying decision tree of `wcCardGreedyDet f p k`. -/
@[simp]
theorem tree_wcCardGreedyDet [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (k : ℕ) :
    (wcCardGreedyDet f p k).tree = wcCardGreedyTree f p k ⊥ := by
  unfold wcCardGreedyDet
  rfl

private lemma truncate_wcCardGreedyTree [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    ∀ (l k : ℕ) (ψ : PartialRealization E O),
      (wcCardGreedyTree f p k ψ).truncate l = wcCardGreedyTree f p (min l k) ψ
  | 0, k, ψ => by simp
  | l + 1, 0, ψ => by simp
  | l + 1, k + 1, ψ => by
    have hmin : min (l + 1) (k + 1) = min l k + 1 := by omega
    rw [wcCardGreedyTree.eq_2, hmin, wcCardGreedyTree.eq_2]
    by_cases h : (Finset.univ \ ψ.dom).Nonempty
    · simp only [h, ↓reduceDIte, DetTree.truncate_succ_pick]
      congr 1
      funext o
      exact truncate_wcCardGreedyTree f p l k (ψ.extend _ o)
    · simp only [h, ↓reduceDIte, DetTree.truncate_done]

/-- Truncating `wcCardGreedyDet f p k` to depth `l` yields `wcCardGreedyDet f p (min l k)`. -/
theorem truncate_wcCardGreedyDet [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (l k : ℕ) :
    (wcCardGreedyDet f p k).truncate l = wcCardGreedyDet f p (min l k) := by
  ext : 1
  rw [DetPolicy.tree_truncate]
  exact truncate_wcCardGreedyTree f p l k ⊥

/-- When `l ≤ k`, truncating `wcCardGreedyDet f p k` to depth `l` yields
`wcCardGreedyDet f p l`. -/
theorem truncate_wcCardGreedyDet_of_le [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) {l k : ℕ} (hlk : l ≤ k) :
    (wcCardGreedyDet f p k).truncate l = wcCardGreedyDet f p l := by
  rw [truncate_wcCardGreedyDet, Nat.min_eq_left hlk]

/-- Along every realization `φ`, `wcCardGreedyDet f p k` selects at most `k` items. -/
theorem card_selectedSet_wcCardGreedyDet_le [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (k : ℕ) (φ : E → O) :
    ((wcCardGreedyDet f p k).selectedSet φ).card ≤ k := by
  simpa [truncate_wcCardGreedyDet_of_le f p le_rfl] using
    DetPolicy.card_selectedSet_truncate_le (wcCardGreedyDet f p k) k φ

/-- `wcCardGreedyDet f p k` is feasible for the cardinality constraint
`{S : Finset E | S.card ≤ k}`. -/
theorem isFeasibleDetPolicy_wcCardGreedyDet [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (k : ℕ) :
    IsFeasibleDetPolicy {S : Finset E | S.card ≤ k} p (wcCardGreedyDet f p k) := by
  rw [isFeasibleDetPolicy_iff]
  intro φ _
  exact card_selectedSet_wcCardGreedyDet_le f p k φ

private lemma wcCardGreedyTree_step_cases [Fintype E] [Fintype O] [DecidableEq E]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (φ : E → O) :
    ∀ (t : ℕ) (ψ : PartialRealization E O), ψ.ConsistentWith φ →
      let S0 := ψ.dom ∪ (wcCardGreedyTree f p t ψ).selectedSet φ
      let S1 := ψ.dom ∪ (wcCardGreedyTree f p (t + 1) ψ).selectedSet φ
      (S0 = Finset.univ ∧ S1 = Finset.univ) ∨
        (∃ e ∉ S0, S1 = insert e S0 ∧
          ∀ x ∉ S0,
            worstCaseMarginal f p x (PartialRealization.ofRestrict S0 φ) ≤
              worstCaseMarginal f p e (PartialRealization.ofRestrict S0 φ))
  | 0, ψ, hψ => by
    dsimp only
    rw [wcCardGreedyTree.eq_1, DetTree.selectedSet_done, Finset.union_empty,
      wcCardGreedyTree.eq_2]
    by_cases h : (Finset.univ \ ψ.dom).Nonempty
    · right
      let e := argmaxScore (fun x ↦ worstCaseMarginal f p x ψ) (Finset.univ \ ψ.dom) h
      have he_not : e ∉ ψ.dom := (Finset.mem_sdiff.mp (argmaxScore_mem _ _ h)).2
      refine ⟨e, he_not, ?_, ?_⟩
      · simp only [h, ↓reduceDIte, DetTree.selectedSet_pick, wcCardGreedyTree.eq_1,
          DetTree.selectedSet_done, Finset.insert_empty]
        rw [Finset.union_comm, Finset.singleton_union]
      · intro x hx
        rw [ofRestrict_dom_eq_of_consistentWith hψ]
        exact score_le_argmaxScore (fun x ↦ worstCaseMarginal f p x ψ) _ h
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
    · left
      have huniv : ψ.dom = Finset.univ := by
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
        exact Finset.Subset.antisymm (Finset.subset_univ _) h
      simp [huniv]
  | t + 1, ψ, hψ => by
    dsimp only
    rw [wcCardGreedyTree.eq_2, wcCardGreedyTree.eq_2]
    by_cases h : (Finset.univ \ ψ.dom).Nonempty
    · simp only [h, ↓reduceDIte, DetTree.selectedSet_pick]
      let e₀ := argmaxScore (fun x ↦ worstCaseMarginal f p x ψ) (Finset.univ \ ψ.dom) h
      have he₀_not : e₀ ∉ ψ.dom := (Finset.mem_sdiff.mp (argmaxScore_mem _ _ h)).2
      have hψ' : (ψ.extend e₀ (φ e₀)).ConsistentWith φ :=
        (PartialRealization.extend_consistentWith_iff he₀_not).mpr ⟨hψ, rfl⟩
      have hs0 :
          ψ.dom ∪ insert e₀ ((wcCardGreedyTree f p t (ψ.extend e₀ (φ e₀))).selectedSet φ) =
            (ψ.extend e₀ (φ e₀)).dom ∪
              (wcCardGreedyTree f p t (ψ.extend e₀ (φ e₀))).selectedSet φ := by
        rw [PartialRealization.dom_extend, Finset.union_insert, Finset.insert_union]
      have hs1 :
          ψ.dom ∪
              insert e₀ ((wcCardGreedyTree f p (t + 1) (ψ.extend e₀ (φ e₀))).selectedSet φ) =
            (ψ.extend e₀ (φ e₀)).dom ∪
              (wcCardGreedyTree f p (t + 1) (ψ.extend e₀ (φ e₀))).selectedSet φ := by
        rw [PartialRealization.dom_extend, Finset.union_insert, Finset.insert_union]
      rw [hs0, hs1]
      exact wcCardGreedyTree_step_cases f p φ t (ψ.extend e₀ (φ e₀)) hψ'
    · left
      have huniv : ψ.dom = Finset.univ := by
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
        exact Finset.Subset.antisymm (Finset.subset_univ _) h
      simp [huniv]

/-- One-step greedy progress recurrence (`eq:f`) for `wcCardGreedyDet`: for any `1 ≤ k`, `t : ℕ`,
and `φ ∈ p.support`, the residual gap to `worstCaseOpt` is at most `k` times the `t`-th step
gain. -/
theorem worstCaseOpt_sub_le_mul_wcCardGreedyDet_step [Fintype E] [Fintype O] [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (hmd : IsMinimalDependent f p) {k : ℕ} (_hk : 1 ≤ k) (t : ℕ) {φ : E → O}
    (hφ : φ ∈ p.support) :
    worstCaseOpt {S : Finset E | S.card ≤ k} f p -
        f ((wcCardGreedyDet f p t).selectedSet φ) φ ≤
      (k : ℝ) *
        (f ((wcCardGreedyDet f p (t + 1)).selectedSet φ) φ -
          f ((wcCardGreedyDet f p t).selectedSet φ) φ) := by
  have h0_mem : (∅ : Finset E) ∈ {S : Finset E | S.card ≤ k} := by simp
  obtain ⟨d_star, hfeas, hopt_eq⟩ := exists_isFeasibleDetPolicy_worstCaseOpt_eq h0_mem f p
  have hcases :=
    wcCardGreedyTree_step_cases f p φ t ⊥ (PartialRealization.bot_consistentWith φ)
  dsimp only at hcases
  simp only [PartialRealization.dom_bot, Finset.empty_union] at hcases
  change (let S0 := (wcCardGreedyDet f p t).selectedSet φ;
      let S1 := (wcCardGreedyDet f p (t + 1)).selectedSet φ;
      (S0 = Finset.univ ∧ S1 = Finset.univ) ∨
        (∃ e ∉ S0, S1 = insert e S0 ∧
          ∀ x ∉ S0,
            worstCaseMarginal f p x (PartialRealization.ofRestrict S0 φ) ≤
              worstCaseMarginal f p e (PartialRealization.ofRestrict S0 φ))) at hcases
  rcases hcases with ⟨hs0, hs1⟩ | ⟨e, _, hs1, hmax⟩
  · rw [hs0, hs1, sub_self, mul_zero, ← hopt_eq]
    have h1 : detWorstCaseUtility f p d_star ≤ f (d_star.selectedSet φ) φ :=
      detWorstCaseUtility_le f d_star hφ
    have h2 : f (d_star.selectedSet φ) φ ≤ f Finset.univ φ :=
      (hwm.isPointwiseMonotone hmd) φ hφ (Finset.subset_univ _)
    linarith
  · let S0 := (wcCardGreedyDet f p t).selectedSet φ
    let S1 := (wcCardGreedyDet f p (t + 1)).selectedSet φ
    let ψ0 := PartialRealization.ofRestrict S0 φ
    have hc0 : ψ0.ConsistentWith φ := PartialRealization.ofRestrict_consistentWith_self S0 φ
    have hpos0 : 0 < probConsistent p ψ0 := probConsistent_pos_iff.mpr ⟨φ, hφ, hc0⟩
    have hwc_nonneg : 0 ≤ worstCaseMarginal f p e ψ0 := hwm.worstCaseMarginal_nonneg hpos0 e
    have ho : φ e ∈ condOutcomes p e ψ0 := mem_condOutcomes_iff.mpr ⟨φ, hφ, hc0, rfl⟩
    have hwc_le_step : worstCaseMarginal f p e ψ0 ≤ f S1 φ - f S0 φ := by
      have hle := worstCaseMarginal_le_of_mem_condOutcomes f ho
      have hs1' : S1 = insert e S0 := hs1
      have hext : ψ0.extend e (φ e) = PartialRealization.ofRestrict S1 φ := by
        rw [hs1']
        exact PartialRealization.extend_eq_ofRestrict S0 φ e
      rw [PartialRealization.dom_ofRestrict, hext, ← hs1',
        hmd.condUtility_ofRestrict S1 hφ, hmd.condUtility_ofRestrict S0 hφ] at hle
      exact hle
    obtain ⟨φ_star, hφs, _, hbound⟩ :=
      exists_selectedSet_detWorstCaseUtility_sub_le hwm hws hmd hφ hc0 d_star
    have hterm :
        ∀ x ∈ d_star.selectedSet φ_star,
          worstCaseMarginal f p x ψ0 ≤ worstCaseMarginal f p e ψ0 := by
      intro x _
      by_cases hx0 : x ∈ S0
      · have hxdom : x ∈ ψ0.dom := by simpa [ψ0] using hx0
        rw [worstCaseMarginal_of_mem f p hxdom]
        exact hwc_nonneg
      · exact hmax x hx0
    have hcard_star : (d_star.selectedSet φ_star).card ≤ k :=
      (isFeasibleDetPolicy_iff.mp hfeas) φ_star hφs
    have hsum_le :
        (∑ x ∈ d_star.selectedSet φ_star, worstCaseMarginal f p x ψ0) ≤
          (k : ℝ) * (f S1 φ - f S0 φ) :=
      calc
        ∑ x ∈ d_star.selectedSet φ_star, worstCaseMarginal f p x ψ0
            ≤ ∑ _ ∈ d_star.selectedSet φ_star, worstCaseMarginal f p e ψ0 :=
              Finset.sum_le_sum hterm
        _ = ((d_star.selectedSet φ_star).card : ℝ) * worstCaseMarginal f p e ψ0 := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k : ℝ) * worstCaseMarginal f p e ψ0 :=
            mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hcard_star) hwc_nonneg
        _ ≤ (k : ℝ) * (f S1 φ - f S0 φ) :=
            mul_le_mul_of_nonneg_left hwc_le_step (Nat.cast_nonneg k)
    rw [PartialRealization.dom_ofRestrict, hopt_eq] at hbound
    exact hbound.trans hsum_le

/-- `l`-step prefix guarantee (`eq:last`) for `wcCardGreedyDet`: for any `k, l : ℕ`, running
`wcCardGreedyDet` for `l` steps achieves at least `1 - exp (-l / k)` of the `k`-cardinality
optimum `worstCaseOpt {S | S.card ≤ k} f p`. -/
theorem one_sub_exp_mul_worstCaseOpt_le_wcCardGreedyDet [Fintype E] [Fintype O] [DecidableEq E]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf0 : ∀ S φ, 0 ≤ f S φ)
    (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (hmd : IsMinimalDependent f p) (k l : ℕ) :
    (1 - Real.exp (-(l : ℝ) / (k : ℝ))) * worstCaseOpt {S : Finset E | S.card ≤ k} f p ≤
      detWorstCaseUtility f p (wcCardGreedyDet f p l) := by
  by_cases hk : k = 0
  · subst hk
    simp only [Nat.cast_zero, div_zero, Real.exp_zero, sub_self, zero_mul]
    exact detWorstCaseUtility_nonneg hf0 p (wcCardGreedyDet f p l)
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have h0_mem : (∅ : Finset E) ∈ {S : Finset E | S.card ≤ k} := by simp
    let opt := worstCaseOpt {S : Finset E | S.card ≤ k} f p
    have hopt_nonneg : 0 ≤ opt := worstCaseOpt_nonneg h0_mem hf0 p
    have hq_nonneg : 0 ≤ (1 : ℝ) - 1 / (k : ℝ) := by
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      rw [sub_nonneg, div_le_one hk_pos]
      exact hk_ge1
    refine le_detWorstCaseUtility_iff.mpr fun φ hφ ↦ ?_
    have hrec : ∀ t : ℕ,
        opt - f ((wcCardGreedyDet f p t).selectedSet φ) φ ≤
          (1 - 1 / (k : ℝ)) ^ t * opt := by
      intro t
      induction t with
      | zero =>
        rw [wcCardGreedyDet_zero, DetPolicy.selectedSet_done, pow_zero, one_mul]
        exact sub_le_self opt (hf0 ∅ φ)
      | succ t ih =>
        have hstep := worstCaseOpt_sub_le_mul_wcCardGreedyDet_step hwm hws hmd hk1 t hφ
        have hmul :
            (k : ℝ) * (opt - f ((wcCardGreedyDet f p (t + 1)).selectedSet φ) φ) ≤
              ((k : ℝ) - 1) * (opt - f ((wcCardGreedyDet f p t).selectedSet φ) φ) := by
          dsimp only [opt] at hstep ⊢
          linarith
        have hstep_div :
            opt - f ((wcCardGreedyDet f p (t + 1)).selectedSet φ) φ ≤
              (1 - 1 / (k : ℝ)) * (opt - f ((wcCardGreedyDet f p t).selectedSet φ) φ) := by
          have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
          have hdiv := div_le_div_of_nonneg_right hmul hk_pos.le
          rw [mul_div_cancel_left₀ _ hk_ne, mul_div_right_comm, sub_div, div_self hk_ne] at hdiv
          exact hdiv
        calc
          opt - f ((wcCardGreedyDet f p (t + 1)).selectedSet φ) φ
              ≤ (1 - 1 / (k : ℝ)) * (opt - f ((wcCardGreedyDet f p t).selectedSet φ) φ) :=
                hstep_div
          _ ≤ (1 - 1 / (k : ℝ)) * ((1 - 1 / (k : ℝ)) ^ t * opt) :=
              mul_le_mul_of_nonneg_left ih hq_nonneg
          _ = (1 - 1 / (k : ℝ)) ^ (t + 1) * opt := by rw [pow_succ']; ring
    have hexp_one : (1 : ℝ) - 1 / (k : ℝ) ≤ Real.exp (-(1 : ℝ) / (k : ℝ)) := by
      have h := Real.add_one_le_exp (-(1 : ℝ) / (k : ℝ))
      rw [neg_div] at h ⊢
      linarith
    have hexp_pow : (1 - 1 / (k : ℝ)) ^ l ≤ Real.exp (-(l : ℝ) / (k : ℝ)) := by
      calc
        (1 - 1 / (k : ℝ)) ^ l ≤ (Real.exp (-(1 : ℝ) / (k : ℝ))) ^ l :=
            pow_le_pow_left₀ hq_nonneg hexp_one l
        _ = Real.exp ((l : ℝ) * (-(1 : ℝ) / (k : ℝ))) := (Real.exp_nat_mul _ l).symm
        _ = Real.exp (-(l : ℝ) / (k : ℝ)) := by congr 1; ring
    have hgap :
        opt - f ((wcCardGreedyDet f p l).selectedSet φ) φ ≤
          Real.exp (-(l : ℝ) / (k : ℝ)) * opt :=
      (hrec l).trans (mul_le_mul_of_nonneg_right hexp_pow hopt_nonneg)
    dsimp only [opt] at hgap ⊢
    linarith

/-- **Theorem 2** (`thm:2`): under worst-case monotonicity, worst-case submodularity, and minimal
dependency, `wcCardGreedyDet f p k` achieves at least a `1 - 1 / e` fraction of `worstCaseOpt`
subject to cardinality constraint `{S : Finset E | S.card ≤ k}`. -/
theorem one_sub_inv_exp_mul_worstCaseOpt_le_wcCardGreedyDet [Fintype E] [Fintype O]
    [DecidableEq E] {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf0 : ∀ S φ, 0 ≤ f S φ)
    (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (hmd : IsMinimalDependent f p) (k : ℕ) :
    (1 - (Real.exp 1)⁻¹) * worstCaseOpt {S : Finset E | S.card ≤ k} f p ≤
      detWorstCaseUtility f p (wcCardGreedyDet f p k) := by
  by_cases hk : k = 0
  · subst hk
    have h0_mem : (∅ : Finset E) ∈ {S : Finset E | S.card ≤ 0} := by simp
    have hopt_le :
        worstCaseOpt {S : Finset E | S.card ≤ 0} f p ≤
          detWorstCaseUtility f p (wcCardGreedyDet f p 0) := by
      refine worstCaseOpt_le_of_forall h0_mem fun d hfeas ↦ ?_
      refine le_detWorstCaseUtility_iff.mpr fun φ hφ ↦ ?_
      have hcard0 : (d.selectedSet φ).card ≤ 0 := (isFeasibleDetPolicy_iff.mp hfeas) φ hφ
      have hsel : d.selectedSet φ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard0)
      rw [wcCardGreedyDet_zero, DetPolicy.selectedSet_done, ← hsel]
      exact detWorstCaseUtility_le f d hφ
    have hopt_nonneg : 0 ≤ worstCaseOpt {S : Finset E | S.card ≤ 0} f p :=
      worstCaseOpt_nonneg h0_mem hf0 p
    have hcoeff : (1 : ℝ) - (Real.exp 1)⁻¹ ≤ 1 := by
      have hexp : 0 ≤ (Real.exp 1)⁻¹ := by positivity
      linarith
    calc
      (1 - (Real.exp 1)⁻¹) * worstCaseOpt {S : Finset E | S.card ≤ 0} f p
          ≤ 1 * worstCaseOpt {S : Finset E | S.card ≤ 0} f p :=
            mul_le_mul_of_nonneg_right hcoeff hopt_nonneg
      _ = worstCaseOpt {S : Finset E | S.card ≤ 0} f p := one_mul _
      _ ≤ detWorstCaseUtility f p (wcCardGreedyDet f p 0) := hopt_le
  · have h := one_sub_exp_mul_worstCaseOpt_le_wcCardGreedyDet hf0 hwm hws hmd k k
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have hdiv : -(k : ℝ) / (k : ℝ) = -1 := by
      rw [neg_div, div_self hk_ne]
    rwa [hdiv, Real.exp_neg] at h

end CardGreedy

end Papers.arxiv_2107_11333
