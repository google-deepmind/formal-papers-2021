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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Deterministic Execution Traces and Adversarial Realization Construction

This module formalizes deterministic policy execution traces and the adversarial realization
construction from Sections 4.1, 4.2, and 5.2 of Shaojie Tang, "Robust Adaptive Submodular
Maximization" (`arXiv:2107.11333v4`):

* **Execution traces (`detTraceTree`, `detTrace`, `tracePrefixSet`, `tracePrefixObs`)**: the
  ordered list of ground items selected along a full realization `φ`, together with its prefix
  sets `S_t` and prefix partial realizations `ψ_t`.
* **Telescoping lower bound (`sum_worstCaseMarginal_tracePrefixObs_le`)**: for any minimally
  dependent objective `f` and `φ ∈ p.support`, the sum of step-wise worst-case marginal gains
  along `detTrace d φ` is at most `f (d.selectedSet φ) φ - f ∅ φ`.
* **Adversarial realization construction (`exists_adversarial_realization`,
  `detWorstCaseUtility_le_add_sum_adversarial`)**: given `0 < probConsistent p ψ₀` and any
  deterministic policy `d_star`, constructs a realization `φ_star ∈ p.support` consistent with
  `ψ₀` on which `d_star`'s utility gain on top of `ψ₀` equals its accumulated worst-case
  marginals, together with the submodular marginal comparison
  (`worstCaseMarginal_joinConsistent_le`, `exists_selectedSet_detWorstCaseUtility_sub_le`).

## Standard axioms

All definitions and theorems in this module rely only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2107_11333

open AdaptiveSubmodular

section ExecutionTrace

variable {E O : Type*}

/-! ### Deterministic execution traces and prefixes -/

/-- Ordered list of ground items selected when executing a deterministic decision tree `tr` along
full realization `φ`. -/
def detTraceTree : DetTree E O → (E → O) → List E
  | .done, _ => []
  | .pick e next, φ => e :: detTraceTree (next (φ e)) φ

/-- Executing the terminal tree `.done` produces the empty trace `[]`. -/
@[simp]
theorem detTraceTree_done (φ : E → O) :
    detTraceTree (.done : DetTree E O) φ = [] := by
  unfold detTraceTree
  rfl

/-- Executing `.pick e next` along `φ` prepends `e` to the trace of `next (φ e)`. -/
@[simp]
theorem detTraceTree_pick (e : E) (next : O → DetTree E O) (φ : E → O) :
    detTraceTree (.pick e next) φ = e :: detTraceTree (next (φ e)) φ := by
  apply detTraceTree.eq_2

/-- Ordered list of ground items selected when executing a reduced deterministic policy `d` along
full realization `φ`. -/
def detTrace (d : DetPolicy E O) (φ : E → O) : List E :=
  detTraceTree d.tree φ

/-- Definitional formula for `detTrace`. -/
theorem detTrace_def (d : DetPolicy E O) (φ : E → O) :
    detTrace d φ = detTraceTree d.tree φ := by
  unfold detTrace
  rfl

/-- The trivial deterministic policy `DetPolicy.done` produces the empty trace `[]`. -/
@[simp]
theorem detTrace_done (φ : E → O) :
    detTrace (.done : DetPolicy E O) φ = [] := by
  rw [detTrace_def]
  exact detTraceTree_done φ

private lemma nodup_detTraceTree_and_notMem (tr : DetTree E O)
    {ψ : PartialRealization E O} (htr : tr.IsReduced ψ) (φ : E → O) :
    (detTraceTree tr φ).Nodup ∧ ∀ x ∈ detTraceTree tr φ, x ∉ ψ.dom := by
  induction tr generalizing ψ with
  | done => simp
  | pick e next ih =>
    rcases htr with ⟨heψ, hnext⟩
    obtain ⟨hnodup, hnotmem⟩ := ih (φ e) (hnext (φ e))
    have he_not_tail : e ∉ detTraceTree (next (φ e)) φ := fun hmem ↦
      hnotmem e hmem (PartialRealization.mem_dom_extend_iff.mpr (Or.inl rfl))
    refine ⟨List.nodup_cons.mpr ⟨he_not_tail, hnodup⟩, fun x hx ↦ ?_⟩
    simp only [detTraceTree_pick, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact heψ
    · intro hxψ
      exact hnotmem x hx (PartialRealization.mem_dom_extend_iff.mpr (Or.inr hxψ))

/-- For any reduced deterministic policy `d` and realization `φ`, `detTrace d φ` has no duplicate
elements. -/
theorem nodup_detTrace (d : DetPolicy E O) (φ : E → O) :
    (detTrace d φ).Nodup := by
  rw [detTrace_def]
  exact (nodup_detTraceTree_and_notMem d.tree d.reduced φ).1

private lemma mem_detTraceTree_iff (tr : DetTree E O) (φ : E → O) (x : E) :
    x ∈ detTraceTree tr φ ↔ x ∈ tr.selectedSet φ := by
  induction tr with
  | done => simp
  | pick e next ih =>
    rw [detTraceTree_pick, List.mem_cons, DetTree.mem_selectedSet_pick_iff, ih (φ e)]

/-- Membership in `detTrace d φ` coincides with membership in `d.selectedSet φ`. -/
@[simp]
theorem mem_detTrace_iff (d : DetPolicy E O) (φ : E → O) (x : E) :
    x ∈ detTrace d φ ↔ x ∈ d.selectedSet φ := by
  rw [detTrace_def, DetPolicy.selectedSet_def]
  exact mem_detTraceTree_iff d.tree φ x

/-- Converting `detTrace d φ` to a `Finset` yields `d.selectedSet φ`. -/
@[simp]
theorem toFinset_detTrace [DecidableEq E] (d : DetPolicy E O) (φ : E → O) :
    (detTrace d φ).toFinset = d.selectedSet φ := by
  ext x
  rw [List.mem_toFinset, mem_detTrace_iff]

/-- The cardinality of `d.selectedSet φ` equals the length of `detTrace d φ`. -/
theorem card_selectedSet_eq_length_detTrace (d : DetPolicy E O) (φ : E → O) :
    (d.selectedSet φ).card = (detTrace d φ).length := by
  classical
  rw [← toFinset_detTrace, List.toFinset_card_of_nodup (nodup_detTrace d φ)]

/-- Set of the first `t` items selected by deterministic policy `d` along full realization `φ`. -/
noncomputable def tracePrefixSet [DecidableEq E] (d : DetPolicy E O) (φ : E → O) (t : ℕ) :
    Finset E :=
  ((detTrace d φ).take t).toFinset

/-- Definitional formula for `tracePrefixSet`. -/
theorem tracePrefixSet_def [DecidableEq E] (d : DetPolicy E O) (φ : E → O) (t : ℕ) :
    tracePrefixSet d φ t = ((detTrace d φ).take t).toFinset := by
  unfold tracePrefixSet
  rfl

/-- Partial realization observed after the first `t` steps of deterministic policy `d` along
`φ`. -/
noncomputable def tracePrefixObs [DecidableEq E] (d : DetPolicy E O) (φ : E → O) (t : ℕ) :
    PartialRealization E O :=
  PartialRealization.ofRestrict (tracePrefixSet d φ t) φ

/-- Definitional formula for `tracePrefixObs`. -/
theorem tracePrefixObs_def [DecidableEq E] (d : DetPolicy E O) (φ : E → O) (t : ℕ) :
    tracePrefixObs d φ t = PartialRealization.ofRestrict (tracePrefixSet d φ t) φ := by
  unfold tracePrefixObs
  rfl

/-- At `t = 0`, `tracePrefixSet d φ 0` is empty. -/
@[simp]
theorem tracePrefixSet_zero [DecidableEq E] (d : DetPolicy E O) (φ : E → O) :
    tracePrefixSet d φ 0 = ∅ := by
  rw [tracePrefixSet_def, List.take_zero, List.toFinset_nil]

/-- At `t = 0`, `tracePrefixObs d φ 0` is the empty partial realization `⊥`. -/
@[simp]
theorem tracePrefixObs_zero [DecidableEq E] (d : DetPolicy E O) (φ : E → O) :
    tracePrefixObs d φ 0 = ⊥ := by
  rw [tracePrefixObs_def, tracePrefixSet_zero, PartialRealization.ofRestrict_empty]

/-- The observed domain of `tracePrefixObs d φ t` is `tracePrefixSet d φ t`. -/
@[simp]
theorem dom_tracePrefixObs [DecidableEq E] (d : DetPolicy E O) (φ : E → O) (t : ℕ) :
    (tracePrefixObs d φ t).dom = tracePrefixSet d φ t := by
  rw [tracePrefixObs_def, PartialRealization.dom_ofRestrict]

/-- Every prefix partial realization `tracePrefixObs d φ t` is consistent with `φ`. -/
theorem tracePrefixObs_consistentWith_self [DecidableEq E] (d : DetPolicy E O) (φ : E → O)
    (t : ℕ) :
    (tracePrefixObs d φ t).ConsistentWith φ := by
  rw [tracePrefixObs_def]
  exact PartialRealization.ofRestrict_consistentWith_self _ φ

/-- The prefix set `tracePrefixSet d φ t` is monotone in the step count `t`. -/
theorem tracePrefixSet_mono [DecidableEq E] (d : DetPolicy E O) (φ : E → O) :
    Monotone (tracePrefixSet d φ) := by
  intro a b hab x hx
  rw [tracePrefixSet_def, List.mem_toFinset] at hx ⊢
  exact (List.take_prefix_take_left hab).subset hx

/-- The prefix partial realization `tracePrefixObs d φ t` is monotone in the step count `t`. -/
theorem tracePrefixObs_mono [DecidableEq E] (d : DetPolicy E O) (φ : E → O) :
    Monotone (tracePrefixObs d φ) := fun _ _ hab ↦ by
  rw [tracePrefixObs_def, tracePrefixObs_def]
  exact PartialRealization.ofRestrict_mono φ (tracePrefixSet_mono d φ hab)

/-- For `t < (detTrace d φ).length`, `tracePrefixSet d φ (t + 1)` inserts the `t`-th item into
`tracePrefixSet d φ t`. -/
theorem tracePrefixSet_succ [DecidableEq E] (d : DetPolicy E O) (φ : E → O) {t : ℕ}
    (ht : t < (detTrace d φ).length) :
    tracePrefixSet d φ (t + 1) = insert ((detTrace d φ)[t]) (tracePrefixSet d φ t) := by
  rw [tracePrefixSet_def, tracePrefixSet_def, List.take_succ_eq_append_getElem ht]
  ext x
  simp only [List.mem_toFinset, Finset.mem_insert, List.mem_append, List.mem_singleton, or_comm]

/-- For `t < (detTrace d φ).length`, the `t`-th item `(detTrace d φ)[t]` has not yet appeared in
`tracePrefixSet d φ t`. -/
theorem getElem_notMem_tracePrefixSet [DecidableEq E] (d : DetPolicy E O) (φ : E → O) {t : ℕ}
    (ht : t < (detTrace d φ).length) :
    (detTrace d φ)[t] ∉ tracePrefixSet d φ t := by
  rw [tracePrefixSet_def, List.mem_toFinset, List.mem_take_iff_getElem]
  rintro ⟨i, hi, heq⟩
  have hit : i < (detTrace d φ).length := lt_of_lt_of_le hi (min_le_right _ _)
  have heqi : i = t := ((nodup_detTrace d φ).getElem_inj_iff (hi := hit) (hj := ht)).mp heq
  omega

/-- For `t < (detTrace d φ).length`, `tracePrefixObs d φ (t + 1)` extends `tracePrefixObs d φ t`
by observing `φ ((detTrace d φ)[t])` at `(detTrace d φ)[t]`. -/
theorem tracePrefixObs_succ [DecidableEq E] (d : DetPolicy E O) (φ : E → O) {t : ℕ}
    (ht : t < (detTrace d φ).length) :
    tracePrefixObs d φ (t + 1) =
      (tracePrefixObs d φ t).extend ((detTrace d φ)[t]) (φ ((detTrace d φ)[t])) := by
  rw [tracePrefixObs_def, tracePrefixObs_def, tracePrefixSet_succ d φ ht,
    PartialRealization.extend_eq_ofRestrict]

/-- The cardinality of `tracePrefixSet d φ t` is at most `t`. -/
theorem card_tracePrefixSet_le [DecidableEq E] (d : DetPolicy E O) (φ : E → O) (t : ℕ) :
    (tracePrefixSet d φ t).card ≤ t := by
  rw [tracePrefixSet_def]
  exact (List.toFinset_card_le _).trans (List.length_take_le t _)

/-- For `t ≤ (detTrace d φ).length`, `tracePrefixSet d φ t` has cardinality exactly `t`. -/
theorem card_tracePrefixSet [DecidableEq E] (d : DetPolicy E O) (φ : E → O) {t : ℕ}
    (ht : t ≤ (detTrace d φ).length) :
    (tracePrefixSet d φ t).card = t := by
  rw [tracePrefixSet_def, List.toFinset_card_of_nodup (List.Pairwise.take (nodup_detTrace d φ)),
    List.length_take_of_le ht]

/-- At `t = (detTrace d φ).length`, `tracePrefixSet` recovers `d.selectedSet φ`. -/
theorem tracePrefixSet_length [DecidableEq E] (d : DetPolicy E O) (φ : E → O) :
    tracePrefixSet d φ (detTrace d φ).length = d.selectedSet φ := by
  rw [tracePrefixSet_def, List.take_length, toFinset_detTrace]

/-- At `t = (detTrace d φ).length`, `tracePrefixObs` recovers `d.finalObs φ`. -/
theorem tracePrefixObs_length [DecidableEq E] (d : DetPolicy E O) (φ : E → O) :
    tracePrefixObs d φ (detTrace d φ).length = d.finalObs φ := by
  rw [tracePrefixObs_def, tracePrefixSet_length, DetPolicy.finalObs_def]

/-- Every prefix set `tracePrefixSet d φ t` is contained in `d.selectedSet φ`. -/
theorem tracePrefixSet_subset_selectedSet [DecidableEq E] (d : DetPolicy E O) (φ : E → O)
    (t : ℕ) :
    tracePrefixSet d φ t ⊆ d.selectedSet φ := by
  rw [← tracePrefixSet_length d φ]
  by_cases ht : t ≤ (detTrace d φ).length
  · exact tracePrefixSet_mono d φ ht
  · have hge : (detTrace d φ).length ≤ t := le_of_not_ge ht
    rw [tracePrefixSet_def, tracePrefixSet_def, List.take_of_length_le hge, List.take_length]

/-- Every prefix observation `tracePrefixObs d φ t` is bounded above by `d.finalObs φ`. -/
theorem tracePrefixObs_le_finalObs [DecidableEq E] (d : DetPolicy E O) (φ : E → O) (t : ℕ) :
    tracePrefixObs d φ t ≤ d.finalObs φ := by
  rw [← tracePrefixObs_length d φ, tracePrefixObs_def, tracePrefixObs_def]
  exact PartialRealization.ofRestrict_mono φ
    (by rw [tracePrefixSet_length]; exact tracePrefixSet_subset_selectedSet d φ t)

end ExecutionTrace

section Helpers

private lemma joinConsistent_ofRestrict_eq {E O : Type*} [DecidableEq E]
    (ψ : PartialRealization E O) (S : Finset E) (φ : E → O) :
    PartialRealization.joinConsistent ψ (PartialRealization.ofRestrict S φ) φ =
      PartialRealization.ofRestrict (ψ.dom ∪ S) φ := by
  refine PartialRealization.eq_of_dom_eq ?_ fun x ↦ rfl
  simp only [PartialRealization.dom_joinConsistent, PartialRealization.dom_ofRestrict]

private lemma ofRestrict_dom_eq_of_consistentWith {E O : Type*}
    {ψ : PartialRealization E O} {φ : E → O} (hc : ψ.ConsistentWith φ) :
    PartialRealization.ofRestrict ψ.dom φ = ψ := by
  refine PartialRealization.eq_of_dom_eq (PartialRealization.dom_ofRestrict _ _) fun x ↦ ?_
  rw [PartialRealization.val_ofRestrict]
  exact (hc ⟨x.1, x.2⟩).symm

private lemma sum_fin_cons {α : Type*} {l : List α} (a : α) (l' : List α) (h : l = a :: l')
    (F : α → List α → ℝ) :
    (∑ i : Fin l.length, F (l[i.val]) (l.take i.val)) =
      F a [] + ∑ j : Fin l'.length, F (l'[j.val]) (a :: l'.take j.val) := by
  subst h
  change (∑ i : Fin (l'.length + 1), F ((a :: l')[i.val]) ((a :: l').take i.val)) = _
  rw [Fin.sum_univ_succ]
  simp

private lemma sum_fin_list_congr {α : Type*} {l₁ l₂ : List α} (hl : l₁ = l₂)
    (F : α → List α → ℝ) :
    (∑ i : Fin l₁.length, F (l₁[i.val]) (l₁.take i.val)) =
      ∑ i : Fin l₂.length, F (l₂[i.val]) (l₂.take i.val) := by
  subst hl
  rfl

private lemma sum_fin_list_map {α : Type*} (l : List α) (g : α → ℝ) :
    (∑ i : Fin l.length, g (l[i.val])) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l' ih =>
    change (∑ i : Fin (l'.length + 1), g ((a :: l')[i.val])) = _
    rw [Fin.sum_univ_succ]
    simp [ih]

end Helpers

section TelescopingAndAdversarial

variable {E O : Type*} [Fintype E] [Fintype O] [DecidableEq E]

/-! ### Telescoping lower bound along any realization -/

/-- Along any realization `φ ∈ p.support` under minimal dependency, the sum of step-wise
worst-case marginal gains of deterministic policy `d` is bounded above by
`f (d.selectedSet φ) φ - f ∅ φ`. -/
theorem sum_worstCaseMarginal_tracePrefixObs_le {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hmd : IsMinimalDependent f p) (d : DetPolicy E O) {φ : E → O} (hφ : φ ∈ p.support) :
    ∑ t : Fin (detTrace d φ).length,
        worstCaseMarginal f p ((detTrace d φ)[t.val]) (tracePrefixObs d φ t.val) ≤
      f (d.selectedSet φ) φ - f ∅ φ := by
  have hstep : ∀ t : Fin (detTrace d φ).length,
      worstCaseMarginal f p ((detTrace d φ)[t.val]) (tracePrefixObs d φ t.val) ≤
        f (tracePrefixSet d φ (t.val + 1)) φ - f (tracePrefixSet d φ t.val) φ := fun t ↦ by
    have ho : φ ((detTrace d φ)[t.val]) ∈
        condOutcomes p ((detTrace d φ)[t.val]) (tracePrefixObs d φ t.val) :=
      mem_condOutcomes_iff.mpr ⟨φ, hφ, tracePrefixObs_consistentWith_self d φ t.val, rfl⟩
    have hle := worstCaseMarginal_le_of_mem_condOutcomes f ho
    rw [dom_tracePrefixObs, ← tracePrefixSet_succ d φ t.isLt,
      ← tracePrefixObs_succ d φ t.isLt] at hle
    simp_rw [tracePrefixObs_def] at hle
    rw [hmd.condUtility_ofRestrict (tracePrefixSet d φ (t.val + 1)) hφ,
      hmd.condUtility_ofRestrict (tracePrefixSet d φ t.val) hφ] at hle
    exact hle
  calc
    ∑ t : Fin (detTrace d φ).length,
        worstCaseMarginal f p ((detTrace d φ)[t.val]) (tracePrefixObs d φ t.val)
        ≤ ∑ t : Fin (detTrace d φ).length,
            (f (tracePrefixSet d φ (t.val + 1)) φ - f (tracePrefixSet d φ t.val) φ) :=
          Finset.sum_le_sum fun t _ ↦ hstep t
    _ = ∑ t ∈ Finset.range (detTrace d φ).length,
            (f (tracePrefixSet d φ (t + 1)) φ - f (tracePrefixSet d φ t) φ) := by
          rw [Fin.sum_univ_eq_sum_range (fun t ↦
            f (tracePrefixSet d φ (t + 1)) φ - f (tracePrefixSet d φ t) φ)]
    _ = f (tracePrefixSet d φ (detTrace d φ).length) φ - f (tracePrefixSet d φ 0) φ :=
          Finset.sum_range_sub (fun i ↦ f (tracePrefixSet d φ i) φ) _
    _ = f (d.selectedSet φ) φ - f ∅ φ := by
          rw [tracePrefixSet_length, tracePrefixSet_zero]

/-- Corollary of `sum_worstCaseMarginal_tracePrefixObs_le` when `f` is everywhere nonnegative. -/
theorem sum_worstCaseMarginal_le_f_selectedSet {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hmd : IsMinimalDependent f p) (hf0 : ∀ S φ, 0 ≤ f S φ) (d : DetPolicy E O) {φ : E → O}
    (hφ : φ ∈ p.support) :
    ∑ t : Fin (detTrace d φ).length,
        worstCaseMarginal f p ((detTrace d φ)[t.val]) (tracePrefixObs d φ t.val) ≤
      f (d.selectedSet φ) φ :=
  (sum_worstCaseMarginal_tracePrefixObs_le hmd d hφ).trans (sub_le_self _ (hf0 ∅ φ))

/-! ### Adversarial realization construction and submodular marginal comparison -/

private lemma exists_adversarial_realization_tree {f : Finset E → (E → O) → ℝ}
    {p : PMF (E → O)} (hmd : IsMinimalDependent f p) (tr : DetTree E O)
    {ψ : PartialRealization E O} (hψ : 0 < probConsistent p ψ) :
    ∃ φ_star ∈ p.support, ψ.ConsistentWith φ_star ∧
      f (ψ.dom ∪ (detTraceTree tr φ_star).toFinset) φ_star - f ψ.dom φ_star =
        ∑ i : Fin (detTraceTree tr φ_star).length,
          worstCaseMarginal f p ((detTraceTree tr φ_star)[i.val])
            (PartialRealization.joinConsistent ψ
              (PartialRealization.ofRestrict (((detTraceTree tr φ_star).take i.val).toFinset)
                φ_star)
              φ_star) := by
  induction tr generalizing ψ with
  | done =>
    obtain ⟨φ_star, hφ, hc⟩ := probConsistent_pos_iff.mp hψ
    refine ⟨φ_star, hφ, hc, ?_⟩
    simp
  | pick e next ih =>
    by_cases he : e ∈ ψ.dom
    · let o := ψ.val ⟨e, he⟩
      obtain ⟨φ_star, hφ, hc, heq⟩ := ih o hψ
      have hφe : φ_star e = o := (hc ⟨e, he⟩).symm
      have htrace : detTraceTree (.pick e next) φ_star = e :: detTraceTree (next o) φ_star := by
        rw [detTraceTree_pick, hφe]
      refine ⟨φ_star, hφ, hc, ?_⟩
      have hdom_eq :
          ψ.dom ∪ (detTraceTree (.pick e next) φ_star).toFinset =
            ψ.dom ∪ (detTraceTree (next o) φ_star).toFinset := by
        rw [htrace, List.toFinset_cons, Finset.union_insert,
          Finset.insert_eq_of_mem (Finset.mem_union_left _ he)]
      let F : E → List E → ℝ := fun x pref ↦
        worstCaseMarginal f p x
          (PartialRealization.joinConsistent ψ
            (PartialRealization.ofRestrict pref.toFinset φ_star) φ_star)
      have hsplit := sum_fin_cons e (detTraceTree (next o) φ_star) htrace F
      have hzero : F e [] = 0 := by
        simp only [F, List.toFinset_nil]
        rw [joinConsistent_ofRestrict_eq, Finset.union_empty,
          ofRestrict_dom_eq_of_consistentWith hc]
        exact worstCaseMarginal_of_mem f p he
      have htail :
          (∑ j : Fin (detTraceTree (next o) φ_star).length,
            F ((detTraceTree (next o) φ_star)[j.val])
              (e :: (detTraceTree (next o) φ_star).take j.val)) =
            ∑ j : Fin (detTraceTree (next o) φ_star).length,
              worstCaseMarginal f p ((detTraceTree (next o) φ_star)[j.val])
                (PartialRealization.joinConsistent ψ
                  (PartialRealization.ofRestrict
                    (((detTraceTree (next o) φ_star).take j.val).toFinset) φ_star)
                  φ_star) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [F, List.toFinset_cons]
        rw [joinConsistent_ofRestrict_eq, joinConsistent_ofRestrict_eq, Finset.union_insert,
          Finset.insert_eq_of_mem (Finset.mem_union_left _ he)]
      rw [hdom_eq, heq]
      change _ = ∑ i : Fin (detTraceTree (.pick e next) φ_star).length,
        F ((detTraceTree (.pick e next) φ_star)[i.val])
          ((detTraceTree (.pick e next) φ_star).take i.val)
      rw [hsplit, hzero, zero_add, htail]
    · obtain ⟨o, ho, hwc⟩ := exists_mem_condOutcomes_worstCaseMarginal_eq f e hψ
      have hψ' : 0 < probConsistent p (ψ.extend e o) :=
        (mem_condOutcomes_iff_probConsistent_extend_pos he).mp ho
      obtain ⟨φ_star, hφ, hc', heq⟩ := ih o hψ'
      have hc_and : ψ.ConsistentWith φ_star ∧ φ_star e = o :=
        (PartialRealization.extend_consistentWith_iff he).mp hc'
      rcases hc_and with ⟨hc, hφe⟩
      have htrace : detTraceTree (.pick e next) φ_star = e :: detTraceTree (next o) φ_star := by
        rw [detTraceTree_pick, hφe]
      refine ⟨φ_star, hφ, hc, ?_⟩
      have hdom_eq :
          ψ.dom ∪ (detTraceTree (.pick e next) φ_star).toFinset =
            (ψ.extend e o).dom ∪ (detTraceTree (next o) φ_star).toFinset := by
        rw [htrace, List.toFinset_cons, PartialRealization.dom_extend, Finset.union_insert,
          Finset.insert_union]
      have hstep_eq :
          f (ψ.extend e o).dom φ_star - f ψ.dom φ_star = worstCaseMarginal f p e ψ := by
        rw [hwc, ← hmd.condUtility_eq hφ hc', ← hmd.condUtility_eq hφ hc,
          PartialRealization.dom_extend]
      let F : E → List E → ℝ := fun x pref ↦
        worstCaseMarginal f p x
          (PartialRealization.joinConsistent ψ
            (PartialRealization.ofRestrict pref.toFinset φ_star) φ_star)
      have hsplit := sum_fin_cons e (detTraceTree (next o) φ_star) htrace F
      have hfirst : F e [] = worstCaseMarginal f p e ψ := by
        simp only [F, List.toFinset_nil]
        rw [joinConsistent_ofRestrict_eq, Finset.union_empty,
          ofRestrict_dom_eq_of_consistentWith hc]
      have htail :
          (∑ j : Fin (detTraceTree (next o) φ_star).length,
            F ((detTraceTree (next o) φ_star)[j.val])
              (e :: (detTraceTree (next o) φ_star).take j.val)) =
            ∑ j : Fin (detTraceTree (next o) φ_star).length,
              worstCaseMarginal f p ((detTraceTree (next o) φ_star)[j.val])
                (PartialRealization.joinConsistent (ψ.extend e o)
                  (PartialRealization.ofRestrict
                    (((detTraceTree (next o) φ_star).take j.val).toFinset) φ_star)
                  φ_star) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [F, List.toFinset_cons]
        rw [joinConsistent_ofRestrict_eq, joinConsistent_ofRestrict_eq,
          PartialRealization.dom_extend, Finset.union_insert, Finset.insert_union]
      rw [hdom_eq]
      calc
        f ((ψ.extend e o).dom ∪ (detTraceTree (next o) φ_star).toFinset) φ_star - f ψ.dom φ_star
            = (f (ψ.extend e o).dom φ_star - f ψ.dom φ_star) +
                (f ((ψ.extend e o).dom ∪ (detTraceTree (next o) φ_star).toFinset) φ_star -
                  f (ψ.extend e o).dom φ_star) := by ring
        _ = F e [] +
              ∑ j : Fin (detTraceTree (next o) φ_star).length,
                F ((detTraceTree (next o) φ_star)[j.val])
                  (e :: (detTraceTree (next o) φ_star).take j.val) := by
            rw [hstep_eq, heq, hfirst, htail]
        _ = ∑ i : Fin (detTraceTree (.pick e next) φ_star).length,
              F ((detTraceTree (.pick e next) φ_star)[i.val])
                ((detTraceTree (.pick e next) φ_star).take i.val) := hsplit.symm

/-- Given a positive-probability partial realization `ψ₀` and a deterministic policy `d_star`,
there exists an adversarial full realization `φ_star ∈ p.support` consistent with `ψ₀` on which
the incremental gain `f (ψ₀.dom ∪ d_star.selectedSet φ_star) φ_star - f ψ₀.dom φ_star` equals
the sum of worst-case marginals along `d_star`'s trace on top of `ψ₀`. -/
theorem exists_adversarial_realization {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hmd : IsMinimalDependent f p) {ψ₀ : PartialRealization E O}
    (hψ₀ : 0 < probConsistent p ψ₀) (d_star : DetPolicy E O) :
    ∃ φ_star ∈ p.support, ψ₀.ConsistentWith φ_star ∧
      f (ψ₀.dom ∪ d_star.selectedSet φ_star) φ_star - f ψ₀.dom φ_star =
        ∑ i : Fin (detTrace d_star φ_star).length,
          worstCaseMarginal f p ((detTrace d_star φ_star)[i.val])
            (PartialRealization.joinConsistent ψ₀
              (tracePrefixObs d_star φ_star i.val) φ_star) := by
  obtain ⟨φ_star, hφ, hc, heq⟩ := exists_adversarial_realization_tree hmd d_star.tree hψ₀
  refine ⟨φ_star, hφ, hc, ?_⟩
  have hsum_eq := sum_fin_list_congr (detTrace_def d_star φ_star).symm
    (fun x pref ↦ worstCaseMarginal f p x
      (PartialRealization.joinConsistent ψ₀ (PartialRealization.ofRestrict pref.toFinset φ_star)
        φ_star))
  rw [hsum_eq, ← detTrace_def, toFinset_detTrace] at heq
  simp_rw [← tracePrefixSet_def, ← tracePrefixObs_def] at heq
  exact heq

/-- Adversarial upper bound (`eq:e`) on `detWorstCaseUtility f p d_star` relative to any
positive-probability partial realization `ψ₀`. -/
theorem detWorstCaseUtility_le_add_sum_adversarial {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hwm : IsWorstCaseMonotone f p) (hmd : IsMinimalDependent f p)
    {ψ₀ : PartialRealization E O} (hψ₀ : 0 < probConsistent p ψ₀) (d_star : DetPolicy E O) :
    ∃ φ_star ∈ p.support, ψ₀.ConsistentWith φ_star ∧
      detWorstCaseUtility f p d_star ≤ f ψ₀.dom φ_star +
        ∑ i : Fin (detTrace d_star φ_star).length,
          worstCaseMarginal f p ((detTrace d_star φ_star)[i.val])
            (PartialRealization.joinConsistent ψ₀
              (tracePrefixObs d_star φ_star i.val) φ_star) := by
  obtain ⟨φ_star, hφ, hc, heq⟩ := exists_adversarial_realization hmd hψ₀ d_star
  refine ⟨φ_star, hφ, hc, ?_⟩
  have h1 : detWorstCaseUtility f p d_star ≤ f (d_star.selectedSet φ_star) φ_star :=
    detWorstCaseUtility_le f d_star hφ
  have h2 :
      f (d_star.selectedSet φ_star) φ_star ≤ f (ψ₀.dom ∪ d_star.selectedSet φ_star) φ_star :=
    (hwm.isPointwiseMonotone hmd) φ_star hφ Finset.subset_union_right
  linarith

/-- Submodular marginal comparison (`eq:1`): for any `ψ_prev ≤ ψ_big` with
`0 < probConsistent p ψ_big` and any item `e : E` (whether observed in `ψ_big.dom` or not),
`worstCaseMarginal f p e ψ_big ≤ worstCaseMarginal f p e ψ_prev`. -/
theorem worstCaseMarginal_joinConsistent_le {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    {ψ_prev ψ_big : PartialRealization E O} (hle : ψ_prev ≤ ψ_big)
    (hpos : 0 < probConsistent p ψ_big) (e : E) :
    worstCaseMarginal f p e ψ_big ≤ worstCaseMarginal f p e ψ_prev := by
  by_cases he : e ∈ ψ_big.dom
  · rw [worstCaseMarginal_of_mem f p he]
    exact hwm.worstCaseMarginal_nonneg (lt_of_lt_of_le hpos (probConsistent_anti p hle)) e
  · exact hws.worstCaseMarginal_le hle hpos he

/-- Combined adversarial bound for `detWorstCaseUtility f p d_star - f ψ₀.dom φ₀` by the sum of
worst-case marginals on top of `ψ₀` over `d_star.selectedSet φ_star`. -/
theorem exists_selectedSet_detWorstCaseUtility_sub_le {f : Finset E → (E → O) → ℝ}
    {p : PMF (E → O)} (hwm : IsWorstCaseMonotone f p) (hws : IsWorstCaseSubmodular f p)
    (hmd : IsMinimalDependent f p) {ψ₀ : PartialRealization E O} {φ₀ : E → O}
    (hφ₀ : φ₀ ∈ p.support) (hc₀ : ψ₀.ConsistentWith φ₀) (d_star : DetPolicy E O) :
    ∃ φ_star ∈ p.support, ψ₀.ConsistentWith φ_star ∧
      detWorstCaseUtility f p d_star - f ψ₀.dom φ₀ ≤
        ∑ e ∈ d_star.selectedSet φ_star, worstCaseMarginal f p e ψ₀ := by
  have hψ₀ : 0 < probConsistent p ψ₀ := probConsistent_pos_iff.mpr ⟨φ₀, hφ₀, hc₀⟩
  obtain ⟨φ_star, hφs, hcs, hle⟩ := detWorstCaseUtility_le_add_sum_adversarial hwm hmd hψ₀ d_star
  refine ⟨φ_star, hφs, hcs, ?_⟩
  have heq_f : f ψ₀.dom φ_star = f ψ₀.dom φ₀ := by
    refine hmd.eq_on_support hφs hφ₀ fun e he ↦ ?_
    exact (hcs ⟨e, he⟩).symm.trans (hc₀ ⟨e, he⟩)
  have hsum_le :
      (∑ i : Fin (detTrace d_star φ_star).length,
        worstCaseMarginal f p ((detTrace d_star φ_star)[i.val])
          (PartialRealization.joinConsistent ψ₀ (tracePrefixObs d_star φ_star i.val) φ_star)) ≤
        ∑ e ∈ d_star.selectedSet φ_star, worstCaseMarginal f p e ψ₀ := by
    have hterm :
        (∑ i : Fin (detTrace d_star φ_star).length,
          worstCaseMarginal f p ((detTrace d_star φ_star)[i.val])
            (PartialRealization.joinConsistent ψ₀ (tracePrefixObs d_star φ_star i.val) φ_star)) ≤
          ∑ i : Fin (detTrace d_star φ_star).length,
            worstCaseMarginal f p ((detTrace d_star φ_star)[i.val]) ψ₀ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hc_pref : (tracePrefixObs d_star φ_star i.val).ConsistentWith φ_star :=
        tracePrefixObs_consistentWith_self d_star φ_star i.val
      have hpos_i : 0 < probConsistent p
          (PartialRealization.joinConsistent ψ₀ (tracePrefixObs d_star φ_star i.val) φ_star) :=
        probConsistent_pos_iff.mpr ⟨φ_star, hφs,
          (PartialRealization.joinConsistent_consistentWith_iff hcs hc_pref).mpr ⟨hcs, hc_pref⟩⟩
      exact worstCaseMarginal_joinConsistent_le hwm hws
        (PartialRealization.le_joinConsistent_left hcs) hpos_i ((detTrace d_star φ_star)[i.val])
    have hlist :
        (∑ i : Fin (detTrace d_star φ_star).length,
          worstCaseMarginal f p ((detTrace d_star φ_star)[i.val]) ψ₀) =
          ∑ e ∈ d_star.selectedSet φ_star, worstCaseMarginal f p e ψ₀ := by
      rw [sum_fin_list_map (detTrace d_star φ_star) (fun e ↦ worstCaseMarginal f p e ψ₀),
        ← List.sum_toFinset _ (nodup_detTrace d_star φ_star), toFinset_detTrace]
    exact hterm.trans_eq hlist
  linarith

end TelescopingAndAdversarial

end Papers.arxiv_2107_11333
