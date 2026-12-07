module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Anil Maheshwari,
   Michiel Smid, "Exact and Approximation Algorithms for Many-To-Many Point Matching in the
   Plane", arXiv:2109.07524, https://arxiv.org/abs/2109.07524. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_07524.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equivalence to Bipartite Perfect Matching and 2-Approximation (`arXiv:2109.07524`)

Formalizes:
* **Lemma 1** (`lem:equiv-many-perfect`, `main.tex:470-491`): the equivalence between planar
  minimum-cost many-to-many matching `I'` and the bipartite perfect matching instance `I = (G, c)`.
  Includes the star-decomposition proof of part (i), a concrete non-degenerate planar
  counterexample (`not_literal_equiv_many_perfect_part_ii`) showing that literal cost equality
  in part (ii) fails for `S = {(0,0), (0,1)}`, `T = {(2,0), (2,1)}`, the sharp repaired part (ii)
  ("cost at most `C`"), exact optimal-cost equality `OPT(I') = OPT(I)`, linear space `O(n)`, and
  the `O(n log n)` nearest-neighbor operation bound.
* **Section 4 — Theorem 2 & Lemma** (`thm:2approx`, `main.tex:563-575`): the nearest-neighbor
  2-approximation algorithm, its factor-2 cost bound, and its `O(n log n)` operation-charge bound.

## Main results

* `equiv_many_to_perfect_forward`: Lemma 1(i).
* `not_literal_equiv_many_perfect_part_ii`: counterexample to literal equality in Lemma 1(ii).
* `perfectToManyToManyIdx_spec`, `equiv_many_to_perfect_backward`: repaired Lemma 1(ii).
* `m2mIdxOptCost_eq_reductionOptCost`, `m2mOptCost_eq_reductionOptCost`: `OPT(I') = OPT(I)`.
* `twoApproxMatchingIdx_cost_le_two_mul`, `twoApproxMatching_cost_le_two_mul`: Lemma (L569).
* `nnChargeTotal_isBigO_n_log_n`, `thm_twoApprox`: `O(n log n)` operation-charge bounds for
  Lemma 1 and Theorem 2.
-/

public section

namespace Papers.arxiv_2109_07524

open Cslib.Algorithms.Lean.MaxFlow

section Lemma1Forward

variable {nS nT : ℕ}

private theorem exists_minimal_m2mIdx {M' : Finset (Fin nS × Fin nT)}
    (hM' : IsManyToManyIdx M') :
    ∃ M₀ ⊆ M', IsManyToManyIdx M₀ ∧
      ∀ e ∈ M₀, ¬ IsManyToManyIdx (M₀.erase e) := by
  classical
  let valid : Finset (Finset (Fin nS × Fin nT)) :=
    M'.powerset.filter IsManyToManyIdx
  have hne : valid.Nonempty := ⟨M', Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hM'⟩⟩
  obtain ⟨M₀, hM₀mem, hM₀min⟩ := valid.exists_min_image Finset.card hne
  have hM₀sub : M₀ ⊆ M' := Finset.mem_powerset.mp (Finset.mem_filter.mp hM₀mem).1
  have hM₀val : IsManyToManyIdx M₀ := (Finset.mem_filter.mp hM₀mem).2
  refine ⟨M₀, hM₀sub, hM₀val, fun e he hval => ?_⟩
  have herase_mem : M₀.erase e ∈ valid := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset e M₀).trans hM₀sub), hval⟩
  have hle : M₀.card ≤ (M₀.erase e).card := hM₀min _ herase_mem
  have hlt : (M₀.erase e).card < M₀.card := Finset.card_erase_lt_of_mem he
  omega

/-- Every edge in an inclusion-minimal many-to-many matching is incident to a degree-1 vertex
on at least one side (equivalently, no length-3 path exists and every component is a star,
`main.tex:488`). -/
private theorem minimal_m2m_star {M₀ : Finset (Fin nS × Fin nT)}
    (hM₀ : IsManyToManyIdx M₀)
    (hmin : ∀ e ∈ M₀, ¬ IsManyToManyIdx (M₀.erase e))
    {u : Fin nS} {v : Fin nT} (huv : (u, v) ∈ M₀) :
    (∀ v', (u, v') ∈ M₀ → v' = v) ∨ (∀ u', (u', v) ∈ M₀ → u' = u) := by
  by_contra h
  push Not at h
  obtain ⟨⟨v', hv'mem, hv'ne⟩, ⟨u', hu'mem, hu'ne⟩⟩ := h
  obtain ⟨hM₀L, hM₀R⟩ := isManyToManyIdx_iff.mp hM₀
  refine hmin (u, v) huv (isManyToManyIdx_iff.mpr ⟨fun x => ?_, fun y => ?_⟩)
  · by_cases hxu : x = u
    · subst hxu
      exact ⟨v', Finset.mem_erase.mpr ⟨fun heq => hv'ne (Prod.mk.inj heq).2, hv'mem⟩⟩
    · obtain ⟨y, hxy⟩ := hM₀L x
      exact ⟨y, Finset.mem_erase.mpr ⟨fun heq => hxu (Prod.mk.inj heq).1, hxy⟩⟩
  · by_cases hyv : y = v
    · subst hyv
      exact ⟨u', Finset.mem_erase.mpr ⟨fun heq => hu'ne (Prod.mk.inj heq).1, hu'mem⟩⟩
    · obtain ⟨x, hxy⟩ := hM₀R y
      exact ⟨x, Finset.mem_erase.mpr ⟨fun heq => hyv (Prod.mk.inj heq).2, hxy⟩⟩

/-- **Lemma 1, Part (i)** (`lem:equiv-many-perfect`, `main.tex:470-488`): given any many-to-many
matching `M'` of cost `C`, there exists a perfect matching `M` of the reduction instance
`I = (reductionGraph nS nT, reductionCost hnS hnT s t)` with cost at most `C`. -/
theorem equiv_many_to_perfect_forward (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    {M' : Finset (Fin nS × Fin nT)} (hM' : IsManyToManyIdx M') :
    ∃ M : Finset (LeftV nS nT × RightV nS nT),
      IsPerfectMatching (reductionGraph nS nT) M ∧
      matchingCost (reductionCost hnS hnT s t) M ≤ m2mIdxCost s t M' := by
  classical
  obtain ⟨M₀, hM₀sub, hM₀, hmin⟩ := exists_minimal_m2mIdx hM'
  -- Classify multi-edge star centers on each side.
  let leftCenter : Fin nS → Prop := fun u => ∃ v₁ v₂, v₁ ≠ v₂ ∧ (u, v₁) ∈ M₀ ∧ (u, v₂) ∈ M₀
  let rightCenter : Fin nT → Prop := fun v => ∃ u₁ u₂, u₁ ≠ u₂ ∧ (u₁, v) ∈ M₀ ∧ (u₂, v) ∈ M₀
  have hnoBoth : ∀ u v, (u, v) ∈ M₀ → ¬ (leftCenter u ∧ rightCenter v) := by
    intro u v huv ⟨⟨v₁, v₂, hne1, h1, h2⟩, ⟨u₁, u₂, hne2, h3, h4⟩⟩
    rcases minimal_m2m_star hM₀ hmin huv with hdegU | hdegV
    · exact hne1 ((hdegU v₁ h1).trans (hdegU v₂ h2).symm)
    · exact hne2 ((hdegV u₁ h3).trans (hdegV u₂ h4).symm)
  have huniqRight : ∀ u v₁ v₂, ¬ leftCenter u → (u, v₁) ∈ M₀ → (u, v₂) ∈ M₀ → v₁ = v₂ := by
    intro u v₁ v₂ hnl h1 h2
    by_contra hne
    exact hnl ⟨v₁, v₂, hne, h1, h2⟩
  have huniqLeft : ∀ u₁ u₂ v, ¬ rightCenter v → (u₁, v) ∈ M₀ → (u₂, v) ∈ M₀ → u₁ = u₂ := by
    intro u₁ u₂ v hnr h1 h2
    by_contra hne
    exact hnr ⟨u₁, u₂, hne, h1, h2⟩
  -- Pick one canonical neighbor per vertex in M₀.
  obtain ⟨hM₀L, hM₀R⟩ := isManyToManyIdx_iff.mp hM₀
  let repR : Fin nS → Fin nT := fun u => (hM₀L u).choose
  have hrepR : ∀ u, (u, repR u) ∈ M₀ := fun u => (hM₀L u).choose_spec
  let repL : Fin nT → Fin nS := fun v => (hM₀R v).choose
  have hrepL : ∀ v, (repL v, v) ∈ M₀ := fun v => (hM₀R v).choose_spec
  -- Core matching: one representative edge from each star component of M₀.
  let core : Finset (Fin nS × Fin nT) :=
    M₀.filter fun e =>
      (leftCenter e.1 ∧ e.2 = repR e.1) ∨
      (rightCenter e.2 ∧ e.1 = repL e.2) ∨
      (¬ leftCenter e.1 ∧ ¬ rightCenter e.2)
  have hcore_sub : core ⊆ M₀ := Finset.filter_subset _ _
  have hcore_left : ∀ u v₁ v₂, (u, v₁) ∈ core → (u, v₂) ∈ core → v₁ = v₂ := by
    intro u v₁ v₂ h₁ h₂
    have hm₁ : (u, v₁) ∈ M₀ := hcore_sub h₁
    have hm₂ : (u, v₂) ∈ M₀ := hcore_sub h₂
    by_cases hlc : leftCenter u
    · have hrc₁ : ¬ rightCenter v₁ := fun h => hnoBoth u v₁ hm₁ ⟨hlc, h⟩
      have hrc₂ : ¬ rightCenter v₂ := fun h => hnoBoth u v₂ hm₂ ⟨hlc, h⟩
      have hc₁ := (Finset.mem_filter.mp h₁).2
      have hc₂ := (Finset.mem_filter.mp h₂).2
      rcases hc₁ with ⟨_, hv₁⟩ | ⟨hrc, _⟩ | ⟨hnlc, _⟩
      · rcases hc₂ with ⟨_, hv₂⟩ | ⟨hrc, _⟩ | ⟨hnlc, _⟩
        · exact hv₁.trans hv₂.symm
        · exact absurd hrc hrc₂
        · exact absurd hlc hnlc
      · exact absurd hrc hrc₁
      · exact absurd hlc hnlc
    · exact huniqRight u v₁ v₂ hlc hm₁ hm₂
  have hcore_right : ∀ u₁ u₂ v, (u₁, v) ∈ core → (u₂, v) ∈ core → u₁ = u₂ := by
    intro u₁ u₂ v h₁ h₂
    have hm₁ : (u₁, v) ∈ M₀ := hcore_sub h₁
    have hm₂ : (u₂, v) ∈ M₀ := hcore_sub h₂
    by_cases hrc : rightCenter v
    · have hlc₁ : ¬ leftCenter u₁ := fun h => hnoBoth u₁ v hm₁ ⟨h, hrc⟩
      have hlc₂ : ¬ leftCenter u₂ := fun h => hnoBoth u₂ v hm₂ ⟨h, hrc⟩
      have hc₁ := (Finset.mem_filter.mp h₁).2
      have hc₂ := (Finset.mem_filter.mp h₂).2
      rcases hc₁ with ⟨hlc, _⟩ | ⟨_, hu₁⟩ | ⟨_, hnrc⟩
      · exact absurd hlc hlc₁
      · rcases hc₂ with ⟨hlc, _⟩ | ⟨_, hu₂⟩ | ⟨_, hnrc⟩
        · exact absurd hlc hlc₂
        · exact hu₁.trans hu₂.symm
        · exact absurd hrc hnrc
      · exact absurd hrc hnrc
    · exact huniqLeft u₁ u₂ v hrc hm₁ hm₂
  -- Every leftCenter is matched in core, and every rightCenter is matched in core.
  have hlc_matched : ∀ u, leftCenter u → u ∈ matchedLeft core := by
    intro u hlc
    refine mem_matchedLeft.mpr ⟨repR u, Finset.mem_filter.mpr ⟨hrepR u, .inl ⟨hlc, rfl⟩⟩⟩
  have hrc_matched : ∀ v, rightCenter v → v ∈ matchedRight core := by
    intro v hrc
    refine mem_matchedRight.mpr ⟨repL v, Finset.mem_filter.mpr ⟨hrepL v, .inr (.inl ⟨hrc, rfl⟩)⟩⟩
  -- Every unmatched u ∈ Fin nS has a unique neighbor repR u which is a rightCenter,
  -- and (u, repR u) ∈ M₀ \ core.
  have hunmL : ∀ u, u ∉ matchedLeft core →
      ¬ leftCenter u ∧ rightCenter (repR u) ∧ (u, repR u) ∈ M₀ \ core := by
    intro u hu
    have hnlc : ¬ leftCenter u := fun h => hu (hlc_matched u h)
    have hrc : rightCenter (repR u) := by
      by_contra hnrc
      exact hu (mem_matchedLeft.mpr ⟨repR u,
        Finset.mem_filter.mpr ⟨hrepR u, .inr (.inr ⟨hnlc, hnrc⟩)⟩⟩)
    refine ⟨hnlc, hrc, Finset.mem_sdiff.mpr ⟨hrepR u, fun hc => ?_⟩⟩
    exact hu (mem_matchedLeft.mpr ⟨repR u, hc⟩)
  -- Symmetrically for every unmatched v ∈ Fin nT.
  have hunmR : ∀ v, v ∉ matchedRight core →
      ¬ rightCenter v ∧ leftCenter (repL v) ∧ (repL v, v) ∈ M₀ \ core := by
    intro v hv
    have hnrc : ¬ rightCenter v := fun h => hv (hrc_matched v h)
    have hlc : leftCenter (repL v) := by
      by_contra hnlc
      exact hv (mem_matchedRight.mpr ⟨repL v,
        Finset.mem_filter.mpr ⟨hrepL v, .inr (.inr ⟨hnlc, hnrc⟩)⟩⟩)
    refine ⟨hnrc, hlc, Finset.mem_sdiff.mpr ⟨hrepL v, fun hc => ?_⟩⟩
    exact hv (mem_matchedRight.mpr ⟨repL v, hc⟩)
  -- Build the four disjoint edge groups of the perfect matching M in G.
  let M_E0 : Finset (LeftV nS nT × RightV nS nT) :=
    core.image fun e => (Sum.inl e.1, Sum.inl e.2)
  let M_E1 : Finset (LeftV nS nT × RightV nS nT) :=
    core.image fun e => (Sum.inr e.2, Sum.inr e.1)
  let M_E2 : Finset (LeftV nS nT × RightV nS nT) :=
    (Finset.univ \ matchedLeft core).image fun u => (Sum.inl u, Sum.inr u)
  let M_E3 : Finset (LeftV nS nT × RightV nS nT) :=
    (Finset.univ \ matchedRight core).image fun v => (Sum.inr v, Sum.inl v)
  let M : Finset (LeftV nS nT × RightV nS nT) := (M_E0 ∪ M_E1) ∪ (M_E2 ∪ M_E3)
  have hmemM : ∀ e, e ∈ M ↔ e ∈ M_E0 ∨ e ∈ M_E1 ∨ e ∈ M_E2 ∨ e ∈ M_E3 := by
    intro e
    simp only [M, Finset.mem_union, or_assoc]
  -- Check M is a perfect matching of reductionGraph nS nT.
  have hM_perf : IsPerfectMatching (reductionGraph nS nT) M := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro e he
      rcases (hmemM e).mp he with h | h | h | h
      · obtain ⟨⟨u, v⟩, _, rfl⟩ := Finset.mem_image.mp h
        simp
      · obtain ⟨⟨u, v⟩, _, rfl⟩ := Finset.mem_image.mp h
        simp
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h
        simp
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
        simp
    · intro x y₁ y₂ h₁ h₂
      rcases (hmemM _).mp h₁ with h1 | h1 | h1 | h1 <;>
        rcases (hmemM _).mp h₂ with h2 | h2 | h2 | h2
      · obtain ⟨⟨u₁, v₁⟩, hc₁, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨u₂, v₂⟩, hc₂, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
        exact congrArg Sum.inl (hcore_left u₁ v₁ v₂ hc₁ hc₂)
      · obtain ⟨⟨u₁, v₁⟩, _, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨u₂, v₂⟩, _, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
      · obtain ⟨⟨u₁, v₁⟩, hc₁, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨u₂, hu₂, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
        exact absurd (mem_matchedLeft.mpr ⟨v₁, hc₁⟩) (Finset.mem_sdiff.mp hu₂).2
      · obtain ⟨⟨u₁, v₁⟩, _, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨v₂, _, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
      · obtain ⟨⟨u₁, v₁⟩, _, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨u₂, v₂⟩, _, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
      · obtain ⟨⟨u₁, v₁⟩, hc₁, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨u₂, v₂⟩, hc₂, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
        exact congrArg Sum.inr (hcore_right u₁ u₂ v₁ hc₁ hc₂)
      · obtain ⟨⟨u₁, v₁⟩, _, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨u₂, _, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
      · obtain ⟨⟨u₁, v₁⟩, hc₁, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨v₂, hv₂, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
        exact absurd (mem_matchedRight.mpr ⟨u₁, hc₁⟩) (Finset.mem_sdiff.mp hv₂).2
      · obtain ⟨u₁, hu₁, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨u₂, v₂⟩, hc₂, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
        exact absurd (mem_matchedLeft.mpr ⟨v₂, hc₂⟩) (Finset.mem_sdiff.mp hu₁).2
      · obtain ⟨u₁, _, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨u₂, v₂⟩, _, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
      · obtain ⟨u₁, _, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨u₂, _, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂; rfl
      · obtain ⟨u₁, _, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨v₂, _, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
      · obtain ⟨v₁, _, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨u₂, v₂⟩, _, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
      · obtain ⟨v₁, hv₁, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨u₂, v₂⟩, hc₂, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
        exact absurd (mem_matchedRight.mpr ⟨u₂, hc₂⟩) (Finset.mem_sdiff.mp hv₁).2
      · obtain ⟨v₁, _, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨u₂, _, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
      · obtain ⟨v₁, _, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨v₂, _, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂; rfl
    · intro x₁ x₂ y h₁ h₂
      rcases (hmemM _).mp h₁ with h1 | h1 | h1 | h1 <;>
        rcases (hmemM _).mp h₂ with h2 | h2 | h2 | h2
      · obtain ⟨⟨u₁, v₁⟩, hc₁, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨u₂, v₂⟩, hc₂, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
        exact congrArg Sum.inl (hcore_right u₁ u₂ v₁ hc₁ hc₂)
      · obtain ⟨⟨u₁, v₁⟩, _, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨u₂, v₂⟩, _, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
      · obtain ⟨⟨u₁, v₁⟩, _, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨u₂, _, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
      · obtain ⟨⟨u₁, v₁⟩, hc₁, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨v₂, hv₂, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
        exact absurd (mem_matchedRight.mpr ⟨u₁, hc₁⟩) (Finset.mem_sdiff.mp hv₂).2
      · obtain ⟨⟨u₁, v₁⟩, _, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨u₂, v₂⟩, _, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
      · obtain ⟨⟨u₁, v₁⟩, hc₁, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨u₂, v₂⟩, hc₂, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
        exact congrArg Sum.inr (hcore_left u₁ v₁ v₂ hc₁ hc₂)
      · obtain ⟨⟨u₁, v₁⟩, hc₁, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨u₂, hu₂, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
        exact absurd (mem_matchedLeft.mpr ⟨v₁, hc₁⟩) (Finset.mem_sdiff.mp hu₂).2
      · obtain ⟨⟨u₁, v₁⟩, _, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨v₂, _, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
      · obtain ⟨u₁, _, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨u₂, v₂⟩, _, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
      · obtain ⟨u₁, hu₁, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨u₂, v₂⟩, hc₂, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
        exact absurd (mem_matchedLeft.mpr ⟨v₂, hc₂⟩) (Finset.mem_sdiff.mp hu₁).2
      · obtain ⟨u₁, _, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨u₂, _, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂; rfl
      · obtain ⟨u₁, _, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨v₂, _, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
      · obtain ⟨v₁, hv₁, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨u₂, v₂⟩, hc₂, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
        exact absurd (mem_matchedRight.mpr ⟨u₂, hc₂⟩) (Finset.mem_sdiff.mp hv₁).2
      · obtain ⟨v₁, _, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨u₂, v₂⟩, _, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
      · obtain ⟨v₁, _, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨u₂, _, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂
      · obtain ⟨v₁, _, he₁⟩ := Finset.mem_image.mp h1
        obtain ⟨v₂, _, he₂⟩ := Finset.mem_image.mp h2
        cases he₁; cases he₂; rfl
    · ext x
      simp only [mem_matchedLeft, Finset.mem_univ, iff_true]
      rcases x with u | v
      · by_cases hu : u ∈ matchedLeft core
        · obtain ⟨v, hv⟩ := mem_matchedLeft.mp hu
          exact ⟨Sum.inl v, (hmemM _).mpr (.inl (Finset.mem_image.mpr ⟨(u, v), hv, rfl⟩))⟩
        · exact ⟨Sum.inr u, (hmemM _).mpr (.inr (.inr (.inl
            (Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩, rfl⟩))))⟩
      · by_cases hv : v ∈ matchedRight core
        · obtain ⟨u, hu⟩ := mem_matchedRight.mp hv
          exact ⟨Sum.inr u, (hmemM _).mpr (.inr (.inl (Finset.mem_image.mpr ⟨(u, v), hu, rfl⟩)))⟩
        · exact ⟨Sum.inl v, (hmemM _).mpr (.inr (.inr (.inr
            (Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩))))⟩
    · ext y
      simp only [mem_matchedRight, Finset.mem_univ, iff_true]
      rcases y with v | u
      · by_cases hv : v ∈ matchedRight core
        · obtain ⟨u, hu⟩ := mem_matchedRight.mp hv
          exact ⟨Sum.inl u, (hmemM _).mpr (.inl (Finset.mem_image.mpr ⟨(u, v), hu, rfl⟩))⟩
        · exact ⟨Sum.inr v, (hmemM _).mpr (.inr (.inr (.inr
            (Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩))))⟩
      · by_cases hu : u ∈ matchedLeft core
        · obtain ⟨v, hv⟩ := mem_matchedLeft.mp hu
          exact ⟨Sum.inr v, (hmemM _).mpr (.inr (.inl (Finset.mem_image.mpr ⟨(u, v), hv, rfl⟩)))⟩
        · exact ⟨Sum.inl u, (hmemM _).mpr (.inr (.inr (.inl
            (Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩, rfl⟩))))⟩
  -- Bound the cost of M by m2mIdxCost s t M₀ ≤ m2mIdxCost s t M'.
  refine ⟨M, hM_perf, ?_⟩
  have hdisj01 : Disjoint M_E0 M_E1 := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨⟨_, _⟩, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨_, _⟩, _, h⟩ := Finset.mem_image.mp h2
    cases h
  have hdisj23 : Disjoint M_E2 M_E3 := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
    cases h
  have hdisj01_23 : Disjoint (M_E0 ∪ M_E1) (M_E2 ∪ M_E3) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
    · obtain ⟨⟨_, _⟩, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
    · obtain ⟨⟨_, _⟩, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
    · obtain ⟨⟨_, _⟩, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
    · obtain ⟨⟨_, _⟩, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
  have hcost_M : matchingCost (reductionCost hnS hnT s t) M =
      (∑ e ∈ core, dist (s e.1) (t e.2)) +
      (∑ u ∈ Finset.univ \ matchedLeft core, nnIdxDist hnT t (s u)) +
      (∑ v ∈ Finset.univ \ matchedRight core, nnIdxDist hnS s (t v)) := by
    simp only [matchingCost, M]
    rw [Finset.sum_union hdisj01_23, Finset.sum_union hdisj01, Finset.sum_union hdisj23]
    have hE0 : ∑ e ∈ M_E0, reductionCost hnS hnT s t e = ∑ e ∈ core, dist (s e.1) (t e.2) := by
      rw [Finset.sum_image]
      · simp
      · intro a _ b _ h
        exact Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Sum.inl.inj (Prod.mk.inj h).2)
    have hE1 : ∑ e ∈ M_E1, reductionCost hnS hnT s t e = 0 := by
      rw [Finset.sum_image]
      · simp
      · intro a _ b _ h
        exact Prod.ext (Sum.inr.inj (Prod.mk.inj h).2) (Sum.inr.inj (Prod.mk.inj h).1)
    have hE2 : ∑ e ∈ M_E2, reductionCost hnS hnT s t e =
        ∑ u ∈ Finset.univ \ matchedLeft core, nnIdxDist hnT t (s u) := by
      rw [Finset.sum_image]
      · simp
      · intro a _ b _ h
        exact Sum.inl.inj (Prod.mk.inj h).1
    have hE3 : ∑ e ∈ M_E3, reductionCost hnS hnT s t e =
        ∑ v ∈ Finset.univ \ matchedRight core, nnIdxDist hnS s (t v) := by
      rw [Finset.sum_image]
      · simp
      · intro a _ b _ h
        exact Sum.inr.inj (Prod.mk.inj h).1
    linarith
  -- Inject unmatched left vertices and unmatched right vertices into disjoint subsets of M₀ \ core.
  let imgL : Finset (Fin nS × Fin nT) :=
    (Finset.univ \ matchedLeft core).image fun u => (u, repR u)
  let imgR : Finset (Fin nS × Fin nT) :=
    (Finset.univ \ matchedRight core).image fun v => (repL v, v)
  have himgL_sub : imgL ⊆ M₀ \ core := by
    intro e he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
    exact (hunmL u (Finset.mem_sdiff.mp hu).2).2.2
  have himgR_sub : imgR ⊆ M₀ \ core := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    exact (hunmR v (Finset.mem_sdiff.mp hv).2).2.2
  have himg_disj : Disjoint imgL imgR := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp h2
    have hrc : rightCenter (repR u) := (hunmL u (Finset.mem_sdiff.mp hu).2).2.1
    have hnrc : ¬ rightCenter v := (hunmR v (Finset.mem_sdiff.mp hv).2).1
    exact hnrc ((Prod.mk.inj heq).2 ▸ hrc)
  have hsumL : ∑ u ∈ Finset.univ \ matchedLeft core, nnIdxDist hnT t (s u) ≤
      ∑ e ∈ imgL, dist (s e.1) (t e.2) := by
    rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
    exact Finset.sum_le_sum fun u _ => nnIdxDist_le_dist hnT t (s u) (repR u)
  have hsumR : ∑ v ∈ Finset.univ \ matchedRight core, nnIdxDist hnS s (t v) ≤
      ∑ e ∈ imgR, dist (s e.1) (t e.2) := by
    rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
    exact Finset.sum_le_sum fun v _ => by
      simpa only [dist_comm] using nnIdxDist_le_dist hnS s (t v) (repL v)
  have hsum_union : (∑ e ∈ imgL, dist (s e.1) (t e.2)) + (∑ e ∈ imgR, dist (s e.1) (t e.2)) ≤
      ∑ e ∈ M₀ \ core, dist (s e.1) (t e.2) := by
    rw [← Finset.sum_union himg_disj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset himgL_sub himgR_sub)
      fun _ _ _ => dist_nonneg
  have hsplit : ∑ e ∈ M₀, dist (s e.1) (t e.2) =
      (∑ e ∈ core, dist (s e.1) (t e.2)) + (∑ e ∈ M₀ \ core, dist (s e.1) (t e.2)) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset hcore_sub]
  have hM₀_le : m2mIdxCost s t M₀ ≤ m2mIdxCost s t M' := m2mIdxCost_mono s t hM₀sub
  rw [m2mIdxCost_eq_sum] at hM₀_le
  linarith

end Lemma1Forward

section Lemma1Backward

variable {nS nT : ℕ}

/-- Given a perfect matching `M` of the reduction graph `G`, extract the corresponding
indexed many-to-many matching `M'` on `(s, t)` (`main.tex:490`):
* each `(u, v) ∈ E₀ ∩ M` contributes `(u, v)`,
* each `(u, û) ∈ E₂ ∩ M` contributes `(u, nearestIdx hnT t (s u))`,
* each `(v̂, v) ∈ E₃ ∩ M` contributes `(nearestIdx hnS s (t v), v)`. -/
noncomputable def perfectToManyToManyIdx (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (M : Finset (LeftV nS nT × RightV nS nT)) : Finset (Fin nS × Fin nT) :=
  let fromE0 : Finset (Fin nS × Fin nT) :=
    Finset.univ.filter fun e => (Sum.inl e.1, Sum.inl e.2) ∈ M
  let fromE2 : Finset (Fin nS × Fin nT) :=
    (Finset.univ.filter fun u : Fin nS => (Sum.inl u, Sum.inr u) ∈ M).image
      fun u => (u, nearestIdx hnT t (s u))
  let fromE3 : Finset (Fin nS × Fin nT) :=
    (Finset.univ.filter fun v : Fin nT => (Sum.inr v, Sum.inl v) ∈ M).image
      fun v => (nearestIdx hnS s (t v), v)
  fromE0 ∪ fromE2 ∪ fromE3

/-- The extracted set `perfectToManyToManyIdx` is always a valid indexed many-to-many matching. -/
theorem isManyToManyIdx_perfectToManyToManyIdx (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    {M : Finset (LeftV nS nT × RightV nS nT)}
    (hM : IsPerfectMatching (reductionGraph nS nT) M) :
    IsManyToManyIdx (perfectToManyToManyIdx hnS hnT s t M) := by
  refine isManyToManyIdx_iff.mpr ⟨fun u => ?_, fun v => ?_⟩
  · have hu : Sum.inl u ∈ matchedLeft M := hM.2.1 ▸ Finset.mem_univ _
    obtain ⟨y, hy⟩ := mem_matchedLeft.mp hu
    rcases y with v | u'
    · refine ⟨v, Finset.mem_union_left _ (Finset.mem_union_left _ ?_)⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    · have hu' : u = u' := (reductionGraph_inl_inr nS nT u u').mp (hM.1.1 _ hy)
      subst hu'
      refine ⟨nearestIdx hnT t (s u), Finset.mem_union_left _ (Finset.mem_union_right _ ?_)⟩
      exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
  · have hv : Sum.inl v ∈ matchedRight M := hM.2.2 ▸ Finset.mem_univ _
    obtain ⟨x, hx⟩ := mem_matchedRight.mp hv
    rcases x with u | v'
    · refine ⟨u, Finset.mem_union_left _ (Finset.mem_union_left _ ?_)⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    · have hv' : v' = v := (reductionGraph_inr_inl nS nT v' v).mp (hM.1.1 _ hx)
      subst hv'
      refine ⟨nearestIdx hnS s (t v'), Finset.mem_union_right _ ?_⟩
      exact Finset.mem_image.mpr ⟨v', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

private theorem m2mIdxCost_union_le (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (A B : Finset (Fin nS × Fin nT)) :
    m2mIdxCost s t (A ∪ B) ≤ m2mIdxCost s t A + m2mIdxCost s t B := by
  have hdisj : A ∪ B = A ∪ (B \ A) := (Finset.union_sdiff_self_eq_union).symm
  rw [m2mIdxCost_eq_sum, hdisj, Finset.sum_union Finset.disjoint_sdiff]
  have hsub : ∑ e ∈ B \ A, dist (s e.1) (t e.2) ≤ ∑ e ∈ B, dist (s e.1) (t e.2) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => dist_nonneg
  linarith [m2mIdxCost_eq_sum s t A, m2mIdxCost_eq_sum s t B]

/-- **Lemma 1, Part (ii) (repaired)** (`lem:equiv-many-perfect`, `main.tex:470-491`):
for any edge set `M` of `I`, `perfectToManyToManyIdx` has cost **at most**
`matchingCost (reductionCost hnS hnT s t) M`. -/
theorem perfectToManyToManyIdx_cost_le (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (M : Finset (LeftV nS nT × RightV nS nT)) :
    m2mIdxCost s t (perfectToManyToManyIdx hnS hnT s t M) ≤
      matchingCost (reductionCost hnS hnT s t) M := by
  let fromE0 : Finset (Fin nS × Fin nT) :=
    Finset.univ.filter fun e => (Sum.inl e.1, Sum.inl e.2) ∈ M
  let uE2 : Finset (Fin nS) := Finset.univ.filter fun u => (Sum.inl u, Sum.inr u) ∈ M
  let vE3 : Finset (Fin nT) := Finset.univ.filter fun v => (Sum.inr v, Sum.inl v) ∈ M
  let fromE2 : Finset (Fin nS × Fin nT) := uE2.image fun u => (u, nearestIdx hnT t (s u))
  let fromE3 : Finset (Fin nS × Fin nT) := vE3.image fun v => (nearestIdx hnS s (t v), v)
  have hsubadd : m2mIdxCost s t (perfectToManyToManyIdx hnS hnT s t M) ≤
      m2mIdxCost s t fromE0 + m2mIdxCost s t fromE2 + m2mIdxCost s t fromE3 := by
    have h1 := m2mIdxCost_union_le s t (fromE0 ∪ fromE2) fromE3
    have h2 := m2mIdxCost_union_le s t fromE0 fromE2
    change m2mIdxCost s t ((fromE0 ∪ fromE2) ∪ fromE3) ≤ _
    linarith
  -- Embed the three edge families disjointly into M.
  let img0 : Finset (LeftV nS nT × RightV nS nT) :=
    fromE0.image fun e => (Sum.inl e.1, Sum.inl e.2)
  let img2 : Finset (LeftV nS nT × RightV nS nT) :=
    uE2.image fun u => (Sum.inl u, Sum.inr u)
  let img3 : Finset (LeftV nS nT × RightV nS nT) :=
    vE3.image fun v => (Sum.inr v, Sum.inl v)
  have himg0_sub : img0 ⊆ M := by
    intro e he
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp huv).2
  have himg2_sub : img2 ⊆ M := by
    intro e he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hu).2
  have himg3_sub : img3 ⊆ M := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hv).2
  have hdisj02 : Disjoint img0 img2 := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨⟨_, _⟩, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
  have hdisj02_3 : Disjoint (img0 ∪ img2) img3 := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · obtain ⟨⟨_, _⟩, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
  have hc0 : m2mIdxCost s t fromE0 = ∑ e ∈ img0, reductionCost hnS hnT s t e := by
    rw [m2mIdxCost_eq_sum, Finset.sum_image]
    · simp
    · intro a _ b _ h
      exact Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Sum.inl.inj (Prod.mk.inj h).2)
  have hc2 : m2mIdxCost s t fromE2 = ∑ e ∈ img2, reductionCost hnS hnT s t e := by
    rw [m2mIdxCost_eq_sum, Finset.sum_image, Finset.sum_image]
    · simp [nnIdxDist_eq_dist]
    · intro a _ b _ h
      exact Sum.inl.inj (Prod.mk.inj h).1
    · intro a _ b _ h
      exact (Prod.mk.inj h).1
  have hc3 : m2mIdxCost s t fromE3 = ∑ e ∈ img3, reductionCost hnS hnT s t e := by
    rw [m2mIdxCost_eq_sum, Finset.sum_image, Finset.sum_image]
    · refine Finset.sum_congr rfl fun v _ => ?_
      simp [nnIdxDist_eq_dist, dist_comm]
    · intro a _ b _ h
      exact Sum.inr.inj (Prod.mk.inj h).1
    · intro a _ b _ h
      exact (Prod.mk.inj h).2
  have hsum_le : (∑ e ∈ img0, reductionCost hnS hnT s t e) +
      (∑ e ∈ img2, reductionCost hnS hnT s t e) +
      (∑ e ∈ img3, reductionCost hnS hnT s t e) ≤
      matchingCost (reductionCost hnS hnT s t) M := by
    rw [← Finset.sum_union hdisj02, ← Finset.sum_union hdisj02_3, matchingCost]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset (Finset.union_subset himg0_sub himg2_sub) himg3_sub)
      fun e _ _ => reductionCost_nonneg hnS hnT s t e
  linarith

/-- Combined repaired statement of **Lemma 1, Part (ii)** (`lem:equiv-many-perfect`):
every perfect matching `M` of `I` yields a many-to-many matching of cost at most `cost(M)`. -/
theorem equiv_many_to_perfect_backward (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    {M : Finset (LeftV nS nT × RightV nS nT)}
    (hM : IsPerfectMatching (reductionGraph nS nT) M) :
    ∃ M' : Finset (Fin nS × Fin nT),
      IsManyToManyIdx M' ∧ m2mIdxCost s t M' ≤ matchingCost (reductionCost hnS hnT s t) M :=
  ⟨perfectToManyToManyIdx hnS hnT s t M,
    isManyToManyIdx_perfectToManyToManyIdx hnS hnT s t hM,
    perfectToManyToManyIdx_cost_le hnS hnT s t M⟩

/-- **Exact optimal-cost equivalence** (`lem:equiv-many-perfect`): the minimum many-to-many
matching cost on `(s, t)` equals the minimum perfect-matching cost on `I`. -/
theorem m2mIdxOptCost_eq_reductionOptCost (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) :
    m2mIdxOptCost hnS hnT s t = reductionOptCost hnS hnT s t := by
  apply le_antisymm
  · obtain ⟨M, hM, hcost⟩ := exists_perfectMatching_eq_reductionOptCost hnS hnT s t
    obtain ⟨M', hM', hle⟩ := equiv_many_to_perfect_backward hnS hnT s t hM
    exact (m2mIdxOptCost_le hnS hnT s t hM').trans (hle.trans hcost.le)
  · obtain ⟨M', hM', hcost⟩ := exists_m2mIdx_eq_optCost hnS hnT s t
    obtain ⟨M, hM, hle⟩ := equiv_many_to_perfect_forward hnS hnT s t hM'
    exact (reductionOptCost_le hnS hnT s t hM).trans (hle.trans hcost.le)

/-- `Finset Point2D` version of exact optimal-cost equivalence (`lem:equiv-many-perfect`). -/
theorem m2mOptCost_eq_reductionOptCost (S T : Finset Point2D)
    (hS : S.Nonempty) (hT : T.Nonempty) :
    m2mOptCost S T hS hT =
      reductionOptCost hS.card_pos hT.card_pos (finsetPoints S) (finsetPoints T) := by
  rw [m2mOptCost_eq_m2mIdxOptCost, m2mIdxOptCost_eq_reductionOptCost]

/-- Any `α`-approximate perfect matching of `I` maps via `perfectToManyToManyIdx` to an
`α`-approximate many-to-many matching of `(s, t)` (and for `α = 1`, an exact minimum-cost
many-to-many matching). -/
theorem approx_m2mIdx_of_approx_perfect (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) {α : ℝ}
    {M : Finset (LeftV nS nT × RightV nS nT)}
    (hM : IsPerfectMatching (reductionGraph nS nT) M)
    (happrox : matchingCost (reductionCost hnS hnT s t) M ≤ α * reductionOptCost hnS hnT s t) :
    IsManyToManyIdx (perfectToManyToManyIdx hnS hnT s t M) ∧
      m2mIdxCost s t (perfectToManyToManyIdx hnS hnT s t M) ≤ α * m2mIdxOptCost hnS hnT s t := by
  refine ⟨isManyToManyIdx_perfectToManyToManyIdx hnS hnT s t hM, ?_⟩
  rw [m2mIdxOptCost_eq_reductionOptCost]
  exact (perfectToManyToManyIdx_cost_le hnS hnT s t M).trans happrox

/-- Any minimum-cost perfect matching of `I` yields a minimum-cost many-to-many matching of
`(s, t)`. -/
theorem isMinCostManyToManyIdx_of_minCostPerfect (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    {M : Finset (LeftV nS nT × RightV nS nT)}
    (hM : IsMinCostPerfectMatching (reductionGraph nS nT) (reductionCost hnS hnT s t) M) :
    IsMinCostManyToManyIdx s t (perfectToManyToManyIdx hnS hnT s t M) := by
  refine isMinCostManyToManyIdx_iff.mpr
    ⟨isManyToManyIdx_perfectToManyToManyIdx hnS hnT s t hM.1, fun M' hM' => ?_⟩
  have h1 := perfectToManyToManyIdx_cost_le hnS hnT s t M
  have h2 := IsMinCostPerfectMatching.cost_eq_reductionOptCost hnS hnT hM
  have h3 := m2mIdxOptCost_eq_reductionOptCost hnS hnT s t
  have h4 := m2mIdxOptCost_le hnS hnT s t hM'
  linarith

end Lemma1Backward

section Lemma1Counterexample

/-- Helper constructing a planar point `(x, y) ∈ ℝ²`. -/
def mkPoint2D (x y : ℝ) : Point2D :=
  WithLp.toLp 2 ![x, y]

private theorem dist_mkPoint2D (x₁ y₁ x₂ y₂ : ℝ) :
    dist (mkPoint2D x₁ y₁) (mkPoint2D x₂ y₂) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [mkPoint2D, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- **Counterexample to the literal equality claim in Lemma 1(ii)** (`main.tex:470-472`):
for the non-degenerate 4-point planar instance `S = {(0,0), (0,1)}`, `T = {(2,0), (2,1)}`,
the reduction graph `I` admits a perfect matching (`copyPerfectMatching 2 2`) of cost `8`,
yet **no** many-to-many matching between `S` and `T` has cost equal to `8` (because every pair in
`S × T` has Euclidean length either `2` or `√5`, and no subset sum of `{2, 2, √5, √5}` equals `8`).
This motivates the sharp repair in `equiv_many_to_perfect_backward` replacing "cost `C`" by
"cost at most `C`". -/
theorem not_literal_equiv_many_perfect_part_ii :
    ∃ (s : Fin 2 → Point2D) (t : Fin 2 → Point2D)
      (M : Finset (LeftV 2 2 × RightV 2 2)),
      Function.Injective s ∧ Function.Injective t ∧
      Disjoint (Finset.univ.image s) (Finset.univ.image t) ∧
      IsPerfectMatching (reductionGraph 2 2) M ∧
      matchingCost (reductionCost (by omega) (by omega) s t) M = 8 ∧
      ∀ M' : Finset (Fin 2 × Fin 2), IsManyToManyIdx M' → m2mIdxCost s t M' ≠ 8 := by
  let s : Fin 2 → Point2D := ![mkPoint2D 0 0, mkPoint2D 0 1]
  let t : Fin 2 → Point2D := ![mkPoint2D 2 0, mkPoint2D 2 1]
  have hd00 : dist (s 0) (t 0) = 2 := by
    simp [s, t, dist_mkPoint2D]
  have hd11 : dist (s 1) (t 1) = 2 := by
    simp [s, t, dist_mkPoint2D]
  have hd01 : dist (s 0) (t 1) = Real.sqrt 5 := by
    simp [s, t, dist_mkPoint2D]
    norm_num
  have hd10 : dist (s 1) (t 0) = Real.sqrt 5 := by
    simp [s, t, dist_mkPoint2D]
    norm_num
  have hsqrt5_gt : (2 : ℝ) < Real.sqrt 5 := by
    have : (2 : ℝ) ^ 2 < 5 := by norm_num
    calc (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) this
  have hsqrt5_lt : Real.sqrt 5 < 3 := by
    have : (5 : ℝ) < (3 : ℝ) ^ 2 := by norm_num
    calc Real.sqrt 5 < Real.sqrt ((3 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) this
      _ = 3 := Real.sqrt_sq (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnnS0 : nnIdxDist (by omega) t (s 0) = 2 := by
    apply le_antisymm
    · exact (nnIdxDist_le_dist (by omega) t (s 0) 0).trans_eq hd00
    · rw [nnIdxDist_eq_dist]
      generalize nearestIdx (by omega) t (s 0) = j
      fin_cases j
      · change 2 ≤ dist (s 0) (t 0); linarith
      · change 2 ≤ dist (s 0) (t 1); linarith
  have hnnS1 : nnIdxDist (by omega) t (s 1) = 2 := by
    apply le_antisymm
    · exact (nnIdxDist_le_dist (by omega) t (s 1) 1).trans_eq hd11
    · rw [nnIdxDist_eq_dist]
      generalize nearestIdx (by omega) t (s 1) = j
      fin_cases j
      · change 2 ≤ dist (s 1) (t 0); linarith
      · change 2 ≤ dist (s 1) (t 1); linarith
  have hnnT0 : nnIdxDist (by omega) s (t 0) = 2 := by
    apply le_antisymm
    · exact (nnIdxDist_le_dist (by omega) s (t 0) 0).trans_eq (by rw [dist_comm, hd00])
    · rw [nnIdxDist_eq_dist]
      generalize nearestIdx (by omega) s (t 0) = i
      fin_cases i
      · change 2 ≤ dist (t 0) (s 0); rw [dist_comm]; linarith
      · change 2 ≤ dist (t 0) (s 1); rw [dist_comm]; linarith
  have hnnT1 : nnIdxDist (by omega) s (t 1) = 2 := by
    apply le_antisymm
    · exact (nnIdxDist_le_dist (by omega) s (t 1) 1).trans_eq (by rw [dist_comm, hd11])
    · rw [nnIdxDist_eq_dist]
      generalize nearestIdx (by omega) s (t 1) = i
      fin_cases i
      · change 2 ≤ dist (t 1) (s 0); rw [dist_comm]; linarith
      · change 2 ≤ dist (t 1) (s 1); rw [dist_comm]; linarith
  have hcost_copy : matchingCost (reductionCost (by omega) (by omega) s t)
      (copyPerfectMatching 2 2) = 8 := by
    rw [matchingCost_copyPerfectMatching]
    simp [Fin.sum_univ_two, hnnS0, hnnS1, hnnT0, hnnT1]
    norm_num
  refine ⟨s, t, copyPerfectMatching 2 2, ?_, ?_, ?_, isPerfectMatching_copyPerfectMatching 2 2,
    hcost_copy, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have h1 : (s 0) 1 = (s 1) 1 := congrArg (fun p : Point2D => p 1) hij
      simp [s, mkPoint2D] at h1
    · exfalso
      have h1 : (s 1) 1 = (s 0) 1 := congrArg (fun p : Point2D => p 1) hij
      simp [s, mkPoint2D] at h1
    · rfl
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have h1 : (t 0) 1 = (t 1) 1 := congrArg (fun p : Point2D => p 1) hij
      simp [t, mkPoint2D] at h1
    · exfalso
      have h1 : (t 1) 1 = (t 0) 1 := congrArg (fun p : Point2D => p 1) hij
      simp [t, mkPoint2D] at h1
    · rfl
  · rw [Finset.disjoint_left]
    intro p hpS hpT
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpS
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hpT
    have h0 : (t j) 0 = (s i) 0 := congrArg (fun q : Point2D => q 0) hj
    fin_cases i <;> fin_cases j <;> simp [s, t, mkPoint2D] at h0
  · intro M' _ hEq
    -- Express m2mIdxCost s t M' as a sum over the 4 pairs in Fin 2 × Fin 2.
    have hsum : m2mIdxCost s t M' =
        (if ((0 : Fin 2), (0 : Fin 2)) ∈ M' then (2 : ℝ) else 0) +
        (if ((0 : Fin 2), (1 : Fin 2)) ∈ M' then Real.sqrt 5 else 0) +
        (if ((1 : Fin 2), (0 : Fin 2)) ∈ M' then Real.sqrt 5 else 0) +
        (if ((1 : Fin 2), (1 : Fin 2)) ∈ M' then (2 : ℝ) else 0) := by
      rw [m2mIdxCost_eq_sum]
      conv_lhs => rw [← Finset.univ_inter M']
      rw [← Finset.sum_ite_mem, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, hd00, hd01, hd10, hd11]
      ring
    rw [hsum] at hEq
    split_ifs at hEq <;> nlinarith [hsqrt5_gt, hsqrt5_lt, hsq5]

end Lemma1Counterexample

section TwoApprox

variable {nS nT : ℕ}

/-- **Section 4 — 2-Approximation Algorithm** (`main.tex:567`): for each point `u ∈ S`, add
`(u, η_T(u))`, and for each point `v ∈ T`, add `(η_S(v), v)`. -/
noncomputable def twoApproxMatchingIdx (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) : Finset (Fin nS × Fin nT) :=
  (Finset.univ.image fun u : Fin nS => (u, nearestIdx hnT t (s u))) ∪
    (Finset.univ.image fun v : Fin nT => (nearestIdx hnS s (t v), v))

/-- `Finset Point2D` version of the nearest-neighbor 2-approximation matching (`main.tex:567`). -/
noncomputable def twoApproxMatching (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty) :
    Finset (Point2D × Point2D) := by
  classical
  exact (S.image fun u => (u, nearestNeighbor T hT u)) ∪
    (T.image fun v => (nearestNeighbor S hS v, v))

/-- The nearest-neighbor matching `twoApproxMatchingIdx` is a valid many-to-many matching. -/
theorem mem_twoApproxMatchingIdx_left (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (u : Fin nS) :
    (u, nearestIdx hnT t (s u)) ∈ twoApproxMatchingIdx hnS hnT s t :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)

theorem mem_twoApproxMatchingIdx_right (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (v : Fin nT) :
    (nearestIdx hnS s (t v), v) ∈ twoApproxMatchingIdx hnS hnT s t :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)

/-- The nearest-neighbor matching `twoApproxMatchingIdx` is a valid many-to-many matching. -/
theorem isManyToManyIdx_twoApproxMatchingIdx (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) :
    IsManyToManyIdx (twoApproxMatchingIdx hnS hnT s t) :=
  isManyToManyIdx_iff.mpr
    ⟨fun u => ⟨nearestIdx hnT t (s u), mem_twoApproxMatchingIdx_left hnS hnT s t u⟩,
     fun v => ⟨nearestIdx hnS s (t v), mem_twoApproxMatchingIdx_right hnS hnT s t v⟩⟩

/-- `Finset Point2D` validity of `twoApproxMatching`. -/
theorem isManyToManyMatching_twoApproxMatching (S T : Finset Point2D)
    (hS : S.Nonempty) (hT : T.Nonempty) :
    IsManyToManyMatching S T (twoApproxMatching S T hS hT) := by
  classical
  refine isManyToManyMatching_iff.mpr ⟨?_, ?_, ?_⟩
  · intro e he
    simp only [twoApproxMatching, Finset.mem_union, Finset.mem_image] at he
    rcases he with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
    · exact Finset.mem_product.mpr ⟨hu, nearestNeighbor_mem T hT u⟩
    · exact Finset.mem_product.mpr ⟨nearestNeighbor_mem S hS v, hv⟩
  · intro u hu
    refine ⟨nearestNeighbor T hT u, nearestNeighbor_mem T hT u, ?_⟩
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
  · intro v hv
    refine ⟨nearestNeighbor S hS v, nearestNeighbor_mem S hS v, ?_⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)

/-- **Lemma (`main.tex:569-575`)**: the cost of the nearest-neighbor matching
`twoApproxMatchingIdx` is at most twice the cost of any many-to-many matching `M*`. -/
theorem twoApproxMatchingIdx_cost_le_two_mul (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    {Mstar : Finset (Fin nS × Fin nT)} (hMstar : IsManyToManyIdx Mstar) :
    m2mIdxCost s t (twoApproxMatchingIdx hnS hnT s t) ≤ 2 * m2mIdxCost s t Mstar := by
  obtain ⟨hMstarL, hMstarR⟩ := isManyToManyIdx_iff.mp hMstar
  have h1 : m2mIdxCost s t (twoApproxMatchingIdx hnS hnT s t) ≤
      (∑ u : Fin nS, nnIdxDist hnT t (s u)) + ∑ v : Fin nT, nnIdxDist hnS s (t v) := by
    have hu := m2mIdxCost_union_le s t
      (Finset.univ.image fun u : Fin nS => (u, nearestIdx hnT t (s u)))
      (Finset.univ.image fun v : Fin nT => (nearestIdx hnS s (t v), v))
    have hL : m2mIdxCost s t
        (Finset.univ.image fun u : Fin nS => (u, nearestIdx hnT t (s u))) =
        ∑ u : Fin nS, nnIdxDist hnT t (s u) := by
      rw [m2mIdxCost_eq_sum, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
      exact Finset.sum_congr rfl fun u _ => (nnIdxDist_eq_dist hnT t (s u)).symm
    have hR : m2mIdxCost s t
        (Finset.univ.image fun v : Fin nT => (nearestIdx hnS s (t v), v)) =
        ∑ v : Fin nT, nnIdxDist hnS s (t v) := by
      rw [m2mIdxCost_eq_sum, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [nnIdxDist_eq_dist, dist_comm]
    change m2mIdxCost s t (_ ∪ _) ≤ _
    linarith
  -- Choose one incident edge in Mstar for each u ∈ Fin nS and each v ∈ Fin nT.
  let qL : Fin nS → Fin nT := fun u => (hMstarL u).choose
  have hqL : ∀ u, (u, qL u) ∈ Mstar := fun u => (hMstarL u).choose_spec
  let pR : Fin nT → Fin nS := fun v => (hMstarR v).choose
  have hpR : ∀ v, (pR v, v) ∈ Mstar := fun v => (hMstarR v).choose_spec
  have hS_le : ∑ u : Fin nS, nnIdxDist hnT t (s u) ≤ m2mIdxCost s t Mstar := by
    calc ∑ u : Fin nS, nnIdxDist hnT t (s u)
        ≤ ∑ u : Fin nS, dist (s u) (t (qL u)) :=
          Finset.sum_le_sum fun u _ => nnIdxDist_le_dist hnT t (s u) (qL u)
      _ = ∑ e ∈ Finset.univ.image (fun u : Fin nS => (u, qL u)), dist (s e.1) (t e.2) := by
          rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
      _ ≤ m2mIdxCost s t Mstar := by
          rw [m2mIdxCost_eq_sum]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => dist_nonneg)
          intro e he
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
          exact hqL u
  have hT_le : ∑ v : Fin nT, nnIdxDist hnS s (t v) ≤ m2mIdxCost s t Mstar := by
    calc ∑ v : Fin nT, nnIdxDist hnS s (t v)
        ≤ ∑ v : Fin nT, dist (s (pR v)) (t v) :=
          Finset.sum_le_sum fun v _ => by
            simpa only [dist_comm] using nnIdxDist_le_dist hnS s (t v) (pR v)
      _ = ∑ e ∈ Finset.univ.image (fun v : Fin nT => (pR v, v)), dist (s e.1) (t e.2) := by
          rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
      _ ≤ m2mIdxCost s t Mstar := by
          rw [m2mIdxCost_eq_sum]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => dist_nonneg)
          intro e he
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
          exact hpR v
  linarith

/-- Corollary: `twoApproxMatchingIdx` achieves cost between `OPT` and `2 * OPT`. -/
theorem twoApproxMatchingIdx_opt_bounds (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) :
    m2mIdxOptCost hnS hnT s t ≤ m2mIdxCost s t (twoApproxMatchingIdx hnS hnT s t) ∧
      m2mIdxCost s t (twoApproxMatchingIdx hnS hnT s t) ≤ 2 * m2mIdxOptCost hnS hnT s t := by
  refine ⟨m2mIdxOptCost_le hnS hnT s t (isManyToManyIdx_twoApproxMatchingIdx hnS hnT s t), ?_⟩
  obtain ⟨Mstar, hMstar, hcost⟩ := exists_m2mIdx_eq_optCost hnS hnT s t
  rw [← hcost]
  exact twoApproxMatchingIdx_cost_le_two_mul hnS hnT s t hMstar

/-- `Finset Point2D` version of **Lemma (`main.tex:569-575`)**. -/
theorem twoApproxMatching_cost_le_two_mul (S T : Finset Point2D)
    (hS : S.Nonempty) (hT : T.Nonempty)
    {Mstar : Finset (Point2D × Point2D)} (hMstar : IsManyToManyMatching S T Mstar) :
    m2mCost (twoApproxMatching S T hS hT) ≤ 2 * m2mCost Mstar := by
  classical
  obtain ⟨_, hMstarL, hMstarR⟩ := isManyToManyMatching_iff.mp hMstar
  have h1 : m2mCost (twoApproxMatching S T hS hT) ≤
      (∑ u ∈ S, nnDist T hT u) + ∑ v ∈ T, nnDist S hS v := by
    have hu := m2mCost_union_le
      (S.image fun u => (u, nearestNeighbor T hT u))
      (T.image fun v => (nearestNeighbor S hS v, v))
    have hL : m2mCost (S.image fun u => (u, nearestNeighbor T hT u)) = ∑ u ∈ S, nnDist T hT u := by
      rw [m2mCost_eq_sum, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
      exact Finset.sum_congr rfl fun u _ => (nnDist_eq_dist T hT u).symm
    have hR : m2mCost (T.image fun v => (nearestNeighbor S hS v, v)) = ∑ v ∈ T, nnDist S hS v := by
      rw [m2mCost_eq_sum, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [nnDist_eq_dist, dist_comm]
    change m2mCost (_ ∪ _) ≤ _
    linarith
  have hS_le : ∑ u ∈ S, nnDist T hT u ≤ m2mCost Mstar := by
    let qL : Point2D → Point2D := fun u =>
      if hu : u ∈ S then (hMstarL u hu).choose else u
    have hqL_mem : ∀ u ∈ S, (u, qL u) ∈ Mstar := by
      intro u hu
      simpa only [qL, dite_eq_left, hu] using (hMstarL u hu).choose_spec.2
    have hqL_T : ∀ u ∈ S, qL u ∈ T := by
      intro u hu
      simpa only [qL, dite_eq_left, hu] using (hMstarL u hu).choose_spec.1
    calc ∑ u ∈ S, nnDist T hT u
        ≤ ∑ u ∈ S, dist u (qL u) :=
          Finset.sum_le_sum fun u hu => nnDist_le_dist hT u (hqL_T u hu)
      _ = ∑ e ∈ S.image (fun u => (u, qL u)), dist e.1 e.2 := by
          rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
      _ ≤ m2mCost Mstar := by
          rw [m2mCost_eq_sum]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => dist_nonneg)
          intro e he
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
          exact hqL_mem u hu
  have hT_le : ∑ v ∈ T, nnDist S hS v ≤ m2mCost Mstar := by
    let pR : Point2D → Point2D := fun v =>
      if hv : v ∈ T then (hMstarR v hv).choose else v
    have hpR_mem : ∀ v ∈ T, (pR v, v) ∈ Mstar := by
      intro v hv
      simpa only [pR, dite_eq_left, hv] using (hMstarR v hv).choose_spec.2
    have hpR_S : ∀ v ∈ T, pR v ∈ S := by
      intro v hv
      simpa only [pR, dite_eq_left, hv] using (hMstarR v hv).choose_spec.1
    calc ∑ v ∈ T, nnDist S hS v
        ≤ ∑ v ∈ T, dist (pR v) v :=
          Finset.sum_le_sum fun v hv => by
            simpa only [dist_comm] using nnDist_le_dist hS v (hpR_S v hv)
      _ = ∑ e ∈ T.image (fun v => (pR v, v)), dist e.1 e.2 := by
          rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
      _ ≤ m2mCost Mstar := by
          rw [m2mCost_eq_sum]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => dist_nonneg)
          intro e he
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
          exact hpR_mem v hv
  linarith

/-- **Asymptotic `O(n log n)` operation-charge bound for Lemma 1 and Theorem 2**
(`main.tex:485-486, 563-568`): whenever planar nearest-neighbor preprocessing on `k` points is
charged at most `C * k * (⌊log₂ k⌋ + 1)` and each nearest-neighbor query is charged at most
`C * (⌊log₂ k⌋ + 1)` (as achieved by Voronoi diagrams + triangulation + Kirkpatrick's planar
point location), the total operation cost `nnChargeTotal prepCost queryCost nS nT` on
`n = nS + nT` points is bounded by a monotone `f(n) = O(n log n)`. -/
theorem nnChargeTotal_isBigO_n_log_n (C : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧
      (fun n : ℕ => (f n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n * Nat.log 2 n : ℝ)) ∧
      ∀ (prepCost queryCost : ℕ → ℕ),
        (∀ k, prepCost k ≤ C * k * (Nat.log 2 k + 1)) →
        (∀ k, queryCost k ≤ C * (Nat.log 2 k + 1)) →
        ∀ nS nT, nnChargeTotal prepCost queryCost nS nT ≤ f (nS + nT) := by
  let f : ℕ → ℕ := fun n => (2 * C + 1) * n * (Nat.log 2 n + 1)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro a b hab
    have hlog : Nat.log 2 a ≤ Nat.log 2 b := Nat.log_mono_right hab
    have h1 : (2 * C + 1) * a ≤ (2 * C + 1) * b := Nat.mul_le_mul_left _ hab
    exact Nat.mul_le_mul h1 (Nat.add_le_add_right hlog 1)
  · refine Asymptotics.IsBigO.of_bound ((4 * C + 2 : ℕ) : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hL : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
    have hbound : f n ≤ (4 * C + 2) * (n * Nat.log 2 n) := by
      simp only [f]
      have h1 : Nat.log 2 n + 1 ≤ 2 * Nat.log 2 n := by omega
      calc (2 * C + 1) * n * (Nat.log 2 n + 1)
          ≤ (2 * C + 1) * n * (2 * Nat.log 2 n) := Nat.mul_le_mul_left _ h1
        _ = (4 * C + 2) * (n * Nat.log 2 n) := by ring
    have hreal : (f n : ℝ) ≤ ((4 * C + 2 : ℕ) : ℝ) * ((n * Nat.log 2 n : ℕ) : ℝ) := by
      exact_mod_cast hbound
    rw [Real.norm_natCast, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simpa [Nat.cast_mul] using hreal
  · intro prepCost queryCost hprep hquery nS nT
    have hlogS : Nat.log 2 nS ≤ Nat.log 2 (nS + nT) := Nat.log_mono_right (Nat.le_add_right _ _)
    have hlogT : Nat.log 2 nT ≤ Nat.log 2 (nS + nT) := Nat.log_mono_right (Nat.le_add_left _ _)
    have hpS := (hprep nS).trans (Nat.mul_le_mul_left (C * nS) (Nat.add_le_add_right hlogS 1))
    have hpT := (hprep nT).trans (Nat.mul_le_mul_left (C * nT) (Nat.add_le_add_right hlogT 1))
    have hqS := Nat.mul_le_mul_left nT
      ((hquery nS).trans (Nat.mul_le_mul_left C (Nat.add_le_add_right hlogS 1)))
    have hqT := Nat.mul_le_mul_left nS
      ((hquery nT).trans (Nat.mul_le_mul_left C (Nat.add_le_add_right hlogT 1)))
    rw [nnChargeTotal_eq]
    simp only [f]
    have hlin : nS + nT ≤ (nS + nT) * (Nat.log 2 (nS + nT) + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    nlinarith

/-- **Lemma 1 (`lem:equiv-many-perfect`, `main.tex:485-486`)**: executing
`mkImplicitReductionWithNN` on any planar nearest-neighbor structures `nnS`, `nnT` satisfying
`O(k log k)` build and `O(log k)` query bounds incurs `O(n log n)` total executed cost. -/
theorem lemma1_reduction_withNN_time_bound (C : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧
      (fun n : ℕ => (f n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n * Nat.log 2 n : ℝ)) ∧
      ∀ (prepCost queryCost : ℕ → ℕ),
        (∀ k, prepCost k ≤ C * k * (Nat.log 2 k + 1)) →
        (∀ k, queryCost k ≤ C * (Nat.log 2 k + 1)) →
        ∀ {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
          (s : Fin nS → Point2D) (t : Fin nT → Point2D)
          (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t),
          nnS.HasCostBounds prepCost queryCost →
          nnT.HasCostBounds prepCost queryCost →
          (mkImplicitReductionWithNN nnS nnT).2 ≤ f (nS + nT) := by
  obtain ⟨f, hf1, hf2, hf3⟩ := nnChargeTotal_isBigO_n_log_n C
  exact ⟨f, hf1, hf2, fun prepCost queryCost hprep hquery nS nT hnS hnT s t nnS nnT hS hT =>
    (mkImplicitReductionWithNN_snd_le nnS nnT hS hT).trans
      (hf3 prepCost queryCost hprep hquery nS nT)⟩

/-- Executed nearest-neighbor 2-approximation (`main.tex:563-568`) driven by abstract
planar nearest-neighbor structures `nnS`, `nnT` (Voronoi diagram + Kirkpatrick point location),
returning `(M, executedCost)`. -/
noncomputable def twoApproxIdxWithNN {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) :
    Finset (Fin nS × Fin nT) × ℕ :=
  let bT := nnT.build
  let bS := nnS.build
  let qT := fun u : Fin nS => nnT.query bT.1 (s u)
  let qS := fun v : Fin nT => nnS.query bS.1 (t v)
  let M := (Finset.univ.image fun u : Fin nS => (u, (qT u).1)) ∪
    (Finset.univ.image fun v : Fin nT => ((qS v).1, v))
  let cost := bT.2 + (∑ u : Fin nS, (qT u).2) + bS.2 + (∑ v : Fin nT, (qS v).2) + (nS + nT)
  (M, cost)

theorem isManyToManyIdx_twoApproxIdxWithNN {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) :
    IsManyToManyIdx (twoApproxIdxWithNN nnS nnT).1 := by
  refine isManyToManyIdx_iff.mpr ⟨fun u => ⟨(nnT.query nnT.build.1 (s u)).1, ?_⟩,
    fun v => ⟨(nnS.query nnS.build.1 (t v)).1, ?_⟩⟩
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)

theorem twoApproxIdxWithNN_cost_le_two_mul {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t)
    {Mstar : Finset (Fin nS × Fin nT)} (hMstar : IsManyToManyIdx Mstar) :
    m2mIdxCost s t (twoApproxIdxWithNN nnS nnT).1 ≤ 2 * m2mIdxCost s t Mstar := by
  obtain ⟨hMstarL, hMstarR⟩ := isManyToManyIdx_iff.mp hMstar
  let bT := nnT.build
  let bS := nnS.build
  let qT := fun u : Fin nS => nnT.query bT.1 (s u)
  let qS := fun v : Fin nT => nnS.query bS.1 (t v)
  have h1 : m2mIdxCost s t (twoApproxIdxWithNN nnS nnT).1 ≤
      (∑ u : Fin nS, nnIdxDist hnT t (s u)) + ∑ v : Fin nT, nnIdxDist hnS s (t v) := by
    have hu := m2mIdxCost_union_le s t
      (Finset.univ.image fun u : Fin nS => (u, (qT u).1))
      (Finset.univ.image fun v : Fin nT => ((qS v).1, v))
    have hL : m2mIdxCost s t (Finset.univ.image fun u : Fin nS => (u, (qT u).1)) =
        ∑ u : Fin nS, nnIdxDist hnT t (s u) := by
      rw [m2mIdxCost_eq_sum, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
      exact Finset.sum_congr rfl fun u _ => nnT.dist_query_eq_nnIdxDist (s u)
    have hR : m2mIdxCost s t (Finset.univ.image fun v : Fin nT => ((qS v).1, v)) =
        ∑ v : Fin nT, nnIdxDist hnS s (t v) := by
      rw [m2mIdxCost_eq_sum, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [dist_comm]
      exact nnS.dist_query_eq_nnIdxDist (t v)
    change m2mIdxCost s t (_ ∪ _) ≤ _
    linarith
  let fL : Fin nS → Fin nT := fun u => (hMstarL u).choose
  have hfL : ∀ u, (u, fL u) ∈ Mstar := fun u => (hMstarL u).choose_spec
  let fR : Fin nT → Fin nS := fun v => (hMstarR v).choose
  have hfR : ∀ v, (fR v, v) ∈ Mstar := fun v => (hMstarR v).choose_spec
  have hS_le : ∑ u : Fin nS, nnIdxDist hnT t (s u) ≤ m2mIdxCost s t Mstar := by
    calc ∑ u : Fin nS, nnIdxDist hnT t (s u)
        ≤ ∑ u : Fin nS, dist (s u) (t (fL u)) :=
          Finset.sum_le_sum fun u _ => nnIdxDist_le_dist hnT t (s u) (fL u)
      _ = ∑ e ∈ Finset.univ.image (fun u : Fin nS => (u, fL u)), dist (s e.1) (t e.2) := by
          rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
      _ ≤ m2mIdxCost s t Mstar := by
          rw [m2mIdxCost_eq_sum]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => dist_nonneg)
          intro e he
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
          exact hfL u
  have hT_le : ∑ v : Fin nT, nnIdxDist hnS s (t v) ≤ m2mIdxCost s t Mstar := by
    calc ∑ v : Fin nT, nnIdxDist hnS s (t v)
        ≤ ∑ v : Fin nT, dist (s (fR v)) (t v) :=
          Finset.sum_le_sum fun v _ => by
            simpa only [dist_comm] using nnIdxDist_le_dist hnS s (t v) (fR v)
      _ = ∑ e ∈ Finset.univ.image (fun v : Fin nT => (fR v, v)), dist (s e.1) (t e.2) := by
          rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
      _ ≤ m2mIdxCost s t Mstar := by
          rw [m2mIdxCost_eq_sum]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => dist_nonneg)
          intro e he
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
          exact hfR v
  linarith

theorem twoApproxIdxWithNN_opt_bounds {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t) :
    m2mIdxOptCost hnS hnT s t ≤ m2mIdxCost s t (twoApproxIdxWithNN nnS nnT).1 ∧
      m2mIdxCost s t (twoApproxIdxWithNN nnS nnT).1 ≤ 2 * m2mIdxOptCost hnS hnT s t := by
  refine ⟨m2mIdxOptCost_le hnS hnT s t (isManyToManyIdx_twoApproxIdxWithNN nnS nnT), ?_⟩
  obtain ⟨Mstar, hMstar, hcost⟩ := exists_m2mIdx_eq_optCost hnS hnT s t
  rw [← hcost]
  exact twoApproxIdxWithNN_cost_le_two_mul nnS nnT hMstar

theorem twoApproxIdxWithNN_snd_le {hnS : 0 < nS} {hnT : 0 < nT}
    {s : Fin nS → Point2D} {t : Fin nT → Point2D}
    (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t)
    {prepCost queryCost : ℕ → ℕ}
    (hS : nnS.HasCostBounds prepCost queryCost)
    (hT : nnT.HasCostBounds prepCost queryCost) :
    (twoApproxIdxWithNN nnS nnT).2 ≤ nnChargeTotal prepCost queryCost nS nT := by
  have hsumT : ∑ u : Fin nS, (nnT.query nnT.build.1 (s u)).2 ≤ nS * queryCost nT := by
    calc ∑ u : Fin nS, (nnT.query nnT.build.1 (s u)).2
        ≤ ∑ _u : Fin nS, queryCost nT := Finset.sum_le_sum fun u _ => hT.query_le (s u)
      _ = nS * queryCost nT := by simp
  have hsumS : ∑ v : Fin nT, (nnS.query nnS.build.1 (t v)).2 ≤ nT * queryCost nS := by
    calc ∑ v : Fin nT, (nnS.query nnS.build.1 (t v)).2
        ≤ ∑ _v : Fin nT, queryCost nS := Finset.sum_le_sum fun v _ => hS.query_le (t v)
      _ = nT * queryCost nS := by simp
  dsimp only [twoApproxIdxWithNN]
  rw [nnChargeTotal_eq]
  linarith [hS.build_le, hT.build_le, hsumT, hsumS]

/-- Executed `Finset Point2D` version of the 2-approximation algorithm driven by `PlanarNN`. -/
noncomputable def twoApproxWithNN (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty)
    (nnS : PlanarNN hS.card_pos (finsetPoints S))
    (nnT : PlanarNN hT.card_pos (finsetPoints T)) : Finset (Point2D × Point2D) × ℕ :=
  let res := twoApproxIdxWithNN nnS nnT
  (idxToFinsetMatching S T res.1, res.2)

theorem twoApproxWithNN_spec (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty)
    (nnS : PlanarNN hS.card_pos (finsetPoints S))
    (nnT : PlanarNN hT.card_pos (finsetPoints T)) :
    IsManyToManyMatching S T (twoApproxWithNN S T hS hT nnS nnT).1 ∧
      m2mCost (twoApproxWithNN S T hS hT nnS nnT).1 ≤ 2 * m2mOptCost S T hS hT := by
  dsimp only [twoApproxWithNN]
  refine ⟨isManyToManyMatching_idxToFinsetMatching
    (isManyToManyIdx_twoApproxIdxWithNN nnS nnT), ?_⟩
  rw [m2mCost_idxToFinsetMatching, m2mOptCost_eq_m2mIdxOptCost]
  exact (twoApproxIdxWithNN_opt_bounds nnS nnT).2

/-- **Theorem 2 (`thm:2approx`, `main.tex:563-565`)**: `twoApproxMatching` and the `PlanarNN`-wired
`twoApproxWithNN` / `twoApproxIdxWithNN` compute a 2-approximate planar many-to-many matching, and
for any Voronoi/Kirkpatrick `PlanarNN` structures satisfying `O(k log k)` build and `O(log k)`
query bounds, the executed operation cost is `O(n log n)`. -/
theorem thm_twoApprox (C : ℕ) :
    (∀ (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty),
      IsManyToManyMatching S T (twoApproxMatching S T hS hT) ∧
      m2mCost (twoApproxMatching S T hS hT) ≤ 2 * m2mOptCost S T hS hT) ∧
    (∀ (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty)
      (nnS : PlanarNN hS.card_pos (finsetPoints S))
      (nnT : PlanarNN hT.card_pos (finsetPoints T)),
      IsManyToManyMatching S T (twoApproxWithNN S T hS hT nnS nnT).1 ∧
      m2mCost (twoApproxWithNN S T hS hT nnS nnT).1 ≤ 2 * m2mOptCost S T hS hT) ∧
    ∃ f : ℕ → ℕ, Monotone f ∧
      (fun n : ℕ => (f n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n * Nat.log 2 n : ℝ)) ∧
      ∀ (prepCost queryCost : ℕ → ℕ),
        (∀ k, prepCost k ≤ C * k * (Nat.log 2 k + 1)) →
        (∀ k, queryCost k ≤ C * (Nat.log 2 k + 1)) →
        (∀ {nS nT : ℕ} (hnS : 0 < nS) (hnT : 0 < nT)
          (s : Fin nS → Point2D) (t : Fin nT → Point2D)
          (nnS : PlanarNN hnS s) (nnT : PlanarNN hnT t),
          nnS.HasCostBounds prepCost queryCost →
          nnT.HasCostBounds prepCost queryCost →
          (twoApproxIdxWithNN nnS nnT).2 ≤ f (nS + nT)) ∧
        (∀ (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty)
          (nnS : PlanarNN hS.card_pos (finsetPoints S))
          (nnT : PlanarNN hT.card_pos (finsetPoints T)),
          nnS.HasCostBounds prepCost queryCost →
          nnT.HasCostBounds prepCost queryCost →
          (twoApproxWithNN S T hS hT nnS nnT).2 ≤ f (S.card + T.card)) := by
  refine ⟨fun S T hS hT => ⟨isManyToManyMatching_twoApproxMatching S T hS hT, ?_⟩,
    fun S T hS hT nnS nnT => twoApproxWithNN_spec S T hS hT nnS nnT, ?_⟩
  · obtain ⟨Mstar, hMstar, hcost⟩ := exists_m2m_eq_optCost S T hS hT
    rw [← hcost]
    exact twoApproxMatching_cost_le_two_mul S T hS hT hMstar
  · obtain ⟨f, hf1, hf2, hf3⟩ := nnChargeTotal_isBigO_n_log_n C
    refine ⟨f, hf1, hf2, fun prepCost queryCost hprep hquery => ⟨?_, ?_⟩⟩
    · intro nS nT hnS hnT s t nnS nnT hS hT
      exact (twoApproxIdxWithNN_snd_le nnS nnT hS hT).trans
        (hf3 prepCost queryCost hprep hquery nS nT)
    · intro S T hS hT nnS nnT hSn hTn
      exact (twoApproxIdxWithNN_snd_le nnS nnT hSn hTn).trans
        (hf3 prepCost queryCost hprep hquery S.card T.card)

/-- Non-vacuity witness for `twoApproxWithNN` using `PlanarNN.canonical` (`C = 1`). -/
theorem twoApproxWithNN_nonvacuity (S T : Finset Point2D) (hS : S.Nonempty) (hT : T.Nonempty) :
    let nnS := PlanarNN.canonical hS.card_pos (finsetPoints S)
    let nnT := PlanarNN.canonical hT.card_pos (finsetPoints T)
    IsManyToManyMatching S T (twoApproxWithNN S T hS hT nnS nnT).1 ∧
      m2mCost (twoApproxWithNN S T hS hT nnS nnT).1 ≤ 2 * m2mOptCost S T hS hT ∧
      (twoApproxWithNN S T hS hT nnS nnT).2 ≤
        3 * (S.card + T.card) * (Nat.log 2 (S.card + T.card) + 1) := by
  dsimp only
  set nnS := PlanarNN.canonical hS.card_pos (finsetPoints S)
  set nnT := PlanarNN.canonical hT.card_pos (finsetPoints T)
  have hspec := twoApproxWithNN_spec S T hS hT nnS nnT
  refine ⟨hspec.1, hspec.2, ?_⟩
  have hle := twoApproxIdxWithNN_snd_le nnS nnT
    (PlanarNN.canonical_hasCostBounds hS.card_pos (finsetPoints S))
    (PlanarNN.canonical_hasCostBounds hT.card_pos (finsetPoints T))
  have hlogS : Nat.log 2 S.card ≤ Nat.log 2 (S.card + T.card) :=
    Nat.log_mono_right (Nat.le_add_right _ _)
  have hlogT : Nat.log 2 T.card ≤ Nat.log 2 (S.card + T.card) :=
    Nat.log_mono_right (Nat.le_add_left _ _)
  have h1 := Nat.mul_le_mul_left S.card (Nat.add_le_add_right hlogT 1)
  have h2 := Nat.mul_le_mul_left T.card (Nat.add_le_add_right hlogS 1)
  have h3 := Nat.mul_le_mul_left S.card (Nat.add_le_add_right hlogS 1)
  have h4 := Nat.mul_le_mul_left T.card (Nat.add_le_add_right hlogT 1)
  have hlin : S.card + T.card ≤ (S.card + T.card) * (Nat.log 2 (S.card + T.card) + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  dsimp only [twoApproxWithNN]
  rw [nnChargeTotal_eq] at hle
  nlinarith

end TwoApprox

end Papers.arxiv_2109_07524
