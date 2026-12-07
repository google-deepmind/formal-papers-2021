module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiandong Wang, Panpan Zhang, "Directed
   Hybrid Random Networks Mixing Preferential Attachment with Uniform Attachment Mechanisms",
   arXiv:2101.04611 (v2), https://arxiv.org/abs/2101.04611. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_04611.Model

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.GCongr
import Papers.arxiv_2101_04611.CoupledSampler
import Papers.arxiv_2101_04611.VertexProcess
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Finite-Atom Path Coupling for Directed Hybrid Random Networks

This module constructs a Markovian path coupling on pairs of directed hybrid random network
states differing by a single transition step and establishes the uniform $O(\log(n + 2))$ bound on
the difference of conditional expected degree counts under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04611».exists_const_abs_integral_pow_inDegCount_sub_le`: for $\beta < 1$,
  there exists $K > 0$ such that for every horizon $n$, step $t < n$, state `s`, step choices
  `c₁ c₂ : StepChoice s`, and degree `m : ℕ`,
  $$|\mathbb{E}[N_m^{\mathrm{in}}(n) \mid X_{t+1} = \mathrm{applyStep}(s, c_1)] -
    \mathbb{E}[N_m^{\mathrm{in}}(n) \mid X_{t+1} = \mathrm{applyStep}(s, c_2)]| \le
    K (1 + \log(n + 2)).$$

## Source correspondence

* Appendix C in `HRN-arxiv.tex` (`arXiv:2101.04611v2`).

## Source discrepancies

None.
-/

public section

namespace Papers.arxiv_2101_04611

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ### Path Coupling Invariants and $k$-Step Trajectory Coupling -/

private def scenInc (θ : HRNParams) (y : StepSeed) : ℕ :=
  if (y 0).1 < θ.alpha ∨ θ.alpha + θ.beta ≤ (y 0).1 then 1 else 0

private def stepEdgeTarget (s : HRNState) : StepChoice s → ℕ
  | .sc1 i => i.1
  | .sc2 _ i => i.1
  | .sc3 _ => s.vertexCount + 1

private theorem stepEdgeTarget_mem_vertexSet (s : HRNState) (c : StepChoice s) :
    stepEdgeTarget s c ∈ (applyStep s c).vertexSet := by
  cases c with
  | sc1 i => simp [stepEdgeTarget, vertexSet_applyStep_sc1]
  | sc2 _ i => simp [stepEdgeTarget, vertexSet_applyStep_sc2]
  | sc3 _ => simp [stepEdgeTarget, vertexSet_applyStep_sc3]

private theorem choiceFromCoords_props (θ : HRNParams) (s : HRNState)
    (inV outV : ↥s.vertexSet) (y : StepSeed) :
    let c := choiceFromCoords θ s inV outV (y 0)
    (applyStep s c).vertexCount = s.vertexCount + scenInc θ y ∧
      stepEdgeTarget s c = if (y 0).1 < θ.alpha + θ.beta then inV.1 else s.vertexCount + 1 := by
  have hαβ : θ.alpha ≤ θ.alpha + θ.beta := le_add_of_nonneg_right θ.beta_nonneg
  by_cases h1 : (y 0).1 < θ.alpha <;> by_cases h2 : (y 0).1 < θ.alpha + θ.beta <;>
    simp [choiceFromCoords_def, scenInc, stepEdgeTarget, h1, h2]; linarith

private theorem edges_getElem_applyStep (s : HRNState) (c : StepChoice s)
    (idx : ℕ) (hidx : idx < s.edges.length) :
    (applyStep s c).edges[idx]'(by rw [edges_length_applyStep]; omega) = s.edges[idx]'hidx := by
  cases c <;> simp [List.getElem_append_left hidx]

private theorem edges_getElem_applyStep_last (s : HRNState) (c : StepChoice s) :
    ((applyStep s c).edges[s.edges.length]'(by rw [edges_length_applyStep]; omega)).2 =
      stepEdgeTarget s c := by
  cases c <;> simp [stepEdgeTarget]

private theorem inDegree_applyStep (s : HRNState) (c : StepChoice s) (k : ℕ) :
    (applyStep s c).inDegree k = s.inDegree k + if stepEdgeTarget s c = k then 1 else 0 := by
  cases c <;> simp [HRNState.inDegree_def, stepEdgeTarget, List.filter_append,
    List.filter_singleton, add_comm] <;> split_ifs with h <;> simp [h]

private def PairInv (τ : ℕ → ℕ) (p : HRNState × HRNState) (A₁ A₂ : Finset ℕ) : Prop :=
  p.1.vertexCount ≤ p.2.vertexCount ∧ p.2.vertexCount ≤ p.1.vertexCount + 1 ∧
  ∃ (hel : p.1.edges.length = p.2.edges.length), A₁ ⊆ p.1.vertexSet ∧ A₂ ⊆ p.2.vertexSet ∧
  (∀ i ∈ p.1.vertexSet, τ i ∈ p.2.vertexSet) ∧
  (∀ j ∈ p.2.vertexSet, j ∉ A₂ → ∃ i ∈ p.1.vertexSet, τ i = j) ∧
  (∀ idx : Fin p.1.edges.length,
    (p.2.edges[idx.1]'(hel ▸ idx.2)).2 = τ p.1.edges[idx.1].2 ∨
      (p.1.edges[idx.1].2 ∈ A₁ ∧ (p.2.edges[idx.1]'(hel ▸ idx.2)).2 ∈ A₂)) ∧
  (∀ i ∈ p.1.vertexSet, i ∉ A₁ → τ i ∉ A₂ → p.1.inDegree i = p.2.inDegree (τ i))

private theorem pairInv_of_applyStep_eq (s : HRNState) (c₁ c₂ : StepChoice s)
    (hvc : (applyStep s c₁).vertexCount = (applyStep s c₂).vertexCount) :
    PairInv id (applyStep s c₁, applyStep s c₂) {stepEdgeTarget s c₁} {stepEdgeTarget s c₂} ∧
      ({stepEdgeTarget s c₁} : Finset ℕ).card + ({stepEdgeTarget s c₂} : Finset ℕ).card ≤ 3 := by
  have hvs : (applyStep s c₁).vertexSet = (applyStep s c₂).vertexSet := by
    ext i; simp only [HRNState.mem_vertexSet_iff, hvc]
  refine ⟨⟨by dsimp only; omega, by dsimp only; omega,
    ⟨by rw [edges_length_applyStep, edges_length_applyStep],
      Finset.singleton_subset_iff.mpr (stepEdgeTarget_mem_vertexSet s c₁),
      Finset.singleton_subset_iff.mpr (stepEdgeTarget_mem_vertexSet s c₂),
      fun i hi => hvs ▸ hi, fun j hj _ => ⟨j, hvs ▸ hj, rfl⟩, fun ⟨idx, hidx⟩ => ?_,
      fun i _ hi1 hi2 => ?_⟩⟩, by simp⟩
  · have hlen : idx < s.edges.length + 1 := by simpa [edges_length_applyStep] using hidx
    by_cases hlt : idx < s.edges.length
    · left; simp [edges_getElem_applyStep s c₁ idx hlt, edges_getElem_applyStep s c₂ idx hlt]
    · right; have heq : idx = s.edges.length := by omega
      subst heq; simp [edges_getElem_applyStep_last]
  · rw [inDegree_applyStep, inDegree_applyStep,
      ite_eq_right (fun h => hi1 (Finset.mem_singleton.mpr h.symm)),
      ite_eq_right (fun h => hi2 (Finset.mem_singleton.mpr h.symm))]
    simp

private theorem pairInv_of_applyStep_succ (s : HRNState) (c₁ c₂ : StepChoice s)
    (hvc : (applyStep s c₂).vertexCount = (applyStep s c₁).vertexCount + 1) :
    let V₀ := (applyStep s c₁).vertexCount
    PairInv (shiftIdx V₀) (applyStep s c₁, applyStep s c₂)
        {stepEdgeTarget s c₁} (insert (V₀ + 1) {stepEdgeTarget s c₂}) ∧
      ({stepEdgeTarget s c₁} : Finset ℕ).card +
        (insert (V₀ + 1) {stepEdgeTarget s c₂} : Finset ℕ).card ≤ 3 := by
  have hc1_vc : (applyStep s c₁).vertexCount = s.vertexCount := by
    cases c₁ <;> cases c₂ <;> simp at hvc ⊢ <;> omega
  let V₀ := (applyStep s c₁).vertexCount
  have hsh_id : ∀ i ∈ (applyStep s c₁).vertexSet, shiftIdx V₀ i = i := fun i hi => by
    rw [shiftIdx_def]
    exact ite_eq_left (by have := ((applyStep s c₁).mem_vertexSet_iff _).mp hi; omega)
  refine ⟨⟨by dsimp only; omega, by dsimp only; omega,
    ⟨by rw [edges_length_applyStep, edges_length_applyStep],
      Finset.singleton_subset_iff.mpr (stepEdgeTarget_mem_vertexSet s c₁),
      fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ((applyStep s c₂).mem_vertexSet_iff _).mpr (by omega)
        · rw [Finset.mem_singleton] at hx'; subst hx'; exact stepEdgeTarget_mem_vertexSet s c₂,
      fun i hi => by
        rw [hsh_id i hi]
        exact ((applyStep s c₂).mem_vertexSet_iff _).mpr
          ⟨((applyStep s c₁).mem_vertexSet_iff _ |>.mp hi).1,
            by have := ((applyStep s c₁).mem_vertexSet_iff _ |>.mp hi).2; omega⟩,
      fun j hj hj2 => by
        have hj_b := ((applyStep s c₂).mem_vertexSet_iff _).mp hj
        have hj_ne : j ≠ V₀ + 1 := fun h => hj2 (h ▸ Finset.mem_insert_self _ _)
        have hi : j ∈ (applyStep s c₁).vertexSet :=
          ((applyStep s c₁).mem_vertexSet_iff _).mpr ⟨hj_b.1, by omega⟩
        exact ⟨j, hi, hsh_id j hi⟩, fun ⟨idx, hidx⟩ => ?_, fun i hi hi1 hi2 => ?_⟩⟩, ?_⟩
  · have hlen : idx < s.edges.length + 1 := by simpa [edges_length_applyStep] using hidx
    by_cases hlt : idx < s.edges.length
    · left
      rw [edges_getElem_applyStep s c₁ idx hlt, edges_getElem_applyStep s c₂ idx hlt]
      have ht_mem := Finset.mem_Icc.mp (s.edges_mem _ (List.getElem_mem hlt)).2
      rw [shiftIdx_def, ite_eq_left (by omega)]
    · right; have heq : idx = s.edges.length := by omega
      subst heq; simp [edges_getElem_applyStep_last]
  · rw [hsh_id i hi] at hi2 ⊢
    rw [inDegree_applyStep, inDegree_applyStep,
      ite_eq_right (fun h => hi1 (Finset.mem_singleton.mpr h.symm)),
      ite_eq_right (fun h => hi2 (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h.symm)))]
  · have h2 :
        (insert ((applyStep s c₁).vertexCount + 1) {stepEdgeTarget s c₂} : Finset ℕ).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    simp only [Finset.card_singleton]; omega

private theorem pairInv_step (θ : HRNParams) (V₀ : ℕ) {τ : ℕ → ℕ}
    (hτ_inj : Function.Injective τ) {p : HRNState × HRNState} {A₁ A₂ : Finset ℕ}
    (hτ_succ : τ (p.1.vertexCount + 1) = p.2.vertexCount + 1)
    (h : PairInv τ p A₁ A₂) (y : StepSeed)
    (h_atom : (y 1).1 < (p.1.vertexCount : ℝ) / ((p.1.vertexCount : ℝ) + 1) →
      (decodeInAtom p.2 (coupledInAtom θ V₀ p.1 p.2 (y 1)).2).1 =
        τ (decodeInAtom p.1 (coupledInAtom θ V₀ p.1 p.2 (y 1)).1).1 ∨
      ((decodeInAtom p.1 (coupledInAtom θ V₀ p.1 p.2 (y 1)).1).1 ∈ A₁ ∧
        (decodeInAtom p.2 (coupledInAtom θ V₀ p.1 p.2 (y 1)).2).1 ∈ A₂)) :
    ∃ A₁' A₂' : Finset ℕ,
      PairInv τ (pairStepSampler θ V₀ p y) A₁' A₂' ∧
        A₁'.card + A₂'.card ≤ A₁.card + A₂.card +
          (if (p.1.vertexCount : ℝ) / ((p.1.vertexCount : ℝ) + 1) ≤ (y 1).1 then 2 else 0) := by
  rcases h with ⟨hvc1, hvc2, hel, hA₁, hA₂, hτ_mem, hτ_surj, hedges, hdeg⟩
  rw [pairStepSampler_def]; dsimp only
  let atoms := coupledInAtom θ V₀ p.1 p.2 (y 1)
  let in₁ := decodeInAtom p.1 atoms.1; let in₂ := decodeInAtom p.2 atoms.2
  let c₁ := choiceFromCoords θ p.1 in₁ (outSampler θ p.1 (y 2)) (y 0)
  let c₂ := choiceFromCoords θ p.2 in₂ (outSampler θ p.2 (y 2)) (y 0)
  have hp1 := choiceFromCoords_props θ p.1 in₁ (outSampler θ p.1 (y 2)) y
  have hp2 := choiceFromCoords_props θ p.2 in₂ (outSampler θ p.2 (y 2)) y
  have hv_sub1 : p.1.vertexSet ⊆ (applyStep p.1 c₁).vertexSet := fun x hx =>
    ((applyStep p.1 c₁).mem_vertexSet_iff _).mpr
      ⟨((p.1.mem_vertexSet_iff _).mp hx).1,
        by rw [hp1.1]; exact ((p.1.mem_vertexSet_iff _).mp hx).2.trans (Nat.le_add_right _ _)⟩
  have hv_sub2 : p.2.vertexSet ⊆ (applyStep p.2 c₂).vertexSet := fun x hx =>
    ((applyStep p.2 c₂).mem_vertexSet_iff _).mpr
      ⟨((p.2.mem_vertexSet_iff _).mp hx).1,
        by rw [hp2.1]; exact ((p.2.mem_vertexSet_iff _).mp hx).2.trans (Nat.le_add_right _ _)⟩
  have hmk : ∀ (B₁ B₂ : Finset ℕ), A₁ ⊆ B₁ → A₂ ⊆ B₂ →
      B₁ ⊆ (applyStep p.1 c₁).vertexSet → B₂ ⊆ (applyStep p.2 c₂).vertexSet →
      (stepEdgeTarget p.2 c₂ = τ (stepEdgeTarget p.1 c₁) ∨
        (stepEdgeTarget p.1 c₁ ∈ B₁ ∧ stepEdgeTarget p.2 c₂ ∈ B₂)) →
      PairInv τ (applyStep p.1 c₁, applyStep p.2 c₂) B₁ B₂ := by
    intro B₁ B₂ hAB₁ hAB₂ hB₁v hB₂v ht_new
    have hi_split : ∀ i ∈ (applyStep p.1 c₁).vertexSet, i ∈ p.1.vertexSet ∨
        (scenInc θ y = 1 ∧ i = p.1.vertexCount + 1) := fun i hi => by
      have hi_b := ((applyStep p.1 c₁).mem_vertexSet_iff _).mp hi; rw [hp1.1] at hi_b
      by_cases hle : i ≤ p.1.vertexCount
      · exact Or.inl ((p.1.mem_vertexSet_iff _).mpr ⟨hi_b.1, hle⟩)
      · right; unfold scenInc at hi_b ⊢; split_ifs at hi_b ⊢ <;> omega
    refine ⟨by rw [hp1.1, hp2.1]; omega, by rw [hp1.1, hp2.1]; omega,
      ⟨by rw [edges_length_applyStep, edges_length_applyStep, hel], hB₁v, hB₂v, ?_, ?_, ?_, ?_⟩⟩
    · intro i hi; rcases hi_split i hi with hi_old | ⟨hinc, rfl⟩
      · exact hv_sub2 (hτ_mem i hi_old)
      · rw [hτ_succ]
        exact ((applyStep p.2 c₂).mem_vertexSet_iff _).mpr (by rw [hp2.1, hinc]; omega)
    · intro j hj hj2
      have hj_b := ((applyStep p.2 c₂).mem_vertexSet_iff _).mp hj; rw [hp2.1] at hj_b
      by_cases hle : j ≤ p.2.vertexCount
      · rcases hτ_surj j ((p.2.mem_vertexSet_iff _).mpr ⟨hj_b.1, hle⟩)
            (fun hm => hj2 (hAB₂ hm)) with ⟨i, hi, heq⟩
        exact ⟨i, hv_sub1 hi, heq⟩
      · have hinc : scenInc θ y = 1 := by unfold scenInc at hj_b ⊢; split_ifs at hj_b ⊢ <;> omega
        exact ⟨p.1.vertexCount + 1,
          ((applyStep p.1 c₁).mem_vertexSet_iff _).mpr (by rw [hp1.1, hinc]; omega),
          (by omega : j = p.2.vertexCount + 1) ▸ hτ_succ⟩
    · intro ⟨idx, hidx⟩
      have hlen : idx < p.1.edges.length + 1 := by simpa [edges_length_applyStep] using hidx
      by_cases hlt : idx < p.1.edges.length
      · rw [edges_getElem_applyStep p.1 c₁ idx hlt,
          edges_getElem_applyStep p.2 c₂ idx (hel ▸ hlt)]
        rcases hedges ⟨idx, hlt⟩ with heq | ⟨hm1, hm2⟩
        · exact Or.inl heq
        · exact Or.inr ⟨hAB₁ hm1, hAB₂ hm2⟩
      · have heq : idx = p.1.edges.length := by omega
        subst heq
        have h1 := edges_getElem_applyStep_last p.1 c₁
        have h2 := edges_getElem_applyStep_last p.2 c₂
        dsimp only; simp only [hel] at h1 ⊢; rw [h1, h2]; exact ht_new
    · intro i hi hi1 hi2; rw [inDegree_applyStep, inDegree_applyStep]
      have hiff : (stepEdgeTarget p.1 c₁ = i) ↔ (stepEdgeTarget p.2 c₂ = τ i) := by
        rcases ht_new with heq | ⟨hm1, hm2⟩
        · rw [heq]; exact ⟨fun h => by rw [h], fun h => hτ_inj h⟩
        · exact ⟨fun h => absurd (h ▸ hm1) hi1, fun h => absurd (h ▸ hm2) hi2⟩
      rcases hi_split i hi with hi_old | ⟨_, rfl⟩
      · rw [hdeg i hi_old (fun h => hi1 (hAB₁ h)) (fun h => hi2 (hAB₂ h)),
          show (if stepEdgeTarget p.1 c₁ = i then 1 else 0) =
            if stepEdgeTarget p.2 c₂ = τ i then 1 else 0 from by split_ifs <;> tauto]
      · have hd1 : p.1.inDegree (p.1.vertexCount + 1) = 0 :=
          p.1.inDegree_eq_zero_of_not_mem
            (fun hm => by have := ((p.1.mem_vertexSet_iff _).mp hm).2; omega)
        have hd2 : p.2.inDegree (τ (p.1.vertexCount + 1)) = 0 :=
          p.2.inDegree_eq_zero_of_not_mem (fun hm => by
            rw [hτ_succ] at hm; have := ((p.2.mem_vertexSet_iff _).mp hm).2; omega)
        rw [hd1, hd2, show (if stepEdgeTarget p.1 c₁ = p.1.vertexCount + 1 then 1 else 0) =
          if stepEdgeTarget p.2 c₂ = τ (p.1.vertexCount + 1) then 1 else 0 from by
            split_ifs <;> tauto]
  by_cases hgood : (y 1).1 < (p.1.vertexCount : ℝ) / ((p.1.vertexCount : ℝ) + 1)
  · have ht_new : stepEdgeTarget p.2 c₂ = τ (stepEdgeTarget p.1 c₁) ∨
        (stepEdgeTarget p.1 c₁ ∈ A₁ ∧ stepEdgeTarget p.2 c₂ ∈ A₂) := by
      rw [hp1.2, hp2.2]; split_ifs with hlt
      · exact h_atom hgood
      · left; exact hτ_succ.symm
    exact ⟨A₁, A₂, hmk A₁ A₂ (Finset.Subset.refl _) (Finset.Subset.refl _)
      (hA₁.trans hv_sub1) (hA₂.trans hv_sub2) ht_new,
      by rw [ite_eq_right (fun h => absurd h (not_le.mpr hgood)), add_zero]⟩
  · have hbad : (p.1.vertexCount : ℝ) / ((p.1.vertexCount : ℝ) + 1) ≤ (y 1).1 := not_lt.mp hgood
    rw [ite_eq_left hbad]
    by_cases hlt : (y 0).1 < θ.alpha + θ.beta
    · refine ⟨insert in₁.1 A₁, insert in₂.1 A₂,
        hmk _ _ (Finset.subset_insert _ _) (Finset.subset_insert _ _)
          (Finset.insert_subset (hv_sub1 in₁.2) (hA₁.trans hv_sub1))
          (Finset.insert_subset (hv_sub2 in₂.2) (hA₂.trans hv_sub2))
          (Or.inr ⟨by rw [hp1.2, ite_eq_left hlt]; exact Finset.mem_insert_self _ _,
            by rw [hp2.2, ite_eq_left hlt]; exact Finset.mem_insert_self _ _⟩), ?_⟩
      have c1 := Finset.card_insert_le in₁.1 A₁; have c2 := Finset.card_insert_le in₂.1 A₂; omega
    · refine ⟨A₁, A₂, hmk A₁ A₂ (Finset.Subset.refl _) (Finset.Subset.refl _)
        (hA₁.trans hv_sub1) (hA₂.trans hv_sub2)
        (Or.inl (by
          rw [hp1.2, hp2.2, ite_eq_right (fun h => absurd h hlt),
            ite_eq_right (fun h => absurd h hlt)]; exact hτ_succ.symm)), by omega⟩

private theorem pairInv_inDegCount_diff {τ : ℕ → ℕ} (hτ_inj : Function.Injective τ)
    {p : HRNState × HRNState} {A₁ A₂ : Finset ℕ} (h : PairInv τ p A₁ A₂) (m : ℕ) :
    |(p.1.inDegCount m : ℝ) - (p.2.inDegCount m : ℝ)| ≤ (A₁.card : ℝ) + (A₂.card : ℝ) := by
  rcases h with ⟨_, _, _, _, _, hτ_mem, hτ_surj, _, hdeg⟩
  let B₁ := A₁ ∪ p.1.vertexSet.filter (fun i => τ i ∈ A₂)
  let B₂ := A₂ ∪ A₁.image τ
  let S₁ := p.1.vertexSet.filter (fun i => p.1.inDegree i = m)
  let S₂ := p.2.vertexSet.filter (fun i => p.2.inDegree i = m)
  have himg : (S₁ \ B₁).image τ = S₂ \ B₂ := by
    ext j; simp only [Finset.mem_image, Finset.mem_sdiff, S₁, S₂, B₁, B₂, Finset.mem_filter,
      Finset.mem_union, not_or]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, ⟨⟨hi, hd⟩, hi1, hi2⟩, rfl⟩
      exact ⟨⟨hτ_mem i hi, (hdeg i hi hi1 (fun hm => hi2 ⟨hi, hm⟩)).symm.trans hd⟩,
        fun hm => hi2 ⟨hi, hm⟩, fun ⟨i', hi', heq⟩ => hi1 (hτ_inj heq ▸ hi')⟩
    · rintro ⟨⟨hj, hd⟩, hj2, hj1⟩; rcases hτ_surj j hj hj2 with ⟨i, hi, rfl⟩
      have hi1 : i ∉ A₁ := fun hm => hj1 ⟨i, hm, rfl⟩
      exact ⟨i, ⟨⟨hi, (hdeg i hi hi1 hj2).trans hd⟩, hi1, fun ⟨_, hm⟩ => hj2 hm⟩, rfl⟩
  have hcard_eq : (S₁ \ B₁).card = (S₂ \ B₂).card := by
    rw [← himg, Finset.card_image_of_injective _ hτ_inj]
  have hB₁_card : B₁.card ≤ A₁.card + A₂.card := by
    have hfilt : (p.1.vertexSet.filter (fun i => τ i ∈ A₂)).card ≤ A₂.card := by
      rw [← Finset.card_image_of_injective _ hτ_inj]
      exact Finset.card_le_card (fun j hj => by
        rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2)
    exact (Finset.card_union_le _ _).trans (by omega)
  have hB₂_card : B₂.card ≤ A₁.card + A₂.card := by
    have himg_le : (A₁.image τ).card ≤ A₁.card := Finset.card_image_le
    exact (Finset.card_union_le _ _).trans (by omega)
  have h1 : S₁.card ≤ S₂.card + (A₁.card + A₂.card) := by
    have := Finset.card_le_card_sdiff_add_card (s := S₁) (t := B₁); rw [hcard_eq] at this
    have := Finset.card_le_card (Finset.sdiff_subset (s := S₂) (t := B₂)); omega
  have h2 : S₂.card ≤ S₁.card + (A₁.card + A₂.card) := by
    have := Finset.card_le_card_sdiff_add_card (s := S₂) (t := B₂); rw [← hcard_eq] at this
    have := Finset.card_le_card (Finset.sdiff_subset (s := S₁) (t := B₁)); omega
  rw [p.1.inDegCount_def, p.2.inDegCount_def, abs_sub_le_iff]
  have h1r : (S₁.card : ℝ) ≤ (S₂.card : ℝ) + ((A₁.card : ℝ) + (A₂.card : ℝ)) := by exact_mod_cast h1
  have h2r : (S₂.card : ℝ) ≤ (S₁.card : ℝ) + ((A₁.card : ℝ) + (A₂.card : ℝ)) := by exact_mod_cast h2
  constructor <;> linarith

private abbrev Ω_k (k : ℕ) : Type := Fin k × Fin 3 → U01

private def P_k (k : ℕ) : Measure (Ω_k k) := Measure.pi (fun _ => uniform01)

private instance instIsProbabilityMeasurePk (k : ℕ) : IsProbabilityMeasure (P_k k) :=
  Measure.pi.instIsProbabilityMeasure _

private def runPair (θ : HRNParams) (V₀ : ℕ) (p₀ : HRNState × HRNState) :
    (k : ℕ) → Ω_k k → HRNState × HRNState
  | 0, _ => p₀
  | k + 1, u =>
    pairStepSampler θ V₀ (runPair θ V₀ p₀ k (fun q => u (q.1.castSucc, q.2)))
      (fun c => u (Fin.last k, c))

private def minVC (θ : HRNParams) (V₀ : ℕ) (k : ℕ) (r : ℕ) (u : Ω_k k) : ℕ :=
  V₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < r), scenInc θ (fun c => u (j, c))

private def badInd (θ : HRNParams) (V₀ : ℕ) {k : ℕ} (r : Fin k) (u : Ω_k k) : ℝ :=
  if (minVC θ V₀ k r.1 u : ℝ) / ((minVC θ V₀ k r.1 u : ℝ) + 1) ≤ (u (r, 1)).1 then 1 else 0

private theorem runPair_vertexCount_eq (θ : HRNParams) (V₀ : ℕ) (p₀ : HRNState × HRNState) :
    ∀ (k : ℕ) (u : Ω_k k),
      (runPair θ V₀ p₀ k u).1.vertexCount =
        p₀.1.vertexCount + ∑ j : Fin k, scenInc θ (fun c => u (j, c)) ∧
      (runPair θ V₀ p₀ k u).2.vertexCount =
        p₀.2.vertexCount + ∑ j : Fin k, scenInc θ (fun c => u (j, c))
  | 0, _ => by simp [runPair]
  | k + 1, u => by
    let u₀ : Ω_k k := fun q => u (q.1.castSucc, q.2); let y : StepSeed := fun c => u (Fin.last k, c)
    rcases runPair_vertexCount_eq θ V₀ p₀ k u₀ with ⟨ih1, ih2⟩; let p := runPair θ V₀ p₀ k u₀
    have hp1 := choiceFromCoords_props θ p.1
      (decodeInAtom p.1 (coupledInAtom θ V₀ p.1 p.2 (y 1)).1) (outSampler θ p.1 (y 2)) y
    have hp2 := choiceFromCoords_props θ p.2
      (decodeInAtom p.2 (coupledInAtom θ V₀ p.1 p.2 (y 1)).2) (outSampler θ p.2 (y 2)) y
    dsimp only [p, y, u₀] at hp1 hp2 ih1 ih2
    change (applyStep _ _).vertexCount = _ ∧ (applyStep _ _).vertexCount = _
    rw [hp1.1, hp2.1, ih1, ih2, Fin.sum_univ_castSucc]; constructor <;> omega

private theorem min_runPair_vertexCount (θ : HRNParams) {V₀ : ℕ} {p₀ : HRNState × HRNState}
    (hV₀ : min p₀.1.vertexCount p₀.2.vertexCount = V₀) (k : ℕ) (u : Ω_k k) :
    min (runPair θ V₀ p₀ k u).1.vertexCount (runPair θ V₀ p₀ k u).2.vertexCount =
      minVC θ V₀ k k u := by
  rcases runPair_vertexCount_eq θ V₀ p₀ k u with ⟨h1, h2⟩; rw [h1, h2]
  have hmin : ∀ a b c : ℕ, min (a + c) (b + c) = min a b + c := fun a b c => by omega
  rw [hmin, hV₀]; unfold minVC; congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext j; simp

private theorem minVC_castSucc (θ : HRNParams) (V₀ j : ℕ) (w : Ω_k (j + 1)) :
    minVC θ V₀ (j + 1) (Fin.last j).1 w =
      minVC θ V₀ j j (fun q => w (q.1.castSucc, q.2)) := by
  unfold minVC
  refine congrArg (V₀ + ·) (Finset.sum_bij'
    (fun (b : Fin (j + 1))
        (hb : b ∈ Finset.univ.filter (fun b : Fin (j + 1) => b.1 < (Fin.last j).1)) =>
      (⟨b.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last] at hb
        exact hb⟩ : Fin j))
    (fun (i : Fin j) _ => i.castSucc)
    (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.isLt _⟩)
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simp only [Fin.val_castSucc, Fin.val_last]; exact i.2⟩)
    (fun _ _ => Fin.ext rfl)
    (fun _ _ => Fin.ext rfl)
    (fun _ _ => rfl))

private theorem runPair_inv_bound (θ : HRNParams) (V₀ : ℕ) (q₀ : HRNState × HRNState)
    (τ : ℕ → ℕ) (hτ_inj : Function.Injective τ) (A₁₀ A₂₀ : Finset ℕ)
    (h0 : PairInv τ q₀ A₁₀ A₂₀) (hc0 : A₁₀.card + A₂₀.card ≤ 3)
    (hmin0 : min q₀.1.vertexCount q₀.2.vertexCount = V₀)
    (hτ_step : ∀ (q : HRNState × HRNState) (A₁ A₂ : Finset ℕ), PairInv τ q A₁ A₂ →
      V₀ ≤ q.1.vertexCount →
      (∃ S, q.1.vertexCount = q₀.1.vertexCount + S ∧ q.2.vertexCount = q₀.2.vertexCount + S) →
      τ (q.1.vertexCount + 1) = q.2.vertexCount + 1 ∧
      ∀ v : U01, v.1 < (q.1.vertexCount : ℝ) / ((q.1.vertexCount : ℝ) + 1) →
        (decodeInAtom q.2 (coupledInAtom θ V₀ q.1 q.2 v).2).1 =
          τ (decodeInAtom q.1 (coupledInAtom θ V₀ q.1 q.2 v).1).1 ∨
        ((decodeInAtom q.1 (coupledInAtom θ V₀ q.1 q.2 v).1).1 ∈ A₁ ∧
          (decodeInAtom q.2 (coupledInAtom θ V₀ q.1 q.2 v).2).1 ∈ A₂)) :
    ∀ (j : ℕ) (w : Ω_k j),
      ∃ A₁ A₂ : Finset ℕ, PairInv τ (runPair θ V₀ q₀ j w) A₁ A₂ ∧
        (A₁.card : ℝ) + (A₂.card : ℝ) ≤ 3 + 2 * ∑ r : Fin j, badInd θ V₀ r w
  | 0, _ => ⟨A₁₀, A₂₀, h0, by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
      exact_mod_cast hc0⟩
  | j + 1, w => by
    let w₀ : Ω_k j := fun q => w (q.1.castSucc, q.2)
    rcases runPair_inv_bound θ V₀ q₀ τ hτ_inj A₁₀ A₂₀ h0 hc0 hmin0 hτ_step j w₀ with
      ⟨A₁, A₂, hB, hcard⟩
    let q := runPair θ V₀ q₀ j w₀
    have hmin_q : min q.1.vertexCount q.2.vertexCount = q.1.vertexCount := Nat.min_eq_left hB.1
    have hvc_eq : q.1.vertexCount = minVC θ V₀ j j w₀ := by
      have hm := min_runPair_vertexCount θ hmin0 j w₀; rw [hmin_q] at hm; exact hm
    have hV₀_q : V₀ ≤ q.1.vertexCount := by rw [hvc_eq]; unfold minVC; omega
    have hq_diff :
        ∃ S, q.1.vertexCount = q₀.1.vertexCount + S ∧ q.2.vertexCount = q₀.2.vertexCount + S :=
      ⟨∑ i : Fin j, scenInc θ (fun c => w₀ (i, c)), runPair_vertexCount_eq θ V₀ q₀ j w₀⟩
    rcases hτ_step q A₁ A₂ hB hV₀_q hq_diff with ⟨hτ_s, h_at⟩
    rcases pairInv_step θ V₀ hτ_inj hτ_s hB (fun c => w (Fin.last j, c))
        (h_at (w (Fin.last j, 1))) with ⟨A₁', A₂', hB', hstep⟩
    have hsum_bad : ∑ r : Fin j, badInd θ V₀ r w₀ = ∑ r : Fin j, badInd θ V₀ r.castSucc w := by
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold badInd minVC
      have hvc_r :
          (∑ i ∈ Finset.univ.filter (fun i : Fin j => i.1 < r.1),
            scenInc θ (fun c => w₀ (i, c))) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (j + 1) => i.1 < r.castSucc.1),
            scenInc θ (fun c => w (i, c)) := by
        refine Finset.sum_bij'
          (fun (i : Fin j) _ => i.castSucc)
          (fun (b : Fin (j + 1))
              (hb : b ∈ Finset.univ.filter (fun b : Fin (j + 1) => b.1 < r.castSucc.1)) =>
            (⟨b.1, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hb
              exact lt_trans hb r.2⟩ : Fin j))
          (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hi ⊢
            exact hi)
          (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hb
            exact hb⟩)
          (fun _ _ => Fin.ext rfl)
          (fun _ _ => Fin.ext rfl)
          (fun _ _ => rfl)
      simp only [w₀, Fin.val_castSucc, hvc_r]
    rw [hsum_bad] at hcard
    refine ⟨A₁', A₂', hB', ?_⟩; rw [Fin.sum_univ_castSucc]
    have hbad_eq : (if (q.1.vertexCount : ℝ) / ((q.1.vertexCount : ℝ) + 1) ≤
        (w (Fin.last j, 1)).1 then (2 : ℝ) else 0) = 2 * badInd θ V₀ (Fin.last j) w := by
      unfold badInd; rw [minVC_castSucc, ← hvc_eq]; split_ifs <;> norm_num
    have hstep_r : (A₁'.card : ℝ) + (A₂'.card : ℝ) ≤ (A₁.card : ℝ) + (A₂.card : ℝ) +
        (if (q.1.vertexCount : ℝ) / ((q.1.vertexCount : ℝ) + 1) ≤ (w (Fin.last j, 1)).1
          then (2 : ℝ) else 0) := by
      split_ifs at hstep ⊢ <;> exact_mod_cast hstep
    linarith

private theorem runPair_shift_step (θ : HRNParams) {V₀ : ℕ} (hV₀1 : 1 ≤ V₀)
    {q : HRNState × HRNState} {A₁ A₂ : Finset ℕ}
    (hB : PairInv (shiftIdx V₀) q A₁ A₂) (hvc : q.2.vertexCount = q.1.vertexCount + 1)
    (hV₀ : V₀ ≤ q.1.vertexCount) :
    shiftIdx V₀ (q.1.vertexCount + 1) = q.2.vertexCount + 1 ∧
      ∀ v : U01, v.1 < (q.1.vertexCount : ℝ) / ((q.1.vertexCount : ℝ) + 1) →
        (decodeInAtom q.2 (coupledInAtom θ V₀ q.1 q.2 v).2).1 =
          shiftIdx V₀ (decodeInAtom q.1 (coupledInAtom θ V₀ q.1 q.2 v).1).1 ∨
        ((decodeInAtom q.1 (coupledInAtom θ V₀ q.1 q.2 v).1).1 ∈ A₁ ∧
          (decodeInAtom q.2 (coupledInAtom θ V₀ q.1 q.2 v).2).1 ∈ A₂) := by
  rcases hB with ⟨_, _, hel_q, _, _, _, _, hedges_q, _⟩
  refine ⟨by rw [shiftIdx_def, ite_eq_right (by omega), hvc], fun v hv => ?_⟩
  have hat := coupledInAtom_eq_of_shift θ hV₀1 hV₀ hvc hel_q hv
  change (decodeInAtom q.2 (coupledInAtom θ V₀ q.1 q.2 v).2).1 =
    shiftIdx V₀ (decodeInAtom q.1 (coupledInAtom θ V₀ q.1 q.2 v).1).1 ∨ _
  rw [hat]; cases h1 : (coupledInAtom θ V₀ q.1 q.2 v).1 with
  | inl idx => simpa using hedges_q idx
  | inr _ => exact Or.inl rfl

private theorem runPair_swap (θ : HRNParams) {V₀ : ℕ} (hV₀1 : 1 ≤ V₀)
    {q₀ : HRNState × HRNState} (hV₀ : V₀ ≤ q₀.2.vertexCount)
    (hvc : q₀.1.vertexCount = q₀.2.vertexCount + 1) (hel : q₀.1.edges.length = q₀.2.edges.length) :
    ∀ (j : ℕ) (w : Ω_k j), runPair θ V₀ q₀.swap j w = (runPair θ V₀ q₀ j w).swap
  | 0, _ => rfl
  | j + 1, w => by
    let w₀ : Ω_k j := fun q => w (q.1.castSucc, q.2); let y : StepSeed := fun c => w (Fin.last j, c)
    have ih := runPair_swap θ hV₀1 hV₀ hvc hel j w₀; let q := runPair θ V₀ q₀ j w₀
    rcases runPair_vertexCount_eq θ V₀ q₀ j w₀ with ⟨hv1, hv2⟩
    have hq_vc : q.1.vertexCount = q.2.vertexCount + 1 := by dsimp only [q]; omega
    have hq_V₀ : V₀ ≤ q.2.vertexCount := by dsimp only [q]; omega
    have hq_el : q.1.edges.length = q.2.edges.length := by
      have hel_ind : ∀ (i : ℕ) (u : Ω_k i),
          (runPair θ V₀ q₀ i u).1.edges.length = (runPair θ V₀ q₀ i u).2.edges.length := by
        intro i; induction i with
        | zero => intro _; exact hel
        | succ i ihi =>
          intro u; dsimp only [runPair]; rw [pairStepSampler_def]
          rw [edges_length_applyStep, edges_length_applyStep, ihi _]
      exact hel_ind j w₀
    have hat : coupledInAtom θ V₀ q.2 q.1 (y 1) = (coupledInAtom θ V₀ q.1 q.2 (y 1)).swap := by
      rw [coupledInAtom_swap θ hV₀1 hq_V₀ hq_vc hq_el (y 1), Prod.swap_swap]
    change pairStepSampler θ V₀ (runPair θ V₀ q₀.swap j w₀) y = (pairStepSampler θ V₀ q y).swap
    rw [ih, pairStepSampler_def, pairStepSampler_def]; dsimp only [Prod.swap]; rw [hat]; rfl

private theorem runPair_inDegCount_diff_le (θ : HRNParams) (s : HRNState)
    (c₁ c₂ : StepChoice s) (m k : ℕ) (u : Ω_k k) :
    let p₀ := (applyStep s c₁, applyStep s c₂)
    let V₀ := min p₀.1.vertexCount p₀.2.vertexCount
    |((runPair θ V₀ p₀ k u).1.inDegCount m : ℝ) - ((runPair θ V₀ p₀ k u).2.inDegCount m : ℝ)| ≤
      3 + 2 * ∑ r : Fin k, badInd θ V₀ r u := by
  dsimp only; let p₀ := (applyStep s c₁, applyStep s c₂)
  let V₀ := min p₀.1.vertexCount p₀.2.vertexCount
  have hV₀1 : 1 ≤ V₀ := by
    have : s.vertexCount ≤ p₀.1.vertexCount := by cases c₁ <;> simp [p₀]
    have : s.vertexCount ≤ p₀.2.vertexCount := by cases c₂ <;> simp [p₀]
    have := s.vertexCount_pos; omega
  have hvc_cases : p₀.1.vertexCount = p₀.2.vertexCount ∨
      p₀.2.vertexCount = p₀.1.vertexCount + 1 ∨ p₀.1.vertexCount = p₀.2.vertexCount + 1 := by
    cases c₁ <;> cases c₂ <;> simp [p₀]
  rcases hvc_cases with h_eq | h_lt | h_gt
  · rcases pairInv_of_applyStep_eq s c₁ c₂ h_eq with ⟨h0, hc0⟩
    rcases runPair_inv_bound θ V₀ p₀ id Function.injective_id _ _ h0 hc0 rfl
      (fun q A₁ A₂ hB _ ⟨S, hS1, hS2⟩ => by
        rcases hB with ⟨_, _, hel_q, _, _, _, _, hedges_q, _⟩
        refine ⟨by dsimp only [id]; omega, fun v _ => ?_⟩
        have hat := coupledInAtom_eq_of_eq θ V₀ (by omega) hel_q v
        change (decodeInAtom q.2 (coupledInAtom θ V₀ q.1 q.2 v).2).1 =
          (decodeInAtom q.1 (coupledInAtom θ V₀ q.1 q.2 v).1).1 ∨ _
        rw [hat]; cases h1 : (coupledInAtom θ V₀ q.1 q.2 v).1 with
        | inl idx => simpa using hedges_q idx
        | inr _ => exact Or.inl rfl) k u with ⟨A₁, A₂, hB, hcard⟩
    exact (pairInv_inDegCount_diff Function.injective_id hB m).trans hcard
  · have hV₀_eq : V₀ = p₀.1.vertexCount :=
      Nat.min_eq_left (by omega : p₀.1.vertexCount ≤ p₀.2.vertexCount)
    have h0_raw := pairInv_of_applyStep_succ s c₁ c₂ h_lt; rw [← hV₀_eq] at h0_raw
    rcases h0_raw with ⟨h0, hc0⟩
    rcases runPair_inv_bound θ V₀ p₀ (shiftIdx V₀) (shiftIdx_injective V₀) _ _ h0 hc0
      ((Nat.min_eq_left (by omega : p₀.1.vertexCount ≤ p₀.2.vertexCount)).trans hV₀_eq.symm)
      (fun q A₁ A₂ hB hV₀ ⟨S, hS1, hS2⟩ =>
        runPair_shift_step θ hV₀1 hB (by omega) hV₀)
      k u with ⟨A₁, A₂, hB, hcard⟩
    exact (pairInv_inDegCount_diff (shiftIdx_injective V₀) hB m).trans hcard
  · have hV₀_eq : V₀ = p₀.2.vertexCount :=
      Nat.min_eq_right (by omega : p₀.2.vertexCount ≤ p₀.1.vertexCount)
    have h0_raw := pairInv_of_applyStep_succ s c₂ c₁ h_gt; rw [← hV₀_eq] at h0_raw
    rcases h0_raw with ⟨h0, hc0⟩
    rcases runPair_inv_bound θ V₀ p₀.swap (shiftIdx V₀) (shiftIdx_injective V₀) _ _ h0 hc0
      ((Nat.min_eq_left (by dsimp only [Prod.swap]; omega)).trans hV₀_eq.symm)
      (fun q A₁ A₂ hB hV₀ ⟨S, hS1, hS2⟩ =>
        runPair_shift_step θ hV₀1 hB (by dsimp only [Prod.swap] at hS1 hS2; omega) hV₀)
      k u with ⟨A₁, A₂, hB, hcard⟩
    have hsw := runPair_swap θ hV₀1 (by omega) h_gt
      (by dsimp only [p₀]; rw [edges_length_applyStep, edges_length_applyStep]) k u
    rw [hsw] at hB
    have hdiff := pairInv_inDegCount_diff (shiftIdx_injective V₀) hB m
    rw [abs_sub_comm] at hdiff; exact hdiff.trans hcard

private def splitPk (k : ℕ) (u : Ω_k (k + 1)) : Ω_k k × StepSeed :=
  (fun q => u (q.1.castSucc, q.2), fun c => u (Fin.last k, c))

private theorem measurePreserving_splitPk (k : ℕ) :
    MeasurePreserving (splitPk k) (P_k (k + 1)) ((P_k k).prod seedMeasure) := by
  let p : Fin (k + 1) × Fin 3 → Prop := fun q => q.1 ≠ Fin.last k
  let e₁ : {q : Fin (k + 1) × Fin 3 // p q} ≃ Fin k × Fin 3 :=
    { toFun := fun ⟨(i, c), hi⟩ => (i.castPred hi, c)
      invFun := fun (i, c) => ⟨(i.castSucc, c), Fin.castSucc_ne_last i⟩
      left_inv := fun ⟨(i, c), hi⟩ => by ext <;> rfl
      right_inv := fun (i, c) => by ext <;> rfl }
  let e₂ : {q : Fin (k + 1) × Fin 3 // ¬p q} ≃ Fin 3 :=
    { toFun := fun ⟨(_, c), _⟩ => c
      invFun := fun c => ⟨(Fin.last k, c), not_not.mpr rfl⟩
      left_inv := fun ⟨(i, c), hi⟩ => by
        have hi' : i = Fin.last k := not_ne_iff.mp hi; subst hi'; rfl
      right_inv := fun _ => rfl }
  have h1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin (k + 1) × Fin 3 => uniform01) p
  have h2 := (MeasureTheory.measurePreserving_piCongrLeft (fun _ => uniform01) e₁).prod
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ => uniform01) e₂)
  exact h2.comp h1

private theorem measurable_step_of_runPair (θ : HRNParams) (V₀ : ℕ) (p₀ : HRNState × HRNState)
    (k : ℕ) (hm_pair : Measurable (runPair θ V₀ p₀ k)) :
    Measurable (fun z : Ω_k k × StepSeed =>
      pairStepSampler θ V₀ (runPair θ V₀ p₀ k z.1) z.2) := by
  intro S hS
  have hpre : (fun z : Ω_k k × StepSeed =>
      pairStepSampler θ V₀ (runPair θ V₀ p₀ k z.1) z.2) ⁻¹' S =
      ⋃ q : HRNState × HRNState,
        ({z : Ω_k k × StepSeed | runPair θ V₀ p₀ k z.1 = q} ∩
          {z : Ω_k k × StepSeed | pairStepSampler θ V₀ q z.2 ∈ S}) := by
    ext z; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun q =>
    ((hm_pair.comp measurable_fst) (measurableSet_singleton q)).inter
      ((measurable_pairStepSampler θ V₀ q).comp measurable_snd hS)

private theorem measurable_runPair (θ : HRNParams) (V₀ : ℕ) (p₀ : HRNState × HRNState) :
    ∀ k : ℕ, Measurable (runPair θ V₀ p₀ k)
  | 0 => measurable_const
  | k + 1 =>
    (measurable_step_of_runPair θ V₀ p₀ k (measurable_runPair θ V₀ p₀ k)).comp
      (measurePreserving_splitPk k).measurable

private theorem map_runPair_side (θ : HRNParams) (V₀ : ℕ) (p₀ : HRNState × HRNState) :
    ∀ k : ℕ,
      (P_k k).map (fun u => (runPair θ V₀ p₀ k u).1) = (hrnKernel θ ^ k) p₀.1 ∧
      (P_k k).map (fun u => (runPair θ V₀ p₀ k u).2) = (hrnKernel θ ^ k) p₀.2
  | 0 => by
    refine ⟨?_, ?_⟩
    · change (P_k 0).map (fun _ => p₀.1) = (hrnKernel θ ^ 0) p₀.1
      rw [Measure.map_const, measure_univ, one_smul, pow_zero,
        ProbabilityTheory.Kernel.one_def, Kernel.id_apply]
    · change (P_k 0).map (fun _ => p₀.2) = (hrnKernel θ ^ 0) p₀.2
      rw [Measure.map_const, measure_univ, one_smul, pow_zero,
        ProbabilityTheory.Kernel.one_def, Kernel.id_apply]
  | k + 1 => by
    rcases map_runPair_side θ V₀ p₀ k with ⟨ih1, ih2⟩
    have hm_pair := measurable_runPair θ V₀ p₀ k
    have hsplit := measurePreserving_splitPk k
    have hstep_gen : ∀ (side : HRNState × HRNState → HRNState)
        (hside_m : Measurable side)
        (h_one : ∀ q, seedMeasure.map (fun y => side (pairStepSampler θ V₀ q y)) =
          hrnKernel θ (side q))
        (ih : (P_k k).map (fun u₀ => side (runPair θ V₀ p₀ k u₀)) = (hrnKernel θ ^ k) (side p₀)),
        (P_k (k + 1)).map (fun u => side (runPair θ V₀ p₀ (k + 1) u)) =
          (hrnKernel θ ^ (k + 1)) (side p₀) := by
      intro side hside_m h_one ih
      have hm_f : Measurable (fun z : Ω_k k × StepSeed =>
          side (pairStepSampler θ V₀ (runPair θ V₀ p₀ k z.1) z.2)) :=
        hside_m.comp (measurable_step_of_runPair θ V₀ p₀ k hm_pair)
      have hcomp_eq : (fun u => side (runPair θ V₀ p₀ (k + 1) u)) =
          (fun z : Ω_k k × StepSeed => side (pairStepSampler θ V₀ (runPair θ V₀ p₀ k z.1) z.2)) ∘
            splitPk k := rfl
      rw [hcomp_eq, ← Measure.map_map hm_f hsplit.measurable, hsplit.map_eq]
      apply Measure.ext_of_singleton; intro s'
      rw [Measure.map_apply hm_f trivial, Measure.prod_apply (hm_f trivial),
        ProbabilityTheory.Kernel.pow_succ_apply_eq_lintegral (hrnKernel θ) k (side p₀) trivial]
      have hsec : ∀ u₀ : Ω_k k,
          seedMeasure (Prod.mk u₀ ⁻¹'
            {z | side (pairStepSampler θ V₀ (runPair θ V₀ p₀ k z.1) z.2) = s'}) =
            hrnKernel θ (side (runPair θ V₀ p₀ k u₀)) {s'} := fun u₀ => by
        rw [← h_one (runPair θ V₀ p₀ k u₀),
          Measure.map_apply (f := fun y : StepSeed =>
            side (pairStepSampler θ V₀ (runPair θ V₀ p₀ k u₀) y))
            (hside_m.comp (measurable_pairStepSampler θ V₀ _)) trivial]
        rfl
      have hsec' :
          (fun x : Ω_k k => seedMeasure (Prod.mk x ⁻¹'
            ((fun z : Ω_k k × StepSeed =>
              side (pairStepSampler θ V₀ (runPair θ V₀ p₀ k z.1) z.2)) ⁻¹' {s'}))) =
          fun x => hrnKernel θ (side (runPair θ V₀ p₀ k x)) {s'} := funext hsec
      rw [hsec']
      have h_lmap := lintegral_map (μ := P_k k)
        (f := fun s₁ : HRNState => hrnKernel θ s₁ {s'})
        (g := fun u₀ : Ω_k k => side (runPair θ V₀ p₀ k u₀))
        (measurable_of_countable (fun s₁ : HRNState => hrnKernel θ s₁ {s'}))
        (hside_m.comp hm_pair)
      rw [← h_lmap, ih]
    exact ⟨hstep_gen Prod.fst measurable_fst
        (fun q => (map_pairStepSampler_fst θ V₀ q).trans (hrnKernel_apply θ q.1).symm) ih1,
      hstep_gen Prod.snd measurable_snd
        (fun q => (map_pairStepSampler_snd θ V₀ q).trans (hrnKernel_apply θ q.2).symm) ih2⟩

private theorem integral_badInd_le (θ : HRNParams) {V₀ : ℕ} (hV₀1 : 1 ≤ V₀) {k : ℕ} (r : Fin k) :
    ∫ u, badInd θ V₀ r u ∂(P_k k) ≤
      ∫ ω, ((ω r.1).vertexCount : ℝ)⁻¹ ∂(hrnPathLaw θ) := by
  let p : Fin k × Fin 3 → Prop := fun q => q ≠ (r, 1)
  let huniq : Unique {q : Fin k × Fin 3 // ¬p q} :=
    { default := ⟨(r, 1), not_not.mpr rfl⟩
      uniq := fun ⟨q, hq⟩ => Subtype.ext (not_ne_iff.mp hq) }
  have : Unique {q : Fin k × Fin 3 // ¬p q} := huniq
  let P_rest : Measure ({q : Fin k × Fin 3 // p q} → U01) := Measure.pi (fun _ => uniform01)
  have : IsProbabilityMeasure P_rest := Measure.pi.instIsProbabilityMeasure _
  let e_split := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k × Fin 3 => U01) p).trans
    ((MeasurableEquiv.refl _).prodCongr
      (MeasurableEquiv.piUnique (fun _ : {q : Fin k × Fin 3 // ¬p q} => U01)))
  have hmp : MeasurePreserving e_split (P_k k) (P_rest.prod uniform01) :=
    ((MeasurePreserving.id P_rest).prod
      (MeasureTheory.measurePreserving_piUnique
        (fun _ : {q : Fin k × Fin 3 // ¬p q} => uniform01))).comp
      (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
        (fun _ : Fin k × Fin 3 => uniform01) p)
  let u0 : U01 := ⟨0, Set.left_mem_Ico.mpr zero_lt_one⟩
  let m_rest : ({q : Fin k × Fin 3 // p q} → U01) → ℕ := fun u_rest =>
    V₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < r.1),
      scenInc θ (fun c => if hc : p (j, c) then u_rest ⟨(j, c), hc⟩ else u0)
  have hm_eq : ∀ u : Ω_k k, minVC θ V₀ k r.1 u = m_rest (e_split u).1 := fun u => by
    unfold minVC m_rest; congr 1; refine Finset.sum_congr rfl fun j hj => ?_
    have hjr : j.1 < r.1 := (Finset.mem_filter.mp hj).2
    congr 1; funext c
    have hc : p (j, c) := fun h => by have := Prod.mk.inj h; omega
    rw [dite_eq_left hc]; rfl
  have hv_eq : ∀ u : Ω_k k, (e_split u).2 = u (r, 1) := fun u => by
    change MeasurableEquiv.piUnique (fun _ : {q : Fin k × Fin 3 // ¬p q} => U01)
      (fun x => u x.1) = u (r, 1)
    rw [MeasurableEquiv.piUnique_apply]
    exact congrArg u (Subtype.ext_iff.mp
      (Subsingleton.elim (default : {q : Fin k × Fin 3 // ¬p q}) ⟨(r, 1), not_not.mpr rfl⟩))
  let g : ({q : Fin k × Fin 3 // p q} → U01) × U01 → ℝ := fun z =>
    if (m_rest z.1 : ℝ) / ((m_rest z.1 : ℝ) + 1) ≤ z.2.1 then 1 else 0
  have hg_comp : badInd θ V₀ r = g ∘ e_split := by
    funext u; simp only [Function.comp_apply, badInd, g, hm_eq u, hv_eq u]
  have hm_scen_rest : ∀ j : Fin k, Measurable (fun u_rest : {q : Fin k × Fin 3 // p q} → U01 =>
      scenInc θ (fun c => if hc : p (j, c) then u_rest ⟨(j, c), hc⟩ else u0)) := by
    intro j; by_cases hc0 : p (j, 0)
    · simp only [scenInc, hc0, ↓reduceDIte]
      have hm0 : Measurable (fun u_rest : {q : Fin k × Fin 3 // p q} → U01 =>
          (u_rest ⟨(j, 0), hc0⟩).1) := measurable_subtype_coe.comp (measurable_pi_apply _)
      exact Measurable.ite
        ((measurableSet_lt hm0 measurable_const).union (measurableSet_le measurable_const hm0))
        measurable_const measurable_const
    · simp only [scenInc, hc0, ↓reduceDIte]; exact measurable_const
  have hm_mrest : Measurable m_rest :=
    measurable_const.add (Finset.measurable_sum _ fun j _ => hm_scen_rest j)
  have hm_g : Measurable g := by
    have hthr : Measurable (fun z : ({q : Fin k × Fin 3 // p q} → U01) × U01 =>
        (m_rest z.1 : ℝ) / ((m_rest z.1 : ℝ) + 1)) :=
      ((measurable_of_countable (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1))).comp hm_mrest).comp
        measurable_fst
    exact Measurable.ite (measurableSet_le hthr (measurable_subtype_coe.comp measurable_snd))
      measurable_const measurable_const
  have hint_g : Integrable g (P_rest.prod uniform01) :=
    (integrable_const (1 : ℝ)).mono' hm_g.aestronglyMeasurable
      (Eventually.of_forall fun z => by dsimp only [g]; split_ifs <;> norm_num)
  rw [hg_comp]; simp only [Function.comp_apply]; rw [hmp.integral_comp' g, integral_prod g hint_g]
  have hinner : ∀ u_rest, (∫ v : U01, g (u_rest, v) ∂uniform01) =
      ((m_rest u_rest : ℝ) + 1)⁻¹ := fun u_rest => by
    have hpos : (0 : ℝ) < (m_rest u_rest : ℝ) + 1 := by positivity
    have ha0 : 0 ≤ (m_rest u_rest : ℝ) / ((m_rest u_rest : ℝ) + 1) := by positivity
    have ha1 : (m_rest u_rest : ℝ) / ((m_rest u_rest : ℝ) + 1) ≤ 1 :=
      (div_le_one hpos).mpr (by linarith)
    have hind : (fun v : U01 => g (u_rest, v)) =
        {v : U01 | (m_rest u_rest : ℝ) / ((m_rest u_rest : ℝ) + 1) ≤ v.1}.indicator
          (fun _ => 1) := by
      funext v; simp [g, Set.indicator]
    rw [hind, integral_indicator (measurableSet_le measurable_const measurable_subtype_coe),
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def, uniform01_ge ha0,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ha1)]
    field_simp [hpos.ne']; ring
  simp_rw [hinner]
  have hint_m : ∫ u_rest, ((m_rest u_rest : ℝ) + 1)⁻¹ ∂P_rest =
      ∫ u, ((minVC θ V₀ k r.1 u : ℝ) + 1)⁻¹ ∂(P_k k) := by
    have h1 := hmp.integral_comp' (fun z : ({q : Fin k × Fin 3 // p q} → U01) × U01 =>
      ((m_rest z.1 : ℝ) + 1)⁻¹)
    simp only [← hm_eq] at h1
    rw [h1, integral_prod (fun z : ({q : Fin k × Fin 3 // p q} → U01) × U01 =>
        ((m_rest z.1 : ℝ) + 1)⁻¹)
      ((integrable_const (1 : ℝ)).mono'
        (((measurable_of_countable (fun n : ℕ => ((n : ℝ) + 1)⁻¹)).comp hm_mrest).comp
          measurable_fst).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          have hpos : (0 : ℝ) < (m_rest z.1 : ℝ) + 1 := by positivity
          rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
          exact inv_le_one_of_one_le₀ (by linarith)))]
    simp [integral_const]
  rw [hint_m]
  let proj : Ω_k k → Ω_k r.1 := fun u q => u (⟨q.1.1, lt_trans q.1.2 r.2⟩, q.2)
  let e_proj : {q : Fin k × Fin 3 // q.1.1 < r.1} ≃ Fin r.1 × Fin 3 :=
    { toFun := fun ⟨(i, c), hi⟩ => (⟨i.1, hi⟩, c)
      invFun := fun (i, c) => ⟨(⟨i.1, lt_trans i.2 r.2⟩, c), i.2⟩
      left_inv := fun ⟨(i, c), _⟩ => rfl
      right_inv := fun (i, c) => rfl }
  have hmp_proj : MeasurePreserving proj (P_k k) (P_k r.1) :=
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ => uniform01) e_proj).comp
      (MeasureTheory.measurePreserving_fst.comp
        (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
          (fun _ : Fin k × Fin 3 => uniform01) (fun q => q.1.1 < r.1)))
  let s₀ := hrnInitialState
  have hvc_le : ∀ u : Ω_k k,
      (((runPair θ V₀ (s₀, s₀) r.1 (proj u)).1.vertexCount : ℝ)⁻¹) ≥
        ((minVC θ V₀ k r.1 u : ℝ) + 1)⁻¹ := by
    intro u
    have hvc1 := (runPair_vertexCount_eq θ V₀ (s₀, s₀) r.1 (proj u)).1
    rw [vertexCount_hrnInitialState] at hvc1
    have hsum_eq : ∑ j : Fin r.1, scenInc θ (fun c => proj u (j, c)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < r.1), scenInc θ (fun c => u (j, c)) := by
      refine Finset.sum_bij (fun (j : Fin r.1) _ => (⟨j.1, lt_trans j.2 r.2⟩ : Fin k))
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    have hnat : (runPair θ V₀ (s₀, s₀) r.1 (proj u)).1.vertexCount ≤ minVC θ V₀ k r.1 u + 1 := by
      unfold minVC; omega
    have hpos : (0 : ℝ) < ((runPair θ V₀ (s₀, s₀) r.1 (proj u)).1.vertexCount : ℝ) :=
      Nat.cast_pos.mpr (runPair θ V₀ (s₀, s₀) r.1 (proj u)).1.vertexCount_pos
    exact inv_anti₀ hpos (by exact_mod_cast hnat)
  have hm_scen : ∀ j : Fin k, Measurable (fun u : Ω_k k => scenInc θ (fun c => u (j, c))) := by
    intro j
    have hm0 : Measurable (fun u : Ω_k k => (u (j, 0)).1) :=
      measurable_subtype_coe.comp (measurable_pi_apply (j, 0))
    exact Measurable.ite
      ((measurableSet_lt hm0 measurable_const).union (measurableSet_le measurable_const hm0))
      measurable_const measurable_const
  have hm_f1 : Measurable (fun u : Ω_k k => ((minVC θ V₀ k r.1 u : ℝ) + 1)⁻¹) :=
    (measurable_of_countable (fun n : ℕ => ((n : ℝ) + 1)⁻¹)).comp
      (measurable_const.add (Finset.measurable_sum _ fun j _ => hm_scen j))
  have hm_f2 : Measurable (fun s : HRNState => (s.vertexCount : ℝ)⁻¹) :=
    measurable_of_countable _
  have hint_f1 : Integrable (fun u : Ω_k k => ((minVC θ V₀ k r.1 u : ℝ) + 1)⁻¹) (P_k k) :=
    (integrable_const (1 : ℝ)).mono' hm_f1.aestronglyMeasurable (Eventually.of_forall fun u => by
      have hpos : (0 : ℝ) < (minVC θ V₀ k r.1 u : ℝ) + 1 := by positivity
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]; exact inv_le_one_of_one_le₀ (by linarith))
  have hint_f2 : Integrable (fun s : HRNState => (s.vertexCount : ℝ)⁻¹) ((hrnKernel θ ^ r.1) s₀) :=
    (integrable_const (1 : ℝ)).mono' hm_f2.aestronglyMeasurable (Eventually.of_forall fun s => by
      have h1 : (1 : ℝ) ≤ (s.vertexCount : ℝ) := by exact_mod_cast s.vertexCount_pos
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]; exact inv_le_one_of_one_le₀ h1)
  have hmp_s : MeasurePreserving
      ((fun w : Ω_k r.1 => (runPair θ V₀ (s₀, s₀) r.1 w).1) ∘ proj)
      (P_k k) ((hrnKernel θ ^ r.1) s₀) :=
    { measurable :=
        (measurable_fst.comp (measurable_runPair θ V₀ (s₀, s₀) r.1)).comp hmp_proj.measurable
      map_eq := by
        rw [← Measure.map_map (g := fun w : Ω_k r.1 => (runPair θ V₀ (s₀, s₀) r.1 w).1)
          (f := proj) (measurable_fst.comp (measurable_runPair θ V₀ (s₀, s₀) r.1))
          hmp_proj.measurable, hmp_proj.map_eq, (map_runPair_side θ V₀ (s₀, s₀) r.1).1] }
  have hpath_eval :
      (hrnPathLaw θ).map (fun ω : ℕ → HRNState => ω r.1) = (hrnKernel θ ^ r.1) s₀ := by
    rw [hrnPathLaw_def, MeasureTheory.Measure.markovChainLaw_map_eval]
    apply Measure.ext_of_singleton; intro s'
    rw [Measure.bind_apply (by trivial) (Kernel.measurable _).aemeasurable, lintegral_dirac]
  calc
    ∫ u, ((minVC θ V₀ k r.1 u : ℝ) + 1)⁻¹ ∂(P_k k)
      ≤ ∫ u, (((runPair θ V₀ (s₀, s₀) r.1 (proj u)).1.vertexCount : ℝ)⁻¹) ∂(P_k k) :=
        integral_mono hint_f1 ((hmp_s.integrable_comp hm_f2.aestronglyMeasurable).mpr hint_f2)
          hvc_le
    _ = ∫ s, (s.vertexCount : ℝ)⁻¹ ∂((hrnKernel θ ^ r.1) s₀) := by
        rw [← hmp_s.map_eq, integral_map hmp_s.measurable.aemeasurable
          hm_f2.aestronglyMeasurable]
        rfl
    _ = ∫ ω, ((ω r.1).vertexCount : ℝ)⁻¹ ∂(hrnPathLaw θ) := by
        rw [← hpath_eval, integral_map (measurable_pi_apply r.1).aemeasurable
          hm_f2.aestronglyMeasurable]

private theorem sum_inv_succ_le_one_add_log_of_pos {N : ℕ} (hN : 1 ≤ N) :
    ∑ r : Fin N, ((r.1 : ℝ) + 1)⁻¹ ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Fin.sum_univ_one, Fin.val_zero, CharP.cast_eq_zero, zero_add, inv_one,
      Nat.cast_one, Real.log_one, add_zero, le_rfl]
  | succ m hm ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    have hcast : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hlog : Real.log (m : ℝ) + ((m : ℝ) + 1)⁻¹ ≤ Real.log ((m : ℝ) + 1) := by
      have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm1 hm0)
      have hdiv : Real.log (((m : ℝ) + 1) / (m : ℝ)) =
          Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) :=
        Real.log_div hm1.ne' hm0.ne'
      have hinv : 1 - (((m : ℝ) + 1) / (m : ℝ))⁻¹ = ((m : ℝ) + 1)⁻¹ := by
        field_simp [hm0.ne', hm1.ne']; ring
      linarith
    linarith

private theorem sum_inv_succ_le_one_add_log (k : ℕ) :
    ∑ r : Fin k, ((r.1 : ℝ) + 1)⁻¹ ≤ 1 + Real.log ((k : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · refine (sum_inv_succ_le_one_add_log_of_pos hk).trans ?_
    gcongr; linarith

private theorem integrable_sum_fin {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    ∀ (k : ℕ) (f : Fin k → α → ℝ), (∀ r, Integrable (f r) μ) →
      Integrable (fun u => ∑ r : Fin k, f r u) μ
  | 0, _, _ => by simp
  | k + 1, f, hf => by
    simp_rw [Fin.sum_univ_castSucc]
    exact (integrable_sum_fin μ k (fun r => f r.castSucc) (fun r => hf _)).add (hf _)

private theorem integral_sum_fin {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    ∀ (k : ℕ) (f : Fin k → α → ℝ), (∀ r, Integrable (f r) μ) →
      ∫ u, (∑ r : Fin k, f r u) ∂μ = ∑ r : Fin k, ∫ u, f r u ∂μ
  | 0, _, _ => by simp
  | k + 1, f, hf => by
    simp_rw [Fin.sum_univ_castSucc]
    rw [integral_add (integrable_sum_fin μ k (fun r => f r.castSucc) (fun r => hf _)) (hf _),
      integral_sum_fin μ k (fun r => f r.castSucc) (fun r => hf _)]

/-- Uniform $O(\log(n + 2))$ coupling bound on the conditional expectation difference
$\bigl|\mathbb{E}[N_m^{\mathrm{in}}(n) \mid X_{t+1} = s_1] -
\mathbb{E}[N_m^{\mathrm{in}}(n) \mid X_{t+1} = s_2]\bigr|$ for any two single-step
descendants $s_1, s_2$ of a common state $s$. -/
theorem exists_const_abs_integral_pow_inDegCount_sub_le (θ : HRNParams) (hβ : θ.beta < 1) :
    ∃ K > 0, ∀ (n t : ℕ) (_ht : t < n) (s : HRNState) (c₁ c₂ : StepChoice s) (m : ℕ),
      |(∫ s', (s'.inDegCount m : ℝ) ∂((hrnKernel θ ^ (n - (t + 1))) (applyStep s c₁))) -
        (∫ s', (s'.inDegCount m : ℝ) ∂((hrnKernel θ ^ (n - (t + 1))) (applyStep s c₂)))| ≤
        K * (1 + Real.log ((n : ℝ) + 2)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_const_integral_inv_vertexCount_le θ hβ
  refine ⟨3 + 2 * C, by positivity, fun n t _ht s c₁ c₂ m => ?_⟩
  let k := n - (t + 1); let p₀ := (applyStep s c₁, applyStep s c₂)
  let V₀ := min p₀.1.vertexCount p₀.2.vertexCount
  have hV₀1 : 1 ≤ V₀ := by
    have : s.vertexCount ≤ p₀.1.vertexCount := by cases c₁ <;> simp [p₀]
    have : s.vertexCount ≤ p₀.2.vertexCount := by cases c₂ <;> simp [p₀]
    have := s.vertexCount_pos; omega
  have hm_in : Measurable (fun s' : HRNState => (s'.inDegCount m : ℝ)) := measurable_of_countable _
  have hm_u1 : Measurable (fun u : Ω_k k => ((runPair θ V₀ p₀ k u).1.inDegCount m : ℝ)) :=
    hm_in.comp (measurable_fst.comp (measurable_runPair θ V₀ p₀ k))
  have hm_u2 : Measurable (fun u : Ω_k k => ((runPair θ V₀ p₀ k u).2.inDegCount m : ℝ)) :=
    hm_in.comp (measurable_snd.comp (measurable_runPair θ V₀ p₀ k))
  have heq1 : (∫ s', (s'.inDegCount m : ℝ) ∂((hrnKernel θ ^ k) p₀.1)) =
      ∫ u, ((runPair θ V₀ p₀ k u).1.inDegCount m : ℝ) ∂(P_k k) := by
    rw [← (map_runPair_side θ V₀ p₀ k).1]
    exact integral_map (φ := fun u : Ω_k k => (runPair θ V₀ p₀ k u).1)
      (f := fun s' : HRNState => (s'.inDegCount m : ℝ))
      (measurable_fst.comp (measurable_runPair θ V₀ p₀ k)).aemeasurable hm_in.aestronglyMeasurable
  have heq2 : (∫ s', (s'.inDegCount m : ℝ) ∂((hrnKernel θ ^ k) p₀.2)) =
      ∫ u, ((runPair θ V₀ p₀ k u).2.inDegCount m : ℝ) ∂(P_k k) := by
    rw [← (map_runPair_side θ V₀ p₀ k).2]
    exact integral_map (φ := fun u : Ω_k k => (runPair θ V₀ p₀ k u).2)
      (f := fun s' : HRNState => (s'.inDegCount m : ℝ))
      (measurable_snd.comp (measurable_runPair θ V₀ p₀ k)).aemeasurable hm_in.aestronglyMeasurable
  have hint_u1 :
      Integrable (fun u : Ω_k k => ((runPair θ V₀ p₀ k u).1.inDegCount m : ℝ)) (P_k k) :=
    (integrable_const ((p₀.1.vertexCount + k : ℕ) : ℝ)).mono' hm_u1.aestronglyMeasurable
      (Eventually.of_forall fun u => by
        have hvc := (runPair_vertexCount_eq θ V₀ p₀ k u).1
        have hsum : ∑ j : Fin k, scenInc θ (fun c => u (j, c)) ≤ k := by
          have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
            (fun (j : Fin k) _ => show scenInc θ (fun c => u (j, c)) ≤ 1 by
              unfold scenInc; split_ifs <;> omega)
          simpa using h1
        have hd := (runPair θ V₀ p₀ k u).1.inDegCount_le_vertexCount m
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (by omega : _ ≤ p₀.1.vertexCount + k))
  have hint_u2 :
      Integrable (fun u : Ω_k k => ((runPair θ V₀ p₀ k u).2.inDegCount m : ℝ)) (P_k k) :=
    (integrable_const ((p₀.2.vertexCount + k : ℕ) : ℝ)).mono' hm_u2.aestronglyMeasurable
      (Eventually.of_forall fun u => by
        have hvc := (runPair_vertexCount_eq θ V₀ p₀ k u).2
        have hsum : ∑ j : Fin k, scenInc θ (fun c => u (j, c)) ≤ k := by
          have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
            (fun (j : Fin k) _ => show scenInc θ (fun c => u (j, c)) ≤ 1 by
              unfold scenInc; split_ifs <;> omega)
          simpa using h1
        have hd := (runPair θ V₀ p₀ k u).2.inDegCount_le_vertexCount m
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (by omega : _ ≤ p₀.2.vertexCount + k))
  have hm_scen : ∀ j : Fin k, Measurable (fun u : Ω_k k => scenInc θ (fun c => u (j, c))) := by
    intro j
    have hm0 : Measurable (fun u : Ω_k k => (u (j, 0)).1) :=
      measurable_subtype_coe.comp (measurable_pi_apply (j, 0))
    exact Measurable.ite
      ((measurableSet_lt hm0 measurable_const).union (measurableSet_le measurable_const hm0))
      measurable_const measurable_const
  have hm_bad : ∀ r : Fin k, Measurable (badInd θ V₀ r) := fun r =>
    Measurable.ite (measurableSet_le
      ((measurable_of_countable (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1))).comp
        (measurable_const.add (Finset.measurable_sum _ fun j _ => hm_scen j)))
      (measurable_subtype_coe.comp (measurable_pi_apply (r, 1))))
      measurable_const measurable_const
  have hint_bad : ∀ r : Fin k, Integrable (badInd θ V₀ r) (P_k k) := fun r =>
    (integrable_const (1 : ℝ)).mono' (hm_bad r).aestronglyMeasurable
      (Eventually.of_forall fun u => by dsimp only [badInd]; split_ifs <;> norm_num)
  rw [heq1, heq2, ← integral_sub hint_u1 hint_u2]
  have habs_le := (abs_integral_le_integral_abs).trans
    (integral_mono (hint_u1.sub hint_u2).abs
      ((integrable_const (3 : ℝ)).add
        ((integrable_sum_fin (P_k k) k (badInd θ V₀) hint_bad).const_mul 2))
      (fun u => runPair_inDegCount_diff_le θ s c₁ c₂ m k u))
  have hrhs_eq :
      ∫ u, ((3 : ℝ) + 2 * ∑ r : Fin k, badInd θ V₀ r u) ∂(P_k k) =
        3 + 2 * ∑ r : Fin k, ∫ u, badInd θ V₀ r u ∂(P_k k) := by
    rw [integral_add (integrable_const (3 : ℝ))
        ((integrable_sum_fin (P_k k) k (badInd θ V₀) hint_bad).const_mul 2),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_sum_fin (P_k k) k (badInd θ V₀) hint_bad]
  change |∫ u, (((runPair θ V₀ p₀ k u).1.inDegCount m : ℝ) -
      ((runPair θ V₀ p₀ k u).2.inDegCount m : ℝ)) ∂(P_k k)| ≤
    ∫ u, ((3 : ℝ) + 2 * ∑ r : Fin k, badInd θ V₀ r u) ∂(P_k k) at habs_le
  rw [hrhs_eq] at habs_le
  have hsum_bad : ∑ r : Fin k, ∫ u, badInd θ V₀ r u ∂(P_k k) ≤
      C * (1 + Real.log ((n : ℝ) + 2)) := by
    calc
      ∑ r : Fin k, ∫ u, badInd θ V₀ r u ∂(P_k k)
        ≤ ∑ r : Fin k, ∫ ω, ((ω r.1).vertexCount : ℝ)⁻¹ ∂(hrnPathLaw θ) :=
          Finset.sum_le_sum fun r _ => integral_badInd_le θ hV₀1 r
      _ ≤ ∑ r : Fin k, C / ((r.1 : ℝ) + 1) := Finset.sum_le_sum fun r _ => hC r.1
      _ = C * ∑ r : Fin k, ((r.1 : ℝ) + 1)⁻¹ := by simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
      _ ≤ C * (1 + Real.log ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (sum_inv_succ_le_one_add_log k) hC_pos.le
      _ ≤ C * (1 + Real.log ((n : ℝ) + 2)) := by
          gcongr
          · exact_mod_cast (by omega : k ≤ n)
          · linarith
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 2)
  linarith

end

end Papers.arxiv_2101_04611
