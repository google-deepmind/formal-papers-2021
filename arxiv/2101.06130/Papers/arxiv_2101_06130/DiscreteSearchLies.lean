module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky, "Random
   and quasi-random designs in group testing", arXiv:2101.06130,
   https://arxiv.org/abs/2101.06130. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import «Papers».arxiv_2101_06130.DiscreteSearch

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Search with Lies and Exact-Recovery Existence Bounds

This module formalizes the $L$-lie discrete search problem, the minimum Hamming-distance
characterization $d_H(F_T, F_{T'}) \ge 2L + 1$, the binomial Hamming-distance law under i.i.d.
random designs, the $L$-lie union-bound estimate $\gamma^*(\mathbb{Q}, \mathbb{R}, N)$ (plus the
erasure-lie variant where wrong answers take an external symbol $y \notin \mathrm{range}(f)$), and
the deterministic exact-recovery existence thresholds $N_0$ and $N_{0,L}$ (Sections 2.3, 2.4, and
Appendix A).

## Main declarations

- `Papers.«arxiv-2101.06130».IsUniquelyIdentifiedLLies`,
  `Papers.«arxiv-2101.06130».isUniquelyIdentifiedLLies_iff_minHammingDist`:
  $L$-lie unique identifiability and its exact equivalence with pairwise Hamming distance at least
  `2 * L + 1`.
- `Papers.«arxiv-2101.06130».gammaLieProb`, `Papers.«arxiv-2101.06130».gammaLieStar`,
  `Papers.«arxiv-2101.06130».prob_hammingDist_eq`,
  `Papers.«arxiv-2101.06130».gammaLieProb_le_gammaLieStar`,
  `Papers.«arxiv-2101.06130».gammaLieStar_uniform_eq`:
  exact binomial law of $d_H(F_{T_1}, F_{T_2})$ and $L$-lie failure probability upper bounds.
- `Papers.«arxiv-2101.06130».IsUniquelyIdentifiedErasureLLies`,
  `Papers.«arxiv-2101.06130».isUniquelyIdentifiedErasureLLies_iff_minHammingDist`,
  `Papers.«arxiv-2101.06130».gammaErasureLieProb_le_gammaErasureLieStar`:
  repaired erasure-lie variant (`none : Option υ` outside correct outcomes) where $d_H \ge L + 1$
  is necessary and sufficient.
- `Papers.«arxiv-2101.06130».exactThresholdN`,
  `Papers.«arxiv-2101.06130».exists_exact_design_of_sum_lt_one`,
  `Papers.«arxiv-2101.06130».thresholdN_uniform_two_div_card_eq_exactThresholdN`,
  `Papers.«arxiv-2101.06130».exactLiesThresholdN`,
  `Papers.«arxiv-2101.06130».exists_exact_lies_design_of_sum_lt_one`:
  deterministic exact-recovery bounds $N_0$, $N_{0,L}$, and agreement $N_{2/|\mathcal{T}|} = N_0$.

## Source correspondence

Corresponds to `arXiv:2101.06130v2` (`Group-testing-revision-submission-second.tex`):
- Section 2.3 (`\label{lies_section}`), `\label{eq:min-dH}`, Theorem 2 (`\label{th:22}`,
  `\label{eq:exist_lies}`, `\label{eq:exist_lies0}`), `\label{eq:lie_red0}`, and Appendix A —
  `isUniquelyIdentifiedLLies_iff_minHammingDist`, `prob_hammingDist_eq`,
  `gammaLieProb_le_gammaLieStar`, `gammaLieStar_uniform_eq`,
  `isUniquelyIdentifiedErasureLLies_iff_minHammingDist`,
  `gammaErasureLieProb_le_gammaErasureLieStar`.
- Section 2.4 (`\label{sec:exist}`), `\label{eq:N_0}`, `\label{eq:N_0L}`, and line 729 —
  `exactThresholdN`, `exists_exact_design_of_sum_lt_one`,
  `thresholdN_uniform_two_div_card_eq_exactThresholdN`, `exactLiesThresholdN`,
  `exists_exact_lies_design_of_sum_lt_one`.

## Formalization notes

- In `arXiv:2101.06130v2`, Section 2.3 (lines 674–691, `\eqref{eq:lie_red0}`), the prose states
  that when all wrong answers equal a fixed $y \in \mathcal{Y}$ obtainable by correct answers as
  well, $d_H(F_T, F_{T'}) \ge L + 1$ guarantees unique identification. A counterexample on
  $\mathcal{P}_3^1$ with $y = 1$ and the asymmetric Z-channel repair are formalized in
  `Papers/arxiv-2101.06130/Errata.lean`; here we formalize the erasure-symbol case
  (`none : Option υ` not obtainable by correct answers) for which $d_H \ge L + 1$ and
  `\eqref{eq:lie_red0}` hold unconditionally.
-/

public section

namespace Papers.arxiv_2101_06130

open MeasureTheory
open scoped ENNReal

/-! ### L-lie identifiability and minimum Hamming distance -/

/-- Target `T` is uniquely identifiable within `Tset` by design `D` with up to `L` test errors
(lies) if no observation vector `Y` within Hamming distance `L` of `fun i ↦ f (D i) T` also lies
within Hamming distance `L` of `fun i ↦ f (D i) T'` for any `T' ∈ Tset` with `T' ≠ T`. -/
def IsUniquelyIdentifiedLLies {χ τ υ : Type*} [DecidableEq υ] {N : ℕ} (f : χ → τ → υ)
    (Tset : Finset τ) (D : Fin N → χ) (L : ℕ) (T : τ) : Prop :=
  ∀ Y : Fin N → υ, hammingDist Y (fun i ↦ f (D i) T) ≤ L →
    ∀ T' ∈ Tset, hammingDist Y (fun i ↦ f (D i) T') ≤ L → T' = T

lemma isUniquelyIdentifiedLLies_def {χ τ υ : Type*} [DecidableEq υ] {N : ℕ} (f : χ → τ → υ)
    (Tset : Finset τ) (D : Fin N → χ) (L : ℕ) (T : τ) :
    IsUniquelyIdentifiedLLies f Tset D L T =
      (∀ Y : Fin N → υ, hammingDist Y (fun i ↦ f (D i) T) ≤ L →
        ∀ T' ∈ Tset, hammingDist Y (fun i ↦ f (D i) T') ≤ L → T' = T) := by rfl

@[simp, grind =]
lemma isUniquelyIdentifiedLLies_iff {χ τ υ : Type*} [DecidableEq υ] {N : ℕ}
    {f : χ → τ → υ} {Tset : Finset τ} {D : Fin N → χ} {L : ℕ} {T : τ} :
    IsUniquelyIdentifiedLLies f Tset D L T ↔
      ∀ Y : Fin N → υ, hammingDist Y (fun i ↦ f (D i) T) ≤ L →
        ∀ T' ∈ Tset, hammingDist Y (fun i ↦ f (D i) T') ≤ L → T' = T := by exact Iff.rfl

/-- Exact Hamming-distance characterization of $L$-lie identifiability (`\label{eq:min-dH}`):
`T ∈ Tset` is uniquely identifiable with up to `L` lies if and only if its response vector is at
Hamming distance at least `2 * L + 1` from the response vector of every distinct target `T' ∈ Tset`.
-/
theorem isUniquelyIdentifiedLLies_iff_minHammingDist {χ τ υ : Type*} [DecidableEq υ] {N : ℕ}
    {f : χ → τ → υ} {Tset : Finset τ} {D : Fin N → χ} {L : ℕ} {T : τ} :
    IsUniquelyIdentifiedLLies f Tset D L T ↔
      ∀ T' ∈ Tset, T' ≠ T →
        2 * L + 1 ≤ hammingDist (fun i ↦ f (D i) T) (fun i ↦ f (D i) T') := by
  classical
  constructor
  · intro hId T' hT' hne
    by_contra! hle
    let F : Fin N → υ := fun i ↦ f (D i) T
    let F' : Fin N → υ := fun i ↦ f (D i) T'
    let S : Finset (Fin N) := Finset.univ.filter fun i ↦ F i ≠ F' i
    have hS_card : S.card = hammingDist F F' := by simp [S, hammingDist]
    have hS_lt : S.card ≤ 2 * L := by
      rw [hS_card]
      change hammingDist (fun i ↦ f (D i) T) (fun i ↦ f (D i) T') ≤ 2 * L
      omega
    have hmin_le : min L S.card ≤ S.card := Nat.min_le_right L S.card
    obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq hmin_le
    let Y : Fin N → υ := fun i ↦ if i ∈ A then F' i else F i
    have hYF : hammingDist Y F ≤ L := by
      have hsub : (Finset.univ.filter fun i : Fin N ↦ Y i ≠ F i) ⊆ A := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Y] at hi
        by_contra hiA
        simp [hiA] at hi
      have hleA : (Finset.univ.filter fun i : Fin N ↦ Y i ≠ F i).card ≤ A.card :=
        Finset.card_le_card hsub
      have hhd : hammingDist Y F = (Finset.univ.filter fun i : Fin N ↦ Y i ≠ F i).card := by
        simp [hammingDist]
      rw [hhd]
      exact le_trans hleA (hAcard.trans_le (Nat.min_le_left L S.card))
    have hYF' : hammingDist Y F' ≤ L := by
      have hsub : (Finset.univ.filter fun i : Fin N ↦ Y i ≠ F' i) ⊆ S \ A := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Y] at hi
        rw [Finset.mem_sdiff]
        by_cases hiA : i ∈ A
        · simp [hiA] at hi
        · refine ⟨?_, hiA⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [hiA] using hi
      have hleSA : (Finset.univ.filter fun i : Fin N ↦ Y i ≠ F' i).card ≤ (S \ A).card :=
        Finset.card_le_card hsub
      have hcard_sdiff : (S \ A).card = S.card - A.card := Finset.card_sdiff_of_subset hAS
      have hhd : hammingDist Y F' = (Finset.univ.filter fun i : Fin N ↦ Y i ≠ F' i).card := by
        simp [hammingDist]
      rw [hhd]
      omega
    exact hne (hId Y hYF T' hT' hYF')
  · intro hDist Y hYT T' hT' hYT'
    by_contra hne
    have h2L := hDist T' hT' hne
    have htri := hammingDist_triangle (fun i ↦ f (D i) T) Y (fun i ↦ f (D i) T')
    rw [hammingDist_comm (fun i ↦ f (D i) T) Y] at htri
    omega

lemma isUniquelyIdentifiedLLies_mono {χ τ υ : Type*} [DecidableEq υ] {f : χ → τ → υ}
    {Tset : Finset τ} {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂) {D : Fin N₂ → χ} {L : ℕ} {T : τ}
    (hId : IsUniquelyIdentifiedLLies f Tset (fun i : Fin N₁ ↦ D (Fin.castLE hle i)) L T) :
    IsUniquelyIdentifiedLLies f Tset D L T := by
  classical
  rw [isUniquelyIdentifiedLLies_iff_minHammingDist] at hId ⊢
  intro T' hT' hne
  refine le_trans (hId T' hT' hne) ?_
  have hsub : (Finset.univ.filter fun i : Fin N₁ ↦
      f (D (Fin.castLE hle i)) T ≠ f (D (Fin.castLE hle i)) T').map
      ⟨Fin.castLE hle, Fin.castLE_injective hle⟩ ⊆
      Finset.univ.filter fun j : Fin N₂ ↦ f (D j) T ≠ f (D j) T' := by
    intro j hj
    rw [Finset.mem_map] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    simpa using hi
  simpa [hammingDist] using Finset.card_le_card hsub

lemma isUniquelyIdentifiedLLies_zero_iff {χ τ υ : Type*} [DecidableEq υ] {N : ℕ}
    {f : χ → τ → υ} {Tset : Finset τ} {D : Fin N → χ} {T : τ} :
    IsUniquelyIdentifiedLLies f Tset D 0 T ↔ DesignSeparates f Tset D T := by
  rw [isUniquelyIdentifiedLLies_iff_minHammingDist, designSeparates_iff]
  refine forall₂_congr fun T' _ ↦ forall_congr' fun _ ↦ ?_
  simp [Nat.succ_le_iff, Function.ne_iff]

/-! ### L-lie failure probabilities, Appendix A binomial law, and Theorem 2 -/

/-- Failure probability in the $L$-lie search problem that a random target `T ~ Q` is not uniquely
identifiable by `D ~ R^N`. -/
noncomputable def gammaLieProb {χ τ υ : Type*} [MeasurableSpace χ] [MeasurableSpace τ]
    [DecidableEq υ] (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) (R : Measure χ)
    (L N : ℕ) : ℝ :=
  (Q.prod (Measure.pi (fun _ : Fin N ↦ R))).real
    {P : τ × (Fin N → χ) | ¬ IsUniquelyIdentifiedLLies f Tset P.2 L P.1}

lemma gammaLieProb_def {χ τ υ : Type*} [MeasurableSpace χ] [MeasurableSpace τ] [DecidableEq υ]
    (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) (R : Measure χ) (L N : ℕ) :
    gammaLieProb f Tset Q R L N =
      (Q.prod (Measure.pi (fun _ : Fin N ↦ R))).real
        {P : τ × (Fin N → χ) | ¬ IsUniquelyIdentifiedLLies f Tset P.2 L P.1} := by rfl

/-- Upper bound $\gamma^*(\mathbb{Q}, \mathbb{R}, N)$ for the $L$-lie search problem
(`\label{eq:exist_lies}`). -/
noncomputable def gammaLieStar {χ τ υ : Type*} [MeasurableSpace χ] [MeasurableSpace τ]
    [DecidableEq τ] (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) (R : Measure χ)
    (L N : ℕ) : ℝ :=
  ∑ T₁ ∈ Tset, Q.real {T₁} *
    ∑ T₂ ∈ Tset.erase T₁, ∑ l ∈ Finset.range (2 * L + 1),
      (N.choose l : ℝ) * (collisionProb f R T₁ T₂) ^ (N - l) *
        (1 - collisionProb f R T₁ T₂) ^ l

lemma gammaLieStar_def {χ τ υ : Type*} [MeasurableSpace χ] [MeasurableSpace τ] [DecidableEq τ]
    (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) (R : Measure χ) (L N : ℕ) :
    gammaLieStar f Tset Q R L N =
      ∑ T₁ ∈ Tset, Q.real {T₁} *
        ∑ T₂ ∈ Tset.erase T₁, ∑ l ∈ Finset.range (2 * L + 1),
          (N.choose l : ℝ) * (collisionProb f R T₁ T₂) ^ (N - l) *
            (1 - collisionProb f R T₁ T₂) ^ l := by rfl

private lemma measurableSet_hammingDist_eq {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] [DecidableEq υ] (f : χ → τ → υ) (N : ℕ) (T₁ T₂ : τ) (l : ℕ) :
    MeasurableSet
      {D : Fin N → χ | hammingDist (fun i ↦ f (D i) T₁) (fun i ↦ f (D i) T₂) = l} := by
  classical
  let diffSet : (Fin N → χ) → Finset (Fin N) :=
    fun D ↦ Finset.univ.filter fun i : Fin N ↦ f (D i) T₁ ≠ f (D i) T₂
  let S₁ : Set χ := {X : χ | f X T₁ ≠ f X T₂}
  let S₀ : Set χ := {X : χ | f X T₁ = f X T₂}
  have heq : {D : Fin N → χ | hammingDist (fun i ↦ f (D i) T₁) (fun i ↦ f (D i) T₂) = l} =
      ⋃ A ∈ (Finset.univ : Finset (Fin N)).powersetCard l,
        Set.pi Set.univ (fun i : Fin N ↦ if i ∈ A then S₁ else S₀) := by
    ext D
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, exists_prop, Set.mem_pi, Set.mem_univ, forall_true_left, S₁, S₀]
    constructor
    · intro h
      refine ⟨diffSet D, ?_, fun i ↦ ?_⟩
      · simpa [diffSet, hammingDist] using h
      · by_cases hi : i ∈ diffSet D
        · simp only [hi, ite_true]; exact (Finset.mem_filter.mp hi).2
        · simp only [hi, ite_false]; simpa [diffSet, Finset.mem_filter] using hi
    · rintro ⟨A, hA, hmem⟩
      have hsub : diffSet D = A := by
        ext i
        simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and]
        have hi := hmem i
        by_cases hiA : i ∈ A
        · simp only [hiA, ite_true] at hi; exact iff_of_true hi hiA
        · simp only [hiA, ite_false] at hi; exact iff_of_false (not_not.mpr hi) hiA
      simpa [diffSet, hammingDist, hsub] using hA
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun _ _ ↦
    MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete

private lemma measurableSet_hammingDist_le {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] [DecidableEq τ] [DecidableEq υ] (f : χ → τ → υ) (Tset : Finset τ)
    (K N : ℕ) (T₁ : τ) :
    MeasurableSet {D : Fin N → χ |
      ∃ T₂ ∈ Tset.erase T₁, hammingDist (fun i ↦ f (D i) T₁) (fun i ↦ f (D i) T₂) ≤ K} := by
  have heq : {D : Fin N → χ |
      ∃ T₂ ∈ Tset.erase T₁, hammingDist (fun i ↦ f (D i) T₁) (fun i ↦ f (D i) T₂) ≤ K} =
      ⋃ T₂ ∈ Tset.erase T₁, ⋃ l ∈ Finset.range (K + 1),
        {D : Fin N → χ | hammingDist (fun i ↦ f (D i) T₁) (fun i ↦ f (D i) T₂) = l} := by
    ext D
    simp
  rw [heq]
  exact Finset.measurableSet_biUnion (Tset.erase T₁) fun T₂ _ ↦
    Finset.measurableSet_biUnion (Finset.range (K + 1)) fun l _ ↦
      measurableSet_hammingDist_eq f N T₁ T₂ l

/-- Exact binomial distribution of the Hamming distance $d_H(F_{T_1}, F_{T_2})$ under i.i.d.
random tests `D ~ R^N` (Appendix A). -/
theorem prob_hammingDist_eq {χ τ υ : Type*} [MeasurableSpace χ] [DiscreteMeasurableSpace χ]
    [DecidableEq υ] (f : χ → τ → υ) (R : Measure χ) [IsProbabilityMeasure R]
    (N : ℕ) (T₁ T₂ : τ) (l : ℕ) :
    (Measure.pi (fun _ : Fin N ↦ R)).real
        {D : Fin N → χ | hammingDist (fun i ↦ f (D i) T₁) (fun i ↦ f (D i) T₂) = l} =
      (N.choose l : ℝ) * (collisionProb f R T₁ T₂) ^ (N - l) *
        (1 - collisionProb f R T₁ T₂) ^ l := by
  classical
  let μ : Measure (Fin N → χ) := Measure.pi (fun _ : Fin N ↦ R)
  let diffSet : (Fin N → χ) → Finset (Fin N) :=
    fun D ↦ Finset.univ.filter fun i : Fin N ↦ f (D i) T₁ ≠ f (D i) T₂
  let E : Finset (Fin N) → Set (Fin N → χ) := fun A ↦ {D : Fin N → χ | diffSet D = A}
  let S₁ : Set χ := {X : χ | f X T₁ ≠ f X T₂}
  let S₀ : Set χ := {X : χ | f X T₁ = f X T₂}
  have hEA : ∀ A : Finset (Fin N),
      E A = Set.pi Set.univ (fun i : Fin N ↦ if i ∈ A then S₁ else S₀) := fun A ↦ by
    ext D
    simp only [E, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, diffSet, S₁, S₀]
    constructor
    · intro h i
      by_cases hi : i ∈ A
      · simp only [hi, ite_true]; rw [← h] at hi; exact (Finset.mem_filter.mp hi).2
      · simp only [hi, ite_false]; rw [← h] at hi; simpa [Finset.mem_filter] using hi
    · intro h
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hi := h i
      by_cases hiA : i ∈ A
      · simp only [hiA, ite_true] at hi; exact iff_of_true hi hiA
      · simp only [hiA, ite_false] at hi; exact iff_of_false (not_not.mpr hi) hiA
  have hEvent : {D : Fin N → χ | hammingDist (fun i ↦ f (D i) T₁) (fun i ↦ f (D i) T₂) = l} =
      ⋃ A ∈ (Finset.univ : Finset (Fin N)).powersetCard l, E A := by
    ext D
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, exists_prop, E]
    constructor
    · intro h
      refine ⟨diffSet D, ?_, rfl⟩
      simpa [diffSet, hammingDist] using h
    · rintro ⟨A, hA, rfl⟩
      simpa [diffSet, hammingDist] using hA
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Fin N)).powersetCard l : Set (Finset (Fin N))) E := by
    intro A _ B _ hAB
    change Disjoint (E A) (E B)
    rw [Set.disjoint_left]
    intro D hDA hDB
    exact hAB (hDA.symm.trans hDB)
  have hmeas : ∀ A ∈ (Finset.univ : Finset (Fin N)).powersetCard l, MeasurableSet (E A) :=
    fun A _ ↦ by rw [hEA A]; exact MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete
  have hA_prob : ∀ A ∈ (Finset.univ : Finset (Fin N)).powersetCard l,
      μ.real (E A) = (collisionProb f R T₁ T₂) ^ (N - l) * (1 - collisionProb f R T₁ T₂) ^ l := by
    intro A hA
    have hAcard : A.card = l := (Finset.mem_powersetCard.mp hA).2
    have hS₁_compl : S₁ = S₀ᶜ := rfl
    have hR₁ : R.real S₁ = 1 - collisionProb f R T₁ T₂ := by
      rw [hS₁_compl, probReal_compl_eq_one_sub MeasurableSet.of_discrete, collisionProb_def]
    have hR₀ : R.real S₀ = collisionProb f R T₁ T₂ := (collisionProb_def f R T₁ T₂).symm
    rw [hEA A, measureReal_def, Measure.pi_pi]
    have hprod_toReal : (∏ i : Fin N, R (if i ∈ A then S₁ else S₀)).toReal =
        ∏ i : Fin N, R.real (if i ∈ A then S₁ else S₀) := by
      rw [ENNReal.toReal_prod]
      rfl
    rw [hprod_toReal]
    have hterm : ∀ i : Fin N, R.real (if i ∈ A then S₁ else S₀) =
        if i ∈ A then 1 - collisionProb f R T₁ T₂ else collisionProb f R T₁ T₂ := fun i ↦ by
      split_ifs <;> simp [hR₁, hR₀]
    simp_rw [hterm, Finset.prod_ite, Finset.prod_const]
    have hcard_compl : (Finset.univ.filter (fun i : Fin N ↦ i ∉ A)).card = N - l := by
      have hsub : Finset.univ.filter (fun i : Fin N ↦ i ∉ A) = Finset.univ \ A := by
        ext i; simp
      rw [hsub, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
        Fintype.card_fin, hAcard]
    have hcard_in : (Finset.univ.filter (fun i : Fin N ↦ i ∈ A)).card = l := by
      have hsub : Finset.univ.filter (fun i : Fin N ↦ i ∈ A) = A := by
        ext i; simp
      rw [hsub, hAcard]
    rw [hcard_in, hcard_compl, mul_comm]
  rw [hEvent, measureReal_biUnion_finset hdisj hmeas]
  rw [Finset.sum_congr rfl hA_prob, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma prob_exists_hammingDist_le_bound {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] [DecidableEq τ] [DecidableEq υ]
    (f : χ → τ → υ) (Tset : Finset τ) (R : Measure χ) [IsProbabilityMeasure R]
    (K N : ℕ) (T₁ : τ) :
    (Measure.pi (fun _ : Fin N ↦ R)).real
        {D : Fin N → χ |
          ∃ T₂ ∈ Tset.erase T₁, hammingDist (fun i ↦ f (D i) T₁) (fun i ↦ f (D i) T₂) ≤ K} ≤
      ∑ T₂ ∈ Tset.erase T₁, ∑ l ∈ Finset.range (K + 1),
        (N.choose l : ℝ) * (collisionProb f R T₁ T₂) ^ (N - l) *
          (1 - collisionProb f R T₁ T₂) ^ l := by
  have heq : {D : Fin N → χ |
      ∃ T₂ ∈ Tset.erase T₁, hammingDist (fun i ↦ f (D i) T₁) (fun i ↦ f (D i) T₂) ≤ K} =
      ⋃ T₂ ∈ Tset.erase T₁,
        {D : Fin N → χ | hammingDist (fun i ↦ f (D i) T₁) (fun i ↦ f (D i) T₂) ≤ K} := by
    ext D; simp
  rw [heq]
  refine le_trans (measureReal_biUnion_finset_le (Tset.erase T₁) _) ?_
  refine Finset.sum_le_sum fun T₂ _ ↦ ?_
  have hsplit : {D : Fin N → χ | hammingDist (fun i ↦ f (D i) T₁) (fun i ↦ f (D i) T₂) ≤ K} =
      ⋃ l ∈ Finset.range (K + 1),
        {D : Fin N → χ | hammingDist (fun i ↦ f (D i) T₁) (fun i ↦ f (D i) T₂) = l} := by
    ext D; simp
  rw [hsplit]
  refine le_trans (measureReal_biUnion_finset_le (Finset.range (K + 1)) _) ?_
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [prob_hammingDist_eq]

/-- Upper bound on the $L$-lie failure probability (`\label{th:22}`, `\label{eq:exist_lies}`). -/
theorem gammaLieProb_le_gammaLieStar {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [DecidableEq τ]
    [DecidableEq υ] (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ T ∂Q, T ∈ Tset) (R : Measure χ) [IsProbabilityMeasure R] (L N : ℕ) :
    gammaLieProb f Tset Q R L N ≤ gammaLieStar f Tset Q R L N := by
  have hevent_eq : ∀ T₁ : τ,
      {D : Fin N → χ | ¬ IsUniquelyIdentifiedLLies f Tset D L T₁} =
        {D : Fin N → χ |
          ∃ T₂ ∈ Tset.erase T₁,
            hammingDist (fun i ↦ f (D i) T₁) (fun i ↦ f (D i) T₂) ≤ 2 * L} := fun T₁ ↦ by
    ext D
    simp only [Set.mem_ofPred_eq, isUniquelyIdentifiedLLies_iff_minHammingDist,
      not_forall, not_le, Finset.mem_erase, Nat.lt_succ_iff]
    exact ⟨fun ⟨T₂, hT₂, hne, hle⟩ ↦ ⟨T₂, ⟨hne, hT₂⟩, hle⟩,
      fun ⟨T₂, ⟨hne, hT₂⟩, hle⟩ ↦ ⟨T₂, hT₂, hne, hle⟩⟩
  rw [gammaLieProb_def,
    prod_real_eq_sum_finset Tset Q hQ (Measure.pi (fun _ : Fin N ↦ R))
      {P : τ × (Fin N → χ) | ¬ IsUniquelyIdentifiedLLies f Tset P.2 L P.1}
      (fun T₁ _ ↦ by
        change MeasurableSet {D : Fin N → χ | ¬ IsUniquelyIdentifiedLLies f Tset D L T₁}
        rw [hevent_eq T₁]
        exact measurableSet_hammingDist_le f Tset (2 * L) N T₁),
    gammaLieStar_def]
  refine Finset.sum_le_sum fun T₁ _ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  change (Measure.pi fun _ ↦ R).real {D | ¬ IsUniquelyIdentifiedLLies f Tset D L T₁} ≤ _
  rw [hevent_eq T₁]
  exact prob_exists_hammingDist_le_bound f Tset R (2 * L) N T₁

/-- Uniform specialization of the $L$-lie upper bound (`\label{eq:exist_lies0}`). -/
theorem gammaLieStar_uniform_eq {χ τ υ : Type*} [MeasurableSpace χ] [MeasurableSpace τ]
    [DiscreteMeasurableSpace τ] [LinearOrder τ] (f : χ → τ → υ) (Tset : Finset τ)
    (hne : Tset.Nonempty) (R : Measure χ) (L N : ℕ) :
    gammaLieStar f Tset (Measure.uniformOfFinset Tset) R L N =
      (2 / (Tset.card : ℝ)) *
        ∑ z ∈ Tset.sym2 with ¬ z.IsDiag,
          Sym2.lift ⟨fun T₁ T₂ ↦ ∑ l ∈ Finset.range (2 * L + 1),
            (N.choose l : ℝ) * (collisionProb f R T₁ T₂) ^ (N - l) *
              (1 - collisionProb f R T₁ T₂) ^ l,
            fun T₁ T₂ ↦ by simp only [collisionProb_comm]⟩ z := by
  have hunif : ∀ T₁ ∈ Tset, (Measure.uniformOfFinset Tset).real {T₁} = (Tset.card : ℝ)⁻¹ := by
    intro T₁ hT₁
    rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem hT₁,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [gammaLieStar_def]
  have hsym := sum_erase_symm_eq_two_mul_sym2 Tset
    (fun T₁ T₂ ↦ ∑ l ∈ Finset.range (2 * L + 1),
      (N.choose l : ℝ) * (collisionProb f R T₁ T₂) ^ (N - l) *
        (1 - collisionProb f R T₁ T₂) ^ l)
    (fun T₁ T₂ ↦ by simp only [collisionProb_comm])
  calc
    ∑ T₁ ∈ Tset, (Measure.uniformOfFinset Tset).real {T₁} *
        ∑ T₂ ∈ Tset.erase T₁, ∑ l ∈ Finset.range (2 * L + 1),
          (N.choose l : ℝ) * (collisionProb f R T₁ T₂) ^ (N - l) *
            (1 - collisionProb f R T₁ T₂) ^ l
        = (Tset.card : ℝ)⁻¹ * ∑ T₁ ∈ Tset,
            ∑ T₂ ∈ Tset.erase T₁, ∑ l ∈ Finset.range (2 * L + 1),
              (N.choose l : ℝ) * (collisionProb f R T₁ T₂) ^ (N - l) *
                (1 - collisionProb f R T₁ T₂) ^ l := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T₁ hT₁ ↦ by rw [hunif T₁ hT₁]
    _ = (2 / (Tset.card : ℝ)) *
          ∑ z ∈ Tset.sym2 with ¬ z.IsDiag,
            Sym2.lift ⟨fun T₁ T₂ ↦ ∑ l ∈ Finset.range (2 * L + 1),
              (N.choose l : ℝ) * (collisionProb f R T₁ T₂) ^ (N - l) *
                (1 - collisionProb f R T₁ T₂) ^ l,
              fun T₁ T₂ ↦ by simp only [collisionProb_comm]⟩ z := by
          rw [hsym]
          have hpos : (Tset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
          field_simp [hpos]

/-! ### Erasure-symbol same-value lies (`\label{eq:lie_red0}`) -/

/-- Unique identifiability under at most `L` erasures (`none : Option υ`, representing a fixed
error value outside correct outcomes `some (f X T)`). -/
def IsUniquelyIdentifiedErasureLLies {χ τ υ : Type*} [DecidableEq υ] {N : ℕ} (f : χ → τ → υ)
    (Tset : Finset τ) (D : Fin N → χ) (L : ℕ) (T : τ) : Prop :=
  ∀ Y : Fin N → Option υ,
    (∀ i : Fin N, Y i = some (f (D i) T) ∨ Y i = none) →
    hammingDist Y (fun i ↦ some (f (D i) T)) ≤ L →
    ∀ T' ∈ Tset,
      (∀ i : Fin N, Y i = some (f (D i) T') ∨ Y i = none) →
      hammingDist Y (fun i ↦ some (f (D i) T')) ≤ L → T' = T

/-- When wrong answers take an external erasure value (`none`), unique identifiability holds if and
only if $d_H(F_T, F_{T'}) \ge L + 1$ for every distinct `T' ∈ Tset`. -/
theorem isUniquelyIdentifiedErasureLLies_iff_minHammingDist {χ τ υ : Type*} [DecidableEq υ]
    {N : ℕ} {f : χ → τ → υ} {Tset : Finset τ} {D : Fin N → χ} {L : ℕ} {T : τ} :
    IsUniquelyIdentifiedErasureLLies f Tset D L T ↔
      ∀ T' ∈ Tset, T' ≠ T →
        L + 1 ≤ hammingDist (fun i ↦ f (D i) T) (fun i ↦ f (D i) T') := by
  classical
  constructor
  · intro hId T' hT' hne
    by_contra! hlt
    let Y : Fin N → Option υ := fun i ↦
      if f (D i) T = f (D i) T' then some (f (D i) T) else none
    have hY_T : ∀ i : Fin N, Y i = some (f (D i) T) ∨ Y i = none := fun i ↦ by
      dsimp only [Y]; split_ifs <;> simp
    have hY_T' : ∀ i : Fin N, Y i = some (f (D i) T') ∨ Y i = none := fun i ↦ by
      dsimp only [Y]; split_ifs with h <;> simp [h]
    have hdist_T : hammingDist Y (fun i ↦ some (f (D i) T)) ≤ L := by
      have heq : (Finset.univ.filter fun i : Fin N ↦ Y i ≠ some (f (D i) T)) =
          Finset.univ.filter fun i : Fin N ↦ f (D i) T ≠ f (D i) T' := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Y]
        split_ifs with h <;> simp [h]
      have hhd : hammingDist Y (fun i ↦ some (f (D i) T)) =
          hammingDist (fun i ↦ f (D i) T) (fun i ↦ f (D i) T') := by
        simp [hammingDist, heq]
      omega
    have hdist_T' : hammingDist Y (fun i ↦ some (f (D i) T')) ≤ L := by
      have heq : (Finset.univ.filter fun i : Fin N ↦ Y i ≠ some (f (D i) T')) =
          Finset.univ.filter fun i : Fin N ↦ f (D i) T ≠ f (D i) T' := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Y]
        split_ifs with h <;> simp [h]
      have hhd : hammingDist Y (fun i ↦ some (f (D i) T')) =
          hammingDist (fun i ↦ f (D i) T) (fun i ↦ f (D i) T') := by
        simp [hammingDist, heq]
      omega
    exact hne (hId Y hY_T hdist_T T' hT' hY_T' hdist_T')
  · intro hDist Y _ hdist_T T' hT' hY_T' _
    by_contra hne
    have hL1 := hDist T' hT' hne
    have hsub : (Finset.univ.filter fun i : Fin N ↦ f (D i) T ≠ f (D i) T') ⊆
        Finset.univ.filter fun i : Fin N ↦ Y i ≠ some (f (D i) T) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, fun hEq ↦ ?_⟩
      rcases hY_T' i with hEq' | hNone
      · rw [hEq] at hEq'
        exact hi.2 (Option.some.inj hEq')
      · rw [hEq] at hNone
        simp at hNone
    have hle : hammingDist (fun i ↦ f (D i) T) (fun i ↦ f (D i) T') ≤
        hammingDist Y (fun i ↦ some (f (D i) T)) := by
      simpa [hammingDist] using Finset.card_le_card hsub
    omega

/-- Failure probability in the erasure-lie search problem. -/
noncomputable def gammaErasureLieProb {χ τ υ : Type*} [MeasurableSpace χ] [MeasurableSpace τ]
    [DecidableEq υ] (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) (R : Measure χ)
    (L N : ℕ) : ℝ :=
  (Q.prod (Measure.pi (fun _ : Fin N ↦ R))).real
    {P : τ × (Fin N → χ) | ¬ IsUniquelyIdentifiedErasureLLies f Tset P.2 L P.1}

lemma gammaErasureLieProb_def {χ τ υ : Type*} [MeasurableSpace χ] [MeasurableSpace τ]
    [DecidableEq υ] (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) (R : Measure χ)
    (L N : ℕ) :
    gammaErasureLieProb f Tset Q R L N =
      (Q.prod (Measure.pi (fun _ : Fin N ↦ R))).real
        {P : τ × (Fin N → χ) | ¬ IsUniquelyIdentifiedErasureLLies f Tset P.2 L P.1} := by rfl

/-- Reduced upper bound $\gamma^*(\mathbb{Q}, \mathbb{R}, N)$ of `\eqref{eq:lie_red0}` summing over
`0 ≤ l ≤ L`. -/
noncomputable def gammaErasureLieStar {χ τ υ : Type*} [MeasurableSpace χ] [MeasurableSpace τ]
    [DecidableEq τ] (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) (R : Measure χ)
    (L N : ℕ) : ℝ :=
  ∑ T₁ ∈ Tset, Q.real {T₁} *
    ∑ T₂ ∈ Tset.erase T₁, ∑ l ∈ Finset.range (L + 1),
      (N.choose l : ℝ) * (collisionProb f R T₁ T₂) ^ (N - l) *
        (1 - collisionProb f R T₁ T₂) ^ l

lemma gammaErasureLieStar_def {χ τ υ : Type*} [MeasurableSpace χ] [MeasurableSpace τ]
    [DecidableEq τ] (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) (R : Measure χ)
    (L N : ℕ) :
    gammaErasureLieStar f Tset Q R L N =
      ∑ T₁ ∈ Tset, Q.real {T₁} *
        ∑ T₂ ∈ Tset.erase T₁, ∑ l ∈ Finset.range (L + 1),
          (N.choose l : ℝ) * (collisionProb f R T₁ T₂) ^ (N - l) *
            (1 - collisionProb f R T₁ T₂) ^ l := by rfl

/-- Upper bound `\eqref{eq:lie_red0}` holds for the erasure-lie search problem where the error
symbol lies outside correct test outcomes. -/
theorem gammaErasureLieProb_le_gammaErasureLieStar {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [DecidableEq τ]
    [DecidableEq υ] (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ T ∂Q, T ∈ Tset) (R : Measure χ) [IsProbabilityMeasure R] (L N : ℕ) :
    gammaErasureLieProb f Tset Q R L N ≤ gammaErasureLieStar f Tset Q R L N := by
  have hevent_eq : ∀ T₁ : τ,
      {D : Fin N → χ | ¬ IsUniquelyIdentifiedErasureLLies f Tset D L T₁} =
        {D : Fin N → χ |
          ∃ T₂ ∈ Tset.erase T₁,
            hammingDist (fun i ↦ f (D i) T₁) (fun i ↦ f (D i) T₂) ≤ L} := fun T₁ ↦ by
    ext D
    simp only [Set.mem_ofPred_eq, isUniquelyIdentifiedErasureLLies_iff_minHammingDist,
      not_forall, not_le, Finset.mem_erase, Nat.lt_succ_iff]
    exact ⟨fun ⟨T₂, hT₂, hne, hle⟩ ↦ ⟨T₂, ⟨hne, hT₂⟩, hle⟩,
      fun ⟨T₂, ⟨hne, hT₂⟩, hle⟩ ↦ ⟨T₂, hT₂, hne, hle⟩⟩
  rw [gammaErasureLieProb_def,
    prod_real_eq_sum_finset Tset Q hQ (Measure.pi (fun _ : Fin N ↦ R))
      {P : τ × (Fin N → χ) | ¬ IsUniquelyIdentifiedErasureLLies f Tset P.2 L P.1}
      (fun T₁ _ ↦ by
        change MeasurableSet {D : Fin N → χ | ¬ IsUniquelyIdentifiedErasureLLies f Tset D L T₁}
        rw [hevent_eq T₁]
        exact measurableSet_hammingDist_le f Tset L N T₁),
    gammaErasureLieStar_def]
  refine Finset.sum_le_sum fun T₁ _ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  change (Measure.pi fun _ ↦ R).real {D | ¬ IsUniquelyIdentifiedErasureLLies f Tset D L T₁} ≤ _
  rw [hevent_eq T₁]
  exact prob_exists_hammingDist_le_bound f Tset R L N T₁

/-! ### Deterministic exact-recovery existence thresholds `N_0` and `N_{0,L}` -/

/-- Exact-recovery threshold length $N_0$ of `\eqref{eq:N_0}`. -/
noncomputable def exactThresholdN {χ τ υ : Type*} [MeasurableSpace χ] [LinearOrder τ]
    (f : χ → τ → υ) (Tset : Finset τ) (R : Measure χ) : ℕ :=
  sInf {N : ℕ | 1 ≤ N ∧
    ∑ z ∈ Tset.sym2 with ¬ z.IsDiag,
      Sym2.lift ⟨fun T₁ T₂ ↦ (collisionProb f R T₁ T₂) ^ N,
        fun T₁ T₂ ↦ by dsimp only; rw [collisionProb_comm]⟩ z < 1}

lemma exactThresholdN_def {χ τ υ : Type*} [MeasurableSpace χ] [LinearOrder τ]
    (f : χ → τ → υ) (Tset : Finset τ) (R : Measure χ) :
    exactThresholdN f Tset R =
      sInf {N : ℕ | 1 ≤ N ∧
        ∑ z ∈ Tset.sym2 with ¬ z.IsDiag,
          Sym2.lift ⟨fun T₁ T₂ ↦ (collisionProb f R T₁ T₂) ^ N,
            fun T₁ T₂ ↦ by dsimp only; rw [collisionProb_comm]⟩ z < 1} := by rfl

/-- Section 2.4 observation (line 729): when `Q` is uniform on a nonempty `Tset` and
`γ = 2 / |Tset|`, the weak-recovery threshold $N_\gamma$ coincides with $N_0$. -/
theorem thresholdN_uniform_two_div_card_eq_exactThresholdN {χ τ υ : Type*} [MeasurableSpace χ]
    [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [LinearOrder τ]
    (f : χ → τ → υ) (Tset : Finset τ) (hne : Tset.Nonempty) (R : Measure χ) :
    thresholdN (gammaStar f Tset (Measure.uniformOfFinset Tset) R) (2 / (Tset.card : ℝ)) =
      exactThresholdN f Tset R := by
  rw [thresholdN_def, exactThresholdN_def]
  congr 1
  ext N
  simp only [Set.mem_ofPred_eq, gammaStar_uniform_eq f Tset hne R N]
  have hpos : (0 : ℝ) < 2 / (Tset.card : ℝ) := by
    have hcard : (0 : ℝ) < (Tset.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    positivity
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Exact-recovery existence bound (`\label{eq:N_0}`): if the sum of $p_{ij}^N$ over all
unordered pairs of distinct targets in `Tset` is strictly less than `1`, there exists a
deterministic `N`-point design in `Dset` separating every pair of distinct targets in `Tset`. -/
theorem exists_exact_design_of_sum_lt_one {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] [LinearOrder τ]
    {f : χ → τ → υ} {Tset : Finset τ} {Dset : Finset χ} {R : Measure χ}
    [IsProbabilityMeasure R] (hR : R (Dset : Set χ)ᶜ = 0) {N : ℕ}
    (hlt : ∑ z ∈ Tset.sym2 with ¬ z.IsDiag,
      Sym2.lift ⟨fun T₁ T₂ ↦ (collisionProb f R T₁ T₂) ^ N,
        fun T₁ T₂ ↦ by dsimp only; rw [collisionProb_comm]⟩ z < 1) :
    ∃ D : Fin N → χ, (∀ i : Fin N, D i ∈ Dset) ∧ DesignSeparatesAll f Tset D := by
  classical
  let μ : Measure (Fin N → χ) := Measure.pi (fun _ : Fin N ↦ R)
  let bad : Set (Fin N → χ) :=
    ⋃ z ∈ Tset.sym2.filter (fun z ↦ ¬ z.IsDiag),
      Sym2.lift ⟨fun T₁ T₂ ↦ {D : Fin N → χ | ∀ i : Fin N, f (D i) T₁ = f (D i) T₂},
        fun T₁ T₂ ↦ by ext D; simp only [Set.mem_ofPred_eq, eq_comm]⟩ z
  have hbad_lt : μ.real bad < 1 := by
    refine lt_of_le_of_lt (measureReal_biUnion_finset_le _ _) ?_
    refine lt_of_le_of_lt (Finset.sum_le_sum fun z _ ↦ ?_) hlt
    induction z using Sym2.ind with
    | _ T₁ T₂ =>
      simp only [Sym2.lift_mk]
      rw [measureReal_pi_forall_eq]
  have hdesigns : μ.real (Fintype.piFinset (fun _ : Fin N ↦ Dset) : Set (Fin N → χ)) = 1 :=
    measureReal_eq_one_of_ae_mem (ae_mem_pi_finset Dset R hR N)
  have hnonempty :
      ((Fintype.piFinset (fun _ : Fin N ↦ Dset) : Set (Fin N → χ)) \ bad).Nonempty := by
    by_contra hEmp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hEmp
    have hle := measureReal_mono (μ := μ) hEmp (measure_ne_top μ bad)
    linarith
  obtain ⟨D, hD_mem, hD_good⟩ := hnonempty
  refine ⟨D, Fintype.mem_piFinset.mp hD_mem, ?_⟩
  rw [designSeparatesAll_def]
  intro T₁ hT₁ T₂ hT₂ hne
  by_contra! hEq
  apply hD_good
  refine Set.mem_iUnion.mpr ⟨s(T₁, T₂), Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
  · simp [Finset.mem_filter, hT₁, hT₂, hne]
  · simpa [Sym2.lift_mk] using hEq

/-- Existence of a deterministic exact-recovery `N`-point design in `Dset` for every
`N ≥ exactThresholdN f Tset R`. -/
theorem exists_exact_design_of_ge_exactThresholdN {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] [LinearOrder τ]
    {f : χ → τ → υ} {Tset : Finset τ} {Dset : Finset χ} {R : Measure χ}
    [IsProbabilityMeasure R] (hR : R (Dset : Set χ)ᶜ = 0)
    (hne : ∃ N : ℕ, 1 ≤ N ∧
      ∑ z ∈ Tset.sym2 with ¬ z.IsDiag,
        Sym2.lift ⟨fun T₁ T₂ ↦ (collisionProb f R T₁ T₂) ^ N,
          fun T₁ T₂ ↦ by dsimp only; rw [collisionProb_comm]⟩ z < 1) :
    ∀ N ≥ exactThresholdN f Tset R,
      ∃ D : Fin N → χ, (∀ i : Fin N, D i ∈ Dset) ∧ DesignSeparatesAll f Tset D := by
  intro N hN
  have hspec := Nat.sInf_mem
    (s := {N : ℕ | 1 ≤ N ∧
      ∑ z ∈ Tset.sym2 with ¬ z.IsDiag,
        Sym2.lift ⟨fun T₁ T₂ ↦ (collisionProb f R T₁ T₂) ^ N,
          fun T₁ T₂ ↦ by dsimp only; rw [collisionProb_comm]⟩ z < 1})
    hne
  change 1 ≤ exactThresholdN f Tset R ∧
    ∑ z ∈ Tset.sym2 with ¬ z.IsDiag,
      Sym2.lift ⟨fun T₁ T₂ ↦ (collisionProb f R T₁ T₂) ^ exactThresholdN f Tset R,
        fun T₁ T₂ ↦ by dsimp only; rw [collisionProb_comm]⟩ z < 1 at hspec
  obtain ⟨D₀, hD₀_mem, hD₀_sep⟩ := exists_exact_design_of_sum_lt_one hR hspec.2
  obtain ⟨x₀, hx₀⟩ : Dset.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have : R Set.univ = 0 := by
      have hsub : (Set.univ : Set χ) = (Dset : Set χ)ᶜ := by simp [hEmp]
      rw [hsub, hR]
    simp at this
  let D : Fin N → χ :=
    fun i ↦ if hi : i.val < exactThresholdN f Tset R then D₀ ⟨i.val, hi⟩ else x₀
  refine ⟨D, fun i ↦ ?_, designSeparatesAll_mono hN ?_⟩
  · dsimp only [D]
    split_ifs with hi
    · exact hD₀_mem ⟨i.val, hi⟩
    · exact hx₀
  · have heq : (fun i : Fin (exactThresholdN f Tset R) ↦ D (Fin.castLE hN i)) = D₀ := by
      ext i
      simp [D, i.isLt]
    rw [heq]
    exact hD₀_sep

/-- Exact-recovery threshold length $N_{0,L}$ with up to `L` lies (`\label{eq:N_0L}`). -/
noncomputable def exactLiesThresholdN {χ τ υ : Type*} [MeasurableSpace χ] [LinearOrder τ]
    (f : χ → τ → υ) (Tset : Finset τ) (R : Measure χ) (L : ℕ) : ℕ :=
  sInf {N : ℕ | 2 * L ≤ N ∧
    ∑ z ∈ Tset.sym2 with ¬ z.IsDiag,
      Sym2.lift ⟨fun T₁ T₂ ↦ ∑ l ∈ Finset.range (2 * L + 1),
        (N.choose l : ℝ) * (collisionProb f R T₁ T₂) ^ (N - l) *
          (1 - collisionProb f R T₁ T₂) ^ l,
        fun T₁ T₂ ↦ by simp only [collisionProb_comm]⟩ z < 1}

lemma exactLiesThresholdN_def {χ τ υ : Type*} [MeasurableSpace χ] [LinearOrder τ]
    (f : χ → τ → υ) (Tset : Finset τ) (R : Measure χ) (L : ℕ) :
    exactLiesThresholdN f Tset R L =
      sInf {N : ℕ | 2 * L ≤ N ∧
        ∑ z ∈ Tset.sym2 with ¬ z.IsDiag,
          Sym2.lift ⟨fun T₁ T₂ ↦ ∑ l ∈ Finset.range (2 * L + 1),
            (N.choose l : ℝ) * (collisionProb f R T₁ T₂) ^ (N - l) *
              (1 - collisionProb f R T₁ T₂) ^ l,
            fun T₁ T₂ ↦ by simp only [collisionProb_comm]⟩ z < 1} := by rfl

/-- Exact-recovery existence bound with up to `L` lies (`\label{eq:N_0L}`). -/
theorem exists_exact_lies_design_of_sum_lt_one {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] [DecidableEq υ] [LinearOrder τ]
    {f : χ → τ → υ} {Tset : Finset τ} {Dset : Finset χ} {R : Measure χ}
    [IsProbabilityMeasure R] (hR : R (Dset : Set χ)ᶜ = 0) {L N : ℕ}
    (hlt : ∑ z ∈ Tset.sym2 with ¬ z.IsDiag,
      Sym2.lift ⟨fun T₁ T₂ ↦ ∑ l ∈ Finset.range (2 * L + 1),
        (N.choose l : ℝ) * (collisionProb f R T₁ T₂) ^ (N - l) *
          (1 - collisionProb f R T₁ T₂) ^ l,
        fun T₁ T₂ ↦ by simp only [collisionProb_comm]⟩ z < 1) :
    ∃ D : Fin N → χ, (∀ i : Fin N, D i ∈ Dset) ∧
      ∀ T ∈ Tset, IsUniquelyIdentifiedLLies f Tset D L T := by
  classical
  let μ : Measure (Fin N → χ) := Measure.pi (fun _ : Fin N ↦ R)
  let pairBad : τ → τ → Set (Fin N → χ) := fun T₁ T₂ ↦
    {D : Fin N → χ | hammingDist (fun i ↦ f (D i) T₁) (fun i ↦ f (D i) T₂) ≤ 2 * L}
  have hsym_bad : ∀ T₁ T₂, pairBad T₁ T₂ = pairBad T₂ T₁ := fun T₁ T₂ ↦ by
    ext D; simp [pairBad, hammingDist_comm]
  let bad : Set (Fin N → χ) :=
    ⋃ z ∈ Tset.sym2.filter (fun z ↦ ¬ z.IsDiag), Sym2.lift ⟨pairBad, hsym_bad⟩ z
  have hbad_lt : μ.real bad < 1 := by
    refine lt_of_le_of_lt (measureReal_biUnion_finset_le _ _) ?_
    refine lt_of_le_of_lt (Finset.sum_le_sum fun z _ ↦ ?_) hlt
    induction z using Sym2.ind with
    | _ T₁ T₂ =>
      simp only [Sym2.lift_mk, pairBad]
      have hsplit : {D : Fin N → χ |
          hammingDist (fun i ↦ f (D i) T₁) (fun i ↦ f (D i) T₂) ≤ 2 * L} =
          ⋃ l ∈ Finset.range (2 * L + 1),
            {D : Fin N → χ | hammingDist (fun i ↦ f (D i) T₁) (fun i ↦ f (D i) T₂) = l} := by
        ext D; simp
      rw [hsplit]
      refine le_trans (measureReal_biUnion_finset_le (Finset.range (2 * L + 1)) _) ?_
      refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [prob_hammingDist_eq]
  have hdesigns : μ.real (Fintype.piFinset (fun _ : Fin N ↦ Dset) : Set (Fin N → χ)) = 1 :=
    measureReal_eq_one_of_ae_mem (ae_mem_pi_finset Dset R hR N)
  have hnonempty :
      ((Fintype.piFinset (fun _ : Fin N ↦ Dset) : Set (Fin N → χ)) \ bad).Nonempty := by
    by_contra hEmp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hEmp
    have hle := measureReal_mono (μ := μ) hEmp (measure_ne_top μ bad)
    linarith
  obtain ⟨D, hD_mem, hD_good⟩ := hnonempty
  refine ⟨D, Fintype.mem_piFinset.mp hD_mem, fun T₁ hT₁ ↦ ?_⟩
  rw [isUniquelyIdentifiedLLies_iff_minHammingDist]
  intro T₂ hT₂ hne
  by_contra! hle
  apply hD_good
  refine Set.mem_iUnion.mpr ⟨s(T₁, T₂), Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
  · simp [Finset.mem_filter, hT₁, hT₂, hne.symm]
  · simp only [Sym2.lift_mk, pairBad, Set.mem_ofPred_eq]
    omega

/-- Existence of a deterministic `L`-lie exact-recovery `N`-point design in `Dset` for every
`N ≥ exactLiesThresholdN f Tset R L`. -/
theorem exists_exact_lies_design_of_ge_exactLiesThresholdN {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] [DecidableEq υ] [LinearOrder τ]
    {f : χ → τ → υ} {Tset : Finset τ} {Dset : Finset χ} {R : Measure χ}
    [IsProbabilityMeasure R] (hR : R (Dset : Set χ)ᶜ = 0) {L : ℕ}
    (hne : ∃ N : ℕ, 2 * L ≤ N ∧
      ∑ z ∈ Tset.sym2 with ¬ z.IsDiag,
        Sym2.lift ⟨fun T₁ T₂ ↦ ∑ l ∈ Finset.range (2 * L + 1),
          (N.choose l : ℝ) * (collisionProb f R T₁ T₂) ^ (N - l) *
            (1 - collisionProb f R T₁ T₂) ^ l,
          fun T₁ T₂ ↦ by simp only [collisionProb_comm]⟩ z < 1) :
    ∀ N ≥ exactLiesThresholdN f Tset R L,
      ∃ D : Fin N → χ, (∀ i : Fin N, D i ∈ Dset) ∧
        ∀ T ∈ Tset, IsUniquelyIdentifiedLLies f Tset D L T := by
  intro N hN
  have hspec := Nat.sInf_mem
    (s := {N : ℕ | 2 * L ≤ N ∧
      ∑ z ∈ Tset.sym2 with ¬ z.IsDiag,
        Sym2.lift ⟨fun T₁ T₂ ↦ ∑ l ∈ Finset.range (2 * L + 1),
          (N.choose l : ℝ) * (collisionProb f R T₁ T₂) ^ (N - l) *
            (1 - collisionProb f R T₁ T₂) ^ l,
          fun T₁ T₂ ↦ by simp only [collisionProb_comm]⟩ z < 1})
    hne
  change 2 * L ≤ exactLiesThresholdN f Tset R L ∧
    ∑ z ∈ Tset.sym2 with ¬ z.IsDiag,
      Sym2.lift ⟨fun T₁ T₂ ↦ ∑ l ∈ Finset.range (2 * L + 1),
        ((exactLiesThresholdN f Tset R L).choose l : ℝ) * (collisionProb f R T₁ T₂) ^
            (exactLiesThresholdN f Tset R L - l) *
          (1 - collisionProb f R T₁ T₂) ^ l,
        fun T₁ T₂ ↦ by simp only [collisionProb_comm]⟩ z < 1 at hspec
  obtain ⟨D₀, hD₀_mem, hD₀_id⟩ := exists_exact_lies_design_of_sum_lt_one hR hspec.2
  obtain ⟨x₀, hx₀⟩ : Dset.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have : R Set.univ = 0 := by
      have hsub : (Set.univ : Set χ) = (Dset : Set χ)ᶜ := by simp [hEmp]
      rw [hsub, hR]
    simp at this
  let D : Fin N → χ :=
    fun i ↦ if hi : i.val < exactLiesThresholdN f Tset R L then D₀ ⟨i.val, hi⟩ else x₀
  refine ⟨D, fun i ↦ ?_, fun T hT ↦ isUniquelyIdentifiedLLies_mono hN ?_⟩
  · dsimp only [D]
    split_ifs with hi
    · exact hD₀_mem ⟨i.val, hi⟩
    · exact hx₀
  · have heq : (fun i : Fin (exactLiesThresholdN f Tset R L) ↦ D (Fin.castLE hN i)) = D₀ := by
      ext i
      simp [D, i.isLt]
    rw [heq]
    exact hD₀_id T hT

/-- Intended-domain joint non-vacuity check: the 4-item binary group testing problem on
$\mathcal{P}_4^2$ with constant-weight design $\mathcal{P}_4^2$ is solvable, the uniform
distributions satisfy all probability assumptions, and both the noiseless and $L$-lie union bounds
apply non-trivially. -/
theorem nonVacuity_fourItem_binary :
    let Tset := subsetsOfCard 4 2
    let Q := Measure.uniformOfFinset Tset
    IsProbabilityMeasure Q ∧
      IsSolvableSearch (binaryTestFun (n := 4)) Tset Tset ∧
      (∀ᵐ T ∂Q, T ∈ Tset) ∧
      gammaProb (binaryTestFun (n := 4)) Tset Q Q 1 ≤
        gammaStar (binaryTestFun (n := 4)) Tset Q Q 1 ∧
      gammaLieProb (binaryTestFun (n := 4)) Tset Q Q 1 3 ≤
        gammaLieStar (binaryTestFun (n := 4)) Tset Q Q 1 3 := by
  intro Tset Q
  have hprob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_uniformOfFinset (subsetsOfCard_nonempty (by norm_num))
  have hae : ∀ᵐ T ∂Q, T ∈ Tset :=
    ae_mem_uniformOfFinset (subsetsOfCard_nonempty (by norm_num))
  refine ⟨hprob, ?_, hae, gammaProb_le_gammaStar _ Tset Q hae Q 1,
    gammaLieProb_le_gammaLieStar _ Tset Q hae Q 1 3⟩
  rw [isSolvableSearch_iff]
  intro T₁ hT₁ T₂ hT₂ hne
  exact exists_mem_subsetsOfCard_binaryTestFun_ne_of_mem_subsetsOfCard (by norm_num) (by norm_num)
    hT₁ hT₂ hne

end Papers.arxiv_2101_06130
