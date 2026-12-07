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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Sym.Sym2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Uniform
public import «Papers».arxiv_2101_06130.SetFamilies

import Mathlib.Algebra.BigOperators.Sym
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Noiseless Discrete Search Bounds and Probabilistic Design Existence

This module formalizes the noiseless general discrete search model $\{\mathcal{T}, \mathcal{D}, f,
\mathcal{Y}\}$, separation probabilities under product random designs, threshold lengths $N_\gamma$,
probabilistic-method design existence, and the union-bound upper estimate $\gamma^*(\mathbb{Q},
\mathbb{R}, N)$ (Sections 2.1, 2.2, and 2.4 weak recovery).

## Main declarations

- `Papers.«arxiv-2101.06130».SeparatesPair`, `Papers.«arxiv-2101.06130».DesignSeparates`,
  `Papers.«arxiv-2101.06130».DesignSeparatesAll`, `Papers.«arxiv-2101.06130».IsSolvableSearch`:
  deterministic single-test, single-target, all-pairs, and family-level separation predicates.
- `Papers.«arxiv-2101.06130».collisionProb`, `Papers.«arxiv-2101.06130».gammaProb`,
  `Papers.«arxiv-2101.06130».gammaStar`, `Papers.«arxiv-2101.06130».thresholdN`:
  pairwise collision probabilities $p_{ij}$, failure probability
  $\gamma(\mathbb{Q}, \mathbb{R}, N)$,
  union-bound estimate $\gamma^*(\mathbb{Q}, \mathbb{R}, N)$, and threshold design size $N_\gamma$.
- `Papers.«arxiv-2101.06130».lemma1_seq_thresholdN`,
  `Papers.«arxiv-2101.06130».gammaProb_lt_of_ge_thresholdN`,
  `Papers.«arxiv-2101.06130».exists_design_le_gammaProb`,
  `Papers.«arxiv-2101.06130».exists_weak_recovery_of_ge_thresholdN`:
  threshold monotonicity and probabilistic-method existence of deterministic weak-recovery designs.
- `Papers.«arxiv-2101.06130».gammaProb_le_gammaStar`,
  `Papers.«arxiv-2101.06130».gammaProb_le_gammaStar_min`,
  `Papers.«arxiv-2101.06130».gammaStar_uniform_eq`:
  union-bound theorem, min-capped refinement, and uniform-prior simplification.

## Source correspondence

Corresponds to `arXiv:2101.06130v2` (`Group-testing-revision-submission-second.tex`):
- Section 2.1 (`\label{sec:2.1}`), `\label{weak_solution}`, Lemma 1 (`\label{eq:N_gamma}`),
  Remark 1 (`\label{rem1}`) — `DesignSeparates`, `gammaProb`, `thresholdN`,
  `lemma1_seq_thresholdN`, `gammaProb_lt_of_ge_thresholdN`, `exists_design_le_gammaProb`.
- Section 2.2 (`\label{sec:2.2}`), `\label{eq:pij}`, Theorem 1 (`\label{th:sec2.2}`,
  `\label{new_weak}`), `\label{eq:missing}` — `collisionProb`, `gammaStar`,
  `gammaProb_le_gammaStar`, `gammaProb_le_gammaStar_min`, `gammaStar_uniform_eq`.
- Section 2.4 (`\label{sec:exist}`), `\label{eq:exist_g}` — `exists_weak_recovery_of_ge_thresholdN`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_06130

open MeasureTheory
open scoped ENNReal

/-! ### Deterministic discrete search predicates -/

/-- A single test `X` separates targets `T₁` and `T₂` under observation function `f` when
`f X T₁ ≠ f X T₂`. -/
def SeparatesPair {χ τ υ : Type*} (f : χ → τ → υ) (X : χ) (T₁ T₂ : τ) : Prop :=
  f X T₁ ≠ f X T₂

lemma separatesPair_def {χ τ υ : Type*} (f : χ → τ → υ) (X : χ) (T₁ T₂ : τ) :
    SeparatesPair f X T₁ T₂ = (f X T₁ ≠ f X T₂) := by rfl

@[simp, grind =]
lemma separatesPair_iff {χ τ υ : Type*} {f : χ → τ → υ} {X : χ} {T₁ T₂ : τ} :
    SeparatesPair f X T₁ T₂ ↔ f X T₁ ≠ f X T₂ := by exact Iff.rfl

/-- An `N`-point test design `D : Fin N → χ` separates target `T` within `Tset` if every
distinct target `T' ∈ Tset` differs from `T` on at least one test in `D`. -/
def DesignSeparates {χ τ υ : Type*} {N : ℕ} (f : χ → τ → υ) (Tset : Finset τ)
    (D : Fin N → χ) (T : τ) : Prop :=
  ∀ T' ∈ Tset, T' ≠ T → ∃ i : Fin N, f (D i) T ≠ f (D i) T'

lemma designSeparates_def {χ τ υ : Type*} {N : ℕ} (f : χ → τ → υ) (Tset : Finset τ)
    (D : Fin N → χ) (T : τ) :
    DesignSeparates f Tset D T =
      (∀ T' ∈ Tset, T' ≠ T → ∃ i : Fin N, f (D i) T ≠ f (D i) T') := by rfl

@[simp, grind =]
lemma designSeparates_iff {χ τ υ : Type*} {N : ℕ} {f : χ → τ → υ} {Tset : Finset τ}
    {D : Fin N → χ} {T : τ} :
    DesignSeparates f Tset D T ↔
      ∀ T' ∈ Tset, T' ≠ T → ∃ i : Fin N, f (D i) T ≠ f (D i) T' := by exact Iff.rfl

/-- An `N`-point design `D` separates all pairs of distinct targets in `Tset` (exact recovery). -/
def DesignSeparatesAll {χ τ υ : Type*} {N : ℕ} (f : χ → τ → υ) (Tset : Finset τ)
    (D : Fin N → χ) : Prop :=
  ∀ T ∈ Tset, ∀ T' ∈ Tset, T ≠ T' → ∃ i : Fin N, f (D i) T ≠ f (D i) T'

lemma designSeparatesAll_def {χ τ υ : Type*} {N : ℕ} (f : χ → τ → υ) (Tset : Finset τ)
    (D : Fin N → χ) :
    DesignSeparatesAll f Tset D =
      (∀ T ∈ Tset, ∀ T' ∈ Tset, T ≠ T' → ∃ i : Fin N, f (D i) T ≠ f (D i) T') := by rfl

@[simp, grind =]
lemma designSeparatesAll_iff {χ τ υ : Type*} {N : ℕ} {f : χ → τ → υ} {Tset : Finset τ}
    {D : Fin N → χ} :
    DesignSeparatesAll f Tset D ↔ ∀ T ∈ Tset, DesignSeparates f Tset D T := by
  simp only [designSeparatesAll_def, designSeparates_def]
  exact ⟨fun h T hT T' hT' hne ↦ h T hT T' hT' hne.symm,
    fun h T hT T' hT' hne ↦ h T hT T' hT' hne.symm⟩

/-- A discrete search problem `{Tset, Dset, f}` is solvable when every pair of distinct targets in
`Tset` is separated by at least one test in `Dset`. -/
def IsSolvableSearch {χ τ υ : Type*} (f : χ → τ → υ) (Dset : Finset χ)
    (Tset : Finset τ) : Prop :=
  ∀ T₁ ∈ Tset, ∀ T₂ ∈ Tset, T₁ ≠ T₂ → ∃ X ∈ Dset, f X T₁ ≠ f X T₂

lemma isSolvableSearch_def {χ τ υ : Type*} (f : χ → τ → υ) (Dset : Finset χ)
    (Tset : Finset τ) :
    IsSolvableSearch f Dset Tset =
      (∀ T₁ ∈ Tset, ∀ T₂ ∈ Tset, T₁ ≠ T₂ → ∃ X ∈ Dset, f X T₁ ≠ f X T₂) := by rfl

@[simp, grind =]
lemma isSolvableSearch_iff {χ τ υ : Type*} {f : χ → τ → υ} {Dset : Finset χ}
    {Tset : Finset τ} :
    IsSolvableSearch f Dset Tset ↔
      ∀ T₁ ∈ Tset, ∀ T₂ ∈ Tset, T₁ ≠ T₂ → ∃ X ∈ Dset, f X T₁ ≠ f X T₂ := by exact Iff.rfl

lemma designSeparates_mono {χ τ υ : Type*} {f : χ → τ → υ} {Tset : Finset τ}
    {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂) {D : Fin N₂ → χ} {T : τ}
    (hsep : DesignSeparates f Tset (fun i : Fin N₁ ↦ D (Fin.castLE hle i)) T) :
    DesignSeparates f Tset D T := by
  intro T' hT' hne
  obtain ⟨i, hi⟩ := hsep T' hT' hne
  exact ⟨Fin.castLE hle i, hi⟩

lemma designSeparatesAll_mono {χ τ υ : Type*} {f : χ → τ → υ} {Tset : Finset τ}
    {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂) {D : Fin N₂ → χ}
    (hsep : DesignSeparatesAll f Tset (fun i : Fin N₁ ↦ D (Fin.castLE hle i))) :
    DesignSeparatesAll f Tset D := by
  intro T hT T' hT' hne
  obtain ⟨i, hi⟩ := hsep T hT T' hT' hne
  exact ⟨Fin.castLE hle i, hi⟩

/-! ### Random designs, collision probabilities, Lemma 1, Remark 1, and Theorem 1 -/

section Probability

/-- Pairwise collision probability $p_{ij} = \Pr_{\mathbb{R}}\{f(X, T_1) = f(X, T_2)\}$ under a
random test $X \sim R$. -/
noncomputable def collisionProb {χ τ υ : Type*} [MeasurableSpace χ] (f : χ → τ → υ)
    (R : Measure χ) (T₁ T₂ : τ) : ℝ :=
  R.real {X : χ | f X T₁ = f X T₂}

lemma collisionProb_def {χ τ υ : Type*} [MeasurableSpace χ] (f : χ → τ → υ) (R : Measure χ)
    (T₁ T₂ : τ) :
    collisionProb f R T₁ T₂ = R.real {X : χ | f X T₁ = f X T₂} := by rfl

lemma collisionProb_nonneg {χ τ υ : Type*} [MeasurableSpace χ] (f : χ → τ → υ)
    (R : Measure χ) (T₁ T₂ : τ) :
    0 ≤ collisionProb f R T₁ T₂ := by
  rw [collisionProb_def]
  exact measureReal_nonneg

lemma collisionProb_le_one {χ τ υ : Type*} [MeasurableSpace χ] (f : χ → τ → υ)
    (R : Measure χ) [IsProbabilityMeasure R] (T₁ T₂ : τ) :
    collisionProb f R T₁ T₂ ≤ 1 := by
  rw [collisionProb_def]
  exact measureReal_le_one

lemma collisionProb_comm {χ τ υ : Type*} [MeasurableSpace χ] (f : χ → τ → υ)
    (R : Measure χ) (T₁ T₂ : τ) :
    collisionProb f R T₁ T₂ = collisionProb f R T₂ T₁ := by
  simp only [collisionProb_def, eq_comm]

@[simp, grind =]
lemma collisionProb_self {χ τ υ : Type*} [MeasurableSpace χ] (f : χ → τ → υ)
    (R : Measure χ) [IsProbabilityMeasure R] (T : τ) :
    collisionProb f R T T = 1 := by
  simp [collisionProb_def]

/-- Failure probability $\gamma(\mathbb{Q}, \mathbb{R}, N)$ that a random target `T ~ Q` is not
separated by an i.i.d. `N`-point random design `D ~ R^N`. -/
noncomputable def gammaProb {χ τ υ : Type*} [MeasurableSpace χ] [MeasurableSpace τ]
    (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) (R : Measure χ) (N : ℕ) : ℝ :=
  (Q.prod (Measure.pi (fun _ : Fin N ↦ R))).real
    {P : τ × (Fin N → χ) | ¬ DesignSeparates f Tset P.2 P.1}

lemma gammaProb_def {χ τ υ : Type*} [MeasurableSpace χ] [MeasurableSpace τ]
    (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) (R : Measure χ) (N : ℕ) :
    gammaProb f Tset Q R N =
      (Q.prod (Measure.pi (fun _ : Fin N ↦ R))).real
        {P : τ × (Fin N → χ) | ¬ DesignSeparates f Tset P.2 P.1} := by rfl

lemma gammaProb_nonneg {χ τ υ : Type*} [MeasurableSpace χ] [MeasurableSpace τ]
    (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) (R : Measure χ) (N : ℕ) :
    0 ≤ gammaProb f Tset Q R N := by
  rw [gammaProb_def]
  exact measureReal_nonneg

lemma gammaProb_le_one {χ τ υ : Type*} [MeasurableSpace χ] [MeasurableSpace τ]
    (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) [IsProbabilityMeasure Q]
    (R : Measure χ) [IsProbabilityMeasure R] (N : ℕ) :
    gammaProb f Tset Q R N ≤ 1 := by
  rw [gammaProb_def]
  exact measureReal_le_one

private lemma measurableSet_forall_eq {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] (f : χ → τ → υ) (N : ℕ) (T₁ T₂ : τ) :
    MeasurableSet {D : Fin N → χ | ∀ i : Fin N, f (D i) T₁ = f (D i) T₂} := by
  have heq : {D : Fin N → χ | ∀ i : Fin N, f (D i) T₁ = f (D i) T₂} =
      ⋂ i : Fin N, (fun D : Fin N → χ ↦ D i) ⁻¹' {X : χ | f X T₁ = f X T₂} := by
    ext D; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    MeasurableSet.preimage MeasurableSet.of_discrete (measurable_pi_apply i)

private lemma measurableSet_not_designSeparates {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] (f : χ → τ → υ) (Tset : Finset τ) (N : ℕ) (T : τ) :
    MeasurableSet {D : Fin N → χ | ¬ DesignSeparates f Tset D T} := by
  classical
  have heq : {D : Fin N → χ | ¬ DesignSeparates f Tset D T} =
      ⋃ T' ∈ Tset.erase T, {D : Fin N → χ | ∀ i : Fin N, f (D i) T = f (D i) T'} := by
    ext D
    simp only [Set.mem_ofPred_eq, designSeparates_def, not_forall, not_exists, not_not,
      Set.mem_iUnion, Finset.mem_erase, exists_prop]
    exact ⟨fun ⟨T', hT', hne, hEq⟩ ↦ ⟨T', ⟨hne, hT'⟩, hEq⟩,
      fun ⟨T', ⟨hne, hT'⟩, hEq⟩ ↦ ⟨T', hT', hne, hEq⟩⟩
  rw [heq]
  exact Finset.measurableSet_biUnion (Tset.erase T) fun T' _ ↦
    measurableSet_forall_eq f N T T'

private lemma measurableSet_prod_not_designSeparates {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [Countable τ]
    (f : χ → τ → υ) (Tset : Finset τ) (N : ℕ) :
    MeasurableSet {P : τ × (Fin N → χ) | ¬ DesignSeparates f Tset P.2 P.1} := by
  have heq : {P : τ × (Fin N → χ) | ¬ DesignSeparates f Tset P.2 P.1} =
      ⋃ T : τ, ({T} : Set τ) ×ˢ {D : Fin N → χ | ¬ DesignSeparates f Tset D T} := by
    ext P; simp
  rw [heq]
  exact MeasurableSet.iUnion fun T ↦
    (MeasurableSet.singleton T).prod (measurableSet_not_designSeparates f Tset N T)

/-- Separation probability equals `1 - gammaProb f Tset Q R N` on discrete finite-target spaces. -/
theorem one_sub_gammaProb_eq_sepProb {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [Countable τ]
    (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) [IsProbabilityMeasure Q]
    (R : Measure χ) [IsProbabilityMeasure R] (N : ℕ) :
    1 - gammaProb f Tset Q R N =
      (Q.prod (Measure.pi (fun _ : Fin N ↦ R))).real
        {P : τ × (Fin N → χ) | DesignSeparates f Tset P.2 P.1} := by
  rw [gammaProb_def]
  have hcompl : {P : τ × (Fin N → χ) | ¬ DesignSeparates f Tset P.2 P.1} =
      {P : τ × (Fin N → χ) | DesignSeparates f Tset P.2 P.1}ᶜ := rfl
  have hmeas : MeasurableSet {P : τ × (Fin N → χ) | DesignSeparates f Tset P.2 P.1} := by
    have h := (measurableSet_prod_not_designSeparates f Tset N).compl
    simpa only [Set.compl_ofPred, not_not] using h
  rw [hcompl, probReal_compl_eq_one_sub hmeas]
  ring

private lemma measurePreserving_prefix_pi {χ : Type*} [MeasurableSpace χ] (R : Measure χ)
    [IsProbabilityMeasure R] {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂) :
    MeasurePreserving (fun (D : Fin N₂ → χ) (i : Fin N₁) ↦ D (Fin.castLE hle i))
      (Measure.pi (fun _ : Fin N₂ ↦ R)) (Measure.pi (fun _ : Fin N₁ ↦ R)) := by
  classical
  refine ⟨Measurable.of_eval (fun i ↦ measurable_pi_apply (Fin.castLE hle i)), ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  let proj : (Fin N₂ → χ) → (Fin N₁ → χ) := fun D i ↦ D (Fin.castLE hle i)
  have hmeas_pi : MeasurableSet (Set.pi Set.univ s) :=
    MeasurableSet.univ_pi hs
  rw [Measure.map_apply (Measurable.of_eval (fun i ↦ measurable_pi_apply (Fin.castLE hle i)))
    hmeas_pi]
  let t : Fin N₂ → Set χ := fun j ↦ if hj : j.val < N₁ then s ⟨j.val, hj⟩ else Set.univ
  have hpre : proj ⁻¹' (Set.pi Set.univ s) = Set.pi Set.univ t := by
    ext D
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, proj, t]
    constructor
    · intro h j
      split_ifs with hj
      · simpa [Fin.castLE] using h ⟨j.val, hj⟩
      · trivial
    · intro h i
      have hi := h (Fin.castLE hle i)
      have hlt : (Fin.castLE hle i : ℕ) < N₁ := i.isLt
      simpa [hlt, Fin.castLE] using hi
  rw [hpre, Measure.pi_pi]
  let e : Fin N₁ ⊕ Fin (N₂ - N₁) ≃ Fin N₂ :=
    { toFun := Sum.elim (Fin.castLE hle) fun k ↦ ⟨N₁ + k.val, by omega⟩
      invFun := fun j ↦
        if hj : j.val < N₁ then Sum.inl ⟨j.val, hj⟩ else Sum.inr ⟨j.val - N₁, by omega⟩
      left_inv := by
        rintro (i | k)
        · simp
        · have hge : ¬ N₁ + k.val < N₁ := by omega
          simp [hge]
      right_inv := by
        intro j
        dsimp only
        split_ifs with hj
        · rfl
        · ext; simp only [Sum.elim_inr]; omega }
  have he := Fintype.prod_equiv e
    (fun x ↦ match x with | Sum.inl i => R (s i) | Sum.inr _ => 1)
    (fun j ↦ R (t j)) fun x ↦ by
      rcases x with i | k
      · dsimp only [t]
        split_ifs with hlt
        · have heq : (⟨(e (Sum.inl i)).val, hlt⟩ : Fin N₁) = i := Fin.ext rfl
          rw [heq]
        · exact False.elim (hlt i.isLt)
      · dsimp only [t]
        split_ifs with hlt
        · have hlt' : N₁ + k.val < N₁ := hlt
          omega
        · exact measure_univ.symm
  rw [← he, Fintype.prod_sum_type, Finset.prod_const_one, mul_one]

/-- Increasing the design size `N` can only decrease the failure probability
`gammaProb f Tset Q R N`. -/
theorem gammaProb_antitone {χ τ υ : Type*} [MeasurableSpace χ] [DiscreteMeasurableSpace χ]
    [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [Countable τ] (f : χ → τ → υ)
    (Tset : Finset τ) (Q : Measure τ) [IsProbabilityMeasure Q] (R : Measure χ)
    [IsProbabilityMeasure R] :
    Antitone (gammaProb f Tset Q R) := by
  intro N₁ N₂ hle
  rw [gammaProb_def, gammaProb_def]
  let proj : (Fin N₂ → χ) → (Fin N₁ → χ) := fun D i ↦ D (Fin.castLE hle i)
  have hmp : MeasurePreserving (Prod.map id proj)
      (Q.prod (Measure.pi (fun _ : Fin N₂ ↦ R)))
      (Q.prod (Measure.pi (fun _ : Fin N₁ ↦ R))) :=
    (MeasurePreserving.id Q).prod (measurePreserving_prefix_pi R hle)
  have hpre : (Prod.map id proj) ⁻¹' {P : τ × (Fin N₁ → χ) | ¬ DesignSeparates f Tset P.2 P.1} =
      {P : τ × (Fin N₂ → χ) | ¬ DesignSeparates f Tset (proj P.2) P.1} := rfl
  have hmeas : MeasurableSet {P : τ × (Fin N₁ → χ) | ¬ DesignSeparates f Tset P.2 P.1} :=
    measurableSet_prod_not_designSeparates f Tset N₁
  rw [← hmp.measureReal_preimage hmeas.nullMeasurableSet, hpre]
  refine measureReal_mono fun P hP hsep ↦ hP (designSeparates_mono hle hsep)

/-- Threshold design length $N_\gamma = \min\{N \ge 1 : \gamma^*(N) < \gamma\}$. -/
noncomputable def thresholdN (gammaStar : ℕ → ℝ) (gamma : ℝ) : ℕ :=
  sInf {N : ℕ | 1 ≤ N ∧ gammaStar N < gamma}

lemma thresholdN_def (gammaStar : ℕ → ℝ) (gamma : ℝ) :
    thresholdN gammaStar gamma = sInf {N : ℕ | 1 ≤ N ∧ gammaStar N < gamma} := by rfl

lemma thresholdN_spec {gammaStar : ℕ → ℝ} {gamma : ℝ}
    (hne : ∃ N : ℕ, 1 ≤ N ∧ gammaStar N < gamma) :
    1 ≤ thresholdN gammaStar gamma ∧ gammaStar (thresholdN gammaStar gamma) < gamma :=
  Nat.sInf_mem (s := {N : ℕ | 1 ≤ N ∧ gammaStar N < gamma}) hne

lemma thresholdN_le {gammaStar : ℕ → ℝ} {gamma : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hlt : gammaStar N < gamma) :
    thresholdN gammaStar gamma ≤ N :=
  Nat.sInf_le ⟨hN, hlt⟩

/-- General sequence form of the threshold lemma (`\label{eq:N_gamma}`): for any sequence of random
tests $X_0, X_1, \dots$ and random target $T$ on a probability space $(\Omega, P)$, if
$\gamma^*(N)$ upper-bounds the failure probability at step $N$ and is eventually below $\gamma$,
then every prefix of length $N \ge N_\gamma$ separates $T$ with probability at least $1 - \gamma$.
-/
theorem lemma1_seq_thresholdN {Ω χ τ υ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (f : χ → τ → υ) (Tset : Finset τ)
    (T : Ω → τ) (X : ℕ → Ω → χ) (gammaStar : ℕ → ℝ) {gamma : ℝ}
    (hbound : ∀ N ≥ 1,
      P.real {ω : Ω | ¬ DesignSeparates f Tset (fun i : Fin N ↦ X i.val ω) (T ω)} ≤
        gammaStar N)
    (hne : ∃ N ≥ 1, gammaStar N < gamma) :
    ∀ N ≥ thresholdN gammaStar gamma,
      1 - gamma ≤
        P.real {ω : Ω | DesignSeparates f Tset (fun i : Fin N ↦ X i.val ω) (T ω)} := by
  intro N hN
  obtain ⟨hN₀_ge, hN₀_lt⟩ := thresholdN_spec hne
  have hsub :
      {ω : Ω | DesignSeparates f Tset (fun i : Fin (thresholdN gammaStar gamma) ↦ X i.val ω)
        (T ω)} ⊆
      {ω : Ω | DesignSeparates f Tset (fun i : Fin N ↦ X i.val ω) (T ω)} := by
    intro ω hω
    exact designSeparates_mono hN (by simpa using hω)
  have hfail_sub :
      {ω : Ω | ¬ DesignSeparates f Tset (fun i : Fin N ↦ X i.val ω) (T ω)} ⊆
      {ω : Ω | ¬ DesignSeparates f Tset (fun i : Fin (thresholdN gammaStar gamma) ↦ X i.val ω)
        (T ω)} :=
    fun ω hω hgood ↦ hω (hsub hgood)
  have hfail_le :
      P.real {ω : Ω | ¬ DesignSeparates f Tset (fun i : Fin N ↦ X i.val ω) (T ω)} < gamma := by
    calc
      P.real {ω : Ω | ¬ DesignSeparates f Tset (fun i : Fin N ↦ X i.val ω) (T ω)}
          ≤ P.real {ω : Ω | ¬ DesignSeparates f Tset
              (fun i : Fin (thresholdN gammaStar gamma) ↦ X i.val ω) (T ω)} :=
            measureReal_mono hfail_sub
      _ ≤ gammaStar (thresholdN gammaStar gamma) := hbound _ hN₀_ge
      _ < gamma := hN₀_lt
  have hsum_le :
      P.real {ω : Ω | DesignSeparates f Tset (fun i : Fin N ↦ X i.val ω) (T ω)} +
        P.real {ω : Ω | ¬ DesignSeparates f Tset (fun i : Fin N ↦ X i.val ω) (T ω)} ≥ 1 := by
    have huniv : ({ω : Ω | DesignSeparates f Tset (fun i : Fin N ↦ X i.val ω) (T ω)} ∪
        {ω : Ω | ¬ DesignSeparates f Tset (fun i : Fin N ↦ X i.val ω) (T ω)}) = Set.univ := by
      ext ω
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact em _
    have hle := measureReal_union_le (μ := P)
      {ω : Ω | DesignSeparates f Tset (fun i : Fin N ↦ X i.val ω) (T ω)}
      {ω : Ω | ¬ DesignSeparates f Tset (fun i : Fin N ↦ X i.val ω) (T ω)}
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one] at hle
    exact hle
  linarith

/-- Independent-design form of the threshold lemma (`\label{eq:N_gamma}`): if `gammaStar N`
upper-bounds `gammaProb f Tset Q R N` for every `N ≥ 1`, then `gammaProb f Tset Q R N < gamma` for
all `N ≥ thresholdN gammaStar gamma`. -/
theorem gammaProb_lt_of_ge_thresholdN {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [Countable τ]
    (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) [IsProbabilityMeasure Q]
    (R : Measure χ) [IsProbabilityMeasure R] (gammaStar : ℕ → ℝ) {gamma : ℝ}
    (hbound : ∀ N ≥ 1, gammaProb f Tset Q R N ≤ gammaStar N)
    (hne : ∃ N ≥ 1, gammaStar N < gamma) :
    ∀ N ≥ thresholdN gammaStar gamma, gammaProb f Tset Q R N < gamma := by
  intro N hN
  obtain ⟨hN₀_ge, hN₀_lt⟩ := thresholdN_spec hne
  exact lt_of_le_of_lt
    (le_trans (gammaProb_antitone f Tset Q R hN) (hbound _ hN₀_ge)) hN₀_lt

/-- Real measure of an a.e.-full subset of a probability space equals `1`. -/
lemma measureReal_eq_one_of_ae_mem {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {s : Set α} (hs : ∀ᵐ a ∂μ, a ∈ s) :
    μ.real s = 1 := by
  rw [measureReal_def, measure_of_measure_compl_eq_zero (ae_iff.mp hs), measure_univ,
    ENNReal.toReal_one]

/-- An i.i.d. sample of length `N` from a measure supported on `Dset` lies in `Dset^N` a.e. -/
lemma ae_mem_pi_finset {χ : Type*} [MeasurableSpace χ] [DiscreteMeasurableSpace χ]
    (Dset : Finset χ) (R : Measure χ) [IsProbabilityMeasure R]
    (hR : R (Dset : Set χ)ᶜ = 0) (N : ℕ) :
    ∀ᵐ D : Fin N → χ ∂(Measure.pi (fun _ : Fin N ↦ R)),
      D ∈ Fintype.piFinset (fun _ : Fin N ↦ Dset) := by
  classical
  let designs : Finset (Fin N → χ) := Fintype.piFinset (fun _ : Fin N ↦ Dset)
  have hpi_eq : (Measure.pi (fun _ : Fin N ↦ R)) (designs : Set (Fin N → χ)) = 1 := by
    have hset :
        (designs : Set (Fin N → χ)) = Set.pi Set.univ (fun _ : Fin N ↦ (Dset : Set χ)) := by
      ext D
      simp [designs]
    have hDset : R (Dset : Set χ) = 1 := by
      have hadd := measure_add_measure_compl (μ := R) (s := (Dset : Set χ))
        MeasurableSet.of_discrete
      rw [hR, add_zero, measure_univ] at hadd
      exact hadd
    rw [hset, Measure.pi_pi, hDset, Finset.prod_const_one]
  rw [ae_iff]
  have hmeas_designs : MeasurableSet (designs : Set (Fin N → χ)) := by
    have hset :
        (designs : Set (Fin N → χ)) = Set.pi Set.univ (fun _ : Fin N ↦ (Dset : Set χ)) := by
      ext D; simp [designs]
    rw [hset]
    exact MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete
  have hcompl : (Measure.pi (fun _ : Fin N ↦ R)) (designs : Set (Fin N → χ))ᶜ = 0 := by
    rw [measure_compl hmeas_designs (measure_ne_top _ _), hpi_eq, measure_univ, tsub_self]
  exact hcompl

/-- Probabilistic-method existence theorem (`\label{rem1}`): for every `N`, there exists a
deterministic `N`-point design in `Dset` whose `Q`-failure probability does not exceed the random
design failure probability `gammaProb f Tset Q R N`. -/
theorem exists_design_le_gammaProb {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    [Countable τ] (f : χ → τ → υ) (Tset : Finset τ) {Dset : Finset χ} (Q : Measure τ)
    [IsProbabilityMeasure Q] {R : Measure χ} [IsProbabilityMeasure R]
    (hR : R (Dset : Set χ)ᶜ = 0) (N : ℕ) :
    ∃ D : Fin N → χ, (∀ i : Fin N, D i ∈ Dset) ∧
      Q.real {T : τ | ¬ DesignSeparates f Tset D T} ≤ gammaProb f Tset Q R N := by
  classical
  let μ : Measure (Fin N → χ) := Measure.pi (fun _ : Fin N ↦ R)
  let designs : Finset (Fin N → χ) := Fintype.piFinset (fun _ : Fin N ↦ Dset)
  let E : Set (τ × (Fin N → χ)) := {P : τ × (Fin N → χ) | ¬ DesignSeparates f Tset P.2 P.1}
  let g : (Fin N → χ) → ℝ := fun D ↦ Q.real {T : τ | ¬ DesignSeparates f Tset D T}
  have hae : ∀ᵐ D ∂μ, D ∈ designs := ae_mem_pi_finset Dset R hR N
  have hrest : μ.restrict (designs : Set (Fin N → χ)) = μ :=
    Measure.restrict_eq_self_of_ae_mem hae
  have hmeasE : MeasurableSet E := measurableSet_prod_not_designSeparates f Tset N
  have hgamma_eq : gammaProb f Tset Q R N = ∑ D ∈ designs, μ.real {D} * g D := by
    have hprod_enn :
        (Q.prod μ) E = ∑ D ∈ designs, Q {T : τ | ¬ DesignSeparates f Tset D T} * μ {D} := by
      rw [Measure.prod_apply_symm hmeasE]
      calc
        ∫⁻ D, Q ((fun T ↦ (T, D)) ⁻¹' E) ∂μ
            = ∫⁻ D in (designs : Set (Fin N → χ)), Q ((fun T ↦ (T, D)) ⁻¹' E) ∂μ := by
              conv_lhs => rw [← hrest]
        _ = ∑ D ∈ designs, Q ((fun T ↦ (T, D)) ⁻¹' E) * μ {D} :=
              MeasureTheory.lintegral_finset designs _
        _ = ∑ D ∈ designs, Q {T : τ | ¬ DesignSeparates f Tset D T} * μ {D} := rfl
    rw [gammaProb_def, measureReal_def, hprod_enn, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun D _ ↦ ?_
      rw [ENNReal.toReal_mul, mul_comm, ← measureReal_def, ← measureReal_def]
    · intro D _
      exact ENNReal.mul_ne_top (measure_ne_top Q _) (measure_ne_top μ _)
  have hsum_weights : ∑ D ∈ designs, μ.real {D} = 1 := by
    rw [sum_measureReal_singleton]
    exact measureReal_eq_one_of_ae_mem hae
  by_contra! hgt
  have hpos_mem : ∃ D₀ ∈ designs, 0 < μ.real {D₀} := by
    by_contra! hle
    have hzero : ∑ D ∈ designs, μ.real {D} = 0 :=
      Finset.sum_eq_zero fun D hD ↦ le_antisymm (hle D hD) measureReal_nonneg
    linarith
  obtain ⟨D₀, hD₀_mem, hD₀_pos⟩ := hpos_mem
  let b := gammaProb f Tset Q R N
  have hstrict : ∑ D ∈ designs, μ.real {D} * b < ∑ D ∈ designs, μ.real {D} * g D := by
    refine Finset.sum_lt_sum ?_ ⟨D₀, hD₀_mem, mul_lt_mul_of_pos_left ?_ hD₀_pos⟩
    · intro D hD
      exact mul_le_mul_of_nonneg_left (hgt D (Fintype.mem_piFinset.mp hD)).le measureReal_nonneg
    · exact hgt D₀ (Fintype.mem_piFinset.mp hD₀_mem)
  have hleft : ∑ D ∈ designs, μ.real {D} * b = b := by
    rw [← Finset.sum_mul, hsum_weights, one_mul]
  linarith

/-- Weak-recovery deterministic existence bound (`\label{eq:exist_g}`): for any `N ≥ N_γ`, there
exists a deterministic `N`-point design in `Dset` separating `T ~ Q` with `Q`-probability at least
`1 - γ`. -/
theorem exists_weak_recovery_of_ge_thresholdN {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [Countable τ]
    {f : χ → τ → υ} {Tset : Finset τ} {Dset : Finset χ} {Q : Measure τ} [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ T ∂Q, T ∈ Tset) {R : Measure χ} [IsProbabilityMeasure R]
    (hR : R (Dset : Set χ)ᶜ = 0) (gammaStarFn : ℕ → ℝ) {gamma : ℝ}
    (hbound : ∀ N ≥ 1, gammaProb f Tset Q R N ≤ gammaStarFn N)
    (hne : ∃ N ≥ 1, gammaStarFn N < gamma) :
    ∀ N ≥ thresholdN gammaStarFn gamma, ∃ D : Fin N → χ, (∀ i : Fin N, D i ∈ Dset) ∧
      1 - gamma ≤ Q.real {T : τ | T ∈ Tset ∧ DesignSeparates f Tset D T} := by
  classical
  intro N hN
  have hlt := gammaProb_lt_of_ge_thresholdN f Tset Q R gammaStarFn hbound hne N hN
  obtain ⟨D, hD_mem, hD_fail⟩ := exists_design_le_gammaProb f Tset Q hR N
  refine ⟨D, hD_mem, ?_⟩
  have hsub : {T : τ | T ∈ Tset} \ {T : τ | T ∈ Tset ∧ DesignSeparates f Tset D T} ⊆
      {T : τ | ¬ DesignSeparates f Tset D T} := by
    intro T hT
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and] at hT
    exact hT.2 hT.1
  have hQ_Tset : Q.real {T : τ | T ∈ Tset} = 1 := measureReal_eq_one_of_ae_mem hQ
  have hdiff : Q.real {T : τ | T ∈ Tset} - Q.real {T : τ | T ∈ Tset ∧ DesignSeparates f Tset D T} ≤
      Q.real {T : τ | ¬ DesignSeparates f Tset D T} := by
    have hsplit := measureReal_sdiff (μ := Q)
      (s₁ := {T : τ | T ∈ Tset}) (s₂ := {T : τ | T ∈ Tset ∧ DesignSeparates f Tset D T})
      (fun _ h ↦ h.1) MeasurableSet.of_discrete
    rw [← hsplit]
    exact measureReal_mono hsub
  linarith

/-- Product-measure finite-support conditioning formula over `s : Finset α`. -/
lemma prod_real_eq_sum_finset {α β : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β]
    (s : Finset α) (Q : Measure α) [IsProbabilityMeasure Q] (hQ : ∀ᵐ a ∂Q, a ∈ s)
    (μ : Measure β) [IsProbabilityMeasure μ] (E : Set (α × β))
    (hE : ∀ a ∈ s, MeasurableSet (Prod.mk a ⁻¹' E)) :
    (Q.prod μ).real E = ∑ a ∈ s, Q.real {a} * μ.real (Prod.mk a ⁻¹' E) := by
  classical
  let E' : Set (α × β) := E ∩ ((s : Set α) ×ˢ Set.univ)
  have hmeasE' : MeasurableSet E' := by
    have heq : E' = ⋃ a ∈ s, ({a} : Set α) ×ˢ (Prod.mk a ⁻¹' E) := by
      ext ⟨a, b⟩
      simp only [E', Set.mem_inter_iff, Set.mem_prod, Finset.mem_coe, Set.mem_univ, and_true,
        Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_preimage, exists_prop]
      exact ⟨fun ⟨hab, has⟩ ↦ ⟨a, has, rfl, hab⟩, fun ⟨a', ha', heq, hab⟩ ↦ ⟨heq ▸ hab, heq ▸ ha'⟩⟩
    rw [heq]
    exact Finset.measurableSet_biUnion s fun a ha ↦ (MeasurableSet.singleton a).prod (hE a ha)
  have hnull : (Q.prod μ) ((s : Set α)ᶜ ×ˢ Set.univ) = 0 := by
    rw [Measure.prod_prod, show Q (s : Set α)ᶜ = 0 from ae_iff.mp hQ, zero_mul]
  have hEq : (Q.prod μ) E = (Q.prod μ) E' := by
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    have hsub : E ⊆ E' ∪ ((s : Set α)ᶜ ×ˢ Set.univ) := by
      intro ⟨a, b⟩ hab
      by_cases ha : a ∈ s
      · exact Or.inl ⟨hab, ha, trivial⟩
      · exact Or.inr ⟨ha, trivial⟩
    calc
      (Q.prod μ) E ≤ (Q.prod μ) (E' ∪ ((s : Set α)ᶜ ×ˢ Set.univ)) := measure_mono hsub
      _ ≤ (Q.prod μ) E' + (Q.prod μ) ((s : Set α)ᶜ ×ˢ Set.univ) := measure_union_le _ _
      _ = (Q.prod μ) E' := by rw [hnull, add_zero]
  have hprod_enn : (Q.prod μ) E' = ∑ a ∈ s, μ (Prod.mk a ⁻¹' E) * Q {a} := by
    rw [Measure.prod_apply hmeasE']
    have hrest : Q.restrict (s : Set α) = Q := Measure.restrict_eq_self_of_ae_mem hQ
    calc
      ∫⁻ a, μ (Prod.mk a ⁻¹' E') ∂Q
          = ∫⁻ a in (s : Set α), μ (Prod.mk a ⁻¹' E') ∂Q := by
            conv_lhs => rw [← hrest]
      _ = ∑ a ∈ s, μ (Prod.mk a ⁻¹' E') * Q {a} := MeasureTheory.lintegral_finset s _
      _ = ∑ a ∈ s, μ (Prod.mk a ⁻¹' E) * Q {a} := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            have hpre : Prod.mk a ⁻¹' E' = Prod.mk a ⁻¹' E := by
              ext b; simp [E', ha]
            rw [hpre]
  rw [measureReal_def, hEq, hprod_enn, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.toReal_mul, mul_comm, measureReal_def, measureReal_def]
  · intro a _
    exact ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top Q _)

/-- Exact decomposition of `gammaProb f Tset Q R N` as a `Q`-weighted sum over targets in `Tset`
when `Q` is supported on `Tset`. -/
theorem gammaProb_eq_sum {χ τ υ : Type*} [MeasurableSpace χ] [DiscreteMeasurableSpace χ]
    [MeasurableSpace τ] [DiscreteMeasurableSpace τ] (f : χ → τ → υ) (Tset : Finset τ)
    (Q : Measure τ) [IsProbabilityMeasure Q] (hQ : ∀ᵐ T ∂Q, T ∈ Tset)
    (R : Measure χ) [IsProbabilityMeasure R] (N : ℕ) :
    gammaProb f Tset Q R N =
      ∑ T₁ ∈ Tset, Q.real {T₁} *
        (Measure.pi (fun _ : Fin N ↦ R)).real {D : Fin N → χ | ¬ DesignSeparates f Tset D T₁} :=
  prod_real_eq_sum_finset Tset Q hQ (Measure.pi (fun _ : Fin N ↦ R))
    {P : τ × (Fin N → χ) | ¬ DesignSeparates f Tset P.2 P.1}
    fun T₁ _ ↦ measurableSet_not_designSeparates f Tset N T₁

/-- Product probability that `N` i.i.d. tests fail to separate `T₁` and `T₂` equals `p_{ij}^N`. -/
lemma measureReal_pi_forall_eq {χ τ υ : Type*} [MeasurableSpace χ]
    (f : χ → τ → υ) (R : Measure χ) [IsProbabilityMeasure R]
    (N : ℕ) (T₁ T₂ : τ) :
    (Measure.pi (fun _ : Fin N ↦ R)).real {D : Fin N → χ | ∀ i : Fin N, f (D i) T₁ = f (D i) T₂} =
      (collisionProb f R T₁ T₂) ^ N := by
  let S : Set χ := {X : χ | f X T₁ = f X T₂}
  have hset : {D : Fin N → χ | ∀ i : Fin N, f (D i) T₁ = f (D i) T₂} =
      Set.pi Set.univ (fun _ : Fin N ↦ S) := by
    ext D; simp [S]
  rw [hset, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_fin,
    ENNReal.toReal_pow, ← measureReal_def, collisionProb_def]

/-- The union-bound upper estimate $\gamma^*(\mathbb{Q}, \mathbb{R}, N) =
\sum_{T_1 \in \mathcal{T}} \mathbb{Q}(\{T_1\}) \sum_{T_2 \in \mathcal{T} \setminus \{T_1\}}
p(T_1, T_2)^N$ (`\label{new_weak}`). -/
noncomputable def gammaStar {χ τ υ : Type*} [MeasurableSpace χ] [MeasurableSpace τ]
    [DecidableEq τ] (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) (R : Measure χ)
    (N : ℕ) : ℝ :=
  ∑ T₁ ∈ Tset, Q.real {T₁} * ∑ T₂ ∈ Tset.erase T₁, (collisionProb f R T₁ T₂) ^ N

lemma gammaStar_def {χ τ υ : Type*} [MeasurableSpace χ] [MeasurableSpace τ] [DecidableEq τ]
    (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) (R : Measure χ) (N : ℕ) :
    gammaStar f Tset Q R N =
      ∑ T₁ ∈ Tset, Q.real {T₁} * ∑ T₂ ∈ Tset.erase T₁, (collisionProb f R T₁ T₂) ^ N := by rfl

/-- Sharper min-capped union bound:
$\gamma(\mathbb{Q}, \mathbb{R}, N) \le \sum_{T_1 \in \mathcal{T}} \mathbb{Q}(\{T_1\})
\min(1, \sum_{T_2 \neq T_1} p(T_1, T_2)^N)$. -/
theorem gammaProb_le_gammaStar_min {χ τ υ : Type*} [MeasurableSpace χ]
    [DiscreteMeasurableSpace χ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [DecidableEq τ]
    (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ T ∂Q, T ∈ Tset) (R : Measure χ) [IsProbabilityMeasure R] (N : ℕ) :
    gammaProb f Tset Q R N ≤
      ∑ T₁ ∈ Tset, Q.real {T₁} *
        min 1 (∑ T₂ ∈ Tset.erase T₁, (collisionProb f R T₁ T₂) ^ N) := by
  rw [gammaProb_eq_sum f Tset Q hQ R N]
  refine Finset.sum_le_sum fun T₁ _ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  refine le_min measureReal_le_one ?_
  have hevent : {D : Fin N → χ | ¬ DesignSeparates f Tset D T₁} =
      ⋃ T₂ ∈ Tset.erase T₁, {D : Fin N → χ | ∀ i : Fin N, f (D i) T₁ = f (D i) T₂} := by
    ext D
    simp only [Set.mem_ofPred_eq, designSeparates_def, not_forall, not_exists, not_not,
      Set.mem_iUnion, Finset.mem_erase, exists_prop]
    constructor
    · rintro ⟨T₂, hT₂, hne, hEq⟩
      exact ⟨T₂, ⟨hne, hT₂⟩, hEq⟩
    · rintro ⟨T₂, ⟨hne, hT₂⟩, hEq⟩
      exact ⟨T₂, hT₂, hne, hEq⟩
  rw [hevent]
  refine le_trans (measureReal_biUnion_finset_le (Tset.erase T₁) _) ?_
  refine Finset.sum_le_sum fun T₂ _ ↦ ?_
  rw [measureReal_pi_forall_eq f R N T₁ T₂]

/-- Union-bound estimate (`\label{th:sec2.2}`, `\label{new_weak}`): for any discrete search problem,
random target distribution `Q` supported on `Tset`, and independent `R`-distributed tests,
$\gamma(\mathbb{Q}, \mathbb{R}, N) \le \gamma^*(\mathbb{Q}, \mathbb{R}, N)$. -/
theorem gammaProb_le_gammaStar {χ τ υ : Type*} [MeasurableSpace χ] [DiscreteMeasurableSpace χ]
    [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [DecidableEq τ]
    (f : χ → τ → υ) (Tset : Finset τ) (Q : Measure τ) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ T ∂Q, T ∈ Tset) (R : Measure χ) [IsProbabilityMeasure R] (N : ℕ) :
    gammaProb f Tset Q R N ≤ gammaStar f Tset Q R N := by
  refine le_trans (gammaProb_le_gammaStar_min f Tset Q hQ R N) ?_
  refine Finset.sum_le_sum fun T₁ _ ↦ mul_le_mul_of_nonneg_left (min_le_right _ _) ?_
  exact measureReal_nonneg

/-- Double ordered off-diagonal summation of a symmetric kernel equals twice its sum over unordered
non-diagonal `Sym2` pairs. -/
lemma sum_erase_symm_eq_two_mul_sym2 {τ : Type*} [LinearOrder τ]
    (Tset : Finset τ) (g : τ → τ → ℝ) (hg : ∀ a b, g a b = g b a) :
    (∑ T₁ ∈ Tset, ∑ T₂ ∈ Tset.erase T₁, g T₁ T₂) =
      2 * ∑ z ∈ Tset.sym2 with ¬ z.IsDiag,
        Sym2.lift ⟨g, hg⟩ z := by
  have hsplit : (∑ T₁ ∈ Tset, ∑ T₂ ∈ Tset.erase T₁, g T₁ T₂) =
      (∑ p ∈ Tset.offDiag with p.1 < p.2, g p.1 p.2) +
        (∑ p ∈ Tset.offDiag with p.2 < p.1, g p.1 p.2) := by
    have h1 : (∑ T₁ ∈ Tset, ∑ T₂ ∈ Tset.erase T₁, g T₁ T₂) =
        ∑ p ∈ Tset.offDiag, g p.1 p.2 := by
      have hdiag : ∑ p ∈ Tset ×ˢ Tset with p.1 ≠ p.2, g p.1 p.2 =
          ∑ p ∈ Tset.offDiag, g p.1 p.2 := by
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext p; simp [Finset.mem_offDiag, and_assoc]
      rw [← hdiag, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun T₁ _ ↦ ?_
      have her : Tset.erase T₁ = Tset.filter (T₁ ≠ ·) := by
        ext T₂; simp [Finset.mem_erase, ne_comm, and_comm]
      rw [her, Finset.sum_filter]
    rw [h1, ← Finset.sum_filter_add_sum_filter_not Tset.offDiag (fun p ↦ p.1 < p.2)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨hp1, hp2, hne⟩, hnot⟩
      exact ⟨⟨hp1, hp2, hne⟩, lt_of_le_of_ne (not_lt.mp hnot) hne.symm⟩
    · rintro ⟨⟨hp1, hp2, hne⟩, hlt⟩
      exact ⟨⟨hp1, hp2, hne⟩, not_lt.mpr hlt.le⟩
  have hswap : (∑ p ∈ Tset.offDiag with p.2 < p.1, g p.1 p.2) =
      ∑ p ∈ Tset.offDiag with p.1 < p.2, g p.1 p.2 := by
    refine Finset.sum_bij (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.swap_inj.mp h
    · intro q hq
      refine ⟨q.swap, ?_, Prod.swap_swap q⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag] at hq ⊢
      exact ⟨⟨hq.1.2.1, hq.1.1, hq.1.2.2.symm⟩, hq.2⟩
    · intro p _
      exact hg p.1 p.2
  rw [hsplit, hswap, ← two_mul, Finset.sum_sym2_filter_not_isDiag]
  rfl

/-- Uniform specialization (`\label{eq:missing}`): when `Q` is the uniform distribution on a
nonempty finite target set `Tset`, `gammaStar` simplifies to `(2 / |Tset|) * ∑ p^N`. -/
theorem gammaStar_uniform_eq {χ τ υ : Type*} [MeasurableSpace χ] [MeasurableSpace τ]
    [DiscreteMeasurableSpace τ] [LinearOrder τ] (f : χ → τ → υ) (Tset : Finset τ)
    (hne : Tset.Nonempty) (R : Measure χ) (N : ℕ) :
    gammaStar f Tset (Measure.uniformOfFinset Tset) R N =
      (2 / (Tset.card : ℝ)) *
        ∑ z ∈ Tset.sym2 with ¬ z.IsDiag,
          (Sym2.lift ⟨fun T₁ T₂ ↦ (collisionProb f R T₁ T₂) ^ N,
            fun T₁ T₂ ↦ by dsimp only; rw [collisionProb_comm]⟩ z) := by
  have hunif : ∀ T₁ ∈ Tset, (Measure.uniformOfFinset Tset).real {T₁} = (Tset.card : ℝ)⁻¹ := by
    intro T₁ hT₁
    rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem hT₁,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [gammaStar_def]
  calc
    ∑ T₁ ∈ Tset, (Measure.uniformOfFinset Tset).real {T₁} *
        ∑ T₂ ∈ Tset.erase T₁, (collisionProb f R T₁ T₂) ^ N
        = ∑ T₁ ∈ Tset, (Tset.card : ℝ)⁻¹ *
            ∑ T₂ ∈ Tset.erase T₁, (collisionProb f R T₁ T₂) ^ N :=
          Finset.sum_congr rfl fun T₁ hT₁ ↦ by rw [hunif T₁ hT₁]
    _ = (Tset.card : ℝ)⁻¹ *
          ∑ T₁ ∈ Tset, ∑ T₂ ∈ Tset.erase T₁, (collisionProb f R T₁ T₂) ^ N := by
          rw [← Finset.mul_sum]
    _ = (Tset.card : ℝ)⁻¹ *
          (2 * ∑ z ∈ Tset.sym2 with ¬ z.IsDiag,
            Sym2.lift ⟨fun T₁ T₂ ↦ (collisionProb f R T₁ T₂) ^ N,
              fun T₁ T₂ ↦ by dsimp only; rw [collisionProb_comm]⟩ z) := by
          rw [sum_erase_symm_eq_two_mul_sym2 Tset (fun T₁ T₂ ↦ (collisionProb f R T₁ T₂) ^ N)
            (fun T₁ T₂ ↦ by rw [collisionProb_comm])]
    _ = (2 / (Tset.card : ℝ)) *
          ∑ z ∈ Tset.sym2 with ¬ z.IsDiag,
            Sym2.lift ⟨fun T₁ T₂ ↦ (collisionProb f R T₁ T₂) ^ N,
              fun T₁ T₂ ↦ by dsimp only; rw [collisionProb_comm]⟩ z := by
          have hpos : (Tset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
          field_simp [hpos]

/-- The uniform measure on any nonempty finset `s` is a probability measure. -/
lemma isProbabilityMeasure_uniformOfFinset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {s : Finset α} (hs : s.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset s) := by
  constructor
  rw [Measure.uniformOfFinset_apply]
  have hne : (s.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  simp [ENNReal.div_self hne (ENNReal.natCast_ne_top _)]

/-- A uniform sample on a nonempty finset `s` lies in `s` almost surely. -/
lemma ae_mem_uniformOfFinset {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {s : Finset α} (hs : s.Nonempty) :
    ∀ᵐ x ∂(Measure.uniformOfFinset s), x ∈ s := by
  classical
  have hprob := isProbabilityMeasure_uniformOfFinset hs
  rw [ae_iff, show {a | a ∉ s} = (s : Set α)ᶜ from rfl,
    measure_compl s.measurableSet (measure_ne_top _ _)]
  have h1 : (Measure.uniformOfFinset s) (s : Set α) = 1 := by
    rw [Measure.uniformOfFinset_apply]
    have hne : (s.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
    simp [ENNReal.div_self hne (ENNReal.natCast_ne_top _)]
  rw [h1, measure_univ, tsub_self]

end Probability

end Papers.arxiv_2101_06130
