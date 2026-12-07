module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, "Urns & Tubes",
   arXiv:2110.02155, https://arxiv.org/abs/2110.02155, DOI:
   https://doi.org/10.32408/compositionality-4-4. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02155.DrawDistributions

import Mathlib.Tactic.FinCases

/-!
# First-Full Definitions and Benchmarks

Pointwise first-full probabilities in the multinomial, hypergeometric, and Pólya modes together
with concrete numerical benchmarks for Bart Jacobs, *Urns & Tubes* (`arXiv:2110.02155v2`),
covering Section 2 and Section 5 (including Figure 1 and Section 5.1).

## Main declarations

- **Pre-full draw finsets (`firstFullDraws`)**:
  - `firstFullDraws`: finite set of multisets `φ` strictly coordinatewise below `τ` with
    `φ x = τ x - 1`, with `mem_firstFullDraws_iff`, `mem_firstFullDraws_iff_le_tsub_unitMultiset`,
    `degree_add_card_le_of_fullyBelow`, `degree_le_tsub_card_of_fullyBelow`, and binary finset
    identifications `firstFullDraws_fin2_zero`, `firstFullDraws_fin2_one`.
- **Pointwise first-full probabilities**:
  - `mnffProb`: multinomial first-full probabilities generalized to arbitrary `ω : PMF X` (no
    full-support restriction), with `mnffProb_def`, `mnffProb_apply`, and `toReal_mnffProb_apply`.
  - `hgffProb`: hypergeometric first-full probabilities for `unitMultiset X ≤ τ ≤ υ`, with
    `hgffProb_def`, `hgffProb_apply`, and `toReal_hgffProb_apply`.
  - `plffProb`: Pólya first-full probabilities generalized to any nonzero urn `υ ≠ 0`, with
    `plffProb_def`, `plffProb_apply`, `plffProb_apply_of_unitMultiset_le`, and
    `toReal_plffProb_apply`.
- **Worked examples and benchmarks**:
  - `firstFull_example_mulnom`, `firstFull_example_hypgeom`, `firstFull_example_polya`: the
    two-colour illustrations of Section 2 (`τ = 2|0⟩ + 3|1⟩`).
  - `firstFullDstFig_tau1_benchmarks`, `firstFullDstFig_tau2_benchmarks`: the three-colour
    `τ = 2|0⟩ + 2|1⟩ + 2|2⟩` and `τ = 6|0⟩ + 3|1⟩ + 4|2⟩` columns of Figure 1 across all
    three drawing modes.
  - `problem_of_points_one_two`: the unfinished `4`-win game at stage `(1, 2)` with `64`-coin
    stake from Section 5.1.

## Source correspondence

- **Section 2**:
  `firstFull_example_mulnom`, `firstFull_example_hypgeom`, `firstFull_example_polya`.
- **Section 5**:
  `firstFullDraws`, `mnffProb`, `hgffProb`, `plffProb`.
- **Figure 1**:
  `firstFullDstFig_tau1_benchmarks`, `firstFullDstFig_tau2_benchmarks`.
- **Section 5.1**:
  `problem_of_points_one_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_02155

open scoped ENNReal NNReal Finset

noncomputable section

section FirstFullDraws

variable {X : Type*}

/-- The finite set of pre-full draws `φ : X →₀ ℕ` satisfying `FullyBelow φ τ` and
`φ x = τ x - 1`. -/
def firstFullDraws [Fintype X] (τ : X →₀ ℕ) (x : X) : Finset (X →₀ ℕ) :=
  let _ : DecidableEq (X →₀ ℕ) := Classical.decEq _
  let _ : DecidablePred (fun φ : X →₀ ℕ ↦ FullyBelow φ τ ∧ φ x = τ x - 1) :=
    Classical.decPred _
  ((Finset.range (τ.degree + 1)).biUnion (drawsOfSize X)).filter
    (fun φ ↦ FullyBelow φ τ ∧ φ x = τ x - 1)

theorem firstFullDraws_def [Fintype X] (τ : X →₀ ℕ) (x : X) :
    firstFullDraws τ x =
      (let _ : DecidableEq (X →₀ ℕ) := Classical.decEq _
      let _ : DecidablePred (fun φ : X →₀ ℕ ↦ FullyBelow φ τ ∧ φ x = τ x - 1) :=
        Classical.decPred _
      ((Finset.range (τ.degree + 1)).biUnion (drawsOfSize X)).filter
        (fun φ ↦ FullyBelow φ τ ∧ φ x = τ x - 1)) := by rfl

@[simp, grind =]
theorem mem_firstFullDraws_iff [Fintype X] {τ φ : X →₀ ℕ} {x : X} :
    φ ∈ firstFullDraws τ x ↔ FullyBelow φ τ ∧ φ x = τ x - 1 := by
  classical
  rw [firstFullDraws_def]
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, mem_drawsOfSize_iff,
    and_iff_right_iff_imp]
  rintro ⟨hfb, _⟩
  refine ⟨φ.degree, ?_, rfl⟩
  have hle : φ.degree ≤ τ.degree := by
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
    exact Finset.sum_le_sum fun y _ ↦ (fullyBelow_iff.mp hfb y).le
  omega

/-- Any multiset `φ` that is `FullyBelow` `τ` satisfies `φ.degree + Fintype.card X ≤ τ.degree`. -/
theorem degree_add_card_le_of_fullyBelow [Fintype X] {φ τ : X →₀ ℕ} (h : FullyBelow φ τ) :
    φ.degree + Fintype.card X ≤ τ.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, ← Finset.card_univ,
    ← Nat.mul_one Finset.univ.card, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun y _ ↦ fullyBelow_iff.mp h y

/-- Any multiset `φ` that is `FullyBelow` `τ` satisfies `φ.degree ≤ τ.degree - Fintype.card X`. -/
theorem degree_le_tsub_card_of_fullyBelow [Fintype X] {φ τ : X →₀ ℕ} (h : FullyBelow φ τ) :
    φ.degree ≤ τ.degree - Fintype.card X :=
  Nat.le_sub_of_add_le (degree_add_card_le_of_fullyBelow h)

/-- When `unitMultiset X ≤ τ`, membership `φ ∈ firstFullDraws τ x` is equivalent to
`φ ≤ τ - unitMultiset X` and `(τ - φ) x = 1`. -/
theorem mem_firstFullDraws_iff_le_tsub_unitMultiset [Fintype X] {τ φ : X →₀ ℕ}
    (hτ : unitMultiset X ≤ τ) {x : X} :
    φ ∈ firstFullDraws τ x ↔ φ ≤ τ - unitMultiset X ∧ (τ - φ) x = 1 := by
  rw [mem_firstFullDraws_iff, ← fullyBelow_iff_le_tsub_unitMultiset hτ]
  refine and_congr_right fun hfb ↦ ?_
  have hx : φ x < τ x := fullyBelow_iff.mp hfb x
  rw [Finsupp.tsub_apply]
  omega

/-- Binary characterization of `firstFullDraws τ 0` over `Fin 2` when `0 < τ 0`. -/
theorem firstFullDraws_fin2_zero {τ : Fin 2 →₀ ℕ} (h0 : 0 < τ 0) :
    firstFullDraws τ 0 = (Finset.range (τ 1)).map
      ⟨fun j ↦ Finsupp.single 0 (τ 0 - 1) + Finsupp.single 1 j, fun _ _ h ↦ by
        simpa using DFunLike.congr_fun h 1⟩ := by
  ext φ
  rw [mem_firstFullDraws_iff, fullyBelow_iff, Fin.forall_fin_two, Finset.mem_map]
  refine ⟨fun ⟨⟨_, h1⟩, h0eq⟩ ↦ ⟨φ 1, Finset.mem_range.mpr h1, ?_⟩, ?_⟩
  · ext i
    fin_cases i
    · simp [h0eq]
    · simp
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    simp [hj, h0]

/-- Binary characterization of `firstFullDraws τ 1` over `Fin 2` when `0 < τ 1`. -/
theorem firstFullDraws_fin2_one {τ : Fin 2 →₀ ℕ} (h1 : 0 < τ 1) :
    firstFullDraws τ 1 = (Finset.range (τ 0)).map
      ⟨fun i ↦ Finsupp.single 0 i + Finsupp.single 1 (τ 1 - 1), fun _ _ h ↦ by
        simpa using DFunLike.congr_fun h 0⟩ := by
  ext φ
  rw [mem_firstFullDraws_iff, fullyBelow_iff, Fin.forall_fin_two, Finset.mem_map]
  refine ⟨fun ⟨⟨h0, _⟩, h1eq⟩ ↦ ⟨φ 0, Finset.mem_range.mpr h0, ?_⟩, ?_⟩
  · ext i
    fin_cases i
    · simp
    · simp [h1eq]
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    simp [hi, h1]

/-- Sum over `firstFullDraws τ 0` for `τ : Fin 2 →₀ ℕ` with `0 < τ 0`. -/
theorem sum_firstFullDraws_fin2_zero {τ : Fin 2 →₀ ℕ} (h0 : 0 < τ 0)
    {M : Type*} [AddCommMonoid M] (f : (Fin 2 →₀ ℕ) → M) :
    ∑ φ ∈ firstFullDraws τ 0, f φ =
      ∑ j ∈ Finset.range (τ 1), f (Finsupp.single 0 (τ 0 - 1) + Finsupp.single 1 j) := by
  refine Finset.sum_bij (fun φ _ ↦ φ 1) (fun φ hφ ↦ ?_) ?_ ?_ (fun φ hφ ↦ ?_)
  · have h := (fullyBelow_iff.mp (mem_firstFullDraws_iff.mp hφ).1) 1
    exact Finset.mem_range.mpr h
  · intro φ₁ h1 φ₂ h2 heq
    have h0₁ := (mem_firstFullDraws_iff.mp h1).2
    have h0₂ := (mem_firstFullDraws_iff.mp h2).2
    ext i
    fin_cases i
    · exact h0₁.trans h0₂.symm
    · exact heq
  · intro j hj
    refine ⟨Finsupp.single 0 (τ 0 - 1) + Finsupp.single 1 j, ?_, by simp⟩
    rw [mem_firstFullDraws_iff, fullyBelow_iff, Fin.forall_fin_two]
    have hjlt : j < τ 1 := Finset.mem_range.mp hj
    exact ⟨⟨by simp; omega, by simp [hjlt]⟩, by simp⟩
  · have h0eq := (mem_firstFullDraws_iff.mp hφ).2
    congr 1
    ext i
    fin_cases i
    · simpa using h0eq
    · simp

/-- Sum over `firstFullDraws τ 1` for `τ : Fin 2 →₀ ℕ` with `0 < τ 1`. -/
theorem sum_firstFullDraws_fin2_one {τ : Fin 2 →₀ ℕ} (h1 : 0 < τ 1)
    {M : Type*} [AddCommMonoid M] (f : (Fin 2 →₀ ℕ) → M) :
    ∑ φ ∈ firstFullDraws τ 1, f φ =
      ∑ i ∈ Finset.range (τ 0), f (Finsupp.single 0 i + Finsupp.single 1 (τ 1 - 1)) := by
  refine Finset.sum_bij (fun φ _ ↦ φ 0) (fun φ hφ ↦ ?_) ?_ ?_ (fun φ hφ ↦ ?_)
  · have h := (fullyBelow_iff.mp (mem_firstFullDraws_iff.mp hφ).1) 0
    exact Finset.mem_range.mpr h
  · intro φ₁ h1' φ₂ h2' heq
    have h1₁ := (mem_firstFullDraws_iff.mp h1').2
    have h1₂ := (mem_firstFullDraws_iff.mp h2').2
    ext i
    fin_cases i
    · exact heq
    · exact h1₁.trans h1₂.symm
  · intro i hi
    refine ⟨Finsupp.single 0 i + Finsupp.single 1 (τ 1 - 1), ?_, by simp⟩
    rw [mem_firstFullDraws_iff, fullyBelow_iff, Fin.forall_fin_two]
    have hilt : i < τ 0 := Finset.mem_range.mp hi
    exact ⟨⟨by simp [hilt], by simp; omega⟩, by simp⟩
  · have h1eq := (mem_firstFullDraws_iff.mp hφ).2
    congr 1
    ext i
    fin_cases i
    · simp
    · simpa using h1eq

end FirstFullDraws

section FirstFullProbDefs

variable {X : Type*}

/-- If `φ` is strictly coordinatewise below `τ` and `τ ≤ υ`, then `φ.degree ≤ υ.degree`. -/
theorem degree_le_of_fullyBelow_le {φ τ υ : X →₀ ℕ}
    (hfb : FullyBelow φ τ) (hυ : τ ≤ υ) : φ.degree ≤ υ.degree := by
  classical
  have hle : φ ≤ υ := fun y ↦ (fullyBelow_iff.mp hfb y).le.trans (hυ y)
  have hdeg := congr_arg Finsupp.degree (_root_.add_tsub_cancel_of_le hle)
  rw [map_add] at hdeg
  omega

/-- If `unitMultiset X ≤ τ ≤ υ` and `φ` is strictly coordinatewise below `τ`, then `υ - φ ≠ 0`. -/
theorem tsub_ne_zero_of_unitMultiset_le [Fintype X] {φ τ υ : X →₀ ℕ}
    (hτ : unitMultiset X ≤ τ) (hυ : τ ≤ υ) (hfb : FullyBelow φ τ) (x : X) :
    υ - φ ≠ 0 := by
  have hle : φ ≤ τ - unitMultiset X := (fullyBelow_iff_le_tsub_unitMultiset hτ).mp hfb
  have hx1 : 1 ≤ τ x := by simpa using hτ x
  have hφx : φ x ≤ τ x - 1 := by simpa [Finsupp.tsub_apply] using hle x
  have hυx : τ x ≤ υ x := hυ x
  intro h0
  have hsub0 := DFunLike.congr_fun h0 x
  rw [Finsupp.tsub_apply, Finsupp.zero_apply] at hsub0
  omega

/-- Adding any multiset `φ` to a nonzero multiset `υ ≠ 0` yields a nonzero multiset `υ + φ`. -/
theorem add_ne_zero_left {υ : X →₀ ℕ} (hυ : υ ≠ 0) (φ : X →₀ ℕ) : υ + φ ≠ 0 := by
  intro h
  apply hυ
  ext x
  have hx : υ x + φ x = 0 := by simpa using DFunLike.congr_fun h x
  rw [Finsupp.zero_apply]
  omega

/-- Multinomial first-full probability of colour `x` filling tube `τ x` first under i.i.d. draws
from `ω : PMF X`, defined without requiring full support on `ω`. -/
def mnffProb [Fintype X] (ω : PMF X) (τ : X →₀ ℕ) (x : X) : ℝ≥0∞ :=
  ∑ φ ∈ firstFullDraws τ x, multinomialPMF φ.degree ω φ * ω x

theorem mnffProb_def [Fintype X] (ω : PMF X) (τ : X →₀ ℕ) (x : X) :
    mnffProb ω τ x = ∑ φ ∈ firstFullDraws τ x, multinomialPMF φ.degree ω φ * ω x := by rfl

/-- Expanded pointwise multinomial first-full probability formula. -/
theorem mnffProb_apply [Fintype X] (ω : PMF X) (τ : X →₀ ℕ) (x : X) :
    mnffProb ω τ x =
      ∑ φ ∈ firstFullDraws τ x, (φ.multinomial : ℝ≥0∞) * (∏ y : X, ω y ^ φ y) * ω x := by
  rw [mnffProb_def]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [multinomialPMF_apply_fintype φ.degree ω rfl]

/-- Finiteness of `mnffProb ω τ x`. -/
theorem mnffProb_ne_top [Fintype X] (ω : PMF X) (τ : X →₀ ℕ) (x : X) :
    mnffProb ω τ x ≠ ⊤ := by
  rw [mnffProb_def]
  exact ENNReal.sum_ne_top.mpr fun φ _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

/-- Real-valued pointwise formula for `mnffProb ω τ x`. -/
@[grind =]
theorem toReal_mnffProb_apply [Fintype X] (ω : PMF X) (τ : X →₀ ℕ) (x : X) :
    (mnffProb ω τ x).toReal =
      ∑ φ ∈ firstFullDraws τ x,
        (φ.multinomial : ℝ) * (∏ y : X, (ω y).toReal ^ φ y) * (ω x).toReal := by
  rw [mnffProb_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_prod]
    simp_rw [ENNReal.toReal_pow]
  · intro φ _
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ?_)
      (PMF.apply_ne_top ω x)
    exact ENNReal.prod_ne_top fun y _ ↦ ENNReal.pow_ne_top (PMF.apply_ne_top ω y)

/-- Hypergeometric first-full probability of colour `x` filling tube `τ x` first from an urn
`υ ≥ τ ≥ unitMultiset X` under draws without replacement. -/
def hgffProb [Fintype X] (υ τ : X →₀ ℕ) (hτ : unitMultiset X ≤ τ) (hυ : τ ≤ υ)
    (x : X) : ℝ≥0∞ :=
  let _ : DecidablePred (FullyBelow · τ) := Classical.decPred _
  ∑ φ ∈ firstFullDraws τ x,
    if hfb : FullyBelow φ τ then
      hypergeometricPMF φ.degree υ (degree_le_of_fullyBelow_le hfb hυ) φ *
        flrnPMF (υ - φ) (tsub_ne_zero_of_unitMultiset_le hτ hυ hfb x) x
    else 0

theorem hgffProb_def [Fintype X] (υ τ : X →₀ ℕ) (hτ : unitMultiset X ≤ τ) (hυ : τ ≤ υ)
    (x : X) :
    hgffProb υ τ hτ hυ x =
      (let _ : DecidablePred (FullyBelow · τ) := Classical.decPred _
      ∑ φ ∈ firstFullDraws τ x,
        if hfb : FullyBelow φ τ then
          hypergeometricPMF φ.degree υ (degree_le_of_fullyBelow_le hfb hυ) φ *
            flrnPMF (υ - φ) (tsub_ne_zero_of_unitMultiset_le hτ hυ hfb x) x
        else 0) := by rfl

/-- Expanded pointwise hypergeometric first-full probability formula. -/
theorem hgffProb_apply [Fintype X] (υ τ : X →₀ ℕ) (hτ : unitMultiset X ≤ τ) (hυ : τ ≤ υ)
    (x : X) :
    hgffProb υ τ hτ hυ x =
      ∑ φ ∈ firstFullDraws τ x,
        ((multisetChoose υ φ : ℝ≥0∞) / (υ.degree.choose φ.degree : ℝ≥0∞)) *
          (((υ - φ) x : ℝ≥0∞) / ((υ - φ).degree : ℝ≥0∞)) := by
  rw [hgffProb_def]
  dsimp only
  refine Finset.sum_congr rfl fun φ hφ ↦ ?_
  have hfb : FullyBelow φ τ := (mem_firstFullDraws_iff.mp hφ).1
  rw [dite_eq_left hfb, hypergeometricPMF_apply, ite_eq_left rfl, flrnPMF_apply]

/-- Finiteness of `hgffProb υ τ hτ hυ x`. -/
theorem hgffProb_ne_top [Fintype X] (υ τ : X →₀ ℕ) (hτ : unitMultiset X ≤ τ) (hυ : τ ≤ υ)
    (x : X) : hgffProb υ τ hτ hυ x ≠ ⊤ := by
  rw [hgffProb_def]
  dsimp only
  refine ENNReal.sum_ne_top.mpr fun φ _ ↦ ?_
  split_ifs
  · exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  · simp

/-- Real-valued pointwise formula for `hgffProb υ τ hτ hυ x`. -/
@[grind =]
theorem toReal_hgffProb_apply [Fintype X] (υ τ : X →₀ ℕ) (hτ : unitMultiset X ≤ τ) (hυ : τ ≤ υ)
    (x : X) :
    (hgffProb υ τ hτ hυ x).toReal =
      ∑ φ ∈ firstFullDraws τ x,
        ((multisetChoose υ φ : ℝ) / (υ.degree.choose φ.degree : ℝ)) *
          (((υ - φ) x : ℝ) / ((υ - φ).degree : ℝ)) := by
  have hfin : ∀ φ ∈ firstFullDraws τ x,
      ((multisetChoose υ φ : ℝ≥0∞) / (υ.degree.choose φ.degree : ℝ≥0∞)) *
        (((υ - φ) x : ℝ≥0∞) / ((υ - φ).degree : ℝ≥0∞)) ≠ ⊤ := by
    intro φ hφ
    have hfb : FullyBelow φ τ := (mem_firstFullDraws_iff.mp hφ).1
    have hdeg := degree_le_of_fullyBelow_le hfb hυ
    have hne := tsub_ne_zero_of_unitMultiset_le hτ hυ hfb x
    have hhyp : ((multisetChoose υ φ : ℝ≥0∞) / (υ.degree.choose φ.degree : ℝ≥0∞)) =
        hypergeometricPMF φ.degree υ hdeg φ := by
      rw [hypergeometricPMF_apply, ite_eq_left rfl]
    have hflrn : (((υ - φ) x : ℝ≥0∞) / ((υ - φ).degree : ℝ≥0∞)) =
        flrnPMF (υ - φ) hne x := (flrnPMF_apply (υ - φ) hne x).symm
    rw [hhyp, hflrn]
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [hgffProb_apply, ENNReal.toReal_sum hfin]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- Pólya first-full probability of colour `x` filling tube `τ x` first from an arbitrary nonzero
urn `υ ≠ 0` under draws with reinforcement. -/
def plffProb [Fintype X] (υ τ : X →₀ ℕ) (hυ : υ ≠ 0) (x : X) : ℝ≥0∞ :=
  ∑ φ ∈ firstFullDraws τ x,
    polyaPMF φ.degree υ hυ φ * flrnPMF (υ + φ) (add_ne_zero_left hυ φ) x

theorem plffProb_def [Fintype X] (υ τ : X →₀ ℕ) (hυ : υ ≠ 0) (x : X) :
    plffProb υ τ hυ x =
      ∑ φ ∈ firstFullDraws τ x,
        polyaPMF φ.degree υ hυ φ * flrnPMF (υ + φ) (add_ne_zero_left hυ φ) x := by rfl

/-- Expanded pointwise Pólya first-full probability formula for an arbitrary nonzero urn
`υ ≠ 0`. -/
theorem plffProb_apply [Fintype X] (υ τ : X →₀ ℕ) (hυ : υ ≠ 0) (x : X) :
    plffProb υ τ hυ x =
      ∑ φ ∈ firstFullDraws τ x,
        (if ∀ y ∈ φ.support, υ y ≠ 0 then
          (multisetMultichoose υ φ : ℝ≥0∞) / (υ.degree.multichoose φ.degree : ℝ≥0∞)
        else 0) * (((υ + φ) x : ℝ≥0∞) / ((υ + φ).degree : ℝ≥0∞)) := by
  rw [plffProb_def]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [polyaPMF_apply, flrnPMF_apply]
  simp

/-- Specialized pointwise Pólya first-full probability formula when `unitMultiset X ≤ υ`. -/
theorem plffProb_apply_of_unitMultiset_le [Fintype X] {υ : X →₀ ℕ} (hυ : unitMultiset X ≤ υ)
    (τ : X →₀ ℕ) (x : X) :
    plffProb υ τ (fun h0 ↦ by
      have hx : 1 ≤ υ x := by simpa using hυ x
      simp [h0] at hx) x =
      ∑ φ ∈ firstFullDraws τ x,
        ((multisetMultichoose υ φ : ℝ≥0∞) / (υ.degree.multichoose φ.degree : ℝ≥0∞)) *
          (((υ + φ) x : ℝ≥0∞) / ((υ + φ).degree : ℝ≥0∞)) := by
  rw [plffProb_apply]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  have hsupp : ∀ y ∈ φ.support, υ y ≠ 0 := fun y _ ↦ by
    have hy : 1 ≤ υ y := by simpa using hυ y
    omega
  rw [ite_eq_left hsupp]

/-- Finiteness of `plffProb υ τ hυ x`. -/
theorem plffProb_ne_top [Fintype X] (υ τ : X →₀ ℕ) (hυ : υ ≠ 0) (x : X) :
    plffProb υ τ hυ x ≠ ⊤ := by
  rw [plffProb_def]
  exact ENNReal.sum_ne_top.mpr fun φ _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

/-- Real-valued pointwise formula for `plffProb υ τ hυ x`. -/
@[grind =]
theorem toReal_plffProb_apply [Fintype X] (υ τ : X →₀ ℕ) (hυ : υ ≠ 0) (x : X) :
    (plffProb υ τ hυ x).toReal =
      ∑ φ ∈ firstFullDraws τ x,
        (if ∀ y ∈ φ.support, υ y ≠ 0 then
          (multisetMultichoose υ φ : ℝ) / (υ.degree.multichoose φ.degree : ℝ)
        else 0) * (((υ + φ) x : ℝ) / ((υ + φ).degree : ℝ)) := by
  have hfin : ∀ φ ∈ firstFullDraws τ x,
      polyaPMF φ.degree υ hυ φ * flrnPMF (υ + φ) (add_ne_zero_left hυ φ) x ≠ ⊤ :=
    fun φ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [plffProb_def, ENNReal.toReal_sum hfin]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [ENNReal.toReal_mul, toReal_polyaPMF_apply, toReal_flrnPMF_apply]
  simp

/-- Real-valued pointwise formula for `plffProb υ τ _ x` when `unitMultiset X ≤ υ`. -/
@[grind =]
theorem toReal_plffProb_apply_of_unitMultiset_le [Fintype X] {υ : X →₀ ℕ}
    (hυ : unitMultiset X ≤ υ) (τ : X →₀ ℕ) (x : X) :
    (plffProb υ τ (fun h0 ↦ by
      have hx : 1 ≤ υ x := by simpa using hυ x
      simp [h0] at hx) x).toReal =
      ∑ φ ∈ firstFullDraws τ x,
        ((multisetMultichoose υ φ : ℝ) / (υ.degree.multichoose φ.degree : ℝ)) *
          (((υ + φ) x : ℝ) / ((υ + φ).degree : ℝ)) := by
  rw [toReal_plffProb_apply]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  have hsupp : ∀ y ∈ φ.support, υ y ≠ 0 := fun y _ ↦ by
    have hy : 1 ≤ υ y := by simpa using hυ y
    omega
  rw [ite_eq_left hsupp]

end FirstFullProbDefs

section ExamplesAndBenchmarks

private lemma ennreal_sub_div (a b : ℕ) (hab : a ≤ b) (hb : b ≠ 0) :
    (1 : ℝ≥0∞) - (a : ℝ≥0∞) / (b : ℝ≥0∞) = ((b - a : ℕ) : ℝ≥0∞) / (b : ℝ≥0∞) := by
  refine (ENNReal.eq_sub_of_add_eq (ENNReal.div_ne_top (by simp) (by positivity)) ?_).symm
  rw [← ENNReal.add_div, ← Nat.cast_add, Nat.sub_add_cancel hab]
  exact ENNReal.div_self (by positivity) (by simp)

private lemma ennreal_eq_of_toReal_div {z : ℝ≥0∞} (hz : z ≠ ⊤) {p q : ℕ} (hq : q ≠ 0)
    (h : z.toReal = (p : ℝ) / (q : ℝ)) : z = (p : ℝ≥0∞) / (q : ℝ≥0∞) := by
  rw [← ENNReal.toReal_eq_toReal_iff' hz (ENNReal.div_ne_top (by simp) (by positivity)),
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  exact h

private lemma multinomial_fin2 (a b : ℕ) :
    (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b).multinomial = (a + b).choose a := by
  set φ : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
  have hdeg : φ.degree = a + b := by simp [φ]
  have hfac : multisetFactorial φ = a.factorial * b.factorial := by
    rw [multisetFactorial_eq_prod_of_support_subset (Finset.subset_univ _), Fin.prod_univ_two]
    simp [φ]
  have h1 := multisetFactorial_mul_multinomial φ
  have hsub : a ≤ a + b := Nat.le_add_right a b
  have h2 := Nat.choose_mul_factorial_mul_factorial hsub
  rw [Nat.add_sub_cancel_left] at h2
  rw [hfac, hdeg] at h1
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos a.factorial_pos b.factorial_pos) (by linarith)

private lemma fin3_triple_apply (a b c : ℕ) :
    let φ : Fin 3 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c
    φ 0 = a ∧ φ 1 = b ∧ φ 2 = c := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

private lemma fin3_triple_degree (a b c : ℕ) :
    (Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b + Finsupp.single 2 c).degree =
      a + b + c := by
  simp

private lemma multinomial_fin3 (a b c : ℕ) :
    (Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b + Finsupp.single 2 c).multinomial =
      (a + b + c).factorial / (a.factorial * b.factorial * c.factorial) := by
  set φ : Fin 3 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c
  have hdeg : φ.degree = a + b + c := fin3_triple_degree a b c
  have hfac : multisetFactorial φ = a.factorial * b.factorial * c.factorial := by
    rw [multisetFactorial_eq_prod_of_support_subset (Finset.subset_univ _), Fin.prod_univ_three]
    simp [φ, mul_assoc]
  rw [multinomial_eq_factorial_div_multisetFactorial, hdeg, hfac]

private lemma multisetChoose_fin3 (u0 u1 u2 a b c : ℕ) :
    multisetChoose
        (Finsupp.single (0 : Fin 3) u0 + Finsupp.single 1 u1 + Finsupp.single 2 u2)
        (Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b + Finsupp.single 2 c) =
      u0.choose a * u1.choose b * u2.choose c := by
  rw [multisetChoose_eq_prod_univ, Fin.prod_univ_three]
  simp

private lemma multisetMultichoose_fin3 {u0 u1 u2 : ℕ} (h0 : u0 ≠ 0) (h1 : u1 ≠ 0) (h2 : u2 ≠ 0)
    (a b c : ℕ) :
    multisetMultichoose
        (Finsupp.single (0 : Fin 3) u0 + Finsupp.single 1 u1 + Finsupp.single 2 u2)
        (Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b + Finsupp.single 2 c) =
      u0.multichoose a * u1.multichoose b * u2.multichoose c := by
  have hsupp :
      (Finsupp.single (0 : Fin 3) u0 + Finsupp.single 1 u1 + Finsupp.single 2 u2).support =
        Finset.univ := by
    ext i
    fin_cases i <;> simp [h0, h1, h2]
  rw [multisetMultichoose_def, hsupp, Fin.prod_univ_three]
  simp

private lemma fin3_add_one_ne_add_two (c : Fin 3) : c + 1 ≠ c + 2 := by revert c; decide
private lemma fin3_ne_add_one (c : Fin 3) : c ≠ c + 1 := by revert c; decide
private lemma fin3_ne_add_two (c : Fin 3) : c ≠ c + 2 := by revert c; decide
private lemma fin3_cyclic_mem (c i : Fin 3) : i = c ∨ i = c + 1 ∨ i = c + 2 := by
  revert c i; decide

private lemma sum_firstFullDraws_fin3 {M : Type*} [AddCommMonoid M]
    {τ : Fin 3 →₀ ℕ} {c : Fin 3} (hc : 0 < τ c) (f : (Fin 3 →₀ ℕ) → M) :
    ∑ φ ∈ firstFullDraws τ c, f φ =
      ∑ a ∈ Finset.range (τ (c + 1)), ∑ b ∈ Finset.range (τ (c + 2)),
        f (Finsupp.single c (τ c - 1) + Finsupp.single (c + 1) a + Finsupp.single (c + 2) b) := by
  have h01 : c ≠ c + 1 := fin3_ne_add_one c
  have h02 : c ≠ c + 2 := fin3_ne_add_two c
  have h12 : c + 1 ≠ c + 2 := fin3_add_one_ne_add_two c
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun φ _ ↦ (φ (c + 1), φ (c + 2))) (fun φ hφ ↦ ?_) ?_ ?_ (fun φ hφ ↦ ?_)
  · have hfb := fullyBelow_iff.mp (mem_firstFullDraws_iff.mp hφ).1
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hfb (c + 1)),
      Finset.mem_range.mpr (hfb (c + 2))⟩
  · intro φ₁ h1 φ₂ h2 heq
    obtain ⟨h1', h2'⟩ := Prod.ext_iff.mp heq
    have hc1 := (mem_firstFullDraws_iff.mp h1).2
    have hc2 := (mem_firstFullDraws_iff.mp h2).2
    ext i
    rcases fin3_cyclic_mem c i with rfl | rfl | rfl
    · exact hc1.trans hc2.symm
    · exact h1'
    · exact h2'
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have ha' : a < τ (c + 1) := Finset.mem_range.mp ha
    have hb' : b < τ (c + 2) := Finset.mem_range.mp hb
    refine ⟨Finsupp.single c (τ c - 1) + Finsupp.single (c + 1) a + Finsupp.single (c + 2) b,
      ?_, ?_⟩
    · rw [mem_firstFullDraws_iff, fullyBelow_iff]
      refine ⟨fun i ↦ ?_, by simp [h01, h02]⟩
      rcases fin3_cyclic_mem c i with rfl | rfl | rfl
      · simp [h01, h02]; omega
      · simp [h01.symm, ha']
      · simp [h02.symm, hb']
    · ext <;> simp [h01.symm, h02.symm, h12, h12.symm]
  · have hc_eq := (mem_firstFullDraws_iff.mp hφ).2
    congr 1
    ext i
    rcases fin3_cyclic_mem c i with rfl | rfl | rfl <;>
      simp [hc_eq, h01, h02, h01.symm, h02.symm, h12, h12.symm]

private lemma sum_firstFullDraws_fin3_zero {M : Type*} [AddCommMonoid M]
    {τ : Fin 3 →₀ ℕ} (h0 : 0 < τ 0) (f : (Fin 3 →₀ ℕ) → M) :
    ∑ φ ∈ firstFullDraws τ 0, f φ =
      ∑ b ∈ Finset.range (τ 1), ∑ d ∈ Finset.range (τ 2),
        f (Finsupp.single 0 (τ 0 - 1) + Finsupp.single 1 b + Finsupp.single 2 d) :=
  sum_firstFullDraws_fin3 h0 f

private lemma sum_firstFullDraws_fin3_one {M : Type*} [AddCommMonoid M]
    {τ : Fin 3 →₀ ℕ} (h1 : 0 < τ 1) (f : (Fin 3 →₀ ℕ) → M) :
    ∑ φ ∈ firstFullDraws τ 1, f φ =
      ∑ d ∈ Finset.range (τ 2), ∑ a ∈ Finset.range (τ 0),
        f (Finsupp.single 0 a + Finsupp.single 1 (τ 1 - 1) + Finsupp.single 2 d) := by
  rw [sum_firstFullDraws_fin3 h1 f, show (1 + 1 : Fin 3) = 2 from rfl,
    show (1 + 2 : Fin 3) = 0 from rfl]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1; ac_rfl

private lemma sum_firstFullDraws_fin3_two {M : Type*} [AddCommMonoid M]
    {τ : Fin 3 →₀ ℕ} (h2 : 0 < τ 2) (f : (Fin 3 →₀ ℕ) → M) :
    ∑ φ ∈ firstFullDraws τ 2, f φ =
      ∑ a ∈ Finset.range (τ 0), ∑ b ∈ Finset.range (τ 1),
        f (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 (τ 2 - 1)) := by
  rw [sum_firstFullDraws_fin3 h2 f, show (2 + 1 : Fin 3) = 0 from rfl,
    show (2 + 2 : Fin 3) = 1 from rfl]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1; ac_rfl

private lemma sum_firstFullDraws_two_all {M : Type*} [AddCommMonoid M]
    (f : (Fin 3 →₀ ℕ) → M) (c : Fin 3) :
    ∑ φ ∈ firstFullDraws
        (Finsupp.single (0 : Fin 3) 2 + Finsupp.single 1 2 + Finsupp.single 2 2) c, f φ =
      ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2,
        f (Finsupp.single c 1 + Finsupp.single (c + 1) a + Finsupp.single (c + 2) b) := by
  let τ : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2 + Finsupp.single 2 2
  have hτ : ∀ i : Fin 3, τ i = 2 := fun i ↦ by fin_cases i <;> simp [τ]
  rw [sum_firstFullDraws_fin3 (τ := τ) (by rw [hτ c]; decide) f, hτ c, hτ (c + 1), hτ (c + 2)]

private lemma sum_firstFullDraws_fin3_two_zero {M : Type*} [AddCommMonoid M]
    (f : (Fin 3 →₀ ℕ) → M) :
    ∑ φ ∈ firstFullDraws
        (Finsupp.single (0 : Fin 3) 2 + Finsupp.single 1 2 + Finsupp.single 2 2) 0, f φ =
      f (Finsupp.single 0 1 + Finsupp.single 1 0 + Finsupp.single 2 0) +
        f (Finsupp.single 0 1 + Finsupp.single 1 0 + Finsupp.single 2 1) +
        (f (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 0) +
          f (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1)) := by
  rw [sum_firstFullDraws_two_all]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finsupp.single_zero, add_zero,
    zero_add]

private lemma sum_firstFullDraws_fin3_two_one {M : Type*} [AddCommMonoid M]
    (f : (Fin 3 →₀ ℕ) → M) :
    ∑ φ ∈ firstFullDraws
        (Finsupp.single (0 : Fin 3) 2 + Finsupp.single 1 2 + Finsupp.single 2 2) 1, f φ =
      f (Finsupp.single 0 0 + Finsupp.single 1 1 + Finsupp.single 2 0) +
        f (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 0) +
        (f (Finsupp.single 0 0 + Finsupp.single 1 1 + Finsupp.single 2 1) +
          f (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1)) := by
  rw [sum_firstFullDraws_two_all]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finsupp.single_zero, add_zero,
    zero_add]
  rw [show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl]
  congr! 2 <;> ac_rfl

private lemma sum_firstFullDraws_fin3_two_two {M : Type*} [AddCommMonoid M]
    (f : (Fin 3 →₀ ℕ) → M) :
    ∑ φ ∈ firstFullDraws
        (Finsupp.single (0 : Fin 3) 2 + Finsupp.single 1 2 + Finsupp.single 2 2) 2, f φ =
      f (Finsupp.single 0 0 + Finsupp.single 1 0 + Finsupp.single 2 1) +
        f (Finsupp.single 0 0 + Finsupp.single 1 1 + Finsupp.single 2 1) +
        (f (Finsupp.single 0 1 + Finsupp.single 1 0 + Finsupp.single 2 1) +
          f (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1)) := by
  rw [sum_firstFullDraws_two_all]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finsupp.single_zero, add_zero,
    zero_add]
  rw [show (2 + 1 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl]
  congr! 2 <;> ac_rfl

private lemma mn_term_fin3 (ω : PMF (Fin 3)) (c : Fin 3) (a b d : ℕ) :
    ((Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b + Finsupp.single 2 d).multinomial : ℝ) *
        (∏ y : Fin 3,
          (ω y).toReal ^
            ((Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b + Finsupp.single 2 d :
              Fin 3 →₀ ℕ) y)) *
        (ω c).toReal =
      (((a + b + d).factorial / (a.factorial * b.factorial * d.factorial) : ℕ) : ℝ) *
        ((ω 0).toReal ^ a * (ω 1).toReal ^ b * (ω 2).toReal ^ d) * (ω c).toReal := by
  rw [multinomial_fin3, Fin.prod_univ_three, (fin3_triple_apply a b d).1,
    (fin3_triple_apply a b d).2.1, (fin3_triple_apply a b d).2.2, mul_assoc]

private lemma hg_term_fin3 (u0 u1 u2 : ℕ) (c : Fin 3) (a b d : ℕ)
    (ha : a ≤ u0) (hb : b ≤ u1) (hd : d ≤ u2) :
    ((multisetChoose
        (Finsupp.single (0 : Fin 3) u0 + Finsupp.single 1 u1 + Finsupp.single 2 u2)
        (Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b + Finsupp.single 2 d) : ℝ) /
      ((Finsupp.single (0 : Fin 3) u0 + Finsupp.single 1 u1 + Finsupp.single 2 u2).degree.choose
        (Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b + Finsupp.single 2 d).degree : ℝ)) *
        (((Finsupp.single (0 : Fin 3) u0 + Finsupp.single 1 u1 + Finsupp.single 2 u2 -
            (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 d) : Fin 3 →₀ ℕ) c : ℝ) /
          ((Finsupp.single (0 : Fin 3) u0 + Finsupp.single 1 u1 + Finsupp.single 2 u2 -
            (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 d)).degree : ℝ)) =
      ((u0.choose a * u1.choose b * u2.choose d : ℕ) : ℝ) /
          (((u0 + u1 + u2).choose (a + b + d) : ℕ) : ℝ) *
        ((if c = 0 then (u0 - a : ℕ) else if c = 1 then (u1 - b : ℕ)
          else (u2 - d : ℕ) : ℕ) : ℝ) /
          ((u0 + u1 + u2 - (a + b + d) : ℕ) : ℝ) := by
  set υ : Fin 3 →₀ ℕ := Finsupp.single 0 u0 + Finsupp.single 1 u1 + Finsupp.single 2 u2
  set φ : Fin 3 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 d
  have hle : φ ≤ υ := fun i ↦ by
    fin_cases i
    · simpa [υ, φ] using ha
    · simpa [υ, φ] using hb
    · simpa [υ, φ] using hd
  rw [multisetChoose_fin3, fin3_triple_degree, fin3_triple_degree, degree_tsub_of_le hle,
    fin3_triple_degree, fin3_triple_degree, Finsupp.tsub_apply, mul_div_assoc]
  congr 2
  fin_cases c <;> simp [υ, φ]

private lemma pl_term_fin3 (u0 u1 u2 : ℕ) (h0 : u0 ≠ 0) (h1 : u1 ≠ 0) (h2 : u2 ≠ 0)
    (c : Fin 3) (a b d : ℕ) :
    ((multisetMultichoose
        (Finsupp.single (0 : Fin 3) u0 + Finsupp.single 1 u1 + Finsupp.single 2 u2)
        (Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b + Finsupp.single 2 d) : ℝ) /
      ((Finsupp.single (0 : Fin 3) u0 + Finsupp.single 1 u1 +
          Finsupp.single 2 u2).degree.multichoose
        (Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b + Finsupp.single 2 d).degree : ℝ)) *
        (((Finsupp.single (0 : Fin 3) u0 + Finsupp.single 1 u1 + Finsupp.single 2 u2 +
            (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 d) : Fin 3 →₀ ℕ) c : ℝ) /
          ((Finsupp.single (0 : Fin 3) u0 + Finsupp.single 1 u1 + Finsupp.single 2 u2 +
            (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 d)).degree : ℝ)) =
      ((u0.multichoose a * u1.multichoose b * u2.multichoose d : ℕ) : ℝ) /
          (((u0 + u1 + u2).multichoose (a + b + d) : ℕ) : ℝ) *
        ((if c = 0 then u0 + a else if c = 1 then u1 + b else u2 + d : ℕ) : ℝ) /
          ((u0 + u1 + u2 + (a + b + d) : ℕ) : ℝ) := by
  set υ : Fin 3 →₀ ℕ := Finsupp.single 0 u0 + Finsupp.single 1 u1 + Finsupp.single 2 u2
  set φ : Fin 3 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 d
  rw [multisetMultichoose_fin3 h0 h1 h2, fin3_triple_degree, fin3_triple_degree, map_add,
    fin3_triple_degree, fin3_triple_degree, Finsupp.add_apply, mul_div_assoc]
  congr 2
  fin_cases c <;> simp [υ, φ]

/-- Worked two-colour multinomial first-full example for `ω = (1/3)|0⟩ + (2/3)|1⟩` and tubes
`τ = 2|0⟩ + 3|1⟩`, yielding `11/27` and `16/27`. -/
theorem firstFull_example_mulnom :
    let ω : PMF (Fin 2) := binaryPMF (1 / 3) (by norm_num)
    let τ : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 3
    mnffProb ω τ 0 = 11 / 27 ∧ mnffProb ω τ 1 = 16 / 27 := by
  dsimp only
  set ω : PMF (Fin 2) := binaryPMF (1 / 3) (by norm_num)
  set τ : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 3
  have hω0 : (ω 0).toReal = 1 / 3 := by
    rw [binaryPMF_zero, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have hω1 : (ω 1).toReal = 2 / 3 := by
    rw [binaryPMF_one, show (1 : ℝ≥0∞) - 1 / 3 = 2 / 3 from by
      simpa using ennreal_sub_div 1 3 (by decide) (by decide),
      ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
  have hτ0 : τ 0 = 2 := by simp [τ]
  have hτ1 : τ 1 = 3 := by simp [τ]
  refine ⟨ennreal_eq_of_toReal_div (mnffProb_ne_top _ _ _) (by decide) ?_,
    ennreal_eq_of_toReal_div (mnffProb_ne_top _ _ _) (by decide) ?_⟩
  · rw [toReal_mnffProb_apply, sum_firstFullDraws_fin2_zero (by rw [hτ0]; decide), hτ0, hτ1]
    simp only [Fin.prod_univ_two, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add, hω0, hω1,
      multinomial_fin2]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]
    norm_num [Nat.choose]
  · rw [toReal_mnffProb_apply, sum_firstFullDraws_fin2_one (by rw [hτ1]; decide), hτ0, hτ1]
    simp only [Fin.prod_univ_two, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add, hω0, hω1,
      multinomial_fin2]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]

/-- Worked two-colour hypergeometric first-full example for urn `υ = 3|0⟩ + 6|1⟩` and tubes
`τ = 2|0⟩ + 3|1⟩`, yielding `17/42` and `25/42`. -/
theorem firstFull_example_hypgeom :
    let υ : Fin 2 →₀ ℕ := Finsupp.single 0 3 + Finsupp.single 1 6
    let τ : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 3
    let hτ : unitMultiset (Fin 2) ≤ τ := fun i ↦ by fin_cases i <;> simp [τ]
    let hυ : τ ≤ υ := fun i ↦ by fin_cases i <;> simp [υ, τ]
    hgffProb υ τ hτ hυ 0 = 17 / 42 ∧ hgffProb υ τ hτ hυ 1 = 25 / 42 := by
  dsimp only
  set υ : Fin 2 →₀ ℕ := Finsupp.single 0 3 + Finsupp.single 1 6
  set τ : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 3
  let hτ : unitMultiset (Fin 2) ≤ τ := fun i ↦ by fin_cases i <;> simp [τ]
  let hυ : τ ≤ υ := fun i ↦ by fin_cases i <;> simp [υ, τ]
  have hτ0 : τ 0 = 2 := by simp [τ]
  have hτ1 : τ 1 = 3 := by simp [τ]
  refine ⟨ennreal_eq_of_toReal_div (hgffProb_ne_top _ _ _ _ _) (by decide) ?_,
    ennreal_eq_of_toReal_div (hgffProb_ne_top _ _ _ _ _) (by decide) ?_⟩
  · rw [toReal_hgffProb_apply, sum_firstFullDraws_fin2_zero (by rw [hτ0]; decide), hτ0, hτ1]
    simp_rw [multisetChoose_eq_prod_univ, Fin.prod_univ_two, Finsupp.degree_eq_sum,
      Fin.sum_univ_two, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]
    norm_num [Nat.choose]
  · rw [toReal_hgffProb_apply, sum_firstFullDraws_fin2_one (by rw [hτ1]; decide), hτ0, hτ1]
    simp_rw [multisetChoose_eq_prod_univ, Fin.prod_univ_two, Finsupp.degree_eq_sum,
      Fin.sum_univ_two, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]

/-- Worked two-colour Pólya first-full example for urn `υ = 1|0⟩ + 1|1⟩` and tubes
`τ = 2|0⟩ + 3|1⟩`, yielding `3/5` and `2/5`. -/
theorem firstFull_example_polya :
    let υ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    let τ : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 3
    let hυ : υ ≠ 0 := by intro h; simpa [υ] using DFunLike.congr_fun h 0
    plffProb υ τ hυ 0 = 3 / 5 ∧ plffProb υ τ hυ 1 = 2 / 5 := by
  dsimp only
  set υ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  set τ : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 3
  have hυ_le : unitMultiset (Fin 2) ≤ υ := fun i ↦ by fin_cases i <;> simp [υ]
  have hsupp : υ.support = Finset.univ := by ext i; fin_cases i <;> simp [υ]
  have hυ0 : υ 0 = 1 := by simp [υ]
  have hυ1 : υ 1 = 1 := by simp [υ]
  have hτ0 : τ 0 = 2 := by simp [τ]
  have hτ1 : τ 1 = 3 := by simp [τ]
  refine ⟨ennreal_eq_of_toReal_div (plffProb_ne_top _ _ _ _) (by decide) ?_,
    ennreal_eq_of_toReal_div (plffProb_ne_top _ _ _ _) (by decide) ?_⟩
  · rw [toReal_plffProb_apply_of_unitMultiset_le hυ_le,
      sum_firstFullDraws_fin2_zero (by rw [hτ0]; decide), hτ0, hτ1]
    simp_rw [multisetMultichoose_def, hsupp, Fin.prod_univ_two, Finsupp.degree_eq_sum,
      Fin.sum_univ_two, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add,
      hυ0, hυ1, Nat.multichoose_eq]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]
    norm_num [Nat.choose]
  · rw [toReal_plffProb_apply_of_unitMultiset_le hυ_le,
      sum_firstFullDraws_fin2_one (by rw [hτ1]; decide), hτ0, hτ1]
    simp_rw [multisetMultichoose_def, hsupp, Fin.prod_univ_two, Finsupp.degree_eq_sum,
      Fin.sum_univ_two, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add,
      hυ0, hυ1, Nat.multichoose_eq]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]

/-- Concrete three-colour first-full benchmarks for symmetric tubes `τ = 2|0⟩ + 2|1⟩ + 2|2⟩`
across the multinomial (`ω = ![1/3, 1/6, 1/2]`), hypergeometric (`υ = 8|0⟩ + 4|1⟩ + 12|2⟩`), and
Pólya (`υ = 1|0⟩ + 1|1⟩ + 1|2⟩`) drawing modes. -/
theorem firstFullDstFig_tau1_benchmarks :
    let τ : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2 + Finsupp.single 2 2
    let ω : PMF (Fin 3) := PMF.ofFintype (![1 / 3, 1 / 6, 1 / 2] : Fin 3 → ℝ≥0∞)
      (by
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        refine (ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.add_eq_top]) (by simp)).mp ?_
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨by simp, by simp⟩) (by simp),
          ENNReal.toReal_add (by simp) (by simp)]
        simp
        norm_num)
    let υ_hg : Fin 3 →₀ ℕ := Finsupp.single 0 8 + Finsupp.single 1 4 + Finsupp.single 2 12
    let hτ : unitMultiset (Fin 3) ≤ τ := fun i ↦ by fin_cases i <;> simp [τ]
    let hυ_hg : τ ≤ υ_hg := fun i ↦ by fin_cases i <;> simp [υ_hg, τ]
    let υ_pl : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
    let hυ_pl : υ_pl ≠ 0 := by intro h; simpa [υ_pl] using DFunLike.congr_fun h 0
    (mnffProb ω τ 0 = 17 / 54 ∧ mnffProb ω τ 1 = 11 / 108 ∧ mnffProb ω τ 2 = 7 / 12) ∧
      (hgffProb υ_hg τ hτ hυ_hg 0 = 79 / 253 ∧
        hgffProb υ_hg τ hτ hυ_hg 1 = 313 / 3542 ∧
        hgffProb υ_hg τ hτ hυ_hg 2 = 193 / 322) ∧
      (plffProb υ_pl τ hυ_pl 0 = 1 / 3 ∧
        plffProb υ_pl τ hυ_pl 1 = 1 / 3 ∧
        plffProb υ_pl τ hυ_pl 2 = 1 / 3) := by
  dsimp only
  set τ : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2 + Finsupp.single 2 2
  set ω : PMF (Fin 3) := PMF.ofFintype (![1 / 3, 1 / 6, 1 / 2] : Fin 3 → ℝ≥0∞)
    (by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine (ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.add_eq_top]) (by simp)).mp ?_
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨by simp, by simp⟩) (by simp),
        ENNReal.toReal_add (by simp) (by simp)]
      simp
      norm_num)
  set υ_hg : Fin 3 →₀ ℕ := Finsupp.single 0 8 + Finsupp.single 1 4 + Finsupp.single 2 12
  let hτ : unitMultiset (Fin 3) ≤ τ := fun i ↦ by fin_cases i <;> simp [τ]
  let hυ_hg : τ ≤ υ_hg := fun i ↦ by fin_cases i <;> simp [υ_hg, τ]
  set υ_pl : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
  have hυ_pl : unitMultiset (Fin 3) ≤ υ_pl := fun i ↦ by fin_cases i <;> simp [υ_pl]
  have hω0 : (ω 0).toReal = 1 / 3 := by simp [ω]
  have hω1 : (ω 1).toReal = 1 / 6 := by simp [ω]
  have hω2 : (ω 2).toReal = 1 / 2 := by simp [ω]
  have mk_mn : ∀ (c : Fin 3) (p q : ℕ) (hq : q ≠ 0),
      (mnffProb ω τ c).toReal = (p : ℝ) / (q : ℝ) →
      mnffProb ω τ c = (p : ℝ≥0∞) / (q : ℝ≥0∞) := fun c p q hq h ↦
    ennreal_eq_of_toReal_div (mnffProb_ne_top _ _ _) hq h
  have mk_hg : ∀ (c : Fin 3) (p q : ℕ) (hq : q ≠ 0),
      (hgffProb υ_hg τ hτ hυ_hg c).toReal = (p : ℝ) / (q : ℝ) →
      hgffProb υ_hg τ hτ hυ_hg c = (p : ℝ≥0∞) / (q : ℝ≥0∞) := fun c p q hq h ↦
    ennreal_eq_of_toReal_div (hgffProb_ne_top _ _ _ _ _) hq h
  have mk_pl : ∀ (c : Fin 3) (hne : υ_pl ≠ 0),
      (plffProb υ_pl τ hne c).toReal = 1 / 3 → plffProb υ_pl τ hne c = 1 / 3 := by
    intro c hne h
    refine (ENNReal.toReal_eq_toReal_iff' (plffProb_ne_top _ _ _ _)
      (ENNReal.div_ne_top (by simp) (by simp))).mp ?_
    rw [h, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  refine ⟨⟨mk_mn 0 17 54 (by decide) ?_, mk_mn 1 11 108 (by decide) ?_,
      mk_mn 2 7 12 (by decide) ?_⟩,
    ⟨mk_hg 0 79 253 (by decide) ?_, mk_hg 1 313 3542 (by decide) ?_,
      mk_hg 2 193 322 (by decide) ?_⟩,
    ⟨mk_pl 0 _ ?_, mk_pl 1 _ ?_, mk_pl 2 _ ?_⟩⟩
  · rw [toReal_mnffProb_apply, sum_firstFullDraws_fin3_two_zero]
    simp_rw [mn_term_fin3 ω 0, hω0, hω1, hω2]
    norm_num [Nat.factorial]
  · rw [toReal_mnffProb_apply, sum_firstFullDraws_fin3_two_one]
    simp_rw [mn_term_fin3 ω 1, hω0, hω1, hω2]
    norm_num [Nat.factorial]
  · rw [toReal_mnffProb_apply, sum_firstFullDraws_fin3_two_two]
    simp_rw [mn_term_fin3 ω 2, hω0, hω1, hω2]
    norm_num [Nat.factorial]
  · rw [toReal_hgffProb_apply, sum_firstFullDraws_fin3_two_zero,
      hg_term_fin3 8 4 12 0 1 0 0 (by decide) (by decide) (by decide),
      hg_term_fin3 8 4 12 0 1 0 1 (by decide) (by decide) (by decide),
      hg_term_fin3 8 4 12 0 1 1 0 (by decide) (by decide) (by decide),
      hg_term_fin3 8 4 12 0 1 1 1 (by decide) (by decide) (by decide)]
    norm_num [Nat.choose]
  · rw [toReal_hgffProb_apply, sum_firstFullDraws_fin3_two_one,
      hg_term_fin3 8 4 12 1 0 1 0 (by decide) (by decide) (by decide),
      hg_term_fin3 8 4 12 1 1 1 0 (by decide) (by decide) (by decide),
      hg_term_fin3 8 4 12 1 0 1 1 (by decide) (by decide) (by decide),
      hg_term_fin3 8 4 12 1 1 1 1 (by decide) (by decide) (by decide)]
    norm_num [Nat.choose]
  · rw [toReal_hgffProb_apply, sum_firstFullDraws_fin3_two_two,
      hg_term_fin3 8 4 12 2 0 0 1 (by decide) (by decide) (by decide),
      hg_term_fin3 8 4 12 2 0 1 1 (by decide) (by decide) (by decide),
      hg_term_fin3 8 4 12 2 1 0 1 (by decide) (by decide) (by decide),
      hg_term_fin3 8 4 12 2 1 1 1 (by decide) (by decide) (by decide)]
    norm_num [Nat.choose]
  · rw [toReal_plffProb_apply_of_unitMultiset_le hυ_pl, sum_firstFullDraws_fin3_two_zero,
      pl_term_fin3 1 1 1 (by decide) (by decide) (by decide) 0 1 0 0,
      pl_term_fin3 1 1 1 (by decide) (by decide) (by decide) 0 1 0 1,
      pl_term_fin3 1 1 1 (by decide) (by decide) (by decide) 0 1 1 0,
      pl_term_fin3 1 1 1 (by decide) (by decide) (by decide) 0 1 1 1]
    norm_num [Nat.multichoose_eq, Nat.choose]
  · rw [toReal_plffProb_apply_of_unitMultiset_le hυ_pl, sum_firstFullDraws_fin3_two_one,
      pl_term_fin3 1 1 1 (by decide) (by decide) (by decide) 1 0 1 0,
      pl_term_fin3 1 1 1 (by decide) (by decide) (by decide) 1 1 1 0,
      pl_term_fin3 1 1 1 (by decide) (by decide) (by decide) 1 0 1 1,
      pl_term_fin3 1 1 1 (by decide) (by decide) (by decide) 1 1 1 1]
    norm_num [Nat.multichoose_eq, Nat.choose]
  · rw [toReal_plffProb_apply_of_unitMultiset_le hυ_pl, sum_firstFullDraws_fin3_two_two,
      pl_term_fin3 1 1 1 (by decide) (by decide) (by decide) 2 0 0 1,
      pl_term_fin3 1 1 1 (by decide) (by decide) (by decide) 2 0 1 1,
      pl_term_fin3 1 1 1 (by decide) (by decide) (by decide) 2 1 0 1,
      pl_term_fin3 1 1 1 (by decide) (by decide) (by decide) 2 1 1 1]
    norm_num [Nat.multichoose_eq, Nat.choose]

/-- Concrete three-colour first-full benchmarks for asymmetric tubes `τ = 6|0⟩ + 3|1⟩ + 4|2⟩`
across the multinomial (`ω = ![1/3, 1/6, 1/2]`), hypergeometric (`υ = 8|0⟩ + 4|1⟩ + 12|2⟩`), and
Pólya (`υ = 1|0⟩ + 1|1⟩ + 1|2⟩`) drawing modes. -/
theorem firstFullDstFig_tau2_benchmarks :
    let τ : Fin 3 →₀ ℕ := Finsupp.single 0 6 + Finsupp.single 1 3 + Finsupp.single 2 4
    let ω : PMF (Fin 3) := PMF.ofFintype (![1 / 3, 1 / 6, 1 / 2] : Fin 3 → ℝ≥0∞)
      (by
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        refine (ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.add_eq_top]) (by simp)).mp ?_
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨by simp, by simp⟩) (by simp),
          ENNReal.toReal_add (by simp) (by simp)]
        simp
        norm_num)
    let υ_hg : Fin 3 →₀ ℕ := Finsupp.single 0 8 + Finsupp.single 1 4 + Finsupp.single 2 12
    let hτ : unitMultiset (Fin 3) ≤ τ := fun i ↦ by fin_cases i <;> simp [τ]
    let hυ_hg : τ ≤ υ_hg := fun i ↦ by fin_cases i <;> simp [υ_hg, τ]
    let υ_pl : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
    let hυ_pl : υ_pl ≠ 0 := by intro h; simpa [υ_pl] using DFunLike.congr_fun h 0
    (mnffProb ω τ 0 = 331 / 4374 ∧
        mnffProb ω τ 1 = 5443 / 34992 ∧
        mnffProb ω τ 2 = 2989 / 3888) ∧
      (hgffProb υ_hg τ hτ hυ_hg 0 = 38843 / 1225785 ∧
        hgffProb υ_hg τ hτ hυ_hg 1 = 1952813 / 17160990 ∧
        hgffProb υ_hg τ hτ hυ_hg 2 = 88875 / 104006) ∧
      (plffProb υ_pl τ hυ_pl 0 = 38 / 195 ∧
        plffProb υ_pl τ hυ_pl 1 = 128 / 273 ∧
        plffProb υ_pl τ hυ_pl 2 = 153 / 455) := by
  dsimp only
  set τ : Fin 3 →₀ ℕ := Finsupp.single 0 6 + Finsupp.single 1 3 + Finsupp.single 2 4
  set ω : PMF (Fin 3) := PMF.ofFintype (![1 / 3, 1 / 6, 1 / 2] : Fin 3 → ℝ≥0∞)
    (by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine (ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.add_eq_top]) (by simp)).mp ?_
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨by simp, by simp⟩) (by simp),
        ENNReal.toReal_add (by simp) (by simp)]
      simp
      norm_num)
  set υ_hg : Fin 3 →₀ ℕ := Finsupp.single 0 8 + Finsupp.single 1 4 + Finsupp.single 2 12
  let hτ : unitMultiset (Fin 3) ≤ τ := fun i ↦ by fin_cases i <;> simp [τ]
  let hυ_hg : τ ≤ υ_hg := fun i ↦ by fin_cases i <;> simp [υ_hg, τ]
  set υ_pl : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
  have hυ_pl : unitMultiset (Fin 3) ≤ υ_pl := fun i ↦ by fin_cases i <;> simp [υ_pl]
  have hτ0 : τ 0 = 6 := by simp [τ]
  have hτ1 : τ 1 = 3 := by simp [τ]
  have hτ2 : τ 2 = 4 := by simp [τ]
  have hω0 : (ω 0).toReal = 1 / 3 := by simp [ω]
  have hω1 : (ω 1).toReal = 1 / 6 := by simp [ω]
  have hω2 : (ω 2).toReal = 1 / 2 := by simp [ω]
  have mk_mn : ∀ (c : Fin 3) (p q : ℕ) (hq : q ≠ 0),
      (mnffProb ω τ c).toReal = (p : ℝ) / (q : ℝ) →
      mnffProb ω τ c = (p : ℝ≥0∞) / (q : ℝ≥0∞) := fun c p q hq h ↦
    ennreal_eq_of_toReal_div (mnffProb_ne_top _ _ _) hq h
  have mk_hg : ∀ (c : Fin 3) (p q : ℕ) (hq : q ≠ 0),
      (hgffProb υ_hg τ hτ hυ_hg c).toReal = (p : ℝ) / (q : ℝ) →
      hgffProb υ_hg τ hτ hυ_hg c = (p : ℝ≥0∞) / (q : ℝ≥0∞) := fun c p q hq h ↦
    ennreal_eq_of_toReal_div (hgffProb_ne_top _ _ _ _ _) hq h
  have mk_pl : ∀ (c : Fin 3) (hne : υ_pl ≠ 0) (p q : ℕ) (hq : q ≠ 0),
      (plffProb υ_pl τ hne c).toReal = (p : ℝ) / (q : ℝ) →
      plffProb υ_pl τ hne c = (p : ℝ≥0∞) / (q : ℝ≥0∞) := fun c hne p q hq h ↦
    ennreal_eq_of_toReal_div (plffProb_ne_top _ _ _ _) hq h
  refine ⟨⟨mk_mn 0 331 4374 (by decide) ?_, mk_mn 1 5443 34992 (by decide) ?_,
      mk_mn 2 2989 3888 (by decide) ?_⟩,
    ⟨mk_hg 0 38843 1225785 (by decide) ?_, mk_hg 1 1952813 17160990 (by decide) ?_,
      mk_hg 2 88875 104006 (by decide) ?_⟩,
    ⟨mk_pl 0 _ 38 195 (by decide) ?_, mk_pl 1 _ 128 273 (by decide) ?_,
      mk_pl 2 _ 153 455 (by decide) ?_⟩⟩
  · rw [toReal_mnffProb_apply, sum_firstFullDraws_fin3_zero (by rw [hτ0]; decide), hτ0, hτ1, hτ2]
    simp_rw [mn_term_fin3 ω 0, hω0, hω1, hω2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.factorial]
  · rw [toReal_mnffProb_apply, sum_firstFullDraws_fin3_one (by rw [hτ1]; decide), hτ0, hτ1, hτ2]
    simp_rw [mn_term_fin3 ω 1, hω0, hω1, hω2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.factorial]
  · rw [toReal_mnffProb_apply, sum_firstFullDraws_fin3_two (by rw [hτ2]; decide), hτ0, hτ1, hτ2]
    simp_rw [mn_term_fin3 ω 2, hω0, hω1, hω2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.factorial]
  · rw [toReal_hgffProb_apply, sum_firstFullDraws_fin3_zero (by rw [hτ0]; decide), hτ0, hτ1, hτ2]
    rw [Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun d hd ↦
      hg_term_fin3 8 4 12 0 (6 - 1) b d (by decide)
        (by have := Finset.mem_range.mp hb; omega)
        (by have := Finset.mem_range.mp hd; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ,
      Nat.descFactorial_zero, Nat.factorial]
  · rw [toReal_hgffProb_apply, sum_firstFullDraws_fin3_one (by rw [hτ1]; decide), hτ0, hτ1, hτ2]
    rw [Finset.sum_congr rfl fun d hd ↦ Finset.sum_congr rfl fun a ha ↦
      hg_term_fin3 8 4 12 1 a (3 - 1) d
        (by have := Finset.mem_range.mp ha; omega) (by decide)
        (by have := Finset.mem_range.mp hd; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ,
      Nat.descFactorial_zero, Nat.factorial]
  · rw [toReal_hgffProb_apply, sum_firstFullDraws_fin3_two (by rw [hτ2]; decide), hτ0, hτ1, hτ2]
    rw [Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦
      hg_term_fin3 8 4 12 2 a b (4 - 1)
        (by have := Finset.mem_range.mp ha; omega)
        (by have := Finset.mem_range.mp hb; omega) (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ,
      Nat.descFactorial_zero, Nat.factorial]
  · rw [toReal_plffProb_apply_of_unitMultiset_le hυ_pl,
      sum_firstFullDraws_fin3_zero (by rw [hτ0]; decide), hτ0, hτ1, hτ2,
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d _ ↦
        pl_term_fin3 1 1 1 (by decide) (by decide) (by decide) 0 (6 - 1) b d]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.multichoose_eq, Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial]
  · rw [toReal_plffProb_apply_of_unitMultiset_le hυ_pl,
      sum_firstFullDraws_fin3_one (by rw [hτ1]; decide), hτ0, hτ1, hτ2,
      Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun a _ ↦
        pl_term_fin3 1 1 1 (by decide) (by decide) (by decide) 1 a (3 - 1) d]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.multichoose_eq, Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial]
  · rw [toReal_plffProb_apply_of_unitMultiset_le hυ_pl,
      sum_firstFullDraws_fin3_two (by rw [hτ2]; decide), hτ0, hτ1, hτ2,
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        pl_term_fin3 1 1 1 (by decide) (by decide) (by decide) 2 a b (4 - 1)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.multichoose_eq, Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial]

/-- Problem of points benchmark for a `4`-win game with probabilities `3/5` and `2/5` aborted at
stage `(1, 2)` (`τ = 3|0⟩ + 2|1⟩`), yielding probabilities `297/625` and `328/625` and fair
share `19008/625` of a `64`-coin stake. -/
theorem problem_of_points_one_two :
    let ω : PMF (Fin 2) := binaryPMF (3 / 5) (ENNReal.div_le_of_le_mul (by norm_num))
    let τ : Fin 2 →₀ ℕ := Finsupp.single 0 3 + Finsupp.single 1 2
    mnffProb ω τ 0 = 297 / 625 ∧ mnffProb ω τ 1 = 328 / 625 ∧
      (mnffProb ω τ 0).toReal * 64 = 19008 / 625 := by
  dsimp only
  set ω : PMF (Fin 2) := binaryPMF (3 / 5) (ENNReal.div_le_of_le_mul (by norm_num))
  set τ : Fin 2 →₀ ℕ := Finsupp.single 0 3 + Finsupp.single 1 2
  have hω0 : (ω 0).toReal = 3 / 5 := by
    rw [binaryPMF_zero, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
  have hω1 : (ω 1).toReal = 2 / 5 := by
    rw [binaryPMF_one, show (1 : ℝ≥0∞) - 3 / 5 = 2 / 5 from by
      simpa using ennreal_sub_div 3 5 (by decide) (by decide),
      ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
  have hτ0 : τ 0 = 3 := by simp [τ]
  have hτ1 : τ 1 = 2 := by simp [τ]
  have hp0 : mnffProb ω τ 0 = 297 / 625 := by
    refine ennreal_eq_of_toReal_div (mnffProb_ne_top _ _ _) (by decide) ?_
    rw [toReal_mnffProb_apply, sum_firstFullDraws_fin2_zero (by rw [hτ0]; decide), hτ0, hτ1]
    simp only [Fin.prod_univ_two, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add, hω0, hω1,
      multinomial_fin2]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
  have hp1 : mnffProb ω τ 1 = 328 / 625 := by
    refine ennreal_eq_of_toReal_div (mnffProb_ne_top _ _ _) (by decide) ?_
    rw [toReal_mnffProb_apply, sum_firstFullDraws_fin2_one (by rw [hτ1]; decide), hτ0, hτ1]
    simp only [Fin.prod_univ_two, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add, hω0, hω1,
      multinomial_fin2]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]
    norm_num [Nat.choose]
  refine ⟨hp0, hp1, ?_⟩
  rw [hp0, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
  norm_num

end ExamplesAndBenchmarks

end

end Papers.arxiv_2110_02155
