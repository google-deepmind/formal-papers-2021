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

public import Mathlib.Data.Matrix.Basic
public import Mathlib.InformationTheory.Hamming
public import «Papers».arxiv_2101_06130.DiscreteSearch

import Mathlib.MeasureTheory.Measure.Prod
import «Papers».arxiv_2101_06130.TargetPairs

/-!
# Test Matrix Representations, Doubly Regular Designs, and Quasi-Random Nested Designs

This module formalizes the binary test matrix representation of group testing designs, row and
column weights, constant-weight and doubly regular designs, the exact hypergeometric distribution
of inter-row Hamming distances under uniform constant-weight random designs, and the
frequency-balancing (Algorithm 1) and maximin-Hamming nested design construction (Algorithm 2)
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.06130».rowVec`, `Papers.«arxiv-2101.06130».designMatrix`,
  `Papers.«arxiv-2101.06130».designOfMatrix`, `Papers.«arxiv-2101.06130».designMatrixEquiv`:
  equivalence between $N$-point designs `Fin N → Finset (Fin n)` and binary test matrices
  `Matrix (Fin N) (Fin n) Bool`.
- `Papers.«arxiv-2101.06130».rowWeight`, `Papers.«arxiv-2101.06130».colWeight`,
  `Papers.«arxiv-2101.06130».IsConstantRowWeight`,
  `Papers.«arxiv-2101.06130».IsConstantColumnWeight`,
  `Papers.«arxiv-2101.06130».IsDoublyRegularDesign`:
  row and column weights, constant-weight predicates, and double-counting identity
  `IsDoublyRegularDesign.mul_eq`.
- `Papers.«arxiv-2101.06130».hammingDist_rowVec`,
  `Papers.«arxiv-2101.06130».hammingDist_row_designMatrix`,
  `Papers.«arxiv-2101.06130».prob_interRow_hammingDist_eq_two_mul`:
  symmetric-difference formula and hypergeometric probability law for inter-row Hamming distance.
- `Papers.«arxiv-2101.06130».itemFreq`, `Papers.«arxiv-2101.06130».IsAlg1BalancedGroup`,
  `Papers.«arxiv-2101.06130».exists_isAlg1BalancedGroup`,
  `Papers.«arxiv-2101.06130».itemFreqSpread_appendTest_le`,
  `Papers.«arxiv-2101.06130».itemFreqSpread_appendTest_le_one`,
  `Papers.«arxiv-2101.06130».colWeight_bounds_of_spread_le_one`,
  `Papers.«arxiv-2101.06130».isDoublyRegularDesign_of_spread_le_one`:
  Algorithm 1 frequency-balancing candidates and near-constant-column-weight guarantees.
- `Papers.«arxiv-2101.06130».minDistToDesign`, `Papers.«arxiv-2101.06130».sumDistToDesign`,
  `Papers.«arxiv-2101.06130».IsAlg2OptimalCandidate`,
  `Papers.«arxiv-2101.06130».exists_isAlg2OptimalCandidate`,
  `Papers.«arxiv-2101.06130».appendTest`, `Papers.«arxiv-2101.06130».buildNestedDesign`,
  `Papers.«arxiv-2101.06130».buildNestedDesign_castLE`,
  `Papers.«arxiv-2101.06130».isConstantRowWeight_buildNestedDesign`,
  `Papers.«arxiv-2101.06130».itemFreqSpread_buildNestedDesign_le_one`:
  Algorithm 2 maximin-Hamming candidate selection and nested quasi-random design invariants.

## Source correspondence

Corresponds to `arXiv:2101.06130v2` (`Group-testing-revision-submission-second.tex`):
- Section 4.3 (`\label{sec:improve}`, lines 1969–1994) — `rowVec`, `designMatrix`,
  `designOfMatrix`, `designMatrixEquiv`, `rowWeight`, `colWeight`, `IsConstantRowWeight`,
  `IsConstantColumnWeight`, `IsDoublyRegularDesign`, `sum_rowWeight_eq_sum_colWeight`,
  `IsDoublyRegularDesign.mul_eq`, `hammingDist_rowVec`, `hammingDist_row_designMatrix`,
  `prob_interRow_hammingDist_eq_two_mul`, `prob_interRow_hammingDist_odd_eq_zero`.
- Section 4.3 and Appendix B (`\label{pseudocode}`, lines 3049–3088, Algorithms 1 and 2) —
  `itemFreq`, `minItemFreq`, `maxItemFreq`, `minFreqItems`, `IsAlg1BalancedGroup`,
  `exists_isAlg1BalancedGroup`, `minDistToDesign`, `sumDistToDesign`, `IsAlg2OptimalCandidate`,
  `exists_isAlg2OptimalCandidate`, `appendTest`, `itemFreqSpread_appendTest_le`,
  `itemFreqSpread_appendTest_le_one`, `buildNestedDesign`, `buildNestedDesign_castLE`,
  `isConstantRowWeight_buildNestedDesign`, `itemFreqSpread_buildNestedDesign_le_one`,
  `colWeight_bounds_of_spread_le_one`, `isDoublyRegularDesign_of_spread_le_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_06130

open MeasureTheory
open scoped ENNReal

/-! ### Section 4.3: Test matrix representation, doubly regular designs, and row distances -/

/-- Binary incidence row vector associated with a test group `X ⊆ Fin n`. -/
def rowVec {n : ℕ} (X : Finset (Fin n)) : Fin n → Bool :=
  fun j ↦ decide (j ∈ X)

lemma rowVec_def {n : ℕ} (X : Finset (Fin n)) :
    rowVec X = fun j ↦ decide (j ∈ X) := by rfl

@[simp, grind =]
lemma rowVec_apply {n : ℕ} (X : Finset (Fin n)) (j : Fin n) :
    rowVec X j = decide (j ∈ X) := by rfl

/-- Binary $N \times n$ test matrix $\mathcal{M}(\mathcal{D}_N)$ of an $N$-point design `D`. -/
def designMatrix {N n : ℕ} (D : Fin N → Finset (Fin n)) : Matrix (Fin N) (Fin n) Bool :=
  Matrix.of fun i j ↦ decide (j ∈ D i)

lemma designMatrix_def {N n : ℕ} (D : Fin N → Finset (Fin n)) :
    designMatrix D = Matrix.of fun i j ↦ decide (j ∈ D i) := by rfl

@[simp, grind =]
lemma designMatrix_apply {N n : ℕ} (D : Fin N → Finset (Fin n)) (i : Fin N) (j : Fin n) :
    designMatrix D i j = decide (j ∈ D i) := by rfl

lemma designMatrix_row {N n : ℕ} (D : Fin N → Finset (Fin n)) (i : Fin N) :
    designMatrix D i = rowVec (D i) := by rfl

/-- Recovery of the $N$-point design from a binary $N \times n$ test matrix. -/
def designOfMatrix {N n : ℕ} (M : Matrix (Fin N) (Fin n) Bool) : Fin N → Finset (Fin n) :=
  fun i ↦ Finset.univ.filter fun j ↦ M i j = true

lemma designOfMatrix_def {N n : ℕ} (M : Matrix (Fin N) (Fin n) Bool) :
    designOfMatrix M = fun i ↦ Finset.univ.filter fun j ↦ M i j = true := by rfl

@[simp, grind =]
lemma mem_designOfMatrix {N n : ℕ} {M : Matrix (Fin N) (Fin n) Bool} {i : Fin N} {j : Fin n} :
    j ∈ designOfMatrix M i ↔ M i j = true := by
  simp [designOfMatrix]

@[simp, grind =]
theorem designOfMatrix_designMatrix {N n : ℕ} (D : Fin N → Finset (Fin n)) :
    designOfMatrix (designMatrix D) = D := by
  funext i
  ext j
  simp

@[simp, grind =]
theorem designMatrix_designOfMatrix {N n : ℕ} (M : Matrix (Fin N) (Fin n) Bool) :
    designMatrix (designOfMatrix M) = M := by
  ext i j
  simp

/-- Canonical equivalence between $N$-point designs on `Fin n` and $N \times n$ binary matrices. -/
def designMatrixEquiv (N n : ℕ) :
    (Fin N → Finset (Fin n)) ≃ Matrix (Fin N) (Fin n) Bool where
  toFun := designMatrix
  invFun := designOfMatrix
  left_inv := designOfMatrix_designMatrix
  right_inv := designMatrix_designOfMatrix

lemma designMatrixEquiv_def (N n : ℕ) :
    designMatrixEquiv N n =
      ⟨designMatrix, designOfMatrix, designOfMatrix_designMatrix,
        designMatrix_designOfMatrix⟩ := by rfl

@[simp, grind =]
lemma designMatrixEquiv_apply {N n : ℕ} (D : Fin N → Finset (Fin n)) :
    designMatrixEquiv N n D = designMatrix D := by rfl

@[simp, grind =]
lemma designMatrixEquiv_symm_apply {N n : ℕ} (M : Matrix (Fin N) (Fin n) Bool) :
    (designMatrixEquiv N n).symm M = designOfMatrix M := by rfl

/-- Number of ones in row `i` of a binary test matrix `M`. -/
def rowWeight {N n : ℕ} (M : Matrix (Fin N) (Fin n) Bool) (i : Fin N) : ℕ :=
  (Finset.univ.filter fun j ↦ M i j = true).card

lemma rowWeight_def {N n : ℕ} (M : Matrix (Fin N) (Fin n) Bool) (i : Fin N) :
    rowWeight M i = (Finset.univ.filter fun j ↦ M i j = true).card := by rfl

/-- Number of ones in column `j` of a binary test matrix `M`. -/
def colWeight {N n : ℕ} (M : Matrix (Fin N) (Fin n) Bool) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i ↦ M i j = true).card

lemma colWeight_def {N n : ℕ} (M : Matrix (Fin N) (Fin n) Bool) (j : Fin n) :
    colWeight M j = (Finset.univ.filter fun i ↦ M i j = true).card := by rfl

@[simp, grind =]
theorem rowWeight_designMatrix {N n : ℕ} (D : Fin N → Finset (Fin n)) (i : Fin N) :
    rowWeight (designMatrix D) i = (D i).card := by
  simp [rowWeight_def]

@[simp, grind =]
theorem colWeight_designMatrix {N n : ℕ} (D : Fin N → Finset (Fin n)) (j : Fin n) :
    colWeight (designMatrix D) j = (Finset.univ.filter fun i : Fin N ↦ j ∈ D i).card := by
  simp [colWeight_def]

/-- A binary test matrix has constant row weight `s` if every row has `s` ones. -/
def IsConstantRowWeight (s : ℕ) {N n : ℕ} (M : Matrix (Fin N) (Fin n) Bool) : Prop :=
  ∀ i : Fin N, rowWeight M i = s

lemma isConstantRowWeight_def (s : ℕ) {N n : ℕ} (M : Matrix (Fin N) (Fin n) Bool) :
    IsConstantRowWeight s M = (∀ i : Fin N, rowWeight M i = s) := by rfl

@[simp, grind =]
lemma isConstantRowWeight_iff {s N n : ℕ} {M : Matrix (Fin N) (Fin n) Bool} :
    IsConstantRowWeight s M ↔ ∀ i : Fin N, rowWeight M i = s := by rfl

/-- A binary test matrix has constant column weight `c` if every column has `c` ones. -/
def IsConstantColumnWeight (c : ℕ) {N n : ℕ} (M : Matrix (Fin N) (Fin n) Bool) : Prop :=
  ∀ j : Fin n, colWeight M j = c

lemma isConstantColumnWeight_def (c : ℕ) {N n : ℕ} (M : Matrix (Fin N) (Fin n) Bool) :
    IsConstantColumnWeight c M = (∀ j : Fin n, colWeight M j = c) := by rfl

@[simp, grind =]
lemma isConstantColumnWeight_iff {c N n : ℕ} {M : Matrix (Fin N) (Fin n) Bool} :
    IsConstantColumnWeight c M ↔ ∀ j : Fin n, colWeight M j = c := by rfl

/-- A binary test matrix is doubly regular with parameters `(s, c)` when it has constant row
weight `s` and constant column weight `c`. -/
def IsDoublyRegularDesign (s c : ℕ) {N n : ℕ} (M : Matrix (Fin N) (Fin n) Bool) : Prop :=
  IsConstantRowWeight s M ∧ IsConstantColumnWeight c M

lemma isDoublyRegularDesign_def (s c : ℕ) {N n : ℕ} (M : Matrix (Fin N) (Fin n) Bool) :
    IsDoublyRegularDesign s c M = (IsConstantRowWeight s M ∧ IsConstantColumnWeight c M) := by rfl

@[simp, grind =]
lemma isDoublyRegularDesign_iff {s c N n : ℕ} {M : Matrix (Fin N) (Fin n) Bool} :
    IsDoublyRegularDesign s c M ↔
      (∀ i : Fin N, rowWeight M i = s) ∧ (∀ j : Fin n, colWeight M j = c) := by
  simp [IsDoublyRegularDesign]

/-- A design matrix has constant row weight `s` if and only if every test group lies in
`subsetsOfCard n s`. -/
theorem isConstantRowWeight_designMatrix_iff {N n s : ℕ} {D : Fin N → Finset (Fin n)} :
    IsConstantRowWeight s (designMatrix D) ↔ ∀ i : Fin N, D i ∈ subsetsOfCard n s := by
  simp [IsConstantRowWeight, mem_subsetsOfCard]

/-- Double-counting identity equating the sum of row weights and the sum of column weights. -/
theorem sum_rowWeight_eq_sum_colWeight {N n : ℕ} (M : Matrix (Fin N) (Fin n) Bool) :
    (∑ i : Fin N, rowWeight M i) = ∑ j : Fin n, colWeight M j := by
  simp only [rowWeight_def, colWeight_def, Finset.card_filter]
  exact Finset.sum_comm

/-- Every doubly regular binary $N \times n$ matrix with row weight `s` and column weight `c`
satisfies $N s = n c$. -/
theorem IsDoublyRegularDesign.mul_eq {s c N n : ℕ} {M : Matrix (Fin N) (Fin n) Bool}
    (hM : IsDoublyRegularDesign s c M) :
    N * s = n * c := by
  have hsum := sum_rowWeight_eq_sum_colWeight M
  rw [Finset.sum_congr rfl fun i _ ↦ hM.1 i, Finset.sum_congr rfl fun j _ ↦ hM.2 j] at hsum
  simpa using hsum

/-- Hamming distance between the incidence vectors of two subsets equals the cardinality of their
symmetric difference. -/
theorem hammingDist_rowVec {n : ℕ} (X₁ X₂ : Finset (Fin n)) :
    hammingDist (rowVec X₁) (rowVec X₂) = (symmDiff X₁ X₂).card := by
  rw [hammingDist]
  congr 1
  ext j
  by_cases h1 : j ∈ X₁ <;> by_cases h2 : j ∈ X₂ <;> simp [Finset.mem_symmDiff, h1, h2]

/-- For two constant-weight subsets `X₁, X₂ ∈ subsetsOfCard n s`, the Hamming distance between
their incidence vectors is `2 * (s - (X₁ ∩ X₂).card)`. -/
theorem hammingDist_rowVec_of_mem_subsetsOfCard {n s : ℕ} {X₁ X₂ : Finset (Fin n)}
    (h₁ : X₁ ∈ subsetsOfCard n s) (h₂ : X₂ ∈ subsetsOfCard n s) :
    hammingDist (rowVec X₁) (rowVec X₂) = 2 * (s - (X₁ ∩ X₂).card) := by
  rw [hammingDist_rowVec, Finset.symmDiff_def,
    Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have hc₁ : X₁.card = s := mem_subsetsOfCard.mp h₁
  have hc₂ : X₂.card = s := mem_subsetsOfCard.mp h₂
  have hp₁ : (X₁ \ X₂).card + (X₁ ∩ X₂).card = X₁.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter X₁ X₂),
      Finset.sdiff_union_inter]
  have hp₂ : (X₂ \ X₁).card + (X₁ ∩ X₂).card = X₂.card := by
    rw [Finset.inter_comm, ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter X₂ X₁),
      Finset.sdiff_union_inter]
  omega

/-- Inter-row Hamming distance of `designMatrix D` equals the symmetric-difference cardinality
between the corresponding test groups. -/
theorem hammingDist_row_designMatrix {N n : ℕ} (D : Fin N → Finset (Fin n)) (i₁ i₂ : Fin N) :
    hammingDist (designMatrix D i₁) (designMatrix D i₂) = (symmDiff (D i₁) (D i₂)).card := by
  rw [designMatrix_row, designMatrix_row, hammingDist_rowVec]

theorem hammingDist_row_designMatrix_of_mem_subsetsOfCard {N n s : ℕ}
    {D : Fin N → Finset (Fin n)} {i₁ i₂ : Fin N}
    (h₁ : D i₁ ∈ subsetsOfCard n s) (h₂ : D i₂ ∈ subsetsOfCard n s) :
    hammingDist (designMatrix D i₁) (designMatrix D i₂) = 2 * (s - (D i₁ ∩ D i₂).card) := by
  rw [designMatrix_row, designMatrix_row]
  exact hammingDist_rowVec_of_mem_subsetsOfCard h₁ h₂

private lemma measurePreserving_pair_pi {χ : Type*} [MeasurableSpace χ] (R : Measure χ)
    [IsProbabilityMeasure R] {N : ℕ} {i₁ i₂ : Fin N} (hi : i₁ ≠ i₂) :
    MeasurePreserving (fun D : Fin N → χ ↦ (D i₁, D i₂))
      (Measure.pi (fun _ : Fin N ↦ R)) (R.prod R) := by
  classical
  have hmeas : Measurable (fun D : Fin N → χ ↦ (D i₁, D i₂)) :=
    (measurable_pi_apply i₁).prodMk (measurable_pi_apply i₂)
  refine ⟨hmeas, (Measure.prod_eq fun A B hA hB ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (hA.prod hB)]
  let t : Fin N → Set χ := fun k ↦ if k = i₁ then A else if k = i₂ then B else Set.univ
  have hpre : (fun D : Fin N → χ ↦ (D i₁, D i₂)) ⁻¹' (A ×ˢ B) = Set.pi Set.univ t := by
    ext D
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left, t]
    constructor
    · rintro ⟨h1, h2⟩ k
      split_ifs with hk1 hk2
      · exact hk1 ▸ h1
      · exact hk2 ▸ h2
      · trivial
    · intro h
      have h1 := h i₁
      have h2 := h i₂
      simpa [hi.symm] using And.intro h1 h2
  rw [hpre, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ R (t k)) (Finset.mem_univ i₁)]
  have hi₂_mem : i₂ ∈ (Finset.univ : Finset (Fin N)).erase i₁ :=
    Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ i₂⟩
  rw [← Finset.mul_prod_erase _ (fun k ↦ R (t k)) hi₂_mem]
  have hrest : ∏ k ∈ ((Finset.univ : Finset (Fin N)).erase i₁).erase i₂, R (t k) = 1 := by
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hk₂ : k ≠ i₂ := (Finset.mem_erase.mp hk).1
    have hk₁ : k ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [t, hk₁, hk₂]
  simp [t, hi.symm, hrest]

/-- Under an i.i.d. uniform constant-weight design on `subsetsOfCard n s` with `s ≤ n`, the
probability that two distinct rows `i₁ ≠ i₂` have Hamming distance `2 * x` (for `x ≤ s`) equals
$\binom{s}{s - x} \binom{n - s}{x} / \binom{n}{s}$. -/
theorem prob_interRow_hammingDist_eq_two_mul {N n s x : ℕ} {i₁ i₂ : Fin N} (hi : i₁ ≠ i₂)
    (hs : s ≤ n) (hx : x ≤ s) :
    (Measure.pi (fun _ : Fin N ↦ Measure.uniformOfFinset (subsetsOfCard n s))).real
        {D : Fin N → Finset (Fin n) |
          hammingDist (designMatrix D i₁) (designMatrix D i₂) = 2 * x} =
      ((s.choose (s - x) * (n - s).choose x : ℕ) : ℝ) / (n.choose s : ℝ) := by
  classical
  let S := subsetsOfCard n s
  let R := Measure.uniformOfFinset S
  have hSne : S.Nonempty := subsetsOfCard_nonempty hs
  have hprob : IsProbabilityMeasure R := isProbabilityMeasure_uniformOfFinset hSne
  have hmp := measurePreserving_pair_pi R hi
  let E : Set (Finset (Fin n) × Finset (Fin n)) :=
    {P | hammingDist (rowVec P.1) (rowVec P.2) = 2 * x}
  have hpre : (fun D : Fin N → Finset (Fin n) ↦ (D i₁, D i₂)) ⁻¹' E =
      {D | hammingDist (designMatrix D i₁) (designMatrix D i₂) = 2 * x} := by
    ext D
    simp [E, designMatrix_row]
  rw [← hpre, hmp.measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  rw [prod_real_eq_sum_finset S R (ae_mem_uniformOfFinset hSne) R E
    (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hinner : ∀ X₁ ∈ S, R.real (Prod.mk X₁ ⁻¹' E) =
      ((s.choose (s - x) * (n - s).choose x : ℕ) : ℝ) / (n.choose s : ℝ) := by
    intro X₁ hX₁
    rw [measureReal_def, Measure.uniformOfFinset_apply]
    have hfilt : S.filter (fun X₂ ↦ X₂ ∈ Prod.mk X₁ ⁻¹' E) =
        S.filter (fun X₂ ↦ (X₁ ∩ X₂).card = s - x) := by
      ext X₂
      simp only [Finset.mem_filter]
      refine and_congr_right fun hX₂ ↦ ?_
      change hammingDist (rowVec X₁) (rowVec X₂) = 2 * x ↔ (X₁ ∩ X₂).card = s - x
      rw [hammingDist_rowVec_of_mem_subsetsOfCard hX₁ hX₂]
      have hle : (X₁ ∩ X₂).card ≤ s := by
        rw [← mem_subsetsOfCard.mp hX₁]
        exact Finset.card_le_card Finset.inter_subset_left
      omega
    rw [hfilt, card_filter_subsetsOfCard_inter_eq hX₁ (Nat.sub_le s x),
      ite_eq_left_iff.mpr fun h ↦ absurd (Nat.sub_le s x) h]
    have hsub : s - (s - x) = x := by omega
    rw [hsub, card_subsetsOfCard, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast]
  have hunif : ∀ X₁ ∈ S, R.real {X₁} = (n.choose s : ℝ)⁻¹ := by
    intro X₁ hX₁
    rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem hX₁,
      card_subsetsOfCard, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  calc
    ∑ X₁ ∈ S, R.real {X₁} * R.real (Prod.mk X₁ ⁻¹' E)
        = ∑ _X₁ ∈ S, (n.choose s : ℝ)⁻¹ *
            (((s.choose (s - x) * (n - s).choose x : ℕ) : ℝ) / (n.choose s : ℝ)) :=
          Finset.sum_congr rfl fun X₁ hX₁ ↦ by rw [hunif X₁ hX₁, hinner X₁ hX₁]
    _ = ((s.choose (s - x) * (n - s).choose x : ℕ) : ℝ) / (n.choose s : ℝ) := by
          rw [Finset.sum_const, card_subsetsOfCard, nsmul_eq_mul]
          have hpos : (n.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hs).ne'
          field_simp [hpos]

/-- Under an i.i.d. uniform constant-weight design on `subsetsOfCard n s` (`s ≤ n`), any odd
inter-row Hamming distance `2 * x + 1` occurs with probability `0`. -/
theorem prob_interRow_hammingDist_odd_eq_zero {N n s x : ℕ} (hs : s ≤ n) (i₁ i₂ : Fin N) :
    (Measure.pi (fun _ : Fin N ↦ Measure.uniformOfFinset (subsetsOfCard n s))).real
        {D : Fin N → Finset (Fin n) |
          hammingDist (designMatrix D i₁) (designMatrix D i₂) = 2 * x + 1} = 0 := by
  let S := subsetsOfCard n s
  let R := Measure.uniformOfFinset S
  have hSne : S.Nonempty := subsetsOfCard_nonempty hs
  have hprob : IsProbabilityMeasure R := isProbabilityMeasure_uniformOfFinset hSne
  have hR_compl : R (S : Set (Finset (Fin n)))ᶜ = 0 := ae_iff.mp (ae_mem_uniformOfFinset hSne)
  have hae := ae_mem_pi_finset S R hR_compl N
  have hsub : {D : Fin N → Finset (Fin n) |
        hammingDist (designMatrix D i₁) (designMatrix D i₂) = 2 * x + 1} ⊆
      {D : Fin N → Finset (Fin n) | D ∉ Fintype.piFinset (fun _ : Fin N ↦ S)} := by
    intro D hD hmem
    rw [Fintype.mem_piFinset] at hmem
    have heven := hammingDist_row_designMatrix_of_mem_subsetsOfCard (hmem i₁) (hmem i₂)
    change hammingDist (designMatrix D i₁) (designMatrix D i₂) = 2 * x + 1 at hD
    rw [heven] at hD
    omega
  refine le_antisymm ((measureReal_mono hsub).trans_eq ?_) measureReal_nonneg
  change ((Measure.pi fun _ : Fin N ↦ R)
    {D : Fin N → Finset (Fin n) | D ∉ Fintype.piFinset (fun _ : Fin N ↦ S)}).toReal = 0
  rw [ae_iff.mp hae, ENNReal.toReal_zero]

/-! ### Section 4.3 and Appendix B: Quasi-random nested design construction (Algorithms 1 and 2) -/

/-- Frequency of occurrence of item `j` across the tests of a `k`-point design `D`. -/
def itemFreq {k n : ℕ} (D : Fin k → Finset (Fin n)) (j : Fin n) : ℕ :=
  colWeight (designMatrix D) j

lemma itemFreq_def {k n : ℕ} (D : Fin k → Finset (Fin n)) (j : Fin n) :
    itemFreq D j = colWeight (designMatrix D) j := by rfl

@[simp, grind =]
lemma itemFreq_apply {k n : ℕ} (D : Fin k → Finset (Fin n)) (j : Fin n) :
    itemFreq D j = (Finset.univ.filter fun i : Fin k ↦ j ∈ D i).card := by
  rw [itemFreq_def, colWeight_designMatrix]

lemma itemFreq_fin_zero {n : ℕ} (D : Fin 0 → Finset (Fin n)) (j : Fin n) :
    itemFreq D j = 0 := by
  simp

/-- Minimum item occurrence frequency in a design `D` on a nonempty universe `Fin n`. -/
def minItemFreq {k n : ℕ} [NeZero n] (D : Fin k → Finset (Fin n)) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (itemFreq D)

lemma minItemFreq_def {k n : ℕ} [NeZero n] (D : Fin k → Finset (Fin n)) :
    minItemFreq D = Finset.univ.inf' Finset.univ_nonempty (itemFreq D) := by rfl

@[simp, grind =]
lemma le_minItemFreq_iff {k n m : ℕ} [NeZero n] {D : Fin k → Finset (Fin n)} :
    m ≤ minItemFreq D ↔ ∀ j : Fin n, m ≤ itemFreq D j := by
  simp [minItemFreq]

lemma minItemFreq_le {k n : ℕ} [NeZero n] (D : Fin k → Finset (Fin n)) (j : Fin n) :
    minItemFreq D ≤ itemFreq D j := by
  rw [minItemFreq_def]
  exact Finset.inf'_le (itemFreq D) (Finset.mem_univ j)

/-- Maximum item occurrence frequency in a design `D` on a nonempty universe `Fin n`. -/
def maxItemFreq {k n : ℕ} [NeZero n] (D : Fin k → Finset (Fin n)) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty (itemFreq D)

lemma maxItemFreq_def {k n : ℕ} [NeZero n] (D : Fin k → Finset (Fin n)) :
    maxItemFreq D = Finset.univ.sup' Finset.univ_nonempty (itemFreq D) := by rfl

@[simp, grind =]
lemma maxItemFreq_le_iff {k n m : ℕ} [NeZero n] {D : Fin k → Finset (Fin n)} :
    maxItemFreq D ≤ m ↔ ∀ j : Fin n, itemFreq D j ≤ m := by
  simp [maxItemFreq]

lemma le_maxItemFreq {k n : ℕ} [NeZero n] (D : Fin k → Finset (Fin n)) (j : Fin n) :
    itemFreq D j ≤ maxItemFreq D := by
  rw [maxItemFreq_def]
  exact Finset.le_sup' (itemFreq D) (Finset.mem_univ j)

lemma minItemFreq_le_maxItemFreq {k n : ℕ} [NeZero n] (D : Fin k → Finset (Fin n)) :
    minItemFreq D ≤ maxItemFreq D :=
  (minItemFreq_le D (0 : Fin n)).trans (le_maxItemFreq D (0 : Fin n))

/-- Set of items achieving the smallest occurrence frequency in `D`. -/
def minFreqItems {k n : ℕ} [NeZero n] (D : Fin k → Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ itemFreq D j = minItemFreq D

lemma minFreqItems_def {k n : ℕ} [NeZero n] (D : Fin k → Finset (Fin n)) :
    minFreqItems D = Finset.univ.filter fun j ↦ itemFreq D j = minItemFreq D := by rfl

@[simp, grind =]
lemma mem_minFreqItems {k n : ℕ} [NeZero n] {D : Fin k → Finset (Fin n)} {j : Fin n} :
    j ∈ minFreqItems D ↔ itemFreq D j = minItemFreq D := by
  simp [minFreqItems]

/-- Frequency-balancing candidate group criterion: `X` has size `s` and no excluded item `j' ∉ X`
has strictly smaller occurrence frequency in `D` than any included item `j ∈ X`. -/
def IsAlg1BalancedGroup {k n : ℕ} (D : Fin k → Finset (Fin n)) (s : ℕ)
    (X : Finset (Fin n)) : Prop :=
  X ∈ subsetsOfCard n s ∧ ∀ j ∈ X, ∀ j' ∉ X, itemFreq D j ≤ itemFreq D j'

lemma isAlg1BalancedGroup_def {k n : ℕ} (D : Fin k → Finset (Fin n)) (s : ℕ)
    (X : Finset (Fin n)) :
    IsAlg1BalancedGroup D s X =
      (X ∈ subsetsOfCard n s ∧ ∀ j ∈ X, ∀ j' ∉ X, itemFreq D j ≤ itemFreq D j') := by rfl

@[simp, grind =]
lemma isAlg1BalancedGroup_iff {k n s : ℕ} {D : Fin k → Finset (Fin n)} {X : Finset (Fin n)} :
    IsAlg1BalancedGroup D s X ↔
      X.card = s ∧ ∀ j ∈ X, ∀ j' ∉ X, itemFreq D j ≤ itemFreq D j' := by
  simp [IsAlg1BalancedGroup]

/-- When at least `s` items achieve the minimum frequency, a group `X` satisfies the
frequency-balancing criterion if and only if `X` is an `s`-subset of `minFreqItems D`. -/
theorem isAlg1BalancedGroup_subset_minFreq {k n s : ℕ} [NeZero n] {D : Fin k → Finset (Fin n)}
    (hcard : s ≤ (minFreqItems D).card) {X : Finset (Fin n)} :
    IsAlg1BalancedGroup D s X ↔ X ∈ subsetsOfCard n s ∧ X ⊆ minFreqItems D := by
  constructor
  · rintro ⟨hX, hbal⟩
    refine ⟨hX, fun j hj ↦ ?_⟩
    by_contra hj_not
    have hgt : minItemFreq D < itemFreq D j :=
      lt_of_le_of_ne (minItemFreq_le D j) (Ne.symm (by simpa using hj_not))
    have hnot_sub : ¬ minFreqItems D ⊆ X := by
      intro hsub
      have hssub : minFreqItems D ⊂ X :=
        Finset.ssubset_iff_of_subset hsub |>.mpr ⟨j, hj, hj_not⟩
      have hlt := Finset.card_lt_card hssub
      rw [mem_subsetsOfCard.mp hX] at hlt
      omega
    obtain ⟨j', hj'min, hj'X⟩ := Finset.not_subset.mp hnot_sub
    have hle := hbal j hj j' hj'X
    rw [mem_minFreqItems.mp hj'min] at hle
    omega
  · rintro ⟨hX, hsub⟩
    refine ⟨hX, fun j hj j' _ ↦ ?_⟩
    rw [mem_minFreqItems.mp (hsub hj)]
    exact minItemFreq_le D j'

/-- When at most `s` items achieve the minimum frequency, every frequency-balanced `s`-group
contains all minimum-frequency items. -/
theorem minFreq_subset_of_isAlg1BalancedGroup {k n s : ℕ} [NeZero n] {D : Fin k → Finset (Fin n)}
    (hcard : (minFreqItems D).card ≤ s) {X : Finset (Fin n)} (hX : IsAlg1BalancedGroup D s X) :
    minFreqItems D ⊆ X := by
  intro j' hj'min
  by_contra hj'X
  have hnot_sub : ¬ X ⊆ minFreqItems D := by
    intro hsub
    have hssub : X ⊂ minFreqItems D :=
      Finset.ssubset_iff_of_subset hsub |>.mpr ⟨j', hj'min, hj'X⟩
    have hlt := Finset.card_lt_card hssub
    rw [hX.1 |> mem_subsetsOfCard.mp] at hlt
    omega
  obtain ⟨j, hjX, hj_not⟩ := Finset.not_subset.mp hnot_sub
  have hgt : minItemFreq D < itemFreq D j :=
    lt_of_le_of_ne (minItemFreq_le D j) (Ne.symm (by simpa using hj_not))
  have hle := hX.2 j hjX j' hj'X
  rw [mem_minFreqItems.mp hj'min] at hle
  omega

/-- Whenever `s ≤ n`, at least one frequency-balanced candidate group of size `s` exists. -/
theorem exists_isAlg1BalancedGroup {k n s : ℕ} (D : Fin k → Finset (Fin n)) (hs : s ≤ n) :
    ∃ X : Finset (Fin n), IsAlg1BalancedGroup D s X := by
  obtain ⟨X, hX, hmin⟩ := Finset.exists_min_image (subsetsOfCard n s)
    (fun Y ↦ ∑ j ∈ Y, itemFreq D j) (subsetsOfCard_nonempty hs)
  refine ⟨X, hX, fun j hj j' hj' ↦ ?_⟩
  let X' : Finset (Fin n) := insert j' (X.erase j)
  have hj'er : j' ∉ X.erase j := fun h ↦ hj' (Finset.mem_of_mem_erase h)
  have hX' : X' ∈ subsetsOfCard n s := by
    rw [mem_subsetsOfCard, Finset.card_insert_of_notMem hj'er, Finset.card_erase_of_mem hj,
      mem_subsetsOfCard.mp hX]
    have hpos : 1 ≤ X.card := Finset.one_le_card.mpr ⟨j, hj⟩
    rw [mem_subsetsOfCard.mp hX] at hpos
    omega
  have hsum_le := hmin X' hX'
  have hsumX : ∑ x ∈ X, itemFreq D x = itemFreq D j + ∑ x ∈ X.erase j, itemFreq D x := by
    rw [← Finset.add_sum_erase X (itemFreq D) hj]
  have hsumX' : ∑ x ∈ X', itemFreq D x = itemFreq D j' + ∑ x ∈ X.erase j, itemFreq D x :=
    Finset.sum_insert hj'er
  omega

/-- Minimum Hamming distance from a candidate group `X` to the rows of a nonempty design `D`. -/
def minDistToDesign {k n : ℕ} [NeZero k] (D : Fin k → Finset (Fin n))
    (X : Finset (Fin n)) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin k ↦ hammingDist (rowVec X) (designMatrix D i)

lemma minDistToDesign_def {k n : ℕ} [NeZero k] (D : Fin k → Finset (Fin n))
    (X : Finset (Fin n)) :
    minDistToDesign D X =
      Finset.univ.inf' Finset.univ_nonempty
        fun i : Fin k ↦ hammingDist (rowVec X) (designMatrix D i) := by rfl

@[simp, grind =]
lemma le_minDistToDesign_iff {k n m : ℕ} [NeZero k] {D : Fin k → Finset (Fin n)}
    {X : Finset (Fin n)} :
    m ≤ minDistToDesign D X ↔ ∀ i : Fin k, m ≤ hammingDist (rowVec X) (designMatrix D i) := by
  simp [minDistToDesign]

/-- Total Hamming distance from a candidate group `X` to all rows of a design `D`. -/
def sumDistToDesign {k n : ℕ} (D : Fin k → Finset (Fin n)) (X : Finset (Fin n)) : ℕ :=
  ∑ i : Fin k, hammingDist (rowVec X) (designMatrix D i)

lemma sumDistToDesign_def {k n : ℕ} (D : Fin k → Finset (Fin n)) (X : Finset (Fin n)) :
    sumDistToDesign D X = ∑ i : Fin k, hammingDist (rowVec X) (designMatrix D i) := by rfl

@[simp, grind =]
lemma sumDistToDesign_zero {n : ℕ} (D : Fin 0 → Finset (Fin n)) (X : Finset (Fin n)) :
    sumDistToDesign D X = 0 := by
  simp [sumDistToDesign]

/-- Two-stage candidate optimality criterion: `X ∈ Cands` maximizes `minDistToDesign D` over
`Cands`, breaking ties by maximizing `sumDistToDesign D`. -/
def IsAlg2OptimalCandidate {k n : ℕ} [NeZero k] (D : Fin k → Finset (Fin n))
    (Cands : Finset (Finset (Fin n))) (X : Finset (Fin n)) : Prop :=
  X ∈ Cands ∧ (∀ Y ∈ Cands, minDistToDesign D Y ≤ minDistToDesign D X) ∧
    (∀ Y ∈ Cands, minDistToDesign D Y = minDistToDesign D X →
      sumDistToDesign D Y ≤ sumDistToDesign D X)

lemma isAlg2OptimalCandidate_def {k n : ℕ} [NeZero k] (D : Fin k → Finset (Fin n))
    (Cands : Finset (Finset (Fin n))) (X : Finset (Fin n)) :
    IsAlg2OptimalCandidate D Cands X =
      (X ∈ Cands ∧ (∀ Y ∈ Cands, minDistToDesign D Y ≤ minDistToDesign D X) ∧
        (∀ Y ∈ Cands, minDistToDesign D Y = minDistToDesign D X →
          sumDistToDesign D Y ≤ sumDistToDesign D X)) := by rfl

@[simp, grind =]
lemma isAlg2OptimalCandidate_iff {k n : ℕ} [NeZero k] {D : Fin k → Finset (Fin n)}
    {Cands : Finset (Finset (Fin n))} {X : Finset (Fin n)} :
    IsAlg2OptimalCandidate D Cands X ↔
      X ∈ Cands ∧ (∀ Y ∈ Cands, minDistToDesign D Y ≤ minDistToDesign D X) ∧
        (∀ Y ∈ Cands, minDistToDesign D Y = minDistToDesign D X →
          sumDistToDesign D Y ≤ sumDistToDesign D X) := by rfl

/-- Every nonempty finite candidate set admits an optimal candidate maximizing minimal Hamming
distance and breaking ties by total Hamming distance. -/
theorem exists_isAlg2OptimalCandidate {k n : ℕ} [NeZero k] (D : Fin k → Finset (Fin n))
    {Cands : Finset (Finset (Fin n))} (hC : Cands.Nonempty) :
    ∃ X : Finset (Fin n), IsAlg2OptimalCandidate D Cands X := by
  obtain ⟨X₀, hX₀, hmaxMin⟩ := Finset.exists_max_image Cands (minDistToDesign D) hC
  let Ties := Cands.filter fun Y ↦ minDistToDesign D Y = minDistToDesign D X₀
  have hTies : Ties.Nonempty := ⟨X₀, Finset.mem_filter.mpr ⟨hX₀, rfl⟩⟩
  obtain ⟨X, hXT, hmaxSum⟩ := Finset.exists_max_image Ties (sumDistToDesign D) hTies
  obtain ⟨hXC, hXeq⟩ := Finset.mem_filter.mp hXT
  refine ⟨X, hXC, fun Y hY ↦ hXeq ▸ hmaxMin Y hY, fun Y hY hYeq ↦ ?_⟩
  exact hmaxSum Y (Finset.mem_filter.mpr ⟨hY, hYeq.trans hXeq⟩)

/-- Appending a new test group `X` to the end of a `k`-point design `D`. -/
def appendTest {k n : ℕ} (D : Fin k → Finset (Fin n)) (X : Finset (Fin n)) :
    Fin (k + 1) → Finset (Fin n) :=
  Fin.snoc D X

lemma appendTest_def {k n : ℕ} (D : Fin k → Finset (Fin n)) (X : Finset (Fin n)) :
    appendTest D X = Fin.snoc D X := by rfl

@[simp, grind =]
lemma appendTest_castSucc {k n : ℕ} (D : Fin k → Finset (Fin n)) (X : Finset (Fin n))
    (i : Fin k) :
    appendTest D X i.castSucc = D i := by
  simp [appendTest]

@[simp, grind =]
lemma appendTest_last {k n : ℕ} (D : Fin k → Finset (Fin n)) (X : Finset (Fin n)) :
    appendTest D X (Fin.last k) = X := by
  simp [appendTest]

theorem isConstantRowWeight_appendTest {k n s : ℕ} {D : Fin k → Finset (Fin n)}
    {X : Finset (Fin n)} (hD : IsConstantRowWeight s (designMatrix D))
    (hX : X ∈ subsetsOfCard n s) :
    IsConstantRowWeight s (designMatrix (appendTest D X)) := by
  rw [isConstantRowWeight_designMatrix_iff] at hD ⊢
  exact Fin.lastCases (by simpa using hX) (fun i ↦ by simpa using hD i)

/-- Appending test `X` increments the occurrence frequency of items in `X` by `1` and leaves all
other item frequencies unchanged. -/
theorem itemFreq_appendTest {k n : ℕ} (D : Fin k → Finset (Fin n)) (X : Finset (Fin n))
    (j : Fin n) :
    itemFreq (appendTest D X) j = itemFreq D j + if j ∈ X then 1 else 0 := by
  simp only [itemFreq_apply, Finset.card_filter, Fin.sum_univ_castSucc, appendTest_castSucc,
    appendTest_last]

/-- Appending any frequency-balanced group `X` (`IsAlg1BalancedGroup D s X`) bounds the updated
column frequency spread by `max (maxItemFreq D - minItemFreq D) 1`. -/
theorem itemFreqSpread_appendTest_le {k n s : ℕ} [NeZero n] {D : Fin k → Finset (Fin n)}
    {X : Finset (Fin n)} (hX : IsAlg1BalancedGroup D s X) :
    maxItemFreq (appendTest D X) - minItemFreq (appendTest D X) ≤
      max (maxItemFreq D - minItemFreq D) 1 := by
  let lo := minItemFreq D
  let hi := maxItemFreq D
  by_cases hall : ∀ j ∈ X, itemFreq D j = lo
  · have hmin : lo ≤ minItemFreq (appendTest D X) := by
      rw [le_minItemFreq_iff]
      intro u
      rw [itemFreq_appendTest]
      exact (minItemFreq_le D u).trans (Nat.le_add_right _ _)
    have hmax : maxItemFreq (appendTest D X) ≤ max hi (lo + 1) := by
      rw [maxItemFreq_le_iff]
      intro u
      rw [itemFreq_appendTest]
      by_cases hu : u ∈ X
      · have heq := hall u hu
        simp only [hu, ↓reduceIte]
        omega
      · have hle : itemFreq D u ≤ hi := le_maxItemFreq D u
        simp only [hu, ↓reduceIte]
        omega
    omega
  · push Not at hall
    obtain ⟨j₀, hj₀X, hj₀ne⟩ := hall
    have hj₀gt : lo + 1 ≤ itemFreq D j₀ := by
      have hle := minItemFreq_le D j₀
      omega
    have hmin : lo + 1 ≤ minItemFreq (appendTest D X) := by
      rw [le_minItemFreq_iff]
      intro u
      rw [itemFreq_appendTest]
      by_cases hu : u ∈ X
      · have hle := minItemFreq_le D u
        simp only [hu, ↓reduceIte]
        omega
      · have hle := hX.2 j₀ hj₀X u hu
        simp only [hu, ↓reduceIte]
        omega
    have hmax : maxItemFreq (appendTest D X) ≤ hi + 1 := by
      rw [maxItemFreq_le_iff]
      intro u
      rw [itemFreq_appendTest]
      have hle := le_maxItemFreq D u
      split_ifs <;> omega
    omega

/-- Near-constant-column-weight preservation: if `D` has column frequency spread at most `1`, then
appending any frequency-balanced group `X` preserves spread at most `1`. -/
theorem itemFreqSpread_appendTest_le_one {k n s : ℕ} [NeZero n] {D : Fin k → Finset (Fin n)}
    {X : Finset (Fin n)} (hD : maxItemFreq D - minItemFreq D ≤ 1)
    (hX : IsAlg1BalancedGroup D s X) :
    maxItemFreq (appendTest D X) - minItemFreq (appendTest D X) ≤ 1 := by
  have h := itemFreqSpread_appendTest_le hX
  omega

/-- Recursive construction of a nested sequence of designs starting from a 1-point design `{X₁}`
and appending `step k D` at each step. -/
def buildNestedDesign {n : ℕ} (X₁ : Finset (Fin n))
    (step : ∀ k : ℕ, [NeZero k] → (Fin k → Finset (Fin n)) → Finset (Fin n)) :
    ∀ m : ℕ, Fin (m + 1) → Finset (Fin n)
  | 0 => fun _ ↦ X₁
  | m + 1 => appendTest (buildNestedDesign X₁ step m) (step (m + 1) (buildNestedDesign X₁ step m))

lemma buildNestedDesign_def {n : ℕ} (X₁ : Finset (Fin n))
    (step : ∀ k : ℕ, [NeZero k] → (Fin k → Finset (Fin n)) → Finset (Fin n)) :
    buildNestedDesign X₁ step 0 = fun _ ↦ X₁ := by rfl

@[simp, grind =]
lemma buildNestedDesign_zero {n : ℕ} (X₁ : Finset (Fin n))
    (step : ∀ k : ℕ, [NeZero k] → (Fin k → Finset (Fin n)) → Finset (Fin n)) (i : Fin 1) :
    buildNestedDesign X₁ step 0 i = X₁ := by rfl

@[simp, grind =]
lemma buildNestedDesign_succ {n : ℕ} (X₁ : Finset (Fin n))
    (step : ∀ k : ℕ, [NeZero k] → (Fin k → Finset (Fin n)) → Finset (Fin n)) (m : ℕ) :
    buildNestedDesign X₁ step (m + 1) =
      appendTest (buildNestedDesign X₁ step m) (step (m + 1) (buildNestedDesign X₁ step m)) := by
  rfl

/-- Prefix nesting property: restricting stage `m₂` of `buildNestedDesign` to the first `m₁ + 1`
indices recovers stage `m₁`. -/
theorem buildNestedDesign_castLE {n : ℕ} (X₁ : Finset (Fin n))
    (step : ∀ k : ℕ, [NeZero k] → (Fin k → Finset (Fin n)) → Finset (Fin n))
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (i : Fin (m₁ + 1)) :
    buildNestedDesign X₁ step m₂ (Fin.castLE (Nat.succ_le_succ hle) i) =
      buildNestedDesign X₁ step m₁ i := by
  induction m₂ with
  | zero =>
    obtain rfl : m₁ = 0 := Nat.eq_zero_of_le_zero hle
    rfl
  | succ m₂ ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hm₁ : m₁ ≤ m₂ := Nat.lt_succ_iff.mp hlt
      have hcast : Fin.castLE (Nat.succ_le_succ hle) i =
          (Fin.castLE (Nat.succ_le_succ hm₁) i).castSucc := rfl
      rw [buildNestedDesign_succ, hcast, appendTest_castSucc, ih hm₁]

/-- Matrix prefix nesting property: the first `m₁ + 1` rows of the test matrix at stage `m₂`
coincide with the test matrix at stage `m₁`. -/
theorem designMatrix_buildNestedDesign_castLE {n : ℕ} (X₁ : Finset (Fin n))
    (step : ∀ k : ℕ, [NeZero k] → (Fin k → Finset (Fin n)) → Finset (Fin n))
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (i : Fin (m₁ + 1)) :
    designMatrix (buildNestedDesign X₁ step m₂) (Fin.castLE (Nat.succ_le_succ hle) i) =
      designMatrix (buildNestedDesign X₁ step m₁) i := by
  rw [designMatrix_row, designMatrix_row, buildNestedDesign_castLE X₁ step hle i]

/-- Iterating `appendTest` from `X₁ ∈ subsetsOfCard n s` with constant-weight step candidates
yields constant-row-weight `s` designs at every stage. -/
theorem isConstantRowWeight_buildNestedDesign {n s : ℕ} {X₁ : Finset (Fin n)}
    (hX₁ : X₁ ∈ subsetsOfCard n s)
    {step : ∀ k : ℕ, [NeZero k] → (Fin k → Finset (Fin n)) → Finset (Fin n)}
    (hstep : ∀ (k : ℕ) [NeZero k] (D : Fin k → Finset (Fin n)), step k D ∈ subsetsOfCard n s)
    (m : ℕ) :
    IsConstantRowWeight s (designMatrix (buildNestedDesign X₁ step m)) := by
  induction m with
  | zero =>
    rw [isConstantRowWeight_designMatrix_iff]
    intro _
    exact hX₁
  | succ m ih =>
    exact isConstantRowWeight_appendTest ih (hstep (m + 1) _)

/-- Iterating `buildNestedDesign` from any initial group `X₁` with frequency-balanced step
candidates yields near-constant-column-weight designs (`maxItemFreq - minItemFreq ≤ 1`) at every
stage `m`. -/
theorem itemFreqSpread_buildNestedDesign_le_one {n s : ℕ} [NeZero n] (X₁ : Finset (Fin n))
    {step : ∀ k : ℕ, [NeZero k] → (Fin k → Finset (Fin n)) → Finset (Fin n)}
    (hstep : ∀ (k : ℕ) [NeZero k] (D : Fin k → Finset (Fin n)),
      IsAlg1BalancedGroup D s (step k D))
    (m : ℕ) :
    maxItemFreq (buildNestedDesign X₁ step m) -
      minItemFreq (buildNestedDesign X₁ step m) ≤ 1 := by
  induction m with
  | zero =>
    have hmax : maxItemFreq (buildNestedDesign X₁ step 0) ≤ 1 := by
      rw [maxItemFreq_le_iff]
      intro j
      rw [itemFreq_apply]
      exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
    omega
  | succ m ih =>
    rw [buildNestedDesign_succ]
    exact itemFreqSpread_appendTest_le_one ih (hstep (m + 1) _)

private lemma minItemFreq_eq_div_of_spread_le_one {N n s : ℕ} [NeZero n]
    {D : Fin N → Finset (Fin n)} (hrow : IsConstantRowWeight s (designMatrix D))
    (hspread : maxItemFreq D - minItemFreq D ≤ 1) :
    minItemFreq D = (N * s) / n := by
  let lo := minItemFreq D
  have hsum : (∑ j : Fin n, itemFreq D j) = N * s := by
    simp only [itemFreq_def]
    rw [← sum_rowWeight_eq_sum_colWeight, Finset.sum_congr rfl fun i _ ↦ hrow i]
    simp
  have hlo_le : n * lo ≤ N * s := by
    calc
      n * lo = ∑ _j : Fin n, lo := by simp
      _ ≤ ∑ j : Fin n, itemFreq D j := Finset.sum_le_sum fun j _ ↦ minItemFreq_le D j
      _ = N * s := hsum
  obtain ⟨j₀, hj₀mem, hj₀eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (itemFreq D)
  rw [← minItemFreq_def] at hj₀eq
  have hhi_le : maxItemFreq D ≤ lo + 1 := by
    have h := minItemFreq_le_maxItemFreq D
    omega
  have hlt_hi : N * s < n * (lo + 1) := by
    calc
      N * s = ∑ j : Fin n, itemFreq D j := hsum.symm
      _ < ∑ _j : Fin n, (lo + 1) := by
            refine Finset.sum_lt_sum (fun j _ ↦ (le_maxItemFreq D j).trans hhi_le)
              ⟨j₀, hj₀mem, ?_⟩
            omega
      _ = n * (lo + 1) := by simp
  let q := (N * s) / n
  let r := (N * s) % n
  have hdiv : n * q + r = N * s := Nat.div_add_mod (N * s) n
  have hr : r < n := Nat.mod_lt (N * s) (NeZero.pos n)
  rcases lt_trichotomy lo q with hlt | heq | hgt
  · have hmul : n * (lo + 1) ≤ n * q := Nat.mul_le_mul_left n (by omega)
    omega
  · exact heq
  · have hmul : n * (q + 1) ≤ n * lo := Nat.mul_le_mul_left n (by omega)
    have hadd : n * (q + 1) = n * q + n := Nat.mul_add_one n q
    omega

/-- In any constant-row-weight `s` design `D` whose column frequency spread is at most `1`, every
column weight lies in `[(N * s) / n, (N * s) / n + 1]` (nearly doubly regular). -/
theorem colWeight_bounds_of_spread_le_one {N n s : ℕ} [NeZero n] {D : Fin N → Finset (Fin n)}
    (hrow : IsConstantRowWeight s (designMatrix D))
    (hspread : maxItemFreq D - minItemFreq D ≤ 1) (j : Fin n) :
    (N * s) / n ≤ colWeight (designMatrix D) j ∧
      colWeight (designMatrix D) j ≤ (N * s) / n + 1 := by
  have hlo := minItemFreq_eq_div_of_spread_le_one hrow hspread
  have hmin := minItemFreq_le D j
  have hmax := le_maxItemFreq D j
  rw [itemFreq_def] at hmin hmax
  omega

/-- Whenever `n ∣ N * s`, any constant-row-weight `s` design `D` with column frequency spread at
most `1` is an exact doubly regular design with column weight `(N * s) / n`. -/
theorem isDoublyRegularDesign_of_spread_le_one {N n s : ℕ} [NeZero n] {D : Fin N → Finset (Fin n)}
    (hrow : IsConstantRowWeight s (designMatrix D))
    (hspread : maxItemFreq D - minItemFreq D ≤ 1) (hdvd : n ∣ N * s) :
    IsDoublyRegularDesign s ((N * s) / n) (designMatrix D) := by
  rw [isDoublyRegularDesign_def]
  refine ⟨hrow, ?_⟩
  rw [isConstantColumnWeight_def]
  have hlo := minItemFreq_eq_div_of_spread_le_one hrow hspread
  have hsum : (∑ j : Fin n, itemFreq D j) = ∑ _j : Fin n, minItemFreq D := by
    simp only [itemFreq_def]
    rw [← sum_rowWeight_eq_sum_colWeight, Finset.sum_congr rfl fun i _ ↦ hrow i]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hlo]
    exact (Nat.mul_div_cancel' hdvd).symm
  have hall := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (f := fun _ : Fin n ↦ minItemFreq D) (g := itemFreq D)
    (fun j _ ↦ minItemFreq_le D j)).mp hsum.symm
  intro j
  have hj := (hall j (Finset.mem_univ j)).symm
  rwa [itemFreq_def, hlo] at hj

end Papers.arxiv_2101_06130
