module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Gu, Zhengchun Zhou, Avik Ranjan
   Adhikary, Yanghe Feng, Pingzhi Fan, "New Constructions of Golay Complementary Pair/Array with
   Large Zero Correlation Zone", arXiv:2108.05657 (v2), https://arxiv.org/abs/2108.05657.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05657.SeqZCZ
public import Papers.arxiv_2108_05657.BlockGCAP

/-!
# Worked Binary and Quaternary Golay ZCZ Examples (Examples 1–4)

This module formalizes the four explicit examples from Sections 3 and 4 of Gu, Zhou, Adhikary,
Feng, and Fan (`arXiv:2108.05657v2`):

* **Example 1** (``, `GCAP_Gu_Zhi_Avik_zhou.tex:431-448`): a length-10 binary
  Golay complementary pair `(a, b)` lifted via Construction 1 to a `(40, 11)`-GCP `(p, q)`.
* **Example 2** (``, `GCAP_Gu_Zhi_Avik_zhou.tex:452-475`): a length-3 quadriphase
  Golay complementary pair `(a, b) = ((1, 1, -1), (1, i, 1))` lifted via Construction 1 to a
  `(12, 4)`-GCP `(p, q)`, together with its full 12-entry periodic correlation vectors.
* **Example 3** (``, `GCAP_Gu_Zhi_Avik_zhou.tex:554-598`): a `2 × 3` quaternary
  Golay complementary array pair `(A, B)` lifted via Construction 2 to a `(2 × 12, 2 × 4)`-GCAP.
* **Example 4** (``, `GCAP_Gu_Zhi_Avik_zhou.tex:631-681`): the same `2 × 3` quaternary
  GCAP lifted via Construction 3 to an `(8 × 12, 3 × 4)`-GCAP.

## Main declarations

* `Papers.arxiv_2108_05657.ex1SeqA`, `Papers.arxiv_2108_05657.ex1SeqB`,
  `Papers.arxiv_2108_05657.isGolayComplementaryPairZCZ_ex1`: Example 1 (`(40, 11)`-GCP).
* `Papers.arxiv_2108_05657.ex2SeqA`, `Papers.arxiv_2108_05657.ex2SeqB`,
  `Papers.arxiv_2108_05657.isGolayComplementaryPairZCZ_ex2`,
  `Papers.arxiv_2108_05657.periodicAutoCorr1D_ex2Left`,
  `Papers.arxiv_2108_05657.periodicAutoCorr1D_ex2Right`,
  `Papers.arxiv_2108_05657.periodicCrossCorr1D_ex2`: Example 2 (`(12, 4)`-GCP).
* `Papers.arxiv_2108_05657.ex3MatA`, `Papers.arxiv_2108_05657.ex3MatB`,
  `Papers.arxiv_2108_05657.isGolayComplementaryArrayPairRectZCZ_ex3`:
  Example 3 (`(2 × 12, 2 × 4)`-GCAP).
* `Papers.arxiv_2108_05657.isGolayComplementaryArrayPairRectZCZ_ex4`:
  Example 4 (`(8 × 12, 3 × 4)`-GCAP).

## Source correspondence

* `GCAP_Gu_Zhi_Avik_zhou.tex` (`arXiv:2108.05657v2`):
  - Section 3, `` (lines 431–448): `isGolayComplementaryPairZCZ_ex1`.
  - Section 3, `` (lines 452–475): `isGolayComplementaryPairZCZ_ex2`,
    `periodicAutoCorr1D_ex2Left`, `periodicAutoCorr1D_ex2Right`, `periodicCrossCorr1D_ex2`.
  - Section 4, `` (lines 554–598): `isGolayComplementaryArrayPairRectZCZ_ex3`.
  - Section 4, `` (lines 631–681): `isGolayComplementaryArrayPairRectZCZ_ex4`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_05657

open scoped BigOperators
open PaperLib
open PaperLib.InformationTheory.GolayComplementary

/-! ### Example 1: Binary `(40, 11)`-GCP from a Length-10 Binary GCP -/

section ExampleOne

/-- First binary sequence `a = (1, 1, -1, 1, 1, 1, 1, 1, -1, -1)` of length 10 in Example 1
(``). -/
def ex1SeqA : Fin 10 → ℂ :=
  ![1, 1, -1, 1, 1, 1, 1, 1, -1, -1]

/-- Second binary sequence `b = (1, 1, -1, 1, -1, 1, -1, -1, 1, 1)` of length 10 in Example 1
(``). -/
def ex1SeqB : Fin 10 → ℂ :=
  ![1, 1, -1, 1, -1, 1, -1, -1, 1, 1]

/-- `ex1SeqA` has constant unit norm. -/
theorem isConstantUnitNorm_ex1SeqA : IsConstantUnitNorm ex1SeqA := by
  rw [isConstantUnitNorm_iff]
  intro i
  fin_cases i <;> simp [ex1SeqA]

/-- `ex1SeqB` has constant unit norm. -/
theorem isConstantUnitNorm_ex1SeqB : IsConstantUnitNorm ex1SeqB := by
  rw [isConstantUnitNorm_iff]
  intro i
  fin_cases i <;> simp [ex1SeqB]

/-- `(ex1SeqA, ex1SeqB)` is a binary Golay complementary pair of length 10. -/
theorem isGolayComplementaryPair_ex1 : IsGolayComplementaryPair ex1SeqA ex1SeqB := by
  rw [isGolayComplementaryPair_iff_pos]
  intro τ hτ_pos hτ_lt
  rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply,
    aperiodicCrossCorr_of_nonneg ex1SeqA ex1SeqA (by omega) (by omega),
    aperiodicCrossCorr_of_nonneg ex1SeqB ex1SeqB (by omega) (by omega)]
  interval_cases τ <;>
    simp [Fin.sum_univ_succ, ex1SeqA, ex1SeqB];
    norm_num

/-- **Example 1** (``, `GCAP_Gu_Zhi_Avik_zhou.tex:431-448`): Construction 1
applied to the length-10 binary GCP `(ex1SeqA, ex1SeqB)` with `(x₁, x₂, x₃, x₄) = (1, 1, 1, -1)`
produces a `(40, 11)`-GCP. -/
theorem isGolayComplementaryPairZCZ_ex1 :
    IsGolayComplementaryPairZCZ 11
      (seqZCZLeft ex1SeqA ex1SeqB 1 1 1 (-1))
      (seqZCZRight (seqReverseConj ex1SeqB) (-seqReverseConj ex1SeqA) 1 1 1 (-1)) :=
  isGolayComplementaryPairZCZ_seqZCZ_reverseConj
    isConstantUnitNorm_ex1SeqA isConstantUnitNorm_ex1SeqB isGolayComplementaryPair_ex1
    isBinarySign_one isBinarySign_one isBinarySign_one isBinarySign_neg_one (by norm_num)

end ExampleOne

/-! ### Example 2: Quadriphase `(12, 4)`-GCP from a Length-3 Quadriphase GCP -/

section ExampleTwo

/-- First sequence `a = (1, 1, -1)` of length 3 in Example 2 (``). -/
def ex2SeqA : Fin 3 → ℂ :=
  ![1, 1, -1]

/-- Second sequence `b = (1, i, 1)` of length 3 in Example 2 (``). -/
def ex2SeqB : Fin 3 → ℂ :=
  ![1, Complex.I, 1]

/-- `ex2SeqA` has constant unit norm. -/
theorem isConstantUnitNorm_ex2SeqA : IsConstantUnitNorm ex2SeqA := by
  rw [isConstantUnitNorm_iff]
  intro i
  fin_cases i <;> simp [ex2SeqA]

/-- `ex2SeqB` has constant unit norm. -/
theorem isConstantUnitNorm_ex2SeqB : IsConstantUnitNorm ex2SeqB := by
  rw [isConstantUnitNorm_iff]
  intro i
  fin_cases i <;> simp [ex2SeqB]

/-- `(ex2SeqA, ex2SeqB)` is a quadriphase Golay complementary pair of length 3. -/
theorem isGolayComplementaryPair_ex2 : IsGolayComplementaryPair ex2SeqA ex2SeqB := by
  rw [isGolayComplementaryPair_iff_pos]
  intro τ hτ_pos hτ_lt
  rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply,
    aperiodicCrossCorr_of_nonneg ex2SeqA ex2SeqA (by omega) (by omega),
    aperiodicCrossCorr_of_nonneg ex2SeqB ex2SeqB (by omega) (by omega)]
  interval_cases τ <;>
    simp [Fin.sum_univ_succ, ex2SeqA, ex2SeqB]

/-- **Example 2** (``, `GCAP_Gu_Zhi_Avik_zhou.tex:452-475`): Construction 1 applied
to the length-3 quadriphase GCP `(ex2SeqA, ex2SeqB)` with `(x₁, x₂, x₃, x₄) = (1, 1, 1, -1)`
produces a `(12, 4)`-GCP. -/
theorem isGolayComplementaryPairZCZ_ex2 :
    IsGolayComplementaryPairZCZ 4
      (seqZCZLeft ex2SeqA ex2SeqB 1 1 1 (-1))
      (seqZCZRight (seqReverseConj ex2SeqB) (-seqReverseConj ex2SeqA) 1 1 1 (-1)) :=
  isGolayComplementaryPairZCZ_seqZCZ_reverseConj
    isConstantUnitNorm_ex2SeqA isConstantUnitNorm_ex2SeqB isGolayComplementaryPair_ex2
    isBinarySign_one isBinarySign_one isBinarySign_one isBinarySign_neg_one (by norm_num)

private lemma cyclicShift_fin12_nat (j τ : Fin 12) :
    j.cyclicShift (τ.1 : ℤ) = ⟨(j.1 + τ.1) % 12, Nat.mod_lt _ (by decide)⟩ := by
  apply Fin.ext
  have h := congr_arg ZMod.val (Fin.natCast_cyclicShift j (τ.1 : ℤ))
  rw [ZMod.val_natCast_of_lt (j.cyclicShift (τ.1 : ℤ)).2] at h
  rw [h]
  push_cast
  rw [← Nat.cast_add, ZMod.val_natCast]

/-- Exact 12-entry periodic autocorrelation vector `(R_p(τ))_{τ=0}^{11}` in Example 2
(Eq. 464). -/
theorem periodicAutoCorr1D_ex2Left (τ : Fin 12) :
    periodicAutoCorr1D (seqZCZLeft ex2SeqA ex2SeqB 1 1 1 (-1)) (τ.1 : ℤ) =
      (![12, 0, 0, 0, -4, 0, 0, 0, -4, 0, 0, 0] : Fin 12 → ℂ) τ := by
  rw [periodicAutoCorr1D_apply, periodicCrossCorr1D_apply]
  simp_rw [cyclicShift_fin12_nat]
  fin_cases τ <;>
    simp [Fin.sum_univ_succ, seqZCZLeft_apply, ex2SeqA, ex2SeqB] <;>
    ring

/-- Exact 12-entry periodic autocorrelation vector `(R_q(τ))_{τ=0}^{11}` in Example 2
(Eq. 465). -/
theorem periodicAutoCorr1D_ex2Right (τ : Fin 12) :
    periodicAutoCorr1D
      (seqZCZRight (seqReverseConj ex2SeqB) (-seqReverseConj ex2SeqA) 1 1 1 (-1)) (τ.1 : ℤ) =
      (![12, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0] : Fin 12 → ℂ) τ := by
  rw [periodicAutoCorr1D_apply, periodicCrossCorr1D_apply]
  simp_rw [cyclicShift_fin12_nat]
  fin_cases τ <;>
    simp [Fin.sum_univ_succ, seqZCZRight_def, seqZCZLeft_apply, seqReverseConj_apply,
      ex2SeqA, ex2SeqB] <;>
    ring

/-- Exact 12-entry periodic cross-correlation vector `(R_{p,q}(τ))_{τ=0}^{11}` in Example 2
(Eq. 466). -/
theorem periodicCrossCorr1D_ex2 (τ : Fin 12) :
    periodicCrossCorr1D (seqZCZLeft ex2SeqA ex2SeqB 1 1 1 (-1))
      (seqZCZRight (seqReverseConj ex2SeqB) (-seqReverseConj ex2SeqA) 1 1 1 (-1)) (τ.1 : ℤ) =
      (![0, 0, 0, 0, -4, 4 - 4 * Complex.I, 4 * Complex.I, 4 + 4 * Complex.I,
        4, 0, 0, 0] : Fin 12 → ℂ) τ := by
  rw [periodicCrossCorr1D_apply]
  simp_rw [cyclicShift_fin12_nat]
  fin_cases τ <;>
    simp [Fin.sum_univ_succ, seqZCZRight_def, seqZCZLeft_apply, seqReverseConj_apply,
      ex2SeqA, ex2SeqB] <;>
    ring

end ExampleTwo

/-! ### Examples 3 and 4: Quaternary `2 × 3` GCAP Lifted to `2 × 12` and `8 × 12` GCAPs -/

section ExamplesThreeAndFour

/-- First `2 × 3` quaternary array `A = [[1, 1, -1], [-1, -i, -1]]` in Examples 3 and 4
(``, ``). -/
def ex3MatA : Matrix (Fin 2) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨0, _⟩, ⟨2, _⟩ => -1
    | ⟨1, _⟩, ⟨0, _⟩ => -1
    | ⟨1, _⟩, ⟨1, _⟩ => -Complex.I
    | ⟨1, _⟩, ⟨2, _⟩ => -1

/-- Second `2 × 3` quaternary array `B = [[1, 1, -1], [1, i, 1]]` in Examples 3 and 4
(``, ``). -/
def ex3MatB : Matrix (Fin 2) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨0, _⟩, ⟨2, _⟩ => -1
    | ⟨1, _⟩, ⟨0, _⟩ => 1
    | ⟨1, _⟩, ⟨1, _⟩ => Complex.I
    | ⟨1, _⟩, ⟨2, _⟩ => 1

private lemma complex_i_cancel₁ : -Complex.I + -1 + (Complex.I + 1) = 0 := by ring
private lemma complex_i_cancel₂ : -1 + Complex.I + (1 + -Complex.I) = 0 := by ring
private lemma complex_i_cancel₃ : -1 + -Complex.I + (1 + Complex.I) = 0 := by ring
private lemma complex_i_cancel₄ : Complex.I + -1 + (-Complex.I + 1) = 0 := by ring

/-- `(ex3MatA, ex3MatB)` is a quaternary Golay complementary array pair of size `2 × 3`. -/
theorem isGolayComplementaryArrayPair_ex3 :
    IsGolayComplementaryArrayPair ex3MatA ex3MatB := by
  rw [isGolayComplementaryArrayPair_iff, isUnimodularArray_iff, isUnimodularArray_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun τ₁ τ₂ hne ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [ex3MatA]
  · fin_cases i <;> fin_cases j <;> simp [ex3MatB]
  · by_cases h₁ : (2 : ℤ) ≤ |τ₁|
    · rw [Matrix.aperiodicAutoCorr2D_apply, Matrix.aperiodicAutoCorr2D_apply,
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_left _ _ h₁,
        Matrix.aperiodicCrossCorr2D_eq_zero_of_le_left _ _ h₁, add_zero]
    · by_cases h₂ : (3 : ℤ) ≤ |τ₂|
      · rw [Matrix.aperiodicAutoCorr2D_apply, Matrix.aperiodicAutoCorr2D_apply,
          Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ h₂,
          Matrix.aperiodicCrossCorr2D_eq_zero_of_le_right _ _ _ h₂, add_zero]
      · have h₁' : -1 ≤ τ₁ ∧ τ₁ ≤ 1 := by
          have := abs_lt.mp (not_le.mp h₁)
          omega
        have h₂' : -2 ≤ τ₂ ∧ τ₂ ≤ 2 := by
          have := abs_lt.mp (not_le.mp h₂)
          omega
        rcases h₁' with ⟨h₁lo, h₁hi⟩
        rcases h₂' with ⟨h₂lo, h₂hi⟩
        interval_cases τ₁ <;> interval_cases τ₂ <;>
          first
          | exact absurd rfl hne
          | simp [Matrix.aperiodicAutoCorr2D_apply, Matrix.aperiodicCrossCorr2D_apply,
              Fin.sum_univ_succ, ex3MatA, ex3MatB,
              complex_i_cancel₁, complex_i_cancel₂, complex_i_cancel₃, complex_i_cancel₄]

/-- **Example 3** (``, `GCAP_Gu_Zhi_Avik_zhou.tex:554-598`): Construction 2 applied
to `(ex3MatA, ex3MatB)` with `(x₁, x₂, x₃, x₄) = (1, 1, 1, -1)` yields a GCAP of size `2 × 12`
with rectangular periodic zero correlation zone `2 × 4`. -/
theorem isGolayComplementaryArrayPairRectZCZ_ex3 :
    IsGolayComplementaryArrayPairRectZCZ 2 4
      (arrayHorizZCZLeft ex3MatA ex3MatB 1 1 1 (-1))
      (arrayHorizZCZRight (arrayReverseConj ex3MatB) (-arrayReverseConj ex3MatA) 1 1 1 (-1)) :=
  isGolayComplementaryArrayPairRectZCZ_arrayHorizZCZ_reverseConj
    isGolayComplementaryArrayPair_ex3
    isBinarySign_one isBinarySign_one isBinarySign_one isBinarySign_neg_one (by norm_num)

/-- **Example 4** (``, `GCAP_Gu_Zhi_Avik_zhou.tex:631-681`): Construction 3 applied
to `(ex3MatA, ex3MatB)` yields a GCAP of size `8 × 12` with rectangular periodic zero
correlation zone `3 × 4`. -/
theorem isGolayComplementaryArrayPairRectZCZ_ex4 :
    IsGolayComplementaryArrayPairRectZCZ 3 4
      (arrayBlockZCZLeft ex3MatA ex3MatB)
      (arrayBlockZCZRight (arrayReverseConj ex3MatB) (-arrayReverseConj ex3MatA)) :=
  isGolayComplementaryArrayPairRectZCZ_arrayBlockZCZ_reverseConj
    isGolayComplementaryArrayPair_ex3

end ExamplesThreeAndFour

end Papers.arxiv_2108_05657
