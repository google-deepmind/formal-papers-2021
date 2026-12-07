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

public import Papers.arxiv_2108_05657.HorizZCZ

/-!
# One-Dimensional Golay Complementary Pairs with Zero Correlation Zone (Theorem 1)

This module proves Theorem 1 (`GCAP_Gu_Zhi_Avik_zhou.tex:380-385`) of Gu, Zhou, Adhikary, Feng,
and Fan (`arXiv:2108.05657v2`), establishing that the length-`4 * N` sequence pair
`p = x₁·a ‖ x₂·b ‖ x₃·a ‖ x₄·b`, `q = x₁·c ‖ x₂·d ‖ x₃·c ‖ x₄·d` built via Construction 1
(``) from a length-`N` Golay complementary pair `(a, b)` (`N ≥ 1`)
and any Golay mate `(c, d)` of `(a, b)` with binary signs `x₁, x₂, x₃, x₄ ∈ {+1, -1}`
satisfying `x₁ * x₂ + x₃ * x₄ = 0` is a Golay complementary pair of length `4 * N` with periodic
zero correlation zone `Zmin = N + 1`.

## Main declarations

* `Papers.arxiv_2108_05657.periodicCrossCorr1D`,
  `Papers.arxiv_2108_05657.periodicAutoCorr1D`:
  one-dimensional periodic cross-correlation and autocorrelation, together with their `1 × N`
  reduction from `Matrix.periodicCrossCorr2D`.
* `Papers.arxiv_2108_05657.periodicAutoCorr1D_seqZCZLeft_of_le`,
  `Papers.arxiv_2108_05657.periodicCrossCorr1D_seqZCZ_of_le`:
  exact periodic correlation formulas `R_p(τ) = 2 (C_a(τ) + C_b(τ))`,
  `R_q(τ) = 2 (C_c(τ) + C_d(τ))`, and `R_{p,q}(τ) = 2 (C_{a,c}(τ) + C_{b,d}(τ))` for
  `0 ≤ τ ≤ N` (Eqs. 395, 401–402).
* `Papers.arxiv_2108_05657.isGolayComplementaryPair_seqZCZ`:
  one-dimensional specialization (`s₁ = 1`, `s₂ = N`) of Lemma 2 (``).
* `Papers.arxiv_2108_05657.isGolayComplementaryPairZCZ_seqZCZ`,
  `Papers.arxiv_2108_05657.isGolayComplementaryPairZCZ_seqZCZ_reverseConj`:
  Theorem 1 (`GCAP_Gu_Zhi_Avik_zhou.tex:380-385`), proving `(p, q)` is a `(4 * N, N + 1)`-GCP.

## Source correspondence

* `GCAP_Gu_Zhi_Avik_zhou.tex` (`arXiv:2108.05657v2`):
  - Section 2, Definition 1 (`L₁ = 1` reduction): `periodicCrossCorr1D`,
    `periodicCrossCorr2D_one_row`.
  - Section 3, Theorem 1 (lines 380–423): `isGolayComplementaryPairZCZ_seqZCZ`,
    `periodicAutoCorr1D_seqZCZLeft_of_le`, `periodicCrossCorr1D_seqZCZ_of_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_05657

open scoped BigOperators
open PaperLib
open PaperLib.InformationTheory.GolayComplementary

/-! ### One-Dimensional Periodic Correlation (`L₁ = 1` Reduction) -/

section Periodic1D

/-- One-dimensional periodic cross-correlation
$R_{\mathbf{a}, \mathbf{b}}(\tau) = \sum_{j = 0}^{N - 1} a_j\,\overline{b_{(j + \tau) \bmod N}}$. -/
def periodicCrossCorr1D {N : ℕ} [NeZero N] (a b : Fin N → ℂ) (τ : ℤ) : ℂ :=
  ∑ j : Fin N, a j * star (b (j.cyclicShift τ))

/-- Pointwise evaluation formula for `periodicCrossCorr1D`. -/
@[simp]
theorem periodicCrossCorr1D_apply {N : ℕ} [NeZero N] (a b : Fin N → ℂ) (τ : ℤ) :
    periodicCrossCorr1D a b τ = ∑ j : Fin N, a j * star (b (j.cyclicShift τ)) := by
  rfl

/-- One-dimensional periodic autocorrelation
$R_{\mathbf{a}}(\tau) = R_{\mathbf{a}, \mathbf{a}}(\tau)$. -/
def periodicAutoCorr1D {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ : ℤ) : ℂ :=
  periodicCrossCorr1D a a τ

/-- Pointwise evaluation formula for `periodicAutoCorr1D`. -/
@[simp]
theorem periodicAutoCorr1D_apply {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ : ℤ) :
    periodicAutoCorr1D a τ = periodicCrossCorr1D a a τ := by
  rfl

/-- One-row (`1 × N`) two-dimensional periodic cross-correlation at row shift `0` reduces to
`periodicCrossCorr1D` (Definition 1 for `L₁ = 1`). -/
theorem periodicCrossCorr2D_one_row {N : ℕ} [NeZero N] (a b : Fin N → ℂ) (τ : ℤ) :
    Matrix.periodicCrossCorr2D (Matrix.of fun (_ : Fin 1) j ↦ a j)
      (Matrix.of fun (_ : Fin 1) j ↦ b j) 0 τ = periodicCrossCorr1D a b τ := by
  rw [Matrix.periodicCrossCorr2D_apply, periodicCrossCorr1D_apply, Fin.sum_univ_one]
  rfl

/-- One-row (`1 × N`) two-dimensional periodic autocorrelation at row shift `0` reduces to
`periodicAutoCorr1D`. -/
theorem periodicAutoCorr2D_one_row {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ : ℤ) :
    Matrix.periodicAutoCorr2D (Matrix.of fun (_ : Fin 1) j ↦ a j) 0 τ = periodicAutoCorr1D a τ := by
  rw [Matrix.periodicAutoCorr2D_apply, periodicAutoCorr1D_apply]
  exact periodicCrossCorr2D_one_row a a τ

end Periodic1D

/-! ### Construction 1 and Theorem 1 -/

section TheoremOne

/-- One-dimensional specialization (`s₁ = 1`, `s₂ = N`) of Lemma 2 (``):
`(seqZCZLeft a b x₁ x₂ x₃ x₄, seqZCZRight c d x₁ x₂ x₃ x₄)` is a unimodular Golay complementary
pair of length `4 * N`. -/
theorem isGolayComplementaryPair_seqZCZ {N : ℕ} {a b c d : Fin N → ℂ}
    (hMate : IsGolayMate a b c d)
    {x₁ x₂ x₃ x₄ : ℂ} (hx₁ : IsBinarySign x₁) (hx₂ : IsBinarySign x₂)
    (hx₃ : IsBinarySign x₃) (hx₄ : IsBinarySign x₄)
    (hortho : x₁ * x₂ + x₃ * x₄ = 0) :
    IsConstantUnitNorm (seqZCZLeft a b x₁ x₂ x₃ x₄) ∧
      IsConstantUnitNorm (seqZCZRight c d x₁ x₂ x₃ x₄) ∧
      IsGolayComplementaryPair
        (seqZCZLeft a b x₁ x₂ x₃ x₄) (seqZCZRight c d x₁ x₂ x₃ x₄) := by
  rw [← isGolayComplementaryArrayPair_one_row_iff, ← arrayHorizZCZLeft_one_row]
  have hR : (Matrix.of fun (_ : Fin 1) j ↦ seqZCZRight c d x₁ x₂ x₃ x₄ j) =
      arrayHorizZCZRight (Matrix.of fun (_ : Fin 1) j ↦ c j)
        (Matrix.of fun (_ : Fin 1) j ↦ d j) x₁ x₂ x₃ x₄ := by
    rw [seqZCZRight_def, arrayHorizZCZRight_def, arrayHorizZCZLeft_one_row]
  rw [hR]
  exact isGolayComplementaryArrayPair_arrayHorizZCZ
    ((isGolayArrayMate_one_row_iff a b c d).mpr hMate) hx₁ hx₂ hx₃ hx₄ hortho

/-- Periodic autocorrelation formula `R_p(τ) = 2 * (C_a(τ) + C_b(τ))` for `0 ≤ τ ≤ N`
(Eq. 395 in the proof of Theorem 1). -/
theorem periodicAutoCorr1D_seqZCZLeft_of_le {N : ℕ} [NeZero N] (a b : Fin N → ℂ)
    {x₁ x₂ x₃ x₄ : ℂ} (hx₁ : IsBinarySign x₁) (hx₂ : IsBinarySign x₂)
    (hx₃ : IsBinarySign x₃) (hx₄ : IsBinarySign x₄)
    (hortho : x₁ * x₂ + x₃ * x₄ = 0)
    {τ : ℤ} (hτ_lo : 0 ≤ τ) (hτ_hi : τ ≤ (N : ℤ)) :
    periodicAutoCorr1D (seqZCZLeft a b x₁ x₂ x₃ x₄) τ =
      2 * (aperiodicAutoCorr a τ + aperiodicAutoCorr b τ) := by
  rw [← periodicAutoCorr2D_one_row, ← arrayHorizZCZLeft_one_row]
  have hzcz := periodicAutoCorr2D_arrayHorizZCZLeft_of_zcz
    (Matrix.of fun (_ : Fin 1) j ↦ a j) (Matrix.of fun (_ : Fin 1) j ↦ b j)
    hx₁ hx₂ hx₃ hx₄ hortho (τ₁ := 0) (τ₂ := τ) (by simp)
    (by
      rw [abs_of_nonneg hτ_lo]
      omega)
  dsimp at hzcz
  have hzA : Matrix.aperiodicAutoCorr2D (Matrix.of fun (_ : Fin 1) j ↦ a j) (-1) τ = 0 := by
    rw [Matrix.aperiodicAutoCorr2D_apply]
    exact Matrix.aperiodicCrossCorr2D_eq_zero_of_le_left _ _ (by norm_num) τ
  have hzB : Matrix.aperiodicAutoCorr2D (Matrix.of fun (_ : Fin 1) j ↦ b j) (-1) τ = 0 := by
    rw [Matrix.aperiodicAutoCorr2D_apply]
    exact Matrix.aperiodicCrossCorr2D_eq_zero_of_le_left _ _ (by norm_num) τ
  rw [hzA, hzB, Matrix.aperiodicAutoCorr2D_apply, Matrix.aperiodicAutoCorr2D_apply,
    Matrix.aperiodicCrossCorr2D_one_row, Matrix.aperiodicCrossCorr2D_one_row] at hzcz
  simpa [aperiodicAutoCorr_apply] using hzcz

/-- Periodic cross-correlation formula `R_{p, q}(τ) = 2 * (C_{a, c}(τ) + C_{b, d}(τ))` for
`0 ≤ τ ≤ N` (Eq. 402 in the proof of Theorem 1). -/
theorem periodicCrossCorr1D_seqZCZ_of_le {N : ℕ} [NeZero N] (a b c d : Fin N → ℂ)
    {x₁ x₂ x₃ x₄ : ℂ} (hx₁ : IsBinarySign x₁) (hx₂ : IsBinarySign x₂)
    (hx₃ : IsBinarySign x₃) (hx₄ : IsBinarySign x₄)
    (hortho : x₁ * x₂ + x₃ * x₄ = 0)
    {τ : ℤ} (hτ_lo : 0 ≤ τ) (hτ_hi : τ ≤ (N : ℤ)) :
    periodicCrossCorr1D (seqZCZLeft a b x₁ x₂ x₃ x₄) (seqZCZRight c d x₁ x₂ x₃ x₄) τ =
      2 * (aperiodicCrossCorr a c τ + aperiodicCrossCorr b d τ) := by
  rw [← periodicCrossCorr2D_one_row, ← arrayHorizZCZLeft_one_row]
  have hR : (Matrix.of fun (_ : Fin 1) j ↦ seqZCZRight c d x₁ x₂ x₃ x₄ j) =
      arrayHorizZCZRight (Matrix.of fun (_ : Fin 1) j ↦ c j)
        (Matrix.of fun (_ : Fin 1) j ↦ d j) x₁ x₂ x₃ x₄ := by
    rw [seqZCZRight_def, arrayHorizZCZRight_def, arrayHorizZCZLeft_one_row]
  rw [hR]
  have hzcz := periodicCrossCorr2D_arrayHorizZCZ_of_zcz
    (Matrix.of fun (_ : Fin 1) j ↦ a j) (Matrix.of fun (_ : Fin 1) j ↦ b j)
    (Matrix.of fun (_ : Fin 1) j ↦ c j) (Matrix.of fun (_ : Fin 1) j ↦ d j)
    hx₁ hx₂ hx₃ hx₄ hortho (τ₁ := 0) (τ₂ := τ) (by simp)
    (by
      rw [abs_of_nonneg hτ_lo]
      omega)
  dsimp at hzcz
  have hzAC : Matrix.aperiodicCrossCorr2D
      (Matrix.of fun (_ : Fin 1) j ↦ a j) (Matrix.of fun (_ : Fin 1) j ↦ c j) (-1) τ = 0 :=
    Matrix.aperiodicCrossCorr2D_eq_zero_of_le_left _ _ (by norm_num) τ
  have hzBD : Matrix.aperiodicCrossCorr2D
      (Matrix.of fun (_ : Fin 1) j ↦ b j) (Matrix.of fun (_ : Fin 1) j ↦ d j) (-1) τ = 0 :=
    Matrix.aperiodicCrossCorr2D_eq_zero_of_le_left _ _ (by norm_num) τ
  rw [hzAC, hzBD, Matrix.aperiodicCrossCorr2D_one_row,
    Matrix.aperiodicCrossCorr2D_one_row] at hzcz
  simpa using hzcz

/-- **Theorem 1** (`GCAP_Gu_Zhi_Avik_zhou.tex:380-385`): Let `(a, b)` be a unimodular Golay
complementary pair of length `N ≥ 1` and `(c, d)` be a Golay mate of `(a, b)`. For any binary
signs `x₁, x₂, x₃, x₄ ∈ {+1, -1}` satisfying `x₁ * x₂ + x₃ * x₄ = 0`, the length-`4 * N` sequence
pair `(p, q)` generated via Construction 1 (``) is a Golay
complementary pair of length `4 * N` with periodic zero correlation zone `Zmin = N + 1`. -/
theorem isGolayComplementaryPairZCZ_seqZCZ {N : ℕ} [NeZero N] {a b c d : Fin N → ℂ}
    (hMate : IsGolayMate a b c d)
    {x₁ x₂ x₃ x₄ : ℂ} (hx₁ : IsBinarySign x₁) (hx₂ : IsBinarySign x₂)
    (hx₃ : IsBinarySign x₃) (hx₄ : IsBinarySign x₄)
    (hortho : x₁ * x₂ + x₃ * x₄ = 0) :
    IsGolayComplementaryPairZCZ (N + 1)
      (seqZCZLeft a b x₁ x₂ x₃ x₄) (seqZCZRight c d x₁ x₂ x₃ x₄) := by
  rw [← isGolayComplementaryArrayPairRectZCZ_one_row_iff, ← arrayHorizZCZLeft_one_row]
  have hR : (Matrix.of fun (_ : Fin 1) j ↦ seqZCZRight c d x₁ x₂ x₃ x₄ j) =
      arrayHorizZCZRight (Matrix.of fun (_ : Fin 1) j ↦ c j)
        (Matrix.of fun (_ : Fin 1) j ↦ d j) x₁ x₂ x₃ x₄ := by
    rw [seqZCZRight_def, arrayHorizZCZRight_def, arrayHorizZCZLeft_one_row]
  rw [hR]
  exact isGolayComplementaryArrayPairRectZCZ_arrayHorizZCZ
    ((isGolayArrayMate_one_row_iff a b c d).mpr hMate) hx₁ hx₂ hx₃ hx₄ hortho

/-- Canonical-mate specialization of Theorem 1 (`GCAP_Gu_Zhi_Avik_zhou.tex:380-385`) using
`(c, d) = (overleftarrow{b^*}, -overleftarrow{a^*})`. -/
theorem isGolayComplementaryPairZCZ_seqZCZ_reverseConj {N : ℕ} [NeZero N] {a b : Fin N → ℂ}
    (ha : IsConstantUnitNorm a) (hb : IsConstantUnitNorm b)
    (hab : IsGolayComplementaryPair a b)
    {x₁ x₂ x₃ x₄ : ℂ} (hx₁ : IsBinarySign x₁) (hx₂ : IsBinarySign x₂)
    (hx₃ : IsBinarySign x₃) (hx₄ : IsBinarySign x₄)
    (hortho : x₁ * x₂ + x₃ * x₄ = 0) :
    IsGolayComplementaryPairZCZ (N + 1)
      (seqZCZLeft a b x₁ x₂ x₃ x₄)
      (seqZCZRight (seqReverseConj b) (-seqReverseConj a) x₁ x₂ x₃ x₄) :=
  isGolayComplementaryPairZCZ_seqZCZ (isGolayMate_reverseConj ha hb hab)
    hx₁ hx₂ hx₃ hx₄ hortho

end TheoremOne

end Papers.arxiv_2108_05657
