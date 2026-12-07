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

public import PaperLib.InformationTheory.Coding.GolayComplementary.ArrayPair

/-!
# Core Constructions and Sign Definitions for Golay Complementary Pairs and Arrays with ZCZ

This module defines the binary sign predicate `x ∈ {+1, -1}` and the three systematic Golay
complementary constructions of Gu, Zhou, Adhikary, Feng, and Fan (`arXiv:2108.05657v2`):

* `Papers.arxiv_2108_05657.IsBinarySign`: predicate `x = 1 ∨ x = -1` on `ℂ`, together with
  unit-modulus, involution, and orthogonality identities (`x₁ * x₂ + x₃ * x₄ = 0`).
* `Papers.arxiv_2108_05657.seqZCZLeft`, `Papers.arxiv_2108_05657.seqZCZRight`:
  Construction 1 (``), forming length-`4 * N` sequences
  `p = x₁·a ‖ x₂·b ‖ x₃·a ‖ x₄·b` and `q = x₁·c ‖ x₂·d ‖ x₃·c ‖ x₄·d` from a length-`N`
  Golay complementary pair `(a, b)` and its mate `(c, d)`.
* `Papers.arxiv_2108_05657.arrayHorizZCZLeft`, `Papers.arxiv_2108_05657.arrayHorizZCZRight`:
  Construction 2 (``), forming `s₁ × (4 * s₂)` arrays
  `P = [x₁ A, x₂ B, x₃ A, x₄ B]` and `Q = [x₁ C, x₂ D, x₃ C, x₄ D]`.
* `Papers.arxiv_2108_05657.arrayBlockZCZLeft`, `Papers.arxiv_2108_05657.arrayBlockZCZRight`:
  Construction 3 (``), forming `(4 * s₁) × (4 * s₂)` block arrays
  and characterizing them via horizontal concatenation and matrix transposition.

## Main declarations

* `Papers.arxiv_2108_05657.IsBinarySign`
* `Papers.arxiv_2108_05657.seqZCZLeft`, `Papers.arxiv_2108_05657.seqZCZRight`
* `Papers.arxiv_2108_05657.arrayHorizZCZLeft`, `Papers.arxiv_2108_05657.arrayHorizZCZRight`
* `Papers.arxiv_2108_05657.arrayBlockZCZLeft`, `Papers.arxiv_2108_05657.arrayBlockZCZRight`

## Source correspondence

* `GCAP_Gu_Zhi_Avik_zhou.tex` (`arXiv:2108.05657v2`):
  - Section 3, ``: `seqZCZLeft`, `seqZCZRight`.
  - Section 4, ``: `arrayHorizZCZLeft`, `arrayHorizZCZRight`.
  - Section 4, ``: `arrayBlockZCZLeft`, `arrayBlockZCZRight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_05657

open PaperLib
open PaperLib.InformationTheory.GolayComplementary

/-! ### Binary Signs `{+1, -1}` -/

section BinarySign

/-- A complex scalar `x : ℂ` is a *binary sign* if `x ∈ {+1, -1}`. -/
def IsBinarySign (x : ℂ) : Prop :=
  x = 1 ∨ x = -1

/-- Definitional equation for `IsBinarySign`. -/
theorem isBinarySign_def (x : ℂ) :
    IsBinarySign x = (x = 1 ∨ x = -1) := by
  rfl

/-- Characterization of `IsBinarySign`. -/
@[simp]
theorem isBinarySign_iff {x : ℂ} :
    IsBinarySign x ↔ x = 1 ∨ x = -1 := by
  rfl

/-- `+1` is a binary sign. -/
theorem isBinarySign_one : IsBinarySign 1 :=
  Or.inl rfl

/-- `-1` is a binary sign. -/
theorem isBinarySign_neg_one : IsBinarySign (-1) :=
  Or.inr rfl

/-- Every binary sign has unit modulus. -/
theorem IsBinarySign.norm_eq_one {x : ℂ} (hx : IsBinarySign x) :
    ‖x‖ = 1 := by
  rcases hx with rfl | rfl <;> simp

/-- Every binary sign squares to `1`. -/
theorem IsBinarySign.mul_self {x : ℂ} (hx : IsBinarySign x) :
    x * x = 1 := by
  rcases hx with rfl | rfl <;> norm_num

/-- Every binary sign is fixed by complex conjugation. -/
theorem IsBinarySign.star_eq_self {x : ℂ} (hx : IsBinarySign x) :
    star x = x := by
  rcases hx with rfl | rfl <;> simp

/-- For binary signs `x₁, x₂, x₃, x₄ ∈ {+1, -1}`, the orthogonality condition
`x₁ * x₂ + x₃ * x₄ = 0` is equivalent to `x₂ * x₃ + x₁ * x₄ = 0`. -/
theorem IsBinarySign.ortho_swap {x₁ x₂ x₃ x₄ : ℂ}
    (h₁ : IsBinarySign x₁) (h₂ : IsBinarySign x₂)
    (h₃ : IsBinarySign x₃) (h₄ : IsBinarySign x₄) :
    x₁ * x₂ + x₃ * x₄ = 0 ↔ x₂ * x₃ + x₁ * x₄ = 0 := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
    rcases h₃ with rfl | rfl <;> rcases h₄ with rfl | rfl <;> norm_num

end BinarySign

/-! ### One-Dimensional Golay Mates (`L₁ = 1` Reduction) -/

section OneDimMate

/-- Two one-dimensional sequences `(c, d)` of length `N` form a *Golay mate* of `(a, b)`
(Definition 4 for `L₁ = 1`, ``) if both `(a, b)` and `(c, d)` are
unimodular Golay complementary pairs and `ρ_{a,c}(τ) + ρ_{b,d}(τ) = 0` for all `τ : ℤ`. -/
def IsGolayMate {N : ℕ} (a b c d : Fin N → ℂ) : Prop :=
  IsConstantUnitNorm a ∧ IsConstantUnitNorm b ∧
    IsConstantUnitNorm c ∧ IsConstantUnitNorm d ∧
    IsGolayComplementaryPair a b ∧ IsGolayComplementaryPair c d ∧
    ∀ τ : ℤ, aperiodicCrossCorr a c τ + aperiodicCrossCorr b d τ = 0

/-- Definitional equation for `IsGolayMate`. -/
theorem isGolayMate_def {N : ℕ} (a b c d : Fin N → ℂ) :
    IsGolayMate a b c d =
      (IsConstantUnitNorm a ∧ IsConstantUnitNorm b ∧
        IsConstantUnitNorm c ∧ IsConstantUnitNorm d ∧
        IsGolayComplementaryPair a b ∧ IsGolayComplementaryPair c d ∧
        ∀ τ : ℤ, aperiodicCrossCorr a c τ + aperiodicCrossCorr b d τ = 0) := by
  rfl

/-- Characterization of `IsGolayMate`. -/
theorem isGolayMate_iff {N : ℕ} {a b c d : Fin N → ℂ} :
    IsGolayMate a b c d ↔
      IsConstantUnitNorm a ∧ IsConstantUnitNorm b ∧
        IsConstantUnitNorm c ∧ IsConstantUnitNorm d ∧
        IsGolayComplementaryPair a b ∧ IsGolayComplementaryPair c d ∧
        ∀ τ : ℤ, aperiodicCrossCorr a c τ + aperiodicCrossCorr b d τ = 0 := by
  rfl

/-- One-dimensional reversal-conjugation $\overleftarrow{\mathbf{a}^*}$ given by
$(\overleftarrow{\mathbf{a}^*})_j = \overline{a_{N - 1 - j}}$. -/
def seqReverseConj {N : ℕ} (a : Fin N → ℂ) : Fin N → ℂ :=
  fun j ↦ star (a (Fin.rev j))

/-- Pointwise evaluation of `seqReverseConj`. -/
@[simp]
theorem seqReverseConj_apply {N : ℕ} (a : Fin N → ℂ) (j : Fin N) :
    seqReverseConj a j = star (a (Fin.rev j)) := by
  rfl

/-- A `1 × N` Golay array mate reduces to a one-dimensional Golay mate. -/
theorem isGolayArrayMate_one_row_iff {N : ℕ} (a b c d : Fin N → ℂ) :
    IsGolayArrayMate
      (Matrix.of fun (_ : Fin 1) j ↦ a j)
      (Matrix.of fun (_ : Fin 1) j ↦ b j)
      (Matrix.of fun (_ : Fin 1) j ↦ c j)
      (Matrix.of fun (_ : Fin 1) j ↦ d j) ↔
      IsGolayMate a b c d := by
  rw [isGolayArrayMate_iff, isGolayMate_iff,
    isGolayComplementaryArrayPair_one_row_iff, isGolayComplementaryArrayPair_one_row_iff]
  refine ⟨fun ⟨hab, hcd, hcorr⟩ ↦
      ⟨hab.1, hab.2.1, hcd.1, hcd.2.1, hab.2.2, hcd.2.2, fun τ ↦ ?_⟩,
    fun ⟨ha, hb, hc, hd, hab, hcd, hcorr⟩ ↦
      ⟨⟨ha, hb, hab⟩, ⟨hc, hd, hcd⟩, fun τ₁ τ₂ ↦ ?_⟩⟩
  · simpa [Matrix.aperiodicCrossCorr2D_one_row] using hcorr 0 τ
  · by_cases h₁ : τ₁ = 0
    · subst h₁
      simpa [Matrix.aperiodicCrossCorr2D_one_row] using hcorr τ₂
    · simp [Matrix.aperiodicCrossCorr2D_one_row, h₁]

/-- Canonical one-dimensional Golay mate
$(\overleftarrow{\mathbf{b}^*}, -\overleftarrow{\mathbf{a}^*})$ of a unimodular GCP
$(\mathbf{a}, \mathbf{b})$ (Lemma 1 for `L₁ = 1`). -/
theorem isGolayMate_reverseConj {N : ℕ} {a b : Fin N → ℂ}
    (ha : IsConstantUnitNorm a) (hb : IsConstantUnitNorm b)
    (hab : IsGolayComplementaryPair a b) :
    IsGolayMate a b (seqReverseConj b) (-seqReverseConj a) := by
  rw [← isGolayArrayMate_one_row_iff]
  have h1 : (Matrix.of fun (_ : Fin 1) j ↦ seqReverseConj b j) =
      arrayReverseConj (Matrix.of fun (_ : Fin 1) j ↦ b j) := by
    ext i j
    simp [seqReverseConj_apply, arrayReverseConj_apply]
  have h2 : (Matrix.of fun (_ : Fin 1) j ↦ (-seqReverseConj a) j) =
      -arrayReverseConj (Matrix.of fun (_ : Fin 1) j ↦ a j) := by
    ext i j
    simp [seqReverseConj_apply, arrayReverseConj_apply]
  rw [h1, h2]
  exact isGolayArrayMate_reverseConj
    ((isGolayComplementaryArrayPair_one_row_iff a b).mpr ⟨ha, hb, hab⟩)

end OneDimMate

/-! ### Construction 1: Length-`4N` Sequence Pairs -/

section SeqConstruction

/-- First sequence `p = x₁·a ‖ x₂·b ‖ x₃·a ‖ x₄·b` of length `4 * N` in Construction 1
(``). -/
def seqZCZLeft {N : ℕ} (a b : Fin N → ℂ) (x₁ x₂ x₃ x₄ : ℂ) (j : Fin (4 * N)) : ℂ :=
  let k : Fin N := ⟨j.1 % N, Nat.mod_lt j.1 (by have := j.2; omega)⟩
  match j.1 / N with
  | 0 => x₁ * a k
  | 1 => x₂ * b k
  | 2 => x₃ * a k
  | _ => x₄ * b k

/-- Pointwise evaluation of `seqZCZLeft`. -/
theorem seqZCZLeft_apply {N : ℕ} (a b : Fin N → ℂ) (x₁ x₂ x₃ x₄ : ℂ) (j : Fin (4 * N)) :
    seqZCZLeft a b x₁ x₂ x₃ x₄ j =
      let k : Fin N := ⟨j.1 % N, Nat.mod_lt j.1 (by have := j.2; omega)⟩
      match j.1 / N with
      | 0 => x₁ * a k
      | 1 => x₂ * b k
      | 2 => x₃ * a k
      | _ => x₄ * b k := by
  rfl

/-- Second sequence `q = x₁·c ‖ x₂·d ‖ x₃·c ‖ x₄·d` of length `4 * N` in Construction 1
(``). -/
def seqZCZRight {N : ℕ} (c d : Fin N → ℂ) (x₁ x₂ x₃ x₄ : ℂ) : Fin (4 * N) → ℂ :=
  seqZCZLeft c d x₁ x₂ x₃ x₄

/-- Definitional equation for `seqZCZRight`. -/
theorem seqZCZRight_def {N : ℕ} (c d : Fin N → ℂ) (x₁ x₂ x₃ x₄ : ℂ) :
    seqZCZRight c d x₁ x₂ x₃ x₄ = seqZCZLeft c d x₁ x₂ x₃ x₄ := by
  rfl

/-- Block-0 evaluation of `seqZCZLeft`. -/
@[simp]
theorem seqZCZLeft_block0 {N : ℕ} (a b : Fin N → ℂ) (x₁ x₂ x₃ x₄ : ℂ) (k : Fin N) :
    seqZCZLeft a b x₁ x₂ x₃ x₄ ⟨k.1, by omega⟩ = x₁ * a k := by
  have hk : k.1 < N := k.2
  have hdiv : k.1 / N = 0 := Nat.div_eq_of_lt hk
  have hmod : k.1 % N = k.1 := Nat.mod_eq_of_lt hk
  simp [seqZCZLeft, hdiv, hmod]

/-- Block-1 evaluation of `seqZCZLeft`. -/
@[simp]
theorem seqZCZLeft_block1 {N : ℕ} (a b : Fin N → ℂ) (x₁ x₂ x₃ x₄ : ℂ) (k : Fin N) :
    seqZCZLeft a b x₁ x₂ x₃ x₄ ⟨N + k.1, by omega⟩ = x₂ * b k := by
  have hk : k.1 < N := k.2
  have hN : 0 < N := by omega
  have hdiv : (N + k.1) / N = 1 := by
    rw [Nat.add_div_left _ hN, Nat.div_eq_of_lt hk]
  have hmod : (N + k.1) % N = k.1 := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hk]
  simp [seqZCZLeft, hdiv, hmod]

/-- Block-2 evaluation of `seqZCZLeft`. -/
@[simp]
theorem seqZCZLeft_block2 {N : ℕ} (a b : Fin N → ℂ) (x₁ x₂ x₃ x₄ : ℂ) (k : Fin N) :
    seqZCZLeft a b x₁ x₂ x₃ x₄ ⟨2 * N + k.1, by omega⟩ = x₃ * a k := by
  have hk : k.1 < N := k.2
  have hN : 0 < N := by omega
  have h2 : 2 * N + k.1 = N + (N + k.1) := by omega
  have hdiv : (2 * N + k.1) / N = 2 := by
    rw [h2, Nat.add_div_left _ hN, Nat.add_div_left _ hN, Nat.div_eq_of_lt hk]
  have hmod : (2 * N + k.1) % N = k.1 := by
    rw [h2, Nat.add_mod_left, Nat.add_mod_left, Nat.mod_eq_of_lt hk]
  simp [seqZCZLeft, hdiv, hmod]

/-- Block-3 evaluation of `seqZCZLeft`. -/
@[simp]
theorem seqZCZLeft_block3 {N : ℕ} (a b : Fin N → ℂ) (x₁ x₂ x₃ x₄ : ℂ) (k : Fin N) :
    seqZCZLeft a b x₁ x₂ x₃ x₄ ⟨3 * N + k.1, by omega⟩ = x₄ * b k := by
  have hk : k.1 < N := k.2
  have hN : 0 < N := by omega
  have h3 : 3 * N + k.1 = N + (N + (N + k.1)) := by omega
  have hdiv : (3 * N + k.1) / N = 3 := by
    rw [h3, Nat.add_div_left _ hN, Nat.add_div_left _ hN, Nat.add_div_left _ hN,
      Nat.div_eq_of_lt hk]
  have hmod : (3 * N + k.1) % N = k.1 := by
    rw [h3, Nat.add_mod_left, Nat.add_mod_left, Nat.add_mod_left, Nat.mod_eq_of_lt hk]
  simp [seqZCZLeft, hdiv, hmod]

/-- General block-index evaluation of `seqZCZLeft` at index `u.1 * N + k.1`. -/
theorem seqZCZLeft_block {N : ℕ} (a b : Fin N → ℂ) (x₁ x₂ x₃ x₄ : ℂ) (u : Fin 4) (k : Fin N) :
    seqZCZLeft a b x₁ x₂ x₃ x₄ ⟨u.1 * N + k.1, by
      have hu : u.1 < 4 := u.2
      have hk : k.1 < N := k.2
      nlinarith⟩ =
      match u with
      | ⟨0, _⟩ => x₁ * a k
      | ⟨1, _⟩ => x₂ * b k
      | ⟨2, _⟩ => x₃ * a k
      | ⟨3, _⟩ => x₄ * b k := by
  fin_cases u <;> simp

/-- `seqZCZLeft` preserves constant unit norm when `x₁, x₂, x₃, x₄` are binary signs. -/
theorem isConstantUnitNorm_seqZCZLeft {N : ℕ} {a b : Fin N → ℂ} {x₁ x₂ x₃ x₄ : ℂ}
    (ha : IsConstantUnitNorm a) (hb : IsConstantUnitNorm b)
    (hx₁ : IsBinarySign x₁) (hx₂ : IsBinarySign x₂)
    (hx₃ : IsBinarySign x₃) (hx₄ : IsBinarySign x₄) :
    IsConstantUnitNorm (seqZCZLeft a b x₁ x₂ x₃ x₄) := by
  rw [isConstantUnitNorm_iff] at ha hb ⊢
  intro j
  have hj : j.1 < 4 * N := j.2
  have hN : 0 < N := by omega
  let u : Fin 4 := ⟨j.1 / N, Nat.div_lt_of_lt_mul (by omega)⟩
  let k : Fin N := ⟨j.1 % N, Nat.mod_lt j.1 hN⟩
  have hidx : j = ⟨u.1 * N + k.1, by
      have hu : u.1 < 4 := u.2
      have hk : k.1 < N := k.2
      nlinarith⟩ := by
    ext
    dsimp [u, k]
    linarith [Nat.div_add_mod j.1 N]
  rw [hidx, seqZCZLeft_block]
  rcases u with ⟨_ | _ | _ | _ | u_val, hu⟩
  · simp [hx₁.norm_eq_one, ha k]
  · simp [hx₂.norm_eq_one, hb k]
  · simp [hx₃.norm_eq_one, ha k]
  · simp [hx₄.norm_eq_one, hb k]
  · omega

end SeqConstruction

/-! ### Construction 2: Horizontal `s₁ × 4s₂` Array Pairs -/

section ArrayHorizConstruction

/-- First array `P = [x₁ A, x₂ B, x₃ A, x₄ B]` of size `s₁ × (4 * s₂)` in Construction 2
(``). -/
def arrayHorizZCZLeft {s₁ s₂ : ℕ} (A B : Matrix (Fin s₁) (Fin s₂) ℂ)
    (x₁ x₂ x₃ x₄ : ℂ) : Matrix (Fin s₁) (Fin (4 * s₂)) ℂ :=
  Matrix.of fun i j ↦ seqZCZLeft (A i) (B i) x₁ x₂ x₃ x₄ j

/-- Second array `Q = [x₁ C, x₂ D, x₃ C, x₄ D]` of size `s₁ × (4 * s₂)` in Construction 2
(``). -/
def arrayHorizZCZRight {s₁ s₂ : ℕ} (C D : Matrix (Fin s₁) (Fin s₂) ℂ)
    (x₁ x₂ x₃ x₄ : ℂ) : Matrix (Fin s₁) (Fin (4 * s₂)) ℂ :=
  arrayHorizZCZLeft C D x₁ x₂ x₃ x₄

/-- Definitional equation for `arrayHorizZCZRight`. -/
theorem arrayHorizZCZRight_def {s₁ s₂ : ℕ} (C D : Matrix (Fin s₁) (Fin s₂) ℂ)
    (x₁ x₂ x₃ x₄ : ℂ) :
    arrayHorizZCZRight C D x₁ x₂ x₃ x₄ = arrayHorizZCZLeft C D x₁ x₂ x₃ x₄ := by
  rfl

/-- Row-wise evaluation of `arrayHorizZCZLeft`. -/
@[simp]
theorem arrayHorizZCZLeft_apply {s₁ s₂ : ℕ} (A B : Matrix (Fin s₁) (Fin s₂) ℂ)
    (x₁ x₂ x₃ x₄ : ℂ) (i : Fin s₁) (j : Fin (4 * s₂)) :
    arrayHorizZCZLeft A B x₁ x₂ x₃ x₄ i j = seqZCZLeft (A i) (B i) x₁ x₂ x₃ x₄ j := by
  rfl

/-- `1 × 4N` specialization of `arrayHorizZCZLeft` equals the one-row matrix of `seqZCZLeft`. -/
theorem arrayHorizZCZLeft_one_row {N : ℕ} (a b : Fin N → ℂ) (x₁ x₂ x₃ x₄ : ℂ) :
    arrayHorizZCZLeft (Matrix.of fun (_ : Fin 1) j ↦ a j)
      (Matrix.of fun (_ : Fin 1) j ↦ b j) x₁ x₂ x₃ x₄ =
      Matrix.of fun (_ : Fin 1) j ↦ seqZCZLeft a b x₁ x₂ x₃ x₄ j := by
  ext i j
  rfl

/-- `arrayHorizZCZLeft` preserves unimodularity when `x₁, x₂, x₃, x₄` are binary signs. -/
theorem isUnimodularArray_arrayHorizZCZLeft {s₁ s₂ : ℕ} {A B : Matrix (Fin s₁) (Fin s₂) ℂ}
    {x₁ x₂ x₃ x₄ : ℂ} (hA : IsUnimodularArray A) (hB : IsUnimodularArray B)
    (hx₁ : IsBinarySign x₁) (hx₂ : IsBinarySign x₂)
    (hx₃ : IsBinarySign x₃) (hx₄ : IsBinarySign x₄) :
    IsUnimodularArray (arrayHorizZCZLeft A B x₁ x₂ x₃ x₄) :=
  isUnimodularArray_iff.mpr fun i j ↦
    isConstantUnitNorm_iff.mp
      (isConstantUnitNorm_seqZCZLeft
        (isConstantUnitNorm_iff.mpr (isUnimodularArray_iff.mp hA i))
        (isConstantUnitNorm_iff.mpr (isUnimodularArray_iff.mp hB i))
        hx₁ hx₂ hx₃ hx₄) j

end ArrayHorizConstruction

/-! ### Construction 3: Two-Dimensional `(4s₁) × (4s₂)` Block Array Pairs -/

section ArrayBlockConstruction

/-- First `(4 * s₁) × (4 * s₂)` block array `P` in Construction 3
(``), built from `(A, B)` of size `s₁ × s₂`. -/
def arrayBlockZCZLeft {s₁ s₂ : ℕ} (A B : Matrix (Fin s₁) (Fin s₂) ℂ) :
    Matrix (Fin (4 * s₁)) (Fin (4 * s₂)) ℂ :=
  let P₁ := arrayHorizZCZLeft A B 1 1 1 (-1)
  let P₂ := arrayHorizZCZLeft A B 1 1 (-1) 1
  (arrayHorizZCZLeft P₁.transpose P₂.transpose 1 1 1 (-1)).transpose

/-- Second `(4 * s₁) × (4 * s₂)` block array `Q` in Construction 3
(``), built from `(C, D)` of size `s₁ × s₂`. -/
def arrayBlockZCZRight {s₁ s₂ : ℕ} (C D : Matrix (Fin s₁) (Fin s₂) ℂ) :
    Matrix (Fin (4 * s₁)) (Fin (4 * s₂)) ℂ :=
  arrayBlockZCZLeft C D

/-- Definitional transpose-of-horizontal characterization of `arrayBlockZCZLeft`. -/
theorem arrayBlockZCZLeft_eq_transpose {s₁ s₂ : ℕ} (A B : Matrix (Fin s₁) (Fin s₂) ℂ) :
    arrayBlockZCZLeft A B =
      (arrayHorizZCZLeft
        (arrayHorizZCZLeft A B 1 1 1 (-1)).transpose
        (arrayHorizZCZLeft A B 1 1 (-1) 1).transpose 1 1 1 (-1)).transpose := by
  rfl

/-- Definitional equation for `arrayBlockZCZRight`. -/
theorem arrayBlockZCZRight_def {s₁ s₂ : ℕ} (C D : Matrix (Fin s₁) (Fin s₂) ℂ) :
    arrayBlockZCZRight C D = arrayBlockZCZLeft C D := by
  rfl

/-- Explicit `4 × 4` block-entry evaluation of `arrayBlockZCZLeft` matching Construction 3
(``). -/
theorem arrayBlockZCZLeft_block {s₁ s₂ : ℕ} (A B : Matrix (Fin s₁) (Fin s₂) ℂ)
    (u : Fin 4) (r : Fin s₁) (v : Fin 4) (c : Fin s₂) :
    arrayBlockZCZLeft A B
      ⟨u.1 * s₁ + r.1, by
        have hu : u.1 < 4 := u.2
        have hr : r.1 < s₁ := r.2
        nlinarith⟩
      ⟨v.1 * s₂ + c.1, by
        have hv : v.1 < 4 := v.2
        have hc : c.1 < s₂ := c.2
        nlinarith⟩ =
      match u, v with
      | ⟨0, _⟩, ⟨0, _⟩ => A r c
      | ⟨0, _⟩, ⟨1, _⟩ => B r c
      | ⟨0, _⟩, ⟨2, _⟩ => A r c
      | ⟨0, _⟩, ⟨3, _⟩ => -B r c
      | ⟨1, _⟩, ⟨0, _⟩ => A r c
      | ⟨1, _⟩, ⟨1, _⟩ => B r c
      | ⟨1, _⟩, ⟨2, _⟩ => -A r c
      | ⟨1, _⟩, ⟨3, _⟩ => B r c
      | ⟨2, _⟩, ⟨0, _⟩ => A r c
      | ⟨2, _⟩, ⟨1, _⟩ => B r c
      | ⟨2, _⟩, ⟨2, _⟩ => A r c
      | ⟨2, _⟩, ⟨3, _⟩ => -B r c
      | ⟨3, _⟩, ⟨0, _⟩ => -A r c
      | ⟨3, _⟩, ⟨1, _⟩ => -B r c
      | ⟨3, _⟩, ⟨2, _⟩ => A r c
      | ⟨3, _⟩, ⟨3, _⟩ => -B r c := by
  dsimp [arrayBlockZCZLeft]
  rw [arrayHorizZCZLeft_apply, seqZCZLeft_block]
  fin_cases u <;> fin_cases v <;> simp

end ArrayBlockConstruction

end Papers.arxiv_2108_05657
