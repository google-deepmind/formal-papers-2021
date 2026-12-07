module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Andrea Švob, "Switching for
   2-designs", arXiv:2108.02529, https://arxiv.org/abs/2108.02529. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Papers.arxiv_2108_02529.Designs

/-!
# Hadamard Equivalence, Regular Hadamard Matrices, and Menon Designs

This module formalizes Hadamard-matrix equivalence, regular Hadamard matrices, and the equivalence
between regular Hadamard matrices of order `4 * u ^ 2` and symmetric `2-(4u^2, 2u^2 - u, u^2 - u)`
Menon designs from `arXiv:2108.02529v2` (Section 3.1, lines 174–178).

## Main declarations

- `Papers.arxiv_2108_02529.AreHadamardEquivalent`,
  `Papers.arxiv_2108_02529.areHadamardEquivalent_def`,
  `Papers.arxiv_2108_02529.areHadamardEquivalent_iff`,
  `Papers.arxiv_2108_02529.AreHadamardEquivalent.refl`,
  `Papers.arxiv_2108_02529.AreHadamardEquivalent.symm`,
  `Papers.arxiv_2108_02529.AreHadamardEquivalent.trans`,
  `Papers.arxiv_2108_02529.AreHadamardEquivalent.isHadamard`,
  `Papers.arxiv_2108_02529.AreHadamardEquivalent.quadSum_natAbs_mem`: signed row/column
  permutation equivalence on integer matrices, preservation of `Matrix.IsHadamard`, and the
  `4`-row-tuple absolute dot-sum invariant.
- `Papers.arxiv_2108_02529.IsRegularHadamardWith`,
  `Papers.arxiv_2108_02529.IsRegularHadamard`,
  `Papers.arxiv_2108_02529.IsRegularHadamardWith.neg`,
  `Papers.arxiv_2108_02529.IsRegularHadamardWith.transpose`,
  `Papers.arxiv_2108_02529.IsRegularHadamardWith.card_eq_sq`: regular integer Hadamard matrices
  and the square-order identity `(Fintype.card n : ℤ) = s ^ 2`.
- `Papers.arxiv_2108_02529.menonBlocksOfHadamard`,
  `Papers.arxiv_2108_02529.hadamardOfBlocks`,
  `Papers.arxiv_2108_02529.menonBlocksOfHadamard_hadamardOfBlocks`,
  `Papers.arxiv_2108_02529.hadamardOfBlocks_menonBlocksOfHadamard`,
  `Papers.arxiv_2108_02529.IsRegularHadamardWith.isSymmetricTwoDesign_menonBlocks`,
  `Papers.arxiv_2108_02529.IsSymmetricTwoDesign.isRegularHadamardWith_hadamardOfBlocks`,
  `Papers.arxiv_2108_02529.exists_isRegularHadamard_iff_exists_menonDesign`: bidirectional
  equivalence between regular Hadamard matrices of order `4 * u ^ 2` and symmetric
  `(4u^2, 2u^2 - u, u^2 - u)` Menon designs for `2 ≤ u`.

## Source correspondence

- `main.tex` (`arXiv:2108.02529v2`):
  - Section `` (lines 174–178): `AreHadamardEquivalent`,
    `IsRegularHadamardWith`, `IsRegularHadamard`, `menonBlocksOfHadamard`, `hadamardOfBlocks`,
    `IsRegularHadamardWith.isSymmetricTwoDesign_menonBlocks`,
    `IsSymmetricTwoDesign.isRegularHadamardWith_hadamardOfBlocks`,
    `exists_isRegularHadamard_iff_exists_menonDesign`.

## Formalization Notes

- Section `` (line 177) implicitly assumes `2 ≤ u` so that the Menon design
  parameters `(4u^2, 2u^2 - u, u^2 - u)` satisfy `1 < k < v - 1` (`u = 1` gives `k = 1`).
-/

@[expose] public section

open scoped Matrix
open BlockIncidence

namespace Papers.arxiv_2108_02529

section HadamardEquivalenceAndRegular

private lemma isRegularInt_of_ne_zero {z : ℤ} (hz : z ≠ 0) : IsRegular z :=
  ⟨fun _ _ h ↦ mul_left_cancel₀ hz h, fun _ _ h ↦ mul_right_cancel₀ hz h⟩

private lemma sign_mul_sign_mem {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

private lemma sign_mul_self {x : ℤ} (hx : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases hx with rfl | rfl <;> norm_num

private lemma sign_natAbs {x : ℤ} (hx : x = 1 ∨ x = -1) : x.natAbs = 1 := by
  rcases hx with rfl | rfl <;> rfl

/-- Two square integer matrices `H₁` and `H₂` are Hadamard equivalent if `H₂` is obtained from
`H₁` by permuting rows and columns (`σ, τ`) and negating rows and columns (`r, c ∈ {±1}`). -/
def AreHadamardEquivalent {m n : Type*} (H₁ : Matrix m m ℤ) (H₂ : Matrix n n ℤ) : Prop :=
  ∃ (σ τ : n ≃ m) (r c : n → ℤ),
    (∀ i, r i = 1 ∨ r i = -1) ∧ (∀ j, c j = 1 ∨ c j = -1) ∧
      ∀ i j, H₂ i j = r i * H₁ (σ i) (τ j) * c j

/-- Definitional unfolding of `AreHadamardEquivalent`. -/
lemma areHadamardEquivalent_def {m n : Type*} (H₁ : Matrix m m ℤ) (H₂ : Matrix n n ℤ) :
    AreHadamardEquivalent H₁ H₂ =
      (∃ (σ τ : n ≃ m) (r c : n → ℤ),
        (∀ i, r i = 1 ∨ r i = -1) ∧ (∀ j, c j = 1 ∨ c j = -1) ∧
          ∀ i j, H₂ i j = r i * H₁ (σ i) (τ j) * c j) :=
  rfl

/-- Characterization of `AreHadamardEquivalent`. -/
@[simp, grind =]
lemma areHadamardEquivalent_iff {m n : Type*} {H₁ : Matrix m m ℤ} {H₂ : Matrix n n ℤ} :
    AreHadamardEquivalent H₁ H₂ ↔
      ∃ (σ τ : n ≃ m) (r c : n → ℤ),
        (∀ i, r i = 1 ∨ r i = -1) ∧ (∀ j, c j = 1 ∨ c j = -1) ∧
          ∀ i j, H₂ i j = r i * H₁ (σ i) (τ j) * c j :=
  Iff.rfl

/-- Hadamard equivalence is reflexive. -/
theorem AreHadamardEquivalent.refl {n : Type*} (H : Matrix n n ℤ) :
    AreHadamardEquivalent H H :=
  ⟨Equiv.refl n, Equiv.refl n, fun _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl, fun i j ↦ by simp⟩

/-- Hadamard equivalence is symmetric. -/
theorem AreHadamardEquivalent.symm {m n : Type*} {H₁ : Matrix m m ℤ} {H₂ : Matrix n n ℤ}
    (h : AreHadamardEquivalent H₁ H₂) : AreHadamardEquivalent H₂ H₁ := by
  obtain ⟨σ, τ, r, c, hr, hc, hmul⟩ := h
  refine ⟨σ.symm, τ.symm, fun i ↦ r (σ.symm i), fun j ↦ c (τ.symm j),
    fun i ↦ hr _, fun j ↦ hc _, fun i j ↦ ?_⟩
  have h1 := hmul (σ.symm i) (τ.symm j)
  rw [σ.apply_symm_apply, τ.apply_symm_apply] at h1
  have hr2 : r (σ.symm i) * r (σ.symm i) = 1 := sign_mul_self (hr _)
  have hc2 : c (τ.symm j) * c (τ.symm j) = 1 := sign_mul_self (hc _)
  calc H₁ i j = (r (σ.symm i) * r (σ.symm i)) * H₁ i j * (c (τ.symm j) * c (τ.symm j)) := by
          rw [hr2, hc2, one_mul, mul_one]
    _ = r (σ.symm i) * (r (σ.symm i) * H₁ i j * c (τ.symm j)) * c (τ.symm j) := by ring
    _ = r (σ.symm i) * H₂ (σ.symm i) (τ.symm j) * c (τ.symm j) := by rw [← h1]

/-- Hadamard equivalence is transitive. -/
theorem AreHadamardEquivalent.trans {m n p : Type*} {H₁ : Matrix m m ℤ} {H₂ : Matrix n n ℤ}
    {H₃ : Matrix p p ℤ} (h₁₂ : AreHadamardEquivalent H₁ H₂)
    (h₂₃ : AreHadamardEquivalent H₂ H₃) : AreHadamardEquivalent H₁ H₃ := by
  obtain ⟨σ₁, τ₁, r₁, c₁, hr₁, hc₁, hmul₁⟩ := h₁₂
  obtain ⟨σ₂, τ₂, r₂, c₂, hr₂, hc₂, hmul₂⟩ := h₂₃
  refine ⟨σ₂.trans σ₁, τ₂.trans τ₁, fun k ↦ r₂ k * r₁ (σ₂ k), fun l ↦ c₁ (τ₂ l) * c₂ l,
    fun k ↦ sign_mul_sign_mem (hr₂ k) (hr₁ (σ₂ k)),
    fun l ↦ sign_mul_sign_mem (hc₁ (τ₂ l)) (hc₂ l), fun k l ↦ ?_⟩
  rw [hmul₂ k l, hmul₁ (σ₂ k) (τ₂ l)]
  simp only [Equiv.trans_apply]
  ring

/-- Hadamard equivalence preserves `Matrix.IsHadamard`. -/
theorem AreHadamardEquivalent.isHadamard {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {H₁ : Matrix m m ℤ} {H₂ : Matrix n n ℤ}
    (heq : AreHadamardEquivalent H₁ H₂) (hH₁ : H₁.IsHadamard) : H₂.IsHadamard := by
  obtain ⟨σ, τ, r, c, hr, hc, hmul⟩ := heq
  have hentry : ∀ i j, H₂ i j ∈ unitary ℤ := fun i j ↦ by
    have h1 : H₁ (σ i) (τ j) = 1 ∨ H₁ (σ i) (τ j) = -1 :=
      Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH₁.apply_mem _ _)
    rw [hmul i j]
    exact Unitary.mem_iff_eq_one_or_eq_neg_one.mpr
      (sign_mul_sign_mem (sign_mul_sign_mem (hr i) h1) (hc j))
  have hcard : (Fintype.card m : ℤ) = (Fintype.card n : ℤ) := by
    rw [Fintype.card_congr σ]
  refine ⟨hentry, ?_, ?_⟩
  · ext i₁ i₂
    have h1 := congr_fun (congr_fun hH₁.mul_conjTranspose (σ i₁)) (σ i₂)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at h1 ⊢
    have hsum : ∑ j : n, H₂ i₁ j * H₂ i₂ j =
        r i₁ * r i₂ * ∑ k : m, H₁ (σ i₁) k * H₁ (σ i₂) k := by
      have hterm : ∀ j : n, H₂ i₁ j * H₂ i₂ j =
          r i₁ * r i₂ * (H₁ (σ i₁) (τ j) * H₁ (σ i₂) (τ j)) := fun j ↦ by
        have hc2 : c j * c j = 1 := sign_mul_self (hc j)
        rw [hmul i₁ j, hmul i₂ j]
        calc (r i₁ * H₁ (σ i₁) (τ j) * c j) * (r i₂ * H₁ (σ i₂) (τ j) * c j)
            = r i₁ * r i₂ * (H₁ (σ i₁) (τ j) * H₁ (σ i₂) (τ j)) * (c j * c j) := by ring
          _ = r i₁ * r i₂ * (H₁ (σ i₁) (τ j) * H₁ (σ i₂) (τ j)) := by rw [hc2, mul_one]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [τ.sum_comp (fun k ↦ H₁ (σ i₁) k * H₁ (σ i₂) k)]
    rw [hsum, h1, ← hcard]
    by_cases hij : i₁ = i₂
    · subst hij; simp [sign_mul_self (hr i₁)]
    · have hσ : σ i₁ ≠ σ i₂ := σ.injective.ne hij
      simp [hij, hσ]
  · ext j₁ j₂
    have h1 := congr_fun (congr_fun hH₁.conjTranspose_mul (τ j₁)) (τ j₂)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at h1 ⊢
    have hsum : ∑ i : n, H₂ i j₁ * H₂ i j₂ =
        c j₁ * c j₂ * ∑ k : m, H₁ k (τ j₁) * H₁ k (τ j₂) := by
      have hterm : ∀ i : n, H₂ i j₁ * H₂ i j₂ =
          c j₁ * c j₂ * (H₁ (σ i) (τ j₁) * H₁ (σ i) (τ j₂)) := fun i ↦ by
        have hr2 : r i * r i = 1 := sign_mul_self (hr i)
        rw [hmul i j₁, hmul i j₂]
        calc (r i * H₁ (σ i) (τ j₁) * c j₁) * (r i * H₁ (σ i) (τ j₂) * c j₂)
            = c j₁ * c j₂ * (H₁ (σ i) (τ j₁) * H₁ (σ i) (τ j₂)) * (r i * r i) := by ring
          _ = c j₁ * c j₂ * (H₁ (σ i) (τ j₁) * H₁ (σ i) (τ j₂)) := by rw [hr2, mul_one]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [σ.sum_comp (fun k ↦ H₁ k (τ j₁) * H₁ k (τ j₂))]
    rw [hsum, h1, ← hcard]
    by_cases hij : j₁ = j₂
    · subst hij; simp [sign_mul_self (hc j₁)]
    · have hτ : τ j₁ ≠ τ j₂ := τ.injective.ne hij
      simp [hij, hτ]

/-- Four-row-tuple invariant under Hadamard equivalence: for any `4`-tuple `(a, b, c, d)` of rows
of `H₂`, the absolute value of `∑ k, H₂ a k * H₂ b k * H₂ c k * H₂ d k` is achieved on some
`4`-tuple `(a', b', c', d')` of rows of `H₁`. -/
theorem AreHadamardEquivalent.quadSum_natAbs_mem {m n : Type*} [Fintype m] [Fintype n]
    {H₁ : Matrix m m ℤ} {H₂ : Matrix n n ℤ} (heq : AreHadamardEquivalent H₁ H₂)
    (a b c d : n) :
    ∃ a' b' c' d' : m,
      Int.natAbs (∑ k : n, H₂ a k * H₂ b k * H₂ c k * H₂ d k) =
        Int.natAbs (∑ k : m, H₁ a' k * H₁ b' k * H₁ c' k * H₁ d' k) := by
  obtain ⟨σ, τ, r, c_, hr, hc, hmul⟩ := heq
  refine ⟨σ a, σ b, σ c, σ d, ?_⟩
  have hterm : ∀ k : n, H₂ a k * H₂ b k * H₂ c k * H₂ d k =
      (r a * r b * r c * r d) *
        (H₁ (σ a) (τ k) * H₁ (σ b) (τ k) * H₁ (σ c) (τ k) * H₁ (σ d) (τ k)) := fun k ↦ by
    have hc2 : c_ k * c_ k = 1 := sign_mul_self (hc k)
    rw [hmul a k, hmul b k, hmul c k, hmul d k]
    calc (r a * H₁ (σ a) (τ k) * c_ k) * (r b * H₁ (σ b) (τ k) * c_ k) *
          (r c * H₁ (σ c) (τ k) * c_ k) * (r d * H₁ (σ d) (τ k) * c_ k)
        = (r a * r b * r c * r d) *
            (H₁ (σ a) (τ k) * H₁ (σ b) (τ k) * H₁ (σ c) (τ k) * H₁ (σ d) (τ k)) *
            ((c_ k * c_ k) * (c_ k * c_ k)) := by ring
      _ = (r a * r b * r c * r d) *
            (H₁ (σ a) (τ k) * H₁ (σ b) (τ k) * H₁ (σ c) (τ k) * H₁ (σ d) (τ k)) := by
          rw [hc2, mul_one, mul_one]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [τ.sum_comp (fun k ↦ H₁ (σ a) k * H₁ (σ b) k * H₁ (σ c) k * H₁ (σ d) k),
    Int.natAbs_mul, sign_natAbs (sign_mul_sign_mem (sign_mul_sign_mem (sign_mul_sign_mem
      (hr a) (hr b)) (hr c)) (hr d)), one_mul]

/-- An integer matrix `H` is regular Hadamard with row and column sum `s` when `H.IsHadamard`,
every row of `H` sums to `s`, and every column of `H` sums to `s`. -/
def IsRegularHadamardWith {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℤ) (s : ℤ) : Prop :=
  H.IsHadamard ∧ (∀ i, ∑ j, H i j = s) ∧ (∀ j, ∑ i, H i j = s)

/-- Definitional unfolding of `IsRegularHadamardWith`. -/
lemma isRegularHadamardWith_def {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℤ) (s : ℤ) :
    IsRegularHadamardWith H s =
      (H.IsHadamard ∧ (∀ i, ∑ j, H i j = s) ∧ (∀ j, ∑ i, H i j = s)) :=
  rfl

/-- Characterization of `IsRegularHadamardWith`. -/
@[simp, grind =]
lemma isRegularHadamardWith_iff {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℤ} {s : ℤ} :
    IsRegularHadamardWith H s ↔
      H.IsHadamard ∧ (∀ i, ∑ j, H i j = s) ∧ (∀ j, ∑ i, H i j = s) :=
  Iff.rfl

namespace IsRegularHadamardWith

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℤ} {s : ℤ}

/-- A regular Hadamard matrix with sum `s` is Hadamard. -/
lemma isHadamard (h : IsRegularHadamardWith H s) : H.IsHadamard := h.1

/-- Every row of `H` sums to `s`. -/
lemma row_sum_eq (h : IsRegularHadamardWith H s) (i : n) : ∑ j, H i j = s := h.2.1 i

/-- Every column of `H` sums to `s`. -/
lemma col_sum_eq (h : IsRegularHadamardWith H s) (j : n) : ∑ i, H i j = s := h.2.2 j

/-- Negating a regular Hadamard matrix of sum `s` gives a regular Hadamard matrix of sum `-s`. -/
theorem neg (h : IsRegularHadamardWith H s) : IsRegularHadamardWith (-H) (-s) := by
  refine ⟨h.isHadamard.neg, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp [Finset.sum_neg_distrib, h.row_sum_eq i]
  · simp [Finset.sum_neg_distrib, h.col_sum_eq j]

/-- Transposing a regular Hadamard matrix of sum `s` preserves regularity with sum `s`. -/
theorem transpose (h : IsRegularHadamardWith H s) : IsRegularHadamardWith Hᵀ s :=
  ⟨h.isHadamard.transpose, fun i ↦ by simpa using h.col_sum_eq i,
    fun j ↦ by simpa using h.row_sum_eq j⟩

/-- On a nonempty finite index type `n`, a regular Hadamard matrix of row/column sum `s` satisfies
`(Fintype.card n : ℤ) = s ^ 2`. -/
theorem card_eq_sq [Nonempty n] (h : IsRegularHadamardWith H s) :
    (Fintype.card n : ℤ) = s ^ 2 := by
  have hne : (Fintype.card n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hreg : IsRegular (Fintype.card n : ℤ) := isRegularInt_of_ne_zero hne
  have hsq := h.isHadamard.card_eq_star_mul_of_const_row_sum hreg h.row_sum_eq
  simpa [star_trivial, sq] using hsq

end IsRegularHadamardWith

/-- A square integer matrix `H` is a regular Hadamard matrix if it is regular Hadamard with some
constant row and column sum `s : ℤ`. -/
def IsRegularHadamard {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℤ) : Prop :=
  ∃ s : ℤ, IsRegularHadamardWith H s

/-- Definitional unfolding of `IsRegularHadamard`. -/
lemma isRegularHadamard_def {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℤ) :
    IsRegularHadamard H = ∃ s : ℤ, IsRegularHadamardWith H s := rfl

/-- Characterization of `IsRegularHadamard`. -/
@[simp, grind =]
lemma isRegularHadamard_iff {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℤ} :
    IsRegularHadamard H ↔ ∃ s : ℤ, IsRegularHadamardWith H s := Iff.rfl

/-- Every regular Hadamard matrix is Hadamard. -/
lemma IsRegularHadamard.isHadamard {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℤ}
    (h : IsRegularHadamard H) : H.IsHadamard :=
  h.choose_spec.isHadamard

/-- Negation preserves `IsRegularHadamard`. -/
theorem IsRegularHadamard.neg {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℤ}
    (h : IsRegularHadamard H) : IsRegularHadamard (-H) :=
  ⟨-h.choose, h.choose_spec.neg⟩

/-- Transposition preserves `IsRegularHadamard`. -/
theorem IsRegularHadamard.transpose {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℤ}
    (h : IsRegularHadamard H) : IsRegularHadamard Hᵀ :=
  ⟨h.choose, h.choose_spec.transpose⟩

end HadamardEquivalenceAndRegular

section MenonDesignEquivalence

/-- The block family `n → Finset n` induced by a matrix `H : Matrix n n ℤ` by interpreting `-1` as
incidence `1` and all other entries (in particular `1`) as non-incidence `0`. -/
def menonBlocksOfHadamard {n : Type*} [Fintype n] (H : Matrix n n ℤ) : n → Finset n :=
  fun i ↦ Finset.univ.filter fun j ↦ H i j = -1

/-- Definitional unfolding of `menonBlocksOfHadamard`. -/
lemma menonBlocksOfHadamard_def {n : Type*} [Fintype n] (H : Matrix n n ℤ) :
    menonBlocksOfHadamard H = fun i ↦ Finset.univ.filter fun j ↦ H i j = -1 := rfl

/-- Membership in `menonBlocksOfHadamard H i`. -/
@[simp, grind =]
lemma mem_menonBlocksOfHadamard_iff {n : Type*} [Fintype n] {H : Matrix n n ℤ} {i j : n} :
    j ∈ menonBlocksOfHadamard H i ↔ H i j = -1 := by
  simp [menonBlocksOfHadamard_def]

/-- The `{±1}`-matrix on `P × P` associated to a block family `blocks : B → Finset P` and an
equivalence `e : P ≃ B`, placing `-1` on incident pairs `j ∈ blocks (e i)` and `1` elsewhere. -/
noncomputable def hadamardOfBlocks {P B : Type*} (blocks : B → Finset P) (e : P ≃ B) :
    Matrix P P ℤ := by
  classical
  exact Matrix.of fun i j ↦ if j ∈ blocks (e i) then -1 else 1

/-- Definitional unfolding of `hadamardOfBlocks`. -/
lemma hadamardOfBlocks_def {P B : Type*} (blocks : B → Finset P) (e : P ≃ B) :
    hadamardOfBlocks blocks e =
      (by classical exact Matrix.of fun i j ↦ if j ∈ blocks (e i) then -1 else 1) :=
  rfl

/-- Evaluation of `hadamardOfBlocks` at `(i, j)` under any decidability instance for
`j ∈ blocks (e i)`. -/
@[simp, grind =]
lemma hadamardOfBlocks_apply {P B : Type*} (blocks : B → Finset P) (e : P ≃ B) (i j : P)
    [Decidable (j ∈ blocks (e i))] :
    hadamardOfBlocks blocks e i j = if j ∈ blocks (e i) then -1 else 1 := by
  classical
  simp only [hadamardOfBlocks_def, Matrix.of_apply]
  split_ifs <;> rfl

/-- Entry of `hadamardOfBlocks` on an incident pair `(i, j)`. -/
lemma hadamardOfBlocks_apply_of_mem {P B : Type*} {blocks : B → Finset P} {e : P ≃ B} {i j : P}
    (h : j ∈ blocks (e i)) : hadamardOfBlocks blocks e i j = -1 := by
  classical simp [h]

/-- Entry of `hadamardOfBlocks` on a non-incident pair `(i, j)`. -/
lemma hadamardOfBlocks_apply_of_notMem {P B : Type*} {blocks : B → Finset P} {e : P ≃ B}
    {i j : P} (h : j ∉ blocks (e i)) : hadamardOfBlocks blocks e i j = 1 := by
  classical simp [h]

/-- Extracting Menon blocks from `hadamardOfBlocks blocks e` recovers `blocks (e i)`. -/
@[simp, grind =]
lemma menonBlocksOfHadamard_hadamardOfBlocks {P B : Type*} [Fintype P]
    (blocks : B → Finset P) (e : P ≃ B) (i : P) :
    menonBlocksOfHadamard (hadamardOfBlocks blocks e) i = blocks (e i) := by
  classical
  ext j
  simp only [mem_menonBlocksOfHadamard_iff, hadamardOfBlocks_apply]
  split_ifs with h <;> simp [h]

/-- Extracting Menon blocks from `hadamardOfBlocks blocks (Equiv.refl P)` recovers `blocks`. -/
lemma menonBlocksOfHadamard_hadamardOfBlocks_refl {P : Type*} [Fintype P]
    (blocks : P → Finset P) :
    menonBlocksOfHadamard (hadamardOfBlocks blocks (Equiv.refl P)) = blocks := by
  funext i; exact menonBlocksOfHadamard_hadamardOfBlocks blocks (Equiv.refl P) i

/-- Converting a `{±1}`-matrix `H` to Menon blocks and back recovers `H`. -/
lemma hadamardOfBlocks_menonBlocksOfHadamard {n : Type*} [Fintype n] {H : Matrix n n ℤ}
    (hpm : ∀ i j, H i j = 1 ∨ H i j = -1) :
    hadamardOfBlocks (menonBlocksOfHadamard H) (Equiv.refl n) = H := by
  classical
  ext i j
  simp only [hadamardOfBlocks_apply, Equiv.refl_apply, mem_menonBlocksOfHadamard_iff]
  rcases hpm i j with h1 | h1 <;> simp [h1]

/-- Converting a Hadamard matrix `H` to Menon blocks and back recovers `H`. -/
lemma hadamardOfBlocks_menonBlocksOfHadamard_of_isHadamard {n : Type*} [Fintype n]
    [DecidableEq n] {H : Matrix n n ℤ} (hH : H.IsHadamard) :
    hadamardOfBlocks (menonBlocksOfHadamard H) (Equiv.refl n) = H :=
  hadamardOfBlocks_menonBlocksOfHadamard fun i j ↦
    Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j)

/-- A regular Hadamard matrix of order `4 * u ^ 2` (`2 ≤ u`) with constant row/column sum `2 * u`
induces a symmetric `2-(4u^2, 2u^2 - u, u^2 - u)` Menon design via `menonBlocksOfHadamard`. -/
theorem IsRegularHadamardWith.isSymmetricTwoDesign_menonBlocks {n : Type*}
    [Fintype n] [DecidableEq n] {H : Matrix n n ℤ} {u : ℕ} (hu : 2 ≤ u)
    (hcard : Fintype.card n = 4 * u ^ 2)
    (hreg : IsRegularHadamardWith H (2 * u : ℤ)) :
    IsSymmetricTwoDesign (menonBlocksOfHadamard H) (4 * u ^ 2) (2 * u ^ 2 - u) (u ^ 2 - u) := by
  have hpm : ∀ i j, H i j = 1 ∨ H i j = -1 := fun i j ↦
    Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hreg.isHadamard.apply_mem i j)
  have hu2 : u ≤ 2 * u ^ 2 := by nlinarith
  have husq : u ≤ u ^ 2 := by nlinarith
  have hk1 : 1 < 2 * u ^ 2 - u := by
    have : 2 * u ^ 2 ≥ u + 2 := by nlinarith
    omega
  have hkv : 2 * u ^ 2 - u < 4 * u ^ 2 - 1 := by
    have : 2 * u ^ 2 + u ≥ 2 := by nlinarith
    omega
  rw [isSymmetricTwoDesign_iff, isTwoDesign_iff_filter]
  refine ⟨⟨hcard, hk1, hkv, fun i ↦ ?_, fun p₁ p₂ hne ↦ ?_⟩, hcard⟩
  · have hsum_i : ∑ j : n, H i j =
        (Fintype.card n : ℤ) - 2 * ((menonBlocksOfHadamard H i).card : ℤ) := by
      have hterm : ∀ j : n,
          H i j = (1 : ℤ) - 2 * (if j ∈ menonBlocksOfHadamard H i then (1 : ℤ) else 0) := by
        intro j
        simp only [mem_menonBlocksOfHadamard_iff]
        rcases hpm i j with h1 | h1 <;> simp [h1]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_univ_mem]
    rw [hreg.row_sum_eq i, hcard] at hsum_i
    have hcast : ((2 * u ^ 2 - u : ℕ) : ℤ) = 2 * (u : ℤ) ^ 2 - (u : ℤ) := by
      rw [Nat.cast_sub hu2, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    have hZ : ((menonBlocksOfHadamard H i).card : ℤ) = ((2 * u ^ 2 - u : ℕ) : ℤ) := by
      rw [hcast]
      push_cast at hsum_i
      linarith
    exact Int.ofNat.inj hZ
  · have horth : ∑ b : n, H b p₁ * H b p₂ = 0 := by
      have hcol := congr_fun (congr_fun hreg.isHadamard.conjTranspose_mul p₁) p₂
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, hne] using hcol
    have hprod : ∀ b : n, (1 - H b p₁) * (1 - H b p₂) =
        if p₁ ∈ menonBlocksOfHadamard H b ∧ p₂ ∈ menonBlocksOfHadamard H b then (4 : ℤ) else 0 := by
      intro b
      simp only [mem_menonBlocksOfHadamard_iff]
      rcases hpm b p₁ with h1 | h1 <;> rcases hpm b p₂ with h2 | h2 <;> simp [h1, h2]
    have hLHS : ∑ b : n, (1 - H b p₁) * (1 - H b p₂) =
        4 * ((Finset.univ.filter fun b : n ↦
          p₁ ∈ menonBlocksOfHadamard H b ∧ p₂ ∈ menonBlocksOfHadamard H b).card : ℤ) := by
      simp_rw [hprod]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hRHS : ∑ b : n, (1 - H b p₁) * (1 - H b p₂) =
        (Fintype.card n : ℤ) - (∑ b : n, H b p₁) - (∑ b : n, H b p₂) +
          ∑ b : n, H b p₁ * H b p₂ := by
      have hexp : ∀ b : n, (1 - H b p₁) * (1 - H b p₂) =
          1 - H b p₁ - H b p₂ + H b p₁ * H b p₂ := fun b ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [hRHS, hcard, hreg.col_sum_eq p₁, hreg.col_sum_eq p₂, horth] at hLHS
    have hcast : ((u ^ 2 - u : ℕ) : ℤ) = (u : ℤ) ^ 2 - (u : ℤ) := by
      rw [Nat.cast_sub husq, Nat.cast_pow]
    have hZ : ((Finset.univ.filter fun b : n ↦
          p₁ ∈ menonBlocksOfHadamard H b ∧ p₂ ∈ menonBlocksOfHadamard H b).card : ℤ) =
        ((u ^ 2 - u : ℕ) : ℤ) := by
      rw [hcast]
      push_cast at hLHS
      linarith
    exact Int.ofNat.inj hZ

/-- A symmetric `2-(4u^2, 2u^2 - u, u^2 - u)` Menon design (`2 ≤ u`) with a point-block bijection
`e : P ≃ B` produces a regular Hadamard matrix `hadamardOfBlocks blocks e` of sum `2 * u`. -/
theorem IsSymmetricTwoDesign.isRegularHadamardWith_hadamardOfBlocks {P B : Type*}
    [Fintype P] [Fintype B] [DecidableEq P] {blocks : B → Finset P} {u : ℕ} (hu : 2 ≤ u)
    (hD : IsSymmetricTwoDesign blocks (4 * u ^ 2) (2 * u ^ 2 - u) (u ^ 2 - u)) (e : P ≃ B) :
    IsRegularHadamardWith (hadamardOfBlocks blocks e) (2 * u : ℤ) := by
  let H := hadamardOfBlocks blocks e
  have hv : Fintype.card P = 4 * u ^ 2 := hD.isTwoDesign.card_ground
  have hu2 : u ≤ 2 * u ^ 2 := by nlinarith
  have husq : u ≤ u ^ 2 := by nlinarith
  have hcast_k : ((2 * u ^ 2 - u : ℕ) : ℤ) = 2 * (u : ℤ) ^ 2 - (u : ℤ) := by
    rw [Nat.cast_sub hu2, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  have hcast_l : ((u ^ 2 - u : ℕ) : ℤ) = (u : ℤ) ^ 2 - (u : ℤ) := by
    rw [Nat.cast_sub husq, Nat.cast_pow]
  have hentry : ∀ i j : P, H i j ∈ unitary ℤ := fun i j ↦ by
    rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
    by_cases hmem : j ∈ blocks (e i)
    · exact Or.inr (hadamardOfBlocks_apply_of_mem hmem)
    · exact Or.inl (hadamardOfBlocks_apply_of_notMem hmem)
  have hrow : ∀ i : P, ∑ j : P, H i j = 2 * (u : ℤ) := fun i ↦ by
    have hterm : ∀ j : P, H i j = (1 : ℤ) - 2 * (if j ∈ blocks (e i) then (1 : ℤ) else 0) :=
      fun j ↦ by
        simp only [H, hadamardOfBlocks_apply]
        split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, hv, hD.isTwoDesign.card_block (e i), hcast_k]
    push_cast
    ring
  have hcol : ∀ j : P, ∑ i : P, H i j = 2 * (u : ℤ) := fun j ↦ by
    have hterm : ∀ i : P, H i j = (1 : ℤ) - 2 * (if j ∈ blocks (e i) then (1 : ℤ) else 0) :=
      fun i ↦ by
        simp only [H, hadamardOfBlocks_apply]
        split_ifs <;> ring
    have hsum_pencil :
        ∑ i : P, (if j ∈ blocks (e i) then (1 : ℤ) else 0) =
          ((pointPencil blocks j).card : ℤ) := by
      rw [e.sum_comp (fun b : B ↦ if j ∈ blocks b then (1 : ℤ) else 0), Finset.sum_boole]
      exact congrArg Nat.cast (congrArg Finset.card (Finset.ext fun b ↦ by simp))
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    rw [hsum_pencil, hv, hD.isTwoDesign.card_pointPencil_eq j, hD.replication_eq_k, hcast_k]
    push_cast
    ring
  have hmul : H * Hᴴ = (Fintype.card P : ℤ) • (1 : Matrix P P ℤ) := by
    ext i₁ i₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have hterm : ∀ j : P, H i₁ j * H i₂ j =
        1 - 2 * (if j ∈ blocks (e i₁) then (1 : ℤ) else 0) -
          2 * (if j ∈ blocks (e i₂) then (1 : ℤ) else 0) +
          4 * (if j ∈ blocks (e i₁) ∩ blocks (e i₂) then (1 : ℤ) else 0) := fun j ↦ by
      simp only [H, hadamardOfBlocks_apply, Finset.mem_inter]
      by_cases h1 : j ∈ blocks (e i₁) <;> by_cases h2 : j ∈ blocks (e i₂) <;> simp [h1, h2]
    have hsum : ∑ j : P, H i₁ j * H i₂ j =
        (Fintype.card P : ℤ) - 2 * ((blocks (e i₁)).card : ℤ) -
          2 * ((blocks (e i₂)).card : ℤ) + 4 * ((blocks (e i₁) ∩ blocks (e i₂)).card : ℤ) := by
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum, hv, hD.isTwoDesign.card_block (e i₁), hD.isTwoDesign.card_block (e i₂)]
    by_cases heq : i₁ = i₂
    · subst heq
      rw [Finset.inter_self, hD.isTwoDesign.card_block (e i₁), hcast_k]
      simp only [↓reduceIte, mul_one]
      push_cast
      ring
    · have hne : e i₁ ≠ e i₂ := e.injective.ne heq
      rw [hD.blockInter_card_eq hne, hcast_k, hcast_l]
      simp only [heq, ↓reduceIte, mul_zero]
      push_cast
      ring
  have hcard_ne : (Fintype.card P : ℤ) ≠ 0 := by
    rw [hv]; exact Nat.cast_ne_zero.mpr (by nlinarith)
  have hH : H.IsHadamard :=
    Matrix.IsHadamard.of_mul_conjTranspose hentry hmul (isRegularInt_of_ne_zero hcard_ne)
  exact ⟨hH, hrow, hcol⟩

/-- Equivalence between the existence of a regular Hadamard matrix of order `4 * u ^ 2` (`2 ≤ u`)
and the existence of a symmetric `2-(4u^2, 2u^2 - u, u^2 - u)` Menon design on the same carrier
`n`. -/
theorem exists_isRegularHadamard_iff_exists_menonDesign {n : Type*} [Fintype n] [DecidableEq n]
    {u : ℕ} (hu : 2 ≤ u) (hcard : Fintype.card n = 4 * u ^ 2) :
    (∃ H : Matrix n n ℤ, IsRegularHadamard H) ↔
      ∃ blocks : n → Finset n,
        IsSymmetricTwoDesign blocks (4 * u ^ 2) (2 * u ^ 2 - u) (u ^ 2 - u) := by
  constructor
  · rintro ⟨H, s, hreg⟩
    have : Nonempty n := Fintype.card_pos_iff.mp (by rw [hcard]; nlinarith)
    have hsq := hreg.card_eq_sq
    rw [hcard] at hsq
    have hsq' : (s : ℤ) ^ 2 = (2 * (u : ℤ)) ^ 2 := by
      push_cast at hsq
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with rfl | rfl
    · exact ⟨menonBlocksOfHadamard H, hreg.isSymmetricTwoDesign_menonBlocks hu hcard⟩
    · have hreg' : IsRegularHadamardWith (-H) (2 * (u : ℤ)) := by
        simpa using hreg.neg
      exact ⟨menonBlocksOfHadamard (-H), hreg'.isSymmetricTwoDesign_menonBlocks hu hcard⟩
  · rintro ⟨blocks, hD⟩
    exact ⟨hadamardOfBlocks blocks (Equiv.refl n), 2 * (u : ℤ),
      hD.isRegularHadamardWith_hadamardOfBlocks hu (Equiv.refl n)⟩

end MenonDesignEquivalence

end Papers.arxiv_2108_02529

end
