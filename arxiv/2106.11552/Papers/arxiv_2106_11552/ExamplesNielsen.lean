module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Darbinyan, Rostislav Grigorchuk, Asif
   Shaikh, "Finitely generated subgroups of free groups as formal languages and their cogrowth",
   arXiv:2106.11552 (v2), https://arxiv.org/abs/2106.11552, DOI:
   https://doi.org/10.46298/jgcc.2021.13.2.7617. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11552.AutomataTransferCerts
public import Papers.arxiv_2106_11552.ExamplesAutomata
public import Papers.arxiv_2106_11552.NielsenCogrowth
public import Papers.arxiv_2106_11552.NielsenSystems

import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Section 7.2 Concrete Cogrowth Computations via Nielsen Bases

Complete formalization of Section 7.2 of Darbinyan, Grigorchuk, and Shaikh,
*Finitely generated subgroups of free groups as formal languages and their cogrowth*
(`arXiv:2106.11552v2`):

- **Example 1(a) (§7.2, L1029–1106)**:
  Nielsen basis `ex1aNielsenBasis` of `ex1aSubgroup ≤ F₃`, free-group basis instance via
  `freeGroupBasisOfNielsen`, exact `5 × 5` block decomposition `B₁, B₂, B₃, B₄` and `Z₁, Z₂` of
  `BY = Z`, and `ex1a_nielsen_cogrowth` (deriving the rational cogrowth series
  `H(z) = (1 + z)(1 - 4z + 5z²) / ((1 - 5z)(1 - 2z + 5z²))` from `ex1aNielsenBasis` and pairing
  it with `α_H = 5` from `ExamplesAutomata`).
- **Example 1(b) (§7.2, L1107–1146)**:
  Nielsen basis `ex1bNielsenBasis` of `ex1bSubgroup ≤ F₂`, exact `8 × 8` polynomial matrix `B` and
  vector `Z`, and `ex1b_nielsen_cogrowth` (deriving the rational cogrowth series `H(z)` from
  `ex1bNielsenBasis` and pairing it with `α_H = 3` from `ExamplesAutomata`).
- **Example 2(a) (§7.2, L1150–1176)**:
  Nielsen basis `ex2aNielsenBasis` of `ex2aSubgroup ≤ F₃`, exact `4 × 4` polynomial matrix `B` and
  vector `Z`, and `ex2a_nielsen_cogrowth` (deriving `H(z) = 1 + 4z³ / (1 - 3z)` from
  `ex2aNielsenBasis` and pairing it with `α_H = 3` from `ExamplesAutomata`).
- **Example 2(b) (§7.2, L1177–1212)**:
  Nielsen basis `ex2bNielsenBasis` of `ex2bSubgroup ≤ F₂`, exact `6 × 6` polynomial matrix `B` and
  vector `Z`, and `ex2b_nielsen_cogrowth` (deriving the degree-`9` rational cogrowth series `H(z)`
  from `ex2bNielsenBasis` and pairing it with `1.88233 < α_H < 1.88234` from `ExamplesAutomata`).

All results are proved under standard Lean axioms (`0` `native_decide`).
-/

public section

namespace Papers.arxiv_2106_11552

open scoped Matrix

private def row4 {α : Type*} (x₀ x₁ x₂ x₃ : α) : Fin 4 → α
  | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃

private def row5 {α : Type*} (x₀ x₁ x₂ x₃ x₄ : α) : Fin 5 → α
  | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃ | 4 => x₄

private def row6 {α : Type*} (x₀ x₁ x₂ x₃ x₄ x₅ : α) : Fin 6 → α
  | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃ | 4 => x₄ | 5 => x₅

private def row8 {α : Type*} (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : α) : Fin 8 → α
  | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃ | 4 => x₄ | 5 => x₅ | 6 => x₆ | 7 => x₇

private def row10 {α : Type*} (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ : α) : Fin 10 → α
  | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃ | 4 => x₄
  | 5 => x₅ | 6 => x₆ | 7 => x₇ | 8 => x₈ | 9 => x₉

/-! ### 1. Example 1(a): Nielsen Basis $\{a^2, b, c, aba^{-1}, aca^{-1}\}$ (§7.2, L1029) -/

section NielsenExample1a

/-- Ordered Nielsen basis `(a², b, c, aba⁻¹, aca⁻¹)` of `ex1aSubgroup ≤ F₃` (§7.2, L1029). -/
def ex1aNielsenBasis : Fin 5 → FreeGroup (Fin 3)
  | 0 => FreeGroup.of 0 ^ 2
  | 1 => FreeGroup.of 1
  | 2 => FreeGroup.of 2
  | 3 => FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹
  | 4 => FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 0)⁻¹

/-- `ex1aNielsenBasis` is a Nielsen generating system of `ex1aSubgroup`. -/
theorem ex1aNielsenBasis_isNielsen :
    IsNielsenSystem (Set.range ex1aNielsenBasis) ∧
      Function.Injective ex1aNielsenBasis ∧
      (∀ i j : Fin 5, ex1aNielsenBasis i ≠ (ex1aNielsenBasis j)⁻¹) ∧
      Subgroup.closure (Set.range ex1aNielsenBasis) = ex1aSubgroup := by
  refine ⟨isNielsenSystem_range_of_decide ex1aNielsenBasis (by decide) (by decide) (by decide),
    by decide, by decide, ?_⟩
  rw [ex1aSubgroup_def]
  congr 1
  ext g
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [ex1aNielsenBasis]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩

/-- `ex1aNielsenBasis` forms a free-group basis of `ex1aSubgroup`. -/
noncomputable def ex1aFreeGroupBasis : FreeGroupBasis (Fin 5) ex1aSubgroup :=
  ex1aNielsenBasis_isNielsen.2.2.2 ▸
    freeGroupBasisOfNielsen ex1aNielsenBasis_isNielsen.1 ex1aNielsenBasis
      Set.mem_range_self ex1aNielsenBasis_isNielsen.2.1 ex1aNielsenBasis_isNielsen.2.2.1

/-- Block `B₁` (`5 × 5`) of Example 1(a) (§7.2, L1040–1046). -/
noncomputable def ex1aB1 : Matrix (Fin 5) (Fin 5) (Polynomial ℤ) :=
  let z : Polynomial ℤ := Polynomial.X
  Matrix.of <| row5
    (row5 (1 - z ^ 2) 0 (-z ^ 2) (-z ^ 2) (-z ^ 2))
    (row5 0 (1 - z ^ 2) (-z ^ 2) (-z ^ 2) (-z ^ 2))
    (row5 (-z) (-z) (1 - z) 0 (-z))
    (row5 (-z) (-z) 0 (1 - z) (-z))
    (row5 (-z) (-z) (-z) (-z) (1 - z))

/-- Block `B₂` (`5 × 5`) of Example 1(a) (§7.2, L1048–1054). -/
noncomputable def ex1aB2 : Matrix (Fin 5) (Fin 5) (Polynomial ℤ) :=
  let z : Polynomial ℤ := Polynomial.X
  Matrix.of <| row5
    (row5 (-z ^ 2) (-1) (-1) (-1) (-1))
    (row5 (-z ^ 2) (-z ^ 2) (-z ^ 2) (-z ^ 2) (-z ^ 2))
    (row5 (-z) (-z) (-z) (-z) (-z))
    (row5 (-z) (-z) (-z) (-z) (-z))
    (row5 0 (-z) (-z) (-z) (-z))

/-- Block `B₃` (`5 × 5`) of Example 1(a) (§7.2, L1057–1063). -/
noncomputable def ex1aB3 : Matrix (Fin 5) (Fin 5) (Polynomial ℤ) :=
  let z : Polynomial ℤ := Polynomial.X
  Matrix.of <| row5
    (row5 (-z) (-z) (-z) (-z) 0)
    (row5 (-z ^ 3) (-z) (-z ^ 3) (-z ^ 3) (-z ^ 3))
    (row5 (-z ^ 3) (-z) (-z ^ 3) (-z ^ 3) (-z ^ 3))
    (row5 (-z ^ 3) (-z) (-z ^ 3) (-z ^ 3) (-z ^ 3))
    (row5 (-z ^ 3) (-z) (-z ^ 3) (-z ^ 3) (-z ^ 3))

/-- Block `B₄` (`5 × 5`) of Example 1(a) (§7.2, L1065–1071). -/
noncomputable def ex1aB4 : Matrix (Fin 5) (Fin 5) (Polynomial ℤ) :=
  let z : Polynomial ℤ := Polynomial.X
  Matrix.of <| row5
    (row5 (1 - z) (-z) (-z) (-z) (-z))
    (row5 (-z ^ 3) (1 - z) 0 (-z) (-z))
    (row5 (-z ^ 3) 0 (1 - z) (-z) (-z))
    (row5 (-z ^ 3) (-z) (-z) (1 - z) 0)
    (row5 (-z ^ 3) (-z) (-z) 0 (1 - z))

/-- Full `10 × 10` block matrix `[[B₁, B₂], [B₃, B₄]]` of Example 1(a) (§7.2, L1030–1072). -/
noncomputable def ex1aNielsenMatrix : Matrix (Fin 10) (Fin 10) (Polynomial ℤ) :=
  let f : Fin 10 → Fin 5 ⊕ Fin 5
    | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inl 2 | 3 => Sum.inl 3 | 4 => Sum.inl 4
    | 5 => Sum.inr 0 | 6 => Sum.inr 1 | 7 => Sum.inr 2 | 8 => Sum.inr 3 | 9 => Sum.inr 4
  (Matrix.fromBlocks ex1aB1 ex1aB2 ex1aB3 ex1aB4).submatrix f f

/-- Right-hand side vectors `Z₁, Z₂` assembled on `Fin 10` (§7.2, L1089–1105). -/
noncomputable def ex1aNielsenRHS : Fin 10 → Polynomial ℤ :=
  let z : Polynomial ℤ := Polynomial.X
  row10 (z ^ 2) (z ^ 2) z z z z (z ^ 3) (z ^ 3) (z ^ 3) (z ^ 3)

private def ex1aExpTab : Fin 10 → Fin 10 → ℕ :=
  row10
    (row10 2 2 2 2 2 2 0 0 0 0)
    (row10 2 2 2 2 2 2 2 2 2 2)
    (row10 1 1 1 1 1 1 1 1 1 1)
    (row10 1 1 1 1 1 1 1 1 1 1)
    (row10 1 1 1 1 1 1 1 1 1 1)
    (row10 1 1 1 1 1 1 1 1 1 1)
    (row10 3 1 3 3 3 3 1 1 1 1)
    (row10 3 1 3 3 3 3 1 1 1 1)
    (row10 3 1 3 3 3 3 1 1 1 1)
    (row10 3 1 3 3 3 3 1 1 1 1)

private def ex1aRhsTab : Fin 10 → ℕ :=
  row10 2 2 1 1 1 1 3 3 3 3

/-- Exact match between `nielsenMatrixIntPoly ex1aNielsenBasis` / `nielsenRHSIntPoly` and the
printed block system `[[B₁, B₂], [B₃, B₄]]` and `[Z₁, Z₂]` (§7.2, L1030–1105). -/
theorem ex1a_nielsen_system_eq :
    Matrix.reindex (signedIndexEquiv 5) (signedIndexEquiv 5)
        (nielsenMatrixIntPoly ex1aNielsenBasis) = ex1aNielsenMatrix ∧
      (fun k : Fin 10 ↦ nielsenRHSIntPoly ex1aNielsenBasis ((signedIndexEquiv 5).symm k)) =
        ex1aNielsenRHS := by
  refine ⟨Matrix.ext fun a b ↦ ?_, funext fun a ↦ ?_⟩
  · rw [reindex_nielsenMatrixIntPoly_apply ex1aNielsenBasis ex1aExpTab (by decide) a b,
      isInvIndex_apply]
    fin_cases a <;> fin_cases b <;>
      { dsimp [ex1aNielsenMatrix, Matrix.fromBlocks, ex1aB1, ex1aB2, ex1aB3, ex1aB4,
          ex1aExpTab, row5, row10, Nat.beq, cond]
        repeat rw [pow_zero]
        repeat rw [pow_one]
        repeat rw [sub_zero]
        repeat rw [zero_sub] }
  · rw [reindex_nielsenRHSIntPoly_apply ex1aNielsenBasis ex1aRhsTab (by decide) a]
    fin_cases a <;>
      { dsimp [ex1aNielsenRHS, ex1aRhsTab, row10]
        repeat rw [pow_one] }

private def ex1aNielsenCert : Fin 10 → List ℤ
  | 0 => [0, 0, 1, 5]
  | 1 => [0, 0, 1, -3]
  | 2 | 3 | 4 | 5 => [0, 1, -4, 5]
  | 6 | 7 | 8 | 9 => [0, 0, 0, 2]

/-- Derives the rational cogrowth series of `ex1aSubgroup` from `ex1aNielsenBasis` and pairs it
with the growth rate `ex1a_growthRate` from `ExamplesAutomata` (§7.2, L1106). -/
theorem ex1a_nielsen_cogrowth :
    (((1 - 5 * Polynomial.X) * (1 - 2 * Polynomial.X + 5 * Polynomial.X ^ 2) : Polynomial ℚ) :
        PowerSeries ℚ) * ratCogrowthSeries ex1aSubgroup =
      (((1 + Polynomial.X) * (1 - 4 * Polynomial.X + 5 * Polynomial.X ^ 2) : Polynomial ℚ) :
        PowerSeries ℚ) ∧
      growthRate ex1aSubgroup = 5 := by
  obtain ⟨hS, hinj, hninv, hgen⟩ := ex1aNielsenBasis_isNielsen
  have hcert := nielsen_rational_of_cert hS hinj hninv hgen 7 ex1aNielsenCert
    [1, -7, 15, -25] [1, -3, 1, 5] (by decide) (by decide) (by decide) (by decide) (by decide)
  have hQ : listToPoly ℚ [1, -7, 15, -25] =
      (1 - 5 * Polynomial.X) * (1 - 2 * Polynomial.X + 5 * Polynomial.X ^ 2) := by
    repeat rw [listToPoly_cons_eq]
    rw [listToPoly_nil]; push_cast; ring
  have hP : listToPoly ℚ [1, -3, 1, 5] =
      (1 + Polynomial.X) * (1 - 4 * Polynomial.X + 5 * Polynomial.X ^ 2) := by
    repeat rw [listToPoly_cons_eq]
    rw [listToPoly_nil]; push_cast; ring
  rw [hQ, hP] at hcert
  exact ⟨hcert, ex1a_growthRate⟩

end NielsenExample1a

/-! ### 3. Example 1(b): Nielsen Basis $\{a^3, ab, ab^{-1}, a^{-1}ba\}$ (§7.2, L1107) -/

section NielsenExample1b

/-- Ordered Nielsen basis `(a³, ab, ab⁻¹, a⁻¹ba)` of `ex1bSubgroup ≤ F₂` (§7.2, L1107). -/
def ex1bNielsenBasis : Fin 4 → FreeGroup (Fin 2)
  | 0 => FreeGroup.of 0 ^ 3
  | 1 => FreeGroup.of 0 * FreeGroup.of 1
  | 2 => FreeGroup.of 0 * (FreeGroup.of 1)⁻¹
  | 3 => (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0

/-- `ex1bNielsenBasis` is a Nielsen generating system of `ex1bSubgroup`. -/
theorem ex1bNielsenBasis_isNielsen :
    IsNielsenSystem (Set.range ex1bNielsenBasis) ∧
      Function.Injective ex1bNielsenBasis ∧
      (∀ i j : Fin 4, ex1bNielsenBasis i ≠ (ex1bNielsenBasis j)⁻¹) ∧
      Subgroup.closure (Set.range ex1bNielsenBasis) = ex1bSubgroup := by
  refine ⟨isNielsenSystem_range_of_decide ex1bNielsenBasis (by decide) (by decide) (by decide),
    by decide, by decide, ?_⟩
  rw [ex1bSubgroup_def]
  congr 1
  ext g
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [ex1bNielsenBasis]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

/-- `ex1bNielsenBasis` forms a free-group basis of `ex1bSubgroup`. -/
noncomputable def ex1bFreeGroupBasis : FreeGroupBasis (Fin 4) ex1bSubgroup :=
  ex1bNielsenBasis_isNielsen.2.2.2 ▸
    freeGroupBasisOfNielsen ex1bNielsenBasis_isNielsen.1 ex1bNielsenBasis
      Set.mem_range_self ex1bNielsenBasis_isNielsen.2.1 ex1bNielsenBasis_isNielsen.2.2.1

/-- Verbatim `8 × 8` matrix `B(z)` of Example 1(b) (§7.2, L1110–1121). -/
noncomputable def ex1bNielsenMatrix : Matrix (Fin 8) (Fin 8) (Polynomial ℤ) :=
  let z : Polynomial ℤ := Polynomial.X
  Matrix.of <| row8
    (row8 (1 - z ^ 3) 0 (-z ^ 3) (-z) (-z ^ 3) (-z) (-z ^ 3) (-z ^ 3))
    (row8 0 (1 - z ^ 3) (-z ^ 3) (-z ^ 3) (-z ^ 3) (-z ^ 3) (-z) (-z))
    (row8 (-z ^ 2) (-1) (1 - z ^ 2) 0 (-z ^ 2) (-1) (-z ^ 2) (-z ^ 2))
    (row8 (-z ^ 2) (-z ^ 2) 0 (1 - z ^ 2) (-z ^ 2) (-z ^ 2) (-z ^ 2) (-z ^ 2))
    (row8 (-z ^ 2) (-1) (-z ^ 2) (-1) (1 - z ^ 2) 0 (-z ^ 2) (-z ^ 2))
    (row8 (-z ^ 2) (-z ^ 2) (-z ^ 2) (-z ^ 2) 0 (1 - z ^ 2) (-z ^ 2) (-z ^ 2))
    (row8 (-z) (-z ^ 3) (-z ^ 3) (-z ^ 3) (-z ^ 3) (-z ^ 3) (1 - z) 0)
    (row8 (-z) (-z ^ 3) (-z ^ 3) (-z ^ 3) (-z ^ 3) (-z ^ 3) 0 (1 - z))

/-- Verbatim right-hand side vector `Z(z)` of Example 1(b) (§7.2, L1133–1144). -/
noncomputable def ex1bNielsenRHS : Fin 8 → Polynomial ℤ :=
  let z : Polynomial ℤ := Polynomial.X
  row8 (z ^ 3) (z ^ 3) (z ^ 2) (z ^ 2) (z ^ 2) (z ^ 2) (z ^ 3) (z ^ 3)

private def ex1bExpTab : Fin 8 → Fin 8 → ℕ :=
  row8
    (row8 3 3 3 1 3 1 3 3)
    (row8 3 3 3 3 3 3 1 1)
    (row8 2 0 2 2 2 0 2 2)
    (row8 2 2 2 2 2 2 2 2)
    (row8 2 0 2 0 2 2 2 2)
    (row8 2 2 2 2 2 2 2 2)
    (row8 1 3 3 3 3 3 1 1)
    (row8 1 3 3 3 3 3 1 1)

private def ex1bRhsTab : Fin 8 → ℕ :=
  row8 3 3 2 2 2 2 3 3

/-- Exact match between `nielsenMatrixIntPoly ex1bNielsenBasis` / `nielsenRHSIntPoly` and the
printed `8 × 8` matrix `B` and vector `Z` (§7.2, L1110–1144). -/
theorem ex1b_nielsen_system_eq :
    Matrix.reindex (signedIndexEquiv 4) (signedIndexEquiv 4)
        (nielsenMatrixIntPoly ex1bNielsenBasis) = ex1bNielsenMatrix ∧
      (fun k : Fin 8 ↦ nielsenRHSIntPoly ex1bNielsenBasis ((signedIndexEquiv 4).symm k)) =
        ex1bNielsenRHS := by
  refine ⟨Matrix.ext fun a b ↦ ?_, funext fun a ↦ ?_⟩
  · rw [reindex_nielsenMatrixIntPoly_apply ex1bNielsenBasis ex1bExpTab (by decide) a b,
      isInvIndex_apply]
    fin_cases a <;> fin_cases b <;>
      { dsimp [ex1bNielsenMatrix, ex1bExpTab, row8, Nat.beq, cond]
        repeat rw [pow_zero]
        repeat rw [pow_one]
        repeat rw [sub_zero]
        repeat rw [zero_sub] }
  · rw [reindex_nielsenRHSIntPoly_apply ex1bNielsenBasis ex1bRhsTab (by decide) a]
    fin_cases a <;> { dsimp [ex1bNielsenRHS, ex1bRhsTab, row8] }

private def ex1bNielsenCert : Fin 8 → List ℤ
  | 0 => [0, 0, 0, 3, -3, 3]
  | 1 => [0, 0, 0, 1, 1, 9]
  | 2 | 4 => [0, 0, 2, -1, 3, 9]
  | 3 | 5 => [0, 0, 1, -1, 1]
  | 6 | 7 => [0, 0, 0, 1, 3, 3]

/-- Derives the rational cogrowth series of `ex1bSubgroup` from `ex1bNielsenBasis` and pairs it
with the growth rate `ex1b_growthRate` from `ExamplesAutomata` (§7.2, L1146). -/
theorem ex1b_nielsen_cogrowth :
    (((1 - 3 * Polynomial.X) * (1 - Polynomial.X + 3 * Polynomial.X ^ 2) *
        (1 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2) : Polynomial ℚ) :
        PowerSeries ℚ) * ratCogrowthSeries ex1bSubgroup =
      (((1 + Polynomial.X) *
        (1 - 2 * Polynomial.X + 5 * Polynomial.X ^ 2 - 6 * Polynomial.X ^ 3 +
          9 * Polynomial.X ^ 4) : Polynomial ℚ) :
        PowerSeries ℚ) ∧
      growthRate ex1bSubgroup = 3 := by
  obtain ⟨hS, hinj, hninv, hgen⟩ := ex1bNielsenBasis_isNielsen
  have hcert := nielsen_rational_of_cert hS hinj hninv hgen 9 ex1bNielsenCert
    [1, -1, -3, -3, -9, -27] [1, -1, 3, -1, 3, 9]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hQ : listToPoly ℚ [1, -1, -3, -3, -9, -27] =
      (1 - 3 * Polynomial.X) * (1 - Polynomial.X + 3 * Polynomial.X ^ 2) *
        (1 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2) := by
    repeat rw [listToPoly_cons_eq]
    rw [listToPoly_nil]; push_cast; ring
  have hP : listToPoly ℚ [1, -1, 3, -1, 3, 9] =
      (1 + Polynomial.X) *
        (1 - 2 * Polynomial.X + 5 * Polynomial.X ^ 2 - 6 * Polynomial.X ^ 3 +
          9 * Polynomial.X ^ 4) := by
    repeat rw [listToPoly_cons_eq]
    rw [listToPoly_nil]; push_cast; ring
  rw [hQ, hP] at hcert
  exact ⟨hcert, ex1b_growthRate⟩

end NielsenExample1b

/-! ### 4. Example 2(a): Nielsen Basis $\{aba^{-1}, aca^{-1}\} \subseteq F_3$ (§7.2, L1150) -/

section NielsenExample2a

/-- Ordered Nielsen basis `(aba⁻¹, aca⁻¹)` of `ex2aSubgroup ≤ F₃` (§7.2, L1150). -/
def ex2aNielsenBasis : Fin 2 → FreeGroup (Fin 3)
  | 0 => FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹
  | 1 => FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 0)⁻¹

/-- `ex2aNielsenBasis` is a Nielsen generating system of `ex2aSubgroup`. -/
theorem ex2aNielsenBasis_isNielsen :
    IsNielsenSystem (Set.range ex2aNielsenBasis) ∧
      Function.Injective ex2aNielsenBasis ∧
      (∀ i j : Fin 2, ex2aNielsenBasis i ≠ (ex2aNielsenBasis j)⁻¹) ∧
      Subgroup.closure (Set.range ex2aNielsenBasis) = ex2aSubgroup := by
  refine ⟨isNielsenSystem_range_of_decide ex2aNielsenBasis (by decide) (by decide) (by decide),
    by decide, by decide, ?_⟩
  rw [ex2aSubgroup_def]
  congr 1
  ext g
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [ex2aNielsenBasis]
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- `ex2aNielsenBasis` forms a free-group basis of `ex2aSubgroup`. -/
noncomputable def ex2aFreeGroupBasis : FreeGroupBasis (Fin 2) ex2aSubgroup :=
  ex2aNielsenBasis_isNielsen.2.2.2 ▸
    freeGroupBasisOfNielsen ex2aNielsenBasis_isNielsen.1 ex2aNielsenBasis
      Set.mem_range_self ex2aNielsenBasis_isNielsen.2.1 ex2aNielsenBasis_isNielsen.2.2.1

/-- Verbatim `4 × 4` matrix `B(z)` of Example 2(a) (§7.2, L1152–1158). -/
noncomputable def ex2aNielsenMatrix : Matrix (Fin 4) (Fin 4) (Polynomial ℤ) :=
  let z : Polynomial ℤ := Polynomial.X
  Matrix.of <| row4
    (row4 (1 - z) 0 (-z) (-z))
    (row4 0 (1 - z) (-z) (-z))
    (row4 (-z) (-z) (1 - z) 0)
    (row4 (-z) (-z) 0 (1 - z))

/-- Verbatim right-hand side vector `Z(z)` of Example 2(a) (§7.2, L1167–1173). -/
noncomputable def ex2aNielsenRHS : Fin 4 → Polynomial ℤ :=
  fun _ ↦ Polynomial.X ^ 3

private def ex2aExpTab : Fin 4 → Fin 4 → ℕ :=
  fun _ _ ↦ 1

/-- Exact match between `nielsenMatrixIntPoly ex2aNielsenBasis` / `nielsenRHSIntPoly` and the
printed `4 × 4` matrix `B` and vector `Z` (§7.2, L1152–1173). -/
theorem ex2a_nielsen_system_eq :
    Matrix.reindex (signedIndexEquiv 2) (signedIndexEquiv 2)
        (nielsenMatrixIntPoly ex2aNielsenBasis) = ex2aNielsenMatrix ∧
      (fun k : Fin 4 ↦ nielsenRHSIntPoly ex2aNielsenBasis ((signedIndexEquiv 2).symm k)) =
        ex2aNielsenRHS := by
  refine ⟨Matrix.ext fun a b ↦ ?_, funext fun a ↦ ?_⟩
  · rw [reindex_nielsenMatrixIntPoly_apply ex2aNielsenBasis ex2aExpTab (by decide) a b,
      isInvIndex_apply]
    fin_cases a <;> fin_cases b <;>
      { dsimp [ex2aNielsenMatrix, ex2aExpTab, row4, Nat.beq, cond]
        repeat rw [pow_one]
        repeat rw [sub_zero]
        repeat rw [zero_sub] }
  · rw [reindex_nielsenRHSIntPoly_apply ex2aNielsenBasis (fun _ ↦ 3) (by decide) a]
    rfl

private def ex2aNielsenCert : Fin 4 → List ℤ :=
  fun _ ↦ [0, 0, 0, 1]

/-- Derives the rational cogrowth series `H(z) = 1 + 4z³ / (1 - 3z)` of `ex2aSubgroup` from
`ex2aNielsenBasis` and pairs it with the growth rate `ex2a_growthRate` from `ExamplesAutomata`
(§7.2, L1176). -/
theorem ex2a_nielsen_cogrowth :
    ((1 - 3 * Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) * ratCogrowthSeries ex2aSubgroup =
        ((1 - 3 * Polynomial.X + 4 * Polynomial.X ^ 3 : Polynomial ℚ) : PowerSeries ℚ) ∧
      growthRate ex2aSubgroup = 3 := by
  obtain ⟨hS, hinj, hninv, hgen⟩ := ex2aNielsenBasis_isNielsen
  have hcert := nielsen_rational_of_cert hS hinj hninv hgen 7 ex2aNielsenCert
    [1, -3] [1, -3, 0, 4] (by decide) (by decide) (by decide) (by decide) (by decide)
  have hQ : listToPoly ℚ [1, -3] = 1 - 3 * Polynomial.X := by
    repeat rw [listToPoly_cons_eq]
    rw [listToPoly_nil]; push_cast; ring
  have hP : listToPoly ℚ [1, -3, 0, 4] = 1 - 3 * Polynomial.X + 4 * Polynomial.X ^ 3 := by
    repeat rw [listToPoly_cons_eq]
    rw [listToPoly_nil]; push_cast; ring
  rw [hQ, hP] at hcert
  exact ⟨hcert, ex2a_growthRate⟩

end NielsenExample2a

/-! ### 5. Example 2(b): Nielsen Basis $\{b^2, bab^{-1}a^{-1}, a^3\} \subseteq F_2$ (§7.2, L1177) -/

section NielsenExample2b

/-- Ordered Nielsen basis `(b², bab⁻¹a⁻¹, a³)` of `ex2bSubgroup ≤ F₂` (§7.2, L1177). -/
def ex2bNielsenBasis : Fin 3 → FreeGroup (Fin 2)
  | 0 => FreeGroup.of 1 ^ 2
  | 1 => FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹
  | 2 => FreeGroup.of 0 ^ 3

/-- `ex2bNielsenBasis` is a Nielsen generating system of `ex2bSubgroup`. -/
theorem ex2bNielsenBasis_isNielsen :
    IsNielsenSystem (Set.range ex2bNielsenBasis) ∧
      Function.Injective ex2bNielsenBasis ∧
      (∀ i j : Fin 3, ex2bNielsenBasis i ≠ (ex2bNielsenBasis j)⁻¹) ∧
      Subgroup.closure (Set.range ex2bNielsenBasis) = ex2bSubgroup := by
  refine ⟨isNielsenSystem_range_of_decide ex2bNielsenBasis (by decide) (by decide) (by decide),
    by decide, by decide, ?_⟩
  rw [ex2bSubgroup_def]
  congr 1
  ext g
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [ex2bNielsenBasis]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- `ex2bNielsenBasis` forms a free-group basis of `ex2bSubgroup`. -/
noncomputable def ex2bFreeGroupBasis : FreeGroupBasis (Fin 3) ex2bSubgroup :=
  ex2bNielsenBasis_isNielsen.2.2.2 ▸
    freeGroupBasisOfNielsen ex2bNielsenBasis_isNielsen.1 ex2bNielsenBasis
      Set.mem_range_self ex2bNielsenBasis_isNielsen.2.1 ex2bNielsenBasis_isNielsen.2.2.1

/-- Verbatim `6 × 6` matrix `B(z)` of Example 2(b) (§7.2, L1179–1187). -/
noncomputable def ex2bNielsenMatrix : Matrix (Fin 6) (Fin 6) (Polynomial ℤ) :=
  let z : Polynomial ℤ := Polynomial.X
  Matrix.of <| row6
    (row6 (1 - z ^ 2) 0 (-z ^ 2) (-1) (-z ^ 2) (-z ^ 2))
    (row6 0 (1 - z ^ 2) (-z ^ 2) (-z ^ 2) (-z ^ 2) (-z ^ 2))
    (row6 (-z ^ 4) (-z ^ 2) (1 - z ^ 4) 0 (-z ^ 4) (-z ^ 4))
    (row6 (-z ^ 4) (-z ^ 4) 0 (1 - z ^ 4) (-z ^ 4) (-z ^ 2))
    (row6 (-z ^ 3) (-z ^ 3) (-z) (-z ^ 3) (1 - z ^ 3) 0)
    (row6 (-z ^ 3) (-z ^ 3) (-z ^ 3) (-z ^ 3) 0 (1 - z ^ 3))

/-- Verbatim right-hand side vector `Z(z)` of Example 2(b) (§7.2, L1197–1205). -/
noncomputable def ex2bNielsenRHS : Fin 6 → Polynomial ℤ :=
  let z : Polynomial ℤ := Polynomial.X
  row6 (z ^ 2) (z ^ 2) (z ^ 4) (z ^ 4) (z ^ 3) (z ^ 3)

private def ex2bExpTab : Fin 6 → Fin 6 → ℕ :=
  row6
    (row6 2 2 2 0 2 2)
    (row6 2 2 2 2 2 2)
    (row6 4 2 4 4 4 4)
    (row6 4 4 4 4 4 2)
    (row6 3 3 1 3 3 3)
    (row6 3 3 3 3 3 3)

private def ex2bRhsTab : Fin 6 → ℕ :=
  row6 2 2 4 4 3 3

/-- Exact match between `nielsenMatrixIntPoly ex2bNielsenBasis` / `nielsenRHSIntPoly` and the
printed `6 × 6` matrix `B` and vector `Z` (§7.2, L1179–1205). -/
theorem ex2b_nielsen_system_eq :
    Matrix.reindex (signedIndexEquiv 3) (signedIndexEquiv 3)
        (nielsenMatrixIntPoly ex2bNielsenBasis) = ex2bNielsenMatrix ∧
      (fun k : Fin 6 ↦ nielsenRHSIntPoly ex2bNielsenBasis ((signedIndexEquiv 3).symm k)) =
        ex2bNielsenRHS := by
  refine ⟨Matrix.ext fun a b ↦ ?_, funext fun a ↦ ?_⟩
  · rw [reindex_nielsenMatrixIntPoly_apply ex2bNielsenBasis ex2bExpTab (by decide) a b,
      isInvIndex_apply]
    fin_cases a <;> fin_cases b <;>
      { dsimp [ex2bNielsenMatrix, ex2bExpTab, row6, Nat.beq, cond]
        repeat rw [pow_zero]
        repeat rw [pow_one]
        repeat rw [sub_zero]
        repeat rw [zero_sub] }
  · rw [reindex_nielsenRHSIntPoly_apply ex2bNielsenBasis ex2bRhsTab (by decide) a]
    fin_cases a <;> { dsimp [ex2bNielsenRHS, ex2bRhsTab, row6] }

private def ex2bNielsenCert : Fin 6 → List ℤ
  | 0 => [0, 0, 1, 1, 3, 4, 6, 6, 4, 4]
  | 1 => [0, 0, 1, 1, 2, 2, 2, 1]
  | 2 => [0, 0, 0, 0, 2, 2, 4, 4, 4, 2]
  | 3 => [0, 0, 0, 0, 1, 2, 4, 5, 4, 4]
  | 4 => [0, 0, 0, 1, 1, 5, 4, 6, 4, 4]
  | 5 => [0, 0, 0, 1, 1, 3, 2, 4, 0, 2]

/-- Derives the degree-`9` rational cogrowth series of `ex2bSubgroup` from `ex2bNielsenBasis` and
pairs it with the five-decimal growth rate bounds `1.88233 < α_H < 1.88234` from
`ExamplesAutomata` (§7.2, L1209–1211). -/
theorem ex2b_nielsen_cogrowth :
    ((1 + Polynomial.X + Polynomial.X ^ 2 - Polynomial.X ^ 3 - 5 * Polynomial.X ^ 4 -
        13 * Polynomial.X ^ 5 - 16 * Polynomial.X ^ 6 - 20 * Polynomial.X ^ 7 -
        12 * Polynomial.X ^ 8 - 12 * Polynomial.X ^ 9 : Polynomial ℚ) :
        PowerSeries ℚ) * ratCogrowthSeries ex2bSubgroup =
      ((1 + Polynomial.X + 3 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 +
        5 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 5 + 6 * Polynomial.X ^ 6 +
        6 * Polynomial.X ^ 7 + 4 * Polynomial.X ^ 8 + 4 * Polynomial.X ^ 9 : Polynomial ℚ) :
        PowerSeries ℚ) ∧
      (188233 : ℝ) / 100000 < growthRate ex2bSubgroup ∧
      growthRate ex2bSubgroup < (188234 : ℝ) / 100000 := by
  obtain ⟨hS, hinj, hninv, hgen⟩ := ex2bNielsenBasis_isNielsen
  have hcert := nielsen_rational_of_cert hS hinj hninv hgen 14 ex2bNielsenCert
    [1, 1, 1, -1, -5, -13, -16, -20, -12, -12] [1, 1, 3, 3, 5, 5, 6, 6, 4, 4]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hQ : listToPoly ℚ [1, 1, 1, -1, -5, -13, -16, -20, -12, -12] =
      1 + Polynomial.X + Polynomial.X ^ 2 - Polynomial.X ^ 3 - 5 * Polynomial.X ^ 4 -
        13 * Polynomial.X ^ 5 - 16 * Polynomial.X ^ 6 - 20 * Polynomial.X ^ 7 -
        12 * Polynomial.X ^ 8 - 12 * Polynomial.X ^ 9 := by
    repeat rw [listToPoly_cons_eq]
    rw [listToPoly_nil]; push_cast; ring
  have hP : listToPoly ℚ [1, 1, 3, 3, 5, 5, 6, 6, 4, 4] =
      1 + Polynomial.X + 3 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 +
        5 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 5 + 6 * Polynomial.X ^ 6 +
        6 * Polynomial.X ^ 7 + 4 * Polynomial.X ^ 8 + 4 * Polynomial.X ^ 9 := by
    repeat rw [listToPoly_cons_eq]
    rw [listToPoly_nil]; push_cast; ring
  rw [hQ, hP] at hcert
  exact ⟨hcert, ex2b_growthRate.2⟩

end NielsenExample2b

end Papers.arxiv_2106_11552
