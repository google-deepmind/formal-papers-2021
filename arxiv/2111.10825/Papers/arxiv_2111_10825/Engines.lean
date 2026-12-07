module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Liu, "g-invariant on unary Hermitian
   lattices over imaginary quadratic fields with class number 2 or 3", arXiv:2111.10825v3,
   https://arxiv.org/abs/2111.10825v3, DOI: https://doi.org/10.1016/j.jalgebra.2022.12.007.
   Original paper copyright (c) 2021 Jingbo Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.Defs
public import Papers.arxiv_2111_10825.Preliminaries

import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.GaussLegendre
import PaperLib.NumberTheory.QuadraticForm.UniversalMixedSums
import Mathlib.NumberTheory.SumFourSquares

/-!
# Diophantine Representation and Non-Representability Engines

Parametric shifted universal engines (`4`-square, `2T + y^2 + z^2`, `2T + 2T + z^2`, shifted
`3`-square, and split `d ≡ 3 (mod 4)` `3`-norm engines), norm divisibility of valid ideal
coordinates, congruence-box non-representability reductions (for arbitrary `m ≥ 1`), and exact
`m ≤ 4` non-representability certificates (used for `d = 907, r = 81`) for
Jingbo Liu, *g-invariant on unary Hermitian lattices over imaginary quadratic fields with class
number 2 or 3* (`arXiv:2111.10825v3`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_10825.rep_of_shifted_four_squares`,
  `Papers.arxiv_2111_10825.rep_of_shifted_twoT_sq_sq`,
  `Papers.arxiv_2111_10825.rep_of_const_add_shifted_twoT_sq_sq`,
  `Papers.arxiv_2111_10825.rep_of_shifted_twoT_twoT_sq`,
  `Papers.arxiv_2111_10825.rep_of_const_add_shifted_twoT_twoT_sq`,
  `Papers.arxiv_2111_10825.rep_of_shifted_three_squares`,
  `Papers.arxiv_2111_10825.rep_of_shifted_mod_four_eq_three_ge`
- `Papers.arxiv_2111_10825.quadNormInt_coord_bounds`,
  `Papers.arxiv_2111_10825.quadNormInt_dvd_of_isValidIdealCoord`,
  `Papers.arxiv_2111_10825.isValidCoordBool`,
  `Papers.arxiv_2111_10825.validAtomsUpTo`,
  `Papers.arxiv_2111_10825.closureStep`,
  `Papers.arxiv_2111_10825.closureReachList`,
  `Papers.arxiv_2111_10825.not_exists_valid_norm_sum_of_closureReach_false`,
  `Papers.arxiv_2111_10825.not_exists_valid_norm_sum_le_four_of_check`

## Source correspondence

- `main.tex` (Sections 3 and 4).

## Formalization notes

None.
-/

public section
noncomputable section

open Module Submodule
open scoped NumberField nonZeroDivisors Pointwise

namespace Papers.arxiv_2111_10825

/-! ### 1. Shifted Universal Diophantine Representation Engines -/

section ShiftedEngines

private lemma quadNormInt_add_k_mul_shift {d k : ℕ} (x a b : ℤ) :
    quadNormInt d ((k : ℤ) * x + a) b =
      (k : ℤ) ^ 2 * x ^ 2 + (k : ℤ) * x * (if d % 4 = 3 then 2 * a + b else 2 * a) +
        quadNormInt d a b := by
  rw [quadNormInt_def, quadNormInt_def]
  split_ifs <;> ring

private lemma hx_lin_sq_add_linear (k x₀ L : ℤ) (hlin : L = k ∨ L = -k) :
    k ^ 2 * (if L = k then x₀ else -x₀) ^ 2 + k * (if L = k then x₀ else -x₀) * L =
      k ^ 2 * (x₀ ^ 2 + x₀) := by
  rcases hlin with h | h <;> simp only [h, ↓reduceIte]
  · ring
  · split_ifs with he
    · have hk0 : k = 0 := by omega
      rw [hk0]; ring
    · ring

/-- Representation engine using a shifted 4-square form: if `(a₀, b₀)` is valid with
`quadNormInt d a₀ b₀ = k * r₀` and linear term `2 * a₀ + b₀ = 0` (`d % 4 = 3`) or `a₀ = 0`
(`d % 4 ≠ 3`), then every `r ≥ r₀` with `r ≡ r₀ (mod k)` is represented with `m = 4` summands. -/
theorem rep_of_shifted_four_squares {d k : ℕ} (s t a₀ b₀ : ℤ) (r₀ r : ℕ)
    (hvalid0 : IsValidIdealCoord d k s t a₀ b₀)
    (hlin : (d % 4 = 3 ∧ 2 * a₀ + b₀ = 0) ∨ (d % 4 ≠ 3 ∧ a₀ = 0))
    (hnorm0 : quadNormInt d a₀ b₀ = (k : ℤ) * (r₀ : ℤ))
    (hle : r₀ ≤ r) (hmod : k ∣ r - r₀) :
    ∃ a b : Fin 4 → ℤ,
      (∀ ℓ, IsValidIdealCoord d k s t (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ) := by
  obtain ⟨m, hm⟩ := hmod
  obtain ⟨x, y, z, w, h4⟩ := Nat.sum_four_squares m
  refine ⟨![(k : ℤ) * x + a₀, (k : ℤ) * y, (k : ℤ) * z, (k : ℤ) * w], ![b₀, 0, 0, 0], ?_, ?_⟩
  · intro ℓ
    fin_cases ℓ
    · exact (isValidIdealCoord_add_k_mul s t x a₀ b₀).mpr hvalid0
    · exact isValidIdealCoord_mul_left d k s t y 0
    · exact isValidIdealCoord_mul_left d k s t z 0
    · exact isValidIdealCoord_mul_left d k s t w 0
  · have hlin0 : (if d % 4 = 3 then 2 * a₀ + b₀ else 2 * a₀) = 0 := by
      rcases hlin with ⟨hd4, ha⟩ | ⟨hd4, ha⟩
      · simp only [hd4, ↓reduceIte, ha]
      · simp only [hd4, ↓reduceIte, ha, mul_zero]
    have hshift : quadNormInt d ((k : ℤ) * x + a₀) b₀ =
        (k : ℤ) ^ 2 * x ^ 2 + quadNormInt d a₀ b₀ := by
      rw [quadNormInt_add_k_mul_shift, hlin0, mul_zero, add_zero]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hshift, quadNormInt_intCast_zero, hnorm0]
    have hmZ : (r : ℤ) - (r₀ : ℤ) = (k : ℤ) * (m : ℤ) := by omega
    have h4Z : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 + (w : ℤ) ^ 2 = (m : ℤ) := by
      exact_mod_cast h4
    linear_combination (k : ℤ) ^ 2 * h4Z - (k : ℤ) * hmZ

/-- Representation engine using shifted `2T_x + y^2 + z^2` (`3` summands): if `(a₁, b₁)` is
valid with `quadNormInt d a₁ b₁ = k * r₀` and linear term `2 * a₁ + b₁ = ±k` (`d % 4 = 3`) or
`2 * a₁ = ±k` (`d % 4 ≠ 3`), then every `r ≥ r₀` with `r ≡ r₀ (mod k)` is represented with `3`
summands. -/
theorem rep_of_shifted_twoT_sq_sq {d k : ℕ} (s t a₁ b₁ : ℤ) (r₀ r : ℕ)
    (hvalid1 : IsValidIdealCoord d k s t a₁ b₁)
    (hlin1 : ((if d % 4 = 3 then 2 * a₁ + b₁ else 2 * a₁) = (k : ℤ)) ∨
      ((if d % 4 = 3 then 2 * a₁ + b₁ else 2 * a₁) = -(k : ℤ)))
    (hnorm1 : quadNormInt d a₁ b₁ = (k : ℤ) * (r₀ : ℤ))
    (hle : r₀ ≤ r) (hmod : k ∣ r - r₀) :
    ∃ a b : Fin 3 → ℤ,
      (∀ ℓ, IsValidIdealCoord d k s t (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ) := by
  obtain ⟨m, hm⟩ := hmod
  obtain ⟨x₀, y, z, h2T⟩ := Nat.exists_two_mul_triangular_add_sq_add_sq m
  let x := if (if d % 4 = 3 then 2 * a₁ + b₁ else 2 * a₁) = (k : ℤ) then x₀ else -x₀
  have hx_eq : (k : ℤ) ^ 2 * x ^ 2 + (k : ℤ) * x * (if d % 4 = 3 then 2 * a₁ + b₁ else 2 * a₁) =
      (k : ℤ) ^ 2 * (x₀ ^ 2 + x₀) := hx_lin_sq_add_linear (k : ℤ) x₀ _ hlin1
  refine ⟨![(k : ℤ) * x + a₁, (k : ℤ) * y, (k : ℤ) * z], ![b₁, 0, 0], ?_, ?_⟩
  · intro ℓ
    fin_cases ℓ
    · exact (isValidIdealCoord_add_k_mul s t x a₁ b₁).mpr hvalid1
    · exact isValidIdealCoord_mul_left d k s t y 0
    · exact isValidIdealCoord_mul_left d k s t z 0
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      quadNormInt_add_k_mul_shift, quadNormInt_intCast_zero, hnorm1]
    rw [hx_eq]
    have hmZ : (r : ℤ) - (r₀ : ℤ) = (k : ℤ) * (m : ℤ) := by omega
    linear_combination (k : ℤ) ^ 2 * h2T - (k : ℤ) * hmZ

/-- Representation engine adding a fixed valid pair `(c, e)` to shifted `2T_x + y^2 + z^2`
(`4` summands total). -/
theorem rep_of_const_add_shifted_twoT_sq_sq {d k : ℕ} (s t c e a₁ b₁ : ℤ) (rc r₁ r : ℕ)
    (hvalidc : IsValidIdealCoord d k s t c e)
    (hvalid1 : IsValidIdealCoord d k s t a₁ b₁)
    (hlin1 : ((if d % 4 = 3 then 2 * a₁ + b₁ else 2 * a₁) = (k : ℤ)) ∨
      ((if d % 4 = 3 then 2 * a₁ + b₁ else 2 * a₁) = -(k : ℤ)))
    (hnormc : quadNormInt d c e = (k : ℤ) * (rc : ℤ))
    (hnorm1 : quadNormInt d a₁ b₁ = (k : ℤ) * (r₁ : ℤ))
    (hle : rc + r₁ ≤ r) (hmod : k ∣ r - (rc + r₁)) :
    ∃ a b : Fin 4 → ℤ,
      (∀ ℓ, IsValidIdealCoord d k s t (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ) := by
  have hle3 : r₁ ≤ r - rc := by omega
  have hmod3 : k ∣ (r - rc) - r₁ := by rwa [Nat.sub_sub]
  obtain ⟨a₃, b₃, hv₃, hs₃⟩ :=
    rep_of_shifted_twoT_sq_sq s t a₁ b₁ r₁ (r - rc) hvalid1 hlin1 hnorm1 hle3 hmod3
  refine ⟨![c, a₃ 0, a₃ 1, a₃ 2], ![e, b₃ 0, b₃ 1, b₃ 2], ?_, ?_⟩
  · intro ℓ; fin_cases ℓ <;> [exact hvalidc; exact hv₃ 0; exact hv₃ 1; exact hv₃ 2]
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Fin.sum_univ_three] at hs₃
    have hsub : ((r - rc : ℕ) : ℤ) = (r : ℤ) - (rc : ℤ) := by omega
    linear_combination hnormc + hs₃ + (k : ℤ) * hsub

/-- Representation engine using shifted `2T_x + 2T_y + z^2` (`3` summands). -/
theorem rep_of_shifted_twoT_twoT_sq {d k : ℕ} (s t a₁ b₁ a₂ b₂ : ℤ) (r₁ r₂ r : ℕ)
    (hvalid1 : IsValidIdealCoord d k s t a₁ b₁)
    (hvalid2 : IsValidIdealCoord d k s t a₂ b₂)
    (hlin1 : ((if d % 4 = 3 then 2 * a₁ + b₁ else 2 * a₁) = (k : ℤ)) ∨
      ((if d % 4 = 3 then 2 * a₁ + b₁ else 2 * a₁) = -(k : ℤ)))
    (hlin2 : ((if d % 4 = 3 then 2 * a₂ + b₂ else 2 * a₂) = (k : ℤ)) ∨
      ((if d % 4 = 3 then 2 * a₂ + b₂ else 2 * a₂) = -(k : ℤ)))
    (hnorm1 : quadNormInt d a₁ b₁ = (k : ℤ) * (r₁ : ℤ))
    (hnorm2 : quadNormInt d a₂ b₂ = (k : ℤ) * (r₂ : ℤ))
    (hle : r₁ + r₂ ≤ r) (hmod : k ∣ r - (r₁ + r₂)) :
    ∃ a b : Fin 3 → ℤ,
      (∀ ℓ, IsValidIdealCoord d k s t (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ) := by
  obtain ⟨m, hm⟩ := hmod
  obtain ⟨x₀, y₀, z, h2T2⟩ := Nat.exists_two_mul_triangular_add_two_mul_triangular_add_sq m
  let x := if (if d % 4 = 3 then 2 * a₁ + b₁ else 2 * a₁) = (k : ℤ) then x₀ else -x₀
  let y := if (if d % 4 = 3 then 2 * a₂ + b₂ else 2 * a₂) = (k : ℤ) then y₀ else -y₀
  have hx_eq : (k : ℤ) ^ 2 * x ^ 2 + (k : ℤ) * x * (if d % 4 = 3 then 2 * a₁ + b₁ else 2 * a₁) =
      (k : ℤ) ^ 2 * (x₀ ^ 2 + x₀) := hx_lin_sq_add_linear (k : ℤ) x₀ _ hlin1
  have hy_eq : (k : ℤ) ^ 2 * y ^ 2 + (k : ℤ) * y * (if d % 4 = 3 then 2 * a₂ + b₂ else 2 * a₂) =
      (k : ℤ) ^ 2 * (y₀ ^ 2 + y₀) := hx_lin_sq_add_linear (k : ℤ) y₀ _ hlin2
  refine ⟨![(k : ℤ) * x + a₁, (k : ℤ) * y + a₂, (k : ℤ) * z], ![b₁, b₂, 0], ?_, ?_⟩
  · intro ℓ
    fin_cases ℓ
    · exact (isValidIdealCoord_add_k_mul s t x a₁ b₁).mpr hvalid1
    · exact (isValidIdealCoord_add_k_mul s t y a₂ b₂).mpr hvalid2
    · exact isValidIdealCoord_mul_left d k s t z 0
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      quadNormInt_add_k_mul_shift, quadNormInt_intCast_zero, hnorm1, hnorm2]
    rw [hx_eq, hy_eq]
    have hmZ : (r : ℤ) - ((r₁ : ℤ) + (r₂ : ℤ)) = (k : ℤ) * (m : ℤ) := by omega
    linear_combination (k : ℤ) ^ 2 * h2T2 - (k : ℤ) * hmZ

/-- Representation engine adding a fixed valid pair `(c, e)` to shifted `2T_x + 2T_y + z^2`
(`4` summands total). -/
theorem rep_of_const_add_shifted_twoT_twoT_sq {d k : ℕ} (s t c e a₁ b₁ a₂ b₂ : ℤ)
    (rc r₁ r₂ r : ℕ)
    (hvalidc : IsValidIdealCoord d k s t c e)
    (hvalid1 : IsValidIdealCoord d k s t a₁ b₁)
    (hvalid2 : IsValidIdealCoord d k s t a₂ b₂)
    (hlin1 : ((if d % 4 = 3 then 2 * a₁ + b₁ else 2 * a₁) = (k : ℤ)) ∨
      ((if d % 4 = 3 then 2 * a₁ + b₁ else 2 * a₁) = -(k : ℤ)))
    (hlin2 : ((if d % 4 = 3 then 2 * a₂ + b₂ else 2 * a₂) = (k : ℤ)) ∨
      ((if d % 4 = 3 then 2 * a₂ + b₂ else 2 * a₂) = -(k : ℤ)))
    (hnormc : quadNormInt d c e = (k : ℤ) * (rc : ℤ))
    (hnorm1 : quadNormInt d a₁ b₁ = (k : ℤ) * (r₁ : ℤ))
    (hnorm2 : quadNormInt d a₂ b₂ = (k : ℤ) * (r₂ : ℤ))
    (hle : rc + (r₁ + r₂) ≤ r) (hmod : k ∣ r - (rc + (r₁ + r₂))) :
    ∃ a b : Fin 4 → ℤ,
      (∀ ℓ, IsValidIdealCoord d k s t (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ) := by
  have hle3 : r₁ + r₂ ≤ r - rc := by omega
  have hmod3 : k ∣ (r - rc) - (r₁ + r₂) := by rwa [Nat.sub_sub]
  obtain ⟨a₃, b₃, hv₃, hs₃⟩ :=
    rep_of_shifted_twoT_twoT_sq s t a₁ b₁ a₂ b₂ r₁ r₂ (r - rc) hvalid1 hvalid2 hlin1 hlin2
      hnorm1 hnorm2 hle3 hmod3
  refine ⟨![c, a₃ 0, a₃ 1, a₃ 2], ![e, b₃ 0, b₃ 1, b₃ 2], ?_, ?_⟩
  · intro ℓ; fin_cases ℓ <;> [exact hvalidc; exact hv₃ 0; exact hv₃ 1; exact hv₃ 2]
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Fin.sum_univ_three] at hs₃
    have hsub : ((r - rc : ℕ) : ℤ) = (r : ℤ) - (rc : ℤ) := by omega
    linear_combination hnormc + hs₃ + (k : ℤ) * hsub

/-- Representation engine using a valid shift `(a₀, b₀)` plus three rational squares (`4` summands)
when `(r - r₀) / k` is not 3-square-exceptional. -/
theorem rep_of_shifted_three_squares {d k : ℕ} (s t a₀ b₀ : ℤ) (r₀ r : ℕ)
    (hvalid0 : IsValidIdealCoord d k s t a₀ b₀)
    (hnorm0 : quadNormInt d a₀ b₀ = (k : ℤ) * (r₀ : ℤ))
    (hle : r₀ ≤ r) (hmod : k ∣ r - r₀)
    (hnot : ¬ ((r - r₀) / k).IsThreeSquareExceptional) :
    ∃ a b : Fin 4 → ℤ,
      (∀ ℓ, IsValidIdealCoord d k s t (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ) := by
  obtain ⟨m, hm⟩ := hmod
  by_cases hk0 : k = 0
  · subst hk0
    have hrm : r = r₀ := by omega
    subst hrm
    refine ⟨![a₀, 0, 0, 0], ![b₀, 0, 0, 0], ?_, ?_⟩
    · intro ℓ; fin_cases ℓ <;> simp [hvalid0]
    · simp [Fin.sum_univ_four, hnorm0]
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  have hm_eq : (r - r₀) / k = m := by rw [hm, Nat.mul_div_cancel_left _ hk_pos]
  rw [hm_eq] at hnot
  obtain ⟨x, y, z, h3⟩ := (Nat.isSumThreeSquares_iff_int m).mp
    (Nat.isSumThreeSquares_of_not_isThreeSquareExceptional hnot)
  refine ⟨![a₀, (k : ℤ) * x, (k : ℤ) * y, (k : ℤ) * z], ![b₀, 0, 0, 0], ?_, ?_⟩
  · intro ℓ
    fin_cases ℓ
    · exact hvalid0
    · exact isValidIdealCoord_mul_left d k s t x 0
    · exact isValidIdealCoord_mul_left d k s t y 0
    · exact isValidIdealCoord_mul_left d k s t z 0
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      quadNormInt_intCast_zero, hnorm0]
    have hmZ : (r : ℤ) - (r₀ : ℤ) = (k : ℤ) * (m : ℤ) := by omega
    linear_combination (k : ℤ) ^ 2 * h3 - (k : ℤ) * hmZ

/-- Representation engine for `d % 4 = 3` using a single valid shift `(a₀, b₀)` plus the split
3-term norm sum when `(r - r₀) / k ≥ (1 + d) / 4`. -/
theorem rep_of_shifted_mod_four_eq_three_ge {d k : ℕ} (hd4 : d % 4 = 3)
    (s t a₀ b₀ : ℤ) (r₀ r : ℕ)
    (hvalid0 : IsValidIdealCoord d k s t a₀ b₀)
    (hnorm0 : quadNormInt d a₀ b₀ = (k : ℤ) * (r₀ : ℤ))
    (hle : r₀ + k * ((1 + d) / 4) ≤ r) (hmod : k ∣ r - r₀) :
    ∃ a b : Fin 4 → ℤ,
      (∀ ℓ, IsValidIdealCoord d k s t (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hrm : r = r₀ := by
      rcases hmod with ⟨m, hm⟩
      rw [zero_mul] at hm
      omega
    subst hrm
    refine ⟨![a₀, 0, 0, 0], ![b₀, 0, 0, 0], ?_, ?_⟩
    · intro ℓ; fin_cases ℓ <;> simp [hvalid0]
    · simp [Fin.sum_univ_four, hnorm0]
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  let M : ℕ := (1 + d) / 4
  obtain ⟨q, hq⟩ := hmod
  have hM_le_q : M ≤ q := by
    have h1 : r₀ + k * M ≤ r := hle
    have h2 : r - r₀ = k * q := hq
    have hmul : k * M ≤ k * q := by omega
    exact Nat.le_of_mul_le_mul_left hmul hk_pos
  obtain ⟨x, y, z, h2T⟩ := Nat.exists_two_mul_triangular_add_sq_add_sq (q - M)
  refine ⟨![a₀, (k : ℤ) * x, (k : ℤ) * y, (k : ℤ) * z], ![b₀, (k : ℤ) * 1, 0, 0], ?_, ?_⟩
  · intro ℓ
    fin_cases ℓ
    · exact hvalid0
    · exact isValidIdealCoord_mul_left d k s t x 1
    · exact isValidIdealCoord_mul_left d k s t y 0
    · exact isValidIdealCoord_mul_left d k s t z 0
  · have hq1 : quadNormInt d ((k : ℤ) * x) ((k : ℤ) * 1) =
        (k : ℤ) ^ 2 * (x ^ 2 + x + (M : ℤ)) := by
      rw [quadNormInt_of_mod_four_eq_three hd4]
      have hM_eq : (M : ℤ) = (1 + (d : ℤ)) / 4 := by dsimp only [M]; omega
      rw [← hM_eq]
      ring
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hq1, quadNormInt_intCast_zero, hnorm0]
    have hsub : ((q - M : ℕ) : ℤ) = (q : ℤ) - (M : ℤ) := by omega
    rw [hsub] at h2T
    have hqZ : (r : ℤ) - (r₀ : ℤ) = (k : ℤ) * (q : ℤ) := by omega
    linear_combination (k : ℤ) ^ 2 * h2T - (k : ℤ) * hqZ

end ShiftedEngines

/-! ### 2. Congruence-Box Additive-Closure Non-Representability Engine -/

section NonRepEngines

/-- Box bounds on `(a, b)` when `quadNormInt d a b ≤ k * R` (`d > 0`). -/
theorem quadNormInt_coord_bounds {d k R : ℕ} [NeZero d] (a b : ℤ)
    (h : quadNormInt d a b ≤ (k : ℤ) * (R : ℤ)) :
    b.natAbs ≤ Nat.sqrt (4 * k * R / d) ∧
      (if d % 4 = 3 then (2 * a + b).natAbs else 2 * a.natAbs) ≤ Nat.sqrt (4 * k * R) := by
  have hd_pos : 0 < d := NeZero.pos d
  have h4 := four_mul_quadNormInt d a b
  have h4le : 4 * quadNormInt d a b ≤ ((4 * k * R : ℕ) : ℤ) := by
    push_cast
    linarith
  split_ifs at h4 ⊢ with hd4
  · have hb_le : d * b.natAbs ^ 2 ≤ 4 * k * R := by
      have h1 : ((d : ℤ) * (b.natAbs : ℤ) ^ 2) ≤ ((4 * k * R : ℕ) : ℤ) := by
        rw [Int.natAbs_sq]; nlinarith [sq_nonneg (2 * a + b)]
      exact_mod_cast h1
    have hb_div : b.natAbs ^ 2 ≤ 4 * k * R / d :=
      (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hb_le)
    have ha_le : (2 * a + b).natAbs ^ 2 ≤ 4 * k * R := by
      have h1 : ((2 * a + b).natAbs : ℤ) ^ 2 ≤ ((4 * k * R : ℕ) : ℤ) := by
        rw [Int.natAbs_sq]; nlinarith [mul_nonneg (Nat.cast_nonneg d) (sq_nonneg b)]
      exact_mod_cast h1
    exact ⟨Nat.le_sqrt.mpr (by rw [← sq]; exact hb_div),
      Nat.le_sqrt.mpr (by rw [← sq]; exact ha_le)⟩
  · have hb_le : 4 * d * b.natAbs ^ 2 ≤ 4 * k * R := by
      have h1 : (4 * (d : ℤ) * (b.natAbs : ℤ) ^ 2) ≤ ((4 * k * R : ℕ) : ℤ) := by
        rw [Int.natAbs_sq]; nlinarith [sq_nonneg a]
      exact_mod_cast h1
    have hb_div : b.natAbs ^ 2 ≤ 4 * k * R / d := by
      refine (Nat.le_div_iff_mul_le hd_pos).mpr ?_
      calc
        b.natAbs ^ 2 * d = d * b.natAbs ^ 2 := mul_comm _ _
        _ ≤ 4 * (d * b.natAbs ^ 2) := Nat.le_mul_of_pos_left _ (by decide)
        _ = 4 * d * b.natAbs ^ 2 := by ring
        _ ≤ 4 * k * R := hb_le
    have ha_le : (2 * a.natAbs) ^ 2 ≤ 4 * k * R := by
      have h1 : (4 * (a.natAbs : ℤ) ^ 2) ≤ ((4 * k * R : ℕ) : ℤ) := by
        rw [Int.natAbs_sq]; nlinarith [mul_nonneg (Nat.cast_nonneg d) (sq_nonneg b)]
      have h2 : 4 * a.natAbs ^ 2 ≤ 4 * k * R := by exact_mod_cast h1
      linarith [show (2 * a.natAbs) ^ 2 = 4 * a.natAbs ^ 2 by ring]
    exact ⟨Nat.le_sqrt.mpr (by rw [← sq]; exact hb_div),
      Nat.le_sqrt.mpr (by rw [← sq]; exact ha_le)⟩

/-- Whenever `k > 0`, `k ∣ quadNormInt d s t`, and `gcd(k, q, tr(s + t ω_d)) = 1` (as given by
`u * k + v * q + w * tr = 1`), any pair `(a, b)` satisfying `IsValidIdealCoord d k s t a b` has
`quadNormInt d a b = k * r` for some `r : ℕ`. -/
theorem quadNormInt_dvd_of_isValidIdealCoord {d k : ℕ} [NeZero d] (hsf : Squarefree d)
    (hk : 0 < k) {s t q u v w : ℤ}
    (hnorm : quadNormInt d s t = (k : ℤ) * q)
    (hbez : u * (k : ℤ) + v * q + w * (if d % 4 = 3 then 2 * s + t else 2 * s) = 1)
    {a b : ℤ} (hvalid : IsValidIdealCoord d k s t a b) :
    ∃ r : ℕ, quadNormInt d a b = (k : ℤ) * (r : ℤ) := by
  let α : 𝓞 (ImagQuadField d) := mkInt hsf s t
  let γ : 𝓞 (ImagQuadField d) := mkInt hsf a b
  let tr : ℤ := if d % 4 = 3 then 2 * s + t else 2 * s
  obtain ⟨c, hc⟩ := (dvd_mkInt_mul_iff_isValidIdealCoord hsf k s t a b).mpr hvalid
  have hkZ_ne : (k : ℤ) ≠ 0 := by omega
  have hq_dvd : (k : ℤ) ∣ q * quadNormInt d a b := by
    obtain ⟨c₁, c₂, hc₀⟩ := exists_mkInt hsf c
    have hO : (α * ringConj d α) * (γ * ringConj d γ) =
        ((k : ℤ) : 𝓞 (ImagQuadField d)) ^ 2 * (c * ringConj d c) := by
      calc
        (α * ringConj d α) * (γ * ringConj d γ)
          = (α * γ) * (ringConj d α * ringConj d γ) := by ring
        _ = (α * γ) * ringConj d (α * γ) := by rw [map_mul]
        _ = (((k : ℤ) : 𝓞 (ImagQuadField d)) * c) *
              ringConj d (((k : ℤ) : 𝓞 (ImagQuadField d)) * c) := by rw [hc]
        _ = ((k : ℤ) : 𝓞 (ImagQuadField d)) ^ 2 * (c * ringConj d c) := by
            rw [map_mul, map_intCast]; ring
    rw [mkInt_mul_ringConj, mkInt_mul_ringConj, ← hc₀, mkInt_mul_ringConj, hnorm] at hO
    have hint : (((k : ℤ) * (q * quadNormInt d a b) : ℤ) : 𝓞 (ImagQuadField d)) =
        (((k : ℤ) * ((k : ℤ) * quadNormInt d c₁ c₂) : ℤ) : 𝓞 (ImagQuadField d)) := by
      push_cast at hO ⊢
      linear_combination hO
    have hZ : (k : ℤ) * (q * quadNormInt d a b) =
        (k : ℤ) * ((k : ℤ) * quadNormInt d c₁ c₂) := by
      rw [← mkInt_intCast_zero hsf, ← mkInt_intCast_zero hsf, mkInt_inj] at hint
      exact hint.1
    exact ⟨quadNormInt d c₁ c₂, mul_left_cancel₀ hkZ_ne hZ⟩
  have htr_dvd : (k : ℤ) ∣ tr * quadNormInt d a b := by
    have hO : (tr : 𝓞 (ImagQuadField d)) * (γ * ringConj d γ) =
        ((k : ℤ) : 𝓞 (ImagQuadField d)) * (c * ringConj d γ + ringConj d c * γ) := by
      have htr_eq : (tr : 𝓞 (ImagQuadField d)) = α + ringConj d α :=
        (two_mul_re_mkInt_eq_add_ringConj hsf s t).symm
      rw [htr_eq]
      calc
        (α + ringConj d α) * (γ * ringConj d γ)
          = (α * γ) * ringConj d γ + ringConj d (α * γ) * γ := by rw [map_mul]; ring
        _ = (((k : ℤ) : 𝓞 (ImagQuadField d)) * c) * ringConj d γ +
              ringConj d (((k : ℤ) : 𝓞 (ImagQuadField d)) * c) * γ := by rw [hc]
        _ = ((k : ℤ) : 𝓞 (ImagQuadField d)) * (c * ringConj d γ + ringConj d c * γ) := by
            rw [map_mul, map_intCast]; ring
    rw [mkInt_mul_ringConj] at hO
    have hdvd_O : ((k : ℤ) : 𝓞 (ImagQuadField d)) ∣
        mkInt hsf (tr * quadNormInt d a b) 0 := by
      rw [mkInt_intCast_zero]
      exact ⟨c * ringConj d γ + ringConj d c * γ, by simpa using hO⟩
    exact (intCast_dvd_mkInt_iff hsf).mp hdvd_O |>.1
  have hk_dvd_norm : (k : ℤ) ∣ quadNormInt d a b := by
    have h1 : (k : ℤ) ∣ u * ((k : ℤ) * quadNormInt d a b) +
        v * (q * quadNormInt d a b) + w * (tr * quadNormInt d a b) :=
      dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) u) (dvd_mul_of_dvd_right hq_dvd v))
        (dvd_mul_of_dvd_right htr_dvd w)
    have hid : u * ((k : ℤ) * quadNormInt d a b) +
        v * (q * quadNormInt d a b) + w * (tr * quadNormInt d a b) = quadNormInt d a b := by
      linear_combination quadNormInt d a b * hbez
    rwa [hid] at h1
  obtain ⟨rZ, hrZ⟩ := hk_dvd_norm
  have hrZ_nn : 0 ≤ rZ := by
    have hnn := quadNormInt_nonneg d a b
    nlinarith [show (0 : ℤ) < (k : ℤ) by omega]
  exact ⟨rZ.toNat, by rw [hrZ, Int.toNat_of_nonneg hrZ_nn]⟩

/-- Decidable Boolean check for `IsValidIdealCoord d k s t a b`. -/
@[expose] def isValidCoordBool (d k : ℕ) (s t a b : ℤ) : Bool :=
  if d % 4 = 3 then
    (s * a - ((1 + (d : ℤ)) / 4) * t * b) % (k : ℤ) == 0 &&
      (t * a + (s + t) * b) % (k : ℤ) == 0
  else
    (s * a - (d : ℤ) * t * b) % (k : ℤ) == 0 &&
      (t * a + s * b) % (k : ℤ) == 0

private lemma int_emod_eq_zero_iff_dvd (x y : ℤ) : x % y = 0 ↔ y ∣ x :=
  ⟨Int.dvd_of_emod_eq_zero, Int.emod_eq_zero_of_dvd⟩

/-- Soundness of `isValidCoordBool`. -/
@[simp]
theorem isValidCoordBool_eq_true_iff (d k : ℕ) (s t a b : ℤ) :
    isValidCoordBool d k s t a b = true ↔ IsValidIdealCoord d k s t a b := by
  rw [isValidCoordBool, isValidIdealCoord_def]
  split_ifs <;>
    simp only [Bool.and_eq_true, beq_iff_eq, int_emod_eq_zero_iff_dvd]

/-- Exact reduced candidate list of positive quotient values `r ≤ R` arising from a single
valid coordinate `(a, b)` satisfying `quadNormInt d a b = k * r`, iterating `b ∈ 0..√(4 k R / d)`
(using `(a, b) ↔ (-a, -b)` symmetry) and `a` congruent inside the box of
`quadNormInt_coord_bounds`. -/
@[expose] def validAtomsUpTo (d k R : ℕ) (s t : ℤ) : List ℕ :=
  if k = 0 then [] else
  let bMax : ℕ := Nat.sqrt (4 * k * R / d)
  let xMax : ℕ := Nat.sqrt (4 * k * R)
  let raw : List ℕ :=
    (List.range (bMax + 1)).flatMap fun (bNat : ℕ) ↦
      let b : ℤ := (bNat : ℤ)
      let aMin : ℤ := if d % 4 = 3 then -((xMax : ℤ) + b) / 2 - 1 else -((xMax : ℤ) / 2) - 1
      let aMax : ℤ := if d % 4 = 3 then ((xMax : ℤ) - b) / 2 + 1 else (xMax : ℤ) / 2 + 1
      let len : ℕ := (aMax - aMin).toNat + 1
      (List.range len).filterMap fun (i : ℕ) ↦
        let a : ℤ := aMin + (i : ℤ)
        if isValidCoordBool d k s t a b then
          let n := quadNormInt d a b
          if 0 < n ∧ n ≤ (k : ℤ) * (R : ℤ) ∧ n % (k : ℤ) = 0 then
            some (n / (k : ℤ)).toNat
          else none
        else none
  raw.eraseDups

private lemma mem_validAtomsUpTo_pos {d k R c : ℕ} {s t : ℤ}
    (hc : c ∈ validAtomsUpTo d k R s t) :
    0 < c := by
  by_cases hk0 : k = 0
  · simp [validAtomsUpTo, hk0] at hc
  · simp only [validAtomsUpTo, hk0, ↓reduceIte, List.mem_eraseDups, List.mem_flatMap,
      List.mem_filterMap] at hc
    obtain ⟨bNat, _, i, _, hi⟩ := hc
    generalize
      ((if d % 4 = 3 then -((Nat.sqrt (4 * k * R) : ℤ) + (bNat : ℤ)) / 2 - 1
        else -((Nat.sqrt (4 * k * R) : ℤ) / 2) - 1) + (i : ℤ)) = a at hi
    by_cases hcb : isValidCoordBool d k s t a (bNat : ℤ) = true
    · simp only [hcb, ↓reduceIte] at hi
      by_cases hcond : 0 < quadNormInt d a (bNat : ℤ) ∧
          quadNormInt d a (bNat : ℤ) ≤ (k : ℤ) * (R : ℤ) ∧
          quadNormInt d a (bNat : ℤ) % (k : ℤ) = 0
      · simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, ↓reduceIte, Option.some.injEq] at hi
        subst hi
        have hk_pos : 0 < (k : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        have hdiv_pos : 0 < quadNormInt d a (bNat : ℤ) / (k : ℤ) :=
          Int.ediv_pos_of_pos_of_dvd hcond.1 hk_pos.le (Int.dvd_of_emod_eq_zero hcond.2.2)
        exact Int.pos_iff_toNat_pos.mp hdiv_pos
      · simp only [hcond, ↓reduceIte] at hi
        cases hi
    · have hcb' : isValidCoordBool d k s t a (bNat : ℤ) = false := Bool.eq_false_iff.mpr hcb
      simp only [hcb', Bool.false_eq_true, ↓reduceIte] at hi
      cases hi

private lemma validAtomsUpTo_complete {d k R : ℕ} [NeZero d] (hsf : Squarefree d)
    (hk : 0 < k) {s t q u v w : ℤ}
    (hnorm : quadNormInt d s t = (k : ℤ) * q)
    (hbez : u * (k : ℤ) + v * q + w * (if d % 4 = 3 then 2 * s + t else 2 * s) = 1)
    {a b : ℤ} (hvalid : IsValidIdealCoord d k s t a b)
    (hpos : 0 < quadNormInt d a b) (hle : quadNormInt d a b ≤ (k : ℤ) * (R : ℤ)) :
    (quadNormInt d a b / (k : ℤ)).toNat ∈ validAtomsUpTo d k R s t := by
  have hk_ne : k ≠ 0 := hk.ne'
  suffices hneg : ∀ a' b' : ℤ, 0 ≤ b' →
      IsValidIdealCoord d k s t a' b' →
      quadNormInt d a' b' = quadNormInt d a b →
      (quadNormInt d a b / (k : ℤ)).toNat ∈ validAtomsUpTo d k R s t by
    rcases le_total 0 b with hb | hb
    · exact hneg a b hb hvalid rfl
    · have hval_neg : IsValidIdealCoord d k s t (-a) (-b) := by
        rw [isValidIdealCoord_def] at hvalid ⊢
        split_ifs at hvalid ⊢
        · refine ⟨?_, ?_⟩
          · rw [show s * (-a) - ((1 + (d : ℤ)) / 4) * t * (-b) =
              -(s * a - ((1 + (d : ℤ)) / 4) * t * b) by ring]
            exact dvd_neg.mpr hvalid.1
          · rw [show t * (-a) + (s + t) * (-b) = -(t * a + (s + t) * b) by ring]
            exact dvd_neg.mpr hvalid.2
        · refine ⟨?_, ?_⟩
          · rw [show s * (-a) - (d : ℤ) * t * (-b) = -(s * a - (d : ℤ) * t * b) by ring]
            exact dvd_neg.mpr hvalid.1
          · rw [show t * (-a) + s * (-b) = -(t * a + s * b) by ring]
            exact dvd_neg.mpr hvalid.2
      have hnorm_neg : quadNormInt d (-a) (-b) = quadNormInt d a b := by
        rw [quadNormInt_def, quadNormInt_def]
        split_ifs <;> ring
      exact hneg (-a) (-b) (by omega) hval_neg hnorm_neg
  intro a' b' hb'_nn hvalid' heq_norm
  have hle' : quadNormInt d a' b' ≤ (k : ℤ) * (R : ℤ) := heq_norm ▸ hle
  obtain ⟨hb_nat, ha_nat⟩ := quadNormInt_coord_bounds a' b' hle'
  obtain ⟨r, hr⟩ := quadNormInt_dvd_of_isValidIdealCoord hsf hk hnorm hbez hvalid'
  have hk_dvd : quadNormInt d a' b' % (k : ℤ) = 0 := by rw [hr]; simp
  have hpos' : 0 < quadNormInt d a' b' := heq_norm ▸ hpos
  let aMin : ℤ := if d % 4 = 3 then -((Nat.sqrt (4 * k * R) : ℤ) + b') / 2 - 1
    else -((Nat.sqrt (4 * k * R) : ℤ) / 2) - 1
  let aMax : ℤ := if d % 4 = 3 then ((Nat.sqrt (4 * k * R) : ℤ) - b') / 2 + 1
    else (Nat.sqrt (4 * k * R) : ℤ) / 2 + 1
  have hb'_eq : (b'.toNat : ℤ) = b' := Int.toNat_of_nonneg hb'_nn
  have ha_bounds : aMin ≤ a' ∧ a' ≤ aMax := by
    dsimp only [aMin, aMax]
    split_ifs at ha_nat ⊢ with hd4
    · have h1 : -(Nat.sqrt (4 * k * R) : ℤ) ≤ 2 * a' + b' := by omega
      have h2 : 2 * a' + b' ≤ (Nat.sqrt (4 * k * R) : ℤ) := by omega
      omega
    · have h1 : -(Nat.sqrt (4 * k * R) : ℤ) ≤ 2 * a' := by omega
      have h2 : 2 * a' ≤ (Nat.sqrt (4 * k * R) : ℤ) := by omega
      omega
  have hb_range : b'.toNat ∈ List.range (Nat.sqrt (4 * k * R / d) + 1) :=
    List.mem_range.mpr (by omega)
  have hi_mem : (a' - aMin).toNat ∈ List.range ((aMax - aMin).toNat + 1) :=
    List.mem_range.mpr (by omega)
  have hcb : isValidCoordBool d k s t a' b' = true :=
    (isValidCoordBool_eq_true_iff d k s t a' b').mpr hvalid'
  have ha_eq : aMin + ((a' - aMin).toNat : ℤ) = a' := by omega
  simp only [validAtomsUpTo, hk_ne, ↓reduceIte, List.mem_eraseDups, List.mem_flatMap,
    List.mem_filterMap]
  refine ⟨b'.toNat, hb_range, (a' - aMin).toNat, ?_, ?_⟩
  · simpa only [hb'_eq] using hi_mem
  · simp only [hb'_eq]
    change (if isValidCoordBool d k s t (aMin + ((a' - aMin).toNat : ℤ)) b' then
      if 0 < quadNormInt d (aMin + ((a' - aMin).toNat : ℤ)) b' ∧
          quadNormInt d (aMin + ((a' - aMin).toNat : ℤ)) b' ≤ (k : ℤ) * (R : ℤ) ∧
          quadNormInt d (aMin + ((a' - aMin).toNat : ℤ)) b' % (k : ℤ) = 0 then
        some (quadNormInt d (aMin + ((a' - aMin).toNat : ℤ)) b' / (k : ℤ)).toNat
      else none
    else none) = some (quadNormInt d a b / (k : ℤ)).toNat
    rw [ha_eq]
    rw [heq_norm] at hpos' hle' hk_dvd
    simp only [hcb, heq_norm, hpos', hle', hk_dvd, and_self, ↓reduceIte]

/-- One step of bounded additive closure on `r ≤ R` using `atoms : List ℕ`. -/
@[expose] def closureStep (R : ℕ) (atoms : List ℕ) (reachable : List Bool) : List Bool :=
  (List.range (R + 1)).map fun r ↦
    reachable[r]?.getD false ||
      atoms.any fun c ↦ c ≤ r && reachable[r - c]?.getD false

/-- Computes reachability bitset on `[0..R]` in up to `R` steps (stabilizing when `reachable`
stops changing). -/
@[expose] def reachClosureLoop (R : ℕ) (atoms : List ℕ) : ℕ → List Bool → List Bool
  | 0, acc => acc
  | steps + 1, acc =>
    let next := closureStep R atoms acc
    if next == acc then acc else reachClosureLoop R atoms steps next

/-- Boolean reachability table on `[0..R]` generated additively by `atoms : List ℕ`. -/
@[expose] def closureReachList (R : ℕ) (atoms : List ℕ) : List Bool :=
  let init : List Bool := (List.range (R + 1)).map (fun i ↦ i == 0)
  reachClosureLoop R atoms R init

private lemma length_closureStep (R : ℕ) (atoms : List ℕ) (acc : List Bool) :
    (closureStep R atoms acc).length = R + 1 := by
  simp [closureStep]

private lemma closureStep_mono (R : ℕ) (atoms : List ℕ) (acc : List Bool) {r : ℕ}
    (hr : r ≤ R) (hacc : acc[r]?.getD false = true) :
    (closureStep R atoms acc)[r]?.getD false = true := by
  have hrlt : r < R + 1 := by omega
  simp [closureStep, List.getElem?_map, List.getElem?_range hrlt, hacc]

private lemma closureStep_add (R : ℕ) (atoms : List ℕ) (acc : List Bool) {c r' : ℕ}
    (hc : c ∈ atoms) (hadd : c + r' ≤ R) (hacc : acc[r']?.getD false = true) :
    (closureStep R atoms acc)[c + r']?.getD false = true := by
  have hrlt : c + r' < R + 1 := by omega
  simp only [closureStep, List.getElem?_map, List.getElem?_range hrlt, Option.map_some,
    Option.getD_some, Bool.or_eq_true]
  right
  rw [List.any_eq_true]
  refine ⟨c, hc, ?_⟩
  simp [show c ≤ c + r' by omega, show c + r' - c = r' by omega, hacc]

private lemma reachClosureLoop_mono {R : ℕ} {atoms : List ℕ} {s : ℕ} {acc : List Bool}
    (hlen : acc.length = R + 1) {r : ℕ} (hr : r ≤ R) (hacc : acc[r]?.getD false = true) :
    (reachClosureLoop R atoms s acc)[r]?.getD false = true := by
  induction s generalizing acc with
  | zero => exact hacc
  | succ s ih =>
    simp only [reachClosureLoop]
    split_ifs with heq
    · exact hacc
    · exact ih (length_closureStep R atoms acc) (closureStep_mono R atoms acc hr hacc)

private lemma closureStep_le_reachClosureLoop (R : ℕ) (atoms : List ℕ) (s : ℕ)
    {acc : List Bool} (hle_acc : ∀ i ≤ R, acc[i]?.getD false = true →
      (closureStep R atoms acc)[i]?.getD false = true) :
    ∀ i ≤ R, (closureStep R atoms (reachClosureLoop R atoms s acc))[i]?.getD false = true →
      (reachClosureLoop R atoms (s + 1) acc)[i]?.getD false = true := by
  induction s generalizing acc with
  | zero =>
    intro i _ hi
    simp only [reachClosureLoop] at hi ⊢
    split_ifs with heq
    · have h0 : closureStep R atoms acc = acc := beq_iff_eq.mp heq
      rwa [h0] at hi
    · exact hi
  | succ s ih =>
    intro i hi hstep
    by_cases heq : (closureStep R atoms acc == acc) = true
    · have h0 : closureStep R atoms acc = acc := beq_iff_eq.mp heq
      have hfix1 : reachClosureLoop R atoms (s + 1) acc = acc := by
        simp [reachClosureLoop, heq]
      have hfix2 : reachClosureLoop R atoms (s + 2) acc = acc := by
        simp [reachClosureLoop, heq]
      rw [hfix1, h0] at hstep
      rwa [hfix2]
    · have hne : (closureStep R atoms acc == acc) = false := Bool.eq_false_iff.mpr heq
      have hrec1 : reachClosureLoop R atoms (s + 1) acc =
          reachClosureLoop R atoms s (closureStep R atoms acc) := by
        simp [reachClosureLoop, hne]
      have hrec2 : reachClosureLoop R atoms (s + 2) acc =
          reachClosureLoop R atoms (s + 1) (closureStep R atoms acc) := by
        simp [reachClosureLoop, hne]
      rw [hrec1] at hstep
      rw [hrec2]
      exact ih (fun j hj h ↦ closureStep_mono R atoms (closureStep R atoms acc) hj h) i hi hstep

private lemma reachClosureLoop_add_list (R : ℕ) (atoms : List ℕ) (s : ℕ) (acc : List Bool)
    (hzero : acc[0]?.getD false = true) :
    ∀ l : List ℕ, l ≠ [] → l.length ≤ s → (∀ c ∈ l, c ∈ atoms) → l.sum ≤ R →
      (reachClosureLoop R atoms s acc)[l.sum]?.getD false = true := by
  intro l hne hlen hmem hsum
  induction l generalizing s with
  | nil => exact (hne rfl).elim
  | cons a t ih =>
    cases s with
    | zero => simp at hlen
    | succ s =>
      have ha_mem : a ∈ atoms := hmem a (by simp)
      cases t with
      | nil =>
        have ha_le : a ≤ R := by simpa using hsum
        have hstep_a : (closureStep R atoms acc)[a]?.getD false = true := by
          simpa using closureStep_add R atoms acc ha_mem (by omega : a + 0 ≤ R) hzero
        simp only [reachClosureLoop]
        split_ifs with heq
        · have h0 : closureStep R atoms acc = acc := beq_iff_eq.mp heq
          rwa [← h0, List.sum_cons, List.sum_nil, add_zero]
        · refine reachClosureLoop_mono (length_closureStep R atoms acc) ha_le ?_
          simpa [List.sum_cons, List.sum_nil, add_zero] using hstep_a
      | cons b t' =>
        have ht_ne : b :: t' ≠ [] := by simp
        have ht_len : (b :: t').length ≤ s := by
          simp only [List.length_cons] at hlen ⊢
          omega
        have ht_mem : ∀ c ∈ b :: t', c ∈ atoms := fun c hc ↦ hmem c (by simp [hc])
        have ht_sum : (b :: t').sum ≤ R := by
          simp only [List.sum_cons] at hsum ⊢
          omega
        have hprev := ih s ht_ne ht_len ht_mem ht_sum
        have hsum_eq : (a :: b :: t').sum = a + (b :: t').sum := rfl
        have hsum' : a + (b :: t').sum ≤ R := by simpa [hsum_eq] using hsum
        rw [hsum_eq]
        refine closureStep_le_reachClosureLoop R atoms s
          (fun i hi h ↦ closureStep_mono R atoms acc hi h) (a + (b :: t').sum) hsum' ?_
        exact closureStep_add R atoms _ ha_mem hsum' hprev

private lemma pos_quotient_list_extract {d k m r R : ℕ} [NeZero d] (hsf : Squarefree d)
    (hk : 0 < k) {s t q u v w : ℤ}
    (hnorm : quadNormInt d s t = (k : ℤ) * q)
    (hbez : u * (k : ℤ) + v * q + w * (if d % 4 = 3 then 2 * s + t else 2 * s) = 1)
    {a b : Fin m → ℤ} (hvalid : ∀ ℓ, IsValidIdealCoord d k s t (a ℓ) (b ℓ))
    (hsum : (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ))
    (hr_pos : 0 < r) (hr_le : r ≤ R) :
    ∃ L : List ℕ, L ≠ [] ∧ L.length ≤ m ∧ L.length ≤ r ∧ L.sum = r ∧
      ∀ c ∈ L, 0 < c ∧ c ≤ r ∧ c ∈ validAtomsUpTo d k R s t := by
  have hmem_pos : ∀ ℓ : Fin m,
      ∃ rℓ : ℕ, quadNormInt d (a ℓ) (b ℓ) = (k : ℤ) * (rℓ : ℤ) :=
    fun ℓ ↦ quadNormInt_dvd_of_isValidIdealCoord hsf hk hnorm hbez (hvalid ℓ)
  choose qℓ hqℓ using hmem_pos
  have hsum_nat : ∑ ℓ : Fin m, qℓ ℓ = r := by
    have hZ : (k : ℤ) * ∑ ℓ : Fin m, (qℓ ℓ : ℤ) = (k : ℤ) * (r : ℤ) := by
      rw [Finset.mul_sum]
      conv_lhs => arg 2; ext ℓ; rw [← hqℓ ℓ]
      exact hsum
    have hkZ : (k : ℤ) ≠ 0 := by omega
    exact_mod_cast mul_left_cancel₀ hkZ hZ
  let posList : List (Fin m) := (List.finRange m).filter fun ℓ ↦ decide (0 < qℓ ℓ)
  let L : List ℕ := posList.map qℓ
  have hpos_elem : ∀ c ∈ L, 0 < c := by
    intro c hc
    rw [List.mem_map] at hc
    obtain ⟨ℓ, hℓ, rfl⟩ := hc
    simp only [posList, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and] at hℓ
    exact hℓ
  have hsum_L : L.sum = r := by
    have h1 : (Finset.univ : Finset (Fin m)).sum qℓ =
        ((Finset.univ.filter fun ℓ ↦ 0 < qℓ ℓ).sum qℓ) +
        ((Finset.univ.filter fun ℓ ↦ ¬ (0 < qℓ ℓ)).sum qℓ) := by
      simpa using (Finset.sum_filter_add_sum_filter_not Finset.univ (fun ℓ ↦ 0 < qℓ ℓ) qℓ).symm
    have h2 : (Finset.univ.filter fun ℓ ↦ ¬ (0 < qℓ ℓ)).sum qℓ = 0 :=
      Finset.sum_eq_zero fun ℓ hℓ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
        omega
    have h3 : (Finset.univ.filter fun ℓ ↦ 0 < qℓ ℓ).sum qℓ = L.sum := by
      have hnodup : posList.Nodup := (List.nodup_finRange m).filter _
      have hto : posList.toFinset = Finset.univ.filter fun ℓ ↦ 0 < qℓ ℓ := by
        ext ℓ; simp [posList]
      rw [← hto]
      exact List.sum_toFinset qℓ hnodup
    have hsum_univ : (Finset.univ : Finset (Fin m)).sum qℓ = r := hsum_nat
    omega
  have hL_ne : L ≠ [] := by
    intro hempty
    rw [hempty, List.sum_nil] at hsum_L
    omega
  have hlen_m : L.length ≤ m := by
    calc
      L.length = posList.length := List.length_map _
      _ ≤ (List.finRange m).length := List.length_filter_le _ _
      _ = m := List.length_finRange
  have hlen_r : L.length ≤ r := by
    have h1 : L.length ≤ L.sum := by
      have hge : ∀ c ∈ L, 1 ≤ c := fun c hc ↦ hpos_elem c hc
      calc
        L.length = (L.map fun _ ↦ 1).sum := by simp
        _ ≤ (L.map fun c ↦ c).sum := List.sum_le_sum fun c hc ↦ hge c hc
        _ = L.sum := by simp
    omega
  have hmem_atoms : ∀ c ∈ L, 0 < c ∧ c ≤ r ∧ c ∈ validAtomsUpTo d k R s t := by
    intro c hc
    have hc_pos := hpos_elem c hc
    have hc_le : c ≤ r := by
      rw [← hsum_L]
      exact List.le_sum_of_mem hc
    rw [List.mem_map] at hc
    obtain ⟨ℓ, _, rfl⟩ := hc
    refine ⟨hc_pos, hc_le, ?_⟩
    have hnorm_pos : 0 < quadNormInt d (a ℓ) (b ℓ) := by
      rw [hqℓ ℓ]
      exact mul_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hc_pos)
    have hnorm_le : quadNormInt d (a ℓ) (b ℓ) ≤ (k : ℤ) * (R : ℤ) := by
      rw [hqℓ ℓ]
      exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (hc_le.trans hr_le)) (Int.natCast_nonneg k)
    have hdiv : (quadNormInt d (a ℓ) (b ℓ) / (k : ℤ)).toNat = qℓ ℓ := by
      rw [hqℓ ℓ, Int.mul_ediv_cancel_left _ (by omega)]
      simp
    rw [← hdiv]
    exact validAtomsUpTo_complete hsf hk hnorm hbez (hvalid ℓ) hnorm_pos hnorm_le
  exact ⟨L, hL_ne, hlen_m, hlen_r, hsum_L, hmem_atoms⟩

/-- Exact soundness of `closureReachList R (validAtomsUpTo d k R s t)` for non-representability
across ALL ranks `m ≥ 1`: if entry `r` (`0 < r ≤ R`) is `false`, then `L_𝔘^r` is NOT represented
by `I_m` for ANY `m ≥ 1`. -/
theorem not_exists_valid_norm_sum_of_closureReach_false {d k R : ℕ} [NeZero d] (hsf : Squarefree d)
    (hk : 0 < k) {s t q u v w : ℤ}
    (hnorm : quadNormInt d s t = (k : ℤ) * q)
    (hbez : u * (k : ℤ) + v * q + w * (if d % 4 = 3 then 2 * s + t else 2 * s) = 1)
    {r : ℕ} (hr_pos : 0 < r) (hr_le : r ≤ R)
    (hfalse : (closureReachList R (validAtomsUpTo d k R s t))[r]?.getD false = false) :
    ∀ (m : ℕ) (a b : Fin m → ℤ),
      (∀ ℓ, IsValidIdealCoord d k s t (a ℓ) (b ℓ)) →
      (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) ≠ (k : ℤ) * (r : ℤ) := by
  intro m a b hvalid hsum
  obtain ⟨L, hL_ne, _, hlen_r, hsum_L, hmem⟩ :=
    pos_quotient_list_extract hsf hk hnorm hbez hvalid hsum hr_pos hr_le
  have hmem_R : ∀ c ∈ L, c ∈ validAtomsUpTo d k R s t := fun c hc ↦ (hmem c hc).2.2
  have hzero : ((List.range (R + 1)).map (fun i ↦ i == 0))[0]?.getD false = true := by
    simp
  have htrue := reachClosureLoop_add_list R (validAtomsUpTo d k R s t) R
    ((List.range (R + 1)).map (fun i ↦ i == 0)) hzero L hL_ne (hlen_r.trans hr_le) hmem_R
    (hsum_L ▸ hr_le)
  rw [hsum_L] at htrue
  change (closureReachList R (validAtomsUpTo d k R s t))[r]?.getD false = true at htrue
  rw [hfalse] at htrue
  cases htrue

/-- Exact check for whether `r` (`0 < r`) can be represented as a sum of at most `4` valid atoms
from `atoms` (`m ≤ 4` non-representability check, e.g. for `d = 907, r = 81`). -/
@[expose] def isSumLeFourAtoms (atoms : List ℕ) (r : ℕ) : Bool :=
  atoms.any fun a₁ ↦
    a₁ == r ||
    atoms.any fun a₂ ↦
      a₁ + a₂ == r ||
      (a₁ ≤ a₂ && a₁ + a₂ < r &&
        atoms.any fun a₃ ↦
          a₁ + a₂ + a₃ == r ||
          (a₂ ≤ a₃ && a₁ + a₂ + a₃ < r &&
            atoms.any fun a₄ ↦ a₁ + a₂ + a₃ + a₄ == r))

/-- Soundness of `isSumLeFourAtoms (validAtomsUpTo d k r s t) r = false`: if `r > 0` and
`isSumLeFourAtoms` returns `false`, then no representation with `m ≤ 4` summands exists. -/
theorem not_exists_valid_norm_sum_le_four_of_check {d k r : ℕ} [NeZero d] (hsf : Squarefree d)
    (hk : 0 < k) {s t q u v w : ℤ}
    (hnorm : quadNormInt d s t = (k : ℤ) * q)
    (hbez : u * (k : ℤ) + v * q + w * (if d % 4 = 3 then 2 * s + t else 2 * s) = 1)
    (hr_pos : 0 < r)
    (hfalse : isSumLeFourAtoms (validAtomsUpTo d k r s t) r = false) :
    ∀ m : ℕ, m ≤ 4 → ∀ a b : Fin m → ℤ,
      (∀ ℓ, IsValidIdealCoord d k s t (a ℓ) (b ℓ)) →
      (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) ≠ (k : ℤ) * (r : ℤ) := by
  intro m hm a b hvalid hsum
  obtain ⟨L, hL_ne, hlen_m, _, hsum_L, hmem⟩ :=
    pos_quotient_list_extract hsf hk hnorm hbez hvalid hsum hr_pos (le_refl r)
  let S := L.mergeSort (· ≤ ·)
  have hperm : L.Perm S := (List.mergeSort_perm L (· ≤ ·)).symm
  have hS_sorted : S.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) L
  have hS_ne : S ≠ [] := fun hs ↦ hL_ne (by
    have hlen : L.length = 0 := by rw [hperm.length_eq, hs, List.length_nil]
    exact List.eq_nil_of_length_eq_zero hlen)
  have hS_len : S.length ≤ 4 := by rw [← hperm.length_eq]; omega
  have hS_sum : S.sum = r := by rw [← hperm.sum_eq]; exact hsum_L
  have hS_mem : ∀ c ∈ S, c ∈ validAtomsUpTo d k r s t := fun c hc ↦
    (hmem c (hperm.mem_iff.mpr hc)).2.2
  have hS_pos : ∀ c ∈ S, 0 < c := fun c hc ↦ (hmem c (hperm.mem_iff.mpr hc)).1
  have htrue : isSumLeFourAtoms (validAtomsUpTo d k r s t) r = true := by
    match hS : S with
    | [] => exact (hS_ne rfl).elim
    | [x₁] =>
      have hx₁_mem : x₁ ∈ validAtomsUpTo d k r s t := hS_mem x₁ (by simp)
      have hx₁_eq : x₁ = r := by simpa using hS_sum
      simp only [isSumLeFourAtoms, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq]
      exact ⟨x₁, hx₁_mem, Or.inl hx₁_eq⟩
    | [x₁, x₂] =>
      have hx₁_mem : x₁ ∈ validAtomsUpTo d k r s t := hS_mem x₁ (by simp)
      have hx₂_mem : x₂ ∈ validAtomsUpTo d k r s t := hS_mem x₂ (by simp)
      have hsum2 : x₁ + x₂ = r := by simpa [add_assoc] using hS_sum
      simp only [isSumLeFourAtoms, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq]
      exact ⟨x₁, hx₁_mem, Or.inr ⟨x₂, hx₂_mem, Or.inl hsum2⟩⟩
    | [x₁, x₂, x₃] =>
      have hx₁_mem : x₁ ∈ validAtomsUpTo d k r s t := hS_mem x₁ (by simp)
      have hx₂_mem : x₂ ∈ validAtomsUpTo d k r s t := hS_mem x₂ (by simp)
      have hx₃_mem : x₃ ∈ validAtomsUpTo d k r s t := hS_mem x₃ (by simp)
      have hx₃_pos : 0 < x₃ := hS_pos x₃ (by simp)
      have hsum3 : x₁ + x₂ + x₃ = r := by simpa [add_assoc] using hS_sum
      have h12 : x₁ ≤ x₂ := (List.pairwise_cons.mp hS_sorted).1 x₂ (by simp)
      simp only [isSumLeFourAtoms, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq]
      refine ⟨x₁, hx₁_mem, Or.inr ⟨x₂, hx₂_mem, Or.inr ⟨⟨h12, by omega⟩,
        x₃, hx₃_mem, Or.inl hsum3⟩⟩⟩
    | [x₁, x₂, x₃, x₄] =>
      have hx₁_mem : x₁ ∈ validAtomsUpTo d k r s t := hS_mem x₁ (by simp)
      have hx₂_mem : x₂ ∈ validAtomsUpTo d k r s t := hS_mem x₂ (by simp)
      have hx₃_mem : x₃ ∈ validAtomsUpTo d k r s t := hS_mem x₃ (by simp)
      have hx₄_mem : x₄ ∈ validAtomsUpTo d k r s t := hS_mem x₄ (by simp)
      have hx₃_pos : 0 < x₃ := hS_pos x₃ (by simp)
      have hx₄_pos : 0 < x₄ := hS_pos x₄ (by simp)
      have hsum4 : x₁ + x₂ + x₃ + x₄ = r := by simpa [add_assoc] using hS_sum
      have h12 : x₁ ≤ x₂ := (List.pairwise_cons.mp hS_sorted).1 x₂ (by simp)
      have h23 : x₂ ≤ x₃ :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hS_sorted).2).1 x₃ (by simp)
      simp only [isSumLeFourAtoms, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq]
      refine ⟨x₁, hx₁_mem, Or.inr ⟨x₂, hx₂_mem, Or.inr ⟨⟨h12, by omega⟩,
        x₃, hx₃_mem, Or.inr ⟨⟨h23, by omega⟩, x₄, hx₄_mem, hsum4⟩⟩⟩⟩
    | x₁ :: x₂ :: x₃ :: x₄ :: x₅ :: xs =>
      simp only [List.length_cons] at hS_len
      omega
  rw [hfalse] at htrue
  cases htrue

end NonRepEngines

/-! ### 3. Geometric Representation, Non-Representation, and Class-Exhaustion Bridges -/

section GeometricBridges

/-- Converts a 2-generator ideal representation witness into `IsInUnaryRepSet`. -/
theorem isInUnaryRepSet_of_exists_valid_norm_sum {d : ℕ} [NeZero d] (hsf : Squarefree d)
    {s t : ℤ} {I : Ideal (𝓞 (ImagQuadField d))} {k r m : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hI_eq : I = Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf s t})
    (hI_ne : I ≠ ⊥)
    (hprod : I * conjIdeal I = Ideal.span {(k : 𝓞 (ImagQuadField d))})
    (hm : 1 ≤ m)
    (hrep : ∃ a b : Fin m → ℤ,
      (∀ ℓ, IsValidIdealCoord d k s t (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ)) :
    IsInUnaryRepSet d (bundledModelUnaryLattice hI_ne hk hr hprod) := by
  rw [isInUnaryRepSet_def]
  refine ⟨m, hm, ?_⟩
  rw [isRepresentedBy_bundledModelUnaryLattice_orthonormal_iff, hI_eq,
    isRepresentedBy_modelUnaryLattice_orthonormal_iff hsf hk hr]
  exact hrep

/-- Converts `closureReachList = false` into `¬ IsInUnaryRepSet` for `bundledModelUnaryLattice`. -/
theorem not_isInUnaryRepSet_of_closureReach_false {d k R r : ℕ} [NeZero d] (hsf : Squarefree d)
    (hk : 0 < k) (hr : 0 < r) (hr_le : r ≤ R) {s t q u v w : ℤ}
    (hnorm : quadNormInt d s t = (k : ℤ) * q)
    (hbez : u * (k : ℤ) + v * q + w * (if d % 4 = 3 then 2 * s + t else 2 * s) = 1)
    {I : Ideal (𝓞 (ImagQuadField d))}
    (hI_eq : I = Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf s t})
    (hI_ne : I ≠ ⊥)
    (hprod : I * conjIdeal I = Ideal.span {(k : 𝓞 (ImagQuadField d))})
    (hfalse : (closureReachList R (validAtomsUpTo d k R s t))[r]?.getD false = false) :
    ¬ IsInUnaryRepSet d (bundledModelUnaryLattice hI_ne hk hr hprod) := by
  rw [isInUnaryRepSet_def]
  rintro ⟨m, -, hmrep⟩
  rw [isRepresentedBy_bundledModelUnaryLattice_orthonormal_iff, hI_eq,
    isRepresentedBy_modelUnaryLattice_orthonormal_iff hsf hk hr] at hmrep
  obtain ⟨a, b, hvalid, hsum⟩ := hmrep
  exact not_exists_valid_norm_sum_of_closureReach_false hsf hk hnorm hbez hr hr_le hfalse
    m a b hvalid hsum

/-- Converts `isSumLeFourAtoms = false` into non-representability by `I_m` for all `m ≤ 4`. -/
theorem not_isRepresentedBy_le_four_of_check {d k r : ℕ} [NeZero d] (hsf : Squarefree d)
    (hk : 0 < k) (hr : 0 < r) {s t q u v w : ℤ}
    (hnorm : quadNormInt d s t = (k : ℤ) * q)
    (hbez : u * (k : ℤ) + v * q + w * (if d % 4 = 3 then 2 * s + t else 2 * s) = 1)
    {I : Ideal (𝓞 (ImagQuadField d))}
    (hI_eq : I = Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf s t})
    (hI_ne : I ≠ ⊥)
    (hprod : I * conjIdeal I = Ideal.span {(k : 𝓞 (ImagQuadField d))})
    (hfalse : isSumLeFourAtoms (validAtomsUpTo d k r s t) r = false) :
    ∀ m : ℕ, m ≤ 4 →
      ¬ IsRepresentedBy (bundledModelUnaryLattice hI_ne hk hr hprod).hermitian
          (bundledModelUnaryLattice hI_ne hk hr hprod).lattice
          (orthonormalSpace d m) (orthonormalLattice d m) := by
  intro m hm hmrep
  rw [isRepresentedBy_bundledModelUnaryLattice_orthonormal_iff, hI_eq,
    isRepresentedBy_modelUnaryLattice_orthonormal_iff hsf hk hr] at hmrep
  obtain ⟨a, b, hvalid, hsum⟩ := hmrep
  exact not_exists_valid_norm_sum_le_four_of_check hsf hk hnorm hbez hr hfalse m hm a b hvalid hsum

/-- Uniform unary representation bound bridge from a finite list of ideal-class representatives
`𝔘 j` with `𝔘 j * conjIdeal (𝔘 j) = span {k j}` covering `ClassGroup (𝓞 (ImagQuadField d))`. -/
theorem isUniformUnaryBound_of_finite_classes {d h m : ℕ} [NeZero d] (hm : 1 ≤ m)
    (𝔘 : Fin h → Ideal (𝓞 (ImagQuadField d)))
    (k : Fin h → ℕ)
    (h𝔘_ne : ∀ j, 𝔘 j ≠ ⊥)
    (hk_pos : ∀ j, 0 < k j)
    (hprod : ∀ j, 𝔘 j * conjIdeal (𝔘 j) = Ideal.span {((k j : ℕ) : 𝓞 (ImagQuadField d))})
    (hcover : ∀ c : ClassGroup (𝓞 (ImagQuadField d)),
      ∃ j : Fin h, ClassGroup.mk0 ⟨𝔘 j, mem_nonZeroDivisors_iff_ne_zero.mpr (h𝔘_ne j)⟩ = c)
    (hrep : ∀ (j : Fin h) (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet d (bundledModelUnaryLattice (h𝔘_ne j) (hk_pos j) hr (hprod j)) →
      IsRepresentedBy (unarySpace d ((r : ℚ) / (k j : ℚ))) (modelUnaryLattice (𝔘 j))
        (orthonormalSpace d m) (orthonormalLattice d m)) :
    IsUniformUnaryBound d m := by
  rw [isUniformUnaryBound_def]
  refine ⟨hm, fun Λ hΛ_in ↦ ?_⟩
  obtain ⟨j, r, hr, hiso⟩ :=
    exists_isIsometric_modelUnaryLattice 𝔘 h𝔘_ne k hk_pos hprod hcover Λ
  have hmod_in : IsInUnaryRepSet d
      (bundledModelUnaryLattice (h𝔘_ne j) (hk_pos j) hr (hprod j)) := by
    rw [isInUnaryRepSet_def] at hΛ_in ⊢
    rcases hΛ_in with ⟨m₀, hm₀, hrep₀⟩
    refine ⟨m₀, hm₀, ?_⟩
    rw [isRepresentedBy_bundledModelUnaryLattice_orthonormal_iff]
    exact (hiso.isRepresentedBy_iff_left (orthonormalSpace d m₀) (orthonormalLattice d m₀)).mp hrep₀
  exact (hiso.isRepresentedBy_iff_left (orthonormalSpace d m) (orthonormalLattice d m)).mpr
    (hrep j r hr hmod_in)

end GeometricBridges

end Papers.arxiv_2111_10825
