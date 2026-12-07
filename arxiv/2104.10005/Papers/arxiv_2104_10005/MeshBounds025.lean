module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Dvorak, Ohad Klein, "Probability
   Mass of Rademacher Sums Beyond One Standard Deviation", arXiv:2104.10005v4,
   https://arxiv.org/abs/2104.10005, DOI: https://doi.org/10.1137/21m1428212. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10005.DPTableEval

import Papers.arxiv_2104_10005.MeshBoundsAlgebra
import Papers.arxiv_2104_10005.MeshBoundsCommon
import Mathlib.Tactic

/-!
# Certified 3D Mesh Lower Bound `1 / 4` for `a₁ + a₂ + a₃ > 1`

This module proves `mesh_025_cert`, establishing the certified lower bound `(1 / 4 : ℝ)` for the
three-variable DP elimination expression under the Section 4.2 ordering, norm, and exclusion
hypotheses by a `decide +kernel` adaptive 3D dyadic mesh check starting from a `20`-scale grid
under standard Lean axioms.

## Source correspondence

- `editedarxivjune.tex`:
  - Section 4.2 (three-variable mesh exclusion lower bound `1 / 4`):
    `mesh_025_cert`.
-/

public section

namespace Papers.arxiv_2104_10005

private def canUseGap025 (j₁ j₂ j₃ M : ℕ) : Bool :=
  let u₁ := j₁ + 1
  let u₂ := j₂ + 1
  let u₃ := j₃ + 1
  let rad4 : ℤ := (M : ℤ) ^ 2 - (u₁ : ℤ) ^ 2 - (u₂ : ℤ) ^ 2 - 2 * (u₃ : ℤ) ^ 2
  decide (1649 * ((M : ℤ) - (j₁ : ℤ) - (j₂ : ℤ)) ≤ 98 * (M : ℤ)) ||
    (decide (0 < rad4) &&
      decide (40000 * ((M : ℤ) - (j₁ : ℤ) - (j₂ : ℤ)) ^ 2 ≤ 1225 * rad4))

private def ia025 (j₁ j₂ j₃ M : ℕ) : ℕ :=
  let u₁ := j₁ + 1
  let u₂ := j₂ + 1
  let u₃ := j₃ + 1
  let rad := M * M - u₁ * u₁ - u₂ * u₂ - u₃ * u₃
  let ia3 := max 40 (ceilRatioInt (u₃ : ℤ) 1 rad)
  if canUseGap025 j₁ j₂ j₃ M && decide (j₁ + j₃ ≤ M) then
    min ia3 (max 40 (ceilRatioInt ((M : ℤ) - (j₁ : ℤ) - (j₃ : ℤ)) 1 rad))
  else ia3

private def leafCheck025 (j₁ j₂ j₃ M : ℕ) : Bool :=
  let ia := ia025 j₁ j₂ j₃ M
  decide ((j₁ + 1) ^ 2 + (j₂ + 1) ^ 2 + (j₃ + 1) ^ 2 < M ^ 2) &&
    decide (16384 ≤
      boxTerm3 ia 1 (-1) (-1) 1 j₁ j₂ j₃ M +
      boxTerm3 ia 1 (-1) 1 (-1) j₁ j₂ j₃ M +
      boxTerm3 ia 1 1 (-1) (-1) j₁ j₂ j₃ M)

private def prune025 (j₁ j₂ j₃ M : ℕ) : Bool :=
  decide (7 * M < 10 * j₁) ||
  decide (j₁ < j₂) ||
  decide (j₂ < j₃) ||
  decide (M ≤ j₁ + j₂) ||
  decide (j₁ + j₂ + j₃ + 3 ≤ M) ||
  decide (M * M ≤ j₁ * j₁ + j₂ * j₂ + j₃ * j₃)

private def checkBox025 : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, j₁, j₂, j₃, M =>
    prune025 j₁ j₂ j₃ M ||
    leafCheck025 j₁ j₂ j₃ M ||
    (checkBox025 fuel (2 * j₁) (2 * j₂) (2 * j₃) (2 * M) &&
     checkBox025 fuel (2 * j₁) (2 * j₂) (2 * j₃ + 1) (2 * M) &&
     checkBox025 fuel (2 * j₁) (2 * j₂ + 1) (2 * j₃) (2 * M) &&
     checkBox025 fuel (2 * j₁) (2 * j₂ + 1) (2 * j₃ + 1) (2 * M) &&
     checkBox025 fuel (2 * j₁ + 1) (2 * j₂) (2 * j₃) (2 * M) &&
     checkBox025 fuel (2 * j₁ + 1) (2 * j₂) (2 * j₃ + 1) (2 * M) &&
     checkBox025 fuel (2 * j₁ + 1) (2 * j₂ + 1) (2 * j₃) (2 * M) &&
     checkBox025 fuel (2 * j₁ + 1) (2 * j₂ + 1) (2 * j₃ + 1) (2 * M))

private def checkSlice025 (j₁ j₂ M : ℕ) : Bool :=
  (List.range (j₂ + 1)).all (fun j₃ ↦ checkBox025 2 j₁ j₂ j₃ M)

private def checkRow025 (j₁ M : ℕ) : Bool :=
  (List.range (j₁ + 1)).all (fun j₂ ↦ checkSlice025 j₁ j₂ M)

private def checkGrid025 : Bool :=
  (List.range 15).all (fun j₁ ↦ checkRow025 j₁ 20)

private theorem checkGrid025_eq_true : checkGrid025 = true := by
  decide +kernel

private theorem checkBox025_of_grid {j₁ j₂ j₃ : ℕ}
    (hj₁ : j₁ ≤ 14) (hj₂ : j₂ ≤ j₁) (hj₃ : j₃ ≤ j₂) :
    checkBox025 2 j₁ j₂ j₃ 20 = true := by
  have hrow := List.all_eq_true.mp checkGrid025_eq_true j₁ (List.mem_range.mpr (by omega))
  have hslice := List.all_eq_true.mp hrow j₂ (List.mem_range.mpr (by omega))
  exact List.all_eq_true.mp hslice j₃ (List.mem_range.mpr (by omega))

private theorem not_prune025_of_mem {j₁ j₂ j₃ M : ℕ} {a₁ a₂ a₃ a₄ : ℝ} (hM : 0 < M)
    (ha₄ : 0 < a₄) (ha₃₂ : a₃ ≤ a₂) (ha₂₁ : a₂ ≤ a₁) (ha₁ : a₁ ≤ 7 / 10)
    (h12 : a₁ + a₂ < 1) (h123 : 1 < a₁ + a₂ + a₃) (hsum4 : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 ≤ 1)
    (hj₁_lo : (j₁ : ℝ) / M < a₁) (hj₁_hi : a₁ ≤ ((j₁ + 1 : ℕ) : ℝ) / M)
    (hj₂_lo : (j₂ : ℝ) / M < a₂) (hj₂_hi : a₂ ≤ ((j₂ + 1 : ℕ) : ℝ) / M)
    (hj₃_lo : (j₃ : ℝ) / M < a₃) (hj₃_hi : a₃ ≤ ((j₃ + 1 : ℕ) : ℝ) / M) :
    prune025 j₁ j₂ j₃ M = false := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [Bool.eq_false_iff]
  intro hp
  simp only [prune025, Bool.or_eq_true, decide_eq_true_eq] at hp
  rcases hp with ((((h1 | h2) | h3) | h4) | h5) | h6
  · have hlt : (7 / 10 : ℝ) < (j₁ : ℝ) / M := by
      have : 7 * (M : ℝ) < 10 * (j₁ : ℝ) := by exact_mod_cast h1
      rw [div_lt_div_iff₀ (by norm_num) hMR]
      linarith
    linarith
  · have hle : ((j₁ + 1 : ℕ) : ℝ) / M ≤ (j₂ : ℝ) / M := by
      have : ((j₁ + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast (by omega : j₁ + 1 ≤ j₂)
      exact div_le_div_of_nonneg_right this hMR.le
    linarith
  · have hle : ((j₂ + 1 : ℕ) : ℝ) / M ≤ (j₃ : ℝ) / M := by
      have : ((j₂ + 1 : ℕ) : ℝ) ≤ (j₃ : ℝ) := by exact_mod_cast (by omega : j₂ + 1 ≤ j₃)
      exact div_le_div_of_nonneg_right this hMR.le
    linarith
  · have hle : (1 : ℝ) ≤ (j₁ : ℝ) / M + (j₂ : ℝ) / M := by
      have : (M : ℝ) ≤ (j₁ : ℝ) + (j₂ : ℝ) := by exact_mod_cast h4
      rw [← add_div, one_le_div hMR]
      exact this
    linarith
  · have hle : ((j₁ + 1 : ℕ) : ℝ) / M + ((j₂ + 1 : ℕ) : ℝ) / M + ((j₃ + 1 : ℕ) : ℝ) / M ≤ 1 := by
      have hsum : ((j₁ + 1 : ℕ) : ℝ) + ((j₂ + 1 : ℕ) : ℝ) + ((j₃ + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (by omega : j₁ + 1 + (j₂ + 1) + (j₃ + 1) ≤ M)
      rw [← add_div, ← add_div, div_le_one hMR]
      exact hsum
    linarith
  · have hcast : (M : ℝ) ^ 2 ≤ (j₁ : ℝ) ^ 2 + (j₂ : ℝ) ^ 2 + (j₃ : ℝ) ^ 2 := by
      exact_mod_cast (by simpa only [sq] using h6)
    have hdiv : (1 : ℝ) ≤ ((j₁ : ℝ) / M) ^ 2 + ((j₂ : ℝ) / M) ^ 2 + ((j₃ : ℝ) / M) ^ 2 := by
      rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, one_le_div (pow_pos hMR 2)]
      exact hcast
    have hsq1 : ((j₁ : ℝ) / M) ^ 2 < a₁ ^ 2 := by
      nlinarith [div_nonneg (Nat.cast_nonneg j₁) hMR.le]
    have hsq2 : ((j₂ : ℝ) / M) ^ 2 < a₂ ^ 2 := by
      nlinarith [div_nonneg (Nat.cast_nonneg j₂) hMR.le]
    have hsq3 : ((j₃ : ℝ) / M) ^ 2 < a₃ ^ 2 := by
      nlinarith [div_nonneg (Nat.cast_nonneg j₃) hMR.le]
    have ha4sq : 0 < a₄ ^ 2 := sq_pos_of_pos ha₄
    linarith

private theorem leafCheck025_sound (hRow : TableRowAntitone) (hCol : TableColAntitone)
    {j₁ j₂ j₃ M : ℕ} {a₁ a₂ a₃ a₄ : ℝ} (hM : 0 < M)
    (ha₄ : 0 < a₄) (ha₄₃ : a₄ ≤ a₃) (ha₃₂ : a₃ ≤ a₂) (ha₂₁ : a₂ ≤ a₁) (h12 : a₁ + a₂ < 1)
    (hexcl : ¬ (1 - a₁ - a₃ ≤ a₄ ∧
      ((a₄ ≤ a₁ + a₂ + a₃ - 1 ∨ 1 - a₁ - a₂ + a₃ ≤ a₄) ∨
        max (1 - a₁ - a₂ + a₃ - a₄) (a₄ - (a₁ + a₂ + a₃ - 1)) ≤
          (35 / 100 : ℝ) * Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 - a₄ ^ 2))))
    (hj₁_lo : (j₁ : ℝ) / M < a₁) (hj₁_hi : a₁ ≤ ((j₁ + 1 : ℕ) : ℝ) / M)
    (hj₂_lo : (j₂ : ℝ) / M < a₂) (hj₂_hi : a₂ ≤ ((j₂ + 1 : ℕ) : ℝ) / M)
    (hj₃_lo : (j₃ : ℝ) / M < a₃) (hj₃_hi : a₃ ≤ ((j₃ + 1 : ℕ) : ℝ) / M)
    (h01 : 0 ≤ a₁) (h02 : 0 ≤ a₂) (h03 : 0 ≤ a₃)
    (hleaf : leafCheck025 j₁ j₂ j₃ M = true) :
    (1 / 4 : ℝ) ≤
      dpBound (a₄ / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2))
        ((1 - a₁ - a₂ + a₃) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2)) +
      dpBound (a₄ / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2))
        ((1 - a₁ + a₂ - a₃) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2)) +
      dpBound (a₄ / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2))
        ((1 + a₁ - a₂ - a₃) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2)) := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  simp only [leafCheck025, Bool.and_eq_true, decide_eq_true_eq] at hleaf
  rcases hleaf with ⟨hball, hsum⟩
  set rad := M * M - (j₁ + 1) * (j₁ + 1) - (j₂ + 1) * (j₂ + 1) - (j₃ + 1) * (j₃ + 1)
  let ia3 := max 40 (ceilRatioInt ((j₃ + 1 : ℕ) : ℤ) 1 rad)
  have hia3 : 200 * (a₄ / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2)) ≤ (ia3 : ℝ) := by
    dsimp only [ia3, rad]
    push_cast
    refine ceil_two_hundred_div_sqrt_3d (M := M) (u₁ := j₁ + 1) (u₂ := j₂ + 1) (u₃ := j₃ + 1)
      (c := 1) (num := ((j₃ + 1 : ℕ) : ℤ)) (α := a₄) hM one_pos hball
      h01 hj₁_hi h02 hj₂_hi h03 hj₃_hi ?_
    have hcast : ((j₃ + 1 : ℕ) : ℝ) / M =
        (((j₃ + 1 : ℕ) : ℤ) : ℝ) / ((1 : ℕ) * (M : ℝ)) := by push_cast; ring
    linarith [ha₄₃, hj₃_hi, hcast]
  have h40 : 40 ≤ ia025 j₁ j₂ j₃ M := by
    dsimp only [ia025]
    split_ifs
    · exact le_min (le_max_left _ _) (le_max_left _ _)
    · exact le_max_left _ _
  have hia : 200 * (a₄ / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2)) ≤ (ia025 j₁ j₂ j₃ M : ℝ) := by
    dsimp only [ia025]
    split_ifs with huse
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at huse
      rcases huse with ⟨hgap_b, _h13⟩
      have ha4_lt : a₄ < 1 - a₁ - a₃ := by
        simp only [canUseGap025, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hgap_b
        rcases hgap_b with hsmall | ⟨hrad4_pos, hbox_int⟩
        · have hgap_r : 1 - a₁ - a₂ ≤ 98 / 1649 := by
            have hcast : 1649 * ((M : ℝ) - (j₁ : ℝ) - (j₂ : ℝ)) ≤ 98 * (M : ℝ) := by
              exact_mod_cast hsmall
            have hdiv : ((M : ℝ) - (j₁ : ℝ) - (j₂ : ℝ)) / M ≤ 98 / 1649 := by
              rw [div_le_div_iff₀ hMR (by norm_num)]
              linarith
            have hleft : 1 - a₁ - a₂ ≤ ((M : ℝ) - (j₁ : ℝ) - (j₂ : ℝ)) / M := by
              have : ((M : ℝ) - (j₁ : ℝ) - (j₂ : ℝ)) / M =
                  1 - (j₁ : ℝ) / M - (j₂ : ℝ) / M := by
                field_simp [hMR.ne']
              linarith
            exact hleft.trans hdiv
          exact a4_lt_one_sub_of_small_gap ha₄ ha₄₃ ha₃₂ ha₂₁ h12 hexcl hgap_r
        · have hu_nat : (j₁ + 1) ^ 2 + (j₂ + 1) ^ 2 + 2 * (j₃ + 1) ^ 2 ≤ M ^ 2 := by
            have hleZ : ((j₁ + 1 : ℕ) : ℤ) ^ 2 + ((j₂ + 1 : ℕ) : ℤ) ^ 2 +
                2 * ((j₃ + 1 : ℕ) : ℤ) ^ 2 ≤ (M : ℤ) ^ 2 := by linarith
            exact_mod_cast hleZ
          have hgap_int : 40000 * ((M : ℤ) - j₁ - j₂) ^ 2 ≤
              1225 * ((M : ℤ) ^ 2 - (j₁ + 1 : ℕ) ^ 2 - (j₂ + 1 : ℕ) ^ 2 -
                2 * (j₃ + 1 : ℕ) ^ 2) := by
            simpa using hbox_int
          have hbox_r := box3_gap_le_of_int hM hu_nat hgap_int
          have hu_real : (((j₁ + 1 : ℕ) : ℝ) / M) ^ 2 + (((j₂ + 1 : ℕ) : ℝ) / M) ^ 2 +
              2 * (((j₃ + 1 : ℕ) : ℝ) / M) ^ 2 ≤ 1 := by
            have hcast : ((j₁ + 1 : ℕ) : ℝ) ^ 2 + ((j₂ + 1 : ℕ) : ℝ) ^ 2 +
                2 * ((j₃ + 1 : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by exact_mod_cast hu_nat
            rw [div_pow, div_pow, div_pow, mul_div_assoc', ← add_div, ← add_div,
              div_le_one (pow_pos hMR 2)]
            exact hcast
          exact a4_lt_one_sub_of_box3_bound ha₄ ha₄₃ ha₃₂ ha₂₁
            hj₁_lo.le hj₁_hi hj₂_lo.le hj₂_hi hj₃_hi hu_real hexcl hbox_r
      have hia_gap : 200 * (a₄ / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2)) ≤
          (max 40 (ceilRatioInt ((M : ℤ) - (j₁ : ℤ) - (j₃ : ℤ)) 1 rad) : ℝ) := by
        refine ceil_two_hundred_div_sqrt_3d (M := M) (u₁ := j₁ + 1) (u₂ := j₂ + 1) (u₃ := j₃ + 1)
          (c := 1) (num := (M : ℤ) - (j₁ : ℤ) - (j₃ : ℤ)) (α := a₄) hM one_pos hball
          h01 hj₁_hi h02 hj₂_hi h03 hj₃_hi ?_
        push_cast
        have hdiv : ((M : ℝ) - (j₁ : ℝ) - (j₃ : ℝ)) / ((1 : ℝ) * (M : ℝ)) =
            1 - (j₁ : ℝ) / M - (j₃ : ℝ) / M := by
          field_simp [hMR.ne']
        linarith
      dsimp only [ia3, rad] at hia3 ⊢
      push_cast at hia3 ⊢
      exact le_min hia3 hia_gap
    · exact hia3
  have ht1 := (boxTerm3_le_dpBound hRow hCol (c0 := 1) (c1 := -1) (c2 := -1) (c3 := 1)
    hM hball hj₁_lo.le hj₁_hi hj₂_lo.le hj₂_hi hj₃_lo.le hj₃_hi h40 hia).2
  have ht2 := (boxTerm3_le_dpBound hRow hCol (c0 := 1) (c1 := -1) (c2 := 1) (c3 := -1)
    hM hball hj₁_lo.le hj₁_hi hj₂_lo.le hj₂_hi hj₃_lo.le hj₃_hi h40 hia).2
  have ht3 := (boxTerm3_le_dpBound hRow hCol (c0 := 1) (c1 := 1) (c2 := -1) (c3 := -1)
    hM hball hj₁_lo.le hj₁_hi hj₂_lo.le hj₂_hi hj₃_lo.le hj₃_hi h40 hia).2
  have hsumR : (16384 : ℝ) ≤
      (boxTerm3 (ia025 j₁ j₂ j₃ M) 1 (-1) (-1) 1 j₁ j₂ j₃ M : ℝ) +
      (boxTerm3 (ia025 j₁ j₂ j₃ M) 1 (-1) 1 (-1) j₁ j₂ j₃ M : ℝ) +
      (boxTerm3 (ia025 j₁ j₂ j₃ M) 1 1 (-1) (-1) j₁ j₂ j₃ M : ℝ) := by exact_mod_cast hsum
  have ha_sub : (1 : ℝ) - a₁ - a₂ + a₃ =
      ((1 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * a₁ + ((-1 : ℤ) : ℝ) * a₂ + ((1 : ℤ) : ℝ) * a₃ := by
    push_cast; ring
  have hb_sub : (1 : ℝ) - a₁ + a₂ - a₃ =
      ((1 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * a₁ + ((1 : ℤ) : ℝ) * a₂ + ((-1 : ℤ) : ℝ) * a₃ := by
    push_cast; ring
  have hc_sub : (1 : ℝ) + a₁ - a₂ - a₃ =
      ((1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * a₁ + ((-1 : ℤ) : ℝ) * a₂ + ((-1 : ℤ) : ℝ) * a₃ := by
    push_cast; ring
  rw [← ha_sub] at ht1
  rw [← hb_sub] at ht2
  rw [← hc_sub] at ht3
  linarith

private theorem checkBox025_sound (hRow : TableRowAntitone) (hCol : TableColAntitone) :
    ∀ fuel j₁ j₂ j₃ M, 0 < M → checkBox025 fuel j₁ j₂ j₃ M = true →
      ∀ {a₁ a₂ a₃ a₄ : ℝ}, 0 < a₄ → a₄ ≤ a₃ → a₃ ≤ a₂ → a₂ ≤ a₁ → a₁ ≤ 7 / 10 →
      a₁ + a₂ < 1 → 1 < a₁ + a₂ + a₃ → a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 ≤ 1 →
      ¬ (1 - a₁ - a₃ ≤ a₄ ∧
        ((a₄ ≤ a₁ + a₂ + a₃ - 1 ∨ 1 - a₁ - a₂ + a₃ ≤ a₄) ∨
          max (1 - a₁ - a₂ + a₃ - a₄) (a₄ - (a₁ + a₂ + a₃ - 1)) ≤
            (35 / 100 : ℝ) * Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 - a₄ ^ 2))) →
      (j₁ : ℝ) / M < a₁ → a₁ ≤ ((j₁ + 1 : ℕ) : ℝ) / M →
      (j₂ : ℝ) / M < a₂ → a₂ ≤ ((j₂ + 1 : ℕ) : ℝ) / M →
      (j₃ : ℝ) / M < a₃ → a₃ ≤ ((j₃ + 1 : ℕ) : ℝ) / M →
      (1 / 4 : ℝ) ≤
        dpBound (a₄ / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2))
          ((1 - a₁ - a₂ + a₃) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2)) +
        dpBound (a₄ / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2))
          ((1 - a₁ + a₂ - a₃) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2)) +
        dpBound (a₄ / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2))
          ((1 + a₁ - a₂ - a₃) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2))
  | 0, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
      simp [checkBox025] at hchk
  | fuel + 1, j₁, j₂, j₃, M, hM, hchk, a₁, a₂, a₃, a₄, ha₄, ha₄₃, ha₃₂, ha₂₁, ha₁,
      h12, h123, hsum4, hexcl, hj₁_lo, hj₁_hi, hj₂_lo, hj₂_hi, hj₃_lo, hj₃_hi => by
    have hnotp := not_prune025_of_mem hM ha₄ ha₃₂ ha₂₁ ha₁ h12 h123 hsum4
      hj₁_lo hj₁_hi hj₂_lo hj₂_hi hj₃_lo hj₃_hi
    simp only [checkBox025, hnotp, Bool.false_or] at hchk
    cases hleaf : leafCheck025 j₁ j₂ j₃ M with
    | true =>
      have h03 : 0 ≤ a₃ := le_trans ha₄.le ha₄₃
      have h02 : 0 ≤ a₂ := le_trans h03 ha₃₂
      have h01 : 0 ≤ a₁ := le_trans h02 ha₂₁
      exact leafCheck025_sound hRow hCol hM ha₄ ha₄₃ ha₃₂ ha₂₁ h12 hexcl
        hj₁_lo hj₁_hi hj₂_lo hj₂_hi hj₃_lo hj₃_hi h01 h02 h03 hleaf
    | false =>
      simp only [hleaf, Bool.false_or, Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨⟨h000, h001⟩, h010⟩, h011⟩, h100⟩, h101⟩, h110⟩, h111⟩
      have h2M : 0 < 2 * M := by omega
      rcases halfOpen_subdivide hM hj₁_lo hj₁_hi with ⟨hx0_lo, hx0_hi⟩ | ⟨hx1_lo, hx1_hi⟩ <;>
        rcases halfOpen_subdivide hM hj₂_lo hj₂_hi with ⟨hy0_lo, hy0_hi⟩ | ⟨hy1_lo, hy1_hi⟩ <;>
        rcases halfOpen_subdivide hM hj₃_lo hj₃_hi with ⟨hz0_lo, hz0_hi⟩ | ⟨hz1_lo, hz1_hi⟩
      · exact checkBox025_sound hRow hCol fuel (2 * j₁) (2 * j₂) (2 * j₃) (2 * M) h2M h000
          ha₄ ha₄₃ ha₃₂ ha₂₁ ha₁ h12 h123 hsum4 hexcl hx0_lo hx0_hi hy0_lo hy0_hi hz0_lo hz0_hi
      · exact checkBox025_sound hRow hCol fuel (2 * j₁) (2 * j₂) (2 * j₃ + 1) (2 * M) h2M h001
          ha₄ ha₄₃ ha₃₂ ha₂₁ ha₁ h12 h123 hsum4 hexcl hx0_lo hx0_hi hy0_lo hy0_hi hz1_lo
          (by simpa only [Nat.add_assoc] using hz1_hi)
      · exact checkBox025_sound hRow hCol fuel (2 * j₁) (2 * j₂ + 1) (2 * j₃) (2 * M) h2M h010
          ha₄ ha₄₃ ha₃₂ ha₂₁ ha₁ h12 h123 hsum4 hexcl hx0_lo hx0_hi hy1_lo
          (by simpa only [Nat.add_assoc] using hy1_hi) hz0_lo hz0_hi
      · exact checkBox025_sound hRow hCol fuel (2 * j₁) (2 * j₂ + 1) (2 * j₃ + 1) (2 * M) h2M
          h011 ha₄ ha₄₃ ha₃₂ ha₂₁ ha₁ h12 h123 hsum4 hexcl hx0_lo hx0_hi hy1_lo
          (by simpa only [Nat.add_assoc] using hy1_hi) hz1_lo
          (by simpa only [Nat.add_assoc] using hz1_hi)
      · exact checkBox025_sound hRow hCol fuel (2 * j₁ + 1) (2 * j₂) (2 * j₃) (2 * M) h2M h100
          ha₄ ha₄₃ ha₃₂ ha₂₁ ha₁ h12 h123 hsum4 hexcl hx1_lo
          (by simpa only [Nat.add_assoc] using hx1_hi) hy0_lo hy0_hi hz0_lo hz0_hi
      · exact checkBox025_sound hRow hCol fuel (2 * j₁ + 1) (2 * j₂) (2 * j₃ + 1) (2 * M) h2M
          h101 ha₄ ha₄₃ ha₃₂ ha₂₁ ha₁ h12 h123 hsum4 hexcl hx1_lo
          (by simpa only [Nat.add_assoc] using hx1_hi) hy0_lo hy0_hi hz1_lo
          (by simpa only [Nat.add_assoc] using hz1_hi)
      · exact checkBox025_sound hRow hCol fuel (2 * j₁ + 1) (2 * j₂ + 1) (2 * j₃) (2 * M) h2M
          h110 ha₄ ha₄₃ ha₃₂ ha₂₁ ha₁ h12 h123 hsum4 hexcl hx1_lo
          (by simpa only [Nat.add_assoc] using hx1_hi) hy1_lo
          (by simpa only [Nat.add_assoc] using hy1_hi) hz0_lo hz0_hi
      · exact checkBox025_sound hRow hCol fuel (2 * j₁ + 1) (2 * j₂ + 1) (2 * j₃ + 1) (2 * M) h2M
          h111 ha₄ ha₄₃ ha₃₂ ha₂₁ ha₁ h12 h123 hsum4 hexcl hx1_lo
          (by simpa only [Nat.add_assoc] using hx1_hi) hy1_lo
          (by simpa only [Nat.add_assoc] using hy1_hi) hz1_lo
          (by simpa only [Nat.add_assoc] using hz1_hi)

/-- Certified `1 / 4` lower bound on the three-variable DP sum under the Section 4.2 ordering,
norm, and exclusion hypotheses. -/
theorem mesh_025_cert (hRow : TableRowAntitone) (hCol : TableColAntitone)
    {a₁ a₂ a₃ a₄ : ℝ} (ha₄ : 0 < a₄) (ha₄₃ : a₄ ≤ a₃) (ha₃₂ : a₃ ≤ a₂)
    (ha₂₁ : a₂ ≤ a₁) (ha₁ : a₁ ≤ 7 / 10) (h12 : a₁ + a₂ < 1)
    (h123 : 1 < a₁ + a₂ + a₃) (hsum4 : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 ≤ 1)
    (hexcl : ¬ (1 - a₁ - a₃ ≤ a₄ ∧
      ((a₄ ≤ a₁ + a₂ + a₃ - 1 ∨ 1 - a₁ - a₂ + a₃ ≤ a₄) ∨
        max (1 - a₁ - a₂ + a₃ - a₄) (a₄ - (a₁ + a₂ + a₃ - 1)) ≤
          (35 / 100 : ℝ) * Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 - a₄ ^ 2)))) :
    (1 / 4 : ℝ) ≤
      dpBound (a₄ / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2))
        ((1 - a₁ - a₂ + a₃) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2)) +
      dpBound (a₄ / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2))
        ((1 - a₁ + a₂ - a₃) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2)) +
      dpBound (a₄ / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2))
        ((1 + a₁ - a₂ - a₃) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2)) := by
  have ha₃0 : 0 < a₃ := lt_of_lt_of_le ha₄ ha₄₃
  have ha₂0 : 0 < a₂ := lt_of_lt_of_le ha₃0 ha₃₂
  have ha₁0 : 0 < a₁ := lt_of_lt_of_le ha₂0 ha₂₁
  let j₁ := halfOpenIdx 20 a₁
  let j₂ := halfOpenIdx 20 a₂
  let j₃ := halfOpenIdx 20 a₃
  have hj₁_mem : (j₁ : ℝ) / 20 < a₁ ∧ a₁ ≤ ((j₁ + 1 : ℕ) : ℝ) / 20 :=
    halfOpenIdx_mem (M := 20) (by omega) ha₁0
  have hj₂_mem : (j₂ : ℝ) / 20 < a₂ ∧ a₂ ≤ ((j₂ + 1 : ℕ) : ℝ) / 20 :=
    halfOpenIdx_mem (M := 20) (by omega) ha₂0
  have hj₃_mem : (j₃ : ℝ) / 20 < a₃ ∧ a₃ ≤ ((j₃ + 1 : ℕ) : ℝ) / 20 :=
    halfOpenIdx_mem (M := 20) (by omega) ha₃0
  have hj₂_le : j₂ ≤ j₁ := halfOpenIdx_mono ha₂₁
  have hj₃_le : j₃ ≤ j₂ := halfOpenIdx_mono ha₃₂
  have hj₁_hi_nat : j₁ ≤ 14 := by
    by_contra hgt
    push Not at hgt
    have : (14 : ℝ) < (j₁ : ℝ) := by exact_mod_cast hgt
    linarith [hj₁_mem.1]
  exact checkBox025_sound hRow hCol 2 j₁ j₂ j₃ 20 (by omega)
    (checkBox025_of_grid hj₁_hi_nat hj₂_le hj₃_le)
    ha₄ ha₄₃ ha₃₂ ha₂₁ ha₁ h12 h123 hsum4 hexcl
    hj₁_mem.1 hj₁_mem.2 hj₂_mem.1 hj₂_mem.2 hj₃_mem.1 hj₃_mem.2

end Papers.arxiv_2104_10005
