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
# Certified 2D Mesh Lower Bound `1 / 12` on `[0.4, 0.6]`

This module proves `mesh_16_cert`, establishing the certified lower bound `(1 / 12 : ℝ)` for the
two-variable DP elimination expression on `4 / 10 ≤ a₁ ≤ 6 / 10`, `0 < a₂ ≤ a₁`, `a₁ + a₂ ≤ 1`,
by a single `decide +kernel` check over a `20`-scale integer grid under standard Lean axioms.

## Source correspondence

- `editedarxivjune.tex`:
  - Section 4.1 (two-weight threshold `1 / 12` on `[0.4, 0.6]`): `mesh_16_cert`.
-/

public section

namespace Papers.arxiv_2104_10005

private def ia16 (j₁ j₂ M : ℕ) : ℕ :=
  let rad := M * M - (j₁ + 1) * (j₁ + 1) - (j₂ + 1) * (j₂ + 1)
  min (max 40 (ceilRatioInt ((j₂ + 1 : ℕ) : ℤ) 1 rad))
    (max 40 (ceilRatioInt ((M : ℤ) - (j₁ : ℤ) - (j₂ : ℤ)) 1 rad))

private def leafCheck16 (j₁ j₂ M : ℕ) : Bool :=
  let ia := ia16 j₁ j₂ M
  decide ((j₁ + 1) ^ 2 + (j₂ + 1) ^ 2 < M ^ 2) &&
    decide (21846 ≤
      boxTerm2 ia 1 (-1) (-1) j₁ j₂ M +
      boxTerm2 ia 1 (-1) 1 j₁ j₂ M +
      boxTerm2 ia 1 1 (-1) j₁ j₂ M +
      boxTerm2 ia 1 1 1 j₁ j₂ M)

private def prune16 (j₁ j₂ M : ℕ) : Bool :=
  decide (10 * (j₁ + 1) < 4 * M) ||
  decide (6 * M < 10 * j₁) ||
  decide (j₁ < j₂) ||
  decide (M ≤ j₁ + j₂)

private def checkCell16 (j₁ j₂ M : ℕ) : Bool :=
  prune16 j₁ j₂ M || leafCheck16 j₁ j₂ M

private def checkRow16 (j₁ M : ℕ) : Bool :=
  (List.range (j₁ + 1)).all (fun j₂ ↦ checkCell16 j₁ j₂ M)

private def checkGrid16 : Bool :=
  (List.range 5).all (fun k ↦ checkRow16 (k + 7) 20)

private theorem checkGrid16_eq_true : checkGrid16 = true := by
  decide +kernel

private theorem checkCell16_of_grid {j₁ j₂ : ℕ}
    (hj₁_lo : 7 ≤ j₁) (hj₁_hi : j₁ ≤ 11) (hj₂ : j₂ ≤ j₁) :
    checkCell16 j₁ j₂ 20 = true := by
  have hk : j₁ - 7 < 5 := by omega
  have hrow := List.all_eq_true.mp checkGrid16_eq_true (j₁ - 7) (List.mem_range.mpr hk)
  have hj₁_eq : j₁ - 7 + 7 = j₁ := by omega
  rw [hj₁_eq] at hrow
  exact List.all_eq_true.mp hrow j₂ (List.mem_range.mpr (by omega))

private theorem not_prune16_of_mem {j₁ j₂ : ℕ} {a₁ a₂ : ℝ}
    (h4 : 4 / 10 ≤ a₁) (h6 : a₁ ≤ 6 / 10) (ha₂₁ : a₂ ≤ a₁) (h12 : a₁ + a₂ ≤ 1)
    (hj₁_lo : (j₁ : ℝ) / 20 < a₁) (hj₁_hi : a₁ ≤ ((j₁ + 1 : ℕ) : ℝ) / 20)
    (hj₂_lo : (j₂ : ℝ) / 20 < a₂) :
    prune16 j₁ j₂ 20 = false := by
  rw [Bool.eq_false_iff]
  intro hp
  simp only [prune16, Bool.or_eq_true, decide_eq_true_eq] at hp
  rcases hp with ((h1 | h2) | h3) | h4'
  · have : ((j₁ + 1 : ℕ) : ℝ) < 8 := by exact_mod_cast (by omega : j₁ + 1 < 8)
    linarith
  · have : (12 : ℝ) < (j₁ : ℝ) := by exact_mod_cast (by omega : 12 < j₁)
    linarith
  · have : ((j₁ + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast (by omega : j₁ + 1 ≤ j₂)
    linarith
  · have : (20 : ℝ) ≤ (j₁ : ℝ) + (j₂ : ℝ) := by exact_mod_cast (by omega : 20 ≤ j₁ + j₂)
    linarith

private theorem leafCheck16_sound (hRow : TableRowAntitone) (hCol : TableColAntitone)
    {j₁ j₂ : ℕ} {a₁ a₂ : ℝ} (_h12 : a₁ + a₂ ≤ 1)
    (hj₁_lo : (j₁ : ℝ) / 20 < a₁) (hj₁_hi : a₁ ≤ ((j₁ + 1 : ℕ) : ℝ) / 20)
    (hj₂_lo : (j₂ : ℝ) / 20 < a₂) (hj₂_hi : a₂ ≤ ((j₂ + 1 : ℕ) : ℝ) / 20)
    (h01 : 0 ≤ a₁) (h02 : 0 ≤ a₂)
    (hleaf : leafCheck16 j₁ j₂ 20 = true) :
    (1 / 12 : ℝ) ≤ (1 / 4 : ℝ) *
      (dpBound (min a₂ (1 - a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
          ((1 - a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) +
       dpBound (min a₂ (1 - a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
          ((1 - a₁ + a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) +
       dpBound (min a₂ (1 - a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
          ((1 + a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) +
       dpBound (min a₂ (1 - a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
          ((1 + a₁ + a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))) := by
  simp only [leafCheck16, Bool.and_eq_true, decide_eq_true_eq] at hleaf
  rcases hleaf with ⟨hball, hsum⟩
  set rad := 20 * 20 - (j₁ + 1) * (j₁ + 1) - (j₂ + 1) * (j₂ + 1)
  have h40 : 40 ≤ ia16 j₁ j₂ 20 := by
    dsimp only [ia16]
    exact le_min (le_max_left _ _) (le_max_left _ _)
  have hia :
      200 * (min a₂ (1 - a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) ≤ (ia16 j₁ j₂ 20 : ℝ) := by
    have h1 : 200 * (min a₂ (1 - a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) ≤
        (max 40 (ceilRatioInt ((j₂ + 1 : ℕ) : ℤ) 1 rad) : ℝ) := by
      refine ceil_two_hundred_div_sqrt_2d (M := 20) (u₁ := j₁ + 1) (u₂ := j₂ + 1) (c := 1)
        (num := ((j₂ + 1 : ℕ) : ℤ)) (by omega) one_pos hball h01 hj₁_hi h02 hj₂_hi ?_
      have hmin : min a₂ (1 - a₁ - a₂) ≤ a₂ := min_le_left _ _
      have hcast : ((j₂ + 1 : ℕ) : ℝ) / 20 =
          (((j₂ + 1 : ℕ) : ℤ) : ℝ) / ((1 : ℕ) * (20 : ℝ)) := by push_cast; ring
      linarith [hmin, hj₂_hi, hcast]
    have h2 : 200 * (min a₂ (1 - a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) ≤
        (max 40 (ceilRatioInt ((20 : ℤ) - (j₁ : ℤ) - (j₂ : ℤ)) 1 rad) : ℝ) := by
      refine ceil_two_hundred_div_sqrt_2d (M := 20) (u₁ := j₁ + 1) (u₂ := j₂ + 1) (c := 1)
        (num := (20 : ℤ) - (j₁ : ℤ) - (j₂ : ℤ)) (by omega) one_pos hball h01 hj₁_hi h02 hj₂_hi ?_
      have hmin : min a₂ (1 - a₁ - a₂) ≤ 1 - a₁ - a₂ := min_le_right _ _
      push_cast
      linarith
    dsimp only [ia16]
    push_cast
    exact le_min h1 h2
  have ht1 := (boxTerm2_le_dpBound hRow hCol (c0 := 1) (c1 := -1) (c2 := -1)
    (by omega) hball hj₁_lo.le hj₁_hi hj₂_lo.le hj₂_hi h40 hia).2
  have ht2 := (boxTerm2_le_dpBound hRow hCol (c0 := 1) (c1 := -1) (c2 := 1)
    (by omega) hball hj₁_lo.le hj₁_hi hj₂_lo.le hj₂_hi h40 hia).2
  have ht3 := (boxTerm2_le_dpBound hRow hCol (c0 := 1) (c1 := 1) (c2 := -1)
    (by omega) hball hj₁_lo.le hj₁_hi hj₂_lo.le hj₂_hi h40 hia).2
  have ht4 := (boxTerm2_le_dpBound hRow hCol (c0 := 1) (c1 := 1) (c2 := 1)
    (by omega) hball hj₁_lo.le hj₁_hi hj₂_lo.le hj₂_hi h40 hia).2
  have hsumR : (21846 : ℝ) ≤
      (boxTerm2 (ia16 j₁ j₂ 20) 1 (-1) (-1) j₁ j₂ 20 : ℝ) +
      (boxTerm2 (ia16 j₁ j₂ 20) 1 (-1) 1 j₁ j₂ 20 : ℝ) +
      (boxTerm2 (ia16 j₁ j₂ 20) 1 1 (-1) j₁ j₂ 20 : ℝ) +
      (boxTerm2 (ia16 j₁ j₂ 20) 1 1 1 j₁ j₂ 20 : ℝ) := by exact_mod_cast hsum
  have ha_sub : (1 : ℝ) - a₁ - a₂ = ((1 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * a₁ +
      ((-1 : ℤ) : ℝ) * a₂ := by push_cast; ring
  have hb_sub : (1 : ℝ) - a₁ + a₂ = ((1 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * a₁ +
      ((1 : ℤ) : ℝ) * a₂ := by push_cast; ring
  have hc_sub : (1 : ℝ) + a₁ - a₂ = ((1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * a₁ +
      ((-1 : ℤ) : ℝ) * a₂ := by push_cast; ring
  have hd_sub : (1 : ℝ) + a₁ + a₂ = ((1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * a₁ +
      ((1 : ℤ) : ℝ) * a₂ := by push_cast; ring
  rw [← ha_sub] at ht1
  rw [← hb_sub] at ht2
  rw [← hc_sub] at ht3
  rw [← hd_sub] at ht4
  linarith

/-- Certified `1 / 12` lower bound on the two-variable DP sum over `0.4 ≤ a₁ ≤ 0.6`,
`0 < a₂ ≤ a₁`, and `a₁ + a₂ ≤ 1`. -/
theorem mesh_16_cert (hRow : TableRowAntitone) (hCol : TableColAntitone)
    {a₁ a₂ : ℝ} (h4 : 4 / 10 ≤ a₁) (h6 : a₁ ≤ 6 / 10)
    (ha₂0 : 0 < a₂) (ha₂₁ : a₂ ≤ a₁) (h12 : a₁ + a₂ ≤ 1) :
    (1 / 12 : ℝ) ≤ (1 / 4 : ℝ) *
      (dpBound (min a₂ (1 - a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
          ((1 - a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) +
       dpBound (min a₂ (1 - a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
          ((1 - a₁ + a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) +
       dpBound (min a₂ (1 - a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
          ((1 + a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) +
       dpBound (min a₂ (1 - a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
          ((1 + a₁ + a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))) := by
  have ha₁0 : 0 < a₁ := by linarith
  let j₁ := halfOpenIdx 20 a₁
  let j₂ := halfOpenIdx 20 a₂
  have hj₁_mem : (j₁ : ℝ) / 20 < a₁ ∧ a₁ ≤ ((j₁ + 1 : ℕ) : ℝ) / 20 :=
    halfOpenIdx_mem (M := 20) (by omega) ha₁0
  have hj₂_mem : (j₂ : ℝ) / 20 < a₂ ∧ a₂ ≤ ((j₂ + 1 : ℕ) : ℝ) / 20 :=
    halfOpenIdx_mem (M := 20) (by omega) ha₂0
  have hj₂_le : j₂ ≤ j₁ := halfOpenIdx_mono ha₂₁
  have hj₁_lo_nat : 7 ≤ j₁ := by
    by_contra hlt
    push Not at hlt
    have : ((j₁ + 1 : ℕ) : ℝ) ≤ 7 := by exact_mod_cast hlt
    linarith [hj₁_mem.2]
  have hj₁_hi_nat : j₁ ≤ 11 := by
    by_contra hgt
    push Not at hgt
    have : (12 : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast hgt
    linarith [hj₁_mem.1]
  have hcell := checkCell16_of_grid hj₁_lo_nat hj₁_hi_nat hj₂_le
  have hnotp := not_prune16_of_mem h4 h6 ha₂₁ h12 hj₁_mem.1 hj₁_mem.2 hj₂_mem.1
  simp only [checkCell16, hnotp, Bool.false_or] at hcell
  exact leafCheck16_sound hRow hCol h12 hj₁_mem.1 hj₁_mem.2 hj₂_mem.1 hj₂_mem.2
    ha₁0.le ha₂0.le hcell

end Papers.arxiv_2104_10005
