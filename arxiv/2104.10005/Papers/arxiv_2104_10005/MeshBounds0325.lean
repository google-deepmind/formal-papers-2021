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
# Certified 2D Mesh Lower Bound `3 / 32` on `[0.3, 0.7]`

This module proves `mesh_0325_cert`, establishing the certified lower bound `(3 / 32 : ℝ)` for the
two-variable DP elimination expression on `3 / 10 ≤ a₁ ≤ 7 / 10`, `0 < a₂ ≤ a₁`, `a₁ + a₂ ≤ 1`,
by a `decide +kernel` adaptive dyadic mesh check starting from a `20`-scale grid under standard
Lean axioms.

## Source correspondence

- `editedarxivjune.tex`:
  - Section 4.1 (two-weight threshold `3 / 32` on `[0.3, 0.7]`):
    `mesh_0325_cert`.
-/

public section

namespace Papers.arxiv_2104_10005

private def ia0325 (j₁ j₂ M : ℕ) : ℕ :=
  let rad := M * M - (j₁ + 1) * (j₁ + 1) - (j₂ + 1) * (j₂ + 1)
  min (max 40 (ceilRatioInt ((M : ℤ) - (j₁ : ℤ) - (j₂ : ℤ)) 1 rad))
    (min (max 40 (ceilRatioInt ((j₂ + 1 : ℕ) : ℤ) 1 rad))
      (max 40 (ceilRatioInt (13 * (M : ℤ)) 40 rad)))

private def leafCheck0325 (j₁ j₂ M : ℕ) : Bool :=
  let ia := ia0325 j₁ j₂ M
  decide ((j₁ + 1) ^ 2 + (j₂ + 1) ^ 2 < M ^ 2) &&
    decide (24576 ≤
      boxTerm2 ia 1 (-1) (-1) j₁ j₂ M +
      boxTerm2 ia 1 (-1) 1 j₁ j₂ M +
      boxTerm2 ia 1 1 (-1) j₁ j₂ M +
      boxTerm2 ia 1 1 1 j₁ j₂ M)

private def prune0325 (j₁ j₂ M : ℕ) : Bool :=
  decide (10 * (j₁ + 1) < 3 * M) ||
  decide (7 * M < 10 * j₁) ||
  decide (j₁ < j₂) ||
  decide (M ≤ j₁ + j₂)

private def checkBox0325 : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, j₁, j₂, M =>
    prune0325 j₁ j₂ M ||
    leafCheck0325 j₁ j₂ M ||
    (checkBox0325 fuel (2 * j₁) (2 * j₂) (2 * M) &&
     checkBox0325 fuel (2 * j₁) (2 * j₂ + 1) (2 * M) &&
     checkBox0325 fuel (2 * j₁ + 1) (2 * j₂) (2 * M) &&
     checkBox0325 fuel (2 * j₁ + 1) (2 * j₂ + 1) (2 * M))

private def checkRow0325 (j₁ M : ℕ) : Bool :=
  (List.range (j₁ + 1)).all (fun j₂ ↦ checkBox0325 9 j₁ j₂ M)

private def checkGrid0325 : Bool :=
  (List.range 9).all (fun k ↦ checkRow0325 (k + 5) 20)

private theorem checkGrid0325_eq_true : checkGrid0325 = true := by
  decide +kernel

private theorem checkBox0325_of_grid {j₁ j₂ : ℕ}
    (hj₁_lo : 5 ≤ j₁) (hj₁_hi : j₁ ≤ 13) (hj₂ : j₂ ≤ j₁) :
    checkBox0325 9 j₁ j₂ 20 = true := by
  have hk : j₁ - 5 < 9 := by omega
  have hrow := List.all_eq_true.mp checkGrid0325_eq_true (j₁ - 5) (List.mem_range.mpr hk)
  have hj₁_eq : j₁ - 5 + 5 = j₁ := by omega
  rw [hj₁_eq] at hrow
  exact List.all_eq_true.mp hrow j₂ (List.mem_range.mpr (by omega))

private theorem not_prune0325_of_mem {j₁ j₂ M : ℕ} {a₁ a₂ : ℝ} (hM : 0 < M)
    (h3 : 3 / 10 ≤ a₁) (h7 : a₁ ≤ 7 / 10) (ha₂₁ : a₂ ≤ a₁) (h12 : a₁ + a₂ ≤ 1)
    (hj₁_lo : (j₁ : ℝ) / M < a₁) (hj₁_hi : a₁ ≤ ((j₁ + 1 : ℕ) : ℝ) / M)
    (hj₂_lo : (j₂ : ℝ) / M < a₂) :
    prune0325 j₁ j₂ M = false := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [Bool.eq_false_iff]
  intro hp
  simp only [prune0325, Bool.or_eq_true, decide_eq_true_eq] at hp
  rcases hp with ((h1 | h2) | h3') | h4'
  · have hlt : ((j₁ + 1 : ℕ) : ℝ) / M < 3 / 10 := by
      have : 10 * ((j₁ + 1 : ℕ) : ℝ) < 3 * (M : ℝ) := by exact_mod_cast h1
      rw [div_lt_div_iff₀ hMR (by norm_num)]
      linarith
    linarith
  · have hlt : (7 / 10 : ℝ) < (j₁ : ℝ) / M := by
      have : 7 * (M : ℝ) < 10 * (j₁ : ℝ) := by exact_mod_cast h2
      rw [div_lt_div_iff₀ (by norm_num) hMR]
      linarith
    linarith
  · have hle : ((j₁ + 1 : ℕ) : ℝ) / M ≤ (j₂ : ℝ) / M := by
      have : ((j₁ + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast (by omega : j₁ + 1 ≤ j₂)
      exact div_le_div_of_nonneg_right this hMR.le
    linarith
  · have hle : (1 : ℝ) ≤ (j₁ : ℝ) / M + (j₂ : ℝ) / M := by
      have : (M : ℝ) ≤ (j₁ : ℝ) + (j₂ : ℝ) := by exact_mod_cast h4'
      rw [← add_div, one_le_div hMR]
      exact this
    linarith

private theorem leafCheck0325_sound (hRow : TableRowAntitone) (hCol : TableColAntitone)
    {j₁ j₂ M : ℕ} {a₁ a₂ : ℝ} (hM : 0 < M) (_h12 : a₁ + a₂ ≤ 1)
    (hj₁_lo : (j₁ : ℝ) / M < a₁) (hj₁_hi : a₁ ≤ ((j₁ + 1 : ℕ) : ℝ) / M)
    (hj₂_lo : (j₂ : ℝ) / M < a₂) (hj₂_hi : a₂ ≤ ((j₂ + 1 : ℕ) : ℝ) / M)
    (h01 : 0 ≤ a₁) (h02 : 0 ≤ a₂)
    (hleaf : leafCheck0325 j₁ j₂ M = true) :
    (3 / 32 : ℝ) ≤ (1 / 4 : ℝ) *
      (dpBound (min (1 - a₁ - a₂) (min a₂ (325 / 1000)) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
          ((1 - a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) +
       dpBound (min (1 - a₁ - a₂) (min a₂ (325 / 1000)) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
          ((1 - a₁ + a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) +
       dpBound (min (1 - a₁ - a₂) (min a₂ (325 / 1000)) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
          ((1 + a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) +
       dpBound (min (1 - a₁ - a₂) (min a₂ (325 / 1000)) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
          ((1 + a₁ + a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))) := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  simp only [leafCheck0325, Bool.and_eq_true, decide_eq_true_eq] at hleaf
  rcases hleaf with ⟨hball, hsum⟩
  set rad := M * M - (j₁ + 1) * (j₁ + 1) - (j₂ + 1) * (j₂ + 1)
  have h40 : 40 ≤ ia0325 j₁ j₂ M := by
    dsimp only [ia0325]
    exact le_min (le_max_left _ _) (le_min (le_max_left _ _) (le_max_left _ _))
  set α := min (1 - a₁ - a₂) (min a₂ (325 / 1000 : ℝ))
  have hia : 200 * (α / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) ≤ (ia0325 j₁ j₂ M : ℝ) := by
    have h1 : 200 * (α / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) ≤
        (max 40 (ceilRatioInt ((M : ℤ) - (j₁ : ℤ) - (j₂ : ℤ)) 1 rad) : ℝ) := by
      refine ceil_two_hundred_div_sqrt_2d (M := M) (u₁ := j₁ + 1) (u₂ := j₂ + 1) (c := 1)
        (num := (M : ℤ) - (j₁ : ℤ) - (j₂ : ℤ)) (α := α) hM one_pos hball h01 hj₁_hi h02 hj₂_hi ?_
      have hmin : α ≤ 1 - a₁ - a₂ := min_le_left _ _
      push_cast
      have hdiv : ((M : ℝ) - (j₁ : ℝ) - (j₂ : ℝ)) / ((1 : ℝ) * (M : ℝ)) =
          1 - (j₁ : ℝ) / M - (j₂ : ℝ) / M := by
        field_simp [hMR.ne']
      linarith
    have h2 : 200 * (α / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) ≤
        (max 40 (ceilRatioInt ((j₂ + 1 : ℕ) : ℤ) 1 rad) : ℝ) := by
      refine ceil_two_hundred_div_sqrt_2d (M := M) (u₁ := j₁ + 1) (u₂ := j₂ + 1) (c := 1)
        (num := ((j₂ + 1 : ℕ) : ℤ)) (α := α) hM one_pos hball h01 hj₁_hi h02 hj₂_hi ?_
      have hmin : α ≤ a₂ := le_trans (min_le_right _ _) (min_le_left _ _)
      have hcast : ((j₂ + 1 : ℕ) : ℝ) / M =
          (((j₂ + 1 : ℕ) : ℤ) : ℝ) / ((1 : ℕ) * (M : ℝ)) := by push_cast; ring
      linarith [hmin, hj₂_hi, hcast]
    have h3 : 200 * (α / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) ≤
        (max 40 (ceilRatioInt (13 * (M : ℤ)) 40 rad) : ℝ) := by
      refine ceil_two_hundred_div_sqrt_2d (M := M) (u₁ := j₁ + 1) (u₂ := j₂ + 1) (c := 40)
        (num := 13 * (M : ℤ)) (α := α) hM (by omega) hball h01 hj₁_hi h02 hj₂_hi ?_
      have hmin : α ≤ 325 / 1000 := le_trans (min_le_right _ _) (min_le_right _ _)
      push_cast
      have hdiv : 13 * (M : ℝ) / (40 * (M : ℝ)) = 325 / 1000 := by
        field_simp [hMR.ne']; norm_num
      linarith
    dsimp only [ia0325]
    push_cast
    exact le_min h1 (le_min h2 h3)
  have ht1 := (boxTerm2_le_dpBound hRow hCol (c0 := 1) (c1 := -1) (c2 := -1)
    hM hball hj₁_lo.le hj₁_hi hj₂_lo.le hj₂_hi h40 hia).2
  have ht2 := (boxTerm2_le_dpBound hRow hCol (c0 := 1) (c1 := -1) (c2 := 1)
    hM hball hj₁_lo.le hj₁_hi hj₂_lo.le hj₂_hi h40 hia).2
  have ht3 := (boxTerm2_le_dpBound hRow hCol (c0 := 1) (c1 := 1) (c2 := -1)
    hM hball hj₁_lo.le hj₁_hi hj₂_lo.le hj₂_hi h40 hia).2
  have ht4 := (boxTerm2_le_dpBound hRow hCol (c0 := 1) (c1 := 1) (c2 := 1)
    hM hball hj₁_lo.le hj₁_hi hj₂_lo.le hj₂_hi h40 hia).2
  have hsumR : (24576 : ℝ) ≤
      (boxTerm2 (ia0325 j₁ j₂ M) 1 (-1) (-1) j₁ j₂ M : ℝ) +
      (boxTerm2 (ia0325 j₁ j₂ M) 1 (-1) 1 j₁ j₂ M : ℝ) +
      (boxTerm2 (ia0325 j₁ j₂ M) 1 1 (-1) j₁ j₂ M : ℝ) +
      (boxTerm2 (ia0325 j₁ j₂ M) 1 1 1 j₁ j₂ M : ℝ) := by exact_mod_cast hsum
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

private theorem checkBox0325_sound (hRow : TableRowAntitone) (hCol : TableColAntitone) :
    ∀ fuel j₁ j₂ M, 0 < M → checkBox0325 fuel j₁ j₂ M = true →
      ∀ {a₁ a₂ : ℝ}, 3 / 10 ≤ a₁ → a₁ ≤ 7 / 10 → 0 < a₂ → a₂ ≤ a₁ → a₁ + a₂ ≤ 1 →
      (j₁ : ℝ) / M < a₁ → a₁ ≤ ((j₁ + 1 : ℕ) : ℝ) / M →
      (j₂ : ℝ) / M < a₂ → a₂ ≤ ((j₂ + 1 : ℕ) : ℝ) / M →
      (3 / 32 : ℝ) ≤ (1 / 4 : ℝ) *
        (dpBound (min (1 - a₁ - a₂) (min a₂ (325 / 1000)) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
            ((1 - a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) +
         dpBound (min (1 - a₁ - a₂) (min a₂ (325 / 1000)) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
            ((1 - a₁ + a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) +
         dpBound (min (1 - a₁ - a₂) (min a₂ (325 / 1000)) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
            ((1 + a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) +
         dpBound (min (1 - a₁ - a₂) (min a₂ (325 / 1000)) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
            ((1 + a₁ + a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)))
  | 0, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkBox0325] at hchk
  | fuel + 1, j₁, j₂, M, hM, hchk, a₁, a₂, h3, h7, ha₂0, ha₂₁, h12,
      hj₁_lo, hj₁_hi, hj₂_lo, hj₂_hi => by
    have hnotp := not_prune0325_of_mem hM h3 h7 ha₂₁ h12 hj₁_lo hj₁_hi hj₂_lo
    simp only [checkBox0325, hnotp, Bool.false_or] at hchk
    cases hleaf : leafCheck0325 j₁ j₂ M with
    | true =>
      have ha₁0 : 0 ≤ a₁ := by linarith
      exact leafCheck0325_sound hRow hCol hM h12 hj₁_lo hj₁_hi hj₂_lo hj₂_hi
        ha₁0 ha₂0.le hleaf
    | false =>
      simp only [hleaf, Bool.false_or, Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩
      have h2M : 0 < 2 * M := by omega
      rcases halfOpen_subdivide hM hj₁_lo hj₁_hi with ⟨hx0_lo, hx0_hi⟩ | ⟨hx1_lo, hx1_hi⟩ <;>
        rcases halfOpen_subdivide hM hj₂_lo hj₂_hi with ⟨hy0_lo, hy0_hi⟩ | ⟨hy1_lo, hy1_hi⟩
      · exact checkBox0325_sound hRow hCol fuel (2 * j₁) (2 * j₂) (2 * M) h2M h00
          h3 h7 ha₂0 ha₂₁ h12 hx0_lo hx0_hi hy0_lo hy0_hi
      · exact checkBox0325_sound hRow hCol fuel (2 * j₁) (2 * j₂ + 1) (2 * M) h2M h01
          h3 h7 ha₂0 ha₂₁ h12 hx0_lo hx0_hi hy1_lo
          (by simpa only [Nat.add_assoc] using hy1_hi)
      · exact checkBox0325_sound hRow hCol fuel (2 * j₁ + 1) (2 * j₂) (2 * M) h2M h10
          h3 h7 ha₂0 ha₂₁ h12 hx1_lo
          (by simpa only [Nat.add_assoc] using hx1_hi) hy0_lo hy0_hi
      · exact checkBox0325_sound hRow hCol fuel (2 * j₁ + 1) (2 * j₂ + 1) (2 * M) h2M h11
          h3 h7 ha₂0 ha₂₁ h12 hx1_lo
          (by simpa only [Nat.add_assoc] using hx1_hi) hy1_lo
          (by simpa only [Nat.add_assoc] using hy1_hi)

/-- Certified `3 / 32` lower bound on the two-variable DP sum over `0.3 ≤ a₁ ≤ 0.7`,
`0 < a₂ ≤ a₁`, and `a₁ + a₂ ≤ 1`. -/
theorem mesh_0325_cert (hRow : TableRowAntitone) (hCol : TableColAntitone)
    {a₁ a₂ : ℝ} (h3 : 3 / 10 ≤ a₁) (h7 : a₁ ≤ 7 / 10)
    (ha₂0 : 0 < a₂) (ha₂₁ : a₂ ≤ a₁) (h12 : a₁ + a₂ ≤ 1) :
    (3 / 32 : ℝ) ≤ (1 / 4 : ℝ) *
      (dpBound (min (1 - a₁ - a₂) (min a₂ (325 / 1000)) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
          ((1 - a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) +
       dpBound (min (1 - a₁ - a₂) (min a₂ (325 / 1000)) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
          ((1 - a₁ + a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) +
       dpBound (min (1 - a₁ - a₂) (min a₂ (325 / 1000)) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
          ((1 + a₁ - a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) +
       dpBound (min (1 - a₁ - a₂) (min a₂ (325 / 1000)) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
          ((1 + a₁ + a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))) := by
  have ha₁0 : 0 < a₁ := by linarith
  let j₁ := halfOpenIdx 20 a₁
  let j₂ := halfOpenIdx 20 a₂
  have hj₁_mem : (j₁ : ℝ) / 20 < a₁ ∧ a₁ ≤ ((j₁ + 1 : ℕ) : ℝ) / 20 :=
    halfOpenIdx_mem (M := 20) (by omega) ha₁0
  have hj₂_mem : (j₂ : ℝ) / 20 < a₂ ∧ a₂ ≤ ((j₂ + 1 : ℕ) : ℝ) / 20 :=
    halfOpenIdx_mem (M := 20) (by omega) ha₂0
  have hj₂_le : j₂ ≤ j₁ := halfOpenIdx_mono ha₂₁
  have hj₁_lo_nat : 5 ≤ j₁ := by
    by_contra hlt
    push Not at hlt
    have : ((j₁ + 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast hlt
    linarith [hj₁_mem.2]
  have hj₁_hi_nat : j₁ ≤ 13 := by
    by_contra hgt
    push Not at hgt
    have : (14 : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast hgt
    linarith [hj₁_mem.1]
  exact checkBox0325_sound hRow hCol 9 j₁ j₂ 20 (by omega)
    (checkBox0325_of_grid hj₁_lo_nat hj₁_hi_nat hj₂_le)
    h3 h7 ha₂0 ha₂₁ h12 hj₁_mem.1 hj₁_mem.2 hj₂_mem.1 hj₂_mem.2

end Papers.arxiv_2104_10005
