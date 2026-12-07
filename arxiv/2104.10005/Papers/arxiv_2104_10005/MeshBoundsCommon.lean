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
public import Papers.arxiv_2104_10005.MeshBoundsAlgebra

import Mathlib.Tactic

/-!
# Shared Adaptive Grid Box Evaluators and Soundness Lemmas

This module provides half-open dyadic grid enclosure lemmas, 2D and 3D integer box-corner
evaluators (`boxTerm2`, `boxTerm3`), and their continuous soundness theorems bridging to
`dpBound` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2104_10005

/-! ### Half-Open Grid Enclosure and Dyadic Subdivision -/

/-- Index `j = ⌈M * x⌉ - 1` of the half-open interval `(j / M, (j + 1) / M]` containing `x > 0`.
-/
@[expose] noncomputable def halfOpenIdx (M : ℕ) (x : ℝ) : ℕ :=
  Nat.ceil ((M : ℝ) * x) - 1

/-- Definitional equality for `halfOpenIdx`. -/
theorem halfOpenIdx_def (M : ℕ) (x : ℝ) :
    halfOpenIdx M x = Nat.ceil ((M : ℝ) * x) - 1 := by
  unfold halfOpenIdx; rfl

/-- Any positive real `x` lies in the half-open cell `(j / M, (j + 1) / M]` for
`j = halfOpenIdx M x`. -/
theorem halfOpenIdx_mem {M : ℕ} (hM : 0 < M) {x : ℝ} (hx : 0 < x) :
    (halfOpenIdx M x : ℝ) / (M : ℝ) < x ∧
      x ≤ ((halfOpenIdx M x + 1 : ℕ) : ℝ) / (M : ℝ) := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hprod : 0 < (M : ℝ) * x := mul_pos hMR hx
  have hceil_pos : 1 ≤ Nat.ceil ((M : ℝ) * x) := Nat.ceil_pos.mpr hprod
  have hsucc : halfOpenIdx M x + 1 = Nat.ceil ((M : ℝ) * x) := by
    rw [halfOpenIdx_def]; omega
  refine ⟨?_, ?_⟩
  · rw [div_lt_iff₀ hMR]
    have hlt : (halfOpenIdx M x : ℝ) < (M : ℝ) * x := by
      by_contra hle
      push Not at hle
      have hc : Nat.ceil ((M : ℝ) * x) ≤ halfOpenIdx M x := Nat.ceil_le.mpr hle
      omega
    simpa [mul_comm] using hlt
  · rw [le_div_iff₀ hMR, mul_comm, hsucc]
    exact Nat.le_ceil _

/-- Monotonicity of `halfOpenIdx` in `x`. -/
theorem halfOpenIdx_mono {M : ℕ} {x y : ℝ} (hxy : x ≤ y) :
    halfOpenIdx M x ≤ halfOpenIdx M y := by
  rw [halfOpenIdx_def, halfOpenIdx_def]
  exact Nat.sub_le_sub_right (Nat.ceil_mono (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg M))) 1

/-- Subdividing a half-open cell `(j / M, (j + 1) / M]` at scale `2 * M` preserves half-open
enclosure in one of the two child cells. -/
theorem halfOpen_subdivide {j M : ℕ} {x : ℝ} (hM : 0 < M)
    (hlo : (j : ℝ) / (M : ℝ) < x) (hhi : x ≤ ((j + 1 : ℕ) : ℝ) / (M : ℝ)) :
    (((2 * j : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ) < x ∧
        x ≤ ((2 * j + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ)) ∨
      (((2 * j + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ) < x ∧
        x ≤ ((2 * j + 2 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ)) := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h2M : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
  have hleft : ((2 * j : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ) = (j : ℝ) / (M : ℝ) := by
    rw [h2M]; push_cast; field_simp [hMR.ne']
  have hright : ((2 * j + 2 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) / (M : ℝ) := by
    rw [h2M]; push_cast; field_simp [hMR.ne']
  by_cases hmid : x ≤ ((2 * j + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ)
  · exact Or.inl ⟨by rwa [hleft], hmid⟩
  · push Not at hmid
    exact Or.inr ⟨hmid, by rwa [hright]⟩

/-! ### 2D Box Evaluator and Soundness -/

/-- Check whether `c0 + c1 * x + c2 * y < 0` on all 4 corners of `[j₁, j₁ + 1] × [j₂, j₂ + 1]`. -/
@[expose] def boxAllNeg2 (c0 c1 c2 : ℤ) (j₁ j₂ M : ℕ) : Bool :=
  decide (c0 * (M : ℤ) + c1 * j₁ + c2 * j₂ < 0) &&
  decide (c0 * (M : ℤ) + c1 * j₁ + c2 * (j₂ + 1) < 0) &&
  decide (c0 * (M : ℤ) + c1 * (j₁ + 1) + c2 * j₂ < 0) &&
  decide (c0 * (M : ℤ) + c1 * (j₁ + 1) + c2 * (j₂ + 1) < 0)

/-- Definitional equality for `boxAllNeg2`. -/
theorem boxAllNeg2_def (c0 c1 c2 : ℤ) (j₁ j₂ M : ℕ) :
    boxAllNeg2 c0 c1 c2 j₁ j₂ M =
      (decide (c0 * (M : ℤ) + c1 * j₁ + c2 * j₂ < 0) &&
      decide (c0 * (M : ℤ) + c1 * j₁ + c2 * (j₂ + 1) < 0) &&
      decide (c0 * (M : ℤ) + c1 * (j₁ + 1) + c2 * j₂ < 0) &&
      decide (c0 * (M : ℤ) + c1 * (j₁ + 1) + c2 * (j₂ + 1) < 0)) := rfl

/-- Integer column ceiling at one 2D grid corner `(x / M, y / M)`. -/
@[expose] def cornerK2 (c0 c1 c2 : ℤ) (x y M : ℕ) : ℕ :=
  ceilRatioInt (c0 * (M : ℤ) + c1 * (x : ℤ) + c2 * (y : ℤ)) 1 (M * M - x * x - y * y)

/-- Definitional equality for `cornerK2`. -/
theorem cornerK2_def (c0 c1 c2 : ℤ) (x y M : ℕ) :
    cornerK2 c0 c1 c2 x y M =
      ceilRatioInt (c0 * (M : ℤ) + c1 * (x : ℤ) + c2 * (y : ℤ)) 1 (M * M - x * x - y * y) := rfl

/-- Maximum `cornerK2` across the 4 corners of `[j₁, j₁ + 1] × [j₂, j₂ + 1]`. -/
@[expose] def boxCeilK2 (c0 c1 c2 : ℤ) (j₁ j₂ M : ℕ) : ℕ :=
  max (max (cornerK2 c0 c1 c2 j₁ j₂ M) (cornerK2 c0 c1 c2 j₁ (j₂ + 1) M))
    (max (cornerK2 c0 c1 c2 (j₁ + 1) j₂ M) (cornerK2 c0 c1 c2 (j₁ + 1) (j₂ + 1) M))

/-- Definitional equality for `boxCeilK2`. -/
theorem boxCeilK2_def (c0 c1 c2 : ℤ) (j₁ j₂ M : ℕ) :
    boxCeilK2 c0 c1 c2 j₁ j₂ M =
      max (max (cornerK2 c0 c1 c2 j₁ j₂ M) (cornerK2 c0 c1 c2 j₁ (j₂ + 1) M))
        (max (cornerK2 c0 c1 c2 (j₁ + 1) j₂ M)
          (cornerK2 c0 c1 c2 (j₁ + 1) (j₂ + 1) M)) := rfl

/-- Certified integer lower bound (scaled by `65536`) for `dpBound` of a 2D affine form over
`√(1 - a₁² - a₂²)` on `[j₁, j₁ + 1] × [j₂, j₂ + 1] / M`. -/
@[expose] def boxTerm2 (ia : ℕ) (c0 c1 c2 : ℤ) (j₁ j₂ M : ℕ) : ℕ :=
  if boxAllNeg2 c0 c1 c2 j₁ j₂ M then 32768
  else dpNat ia (boxCeilK2 c0 c1 c2 j₁ j₂ M)

/-- Definitional equality for `boxTerm2`. -/
theorem boxTerm2_def (ia : ℕ) (c0 c1 c2 : ℤ) (j₁ j₂ M : ℕ) :
    boxTerm2 ia c0 c1 c2 j₁ j₂ M =
      if boxAllNeg2 c0 c1 c2 j₁ j₂ M then 32768
      else dpNat ia (boxCeilK2 c0 c1 c2 j₁ j₂ M) := rfl

private theorem rad2_corner_pos {x y j₁ j₂ M : ℕ}
    (hx : x = j₁ ∨ x = j₁ + 1) (hy : y = j₂ ∨ y = j₂ + 1)
    (hball : (j₁ + 1) ^ 2 + (j₂ + 1) ^ 2 < M ^ 2) :
    0 < M * M - x * x - y * y ∧ x ^ 2 + y ^ 2 < M ^ 2 := by
  have hxle : x ≤ j₁ + 1 := by rcases hx with rfl | rfl <;> omega
  have hyle : y ≤ j₂ + 1 := by rcases hy with rfl | rfl <;> omega
  have hx2 : x ^ 2 ≤ (j₁ + 1) ^ 2 := Nat.pow_le_pow_left hxle 2
  have hy2 : y ^ 2 ≤ (j₂ + 1) ^ 2 := Nat.pow_le_pow_left hyle 2
  have hlt : x ^ 2 + y ^ 2 < M ^ 2 := by omega
  have hmul : x * x + y * y < M * M := by simpa [sq] using hlt
  exact ⟨by omega, hlt⟩

private theorem corner_affine2_eq (c0 c1 c2 : ℤ) (x y M : ℕ) (hM : 0 < M) :
    (c0 : ℝ) + (c1 : ℝ) * ((x : ℝ) / M) + (c2 : ℝ) * ((y : ℝ) / M) =
      ((c0 * (M : ℤ) + c1 * (x : ℤ) + c2 * (y : ℤ) : ℤ) : ℝ) / ((1 : ℕ) * (M : ℝ)) := by
  have hMR : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  push_cast
  field_simp [hMR]

private theorem corner_rad2_eq {x y M : ℕ} (hM : 0 < M) (h : x ^ 2 + y ^ 2 < M ^ 2) :
    1 - ((x : ℝ) / M) ^ 2 - ((y : ℝ) / M) ^ 2 =
      ((M * M - x * x - y * y : ℕ) : ℝ) / (M : ℝ) ^ 2 := by
  have hMR : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  have hlt : x * x + y * y < M * M := by simpa [sq] using h
  have hcast : ((M * M - x * x - y * y : ℕ) : ℝ) =
      (M : ℝ) ^ 2 - (x : ℝ) ^ 2 - (y : ℝ) ^ 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast]
  field_simp [hMR]

/-- Soundness of `boxTerm2` on any 2D box `(j₁, j₂) / M` whose top-right corner lies inside the
open unit disk. -/
theorem boxTerm2_le_dpBound (hRow : TableRowAntitone) (hCol : TableColAntitone)
    {M j₁ j₂ ia : ℕ} {c0 c1 c2 : ℤ} {a₁ a₂ α : ℝ}
    (hM : 0 < M) (hball : (j₁ + 1) ^ 2 + (j₂ + 1) ^ 2 < M ^ 2)
    (ha₁ : (j₁ : ℝ) / M ≤ a₁) (ha₁' : a₁ ≤ ((j₁ + 1 : ℕ) : ℝ) / M)
    (ha₂ : (j₂ : ℝ) / M ≤ a₂) (ha₂' : a₂ ≤ ((j₂ + 1 : ℕ) : ℝ) / M)
    (h40 : 40 ≤ ia)
    (hia : 200 * (α / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) ≤ (ia : ℝ)) :
    0 < 1 - a₁ ^ 2 - a₂ ^ 2 ∧
      (boxTerm2 ia c0 c1 c2 j₁ j₂ M : ℝ) / 65536 ≤
        dpBound (α / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2))
          (((c0 : ℝ) + c1 * a₁ + c2 * a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) := by
  have hcorners : ∀ x, x = (j₁ : ℝ) / M ∨ x = ((j₁ + 1 : ℕ) : ℝ) / M →
      ∀ y, y = (j₂ : ℝ) / M ∨ y = ((j₂ + 1 : ℕ) : ℝ) / M → x ^ 2 + y ^ 2 < 1 := by
    rintro x (rfl | rfl) y (rfl | rfl)
    · exact ball2_lt_one_of_nat_sq hM (rad2_corner_pos (Or.inl rfl) (Or.inl rfl) hball).2
    · exact ball2_lt_one_of_nat_sq hM (rad2_corner_pos (Or.inl rfl) (Or.inr rfl) hball).2
    · exact ball2_lt_one_of_nat_sq hM (rad2_corner_pos (Or.inr rfl) (Or.inl rfl) hball).2
    · exact ball2_lt_one_of_nat_sq hM (rad2_corner_pos (Or.inr rfl) (Or.inr rfl) hball).2
  have hpos : 0 < 1 - a₁ ^ 2 - a₂ ^ 2 :=
    box2_one_sub_sq_pos ha₁ ha₁' ha₂ ha₂' hcorners
  refine ⟨hpos, ?_⟩
  unfold boxTerm2
  split_ifs with hneg
  · simp only [boxAllNeg2, Bool.and_eq_true, decide_eq_true_eq] at hneg
    rcases hneg with ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩
    have hlt0 : ((c0 : ℝ) + c1 * a₁ + c2 * a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2) < 0 := by
      refine box2_affine_div_sqrt_neg ha₁ ha₁' ha₂ ha₂' hcorners ?_
      rintro x (rfl | rfl) y (rfl | rfl) <;>
        rw [corner_affine2_eq c0 c1 c2 _ _ M hM]
      · exact div_neg_of_int_neg one_pos hM (by exact_mod_cast h00)
      · exact div_neg_of_int_neg one_pos hM (by exact_mod_cast h01)
      · exact div_neg_of_int_neg one_pos hM (by exact_mod_cast h10)
      · exact div_neg_of_int_neg one_pos hM (by exact_mod_cast h11)
    rw [dpBound_of_neg hlt0]
    norm_num
  · set k := boxCeilK2 c0 c1 c2 j₁ j₂ M
    have hcorner_k : ∀ x, x = (j₁ : ℝ) / M ∨ x = ((j₁ + 1 : ℕ) : ℝ) / M →
        ∀ y, y = (j₂ : ℝ) / M ∨ y = ((j₂ + 1 : ℕ) : ℝ) / M →
          (c0 : ℝ) + c1 * x + c2 * y ≤ ((k : ℝ) / 200) * Real.sqrt (1 - x ^ 2 - y ^ 2) := by
      have hstep : ∀ x y : ℕ, (x = j₁ ∨ x = j₁ + 1) → (y = j₂ ∨ y = j₂ + 1) →
          cornerK2 c0 c1 c2 x y M ≤ k →
          (c0 : ℝ) + (c1 : ℝ) * ((x : ℝ) / M) + (c2 : ℝ) * ((y : ℝ) / M) ≤
            ((k : ℝ) / 200) * Real.sqrt (1 - ((x : ℝ) / M) ^ 2 - ((y : ℝ) / M) ^ 2) := by
        intro x y hx hy hle
        rcases rad2_corner_pos hx hy hball with ⟨hrad_pos, hball_xy⟩
        rw [corner_affine2_eq c0 c1 c2 x y M hM, corner_rad2_eq hM hball_xy]
        have h1 := div_sqrt_le_ceilRatioInt (num := c0 * (M : ℤ) + c1 * (x : ℤ) + c2 * (y : ℤ))
          (c := 1) (M := M) (rad := M * M - x * x - y * y) one_pos hM hrad_pos
        have h2 : ((cornerK2 c0 c1 c2 x y M : ℝ) / 200) ≤ (k : ℝ) / 200 := by
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by norm_num)
        have hsr : 0 ≤ Real.sqrt (((M * M - x * x - y * y : ℕ) : ℝ) / (M : ℝ) ^ 2) :=
          Real.sqrt_nonneg _
        exact h1.trans (mul_le_mul_of_nonneg_right h2 hsr)
      rintro x (rfl | rfl) y (rfl | rfl)
      · exact hstep j₁ j₂ (Or.inl rfl) (Or.inl rfl)
          (le_trans (le_max_left _ _) (le_max_left _ _))
      · exact hstep j₁ (j₂ + 1) (Or.inl rfl) (Or.inr rfl)
          (le_trans (le_max_right _ _) (le_max_left _ _))
      · exact hstep (j₁ + 1) j₂ (Or.inr rfl) (Or.inl rfl)
          (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact hstep (j₁ + 1) (j₂ + 1) (Or.inr rfl) (Or.inr rfl)
          (le_trans (le_max_right _ _) (le_max_right _ _))
    have hbox := (box2_affine_div_sqrt_le (div_nonneg (Nat.cast_nonneg k) (by norm_num))
      ha₁ ha₁' ha₂ ha₂' hcorners hcorner_k).2
    have hβ : 200 * (((c0 : ℝ) + c1 * a₁ + c2 * a₂) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) ≤
        (k : ℝ) := by
      linarith
    exact dpBound_ge_of_ceil hRow hCol h40 hia hβ

/-- Helper bridging `α ≤ num / (c * M)` and `a₁ ≤ u₁ / M, a₂ ≤ u₂ / M` to
`200 * (α / √(1 - a₁² - a₂²)) ≤ max 40 (ceilRatioInt num c radMax)`. -/
theorem ceil_two_hundred_div_sqrt_2d {M u₁ u₂ c : ℕ} {num : ℤ} {a₁ a₂ α : ℝ}
    (hM : 0 < M) (hc : 0 < c) (hu_ball : u₁ ^ 2 + u₂ ^ 2 < M ^ 2)
    (ha₁0 : 0 ≤ a₁) (ha₁ : a₁ ≤ (u₁ : ℝ) / M)
    (ha₂0 : 0 ≤ a₂) (ha₂ : a₂ ≤ (u₂ : ℝ) / M)
    (hα : α ≤ (num : ℝ) / ((c : ℝ) * (M : ℝ))) :
    200 * (α / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) ≤
      (max 40 (ceilRatioInt num c (M * M - u₁ * u₁ - u₂ * u₂)) : ℝ) := by
  have hrad_pos : 0 < M * M - u₁ * u₁ - u₂ * u₂ := by
    have : u₁ * u₁ + u₂ * u₂ < M * M := by simpa [sq] using hu_ball
    omega
  have hu_rad : 0 < 1 - ((u₁ : ℝ) / M) ^ 2 - ((u₂ : ℝ) / M) ^ 2 := by
    have := ball2_lt_one_of_nat_sq hM hu_ball
    linarith
  have ha_sq1 : a₁ ^ 2 ≤ ((u₁ : ℝ) / M) ^ 2 := by nlinarith
  have ha_sq2 : a₂ ^ 2 ≤ ((u₂ : ℝ) / M) ^ 2 := by nlinarith
  have hsqrt_le : Real.sqrt (1 - ((u₁ : ℝ) / M) ^ 2 - ((u₂ : ℝ) / M) ^ 2) ≤
      Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsqrt_u_pos : 0 < Real.sqrt (1 - ((u₁ : ℝ) / M) ^ 2 - ((u₂ : ℝ) / M) ^ 2) :=
    Real.sqrt_pos.mpr hu_rad
  have hsqrt_a_pos : 0 < Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2) :=
    lt_of_lt_of_le hsqrt_u_pos hsqrt_le
  rcases le_or_gt α 0 with hα0 | hα0
  · have hdiv_le : 200 * (α / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2)) ≤ 0 := by
      have : α / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hα0 hsqrt_a_pos.le
      linarith
    have h40 : (0 : ℝ) ≤ (max 40 (ceilRatioInt num c (M * M - u₁ * u₁ - u₂ * u₂)) : ℝ) := by
      exact_mod_cast (by omega : 0 ≤ max 40 (ceilRatioInt num c (M * M - u₁ * u₁ - u₂ * u₂)))
    exact hdiv_le.trans h40
  · have hdiv : α / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2) ≤
        ((num : ℝ) / ((c : ℝ) * (M : ℝ))) /
          Real.sqrt (1 - ((u₁ : ℝ) / M) ^ 2 - ((u₂ : ℝ) / M) ^ 2) := by
      have h1 : α / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2) ≤
          ((num : ℝ) / ((c : ℝ) * (M : ℝ))) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2) :=
        div_le_div_of_nonneg_right hα hsqrt_a_pos.le
      have hnum_pos : 0 < (num : ℝ) / ((c : ℝ) * (M : ℝ)) := lt_of_lt_of_le hα0 hα
      have h2 : ((num : ℝ) / ((c : ℝ) * (M : ℝ))) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2) ≤
          ((num : ℝ) / ((c : ℝ) * (M : ℝ))) /
            Real.sqrt (1 - ((u₁ : ℝ) / M) ^ 2 - ((u₂ : ℝ) / M) ^ 2) := by
        rw [div_le_div_iff₀ hsqrt_a_pos hsqrt_u_pos]
        exact mul_le_mul_of_nonneg_left hsqrt_le hnum_pos.le
      exact h1.trans h2
    have hceil := div_sqrt_le_ceilRatioInt hc hM hrad_pos (num := num)
    rw [← corner_rad2_eq hM hu_ball] at hceil
    have hceil' : ((num : ℝ) / ((c : ℝ) * (M : ℝ))) /
        Real.sqrt (1 - ((u₁ : ℝ) / M) ^ 2 - ((u₂ : ℝ) / M) ^ 2) ≤
        (ceilRatioInt num c (M * M - u₁ * u₁ - u₂ * u₂) : ℝ) / 200 :=
      (div_le_iff₀ hsqrt_u_pos).mpr hceil
    have hmax : (ceilRatioInt num c (M * M - u₁ * u₁ - u₂ * u₂) : ℝ) ≤
        (max 40 (ceilRatioInt num c (M * M - u₁ * u₁ - u₂ * u₂)) : ℝ) := by
      exact_mod_cast le_max_right 40 _
    linarith

/-! ### 3D Box Evaluator and Soundness -/

/-- Check whether `c0 * M + c1 * x + c2 * y + c3 * z < 0` on all 4 corners of the slice
`[j₁, j₁ + 1] × [j₂, j₂ + 1] × {z}`. -/
@[expose] def faceAllNeg3 (c0 c1 c2 c3 : ℤ) (j₁ j₂ z M : ℕ) : Bool :=
  decide (c0 * (M : ℤ) + c1 * j₁ + c2 * j₂ + c3 * z < 0) &&
  decide (c0 * (M : ℤ) + c1 * j₁ + c2 * (j₂ + 1) + c3 * z < 0) &&
  decide (c0 * (M : ℤ) + c1 * (j₁ + 1) + c2 * j₂ + c3 * z < 0) &&
  decide (c0 * (M : ℤ) + c1 * (j₁ + 1) + c2 * (j₂ + 1) + c3 * z < 0)

/-- Definitional equality for `faceAllNeg3`. -/
theorem faceAllNeg3_def (c0 c1 c2 c3 : ℤ) (j₁ j₂ z M : ℕ) :
    faceAllNeg3 c0 c1 c2 c3 j₁ j₂ z M =
      (decide (c0 * (M : ℤ) + c1 * j₁ + c2 * j₂ + c3 * z < 0) &&
      decide (c0 * (M : ℤ) + c1 * j₁ + c2 * (j₂ + 1) + c3 * z < 0) &&
      decide (c0 * (M : ℤ) + c1 * (j₁ + 1) + c2 * j₂ + c3 * z < 0) &&
      decide (c0 * (M : ℤ) + c1 * (j₁ + 1) + c2 * (j₂ + 1) + c3 * z < 0)) := rfl

/-- Check whether `c0 + c1 * x + c2 * y + c3 * z < 0` on all 8 corners of
`[j₁, j₁ + 1] × [j₂, j₂ + 1] × [j₃, j₃ + 1]`. -/
@[expose] def boxAllNeg3 (c0 c1 c2 c3 : ℤ) (j₁ j₂ j₃ M : ℕ) : Bool :=
  faceAllNeg3 c0 c1 c2 c3 j₁ j₂ j₃ M &&
  faceAllNeg3 c0 c1 c2 c3 j₁ j₂ (j₃ + 1) M

/-- Definitional equality for `boxAllNeg3`. -/
theorem boxAllNeg3_def (c0 c1 c2 c3 : ℤ) (j₁ j₂ j₃ M : ℕ) :
    boxAllNeg3 c0 c1 c2 c3 j₁ j₂ j₃ M =
      (faceAllNeg3 c0 c1 c2 c3 j₁ j₂ j₃ M &&
      faceAllNeg3 c0 c1 c2 c3 j₁ j₂ (j₃ + 1) M) := rfl

private theorem faceAllNeg3_sound {c0 c1 c2 c3 : ℤ} {j₁ j₂ z M : ℕ}
    (h : faceAllNeg3 c0 c1 c2 c3 j₁ j₂ z M = true)
    {x y : ℕ} (hx : x = j₁ ∨ x = j₁ + 1) (hy : y = j₂ ∨ y = j₂ + 1) :
    c0 * (M : ℤ) + c1 * (x : ℤ) + c2 * (y : ℤ) + c3 * (z : ℤ) < 0 := by
  simp only [faceAllNeg3, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact h00
  · push_cast; exact h01
  · push_cast; exact h10
  · push_cast; exact h11

private theorem boxAllNeg3_sound {c0 c1 c2 c3 : ℤ} {j₁ j₂ j₃ M : ℕ}
    (h : boxAllNeg3 c0 c1 c2 c3 j₁ j₂ j₃ M = true)
    {x y z : ℕ} (hx : x = j₁ ∨ x = j₁ + 1) (hy : y = j₂ ∨ y = j₂ + 1)
    (hz : z = j₃ ∨ z = j₃ + 1) :
    c0 * (M : ℤ) + c1 * (x : ℤ) + c2 * (y : ℤ) + c3 * (z : ℤ) < 0 := by
  simp only [boxAllNeg3, Bool.and_eq_true] at h
  rcases hz with rfl | rfl
  · exact faceAllNeg3_sound h.1 hx hy
  · exact faceAllNeg3_sound h.2 hx hy

/-- Integer column ceiling at one 3D grid corner `(x / M, y / M, z / M)`. -/
@[expose] def cornerK3 (c0 c1 c2 c3 : ℤ) (x y z M : ℕ) : ℕ :=
  ceilRatioInt (c0 * (M : ℤ) + c1 * (x : ℤ) + c2 * (y : ℤ) + c3 * (z : ℤ)) 1
    (M * M - x * x - y * y - z * z)

/-- Definitional equality for `cornerK3`. -/
theorem cornerK3_def (c0 c1 c2 c3 : ℤ) (x y z M : ℕ) :
    cornerK3 c0 c1 c2 c3 x y z M =
      ceilRatioInt (c0 * (M : ℤ) + c1 * (x : ℤ) + c2 * (y : ℤ) + c3 * (z : ℤ)) 1
        (M * M - x * x - y * y - z * z) := rfl

/-- Maximum `cornerK3` across the 4 corners of `[j₁, j₁ + 1] × [j₂, j₂ + 1] × {z}`. -/
@[expose] def faceCeilK3 (c0 c1 c2 c3 : ℤ) (j₁ j₂ z M : ℕ) : ℕ :=
  max (max (cornerK3 c0 c1 c2 c3 j₁ j₂ z M) (cornerK3 c0 c1 c2 c3 j₁ (j₂ + 1) z M))
    (max (cornerK3 c0 c1 c2 c3 (j₁ + 1) j₂ z M) (cornerK3 c0 c1 c2 c3 (j₁ + 1) (j₂ + 1) z M))

/-- Definitional equality for `faceCeilK3`. -/
theorem faceCeilK3_def (c0 c1 c2 c3 : ℤ) (j₁ j₂ z M : ℕ) :
    faceCeilK3 c0 c1 c2 c3 j₁ j₂ z M =
      max (max (cornerK3 c0 c1 c2 c3 j₁ j₂ z M) (cornerK3 c0 c1 c2 c3 j₁ (j₂ + 1) z M))
        (max (cornerK3 c0 c1 c2 c3 (j₁ + 1) j₂ z M)
          (cornerK3 c0 c1 c2 c3 (j₁ + 1) (j₂ + 1) z M)) := rfl

/-- Maximum `cornerK3` across all 8 corners of `[j₁, j₁ + 1] × [j₂, j₂ + 1] × [j₃, j₃ + 1]`. -/
@[expose] def boxCeilK3 (c0 c1 c2 c3 : ℤ) (j₁ j₂ j₃ M : ℕ) : ℕ :=
  max (faceCeilK3 c0 c1 c2 c3 j₁ j₂ j₃ M) (faceCeilK3 c0 c1 c2 c3 j₁ j₂ (j₃ + 1) M)

/-- Definitional equality for `boxCeilK3`. -/
theorem boxCeilK3_def (c0 c1 c2 c3 : ℤ) (j₁ j₂ j₃ M : ℕ) :
    boxCeilK3 c0 c1 c2 c3 j₁ j₂ j₃ M =
      max (faceCeilK3 c0 c1 c2 c3 j₁ j₂ j₃ M)
        (faceCeilK3 c0 c1 c2 c3 j₁ j₂ (j₃ + 1) M) := rfl

/-- Certified integer lower bound (scaled by `65536`) for `dpBound` of a 3D affine form over
`√(1 - a₁² - a₂² - a₃²)` on `[j₁, j₁ + 1] × [j₂, j₂ + 1] × [j₃, j₃ + 1] / M`. -/
@[expose] def boxTerm3 (ia : ℕ) (c0 c1 c2 c3 : ℤ) (j₁ j₂ j₃ M : ℕ) : ℕ :=
  if boxAllNeg3 c0 c1 c2 c3 j₁ j₂ j₃ M then 32768
  else dpNat ia (boxCeilK3 c0 c1 c2 c3 j₁ j₂ j₃ M)

/-- Definitional equality for `boxTerm3`. -/
theorem boxTerm3_def (ia : ℕ) (c0 c1 c2 c3 : ℤ) (j₁ j₂ j₃ M : ℕ) :
    boxTerm3 ia c0 c1 c2 c3 j₁ j₂ j₃ M =
      if boxAllNeg3 c0 c1 c2 c3 j₁ j₂ j₃ M then 32768
      else dpNat ia (boxCeilK3 c0 c1 c2 c3 j₁ j₂ j₃ M) := rfl

private theorem rad3_corner_pos {x y z j₁ j₂ j₃ M : ℕ}
    (hx : x = j₁ ∨ x = j₁ + 1) (hy : y = j₂ ∨ y = j₂ + 1) (hz : z = j₃ ∨ z = j₃ + 1)
    (hball : (j₁ + 1) ^ 2 + (j₂ + 1) ^ 2 + (j₃ + 1) ^ 2 < M ^ 2) :
    0 < M * M - x * x - y * y - z * z ∧ x ^ 2 + y ^ 2 + z ^ 2 < M ^ 2 := by
  have hxle : x ≤ j₁ + 1 := by rcases hx with rfl | rfl <;> omega
  have hyle : y ≤ j₂ + 1 := by rcases hy with rfl | rfl <;> omega
  have hzle : z ≤ j₃ + 1 := by rcases hz with rfl | rfl <;> omega
  have hx2 : x ^ 2 ≤ (j₁ + 1) ^ 2 := Nat.pow_le_pow_left hxle 2
  have hy2 : y ^ 2 ≤ (j₂ + 1) ^ 2 := Nat.pow_le_pow_left hyle 2
  have hz2 : z ^ 2 ≤ (j₃ + 1) ^ 2 := Nat.pow_le_pow_left hzle 2
  have hlt : x ^ 2 + y ^ 2 + z ^ 2 < M ^ 2 := by omega
  have hmul : x * x + y * y + z * z < M * M := by simpa [sq] using hlt
  exact ⟨by omega, hlt⟩

private theorem corner_affine3_eq (c0 c1 c2 c3 : ℤ) (x y z M : ℕ) (hM : 0 < M) :
    (c0 : ℝ) + (c1 : ℝ) * ((x : ℝ) / M) + (c2 : ℝ) * ((y : ℝ) / M) +
        (c3 : ℝ) * ((z : ℝ) / M) =
      ((c0 * (M : ℤ) + c1 * (x : ℤ) + c2 * (y : ℤ) + c3 * (z : ℤ) : ℤ) : ℝ) /
        ((1 : ℕ) * (M : ℝ)) := by
  have hMR : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  push_cast
  field_simp [hMR]

private theorem corner_rad3_eq {x y z M : ℕ} (hM : 0 < M) (h : x ^ 2 + y ^ 2 + z ^ 2 < M ^ 2) :
    1 - ((x : ℝ) / M) ^ 2 - ((y : ℝ) / M) ^ 2 - ((z : ℝ) / M) ^ 2 =
      ((M * M - x * x - y * y - z * z : ℕ) : ℝ) / (M : ℝ) ^ 2 := by
  have hMR : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  have hlt : x * x + y * y + z * z < M * M := by simpa [sq] using h
  have hcast : ((M * M - x * x - y * y - z * z : ℕ) : ℝ) =
      (M : ℝ) ^ 2 - (x : ℝ) ^ 2 - (y : ℝ) ^ 2 - (z : ℝ) ^ 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast]
  field_simp [hMR]

private theorem cornerK3_le_faceCeilK3 {c0 c1 c2 c3 : ℤ} {j₁ j₂ z M x y : ℕ}
    (hx : x = j₁ ∨ x = j₁ + 1) (hy : y = j₂ ∨ y = j₂ + 1) :
    cornerK3 c0 c1 c2 c3 x y z M ≤ faceCeilK3 c0 c1 c2 c3 j₁ j₂ z M := by
  unfold faceCeilK3
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

private theorem cornerK3_le_boxCeilK3 {c0 c1 c2 c3 : ℤ} {j₁ j₂ j₃ M x y z : ℕ}
    (hx : x = j₁ ∨ x = j₁ + 1) (hy : y = j₂ ∨ y = j₂ + 1) (hz : z = j₃ ∨ z = j₃ + 1) :
    cornerK3 c0 c1 c2 c3 x y z M ≤ boxCeilK3 c0 c1 c2 c3 j₁ j₂ j₃ M := by
  unfold boxCeilK3
  rcases hz with rfl | rfl
  · exact le_trans (cornerK3_le_faceCeilK3 hx hy) (le_max_left _ _)
  · exact le_trans (cornerK3_le_faceCeilK3 hx hy) (le_max_right _ _)

/-- Soundness of `boxTerm3` on any 3D box `(j₁, j₂, j₃) / M` whose top-right-back corner lies
inside the open unit ball. -/
theorem boxTerm3_le_dpBound (hRow : TableRowAntitone) (hCol : TableColAntitone)
    {M j₁ j₂ j₃ ia : ℕ} {c0 c1 c2 c3 : ℤ} {a₁ a₂ a₃ α : ℝ}
    (hM : 0 < M) (hball : (j₁ + 1) ^ 2 + (j₂ + 1) ^ 2 + (j₃ + 1) ^ 2 < M ^ 2)
    (ha₁ : (j₁ : ℝ) / M ≤ a₁) (ha₁' : a₁ ≤ ((j₁ + 1 : ℕ) : ℝ) / M)
    (ha₂ : (j₂ : ℝ) / M ≤ a₂) (ha₂' : a₂ ≤ ((j₂ + 1 : ℕ) : ℝ) / M)
    (ha₃ : (j₃ : ℝ) / M ≤ a₃) (ha₃' : a₃ ≤ ((j₃ + 1 : ℕ) : ℝ) / M)
    (h40 : 40 ≤ ia)
    (hia : 200 * (α / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2)) ≤ (ia : ℝ)) :
    0 < 1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 ∧
      (boxTerm3 ia c0 c1 c2 c3 j₁ j₂ j₃ M : ℝ) / 65536 ≤
        dpBound (α / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2))
          (((c0 : ℝ) + c1 * a₁ + c2 * a₂ + c3 * a₃) /
            Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2)) := by
  have hcorners : ∀ x, x = (j₁ : ℝ) / M ∨ x = ((j₁ + 1 : ℕ) : ℝ) / M →
      ∀ y, y = (j₂ : ℝ) / M ∨ y = ((j₂ + 1 : ℕ) : ℝ) / M →
      ∀ z, z = (j₃ : ℝ) / M ∨ z = ((j₃ + 1 : ℕ) : ℝ) / M →
        x ^ 2 + y ^ 2 + z ^ 2 < 1 := by
    rintro x (rfl | rfl) y (rfl | rfl) z (rfl | rfl)
    · exact ball3_lt_one_of_nat_sq hM
        (rad3_corner_pos (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hball).2
    · exact ball3_lt_one_of_nat_sq hM
        (rad3_corner_pos (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) hball).2
    · exact ball3_lt_one_of_nat_sq hM
        (rad3_corner_pos (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) hball).2
    · exact ball3_lt_one_of_nat_sq hM
        (rad3_corner_pos (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) hball).2
    · exact ball3_lt_one_of_nat_sq hM
        (rad3_corner_pos (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) hball).2
    · exact ball3_lt_one_of_nat_sq hM
        (rad3_corner_pos (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) hball).2
    · exact ball3_lt_one_of_nat_sq hM
        (rad3_corner_pos (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) hball).2
    · exact ball3_lt_one_of_nat_sq hM
        (rad3_corner_pos (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) hball).2
  have hpos : 0 < 1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 :=
    box3_one_sub_sq_pos ha₁ ha₁' ha₂ ha₂' ha₃ ha₃' hcorners
  refine ⟨hpos, ?_⟩
  unfold boxTerm3
  split_ifs with hneg
  · have hlt0 :
        ((c0 : ℝ) + c1 * a₁ + c2 * a₂ + c3 * a₃) /
          Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2) < 0 := by
      refine box3_affine_div_sqrt_neg ha₁ ha₁' ha₂ ha₂' ha₃ ha₃' hcorners ?_
      rintro x (rfl | rfl) y (rfl | rfl) z (rfl | rfl) <;>
        rw [corner_affine3_eq c0 c1 c2 c3 _ _ _ M hM]
      · exact div_neg_of_int_neg one_pos hM
          (boxAllNeg3_sound hneg (Or.inl rfl) (Or.inl rfl) (Or.inl rfl))
      · exact div_neg_of_int_neg one_pos hM
          (boxAllNeg3_sound hneg (Or.inl rfl) (Or.inl rfl) (Or.inr rfl))
      · exact div_neg_of_int_neg one_pos hM
          (boxAllNeg3_sound hneg (Or.inl rfl) (Or.inr rfl) (Or.inl rfl))
      · exact div_neg_of_int_neg one_pos hM
          (boxAllNeg3_sound hneg (Or.inl rfl) (Or.inr rfl) (Or.inr rfl))
      · exact div_neg_of_int_neg one_pos hM
          (boxAllNeg3_sound hneg (Or.inr rfl) (Or.inl rfl) (Or.inl rfl))
      · exact div_neg_of_int_neg one_pos hM
          (boxAllNeg3_sound hneg (Or.inr rfl) (Or.inl rfl) (Or.inr rfl))
      · exact div_neg_of_int_neg one_pos hM
          (boxAllNeg3_sound hneg (Or.inr rfl) (Or.inr rfl) (Or.inl rfl))
      · exact div_neg_of_int_neg one_pos hM
          (boxAllNeg3_sound hneg (Or.inr rfl) (Or.inr rfl) (Or.inr rfl))
    rw [dpBound_of_neg hlt0]
    norm_num
  · set k := boxCeilK3 c0 c1 c2 c3 j₁ j₂ j₃ M
    have hcorner_k : ∀ x, x = (j₁ : ℝ) / M ∨ x = ((j₁ + 1 : ℕ) : ℝ) / M →
        ∀ y, y = (j₂ : ℝ) / M ∨ y = ((j₂ + 1 : ℕ) : ℝ) / M →
        ∀ z, z = (j₃ : ℝ) / M ∨ z = ((j₃ + 1 : ℕ) : ℝ) / M →
          (c0 : ℝ) + c1 * x + c2 * y + c3 * z ≤
            ((k : ℝ) / 200) * Real.sqrt (1 - x ^ 2 - y ^ 2 - z ^ 2) := by
      have hstep : ∀ x y z : ℕ,
          (x = j₁ ∨ x = j₁ + 1) → (y = j₂ ∨ y = j₂ + 1) → (z = j₃ ∨ z = j₃ + 1) →
          (c0 : ℝ) + (c1 : ℝ) * ((x : ℝ) / M) + (c2 : ℝ) * ((y : ℝ) / M) +
              (c3 : ℝ) * ((z : ℝ) / M) ≤
            ((k : ℝ) / 200) *
              Real.sqrt (1 - ((x : ℝ) / M) ^ 2 - ((y : ℝ) / M) ^ 2 - ((z : ℝ) / M) ^ 2) := by
        intro x y z hx hy hz
        rcases rad3_corner_pos hx hy hz hball with ⟨hrad_pos, hball_xyz⟩
        rw [corner_affine3_eq c0 c1 c2 c3 x y z M hM, corner_rad3_eq hM hball_xyz]
        have h1 := div_sqrt_le_ceilRatioInt
          (num := c0 * (M : ℤ) + c1 * (x : ℤ) + c2 * (y : ℤ) + c3 * (z : ℤ))
          (c := 1) (M := M) (rad := M * M - x * x - y * y - z * z) one_pos hM hrad_pos
        have hle : cornerK3 c0 c1 c2 c3 x y z M ≤ k :=
          cornerK3_le_boxCeilK3 hx hy hz
        have h2 : ((cornerK3 c0 c1 c2 c3 x y z M : ℝ) / 200) ≤ (k : ℝ) / 200 :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by norm_num)
        have hsr : 0 ≤ Real.sqrt (((M * M - x * x - y * y - z * z : ℕ) : ℝ) / (M : ℝ) ^ 2) :=
          Real.sqrt_nonneg _
        exact h1.trans (mul_le_mul_of_nonneg_right h2 hsr)
      rintro x (rfl | rfl) y (rfl | rfl) z (rfl | rfl)
      · exact hstep j₁ j₂ j₃ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      · exact hstep j₁ j₂ (j₃ + 1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
      · exact hstep j₁ (j₂ + 1) j₃ (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
      · exact hstep j₁ (j₂ + 1) (j₃ + 1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
      · exact hstep (j₁ + 1) j₂ j₃ (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
      · exact hstep (j₁ + 1) j₂ (j₃ + 1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
      · exact hstep (j₁ + 1) (j₂ + 1) j₃ (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
      · exact hstep (j₁ + 1) (j₂ + 1) (j₃ + 1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
    have hbox := (box3_affine_div_sqrt_le (div_nonneg (Nat.cast_nonneg k) (by norm_num))
      ha₁ ha₁' ha₂ ha₂' ha₃ ha₃' hcorners hcorner_k).2
    have hβ : 200 * (((c0 : ℝ) + c1 * a₁ + c2 * a₂ + c3 * a₃) /
        Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2)) ≤ (k : ℝ) := by
      linarith
    exact dpBound_ge_of_ceil hRow hCol h40 hia hβ

/-- Helper bridging `α ≤ num / (c * M)` and `a₁ ≤ u₁ / M, a₂ ≤ u₂ / M, a₃ ≤ u₃ / M` to
`200 * (α / √(1 - a₁² - a₂² - a₃²)) ≤ max 40 (ceilRatioInt num c radMax)`. -/
theorem ceil_two_hundred_div_sqrt_3d {M u₁ u₂ u₃ c : ℕ} {num : ℤ} {a₁ a₂ a₃ α : ℝ}
    (hM : 0 < M) (hc : 0 < c) (hu_ball : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 < M ^ 2)
    (ha₁0 : 0 ≤ a₁) (ha₁ : a₁ ≤ (u₁ : ℝ) / M)
    (ha₂0 : 0 ≤ a₂) (ha₂ : a₂ ≤ (u₂ : ℝ) / M)
    (ha₃0 : 0 ≤ a₃) (ha₃ : a₃ ≤ (u₃ : ℝ) / M)
    (hα : α ≤ (num : ℝ) / ((c : ℝ) * (M : ℝ))) :
    200 * (α / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2)) ≤
      (max 40 (ceilRatioInt num c (M * M - u₁ * u₁ - u₂ * u₂ - u₃ * u₃)) : ℝ) := by
  have hrad_pos : 0 < M * M - u₁ * u₁ - u₂ * u₂ - u₃ * u₃ := by
    have : u₁ * u₁ + u₂ * u₂ + u₃ * u₃ < M * M := by simpa [sq] using hu_ball
    omega
  have hu_rad : 0 < 1 - ((u₁ : ℝ) / M) ^ 2 - ((u₂ : ℝ) / M) ^ 2 - ((u₃ : ℝ) / M) ^ 2 := by
    have := ball3_lt_one_of_nat_sq hM hu_ball
    linarith
  have ha_sq1 : a₁ ^ 2 ≤ ((u₁ : ℝ) / M) ^ 2 := by nlinarith
  have ha_sq2 : a₂ ^ 2 ≤ ((u₂ : ℝ) / M) ^ 2 := by nlinarith
  have ha_sq3 : a₃ ^ 2 ≤ ((u₃ : ℝ) / M) ^ 2 := by nlinarith
  have hsqrt_le :
      Real.sqrt (1 - ((u₁ : ℝ) / M) ^ 2 - ((u₂ : ℝ) / M) ^ 2 - ((u₃ : ℝ) / M) ^ 2) ≤
        Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsqrt_u_pos :
      0 < Real.sqrt (1 - ((u₁ : ℝ) / M) ^ 2 - ((u₂ : ℝ) / M) ^ 2 - ((u₃ : ℝ) / M) ^ 2) :=
    Real.sqrt_pos.mpr hu_rad
  have hsqrt_a_pos : 0 < Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2) :=
    lt_of_lt_of_le hsqrt_u_pos hsqrt_le
  rcases le_or_gt α 0 with hα0 | hα0
  · have hdiv_le : 200 * (α / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2)) ≤ 0 := by
      have : α / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hα0 hsqrt_a_pos.le
      linarith
    have h40 : (0 : ℝ) ≤
        (max 40 (ceilRatioInt num c (M * M - u₁ * u₁ - u₂ * u₂ - u₃ * u₃)) : ℝ) := by
      exact_mod_cast
        (by omega : 0 ≤ max 40 (ceilRatioInt num c (M * M - u₁ * u₁ - u₂ * u₂ - u₃ * u₃)))
    exact hdiv_le.trans h40
  · have hdiv : α / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2) ≤
        ((num : ℝ) / ((c : ℝ) * (M : ℝ))) /
          Real.sqrt (1 - ((u₁ : ℝ) / M) ^ 2 - ((u₂ : ℝ) / M) ^ 2 - ((u₃ : ℝ) / M) ^ 2) := by
      have h1 : α / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2) ≤
          ((num : ℝ) / ((c : ℝ) * (M : ℝ))) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2) :=
        div_le_div_of_nonneg_right hα hsqrt_a_pos.le
      have hnum_pos : 0 < (num : ℝ) / ((c : ℝ) * (M : ℝ)) := lt_of_lt_of_le hα0 hα
      have h2 : ((num : ℝ) / ((c : ℝ) * (M : ℝ))) / Real.sqrt (1 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2) ≤
          ((num : ℝ) / ((c : ℝ) * (M : ℝ))) /
            Real.sqrt
              (1 - ((u₁ : ℝ) / M) ^ 2 - ((u₂ : ℝ) / M) ^ 2 - ((u₃ : ℝ) / M) ^ 2) := by
        rw [div_le_div_iff₀ hsqrt_a_pos hsqrt_u_pos]
        exact mul_le_mul_of_nonneg_left hsqrt_le hnum_pos.le
      exact h1.trans h2
    have hceil := div_sqrt_le_ceilRatioInt hc hM hrad_pos (num := num)
    rw [← corner_rad3_eq hM hu_ball] at hceil
    have hceil' : ((num : ℝ) / ((c : ℝ) * (M : ℝ))) /
        Real.sqrt (1 - ((u₁ : ℝ) / M) ^ 2 - ((u₂ : ℝ) / M) ^ 2 - ((u₃ : ℝ) / M) ^ 2) ≤
        (ceilRatioInt num c (M * M - u₁ * u₁ - u₂ * u₂ - u₃ * u₃) : ℝ) / 200 :=
      (div_le_iff₀ hsqrt_u_pos).mpr hceil
    have hmax : (ceilRatioInt num c (M * M - u₁ * u₁ - u₂ * u₂ - u₃ * u₃) : ℝ) ≤
        (max 40 (ceilRatioInt num c (M * M - u₁ * u₁ - u₂ * u₂ - u₃ * u₃)) : ℝ) := by
      exact_mod_cast le_max_right 40 _
    linarith

end Papers.arxiv_2104_10005
