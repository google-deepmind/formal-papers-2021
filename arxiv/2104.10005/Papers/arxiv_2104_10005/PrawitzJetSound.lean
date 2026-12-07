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

public import Papers.arxiv_2104_10005.PrawitzCert

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Soundness of Fixed-Point Interval Arithmetic (`FIv`) and Core Second-Order Jets (`Jet2`)

This module proves the analytic soundness of all fixed-point interval arithmetic (`FIv`) operations
and core second-order automatic-differentiation (`Jet2`) combinators defined in `PrawitzCert.lean`
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2104_10005

open Set

/-! ## Interval Enclosure Predicate and Rounding Lemmas -/

/-- Fixed-point enclosure predicate: `r ∈ [iv.lo / 10^9, iv.hi / 10^9]`. -/
def MemFIv (r : ℝ) (iv : FIv) : Prop :=
  (iv.lo : ℝ) / (fpScale : ℝ) ≤ r ∧ r ≤ (iv.hi : ℝ) / (fpScale : ℝ)

/-- Unapplied definitional equality for `MemFIv`. -/
theorem memFIv_def :
    MemFIv = fun (r : ℝ) (iv : FIv) ↦
      (iv.lo : ℝ) / (fpScale : ℝ) ≤ r ∧ r ≤ (iv.hi : ℝ) / (fpScale : ℝ) := by rfl

/-- Characterization of `MemFIv`. -/
theorem memFIv_iff (r : ℝ) (iv : FIv) :
    MemFIv r iv ↔ (iv.lo : ℝ) / (fpScale : ℝ) ≤ r ∧ r ≤ (iv.hi : ℝ) / (fpScale : ℝ) := by rfl

/-- Positivity of the fixed-point scale `fpScale`. -/
theorem fpScale_pos : (0 : ℝ) < (fpScale : ℝ) := by
  rw [fpScale_def]; norm_num

/-- Cast equality between `fpScaleZ` and `fpScale`. -/
theorem fpScaleZ_cast : (fpScaleZ : ℝ) = (fpScale : ℝ) := by
  rw [fpScaleZ_def, fpScale_def]; norm_num

/-- Agreement of `iMin` with `min`. -/
theorem iMin_eq_min (a b : ℤ) : iMin a b = min a b := by
  rw [iMin_def]
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

/-- Agreement of `iMax` with `max`. -/
theorem iMax_eq_max (a b : ℤ) : iMax a b = max a b := by
  rw [iMax_def]
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_not_ge h)).symm

/-- Agreement of `iAbs` with `abs`. -/
theorem iAbs_eq_abs (a : ℤ) : iAbs a = |a| := by
  rw [iAbs_def]
  split_ifs with h
  · exact (abs_of_nonneg h).symm
  · exact (abs_of_neg (lt_of_not_ge h)).symm

/-- Floor division lower bound for positive denominators. -/
theorem fFloor_le_div (num : ℤ) {den : ℤ} (hden : 0 < den) :
    (fFloor num den : ℝ) ≤ (num : ℝ) / (den : ℝ) := by
  rw [fFloor_def]
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  rw [le_div_iff₀ hdenR]
  have h1 : Int.ediv num den * den ≤ num := Int.ediv_mul_le num (ne_of_gt hden)
  exact_mod_cast h1

/-- Ceiling division upper bound for positive denominators. -/
theorem div_le_fCeil (num : ℤ) {den : ℤ} (hden : 0 < den) :
    (num : ℝ) / (den : ℝ) ≤ (fCeil num den : ℝ) := by
  rw [fCeil_def]
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  rw [div_le_iff₀ hdenR]
  have hmod : (num + den - 1) % den < den := Int.emod_lt_of_pos _ hden
  have hdiv : Int.ediv (num + den - 1) den * den + (num + den - 1) % den = num + den - 1 := by
    rw [mul_comm]; exact Int.mul_ediv_add_emod (num + den - 1) den
  have h1 : num ≤ Int.ediv (num + den - 1) den * den := by omega
  exact_mod_cast h1

private lemma fFloor_nonneg {num den : ℤ} (hnum : 0 ≤ num) (hden : 0 < den) :
    0 ≤ fFloor num den := by
  rw [fFloor_def]
  exact Int.ediv_nonneg hnum (le_of_lt hden)

private lemma fCeil_nonneg {num den : ℤ} (hnum : 0 ≤ num) (hden : 0 < den) :
    0 ≤ fCeil num den := by
  rw [fCeil_def]
  exact Int.ediv_nonneg (by omega) (le_of_lt hden)

/-- Monotonicity of `MemFIv` under interval widening. -/
theorem MemFIv.mono {r : ℝ} {a b : FIv} (hr : MemFIv r a) (hlo : b.lo ≤ a.lo)
    (hhi : a.hi ≤ b.hi) : MemFIv r b := by
  rw [memFIv_iff] at hr ⊢
  have hs := fpScale_pos
  have hloR : (b.lo : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast hlo
  have hhiR : (a.hi : ℝ) ≤ (b.hi : ℝ) := by exact_mod_cast hhi
  exact ⟨le_trans (div_le_div_of_nonneg_right hloR hs.le) hr.1,
    le_trans hr.2 (div_le_div_of_nonneg_right hhiR hs.le)⟩

/-- Endpoint ordering from an inhabited interval. -/
theorem MemFIv.lo_le_hi {r : ℝ} {a : FIv} (hr : MemFIv r a) : a.lo ≤ a.hi := by
  rw [memFIv_iff] at hr
  have h : (a.lo : ℝ) / (fpScale : ℝ) ≤ (a.hi : ℝ) / (fpScale : ℝ) := le_trans hr.1 hr.2
  have h' : (a.lo : ℝ) ≤ (a.hi : ℝ) := (div_le_div_iff_of_pos_right fpScale_pos).mp h
  exact_mod_cast h'

/-- Exact scaled integer membership `MemFIv (k / 10^9) ⟨k, k⟩`. -/
theorem memFIv_pt (k : ℤ) : MemFIv ((k : ℝ) / (fpScale : ℝ)) ⟨k, k⟩ :=
  ⟨le_rfl, le_rfl⟩

/-- Exact unit enclosure `MemFIv 1 ⟨fpScaleZ, fpScaleZ⟩`. -/
theorem memFIv_one : MemFIv (1 : ℝ) ⟨fpScaleZ, fpScaleZ⟩ := by
  rw [memFIv_iff, fpScaleZ_cast, div_self fpScale_pos.ne']; exact ⟨le_rfl, le_rfl⟩

/-- Exact zero enclosure `MemFIv 0 ⟨0, 0⟩`. -/
theorem memFIv_zero : MemFIv (0 : ℝ) ⟨0, 0⟩ := by simp [memFIv_iff]

/-- Soundness of `fConst`. -/
theorem memFIv_fConst (n : ℤ) {d : ℕ} (hd : 0 < d) :
    MemFIv ((n : ℝ) / (d : ℝ)) (fConst n d) := by
  rw [memFIv_iff]
  have hs := fpScale_pos
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  constructor
  · have h := fFloor_le_div (n * fpScaleZ) hdZ
    rw [div_le_iff₀ hs]
    calc (fFloor (n * fpScaleZ) (d : ℤ) : ℝ)
        ≤ ((n * fpScaleZ : ℤ) : ℝ) / (d : ℝ) := by simpa using h
      _ = (n : ℝ) / (d : ℝ) * (fpScale : ℝ) := by push_cast; rw [fpScaleZ_cast]; ring
  · have h := div_le_fCeil (n * fpScaleZ) hdZ
    rw [le_div_iff₀ hs]
    calc (n : ℝ) / (d : ℝ) * (fpScale : ℝ)
        = ((n * fpScaleZ : ℤ) : ℝ) / (d : ℝ) := by push_cast; rw [fpScaleZ_cast]; ring
      _ ≤ (fCeil (n * fpScaleZ) (d : ℤ) : ℝ) := by simpa using h

/-- Soundness of `fOfInt`. -/
theorem memFIv_fOfInt (k : ℤ) : MemFIv (k : ℝ) (fOfInt k) := by
  rw [memFIv_iff]
  have hs : (fpScale : ℝ) ≠ 0 := fpScale_pos.ne'
  change ((k * fpScaleZ : ℤ) : ℝ) / (fpScale : ℝ) ≤ (k : ℝ) ∧
    (k : ℝ) ≤ ((k * fpScaleZ : ℤ) : ℝ) / (fpScale : ℝ)
  push_cast
  rw [fpScaleZ_cast, mul_div_cancel_right₀ _ hs]
  exact ⟨le_rfl, le_rfl⟩

/-- Soundness of `fPi`. -/
theorem memFIv_fPi : MemFIv Real.pi fPi := by
  rw [memFIv_iff, fPi_def]
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hS : (fpScale : ℝ) = 1000000000 := by rw [fpScale_def]; norm_num
  rw [hS]
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

/-- Soundness of `fHalfPi`. -/
theorem memFIv_fHalfPi : MemFIv (Real.pi / 2) fHalfPi := by
  rw [memFIv_iff, fHalfPi_def]
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hS : (fpScale : ℝ) = 1000000000 := by rw [fpScale_def]; norm_num
  rw [hS]
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

/-- Soundness of `fAdd`. -/
theorem memFIv_fAdd {x y : ℝ} {a b : FIv} (hx : MemFIv x a) (hy : MemFIv y b) :
    MemFIv (x + y) (fAdd a b) := by
  rw [memFIv_iff] at hx hy ⊢
  rw [fAdd_def]; dsimp only
  push_cast; rw [add_div, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

/-- Soundness of `fSub`. -/
theorem memFIv_fSub {x y : ℝ} {a b : FIv} (hx : MemFIv x a) (hy : MemFIv y b) :
    MemFIv (x - y) (fSub a b) := by
  rw [memFIv_iff] at hx hy ⊢
  rw [fSub_def]; dsimp only
  push_cast; rw [sub_div, sub_div]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

/-- Soundness of `fNeg`. -/
theorem memFIv_fNeg {x : ℝ} {a : FIv} (hx : MemFIv x a) : MemFIv (-x) (fNeg a) := by
  rw [memFIv_iff] at hx ⊢
  rw [fNeg_def]; dsimp only
  push_cast; rw [neg_div, neg_div]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

/-- Soundness of `fDivPos`. -/
theorem memFIv_fDivPos {x : ℝ} {a : FIv} {k : ℤ} (hx : MemFIv x a) (hk : 0 < k) :
    MemFIv (x / (k : ℝ)) (fDivPos a k) := by
  rw [memFIv_iff] at hx ⊢
  rw [fDivPos_def]; dsimp only
  have hs := fpScale_pos
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  constructor
  · calc (fFloor a.lo k : ℝ) / (fpScale : ℝ)
        ≤ ((a.lo : ℝ) / (k : ℝ)) / (fpScale : ℝ) :=
          div_le_div_of_nonneg_right (fFloor_le_div a.lo hk) hs.le
      _ = ((a.lo : ℝ) / (fpScale : ℝ)) / (k : ℝ) := by ring
      _ ≤ x / (k : ℝ) := div_le_div_of_nonneg_right hx.1 hkR.le
  · calc x / (k : ℝ)
        ≤ ((a.hi : ℝ) / (fpScale : ℝ)) / (k : ℝ) := div_le_div_of_nonneg_right hx.2 hkR.le
      _ = ((a.hi : ℝ) / (k : ℝ)) / (fpScale : ℝ) := by ring
      _ ≤ (fCeil a.hi k : ℝ) / (fpScale : ℝ) :=
          div_le_div_of_nonneg_right (div_le_fCeil a.hi hk) hs.le

private lemma prod_mem_corners {x y a₁ a₂ b₁ b₂ : ℝ}
    (hx : a₁ ≤ x ∧ x ≤ a₂) (hy : b₁ ≤ y ∧ y ≤ b₂) :
    min (min (a₁ * b₁) (a₁ * b₂)) (min (a₂ * b₁) (a₂ * b₂)) ≤ x * y ∧
    x * y ≤ max (max (a₁ * b₁) (a₁ * b₂)) (max (a₂ * b₁) (a₂ * b₂)) := by
  constructor
  · rcases le_or_gt 0 x with hx0 | hx0
    · rcases le_or_gt 0 b₁ with hb1 | hb1
      · exact le_trans (min_le_of_left_le (min_le_left _ _)) (mul_le_mul hx.1 hy.1 hb1 hx0)
      · calc min (min (a₁ * b₁) (a₁ * b₂)) (min (a₂ * b₁) (a₂ * b₂))
            ≤ a₂ * b₁ := min_le_of_right_le (min_le_left _ _)
          _ ≤ x * b₁ := mul_le_mul_of_nonpos_right hx.2 hb1.le
          _ ≤ x * y := mul_le_mul_of_nonneg_left hy.1 hx0
    · rcases le_or_gt 0 b₂ with hb2 | hb2
      · calc min (min (a₁ * b₁) (a₁ * b₂)) (min (a₂ * b₁) (a₂ * b₂))
            ≤ a₁ * b₂ := min_le_of_left_le (min_le_right _ _)
          _ ≤ x * b₂ := mul_le_mul_of_nonneg_right hx.1 hb2
          _ ≤ x * y := mul_le_mul_of_nonpos_left hy.2 hx0.le
      · calc min (min (a₁ * b₁) (a₁ * b₂)) (min (a₂ * b₁) (a₂ * b₂))
            ≤ a₂ * b₂ := min_le_of_right_le (min_le_right _ _)
          _ ≤ x * b₂ := mul_le_mul_of_nonpos_right hx.2 hb2.le
          _ ≤ x * y := mul_le_mul_of_nonpos_left hy.2 hx0.le
  · rcases le_or_gt 0 x with hx0 | hx0
    · rcases le_or_gt 0 b₂ with hb2 | hb2
      · calc x * y ≤ x * b₂ := mul_le_mul_of_nonneg_left hy.2 hx0
          _ ≤ a₂ * b₂ := mul_le_mul_of_nonneg_right hx.2 hb2
          _ ≤ _ := le_max_of_le_right (le_max_right _ _)
      · calc x * y ≤ x * b₂ := mul_le_mul_of_nonneg_left hy.2 hx0
          _ ≤ a₁ * b₂ := mul_le_mul_of_nonpos_right hx.1 hb2.le
          _ ≤ _ := le_max_of_le_left (le_max_right _ _)
    · rcases le_or_gt 0 b₁ with hb1 | hb1
      · calc x * y ≤ x * b₁ := mul_le_mul_of_nonpos_left hy.1 hx0.le
          _ ≤ a₂ * b₁ := mul_le_mul_of_nonneg_right hx.2 hb1
          _ ≤ _ := le_max_of_le_right (le_max_left _ _)
      · calc x * y ≤ x * b₁ := mul_le_mul_of_nonpos_left hy.1 hx0.le
          _ ≤ a₁ * b₁ := mul_le_mul_of_nonpos_right hx.1 hb1.le
          _ ≤ _ := le_max_of_le_left (le_max_left _ _)

/-- Soundness of `fMul`. -/
theorem memFIv_fMul {x y : ℝ} {a b : FIv} (hx : MemFIv x a) (hy : MemFIv y b) :
    MemFIv (x * y) (fMul a b) := by
  rw [memFIv_iff] at hx hy ⊢
  have hs := fpScale_pos
  have hsZ : (0 : ℤ) < fpScaleZ := by rw [fpScaleZ_def]; norm_num
  have hxs : (a.lo : ℝ) ≤ x * (fpScale : ℝ) ∧ x * (fpScale : ℝ) ≤ (a.hi : ℝ) :=
    ⟨(div_le_iff₀ hs).mp hx.1, (le_div_iff₀ hs).mp hx.2⟩
  have hys : (b.lo : ℝ) ≤ y * (fpScale : ℝ) ∧ y * (fpScale : ℝ) ≤ (b.hi : ℝ) :=
    ⟨(div_le_iff₀ hs).mp hy.1, (le_div_iff₀ hs).mp hy.2⟩
  have hcorn := prod_mem_corners hxs hys
  have hprod : (x * (fpScale : ℝ)) * (y * (fpScale : ℝ)) = x * y * ((fpScale : ℝ) * fpScale) := by
    ring
  rw [hprod] at hcorn
  rw [fMul_def]; dsimp only
  rw [iMin_eq_min, iMin_eq_min, iMin_eq_min, iMax_eq_max, iMax_eq_max, iMax_eq_max]
  constructor
  · have hfl := fFloor_le_div
      (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))) hsZ
    calc (fFloor (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)))
            fpScaleZ : ℝ) / (fpScale : ℝ)
        ≤ (((min (min (a.lo * b.lo) (a.lo * b.hi))
            (min (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℝ) / (fpScaleZ : ℝ)) / (fpScale : ℝ) :=
          div_le_div_of_nonneg_right hfl hs.le
      _ = (min (min ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi))
            (min ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi))) / ((fpScale : ℝ) * fpScale) := by
          push_cast [Int.cast_min]; rw [fpScaleZ_cast, div_div]
      _ ≤ (x * y * ((fpScale : ℝ) * fpScale)) / ((fpScale : ℝ) * fpScale) :=
          div_le_div_of_nonneg_right hcorn.1 (by positivity)
      _ = x * y := mul_div_cancel_right₀ _ (by positivity)
  · have hcl := div_le_fCeil
      (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))) hsZ
    calc x * y
        = (x * y * ((fpScale : ℝ) * fpScale)) / ((fpScale : ℝ) * fpScale) :=
          (mul_div_cancel_right₀ _ (by positivity)).symm
      _ ≤ (max (max ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi))
            (max ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi))) / ((fpScale : ℝ) * fpScale) :=
          div_le_div_of_nonneg_right hcorn.2 (by positivity)
      _ = (((max (max (a.lo * b.lo) (a.lo * b.hi))
            (max (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℝ) / (fpScaleZ : ℝ)) / (fpScale : ℝ) := by
          push_cast [Int.cast_max]; rw [fpScaleZ_cast, div_div]
      _ ≤ (fCeil (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)))
            fpScaleZ : ℝ) / (fpScale : ℝ) :=
          div_le_div_of_nonneg_right hcl hs.le

/-- Soundness of `fMulNN` for nonnegative intervals. -/
theorem memFIv_fMulNN {x y : ℝ} {a b : FIv} (hx : MemFIv x a) (hy : MemFIv y b)
    (ha : 0 ≤ a.lo) (hb : 0 ≤ b.lo) : MemFIv (x * y) (fMulNN a b) := by
  rw [memFIv_iff] at hx hy ⊢
  rw [fMulNN_def]; dsimp only
  have hs := fpScale_pos
  have hsZ : (0 : ℤ) < fpScaleZ := by rw [fpScaleZ_def]; norm_num
  have haR : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) ≤ (b.lo : ℝ) := by exact_mod_cast hb
  have hx0 : 0 ≤ x := le_trans (div_nonneg haR hs.le) hx.1
  have hy0 : 0 ≤ y := le_trans (div_nonneg hbR hs.le) hy.1
  have hxs1 : (a.lo : ℝ) ≤ x * (fpScale : ℝ) := (div_le_iff₀ hs).mp hx.1
  have hxs2 : x * (fpScale : ℝ) ≤ (a.hi : ℝ) := (le_div_iff₀ hs).mp hx.2
  have hys1 : (b.lo : ℝ) ≤ y * (fpScale : ℝ) := (div_le_iff₀ hs).mp hy.1
  have hys2 : y * (fpScale : ℝ) ≤ (b.hi : ℝ) := (le_div_iff₀ hs).mp hy.2
  constructor
  · calc (fFloor (a.lo * b.lo) fpScaleZ : ℝ) / (fpScale : ℝ)
        ≤ (((a.lo * b.lo : ℤ) : ℝ) / (fpScaleZ : ℝ)) / (fpScale : ℝ) :=
          div_le_div_of_nonneg_right (fFloor_le_div _ hsZ) hs.le
      _ = ((a.lo : ℝ) * (b.lo : ℝ)) / ((fpScale : ℝ) * fpScale) := by
          push_cast; rw [fpScaleZ_cast, div_div]
      _ ≤ ((x * (fpScale : ℝ)) * (y * (fpScale : ℝ))) / ((fpScale : ℝ) * fpScale) :=
          div_le_div_of_nonneg_right (mul_le_mul hxs1 hys1 hbR (by positivity)) (by positivity)
      _ = x * y := by field_simp
  · calc x * y
        = ((x * (fpScale : ℝ)) * (y * (fpScale : ℝ))) / ((fpScale : ℝ) * fpScale) := by
          field_simp
      _ ≤ ((a.hi : ℝ) * (b.hi : ℝ)) / ((fpScale : ℝ) * fpScale) :=
          div_le_div_of_nonneg_right
            (mul_le_mul hxs2 hys2 (by positivity) (le_trans haR (le_trans hxs1 hxs2)))
            (by positivity)
      _ = (((a.hi * b.hi : ℤ) : ℝ) / (fpScaleZ : ℝ)) / (fpScale : ℝ) := by
          push_cast; rw [fpScaleZ_cast, div_div]
      _ ≤ (fCeil (a.hi * b.hi) fpScaleZ : ℝ) / (fpScale : ℝ) :=
          div_le_div_of_nonneg_right (div_le_fCeil _ hsZ) hs.le

private lemma fMulNN_lo_nonneg {a b : FIv} (ha : 0 ≤ a.lo) (hb : 0 ≤ b.lo) :
    0 ≤ (fMulNN a b).lo := by
  rw [fMulNN_def]
  exact fFloor_nonneg (mul_nonneg ha hb) (by rw [fpScaleZ_def]; norm_num)

/-- Soundness of `fSqNN`. -/
theorem memFIv_fSqNN {x : ℝ} {a : FIv} (hx : MemFIv x a) (ha : 0 ≤ a.lo) :
    MemFIv (x * x) (fSqNN a) :=
  memFIv_fMulNN hx hx ha ha

private lemma fSqNN_lo_nonneg {a : FIv} (ha : 0 ≤ a.lo) : 0 ≤ (fSqNN a).lo :=
  fMulNN_lo_nonneg ha ha

private lemma memFIv_inv_pos_aux {x : ℝ} {a : FIv} (hx : MemFIv x a) (hpos : 0 < a.lo) :
    MemFIv x⁻¹ ⟨fFloor (fpScaleZ * fpScaleZ) a.hi, fCeil (fpScaleZ * fpScaleZ) a.lo⟩ := by
  have hs := fpScale_pos
  have hhi_pos : 0 < a.hi := lt_of_lt_of_le hpos hx.lo_le_hi
  rw [memFIv_iff] at hx ⊢
  have hloR : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast hpos
  have hhiR : (0 : ℝ) < (a.hi : ℝ) := by exact_mod_cast hhi_pos
  have hx_pos : 0 < x := lt_of_lt_of_le (div_pos hloR hs) hx.1
  have hsq_nn : (0 : ℝ) ≤ ((fpScaleZ * fpScaleZ : ℤ) : ℝ) / (a.hi : ℝ) := by
    push_cast; rw [fpScaleZ_cast]; positivity
  have hsq_lo_nn : (0 : ℝ) ≤ ((fpScaleZ * fpScaleZ : ℤ) : ℝ) / (a.lo : ℝ) := by
    push_cast; rw [fpScaleZ_cast]; positivity
  constructor
  · have hfl := fFloor_le_div (fpScaleZ * fpScaleZ) hhi_pos
    rw [div_le_iff₀ hs, inv_eq_one_div, one_div_mul_eq_div, le_div_iff₀ hx_pos]
    calc (fFloor (fpScaleZ * fpScaleZ) a.hi : ℝ) * x
        ≤ (((fpScaleZ * fpScaleZ : ℤ) : ℝ) / (a.hi : ℝ)) * ((a.hi : ℝ) / (fpScale : ℝ)) :=
          mul_le_mul hfl hx.2 hx_pos.le hsq_nn
      _ = (fpScale : ℝ) := by push_cast; rw [fpScaleZ_cast]; field_simp
  · have hcl := div_le_fCeil (fpScaleZ * fpScaleZ) hpos
    rw [inv_eq_one_div, div_le_div_iff₀ hx_pos hs, one_mul]
    calc (fpScale : ℝ)
        = (((fpScaleZ * fpScaleZ : ℤ) : ℝ) / (a.lo : ℝ)) * ((a.lo : ℝ) / (fpScale : ℝ)) := by
          push_cast; rw [fpScaleZ_cast]; field_simp
      _ ≤ (fCeil (fpScaleZ * fpScaleZ) a.lo : ℝ) * x :=
          mul_le_mul hcl hx.1 (div_nonneg hloR.le hs.le) (le_trans hsq_lo_nn hcl)

/-- Soundness of `fInvPi`. -/
theorem memFIv_fInvPi : MemFIv (1 / Real.pi) fInvPi := by
  have h := memFIv_inv_pos_aux memFIv_fPi (by rw [fPi_def]; norm_num)
  rw [fInvPi_def, one_div]
  rw [fPi_def] at h
  exact h

/-- Soundness of `fInv` for intervals bounded away from zero. -/
theorem memFIv_fInv {x : ℝ} {a : FIv} (hx : MemFIv x a) (h0 : 0 < a.lo ∨ a.hi < 0) :
    MemFIv x⁻¹ (fInv a) := by
  have hlo_hi := hx.lo_le_hi
  rw [fInv_def]
  rcases h0 with hpos | hneg
  · simp only [hpos, ↓reduceIte]
    exact memFIv_inv_pos_aux hx hpos
  · have hnot : ¬ (0 < a.lo) := by omega
    simp only [hnot, ↓reduceIte]
    have hinv := memFIv_inv_pos_aux (memFIv_fNeg hx) (by rw [fNeg_def]; dsimp; omega)
    have hres := memFIv_fNeg hinv
    rw [fNeg_def] at hres ⊢
    rw [fNeg_def] at hres
    simpa [inv_neg, neg_neg] using hres

/-- Soundness of `fAbs`. -/
theorem memFIv_fAbs {x : ℝ} {a : FIv} (hx : MemFIv x a) : MemFIv |x| (fAbs a) := by
  have hs := fpScale_pos
  rw [memFIv_iff] at hx
  rw [fAbs_def]
  split_ifs with h1 h2
  · have hx0 : 0 ≤ x := le_trans (div_nonneg (by exact_mod_cast h1) hs.le) hx.1
    rw [abs_of_nonneg hx0]; exact hx
  · have hx0 : x ≤ 0 := le_trans hx.2 (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2) hs.le)
    rw [abs_of_nonpos hx0, memFIv_iff]
    push_cast; rw [neg_div, neg_div]
    exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
  · rw [memFIv_iff, iMax_eq_max]
    push_cast [Int.cast_max]
    constructor
    · simp [abs_nonneg]
    · rw [abs_le]
      constructor
      · rw [neg_le]
        calc -x ≤ -(a.lo : ℝ) / (fpScale : ℝ) := by rw [neg_div]; exact neg_le_neg hx.1
          _ ≤ max (-(a.lo : ℝ)) (a.hi : ℝ) / (fpScale : ℝ) :=
              div_le_div_of_nonneg_right (le_max_left _ _) hs.le
      · exact le_trans hx.2 (div_le_div_of_nonneg_right (le_max_right _ _) hs.le)

/-- Nonnegativity of `(fAbs a).lo`. -/
theorem fAbs_lo_nonneg (a : FIv) : 0 ≤ (fAbs a).lo := by
  rw [fAbs_def a]
  split_ifs with h1 h2
  · exact h1
  · dsimp; omega
  · dsimp; omega

/-- Soundness of `fClampLo`. -/
theorem memFIv_fClampLo {x : ℝ} {a : FIv} {c : ℤ} (hx : MemFIv x a)
    (hc : (c : ℝ) / (fpScale : ℝ) ≤ x) : MemFIv x (fClampLo a c) := by
  rw [memFIv_iff] at hx ⊢
  rw [fClampLo_def]
  rw [iMax_eq_max, iMax_eq_max]; push_cast [Int.cast_max]
  constructor
  · rw [div_le_iff₀ fpScale_pos, max_le_iff]
    exact ⟨(div_le_iff₀ fpScale_pos).mp hx.1, (div_le_iff₀ fpScale_pos).mp hc⟩
  · exact le_trans hx.2 (div_le_div_of_nonneg_right (le_max_left _ _) fpScale_pos.le)

/-- Lower endpoint bound for `fClampLo`. -/
theorem le_fClampLo_lo (a : FIv) (c : ℤ) : c ≤ (fClampLo a c).lo := by
  rw [fClampLo_def a c]; dsimp; rw [iMax_eq_max]; exact le_max_right _ _

/-- Soundness of `fClampHi`. -/
theorem memFIv_fClampHi {x : ℝ} {a : FIv} {c : ℤ} (hx : MemFIv x a)
    (hc : x ≤ (c : ℝ) / (fpScale : ℝ)) : MemFIv x (fClampHi a c) := by
  rw [memFIv_iff] at hx ⊢
  rw [fClampHi_def]
  rw [iMin_eq_min, iMin_eq_min]; push_cast [Int.cast_min]
  constructor
  · exact le_trans (div_le_div_of_nonneg_right (min_le_left _ _) fpScale_pos.le) hx.1
  · rw [le_div_iff₀ fpScale_pos, le_min_iff]
    exact ⟨(le_div_iff₀ fpScale_pos).mp hx.2, (le_div_iff₀ fpScale_pos).mp hc⟩

/-- Nonnegativity of `(fPowNN a n).lo`. -/
theorem fPowNN_lo_nonneg {a : FIv} (ha : 0 ≤ a.lo) : ∀ n : ℕ, 0 ≤ (fPowNN a n).lo
  | 0 => by rw [fPowNN_zero, fpScaleZ_def]; norm_num
  | n + 1 => fMulNN_lo_nonneg (fPowNN_lo_nonneg ha n) ha

/-- Soundness of `fPowNN`. -/
theorem memFIv_fPowNN {x : ℝ} {a : FIv} (hx : MemFIv x a) (ha : 0 ≤ a.lo) :
    ∀ n : ℕ, MemFIv (x ^ n) (fPowNN a n)
  | 0 => by rw [pow_zero, fPowNN_zero]; exact memFIv_one
  | n + 1 => by
    rw [pow_succ, fPowNN_succ]
    exact memFIv_fMulNN (memFIv_fPowNN hx ha n) hx (fPowNN_lo_nonneg ha n) ha

/-! ## Elementary Taylor Inequalities and Transcendental Enclosures -/

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x ≥ 0, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0) (hd : ∀ x ≥ 0, 0 ≤ f' x) :
    ∀ x ≥ 0, 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun y hy ↦ (hf y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hf y (interior_subset hy)).hasDerivWithinAt)
      (fun y hy ↦ hd y (interior_subset hy))
  exact le_trans h0 (hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx)

private lemma exp_neg_taylor_rem_nonneg (n : ℕ) :
    ∀ y ≥ 0, 0 ≤ (-1 : ℝ) ^ n *
      (Real.exp (-y) - ∑ k ∈ Finset.range n, (-y) ^ k / (Nat.factorial k : ℝ)) := by
  induction n with
  | zero => intro y _; simp [Real.exp_nonneg]
  | succ n ih =>
    intro y hy
    let g : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ (n + 1) *
      (Real.exp (-t) - ∑ k ∈ Finset.range (n + 1), (-t) ^ k / (Nat.factorial k : ℝ))
    let g' : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ n *
      (Real.exp (-t) - ∑ k ∈ Finset.range n, (-t) ^ k / (Nat.factorial k : ℝ))
    have hg0 : 0 ≤ g 0 := by
      dsimp only [g]; rw [Finset.sum_range_succ']; simp [Real.exp_zero]
    have hderiv : ∀ t ≥ 0, HasDerivAt g (g' t) t := by
      intro t _
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-t)) t :=
        (hasDerivAt_neg t).exp.congr_deriv (by ring)
      have hsum : HasDerivAt
          (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1), (-t) ^ k / (Nat.factorial k : ℝ))
          (-∑ k ∈ Finset.range n, (-t) ^ k / (Nat.factorial k : ℝ)) t := by
        have h1 : HasDerivAt
            (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1), (-t) ^ k / (Nat.factorial k : ℝ))
            (∑ k ∈ Finset.range (n + 1),
              (k : ℝ) * (-t) ^ (k - 1) * (-1) / (Nat.factorial k : ℝ)) t := by
          refine HasDerivAt.fun_sum fun k _ ↦ ?_
          have hp := (hasDerivAt_neg t).pow k
          simpa using hp.div_const (Nat.factorial k : ℝ)
        refine h1.congr_deriv ?_
        rw [Finset.sum_range_succ', ← Finset.sum_neg_distrib]
        simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hk]
      have hsub := (hexp.fun_sub hsum).const_mul ((-1 : ℝ) ^ (n + 1))
      refine hsub.congr_deriv ?_
      dsimp only [g']; rw [pow_succ]; ring
    exact nonneg_of_hasDerivAt_nonneg hderiv hg0 ih y hy

private lemma exp_neg_taylor_bounds {y : ℝ} (hy : 0 ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 + y ^ 6 / 720 - y ^ 7 / 5040 ≤
      Real.exp (-y) ∧
    Real.exp (-y) ≤
      1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 + y ^ 6 / 720 - y ^ 7 / 5040 +
        y ^ 8 / 40320 := by
  have h8 := exp_neg_taylor_rem_nonneg 8 y hy
  have h9 := exp_neg_taylor_rem_nonneg 9 y hy
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h8 h9
  norm_num at h8 h9
  exact ⟨by linarith, by linarith⟩

/-- Soundness of `expNegSmall` for `s ≥ 0`. -/
theorem memFIv_expNegSmall {s : ℤ} (hs : 0 ≤ s) :
    MemFIv (Real.exp (-(s : ℝ) / (fpScale : ℝ))) (expNegSmall s) := by
  let y : ℝ := (s : ℝ) / (fpScale : ℝ)
  have hy0 : 0 ≤ y := div_nonneg (by exact_mod_cast hs) fpScale_pos.le
  have hxb : MemFIv y ⟨s, s⟩ := memFIv_pt s
  have hx2 := memFIv_fMul hxb hxb
  have hx3 := memFIv_fMul hx2 hxb
  have hx4 := memFIv_fMul hx2 hx2
  have hx5 := memFIv_fMul hx4 hxb
  have hx6 := memFIv_fMul hx4 hx2
  have hx7 := memFIv_fMul hx6 hxb
  have hx8 := memFIv_fMul hx4 hx4
  have hloIv := memFIv_fSub (memFIv_fAdd (memFIv_fSub (memFIv_fAdd (memFIv_fSub
    (memFIv_fAdd (memFIv_fSub memFIv_one hxb) (memFIv_fDivPos hx2 (by norm_num : (0 : ℤ) < 2)))
    (memFIv_fDivPos hx3 (by norm_num : (0 : ℤ) < 6)))
    (memFIv_fDivPos hx4 (by norm_num : (0 : ℤ) < 24)))
    (memFIv_fDivPos hx5 (by norm_num : (0 : ℤ) < 120)))
    (memFIv_fDivPos hx6 (by norm_num : (0 : ℤ) < 720)))
    (memFIv_fDivPos hx7 (by norm_num : (0 : ℤ) < 5040))
  have hhiIv := memFIv_fAdd hloIv (memFIv_fDivPos hx8 (by norm_num : (0 : ℤ) < 40320))
  have htb := exp_neg_taylor_bounds hy0
  have heq : -(s : ℝ) / (fpScale : ℝ) = -y := by simp [y, neg_div]
  rw [heq]
  have hp7 : 1 - y + y * y / (2 : ℤ) - y * y * y / (6 : ℤ) + y * y * (y * y) / (24 : ℤ) -
      y * y * (y * y) * y / (120 : ℤ) + y * y * (y * y) * (y * y) / (720 : ℤ) -
      y * y * (y * y) * (y * y) * y / (5040 : ℤ) =
      1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 + y ^ 6 / 720 - y ^ 7 / 5040 := by
    push_cast; ring
  have hp8 : 1 - y + y * y / (2 : ℤ) - y * y * y / (6 : ℤ) + y * y * (y * y) / (24 : ℤ) -
      y * y * (y * y) * y / (120 : ℤ) + y * y * (y * y) * (y * y) / (720 : ℤ) -
      y * y * (y * y) * (y * y) * y / (5040 : ℤ) +
      y * y * (y * y) * (y * y * (y * y)) / (40320 : ℤ) =
      1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 + y ^ 6 / 720 - y ^ 7 / 5040 +
      y ^ 8 / 40320 := by
    push_cast; ring
  rw [memFIv_iff] at hloIv hhiIv ⊢
  rw [expNegSmall_def]; dsimp only
  rw [iMax_eq_max, iMax_eq_max]; push_cast [Int.cast_max]
  constructor
  · rw [div_le_iff₀ fpScale_pos, max_le_iff]
    exact ⟨by positivity,
      (div_le_iff₀ fpScale_pos).mp (le_trans hloIv.1 (by linarith [hp7, htb.1]))⟩
  · exact le_trans (le_trans (by linarith [hp8, htb.2]) hhiIv.2)
      (div_le_div_of_nonneg_right (le_max_right _ _) fpScale_pos.le)

private lemma expNegSmall_lo_nonneg (s : ℤ) : 0 ≤ (expNegSmall s).lo := by
  rw [expNegSmall_def]; dsimp only; rw [iMax_eq_max]; exact le_max_left _ _

/-- Soundness of `expNegPt` for `t ≥ 0`. -/
theorem memFIv_expNegPt {t : ℤ} (ht : 0 ≤ t) :
    MemFIv (Real.exp (-(t : ℝ) / (fpScale : ℝ))) (expNegPt t) := by
  rw [expNegPt_def]; dsimp only
  split_ifs with h1 h2
  · have ht0 : t = 0 := by omega
    subst ht0
    rw [memFIv_iff, fpScaleZ_cast, div_self fpScale_pos.ne']; simp
  · rw [memFIv_iff]
    constructor
    · simp [Real.exp_nonneg]
    · have htR : (32 : ℝ) < (t : ℝ) / (fpScale : ℝ) := by
        rw [lt_div_iff₀ fpScale_pos]
        have : (32 : ℝ) * (fpScaleZ : ℝ) < (t : ℝ) := by exact_mod_cast h2
        linarith [fpScaleZ_cast]
      have h2exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h32 : (fpScale : ℝ) ≤ Real.exp 32 := by
        have hp : (2 : ℝ) ^ 32 ≤ (Real.exp 1) ^ 32 := pow_le_pow_left₀ (by norm_num) h2exp 32
        rw [← Real.exp_nat_mul] at hp
        simp only [Nat.cast_ofNat, mul_one] at hp
        have hnum : (fpScale : ℝ) ≤ (2 : ℝ) ^ 32 := by rw [fpScale_def]; norm_num
        linarith
      have hneg_le : -(t : ℝ) / (fpScale : ℝ) ≤ -32 := by
        rw [neg_div]; linarith
      calc Real.exp (-(t : ℝ) / (fpScale : ℝ))
          ≤ Real.exp (-32) := Real.exp_le_exp.mpr hneg_le
        _ = (Real.exp 32)⁻¹ := Real.exp_neg 32
        _ ≤ (fpScale : ℝ)⁻¹ := inv_anti₀ fpScale_pos h32
        _ = ((1 : ℤ) : ℝ) / (fpScale : ℝ) := by simp [one_div]
  · have h64 : (0 : ℤ) < 64 := by norm_num
    have hfl := memFIv_expNegSmall (fFloor_nonneg ht h64)
    have hcl := memFIv_expNegSmall (fCeil_nonneg ht h64)
    have hle1 : (fFloor t 64 : ℝ) ≤ (t : ℝ) / 64 := by simpa using fFloor_le_div t h64
    have hle2 : (t : ℝ) / 64 ≤ (fCeil t 64 : ℝ) := by simpa using div_le_fCeil t h64
    have he1 : MemFIv (Real.exp (-((t : ℝ) / 64) / (fpScale : ℝ)))
        ⟨(expNegSmall (fCeil t 64)).lo,
         iMax (expNegSmall (fCeil t 64)).lo (expNegSmall (fFloor t 64)).hi⟩ := by
      rw [memFIv_iff] at hfl hcl ⊢
      rw [iMax_eq_max]; push_cast [Int.cast_max]
      constructor
      · exact le_trans hcl.1 (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (neg_le_neg hle2) fpScale_pos.le))
      · exact le_trans (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (neg_le_neg hle1) fpScale_pos.le))
          (le_trans hfl.2 (div_le_div_of_nonneg_right (le_max_right _ _) fpScale_pos.le))
    have hlo0 : 0 ≤ (expNegSmall (fCeil t 64)).lo := expNegSmall_lo_nonneg _
    have he2 := memFIv_fSqNN he1 hlo0
    have he4 := memFIv_fSqNN he2 (fSqNN_lo_nonneg hlo0)
    have he8 := memFIv_fSqNN he4 (fSqNN_lo_nonneg (fSqNN_lo_nonneg hlo0))
    have he16 := memFIv_fSqNN he8 (fSqNN_lo_nonneg (fSqNN_lo_nonneg (fSqNN_lo_nonneg hlo0)))
    have he32 := memFIv_fSqNN he16
      (fSqNN_lo_nonneg (fSqNN_lo_nonneg (fSqNN_lo_nonneg (fSqNN_lo_nonneg hlo0))))
    have he64 := memFIv_fSqNN he32
      (fSqNN_lo_nonneg (fSqNN_lo_nonneg (fSqNN_lo_nonneg (fSqNN_lo_nonneg
        (fSqNN_lo_nonneg hlo0)))))
    convert he64 using 1
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add, ← Real.exp_add]
    congr 1; ring

/-- Soundness of `fExpNonpos` for nonpositive inputs. -/
theorem memFIv_fExpNonpos {x : ℝ} {a : FIv} (hx : MemFIv x a) (hx0 : x ≤ 0) :
    MemFIv (Real.exp x) (fExpNonpos a) := by
  have hc : MemFIv x (fClampHi a 0) := memFIv_fClampHi hx (by simpa using hx0)
  have hclohi : (fClampHi a 0).lo ≤ (fClampHi a 0).hi := hc.lo_le_hi
  have hchi0 : (fClampHi a 0).hi ≤ 0 := by
    rw [fClampHi_def]; dsimp only; rw [iMin_eq_min]; exact min_le_right _ _
  have h1 := memFIv_expNegPt (show 0 ≤ -(fClampHi a 0).lo by omega)
  have h2 := memFIv_expNegPt (show 0 ≤ -(fClampHi a 0).hi by omega)
  rw [memFIv_iff] at hc h1 h2 ⊢
  rw [fExpNonpos_def]; dsimp only
  rw [iMax_eq_max]; push_cast [Int.cast_max]
  constructor
  · refine le_trans h1.1 (Real.exp_le_exp.mpr ?_)
    have : -((-(fClampHi a 0).lo : ℤ) : ℝ) / (fpScale : ℝ) =
        ((fClampHi a 0).lo : ℝ) / (fpScale : ℝ) := by push_cast; ring
    linarith [hc.1]
  · refine le_trans (Real.exp_le_exp.mpr ?_)
      (le_trans h2.2 (div_le_div_of_nonneg_right (le_max_right _ _) fpScale_pos.le))
    have : -((-(fClampHi a 0).hi : ℤ) : ℝ) / (fpScale : ℝ) =
        ((fClampHi a 0).hi : ℝ) / (fpScale : ℝ) := by push_cast; ring
    linarith [hc.2]

private lemma trig_taylor_chain_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) ∧
    (0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x) ∧
    (0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)) ∧
    (0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)) ∧
    (0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x) ∧
    (0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x) ∧
    (0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
      x ^ 10 / 3628800)) ∧
    (0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
      x ^ 11 / 39916800)) := by
  have hdPow : ∀ (k : ℕ) (c t : ℝ),
      HasDerivAt (fun s : ℝ ↦ s ^ k / c) ((k : ℝ) * t ^ (k - 1) / c) t := fun k c t ↦
    (hasDerivAt_pow k t).div_const c
  have hc0 : ∀ t ≥ 0, 0 ≤ 1 - Real.cos t := fun t _ ↦ by linarith [Real.cos_le_one t]
  have hs1 : ∀ t ≥ 0, 0 ≤ t - Real.sin t := nonneg_of_hasDerivAt_nonneg
    (fun t _ ↦ ((hasDerivAt_id' t).fun_sub (Real.hasDerivAt_sin t))) (by simp) hc0
  have hc2 : ∀ t ≥ 0, 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := nonneg_of_hasDerivAt_nonneg
    (fun t _ ↦ ((Real.hasDerivAt_cos t).fun_sub
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hdPow 2 2 t))).congr_deriv (by ring))
    (by simp) hs1
  have hs3 : ∀ t ≥ 0, 0 ≤ Real.sin t - (t - t ^ 3 / 6) := nonneg_of_hasDerivAt_nonneg
    (fun t _ ↦ ((Real.hasDerivAt_sin t).fun_sub
      ((hasDerivAt_id' t).fun_sub (hdPow 3 6 t))).congr_deriv (by ring))
    (by simp) hc2
  have hc4 : ∀ t ≥ 0, 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := nonneg_of_hasDerivAt_nonneg
    (fun t _ ↦ ((((hasDerivAt_const t (1 : ℝ)).fun_sub (hdPow 2 2 t)).fun_add
      (hdPow 4 24 t)).fun_sub (Real.hasDerivAt_cos t)).congr_deriv (by ring))
    (by simp) hs3
  have hs5 : ∀ t ≥ 0, 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := nonneg_of_hasDerivAt_nonneg
    (fun t _ ↦ ((((hasDerivAt_id' t).fun_sub (hdPow 3 6 t)).fun_add
      (hdPow 5 120 t)).fun_sub (Real.hasDerivAt_sin t)).congr_deriv (by ring))
    (by simp) hc4
  have hc6 : ∀ t ≥ 0, 0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) :=
    nonneg_of_hasDerivAt_nonneg
    (fun t _ ↦ ((Real.hasDerivAt_cos t).fun_sub
      ((((hasDerivAt_const t (1 : ℝ)).fun_sub (hdPow 2 2 t)).fun_add
        (hdPow 4 24 t)).fun_sub (hdPow 6 720 t))).congr_deriv (by ring))
    (by simp) hs5
  have hs7 : ∀ t ≥ 0, 0 ≤ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) :=
    nonneg_of_hasDerivAt_nonneg
    (fun t _ ↦ ((Real.hasDerivAt_sin t).fun_sub
      ((((hasDerivAt_id' t).fun_sub (hdPow 3 6 t)).fun_add
        (hdPow 5 120 t)).fun_sub (hdPow 7 5040 t))).congr_deriv (by ring))
    (by simp) hc6
  have hc8 : ∀ t ≥ 0,
      0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t :=
    nonneg_of_hasDerivAt_nonneg
    (fun t _ ↦ ((((((hasDerivAt_const t (1 : ℝ)).fun_sub (hdPow 2 2 t)).fun_add
      (hdPow 4 24 t)).fun_sub (hdPow 6 720 t)).fun_add (hdPow 8 40320 t)).fun_sub
      (Real.hasDerivAt_cos t)).congr_deriv (by ring))
    (by simp) hs7
  have hs9 : ∀ t ≥ 0,
      0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t :=
    nonneg_of_hasDerivAt_nonneg
    (fun t _ ↦ ((((((hasDerivAt_id' t).fun_sub (hdPow 3 6 t)).fun_add
      (hdPow 5 120 t)).fun_sub (hdPow 7 5040 t)).fun_add (hdPow 9 362880 t)).fun_sub
      (Real.hasDerivAt_sin t)).congr_deriv (by ring))
    (by simp) hc8
  have hc10 : ∀ t ≥ 0,
      0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
        t ^ 10 / 3628800) :=
    nonneg_of_hasDerivAt_nonneg
    (fun t _ ↦ ((Real.hasDerivAt_cos t).fun_sub
      ((((((hasDerivAt_const t (1 : ℝ)).fun_sub (hdPow 2 2 t)).fun_add
        (hdPow 4 24 t)).fun_sub (hdPow 6 720 t)).fun_add (hdPow 8 40320 t)).fun_sub
        (hdPow 10 3628800 t))).congr_deriv (by ring))
    (by simp) hs9
  have hs11 : ∀ t ≥ 0,
      0 ≤ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
        t ^ 11 / 39916800) :=
    nonneg_of_hasDerivAt_nonneg
    (fun t _ ↦ ((Real.hasDerivAt_sin t).fun_sub
      ((((((hasDerivAt_id' t).fun_sub (hdPow 3 6 t)).fun_add
        (hdPow 5 120 t)).fun_sub (hdPow 7 5040 t)).fun_add (hdPow 9 362880 t)).fun_sub
        (hdPow 11 39916800 t))).congr_deriv (by ring))
    (by simp) hc10
  exact ⟨hc4 x hx, hs5 x hx, hc6 x hx, hs7 x hx, hc8 x hx, hs9 x hx, hc10 x hx, hs11 x hx⟩

/-- Degree-6 universal Taylor sandwich for `Real.cos`. -/
theorem cos_taylor6_bounds (x : ℝ) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x ∧
      Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := trig_taylor_chain_nonneg (abs_nonneg x)
  have hcos : Real.cos |x| = Real.cos x := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, Real.cos_neg]
  have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have h4 : |x| ^ 4 = x ^ 4 := by
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = x ^ 4 := by rw [sq_abs]; ring
  have h6 : |x| ^ 6 = x ^ 6 := by
    calc |x| ^ 6 = (|x| ^ 2) ^ 3 := by ring
      _ = x ^ 6 := by rw [sq_abs]; ring
  rw [hcos, h2, h4, h6] at h
  exact ⟨by linarith [h.2.2.1], by linarith [h.1]⟩

/-- Degree-5 universal Taylor error bound for `Real.sin`. -/
theorem sin_taylor5_err (x : ℝ) :
    |Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)| ≤ |x| ^ 7 / 5040 := by
  rcases le_or_gt 0 x with hx | hx
  · have h := trig_taylor_chain_nonneg hx
    rw [abs_of_nonneg hx, abs_le]
    exact ⟨by linarith [h.2.2.2.1], by linarith [h.2.1, pow_nonneg hx 7]⟩
  · have h := trig_taylor_chain_nonneg (neg_nonneg.mpr hx.le)
    rw [Real.sin_neg] at h
    rw [abs_of_neg hx, abs_le]
    have h3 : (-x) ^ 3 = -x ^ 3 := by ring
    have h5 : (-x) ^ 5 = -x ^ 5 := by ring
    have h7 : (-x) ^ 7 = -x ^ 7 := by ring
    rw [h3, h5, h7] at h
    have hp7 : 0 ≤ (-x) ^ 7 := pow_nonneg (neg_nonneg.mpr hx.le) 7
    rw [h7] at hp7
    exact ⟨by linarith [h.2.1, hp7], by linarith [h.2.2.2.1]⟩

private lemma cos_taylor8_err (x : ℝ) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320)| ≤
      |x| ^ 10 / 3628800 := by
  have h := trig_taylor_chain_nonneg (abs_nonneg x)
  have hcos : Real.cos |x| = Real.cos x := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, Real.cos_neg]
  have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have h4 : |x| ^ 4 = x ^ 4 := by
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = x ^ 4 := by rw [sq_abs]; ring
  have h6 : |x| ^ 6 = x ^ 6 := by
    calc |x| ^ 6 = (|x| ^ 2) ^ 3 := by ring
      _ = x ^ 6 := by rw [sq_abs]; ring
  have h8 : |x| ^ 8 = x ^ 8 := by
    calc |x| ^ 8 = (|x| ^ 2) ^ 4 := by ring
      _ = x ^ 8 := by rw [sq_abs]; ring
  rw [hcos, h2, h4, h6, h8] at h
  rw [abs_le]
  exact ⟨by linarith [h.2.2.2.2.2.2.1],
    by linarith [h.2.2.2.2.1, pow_nonneg (abs_nonneg x) 10]⟩

private lemma sin_taylor9_err (x : ℝ) :
    |Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880)| ≤
      |x| ^ 11 / 39916800 := by
  rcases le_or_gt 0 x with hx | hx
  · have h := trig_taylor_chain_nonneg hx
    rw [abs_of_nonneg hx, abs_le]
    exact ⟨by linarith [h.2.2.2.2.2.2.2],
      by linarith [h.2.2.2.2.2.1, pow_nonneg hx 11]⟩
  · have h := trig_taylor_chain_nonneg (neg_nonneg.mpr hx.le)
    rw [Real.sin_neg] at h
    rw [abs_of_neg hx, abs_le]
    have h3 : (-x) ^ 3 = -x ^ 3 := by ring
    have h5 : (-x) ^ 5 = -x ^ 5 := by ring
    have h7 : (-x) ^ 7 = -x ^ 7 := by ring
    have h9 : (-x) ^ 9 = -x ^ 9 := by ring
    have h11 : (-x) ^ 11 = -x ^ 11 := by ring
    rw [h3, h5, h7, h9, h11] at h
    have hp11 : 0 ≤ (-x) ^ 11 := pow_nonneg (neg_nonneg.mpr hx.le) 11
    rw [h11] at hp11
    exact ⟨by linarith [h.2.2.2.2.2.1, hp11], by linarith [h.2.2.2.2.2.2.2]⟩

/-- Maximum absolute-value endpoint bound for `MemFIv`. -/
theorem abs_le_max_endpoints {x : ℝ} {r : FIv} (hx : MemFIv x r) :
    |x| ≤ (iMax (iAbs r.lo) (iAbs r.hi) : ℝ) / (fpScale : ℝ) := by
  rw [memFIv_iff] at hx
  rw [iMax_eq_max, iAbs_eq_abs, iAbs_eq_abs]
  push_cast [Int.cast_max, Int.cast_abs]
  rw [abs_le]
  have hs := fpScale_pos
  constructor
  · rw [neg_le]
    calc -x ≤ -(r.lo : ℝ) / (fpScale : ℝ) := by rw [neg_div]; exact neg_le_neg hx.1
      _ ≤ |(r.lo : ℝ)| / (fpScale : ℝ) :=
          div_le_div_of_nonneg_right (neg_le_abs _) hs.le
      _ ≤ max |(r.lo : ℝ)| |(r.hi : ℝ)| / (fpScale : ℝ) :=
          div_le_div_of_nonneg_right (le_max_left _ _) hs.le
  · calc x ≤ (r.hi : ℝ) / (fpScale : ℝ) := hx.2
      _ ≤ |(r.hi : ℝ)| / (fpScale : ℝ) := div_le_div_of_nonneg_right (le_abs_self _) hs.le
      _ ≤ max |(r.lo : ℝ)| |(r.hi : ℝ)| / (fpScale : ℝ) :=
          div_le_div_of_nonneg_right (le_max_right _ _) hs.le

/-- Ceiling-rounded multiplication upper bound. -/
theorem ceil_mul_bound {a b : ℝ} {ma mb : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hma : a ≤ (ma : ℝ) / (fpScale : ℝ))
    (hmb : b ≤ (mb : ℝ) / (fpScale : ℝ)) :
    a * b ≤ (fCeil (ma * mb) fpScaleZ : ℝ) / (fpScale : ℝ) := by
  have hs := fpScale_pos
  have hsZ : (0 : ℤ) < fpScaleZ := by rw [fpScaleZ_def]; norm_num
  calc a * b
      ≤ ((ma : ℝ) / (fpScale : ℝ)) * ((mb : ℝ) / (fpScale : ℝ)) :=
        mul_le_mul hma hmb hb (le_trans ha hma)
    _ = (((ma * mb : ℤ) : ℝ) / (fpScaleZ : ℝ)) / (fpScale : ℝ) := by
        push_cast; rw [fpScaleZ_cast]; ring
    _ ≤ (fCeil (ma * mb) fpScaleZ : ℝ) / (fpScale : ℝ) :=
        div_le_div_of_nonneg_right (div_le_fCeil _ hsZ) hs.le

/-- Ceiling-rounded division upper bound. -/
theorem ceil_div_bound {a : ℝ} {ma d : ℤ}
    (hma : a ≤ (ma : ℝ) / (fpScale : ℝ)) (hd : 0 < d) :
    a / (d : ℝ) ≤ (fCeil ma d : ℝ) / (fpScale : ℝ) := by
  have hs := fpScale_pos
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  calc a / (d : ℝ)
      ≤ ((ma : ℝ) / (fpScale : ℝ)) / (d : ℝ) := div_le_div_of_nonneg_right hma hdR.le
    _ = ((ma : ℝ) / (d : ℝ)) / (fpScale : ℝ) := by ring
    _ ≤ (fCeil ma d : ℝ) / (fpScale : ℝ) :=
        div_le_div_of_nonneg_right (div_le_fCeil ma hd) hs.le

private lemma memFIv_clamp_unit {x : ℝ} {lo hi : ℤ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1)
    (hlo : (lo : ℝ) / (fpScale : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ) / (fpScale : ℝ)) :
    MemFIv x ⟨iMax (-fpScaleZ) lo, iMin fpScaleZ hi⟩ := by
  rw [memFIv_iff, iMax_eq_max, iMin_eq_min]
  push_cast [Int.cast_max, Int.cast_min]
  have hs := fpScale_pos
  have h1 : (-fpScaleZ : ℝ) / (fpScale : ℝ) = -1 := by
    rw [fpScaleZ_cast, neg_div, div_self hs.ne']
  have h2 : (fpScaleZ : ℝ) / (fpScale : ℝ) = 1 := by rw [fpScaleZ_cast, div_self hs.ne']
  constructor
  · rw [div_le_iff₀ hs, max_le_iff]
    exact ⟨by rw [← div_le_iff₀ hs, h1]; exact hx1, (div_le_iff₀ hs).mp hlo⟩
  · rw [le_div_iff₀ hs, le_min_iff]
    exact ⟨by rw [← le_div_iff₀ hs, h2]; exact hx2, (le_div_iff₀ hs).mp hhi⟩

/-- Soundness of `sinTaylorIv`. -/
theorem memFIv_sinTaylorIv {x : ℝ} {r : FIv} (hx : MemFIv x r) :
    MemFIv (Real.sin x) (sinTaylorIv r) := by
  have hr2 := memFIv_fMul hx hx
  have hr3 := memFIv_fMul hr2 hx
  have hr5 := memFIv_fMul hr3 hr2
  have hr7 := memFIv_fMul hr5 hr2
  have hr9 := memFIv_fMul hr7 hr2
  have hp := memFIv_fAdd (memFIv_fSub (memFIv_fAdd (memFIv_fSub hx
    (memFIv_fDivPos hr3 (by norm_num : (0 : ℤ) < 6)))
    (memFIv_fDivPos hr5 (by norm_num : (0 : ℤ) < 120)))
    (memFIv_fDivPos hr7 (by norm_num : (0 : ℤ) < 5040)))
    (memFIv_fDivPos hr9 (by norm_num : (0 : ℤ) < 362880))
  have hm := abs_le_max_endpoints hx
  have hm2 := ceil_mul_bound (abs_nonneg x) (abs_nonneg x) hm hm
  have hm4 := ceil_mul_bound (by positivity) (by positivity) hm2 hm2
  have hm8 := ceil_mul_bound (by positivity) (by positivity) hm4 hm4
  have hm10 := ceil_mul_bound (by positivity) (by positivity) hm8 hm2
  have hm11 := ceil_mul_bound (by positivity) (abs_nonneg x) hm10 hm
  have herr := ceil_div_bound hm11 (by norm_num : (0 : ℤ) < 39916800)
  have hpow11 : |x| * |x| * (|x| * |x|) * (|x| * |x| * (|x| * |x|)) * (|x| * |x|) * |x| =
      |x| ^ 11 := by ring
  rw [hpow11] at herr
  have htay := abs_le.mp (sin_taylor9_err x)
  have hpoly : x - x * x * x / (6 : ℤ) + x * x * x * (x * x) / (120 : ℤ) -
      x * x * x * (x * x) * (x * x) / (5040 : ℤ) +
      x * x * x * (x * x) * (x * x) * (x * x) / (362880 : ℤ) =
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by push_cast; ring
  rw [memFIv_iff] at hp
  rw [sinTaylorIv_def]; dsimp only
  refine memFIv_clamp_unit (Real.neg_one_le_sin x) (Real.sin_le_one x) ?_ ?_
  · push_cast; rw [sub_div]; linarith [hp.1, htay.1, herr, hpoly]
  · push_cast; rw [add_div]; linarith [hp.2, htay.2, herr, hpoly]

/-- Soundness of `cosTaylorIv`. -/
theorem memFIv_cosTaylorIv {x : ℝ} {r : FIv} (hx : MemFIv x r) :
    MemFIv (Real.cos x) (cosTaylorIv r) := by
  have hr2 := memFIv_fMul hx hx
  have hr4 := memFIv_fMul hr2 hr2
  have hr6 := memFIv_fMul hr4 hr2
  have hr8 := memFIv_fMul hr4 hr4
  have hp := memFIv_fAdd (memFIv_fSub (memFIv_fAdd (memFIv_fSub memFIv_one
    (memFIv_fDivPos hr2 (by norm_num : (0 : ℤ) < 2)))
    (memFIv_fDivPos hr4 (by norm_num : (0 : ℤ) < 24)))
    (memFIv_fDivPos hr6 (by norm_num : (0 : ℤ) < 720)))
    (memFIv_fDivPos hr8 (by norm_num : (0 : ℤ) < 40320))
  have hm := abs_le_max_endpoints hx
  have hm2 := ceil_mul_bound (abs_nonneg x) (abs_nonneg x) hm hm
  have hm4 := ceil_mul_bound (by positivity) (by positivity) hm2 hm2
  have hm8 := ceil_mul_bound (by positivity) (by positivity) hm4 hm4
  have hm10 := ceil_mul_bound (by positivity) (by positivity) hm8 hm2
  have herr := ceil_div_bound hm10 (by norm_num : (0 : ℤ) < 3628800)
  have hpow10 : |x| * |x| * (|x| * |x|) * (|x| * |x| * (|x| * |x|)) * (|x| * |x|) =
      |x| ^ 10 := by ring
  rw [hpow10] at herr
  have htay := abs_le.mp (cos_taylor8_err x)
  have hpoly : 1 - x * x / (2 : ℤ) + x * x * (x * x) / (24 : ℤ) -
      x * x * (x * x) * (x * x) / (720 : ℤ) +
      x * x * (x * x) * (x * x * (x * x)) / (40320 : ℤ) =
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by push_cast; ring
  rw [memFIv_iff] at hp
  rw [cosTaylorIv_def]; dsimp only
  refine memFIv_clamp_unit (Real.neg_one_le_cos x) (Real.cos_le_one x) ?_ ?_
  · push_cast; rw [sub_div]; linarith [hp.1, htay.1, herr, hpoly]
  · push_cast; rw [add_div]; linarith [hp.2, htay.2, herr, hpoly]

private lemma sin_add_int_mul_half_pi (θ : ℝ) (q : ℤ) :
    Real.sin (θ + (q : ℝ) * (Real.pi / 2)) =
      if Int.emod q 4 = 0 then Real.sin θ
      else if Int.emod q 4 = 1 then Real.cos θ
      else if Int.emod q 4 = 2 then -Real.sin θ
      else -Real.cos θ := by
  set k := Int.ediv q 4
  set rem := Int.emod q 4
  have hq : q = 4 * k + rem := (Int.mul_ediv_add_emod q 4).symm
  have hrem0 : 0 ≤ rem := Int.emod_nonneg q (by norm_num)
  have hrem4 : rem < 4 := Int.emod_lt_of_pos q (by norm_num)
  have harg : θ + (q : ℝ) * (Real.pi / 2) =
      (θ + (rem : ℝ) * (Real.pi / 2)) + (k : ℝ) * (2 * Real.pi) := by
    rw [hq]; push_cast; ring
  rw [harg, Real.sin_add_int_mul_two_pi]
  have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 := by omega
  rcases hcases with h | h | h | h
  · simp [h]
  · simp [h, Real.sin_add_pi_div_two]
  · simp only [h, show (2 : ℤ) ≠ 0 by omega, show (2 : ℤ) ≠ 1 by omega, ↓reduceIte]
    have : θ + ((2 : ℤ) : ℝ) * (Real.pi / 2) = θ + Real.pi := by push_cast; ring
    rw [this, Real.sin_add_pi]
  · simp only [h, show (3 : ℤ) ≠ 0 by omega, show (3 : ℤ) ≠ 1 by omega,
      show (3 : ℤ) ≠ 2 by omega, ↓reduceIte]
    have : θ + ((3 : ℤ) : ℝ) * (Real.pi / 2) = (θ + Real.pi / 2) + Real.pi := by
      push_cast; ring
    rw [this, Real.sin_add_pi, Real.sin_add_pi_div_two]

private lemma cos_add_int_mul_half_pi (θ : ℝ) (q : ℤ) :
    Real.cos (θ + (q : ℝ) * (Real.pi / 2)) =
      if Int.emod q 4 = 0 then Real.cos θ
      else if Int.emod q 4 = 1 then -Real.sin θ
      else if Int.emod q 4 = 2 then -Real.cos θ
      else Real.sin θ := by
  set k := Int.ediv q 4
  set rem := Int.emod q 4
  have hq : q = 4 * k + rem := (Int.mul_ediv_add_emod q 4).symm
  have hrem0 : 0 ≤ rem := Int.emod_nonneg q (by norm_num)
  have hrem4 : rem < 4 := Int.emod_lt_of_pos q (by norm_num)
  have harg : θ + (q : ℝ) * (Real.pi / 2) =
      (θ + (rem : ℝ) * (Real.pi / 2)) + (k : ℝ) * (2 * Real.pi) := by
    rw [hq]; push_cast; ring
  rw [harg, Real.cos_add_int_mul_two_pi]
  have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 := by omega
  rcases hcases with h | h | h | h
  · simp [h]
  · simp [h, Real.cos_add_pi_div_two]
  · simp only [h, show (2 : ℤ) ≠ 0 by omega, show (2 : ℤ) ≠ 1 by omega, ↓reduceIte]
    have : θ + ((2 : ℤ) : ℝ) * (Real.pi / 2) = θ + Real.pi := by push_cast; ring
    rw [this, Real.cos_add_pi]
  · simp only [h, show (3 : ℤ) ≠ 0 by omega, show (3 : ℤ) ≠ 1 by omega,
      show (3 : ℤ) ≠ 2 by omega, ↓reduceIte]
    have : θ + ((3 : ℤ) : ℝ) * (Real.pi / 2) = (θ + Real.pi / 2) + Real.pi := by
      push_cast; ring
    rw [this, Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg]

/-- Soundness of `fSinPt`. -/
theorem memFIv_fSinPt (mid : ℤ) :
    MemFIv (Real.sin ((mid : ℝ) / (fpScale : ℝ))) (fSinPt mid) := by
  rw [fSinPt_def]; dsimp only
  set q := Int.ediv (mid + 785398163) 1570796327
  set θ : ℝ := (mid : ℝ) / (fpScale : ℝ) - (q : ℝ) * (Real.pi / 2)
  have hθ : MemFIv θ (fSub ⟨mid, mid⟩ (fMul (fOfInt q) fHalfPi)) :=
    memFIv_fSub (memFIv_pt mid) (memFIv_fMul (memFIv_fOfInt q) memFIv_fHalfPi)
  have heq : (mid : ℝ) / (fpScale : ℝ) = θ + (q : ℝ) * (Real.pi / 2) := by simp [θ]
  rw [heq, sin_add_int_mul_half_pi]
  split_ifs
  · exact memFIv_sinTaylorIv hθ
  · exact memFIv_cosTaylorIv hθ
  · exact memFIv_fNeg (memFIv_sinTaylorIv hθ)
  · exact memFIv_fNeg (memFIv_cosTaylorIv hθ)

/-- Soundness of `fCosPt`. -/
theorem memFIv_fCosPt (mid : ℤ) :
    MemFIv (Real.cos ((mid : ℝ) / (fpScale : ℝ))) (fCosPt mid) := by
  rw [fCosPt_def]; dsimp only
  set q := Int.ediv (mid + 785398163) 1570796327
  set θ : ℝ := (mid : ℝ) / (fpScale : ℝ) - (q : ℝ) * (Real.pi / 2)
  have hθ : MemFIv θ (fSub ⟨mid, mid⟩ (fMul (fOfInt q) fHalfPi)) :=
    memFIv_fSub (memFIv_pt mid) (memFIv_fMul (memFIv_fOfInt q) memFIv_fHalfPi)
  have heq : (mid : ℝ) / (fpScale : ℝ) = θ + (q : ℝ) * (Real.pi / 2) := by simp [θ]
  rw [heq, cos_add_int_mul_half_pi]
  split_ifs
  · exact memFIv_cosTaylorIv hθ
  · exact memFIv_fNeg (memFIv_sinTaylorIv hθ)
  · exact memFIv_fNeg (memFIv_cosTaylorIv hθ)
  · exact memFIv_sinTaylorIv hθ

private lemma dist_mid_le_rad {x : ℝ} {a : FIv} (hx : MemFIv x a) (mid : ℤ) :
    |x - (mid : ℝ) / (fpScale : ℝ)| ≤
      (iMax (mid - a.lo) (a.hi - mid) : ℝ) / (fpScale : ℝ) := by
  rw [memFIv_iff] at hx
  rw [iMax_eq_max]; push_cast [Int.cast_max]; rw [abs_le]
  have hs := fpScale_pos
  constructor
  · rw [neg_le, neg_sub]
    calc (mid : ℝ) / (fpScale : ℝ) - x
        ≤ (mid : ℝ) / (fpScale : ℝ) - (a.lo : ℝ) / (fpScale : ℝ) := sub_le_sub_left hx.1 _
      _ = ((mid : ℝ) - (a.lo : ℝ)) / (fpScale : ℝ) := (sub_div _ _ _).symm
      _ ≤ max ((mid : ℝ) - (a.lo : ℝ)) ((a.hi : ℝ) - (mid : ℝ)) / (fpScale : ℝ) :=
          div_le_div_of_nonneg_right (le_max_left _ _) hs.le
  · calc x - (mid : ℝ) / (fpScale : ℝ)
        ≤ (a.hi : ℝ) / (fpScale : ℝ) - (mid : ℝ) / (fpScale : ℝ) := sub_le_sub_right hx.2 _
      _ = ((a.hi : ℝ) - (mid : ℝ)) / (fpScale : ℝ) := (sub_div _ _ _).symm
      _ ≤ max ((mid : ℝ) - (a.lo : ℝ)) ((a.hi : ℝ) - (mid : ℝ)) / (fpScale : ℝ) :=
          div_le_div_of_nonneg_right (le_max_right _ _) hs.le

/-- Soundness of `fSin`. -/
theorem memFIv_fSin {x : ℝ} {a : FIv} (hx : MemFIv x a) : MemFIv (Real.sin x) (fSin a) := by
  rw [fSin_def]; dsimp only
  set mid := Int.ediv (a.lo + a.hi) 2
  have hlip := abs_le.mp (Real.abs_sin_sub_sin_le x ((mid : ℝ) / (fpScale : ℝ)))
  have hdist := dist_mid_le_rad hx mid
  have hiv := memFIv_fSinPt mid
  rw [memFIv_iff] at hiv
  refine memFIv_clamp_unit (Real.neg_one_le_sin x) (Real.sin_le_one x) ?_ ?_
  · push_cast; rw [sub_div]; linarith [hiv.1, hlip.1, hdist]
  · push_cast; rw [add_div]; linarith [hiv.2, hlip.2, hdist]

/-- Soundness of `fCos`. -/
theorem memFIv_fCos {x : ℝ} {a : FIv} (hx : MemFIv x a) : MemFIv (Real.cos x) (fCos a) := by
  rw [fCos_def]; dsimp only
  set mid := Int.ediv (a.lo + a.hi) 2
  have hlip := abs_le.mp (Real.abs_cos_sub_cos_le x ((mid : ℝ) / (fpScale : ℝ)))
  have hdist := dist_mid_le_rad hx mid
  have hiv := memFIv_fCosPt mid
  rw [memFIv_iff] at hiv
  refine memFIv_clamp_unit (Real.neg_one_le_cos x) (Real.cos_le_one x) ?_ ?_
  · push_cast; rw [sub_div]; linarith [hiv.1, hlip.1, hdist]
  · push_cast; rw [add_div]; linarith [hiv.2, hlip.2, hdist]

/-! ## Second-Order Jet Enclosure (`MemJet2`) -/

/-- Second-order jet enclosure predicate on a domain `I ⊆ ℝ`. -/
def MemJet2 (f f' f'' : ℝ → ℝ) (I : Set ℝ) (j : Jet2) : Prop :=
  ∀ u ∈ I, HasDerivAt f (f' u) u ∧ HasDerivAt f' (f'' u) u ∧
    MemFIv (f u) j.v ∧ MemFIv (f' u) j.d1 ∧ MemFIv (f'' u) j.d2

/-- Unapplied definitional equality for `MemJet2`. -/
theorem memJet2_def :
    MemJet2 = fun (f f' f'' : ℝ → ℝ) (I : Set ℝ) (j : Jet2) ↦
      ∀ u ∈ I, HasDerivAt f (f' u) u ∧ HasDerivAt f' (f'' u) u ∧
        MemFIv (f u) j.v ∧ MemFIv (f' u) j.d1 ∧ MemFIv (f'' u) j.d2 := by rfl

/-- Characterization of `MemJet2`. -/
theorem memJet2_iff (f f' f'' : ℝ → ℝ) (I : Set ℝ) (j : Jet2) :
    MemJet2 f f' f'' I j ↔
      ∀ u ∈ I, HasDerivAt f (f' u) u ∧ HasDerivAt f' (f'' u) u ∧
        MemFIv (f u) j.v ∧ MemFIv (f' u) j.d1 ∧ MemFIv (f'' u) j.d2 := by rfl

/-- Restrict `MemJet2` to a subset of the domain. -/
theorem MemJet2.mono_set {f f' f'' : ℝ → ℝ} {I J : Set ℝ} {j : Jet2}
    (h : MemJet2 f f' f'' J j) (hIJ : I ⊆ J) : MemJet2 f f' f'' I j :=
  fun u hu ↦ h u (hIJ hu)

/-- Soundness of `jConst`. -/
theorem memJet2_jConst {c : ℝ} {cIv : FIv} (hc : MemFIv c cIv) (I : Set ℝ) :
    MemJet2 (fun _ ↦ c) (fun _ ↦ 0) (fun _ ↦ 0) I (jConst cIv) :=
  fun u _ ↦ ⟨hasDerivAt_const u c, hasDerivAt_const u 0, hc, memFIv_zero, memFIv_zero⟩

/-- Soundness of `jVar`. -/
theorem memJet2_jVar {I : Set ℝ} {uIv : FIv} (hI : ∀ u ∈ I, MemFIv u uIv) :
    MemJet2 (fun u ↦ u) (fun _ ↦ 1) (fun _ ↦ 0) I (jVar uIv) :=
  fun u hu ↦ ⟨hasDerivAt_id u, hasDerivAt_const u 1, hI u hu, memFIv_one, memFIv_zero⟩

/-- Soundness of `jAdd`. -/
theorem memJet2_jAdd {f f' f'' g g' g'' : ℝ → ℝ} {I : Set ℝ} {a b : Jet2}
    (hf : MemJet2 f f' f'' I a) (hg : MemJet2 g g' g'' I b) :
    MemJet2 (fun u ↦ f u + g u) (fun u ↦ f' u + g' u) (fun u ↦ f'' u + g'' u) I (jAdd a b) := by
  intro u hu
  rcases hf u hu with ⟨hf1, hf2, hfv, hfd1, hfd2⟩
  rcases hg u hu with ⟨hg1, hg2, hgv, hgd1, hgd2⟩
  exact ⟨hf1.fun_add hg1, hf2.fun_add hg2,
    memFIv_fAdd hfv hgv, memFIv_fAdd hfd1 hgd1, memFIv_fAdd hfd2 hgd2⟩

/-- Soundness of `jSub`. -/
theorem memJet2_jSub {f f' f'' g g' g'' : ℝ → ℝ} {I : Set ℝ} {a b : Jet2}
    (hf : MemJet2 f f' f'' I a) (hg : MemJet2 g g' g'' I b) :
    MemJet2 (fun u ↦ f u - g u) (fun u ↦ f' u - g' u) (fun u ↦ f'' u - g'' u) I (jSub a b) := by
  intro u hu
  rcases hf u hu with ⟨hf1, hf2, hfv, hfd1, hfd2⟩
  rcases hg u hu with ⟨hg1, hg2, hgv, hgd1, hgd2⟩
  exact ⟨hf1.fun_sub hg1, hf2.fun_sub hg2,
    memFIv_fSub hfv hgv, memFIv_fSub hfd1 hgd1, memFIv_fSub hfd2 hgd2⟩

/-- Soundness of `jNeg`. -/
theorem memJet2_jNeg {f f' f'' : ℝ → ℝ} {I : Set ℝ} {a : Jet2}
    (hf : MemJet2 f f' f'' I a) :
    MemJet2 (fun u ↦ -f u) (fun u ↦ -f' u) (fun u ↦ -f'' u) I (jNeg a) := by
  intro u hu
  rcases hf u hu with ⟨hf1, hf2, hfv, hfd1, hfd2⟩
  exact ⟨hf1.fun_neg, hf2.fun_neg, memFIv_fNeg hfv, memFIv_fNeg hfd1, memFIv_fNeg hfd2⟩

/-- Soundness of `jScale`. -/
theorem memJet2_jScale {c : ℝ} {cIv : FIv} {f f' f'' : ℝ → ℝ} {I : Set ℝ} {a : Jet2}
    (hc : MemFIv c cIv) (hf : MemJet2 f f' f'' I a) :
    MemJet2 (fun u ↦ c * f u) (fun u ↦ c * f' u) (fun u ↦ c * f'' u) I (jScale cIv a) := by
  intro u hu
  rcases hf u hu with ⟨hf1, hf2, hfv, hfd1, hfd2⟩
  exact ⟨hf1.const_mul c, hf2.const_mul c,
    memFIv_fMul hc hfv, memFIv_fMul hc hfd1, memFIv_fMul hc hfd2⟩

/-- Soundness of `jMul`. -/
theorem memJet2_jMul {f f' f'' g g' g'' : ℝ → ℝ} {I : Set ℝ} {a b : Jet2}
    (hf : MemJet2 f f' f'' I a) (hg : MemJet2 g g' g'' I b) :
    MemJet2 (fun u ↦ f u * g u) (fun u ↦ f' u * g u + f u * g' u)
      (fun u ↦ f'' u * g u + (f' u * g' u + f' u * g' u) + f u * g'' u) I (jMul a b) := by
  intro u hu
  rcases hf u hu with ⟨hf1, hf2, hfv, hfd1, hfd2⟩
  rcases hg u hu with ⟨hg1, hg2, hgv, hgd1, hgd2⟩
  refine ⟨hf1.fun_mul hg1, ?_, memFIv_fMul hfv hgv,
    memFIv_fAdd (memFIv_fMul hfd1 hgv) (memFIv_fMul hfv hgd1),
    memFIv_fAdd (memFIv_fAdd (memFIv_fMul hfd2 hgv)
      (memFIv_fAdd (memFIv_fMul hfd1 hgd1) (memFIv_fMul hfd1 hgd1)))
      (memFIv_fMul hfv hgd2)⟩
  exact ((hf2.fun_mul hg1).fun_add (hf1.fun_mul hg2)).congr_deriv (by ring)

/-- Soundness of `jInv`. -/
theorem memJet2_jInv {f f' f'' : ℝ → ℝ} {I : Set ℝ} {a : Jet2}
    (hf : MemJet2 f f' f'' I a) (h0 : 0 < a.v.lo ∨ a.v.hi < 0) :
    MemJet2 (fun u ↦ (f u)⁻¹) (fun u ↦ -(f' u * ((f u)⁻¹ * (f u)⁻¹)))
      (fun u ↦ (f' u * f' u + f' u * f' u) * ((f u)⁻¹ * (f u)⁻¹ * (f u)⁻¹) -
        f'' u * ((f u)⁻¹ * (f u)⁻¹)) I (jInv a) := by
  intro u hu
  rcases hf u hu with ⟨hf1, hf2, hfv, hfd1, hfd2⟩
  have hfne : f u ≠ 0 := by
    rw [memFIv_iff] at hfv
    rcases h0 with hp | hn
    · exact (lt_of_lt_of_le (div_pos (by exact_mod_cast hp) fpScale_pos) hfv.1).ne'
    · exact (lt_of_le_of_lt hfv.2 (div_neg_of_neg_of_pos (by exact_mod_cast hn) fpScale_pos)).ne
  have hinv1 := memFIv_fInv hfv h0
  have hinv2 := memFIv_fMul hinv1 hinv1
  have hinv3 := memFIv_fMul hinv2 hinv1
  have hf1sq := memFIv_fMul hfd1 hfd1
  have hinv : HasDerivAt (fun t ↦ (f t)⁻¹) (-f' u / f u ^ 2) u := hf1.inv hfne
  refine ⟨hinv.congr_deriv (by field_simp [hfne]), ?_, hinv1,
    memFIv_fNeg (memFIv_fMul hfd1 hinv2),
    memFIv_fSub (memFIv_fMul (memFIv_fAdd hf1sq hf1sq) hinv3) (memFIv_fMul hfd2 hinv2)⟩
  exact (hf2.fun_mul (hinv.fun_mul hinv)).fun_neg.congr_deriv (by field_simp [hfne]; ring)

/-- Soundness of `jSin`. -/
theorem memJet2_jSin {f f' f'' : ℝ → ℝ} {I : Set ℝ} {a : Jet2}
    (hf : MemJet2 f f' f'' I a) :
    MemJet2 (fun u ↦ Real.sin (f u)) (fun u ↦ Real.cos (f u) * f' u)
      (fun u ↦ Real.cos (f u) * f'' u - Real.sin (f u) * (f' u * f' u)) I (jSin a) := by
  intro u hu
  rcases hf u hu with ⟨hf1, hf2, hfv, hfd1, hfd2⟩
  have hs := memFIv_fSin hfv
  have hc := memFIv_fCos hfv
  refine ⟨hf1.sin, (hf1.cos.fun_mul hf2).congr_deriv (by ring), hs, memFIv_fMul hc hfd1,
    memFIv_fSub (memFIv_fMul hc hfd2) (memFIv_fMul hs (memFIv_fMul hfd1 hfd1))⟩

/-- Soundness of `jCos`. -/
theorem memJet2_jCos {f f' f'' : ℝ → ℝ} {I : Set ℝ} {a : Jet2}
    (hf : MemJet2 f f' f'' I a) :
    MemJet2 (fun u ↦ Real.cos (f u)) (fun u ↦ -(Real.sin (f u) * f' u))
      (fun u ↦ -(Real.sin (f u) * f'' u + Real.cos (f u) * (f' u * f' u))) I (jCos a) := by
  intro u hu
  rcases hf u hu with ⟨hf1, hf2, hfv, hfd1, hfd2⟩
  have hs := memFIv_fSin hfv
  have hc := memFIv_fCos hfv
  refine ⟨hf1.cos.congr_deriv (by ring), (hf1.sin.fun_mul hf2).fun_neg.congr_deriv (by ring),
    hc, memFIv_fNeg (memFIv_fMul hs hfd1),
    memFIv_fNeg (memFIv_fAdd (memFIv_fMul hs hfd2) (memFIv_fMul hc (memFIv_fMul hfd1 hfd1)))⟩

/-- Soundness of `jExpNonpos`. -/
theorem memJet2_jExpNonpos {f f' f'' : ℝ → ℝ} {I : Set ℝ} {a : Jet2}
    (hf : MemJet2 f f' f'' I a) (hnonpos : ∀ u ∈ I, f u ≤ 0) :
    MemJet2 (fun u ↦ Real.exp (f u)) (fun u ↦ Real.exp (f u) * f' u)
      (fun u ↦ Real.exp (f u) * (f'' u + f' u * f' u)) I (jExpNonpos a) := by
  intro u hu
  rcases hf u hu with ⟨hf1, hf2, hfv, hfd1, hfd2⟩
  have he := memFIv_fExpNonpos hfv (hnonpos u hu)
  refine ⟨hf1.exp, (hf1.exp.fun_mul hf2).congr_deriv (by ring), he, memFIv_fMul he hfd1,
    memFIv_fMul he (memFIv_fAdd hfd2 (memFIv_fMul hfd1 hfd1))⟩

/-- Soundness of `jPowNN`. -/
theorem memJet2_jPowNN {f f' f'' : ℝ → ℝ} {I : Set ℝ} {a : Jet2}
    (hf : MemJet2 f f' f'' I a) (hnn : ∀ u ∈ I, 0 ≤ f u) (n : ℕ) :
    ∃ g' g'' : ℝ → ℝ, MemJet2 (fun u ↦ (f u) ^ n) g' g'' I (jPowNN a n) := by
  rw [jPowNN_def]; dsimp only
  match n with
  | 0 =>
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun u _ ↦ ?_⟩
    simp only [pow_zero]
    exact ⟨hasDerivAt_const u (1 : ℝ), hasDerivAt_const u (0 : ℝ),
      memFIv_one, memFIv_zero, memFIv_zero⟩
  | 1 =>
    refine ⟨f', f'', fun u hu ↦ ?_⟩
    rcases hf u hu with ⟨hf1, hf2, hfv, hfd1, hfd2⟩
    have hv0 : MemFIv (f u) (fClampLo a.v 0) :=
      memFIv_fClampLo hfv (by simp [hnn u hu])
    simp only [pow_one]
    exact ⟨hf1, hf2, hv0, hfd1, hfd2⟩
  | k + 2 =>
    refine ⟨fun u ↦ ((k + 2 : ℤ) : ℝ) * ((f u) ^ (k + 1) * f' u),
      fun u ↦ ((k + 2 : ℤ) : ℝ) * ((f u) ^ (k + 1) * f'' u) +
        (((k + 2) * (k + 1) : ℤ) : ℝ) * ((f u) ^ k * (f' u * f' u)),
      fun u hu ↦ ?_⟩
    rcases hf u hu with ⟨hf1, hf2, hfv, hfd1, hfd2⟩
    have hv0 : MemFIv (f u) (fClampLo a.v 0) :=
      memFIv_fClampLo hfv (by simp [hnn u hu])
    have hv0_lo : 0 ≤ (fClampLo a.v 0).lo := le_fClampLo_lo a.v 0
    have hpm2 := memFIv_fPowNN hv0 hv0_lo k
    have hpm2_lo : 0 ≤ (fPowNN (fClampLo a.v 0) k).lo := fPowNN_lo_nonneg hv0_lo k
    have hpm1 : MemFIv ((f u) ^ (k + 1)) (fMulNN (fPowNN (fClampLo a.v 0) k) (fClampLo a.v 0)) := by
      rw [pow_succ]; exact memFIv_fMulNN hpm2 hv0 hpm2_lo hv0_lo
    have hpm1_lo : 0 ≤ (fMulNN (fPowNN (fClampLo a.v 0) k) (fClampLo a.v 0)).lo :=
      fMulNN_lo_nonneg hpm2_lo hv0_lo
    have hp0 : MemFIv ((f u) ^ (k + 2))
        (fMulNN (fMulNN (fPowNN (fClampLo a.v 0) k) (fClampLo a.v 0)) (fClampLo a.v 0)) := by
      rw [pow_succ]; exact memFIv_fMulNN hpm1 hv0 hpm1_lo hv0_lo
    have hpow' : HasDerivAt (fun t ↦ (f t) ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (f u) ^ k * f' u) u :=
      hf1.pow (k + 1)
    exact ⟨(hf1.pow (k + 2)).congr_deriv (by push_cast; ring),
      ((hpow'.fun_mul hf2).const_mul ((k + 2 : ℤ) : ℝ)).congr_deriv (by push_cast; ring),
      hp0, memFIv_fMul (memFIv_fOfInt (k + 2 : ℤ)) (memFIv_fMul hpm1 hfd1),
      memFIv_fAdd (memFIv_fMul (memFIv_fOfInt (k + 2 : ℤ)) (memFIv_fMul hpm1 hfd2))
        (memFIv_fMul (memFIv_fOfInt ((k + 2) * (k + 1) : ℤ))
          (memFIv_fMul hpm2 (memFIv_fMul hfd1 hfd1)))⟩

/-- Soundness of `jClampLo`. -/
theorem memJet2_jClampLo {f f' f'' : ℝ → ℝ} {I : Set ℝ} {a : Jet2} {c : ℤ}
    (hf : MemJet2 f f' f'' I a) (hc : ∀ u ∈ I, (c : ℝ) / (fpScale : ℝ) ≤ f u) :
    MemJet2 f f' f'' I (jClampLo a c) := by
  intro u hu
  rcases hf u hu with ⟨hf1, hf2, hfv, hfd1, hfd2⟩
  exact ⟨hf1, hf2, memFIv_fClampLo hfv (hc u hu), hfd1, hfd2⟩

end Papers.arxiv_2104_10005
