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

public import Papers.arxiv_2104_10005.Basic
public import Papers.arxiv_2104_10005.DPTableEval
public import Papers.arxiv_2104_10005.DPBaseRow1
public import Papers.arxiv_2104_10005.DPBaseRow2
public import Papers.arxiv_2104_10005.DPBaseRow3
public import Papers.arxiv_2104_10005.DPBaseRow4
public import Papers.arxiv_2104_10005.DPBaseRow5
public import Papers.arxiv_2104_10005.DPBaseRow6
public import Papers.arxiv_2104_10005.DPBaseRow7
public import Papers.arxiv_2104_10005.DPBaseRow8
import Mathlib.Tactic

/-!
# Base Row `ia = 40` Lower Bound (`a = 1 / 5`)

This module combines the 46 certified Prawitz tail-probability knots from `DPBaseRow1..8`
with a kernel-verified step-function majorization of `dpNat 40 k` to prove
`dpNat_40_le_cubeProb_gt` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2104_10005

/-- Sorted 46 certified `(k_hi, rhs)` knot bounds at `ia = 40`. -/
private def knots40 : List (ℕ × ℕ) := [
  (0, 27427), (12, 25928), (24, 24566), (36, 22864), (48, 21330), (60, 20039), (72, 18649),
  (84, 17160), (96, 15905), (108, 14772), (120, 13498), (132, 12426), (144, 11445), (156, 10458),
  (168, 9411), (180, 8521), (192, 7755), (200, 7214), (208, 6660), (216, 6160), (224, 5730),
  (232, 5329), (240, 4927), (248, 4545), (256, 4157), (264, 3823), (272, 3528), (280, 3231),
  (284, 3079), (288, 2927), (296, 2641), (304, 2396), (312, 2182), (320, 1973), (328, 1762),
  (336, 1560), (344, 1388), (352, 1239), (360, 1098), (372, 887), (384, 706), (396, 558),
  (408, 426), (420, 299), (432, 202), (444, 112)
]

/-- Piecewise-constant step lower bound across the sorted `knots40` mesh. -/
private def knotStep40Aux : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (kHi, val) :: rest, k => if Nat.ble k kHi then val else knotStep40Aux rest k

/-- Piece value of `knots40` at grid index `k` (returning `0` for `445 ≤ k`). -/
private def knotStep40 (k : ℕ) : ℕ := knotStep40Aux knots40 k

/-- Kernel verification that `dpNat 40 k ≤ knotStep40 k` for all `0 ≤ k < 445`. -/
private theorem dpNat_40_le_knotStep40_kernel :
    (List.range 445).all (fun k ↦ Nat.ble (dpNat 40 k) (knotStep40 k)) = true := by
  decide +kernel

private theorem dpNat_40_le_knotStep40 {k : ℕ} (hk : k < 445) :
    dpNat 40 k ≤ knotStep40 k := by
  have hall := List.all_eq_true.mp dpNat_40_le_knotStep40_kernel k (List.mem_range.mpr hk)
  exact Nat.ble_eq.mp hall

private theorem knotStep40Aux_le_cubeProb_gt
    (l : List (ℕ × ℕ)) {m : ℕ} {w : Fin m → ℝ}
    (hl : ∀ p ∈ l, ∀ {x : ℝ}, x ≤ (p.1 : ℝ) / 200 →
      (p.2 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω})
    (k : ℕ) :
    (knotStep40Aux l k : ℝ) / 65536 ≤
      cubeProb {ω : Fin m → Bool | (k : ℝ) / 200 < cubeRademacherSum w ω} := by
  induction l with
  | nil => simp [knotStep40Aux]
  | cons p rest ih =>
    rcases p with ⟨kHi, val⟩
    simp only [knotStep40Aux]
    by_cases hk : k ≤ kHi
    · simp only [Nat.ble_eq.mpr hk, ↓reduceIte]
      refine hl (kHi, val) (by simp) ?_
      exact div_le_div_of_nonneg_right (by exact_mod_cast hk) (by norm_num)
    · have hb : Nat.ble k kHi = false := by
        cases h : Nat.ble k kHi
        · rfl
        · exfalso; exact hk (Nat.ble_eq.mp h)
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun q hq ↦ hl q (by simp [hq]))

private theorem knots40_sound {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) :
    ∀ p ∈ knots40, ∀ {x : ℝ}, x ≤ (p.1 : ℝ) / 200 →
      (p.2 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  have hstep : ∀ (kHi val : ℕ) (l : List (ℕ × ℕ)),
      (∀ {x : ℝ}, x ≤ (kHi : ℝ) / 200 →
        (val : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω}) →
      (∀ p ∈ l, ∀ {x : ℝ}, x ≤ (p.1 : ℝ) / 200 →
        (p.2 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω}) →
      ∀ p ∈ (kHi, val) :: l, ∀ {x : ℝ}, x ≤ (p.1 : ℝ) / 200 →
        (p.2 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
    intro kHi val l hk hl p hp x hx
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hk hx
    · exact hl p hp' hx
  have hnil : ∀ p ∈ ([] : List (ℕ × ℕ)), ∀ {x : ℝ}, x ≤ (p.1 : ℝ) / 200 →
      (p.2 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
    intro p hp; cases hp
  dsimp only [knots40]
  refine hstep 0 27427 _ (fun hx ↦ baseKnot_0_le_cubeProb_gt hw hw0 (by simpa using hx)) ?_
  refine hstep 12 25928 _ (fun hx ↦ baseKnot_12_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 24 24566 _ (fun hx ↦ baseKnot_24_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 36 22864 _ (fun hx ↦ baseKnot_36_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 48 21330 _ (fun hx ↦ baseKnot_48_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 60 20039 _ (fun hx ↦ baseKnot_60_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 72 18649 _ (fun hx ↦ baseKnot_72_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 84 17160 _ (fun hx ↦ baseKnot_84_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 96 15905 _ (fun hx ↦ baseKnot_96_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 108 14772 _ (fun hx ↦ baseKnot_108_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 120 13498 _ (fun hx ↦ baseKnot_120_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 132 12426 _ (fun hx ↦ baseKnot_132_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 144 11445 _ (fun hx ↦ baseKnot_144_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 156 10458 _ (fun hx ↦ baseKnot_156_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 168 9411 _ (fun hx ↦ baseKnot_168_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 180 8521 _ (fun hx ↦ baseKnot_180_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 192 7755 _ (fun hx ↦ baseKnot_192_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 200 7214 _ (fun hx ↦ baseKnot_200_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 208 6660 _ (fun hx ↦ baseKnot_208_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 216 6160 _ (fun hx ↦ baseKnot_216_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 224 5730 _ (fun hx ↦ baseKnot_224_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 232 5329 _ (fun hx ↦ baseKnot_232_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 240 4927 _ (fun hx ↦ baseKnot_240_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 248 4545 _ (fun hx ↦ baseKnot_248_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 256 4157 _ (fun hx ↦ baseKnot_256_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 264 3823 _ (fun hx ↦ baseKnot_264_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 272 3528 _ (fun hx ↦ baseKnot_272_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 280 3231 _ (fun hx ↦ baseKnot_280_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 284 3079 _ (fun hx ↦ baseKnot_284_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 288 2927 _ (fun hx ↦ baseKnot_288_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 296 2641 _ (fun hx ↦ baseKnot_296_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 304 2396 _ (fun hx ↦ baseKnot_304_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 312 2182 _ (fun hx ↦ baseKnot_312_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 320 1973 _ (fun hx ↦ baseKnot_320_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 328 1762 _ (fun hx ↦ baseKnot_328_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 336 1560 _ (fun hx ↦ baseKnot_336_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 344 1388 _ (fun hx ↦ baseKnot_344_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 352 1239 _ (fun hx ↦ baseKnot_352_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 360 1098 _ (fun hx ↦ baseKnot_360_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 372 887 _ (fun hx ↦ baseKnot_372_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 384 706 _ (fun hx ↦ baseKnot_384_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 396 558 _ (fun hx ↦ baseKnot_396_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 408 426 _ (fun hx ↦ baseKnot_408_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 420 299 _ (fun hx ↦ baseKnot_420_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 432 202 _ (fun hx ↦ baseKnot_432_le_cubeProb_gt hw hw0 hx) ?_
  refine hstep 444 112 _ (fun hx ↦ baseKnot_444_le_cubeProb_gt hw hw0 hx) ?_
  exact hnil

/-- Base row `ia = 40` (`w₀ ≤ 1 / 5`) DP lower bound for all thresholds `k / 200`. -/
theorem dpNat_40_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 40 / 200) (k : ℕ) :
    (dpNat 40 k : ℝ) / 65536 ≤
      cubeProb {ω : Fin m → Bool | (k : ℝ) / 200 < cubeRademacherSum w ω} := by
  have hw0' : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5 := by linarith
  by_cases hk : k < 445
  · have hdp : (dpNat 40 k : ℝ) / 65536 ≤ (knotStep40 k : ℝ) / 65536 := by
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast dpNat_40_le_knotStep40 hk) (by norm_num)
    exact le_trans hdp
      (knotStep40Aux_le_cubeProb_gt knots40 (knots40_sound hw hw0') k)
  · rw [dpNat_eq_zero_of_ge_445 (Nat.le_of_not_lt hk)]
    simp

end Papers.arxiv_2104_10005
