module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dujella, Gökhan Soydan, "On elliptic
   curves induced by rational Diophantine quadruples", arXiv:2105.07293,
   https://arxiv.org/abs/2105.07293, DOI: https://doi.org/10.3792/pjaa.98.001. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07293.TorsionZ2Z4
public import Papers.arxiv_2105_07293.TwoDescentUpper

import Mathlib.Tactic.NormNum.Prime

/-!
# Exact Mordell–Weil Ranks for Section 3 Curves (ℤ/2ℤ × ℤ/4ℤ)

This module certifies the exact Mordell–Weil rank `Module.finrank ℤ E(ℚ) = 6` for the Section 3
high-rank induced elliptic curves (`rank6Quad1Eval`, `rank6Quad1Paper`, and `rank6Quad2`) of
`arXiv:2105.07293v1` via kernel-decidable 2-descent upper and lower rank certificates.

## Source correspondence

* `arXiv:2105.07293v1`, Section 3 (exact rank 6 for `rank6Quad1Paper` and `rank6Quad2`, plus
  `rank6Quad1Eval`).

## Formalization notes

* See `README.md` (`## Formalization Notes`) regarding `(t, u) = (3, 1/12)`.
-/

public section

open WeierstrassCurve Affine

namespace Papers.arxiv_2105_07293

section rank6Quad1Eval_Section

private abbrev c_rank6Quad1Eval_A : ℕ := 42095947683321
private abbrev c_rank6Quad1Eval_B : ℕ := 2494414822909689
private lemma c_rank6Quad1Eval_hA : 0 < c_rank6Quad1Eval_A := by decide
private lemma c_rank6Quad1Eval_hAB : c_rank6Quad1Eval_A < c_rank6Quad1Eval_B := by decide

private abbrev c_rank6Quad1Eval_psList : List ℕ := [2, 3, 7, 17, 19, 23, 29, 37, 59, 83,
  101, 179, 241, 821, 1867]
private abbrev c_rank6Quad1Eval_ps : Fin 15 → ℕ :=
  arrGetFin c_rank6Quad1Eval_psList.toArray 2 15
private lemma c_rank6Quad1Eval_hmono : StrictMono c_rank6Quad1Eval_ps :=
  strictMono_arrGetFin_of_isStrictMono (l := c_rank6Quad1Eval_psList) (by decide)
private lemma c_rank6Quad1Eval_hpr : ∀ i : Fin 15, (c_rank6Quad1Eval_ps i).Prime :=
  all_nat_prop_arrGetFin_mem (P := Nat.Prime) (l := c_rank6Quad1Eval_psList) (by
    rintro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    all_goals norm_num) 2 (by norm_num) 15
private lemma c_rank6Quad1Eval_hq21 : ∀ i : Fin 15, c_rank6Quad1Eval_ps i < 2 ^ 21 :=
  all_nat_prop_arrGetFin (P := (· < 2 ^ 21)) (l := c_rank6Quad1Eval_psList)
    (by decide) 2 (by decide) 15

private abbrev c_rank6Quad1Eval_specRaw : List (Bool × ℕ) :=
  [
    (true, 3), (true, 6), (true, 8), (true, 9), (true, 10), (true, 11),
    (true, 13)]
private abbrev c_rank6Quad1Eval_spec : Fin 7 → Bool × Fin 15 := fun j ↦
  let e := arrGetFin c_rank6Quad1Eval_specRaw.toArray (false, 0) 7 j
  (e.1, ⟨e.2 % 15, Nat.mod_lt _ (by decide)⟩)

private abbrev c_rank6Quad1Eval_zeroRules : List (Fin 3 × Fin 15) :=
  [(0, 0), (2, 2), (0, 3), (2, 4), (2, 5), (0, 6), (1, 7), (0, 8), (0, 9), (2, 10), (0, 11), (1,
    12), (0, 13), (1, 14)]

private abbrev c_rank6Quad1Eval_lbitRules :
    List (Fin 6 × Fin 15 × ℕ × Bool × ℕ × ℕ × List ℕ) :=
  [ (3, 2, 3, false, 1, 22298, [3, 3, 0, 3, 1, 3, 1, 3, 3, 2, 3, 2, 3, 3, 1]), (4, 3, 3, false, 1,
    28902, [6, 3, 2, 0, 6, 1, 6, 3, 5, 7, 4, 3, 3, 7, 5]), (3, 4, 2, false, 5, 6595, [2, 5, 8, 6, 0,
    2, 1, 6, 2, 8, 5, 4, 8, 2, 9]), (3, 5, 5, false, 8, 4764, [5, 7, 9, 4, 7, 0, 11, 1, 6, 1, 3, 8,
    3, 4, 2]), (4, 6, 2, false, 5, 17563, [2, 8, 6, 11, 3, 9, 0, 4, 1, 5, 12, 11, 3, 3, 14]), (1, 7,
    2, false, 4, 22905, [2, 15, 9, 16, 1, 3, 13, 0, 9, 3, 8, 5, 1, 9, 16]), (4, 8, 2, true, 28,
    28321, [2, 11, 19, 28, 14, 20, 18, 29, 0, 15, 5, 2, 8, 7, 28]), (4, 9, 2, true, 12, 11281, [2,
    13, 16, 10, 11, 40, 19, 28, 15, 0, 6, 21, 18, 27, 37]), (3, 10, 2, false, 21, 4935, [2, 39, 32,
    44, 25, 15, 19, 21, 44, 41, 0, 49, 49, 35, 7]), (4, 11, 2, true, 44, 12453, [2, 19, 67, 14, 52,
    15, 71, 49, 43, 21, 82, 0, 53, 63, 16]), (1, 12, 7, false, 63, 3260, [22, 56, 7, 100, 55, 99,
    92, 66, 78, 18, 15, 17, 0, 87, 105]), (4, 13, 2, false, 400, 2827, [2, 111, 86, 149, 157, 288,
    76, 50, 291, 255, 393, 290, 52, 0, 15]), (1, 14, 2, false, 314, 2811, [2, 896, 762, 106, 638,
    550, 359, 97, 538, 575, 87, 131, 682, 826, 0])]

private abbrev c_rank6Quad1Eval_expectedAll : List ℕ :=
  [
    1, 131076, 8, 524304, 1048608, 64, 4194304, 256,
    512, 33555456, 2048, 134217728, 8192, 536870912, 730683162, 28902,
    216111555, 156111516, 17563, 750551040, 8416929, 16788497, 161715015, 67121317,
    106823680, 2827, 92110848, 262144, 2097152, 8388608, 16777216, 33554432,
    67108864, 268435456]

private abbrev c_rank6Quad1Eval_LIdxsRaw : List (List ℕ) :=
  [
    [0], [0, 2, 7, 8, 10, 25], [0, 14, 2, 15, 3, 4, 17, 6, 19, 7, 21, 22, 25, 27, 29, 31, 32], [2],
    [1, 2, 15, 16, 5, 18, 6, 8, 9, 22, 10, 23, 30, 31], [18, 7, 20, 21, 9, 10, 25, 29, 30, 31], [5],
      [1, 16, 6, 8, 22, 10, 30, 32],
    [7], [8], [9, 31], [10],
    [0, 14, 3, 4, 17, 5, 6, 19, 20, 21, 9, 22, 27, 32], [0, 1, 2, 15, 16, 5, 18, 6, 8, 21, 22, 23],
      [2, 15, 5, 7, 8, 10, 23, 25, 32], [0, 1, 14, 15, 3, 7, 8, 9, 22, 10, 23, 25, 13, 27, 28, 32],
    [0, 14, 15, 16, 17, 5, 7, 8, 9, 22, 10, 23, 13, 29, 30], [0, 1, 14, 2, 15, 3, 4, 17, 6, 19, 7,
      21, 22, 25, 27, 29, 31, 32], [27], [1, 2, 15, 3, 16, 5, 18, 6, 8, 9, 22, 10, 23, 30, 31],
    [4, 18, 7, 20, 21, 9, 10, 25, 29, 30, 31], [28], [6], [29],
    [30], [31], [32], [0, 14, 2, 16, 4, 5, 6, 19, 20, 21, 9, 10],
    [33], [13]]
private abbrev c_rank6Quad1Eval_LIdxs : Fin 30 → List ℕ :=
  arrGetFin c_rank6Quad1Eval_LIdxsRaw.toArray [] 30

private abbrev c_rank6Quad1Eval_vc : VariableChange ℚ :=
  ⟨Units.mk0 (1/21098315) (by norm_num), 0, 0, 0⟩

private lemma c_rank6Quad1Eval_vc_smul :
    c_rank6Quad1Eval_vc • inducedCurve rank6Quad1Eval.1 rank6Quad1Eval.2.1
      rank6Quad1Eval.2.2.1 rank6Quad1Eval.2.2.2 = diagQ c_rank6Quad1Eval_A c_rank6Quad1Eval_B
        := by
  ext <;> simp only [c_rank6Quad1Eval_vc, rank6Quad1Eval_def, diagQ_a₁, diagQ_a₂, diagQ_a₃,
    diagQ_a₄, diagQ_a₆, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, inducedCurve_a₁, inducedCurve_a₂,
    inducedCurve_a₃, inducedCurve_a₄, inducedCurve_a₆, Units.val_inv_eq_inv_val,
    Units.val_mk0] <;> norm_num

private lemma c_rank6Quad1Eval_rA_sq : 6488139 ^ 2 = c_rank6Quad1Eval_A := by decide
private lemma c_rank6Quad1Eval_rB_sq : 49944117 ^ 2 = c_rank6Quad1Eval_B := by decide
private lemma c_rank6Quad1Eval_half_eq :
    (((6488139 : ℤ) * 49944117 * ((6488139 : ℤ) + 49944117)) ^ 2 * ((1 : ℕ) : ℤ) ^ 3 : ℤ) =
      ((6488139 : ℤ) * 49944117) * (((6488139 : ℤ) * 49944117) + ((6488139 ^ 2 : ℕ) : ℤ) * 1) *
        (((6488139 : ℤ) * 49944117) + ((49944117 ^ 2 : ℕ) : ℤ) * 1) * ((1 : ℕ) : ℤ) ^ 2 := by
  decide

private lemma c_rank6Quad1Eval_finrank_le :
    Module.finrank ℤ (diagQ c_rank6Quad1Eval_A c_rank6Quad1Eval_B).toAffine.Point ≤ 6 := by
  refine diag_finrank_le_of_upper_cert c_rank6Quad1Eval_hA c_rank6Quad1Eval_hAB
    c_rank6Quad1Eval_ps
    c_rank6Quad1Eval_hmono c_rank6Quad1Eval_hpr c_rank6Quad1Eval_hq21 c_rank6Quad1Eval_spec
    [(3, 2), (7, 4), (19, 2), (23, 2), (101, 2)] [(3, 2), (37, 2), (241, 2), (1867, 2)] [(2, 8),
      (3, 3), (17, 1), (29, 1), (59, 1), (83, 1), (179, 1), (821, 1)] (by decide)
    c_rank6Quad1Eval_zeroRules (by decide) c_rank6Quad1Eval_lbitRules (by decide)
    (none) c_rank6Quad1Eval_expectedAll (by decide) (by decide) c_rank6Quad1Eval_LIdxs (by
      decide) ?_
  have h2 := diag_two_nsmul_halfPtA (by decide : 0 < 6488139)
    (by decide : 6488139 < 49944117) c_rank6Quad1Eval_half_eq
  obtain ⟨R, h2R, _⟩ := diag_halfPtA_cast (by decide : 0 < 6488139 ^ 2)
    (Nat.pow_lt_pow_left (by decide : 6488139 < 49944117) (by decide))
    c_rank6Quad1Eval_hA c_rank6Quad1Eval_hAB c_rank6Quad1Eval_rA_sq c_rank6Quad1Eval_rB_sq _ h2
  exact Or.inl ⟨R, h2R⟩

private abbrev c_rank6Quad1Eval_ptRaw : List (ℤ × ℤ × ℕ × ℕ) :=
  [
    (6403261375385161, 1119383640066020520002210, 9, 27), (86748073433206305561,
      837003906549291450140271466191, 2500, 125000),
    (89921906892372736755847, 65295372849124185786279388403995264, 160554241, 2034382787711),
      (62998638857479, 4114871045261910069760, 1, 1),
    (7942549256587742339025, 2240674405985715783585300243709110, 24990001, 124925014999),
      (272171858976066321, 1977817308731276162935633155, 8836, 830584)]
private abbrev c_rank6Quad1Eval_ptData : Fin 6 → ℤ × ℤ × ℕ × ℕ :=
  arrGetFin c_rank6Quad1Eval_ptRaw.toArray (0, 0, 1, 1) 6

private abbrev c_rank6Quad1Eval_TmatRaw : List (List Bool) :=
  [
    [true, false], [true, false], [true, false], [true, false],
    [true, false], [false, true], [true, true], [true, true]]
private abbrev c_rank6Quad1Eval_Tmat : Fin 8 → Fin 2 → Bool :=
  arrGetFin2 (c_rank6Quad1Eval_TmatRaw.map List.toArray).toArray false 8 2

private abbrev c_rank6Quad1Eval_PmatRaw : List (List Bool) :=
  [
    [false, false, false, false, false, false], [false, false, true, true, false, false], [true,
      false, false, false, true, false],
    [false, false, false, false, true, false], [false, false, false, false, false, true], [false,
      false, false, false, false, false],
    [false, false, false, true, false, false], [false, true, false, false, false, false]]
private abbrev c_rank6Quad1Eval_Pmat : Fin 8 → Fin 6 → Bool :=
  arrGetFin2 (c_rank6Quad1Eval_PmatRaw.map List.toArray).toArray false 8 6

private abbrev c_rank6Quad1Eval_LRaw : List (List Bool) :=
  [
    [false, false, true, true, false, false, false, false], [true, false, false, false, false,
      true, false, true], [false, true, false, false, false, true, true, false],
    [true, false, false, false, false, true, true, false], [true, false, false, true, false,
      false, false, false], [true, false, false, false, true, false, false, false]]
private abbrev c_rank6Quad1Eval_L : Fin 6 → Fin 8 → Bool :=
  arrGetFin2 (c_rank6Quad1Eval_LRaw.map List.toArray).toArray false 6 8

private lemma c_rank6Quad1Eval_finrank_ge :
    6 ≤ Module.finrank ℤ (diagQ c_rank6Quad1Eval_A c_rank6Quad1Eval_B).toAffine.Point := by
  have htor :=
    torsion_equiv_of_variableChange_diagQ c_rank6Quad1Eval_vc c_rank6Quad1Eval_vc_smul
      rank6Quad1Eval_torsion
  let hA0 : 0 < 6488139 ^ 2 := pow_pos (by decide : 0 < 6488139) 2
  let hAB0 : 6488139 ^ 2 < 49944117 ^ 2 :=
    Nat.pow_lt_pow_left (by decide : 6488139 < 49944117) (by decide)
  let R0 : (diagQ (6488139 ^ 2) (49944117 ^ 2)).toAffine.Point :=
    ptOfInts (6488139 ^ 2) (49944117 ^ 2) hA0 hAB0 ((6488139 : ℤ) * 49944117)
      ((6488139 : ℤ) * 49944117 * ((6488139 : ℤ) + 49944117)) 1 1
      (by decide) (by decide) c_rank6Quad1Eval_half_eq
  have h2R0 : 2 • R0 = diagPtA (6488139 ^ 2) (49944117 ^ 2) hA0 hAB0 :=
    diag_two_nsmul_halfPtA (by decide : 0 < 6488139)
      (by decide : 6488139 < 49944117) c_rank6Quad1Eval_half_eq
  obtain ⟨R, h2R, hR_hom⟩ := diag_halfPtA_cast hA0 hAB0 c_rank6Quad1Eval_hA c_rank6Quad1Eval_hAB
    c_rank6Quad1Eval_rA_sq c_rank6Quad1Eval_rB_sq R0 h2R0
  have hT0 : ∀ m : Fin 8, diagHom c_rank6Quad1Eval_A c_rank6Quad1Eval_B c_rank6Quad1Eval_hA
    c_rank6Quad1Eval_hAB
      (fun j ↦ ((c_rank6Quad1Eval_spec j).1, c_rank6Quad1Eval_ps (c_rank6Quad1Eval_spec j).2))
      (fun j ↦ c_rank6Quad1Eval_hpr (c_rank6Quad1Eval_spec j).2)
      (diagPtB c_rank6Quad1Eval_A c_rank6Quad1Eval_B c_rank6Quad1Eval_hA c_rank6Quad1Eval_hAB)
        m = b2z (c_rank6Quad1Eval_Tmat m 0) := fun m ↦ by
    rw [diagHom_ptB c_rank6Quad1Eval_hA c_rank6Quad1Eval_hAB _ _ (by decide)]
    congr 1; revert m; decide
  have hT1 : ∀ m : Fin 8, diagHom c_rank6Quad1Eval_A c_rank6Quad1Eval_B c_rank6Quad1Eval_hA
    c_rank6Quad1Eval_hAB
      (fun j ↦ ((c_rank6Quad1Eval_spec j).1, c_rank6Quad1Eval_ps (c_rank6Quad1Eval_spec j).2))
      (fun j ↦ c_rank6Quad1Eval_hpr (c_rank6Quad1Eval_spec j).2) R m = b2z
        (c_rank6Quad1Eval_Tmat m 1) := fun m ↦ by
    rw [hR_hom (fun j ↦ ((c_rank6Quad1Eval_spec j).1,
      c_rank6Quad1Eval_ps (c_rank6Quad1Eval_spec j).2))
      (fun j ↦ c_rank6Quad1Eval_hpr (c_rank6Quad1Eval_spec j).2) m]
    rw [diagHom_ptOfInts hA0 hAB0 _ _ (by decide) (by decide) (by decide)
      (by decide) c_rank6Quad1Eval_half_eq (by decide) m]
    congr 1; revert m; decide
  refine diag_finrank_ge_of_ptData c_rank6Quad1Eval_hA c_rank6Quad1Eval_hAB c_rank6Quad1Eval_ps
    c_rank6Quad1Eval_hpr c_rank6Quad1Eval_spec
    (diagPtB c_rank6Quad1Eval_A c_rank6Quad1Eval_B c_rank6Quad1Eval_hA c_rank6Quad1Eval_hAB) R
      c_rank6Quad1Eval_Tmat
    (fun φ h0 h1 ↦ diag_tor_vanish_z2z4 c_rank6Quad1Eval_hA c_rank6Quad1Eval_hAB htor
      (diagPtA_ne_zero _ _ c_rank6Quad1Eval_hA c_rank6Quad1Eval_hAB) (two_nsmul_diagPtA _ _
        c_rank6Quad1Eval_hA c_rank6Quad1Eval_hAB)
      (diagPtB_ne_zero _ _ c_rank6Quad1Eval_hA c_rank6Quad1Eval_hAB) (two_nsmul_diagPtB _ _
        c_rank6Quad1Eval_hA c_rank6Quad1Eval_hAB)
      (diagPtA_ne_diagPtB _ _ c_rank6Quad1Eval_hA c_rank6Quad1Eval_hAB).symm h2R φ h0 h1)
    hT0 hT1 c_rank6Quad1Eval_ptData c_rank6Quad1Eval_Pmat (by decide) c_rank6Quad1Eval_L (by
      decide) (by decide)

/-- The elliptic curve induced by `rank6Quad1Eval` (`(t, u) = (3, 1/12)`) has Mordell–Weil rank
  `6` (`arXiv:2105.07293v1`, Section 3). -/
theorem rank6Quad1Eval_finrank :
    Module.finrank ℤ (inducedCurve rank6Quad1Eval.1 rank6Quad1Eval.2.1
      rank6Quad1Eval.2.2.1 rank6Quad1Eval.2.2.2).toAffine.Point = 6 :=
  finrank_eq_of_variableChange_diagQ c_rank6Quad1Eval_vc c_rank6Quad1Eval_vc_smul 6
    (le_antisymm c_rank6Quad1Eval_finrank_le c_rank6Quad1Eval_finrank_ge)


end rank6Quad1Eval_Section

section rank6Quad1Paper_Section

private abbrev c_rank6Quad1Paper_A : ℕ := 59865749391616
private abbrev c_rank6Quad1Paper_B : ℕ := 248178402035041
private lemma c_rank6Quad1Paper_hA : 0 < c_rank6Quad1Paper_A := by decide
private lemma c_rank6Quad1Paper_hAB : c_rank6Quad1Paper_A < c_rank6Quad1Paper_B := by decide

private abbrev c_rank6Quad1Paper_psList : List ℕ := [2, 3, 5, 7, 17, 19, 29, 31, 37, 71,
  97, 139, 151, 241, 3229]
private abbrev c_rank6Quad1Paper_ps : Fin 15 → ℕ :=
  arrGetFin c_rank6Quad1Paper_psList.toArray 2 15
private lemma c_rank6Quad1Paper_hmono : StrictMono c_rank6Quad1Paper_ps :=
  strictMono_arrGetFin_of_isStrictMono (l := c_rank6Quad1Paper_psList) (by decide)
private lemma c_rank6Quad1Paper_hpr : ∀ i : Fin 15, (c_rank6Quad1Paper_ps i).Prime :=
  all_nat_prop_arrGetFin_mem (P := Nat.Prime) (l := c_rank6Quad1Paper_psList) (by
    rintro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    all_goals norm_num) 2 (by norm_num) 15
private lemma c_rank6Quad1Paper_hq21 : ∀ i : Fin 15, c_rank6Quad1Paper_ps i < 2 ^ 21 :=
  all_nat_prop_arrGetFin (P := (· < 2 ^ 21)) (l := c_rank6Quad1Paper_psList)
    (by decide) 2 (by decide) 15

private abbrev c_rank6Quad1Paper_specRaw : List (Bool × ℕ) :=
  [
    (true, 3), (true, 8), (true, 9), (true, 10), (true, 11), (true, 13),
    (true, 14)]
private abbrev c_rank6Quad1Paper_spec : Fin 7 → Bool × Fin 15 := fun j ↦
  let e := arrGetFin c_rank6Quad1Paper_specRaw.toArray (false, 0) 7 j
  (e.1, ⟨e.2 % 15, Nat.mod_lt _ (by decide)⟩)

private abbrev c_rank6Quad1Paper_zeroRules : List (Fin 3 × Fin 15) :=
  [(2, 0), (0, 1), (0, 2), (2, 3), (1, 4), (1, 5), (0, 6), (0, 7), (0, 8), (2, 9), (0, 10), (2,
    11), (1, 12), (0, 13), (0, 14)]

private abbrev c_rank6Quad1Paper_lbitRules :
    List (Fin 6 × Fin 15 × ℕ × Bool × ℕ × ℕ × List ℕ) :=
  [ (4, 1, 2, true, 1, 597, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (5, 2, 2, false, 2,
    1307, [2, 1, 0, 2, 2, 2, 2, 1, 2, 1, 2, 2, 1, 1, 2]), (3, 3, 3, false, 3, 11446, [3, 3, 1, 0, 3,
    1, 1, 3, 3, 1, 2, 2, 2, 3, 3]), (1, 4, 3, false, 1, 12238, [6, 3, 7, 2, 0, 6, 6, 5, 3, 3, 6, 3,
    7, 3, 4]), (1, 5, 2, false, 2, 30659, [2, 5, 9, 8, 6, 0, 1, 9, 6, 3, 2, 5, 6, 8, 6]), (4, 6, 2,
    false, 8, 17843, [2, 8, 11, 6, 11, 3, 0, 2, 4, 10, 7, 9, 8, 3, 7]), (4, 7, 3, true, 4, 14674,
    [8, 3, 6, 10, 12, 9, 5, 0, 7, 3, 2, 13, 9, 14, 6]), (4, 8, 2, false, 13, 9461, [2, 15, 11, 9,
    16, 1, 13, 5, 0, 16, 3, 18, 15, 1, 11]), (3, 9, 7, false, 14, 27800, [12, 28, 17, 7, 30, 27, 10,
    2, 26, 0, 18, 11, 3, 14, 5]), (4, 10, 5, false, 35, 19324, [14, 10, 5, 36, 45, 17, 40, 15, 31,
    8, 0, 4, 32, 12, 25]), (3, 11, 2, false, 25, 29747, [2, 59, 12, 29, 27, 49, 53, 46, 68, 40, 65,
    0, 21, 64, 8]), (1, 12, 3, false, 56, 522, [46, 3, 55, 25, 35, 64, 28, 22, 43, 45, 61, 21, 0,
    40, 71]), (4, 13, 7, false, 94, 3000, [22, 56, 103, 7, 100, 55, 92, 82, 66, 16, 45, 3, 67, 0,
    108]), (4, 14, 2, false, 57, 3681, [2, 756, 1586, 548, 1159, 884, 689, 775, 341, 502, 1232, 658,
    741, 588, 0])]

private abbrev c_rank6Quad1Paper_expectedAll : List ℕ :=
  [
    32769, 2, 4, 262152, 524288, 1048576, 64, 128,
    256, 16777728, 1024, 67110912, 134217728, 8192, 16384, 66133,
    1307, 375073974, 401014784, 1004634112, 17843, 4208978, 9461, 910978200,
    19324, 974779443, 17104896, 3000, 3681, 262144, 8388608, 16777216,
    33554432, 67108864, 268435456, 536870912]

private abbrev c_rank6Quad1Paper_LIdxsRaw : List (List ℕ) :=
  [
    [1, 2, 3, 6, 20, 7, 9, 10, 24, 11, 29, 31, 33], [1], [2], [3, 29],
    [2, 16, 6, 20, 7, 8, 9, 24, 11, 31, 33], [1, 2, 16, 3, 6, 7, 8, 22, 13, 29], [6], [7],
    [8], [9, 31], [10], [11, 33],
    [2, 3, 4, 20, 7, 21, 22, 23, 10, 13, 32, 33, 34, 35], [13], [1, 2, 6, 20, 8, 22, 13], [0, 1, 2,
      3, 6, 20, 7, 9, 10, 24, 11, 29, 31, 33],
    [1, 15, 2, 16, 3, 6, 8, 9, 10, 29, 31], [15, 3, 17, 5, 6, 20, 7, 8, 9, 23, 10, 31, 35], [29],
      [4],
    [5], [2, 3, 17, 4, 18, 5, 20, 7, 22, 9, 10, 24, 30], [1, 16, 3, 4, 22, 9, 23, 10, 24, 31, 32,
      33, 34, 35], [30],
    [31], [32], [33], [0, 1, 15, 2, 17, 18, 5, 19, 8, 23, 24, 11],
    [34], [35]]
private abbrev c_rank6Quad1Paper_LIdxs : Fin 30 → List ℕ :=
  arrGetFin c_rank6Quad1Paper_LIdxsRaw.toArray [] 30

private abbrev c_rank6Quad1Paper_vc : VariableChange ℚ :=
  ⟨Units.mk0 (1/6612704) (by norm_num), 0, 0, 0⟩

private lemma c_rank6Quad1Paper_vc_smul :
    c_rank6Quad1Paper_vc • inducedCurve rank6Quad1Paper.1 rank6Quad1Paper.2.1
      rank6Quad1Paper.2.2.1 rank6Quad1Paper.2.2.2 = diagQ c_rank6Quad1Paper_A
        c_rank6Quad1Paper_B := by
  ext <;> simp only [c_rank6Quad1Paper_vc, rank6Quad1Paper_def, diagQ_a₁, diagQ_a₂, diagQ_a₃,
    diagQ_a₄, diagQ_a₆, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, inducedCurve_a₁, inducedCurve_a₂,
    inducedCurve_a₃, inducedCurve_a₄, inducedCurve_a₆, Units.val_inv_eq_inv_val,
    Units.val_mk0] <;> norm_num

private lemma c_rank6Quad1Paper_rA_sq : 7737296 ^ 2 = c_rank6Quad1Paper_A := by decide
private lemma c_rank6Quad1Paper_rB_sq : 15753679 ^ 2 = c_rank6Quad1Paper_B := by decide
private lemma c_rank6Quad1Paper_half_eq :
    (((7737296 : ℤ) * 15753679 * ((7737296 : ℤ) + 15753679)) ^ 2 * ((1 : ℕ) : ℤ) ^ 3 : ℤ) =
      ((7737296 : ℤ) * 15753679) * (((7737296 : ℤ) * 15753679) + ((7737296 ^ 2 : ℕ) : ℤ) * 1) *
        (((7737296 : ℤ) * 15753679) + ((15753679 ^ 2 : ℕ) : ℤ) * 1) * ((1 : ℕ) : ℤ) ^ 2 := by
  decide

private lemma c_rank6Quad1Paper_finrank_le :
    Module.finrank ℤ (diagQ c_rank6Quad1Paper_A c_rank6Quad1Paper_B).toAffine.Point ≤ 6 := by
  refine diag_finrank_le_of_upper_cert c_rank6Quad1Paper_hA c_rank6Quad1Paper_hAB
    c_rank6Quad1Paper_ps
    c_rank6Quad1Paper_hmono c_rank6Quad1Paper_hpr c_rank6Quad1Paper_hq21 c_rank6Quad1Paper_spec
    [(2, 8), (7, 4), (71, 2), (139, 2)] [(17, 4), (19, 4), (151, 2)] [(3, 1), (5, 2), (29, 1),
      (31, 1), (37, 1), (97, 1), (241, 1), (3229, 1)] (by decide)
    c_rank6Quad1Paper_zeroRules (by decide) c_rank6Quad1Paper_lbitRules (by decide)
    (none) c_rank6Quad1Paper_expectedAll (by decide) (by decide) c_rank6Quad1Paper_LIdxs (by
      decide) ?_
  have h2 := diag_two_nsmul_halfPtA (by decide : 0 < 7737296)
    (by decide : 7737296 < 15753679) c_rank6Quad1Paper_half_eq
  obtain ⟨R, h2R, _⟩ := diag_halfPtA_cast (by decide : 0 < 7737296 ^ 2)
    (Nat.pow_lt_pow_left (by decide : 7737296 < 15753679) (by decide))
    c_rank6Quad1Paper_hA c_rank6Quad1Paper_hAB c_rank6Quad1Paper_rA_sq c_rank6Quad1Paper_rB_sq
      _ h2
  exact Or.inl ⟨R, h2R⟩

private abbrev c_rank6Quad1Paper_ptRaw : List (ℤ × ℤ × ℕ × ℕ) :=
  [
    (22067859150736, 699022234698065510288, 1, 1), (167187996623800421024,
      600123544775063060524540986372000, 379041961, 7379567938709),
    (906089967892689812281, 27626840458555637542289548986827, 76176, 21024576), (892509001920256,
      63193760549098758656000, 9, 27),
    (17909157553811922774544, 2712580957787094842400641186392720, 15673681, 62052103079),
      (4262240468412987605216, 308927742623809367394561155323680, 3108169, 5479701947)]
private abbrev c_rank6Quad1Paper_ptData : Fin 6 → ℤ × ℤ × ℕ × ℕ :=
  arrGetFin c_rank6Quad1Paper_ptRaw.toArray (0, 0, 1, 1) 6

private abbrev c_rank6Quad1Paper_TmatRaw : List (List Bool) :=
  [
    [true, false], [false, false], [true, false], [false, true],
    [true, true], [false, true], [true, false], [true, true]]
private abbrev c_rank6Quad1Paper_Tmat : Fin 8 → Fin 2 → Bool :=
  arrGetFin2 (c_rank6Quad1Paper_TmatRaw.map List.toArray).toArray false 8 2

private abbrev c_rank6Quad1Paper_PmatRaw : List (List Bool) :=
  [
    [false, false, false, false, false, false], [false, true, false, false, false, false], [true,
      false, false, false, false, false],
    [false, false, false, false, false, true], [false, false, true, true, true, false], [false,
      false, false, false, false, false],
    [false, false, true, false, false, false], [false, false, false, false, true, false]]
private abbrev c_rank6Quad1Paper_Pmat : Fin 8 → Fin 6 → Bool :=
  arrGetFin2 (c_rank6Quad1Paper_PmatRaw.map List.toArray).toArray false 8 6

private abbrev c_rank6Quad1Paper_LRaw : List (List Bool) :=
  [
    [true, false, true, false, false, false, false, false], [false, true, false, false, false,
      false, false, false], [true, false, false, false, false, false, true, false],
    [true, false, false, false, true, false, true, true], [true, false, false, false, false, true,
      false, true], [false, false, false, true, false, true, false, false]]
private abbrev c_rank6Quad1Paper_L : Fin 6 → Fin 8 → Bool :=
  arrGetFin2 (c_rank6Quad1Paper_LRaw.map List.toArray).toArray false 6 8

private lemma c_rank6Quad1Paper_finrank_ge :
    6 ≤ Module.finrank ℤ (diagQ c_rank6Quad1Paper_A c_rank6Quad1Paper_B).toAffine.Point := by
  have htor :=
    torsion_equiv_of_variableChange_diagQ c_rank6Quad1Paper_vc c_rank6Quad1Paper_vc_smul
      rank6Quad1Paper_torsion
  let hA0 : 0 < 7737296 ^ 2 := pow_pos (by decide : 0 < 7737296) 2
  let hAB0 : 7737296 ^ 2 < 15753679 ^ 2 :=
    Nat.pow_lt_pow_left (by decide : 7737296 < 15753679) (by decide)
  let R0 : (diagQ (7737296 ^ 2) (15753679 ^ 2)).toAffine.Point :=
    ptOfInts (7737296 ^ 2) (15753679 ^ 2) hA0 hAB0 ((7737296 : ℤ) * 15753679)
      ((7737296 : ℤ) * 15753679 * ((7737296 : ℤ) + 15753679)) 1 1
      (by decide) (by decide) c_rank6Quad1Paper_half_eq
  have h2R0 : 2 • R0 = diagPtA (7737296 ^ 2) (15753679 ^ 2) hA0 hAB0 :=
    diag_two_nsmul_halfPtA (by decide : 0 < 7737296)
      (by decide : 7737296 < 15753679) c_rank6Quad1Paper_half_eq
  obtain ⟨R, h2R, hR_hom⟩ := diag_halfPtA_cast hA0 hAB0 c_rank6Quad1Paper_hA c_rank6Quad1Paper_hAB
    c_rank6Quad1Paper_rA_sq c_rank6Quad1Paper_rB_sq R0 h2R0
  have hT0 : ∀ m : Fin 8, diagHom c_rank6Quad1Paper_A c_rank6Quad1Paper_B c_rank6Quad1Paper_hA
    c_rank6Quad1Paper_hAB
      (fun j ↦ ((c_rank6Quad1Paper_spec j).1, c_rank6Quad1Paper_ps (c_rank6Quad1Paper_spec j).2))
      (fun j ↦ c_rank6Quad1Paper_hpr (c_rank6Quad1Paper_spec j).2)
      (diagPtB c_rank6Quad1Paper_A c_rank6Quad1Paper_B c_rank6Quad1Paper_hA
        c_rank6Quad1Paper_hAB) m = b2z (c_rank6Quad1Paper_Tmat m 0) := fun m ↦ by
    rw [diagHom_ptB c_rank6Quad1Paper_hA c_rank6Quad1Paper_hAB _ _ (by decide)]
    congr 1; revert m; decide
  have hT1 : ∀ m : Fin 8, diagHom c_rank6Quad1Paper_A c_rank6Quad1Paper_B c_rank6Quad1Paper_hA
    c_rank6Quad1Paper_hAB
      (fun j ↦ ((c_rank6Quad1Paper_spec j).1, c_rank6Quad1Paper_ps (c_rank6Quad1Paper_spec j).2))
      (fun j ↦ c_rank6Quad1Paper_hpr (c_rank6Quad1Paper_spec j).2) R m = b2z
        (c_rank6Quad1Paper_Tmat m 1) := fun m ↦ by
    rw [hR_hom (fun j ↦ ((c_rank6Quad1Paper_spec j).1,
      c_rank6Quad1Paper_ps (c_rank6Quad1Paper_spec j).2))
      (fun j ↦ c_rank6Quad1Paper_hpr (c_rank6Quad1Paper_spec j).2) m]
    rw [diagHom_ptOfInts hA0 hAB0 _ _ (by decide) (by decide) (by decide)
      (by decide) c_rank6Quad1Paper_half_eq (by decide) m]
    congr 1; revert m; decide
  refine diag_finrank_ge_of_ptData c_rank6Quad1Paper_hA c_rank6Quad1Paper_hAB
    c_rank6Quad1Paper_ps c_rank6Quad1Paper_hpr c_rank6Quad1Paper_spec
    (diagPtB c_rank6Quad1Paper_A c_rank6Quad1Paper_B c_rank6Quad1Paper_hA
      c_rank6Quad1Paper_hAB) R c_rank6Quad1Paper_Tmat
    (fun φ h0 h1 ↦ diag_tor_vanish_z2z4 c_rank6Quad1Paper_hA c_rank6Quad1Paper_hAB htor
      (diagPtA_ne_zero _ _ c_rank6Quad1Paper_hA c_rank6Quad1Paper_hAB) (two_nsmul_diagPtA _ _
        c_rank6Quad1Paper_hA c_rank6Quad1Paper_hAB)
      (diagPtB_ne_zero _ _ c_rank6Quad1Paper_hA c_rank6Quad1Paper_hAB) (two_nsmul_diagPtB _ _
        c_rank6Quad1Paper_hA c_rank6Quad1Paper_hAB)
      (diagPtA_ne_diagPtB _ _ c_rank6Quad1Paper_hA c_rank6Quad1Paper_hAB).symm h2R φ h0 h1)
    hT0 hT1 c_rank6Quad1Paper_ptData c_rank6Quad1Paper_Pmat (by decide) c_rank6Quad1Paper_L (by
      decide) (by decide)

/-- The elliptic curve induced by `rank6Quad1Paper` has Mordell–Weil rank `6`
  (`arXiv:2105.07293v1`, Section 3). -/
theorem rank6Quad1Paper_finrank :
    Module.finrank ℤ (inducedCurve rank6Quad1Paper.1 rank6Quad1Paper.2.1
      rank6Quad1Paper.2.2.1 rank6Quad1Paper.2.2.2).toAffine.Point = 6 :=
  finrank_eq_of_variableChange_diagQ c_rank6Quad1Paper_vc c_rank6Quad1Paper_vc_smul 6
    (le_antisymm c_rank6Quad1Paper_finrank_le c_rank6Quad1Paper_finrank_ge)


end rank6Quad1Paper_Section

section rank6Quad2_Section

private abbrev c_rank6Quad2_A : ℕ := 70533122352538338077641
private abbrev c_rank6Quad2_B : ℕ := 247856485578680793796641
private lemma c_rank6Quad2_hA : 0 < c_rank6Quad2_A := by decide
private lemma c_rank6Quad2_hAB : c_rank6Quad2_A < c_rank6Quad2_B := by decide

private abbrev c_rank6Quad2_psList : List ℕ := [2, 3, 5, 7, 11, 17, 19, 23, 37, 41, 67, 73,
  113, 131, 151, 281, 491, 1019, 1303, 47623, 195497]
private abbrev c_rank6Quad2_ps : Fin 21 → ℕ :=
  arrGetFin c_rank6Quad2_psList.toArray 2 21
private lemma c_rank6Quad2_hmono : StrictMono c_rank6Quad2_ps :=
  strictMono_arrGetFin_of_isStrictMono (l := c_rank6Quad2_psList) (by decide)
private lemma c_rank6Quad2_hpr : ∀ i : Fin 21, (c_rank6Quad2_ps i).Prime :=
  all_nat_prop_arrGetFin_mem (P := Nat.Prime) (l := c_rank6Quad2_psList) (by
    rintro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num) 2 (by norm_num) 21
private lemma c_rank6Quad2_hq21 : ∀ i : Fin 21, c_rank6Quad2_ps i < 2 ^ 21 :=
  all_nat_prop_arrGetFin (P := (· < 2 ^ 21)) (l := c_rank6Quad2_psList)
    (by decide) 2 (by decide) 21

private abbrev c_rank6Quad2_specRaw : List (Bool × ℕ) :=
  [
    (true, 9), (true, 12), (true, 13), (true, 14), (true, 18), (true, 19),
    (true, 20)]
private abbrev c_rank6Quad2_spec : Fin 7 → Bool × Fin 21 := fun j ↦
  let e := arrGetFin c_rank6Quad2_specRaw.toArray (false, 0) 7 j
  (e.1, ⟨e.2 % 21, Nat.mod_lt _ (by decide)⟩)

private abbrev c_rank6Quad2_zeroRules : List (Fin 3 × Fin 21) :=
  [(0, 0), (1, 1), (0, 2), (2, 3), (1, 4), (0, 5), (1, 6), (1, 7), (0, 8), (0, 9), (0, 10), (0,
    11), (2, 12), (2, 13), (0, 14), (2, 15), (1, 16), (1, 17), (2, 18), (0, 19), (0, 20)]

private abbrev c_rank6Quad2_lbitRules :
    List (Fin 6 × Fin 21 × ℕ × Bool × ℕ × ℕ × List ℕ) :=
  [ (1, 1, 2, false, 1, 1290933, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
    (4, 2, 2, false, 2, 1842603, [2, 1, 0, 2, 1, 2, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2]),
    (3, 3, 3, false, 3, 10854, [3, 3, 1, 0, 2, 3, 1, 3, 3, 2, 2, 3, 1, 1, 2, 1, 1, 2, 1, 3, 1]), (1,
    4, 2, false, 1, 256617, [2, 5, 4, 5, 0, 1, 4, 1, 2, 4, 1, 5, 5, 3, 4, 1, 5, 5, 4, 2, 4]), (4, 5,
    3, false, 6, 1850270, [6, 3, 7, 2, 4, 0, 6, 1, 3, 2, 4, 7, 4, 6, 7, 3, 7, 4, 4, 1, 5]), (1, 6,
    2, false, 1, 186115, [2, 5, 9, 8, 7, 6, 0, 2, 6, 5, 1, 4, 6, 6, 6, 7, 4, 9, 7, 3, 5]), (1, 7, 5,
    false, 1, 1480060, [5, 7, 5, 9, 3, 4, 7, 0, 1, 8, 6, 2, 6, 4, 6, 5, 10, 9, 11, 6, 10]), (4, 8,
    2, false, 17, 438501, [2, 15, 11, 9, 14, 16, 1, 3, 0, 2, 17, 6, 2, 15, 15, 9, 11, 15, 4, 2,
    10]), (4, 9, 3, false, 14, 705658, [17, 3, 13, 12, 19, 16, 4, 8, 18, 0, 18, 14, 20, 7, 17, 8, 9,
    8, 14, 5, 3]), (4, 10, 2, true, 6, 1872415, [2, 26, 12, 9, 25, 33, 32, 31, 29, 22, 0, 26, 5, 8,
    33, 19, 25, 9, 23, 21, 7]), (4, 11, 5, false, 23, 389180, [32, 21, 5, 20, 36, 31, 26, 13, 16,
    25, 33, 0, 28, 12, 5, 23, 22, 17, 23, 10, 21]), (3, 12, 3, false, 2, 118246, [51, 3, 44, 32, 24,
    27, 31, 42, 26, 43, 38, 28, 0, 40, 1, 39, 2, 51, 25, 29, 32]), (3, 13, 2, false, 32, 888289, [2,
    38, 23, 20, 50, 54, 13, 35, 27, 33, 38, 43, 47, 0, 46, 13, 14, 44, 36, 3, 62]), (4, 14, 3, true,
    25, 179850, [46, 3, 55, 25, 39, 35, 64, 62, 43, 24, 72, 70, 43, 53, 0, 36, 75, 43, 47, 71, 42]),
    (3, 15, 3, false, 43, 1015762, [132, 3, 75, 102, 95, 110, 30, 120, 119, 70, 117, 93, 45, 127,
    36, 0, 61, 99, 16, 11, 124]), (1, 16, 2, false, 111, 580809, [2, 113, 147, 104, 216, 80, 23,
    111, 77, 63, 25, 51, 186, 71, 93, 215, 0, 77, 199, 188, 55]), (1, 17, 2, false, 199, 1419017,
    [2, 375, 32, 415, 101, 400, 324, 467, 357, 150, 120, 271, 420, 425, 298, 436, 289, 0, 473, 234,
    488]), (3, 18, 3, false, 235, 1165694, [551, 3, 620, 361, 421, 275, 177, 487, 258, 282, 120,
    211, 479, 572, 570, 160, 602, 484, 0, 68, 38]), (4, 19, 3, true, 23114, 1491710, [21963, 3, 378,
    16545, 15026, 5568, 4619, 4801, 16853, 10333, 3867, 8235, 18185, 22453, 17514, 23335, 20766,
    11597, 13982, 0, 19746]), (4, 20, 3, false, 6389, 918694, [93064, 3, 84608, 74828, 61365, 76082,
    77346, 64188, 46617, 78449, 10034, 81221, 6963, 91414, 86817, 23195, 85390, 13585, 30024, 40028,
    0])]

private abbrev c_rank6Quad2_expectedAll : List ℕ :=
  [
    1, 4194304, 4, 16777224, 33554432, 32, 134217728, 268435456,
    256, 512, 1024, 2048, 8589938688, 17179877376, 16384, 68719509504,
    137438953472, 274877906944, 549756076032, 524288, 1048576, 2707282722816, 1842603, 22762498662,
    538164854784, 1850270, 390311444480, 3103910789120, 438501, 705658, 2149356063, 389180,
    247979953638, 1862877941217, 34359918218, 2130208325586, 1218044755968, 2975894339584,
      2444638669182, 1099513119486,
    918694, 1073741824, 8589934592, 17179869184, 34359738368, 549755813888, 1099511627776,
      2199023255552]

private abbrev c_rank6Quad2_LIdxsRaw : List (List ℕ) :=
  [
    [0], [22, 23, 4, 5, 6, 26, 7, 27, 8, 9, 29, 10, 30, 11, 12, 14, 34, 15, 36, 19, 43, 44, 45, 46,
      47], [2], [1, 21, 2, 22, 4, 24, 5, 8, 28, 9, 29, 30, 11, 12, 32, 13, 33, 15, 36, 42, 43, 44,
        45, 47],
    [0, 2, 22, 5, 25, 9, 10, 13, 43], [5], [0, 1, 21, 23, 24, 5, 6, 26, 7, 27, 9, 11, 32, 13, 33,
      14, 18, 19, 42, 44, 45, 46], [1, 21, 2, 22, 23, 24, 5, 25, 6, 26, 7, 27, 9, 29, 10, 12, 32,
        13, 33, 34, 18, 45, 46],
    [8], [9], [10], [11],
    [12, 42], [13, 43], [14], [1, 21, 2, 3, 24, 26, 8, 28, 9, 10, 11, 31, 12, 32, 13, 33, 14, 15,
      35, 16, 47],
    [0, 3, 4, 5, 25, 26, 9, 29, 30, 12, 35, 16, 36, 18, 43, 44], [1, 21, 2, 22, 3, 24, 5, 25, 26, 8,
      9, 29, 31, 12, 32, 33, 34, 15, 35, 16, 18, 19, 43, 44, 45, 47], [18, 45], [19],
    [0, 25, 8, 28, 9, 29, 10, 11, 14], [0, 21, 5, 7, 28, 29, 11, 12, 32, 13, 14, 34, 35, 16, 42, 43,
      44, 45, 46, 47], [1], [1, 21, 2, 22, 23, 4, 6, 26, 27, 8, 28, 9, 10, 30, 13, 33, 14, 15, 35,
        16, 36, 18, 42, 44, 46],
    [1, 21, 2, 22, 3, 4, 24, 5, 8, 28, 9, 29, 30, 11, 12, 32, 13, 33, 15, 36, 42, 43, 44, 45, 47],
      [4], [0, 1, 21, 3, 23, 4, 24, 7, 28, 10, 13, 34, 18, 41, 42, 45, 47], [6],
    [7], [1, 21, 2, 23, 4, 24, 5, 7, 8, 28, 9, 29, 31, 13, 33, 16, 36, 18, 41, 47], [41], [0, 22, 3,
      23, 5, 6, 7, 27, 28, 29, 30, 31, 13, 14, 34, 15, 35, 16, 18, 43, 45, 46, 47],
    [21, 3, 23, 4, 5, 26, 7, 27, 29, 10, 11, 12, 32, 14, 35, 16, 18, 42, 43, 44, 45, 46], [42],
      [43], [44],
    [1, 21, 2, 3, 24, 26, 8, 28, 9, 10, 11, 31, 12, 32, 13, 33, 14, 35, 16, 47], [16], [1, 21, 22,
      4, 5, 6, 7, 27, 29, 10, 30, 31, 14, 15, 35, 36], [45],
    [46], [47]]
private abbrev c_rank6Quad2_LIdxs : Fin 42 → List ℕ :=
  arrGetFin c_rank6Quad2_LIdxsRaw.toArray [] 42

private abbrev c_rank6Quad2_vc : VariableChange ℚ :=
  ⟨Units.mk0 (1/164139192651) (by norm_num), 0, 0, 0⟩

private lemma c_rank6Quad2_vc_smul :
    c_rank6Quad2_vc • inducedCurve rank6Quad2.1 rank6Quad2.2.1
      rank6Quad2.2.2.1 rank6Quad2.2.2.2 = diagQ c_rank6Quad2_A c_rank6Quad2_B := by
  ext <;> simp only [c_rank6Quad2_vc, rank6Quad2_def, diagQ_a₁, diagQ_a₂, diagQ_a₃,
    diagQ_a₄, diagQ_a₆, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, inducedCurve_a₁, inducedCurve_a₂,
    inducedCurve_a₃, inducedCurve_a₄, inducedCurve_a₆, Units.val_inv_eq_inv_val,
    Units.val_mk0] <;> norm_num

private lemma c_rank6Quad2_rA_sq : 265580726621 ^ 2 = c_rank6Quad2_A := by decide
private lemma c_rank6Quad2_rB_sq : 497851871121 ^ 2 = c_rank6Quad2_B := by decide
private lemma c_rank6Quad2_half_eq :
    (((265580726621 : ℤ) * 497851871121 * ((265580726621 : ℤ) + 497851871121)) ^ 2 * ((1 : ℕ) : ℤ)
      ^ 3 : ℤ) =
      ((265580726621 : ℤ) * 497851871121) * (((265580726621 : ℤ) * 497851871121) + ((265580726621
        ^ 2 : ℕ) : ℤ) * 1) *
        (((265580726621 : ℤ) * 497851871121) + ((497851871121 ^ 2 : ℕ) : ℤ) * 1) * ((1 : ℕ) : ℤ) ^
          2 := by
  decide

private lemma c_rank6Quad2_finrank_le :
    Module.finrank ℤ (diagQ c_rank6Quad2_A c_rank6Quad2_B).toAffine.Point ≤ 6 := by
  refine diag_finrank_le_of_upper_cert c_rank6Quad2_hA c_rank6Quad2_hAB c_rank6Quad2_ps
    c_rank6Quad2_hmono c_rank6Quad2_hpr c_rank6Quad2_hq21 c_rank6Quad2_spec
    [(7, 4), (113, 2), (131, 2), (281, 2), (1303, 2)] [(3, 4), (11, 2), (19, 2), (23, 4), (491,
      2), (1019, 2)] [(2, 3), (5, 3), (17, 1), (37, 1), (41, 1), (67, 1), (73, 1), (151, 1), (47623,
      1), (195497, 1)] (by decide)
    c_rank6Quad2_zeroRules (by decide) c_rank6Quad2_lbitRules (by decide)
    (none) c_rank6Quad2_expectedAll (by decide) (by decide) c_rank6Quad2_LIdxs (by decide) ?_
  have h2 := diag_two_nsmul_halfPtA (by decide : 0 < 265580726621)
    (by decide : 265580726621 < 497851871121) c_rank6Quad2_half_eq
  obtain ⟨R, h2R, _⟩ := diag_halfPtA_cast (by decide : 0 < 265580726621 ^ 2)
    (Nat.pow_lt_pow_left (by decide : 265580726621 < 497851871121) (by decide))
    c_rank6Quad2_hA c_rank6Quad2_hAB c_rank6Quad2_rA_sq c_rank6Quad2_rB_sq _ h2
  exact Or.inl ⟨R, h2R⟩

private abbrev c_rank6Quad2_ptRaw : List (ℤ × ℤ × ℕ × ℕ) :=
  [
    (2367740321541439213222161, 4590873219837833162833584635140092525, 4, 8),
      (2897226377123175591339452421028069989,
      195572051807545507936444451708588839294710830320470206130, 842739796860361,
      24464720290800139483141),
    (290014354570407655326352429097421, 48055415042882994810329516566863097772407353771450,
      18751741969, 2567807290008953), (160910067534141240260014075245099,
      11744862524058168657311286180110427812822946079500, 5584722361, 417351886759891),
    (20859260456223135503826931925801251, 3246642749584310349122792917756143649777110347998460,
      10293522849, 1044349947690993), (480606576411521382228036646239883810707920512071,
      33052037221158108801343206174548847689948142958851922376566773468584340672,
      356215944744944523789398641, 6723107148690532047808877277332118936311)]
private abbrev c_rank6Quad2_ptData : Fin 6 → ℤ × ℤ × ℕ × ℕ :=
  arrGetFin c_rank6Quad2_ptRaw.toArray (0, 0, 1, 1) 6

private abbrev c_rank6Quad2_TmatRaw : List (List Bool) :=
  [
    [true, false], [true, true], [false, true], [false, true],
    [true, false], [false, true], [true, true], [true, true]]
private abbrev c_rank6Quad2_Tmat : Fin 8 → Fin 2 → Bool :=
  arrGetFin2 (c_rank6Quad2_TmatRaw.map List.toArray).toArray false 8 2

private abbrev c_rank6Quad2_PmatRaw : List (List Bool) :=
  [
    [false, false, false, false, false, false], [true, false, false, false, true, false], [false,
      true, false, false, false, true],
    [false, false, true, false, false, true], [false, false, true, false, true, false], [false,
      false, false, true, true, false],
    [false, false, true, true, false, true], [false, false, false, false, false, false]]
private abbrev c_rank6Quad2_Pmat : Fin 8 → Fin 6 → Bool :=
  arrGetFin2 (c_rank6Quad2_PmatRaw.map List.toArray).toArray false 8 6

private abbrev c_rank6Quad2_LRaw : List (List Bool) :=
  [
    [false, true, false, true, false, true, true, false], [true, false, true, false, true, true,
      true, true], [true, false, false, true, true, true, true, true],
    [true, false, false, true, false, false, true, false], [false, false, false, true, false,
      true, true, true], [false, false, false, false, true, true, true, false]]
private abbrev c_rank6Quad2_L : Fin 6 → Fin 8 → Bool :=
  arrGetFin2 (c_rank6Quad2_LRaw.map List.toArray).toArray false 6 8

private lemma c_rank6Quad2_finrank_ge :
    6 ≤ Module.finrank ℤ (diagQ c_rank6Quad2_A c_rank6Quad2_B).toAffine.Point := by
  have htor :=
    torsion_equiv_of_variableChange_diagQ c_rank6Quad2_vc c_rank6Quad2_vc_smul rank6Quad2_torsion
  let hA0 : 0 < 265580726621 ^ 2 := pow_pos (by decide : 0 < 265580726621) 2
  let hAB0 : 265580726621 ^ 2 < 497851871121 ^ 2 :=
    Nat.pow_lt_pow_left (by decide : 265580726621 < 497851871121) (by decide)
  let R0 : (diagQ (265580726621 ^ 2) (497851871121 ^ 2)).toAffine.Point :=
    ptOfInts (265580726621 ^ 2) (497851871121 ^ 2) hA0 hAB0 ((265580726621 : ℤ) * 497851871121)
      ((265580726621 : ℤ) * 497851871121 * ((265580726621 : ℤ) + 497851871121)) 1 1
      (by decide) (by decide) c_rank6Quad2_half_eq
  have h2R0 : 2 • R0 = diagPtA (265580726621 ^ 2) (497851871121 ^ 2) hA0 hAB0 :=
    diag_two_nsmul_halfPtA (by decide : 0 < 265580726621)
      (by decide : 265580726621 < 497851871121) c_rank6Quad2_half_eq
  obtain ⟨R, h2R, hR_hom⟩ := diag_halfPtA_cast hA0 hAB0 c_rank6Quad2_hA c_rank6Quad2_hAB
    c_rank6Quad2_rA_sq c_rank6Quad2_rB_sq R0 h2R0
  have hT0 : ∀ m : Fin 8, diagHom c_rank6Quad2_A c_rank6Quad2_B c_rank6Quad2_hA c_rank6Quad2_hAB
      (fun j ↦ ((c_rank6Quad2_spec j).1, c_rank6Quad2_ps (c_rank6Quad2_spec j).2))
      (fun j ↦ c_rank6Quad2_hpr (c_rank6Quad2_spec j).2)
      (diagPtB c_rank6Quad2_A c_rank6Quad2_B c_rank6Quad2_hA c_rank6Quad2_hAB) m = b2z
        (c_rank6Quad2_Tmat m 0) := fun m ↦ by
    rw [diagHom_ptB c_rank6Quad2_hA c_rank6Quad2_hAB _ _ (by decide)]
    congr 1; revert m; decide
  have hT1 : ∀ m : Fin 8, diagHom c_rank6Quad2_A c_rank6Quad2_B c_rank6Quad2_hA c_rank6Quad2_hAB
      (fun j ↦ ((c_rank6Quad2_spec j).1, c_rank6Quad2_ps (c_rank6Quad2_spec j).2))
      (fun j ↦ c_rank6Quad2_hpr (c_rank6Quad2_spec j).2) R m = b2z (c_rank6Quad2_Tmat m 1) :=
        fun m ↦ by
    rw [hR_hom (fun j ↦ ((c_rank6Quad2_spec j).1, c_rank6Quad2_ps (c_rank6Quad2_spec j).2))
      (fun j ↦ c_rank6Quad2_hpr (c_rank6Quad2_spec j).2) m]
    rw [diagHom_ptOfInts hA0 hAB0 _ _ (by decide) (by decide) (by decide)
      (by decide) c_rank6Quad2_half_eq (by decide) m]
    congr 1; revert m; decide
  refine diag_finrank_ge_of_ptData c_rank6Quad2_hA c_rank6Quad2_hAB c_rank6Quad2_ps
    c_rank6Quad2_hpr c_rank6Quad2_spec
    (diagPtB c_rank6Quad2_A c_rank6Quad2_B c_rank6Quad2_hA c_rank6Quad2_hAB) R c_rank6Quad2_Tmat
    (fun φ h0 h1 ↦ diag_tor_vanish_z2z4 c_rank6Quad2_hA c_rank6Quad2_hAB htor
      (diagPtA_ne_zero _ _ c_rank6Quad2_hA c_rank6Quad2_hAB) (two_nsmul_diagPtA _ _
        c_rank6Quad2_hA c_rank6Quad2_hAB)
      (diagPtB_ne_zero _ _ c_rank6Quad2_hA c_rank6Quad2_hAB) (two_nsmul_diagPtB _ _
        c_rank6Quad2_hA c_rank6Quad2_hAB)
      (diagPtA_ne_diagPtB _ _ c_rank6Quad2_hA c_rank6Quad2_hAB).symm h2R φ h0 h1)
    hT0 hT1 c_rank6Quad2_ptData c_rank6Quad2_Pmat (by decide) c_rank6Quad2_L (by decide) (by decide)

/-- The elliptic curve induced by `rank6Quad2` (`(t, u) = (25/2, 31/8)`) has Mordell–Weil rank `6`
  (`arXiv:2105.07293v1`, Section 3). -/
theorem rank6Quad2_finrank :
    Module.finrank ℤ (inducedCurve rank6Quad2.1 rank6Quad2.2.1
      rank6Quad2.2.2.1 rank6Quad2.2.2.2).toAffine.Point = 6 :=
  finrank_eq_of_variableChange_diagQ c_rank6Quad2_vc c_rank6Quad2_vc_smul 6
    (le_antisymm c_rank6Quad2_finrank_le c_rank6Quad2_finrank_ge)


end rank6Quad2_Section

end Papers.arxiv_2105_07293

end
