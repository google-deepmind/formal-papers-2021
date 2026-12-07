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

public import Papers.arxiv_2105_07293.TorsionZ2Z2
public import Papers.arxiv_2105_07293.TwoDescentUpper

import Mathlib.Tactic.NormNum.Prime

/-!
# Exact Mordell–Weil Rank for Section 2 Gibbs Curve 3 (ℤ/2ℤ × ℤ/2ℤ)

This module certifies the exact Mordell–Weil rank `Module.finrank ℤ E(ℚ) = 9` for the third
Section 2 Gibbs induced elliptic curve (`gibbsQuad3`) of `arXiv:2105.07293v1` via kernel-decidable
2-descent upper and lower rank certificates.

## Source correspondence

* `arXiv:2105.07293v1`, Section 2 (exact rank 9 for `gibbsQuad3`).

## Formalization notes

None.
-/

public section

open WeierstrassCurve Affine

namespace Papers.arxiv_2105_07293

section gibbsQuad3_Section

private abbrev c_gibbsQuad3_A : ℕ := 5563897345159696375
private abbrev c_gibbsQuad3_B : ℕ := 10834151543519293431
private lemma c_gibbsQuad3_hA : 0 < c_gibbsQuad3_A := by decide
private lemma c_gibbsQuad3_hAB : c_gibbsQuad3_A < c_gibbsQuad3_B := by decide

private abbrev c_gibbsQuad3_psList : List ℕ := [2, 3, 5, 7, 13, 17, 19, 23, 31, 37, 41, 43,
  47, 59, 61, 67, 73, 79, 107, 109, 149, 181, 193, 223, 241, 983]
private abbrev c_gibbsQuad3_ps : Fin 26 → ℕ :=
  arrGetFin c_gibbsQuad3_psList.toArray 2 26
private lemma c_gibbsQuad3_hmono : StrictMono c_gibbsQuad3_ps :=
  strictMono_arrGetFin_of_isStrictMono (l := c_gibbsQuad3_psList) (by decide)
private lemma c_gibbsQuad3_hpr : ∀ i : Fin 26, (c_gibbsQuad3_ps i).Prime :=
  all_nat_prop_arrGetFin_mem (P := Nat.Prime) (l := c_gibbsQuad3_psList) (by
    rintro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num) 2 (by norm_num) 26
private lemma c_gibbsQuad3_hq21 : ∀ i : Fin 26, c_gibbsQuad3_ps i < 2 ^ 21 :=
  all_nat_prop_arrGetFin (P := (· < 2 ^ 21)) (l := c_gibbsQuad3_psList)
    (by decide) 2 (by decide) 26

private abbrev c_gibbsQuad3_specRaw : List (Bool × ℕ) :=
  [
    (true, 8), (true, 11), (true, 14), (true, 15), (true, 18), (true, 19),
    (true, 20), (true, 21), (true, 24), (true, 25)]
private abbrev c_gibbsQuad3_spec : Fin 10 → Bool × Fin 26 := fun j ↦
  let e := arrGetFin c_gibbsQuad3_specRaw.toArray (false, 0) 10 j
  (e.1, ⟨e.2 % 26, Nat.mod_lt _ (by decide)⟩)

private abbrev c_gibbsQuad3_zeroRules : List (Fin 3 × Fin 26) :=
  [(0, 0), (1, 1), (2, 2), (2, 3), (1, 4), (1, 5), (2, 6), (0, 8), (0, 9), (1, 10), (0, 11), (1,
    12), (1, 13), (2, 14), (0, 15), (1, 16), (0, 17), (2, 18), (0, 19), (2, 20), (2, 21), (1, 22),
    (1, 23), (2, 24), (0, 25)]

private abbrev c_gibbsQuad3_lbitRules :
    List (Fin 6 × Fin 26 × ℕ × Bool × ℕ × ℕ × List ℕ) :=
  [ (0, 1, 2, false, 1, 34878629, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1]), (2, 2, 2, false, 1, 46504635, [2, 1, 0, 2, 1, 2, 2, 1, 1, 2, 1, 1, 2, 2, 1, 2,
    1, 2, 2, 2, 2, 1, 1, 1, 1, 1]), (3, 3, 3, false, 1, 60913014, [3, 3, 1, 0, 2, 3, 1, 3, 3, 3, 2,
    1, 1, 3, 1, 2, 3, 3, 3, 2, 3, 2, 2, 2, 3, 3]), (1, 4, 2, false, 1, 64599885, [2, 4, 6, 1, 0, 2,
    5, 6, 6, 3, 2, 2, 4, 1, 3, 2, 4, 1, 4, 6, 5, 5, 3, 2, 1, 4]), (1, 5, 3, false, 2, 57624462, [6,
    3, 7, 2, 8, 0, 6, 1, 5, 3, 2, 3, 8, 5, 8, 4, 7, 4, 7, 2, 8, 4, 1, 6, 3, 5]), (2, 6, 2, true, 6,
    65971987, [2, 5, 9, 8, 8, 6, 0, 2, 9, 6, 5, 9, 3, 2, 2, 1, 4, 5, 9, 3, 4, 1, 5, 3, 8, 3]), (4,
    8, 3, true, 14, 61033138, [8, 3, 6, 10, 15, 12, 9, 10, 0, 7, 14, 6, 4, 11, 11, 6, 8, 12, 13, 4,
    5, 4, 10, 7, 14, 2]), (4, 9, 2, true, 5, 21654005, [2, 15, 11, 9, 10, 16, 1, 3, 5, 0, 2, 7, 11,
    9, 14, 17, 6, 11, 12, 12, 1, 12, 4, 1, 1, 13]), (0, 10, 3, true, 2, 8032378, [17, 3, 13, 12, 11,
    16, 4, 8, 20, 18, 0, 17, 10, 10, 15, 18, 14, 14, 5, 9, 18, 16, 13, 10, 6, 9]), (4, 11, 2, false,
    6, 59851343, [2, 7, 15, 10, 20, 19, 9, 18, 17, 17, 16, 0, 2, 4, 6, 14, 19, 6, 8, 18, 13, 3, 8,
    4, 3, 17]), (0, 12, 5, true, 13, 49122772, [7, 12, 5, 17, 21, 8, 1, 16, 22, 15, 8, 11, 0, 23,
    22, 10, 6, 19, 21, 13, 14, 23, 5, 9, 10, 11]), (0, 13, 2, true, 25, 35249041, [2, 11, 8, 19, 12,
    28, 14, 20, 11, 29, 10, 26, 25, 0, 2, 4, 21, 16, 15, 10, 11, 2, 4, 20, 8, 14]), (2, 14, 2,
    false, 21, 48409513, [2, 8, 26, 21, 14, 20, 18, 30, 1, 14, 23, 5, 13, 22, 0, 16, 16, 6, 30, 29,
    24, 22, 9, 18, 27, 21]), (4, 15, 2, true, 18, 34229535, [2, 26, 12, 9, 19, 33, 32, 31, 14, 29,
    22, 32, 28, 27, 16, 0, 26, 15, 24, 33, 22, 28, 27, 25, 24, 31]), (0, 16, 5, true, 5, 54802748,
    [32, 21, 5, 20, 24, 31, 26, 13, 3, 16, 25, 19, 4, 21, 34, 33, 0, 15, 30, 6, 21, 20, 4, 2, 16,
    30]), (4, 17, 3, false, 23, 39616042, [9, 3, 20, 10, 31, 29, 16, 24, 30, 36, 26, 34, 33, 16, 5,
    15, 28, 0, 20, 13, 17, 24, 37, 12, 2, 37]), (2, 18, 2, false, 47, 36284717, [2, 18, 44, 11, 21,
    26, 33, 39, 13, 12, 24, 34, 49, 15, 32, 53, 50, 20, 0, 2, 16, 24, 34, 3, 53, 19]), (4, 19, 2,
    false, 52, 53917425, [2, 49, 21, 15, 35, 19, 16, 41, 24, 40, 54, 32, 51, 3, 37, 5, 20, 7, 43, 0,
    25, 12, 53, 21, 41, 2]), (2, 20, 2, false, 13, 65678483, [2, 30, 68, 56, 18, 49, 67, 33, 39, 22,
    23, 58, 14, 72, 43, 31, 64, 3, 16, 48, 0, 8, 45, 44, 66, 25]), (2, 21, 2, true, 35, 35411433,
    [2, 33, 27, 75, 70, 45, 20, 74, 65, 47, 25, 62, 53, 56, 22, 51, 39, 21, 24, 47, 29, 0, 66, 59,
    28, 86]), (0, 22, 5, false, 40, 9655924, [52, 14, 5, 59, 79, 49, 45, 71, 80, 68, 28, 64, 87, 32,
    43, 35, 65, 3, 53, 63, 72, 48, 0, 27, 56, 37]), (0, 23, 3, true, 25, 39248022, [15, 3, 98, 26,
    40, 54, 58, 31, 37, 86, 34, 97, 50, 20, 39, 76, 96, 56, 105, 46, 1, 36, 53, 0, 45, 75]), (2, 24,
    7, false, 84, 35195896, [22, 56, 103, 7, 36, 100, 55, 99, 82, 66, 102, 32, 23, 78, 28, 84, 92,
    101, 59, 47, 101, 120, 117, 114, 0, 55]), (4, 25, 5, false, 149, 20529204, [450, 104, 5, 410,
    268, 109, 464, 423, 77, 63, 32, 224, 363, 45, 362, 183, 167, 196, 239, 290, 453, 394, 461, 317,
    383, 0])]

private abbrev c_gibbsQuad3_expectedAll : List ℕ :=
  [
    1, 134217728, 268435460, 536870920, 1073741824, 2147483648, 4294967360, 256,
    512, 68719476736, 2048, 274877906944, 549755813888, 1099511644160, 32768, 4398046511104,
    131072, 17592186306560, 524288, 70368745226240, 140737490452480, 281474976710656,
      562949953421312, 1125899923619840,
    33554432, 2340665170067456, 3120873272089275, 4087803233269110, 4335224896880640,
      3867112183431168, 4427305169364819, 17240902322,
    34381392373, 539043762799616, 59851343, 3296573425455104, 2365523098607616, 3248707472632745,
      2199057485087, 3677750162423808,
    39616042, 2435026174716205, 53917425, 4407608449051795, 2376421078750697, 647998090510336,
      2633890179055616, 2361956633218040,
    20529204, 17179869184, 137438953472, 1099511627776, 2199023255552, 17592186044416,
      35184372088832, 70368744177664,
    140737488355328, 1125899906842624, 2251799813685248]

private abbrev c_gibbsQuad3_LIdxsRaw : List (List ℕ) :=
  [
    [0], [1, 26, 3, 27, 28, 29, 30, 31, 32, 9, 11, 13, 37, 14, 38, 15, 16, 40, 41, 42, 43, 20, 49,
      51, 53, 54, 55, 56, 57], [27, 28, 8, 9, 33, 35, 37, 15, 39, 40, 18, 42, 20, 21, 49, 50, 51,
        54, 56, 57, 58], [0, 25, 2, 26, 3, 27, 4, 29, 30, 7, 31, 32, 9, 33, 34, 15, 18, 19, 43, 21,
          52, 55, 56],
    [25, 28, 5, 29, 30, 31, 8, 9, 36, 38, 16, 40, 17, 41, 18, 44, 21, 49, 51, 52, 53, 56, 57, 58],
      [0, 1, 28, 5, 32, 9, 33, 34, 11, 12, 36, 13, 37, 38, 15, 16, 41, 18, 19, 21, 50, 56, 57], [0,
        25, 2, 26, 3, 4, 5, 29, 6, 9, 33, 34, 11, 35, 12, 36, 13, 37, 40, 17, 18, 19, 43, 20, 44,
          49, 50, 52, 55], [1, 25, 28, 5, 29, 6, 7, 31, 9, 10, 36, 37, 15, 39, 16, 40, 18, 42, 20,
            50, 52, 53, 54, 55, 56, 57],
    [7], [8], [1, 25, 2, 27, 4, 30, 31, 9, 11, 35, 36, 14, 15, 16, 17, 43, 21, 49, 50, 52, 57],
      [10],
    [1, 3, 4, 5, 30, 8, 32, 9, 36, 37, 14, 39, 16, 40, 41, 19, 20, 21, 49, 51, 54, 58], [0, 1, 25,
      2, 26, 3, 27, 28, 5, 29, 7, 31, 8, 33, 34, 35, 12, 37, 14, 39, 16, 40, 41, 18, 43, 20, 53, 55,
        57], [13, 51], [14],
    [0, 25, 26, 28, 5, 29, 30, 7, 31, 8, 32, 34, 11, 35, 12, 37, 40, 42, 19, 43, 20, 21, 51, 52, 53,
      54, 55], [16], [17, 53], [18],
    [19, 55], [20, 56], [0, 1, 2, 26, 4, 8, 33, 11, 36, 13, 38, 39, 16, 40, 42, 19, 43, 20, 44, 49,
      51, 53, 56, 58], [2, 27, 4, 28, 6, 31, 8, 32, 10, 34, 12, 36, 13, 37, 14, 38, 40, 17, 41, 42,
        43, 20, 44, 21, 49, 52, 54, 55, 56, 57, 58],
    [1, 2, 3, 4, 28, 5, 29, 30, 9, 33, 11, 35, 12, 37, 38, 15, 16, 18, 19, 20, 44, 57], [25, 28, 5,
      29, 9, 10, 34, 38, 39, 40, 19, 43, 44], [25, 27, 5, 29, 30, 7, 36, 13, 37, 40, 41, 18, 42, 19,
        43, 20, 44, 49, 51, 56, 58], [1],
    [2, 27, 28, 8, 9, 33, 35, 37, 15, 39, 40, 18, 42, 20, 21, 49, 50, 51, 54, 56, 57, 58], [0, 25,
      2, 26, 27, 4, 29, 30, 7, 31, 32, 9, 33, 34, 15, 18, 19, 43, 21, 52, 55, 56], [4], [5],
    [0, 25, 2, 26, 3, 4, 5, 29, 9, 33, 34, 11, 35, 12, 36, 13, 37, 40, 17, 18, 19, 43, 20, 44, 49,
      50, 52, 55], [2, 28, 29, 30, 7, 8, 33, 11, 35, 12, 36, 13, 15, 39, 41, 19, 43, 44, 21, 50, 53,
        54, 55, 57, 58], [49], [0, 1, 26, 3, 4, 29, 7, 31, 34, 36, 14, 16, 41, 42, 43, 21, 52, 55,
          56, 58],
    [9], [50], [11], [12],
    [51], [52], [15], [25, 2, 3, 7, 32, 9, 33, 11, 12, 13, 37, 14, 16, 40, 43, 20, 44, 21, 54, 55,
      57],
    [53], [54], [55], [56],
    [21], [0, 1, 25, 2, 26, 27, 4, 7, 8, 32, 33, 34, 36, 37, 14, 15, 39, 16, 40, 17, 42, 19, 20],
      [57], [58]]
private abbrev c_gibbsQuad3_LIdxs : Fin 52 → List ℕ :=
  arrGetFin c_gibbsQuad3_LIdxsRaw.toArray [] 52

private abbrev c_gibbsQuad3_vc : VariableChange ℚ :=
  ⟨Units.mk0 (1/372619740) (by norm_num), 0, 0, 0⟩

private lemma c_gibbsQuad3_vc_smul :
    c_gibbsQuad3_vc • inducedCurve gibbsQuad3.1 gibbsQuad3.2.1
      gibbsQuad3.2.2.1 gibbsQuad3.2.2.2 = diagQ c_gibbsQuad3_A c_gibbsQuad3_B := by
  ext <;> simp only [c_gibbsQuad3_vc, gibbsQuad3_def, diagQ_a₁, diagQ_a₂, diagQ_a₃,
    diagQ_a₄, diagQ_a₆, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, inducedCurve_a₁, inducedCurve_a₂,
    inducedCurve_a₃, inducedCurve_a₄, inducedCurve_a₆, Units.val_inv_eq_inv_val,
    Units.val_mk0] <;> norm_num

private lemma c_gibbsQuad3_finrank_le :
    Module.finrank ℤ (diagQ c_gibbsQuad3_A c_gibbsQuad3_B).toAffine.Point ≤ 9 := by
  refine diag_finrank_le_of_upper_cert c_gibbsQuad3_hA c_gibbsQuad3_hAB c_gibbsQuad3_ps
    c_gibbsQuad3_hmono c_gibbsQuad3_hpr c_gibbsQuad3_hq21 c_gibbsQuad3_spec
    [(5, 3), (7, 4), (19, 1), (23, 1), (61, 1), (107, 1), (149, 1), (181, 1), (241, 1)] [(3, 3),
      (13, 2), (17, 2), (23, 1), (41, 1), (47, 1), (59, 1), (73, 1), (193, 1), (223, 1)] [(2, 13),
      (23, 1), (31, 1), (37, 1), (43, 1), (67, 1), (79, 1), (109, 1), (983, 1)] (by decide)
    c_gibbsQuad3_zeroRules (by decide) c_gibbsQuad3_lbitRules (by decide)
    (none) c_gibbsQuad3_expectedAll (by decide) (by decide) c_gibbsQuad3_LIdxs (by decide) ?_
  refine Or.inr fun h0 ↦
    absurd (congrFun h0 ⟨3, by decide⟩) ?_
  rw [diagHom_ptA c_gibbsQuad3_hA c_gibbsQuad3_hAB _ _ (by decide)]
  decide

private abbrev c_gibbsQuad3_ptRaw : List (ℤ × ℤ × ℕ × ℕ) :=
  [
    (789795749428500992368425, 1090083470727206053024600057824039600, 54289, 12649337),
      (41292284804596837877385, 12324186122395355181846987142884960, 2401, 117649),
    (25811051554241507225, 172267332636968742093080151600, 1, 1), (1187300825182996983225,
      54573306965654613410691918259200, 49, 343),
    (573057244319732115423580737, 419159179865354142893208608048012651169288, 2177435569,
      101605675956247), (31089522176118408231131869058465625,
      26772004285784477451793852141501265925113946896205000, 15374820286629049,
      1906404577521898581613907),
    (9687288748551692257091385, 38321275531156131207464050433542421760, 323761, 184220009),
      (5886266023268932617225, 452235130598595134386457572838400, 1, 1),
    (10701476878668480100, 265290234400392892447414341950, 9, 27)]
private abbrev c_gibbsQuad3_ptData : Fin 9 → ℤ × ℤ × ℕ × ℕ :=
  arrGetFin c_gibbsQuad3_ptRaw.toArray (0, 0, 1, 1) 9

private abbrev c_gibbsQuad3_TmatRaw : List (List Bool) :=
  [
    [false, true], [false, true], [false, true], [true, true],
    [false, true], [true, true], [false, true], [true, true],
    [true, true], [true, true], [false, true]]
private abbrev c_gibbsQuad3_Tmat : Fin 11 → Fin 2 → Bool :=
  arrGetFin2 (c_gibbsQuad3_TmatRaw.map List.toArray).toArray false 11 2

private abbrev c_gibbsQuad3_PmatRaw : List (List Bool) :=
  [
    [false, false, false, false, false, false, false, false, false], [true, false, true, false,
      false, true, false, false, true], [false, false, false, false, false, false, true, false,
      false],
    [false, true, true, false, false, false, false, false, false], [false, false, false, true,
      false, true, true, false, false], [false, false, false, false, false, false, false, false,
      false],
    [false, false, false, false, true, false, false, true, false], [false, false, false, true,
      false, false, false, false, false], [false, false, false, false, false, false, false, false,
      true],
    [false, false, false, false, false, false, false, true, false], [true, false, false, false,
      true, false, false, false, false]]
private abbrev c_gibbsQuad3_Pmat : Fin 11 → Fin 9 → Bool :=
  arrGetFin2 (c_gibbsQuad3_PmatRaw.map List.toArray).toArray false 11 9

private abbrev c_gibbsQuad3_LRaw : List (List Bool) :=
  [
    [false, false, false, false, false, true, true, false, false, true, true], [true, true, true,
      true, true, false, true, true, true, true, true], [true, true, true, false, true, true, true,
      true, true, true, true],
    [false, false, false, false, false, true, false, true, false, false, false], [true, false,
      false, false, false, true, true, false, false, true, false], [false, false, true, false, true,
      true, false, true, false, false, false],
    [true, false, true, false, false, false, false, false, false, false, false], [false, false,
      false, false, false, true, false, false, false, true, false], [false, false, false, false,
      false, true, false, false, true, false, false]]
private abbrev c_gibbsQuad3_L : Fin 9 → Fin 11 → Bool :=
  arrGetFin2 (c_gibbsQuad3_LRaw.map List.toArray).toArray false 9 11

private lemma c_gibbsQuad3_finrank_ge :
    9 ≤ Module.finrank ℤ (diagQ c_gibbsQuad3_A c_gibbsQuad3_B).toAffine.Point := by
  have htor :=
    torsion_equiv_of_variableChange_diagQ c_gibbsQuad3_vc c_gibbsQuad3_vc_smul gibbsQuad3_torsion
  have hT0 : ∀ m : Fin 11, diagHom c_gibbsQuad3_A c_gibbsQuad3_B c_gibbsQuad3_hA c_gibbsQuad3_hAB
      (fun j ↦ ((c_gibbsQuad3_spec j).1, c_gibbsQuad3_ps (c_gibbsQuad3_spec j).2))
      (fun j ↦ c_gibbsQuad3_hpr (c_gibbsQuad3_spec j).2)
      (diagPtA c_gibbsQuad3_A c_gibbsQuad3_B c_gibbsQuad3_hA c_gibbsQuad3_hAB) m = b2z
        (c_gibbsQuad3_Tmat m 0) := fun m ↦ by
    rw [diagHom_ptA c_gibbsQuad3_hA c_gibbsQuad3_hAB _ _ (by decide)]
    congr 1; revert m; decide
  have hT1 : ∀ m : Fin 11, diagHom c_gibbsQuad3_A c_gibbsQuad3_B c_gibbsQuad3_hA c_gibbsQuad3_hAB
      (fun j ↦ ((c_gibbsQuad3_spec j).1, c_gibbsQuad3_ps (c_gibbsQuad3_spec j).2))
      (fun j ↦ c_gibbsQuad3_hpr (c_gibbsQuad3_spec j).2)
      (diagPtB c_gibbsQuad3_A c_gibbsQuad3_B c_gibbsQuad3_hA c_gibbsQuad3_hAB) m = b2z
        (c_gibbsQuad3_Tmat m 1) := fun m ↦ by
    rw [diagHom_ptB c_gibbsQuad3_hA c_gibbsQuad3_hAB _ _ (by decide)]
    congr 1; revert m; decide
  refine diag_finrank_ge_of_ptData c_gibbsQuad3_hA c_gibbsQuad3_hAB c_gibbsQuad3_ps
    c_gibbsQuad3_hpr c_gibbsQuad3_spec
    (diagPtA c_gibbsQuad3_A c_gibbsQuad3_B c_gibbsQuad3_hA c_gibbsQuad3_hAB)
    (diagPtB c_gibbsQuad3_A c_gibbsQuad3_B c_gibbsQuad3_hA c_gibbsQuad3_hAB) c_gibbsQuad3_Tmat
    (diag_tor_vanish_z2z2 c_gibbsQuad3_hA c_gibbsQuad3_hAB htor) hT0 hT1
    c_gibbsQuad3_ptData c_gibbsQuad3_Pmat (by decide) c_gibbsQuad3_L (by decide) (by decide)

/-- The elliptic curve induced by `gibbsQuad3` has Mordell–Weil rank `9` (`arXiv:2105.07293v1`,
  Section 2). -/
theorem gibbsQuad3_finrank :
    Module.finrank ℤ (inducedCurve gibbsQuad3.1 gibbsQuad3.2.1
      gibbsQuad3.2.2.1 gibbsQuad3.2.2.2).toAffine.Point = 9 :=
  finrank_eq_of_variableChange_diagQ c_gibbsQuad3_vc c_gibbsQuad3_vc_smul 9
    (le_antisymm c_gibbsQuad3_finrank_le c_gibbsQuad3_finrank_ge)


end gibbsQuad3_Section

end Papers.arxiv_2105_07293

end
