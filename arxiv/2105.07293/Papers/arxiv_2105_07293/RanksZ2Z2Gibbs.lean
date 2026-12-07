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
# Exact Mordell–Weil Ranks for Section 2 Gibbs Curves 1 and 2 (ℤ/2ℤ × ℤ/2ℤ)

This module certifies the exact Mordell–Weil rank `Module.finrank ℤ E(ℚ) = 9` for the first two
Section 2 Gibbs induced elliptic curves (`gibbsQuad1` and `gibbsQuad2`) of `arXiv:2105.07293v1`
via kernel-decidable 2-descent upper and lower rank certificates.

## Source correspondence

* `arXiv:2105.07293v1`, Section 2 (exact rank 9 for `gibbsQuad1` and `gibbsQuad2`).

## Formalization notes

None.
-/

public section

open WeierstrassCurve Affine

namespace Papers.arxiv_2105_07293

section gibbsQuad1_Section

private abbrev c_gibbsQuad1_A : ℕ := 6930130428388464
private abbrev c_gibbsQuad1_B : ℕ := 8411899454905089
private lemma c_gibbsQuad1_hA : 0 < c_gibbsQuad1_A := by decide
private lemma c_gibbsQuad1_hAB : c_gibbsQuad1_A < c_gibbsQuad1_B := by decide

private abbrev c_gibbsQuad1_psList : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 29, 31, 41, 43,
  53, 59, 73, 109, 131, 137, 227, 233, 277, 1709]
private abbrev c_gibbsQuad1_ps : Fin 22 → ℕ :=
  arrGetFin c_gibbsQuad1_psList.toArray 2 22
private lemma c_gibbsQuad1_hmono : StrictMono c_gibbsQuad1_ps :=
  strictMono_arrGetFin_of_isStrictMono (l := c_gibbsQuad1_psList) (by decide)
private lemma c_gibbsQuad1_hpr : ∀ i : Fin 22, (c_gibbsQuad1_ps i).Prime :=
  all_nat_prop_arrGetFin_mem (P := Nat.Prime) (l := c_gibbsQuad1_psList) (by
    rintro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num) 2 (by norm_num) 22
private lemma c_gibbsQuad1_hq21 : ∀ i : Fin 22, c_gibbsQuad1_ps i < 2 ^ 21 :=
  all_nat_prop_arrGetFin (P := (· < 2 ^ 21)) (l := c_gibbsQuad1_psList)
    (by decide) 2 (by decide) 22

private abbrev c_gibbsQuad1_specRaw : List (Bool × ℕ) :=
  [
    (true, 7), (true, 8), (true, 9), (true, 13), (true, 14), (true, 15),
    (true, 16), (true, 17), (true, 18), (true, 20)]
private abbrev c_gibbsQuad1_spec : Fin 10 → Bool × Fin 22 := fun j ↦
  let e := arrGetFin c_gibbsQuad1_specRaw.toArray (false, 0) 10 j
  (e.1, ⟨e.2 % 22, Nat.mod_lt _ (by decide)⟩)

private abbrev c_gibbsQuad1_zeroRules : List (Fin 3 × Fin 22) :=
  [(2, 0), (0, 2), (0, 3), (1, 5), (1, 6), (0, 7), (2, 8), (1, 10), (1, 11), (1, 12), (2, 13), (2,
    14), (2, 15), (0, 16), (2, 17), (2, 18), (1, 19), (0, 20), (1, 21)]

private abbrev c_gibbsQuad1_lbitRules :
    List (Fin 6 × Fin 22 × ℕ × Bool × ℕ × ℕ × List ℕ) :=
  [ (4, 2, 2, false, 1, 1988715, [2, 1, 0, 2, 1, 1, 2, 2, 2, 1, 1, 1, 1, 2, 1, 2, 1, 2, 2, 1, 2,
    2]), (4, 3, 3, false, 2, 354022, [3, 3, 1, 0, 2, 2, 3, 1, 1, 3, 2, 1, 2, 3, 3, 2, 1, 2, 3, 3, 2,
    1]), (0, 5, 2, true, 3, 2549405, [2, 4, 6, 1, 3, 0, 2, 5, 4, 6, 2, 2, 1, 1, 4, 6, 1, 1, 5, 5, 2,
    5]), (0, 6, 3, true, 1, 1951518, [6, 3, 7, 2, 4, 8, 0, 6, 6, 5, 2, 3, 6, 5, 7, 2, 6, 1, 1, 6, 7,
    3]), (4, 7, 2, true, 4, 2406179, [2, 5, 9, 8, 7, 8, 6, 0, 1, 9, 5, 9, 7, 2, 4, 3, 6, 2, 6, 9, 7,
    6]), (2, 8, 2, true, 2, 2313939, [2, 8, 11, 6, 14, 10, 11, 3, 0, 2, 13, 12, 13, 1, 1, 14, 1, 10,
    13, 1, 4, 5]), (0, 10, 3, false, 6, 3052026, [17, 3, 13, 12, 19, 11, 16, 4, 13, 20, 0, 17, 6,
    10, 14, 9, 7, 1, 5, 17, 20, 17]), (0, 11, 2, true, 5, 4145551, [2, 7, 15, 10, 21, 20, 19, 9, 12,
    17, 16, 0, 15, 4, 19, 18, 2, 4, 14, 6, 9, 8]), (0, 12, 2, true, 7, 1754759, [2, 18, 13, 22, 8,
    15, 21, 12, 20, 3, 20, 19, 0, 18, 26, 18, 5, 3, 11, 25, 17, 15]), (2, 13, 2, true, 28, 903729,
    [2, 11, 8, 19, 9, 12, 28, 14, 18, 11, 10, 26, 17, 0, 21, 10, 12, 14, 10, 17, 10, 23]), (2, 14,
    5, false, 6, 3750780, [32, 21, 5, 20, 36, 24, 31, 26, 27, 3, 25, 19, 22, 21, 0, 6, 12, 8, 9, 17,
    12, 2]), (2, 15, 2, true, 26, 1062129, [2, 49, 21, 15, 26, 35, 19, 16, 47, 24, 54, 32, 18, 3,
    20, 0, 26, 30, 3, 48, 3, 40]), (4, 16, 2, false, 40, 2507713, [2, 38, 23, 20, 50, 12, 54, 13,
    53, 18, 33, 49, 61, 37, 43, 41, 0, 55, 42, 44, 43, 55]), (2, 17, 3, true, 51, 1908518, [31, 3,
    17, 12, 55, 54, 47, 29, 19, 40, 64, 35, 61, 14, 22, 66, 16, 0, 63, 39, 3, 32]), (2, 18, 2, true,
    14, 1705573, [2, 50, 64, 37, 40, 88, 48, 84, 16, 17, 38, 66, 31, 112, 46, 91, 49, 71, 0, 100,
    10, 44]), (0, 19, 3, false, 39, 3570774, [85, 3, 99, 70, 75, 53, 98, 46, 31, 65, 39, 96, 25,
    115, 59, 80, 36, 90, 94, 0, 83, 1]), (4, 20, 2, false, 95, 973397, [2, 130, 29, 50, 24, 104,
    119, 41, 80, 93, 128, 45, 99, 38, 54, 64, 84, 44, 46, 110, 0, 18]), (0, 21, 2, true, 272,
    609699, [2, 704, 508, 550, 518, 808, 117, 194, 616, 751, 215, 346, 83, 627, 779, 219, 595, 110,
    44, 654, 579, 0])]

private abbrev c_gibbsQuad1_expectedAll : List ℕ :=
  [
    4194305, 4, 8, 134217728, 268435456, 128, 1073742080, 4294967296,
    8589934592, 17179869184, 34359746560, 68719493120, 137438986240, 65536, 549755944960,
      1099511889920,
    2199023255552, 1048576, 8796093022208, 1988715, 354022, 10692979589152, 8185259753536,
      539277091,
    9705365917651, 12801124859904, 17387701143552, 7359992696832, 3790515071537, 15731915307900,
      4454893008113, 2507713,
    8004906721062, 7153693623909, 14976911671296, 973397, 2557265051648, 536870912, 1073741824,
      2147483648,
    34359738368, 68719476736, 137438953472, 274877906944, 549755813888, 1099511627776,
      4398046511104]

private abbrev c_gibbsQuad1_LIdxsRaw : List (List ℕ) :=
  [
    [1, 3, 4, 6, 24, 25, 26, 9, 27, 10, 28, 11, 12, 13, 31, 14, 32, 15, 16, 34, 17], [0, 19, 2, 20,
      21, 4, 5, 6, 25, 8, 10, 32, 15, 38, 41, 43, 46], [1], [2],
    [19, 2, 20, 3, 4, 23, 24, 7, 9, 11, 12, 14, 33, 16, 34, 40, 41, 42, 43, 45], [2, 20, 23, 6, 24,
      7, 25, 8, 9, 10, 28, 29, 12, 30, 13, 31, 32, 33, 16, 34, 39, 41, 42, 46], [19, 2, 20, 3, 6,
        24, 7, 25, 8, 26, 27, 12, 30, 13, 31, 32, 34, 17, 37, 39, 42, 43, 44, 46], [5],
    [6, 38], [1, 2, 3, 21, 4, 6, 24, 7, 8, 27, 10, 28, 29, 30, 14, 32, 15, 33, 16, 34, 38, 39, 40,
      41, 42, 45], [0, 23, 24, 7, 25, 26, 9, 11, 30, 13, 14, 15, 34, 17, 37, 39, 42, 44, 46], [19,
        21, 22, 23, 7, 25, 8, 9, 27, 10, 28, 29, 33, 34, 17, 38, 41, 42, 43, 44, 45, 46],
    [2, 20, 3, 21, 4, 23, 6, 24, 7, 8, 27, 10, 28, 29, 12, 30, 13, 31, 32, 33, 16, 34, 37, 38, 39,
      40, 41, 44], [10, 40], [11, 41], [12, 42],
    [13], [14, 44], [15, 45], [0, 1, 2, 3, 21, 4, 22, 5, 23, 6, 25, 8, 9, 10, 29, 30, 32, 15, 33,
      16, 34, 38, 39, 40, 41, 42, 43],
    [17], [19, 20, 3, 21, 5, 24, 9, 27, 29, 31, 14, 32, 15, 33, 34, 37, 40, 43, 46], [0, 1, 3, 4, 6,
      24, 25, 26, 9, 27, 10, 28, 11, 12, 13, 31, 14, 32, 15, 16, 34, 17], [19, 2, 20, 21, 4, 22, 5,
        7, 25, 8, 26, 27, 10, 13, 15, 33, 16, 34, 38, 40, 41, 46],
    [0, 1, 19, 4, 22, 5, 23, 7, 9, 10, 11, 29, 30, 13, 14, 34, 17, 41, 42], [0, 1, 19, 3, 4, 22, 5,
      23, 25, 8, 9, 10, 11, 29, 30, 13, 14, 16, 17, 37, 38, 40, 46], [21, 4, 5, 6, 24, 25, 8, 10,
        12, 30, 31, 32, 15, 33, 16, 34, 17, 38, 41, 42, 44, 45], [3],
    [4], [37], [38], [39],
    [7], [8], [9], [40],
    [41], [42], [43], [44],
    [45], [16], [46], [0, 1, 2, 20, 5, 23, 6, 24, 7, 8, 26, 27, 10, 11, 29, 12, 31, 14, 32]]
private abbrev c_gibbsQuad1_LIdxs : Fin 44 → List ℕ :=
  arrGetFin c_gibbsQuad1_LIdxsRaw.toArray [] 44

private abbrev c_gibbsQuad1_vc : VariableChange ℚ :=
  ⟨Units.mk0 (1/8372672) (by norm_num), 0, 0, 0⟩

private lemma c_gibbsQuad1_vc_smul :
    c_gibbsQuad1_vc • inducedCurve gibbsQuad1.1 gibbsQuad1.2.1
      gibbsQuad1.2.2.1 gibbsQuad1.2.2.2 = diagQ c_gibbsQuad1_A c_gibbsQuad1_B := by
  ext <;> simp only [c_gibbsQuad1_vc, gibbsQuad1_def, diagQ_a₁, diagQ_a₂, diagQ_a₃,
    diagQ_a₄, diagQ_a₆, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, inducedCurve_a₁, inducedCurve_a₂,
    inducedCurve_a₃, inducedCurve_a₄, inducedCurve_a₆, Units.val_inv_eq_inv_val,
    Units.val_mk0] <;> norm_num

private lemma c_gibbsQuad1_finrank_le :
    Module.finrank ℤ (diagQ c_gibbsQuad1_A c_gibbsQuad1_B).toAffine.Point ≤ 9 := by
  refine diag_finrank_le_of_upper_cert c_gibbsQuad1_hA c_gibbsQuad1_hAB c_gibbsQuad1_ps
    c_gibbsQuad1_hmono c_gibbsQuad1_hpr c_gibbsQuad1_hq21 c_gibbsQuad1_spec
    [(2, 4), (3, 1), (11, 1), (29, 1), (31, 1), (59, 1), (73, 1), (109, 1), (137, 1), (227, 1)]
      [(3, 1), (11, 1), (13, 1), (17, 1), (31, 1), (41, 1), (43, 1), (53, 1), (233, 1), (1709, 1)]
      [(3, 1), (5, 3), (7, 5), (11, 1), (19, 1), (31, 1), (131, 1), (277, 1)] (by decide)
    c_gibbsQuad1_zeroRules (by decide) c_gibbsQuad1_lbitRules (by decide)
    (none) c_gibbsQuad1_expectedAll (by decide) (by decide) c_gibbsQuad1_LIdxs (by decide) ?_
  refine Or.inr fun h0 ↦
    absurd (congrFun h0 ⟨2, by decide⟩) ?_
  rw [diagHom_ptA c_gibbsQuad1_hA c_gibbsQuad1_hAB _ _ (by decide)]
  decide

private abbrev c_gibbsQuad1_ptRaw : List (ℤ × ℤ × ℕ × ℕ) :=
  [
    (1390819200731725444, 2732836123264889457020102156, 121, 1331), (165451841044204,
      886023734199970274648740, 9, 27),
    (22240879786883714390276912579694844, 3742983410241663155224700298037754538342411284595100,
      372675729466362529, 227507996178315121486717583), (5238690374825483004,
      150465506552515714560071267196, 7921, 704969),
    (928034196816944181756, 30121817721905222114712245567100, 7921, 704969),
      (4438833250370882975964, 329475419151097285908622600488900, 66049, 16974593),
    (30243946433984766105541776, 264916222459676243535240005812554210624, 2341108225,
      113274521466625), (7689433784546966568481185249, 2458812262365782767687140716733216432515385,
      2661948876304, 4343097365236038592),
    (26040232330562099402740416, 190219797640209625316174777146257661920, 1466813401,
      56177486444899)]
private abbrev c_gibbsQuad1_ptData : Fin 9 → ℤ × ℤ × ℕ × ℕ :=
  arrGetFin c_gibbsQuad1_ptRaw.toArray (0, 0, 1, 1) 9

private abbrev c_gibbsQuad1_TmatRaw : List (List Bool) :=
  [
    [false, true], [false, true], [true, true], [true, false],
    [true, true], [true, true], [true, true], [false, true],
    [true, true], [true, true], [false, true]]
private abbrev c_gibbsQuad1_Tmat : Fin 11 → Fin 2 → Bool :=
  arrGetFin2 (c_gibbsQuad1_TmatRaw.map List.toArray).toArray false 11 2

private abbrev c_gibbsQuad1_PmatRaw : List (List Bool) :=
  [
    [false, false, false, false, false, false, false, false, false], [true, false, false, false,
      false, true, false, false, false], [false, true, false, false, false, false, false, false,
      false],
    [false, false, false, false, false, false, true, false, false], [false, false, false, false,
      false, true, true, false, true], [false, true, false, false, false, false, false, false,
      true],
    [false, false, false, false, false, false, false, true, false], [false, false, false, true,
      true, false, false, true, false], [false, false, true, false, false, false, false, false,
      false],
    [false, false, false, false, false, false, false, false, false], [false, false, false, true,
      false, false, false, false, false]]
private abbrev c_gibbsQuad1_Pmat : Fin 11 → Fin 9 → Bool :=
  arrGetFin2 (c_gibbsQuad1_PmatRaw.map List.toArray).toArray false 11 9

private abbrev c_gibbsQuad1_LRaw : List (List Bool) :=
  [
    [false, true, true, true, true, true, false, false, false, false, false], [false, false, true,
      false, false, false, false, false, false, true, false], [false, false, false, false, false,
      false, false, false, true, true, false],
    [true, false, false, false, false, false, false, false, false, false, true], [false, false,
      false, false, false, false, true, true, false, true, true], [true, false, true, true, true,
      true, false, false, false, false, false],
    [true, false, false, true, false, false, false, false, false, true, false], [false, false,
      false, false, false, false, true, false, false, true, false], [false, false, true, false,
      false, true, false, false, false, false, false]]
private abbrev c_gibbsQuad1_L : Fin 9 → Fin 11 → Bool :=
  arrGetFin2 (c_gibbsQuad1_LRaw.map List.toArray).toArray false 9 11

private lemma c_gibbsQuad1_finrank_ge :
    9 ≤ Module.finrank ℤ (diagQ c_gibbsQuad1_A c_gibbsQuad1_B).toAffine.Point := by
  have htor :=
    torsion_equiv_of_variableChange_diagQ c_gibbsQuad1_vc c_gibbsQuad1_vc_smul gibbsQuad1_torsion
  have hT0 : ∀ m : Fin 11, diagHom c_gibbsQuad1_A c_gibbsQuad1_B c_gibbsQuad1_hA c_gibbsQuad1_hAB
      (fun j ↦ ((c_gibbsQuad1_spec j).1, c_gibbsQuad1_ps (c_gibbsQuad1_spec j).2))
      (fun j ↦ c_gibbsQuad1_hpr (c_gibbsQuad1_spec j).2)
      (diagPtA c_gibbsQuad1_A c_gibbsQuad1_B c_gibbsQuad1_hA c_gibbsQuad1_hAB) m = b2z
        (c_gibbsQuad1_Tmat m 0) := fun m ↦ by
    rw [diagHom_ptA c_gibbsQuad1_hA c_gibbsQuad1_hAB _ _ (by decide)]
    congr 1; revert m; decide
  have hT1 : ∀ m : Fin 11, diagHom c_gibbsQuad1_A c_gibbsQuad1_B c_gibbsQuad1_hA c_gibbsQuad1_hAB
      (fun j ↦ ((c_gibbsQuad1_spec j).1, c_gibbsQuad1_ps (c_gibbsQuad1_spec j).2))
      (fun j ↦ c_gibbsQuad1_hpr (c_gibbsQuad1_spec j).2)
      (diagPtB c_gibbsQuad1_A c_gibbsQuad1_B c_gibbsQuad1_hA c_gibbsQuad1_hAB) m = b2z
        (c_gibbsQuad1_Tmat m 1) := fun m ↦ by
    rw [diagHom_ptB c_gibbsQuad1_hA c_gibbsQuad1_hAB _ _ (by decide)]
    congr 1; revert m; decide
  refine diag_finrank_ge_of_ptData c_gibbsQuad1_hA c_gibbsQuad1_hAB c_gibbsQuad1_ps
    c_gibbsQuad1_hpr c_gibbsQuad1_spec
    (diagPtA c_gibbsQuad1_A c_gibbsQuad1_B c_gibbsQuad1_hA c_gibbsQuad1_hAB)
    (diagPtB c_gibbsQuad1_A c_gibbsQuad1_B c_gibbsQuad1_hA c_gibbsQuad1_hAB) c_gibbsQuad1_Tmat
    (diag_tor_vanish_z2z2 c_gibbsQuad1_hA c_gibbsQuad1_hAB htor) hT0 hT1
    c_gibbsQuad1_ptData c_gibbsQuad1_Pmat (by decide) c_gibbsQuad1_L (by decide) (by decide)

/-- The elliptic curve induced by `gibbsQuad1` has Mordell–Weil rank `9` (`arXiv:2105.07293v1`,
  Section 2). -/
theorem gibbsQuad1_finrank :
    Module.finrank ℤ (inducedCurve gibbsQuad1.1 gibbsQuad1.2.1
      gibbsQuad1.2.2.1 gibbsQuad1.2.2.2).toAffine.Point = 9 :=
  finrank_eq_of_variableChange_diagQ c_gibbsQuad1_vc c_gibbsQuad1_vc_smul 9
    (le_antisymm c_gibbsQuad1_finrank_le c_gibbsQuad1_finrank_ge)


end gibbsQuad1_Section

section gibbsQuad2_Section

private abbrev c_gibbsQuad2_A : ℕ := 134479591333068800
private abbrev c_gibbsQuad2_B : ℕ := 2426714036281586441
private lemma c_gibbsQuad2_hA : 0 < c_gibbsQuad2_A := by decide
private lemma c_gibbsQuad2_hAB : c_gibbsQuad2_A < c_gibbsQuad2_B := by decide

private abbrev c_gibbsQuad2_psList : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
  47, 53, 61, 67, 71, 101, 107, 193, 281, 337, 349, 359, 521, 1523]
private abbrev c_gibbsQuad2_ps : Fin 26 → ℕ :=
  arrGetFin c_gibbsQuad2_psList.toArray 2 26
private lemma c_gibbsQuad2_hmono : StrictMono c_gibbsQuad2_ps :=
  strictMono_arrGetFin_of_isStrictMono (l := c_gibbsQuad2_psList) (by decide)
private lemma c_gibbsQuad2_hpr : ∀ i : Fin 26, (c_gibbsQuad2_ps i).Prime :=
  all_nat_prop_arrGetFin_mem (P := Nat.Prime) (l := c_gibbsQuad2_psList) (by
    rintro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num) 2 (by norm_num) 26
private lemma c_gibbsQuad2_hq21 : ∀ i : Fin 26, c_gibbsQuad2_ps i < 2 ^ 21 :=
  all_nat_prop_arrGetFin (P := (· < 2 ^ 21)) (l := c_gibbsQuad2_psList)
    (by decide) 2 (by decide) 26

private abbrev c_gibbsQuad2_specRaw : List (Bool × ℕ) :=
  [
    (true, 7), (true, 10), (true, 11), (true, 12), (true, 13), (true, 18),
    (true, 19), (true, 20), (true, 21), (true, 23)]
private abbrev c_gibbsQuad2_spec : Fin 10 → Bool × Fin 26 := fun j ↦
  let e := arrGetFin c_gibbsQuad2_specRaw.toArray (false, 0) 10 j
  (e.1, ⟨e.2 % 26, Nat.mod_lt _ (by decide)⟩)

private abbrev c_gibbsQuad2_zeroRules : List (Fin 3 × Fin 26) :=
  [(2, 0), (0, 1), (2, 2), (2, 3), (0, 4), (0, 6), (0, 7), (1, 8), (2, 9), (2, 10), (2, 11), (0,
    12), (0, 13), (1, 14), (1, 15), (1, 16), (1, 17), (0, 18), (2, 19), (2, 20), (0, 21), (1, 22),
    (0, 23), (1, 24), (1, 25)]

private abbrev c_gibbsQuad2_lbitRules :
    List (Fin 6 × Fin 26 × ℕ × Bool × ℕ × ℕ × List ℕ) :=
  [ (5, 1, 2, false, 1, 60240725, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1]), (3, 2, 2, false, 1, 36485483, [2, 1, 0, 2, 1, 1, 2, 2, 1, 2, 1, 2, 2, 1, 1, 2,
    1, 1, 2, 1, 1, 2, 2, 2, 1, 1]), (2, 3, 3, true, 1, 21124326, [3, 3, 1, 0, 2, 2, 3, 1, 3, 1, 3,
    3, 1, 2, 1, 2, 1, 3, 3, 2, 1, 1, 2, 3, 3, 2]), (4, 4, 2, true, 1, 16663273, [2, 5, 4, 5, 0, 2,
    1, 4, 1, 5, 3, 2, 5, 3, 1, 1, 4, 2, 4, 1, 1, 5, 4, 5, 2, 4]), (4, 6, 3, true, 2, 53301022, [6,
    3, 7, 2, 4, 8, 0, 6, 1, 6, 5, 3, 8, 6, 8, 4, 3, 4, 7, 1, 3, 5, 3, 6, 4, 8]), (5, 7, 2, false, 8,
    54373923, [2, 5, 9, 8, 7, 8, 6, 0, 2, 1, 9, 6, 3, 7, 2, 1, 3, 5, 9, 5, 7, 3, 8, 6, 4, 5]), (0,
    8, 5, true, 8, 62187740, [5, 7, 5, 9, 3, 6, 4, 7, 0, 11, 10, 1, 1, 9, 11, 6, 5, 3, 11, 3, 5, 11,
    2, 1, 11, 5]), (2, 9, 2, true, 12, 44719315, [2, 8, 11, 6, 14, 10, 11, 3, 9, 0, 2, 4, 6, 13, 8,
    3, 10, 12, 7, 3, 7, 6, 1, 14, 12, 1]), (2, 10, 3, true, 12, 2124658, [8, 3, 6, 10, 8, 15, 12, 9,
    10, 5, 0, 7, 4, 2, 11, 6, 3, 15, 13, 10, 8, 9, 15, 7, 5, 2]), (2, 11, 2, false, 9, 35145701, [2,
    15, 11, 9, 14, 10, 16, 1, 3, 13, 5, 0, 11, 4, 14, 17, 16, 8, 12, 4, 9, 2, 4, 10, 15, 7]), (4,
    12, 5, false, 20, 48007092, [7, 12, 5, 17, 14, 21, 8, 1, 16, 2, 22, 15, 0, 10, 22, 10, 20, 17,
    21, 5, 18, 14, 10, 3, 2, 1]), (4, 13, 2, true, 12, 49005959, [2, 18, 13, 22, 8, 15, 21, 12, 24,
    20, 3, 14, 10, 0, 4, 9, 6, 19, 1, 11, 4, 12, 3, 20, 16, 5]), (0, 14, 2, true, 5, 66826073, [2,
    8, 26, 21, 12, 14, 20, 18, 30, 27, 1, 14, 13, 17, 0, 16, 9, 18, 30, 9, 14, 8, 24, 13, 26, 22]),
    (0, 15, 2, true, 21, 20079679, [2, 26, 12, 9, 25, 19, 33, 32, 31, 30, 14, 29, 28, 21, 16, 0, 2,
    1, 24, 27, 19, 2, 9, 15, 29, 7]), (0, 16, 7, true, 7, 7927160, [12, 28, 17, 7, 19, 34, 30, 27,
    27, 10, 2, 26, 20, 4, 1, 16, 0, 32, 6, 12, 11, 4, 10, 2, 33, 23]), (0, 17, 2, true, 28,
    39903771, [2, 39, 45, 32, 27, 35, 44, 25, 15, 19, 43, 21, 42, 45, 18, 29, 24, 0, 39, 30, 33, 13,
    30, 37, 4, 4]), (4, 18, 2, true, 45, 30508109, [2, 18, 44, 11, 15, 21, 26, 33, 39, 52, 13, 12,
    49, 38, 32, 53, 28, 23, 0, 34, 53, 4, 22, 41, 20, 5]), (2, 19, 5, true, 38, 22117108, [52, 14,
    5, 59, 21, 79, 49, 45, 71, 96, 80, 68, 87, 74, 43, 35, 82, 78, 53, 0, 61, 12, 89, 72, 17, 65]),
    (2, 20, 3, false, 57, 17684914, [132, 3, 75, 102, 95, 38, 110, 30, 120, 121, 84, 119, 66, 89,
    78, 117, 139, 35, 130, 110, 0, 48, 61, 42, 57, 31]), (4, 21, 5, false, 96, 25421780, [26, 45, 5,
    119, 27, 32, 146, 134, 106, 34, 87, 126, 76, 165, 110, 141, 78, 98, 118, 91, 142, 0, 90, 28,
    120, 79]), (0, 22, 2, false, 118, 59732025, [2, 165, 62, 70, 46, 153, 53, 42, 164, 99, 27, 65,
    73, 111, 123, 86, 96, 30, 149, 65, 107, 141, 0, 124, 56, 91]), (4, 23, 7, true, 31, 39970472,
    [19, 163, 148, 7, 27, 74, 138, 58, 89, 145, 24, 162, 117, 33, 83, 175, 79, 137, 106, 158, 121,
    88, 17, 0, 171, 59]), (0, 24, 3, true, 93, 8176074, [249, 3, 199, 208, 191, 137, 234, 65, 177,
    219, 97, 40, 33, 121, 35, 42, 160, 100, 67, 174, 63, 129, 199, 96, 0, 251]), (0, 25, 2, false,
    108, 4714109, [2, 199, 489, 646, 660, 276, 478, 338, 588, 179, 424, 538, 256, 214, 305, 575,
    166, 228, 295, 606, 157, 271, 266, 320, 615, 0])]

private abbrev c_gibbsQuad2_expectedAll : List ℕ :=
  [
    67108865, 2, 268435460, 536870920, 16, 64, 128, 17179869184,
    34359738880, 68719477760, 137438955520, 4096, 8192, 1099511627776, 2199023255552, 4398046511104,
    8796093022208, 262144, 35184372613120, 70368745226240, 2097152, 281474976710656, 8388608,
      1125899906842624,
    2251799813685248, 60240725, 2448499353106795, 1417629541749998, 1090405097, 4348268318,
      54373923, 4173348586127616,
    3001062473227987, 142583386894194, 2358588103739365, 48007092, 549804819847, 4484621844627456,
      1347524447207424, 531982702411776,
    2677896741257216, 17592216552525, 1484254015486708, 1186814506162610, 25421780,
      4008548342169600, 562949993391784, 548687054897152,
    316358499762176, 8589934592, 68719476736, 137438953472, 274877906944, 549755813888,
      17592186044416, 35184372088832,
    70368744177664, 140737488355328, 562949953421312]

private abbrev c_gibbsQuad2_LIdxsRaw : List (List ℕ) :=
  [
    [25, 2, 26, 30, 7, 31, 8, 32, 33, 10, 12, 13, 37, 14, 38, 16, 17, 41, 42, 22, 49, 50, 51, 52,
      54, 55, 58], [1], [0, 1, 2, 5, 29, 6, 31, 9, 10, 34, 35, 12, 36, 37, 14, 15, 39, 16, 40, 17,
        41, 42, 43, 22, 51, 52, 54, 56], [1, 25, 26, 3, 27, 28, 29, 30, 32, 9, 33, 11, 36, 14, 15,
          17, 18, 42, 20, 44, 22, 49, 50, 54, 55, 56, 57, 58],
    [4], [0, 1, 2, 27, 28, 5, 29, 30, 8, 9, 33, 10, 34, 11, 36, 13, 14, 38, 40, 17, 41, 18, 20, 22,
      52, 54, 57], [5], [6],
    [2, 3, 4, 5, 6, 30, 7, 31, 32, 9, 33, 35, 36, 13, 37, 38, 39, 16, 40, 41, 18, 42, 44, 22, 49,
      50, 51, 52, 56, 57, 58], [25, 3, 27, 28, 7, 31, 8, 32, 9, 33, 34, 11, 12, 36, 37, 38, 15, 41,
        44, 53, 55, 57, 58], [9, 50], [10, 51],
    [11], [12], [0, 3, 6, 8, 9, 33, 10, 34, 36, 37, 38, 15, 39, 41, 44, 22, 49, 50, 51, 52, 53, 54,
      55, 58], [25, 2, 26, 27, 28, 29, 30, 7, 31, 9, 10, 11, 12, 13, 37, 14, 38, 15, 39, 16, 40, 17,
        19, 50, 52, 55, 56],
    [1, 3, 4, 5, 6, 31, 8, 32, 10, 34, 11, 35, 36, 13, 14, 38, 40, 41, 42, 43, 44, 22, 49, 50, 51,
      52, 53, 54, 55], [1, 26, 3, 29, 31, 8, 32, 9, 11, 36, 13, 37, 14, 38, 39, 16, 17, 41, 18, 19,
        43, 44, 49, 50, 51, 56, 58], [17], [18, 55],
    [19, 56], [20], [0, 25, 26, 3, 5, 6, 30, 7, 32, 9, 33, 11, 35, 12, 36, 13, 37, 14, 38, 15, 39,
      16, 40, 17, 18, 42, 43, 20, 49, 50, 52, 57], [22],
    [1, 2, 3, 4, 29, 6, 7, 9, 33, 35, 39, 17, 42, 43, 22, 51, 52, 53, 54], [0, 25, 3, 27, 28, 29,
      32, 9, 10, 34, 36, 37, 38, 40, 17, 42, 52, 53, 55], [0, 25, 2, 26, 30, 7, 31, 8, 32, 33, 10,
        12, 13, 37, 14, 38, 16, 17, 41, 42, 22, 49, 50, 51, 52, 54, 55, 58], [0, 1, 25, 27, 28, 29,
          30, 7, 31, 9, 33, 10, 36, 16, 40, 41, 20, 44, 22, 51, 52, 56, 57, 58],
    [0, 1, 5, 29, 6, 31, 9, 10, 34, 35, 12, 36, 37, 14, 15, 39, 16, 40, 17, 41, 42, 43, 22, 51, 52,
      54, 56], [1, 25, 26, 27, 28, 29, 30, 32, 9, 33, 11, 36, 14, 15, 17, 18, 42, 20, 44, 22, 49,
        50, 54, 55, 56, 57, 58], [0, 1, 3, 27, 5, 29, 6, 7, 31, 8, 32, 10, 34, 11, 35, 12, 37, 14,
          39, 16, 41, 18, 42, 22, 49, 50, 51, 55, 56, 58], [0, 1, 2, 26, 28, 5, 30, 7, 31, 8, 32, 9,
            11, 36, 13, 14, 15, 39, 16, 40, 43, 20, 22, 49, 50, 53, 54, 57],
    [0, 1, 25, 2, 26, 3, 27, 28, 5, 29, 6, 7, 8, 32, 33, 10, 34, 11, 36, 37, 14, 38, 17, 41, 18, 43,
      44, 50, 53, 54, 56, 57], [49], [7], [25, 3, 27, 28, 7, 31, 32, 9, 33, 34, 11, 12, 36, 37, 38,
        15, 41, 44, 53, 55, 57, 58],
    [50], [51], [52], [53],
    [13], [14], [15], [16],
    [54], [55], [56], [57],
    [0, 1, 26, 3, 27, 4, 28, 29, 6, 31, 32, 10, 34, 11, 12, 13, 39, 41, 18, 42, 43, 44], [58], [0,
      1, 2, 3, 5, 29, 30, 7, 8, 9, 33, 10, 38, 16, 19, 20], [1, 2, 27, 4, 5, 29, 30, 8, 34, 11, 35,
        14, 38, 39, 17, 19, 44]]
private abbrev c_gibbsQuad2_LIdxs : Fin 52 → List ℕ :=
  arrGetFin c_gibbsQuad2_LIdxsRaw.toArray [] 52

private abbrev c_gibbsQuad2_vc : VariableChange ℚ :=
  ⟨Units.mk0 (1/185520) (by norm_num), 0, 0, 0⟩

private lemma c_gibbsQuad2_vc_smul :
    c_gibbsQuad2_vc • inducedCurve gibbsQuad2.1 gibbsQuad2.2.1
      gibbsQuad2.2.2.1 gibbsQuad2.2.2.2 = diagQ c_gibbsQuad2_A c_gibbsQuad2_B := by
  ext <;> simp only [c_gibbsQuad2_vc, gibbsQuad2_def, diagQ_a₁, diagQ_a₂, diagQ_a₃,
    diagQ_a₄, diagQ_a₆, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, inducedCurve_a₁, inducedCurve_a₂,
    inducedCurve_a₃, inducedCurve_a₄, inducedCurve_a₆, Units.val_inv_eq_inv_val,
    Units.val_mk0] <;> norm_num

private lemma c_gibbsQuad2_finrank_le :
    Module.finrank ℤ (diagQ c_gibbsQuad2_A c_gibbsQuad2_B).toAffine.Point ≤ 9 := by
  refine diag_finrank_le_of_upper_cert c_gibbsQuad2_hA c_gibbsQuad2_hAB c_gibbsQuad2_ps
    c_gibbsQuad2_hmono c_gibbsQuad2_hpr c_gibbsQuad2_hq21 c_gibbsQuad2_spec
    [(2, 15), (5, 2), (7, 1), (13, 1), (29, 1), (31, 1), (37, 1), (193, 1), (281, 1)] [(13, 1),
      (23, 1), (61, 1), (67, 1), (71, 1), (101, 1), (349, 1), (521, 1), (1523, 1)] [(3, 4), (11, 1),
      (13, 1), (17, 1), (19, 2), (47, 1), (53, 1), (107, 1), (337, 1), (359, 1)] (by decide)
    c_gibbsQuad2_zeroRules (by decide) c_gibbsQuad2_lbitRules (by decide)
    (none) c_gibbsQuad2_expectedAll (by decide) (by decide) c_gibbsQuad2_LIdxs (by decide) ?_
  refine Or.inr fun h0 ↦
    absurd (congrFun h0 ⟨2, by decide⟩) ?_
  rw [diagHom_ptA c_gibbsQuad2_hA c_gibbsQuad2_hAB _ _ (by decide)]
  decide

private abbrev c_gibbsQuad2_ptRaw : List (ℤ × ℤ × ℕ × ℕ) :=
  [
    (22617710368249128768, 527420718359272626626524182336, 121, 1331), (829742447049448571641600,
      19746229666775245722890390563094725612800, 37943533681, 7391058869255671),
    (360060339901050880, 704432249208393581460049920, 1, 1), (5336079435321145000,
      15053448918500088525022671000, 1, 1),
    (134979258494861149358080, 217510608311228711046574505196472320, 609961, 476379541),
      (168592008528152039635, 4320428864432389378073329410870, 169, 2197),
    (728456108993614903548169213600, 64229333124358601440030842031535950749339784800,
      128899214717641, 1463441637491756258939), (296355612031298200576,
      9029717042275352211807863297024, 225, 3375),
    (32850500139589600, 116275208903936687352976800, 1, 1)]
private abbrev c_gibbsQuad2_ptData : Fin 9 → ℤ × ℤ × ℕ × ℕ :=
  arrGetFin c_gibbsQuad2_ptRaw.toArray (0, 0, 1, 1) 9

private abbrev c_gibbsQuad2_TmatRaw : List (List Bool) :=
  [
    [false, true], [false, false], [true, true], [true, true],
    [false, true], [false, true], [false, true], [true, true],
    [true, true], [false, true], [false, true]]
private abbrev c_gibbsQuad2_Tmat : Fin 11 → Fin 2 → Bool :=
  arrGetFin2 (c_gibbsQuad2_TmatRaw.map List.toArray).toArray false 11 2

private abbrev c_gibbsQuad2_PmatRaw : List (List Bool) :=
  [
    [false, false, false, false, false, false, false, false, false], [true, true, true, false,
      false, false, false, false, true], [true, false, false, false, false, false, false, false,
      false],
    [false, false, true, false, false, false, false, true, false], [false, false, false, false,
      false, false, false, true, false], [false, false, false, false, true, false, true, false,
      false],
    [false, false, false, false, true, false, false, false, false], [false, false, false, false,
      false, false, true, false, false], [false, false, false, false, false, true, false, false,
      false],
    [false, false, false, false, false, false, false, false, true], [false, true, false, true,
      false, false, false, false, false]]
private abbrev c_gibbsQuad2_Pmat : Fin 11 → Fin 9 → Bool :=
  arrGetFin2 (c_gibbsQuad2_PmatRaw.map List.toArray).toArray false 11 9

private abbrev c_gibbsQuad2_LRaw : List (List Bool) :=
  [
    [false, false, true, false, false, true, true, true, false, false, false], [false, true, true,
      true, true, false, false, false, false, true, false], [true, false, false, true, true, true,
      true, true, false, false, false],
    [true, true, true, true, true, false, false, false, false, true, true], [true, false, false,
      false, false, false, true, false, false, false, false], [false, false, false, false, false,
      true, true, true, true, false, false],
    [false, false, false, false, false, true, true, false, false, false, false], [true, false,
      false, false, true, false, false, false, false, false, false], [true, false, false, false,
      false, false, false, false, false, true, false]]
private abbrev c_gibbsQuad2_L : Fin 9 → Fin 11 → Bool :=
  arrGetFin2 (c_gibbsQuad2_LRaw.map List.toArray).toArray false 9 11

private lemma c_gibbsQuad2_finrank_ge :
    9 ≤ Module.finrank ℤ (diagQ c_gibbsQuad2_A c_gibbsQuad2_B).toAffine.Point := by
  have htor :=
    torsion_equiv_of_variableChange_diagQ c_gibbsQuad2_vc c_gibbsQuad2_vc_smul gibbsQuad2_torsion
  have hT0 : ∀ m : Fin 11, diagHom c_gibbsQuad2_A c_gibbsQuad2_B c_gibbsQuad2_hA c_gibbsQuad2_hAB
      (fun j ↦ ((c_gibbsQuad2_spec j).1, c_gibbsQuad2_ps (c_gibbsQuad2_spec j).2))
      (fun j ↦ c_gibbsQuad2_hpr (c_gibbsQuad2_spec j).2)
      (diagPtA c_gibbsQuad2_A c_gibbsQuad2_B c_gibbsQuad2_hA c_gibbsQuad2_hAB) m = b2z
        (c_gibbsQuad2_Tmat m 0) := fun m ↦ by
    rw [diagHom_ptA c_gibbsQuad2_hA c_gibbsQuad2_hAB _ _ (by decide)]
    congr 1; revert m; decide
  have hT1 : ∀ m : Fin 11, diagHom c_gibbsQuad2_A c_gibbsQuad2_B c_gibbsQuad2_hA c_gibbsQuad2_hAB
      (fun j ↦ ((c_gibbsQuad2_spec j).1, c_gibbsQuad2_ps (c_gibbsQuad2_spec j).2))
      (fun j ↦ c_gibbsQuad2_hpr (c_gibbsQuad2_spec j).2)
      (diagPtB c_gibbsQuad2_A c_gibbsQuad2_B c_gibbsQuad2_hA c_gibbsQuad2_hAB) m = b2z
        (c_gibbsQuad2_Tmat m 1) := fun m ↦ by
    rw [diagHom_ptB c_gibbsQuad2_hA c_gibbsQuad2_hAB _ _ (by decide)]
    congr 1; revert m; decide
  refine diag_finrank_ge_of_ptData c_gibbsQuad2_hA c_gibbsQuad2_hAB c_gibbsQuad2_ps
    c_gibbsQuad2_hpr c_gibbsQuad2_spec
    (diagPtA c_gibbsQuad2_A c_gibbsQuad2_B c_gibbsQuad2_hA c_gibbsQuad2_hAB)
    (diagPtB c_gibbsQuad2_A c_gibbsQuad2_B c_gibbsQuad2_hA c_gibbsQuad2_hAB) c_gibbsQuad2_Tmat
    (diag_tor_vanish_z2z2 c_gibbsQuad2_hA c_gibbsQuad2_hAB htor) hT0 hT1
    c_gibbsQuad2_ptData c_gibbsQuad2_Pmat (by decide) c_gibbsQuad2_L (by decide) (by decide)

/-- The elliptic curve induced by `gibbsQuad2` has Mordell–Weil rank `9` (`arXiv:2105.07293v1`,
  Section 2). -/
theorem gibbsQuad2_finrank :
    Module.finrank ℤ (inducedCurve gibbsQuad2.1 gibbsQuad2.2.1
      gibbsQuad2.2.2.1 gibbsQuad2.2.2.2).toAffine.Point = 9 :=
  finrank_eq_of_variableChange_diagQ c_gibbsQuad2_vc c_gibbsQuad2_vc_smul 9
    (le_antisymm c_gibbsQuad2_finrank_le c_gibbsQuad2_finrank_ge)


end gibbsQuad2_Section

end Papers.arxiv_2105_07293

end
