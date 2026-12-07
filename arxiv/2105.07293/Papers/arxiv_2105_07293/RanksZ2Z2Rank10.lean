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
# Exact Mordell–Weil Ranks for Section 2 Rank-10 Curves (ℤ/2ℤ × ℤ/2ℤ)

This module certifies the exact Mordell–Weil rank `Module.finrank ℤ E(ℚ) = 10` for both
Section 2 rank-10 induced elliptic curves (`rank10Quad1` and `rank10Quad2`) of `arXiv:2105.07293v1`
via kernel-decidable 2-descent upper and lower rank certificates.

## Source correspondence

* `arXiv:2105.07293v1`, Section 2 (exact rank 10 for `rank10Quad1` and `rank10Quad2`).

## Formalization notes

None.
-/

public section

open WeierstrassCurve Affine

namespace Papers.arxiv_2105_07293

section rank10Quad1_Section

private abbrev c_rank10Quad1_A : ℕ := 1368089817426514
private abbrev c_rank10Quad1_B : ℕ := 60671296466906884
private lemma c_rank10Quad1_hA : 0 < c_rank10Quad1_A := by decide
private lemma c_rank10Quad1_hAB : c_rank10Quad1_A < c_rank10Quad1_B := by decide

private abbrev c_rank10Quad1_psList : List ℕ := [2, 3, 5, 7, 11, 13, 19, 23, 31, 41, 43,
  53, 83, 157, 277, 347, 421, 971, 1307, 1627, 21383, 24317, 28591]
private abbrev c_rank10Quad1_ps : Fin 23 → ℕ :=
  arrGetFin c_rank10Quad1_psList.toArray 2 23
private lemma c_rank10Quad1_hmono : StrictMono c_rank10Quad1_ps :=
  strictMono_arrGetFin_of_isStrictMono (l := c_rank10Quad1_psList) (by decide)
private lemma c_rank10Quad1_hpr : ∀ i : Fin 23, (c_rank10Quad1_ps i).Prime :=
  all_nat_prop_arrGetFin_mem (P := Nat.Prime) (l := c_rank10Quad1_psList) (by
    rintro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num) 2 (by norm_num) 23
private lemma c_rank10Quad1_hq21 : ∀ i : Fin 23, c_rank10Quad1_ps i < 2 ^ 21 :=
  all_nat_prop_arrGetFin (P := (· < 2 ^ 21)) (l := c_rank10Quad1_psList)
    (by decide) 2 (by decide) 23

private abbrev c_rank10Quad1_specRaw : List (Bool × ℕ) :=
  [
    (true, 5), (true, 6), (true, 9), (true, 12), (true, 13), (true, 14),
    (true, 15), (true, 16), (true, 17), (true, 18), (true, 20)]
private abbrev c_rank10Quad1_spec : Fin 11 → Bool × Fin 23 := fun j ↦
  let e := arrGetFin c_rank10Quad1_specRaw.toArray (false, 0) 11 j
  (e.1, ⟨e.2 % 23, Nat.mod_lt _ (by decide)⟩)

private abbrev c_rank10Quad1_zeroRules : List (Fin 3 × Fin 23) :=
  [(0, 1), (0, 2), (2, 3), (1, 4), (2, 5), (0, 6), (1, 7), (0, 8), (0, 9), (0, 10), (1, 11), (0,
    12), (0, 13), (2, 14), (0, 15), (0, 16), (2, 17), (2, 18), (1, 19), (2, 20), (1, 21), (1, 22)]

private abbrev c_rank10Quad1_lbitRules :
    List (Fin 6 × Fin 23 × ℕ × Bool × ℕ × ℕ × List ℕ) :=
  [ (4, 1, 2, true, 1, 3578517, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1]), (4, 2, 2, false, 1, 3996843, [2, 1, 0, 2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 2, 2,
    1, 2, 1]), (2, 3, 3, true, 3, 8270694, [3, 3, 1, 0, 2, 2, 1, 3, 3, 2, 1, 2, 2, 3, 2, 2, 1, 1, 1,
    3, 1, 2, 3]), (0, 4, 2, true, 1, 7919209, [2, 5, 4, 5, 0, 2, 4, 1, 3, 4, 3, 3, 1, 5, 2, 1, 5, 5,
    3, 3, 3, 5, 2]), (2, 5, 2, true, 6, 4002653, [2, 4, 6, 1, 3, 0, 5, 6, 6, 2, 2, 1, 6, 1, 2, 3, 6,
    3, 1, 2, 3, 1, 2]), (4, 6, 2, false, 7, 6228771, [2, 5, 9, 8, 7, 8, 0, 2, 9, 5, 9, 7, 8, 9, 7,
    9, 5, 2, 7, 9, 4, 4, 7]), (0, 7, 5, true, 7, 998492, [5, 7, 5, 9, 3, 6, 7, 0, 10, 8, 10, 9, 1,
    7, 1, 5, 9, 5, 7, 4, 4, 11, 5]), (4, 8, 3, false, 14, 3726514, [8, 3, 6, 10, 8, 15, 9, 10, 0,
    14, 6, 2, 1, 8, 5, 7, 7, 14, 6, 13, 14, 15, 3]), (4, 9, 3, false, 17, 6006906, [17, 3, 13, 12,
    19, 11, 4, 8, 20, 0, 17, 6, 1, 15, 20, 4, 19, 17, 6, 17, 5, 2, 1]), (4, 10, 2, true, 15,
    7462991, [2, 7, 15, 10, 21, 20, 9, 18, 17, 16, 0, 15, 13, 20, 9, 7, 5, 5, 19, 6, 14, 1, 11]),
    (0, 11, 2, true, 20, 357319, [2, 18, 13, 22, 8, 15, 12, 24, 3, 20, 19, 0, 22, 7, 17, 20, 10, 21,
    21, 14, 17, 19, 17]), (4, 12, 2, false, 27, 6270053, [2, 13, 33, 16, 29, 21, 11, 40, 23, 37, 13,
    40, 0, 27, 32, 14, 26, 38, 37, 10, 41, 9, 24]), (4, 13, 2, true, 12, 2301581, [2, 72, 18, 64,
    47, 22, 31, 49, 38, 32, 20, 48, 3, 0, 77, 70, 34, 23, 69, 34, 38, 11, 71]), (2, 14, 2, false,
    34, 6163733, [2, 130, 29, 50, 24, 104, 41, 85, 93, 128, 45, 99, 103, 59, 0, 65, 12, 130, 11, 22,
    51, 64, 61]), (4, 15, 2, true, 12, 1835725, [2, 95, 125, 19, 59, 56, 142, 156, 137, 155, 148,
    20, 109, 114, 113, 0, 132, 113, 78, 82, 99, 62, 22]), (4, 16, 2, false, 186, 5914337, [2, 74,
    200, 133, 46, 187, 173, 163, 118, 107, 120, 37, 88, 34, 73, 79, 0, 39, 92, 64, 137, 84, 79]),
    (2, 17, 2, true, 301, 2746129, [2, 54, 347, 229, 202, 187, 425, 444, 307, 259, 433, 32, 45, 246,
    191, 102, 184, 0, 57, 65, 257, 457, 323]), (2, 18, 2, false, 543, 4869429, [2, 311, 453, 510,
    481, 81, 343, 120, 37, 220, 181, 524, 211, 261, 544, 649, 378, 57, 0, 297, 137, 549, 498]), (0,
    19, 2, true, 804, 83495, [2, 556, 389, 601, 347, 451, 70, 151, 221, 746, 526, 81, 340, 572, 400,
    715, 64, 65, 456, 0, 370, 630, 111]), (2, 20, 5, true, 3732, 5194404, [9078, 10449, 5, 8826,
    9098, 9758, 2164, 8969, 4601, 4559, 9994, 10212, 207, 1779, 3309, 2385, 2032, 6831, 805, 5478,
    0, 4817, 4999]), (0, 21, 2, false, 11407, 140607, [2, 4111, 6909, 4946, 382, 4819, 156, 8032,
    9261, 3192, 2172, 6220, 12080, 7410, 11924, 1954, 7387, 8831, 4490, 3406, 7942, 0, 1489]), (0,
    22, 3, false, 10713, 770946, [10823, 3, 3386, 3127, 1254, 4950, 14149, 2172, 12914, 12112, 7732,
    9232, 11239, 12776, 1837, 8325, 3305, 6363, 10042, 4735, 824, 2171, 0])]

private abbrev c_rank10Quad1_expectedAll : List ℕ :=
  [
    2, 4, 67108872, 134217728, 268435488, 64, 1073741824, 256,
    512, 1024, 17179869184, 4096, 8192, 137438969856, 32768, 65536,
    1099511758848, 2199023517696, 4398046511104, 8796094070784, 17592186044416, 35184372088832,
      20355733, 3996843,
    69379618124654, 66431139971088, 33576690979709, 6228771, 8375957979264, 3726514, 6006906,
      8597397583,
    2997409024000, 6270053, 68721778317, 51705146117397, 274879742669, 5914337, 23036202575633,
      40847735934261,
    700407349248, 43573825192612, 1179497005056, 6467163783168, 268435456, 536870912, 4294967296,
      34359738368,
    68719476736, 137438953472, 274877906944, 549755813888, 1099511627776, 2199023255552,
      8796093022208]

private abbrev c_rank10Quad1_LIdxsRaw : List (List ℕ) :=
  [
    [0, 1, 23, 3, 4, 26, 28, 9, 10, 11, 34, 13, 35, 36, 15, 38, 39, 18, 48, 49, 51, 52, 53], [0],
      [1], [0, 1, 23, 3, 26, 5, 28, 29, 8, 30, 10, 35, 15, 37, 16, 38, 17, 39, 18, 44, 50, 51],
    [0, 1, 4, 5, 29, 8, 11, 33, 34, 13, 36, 37, 16, 44, 48, 49, 50, 52], [4, 44], [5], [1, 23, 5,
      27, 7, 29, 30, 11, 33, 15, 37, 17, 53],
    [7], [8], [9], [0, 1, 2, 24, 25, 4, 6, 7, 29, 31, 32, 11, 34, 13, 35, 39, 45, 46, 47, 48, 50,
      51, 52, 53, 54],
    [11], [0, 1, 23, 29, 30, 9, 33], [13, 49], [23, 5, 27, 7, 29, 8, 30],
    [15], [16, 52], [17, 53], [23, 5, 27, 7, 9, 33, 34, 35, 15, 16, 39, 44, 48, 49, 52, 53, 54],
    [4, 13, 35, 17, 39, 54], [0, 1, 23, 2, 24, 25, 27, 6, 29, 31, 32, 33, 34, 35, 36, 39, 44, 45,
      46, 47, 48, 49, 51, 52, 53, 54], [0, 2, 24, 3, 25, 26, 5, 6, 28, 7, 29, 8, 31, 10, 32, 33, 34,
        13, 36, 15, 38, 18, 45, 46, 47, 48, 50, 54], [0, 2, 24, 4, 26, 27, 6, 29, 30, 9, 31, 10, 32,
          11, 33, 13, 36, 15, 16, 17, 39, 18, 44, 45, 46, 47, 49, 50, 52],
    [22, 3, 26, 5, 27, 28, 7, 29, 8, 9, 10, 11, 33, 36, 38, 17, 18, 49, 51, 52, 53, 54], [0, 1, 23,
      2, 3, 27, 28, 7, 29, 30, 31, 10, 34, 35, 36, 37, 39, 18, 44, 45, 47, 49, 50, 51, 52, 54], [0,
        1, 23, 2, 3, 26, 5, 28, 29, 8, 30, 10, 35, 15, 37, 16, 38, 17, 39, 18, 44, 50, 51], [3],
    [44], [45], [6], [0, 22, 23, 2, 25, 5, 27, 6, 7, 8, 31, 10, 32, 11, 36, 15, 37, 16, 38, 39, 18,
      46, 50, 53, 54],
    [46], [1, 23, 3, 26, 28, 29, 8, 30, 31, 10, 11, 33, 34, 36, 37, 16, 38, 18, 48, 49, 51, 54],
      [10], [47],
    [48], [49], [50], [51],
    [52], [53], [18], [54],
    [22, 1, 23, 2, 3, 4, 26, 27, 6, 8, 9, 32, 11, 34, 35, 15, 37, 17, 39, 18], [0, 22, 23, 2, 24, 3,
      25, 4, 30, 10, 33, 34, 36, 15, 17, 39, 18]]
private abbrev c_rank10Quad1_LIdxs : Fin 46 → List ℕ :=
  arrGetFin c_rank10Quad1_LIdxsRaw.toArray [] 46

private abbrev c_rank10Quad1_vc : VariableChange ℚ :=
  ⟨Units.mk0 (1/100916134) (by norm_num), 684044908713257/5092033050752978, 0, 0⟩

private lemma c_rank10Quad1_vc_smul :
    c_rank10Quad1_vc • inducedCurve rank10Quad1.1 rank10Quad1.2.1
      rank10Quad1.2.2.1 rank10Quad1.2.2.2 = diagQ c_rank10Quad1_A c_rank10Quad1_B := by
  ext <;> simp only [c_rank10Quad1_vc, rank10Quad1_def, diagQ_a₁, diagQ_a₂, diagQ_a₃,
    diagQ_a₄, diagQ_a₆, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, inducedCurve_a₁, inducedCurve_a₂,
    inducedCurve_a₃, inducedCurve_a₄, inducedCurve_a₆, Units.val_inv_eq_inv_val,
    Units.val_mk0] <;> norm_num

private lemma c_rank10Quad1_finrank_le :
    Module.finrank ℤ (diagQ c_rank10Quad1_A c_rank10Quad1_B).toAffine.Point ≤ 10 := by
  refine diag_finrank_le_of_upper_cert c_rank10Quad1_hA c_rank10Quad1_hAB c_rank10Quad1_ps
    c_rank10Quad1_hmono c_rank10Quad1_hpr c_rank10Quad1_hq21 c_rank10Quad1_spec
    [(2, 1), (7, 1), (13, 1), (277, 1), (971, 1), (1307, 1), (21383, 1)] [(2, 2), (11, 1), (23,
      1), (53, 1), (1627, 1), (24317, 1), (28591, 1)] [(2, 1), (3, 1), (5, 1), (19, 1), (31, 1),
      (41, 1), (43, 1), (83, 1), (157, 1), (347, 1), (421, 1)] (by decide)
    c_rank10Quad1_zeroRules (by decide) c_rank10Quad1_lbitRules (by decide)
    (none) c_rank10Quad1_expectedAll (by decide) (by decide) c_rank10Quad1_LIdxs (by decide) ?_
  refine Or.inr fun h0 ↦
    absurd (congrFun h0 ⟨1, by decide⟩) ?_
  rw [diagHom_ptA c_rank10Quad1_hA c_rank10Quad1_hAB _ _ (by decide)]
  decide

private abbrev c_rank10Quad1_ptRaw : List (ℤ × ℤ × ℕ × ℕ) :=
  [
    (31732200807293554853041, 19148099552084898875464586128789453, 4502884, 9555119848),
      (221469447647593508409645769, 3811026895332232199098206753504793916135, 1194531844,
      41285409592328),
    (24515817305752135454, 2389189354683656872984340283216, 44521, 9393931),
      (2501016312176890294649401, 32651015266431714907934068193439987775, 1501252516,
      58167529984936),
    (258931372956469489716986, 1956922438704229862459846637277708452, 335365969, 6141556990297),
      (8902779142508564761127456, 5861818346115195154002595604791649024496, 212332032025,
      97841538696959875),
    (329829029472322265600, 24734790219625855608720775968960, 67081, 17373979),
      (1114111423817491576366391636, 112074251797514458847154041729134118934600, 126068313721,
      44761941538091981),
    (4054300837377291689587132258100, 13178436086439166616951102194863454678725062040,
      101551713280369, 1023365760067989878903), (27156884490347317801876,
      5968248844599983560513410381278600, 335241, 194104539)]
private abbrev c_rank10Quad1_ptData : Fin 10 → ℤ × ℤ × ℕ × ℕ :=
  arrGetFin c_rank10Quad1_ptRaw.toArray (0, 0, 1, 1) 10

private abbrev c_rank10Quad1_TmatRaw : List (List Bool) :=
  [
    [false, true], [true, true], [false, true], [false, true],
    [false, true], [false, true], [true, true], [false, true],
    [false, true], [true, true], [true, true], [true, true]]
private abbrev c_rank10Quad1_Tmat : Fin 12 → Fin 2 → Bool :=
  arrGetFin2 (c_rank10Quad1_TmatRaw.map List.toArray).toArray false 12 2

private abbrev c_rank10Quad1_PmatRaw : List (List Bool) :=
  [
    [false, false, false, false, false, false, false, false, false, false], [false, false, true,
      false, true, false, true, false, false, false], [true, false, false, false, false, true,
      false, false, true, false],
    [false, true, false, true, false, false, false, false, false, false], [true, true, false,
      false, false, false, false, false, false, false], [false, false, false, false, false, false,
      false, true, false, false],
    [false, false, true, false, false, false, false, false, false, false], [false, false, false,
      true, false, false, false, false, false, false], [false, false, false, false, false, true,
      true, false, false, false],
    [false, false, false, false, true, false, false, true, false, true], [false, false, false,
      false, false, false, false, false, false, true], [false, false, false, false, false, false,
      false, false, true, false]]
private abbrev c_rank10Quad1_Pmat : Fin 12 → Fin 10 → Bool :=
  arrGetFin2 (c_rank10Quad1_PmatRaw.map List.toArray).toArray false 12 10

private abbrev c_rank10Quad1_LRaw : List (List Bool) :=
  [
    [true, false, false, true, true, false, false, true, false, false, false, false], [false,
      false, false, true, false, false, false, true, false, false, false, false], [false, true,
      true, true, true, true, false, true, true, true, true, true],
    [true, false, false, false, false, false, false, true, false, false, false, false], [true,
      false, false, false, false, true, false, false, false, true, true, false], [false, true,
      false, false, false, true, true, false, true, true, true, false],
    [true, true, false, false, false, true, true, false, false, true, true, false], [true, false,
      false, false, false, true, false, false, false, false, false, false], [false, true, true,
      true, true, true, true, true, true, true, true, false],
    [false, true, true, true, true, true, true, true, true, true, false, true]]
private abbrev c_rank10Quad1_L : Fin 10 → Fin 12 → Bool :=
  arrGetFin2 (c_rank10Quad1_LRaw.map List.toArray).toArray false 10 12

private lemma c_rank10Quad1_finrank_ge :
    10 ≤ Module.finrank ℤ (diagQ c_rank10Quad1_A c_rank10Quad1_B).toAffine.Point := by
  have htor :=
    torsion_equiv_of_variableChange_diagQ c_rank10Quad1_vc c_rank10Quad1_vc_smul rank10Quad1_torsion
  have hT0 : ∀ m : Fin 12, diagHom c_rank10Quad1_A c_rank10Quad1_B c_rank10Quad1_hA
    c_rank10Quad1_hAB
      (fun j ↦ ((c_rank10Quad1_spec j).1, c_rank10Quad1_ps (c_rank10Quad1_spec j).2))
      (fun j ↦ c_rank10Quad1_hpr (c_rank10Quad1_spec j).2)
      (diagPtA c_rank10Quad1_A c_rank10Quad1_B c_rank10Quad1_hA c_rank10Quad1_hAB) m = b2z
        (c_rank10Quad1_Tmat m 0) := fun m ↦ by
    rw [diagHom_ptA c_rank10Quad1_hA c_rank10Quad1_hAB _ _ (by decide)]
    congr 1; revert m; decide
  have hT1 : ∀ m : Fin 12, diagHom c_rank10Quad1_A c_rank10Quad1_B c_rank10Quad1_hA
    c_rank10Quad1_hAB
      (fun j ↦ ((c_rank10Quad1_spec j).1, c_rank10Quad1_ps (c_rank10Quad1_spec j).2))
      (fun j ↦ c_rank10Quad1_hpr (c_rank10Quad1_spec j).2)
      (diagPtB c_rank10Quad1_A c_rank10Quad1_B c_rank10Quad1_hA c_rank10Quad1_hAB) m = b2z
        (c_rank10Quad1_Tmat m 1) := fun m ↦ by
    rw [diagHom_ptB c_rank10Quad1_hA c_rank10Quad1_hAB _ _ (by decide)]
    congr 1; revert m; decide
  refine diag_finrank_ge_of_ptData c_rank10Quad1_hA c_rank10Quad1_hAB c_rank10Quad1_ps
    c_rank10Quad1_hpr c_rank10Quad1_spec
    (diagPtA c_rank10Quad1_A c_rank10Quad1_B c_rank10Quad1_hA c_rank10Quad1_hAB)
    (diagPtB c_rank10Quad1_A c_rank10Quad1_B c_rank10Quad1_hA c_rank10Quad1_hAB) c_rank10Quad1_Tmat
    (diag_tor_vanish_z2z2 c_rank10Quad1_hA c_rank10Quad1_hAB htor) hT0 hT1
    c_rank10Quad1_ptData c_rank10Quad1_Pmat (by decide) c_rank10Quad1_L (by decide) (by decide)

/-- The elliptic curve induced by `rank10Quad1` has Mordell–Weil rank `10` (`arXiv:2105.07293v1`,
  Section 2). -/
theorem rank10Quad1_finrank :
    Module.finrank ℤ (inducedCurve rank10Quad1.1 rank10Quad1.2.1
      rank10Quad1.2.2.1 rank10Quad1.2.2.2).toAffine.Point = 10 :=
  finrank_eq_of_variableChange_diagQ c_rank10Quad1_vc c_rank10Quad1_vc_smul 10
    (le_antisymm c_rank10Quad1_finrank_le c_rank10Quad1_finrank_ge)


end rank10Quad1_Section

section rank10Quad2_Section

private abbrev c_rank10Quad2_A : ℕ := 114133714050124747
private abbrev c_rank10Quad2_B : ℕ := 179994814379338987
private lemma c_rank10Quad2_hA : 0 < c_rank10Quad2_A := by decide
private lemma c_rank10Quad2_hAB : c_rank10Quad2_A < c_rank10Quad2_B := by decide

private abbrev c_rank10Quad2_psList : List ℕ := [2, 3, 5, 7, 11, 17, 19, 23, 31, 107, 113,
  167, 191, 223, 257, 439, 2741, 3529, 3617, 3889, 11471, 61379]
private abbrev c_rank10Quad2_ps : Fin 22 → ℕ :=
  arrGetFin c_rank10Quad2_psList.toArray 2 22
private lemma c_rank10Quad2_hmono : StrictMono c_rank10Quad2_ps :=
  strictMono_arrGetFin_of_isStrictMono (l := c_rank10Quad2_psList) (by decide)
private lemma c_rank10Quad2_hpr : ∀ i : Fin 22, (c_rank10Quad2_ps i).Prime :=
  all_nat_prop_arrGetFin_mem (P := Nat.Prime) (l := c_rank10Quad2_psList) (by
    rintro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num) 2 (by norm_num) 22
private lemma c_rank10Quad2_hq21 : ∀ i : Fin 22, c_rank10Quad2_ps i < 2 ^ 21 :=
  all_nat_prop_arrGetFin (P := (· < 2 ^ 21)) (l := c_rank10Quad2_psList)
    (by decide) 2 (by decide) 22

private abbrev c_rank10Quad2_specRaw : List (Bool × ℕ) :=
  [
    (true, 5), (true, 6), (true, 9), (true, 10), (true, 11), (true, 12),
    (true, 13), (true, 14), (true, 16), (true, 17), (true, 19)]
private abbrev c_rank10Quad2_spec : Fin 11 → Bool × Fin 22 := fun j ↦
  let e := arrGetFin c_rank10Quad2_specRaw.toArray (false, 0) 11 j
  (e.1, ⟨e.2 % 22, Nat.mod_lt _ (by decide)⟩)

private abbrev c_rank10Quad2_zeroRules : List (Fin 3 × Fin 22) :=
  [(0, 0), (0, 1), (0, 2), (1, 3), (2, 4), (0, 5), (2, 6), (1, 7), (0, 8), (2, 9), (2, 10), (0,
    11), (0, 12), (2, 13), (0, 14), (1, 15), (2, 16), (0, 17), (1, 18), (2, 19), (1, 20), (1, 21)]

private abbrev c_rank10Quad2_lbitRules :
    List (Fin 6 × Fin 22 × ℕ × Bool × ℕ × ℕ × List ℕ) :=
  [ (4, 1, 2, true, 1, 3497653, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1]), (4, 2, 2, true, 1, 290475, [2, 1, 0, 2, 1, 2, 2, 1, 1, 2, 1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 1,
    2]), (0, 3, 3, true, 2, 3467622, [3, 3, 1, 0, 2, 3, 1, 3, 3, 3, 1, 2, 3, 2, 1, 1, 2, 1, 1, 2, 1,
    3]), (2, 4, 2, true, 1, 2722409, [2, 5, 4, 5, 0, 1, 4, 1, 3, 4, 5, 2, 2, 5, 2, 3, 2, 3, 3, 1, 3,
    3]), (4, 5, 3, true, 7, 167838, [6, 3, 7, 2, 4, 0, 6, 1, 5, 7, 4, 5, 2, 6, 6, 5, 2, 8, 8, 8, 8,
    3]), (3, 6, 2, false, 7, 1765123, [2, 5, 9, 8, 7, 6, 0, 2, 9, 9, 6, 7, 1, 3, 1, 2, 9, 3, 8, 8,
    3, 3]), (0, 7, 5, true, 11, 3282556, [5, 7, 5, 9, 3, 4, 7, 0, 10, 11, 6, 11, 9, 4, 2, 5, 2, 2,
    11, 5, 4, 11]), (4, 8, 3, false, 14, 2566322, [8, 3, 6, 10, 8, 12, 9, 10, 0, 13, 12, 6, 6, 7, 3,
    6, 15, 4, 1, 13, 1, 11]), (2, 9, 2, true, 26, 3235117, [2, 18, 44, 11, 15, 26, 33, 39, 13, 0,
    36, 21, 32, 3, 34, 15, 5, 31, 34, 12, 30, 52]), (2, 10, 3, true, 1, 3750630, [51, 3, 44, 32, 24,
    27, 31, 42, 12, 35, 0, 7, 11, 45, 12, 10, 55, 34, 1, 49, 20, 25]), (4, 11, 5, true, 10, 2475172,
    [13, 62, 5, 72, 41, 69, 55, 68, 71, 21, 8, 0, 58, 35, 28, 58, 41, 32, 7, 81, 68, 28]), (4, 12,
    7, true, 74, 1494360, [57, 24, 14, 7, 29, 50, 18, 65, 44, 38, 72, 65, 0, 37, 56, 50, 81, 8, 38,
    32, 29, 91]), (2, 13, 3, true, 19, 2268822, [15, 3, 98, 26, 16, 54, 58, 31, 37, 105, 89, 72, 57,
    0, 82, 47, 43, 38, 7, 105, 105, 88]), (4, 14, 3, false, 80, 1546830, [60, 3, 23, 110, 36, 70,
    91, 58, 51, 8, 65, 66, 109, 123, 0, 17, 16, 43, 91, 88, 80, 124]), (0, 15, 3, false, 210,
    3621794, [21, 3, 139, 165, 124, 200, 89, 76, 43, 194, 119, 138, 156, 196, 62, 0, 194, 200, 118,
    78, 172, 14]), (2, 16, 2, false, 1212, 1756947, [2, 794, 583, 559, 1276, 1344, 806, 267, 1003,
    246, 1018, 828, 1159, 399, 685, 293, 0, 858, 236, 1355, 642, 763]), (4, 17, 13, false, 65,
    127456, [821, 1331, 1216, 385, 1698, 786, 969, 1583, 437, 551, 1548, 85, 510, 1679, 1296, 1139,
    834, 0, 206, 1303, 1572, 1021]), (0, 18, 3, false, 1137, 2152718, [1598, 3, 248, 269, 829, 1700,
    580, 1308, 548, 886, 1273, 234, 1135, 351, 1337, 1666, 1172, 916, 0, 434, 1028, 1457]), (2, 19,
    11, false, 1229, 66640, [165, 1525, 988, 1138, 11, 1832, 608, 1275, 441, 730, 876, 952, 1038,
    265, 906, 921, 1482, 1015, 1817, 0, 1422, 1565]), (0, 20, 11, false, 4635, 93456, [2566, 4218,
    1673, 3315, 11, 1342, 4943, 3690, 215, 4006, 695, 4649, 1044, 118, 4597, 587, 3070, 2033, 1410,
    3258, 0, 1001]), (0, 21, 2, true, 13484, 1315905, [2, 14869, 24502, 24673, 6657, 991, 21679,
    927, 13284, 19283, 19046, 10578, 14902, 5185, 21302, 6451, 26472, 8321, 8909, 12437, 9198, 0])]

private abbrev c_rank10Quad2_expectedAll : List ℕ :=
  [
    1, 2, 4, 33554432, 67108880, 32, 268435520, 536870912,
    256, 2147484160, 4294968320, 2048, 4096, 34359746560, 16384, 137438953472,
    274877972480, 131072, 1099511627776, 2199023779840, 4398046511104, 8796093022208, 11886261,
      17067691,
    14544260825096, 11418613680761, 134385566, 7403464224515, 13768037761152, 2566322,
      13569067409197, 15731286163174,
    8592409764, 17181363544, 9516131466902, 1546830, 15190905061376, 7369171586835, 127456,
      9029153718272,
    279508485200, 391982874624, 5519307702272, 134217728, 268435456, 2147483648, 4294967296,
      8589934592,
    17179869184, 34359738368, 68719476736, 274877906944, 549755813888, 2199023255552]

private abbrev c_rank10Quad2_LIdxsRaw : List (List ℕ) :=
  [
    [0], [1], [2], [5, 26, 6, 8, 11, 33, 13, 35, 17, 38, 43, 44, 48, 49],
    [1, 22, 2, 23, 24, 26, 6, 27, 7, 28, 29, 30, 10, 31, 32, 12, 33, 13, 34, 35, 15, 36, 45, 46, 48,
      51], [5], [6, 44], [5, 6, 29, 9, 11, 32, 33, 14, 35, 17, 38, 44, 45, 47, 48],
    [8], [9, 45], [10, 46], [11],
    [12], [13, 49], [14], [22, 23, 24, 26, 6, 27, 7, 28, 30, 31, 11, 12, 33, 34, 14, 35, 15, 36, 17,
      45, 47, 48, 49, 51],
    [22, 23, 24, 26, 6, 27, 7, 28, 8, 29, 9, 30, 31, 32, 13, 34, 14, 15, 36, 51], [17], [0, 1, 23,
      24, 6, 7, 29, 10, 32, 33, 13, 35, 15, 36, 17, 38, 45, 46, 48, 51, 52], [22, 23, 3, 24, 4, 5,
        6, 28, 9, 10, 31, 11, 15, 36, 53],
    [0, 2, 23, 24, 5, 26, 6, 7, 10, 11, 33, 13, 15, 36, 43, 45, 46, 47, 48, 51, 52], [0, 1, 2, 23,
      24, 7, 8, 29, 12, 33, 35, 15, 36, 17, 44, 45, 47, 48, 49, 51, 52], [0, 1, 24, 25, 26, 7, 28,
        8, 10, 31, 11, 32, 12, 33, 13, 34, 14, 15, 36, 17, 38, 45, 46, 47, 49, 51, 52], [1, 22, 23,
          24, 5, 26, 6, 7, 29, 9, 11, 12, 33, 14, 15, 36, 17, 43, 47, 48, 49, 51, 52],
    [24, 5, 26, 6, 7, 8, 11, 33, 13, 35, 15, 36, 17, 38, 43, 45, 47, 48, 51, 52], [3], [1, 22, 2,
      23, 24, 4, 26, 6, 27, 7, 28, 29, 30, 10, 31, 32, 12, 33, 13, 34, 35, 15, 36, 45, 46, 48, 51],
        [43],
    [44], [7], [1, 24, 4, 25, 26, 6, 7, 8, 9, 30, 31, 11, 13, 34, 15, 36, 38, 45, 47, 48, 49, 50],
      [45],
    [46], [47], [48], [49],
    [50], [15], [51], [52],
    [1, 2, 3, 25, 5, 6, 27, 7, 29, 9, 10, 13, 35, 36, 17, 38], [53], [0, 22, 2, 3, 5, 26, 6, 7, 28,
      8, 29, 11, 32, 12, 34, 35, 15], [0, 1, 23, 4, 5, 26, 27, 7, 28, 29, 9, 30, 10, 31, 11, 32, 33,
        14, 15]]
private abbrev c_rank10Quad2_LIdxs : Fin 44 → List ℕ :=
  arrGetFin c_rank10Quad2_LIdxsRaw.toArray [] 44

private abbrev c_rank10Quad2_vc : VariableChange ℚ :=
  ⟨Units.mk0 (1/9949760) (by norm_num), 0, 0, 0⟩

private lemma c_rank10Quad2_vc_smul :
    c_rank10Quad2_vc • inducedCurve rank10Quad2.1 rank10Quad2.2.1
      rank10Quad2.2.2.1 rank10Quad2.2.2.2 = diagQ c_rank10Quad2_A c_rank10Quad2_B := by
  ext <;> simp only [c_rank10Quad2_vc, rank10Quad2_def, diagQ_a₁, diagQ_a₂, diagQ_a₃,
    diagQ_a₄, diagQ_a₆, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, inducedCurve_a₁, inducedCurve_a₂,
    inducedCurve_a₃, inducedCurve_a₄, inducedCurve_a₆, Units.val_inv_eq_inv_val,
    Units.val_mk0] <;> norm_num

private lemma c_rank10Quad2_finrank_le :
    Module.finrank ℤ (diagQ c_rank10Quad2_A c_rank10Quad2_B).toAffine.Point ≤ 10 := by
  refine diag_finrank_le_of_upper_cert c_rank10Quad2_hA c_rank10Quad2_hAB c_rank10Quad2_ps
    c_rank10Quad2_hmono c_rank10Quad2_hpr c_rank10Quad2_hq21 c_rank10Quad2_spec
    [(11, 1), (19, 2), (107, 1), (113, 1), (223, 1), (2741, 1), (3889, 1)] [(7, 1), (23, 1), (439,
      1), (3617, 1), (11471, 1), (61379, 1)] [(2, 5), (3, 3), (5, 1), (17, 1), (31, 1), (167, 1),
      (191, 1), (257, 1), (3529, 1)] (by decide)
    c_rank10Quad2_zeroRules (by decide) c_rank10Quad2_lbitRules (by decide)
    (none) c_rank10Quad2_expectedAll (by decide) (by decide) c_rank10Quad2_LIdxs (by decide) ?_
  refine Or.inr fun h0 ↦
    absurd (congrFun h0 ⟨3, by decide⟩) ?_
  rw [diagHom_ptA c_rank10Quad2_hA c_rank10Quad2_hAB _ _ (by decide)]
  decide

private abbrev c_rank10Quad2_ptRaw : List (ℤ × ℤ × ℕ × ℕ) :=
  [
    (158001696949970923907417, 156685307827332245752460683940437980, 1630729, 2082440933),
      (759955582152024010454197068125, 631594392758950353027766607597362553177721077400,
      5049397256110321, 358805680105038728184631),
    (20427989255824771441, 1649997696608381833631284441132, 2401, 117649), (754984607185829960225,
      31994740877431170063929837124420, 2809, 148877),
    (7194842514464798725, 666058911768510222082368039680, 1681, 68921),
      (5897812600770665788108973, 38703885106674416075807616265843171800, 69372241, 577801395289),
    (5301221557441606504382857604744329, 425253783225970452465430729406635927391377818034604,
      3676419745779169, 222914148862244548432303), (369811361524940808508844389,
      47394023549555447201095448795735244524094232, 17192127102921, 71284387099798356219),
    (2766611194087415930057738529, 689692199938310084964777050001729087215148, 71785949041,
      19233537540606089), (152831463028457476668125, 163912061109489820236731451730622400, 1841449,
      2498846293)]
private abbrev c_rank10Quad2_ptData : Fin 10 → ℤ × ℤ × ℕ × ℕ :=
  arrGetFin c_rank10Quad2_ptRaw.toArray (0, 0, 1, 1) 10

private abbrev c_rank10Quad2_TmatRaw : List (List Bool) :=
  [
    [false, true], [false, true], [false, false], [true, true],
    [true, true], [false, true], [false, true], [true, true],
    [false, true], [true, true], [false, true], [true, true]]
private abbrev c_rank10Quad2_Tmat : Fin 12 → Fin 2 → Bool :=
  arrGetFin2 (c_rank10Quad2_TmatRaw.map List.toArray).toArray false 12 2

private abbrev c_rank10Quad2_PmatRaw : List (List Bool) :=
  [
    [false, false, false, false, false, false, false, false, false, false], [true, false, false,
      false, false, true, false, true, false, false], [false, false, false, false, false, false,
      true, false, false, false],
    [false, true, false, true, false, false, false, false, false, false], [false, false, false,
      false, false, true, false, false, false, false], [false, false, false, true, false, false,
      false, false, false, false],
    [false, true, false, false, true, false, false, false, false, false], [false, false, false,
      false, false, false, false, false, false, true], [false, false, true, false, false, false,
      true, false, false, false],
    [false, false, false, false, true, false, false, false, true, false], [false, false, false,
      false, false, false, false, true, true, false], [false, false, true, false, false, false,
      false, false, false, false]]
private abbrev c_rank10Quad2_Pmat : Fin 12 → Fin 10 → Bool :=
  arrGetFin2 (c_rank10Quad2_PmatRaw.map List.toArray).toArray false 12 10

private abbrev c_rank10Quad2_LRaw : List (List Bool) :=
  [
    [true, true, true, true, true, true, true, false, true, true, true, true], [false, false,
      true, true, false, true, false, false, true, false, false, true], [true, false, true, false,
      false, false, false, false, true, false, false, false],
    [true, false, false, false, false, true, false, false, false, false, false, false], [true,
      false, true, true, false, true, true, false, true, false, false, true], [true, false, true,
      false, true, false, false, false, true, false, false, true],
    [false, false, true, false, false, false, false, false, false, false, false, false], [true,
      false, false, true, false, true, true, false, false, true, true, false], [false, false, false,
      true, false, true, true, false, false, true, false, false],
    [true, false, true, false, false, false, false, true, true, false, false, true]]
private abbrev c_rank10Quad2_L : Fin 10 → Fin 12 → Bool :=
  arrGetFin2 (c_rank10Quad2_LRaw.map List.toArray).toArray false 10 12

private lemma c_rank10Quad2_finrank_ge :
    10 ≤ Module.finrank ℤ (diagQ c_rank10Quad2_A c_rank10Quad2_B).toAffine.Point := by
  have htor :=
    torsion_equiv_of_variableChange_diagQ c_rank10Quad2_vc c_rank10Quad2_vc_smul rank10Quad2_torsion
  have hT0 : ∀ m : Fin 12, diagHom c_rank10Quad2_A c_rank10Quad2_B c_rank10Quad2_hA
    c_rank10Quad2_hAB
      (fun j ↦ ((c_rank10Quad2_spec j).1, c_rank10Quad2_ps (c_rank10Quad2_spec j).2))
      (fun j ↦ c_rank10Quad2_hpr (c_rank10Quad2_spec j).2)
      (diagPtA c_rank10Quad2_A c_rank10Quad2_B c_rank10Quad2_hA c_rank10Quad2_hAB) m = b2z
        (c_rank10Quad2_Tmat m 0) := fun m ↦ by
    rw [diagHom_ptA c_rank10Quad2_hA c_rank10Quad2_hAB _ _ (by decide)]
    congr 1; revert m; decide
  have hT1 : ∀ m : Fin 12, diagHom c_rank10Quad2_A c_rank10Quad2_B c_rank10Quad2_hA
    c_rank10Quad2_hAB
      (fun j ↦ ((c_rank10Quad2_spec j).1, c_rank10Quad2_ps (c_rank10Quad2_spec j).2))
      (fun j ↦ c_rank10Quad2_hpr (c_rank10Quad2_spec j).2)
      (diagPtB c_rank10Quad2_A c_rank10Quad2_B c_rank10Quad2_hA c_rank10Quad2_hAB) m = b2z
        (c_rank10Quad2_Tmat m 1) := fun m ↦ by
    rw [diagHom_ptB c_rank10Quad2_hA c_rank10Quad2_hAB _ _ (by decide)]
    congr 1; revert m; decide
  refine diag_finrank_ge_of_ptData c_rank10Quad2_hA c_rank10Quad2_hAB c_rank10Quad2_ps
    c_rank10Quad2_hpr c_rank10Quad2_spec
    (diagPtA c_rank10Quad2_A c_rank10Quad2_B c_rank10Quad2_hA c_rank10Quad2_hAB)
    (diagPtB c_rank10Quad2_A c_rank10Quad2_B c_rank10Quad2_hA c_rank10Quad2_hAB) c_rank10Quad2_Tmat
    (diag_tor_vanish_z2z2 c_rank10Quad2_hA c_rank10Quad2_hAB htor) hT0 hT1
    c_rank10Quad2_ptData c_rank10Quad2_Pmat (by decide) c_rank10Quad2_L (by decide) (by decide)

/-- The elliptic curve induced by `rank10Quad2` has Mordell–Weil rank `10` (`arXiv:2105.07293v1`,
  Section 2). -/
theorem rank10Quad2_finrank :
    Module.finrank ℤ (inducedCurve rank10Quad2.1 rank10Quad2.2.1
      rank10Quad2.2.2.1 rank10Quad2.2.2.2).toAffine.Point = 10 :=
  finrank_eq_of_variableChange_diagQ c_rank10Quad2_vc c_rank10Quad2_vc_smul 10
    (le_antisymm c_rank10Quad2_finrank_le c_rank10Quad2_finrank_ge)


end rank10Quad2_Section

end Papers.arxiv_2105_07293

end
