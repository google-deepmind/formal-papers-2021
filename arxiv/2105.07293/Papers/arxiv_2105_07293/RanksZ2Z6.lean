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

public import Papers.arxiv_2105_07293.TorsionZ2Z6
public import Papers.arxiv_2105_07293.TwoDescentUpper

import Mathlib.Tactic.NormNum.Prime

/-!
# Exact Mordell–Weil Ranks for Section 4 Curves (ℤ/2ℤ × ℤ/6ℤ)

This module certifies the exact Mordell–Weil rank `Module.finrank ℤ E(ℚ) = 3` for both Section 4
high-rank induced elliptic curves (`rank3Z6Quad1` at `k = 23` and `rank3Z6Quad2` at `k = -22/13`)
of `arXiv:2105.07293v1` via kernel-decidable 2-descent upper and lower rank certificates.

## Source correspondence

* `arXiv:2105.07293v1`, Section 4 (exact rank 3 for `rank3Z6Quad1` and `rank3Z6Quad2`).

## Formalization notes

None.
-/

public section

open WeierstrassCurve Affine

namespace Papers.arxiv_2105_07293

section rank3Z6Quad1_Section

private abbrev c_rank3Z6Quad1_A : ℕ := 322678262560072769
private abbrev c_rank3Z6Quad1_B : ℕ := 653087418450182144
private lemma c_rank3Z6Quad1_hA : 0 < c_rank3Z6Quad1_A := by decide
private lemma c_rank3Z6Quad1_hAB : c_rank3Z6Quad1_A < c_rank3Z6Quad1_B := by decide

private abbrev c_rank3Z6Quad1_psList : List ℕ := [2, 3, 5, 7, 11, 13, 23, 59, 353, 2711,
  5231]
private abbrev c_rank3Z6Quad1_ps : Fin 11 → ℕ :=
  arrGetFin c_rank3Z6Quad1_psList.toArray 2 11
private lemma c_rank3Z6Quad1_hmono : StrictMono c_rank3Z6Quad1_ps :=
  strictMono_arrGetFin_of_isStrictMono (l := c_rank3Z6Quad1_psList) (by decide)
private lemma c_rank3Z6Quad1_hpr : ∀ i : Fin 11, (c_rank3Z6Quad1_ps i).Prime :=
  all_nat_prop_arrGetFin_mem (P := Nat.Prime) (l := c_rank3Z6Quad1_psList) (by
    rintro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num) 2 (by norm_num) 11
private lemma c_rank3Z6Quad1_hq21 : ∀ i : Fin 11, c_rank3Z6Quad1_ps i < 2 ^ 21 :=
  all_nat_prop_arrGetFin (P := (· < 2 ^ 21)) (l := c_rank3Z6Quad1_psList)
    (by decide) 2 (by decide) 11

private abbrev c_rank3Z6Quad1_specRaw : List (Bool × ℕ) :=
  [
    (true, 7), (true, 8), (true, 9), (true, 10)]
private abbrev c_rank3Z6Quad1_spec : Fin 4 → Bool × Fin 11 := fun j ↦
  let e := arrGetFin c_rank3Z6Quad1_specRaw.toArray (false, 0) 4 j
  (e.1, ⟨e.2 % 11, Nat.mod_lt _ (by decide)⟩)

private abbrev c_rank3Z6Quad1_zeroRules : List (Fin 3 × Fin 11) :=
  [(1, 0), (0, 1), (0, 2), (2, 3), (1, 4), (1, 5), (2, 6), (0, 7), (2, 8), (2, 9), (0, 10)]

private abbrev c_rank3Z6Quad1_lbitRules :
    List (Fin 6 × Fin 11 × ℕ × Bool × ℕ × ℕ × List ℕ) :=
  [ (4, 1, 2, false, 1, 2005, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (5, 2, 2, false, 1, 363, [2, 1,
    0, 2, 1, 1, 1, 2, 1, 1, 1]), (3, 3, 3, false, 3, 422, [3, 3, 1, 0, 2, 2, 3, 3, 3, 3, 3]), (0, 4,
    2, false, 3, 1065, [2, 5, 4, 5, 0, 2, 1, 2, 1, 4, 1]), (1, 5, 2, false, 5, 1949, [2, 4, 6, 1, 3,
    0, 6, 1, 2, 1, 6]), (2, 6, 5, true, 9, 1564, [5, 7, 5, 9, 3, 6, 0, 6, 10, 10, 2]), (4, 7, 2,
    false, 18, 1905, [2, 11, 8, 19, 9, 12, 20, 0, 23, 17, 14]), (2, 8, 3, false, 140, 174, [167, 3,
    108, 155, 94, 133, 27, 93, 0, 79, 17]), (2, 9, 7, true, 196, 1080, [767, 423, 1242, 7, 1107,
    930, 321, 290, 999, 0, 850]), (4, 10, 7, true, 1533, 40, [1505, 762, 1484, 7, 1601, 307, 1834,
    240, 1606, 1117, 0])]

private abbrev c_rank3Z6Quad1_expectedAll : List ℕ :=
  [
    2048, 2, 4, 16392, 32768, 65536, 131136, 128,
    524544, 1049088, 1024, 2005, 363, 864678, 2181120, 3991552,
    3204700, 1905, 356526, 2213432, 2097192, 262144, 524288, 1048576,
    2097152]

private abbrev c_rank3Z6Quad1_LIdxsRaw : List (List ℕ) :=
  [
    [11, 3, 14, 5, 15, 16, 7, 8, 21, 24], [1], [2], [0, 3, 14, 5, 24],
    [0, 1, 12, 3, 14, 5, 17, 9, 10, 23, 24], [11, 2, 7, 17], [0, 1, 2, 12, 15, 16, 17, 21, 22], [7],
    [8, 22], [9, 23], [10], [0],
    [1, 11, 13, 4, 14, 15, 17, 8, 22, 23], [4, 14, 5, 15, 21, 22, 23], [0, 14, 5, 24], [4],
    [5], [0, 1, 2, 12, 15, 6, 16, 17, 21, 22], [21], [22],
    [23], [24]]
private abbrev c_rank3Z6Quad1_LIdxs : Fin 22 → List ℕ :=
  arrGetFin c_rank3Z6Quad1_LIdxsRaw.toArray [] 22

private abbrev c_rank3Z6Quad1_vc : VariableChange ℚ :=
  ⟨Units.mk0 (70225/56690626308888) (by norm_num), 0, 0, 0⟩

private lemma c_rank3Z6Quad1_vc_smul :
    c_rank3Z6Quad1_vc • inducedCurve rank3Z6Quad1.1 rank3Z6Quad1.2.1
      rank3Z6Quad1.2.2.1 rank3Z6Quad1.2.2.2 = diagQ c_rank3Z6Quad1_A c_rank3Z6Quad1_B := by
  ext <;> simp only [c_rank3Z6Quad1_vc, rank3Z6Quad1_def, diagQ_a₁, diagQ_a₂, diagQ_a₃,
    diagQ_a₄, diagQ_a₆, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, inducedCurve_a₁, inducedCurve_a₂,
    inducedCurve_a₃, inducedCurve_a₄, inducedCurve_a₆, Units.val_inv_eq_inv_val,
    Units.val_mk0] <;> norm_num

private lemma c_rank3Z6Quad1_finrank_le :
    Module.finrank ℤ (diagQ c_rank3Z6Quad1_A c_rank3Z6Quad1_B).toAffine.Point ≤ 3 := by
  refine diag_finrank_le_of_upper_cert c_rank3Z6Quad1_hA c_rank3Z6Quad1_hAB c_rank3Z6Quad1_ps
    c_rank3Z6Quad1_hmono c_rank3Z6Quad1_hpr c_rank3Z6Quad1_hq21 c_rank3Z6Quad1_spec
    [(7, 6), (23, 1), (353, 3), (2711, 1)] [(2, 34), (11, 3), (13, 4)] [(3, 9), (5, 6), (59, 3),
      (5231, 1)] (by decide)
    c_rank3Z6Quad1_zeroRules (by decide) c_rank3Z6Quad1_lbitRules (by decide)
    (none) c_rank3Z6Quad1_expectedAll (by decide) (by decide) c_rank3Z6Quad1_LIdxs (by decide) ?_
  refine Or.inr fun h0 ↦
    absurd (congrFun h0 ⟨2, by decide⟩) ?_
  rw [diagHom_ptA c_rank3Z6Quad1_hA c_rank3Z6Quad1_hAB _ _ (by decide)]
  decide

private abbrev c_rank3Z6Quad1_ptRaw : List (ℤ × ℤ × ℕ × ℕ) :=
  [
    (23897078737558374899695144, 155508207861841516701442968920259885000, 16459249, 66775173193),
      (66815483493769314304, 8867317029419875227843420979200, 2209, 103823),
    (143230064793971177080651520671744, 5888984122435247666686638752759599712220445409280,
      746165658857089, 20382285760806985407937)]
private abbrev c_rank3Z6Quad1_ptData : Fin 3 → ℤ × ℤ × ℕ × ℕ :=
  arrGetFin c_rank3Z6Quad1_ptRaw.toArray (0, 0, 1, 1) 3

private abbrev c_rank3Z6Quad1_TmatRaw : List (List Bool) :=
  [
    [false, true], [false, true], [true, true], [true, true],
    [false, true]]
private abbrev c_rank3Z6Quad1_Tmat : Fin 5 → Fin 2 → Bool :=
  arrGetFin2 (c_rank3Z6Quad1_TmatRaw.map List.toArray).toArray false 5 2

private abbrev c_rank3Z6Quad1_PmatRaw : List (List Bool) :=
  [
    [false, false, false], [false, true, true], [false, true, true],
    [false, false, true], [true, false, false]]
private abbrev c_rank3Z6Quad1_Pmat : Fin 5 → Fin 3 → Bool :=
  arrGetFin2 (c_rank3Z6Quad1_PmatRaw.map List.toArray).toArray false 5 3

private abbrev c_rank3Z6Quad1_LRaw : List (List Bool) :=
  [
    [true, false, false, false, true], [false, false, true, true, false], [true, true, true, true,
      false]]
private abbrev c_rank3Z6Quad1_L : Fin 3 → Fin 5 → Bool :=
  arrGetFin2 (c_rank3Z6Quad1_LRaw.map List.toArray).toArray false 3 5

private lemma c_rank3Z6Quad1_finrank_ge :
    3 ≤ Module.finrank ℤ (diagQ c_rank3Z6Quad1_A c_rank3Z6Quad1_B).toAffine.Point := by
  have htor :=
    torsion_equiv_of_variableChange_diagQ c_rank3Z6Quad1_vc c_rank3Z6Quad1_vc_smul
      rank3Z6Quad1_torsion
  have hT0 : ∀ m : Fin 5, diagHom c_rank3Z6Quad1_A c_rank3Z6Quad1_B c_rank3Z6Quad1_hA
    c_rank3Z6Quad1_hAB
      (fun j ↦ ((c_rank3Z6Quad1_spec j).1, c_rank3Z6Quad1_ps (c_rank3Z6Quad1_spec j).2))
      (fun j ↦ c_rank3Z6Quad1_hpr (c_rank3Z6Quad1_spec j).2)
      (diagPtA c_rank3Z6Quad1_A c_rank3Z6Quad1_B c_rank3Z6Quad1_hA c_rank3Z6Quad1_hAB) m = b2z
        (c_rank3Z6Quad1_Tmat m 0) := fun m ↦ by
    rw [diagHom_ptA c_rank3Z6Quad1_hA c_rank3Z6Quad1_hAB _ _ (by decide)]
    congr 1; revert m; decide
  have hT1 : ∀ m : Fin 5, diagHom c_rank3Z6Quad1_A c_rank3Z6Quad1_B c_rank3Z6Quad1_hA
    c_rank3Z6Quad1_hAB
      (fun j ↦ ((c_rank3Z6Quad1_spec j).1, c_rank3Z6Quad1_ps (c_rank3Z6Quad1_spec j).2))
      (fun j ↦ c_rank3Z6Quad1_hpr (c_rank3Z6Quad1_spec j).2)
      (diagPtB c_rank3Z6Quad1_A c_rank3Z6Quad1_B c_rank3Z6Quad1_hA c_rank3Z6Quad1_hAB) m = b2z
        (c_rank3Z6Quad1_Tmat m 1) := fun m ↦ by
    rw [diagHom_ptB c_rank3Z6Quad1_hA c_rank3Z6Quad1_hAB _ _ (by decide)]
    congr 1; revert m; decide
  refine diag_finrank_ge_of_ptData c_rank3Z6Quad1_hA c_rank3Z6Quad1_hAB c_rank3Z6Quad1_ps
    c_rank3Z6Quad1_hpr c_rank3Z6Quad1_spec
    (diagPtA c_rank3Z6Quad1_A c_rank3Z6Quad1_B c_rank3Z6Quad1_hA c_rank3Z6Quad1_hAB)
    (diagPtB c_rank3Z6Quad1_A c_rank3Z6Quad1_B c_rank3Z6Quad1_hA c_rank3Z6Quad1_hAB)
      c_rank3Z6Quad1_Tmat
    (diag_tor_vanish_z2z6 c_rank3Z6Quad1_hA c_rank3Z6Quad1_hAB htor) hT0 hT1
    c_rank3Z6Quad1_ptData c_rank3Z6Quad1_Pmat (by decide) c_rank3Z6Quad1_L (by decide) (by decide)

/-- The elliptic curve induced by `rank3Z6Quad1` (`k = 23`) has Mordell–Weil rank `3`
  (`arXiv:2105.07293v1`, Section 4). -/
theorem rank3Z6Quad1_finrank :
    Module.finrank ℤ (inducedCurve rank3Z6Quad1.1 rank3Z6Quad1.2.1
      rank3Z6Quad1.2.2.1 rank3Z6Quad1.2.2.2).toAffine.Point = 3 :=
  finrank_eq_of_variableChange_diagQ c_rank3Z6Quad1_vc c_rank3Z6Quad1_vc_smul 3
    (le_antisymm c_rank3Z6Quad1_finrank_le c_rank3Z6Quad1_finrank_ge)


end rank3Z6Quad1_Section

section rank3Z6Quad2_Section

private abbrev c_rank3Z6Quad2_A : ℕ := 82676884082625
private abbrev c_rank3Z6Quad2_B : ℕ := 5754337216121798656
private lemma c_rank3Z6Quad2_hA : 0 < c_rank3Z6Quad2_A := by decide
private lemma c_rank3Z6Quad2_hAB : c_rank3Z6Quad2_A < c_rank3Z6Quad2_B := by decide

private abbrev c_rank3Z6Quad2_psList : List ℕ := [2, 3, 5, 7, 11, 13, 19, 29, 79, 137, 313,
  379, 3659]
private abbrev c_rank3Z6Quad2_ps : Fin 13 → ℕ :=
  arrGetFin c_rank3Z6Quad2_psList.toArray 2 13
private lemma c_rank3Z6Quad2_hmono : StrictMono c_rank3Z6Quad2_ps :=
  strictMono_arrGetFin_of_isStrictMono (l := c_rank3Z6Quad2_psList) (by decide)
private lemma c_rank3Z6Quad2_hpr : ∀ i : Fin 13, (c_rank3Z6Quad2_ps i).Prime :=
  all_nat_prop_arrGetFin_mem (P := Nat.Prime) (l := c_rank3Z6Quad2_psList) (by
    rintro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num) 2 (by norm_num) 13
private lemma c_rank3Z6Quad2_hq21 : ∀ i : Fin 13, c_rank3Z6Quad2_ps i < 2 ^ 21 :=
  all_nat_prop_arrGetFin (P := (· < 2 ^ 21)) (l := c_rank3Z6Quad2_psList)
    (by decide) 2 (by decide) 13

private abbrev c_rank3Z6Quad2_specRaw : List (Bool × ℕ) :=
  [
    (true, 3), (true, 9), (true, 10), (true, 12)]
private abbrev c_rank3Z6Quad2_spec : Fin 4 → Bool × Fin 13 := fun j ↦
  let e := arrGetFin c_rank3Z6Quad2_specRaw.toArray (false, 0) 4 j
  (e.1, ⟨e.2 % 13, Nat.mod_lt _ (by decide)⟩)

private abbrev c_rank3Z6Quad2_zeroRules : List (Fin 3 × Fin 13) :=
  [(1, 0), (2, 1), (2, 2), (2, 3), (1, 4), (0, 5), (0, 6), (1, 7), (1, 8), (0, 9), (2, 10), (1,
    11), (0, 12)]

private abbrev c_rank3Z6Quad2_lbitRules :
    List (Fin 6 × Fin 13 × ℕ × Bool × ℕ × ℕ × List ℕ) :=
  [ (2, 1, 2, false, 1, 4757, [1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]), (2, 2, 2, false, 1, 1579,
    [2, 1, 0, 2, 1, 1, 2, 2, 2, 2, 1, 2, 2]), (2, 3, 3, false, 3, 5222, [3, 3, 1, 0, 2, 2, 1, 1, 3,
    2, 1, 1, 1]), (0, 4, 2, true, 4, 4585, [2, 5, 4, 5, 0, 2, 4, 5, 2, 4, 4, 4, 5]), (4, 5, 2,
    false, 5, 6749, [2, 4, 6, 1, 3, 0, 5, 4, 1, 1, 1, 2, 5]), (5, 6, 2, false, 6, 2467, [2, 5, 9, 8,
    7, 8, 0, 1, 5, 2, 3, 6, 7]), (0, 7, 2, true, 9, 2899, [2, 8, 11, 6, 14, 10, 3, 0, 10, 10, 9, 2,
    11]), (0, 8, 3, false, 28, 2698, [9, 3, 20, 10, 13, 31, 16, 18, 0, 4, 32, 30, 5]), (4, 9, 3,
    false, 59, 4518, [31, 3, 17, 12, 55, 54, 29, 19, 10, 0, 54, 67, 47]), (3, 10, 5, false, 105, 12,
    [120, 83, 5, 40, 18, 92, 97, 136, 115, 78, 0, 69, 23]), (0, 11, 2, false, 101, 187, [2, 147, 39,
    157, 172, 28, 34, 171, 107, 183, 97, 0, 42]), (4, 12, 2, true, 1358, 2913, [2, 941, 121, 679,
    1339, 1077, 1729, 1310, 284, 192, 983, 228, 0])]

private abbrev c_rank3Z6Quad2_expectedAll : List ℕ :=
  [
    8192, 16386, 32772, 65544, 131072, 32, 64, 1048576,
    2097152, 512, 8389632, 16777216, 4096, 38974101, 12936747, 42783846,
    37560336, 6749, 2467, 23748736, 22102016, 4518, 98316, 1531904,
    33557345, 3506176, 65536, 4194304, 8388608, 33554432]

private abbrev c_rank3Z6Quad2_LIdxsRaw : List (List ℕ) :=
  [
    [1, 14, 3, 4, 5, 20, 9, 10, 11, 23], [1, 7, 20, 11, 26, 27], [0, 2, 4, 7, 8, 20, 11, 23, 25, 26,
      27], [3, 26],
    [0, 13, 14, 3, 15, 6, 19, 8, 20, 26], [5], [6], [13, 14, 3, 15, 16, 6, 8, 20, 11, 23, 26, 27,
      29],
    [13, 14, 4, 17, 6, 18, 7, 8, 20, 9, 10, 11, 25, 26, 27, 29], [9], [10, 28], [14, 15, 16, 17, 25,
      26, 27],
    [1, 13, 2, 14, 3, 16, 5, 7, 19, 20, 10], [0], [7, 20, 11, 26, 27], [0, 4, 7, 8, 20, 11, 23, 25,
      26, 27],
    [26], [4], [0, 4, 20, 11, 23, 27], [0, 13, 14, 3, 15, 4, 16, 6, 7, 19, 11, 23, 27, 29],
    [7], [8], [27], [28],
    [11], [29]]
private abbrev c_rank3Z6Quad2_LIdxs : Fin 26 → List ℕ :=
  arrGetFin c_rank3Z6Quad2_LIdxsRaw.toArray [] 26

private abbrev c_rank3Z6Quad2_vc : VariableChange ℚ :=
  ⟨Units.mk0 (426409/181600344615900) (by norm_num), 0, 0, 0⟩

private lemma c_rank3Z6Quad2_vc_smul :
    c_rank3Z6Quad2_vc • inducedCurve rank3Z6Quad2.1 rank3Z6Quad2.2.1
      rank3Z6Quad2.2.2.1 rank3Z6Quad2.2.2.2 = diagQ c_rank3Z6Quad2_A c_rank3Z6Quad2_B := by
  ext <;> simp only [c_rank3Z6Quad2_vc, rank3Z6Quad2_def, diagQ_a₁, diagQ_a₂, diagQ_a₃,
    diagQ_a₄, diagQ_a₆, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, inducedCurve_a₁, inducedCurve_a₂,
    inducedCurve_a₃, inducedCurve_a₄, inducedCurve_a₆, Units.val_inv_eq_inv_val,
    Units.val_mk0] <;> norm_num

private lemma c_rank3Z6Quad2_finrank_le :
    Module.finrank ℤ (diagQ c_rank3Z6Quad2_A c_rank3Z6Quad2_B).toAffine.Point ≤ 3 := by
  refine diag_finrank_le_of_upper_cert c_rank3Z6Quad2_hA c_rank3Z6Quad2_hAB c_rank3Z6Quad2_ps
    c_rank3Z6Quad2_hmono c_rank3Z6Quad2_hpr c_rank3Z6Quad2_hq21 c_rank3Z6Quad2_spec
    [(3, 9), (5, 3), (7, 3), (313, 2)] [(2, 22), (11, 1), (29, 1), (79, 1), (379, 3)] [(13, 1),
      (19, 6), (137, 3), (3659, 1)] (by decide)
    c_rank3Z6Quad2_zeroRules (by decide) c_rank3Z6Quad2_lbitRules (by decide)
    (some (0, [1, 14, 3, 4, 5, 20, 9, 10, 11, 23])) c_rank3Z6Quad2_expectedAll (by decide) (by
      decide) c_rank3Z6Quad2_LIdxs (by decide) ?_
  refine Or.inr fun h0 ↦
    absurd (congrFun h0 ⟨1, by decide⟩) ?_
  rw [diagHom_ptA c_rank3Z6Quad2_hA c_rank3Z6Quad2_hAB _ _ (by decide)]
  decide

private abbrev c_rank3Z6Quad2_ptRaw : List (ℤ × ℤ × ℕ × ℕ) :=
  [
    (40134107019546504000, 5900731939336141272839182488000, 3721, 226981),
      (32774339873101763034917381976735, 738872122171004646125410182301979407090884542820,
      82609321127089, 750833393616514727063),
    (8759213569410216073981231104000, 93081268500416860183717175347445214142169088000,
      18098974895521, 76998269809291139569)]
private abbrev c_rank3Z6Quad2_ptData : Fin 3 → ℤ × ℤ × ℕ × ℕ :=
  arrGetFin c_rank3Z6Quad2_ptRaw.toArray (0, 0, 1, 1) 3

private abbrev c_rank3Z6Quad2_TmatRaw : List (List Bool) :=
  [
    [false, true], [true, true], [false, true], [false, false],
    [false, true]]
private abbrev c_rank3Z6Quad2_Tmat : Fin 5 → Fin 2 → Bool :=
  arrGetFin2 (c_rank3Z6Quad2_TmatRaw.map List.toArray).toArray false 5 2

private abbrev c_rank3Z6Quad2_PmatRaw : List (List Bool) :=
  [
    [false, false, false], [false, false, true], [true, true, false],
    [false, false, true], [true, false, true]]
private abbrev c_rank3Z6Quad2_Pmat : Fin 5 → Fin 3 → Bool :=
  arrGetFin2 (c_rank3Z6Quad2_PmatRaw.map List.toArray).toArray false 5 3

private abbrev c_rank3Z6Quad2_LRaw : List (List Bool) :=
  [
    [true, false, false, true, true], [false, false, true, true, true], [false, false, false,
      true, false]]
private abbrev c_rank3Z6Quad2_L : Fin 3 → Fin 5 → Bool :=
  arrGetFin2 (c_rank3Z6Quad2_LRaw.map List.toArray).toArray false 3 5

private lemma c_rank3Z6Quad2_finrank_ge :
    3 ≤ Module.finrank ℤ (diagQ c_rank3Z6Quad2_A c_rank3Z6Quad2_B).toAffine.Point := by
  have htor :=
    torsion_equiv_of_variableChange_diagQ c_rank3Z6Quad2_vc c_rank3Z6Quad2_vc_smul
      rank3Z6Quad2_torsion
  have hT0 : ∀ m : Fin 5, diagHom c_rank3Z6Quad2_A c_rank3Z6Quad2_B c_rank3Z6Quad2_hA
    c_rank3Z6Quad2_hAB
      (fun j ↦ ((c_rank3Z6Quad2_spec j).1, c_rank3Z6Quad2_ps (c_rank3Z6Quad2_spec j).2))
      (fun j ↦ c_rank3Z6Quad2_hpr (c_rank3Z6Quad2_spec j).2)
      (diagPtA c_rank3Z6Quad2_A c_rank3Z6Quad2_B c_rank3Z6Quad2_hA c_rank3Z6Quad2_hAB) m = b2z
        (c_rank3Z6Quad2_Tmat m 0) := fun m ↦ by
    rw [diagHom_ptA c_rank3Z6Quad2_hA c_rank3Z6Quad2_hAB _ _ (by decide)]
    congr 1; revert m; decide
  have hT1 : ∀ m : Fin 5, diagHom c_rank3Z6Quad2_A c_rank3Z6Quad2_B c_rank3Z6Quad2_hA
    c_rank3Z6Quad2_hAB
      (fun j ↦ ((c_rank3Z6Quad2_spec j).1, c_rank3Z6Quad2_ps (c_rank3Z6Quad2_spec j).2))
      (fun j ↦ c_rank3Z6Quad2_hpr (c_rank3Z6Quad2_spec j).2)
      (diagPtB c_rank3Z6Quad2_A c_rank3Z6Quad2_B c_rank3Z6Quad2_hA c_rank3Z6Quad2_hAB) m = b2z
        (c_rank3Z6Quad2_Tmat m 1) := fun m ↦ by
    rw [diagHom_ptB c_rank3Z6Quad2_hA c_rank3Z6Quad2_hAB _ _ (by decide)]
    congr 1; revert m; decide
  refine diag_finrank_ge_of_ptData c_rank3Z6Quad2_hA c_rank3Z6Quad2_hAB c_rank3Z6Quad2_ps
    c_rank3Z6Quad2_hpr c_rank3Z6Quad2_spec
    (diagPtA c_rank3Z6Quad2_A c_rank3Z6Quad2_B c_rank3Z6Quad2_hA c_rank3Z6Quad2_hAB)
    (diagPtB c_rank3Z6Quad2_A c_rank3Z6Quad2_B c_rank3Z6Quad2_hA c_rank3Z6Quad2_hAB)
      c_rank3Z6Quad2_Tmat
    (diag_tor_vanish_z2z6 c_rank3Z6Quad2_hA c_rank3Z6Quad2_hAB htor) hT0 hT1
    c_rank3Z6Quad2_ptData c_rank3Z6Quad2_Pmat (by decide) c_rank3Z6Quad2_L (by decide) (by decide)

/-- The elliptic curve induced by `rank3Z6Quad2` (`k = -22/13`) has Mordell–Weil rank `3`
  (`arXiv:2105.07293v1`, Section 4). -/
theorem rank3Z6Quad2_finrank :
    Module.finrank ℤ (inducedCurve rank3Z6Quad2.1 rank3Z6Quad2.2.1
      rank3Z6Quad2.2.2.1 rank3Z6Quad2.2.2.2).toAffine.Point = 3 :=
  finrank_eq_of_variableChange_diagQ c_rank3Z6Quad2_vc c_rank3Z6Quad2_vc_smul 3
    (le_antisymm c_rank3Z6Quad2_finrank_le c_rank3Z6Quad2_finrank_ge)


end rank3Z6Quad2_Section

end Papers.arxiv_2105_07293

end
