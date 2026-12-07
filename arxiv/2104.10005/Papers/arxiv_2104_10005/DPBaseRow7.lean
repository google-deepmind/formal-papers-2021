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
public import Papers.arxiv_2104_10005.PrawitzSound

/-!
# Base Row `ia = 40` Prawitz Certificate Knots (Chunk 7 of 8)

This module certifies a balanced subset of the 46 Prawitz interval-arithmetic knot bounds at
`a = 1 / 5` (`ia = 40`) via `decide +kernel` and bridges them directly to hypercube tail
probabilities via `prawitzLBMesh_le_cubeProb_gt`.
-/

public section

namespace Papers.arxiv_2104_10005

/-- Shared hypercube tail-bound bridge from any certified integer Prawitz mesh lower bound. -/
private theorem baseKnot_of_cert
    (n1a n1b n1c n2a n2b n2c : ℕ)
    (hn1a : 0 < n1a) (hn1b : 0 < n1b) (hn1c : 0 < n1c)
    (hn2a : 0 < n2a) (hn2b : 0 < n2b) (hn2c : 0 < n2c)
    (rhs xNum : ℤ)
    (hcert : rhs ≤ prawitzLBMesh n1a n1b n1c n2a n2b n2c 5 xNum 200 65536)
    {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (xNum : ℝ) / 200) :
    (rhs : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  have hcertR : ((rhs : ℝ) / 65536) ≤
      ((prawitzLBMesh n1a n1b n1c n2a n2b n2c 5 xNum 200 65536 : ℤ) : ℝ) / 65536 := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcert) (by norm_num)
  have hmesh := prawitzLBMesh_le_cubeProb_gt
    hn1a hn1b hn1c hn2a hn2b hn2c
    hw (aInv := 5) (by norm_num) (by simpa using hw0)
    (xNum := xNum) (xDen := 200) (by norm_num) (x := x) hx
    (scaleOut := 65536) (by norm_num)
  exact le_trans hcertR (by simpa using hmesh)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 0 / 200`. -/
private theorem baseKnot_0_cert :
    (27427 : ℤ) ≤ prawitzLBMesh 12 6 3 6 3 2 5 0 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `27427 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 0 / 200`. -/
theorem baseKnot_0_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (0 : ℝ) / 200) :
    (27427 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 12 6 3 6 3 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    27427 0 baseKnot_0_cert hw hw0 (by push_cast; exact hx)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 72 / 200`. -/
private theorem baseKnot_72_cert :
    (18649 : ℤ) ≤ prawitzLBMesh 12 6 3 6 3 2 5 72 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `18649 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 72 / 200`. -/
theorem baseKnot_72_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (72 : ℝ) / 200) :
    (18649 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 12 6 3 6 3 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    18649 72 baseKnot_72_cert hw hw0 (by push_cast; exact hx)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 168 / 200`. -/
private theorem baseKnot_168_cert :
    (9411 : ℤ) ≤ prawitzLBMesh 20 10 5 10 5 3 5 168 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `9411 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 168 / 200`. -/
theorem baseKnot_168_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (168 : ℝ) / 200) :
    (9411 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 20 10 5 10 5 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    9411 168 baseKnot_168_cert hw hw0 (by push_cast; exact hx)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 248 / 200`. -/
private theorem baseKnot_248_cert :
    (4545 : ℤ) ≤ prawitzLBMesh 28 16 8 16 8 4 5 248 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `4545 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 248 / 200`. -/
theorem baseKnot_248_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (248 : ℝ) / 200) :
    (4545 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 28 16 8 16 8 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    4545 248 baseKnot_248_cert hw hw0 (by push_cast; exact hx)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 304 / 200`. -/
private theorem baseKnot_304_cert :
    (2396 : ℤ) ≤ prawitzLBMesh 28 16 8 16 8 4 5 304 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `2396 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 304 / 200`. -/
theorem baseKnot_304_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (304 : ℝ) / 200) :
    (2396 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 28 16 8 16 8 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    2396 304 baseKnot_304_cert hw hw0 (by push_cast; exact hx)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 372 / 200`. -/
private theorem baseKnot_372_cert :
    (887 : ℤ) ≤ prawitzLBMesh 28 16 8 16 8 4 5 372 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `887 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 372 / 200`. -/
theorem baseKnot_372_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (372 : ℝ) / 200) :
    (887 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 28 16 8 16 8 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    887 372 baseKnot_372_cert hw hw0 (by push_cast; exact hx)

end Papers.arxiv_2104_10005
