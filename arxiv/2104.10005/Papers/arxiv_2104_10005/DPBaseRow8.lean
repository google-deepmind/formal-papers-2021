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
# Base Row `ia = 40` Prawitz Certificate Knots (Chunk 8 of 8)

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

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 60 / 200`. -/
private theorem baseKnot_60_cert :
    (20039 : ℤ) ≤ prawitzLBMesh 12 6 3 6 3 2 5 60 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `20039 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 60 / 200`. -/
theorem baseKnot_60_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (60 : ℝ) / 200) :
    (20039 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 12 6 3 6 3 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    20039 60 baseKnot_60_cert hw hw0 (by push_cast; exact hx)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 156 / 200`. -/
private theorem baseKnot_156_cert :
    (10458 : ℤ) ≤ prawitzLBMesh 20 10 5 10 5 3 5 156 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `10458 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 156 / 200`. -/
theorem baseKnot_156_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (156 : ℝ) / 200) :
    (10458 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 20 10 5 10 5 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    10458 156 baseKnot_156_cert hw hw0 (by push_cast; exact hx)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 232 / 200`. -/
private theorem baseKnot_232_cert :
    (5329 : ℤ) ≤ prawitzLBMesh 20 10 5 10 5 3 5 232 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `5329 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 232 / 200`. -/
theorem baseKnot_232_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (232 : ℝ) / 200) :
    (5329 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 20 10 5 10 5 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    5329 232 baseKnot_232_cert hw hw0 (by push_cast; exact hx)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 240 / 200`. -/
private theorem baseKnot_240_cert :
    (4927 : ℤ) ≤ prawitzLBMesh 20 10 5 10 5 3 5 240 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `4927 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 240 / 200`. -/
theorem baseKnot_240_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (240 : ℝ) / 200) :
    (4927 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 20 10 5 10 5 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    4927 240 baseKnot_240_cert hw hw0 (by push_cast; exact hx)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 296 / 200`. -/
private theorem baseKnot_296_cert :
    (2641 : ℤ) ≤ prawitzLBMesh 28 16 8 16 8 4 5 296 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `2641 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 296 / 200`. -/
theorem baseKnot_296_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (296 : ℝ) / 200) :
    (2641 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 28 16 8 16 8 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    2641 296 baseKnot_296_cert hw hw0 (by push_cast; exact hx)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 360 / 200`. -/
private theorem baseKnot_360_cert :
    (1098 : ℤ) ≤ prawitzLBMesh 28 16 8 16 8 4 5 360 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `1098 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 360 / 200`. -/
theorem baseKnot_360_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (360 : ℝ) / 200) :
    (1098 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 28 16 8 16 8 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    1098 360 baseKnot_360_cert hw hw0 (by push_cast; exact hx)

end Papers.arxiv_2104_10005
