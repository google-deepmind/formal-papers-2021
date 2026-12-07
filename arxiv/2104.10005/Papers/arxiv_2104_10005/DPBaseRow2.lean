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
# Base Row `ia = 40` Prawitz Certificate Knots (Chunk 2 of 8)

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

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 132 / 200`. -/
private theorem baseKnot_132_cert :
    (12426 : ℤ) ≤ prawitzLBMesh 20 10 5 10 5 3 5 132 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `12426 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 132 / 200`. -/
theorem baseKnot_132_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (132 : ℝ) / 200) :
    (12426 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 20 10 5 10 5 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    12426 132 baseKnot_132_cert hw hw0 (by push_cast; exact hx)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 216 / 200`. -/
private theorem baseKnot_216_cert :
    (6160 : ℤ) ≤ prawitzLBMesh 20 10 5 10 5 3 5 216 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `6160 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 216 / 200`. -/
theorem baseKnot_216_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (216 : ℝ) / 200) :
    (6160 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 20 10 5 10 5 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    6160 216 baseKnot_216_cert hw hw0 (by push_cast; exact hx)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 284 / 200`. -/
private theorem baseKnot_284_cert :
    (3079 : ℤ) ≤ prawitzLBMesh 28 16 8 16 8 4 5 284 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `3079 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 284 / 200`. -/
theorem baseKnot_284_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (284 : ℝ) / 200) :
    (3079 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 28 16 8 16 8 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    3079 284 baseKnot_284_cert hw hw0 (by push_cast; exact hx)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 344 / 200`. -/
private theorem baseKnot_344_cert :
    (1388 : ℤ) ≤ prawitzLBMesh 28 16 8 16 8 4 5 344 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `1388 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 344 / 200`. -/
theorem baseKnot_344_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (344 : ℝ) / 200) :
    (1388 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 28 16 8 16 8 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    1388 344 baseKnot_344_cert hw hw0 (by push_cast; exact hx)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 432 / 200`. -/
private theorem baseKnot_432_cert :
    (202 : ℤ) ≤ prawitzLBMesh 28 16 8 16 8 4 5 432 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `202 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 432 / 200`. -/
theorem baseKnot_432_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (432 : ℝ) / 200) :
    (202 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 28 16 8 16 8 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    202 432 baseKnot_432_cert hw hw0 (by push_cast; exact hx)

end Papers.arxiv_2104_10005
