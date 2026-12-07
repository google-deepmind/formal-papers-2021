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
# Base Row `ia = 40` Prawitz Certificate Knots (Chunk 4 of 8)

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

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 36 / 200`. -/
private theorem baseKnot_36_cert :
    (22864 : ℤ) ≤ prawitzLBMesh 12 6 3 6 3 2 5 36 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `22864 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 36 / 200`. -/
theorem baseKnot_36_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (36 : ℝ) / 200) :
    (22864 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 12 6 3 6 3 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    22864 36 baseKnot_36_cert hw hw0 (by push_cast; exact hx)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 108 / 200`. -/
private theorem baseKnot_108_cert :
    (14772 : ℤ) ≤ prawitzLBMesh 12 6 3 6 3 2 5 108 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `14772 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 108 / 200`. -/
theorem baseKnot_108_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (108 : ℝ) / 200) :
    (14772 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 12 6 3 6 3 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    14772 108 baseKnot_108_cert hw hw0 (by push_cast; exact hx)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 200 / 200`. -/
private theorem baseKnot_200_cert :
    (7214 : ℤ) ≤ prawitzLBMesh 20 10 5 10 5 3 5 200 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `7214 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 200 / 200`. -/
theorem baseKnot_200_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (200 : ℝ) / 200) :
    (7214 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 20 10 5 10 5 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    7214 200 baseKnot_200_cert hw hw0 (by push_cast; exact hx)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 272 / 200`. -/
private theorem baseKnot_272_cert :
    (3528 : ℤ) ≤ prawitzLBMesh 28 16 8 16 8 4 5 272 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `3528 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 272 / 200`. -/
theorem baseKnot_272_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (272 : ℝ) / 200) :
    (3528 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 28 16 8 16 8 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    3528 272 baseKnot_272_cert hw hw0 (by push_cast; exact hx)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 328 / 200`. -/
private theorem baseKnot_328_cert :
    (1762 : ℤ) ≤ prawitzLBMesh 28 16 8 16 8 4 5 328 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `1762 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 328 / 200`. -/
theorem baseKnot_328_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (328 : ℝ) / 200) :
    (1762 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 28 16 8 16 8 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    1762 328 baseKnot_328_cert hw hw0 (by push_cast; exact hx)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 408 / 200`. -/
private theorem baseKnot_408_cert :
    (426 : ℤ) ≤ prawitzLBMesh 28 16 8 16 8 4 5 408 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `426 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 408 / 200`. -/
theorem baseKnot_408_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (408 : ℝ) / 200) :
    (426 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 28 16 8 16 8 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    426 408 baseKnot_408_cert hw hw0 (by push_cast; exact hx)

end Papers.arxiv_2104_10005
