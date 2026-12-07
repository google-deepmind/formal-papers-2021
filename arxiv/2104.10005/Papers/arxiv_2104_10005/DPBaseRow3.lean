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
# Base Row `ia = 40` Prawitz Certificate Knots (Chunk 3 of 8)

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

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 48 / 200`. -/
private theorem baseKnot_48_cert :
    (21330 : ℤ) ≤ prawitzLBMesh 12 6 3 6 3 2 5 48 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `21330 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 48 / 200`. -/
theorem baseKnot_48_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (48 : ℝ) / 200) :
    (21330 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 12 6 3 6 3 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    21330 48 baseKnot_48_cert hw hw0 (by push_cast; exact hx)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 120 / 200`. -/
private theorem baseKnot_120_cert :
    (13498 : ℤ) ≤ prawitzLBMesh 12 6 3 6 3 2 5 120 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `13498 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 120 / 200`. -/
theorem baseKnot_120_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (120 : ℝ) / 200) :
    (13498 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 12 6 3 6 3 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    13498 120 baseKnot_120_cert hw hw0 (by push_cast; exact hx)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 208 / 200`. -/
private theorem baseKnot_208_cert :
    (6660 : ℤ) ≤ prawitzLBMesh 20 10 5 10 5 3 5 208 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `6660 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 208 / 200`. -/
theorem baseKnot_208_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (208 : ℝ) / 200) :
    (6660 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 20 10 5 10 5 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    6660 208 baseKnot_208_cert hw hw0 (by push_cast; exact hx)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 280 / 200`. -/
private theorem baseKnot_280_cert :
    (3231 : ℤ) ≤ prawitzLBMesh 28 16 8 16 8 4 5 280 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `3231 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 280 / 200`. -/
theorem baseKnot_280_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (280 : ℝ) / 200) :
    (3231 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 28 16 8 16 8 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    3231 280 baseKnot_280_cert hw hw0 (by push_cast; exact hx)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 336 / 200`. -/
private theorem baseKnot_336_cert :
    (1560 : ℤ) ≤ prawitzLBMesh 28 16 8 16 8 4 5 336 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `1560 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 336 / 200`. -/
theorem baseKnot_336_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (336 : ℝ) / 200) :
    (1560 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 28 16 8 16 8 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    1560 336 baseKnot_336_cert hw hw0 (by push_cast; exact hx)

/-- Certified integer Prawitz bound at `a = 1/5`, `x = 420 / 200`. -/
private theorem baseKnot_420_cert :
    (299 : ℤ) ≤ prawitzLBMesh 28 16 8 16 8 4 5 420 200 65536 := by
  decide +kernel

/-- Hypercube tail bound `299 / 65536 ≤ Pr[X > x]` for `w₀ ≤ 1 / 5` and
`x ≤ 420 / 200`. -/
theorem baseKnot_420_le_cubeProb_gt {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / 5) {x : ℝ} (hx : x ≤ (420 : ℝ) / 200) :
    (299 : ℝ) / 65536 ≤ cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  exact baseKnot_of_cert 28 16 8 16 8 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    299 420 baseKnot_420_cert hw hw0 (by push_cast; exact hx)

end Papers.arxiv_2104_10005
