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

public import Papers.arxiv_2104_10005.DPTableEval

/-!
# Certified DP Table Post-Fixed-Point Check: Rows `161..199` and Boundary Checks

Kernel-verified monotonicity and DP post-fixed-point inequalities for certificate rows
`ia ∈ [161, 199]`, together with row-`40` column antitonicity and the row-`199` head bound
`dpNat 199 0 ≤ 16384`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2104_10005

/-- Kernel-checked DP verification for rows `161..199`. -/
theorem checkRows_161_199_eq_true : checkRowsRange 161 199 = true := by
  decide +kernel

/-- Sound row dominance, column antitonicity, and DP post-fixed-point step for all rows
`ia ∈ [161, 199]` and columns `k < 445`. -/
theorem dpCheck_161_199 :
    ∀ ia k, 161 ≤ ia → ia ≤ 199 → k < 445 →
      dpNat ia k ≤ dpNat (ia - 1) k ∧
      (k + 1 < 445 → dpNat ia (k + 1) ≤ dpNat ia k) ∧
      ∃ ia' : Nat, ∃ km : Int, ∃ kp : Nat,
        40 ≤ ia' ∧ ia' ≤ 200 ∧
        (ia' = 200 ∨ 40000 * ia * ia ≤ ia' * ia' * (40000 - ia * ia)) ∧
        40000 * (k + ia) * (k + ia) ≤ kp * kp * (40000 - ia * ia) ∧
        (if k ≤ ia - 1 then km = -1
         else 0 ≤ km ∧
           40000 * (k - (ia - 1)) * (k - (ia - 1)) ≤
             km.toNat * km.toNat * (40000 - (ia - 1) * (ia - 1)) ∧
           40000 * (k - ia) * (k - ia) ≤ km.toNat * km.toNat * (40000 - ia * ia)) ∧
        2 * dpNat ia k ≤ evalT ia' km + evalT ia' kp :=
  checkRowsRange_sound (by decide) checkRows_161_199_eq_true

/-- Kernel-checked column antitonicity of base row `ia = 40`. -/
theorem checkAntitone_row40_eq_true : checkAntitone (dpRowList 40) = true := by
  decide +kernel

/-- Base row `ia = 40` is non-increasing in the column index `k`. -/
theorem dpNat_40_antitone (k : Nat) : dpNat 40 (k + 1) ≤ dpNat 40 k :=
  checkAntitone_dpRowList_sound checkAntitone_row40_eq_true k

/-- Upper bound `dpNat 199 0 ≤ 16384` (`= 1 / 4 * 65536`) used for the `ia = 200` step. -/
theorem dpNat_199_0_le : dpNat 199 0 ≤ 16384 := by
  decide +kernel

end Papers.arxiv_2104_10005
