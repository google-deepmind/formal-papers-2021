module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00792.Border
public import Papers.arxiv_2112_00792.MatrixRank
public import Papers.arxiv_2112_00792.TwoRowStraightening
public import Papers.arxiv_2112_00792.NewtonDegeneration
public import Papers.arxiv_2112_00792.SubOperators
public import Papers.arxiv_2112_00792.Straightening
public import Papers.arxiv_2112_00792.ElementaryTransforms
public import Papers.arxiv_2112_00792.RowColTransform
public import Papers.arxiv_2112_00792.DeterminantalIdeal
public import Papers.arxiv_2112_00792.BideterminantReduction
public import Papers.arxiv_2112_00792.LayeredABP
public import Papers.arxiv_2112_00792.DetIMMABP
public import Papers.arxiv_2112_00792.BidetPartials
public import Papers.arxiv_2112_00792.DeterminantalPartials
public import Papers.arxiv_2112_00792.DeterminantalHardness
public import Papers.arxiv_2112_00792.Pfaffian
public import Papers.arxiv_2112_00792.PfaffianMatching
public import Papers.arxiv_2112_00792.PfaffianBlockProd
public import Papers.arxiv_2112_00792.TwoRowPfaffianLHS
public import Papers.arxiv_2112_00792.TwoRowPfaffianRHS
public import Papers.arxiv_2112_00792.TwoRowPfaffian
public import Papers.arxiv_2112_00792.PfaffianStraightening
public import Papers.arxiv_2112_00792.PfaffianCongruence
public import Papers.arxiv_2112_00792.PfaffianTransform
public import Papers.arxiv_2112_00792.PfaffianIdeal
public import Papers.arxiv_2112_00792.PfaffianClowBasics
public import Papers.arxiv_2112_00792.PfaffianClows
public import Papers.arxiv_2112_00792.PfaffianSimpleMatchings
public import Papers.arxiv_2112_00792.PfaffianSimpleClows
public import Papers.arxiv_2112_00792.PfaffianABP
public import Papers.arxiv_2112_00792.PfaffianHardness
public import Papers.arxiv_2112_00792.CircuitCompose
public import Papers.arxiv_2112_00792.LowDepthDetLB
public import Papers.arxiv_2112_00792.LowDepthPIT
public import Papers.arxiv_2112_00792.FormulaPIT
public import Papers.arxiv_2112_00792.IPSGadgets
public import Papers.arxiv_2112_00792.IPS

import Papers.arxiv_2112_00792.Laplace
import Papers.arxiv_2112_00792.BidetDefs
import Papers.arxiv_2112_00792.PartialDerivatives
import Papers.arxiv_2112_00792.FastRectMatMul
import Papers.arxiv_2112_00792.BorderLST
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# Formalization of `arXiv:2112.00792`

Root barrel module for Robert Andrews and Michael A. Forbes,
*Ideals, Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals*
(`arXiv:2112.00792`, DOI `10.1145/3519935.3520025`).

This file imports all 42 submodules of `Papers.arxiv_2112_00792` and records concrete
intended-domain non-vacuity witnesses for the main algebraic objects (determinantal ideals,
Pfaffian ideals, the matrix generator, weak lossless rank condensers, and IPS refutations).
-/

public section

namespace Papers.arxiv_2112_00792

open MvPolynomial
open scoped LaurentSeries

/-! ### Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- Non-vacuity witness for determinantal ideals and the matrix generator: over `ℚ`, the `2 × 2`
determinant `rowMinor ℚ [0, 1] [0, 1]` is a nonzero element of `determinantalIdeal ℚ 2 2 2` and
vanishes under `matrixGenerator 2 2 1 ℚ`. -/
theorem nonvacuity_determinantalIdeal_2x2 :
    let f : MvPolynomial (Fin 2 × Fin 2) ℚ := rowMinor ℚ [(0 : Fin 2), 1] [(0 : Fin 2), 1]
    f ≠ 0 ∧ f ∈ determinantalIdeal ℚ 2 2 2 ∧
      MvPolynomial.aeval (matrixGenerator 2 2 1 ℚ) f = 0 := by
  intro f
  have hne : f ≠ 0 :=
    rowMinor_ne_zero (F := ℚ) (a := [(0 : Fin 2), 1]) (b := [(0 : Fin 2), 1])
      (by decide) (by decide) (by decide)
  have hmem : f ∈ determinantalIdeal ℚ 2 2 2 :=
    rowMinor_mem_determinantalIdeal_of_ge (R := ℚ) [(0 : Fin 2), 1] [(0 : Fin 2), 1] (by decide)
  have hvan : MvPolynomial.aeval (matrixGenerator 2 2 1 ℚ) f = 0 :=
    (aeval_matrixGenerator_eq_zero_iff f).2 hmem
  exact ⟨hne, hmem, hvan⟩

/-- Non-vacuity witness for Pfaffian ideals: over `ℚ`, the `4 × 4` Pfaffian
`pfaffList (genericSkewMatrix ℚ 4) [0, 1, 2, 3]` is a nonzero element of `pfaffianIdeal ℚ 4 2`. -/
theorem nonvacuity_pfaffianIdeal_4x4 :
    let p : MvPolynomial (StrictUpper 4) ℚ :=
      pfaffList (genericSkewMatrix ℚ 4) [(0 : Fin 4), 1, 2, 3]
    p ≠ 0 ∧ p ∈ pfaffianIdeal ℚ 4 2 := by
  intro p
  have hmem : p ∈ pfaffianIdeal ℚ 4 2 :=
    Ideal.subset_span ⟨[(0 : Fin 4), 1, 2, 3], rfl, rfl⟩
  have hne : p ≠ 0 := by
    intro h0
    have hcanon : p = pfaffMonomial ℚ (canonTab 4 [4]) := by
      have htab : canonTab 4 [4] = [[(0 : Fin 4), 1, 2, 3]] := by decide
      rw [htab]
      simp [p, pfaffMonomial_def]
    have hev := congrArg (sympDiagEval ℚ 4) h0
    rw [hcanon, map_zero,
      sympDiagEval_canonPfaffMonomial (by decide) (by decide)] at hev
    have hco := congrArg (fun q : MvPolynomial (Fin (4 / 2)) ℚ =>
      q.coeff (conjVec (4 / 2) ([4].map (· / 2)))) hev
    simp at hco
  exact ⟨hne, hmem⟩

/-- Non-vacuity witness for weak lossless rank condensers and the two-sided rank characterization:
over `ℚ`, `E = {![![1, 1]], ![![1, 2]], ![![1, 3]]}` is a weak `(1, 1)`-lossless rank condenser
of size `3`, and `ips_ub ℚ 2` produces a concrete IPS refutation of `{det_2(X) = 0, X Y - I_2 = 0}`
computed by an exact `det_2`-oracle circuit of size `≤ 9` and product-depth `≤ 1`. -/
theorem nonvacuity_rankCondenser_and_ips :
    (∃ E : Finset (Matrix (Fin 1) (Fin 2) ℚ),
      IsWeakLosslessRankCondenser 1 1 E ∧ 3 ≤ E.card) ∧
    (∃ (Φ : SPOracleCircuit ℚ⸨X⸩ (2 * (2 * 2) + (1 + 2 * 2)) (2 * 2)),
      Φ.size ≤ 9 ∧ Φ.productDepth ≤ 1) := by
  refine ⟨?_, ?_⟩
  · have h := rankCondenser_determinant_oneSided_counterexample
    exact ⟨{![![1, 1]], ![![1, 2]], ![![1, 3]]}, h.1, h.2.1⟩
  · obtain ⟨_, ⟨Φ, hsz, hdp, _⟩, _⟩ := ips_ub ℚ 2
    exact ⟨Φ, hsz, hdp⟩

end Papers.arxiv_2112_00792
