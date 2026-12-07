module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yadollah AryaNejad, Nishteman Zandi, "2D
   viscoelastic equation from the perspective of Lie groups", arXiv:2110.06849 (v2),
   https://arxiv.org/abs/2110.06849. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Lie.EuclideanLie.OptimalSystem
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Symmetry Algebra and Optimal One-Dimensional System for the 2D Viscoelastic Equation

Formalization in Lean 4 under standard Lean axioms of the five-dimensional Lie point symmetry
algebra, adjoint action, and classification of one-dimensional subalgebras from Yadollah AryaNejad
and Nishteman Zandi, *2D viscoelastic equation from the perspective of Lie groups*
(`arXiv:2110.06849v2`, `ViscoelasticEQ.tex`, Sections 2–3, lines 186–360):

1. **Symmetry Lie algebra (`Papers.arxiv_2110_06849.SymmetryAlg`)**: canonical realization
   `LieAlgebra.Euclidean (Fin 2) ℝ × (Fin 2 → ℝ)` with generators `algX1`–`algX5`, exact Table 1
   brackets (`lie_algX1_algX1`–`lie_algX5_algX5`), ordered basis `basisAlg`,
   `finrank_symmetryAlg`, and two-dimensional center `center_symmetryAlg_eq_span`.
2. **Adjoint flows and inner automorphisms (`Papers.arxiv_2110_06849.innerAutSet`)**:
   one-parameter flows `adFlowX1`–`adFlowX5` (`exp (-s ad(Xₖ))`) with `s = 0` derivatives
   `hasDerivAt_adFlowX1_zero`, `hasDerivAt_adFlowX2_zero`, `hasDerivAt_adFlowX4_zero`, all 25
   Table 2 action identities (`adFlowX1_algX1`–`adFlowX5_algX5`), and
   `isAutSubgroup_innerAutSet`.
3. **Matrices, reduction formulas, and Section 3 errata**: exact basis matrices
   `toMatrix_adFlowX1`, `toMatrix_adFlowX2`, `toMatrix_adFlowX4`, repaired elimination
   `adFlowX1_adFlowX2_elim_of_ne_zero` with uniqueness (`repr_adFlowX1_adFlowX2_eq_zero_iff`) and
   `adFlowX4_neg_arctan_repr_zero`, plus counterexamples to printed Table 2 entries, matrices,
   and parameter formulas.
4. **Repaired optimal system**: `repairedOptimalVectors` and `repairedOptimalSubalgebras` proved
   optimal via `isOptimalOneDimSystem_repairedOptimalVectors` and
   `isOptimalSubalgebraSystem_repairedOptimalSubalgebras`, completeness of
   `unrestrictedOptimalVectors` with redundancy via `adFlowX4_pi_algX1_add_algX3`, and refutations
   of `printedOptimalVectors` and `intendedOptimalVectors`.

## Main declarations

* `Papers.arxiv_2110_06849.SymmetryAlg`, `Papers.arxiv_2110_06849.algX1`–`algX5`,
  `Papers.arxiv_2110_06849.basisAlg`, `Papers.arxiv_2110_06849.finrank_symmetryAlg`,
  `Papers.arxiv_2110_06849.center_symmetryAlg_eq_span`.
* `Papers.arxiv_2110_06849.lie_algX1_algX4`, `Papers.arxiv_2110_06849.lie_algX2_algX4`,
  `Papers.arxiv_2110_06849.lie_algX4_algX1`, `Papers.arxiv_2110_06849.lie_algX4_algX2`.
* `Papers.arxiv_2110_06849.adFlowX1`–`adFlowX5`,
  `Papers.arxiv_2110_06849.hasDerivAt_adFlowX1_zero`,
  `Papers.arxiv_2110_06849.hasDerivAt_adFlowX2_zero`,
  `Papers.arxiv_2110_06849.hasDerivAt_adFlowX4_zero`, `Papers.arxiv_2110_06849.innerAutSet`,
  `Papers.arxiv_2110_06849.isAutSubgroup_innerAutSet`.
* `Papers.arxiv_2110_06849.toMatrix_adFlowX1`, `Papers.arxiv_2110_06849.toMatrix_adFlowX2`,
  `Papers.arxiv_2110_06849.toMatrix_adFlowX4`, `Papers.arxiv_2110_06849.printedMat1`,
  `Papers.arxiv_2110_06849.printedMat2`, `Papers.arxiv_2110_06849.printedMat4`,
  `Papers.arxiv_2110_06849.adFlowX1_adFlowX2_elim_of_ne_zero`,
  `Papers.arxiv_2110_06849.repr_adFlowX1_adFlowX2_eq_zero_iff`,
  `Papers.arxiv_2110_06849.adFlowX4_neg_arctan_repr_zero`.
* `Papers.arxiv_2110_06849.repairedOptimalVectors`,
  `Papers.arxiv_2110_06849.repairedOptimalSubalgebras`,
  `Papers.arxiv_2110_06849.isOptimalOneDimSystem_repairedOptimalVectors`,
  `Papers.arxiv_2110_06849.isOptimalSubalgebraSystem_repairedOptimalSubalgebras`,
  `Papers.arxiv_2110_06849.unrestrictedOptimalVectors`,
  `Papers.arxiv_2110_06849.adFlowX4_pi_algX1_add_algX3`,
  `Papers.arxiv_2110_06849.not_isOptimalOneDimSystem_unrestrictedOptimalVectors`,
  `Papers.arxiv_2110_06849.printedOptimalVectors`,
  `Papers.arxiv_2110_06849.intendedOptimalVectors`,
  `Papers.arxiv_2110_06849.adFlowX4_pi_div_two_algX2`.

## Source correspondence

* `ViscoelasticEQ.tex` (`arXiv:2110.06849v2`), Section 2, Table 1 & `\label{cor2}` (lines 186–220):
  `SymmetryAlg`, `algX1`–`algX5`, `basisAlg`, `finrank_symmetryAlg`, `lie_algX1_algX1`–
  `lie_algX5_algX5`.
* `ViscoelasticEQ.tex`, Section 3, Eq. (6), Table 2 & center (lines 244–304):
  `center_symmetryAlg_eq_span`, `adFlowX1`–`adFlowX5`, `hasDerivAt_adFlowX1_zero`,
  `hasDerivAt_adFlowX2_zero`, `hasDerivAt_adFlowX4_zero`, `innerAutSet`,
  `isAutSubgroup_innerAutSet`, `adFlowX1_algX1`–`adFlowX5_algX5`.
* `ViscoelasticEQ.tex`, Section 3 proof, matrices `M_1^s`, `M_2^s`, `M_4^s` and parameter formulas
  (lines 304–359): `toMatrix_adFlowX1`, `toMatrix_adFlowX2`, `toMatrix_adFlowX4`,
  `adFlowX1_adFlowX2_elim_of_ne_zero`, `repr_adFlowX1_adFlowX2_eq_zero_iff`,
  `adFlowX4_neg_arctan_repr_zero`.
* `ViscoelasticEQ.tex`, Section 3, `\label{sub}` (lines 255–267 & 347–359):
  `repairedOptimalVectors`, `repairedOptimalSubalgebras`,
  `isOptimalOneDimSystem_repairedOptimalVectors`,
  `isOptimalSubalgebraSystem_repairedOptimalSubalgebras`, `unrestrictedOptimalVectors`,
  `printedOptimalVectors`, `intendedOptimalVectors`.

## Formalization Notes

Five discrepancies in Section 3 of `ViscoelasticEQ.tex` (`arXiv:2110.06849v2`) are formally refuted
and repaired:
1. Table 2 printed row `X₁` writes `X₂ - s X₄` and `X₄` instead of `X₂` and `X₄ + s X₂`
   (`adFlowX1_algX2_ne_printed`, `adFlowX1_algX4_ne_printed`); row `X₂` writes `X₁ + s X₄` and
   `X₄` instead of `X₁` and `X₄ - s X₁` (`adFlowX2_algX1_ne_printed`, `adFlowX2_algX4_ne_printed`).
2. Proof matrices `M₁^s` and `M₂^s` negate `(1, 3)` and `(0, 3)` relative to `toMatrix` (and
   transpose and negate them relative to row-vector convention `(toMatrix _)ᵀ`), differing from
   both (`toMatrix_adFlowX1_ne_printedMat1`, `toMatrix_adFlowX1_transpose_ne_printedMat1`,
   `toMatrix_adFlowX2_ne_printedMat2`, `toMatrix_adFlowX2_transpose_ne_printedMat2`), while `M₄^s`
   equals `(toMatrix (adFlowX4 s))ᵀ` (`toMatrix_adFlowX4_eq_transpose_printedMat4`).
3. Proof parameters `s₂ = -(a₄ / a₁)` and `s₁ = a₄ / a₂` invert the ratio and sign needed to
   clear `a₁, a₂` even when `a₁, a₂, a₄` are all nonzero
   (`adFlowX1_adFlowX2_printedParam_nonzero_counterexample`); eliminating `a₁, a₂` when `a₄ ≠ 0`
   uniquely requires `s₂ = a₁ / a₄` and `s₁ = -a₂ / a₄` (`repr_adFlowX1_adFlowX2_eq_zero_iff`).
4. Printed `\label{sub}` writes `X₃ + c₁ X₃ + c₂ X₅` in branch 2, which contains `0` at
   `c₁ = -1, c₂ = 0` (`zero_mem_printedOptimalVectors`), overlaps branch 4 `X₃ + c₁ X₅`
   (`printedOptimalVectors_branch2_overlap_branch4`), and includes collinear `X₅, 2 X₅`, while
   branch 4 alone omits `X₅` (`not_exists_conjugate_branch4_algX5`).
5. Replacing branch 2's `X₃` with the proof's intended `X₂` gives `intendedOptimalVectors`, which
   still omits `X₅` (`not_exists_conjugate_intendedOptimalVectors_algX5`), duplicates `X₁` via
   `adFlowX4_pi_div_two_algX2`, and duplicates `X₁ + X₃` with `X₁ - X₃` via
   `adFlowX4_pi_algX1_add_algX3`; restricting branch 2 to `c₁ > 0 ∨ (c₁ = 0 ∧ 0 ≤ c₂)` and adding
   branch 4 `X₅` yields `repairedOptimalVectors`.
-/

@[expose] public section

namespace Papers.arxiv_2110_06849

open Matrix PaperLib

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Symmetry Lie algebra, generators, Table 1, basis, and center -/

/-- The five-dimensional Lie point symmetry algebra of the 2D viscoelastic equation,
realized as `LieAlgebra.Euclidean (Fin 2) ℝ × (Fin 2 → ℝ)`. -/
abbrev SymmetryAlg : Type := LieAlgebra.Euclidean (Fin 2) ℝ × (Fin 2 → ℝ)

private theorem pi_lie_eq_zero (x y : Fin 2 → ℝ) : ⁅x, y⁆ = 0 := by
  ext i
  change x i * y i - y i * x i = 0
  ring

/-- Spatial translation generator `X₁ = ∂ₓ`. -/
def algX1 : SymmetryAlg := (LieAlgebra.Euclidean.p0 ℝ, (0 : Fin 2 → ℝ))

/-- Spatial translation generator `X₂ = ∂_y`. -/
def algX2 : SymmetryAlg := (LieAlgebra.Euclidean.p1 ℝ, (0 : Fin 2 → ℝ))

/-- Time translation generator `X₃ = ∂_t`. -/
def algX3 : SymmetryAlg := ((0 : LieAlgebra.Euclidean (Fin 2) ℝ), ![1, 0])

/-- Planar rotation generator `X₄ = y ∂ₓ - x ∂_y`. -/
def algX4 : SymmetryAlg := (-LieAlgebra.Euclidean.rotGen ℝ, (0 : Fin 2 → ℝ))

/-- Dependent-variable scaling generator `X₅ = u ∂_u + f ∂_f`. -/
def algX5 : SymmetryAlg := ((0 : LieAlgebra.Euclidean (Fin 2) ℝ), ![0, 1])

@[simp] theorem algX1_fst : algX1.1 = LieAlgebra.Euclidean.p0 ℝ := rfl
@[simp] theorem algX1_snd : algX1.2 = 0 := rfl
@[simp] theorem algX2_fst : algX2.1 = LieAlgebra.Euclidean.p1 ℝ := rfl
@[simp] theorem algX2_snd : algX2.2 = 0 := rfl
@[simp] theorem algX3_fst : algX3.1 = 0 := rfl
@[simp] theorem algX3_snd : algX3.2 = ![1, 0] := rfl
@[simp] theorem algX4_fst : algX4.1 = -LieAlgebra.Euclidean.rotGen ℝ := rfl
@[simp] theorem algX4_snd : algX4.2 = 0 := rfl
@[simp] theorem algX5_fst : algX5.1 = 0 := rfl
@[simp] theorem algX5_snd : algX5.2 = ![0, 1] := rfl

private theorem lie_prod_eq_zero_of_fst {a b : SymmetryAlg}
    (h1 : ⁅a.1, b.1⁆ = 0) : ⁅a, b⁆ = 0 :=
  Prod.ext h1 (pi_lie_eq_zero a.2 b.2)

/-- Bracket `[X₁, X₄] = -X₂`. -/
theorem lie_algX1_algX4 : ⁅algX1, algX4⁆ = -algX2 :=
  Prod.ext (by
    change ⁅LieAlgebra.Euclidean.p0 ℝ, -LieAlgebra.Euclidean.rotGen ℝ⁆ =
      -LieAlgebra.Euclidean.p1 ℝ
    rw [lie_neg, LieAlgebra.Euclidean.lie_p0_rotGen]) (by simp)

/-- Bracket `[X₂, X₄] = X₁`. -/
theorem lie_algX2_algX4 : ⁅algX2, algX4⁆ = algX1 :=
  Prod.ext (by
    change ⁅LieAlgebra.Euclidean.p1 ℝ, -LieAlgebra.Euclidean.rotGen ℝ⁆ =
      LieAlgebra.Euclidean.p0 ℝ
    rw [lie_neg, LieAlgebra.Euclidean.lie_p1_rotGen, neg_neg]) (by simp)

/-- Bracket `[X₄, X₁] = X₂`. -/
theorem lie_algX4_algX1 : ⁅algX4, algX1⁆ = algX2 := by
  rw [← lie_skew, lie_algX1_algX4, neg_neg]

/-- Bracket `[X₄, X₂] = -X₁`. -/
theorem lie_algX4_algX2 : ⁅algX4, algX2⁆ = -algX1 := by
  rw [← lie_skew, lie_algX2_algX4]

/-- Self-bracket `[X₁, X₁] = 0`. -/
theorem lie_algX1_algX1 : ⁅algX1, algX1⁆ = 0 := lie_self _
/-- Bracket `[X₁, X₂] = 0`. -/
theorem lie_algX1_algX2 : ⁅algX1, algX2⁆ = 0 :=
  lie_prod_eq_zero_of_fst (LieAlgebra.Euclidean.lie_p0_p1 ℝ)
/-- Bracket `[X₁, X₃] = 0`. -/
theorem lie_algX1_algX3 : ⁅algX1, algX3⁆ = 0 := lie_prod_eq_zero_of_fst (by simp)
/-- Bracket `[X₁, X₅] = 0`. -/
theorem lie_algX1_algX5 : ⁅algX1, algX5⁆ = 0 := lie_prod_eq_zero_of_fst (by simp)
/-- Bracket `[X₂, X₁] = 0`. -/
theorem lie_algX2_algX1 : ⁅algX2, algX1⁆ = 0 := by rw [← lie_skew, lie_algX1_algX2, neg_zero]
/-- Self-bracket `[X₂, X₂] = 0`. -/
theorem lie_algX2_algX2 : ⁅algX2, algX2⁆ = 0 := lie_self _
/-- Bracket `[X₂, X₃] = 0`. -/
theorem lie_algX2_algX3 : ⁅algX2, algX3⁆ = 0 := lie_prod_eq_zero_of_fst (by simp)
/-- Bracket `[X₂, X₅] = 0`. -/
theorem lie_algX2_algX5 : ⁅algX2, algX5⁆ = 0 := lie_prod_eq_zero_of_fst (by simp)
/-- Bracket `[X₃, X₁] = 0`. -/
theorem lie_algX3_algX1 : ⁅algX3, algX1⁆ = 0 := by rw [← lie_skew, lie_algX1_algX3, neg_zero]
/-- Bracket `[X₃, X₂] = 0`. -/
theorem lie_algX3_algX2 : ⁅algX3, algX2⁆ = 0 := by rw [← lie_skew, lie_algX2_algX3, neg_zero]
/-- Self-bracket `[X₃, X₃] = 0`. -/
theorem lie_algX3_algX3 : ⁅algX3, algX3⁆ = 0 := lie_self _
/-- Bracket `[X₃, X₄] = 0`. -/
theorem lie_algX3_algX4 : ⁅algX3, algX4⁆ = 0 := lie_prod_eq_zero_of_fst (by simp)
/-- Bracket `[X₃, X₅] = 0`. -/
theorem lie_algX3_algX5 : ⁅algX3, algX5⁆ = 0 := lie_prod_eq_zero_of_fst (by simp)
/-- Bracket `[X₄, X₃] = 0`. -/
theorem lie_algX4_algX3 : ⁅algX4, algX3⁆ = 0 := by rw [← lie_skew, lie_algX3_algX4, neg_zero]
/-- Self-bracket `[X₄, X₄] = 0`. -/
theorem lie_algX4_algX4 : ⁅algX4, algX4⁆ = 0 := lie_self _
/-- Bracket `[X₄, X₅] = 0`. -/
theorem lie_algX4_algX5 : ⁅algX4, algX5⁆ = 0 := lie_prod_eq_zero_of_fst (by simp)
/-- Bracket `[X₅, X₁] = 0`. -/
theorem lie_algX5_algX1 : ⁅algX5, algX1⁆ = 0 := by rw [← lie_skew, lie_algX1_algX5, neg_zero]
/-- Bracket `[X₅, X₂] = 0`. -/
theorem lie_algX5_algX2 : ⁅algX5, algX2⁆ = 0 := by rw [← lie_skew, lie_algX2_algX5, neg_zero]
/-- Bracket `[X₅, X₃] = 0`. -/
theorem lie_algX5_algX3 : ⁅algX5, algX3⁆ = 0 := by rw [← lie_skew, lie_algX3_algX5, neg_zero]
/-- Bracket `[X₅, X₄] = 0`. -/
theorem lie_algX5_algX4 : ⁅algX5, algX4⁆ = 0 := by rw [← lie_skew, lie_algX4_algX5, neg_zero]
/-- Self-bracket `[X₅, X₅] = 0`. -/
theorem lie_algX5_algX5 : ⁅algX5, algX5⁆ = 0 := lie_self _

/-- Coordinate linear equivalence `SymmetryAlg ≃ₗ[ℝ] (Fin 5 → ℝ)` in the ordered basis
`(algX1, algX2, algX3, algX4, algX5)`. -/
def toFin5Equiv : SymmetryAlg ≃ₗ[ℝ] (Fin 5 → ℝ) where
  toFun x := ![x.1.left 0, x.1.left 1, x.2 0, -(x.1.right.1 0 1), x.2 1]
  invFun c := (⟨![c 0, c 1], LieAlgebra.Euclidean.so2Equiv ℝ (-c 3)⟩, ![c 2, c 4])
  left_inv x := by
    refine Prod.ext ?_ (by ext i; fin_cases i <;> simp)
    ext1
    · ext i; fin_cases i <;> simp
    · simpa using (LieAlgebra.Euclidean.so2Equiv ℝ).apply_symm_apply x.1.right
  right_inv c := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' a x := by ext i; fin_cases i <;> simp

@[simp]
theorem toFin5Equiv_apply (x : SymmetryAlg) :
    toFin5Equiv x = ![x.1.left 0, x.1.left 1, x.2 0, -(x.1.right.1 0 1), x.2 1] := rfl

@[simp]
theorem toFin5Equiv_symm_apply (c : Fin 5 → ℝ) :
    toFin5Equiv.symm c = (⟨![c 0, c 1], LieAlgebra.Euclidean.so2Equiv ℝ (-c 3)⟩, ![c 2, c 4]) :=
  rfl

/-- Canonical ordered `ℝ`-basis `(algX1, algX2, algX3, algX4, algX5)` of `SymmetryAlg`. -/
noncomputable def basisAlg : Module.Basis (Fin 5) ℝ SymmetryAlg :=
  (Pi.basisFun ℝ (Fin 5)).map toFin5Equiv.symm

private lemma eq_of_toFin5Equiv_eq {x y : SymmetryAlg}
    (h : toFin5Equiv x = toFin5Equiv y) : x = y :=
  toFin5Equiv.injective h

@[simp] theorem basisAlg_zero : basisAlg 0 = algX1 := by
  apply eq_of_toFin5Equiv_eq; ext i; fin_cases i <;> simp [basisAlg]
@[simp] theorem basisAlg_one : basisAlg 1 = algX2 := by
  apply eq_of_toFin5Equiv_eq; ext i; fin_cases i <;> simp [basisAlg]
@[simp] theorem basisAlg_two : basisAlg 2 = algX3 := by
  apply eq_of_toFin5Equiv_eq; ext i; fin_cases i <;> simp [basisAlg]
@[simp] theorem basisAlg_three : basisAlg 3 = algX4 := by
  apply eq_of_toFin5Equiv_eq; ext i; fin_cases i <;> simp [basisAlg]
@[simp] theorem basisAlg_four : basisAlg 4 = algX5 := by
  apply eq_of_toFin5Equiv_eq; ext i; fin_cases i <;> simp [basisAlg]

@[simp] theorem basisAlg_repr_zero (x : SymmetryAlg) : basisAlg.repr x 0 = x.1.left 0 := by
  simp [basisAlg]
@[simp] theorem basisAlg_repr_one (x : SymmetryAlg) : basisAlg.repr x 1 = x.1.left 1 := by
  simp [basisAlg]
@[simp] theorem basisAlg_repr_two (x : SymmetryAlg) : basisAlg.repr x 2 = x.2 0 := by
  simp [basisAlg]
@[simp] theorem basisAlg_repr_three (x : SymmetryAlg) :
    basisAlg.repr x 3 = -(x.1.right.1 0 1) := by simp [basisAlg]
@[simp] theorem basisAlg_repr_four (x : SymmetryAlg) : basisAlg.repr x 4 = x.2 1 := by
  simp [basisAlg]

/-- Coordinate evaluation of `basisAlg.equivFun` on `SymmetryAlg`. -/
theorem basisAlg_equivFun (x : SymmetryAlg) :
    basisAlg.equivFun x = ![x.1.left 0, x.1.left 1, x.2 0, -(x.1.right.1 0 1), x.2 1] := by
  ext i; fin_cases i <;> simp [Module.Basis.equivFun_apply]

/-- Expansion of any element of `SymmetryAlg` in `(algX1, algX2, algX3, algX4, algX5)`. -/
theorem eq_sum_basisAlg (x : SymmetryAlg) :
    x = basisAlg.repr x 0 • algX1 + basisAlg.repr x 1 • algX2 + basisAlg.repr x 2 • algX3 +
      basisAlg.repr x 3 • algX4 + basisAlg.repr x 4 • algX5 := by
  conv_lhs => rw [← basisAlg.sum_repr x, Fin.sum_univ_five]
  simp only [Fin.isValue, basisAlg_zero, basisAlg_one, basisAlg_two, basisAlg_three,
    basisAlg_four, add_assoc]

/-- `SymmetryAlg` has real dimension `5`. -/
theorem finrank_symmetryAlg : Module.finrank ℝ SymmetryAlg = 5 := by
  rw [Module.finrank_eq_card_basis basisAlg, Fintype.card_fin]

/-- Membership in the center of `SymmetryAlg` is equivalent to vanishing of the Euclidean factor. -/
theorem mem_center_symmetryAlg_iff (x : SymmetryAlg) :
    x ∈ LieAlgebra.center ℝ SymmetryAlg ↔ x.1 = 0 := by
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hx
    have hbot : x.1 ∈ LieAlgebra.center ℝ (LieAlgebra.Euclidean (Fin 2) ℝ) := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro y
      exact congrArg Prod.fst (hx (y, 0))
    rwa [LieAlgebra.Euclidean.center_fin_two_eq_bot ℝ, LieSubmodule.mem_bot] at hbot
  · intro hx1 y
    refine Prod.ext ?_ (pi_lie_eq_zero _ _)
    change ⁅y.1, x.1⁆ = 0
    rw [hx1, lie_zero]

/-- The center of `SymmetryAlg` equals the two-dimensional span of `algX3` and `algX5`. -/
theorem center_symmetryAlg_eq_span :
    (LieAlgebra.center ℝ SymmetryAlg).toSubmodule = Submodule.span ℝ {algX3, algX5} := by
  ext x
  rw [LieSubmodule.mem_toSubmodule, mem_center_symmetryAlg_iff]
  constructor
  · intro hx1
    have hsum : x = x.2 0 • algX3 + x.2 1 • algX5 := by
      refine Prod.ext (by simp [hx1]) ?_
      ext i; fin_cases i <;> simp
    rw [hsum]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro hx
    refine Submodule.span_induction (p := fun y _ ↦ y.1 = 0) ?_ rfl
      (fun u v _ _ hu hv ↦ by simp [hu, hv]) (fun c u _ hu ↦ by simp [hu]) hx
    rintro y (rfl | rfl) <;> simp

/-! ### 2. Adjoint flows, infinitesimal derivatives, `innerAutSet`, and Table 2 -/

/-- One-parameter adjoint flow `exp (-s ad(X₁))`. -/
noncomputable def adFlowX1 (s : ℝ) : SymmetryAlg ≃ₗ⁅ℝ⁆ SymmetryAlg :=
  (LieAlgebra.Euclidean.expAdInl (-s • ![1, 0])).prodCongr LieEquiv.refl

/-- One-parameter adjoint flow `exp (-s ad(X₂))`. -/
noncomputable def adFlowX2 (s : ℝ) : SymmetryAlg ≃ₗ⁅ℝ⁆ SymmetryAlg :=
  (LieAlgebra.Euclidean.expAdInl (-s • ![0, 1])).prodCongr LieEquiv.refl

/-- One-parameter adjoint flow `exp (-s ad(X₃)) = id`. -/
def adFlowX3 (_ : ℝ) : SymmetryAlg ≃ₗ⁅ℝ⁆ SymmetryAlg := LieEquiv.refl

/-- One-parameter adjoint flow `exp (-s ad(X₄))`. -/
noncomputable def adFlowX4 (s : ℝ) : SymmetryAlg ≃ₗ⁅ℝ⁆ SymmetryAlg :=
  (LieAlgebra.Euclidean.orthEquiv (LieAlgebra.Euclidean.rot2 s)).prodCongr LieEquiv.refl

/-- One-parameter adjoint flow `exp (-s ad(X₅)) = id`. -/
def adFlowX5 (_ : ℝ) : SymmetryAlg ≃ₗ⁅ℝ⁆ SymmetryAlg := LieEquiv.refl

@[simp] theorem adFlowX1_apply_fst (s : ℝ) (x : SymmetryAlg) :
    (adFlowX1 s x).1 = LieAlgebra.Euclidean.expAdInl (-s • ![1, 0]) x.1 := rfl
@[simp] theorem adFlowX1_apply_snd (s : ℝ) (x : SymmetryAlg) : (adFlowX1 s x).2 = x.2 := rfl
@[simp] theorem adFlowX2_apply_fst (s : ℝ) (x : SymmetryAlg) :
    (adFlowX2 s x).1 = LieAlgebra.Euclidean.expAdInl (-s • ![0, 1]) x.1 := rfl
@[simp] theorem adFlowX2_apply_snd (s : ℝ) (x : SymmetryAlg) : (adFlowX2 s x).2 = x.2 := rfl
@[simp] theorem adFlowX3_apply (s : ℝ) (x : SymmetryAlg) : adFlowX3 s x = x := rfl
@[simp] theorem adFlowX4_apply_fst (s : ℝ) (x : SymmetryAlg) :
    (adFlowX4 s x).1 = LieAlgebra.Euclidean.orthEquiv (LieAlgebra.Euclidean.rot2 s) x.1 := rfl
@[simp] theorem adFlowX4_apply_snd (s : ℝ) (x : SymmetryAlg) : (adFlowX4 s x).2 = x.2 := rfl
@[simp] theorem adFlowX5_apply (s : ℝ) (x : SymmetryAlg) : adFlowX5 s x = x := rfl

private lemma hasDerivAt_basisAlg_of_prod {f : ℝ → LieAlgebra.Euclidean (Fin 2) ℝ}
    {d : LieAlgebra.Euclidean (Fin 2) ℝ} {c : Fin 2 → ℝ}
    (hf : HasDerivAt (fun s : ℝ ↦ (LieAlgebra.Euclidean.basisFin2 ℝ).equivFun (f s))
      ((LieAlgebra.Euclidean.basisFin2 ℝ).equivFun d) 0) :
    HasDerivAt (fun s : ℝ ↦ basisAlg.equivFun (f s, c)) (basisAlg.equivFun (d, (0 : Fin 2 → ℝ)))
      0 := by
  have hv := hasDerivAt_pi.mp hf
  rw [hasDerivAt_pi]
  intro i
  simp only [basisAlg_equivFun, Pi.zero_apply]
  fin_cases i
  · simpa [LieAlgebra.Euclidean.basisFin2_equivFun] using hv 0
  · simpa [LieAlgebra.Euclidean.basisFin2_equivFun] using hv 1
  · simpa using hasDerivAt_const (0 : ℝ) (c 0)
  · simpa [LieAlgebra.Euclidean.basisFin2_equivFun] using (hv 2).fun_neg
  · simpa using hasDerivAt_const (0 : ℝ) (c 1)

/-- Derivative of `adFlowX1 s x` at `s = 0` in `basisAlg` coordinates equals `-ad(algX1)(x)`. -/
theorem hasDerivAt_adFlowX1_zero (x : SymmetryAlg) :
    HasDerivAt (fun s : ℝ ↦ basisAlg.equivFun (adFlowX1 s x))
      (basisAlg.equivFun (-LieAlgebra.ad ℝ SymmetryAlg algX1 x)) 0 := by
  have hf := LieAlgebra.Euclidean.hasDerivAt_expAdInl_neg_zero ![1, 0] x.1
  have hp0 : LieAlgebra.Euclidean.p0 ℝ = LieAlgebra.Euclidean.inl (Fin 2) ℝ ![1, 0] := by
    ext1
    · ext i; fin_cases i <;> simp
    · simp
  have h0 : (-LieAlgebra.ad ℝ SymmetryAlg algX1 x) =
      (-LieAlgebra.ad ℝ (LieAlgebra.Euclidean (Fin 2) ℝ)
        (LieAlgebra.Euclidean.inl (Fin 2) ℝ ![1, 0]) x.1, (0 : Fin 2 → ℝ)) :=
    Prod.ext
      (by change -⁅LieAlgebra.Euclidean.p0 ℝ, x.1⁆ = _; rw [hp0]; rfl)
      (by change -⁅(0 : Fin 2 → ℝ), x.2⁆ = 0; rw [zero_lie, neg_zero])
  rw [h0]
  simpa only [adFlowX1, LieEquiv.prodCongr_apply, LieEquiv.refl_apply, neg_smul] using
    hasDerivAt_basisAlg_of_prod (c := x.2) hf

/-- Derivative of `adFlowX2 s x` at `s = 0` in `basisAlg` coordinates equals `-ad(algX2)(x)`. -/
theorem hasDerivAt_adFlowX2_zero (x : SymmetryAlg) :
    HasDerivAt (fun s : ℝ ↦ basisAlg.equivFun (adFlowX2 s x))
      (basisAlg.equivFun (-LieAlgebra.ad ℝ SymmetryAlg algX2 x)) 0 := by
  have hf := LieAlgebra.Euclidean.hasDerivAt_expAdInl_neg_zero ![0, 1] x.1
  have hp1 : LieAlgebra.Euclidean.p1 ℝ = LieAlgebra.Euclidean.inl (Fin 2) ℝ ![0, 1] := by
    ext1
    · ext i; fin_cases i <;> simp
    · simp
  have h0 : (-LieAlgebra.ad ℝ SymmetryAlg algX2 x) =
      (-LieAlgebra.ad ℝ (LieAlgebra.Euclidean (Fin 2) ℝ)
        (LieAlgebra.Euclidean.inl (Fin 2) ℝ ![0, 1]) x.1, (0 : Fin 2 → ℝ)) :=
    Prod.ext
      (by change -⁅LieAlgebra.Euclidean.p1 ℝ, x.1⁆ = _; rw [hp1]; rfl)
      (by change -⁅(0 : Fin 2 → ℝ), x.2⁆ = 0; rw [zero_lie, neg_zero])
  rw [h0]
  simpa only [adFlowX2, LieEquiv.prodCongr_apply, LieEquiv.refl_apply, neg_smul] using
    hasDerivAt_basisAlg_of_prod (c := x.2) hf

/-- Derivative of `adFlowX4 s x` at `s = 0` in `basisAlg` coordinates equals `-ad(algX4)(x)`. -/
theorem hasDerivAt_adFlowX4_zero (x : SymmetryAlg) :
    HasDerivAt (fun s : ℝ ↦ basisAlg.equivFun (adFlowX4 s x))
      (basisAlg.equivFun (-LieAlgebra.ad ℝ SymmetryAlg algX4 x)) 0 := by
  have hf := LieAlgebra.Euclidean.hasDerivAt_orthEquiv_rot2_zero x.1
  have h0 : (-LieAlgebra.ad ℝ SymmetryAlg algX4 x) =
      (LieAlgebra.ad ℝ (LieAlgebra.Euclidean (Fin 2) ℝ)
        (LieAlgebra.Euclidean.rotGen ℝ) x.1, (0 : Fin 2 → ℝ)) :=
    Prod.ext (by change -⁅-LieAlgebra.Euclidean.rotGen ℝ, x.1⁆ = _; rw [neg_lie, neg_neg]; rfl)
      (by change -⁅(0 : Fin 2 → ℝ), x.2⁆ = 0; rw [zero_lie, neg_zero])
  rw [h0]
  simpa only [adFlowX4, LieEquiv.prodCongr_apply, LieEquiv.refl_apply] using
    hasDerivAt_basisAlg_of_prod (c := x.2) hf

/-- The inner automorphism group of `SymmetryAlg`, acting by `euclidean2InnerAutSet` on the
Euclidean factor and trivially on the two-dimensional center. -/
noncomputable def innerAutSet : Set (SymmetryAlg ≃ₗ⁅ℝ⁆ SymmetryAlg) :=
  {g | ∃ g0 ∈ LieAlgebra.Euclidean.euclidean2InnerAutSet, g = g0.prodCongr LieEquiv.refl}

theorem mem_innerAutSet_iff (g : SymmetryAlg ≃ₗ⁅ℝ⁆ SymmetryAlg) :
    g ∈ innerAutSet ↔
      ∃ g0 ∈ LieAlgebra.Euclidean.euclidean2InnerAutSet, g = g0.prodCongr LieEquiv.refl :=
  Iff.rfl

/-- `innerAutSet` is an automorphism subgroup of `SymmetryAlg`. -/
theorem isAutSubgroup_innerAutSet : LieSubalgebra.IsAutSubgroup innerAutSet := by
  have hE := LieAlgebra.Euclidean.isAutSubgroup_euclidean2InnerAutSet
  refine ⟨⟨LieEquiv.refl, hE.refl_mem, LieEquiv.prodCongr_refl.symm⟩, ?_, ?_⟩
  · rintro _ ⟨g0, hg0, rfl⟩
    exact ⟨g0.symm, hE.symm_mem hg0, LieEquiv.prodCongr_symm g0 LieEquiv.refl⟩
  · rintro _ ⟨g1, hg1, rfl⟩ _ ⟨g2, hg2, rfl⟩
    exact ⟨g1.trans g2, hE.trans_mem hg1 hg2, LieEquiv.ext fun _ ↦ rfl⟩

theorem adFlowX1_mem_innerAutSet (s : ℝ) : adFlowX1 s ∈ innerAutSet :=
  ⟨_, LieAlgebra.Euclidean.expAdInl_mem_euclidean2InnerAutSet _, rfl⟩
theorem adFlowX2_mem_innerAutSet (s : ℝ) : adFlowX2 s ∈ innerAutSet :=
  ⟨_, LieAlgebra.Euclidean.expAdInl_mem_euclidean2InnerAutSet _, rfl⟩
theorem adFlowX3_mem_innerAutSet (s : ℝ) : adFlowX3 s ∈ innerAutSet :=
  isAutSubgroup_innerAutSet.refl_mem
theorem adFlowX4_mem_innerAutSet (s : ℝ) : adFlowX4 s ∈ innerAutSet :=
  ⟨_, LieAlgebra.Euclidean.orthEquiv_rot2_mem_euclidean2InnerAutSet s, rfl⟩
theorem adFlowX5_mem_innerAutSet (s : ℝ) : adFlowX5 s ∈ innerAutSet :=
  isAutSubgroup_innerAutSet.refl_mem

/-- Every inner automorphism in `innerAutSet` fixes the central component `(Fin 2 → ℝ)`. -/
theorem innerAutSet_apply_snd {g : SymmetryAlg ≃ₗ⁅ℝ⁆ SymmetryAlg} (hg : g ∈ innerAutSet)
    (x : SymmetryAlg) : (g x).2 = x.2 := by
  obtain ⟨g0, _, rfl⟩ := hg; rfl

/-- Every inner automorphism in `innerAutSet` fixes the rotation component in `so(2)`. -/
theorem innerAutSet_apply_fst_right {g : SymmetryAlg ≃ₗ⁅ℝ⁆ SymmetryAlg} (hg : g ∈ innerAutSet)
    (x : SymmetryAlg) : (g x).1.right = x.1.right := by
  obtain ⟨g0, hg0, rfl⟩ := hg
  exact LieAlgebra.Euclidean.right_eq_of_mem_euclidean2InnerAutSet hg0 x.1

@[simp] theorem adFlowX1_algX1 (s : ℝ) : adFlowX1 s algX1 = algX1 :=
  Prod.ext (LieAlgebra.Euclidean.expAdInl_p0_p0 (-s)) rfl
@[simp] theorem adFlowX1_algX2 (s : ℝ) : adFlowX1 s algX2 = algX2 :=
  Prod.ext (LieAlgebra.Euclidean.expAdInl_p0_p1 (-s)) rfl
@[simp] theorem adFlowX1_algX3 (s : ℝ) : adFlowX1 s algX3 = algX3 :=
  Prod.ext (map_zero (LieAlgebra.Euclidean.expAdInl (-s • ![1, 0]))) rfl
@[simp] theorem adFlowX1_algX4 (s : ℝ) : adFlowX1 s algX4 = algX4 + s • algX2 := by
  refine Prod.ext ?_ (by simp)
  rw [adFlowX1_apply_fst, algX4_fst, map_neg, neg_smul,
    LieAlgebra.Euclidean.expAdInl_neg_p0_rotGen]
  simp only [Prod.fst_add, Prod.smul_fst, algX4_fst, algX2_fst]
  abel
@[simp] theorem adFlowX1_algX5 (s : ℝ) : adFlowX1 s algX5 = algX5 :=
  Prod.ext (map_zero (LieAlgebra.Euclidean.expAdInl (-s • ![1, 0]))) rfl

@[simp] theorem adFlowX2_algX1 (s : ℝ) : adFlowX2 s algX1 = algX1 :=
  Prod.ext (LieAlgebra.Euclidean.expAdInl_p1_p0 (-s)) rfl
@[simp] theorem adFlowX2_algX2 (s : ℝ) : adFlowX2 s algX2 = algX2 :=
  Prod.ext (LieAlgebra.Euclidean.expAdInl_p1_p1 (-s)) rfl
@[simp] theorem adFlowX2_algX3 (s : ℝ) : adFlowX2 s algX3 = algX3 :=
  Prod.ext (map_zero (LieAlgebra.Euclidean.expAdInl (-s • ![0, 1]))) rfl
@[simp] theorem adFlowX2_algX4 (s : ℝ) : adFlowX2 s algX4 = algX4 - s • algX1 := by
  refine Prod.ext ?_ (by simp)
  rw [adFlowX2_apply_fst, algX4_fst, map_neg, neg_smul,
    LieAlgebra.Euclidean.expAdInl_neg_p1_rotGen]
  simp only [Prod.fst_sub, Prod.smul_fst, algX4_fst, algX1_fst]
  abel
@[simp] theorem adFlowX2_algX5 (s : ℝ) : adFlowX2 s algX5 = algX5 :=
  Prod.ext (map_zero (LieAlgebra.Euclidean.expAdInl (-s • ![0, 1]))) rfl

theorem adFlowX3_algX1 (s : ℝ) : adFlowX3 s algX1 = algX1 := rfl
theorem adFlowX3_algX2 (s : ℝ) : adFlowX3 s algX2 = algX2 := rfl
theorem adFlowX3_algX3 (s : ℝ) : adFlowX3 s algX3 = algX3 := rfl
theorem adFlowX3_algX4 (s : ℝ) : adFlowX3 s algX4 = algX4 := rfl
theorem adFlowX3_algX5 (s : ℝ) : adFlowX3 s algX5 = algX5 := rfl

@[simp] theorem adFlowX4_algX1 (s : ℝ) :
    adFlowX4 s algX1 = Real.cos s • algX1 - Real.sin s • algX2 := by
  refine Prod.ext ?_ (by simp)
  simp [LieAlgebra.Euclidean.orthEquiv_rot2_p0]
@[simp] theorem adFlowX4_algX2 (s : ℝ) :
    adFlowX4 s algX2 = Real.sin s • algX1 + Real.cos s • algX2 := by
  refine Prod.ext ?_ (by simp)
  simp [LieAlgebra.Euclidean.orthEquiv_rot2_p1]
@[simp] theorem adFlowX4_algX3 (s : ℝ) : adFlowX4 s algX3 = algX3 :=
  Prod.ext (map_zero (LieAlgebra.Euclidean.orthEquiv (LieAlgebra.Euclidean.rot2 s))) rfl
@[simp] theorem adFlowX4_algX4 (s : ℝ) : adFlowX4 s algX4 = algX4 := by
  refine Prod.ext ?_ rfl
  rw [adFlowX4_apply_fst, algX4_fst, map_neg, LieAlgebra.Euclidean.orthEquiv_rot2_rotGen]
@[simp] theorem adFlowX4_algX5 (s : ℝ) : adFlowX4 s algX5 = algX5 :=
  Prod.ext (map_zero (LieAlgebra.Euclidean.orthEquiv (LieAlgebra.Euclidean.rot2 s))) rfl

theorem adFlowX5_algX1 (s : ℝ) : adFlowX5 s algX1 = algX1 := rfl
theorem adFlowX5_algX2 (s : ℝ) : adFlowX5 s algX2 = algX2 := rfl
theorem adFlowX5_algX3 (s : ℝ) : adFlowX5 s algX3 = algX3 := rfl
theorem adFlowX5_algX4 (s : ℝ) : adFlowX5 s algX4 = algX4 := rfl
theorem adFlowX5_algX5 (s : ℝ) : adFlowX5 s algX5 = algX5 := rfl

/-! ### 3. Matrices, reduction formulas, and Section 3 errata refutations -/

/-- Exact matrix of `adFlowX1 s` in `basisAlg`. -/
theorem toMatrix_adFlowX1 (s : ℝ) :
    LinearMap.toMatrix basisAlg basisAlg (adFlowX1 s).toLinearMap =
      Matrix.of ![![1, 0, 0, 0, 0], ![0, 1, 0, s, 0], ![0, 0, 1, 0, 0],
        ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]] := by
  ext i j; rw [LinearMap.toMatrix_apply]
  change (basisAlg.repr (adFlowX1 s (basisAlg j))) i = _
  fin_cases j <;> fin_cases i <;> simp

/-- Exact matrix of `adFlowX2 s` in `basisAlg`. -/
theorem toMatrix_adFlowX2 (s : ℝ) :
    LinearMap.toMatrix basisAlg basisAlg (adFlowX2 s).toLinearMap =
      Matrix.of ![![1, 0, 0, -s, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
        ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]] := by
  ext i j; rw [LinearMap.toMatrix_apply]
  change (basisAlg.repr (adFlowX2 s (basisAlg j))) i = _
  fin_cases j <;> fin_cases i <;> simp

/-- Exact matrix of `adFlowX4 s` in `basisAlg`. -/
theorem toMatrix_adFlowX4 (s : ℝ) :
    LinearMap.toMatrix basisAlg basisAlg (adFlowX4 s).toLinearMap =
      Matrix.of ![![Real.cos s, Real.sin s, 0, 0, 0], ![-Real.sin s, Real.cos s, 0, 0, 0],
        ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]] := by
  ext i j; rw [LinearMap.toMatrix_apply]
  change (basisAlg.repr (adFlowX4 s (basisAlg j))) i = _
  fin_cases j <;> fin_cases i <;> simp

/-- Matrix `M₁^s` printed in the Section 3 proof of `ViscoelasticEQ.tex`. -/
def printedMat1 (s : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![1, 0, 0, 0, 0], ![0, 1, 0, -s, 0], ![0, 0, 1, 0, 0],
    ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]

/-- Matrix `M₂^s` printed in the Section 3 proof of `ViscoelasticEQ.tex`. -/
def printedMat2 (s : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![1, 0, 0, s, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
    ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]

/-- Matrix `M₄^s` printed in the Section 3 proof of `ViscoelasticEQ.tex`. -/
noncomputable def printedMat4 (s : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![Real.cos s, -Real.sin s, 0, 0, 0], ![Real.sin s, Real.cos s, 0, 0, 0],
    ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]

/-- Refutation of printed Table 2 entry `(X₁, X₂)` for every `s ≠ 0`. -/
theorem adFlowX1_algX2_ne_printed {s : ℝ} (hs : s ≠ 0) :
    adFlowX1 s algX2 ≠ algX2 - s • algX4 := fun h ↦ by
  have h3 : (0 : ℝ) = -s := by simpa using congrArg (fun v ↦ basisAlg.repr v 3) h
  exact hs (by linarith)

/-- Refutation of printed Table 2 entry `(X₁, X₄)` for every `s ≠ 0`. -/
theorem adFlowX1_algX4_ne_printed {s : ℝ} (hs : s ≠ 0) :
    adFlowX1 s algX4 ≠ algX4 := fun h ↦ by
  have h1 : s = 0 := by simpa using congrArg (fun v ↦ basisAlg.repr v 1) h
  exact hs h1

/-- Refutation of printed Table 2 entry `(X₂, X₁)` for every `s ≠ 0`. -/
theorem adFlowX2_algX1_ne_printed {s : ℝ} (hs : s ≠ 0) :
    adFlowX2 s algX1 ≠ algX1 + s • algX4 := fun h ↦ by
  have h3 : (0 : ℝ) = s := by simpa using congrArg (fun v ↦ basisAlg.repr v 3) h
  exact hs h3.symm

/-- Refutation of printed Table 2 entry `(X₂, X₄)` for every `s ≠ 0`. -/
theorem adFlowX2_algX4_ne_printed {s : ℝ} (hs : s ≠ 0) :
    adFlowX2 s algX4 ≠ algX4 := fun h ↦ by
  have h0 : -s = 0 := by simpa using congrArg (fun v ↦ basisAlg.repr v 0) h
  exact hs (neg_eq_zero.mp h0)

/-- For every `s ≠ 0`, the basis matrix of `adFlowX1 s` differs from `printedMat1 s` at `(1, 3)`. -/
theorem toMatrix_adFlowX1_ne_printedMat1 {s : ℝ} (hs : s ≠ 0) :
    LinearMap.toMatrix basisAlg basisAlg (adFlowX1 s).toLinearMap ≠ printedMat1 s := fun h ↦ by
  have h13 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ ↦ M 1 3) h
  rw [toMatrix_adFlowX1] at h13
  have hEq : s = -s := by simpa [printedMat1] using h13
  exact hs (by linarith)

/-- Under row-vector convention as well, `(toMatrix (adFlowX1 s))ᵀ ≠ printedMat1 s` for `s ≠ 0`. -/
theorem toMatrix_adFlowX1_transpose_ne_printedMat1 {s : ℝ} (hs : s ≠ 0) :
    (LinearMap.toMatrix basisAlg basisAlg (adFlowX1 s).toLinearMap)ᵀ ≠ printedMat1 s := fun h ↦ by
  have h13 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ ↦ M 1 3) h
  rw [Matrix.transpose_apply, toMatrix_adFlowX1] at h13
  have hEq : (0 : ℝ) = -s := by simpa [printedMat1] using h13
  exact hs (by linarith)

/-- For every `s ≠ 0`, the basis matrix of `adFlowX2 s` differs from `printedMat2 s` at `(0, 3)`. -/
theorem toMatrix_adFlowX2_ne_printedMat2 {s : ℝ} (hs : s ≠ 0) :
    LinearMap.toMatrix basisAlg basisAlg (adFlowX2 s).toLinearMap ≠ printedMat2 s := fun h ↦ by
  have h03 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ ↦ M 0 3) h
  rw [toMatrix_adFlowX2] at h03
  have hEq : -s = s := by simpa [printedMat2] using h03
  exact hs (by linarith)

/-- Under row-vector convention as well, `(toMatrix (adFlowX2 s))ᵀ ≠ printedMat2 s` for `s ≠ 0`. -/
theorem toMatrix_adFlowX2_transpose_ne_printedMat2 {s : ℝ} (hs : s ≠ 0) :
    (LinearMap.toMatrix basisAlg basisAlg (adFlowX2 s).toLinearMap)ᵀ ≠ printedMat2 s := fun h ↦ by
  have h03 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ ↦ M 0 3) h
  rw [Matrix.transpose_apply, toMatrix_adFlowX2] at h03
  have hEq : (0 : ℝ) = s := by simpa [printedMat2] using h03
  exact hs hEq.symm

/-- The basis matrix of `adFlowX4 s` is the transpose of `printedMat4 s`. -/
theorem toMatrix_adFlowX4_eq_transpose_printedMat4 (s : ℝ) :
    LinearMap.toMatrix basisAlg basisAlg (adFlowX4 s).toLinearMap = (printedMat4 s)ᵀ := by
  rw [toMatrix_adFlowX4]; ext i j
  fin_cases i <;> fin_cases j <;> simp [printedMat4]

/-- Explicit action of `adFlowX1 s₁ ∘ adFlowX2 s₂` on `∑ aᵢ Xᵢ`. -/
theorem adFlowX1_comp_adFlowX2_apply (s1 s2 a1 a2 a3 a4 a5 : ℝ) :
    adFlowX1 s1 (adFlowX2 s2
        (a1 • algX1 + a2 • algX2 + a3 • algX3 + a4 • algX4 + a5 • algX5)) =
      (a1 - s2 * a4) • algX1 + (a2 + s1 * a4) • algX2 + a3 • algX3 + a4 • algX4 +
        a5 • algX5 := by
  simp only [map_add, map_sub, map_smul, adFlowX2_algX1, adFlowX2_algX2, adFlowX2_algX3,
    adFlowX2_algX4, adFlowX2_algX5, adFlowX1_algX1, adFlowX1_algX2, adFlowX1_algX3,
    adFlowX1_algX4, adFlowX1_algX5, smul_sub, smul_add, smul_smul]
  rw [sub_smul, add_smul, mul_comm s2 a4, mul_comm s1 a4]
  abel

/-- **Repaired reduction when `a₄ ≠ 0`**: setting `s₂ = a₁ / a₄` and `s₁ = -a₂ / a₄` clears the
`algX1` and `algX2` coordinates simultaneously. -/
theorem adFlowX1_adFlowX2_elim_of_ne_zero {a1 a2 a3 a4 a5 : ℝ} (ha4 : a4 ≠ 0) :
    adFlowX1 (-a2 / a4) (adFlowX2 (a1 / a4)
        (a1 • algX1 + a2 • algX2 + a3 • algX3 + a4 • algX4 + a5 • algX5)) =
      a4 • (algX4 + (a3 / a4) • algX3 + (a5 / a4) • algX5) := by
  rw [adFlowX1_comp_adFlowX2_apply]
  have h1 : a1 - (a1 / a4) * a4 = 0 := by field_simp [ha4]; ring
  have h2 : a2 + (-a2 / a4) * a4 = 0 := by field_simp [ha4]; ring
  rw [h1, h2, zero_smul, zero_smul, zero_add, zero_add]
  simp only [smul_add, smul_smul]
  rw [mul_div_cancel₀ _ ha4, mul_div_cancel₀ _ ha4]
  abel

/-- When `a₄ ≠ 0`, `adFlowX1 s₁ ∘ adFlowX2 s₂` annihilates both the `algX1` and `algX2` coordinates
if and only if `s₂ = a₁ / a₄` and `s₁ = -a₂ / a₄`. -/
theorem repr_adFlowX1_adFlowX2_eq_zero_iff (s1 s2 a1 a2 a3 a4 a5 : ℝ) (ha4 : a4 ≠ 0) :
    let x := a1 • algX1 + a2 • algX2 + a3 • algX3 + a4 • algX4 + a5 • algX5
    (basisAlg.repr (adFlowX1 s1 (adFlowX2 s2 x)) 0 = 0 ∧
      basisAlg.repr (adFlowX1 s1 (adFlowX2 s2 x)) 1 = 0) ↔
      s2 = a1 / a4 ∧ s1 = -a2 / a4 := by
  dsimp only
  rw [adFlowX1_comp_adFlowX2_apply]
  have h0 : basisAlg.repr ((a1 - s2 * a4) • algX1 + (a2 + s1 * a4) • algX2 +
      a3 • algX3 + a4 • algX4 + a5 • algX5) 0 = a1 - s2 * a4 := by simp
  have h1 : basisAlg.repr ((a1 - s2 * a4) • algX1 + (a2 + s1 * a4) • algX2 +
      a3 • algX3 + a4 • algX4 + a5 • algX5) 1 = a2 + s1 * a4 := by simp
  rw [h0, h1, sub_eq_zero, eq_div_iff ha4, eq_div_iff ha4]
  constructor
  · rintro ⟨hs2, hs1⟩; exact ⟨hs2.symm, by linarith⟩
  · rintro ⟨hs2, hs1⟩; exact ⟨hs2.symm, by linarith⟩

/-- **Counterexample to printed parameter formulas (inverted ratio and sign)**: on
`2 • algX1 + 2 • algX2 + algX4`, the printed parameters `s₂ = -1/2` and `s₁ = 1/2` leave
`algX1` and `algX2` coordinates both equal to `5 / 2`. -/
theorem adFlowX1_adFlowX2_printedParam_nonzero_counterexample :
    let x := (2 : ℝ) • algX1 + (2 : ℝ) • algX2 + algX4
    basisAlg.repr (adFlowX1 ((1 : ℝ) / 2) (adFlowX2 (-((1 : ℝ) / 2)) x)) 0 = 5 / 2 ∧
      basisAlg.repr (adFlowX1 ((1 : ℝ) / 2) (adFlowX2 (-((1 : ℝ) / 2)) x)) 1 = 5 / 2 := by
  dsimp only
  have hx : (2 : ℝ) • algX1 + (2 : ℝ) • algX2 + algX4 = (2 : ℝ) • algX1 + (2 : ℝ) • algX2 +
      (0 : ℝ) • algX3 + (1 : ℝ) • algX4 + (0 : ℝ) • algX5 := by simp
  rw [hx, adFlowX1_comp_adFlowX2_apply]
  refine ⟨?_, ?_⟩
  · have h0 : basisAlg.repr ((2 - -((1 : ℝ) / 2) * 1) • algX1 +
        (2 + (1 : ℝ) / 2 * 1) • algX2 + (0 : ℝ) • algX3 + (1 : ℝ) • algX4 +
        (0 : ℝ) • algX5) 0 = 2 - -((1 : ℝ) / 2) * 1 := by simp
    rw [h0]; norm_num
  · have h1 : basisAlg.repr ((2 - -((1 : ℝ) / 2) * 1) • algX1 +
        (2 + (1 : ℝ) / 2 * 1) • algX2 + (0 : ℝ) • algX3 + (1 : ℝ) • algX4 +
        (0 : ℝ) • algX5) 1 = 2 + (1 : ℝ) / 2 * 1 := by simp
    rw [h1]; norm_num

/-- **Counterexample to printed parameter formulas when a coefficient vanishes**: on
`algX2 + algX4` (`a₁ = 0, a₂ = 1, a₄ = 1`), the printed formula `s₂ = -(a₄ / a₁)` divides by `0`
(`¬ ∃ s₂ : ℝ, s₂ * 0 = -(1 : ℝ)`), and for every `s₂ : ℝ` (including Lean's totalized
`-(1 / 0)`), `adFlowX1 (1 / 1) (adFlowX2 s₂ (algX2 + algX4))` leaves the `algX2` coordinate equal
to `2`. -/
theorem adFlowX2_printedParam_zero_counterexample :
    let x := algX2 + algX4
    (¬ ∃ s2 : ℝ, s2 * 0 = -(1 : ℝ)) ∧
      (∀ s2 : ℝ, basisAlg.repr (adFlowX1 ((1 : ℝ) / 1) (adFlowX2 s2 x)) 1 = 2) ∧
      basisAlg.repr (adFlowX1 ((1 : ℝ) / 1) (adFlowX2 (-((1 : ℝ) / 0)) x)) 1 = 2 := by
  dsimp only
  have hall : ∀ s2 : ℝ,
      basisAlg.repr (adFlowX1 ((1 : ℝ) / 1) (adFlowX2 s2 (algX2 + algX4))) 1 = 2 := by
    intro s2
    have hx : algX2 + algX4 = (0 : ℝ) • algX1 + (1 : ℝ) • algX2 +
        (0 : ℝ) • algX3 + (1 : ℝ) • algX4 + (0 : ℝ) • algX5 := by simp
    rw [hx, adFlowX1_comp_adFlowX2_apply]
    have h1 : basisAlg.repr ((0 - s2 * 1) • algX1 + (1 + (1 : ℝ) / 1 * 1) • algX2 +
        (0 : ℝ) • algX3 + (1 : ℝ) • algX4 + (0 : ℝ) • algX5) 1 = 1 + (1 : ℝ) / 1 * 1 := by simp
    rw [h1]; norm_num
  refine ⟨?_, hall, hall (-((1 : ℝ) / 0))⟩
  rintro ⟨s2, hs2⟩
  norm_num at hs2

/-- Positive verification of the rotation parameter `s = -arctan(a₁ / a₂)` when `a₄ = 0` and
`a₂ ≠ 0`: `adFlowX4 (-Real.arctan (a₁ / a₂))` eliminates the `algX1` coordinate. -/
theorem adFlowX4_neg_arctan_repr_zero {a1 a2 a3 a5 : ℝ} (ha2 : a2 ≠ 0) :
    basisAlg.repr
      (adFlowX4 (-Real.arctan (a1 / a2))
        (a1 • algX1 + a2 • algX2 + a3 • algX3 + a5 • algX5)) 0 = 0 := by
  have hlin : basisAlg.repr
      (adFlowX4 (-Real.arctan (a1 / a2))
        (a1 • algX1 + a2 • algX2 + a3 • algX3 + a5 • algX5)) 0 =
      a1 * Real.cos (-Real.arctan (a1 / a2)) + a2 * Real.sin (-Real.arctan (a1 / a2)) := by
    simp [adFlowX4_algX1, adFlowX4_algX2, adFlowX4_algX3, adFlowX4_algX5]
  rw [hlin, Real.cos_neg, Real.sin_neg, Real.cos_arctan, Real.sin_arctan]
  have hsqrt : Real.sqrt (1 + (a1 / a2) ^ 2) ≠ 0 := by positivity
  field_simp [ha2, hsqrt]
  ring

/-! ### 4. Optimal one-dimensional system and Theorem `\label{sub}` audit -/

/-- Repaired four-branch optimal one-dimensional vector system for `SymmetryAlg` under
`innerAutSet`. -/
def repairedOptimalVectors : Set SymmetryAlg :=
  {v | (∃ c1 c2 : ℝ, v = algX4 + c1 • algX3 + c2 • algX5) ∨
    (∃ c1 c2 : ℝ, (c1 > 0 ∨ (c1 = 0 ∧ 0 ≤ c2)) ∧
      v = algX1 + c1 • algX3 + c2 • algX5) ∨
    (∃ c1 : ℝ, v = algX3 + c1 • algX5) ∨
    v = algX5}

theorem repairedOptimalVectors_def :
    repairedOptimalVectors =
      {v | (∃ c1 c2 : ℝ, v = algX4 + c1 • algX3 + c2 • algX5) ∨
        (∃ c1 c2 : ℝ, (c1 > 0 ∨ (c1 = 0 ∧ 0 ≤ c2)) ∧ v = algX1 + c1 • algX3 + c2 • algX5) ∨
        (∃ c1 : ℝ, v = algX3 + c1 • algX5) ∨ v = algX5} := rfl

@[simp]
theorem mem_repairedOptimalVectors_iff (v : SymmetryAlg) :
    v ∈ repairedOptimalVectors ↔
      (∃ c1 c2 : ℝ, v = algX4 + c1 • algX3 + c2 • algX5) ∨
        (∃ c1 c2 : ℝ, (c1 > 0 ∨ (c1 = 0 ∧ 0 ≤ c2)) ∧ v = algX1 + c1 • algX3 + c2 • algX5) ∨
        (∃ c1 : ℝ, v = algX3 + c1 • algX5) ∨ v = algX5 := Iff.rfl

/-- Repaired optimal system of one-dimensional Lie subalgebras of `SymmetryAlg`. -/
def repairedOptimalSubalgebras : Set (LieSubalgebra ℝ SymmetryAlg) :=
  (fun v ↦ LieAlgebra.oneDimSubalgebra ℝ v) '' repairedOptimalVectors

theorem repairedOptimalSubalgebras_def :
    repairedOptimalSubalgebras =
      (fun v ↦ LieAlgebra.oneDimSubalgebra ℝ v) '' repairedOptimalVectors := rfl

private lemma algX5_ne_zero : algX5 ≠ 0 := fun h ↦ by
  have h4 := congrArg (fun u ↦ basisAlg.repr u 4) h; simp at h4

private lemma algX1_add_fst_ne_zero (c1 c2 : ℝ) : (algX1 + c1 • algX3 + c2 • algX5).1 ≠ 0 :=
  fun h ↦ by have h0 := congrArg (fun z : LieAlgebra.Euclidean (Fin 2) ℝ ↦ z.left 0) h; simp at h0

private lemma algX4_add_fst_ne_zero (c1 c2 : ℝ) : (algX4 + c1 • algX3 + c2 • algX5).1 ≠ 0 :=
  fun h ↦ by
    have h01 := congrArg (fun z : LieAlgebra.Euclidean (Fin 2) ℝ ↦ z.right.1 0 1) h; simp at h01

private lemma repairedOptimalVectors_ne_zero {v : SymmetryAlg}
    (hv : v ∈ repairedOptimalVectors) : v ≠ 0 := by
  rcases hv with ⟨c1, c2, rfl⟩ | ⟨c1, c2, _, rfl⟩ | ⟨c1, rfl⟩ | rfl
  · exact fun h ↦ algX4_add_fst_ne_zero c1 c2 (congrArg Prod.fst h)
  · exact fun h ↦ algX1_add_fst_ne_zero c1 c2 (congrArg Prod.fst h)
  · intro h; have h2 := congrArg (fun u ↦ basisAlg.repr u 2) h; simp at h2
  · exact algX5_ne_zero

private lemma exists_innerAut_repairedOptimalVectors {x : SymmetryAlg} (hx : x ≠ 0) :
    ∃ y ∈ repairedOptimalVectors, ∃ g ∈ innerAutSet, ∃ c : ℝ, c ≠ 0 ∧ g x = c • y := by
  set a1 := basisAlg.repr x 0; set a2 := basisAlg.repr x 1; set a3 := basisAlg.repr x 2
  set a4 := basisAlg.repr x 3; set a5 := basisAlg.repr x 4
  have hx_eq : x = a1 • algX1 + a2 • algX2 + a3 • algX3 + a4 • algX4 + a5 • algX5 :=
    eq_sum_basisAlg x
  by_cases ha4 : a4 ≠ 0
  · refine ⟨algX4 + (a3 / a4) • algX3 + (a5 / a4) • algX5, Or.inl ⟨a3 / a4, a5 / a4, rfl⟩,
      (adFlowX2 (a1 / a4)).trans (adFlowX1 (-a2 / a4)),
      isAutSubgroup_innerAutSet.trans_mem (adFlowX2_mem_innerAutSet _) (adFlowX1_mem_innerAutSet _),
      a4, ha4, ?_⟩
    conv_lhs => rw [LieEquiv.trans_apply, hx_eq]
    exact adFlowX1_adFlowX2_elim_of_ne_zero ha4
  · push Not at ha4
    have hx1_right : x.1.right = 0 := by
      have ha4' : x.1.right.1 0 1 = 0 := by
        have hrepr : basisAlg.repr x 3 = -(x.1.right.1 0 1) := basisAlg_repr_three x
        linarith
      simpa [ha4'] using ((LieAlgebra.Euclidean.so2Equiv ℝ).apply_symm_apply x.1.right).symm
    by_cases hx1 : x.1 = 0
    · have hx2_ne : x.2 ≠ 0 := fun h2 ↦ hx (Prod.ext hx1 h2)
      have ha35 : a3 ≠ 0 ∨ a5 ≠ 0 := by
        by_contra h; push Not at h
        exact hx2_ne (by ext i; fin_cases i <;> [exact h.1; exact h.2])
      by_cases ha3 : a3 ≠ 0
      · refine ⟨algX3 + (a5 / a3) • algX5, Or.inr (Or.inr (Or.inl ⟨a5 / a3, rfl⟩)),
          LieEquiv.refl, isAutSubgroup_innerAutSet.refl_mem, a3, ha3, ?_⟩
        refine Prod.ext (by simp [hx1]) ?_
        ext i; fin_cases i
        · simp [a3]
        · simpa [a5] using (mul_div_cancel₀ a5 ha3).symm
      · push Not at ha3
        have ha5 : a5 ≠ 0 := ha35.resolve_left (not_not.mpr ha3)
        refine ⟨algX5, Or.inr (Or.inr (Or.inr rfl)),
          LieEquiv.refl, isAutSubgroup_innerAutSet.refl_mem, a5, ha5, ?_⟩
        refine Prod.ext (by simp [hx1]) ?_
        ext i; fin_cases i <;> [simpa [a3] using ha3; simp [a5]]
    · obtain ⟨y0, hy0, g0, hg0, r, hr0, hgx⟩ :=
        LieAlgebra.Euclidean.isOptimalOneDimSystem_euclidean2.2.1 x.1 hx1
      have hy0_p0 : y0 = LieAlgebra.Euclidean.p0 ℝ := by
        rcases hy0 with rfl | rfl
        · have hrot := congrArg (fun z : LieAlgebra.Euclidean (Fin 2) ℝ ↦ z.right.1 0 1) hgx
          rw [LieAlgebra.Euclidean.right_eq_of_mem_euclidean2InnerAutSet hg0, hx1_right] at hrot
          simp at hrot
          exact False.elim (hr0 hrot.symm)
        · rfl
      subst hy0_p0
      set d1 := a3 / r; set d2 := a5 / r
      by_cases hpos : d1 > 0 ∨ (d1 = 0 ∧ 0 ≤ d2)
      · refine ⟨algX1 + d1 • algX3 + d2 • algX5, Or.inr (Or.inl ⟨d1, d2, hpos, rfl⟩),
          g0.prodCongr LieEquiv.refl, ⟨g0, hg0, rfl⟩, r, hr0, ?_⟩
        refine Prod.ext (by simp [hgx]) ?_
        ext i; fin_cases i <;>
          [simpa [a3, d1] using (mul_div_cancel₀ a3 hr0).symm;
           simpa [a5, d2] using (mul_div_cancel₀ a5 hr0).symm]
      · push Not at hpos
        have hpos_neg : -d1 > 0 ∨ (-d1 = 0 ∧ 0 ≤ -d2) := by
          by_cases hd1 : d1 = 0
          · right; exact ⟨by simp [hd1], by linarith [hpos.2 hd1]⟩
          · left; linarith [lt_of_le_of_ne hpos.1 hd1]
        refine ⟨algX1 + (-d1) • algX3 + (-d2) • algX5,
          Or.inr (Or.inl ⟨-d1, -d2, hpos_neg, rfl⟩),
          (g0.prodCongr LieEquiv.refl).trans (adFlowX4 Real.pi),
          isAutSubgroup_innerAutSet.trans_mem ⟨g0, hg0, rfl⟩ (adFlowX4_mem_innerAutSet Real.pi),
          -r, neg_ne_zero.mpr hr0, ?_⟩
        refine Prod.ext ?_ ?_
        · rw [LieEquiv.trans_apply, LieEquiv.prodCongr_apply, adFlowX4_apply_fst]
          change (LieAlgebra.Euclidean.orthEquiv (LieAlgebra.Euclidean.rot2 Real.pi)) (g0 x.1) =
            (-r • (algX1 + -d1 • algX3 + -d2 • algX5)).1
          rw [hgx, map_smul, LieAlgebra.Euclidean.orthEquiv_rot2_p0, Real.cos_pi, Real.sin_pi]
          ext1 <;> [ext i; simp]
          fin_cases i <;> simp
        · ext i; fin_cases i <;>
            [simpa [a3, d1] using (mul_div_cancel₀ a3 hr0).symm;
             simpa [a5, d2] using (mul_div_cancel₀ a5 hr0).symm]

private lemma eq_of_conjugate_repairedOptimalVectors {x y : SymmetryAlg}
    (hx : x ∈ repairedOptimalVectors) (hy : y ∈ repairedOptimalVectors)
    (hrel : ∃ g ∈ innerAutSet, ∃ c : ℝ, c ≠ 0 ∧ g x = c • y) : x = y := by
  obtain ⟨g, hg, c, hc, hgx⟩ := hrel
  have hsnd : x.2 = c • y.2 := by
    simpa [innerAutSet_apply_snd hg x] using congrArg Prod.snd hgx
  have hr01 : x.1.right.1 0 1 = c * y.1.right.1 0 1 := by
    have hright : x.1.right = c • y.1.right := by
      simpa [innerAutSet_apply_fst_right hg x] using
        congrArg (fun v : SymmetryAlg ↦ v.1.right) hgx
    simpa using congrArg (fun A : LieAlgebra.Orthogonal.so (Fin 2) ℝ ↦ A.1 0 1) hright
  have hfst_eq_zero : x.1 = 0 ↔ y.1 = 0 := by
    obtain ⟨g0, _, rfl⟩ := hg
    have hfst := congrArg Prod.fst hgx
    change g0 x.1 = c • y.1 at hfst
    exact ⟨fun hx0 ↦ (smul_eq_zero.mp (by rw [hx0, map_zero] at hfst; exact hfst.symm)).resolve_left
      hc, fun hy0 ↦ g0.injective
        (by rw [hy0, smul_zero] at hfst; exact hfst.trans (map_zero g0).symm)⟩
  rcases hx with ⟨c1, c2, rfl⟩ | ⟨c1, c2, hc_half, rfl⟩ | ⟨c1, rfl⟩ | rfl
  · rcases hy with ⟨d1, d2, rfl⟩ | ⟨d1, d2, _, rfl⟩ | ⟨d1, rfl⟩ | rfl
    · have hr : (-1 : ℝ) = c * (-1) := by simpa using hr01
      have hc1 : c = 1 := by linarith
      have h20 : c1 = d1 := by simpa [hc1] using congrFun hsnd 0
      have h21 : c2 = d2 := by simpa [hc1] using congrFun hsnd 1
      rw [h20, h21]
    · simp at hr01
    · simp at hr01
    · simp at hr01
  · rcases hy with ⟨d1, d2, rfl⟩ | ⟨d1, d2, hd_half, rfl⟩ | ⟨d1, rfl⟩ | rfl
    · have hr : (0 : ℝ) = c * (-1) := by simpa using hr01
      exact False.elim (hc (by linarith))
    · obtain ⟨g0, hg0, rfl⟩ := hg
      obtain ⟨s, t, θ, rfl⟩ := (LieAlgebra.Euclidean.mem_euclidean2InnerAutSet_iff g0).mp hg0
      have hfst := congrArg Prod.fst hgx
      simp only [LieEquiv.prodCongr_apply, LieEquiv.trans_apply, Prod.smul_fst, Prod.fst_add,
        algX1_fst, algX3_fst, algX5_fst, smul_zero, add_zero] at hfst
      have hp0_fix : LieAlgebra.Euclidean.expAdInl (s • ![1, 0] + t • ![0, 1])
          (LieAlgebra.Euclidean.p0 ℝ) = LieAlgebra.Euclidean.p0 ℝ := by ext1 <;> simp
      rw [hp0_fix, LieAlgebra.Euclidean.orthEquiv_rot2_p0] at hfst
      have hleft0 : Real.cos θ = c := by
        simpa using congrArg (fun z : LieAlgebra.Euclidean (Fin 2) ℝ ↦ z.left 0) hfst
      have hleft1 : Real.sin θ = 0 := by
        simpa using congrArg (fun z : LieAlgebra.Euclidean (Fin 2) ℝ ↦ z.left 1) hfst
      have hc_sq : c ^ 2 = 1 := by
        rw [← hleft0]; simpa [hleft1] using Real.sin_sq_add_cos_sq θ
      have h20 : c1 = c * d1 := by simpa using congrFun hsnd 0
      have h21 : c2 = c * d2 := by simpa using congrFun hsnd 1
      rcases sq_eq_one_iff.mp hc_sq with rfl | rfl
      · simp only [one_mul] at h20 h21; rw [h20, h21]
      · have hd10 : d1 = 0 := by
          rcases hc_half with _ | ⟨_, _⟩ <;> rcases hd_half with _ | ⟨_, _⟩ <;> linarith
        have hc10 : c1 = 0 := by linarith
        have hc20 : c2 = 0 := by
          rcases hc_half with _ | ⟨_, _⟩ <;> rcases hd_half with _ | ⟨_, _⟩ <;> linarith
        have hd20 : d2 = 0 := by linarith
        rw [hc10, hc20, hd10, hd20]
    · exact absurd (hfst_eq_zero.mpr (by simp)) (algX1_add_fst_ne_zero c1 c2)
    · exact absurd (hfst_eq_zero.mpr (by simp)) (algX1_add_fst_ne_zero c1 c2)
  · rcases hy with ⟨d1, d2, rfl⟩ | ⟨d1, d2, _, rfl⟩ | ⟨d1, rfl⟩ | rfl
    · exact absurd (hfst_eq_zero.mp (by simp)) (algX4_add_fst_ne_zero d1 d2)
    · exact absurd (hfst_eq_zero.mp (by simp)) (algX1_add_fst_ne_zero d1 d2)
    · have h20 : (1 : ℝ) = c := by simpa using congrFun hsnd 0
      have h21 : c1 = c * d1 := by simpa using congrFun hsnd 1
      rw [← h20, one_mul] at h21; rw [h21]
    · have h20 : (1 : ℝ) = 0 := by simpa using congrFun hsnd 0
      norm_num at h20
  · rcases hy with ⟨d1, d2, rfl⟩ | ⟨d1, d2, _, rfl⟩ | ⟨d1, rfl⟩ | rfl
    · exact absurd (hfst_eq_zero.mp (by simp)) (algX4_add_fst_ne_zero d1 d2)
    · exact absurd (hfst_eq_zero.mp (by simp)) (algX1_add_fst_ne_zero d1 d2)
    · have h20 : (0 : ℝ) = c := by simpa using congrFun hsnd 0
      exact False.elim (hc h20.symm)
    · rfl

/-- **Main optimal one-dimensional vector system theorem**: `repairedOptimalVectors` is an
Ovsiannikov optimal one-dimensional system for `SymmetryAlg` under `innerAutSet`. -/
theorem isOptimalOneDimSystem_repairedOptimalVectors :
    LieAlgebra.IsOptimalOneDimSystem innerAutSet repairedOptimalVectors :=
  ⟨fun _ hv ↦ repairedOptimalVectors_ne_zero hv,
    fun _ hx ↦ exists_innerAut_repairedOptimalVectors hx,
    fun _ hx _ hy hrel ↦ eq_of_conjugate_repairedOptimalVectors hx hy hrel⟩

/-- **Main optimal one-dimensional subalgebra system theorem**: `repairedOptimalSubalgebras` is an
optimal system of one-dimensional Lie subalgebras of `SymmetryAlg` under `innerAutSet`. -/
theorem isOptimalSubalgebraSystem_repairedOptimalSubalgebras :
    LieSubalgebra.IsOptimalSubalgebraSystem innerAutSet
      (LieAlgebra.oneDimSubalgebras ℝ SymmetryAlg) repairedOptimalSubalgebras :=
  isOptimalOneDimSystem_repairedOptimalVectors.isOptimalSubalgebraSystem
    isAutSubgroup_innerAutSet.refl_mem

/-- Unrestricted four-branch vector family obtained by dropping the half-space restriction in
branch 2 of `repairedOptimalVectors`. -/
def unrestrictedOptimalVectors : Set SymmetryAlg :=
  {v | (∃ c1 c2 : ℝ, v = algX4 + c1 • algX3 + c2 • algX5) ∨
    (∃ c1 c2 : ℝ, v = algX1 + c1 • algX3 + c2 • algX5) ∨
    (∃ c1 : ℝ, v = algX3 + c1 • algX5) ∨ v = algX5}

theorem unrestrictedOptimalVectors_def :
    unrestrictedOptimalVectors =
      {v | (∃ c1 c2 : ℝ, v = algX4 + c1 • algX3 + c2 • algX5) ∨
        (∃ c1 c2 : ℝ, v = algX1 + c1 • algX3 + c2 • algX5) ∨
        (∃ c1 : ℝ, v = algX3 + c1 • algX5) ∨ v = algX5} := rfl

/-- Inclusion of `repairedOptimalVectors` into `unrestrictedOptimalVectors`. -/
theorem repairedOptimalVectors_subset_unrestrictedOptimalVectors :
    repairedOptimalVectors ⊆ unrestrictedOptimalVectors := by
  rintro v (h1 | ⟨c1, c2, _, rfl⟩ | h3 | h4) <;>
    [exact Or.inl h1; exact Or.inr (Or.inl ⟨c1, c2, rfl⟩);
     exact Or.inr (Or.inr (Or.inl h3)); exact Or.inr (Or.inr (Or.inr h4))]

/-- Completeness of the unrestricted four-branch family `unrestrictedOptimalVectors`. -/
theorem exists_mem_unrestrictedOptimalVectors {x : SymmetryAlg} (hx : x ≠ 0) :
    ∃ y ∈ unrestrictedOptimalVectors, ∃ g ∈ innerAutSet, ∃ c : ℝ, c ≠ 0 ∧ g x = c • y := by
  obtain ⟨y, hy, g, hg, c, hc, hgx⟩ := isOptimalOneDimSystem_repairedOptimalVectors.2.1 x hx
  exact ⟨y, repairedOptimalVectors_subset_unrestrictedOptimalVectors hy, g, hg, c, hc, hgx⟩

/-- Rotation by `π` conjugates `algX1 + algX3` into `(-1) • (algX1 - algX3)`. -/
theorem adFlowX4_pi_algX1_add_algX3 :
    adFlowX4 Real.pi (algX1 + algX3) = (-1 : ℝ) • (algX1 - algX3) := by
  simp only [map_add, adFlowX4_algX1, adFlowX4_algX3, Real.cos_pi, Real.sin_pi]
  simp only [neg_smul, one_smul, zero_smul, sub_zero, smul_sub]
  abel

/-- Non-irredundancy of `unrestrictedOptimalVectors`: `algX1 + algX3` and `algX1 - algX3` are
distinct conjugate elements in branch 2. -/
theorem not_isOptimalOneDimSystem_unrestrictedOptimalVectors :
    ¬ LieAlgebra.IsOptimalOneDimSystem innerAutSet unrestrictedOptimalVectors := by
  intro hopt
  have hmem1 : algX1 + algX3 ∈ unrestrictedOptimalVectors := Or.inr (Or.inl ⟨1, 0, by simp⟩)
  have hmem2 : algX1 - algX3 ∈ unrestrictedOptimalVectors :=
    Or.inr (Or.inl ⟨-1, 0, by simp [sub_eq_add_neg]⟩)
  have heq := hopt.2.2 (algX1 + algX3) hmem1 (algX1 - algX3) hmem2
    ⟨adFlowX4 Real.pi, adFlowX4_mem_innerAutSet Real.pi, -1, by norm_num,
      adFlowX4_pi_algX1_add_algX3⟩
  have h2 : (1 : ℝ) = -1 := by simpa using congrArg (fun v ↦ basisAlg.repr v 2) heq
  norm_num at h2

/-- The four-branch list literally printed in Theorem `\label{sub}` of `ViscoelasticEQ.tex`. -/
def printedOptimalVectors : Set SymmetryAlg :=
  {v | (∃ c1 c2 : ℝ, v = algX1 + c1 • algX3 + c2 • algX5) ∨
    (∃ c1 c2 : ℝ, v = algX3 + c1 • algX3 + c2 • algX5) ∨
    (∃ c1 c2 : ℝ, v = algX4 + c1 • algX3 + c2 • algX5) ∨
    (∃ c1 : ℝ, v = algX3 + c1 • algX5)}

theorem printedOptimalVectors_def :
    printedOptimalVectors =
      {v | (∃ c1 c2 : ℝ, v = algX1 + c1 • algX3 + c2 • algX5) ∨
        (∃ c1 c2 : ℝ, v = algX3 + c1 • algX3 + c2 • algX5) ∨
        (∃ c1 c2 : ℝ, v = algX4 + c1 • algX3 + c2 • algX5) ∨
        (∃ c1 : ℝ, v = algX3 + c1 • algX5)} := rfl

/-- `printedOptimalVectors` contains `0` (branch 2 at `c₁ = -1, c₂ = 0`). -/
theorem zero_mem_printedOptimalVectors : (0 : SymmetryAlg) ∈ printedOptimalVectors :=
  Or.inr (Or.inl ⟨-1, 0, by simp⟩)

/-- Overlap between branches 2 and 4 of `printedOptimalVectors`: `X₃ + c₁ X₅` belongs to both
branches. -/
theorem printedOptimalVectors_branch2_overlap_branch4 (c1 : ℝ) :
    (∃ a b : ℝ, algX3 + c1 • algX5 = algX3 + a • algX3 + b • algX5) ∧
      (∃ a : ℝ, algX3 + c1 • algX5 = algX3 + a • algX5) :=
  ⟨⟨0, c1, by simp⟩, ⟨c1, rfl⟩⟩

/-- Branch 4 alone (`{X₃ + c₁ X₅}`) fails to represent `X₅` under `innerAutSet`. -/
theorem not_exists_conjugate_branch4_algX5 :
    ¬ ∃ c1 : ℝ, ∃ g ∈ innerAutSet, ∃ c : ℝ, c ≠ 0 ∧ g algX5 = c • (algX3 + c1 • algX5) := by
  rintro ⟨c1, g, hg, c, hc, hgx⟩
  have h2 := congrArg (fun v ↦ (v : SymmetryAlg).2 0) hgx
  rw [innerAutSet_apply_snd hg algX5] at h2
  have h0c : (0 : ℝ) = c := by simpa using h2
  exact hc h0c.symm

/-- `printedOptimalVectors` is not an optimal one-dimensional system (it contains `0`). -/
theorem not_isOptimalOneDimSystem_printedOptimalVectors :
    ¬ LieAlgebra.IsOptimalOneDimSystem innerAutSet printedOptimalVectors := fun hopt ↦
  hopt.1 0 zero_mem_printedOptimalVectors rfl

/-- The subalgebra image of `printedOptimalVectors` is not an optimal subalgebra system (it
contains `⊥`). -/
theorem not_isOptimalSubalgebraSystem_printedOptimalSubalgebras :
    ¬ LieSubalgebra.IsOptimalSubalgebraSystem innerAutSet
      (LieAlgebra.oneDimSubalgebras ℝ SymmetryAlg)
      ((fun v ↦ LieAlgebra.oneDimSubalgebra ℝ v) '' printedOptimalVectors) := by
  intro hopt
  have hbot : (⊥ : LieSubalgebra ℝ SymmetryAlg) ∈
      LieAlgebra.oneDimSubalgebras ℝ SymmetryAlg :=
    hopt.1 ⟨0, zero_mem_printedOptimalVectors, LieAlgebra.oneDimSubalgebra_zero ℝ⟩
  obtain ⟨x, hx0, hbot_eq⟩ :=
    (LieAlgebra.mem_oneDimSubalgebras_iff (⊥ : LieSubalgebra ℝ SymmetryAlg)).mp hbot
  have hx : x ∈ (⊥ : LieSubalgebra ℝ SymmetryAlg) := by
    rw [hbot_eq]; exact (LieAlgebra.mem_oneDimSubalgebra_iff ℝ x x).mpr ⟨1, one_smul ℝ x⟩
  exact hx0 ((LieSubalgebra.mem_bot x).mp hx)

/-- The intended four-branch list from the Section 3 proof (replacing branch 2's `X₃` with `X₂`). -/
def intendedOptimalVectors : Set SymmetryAlg :=
  {v | (∃ c1 c2 : ℝ, v = algX1 + c1 • algX3 + c2 • algX5) ∨
    (∃ c1 c2 : ℝ, v = algX2 + c1 • algX3 + c2 • algX5) ∨
    (∃ c1 c2 : ℝ, v = algX4 + c1 • algX3 + c2 • algX5) ∨
    (∃ c1 : ℝ, v = algX3 + c1 • algX5)}

theorem intendedOptimalVectors_def :
    intendedOptimalVectors =
      {v | (∃ c1 c2 : ℝ, v = algX1 + c1 • algX3 + c2 • algX5) ∨
        (∃ c1 c2 : ℝ, v = algX2 + c1 • algX3 + c2 • algX5) ∨
        (∃ c1 c2 : ℝ, v = algX4 + c1 • algX3 + c2 • algX5) ∨
        (∃ c1 : ℝ, v = algX3 + c1 • algX5)} := rfl

/-- Rotation by `π / 2` maps `algX2` onto `algX1`. -/
theorem adFlowX4_pi_div_two_algX2 : adFlowX4 (Real.pi / 2) algX2 = algX1 := by
  simp [adFlowX4_algX2, Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- Incompleteness of `intendedOptimalVectors`: `algX5` is not conjugate under `innerAutSet` to
any nonzero multiple of any element of `intendedOptimalVectors`. -/
theorem not_exists_conjugate_intendedOptimalVectors_algX5 :
    ¬ ∃ y ∈ intendedOptimalVectors, ∃ g ∈ innerAutSet, ∃ c : ℝ, c ≠ 0 ∧ g algX5 = c • y := by
  rintro ⟨y, hy, g, hg, c, hc, hgx⟩
  have h1 : (g algX5).1 = 0 := by
    obtain ⟨g0, _, rfl⟩ := hg
    change g0 algX5.1 = 0
    rw [algX5_fst, map_zero]
  have hsnd : algX5.2 = c • y.2 := by
    simpa [innerAutSet_apply_snd hg algX5] using congrArg Prod.snd hgx
  have hy1 : y.1 = 0 := by
    have hcy : c • y.1 = 0 := by
      have hfst := congrArg Prod.fst hgx; rw [h1] at hfst; exact hfst.symm
    exact (smul_eq_zero.mp hcy).resolve_left hc
  rcases hy with ⟨c1, c2, rfl⟩ | ⟨c1, c2, rfl⟩ | ⟨c1, c2, rfl⟩ | ⟨c1, rfl⟩
  · exact algX1_add_fst_ne_zero c1 c2 hy1
  · have h1' := congrArg (fun z : LieAlgebra.Euclidean (Fin 2) ℝ ↦ z.left 1) hy1; simp at h1'
  · exact algX4_add_fst_ne_zero c1 c2 hy1
  · have h20 : (0 : ℝ) = c := by simpa using congrFun hsnd 0
    exact hc h20.symm

/-- `intendedOptimalVectors` is not an optimal one-dimensional system (both completeness on `X₅`
and irredundancy via `adFlowX4 (π / 2) X₂ = X₁` fail). -/
theorem not_isOptimalOneDimSystem_intendedOptimalVectors :
    ¬ LieAlgebra.IsOptimalOneDimSystem innerAutSet intendedOptimalVectors := fun hopt ↦
  not_exists_conjugate_intendedOptimalVectors_algX5 (hopt.2.1 algX5 algX5_ne_zero)

/-- The subalgebra image of `intendedOptimalVectors` is not an optimal subalgebra system. -/
theorem not_isOptimalSubalgebraSystem_intendedOptimalSubalgebras :
    ¬ LieSubalgebra.IsOptimalSubalgebraSystem innerAutSet
      (LieAlgebra.oneDimSubalgebras ℝ SymmetryAlg)
      ((fun v ↦ LieAlgebra.oneDimSubalgebra ℝ v) '' intendedOptimalVectors) := by
  intro hopt
  have hX5_mem : LieAlgebra.oneDimSubalgebra ℝ algX5 ∈
      LieAlgebra.oneDimSubalgebras ℝ SymmetryAlg :=
    (LieAlgebra.mem_oneDimSubalgebras_iff _).mpr ⟨algX5, algX5_ne_zero, rfl⟩
  obtain ⟨H', ⟨y, hy, rfl⟩, g, hg, hmap⟩ := hopt.2.1 _ hX5_mem
  rw [LieAlgebra.map_oneDimSubalgebra] at hmap
  have hgx_ne : g algX5 ≠ 0 := fun h0 ↦ algX5_ne_zero (g.injective (h0.trans (map_zero g).symm))
  obtain ⟨c, hc, hy_eq⟩ := (LieAlgebra.oneDimSubalgebra_eq_iff hgx_ne).mp hmap
  exact not_exists_conjugate_intendedOptimalVectors_algX5
    ⟨y, hy, g, hg, c⁻¹, inv_ne_zero hc, by
      rw [hy_eq, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩

end Papers.arxiv_2110_06849
