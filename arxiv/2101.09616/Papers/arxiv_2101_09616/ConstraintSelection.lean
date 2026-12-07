module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajay B. Harish, Vijay Nandurdikar, Shubham
   Deshpande, Stephanie Andress, "Mathematics of stable tensegrity structures",
   arXiv:2101.09616, https://arxiv.org/abs/2101.09616, DOI: https://doi.org/10.46298/jtcam.7337.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Dual.Defs
public import Papers.arxiv_2101_09616.ShapeCoordinates
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# Constraint Vector Selection, Biggest-Triangle Minors, and Spanning Convexity

This module formalizes Subsections 2.2 ("Constraint vectors") and 2.3 ("Linear constraints and
convexity") of Ajay B. Harish, Vijay Nandurdikar, Shubham Deshpande, and Stephanie R. Andress,
*Mathematics of stable tensegrity structures* (`arXiv:2101.09616v4`), under standard Lean axioms:

* **Standard joint-axis basis and fixed-pair singularity**: `jointAxisBasisVec`, compatibility with
  `configLinearEquivFlat`, linear independence and spanning, existence of a nontrivial rigid-body
  motion fixing any two joints $i, j$, and singularity of `shapeJacobianMatrix P v` whenever all
  $3N - 6$ constraint vectors vanish at two distinct joints (including `discardFirstTwoJointsVec`).
* **Biggest-triangle vs. pairwise-distance selection**: `triangleSqArea`, Lagrange sum-of-squares
  identity, collinearity characterization, existence and non-collinearity of ordered area
  maximizers, and `pairDistCounterexampleConfig` showing that maximizing $\|P_j - P_i\|$ over
  $0 \le i < j < k < N$ can uniquely select a collinear triple.
* **Triangle restriction $[A \mid B \mid C]$, $\binom{6}{3} = 20$ minors, and $3N \times 3N$ lift**:
  `triangleTransBlock`, `triangleRotBlock`, `triangleStdBlock`, `triangleCombinedMatrix`,
  `triangleNineMatrix`, determinant discrepancy of `printedTriangleRotBlock` on a collinear triple,
  equivalence between non-collinearity of $\{P_i, P_j, P_k\}$ and existence of a nonzero $9 \times
  9$ minor, $|\det|$-preserving lift `triangleConstraintVec`, and global rank-$3N$ equivalence.
* **Linear constraints and spanning convexity**: `mixedConstraintCone`, `IsSpanningConvex`, Stiemke
  equivalence `mixedConstraintCone g f = {0} ↔ IsSpanningConvex g f` on finite-dimensional real
  vector spaces, coordinate functionals `dotFunctional`, and concrete benchmarks.

## Main declarations

* `Papers.arxiv_2101_09616.jointAxisBasisVec`,
  `Papers.arxiv_2101_09616.configLinearEquivFlat_jointAxisBasisVec`,
  `Papers.arxiv_2101_09616.linearIndependent_jointAxisBasisVec`,
  `Papers.arxiv_2101_09616.span_range_jointAxisBasisVec`,
  `Papers.arxiv_2101_09616.exists_rigidBodyCombo_eq_zero_at_pair`,
  `Papers.arxiv_2101_09616.exists_rigidBodyCombo_ne_zero_fixing_pair`,
  `Papers.arxiv_2101_09616.not_linearIndependent_shapeBasisVec_of_eq_zero_at_pair`,
  `Papers.arxiv_2101_09616.det_shapeJacobianMatrix_eq_zero_of_eq_zero_at_pair`,
  `Papers.arxiv_2101_09616.rank_shapeJacobianMatrix_lt_of_eq_zero_at_pair`,
  `Papers.arxiv_2101_09616.discardFirstTwoJointsVec`,
  `Papers.arxiv_2101_09616.det_shapeJacobianMatrix_discardFirstTwoJointsVec_eq_zero`.
* `Papers.arxiv_2101_09616.triangleSqArea`, `Papers.arxiv_2101_09616.triangleSqArea_nonneg`,
  `Papers.arxiv_2101_09616.triangleSqArea_eq_zero_iff_collinear`,
  `Papers.arxiv_2101_09616.exists_max_triangleSqArea_noncollinear`,
  `Papers.arxiv_2101_09616.pairDistCounterexampleConfig`,
  `Papers.arxiv_2101_09616.unique_max_pairDist_collinear_triple`.
* `Papers.arxiv_2101_09616.triangleTransBlock`, `Papers.arxiv_2101_09616.triangleRotBlock`,
  `Papers.arxiv_2101_09616.triangleStdBlock`, `Papers.arxiv_2101_09616.triangleCombinedMatrix`,
  `Papers.arxiv_2101_09616.triangleNineMatrix`, `Papers.arxiv_2101_09616.choose_six_three`,
  `Papers.arxiv_2101_09616.printedTriangleRotBlock_collinear_det_ne_zero`,
  `Papers.arxiv_2101_09616.card_three_subsets_fin_six`,
  `Papers.arxiv_2101_09616.card_orderEmbedding_fin_three_fin_six`,
  `Papers.arxiv_2101_09616.exists_triangleNineMatrix_det_ne_zero_iff_not_collinear`,
  `Papers.arxiv_2101_09616.triangleConstraintVec`,
  `Papers.arxiv_2101_09616.abs_det_shapeJacobianMatrix_triangleConstraintVec`,
  `Papers.arxiv_2101_09616.rank_shapeJacobianMatrix_triangleConstraintVec_eq_iff`,
  `Papers.arxiv_2101_09616.exists_stdBasis_shapeJacobianMatrix_rank_eq_iff_not_collinear`.
* `Papers.arxiv_2101_09616.mixedConstraintCone`, `Papers.arxiv_2101_09616.IsSpanningConvex`,
  `Papers.arxiv_2101_09616.mixedConstraintCone_eq_singleton_zero_iff_isSpanningConvex`,
  `Papers.arxiv_2101_09616.dotFunctional`,
  `Papers.arxiv_2101_09616.mixedConstraintCone_dotFunctional_eq_singleton_zero_iff`.

## Source correspondence

* `Section2/section2.tex`, Subsection 2.2 (L102–158): Eq. (13), fixed-pair singularity, Eq. (14)
  vs. biggest-triangle area selection, Eqs. (15)–(16), the $\binom{6}{3} = 20$ minor test, and the
  full $3N \times 3N$ Jacobian lift.
* `Section2/section2.tex`, Subsection 2.3 (L159–182): Eqs. (17)–(19) (`mixedConstraintCone`,
  `IsSpanningConvex`, `mixedConstraintCone_eq_singleton_zero_iff_isSpanningConvex`,
  `dotFunctional`).

## Formalization Notes

* `Section2/section2.tex`, L103, Eq. (13) (L105), L108 (`arXiv:2101.09616v4`): $\mathbf{v}_{N-1}$
  is printed for $\mathbf{v}_{3N-1}$, and the last two vectors of Eq. (13) print an extra top $1$.
* `Section2/section2.tex`, Eq. (14) (L110–113, `arXiv:2101.09616v4`): maximizing $\|p_j - p_i\|$
  over $0 \le i < j < k < N$ can uniquely select a collinear triple
  (`unique_max_pairDist_collinear_triple`); repaired via `triangleSqArea`.
* `Section2/section2.tex`, L120 and Eq. (16) (L133–143, `arXiv:2101.09616v4`): L120 swaps the
  prose labels of $[A]$ and $[B]$ and writes $[C]_{(9 \times 3)}$ for $[C]_{(9 \times 6)}$, and
  Eq. (16) prints $+x_m$ instead of $-x_m$ in entry $(3, 2)$ of each block of $[B]$
  (`printedTriangleRotBlock_collinear_det_ne_zero`).
* `Section2/section2.tex`, L178 and Eq. (19) (L180, `arXiv:2101.09616v4`): $\mathbf{g}^{c-1}$ is
  printed for the final inequality functional $\mathbf{f}^{c-1}$.
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix

namespace Papers.arxiv_2101_09616

/-! ### Internal evaluation and index-splitting helpers -/

private lemma rigidBodyVec_zero {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidBodyVec P 0 = rigidTranslationVec N 0 := rfl
private lemma rigidBodyVec_one {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidBodyVec P 1 = rigidTranslationVec N 1 := rfl
private lemma rigidBodyVec_two {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidBodyVec P 2 = rigidTranslationVec N 2 := rfl
private lemma rigidBodyVec_three {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidBodyVec P 3 = rigidRotationVec P 0 := rfl
private lemma rigidBodyVec_four {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidBodyVec P 4 = rigidRotationVec P 1 := rfl
private lemma rigidBodyVec_five {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) :
    rigidBodyVec P 5 = rigidRotationVec P 2 := rfl

private lemma shapeBasisVec_of_lt {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (v : Fin (3 * N - 6) → (Fin N → EuclideanSpace ℝ (Fin 3))) (k : Fin (3 * N)) (hk : k.1 < 6) :
    shapeBasisVec P v k = rigidBodyVec P ⟨k.1, hk⟩ := by
  change (if h : k.1 < 6 then rigidBodyVec P ⟨k.1, h⟩ else v ⟨k.1 - 6, by omega⟩) = _
  split_ifs; rfl

private lemma shapeBasisVec_of_not_lt {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (v : Fin (3 * N - 6) → (Fin N → EuclideanSpace ℝ (Fin 3))) (k : Fin (3 * N)) (hk : ¬ k.1 < 6) :
    shapeBasisVec P v k = v ⟨k.1 - 6, by omega⟩ := by
  change (if h : k.1 < 6 then rigidBodyVec P ⟨k.1, h⟩ else v ⟨k.1 - 6, by omega⟩) = _
  split_ifs; rfl

private lemma linearIndependent_shapeBasisVec_iff_det_ne_zero {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (v : Fin (3 * N - 6) → (Fin N → EuclideanSpace ℝ (Fin 3))) :
    LinearIndependent ℝ (shapeBasisVec P v) ↔ (shapeJacobianMatrix P v).det ≠ 0 :=
  (linearIndependent_shapeBasisVec_tfae P v).out 1 2

private lemma linearIndependent_shapeBasisVec_iff_rank_eq {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (v : Fin (3 * N - 6) → (Fin N → EuclideanSpace ℝ (Fin 3))) :
    LinearIndependent ℝ (shapeBasisVec P v) ↔ (shapeJacobianMatrix P v).rank = 3 * N :=
  (linearIndependent_shapeBasisVec_tfae P v).out 1 3

private lemma rigidBodyCombo_coord {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (c : Fin 6 → ℝ) (m : Fin N) :
    rigidBodyCombo P c m = !₂[c 0 + c 4 * P m 2 + c 5 * P m 1, c 1 + c 3 * P m 2 - c 5 * P m 0,
      c 2 - c 3 * P m 1 - c 4 * P m 0] := by
  ext a; rw [rigidBodyCombo_def, Fin.sum_univ_six]
  fin_cases a <;> simp [rigidBodyVec_zero, rigidBodyVec_one, rigidBodyVec_two,
    rigidBodyVec_three, rigidBodyVec_four, rigidBodyVec_five] <;> ring

private def finSplitEquiv {a c : ℕ} (h : a ≤ c) : Fin a ⊕ Fin (c - a) ≃ Fin c where
  toFun := Sum.elim (fun r ↦ ⟨r.1, by omega⟩) (fun m ↦ ⟨a + m.1, by omega⟩)
  invFun k := if hk : k.1 < a then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - a, by omega⟩
  left_inv := by rintro (r | m) <;> [simp; simp [show ¬ (a + m.1 < a) by omega]]
  right_inv k := by dsimp only; split_ifs with hk <;> [(ext; simp); (ext; simp; omega)]

@[simp] private lemma finSplitEquiv_inl {a c : ℕ} (h : a ≤ c) (r : Fin a) :
    finSplitEquiv h (Sum.inl r) = ⟨r.1, by omega⟩ := rfl
@[simp] private lemma finSplitEquiv_inr {a c : ℕ} (h : a ≤ c) (m : Fin (c - a)) :
    finSplitEquiv h (Sum.inr m) = ⟨a + m.1, by omega⟩ := rfl

private def fin36Equiv : Fin 3 ⊕ Fin 6 ≃ Fin 9 where
  toFun := Sum.elim (fun r ↦ ⟨r.1, by omega⟩) (fun c ↦ ⟨3 + c.1, by omega⟩)
  invFun k := if hk : k.1 < 3 then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - 3, by omega⟩
  left_inv := by rintro (r | c) <;> [fin_cases r; fin_cases c] <;> decide
  right_inv k := by fin_cases k <;> decide

@[simp] private lemma fin36Equiv_inl (r : Fin 3) : fin36Equiv (Sum.inl r) = ⟨r.1, by omega⟩ := rfl
@[simp] private lemma fin36Equiv_inr (c) : fin36Equiv (Sum.inr c) = ⟨3 + c.1, by omega⟩ := rfl

private def fin33Equiv : Fin 3 ⊕ Fin 3 ≃ Fin 6 where
  toFun := Sum.elim (fun r ↦ ⟨r.1, by omega⟩) (fun c ↦ ⟨3 + c.1, by omega⟩)
  invFun k := if hk : k.1 < 3 then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - 3, by omega⟩
  left_inv := by rintro (r | c) <;> [fin_cases r; fin_cases c] <;> decide
  right_inv k := by fin_cases k <;> decide

@[simp] private lemma fin33Equiv_inl (r : Fin 3) : fin33Equiv (Sum.inl r) = ⟨r.1, by omega⟩ := rfl
@[simp] private lemma fin33Equiv_inr (c) : fin33Equiv (Sum.inr c) = ⟨3 + c.1, by omega⟩ := rfl

private lemma exists_smul_of_cross_eq_zero {d w : EuclideanSpace ℝ (Fin 3)} (hd : d ≠ 0)
    (h01 : d 0 * w 1 - d 1 * w 0 = 0) (h12 : d 1 * w 2 - d 2 * w 1 = 0)
    (h20 : d 2 * w 0 - d 0 * w 2 = 0) : ∃ r : ℝ, w = r • d := by
  have hd_coord : d 0 ≠ 0 ∨ d 1 ≠ 0 ∨ d 2 ≠ 0 := by
    by_contra hz; push Not at hz; exact hd (by ext a; fin_cases a <;> simp [hz])
  rcases hd_coord with hd0 | hd1 | hd2
  · exact ⟨w 0 / d 0, by ext a; fin_cases a <;> simp <;> field_simp <;> linarith⟩
  · exact ⟨w 1 / d 1, by ext a; fin_cases a <;> simp <;> field_simp <;> linarith⟩
  · exact ⟨w 2 / d 2, by ext a; fin_cases a <;> simp <;> field_simp <;> linarith⟩

/-! ### Standard joint-axis basis vectors and failure of discarding two full joints -/

/-- Standard basis vector in `Fin N → EuclideanSpace ℝ (Fin 3)` placing the unit vector along axis
`a` at joint `i` and `0` at all other joints. -/
noncomputable def jointAxisBasisVec {N : ℕ} (i : Fin N) (a : Fin 3) :
    Fin N → EuclideanSpace ℝ (Fin 3) :=
  Pi.single i (EuclideanSpace.single a 1)

/-- Definitional unfolding of `jointAxisBasisVec`. -/
theorem jointAxisBasisVec_def {N : ℕ} (i : Fin N) (a : Fin 3) :
    jointAxisBasisVec i a = Pi.single i (EuclideanSpace.single a 1) := rfl

/-- Coordinate evaluation of `jointAxisBasisVec i a` at joint `j` and axis `b`. -/
@[simp, grind =]
theorem jointAxisBasisVec_apply {N : ℕ} (i : Fin N) (a : Fin 3) (j : Fin N) (b : Fin 3) :
    jointAxisBasisVec i a j b = if j = i ∧ b = a then 1 else 0 := by
  rw [jointAxisBasisVec_def]
  by_cases hj : j = i <;> [subst hj; skip] <;> simp [*, Pi.single_eq_same, PiLp.single_apply]

/-- Joint-level evaluation of `jointAxisBasisVec i a` at `j ≠ i`. -/
theorem jointAxisBasisVec_of_ne {N : ℕ} {i j : Fin N} (a : Fin 3) (h : j ≠ i) :
    jointAxisBasisVec i a j = 0 := by rw [jointAxisBasisVec_def, Pi.single_eq_of_ne h]

/-- Flattened coordinate image of `jointAxisBasisVec i a` under `configLinearEquivFlat N`. -/
@[simp, grind =]
theorem configLinearEquivFlat_jointAxisBasisVec {N : ℕ} (i : Fin N) (a : Fin 3) :
    configLinearEquivFlat N (jointAxisBasisVec i a) = Pi.single (flatCoordIndex i a) 1 := by
  apply (configLinearEquivFlat N).symm.injective; ext j b
  rw [LinearEquiv.symm_apply_apply, configLinearEquivFlat_symm_apply, jointAxisBasisVec_apply,
    Pi.single_apply]
  have hidx : flatCoordIndex j b = flatCoordIndex i a ↔ j = i ∧ b = a := by
    simp only [Fin.ext_iff, val_flatCoordIndex]; have := a.2; have := b.2; omega
  simp only [hidx]

private def flatPairEquiv (N : ℕ) : Fin N × Fin 3 ≃ Fin (3 * N) where
  toFun p := flatCoordIndex p.1 p.2
  invFun k := (⟨k.1 / 3, by omega⟩, ⟨k.1 % 3, by omega⟩)
  left_inv := fun ⟨i, a⟩ ↦ by have := a.2; ext <;> simp [val_flatCoordIndex]; omega
  right_inv k := by ext; simp only [val_flatCoordIndex]; exact Nat.div_add_mod k.1 3

/-- The $3N$ standard joint-axis basis vectors are $\mathbb{R}$-linearly independent. -/
theorem linearIndependent_jointAxisBasisVec (N : ℕ) :
    LinearIndependent ℝ (fun p : Fin N × Fin 3 ↦ jointAxisBasisVec p.1 p.2) := by
  rw [← (configLinearEquivFlat N).toLinearMap.linearIndependent_iff (configLinearEquivFlat N).ker]
  have hcomp : ((configLinearEquivFlat N).toLinearMap ∘
      fun p : Fin N × Fin 3 ↦ jointAxisBasisVec p.1 p.2) =
      ⇑(Pi.basisFun ℝ (Fin (3 * N))) ∘ flatPairEquiv N := by
    ext p k; simp [Pi.basisFun_apply, flatPairEquiv]
  rw [hcomp]
  exact (Pi.basisFun ℝ (Fin (3 * N))).linearIndependent.comp
    (flatPairEquiv N) (flatPairEquiv N).injective

/-- The $3N$ standard joint-axis basis vectors span `Fin N → EuclideanSpace ℝ (Fin 3)`. -/
theorem span_range_jointAxisBasisVec (N : ℕ) :
    Submodule.span ℝ (Set.range fun p : Fin N × Fin 3 ↦ jointAxisBasisVec p.1 p.2) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card (linearIndependent_jointAxisBasisVec N),
    (configLinearEquivFlat N).finrank_eq, Module.finrank_pi, Fintype.card_prod]
  simp [mul_comm]

private def evalJointAxis {N : ℕ} (i : Fin N) (a : Fin 3) :
    (Fin N → EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ :=
  { toFun := fun u ↦ u i a, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp] private lemma evalJointAxis_apply {N : ℕ} (i : Fin N) (a : Fin 3)
    (u : Fin N → EuclideanSpace ℝ (Fin 3)) : evalJointAxis i a u = u i a := rfl

private noncomputable def pairFixingRigidCoeffs {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin N) : Fin 6 → ℝ :=
  let d : EuclideanSpace ℝ (Fin 3) :=
    if P j - P i = 0 then EuclideanSpace.single 0 1 else P j - P i
  ![d 1 * P i 2 - d 2 * P i 1, d 2 * P i 0 - d 0 * P i 2, d 0 * P i 1 - d 1 * P i 0,
    d 0, -d 1, d 2]

private lemma pairFixingRigidCoeffs_ne_zero {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin N) : pairFixingRigidCoeffs P i j ≠ 0 := by
  let d := if P j - P i = 0 then EuclideanSpace.single (0 : Fin 3) (1 : ℝ) else P j - P i
  have hd : d ≠ 0 := by
    dsimp only [d]; split_ifs with h0; · exact fun h ↦ by simpa using congrArg (· 0) h
    exact h0
  intro hc; apply hd; ext a; fin_cases a
  exacts [congrFun hc 3, by simpa [pairFixingRigidCoeffs, d] using congrFun hc 4, congrFun hc 5]

private lemma rigidBodyCombo_pairFixingRigidCoeffs {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i j m : Fin N) :
    rigidBodyCombo P (pairFixingRigidCoeffs P i j) m =
      let d : EuclideanSpace ℝ (Fin 3) :=
        if P j - P i = 0 then EuclideanSpace.single 0 1 else P j - P i
      !₂[d 2 * (P m 1 - P i 1) - d 1 * (P m 2 - P i 2),
         d 0 * (P m 2 - P i 2) - d 2 * (P m 0 - P i 0),
         d 1 * (P m 0 - P i 0) - d 0 * (P m 1 - P i 1)] := by
  rw [rigidBodyCombo_coord]; ext a; fin_cases a <;> simp [pairFixingRigidCoeffs] <;> ring

/-- For any $N$, any pair of joints `i, j : Fin N`, and any configuration `P`, there exists a
nonzero six-tuple `c : Fin 6 → ℝ` whose rigid-body motion `rigidBodyCombo P c` vanishes at `i` and
`j`. -/
theorem exists_rigidBodyCombo_eq_zero_at_pair {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin N) :
    ∃ c : Fin 6 → ℝ, c ≠ 0 ∧ rigidBodyCombo P c i = 0 ∧ rigidBodyCombo P c j = 0 := by
  refine ⟨pairFixingRigidCoeffs P i j, pairFixingRigidCoeffs_ne_zero P i j, ?_, ?_⟩
  · rw [rigidBodyCombo_pairFixingRigidCoeffs]; ext a; fin_cases a <;> simp
  · rw [rigidBodyCombo_pairFixingRigidCoeffs]; dsimp only; split_ifs with hji
    · ext a; fin_cases a <;> simp [sub_eq_zero.mp hji]
    · ext a; fin_cases a <;> simp <;> ring

/-- If some third joint `k` is not collinear with `P i` and `P j`, there exists a nonzero
rigid-body displacement `rigidBodyCombo P c ≠ 0` that fixes both `P i` and `P j`. -/
theorem exists_rigidBodyCombo_ne_zero_fixing_pair {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin N)
    (h : ∃ k : Fin N, ¬ Collinear ℝ ({P i, P j, P k} : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ c : Fin 6 → ℝ,
      c ≠ 0 ∧ rigidBodyCombo P c ≠ 0 ∧ rigidBodyCombo P c i = 0 ∧ rigidBodyCombo P c j = 0 := by
  obtain ⟨k, hnk⟩ := h
  have hij_ne : P j - P i ≠ 0 := fun h0 ↦ by
    rw [sub_eq_zero.mp h0, Set.insert_idem] at hnk; exact hnk (collinear_pair ℝ (P i) (P k))
  refine ⟨pairFixingRigidCoeffs P i j, pairFixingRigidCoeffs_ne_zero P i j, fun hcomb ↦ hnk ?_,
    by rw [rigidBodyCombo_pairFixingRigidCoeffs]; ext a; fin_cases a <;> simp,
    by rw [rigidBodyCombo_pairFixingRigidCoeffs]; dsimp only;
       rw [ite_eq_right_iff.mpr fun h0 ↦ (hij_ne h0).elim]; ext a; fin_cases a <;> simp <;> ring⟩
  have hk0 := congrFun hcomb k
  rw [rigidBodyCombo_pairFixingRigidCoeffs] at hk0; dsimp only at hk0
  rw [ite_eq_right_iff.mpr fun h0 ↦ (hij_ne h0).elim] at hk0
  have h0 : (P j - P i) 2 * (P k - P i) 1 - (P j - P i) 1 * (P k - P i) 2 = 0 := by
    simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hk0
  have h1 : (P j - P i) 0 * (P k - P i) 2 - (P j - P i) 2 * (P k - P i) 0 = 0 := by
    simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hk0
  have h2 : (P j - P i) 1 * (P k - P i) 0 - (P j - P i) 0 * (P k - P i) 1 = 0 := by
    simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hk0
  obtain ⟨r, hr⟩ := exists_smul_of_cross_eq_zero (d := P j - P i) (w := P k - P i) hij_ne
    (by linarith) (by linarith) (by linarith)
  rw [collinear_iff_of_mem (Set.mem_insert (P i) _)]
  refine ⟨P j - P i, fun p hp ↦ ?_⟩
  rcases hp with rfl | rfl | rfl
  exacts [⟨0, by simp⟩, ⟨1, by simp [vadd_eq_add]⟩,
    ⟨r, by rw [show P k = (P k - P i) + P i by simp, hr, vadd_eq_add]⟩]

/-- Whenever all $3N - 6$ constraint vectors `v m` vanish at two distinct joints `i ≠ j`, the
combined $3N$-vector family `shapeBasisVec P v` is linearly dependent for every `P`. -/
theorem not_linearIndependent_shapeBasisVec_of_eq_zero_at_pair {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) {i j : Fin N} (hij : i ≠ j)
    (v : Fin (3 * N - 6) → (Fin N → EuclideanSpace ℝ (Fin 3)))
    (hv : ∀ m : Fin (3 * N - 6), v m i = 0 ∧ v m j = 0) :
    ¬ LinearIndependent ℝ (shapeBasisVec P v) := by
  intro hli; have h6 : 6 ≤ 3 * N := by omega
  obtain ⟨c, hc_ne, hci, hcj⟩ := exists_rigidBodyCombo_eq_zero_at_pair P i j
  let w : Option (Fin (3 * N - 6)) → (Fin N → EuclideanSpace ℝ (Fin 3))
    | none => rigidBodyCombo P c | some m => v m
  have hw_li : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    let coeff (k : Fin (3 * N)) : ℝ :=
      if hk : k.1 < 6 then g none * c ⟨k.1, hk⟩ else g (some ⟨k.1 - 6, by omega⟩)
    have hsum : ∑ k : Fin (3 * N), coeff k • shapeBasisVec P v k = 0 := by
      rw [← (finSplitEquiv h6).sum_comp, Fintype.sum_sum_type]
      have hleft : (∑ r : Fin 6,
          coeff (finSplitEquiv h6 (Sum.inl r)) • shapeBasisVec P v (finSplitEquiv h6 (Sum.inl r))) =
          g none • rigidBodyCombo P c := by
        rw [rigidBodyCombo_def, Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [shapeBasisVec_of_lt P v _ r.2]; simp [coeff, r.2, mul_smul]
      have hright : (∑ m : Fin (3 * N - 6),
          coeff (finSplitEquiv h6 (Sum.inr m)) • shapeBasisVec P v (finSplitEquiv h6 (Sum.inr m))) =
          ∑ m : Fin (3 * N - 6), g (some m) • v m := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hm : ¬ (finSplitEquiv h6 (Sum.inr m)).1 < 6 := by simp
        rw [shapeBasisVec_of_not_lt P v _ hm]; simp [coeff, show ¬ (6 + m.1 < 6) by omega]
      rw [hleft, hright]; simpa [w, Fintype.sum_option] using hg
    have hcoeff := Fintype.linearIndependent_iff.mp hli coeff hsum
    have hgnone : g none = 0 := by
      by_contra hgn; apply hc_ne; ext r; have hr := hcoeff ⟨r.1, by omega⟩
      simp only [coeff, r.2, ↓reduceDIte, mul_eq_zero] at hr; exact hr.resolve_left hgn
    rintro (_ | m)
    · exact hgnone
    · simpa [coeff, show ¬ (6 + m.1 < 6) by omega] using hcoeff ⟨6 + m.1, by omega⟩
  let extFam : Option (Fin (3 * N - 6)) ⊕ (Fin 3 ⊕ Fin 3) → (Fin N → EuclideanSpace ℝ (Fin 3)) :=
    Sum.elim w (Sum.elim (jointAxisBasisVec i) (jointAxisBasisVec j))
  have hw_ij : ∀ x : Option (Fin (3 * N - 6)), w x i = 0 ∧ w x j = 0 := by
    rintro (_ | m); exacts [⟨hci, hcj⟩, hv m]
  have hext_li : LinearIndependent ℝ extFam := by
    rw [Fintype.linearIndependent_iff]; intro f hf
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hf
    have hα : ∀ a : Fin 3, f (Sum.inr (Sum.inl a)) = 0 := fun a ↦ by
      have hpt := congrArg (evalJointAxis i a) hf
      simp only [map_add, map_sum, map_smul, map_zero, smul_eq_mul, evalJointAxis_apply, extFam,
        Sum.elim_inl, Sum.elim_inr, jointAxisBasisVec_apply, hij, false_and, ↓reduceIte, mul_zero,
        Finset.sum_const_zero, add_zero] at hpt
      have hw0 : ∑ x : Option (Fin (3 * N - 6)), f (Sum.inl x) * w x i a = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [(hw_ij x).1]; simp
      rw [hw0, zero_add] at hpt; simpa [Fin.sum_univ_three] using hpt
    have hβ : ∀ a : Fin 3, f (Sum.inr (Sum.inr a)) = 0 := fun a ↦ by
      have hpt := congrArg (evalJointAxis j a) hf
      simp only [map_add, map_sum, map_smul, map_zero, smul_eq_mul, evalJointAxis_apply, extFam,
        Sum.elim_inl, Sum.elim_inr, jointAxisBasisVec_apply, hij.symm, false_and, ↓reduceIte,
        mul_zero, Finset.sum_const_zero, zero_add] at hpt
      have hw0 : ∑ x : Option (Fin (3 * N - 6)), f (Sum.inl x) * w x j a = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [(hw_ij x).2]; simp
      rw [hw0, zero_add] at hpt; simpa [Fin.sum_univ_three] using hpt
    have hγ_sum : ∑ x : Option (Fin (3 * N - 6)), f (Sum.inl x) • w x = 0 := by
      have hα0 : ∑ a : Fin 3, f (Sum.inr (Sum.inl a)) • extFam (Sum.inr (Sum.inl a)) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by rw [hα a, zero_smul]
      have hβ0 : ∑ a : Fin 3, f (Sum.inr (Sum.inr a)) • extFam (Sum.inr (Sum.inr a)) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by rw [hβ a, zero_smul]
      rwa [hα0, hβ0, add_zero, add_zero] at hf
    have hγ := Fintype.linearIndependent_iff.mp hw_li (fun x ↦ f (Sum.inl x)) hγ_sum
    rintro (x | (a | a)); exacts [hγ x, hα a, hβ a]
  have hcard := hext_li.fintype_card_le_finrank
  have hfinrank : Module.finrank ℝ (Fin N → EuclideanSpace ℝ (Fin 3)) = 3 * N := by
    rw [(configLinearEquivFlat N).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, hfinrank] at hcard; omega

/-- If all $3N - 6$ constraint vectors vanish at `i ≠ j`, `(shapeJacobianMatrix P v).det = 0`. -/
theorem det_shapeJacobianMatrix_eq_zero_of_eq_zero_at_pair {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) {i j : Fin N} (hij : i ≠ j)
    (v : Fin (3 * N - 6) → (Fin N → EuclideanSpace ℝ (Fin 3)))
    (hv : ∀ m : Fin (3 * N - 6), v m i = 0 ∧ v m j = 0) :
    (shapeJacobianMatrix P v).det = 0 := by
  by_contra hdet
  exact not_linearIndependent_shapeBasisVec_of_eq_zero_at_pair P hij v hv
    ((linearIndependent_shapeBasisVec_iff_det_ne_zero P v).mpr hdet)

/-- If all $3N - 6$ constraint vectors vanish at `i ≠ j`, then
`(shapeJacobianMatrix P v).rank < 3 * N`. -/
theorem rank_shapeJacobianMatrix_lt_of_eq_zero_at_pair {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) {i j : Fin N} (hij : i ≠ j)
    (v : Fin (3 * N - 6) → (Fin N → EuclideanSpace ℝ (Fin 3)))
    (hv : ∀ m : Fin (3 * N - 6), v m i = 0 ∧ v m j = 0) :
    (shapeJacobianMatrix P v).rank < 3 * N := by
  refine lt_of_le_of_ne (by simpa using Matrix.rank_le_width (shapeJacobianMatrix P v)) fun hr ↦
    not_linearIndependent_shapeBasisVec_of_eq_zero_at_pair P hij v hv
      ((linearIndependent_shapeBasisVec_iff_rank_eq P v).mpr hr)

/-- Concrete $(3N - 6)$-vector family discarding the six basis vectors at joints `0` and `1`. -/
noncomputable def discardFirstTwoJointsVec {N : ℕ} (hN : 2 ≤ N)
    (m : Fin (3 * N - 6)) : Fin N → EuclideanSpace ℝ (Fin 3) :=
  jointAxisBasisVec ⟨m.1 / 3 + 2, by omega⟩ ⟨m.1 % 3, by omega⟩

/-- Definitional unfolding of `discardFirstTwoJointsVec`. -/
theorem discardFirstTwoJointsVec_def {N : ℕ} (hN : 2 ≤ N) (m : Fin (3 * N - 6)) :
    discardFirstTwoJointsVec hN m =
      jointAxisBasisVec ⟨m.1 / 3 + 2, by omega⟩ ⟨m.1 % 3, by omega⟩ := rfl

private lemma discardFirstTwoJointsVec_zero_one {N : ℕ} (hN : 2 ≤ N) (m : Fin (3 * N - 6)) :
    discardFirstTwoJointsVec hN m ⟨0, by omega⟩ = 0 ∧
      discardFirstTwoJointsVec hN m ⟨1, by omega⟩ = 0 :=
  ⟨jointAxisBasisVec_of_ne _ (Fin.ne_of_val_ne (by dsimp; omega)),
   jointAxisBasisVec_of_ne _ (Fin.ne_of_val_ne (by dsimp; omega))⟩

/-- Discarding the first six basis vectors never yields a linearly independent shape basis. -/
theorem not_linearIndependent_shapeBasisVec_discardFirstTwoJointsVec {N : ℕ} (hN : 2 ≤ N)
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ¬ LinearIndependent ℝ (shapeBasisVec P (discardFirstTwoJointsVec hN)) :=
  not_linearIndependent_shapeBasisVec_of_eq_zero_at_pair P
    (Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by omega)) _ (discardFirstTwoJointsVec_zero_one hN)

/-- Discarding the first six standard basis vectors yields zero shape Jacobian determinant. -/
theorem det_shapeJacobianMatrix_discardFirstTwoJointsVec_eq_zero {N : ℕ} (hN : 2 ≤ N)
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (shapeJacobianMatrix P (discardFirstTwoJointsVec hN)).det = 0 :=
  det_shapeJacobianMatrix_eq_zero_of_eq_zero_at_pair P
    (Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by omega)) _ (discardFirstTwoJointsVec_zero_one hN)

/-- Discarding the first six standard basis vectors yields shape Jacobian rank `< 3 * N`. -/
theorem rank_shapeJacobianMatrix_discardFirstTwoJointsVec_lt {N : ℕ} (hN : 2 ≤ N)
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (shapeJacobianMatrix P (discardFirstTwoJointsVec hN)).rank < 3 * N :=
  rank_shapeJacobianMatrix_lt_of_eq_zero_at_pair P
    (Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by omega)) _ (discardFirstTwoJointsVec_zero_one hN)

/-! ### Biggest-triangle area selection vs. pairwise-distance counterexample -/

/-- Four times the squared area of $\triangle P_i P_j P_k$ in $\mathbb{R}^3$. -/
noncomputable def triangleSqArea {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (i j k : Fin N) : ℝ :=
  ‖P j - P i‖ ^ 2 * ‖P k - P i‖ ^ 2 - ⟪P j - P i, P k - P i⟫_ℝ ^ 2

/-- Definitional unfolding of `triangleSqArea`. -/
theorem triangleSqArea_def {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i j k : Fin N) :
    triangleSqArea P i j k =
      ‖P j - P i‖ ^ 2 * ‖P k - P i‖ ^ 2 - ⟪P j - P i, P k - P i⟫_ℝ ^ 2 := rfl

/-- Three-dimensional Lagrange identity expressing `triangleSqArea P i j k` as a sum of squares. -/
theorem triangleSqArea_eq_sum_sq {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (i j k : Fin N) :
    triangleSqArea P i j k =
      ((P j 0 - P i 0) * (P k 1 - P i 1) - (P j 1 - P i 1) * (P k 0 - P i 0)) ^ 2 +
      ((P j 1 - P i 1) * (P k 2 - P i 2) - (P j 2 - P i 2) * (P k 1 - P i 1)) ^ 2 +
      ((P j 2 - P i 2) * (P k 0 - P i 0) - (P j 0 - P i 0) * (P k 2 - P i 2)) ^ 2 := by
  rw [triangleSqArea_def, ← real_inner_self_eq_norm_sq (P j - P i),
    ← real_inner_self_eq_norm_sq (P k - P i)]
  simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_three]; ring

/-- `triangleSqArea P i j k` is always nonnegative. -/
theorem triangleSqArea_nonneg {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i j k : Fin N) :
    0 ≤ triangleSqArea P i j k := by rw [triangleSqArea_eq_sum_sq]; positivity

private lemma crossMinors_eq_zero_iff_collinear {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (i j k : Fin N) :
    (((P j 0 - P i 0) * (P k 1 - P i 1) - (P j 1 - P i 1) * (P k 0 - P i 0) = 0 ∧
      (P j 1 - P i 1) * (P k 2 - P i 2) - (P j 2 - P i 2) * (P k 1 - P i 1) = 0) ∧
      (P j 2 - P i 2) * (P k 0 - P i 0) - (P j 0 - P i 0) * (P k 2 - P i 2) = 0) ↔
      Collinear ℝ ({P i, P j, P k} : Set (EuclideanSpace ℝ (Fin 3))) := by
  constructor
  · rintro ⟨⟨hm01, hm12⟩, hm20⟩
    rw [collinear_iff_of_mem (Set.mem_insert (P i) _)]
    by_cases hu : P j - P i = 0
    · refine ⟨P k - P i, fun p hp ↦ ?_⟩
      rcases hp with rfl | rfl | rfl
      exacts [⟨0, by simp⟩, ⟨0, by simp [sub_eq_zero.mp hu]⟩, ⟨1, by simp [vadd_eq_add]⟩]
    · obtain ⟨r, hr⟩ := exists_smul_of_cross_eq_zero (d := P j - P i) (w := P k - P i) hu
        (by simpa using hm01) (by simpa using hm12) (by simpa using hm20)
      refine ⟨P j - P i, fun p hp ↦ ?_⟩
      rcases hp with rfl | rfl | rfl
      exacts [⟨0, by simp⟩, ⟨1, by simp [vadd_eq_add]⟩,
        ⟨r, by rw [show P k = (P k - P i) + P i by simp, hr, vadd_eq_add]⟩]
  · intro hcol
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_insert (P i) _)).mp hcol
    obtain ⟨rj, hrj⟩ := hv (P j) (by simp); obtain ⟨rk, hrk⟩ := hv (P k) (by simp)
    have hu_eq : ∀ a : Fin 3, P j a - P i a = rj * v a := fun a ↦ by
      have ha := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x a) hrj
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha; linarith
    have hw_eq : ∀ a : Fin 3, P k a - P i a = rk * v a := fun a ↦ by
      have ha := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x a) hrk
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha; linarith
    simp only [hu_eq, hw_eq]; exact ⟨⟨by ring, by ring⟩, by ring⟩

/-- `triangleSqArea P i j k` vanishes if and only if `{P i, P j, P k}` is collinear. -/
theorem triangleSqArea_eq_zero_iff_collinear {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (i j k : Fin N) :
    triangleSqArea P i j k = 0 ↔
      Collinear ℝ ({P i, P j, P k} : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [triangleSqArea_eq_sum_sq, ← crossMinors_eq_zero_iff_collinear]
  set a := (P j 0 - P i 0) * (P k 1 - P i 1) - (P j 1 - P i 1) * (P k 0 - P i 0)
  set b := (P j 1 - P i 1) * (P k 2 - P i 2) - (P j 2 - P i 2) * (P k 1 - P i 1)
  set c := (P j 2 - P i 2) * (P k 0 - P i 0) - (P j 0 - P i 0) * (P k 2 - P i 2)
  refine ⟨fun hsum ↦ ?_, fun ⟨⟨ha, hb⟩, hc⟩ ↦ by rw [ha, hb, hc]; ring⟩
  exact ⟨⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]),
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c])⟩,
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c])⟩

private lemma exists_ordered_triple_not_collinear {N : ℕ}
    {P : Fin N → EuclideanSpace ℝ (Fin 3)} (hncol : ¬ Collinear ℝ (Set.range P)) :
    ∃ i j k : Fin N, i < j ∧ j < k ∧
      ¬ Collinear ℝ ({P i, P j, P k} : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hex : ∃ a b c : Fin N,
      ¬ Collinear ℝ ({P a, P b, P c} : Set (EuclideanSpace ℝ (Fin 3))) := by
    by_contra hall; push Not at hall; apply hncol
    by_cases hconst : ∀ a b : Fin N, P a = P b
    · by_cases hN0 : N = 0
      · subst hN0; rw [Set.range_eq_empty]; exact collinear_empty ℝ _
      · let i₀ : Fin N := ⟨0, by omega⟩
        refine (collinear_singleton ℝ (P i₀)).subset ?_
        rintro _ ⟨a, rfl⟩; exact Set.mem_singleton_iff.mpr (hconst a i₀)
    · push Not at hconst; obtain ⟨i₀, j₀, hij₀⟩ := hconst
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨P i₀, P j₀ - P i₀, ?_⟩; rintro _ ⟨k, rfl⟩
      obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_insert (P i₀) _)).mp (hall i₀ j₀ k)
      obtain ⟨rj, hrj⟩ := hv (P j₀) (by simp); obtain ⟨rk, hrk⟩ := hv (P k) (by simp)
      by_cases hrj0 : rj = 0
      · exfalso; apply hij₀; simp [hrj0] at hrj; exact hrj.symm
      · refine ⟨rk / rj, ?_⟩; ext a
        have hj := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x a) hrj
        have hka := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x a) hrk
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul] at hj hka ⊢; field_simp; linear_combination rj * hka - rk * hj
  obtain ⟨a, b, c, habc⟩ := hex
  have hab : a ≠ b := fun h ↦ by
    subst h; rw [Set.insert_idem] at habc; exact habc (collinear_pair _ _ _)
  have hac : a ≠ c := fun h ↦ by
    subst h; have hset : ({P a, P b, P a} : Set _) = {P a, P b} := by ext; simp [or_comm]
    rw [hset] at habc; exact habc (collinear_pair _ _ _)
  have hbc : b ≠ c := fun h ↦ by
    subst h; have hset : ({P a, P b, P b} : Set _) = {P a, P b} := by ext; simp
    rw [hset] at habc; exact habc (collinear_pair _ _ _)
  let s : Finset (Fin N) := {a, b, c}
  have hs : s.card = 3 := by simp [s, hab, hac, hbc]
  let emb := s.orderEmbOfFin hs
  refine ⟨emb 0, emb 1, emb 2, emb.strictMono (by decide), emb.strictMono (by decide), ?_⟩
  have himg : ({emb 0, emb 1, emb 2} : Finset (Fin N)) = s := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem s hs _
    · simp [hs, emb.injective.ne (show (0 : Fin 3) ≠ 1 by decide),
        emb.injective.ne (show (0 : Fin 3) ≠ 2 by decide),
        emb.injective.ne (show (1 : Fin 3) ≠ 2 by decide)]
  have hset : ({P (emb 0), P (emb 1), P (emb 2)} : Set (EuclideanSpace ℝ (Fin 3))) =
      {P a, P b, P c} := by
    simpa [s, Set.image_insert_eq, Set.image_singleton] using
      congrArg (fun t : Finset (Fin N) ↦ P '' (t : Set (Fin N))) himg
  rwa [hset]

/-- Every triple dominating `triangleSqArea` over all ordered triples on a non-collinear `P` is
non-collinear. -/
theorem not_collinear_of_max_triangleSqArea {N : ℕ}
    {P : Fin N → EuclideanSpace ℝ (Fin 3)} (hncol : ¬ Collinear ℝ (Set.range P)) {i j k : Fin N}
    (hmax : ∀ i' j' k' : Fin N, i' < j' → j' < k' →
      triangleSqArea P i' j' k' ≤ triangleSqArea P i j k) :
    ¬ Collinear ℝ ({P i, P j, P k} : Set (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨i₀, j₀, k₀, hi₀, hj₀, hnc₀⟩ := exists_ordered_triple_not_collinear hncol
  have hpos₀ : 0 < triangleSqArea P i₀ j₀ k₀ :=
    lt_of_le_of_ne (triangleSqArea_nonneg P i₀ j₀ k₀)
      (Ne.symm ((triangleSqArea_eq_zero_iff_collinear P i₀ j₀ k₀).not.mpr hnc₀))
  exact (triangleSqArea_eq_zero_iff_collinear P i j k).not.mp
    (lt_of_lt_of_le hpos₀ (hmax i₀ j₀ k₀ hi₀ hj₀)).ne'

/-- On any non-collinear configuration `P`, an ordered maximizer `i < j < k` of `triangleSqArea`
exists, and every ordered maximizer is non-collinear. -/
theorem exists_max_triangleSqArea_noncollinear {N : ℕ}
    {P : Fin N → EuclideanSpace ℝ (Fin 3)} (hncol : ¬ Collinear ℝ (Set.range P)) :
    (∃ i j k : Fin N, i < j ∧ j < k ∧
      (∀ i' j' k' : Fin N, i' < j' → j' < k' →
        triangleSqArea P i' j' k' ≤ triangleSqArea P i j k) ∧
      ¬ Collinear ℝ ({P i, P j, P k} : Set (EuclideanSpace ℝ (Fin 3)))) ∧
    (∀ i j k : Fin N, i < j → j < k →
      (∀ i' j' k' : Fin N, i' < j' → j' < k' →
        triangleSqArea P i' j' k' ≤ triangleSqArea P i j k) →
      ¬ Collinear ℝ ({P i, P j, P k} : Set (EuclideanSpace ℝ (Fin 3)))) := by
  obtain ⟨i₀, j₀, k₀, hi₀, hj₀, -⟩ := exists_ordered_triple_not_collinear hncol
  let S : Finset (Fin N × Fin N × Fin N) :=
    Finset.univ.filter fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2
  obtain ⟨⟨i, j, k⟩, hmem, hmaxS⟩ := S.exists_max_image (fun t ↦ triangleSqArea P t.1 t.2.1 t.2.2)
    ⟨(i₀, j₀, k₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀, hj₀⟩⟩
  obtain ⟨-, hij, hjk⟩ := Finset.mem_filter.mp hmem
  have hmax : ∀ i' j' k' : Fin N, i' < j' → j' < k' →
      triangleSqArea P i' j' k' ≤ triangleSqArea P i j k := fun i' j' k' hi' hj' ↦
    hmaxS (i', j', k') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi', hj'⟩)
  exact ⟨⟨i, j, k, hij, hjk, hmax, not_collinear_of_max_triangleSqArea hncol hmax⟩,
    fun _ _ _ _ _ hm ↦ not_collinear_of_max_triangleSqArea hncol hm⟩

/-- Four-joint non-collinear configuration on which maximizing `‖P j - P i‖` over `i < j < k`
uniquely selects a collinear triple. -/
noncomputable def pairDistCounterexampleConfig : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[(1 : ℝ), 1 / 2, 0], !₂[0, 0, 0], !₂[2, 0, 0], !₂[1, 0, 0]]

/-- `(1, 2, 3)` is the unique strict maximizer of `‖P j - P i‖` over `i < j < k` on
`pairDistCounterexampleConfig`, yet `{P 1, P 2, P 3}` is collinear while `Set.range P` is not. -/
theorem unique_max_pairDist_collinear_triple :
    let P := pairDistCounterexampleConfig
    ¬ Collinear ℝ (Set.range P) ∧
      (∀ i j k : Fin 4, i < j → j < k → (i, j, k) ≠ (1, 2, 3) →
        ‖P j - P i‖ < ‖P 2 - P 1‖) ∧
      Collinear ℝ ({P 1, P 2, P 3} : Set (EuclideanSpace ℝ (Fin 3))) := by
  dsimp only; refine ⟨?_, ?_, ?_⟩
  · intro hcol
    have h0 := (triangleSqArea_eq_zero_iff_collinear pairDistCounterexampleConfig 0 1 2).mpr
      (hcol.subset (by rintro _ (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩))
    rw [triangleSqArea_eq_sum_sq] at h0; simp [pairDistCounterexampleConfig] at h0; norm_num at h0
  · intro i j k hij hjk hne
    have hlt_sq : ‖pairDistCounterexampleConfig j - pairDistCounterexampleConfig i‖ ^ 2 <
        ‖pairDistCounterexampleConfig 2 - pairDistCounterexampleConfig 1‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.sub_apply,
        RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp_all [pairDistCounterexampleConfig] <;> norm_num
    nlinarith [norm_nonneg (pairDistCounterexampleConfig j - pairDistCounterexampleConfig i),
      norm_nonneg (pairDistCounterexampleConfig 2 - pairDistCounterexampleConfig 1)]
  · rw [← triangleSqArea_eq_zero_iff_collinear, triangleSqArea_eq_sum_sq]
    simp [pairDistCounterexampleConfig]

/-! ### Triangle restriction blocks, $\binom{6}{3} = 20$ minors, and $3N \times 3N$ lift -/

/-- Three-point selector mapping `0, 1, 2` to joints `i, j, k`. -/
def triangleJoint {N : ℕ} (i j k : Fin N) : Fin 3 → Fin N
  | 0 => i | 1 => j | 2 => k

private lemma triangleJoint_injective {N : ℕ} {i j k : Fin N} (hij : i < j) (hjk : j < k) :
    Function.Injective (triangleJoint i j k) := by
  have h12 : i ≠ j := hij.ne; have h13 : i ≠ k := (hij.trans hjk).ne; have h23 : j ≠ k := hjk.ne
  intro b₁ b₂ h; fin_cases b₁ <;> fin_cases b₂ <;> simp_all [triangleJoint]

private lemma triangleJoint_mem {N : ℕ} (i j k : Fin N) (b : Fin 3) :
    triangleJoint i j k b = i ∨ triangleJoint i j k b = j ∨ triangleJoint i j k b = k := by
  fin_cases b <;> simp [triangleJoint]

/-- Single-joint $3 \times 3$ rotation generator block with columns `(0, z, -y)^T`, `(z, 0, -x)^T`,
and `(y, -x, 0)^T`. -/
noncomputable def singleJointRotBlock (p : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, p 2, p 1], ![p 2, 0, -p 0], ![-p 1, -p 0, 0]]

/-- The $9 \times 3$ translation restriction block stacking three $3 \times 3$ identity matrices. -/
def triangleTransBlock : Matrix (Fin 9) (Fin 3) ℝ :=
  Matrix.of fun r c ↦ if r.1 % 3 = c.1 then 1 else 0

/-- Definitional unfolding of `triangleTransBlock`. -/
theorem triangleTransBlock_def :
    triangleTransBlock = Matrix.of fun r c ↦ if r.1 % 3 = c.1 then (1 : ℝ) else 0 := rfl

/-- The $9 \times 3$ rotation restriction block on joints `(i, j, k)`. -/
noncomputable def triangleRotBlock {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (i j k : Fin N) : Matrix (Fin 9) (Fin 3) ℝ :=
  Matrix.of fun r c ↦
    singleJointRotBlock (P (triangleJoint i j k ⟨r.1 / 3, by omega⟩)) ⟨r.1 % 3, by omega⟩ c

/-- Definitional unfolding of `triangleRotBlock`. -/
theorem triangleRotBlock_def {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i j k : Fin N) :
    triangleRotBlock P i j k = Matrix.of fun r c ↦
      singleJointRotBlock (P (triangleJoint i j k ⟨r.1 / 3, by omega⟩)) ⟨r.1 % 3, by omega⟩ c :=
  rfl

/-- The $9 \times 6$ standard-basis restriction block (`0` on joint `i`, $I_6$ on `{j, k}`). -/
def triangleStdBlock : Matrix (Fin 9) (Fin 6) ℝ :=
  Matrix.of fun r c ↦ if r.1 = c.1 + 3 then 1 else 0

/-- Definitional unfolding of `triangleStdBlock`. -/
theorem triangleStdBlock_def :
    triangleStdBlock = Matrix.of fun r c ↦ if r.1 = c.1 + 3 then (1 : ℝ) else 0 := rfl

/-- Combined $9 \times 12$ triangle restriction matrix `[A | B | C]`. -/
noncomputable def triangleCombinedMatrix {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (i j k : Fin N) : Matrix (Fin 9) (Fin 12) ℝ :=
  Matrix.of fun r c ↦
    if hc3 : c.1 < 3 then triangleTransBlock r ⟨c.1, hc3⟩
    else if hc6 : c.1 < 6 then triangleRotBlock P i j k r ⟨c.1 - 3, by omega⟩
    else triangleStdBlock r ⟨c.1 - 6, by omega⟩

/-- The $9 \times 9$ submatrix keeping all $6$ rigid-body columns and `keep : Fin 3 ↪o Fin 6` of
`triangleStdBlock`. -/
noncomputable def triangleNineMatrix {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (i j k : Fin N) (keep : Fin 3 ↪o Fin 6) : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun r c ↦
    if hc3 : c.1 < 3 then triangleTransBlock r ⟨c.1, hc3⟩
    else if hc6 : c.1 < 6 then triangleRotBlock P i j k r ⟨c.1 - 3, by omega⟩
    else triangleStdBlock r (keep ⟨c.1 - 6, by omega⟩)

/-- Definitional unfolding of `triangleNineMatrix`. -/
theorem triangleNineMatrix_def {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (i j k : Fin N) (keep : Fin 3 ↪o Fin 6) :
    triangleNineMatrix P i j k keep = Matrix.of fun r c ↦
      if hc3 : c.1 < 3 then triangleTransBlock r ⟨c.1, hc3⟩
      else if hc6 : c.1 < 6 then triangleRotBlock P i j k r ⟨c.1 - 3, by omega⟩
      else triangleStdBlock r (keep ⟨c.1 - 6, by omega⟩) := rfl

/-- Variant of the $9 \times 3$ rotation block with `+x_m` in entry `(2, 1)` of each block. -/
noncomputable def printedTriangleRotBlock {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (i j k : Fin N) : Matrix (Fin 9) (Fin 3) ℝ :=
  Matrix.of fun r c ↦
    let p := P (triangleJoint i j k ⟨r.1 / 3, by omega⟩)
    (![![0, p 2, p 1], ![p 2, 0, -p 0], ![-p 1, p 0, 0]] : Matrix (Fin 3) (Fin 3) ℝ)
      ⟨r.1 % 3, by omega⟩ c

/-- Corresponding $9 \times 9$ submatrix built from `printedTriangleRotBlock`. -/
noncomputable def printedTriangleNineMatrix {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (i j k : Fin N) (keep : Fin 3 ↪o Fin 6) : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun r c ↦
    if hc3 : c.1 < 3 then triangleTransBlock r ⟨c.1, hc3⟩
    else if hc6 : c.1 < 6 then printedTriangleRotBlock P i j k r ⟨c.1 - 3, by omega⟩
    else triangleStdBlock r (keep ⟨c.1 - 6, by omega⟩)

/-- Combinatorial count $\binom{6}{3} = 20$. -/
theorem choose_six_three : Nat.choose 6 3 = 20 := by decide

/-- There are exactly $20$ three-element subsets of `Fin 6`. -/
theorem card_three_subsets_fin_six :
    Fintype.card {s : Finset (Fin 6) // s.card = 3} = 20 := by
  have heq : Fintype.card {s : Finset (Fin 6) // s.card = 3} =
      ((Finset.univ : Finset (Fin 6)).powersetCard 3).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
        invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide

/-- Equivalence between $3$-element subsets of `Fin 6` and `Fin 3 ↪o Fin 6`. -/
def threeSubsetsFinSixEquivOrderEmb : {s : Finset (Fin 6) // s.card = 3} ≃ (Fin 3 ↪o Fin 6) where
  toFun s := s.1.orderEmbOfFin s.2
  invFun e := ⟨Finset.univ.map e.toEmbedding, by simp⟩
  left_inv s := by ext x; simp
  right_inv e := (Finset.orderEmbOfFin_unique' (by simp) fun x ↦ by simp).symm

/-- There are exactly $20$ strictly increasing column selections `Fin 3 ↪o Fin 6`. -/
theorem card_orderEmbedding_fin_three_fin_six : Fintype.card (Fin 3 ↪o Fin 6) = 20 := by
  rw [← Fintype.card_congr threeSubsetsFinSixEquivOrderEmb, card_three_subsets_fin_six]

/-! ### Block determinant reduction of `triangleNineMatrix` -/

private noncomputable def triangleDiffRotBlock {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (i j k : Fin N) : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun r c ↦
    if hr : r.1 < 3 then singleJointRotBlock (P j - P i) ⟨r.1, hr⟩ c
    else singleJointRotBlock (P k - P i) ⟨r.1 - 3, by have := r.2; omega⟩ c

private lemma det_nineWithCustomRot_eq_sixBlock (B : Matrix (Fin 9) (Fin 3) ℝ)
    (keep : Fin 3 ↪o Fin 6) :
    (Matrix.of fun (r c : Fin 9) ↦
      if hc3 : c.1 < 3 then triangleTransBlock r ⟨c.1, hc3⟩
      else if hc6 : c.1 < 6 then B r ⟨c.1 - 3, by omega⟩
      else triangleStdBlock r (keep ⟨c.1 - 6, by omega⟩)).det =
    (Matrix.of fun (r c : Fin 6) ↦
      if hc : c.1 < 3 then
        B ⟨3 + r.1, by omega⟩ ⟨c.1, hc⟩ - B ⟨r.1 % 3, by omega⟩ ⟨c.1, hc⟩
      else if r = keep ⟨c.1 - 3, by omega⟩ then (1 : ℝ) else 0).det := by
  set M : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun r c ↦
    if hc3 : c.1 < 3 then triangleTransBlock r ⟨c.1, hc3⟩
    else if hc6 : c.1 < 6 then B r ⟨c.1 - 3, by omega⟩
    else triangleStdBlock r (keep ⟨c.1 - 6, by omega⟩)
  let J : Matrix (Fin 6) (Fin 3) ℝ := Matrix.of fun r c ↦ if r.1 % 3 = c.1 then 1 else 0
  let M₁₂ : Matrix (Fin 3) (Fin 6) ℝ := Matrix.of fun r c ↦
    if hc : c.1 < 3 then B ⟨r.1, by omega⟩ ⟨c.1, hc⟩ else 0
  let M₂₂ : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun r c ↦
    if hc : c.1 < 3 then B ⟨3 + r.1, by omega⟩ ⟨c.1, hc⟩
    else if r = keep ⟨c.1 - 3, by omega⟩ then 1 else 0
  have hsub : M.submatrix fin36Equiv fin36Equiv =
      Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℝ) M₁₂ J M₂₂ := by
    ext (r | r) (c | c)
    · fin_cases r <;> fin_cases c <;> simp [M, triangleTransBlock_def]
    · fin_cases r <;> fin_cases c <;> simp [M, M₁₂, triangleStdBlock_def]
    · fin_cases r <;> fin_cases c <;> simp [M, J, triangleTransBlock_def]
    · by_cases hc : c.1 < 3
      · have hc3 : ¬ (3 + c.1 < 3) := by omega
        have hc6 : 3 + c.1 < 6 := by omega
        simp [M, M₂₂, hc, hc3, hc6]
      · have hc3 : ¬ (3 + c.1 < 3) := by omega
        have hc6 : ¬ (3 + c.1 < 6) := by omega
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, fin36Equiv_inr, M, M₂₂,
          Matrix.of_apply, triangleStdBlock_def, hc, hc3, hc6, ↓reduceDIte]
        refine if_congr ?_ rfl rfl
        have hidx : (⟨3 + c.1 - 6, by omega⟩ : Fin 3) = ⟨c.1 - 3, by omega⟩ := by ext; dsimp; omega
        rw [Fin.ext_iff, hidx]; omega
  let L : Matrix (Fin 3 ⊕ Fin 6) (Fin 3 ⊕ Fin 6) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 (-J) (1 : Matrix (Fin 6) (Fin 6) ℝ)
  have hLdet : L.det = 1 := by simp [L, Matrix.det_fromBlocks_zero₁₂]
  have hmul : L * M.submatrix fin36Equiv fin36Equiv =
      Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℝ) M₁₂ 0 (M₂₂ - J * M₁₂) := by
    rw [hsub, Matrix.fromBlocks_multiply]; simp [sub_eq_add_neg, add_comm]
  have hdetM : M.det = (M₂₂ - J * M₁₂).det := by
    rw [← Matrix.det_submatrix_equiv_self fin36Equiv M]
    calc (M.submatrix fin36Equiv fin36Equiv).det
        = L.det * (M.submatrix fin36Equiv fin36Equiv).det := by rw [hLdet, one_mul]
      _ = (L * M.submatrix fin36Equiv fin36Equiv).det := (Matrix.det_mul _ _).symm
      _ = (M₂₂ - J * M₁₂).det := by simp [hmul, Matrix.det_fromBlocks_zero₂₁]
  rw [hdetM]; congr 1; ext r c
  simp only [Matrix.sub_apply, Matrix.mul_apply, M₂₂, J, M₁₂, Matrix.of_apply]
  let a₀ : Fin 3 := ⟨r.1 % 3, by omega⟩
  rw [Finset.sum_eq_single a₀]
  · simp only [a₀]; split_ifs <;> ring
  · intro a _ hne; simp [show r.1 % 3 ≠ a.1 from fun hv ↦ hne (Fin.ext hv.symm)]
  · intro hmem; exact (hmem (Finset.mem_univ a₀)).elim

private lemma det_triangleNineMatrix_eq_sixBlock {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i j k : Fin N) (keep : Fin 3 ↪o Fin 6) :
    (triangleNineMatrix P i j k keep).det =
      (Matrix.of fun (r c : Fin 6) ↦
        if hc : c.1 < 3 then triangleDiffRotBlock P i j k r ⟨c.1, hc⟩
        else if r = keep ⟨c.1 - 3, by omega⟩ then (1 : ℝ) else 0).det := by
  rw [triangleNineMatrix_def, det_nineWithCustomRot_eq_sixBlock]
  congr 1; ext r c; simp only [Matrix.of_apply]
  by_cases hc : c.1 < 3
  · rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hc)]
    fin_cases r <;> fin_cases c <;> simp at hc ⊢ <;>
      simp [triangleRotBlock_def, triangleDiffRotBlock, triangleJoint, singleJointRotBlock] <;> ring
  · simp [hc]

private lemma abs_det_triangleNineMatrix_eq_of_disjoint {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i j k : Fin N)
    (keep drop : Fin 3 ↪o Fin 6) (hdisj : ∀ a b : Fin 3, drop a ≠ keep b) :
    |(triangleNineMatrix P i j k keep).det| =
      |((triangleDiffRotBlock P i j k).submatrix drop id).det| := by
  rw [det_triangleNineMatrix_eq_sixBlock]
  set S : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun r c ↦
    if hc : c.1 < 3 then triangleDiffRotBlock P i j k r ⟨c.1, hc⟩
    else if r = keep ⟨c.1 - 3, by omega⟩ then 1 else 0
  have hinj : Function.Injective (Sum.elim drop keep : Fin 3 ⊕ Fin 3 → Fin 6) := by
    rintro (a | a) (b | b) h
    exacts [congrArg Sum.inl (drop.injective h), (hdisj a b h).elim,
      (hdisj b a h.symm).elim, congrArg Sum.inr (keep.injective h)]
  let rowEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6 :=
    Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩)
  rw [← Matrix.abs_det_submatrix_equiv_equiv rowEquiv fin33Equiv S]
  have hblocks : S.submatrix rowEquiv fin33Equiv =
      Matrix.fromBlocks ((triangleDiffRotBlock P i j k).submatrix drop id) 0
        ((triangleDiffRotBlock P i j k).submatrix keep id) (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext (r | r) (c | c)
    · simp [S, rowEquiv, c.2]
    · simp [S, rowEquiv, show ¬ (3 + c.1 < 3) by omega, hdisj r c]
    · simp [S, rowEquiv, c.2]
    · simp [S, rowEquiv, show ¬ (3 + c.1 < 3) by omega, keep.injective.eq_iff, Matrix.one_apply]
  rw [hblocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

private lemma det_triangleNineMatrix_eq_zero_of_collinear {N : ℕ}
    {P : Fin N → EuclideanSpace ℝ (Fin 3)} {i j k : Fin N}
    (hcol : Collinear ℝ ({P i, P j, P k} : Set (EuclideanSpace ℝ (Fin 3))))
    (keep : Fin 3 ↪o Fin 6) : (triangleNineMatrix P i j k keep).det = 0 := by
  let s_drop : Finset (Fin 6) := (Finset.univ.map keep.toEmbedding)ᶜ
  have hs_drop : s_drop.card = 3 := by simp [s_drop, Finset.card_compl]
  let drop : Fin 3 ↪o Fin 6 := s_drop.orderEmbOfFin hs_drop
  have hdisj : ∀ a b : Fin 3, drop a ≠ keep b := fun a b heq ↦ by
    have hmem : drop a ∈ s_drop := Finset.orderEmbOfFin_mem s_drop hs_drop a
    rw [heq] at hmem; simp [s_drop] at hmem
  have habs := abs_det_triangleNineMatrix_eq_of_disjoint P i j k keep drop hdisj
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_insert (P i) _)).mp hcol
  let v' : EuclideanSpace ℝ (Fin 3) := if v = 0 then EuclideanSpace.single 0 1 else v
  have hv'_ne : v' ≠ 0 := by
    dsimp only [v']; split_ifs with hv0
    · exact fun h0 ↦ by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h0
    · exact hv0
  have hsmul (q : EuclideanSpace ℝ (Fin 3)) (hq : q ∈ ({P i, P j, P k} : Set _)) :
      ∃ t : ℝ, q - P i = t • v' := by
    obtain ⟨t, ht⟩ := hv q hq
    refine ⟨if v = 0 then 0 else t, ?_⟩; dsimp only [v']; split_ifs with hv0
    · simp [hv0] at ht; simp [ht]
    · ext a; have ha := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x a) ht
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul] at ha ⊢; linarith
  obtain ⟨rj', huj⟩ := hsmul (P j) (by simp)
  obtain ⟨rk', huk⟩ := hsmul (P k) (by simp)
  let z : Fin 3 → ℝ := ![v' 0, -v' 1, v' 2]
  have hz_ne : z ≠ 0 := fun hz0 ↦ hv'_ne <| by
    ext a; fin_cases a
    exacts [congrFun hz0 0, by simpa [z] using congrFun hz0 1, congrFun hz0 2]
  have hsingle_mul (t : ℝ) (idx : Fin 3) :
      singleJointRotBlock (t • v') idx 0 * v' 0 + singleJointRotBlock (t • v') idx 1 * (-v' 1) +
        singleJointRotBlock (t • v') idx 2 * v' 2 = 0 := by
    fin_cases idx <;> simp [singleJointRotBlock] <;> ring
  have hmul0 : ((triangleDiffRotBlock P i j k).submatrix drop id).mulVec z = 0 := by
    ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Fin.sum_univ_three,
      Pi.zero_apply, triangleDiffRotBlock, Matrix.of_apply, huj, huk, z]
    split_ifs with hr
    · simpa using hsingle_mul rj' ⟨(drop a).1, hr⟩
    · simpa using hsingle_mul rk' ⟨(drop a).1 - 3, by have := (drop a).2; omega⟩
  have hdet0 : ((triangleDiffRotBlock P i j k).submatrix drop id).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨z, hz_ne, hmul0⟩
  rwa [hdet0, abs_zero, abs_eq_zero] at habs

/-- On the collinear triple `![!₂[0, 0, 0], !₂[1, 1, 1], !₂[2, 2, 2]]`, `printedTriangleNineMatrix`
has determinant `2 ≠ 0` at `![3, 4, 5]`, whereas every `triangleNineMatrix` has determinant `0`. -/
theorem printedTriangleRotBlock_collinear_det_ne_zero :
    let P : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      ![!₂[(0 : ℝ), 0, 0], !₂[1, 1, 1], !₂[2, 2, 2]]
    let keep2 : Fin 3 ↪o Fin 6 := ⟨⟨![3, 4, 5], by decide⟩, by decide⟩
    Collinear ℝ ({P 0, P 1, P 2} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      (printedTriangleNineMatrix P 0 1 2 keep2).det = 2 ∧
      (printedTriangleNineMatrix P 0 1 2 keep2).det ≠ 0 ∧
      ∀ keep : Fin 3 ↪o Fin 6, (triangleNineMatrix P 0 1 2 keep).det = 0 := by
  dsimp only
  set P : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![!₂[(0 : ℝ), 0, 0], !₂[1, 1, 1], !₂[2, 2, 2]]
  set keep2 : Fin 3 ↪o Fin 6 := ⟨⟨![3, 4, 5], by decide⟩, by decide⟩
  have hcol : Collinear ℝ ({P 0, P 1, P 2} : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [← triangleSqArea_eq_zero_iff_collinear, triangleSqArea_eq_sum_sq]; simp [P]
  have hdet2 : (printedTriangleNineMatrix P 0 1 2 keep2).det = 2 := by
    change (Matrix.of fun (r c : Fin 9) ↦
      if hc3 : c.1 < 3 then triangleTransBlock r ⟨c.1, hc3⟩
      else if hc6 : c.1 < 6 then printedTriangleRotBlock P 0 1 2 r ⟨c.1 - 3, by omega⟩
      else triangleStdBlock r (keep2 ⟨c.1 - 6, by omega⟩)).det = 2
    rw [det_nineWithCustomRot_eq_sixBlock]
    set S6 : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun r c ↦
      if hc : c.1 < 3 then
        printedTriangleRotBlock P 0 1 2 ⟨3 + r.1, by omega⟩ ⟨c.1, hc⟩ -
          printedTriangleRotBlock P 0 1 2 ⟨r.1 % 3, by omega⟩ ⟨c.1, hc⟩
      else if r = keep2 ⟨c.1 - 3, by omega⟩ then 1 else 0
    have hS6 : S6.submatrix fin33Equiv fin33Equiv =
        Matrix.fromBlocks (Matrix.of ![![0, 1, 1], ![1, 0, -1], ![-1, 1, 0]]) 0
          (Matrix.of ![![0, 2, 2], ![2, 0, -2], ![-2, 2, 0]]) (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext (r | r) (c | c) <;> fin_cases r <;> fin_cases c <;>
        simp [S6, printedTriangleRotBlock, triangleJoint, P, keep2]
    rw [← Matrix.det_submatrix_equiv_self fin33Equiv S6, hS6,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, Matrix.det_fin_three]; norm_num
  exact ⟨hcol, hdet2, by rw [hdet2]; norm_num, det_triangleNineMatrix_eq_zero_of_collinear hcol⟩

private lemma exists_keep_of_diffRot {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i j k : Fin N) (keep drop : Fin 3 ↪o Fin 6)
    (val : ℝ) (hdisj : ∀ a b : Fin 3, drop a ≠ keep b)
    (hval : ((triangleDiffRotBlock P i j k).submatrix drop id).det = val) (hne : val ≠ 0) :
    ∃ keep' : Fin 3 ↪o Fin 6, (triangleNineMatrix P i j k keep').det ≠ 0 :=
  ⟨keep, fun h0 ↦ hne <| by
    have habs := abs_det_triangleNineMatrix_eq_of_disjoint P i j k keep drop hdisj
    rwa [h0, hval, abs_zero, eq_comm, abs_eq_zero] at habs⟩

/-- Existence of a nonzero $9 \times 9$ minor among the $\binom{6}{3} = 20$ column selections from
`[A | B | C]` holds if and only if `{P i, P j, P k}` is not collinear. -/
theorem exists_triangleNineMatrix_det_ne_zero_iff_not_collinear {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i j k : Fin N) :
    (∃ keep : Fin 3 ↪o Fin 6, (triangleNineMatrix P i j k keep).det ≠ 0) ↔
      ¬ Collinear ℝ ({P i, P j, P k} : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨fun ⟨keep, hdet⟩ hcol ↦ hdet (det_triangleNineMatrix_eq_zero_of_collinear hcol keep),
    fun hncol ↦ ?_⟩
  have hminors := (crossMinors_eq_zero_iff_collinear P i j k).not.mpr hncol
  set u := P j - P i; set w := P k - P i
  set m01 := u 0 * w 1 - u 1 * w 0; set m12 := u 1 * w 2 - u 2 * w 1
  set m20 := u 2 * w 0 - u 0 * w 2
  have hcase : m01 ≠ 0 ∨ m12 ≠ 0 ∨ m20 ≠ 0 := by
    by_contra hall; push Not at hall; exact hminors ⟨⟨hall.1, hall.2.1⟩, hall.2.2⟩
  rcases hcase with hm01 | hm12 | hm20
  · have hu01 : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra hz; push Not at hz; apply hm01; simp [m01, hz.1, hz.2]
    rcases hu01 with hu0 | hu1
    · refine exists_keep_of_diffRot P i j k ⟨⟨![0, 3, 4], by decide⟩, by decide⟩
        ⟨⟨![1, 2, 5], by decide⟩, by decide⟩ (u 0 * m01) (by decide) ?_ (mul_ne_zero hu0 hm01)
      rw [Matrix.det_fin_three]; simp [triangleDiffRotBlock, singleJointRotBlock, u, w, m01]; ring
    · have hu1' := neg_ne_zero.mpr hu1
      refine exists_keep_of_diffRot P i j k ⟨⟨![1, 3, 4], by decide⟩, by decide⟩
        ⟨⟨![0, 2, 5], by decide⟩, by decide⟩ (-u 1 * m01) (by decide) ?_ (mul_ne_zero hu1' hm01)
      rw [Matrix.det_fin_three]; simp [triangleDiffRotBlock, singleJointRotBlock, u, w, m01]; ring
  · have hu12 : u 2 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra hz; push Not at hz; apply hm12; simp [m12, hz.1, hz.2]
    rcases hu12 with hu2 | hu1
    · refine exists_keep_of_diffRot P i j k ⟨⟨![2, 4, 5], by decide⟩, by decide⟩
        ⟨⟨![0, 1, 3], by decide⟩, by decide⟩ (u 2 * m12) (by decide) ?_ (mul_ne_zero hu2 hm12)
      rw [Matrix.det_fin_three]; simp [triangleDiffRotBlock, singleJointRotBlock, u, w, m12]; ring
    · have hu1' := neg_ne_zero.mpr hu1
      refine exists_keep_of_diffRot P i j k ⟨⟨![1, 4, 5], by decide⟩, by decide⟩
        ⟨⟨![0, 2, 3], by decide⟩, by decide⟩ (-u 1 * m12) (by decide) ?_ (mul_ne_zero hu1' hm12)
      rw [Matrix.det_fin_three]; simp [triangleDiffRotBlock, singleJointRotBlock, u, w, m12]; ring
  · have hu20 : u 2 ≠ 0 ∨ u 0 ≠ 0 := by
      by_contra hz; push Not at hz; apply hm20; simp [m20, hz.1, hz.2]
    rcases hu20 with hu2 | hu0
    · refine exists_keep_of_diffRot P i j k ⟨⟨![2, 3, 5], by decide⟩, by decide⟩
        ⟨⟨![0, 1, 4], by decide⟩, by decide⟩ (u 2 * m20) (by decide) ?_ (mul_ne_zero hu2 hm20)
      rw [Matrix.det_fin_three]; simp [triangleDiffRotBlock, singleJointRotBlock, u, w, m20]; ring
    · refine exists_keep_of_diffRot P i j k ⟨⟨![0, 3, 5], by decide⟩, by decide⟩
        ⟨⟨![1, 2, 4], by decide⟩, by decide⟩ (u 0 * m20) (by decide) ?_ (mul_ne_zero hu0 hm20)
      rw [Matrix.det_fin_three]; simp [triangleDiffRotBlock, singleJointRotBlock, u, w, m20]; ring

/-! ### Full $3N \times 3N$ Jacobian lift of the triangle selection -/

/-- Cardinality $N - 3$ of the joint set outside `{i, j, k}` when `i < j < k`. -/
theorem card_compl_triple {N : ℕ} {i j k : Fin N} (hij : i < j) (hjk : j < k) :
    (({i, j, k} : Finset (Fin N))ᶜ).card = N - 3 := by
  have hcard : ({i, j, k} : Finset (Fin N)).card = 3 := by
    simp [hij.ne, (hij.trans hjk).ne, hjk.ne]
  rw [Finset.card_compl, Fintype.card_fin, hcard]

/-- Order-preserving enumeration of the $N - 3$ joints outside `{i, j, k}`. -/
def nonTriangleJointEmb {N : ℕ} {i j k : Fin N} (hij : i < j) (hjk : j < k) :
    Fin (N - 3) ↪o Fin N :=
  (({i, j, k} : Finset (Fin N))ᶜ).orderEmbOfFin (card_compl_triple hij hjk)

private lemma nonTriangleJointEmb_not_mem {N : ℕ} {i j k : Fin N}
    (hij : i < j) (hjk : j < k) (q : Fin (N - 3)) :
    nonTriangleJointEmb hij hjk q ≠ i ∧ nonTriangleJointEmb hij hjk q ≠ j ∧
      nonTriangleJointEmb hij hjk q ≠ k := by
  have hmem : nonTriangleJointEmb hij hjk q ∈ ({i, j, k} : Finset (Fin N))ᶜ :=
    Finset.orderEmbOfFin_mem _ _ q
  simpa using hmem

/-- The $(3N - 6)$-element standard-basis family associated with `i < j < k` (`3 ≤ N`) and kept
columns `keep : Fin 3 ↪o Fin 6`: the $3$ kept vectors at `{j, k}` plus all $3(N - 3)$ basis vectors
outside `{i, j, k}`. -/
noncomputable def triangleConstraintVec {N : ℕ} (hN : 3 ≤ N) {i j k : Fin N}
    (hij : i < j) (hjk : j < k) (keep : Fin 3 ↪o Fin 6)
    (idx : Fin (3 * N - 6)) : Fin N → EuclideanSpace ℝ (Fin 3) :=
  if h3 : idx.1 < 3 then
    let c := keep ⟨idx.1, h3⟩
    if hc : c.1 < 3 then jointAxisBasisVec j ⟨c.1, hc⟩
    else jointAxisBasisVec k ⟨c.1 - 3, by omega⟩
  else
    let s := idx.1 - 3
    jointAxisBasisVec (nonTriangleJointEmb hij hjk ⟨s / 3, by omega⟩) ⟨s % 3, by omega⟩

/-- Every element of `triangleConstraintVec` is a standard joint-axis basis vector. -/
theorem triangleConstraintVec_mem_stdBasis {N : ℕ} (hN : 3 ≤ N) {i j k : Fin N}
    (hij : i < j) (hjk : j < k) (keep : Fin 3 ↪o Fin 6) (idx : Fin (3 * N - 6)) :
    ∃ m : Fin N, ∃ a : Fin 3,
      triangleConstraintVec hN hij hjk keep idx = jointAxisBasisVec m a := by
  dsimp only [triangleConstraintVec]; split_ifs <;> exact ⟨_, _, rfl⟩

/-- Up to sign, the $3N \times 3N$ Jacobian determinant for `triangleConstraintVec` equals the
$9 \times 9$ determinant of `triangleNineMatrix P i j k keep`. -/
theorem abs_det_shapeJacobianMatrix_triangleConstraintVec {N : ℕ} (hN : 3 ≤ N)
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) {i j k : Fin N}
    (hij : i < j) (hjk : j < k) (keep : Fin 3 ↪o Fin 6) :
    |(shapeJacobianMatrix P (triangleConstraintVec hN hij hjk keep)).det| =
      |(triangleNineMatrix P i j k keep).det| := by
  have hij_ne : i ≠ j := hij.ne
  have hik_ne : i ≠ k := (hij.trans hjk).ne; have hjk_ne : j ≠ k := hjk.ne
  let rowFun : Fin 9 ⊕ Fin (3 * N - 9) → Fin (3 * N) :=
    Sum.elim
      (fun r ↦ flatCoordIndex (triangleJoint i j k ⟨r.1 / 3, by omega⟩) ⟨r.1 % 3, by omega⟩)
      (fun s ↦ flatCoordIndex (nonTriangleJointEmb hij hjk ⟨s.1 / 3, by omega⟩)
        ⟨s.1 % 3, by omega⟩)
  have hflat_inj (m₁ m₂ : Fin N) (a₁ a₂ : Fin 3)
      (h : flatCoordIndex m₁ a₁ = flatCoordIndex m₂ a₂) : m₁ = m₂ ∧ a₁ = a₂ := by
    have hv := congrArg Fin.val h; simp only [val_flatCoordIndex] at hv
    have := a₁.2; have := a₂.2; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  have htri_disj (b : Fin 3) (q : Fin (N - 3)) :
      triangleJoint i j k b ≠ nonTriangleJointEmb hij hjk q := fun heq ↦ by
    have hnot := nonTriangleJointEmb_not_mem hij hjk q
    rcases triangleJoint_mem i j k b with hb | hb | hb <;> rw [hb] at heq
    exacts [hnot.1 heq.symm, hnot.2.1 heq.symm, hnot.2.2 heq.symm]
  have hrow_inj : Function.Injective rowFun := by
    rintro (r₁ | s₁) (r₂ | s₂) h
    · obtain ⟨hm, ha⟩ := hflat_inj _ _ _ _ h
      have hdiv := congrArg Fin.val (triangleJoint_injective hij hjk hm)
      have hmod := congrArg Fin.val ha; dsimp only at hdiv hmod
      exact congrArg Sum.inl (Fin.ext (by omega))
    · exact (htri_disj _ _ (hflat_inj _ _ _ _ h).1).elim
    · exact (htri_disj _ _ (hflat_inj _ _ _ _ h).1.symm).elim
    · obtain ⟨hm, ha⟩ := hflat_inj _ _ _ _ h
      have hdiv := congrArg Fin.val ((nonTriangleJointEmb hij hjk).injective hm)
      have hmod := congrArg Fin.val ha; dsimp only at hdiv hmod
      exact congrArg Sum.inr (Fin.ext (by omega))
  have h9 : 9 ≤ 3 * N := by omega
  let rowEquiv : Fin 9 ⊕ Fin (3 * N - 9) ≃ Fin (3 * N) :=
    Equiv.ofBijective rowFun
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hrow_inj, by simp; omega⟩)
  let colEquiv : Fin 9 ⊕ Fin (3 * N - 9) ≃ Fin (3 * N) := finSplitEquiv h9
  set Jfull := shapeJacobianMatrix P (triangleConstraintVec hN hij hjk keep)
  rw [← Matrix.abs_det_submatrix_equiv_equiv rowEquiv colEquiv Jfull]
  let B₂₁ : Matrix (Fin (3 * N - 9)) (Fin 9) ℝ := Matrix.of fun s c ↦
    Jfull (rowEquiv (Sum.inr s)) (colEquiv (Sum.inl c))
  have hblocks : Jfull.submatrix rowEquiv colEquiv =
      Matrix.fromBlocks (triangleNineMatrix P i j k keep) 0 B₂₁
        (1 : Matrix (Fin (3 * N - 9)) (Fin (3 * N - 9)) ℝ) := by
    ext (r | s₁) (c | s₂)
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Jfull, shapeJacobianMatrix_def,
        Matrix.of_apply, rowEquiv, Equiv.ofBijective_apply, rowFun, colEquiv, finSplitEquiv_inl,
        Sum.elim_inl, configLinearEquivFlat_apply_flatCoordIndex, triangleNineMatrix_def]
      by_cases hc6 : c.1 < 6
      · rw [shapeBasisVec_of_lt _ _ _ hc6]
        fin_cases r <;> fin_cases c <;> simp at hc6 ⊢ <;>
          simp [triangleTransBlock_def, triangleRotBlock_def, triangleJoint, singleJointRotBlock,
            rigidBodyVec_zero, rigidBodyVec_one, rigidBodyVec_two, rigidBodyVec_three,
            rigidBodyVec_four, rigidBodyVec_five]
      · rw [shapeBasisVec_of_not_lt _ _ _ hc6]
        have hc3 : ¬ c.1 < 3 := by omega
        have hlt3 : c.1 - 6 < 3 := by omega
        rw [dite_eq_right_of_eq_false (eq_false hc3), dite_eq_right_of_eq_false (eq_false hc6),
          triangleStdBlock_def, Matrix.of_apply]
        dsimp only [triangleConstraintVec]; rw [dite_eq_left_of_eq_true (eq_true hlt3)]
        set kc := keep ⟨c.1 - 6, hlt3⟩
        by_cases hkc : kc.1 < 3
        · rw [dite_eq_left_of_eq_true (eq_true hkc), jointAxisBasisVec_apply]
          have hj_iff (br : Fin 3) : triangleJoint i j k br = j ↔ br.1 = 1 := by
            fin_cases br <;> simp [triangleJoint, hij_ne, hjk_ne.symm]
          refine if_congr ?_ rfl rfl
          rw [hj_iff, Fin.ext_iff]; dsimp only; omega
        · rw [dite_eq_right_of_eq_false (eq_false hkc), jointAxisBasisVec_apply]
          have hk_iff (br : Fin 3) : triangleJoint i j k br = k ↔ br.1 = 2 := by
            fin_cases br <;> simp [triangleJoint, hik_ne, hjk_ne]
          have hkc6 : kc.1 < 6 := kc.2
          refine if_congr ?_ rfl rfl
          rw [hk_iff, Fin.ext_iff]; dsimp only; omega
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Jfull,
        shapeJacobianMatrix_def, Matrix.of_apply, rowEquiv, Equiv.ofBijective_apply, rowFun,
        colEquiv, finSplitEquiv_inr, Sum.elim_inl, configLinearEquivFlat_apply_flatCoordIndex]
      have hnot6 : ¬ (9 + s₂.1 < 6) := by omega
      have hnot3 : ¬ (9 + s₂.1 - 6 < 3) := by omega
      rw [shapeBasisVec_of_not_lt _ _ _ hnot6]; dsimp only [triangleConstraintVec]
      rw [dite_eq_right_of_eq_false (eq_false hnot3), jointAxisBasisVec_apply]
      simp [htri_disj ⟨r.1 / 3, by omega⟩ ⟨(9 + s₂.1 - 6 - 3) / 3, by omega⟩]
    · rfl
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Jfull,
        shapeJacobianMatrix_def, Matrix.of_apply, rowEquiv, Equiv.ofBijective_apply, rowFun,
        colEquiv, finSplitEquiv_inr, Sum.elim_inr, configLinearEquivFlat_apply_flatCoordIndex]
      have hnot6 : ¬ (9 + s₂.1 < 6) := by omega
      have hnot3 : ¬ (9 + s₂.1 - 6 < 3) := by omega
      rw [shapeBasisVec_of_not_lt _ _ _ hnot6]; dsimp only [triangleConstraintVec]
      rw [dite_eq_right_of_eq_false (eq_false hnot3), jointAxisBasisVec_apply]
      refine if_congr ?_ rfl rfl
      rw [(nonTriangleJointEmb hij hjk).injective.eq_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
      dsimp only; omega
  rw [hblocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-- The $3N \times 3N$ Jacobian for `triangleConstraintVec` has rank $3N$ iff
`triangleNineMatrix P i j k keep` has nonzero determinant. -/
theorem rank_shapeJacobianMatrix_triangleConstraintVec_eq_iff {N : ℕ} (hN : 3 ≤ N)
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) {i j k : Fin N}
    (hij : i < j) (hjk : j < k) (keep : Fin 3 ↪o Fin 6) :
    (shapeJacobianMatrix P (triangleConstraintVec hN hij hjk keep)).rank = 3 * N ↔
      (triangleNineMatrix P i j k keep).det ≠ 0 := by
  let v := triangleConstraintVec hN hij hjk keep
  rw [← linearIndependent_shapeBasisVec_iff_rank_eq P v,
    linearIndependent_shapeBasisVec_iff_det_ne_zero P v, ← abs_ne_zero,
    abs_det_shapeJacobianMatrix_triangleConstraintVec, abs_ne_zero]

/-- Global standard-basis constraint selection equivalence (`2 ≤ N`): there exists a family `v` of
$3N - 6$ standard joint-axis basis vectors yielding full Jacobian rank `3 * N` if and only if
`P` is not collinear. -/
theorem exists_stdBasis_shapeJacobianMatrix_rank_eq_iff_not_collinear {N : ℕ} (hN : 2 ≤ N)
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (∃ v : Fin (3 * N - 6) → (Fin N → EuclideanSpace ℝ (Fin 3)),
      (∀ m, ∃ i : Fin N, ∃ a : Fin 3, v m = jointAxisBasisVec i a) ∧
        (shapeJacobianMatrix P v).rank = 3 * N) ↔
      ¬ Collinear ℝ (Set.range P) := by
  constructor
  · rintro ⟨v, -, hrank⟩
    have hli := (linearIndependent_shapeBasisVec_iff_rank_eq P v).mpr hrank
    let emb : Fin 6 ↪ Fin (3 * N) :=
      ⟨fun m ↦ ⟨m.1, by omega⟩, fun m₁ m₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hcomp : shapeBasisVec P v ∘ emb = rigidBodyVec P := by
      ext m i a; rw [Function.comp_apply, shapeBasisVec_of_lt P v (emb m) m.2]; rfl
    have hli_rigid : LinearIndependent ℝ (rigidBodyVec P) := hcomp ▸ hli.comp emb emb.injective
    rw [linearIndependent_rigidBodyVec_iff_not_collinear] at hli_rigid
    rwa [collinear_iff_finrank_le_one, not_le]
  · intro hncol
    obtain ⟨i, j, k, hij, hjk, hnc_ijk⟩ := exists_ordered_triple_not_collinear hncol
    have hN3 : 3 ≤ N := by omega
    obtain ⟨keep, hdet⟩ :=
      (exists_triangleNineMatrix_det_ne_zero_iff_not_collinear P i j k).mpr hnc_ijk
    exact ⟨triangleConstraintVec hN3 hij hjk keep,
      triangleConstraintVec_mem_stdBasis hN3 hij hjk keep,
      (rank_shapeJacobianMatrix_triangleConstraintVec_eq_iff hN3 P hij hjk keep).mpr hdet⟩

/-- Concrete four-joint tetrahedral benchmark configuration in $\mathbb{R}^3$. -/
noncomputable def tetraBenchmarkConfig : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[(0 : ℝ), 0, 0], !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]]

/-- Non-vacuous 3D benchmark: `tetraBenchmarkConfig` is non-collinear and achieves Jacobian rank
$12$ under `triangleConstraintVec` with `keep = ![0, 3, 4]`. -/
theorem rank_shapeJacobianMatrix_tetraBenchmarkConfig :
    let keep : Fin 3 ↪o Fin 6 := ⟨⟨![0, 3, 4], by decide⟩, by decide⟩
    ¬ Collinear ℝ (Set.range tetraBenchmarkConfig) ∧
      (triangleNineMatrix tetraBenchmarkConfig 0 1 2 keep).det ≠ 0 ∧
      (shapeJacobianMatrix tetraBenchmarkConfig
        (triangleConstraintVec (by decide) (show (0 : Fin 4) < 1 by decide)
          (show (1 : Fin 4) < 2 by decide) keep)).rank = 12 := by
  dsimp only
  set keep : Fin 3 ↪o Fin 6 := ⟨⟨![0, 3, 4], by decide⟩, by decide⟩
  set drop : Fin 3 ↪o Fin 6 := ⟨⟨![1, 2, 5], by decide⟩, by decide⟩
  have hnc012 : ¬ Collinear ℝ
      ({tetraBenchmarkConfig 0, tetraBenchmarkConfig 1, tetraBenchmarkConfig 2} :
        Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [← triangleSqArea_eq_zero_iff_collinear, triangleSqArea_eq_sum_sq]
    simp [tetraBenchmarkConfig]
  have hncol : ¬ Collinear ℝ (Set.range tetraBenchmarkConfig) := fun hcol ↦
    hnc012 (hcol.subset (by rintro _ (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩))
  have habs := abs_det_triangleNineMatrix_eq_of_disjoint tetraBenchmarkConfig 0 1 2
    keep drop (by decide)
  have hdet3 : ((triangleDiffRotBlock tetraBenchmarkConfig 0 1 2).submatrix drop id).det = 1 := by
    rw [Matrix.det_fin_three]
    simp [triangleDiffRotBlock, singleJointRotBlock, tetraBenchmarkConfig, drop]
  have hdet9 : (triangleNineMatrix tetraBenchmarkConfig 0 1 2 keep).det ≠ 0 := fun h0 ↦ by
    rw [h0, hdet3] at habs; norm_num at habs
  exact ⟨hncol, hdet9,
    (rank_shapeJacobianMatrix_triangleConstraintVec_eq_iff (by decide) tetraBenchmarkConfig
      (by decide) (by decide) keep).mpr hdet9⟩

/-! ### Linear constraints and the spanning convexity test -/

/-- Mixed linear equality-and-inequality solution cone
$\{v \in V \mid (\forall \ell,\, g_\ell(v) = 0) \wedge (\forall r,\, f_r(v) \le 0)\}$. -/
def mixedConstraintCone {V : Type*} [AddCommGroup V] [Module ℝ V] {e k : ℕ}
    (g : Fin e → Module.Dual ℝ V) (f : Fin k → Module.Dual ℝ V) : Set V :=
  {v : V | (∀ ℓ : Fin e, g ℓ v = 0) ∧ (∀ r : Fin k, f r v ≤ 0)}

/-- Definitional unfolding of `mixedConstraintCone`. -/
theorem mixedConstraintCone_def {V : Type*} [AddCommGroup V] [Module ℝ V] {e k : ℕ}
    (g : Fin e → Module.Dual ℝ V) (f : Fin k → Module.Dual ℝ V) :
    mixedConstraintCone g f =
      {v : V | (∀ ℓ : Fin e, g ℓ v = 0) ∧ (∀ r : Fin k, f r v ≤ 0)} := rfl

/-- Membership characterization for `mixedConstraintCone`. -/
@[simp, grind =]
theorem mem_mixedConstraintCone_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {e k : ℕ}
    {g : Fin e → Module.Dual ℝ V} {f : Fin k → Module.Dual ℝ V} {v : V} :
    v ∈ mixedConstraintCone g f ↔
      (∀ ℓ : Fin e, g ℓ v = 0) ∧ (∀ r : Fin k, f r v ≤ 0) := Iff.rfl

/-- The zero vector always belongs to `mixedConstraintCone g f`. -/
theorem zero_mem_mixedConstraintCone {V : Type*} [AddCommGroup V] [Module ℝ V] {e k : ℕ}
    (g : Fin e → Module.Dual ℝ V) (f : Fin k → Module.Dual ℝ V) :
    (0 : V) ∈ mixedConstraintCone g f :=
  ⟨fun ℓ ↦ map_zero (g ℓ), fun r ↦ (map_zero (f r)).le⟩

/-- `mixedConstraintCone g f` is closed under addition. -/
theorem add_mem_mixedConstraintCone {V : Type*} [AddCommGroup V] [Module ℝ V] {e k : ℕ}
    {g : Fin e → Module.Dual ℝ V} {f : Fin k → Module.Dual ℝ V} {u v : V}
    (hu : u ∈ mixedConstraintCone g f) (hv : v ∈ mixedConstraintCone g f) :
    u + v ∈ mixedConstraintCone g f :=
  ⟨fun ℓ ↦ by rw [map_add, hu.1 ℓ, hv.1 ℓ, add_zero],
   fun r ↦ by rw [map_add]; exact add_nonpos (hu.2 r) (hv.2 r)⟩

/-- `mixedConstraintCone g f` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_mixedConstraintCone {V : Type*} [AddCommGroup V] [Module ℝ V] {e k : ℕ}
    {g : Fin e → Module.Dual ℝ V} {f : Fin k → Module.Dual ℝ V} {c : ℝ} (hc : 0 ≤ c) {v : V}
    (hv : v ∈ mixedConstraintCone g f) : c • v ∈ mixedConstraintCone g f :=
  ⟨fun ℓ ↦ by rw [map_smul, smul_eq_mul, hv.1 ℓ, mul_zero],
   fun r ↦ by rw [map_smul, smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos hc (hv.2 r)⟩

/-- Spanning convexity condition for `e` linear equalities `g` and `k` linear inequalities `f`:
their combined range spans `Module.Dual ℝ V` and `∑ ℓ, b ℓ • g ℓ + ∑ r, a r • f r = 0` for some `b`
and strictly positive `a` (`0 < a r`). -/
def IsSpanningConvex {V : Type*} [AddCommGroup V] [Module ℝ V] {e k : ℕ}
    (g : Fin e → Module.Dual ℝ V) (f : Fin k → Module.Dual ℝ V) : Prop :=
  Submodule.span ℝ (Set.range g ∪ Set.range f) = ⊤ ∧
    ∃ (b : Fin e → ℝ) (a : Fin k → ℝ),
      (∀ r : Fin k, 0 < a r) ∧ ∑ ℓ : Fin e, b ℓ • g ℓ + ∑ r : Fin k, a r • f r = 0

/-- Definitional unfolding of `IsSpanningConvex`. -/
theorem isSpanningConvex_def {V : Type*} [AddCommGroup V] [Module ℝ V] {e k : ℕ}
    (g : Fin e → Module.Dual ℝ V) (f : Fin k → Module.Dual ℝ V) :
    IsSpanningConvex g f =
      (Submodule.span ℝ (Set.range g ∪ Set.range f) = ⊤ ∧
        ∃ (b : Fin e → ℝ) (a : Fin k → ℝ),
          (∀ r : Fin k, 0 < a r) ∧ ∑ ℓ : Fin e, b ℓ • g ℓ + ∑ r : Fin k, a r • f r = 0) := rfl

/-- Equivalence characterization of `IsSpanningConvex`. -/
@[grind =]
theorem isSpanningConvex_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {e k : ℕ}
    {g : Fin e → Module.Dual ℝ V} {f : Fin k → Module.Dual ℝ V} :
    IsSpanningConvex g f ↔
      Submodule.span ℝ (Set.range g ∪ Set.range f) = ⊤ ∧
        ∃ (b : Fin e → ℝ) (a : Fin k → ℝ),
          (∀ r : Fin k, 0 < a r) ∧ ∑ ℓ : Fin e, b ℓ • g ℓ + ∑ r : Fin k, a r • f r = 0 :=
  Iff.rfl

/-- Sufficiency on any real vector space: `IsSpanningConvex g f` implies
`mixedConstraintCone g f = {0}`. -/
theorem mixedConstraintCone_eq_singleton_zero_of_isSpanningConvex
    {V : Type*} [AddCommGroup V] [Module ℝ V] {e k : ℕ}
    {g : Fin e → Module.Dual ℝ V} {f : Fin k → Module.Dual ℝ V} (hsc : IsSpanningConvex g f) :
    mixedConstraintCone g f = {0} := by
  obtain ⟨hspan, b, a, ha_pos, hrel⟩ := hsc
  ext v; simp only [mem_mixedConstraintCone_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hg, hf⟩ ↦ ?_, fun hv ↦ by subst hv; exact zero_mem_mixedConstraintCone g f⟩
  have hsum_f : ∑ r : Fin k, a r * f r v = 0 := by
    simpa [hg] using congrArg (fun φ : Module.Dual ℝ V ↦ φ v) hrel
  have hf_zero : ∀ r : Fin k, f r v = 0 := fun r ↦ by
    have hall := (Finset.sum_eq_zero_iff_of_nonpos fun r _ ↦
      mul_nonpos_of_nonneg_of_nonpos (ha_pos r).le (hf r)).mp hsum_f
    exact (mul_eq_zero.mp (hall r (Finset.mem_univ r))).resolve_left (ha_pos r).ne'
  have hdual_zero : ∀ φ : Module.Dual ℝ V, φ v = 0 := fun φ ↦ by
    have hmem : φ ∈ Submodule.span ℝ (Set.range g ∪ Set.range f) := by rw [hspan]; trivial
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂])
      (fun _ _ _ h₁ ↦ by simp [h₁]) hmem
    rintro _ (⟨ℓ, rfl⟩ | ⟨r, rfl⟩); exacts [hg ℓ, hf_zero r]
  by_contra hv0
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℝ hv0
  linarith [hdual_zero φ]

/-- Exact Stiemke equivalence on finite-dimensional real vector spaces:
`mixedConstraintCone g f = {0} ↔ IsSpanningConvex g f`. -/
theorem mixedConstraintCone_eq_singleton_zero_iff_isSpanningConvex
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {e k : ℕ}
    (g : Fin e → Module.Dual ℝ V) (f : Fin k → Module.Dual ℝ V) :
    mixedConstraintCone g f = {0} ↔ IsSpanningConvex g f := by
  refine ⟨fun hcone ↦ ?_, mixedConstraintCone_eq_singleton_zero_of_isSpanningConvex⟩
  have htriv : ∀ v : V, (∀ ℓ : Fin e, g ℓ v = 0) → (∀ r : Fin k, f r v ≤ 0) → v = 0 := by
    intro v hg hf; have hmem : v ∈ mixedConstraintCone g f := ⟨hg, hf⟩
    rwa [hcone, Set.mem_singleton_iff] at hmem
  refine ⟨?_, ?_⟩
  · let Φ : Submodule ℝ (Module.Dual ℝ V) := Submodule.span ℝ (Set.range g ∪ Set.range f)
    have hco : Φ.dualCoannihilator = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro v hv; rw [Submodule.mem_dualCoannihilator] at hv
      exact htriv v (fun ℓ ↦ hv (g ℓ) (Submodule.subset_span (Or.inl ⟨ℓ, rfl⟩)))
        (fun r ↦ (hv (f r) (Submodule.subset_span (Or.inr ⟨r, rfl⟩))).le)
    have hann := congrArg Submodule.dualAnnihilator hco
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq, Submodule.dualAnnihilator_bot] at hann
  · let Kg : Submodule ℝ V := ⨅ ℓ : Fin e, LinearMap.ker (g ℓ)
    let L : ↥Kg →ₗ[ℝ] (Fin k → ℝ) :=
      { toFun := fun u r ↦ f r u.1
        map_add' := fun u v ↦ by ext r; exact map_add (f r) u.1 v.1
        map_smul' := fun c u ↦ by ext r; exact map_smul (f r) c u.1 }
    let R : Submodule ℝ (Fin k → ℝ) := LinearMap.range L
    have hstiemke : ∀ x ∈ R, 0 ≤ x → x = 0 := by
      rintro x ⟨⟨u, hu⟩, rfl⟩ hx0
      have hug : ∀ ℓ : Fin e, g ℓ (-u) = 0 := fun ℓ ↦ by
        rw [map_neg, LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hu ℓ), neg_zero]
      have huf : ∀ r : Fin k, f r (-u) ≤ 0 := fun r ↦ by rw [map_neg, neg_nonpos]; exact hx0 r
      have hu0 : u = 0 := neg_eq_zero.mp (htriv (-u) hug huf)
      ext r; change f r u = 0; rw [hu0, map_zero]
    obtain ⟨a, ha_pos, ha_orth⟩ := (Submodule.exists_pos_dotProduct_eq_zero_iff R).mpr hstiemke
    let F : Module.Dual ℝ V := ∑ r : Fin k, a r • f r
    let Gspan : Submodule ℝ (Module.Dual ℝ V) := Submodule.span ℝ (Set.range g)
    have hKg_eq : Kg = Gspan.dualCoannihilator := by
      ext u; rw [Submodule.mem_dualCoannihilator, Submodule.mem_iInf]
      refine ⟨fun hu φ hφ ↦ Submodule.span_induction (by rintro _ ⟨ℓ, rfl⟩; exact hu ℓ)
        (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ h₁ ↦ by simp [h₁]) hφ,
        fun hu ℓ ↦ hu (g ℓ) (Submodule.subset_span ⟨ℓ, rfl⟩)⟩
    have hF_ann : F ∈ Gspan.dualCoannihilator.dualAnnihilator := by
      rw [← hKg_eq, Submodule.mem_dualAnnihilator]
      intro u hu; simpa [F, L, dotProduct] using ha_orth (L ⟨u, hu⟩) ⟨⟨u, hu⟩, rfl⟩
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq,
      Submodule.mem_span_range_iff_exists_fun] at hF_ann
    obtain ⟨c, hc⟩ := hF_ann; refine ⟨fun ℓ ↦ -c ℓ, a, ha_pos, ?_⟩
    have hneg : ∑ ℓ : Fin e, (-c ℓ) • g ℓ = -F := by
      rw [← hc]; simp [neg_smul, Finset.sum_neg_distrib]
    rw [hneg, neg_add_cancel]

/-- Coordinate linear functional $v \mapsto \sum_{i=0}^{m-1} w_i v_i$ on `Fin m → ℝ`. -/
def dotFunctional {m : ℕ} (w : Fin m → ℝ) : Module.Dual ℝ (Fin m → ℝ) where
  toFun v := ∑ idx : Fin m, w idx * v idx
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Definitional evaluation of `dotFunctional w` at `v`. -/
@[simp, grind =]
theorem dotFunctional_apply {m : ℕ} (w v : Fin m → ℝ) :
    dotFunctional w v = ∑ idx : Fin m, w idx * v idx := rfl

/-- `dotFunctional` maps `0` to `0`. -/
@[simp]
theorem dotFunctional_zero {m : ℕ} : dotFunctional (0 : Fin m → ℝ) = 0 :=
  LinearMap.ext fun v ↦ by simp

/-- `dotFunctional` respects vector addition. -/
theorem dotFunctional_add {m : ℕ} (w₁ w₂ : Fin m → ℝ) :
    dotFunctional (w₁ + w₂) = dotFunctional w₁ + dotFunctional w₂ :=
  LinearMap.ext fun v ↦ by simp [add_mul, Finset.sum_add_distrib]

/-- `dotFunctional` respects scalar multiplication. -/
theorem dotFunctional_smul {m : ℕ} (c : ℝ) (w : Fin m → ℝ) :
    dotFunctional (c • w) = c • dotFunctional w :=
  LinearMap.ext fun v ↦ by simp [mul_assoc, Finset.mul_sum]

private lemma dotFunctional_sum {m : ℕ} {ι : Type*} (s : Finset ι) (w : ι → Fin m → ℝ) :
    dotFunctional (∑ i ∈ s, w i) = ∑ i ∈ s, dotFunctional (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => simp [Finset.sum_insert hnot, dotFunctional_add, ih]

/-- `dotFunctional` is injective on `Fin m → ℝ`. -/
theorem dotFunctional_injective (m : ℕ) :
    Function.Injective (dotFunctional : (Fin m → ℝ) → Module.Dual ℝ (Fin m → ℝ)) := by
  intro w₁ w₂ h; ext idx
  simpa [dotFunctional_apply, Pi.single_apply] using
    congrArg (fun φ : Module.Dual ℝ (Fin m → ℝ) ↦ φ (Pi.single idx 1)) h

/-- Coordinate-space specialization of the spanning convexity theorem on `Fin m → ℝ`. -/
theorem mixedConstraintCone_dotFunctional_eq_singleton_zero_iff {m e k : ℕ}
    (G : Fin e → Fin m → ℝ) (F : Fin k → Fin m → ℝ) :
    {v : Fin m → ℝ |
      (∀ ℓ : Fin e, ∑ idx : Fin m, G ℓ idx * v idx = 0) ∧
      (∀ r : Fin k, ∑ idx : Fin m, F r idx * v idx ≤ 0)} = {0} ↔
      IsSpanningConvex (fun ℓ ↦ dotFunctional (G ℓ)) (fun r ↦ dotFunctional (F r)) ∧
        ∃ (b : Fin e → ℝ) (a : Fin k → ℝ),
          (∀ r : Fin k, 0 < a r) ∧ ∑ ℓ : Fin e, b ℓ • G ℓ + ∑ r : Fin k, a r • F r = 0 := by
  have hcone : {v : Fin m → ℝ |
      (∀ ℓ : Fin e, ∑ idx : Fin m, G ℓ idx * v idx = 0) ∧
      (∀ r : Fin k, ∑ idx : Fin m, F r idx * v idx ≤ 0)} =
      mixedConstraintCone (fun ℓ ↦ dotFunctional (G ℓ)) (fun r ↦ dotFunctional (F r)) := rfl
  rw [hcone, mixedConstraintCone_eq_singleton_zero_iff_isSpanningConvex]
  refine ⟨fun hsc ↦ ⟨hsc, ?_⟩, fun h ↦ h.1⟩
  obtain ⟨-, b, a, ha_pos, hrel⟩ := hsc
  refine ⟨b, a, ha_pos, dotFunctional_injective m ?_⟩
  rw [dotFunctional_add, dotFunctional_sum, dotFunctional_sum, dotFunctional_zero]
  simpa [dotFunctional_smul] using hrel

/-- Non-vacuous mixed constraint benchmark on $\mathbb{R}^3$ (`e = 1` equality $v_0 = 0$ and
`k = 3` inequalities $v_1 \le 0$, $v_2 \le 0$, $-v_0 - v_1 - v_2 \le 0$) satisfying
`IsSpanningConvex` and admitting only the trivial solution $v = 0$. -/
theorem isSpanningConvex_benchmarkMixedSystem :
    let G : Fin 1 → Fin 3 → ℝ := ![![1, 0, 0]]
    let F : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![0, 0, 1], ![-1, -1, -1]]
    IsSpanningConvex (fun ℓ ↦ dotFunctional (G ℓ)) (fun r ↦ dotFunctional (F r)) ∧
      mixedConstraintCone (fun ℓ ↦ dotFunctional (G ℓ)) (fun r ↦ dotFunctional (F r)) = {0} := by
  dsimp only
  set G : Fin 1 → Fin 3 → ℝ := ![![1, 0, 0]]
  set F : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![0, 0, 1], ![-1, -1, -1]]
  have hcone : mixedConstraintCone (fun ℓ ↦ dotFunctional (G ℓ))
      (fun r ↦ dotFunctional (F r)) = {0} := by
    ext v; simp only [mem_mixedConstraintCone_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hg, hf⟩ ↦ ?_, fun hv ↦ by subst hv; exact zero_mem_mixedConstraintCone _ _⟩
    have hg0 : v 0 = 0 := by simpa [dotFunctional_apply, Fin.sum_univ_three, G] using hg 0
    have hf0 : v 1 ≤ 0 := by simpa [dotFunctional_apply, Fin.sum_univ_three, F] using hf 0
    have hf1 : v 2 ≤ 0 := by simpa [dotFunctional_apply, Fin.sum_univ_three, F] using hf 1
    have hf2 : -1 * v 0 + -1 * v 1 + -1 * v 2 ≤ 0 := by
      simpa [dotFunctional_apply, Fin.sum_univ_three, F] using hf 2
    have hv1 : v 1 = 0 := by linarith
    have hv2 : v 2 = 0 := by linarith
    ext idx; fin_cases idx; exacts [hg0, hv1, hv2]
  exact ⟨(mixedConstraintCone_eq_singleton_zero_iff_isSpanningConvex _ _).mp hcone, hcone⟩

end Papers.arxiv_2101_09616
