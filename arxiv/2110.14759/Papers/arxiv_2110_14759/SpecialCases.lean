module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Đ. Khuê Lê-Huu, Karteek Alahari,
   "Regularized Frank-Wolfe for Dense CRFs: Generalizing Mean Field and Beyond",
   arXiv:2110.14759 (v2), https://arxiv.org/abs/2110.14759. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2110_14759.Instantiations
public import Papers.arxiv_2110_14759.LPRelaxation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.VecNotation

/-!
# Special Cases of Regularized Frank-Wolfe: QP, LP, CCCP, and Summary Table 4

Formalization of Section 3.4 (`line 359`), Appendix A.1 (`eq:energy-convex`, `eq:c-convex-QP`),
Appendix A.3 (`lines 812–823`, CCCP QP relaxations 1–2), and Appendix A.4 (Table 4
`tab:summary-special-cases`, Rows 1–14, `lines 825–866`) of Lê-Huu and Alahari
(`arXiv:2110.14759v2`). All results hold under standard Lean axioms.

## Main declarations

- **Convex QP relaxation (Section 3.4 `line 359`, Appendix A.1 `eq:energy-convex`,
  `eq:c-convex-QP`)**: `convexQPMatrix`, `convexQPEnergy`, `convexQPEnergy_eq_add_ravikumar`,
  `convexQPEnergy_eq_on_discreteSimplex`, `convexQPDiagAbs`,
  `posSemidef_convexQPMatrix_of_abs_le`, `convexOn_convexQPEnergy_of_abs_le`,
  `convexFW_assumptions`, `convexQPDiagPaper`, `cexP`,
  `not_convexOn_crfSimplex_convexQPEnergy_paper`.
- **CCCP QP relaxations 1–2 (Appendix A.3, `lines 812–823`)**: `cccpQP1Concave`,
  `cccpQP1ConcaveGrad`, `cccpQP1Convex`, `cccpQP1_add_eq`, `cccpQP1_assumptions`,
  `cccpQP2Concave`, `cccpQP2Convex`, `cccpQP2_eq`, `cccpQP2_assumptions`.
- **Summary Table 4 (Appendix A.4 `tab:summary-special-cases`, Rows 1–14)**:
  `specialCase_row01_meanField` through `specialCase_row14_lassoFW` (consuming the LP relaxation
  and entropy carriers from `Papers.arxiv_2110_14759.LPRelaxation` for Rows 8–11).

## Source correspondence

- Section 3.4 (`line 359`) & Appendix A.1 (`lines 691–704`, `eq:energy-convex`, `eq:c-convex-QP`):
  `convexQPMatrix`, `convexQPEnergy`, `convexQPEnergy_eq_add_ravikumar`,
  `convexQPEnergy_eq_on_discreteSimplex`, `convexFW_assumptions`.
- Appendix A.3 (`lines 812–823`): `cccpQP1Concave`, `cccpQP1ConcaveGrad`, `cccpQP1Convex`,
  `cccpQP1_add_eq`, `cccpQP1_assumptions`, `cccpQP2Concave`, `cccpQP2Convex`, `cccpQP2_eq`,
  `cccpQP2_assumptions`.
- Appendix A.4, Table 4 (`tab:summary-special-cases`, Rows 1–14, `lines 825–866`):
  `specialCase_row01_meanField` through `specialCase_row14_lassoFW`.

## Formalization notes

- In Appendix A.1 (`eq:c-convex-QP`, `lines 699–702`), the signed row-sum diagonal shift
  `c_{is} = (1 / 2) ∑_{j, t} θ_{ij}(s, t)` (`convexQPDiagPaper`) omits absolute values around
  negative pairwise potentials and fails to convexify `eq:energy-convex` on two-node ferromagnetic
  Potts CRFs (`cexP`, `not_convexOn_crfSimplex_convexQPEnergy_paper`); replacing signed terms by
  `|P p q|` (`convexQPDiagAbs`) restores positive semidefiniteness and global convexity
  (`posSemidef_convexQPMatrix_of_abs_le`, `convexOn_convexQPEnergy_of_abs_le`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix Kronecker RealInnerProductSpace

namespace Papers.arxiv_2110_14759

/-! ### 1. Convex QP Relaxation (Section 3.4 `line 359`, Appendix A.1 `eq:energy-convex`,
`eq:c-convex-QP`) -/

section ConvexQP

/-- Any symmetric positive semidefinite matrix `Q` defines a globally convex quadratic energy
`continuousEnergy Q v`. -/
theorem convexOn_continuousEnergy_of_posSemidef {V S : Type*} [Fintype V] [Fintype S]
    [DecidableEq V] [DecidableEq S] {Q : Matrix (V × S) (V × S) ℝ}
    (hQ_symm : Q.IsSymm) (hQ_psd : Q.PosSemidef) (v : EuclideanSpace ℝ (V × S)) :
    ConvexOn ℝ Set.univ (continuousEnergy Q v) := by
  have hconc := (isSemiConcaveAssumption_zero_of_neg_posSemidef hQ_symm.neg
    (by simpa using hQ_psd) (-v)).concaveOn_of_zero
  have heq : (fun x : EuclideanSpace ℝ (V × S) ↦ -continuousEnergy (-Q) (-v) x) =
      continuousEnergy Q v := by
    ext x
    simp only [continuousEnergy_def, map_neg, neg_apply, inner_neg_right, inner_neg_left]
    ring
  rw [← heq]
  exact hconc.neg

variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]

/-- Diagonally shifted pairwise matrix `2 • Matrix.diagonal c.ofLp + P` for quadratic energy
convexification. -/
@[expose]
def convexQPMatrix (P : Matrix (V × S) (V × S) ℝ) (c : EuclideanSpace ℝ (V × S)) :
    Matrix (V × S) (V × S) ℝ :=
  (2 : ℝ) • Matrix.diagonal c.ofLp + P

omit [Fintype V] [Fintype S] in
/-- Definitional unfolding of `convexQPMatrix`. -/
theorem convexQPMatrix_def (P : Matrix (V × S) (V × S) ℝ) (c : EuclideanSpace ℝ (V × S)) :
    convexQPMatrix P c = (2 : ℝ) • Matrix.diagonal c.ofLp + P := rfl

omit [Fintype V] [Fintype S] in
/-- Entry formula for `convexQPMatrix`. -/
@[simp, grind =]
theorem convexQPMatrix_apply (P : Matrix (V × S) (V × S) ℝ) (c : EuclideanSpace ℝ (V × S))
    (p q : V × S) :
    convexQPMatrix P c p q = (if p = q then 2 * c p else 0) + P p q := by
  simp [convexQPMatrix_def, Matrix.diagonal_apply]

omit [Fintype V] [Fintype S] in
/-- `convexQPMatrix P c` is symmetric whenever `P` is symmetric. -/
theorem isSymm_convexQPMatrix {P : Matrix (V × S) (V × S) ℝ} (hP : P.IsSymm)
    (c : EuclideanSpace ℝ (V × S)) : (convexQPMatrix P c).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, convexQPMatrix_apply, hP.apply p q]
  by_cases h : q = p
  · subst h; simp
  · simp [h, ne_comm.mp h]

/-- Diagonally shifted quadratic objective `continuousEnergy (convexQPMatrix P c) (u - c) x`. -/
@[expose]
def convexQPEnergy (P : Matrix (V × S) (V × S) ℝ) (u c x : EuclideanSpace ℝ (V × S)) : ℝ :=
  continuousEnergy (convexQPMatrix P c) (u - c) x

/-- Definitional unfolding of `convexQPEnergy`. -/
theorem convexQPEnergy_def (P : Matrix (V × S) (V × S) ℝ)
    (u c x : EuclideanSpace ℝ (V × S)) :
    convexQPEnergy P u c x = continuousEnergy (convexQPMatrix P c) (u - c) x := rfl

/-- Identity relating `convexQPEnergy P u c` and `continuousEnergy P u`:
`convexQPEnergy P u c x = continuousEnergy P u x + (-⟪c, x⟫ + ∑ p, c p * x p ^ 2)`. -/
theorem convexQPEnergy_eq_add_ravikumar (P : Matrix (V × S) (V × S) ℝ)
    (u c x : EuclideanSpace ℝ (V × S)) :
    convexQPEnergy P u c x =
      continuousEnergy P u x + (-⟪c, x⟫ + ∑ p : V × S, c p * x p ^ 2) := by
  have hdiag : (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ)
      ((2 : ℝ) • Matrix.diagonal c.ofLp) x⟫ = ∑ p : V × S, c p * x p ^ 2 := by
    rw [Matrix.inner_toEuclideanCLM, dotProduct, Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
    have hsum : ∑ p : V × S, x p * (2 * (c p * x p)) = 2 * ∑ p : V × S, c p * x p ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [hsum]
    ring
  have hadd : Matrix.toEuclideanCLM (𝕜 := ℝ) (convexQPMatrix P c) x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) ((2 : ℝ) • Matrix.diagonal c.ofLp) x +
        Matrix.toEuclideanCLM (𝕜 := ℝ) P x := by
    rw [convexQPMatrix_def, map_add, add_apply]
  rw [convexQPEnergy_def, continuousEnergy_def, hadd, inner_add_right, mul_add, hdiag,
    inner_sub_left, continuousEnergy_def]
  ring

/-- On `discreteSimplex V S`, `convexQPEnergy P u c x` agrees with `continuousEnergy P u x`. -/
theorem convexQPEnergy_eq_on_discreteSimplex (P : Matrix (V × S) (V × S) ℝ)
    (u c : EuclideanSpace ℝ (V × S)) {x : EuclideanSpace ℝ (V × S)}
    (hx : x ∈ discreteSimplex V S) :
    convexQPEnergy P u c x = continuousEnergy P u x := by
  obtain ⟨σ, rfl⟩ := mem_discreteSimplex_iff_exists_oneHotAssign.1 hx
  rw [convexQPEnergy_eq_add_ravikumar]
  have hzero : -⟪c, oneHotAssign σ⟫ + ∑ p : V × S, c p * (oneHotAssign σ p) ^ 2 = 0 := by
    rw [PiLp.inner_apply, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ⟨i, s⟩ _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, oneHotAssign_apply]
    split_ifs <;> ring
  linarith

/-- Symmetric diagonal-dominance criterion: if `P` is symmetric and `2 * c p ≥ ∑ q, |P p q|`
for every `p`, then `convexQPMatrix P c` is positive semidefinite. -/
theorem posSemidef_convexQPMatrix_of_abs_le {P : Matrix (V × S) (V × S) ℝ} (hP : P.IsSymm)
    {c : EuclideanSpace ℝ (V × S)} (hc : ∀ p : V × S, (1 / 2 : ℝ) * ∑ q : V × S, |P p q| ≤ c p) :
    (convexQPMatrix P c).PosSemidef := by
  have hHerm : (convexQPMatrix P c).IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (isSymm_convexQPMatrix hP c).eq
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  have hquad : star v ⬝ᵥ (convexQPMatrix P c *ᵥ v) =
      ∑ p : V × S, 2 * c p * v p ^ 2 + ∑ p : V × S, ∑ q : V × S, P p q * v p * v q := by
    simp only [dotProduct, star_trivial, Matrix.mulVec, convexQPMatrix_apply, add_mul, ite_mul,
      zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      ring
  have hdiag_ge : ∑ p : V × S, (∑ q : V × S, |P p q|) * v p ^ 2 ≤
      ∑ p : V × S, 2 * c p * v p ^ 2 := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (by linarith [hc p]) (sq_nonneg (v p))
  have hswap : ∑ p : V × S, (∑ q : V × S, |P p q|) * v p ^ 2 =
      ∑ p : V × S, ∑ q : V × S, |P p q| * v q ^ 2 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hP.apply q p]
  have hpair : 0 ≤ ∑ p : V × S, ∑ q : V × S,
      (|P p q| * (v p ^ 2 + v q ^ 2) + 2 * (P p q * v p * v q)) := by
    refine Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ ?_
    have habs : -(|P p q| * |v p| * |v q|) ≤ P p q * v p * v q := by
      have h1 : -(P p q * v p * v q) ≤ |P p q * v p * v q| := neg_le_abs _
      rw [abs_mul, abs_mul] at h1
      linarith
    have hsq : 2 * (|v p| * |v q|) ≤ v p ^ 2 + v q ^ 2 := by
      have h0 : 0 ≤ (|v p| - |v q|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (v p), sq_abs (v q)]
    have hmul : |P p q| * (2 * (|v p| * |v q|)) ≤ |P p q| * (v p ^ 2 + v q ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
    linarith
  have hsum_id :
      2 * (∑ p : V × S, (∑ q : V × S, |P p q|) * v p ^ 2) +
        2 * ∑ p : V × S, ∑ q : V × S, P p q * v p * v q =
      ∑ p : V × S, ∑ q : V × S, (|P p q| * (v p ^ 2 + v q ^ 2) + 2 * (P p q * v p * v q)) := by
    have h1 : ∑ p : V × S, (∑ q : V × S, |P p q|) * v p ^ 2 =
        ∑ p : V × S, ∑ q : V × S, |P p q| * v p ^ 2 := by
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_mul _ _ _
    have hsum12 :
        2 * (∑ p : V × S, ∑ q : V × S, |P p q| * v p ^ 2) =
          ∑ p : V × S, ∑ q : V × S, |P p q| * (v p ^ 2 + v q ^ 2) := by
      rw [two_mul]
      conv_lhs =>
        rhs
        rw [← h1, hswap]
      simp_rw [← Finset.sum_add_distrib, ← mul_add]
    rw [h1, hsum12, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib]
  linarith

/-- Absolute-row-sum diagonal shift vector `p ↦ (1 / 2) * ∑ q, |P p q|`. -/
@[expose]
def convexQPDiagAbs (P : Matrix (V × S) (V × S) ℝ) : EuclideanSpace ℝ (V × S) :=
  WithLp.toLp 2 (fun p ↦ (1 / 2 : ℝ) * ∑ q : V × S, |P p q|)

omit [DecidableEq V] [DecidableEq S] in
/-- Definitional unfolding of `convexQPDiagAbs`. -/
theorem convexQPDiagAbs_def (P : Matrix (V × S) (V × S) ℝ) :
    convexQPDiagAbs P = WithLp.toLp 2 (fun p ↦ (1 / 2 : ℝ) * ∑ q : V × S, |P p q|) := rfl

omit [DecidableEq V] [DecidableEq S] in
/-- Coordinate formula for `convexQPDiagAbs`. -/
@[simp, grind =]
theorem convexQPDiagAbs_apply (P : Matrix (V × S) (V × S) ℝ) (p : V × S) :
    convexQPDiagAbs P p = (1 / 2 : ℝ) * ∑ q : V × S, |P p q| := rfl

omit [DecidableEq V] [DecidableEq S] in
/-- `convexQPDiagAbs P` has nonnegative entries everywhere. -/
theorem convexQPDiagAbs_nonneg (P : Matrix (V × S) (V × S) ℝ) (p : V × S) :
    0 ≤ convexQPDiagAbs P p := by
  rw [convexQPDiagAbs_apply]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Whenever `P` is symmetric and `(1 / 2) * ∑ q, |P p q| ≤ c p` for all `p`,
`convexQPEnergy P u c` is globally convex on `Set.univ`. -/
theorem convexOn_convexQPEnergy_of_abs_le {P : Matrix (V × S) (V × S) ℝ} (hP : P.IsSymm)
    (u : EuclideanSpace ℝ (V × S)) {c : EuclideanSpace ℝ (V × S)}
    (hc : ∀ p : V × S, (1 / 2 : ℝ) * ∑ q : V × S, |P p q| ≤ c p) :
    ConvexOn ℝ Set.univ (convexQPEnergy P u c) :=
  convexOn_continuousEnergy_of_posSemidef (isSymm_convexQPMatrix hP c)
    (posSemidef_convexQPMatrix_of_abs_le hP hc) (u - c)

/-- For symmetric `P`, minimizing `convexQPEnergy P u c` with indicator regularizer
`charIndicator (crfSimplex V S)` satisfies `IsGFWAssumptions` on `Set.univ` with semi-concavity
modulus `‖Matrix.toEuclideanCLM (convexQPMatrix P c)‖` and strong-convexity modulus `0`. -/
theorem convexFW_assumptions [Nonempty (V → S)] {P : Matrix (V × S) (V × S) ℝ}
    (hP : P.IsSymm) (u c : EuclideanSpace ℝ (V × S)) :
    IsGFWAssumptions (Set.univ : Set (EuclideanSpace ℝ (V × S)))
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (convexQPMatrix P c)‖ 0
      (convexQPEnergy P u c) (energyGrad (convexQPMatrix P c) (u - c))
      (VariationalAnalysis.charIndicator (crfSimplex V S)) :=
  ⟨isSemiConcaveAssumption_continuousEnergy (isSymm_convexQPMatrix hP c) (u - c),
    isStrongConvexRegAssumption_charIndicator crfSimplex_nonempty isCompact_crfSimplex
      convex_crfSimplex (Set.subset_univ _)⟩

/-- Signed-row-sum diagonal shift vector `p ↦ (1 / 2) * ∑ q, P p q` without absolute values. -/
@[expose]
def convexQPDiagPaper (P : Matrix (V × S) (V × S) ℝ) : EuclideanSpace ℝ (V × S) :=
  WithLp.toLp 2 (fun p ↦ (1 / 2 : ℝ) * ∑ q : V × S, P p q)

omit [DecidableEq V] [DecidableEq S] in
/-- Definitional unfolding of `convexQPDiagPaper`. -/
theorem convexQPDiagPaper_def (P : Matrix (V × S) (V × S) ℝ) :
    convexQPDiagPaper P = WithLp.toLp 2 (fun p ↦ (1 / 2 : ℝ) * ∑ q : V × S, P p q) := rfl

omit [DecidableEq V] [DecidableEq S] in
/-- Coordinate formula for `convexQPDiagPaper`. -/
@[simp, grind =]
theorem convexQPDiagPaper_apply (P : Matrix (V × S) (V × S) ℝ) (p : V × S) :
    convexQPDiagPaper P p = (1 / 2 : ℝ) * ∑ q : V × S, P p q := rfl

/-- Two-node two-label ferromagnetic Potts pairwise matrix on `Fin 2 × Fin 2` with entries `-1`
when `p.1 ≠ q.1 ∧ p.2 = q.2` and `0` otherwise. -/
@[expose]
def cexP : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun p q ↦ if p.1 ≠ q.1 ∧ p.2 = q.2 then (-1 : ℝ) else 0

/-- Definitional unfolding of `cexP`. -/
theorem cexP_def :
    cexP = Matrix.of fun (p q : Fin 2 × Fin 2) ↦
      if p.1 ≠ q.1 ∧ p.2 = q.2 then (-1 : ℝ) else 0 := rfl

/-- The pairwise matrix `cexP` is symmetric. -/
lemma cexP_isSymm : cexP.IsSymm := by
  ext ⟨i, s⟩ ⟨j, t⟩
  simp only [Matrix.transpose_apply, cexP_def, Matrix.of_apply, ne_comm, eq_comm]

/-- The diagonal node blocks of `cexP` vanish identically. -/
lemma cexP_diag_zero (i s t : Fin 2) : cexP (i, s) (i, t) = 0 := by
  simp [cexP_def]

/-- Every entry of `convexQPDiagPaper cexP` equals `-1 / 2`. -/
lemma convexQPDiagPaper_cexP_apply (p : Fin 2 × Fin 2) :
    convexQPDiagPaper cexP p = (-1 / 2 : ℝ) := by
  rcases p with ⟨i, s⟩
  fin_cases i <;> fin_cases s <;>
    simp [convexQPDiagPaper_apply, Fintype.sum_prod_type, cexP_def] <;> norm_num

/-- On the symmetric zero-block-diagonal pairwise matrix `cexP` over `Fin 2 × Fin 2` with zero
unary potential, the signed row-sum shift `convexQPDiagPaper cexP` has negative entries, fails to
make `convexQPMatrix cexP (convexQPDiagPaper cexP)` positive semidefinite, and fails to make
`convexQPEnergy cexP 0 (convexQPDiagPaper cexP)` convex on `crfSimplex (Fin 2) (Fin 2)` or
`Set.univ`. -/
theorem not_convexOn_crfSimplex_convexQPEnergy_paper :
    cexP.IsSymm ∧ (∀ i s t : Fin 2, cexP (i, s) (i, t) = 0) ∧
      (∃ p : Fin 2 × Fin 2, convexQPDiagPaper cexP p < 0) ∧
      ¬ (convexQPMatrix cexP (convexQPDiagPaper cexP)).PosSemidef ∧
      ¬ ConvexOn ℝ (crfSimplex (Fin 2) (Fin 2))
          (convexQPEnergy cexP 0 (convexQPDiagPaper cexP)) ∧
      ¬ ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2 × Fin 2)))
          (convexQPEnergy cexP 0 (convexQPDiagPaper cexP)) := by
  let x0 : EuclideanSpace ℝ (Fin 2 × Fin 2) := oneHotAssign (fun _ : Fin 2 ↦ (0 : Fin 2))
  let x1 : EuclideanSpace ℝ (Fin 2 × Fin 2) := oneHotAssign (fun _ : Fin 2 ↦ (1 : Fin 2))
  let xm : EuclideanSpace ℝ (Fin 2 × Fin 2) := (1 / 2 : ℝ) • x0 + (1 / 2 : ℝ) • x1
  have hx0_mem : x0 ∈ crfSimplex (Fin 2) (Fin 2) := (oneHotAssign_mem_discreteSimplex _).1
  have hx1_mem : x1 ∈ crfSimplex (Fin 2) (Fin 2) := (oneHotAssign_mem_discreteSimplex _).1
  have heval : ∀ x : EuclideanSpace ℝ (Fin 2 × Fin 2),
      convexQPEnergy cexP 0 (convexQPDiagPaper cexP) x =
        (1 / 2 : ℝ) * ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
          x p * convexQPMatrix cexP (convexQPDiagPaper cexP) p q * x q +
          ∑ p : Fin 2 × Fin 2, (1 / 2 : ℝ) * x p := by
    intro x
    rw [convexQPEnergy_def, continuousEnergy_def, Matrix.inner_toEuclideanCLM, dotProduct]
    simp only [Matrix.mulVec, dotProduct, zero_sub, inner_neg_left, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, convexQPDiagPaper_cexP_apply, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
  have hx0_val : convexQPEnergy cexP 0 (convexQPDiagPaper cexP) x0 = -1 := by
    rw [heval]
    simp [x0, Fintype.sum_prod_type, Fin.sum_univ_two, convexQPMatrix_apply,
      cexP_def, oneHotAssign_apply]
    norm_num
  have hx1_val : convexQPEnergy cexP 0 (convexQPDiagPaper cexP) x1 = -1 := by
    rw [heval]
    simp [x1, Fintype.sum_prod_type, Fin.sum_univ_two, convexQPMatrix_apply,
      cexP_def, oneHotAssign_apply]
    norm_num
  have hxm_val : convexQPEnergy cexP 0 (convexQPDiagPaper cexP) xm = 0 := by
    rw [heval]
    simp [xm, x0, x1, Fintype.sum_prod_type, Fin.sum_univ_two, convexQPMatrix_apply,
      cexP_def, oneHotAssign_apply]
    norm_num
  have hnot_conv_simplex : ¬ ConvexOn ℝ (crfSimplex (Fin 2) (Fin 2))
      (convexQPEnergy cexP 0 (convexQPDiagPaper cexP)) := by
    intro hconv
    have hle := hconv.2 hx0_mem hx1_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hle
    change convexQPEnergy cexP 0 (convexQPDiagPaper cexP) xm ≤
        (1 / 2 : ℝ) * convexQPEnergy cexP 0 (convexQPDiagPaper cexP) x0 +
          (1 / 2 : ℝ) * convexQPEnergy cexP 0 (convexQPDiagPaper cexP) x1 at hle
    linarith [hx0_val, hx1_val, hxm_val]
  have hnot_conv_univ : ¬ ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2 × Fin 2)))
      (convexQPEnergy cexP 0 (convexQPDiagPaper cexP)) := fun h ↦
    hnot_conv_simplex (h.subset (Set.subset_univ _) convex_crfSimplex)
  have hnot_psd : ¬ (convexQPMatrix cexP (convexQPDiagPaper cexP)).PosSemidef := fun hpsd ↦
    hnot_conv_univ (convexOn_continuousEnergy_of_posSemidef (isSymm_convexQPMatrix cexP_isSymm _)
      hpsd _)
  exact ⟨cexP_isSymm, cexP_diag_zero, ⟨(0, 0), by rw [convexQPDiagPaper_cexP_apply]; norm_num⟩,
    hnot_psd, hnot_conv_simplex, hnot_conv_univ⟩

end ConvexQP

/-! ### 2. CCCP for QP Relaxations 1 & 2 (Appendix A.3, `lines 812–823`) -/

section CCCPQPRelaxations

variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]

/-- Diagonal quadratic term `continuousEnergy ((-2 : ℝ) • Matrix.diagonal c.ofLp) 0 x`. -/
@[expose]
def cccpQP1Concave (c : EuclideanSpace ℝ (V × S)) (x : EuclideanSpace ℝ (V × S)) : ℝ :=
  continuousEnergy ((-2 : ℝ) • Matrix.diagonal c.ofLp) 0 x

/-- Definitional unfolding of `cccpQP1Concave`. -/
theorem cccpQP1Concave_def (c : EuclideanSpace ℝ (V × S)) (x : EuclideanSpace ℝ (V × S)) :
    cccpQP1Concave c x = continuousEnergy ((-2 : ℝ) • Matrix.diagonal c.ofLp) 0 x := rfl

/-- Gradient map `energyGrad ((-2 : ℝ) • Matrix.diagonal c.ofLp) 0 x` of `cccpQP1Concave c`. -/
@[expose]
def cccpQP1ConcaveGrad (c : EuclideanSpace ℝ (V × S)) (x : EuclideanSpace ℝ (V × S)) :
    EuclideanSpace ℝ (V × S) :=
  energyGrad ((-2 : ℝ) • Matrix.diagonal c.ofLp) 0 x

/-- Definitional unfolding of `cccpQP1ConcaveGrad`. -/
theorem cccpQP1ConcaveGrad_def (c : EuclideanSpace ℝ (V × S)) (x : EuclideanSpace ℝ (V × S)) :
    cccpQP1ConcaveGrad c x = energyGrad ((-2 : ℝ) • Matrix.diagonal c.ofLp) 0 x := rfl

/-- Diagonally shifted quadratic term `continuousEnergy (convexQPMatrix P c) u x`. -/
@[expose]
def cccpQP1Convex (P : Matrix (V × S) (V × S) ℝ) (u c x : EuclideanSpace ℝ (V × S)) : ℝ :=
  continuousEnergy (convexQPMatrix P c) u x

/-- Definitional unfolding of `cccpQP1Convex`. -/
theorem cccpQP1Convex_def (P : Matrix (V × S) (V × S) ℝ)
    (u c x : EuclideanSpace ℝ (V × S)) :
    cccpQP1Convex P u c x = continuousEnergy (convexQPMatrix P c) u x := rfl

/-- Additive decomposition
`cccpQP1Concave c x + cccpQP1Convex P u c x = continuousEnergy P u x`. -/
theorem cccpQP1_add_eq (P : Matrix (V × S) (V × S) ℝ) (u c x : EuclideanSpace ℝ (V × S)) :
    cccpQP1Concave c x + cccpQP1Convex P u c x = continuousEnergy P u x := by
  simp only [cccpQP1Concave_def, cccpQP1Convex_def, convexQPMatrix_def, continuousEnergy_def,
    inner_zero_left, add_zero, map_add, map_smul, add_apply, smul_apply, inner_add_right,
    real_inner_smul_right]
  ring

/-- When `P` is symmetric, `0 ≤ c` coordinatewise, and `convexQPMatrix P c` is positive
semidefinite, the concave-convex splitting `(cccpQP1Concave c, cccpQP1Convex P u c)` over
`crfSimplex V S` satisfies `IsGFWAssumptions` on `Set.univ` with moduli `0` and `0`. -/
theorem cccpQP1_assumptions [Nonempty (V → S)] {P : Matrix (V × S) (V × S) ℝ}
    (hP : P.IsSymm) (u : EuclideanSpace ℝ (V × S)) {c : EuclideanSpace ℝ (V × S)}
    (hc_nn : ∀ p : V × S, 0 ≤ c p) (hc_psd : (convexQPMatrix P c).PosSemidef) :
    IsGFWAssumptions (Set.univ : Set (EuclideanSpace ℝ (V × S))) 0 0
      (cccpQP1Concave c) (cccpQP1ConcaveGrad c)
      (TauCeti.domainErealRegularizer (cccpQP1Convex P u c) (crfSimplex V S)) := by
  have hdiag_symm : ((-2 : ℝ) • Matrix.diagonal c.ofLp).IsSymm := by
    ext p q
    simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    by_cases h : q = p
    · subst h; simp
    · simp [h, ne_comm.mp h]
  have hdiag_nsd : (-((-2 : ℝ) • Matrix.diagonal c.ofLp)).PosSemidef := by
    have heq : -((-2 : ℝ) • Matrix.diagonal c.ofLp) = Matrix.diagonal (fun p ↦ 2 * c p) := by
      ext p q
      simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
      split_ifs <;> ring
    rw [heq]
    let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing
    exact Matrix.PosSemidef.diagonal fun p ↦ mul_nonneg zero_le_two (hc_nn p)
  have hf := isSemiConcaveAssumption_zero_of_neg_posSemidef hdiag_symm hdiag_nsd 0
  have hg_conv : ConvexOn ℝ (crfSimplex V S) (cccpQP1Convex P u c) :=
    (convexOn_continuousEnergy_of_posSemidef (isSymm_convexQPMatrix hP c) hc_psd u).subset
      (Set.subset_univ _) convex_crfSimplex
  have hg_cont : Continuous (cccpQP1Convex P u c) := by
    have heq : cccpQP1Convex P u c = fun x ↦
        (1 / 2) * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (convexQPMatrix P c) x⟫ + ⟪u, x⟫ :=
      funext fun x ↦ by rw [cccpQP1Convex_def, continuousEnergy_def]
    rw [heq]
    exact (continuous_const.mul (continuous_id.inner
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (convexQPMatrix P c)).continuous)).add
      ((innerSL ℝ u).continuous)
  have hg := isStrongConvexRegAssumption_domainErealRegularizer le_rfl crfSimplex_nonempty
    isCompact_crfSimplex convex_crfSimplex (Set.subset_univ _) hg_cont.continuousOn
    (strongConvexOn_zero.2 hg_conv)
  exact ⟨hf, hg⟩

/-- Kronecker-shifted homogeneous quadratic term
`continuousEnergy (P + (1 : Matrix V V ℝ) ⊗ₖ M) 0 x`. -/
@[expose]
def cccpQP2Concave (P : Matrix (V × S) (V × S) ℝ) (M : Matrix S S ℝ)
    (x : EuclideanSpace ℝ (V × S)) : ℝ :=
  continuousEnergy (P + (1 : Matrix V V ℝ) ⊗ₖ M) 0 x

/-- Definitional unfolding of `cccpQP2Concave`. -/
theorem cccpQP2Concave_def (P : Matrix (V × S) (V × S) ℝ) (M : Matrix S S ℝ)
    (x : EuclideanSpace ℝ (V × S)) :
    cccpQP2Concave P M x = continuousEnergy (P + (1 : Matrix V V ℝ) ⊗ₖ M) 0 x := rfl

/-- Compensating Kronecker quadratic plus unary term
`continuousEnergy (-((1 : Matrix V V ℝ) ⊗ₖ M)) u x`. -/
@[expose]
def cccpQP2Convex (M : Matrix S S ℝ) (u x : EuclideanSpace ℝ (V × S)) : ℝ :=
  continuousEnergy (-((1 : Matrix V V ℝ) ⊗ₖ M)) u x

/-- Definitional unfolding of `cccpQP2Convex`. -/
theorem cccpQP2Convex_def (M : Matrix S S ℝ) (u x : EuclideanSpace ℝ (V × S)) :
    cccpQP2Convex M u x = continuousEnergy (-((1 : Matrix V V ℝ) ⊗ₖ M)) u x := rfl

/-- Kronecker-splitting identities relating `cccpQP2Concave P M x`, `cccpQP2Convex M u x`, and
`continuousEnergy P u x`. -/
theorem cccpQP2_eq (P : Matrix (V × S) (V × S) ℝ) (M : Matrix S S ℝ)
    (u x : EuclideanSpace ℝ (V × S)) :
    cccpQP2Concave P M x =
        continuousEnergy P u x +
          (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 : Matrix V V ℝ) ⊗ₖ M) x⟫ -
          ⟪u, x⟫ ∧
      cccpQP2Concave P M x + cccpQP2Convex M u x = continuousEnergy P u x := by
  simp only [cccpQP2Concave_def, cccpQP2Convex_def, continuousEnergy_def, inner_zero_left,
    add_zero, map_add, map_neg, add_apply, neg_apply, inner_add_right, inner_neg_right]
  constructor <;> ring

/-- When `P` and `M` are symmetric and `-(P + (1 : Matrix V V ℝ) ⊗ₖ M)` and `-M` are positive
semidefinite, the splitting `(cccpQP2Concave P M, cccpQP2Convex M u)` over `crfSimplex V S`
satisfies `IsGFWAssumptions` on `Set.univ` with moduli `0` and `0`. -/
theorem cccpQP2_assumptions [Nonempty (V → S)] {P : Matrix (V × S) (V × S) ℝ}
    {M : Matrix S S ℝ} (u : EuclideanSpace ℝ (V × S)) (hP_symm : P.IsSymm) (hM_symm : M.IsSymm)
    (hconc : (-(P + (1 : Matrix V V ℝ) ⊗ₖ M)).PosSemidef) (hM_nsd : (-M).PosSemidef) :
    IsGFWAssumptions (Set.univ : Set (EuclideanSpace ℝ (V × S))) 0 0
      (cccpQP2Concave P M) (energyGrad (P + (1 : Matrix V V ℝ) ⊗ₖ M) 0)
      (TauCeti.domainErealRegularizer (cccpQP2Convex M u) (crfSimplex V S)) := by
  have hI_M_symm : ((1 : Matrix V V ℝ) ⊗ₖ M).IsSymm := by
    ext ⟨i, s⟩ ⟨j, t⟩
    simp only [Matrix.transpose_apply, Matrix.kronecker_apply, Matrix.one_apply, eq_comm,
      hM_symm.apply s t]
  have hIM_nsd : (-((1 : Matrix V V ℝ) ⊗ₖ M)).PosSemidef := by
    have hneg : (-((1 : Matrix V V ℝ) ⊗ₖ M)) = (1 : Matrix V V ℝ) ⊗ₖ (-M) := by
      ext ⟨i, s⟩ ⟨j, t⟩; simp
    rw [hneg]
    let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing
    exact (Matrix.PosSemidef.one (R := ℝ) (n := V)).kronecker hM_nsd
  have hf := isSemiConcaveAssumption_zero_of_neg_posSemidef (hP_symm.add hI_M_symm) hconc 0
  have hg_conv : ConvexOn ℝ (crfSimplex V S) (cccpQP2Convex M u) :=
    (convexOn_continuousEnergy_of_posSemidef hI_M_symm.neg hIM_nsd u).subset
      (Set.subset_univ _) convex_crfSimplex
  have hg_cont : Continuous (cccpQP2Convex M u) := by
    have heq : cccpQP2Convex M u = fun x ↦
        (1 / 2) * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (-((1 : Matrix V V ℝ) ⊗ₖ M)) x⟫ + ⟪u, x⟫ :=
      funext fun x ↦ by rw [cccpQP2Convex_def, continuousEnergy_def]
    rw [heq]
    exact (continuous_const.mul (continuous_id.inner
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (-((1 : Matrix V V ℝ) ⊗ₖ M))).continuous)).add
      ((innerSL ℝ u).continuous)
  have hg := isStrongConvexRegAssumption_domainErealRegularizer le_rfl crfSimplex_nonempty
    isCompact_crfSimplex convex_crfSimplex (Set.subset_univ _) hg_cont.continuousOn
    (strongConvexOn_zero.2 hg_conv)
  exact ⟨hf, hg⟩

end CCCPQPRelaxations

/-! ### 3. Summary Table 4 (Appendix A.4 `tab:summary-special-cases`, Rows 1–14, `lines 825–866`) -/

section SummarySpecialCases

variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]

/-- Parallel mean-field instantiation: for symmetric `P`, `continuousEnergy P u` with unit-weight
negative-entropy regularizer `entropyRegPotential 1` on `crfSimplex V S` satisfies
`IsGFWAssumptions` with moduli `‖Matrix.toEuclideanCLM P‖` and `1`, and evaluates `compositeObj`
to `continuousEnergy P u x + entropyRegPotential 1 x` on `crfSimplex V S`. -/
theorem specialCase_row01_meanField [Nonempty (V → S)] {P : Matrix (V × S) (V × S) ℝ}
    (hP : P.IsSymm) (u : EuclideanSpace ℝ (V × S)) :
    IsGFWAssumptions (Set.univ : Set (EuclideanSpace ℝ (V × S)))
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖ 1 (continuousEnergy P u) (energyGrad P u)
      (TauCeti.domainErealRegularizer (entropyRegPotential (V := V) (S := S) 1)
        (crfSimplex V S)) ∧
      ∀ x ∈ crfSimplex V S,
        TauCeti.compositeObj (continuousEnergy P u)
          (TauCeti.domainErealRegularizer (entropyRegPotential (V := V) (S := S) 1)
            (crfSimplex V S)) x =
          continuousEnergy P u x + entropyRegPotential 1 x :=
  ⟨isGFWAssumptions_crf_entropy hP u zero_le_one,
    fun _ hx ↦ compositeObj_domainErealRegularizer_eq P u _ hx⟩

/-- First convergent mean-field concave-convex instantiation: when `P` and `M` are symmetric and
`-(P + (1 : Matrix V V ℝ) ⊗ₖ M)` and `-M` are positive semidefinite, the Kronecker-shifted energy
and regularizer satisfy `IsGFWAssumptions` with moduli `0` and `1` and evaluate `compositeObj` to
`continuousEnergy P u x + entropyRegPotential 1 x` on `crfSimplex V S`. -/
theorem specialCase_row02_convergentMF1 [Nonempty (V → S)] {P : Matrix (V × S) (V × S) ℝ}
    {M : Matrix S S ℝ} (u : EuclideanSpace ℝ (V × S)) (hP : P.IsSymm) (hM : M.IsSymm)
    (hconc : (-(P + (1 : Matrix V V ℝ) ⊗ₖ M)).PosSemidef) (hM_nsd : (-M).PosSemidef) :
    let Q := P + (1 : Matrix V V ℝ) ⊗ₖ M
    let gFun := fun x : EuclideanSpace ℝ (V × S) ↦
      -(1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 : Matrix V V ℝ) ⊗ₖ M) x⟫ +
        entropyRegPotential 1 x
    IsGFWAssumptions (Set.univ : Set (EuclideanSpace ℝ (V × S))) 0 1
      (continuousEnergy Q u) (energyGrad Q u)
      (TauCeti.domainErealRegularizer gFun (crfSimplex V S)) ∧
      ∀ x ∈ crfSimplex V S,
        TauCeti.compositeObj (continuousEnergy Q u)
          (TauCeti.domainErealRegularizer gFun (crfSimplex V S)) x =
          continuousEnergy P u x + entropyRegPotential 1 x :=
  convergentMF1_assumptions u hP hM hconc hM_nsd

/-- Second convergent mean-field concave-approximation instantiation: when `P` and `M` are
symmetric and `-(P + (1 : Matrix V V ℝ) ⊗ₖ M)` is positive semidefinite, the Kronecker-shifted
energy with unit entropic regularizer satisfies `IsGFWAssumptions` with moduli `0` and `1` and
evaluates `compositeObj` to `continuousEnergy P u x + (1 / 2) * ⟪x, (1 ⊗ₖ M) x⟫ +
entropyRegPotential 1 x` on `crfSimplex V S`. -/
theorem specialCase_row03_convergentMF2 [Nonempty (V → S)] {P : Matrix (V × S) (V × S) ℝ}
    {M : Matrix S S ℝ} (u : EuclideanSpace ℝ (V × S)) (hP : P.IsSymm) (hM : M.IsSymm)
    (hconc : (-(P + (1 : Matrix V V ℝ) ⊗ₖ M)).PosSemidef) :
    let Q := P + (1 : Matrix V V ℝ) ⊗ₖ M
    IsGFWAssumptions (Set.univ : Set (EuclideanSpace ℝ (V × S))) 0 1
      (continuousEnergy Q u) (energyGrad Q u)
      (TauCeti.domainErealRegularizer (entropyRegPotential (V := V) (S := S) 1)
        (crfSimplex V S)) ∧
      ∀ x ∈ crfSimplex V S,
        TauCeti.compositeObj (continuousEnergy Q u)
          (TauCeti.domainErealRegularizer (entropyRegPotential (V := V) (S := S) 1)
            (crfSimplex V S)) x =
          continuousEnergy P u x +
            (1 / 2 : ℝ) * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 : Matrix V V ℝ) ⊗ₖ M) x⟫ +
            entropyRegPotential 1 x :=
  convergentMF2_assumptions u hP hM hconc

/-- Nonconvex unregularized Frank-Wolfe instantiation: for symmetric `P`, `continuousEnergy P u`
with indicator regularizer `charIndicator (crfSimplex V S)` satisfies `IsGFWAssumptions` with
moduli `‖Matrix.toEuclideanCLM P‖` and `0` and evaluates `compositeObj` to `continuousEnergy P u x`
on `crfSimplex V S`. -/
theorem specialCase_row04_nonconvexFW [Nonempty (V → S)] {P : Matrix (V × S) (V × S) ℝ}
    (hP : P.IsSymm) (u : EuclideanSpace ℝ (V × S)) :
    IsGFWAssumptions (Set.univ : Set (EuclideanSpace ℝ (V × S)))
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖ 0 (continuousEnergy P u) (energyGrad P u)
      (VariationalAnalysis.charIndicator (crfSimplex V S)) ∧
      ∀ x ∈ crfSimplex V S,
        TauCeti.compositeObj (continuousEnergy P u)
          (VariationalAnalysis.charIndicator (crfSimplex V S)) x = continuousEnergy P u x := by
  refine ⟨⟨isSemiConcaveAssumption_continuousEnergy hP u,
    isStrongConvexRegAssumption_charIndicator crfSimplex_nonempty isCompact_crfSimplex
      convex_crfSimplex (Set.subset_univ _)⟩, fun x hx ↦ ?_⟩
  simp [TauCeti.compositeObj_def, VariationalAnalysis.charIndicator_of_mem hx]

/-- Diagonally shifted Frank-Wolfe instantiation: for symmetric `P`, `convexQPEnergy P u c` with
indicator regularizer `charIndicator (crfSimplex V S)` satisfies `IsGFWAssumptions` with moduli
`‖Matrix.toEuclideanCLM (convexQPMatrix P c)‖` and `0` and evaluates `compositeObj` to
`continuousEnergy P u x + (-⟪c, x⟫ + ∑ p, c p * x p ^ 2)` on `crfSimplex V S`. -/
theorem specialCase_row05_convexFW [Nonempty (V → S)] {P : Matrix (V × S) (V × S) ℝ}
    (hP : P.IsSymm) (u c : EuclideanSpace ℝ (V × S)) :
    IsGFWAssumptions (Set.univ : Set (EuclideanSpace ℝ (V × S)))
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (convexQPMatrix P c)‖ 0
      (convexQPEnergy P u c) (energyGrad (convexQPMatrix P c) (u - c))
      (VariationalAnalysis.charIndicator (crfSimplex V S)) ∧
      ∀ x ∈ crfSimplex V S,
        TauCeti.compositeObj (convexQPEnergy P u c)
          (VariationalAnalysis.charIndicator (crfSimplex V S)) x =
          continuousEnergy P u x + (-⟪c, x⟫ + ∑ p : V × S, c p * x p ^ 2) := by
  refine ⟨convexFW_assumptions hP u c, fun x hx ↦ ?_⟩
  simp [TauCeti.compositeObj_def, VariationalAnalysis.charIndicator_of_mem hx,
    convexQPEnergy_eq_add_ravikumar]

/-- First quadratic concave-convex instantiation: when `P` is symmetric, `0 ≤ c` coordinatewise,
and `convexQPMatrix P c` is positive semidefinite, `(cccpQP1Concave c, cccpQP1Convex P u c)`
satisfies `IsGFWAssumptions` with moduli `0` and `0` and evaluates `compositeObj` to
`continuousEnergy P u x` on `crfSimplex V S`. -/
theorem specialCase_row06_cccpQP1 [Nonempty (V → S)] {P : Matrix (V × S) (V × S) ℝ}
    (hP : P.IsSymm) (u : EuclideanSpace ℝ (V × S)) {c : EuclideanSpace ℝ (V × S)}
    (hc_nn : ∀ p : V × S, 0 ≤ c p) (hc_psd : (convexQPMatrix P c).PosSemidef) :
    IsGFWAssumptions (Set.univ : Set (EuclideanSpace ℝ (V × S))) 0 0
      (cccpQP1Concave c) (cccpQP1ConcaveGrad c)
      (TauCeti.domainErealRegularizer (cccpQP1Convex P u c) (crfSimplex V S)) ∧
      ∀ x ∈ crfSimplex V S,
        TauCeti.compositeObj (cccpQP1Concave c)
          (TauCeti.domainErealRegularizer (cccpQP1Convex P u c) (crfSimplex V S)) x =
          continuousEnergy P u x := by
  refine ⟨cccpQP1_assumptions hP u hc_nn hc_psd, fun x hx ↦ ?_⟩
  simp [TauCeti.compositeObj_def, hx, cccpQP1_add_eq]

/-- Second quadratic concave-convex instantiation: when `P` and `M` are symmetric and
`-(P + (1 : Matrix V V ℝ) ⊗ₖ M)` and `-M` are positive semidefinite, `(cccpQP2Concave P M,
cccpQP2Convex M u)` satisfies `IsGFWAssumptions` with moduli `0` and `0` and evaluates
`compositeObj` to `continuousEnergy P u x` on `crfSimplex V S`. -/
theorem specialCase_row07_cccpQP2 [Nonempty (V → S)] {P : Matrix (V × S) (V × S) ℝ}
    {M : Matrix S S ℝ} (u : EuclideanSpace ℝ (V × S)) (hP : P.IsSymm) (hM : M.IsSymm)
    (hconc : (-(P + (1 : Matrix V V ℝ) ⊗ₖ M)).PosSemidef) (hM_nsd : (-M).PosSemidef) :
    IsGFWAssumptions (Set.univ : Set (EuclideanSpace ℝ (V × S))) 0 0
      (cccpQP2Concave P M) (energyGrad (P + (1 : Matrix V V ℝ) ⊗ₖ M) 0)
      (TauCeti.domainErealRegularizer (cccpQP2Convex M u) (crfSimplex V S)) ∧
      ∀ x ∈ crfSimplex V S,
        TauCeti.compositeObj (cccpQP2Concave P M)
          (TauCeti.domainErealRegularizer (cccpQP2Convex M u) (crfSimplex V S)) x =
          continuousEnergy P u x := by
  refine ⟨cccpQP2_assumptions u hP hM hconc hM_nsd, fun x hx ↦ ?_⟩
  simp [TauCeti.compositeObj_def, hx, (cccpQP2_eq P M u x).2]

omit [DecidableEq V] [DecidableEq S] in
/-- Linear-programming local-consistency Frank-Wolfe instantiation: for `0 ≤ lam`,
`lpEnergy θ + meshiReg src dst lam` with indicator regularizer on `localPolytope src dst` satisfies
`IsGFWAssumptions` with moduli `lam * ‖lpConsistencyMap src dst‖ ^ 2` and `0` and evaluates
`compositeObj` to `lpEnergy θ x + meshiReg src dst lam x` on `localPolytope src dst`. -/
theorem specialCase_row08_lpMeshi {ℰ : Type*} [Fintype ℰ] [Nonempty (V → S)]
    (src dst : ℰ → V) (θ : LPRelaxSpace V ℰ S) {lam : ℝ} (hlam : 0 ≤ lam) :
    let A := lpConsistencyMap (V := V) (ℰ := ℰ) (S := S) src dst
    IsGFWAssumptions (Set.univ : Set (LPRelaxSpace V ℰ S)) (lam * ‖A‖ ^ 2) 0
      (fun x ↦ lpEnergy θ x + meshiReg src dst lam x)
      (fun x ↦ θ + meshiGrad src dst lam x)
      (VariationalAnalysis.charIndicator (localPolytope src dst)) ∧
      ∀ x ∈ localPolytope (S := S) src dst,
        TauCeti.compositeObj (fun z ↦ lpEnergy θ z + meshiReg src dst lam z)
          (VariationalAnalysis.charIndicator (localPolytope src dst)) x =
          lpEnergy θ x + meshiReg src dst lam x := by
  refine ⟨meshi_assumptions src dst θ hlam, fun x hx ↦ ?_⟩
  simp [TauCeti.compositeObj_def, VariationalAnalysis.charIndicator_of_mem hx]

omit [DecidableEq S] in
/-- Linear-programming Bethe-entropy Frank-Wolfe instantiation: for `0 < η` and nonempty interior
polytope `localPolytopePos src dst η`, both `lpEnergy θ ± betheApproxEntropy src dst` satisfy
`IsGFWAssumptions` on `lpPositiveOrthant η` with indicator regularizer on
`localPolytopePos src dst η`, and `compositeObj` evaluates to
`lpEnergy θ x ± betheApproxEntropy src dst x` on `localPolytope src dst`. -/
theorem specialCase_row09_lpBethe {ℰ : Type*} [Fintype ℰ] (src dst : ℰ → V) {η : ℝ} (hη : 0 < η)
    (θ : LPRelaxSpace V ℰ S) (hne : (localPolytopePos (S := S) src dst η).Nonempty) :
    IsGFWAssumptions (lpPositiveOrthant η)
        (tangLipschitzConst (S := S) src dst η (fun _ ↦ 1)) 0
        (fun z ↦ lpEnergy θ z + betheApproxEntropy src dst z)
        (fun z ↦ θ + tangRhoApproxEntropyGrad (S := S) src dst η (fun _ ↦ 1) z)
        (VariationalAnalysis.charIndicator (localPolytopePos src dst η)) ∧
      IsGFWAssumptions (lpPositiveOrthant η)
        (tangLipschitzConst (S := S) src dst η (fun _ ↦ 1)) 0
        (fun z ↦ lpEnergy θ z - betheApproxEntropy src dst z)
        (fun z ↦ θ - tangRhoApproxEntropyGrad (S := S) src dst η (fun _ ↦ 1) z)
        (VariationalAnalysis.charIndicator (localPolytopePos src dst η)) ∧
      ∀ x ∈ localPolytope (S := S) src dst,
        TauCeti.compositeObj (fun z ↦ lpEnergy θ z + betheApproxEntropy src dst z)
            (VariationalAnalysis.charIndicator (localPolytope src dst)) x =
          lpEnergy θ x + betheApproxEntropy src dst x ∧
        TauCeti.compositeObj (fun z ↦ lpEnergy θ z - betheApproxEntropy src dst z)
            (VariationalAnalysis.charIndicator (localPolytope src dst)) x =
          lpEnergy θ x - betheApproxEntropy src dst x := by
  have heq : betheApproxEntropy (V := V) (ℰ := ℰ) (S := S) src dst =
      trwApproxEntropy src dst (fun _ ↦ 1) :=
    funext fun z ↦ (trwApproxEntropy_one_eq_betheApproxEntropy src dst z).symm
  rw [heq]
  obtain ⟨h1, h2⟩ := trw_interior_isGFWAssumptions src dst hη (fun _ ↦ 1) θ hne
  refine ⟨h1, h2, fun x hx ↦ ?_⟩
  simp [TauCeti.compositeObj_def, VariationalAnalysis.charIndicator_of_mem hx, sub_eq_add_neg]

omit [DecidableEq S] in
/-- Linear-programming tree-reweighted-entropy Frank-Wolfe instantiation: for `0 < η` and nonempty
interior polytope `localPolytopePos src dst η`, both `lpEnergy θ ± trwApproxEntropy src dst ρ`
satisfy `IsGFWAssumptions` on `lpPositiveOrthant η` with indicator regularizer on
`localPolytopePos src dst η`, and `compositeObj` evaluates to
`lpEnergy θ x ± trwApproxEntropy src dst ρ x` on `localPolytope src dst`. -/
theorem specialCase_row10_lpTRW {ℰ : Type*} [Fintype ℰ] (src dst : ℰ → V) {η : ℝ} (hη : 0 < η)
    (ρ : ℰ → ℝ) (θ : LPRelaxSpace V ℰ S)
    (hne : (localPolytopePos (S := S) src dst η).Nonempty) :
    IsGFWAssumptions (lpPositiveOrthant η) (tangLipschitzConst (S := S) src dst η ρ) 0
        (fun z ↦ lpEnergy θ z + trwApproxEntropy src dst ρ z)
        (fun z ↦ θ + tangRhoApproxEntropyGrad (S := S) src dst η ρ z)
        (VariationalAnalysis.charIndicator (localPolytopePos src dst η)) ∧
      IsGFWAssumptions (lpPositiveOrthant η) (tangLipschitzConst (S := S) src dst η ρ) 0
        (fun z ↦ lpEnergy θ z - trwApproxEntropy src dst ρ z)
        (fun z ↦ θ - tangRhoApproxEntropyGrad (S := S) src dst η ρ z)
        (VariationalAnalysis.charIndicator (localPolytopePos src dst η)) ∧
      ∀ x ∈ localPolytope (S := S) src dst,
        TauCeti.compositeObj (fun z ↦ lpEnergy θ z + trwApproxEntropy src dst ρ z)
            (VariationalAnalysis.charIndicator (localPolytope src dst)) x =
          lpEnergy θ x + trwApproxEntropy src dst ρ x ∧
        TauCeti.compositeObj (fun z ↦ lpEnergy θ z - trwApproxEntropy src dst ρ z)
            (VariationalAnalysis.charIndicator (localPolytope src dst)) x =
          lpEnergy θ x - trwApproxEntropy src dst ρ x := by
  obtain ⟨h1, h2⟩ := trw_interior_isGFWAssumptions src dst hη ρ θ hne
  refine ⟨h1, h2, fun x hx ↦ ?_⟩
  simp [TauCeti.compositeObj_def, VariationalAnalysis.charIndicator_of_mem hx, sub_eq_add_neg]

omit [DecidableEq S] in
/-- Linear-programming smoothed `ρ`-reweighted-entropy Frank-Wolfe instantiation: for `0 < η`,
both `lpEnergy θ ± tangRhoApproxEntropy src dst η ρ` satisfy global `IsGFWAssumptions` on
`Set.univ` with indicator regularizer on `localPolytope src dst`, and `compositeObj` evaluates to
`lpEnergy θ x ± tangRhoApproxEntropy src dst η ρ x` on `localPolytope src dst`. -/
theorem specialCase_row11_lpTang {ℰ : Type*} [Fintype ℰ] [Nonempty (V → S)] (src dst : ℰ → V)
    {η : ℝ} (hη : 0 < η) (ρ : ℰ → ℝ) (θ : LPRelaxSpace V ℰ S) :
    IsGFWAssumptions (Set.univ : Set (LPRelaxSpace V ℰ S))
        (tangLipschitzConst (S := S) src dst η ρ) 0
        (fun z ↦ lpEnergy θ z + tangRhoApproxEntropy src dst η ρ z)
        (fun z ↦ θ + tangRhoApproxEntropyGrad (S := S) src dst η ρ z)
        (VariationalAnalysis.charIndicator (localPolytope src dst)) ∧
      IsGFWAssumptions (Set.univ : Set (LPRelaxSpace V ℰ S))
        (tangLipschitzConst (S := S) src dst η ρ) 0
        (fun z ↦ lpEnergy θ z - tangRhoApproxEntropy src dst η ρ z)
        (fun z ↦ θ - tangRhoApproxEntropyGrad (S := S) src dst η ρ z)
        (VariationalAnalysis.charIndicator (localPolytope src dst)) ∧
      ∀ x ∈ localPolytope (S := S) src dst,
        TauCeti.compositeObj (fun z ↦ lpEnergy θ z + tangRhoApproxEntropy src dst η ρ z)
            (VariationalAnalysis.charIndicator (localPolytope src dst)) x =
          lpEnergy θ x + tangRhoApproxEntropy src dst η ρ x ∧
        TauCeti.compositeObj (fun z ↦ lpEnergy θ z - tangRhoApproxEntropy src dst η ρ z)
            (VariationalAnalysis.charIndicator (localPolytope src dst)) x =
          lpEnergy θ x - tangRhoApproxEntropy src dst η ρ x := by
  refine ⟨tang_add_assumptions src dst hη ρ θ, tang_sub_assumptions src dst hη ρ θ, fun x hx ↦ ?_⟩
  simp [TauCeti.compositeObj_def, VariationalAnalysis.charIndicator_of_mem hx, sub_eq_add_neg]

/-- Euclidean-regularized Frank-Wolfe instantiation: for symmetric `P` and `0 ≤ lam`,
`continuousEnergy P u` with quadratic regularizer `l2RegPotential lam` on `crfSimplex V S`
satisfies `IsGFWAssumptions` with moduli `‖Matrix.toEuclideanCLM P‖` and `lam`, and evaluates
`compositeObj` to `continuousEnergy P u x + (lam / 2) * ‖x‖ ^ 2` on `crfSimplex V S`. -/
theorem specialCase_row12_euclideanFW [Nonempty (V → S)] {P : Matrix (V × S) (V × S) ℝ}
    (hP : P.IsSymm) (u : EuclideanSpace ℝ (V × S)) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsGFWAssumptions (Set.univ : Set (EuclideanSpace ℝ (V × S)))
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖ lam (continuousEnergy P u) (energyGrad P u)
      (TauCeti.domainErealRegularizer (l2RegPotential (V := V) (S := S) lam) (crfSimplex V S)) ∧
      ∀ x ∈ crfSimplex V S,
        TauCeti.compositeObj (continuousEnergy P u)
          (TauCeti.domainErealRegularizer (l2RegPotential (V := V) (S := S) lam)
            (crfSimplex V S)) x =
          continuousEnergy P u x + (lam / 2) * ‖x‖ ^ 2 :=
  ⟨isGFWAssumptions_crf_l2 hP u hlam,
    fun x hx ↦ by rw [compositeObj_domainErealRegularizer_eq P u _ hx, l2RegPotential_apply]⟩

/-- Entropic Frank-Wolfe instantiation: for symmetric `P` and `0 ≤ lam`, `continuousEnergy P u`
with negative-entropy regularizer `entropyRegPotential lam` on `crfSimplex V S` satisfies
`IsGFWAssumptions` with moduli `‖Matrix.toEuclideanCLM P‖` and `lam`, and evaluates `compositeObj`
to `continuousEnergy P u x + lam * ∑ p, x p * Real.log (x p)` on `crfSimplex V S`. -/
theorem specialCase_row13_entropicFW [Nonempty (V → S)] {P : Matrix (V × S) (V × S) ℝ}
    (hP : P.IsSymm) (u : EuclideanSpace ℝ (V × S)) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsGFWAssumptions (Set.univ : Set (EuclideanSpace ℝ (V × S)))
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖ lam (continuousEnergy P u) (energyGrad P u)
      (TauCeti.domainErealRegularizer (entropyRegPotential (V := V) (S := S) lam)
        (crfSimplex V S)) ∧
      ∀ x ∈ crfSimplex V S,
        TauCeti.compositeObj (continuousEnergy P u)
          (TauCeti.domainErealRegularizer (entropyRegPotential (V := V) (S := S) lam)
            (crfSimplex V S)) x =
          continuousEnergy P u x + lam * ∑ p : V × S, x p * Real.log (x p) :=
  ⟨isGFWAssumptions_crf_entropy hP u hlam,
    fun x hx ↦ by rw [compositeObj_domainErealRegularizer_eq P u _ hx, entropyRegPotential_apply]⟩

/-- `ℓ₁`-regularized Frank-Wolfe instantiation: for symmetric `P` and arbitrary `lam : ℝ`,
`continuousEnergy P u` with regularizer `x ↦ lam * EuclideanSpace.l1Norm x` on `crfSimplex V S`
satisfies `IsGFWAssumptions` with moduli `‖Matrix.toEuclideanCLM P‖` and `0`, and on
`crfSimplex V S` satisfies `EuclideanSpace.l1Norm x = Fintype.card V`. -/
theorem specialCase_row14_lassoFW [Nonempty (V → S)] {P : Matrix (V × S) (V × S) ℝ}
    (hP : P.IsSymm) (u : EuclideanSpace ℝ (V × S)) (lam : ℝ) :
    let r : EuclideanSpace ℝ (V × S) → ℝ := fun x ↦ lam * EuclideanSpace.l1Norm x
    IsGFWAssumptions (Set.univ : Set (EuclideanSpace ℝ (V × S)))
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P‖ 0 (continuousEnergy P u) (energyGrad P u)
      (TauCeti.domainErealRegularizer r (crfSimplex V S)) ∧
      ∀ x ∈ crfSimplex V S,
        TauCeti.compositeObj (continuousEnergy P u)
          (TauCeti.domainErealRegularizer r (crfSimplex V S)) x =
          continuousEnergy P u x + lam * EuclideanSpace.l1Norm x ∧
          EuclideanSpace.l1Norm x = (Fintype.card V : ℝ) := by
  intro r
  have hl1_cont : Continuous r := by
    dsimp only [r]
    simp_rw [EuclideanSpace.l1Norm_def]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
      continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : V × S ↦ ℝ) p))
  have hl1_conv : ConvexOn ℝ (crfSimplex V S) r := by
    refine ⟨convex_crfSimplex, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hl1_eq : ∀ z ∈ crfSimplex V S, EuclideanSpace.l1Norm z = (Fintype.card V : ℝ) := by
      intro z hz
      rw [EuclideanSpace.l1Norm_def, Fintype.sum_prod_type]
      have hslice : ∀ i : V, ∑ s : S, |z (i, s)| = 1 := fun i ↦
        (Finset.sum_congr rfl fun s _ ↦ abs_of_nonneg ((hz i).1 s)).trans (hz i).2
      simp [hslice]
    have hxy : a • x + b • y ∈ crfSimplex V S := convex_crfSimplex hx hy ha hb hab
    simp only [r, hl1_eq x hx, hl1_eq y hy, hl1_eq (a • x + b • y) hxy, smul_eq_mul]
    rw [← add_mul, hab, one_mul]
  have hg := isStrongConvexRegAssumption_domainErealRegularizer le_rfl crfSimplex_nonempty
    isCompact_crfSimplex convex_crfSimplex (Set.subset_univ _) hl1_cont.continuousOn
    (strongConvexOn_zero.2 hl1_conv)
  refine ⟨⟨isSemiConcaveAssumption_continuousEnergy hP u, hg⟩, fun x hx ↦ ?_⟩
  refine ⟨compositeObj_domainErealRegularizer_eq P u r hx, ?_⟩
  rw [EuclideanSpace.l1Norm_def, Fintype.sum_prod_type]
  have hslice : ∀ i : V, ∑ s : S, |x (i, s)| = 1 := fun i ↦
    (Finset.sum_congr rfl fun s _ ↦ abs_of_nonneg ((hx i).1 s)).trans (hx i).2
  simp [hslice]

end SummarySpecialCases

end Papers.arxiv_2110_14759

end
