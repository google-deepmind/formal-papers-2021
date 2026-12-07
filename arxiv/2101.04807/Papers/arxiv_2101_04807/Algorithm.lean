/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Yuan, Hui Zhang, Hongxia Wang,
   "Sparse Sampling Kaczmarz-Motzkin Method with Linear Convergence", arXiv:2101.04807 (v2),
   https://arxiv.org/abs/2101.04807, DOI: https://doi.org/10.1002/mma.7990. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.FirstOrder.StripeProjection.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.ProbabilityMassFunction.FinitelySupported
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2101_04807.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous

/-!
# Sparse Sampling Kaczmarz-Motzkin Method and Hyperplane Bregman Projections

Formalization of Section 3 and the inexact Bregman step `\eqref{backbone}` of Ziyang Yuan,
Hui Zhang, and Hongxia Wang, *Sparse Sampling Kaczmarz-Motzkin Method with Linear Convergence*
(`arXiv:2101.04807v2`, `docsiamart.tex`).

## Main declarations

- **Matrix vectors & hyperplane distance** (reusing `InnerProductSpace.hyperplane`):
  - `Papers.arxiv_2101_04807.rowVec`, `Papers.arxiv_2101_04807.colVec`,
    `Papers.arxiv_2101_04807.div_norm_sq_le_norm_sub_sq_of_mem_hyperplane`.
- **Augmented Basis Pursuit & soft-thresholding conjugate**:
  - `Papers.arxiv_2101_04807.bpObjective`, `Papers.arxiv_2101_04807.bpObjective_def`,
    `Papers.arxiv_2101_04807.bpObjective_nonneg`,
    `Papers.arxiv_2101_04807.continuous_bpObjective`,
    `Papers.arxiv_2101_04807.strongConvexOn_bpObjective`,
    `Papers.arxiv_2101_04807.mem_hilbertSubdiff_bpObjective_iff`,
    `Papers.arxiv_2101_04807.abs_sub_le_of_mem_hilbertSubdiff_bpObjective`,
    `Papers.arxiv_2101_04807.fenchelConj_bpObjective`,
    `Papers.arxiv_2101_04807.gradient_fenchelConj_bpObjective`,
    `Papers.arxiv_2101_04807.IsBpSolution`,
    `Papers.arxiv_2101_04807.existsUnique_isBpSolution`,
    `Papers.arxiv_2101_04807.isBpSolution_ne_zero`.
- **Hyperplane Bregman projection Lemma `` & inexact descent `\eqref{backbone}`**:
  - `Papers.arxiv_2101_04807.exists_isMinOn_exactStepsize`,
    `Papers.arxiv_2101_04807.hyperplane_bregmanProj_of_isMinOn_exactStepsize`,
    `Papers.arxiv_2101_04807.hyperplane_bregmanProj_of_isMinOn_exactStepsize_finiteDimensional`,
    `Papers.arxiv_2101_04807.exactStepsize`,
    `Papers.arxiv_2101_04807.exactStepsize_spec`,
    `Papers.arxiv_2101_04807.bregmanDist_inexactStep_le`,
    `Papers.arxiv_2101_04807.bregmanDist_inexactStep_le_finiteDimensional`,
    `Papers.arxiv_2101_04807.bregmanDist_inexactStep_bpObjective_le`.
- **SSKM sampling rule & Markov chain**:
  - `Papers.arxiv_2101_04807.greedyRowIndex`,
    `Papers.arxiv_2101_04807.sskmSubsetProb`,
    `Papers.arxiv_2101_04807.sskmSubsetProb_eq_one_div_choose`,
    `Papers.arxiv_2101_04807.isProbDist_sskmSubsetProb`,
    `Papers.arxiv_2101_04807.sskmSamplingDist`,
    `Papers.arxiv_2101_04807.support_sskmSamplingDist_subset`,
    `Papers.arxiv_2101_04807.isProbMeasure_sskmSamplingDist`,
    `Papers.arxiv_2101_04807.SskmStepKind`,
    `Papers.arxiv_2101_04807.sskmRowStep`,
    `Papers.arxiv_2101_04807.bregmanDist_sskmRowStep_le`,
    `Papers.arxiv_2101_04807.sskmTransitionDist`,
    `Papers.arxiv_2101_04807.isProbMeasure_sskmTransitionDist`,
    `Papers.arxiv_2101_04807.sskmStateDist`,
    `Papers.arxiv_2101_04807.isProbMeasure_sskmStateDist`,
    `Papers.arxiv_2101_04807.sskmStatePMF`,
    `Papers.arxiv_2101_04807.sskmStateDist_support_spec`,
    `Papers.arxiv_2101_04807.distExpect`,
    `Papers.arxiv_2101_04807.tsum_toReal_toPMF_mul_eq_distExpect`,
    `Papers.arxiv_2101_04807.sskm_algorithm_finTwo_witness`.

## Source correspondence

Anchored to `docsiamart.tex` (`arXiv:2101.04807v2`):
- Section 3 (lines 320–329): augmented Basis Pursuit `\eqref{basispursuit1}` (`bpObjective`,
  `IsBpSolution`, `existsUnique_isBpSolution`, `isBpSolution_ne_zero`).
- Algorithm `` (lines 346–391) & Section 3.1 (lines 394–401): sampling probability
  `\eqref{probability}` (`sskmSubsetProb`), normalized uniform reduction
  (`sskmSubsetProb_eq_one_div_choose`), exact/inexact updates (`sskmRowStep`), and stochastic
  trajectory (`sskmTransitionDist`, `sskmStateDist`, `sskmStatePMF`).
- Section 3.2, Lemma `` (lines 404–415): hyperplane Bregman projection formula on
  `InnerProductSpace.hyperplane` and decrease bound `\eqref{BIN}`.
- Section 4.2, `\eqref{backbone}` (lines 515–520): inexact Bregman step decrease proved directly
  under standard Lean axioms via conjugate smoothness
  (`TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq`).

## Formalization notes

Two literal formulations in Section 3 / Algorithm ``
(`docsiamart.tex`) require minor repairs:
1. Line 338 lists the subset distribution codomain as `[0, 1)` (missing `1` when `\beta_k = m`).
2. Line 377 writes `p_x(\tau_k) = 1 / m` instead of `1 / \binom{m}{\beta_k}`
   (`\eqref{probability}` under unit row normalization, `sskmSubsetProb_eq_one_div_choose`).

(Line 384 omits `/ \Vert a_{i_k} \Vert_2^2` in the inexact stepsize under the standing
unit-row-normalization hypothesis of line 355; `sskmRowStep` divides by `\Vert a_i \Vert_2^2`
for unnormalized generality and specializes to line 384 via `sskmRowStep_inexact_of_norm_eq_one`.)
-/

public section

namespace Papers.arxiv_2101_04807

open Filter Finset Matrix PaperLib Set Topology
open scoped BigOperators InnerProductSpace Matrix

/-! ### Row vectors, column vectors, and hyperplanes -/

section MatrixAndHyperplane

/-- The `i`-th row of `A : Matrix (Fin m) (Fin n) ℝ` viewed in `EuclideanSpace ℝ (Fin n)`. -/
@[expose]
def rowVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A i)

/-- Unfolding formula for `rowVec`. -/
lemma rowVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowVec A i = WithLp.toLp 2 (A i) := rfl

/-- Coordinate evaluation of `rowVec`. -/
@[simp, grind =]
lemma rowVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    rowVec A i j = A i j := rfl

/-- Inner product with `rowVec A i` equals the `i`-th coordinate of `A *ᵥ x.ofLp`. -/
theorem inner_rowVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪rowVec A i, x⟫_ℝ = (A *ᵥ x.ofLp) i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change ∑ j : Fin n, x.ofLp j * star (A i j) = ∑ j : Fin n, A i j * x.ofLp j
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_trivial, mul_comm]

/-- Relation between `rowVec A i` and `Matrix.toEuclideanLin A`. -/
theorem toEuclideanLin_apply_eq_inner_rowVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (Matrix.toEuclideanLin A x) i = ⟪rowVec A i, x⟫_ℝ := by
  rw [inner_rowVec, Matrix.toLpLin_apply]

/-- Sum of squared row residuals equals the squared Euclidean residual norm
`‖Matrix.toEuclideanLin A x - WithLp.toLp 2 b‖ ^ 2`. -/
theorem norm_toEuclideanLin_sub_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin A x - WithLp.toLp 2 b‖ ^ 2 =
      ∑ i : Fin m, (⟪rowVec A i, x⟫_ℝ - b i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [WithLp.ofLp_sub, Pi.sub_apply, toEuclideanLin_apply_eq_inner_rowVec]

/-- The `j`-th column of `A : Matrix (Fin m) (Fin n) ℝ` viewed in `EuclideanSpace ℝ (Fin m)`. -/
@[expose]
def colVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ A i j)

/-- Unfolding formula for `colVec`. -/
lemma colVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colVec A j = WithLp.toLp 2 (fun i ↦ A i j) := rfl

/-- Coordinate evaluation of `colVec`. -/
@[simp, grind =]
lemma colVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) (i : Fin m) :
    colVec A j i = A i j := rfl

/-- Inner product with `colVec A j` equals the `j`-th coordinate of `Matrix.toEuclideanLin Aᵀ y`. -/
theorem inner_colVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n)
    (y : EuclideanSpace ℝ (Fin m)) :
    ⟪colVec A j, y⟫_ℝ = (Matrix.toEuclideanLin Aᵀ y) j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
  change ∑ i : Fin m, y.ofLp i * star (A i j) = ∑ i : Fin m, Aᵀ j i * y.ofLp i
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_trivial, Matrix.transpose_apply, mul_comm]

/-- Membership of `∑ i, y i • rowVec A i` in the range of `Matrix.toEuclideanLin Aᵀ`. -/
theorem sum_smul_rowVec_eq_toEuclideanLin_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    Matrix.toEuclideanLin Aᵀ y = ∑ i : Fin m, y i • rowVec A i := by
  ext j
  rw [← inner_colVec, EuclideanSpace.inner_eq_star_dotProduct]
  change ∑ i : Fin m, y i * star (A i j) = (∑ i : Fin m, y i • rowVec A i) j
  have hrhs : (∑ i : Fin m, y i • rowVec A i) j = ∑ i : Fin m, y i * A i j := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ rfl
  rw [hrhs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_trivial]

/-- Orthogonal distance lower bound to any point of `InnerProductSpace.hyperplane a r`. -/
theorem div_norm_sq_le_norm_sub_sq_of_mem_hyperplane {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a x y : E} {r : ℝ}
    (ha : a ≠ 0) (hy : y ∈ InnerProductSpace.hyperplane a r) :
    (⟪a, x⟫_ℝ - r) ^ 2 / ‖a‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have ha_sq : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  rw [div_le_iff₀ ha_sq]
  have hinner : ⟪a, x⟫_ℝ - r = ⟪a, x - y⟫_ℝ := by
    rw [inner_sub_right, InnerProductSpace.mem_hyperplane_iff.mp hy]
  rw [hinner]
  have hcs := abs_real_inner_le_norm a (x - y)
  have hsq : |⟪a, x - y⟫_ℝ| ^ 2 ≤ (‖a‖ * ‖x - y‖) ^ 2 :=
    sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr hcs
  calc
    ⟪a, x - y⟫_ℝ ^ 2 = |⟪a, x - y⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖a‖ * ‖x - y‖) ^ 2 := hsq
    _ = ‖x - y‖ ^ 2 * ‖a‖ ^ 2 := by ring

end MatrixAndHyperplane

/-! ### Augmented Basis Pursuit and soft-thresholding conjugacy -/

section AugmentedBasisPursuit

/-- Augmented Basis Pursuit objective `f(x) = λ ‖x‖₁ + (1 / 2) ‖x‖₂²` on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose]
noncomputable def bpObjective {n : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lam * (∑ j : Fin n, |x j|) + (1 / 2) * ‖x‖ ^ 2

/-- Unfolding formula for `bpObjective`. -/
lemma bpObjective_def {n : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    bpObjective lam x = lam * (∑ j : Fin n, |x j|) + (1 / 2) * ‖x‖ ^ 2 := rfl

/-- Evaluation of `bpObjective` at `0`. -/
@[simp, grind =]
lemma bpObjective_zero {n : ℕ} (lam : ℝ) : bpObjective lam (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [bpObjective_def]

/-- Nonnegativity of `bpObjective` whenever `0 ≤ lam`. -/
theorem bpObjective_nonneg {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ bpObjective lam x := by
  rw [bpObjective_def]
  have hsum : 0 ≤ ∑ j : Fin n, |x j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  positivity

/-- Continuity of `bpObjective lam`. -/
@[continuity, fun_prop]
theorem continuous_bpObjective {n : ℕ} (lam : ℝ) :
    Continuous (bpObjective (n := n) lam) := by
  have hfun : bpObjective (n := n) lam =
      fun x ↦ lam * (∑ j : Fin n, |x j|) + (1 / 2) * ‖x‖ ^ 2 := funext (bpObjective_def lam)
  rw [hfun]
  have hcoord : ∀ j : Fin n, Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ |x j|) := fun j ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).abs
  fun_prop

/-- For `0 ≤ lam`, `bpObjective lam` is `1`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_bpObjective {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    StrongConvexOn Set.univ 1 (bpObjective (n := n) lam) := by
  rw [strongConvexOn_iff_convex]
  have hdiff : (fun z : EuclideanSpace ℝ (Fin n) ↦ bpObjective lam z - 1 / 2 * ‖z‖ ^ 2) =
      fun z ↦ lam * (∑ j : Fin n, |z j|) := by
    ext z
    rw [bpObjective_def]
    ring
  rw [hdiff]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have htri : |a * x j + b * y j| ≤ a * |x j| + b * |y j| := by
    calc |a * x j + b * y j| ≤ |a * x j| + |b * y j| := abs_add_le _ _
      _ = a * |x j| + b * |y j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  nlinarith [mul_le_mul_of_nonneg_left htri hlam]

/-- Exact subdifferential characterization of `bpObjective lam` for `0 ≤ lam`:
`xStar ∈ Optimization.hilbertSubdiff (bpObjective lam) x` iff
`x = EuclideanSpace.softThreshold lam xStar`. -/
theorem mem_hilbertSubdiff_bpObjective_iff {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (x xStar : EuclideanSpace ℝ (Fin n)) :
    xStar ∈ Optimization.hilbertSubdiff (bpObjective lam) x ↔
      x = EuclideanSpace.softThreshold lam xStar := by
  rw [Optimization.mem_hilbertSubdiff_iff,
    ← EuclideanSpace.proximal_le_forall_iff_eq_softThreshold hlam]
  refine forall_congr' fun y ↦ ?_
  have hx : ‖xStar - x‖ ^ 2 = ‖xStar‖ ^ 2 - 2 * ⟪xStar, x⟫_ℝ + ‖x‖ ^ 2 :=
    norm_sub_sq_real xStar x
  have hy : ‖xStar - y‖ ^ 2 = ‖xStar‖ ^ 2 - 2 * ⟪xStar, y⟫_ℝ + ‖y‖ ^ 2 :=
    norm_sub_sq_real xStar y
  have hin : ⟪xStar, y - x⟫_ℝ = ⟪xStar, y⟫_ℝ - ⟪xStar, x⟫_ℝ := inner_sub_right _ _ _
  change bpObjective lam x + ⟪xStar, y - x⟫_ℝ ≤ bpObjective lam y ↔
    1 / 2 * ‖xStar - x‖ ^ 2 + lam * ∑ j : Fin n, |x j| ≤
      1 / 2 * ‖xStar - y‖ ^ 2 + lam * ∑ j : Fin n, |y j|
  rw [bpObjective_def, bpObjective_def, hx, hy, hin]
  constructor <;> intro h <;> linarith

/-- Subgradient coordinate bound: if `xStar ∈ Optimization.hilbertSubdiff (bpObjective lam) x`
and `0 ≤ lam`, then `|x j - xStar j| ≤ lam` for every coordinate `j`. -/
theorem abs_sub_le_of_mem_hilbertSubdiff_bpObjective {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {x xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ Optimization.hilbertSubdiff (bpObjective lam) x) (j : Fin n) :
    |x j - xStar j| ≤ lam := by
  have hx_eq := (mem_hilbertSubdiff_bpObjective_iff hlam x xStar).mp hx
  rw [hx_eq, EuclideanSpace.softThreshold_apply]
  exact Real.abs_softThreshold_sub_self_le hlam (xStar j)

private lemma real_softThreshold_conjugate_term {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    Real.softThreshold lam t * t - lam * |Real.softThreshold lam t| -
        (1 / 2) * (Real.softThreshold lam t) ^ 2 =
      (1 / 2) * (Real.softThreshold lam t) ^ 2 := by
  rcases le_or_gt |t| lam with hdead | hact
  · rw [Real.softThreshold_of_abs_le hdead]
    norm_num
  · rcases lt_abs.mp hact with hpos | hneg
    · have hs : Real.softThreshold lam t = t - lam := Real.softThreshold_of_ge hlam hpos.le
      have hs_nn : 0 ≤ t - lam := sub_nonneg.mpr hpos.le
      rw [hs, abs_of_nonneg hs_nn]
      ring
    · have hle : t ≤ -lam := by linarith
      have hs : Real.softThreshold lam t = t + lam := Real.softThreshold_of_le_neg hlam hle
      have hs_np : t + lam ≤ 0 := by linarith
      rw [hs, abs_of_nonpos hs_np]
      ring

/-- Closed-form Fenchel conjugate of `bpObjective lam`: for `0 ≤ lam`,
`fenchelConj (bpObjective lam) y = (1 / 2) * ‖EuclideanSpace.softThreshold lam y‖ ^ 2`. -/
theorem fenchelConj_bpObjective {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (y : EuclideanSpace ℝ (Fin n)) :
    fenchelConj (bpObjective lam) y = (1 / 2) * ‖EuclideanSpace.softThreshold lam y‖ ^ 2 := by
  let s : EuclideanSpace ℝ (Fin n) := EuclideanSpace.softThreshold lam y
  have hs_sub : y ∈ Optimization.hilbertSubdiff (bpObjective lam) s :=
    (mem_hilbertSubdiff_bpObjective_iff hlam s y).mpr rfl
  rw [fenchelConj_eq_sub_of_mem_hilbertSubdiff hs_sub, bpObjective_def,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.real_norm_sq_eq]
  have hinner : y.ofLp ⬝ᵥ star s.ofLp = ∑ j : Fin n, s j * y j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_trivial, mul_comm]
  rw [hinner, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sub_sub]
  simpa only [s, EuclideanSpace.softThreshold_apply] using
    real_softThreshold_conjugate_term hlam (y j)

/-- Exact conjugate gradient identity: for `0 ≤ lam`,
`gradient (fenchelConj (bpObjective lam)) y = EuclideanSpace.softThreshold lam y`. -/
theorem gradient_fenchelConj_bpObjective {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (y : EuclideanSpace ℝ (Fin n)) :
    gradient (fenchelConj (bpObjective lam)) y = EuclideanSpace.softThreshold lam y := by
  have hsub : y ∈ Optimization.hilbertSubdiff (bpObjective lam)
      (EuclideanSpace.softThreshold lam y) :=
    (mem_hilbertSubdiff_bpObjective_iff hlam _ y).mpr rfl
  exact ((mem_hilbertSubdiff_iff_eq_gradient_fenchelConj_finiteDimensional one_pos
    (strongConvexOn_bpObjective hlam) _ y).mp hsub).symm

/-- Predicate defining a solution to the augmented Basis Pursuit problem `\eqref{basispursuit1}`:
`A *ᵥ x.ofLp = b` and `x` minimizes `bpObjective lam` over `{z | A *ᵥ z.ofLp = b}`. -/
@[expose]
def IsBpSolution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  A *ᵥ x.ofLp = b ∧ ∀ z : EuclideanSpace ℝ (Fin n), A *ᵥ z.ofLp = b →
    bpObjective lam x ≤ bpObjective lam z

/-- Definitional characterization of `IsBpSolution`. -/
lemma isBpSolution_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    IsBpSolution A b lam x ↔
      A *ᵥ x.ofLp = b ∧ ∀ z : EuclideanSpace ℝ (Fin n), A *ᵥ z.ofLp = b →
        bpObjective lam x ≤ bpObjective lam z := Iff.rfl

/-- Every feasible affine fiber `{z | A *ᵥ z.ofLp = b}` admits a unique augmented Basis Pursuit
solution for `0 ≤ lam`. -/
theorem existsUnique_isBpSolution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {b : Fin m → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) (hfeas : ∃ z : EuclideanSpace ℝ (Fin n), A *ᵥ z.ofLp = b) :
    ∃! x : EuclideanSpace ℝ (Fin n), IsBpSolution A b lam x := by
  let C : Set (EuclideanSpace ℝ (Fin n)) := {z | A *ᵥ z.ofLp = b}
  have hC_ne : C.Nonempty := hfeas
  have hC_eq : C = (Matrix.toEuclideanLin A) ⁻¹' {WithLp.toLp 2 b} := by
    ext z
    simp only [C, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor <;> intro h
    · ext i; exact congrFun h i
    · ext i; exact congrArg (fun u : EuclideanSpace ℝ (Fin m) ↦ u i) h
  have hC_closed : IsClosed C := by
    rw [hC_eq]
    exact isClosed_singleton.preimage (Matrix.toEuclideanLin A).continuous_of_finiteDimensional
  have hC_conv : Convex ℝ C := by
    intro u hu v hv a b0 ha hb hab
    simp only [C, Set.mem_ofPred_eq] at hu hv ⊢
    change A *ᵥ (a • u.ofLp + b0 • v.ofLp) = b
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hu, hv, ← add_smul, hab,
      one_smul]
  have h0_sub : (0 : EuclideanSpace ℝ (Fin n)) ∈
      Optimization.hilbertSubdiff (bpObjective lam) 0 := by
    rw [Optimization.mem_hilbertSubdiff_iff]
    intro y
    rw [bpObjective_zero, inner_zero_left, add_zero]
    exact bpObjective_nonneg hlam y
  have hdist (z : EuclideanSpace ℝ (Fin n)) :
      bregmanDist (bpObjective lam) 0 0 z = bpObjective lam z := by
    rw [bregmanDist_zero_subgrad, bpObjective_zero, sub_zero]
  obtain ⟨x, hx, huniq⟩ := existsUnique_isMinOn_bregmanDist_finiteDimensional one_pos
    (strongConvexOn_bpObjective hlam) hC_ne hC_closed hC_conv h0_sub
  refine ⟨x, ⟨hx.1, fun z hz ↦ ?_⟩, fun y hy ↦ huniq y ⟨hy.1, fun z hz ↦ ?_⟩⟩
  · have hmin : bregmanDist (bpObjective lam) 0 0 x ≤ bregmanDist (bpObjective lam) 0 0 z :=
      hx.2 hz
    rwa [hdist, hdist] at hmin
  · change bregmanDist (bpObjective lam) 0 0 y ≤ bregmanDist (bpObjective lam) 0 0 z
    rw [hdist, hdist]
    exact hy.2 z hz

/-- When `b ≠ 0`, any solution of `IsBpSolution A b lam x` is nonzero. -/
theorem isBpSolution_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hb : b ≠ 0) (hx : IsBpSolution A b lam x) :
    x ≠ 0 := by
  intro hx0
  apply hb
  have heq := hx.1
  rw [hx0, WithLp.ofLp_zero, Matrix.mulVec_zero] at heq
  exact heq.symm

end AugmentedBasisPursuit

/-! ### Hyperplane Bregman projection (``) and inexact descent (`\eqref{backbone}`) -/

section HyperplaneProjection

private lemma dual_stepsize_obj_ge_of_mem_hyperplane {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {a xStar z : E} {r : ℝ}
    (hfin : ∀ w : E, TauCeti.fenchelConjugate (innerₗ E) (fun u ↦ (f u : EReal)) w ≠ ⊤)
    (hz : z ∈ InnerProductSpace.hyperplane a r) (t : ℝ) :
    ⟪z, xStar⟫_ℝ - f z ≤ fenchelConj f (xStar - t • a) + t * r := by
  have hfy := inner_sub_le_fenchelConj (hfin (xStar - t • a)) z
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm a z,
    InnerProductSpace.mem_hyperplane_iff.mp hz] at hfy
  linarith

/-- Existence of an exact-step dual minimizer `tHat : ℝ` realizing the hyperplane Bregman
projection `bregmanProj f (InnerProductSpace.hyperplane a r) x xStar` for continuous
`α`-strongly convex `f` on a complete real inner product space (Lemma ``, existence
part). -/
theorem exists_isMinOn_exactStepsize {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {α : ℝ} (hα : 0 < α) {f : E → ℝ} (hf : StrongConvexOn Set.univ α f)
    (hcont : Continuous f) {a x xStar : E} (ha : a ≠ 0) (r : ℝ)
    (hx : xStar ∈ Optimization.hilbertSubdiff f x) :
    ∃ tHat : ℝ,
      IsMinOn (fun t : ℝ ↦ fenchelConj f (xStar - t • a) + t * r) Set.univ tHat ∧
        gradient (fenchelConj f) (xStar - tHat • a) =
          bregmanProj f (InnerProductSpace.hyperplane a r) x xStar ∧
        xStar - tHat • a ∈
          Optimization.hilbertSubdiff f
            (bregmanProj f (InnerProductSpace.hyperplane a r) x xStar) := by
  let H : Set E := InnerProductSpace.hyperplane a r
  let z : E := bregmanProj f H x xStar
  have hH_ne : H.Nonempty := InnerProductSpace.hyperplane_nonempty_of_ne_zero ha r
  have hH_closed : IsClosed H := InnerProductSpace.isClosed_hyperplane a r
  have hH_conv : Convex ℝ H := InnerProductSpace.convex_hyperplane a r
  have hzH : z ∈ H := bregmanProj_mem hα hf hcont hH_ne hH_closed hH_conv hx
  obtain ⟨zStar, hz_sub, hinner, -⟩ :=
    exists_admissible_subgrad_bregmanProj hα hf hcont hH_ne hH_closed hH_conv hx
  have hperp : ∀ w : E, ⟪a, w⟫_ℝ = 0 → ⟪zStar - xStar, w⟫_ℝ = 0 := by
    intro w hw
    have hplus : z + w ∈ H := by
      simp only [H, InnerProductSpace.mem_hyperplane_iff, inner_add_right,
        InnerProductSpace.mem_hyperplane_iff.mp hzH, hw, add_zero]
    have hminus : z - w ∈ H := by
      simp only [H, InnerProductSpace.mem_hyperplane_iff, inner_sub_right,
        InnerProductSpace.mem_hyperplane_iff.mp hzH, hw, sub_zero]
    have h1 := hinner (z + w) hplus
    have h2 := hinner (z - w) hminus
    rw [add_sub_cancel_left] at h1
    rw [sub_sub_cancel_left, inner_neg_right] at h2
    linarith
  let tHat : ℝ := -⟪zStar - xStar, a⟫_ℝ / ‖a‖ ^ 2
  have ha_sq : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  let diff : E := (zStar - xStar) + tHat • a
  have hdiff_ker : ⟪a, diff⟫_ℝ = 0 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
    simp only [tHat]
    field_simp [ha_sq]
    ring
  have hdiff_orth : ⟪zStar - xStar, diff⟫_ℝ = 0 := hperp diff hdiff_ker
  have hdiff_self : ⟪diff, diff⟫_ℝ = 0 := by
    rw [inner_add_left, real_inner_smul_left, hdiff_ker, hdiff_orth, mul_zero, add_zero]
  have hdiff0 : diff = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    rw [← real_inner_self_eq_norm_sq]; exact hdiff_self))
  have hzStar_eq : zStar = xStar - tHat • a := by
    have h0 : zStar - xStar = -(tHat • a) := eq_neg_of_add_eq_zero_left hdiff0
    rw [sub_eq_iff_eq_add.mp h0]
    abel
  have hfin := (fenchelConj_conjugate_smoothness hα hf hcont).1
  have hz_eq : gradient (fenchelConj f) (xStar - tHat • a) = z := by
    have hsub' : xStar - tHat • a ∈ Optimization.hilbertSubdiff f z := hzStar_eq ▸ hz_sub
    exact ((mem_hilbertSubdiff_iff_eq_gradient_fenchelConj hα hf hcont z _).mp hsub').symm
  refine ⟨tHat, fun t _ ↦ ?_, hz_eq, hzStar_eq ▸ hz_sub⟩
  change fenchelConj f (xStar - tHat • a) + tHat * r ≤ fenchelConj f (xStar - t • a) + t * r
  have hsub' : xStar - tHat • a ∈ Optimization.hilbertSubdiff f z := hzStar_eq ▸ hz_sub
  have hfy_eq := fenchelConj_eq_sub_of_mem_hilbertSubdiff hsub'
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm a z,
    InnerProductSpace.mem_hyperplane_iff.mp hzH] at hfy_eq
  have hval : fenchelConj f (xStar - tHat • a) + tHat * r = ⟪z, xStar⟫_ℝ - f z := by linarith
  rw [hval]
  exact dual_stepsize_obj_ge_of_mem_hyperplane hfin hzH t

/-- Characterization and Bregman decrease for **any** exact-stepsize minimizer (Lemma ``):
if `tHat` minimizes `t ↦ fenchelConj f (xStar - t • a) + t * r` on `Set.univ`, then
`zStar = xStar - tHat • a` and `z = gradient (fenchelConj f) zStar` recover the hyperplane
Bregman projection `bregmanProj f (InnerProductSpace.hyperplane a r) x xStar`,
`zStar ∈ hilbertSubdiff f z`, and `\eqref{BIN}` holds for every
`y ∈ InnerProductSpace.hyperplane a r`. -/
theorem hyperplane_bregmanProj_of_isMinOn_exactStepsize {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {α : ℝ} (hα : 0 < α) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ α f) (hcont : Continuous f) {a x xStar : E} (ha : a ≠ 0)
    (r : ℝ) (hx : xStar ∈ Optimization.hilbertSubdiff f x) {tHat : ℝ}
    (hmin : IsMinOn (fun t : ℝ ↦ fenchelConj f (xStar - t • a) + t * r) Set.univ tHat) :
    let zStar : E := xStar - tHat • a
    let z : E := gradient (fenchelConj f) zStar
    z = bregmanProj f (InnerProductSpace.hyperplane a r) x xStar ∧
      zStar ∈ Optimization.hilbertSubdiff f z ∧
      ∀ y ∈ InnerProductSpace.hyperplane a r,
        bregmanDist f zStar z y ≤
          bregmanDist f xStar x y - (α / 2) * ((⟪a, x⟫_ℝ - r) ^ 2 / ‖a‖ ^ 2) := by
  intro zStar z
  have hgrad := hasGradientAt_fenchelConj hα hf hcont zStar
  have hpath : HasDerivAt (fun t : ℝ ↦ xStar - t • a) (-a) tHat := by
    have h := (hasDerivAt_const tHat xStar).fun_sub ((hasDerivAt_id tHat).smul_const a)
    rwa [zero_sub, one_smul] at h
  have h1 : HasDerivAt (fun t : ℝ ↦ fenchelConj f (xStar - t • a)) (-⟪z, a⟫_ℝ) tHat := by
    have hcomp1 := (hasGradientAt_iff_hasFDerivAt.mp hgrad).comp_hasDerivAt tHat hpath
    rw [map_neg, InnerProductSpace.toDual_apply_apply] at hcomp1
    exact hcomp1
  have h2 : HasDerivAt (fun t : ℝ ↦ t * r) r tHat := hasDerivAt_mul_const r
  have hcomp : HasDerivAt (fun t : ℝ ↦ fenchelConj f (xStar - t • a) + t * r)
      (-⟪z, a⟫_ℝ + r) tHat :=
    h1.fun_add h2
  have hderiv0 : -⟪z, a⟫_ℝ + r = 0 := (hmin.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero hcomp
  have hzH : z ∈ InnerProductSpace.hyperplane a r := by
    rw [InnerProductSpace.mem_hyperplane_iff, real_inner_comm]
    linarith
  have hz_sub : zStar ∈ Optimization.hilbertSubdiff f z :=
    (mem_hilbertSubdiff_iff_eq_gradient_fenchelConj hα hf hcont z zStar).mpr rfl
  have hinner_nonneg :
      ∀ y ∈ InnerProductSpace.hyperplane a r, 0 ≤ ⟪zStar - xStar, y - z⟫_ℝ := by
    intro y hyH
    have hzH' : ⟪a, z⟫_ℝ = r := InnerProductSpace.mem_hyperplane_iff.mp hzH
    have hyH' : ⟪a, y⟫_ℝ = r := InnerProductSpace.mem_hyperplane_iff.mp hyH
    have hdiff : zStar - xStar = (-tHat) • a := by simp [zStar]
    rw [hdiff, real_inner_smul_left, inner_sub_right, hzH', hyH', sub_self, mul_zero]
  have hproj : z = bregmanProj f (InnerProductSpace.hyperplane a r) x xStar :=
    eq_bregmanProj_of_mem_hilbertSubdiff_of_forall_inner_nonneg hα hf hcont
      (InnerProductSpace.isClosed_hyperplane a r) (InnerProductSpace.convex_hyperplane a r)
      hx hzH hz_sub hinner_nonneg
  refine ⟨hproj, hz_sub, fun y hyH ↦ ?_⟩
  have h3pt := (bregmanDist_sub_le_iff_inner_nonneg f xStar zStar x z y).mpr (hinner_nonneg y hyH)
  have hsc := (bregmanDist_strongConvex_ineq hf hx hz_sub).1
  have hdist := div_norm_sq_le_norm_sub_sq_of_mem_hyperplane ha hzH (x := x)
  have halph : (α / 2) * ((⟪a, x⟫_ℝ - r) ^ 2 / ‖a‖ ^ 2) ≤ bregmanDist f xStar x z := by
    calc
      (α / 2) * ((⟪a, x⟫_ℝ - r) ^ 2 / ‖a‖ ^ 2) ≤ (α / 2) * ‖x - z‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hdist (half_pos hα).le
      _ ≤ bregmanDist f xStar x z := hsc
  linarith

/-- Finite-dimensional specialization of `hyperplane_bregmanProj_of_isMinOn_exactStepsize`
without an explicit continuity hypothesis on `f`. -/
theorem hyperplane_bregmanProj_of_isMinOn_exactStepsize_finiteDimensional {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 < α)
    {f : E → ℝ} (hf : StrongConvexOn Set.univ α f) {a x xStar : E} (ha : a ≠ 0) (r : ℝ)
    (hx : xStar ∈ Optimization.hilbertSubdiff f x) {tHat : ℝ}
    (hmin : IsMinOn (fun t : ℝ ↦ fenchelConj f (xStar - t • a) + t * r) Set.univ tHat) :
    let zStar : E := xStar - tHat • a
    let z : E := gradient (fenchelConj f) zStar
    z = bregmanProj f (InnerProductSpace.hyperplane a r) x xStar ∧
      zStar ∈ Optimization.hilbertSubdiff f z ∧
      ∀ y ∈ InnerProductSpace.hyperplane a r,
        bregmanDist f zStar z y ≤
          bregmanDist f xStar x y - (α / 2) * ((⟪a, x⟫_ℝ - r) ^ 2 / ‖a‖ ^ 2) :=
  hyperplane_bregmanProj_of_isMinOn_exactStepsize hα hf
    (continuousOn_univ.mp ((strongConvexOn_zero.mp (hf.mono hα.le)).continuousOn isOpen_univ))
    ha r hx hmin

/-- Canonical exact line-search stepsize `tHat` minimizing
`t ↦ fenchelConj f (xStar - t • a) + t * r` over `ℝ` when a minimizer exists, defaulting to
`0` otherwise. -/
@[expose]
noncomputable def exactStepsize {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (a : E) (r : ℝ) (xStar : E) : ℝ :=
  @dite ℝ (∃ tHat : ℝ, IsMinOn (fun t : ℝ ↦ fenchelConj f (xStar - t • a) + t * r) Set.univ tHat)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Unfolding formula for `exactStepsize`. -/
lemma exactStepsize_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (a : E) (r : ℝ) (xStar : E) :
    exactStepsize f a r xStar =
      @dite ℝ (∃ tHat : ℝ,
          IsMinOn (fun t : ℝ ↦ fenchelConj f (xStar - t • a) + t * r) Set.univ tHat)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- Optimality, projection identity, subgradient admissibility, and `\eqref{BIN}` decrease for the
canonical `exactStepsize`. -/
theorem exactStepsize_spec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {α : ℝ} (hα : 0 < α) {f : E → ℝ} (hf : StrongConvexOn Set.univ α f)
    (hcont : Continuous f) {a x xStar : E} (ha : a ≠ 0) (r : ℝ)
    (hx : xStar ∈ Optimization.hilbertSubdiff f x) :
    let tHat : ℝ := exactStepsize f a r xStar
    let zStar : E := xStar - tHat • a
    let z : E := gradient (fenchelConj f) zStar
    IsMinOn (fun t : ℝ ↦ fenchelConj f (xStar - t • a) + t * r) Set.univ tHat ∧
      z = bregmanProj f (InnerProductSpace.hyperplane a r) x xStar ∧
      zStar ∈ Optimization.hilbertSubdiff f z ∧
      ∀ y ∈ InnerProductSpace.hyperplane a r,
        bregmanDist f zStar z y ≤
          bregmanDist f xStar x y - (α / 2) * ((⟪a, x⟫_ℝ - r) ^ 2 / ‖a‖ ^ 2) := by
  have hex : ∃ tHat : ℝ,
      IsMinOn (fun t : ℝ ↦ fenchelConj f (xStar - t • a) + t * r) Set.univ tHat := by
    obtain ⟨tHat, hmin, -⟩ := exists_isMinOn_exactStepsize hα hf hcont ha r hx
    exact ⟨tHat, hmin⟩
  have hmin : IsMinOn (fun t : ℝ ↦ fenchelConj f (xStar - t • a) + t * r) Set.univ
      (exactStepsize f a r xStar) := by
    rw [exactStepsize_def, dite_eq_left hex]
    exact hex.choose_spec
  exact ⟨hmin, hyperplane_bregmanProj_of_isMinOn_exactStepsize hα hf hcont ha r hx hmin⟩

/-- Standard Lean axioms inexact Bregman hyperplane descent (`\eqref{backbone}`): for continuous
  `α`-strongly
convex `f` (`0 < α`) on a complete real inner product space, `a ≠ 0`, and
`xStar ∈ Optimization.hilbertSubdiff f x`, taking `t = α * (⟪a, x⟫_ℝ - r) / ‖a‖ ^ 2`,
`zStar = xStar - t • a`, and `z = gradient (fenchelConj f) zStar` guarantees
`zStar ∈ Optimization.hilbertSubdiff f z` and
`D_f^{z*}(z, y) ≤ D_f^{x*}(x, y) - (α / 2) * (⟪a, x⟫_ℝ - r)^2 / ‖a‖^2` for all `y ∈ H(a, r)`.
-/
theorem bregmanDist_inexactStep_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {α : ℝ} (hα : 0 < α) {f : E → ℝ} (hf : StrongConvexOn Set.univ α f)
    (hcont : Continuous f) {a x xStar : E} (ha : a ≠ 0) (r : ℝ)
    (hx : xStar ∈ Optimization.hilbertSubdiff f x) :
    let t : ℝ := α * (⟪a, x⟫_ℝ - r) / ‖a‖ ^ 2
    let zStar : E := xStar - t • a
    let z : E := gradient (fenchelConj f) zStar
    zStar ∈ Optimization.hilbertSubdiff f z ∧
      ∀ y ∈ InnerProductSpace.hyperplane a r,
        bregmanDist f zStar z y ≤
          bregmanDist f xStar x y - (α / 2) * ((⟪a, x⟫_ℝ - r) ^ 2 / ‖a‖ ^ 2) := by
  intro t zStar z
  have hz_sub : zStar ∈ Optimization.hilbertSubdiff f z :=
    (mem_hilbertSubdiff_iff_eq_gradient_fenchelConj hα hf hcont z zStar).mpr rfl
  refine ⟨hz_sub, fun y hyH ↦ ?_⟩
  have hLip := hasLipschitzGrad_fenchelConj hα hf hcont
  have hx_grad : gradient (fenchelConj f) xStar = x :=
    ((mem_hilbertSubdiff_iff_eq_gradient_fenchelConj hα hf hcont x xStar).mp hx).symm
  have hdesc := hLip.apply_le_add_inner_add_div_norm_sq xStar zStar
  rw [hx_grad] at hdesc
  have hz_fy := add_fenchelConj_eq_inner_of_mem_hilbertSubdiff hz_sub
  have hx_fy := add_fenchelConj_eq_inner_of_mem_hilbertSubdiff hx
  have hdiff_d : bregmanDist f zStar z y - bregmanDist f xStar x y =
      (fenchelConj f zStar - fenchelConj f xStar) - ⟪zStar - xStar, y⟫_ℝ := by
    rw [bregmanDist_apply, bregmanDist_apply]
    have h1 : ⟪zStar, y - z⟫_ℝ = ⟪zStar, y⟫_ℝ - ⟪zStar, z⟫_ℝ := inner_sub_right zStar y z
    have h2 : ⟪xStar, y - x⟫_ℝ = ⟪xStar, y⟫_ℝ - ⟪xStar, x⟫_ℝ := inner_sub_right xStar y x
    have h3 : ⟪zStar - xStar, y⟫_ℝ = ⟪zStar, y⟫_ℝ - ⟪xStar, y⟫_ℝ := inner_sub_left zStar xStar y
    linarith [h1, h2, h3, real_inner_comm z zStar, real_inner_comm x xStar]
  have hzStar_diff : zStar - xStar = (-t) • a := by simp [zStar]
  have hnorm_diff : ‖zStar - xStar‖ ^ 2 = t ^ 2 * ‖a‖ ^ 2 := by
    rw [hzStar_diff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  have ha_sq : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hy_eq : ⟪a, y⟫_ℝ = r := InnerProductSpace.mem_hyperplane_iff.mp hyH
  have hlin : ⟪x, zStar - xStar⟫_ℝ - ⟪zStar - xStar, y⟫_ℝ = -t * (⟪a, x⟫_ℝ - r) := by
    rw [hzStar_diff, real_inner_smul_right, real_inner_smul_left, real_inner_comm x a, hy_eq]
    ring
  have hquad : α⁻¹ / 2 * (t ^ 2 * ‖a‖ ^ 2) + (-t * (⟪a, x⟫_ℝ - r)) =
      -((α / 2) * ((⟪a, x⟫_ℝ - r) ^ 2 / ‖a‖ ^ 2)) := by
    simp only [t]
    field_simp [hα.ne', ha_sq]
    ring
  rw [hnorm_diff] at hdesc
  linarith

/-- Finite-dimensional specialization of `bregmanDist_inexactStep_le` without an explicit
continuity assumption on `f`. -/
theorem bregmanDist_inexactStep_le_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 < α) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ α f) {a x xStar : E} (ha : a ≠ 0) (r : ℝ)
    (hx : xStar ∈ Optimization.hilbertSubdiff f x) :
    let t : ℝ := α * (⟪a, x⟫_ℝ - r) / ‖a‖ ^ 2
    let zStar : E := xStar - t • a
    let z : E := gradient (fenchelConj f) zStar
    zStar ∈ Optimization.hilbertSubdiff f z ∧
      ∀ y ∈ InnerProductSpace.hyperplane a r,
        bregmanDist f zStar z y ≤
          bregmanDist f xStar x y - (α / 2) * ((⟪a, x⟫_ℝ - r) ^ 2 / ‖a‖ ^ 2) :=
  bregmanDist_inexactStep_le hα hf
    (continuousOn_univ.mp ((strongConvexOn_zero.mp (hf.mono hα.le)).continuousOn isOpen_univ))
    ha r hx

/-- Specialization of the inexact step `\eqref{backbone}` to `bpObjective lam` (`0 ≤ lam`, `α = 1`)
expressed directly using `EuclideanSpace.softThreshold`. -/
theorem bregmanDist_inexactStep_bpObjective_le {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {a x xStar : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) (r : ℝ)
    (hx : xStar ∈ Optimization.hilbertSubdiff (bpObjective lam) x) :
    let t : ℝ := (⟪a, x⟫_ℝ - r) / ‖a‖ ^ 2
    let zStar : EuclideanSpace ℝ (Fin n) := xStar - t • a
    let z : EuclideanSpace ℝ (Fin n) := EuclideanSpace.softThreshold lam zStar
    zStar ∈ Optimization.hilbertSubdiff (bpObjective lam) z ∧
      ∀ y ∈ InnerProductSpace.hyperplane a r,
        bregmanDist (bpObjective lam) zStar z y ≤
          bregmanDist (bpObjective lam) xStar x y - (1 / 2) * ((⟪a, x⟫_ℝ - r) ^ 2 / ‖a‖ ^ 2) := by
  have h := bregmanDist_inexactStep_le_finiteDimensional one_pos (strongConvexOn_bpObjective hlam)
    ha r hx
  simpa only [one_mul, gradient_fenchelConj_bpObjective hlam] using h

end HyperplaneProjection

/-! ### Greedy sampling rule, SSKM steps, and Markov chain distributions -/

section SamplingAndMarkov

/-- Greedy most-violated row index `argmax_{i ∈ τ} (⟪rowVec A i, x⟫_ℝ - b i)^2` in a nonempty
row subset `τ`. -/
@[expose]
noncomputable def greedyRowIndex {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (τ : Finset (Fin m)) (hτ : τ.Nonempty) : Fin m :=
  (Finset.exists_max_image τ (fun i ↦ (⟪rowVec A i, x⟫_ℝ - b i) ^ 2) hτ).choose

/-- On any nonempty subset `τ`, `greedyRowIndex A b x τ hτ ∈ τ`. -/
theorem greedyRowIndex_mem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {τ : Finset (Fin m)} (hτ : τ.Nonempty) :
    greedyRowIndex A b x τ hτ ∈ τ :=
  (Finset.exists_max_image τ (fun i ↦ (⟪rowVec A i, x⟫_ℝ - b i) ^ 2) hτ).choose_spec.1

/-- Maximality of `greedyRowIndex A b x τ hτ` on any nonempty row subset `τ`. -/
theorem sq_sub_le_greedyRowIndex {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {τ : Finset (Fin m)} (hτ : τ.Nonempty) (j : Fin m)
    (hj : j ∈ τ) :
    (⟪rowVec A j, x⟫_ℝ - b j) ^ 2 ≤
      (⟪rowVec A (greedyRowIndex A b x τ hτ), x⟫_ℝ -
        b (greedyRowIndex A b x τ hτ)) ^ 2 :=
  (Finset.exists_max_image τ (fun i ↦ (⟪rowVec A i, x⟫_ℝ - b i) ^ 2) hτ).choose_spec.2 j hj

/-- SSKM subset sampling probability `\eqref{probability}` (`lines 396–398`):
`p_x(τ) = ‖a_{t(τ, x)}‖² / ∑_{π ∈ powersetCard β univ} ‖a_{t(π, x)}‖²` for `1 ≤ β` and
`τ ∈ powersetCard β univ`, and `0` otherwise. -/
@[expose]
noncomputable def sskmSubsetProb {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (β : ℕ) (x : EuclideanSpace ℝ (Fin n)) (τ : Finset (Fin m)) : ℝ :=
  if h : 1 ≤ β ∧ τ ∈ Finset.powersetCard β (Finset.univ : Finset (Fin m)) then
    ‖rowVec A (greedyRowIndex A b x τ
        (Finset.card_pos.mp (h.1.trans_eq (Finset.mem_powersetCard.mp h.2).2.symm)))‖ ^ 2 /
      ∑ π ∈ (Finset.powersetCard β (Finset.univ : Finset (Fin m))).attach,
        ‖rowVec A (greedyRowIndex A b x π.1
          (Finset.card_pos.mp (h.1.trans_eq (Finset.mem_powersetCard.mp π.2).2.symm)))‖ ^ 2
  else 0

/-- Unfolding formula for `sskmSubsetProb`. -/
lemma sskmSubsetProb_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (β : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (τ : Finset (Fin m)) :
    sskmSubsetProb A b β x τ =
      if h : 1 ≤ β ∧ τ ∈ Finset.powersetCard β (Finset.univ : Finset (Fin m)) then
        ‖rowVec A (greedyRowIndex A b x τ
            (Finset.card_pos.mp (h.1.trans_eq (Finset.mem_powersetCard.mp h.2).2.symm)))‖ ^ 2 /
          ∑ π ∈ (Finset.powersetCard β (Finset.univ : Finset (Fin m))).attach,
            ‖rowVec A (greedyRowIndex A b x π.1
              (Finset.card_pos.mp (h.1.trans_eq (Finset.mem_powersetCard.mp π.2).2.symm)))‖ ^ 2
      else 0 := rfl

/-- Evaluation of `sskmSubsetProb` on a `β`-subset `τ ∈ powersetCard β univ` with `1 ≤ β`. -/
@[simp, grind =]
lemma sskmSubsetProb_of_mem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {β : ℕ}
    (hβ : 1 ≤ β) (x : EuclideanSpace ℝ (Fin n)) {τ : Finset (Fin m)}
    (hτ : τ ∈ Finset.powersetCard β (Finset.univ : Finset (Fin m))) :
    sskmSubsetProb A b β x τ =
      ‖rowVec A (greedyRowIndex A b x τ
          (Finset.card_pos.mp (hβ.trans_eq (Finset.mem_powersetCard.mp hτ).2.symm)))‖ ^ 2 /
        ∑ π ∈ (Finset.powersetCard β (Finset.univ : Finset (Fin m))).attach,
          ‖rowVec A (greedyRowIndex A b x π.1
            (Finset.card_pos.mp (hβ.trans_eq (Finset.mem_powersetCard.mp π.2).2.symm)))‖ ^ 2 :=
  dite_eq_left ⟨hβ, hτ⟩

/-- `sskmSubsetProb` vanishes off `powersetCard β univ` (or when `β = 0`). -/
@[grind =]
lemma sskmSubsetProb_of_notMem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (β : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) {τ : Finset (Fin m)}
    (hτ : ¬ (1 ≤ β ∧ τ ∈ Finset.powersetCard β (Finset.univ : Finset (Fin m)))) :
    sskmSubsetProb A b β x τ = 0 :=
  dite_eq_right hτ

/-- Under row normalization `∀ i, ‖rowVec A i‖ = 1` with `1 ≤ β` and `τ ∈ powersetCard β univ`,
`sskmSubsetProb` is uniform over `powersetCard β univ` with weight `1 / Nat.choose m β`
(reproducing lines 399–401 and repairing the `1 / m` typo on line 377). -/
theorem sskmSubsetProb_eq_one_div_choose {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hnorm : ∀ i : Fin m, ‖rowVec A i‖ = 1) (b : Fin m → ℝ) {β : ℕ} (hβ1 : 1 ≤ β)
    (x : EuclideanSpace ℝ (Fin n)) {τ : Finset (Fin m)}
    (hτ : τ ∈ Finset.powersetCard β (Finset.univ : Finset (Fin m))) :
    sskmSubsetProb A b β x τ = 1 / (Nat.choose m β : ℝ) := by
  have hden : ∑ π ∈ (Finset.powersetCard β (Finset.univ : Finset (Fin m))).attach,
      ‖rowVec A (greedyRowIndex A b x π.1
        (Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp π.2).2.symm)))‖ ^ 2 =
      (Nat.choose m β : ℝ) := by
    have h1 : ∀ π ∈ (Finset.powersetCard β (Finset.univ : Finset (Fin m))).attach,
        ‖rowVec A (greedyRowIndex A b x π.1
          (Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp π.2).2.symm)))‖ ^ 2 = 1 :=
      fun π _ ↦ by rw [hnorm, one_pow]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_attach, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have htau1 : ‖rowVec A (greedyRowIndex A b x τ
      (Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp hτ).2.symm)))‖ ^ 2 = 1 := by
    rw [hnorm, one_pow]
  rw [sskmSubsetProb_of_mem A b hβ1 x hτ, htau1, hden]

private lemma sskmSubsetProb_sum_den_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hrow : ∀ i : Fin m, rowVec A i ≠ 0) (b : Fin m → ℝ) {β : ℕ} (hβ1 : 1 ≤ β) (hβm : β ≤ m)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 < ∑ π ∈ (Finset.powersetCard β (Finset.univ : Finset (Fin m))).attach,
      ‖rowVec A (greedyRowIndex A b x π.1
        (Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp π.2).2.symm)))‖ ^ 2 := by
  have hne : (Finset.powersetCard β (Finset.univ : Finset (Fin m))).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hβm)
  obtain ⟨π₀, hπ₀⟩ := hne
  have hpos₀ : 0 <
      ‖rowVec A (greedyRowIndex A b x π₀
        (Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp hπ₀).2.symm)))‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (hrow _))
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨⟨π₀, hπ₀⟩, Finset.mem_attach _ _, hpos₀⟩

/-- `sskmSubsetProb` defines a probability distribution `ProbabilityTheory.IsProbDist` on
`Finset.powersetCard β Finset.univ` whenever `1 ≤ β ≤ m` and all rows of `A` are nonzero. -/
theorem isProbDist_sskmSubsetProb {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hrow : ∀ i : Fin m, rowVec A i ≠ 0) (b : Fin m → ℝ) {β : ℕ} (hβ1 : 1 ≤ β) (hβm : β ≤ m)
    (x : EuclideanSpace ℝ (Fin n)) :
    ProbabilityTheory.IsProbDist
      (fun τ : {τ : Finset (Fin m) // τ ∈ Finset.powersetCard β (Finset.univ : Finset (Fin m))} ↦
        sskmSubsetProb A b β x τ.1) := by
  rw [ProbabilityTheory.isProbDist_iff]
  have hden_pos := sskmSubsetProb_sum_den_pos hrow b hβ1 hβm x
  refine ⟨fun τ ↦ ?_, ?_⟩
  · rw [sskmSubsetProb_of_mem A b hβ1 x τ.2]
    exact div_nonneg (sq_nonneg _) hden_pos.le
  · have hcongr :
        (∑ τ : Finset.powersetCard β (Finset.univ : Finset (Fin m)),
            sskmSubsetProb A b β x τ.1) =
          ∑ τ ∈ (Finset.powersetCard β (Finset.univ : Finset (Fin m))).attach,
            sskmSubsetProb A b β x τ.1 := by
      rw [Finset.sum_coe_sort (Finset.powersetCard β (Finset.univ : Finset (Fin m))),
        ← Finset.sum_attach (Finset.powersetCard β (Finset.univ : Finset (Fin m)))
          (sskmSubsetProb A b β x)]
    rw [hcongr]
    have hterms : ∀ τ ∈ (Finset.powersetCard β (Finset.univ : Finset (Fin m))).attach,
        sskmSubsetProb A b β x τ.1 =
          ‖rowVec A (greedyRowIndex A b x τ.1
              (Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp τ.2).2.symm)))‖ ^ 2 /
            ∑ π ∈ (Finset.powersetCard β (Finset.univ : Finset (Fin m))).attach,
              ‖rowVec A (greedyRowIndex A b x π.1
                (Finset.card_pos.mp (hβ1.trans_eq (Finset.mem_powersetCard.mp π.2).2.symm)))‖ ^ 2 :=
      fun τ _ ↦ sskmSubsetProb_of_mem A b hβ1 x τ.2
    rw [Finset.sum_congr rfl hterms, ← Finset.sum_div, div_self hden_pos.ne']

/-- Finitely supported subset sampling measure on `Finset (Fin m) →₀ ℝ`. -/
@[expose]
noncomputable def sskmSamplingDist {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (β : ℕ) (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin m) →₀ ℝ :=
  Finsupp.onFinset (Finset.powersetCard β (Finset.univ : Finset (Fin m)))
    (sskmSubsetProb A b β x) fun τ hne ↦ by
      by_contra hmem
      by_cases hβ : 1 ≤ β
      · exact hne (sskmSubsetProb_of_notMem A b β x fun h ↦ hmem h.2)
      · exact hne (sskmSubsetProb_of_notMem A b β x fun h ↦ hβ h.1)

/-- Pointwise evaluation of `sskmSamplingDist`. -/
@[simp, grind =]
lemma sskmSamplingDist_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (β : ℕ) (x : EuclideanSpace ℝ (Fin n)) (τ : Finset (Fin m)) :
    sskmSamplingDist A b β x τ = sskmSubsetProb A b β x τ := rfl

/-- Support of `sskmSamplingDist` is contained in `Finset.powersetCard β Finset.univ`. -/
theorem support_sskmSamplingDist_subset {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (β : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (sskmSamplingDist A b β x).support ⊆
      Finset.powersetCard β (Finset.univ : Finset (Fin m)) :=
  Finsupp.support_onFinset_subset

/-- `sskmSamplingDist` is a finitely supported probability measure whenever `1 ≤ β ≤ m` and all
rows of `A` are nonzero. -/
theorem isProbMeasure_sskmSamplingDist {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hrow : ∀ i : Fin m, rowVec A i ≠ 0) (b : Fin m → ℝ) {β : ℕ} (hβ1 : 1 ≤ β) (hβm : β ≤ m)
    (x : EuclideanSpace ℝ (Fin n)) :
    (sskmSamplingDist A b β x).IsProbMeasure := by
  have hp := isProbDist_sskmSubsetProb hrow b hβ1 hβm x
  refine ⟨fun τ ↦ ?_, ?_⟩
  · by_cases hτ : τ ∈ Finset.powersetCard β (Finset.univ : Finset (Fin m))
    · rw [sskmSamplingDist_apply]; exact hp.1 ⟨τ, hτ⟩
    · rw [sskmSamplingDist_apply, sskmSubsetProb_of_notMem A b β x fun h ↦ hτ h.2]
  · rw [Finsupp.mass_apply, Finsupp.sum]
    have hsub := support_sskmSamplingDist_subset A b β x
    rw [Finset.sum_subset hsub (fun τ _ hnot ↦ Finsupp.notMem_support_iff.mp hnot)]
    have hcoe : (∑ τ ∈ Finset.powersetCard β (Finset.univ : Finset (Fin m)),
        sskmSamplingDist A b β x τ) =
        ∑ τ : Finset.powersetCard β (Finset.univ : Finset (Fin m)),
          sskmSubsetProb A b β x τ.1 :=
      (Finset.sum_coe_sort (Finset.powersetCard β (Finset.univ : Finset (Fin m)))
        (sskmSubsetProb A b β x)).symm
    rw [hcoe]
    exact hp.2

/-- Selector between the exact Bregman projection step and the inexact normalized gradient step in
Algorithm ``. -/
inductive SskmStepKind
  | exact
  | inexact
  deriving DecidableEq, Repr

/-- Single row update `(x, x*) ↦ (xNext, xNext*)` along row `i : Fin m` of `A x = b` with
regularization parameter `lam` and step kind `kind ∈ {exact, inexact}`. -/
@[expose]
noncomputable def sskmRowStep (kind : SskmStepKind) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (lam : ℝ)
    (st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  let t := match kind with
    | .exact => exactStepsize (bpObjective lam) (rowVec A i) (b i) st.2
    | .inexact => (⟪rowVec A i, st.1⟫_ℝ - b i) / ‖rowVec A i‖ ^ 2
  let zStar := st.2 - t • rowVec A i
  (EuclideanSpace.softThreshold lam zStar, zStar)

/-- Unfolding formula for `sskmRowStep`. -/
lemma sskmRowStep_def (kind : SskmStepKind) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (lam : ℝ) (st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (i : Fin m) :
    sskmRowStep kind A b lam st i =
      let t := match kind with
        | .exact => exactStepsize (bpObjective lam) (rowVec A i) (b i) st.2
        | .inexact => (⟪rowVec A i, st.1⟫_ℝ - b i) / ‖rowVec A i‖ ^ 2
      let zStar := st.2 - t • rowVec A i
      (EuclideanSpace.softThreshold lam zStar, zStar) := rfl

/-- When row `i` is unit normalized (`‖rowVec A i‖ = 1`), the inexact stepsize simplifies to
`⟪rowVec A i, st.1⟫_ℝ - b i` as written in Algorithm `` line 384. -/
theorem sskmRowStep_inexact_of_norm_eq_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (b : Fin m → ℝ) (lam : ℝ) (st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    {i : Fin m} (hnorm : ‖rowVec A i‖ = 1) :
    sskmRowStep .inexact A b lam st i =
      (EuclideanSpace.softThreshold lam (st.2 - (⟪rowVec A i, st.1⟫_ℝ - b i) • rowVec A i),
        st.2 - (⟪rowVec A i, st.1⟫_ℝ - b i) • rowVec A i) := by
  simp [sskmRowStep_def, hnorm]

/-- Subgradient admissibility invariant: for `0 ≤ lam`, every `sskmRowStep` produces an admissible
subgradient pair `zStar ∈ hilbertSubdiff (bpObjective lam) z`. -/
theorem sskmRowStep_mem_hilbertSubdiff (kind : SskmStepKind) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (sskmRowStep kind A b lam st i).2 ∈
      Optimization.hilbertSubdiff (bpObjective lam) (sskmRowStep kind A b lam st i).1 := by
  rw [sskmRowStep_def]
  exact (mem_hilbertSubdiff_bpObjective_iff hlam _ _).mpr rfl

/-- Range invariance of `x*` under `Matrix.toEuclideanLin Aᵀ`: if `st.2` lies in `range (Aᵀ)`, so
does `(sskmRowStep ...).2`. -/
theorem sskmRowStep_mem_range_transpose (kind : SskmStepKind) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (lam : ℝ)
    {st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (i : Fin m)
    (hst : st.2 ∈ LinearMap.range (Matrix.toEuclideanLin Aᵀ)) :
    (sskmRowStep kind A b lam st i).2 ∈ LinearMap.range (Matrix.toEuclideanLin Aᵀ) := by
  classical
  obtain ⟨y, hy⟩ := hst
  let t : ℝ := match kind with
    | .exact => exactStepsize (bpObjective lam) (rowVec A i) (b i) st.2
    | .inexact => (⟪rowVec A i, st.1⟫_ℝ - b i) / ‖rowVec A i‖ ^ 2
  refine ⟨y - t • EuclideanSpace.single i 1, ?_⟩
  rw [sskmRowStep_def]
  change Matrix.toEuclideanLin Aᵀ (y - t • EuclideanSpace.single i 1) = st.2 - t • rowVec A i
  rw [map_sub, map_smul, hy, sum_smul_rowVec_eq_toEuclideanLin_transpose]
  congr 2
  have hsingle : ∀ k : Fin m, (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin m)) k =
      if k = i then 1 else 0 := fun k ↦ by
    simp [EuclideanSpace.single, PiLp.single_apply, eq_comm]
  rw [Finset.sum_congr rfl fun k _ ↦ by rw [hsingle k]]
  simp

/-- Pointwise single-step Bregman descent for `sskmRowStep` (covering both exact `\eqref{BIN}` and
inexact `\eqref{backbone}` updates): if `0 ≤ lam`, `rowVec A i ≠ 0`, `st.2 ∈ ∂f(st.1)`, and
`y ∈ InnerProductSpace.hyperplane (rowVec A i) (b i)`, then
`D_f^{z*}(z, y) ≤ D_f^{x*}(x, y) - (1 / 2) * ((⟪a_i, x⟫ - b_i)^2 / ‖a_i‖^2)`. -/
theorem bregmanDist_sskmRowStep_le (kind : SskmStepKind) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} {i : Fin m}
    (hi : rowVec A i ≠ 0) (hst : st.2 ∈ Optimization.hilbertSubdiff (bpObjective lam) st.1)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ InnerProductSpace.hyperplane (rowVec A i) (b i)) :
    let next := sskmRowStep kind A b lam st i
    bregmanDist (bpObjective lam) next.2 next.1 y ≤
      bregmanDist (bpObjective lam) st.2 st.1 y -
        (1 / 2) * ((⟪rowVec A i, st.1⟫_ℝ - b i) ^ 2 / ‖rowVec A i‖ ^ 2) := by
  intro next
  cases kind with
  | exact =>
    have hex := exactStepsize_spec one_pos (strongConvexOn_bpObjective hlam)
      (continuous_bpObjective lam) hi (b i) hst
    have hgrad : gradient (fenchelConj (bpObjective lam))
        (st.2 - exactStepsize (bpObjective lam) (rowVec A i) (b i) st.2 • rowVec A i) =
        EuclideanSpace.softThreshold lam
          (st.2 - exactStepsize (bpObjective lam) (rowVec A i) (b i) st.2 • rowVec A i) :=
      gradient_fenchelConj_bpObjective hlam _
    have hle := hex.2.2.2 y hy
    rw [hgrad] at hle
    simpa only [next, sskmRowStep_def] using hle
  | inexact =>
    have hin := bregmanDist_inexactStep_bpObjective_le hlam hi (b i) hst
    simpa only [next, sskmRowStep_def] using hin.2 y hy

/-- One-step Markov transition distribution on state pairs `(x, x*)`: samples `τ` from
`sskmSamplingDist A bSel β st.1` and applies `sskmRowStep kind A bUpd lam st` at the greedy row of
`τ`. Using separate `(bSel, bUpd)` allows both noiseless (`b, b`) and noisy (`bObs, bObs`)
trajectories to share the same kernel. -/
@[expose]
noncomputable def sskmTransitionDist (kind : SskmStepKind) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (bSel bUpd : Fin m → ℝ) (lam : ℝ) (β : ℕ)
    (st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →₀ ℝ :=
  (sskmSamplingDist A bSel β st.1).mapDomain
    (fun τ ↦ if hτ : τ.Nonempty then
      sskmRowStep kind A bUpd lam st (greedyRowIndex A bSel st.1 τ hτ) else st)

/-- Unfolding formula for `sskmTransitionDist`. -/
lemma sskmTransitionDist_def (kind : SskmStepKind) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (bSel bUpd : Fin m → ℝ) (lam : ℝ) (β : ℕ)
    (st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    sskmTransitionDist kind A bSel bUpd lam β st =
      (sskmSamplingDist A bSel β st.1).mapDomain
        (fun τ ↦ if hτ : τ.Nonempty then
          sskmRowStep kind A bUpd lam st (greedyRowIndex A bSel st.1 τ hτ) else st) := rfl

/-- Every `sskmTransitionDist` is a finitely supported probability measure when `1 ≤ β ≤ m` and all
rows of `A` are nonzero. -/
theorem isProbMeasure_sskmTransitionDist (kind : SskmStepKind) {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hrow : ∀ i : Fin m, rowVec A i ≠ 0) (bSel bUpd : Fin m → ℝ)
    (lam : ℝ) {β : ℕ} (hβ1 : 1 ≤ β) (hβm : β ≤ m)
    (st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (sskmTransitionDist kind A bSel bUpd lam β st).IsProbMeasure := by
  rw [sskmTransitionDist_def]
  exact (isProbMeasure_sskmSamplingDist hrow bSel hβ1 hβm st.1).mapDomain _

/-- Distribution of the `k`-th SSKM state `(x_k, x_k*)` initialized at `(0, 0)`. -/
@[expose]
noncomputable def sskmStateDist (kind : SskmStepKind) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (bSel bUpd : Fin m → ℝ) (lam : ℝ) (β : ℕ → ℕ) :
    ℕ → (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →₀ ℝ
  | 0 => Finsupp.single (0, 0) 1
  | k + 1 => Finsupp.linearCombination ℝ (sskmTransitionDist kind A bSel bUpd lam (β k))
      (sskmStateDist kind A bSel bUpd lam β k)

/-- Unfolding at step `0` for `sskmStateDist`. -/
@[simp, grind =]
lemma sskmStateDist_zero (kind : SskmStepKind) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (bSel bUpd : Fin m → ℝ) (lam : ℝ) (β : ℕ → ℕ) :
    sskmStateDist kind A bSel bUpd lam β 0 = Finsupp.single (0, 0) 1 := rfl

/-- Unfolding at step `k + 1` for `sskmStateDist`. -/
@[simp, grind =]
lemma sskmStateDist_succ (kind : SskmStepKind) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (bSel bUpd : Fin m → ℝ) (lam : ℝ) (β : ℕ → ℕ) (k : ℕ) :
    sskmStateDist kind A bSel bUpd lam β (k + 1) =
      Finsupp.linearCombination ℝ (sskmTransitionDist kind A bSel bUpd lam (β k))
        (sskmStateDist kind A bSel bUpd lam β k) := rfl

/-- At every iteration `k`, `sskmStateDist ... k` is a finitely supported probability measure. -/
theorem isProbMeasure_sskmStateDist (kind : SskmStepKind) {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hrow : ∀ i : Fin m, rowVec A i ≠ 0) (bSel bUpd : Fin m → ℝ)
    (lam : ℝ) {β : ℕ → ℕ} (hβ1 : ∀ k, 1 ≤ β k) (hβm : ∀ k, β k ≤ m) (k : ℕ) :
    (sskmStateDist kind A bSel bUpd lam β k).IsProbMeasure := by
  induction k with
  | zero =>
    rw [sskmStateDist_zero]
    exact Finsupp.isProbMeasure_single (0, 0)
  | succ k ih =>
    rw [sskmStateDist_succ]
    exact Finsupp.IsProbMeasure.linearCombination
      (fun st ↦ isProbMeasure_sskmTransitionDist kind hrow bSel bUpd lam (hβ1 k) (hβm k) st) ih

/-- Canonical Mathlib `PMF` associated to step `k` of the SSKM chain. -/
@[expose]
noncomputable def sskmStatePMF (kind : SskmStepKind) {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hrow : ∀ i : Fin m, rowVec A i ≠ 0) (bSel bUpd : Fin m → ℝ) (lam : ℝ) {β : ℕ → ℕ}
    (hβ1 : ∀ k, 1 ≤ β k) (hβm : ∀ k, β k ≤ m) (k : ℕ) :
    PMF (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  (isProbMeasure_sskmStateDist kind hrow bSel bUpd lam hβ1 hβm k).toPMF

/-- Support invariant along every SSKM trajectory: every point `(x, x*)` in
`(sskmStateDist ... k).support` satisfies `x* ∈ Optimization.hilbertSubdiff (bpObjective lam) x`
and `x* ∈ LinearMap.range (Aᵀ)`. -/
theorem sskmStateDist_support_spec (kind : SskmStepKind) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (bSel bUpd : Fin m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (β : ℕ → ℕ) (k : ℕ) {st : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hst : st ∈ (sskmStateDist kind A bSel bUpd lam β k).support) :
    st.2 ∈ Optimization.hilbertSubdiff (bpObjective lam) st.1 ∧
      st.2 ∈ LinearMap.range (Matrix.toEuclideanLin Aᵀ) := by
  classical
  induction k generalizing st with
  | zero =>
    rw [sskmStateDist_zero, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hst
    subst hst
    exact ⟨(mem_hilbertSubdiff_bpObjective_iff hlam 0 0).mpr
      (EuclideanSpace.softThreshold_zero_right_of_nonneg hlam).symm, 0, map_zero _⟩
  | succ k ih =>
    rw [sskmStateDist_succ, Finsupp.linearCombination_apply, Finsupp.mem_support_iff,
      Finsupp.sum_apply, Finsupp.sum] at hst
    obtain ⟨prev, hprev, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hst
    obtain ⟨_, hprev_range⟩ := ih hprev
    have hmem_map : sskmTransitionDist kind A bSel bUpd lam (β k) prev st ≠ 0 := by
      intro h0
      apply hnz
      simp [h0]
    rw [sskmTransitionDist_def, Finsupp.mapDomain_apply_sum_filter] at hmem_map
    obtain ⟨τ, hτ_filt, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmem_map
    obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hτ_filt
    split_ifs with hτ_ne
    · exact ⟨sskmRowStep_mem_hilbertSubdiff kind A bUpd hlam prev _,
        sskmRowStep_mem_range_transpose kind A bUpd lam _ hprev_range⟩
    · exact ih hprev

/-- Expectation functional `E_η[g] = ∑_{x ∈ supp η} η(x) g(x)` for a finitely supported measure
`η : α →₀ ℝ`. -/
@[expose]
noncomputable def distExpect {α : Type*} (η : α →₀ ℝ) (g : α → ℝ) : ℝ :=
  η.sum (fun x p ↦ p * g x)

/-- Unfolding formula for `distExpect`. -/
lemma distExpect_def {α : Type*} (η : α →₀ ℝ) (g : α → ℝ) :
    distExpect η g = η.sum (fun x p ↦ p * g x) := rfl

/-- Expectation of a point mass `Finsupp.single x 1`. -/
@[simp, grind =]
lemma distExpect_single {α : Type*} (x : α) (g : α → ℝ) :
    distExpect (Finsupp.single x (1 : ℝ)) g = g x := by
  simp [distExpect_def]

/-- Expectation of a constant function under a finitely supported probability measure. -/
lemma distExpect_const {α : Type*} {η : α →₀ ℝ} (hη : η.IsProbMeasure) (c : ℝ) :
    distExpect η (fun _ ↦ c) = c := by
  have hmass : ∑ x ∈ η.support, η x = 1 := by
    simpa [Finsupp.mass_apply, Finsupp.sum] using hη.mass_eq_one
  rw [distExpect_def, Finsupp.sum, ← Finset.sum_mul, hmass, one_mul]

/-- Additivity of `distExpect`. -/
theorem distExpect_add {α : Type*} (η : α →₀ ℝ) (g₁ g₂ : α → ℝ) :
    distExpect η (fun x ↦ g₁ x + g₂ x) = distExpect η g₁ + distExpect η g₂ := by
  rw [distExpect_def, distExpect_def, distExpect_def, Finsupp.sum, Finsupp.sum, Finsupp.sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Scalar multiplication law for `distExpect`. -/
theorem distExpect_const_mul {α : Type*} (η : α →₀ ℝ) (c : ℝ) (g : α → ℝ) :
    distExpect η (fun x ↦ c * g x) = c * distExpect η g := by
  rw [distExpect_def, distExpect_def, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Pushforward under `Finsupp.mapDomain`: `E_{mapDomain f η}[g] = E_η[g ∘ f]`. -/
theorem distExpect_mapDomain {α β : Type*} (η : α →₀ ℝ) (f : α → β) (g : β → ℝ) :
    distExpect (η.mapDomain f) g = distExpect η (g ∘ f) := by
  rw [distExpect_def, distExpect_def,
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  rfl

/-- Tower property for `Finsupp.linearCombination`:
`E_{linearCombination ℝ K η}[g] = E_η[x ↦ E_{K x}[g]]`. -/
theorem distExpect_linearCombination {α β : Type*} (K : α → β →₀ ℝ) (η : α →₀ ℝ) (g : β → ℝ) :
    distExpect (Finsupp.linearCombination ℝ K η) g = distExpect η (fun x ↦ distExpect (K x) g) := by
  rw [Finsupp.linearCombination_apply, distExpect_def, distExpect_def,
    Finsupp.sum_sum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only
  rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), distExpect_def, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [smul_eq_mul, mul_assoc]

/-- Monotonicity of `distExpect` on the support of a nonnegative finitely supported measure. -/
theorem distExpect_le_of_forall_on_support {α : Type*} {η : α →₀ ℝ} (hη : ∀ x, 0 ≤ η x)
    {g₁ g₂ : α → ℝ} (hle : ∀ x ∈ η.support, g₁ x ≤ g₂ x) :
    distExpect η g₁ ≤ distExpect η g₂ := by
  rw [distExpect_def, distExpect_def, Finsupp.sum, Finsupp.sum]
  exact Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hle x hx) (hη x)

/-- Monotonicity of `distExpect` for pointwise inequalities under a nonnegative measure. -/
theorem distExpect_le_of_forall {α : Type*} {η : α →₀ ℝ} (hη : ∀ x, 0 ≤ η x) {g₁ g₂ : α → ℝ}
    (hle : ∀ x, g₁ x ≤ g₂ x) : distExpect η g₁ ≤ distExpect η g₂ :=
  distExpect_le_of_forall_on_support hη fun x _ ↦ hle x

/-- Nonnegativity of `distExpect` when `η` and `g` are nonnegative on the support. -/
theorem distExpect_nonneg {α : Type*} {η : α →₀ ℝ} (hη : ∀ x, 0 ≤ η x) {g : α → ℝ}
    (hg : ∀ x ∈ η.support, 0 ≤ g x) : 0 ≤ distExpect η g := by
  rw [distExpect_def, Finsupp.sum]
  exact Finset.sum_nonneg fun x hx ↦ mul_nonneg (hη x) (hg x hx)

/-- Jensen / Cauchy–Schwarz inequality for finite-support probability measures:
`(E_η[g])² ≤ E_η[g²]`. -/
theorem sq_distExpect_le_distExpect_sq {α : Type*} {η : α →₀ ℝ} (hη : η.IsProbMeasure)
    (g : α → ℝ) :
    (distExpect η g) ^ 2 ≤ distExpect η (fun x ↦ g x ^ 2) := by
  rw [distExpect_def, distExpect_def, Finsupp.sum, Finsupp.sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq η.support
    (fun x ↦ Real.sqrt (η x)) (fun x ↦ Real.sqrt (η x) * g x)
  have h1 : ∑ x ∈ η.support, Real.sqrt (η x) ^ 2 = 1 := by
    have hcongr : ∑ x ∈ η.support, Real.sqrt (η x) ^ 2 = ∑ x ∈ η.support, η x :=
      Finset.sum_congr rfl fun x _ ↦ Real.sq_sqrt (hη.nonneg x)
    have hmass : ∑ x ∈ η.support, η x = 1 := by
      simpa [Finsupp.mass_apply, Finsupp.sum] using hη.mass_eq_one
    rw [hcongr, hmass]
  have h2 : ∑ x ∈ η.support, (Real.sqrt (η x) * g x) ^ 2 = ∑ x ∈ η.support, η x * g x ^ 2 :=
    Finset.sum_congr rfl fun x _ ↦ by rw [mul_pow, Real.sq_sqrt (hη.nonneg x)]
  have h0 : ∑ x ∈ η.support, Real.sqrt (η x) * (Real.sqrt (η x) * g x) =
      ∑ x ∈ η.support, η x * g x :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (hη.nonneg x)]
  rw [h0, h1, h2, one_mul] at hcs
  exact hcs

/-- Bridge from `distExpect` to Mathlib `tsum` expectation against `hη.toPMF`. -/
theorem tsum_toReal_toPMF_mul_eq_distExpect {α : Type*} {η : α →₀ ℝ} (hη : η.IsProbMeasure)
    (g : α → ℝ) :
    (∑' x : α, (hη.toPMF x).toReal * g x) = distExpect η g := by
  rw [tsum_eq_sum (s := η.support)]
  · rw [distExpect_def, Finsupp.sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hη.toReal_toPMF_apply]
  · intro x hx
    rw [hη.toReal_toPMF_apply, Finsupp.notMem_support_iff.mp hx, zero_mul]

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness verifying Algorithm `` invariants:
`IsBpSolution` uniqueness for `A = [[1, 0]]`, `b = ![2]`, `lam = 1`, `x̂ = (2, 0)`, together with
strict decrease under inexact `sskmRowStep` from `(0, 0)`. -/
theorem sskm_algorithm_finTwo_witness :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let b : Fin 1 → ℝ := fun _ ↦ 2
    let xHat : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
    IsBpSolution A b 1 xHat ∧
      xHat ≠ 0 ∧
      ((sskmRowStep .inexact A b 1 (0, 0) 0).1 = EuclideanSpace.single 0 1 ∧
        (sskmRowStep .inexact A b 1 (0, 0) 0).2 ∈
          Optimization.hilbertSubdiff (bpObjective 1) (sskmRowStep .inexact A b 1 (0, 0) 0).1 ∧
        bregmanDist (bpObjective 1) (sskmRowStep .inexact A b 1 (0, 0) 0).2
            (sskmRowStep .inexact A b 1 (0, 0) 0).1 xHat ≤
          bregmanDist (bpObjective 1) 0 0 xHat - 2) := by
  intro A b xHat
  have hrow0 : rowVec A 0 = EuclideanSpace.single 0 1 := by
    ext j
    fin_cases j <;> simp [A, rowVec_apply, EuclideanSpace.single]
  have hrow0_ne : rowVec A 0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
    simp [hrow0, EuclideanSpace.single] at h0
  have hnorm0 : ‖rowVec A 0‖ = 1 := by
    rw [hrow0]
    exact (PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℝ) 0 (1 : ℝ)).trans norm_one
  have hfeas : A *ᵥ xHat.ofLp = b := by
    ext i
    fin_cases i
    simp [A, b, xHat, Matrix.mulVec, dotProduct, EuclideanSpace.single]
  have hsol : IsBpSolution A b 1 xHat := by
    refine ⟨hfeas, fun z hz ↦ ?_⟩
    have hz0 : z 0 = 2 := by
      have hi := congrFun hz 0
      simpa [A, b, Matrix.mulVec, dotProduct] using hi
    have hxh_norm : ‖xHat‖ ^ 2 = 4 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [xHat, EuclideanSpace.single]
      norm_num
    have hz_norm : ‖z‖ ^ 2 = 4 + z 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hz0]
      ring
    rw [bpObjective_def, bpObjective_def, Fin.sum_univ_two, Fin.sum_univ_two,
      hxh_norm, hz_norm, hz0]
    simp only [xHat, EuclideanSpace.single]
    norm_num
    nlinarith [abs_nonneg (z 1), sq_nonneg (z 1)]
  have hxHat_ne : xHat ≠ 0 := isBpSolution_ne_zero (fun h ↦ by
    have := congrFun h 0; simp [b] at this) hsol
  have h0_sub : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Optimization.hilbertSubdiff (bpObjective 1) 0 :=
    (mem_hilbertSubdiff_bpObjective_iff zero_le_one 0 0).mpr
      (EuclideanSpace.softThreshold_zero_right_of_nonneg zero_le_one).symm
  have hstep_val : (sskmRowStep .inexact A b 1 (0, 0) 0).1 = EuclideanSpace.single 0 1 := by
    rw [sskmRowStep_inexact_of_norm_eq_one b 1 (0, 0) hnorm0]
    ext j
    fin_cases j
    · simp [hrow0, b, EuclideanSpace.single, Real.softThreshold_def]
      norm_num
    · simp [hrow0, b, EuclideanSpace.single, Real.softThreshold_def]
  have hy_mem : xHat ∈ InnerProductSpace.hyperplane (rowVec A 0) (b 0) := by
    rw [InnerProductSpace.mem_hyperplane_iff, inner_rowVec]
    exact congrFun hfeas 0
  have hdec := bregmanDist_sskmRowStep_le .inexact A b zero_le_one (st := (0, 0)) hrow0_ne h0_sub
    hy_mem
  have hterm : (1 / 2 : ℝ) * ((⟪rowVec A 0, (0 : EuclideanSpace ℝ (Fin 2))⟫_ℝ - b 0) ^ 2 /
      ‖rowVec A 0‖ ^ 2) = 2 := by
    rw [inner_zero_right, hnorm0]
    simp [b]
    norm_num
  rw [hterm] at hdec
  exact ⟨hsol, hxHat_ne, hstep_val,
    sskmRowStep_mem_hilbertSubdiff .inexact A b zero_le_one (0, 0) 0, hdec⟩

end SamplingAndMarkov

end Papers.arxiv_2101_04807
