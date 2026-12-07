module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir García-Morales, "A constructive
   theory of shape", arXiv:2106.13709, https://arxiv.org/abs/2106.13709, DOI:
   https://doi.org/10.1016/j.chaos.2021.111426. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Affine.Isometry
public import Papers.arxiv_2106_13709.BoxcarKernel
public import Papers.arxiv_2106_13709.LandmarkModels

import Mathlib.Analysis.Convex.Combination

/-!
# Nonlinear Shape and Scene Embeddings, Convex-Hull Confinement, and Transformations

This module develops under standard Lean axioms the constructive shape and scene embedding
operators associated with a finite ordered sequence of landmarks, together with their partition of
unity properties, convex-hull confinement theorems, linear/affine/isometric equivariance, metric
congruence, cyclic-permutation and order-reversal symmetries, and Procrustes alignment identities.

## Main declarations

* **Unsmoothed step contour**: `Papers.arxiv_2106_13709.stepShape`,
  `Papers.arxiv_2106_13709.stepShape_def`, `Papers.arxiv_2106_13709.stepShape_apply`,
  `Papers.arxiv_2106_13709.stepShape_add_of_abs_lt_half`,
  `Papers.arxiv_2106_13709.stepShape_natCast`, `Papers.arxiv_2106_13709.stepShape_euclid_apply`.
* **Open $\kappa$-family weights and shapes**: `Papers.arxiv_2106_13709.openWeight`,
  `Papers.arxiv_2106_13709.openWeight_eq_div_sum_bKappa`, `Papers.arxiv_2106_13709.openWeight_pos`,
  `Papers.arxiv_2106_13709.openWeight_nonneg`, `Papers.arxiv_2106_13709.sum_openWeight_eq_one`,
  `Papers.arxiv_2106_13709.openWeight_le_one`, `Papers.arxiv_2106_13709.openWeight_two_one`,
  `Papers.arxiv_2106_13709.openWeight_two_zero`, `Papers.arxiv_2106_13709.openShape`,
  `Papers.arxiv_2106_13709.openShape_eq_div_sum_bKappa`,
  `Papers.arxiv_2106_13709.openShape_eq_sum_div_bKappa`,
  `Papers.arxiv_2106_13709.openShape_zero_right`, `Papers.arxiv_2106_13709.openShape_const`,
  `Papers.arxiv_2106_13709.openShape_add`, `Papers.arxiv_2106_13709.openShape_sub`,
  `Papers.arxiv_2106_13709.openShape_smul`, `Papers.arxiv_2106_13709.openShape_euclid_apply`.
* **Closed $\kappa$-family weights and shapes**: `Papers.arxiv_2106_13709.closedWeight`,
  `Papers.arxiv_2106_13709.closedWeight_pos`, `Papers.arxiv_2106_13709.closedWeight_nonneg`,
  `Papers.arxiv_2106_13709.sum_closedWeight_eq_one`, `Papers.arxiv_2106_13709.closedWeight_le_one`,
  `Papers.arxiv_2106_13709.closedWeight_periodic`,
  `Papers.arxiv_2106_13709.closedWeight_add_zsmul`,
  `Papers.arxiv_2106_13709.closedWeight_add_natCast_mul`, `Papers.arxiv_2106_13709.closedShape`,
  `Papers.arxiv_2106_13709.closedShape_eq_div_sum_piKappa`,
  `Papers.arxiv_2106_13709.closedShape_zero_right`, `Papers.arxiv_2106_13709.closedShape_const`,
  `Papers.arxiv_2106_13709.closedShape_add`, `Papers.arxiv_2106_13709.closedShape_sub`,
  `Papers.arxiv_2106_13709.closedShape_smul`, `Papers.arxiv_2106_13709.closedShape_periodic`,
  `Papers.arxiv_2106_13709.closedShape_add_zsmul`,
  `Papers.arxiv_2106_13709.closedShape_add_natCast_mul`,
  `Papers.arxiv_2106_13709.closedShape_euclid_apply`.
* **Hierarchical $\eta$-families of scenes**: `Papers.arxiv_2106_13709.openScene`,
  `Papers.arxiv_2106_13709.openScene_eq_sum_div_bKappa`,
  `Papers.arxiv_2106_13709.openScene_eq_div_sum_bKappa`, `Papers.arxiv_2106_13709.closedScene`,
  `Papers.arxiv_2106_13709.closedScene_eq_div_sum_piKappa`,
  `Papers.arxiv_2106_13709.closedScene_periodic_right`,
  `Papers.arxiv_2106_13709.closedScenePrinted`, `Papers.arxiv_2106_13709.closedScenePrinted_diag`,
  `Papers.arxiv_2106_13709.closedScenePrinted_one_const_lt_one`.
* **Convex-hull confinement**: `Papers.arxiv_2106_13709.openShape_mem_of_convex`,
  `Papers.arxiv_2106_13709.closedShape_mem_of_convex`,
  `Papers.arxiv_2106_13709.openShape_mem_convexHull`,
  `Papers.arxiv_2106_13709.closedShape_mem_convexHull`,
  `Papers.arxiv_2106_13709.mapsTo_openShape_Icc_convexHull`,
  `Papers.arxiv_2106_13709.mapsTo_closedShape_Ici_convexHull`,
  `Papers.arxiv_2106_13709.openShape_mem_convexHull_euclidean`,
  `Papers.arxiv_2106_13709.closedShape_mem_convexHull_euclidean`,
  `Papers.arxiv_2106_13709.openScene_mem_of_convex`,
  `Papers.arxiv_2106_13709.closedScene_mem_of_convex`,
  `Papers.arxiv_2106_13709.openScene_mem_convexHull`,
  `Papers.arxiv_2106_13709.closedScene_mem_convexHull`.
* **Transformations, congruence, cyclic symmetries, and Procrustes alignment**:
  `Papers.arxiv_2106_13709.LinearMap.map_openShape`,
  `Papers.arxiv_2106_13709.LinearMap.map_closedShape`,
  `Papers.arxiv_2106_13709.AffineMap.map_openShape`,
  `Papers.arxiv_2106_13709.AffineMap.map_closedShape`,
  `Papers.arxiv_2106_13709.matrix_toEuclideanLin_openShape`,
  `Papers.arxiv_2106_13709.matrix_toEuclideanLin_closedShape`,
  `Papers.arxiv_2106_13709.LinearIsometry.map_openShape`,
  `Papers.arxiv_2106_13709.LinearIsometry.map_closedShape`,
  `Papers.arxiv_2106_13709.LinearIsometryEquiv.map_openShape`,
  `Papers.arxiv_2106_13709.LinearIsometryEquiv.map_closedShape`,
  `Papers.arxiv_2106_13709.AffineIsometry.map_openShape`,
  `Papers.arxiv_2106_13709.AffineIsometry.map_closedShape`,
  `Papers.arxiv_2106_13709.AffineIsometryEquiv.map_openShape`,
  `Papers.arxiv_2106_13709.AffineIsometryEquiv.map_closedShape`,
  `Papers.arxiv_2106_13709.dist_affineIsometry_openShape`,
  `Papers.arxiv_2106_13709.dist_affineIsometry_closedShape`,
  `Papers.arxiv_2106_13709.cyclicShiftLandmarks`,
  `Papers.arxiv_2106_13709.closedShape_cyclicShiftLandmarks`,
  `Papers.arxiv_2106_13709.range_closedShape_cyclicShiftLandmarks`,
  `Papers.arxiv_2106_13709.reverseLandmarks`, `Papers.arxiv_2106_13709.openShape_reverseLandmarks`,
  `Papers.arxiv_2106_13709.closedShape_reverseLandmarks`,
  `Papers.arxiv_2106_13709.range_closedShape_reverseLandmarks`,
  `Papers.arxiv_2106_13709.openShape_add_const`, `Papers.arxiv_2106_13709.closedShape_add_const`,
  `Papers.arxiv_2106_13709.openShape_sub_const`, `Papers.arxiv_2106_13709.closedShape_sub_const`,
  `Papers.arxiv_2106_13709.openShape_sub_landmarkCentroid`,
  `Papers.arxiv_2106_13709.closedShape_sub_landmarkCentroid`,
  `Papers.arxiv_2106_13709.procrustes_openShape_mem_unitBox`,
  `Papers.arxiv_2106_13709.procrustes_closedShape_mem_unitBox`.

## Source correspondence

Formalizes Sections II, III, and VI of Vladimir García-Morales, *A constructive theory of shape*
(`shapetheory.tex`, `arXiv:2106.13709v2`):

* Section II (lines 128–138, Eqs. (5)–(7)): step contour `stepShape`,
  `stepShape_add_of_abs_lt_half`, `stepShape_natCast`.
* Section II (lines 145–167, Eqs. (9), (13)) and Section III (line 238, Eq. (25)): open weights
  `openWeight` and shapes `openShape`, partition of unity, two-landmark closed forms, and
  coordinate representations `openShape_euclid_apply`.
* Section II (lines 168–188, Eqs. (15), (17)) and Section III (line 242, Eq. (26)): closed weights
  `closedWeight` and shapes `closedShape`, $N$-periodicity `closedShape_periodic`,
  `closedShape_add_zsmul`, and `closedShape_euclid_apply`.
* Section II (lines 205–221, Eqs. (20)–(21)): hierarchical $\eta$-families of scenes `openScene`,
  `closedScene`, and `closedScenePrinted`.
* Section III (Theorem III.1, lines 229–245): convex-hull confinement (`openShape_mem_convexHull`,
  `closedShape_mem_convexHull`, `openShape_mem_convexHull_euclidean`,
  `closedShape_mem_convexHull_euclidean`, `openScene_mem_convexHull`, `closedScene_mem_convexHull`).
* Section II (line 109), Section III (lines 249–250), Section V.B (lines 433–447), and Section VI
  (lines 705–707): linear, matrix, affine, and isometric equivariance, metric congruence, cyclic
  landmark shifts, landmark order reversal, and Procrustes centering and unit-box rescaling.

## Formalization notes

* **Section II, line 211 (`arXiv:2106.13709v2`, Eq. (21))**:
  In the type-II $\eta$-family scene display
  $\mathbf{S}_\eta(t, q) = \frac{\sum_{j=0}^{M-1} \mathbf{r}_{\kappa_j}(t, j)
  \Pi_\eta(q - j, 1/2; M)}{\sum_{j=0}^{M-1} \Pi_\eta(t - j, 1/2; M)}$, the printed denominator
  evaluates $\Pi_\eta$ at $t - j$ while the numerator evaluates $\Pi_\eta$ at $q - j$. Because this
  statement discrepancy replaces $q - j$ by $t - j$ in the normalizer, the weights fail to sum to
  $1$ off the diagonal $q = t$ (`closedScenePrinted_one_const_lt_one`). Both the $q$-normalized
  formulation `closedScene` and the literal printed expression `closedScenePrinted` (agreeing along
  $q = t$ via `closedScenePrinted_diag`) are formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2106_13709

/-! ### 1. Unsmoothed Step Contour -/

section StepShape

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Unsmoothed step contour $\left(\sum_{j=0}^{N-1} \mathcal{B}(t - j, 1/2)\right)^{-1}
\sum_{j=0}^{N-1} \mathcal{B}(t - j, 1/2)\,\mathbf{r}_j$ over $N$ landmarks in $E$. -/
noncomputable def stepShape (N : ℕ) (r : Fin N → E) (t : ℝ) : E :=
  (∑ j : Fin N, bFunction (t - j) (1 / 2))⁻¹ • ∑ j : Fin N, bFunction (t - j) (1 / 2) • r j

/-- Function-level definitional formula for `ConstructiveShape.stepShape`. -/
theorem stepShape_def (N : ℕ) (r : Fin N → E) : stepShape N r = fun t ↦
    (∑ j : Fin N, bFunction (t - j) (1 / 2))⁻¹ • ∑ j : Fin N, bFunction (t - j) (1 / 2) • r j := rfl

/-- Pointwise evaluation formula for `ConstructiveShape.stepShape`. -/
@[grind =]
theorem stepShape_apply (N : ℕ) (r : Fin N → E) (t : ℝ) : stepShape N r t =
    (∑ j : Fin N, bFunction (t - j) (1 / 2))⁻¹ • ∑ j : Fin N, bFunction (t - j) (1 / 2) • r j := rfl

/-- On $|\delta| < 1 / 2$ around node $n \in \mathrm{Fin}\,N$, `stepShape` evaluates to $r_n$. -/
theorem stepShape_add_of_abs_lt_half {N : ℕ} (r : Fin N → E) (n : Fin N) {δ : ℝ}
    (hδ : |δ| < 1 / 2) : stepShape N r ((n : ℝ) + δ) = r n := by
  rw [stepShape_apply]
  have hterm (j : Fin N) : bFunction ((n : ℝ) + δ - j) (1 / 2) = if j = n then 1 else 0 := by
    rw [bFunction_sub_nat_add_of_abs_lt_half hδ]
    have heq : ((n : ℕ) = (j : ℕ)) ↔ j = n := by rw [Fin.val_inj, eq_comm]
    simp only [heq]
  have hden : ∑ j : Fin N, bFunction ((n : ℝ) + δ - j) (1 / 2) = 1 := by simp_rw [hterm]; simp
  have hnum : ∑ j : Fin N, bFunction ((n : ℝ) + δ - j) (1 / 2) • r j = r n := by
    have hsmul (j : Fin N) :
        bFunction ((n : ℝ) + δ - j) (1 / 2) • r j = if j = n then r n else 0 := by
      rw [hterm]; split_ifs with hj <;> simp [hj]
    simp_rw [hsmul]; simp
  rw [hden, hnum, inv_one, one_smul]

/-- At each integer landmark node $t = n$, `ConstructiveShape.stepShape` reproduces $r_n$. -/
@[simp]
theorem stepShape_natCast {N : ℕ} (r : Fin N → E) (n : Fin N) : stepShape N r n = r n := by
  simpa only [add_zero] using stepShape_add_of_abs_lt_half r n (δ := 0) (by norm_num)

end StepShape

/-- Coordinate evaluation of `ConstructiveShape.stepShape` in $\mathbb{R}^D$. -/
@[simp, grind =]
theorem stepShape_euclid_apply {D : ℕ} (N : ℕ) (r : Fin N → EuclideanSpace ℝ (Fin D))
    (t : ℝ) (i : Fin D) : stepShape N r t i = stepShape N (fun j ↦ r j i) t := by
  simp only [stepShape_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]

/-! ### 2. Open $\kappa$-Family Weights and Shapes -/

section OpenWeights

/-- Normalized hyperbolic-tangent weight
$\lambda_j = \mathcal{B}_\kappa(t - j, 1/2) / \mathcal{B}_\kappa(t - (N - 1)/2, N/2)$
of the $j$-th landmark in an open $\kappa$-family of $N$-landmark shapes. -/
noncomputable def openWeight (N : ℕ) (κ t : ℝ) (j : Fin N) : ℝ :=
  bKappa κ (t - j) (1 / 2) / bKappa κ (t - ((N : ℝ) - 1) / 2) ((N : ℝ) / 2)

/-- Function-level definitional formula for `ConstructiveShape.openWeight`. -/
theorem openWeight_def (N : ℕ) : openWeight N = fun κ t (j : Fin N) ↦
    bKappa κ (t - j) (1 / 2) / bKappa κ (t - ((N : ℝ) - 1) / 2) ((N : ℝ) / 2) := rfl

/-- Pointwise evaluation formula for `ConstructiveShape.openWeight`. -/
@[grind =]
theorem openWeight_apply (N : ℕ) (κ t : ℝ) (j : Fin N) : openWeight N κ t j =
    bKappa κ (t - j) (1 / 2) / bKappa κ (t - ((N : ℝ) - 1) / 2) ((N : ℝ) / 2) := rfl

/-- Quotient representation of `openWeight` over the finite sum of $\mathcal{B}_\kappa$-kernels. -/
theorem openWeight_eq_div_sum_bKappa (N : ℕ) (κ t : ℝ) (j : Fin N) :
    openWeight N κ t j = bKappa κ (t - j) (1 / 2) / ∑ i : Fin N, bKappa κ (t - i) (1 / 2) := by
  rw [openWeight_apply, sum_bKappa_sub_half]

/-- Every open-shape landmark weight is strictly positive when $N \neq 0$ and $\kappa > 0$. -/
theorem openWeight_pos {N : ℕ} [NeZero N] {κ : ℝ} (hκ : 0 < κ) (t : ℝ) (j : Fin N) :
    0 < openWeight N κ t j := by
  rw [openWeight_eq_div_sum_bKappa]
  exact div_pos (bKappa_pos hκ (by norm_num) (t - j)) (sum_bKappa_sub_half_pos hκ t)

/-- Every open-shape landmark weight is nonnegative when $N \neq 0$ and $\kappa > 0$. -/
theorem openWeight_nonneg {N : ℕ} [NeZero N] {κ : ℝ} (hκ : 0 < κ) (t : ℝ) (j : Fin N) :
    0 ≤ openWeight N κ t j := (openWeight_pos hκ t j).le

/-- Partition of unity for `ConstructiveShape.openWeight` when $N \neq 0$ and $\kappa > 0$. -/
theorem sum_openWeight_eq_one (N : ℕ) [NeZero N] {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    ∑ j : Fin N, openWeight N κ t j = 1 := by
  simp_rw [openWeight_eq_div_sum_bKappa, ← Finset.sum_div]
  exact div_self (sum_bKappa_sub_half_pos hκ t).ne'

/-- Every open-shape landmark weight is at most $1$ when $N \neq 0$ and $\kappa > 0$. -/
theorem openWeight_le_one {N : ℕ} [NeZero N] {κ : ℝ} (hκ : 0 < κ) (t : ℝ) (j : Fin N) :
    openWeight N κ t j ≤ 1 := by
  rw [← sum_openWeight_eq_one N hκ t]
  exact Finset.single_le_sum (fun i _ ↦ openWeight_nonneg hκ t i) (Finset.mem_univ j)

/-- Closed-form weight $j = 1$ in a two-landmark open $\kappa$-family for $\kappa > 0$. -/
theorem openWeight_two_one {κ t : ℝ} (hκ : 0 < κ) :
    openWeight 2 κ t 1 = (1 + Real.tanh (1 / κ) * Real.tanh ((t - 1 / 2) / κ)) / 2 := by
  rw [openWeight_apply]
  have h1 : (((1 : Fin 2) : ℕ) : ℝ) = 1 := by norm_num
  have h2 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  have h3 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  rw [h1, h2, h3]; exact bKappa_sub_one_div_bKappa_two hκ

/-- Closed-form weight $j = 0$ in a two-landmark open $\kappa$-family for $\kappa > 0$. -/
theorem openWeight_two_zero {κ t : ℝ} (hκ : 0 < κ) :
    openWeight 2 κ t 0 = (1 - Real.tanh (1 / κ) * Real.tanh ((t - 1 / 2) / κ)) / 2 := by
  have hsum := sum_openWeight_eq_one 2 hκ t
  rw [Fin.sum_univ_two, openWeight_two_one hκ] at hsum; linarith

end OpenWeights

section OpenShapes

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Open $\kappa$-family shape embedding $\mathbf{r}_\kappa(t) = \sum_{j=0}^{N-1}
\mathrm{openWeight}(N, \kappa, t, j)\,\mathbf{r}_j$ in a real module $E$. -/
noncomputable def openShape (N : ℕ) (r : Fin N → E) (κ t : ℝ) : E :=
  ∑ j : Fin N, openWeight N κ t j • r j

/-- Function-level definitional formula for `ConstructiveShape.openShape`. -/
theorem openShape_def (N : ℕ) (r : Fin N → E) :
    openShape N r = fun κ t ↦ ∑ j : Fin N, openWeight N κ t j • r j := rfl

/-- Pointwise evaluation formula for `ConstructiveShape.openShape`. -/
@[grind =]
theorem openShape_apply (N : ℕ) (r : Fin N → E) (κ t : ℝ) :
    openShape N r κ t = ∑ j : Fin N, openWeight N κ t j • r j := rfl

/-- Uncollapsed quotient-sum representation of `ConstructiveShape.openShape`. -/
theorem openShape_eq_div_sum_bKappa (N : ℕ) (r : Fin N → E) (κ t : ℝ) :
    openShape N r κ t =
      (∑ j : Fin N, bKappa κ (t - j) (1 / 2))⁻¹ • ∑ j : Fin N, bKappa κ (t - j) (1 / 2) • r j := by
  rw [openShape_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [openWeight_eq_div_sum_bKappa, div_eq_inv_mul, mul_smul]

/-- Collapsed single-denominator representation of `ConstructiveShape.openShape`. -/
theorem openShape_eq_sum_div_bKappa (N : ℕ) (r : Fin N → E) (κ t : ℝ) :
    openShape N r κ t =
      ∑ j : Fin N,
        (bKappa κ (t - j) (1 / 2) / bKappa κ (t - ((N : ℝ) - 1) / 2) ((N : ℝ) / 2)) • r j := rfl

/-- The open $\kappa$-shape of the zero landmark family vanishes identically. -/
@[simp, grind =]
theorem openShape_zero_right (N : ℕ) (κ t : ℝ) : openShape N (0 : Fin N → E) κ t = 0 := by
  simp [openShape_apply]

/-- For $N \neq 0$ and $\kappa > 0$, the open $\kappa$-shape of a constant landmark family equals
that constant vector. -/
@[simp]
theorem openShape_const (N : ℕ) [NeZero N] (c : E) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    openShape N (fun _ ↦ c) κ t = c := by
  rw [openShape_apply, ← Finset.sum_smul, sum_openWeight_eq_one N hκ t, one_smul]

/-- `ConstructiveShape.openShape` distributes over pointwise landmark addition. -/
theorem openShape_add (N : ℕ) (r₁ r₂ : Fin N → E) (κ t : ℝ) :
    openShape N (fun j ↦ r₁ j + r₂ j) κ t = openShape N r₁ κ t + openShape N r₂ κ t := by
  simp only [openShape_apply, smul_add, Finset.sum_add_distrib]

/-- `ConstructiveShape.openShape` distributes over pointwise landmark subtraction. -/
theorem openShape_sub (N : ℕ) (r₁ r₂ : Fin N → E) (κ t : ℝ) :
    openShape N (fun j ↦ r₁ j - r₂ j) κ t = openShape N r₁ κ t - openShape N r₂ κ t := by
  simp only [openShape_apply, smul_sub, Finset.sum_sub_distrib]

/-- `ConstructiveShape.openShape` commutes with scalar multiplication by $c \in \mathbb{R}$. -/
theorem openShape_smul (N : ℕ) (c : ℝ) (r : Fin N → E) (κ t : ℝ) :
    openShape N (fun j ↦ c • r j) κ t = c • openShape N r κ t := by
  rw [openShape_apply, openShape_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ smul_comm (openWeight N κ t j) c (r j)

end OpenShapes

/-- Coordinate evaluation of `ConstructiveShape.openShape` in $\mathbb{R}^D$. -/
@[simp, grind =]
theorem openShape_euclid_apply {D : ℕ} (N : ℕ) (r : Fin N → EuclideanSpace ℝ (Fin D))
    (κ t : ℝ) (i : Fin D) : openShape N r κ t i = openShape N (fun j ↦ r j i) κ t := by
  simp only [openShape_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]

/-! ### 3. Closed $\kappa$-Family Weights and Shapes -/

section ClosedWeights

/-- Normalized periodic weight $\lambda_j = \Pi_\kappa(t - j, 1/2; N) /
\sum_{i=0}^{N-1} \Pi_\kappa(t - i, 1/2; N)$ in a closed $\kappa$-family of $N$-landmark shapes. -/
noncomputable def closedWeight (N : ℕ) (κ t : ℝ) (j : Fin N) : ℝ :=
  piKappa κ (t - j) (1 / 2) N / ∑ i : Fin N, piKappa κ (t - i) (1 / 2) N

/-- Function-level definitional formula for `ConstructiveShape.closedWeight`. -/
theorem closedWeight_def (N : ℕ) :
    closedWeight N = fun κ t (j : Fin N) ↦
      piKappa κ (t - j) (1 / 2) N / ∑ i : Fin N, piKappa κ (t - i) (1 / 2) N := rfl

/-- Pointwise evaluation formula for `ConstructiveShape.closedWeight`. -/
@[grind =]
theorem closedWeight_apply (N : ℕ) (κ t : ℝ) (j : Fin N) :
    closedWeight N κ t j =
      piKappa κ (t - j) (1 / 2) N / ∑ i : Fin N, piKappa κ (t - i) (1 / 2) N := rfl

/-- Every closed-shape landmark weight is strictly positive when $N \neq 0$ and $\kappa > 0$. -/
theorem closedWeight_pos {N : ℕ} [NeZero N] {κ : ℝ} (hκ : 0 < κ) (t : ℝ) (j : Fin N) :
    0 < closedWeight N κ t j := by
  rw [closedWeight_apply]
  exact div_pos (piKappa_half_pos N hκ (t - j)) (sum_piKappa_half_pos N hκ t)

/-- Every closed-shape landmark weight is nonnegative when $N \neq 0$ and $\kappa > 0$. -/
theorem closedWeight_nonneg {N : ℕ} [NeZero N] {κ : ℝ} (hκ : 0 < κ) (t : ℝ) (j : Fin N) :
    0 ≤ closedWeight N κ t j := (closedWeight_pos hκ t j).le

/-- Partition of unity for `ConstructiveShape.closedWeight` when $N \neq 0$ and $\kappa > 0$. -/
theorem sum_closedWeight_eq_one (N : ℕ) [NeZero N] {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    ∑ j : Fin N, closedWeight N κ t j = 1 := by
  simp_rw [closedWeight_apply, ← Finset.sum_div]
  exact div_self (sum_piKappa_half_pos N hκ t).ne'

/-- Every closed-shape landmark weight is at most $1$ when $N \neq 0$ and $\kappa > 0$. -/
theorem closedWeight_le_one {N : ℕ} [NeZero N] {κ : ℝ} (hκ : 0 < κ) (t : ℝ) (j : Fin N) :
    closedWeight N κ t j ≤ 1 := by
  rw [← sum_closedWeight_eq_one N hκ t]
  exact Finset.single_le_sum (fun i _ ↦ closedWeight_nonneg hκ t i) (Finset.mem_univ j)

/-- Periodicity of $t \mapsto \mathrm{closedWeight}(N, \kappa, t, j)$ with period $N$. -/
theorem closedWeight_periodic (N : ℕ) (κ : ℝ) (j : Fin N) :
    Function.Periodic (fun t ↦ closedWeight N κ t j) N := by
  intro t; dsimp only; rw [closedWeight_apply, closedWeight_apply]
  have hshift (i : Fin N) :
      piKappa κ (t + N - i) (1 / 2) N = piKappa κ (t - i) (1 / 2) N := by
    rw [show t + (N : ℝ) - i = t - i + N by ring]; exact piKappa_periodic κ (1 / 2) N (t - i)
  simp_rw [hshift]

/-- Integer-multiple period shift invariance of `ConstructiveShape.closedWeight`. -/
theorem closedWeight_add_zsmul (N : ℕ) (κ t : ℝ) (j : Fin N) (k : ℤ) :
    closedWeight N κ (t + k * N) j = closedWeight N κ t j :=
  (closedWeight_periodic N κ j).int_mul k t

/-- Natural-multiple period shift invariance of `ConstructiveShape.closedWeight`. -/
theorem closedWeight_add_natCast_mul (N : ℕ) (κ t : ℝ) (j : Fin N) (k : ℕ) :
    closedWeight N κ (t + k * N) j = closedWeight N κ t j :=
  (closedWeight_periodic N κ j).nat_mul k t

end ClosedWeights

section ClosedShapes

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Closed $\kappa$-family shape embedding $\mathbf{r}_\kappa(t) = \sum_{j=0}^{N-1}
\mathrm{closedWeight}(N, \kappa, t, j)\,\mathbf{r}_j$ in a real module $E$. -/
noncomputable def closedShape (N : ℕ) (r : Fin N → E) (κ t : ℝ) : E :=
  ∑ j : Fin N, closedWeight N κ t j • r j

/-- Function-level definitional formula for `ConstructiveShape.closedShape`. -/
theorem closedShape_def (N : ℕ) (r : Fin N → E) :
    closedShape N r = fun κ t ↦ ∑ j : Fin N, closedWeight N κ t j • r j := rfl

/-- Pointwise evaluation formula for `ConstructiveShape.closedShape`. -/
@[grind =]
theorem closedShape_apply (N : ℕ) (r : Fin N → E) (κ t : ℝ) :
    closedShape N r κ t = ∑ j : Fin N, closedWeight N κ t j • r j := rfl

/-- Quotient-sum representation of `ConstructiveShape.closedShape`. -/
theorem closedShape_eq_div_sum_piKappa (N : ℕ) (r : Fin N → E) (κ t : ℝ) :
    closedShape N r κ t =
      (∑ j : Fin N, piKappa κ (t - j) (1 / 2) N)⁻¹ •
        ∑ j : Fin N, piKappa κ (t - j) (1 / 2) N • r j := by
  rw [closedShape_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [closedWeight_apply, div_eq_inv_mul, mul_smul]

/-- The closed $\kappa$-shape of the zero landmark family vanishes identically. -/
@[simp, grind =]
theorem closedShape_zero_right (N : ℕ) (κ t : ℝ) : closedShape N (0 : Fin N → E) κ t = 0 := by
  simp [closedShape_apply]

/-- For $N \neq 0$ and $\kappa > 0$, the closed $\kappa$-shape of a constant landmark family equals
that constant vector. -/
@[simp]
theorem closedShape_const (N : ℕ) [NeZero N] (c : E) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    closedShape N (fun _ ↦ c) κ t = c := by
  rw [closedShape_apply, ← Finset.sum_smul, sum_closedWeight_eq_one N hκ t, one_smul]

/-- `ConstructiveShape.closedShape` distributes over pointwise landmark addition. -/
theorem closedShape_add (N : ℕ) (r₁ r₂ : Fin N → E) (κ t : ℝ) :
    closedShape N (fun j ↦ r₁ j + r₂ j) κ t = closedShape N r₁ κ t + closedShape N r₂ κ t := by
  simp only [closedShape_apply, smul_add, Finset.sum_add_distrib]

/-- `ConstructiveShape.closedShape` distributes over pointwise landmark subtraction. -/
theorem closedShape_sub (N : ℕ) (r₁ r₂ : Fin N → E) (κ t : ℝ) :
    closedShape N (fun j ↦ r₁ j - r₂ j) κ t = closedShape N r₁ κ t - closedShape N r₂ κ t := by
  simp only [closedShape_apply, smul_sub, Finset.sum_sub_distrib]

/-- `ConstructiveShape.closedShape` commutes with scalar multiplication by $c \in \mathbb{R}$. -/
theorem closedShape_smul (N : ℕ) (c : ℝ) (r : Fin N → E) (κ t : ℝ) :
    closedShape N (fun j ↦ c • r j) κ t = c • closedShape N r κ t := by
  rw [closedShape_apply, closedShape_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ smul_comm (closedWeight N κ t j) c (r j)

/-- Periodicity of $t \mapsto \mathrm{closedShape}(N, r, \kappa, t)$ with period $N$. -/
theorem closedShape_periodic (N : ℕ) (r : Fin N → E) (κ : ℝ) :
    Function.Periodic (closedShape N r κ) N := by
  intro t; simp only [closedShape_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hw : closedWeight N κ (t + N) j = closedWeight N κ t j := closedWeight_periodic N κ j t
  rw [hw]

/-- Integer-multiple period shift invariance $\mathbf{r}_\kappa(t + k N) = \mathbf{r}_\kappa(t)$
for all $k \in \mathbb{Z}$. -/
theorem closedShape_add_zsmul (N : ℕ) (r : Fin N → E) (κ t : ℝ) (k : ℤ) :
    closedShape N r κ (t + k * N) = closedShape N r κ t :=
  (closedShape_periodic N r κ).int_mul k t

/-- Natural-multiple period shift invariance $\mathbf{r}_\kappa(t + k N) = \mathbf{r}_\kappa(t)$
for all $k \in \mathbb{N}$. -/
theorem closedShape_add_natCast_mul (N : ℕ) (r : Fin N → E) (κ t : ℝ) (k : ℕ) :
    closedShape N r κ (t + k * N) = closedShape N r κ t :=
  (closedShape_periodic N r κ).nat_mul k t

end ClosedShapes

/-- Coordinate evaluation of `ConstructiveShape.closedShape` in $\mathbb{R}^D$. -/
@[simp, grind =]
theorem closedShape_euclid_apply {D : ℕ} (N : ℕ) (r : Fin N → EuclideanSpace ℝ (Fin D))
    (κ t : ℝ) (i : Fin D) : closedShape N r κ t i = closedShape N (fun j ↦ r j i) κ t := by
  simp only [closedShape_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]

/-! ### 4. Hierarchical $\eta$-Families of Scenes -/

section Scenes

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Type-I (open) $\eta$-family of scenes embedding $M$ parametrized shapes at $(t, q)$. -/
noncomputable def openScene (M : ℕ) (shapes : Fin M → ℝ → E) (η t q : ℝ) : E :=
  openShape M (fun j ↦ shapes j t) η q

/-- Function-level definitional formula for `ConstructiveShape.openScene`. -/
theorem openScene_def (M : ℕ) (shapes : Fin M → ℝ → E) :
    openScene M shapes = fun η t q ↦ openShape M (fun j ↦ shapes j t) η q := rfl

/-- Pointwise evaluation formula for `ConstructiveShape.openScene`. -/
@[grind =]
theorem openScene_apply (M : ℕ) (shapes : Fin M → ℝ → E) (η t q : ℝ) :
    openScene M shapes η t q = openShape M (fun j ↦ shapes j t) η q := rfl

/-- Collapsed single-denominator representation of `ConstructiveShape.openScene`. -/
theorem openScene_eq_sum_div_bKappa (M : ℕ) (shapes : Fin M → ℝ → E) (η t q : ℝ) :
    openScene M shapes η t q =
      ∑ j : Fin M,
        (bKappa η (q - j) (1 / 2) / bKappa η (q - ((M : ℝ) - 1) / 2) ((M : ℝ) / 2)) •
          shapes j t :=
  openShape_eq_sum_div_bKappa M (fun j ↦ shapes j t) η q

/-- Uncollapsed quotient-sum representation of `ConstructiveShape.openScene`. -/
theorem openScene_eq_div_sum_bKappa (M : ℕ) (shapes : Fin M → ℝ → E) (η t q : ℝ) :
    openScene M shapes η t q =
      (∑ j : Fin M, bKappa η (q - j) (1 / 2))⁻¹ •
        ∑ j : Fin M, bKappa η (q - j) (1 / 2) • shapes j t :=
  openShape_eq_div_sum_bKappa M (fun j ↦ shapes j t) η q

/-- Type-II (closed, $q$-normalized) $\eta$-family of scenes embedding $M$ parametrized shapes
periodically in $q$. -/
noncomputable def closedScene (M : ℕ) (shapes : Fin M → ℝ → E) (η t q : ℝ) : E :=
  closedShape M (fun j ↦ shapes j t) η q

/-- Function-level definitional formula for `ConstructiveShape.closedScene`. -/
theorem closedScene_def (M : ℕ) (shapes : Fin M → ℝ → E) :
    closedScene M shapes = fun η t q ↦ closedShape M (fun j ↦ shapes j t) η q := rfl

/-- Pointwise evaluation formula for `ConstructiveShape.closedScene`. -/
@[grind =]
theorem closedScene_apply (M : ℕ) (shapes : Fin M → ℝ → E) (η t q : ℝ) :
    closedScene M shapes η t q = closedShape M (fun j ↦ shapes j t) η q := rfl

/-- Quotient-sum representation of `ConstructiveShape.closedScene`. -/
theorem closedScene_eq_div_sum_piKappa (M : ℕ) (shapes : Fin M → ℝ → E) (η t q : ℝ) :
    closedScene M shapes η t q =
      (∑ j : Fin M, piKappa η (q - j) (1 / 2) M)⁻¹ •
        ∑ j : Fin M, piKappa η (q - j) (1 / 2) M • shapes j t :=
  closedShape_eq_div_sum_piKappa M (fun j ↦ shapes j t) η q

/-- Periodicity of `ConstructiveShape.closedScene` in its scene parameter $q$ with period $M$. -/
theorem closedScene_periodic_right (M : ℕ) (shapes : Fin M → ℝ → E) (η t : ℝ) :
    Function.Periodic (fun q ↦ closedScene M shapes η t q) M :=
  closedShape_periodic M (fun j ↦ shapes j t) η

/-- Literal unedited type-II scene expression with denominator evaluated at $t - j$ while the
numerator evaluates $\Pi_\eta$ at $q - j$. -/
noncomputable def closedScenePrinted (M : ℕ) (shapes : Fin M → ℝ → E) (η t q : ℝ) : E :=
  (∑ j : Fin M, piKappa η (t - j) (1 / 2) M)⁻¹ •
    ∑ j : Fin M, piKappa η (q - j) (1 / 2) M • shapes j t

/-- Function-level definitional formula for `ConstructiveShape.closedScenePrinted`. -/
theorem closedScenePrinted_def (M : ℕ) (shapes : Fin M → ℝ → E) :
    closedScenePrinted M shapes = fun η t q ↦
      (∑ j : Fin M, piKappa η (t - j) (1 / 2) M)⁻¹ •
        ∑ j : Fin M, piKappa η (q - j) (1 / 2) M • shapes j t := rfl

/-- Pointwise evaluation formula for `ConstructiveShape.closedScenePrinted`. -/
@[grind =]
theorem closedScenePrinted_apply (M : ℕ) (shapes : Fin M → ℝ → E) (η t q : ℝ) :
    closedScenePrinted M shapes η t q =
      (∑ j : Fin M, piKappa η (t - j) (1 / 2) M)⁻¹ •
        ∑ j : Fin M, piKappa η (q - j) (1 / 2) M • shapes j t := rfl

/-- Along $q = t$, `ConstructiveShape.closedScenePrinted` agrees with
`ConstructiveShape.closedScene`. -/
theorem closedScenePrinted_diag (M : ℕ) (shapes : Fin M → ℝ → E) (η t : ℝ) :
    closedScenePrinted M shapes η t t = closedScene M shapes η t t := by
  rw [closedScenePrinted_apply, closedScene_eq_div_sum_piKappa]

end Scenes

/-- Off the diagonal $q = t$, `ConstructiveShape.closedScenePrinted` fails to preserve constant
unit scenes: at $M = 1$, $\eta = 1$, $t = 0$, $q = 1 / 2$, its value on $1$ is strictly below $1$.
-/
theorem closedScenePrinted_one_const_lt_one :
    closedScenePrinted 1 (fun _ _ ↦ (1 : ℝ)) 1 0 (1 / 2) < 1 := by
  rw [closedScenePrinted_apply, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero, smul_eq_mul, mul_one]
  have hden_pos : 0 < piKappa 1 0 (1 / 2) (1 : ℕ) := piKappa_half_pos 1 zero_lt_one 0
  rw [← div_eq_inv_mul, div_lt_one hden_pos, piKappa_apply, piKappa_apply, Nat.cast_one]
  have harg0 : Real.pi * 0 / (1 : ℝ) = 0 := by ring
  have harg1 : Real.pi * (1 / 2) / (1 : ℝ) = Real.pi / 2 := by ring
  rw [harg0, harg1, Real.sin_zero, Real.sin_pi_div_two]
  exact (bKappa_lt_bKappa_iff_abs_lt zero_lt_one zero_lt_one).mpr (by norm_num)

/-! ### 5. Convex-Hull Confinement -/

section ConvexConfinement

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- If all $N$ landmarks lie in a convex set $S \subseteq E$, then for $N \neq 0$ and $\kappa > 0$
every point of `ConstructiveShape.openShape` belongs to $S$. -/
theorem openShape_mem_of_convex {N : ℕ} [NeZero N] {r : Fin N → E} {S : Set E}
    (hS : Convex ℝ S) (hr : ∀ j, r j ∈ S) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    openShape N r κ t ∈ S := by
  rw [openShape_apply]
  exact hS.sum_mem (fun j _ ↦ openWeight_nonneg hκ t j) (sum_openWeight_eq_one N hκ t)
    (fun j _ ↦ hr j)

/-- If all $N$ landmarks lie in a convex set $S \subseteq E$, then for $N \neq 0$ and $\kappa > 0$
every point of `ConstructiveShape.closedShape` belongs to $S$. -/
theorem closedShape_mem_of_convex {N : ℕ} [NeZero N] {r : Fin N → E} {S : Set E}
    (hS : Convex ℝ S) (hr : ∀ j, r j ∈ S) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    closedShape N r κ t ∈ S := by
  rw [closedShape_apply]
  exact hS.sum_mem (fun j _ ↦ closedWeight_nonneg hκ t j) (sum_closedWeight_eq_one N hκ t)
    (fun j _ ↦ hr j)

/-- For $N \neq 0$ and $\kappa > 0$, every point of `ConstructiveShape.openShape` lies in the
convex hull of its landmarks. -/
theorem openShape_mem_convexHull (N : ℕ) [NeZero N] (r : Fin N → E) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    openShape N r κ t ∈ convexHull ℝ (Set.range r) :=
  openShape_mem_of_convex (convex_convexHull ℝ (Set.range r))
    (fun j ↦ subset_convexHull ℝ (Set.range r) ⟨j, rfl⟩) hκ t

/-- For $N \neq 0$ and $\kappa > 0$, every point of `ConstructiveShape.closedShape` lies in the
convex hull of its landmarks. -/
theorem closedShape_mem_convexHull (N : ℕ) [NeZero N] (r : Fin N → E) {κ : ℝ} (hκ : 0 < κ)
    (t : ℝ) : closedShape N r κ t ∈ convexHull ℝ (Set.range r) :=
  closedShape_mem_of_convex (convex_convexHull ℝ (Set.range r))
    (fun j ↦ subset_convexHull ℝ (Set.range r) ⟨j, rfl⟩) hκ t

/-- Convex-set confinement for `ConstructiveShape.openScene` when $M \neq 0$ and $\eta > 0$. -/
theorem openScene_mem_of_convex {M : ℕ} [NeZero M] {shapes : Fin M → ℝ → E} {S : Set E}
    (hS : Convex ℝ S) {t : ℝ} (hshapes : ∀ j, shapes j t ∈ S) {η : ℝ} (hη : 0 < η) (q : ℝ) :
    openScene M shapes η t q ∈ S :=
  openShape_mem_of_convex hS hshapes hη q

/-- Convex-set confinement for `ConstructiveShape.closedScene` when $M \neq 0$ and $\eta > 0$. -/
theorem closedScene_mem_of_convex {M : ℕ} [NeZero M] {shapes : Fin M → ℝ → E} {S : Set E}
    (hS : Convex ℝ S) {t : ℝ} (hshapes : ∀ j, shapes j t ∈ S) {η : ℝ} (hη : 0 < η) (q : ℝ) :
    closedScene M shapes η t q ∈ S :=
  closedShape_mem_of_convex hS hshapes hη q

/-- Convex-hull confinement for `ConstructiveShape.openScene` when $M \neq 0$ and $\eta > 0$. -/
theorem openScene_mem_convexHull (M : ℕ) [NeZero M] (shapes : Fin M → ℝ → E) {η : ℝ} (hη : 0 < η)
    (t q : ℝ) : openScene M shapes η t q ∈ convexHull ℝ (Set.range fun j ↦ shapes j t) :=
  openShape_mem_convexHull M (fun j ↦ shapes j t) hη q

/-- Convex-hull confinement for `ConstructiveShape.closedScene` when $M \neq 0$ and $\eta > 0$. -/
theorem closedScene_mem_convexHull (M : ℕ) [NeZero M] (shapes : Fin M → ℝ → E) {η : ℝ} (hη : 0 < η)
    (t q : ℝ) : closedScene M shapes η t q ∈ convexHull ℝ (Set.range fun j ↦ shapes j t) :=
  closedShape_mem_convexHull M (fun j ↦ shapes j t) hη q

end ConvexConfinement

/-- Every open $\kappa$-shape in $\mathbb{R}^D$ maps $[0, N - 1]$ into the convex hull of its $N$
landmarks whenever $N \neq 0$ and $\kappa > 0$. -/
theorem mapsTo_openShape_Icc_convexHull {D N : ℕ} [NeZero N]
    (r : Fin N → EuclideanSpace ℝ (Fin D)) {κ : ℝ} (hκ : 0 < κ) :
    Set.MapsTo (openShape N r κ) (Set.Icc 0 ((N : ℝ) - 1)) (convexHull ℝ (Set.range r)) :=
  fun t _ ↦ openShape_mem_convexHull N r hκ t

/-- Every closed $\kappa$-shape in $\mathbb{R}^D$ maps $[0, \infty)$ into the convex hull of its
$N$ landmarks whenever $N \neq 0$ and $\kappa > 0$. -/
theorem mapsTo_closedShape_Ici_convexHull {D N : ℕ} [NeZero N]
    (r : Fin N → EuclideanSpace ℝ (Fin D)) {κ : ℝ} (hκ : 0 < κ) :
    Set.MapsTo (closedShape N r κ) (Set.Ici 0) (convexHull ℝ (Set.range r)) :=
  fun t _ ↦ closedShape_mem_convexHull N r hκ t

/-- Euclidean convex-hull confinement for open $\kappa$-shapes over $\kappa \in (0, \infty)$ and
$t \in [0, N - 1]$. -/
theorem openShape_mem_convexHull_euclidean {D N : ℕ} [NeZero N]
    (r : Fin N → EuclideanSpace ℝ (Fin D)) {κ : ℝ} (hκ : 0 < κ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 ((N : ℝ) - 1)) : openShape N r κ t ∈ convexHull ℝ (Set.range r) :=
  mapsTo_openShape_Icc_convexHull r hκ ht

/-- Euclidean convex-hull confinement for closed $\kappa$-shapes over $\kappa \in (0, \infty)$ and
$t \in [0, \infty)$. -/
theorem closedShape_mem_convexHull_euclidean {D N : ℕ} [NeZero N]
    (r : Fin N → EuclideanSpace ℝ (Fin D)) {κ : ℝ} (hκ : 0 < κ) {t : ℝ}
    (ht : t ∈ Set.Ici 0) : closedShape N r κ t ∈ convexHull ℝ (Set.range r) :=
  mapsTo_closedShape_Ici_convexHull r hκ ht

/-! ### 6. Linear, Affine, Isometric, Cyclic, and Procrustes Transformations -/

section LinearAffineTransformations

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Every $\mathbb{R}$-linear map commutes with `Papers.arxiv_2106_13709.openShape`. -/
theorem LinearMap.map_openShape (f : E →ₗ[ℝ] F) (N : ℕ) (r : Fin N → E) (κ t : ℝ) :
    f (openShape N r κ t) = openShape N (fun j ↦ f (r j)) κ t := by
  simp only [openShape_apply, map_sum, map_smul]

/-- Every $\mathbb{R}$-linear map commutes with `Papers.arxiv_2106_13709.closedShape`. -/
theorem LinearMap.map_closedShape (f : E →ₗ[ℝ] F) (N : ℕ) (r : Fin N → E) (κ t : ℝ) :
    f (closedShape N r κ t) = closedShape N (fun j ↦ f (r j)) κ t := by
  simp only [closedShape_apply, map_sum, map_smul]

/-- Every $\mathbb{R}$-affine map commutes with `Papers.arxiv_2106_13709.openShape` when
$N \neq 0$ and $\kappa > 0$. -/
theorem AffineMap.map_openShape (f : E →ᵃ[ℝ] F) (N : ℕ) [NeZero N] (r : Fin N → E)
    {κ : ℝ} (hκ : 0 < κ) (t : ℝ) : f (openShape N r κ t) = openShape N (fun j ↦ f (r j)) κ t := by
  have hf (x : E) : f x = f.linear x + f 0 := by
    simpa only [vadd_eq_add, add_zero] using f.map_vadd 0 x
  rw [hf (openShape N r κ t), show (fun j ↦ f (r j)) = fun j ↦ f.linear (r j) + f 0 from
    funext fun j ↦ hf (r j), openShape_add, openShape_const N (f 0) hκ t,
    LinearMap.map_openShape]

/-- Every $\mathbb{R}$-affine map commutes with `Papers.arxiv_2106_13709.closedShape` when
$N \neq 0$ and $\kappa > 0$. -/
theorem AffineMap.map_closedShape (f : E →ᵃ[ℝ] F) (N : ℕ) [NeZero N] (r : Fin N → E)
    {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    f (closedShape N r κ t) = closedShape N (fun j ↦ f (r j)) κ t := by
  have hf (x : E) : f x = f.linear x + f 0 := by
    simpa only [vadd_eq_add, add_zero] using f.map_vadd 0 x
  rw [hf (closedShape N r κ t), show (fun j ↦ f (r j)) = fun j ↦ f.linear (r j) + f 0 from
    funext fun j ↦ hf (r j), closedShape_add, closedShape_const N (f 0) hκ t,
    LinearMap.map_closedShape]

end LinearAffineTransformations

/-- Matrix transformation equivariance for `Papers.arxiv_2106_13709.openShape` on Euclidean
space. -/
theorem matrix_toEuclideanLin_openShape {D D' : ℕ} (T : Matrix (Fin D') (Fin D) ℝ)
    (N : ℕ) (r : Fin N → EuclideanSpace ℝ (Fin D)) (κ t : ℝ) :
    Matrix.toEuclideanLin T (openShape N r κ t) =
      openShape N (fun j ↦ Matrix.toEuclideanLin T (r j)) κ t :=
  LinearMap.map_openShape (Matrix.toEuclideanLin T) N r κ t

/-- Matrix transformation equivariance for `Papers.arxiv_2106_13709.closedShape` on Euclidean
space. -/
theorem matrix_toEuclideanLin_closedShape {D D' : ℕ} (T : Matrix (Fin D') (Fin D) ℝ)
    (N : ℕ) (r : Fin N → EuclideanSpace ℝ (Fin D)) (κ t : ℝ) :
    Matrix.toEuclideanLin T (closedShape N r κ t) =
      closedShape N (fun j ↦ Matrix.toEuclideanLin T (r j)) κ t :=
  LinearMap.map_closedShape (Matrix.toEuclideanLin T) N r κ t

section IsometryTransformations

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every $\mathbb{R}$-linear isometry commutes with `Papers.arxiv_2106_13709.openShape`. -/
theorem LinearIsometry.map_openShape (f : E →ₗᵢ[ℝ] F) (N : ℕ) (r : Fin N → E) (κ t : ℝ) :
    f (openShape N r κ t) = openShape N (fun j ↦ f (r j)) κ t :=
  LinearMap.map_openShape f.toLinearMap N r κ t

/-- Every $\mathbb{R}$-linear isometry commutes with `Papers.arxiv_2106_13709.closedShape`. -/
theorem LinearIsometry.map_closedShape (f : E →ₗᵢ[ℝ] F) (N : ℕ) (r : Fin N → E) (κ t : ℝ) :
    f (closedShape N r κ t) = closedShape N (fun j ↦ f (r j)) κ t :=
  LinearMap.map_closedShape f.toLinearMap N r κ t

/-- Every $\mathbb{R}$-linear isometric equivalence commutes with
`Papers.arxiv_2106_13709.openShape`. -/
theorem LinearIsometryEquiv.map_openShape (e : E ≃ₗᵢ[ℝ] F) (N : ℕ) (r : Fin N → E)
    (κ t : ℝ) : e (openShape N r κ t) = openShape N (fun j ↦ e (r j)) κ t :=
  LinearIsometry.map_openShape e.toLinearIsometry N r κ t

/-- Every $\mathbb{R}$-linear isometric equivalence commutes with `closedShape`. -/
theorem LinearIsometryEquiv.map_closedShape (e : E ≃ₗᵢ[ℝ] F) (N : ℕ) (r : Fin N → E)
    (κ t : ℝ) : e (closedShape N r κ t) = closedShape N (fun j ↦ e (r j)) κ t :=
  LinearIsometry.map_closedShape e.toLinearIsometry N r κ t

/-- Every $\mathbb{R}$-affine isometry commutes with `openShape` for $N \neq 0$ and $\kappa > 0$. -/
theorem AffineIsometry.map_openShape (f : E →ᵃⁱ[ℝ] F) (N : ℕ) [NeZero N] (r : Fin N → E)
    {κ : ℝ} (hκ : 0 < κ) (t : ℝ) : f (openShape N r κ t) = openShape N (fun j ↦ f (r j)) κ t :=
  AffineMap.map_openShape f.toAffineMap N r hκ t

/-- Every $\mathbb{R}$-affine isometry commutes with `closedShape` for $N \neq 0$ and
$\kappa > 0$. -/
theorem AffineIsometry.map_closedShape (f : E →ᵃⁱ[ℝ] F) (N : ℕ) [NeZero N] (r : Fin N → E)
    {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    f (closedShape N r κ t) = closedShape N (fun j ↦ f (r j)) κ t :=
  AffineMap.map_closedShape f.toAffineMap N r hκ t

/-- Every $\mathbb{R}$-affine isometric equivalence commutes with `openShape` for $N \neq 0$ and
$\kappa > 0$. -/
theorem AffineIsometryEquiv.map_openShape (e : E ≃ᵃⁱ[ℝ] F) (N : ℕ) [NeZero N]
    (r : Fin N → E) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    e (openShape N r κ t) = openShape N (fun j ↦ e (r j)) κ t :=
  AffineIsometry.map_openShape e.toAffineIsometry N r hκ t

/-- Every $\mathbb{R}$-affine isometric equivalence commutes with `closedShape` for $N \neq 0$ and
$\kappa > 0$. -/
theorem AffineIsometryEquiv.map_closedShape (e : E ≃ᵃⁱ[ℝ] F) (N : ℕ) [NeZero N]
    (r : Fin N → E) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    e (closedShape N r κ t) = closedShape N (fun j ↦ e (r j)) κ t :=
  AffineIsometry.map_closedShape e.toAffineIsometry N r hκ t

/-- Metric congruence of open $\kappa$-shapes under affine isometries ($N \neq 0$, $\kappa > 0$). -/
theorem dist_affineIsometry_openShape (f : E →ᵃⁱ[ℝ] F) (N : ℕ) [NeZero N]
    (r₁ r₂ : Fin N → E) {κ : ℝ} (hκ : 0 < κ) (t₁ t₂ : ℝ) :
    dist (openShape N (fun j ↦ f (r₁ j)) κ t₁) (openShape N (fun j ↦ f (r₂ j)) κ t₂) =
      dist (openShape N r₁ κ t₁) (openShape N r₂ κ t₂) := by
  rw [← AffineIsometry.map_openShape f N r₁ hκ t₁,
    ← AffineIsometry.map_openShape f N r₂ hκ t₂, f.dist_map]

/-- Metric congruence of closed $\kappa$-shapes under an affine isometry ($N \neq 0$,
$\kappa > 0$). -/
theorem dist_affineIsometry_closedShape (f : E →ᵃⁱ[ℝ] F) (N : ℕ) [NeZero N]
    (r₁ r₂ : Fin N → E) {κ : ℝ} (hκ : 0 < κ) (t₁ t₂ : ℝ) :
    dist (closedShape N (fun j ↦ f (r₁ j)) κ t₁) (closedShape N (fun j ↦ f (r₂ j)) κ t₂) =
      dist (closedShape N r₁ κ t₁) (closedShape N r₂ κ t₂) := by
  rw [← AffineIsometry.map_closedShape f N r₁ hκ t₁,
    ← AffineIsometry.map_closedShape f N r₂ hκ t₂, f.dist_map]

end IsometryTransformations

section CyclicAndReversal

/-- Cyclic shift of an $N$-landmark sequence by $m$ positions modulo $N$. -/
def cyclicShiftLandmarks {E : Type*} (N : ℕ) [NeZero N] (m : ℕ) (r : Fin N → E) (j : Fin N) : E :=
  r ⟨(j.1 + m) % N, Nat.mod_lt _ (NeZero.pos N)⟩

/-- Function-level definitional formula for `ConstructiveShape.cyclicShiftLandmarks`. -/
theorem cyclicShiftLandmarks_def {E : Type*} (N : ℕ) [NeZero N] (m : ℕ) (r : Fin N → E) :
    cyclicShiftLandmarks N m r = fun j ↦ r ⟨(j.1 + m) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := rfl

/-- Pointwise evaluation formula for `ConstructiveShape.cyclicShiftLandmarks`. -/
@[grind =]
theorem cyclicShiftLandmarks_apply {E : Type*} (N : ℕ) [NeZero N] (m : ℕ) (r : Fin N → E)
    (j : Fin N) : cyclicShiftLandmarks N m r j = r ⟨(j.1 + m) % N, Nat.mod_lt _ (NeZero.pos N)⟩ :=
  rfl

/-- Order reversal of an $N$-landmark sequence, sending index $j$ to $r_{N - 1 - j}$. -/
def reverseLandmarks {E : Type*} (N : ℕ) (r : Fin N → E) (j : Fin N) : E :=
  r ⟨N - 1 - j.1, by omega⟩

/-- Function-level definitional formula for `ConstructiveShape.reverseLandmarks`. -/
theorem reverseLandmarks_def {E : Type*} (N : ℕ) (r : Fin N → E) :
    reverseLandmarks N r = fun j ↦ r ⟨N - 1 - j.1, by omega⟩ := rfl

/-- Pointwise evaluation formula for `ConstructiveShape.reverseLandmarks`. -/
@[grind =]
theorem reverseLandmarks_apply {E : Type*} (N : ℕ) (r : Fin N → E) (j : Fin N) :
    reverseLandmarks N r j = r ⟨N - 1 - j.1, by omega⟩ := rfl

private def cyclicShiftEquiv (N : ℕ) [NeZero N] (m : ℕ) : Fin N ≃ Fin N where
  toFun j := ⟨(j.1 + m) % N, Nat.mod_lt _ (NeZero.pos N)⟩
  invFun i := ⟨(i.1 + (N - m % N)) % N, Nat.mod_lt _ (NeZero.pos N)⟩
  left_inv j := by
    have hm : m % N < N := Nat.mod_lt m (NeZero.pos N)
    have hd : N * (m / N) + m % N = m := Nat.div_add_mod m N
    have hmul : N * (m / N + 1) = N * (m / N) + N := Nat.mul_succ N (m / N)
    ext; dsimp only
    rw [Nat.mod_add_mod, show j.1 + m + (N - m % N) = j.1 + N * (m / N + 1) by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
  right_inv i := by
    have hm : m % N < N := Nat.mod_lt m (NeZero.pos N)
    have hd : N * (m / N) + m % N = m := Nat.div_add_mod m N
    have hmul : N * (m / N + 1) = N * (m / N) + N := Nat.mul_succ N (m / N)
    ext; dsimp only
    rw [Nat.mod_add_mod, show i.1 + (N - m % N) + m = i.1 + N * (m / N + 1) by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]

private def reverseEquiv (N : ℕ) : Fin N ≃ Fin N where
  toFun j := ⟨N - 1 - j.1, by omega⟩
  invFun j := ⟨N - 1 - j.1, by omega⟩
  left_inv j := by have := j.2; ext; dsimp only; omega
  right_inv j := by have := j.2; ext; dsimp only; omega

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Cyclically shifting landmarks by $m$ translates the time parameter of `closedShape` by $+m$. -/
theorem closedShape_cyclicShiftLandmarks (N : ℕ) [NeZero N] (m : ℕ) (r : Fin N → E) (κ t : ℝ) :
    closedShape N (cyclicShiftLandmarks N m r) κ t = closedShape N r κ (t + m) := by
  let σ := cyclicShiftEquiv N m
  have hpi (j : Fin N) : piKappa κ (t - j) (1 / 2) N = piKappa κ (t + m - σ j) (1 / 2) N := by
    have hdiv : N * ((j.1 + m) / N) + (σ j).1 = j.1 + m := Nat.div_add_mod (j.1 + m) N
    have hreal : (N : ℝ) * (((j.1 + m) / N : ℕ) : ℝ) + ((σ j : ℕ) : ℝ) =
        (j : ℝ) + (m : ℝ) := by exact_mod_cast hdiv
    set q : ℤ := -(((j.1 + m) / N : ℕ) : ℤ)
    rw [show t - (j : ℝ) = (t + m - σ j) + (q : ℝ) * N by
      simp only [q, Int.cast_neg, Int.cast_natCast]; linarith, piKappa_add_zsmul]
  have hden : ∑ i : Fin N, piKappa κ (t - i) (1 / 2) N =
      ∑ k : Fin N, piKappa κ (t + m - k) (1 / 2) N := by
    simp_rw [hpi]; exact σ.sum_comp (fun k ↦ piKappa κ (t + m - k) (1 / 2) N)
  have hw (j : Fin N) : closedWeight N κ t j = closedWeight N κ (t + m) (σ j) := by
    rw [closedWeight_apply, closedWeight_apply, hpi j, hden]
  rw [closedShape_apply, closedShape_apply]
  have hterm (j : Fin N) : closedWeight N κ t j • cyclicShiftLandmarks N m r j =
      closedWeight N κ (t + m) (σ j) • r (σ j) := by rw [hw j]; rfl
  simp_rw [hterm]; exact σ.sum_comp (fun k ↦ closedWeight N κ (t + m) k • r k)

/-- Cyclically shifting landmarks preserves the geometric contour of `closedShape`. -/
theorem range_closedShape_cyclicShiftLandmarks (N : ℕ) [NeZero N] (m : ℕ) (r : Fin N → E)
    (κ : ℝ) :
    Set.range (closedShape N (cyclicShiftLandmarks N m r) κ) = Set.range (closedShape N r κ) := by
  ext y; simp only [Set.mem_range, closedShape_cyclicShiftLandmarks]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t + m, ht⟩, fun ⟨t, ht⟩ ↦ ⟨t - m, by simpa using ht⟩⟩

/-- Reversing landmarks reflects the time parameter of `openShape` via $t \mapsto (N - 1) - t$. -/
theorem openShape_reverseLandmarks (N : ℕ) (r : Fin N → E) (κ t : ℝ) :
    openShape N (reverseLandmarks N r) κ t = openShape N r κ ((N : ℝ) - 1 - t) := by
  let τ := reverseEquiv N
  have hcast (j : Fin N) : ((τ j : ℕ) : ℝ) = (N : ℝ) - 1 - j := by
    have hj : j.1 + 1 ≤ N := j.2
    have hnat : (τ j).1 + j.1 + 1 = N := by dsimp [τ, reverseEquiv]; omega
    have hreal : ((τ j : ℕ) : ℝ) + (j : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hnat
    linarith
  have hw (j : Fin N) : openWeight N κ t j = openWeight N κ ((N : ℝ) - 1 - t) (τ j) := by
    rw [openWeight_apply, openWeight_apply, hcast j,
      show (N : ℝ) - 1 - t - ((N : ℝ) - 1 - j) = -(t - j) by ring,
      show (N : ℝ) - 1 - t - ((N : ℝ) - 1) / 2 = -(t - ((N : ℝ) - 1) / 2) by ring,
      bKappa_neg_left, bKappa_neg_left]
  rw [openShape_apply, openShape_apply]
  have hterm (j : Fin N) : openWeight N κ t j • reverseLandmarks N r j =
      openWeight N κ ((N : ℝ) - 1 - t) (τ j) • r (τ j) := by rw [hw j]; rfl
  simp_rw [hterm]; exact τ.sum_comp (fun k ↦ openWeight N κ ((N : ℝ) - 1 - t) k • r k)

/-- Reversing landmarks reflects the time parameter of `closedShape` via
$t \mapsto (N - 1) - t$. -/
theorem closedShape_reverseLandmarks (N : ℕ) (r : Fin N → E) (κ t : ℝ) :
    closedShape N (reverseLandmarks N r) κ t = closedShape N r κ ((N : ℝ) - 1 - t) := by
  let τ := reverseEquiv N
  have hcast (j : Fin N) : ((τ j : ℕ) : ℝ) = (N : ℝ) - 1 - j := by
    have hj : j.1 + 1 ≤ N := j.2
    have hnat : (τ j).1 + j.1 + 1 = N := by dsimp [τ, reverseEquiv]; omega
    have hreal : ((τ j : ℕ) : ℝ) + (j : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hnat
    linarith
  have hpi (j : Fin N) :
      piKappa κ (t - j) (1 / 2) N = piKappa κ ((N : ℝ) - 1 - t - τ j) (1 / 2) N := by
    rw [hcast j, show (N : ℝ) - 1 - t - ((N : ℝ) - 1 - j) = -(t - j) by ring, piKappa_neg_left]
  have hden : ∑ i : Fin N, piKappa κ (t - i) (1 / 2) N =
      ∑ k : Fin N, piKappa κ ((N : ℝ) - 1 - t - k) (1 / 2) N := by
    simp_rw [hpi]; exact τ.sum_comp (fun k ↦ piKappa κ ((N : ℝ) - 1 - t - k) (1 / 2) N)
  have hw (j : Fin N) : closedWeight N κ t j = closedWeight N κ ((N : ℝ) - 1 - t) (τ j) := by
    rw [closedWeight_apply, closedWeight_apply, hpi j, hden]
  rw [closedShape_apply, closedShape_apply]
  have hterm (j : Fin N) : closedWeight N κ t j • reverseLandmarks N r j =
      closedWeight N κ ((N : ℝ) - 1 - t) (τ j) • r (τ j) := by rw [hw j]; rfl
  simp_rw [hterm]; exact τ.sum_comp (fun k ↦ closedWeight N κ ((N : ℝ) - 1 - t) k • r k)

/-- Reversing landmarks preserves the geometric contour of `ConstructiveShape.closedShape`. -/
theorem range_closedShape_reverseLandmarks (N : ℕ) (r : Fin N → E) (κ : ℝ) :
    Set.range (closedShape N (reverseLandmarks N r) κ) = Set.range (closedShape N r κ) := by
  ext y; simp only [Set.mem_range, closedShape_reverseLandmarks]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨(N : ℝ) - 1 - t, ht⟩,
    fun ⟨t, ht⟩ ↦ ⟨(N : ℝ) - 1 - t, by ring_nf; exact ht⟩⟩

end CyclicAndReversal

section ProcrustesAlignment

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Translating every landmark by $+c$ translates `openShape` by $+c$ for $N \neq 0$, $\kappa > 0$.
-/
theorem openShape_add_const (N : ℕ) [NeZero N] (r : Fin N → E) (c : E) {κ : ℝ} (hκ : 0 < κ)
    (t : ℝ) : openShape N (fun j ↦ r j + c) κ t = openShape N r κ t + c := by
  rw [openShape_add, openShape_const N c hκ t]

/-- Translating every landmark by $+c$ translates `closedShape` by $+c$ for $N \neq 0$,
$\kappa > 0$. -/
theorem closedShape_add_const (N : ℕ) [NeZero N] (r : Fin N → E) (c : E) {κ : ℝ} (hκ : 0 < κ)
    (t : ℝ) : closedShape N (fun j ↦ r j + c) κ t = closedShape N r κ t + c := by
  rw [closedShape_add, closedShape_const N c hκ t]

/-- Subtracting $c$ from every landmark translates `openShape` by $-c$ for $N \neq 0$, $\kappa > 0$.
-/
theorem openShape_sub_const (N : ℕ) [NeZero N] (r : Fin N → E) (c : E) {κ : ℝ} (hκ : 0 < κ)
    (t : ℝ) : openShape N (fun j ↦ r j - c) κ t = openShape N r κ t - c := by
  rw [openShape_sub, openShape_const N c hκ t]

/-- Subtracting $c$ from every landmark translates `closedShape` by $-c$ for $N \neq 0$,
$\kappa > 0$. -/
theorem closedShape_sub_const (N : ℕ) [NeZero N] (r : Fin N → E) (c : E) {κ : ℝ} (hκ : 0 < κ)
    (t : ℝ) : closedShape N (fun j ↦ r j - c) κ t = closedShape N r κ t - c := by
  rw [closedShape_sub, closedShape_const N c hκ t]

/-- Procrustes centering of `ConstructiveShape.openShape` when $N \neq 0$ and $\kappa > 0$. -/
theorem openShape_sub_landmarkCentroid (N : ℕ) [NeZero N] (r : Fin N → E) {κ : ℝ} (hκ : 0 < κ)
    (t : ℝ) : openShape N (fun j ↦ r j - landmarkCentroid N r) κ t =
      openShape N r κ t - landmarkCentroid N r :=
  openShape_sub_const N r (landmarkCentroid N r) hκ t

/-- Procrustes centering of `ConstructiveShape.closedShape` when $N \neq 0$ and $\kappa > 0$. -/
theorem closedShape_sub_landmarkCentroid (N : ℕ) [NeZero N] (r : Fin N → E) {κ : ℝ} (hκ : 0 < κ)
    (t : ℝ) : closedShape N (fun j ↦ r j - landmarkCentroid N r) κ t =
      closedShape N r κ t - landmarkCentroid N r :=
  closedShape_sub_const N r (landmarkCentroid N r) hκ t

end ProcrustesAlignment

/-- Procrustes centering and rescaling into $[-1, 1]^D$ for `ConstructiveShape.openShape`. -/
theorem procrustes_openShape_mem_unitBox {D N : ℕ} [NeZero N]
    {r : Fin N → EuclideanSpace ℝ (Fin D)} {R : ℝ} (hR : 0 < R)
    (hr : ∀ j i, |r j i - landmarkCentroid N r i| ≤ R) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) (i : Fin D) :
    openShape N (fun j ↦ R⁻¹ • (r j - landmarkCentroid N r)) κ t i ∈ Set.Icc (-1) 1 := by
  rw [openShape_euclid_apply]
  refine openShape_mem_of_convex (convex_Icc (-1) 1) (fun j ↦ ?_) hκ t
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, ← div_eq_inv_mul, Set.mem_Icc]
  rw [← abs_le, abs_div, abs_of_pos hR, div_le_one hR]; exact hr j i

/-- Procrustes centering and rescaling into $[-1, 1]^D$ for `ConstructiveShape.closedShape`. -/
theorem procrustes_closedShape_mem_unitBox {D N : ℕ} [NeZero N]
    {r : Fin N → EuclideanSpace ℝ (Fin D)} {R : ℝ} (hR : 0 < R)
    (hr : ∀ j i, |r j i - landmarkCentroid N r i| ≤ R) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) (i : Fin D) :
    closedShape N (fun j ↦ R⁻¹ • (r j - landmarkCentroid N r)) κ t i ∈ Set.Icc (-1) 1 := by
  rw [closedShape_euclid_apply]
  refine closedShape_mem_of_convex (convex_Icc (-1) 1) (fun j ↦ ?_) hκ t
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, ← div_eq_inv_mul, Set.mem_Icc]
  rw [← abs_le, abs_div, abs_of_pos hR, div_le_one hR]; exact hr j i

end Papers.arxiv_2106_13709
