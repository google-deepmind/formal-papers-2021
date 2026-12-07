module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe Naumann, "Numerical Stability of
   Tangents and Adjoints of Implicit Functions", arXiv:2106.08714,
   https://arxiv.org/abs/2106.08714. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2106_08714.Prerequisites
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Numerical Stability of Tangent and Adjoint Systems of Linear Equations

This module formalizes Section 3.1 ("Systems of Linear Equations", lines 307–375) of Uwe Naumann,
*Numerical Stability of Tangents and Adjoints of Implicit Functions* (`arXiv:2106.08714`, v1),
covering:
- Tangent linear systems `A · ẋ_b = ḃ` (Eq. `(3.5)`) and `A · ẋ_A = -Ȧ · x`
  (Eq. `(3.6)`), and total tangent `ẋ = ẋ_A + ẋ_b`, with existence and uniqueness.
- Condition-number error propagation for the tangent linear system (Eq. `(3.7)`), showing
  `relErrorNorm ẋ_A Δẋ_A ≤ κ₂(A) * κ₂(Ȧ) * relErrorNorm x Δx` for error-free `A`, `Ȧ`, `ḃ`
  (plus general normed-space and arbitrary submultiplicative-norm versions via
  `ContinuousLinearEquiv` and `Seminorm`/`AlgebraNorm`, an unconditional scale-ratio bound for
  arbitrary `ḃ`, a `Fin 1` counterexample for `ḃ ≠ 0`, and an explicit `Fin 2` sharpness
  construction attaining equality for all `σA, σAdot > 1`).
- Adjoint linear systems `Aᵀ · b̄ = x̄` (Eq. `(3.8)`) and `Ā = -b̄ · xᵀ`
  (Eq. `(3.9)`), establishing general sensitivity of `b̄` (both in `κ₂` and for arbitrary
  submultiplicative norms) and proving unconditional numerical stability
  `relErrorNorm Ā ΔĀ = relErrorNorm x Δx` (amplification factor `1`, independent of `κ(A)`, for
  `L²` and any outer-product-compatible norm), illustrated on an ill-conditioned `Fin 2` matrix.

## Main declarations

- `Papers.arxiv_2106_08714.linSysTangentRHS`, `Papers.arxiv_2106_08714.linSysTangentMat`,
  `Papers.arxiv_2106_08714.linSysTangent`, `Papers.arxiv_2106_08714.linSysTangentRHS_spec`,
  `Papers.arxiv_2106_08714.linSysTangentMat_spec`, `Papers.arxiv_2106_08714.linSysTangent_spec`,
  `Papers.arxiv_2106_08714.linSysTangent_unique`.
- `Papers.arxiv_2106_08714.cle_linSysTangentRHS_relErrorNorm_le`,
  `Papers.arxiv_2106_08714.cle_linSysTangentMat_relErrorNorm_le`,
  `Papers.arxiv_2106_08714.linSysTangentRHS_relErrorWith_le`,
  `Papers.arxiv_2106_08714.linSysTangentMat_relErrorWith_le`,
  `Papers.arxiv_2106_08714.linSysTangent_relErrorWith_le`,
  `Papers.arxiv_2106_08714.linSysTangent_relErrorWith_le_of_bdot_eq_zero`,
  `Papers.arxiv_2106_08714.linSysTangentRHS_relErrorNorm_le`,
  `Papers.arxiv_2106_08714.linSysTangentMat_rhs_relErrorNorm_le`,
  `Papers.arxiv_2106_08714.linSysTangentMat_relErrorNorm_le`,
  `Papers.arxiv_2106_08714.linSysTangent_relErrorNorm_le`,
  `Papers.arxiv_2106_08714.linSysTangent_relErrorNorm_le_of_bdot_eq_zero`,
  `Papers.arxiv_2106_08714.erratum_linSysTangent_bdot_ne_zero_counterexample`,
  `Papers.arxiv_2106_08714.linSysTangentMat_relErrorNorm_sharp_fin_two`.
- `Papers.arxiv_2106_08714.linSysAdjointRHS`, `Papers.arxiv_2106_08714.linSysAdjointMat`,
  `Papers.arxiv_2106_08714.linSysAdjointRHS_spec`,
  `Papers.arxiv_2106_08714.linSysAdjointRHS_relErrorWith_le`,
  `Papers.arxiv_2106_08714.linSysAdjointRHS_relErrorWith_le_of_transpose`,
  `Papers.arxiv_2106_08714.linSysAdjointRHS_relErrorNorm_le`,
  `Papers.arxiv_2106_08714.linSysAdjointMat_sub_eq`,
  `Papers.arxiv_2106_08714.linSysAdjointMat_unconditional_stability_of_outerNorm`,
  `Papers.arxiv_2106_08714.linSysAdjointMat_unconditional_stability`,
  `Papers.arxiv_2106_08714.linSysAdjointMat_illConditioned_fin_two`.

## Source correspondence

- `paper.tex` (`arXiv:2106.08714`, v1), Section 3.1:
  - Equations `(3.4)`, `(3.5)`, `(3.6)` (lines 311–322):
    `linSysTangentRHS`, `linSysTangentMat`, `linSysTangent`, `linSysTangentRHS_spec`,
    `linSysTangentMat_spec`, `linSysTangent_spec`, `linSysTangent_unique`.
  - Tangent error analysis and Equation `(3.7)` (lines 323–353):
    `cle_linSysTangentRHS_relErrorNorm_le`, `cle_linSysTangentMat_relErrorNorm_le`,
    `linSysTangentRHS_relErrorWith_le`, `linSysTangentMat_relErrorWith_le`,
    `linSysTangent_relErrorWith_le`, `linSysTangent_relErrorWith_le_of_bdot_eq_zero`,
    `linSysTangentRHS_relErrorNorm_le`, `linSysTangentRHS_delta_eq_zero`,
    `linSysTangent_sub_eq_mat_sub`, `linSysTangentMat_sub_eq`,
    `linSysTangentMat_rhs_relErrorNorm_le`, `linSysTangentMat_relErrorNorm_le_rhs`,
    `linSysTangentMat_relErrorNorm_le`, `linSysTangent_relErrorNorm_le`,
    `linSysTangent_relErrorNorm_le_of_bdot_eq_zero`,
    `erratum_linSysTangent_bdot_ne_zero_counterexample`,
    `linSysTangentMat_relErrorNorm_sharp_fin_two`.
  - Equations `(3.8)`, `(3.9)` and adjoint stability (lines 355–375):
    `linSysAdjointRHS`, `linSysAdjointMat`, `linSysAdjointRHS_spec`,
    `linSysAdjointRHS_relErrorWith_le`, `linSysAdjointRHS_relErrorWith_le_of_transpose`,
    `linSysAdjointRHS_relErrorNorm_le`, `linSysAdjointMat_sub_eq`,
    `linSysAdjointMat_unconditional_stability_of_outerNorm`,
    `linSysAdjointMat_unconditional_stability`, `linSysAdjointMat_illConditioned_fin_two`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2106_08714

/-! ### Section 3.1.1: Tangent linear system (Eqs. `(3.4)`, `(3.5)`, `(3.6)`) -/

section TangentLinearSystem

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Right-hand-side tangent component `ẋ_b = A⁻¹ · ḃ` solving `A · ẋ_b = ḃ`
(Eq. `(3.5)`). -/
noncomputable def linSysTangentRHS (A : Matrix n n ℝ) (bdot : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ n :=
  A⁻¹.toEuclideanLin bdot

/-- Definitional unfolding of `linSysTangentRHS`. -/
theorem linSysTangentRHS_def (A : Matrix n n ℝ) (bdot : EuclideanSpace ℝ n) :
    linSysTangentRHS A bdot = A⁻¹.toEuclideanLin bdot := by
  unfold linSysTangentRHS; rfl

/-- Coordinatewise entry formula for `linSysTangentRHS`. -/
@[simp, grind =] theorem linSysTangentRHS_apply (A : Matrix n n ℝ) (bdot : EuclideanSpace ℝ n)
    (i : n) : (linSysTangentRHS A bdot).ofLp i = (A⁻¹ *ᵥ bdot.ofLp) i := by
  unfold linSysTangentRHS; rfl

/-- Zero right-hand-side tangent yields `linSysTangentRHS A 0 = 0`. -/
@[simp, grind =] theorem linSysTangentRHS_zero_right (A : Matrix n n ℝ) :
    linSysTangentRHS A 0 = 0 := by
  rw [linSysTangentRHS_def, map_zero]

/-- Additivity of `linSysTangentRHS` in the right-hand-side tangent `bdot`. -/
theorem linSysTangentRHS_add_right (A : Matrix n n ℝ) (bdot₁ bdot₂ : EuclideanSpace ℝ n) :
    linSysTangentRHS A (bdot₁ + bdot₂) = linSysTangentRHS A bdot₁ + linSysTangentRHS A bdot₂ := by
  rw [linSysTangentRHS_def, linSysTangentRHS_def, linSysTangentRHS_def, map_add]

/-- Subtracting two right-hand-side tangents in `linSysTangentRHS`. -/
theorem linSysTangentRHS_sub_right (A : Matrix n n ℝ) (bdot₁ bdot₂ : EuclideanSpace ℝ n) :
    linSysTangentRHS A (bdot₁ - bdot₂) = linSysTangentRHS A bdot₁ - linSysTangentRHS A bdot₂ := by
  rw [linSysTangentRHS_def, linSysTangentRHS_def, linSysTangentRHS_def, map_sub]

/-- Scalar homogeneity of `linSysTangentRHS` in `bdot`. -/
theorem linSysTangentRHS_smul_right (A : Matrix n n ℝ) (c : ℝ) (bdot : EuclideanSpace ℝ n) :
    linSysTangentRHS A (c • bdot) = c • linSysTangentRHS A bdot := by
  rw [linSysTangentRHS_def, linSysTangentRHS_def, map_smul]

/-- Matrix-perturbation tangent component `ẋ_A = A⁻¹ · (-Ȧ · x)` solving `A · ẋ_A = -Ȧ · x`
(Eq. `(3.6)`). -/
noncomputable def linSysTangentMat (A Adot : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ n :=
  A⁻¹.toEuclideanLin (-(Adot.toEuclideanLin x))

/-- Definitional unfolding of `linSysTangentMat`. -/
theorem linSysTangentMat_def (A Adot : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    linSysTangentMat A Adot x = A⁻¹.toEuclideanLin (-(Adot.toEuclideanLin x)) := by
  unfold linSysTangentMat; rfl

/-- Coordinatewise entry formula for `linSysTangentMat`. -/
@[simp, grind =] theorem linSysTangentMat_apply (A Adot : Matrix n n ℝ) (x : EuclideanSpace ℝ n)
    (i : n) : (linSysTangentMat A Adot x).ofLp i = -(A⁻¹ *ᵥ (Adot *ᵥ x.ofLp)) i := by
  unfold linSysTangentMat
  simp [Matrix.toLpLin_apply, Matrix.mulVec_neg]

/-- Zero primal state `x = 0` yields `linSysTangentMat A Adot 0 = 0`. -/
@[simp, grind =] theorem linSysTangentMat_zero_right (A Adot : Matrix n n ℝ) :
    linSysTangentMat A Adot 0 = 0 := by
  rw [linSysTangentMat_def, map_zero, neg_zero, map_zero]

/-- Zero matrix tangent `Adot = 0` yields `linSysTangentMat A 0 x = 0`. -/
@[simp, grind =] theorem linSysTangentMat_zero_mat (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    linSysTangentMat A 0 x = 0 := by
  rw [linSysTangentMat_def, map_zero, LinearMap.zero_apply, neg_zero, map_zero]

/-- Additivity of `linSysTangentMat` in the primal solution `x`. -/
theorem linSysTangentMat_add_right (A Adot : Matrix n n ℝ) (x₁ x₂ : EuclideanSpace ℝ n) :
    linSysTangentMat A Adot (x₁ + x₂) =
      linSysTangentMat A Adot x₁ + linSysTangentMat A Adot x₂ := by
  rw [linSysTangentMat_def, linSysTangentMat_def, linSysTangentMat_def, map_add, neg_add, map_add]

/-- Subtracting two primal vectors in `linSysTangentMat`. -/
theorem linSysTangentMat_sub_right (A Adot : Matrix n n ℝ) (x₁ x₂ : EuclideanSpace ℝ n) :
    linSysTangentMat A Adot (x₁ - x₂) =
      linSysTangentMat A Adot x₁ - linSysTangentMat A Adot x₂ := by
  rw [linSysTangentMat_def, linSysTangentMat_def, linSysTangentMat_def, map_sub, neg_sub,
    sub_eq_add_neg, map_add, map_neg, map_neg]
  abel

/-- Total tangent `ẋ = ẋ_A + ẋ_b` of the linear system `A · x = b`. -/
noncomputable def linSysTangent (A Adot : Matrix n n ℝ) (x bdot : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ n :=
  linSysTangentMat A Adot x + linSysTangentRHS A bdot

/-- Definitional unfolding of `linSysTangent`. -/
theorem linSysTangent_def (A Adot : Matrix n n ℝ) (x bdot : EuclideanSpace ℝ n) :
    linSysTangent A Adot x bdot = linSysTangentMat A Adot x + linSysTangentRHS A bdot := by
  unfold linSysTangent; rfl

/-- Coordinatewise entry formula for `linSysTangent`. -/
@[simp, grind =] theorem linSysTangent_apply (A Adot : Matrix n n ℝ) (x bdot : EuclideanSpace ℝ n)
    (i : n) :
    (linSysTangent A Adot x bdot).ofLp i =
      -(A⁻¹ *ᵥ (Adot *ᵥ x.ofLp)) i + (A⁻¹ *ᵥ bdot.ofLp) i := by
  rw [linSysTangent_def, PiLp.add_apply, linSysTangentMat_apply, linSysTangentRHS_apply]

/-- When `bdot = 0`, the total tangent reduces to `linSysTangentMat A Adot x`. -/
@[simp, grind =] theorem linSysTangent_eq_of_bdot_eq_zero (A Adot : Matrix n n ℝ)
    (x : EuclideanSpace ℝ n) : linSysTangent A Adot x 0 = linSysTangentMat A Adot x := by
  rw [linSysTangent_def, linSysTangentRHS_zero_right, add_zero]

/-- When `Adot = 0`, the total tangent reduces to `linSysTangentRHS A bdot`. -/
@[simp, grind =] theorem linSysTangent_eq_of_Adot_eq_zero (A : Matrix n n ℝ)
    (x bdot : EuclideanSpace ℝ n) : linSysTangent A 0 x bdot = linSysTangentRHS A bdot := by
  rw [linSysTangent_def, linSysTangentMat_zero_mat, zero_add]

/-- Additive decomposition of tangent perturbation `Δẋ = Δẋ_A + Δẋ_b` under state error `dx`
and right-hand-side tangent error `dbdot`. -/
theorem linSysTangent_add_perturbation (A Adot : Matrix n n ℝ)
    (x dx bdot dbdot : EuclideanSpace ℝ n) :
    linSysTangent A Adot (x + dx) (bdot + dbdot) - linSysTangent A Adot x bdot =
      (linSysTangentMat A Adot (x + dx) - linSysTangentMat A Adot x) +
        (linSysTangentRHS A (bdot + dbdot) - linSysTangentRHS A bdot) := by
  rw [linSysTangent_def, linSysTangent_def]
  abel

/-- For nonsingular `A`, `linSysTangentRHS A bdot` solves `A · ẋ_b = ḃ` (Eq. `(3.5)`). -/
theorem linSysTangentRHS_spec {A : Matrix n n ℝ} (hdet : A.det ≠ 0) (bdot : EuclideanSpace ℝ n) :
    A.toEuclideanLin (linSysTangentRHS A bdot) = bdot := by
  rw [linSysTangentRHS_def]
  simpa only [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_symm_apply] using
    (A.toEuclideanCLE hdet).apply_symm_apply bdot

/-- Uniqueness of the solution `ẋ_b` to `A · ẋ_b = ḃ` when `A.det ≠ 0`. -/
theorem linSysTangentRHS_unique {A : Matrix n n ℝ} (hdet : A.det ≠ 0)
    {xdot_b bdot : EuclideanSpace ℝ n} (h : A.toEuclideanLin xdot_b = bdot) :
    xdot_b = linSysTangentRHS A bdot := by
  apply (A.toEuclideanCLE hdet).injective
  rw [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_apply, h, linSysTangentRHS_spec hdet]

/-- For nonsingular `A`, `linSysTangentMat A Adot x` solves `A · ẋ_A = -Ȧ · x`
(Eq. `(3.6)`). -/
theorem linSysTangentMat_spec {A : Matrix n n ℝ} (hdet : A.det ≠ 0) (Adot : Matrix n n ℝ)
    (x : EuclideanSpace ℝ n) :
    A.toEuclideanLin (linSysTangentMat A Adot x) = -(Adot.toEuclideanLin x) := by
  rw [linSysTangentMat_def]
  simpa only [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_symm_apply] using
    (A.toEuclideanCLE hdet).apply_symm_apply (-(Adot.toEuclideanLin x))

/-- Uniqueness of the solution `ẋ_A` to `A · ẋ_A = -Ȧ · x` when `A.det ≠ 0`. -/
theorem linSysTangentMat_unique {A : Matrix n n ℝ} (hdet : A.det ≠ 0) (Adot : Matrix n n ℝ)
    {x xdot_A : EuclideanSpace ℝ n} (h : A.toEuclideanLin xdot_A = -(Adot.toEuclideanLin x)) :
    xdot_A = linSysTangentMat A Adot x := by
  apply (A.toEuclideanCLE hdet).injective
  rw [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_apply, h, linSysTangentMat_spec hdet]

/-- For nonsingular `A`, the total tangent `ẋ = ẋ_A + ẋ_b` solves the differentiated linear
system `A · ẋ = ḃ - Ȧ · x` (`A · ẋ + Ȧ · x = ḃ`). -/
theorem linSysTangent_spec {A : Matrix n n ℝ} (hdet : A.det ≠ 0) (Adot : Matrix n n ℝ)
    (x bdot : EuclideanSpace ℝ n) :
    A.toEuclideanLin (linSysTangent A Adot x bdot) = bdot - Adot.toEuclideanLin x := by
  rw [linSysTangent_def, map_add, linSysTangentMat_spec hdet, linSysTangentRHS_spec hdet]
  abel

/-- Uniqueness of the total tangent `ẋ` solving `A · ẋ = ḃ - Ȧ · x` when `A.det ≠ 0`. -/
theorem linSysTangent_unique {A : Matrix n n ℝ} (hdet : A.det ≠ 0) (Adot : Matrix n n ℝ)
    {x xdot bdot : EuclideanSpace ℝ n} (h : A.toEuclideanLin xdot = bdot - Adot.toEuclideanLin x) :
    xdot = linSysTangent A Adot x bdot := by
  apply (A.toEuclideanCLE hdet).injective
  rw [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_apply, h, linSysTangent_spec hdet]

end TangentLinearSystem

/-! ### Section 3.1.2: Tangent linear system error analysis and conditioning bound
(Eq. `(3.7)`, lines 323–353) -/

section TangentStability

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- General first-order relative error bound for `A · ẋ_b = ḃ` (Eq. `(3.5)`) under
perturbations `(dA, dbdot)` (line 330 of `paper.tex`). -/
theorem linSysTangentRHS_relErrorNorm_le {A : Matrix n n ℝ} (hA : IsUnit A) (dA : Matrix n n ℝ)
    {bdot : EuclideanSpace ℝ n} (hbdot : bdot ≠ 0) (dbdot : EuclideanSpace ℝ n) :
    relErrorNorm (linSysTangentRHS A bdot)
        (A⁻¹.toEuclideanLin (dbdot - dA.toEuclideanLin (linSysTangentRHS A bdot))) ≤
      A.l2CondNumber * (relErrorNorm bdot dbdot + relErrorNorm A dA) := by
  have hdet : A.det ≠ 0 := isUnit_iff_ne_zero.mp (A.isUnit_iff_isUnit_det.mp hA)
  have hspec : A.toEuclideanLin (linSysTangentRHS A bdot) = bdot :=
    linSysTangentRHS_spec hdet bdot
  have hne : linSysTangentRHS A bdot ≠ 0 := fun h0 ↦ hbdot (by rw [← hspec, h0, map_zero])
  exact linSolve_relErrorNorm_le_l2CondNumber hA dA hspec hne dbdot

/-- Independence of `ẋ_b` from `x` implies `Δẋ_b = 0` when `A` and `ḃ` are error-free. -/
theorem linSysTangentRHS_delta_eq_zero (A : Matrix n n ℝ) (bdot : EuclideanSpace ℝ n) :
    linSysTangentRHS A bdot - linSysTangentRHS A bdot = 0 :=
  sub_self _

/-- For error-free `A` and `ḃ`, a primal perturbation `x ↦ x + dx` shifts `ẋ` solely by the
perturbation in `ẋ_A`: `Δẋ = Δẋ_A` (line 335 of `paper.tex`). -/
theorem linSysTangent_sub_eq_mat_sub (A Adot : Matrix n n ℝ) (x dx bdot : EuclideanSpace ℝ n) :
    linSysTangent A Adot (x + dx) bdot - linSysTangent A Adot x bdot =
      linSysTangentMat A Adot (x + dx) - linSysTangentMat A Adot x := by
  rw [linSysTangent_def, linSysTangent_def]
  abel

/-- Linearity of `linSysTangentMat` in `x` yields `Δẋ_A = linSysTangentMat A Adot dx`. -/
theorem linSysTangentMat_sub_eq (A Adot : Matrix n n ℝ) (x dx : EuclideanSpace ℝ n) :
    linSysTangentMat A Adot (x + dx) - linSysTangentMat A Adot x =
      linSysTangentMat A Adot dx := by
  rw [linSysTangentMat_add_right, add_sub_cancel_left]

/-- Combined perturbation identity `Δẋ = linSysTangentMat A Adot dx` for error-free `A`, `Ȧ`,
`ḃ`. -/
theorem linSysTangent_sub_eq (A Adot : Matrix n n ℝ) (x dx bdot : EuclideanSpace ℝ n) :
    linSysTangent A Adot (x + dx) bdot - linSysTangent A Adot x bdot =
      linSysTangentMat A Adot dx := by
  rw [linSysTangent_sub_eq_mat_sub, linSysTangentMat_sub_eq]

/-- When `ḃ = 0`, the relative error norm of `ẋ` equals the relative error norm of `ẋ_A`
(line 337 of `paper.tex`). -/
theorem linSysTangent_relErrorNorm_eq_of_bdot_eq_zero (A Adot : Matrix n n ℝ)
    (x dx : EuclideanSpace ℝ n) :
    relErrorNorm (linSysTangent A Adot x 0)
        (linSysTangent A Adot (x + dx) 0 - linSysTangent A Adot x 0) =
      relErrorNorm (linSysTangentMat A Adot x)
        (linSysTangentMat A Adot (x + dx) - linSysTangentMat A Adot x) := by
  simp only [linSysTangent_eq_of_bdot_eq_zero]

/-- Relative error bound for the intermediate right-hand side `c = -Ȧ · x` under error-free `Ȧ`:
`relErrorNorm (-Ȧ · x) (-Ȧ · dx) ≤ κ₂(Ȧ) * relErrorNorm x dx` (line 341 of `paper.tex`). -/
theorem linSysTangentMat_rhs_relErrorNorm_le {Adot : Matrix n n ℝ} (hAdot : IsUnit Adot)
    {x : EuclideanSpace ℝ n} (hx : x ≠ 0) (dx : EuclideanSpace ℝ n) :
    relErrorNorm (-(Adot.toEuclideanLin x)) (-(Adot.toEuclideanLin dx)) ≤
      Adot.l2CondNumber * relErrorNorm x dx := by
  have hmv := matVec_relErrorNorm_le_l2CondNumber hAdot.neg (0 : Matrix n n ℝ) hx dx
  have hneg_eq : (-Adot).toEuclideanLin x = -(Adot.toEuclideanLin x) := by
    rw [map_neg, LinearMap.neg_apply]
  have hneg_dx : (0 : Matrix n n ℝ).toEuclideanLin x + (-Adot).toEuclideanLin dx =
      -(Adot.toEuclideanLin dx) := by
    rw [map_zero, LinearMap.zero_apply, zero_add, map_neg, LinearMap.neg_apply]
  have hcond_neg : (-Adot).l2CondNumber = Adot.l2CondNumber := by
    rw [← neg_one_smul ℝ Adot]
    exact Matrix.l2CondNumber_smul_of_ne_zero Adot (neg_ne_zero.mpr one_ne_zero)
  rw [hneg_eq, hneg_dx, hcond_neg, relErrorNorm_zero_right, zero_add] at hmv
  exact hmv

/-- Intermediate step from `A · ẋ_A = c` with `c = -Ȧ · x`:
`relErrorNorm ẋ_A Δẋ_A ≤ κ₂(A) * relErrorNorm (-Ȧ · x) (-Ȧ · dx)` (line 346 of `paper.tex`). -/
theorem linSysTangentMat_relErrorNorm_le_rhs {A Adot : Matrix n n ℝ} (hA : IsUnit A)
    (hAdot : IsUnit Adot) {x : EuclideanSpace ℝ n} (hx : x ≠ 0) (dx : EuclideanSpace ℝ n) :
    relErrorNorm (linSysTangentMat A Adot x)
        (linSysTangentMat A Adot (x + dx) - linSysTangentMat A Adot x) ≤
      A.l2CondNumber * relErrorNorm (-(Adot.toEuclideanLin x)) (-(Adot.toEuclideanLin dx)) := by
  have hdetA : A.det ≠ 0 := isUnit_iff_ne_zero.mp (A.isUnit_iff_isUnit_det.mp hA)
  have hdetAdot : Adot.det ≠ 0 := isUnit_iff_ne_zero.mp (Adot.isUnit_iff_isUnit_det.mp hAdot)
  have hspec : A.toEuclideanLin (linSysTangentMat A Adot x) = -(Adot.toEuclideanLin x) :=
    linSysTangentMat_spec hdetA Adot x
  have hc_ne : -(Adot.toEuclideanLin x) ≠ 0 := by
    intro h0
    have hAdotx : Adot.toEuclideanLin x = 0 := neg_eq_zero.mp h0
    have hcle : (Adot.toEuclideanCLE hdetAdot) x = 0 := by
      simpa [Matrix.toEuclideanCLE_apply] using hAdotx
    exact hx ((Adot.toEuclideanCLE hdetAdot).injective (hcle.trans (map_zero _).symm))
  have hxA_ne : linSysTangentMat A Adot x ≠ 0 :=
    fun h0 ↦ hc_ne (by rw [← hspec, h0, map_zero])
  have hls := linSolve_relErrorNorm_le_l2CondNumber hA (0 : Matrix n n ℝ) hspec hxA_ne
    (-(Adot.toEuclideanLin dx))
  have hdelta :
      A⁻¹.toEuclideanLin
          (-(Adot.toEuclideanLin dx) -
            (0 : Matrix n n ℝ).toEuclideanLin (linSysTangentMat A Adot x)) =
        linSysTangentMat A Adot (x + dx) - linSysTangentMat A Adot x := by
    rw [linSysTangentMat_sub_eq, map_zero, LinearMap.zero_apply, sub_zero, linSysTangentMat_def]
  rw [hdelta, relErrorNorm_zero_right, add_zero] at hls
  exact hls

/-- General normed-space relative error bound for `A · ẋ_b = ḃ` (Eq. `(3.5)`) under
perturbations `(dA, dbdot)`. -/
theorem cle_linSysTangentRHS_relErrorNorm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E ≃L[ℝ] E) (dA : E →L[ℝ] E) {bdot : E} (hbdot : bdot ≠ 0) (dbdot : E) :
    relErrorNorm (A.symm bdot) (A.symm (dbdot - dA (A.symm bdot))) ≤
      (‖(A : E →L[ℝ] E)‖ * ‖(A.symm : E →L[ℝ] E)‖) *
        (relErrorNorm bdot dbdot + relErrorNorm (A : E →L[ℝ] E) dA) := by
  have hne : A.symm bdot ≠ 0 := fun h0 ↦ hbdot (by simpa using congrArg A h0)
  simpa using cle_symm_apply_relErrorNorm_le A dA hne dbdot

/-- General normed-space condition-number product bound (Eq. `(3.7)`) for the tangent linear
system `A · ẋ_A = -Ȧ · x` (`A, Adot : E ≃L[ℝ] E` on any normed space `E`). -/
theorem cle_linSysTangentMat_relErrorNorm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A Adot : E ≃L[ℝ] E) {x : E} (hx : x ≠ 0) (dx : E) :
    relErrorNorm (A.symm (-(Adot x))) (A.symm (-(Adot (x + dx))) - A.symm (-(Adot x))) ≤
      (‖(A : E →L[ℝ] E)‖ * ‖(A.symm : E →L[ℝ] E)‖) *
        (‖(Adot : E →L[ℝ] E)‖ * ‖(Adot.symm : E →L[ℝ] E)‖) *
        relErrorNorm x dx := by
  have hc_ne : -(Adot x) ≠ 0 := neg_ne_zero.mpr (by simpa using Adot.injective.ne hx)
  have hxA_ne : A.symm (-(Adot x)) ≠ 0 := fun h0 ↦ hc_ne (by simpa using congrArg A h0)
  have hls := cle_symm_apply_relErrorNorm_le A (0 : E →L[ℝ] E) hxA_ne (-(Adot dx))
  have hdelta : A.symm (-(Adot dx) - (0 : E →L[ℝ] E) (A.symm (-(Adot x)))) =
      A.symm (-(Adot (x + dx))) - A.symm (-(Adot x)) := by
    simp [map_add, map_neg]
  rw [hdelta, A.apply_symm_apply, relErrorNorm_zero_right, add_zero] at hls
  have hmv := cle_apply_relErrorNorm_le Adot (0 : E →L[ℝ] E) hx dx
  simp only [zero_apply, zero_add, relErrorNorm_zero_right] at hmv
  have hrhs : relErrorNorm (-(Adot x)) (-(Adot dx)) ≤
      (‖(Adot : E →L[ℝ] E)‖ * ‖(Adot.symm : E →L[ℝ] E)‖) * relErrorNorm x dx := by
    simpa only [relErrorNorm_def, norm_neg] using hmv
  calc
    relErrorNorm (A.symm (-(Adot x))) (A.symm (-(Adot (x + dx))) - A.symm (-(Adot x))) ≤
      (‖(A : E →L[ℝ] E)‖ * ‖(A.symm : E →L[ℝ] E)‖) *
        relErrorNorm (-(Adot x)) (-(Adot dx)) := hls
    _ ≤ (‖(A : E →L[ℝ] E)‖ * ‖(A.symm : E →L[ℝ] E)‖) *
          ((‖(Adot : E →L[ℝ] E)‖ * ‖(Adot.symm : E →L[ℝ] E)‖) * relErrorNorm x dx) :=
      mul_le_mul_of_nonneg_left hrhs (by positivity)
    _ = (‖(A : E →L[ℝ] E)‖ * ‖(A.symm : E →L[ℝ] E)‖) *
          (‖(Adot : E →L[ℝ] E)‖ * ‖(Adot.symm : E →L[ℝ] E)‖) * relErrorNorm x dx := by ring

/-- Arbitrary submultiplicative-norm first-order relative error bound for `A · ẋ_b = ḃ`
(Eq. `(3.5)`) under perturbations `(dA, dbdot)`:
`relErrorWith ν ẋ_b Δẋ_b ≤ condWith μ A * (relErrorWith μ A dA + relErrorWith ν ḃ dḃ)`. -/
theorem linSysTangentRHS_relErrorWith_le
    (ν : Seminorm ℝ (EuclideanSpace ℝ n)) (μ : AlgebraNorm ℝ (Matrix n n ℝ))
    (hν : ∀ v, ν v = 0 → v = 0)
    (hcompat : ∀ (M : Matrix n n ℝ) (v : EuclideanSpace ℝ n), ν (M.toEuclideanLin v) ≤ μ M * ν v)
    {A : Matrix n n ℝ} (hA : IsUnit A) (dA : Matrix n n ℝ)
    {bdot : EuclideanSpace ℝ n} (hbdot : bdot ≠ 0) (dbdot : EuclideanSpace ℝ n) :
    relErrorWith ν (linSysTangentRHS A bdot)
        (A⁻¹.toEuclideanLin (dbdot - dA.toEuclideanLin (linSysTangentRHS A bdot))) ≤
      condWith μ A * (relErrorWith μ.toSeminorm A dA + relErrorWith ν bdot dbdot) := by
  have hdet : A.det ≠ 0 := isUnit_iff_ne_zero.mp (A.isUnit_iff_isUnit_det.mp hA)
  have hspec : A.toEuclideanLin (linSysTangentRHS A bdot) = bdot :=
    linSysTangentRHS_spec hdet bdot
  have hx_ne : linSysTangentRHS A bdot ≠ 0 :=
    fun h0 ↦ hbdot (by rw [← hspec, h0, map_zero])
  let ν' : Seminorm ℝ (n → ℝ) := ν.comp (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap
  have hν' : ∀ v, ν' v = 0 → v = 0 := fun v hv ↦ by
    have h0 := hν (WithLp.toLp 2 v) hv
    exact congrArg WithLp.ofLp h0
  have hcompat' : ∀ (M : Matrix n n ℝ) (v : n → ℝ), ν' (M *ᵥ v) ≤ μ M * ν' v :=
    fun M v ↦ hcompat M (WithLp.toLp 2 v)
  have hAx_eq : A *ᵥ (linSysTangentRHS A bdot).ofLp = bdot.ofLp := congrArg WithLp.ofLp hspec
  have hx_ofLp : (linSysTangentRHS A bdot).ofLp ≠ 0 := fun h0 ↦
    hx_ne (WithLp.ofLp_injective 2 h0)
  have hls := linSolve_relErrorWith_le ν' μ hν' hcompat' hA dA hAx_eq hx_ofLp dbdot.ofLp
  have hdelta : A⁻¹ *ᵥ (dbdot.ofLp - dA *ᵥ (linSysTangentRHS A bdot).ofLp) =
      (A⁻¹.toEuclideanLin (dbdot - dA.toEuclideanLin (linSysTangentRHS A bdot))).ofLp := rfl
  have hν'_eq : ∀ u : EuclideanSpace ℝ n, ν' u.ofLp = ν u := fun _ ↦ rfl
  rw [relErrorWith_def, relErrorWith_def, relErrorWith_def, hdelta, hν'_eq, hν'_eq, hν'_eq,
    hν'_eq] at hls
  rw [relErrorWith_def, relErrorWith_def, relErrorWith_def, add_comm]
  exact hls

/-- Arbitrary submultiplicative-norm error bound (Eq. `(3.7)`) for `A · ẋ_A = -Ȧ · x`:
`relErrorWith ν ẋ_A Δẋ_A ≤ condWith μ A * condWith μ Ȧ * relErrorWith ν x Δx`. -/
theorem linSysTangentMat_relErrorWith_le
    (ν : Seminorm ℝ (EuclideanSpace ℝ n)) (μ : AlgebraNorm ℝ (Matrix n n ℝ))
    (hν : ∀ v, ν v = 0 → v = 0)
    (hcompat : ∀ (M : Matrix n n ℝ) (v : EuclideanSpace ℝ n), ν (M.toEuclideanLin v) ≤ μ M * ν v)
    {A Adot : Matrix n n ℝ} (hA : IsUnit A) (hAdot : IsUnit Adot)
    {x : EuclideanSpace ℝ n} (hx : x ≠ 0) (dx : EuclideanSpace ℝ n) :
    relErrorWith ν (linSysTangentMat A Adot x)
        (linSysTangentMat A Adot (x + dx) - linSysTangentMat A Adot x) ≤
      condWith μ A * condWith μ Adot * relErrorWith ν x dx := by
  have hdetA : A.det ≠ 0 := isUnit_iff_ne_zero.mp (A.isUnit_iff_isUnit_det.mp hA)
  have hdetAdot : Adot.det ≠ 0 := isUnit_iff_ne_zero.mp (Adot.isUnit_iff_isUnit_det.mp hAdot)
  let ν' : Seminorm ℝ (n → ℝ) := ν.comp (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap
  have hν' : ∀ v, ν' v = 0 → v = 0 := fun v hv ↦ by
    have h0 := hν (WithLp.toLp 2 v) hv
    exact congrArg WithLp.ofLp h0
  have hcompat' : ∀ (M : Matrix n n ℝ) (v : n → ℝ), ν' (M *ᵥ v) ≤ μ M * ν' v := by
    intro M v
    exact hcompat M (WithLp.toLp 2 v)
  have hcx : -(Adot.toEuclideanLin x) ≠ 0 := by
    intro h0
    have hAdotx : Adot.toEuclideanLin x = 0 := neg_eq_zero.mp h0
    have hcle : (Adot.toEuclideanCLE hdetAdot) x = 0 := by
      simpa [Matrix.toEuclideanCLE_apply] using hAdotx
    exact hx ((Adot.toEuclideanCLE hdetAdot).injective (hcle.trans (map_zero _).symm))
  have hxA_ne : linSysTangentMat A Adot x ≠ 0 := by
    intro h0
    have hspec := linSysTangentMat_spec hdetA Adot x
    rw [h0, map_zero] at hspec
    exact hcx hspec.symm
  have hxA_ofLp : (linSysTangentMat A Adot x).ofLp ≠ 0 := fun h0 ↦
    hxA_ne (WithLp.ofLp_injective 2 h0)
  have hx_ofLp : x.ofLp ≠ 0 := fun h0 ↦ hx (WithLp.ofLp_injective 2 h0)
  have hAx_eq : A *ᵥ (linSysTangentMat A Adot x).ofLp = (-(Adot.toEuclideanLin x)).ofLp := by
    have hspec := linSysTangentMat_spec hdetA Adot x
    exact congrArg WithLp.ofLp hspec
  have hls := linSolve_relErrorWith_le ν' μ hν' hcompat' hA 0 hAx_eq hxA_ofLp
    (-(Adot.toEuclideanLin dx)).ofLp
  have hdelta_ofLp :
      A⁻¹ *ᵥ ((-(Adot.toEuclideanLin dx)).ofLp - 0 *ᵥ (linSysTangentMat A Adot x).ofLp) =
        (linSysTangentMat A Adot (x + dx) - linSysTangentMat A Adot x).ofLp := by
    rw [Matrix.zero_mulVec, sub_zero, linSysTangentMat_sub_eq]
    rfl
  rw [hdelta_ofLp] at hls
  have hν'_eq : ∀ u : EuclideanSpace ℝ n, ν' u.ofLp = ν u := fun _ ↦ rfl
  have hls' : relErrorWith ν (linSysTangentMat A Adot x)
        (linSysTangentMat A Adot (x + dx) - linSysTangentMat A Adot x) ≤
      condWith μ A * relErrorWith ν (-(Adot.toEuclideanLin x)) (-(Adot.toEuclideanLin dx)) := by
    rw [relErrorWith_zero_right, add_zero, relErrorWith_def, relErrorWith_def, hν'_eq, hν'_eq,
      hν'_eq, hν'_eq] at hls
    rw [relErrorWith_def, relErrorWith_def]
    exact hls
  have hmv := matVec_relErrorWith_le ν' μ hν' hcompat' hAdot 0 hx_ofLp dx.ofLp
  have hrhs : relErrorWith ν (-(Adot.toEuclideanLin x)) (-(Adot.toEuclideanLin dx)) ≤
      condWith μ Adot * relErrorWith ν x dx := by
    have h0mul :
        (0 : Matrix n n ℝ) *ᵥ x.ofLp + Adot *ᵥ dx.ofLp = (Adot.toEuclideanLin dx).ofLp := by
      rw [Matrix.zero_mulVec, zero_add]; rfl
    have hAmul : Adot *ᵥ x.ofLp = (Adot.toEuclideanLin x).ofLp := rfl
    rw [relErrorWith_zero_right, zero_add, relErrorWith_def, relErrorWith_def, h0mul, hAmul,
      hν'_eq, hν'_eq, hν'_eq, hν'_eq] at hmv
    rw [relErrorWith_def, relErrorWith_def, map_neg_eq_map, map_neg_eq_map]
    exact hmv
  calc
    relErrorWith ν (linSysTangentMat A Adot x)
        (linSysTangentMat A Adot (x + dx) - linSysTangentMat A Adot x) ≤
      condWith μ A * relErrorWith ν (-(Adot.toEuclideanLin x)) (-(Adot.toEuclideanLin dx)) := hls'
    _ ≤ condWith μ A * (condWith μ Adot * relErrorWith ν x dx) :=
      mul_le_mul_of_nonneg_left hrhs (condWith_nonneg μ A)
    _ = condWith μ A * condWith μ Adot * relErrorWith ν x dx := by ring

/-- Arbitrary submultiplicative-norm unconditional relative error bound for the total linear
tangent `ẋ = linSysTangent A Adot x bdot` with arbitrary `bdot`:
`relErrorWith ν ẋ Δẋ ≤ (ν ẋ_A / ν ẋ) * condWith μ A * condWith μ Ȧ * relErrorWith ν x Δx`. -/
theorem linSysTangent_relErrorWith_le
    (ν : Seminorm ℝ (EuclideanSpace ℝ n)) (μ : AlgebraNorm ℝ (Matrix n n ℝ))
    (hν : ∀ v, ν v = 0 → v = 0)
    (hcompat : ∀ (M : Matrix n n ℝ) (v : EuclideanSpace ℝ n), ν (M.toEuclideanLin v) ≤ μ M * ν v)
    {A Adot : Matrix n n ℝ} (hA : IsUnit A) (hAdot : IsUnit Adot)
    {x : EuclideanSpace ℝ n} (hx : x ≠ 0)
    {bdot : EuclideanSpace ℝ n} (hxdot : linSysTangent A Adot x bdot ≠ 0)
    (dx : EuclideanSpace ℝ n) :
    relErrorWith ν (linSysTangent A Adot x bdot)
        (linSysTangent A Adot (x + dx) bdot - linSysTangent A Adot x bdot) ≤
      (ν (linSysTangentMat A Adot x) / ν (linSysTangent A Adot x bdot)) *
        condWith μ A * condWith μ Adot * relErrorWith ν x dx := by
  have hxdot_pos : 0 < ν (linSysTangent A Adot x bdot) :=
    lt_of_le_of_ne (apply_nonneg ν _) (fun h ↦ hxdot (hν _ h.symm))
  have hmat := linSysTangentMat_relErrorWith_le ν μ hν hcompat hA hAdot hx dx
  rw [relErrorWith_def] at hmat
  have hmul := mul_le_mul_of_nonneg_left hmat (apply_nonneg ν (linSysTangentMat A Adot x))
  have hdetA : A.det ≠ 0 := isUnit_iff_ne_zero.mp (A.isUnit_iff_isUnit_det.mp hA)
  have hdetAdot : Adot.det ≠ 0 := isUnit_iff_ne_zero.mp (Adot.isUnit_iff_isUnit_det.mp hAdot)
  have hxA_ne : linSysTangentMat A Adot x ≠ 0 := by
    intro h0
    have hspec := linSysTangentMat_spec hdetA Adot x
    rw [h0, map_zero] at hspec
    have hAdotx : Adot.toEuclideanLin x = 0 := neg_eq_zero.mp hspec.symm
    have hcle : (Adot.toEuclideanCLE hdetAdot) x = 0 := by
      simpa [Matrix.toEuclideanCLE_apply] using hAdotx
    exact hx ((Adot.toEuclideanCLE hdetAdot).injective (hcle.trans (map_zero _).symm))
  have hxA_ne_norm : ν (linSysTangentMat A Adot x) ≠ 0 := fun h ↦ hxA_ne (hν _ h)
  rw [mul_div_cancel₀ _ hxA_ne_norm] at hmul
  rw [linSysTangent_sub_eq_mat_sub, relErrorWith_def]
  have hdiv := div_le_div_of_nonneg_right hmul hxdot_pos.le
  refine hdiv.trans_eq ?_
  ring

/-- Arbitrary submultiplicative-norm condition-number bound for `linSysTangent A Adot x 0`
when `ḃ = 0`. -/
theorem linSysTangent_relErrorWith_le_of_bdot_eq_zero
    (ν : Seminorm ℝ (EuclideanSpace ℝ n)) (μ : AlgebraNorm ℝ (Matrix n n ℝ))
    (hν : ∀ v, ν v = 0 → v = 0)
    (hcompat : ∀ (M : Matrix n n ℝ) (v : EuclideanSpace ℝ n), ν (M.toEuclideanLin v) ≤ μ M * ν v)
    {A Adot : Matrix n n ℝ} (hA : IsUnit A) (hAdot : IsUnit Adot)
    {x : EuclideanSpace ℝ n} (hx : x ≠ 0) (dx : EuclideanSpace ℝ n) :
    relErrorWith ν (linSysTangent A Adot x 0)
        (linSysTangent A Adot (x + dx) 0 - linSysTangent A Adot x 0) ≤
      condWith μ A * condWith μ Adot * relErrorWith ν x dx := by
  simp only [linSysTangent_eq_of_bdot_eq_zero]
  exact linSysTangentMat_relErrorWith_le ν μ hν hcompat hA hAdot hx dx

/-- Main tangent linear system error bound (Eq. `(3.7)`, line 350 of `paper.tex`):
for nonsingular `A` and `Ȧ` and nonzero `x`,
`relErrorNorm ẋ_A Δẋ_A ≤ κ₂(A) * κ₂(Ȧ) * relErrorNorm x Δx`. -/
theorem linSysTangentMat_relErrorNorm_le {A Adot : Matrix n n ℝ} (hA : IsUnit A)
    (hAdot : IsUnit Adot) {x : EuclideanSpace ℝ n} (hx : x ≠ 0) (dx : EuclideanSpace ℝ n) :
    relErrorNorm (linSysTangentMat A Adot x)
        (linSysTangentMat A Adot (x + dx) - linSysTangentMat A Adot x) ≤
      A.l2CondNumber * Adot.l2CondNumber * relErrorNorm x dx := by
  calc
    relErrorNorm (linSysTangentMat A Adot x)
        (linSysTangentMat A Adot (x + dx) - linSysTangentMat A Adot x) ≤
      A.l2CondNumber * relErrorNorm (-(Adot.toEuclideanLin x)) (-(Adot.toEuclideanLin dx)) :=
      linSysTangentMat_relErrorNorm_le_rhs hA hAdot hx dx
    _ ≤ A.l2CondNumber * (Adot.l2CondNumber * relErrorNorm x dx) :=
      mul_le_mul_of_nonneg_left (linSysTangentMat_rhs_relErrorNorm_le hAdot hx dx)
        A.l2CondNumber_nonneg
    _ = A.l2CondNumber * Adot.l2CondNumber * relErrorNorm x dx := by ring

/-- Unconditional first-order relative error bound for the total linear tangent
`ẋ = linSysTangent A Adot x bdot` with arbitrary `bdot`:
`relErrorNorm ẋ Δẋ ≤ (‖ẋ_A‖ / ‖ẋ‖) * κ₂(A) * κ₂(Ȧ) * relErrorNorm x Δx`. -/
theorem linSysTangent_relErrorNorm_le {A Adot : Matrix n n ℝ} (hA : IsUnit A)
    (hAdot : IsUnit Adot) {x : EuclideanSpace ℝ n} (hx : x ≠ 0)
    {bdot : EuclideanSpace ℝ n} (hxdot : linSysTangent A Adot x bdot ≠ 0)
    (dx : EuclideanSpace ℝ n) :
    relErrorNorm (linSysTangent A Adot x bdot)
        (linSysTangent A Adot (x + dx) bdot - linSysTangent A Adot x bdot) ≤
      (‖linSysTangentMat A Adot x‖ / ‖linSysTangent A Adot x bdot‖) *
        A.l2CondNumber * Adot.l2CondNumber * relErrorNorm x dx := by
  have hxdot_pos : 0 < ‖linSysTangent A Adot x bdot‖ := norm_pos_iff.mpr hxdot
  have hmat := linSysTangentMat_relErrorNorm_le hA hAdot hx dx
  rw [relErrorNorm_def] at hmat
  have hmul := mul_le_mul_of_nonneg_left hmat (norm_nonneg (linSysTangentMat A Adot x))
  have hdetA : A.det ≠ 0 := isUnit_iff_ne_zero.mp (A.isUnit_iff_isUnit_det.mp hA)
  have hdetAdot : Adot.det ≠ 0 := isUnit_iff_ne_zero.mp (Adot.isUnit_iff_isUnit_det.mp hAdot)
  have hxA_ne : linSysTangentMat A Adot x ≠ 0 := by
    intro h0
    have hspec := linSysTangentMat_spec hdetA Adot x
    rw [h0, map_zero] at hspec
    have hAdotx : Adot.toEuclideanLin x = 0 := neg_eq_zero.mp hspec.symm
    have hcle : (Adot.toEuclideanCLE hdetAdot) x = 0 := by
      simpa [Matrix.toEuclideanCLE_apply] using hAdotx
    exact hx ((Adot.toEuclideanCLE hdetAdot).injective (hcle.trans (map_zero _).symm))
  have hxA_ne_norm : ‖linSysTangentMat A Adot x‖ ≠ 0 := norm_ne_zero_iff.mpr hxA_ne
  rw [mul_div_cancel₀ _ hxA_ne_norm] at hmul
  rw [linSysTangent_sub_eq_mat_sub, relErrorNorm_def]
  have hdiv := div_le_div_of_nonneg_right hmul hxdot_pos.le
  refine hdiv.trans_eq ?_
  ring

/-- When `ḃ = 0`, the total tangent `ẋ = linSysTangent A Adot x 0` satisfies the product
condition-number bound `relErrorNorm ẋ Δẋ ≤ κ₂(A) * κ₂(Ȧ) * relErrorNorm x Δx`. -/
theorem linSysTangent_relErrorNorm_le_of_bdot_eq_zero {A Adot : Matrix n n ℝ} (hA : IsUnit A)
    (hAdot : IsUnit Adot) {x : EuclideanSpace ℝ n} (hx : x ≠ 0) (dx : EuclideanSpace ℝ n) :
    relErrorNorm (linSysTangent A Adot x 0)
        (linSysTangent A Adot (x + dx) 0 - linSysTangent A Adot x 0) ≤
      A.l2CondNumber * Adot.l2CondNumber * relErrorNorm x dx := by
  rw [linSysTangent_relErrorNorm_eq_of_bdot_eq_zero]
  exact linSysTangentMat_relErrorNorm_le hA hAdot hx dx

/-- Counterexample showing that `ḃ = 0` is mathematically necessary for the `paper.tex` line 337
claim `δẋ = δẋ_A` and for the unweighted condition-number bound `‖δẋ‖ ≤ κ₂(A) * κ₂(Ȧ) * ‖δx‖`:
with `A = Ȧ = I` (`κ₂(A) = κ₂(Ȧ) = 1`), `x = (1)`, `dx = (1)`, and `ḃ = (1 + M⁻¹)` for any
`M > 1`,
`relErrorNorm ẋ Δẋ = M > 1 = relErrorNorm ẋ_A Δẋ_A = κ₂(A) * κ₂(Ȧ) * relErrorNorm x dx`. -/
theorem erratum_linSysTangent_bdot_ne_zero_counterexample {M : ℝ} (hM : 1 < M) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Adot : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let dx : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let bdot : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 + M⁻¹]
    IsUnit A ∧ IsUnit Adot ∧ A.l2CondNumber = 1 ∧ Adot.l2CondNumber = 1 ∧
      x ≠ 0 ∧ linSysTangent A Adot x bdot ≠ 0 ∧
      relErrorNorm (linSysTangent A Adot x bdot)
          (linSysTangent A Adot (x + dx) bdot - linSysTangent A Adot x bdot) ≠
        relErrorNorm (linSysTangentMat A Adot x)
          (linSysTangentMat A Adot (x + dx) - linSysTangentMat A Adot x) ∧
      A.l2CondNumber * Adot.l2CondNumber * relErrorNorm x dx <
        relErrorNorm (linSysTangent A Adot x bdot)
          (linSysTangent A Adot (x + dx) bdot - linSysTangent A Adot x bdot) := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 1) ℝ := 1
  set Adot : Matrix (Fin 1) (Fin 1) ℝ := 1
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let dx : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let bdot : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 + M⁻¹]
  have hM_pos : 0 < M := zero_lt_one.trans hM
  have hunit1 : IsUnit (1 : Matrix (Fin 1) (Fin 1) ℝ) := isUnit_one
  have hcond1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).l2CondNumber = 1 := Matrix.l2CondNumber_one
  have norm_vec1 (u : ℝ) : ‖(WithLp.toLp 2 ![u] : EuclideanSpace ℝ (Fin 1))‖ = |u| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have htan_x : linSysTangentMat A Adot x = WithLp.toLp 2 ![-1] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    simp [A, Adot, x]
  have htan_dx : linSysTangentMat A Adot dx = WithLp.toLp 2 ![-1] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    simp [A, Adot, dx]
  have hrhs_b : linSysTangentRHS A bdot = WithLp.toLp 2 ![1 + M⁻¹] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    simp [A, bdot]
  have htot : linSysTangent A Adot x bdot = WithLp.toLp 2 ![M⁻¹] := by
    rw [linSysTangent_def, htan_x, hrhs_b]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i; simp
  have hx_norm : ‖x‖ = 1 := by rw [norm_vec1]; norm_num
  have hdx_norm : ‖dx‖ = 1 := by rw [norm_vec1]; norm_num
  have htan_dx_norm : ‖linSysTangentMat A Adot dx‖ = 1 := by rw [htan_dx, norm_vec1]; norm_num
  have htot_norm : ‖linSysTangent A Adot x bdot‖ = M⁻¹ := by
    rw [htot, norm_vec1, abs_of_pos (inv_pos.mpr hM_pos)]
  have hrel_tot : relErrorNorm (linSysTangent A Adot x bdot)
      (linSysTangent A Adot (x + dx) bdot - linSysTangent A Adot x bdot) = M := by
    rw [linSysTangent_sub_eq, relErrorNorm_def, htan_dx_norm, htot_norm, one_div, inv_inv]
  have hrel_mat : relErrorNorm (linSysTangentMat A Adot x)
      (linSysTangentMat A Adot (x + dx) - linSysTangentMat A Adot x) = 1 := by
    rw [linSysTangentMat_sub_eq, relErrorNorm_def, htan_dx_norm, div_one]
  have hrel_x : relErrorNorm x dx = 1 := by rw [relErrorNorm_def, hdx_norm, div_one]
  refine ⟨hunit1, hunit1, hcond1, hcond1,
    norm_ne_zero_iff.mp (by rw [hx_norm]; norm_num),
    norm_ne_zero_iff.mp (by rw [htot_norm]; exact (inv_pos.mpr hM_pos).ne'),
    ?_, ?_⟩
  · rw [hrel_tot, hrel_mat]; exact hM.ne'
  · rw [hcond1, hrel_x, hrel_tot]; simpa using hM

/-- Sharpness of `linSysTangentMat_relErrorNorm_le` on `Fin 2`: for any `1 < σA` and `1 < σAdot`,
`A = diag(σA, 1)` and `Ȧ = diag(1, σAdot)` with `x = (1, 0)ᵀ` and `dx = (0, 1)ᵀ` attain exact
equality `relErrorNorm ẋ_A Δẋ_A = κ₂(A) * κ₂(Ȧ) * relErrorNorm x Δx = σA * σAdot`. -/
theorem linSysTangentMat_relErrorNorm_sharp_fin_two {σA σAdot : ℝ} (hσA : 1 < σA)
    (hσAdot : 1 < σAdot) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![σA, 1]
    let Adot : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, σAdot]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let dx : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    IsUnit A ∧ IsUnit Adot ∧ A.l2CondNumber = σA ∧ Adot.l2CondNumber = σAdot ∧
      x ≠ 0 ∧ dx ≠ 0 ∧
      relErrorNorm (linSysTangentMat A Adot x)
          (linSysTangentMat A Adot (x + dx) - linSysTangentMat A Adot x) =
        A.l2CondNumber * Adot.l2CondNumber * relErrorNorm x dx := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![σA, 1]
  set Adot : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, σAdot]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let dx : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hσA_pos : 0 < σA := zero_lt_one.trans hσA
  have hσAdot_pos : 0 < σAdot := zero_lt_one.trans hσAdot
  have hdetA : A.det = σA := by simp [A, Matrix.det_diagonal, Fin.prod_univ_two]
  have hdetAdot : Adot.det = σAdot := by simp [Adot, Matrix.det_diagonal, Fin.prod_univ_two]
  have hunitA : IsUnit A := A.isUnit_iff_isUnit_det.mpr (hdetA ▸ hσA_pos.ne'.isUnit)
  have hunitAdot : IsUnit Adot :=
    Adot.isUnit_iff_isUnit_det.mpr (hdetAdot ▸ hσAdot_pos.ne'.isUnit)
  have hAinv : A⁻¹ = Matrix.diagonal ![σA⁻¹, 1] := Matrix.inv_eq_right_inv <| by
    rw [show A = Matrix.diagonal ![σA, 1] from rfl, Matrix.diagonal_mul_diagonal]
    have hmul : (fun i : Fin 2 ↦ (![σA, 1] i) * (![σA⁻¹, 1] i)) = 1 := by
      funext i; fin_cases i <;> simp [mul_inv_cancel₀ hσA_pos.ne']
    rw [hmul]; rfl
  have hAdotinv : Adot⁻¹ = Matrix.diagonal ![1, σAdot⁻¹] := Matrix.inv_eq_right_inv <| by
    rw [show Adot = Matrix.diagonal ![1, σAdot] from rfl, Matrix.diagonal_mul_diagonal]
    have hmul : (fun i : Fin 2 ↦ (![1, σAdot] i) * (![1, σAdot⁻¹] i)) = 1 := by
      funext i; fin_cases i <;> simp [mul_inv_cancel₀ hσAdot_pos.ne']
    rw [hmul]; rfl
  have hnormA : ‖A‖ = σA := by
    rw [show A = Matrix.diagonal ![σA, 1] from rfl, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hσA_pos.le).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [Real.norm_eq_abs, abs_of_pos hσA_pos, hσA.le]
    · simpa [Real.norm_eq_abs, abs_of_pos hσA_pos] using norm_le_pi_norm ![σA, 1] 0
  have hnormAinv : ‖A⁻¹‖ = 1 := by
    rw [hAinv, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_)
      (by simpa using norm_le_pi_norm ![σA⁻¹, 1] 1)
    fin_cases i
    · change ‖σA⁻¹‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσA_pos)]
      exact inv_le_one_of_one_le₀ hσA.le
    · simp
  have hnormAdot : ‖Adot‖ = σAdot := by
    rw [show Adot = Matrix.diagonal ![1, σAdot] from rfl, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hσAdot_pos.le).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [Real.norm_eq_abs, abs_of_pos hσAdot_pos, hσAdot.le]
    · simpa [Real.norm_eq_abs, abs_of_pos hσAdot_pos] using norm_le_pi_norm ![1, σAdot] 1
  have hnormAdotinv : ‖Adot⁻¹‖ = 1 := by
    rw [hAdotinv, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_)
      (by simpa using norm_le_pi_norm ![1, σAdot⁻¹] 0)
    fin_cases i
    · simp
    · change ‖σAdot⁻¹‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσAdot_pos)]
      exact inv_le_one_of_one_le₀ hσAdot.le
  have hcondA : A.l2CondNumber = σA := by rw [A.l2CondNumber_def, hnormA, hnormAinv, mul_one]
  have hcondAdot : Adot.l2CondNumber = σAdot := by
    rw [Adot.l2CondNumber_def, hnormAdot, hnormAdotinv, mul_one]
  have norm_vec2 (u v : ℝ) : ‖(WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))‖ =
      Real.sqrt (u ^ 2 + v ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have htan_x : linSysTangentMat A Adot x = WithLp.toLp 2 ![-σA⁻¹, 0] := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [hAinv, Adot, x, Matrix.mulVec_diagonal]
  have htan_dx : linSysTangentMat A Adot dx = WithLp.toLp 2 ![0, -σAdot] := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [hAinv, Adot, dx, Matrix.mulVec_diagonal]
  have hx_norm : ‖x‖ = 1 := by rw [norm_vec2]; norm_num
  have hdx_norm : ‖dx‖ = 1 := by rw [norm_vec2]; norm_num
  have htan_x_norm : ‖linSysTangentMat A Adot x‖ = σA⁻¹ := by
    rw [htan_x, norm_vec2, zero_pow (by norm_num), add_zero, neg_sq,
      Real.sqrt_sq (inv_nonneg.mpr hσA_pos.le)]
  have htan_dx_norm : ‖linSysTangentMat A Adot dx‖ = σAdot := by
    rw [htan_dx, norm_vec2, zero_pow (by norm_num), zero_add, neg_sq, Real.sqrt_sq hσAdot_pos.le]
  refine ⟨hunitA, hunitAdot, hcondA, hcondAdot,
    norm_ne_zero_iff.mp (by rw [hx_norm]; norm_num),
    norm_ne_zero_iff.mp (by rw [hdx_norm]; norm_num), ?_⟩
  rw [linSysTangentMat_sub_eq, relErrorNorm_def, relErrorNorm_def, htan_x_norm, htan_dx_norm,
    hcondA, hcondAdot, hx_norm, hdx_norm, div_one, mul_one, div_inv_eq_mul, mul_comm]

end TangentStability

/-! ### Section 3.1.3: Adjoint linear system unconditional stability (Eqs. `(3.8)`,
`(3.9)`, lines 355–375) -/

section AdjointLinearSystem

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Adjoint right-hand-side vector `b̄ = (Aᵀ)⁻¹ · x̄` solving `Aᵀ · b̄ = x̄`
(Eq. `(3.8)`). -/
noncomputable def linSysAdjointRHS (A : Matrix n n ℝ) (xbar : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ n :=
  (Aᵀ)⁻¹.toEuclideanLin xbar

/-- Definitional unfolding of `linSysAdjointRHS`. -/
theorem linSysAdjointRHS_def (A : Matrix n n ℝ) (xbar : EuclideanSpace ℝ n) :
    linSysAdjointRHS A xbar = (Aᵀ)⁻¹.toEuclideanLin xbar := by
  unfold linSysAdjointRHS; rfl

/-- Coordinatewise entry formula for `linSysAdjointRHS`. -/
@[simp, grind =] theorem linSysAdjointRHS_apply (A : Matrix n n ℝ) (xbar : EuclideanSpace ℝ n)
    (i : n) : (linSysAdjointRHS A xbar).ofLp i = ((Aᵀ)⁻¹ *ᵥ xbar.ofLp) i := by
  unfold linSysAdjointRHS; rfl

/-- Zero adjoint state `x̄ = 0` yields `linSysAdjointRHS A 0 = 0`. -/
@[simp, grind =] theorem linSysAdjointRHS_zero_right (A : Matrix n n ℝ) :
    linSysAdjointRHS A 0 = 0 := by
  rw [linSysAdjointRHS_def, map_zero]

/-- Additivity of `linSysAdjointRHS` in `xbar`. -/
theorem linSysAdjointRHS_add_right (A : Matrix n n ℝ) (xbar₁ xbar₂ : EuclideanSpace ℝ n) :
    linSysAdjointRHS A (xbar₁ + xbar₂) =
      linSysAdjointRHS A xbar₁ + linSysAdjointRHS A xbar₂ := by
  rw [linSysAdjointRHS_def, linSysAdjointRHS_def, linSysAdjointRHS_def, map_add]

/-- Subtracting two adjoint vectors in `linSysAdjointRHS`. -/
theorem linSysAdjointRHS_sub_right (A : Matrix n n ℝ) (xbar₁ xbar₂ : EuclideanSpace ℝ n) :
    linSysAdjointRHS A (xbar₁ - xbar₂) =
      linSysAdjointRHS A xbar₁ - linSysAdjointRHS A xbar₂ := by
  rw [linSysAdjointRHS_def, linSysAdjointRHS_def, linSysAdjointRHS_def, map_sub]

/-- Scalar homogeneity of `linSysAdjointRHS` in `xbar`. -/
theorem linSysAdjointRHS_smul_right (A : Matrix n n ℝ) (c : ℝ) (xbar : EuclideanSpace ℝ n) :
    linSysAdjointRHS A (c • xbar) = c • linSysAdjointRHS A xbar := by
  rw [linSysAdjointRHS_def, linSysAdjointRHS_def, map_smul]

/-- Adjoint matrix `Ā = -b̄ · xᵀ` (Eq. `(3.9)`), represented via `Matrix.vecMulVec`. -/
noncomputable def linSysAdjointMat (A : Matrix n n ℝ) (x xbar : EuclideanSpace ℝ n) :
    Matrix n n ℝ :=
  -Matrix.vecMulVec (linSysAdjointRHS A xbar).ofLp x.ofLp

/-- Definitional unfolding of `linSysAdjointMat`. -/
theorem linSysAdjointMat_def (A : Matrix n n ℝ) (x xbar : EuclideanSpace ℝ n) :
    linSysAdjointMat A x xbar = -Matrix.vecMulVec (linSysAdjointRHS A xbar).ofLp x.ofLp := by
  unfold linSysAdjointMat; rfl

/-- Coordinatewise entry formula for `linSysAdjointMat`. -/
@[simp, grind =] theorem linSysAdjointMat_apply (A : Matrix n n ℝ) (x xbar : EuclideanSpace ℝ n)
    (i j : n) : linSysAdjointMat A x xbar i j = -(((Aᵀ)⁻¹ *ᵥ xbar.ofLp) i * x.ofLp j) := by
  unfold linSysAdjointMat
  simp [Matrix.vecMulVec_apply]

/-- At `x = 0`, `linSysAdjointMat A 0 xbar = 0`. -/
@[simp, grind =] theorem linSysAdjointMat_zero_x (A : Matrix n n ℝ) (xbar : EuclideanSpace ℝ n) :
    linSysAdjointMat A 0 xbar = 0 := by
  ext i j; simp

/-- At `xbar = 0`, `linSysAdjointMat A x 0 = 0`. -/
@[simp, grind =] theorem linSysAdjointMat_zero_xbar (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    linSysAdjointMat A x 0 = 0 := by
  ext i j; simp

/-- Additivity of `linSysAdjointMat` in the primal state `x`. -/
theorem linSysAdjointMat_add_x (A : Matrix n n ℝ) (x₁ x₂ xbar : EuclideanSpace ℝ n) :
    linSysAdjointMat A (x₁ + x₂) xbar =
      linSysAdjointMat A x₁ xbar + linSysAdjointMat A x₂ xbar := by
  ext i j
  simp only [linSysAdjointMat_apply, PiLp.add_apply, Matrix.add_apply]
  ring

/-- For nonsingular `A`, `linSysAdjointRHS A xbar` solves `Aᵀ · b̄ = x̄` (Eq. `(3.8)`). -/
theorem linSysAdjointRHS_spec {A : Matrix n n ℝ} (hdet : A.det ≠ 0) (xbar : EuclideanSpace ℝ n) :
    Aᵀ.toEuclideanLin (linSysAdjointRHS A xbar) = xbar := by
  have hdetT : Aᵀ.det ≠ 0 := by simpa [Matrix.det_transpose] using hdet
  rw [linSysAdjointRHS_def]
  simpa only [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_symm_apply] using
    (Aᵀ.toEuclideanCLE hdetT).apply_symm_apply xbar

/-- Uniqueness of the solution `b̄` to `Aᵀ · b̄ = x̄` when `A.det ≠ 0`. -/
theorem linSysAdjointRHS_unique {A : Matrix n n ℝ} (hdet : A.det ≠ 0)
    {bbar xbar : EuclideanSpace ℝ n} (h : Aᵀ.toEuclideanLin bbar = xbar) :
    bbar = linSysAdjointRHS A xbar := by
  have hdetT : Aᵀ.det ≠ 0 := by simpa [Matrix.det_transpose] using hdet
  apply (Aᵀ.toEuclideanCLE hdetT).injective
  rw [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_apply, h, linSysAdjointRHS_spec hdet]

/-- Arbitrary submultiplicative-norm first-order relative error bound for `Aᵀ · b̄ = x̄` under
perturbations `(dA, dxbar)`:
`relErrorWith ν b̄ Δb̄ ≤ condWith μ Aᵀ * (relErrorWith μ Aᵀ dAᵀ + relErrorWith ν x̄ dx̄)`. -/
theorem linSysAdjointRHS_relErrorWith_le
    (ν : Seminorm ℝ (EuclideanSpace ℝ n)) (μ : AlgebraNorm ℝ (Matrix n n ℝ))
    (hν : ∀ v, ν v = 0 → v = 0)
    (hcompat : ∀ (M : Matrix n n ℝ) (v : EuclideanSpace ℝ n), ν (M.toEuclideanLin v) ≤ μ M * ν v)
    {A : Matrix n n ℝ} (hA : IsUnit A) (dA : Matrix n n ℝ)
    {xbar : EuclideanSpace ℝ n} (hxbar : xbar ≠ 0) (dxbar : EuclideanSpace ℝ n) :
    relErrorWith ν (linSysAdjointRHS A xbar)
        ((Aᵀ)⁻¹.toEuclideanLin (dxbar - dAᵀ.toEuclideanLin (linSysAdjointRHS A xbar))) ≤
      condWith μ Aᵀ * (relErrorWith μ.toSeminorm Aᵀ dAᵀ + relErrorWith ν xbar dxbar) := by
  have hdet : A.det ≠ 0 := isUnit_iff_ne_zero.mp (A.isUnit_iff_isUnit_det.mp hA)
  have hdetT : Aᵀ.det ≠ 0 := by simpa [Matrix.det_transpose] using hdet
  have hAT : IsUnit Aᵀ := Aᵀ.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdetT)
  have hspec : Aᵀ.toEuclideanLin (linSysAdjointRHS A xbar) = xbar :=
    linSysAdjointRHS_spec hdet xbar
  have hbbar_ne : linSysAdjointRHS A xbar ≠ 0 :=
    fun h0 ↦ hxbar (by rw [← hspec, h0, map_zero])
  let ν' : Seminorm ℝ (n → ℝ) := ν.comp (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap
  have hν' : ∀ v, ν' v = 0 → v = 0 := fun v hv ↦ by
    have h0 := hν (WithLp.toLp 2 v) hv
    exact congrArg WithLp.ofLp h0
  have hcompat' : ∀ (M : Matrix n n ℝ) (v : n → ℝ), ν' (M *ᵥ v) ≤ μ M * ν' v := by
    intro M v
    exact hcompat M (WithLp.toLp 2 v)
  have hAx_eq : Aᵀ *ᵥ (linSysAdjointRHS A xbar).ofLp = xbar.ofLp :=
    congrArg WithLp.ofLp hspec
  have hbbar_ofLp : (linSysAdjointRHS A xbar).ofLp ≠ 0 := fun h0 ↦
    hbbar_ne (WithLp.ofLp_injective 2 h0)
  have hls := linSolve_relErrorWith_le ν' μ hν' hcompat' hAT dAᵀ hAx_eq hbbar_ofLp dxbar.ofLp
  have hdelta : (Aᵀ)⁻¹ *ᵥ (dxbar.ofLp - dAᵀ *ᵥ (linSysAdjointRHS A xbar).ofLp) =
      ((Aᵀ)⁻¹.toEuclideanLin (dxbar - dAᵀ.toEuclideanLin (linSysAdjointRHS A xbar))).ofLp :=
    rfl
  have hν'_eq : ∀ u : EuclideanSpace ℝ n, ν' u.ofLp = ν u := fun _ ↦ rfl
  rw [relErrorWith_def, relErrorWith_def, relErrorWith_def, hdelta, hν'_eq, hν'_eq, hν'_eq,
    hν'_eq] at hls
  rw [relErrorWith_def, relErrorWith_def, relErrorWith_def, add_comm]
  exact hls

/-- Transpose-invariant submultiplicative-norm bound for `Aᵀ · b̄ = x̄` (line 367 of `paper.tex`):
`relErrorWith ν b̄ Δb̄ ≤ condWith μ A * (relErrorWith μ A dA + relErrorWith ν x̄ dx̄)`. -/
theorem linSysAdjointRHS_relErrorWith_le_of_transpose
    (ν : Seminorm ℝ (EuclideanSpace ℝ n)) (μ : AlgebraNorm ℝ (Matrix n n ℝ))
    (hν : ∀ v, ν v = 0 → v = 0)
    (hcompat : ∀ (M : Matrix n n ℝ) (v : EuclideanSpace ℝ n), ν (M.toEuclideanLin v) ≤ μ M * ν v)
    (htrans : ∀ M : Matrix n n ℝ, μ Mᵀ = μ M)
    {A : Matrix n n ℝ} (hA : IsUnit A) (dA : Matrix n n ℝ)
    {xbar : EuclideanSpace ℝ n} (hxbar : xbar ≠ 0) (dxbar : EuclideanSpace ℝ n) :
    relErrorWith ν (linSysAdjointRHS A xbar)
        ((Aᵀ)⁻¹.toEuclideanLin (dxbar - dAᵀ.toEuclideanLin (linSysAdjointRHS A xbar))) ≤
      condWith μ A * (relErrorWith μ.toSeminorm A dA + relErrorWith ν xbar dxbar) := by
  have h := linSysAdjointRHS_relErrorWith_le ν μ hν hcompat hA dA hxbar dxbar
  have hcondT : condWith μ Aᵀ = condWith μ A := by
    rw [condWith_def, condWith_def, htrans A, ← Matrix.transpose_nonsing_inv A, htrans A⁻¹]
  have hrelT : relErrorWith μ.toSeminorm Aᵀ dAᵀ = relErrorWith μ.toSeminorm A dA := by
    rw [relErrorWith_def, relErrorWith_def]; exact congrArg₂ (· / ·) (htrans dA) (htrans A)
  rwa [hcondT, hrelT] at h

/-- First-order relative error bound for `Aᵀ · b̄ = x̄` under perturbations `(dA, dxbar)`:
`relErrorNorm b̄ Δb̄ ≤ κ₂(A) * (relErrorNorm A dA + relErrorNorm x̄ dx̄)`
(line 367 of `paper.tex`). -/
theorem linSysAdjointRHS_relErrorNorm_le {A : Matrix n n ℝ} (hA : IsUnit A) (dA : Matrix n n ℝ)
    {xbar : EuclideanSpace ℝ n} (hxbar : xbar ≠ 0) (dxbar : EuclideanSpace ℝ n) :
    relErrorNorm (linSysAdjointRHS A xbar)
        ((Aᵀ)⁻¹.toEuclideanLin (dxbar - dAᵀ.toEuclideanLin (linSysAdjointRHS A xbar))) ≤
      A.l2CondNumber * (relErrorNorm A dA + relErrorNorm xbar dxbar) := by
  have hdet : A.det ≠ 0 := isUnit_iff_ne_zero.mp (A.isUnit_iff_isUnit_det.mp hA)
  have hdetT : Aᵀ.det ≠ 0 := by simpa [Matrix.det_transpose] using hdet
  have hAT : IsUnit Aᵀ := Aᵀ.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdetT)
  have hspec : Aᵀ.toEuclideanLin (linSysAdjointRHS A xbar) = xbar :=
    linSysAdjointRHS_spec hdet xbar
  have hbbar_ne : linSysAdjointRHS A xbar ≠ 0 :=
    fun h0 ↦ hxbar (by rw [← hspec, h0, map_zero])
  have hls := linSolve_relErrorNorm_le_l2CondNumber hAT dAᵀ hspec hbbar_ne dxbar
  have hcondT : Aᵀ.l2CondNumber = A.l2CondNumber := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.l2CondNumber_conjTranspose A
  have hnormT : ‖Aᵀ‖ = ‖A‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact norm_star A
  have hnormdT : ‖dAᵀ‖ = ‖dA‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact norm_star dA
  have hrelT : relErrorNorm Aᵀ dAᵀ = relErrorNorm A dA := by
    rw [relErrorNorm_def, relErrorNorm_def, hnormT, hnormdT]
  rw [hcondT, hrelT, add_comm] at hls
  exact hls

/-- Independence of `b̄` from `x` implies `Δb̄ = 0` for error-free `A` and `x̄`
(line 370 of `paper.tex`). -/
theorem linSysAdjointRHS_delta_eq_zero (A : Matrix n n ℝ) (xbar : EuclideanSpace ℝ n) :
    linSysAdjointRHS A xbar - linSysAdjointRHS A xbar = 0 :=
  sub_self _

/-- Exact perturbation `ΔĀ = -b̄ · dxᵀ` of the adjoint matrix `Ā = -b̄ · xᵀ` under a primal
perturbation `x ↦ x + dx` when `A` and `x̄` are error-free. -/
theorem linSysAdjointMat_sub_eq (A : Matrix n n ℝ) (x dx xbar : EuclideanSpace ℝ n) :
    linSysAdjointMat A (x + dx) xbar - linSysAdjointMat A x xbar =
      -Matrix.vecMulVec (linSysAdjointRHS A xbar).ofLp dx.ofLp := by
  rw [linSysAdjointMat_add_x, add_sub_cancel_left, linSysAdjointMat_def]

/-- Unconditional numerical stability of the adjoint linear system (lines 371–374 of `paper.tex`)
for any definite vector norm `ν` and outer-product-compatible matrix norm `μ` satisfying
`μ (u vᵀ) = ν u * ν v`: `relErrorWith μ Ā ΔĀ = relErrorWith ν x Δx`. -/
theorem linSysAdjointMat_unconditional_stability_of_outerNorm
    (ν : Seminorm ℝ (EuclideanSpace ℝ n)) (μ : Seminorm ℝ (Matrix n n ℝ))
    (hν : ∀ v, ν v = 0 → v = 0)
    (houter : ∀ (u v : EuclideanSpace ℝ n), μ (Matrix.vecMulVec u.ofLp v.ofLp) = ν u * ν v)
    {A : Matrix n n ℝ} (hdet : A.det ≠ 0)
    {xbar : EuclideanSpace ℝ n} (hxbar : xbar ≠ 0) {x : EuclideanSpace ℝ n} (hx : x ≠ 0)
    (dx : EuclideanSpace ℝ n) :
    relErrorWith μ (linSysAdjointMat A x xbar)
        (linSysAdjointMat A (x + dx) xbar - linSysAdjointMat A x xbar) =
      relErrorWith ν x dx := by
  have hspec : Aᵀ.toEuclideanLin (linSysAdjointRHS A xbar) = xbar :=
    linSysAdjointRHS_spec hdet xbar
  have hbbar_ne : linSysAdjointRHS A xbar ≠ 0 :=
    fun h0 ↦ hxbar (by rw [← hspec, h0, map_zero])
  have hbbar_pos : 0 < ν (linSysAdjointRHS A xbar) :=
    lt_of_le_of_ne (apply_nonneg ν _) (fun h ↦ hbbar_ne (hν _ h.symm))
  have hbbar_norm_ne : ν (linSysAdjointRHS A xbar) ≠ 0 := hbbar_pos.ne'
  have hx_norm_ne : ν x ≠ 0 := fun h ↦ hx (hν x h)
  rw [linSysAdjointMat_sub_eq, relErrorWith_def, linSysAdjointMat_def, map_neg_eq_map,
    map_neg_eq_map, houter, houter, relErrorWith_def]
  field_simp [hbbar_norm_ne, hx_norm_ne]

/-- Unconditional numerical stability of the adjoint linear system (lines 371–374 of `paper.tex`):
for any nonsingular `A` (`A.det ≠ 0`), nonzero `x̄`, and nonzero `x`,
`relErrorNorm Ā ΔĀ = relErrorNorm x Δx`, with amplification factor `1` completely independent
of `κ₂(A)`. -/
theorem linSysAdjointMat_unconditional_stability {A : Matrix n n ℝ} (hdet : A.det ≠ 0)
    {xbar : EuclideanSpace ℝ n} (hxbar : xbar ≠ 0) {x : EuclideanSpace ℝ n} (hx : x ≠ 0)
    (dx : EuclideanSpace ℝ n) :
    relErrorNorm (linSysAdjointMat A x xbar)
        (linSysAdjointMat A (x + dx) xbar - linSysAdjointMat A x xbar) =
      relErrorNorm x dx := by
  have hspec : Aᵀ.toEuclideanLin (linSysAdjointRHS A xbar) = xbar :=
    linSysAdjointRHS_spec hdet xbar
  have hbbar_ne : linSysAdjointRHS A xbar ≠ 0 :=
    fun h0 ↦ hxbar (by rw [← hspec, h0, map_zero])
  have hbbar_norm_ne : ‖linSysAdjointRHS A xbar‖ ≠ 0 := norm_ne_zero_iff.mpr hbbar_ne
  rw [linSysAdjointMat_sub_eq, relErrorNorm_def, linSysAdjointMat_def, norm_neg, norm_neg,
    l2OpNorm_vecMulVec, l2OpNorm_vecMulVec, relErrorNorm_def]
  field_simp

/-- Concrete `Fin 2` witness illustrating `linSysAdjointMat_unconditional_stability` for an
arbitrarily ill-conditioned matrix `A = diag(σ, 1)` (`1 < σ`, so `κ₂(A) = σ`): the relative
error amplification of `Ā` remains identically `1` (`relErrorNorm Ā ΔĀ = relErrorNorm x Δx`). -/
theorem linSysAdjointMat_illConditioned_fin_two {σ : ℝ} (hσ : 1 < σ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![σ, 1]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let dx : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let xbar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    IsUnit A ∧ A.l2CondNumber = σ ∧ xbar ≠ 0 ∧ x ≠ 0 ∧
      relErrorNorm (linSysAdjointMat A x xbar)
          (linSysAdjointMat A (x + dx) xbar - linSysAdjointMat A x xbar) =
        relErrorNorm x dx := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![σ, 1]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let dx : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let xbar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  have hdetA : A.det = σ := by simp [A, Matrix.det_diagonal, Fin.prod_univ_two]
  have hunitA : IsUnit A := A.isUnit_iff_isUnit_det.mpr (hdetA ▸ hσ_pos.ne'.isUnit)
  have hAinv : A⁻¹ = Matrix.diagonal ![σ⁻¹, 1] := Matrix.inv_eq_right_inv <| by
    rw [show A = Matrix.diagonal ![σ, 1] from rfl, Matrix.diagonal_mul_diagonal]
    have hmul : (fun i : Fin 2 ↦ (![σ, 1] i) * (![σ⁻¹, 1] i)) = 1 := by
      funext i; fin_cases i <;> simp [mul_inv_cancel₀ hσ_pos.ne']
    rw [hmul]; rfl
  have hnormA : ‖A‖ = σ := by
    rw [show A = Matrix.diagonal ![σ, 1] from rfl, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hσ_pos.le).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [Real.norm_eq_abs, abs_of_pos hσ_pos, hσ.le]
    · simpa [Real.norm_eq_abs, abs_of_pos hσ_pos] using norm_le_pi_norm ![σ, 1] 0
  have hnormAinv : ‖A⁻¹‖ = 1 := by
    rw [hAinv, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_)
      (by simpa using norm_le_pi_norm ![σ⁻¹, 1] 1)
    fin_cases i
    · change ‖σ⁻¹‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ_pos)]
      exact inv_le_one_of_one_le₀ hσ.le
    · simp
  have hcondA : A.l2CondNumber = σ := by rw [A.l2CondNumber_def, hnormA, hnormAinv, mul_one]
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    simpa [x] using congr_fun (congr_arg (WithLp.ofLp (p := 2)) h0) 0
  refine ⟨hunitA, hcondA, hx_ne, hx_ne, ?_⟩
  exact linSysAdjointMat_unconditional_stability (hdetA ▸ hσ_pos.ne') hx_ne hx_ne dx

end AdjointLinearSystem

end Papers.arxiv_2106_08714
