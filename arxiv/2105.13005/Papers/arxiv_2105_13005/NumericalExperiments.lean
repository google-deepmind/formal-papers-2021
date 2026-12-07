/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2105_13005.ApDRAlgorithm

/-!
# Numerical Experiment Problem Geometry and Convergence Applicability (`arXiv:2105.13005v2`,
  Section 5)

Formalization of the convex feasibility geometries, quadratic operators, and convergence
applicability claims in Section 5 (lines 357–686) of
`main.tex` (R. Díaz Millán, O. P. Ferreira, and J. Ugon,
*"Approximate Douglas-Rachford algorithm for two-sets convex feasibility problems"*,
`arXiv:2105.13005v2`, dedicated under CC0 1.0) on `EuclideanSpace ℝ (Fin 2)`:

1. **Planar rotation and diagonal scaling matrices**:
   `Papers.arxiv_2105_13005.rotMat2D`, `Papers.arxiv_2105_13005.diagMat2D`, and
   `Papers.arxiv_2105_13005.rotatedDiagMat2D`, establishing orthogonality
   `(rotMat2D θ)ᵀ * rotMat2D θ = 1`, unit determinant `(rotMat2D θ).det = 1`, symmetry, and
   quadratic-form coercivity `min α β * ‖y‖ ^ 2 ≤ ⟪y, rotatedDiagCLM2D θ α β y⟫_ℝ` for all
   `θ α β : ℝ`.
2. **Rotated quadratic sublevel ellipses (`E₁`, `E₂`, `E₃`)**:
   `Papers.arxiv_2105_13005.rotatedEllipse2D` built on `Optimization.quadLevelSet`, proving
   closedness, convexity, nonemptiness, compactness for `0 < α, 0 < β`, and the exact
   first-coordinate maximum `z 0 + Real.sqrt (Real.cos θ ^ 2 / α + Real.sin θ ^ 2 / β)` used to
   define the tangent half-plane `H₂`.
3. **Exact Douglas–Rachford fixed-point gap criterion**:
   equivalence between `x ∈ Function.fixedPoints (Optimization.douglasRachfordOp A B)` and
   `‖Optimization.convexProj A x - Optimization.convexProj B (Optimization.convexReflect A x)‖ ^ 2`
   `= 0` (Section 5, line 393).
4. **Section 5 benchmark instances `(E₁, H₁)` and `(E₁, H₂)`**:
   verification that `E₁` (`z₁ = (0, 0)`, `θ = π / 3`, `α = 2`, `β = 1 / 5`) is nonempty, compact,
   and convex with `max_{x ∈ E₁} x_0 = Real.sqrt (31 / 8)`, that `H₁` (`x_0 ≥ 13 / 10`) has
   nonempty interior intersection with `E₁` while `H₂` (`x_0 ≥ Real.sqrt (31 / 8)`) has nonempty
   intersection with empty interior, and that `corollary8_apdr_exact_second_proj` applies to both
   pairs.
5. **Section 5 two-ellipse benchmark `(E₁, E₂)`**:
   verification that `E₂` (`z₂ = (23 / 10, 3 / 2)`, `θ = π / 4`, `α = 29 / 100`, `β = 29 / 1000`,
   with `λ = 0.145 = 29 / 200`) is compact and convex, that `interior (E₁ ∩ E₂)` is nonempty, and
   that `theorem7_apdr_yB_convergence` applies for all tolerances `ε (k + 1), δ (k + 1) ≤ 49 / 200`.

## Main declarations

- `Papers.arxiv_2105_13005.rotMat2D`
- `Papers.arxiv_2105_13005.diagMat2D`
- `Papers.arxiv_2105_13005.rotatedDiagMat2D`
- `Papers.arxiv_2105_13005.rotatedDiagCLM2D`
- `Papers.arxiv_2105_13005.rotatedEllipse2D`
- `Papers.arxiv_2105_13005.rotMat2D_transpose_mul_self`
- `Papers.arxiv_2105_13005.rotMat2D_det`
- `Papers.arxiv_2105_13005.rotatedDiagCLM2D_inner_self`
- `Papers.arxiv_2105_13005.isCompact_rotatedEllipse2D`
- `Papers.arxiv_2105_13005.convex_rotatedEllipse2D`
- `Papers.arxiv_2105_13005.rotatedEllipse2D_first_coord_le`
- `Papers.arxiv_2105_13005.exists_mem_rotatedEllipse2D_first_coord_eq`
- `Papers.arxiv_2105_13005.mem_fixedPoints_douglasRachford_iff_proj_gap_sq_eq_zero`
- `Papers.arxiv_2105_13005.section5_ellipse_halfSpace_geometries`
- `Papers.arxiv_2105_13005.section5_corollary8_apdr_applicability`
- `Papers.arxiv_2105_13005.section5_two_ellipses_geometries_and_applicability`

## Source correspondence

Read against Section 5 (lines 357–686) of
`main.tex` (`arXiv:2105.13005v2`):

- Matrices `R(θ)` and `D(α, β)` (line 364): `Papers.arxiv_2105_13005.rotMat2D`,
  `Papers.arxiv_2105_13005.diagMat2D`, `Papers.arxiv_2105_13005.rotatedDiagMat2D`,
  `Papers.arxiv_2105_13005.rotMat2D_transpose_mul_self`,
  `Papers.arxiv_2105_13005.rotMat2D_det`.
- Rotated ellipses `E₁, E₂, E₃` (lines 367–388): `Papers.arxiv_2105_13005.rotatedDiagCLM2D`,
  `Papers.arxiv_2105_13005.rotatedEllipse2D`,
  `Papers.arxiv_2105_13005.isCompact_rotatedEllipse2D`,
  `Papers.arxiv_2105_13005.convex_rotatedEllipse2D`,
  `Papers.arxiv_2105_13005.rotatedEllipse2D_first_coord_le`,
  `Papers.arxiv_2105_13005.exists_mem_rotatedEllipse2D_first_coord_eq`.
- Fixed-point zero-gap remark (line 393):
  `Papers.arxiv_2105_13005.mem_fixedPoints_douglasRachford_iff_proj_gap_sq_eq_zero`.
- Section 5 ellipse/half-space experiments `(E₁, H₁)` and `(E₁, H₂)` (lines 368–395):
  `Papers.arxiv_2105_13005.section5_ellipse_halfSpace_geometries`,
  `Papers.arxiv_2105_13005.section5_corollary8_apdr_applicability`.
- Section 5 two-ellipse experiment `(E₁, E₂)` (lines 373, 378, 384–390):
  `Papers.arxiv_2105_13005.section5_two_ellipses_geometries_and_applicability`.
-/

public section

namespace Papers.arxiv_2105_13005

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace Matrix

/-! ### 1. Planar rotation and diagonal scaling matrices -/

section PlanarMatrices

/-- Planar `2 × 2` rotation matrix `R(θ) = [[cos θ, sin θ], [-sin θ, cos θ]]`. -/
@[expose] noncomputable def rotMat2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, Real.sin θ], ![-Real.sin θ, Real.cos θ]]

/-- Planar `2 × 2` diagonal scaling matrix `D(α, β) = [[α, 0], [0, β]]`. -/
@[expose] def diagMat2D (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![α, 0], ![0, β]]

/-- Rotated diagonal matrix `R(θ)ᵀ * D(α, β) * R(θ)` defining quadratic sublevel ellipses. -/
@[expose] noncomputable def rotatedDiagMat2D (θ α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (rotMat2D θ)ᵀ * diagMat2D α β * rotMat2D θ

/-- Orthogonality of `rotMat2D θ`: `(rotMat2D θ)ᵀ * rotMat2D θ = 1`. -/
theorem rotMat2D_transpose_mul_self (θ : ℝ) : (rotMat2D θ)ᵀ * rotMat2D θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat2D, Matrix.mul_apply, Fin.sum_univ_two]
  · nlinarith [Real.cos_sq_add_sin_sq θ]
  · ring
  · ring
  · nlinarith [Real.cos_sq_add_sin_sq θ]

/-- Determinant of `rotMat2D θ` equals `1`. -/
theorem rotMat2D_det (θ : ℝ) : (rotMat2D θ).det = 1 := by
  simp only [rotMat2D, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  nlinarith [Real.cos_sq_add_sin_sq θ]

/-- Symmetry of `rotatedDiagMat2D θ α β`. -/
theorem isSymm_rotatedDiagMat2D (θ α β : ℝ) : (rotatedDiagMat2D θ α β).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotatedDiagMat2D, rotMat2D, diagMat2D, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- Continuous linear operator on `EuclideanSpace ℝ (Fin 2)` induced by
`rotatedDiagMat2D θ α β`. -/
@[expose] noncomputable def rotatedDiagCLM2D (θ α β : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.toEuclideanLin (rotatedDiagMat2D θ α β)).toContinuousLinearMap

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma rotatedDiagCLM2D_apply_zero (θ α β : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    rotatedDiagCLM2D θ α β y 0 =
      α * Real.cos θ * (Real.cos θ * y 0 + Real.sin θ * y 1) -
        β * Real.sin θ * (-Real.sin θ * y 0 + Real.cos θ * y 1) := by
  simp [rotatedDiagCLM2D, rotatedDiagMat2D, rotMat2D, diagMat2D, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  ring

private lemma rotatedDiagCLM2D_apply_one (θ α β : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    rotatedDiagCLM2D θ α β y 1 =
      α * Real.sin θ * (Real.cos θ * y 0 + Real.sin θ * y 1) +
        β * Real.cos θ * (-Real.sin θ * y 0 + Real.cos θ * y 1) := by
  simp [rotatedDiagCLM2D, rotatedDiagMat2D, rotMat2D, diagMat2D, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  ring

/-- Quadratic form identity for `rotatedDiagCLM2D θ α β`. -/
theorem rotatedDiagCLM2D_inner_self (θ α β : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪y, rotatedDiagCLM2D θ α β y⟫_ℝ =
      α * (Real.cos θ * y 0 + Real.sin θ * y 1) ^ 2 +
        β * (-Real.sin θ * y 0 + Real.cos θ * y 1) ^ 2 := by
  rw [inner_fin2, rotatedDiagCLM2D_apply_zero, rotatedDiagCLM2D_apply_one]
  ring

/-- Symmetry of `rotatedDiagCLM2D θ α β`. -/
theorem isSymmetric_rotatedDiagCLM2D (θ α β : ℝ) :
    (rotatedDiagCLM2D θ α β).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪rotatedDiagCLM2D θ α β u, v⟫_ℝ = ⟪u, rotatedDiagCLM2D θ α β v⟫_ℝ
  rw [inner_fin2, inner_fin2, rotatedDiagCLM2D_apply_zero, rotatedDiagCLM2D_apply_one,
    rotatedDiagCLM2D_apply_zero, rotatedDiagCLM2D_apply_one]
  ring

/-- Coercivity lower bound `min α β * ‖y‖ ^ 2 ≤ ⟪y, rotatedDiagCLM2D θ α β y⟫_ℝ` for all
`θ α β : ℝ`. -/
theorem rotatedDiagCLM2D_coercive (θ α β : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    min α β * ‖y‖ ^ 2 ≤ ⟪y, rotatedDiagCLM2D θ α β y⟫_ℝ := by
  rw [rotatedDiagCLM2D_inner_self, norm_sq_fin2]
  have hrot_norm :
      (Real.cos θ * y 0 + Real.sin θ * y 1) ^ 2 +
        (-Real.sin θ * y 0 + Real.cos θ * y 1) ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    calc (Real.cos θ * y 0 + Real.sin θ * y 1) ^ 2 +
          (-Real.sin θ * y 0 + Real.cos θ * y 1) ^ 2
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (y 0 ^ 2 + y 1 ^ 2) := by ring
      _ = y 0 ^ 2 + y 1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
  have h1 := mul_le_mul_of_nonneg_right (min_le_left α β)
    (sq_nonneg (Real.cos θ * y 0 + Real.sin θ * y 1))
  have h2 := mul_le_mul_of_nonneg_right (min_le_right α β)
    (sq_nonneg (-Real.sin θ * y 0 + Real.cos θ * y 1))
  calc min α β * (y 0 ^ 2 + y 1 ^ 2)
      = min α β * (Real.cos θ * y 0 + Real.sin θ * y 1) ^ 2 +
          min α β * (-Real.sin θ * y 0 + Real.cos θ * y 1) ^ 2 := by
        rw [← hrot_norm, mul_add]
    _ ≤ α * (Real.cos θ * y 0 + Real.sin θ * y 1) ^ 2 +
          β * (-Real.sin θ * y 0 + Real.cos θ * y 1) ^ 2 := add_le_add h1 h2

end PlanarMatrices

/-! ### 2. Rotated quadratic sublevel ellipses and first-coordinate support bound -/

section RotatedEllipses

/-- Rotated quadratic sublevel ellipse `{x ∈ ℝ² | ⟪x - z, R(θ)ᵀ D(α, β) R(θ) (x - z)⟫ ≤ 1}`
centered at `z`. -/
@[expose] noncomputable def rotatedEllipse2D (z : EuclideanSpace ℝ (Fin 2)) (θ α β : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Optimization.quadLevelSet (rotatedDiagCLM2D θ α β) z 1

/-- Membership characterization for `Papers.arxiv_2105_13005.rotatedEllipse2D`. -/
theorem mem_rotatedEllipse2D_iff {z x : EuclideanSpace ℝ (Fin 2)} {θ α β : ℝ} :
    x ∈ rotatedEllipse2D z θ α β ↔
      α * (Real.cos θ * (x 0 - z 0) + Real.sin θ * (x 1 - z 1)) ^ 2 +
        β * (-Real.sin θ * (x 0 - z 0) + Real.cos θ * (x 1 - z 1)) ^ 2 ≤ 1 := by
  rw [rotatedEllipse2D, Optimization.mem_quadLevelSet_iff, rotatedDiagCLM2D_inner_self]
  rfl

/-- Every rotated ellipse `rotatedEllipse2D z θ α β` is closed. -/
theorem isClosed_rotatedEllipse2D (z : EuclideanSpace ℝ (Fin 2)) (θ α β : ℝ) :
    IsClosed (rotatedEllipse2D z θ α β) :=
  Optimization.isClosed_quadLevelSet _ z 1

/-- Every rotated ellipse `rotatedEllipse2D z θ α β` is nonempty (`z` belongs to it). -/
theorem nonempty_rotatedEllipse2D (z : EuclideanSpace ℝ (Fin 2)) (θ α β : ℝ) :
    (rotatedEllipse2D z θ α β).Nonempty :=
  Optimization.nonempty_quadLevelSet _ z zero_le_one

/-- For `0 ≤ α` and `0 ≤ β`, `rotatedEllipse2D z θ α β` is convex. -/
theorem convex_rotatedEllipse2D (z : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) : Convex ℝ (rotatedEllipse2D z θ α β) := by
  refine Optimization.convex_quadLevelSet (isSymmetric_rotatedDiagCLM2D θ α β) (fun y ↦ ?_) z 1
  rw [rotatedDiagCLM2D_inner_self]
  positivity

/-- For `0 < α` and `0 < β`, `rotatedEllipse2D z θ α β` is compact. -/
theorem isCompact_rotatedEllipse2D (z : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) : IsCompact (rotatedEllipse2D z θ α β) :=
  Optimization.isCompact_quadLevelSet (lt_min hα hβ) (rotatedDiagCLM2D_coercive θ α β) z 1

/-- Sharp upper bound on the first coordinate over `rotatedEllipse2D z θ α β` for `0 < α, 0 < β`:
`x 0 ≤ z 0 + Real.sqrt (Real.cos θ ^ 2 / α + Real.sin θ ^ 2 / β)`. -/
theorem rotatedEllipse2D_first_coord_le {z x : EuclideanSpace ℝ (Fin 2)} {θ α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hx : x ∈ rotatedEllipse2D z θ α β) :
    x 0 ≤ z 0 + Real.sqrt (Real.cos θ ^ 2 / α + Real.sin θ ^ 2 / β) := by
  rw [mem_rotatedEllipse2D_iff] at hx
  set u := Real.cos θ * (x 0 - z 0) + Real.sin θ * (x 1 - z 1)
  set v := -Real.sin θ * (x 0 - z 0) + Real.cos θ * (x 1 - z 1)
  have hdx : x 0 - z 0 = Real.cos θ * u - Real.sin θ * v := by
    calc x 0 - z 0
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (x 0 - z 0) := by
          rw [Real.cos_sq_add_sin_sq, one_mul]
      _ = Real.cos θ * u - Real.sin θ * v := by simp only [u, v]; ring
  set S := Real.cos θ ^ 2 / α + Real.sin θ ^ 2 / β
  have hS_nonneg : 0 ≤ S := by positivity
  have hcs : (x 0 - z 0) ^ 2 ≤ S * (α * u ^ 2 + β * v ^ 2) := by
    have hident :
        S * (α * u ^ 2 + β * v ^ 2) - (Real.cos θ * u - Real.sin θ * v) ^ 2 =
          (Real.cos θ * Real.sqrt (β / α) * v + Real.sin θ * Real.sqrt (α / β) * u) ^ 2 := by
      have hαne : α ≠ 0 := hα.ne'
      have hβne : β ≠ 0 := hβ.ne'
      have hsq_ba : Real.sqrt (β / α) ^ 2 = β / α := Real.sq_sqrt (div_nonneg hβ.le hα.le)
      have hsq_ab : Real.sqrt (α / β) ^ 2 = α / β := Real.sq_sqrt (div_nonneg hα.le hβ.le)
      have hprod : Real.sqrt (β / α) * Real.sqrt (α / β) = 1 := by
        rw [← Real.sqrt_mul (div_nonneg hβ.le hα.le), div_mul_div_cancel₀ hαne,
          div_self hβne, Real.sqrt_one]
      calc S * (α * u ^ 2 + β * v ^ 2) - (Real.cos θ * u - Real.sin θ * v) ^ 2
          = Real.cos θ ^ 2 * (β / α) * v ^ 2 + Real.sin θ ^ 2 * (α / β) * u ^ 2 +
              2 * Real.cos θ * Real.sin θ * u * v := by
            simp only [S]
            field_simp [hαne, hβne]
            ring
        _ = Real.cos θ ^ 2 * Real.sqrt (β / α) ^ 2 * v ^ 2 +
              Real.sin θ ^ 2 * Real.sqrt (α / β) ^ 2 * u ^ 2 +
              2 * Real.cos θ * Real.sin θ * (Real.sqrt (β / α) * Real.sqrt (α / β)) * u * v := by
            rw [hsq_ba, hsq_ab, hprod, mul_one]
        _ = (Real.cos θ * Real.sqrt (β / α) * v + Real.sin θ * Real.sqrt (α / β) * u) ^ 2 := by
            ring
    rw [hdx]
    linarith [sq_nonneg
      (Real.cos θ * Real.sqrt (β / α) * v + Real.sin θ * Real.sqrt (α / β) * u)]
  have hdx_sq : (x 0 - z 0) ^ 2 ≤ Real.sqrt S ^ 2 := by
    rw [Real.sq_sqrt hS_nonneg]
    exact hcs.trans (mul_le_of_le_one_right hS_nonneg hx)
  have hdx_le : x 0 - z 0 ≤ Real.sqrt S := by
    nlinarith [Real.sqrt_nonneg S]
  linarith

/-- Attainment of the maximum first coordinate `z 0 + Real.sqrt (Real.cos θ ^ 2 / α +
Real.sin θ ^ 2 / β)` on `rotatedEllipse2D z θ α β` for `0 < α` and `0 < β`. -/
theorem exists_mem_rotatedEllipse2D_first_coord_eq (z : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ x ∈ rotatedEllipse2D z θ α β,
      x 0 = z 0 + Real.sqrt (Real.cos θ ^ 2 / α + Real.sin θ ^ 2 / β) := by
  set S := Real.cos θ ^ 2 / α + Real.sin θ ^ 2 / β
  have hS_pos : 0 < S := by
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have h1 : 0 ≤ Real.cos θ ^ 2 / α := div_nonneg (sq_nonneg _) hα.le
    have h2 : 0 ≤ Real.sin θ ^ 2 / β := div_nonneg (sq_nonneg _) hβ.le
    by_cases hc : Real.cos θ = 0
    · have hs : Real.sin θ ^ 2 = 1 := by rw [hc] at hcs; linarith
      have : 0 < Real.sin θ ^ 2 / β := by rw [hs]; exact div_pos zero_lt_one hβ
      linarith
    · have : 0 < Real.cos θ ^ 2 / α := div_pos (sq_pos_of_ne_zero hc) hα
      linarith
  set r := Real.sqrt S
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hS_pos).ne'
  have hr_sq : r ^ 2 = S := Real.sq_sqrt hS_pos.le
  set dx0 := S / r
  set dx1 := (Real.cos θ * Real.sin θ * (1 / α - 1 / β)) / r
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![z 0 + dx0, z 1 + dx1]
  have hx0 : x 0 = z 0 + r := by
    have hdx0 : dx0 = r := by
      simp only [dx0]
      rw [← hr_sq, sq, mul_div_cancel_right₀ _ hr_ne]
    simp [x, hdx0]
  have hu : Real.cos θ * (x 0 - z 0) + Real.sin θ * (x 1 - z 1) = Real.cos θ / (α * r) := by
    have hx0' : x 0 - z 0 = S / r := by simp [x, dx0]
    have hx1' : x 1 - z 1 = (Real.cos θ * Real.sin θ * (1 / α - 1 / β)) / r := by simp [x, dx1]
    rw [hx0', hx1']
    have hαne : α ≠ 0 := hα.ne'
    have hβne : β ≠ 0 := hβ.ne'
    have hcs' : Real.cos θ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) * β = Real.cos θ * β := by
      rw [Real.cos_sq_add_sin_sq, mul_one]
    simp only [S]
    field_simp [hr_ne, hαne, hβne]
    linarith [hcs']
  have hv : -Real.sin θ * (x 0 - z 0) + Real.cos θ * (x 1 - z 1) = -Real.sin θ / (β * r) := by
    have hx0' : x 0 - z 0 = S / r := by simp [x, dx0]
    have hx1' : x 1 - z 1 = (Real.cos θ * Real.sin θ * (1 / α - 1 / β)) / r := by simp [x, dx1]
    rw [hx0', hx1']
    have hαne : α ≠ 0 := hα.ne'
    have hβne : β ≠ 0 := hβ.ne'
    have hcs' : Real.sin θ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) * α = Real.sin θ * α := by
      rw [Real.cos_sq_add_sin_sq, mul_one]
    simp only [S]
    field_simp [hr_ne, hαne, hβne]
    linarith [hcs']
  refine ⟨x, mem_rotatedEllipse2D_iff.mpr ?_, hx0⟩
  rw [hu, hv]
  have hαne : α ≠ 0 := hα.ne'
  have hβne : β ≠ 0 := hβ.ne'
  have hsum_eq :
      α * (Real.cos θ / (α * r)) ^ 2 + β * (-Real.sin θ / (β * r)) ^ 2 = S / r ^ 2 := by
    simp only [S]
    field_simp [hr_ne, hαne, hβne]
  rw [hsum_eq, hr_sq, div_self hS_pos.ne']

end RotatedEllipses

/-! ### 3. Fixed-point norm-gap characterization and Section 5 experiment instances -/

section Section5Experiments

/-- Exact Douglas–Rachford fixed-point criterion noted in Section 5 (line 393): for subsets
`A, B ⊆ EuclideanSpace ℝ (Fin n)`, `x` is a fixed point of `Optimization.douglasRachfordOp A B` if
and only if
`‖Optimization.convexProj A x - Optimization.convexProj B (Optimization.convexReflect A x)‖ ^ 2`
`= 0`. -/
theorem mem_fixedPoints_douglasRachford_iff_proj_gap_sq_eq_zero {n : ℕ}
    (A B : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ Function.fixedPoints (Optimization.douglasRachfordOp A B) ↔
      ‖Optimization.convexProj A x -
        Optimization.convexProj B (Optimization.convexReflect A x)‖ ^ 2 = 0 := by
  rw [Optimization.mem_fixedPoints_douglasRachfordOp_iff, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero]

/-- Geometry of the Section 5 ellipse and half-space test sets `E₁`, `H₁`, and `H₂`:
- `E₁ = rotatedEllipse2D 0 (π / 3) 2 (1 / 5)` is nonempty, compact, and convex, with
  `max_{x ∈ E₁} x 0 = Real.sqrt (31 / 8)`.
- `H₁ = Optimization.closedHalfSpace (1, 0) (13 / 10)` is closed and convex, and
  `interior (E₁ ∩ H₁)` is nonempty.
- `H₂ = Optimization.closedHalfSpace (1, 0) (Real.sqrt (31 / 8))` is closed and convex,
  `E₁ ∩ H₂` is nonempty, and `interior (E₁ ∩ H₂) = ∅`. -/
theorem section5_ellipse_halfSpace_geometries :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let E₁ := rotatedEllipse2D 0 (Real.pi / 3) 2 (1 / 5)
    let H₁ := Optimization.closedHalfSpace e₀ (13 / 10)
    let H₂ := Optimization.closedHalfSpace e₀ (Real.sqrt (31 / 8))
    IsCompact E₁ ∧ Convex ℝ E₁ ∧
      IsClosed H₁ ∧ Convex ℝ H₁ ∧
      IsClosed H₂ ∧ Convex ℝ H₂ ∧
      (∀ x ∈ E₁, x 0 ≤ Real.sqrt (31 / 8)) ∧
      (∃ x ∈ E₁, x 0 = Real.sqrt (31 / 8)) ∧
      (interior (E₁ ∩ H₁)).Nonempty ∧
      (E₁ ∩ H₂).Nonempty ∧
      interior (E₁ ∩ H₂) = ∅ := by
  intro e₀ E₁ H₁ H₂
  have hE₁_cmp : IsCompact E₁ :=
    isCompact_rotatedEllipse2D 0 (Real.pi / 3) (by norm_num) (by norm_num)
  have hE₁_conv : Convex ℝ E₁ :=
    convex_rotatedEllipse2D 0 (Real.pi / 3) (by norm_num) (by norm_num)
  have hH₁_cl : IsClosed H₁ := Optimization.isClosed_closedHalfSpace e₀ (13 / 10)
  have hH₁_conv : Convex ℝ H₁ := Optimization.convex_closedHalfSpace e₀ (13 / 10)
  have hH₂_cl : IsClosed H₂ := Optimization.isClosed_closedHalfSpace e₀ (Real.sqrt (31 / 8))
  have hH₂_conv : Convex ℝ H₂ := Optimization.convex_closedHalfSpace e₀ (Real.sqrt (31 / 8))
  have htrig_val :
      Real.cos (Real.pi / 3) ^ 2 / 2 + Real.sin (Real.pi / 3) ^ 2 / (1 / 5) = 31 / 8 := by
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc ((1 / 2 : ℝ) ^ 2 / 2 + (Real.sqrt 3 / 2) ^ 2 / (1 / 5))
        = 1 / 8 + 5 * (Real.sqrt 3 ^ 2 / 4) := by ring
      _ = 31 / 8 := by rw [hsq3]; norm_num
  have hmax_le : ∀ x ∈ E₁, x 0 ≤ Real.sqrt (31 / 8) := by
    intro x hx
    have h := rotatedEllipse2D_first_coord_le (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1 / 5) hx
    rw [htrig_val] at h
    simpa using h
  obtain ⟨xmax, hxmax_E₁, hxmax_eq⟩ :=
    exists_mem_rotatedEllipse2D_first_coord_eq 0 (Real.pi / 3)
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 5)
  have hxmax_val : xmax 0 = Real.sqrt (31 / 8) := by
    rw [htrig_val] at hxmax_eq
    simpa using hxmax_eq
  have hxmax_H₂ : xmax ∈ H₂ := by
    rw [Optimization.mem_closedHalfSpace_iff, inner_fin2]
    simp [e₀, hxmax_val]
  have hint_H₁ : (interior (E₁ ∩ H₁)).Nonempty := by
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![7 / 5, -1]
    have hp_val :
        2 * (Real.cos (Real.pi / 3) * (p 0 - 0) + Real.sin (Real.pi / 3) * (p 1 - 0)) ^ 2 +
          (1 / 5 : ℝ) *
            (-Real.sin (Real.pi / 3) * (p 0 - 0) + Real.cos (Real.pi / 3) * (p 1 - 0)) ^ 2 < 1 := by
      rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsqrt3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by
        nlinarith [Real.sqrt_nonneg 3]
      have hp0 : p 0 = 7 / 5 := by simp [p]
      have hp1 : p 1 = -1 := by simp [p]
      rw [hp0, hp1]
      have hexpand :
          2 * ((1 / 2 : ℝ) * (7 / 5 - 0) + Real.sqrt 3 / 2 * (-1 - 0)) ^ 2 +
            (1 / 5 : ℝ) * (-(Real.sqrt 3 / 2) * (7 / 5 - 0) + 1 / 2 * (-1 - 0)) ^ 2 =
            706 / 250 - 63 / 50 * Real.sqrt 3 := by
        have hpol :
            2 * ((1 / 2 : ℝ) * (7 / 5 - 0) + Real.sqrt 3 / 2 * (-1 - 0)) ^ 2 +
              (1 / 5 : ℝ) * (-(Real.sqrt 3 / 2) * (7 / 5 - 0) + 1 / 2 * (-1 - 0)) ^ 2 =
              103 / 100 - 63 / 50 * Real.sqrt 3 + 299 / 500 * Real.sqrt 3 ^ 2 := by ring
        rw [hpol, hsq3]
        linarith
      rw [hexpand]
      linarith
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      2 * (Real.cos (Real.pi / 3) * (x 0 - 0) + Real.sin (Real.pi / 3) * (x 1 - 0)) ^ 2 +
        (1 / 5 : ℝ) *
          (-Real.sin (Real.pi / 3) * (x 0 - 0) + Real.cos (Real.pi / 3) * (x 1 - 0)) ^ 2
    have hf_cont : Continuous f := by
      have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
        PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
      have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
        PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
      fun_prop
    have hg_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | f x < 1 ∧ 13 / 10 < x 0}
    have hU_open : IsOpen U :=
      (isOpen_lt hf_cont continuous_const).inter (isOpen_lt continuous_const hg_cont)
    have hpU : p ∈ U := ⟨hp_val, by simp [p]; norm_num⟩
    have hU_sub : U ⊆ E₁ ∩ H₁ := by
      intro x hx
      refine ⟨mem_rotatedEllipse2D_iff.mpr hx.1.le, ?_⟩
      rw [Optimization.mem_closedHalfSpace_iff, inner_fin2]
      simp [e₀, hx.2.le]
    exact ⟨p, mem_interior.mpr ⟨U, hU_sub, hU_open, hpU⟩⟩
  have hint_H₂ : interior (E₁ ∩ H₂) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_interior] at hx
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := hx
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU_open x hxU
    have hx_le : x 0 ≤ Real.sqrt (31 / 8) := hmax_le x (hU_sub hxU).1
    have hx_ge : Real.sqrt (31 / 8) ≤ x 0 := by
      have h := (hU_sub hxU).2
      rw [Optimization.mem_closedHalfSpace_iff, inner_fin2] at h
      simpa [e₀] using h
    let y : EuclideanSpace ℝ (Fin 2) := x + (r / 2) • e₀
    have hy_ball : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, show y - x = (r / 2) • e₀ by simp [y], norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have he₀_norm : ‖e₀‖ = 1 := by
        have hsq : ‖e₀‖ ^ 2 = 1 := by rw [norm_sq_fin2]; simp [e₀]
        nlinarith [norm_nonneg e₀]
      rw [he₀_norm, mul_one]
      linarith
    have hy_E₁ : y ∈ E₁ := (hU_sub (hr_ball hy_ball)).1
    have hy0_gt : Real.sqrt (31 / 8) < y 0 := by
      have hy0 : y 0 = x 0 + r / 2 := by simp [y, e₀]
      linarith
    exact not_le_of_gt hy0_gt (hmax_le y hy_E₁)
  exact ⟨hE₁_cmp, hE₁_conv, hH₁_cl, hH₁_conv, hH₂_cl, hH₂_conv,
    hmax_le, ⟨xmax, hxmax_E₁, hxmax_val⟩, hint_H₁, ⟨xmax, hxmax_E₁, hxmax_H₂⟩, hint_H₂⟩

/-- Convergence applicability of Corollary 8 (`corollary8_apdr_exact_second_proj`) to the Section 5
ellipse/half-space experiments `(E₁, H₁)` and `(E₁, H₂)` (with exact closed-form projection onto
the half-space and Conditional Gradient tolerances `ε_k = 0.245` or `ε_k = 0.120`). -/
theorem section5_corollary8_apdr_applicability :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let E₁ := rotatedEllipse2D 0 (Real.pi / 3) 2 (1 / 5)
    let H₁ := Optimization.closedHalfSpace e₀ (13 / 10)
    let H₂ := Optimization.closedHalfSpace e₀ (Real.sqrt (31 / 8))
    ∀ B ∈ ({H₁, H₂} : Set (Set (EuclideanSpace ℝ (Fin 2)))),
      ∀ {ε : ℕ → ℝ}, (∀ k : ℕ, 0 ≤ ε k) →
        (∀ k : ℕ, ε (k + 1) ≤ 49 / 200) →
        ∀ {x yA yB : ℕ → EuclideanSpace ℝ (Fin 2)},
          yA 0 ∈ E₁ → yB 0 ∈ B →
          (∀ k : ℕ,
            yA (k + 1) ∈ Optimization.inexactProjSet E₁ (ε (k + 1)) (yA k) (yB k) (x (k + 1))) →
          (∀ k : ℕ,
            yB (k + 1) = Optimization.convexProj B ((2 : ℝ) • yA (k + 1) - x (k + 1))) →
          (∀ k : ℕ, x (k + 2) = x (k + 1) + yB (k + 1) - yA (k + 1)) →
          ∃ xStar ∈ Function.fixedPoints (Optimization.douglasRachfordOp E₁ B),
            Filter.Tendsto x Filter.atTop (𝓝 xStar) ∧
            Filter.Tendsto yA Filter.atTop (𝓝 (Optimization.convexProj E₁ xStar)) ∧
            Optimization.convexProj E₁ xStar ∈ E₁ ∩ B := by
  intro e₀ E₁ H₁ H₂ B hB ε hε hε_le x yA yB hyA0 hyB0 hyA_step hyB_exact hx_step
  obtain ⟨hE₁_cmp, hE₁_conv, hH₁_cl, hH₁_conv, hH₂_cl, hH₂_conv,
    -, -, hint_H₁, hE₁H₂, -⟩ := section5_ellipse_halfSpace_geometries
  have hsum_le : ∀ k : ℕ, 2 * ε (k + 1) ≤ 49 / 100 := by
    intro k
    linarith [hε_le k]
  rcases hB with rfl | rfl
  · exact corollary8_apdr_exact_second_proj hE₁_cmp hE₁_conv hH₁_cl hH₁_conv
      (hint_H₁.mono interior_subset) hε hsum_le (by norm_num) hyA0 hyB0
      hyA_step hyB_exact hx_step
  · exact corollary8_apdr_exact_second_proj hE₁_cmp hE₁_conv hH₂_cl hH₂_conv
      hE₁H₂ hε hsum_le (by norm_num) hyA0 hyB0 hyA_step hyB_exact hx_step

private lemma mem_interior_rotatedEllipse2D_of_lt {z p : EuclideanSpace ℝ (Fin 2)} {θ α β : ℝ}
    (hp : α * (Real.cos θ * (p 0 - z 0) + Real.sin θ * (p 1 - z 1)) ^ 2 +
      β * (-Real.sin θ * (p 0 - z 0) + Real.cos θ * (p 1 - z 1)) ^ 2 < 1) :
    p ∈ interior (rotatedEllipse2D z θ α β) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    α * (Real.cos θ * (x 0 - z 0) + Real.sin θ * (x 1 - z 1)) ^ 2 +
      β * (-Real.sin θ * (x 0 - z 0) + Real.cos θ * (x 1 - z 1)) ^ 2
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hf_cont : Continuous f := by fun_prop
  exact mem_interior.mpr ⟨{x | f x < 1}, fun x hx ↦ mem_rotatedEllipse2D_iff.mpr hx.le,
    isOpen_lt hf_cont continuous_const, hp⟩

/-- Geometry and convergence applicability of Theorem 7 (`theorem7_apdr_yB_convergence`) to the
Section 5 two-ellipse experiment `(E₁, E₂)` (`main.tex` lines 373, 378, 384–390, with
`z₂ = (2.3, 1.5)` and `λ = 0.145 = 29 / 200`):
- `E₁ = rotatedEllipse2D 0 (π / 3) 2 (1 / 5)` and
  `E₂ = rotatedEllipse2D (23 / 10, 3 / 2) (π / 4) (29 / 100) (29 / 1000)` are compact and convex,
  and `(7 / 5, -1 / 5) ∈ interior (E₁ ∩ E₂)`.
- For all nonnegative tolerances satisfying `ε (k + 1) ≤ 49 / 200` and `δ (k + 1) ≤ 49 / 200`
  (covering `0.245`, `0.120`, and `0`), any trajectory satisfying
  `Optimization.IsInexactDRSeq E₁ E₂ ε δ x yA yB` converges to a fixed point
  `xStar ∈ Function.fixedPoints (Optimization.douglasRachfordOp E₁ E₂)`, and both `yA` and `yB`
  converge to `Optimization.convexProj E₁ xStar ∈ E₁ ∩ E₂`. -/
theorem section5_two_ellipses_geometries_and_applicability :
    let E₁ := rotatedEllipse2D 0 (Real.pi / 3) 2 (1 / 5)
    let z₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![23 / 10, 3 / 2]
    let E₂ := rotatedEllipse2D z₂ (Real.pi / 4) (29 / 100) (29 / 1000)
    IsCompact E₁ ∧ Convex ℝ E₁ ∧ IsCompact E₂ ∧ Convex ℝ E₂ ∧
      (interior (E₁ ∩ E₂)).Nonempty ∧
      ∀ {ε δ : ℕ → ℝ}, (∀ k : ℕ, 0 ≤ ε k) → (∀ k : ℕ, 0 ≤ δ k) →
        (∀ k : ℕ, ε (k + 1) ≤ 49 / 200) → (∀ k : ℕ, δ (k + 1) ≤ 49 / 200) →
        ∀ {x yA yB : ℕ → EuclideanSpace ℝ (Fin 2)},
          Optimization.IsInexactDRSeq E₁ E₂ ε δ x yA yB →
          ∃ xStar ∈ Function.fixedPoints (Optimization.douglasRachfordOp E₁ E₂),
            Filter.Tendsto x Filter.atTop (𝓝 xStar) ∧
            Filter.Tendsto yA Filter.atTop (𝓝 (Optimization.convexProj E₁ xStar)) ∧
            Filter.Tendsto yB Filter.atTop (𝓝 (Optimization.convexProj E₁ xStar)) ∧
            Optimization.convexProj E₁ xStar ∈ E₁ ∩ E₂ := by
  intro E₁ z₂ E₂
  have hE₁_cmp : IsCompact E₁ :=
    isCompact_rotatedEllipse2D 0 (Real.pi / 3) (by norm_num) (by norm_num)
  have hE₁_conv : Convex ℝ E₁ :=
    convex_rotatedEllipse2D 0 (Real.pi / 3) (by norm_num) (by norm_num)
  have hE₂_cmp : IsCompact E₂ :=
    isCompact_rotatedEllipse2D z₂ (Real.pi / 4) (by norm_num) (by norm_num)
  have hE₂_conv : Convex ℝ E₂ :=
    convex_rotatedEllipse2D z₂ (Real.pi / 4) (by norm_num) (by norm_num)
  have hint_inter : (interior (E₁ ∩ E₂)).Nonempty := by
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![7 / 5, -1 / 5]
    have hp0 : p 0 = 7 / 5 := by simp [p]
    have hp1 : p 1 = -1 / 5 := by simp [p]
    have hpE₁ :
        2 * (Real.cos (Real.pi / 3) * (p 0 - 0) + Real.sin (Real.pi / 3) * (p 1 - 0)) ^ 2 +
          (1 / 5 : ℝ) *
            (-Real.sin (Real.pi / 3) * (p 0 - 0) + Real.cos (Real.pi / 3) * (p 1 - 0)) ^ 2 < 1 := by
      rw [Real.cos_pi_div_three, Real.sin_pi_div_three, hp0, hp1]
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsqrt3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by
        nlinarith [Real.sqrt_nonneg 3]
      have hexpand :
          2 * ((1 / 2 : ℝ) * (7 / 5 - 0) + Real.sqrt 3 / 2 * (-1 / 5 - 0)) ^ 2 +
            (1 / 5 : ℝ) *
              (-(Real.sqrt 3 / 2) * (7 / 5 - 0) + 1 / 2 * (-1 / 5 - 0)) ^ 2 =
            167 / 125 - 63 / 250 * Real.sqrt 3 := by
        have hpol :
            2 * ((1 / 2 : ℝ) * (7 / 5 - 0) + Real.sqrt 3 / 2 * (-1 / 5 - 0)) ^ 2 +
              (1 / 5 : ℝ) *
                (-(Real.sqrt 3 / 2) * (7 / 5 - 0) + 1 / 2 * (-1 / 5 - 0)) ^ 2 =
              491 / 500 - 63 / 250 * Real.sqrt 3 + 59 / 500 * Real.sqrt 3 ^ 2 := by ring
        rw [hpol, hsq3]
        linarith
      rw [hexpand]
      linarith
    have hpE₂ :
        (29 / 100 : ℝ) *
            (Real.cos (Real.pi / 4) * (p 0 - z₂ 0) + Real.sin (Real.pi / 4) * (p 1 - z₂ 1)) ^ 2 +
          (29 / 1000 : ℝ) *
            (-Real.sin (Real.pi / 4) * (p 0 - z₂ 0) +
              Real.cos (Real.pi / 4) * (p 1 - z₂ 1)) ^ 2 < 1 := by
      have hz0 : z₂ 0 = 23 / 10 := by simp [z₂]
      have hz1 : z₂ 1 = 3 / 2 := by simp [z₂]
      rw [Real.cos_pi_div_four, Real.sin_pi_div_four, hp0, hp1, hz0, hz1]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hval :
          (29 / 100 : ℝ) *
              (Real.sqrt 2 / 2 * (7 / 5 - 23 / 10) + Real.sqrt 2 / 2 * (-1 / 5 - 3 / 2)) ^ 2 +
            (29 / 1000 : ℝ) *
              (-(Real.sqrt 2 / 2) * (7 / 5 - 23 / 10) +
                Real.sqrt 2 / 2 * (-1 / 5 - 3 / 2)) ^ 2 = 123685 / 125000 := by
        have hpol :
            (29 / 100 : ℝ) *
                (Real.sqrt 2 / 2 * (7 / 5 - 23 / 10) + Real.sqrt 2 / 2 * (-1 / 5 - 3 / 2)) ^ 2 +
              (29 / 1000 : ℝ) *
                (-(Real.sqrt 2 / 2) * (7 / 5 - 23 / 10) +
                  Real.sqrt 2 / 2 * (-1 / 5 - 3 / 2)) ^ 2 =
              24737 / 50000 * Real.sqrt 2 ^ 2 := by ring
        rw [hpol, hsq2]
        norm_num
      rw [hval]
      norm_num
    refine ⟨p, ?_⟩
    rw [interior_inter]
    exact ⟨mem_interior_rotatedEllipse2D_of_lt hpE₁, mem_interior_rotatedEllipse2D_of_lt hpE₂⟩
  refine ⟨hE₁_cmp, hE₁_conv, hE₂_cmp, hE₂_conv, hint_inter, ?_⟩
  intro ε δ hε hδ hε_le hδ_le x yA yB hseq
  have hsum_le : ∀ k : ℕ, 2 * (ε (k + 1) + δ (k + 1)) ≤ 49 / 50 := by
    intro k
    linarith [hε_le k, hδ_le k]
  exact theorem7_apdr_yB_convergence hE₁_cmp hE₁_conv hE₂_cmp.isClosed hE₂_conv
    (hint_inter.mono interior_subset) hε hδ hsum_le (by norm_num) hseq

end Section5Experiments

end Papers.arxiv_2105_13005
