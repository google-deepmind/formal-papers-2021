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

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Analysis.Normed.Unbundled.AlgebraNorm
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# First-Order Error Analysis and Conditioning Prerequisites

This module formalizes Sections 1 and 2 of Uwe Naumann, *Numerical Stability of Tangents and
Adjoints of Implicit Functions* (`arXiv:2106.08714`, v1), establishing relative error norms,
first-order Taylor error models, stability of scalar/elementwise/outer products, cancellation
instability of addition and inner products, and condition-number relative error bounds for
matrix-vector products and systems of linear equations (both for arbitrary submultiplicative
norms via `Seminorm`/`AlgebraNorm`/`ContinuousLinearEquiv` and for `Matrix.l2CondNumber` and
`Matrix.linftyCondNumber`).

## Main declarations

- `Papers.arxiv_2106_08714.relErrorNorm`, `Papers.arxiv_2106_08714.relErrorWith`,
  `Papers.arxiv_2106_08714.condWith`, `Papers.arxiv_2106_08714.solver_relErrorNorm_eq`.
- `Papers.arxiv_2106_08714.firstOrderError`,
  `Papers.arxiv_2106_08714.hasFDerivAt_firstOrderError`,
  `Papers.arxiv_2106_08714.contDiffOn_two_taylor_remainder_bound`,
  `Papers.arxiv_2106_08714.continuousLinearMap_delta_eq_firstOrderError`.
- `Papers.arxiv_2106_08714.scalarMulFirstOrderDelta`,
  `Papers.arxiv_2106_08714.scalarMul_relErrorNorm_le`,
  `Papers.arxiv_2106_08714.erratum1_scalarMul_eq_counterexample`,
  `Papers.arxiv_2106_08714.scalarDivFirstOrderDelta`,
  `Papers.arxiv_2106_08714.scalarDiv_relErrorNorm_le`.
- `Papers.arxiv_2106_08714.hadamardVecMul`, `Papers.arxiv_2106_08714.hadamardMatMul`,
  `Papers.arxiv_2106_08714.hadamardVecDiv`, `Papers.arxiv_2106_08714.hadamardMatDiv`,
  `Papers.arxiv_2106_08714.outerProductFirstOrderDelta`,
  `Papers.arxiv_2106_08714.l2OpNorm_vecMulVec`,
  `Papers.arxiv_2106_08714.outerProduct_relErrorNorm_le`,
  `Papers.arxiv_2106_08714.outerProduct_relErrorNorm_eq_of_zero_left`.
- `Papers.arxiv_2106_08714.scalarAdd_relErrorNorm_tendsto_atTop`,
  `Papers.arxiv_2106_08714.scalarAdd_relErrorNorm_unbounded_of_bounded_relError`,
  `Papers.arxiv_2106_08714.scalarSub_relErrorNorm_tendsto_atTop`,
  `Papers.arxiv_2106_08714.innerProduct_relErrorNorm_unbounded`.
- `Papers.arxiv_2106_08714.matVecFirstOrderDelta`,
  `Papers.arxiv_2106_08714.cle_apply_relErrorNorm_le`,
  `Papers.arxiv_2106_08714.matVec_relErrorWith_le`,
  `Papers.arxiv_2106_08714.matVec_relErrorNorm_le_linftyCondNumber`,
  `Papers.arxiv_2106_08714.matVec_relErrorNorm_le_l2CondNumber`,
  `Papers.arxiv_2106_08714.matVec_finite_perturbation_relErrorNorm_le`,
  `Papers.arxiv_2106_08714.matVec_relErrorNorm_sharp_fin_two`.
- `Papers.arxiv_2106_08714.linSolveFirstOrderDelta`,
  `Papers.arxiv_2106_08714.cle_symm_apply_relErrorNorm_le`,
  `Papers.arxiv_2106_08714.linSolve_relErrorWith_le`,
  `Papers.arxiv_2106_08714.linSolve_relErrorNorm_le_linftyCondNumber`,
  `Papers.arxiv_2106_08714.linSolve_relErrorNorm_le_l2CondNumber`,
  `Papers.arxiv_2106_08714.linSolve_finite_perturbation_relErrorNorm_le`,
  `Papers.arxiv_2106_08714.linSolve_relErrorNorm_sharp_fin_two`.

## Source correspondence

- `paper.tex` (`arXiv:2106.08714`, v1):
  - Section 1 (relative error of a numerical solver `S`): `relErrorNorm`, `relErrorWith`,
    `solver_relErrorNorm_eq`.
  - Section 2, Eq. `(2.1)`: `firstOrderError`, `hasFDerivAt_firstOrderError`,
    `contDiffOn_two_taylor_remainder_bound`, `continuousLinearMap_delta_eq_firstOrderError`.
  - Section 2.1 (scalar multiplication, division, elementwise & outer products):
    `scalarMulFirstOrderDelta`, `scalarMul_relErrorNorm_le`,
    `erratum1_scalarMul_eq_counterexample`, `scalarDivFirstOrderDelta`,
    `scalarDiv_relErrorNorm_le`, `hadamardVecMul`, `hadamardMatMul`, `hadamardVecDiv`,
    `hadamardMatDiv`, `outerProductFirstOrderDelta`, `l2OpNorm_vecMulVec`,
    `outerProduct_relErrorNorm_le`, `outerProduct_relErrorNorm_eq_of_zero_left`.
  - Section 2.2 (cancellation instability of addition/subtraction/inner products):
    `scalarAdd_relErrorNorm_tendsto_atTop`,
    `scalarAdd_relErrorNorm_unbounded_of_bounded_relError`,
    `scalarSub_relErrorNorm_tendsto_atTop`, `innerProduct_relErrorNorm_unbounded`.
  - Section 2.3, Eq. `(2.2)`: `matVecFirstOrderDelta`, `cle_apply_relErrorNorm_le`,
    `matVec_relErrorWith_le`, `matVec_relErrorNorm_le_linftyCondNumber`,
    `matVec_relErrorNorm_le_l2CondNumber`, `matVec_finite_perturbation_relErrorNorm_le`,
    `matVec_relErrorNorm_sharp_fin_two`.
  - Section 2.4, Eq. `(2.3)`: `linSolveFirstOrderDelta`, `cle_symm_apply_relErrorNorm_le`,
    `linSolve_relErrorWith_le`, `linSolve_relErrorNorm_le_linftyCondNumber`,
    `linSolve_relErrorNorm_le_l2CondNumber`, `linSolve_finite_perturbation_relErrorNorm_le`,
    `linSolve_relErrorNorm_sharp_fin_two`.

## Implementation notes

- Section 2.1, line 176 of `paper.tex` (`arXiv:2106.08714`, v1):
  the displayed chain writes `|Δx₁/x₁ + Δx₂/x₂| = |Δx₁/x₁| + |Δx₂/x₂|` with equality instead of
  the triangle inequality `≤`; formalized in `erratum1_scalarMul_eq_counterexample` and
  repaired in `scalarMul_relErrorNorm_le`.
-/

public section

open Filter Set
open scoped Topology Matrix InnerProductSpace

namespace Papers.arxiv_2106_08714

/-! ### Section 1: Relative error norm of a primal approximation -/

section RelativeError

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The relative error norm `‖dx‖ / ‖x‖` of a perturbation `dx` relative to a base point `x`. -/
noncomputable def relErrorNorm (x dx : E) : ℝ := ‖dx‖ / ‖x‖

/-- Definitional unfolding of `relErrorNorm`. -/
theorem relErrorNorm_def (x dx : E) : relErrorNorm x dx = ‖dx‖ / ‖x‖ := by
  unfold relErrorNorm; rfl

/-- The relative error norm is always nonnegative. -/
theorem relErrorNorm_nonneg (x dx : E) : 0 ≤ relErrorNorm x dx :=
  div_nonneg (norm_nonneg dx) (norm_nonneg x)

/-- Zero perturbation gives zero relative error norm. -/
@[simp, grind =] theorem relErrorNorm_zero_right (x : E) : relErrorNorm x (0 : E) = 0 := by
  simp [relErrorNorm_def]

/-- Scaling the perturbation by a real scalar scales `relErrorNorm` by `|c|`. -/
theorem relErrorNorm_smul_right {E' : Type*} [SeminormedAddCommGroup E'] [NormedSpace ℝ E']
    (c : ℝ) (x dx : E') : relErrorNorm x (c • dx) = |c| * relErrorNorm x dx := by
  rw [relErrorNorm_def, relErrorNorm_def, norm_smul, Real.norm_eq_abs, mul_div_assoc]

/-- Relative error norm `ν dx / ν x` with respect to an arbitrary seminorm `ν`. -/
noncomputable def relErrorWith {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ν : Seminorm ℝ V) (x dx : V) : ℝ :=
  ν dx / ν x

/-- Definitional unfolding of `relErrorWith`. -/
theorem relErrorWith_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ν : Seminorm ℝ V) (x dx : V) : relErrorWith ν x dx = ν dx / ν x := by
  unfold relErrorWith; rfl

/-- `relErrorWith` is always nonnegative. -/
theorem relErrorWith_nonneg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ν : Seminorm ℝ V) (x dx : V) : 0 ≤ relErrorWith ν x dx :=
  div_nonneg (apply_nonneg ν dx) (apply_nonneg ν x)

/-- Zero perturbation gives zero `relErrorWith`. -/
@[simp, grind =] theorem relErrorWith_zero_right {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ν : Seminorm ℝ V) (x : V) : relErrorWith ν x 0 = 0 := by
  simp [relErrorWith_def]

/-- `relErrorWith` specialized to `normSeminorm ℝ V` coincides with `relErrorNorm`. -/
theorem relErrorWith_normSeminorm {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (x dx : V) : relErrorWith (normSeminorm ℝ V) x dx = relErrorNorm x dx := by
  rw [relErrorWith_def, relErrorNorm_def]; rfl

/-- Condition number `μ A * μ A⁻¹` with respect to an arbitrary algebra norm `μ` on matrices. -/
noncomputable def condWith {n : Type*} [Fintype n] [DecidableEq n]
    (μ : AlgebraNorm ℝ (Matrix n n ℝ)) (A : Matrix n n ℝ) : ℝ :=
  μ A * μ A⁻¹

/-- Definitional unfolding of `condWith`. -/
theorem condWith_def {n : Type*} [Fintype n] [DecidableEq n]
    (μ : AlgebraNorm ℝ (Matrix n n ℝ)) (A : Matrix n n ℝ) :
    condWith μ A = μ A * μ A⁻¹ := by
  unfold condWith; rfl

/-- `condWith` is always nonnegative. -/
theorem condWith_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (μ : AlgebraNorm ℝ (Matrix n n ℝ)) (A : Matrix n n ℝ) : 0 ≤ condWith μ A :=
  mul_nonneg (apply_nonneg μ A) (apply_nonneg μ A⁻¹)

/-- Relative error norm of a numerical solver `S` approximating an exact solution map `F` at `p`,
with absolute error `Δx = S p - F p`. -/
theorem solver_relErrorNorm_eq {P : Type*} (F S : P → E) (p : P) :
    relErrorNorm (F p) (S p - F p) = ‖S p - F p‖ / ‖F p‖ := by
  unfold relErrorNorm; rfl

end RelativeError

section GeneralSubmultiplicativeMatrixBounds

/-- Arbitrary submultiplicative-norm first-order relative error bound (Eq. `(2.2)`) for the
matrix-vector product `x = A · b`:
`ν (dA *ᵥ b + A *ᵥ db) / ν (A *ᵥ b) ≤ condWith μ A * (μ dA / μ A + ν db / ν b)`. -/
theorem matVec_relErrorWith_le {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (μ : AlgebraNorm ℝ (Matrix n n ℝ))
    (hν : ∀ v, ν v = 0 → v = 0)
    (hcompat : ∀ (M : Matrix n n ℝ) (v : n → ℝ), ν (M *ᵥ v) ≤ μ M * ν v)
    {A : Matrix n n ℝ} (hA : IsUnit A) (dA : Matrix n n ℝ)
    {b : n → ℝ} (hb : b ≠ 0) (db : n → ℝ) :
    relErrorWith ν (A *ᵥ b) (dA *ᵥ b + A *ᵥ db) ≤
      condWith μ A * (relErrorWith μ.toSeminorm A dA + relErrorWith ν b db) := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hAinv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hAne : A ≠ 0 := by
    intro h0
    have h1 : (1 : Matrix n n ℝ) = 0 := by rw [← hAinv_mul, h0, mul_zero]
    have hb0 : b = 0 := by rw [← Matrix.one_mulVec b, h1, Matrix.zero_mulVec]
    exact hb hb0
  have hAb_ne : A *ᵥ b ≠ 0 := by
    intro h0
    have hb0 : b = 0 := by
      calc b = (A⁻¹ * A) *ᵥ b := by rw [hAinv_mul, Matrix.one_mulVec]
        _ = A⁻¹ *ᵥ (A *ᵥ b) := (Matrix.mulVec_mulVec b A⁻¹ A).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    exact hb hb0
  have hb_pos : 0 < ν b := lt_of_le_of_ne (apply_nonneg ν b) (fun h ↦ hb (hν b h.symm))
  have hAb_pos : 0 < ν (A *ᵥ b) :=
    lt_of_le_of_ne (apply_nonneg ν (A *ᵥ b)) (fun h ↦ hAb_ne (hν _ h.symm))
  have hμA_pos : 0 < μ A :=
    lt_of_le_of_ne (apply_nonneg μ A) (fun h ↦ hAne (eq_zero_of_map_eq_zero μ h.symm))
  have hb_le : ν b ≤ μ A⁻¹ * ν (A *ᵥ b) := by
    have hinv : b = A⁻¹ *ᵥ (A *ᵥ b) := by
      rw [Matrix.mulVec_mulVec, hAinv_mul, Matrix.one_mulVec]
    conv_lhs => rw [hinv]
    exact hcompat A⁻¹ (A *ᵥ b)
  have hnum : ν (dA *ᵥ b + A *ᵥ db) ≤ μ dA * ν b + μ A * ν db :=
    (map_add_le_add ν _ _).trans (add_le_add (hcompat dA b) (hcompat A db))
  rw [relErrorWith_def, relErrorWith_def, relErrorWith_def, condWith_def]
  change ν (dA *ᵥ b + A *ᵥ db) / ν (A *ᵥ b) ≤
    μ A * μ A⁻¹ * (μ dA / μ A + ν db / ν b)
  have h1 : ν (dA *ᵥ b + A *ᵥ db) / ν (A *ᵥ b) ≤
      μ A⁻¹ * ((μ dA * ν b + μ A * ν db) / ν b) := by
    rw [div_le_iff₀ hAb_pos, mul_comm (μ A⁻¹), mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hb_pos]
    calc
      ν (dA *ᵥ b + A *ᵥ db) * ν b ≤ (μ dA * ν b + μ A * ν db) * ν b :=
        mul_le_mul_of_nonneg_right hnum hb_pos.le
      _ ≤ (μ dA * ν b + μ A * ν db) * (μ A⁻¹ * ν (A *ᵥ b)) :=
        mul_le_mul_of_nonneg_left hb_le (by positivity)
  refine h1.trans_eq ?_
  have hμA_ne : μ A ≠ 0 := hμA_pos.ne'
  have hb_ne : ν b ≠ 0 := hb_pos.ne'
  field_simp

/-- Arbitrary submultiplicative-norm first-order relative error bound (Eq. `(2.3)`) for a linear
system `A · x = b`:
`ν (A⁻¹ *ᵥ (db - dA *ᵥ x)) / ν x ≤ condWith μ A * (ν db / ν b + μ dA / μ A)`. -/
theorem linSolve_relErrorWith_le {n : Type*} [Fintype n] [DecidableEq n]
    (ν : Seminorm ℝ (n → ℝ)) (μ : AlgebraNorm ℝ (Matrix n n ℝ))
    (hν : ∀ v, ν v = 0 → v = 0)
    (hcompat : ∀ (M : Matrix n n ℝ) (v : n → ℝ), ν (M *ᵥ v) ≤ μ M * ν v)
    {A : Matrix n n ℝ} (hA : IsUnit A) (dA : Matrix n n ℝ)
    {x b : n → ℝ} (hAx : A *ᵥ x = b) (hx : x ≠ 0) (db : n → ℝ) :
    relErrorWith ν x (A⁻¹ *ᵥ (db - dA *ᵥ x)) ≤
      condWith μ A * (relErrorWith ν b db + relErrorWith μ.toSeminorm A dA) := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hAinv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hAne : A ≠ 0 := by
    intro h0
    have h1 : (1 : Matrix n n ℝ) = 0 := by rw [← hAinv_mul, h0, mul_zero]
    have hx0 : x = 0 := by rw [← Matrix.one_mulVec x, h1, Matrix.zero_mulVec]
    exact hx hx0
  have hb_ne : b ≠ 0 := by
    intro h0
    have hx0 : x = 0 := by
      calc x = (A⁻¹ * A) *ᵥ x := by rw [hAinv_mul, Matrix.one_mulVec]
        _ = A⁻¹ *ᵥ (A *ᵥ x) := (Matrix.mulVec_mulVec x A⁻¹ A).symm
        _ = 0 := by rw [hAx, h0, Matrix.mulVec_zero]
    exact hx hx0
  have hx_pos : 0 < ν x := lt_of_le_of_ne (apply_nonneg ν x) (fun h ↦ hx (hν x h.symm))
  have hb_pos : 0 < ν b := lt_of_le_of_ne (apply_nonneg ν b) (fun h ↦ hb_ne (hν b h.symm))
  have hμA_pos : 0 < μ A :=
    lt_of_le_of_ne (apply_nonneg μ A) (fun h ↦ hAne (eq_zero_of_map_eq_zero μ h.symm))
  have hb_le : ν b ≤ μ A * ν x := by rw [← hAx]; exact hcompat A x
  have hnum : ν (A⁻¹ *ᵥ (db - dA *ᵥ x)) ≤ μ A⁻¹ * (ν db + μ dA * ν x) := by
    calc
      ν (A⁻¹ *ᵥ (db - dA *ᵥ x)) ≤ μ A⁻¹ * ν (db - dA *ᵥ x) := hcompat A⁻¹ _
      _ ≤ μ A⁻¹ * (ν db + ν (dA *ᵥ x)) :=
        mul_le_mul_of_nonneg_left (map_sub_le_add ν _ _) (apply_nonneg μ A⁻¹)
      _ ≤ μ A⁻¹ * (ν db + μ dA * ν x) := by
        gcongr; exact hcompat dA x
  have h2 : ν db / (μ A * ν x) ≤ ν db / ν b :=
    div_le_div_of_nonneg_left (apply_nonneg ν db) hb_pos hb_le
  have hμAne : μ A ≠ 0 := hμA_pos.ne'
  have hxne : ν x ≠ 0 := hx_pos.ne'
  rw [relErrorWith_def, relErrorWith_def, relErrorWith_def, condWith_def]
  change ν (A⁻¹ *ᵥ (db - dA *ᵥ x)) / ν x ≤
    μ A * μ A⁻¹ * (ν db / ν b + μ dA / μ A)
  calc
    ν (A⁻¹ *ᵥ (db - dA *ᵥ x)) / ν x ≤
        (μ A⁻¹ * (ν db + μ dA * ν x)) / ν x :=
      div_le_div_of_nonneg_right hnum hx_pos.le
    _ = μ A * μ A⁻¹ * (ν db / (μ A * ν x) + μ dA / μ A) := by field_simp
    _ ≤ μ A * μ A⁻¹ * (ν db / ν b + μ dA / μ A) := by gcongr

end GeneralSubmultiplicativeMatrixBounds

section LinftyOperatorBounds

open scoped Matrix.Norms.Operator

private noncomputable def linftyOpAlgebraNorm {n : Type*} [Fintype n] [DecidableEq n] :
    AlgebraNorm ℝ (Matrix n n ℝ) where
  toFun := norm
  map_zero' := norm_zero
  add_le' := norm_add_le
  neg' := norm_neg
  mul_le' := norm_mul_le
  eq_zero_of_map_eq_zero' _ := norm_eq_zero.mp
  smul' r M := norm_smul r M

/-- First-order relative error bound (Eq. `(2.2)`) for the matrix-vector product `x = A · b` in
the `ℓ_∞` operator norm and `ℓ_∞` vector norm (`Matrix.linftyCondNumber`). -/
theorem matVec_relErrorNorm_le_linftyCondNumber {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) (dA : Matrix n n ℝ)
    {b : n → ℝ} (hb : b ≠ 0) (db : n → ℝ) :
    relErrorNorm (A *ᵥ b) (dA *ᵥ b + A *ᵥ db) ≤
      A.linftyCondNumber * (relErrorNorm A dA + relErrorNorm b db) := by
  have h := matVec_relErrorWith_le (normSeminorm ℝ (n → ℝ)) linftyOpAlgebraNorm
    (fun _ hv ↦ norm_eq_zero.mp hv) Matrix.linfty_opNorm_mulVec hA dA hb db
  rw [relErrorWith_normSeminorm, relErrorWith_normSeminorm, condWith_def, relErrorWith_def] at h
  change relErrorNorm (A *ᵥ b) (dA *ᵥ b + A *ᵥ db) ≤
    (‖A‖ * ‖A⁻¹‖) * (‖dA‖ / ‖A‖ + relErrorNorm b db) at h
  rwa [← Matrix.linftyCondNumber_def, ← relErrorNorm_def] at h

/-- First-order relative error bound (Eq. `(2.3)`) for a linear system `A · x = b` in the `ℓ_∞`
operator norm and `ℓ_∞` vector norm (`Matrix.linftyCondNumber`). -/
theorem linSolve_relErrorNorm_le_linftyCondNumber {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) (dA : Matrix n n ℝ)
    {x b : n → ℝ} (hAx : A *ᵥ x = b) (hx : x ≠ 0) (db : n → ℝ) :
    relErrorNorm x (A⁻¹ *ᵥ (db - dA *ᵥ x)) ≤
      A.linftyCondNumber * (relErrorNorm b db + relErrorNorm A dA) := by
  have h := linSolve_relErrorWith_le (normSeminorm ℝ (n → ℝ)) linftyOpAlgebraNorm
    (fun _ hv ↦ norm_eq_zero.mp hv) Matrix.linfty_opNorm_mulVec hA dA hAx hx db
  rw [relErrorWith_normSeminorm, relErrorWith_normSeminorm, condWith_def, relErrorWith_def] at h
  change relErrorNorm x (A⁻¹ *ᵥ (db - dA *ᵥ x)) ≤
    (‖A‖ * ‖A⁻¹‖) * (relErrorNorm b db + ‖dA‖ / ‖A‖) at h
  rwa [← Matrix.linftyCondNumber_def, ← relErrorNorm_def] at h

end LinftyOperatorBounds

open scoped Matrix.Norms.L2Operator

/-! ### Section 2: First-order Taylor error model -/

section FirstOrderModel

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- First-order error estimate `(df/dp)(p) · Δp` of a map `f : E → F` at `p` in direction `dp`. -/
noncomputable def firstOrderError (f : E → F) (p dp : E) : F := fderiv ℝ f p dp

/-- Definitional unfolding of `firstOrderError`. -/
theorem firstOrderError_def (f : E → F) (p dp : E) : firstOrderError f p dp = fderiv ℝ f p dp := by
  unfold firstOrderError; rfl

/-- If `f` has Fréchet derivative `f'` at `p`, the nonlinear increment `f (p + dp) - f p` agrees
with `f' dp` up to `o(‖dp‖)` as `dp → 0`. -/
theorem hasFDerivAt_firstOrderError {f : E → F} {f' : E →L[ℝ] F} {p : E}
    (hf : HasFDerivAt f f' p) :
    (fun dp ↦ f (p + dp) - f p - f' dp) =o[𝓝 0] (id : E → E) := by
  have htend : Tendsto (fun dp : E ↦ p + dp) (𝓝 (0 : E)) (𝓝 p) := by
    simpa using tendsto_const_nhds.add (tendsto_id (x := 𝓝 (0 : E)))
  have hcomp := hf.isLittleO.comp_tendsto htend
  simp only [Function.comp_def, add_sub_cancel_left] at hcomp
  exact hcomp

/-- For a `C²` map `f` on a convex ball `Metric.closedBall p r`, the Taylor remainder
`f (p + dp) - f p - firstOrderError f p dp` is bounded by `M * ‖dp‖ ^ 2`. -/
theorem contDiffOn_two_taylor_remainder_bound {f : E → F} {p : E} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M)
    (hf : ∀ z ∈ Metric.closedBall p r, ContDiffAt ℝ 2 f z)
    (hbound : ∀ z ∈ Metric.closedBall p r, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M) :
    ∀ dp : E, ‖dp‖ ≤ r → ‖f (p + dp) - f p - firstOrderError f p dp‖ ≤ M * ‖dp‖ ^ 2 := by
  intro dp hdp
  have hconv : Convex ℝ (Metric.closedBall p r) := convex_closedBall p r
  have hp_mem : p ∈ Metric.closedBall p r := Metric.mem_closedBall_self hr.le
  have hpdp_mem : p + dp ∈ Metric.closedBall p r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hdp
  have hf1 : ∀ z ∈ Metric.closedBall p r, DifferentiableAt ℝ f z := fun z hz ↦
    (hf z hz).differentiableAt (by decide)
  have hf2 : ∀ z ∈ Metric.closedBall p r, DifferentiableAt ℝ (fderiv ℝ f) z := fun z hz ↦
    ((hf z hz).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hlip : LipschitzOnWith ⟨M, hM⟩ (fderiv ℝ f) (Metric.closedBall p r) :=
    hconv.lipschitzOnWith_of_nnNorm_fderiv_le hf2 fun z hz ↦
      Subtype.mk_le_mk.mpr (hbound z hz)
  have hseg_sub := hconv.segment_subset hp_mem hpdp_mem
  have hseg : ∀ z ∈ segment ℝ p (p + dp), ‖fderiv ℝ f z - fderiv ℝ f p‖ ≤ M * ‖dp‖ := by
    intro z hz
    have hz_ball : z ∈ Metric.closedBall p r := hseg_sub hz
    rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
    have hzp : a • p + b • (p + dp) - p = b • dp := by
      have h1 : (a + b) • p = (1 : ℝ) • p := by rw [hab]
      calc
        a • p + b • (p + dp) - p = (a + b) • p + b • dp - p := by rw [add_smul, smul_add]; abel
        _ = b • dp := by rw [h1, one_smul, add_sub_cancel_left]
    have hnorm_zp : ‖a • p + b • (p + dp) - p‖ ≤ ‖dp‖ := by
      rw [hzp, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg dp) (by linarith)
    calc
      ‖fderiv ℝ f (a • p + b • (p + dp)) - fderiv ℝ f p‖ ≤
          M * ‖a • p + b • (p + dp) - p‖ := hlip.norm_sub_le hz_ball hp_mem
      _ ≤ M * ‖dp‖ := mul_le_mul_of_nonneg_left hnorm_zp hM
  have hmv :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z ↦ f z - fderiv ℝ f p z)
      (f' := fun z ↦ fderiv ℝ f z - fderiv ℝ f p)
      (fun z hz ↦ ((hf1 z (hseg_sub hz)).hasFDerivAt.sub
        (fderiv ℝ f p).hasFDerivAt).hasFDerivWithinAt)
      hseg (convex_segment p (p + dp)) (left_mem_segment ℝ p (p + dp))
      (right_mem_segment ℝ p (p + dp))
  have hsub_eq : (f (p + dp) - fderiv ℝ f p (p + dp)) - (f p - fderiv ℝ f p p) =
      f (p + dp) - f p - fderiv ℝ f p ((p + dp) - p) := by
    rw [map_sub]; abel
  rw [hsub_eq] at hmv
  simpa [firstOrderError_def, sq, mul_assoc] using hmv

/-- For any continuous linear map `L : E →L[ℝ] F`, the exact finite increment equals the
first-order error `firstOrderError L p dp` with zero remainder. -/
theorem continuousLinearMap_delta_eq_firstOrderError (L : E →L[ℝ] F) (p dp : E) :
    L (p + dp) - L p = firstOrderError L p dp := by
  rw [firstOrderError_def, L.fderiv, map_add, add_sub_cancel_left]

end FirstOrderModel

/-! ### Section 2.1: Scalar multiplication, division, Hadamard and outer products -/

section MultiplicativeStability

/-- First-order absolute error `Δx₁ · x₂ + x₁ · Δx₂` of scalar multiplication `y = x₁ · x₂`. -/
def scalarMulFirstOrderDelta (x₁ x₂ dx₁ dx₂ : ℝ) : ℝ := dx₁ * x₂ + x₁ * dx₂

/-- Definitional unfolding of `scalarMulFirstOrderDelta`. -/
theorem scalarMulFirstOrderDelta_def (x₁ x₂ dx₁ dx₂ : ℝ) :
    scalarMulFirstOrderDelta x₁ x₂ dx₁ dx₂ = dx₁ * x₂ + x₁ * dx₂ := by
  unfold scalarMulFirstOrderDelta; rfl

/-- First-order relative error bound for scalar multiplication `y = x₁ · x₂` with `x₁ ≠ 0` and
`x₂ ≠ 0`: `|δy| ≤ |δx₁| + |δx₂| ≤ 2 * max |δx₁| |δx₂|`. -/
theorem scalarMul_relErrorNorm_le {x₁ x₂ : ℝ} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (dx₁ dx₂ : ℝ) :
    relErrorNorm (x₁ * x₂) (scalarMulFirstOrderDelta x₁ x₂ dx₁ dx₂) ≤
        relErrorNorm x₁ dx₁ + relErrorNorm x₂ dx₂ ∧
      relErrorNorm (x₁ * x₂) (scalarMulFirstOrderDelta x₁ x₂ dx₁ dx₂) ≤
        2 * max (relErrorNorm x₁ dx₁) (relErrorNorm x₂ dx₂) := by
  have hsplit : (dx₁ * x₂ + x₁ * dx₂) / (x₁ * x₂) = dx₁ / x₁ + dx₂ / x₂ := by
    field_simp
  have hbound : relErrorNorm (x₁ * x₂) (scalarMulFirstOrderDelta x₁ x₂ dx₁ dx₂) ≤
      relErrorNorm x₁ dx₁ + relErrorNorm x₂ dx₂ := by
    rw [relErrorNorm_def, scalarMulFirstOrderDelta_def, Real.norm_eq_abs, Real.norm_eq_abs,
      ← abs_div, hsplit, relErrorNorm_def, relErrorNorm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, ← abs_div, ← abs_div]
    exact abs_add_le (dx₁ / x₁) (dx₂ / x₂)
  refine ⟨hbound, hbound.trans ?_⟩
  have h1 := le_max_left (relErrorNorm x₁ dx₁) (relErrorNorm x₂ dx₂)
  have h2 := le_max_right (relErrorNorm x₁ dx₁) (relErrorNorm x₂ dx₂)
  linarith

/-- Concrete counterexample to the equality `|Δx₁/x₁ + Δx₂/x₂| = |Δx₁/x₁| + |Δx₂/x₂|` written in
Section 2.1 (line 176) of `arXiv:2106.08714` v1: at `x₁ = x₂ = 1`, `Δx₁ = 1`, `Δx₂ = -1`, the
left-hand side vanishes while the right-hand side equals `2`. -/
theorem erratum1_scalarMul_eq_counterexample :
    let x₁ : ℝ := 1
    let x₂ : ℝ := 1
    let dx₁ : ℝ := 1
    let dx₂ : ℝ := -1
    x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ |dx₁ / x₁ + dx₂ / x₂| ≠ |dx₁ / x₁| + |dx₂ / x₂| := by
  norm_num

/-- First-order absolute error `(Δx₁ · x₂ - x₁ · Δx₂) / x₂²` of scalar division `y = x₁ / x₂`. -/
noncomputable def scalarDivFirstOrderDelta (x₁ x₂ dx₁ dx₂ : ℝ) : ℝ :=
  (dx₁ * x₂ - x₁ * dx₂) / x₂ ^ 2

/-- Definitional unfolding of `scalarDivFirstOrderDelta`. -/
theorem scalarDivFirstOrderDelta_def (x₁ x₂ dx₁ dx₂ : ℝ) :
    scalarDivFirstOrderDelta x₁ x₂ dx₁ dx₂ = (dx₁ * x₂ - x₁ * dx₂) / x₂ ^ 2 := by
  unfold scalarDivFirstOrderDelta; rfl

/-- First-order relative error bound for scalar division `y = x₁ / x₂` with `x₁ ≠ 0` and
`x₂ ≠ 0`: `|δy| ≤ |δx₁| + |δx₂|`. -/
theorem scalarDiv_relErrorNorm_le {x₁ x₂ : ℝ} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (dx₁ dx₂ : ℝ) :
    relErrorNorm (x₁ / x₂) (scalarDivFirstOrderDelta x₁ x₂ dx₁ dx₂) ≤
      relErrorNorm x₁ dx₁ + relErrorNorm x₂ dx₂ := by
  have hsplit : ((dx₁ * x₂ - x₁ * dx₂) / x₂ ^ 2) / (x₁ / x₂) = dx₁ / x₁ - dx₂ / x₂ := by
    field_simp
  rw [relErrorNorm_def, scalarDivFirstOrderDelta_def, Real.norm_eq_abs, Real.norm_eq_abs,
    ← abs_div, hsplit, relErrorNorm_def, relErrorNorm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, ← abs_div, ← abs_div, sub_eq_add_neg, ← abs_neg (dx₂ / x₂)]
  exact abs_add_le (dx₁ / x₁) (-(dx₂ / x₂))

/-- Entrywise (Hadamard) product of two indexed vectors `u, v : ι → ℝ`. -/
def hadamardVecMul {ι : Type*} (u v : ι → ℝ) : ι → ℝ := fun i ↦ u i * v i

/-- Entrywise (Hadamard) product of two matrices `A, B : Matrix m n ℝ`. -/
def hadamardMatMul {m n : Type*} (A B : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ A i j * B i j

/-- Entrywise (Hadamard) division of two indexed vectors `u, v : ι → ℝ`. -/
noncomputable def hadamardVecDiv {ι : Type*} (u v : ι → ℝ) : ι → ℝ := fun i ↦ u i / v i

/-- Entrywise (Hadamard) division of two matrices `A, B : Matrix m n ℝ`. -/
noncomputable def hadamardMatDiv {m n : Type*} (A B : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ A i j / B i j

@[simp, grind =] theorem hadamardVecMul_apply {ι : Type*} (u v : ι → ℝ) (i : ι) :
    hadamardVecMul u v i = u i * v i := by
  unfold hadamardVecMul; rfl

@[simp, grind =] theorem hadamardMatMul_apply {m n : Type*} (A B : Matrix m n ℝ) (i : m) (j : n) :
    hadamardMatMul A B i j = A i j * B i j := by
  unfold hadamardMatMul; rfl

@[simp, grind =] theorem hadamardVecDiv_apply {ι : Type*} (u v : ι → ℝ) (i : ι) :
    hadamardVecDiv u v i = u i / v i := by
  unfold hadamardVecDiv; rfl

@[simp, grind =] theorem hadamardMatDiv_apply {m n : Type*} (A B : Matrix m n ℝ) (i : m) (j : n) :
    hadamardMatDiv A B i j = A i j / B i j := by
  unfold hadamardMatDiv; rfl

/-- Entrywise relative error stability for Hadamard vector multiplication. -/
theorem hadamardVecMul_entry_relErrorNorm_le {ι : Type*} {u v : ι → ℝ}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (du dv : ι → ℝ) (i : ι) :
    relErrorNorm (hadamardVecMul u v i)
        (scalarMulFirstOrderDelta (u i) (v i) (du i) (dv i)) ≤
      relErrorNorm (u i) (du i) + relErrorNorm (v i) (dv i) :=
  (scalarMul_relErrorNorm_le (hu i) (hv i) (du i) (dv i)).1

/-- Entrywise relative error stability for Hadamard matrix multiplication. -/
theorem hadamardMatMul_entry_relErrorNorm_le {m n : Type*} {A B : Matrix m n ℝ}
    (hA : ∀ i j, A i j ≠ 0) (hB : ∀ i j, B i j ≠ 0) (dA dB : Matrix m n ℝ) (i : m) (j : n) :
    relErrorNorm (hadamardMatMul A B i j)
        (scalarMulFirstOrderDelta (A i j) (B i j) (dA i j) (dB i j)) ≤
      relErrorNorm (A i j) (dA i j) + relErrorNorm (B i j) (dB i j) :=
  (scalarMul_relErrorNorm_le (hA i j) (hB i j) (dA i j) (dB i j)).1

/-- Entrywise relative error stability for Hadamard vector division. -/
theorem hadamardVecDiv_entry_relErrorNorm_le {ι : Type*} {u v : ι → ℝ}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) (du dv : ι → ℝ) (i : ι) :
    relErrorNorm (hadamardVecDiv u v i)
        (scalarDivFirstOrderDelta (u i) (v i) (du i) (dv i)) ≤
      relErrorNorm (u i) (du i) + relErrorNorm (v i) (dv i) :=
  scalarDiv_relErrorNorm_le (hu i) (hv i) (du i) (dv i)

/-- Entrywise relative error stability for Hadamard matrix division. -/
theorem hadamardMatDiv_entry_relErrorNorm_le {m n : Type*} {A B : Matrix m n ℝ}
    (hA : ∀ i j, A i j ≠ 0) (hB : ∀ i j, B i j ≠ 0) (dA dB : Matrix m n ℝ) (i : m) (j : n) :
    relErrorNorm (hadamardMatDiv A B i j)
        (scalarDivFirstOrderDelta (A i j) (B i j) (dA i j) (dB i j)) ≤
      relErrorNorm (A i j) (dA i j) + relErrorNorm (B i j) (dB i j) :=
  scalarDiv_relErrorNorm_le (hA i j) (hB i j) (dA i j) (dB i j)

/-- First-order absolute error `Δu · vᵀ + u · Δvᵀ` of an outer product `u · vᵀ`. -/
def outerProductFirstOrderDelta {m n : Type*} (u du : m → ℝ) (v dv : n → ℝ) : Matrix m n ℝ :=
  Matrix.vecMulVec du v + Matrix.vecMulVec u dv

/-- Definitional unfolding of `outerProductFirstOrderDelta`. -/
theorem outerProductFirstOrderDelta_def {m n : Type*} (u du : m → ℝ) (v dv : n → ℝ) :
    outerProductFirstOrderDelta u du v dv = Matrix.vecMulVec du v + Matrix.vecMulVec u dv := by
  unfold outerProductFirstOrderDelta; rfl

/-- Exact `L²` operator norm of the rank-at-most-one outer product `Matrix.vecMulVec u.ofLp v.ofLp`
equals `‖u‖ * ‖v‖`. -/
theorem l2OpNorm_vecMulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    ‖Matrix.vecMulVec u.ofLp v.ofLp‖ = ‖u‖ * ‖v‖ := by
  classical
  have hact : ∀ w : EuclideanSpace ℝ n,
      (Matrix.vecMulVec u.ofLp v.ofLp).toEuclideanLin w = ⟪v, w⟫_ℝ • u := by
    intro w
    apply WithLp.ofLp_injective 2
    ext i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply', starRingEnd_apply,
      star_trivial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Matrix.l2_opNorm_def]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    change ‖(Matrix.vecMulVec u.ofLp v.ofLp).toEuclideanLin w‖ ≤ ‖u‖ * ‖v‖ * ‖w‖
    rw [hact, norm_smul, Real.norm_eq_abs]
    calc
      |⟪v, w⟫_ℝ| * ‖u‖ ≤ (‖v‖ * ‖w‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v w) (norm_nonneg u)
      _ = ‖u‖ * ‖v‖ * ‖w‖ := by ring
  · by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hle := ContinuousLinearMap.le_opNorm
        ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
          (Matrix.vecMulVec u.ofLp v.ofLp)) v
      change ‖(Matrix.vecMulVec u.ofLp v.ofLp).toEuclideanLin v‖ ≤
        ‖Matrix.vecMulVec u.ofLp v.ofLp‖ * ‖v‖ at hle
      rw [hact, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg ‖v‖), sq, mul_assoc, mul_comm ‖v‖ ‖u‖, ← mul_assoc] at hle
      rw [mul_comm ‖v‖ ‖u‖] at hle
      exact le_of_mul_le_mul_right hle hv_pos

/-- Relative error stability of the outer product `u · vᵀ` in the `L²` operator norm: for
nonzero `u` and `v`,
`relErrorNorm (u vᵀ) (Δu vᵀ + u Δvᵀ) ≤ relErrorNorm u Δu + relErrorNorm v Δv`. -/
theorem outerProduct_relErrorNorm_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {u : EuclideanSpace ℝ m} {v : EuclideanSpace ℝ n}
    (hu : u ≠ 0) (hv : v ≠ 0) (du : EuclideanSpace ℝ m) (dv : EuclideanSpace ℝ n) :
    relErrorNorm (Matrix.vecMulVec u.ofLp v.ofLp)
        (outerProductFirstOrderDelta u.ofLp du.ofLp v.ofLp dv.ofLp) ≤
      relErrorNorm u du + relErrorNorm v dv := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [relErrorNorm_def, outerProductFirstOrderDelta_def, l2OpNorm_vecMulVec, relErrorNorm_def,
    relErrorNorm_def]
  have htri : ‖Matrix.vecMulVec du.ofLp v.ofLp + Matrix.vecMulVec u.ofLp dv.ofLp‖ ≤
      ‖du‖ * ‖v‖ + ‖u‖ * ‖dv‖ := by
    calc
      ‖Matrix.vecMulVec du.ofLp v.ofLp + Matrix.vecMulVec u.ofLp dv.ofLp‖ ≤
          ‖Matrix.vecMulVec du.ofLp v.ofLp‖ + ‖Matrix.vecMulVec u.ofLp dv.ofLp‖ :=
        norm_add_le _ _
      _ = ‖du‖ * ‖v‖ + ‖u‖ * ‖dv‖ := by rw [l2OpNorm_vecMulVec, l2OpNorm_vecMulVec]
  calc
    ‖Matrix.vecMulVec du.ofLp v.ofLp + Matrix.vecMulVec u.ofLp dv.ofLp‖ / (‖u‖ * ‖v‖) ≤
        (‖du‖ * ‖v‖ + ‖u‖ * ‖dv‖) / (‖u‖ * ‖v‖) :=
      div_le_div_of_nonneg_right htri (mul_pos hu_pos hv_pos).le
    _ = ‖du‖ / ‖u‖ + ‖dv‖ / ‖v‖ := by
      have hu_ne : ‖u‖ ≠ 0 := hu_pos.ne'
      have hv_ne : ‖v‖ ≠ 0 := hv_pos.ne'
      field_simp

/-- When the left vector has zero error (`du = 0`), the relative error of the outer product
`u · vᵀ` equals `relErrorNorm v dv` identically. -/
theorem outerProduct_relErrorNorm_eq_of_zero_left {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {u : EuclideanSpace ℝ m} (hu : u ≠ 0) (v dv : EuclideanSpace ℝ n) :
    relErrorNorm (Matrix.vecMulVec u.ofLp v.ofLp)
        (outerProductFirstOrderDelta u.ofLp 0 v.ofLp dv.ofLp) =
      relErrorNorm v dv := by
  have hu_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hzero : Matrix.vecMulVec (0 : m → ℝ) v.ofLp = 0 := by ext i j; simp
  rw [relErrorNorm_def, outerProductFirstOrderDelta_def, hzero, zero_add, l2OpNorm_vecMulVec,
    l2OpNorm_vecMulVec, relErrorNorm_def]
  field_simp

/-- Relative error stability of the outer product `u · vᵀ` for arbitrary definite vector norms
`νm`, `νn` and an outer-product-compatible matrix seminorm `μ` satisfying
`μ (Matrix.vecMulVec u v) = νm u * νn v`:
`relErrorWith μ (u vᵀ) (Δu vᵀ + u Δvᵀ) ≤ relErrorWith νm u Δu + relErrorWith νn v Δv`. -/
theorem outerProduct_relErrorWith_le {m n : Type*}
    (νm : Seminorm ℝ (m → ℝ)) (νn : Seminorm ℝ (n → ℝ)) (μ : Seminorm ℝ (Matrix m n ℝ))
    (hνm : ∀ u, νm u = 0 → u = 0) (hνn : ∀ v, νn v = 0 → v = 0)
    (houter : ∀ (u : m → ℝ) (v : n → ℝ), μ (Matrix.vecMulVec u v) = νm u * νn v)
    {u : m → ℝ} {v : n → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (du : m → ℝ) (dv : n → ℝ) :
    relErrorWith μ (Matrix.vecMulVec u v) (outerProductFirstOrderDelta u du v dv) ≤
      relErrorWith νm u du + relErrorWith νn v dv := by
  have hu_pos : 0 < νm u :=
    lt_of_le_of_ne (apply_nonneg νm u) (Ne.symm fun h ↦ hu (hνm u h))
  have hv_pos : 0 < νn v :=
    lt_of_le_of_ne (apply_nonneg νn v) (Ne.symm fun h ↦ hv (hνn v h))
  rw [relErrorWith_def, outerProductFirstOrderDelta_def, houter, relErrorWith_def, relErrorWith_def]
  have htri : μ (Matrix.vecMulVec du v + Matrix.vecMulVec u dv) ≤ νm du * νn v + νm u * νn dv := by
    calc
      μ (Matrix.vecMulVec du v + Matrix.vecMulVec u dv) ≤
          μ (Matrix.vecMulVec du v) + μ (Matrix.vecMulVec u dv) := map_add_le_add μ _ _
      _ = νm du * νn v + νm u * νn dv := by rw [houter, houter]
  calc
    μ (Matrix.vecMulVec du v + Matrix.vecMulVec u dv) / (νm u * νn v) ≤
        (νm du * νn v + νm u * νn dv) / (νm u * νn v) :=
      div_le_div_of_nonneg_right htri (mul_pos hu_pos hv_pos).le
    _ = νm du / νm u + νn dv / νn v := by
      have hu_ne : νm u ≠ 0 := hu_pos.ne'
      have hv_ne : νn v ≠ 0 := hv_pos.ne'
      field_simp

/-- When the left vector has zero error (`du = 0`), the relative error of the outer product
`u · vᵀ` in an outer-product-compatible matrix norm equals `relErrorWith νn v dv` identically. -/
theorem outerProduct_relErrorWith_eq_of_zero_left {m n : Type*}
    (νm : Seminorm ℝ (m → ℝ)) (νn : Seminorm ℝ (n → ℝ)) (μ : Seminorm ℝ (Matrix m n ℝ))
    (hνm : ∀ u, νm u = 0 → u = 0)
    (houter : ∀ (u : m → ℝ) (v : n → ℝ), μ (Matrix.vecMulVec u v) = νm u * νn v)
    {u : m → ℝ} (hu : u ≠ 0) (v dv : n → ℝ) :
    relErrorWith μ (Matrix.vecMulVec u v) (outerProductFirstOrderDelta u 0 v dv) =
      relErrorWith νn v dv := by
  have hu_ne : νm u ≠ 0 := fun h ↦ hu (hνm u h)
  have hzero : Matrix.vecMulVec (0 : m → ℝ) v = 0 := by ext i j; simp
  rw [relErrorWith_def, outerProductFirstOrderDelta_def, hzero, zero_add, houter, houter,
    relErrorWith_def]
  field_simp

end MultiplicativeStability

/-! ### Section 2.2: Cancellation instability of addition, subtraction, and inner products -/

section AdditiveInstability

/-- First-order absolute error `Δx₁ + Δx₂` of scalar addition `y = x₁ + x₂`. -/
def scalarAddFirstOrderDelta (dx₁ dx₂ : ℝ) : ℝ := dx₁ + dx₂

/-- Definitional unfolding of `scalarAddFirstOrderDelta`. -/
theorem scalarAddFirstOrderDelta_def (dx₁ dx₂ : ℝ) :
    scalarAddFirstOrderDelta dx₁ dx₂ = dx₁ + dx₂ := by
  unfold scalarAddFirstOrderDelta; rfl

/-- Cancellation blow-up for scalar addition: for fixed `x₂` and `dx₁ + dx₂ ≠ 0`, as
`x₁ → -x₂` along `x₁ ≠ -x₂`, `relErrorNorm (x₁ + x₂) (dx₁ + dx₂) → +∞`. -/
theorem scalarAdd_relErrorNorm_tendsto_atTop (x₂ : ℝ) {dx₁ dx₂ : ℝ} (hsum : dx₁ + dx₂ ≠ 0) :
    Tendsto (fun x₁ : ℝ ↦ relErrorNorm (x₁ + x₂) (scalarAddFirstOrderDelta dx₁ dx₂))
      (𝓝[≠] (-x₂)) atTop := by
  have hc : 0 < |dx₁ + dx₂| := abs_pos.mpr hsum
  have hrew : (fun x₁ : ℝ ↦ relErrorNorm (x₁ + x₂) (scalarAddFirstOrderDelta dx₁ dx₂)) =
      fun x₁ ↦ |dx₁ + dx₂| * |x₁ - -x₂|⁻¹ := by
    funext x₁
    rw [relErrorNorm_def, scalarAddFirstOrderDelta_def, Real.norm_eq_abs, Real.norm_eq_abs,
      sub_neg_eq_add, div_eq_mul_inv]
  rw [hrew]
  refine Filter.Tendsto.const_mul_atTop hc ?_
  exact (tendsto_norm_sub_self_nhdsNE (-x₂)).inv_tendsto_nhdsGT_zero

/-- Even when both summands have arbitrarily small relative errors `≤ ε` (for any `ε > 0`), the
relative error of their sum `x₁ + x₂` can exceed any threshold `M`. -/
theorem scalarAdd_relErrorNorm_unbounded_of_bounded_relError {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ x₁ x₂ dx₁ dx₂ : ℝ, x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₁ + x₂ ≠ 0 ∧
      relErrorNorm x₁ dx₁ ≤ ε ∧ relErrorNorm x₂ dx₂ ≤ ε ∧
      M < relErrorNorm (x₁ + x₂) (scalarAddFirstOrderDelta dx₁ dx₂) := by
  let δ : ℝ := min (1 / 2) (ε / (max M 0 + 1))
  have hden : 0 < max M 0 + 1 := by linarith [le_max_right M 0]
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hden)
  have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨1, δ - 1, ε, 0, one_ne_zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; linarith
  · intro h0; linarith
  · simp [relErrorNorm_def, abs_of_pos hε]
  · simp [relErrorNorm_def, hε.le]
  · have hsum : (1 : ℝ) + (δ - 1) = δ := by ring
    rw [relErrorNorm_def, scalarAddFirstOrderDelta_def, hsum, add_zero, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hε, abs_of_pos hδ_pos]
    have hδ_le : δ ≤ ε / (max M 0 + 1) := min_le_right _ _
    have hdiv : max M 0 + 1 ≤ ε / δ := by
      rw [le_div_iff₀ hδ_pos]
      have := (le_div_iff₀ hden).mp hδ_le
      linarith
    linarith [le_max_left M 0]

/-- Cancellation blow-up for scalar subtraction: for fixed `x₂` and `dx₁ - dx₂ ≠ 0`, as
`x₁ → x₂` along `x₁ ≠ x₂`, `relErrorNorm (x₁ - x₂) (dx₁ - dx₂) → +∞`. -/
theorem scalarSub_relErrorNorm_tendsto_atTop (x₂ : ℝ) {dx₁ dx₂ : ℝ} (hdiff : dx₁ - dx₂ ≠ 0) :
    Tendsto (fun x₁ : ℝ ↦ relErrorNorm (x₁ - x₂) (dx₁ - dx₂)) (𝓝[≠] x₂) atTop := by
  have hc : 0 < |dx₁ - dx₂| := abs_pos.mpr hdiff
  have hrew : (fun x₁ : ℝ ↦ relErrorNorm (x₁ - x₂) (dx₁ - dx₂)) =
      fun x₁ ↦ |dx₁ - dx₂| * |x₁ - x₂|⁻¹ := by
    funext x₁
    rw [relErrorNorm_def, Real.norm_eq_abs, Real.norm_eq_abs, div_eq_mul_inv]
  rw [hrew]
  exact Filter.Tendsto.const_mul_atTop hc (tendsto_norm_sub_self_nhdsNE x₂).inv_tendsto_nhdsGT_zero

/-- Cancellation instability extends to inner products on `EuclideanSpace ℝ (Fin 2)`: even with
input relative errors `≤ ε`, the first-order relative error of `⟪u, v⟫` can exceed any `M`. -/
theorem innerProduct_relErrorNorm_unbounded {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ u v du dv : EuclideanSpace ℝ (Fin 2),
      u ≠ 0 ∧ v ≠ 0 ∧ ⟪u, v⟫_ℝ ≠ 0 ∧
      relErrorNorm u du ≤ ε ∧ relErrorNorm v dv ≤ ε ∧
      M < relErrorNorm ⟪u, v⟫_ℝ (⟪du, v⟫_ℝ + ⟪u, dv⟫_ℝ) := by
  let δ : ℝ := min (1 / 2) (ε / (max M 0 + 1))
  have hden : 0 < max M 0 + 1 := by linarith [le_max_right M 0]
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hden)
  have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, δ - 1]
  let du : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ε, 0]
  let dv : EuclideanSpace ℝ (Fin 2) := 0
  have hu_norm : ‖u‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [u]; norm_num
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; positivity)
  have hv_norm_ge : 1 ≤ ‖v‖ := by
    have h0 : ‖v.ofLp 0‖ ≤ ‖v‖ := PiLp.norm_apply_le v 0
    simpa [v] using h0
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have huv : ⟪u, v⟫_ℝ = δ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [u, v]
  have hduv : ⟪du, v⟫_ℝ + ⟪u, dv⟫_ℝ = ε := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [u, v, du, dv]
  refine ⟨u, v, du, dv, hu_ne, hv_ne, huv ▸ hδ_pos.ne', ?_, ?_, ?_⟩
  · rw [relErrorNorm_def, hu_norm]
    have hdu_norm : ‖du‖ = ε := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [du, Real.norm_eq_abs, abs_of_pos hε, Real.sqrt_sq hε.le]
    rw [hdu_norm]
    have h1le : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact div_le_self hε.le h1le
  · simp [dv, hε.le]
  · rw [relErrorNorm_def, huv, hduv, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hε, abs_of_pos hδ_pos]
    have hδ_le : δ ≤ ε / (max M 0 + 1) := min_le_right _ _
    have hdiv : max M 0 + 1 ≤ ε / δ := by
      rw [le_div_iff₀ hδ_pos]
      have := (le_div_iff₀ hden).mp hδ_le
      linarith
    linarith [le_max_left M 0]

end AdditiveInstability

/-! ### Section 2.3: Matrix-vector product relative error (Eq. `(2.2)`) -/

section MatrixVectorProduct

/-- First-order absolute error `ΔA · b + A · Δb` of the matrix-vector product `x = A · b`. -/
def matVecFirstOrderDelta {m n : Type*} [Fintype n] (A dA : Matrix m n ℝ) (b db : n → ℝ) :
    m → ℝ :=
  dA *ᵥ b + A *ᵥ db

/-- Definitional unfolding of `matVecFirstOrderDelta`. -/
theorem matVecFirstOrderDelta_def {m n : Type*} [Fintype n] (A dA : Matrix m n ℝ)
    (b db : n → ℝ) : matVecFirstOrderDelta A dA b db = dA *ᵥ b + A *ᵥ db := by
  unfold matVecFirstOrderDelta; rfl

/-- General normed-space relative error bound for applying an invertible continuous linear
equivalence `A : E ≃L[ℝ] F` to `b ≠ 0` under perturbation `(dA, db)`. -/
theorem cle_apply_relErrorNorm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E ≃L[ℝ] F) (dA : E →L[ℝ] F)
    {b : E} (hb : b ≠ 0) (db : E) :
    relErrorNorm (A b) (dA b + A db) ≤
      (‖(A : E →L[ℝ] F)‖ * ‖(A.symm : F →L[ℝ] E)‖) *
        (relErrorNorm (A : E →L[ℝ] F) dA + relErrorNorm b db) := by
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hAb_pos : 0 < ‖A b‖ := norm_pos_iff.mpr (by simpa using A.injective.ne hb)
  have hA_pos : 0 < ‖(A : E →L[ℝ] F)‖ := by
    by_contra hle
    have h0 : ‖(A : E →L[ℝ] F)‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    have hAb0 : ‖A b‖ ≤ 0 := (A.toContinuousLinearMap.le_opNorm b).trans_eq (by rw [h0, zero_mul])
    linarith
  have hb_le : ‖b‖ ≤ ‖(A.symm : F →L[ℝ] E)‖ * ‖A b‖ := by
    conv_lhs => rw [← A.symm_apply_apply b]
    exact A.symm.toContinuousLinearMap.le_opNorm (A b)
  rw [relErrorNorm_def, relErrorNorm_def, relErrorNorm_def]
  have hnum : ‖dA b + A db‖ ≤ ‖dA‖ * ‖b‖ + ‖(A : E →L[ℝ] F)‖ * ‖db‖ :=
    (norm_add_le _ _).trans (add_le_add (dA.le_opNorm b) (A.toContinuousLinearMap.le_opNorm db))
  have h1 : ‖dA b + A db‖ / ‖A b‖ ≤
      ‖(A.symm : F →L[ℝ] E)‖ * ((‖dA‖ * ‖b‖ + ‖(A : E →L[ℝ] F)‖ * ‖db‖) / ‖b‖) := by
    rw [div_le_iff₀ hAb_pos, mul_comm ‖(A.symm : F →L[ℝ] E)‖, mul_assoc,
      div_mul_eq_mul_div, le_div_iff₀ hb_pos]
    calc
      ‖dA b + A db‖ * ‖b‖ ≤ (‖dA‖ * ‖b‖ + ‖(A : E →L[ℝ] F)‖ * ‖db‖) * ‖b‖ :=
        mul_le_mul_of_nonneg_right hnum hb_pos.le
      _ ≤ (‖dA‖ * ‖b‖ + ‖(A : E →L[ℝ] F)‖ * ‖db‖) * (‖(A.symm : F →L[ℝ] E)‖ * ‖A b‖) :=
        mul_le_mul_of_nonneg_left hb_le (by positivity)
  refine h1.trans_eq ?_
  have hA_ne : ‖(A : E →L[ℝ] F)‖ ≠ 0 := hA_pos.ne'
  have hb_ne : ‖b‖ ≠ 0 := hb_pos.ne'
  field_simp

private lemma norm_toEuclideanCLM_eq {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M‖ = ‖M‖ :=
  (Matrix.l2_opNorm_def M).symm

/-- First-order relative error bound (Eq. `(2.2)`) for the Euclidean matrix-vector product
`x = A · b`: `‖Δx‖ / ‖x‖ ≤ κ₂(A) * (‖ΔA‖ / ‖A‖ + ‖Δb‖ / ‖b‖)`. -/
theorem matVec_relErrorNorm_le_l2CondNumber {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) (dA : Matrix n n ℝ)
    {b : EuclideanSpace ℝ n} (hb : b ≠ 0) (db : EuclideanSpace ℝ n) :
    relErrorNorm (A.toEuclideanLin b) (dA.toEuclideanLin b + A.toEuclideanLin db) ≤
      A.l2CondNumber * (relErrorNorm A dA + relErrorNorm b db) := by
  have hdet : A.det ≠ 0 := isUnit_iff_ne_zero.mp (A.isUnit_iff_isUnit_det.mp hA)
  let dACL : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) dA
  have h := cle_apply_relErrorNorm_le (A.toEuclideanCLE hdet) dACL hb db
  have hcoeA : (A.toEuclideanCLE hdet : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) =
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A :=
    ContinuousLinearMap.ext fun y ↦ by simp
  have hcoeAinv : ((A.toEuclideanCLE hdet).symm : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) =
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A⁻¹ :=
    ContinuousLinearMap.ext fun y ↦ by simp [Matrix.toEuclideanCLE_symm_apply]
  rw [hcoeA, hcoeAinv, relErrorNorm_def, relErrorNorm_def, norm_toEuclideanCLM_eq A,
    norm_toEuclideanCLM_eq A⁻¹, norm_toEuclideanCLM_eq dA] at h
  simpa only [Matrix.toEuclideanCLE_apply, dACL, LinearEquiv.trans_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.l2CondNumber_def, relErrorNorm_def] using h

/-- Finite-perturbation relative error bound for `(A + dA) · (b + db) - A · b`, including the
second-order cross term `(‖dA‖ / ‖A‖) * (‖db‖ / ‖b‖)`. -/
theorem matVec_finite_perturbation_relErrorNorm_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) (dA : Matrix n n ℝ)
    {b : EuclideanSpace ℝ n} (hb : b ≠ 0) (db : EuclideanSpace ℝ n) :
    relErrorNorm (A.toEuclideanLin b)
        ((A + dA).toEuclideanLin (b + db) - A.toEuclideanLin b) ≤
      A.l2CondNumber *
        (relErrorNorm A dA + relErrorNorm b db + relErrorNorm A dA * relErrorNorm b db) := by
  have hdecomp : (A + dA).toEuclideanLin (b + db) - A.toEuclideanLin b =
      (dA.toEuclideanLin b + A.toEuclideanLin db) + dA.toEuclideanLin db := by
    simp only [map_add, LinearMap.add_apply]; abel
  have h1 := matVec_relErrorNorm_le_l2CondNumber hA dA hb db
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hAb_pos : 0 < ‖A.toEuclideanLin b‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ hb ?_
    have hdet : A.det ≠ 0 := isUnit_iff_ne_zero.mp (A.isUnit_iff_isUnit_det.mp hA)
    have : A.toEuclideanCLE hdet b = 0 := by simpa using h0
    simpa using (A.toEuclideanCLE hdet).injective (this.trans (map_zero _).symm)
  have hA_pos : 0 < ‖A‖ := by
    have h1le : 1 ≤ A.l2CondNumber := by
      have : Nonempty n := ⟨Classical.choice (by
        by_contra hempty
        have : IsEmpty n := not_nonempty_iff.mp hempty
        exact hb (Subsingleton.elim b 0))⟩
      exact Matrix.one_le_l2CondNumber hA
    rw [Matrix.l2CondNumber_def] at h1le
    by_contra hle
    rw [le_antisymm (not_lt.mp hle) (norm_nonneg A), zero_mul] at h1le
    linarith
  have hb_le : ‖b‖ ≤ ‖A⁻¹‖ * ‖A.toEuclideanLin b‖ := by
    have hdet : A.det ≠ 0 := isUnit_iff_ne_zero.mp (A.isUnit_iff_isUnit_det.mp hA)
    conv_lhs => rw [← (A.toEuclideanCLE hdet).symm_apply_apply b]
    rw [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_symm_apply]
    exact A⁻¹.l2_opNorm_mulVec (A.toEuclideanLin b)
  have h2 : relErrorNorm (A.toEuclideanLin b) (dA.toEuclideanLin db) ≤
      A.l2CondNumber * (relErrorNorm A dA * relErrorNorm b db) := by
    rw [relErrorNorm_def, relErrorNorm_def, relErrorNorm_def, Matrix.l2CondNumber_def]
    have hmul : ‖dA.toEuclideanLin db‖ ≤ ‖dA‖ * ‖db‖ := dA.l2_opNorm_mulVec db
    rw [div_le_iff₀ hAb_pos]
    calc
      ‖dA.toEuclideanLin db‖ ≤ ‖dA‖ * ‖db‖ := hmul
      _ = (‖dA‖ / ‖A‖ * (‖db‖ / ‖b‖)) * (‖A‖ * ‖b‖) := by
        have hAne : ‖A‖ ≠ 0 := hA_pos.ne'
        have hbne : ‖b‖ ≠ 0 := hb_pos.ne'
        field_simp
      _ ≤ (‖dA‖ / ‖A‖ * (‖db‖ / ‖b‖)) * (‖A‖ * (‖A⁻¹‖ * ‖A.toEuclideanLin b‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb_le (norm_nonneg A)) (by positivity)
      _ = ‖A‖ * ‖A⁻¹‖ * (‖dA‖ / ‖A‖ * (‖db‖ / ‖b‖)) * ‖A.toEuclideanLin b‖ := by ring
  rw [hdecomp, relErrorNorm_def]
  calc
    ‖(dA.toEuclideanLin b + A.toEuclideanLin db) + dA.toEuclideanLin db‖ / ‖A.toEuclideanLin b‖ ≤
        ‖dA.toEuclideanLin b + A.toEuclideanLin db‖ / ‖A.toEuclideanLin b‖ +
          ‖dA.toEuclideanLin db‖ / ‖A.toEuclideanLin b‖ := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (norm_add_le _ _) hAb_pos.le
    _ ≤ A.l2CondNumber * (relErrorNorm A dA + relErrorNorm b db) +
          A.l2CondNumber * (relErrorNorm A dA * relErrorNorm b db) :=
      add_le_add h1 h2
    _ = A.l2CondNumber *
          (relErrorNorm A dA + relErrorNorm b db + relErrorNorm A dA * relErrorNorm b db) := by
      ring

/-- Sharpness of `matVec_relErrorNorm_le_l2CondNumber` on `Fin 2`: for `1 < σ`, `A = diag(σ, 1)`
has `κ₂(A) = σ` and achieves equality for `b = (0, 1)ᵀ`, `db = (1, 0)ᵀ`, `dA = 0`. -/
theorem matVec_relErrorNorm_sharp_fin_two {σ : ℝ} (hσ : 1 < σ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![σ, 1]
    let dA : Matrix (Fin 2) (Fin 2) ℝ := 0
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let db : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    IsUnit A ∧ A.l2CondNumber = σ ∧ b ≠ 0 ∧
      relErrorNorm (A.toEuclideanLin b) (dA.toEuclideanLin b + A.toEuclideanLin db) =
        A.l2CondNumber * (relErrorNorm A dA + relErrorNorm b db) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![σ, 1]
  let dA : Matrix (Fin 2) (Fin 2) ℝ := 0
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let db : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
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
  have hcond : A.l2CondNumber = σ := by rw [A.l2CondNumber_def, hnormA, hnormAinv, mul_one]
  have norm_vec2 (x y : ℝ) : ‖(WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))‖ =
      Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hAb : A.toEuclideanLin b = WithLp.toLp 2 ![0, 1] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [A, b, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal]
  have hAdb : A.toEuclideanLin db = WithLp.toLp 2 ![σ, 0] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [A, db, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal]
  have hb_norm : ‖b‖ = 1 := by rw [norm_vec2]; norm_num
  have hdb_norm : ‖db‖ = 1 := by rw [norm_vec2]; norm_num
  have hAb_norm : ‖A.toEuclideanLin b‖ = 1 := by rw [hAb, norm_vec2]; norm_num
  have hAdb_norm : ‖A.toEuclideanLin db‖ = σ := by
    rw [hAdb, norm_vec2]; simp [Real.sqrt_sq hσ_pos.le]
  refine ⟨hunitA, hcond, norm_ne_zero_iff.mp (by rw [hb_norm]; norm_num), ?_⟩
  rw [relErrorNorm_def, relErrorNorm_def, relErrorNorm_def, hAb_norm, hcond, hb_norm, hdb_norm]
  simp only [map_zero, LinearMap.zero_apply, zero_add, norm_zero, zero_div]
  rw [hAdb_norm]
  ring

end MatrixVectorProduct

/-! ### Section 2.4: Systems of linear equations relative error (Eq. `(2.3)`) -/

section LinearSystemError

/-- First-order absolute error `A⁻¹ · (Δb - ΔA · x)` of a linear system `A · x = b`. -/
noncomputable def linSolveFirstOrderDelta {n : Type*} [Fintype n] [DecidableEq n]
    (A dA : Matrix n n ℝ) (x db : n → ℝ) : n → ℝ :=
  A⁻¹ *ᵥ (db - dA *ᵥ x)

/-- Definitional unfolding of `linSolveFirstOrderDelta`. -/
theorem linSolveFirstOrderDelta_def {n : Type*} [Fintype n] [DecidableEq n]
    (A dA : Matrix n n ℝ) (x db : n → ℝ) :
    linSolveFirstOrderDelta A dA x db = A⁻¹ *ᵥ (db - dA *ᵥ x) := by
  unfold linSolveFirstOrderDelta; rfl

/-- General normed-space first-order relative error bound for solving `A x = b` with an invertible
continuous linear equivalence `A : E ≃L[ℝ] F` and `x ≠ 0`. -/
theorem cle_symm_apply_relErrorNorm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E ≃L[ℝ] F) (dA : E →L[ℝ] F)
    {x : E} (hx : x ≠ 0) (db : F) :
    relErrorNorm x (A.symm (db - dA x)) ≤
      (‖(A : E →L[ℝ] F)‖ * ‖(A.symm : F →L[ℝ] E)‖) *
        (relErrorNorm (A x) db + relErrorNorm (A : E →L[ℝ] F) dA) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hAx_pos : 0 < ‖A x‖ := norm_pos_iff.mpr (by simpa using A.injective.ne hx)
  have hA_pos : 0 < ‖(A : E →L[ℝ] F)‖ := by
    by_contra hle
    have h0 : ‖(A : E →L[ℝ] F)‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    have hAx0 : ‖A x‖ ≤ 0 := (A.toContinuousLinearMap.le_opNorm x).trans_eq (by rw [h0, zero_mul])
    linarith
  have hAx_le : ‖A x‖ ≤ ‖(A : E →L[ℝ] F)‖ * ‖x‖ := A.toContinuousLinearMap.le_opNorm x
  rw [relErrorNorm_def, relErrorNorm_def, relErrorNorm_def]
  have h1 : ‖A.symm (db - dA x)‖ ≤ ‖(A.symm : F →L[ℝ] E)‖ * (‖db‖ + ‖dA‖ * ‖x‖) := by
    calc
      ‖A.symm (db - dA x)‖ ≤ ‖(A.symm : F →L[ℝ] E)‖ * ‖db - dA x‖ :=
        A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖(A.symm : F →L[ℝ] E)‖ * (‖db‖ + ‖dA x‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ ‖(A.symm : F →L[ℝ] E)‖ * (‖db‖ + ‖dA‖ * ‖x‖) := by
        gcongr
        exact dA.le_opNorm x
  have h2 : ‖db‖ / (‖(A : E →L[ℝ] F)‖ * ‖x‖) ≤ ‖db‖ / ‖A x‖ :=
    div_le_div_of_nonneg_left (norm_nonneg db) hAx_pos hAx_le
  have hAne : ‖(A : E →L[ℝ] F)‖ ≠ 0 := hA_pos.ne'
  have hxne : ‖x‖ ≠ 0 := hx_pos.ne'
  calc
    ‖A.symm (db - dA x)‖ / ‖x‖ ≤
        (‖(A.symm : F →L[ℝ] E)‖ * (‖db‖ + ‖dA‖ * ‖x‖)) / ‖x‖ :=
      div_le_div_of_nonneg_right h1 hx_pos.le
    _ = ‖(A : E →L[ℝ] F)‖ * ‖(A.symm : F →L[ℝ] E)‖ *
          (‖db‖ / (‖(A : E →L[ℝ] F)‖ * ‖x‖) + ‖dA‖ / ‖(A : E →L[ℝ] F)‖) := by
      field_simp
    _ ≤ ‖(A : E →L[ℝ] F)‖ * ‖(A.symm : F →L[ℝ] E)‖ *
          (‖db‖ / ‖A x‖ + ‖dA‖ / ‖(A : E →L[ℝ] F)‖) := by
      gcongr

/-- First-order relative error bound (Eq. `(2.3)`) for a system of linear equations
`A · x = b`: `‖Δx‖ / ‖x‖ ≤ κ₂(A) * (‖Δb‖ / ‖b‖ + ‖ΔA‖ / ‖A‖)`. -/
theorem linSolve_relErrorNorm_le_l2CondNumber {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) (dA : Matrix n n ℝ)
    {x b : EuclideanSpace ℝ n} (hAx : A.toEuclideanLin x = b) (hx : x ≠ 0)
    (db : EuclideanSpace ℝ n) :
    relErrorNorm x (A⁻¹.toEuclideanLin (db - dA.toEuclideanLin x)) ≤
      A.l2CondNumber * (relErrorNorm b db + relErrorNorm A dA) := by
  have hdet : A.det ≠ 0 := isUnit_iff_ne_zero.mp (A.isUnit_iff_isUnit_det.mp hA)
  let dACL : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) dA
  have h := cle_symm_apply_relErrorNorm_le (A.toEuclideanCLE hdet) dACL hx db
  have hcoeA : (A.toEuclideanCLE hdet : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) =
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A :=
    ContinuousLinearMap.ext fun y ↦ by simp
  have hcoeAinv : ((A.toEuclideanCLE hdet).symm : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) =
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A⁻¹ :=
    ContinuousLinearMap.ext fun y ↦ by simp [Matrix.toEuclideanCLE_symm_apply]
  rw [hcoeA, hcoeAinv, relErrorNorm_def, relErrorNorm_def, relErrorNorm_def,
    norm_toEuclideanCLM_eq A, norm_toEuclideanCLM_eq A⁻¹, norm_toEuclideanCLM_eq dA] at h
  rw [← hAx]
  simpa only [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_symm_apply, dACL,
    LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', Matrix.l2CondNumber_def,
    relErrorNorm_def] using h

/-- Finite-perturbation linear system relative error bound via
`Matrix.div_norm_perturbation_le_l2CondNumber` when `(A + dA) (x + dx) = b + db`. -/
theorem linSolve_finite_perturbation_relErrorNorm_le {n : Type*} [Nonempty n] [Fintype n]
    [DecidableEq n] {A dA : Matrix n n ℝ} (hA : IsUnit A)
    {x b dx db : EuclideanSpace ℝ n} (hAx : A.toEuclideanLin x = b) (hb : b ≠ 0)
    (hcond_lt : A.l2CondNumber * ‖dA‖ < ‖A‖)
    (hpert : (A + dA).toEuclideanLin (x + dx) = b + db) :
    0 < 1 - A.l2CondNumber * relErrorNorm A dA ∧
      relErrorNorm x dx ≤
        (A.l2CondNumber / (1 - A.l2CondNumber * relErrorNorm A dA)) *
          (relErrorNorm A dA + relErrorNorm b db) :=
  Matrix.div_norm_perturbation_le_l2CondNumber hA hAx hb hcond_lt hpert

/-- Sharpness of `linSolve_relErrorNorm_le_l2CondNumber` on `Fin 2`: for `1 < σ`, `A = diag(σ, 1)`
has `κ₂(A) = σ` and achieves equality for `x = (1, 0)ᵀ`, `b = (σ, 0)ᵀ`, `db = (0, 1)ᵀ`, `dA = 0`. -/
theorem linSolve_relErrorNorm_sharp_fin_two {σ : ℝ} (hσ : 1 < σ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![σ, 1]
    let dA : Matrix (Fin 2) (Fin 2) ℝ := 0
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![σ, 0]
    let db : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    IsUnit A ∧ A.l2CondNumber = σ ∧ A.toEuclideanLin x = b ∧ x ≠ 0 ∧
      relErrorNorm x (A⁻¹.toEuclideanLin (db - dA.toEuclideanLin x)) =
        A.l2CondNumber * (relErrorNorm b db + relErrorNorm A dA) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![σ, 1]
  let dA : Matrix (Fin 2) (Fin 2) ℝ := 0
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![σ, 0]
  let db : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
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
  have hcond : A.l2CondNumber = σ := by rw [A.l2CondNumber_def, hnormA, hnormAinv, mul_one]
  have norm_vec2 (u v : ℝ) : ‖(WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))‖ =
      Real.sqrt (u ^ 2 + v ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hAx : A.toEuclideanLin x = b := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [A, x, b, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal]
  have hAinv_db : A⁻¹.toEuclideanLin db = WithLp.toLp 2 ![0, 1] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [hAinv, db, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal]
  have hx_norm : ‖x‖ = 1 := by rw [norm_vec2]; norm_num
  have hb_norm : ‖b‖ = σ := by rw [norm_vec2]; simp [Real.sqrt_sq hσ_pos.le]
  have hdb_norm : ‖db‖ = 1 := by rw [norm_vec2]; norm_num
  have hAinv_db_norm : ‖A⁻¹.toEuclideanLin db‖ = 1 := by rw [hAinv_db, norm_vec2]; norm_num
  refine ⟨hunitA, hcond, hAx, norm_ne_zero_iff.mp (by rw [hx_norm]; norm_num), ?_⟩
  rw [relErrorNorm_def, relErrorNorm_def, relErrorNorm_def, hx_norm, hb_norm, hdb_norm, hcond]
  simp only [map_zero, LinearMap.zero_apply, sub_zero, norm_zero, zero_div, add_zero]
  rw [hAinv_db_norm, div_one, mul_one_div, div_self hσ_pos.ne']

end LinearSystemError

end Papers.arxiv_2106_08714
