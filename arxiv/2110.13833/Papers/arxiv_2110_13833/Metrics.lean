module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Mustafa, "Confined Klein-Gordon
   oscillator from a (2+1)-dimensional G\"{u}rses to a G\"{u}rses or a pseudo-G\"{u}rses
   space-time backgrounds: Invariance and isospectrality", arXiv:2110.13833 (v2),
   https://arxiv.org/abs/2110.13833, DOI: https://doi.org/10.1140/epjc/s10052-022-10085-7.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.Lorentzian.ProductSpacetime
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Gürses, Deformed Gürses, and Pseudo-Gürses (2+1)-Dimensional Lorentzian Metrics

Lorentzian metric geometry of `Gurses-PDM.tex`
(`arXiv:2110.13833v2`):
* General & specific Gürses metrics (Eqs. 1–4): `gursesGeneralMatrix`, `gursesGeneralInvMatrix`,
  `gursesMatrix`, `gursesInvMatrix`.
* Deformed Gürses metric & radial pullback (Eqs. 22, 25–28): `deformedGursesMatrix`,
  `deformedGursesInvMatrix`, `deformedGursesMatrix_eq_pullback`, `hasDerivAt_sqrt_mul_self`,
  `deriv_sqrt_mul_self_sq`.
* Smooth `(2+1)`-Lorentzian manifold realization on `ℝ × (0, ∞) × ℝ`: `gursesSpacetimeMetric`,
  `gursesTimeOrientation`, `spacetimeMetricMatrix_pullback_radialCoordDiffeomorph`.
* Gürses-to-Gürses & pseudo-Gürses classification (Eqs. 35–41, 44–45, 48):
  `gursesToGurses_classification`, `pseudoGurses_not_gursesToGurses`.

## Formalization notes
None.
-/

public section
noncomputable section

open Bundle Filter Manifold Metric Set TauCeti.Manifold TopologicalSpace Topology
open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2110_13833

/-! ### 1. General and Specific Gürses Spacetime Metrics -/

/-- Effective parameter `λ₀ = λ + μ² / 27` in the general Gürses spacetime metric. -/
def gursesLambdaZero (lam μ : ℝ) : ℝ := lam + μ ^ 2 / 27
theorem gursesLambdaZero_def (lam μ : ℝ) :
    gursesLambdaZero lam μ = lam + μ ^ 2 / 27 := by dsimp [gursesLambdaZero]
/-- Radial metric function `ψ(r) = b₀ + b₁ / r² + 3 λ₀ r² / 4` in the general Gürses metric. -/
def gursesPsi (b₀ b₁ lam₀ r : ℝ) : ℝ := b₀ + b₁ / r ^ 2 + 3 * lam₀ / 4 * r ^ 2
theorem gursesPsi_def (b₀ b₁ lam₀ r : ℝ) :
    gursesPsi b₀ b₁ lam₀ r = b₀ + b₁ / r ^ 2 + 3 * lam₀ / 4 * r ^ 2 := by dsimp [gursesPsi]
/-- Off-diagonal coupling `q(r) = c₀ + e₀ μ r² / 3` in the general Gürses metric. -/
def gursesQ (c₀ e₀ μ r : ℝ) : ℝ := c₀ + e₀ * μ / 3 * r ^ 2
theorem gursesQ_def (c₀ e₀ μ r : ℝ) :
    gursesQ c₀ e₀ μ r = c₀ + e₀ * μ / 3 * r ^ 2 := by dsimp [gursesQ]
/-- Linear radial profile `h(r) = e₀ r` in the general Gürses metric. -/
def gursesH (e₀ r : ℝ) : ℝ := e₀ * r
theorem gursesH_def (e₀ r : ℝ) : gursesH e₀ r = e₀ * r := by dsimp [gursesH]

/-- Covariant metric matrix of the general `(2+1)`-dimensional Gürses spacetime in `(t, r, θ)`. -/
def gursesGeneralMatrix (a₀ b₀ b₁ c₀ e₀ μ lam r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let ψ := gursesPsi b₀ b₁ (gursesLambdaZero lam μ) r; let q := gursesQ c₀ e₀ μ r
  let h := gursesH e₀ r; Matrix.of fun i j ↦ match i, j with
  | 0, 0 => -a₀ | 0, 2 | 2, 0 => q | 1, 1 => ψ⁻¹ | 2, 2 => (h ^ 2 * ψ - q ^ 2) / a₀ | _, _ => 0
theorem gursesGeneralMatrix_def (a₀ b₀ b₁ c₀ e₀ μ lam r : ℝ) :
    gursesGeneralMatrix a₀ b₀ b₁ c₀ e₀ μ lam r =
      let ψ := gursesPsi b₀ b₁ (gursesLambdaZero lam μ) r; let q := gursesQ c₀ e₀ μ r
      let h := gursesH e₀ r; Matrix.of fun i j ↦ match i, j with
        | 0, 0 => -a₀ | 0, 2 | 2, 0 => q | 1, 1 => ψ⁻¹
        | 2, 2 => (h ^ 2 * ψ - q ^ 2) / a₀ | _, _ => 0 := by dsimp [gursesGeneralMatrix]; rfl
@[simp] theorem gursesGeneralMatrix_apply (a₀ b₀ b₁ c₀ e₀ μ lam r : ℝ) (i j : Fin 3) :
    gursesGeneralMatrix a₀ b₀ b₁ c₀ e₀ μ lam r i j =
      let ψ := gursesPsi b₀ b₁ (gursesLambdaZero lam μ) r; let q := gursesQ c₀ e₀ μ r
      let h := gursesH e₀ r; match i, j with
      | 0, 0 => -a₀ | 0, 2 | 2, 0 => q | 1, 1 => ψ⁻¹
      | 2, 2 => (h ^ 2 * ψ - q ^ 2) / a₀ | _, _ => 0 := by dsimp [gursesGeneralMatrix]; rfl

/-- Contravariant (inverse) metric matrix of the general `(2+1)`-dimensional Gürses spacetime. -/
def gursesGeneralInvMatrix (a₀ b₀ b₁ c₀ e₀ μ lam r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let ψ := gursesPsi b₀ b₁ (gursesLambdaZero lam μ) r; let q := gursesQ c₀ e₀ μ r
  let h := gursesH e₀ r; Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(h ^ 2 * ψ - q ^ 2) / (a₀ * h ^ 2 * ψ) | 0, 2 | 2, 0 => q / (h ^ 2 * ψ)
    | 1, 1 => ψ | 2, 2 => a₀ / (h ^ 2 * ψ) | _, _ => 0
theorem gursesGeneralInvMatrix_def (a₀ b₀ b₁ c₀ e₀ μ lam r : ℝ) :
    gursesGeneralInvMatrix a₀ b₀ b₁ c₀ e₀ μ lam r =
      let ψ := gursesPsi b₀ b₁ (gursesLambdaZero lam μ) r; let q := gursesQ c₀ e₀ μ r
      let h := gursesH e₀ r; Matrix.of fun i j ↦ match i, j with
        | 0, 0 => -(h ^ 2 * ψ - q ^ 2) / (a₀ * h ^ 2 * ψ) | 0, 2 | 2, 0 => q / (h ^ 2 * ψ)
        | 1, 1 => ψ | 2, 2 => a₀ / (h ^ 2 * ψ) | _, _ => 0 := by
  dsimp [gursesGeneralInvMatrix]; rfl
@[simp] theorem gursesGeneralInvMatrix_apply (a₀ b₀ b₁ c₀ e₀ μ lam r : ℝ) (i j : Fin 3) :
    gursesGeneralInvMatrix a₀ b₀ b₁ c₀ e₀ μ lam r i j =
      let ψ := gursesPsi b₀ b₁ (gursesLambdaZero lam μ) r; let q := gursesQ c₀ e₀ μ r
      let h := gursesH e₀ r; match i, j with
      | 0, 0 => -(h ^ 2 * ψ - q ^ 2) / (a₀ * h ^ 2 * ψ) | 0, 2 | 2, 0 => q / (h ^ 2 * ψ)
      | 1, 1 => ψ | 2, 2 => a₀ / (h ^ 2 * ψ) | _, _ => 0 := by
  dsimp [gursesGeneralInvMatrix]; rfl

theorem gursesGeneralMatrix_transpose (a₀ b₀ b₁ c₀ e₀ μ lam r : ℝ) :
    (gursesGeneralMatrix a₀ b₀ b₁ c₀ e₀ μ lam r)ᵀ =
      gursesGeneralMatrix a₀ b₀ b₁ c₀ e₀ μ lam r := by ext i j; fin_cases i <;> fin_cases j <;> simp
theorem gursesGeneralInvMatrix_transpose (a₀ b₀ b₁ c₀ e₀ μ lam r : ℝ) :
    (gursesGeneralInvMatrix a₀ b₀ b₁ c₀ e₀ μ lam r)ᵀ =
      gursesGeneralInvMatrix a₀ b₀ b₁ c₀ e₀ μ lam r := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem gursesGeneralMatrix_det {a₀ b₀ b₁ c₀ e₀ μ lam r : ℝ} (ha₀ : a₀ ≠ 0)
    (hψ : gursesPsi b₀ b₁ (gursesLambdaZero lam μ) r ≠ 0) :
    (gursesGeneralMatrix a₀ b₀ b₁ c₀ e₀ μ lam r).det = -(e₀ * r) ^ 2 := by
  rw [Matrix.det_fin_three]; simp only [gursesGeneralMatrix_apply, gursesH_def]
  field_simp [ha₀, hψ]; ring
theorem gursesGeneralMatrix_mul_inv {a₀ b₀ b₁ c₀ e₀ μ lam r : ℝ} (ha₀ : a₀ ≠ 0)
    (hψ : gursesPsi b₀ b₁ (gursesLambdaZero lam μ) r ≠ 0) (he₀ : e₀ ≠ 0) (hr : r ≠ 0) :
    gursesGeneralMatrix a₀ b₀ b₁ c₀ e₀ μ lam r *
        gursesGeneralInvMatrix a₀ b₀ b₁ c₀ e₀ μ lam r = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [ha₀, hψ, show gursesH e₀ r ≠ 0 from mul_ne_zero he₀ hr] <;> ring
theorem gursesGeneralInvMatrix_mul {a₀ b₀ b₁ c₀ e₀ μ lam r : ℝ} (ha₀ : a₀ ≠ 0)
    (hψ : gursesPsi b₀ b₁ (gursesLambdaZero lam μ) r ≠ 0) (he₀ : e₀ ≠ 0) (hr : r ≠ 0) :
    gursesGeneralInvMatrix a₀ b₀ b₁ c₀ e₀ μ lam r *
        gursesGeneralMatrix a₀ b₀ b₁ c₀ e₀ μ lam r = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (gursesGeneralMatrix_mul_inv ha₀ hψ he₀ hr)

/-- Covariant metric matrix of the specific `(2+1)`-dimensional Gürses spacetime. -/
def gursesMatrix (Ω r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ match i, j with
  | 0, 0 => -1 | 0, 2 | 2, 0 => -Ω * r ^ 2 | 1, 1 => 1
  | 2, 2 => r ^ 2 * (1 - Ω ^ 2 * r ^ 2) | _, _ => 0
theorem gursesMatrix_def (Ω r : ℝ) : gursesMatrix Ω r = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1 | 0, 2 | 2, 0 => -Ω * r ^ 2 | 1, 1 => 1
    | 2, 2 => r ^ 2 * (1 - Ω ^ 2 * r ^ 2) | _, _ => 0 := by dsimp [gursesMatrix]; rfl
@[simp] theorem gursesMatrix_apply (Ω r : ℝ) (i j : Fin 3) : gursesMatrix Ω r i j = match i, j with
  | 0, 0 => -1 | 0, 2 | 2, 0 => -Ω * r ^ 2 | 1, 1 => 1
  | 2, 2 => r ^ 2 * (1 - Ω ^ 2 * r ^ 2) | _, _ => 0 := by dsimp [gursesMatrix]; rfl

/-- Contravariant (inverse) metric matrix of the specific `(2+1)`-dimensional Gürses spacetime. -/
def gursesInvMatrix (Ω r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ match i, j with
  | 0, 0 => -(1 - Ω ^ 2 * r ^ 2) | 0, 2 | 2, 0 => -Ω | 1, 1 => 1 | 2, 2 => 1 / r ^ 2 | _, _ => 0
theorem gursesInvMatrix_def (Ω r : ℝ) : gursesInvMatrix Ω r = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(1 - Ω ^ 2 * r ^ 2) | 0, 2 | 2, 0 => -Ω | 1, 1 => 1 | 2, 2 => 1 / r ^ 2
    | _, _ => 0 := by dsimp [gursesInvMatrix]; rfl
@[simp] theorem gursesInvMatrix_apply (Ω r : ℝ) (i j : Fin 3) :
    gursesInvMatrix Ω r i j = match i, j with
    | 0, 0 => -(1 - Ω ^ 2 * r ^ 2) | 0, 2 | 2, 0 => -Ω | 1, 1 => 1 | 2, 2 => 1 / r ^ 2
    | _, _ => 0 := by dsimp [gursesInvMatrix]; rfl

private theorem gursesPsi_specific (Ω r : ℝ) :
    gursesPsi 1 0 (gursesLambdaZero (-(3 * Ω) ^ 2 / 27) (-3 * Ω)) r = 1 := by
  rw [gursesPsi_def, gursesLambdaZero_def, zero_div, add_zero]; ring_nf
theorem gursesMatrix_eq_general (Ω r : ℝ) :
    gursesMatrix Ω r = gursesGeneralMatrix 1 1 0 0 1 (-3 * Ω) (-(3 * Ω) ^ 2 / 27) r := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [gursesMatrix_apply, gursesGeneralMatrix_apply,
    gursesQ_def, gursesH_def, gursesPsi_specific, Fin.reduceFinMk] <;> ring
theorem gursesInvMatrix_eq_general (Ω : ℝ) {r : ℝ} (hr : r ≠ 0) :
    gursesInvMatrix Ω r = gursesGeneralInvMatrix 1 1 0 0 1 (-3 * Ω) (-(3 * Ω) ^ 2 / 27) r := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [gursesInvMatrix_apply,
    gursesGeneralInvMatrix_apply, gursesQ_def, gursesH_def, gursesPsi_specific, Fin.reduceFinMk] <;>
    field_simp [hr] <;> ring
theorem gursesMatrix_transpose (Ω r : ℝ) : (gursesMatrix Ω r)ᵀ = gursesMatrix Ω r := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem gursesInvMatrix_transpose (Ω r : ℝ) : (gursesInvMatrix Ω r)ᵀ = gursesInvMatrix Ω r := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem gursesMatrix_det (Ω r : ℝ) : (gursesMatrix Ω r).det = -r ^ 2 := by
  rw [Matrix.det_fin_three]; simp only [gursesMatrix_apply]; ring
theorem gursesMatrix_mul_inv (Ω : ℝ) {r : ℝ} (hr : r ≠ 0) :
    gursesMatrix Ω r * gursesInvMatrix Ω r = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hr] <;> ring
theorem gursesInvMatrix_mul (Ω : ℝ) {r : ℝ} (hr : r ≠ 0) :
    gursesInvMatrix Ω r * gursesMatrix Ω r = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (gursesMatrix_mul_inv Ω hr)

/-! ### 2. Deformed (2+1)-Dimensional Gürses Metric and Pullback Identity -/

/-- Covariant metric matrix of the deformed `(2+1)`-dimensional Gürses spacetime. -/
def deformedGursesMatrix (Ω Qm mm r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
  match i, j with
  | 0, 0 => -1 | 0, 2 | 2, 0 => -Ω * Qm * r ^ 2 | 1, 1 => mm
  | 2, 2 => Qm * r ^ 2 * (1 - Ω ^ 2 * Qm * r ^ 2) | _, _ => 0
theorem deformedGursesMatrix_def (Ω Qm mm r : ℝ) : deformedGursesMatrix Ω Qm mm r =
    Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1 | 0, 2 | 2, 0 => -Ω * Qm * r ^ 2 | 1, 1 => mm
    | 2, 2 => Qm * r ^ 2 * (1 - Ω ^ 2 * Qm * r ^ 2) | _, _ => 0 := by
  dsimp [deformedGursesMatrix]; rfl
@[simp] theorem deformedGursesMatrix_apply (Ω Qm mm r : ℝ) (i j : Fin 3) :
    deformedGursesMatrix Ω Qm mm r i j = match i, j with
    | 0, 0 => -1 | 0, 2 | 2, 0 => -Ω * Qm * r ^ 2 | 1, 1 => mm
    | 2, 2 => Qm * r ^ 2 * (1 - Ω ^ 2 * Qm * r ^ 2) | _, _ => 0 := by
  dsimp [deformedGursesMatrix]; rfl

/-- Contravariant (inverse) metric matrix of the deformed `(2+1)`-dimensional Gürses spacetime. -/
def deformedGursesInvMatrix (Ω Qm mm r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
  match i, j with
  | 0, 0 => -(1 - Ω ^ 2 * Qm * r ^ 2) | 0, 2 | 2, 0 => -Ω | 1, 1 => 1 / mm
  | 2, 2 => 1 / (Qm * r ^ 2) | _, _ => 0
theorem deformedGursesInvMatrix_def (Ω Qm mm r : ℝ) :
    deformedGursesInvMatrix Ω Qm mm r = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(1 - Ω ^ 2 * Qm * r ^ 2) | 0, 2 | 2, 0 => -Ω | 1, 1 => 1 / mm
    | 2, 2 => 1 / (Qm * r ^ 2) | _, _ => 0 := by dsimp [deformedGursesInvMatrix]; rfl
@[simp] theorem deformedGursesInvMatrix_apply (Ω Qm mm r : ℝ) (i j : Fin 3) :
    deformedGursesInvMatrix Ω Qm mm r i j = match i, j with
    | 0, 0 => -(1 - Ω ^ 2 * Qm * r ^ 2) | 0, 2 | 2, 0 => -Ω | 1, 1 => 1 / mm
    | 2, 2 => 1 / (Qm * r ^ 2) | _, _ => 0 := by dsimp [deformedGursesInvMatrix]; rfl

theorem deformedGursesMatrix_transpose (Ω Qm mm r : ℝ) :
    (deformedGursesMatrix Ω Qm mm r)ᵀ = deformedGursesMatrix Ω Qm mm r := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem deformedGursesInvMatrix_transpose (Ω Qm mm r : ℝ) :
    (deformedGursesInvMatrix Ω Qm mm r)ᵀ = deformedGursesInvMatrix Ω Qm mm r := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem deformedGursesMatrix_det (Ω Qm mm r : ℝ) :
    (deformedGursesMatrix Ω Qm mm r).det = -(mm * Qm * r ^ 2) := by
  rw [Matrix.det_fin_three]; simp only [deformedGursesMatrix_apply]; ring
theorem deformedGursesMatrix_mul_inv (Ω : ℝ) {Qm mm r : ℝ} (hmm : mm ≠ 0) (hQm : Qm ≠ 0)
    (hr : r ≠ 0) : deformedGursesMatrix Ω Qm mm r * deformedGursesInvMatrix Ω Qm mm r = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hmm, hQm, hr] <;> ring
theorem deformedGursesInvMatrix_mul (Ω : ℝ) {Qm mm r : ℝ} (hmm : mm ≠ 0) (hQm : Qm ≠ 0)
    (hr : r ≠ 0) : deformedGursesInvMatrix Ω Qm mm r * deformedGursesMatrix Ω Qm mm r = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (deformedGursesMatrix_mul_inv Ω hmm hQm hr)

/-- Jacobian matrix `diag(1, dr̃/dr, 1)` of a radial transformation `(t, r, θ) ↦ (t, r̃(r), θ)`. -/
def radialJacobianMatrix (drt : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 1, 1 => drt | 2, 2 => 1 | _, _ => 0
theorem radialJacobianMatrix_def (drt : ℝ) : radialJacobianMatrix drt =
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 1, 1 => drt | 2, 2 => 1 | _, _ => 0 := by
  dsimp [radialJacobianMatrix]; rfl
@[simp] theorem radialJacobianMatrix_apply (drt : ℝ) (i j : Fin 3) : radialJacobianMatrix drt i j =
    match i, j with | 0, 0 => 1 | 1, 1 => drt | 2, 2 => 1 | _, _ => 0 := by
  dsimp [radialJacobianMatrix]; rfl

theorem deformedGursesMatrix_eq_pullback (Ω : ℝ) {Qm mm r rt drt : ℝ}
    (hrt : rt ^ 2 = Qm * r ^ 2) (hdrt : drt ^ 2 = mm) :
    (radialJacobianMatrix drt)ᵀ * gursesMatrix Ω rt * radialJacobianMatrix drt =
      deformedGursesMatrix Ω Qm mm r := by
  have hrt4 : rt ^ 4 = Qm ^ 2 * r ^ 4 := by linear_combination (rt ^ 2 + Qm * r ^ 2) * hrt
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.transpose_apply, radialJacobianMatrix_apply, gursesMatrix_apply,
    deformedGursesMatrix_apply, Fin.reduceFinMk] <;> ring_nf <;> simp only [hrt, hdrt, hrt4] <;>
    ring
theorem hasDerivAt_sqrt_mul_self {Q : ℝ → ℝ} {Q' r : ℝ} (hQ : HasDerivAt Q Q' r)
    (hQ_pos : 0 < Q r) :
    HasDerivAt (fun s ↦ Real.sqrt (Q s) * s) (Real.sqrt (Q r) * (1 + Q' / (2 * Q r) * r)) r := by
  refine ((hQ.sqrt hQ_pos.ne').mul (hasDerivAt_id r)).congr_deriv ?_
  have hsqrt_ne : Real.sqrt (Q r) ≠ 0 := (Real.sqrt_pos.mpr hQ_pos).ne'
  dsimp only [id]; field_simp [hsqrt_ne, hQ_pos.ne']; rw [Real.sq_sqrt hQ_pos.le]; ring
theorem deriv_sqrt_mul_self_sq {Q : ℝ → ℝ} {Q' r : ℝ} (hQ : HasDerivAt Q Q' r) (hQ_pos : 0 < Q r) :
    (deriv (fun s ↦ Real.sqrt (Q s) * s) r) ^ 2 = Q r * (1 + Q' / (2 * Q r) * r) ^ 2 := by
  rw [(hasDerivAt_sqrt_mul_self hQ hQ_pos).deriv, mul_pow, Real.sq_sqrt hQ_pos.le]

/-! ### 3. Smooth Lorentzian Manifold Realization -/

/-- Open coordinate cylinder `ℝ × I × ℝ` in `(t, r, θ)` coordinates. -/
def radialDomain (I : Set ℝ) (hI : IsOpen I) : Opens (ℝ × ℝ × ℝ) :=
  ⟨{x : ℝ × ℝ × ℝ | x.2.1 ∈ I}, hI.preimage (continuous_fst.comp continuous_snd)⟩
theorem radialDomain_def (I : Set ℝ) (hI : IsOpen I) :
    (radialDomain I hI : Set (ℝ × ℝ × ℝ)) = {x : ℝ × ℝ × ℝ | x.2.1 ∈ I} := by dsimp [radialDomain]
@[simp] theorem mem_radialDomain {I : Set ℝ} {hI : IsOpen I} {x : ℝ × ℝ × ℝ} :
    x ∈ radialDomain I hI ↔ x.2.1 ∈ I := by dsimp [radialDomain]; rfl

/-- Standard coordinate basis vectors `∂_t`, `∂_r`, `∂_θ` on `ℝ × ℝ × ℝ`. -/
def spacetimeCoordVec (i : Fin 3) : ℝ × ℝ × ℝ :=
  match i with | 0 => (1, 0, 0) | 1 => (0, 1, 0) | 2 => (0, 0, 1)
theorem spacetimeCoordVec_def (i : Fin 3) : spacetimeCoordVec i =
    match i with | 0 => (1, 0, 0) | 1 => (0, 1, 0) | 2 => (0, 0, 1) := by
  dsimp [spacetimeCoordVec]; rfl
@[simp] theorem spacetimeCoordVec_zero : spacetimeCoordVec 0 = (1, 0, 0) := by
  dsimp [spacetimeCoordVec]
@[simp] theorem spacetimeCoordVec_one : spacetimeCoordVec 1 = (0, 1, 0) := by
  dsimp [spacetimeCoordVec]
@[simp] theorem spacetimeCoordVec_two : spacetimeCoordVec 2 = (0, 0, 1) := by
  dsimp [spacetimeCoordVec]

/-- Coordinate matrix of a smooth nondegenerate metric on an open subset of `ℝ × ℝ × ℝ`. -/
def spacetimeMetricMatrix {U : Opens (ℝ × ℝ × ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := U)) (x : U) :
    Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ g x (spacetimeCoordVec i) (spacetimeCoordVec j)
theorem spacetimeMetricMatrix_def {U : Opens (ℝ × ℝ × ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := U)) (x : U) :
    spacetimeMetricMatrix g x =
      Matrix.of fun i j ↦ g x (spacetimeCoordVec i) (spacetimeCoordVec j) := by
  dsimp [spacetimeMetricMatrix]
@[simp] theorem spacetimeMetricMatrix_apply {U : Opens (ℝ × ℝ × ℝ)}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := U)) (x : U) (i j : Fin 3) :
    spacetimeMetricMatrix g x i j = g x (spacetimeCoordVec i) (spacetimeCoordVec j) := by
  dsimp [spacetimeMetricMatrix]

private def coordFst := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def coordSnd := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def coordThd := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def gursesAmbientBilin (Ω : ℝ) (x : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  let L := coordFst + (Ω * x.2.1 ^ 2) • coordThd
  coordSnd.smulRight coordSnd + ((x.2.1 ^ 2) • coordThd).smulRight coordThd - L.smulRight L
private def gursesAmbientTangentBilin (Ω : ℝ) (x : ℝ × ℝ × ℝ) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x →L[ℝ] ℝ :=
  gursesAmbientBilin Ω x
private theorem gursesAmbientBilin_apply (Ω : ℝ) (x v w : ℝ × ℝ × ℝ) :
    gursesAmbientBilin Ω x v w = -(v.1 + Ω * x.2.1 ^ 2 * v.2.2) * (w.1 + Ω * x.2.1 ^ 2 * w.2.2) +
      v.2.1 * w.2.1 + x.2.1 ^ 2 * v.2.2 * w.2.2 := by
  simp only [gursesAmbientBilin, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, coordFst, coordSnd, coordThd,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd',
    Function.comp_apply, smul_eq_mul]; ring
private theorem contDiff_gursesAmbientBilin (Ω : ℝ) : ContDiff ℝ ∞ (gursesAmbientBilin Ω) := by
  have hr2 : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ ↦ x.2.1 ^ 2) := (contDiff_fst.comp contDiff_snd).pow 2
  have hL : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ ↦ coordFst + (Ω * x.2.1 ^ 2) • coordThd) :=
    (contDiff_const (c := coordFst)).add
      ((contDiff_const.mul hr2).smul (contDiff_const (c := coordThd)))
  have hR : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ ↦ (x.2.1 ^ 2) • coordThd) :=
    hr2.smul (contDiff_const (c := coordThd))
  exact ((contDiff_const (c := coordSnd.smulRight coordSnd)).add
    (hR.smulRight (contDiff_const (c := coordThd)))).sub (hL.smulRight hL)
private theorem gursesAmbientBilin_nondegenerate (Ω : ℝ) {x : ℝ × ℝ × ℝ} (hr : x.2.1 ≠ 0) :
    (gursesAmbientBilin Ω x).toBilinForm.Nondegenerate := by
  have hl (v : ℝ × ℝ × ℝ) (hv : ∀ w, gursesAmbientBilin Ω x v w = 0) : v = 0 := by
    have h1 := hv (0, 1, 0); have h0 := hv (1, 0, 0); have h2 := hv (0, 0, 1)
    rw [gursesAmbientBilin_apply] at h1 h0 h2; dsimp at h1 h0 h2
    have hv1 : v.2.1 = 0 := by linarith
    have hv0 : v.1 + Ω * x.2.1 ^ 2 * v.2.2 = 0 := by linarith
    have hv2 : v.2.2 = 0 :=
      (mul_eq_zero.mp (by rw [hv0] at h2; linarith)).resolve_left (pow_ne_zero 2 hr)
    exact Prod.ext (by rw [hv2, mul_zero, add_zero] at hv0; exact hv0) (Prod.ext hv1 hv2)
  exact ⟨hl, fun v hv ↦ hl v fun w ↦ by
    have hw := hv w; rw [ContinuousLinearMap.toBilinForm_apply, gursesAmbientBilin_apply] at hw
    rw [gursesAmbientBilin_apply]; linarith⟩
private theorem gursesAmbientTangentBilin_restrict_apply (Ω : ℝ) {U : Set ℝ} (hU : IsOpen U)
    (x : radialDomain U hU) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :
    restrictOpenTangentSpaceBilinear (gursesAmbientTangentBilin Ω) (radialDomain U hU) x v w =
      gursesAmbientBilin Ω x.1 (v : ℝ × ℝ × ℝ) (w : ℝ × ℝ × ℝ) := by
  rw [restrictOpenTangentSpaceBilinear_apply, tangentSpaceOpenEquiv_apply,
    tangentSpaceOpenEquiv_apply]; rfl

/-- Smooth `(2+1)`-dimensional Gürses metric on `radialDomain U hU` for any open `U ⊆ (0, ∞)`. -/
def gursesSpacetimeMetricOn (Ω : ℝ) {U : Set ℝ} (hU : IsOpen U) (hU_pos : ∀ r ∈ U, 0 < r) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := radialDomain U hU) where
  toContMDiffSection :=
    { toFun := restrictOpenTangentSpaceBilinear (gursesAmbientTangentBilin Ω) (radialDomain U hU)
      contMDiff_toFun := fun x₀ ↦ by
        refine contMDiffAt_restrictOpenTangentSpaceBilinear ?_; rw [contMDiffAt_section_iff]
        refine (contMDiffAt_iff_contDiffAt.mpr (contDiff_gursesAmbientBilin Ω).contDiffAt
          ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦
            ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_)
        have hsymm (u : ℝ × ℝ × ℝ) :
            (trivializationAt (ℝ × ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ)) x₀.1).symm x u = u := by
          simpa [trivializationAt_model_space_apply] using
            (trivializationAt (ℝ × ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ)) x₀.1).symm_apply_apply_mk
              (by simp) (u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x)
        change ((trivializationAt ((ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ)
          (fun y : ℝ × ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) y →L[ℝ]
            TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) y →L[ℝ] ℝ) (x₀ : ℝ × ℝ × ℝ))
          ⟨x, gursesAmbientTangentBilin Ω x⟩).2 v w = gursesAmbientBilin Ω x v w
        simp only [hom_trivializationAt_apply]
        rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
        simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
          LinearMap.id_apply, hsymm]; rfl }
  symm x := ⟨fun v w ↦ by
    have hsym (a b : ℝ × ℝ × ℝ) : gursesAmbientBilin Ω x.1 a b = gursesAmbientBilin Ω x.1 b a := by
      rw [gursesAmbientBilin_apply, gursesAmbientBilin_apply]; ring
    exact (gursesAmbientTangentBilin_restrict_apply Ω hU x v w).trans <|
      (hsym v w).trans (gursesAmbientTangentBilin_restrict_apply Ω hU x w v).symm⟩
  nondegenerate x :=
    have hnd := gursesAmbientBilin_nondegenerate Ω (hU_pos x.1.2.1 (mem_radialDomain.mp x.2)).ne'
    ⟨fun v hv ↦ hnd.1 (v : ℝ × ℝ × ℝ) fun w ↦
      (gursesAmbientTangentBilin_restrict_apply Ω hU x v w).symm.trans (hv w),
      fun v hv ↦ hnd.2 (v : ℝ × ℝ × ℝ) fun w ↦
      (gursesAmbientTangentBilin_restrict_apply Ω hU x w v).symm.trans (hv w)⟩
@[simp] theorem gursesSpacetimeMetricOn_apply (Ω : ℝ) {U : Set ℝ} {hU : IsOpen U}
    {hU_pos : ∀ r ∈ U, 0 < r} (x : radialDomain U hU) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :
    gursesSpacetimeMetricOn Ω hU hU_pos x v w =
      -((v : ℝ × ℝ × ℝ).1 + Ω * x.1.2.1 ^ 2 * (v : ℝ × ℝ × ℝ).2.2) *
          ((w : ℝ × ℝ × ℝ).1 + Ω * x.1.2.1 ^ 2 * (w : ℝ × ℝ × ℝ).2.2) +
        (v : ℝ × ℝ × ℝ).2.1 * (w : ℝ × ℝ × ℝ).2.1 +
        x.1.2.1 ^ 2 * (v : ℝ × ℝ × ℝ).2.2 * (w : ℝ × ℝ × ℝ).2.2 :=
  (gursesAmbientTangentBilin_restrict_apply Ω hU x v w).trans (gursesAmbientBilin_apply Ω x.1 v w)
theorem spacetimeMetricMatrix_gursesSpacetimeMetricOn (Ω : ℝ) {U : Set ℝ} {hU : IsOpen U}
    {hU_pos : ∀ r ∈ U, 0 < r} (x : radialDomain U hU) :
    spacetimeMetricMatrix (gursesSpacetimeMetricOn Ω hU hU_pos) x = gursesMatrix Ω x.1.2.1 := by
  ext i j; rw [spacetimeMetricMatrix_apply]
  refine (gursesSpacetimeMetricOn_apply Ω x (spacetimeCoordVec i) (spacetimeCoordVec j)).trans ?_
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, spacetimeCoordVec_zero,
    spacetimeCoordVec_one, spacetimeCoordVec_two, gursesMatrix_apply] <;> ring

theorem isLorentzianMetric_gursesSpacetimeMetricOn (Ω : ℝ) {U : Set ℝ} (hU : IsOpen U)
    (hU_pos : ∀ r ∈ U, 0 < r) : IsLorentzianMetric 2 (gursesSpacetimeMetricOn Ω hU hU_pos) := by
  rw [isLorentzianMetric_iff]; intro x
  let r := x.1.2.1; have hr : r ≠ 0 := (hU_pos r (mem_radialDomain.mp x.2)).ne'
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  let L0 : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) × ℝ) :=
    { toFun := fun v ↦ ((v.2.1, r * v.2.2), v.1 + Ω * r ^ 2 * v.2.2)
      invFun := fun u ↦ (u.2 - Ω * r * u.1.2, u.1.1, u.1.2 / r)
      map_add' := fun _ _ ↦ Prod.ext (Prod.ext rfl (by dsimp; ring)) (by dsimp; ring)
      map_smul' := fun _ _ ↦ Prod.ext (Prod.ext rfl (by dsimp; ring)) (by dsimp; ring)
      left_inv := fun _ ↦ Prod.ext (by field_simp [hr]; ring) (Prod.ext rfl (by field_simp [hr]))
      right_inv := fun _ ↦
        Prod.ext (Prod.ext rfl (by field_simp [hr])) (by field_simp [hr]; ring) }
  let eOpen := ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x).trans
    (NormedSpace.fromTangentSpace (x : ℝ × ℝ × ℝ))).toLinearEquiv
  let e : ((gursesSpacetimeMetricOn Ω hU hU_pos x).toBilinForm.toQuadraticMap).IsometryEquiv
      ((Qsq.prod Qsq).prod (-Qsq)) :=
    { toLinearEquiv := eOpen.trans L0
      map_app' := fun v ↦ by
        rw [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
          gursesSpacetimeMetricOn_apply]
        have hev : eOpen v = (v : ℝ × ℝ × ℝ) := by
          simp [eOpen, tangentSpaceOpenEquiv_apply]; rfl
        change ((Qsq.prod Qsq).prod (-Qsq)) (L0 (eOpen v)) = _; rw [hev]
        let v' : ℝ × ℝ × ℝ := v
        change (v'.2.1 * v'.2.1 + (r * v'.2.2) * (r * v'.2.2)) +
          -((v'.1 + Ω * r ^ 2 * v'.2.2) * (v'.1 + Ω * r ^ 2 * v'.2.2)) = _; dsimp [r, v']; ring }
  have ⟨hneg1, hrad⟩ := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp
    (fun s hs ↦ mul_self_pos.mpr hs)
  have hpos1 : sigPos Qsq = 1 := by
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq
      (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hrad)
    rw [hneg1, Module.finrank_self] at hsum; omega
  refine Prod.ext ?_ ?_ <;> simp [ContMDiffNondegenerateMetric.signature_fst,
    ContMDiffNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigPos_eq ⟨e⟩,
    QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩, QuadraticForm.sigPos_prod, QuadraticForm.sigNeg_prod,
    sigPos_neg, sigNeg_neg, hpos1, hneg1]

/-- The `(2+1)`-dimensional Gürses spacetime metric on `ℝ × (0, ∞) × ℝ`. -/
def gursesSpacetimeMetric (Ω : ℝ) : ContMDiffNondegenerateMetric
    (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := radialDomain (Set.Ioi 0) isOpen_Ioi) :=
  gursesSpacetimeMetricOn Ω isOpen_Ioi (fun _ hr ↦ hr)
@[simp] theorem gursesSpacetimeMetric_apply (Ω : ℝ) (x : radialDomain (Set.Ioi 0) isOpen_Ioi)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) : gursesSpacetimeMetric Ω x v w =
      -((v : ℝ × ℝ × ℝ).1 + Ω * x.1.2.1 ^ 2 * (v : ℝ × ℝ × ℝ).2.2) *
          ((w : ℝ × ℝ × ℝ).1 + Ω * x.1.2.1 ^ 2 * (w : ℝ × ℝ × ℝ).2.2) +
        (v : ℝ × ℝ × ℝ).2.1 * (w : ℝ × ℝ × ℝ).2.1 +
        x.1.2.1 ^ 2 * (v : ℝ × ℝ × ℝ).2.2 * (w : ℝ × ℝ × ℝ).2.2 :=
  gursesSpacetimeMetricOn_apply Ω x v w
theorem spacetimeMetricMatrix_gursesSpacetimeMetric (Ω : ℝ)
    (x : radialDomain (Set.Ioi 0) isOpen_Ioi) :
    spacetimeMetricMatrix (gursesSpacetimeMetric Ω) x = gursesMatrix Ω x.1.2.1 :=
  spacetimeMetricMatrix_gursesSpacetimeMetricOn Ω x
theorem isLorentzianMetric_gursesSpacetimeMetric (Ω : ℝ) :
    IsLorentzianMetric 2 (gursesSpacetimeMetric Ω) :=
  isLorentzianMetric_gursesSpacetimeMetricOn Ω isOpen_Ioi (fun _ hr ↦ hr)

private theorem contMDiff_radialDomain_const_vec {U : Set ℝ} (hU : IsOpen U) (c : ℝ × ℝ × ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) ∞
      (fun x : radialDomain U hU ↦ (⟨x, (c : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x)⟩ :
        TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (radialDomain U hU))) := fun x₀ ↦ by
  set T := trivializationAt (ℝ × ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ)) x₀
  set Ta := trivializationAt (ℝ × ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ)) x₀.1
  refine (contMDiffAt_section_iff (E := TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ))
    (s := fun x : radialDomain U hU ↦ (c : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x)) x₀).2
    ((contMDiffAt_const (c := c)).congr_of_eventuallyEq ?_)
  filter_upwards [eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
    (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (𝕜 := ℝ) x₀, T.open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt (ℝ × ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ)) x₀)] with x h1 hb
  have ha : Ta.symmL ℝ x.1 c = c := by
    rw [Trivialization.symmL_apply (R := ℝ) _ (by simp [Ta])]
    simpa [Ta, trivializationAt_model_space_apply] using
      Ta.symm_apply_apply_mk (by simp [Ta]) (c : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x.1)
  have hx : T.symm x c = (c : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) := by
    have h2 := h1 c; rw [ha, tangentSpaceOpenEquiv_apply] at h2
    rwa [← Trivialization.symmL_apply (R := ℝ) _ hb]
  exact (congrArg (fun u ↦ (T ⟨x, u⟩).2) hx.symm).trans (congrArg Prod.snd (T.apply_mk_symm hb c))

/-- Standard future time orientation `∂_t = (1, 0, 0)` on `gursesSpacetimeMetricOn`. -/
def gursesTimeOrientationOn (Ω : ℝ) {U : Set ℝ} (hU : IsOpen U) (hU_pos : ∀ r ∈ U, 0 < r) :
    TimeOrientation (gursesSpacetimeMetricOn Ω hU hU_pos) where
  timeField :=
    { toFun := fun x ↦ (((1, 0, 0) : ℝ × ℝ × ℝ) : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x)
      contMDiff_toFun := contMDiff_radialDomain_const_vec hU (1, 0, 0) }
  timelike x := by
    let v₀ : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x := ((1, 0, 0) : ℝ × ℝ × ℝ)
    change gursesSpacetimeMetricOn Ω hU hU_pos x v₀ v₀ < 0
    rw [gursesSpacetimeMetricOn_apply]; norm_num [v₀]
@[simp] theorem gursesTimeOrientationOn_apply (Ω : ℝ) {U : Set ℝ} {hU : IsOpen U}
    {hU_pos : ∀ r ∈ U, 0 < r} (x : radialDomain U hU) :
    (gursesTimeOrientationOn Ω hU hU_pos x : ℝ × ℝ × ℝ) = (1, 0, 0) := by
  dsimp [gursesTimeOrientationOn]; rfl

/-- Standard future time orientation `∂_t = (1, 0, 0)` on `gursesSpacetimeMetric Ω`. -/
def gursesTimeOrientation (Ω : ℝ) : TimeOrientation (gursesSpacetimeMetric Ω) :=
  gursesTimeOrientationOn Ω isOpen_Ioi (fun _ hr ↦ hr)
@[simp] theorem gursesTimeOrientation_apply (Ω : ℝ) (x : radialDomain (Set.Ioi 0) isOpen_Ioi) :
    (gursesTimeOrientation Ω x : ℝ × ℝ × ℝ) = (1, 0, 0) := gursesTimeOrientationOn_apply Ω x

/-- Construct a smooth radial diffeomorphism between open subsets of `ℝ`. -/
def radialOpenDiffeomorph {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    (rt rtInv : ℝ → ℝ) (hrt_sm : ContDiffOn ℝ ∞ rt I) (hrtInv_sm : ContDiffOn ℝ ∞ rtInv J)
    (h_fwd : ∀ r ∈ I, rt r ∈ J ∧ rtInv (rt r) = r)
    (h_bwd : ∀ s ∈ J, rtInv s ∈ I ∧ rt (rtInv s) = s) :
    (⟨I, hI⟩ : Opens ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ (⟨J, hJ⟩ : Opens ℝ) where
  toFun r := ⟨rt r, (h_fwd r r.2).1⟩; invFun s := ⟨rtInv s, (h_bwd s s.2).1⟩
  left_inv r := Subtype.ext (h_fwd r r.2).2; right_inv s := Subtype.ext (h_bwd s s.2).2
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff (⟨J, hJ⟩ : Opens ℝ) _).1 <|
    hrt_sm.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun r ↦ r.2
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff (⟨I, hI⟩ : Opens ℝ) _).1 <|
    hrtInv_sm.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun s ↦ s.2
@[simp] theorem radialOpenDiffeomorph_apply {I J : Set ℝ} {hI : IsOpen I} {hJ : IsOpen J}
    {rt rtInv : ℝ → ℝ} (hrt_sm : ContDiffOn ℝ ∞ rt I) (hrtInv_sm : ContDiffOn ℝ ∞ rtInv J)
    (h_fwd : ∀ r ∈ I, rt r ∈ J ∧ rtInv (rt r) = r)
    (h_bwd : ∀ s ∈ J, rtInv s ∈ I ∧ rt (rtInv s) = s) (r : (⟨I, hI⟩ : Opens ℝ)) :
    (radialOpenDiffeomorph hI hJ rt rtInv hrt_sm hrtInv_sm h_fwd h_bwd r : ℝ) = rt r := by
  dsimp [radialOpenDiffeomorph]; rfl
@[simp] theorem radialOpenDiffeomorph_symm_apply {I J : Set ℝ} {hI : IsOpen I} {hJ : IsOpen J}
    {rt rtInv : ℝ → ℝ} (hrt_sm : ContDiffOn ℝ ∞ rt I) (hrtInv_sm : ContDiffOn ℝ ∞ rtInv J)
    (h_fwd : ∀ r ∈ I, rt r ∈ J ∧ rtInv (rt r) = r)
    (h_bwd : ∀ s ∈ J, rtInv s ∈ I ∧ rt (rtInv s) = s) (s : (⟨J, hJ⟩ : Opens ℝ)) :
    ((radialOpenDiffeomorph hI hJ rt rtInv hrt_sm hrtInv_sm h_fwd h_bwd).symm s : ℝ) =
      rtInv s := by dsimp [radialOpenDiffeomorph]; rfl

section RadialPullback
variable {I J : Set ℝ} {hI : IsOpen I} {hJ : IsOpen J}

private theorem contMDiff_radialLift (f : (⟨I, hI⟩ : Opens ℝ) → (⟨J, hJ⟩ : Opens ℝ))
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f) : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun x : radialDomain I hI ↦ (⟨(x.1.1, (f ⟨x.1.2.1, mem_radialDomain.mp x.2⟩ : ℝ),
        x.1.2.2), mem_radialDomain.mpr (f _).2⟩ : radialDomain J hJ)) := by
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
  have hrad : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : radialDomain I hI ↦
      (⟨x.1.2.1, mem_radialDomain.mp x.2⟩ : (⟨I, hI⟩ : Opens ℝ))) := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
    exact contDiff_fst.contMDiff.comp (contDiff_snd.contMDiff.comp contMDiff_subtype_val)
  exact (contDiff_fst.contMDiff.comp contMDiff_subtype_val).prodMk_space
    ((contMDiff_subtype_val.comp (hf.comp hrad)).prodMk_space
      (contDiff_snd.contMDiff.comp (contDiff_snd.contMDiff.comp contMDiff_subtype_val)))

/-- Lift a smooth radial diffeomorphism `φ` to `(t, r, θ) ↦ (t, φ(r), θ)`. -/
def radialCoordDiffeomorph
    (φ : (⟨I, hI⟩ : Opens ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ (⟨J, hJ⟩ : Opens ℝ)) :
    radialDomain I hI ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ radialDomain J hJ where
  toFun x := ⟨(x.1.1, (φ ⟨x.1.2.1, mem_radialDomain.mp x.2⟩ : ℝ), x.1.2.2),
    mem_radialDomain.mpr (φ _).2⟩
  invFun y := ⟨(y.1.1, (φ.symm ⟨y.1.2.1, mem_radialDomain.mp y.2⟩ : ℝ), y.1.2.2),
    mem_radialDomain.mpr (φ.symm _).2⟩
  left_inv x := Subtype.ext (Prod.ext rfl (Prod.ext (by dsimp; simp) rfl))
  right_inv y := Subtype.ext (Prod.ext rfl (Prod.ext (by dsimp; simp) rfl))
  contMDiff_toFun := contMDiff_radialLift φ φ.contMDiff
  contMDiff_invFun := contMDiff_radialLift φ.symm φ.symm.contMDiff
@[simp] theorem radialCoordDiffeomorph_apply
    (φ : (⟨I, hI⟩ : Opens ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ (⟨J, hJ⟩ : Opens ℝ))
    (x : radialDomain I hI) : (radialCoordDiffeomorph φ x : ℝ × ℝ × ℝ) =
      (x.1.1, (φ ⟨x.1.2.1, mem_radialDomain.mp x.2⟩ : ℝ), x.1.2.2) := by
  dsimp [radialCoordDiffeomorph]; rfl
@[simp] theorem radialCoordDiffeomorph_symm_apply
    (φ : (⟨I, hI⟩ : Opens ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ (⟨J, hJ⟩ : Opens ℝ))
    (y : radialDomain J hJ) : ((radialCoordDiffeomorph φ).symm y : ℝ × ℝ × ℝ) =
      (y.1.1, (φ.symm ⟨y.1.2.1, mem_radialDomain.mp y.2⟩ : ℝ), y.1.2.2) := by
  dsimp [radialCoordDiffeomorph]; rfl

theorem isLorentzianMetric_pullback_radialCoordDiffeomorph (Ω : ℝ) (hJ_pos : ∀ r ∈ J, 0 < r)
    (φ : (⟨I, hI⟩ : Opens ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ (⟨J, hJ⟩ : Opens ℝ)) : IsLorentzianMetric 2
      ((gursesSpacetimeMetricOn Ω hJ hJ_pos).pullbackDiffeomorph (radialCoordDiffeomorph φ)) :=
  isLorentzianMetric_pullbackDiffeomorph
    (isLorentzianMetric_gursesSpacetimeMetricOn Ω hJ hJ_pos) (radialCoordDiffeomorph φ)

theorem mfderiv_radialCoordDiffeomorph_apply
    (φ : (⟨I, hI⟩ : Opens ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ (⟨J, hJ⟩ : Opens ℝ))
    {rt : ℝ → ℝ} (hrt : ∀ (s : ℝ) (hs : s ∈ I), (φ ⟨s, hs⟩ : ℝ) = rt s)
    (x : radialDomain I hI) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (radialCoordDiffeomorph φ) x v : ℝ × ℝ × ℝ) =
      ((v : ℝ × ℝ × ℝ).1, deriv rt x.1.2.1 * (v : ℝ × ℝ × ℝ).2.1, (v : ℝ × ℝ × ℝ).2.2) := by
  let A : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun z ↦ (z.1, rt z.2.1, z.2.2)
  have hcomp : Subtype.val ∘ radialCoordDiffeomorph φ = A ∘ Subtype.val := by
    ext y <;> first | rfl | exact hrt y.1.2.1 (mem_radialDomain.mp y.2)
  have hopen := tangentSpaceOpenEquiv_mfderiv_apply (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ))
    hcomp v
  have hrt_cmd : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ rt x.1.2.1 := by
    rw [← contMDiffAt_subtype_iff (U := (⟨I, hI⟩ : Opens ℝ))
      (x := ⟨x.1.2.1, mem_radialDomain.mp x.2⟩), (funext fun r ↦ (hrt r.1 r.2).symm :
      (fun r : (⟨I, hI⟩ : Opens ℝ) ↦ rt r) = Subtype.val ∘ φ)]
    exact (contMDiff_subtype_val.comp φ.contMDiff).contMDiffAt
  have hA : HasFDerivAt A (coordFst.prod
      (((ContinuousLinearMap.toSpanSingleton ℝ (deriv rt x.1.2.1)).comp coordSnd).prod coordThd))
      x.1 :=
    hasFDerivAt_fst.prodMk ((((contMDiffAt_iff_contDiffAt.mp hrt_cmd).differentiableAt
      (by simp)).hasDerivAt.hasFDerivAt.comp x.1
        (hasFDerivAt_fst.comp x.1 hasFDerivAt_snd)).prodMk
      (hasFDerivAt_snd.comp x.1 hasFDerivAt_snd))
  rw [tangentSpaceOpenEquiv_apply] at hopen; refine hopen.trans ?_
  rw [mfderiv_eq_fderiv, hA.fderiv]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    tangentSpaceOpenEquiv_apply, coordFst, coordSnd, coordThd]
  exact Prod.ext rfl (Prod.ext (mul_comm _ _) rfl)

theorem spacetimeMetricMatrix_pullback_radialCoordDiffeomorph (Ω : ℝ) (hJ_pos : ∀ r ∈ J, 0 < r)
    (φ : (⟨I, hI⟩ : Opens ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ (⟨J, hJ⟩ : Opens ℝ))
    {rt : ℝ → ℝ} (hrt : ∀ (s : ℝ) (hs : s ∈ I), (φ ⟨s, hs⟩ : ℝ) = rt s)
    (x : radialDomain I hI) (hr_ne : x.1.2.1 ≠ 0) : spacetimeMetricMatrix
        ((gursesSpacetimeMetricOn Ω hJ hJ_pos).pullbackDiffeomorph (radialCoordDiffeomorph φ)) x =
      deformedGursesMatrix Ω ((rt x.1.2.1 / x.1.2.1) ^ 2) ((deriv rt x.1.2.1) ^ 2) x.1.2.1 := by
  ext i j; rw [spacetimeMetricMatrix_apply]
  refine (ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply
    (gursesSpacetimeMetricOn Ω hJ hJ_pos) (radialCoordDiffeomorph φ) x
    (spacetimeCoordVec i) (spacetimeCoordVec j)).trans ?_
  rw [gursesSpacetimeMetricOn_apply,
    mfderiv_radialCoordDiffeomorph_apply φ hrt x (spacetimeCoordVec i),
    mfderiv_radialCoordDiffeomorph_apply φ hrt x (spacetimeCoordVec j),
    radialCoordDiffeomorph_apply, hrt x.1.2.1 (mem_radialDomain.mp x.2)]
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, spacetimeCoordVec_zero,
    spacetimeCoordVec_one, spacetimeCoordVec_two, deformedGursesMatrix_apply] <;>
    field_simp [hr_ne] <;> ring

end RadialPullback

theorem isLorentzianMetric_pullback_gursesSpacetimeMetric (Ω : ℝ)
    (φ : (⟨Set.Ioi 0, isOpen_Ioi⟩ : Opens ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯
      (⟨Set.Ioi 0, isOpen_Ioi⟩ : Opens ℝ)) : IsLorentzianMetric 2
      ((gursesSpacetimeMetric Ω).pullbackDiffeomorph (radialCoordDiffeomorph φ)) :=
  isLorentzianMetric_pullback_radialCoordDiffeomorph Ω (fun _ hr ↦ hr) φ

theorem spacetimeMetricMatrix_pullback_gursesSpacetimeMetric (Ω : ℝ)
    (φ : (⟨Set.Ioi 0, isOpen_Ioi⟩ : Opens ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯
      (⟨Set.Ioi 0, isOpen_Ioi⟩ : Opens ℝ))
    {rt : ℝ → ℝ} (hrt : ∀ (s : ℝ) (hs : s ∈ Set.Ioi (0 : ℝ)), (φ ⟨s, hs⟩ : ℝ) = rt s)
    (x : radialDomain (Set.Ioi 0) isOpen_Ioi) : spacetimeMetricMatrix
        ((gursesSpacetimeMetric Ω).pullbackDiffeomorph (radialCoordDiffeomorph φ)) x =
      deformedGursesMatrix Ω ((rt x.1.2.1 / x.1.2.1) ^ 2) ((deriv rt x.1.2.1) ^ 2) x.1.2.1 :=
  spacetimeMetricMatrix_pullback_radialCoordDiffeomorph Ω (fun _ hr ↦ hr) φ hrt x
    (mem_radialDomain.mp x.2).ne'

/-! ### 4. Section 4 Gürses-to-Gürses Specialization and Classification -/

/-- Radial deformation profile `Q(r) = e₀ + 3 c₀ / (μ r²)` producing another Gürses metric. -/
def gursesToGursesQ (e₀ c₀ μ r : ℝ) : ℝ := e₀ + 3 * c₀ / (μ * r ^ 2)
theorem gursesToGursesQ_def (e₀ c₀ μ r : ℝ) :
    gursesToGursesQ e₀ c₀ μ r = e₀ + 3 * c₀ / (μ * r ^ 2) := by dsimp [gursesToGursesQ]
/-- Position-dependent mass profile `m(r) = μ e₀² r² / (μ e₀ r² + 3 c₀)` (Eq. 38). -/
def gursesToGursesM (e₀ c₀ μ r : ℝ) : ℝ := μ * e₀ ^ 2 * r ^ 2 / (μ * e₀ * r ^ 2 + 3 * c₀)
theorem gursesToGursesM_def (e₀ c₀ μ r : ℝ) : gursesToGursesM e₀ c₀ μ r =
    μ * e₀ ^ 2 * r ^ 2 / (μ * e₀ * r ^ 2 + 3 * c₀) := by dsimp [gursesToGursesM]

theorem gursesToGursesQ_mul_sq (e₀ c₀ : ℝ) {μ r : ℝ} (hμ : μ ≠ 0) (hr : r ≠ 0) :
    gursesToGursesQ e₀ c₀ μ r * r ^ 2 = e₀ * r ^ 2 + 3 * c₀ / μ := by
  rw [gursesToGursesQ_def]; field_simp [hμ, hr]
theorem gursesToGursesM_inv (c₀ : ℝ) {e₀ μ r : ℝ} (hμ : μ ≠ 0) (he₀ : e₀ ≠ 0) (hr : r ≠ 0)
    (hden : μ * e₀ * r ^ 2 + 3 * c₀ ≠ 0) :
    (gursesToGursesM e₀ c₀ μ r)⁻¹ = 1 / e₀ + 3 * c₀ / (μ * e₀ ^ 2 * r ^ 2) := by
  rw [gursesToGursesM_def, inv_div]; field_simp [hμ, he₀, hr, hden]
theorem gursesToGurses_eq25 (e₀ c₀ : ℝ) {μ r : ℝ} (hμ : μ ≠ 0) (hr : r ≠ 0)
    (hden : μ * e₀ * r ^ 2 + 3 * c₀ ≠ 0) : gursesToGursesQ e₀ c₀ μ r *
      (1 + deriv (gursesToGursesQ e₀ c₀ μ) r / (2 * gursesToGursesQ e₀ c₀ μ r) * r) ^ 2 =
      gursesToGursesM e₀ c₀ μ r := by
  have hQ_frac : gursesToGursesQ e₀ c₀ μ r = (μ * e₀ * r ^ 2 + 3 * c₀) / (μ * r ^ 2) := by
    rw [gursesToGursesQ_def]; field_simp [hμ, hr]
  have hderivQ : HasDerivAt (gursesToGursesQ e₀ c₀ μ) (-6 * c₀ / (μ * r ^ 3)) r := by
    refine ((((hasDerivAt_const r (3 * c₀)).div ((hasDerivAt_pow 2 r).const_mul μ)
      (mul_ne_zero hμ (pow_ne_zero 2 hr))).const_add e₀).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (gursesToGursesQ_def e₀ c₀ μ s).symm)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_mul, zero_sub]
    field_simp [hμ, hr]; ring
  rw [hderivQ.deriv, hQ_frac, gursesToGursesM_def]; field_simp [hμ, hr, hden]; ring

theorem deformedGursesMatrix_gursesToGurses {e₀ c₀ μ r : ℝ} (hμ : μ ≠ 0) (he₀ : e₀ ≠ 0)
    (hr : r ≠ 0) (hden : μ * e₀ * r ^ 2 + 3 * c₀ ≠ 0) :
    deformedGursesMatrix (-μ / 3) (gursesToGursesQ e₀ c₀ μ r) (gursesToGursesM e₀ c₀ μ r) r =
      gursesGeneralMatrix 1 (1 / e₀) (3 * c₀ / (μ * e₀ ^ 2)) c₀ e₀ μ (-(μ ^ 2 / 27)) r := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gursesToGursesQ_def, gursesToGursesM_def,
    gursesLambdaZero_def, gursesPsi_def, gursesQ_def, gursesH_def] <;>
    field_simp [hμ, he₀, hr, hden] <;> ring
theorem deformedGursesMatrix_gursesToGurses_det {e₀ c₀ μ r : ℝ} (hμ : μ ≠ 0) (hr : r ≠ 0)
    (hden : μ * e₀ * r ^ 2 + 3 * c₀ ≠ 0) : (deformedGursesMatrix (-μ / 3)
      (gursesToGursesQ e₀ c₀ μ r) (gursesToGursesM e₀ c₀ μ r) r).det = -(e₀ * r) ^ 2 := by
  rw [deformedGursesMatrix_det, gursesToGursesQ_def, gursesToGursesM_def]; field_simp [hμ, hr, hden]
theorem deformedGursesInvMatrix_gursesToGurses {e₀ c₀ μ r : ℝ} (hμ : μ ≠ 0) (he₀ : e₀ ≠ 0)
    (hr : r ≠ 0) (hden : μ * e₀ * r ^ 2 + 3 * c₀ ≠ 0) :
    deformedGursesInvMatrix (-μ / 3) (gursesToGursesQ e₀ c₀ μ r) (gursesToGursesM e₀ c₀ μ r) r =
      gursesGeneralInvMatrix 1 (1 / e₀) (3 * c₀ / (μ * e₀ ^ 2)) c₀ e₀ μ (-(μ ^ 2 / 27)) r := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gursesToGursesQ_def, gursesToGursesM_def,
    gursesLambdaZero_def, gursesPsi_def, gursesQ_def, gursesH_def] <;>
    field_simp [hμ, he₀, hr, hden] <;> ring

private theorem eq_zero_of_quadratic_three {A B C t₁ t₂ t₃ : ℝ} (ht₁₂ : t₁ ≠ t₂)
    (ht₁₃ : t₁ ≠ t₃) (ht₂₃ : t₂ ≠ t₃) (h₁ : A * t₁ ^ 2 + B * t₁ + C = 0)
    (h₂ : A * t₂ ^ 2 + B * t₂ + C = 0) (h₃ : A * t₃ ^ 2 + B * t₃ + C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have h12 : A * (t₂ + t₁) + B = 0 := (mul_eq_zero.mp (by linear_combination h₂ - h₁ :
    (A * (t₂ + t₁) + B) * (t₂ - t₁) = 0)).resolve_right (sub_ne_zero.mpr ht₁₂.symm)
  have h13 : A * (t₃ + t₁) + B = 0 := (mul_eq_zero.mp (by linear_combination h₃ - h₁ :
    (A * (t₃ + t₁) + B) * (t₃ - t₁) = 0)).resolve_right (sub_ne_zero.mpr ht₁₃.symm)
  have hA : A = 0 := (mul_eq_zero.mp (by linear_combination h13 - h12 :
    A * (t₃ - t₂) = 0)).resolve_right (sub_ne_zero.mpr ht₂₃.symm)
  exact ⟨hA, by linear_combination h12 - (t₂ + t₁) * hA,
    by linear_combination h₁ - t₁ * (h12 - t₂ * hA)⟩
private theorem exists_three_lt_in_open {I : Set ℝ} (hI : IsOpen I) (hI_ne : I.Nonempty) :
    ∃ r₁ ∈ I, ∃ r₂ ∈ I, ∃ r₃ ∈ I, r₁ < r₂ ∧ r₂ < r₃ := by
  rcases hI_ne with ⟨r₁, hr₁⟩; obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI r₁ hr₁
  refine ⟨r₁, hr₁, r₁ + ε / 3, hball ?_, r₁ + 2 * ε / 3, hball ?_, by linarith, by linarith⟩ <;>
  · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith

/-- **Uniqueness of the Gürses-to-Gürses family** (Section 4–5): if a deformed Gürses metric with
`Q > 0` and `(d/dr √(Q(r) r²))² = m(r)` equals a general Gürses metric on a nonempty open
`I ⊆ (0, ∞)` (with `μ ≠ 0, e₀ ≠ 0`), then all parameters match Eqs. (36)–(39). -/
theorem gursesToGurses_classification {I : Set ℝ} (hI : IsOpen I) (hI_ne : I.Nonempty)
    (hI_pos : I ⊆ Set.Ioi 0) {Q m : ℝ → ℝ} {a₀ b₀ b₁ c₀ e₀ μ lam : ℝ}
    (hμ : μ ≠ 0) (he₀ : e₀ ≠ 0) (hQ_pos : ∀ r ∈ I, 0 < Q r)
    (hm_eq : ∀ r ∈ I, (deriv (fun s ↦ Real.sqrt (Q s * s ^ 2)) r) ^ 2 = m r)
    (hmat : ∀ r ∈ I, deformedGursesMatrix (-μ / 3) (Q r) (m r) r =
      gursesGeneralMatrix a₀ b₀ b₁ c₀ e₀ μ lam r) :
    a₀ = 1 ∧ gursesLambdaZero lam μ = 0 ∧ b₀ = 1 / e₀ ∧ b₁ = 3 * c₀ / (μ * e₀ ^ 2) ∧
      (∀ r ∈ I, Q r = gursesToGursesQ e₀ c₀ μ r) ∧ (∀ r ∈ I, m r = gursesToGursesM e₀ c₀ μ r) ∧
      (∀ r ∈ I, gursesPsi b₀ b₁ (gursesLambdaZero lam μ) r = (m r)⁻¹) := by
  rcases hI_ne with ⟨r₀, hr₀⟩
  have ha₀ : a₀ = 1 := by
    have h := congrArg (fun M ↦ M 0 0) (hmat r₀ hr₀); simp at h; linarith
  have hQ : ∀ r ∈ I, Q r = gursesToGursesQ e₀ c₀ μ r := fun r hr ↦ by
    have h := congrArg (fun M ↦ M 0 2) (hmat r hr)
    simp only [deformedGursesMatrix_apply, gursesGeneralMatrix_apply, gursesQ_def] at h
    rw [gursesToGursesQ_def]; field_simp [hμ, (hI_pos hr).ne']; linarith
  have hpos : ∀ r ∈ I, 0 < e₀ * r ^ 2 + 3 * c₀ / μ := fun r hr ↦ by
    rw [← gursesToGursesQ_mul_sq e₀ c₀ hμ (hI_pos hr).ne', ← hQ r hr]
    exact mul_pos (hQ_pos r hr) (pow_pos (hI_pos hr) 2)
  have hden : ∀ r ∈ I, μ * e₀ * r ^ 2 + 3 * c₀ ≠ 0 := fun r hr h0 ↦ by
    have := hpos r hr
    rw [show e₀ * r ^ 2 + 3 * c₀ / μ = (μ * e₀ * r ^ 2 + 3 * c₀) / μ by field_simp [hμ],
      h0, zero_div] at this; linarith
  have hm : ∀ r ∈ I, m r = gursesToGursesM e₀ c₀ μ r := fun r hr ↦ by
    have hev : (fun s ↦ Real.sqrt (Q s * s ^ 2)) =ᶠ[𝓝 r]
        (fun s ↦ Real.sqrt (e₀ * s ^ 2 + 3 * c₀ / μ)) := by
      filter_upwards [hI.mem_nhds hr] with s hs
      rw [hQ s hs, gursesToGursesQ_mul_sq e₀ c₀ hμ (hI_pos hs).ne']
    have hp : HasDerivAt (fun s ↦ Real.sqrt (e₀ * s ^ 2 + 3 * c₀ / μ))
        (e₀ * r / Real.sqrt (e₀ * r ^ 2 + 3 * c₀ / μ)) r := by
      refine ((((hasDerivAt_pow 2 r).const_mul e₀).add_const (3 * c₀ / μ)).sqrt
        (hpos r hr).ne').congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    rw [← hm_eq r hr, hev.deriv_eq, hp.deriv, div_pow, mul_pow,
      Real.sq_sqrt (hpos r hr).le, gursesToGursesM_def]
    field_simp [hμ, (hI_pos hr).ne', hden r hr, (hpos r hr).ne']
  have hψ : ∀ r ∈ I, gursesPsi b₀ b₁ (gursesLambdaZero lam μ) r = (m r)⁻¹ := fun r hr ↦ by
    have h := congrArg (fun M ↦ (M 1 1)⁻¹) (hmat r hr)
    simp only [deformedGursesMatrix_apply, gursesGeneralMatrix_apply, inv_inv] at h; exact h.symm
  have hq : ∀ r ∈ I, (3 * gursesLambdaZero lam μ / 4) * (r ^ 2) ^ 2 +
      (b₀ - 1 / e₀) * r ^ 2 + (b₁ - 3 * c₀ / (μ * e₀ ^ 2)) = 0 := fun r hr ↦ by
    have h := hψ r hr
    rw [gursesPsi_def, hm r hr, gursesToGursesM_inv c₀ hμ he₀ (hI_pos hr).ne' (hden r hr)] at h
    field_simp [hμ, he₀, (hI_pos hr).ne'] at h ⊢; linarith
  obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, h₁₂, h₂₃⟩ := exists_three_lt_in_open hI ⟨r₀, hr₀⟩
  have h₁ : 0 < r₁ := hI_pos hr₁
  have h₂ : 0 < r₂ := hI_pos hr₂
  obtain ⟨hA, hB, hC⟩ := eq_zero_of_quadratic_three ((sq_lt_sq₀ h₁.le h₂.le).mpr h₁₂).ne
    ((sq_lt_sq₀ h₁.le (hI_pos hr₃ : 0 < r₃).le).mpr (h₁₂.trans h₂₃)).ne
    ((sq_lt_sq₀ h₂.le (hI_pos hr₃ : 0 < r₃).le).mpr h₂₃).ne
    (hq r₁ hr₁) (hq r₂ hr₂) (hq r₃ hr₃)
  exact ⟨ha₀, by linarith, by linarith, by linarith, hQ, hm, hψ⟩

/-! ### 5. Section 5 Pseudo-Gürses Specialization -/

/-- Pseudo-Gürses radial coordinate transformation `r̃(r) = a r + b / r`. -/
def pseudoGursesRtilde (a b r : ℝ) : ℝ := a * r + b / r
theorem pseudoGursesRtilde_def (a b r : ℝ) :
    pseudoGursesRtilde a b r = a * r + b / r := by dsimp [pseudoGursesRtilde]
/-- Pseudo-Gürses deformation factor `Q(r) = (a + b / r²)²`. -/
def pseudoGursesQ (a b r : ℝ) : ℝ := (a + b / r ^ 2) ^ 2
theorem pseudoGursesQ_def (a b r : ℝ) :
    pseudoGursesQ a b r = (a + b / r ^ 2) ^ 2 := by dsimp [pseudoGursesQ]
/-- Pseudo-Gürses position-dependent mass profile `m(r) = (a - b / r²)²`. -/
def pseudoGursesM (a b r : ℝ) : ℝ := (a - b / r ^ 2) ^ 2
theorem pseudoGursesM_def (a b r : ℝ) :
    pseudoGursesM a b r = (a - b / r ^ 2) ^ 2 := by dsimp [pseudoGursesM]

theorem pseudoGursesQ_mul_sq (a b : ℝ) {r : ℝ} (hr : r ≠ 0) :
    pseudoGursesQ a b r * r ^ 2 = (pseudoGursesRtilde a b r) ^ 2 := by
  rw [pseudoGursesQ_def, pseudoGursesRtilde_def]; field_simp [hr]
theorem hasDerivAt_pseudoGursesRtilde (a b : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (pseudoGursesRtilde a b) (a - b / r ^ 2) r :=
  ((((hasDerivAt_id r).const_mul a).add ((hasDerivAt_inv hr).const_mul b)).congr_deriv
    (by simp [div_eq_mul_inv]; ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by simp [pseudoGursesRtilde_def, div_eq_mul_inv])
theorem deriv_pseudoGursesRtilde_sq (a b : ℝ) {r : ℝ} (hr : r ≠ 0) :
    (deriv (pseudoGursesRtilde a b) r) ^ 2 = pseudoGursesM a b r := by
  rw [(hasDerivAt_pseudoGursesRtilde a b hr).deriv, pseudoGursesM_def]
theorem pseudoGurses_eq25 (a b : ℝ) {r : ℝ} (hr : r ≠ 0) (hne : a + b / r ^ 2 ≠ 0) :
    pseudoGursesQ a b r * (1 + deriv (pseudoGursesQ a b) r / (2 * pseudoGursesQ a b r) * r) ^ 2 =
      pseudoGursesM a b r := by
  have hderivQ : HasDerivAt (pseudoGursesQ a b) (2 * (a + b / r ^ 2) * (-2 * b / r ^ 3)) r := by
    refine (((((hasDerivAt_const r b).div (hasDerivAt_pow 2 r)
      (pow_ne_zero 2 hr)).const_add a).pow 2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (pseudoGursesQ_def a b s).symm)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_mul, zero_sub, Pi.div_apply]
    field_simp [hr]
  have hne' : a * r ^ 2 + b ≠ 0 := fun h0 ↦ hne <| by rw [← zero_div (r ^ 2), ← h0]; field_simp [hr]
  rw [hderivQ.deriv, pseudoGursesQ_def, pseudoGursesM_def]
  field_simp [hr, hne, hne']; ring
theorem deformedGursesMatrix_pseudoGurses (Ω a b : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deformedGursesMatrix Ω (pseudoGursesQ a b r) (pseudoGursesM a b r) r =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => -1 | 0, 2 | 2, 0 => -Ω * (a * r + b / r) ^ 2 | 1, 1 => (a - b / r ^ 2) ^ 2
        | 2, 2 => (a * r + b / r) ^ 2 * (1 - Ω ^ 2 * (a * r + b / r) ^ 2) | _, _ => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk,
    deformedGursesMatrix_apply, Matrix.of_apply, pseudoGursesQ_def, pseudoGursesM_def] <;>
    field_simp [hr]

/-- **Non-membership of pseudo-Gürses in the Gürses-to-Gürses family**: whenever `b ≠ 0`,
`pseudoGursesQ a b r * r²` cannot equal `e₀ r² + 3 c₀ / μ` at three distinct positive radii. -/
theorem pseudoGurses_not_gursesToGurses {a b e₀ c₀ μ : ℝ} (hb : b ≠ 0) {S : Set ℝ}
    (hS_pos : S ⊆ Set.Ioi 0)
    (hS_three : ∃ r₁ ∈ S, ∃ r₂ ∈ S, ∃ r₃ ∈ S, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃) :
    ¬ ∀ r ∈ S, pseudoGursesQ a b r * r ^ 2 = e₀ * r ^ 2 + 3 * c₀ / μ := by
  intro heq; obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, h₁₂, h₁₃, h₂₃⟩ := hS_three
  have hquad : ∀ r ∈ S,
      (a ^ 2 - e₀) * (r ^ 2) ^ 2 + (2 * a * b - 3 * c₀ / μ) * r ^ 2 + b ^ 2 = 0 := fun r hr ↦ by
    have h := heq r hr; rw [pseudoGursesQ_mul_sq a b (hS_pos hr).ne', pseudoGursesRtilde_def] at h
    field_simp [(hS_pos hr).ne'] at h; linarith
  have hsq {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) : u ^ 2 ≠ v ^ 2 := fun h ↦
    hne <| (sq_eq_sq₀ (hS_pos hu).le (hS_pos hv).le).mp h
  obtain ⟨-, -, hC⟩ := eq_zero_of_quadratic_three (hsq hr₁ hr₂ h₁₂) (hsq hr₁ hr₃ h₁₃)
    (hsq hr₂ hr₃ h₂₃) (hquad r₁ hr₁) (hquad r₂ hr₂) (hquad r₃ hr₃)
  exact hb (sq_eq_zero_iff.mp hC)
theorem pseudoGurses_not_gursesToGurses_on_open {a b e₀ c₀ μ : ℝ} (hb : b ≠ 0)
    {I : Set ℝ} (hI : IsOpen I) (hI_ne : I.Nonempty) (hI_pos : I ⊆ Set.Ioi 0) :
    ¬ ∀ r ∈ I, pseudoGursesQ a b r * r ^ 2 = e₀ * r ^ 2 + 3 * c₀ / μ := by
  obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, hlt₁₂, hlt₂₃⟩ := exists_three_lt_in_open hI hI_ne
  exact pseudoGurses_not_gursesToGurses hb hI_pos
    ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, hlt₁₂.ne, (hlt₁₂.trans hlt₂₃).ne, hlt₂₃.ne⟩

end Papers.arxiv_2110_13833
end
