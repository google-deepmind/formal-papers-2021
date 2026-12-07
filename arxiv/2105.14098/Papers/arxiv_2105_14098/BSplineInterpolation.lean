module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Javaherian, Ben Cox, "Ray-based
   inversion accounting for scattering for biomedical ultrasound computed tomography",
   arXiv:2105.14098, https://arxiv.org/abs/2105.14098, DOI:
   https://doi.org/10.1088/1361-6420/ac28ed. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BSplineCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Grid-to-Ray Uniform Cubic B-Spline Interpolation and Regularity (`arXiv:2105.14098`)

Lean 4 formalization of Section 5.3 (``,
``, ``) of Ashkan Javaherian and Ben Cox,
*Ray-based inversion accounting for scattering for biomedical ultrasound tomography*
(`RayToWave_v3.tex`, `arXiv:2105.14098v2`).

The companion module `Papers.arxiv_2105_14098.RayDiscretization` formalizes Sections 5.2,
5.4–5.5, and Section 6.

## Main declarations

- `Papers.arxiv_2105_14098.cubicBSplineMatrix`, `Papers.arxiv_2105_14098.cubicMonomialVec`,
  `Papers.arxiv_2105_14098.cubicBSplinePoly`, `Papers.arxiv_2105_14098.cubicBSplinePolyDeriv`:
  `4 × 4` matrix polynomial formulation of `Y_0, Y_1, Y_2, Y_3` and their analytic derivatives.
- `Papers.arxiv_2105_14098.sum_cubicBSplinePoly`,
  `Papers.arxiv_2105_14098.sum_affine_cubicBSplinePoly`,
  `Papers.arxiv_2105_14098.sum_sq_cubicBSplinePoly`,
  `Papers.arxiv_2105_14098.cubicBSplinePoly_nonneg`,
  `Papers.arxiv_2105_14098.contDiff_cubicBSplinePoly`,
  `Papers.arxiv_2105_14098.hasDerivAt_cubicBSplinePoly`: partition of unity, affine/quadratic
  moments, nonnegativity on `[0, 1]`, smoothness, and analytic derivatives.
- `Papers.arxiv_2105_14098.cubicBSplinePoly_knot_value`,
  `Papers.arxiv_2105_14098.cubicBSplinePoly_knot_deriv`,
  `Papers.arxiv_2105_14098.cubicBSplinePoly_knot_deriv_two`: exact value, first-derivative, and
  second-derivative inter-cell knot matching.
- `Papers.arxiv_2105_14098.cubicBSplinePoly_eq_zBasis`,
  `Papers.arxiv_2105_14098.cubicBSplinePoly_eq_zBasis_shift`: Cox–de Boor bridge identifying
  `cubicBSplinePoly q` with `BSpline.zBasis` on `[0, 1)`.
- `Papers.arxiv_2105_14098.uniformCubicBSpline1D`,
  `Papers.arxiv_2105_14098.uniformCubicBSpline2D`,
  `Papers.arxiv_2105_14098.uniformCubicBSpline1D_const`,
  `Papers.arxiv_2105_14098.uniformCubicBSpline1D_affine`,
  `Papers.arxiv_2105_14098.uniformCubicBSpline1D_nonneg`,
  `Papers.arxiv_2105_14098.uniformCubicBSpline1D_pos`,
  `Papers.arxiv_2105_14098.uniformCubicBSpline2D_eq_iterated1D`,
  `Papers.arxiv_2105_14098.uniformCubicBSpline2D_const`,
  `Papers.arxiv_2105_14098.uniformCubicBSpline2D_affine`,
  `Papers.arxiv_2105_14098.uniformCubicBSpline2D_nonneg`,
  `Papers.arxiv_2105_14098.uniformCubicBSpline2D_pos`: 1D and 2D tensor-product interpolants,
  constant/affine reproduction, and nonnegativity/positivity preservation.
- `Papers.arxiv_2105_14098.contDiff_two_uniformCubicBSpline1D`,
  `Papers.arxiv_2105_14098.hasDerivAt_uniformCubicBSpline1D`,
  `Papers.arxiv_2105_14098.contDiff_two_uniformCubicBSpline2D`,
  `Papers.arxiv_2105_14098.hasFDerivAt_uniformCubicBSpline2D`,
  `Papers.arxiv_2105_14098.exists_not_contDiff_three_uniformCubicBSpline1D`: global $C^2$
  regularity, exact analytic directional derivatives/gradients (line 676), and $C^3$ sharpness
  witness.
- `Papers.arxiv_2105_14098.literalBSplineCellCoord`,
  `Papers.arxiv_2105_14098.literalBSplineCellCutoff`,
  `Papers.arxiv_2105_14098.not_continuous_literalBSplineCellCutoff`,
  `Papers.arxiv_2105_14098.not_contDiff_two_literalBSplineCellCutoff`: formal disproof showing
  that fixed-index cell cutoff is discontinuous (hence not $C^2$).

## Source correspondence

- **Section 5.3 (``, ``,
  ``, lines 630–677)**: `cubicBSplineMatrix`, `cubicMonomialVec`,
  `cubicBSplinePoly`, `cubicBSplinePolyDeriv`, `cubicBSplinePoly_eq_zBasis`,
  `uniformCubicBSpline1D`, `uniformCubicBSpline2D`, `contDiff_two_uniformCubicBSpline1D`,
  `hasDerivAt_uniformCubicBSpline1D`, `contDiff_two_uniformCubicBSpline2D`,
  `hasFDerivAt_uniformCubicBSpline2D`, `exists_not_contDiff_three_uniformCubicBSpline1D`.

## Formalization notes

1. **Section 5.3 (``, lines 639–650 — fixed-index B-spline cell cutoff)**:
   The displayed piecewise definitions of `u(x)` and `v(x)` fix a single grid index `i` and set
   `u(x) = (x - x_i) / Δx` on `(x_{i-1}, x_{i+1})` and `0` outside. For a fixed `i`, this function
   jumps discontinuously at `x_{i±1}`: `not_continuous_literalBSplineCellCutoff` and
   `not_contDiff_two_literalBSplineCellCutoff` construct an explicit control vector `Q` for which
   the literal formula is discontinuous (hence not $C^2$). Selecting the active cell index
   `i = ⌊(x - x₀) / Δx⌋` so `u ∈ [0, 1)` (`uniformCubicBSpline1D`, `uniformCubicBSpline2D`)
   restores the global $C^2$ regularity claimed on line 676 (`contDiff_two_uniformCubicBSpline1D`,
   `contDiff_two_uniformCubicBSpline2D`).
-/

@[expose] public section

open scoped ContDiff Matrix

namespace Papers.arxiv_2105_14098

section CubicBSplines

/-- The `4 × 4` coefficient matrix
`(1 / 6) • [[-1, 3, -3, 1], [3, -6, 0, 4], [-3, 3, 3, 1], [1, 0, 0, 0]]` defining the four uniform
cubic B-spline basis polynomials on `[0, 1)`. -/
noncomputable def cubicBSplineMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 6 : ℝ) • Matrix.of fun (q j : Fin 4) ↦
    (match q.1, j.1 with
    | 0, 0 => -1 | 0, 1 => 3  | 0, 2 => -3 | 0, 3 => 1
    | 1, 0 => 3  | 1, 1 => -6 | 1, 2 => 0  | 1, 3 => 4
    | 2, 0 => -3 | 2, 1 => 3  | 2, 2 => 3  | 2, 3 => 1
    | _, 0 => 1  | _, _ => 0 : ℝ)

theorem cubicBSplineMatrix_def :
    cubicBSplineMatrix = (1 / 6 : ℝ) • Matrix.of fun (q j : Fin 4) ↦
      (match q.1, j.1 with
      | 0, 0 => -1 | 0, 1 => 3  | 0, 2 => -3 | 0, 3 => 1
      | 1, 0 => 3  | 1, 1 => -6 | 1, 2 => 0  | 1, 3 => 4
      | 2, 0 => -3 | 2, 1 => 3  | 2, 2 => 3  | 2, 3 => 1
      | _, 0 => 1  | _, _ => 0 : ℝ) := rfl

@[simp, grind =]
theorem cubicBSplineMatrix_apply (q j : Fin 4) :
    cubicBSplineMatrix q j = (1 / 6 : ℝ) *
      (match q.1, j.1 with
      | 0, 0 => -1 | 0, 1 => 3  | 0, 2 => -3 | 0, 3 => 1
      | 1, 0 => 3  | 1, 1 => -6 | 1, 2 => 0  | 1, 3 => 4
      | 2, 0 => -3 | 2, 1 => 3  | 2, 2 => 3  | 2, 3 => 1
      | _, 0 => 1  | _, _ => 0 : ℝ) := rfl

/-- Cubic monomial basis vector `[u ^ 3, u ^ 2, u, 1]` indexed by `Fin 4`. -/
def cubicMonomialVec (u : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => u ^ 3
  | ⟨1, _⟩ => u ^ 2
  | ⟨2, _⟩ => u
  | ⟨3, _⟩ => 1

theorem cubicMonomialVec_def (u : ℝ) :
    cubicMonomialVec u = fun j : Fin 4 ↦
      match j.1 with
      | 0 => u ^ 3
      | 1 => u ^ 2
      | 2 => u
      | _ => 1 := by
  ext ⟨_ | _ | _ | _ | j, hj⟩ <;> try rfl
  omega

@[simp, grind =] theorem cubicMonomialVec_zero (u : ℝ) : cubicMonomialVec u 0 = u ^ 3 := rfl
@[simp, grind =] theorem cubicMonomialVec_one (u : ℝ) : cubicMonomialVec u 1 = u ^ 2 := rfl
@[simp, grind =] theorem cubicMonomialVec_two (u : ℝ) : cubicMonomialVec u 2 = u := rfl
@[simp, grind =] theorem cubicMonomialVec_three (u : ℝ) : cubicMonomialVec u 3 = 1 := rfl

/-- Uniform cubic B-spline basis polynomials `Y_q(u)` (`q : Fin 4`), defined by the matrix-vector
product `(cubicBSplineMatrix *ᵥ cubicMonomialVec u) q`. -/
noncomputable def cubicBSplinePoly (q : Fin 4) (u : ℝ) : ℝ :=
  cubicBSplineMatrix.mulVec (cubicMonomialVec u) q

theorem cubicBSplinePoly_def (q : Fin 4) :
    cubicBSplinePoly q = fun u ↦ cubicBSplineMatrix.mulVec (cubicMonomialVec u) q := rfl

theorem cubicBSplinePoly_apply (q : Fin 4) (u : ℝ) :
    cubicBSplinePoly q u = cubicBSplineMatrix.mulVec (cubicMonomialVec u) q := rfl

@[simp, grind =]
theorem cubicBSplinePoly_zero (u : ℝ) :
    cubicBSplinePoly 0 u = (-u ^ 3 + 3 * u ^ 2 - 3 * u + 1) / 6 := by
  rw [cubicBSplinePoly_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).1 = 3 from rfl, cubicBSplineMatrix_apply, cubicMonomialVec_zero,
    cubicMonomialVec_one, cubicMonomialVec_two, cubicMonomialVec_three]
  ring

@[simp, grind =]
theorem cubicBSplinePoly_one (u : ℝ) :
    cubicBSplinePoly 1 u = (3 * u ^ 3 - 6 * u ^ 2 + 4) / 6 := by
  rw [cubicBSplinePoly_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).1 = 3 from rfl, cubicBSplineMatrix_apply, cubicMonomialVec_zero,
    cubicMonomialVec_one, cubicMonomialVec_two, cubicMonomialVec_three]
  ring

@[simp, grind =]
theorem cubicBSplinePoly_two (u : ℝ) :
    cubicBSplinePoly 2 u = (-3 * u ^ 3 + 3 * u ^ 2 + 3 * u + 1) / 6 := by
  rw [cubicBSplinePoly_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).1 = 3 from rfl, cubicBSplineMatrix_apply, cubicMonomialVec_zero,
    cubicMonomialVec_one, cubicMonomialVec_two, cubicMonomialVec_three]
  ring

@[simp, grind =]
theorem cubicBSplinePoly_three (u : ℝ) :
    cubicBSplinePoly 3 u = u ^ 3 / 6 := by
  rw [cubicBSplinePoly_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).1 = 3 from rfl, cubicBSplineMatrix_apply, cubicMonomialVec_zero,
    cubicMonomialVec_one, cubicMonomialVec_two, cubicMonomialVec_three]
  ring

/-- Partition of unity `∑ q : Fin 4, Y_q(u) = 1` for every `u : ℝ`. -/
theorem sum_cubicBSplinePoly (u : ℝ) :
    ∑ q : Fin 4, cubicBSplinePoly q u = 1 := by
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, cubicBSplinePoly_zero, cubicBSplinePoly_one, cubicBSplinePoly_two,
    cubicBSplinePoly_three]
  ring

/-- Affine moment identity `∑ q : Fin 4, (q - 1) * Y_q(u) = u` for every `u : ℝ`. -/
theorem sum_affine_cubicBSplinePoly (u : ℝ) :
    ∑ q : Fin 4, ((q.1 : ℝ) - 1) * cubicBSplinePoly q u = u := by
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4).1 : ℝ) = 3 by norm_num, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    cubicBSplinePoly_zero, cubicBSplinePoly_one, cubicBSplinePoly_two, cubicBSplinePoly_three]
  ring

/-- Quadratic moment identity `∑ q : Fin 4, (q - 1) ^ 2 * Y_q(u) = u ^ 2 + 1 / 3` for every
`u : ℝ`. -/
theorem sum_sq_cubicBSplinePoly (u : ℝ) :
    ∑ q : Fin 4, ((q.1 : ℝ) - 1) ^ 2 * cubicBSplinePoly q u = u ^ 2 + 1 / 3 := by
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4).1 : ℝ) = 3 by norm_num, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    cubicBSplinePoly_zero, cubicBSplinePoly_one, cubicBSplinePoly_two, cubicBSplinePoly_three]
  ring

/-- Nonnegativity `0 ≤ Y_q(u)` of all four uniform cubic B-spline polynomials on `[0, 1]`. -/
theorem cubicBSplinePoly_nonneg (q : Fin 4) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    0 ≤ cubicBSplinePoly q u := by
  rcases hu with ⟨hu0, hu1⟩
  have h1 : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have h2 : 0 ≤ u * (1 - u) := mul_nonneg hu0 h1
  rcases q with ⟨_ | _ | _ | _ | q, hq⟩
  · change 0 ≤ cubicBSplinePoly 0 u
    rw [cubicBSplinePoly_zero, show (-u ^ 3 + 3 * u ^ 2 - 3 * u + 1) / 6 = (1 - u) ^ 3 / 6 by ring]
    positivity
  · change 0 ≤ cubicBSplinePoly 1 u
    rw [cubicBSplinePoly_one,
      show (3 * u ^ 3 - 6 * u ^ 2 + 4) / 6 = (1 + 3 * (1 - u) * (1 + u * (1 - u))) / 6 by ring]
    positivity
  · change 0 ≤ cubicBSplinePoly 2 u
    rw [cubicBSplinePoly_two,
      show (-3 * u ^ 3 + 3 * u ^ 2 + 3 * u + 1) / 6 =
        (1 + 3 * u * (1 + u * (1 - u))) / 6 by ring]
    positivity
  · change 0 ≤ cubicBSplinePoly 3 u
    rw [cubicBSplinePoly_three]
    positivity
  · omega

private lemma hasDerivAt_cubic (a b c d u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (a * x ^ 3 + b * x ^ 2 + c * x + d) / 6)
      ((3 * a * u ^ 2 + 2 * b * u + c) / 6) u := by
  have h3 : HasDerivAt (fun x : ℝ ↦ a * x ^ 3) (3 * a * u ^ 2) u :=
    (((hasDerivAt_id' u).fun_pow 3).const_mul a).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ ↦ b * x ^ 2) (2 * b * u) u :=
    (((hasDerivAt_id' u).fun_pow 2).const_mul b).congr_deriv (by ring)
  have h1 : HasDerivAt (fun x : ℝ ↦ c * x) c u :=
    ((hasDerivAt_id' u).const_mul c).congr_deriv (by ring)
  exact (((h3.add h2).add h1).add_const d).div_const 6

private lemma deriv_cubic (a b c d : ℝ) :
    deriv (fun x : ℝ ↦ (a * x ^ 3 + b * x ^ 2 + c * x + d) / 6) =
      fun u ↦ (3 * a * u ^ 2 + 2 * b * u + c) / 6 :=
  funext fun u ↦ (hasDerivAt_cubic a b c d u).deriv

private lemma deriv_two_cubic (a b c d : ℝ) :
    deriv (deriv (fun x : ℝ ↦ (a * x ^ 3 + b * x ^ 2 + c * x + d) / 6)) =
      fun u ↦ (6 * a * u + 2 * b) / 6 := by
  rw [deriv_cubic]
  ext u
  have h2 : HasDerivAt (fun x : ℝ ↦ 3 * a * x ^ 2) (6 * a * u) u :=
    (((hasDerivAt_id' u).fun_pow 2).const_mul (3 * a)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * b * x) (2 * b) u :=
    ((hasDerivAt_id' u).const_mul (2 * b)).congr_deriv (by ring)
  exact (((h2.add h1).add_const c).div_const 6).deriv

/-- Analytic first derivative `Y'_q(u)` of the uniform cubic B-spline polynomial
`cubicBSplinePoly q u`. -/
noncomputable def cubicBSplinePolyDeriv (q : Fin 4) (u : ℝ) : ℝ :=
  match q.1 with
  | 0 => (-3 * u ^ 2 + 6 * u - 3) / 6
  | 1 => (9 * u ^ 2 - 12 * u) / 6
  | 2 => (-9 * u ^ 2 + 6 * u + 3) / 6
  | _ => (3 * u ^ 2) / 6

theorem cubicBSplinePolyDeriv_def (q : Fin 4) :
    cubicBSplinePolyDeriv q = fun u ↦
      match q.1 with
      | 0 => (-3 * u ^ 2 + 6 * u - 3) / 6
      | 1 => (9 * u ^ 2 - 12 * u) / 6
      | 2 => (-9 * u ^ 2 + 6 * u + 3) / 6
      | _ => (3 * u ^ 2) / 6 := rfl

@[simp, grind =] theorem cubicBSplinePolyDeriv_zero (u : ℝ) :
    cubicBSplinePolyDeriv 0 u = (-3 * u ^ 2 + 6 * u - 3) / 6 := rfl
@[simp, grind =] theorem cubicBSplinePolyDeriv_one (u : ℝ) :
    cubicBSplinePolyDeriv 1 u = (9 * u ^ 2 - 12 * u) / 6 := rfl
@[simp, grind =] theorem cubicBSplinePolyDeriv_two (u : ℝ) :
    cubicBSplinePolyDeriv 2 u = (-9 * u ^ 2 + 6 * u + 3) / 6 := rfl
@[simp, grind =] theorem cubicBSplinePolyDeriv_three (u : ℝ) :
    cubicBSplinePolyDeriv 3 u = (3 * u ^ 2) / 6 := rfl

/-- Exact analytic derivative `HasDerivAt (cubicBSplinePoly q) (cubicBSplinePolyDeriv q u) u`. -/
theorem hasDerivAt_cubicBSplinePoly (q : Fin 4) (u : ℝ) :
    HasDerivAt (cubicBSplinePoly q) (cubicBSplinePolyDeriv q u) u := by
  fin_cases q
  · change HasDerivAt (cubicBSplinePoly 0) (cubicBSplinePolyDeriv 0 u) u
    rw [show cubicBSplinePoly 0 = fun x ↦ ((-1) * x ^ 3 + 3 * x ^ 2 + (-3) * x + 1) / 6 from
      funext fun x ↦ by rw [cubicBSplinePoly_zero]; ring, cubicBSplinePolyDeriv_zero]
    exact (hasDerivAt_cubic (-1) 3 (-3) 1 u).congr_deriv (by ring)
  · change HasDerivAt (cubicBSplinePoly 1) (cubicBSplinePolyDeriv 1 u) u
    rw [show cubicBSplinePoly 1 = fun x ↦ (3 * x ^ 3 + (-6) * x ^ 2 + 0 * x + 4) / 6 from
      funext fun x ↦ by rw [cubicBSplinePoly_one]; ring, cubicBSplinePolyDeriv_one]
    exact (hasDerivAt_cubic 3 (-6) 0 4 u).congr_deriv (by ring)
  · change HasDerivAt (cubicBSplinePoly 2) (cubicBSplinePolyDeriv 2 u) u
    rw [show cubicBSplinePoly 2 = fun x ↦ ((-3) * x ^ 3 + 3 * x ^ 2 + 3 * x + 1) / 6 from
      funext fun x ↦ by rw [cubicBSplinePoly_two], cubicBSplinePolyDeriv_two]
    exact (hasDerivAt_cubic (-3) 3 3 1 u).congr_deriv (by ring)
  · change HasDerivAt (cubicBSplinePoly 3) (cubicBSplinePolyDeriv 3 u) u
    rw [show cubicBSplinePoly 3 = fun x ↦ (1 * x ^ 3 + 0 * x ^ 2 + 0 * x + 0) / 6 from
      funext fun x ↦ by rw [cubicBSplinePoly_three]; ring, cubicBSplinePolyDeriv_three]
    exact (hasDerivAt_cubic 1 0 0 0 u).congr_deriv (by ring)

@[simp, grind =]
theorem deriv_cubicBSplinePoly (q : Fin 4) (u : ℝ) :
    deriv (cubicBSplinePoly q) u = cubicBSplinePolyDeriv q u :=
  (hasDerivAt_cubicBSplinePoly q u).deriv

/-- Smoothness (`ContDiff ℝ n` for every `n`) of each uniform cubic B-spline polynomial `Y_q`. -/
theorem contDiff_cubicBSplinePoly (q : Fin 4) {n : WithTop ℕ∞} :
    ContDiff ℝ n (cubicBSplinePoly q) := by
  fin_cases q
  · change ContDiff ℝ n (cubicBSplinePoly 0)
    rw [show cubicBSplinePoly 0 = fun u ↦ (-u ^ 3 + 3 * u ^ 2 - 3 * u + 1) / 6 from
      funext cubicBSplinePoly_zero]
    fun_prop
  · change ContDiff ℝ n (cubicBSplinePoly 1)
    rw [show cubicBSplinePoly 1 = fun u ↦ (3 * u ^ 3 - 6 * u ^ 2 + 4) / 6 from
      funext cubicBSplinePoly_one]
    fun_prop
  · change ContDiff ℝ n (cubicBSplinePoly 2)
    rw [show cubicBSplinePoly 2 = fun u ↦ (-3 * u ^ 3 + 3 * u ^ 2 + 3 * u + 1) / 6 from
      funext cubicBSplinePoly_two]
    fun_prop
  · change ContDiff ℝ n (cubicBSplinePoly 3)
    rw [show cubicBSplinePoly 3 = fun u ↦ u ^ 3 / 6 from funext cubicBSplinePoly_three]
    fun_prop

/-- Boundary endpoint vanishing `Y_0(1) = 0` and `Y_3(0) = 0`, together with exact inter-cell value
matching `Y_{q + 1}(1) = Y_q(0)` for `q ∈ {0, 1, 2}`. -/
theorem cubicBSplinePoly_knot_value :
    cubicBSplinePoly 0 1 = 0 ∧
      cubicBSplinePoly 3 0 = 0 ∧
      ∀ q : Fin 4, q.1 < 3 → cubicBSplinePoly (q + 1) 1 = cubicBSplinePoly q 0 := by
  refine ⟨by norm_num, by norm_num, fun q hq ↦ ?_⟩
  fin_cases q
  · change cubicBSplinePoly 1 1 = cubicBSplinePoly 0 0; norm_num
  · change cubicBSplinePoly 2 1 = cubicBSplinePoly 1 0; norm_num
  · change cubicBSplinePoly 3 1 = cubicBSplinePoly 2 0; norm_num
  · exact absurd hq (by decide)

private lemma cubicBSplinePoly_std_forms :
    (cubicBSplinePoly 0 = fun u ↦ ((-1) * u ^ 3 + 3 * u ^ 2 + (-3) * u + 1) / 6) ∧
      (cubicBSplinePoly 1 = fun u ↦ (3 * u ^ 3 + (-6) * u ^ 2 + 0 * u + 4) / 6) ∧
      (cubicBSplinePoly 2 = fun u ↦ ((-3) * u ^ 3 + 3 * u ^ 2 + 3 * u + 1) / 6) ∧
      (cubicBSplinePoly 3 = fun u ↦ (1 * u ^ 3 + 0 * u ^ 2 + 0 * u + 0) / 6) :=
  ⟨funext fun u ↦ by rw [cubicBSplinePoly_zero]; ring,
    funext fun u ↦ by rw [cubicBSplinePoly_one]; ring,
    funext fun u ↦ by rw [cubicBSplinePoly_two],
    funext fun u ↦ by rw [cubicBSplinePoly_three]; ring⟩

/-- Exact inter-cell first-derivative matching `Y'_{q + 1}(1) = Y'_q(0)` for `q ∈ {0, 1, 2}`,
together with `Y'_0(1) = 0` and `Y'_3(0) = 0`. -/
theorem cubicBSplinePoly_knot_deriv :
    deriv (cubicBSplinePoly 0) 1 = 0 ∧
      deriv (cubicBSplinePoly 3) 0 = 0 ∧
      ∀ q : Fin 4, q.1 < 3 →
        deriv (cubicBSplinePoly (q + 1)) 1 = deriv (cubicBSplinePoly q) 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := cubicBSplinePoly_std_forms
  refine ⟨by rw [h0, deriv_cubic]; norm_num, by rw [h3, deriv_cubic]; norm_num, fun q hq ↦ ?_⟩
  fin_cases q
  · change deriv (cubicBSplinePoly 1) 1 = deriv (cubicBSplinePoly 0) 0
    rw [h1, h0, deriv_cubic, deriv_cubic]; norm_num
  · change deriv (cubicBSplinePoly 2) 1 = deriv (cubicBSplinePoly 1) 0
    rw [h2, h1, deriv_cubic, deriv_cubic]; norm_num
  · change deriv (cubicBSplinePoly 3) 1 = deriv (cubicBSplinePoly 2) 0
    rw [h3, h2, deriv_cubic, deriv_cubic]; norm_num
  · exact absurd hq (by decide)

/-- Exact inter-cell second-derivative matching `Y''_{q + 1}(1) = Y''_q(0)` for `q ∈ {0, 1, 2}`,
together with `Y''_0(1) = 0` and `Y''_3(0) = 0`. -/
theorem cubicBSplinePoly_knot_deriv_two :
    deriv (deriv (cubicBSplinePoly 0)) 1 = 0 ∧
      deriv (deriv (cubicBSplinePoly 3)) 0 = 0 ∧
      ∀ q : Fin 4, q.1 < 3 →
        deriv (deriv (cubicBSplinePoly (q + 1))) 1 =
          deriv (deriv (cubicBSplinePoly q)) 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := cubicBSplinePoly_std_forms
  refine ⟨by rw [h0, deriv_two_cubic]; norm_num,
    by rw [h3, deriv_two_cubic]; norm_num, fun q hq ↦ ?_⟩
  fin_cases q
  · change deriv (deriv (cubicBSplinePoly 1)) 1 = deriv (deriv (cubicBSplinePoly 0)) 0
    rw [h1, h0, deriv_two_cubic, deriv_two_cubic]; norm_num
  · change deriv (deriv (cubicBSplinePoly 2)) 1 = deriv (deriv (cubicBSplinePoly 1)) 0
    rw [h2, h1, deriv_two_cubic, deriv_two_cubic]; norm_num
  · change deriv (deriv (cubicBSplinePoly 3)) 1 = deriv (deriv (cubicBSplinePoly 2)) 0
    rw [h3, h2, deriv_two_cubic, deriv_two_cubic]; norm_num
  · exact absurd hq (by decide)

/-- Exact bridge between the matrix polynomials `cubicBSplinePoly q` and the bi-infinite
Cox–de Boor cubic B-splines `BSpline.zBasis` on the uniform integer knot vector `m ↦ (m : ℝ)` over
the active knot span `u ∈ [0, 1)`. -/
theorem cubicBSplinePoly_eq_zBasis (q : Fin 4) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    cubicBSplinePoly q u = BSpline.zBasis (fun m : ℤ ↦ (m : ℝ)) 3 ((q.1 : ℤ) - 2) u := by
  let t : ℤ → ℝ := fun m ↦ (m : ℝ)
  have hz0_1 : BSpline.zBasis t 0 1 u = 1 := BSpline.zBasis_zero_of_mem_Ico (by simpa [t] using hu)
  have hz0_ne : ∀ j : ℤ, j ≠ 1 → BSpline.zBasis t 0 j u = 0 := fun j hj ↦ by
    refine BSpline.zBasis_zero_of_not_mem_Ico fun hmem ↦ hj ?_
    have h1 : (j : ℝ) - 1 < 1 := (by simpa [t] using hmem.1 : (j : ℝ) - 1 ≤ u).trans_lt hu.2
    have h2 : (0 : ℝ) < (j : ℝ) := hu.1.trans_lt hmem.2
    have hj1 : j < 2 := by exact_mod_cast (by linarith : (j : ℝ) < 2)
    have hj2 : 0 < j := by exact_mod_cast h2
    omega
  have hz1 : ∀ k : ℤ,
      BSpline.zBasis t 1 k u =
        (u - ((k - 1 : ℤ) : ℝ)) * BSpline.zBasis t 0 k u +
          (((k + 1 : ℤ) : ℝ) - u) * BSpline.zBasis t 0 (k + 1) u := fun k ↦ by
    rw [BSpline.zBasis_succ]
    simp only [t, Nat.cast_zero, add_zero]
    have hd1 : ((k : ℝ) - ((k - 1 : ℤ) : ℝ)) = 1 := by push_cast; ring
    have hd2 : (((k + 1 : ℤ) : ℝ) - (k : ℝ)) = 1 := by push_cast; ring
    rw [hd1, hd2, div_one, div_one]
  have hz1_m1 : BSpline.zBasis t 1 (-1) u = 0 := by
    rw [hz1, hz0_ne (-1) (by decide), hz0_ne (-1 + 1) (by decide)]; ring
  have hz1_0 : BSpline.zBasis t 1 0 u = 1 - u := by
    rw [hz1, hz0_ne 0 (by decide), show (0 : ℤ) + 1 = 1 from rfl, hz0_1]; push_cast; ring
  have hz1_1 : BSpline.zBasis t 1 1 u = u := by
    rw [hz1, hz0_1, hz0_ne (1 + 1) (by decide)]; push_cast; ring
  have hz1_2 : BSpline.zBasis t 1 2 u = 0 := by
    rw [hz1, hz0_ne 2 (by decide), hz0_ne (2 + 1) (by decide)]; ring
  have hz1_m2 : BSpline.zBasis t 1 (-2) u = 0 := by
    rw [hz1, hz0_ne (-2) (by decide), hz0_ne (-2 + 1) (by decide)]; ring
  have hz1_3 : BSpline.zBasis t 1 3 u = 0 := by
    rw [hz1, hz0_ne 3 (by decide), hz0_ne (3 + 1) (by decide)]; ring
  have hz2 : ∀ k : ℤ,
      BSpline.zBasis t 2 k u =
        ((u - ((k - 1 : ℤ) : ℝ)) / 2) * BSpline.zBasis t 1 k u +
          ((((k + 2 : ℤ) : ℝ) - u) / 2) * BSpline.zBasis t 1 (k + 1) u := fun k ↦ by
    rw [BSpline.zBasis_succ]
    simp only [t, Nat.cast_one]
    have hd1 : ((k : ℝ) + 1 - ((k : ℝ) - 1)) = 2 := by ring
    have hd2 : ((k : ℝ) + 1 + 1 - (k : ℝ)) = 2 := by ring
    push_cast
    rw [hd1, hd2]
    ring
  have hz2_m2 : BSpline.zBasis t 2 (-2) u = 0 := by
    rw [hz2, hz1_m2, show (-2 : ℤ) + 1 = -1 from rfl, hz1_m1]; ring
  have hz2_m1 : BSpline.zBasis t 2 (-1) u = (1 - u) ^ 2 / 2 := by
    rw [hz2, hz1_m1, show (-1 : ℤ) + 1 = 0 from rfl, hz1_0]; push_cast; ring
  have hz2_0 : BSpline.zBasis t 2 0 u = (1 + 2 * u - 2 * u ^ 2) / 2 := by
    rw [hz2, hz1_0, show (0 : ℤ) + 1 = 1 from rfl, hz1_1]; push_cast; ring
  have hz2_1 : BSpline.zBasis t 2 1 u = u ^ 2 / 2 := by
    rw [hz2, hz1_1, show (1 : ℤ) + 1 = 2 from rfl, hz1_2]; push_cast; ring
  have hz2_2 : BSpline.zBasis t 2 2 u = 0 := by
    rw [hz2, hz1_2, show (2 : ℤ) + 1 = 3 from rfl, hz1_3]; ring
  fin_cases q
  · change cubicBSplinePoly 0 u = BSpline.zBasis t 3 (-2) u
    rw [cubicBSplinePoly_zero, BSpline.zBasis_succ, hz2_m2,
      show (-2 : ℤ) + 1 = -1 from rfl, hz2_m1]; dsimp [t]; ring
  · change cubicBSplinePoly 1 u = BSpline.zBasis t 3 (-1) u
    rw [cubicBSplinePoly_one, BSpline.zBasis_succ, hz2_m1,
      show (-1 : ℤ) + 1 = 0 from rfl, hz2_0]; dsimp [t]; ring
  · change cubicBSplinePoly 2 u = BSpline.zBasis t 3 0 u
    rw [cubicBSplinePoly_two, BSpline.zBasis_succ, hz2_0,
      show (0 : ℤ) + 1 = 1 from rfl, hz2_1]; dsimp [t]; ring
  · change cubicBSplinePoly 3 u = BSpline.zBasis t 3 1 u
    rw [cubicBSplinePoly_three, BSpline.zBasis_succ, hz2_1,
      show (1 : ℤ) + 1 = 2 from rfl, hz2_2]; dsimp [t]; ring

/-- Shifted-knot corollary matching index `(q.1 : ℤ) - 3` on the shifted integer knot sequence
`m ↦ (m : ℝ) + 1`. -/
theorem cubicBSplinePoly_eq_zBasis_shift (q : Fin 4) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    cubicBSplinePoly q u =
      BSpline.zBasis (fun m : ℤ ↦ (m : ℝ) + 1) 3 ((q.1 : ℤ) - 3) u := by
  have hb1 := BSpline.zBasis_eq_basis_shift (fun m : ℤ ↦ (m : ℝ)) ((q.1 : ℤ) - 2) 3 0 u
  have hb2 := BSpline.zBasis_eq_basis_shift (fun m : ℤ ↦ (m : ℝ) + 1) ((q.1 : ℤ) - 3) 3 0 u
  simp only [Nat.cast_zero, add_zero] at hb1 hb2
  rw [cubicBSplinePoly_eq_zBasis q hu, hb1, hb2]
  congr 1
  ext j
  push_cast
  ring

/-- Uniform 1D cubic B-spline grid-to-ray interpolant with grid origin `x₀`, spacing `Δx`, and
control sequence `Q : ℤ → ℝ`, selecting the active cell `i = ⌊(x - x₀) / Δx⌋` and local coordinate
`u = (x - (x₀ + i * Δx)) / Δx`. -/
noncomputable def uniformCubicBSpline1D (x₀ Δx : ℝ) (Q : ℤ → ℝ) (x : ℝ) : ℝ :=
  let i : ℤ := ⌊(x - x₀) / Δx⌋
  let u : ℝ := (x - (x₀ + (i : ℝ) * Δx)) / Δx
  ∑ q : Fin 4, cubicBSplinePoly q u * Q (i + (q.1 : ℤ) - 1)

theorem uniformCubicBSpline1D_def (x₀ Δx : ℝ) (Q : ℤ → ℝ) :
    uniformCubicBSpline1D x₀ Δx Q = fun x ↦
      let i : ℤ := ⌊(x - x₀) / Δx⌋
      let u : ℝ := (x - (x₀ + (i : ℝ) * Δx)) / Δx
      ∑ q : Fin 4, cubicBSplinePoly q u * Q (i + (q.1 : ℤ) - 1) := rfl

@[simp, grind =]
theorem uniformCubicBSpline1D_apply (x₀ Δx : ℝ) (Q : ℤ → ℝ) (x : ℝ) :
    uniformCubicBSpline1D x₀ Δx Q x =
      ∑ q : Fin 4,
        cubicBSplinePoly q ((x - (x₀ + (⌊(x - x₀) / Δx⌋ : ℝ) * Δx)) / Δx) *
          Q (⌊(x - x₀) / Δx⌋ + (q.1 : ℤ) - 1) := rfl

/-- Uniform 2D tensor-product cubic B-spline grid-to-ray interpolant on `EuclideanSpace ℝ (Fin 2)`
with grid origin `x₀`, isotropic spacing `Δx`, and control grid `Q : ℤ → ℤ → ℝ`. -/
noncomputable def uniformCubicBSpline2D (x₀ : EuclideanSpace ℝ (Fin 2)) (Δx : ℝ)
    (Q : ℤ → ℤ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let i₁ : ℤ := ⌊(x 0 - x₀ 0) / Δx⌋
  let i₂ : ℤ := ⌊(x 1 - x₀ 1) / Δx⌋
  let u : ℝ := (x 0 - (x₀ 0 + (i₁ : ℝ) * Δx)) / Δx
  let v : ℝ := (x 1 - (x₀ 1 + (i₂ : ℝ) * Δx)) / Δx
  ∑ q₁ : Fin 4, ∑ q₂ : Fin 4,
    cubicBSplinePoly q₁ u * cubicBSplinePoly q₂ v *
      Q (i₁ + (q₁.1 : ℤ) - 1) (i₂ + (q₂.1 : ℤ) - 1)

theorem uniformCubicBSpline2D_def (x₀ : EuclideanSpace ℝ (Fin 2)) (Δx : ℝ) (Q : ℤ → ℤ → ℝ) :
    uniformCubicBSpline2D x₀ Δx Q = fun x ↦
      let i₁ : ℤ := ⌊(x 0 - x₀ 0) / Δx⌋
      let i₂ : ℤ := ⌊(x 1 - x₀ 1) / Δx⌋
      let u : ℝ := (x 0 - (x₀ 0 + (i₁ : ℝ) * Δx)) / Δx
      let v : ℝ := (x 1 - (x₀ 1 + (i₂ : ℝ) * Δx)) / Δx
      ∑ q₁ : Fin 4, ∑ q₂ : Fin 4,
        cubicBSplinePoly q₁ u * cubicBSplinePoly q₂ v *
          Q (i₁ + (q₁.1 : ℤ) - 1) (i₂ + (q₂.1 : ℤ) - 1) := rfl

@[simp, grind =]
theorem uniformCubicBSpline2D_apply (x₀ : EuclideanSpace ℝ (Fin 2)) (Δx : ℝ)
    (Q : ℤ → ℤ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    uniformCubicBSpline2D x₀ Δx Q x =
      ∑ q₁ : Fin 4, ∑ q₂ : Fin 4,
        cubicBSplinePoly q₁ ((x 0 - (x₀ 0 + (⌊(x 0 - x₀ 0) / Δx⌋ : ℝ) * Δx)) / Δx) *
          cubicBSplinePoly q₂ ((x 1 - (x₀ 1 + (⌊(x 1 - x₀ 1) / Δx⌋ : ℝ) * Δx)) / Δx) *
          Q (⌊(x 0 - x₀ 0) / Δx⌋ + (q₁.1 : ℤ) - 1)
            (⌊(x 1 - x₀ 1) / Δx⌋ + (q₂.1 : ℤ) - 1) := rfl

/-- Constant-field reproduction for `uniformCubicBSpline1D`. -/
theorem uniformCubicBSpline1D_const (x₀ Δx c x : ℝ) :
    uniformCubicBSpline1D x₀ Δx (fun _ ↦ c) x = c := by
  rw [uniformCubicBSpline1D_apply, ← Finset.sum_mul, sum_cubicBSplinePoly, one_mul]

/-- Affine-field reproduction for `uniformCubicBSpline1D` whenever `Δx ≠ 0`. -/
theorem uniformCubicBSpline1D_affine (x₀ : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0) (a b x : ℝ) :
    uniformCubicBSpline1D x₀ Δx (fun m ↦ a * (x₀ + (m : ℝ) * Δx) + b) x = a * x + b := by
  set i : ℤ := ⌊(x - x₀) / Δx⌋
  set u : ℝ := (x - (x₀ + (i : ℝ) * Δx)) / Δx
  have h1 : ∀ q : Fin 4,
      cubicBSplinePoly q u * (a * (x₀ + ((i + (q.1 : ℤ) - 1 : ℤ) : ℝ) * Δx) + b) =
        (a * (x₀ + (i : ℝ) * Δx) + b) * cubicBSplinePoly q u +
          (a * Δx) * (((q.1 : ℝ) - 1) * cubicBSplinePoly q u) := fun q ↦ by
    push_cast; ring
  rw [uniformCubicBSpline1D_apply]
  change ∑ q : Fin 4,
      cubicBSplinePoly q u * (a * (x₀ + ((i + (q.1 : ℤ) - 1 : ℤ) : ℝ) * Δx) + b) = a * x + b
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, sum_cubicBSplinePoly,
    sum_affine_cubicBSplinePoly]
  dsimp only [u]
  field_simp [hΔx]
  ring

/-- Iterated 1D representation of `uniformCubicBSpline2D`. -/
theorem uniformCubicBSpline2D_eq_iterated1D (x₀ : EuclideanSpace ℝ (Fin 2)) (Δx : ℝ)
    (Q : ℤ → ℤ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    uniformCubicBSpline2D x₀ Δx Q x =
      uniformCubicBSpline1D (x₀ 0) Δx
        (fun m₁ ↦ uniformCubicBSpline1D (x₀ 1) Δx (Q m₁) (x 1)) (x 0) := by
  rw [uniformCubicBSpline2D_apply, uniformCubicBSpline1D_apply]
  refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  rw [uniformCubicBSpline1D_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q₂ _ ↦ by ring

/-- Constant-field reproduction for `uniformCubicBSpline2D`. -/
theorem uniformCubicBSpline2D_const (x₀ : EuclideanSpace ℝ (Fin 2)) (Δx c : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    uniformCubicBSpline2D x₀ Δx (fun _ _ ↦ c) x = c := by
  rw [uniformCubicBSpline2D_eq_iterated1D]
  simp_rw [uniformCubicBSpline1D_const]

/-- Affine-field reproduction for `uniformCubicBSpline2D` whenever `Δx ≠ 0`. -/
theorem uniformCubicBSpline2D_affine (x₀ : EuclideanSpace ℝ (Fin 2)) {Δx : ℝ} (hΔx : Δx ≠ 0)
    (a₀ a₁ b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    uniformCubicBSpline2D x₀ Δx
        (fun m₁ m₂ ↦ a₀ * (x₀ 0 + (m₁ : ℝ) * Δx) + a₁ * (x₀ 1 + (m₂ : ℝ) * Δx) + b) x =
      a₀ * x 0 + a₁ * x 1 + b := by
  rw [uniformCubicBSpline2D_eq_iterated1D]
  have hinner : ∀ m₁ : ℤ,
      uniformCubicBSpline1D (x₀ 1) Δx
        (fun m₂ ↦ a₀ * (x₀ 0 + (m₁ : ℝ) * Δx) + a₁ * (x₀ 1 + (m₂ : ℝ) * Δx) + b) (x 1) =
        a₀ * (x₀ 0 + (m₁ : ℝ) * Δx) + (a₁ * x 1 + b) := fun m₁ ↦ by
    have hEq : (fun m₂ : ℤ ↦ a₀ * (x₀ 0 + (m₁ : ℝ) * Δx) + a₁ * (x₀ 1 + (m₂ : ℝ) * Δx) + b) =
        fun m₂ : ℤ ↦ a₁ * (x₀ 1 + (m₂ : ℝ) * Δx) + (a₀ * (x₀ 0 + (m₁ : ℝ) * Δx) + b) :=
      funext fun _ ↦ by ring
    rw [hEq, uniformCubicBSpline1D_affine (x₀ 1) hΔx]
    ring
  simp_rw [hinner]
  exact (uniformCubicBSpline1D_affine (x₀ 0) hΔx a₀ (a₁ * x 1 + b) (x 0)).trans (by ring)

/-- Nonnegativity preservation: if `0 < Δx` and `0 ≤ Q m` for all `m`, then
`0 ≤ uniformCubicBSpline1D x₀ Δx Q x`. -/
theorem uniformCubicBSpline1D_nonneg (x₀ : ℝ) {Δx : ℝ} (hΔx : 0 < Δx) {Q : ℤ → ℝ}
    (hQ : ∀ m, 0 ≤ Q m) (x : ℝ) :
    0 ≤ uniformCubicBSpline1D x₀ Δx Q x := by
  rw [uniformCubicBSpline1D_apply]
  have hu : (x - (x₀ + (⌊(x - x₀) / Δx⌋ : ℝ) * Δx)) / Δx ∈ Set.Icc 0 1 := by
    have hlo : (⌊(x - x₀) / Δx⌋ : ℝ) ≤ (x - x₀) / Δx := Int.floor_le _
    have hhi : (x - x₀) / Δx < (⌊(x - x₀) / Δx⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    refine ⟨div_nonneg ?_ hΔx.le, (div_le_one hΔx).mpr ?_⟩
    · have := mul_le_mul_of_nonneg_right hlo hΔx.le
      rw [div_mul_cancel₀ _ hΔx.ne'] at this; linarith
    · have := mul_lt_mul_of_pos_right hhi hΔx
      rw [div_mul_cancel₀ _ hΔx.ne'] at this; linarith
  exact Finset.sum_nonneg fun q _ ↦
    mul_nonneg (cubicBSplinePoly_nonneg q hu) (hQ _)

/-- Strict positivity preservation: if `0 < Δx` and `Q m ≥ c₀ > 0` for all `m`, then
`c₀ ≤ uniformCubicBSpline1D x₀ Δx Q x` (hence `0 < uniformCubicBSpline1D x₀ Δx Q x`). -/
theorem uniformCubicBSpline1D_pos (x₀ : ℝ) {Δx : ℝ} (hΔx : 0 < Δx) {Q : ℤ → ℝ} {c₀ : ℝ}
    (hQ : ∀ m, c₀ ≤ Q m) (x : ℝ) :
    c₀ ≤ uniformCubicBSpline1D x₀ Δx Q x := by
  have hdiff : 0 ≤ uniformCubicBSpline1D x₀ Δx (fun m ↦ Q m - c₀) x :=
    uniformCubicBSpline1D_nonneg x₀ hΔx (fun m ↦ sub_nonneg.mpr (hQ m)) x
  have hlin : uniformCubicBSpline1D x₀ Δx (fun m ↦ Q m - c₀) x =
      uniformCubicBSpline1D x₀ Δx Q x - c₀ := by
    simp only [uniformCubicBSpline1D_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_cubicBSplinePoly, one_mul]
  linarith

/-- Nonnegativity preservation for the 2D uniform cubic B-spline interpolant when `0 < Δx` and
`0 ≤ Q m₁ m₂`. -/
theorem uniformCubicBSpline2D_nonneg (x₀ : EuclideanSpace ℝ (Fin 2)) {Δx : ℝ} (hΔx : 0 < Δx)
    {Q : ℤ → ℤ → ℝ} (hQ : ∀ m₁ m₂, 0 ≤ Q m₁ m₂) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ uniformCubicBSpline2D x₀ Δx Q x := by
  rw [uniformCubicBSpline2D_eq_iterated1D]
  exact uniformCubicBSpline1D_nonneg (x₀ 0) hΔx
    (fun m₁ ↦ uniformCubicBSpline1D_nonneg (x₀ 1) hΔx (hQ m₁) (x 1)) (x 0)

/-- Lower-bound (positivity) preservation for the 2D uniform cubic B-spline interpolant when
`0 < Δx` and `c₀ ≤ Q m₁ m₂`. -/
theorem uniformCubicBSpline2D_pos (x₀ : EuclideanSpace ℝ (Fin 2)) {Δx : ℝ} (hΔx : 0 < Δx)
    {Q : ℤ → ℤ → ℝ} {c₀ : ℝ} (hQ : ∀ m₁ m₂, c₀ ≤ Q m₁ m₂) (x : EuclideanSpace ℝ (Fin 2)) :
    c₀ ≤ uniformCubicBSpline2D x₀ Δx Q x := by
  rw [uniformCubicBSpline2D_eq_iterated1D]
  exact uniformCubicBSpline1D_pos (x₀ 0) hΔx
    (fun m₁ ↦ uniformCubicBSpline1D_pos (x₀ 1) hΔx (hQ m₁) (x 1)) (x 0)

private def posCubic (w : ℝ) : ℝ := (max 0 w) ^ 3
private def posQuad (w : ℝ) : ℝ := 3 * (max 0 w) ^ 2
private def posLin (w : ℝ) : ℝ := 6 * max 0 w

private lemma hasDerivAt_posQuad (w : ℝ) : HasDerivAt posQuad (posLin w) w := by
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · have hEq : posQuad =ᶠ[nhds w] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hw] with y hy
      simp [posQuad, max_eq_left hy.le]
    have h0 : posLin w = 0 := by simp [posLin, max_eq_left hw.le]
    rw [h0]
    exact (hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq hEq
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : posQuad 0 = 0 := by simp [posQuad]
    have hlin0 : posLin 0 = 0 := by simp [posLin]
    rw [h0, hlin0]
    have hbd : Filter.Tendsto (fun t : ℝ ↦ 3 * |t|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      simpa using ((continuous_abs.const_mul (3 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun t ↦ ?_) hbd
    simp only [zero_add, sub_zero, smul_eq_mul, Real.norm_eq_abs, posQuad]
    rcases le_or_gt t 0 with ht | ht
    · rw [max_eq_left ht]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, abs_zero]
      positivity
    · rw [max_eq_right ht.le, show t⁻¹ * (3 * t ^ 2) = 3 * t by field_simp [ht.ne'],
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3), abs_of_pos ht]
  · have hEq : posQuad =ᶠ[nhds w] fun y ↦ 3 * y ^ 2 := by
      filter_upwards [Ioi_mem_nhds hw] with y hy
      simp [posQuad, max_eq_right hy.le]
    have hlin : posLin w = 6 * w := by simp [posLin, max_eq_right hw.le]
    rw [hlin]
    have hd : HasDerivAt (fun y : ℝ ↦ 3 * y ^ 2) (6 * w) w :=
      (((hasDerivAt_id' w).fun_pow 2).const_mul 3).congr_deriv (by ring)
    exact hd.congr_of_eventuallyEq hEq

private lemma hasDerivAt_posCubic (w : ℝ) : HasDerivAt posCubic (posQuad w) w := by
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · have hEq : posCubic =ᶠ[nhds w] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hw] with y hy
      simp [posCubic, max_eq_left hy.le]
    have h0 : posQuad w = 0 := by simp [posQuad, max_eq_left hw.le]
    rw [h0]
    exact (hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq hEq
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : posCubic 0 = 0 := by simp [posCubic]
    have hq0 : posQuad 0 = 0 := by simp [posQuad]
    rw [h0, hq0]
    have hbd : Filter.Tendsto (fun t : ℝ ↦ t ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hc : Continuous (fun t : ℝ ↦ t ^ 2) := continuous_id.pow 2
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun t ↦ ?_) hbd
    simp only [zero_add, sub_zero, smul_eq_mul, Real.norm_eq_abs, posCubic]
    rcases le_or_gt t 0 with ht | ht
    · rw [max_eq_left ht]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, abs_zero]
      positivity
    · rw [max_eq_right ht.le, show t⁻¹ * t ^ 3 = t ^ 2 by field_simp [ht.ne'],
        abs_of_nonneg (sq_nonneg t)]
  · have hEq : posCubic =ᶠ[nhds w] fun y ↦ y ^ 3 := by
      filter_upwards [Ioi_mem_nhds hw] with y hy
      simp [posCubic, max_eq_right hy.le]
    have hq : posQuad w = 3 * w ^ 2 := by simp [posQuad, max_eq_right hw.le]
    rw [hq]
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * w ^ 2) w :=
      ((hasDerivAt_id' w).fun_pow 3).congr_deriv (by ring)
    exact hd.congr_of_eventuallyEq hEq

private lemma contDiff_two_posCubic : ContDiff ℝ 2 posCubic := by
  have hLin : Continuous posLin := continuous_const.mul (continuous_const.max continuous_id)
  have hQuad : ContDiff ℝ 1 posQuad := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun w ↦ (hasDerivAt_posQuad w).differentiableAt, ?_⟩
    rwa [show deriv posQuad = posLin from funext fun w ↦ (hasDerivAt_posQuad w).deriv]
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun w ↦ (hasDerivAt_posCubic w).differentiableAt, by simp, ?_⟩
  rwa [show deriv posCubic = posQuad from funext fun w ↦ (hasDerivAt_posCubic w).deriv]

private noncomputable def cellBSplinePoly (Q : ℤ → ℝ) (i : ℤ) (y : ℝ) : ℝ :=
  ∑ q : Fin 4, cubicBSplinePoly q (y - (i : ℝ)) * Q (i + (q.1 : ℤ) - 1)

private lemma contDiff_cellBSplinePoly (Q : ℤ → ℝ) (i : ℤ) :
    ContDiff ℝ 2 (cellBSplinePoly Q i) :=
  ContDiff.sum fun q _ ↦
    ((contDiff_cubicBSplinePoly q).comp (contDiff_id.sub contDiff_const)).mul contDiff_const

private lemma cellBSplinePoly_jump (Q : ℤ → ℝ) (k : ℤ) (y : ℝ) :
    cellBSplinePoly Q k y =
      cellBSplinePoly Q (k - 1) y +
        ((Q (k + 2) - 4 * Q (k + 1) + 6 * Q k - 4 * Q (k - 1) + Q (k - 2)) / 6) *
          (y - (k : ℝ)) ^ 3 := by
  simp only [cellBSplinePoly, Fin.sum_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two, show ((3 : Fin 4).1 : ℤ) = 3 by decide, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, cubicBSplinePoly_zero, cubicBSplinePoly_one, cubicBSplinePoly_two,
    cubicBSplinePoly_three]
  rw [show k + 0 - 1 = k - 1 by omega, show k + 1 - 1 = k by omega,
    show k + 2 - 1 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega,
    show (k - 1) + 0 - 1 = k - 2 by omega, show (k - 1) + 1 - 1 = k - 1 by omega,
    show (k - 1) + 2 - 1 = k by omega, show (k - 1) + 3 - 1 = k + 1 by omega]
  push_cast
  ring

private lemma contDiff_two_uniformCubicBSpline1D_unit (Q : ℤ → ℝ) :
    ContDiff ℝ 2 (uniformCubicBSpline1D 0 1 Q) := by
  rw [contDiff_iff_contDiffAt]
  intro y₀
  have hunit : ∀ y : ℝ, uniformCubicBSpline1D 0 1 Q y = cellBSplinePoly Q ⌊y⌋ y := fun y ↦ by
    simp [uniformCubicBSpline1D_apply, cellBSplinePoly]
  let k : ℤ := ⌊y₀⌋
  rcases eq_or_lt_of_le (Int.floor_le y₀) with hyk | hlt
  · let g : ℝ → ℝ := fun y ↦ cellBSplinePoly Q (k - 1) y +
      ((Q (k + 2) - 4 * Q (k + 1) + 6 * Q k - 4 * Q (k - 1) + Q (k - 2)) / 6) *
        posCubic (y - (k : ℝ))
    have hg : ContDiff ℝ 2 g :=
      (contDiff_cellBSplinePoly Q (k - 1)).add
        (contDiff_const.mul (contDiff_two_posCubic.comp (contDiff_id.sub contDiff_const)))
    have hEq : uniformCubicBSpline1D 0 1 Q =ᶠ[nhds (k : ℝ)] g := by
      filter_upwards [Ioo_mem_nhds (by linarith : ((k : ℝ) - 1) < (k : ℝ))
        (by linarith : (k : ℝ) < (k : ℝ) + 1)] with y hy
      rw [hunit]
      rcases lt_or_ge y (k : ℝ) with hylt | hyge
      · have hfl : ⌊y⌋ = k - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hy.1],
          by push_cast; linarith⟩
        have hpc : posCubic (y - (k : ℝ)) = 0 := by
          simp [posCubic, max_eq_left (sub_nonpos.mpr hylt.le)]
        simp [g, hfl, hpc]
      · have hfl : ⌊y⌋ = k := Int.floor_eq_iff.mpr ⟨hyge, hy.2⟩
        have hpc : posCubic (y - (k : ℝ)) = (y - (k : ℝ)) ^ 3 := by
          simp [posCubic, max_eq_right (sub_nonneg.mpr hyge)]
        simp only [g, hfl, hpc]
        exact cellBSplinePoly_jump Q k y
    rw [← hyk]
    exact hg.contDiffAt.congr_of_eventuallyEq hEq
  · refine (contDiff_cellBSplinePoly Q k).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hlt (Int.lt_floor_add_one y₀)] with y hy
    rw [hunit, Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩]

private lemma uniformCubicBSpline1D_eq_unit (x₀ : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0) (Q : ℤ → ℝ)
    (x : ℝ) :
    uniformCubicBSpline1D x₀ Δx Q x = uniformCubicBSpline1D 0 1 Q ((x - x₀) / Δx) := by
  simp only [uniformCubicBSpline1D_apply, sub_zero, div_one, zero_add, mul_one]
  congr 1
  ext q
  congr 2
  field_simp [hΔx]
  ring

/-- Global $C^2$ regularity of the uniform 1D cubic B-spline interpolant `uniformCubicBSpline1D`
for any positive grid spacing `0 < Δx` and any control vector `Q : ℤ → ℝ`. -/
theorem contDiff_two_uniformCubicBSpline1D (x₀ : ℝ) {Δx : ℝ} (hΔx : 0 < Δx) (Q : ℤ → ℝ) :
    ContDiff ℝ 2 (uniformCubicBSpline1D x₀ Δx Q) := by
  have hEq : uniformCubicBSpline1D x₀ Δx Q =
      fun x ↦ uniformCubicBSpline1D 0 1 Q ((x - x₀) / Δx) :=
    funext (uniformCubicBSpline1D_eq_unit x₀ hΔx.ne' Q)
  rw [hEq]
  exact (contDiff_two_uniformCubicBSpline1D_unit Q).comp
    ((contDiff_id.sub contDiff_const).div_const Δx)

/-- Exact global analytic derivative of `uniformCubicBSpline1D x₀ Δx Q` at every `x : ℝ`
(both cell interiors and grid knots) for `0 < Δx`, in terms of `cubicBSplinePolyDeriv`. -/
theorem hasDerivAt_uniformCubicBSpline1D (x₀ : ℝ) {Δx : ℝ} (hΔx : 0 < Δx) (Q : ℤ → ℝ) (x : ℝ) :
    let i : ℤ := ⌊(x - x₀) / Δx⌋
    let u : ℝ := (x - (x₀ + (i : ℝ) * Δx)) / Δx
    HasDerivAt (uniformCubicBSpline1D x₀ Δx Q)
      ((∑ q : Fin 4, cubicBSplinePolyDeriv q u * Q (i + (q.1 : ℤ) - 1)) / Δx) x := by
  intro i u
  let y₀ : ℝ := (x - x₀) / Δx
  have hunit_diff : DifferentiableAt ℝ (uniformCubicBSpline1D 0 1 Q) y₀ :=
    (contDiff_two_uniformCubicBSpline1D_unit Q).differentiable (by norm_num) y₀
  have hcell_eq : ∀ᶠ y in nhdsWithin y₀ (Set.Ioi y₀),
      uniformCubicBSpline1D 0 1 Q y = cellBSplinePoly Q i y := by
    have hmem : Set.Ioi y₀ ∩ Set.Iio ((i : ℝ) + 1) ∈ nhdsWithin y₀ (Set.Ioi y₀) :=
      inter_mem_nhdsWithin _ (Iio_mem_nhds (Int.lt_floor_add_one y₀))
    filter_upwards [hmem] with y hy
    have hfl : ⌊y⌋ = i := Int.floor_eq_iff.mpr ⟨(Int.floor_le y₀).trans hy.1.le, hy.2⟩
    simp [uniformCubicBSpline1D_apply, cellBSplinePoly, hfl]
  have hcell_deriv : HasDerivAt (cellBSplinePoly Q i)
      (∑ q : Fin 4, cubicBSplinePolyDeriv q (y₀ - (i : ℝ)) * Q (i + (q.1 : ℤ) - 1)) y₀ := by
    change HasDerivAt
      (fun y ↦ ∑ q : Fin 4, cubicBSplinePoly q (y - (i : ℝ)) * Q (i + (q.1 : ℤ) - 1)) _ y₀
    refine HasDerivAt.sum (u := Finset.univ)
      (A := fun q (y : ℝ) ↦ cubicBSplinePoly q (y - (i : ℝ)) * Q (i + (q.1 : ℤ) - 1)) fun q _ ↦ ?_
    have hsub : HasDerivAt (fun y : ℝ ↦ y - (i : ℝ)) 1 y₀ :=
      ((hasDerivAt_id' y₀).sub_const (i : ℝ))
    exact (((hasDerivAt_cubicBSplinePoly q (y₀ - (i : ℝ))).comp y₀ hsub).mul_const
      (Q (i + (q.1 : ℤ) - 1))).congr_deriv (by ring)
  have hderiv_unit : HasDerivAt (uniformCubicBSpline1D 0 1 Q)
      (∑ q : Fin 4, cubicBSplinePolyDeriv q (y₀ - (i : ℝ)) * Q (i + (q.1 : ℤ) - 1)) y₀ := by
    have hr1 : HasDerivWithinAt (uniformCubicBSpline1D 0 1 Q)
        (deriv (uniformCubicBSpline1D 0 1 Q) y₀) (Set.Ioi y₀) y₀ :=
      hunit_diff.hasDerivAt.hasDerivWithinAt
    have hr2 : HasDerivWithinAt (uniformCubicBSpline1D 0 1 Q)
        (∑ q : Fin 4, cubicBSplinePolyDeriv q (y₀ - (i : ℝ)) * Q (i + (q.1 : ℤ) - 1))
        (Set.Ioi y₀) y₀ :=
      hcell_deriv.hasDerivWithinAt.congr_of_eventuallyEq hcell_eq (by
        simp [uniformCubicBSpline1D_apply, cellBSplinePoly, i, y₀])
    have hu : UniqueDiffWithinAt ℝ (Set.Ioi y₀) y₀ := uniqueDiffWithinAt_Ioi y₀
    have hdeq : deriv (uniformCubicBSpline1D 0 1 Q) y₀ =
        ∑ q : Fin 4, cubicBSplinePolyDeriv q (y₀ - (i : ℝ)) * Q (i + (q.1 : ℤ) - 1) :=
      (hr1.derivWithin hu).symm.trans (hr2.derivWithin hu)
    rw [← hdeq]
    exact hunit_diff.hasDerivAt
  have haff : HasDerivAt (fun w : ℝ ↦ (w - x₀) / Δx) (1 / Δx) x :=
    ((hasDerivAt_id' x).sub_const x₀).div_const Δx
  have hcomp : HasDerivAt (uniformCubicBSpline1D x₀ Δx Q)
      ((∑ q : Fin 4, cubicBSplinePolyDeriv q (y₀ - (i : ℝ)) * Q (i + (q.1 : ℤ) - 1)) *
        (1 / Δx)) x := by
    refine (hderiv_unit.comp x haff).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun w ↦ uniformCubicBSpline1D_eq_unit x₀ hΔx.ne' Q w
  have hu_eq : y₀ - (i : ℝ) = u := by dsimp only [y₀, u]; field_simp [hΔx.ne']; ring
  refine hcomp.congr_deriv ?_
  rw [hu_eq]
  ring

private lemma uniformCubicBSpline1D_unit_local_sum (Q : ℤ → ℝ) (I : ℤ) {z : ℝ}
    (hz : z ∈ Set.Ioo ((I : ℝ) - 1) ((I : ℝ) + 2)) :
    uniformCubicBSpline1D 0 1 Q z =
      ∑ m ∈ Finset.Icc (I - 2) (I + 3),
        Q m * uniformCubicBSpline1D 0 1 (fun n ↦ if n = m then 1 else 0) z := by
  simp_rw [uniformCubicBSpline1D_apply]
  have hsum :
      (∑ m ∈ Finset.Icc (I - 2) (I + 3),
        Q m * ∑ q : Fin 4, cubicBSplinePoly q ((z - (0 + (⌊(z - 0) / 1⌋ : ℝ) * 1)) / 1) *
          (if ⌊(z - 0) / 1⌋ + (q.1 : ℤ) - 1 = m then 1 else 0)) =
      ∑ q : Fin 4, ∑ m ∈ Finset.Icc (I - 2) (I + 3),
        (if ⌊(z - 0) / 1⌋ + (q.1 : ℤ) - 1 = m then
          cubicBSplinePoly q ((z - (0 + (⌊(z - 0) / 1⌋ : ℝ) * 1)) / 1) * Q m else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> ring
  rw [hsum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hfl_eq : ⌊(z - 0) / 1⌋ = ⌊z⌋ := by simp
  have hmem : ⌊(z - 0) / 1⌋ + (q.1 : ℤ) - 1 ∈ Finset.Icc (I - 2) (I + 3) := by
    rw [hfl_eq, Finset.mem_Icc]
    have hlo : ((I - 2 : ℤ) : ℝ) < (⌊z⌋ : ℝ) := by
      push_cast; linarith [hz.1, Int.lt_floor_add_one z]
    have hhi : (⌊z⌋ : ℝ) < ((I + 2 : ℤ) : ℝ) :=
      (Int.floor_le z).trans_lt (by push_cast; exact hz.2)
    have hi1 : I - 2 < ⌊z⌋ := Int.cast_lt.mp hlo
    have hi2 : ⌊z⌋ < I + 2 := Int.cast_lt.mp hhi
    have hq := q.2
    omega
  rw [Finset.sum_ite_eq, ite_eq_left hmem]

/-- Global $C^2$ regularity of the uniform 2D tensor-product cubic B-spline interpolant
`uniformCubicBSpline2D` for any positive grid spacing `0 < Δx` and control grid `Q`. -/
theorem contDiff_two_uniformCubicBSpline2D (x₀ : EuclideanSpace ℝ (Fin 2)) {Δx : ℝ}
    (hΔx : 0 < Δx) (Q : ℤ → ℤ → ℝ) :
    ContDiff ℝ 2 (uniformCubicBSpline2D x₀ Δx Q) := by
  have hscale : uniformCubicBSpline2D x₀ Δx Q =
      fun x ↦ uniformCubicBSpline2D 0 1 Q (Δx⁻¹ • (x - x₀)) := by
    ext x
    rw [uniformCubicBSpline2D_eq_iterated1D, uniformCubicBSpline2D_eq_iterated1D]
    have hx0 : (x 0 - x₀ 0) / Δx = (Δx⁻¹ • (x - x₀)) 0 := by simp [div_eq_inv_mul]
    have hx1 : (x 1 - x₀ 1) / Δx = (Δx⁻¹ • (x - x₀)) 1 := by simp [div_eq_inv_mul]
    rw [uniformCubicBSpline1D_eq_unit (x₀ 0) hΔx.ne', hx0]
    simp only [PiLp.zero_apply]
    congr 2
    ext m₁
    rw [uniformCubicBSpline1D_eq_unit (x₀ 1) hΔx.ne', hx1]
  rw [hscale]
  suffices hunit : ContDiff ℝ 2 (uniformCubicBSpline2D 0 1 Q) from
    hunit.comp ((contDiff_id.sub contDiff_const).const_smul Δx⁻¹)
  rw [contDiff_iff_contDiffAt]
  intro z
  let I₀ : ℤ := ⌊z 0⌋
  let I₁ : ℤ := ⌊z 1⌋
  let φ : ℤ → ℝ → ℝ := fun m t ↦ uniformCubicBSpline1D 0 1 (fun n ↦ if n = m then 1 else 0) t
  have hφ : ∀ m : ℤ, ContDiff ℝ 2 (φ m) := fun m ↦ contDiff_two_uniformCubicBSpline1D_unit _
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦
    ∑ m₁ ∈ Finset.Icc (I₀ - 2) (I₀ + 3),
      (∑ m₂ ∈ Finset.Icc (I₁ - 2) (I₁ + 3), Q m₁ m₂ * φ m₂ (proj1 w)) * φ m₁ (proj0 w)
  have hF : ContDiff ℝ 2 F :=
    ContDiff.sum fun m₁ _ ↦
      (ContDiff.sum fun m₂ _ ↦ contDiff_const.mul ((hφ m₂).comp proj1.contDiff)).mul
        ((hφ m₁).comp proj0.contDiff)
  have hU0 : {w : EuclideanSpace ℝ (Fin 2) | w 0 ∈ Set.Ioo ((I₀ : ℝ) - 1) ((I₀ : ℝ) + 2)} ∈
      nhds z :=
    proj0.continuous.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by change (I₀ : ℝ) - 1 < z 0; linarith [Int.floor_le (z 0)])
        (by change z 0 < (I₀ : ℝ) + 2; linarith [Int.lt_floor_add_one (z 0)]))
  have hU1 : {w : EuclideanSpace ℝ (Fin 2) | w 1 ∈ Set.Ioo ((I₁ : ℝ) - 1) ((I₁ : ℝ) + 2)} ∈
      nhds z :=
    proj1.continuous.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by change (I₁ : ℝ) - 1 < z 1; linarith [Int.floor_le (z 1)])
        (by change z 1 < (I₁ : ℝ) + 2; linarith [Int.lt_floor_add_one (z 1)]))
  refine hF.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hU0, hU1] with w hw0 hw1
  rw [uniformCubicBSpline2D_eq_iterated1D, PiLp.zero_apply, PiLp.zero_apply,
    uniformCubicBSpline1D_unit_local_sum _ I₀ hw0]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [uniformCubicBSpline1D_unit_local_sum _ I₁ hw1]
  rfl

/-- Analytic partial derivatives and total Fréchet derivative of the 2D uniform cubic B-spline
interpolant `uniformCubicBSpline2D` at every `x : EuclideanSpace ℝ (Fin 2)` when `0 < Δx`. -/
theorem hasFDerivAt_uniformCubicBSpline2D (x₀ : EuclideanSpace ℝ (Fin 2)) {Δx : ℝ}
    (hΔx : 0 < Δx) (Q : ℤ → ℤ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    let i₁ : ℤ := ⌊(x 0 - x₀ 0) / Δx⌋
    let i₂ : ℤ := ⌊(x 1 - x₀ 1) / Δx⌋
    let u : ℝ := (x 0 - (x₀ 0 + (i₁ : ℝ) * Δx)) / Δx
    let v : ℝ := (x 1 - (x₀ 1 + (i₂ : ℝ) * Δx)) / Δx
    let gx : ℝ := (∑ q₁ : Fin 4, ∑ q₂ : Fin 4,
      cubicBSplinePolyDeriv q₁ u * cubicBSplinePoly q₂ v *
        Q (i₁ + (q₁.1 : ℤ) - 1) (i₂ + (q₂.1 : ℤ) - 1)) / Δx
    let gy : ℝ := (∑ q₁ : Fin 4, ∑ q₂ : Fin 4,
      cubicBSplinePoly q₁ u * cubicBSplinePolyDeriv q₂ v *
        Q (i₁ + (q₁.1 : ℤ) - 1) (i₂ + (q₂.1 : ℤ) - 1)) / Δx
    HasFDerivAt (uniformCubicBSpline2D x₀ Δx Q)
      (gx • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) +
        gy • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)) x := by
  intro i₁ i₂ u v gx gy
  have hcd : ContDiff ℝ 2 (uniformCubicBSpline2D x₀ Δx Q) :=
    contDiff_two_uniformCubicBSpline2D x₀ hΔx Q
  have hdiff : DifferentiableAt ℝ (uniformCubicBSpline2D x₀ Δx Q) x :=
    hcd.differentiable (by norm_num) x
  have hf := hdiff.hasFDerivAt
  set L := fderiv ℝ (uniformCubicBSpline2D x₀ Δx Q) x
  have hcomp0 : HasDerivAt (fun t ↦ uniformCubicBSpline2D x₀ Δx Q
      (x + (t - x 0) • EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 0 1)) (x 0) := by
    have hg : HasDerivAt (fun t : ℝ ↦ x + (t - x 0) • EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1) (x 0) := by
      have := ((hasDerivAt_id' (x 0)).sub_const (x 0)).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      simpa using this.const_add x
    have hf0 : HasFDerivAt (uniformCubicBSpline2D x₀ Δx Q) L
        (x + (x 0 - x 0) • EuclideanSpace.single 0 1) := by
      simpa [sub_self, zero_smul, add_zero] using hf
    exact hf0.comp_hasDerivAt (x 0) hg
  have hcomp1 : HasDerivAt (fun t ↦ uniformCubicBSpline2D x₀ Δx Q
      (x + (t - x 1) • EuclideanSpace.single 1 1)) (L (EuclideanSpace.single 1 1)) (x 1) := by
    have hg : HasDerivAt (fun t : ℝ ↦ x + (t - x 1) • EuclideanSpace.single 1 1)
        (EuclideanSpace.single 1 1) (x 1) := by
      have := ((hasDerivAt_id' (x 1)).sub_const (x 1)).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      simpa using this.const_add x
    have hf1 : HasFDerivAt (uniformCubicBSpline2D x₀ Δx Q) L
        (x + (x 1 - x 1) • EuclideanSpace.single 1 1) := by
      simpa [sub_self, zero_smul, add_zero] using hf
    exact hf1.comp_hasDerivAt (x 1) hg
  have hslice0 : (fun t ↦ uniformCubicBSpline2D x₀ Δx Q
      (x + (t - x 0) • EuclideanSpace.single 0 1)) =
      uniformCubicBSpline1D (x₀ 0) Δx
        (fun m₁ ↦ uniformCubicBSpline1D (x₀ 1) Δx (Q m₁) (x 1)) := by
    ext t
    rw [uniformCubicBSpline2D_eq_iterated1D]
    have hx0' : (x + (t - x 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = t := by
      simp [EuclideanSpace.single]
    have hx1' : (x + (t - x 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = x 1 := by
      simp [EuclideanSpace.single]
    rw [hx0', hx1']
  have hslice1 : (fun t ↦ uniformCubicBSpline2D x₀ Δx Q
      (x + (t - x 1) • EuclideanSpace.single 1 1)) =
      uniformCubicBSpline1D (x₀ 1) Δx
        (fun m₂ ↦ uniformCubicBSpline1D (x₀ 0) Δx (fun m₁ ↦ Q m₁ m₂) (x 0)) := by
    ext t
    rw [uniformCubicBSpline2D_apply, uniformCubicBSpline1D_apply]
    have hx0' : (x + (t - x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = x 0 := by
      simp [EuclideanSpace.single]
    have hx1' : (x + (t - x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = t := by
      simp [EuclideanSpace.single]
    rw [hx0', hx1', Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
    rw [uniformCubicBSpline1D_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q₁ _ ↦ by ring
  rw [hslice0] at hcomp0
  rw [hslice1] at hcomp1
  have hgx_eq : L (EuclideanSpace.single 0 1) = gx := by
    have hd := hcomp0.unique (hasDerivAt_uniformCubicBSpline1D (x₀ 0) hΔx _ (x 0))
    rw [hd]
    dsimp only [gx]
    congr 1
    simp_rw [uniformCubicBSpline1D_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ by
      dsimp only [u, v, i₁, i₂]; ring
  have hgy_eq : L (EuclideanSpace.single 1 1) = gy := by
    have hd := hcomp1.unique (hasDerivAt_uniformCubicBSpline1D (x₀ 1) hΔx _ (x 1))
    rw [hd]
    dsimp only [gy]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
    simp_rw [uniformCubicBSpline1D_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ ↦ by
      dsimp only [u, v, i₁, i₂]; ring
  have hL_eq : L = gx • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) +
      gy • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) := by
    ext vVec
    have hv_decomp : vVec = vVec 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        vVec 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext j; fin_cases j <;> simp [EuclideanSpace.single]
    conv_lhs => rw [hv_decomp]
    simp only [map_add, map_smul, add_apply, smul_apply,
      EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, hgx_eq, hgy_eq]
    ring
  rwa [← hL_eq]

/-- Sharpness of $C^2$ regularity: there exists a control vector `Q : ℤ → ℝ` for which
`uniformCubicBSpline1D 0 1 Q` is NOT $C^3$ on `ℝ` (its third derivative jumps from `0` to `6`
across `x = 0`). -/
theorem exists_not_contDiff_three_uniformCubicBSpline1D :
    ∃ Q : ℤ → ℝ, ¬ ContDiff ℝ 3 (uniformCubicBSpline1D 0 1 Q) := by
  let Q : ℤ → ℝ := fun m ↦ if m = 2 then 6 else 0
  refine ⟨Q, fun h3 ↦ ?_⟩
  let f : ℝ → ℝ := uniformCubicBSpline1D 0 1 Q
  have hf_neg : ∀ y ∈ Set.Ioo (-1 : ℝ) 0, f y = 0 := fun y hy ↦ by
    have hfl : ⌊(y - 0) / 1⌋ = -1 := by
      rw [sub_zero, div_one]
      exact Int.floor_eq_iff.mpr ⟨by norm_num; exact hy.1.le, by norm_num; exact hy.2⟩
    simp only [f, uniformCubicBSpline1D_apply, hfl, Fin.sum_univ_four, Fin.isValue, Fin.val_zero,
      Fin.val_one, Fin.val_two, show ((3 : Fin 4).1 : ℤ) = 3 by decide, Q]
    norm_num
  have hf_pos : ∀ y ∈ Set.Ioo (0 : ℝ) 1, f y = y ^ 3 := fun y hy ↦ by
    have hfl : ⌊(y - 0) / 1⌋ = 0 := by
      rw [sub_zero, div_one]
      exact Int.floor_eq_iff.mpr ⟨by norm_num; exact hy.1.le, by norm_num; exact hy.2⟩
    simp only [f, uniformCubicBSpline1D_apply, hfl, Fin.sum_univ_four, Fin.isValue, Fin.val_zero,
      Fin.val_one, Fin.val_two, show ((3 : Fin 4).1 : ℤ) = 3 by decide, Q]
    norm_num
  have hd2_neg : ∀ y ∈ Set.Ioo (-1 : ℝ) 0, deriv (deriv f) y = 0 := fun y hy ↦ by
    have hEq2 : deriv f =ᶠ[nhds y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      have hzEq : f =ᶠ[nhds z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw using hf_neg w hw
      simpa using hzEq.deriv_eq
    simpa using hEq2.deriv_eq
  have hd2_pos : ∀ y ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv f) y = 6 * y := fun y hy ↦ by
    have hEq2 : deriv f =ᶠ[nhds y] fun z ↦ 3 * z ^ 2 := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      have hzEq : f =ᶠ[nhds z] fun w ↦ w ^ 3 := by
        filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw using hf_pos w hw
      rw [hzEq.deriv_eq]
      exact (((hasDerivAt_id' z).fun_pow 3).congr_deriv (by ring)).deriv
    rw [hEq2.deriv_eq]
    exact ((((hasDerivAt_id' y).fun_pow 2).const_mul 3).congr_deriv (by ring)).deriv
  have hd2_diff : DifferentiableAt ℝ (deriv (deriv f)) 0 := by
    have hcd1 : ContDiff ℝ 1 (deriv (deriv f)) := by
      have hcd2 : ContDiff ℝ 2 (deriv f) := by
        rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv] at h3
        exact h3.2.2
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv] at hcd2
      exact hcd2.2.2
    exact (hcd1.differentiable one_ne_zero) 0
  have hp_tend : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hn_tend : Filter.Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) Filter.atTop (nhds (0 : ℝ)) := by
    simpa using hp_tend.neg
  have hd2_zero : deriv (deriv f) 0 = 0 := by
    have hlim1 := hd2_diff.continuousAt.tendsto.comp hn_tend
    have hlim2 : Filter.Tendsto ((deriv (deriv f)) ∘ fun n : ℕ ↦ -(1 / ((n : ℝ) + 1)))
        Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with n hn
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlt1 : 1 / ((n : ℝ) + 1) < 1 :=
        (div_lt_one hpos).mpr (by exact_mod_cast Nat.succ_lt_succ hn)
      exact (hd2_neg _ ⟨by linarith, neg_neg_of_pos (div_pos one_pos hpos)⟩).symm
    exact tendsto_nhds_unique hlim1 hlim2
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd2_diff.hasDerivAt
  rw [hd2_zero] at hslope
  have hneg_seq : Filter.Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1)))
      Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hn_tend, Filter.Eventually.of_forall fun n ↦
      Set.mem_compl_singleton_iff.mpr (neg_ne_zero.mpr (one_div_ne_zero (by positivity)))⟩
  have hpos_seq : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
      Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hp_tend, Filter.Eventually.of_forall fun n ↦
      Set.mem_compl_singleton_iff.mpr (one_div_ne_zero (by positivity))⟩
  have hl0 : Filter.Tendsto
      ((fun t : ℝ ↦ t⁻¹ • (deriv (deriv f) (0 + t) - 0)) ∘ fun n : ℕ ↦ -(1 / ((n : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_def]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt1 : 1 / ((n : ℝ) + 1) < 1 :=
      (div_lt_one hpos).mpr (by exact_mod_cast Nat.succ_lt_succ hn)
    rw [zero_add, sub_zero, hd2_neg _ ⟨by linarith, neg_neg_of_pos (div_pos one_pos hpos)⟩,
      smul_zero]
  have hl6 : Filter.Tendsto
      ((fun t : ℝ ↦ t⁻¹ • (deriv (deriv f) (0 + t) - 0)) ∘ fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
      Filter.atTop (nhds 6) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_def]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt1 : 1 / ((n : ℝ) + 1) < 1 :=
      (div_lt_one hpos).mpr (by exact_mod_cast Nat.succ_lt_succ hn)
    have hne : 1 / ((n : ℝ) + 1) ≠ 0 := one_div_ne_zero hpos.ne'
    rw [zero_add, sub_zero, hd2_pos _ ⟨div_pos one_pos hpos, hlt1⟩, smul_eq_mul]
    field_simp [hne]
  have hd_eq0 : deriv (deriv (deriv f)) 0 = 0 := tendsto_nhds_unique (hslope.comp hneg_seq) hl0
  have hd_eq6 : deriv (deriv (deriv f)) 0 = 6 := tendsto_nhds_unique (hslope.comp hpos_seq) hl6
  linarith

/-- Fixed-index local cell coordinate cutoff evaluating to `(x - (x₀ + i * Δx)) / Δx` on
`(x₀ + (i - 1) * Δx, x₀ + (i + 1) * Δx)` and `0` outside. -/
noncomputable def literalBSplineCellCoord (x₀ Δx : ℝ) (i : ℤ) (x : ℝ) : ℝ :=
  if x₀ + ((i : ℝ) - 1) * Δx < x ∧ x < x₀ + ((i : ℝ) + 1) * Δx then
    (x - (x₀ + (i : ℝ) * Δx)) / Δx
  else 0

theorem literalBSplineCellCoord_def (x₀ Δx : ℝ) (i : ℤ) :
    literalBSplineCellCoord x₀ Δx i = fun x ↦
      if x₀ + ((i : ℝ) - 1) * Δx < x ∧ x < x₀ + ((i : ℝ) + 1) * Δx then
        (x - (x₀ + (i : ℝ) * Δx)) / Δx
      else 0 := rfl

@[simp, grind =]
theorem literalBSplineCellCoord_apply (x₀ Δx : ℝ) (i : ℤ) (x : ℝ) :
    literalBSplineCellCoord x₀ Δx i x =
      if x₀ + ((i : ℝ) - 1) * Δx < x ∧ x < x₀ + ((i : ℝ) + 1) * Δx then
        (x - (x₀ + (i : ℝ) * Δx)) / Δx
      else 0 := rfl

/-- Literal fixed-index 1D B-spline sum `∑ q : Fin 4, Y_q(u_lit(x)) * Q(i + q - 1)` using
`literalBSplineCellCoord`. -/
noncomputable def literalBSplineCellCutoff (x₀ Δx : ℝ) (i : ℤ) (Q : ℤ → ℝ) (x : ℝ) : ℝ :=
  ∑ q : Fin 4, cubicBSplinePoly q (literalBSplineCellCoord x₀ Δx i x) * Q (i + (q.1 : ℤ) - 1)

theorem literalBSplineCellCutoff_def (x₀ Δx : ℝ) (i : ℤ) (Q : ℤ → ℝ) :
    literalBSplineCellCutoff x₀ Δx i Q = fun x ↦
      ∑ q : Fin 4, cubicBSplinePoly q (literalBSplineCellCoord x₀ Δx i x) *
        Q (i + (q.1 : ℤ) - 1) := rfl

@[simp, grind =]
theorem literalBSplineCellCutoff_apply (x₀ Δx : ℝ) (i : ℤ) (Q : ℤ → ℝ) (x : ℝ) :
    literalBSplineCellCutoff x₀ Δx i Q x =
      ∑ q : Fin 4, cubicBSplinePoly q (literalBSplineCellCoord x₀ Δx i x) *
        Q (i + (q.1 : ℤ) - 1) := rfl

/-- **Fixed-index cell-cutoff discontinuity**: for any `x₀`, `0 < Δx`, and fixed cell index
`i : ℤ`, there exists a control vector `Q : ℤ → ℝ` such that `literalBSplineCellCutoff x₀ Δx i Q`
is not even continuous on `ℝ` (jumping from `1` to `0` at `x = x₀ + (i + 1) * Δx`), proving that
active floor cell selection `i = ⌊(x - x₀) / Δx⌋` (`u ∈ [0, 1)`) is essential for continuity and
`C²` regularity. -/
theorem not_continuous_literalBSplineCellCutoff (x₀ : ℝ) {Δx : ℝ} (hΔx : 0 < Δx) (i : ℤ) :
    ∃ Q : ℤ → ℝ, ¬ Continuous (literalBSplineCellCutoff x₀ Δx i Q) := by
  let Q : ℤ → ℝ := fun m ↦ if m = i + 2 then 6 else 0
  refine ⟨Q, fun hcont ↦ ?_⟩
  let xStar : ℝ := x₀ + ((i : ℝ) + 1) * Δx
  have hval_eq : ∀ x : ℝ,
      literalBSplineCellCutoff x₀ Δx i Q x = (literalBSplineCellCoord x₀ Δx i x) ^ 3 := fun x ↦ by
    rw [literalBSplineCellCutoff_apply, Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4).1 : ℤ) = 3 by decide, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Q]
    have h0 : ¬ (i + 0 - 1 = i + 2) := by omega
    have h1 : ¬ (i + 1 - 1 = i + 2) := by omega
    have h2 : ¬ (i + 2 - 1 = i + 2) := by omega
    have h3 : i + 3 - 1 = i + 2 := by omega
    simp only [h0, h1, h2, h3, ↓reduceIte, mul_zero, zero_add, cubicBSplinePoly_three]
    ring
  have hat_star : literalBSplineCellCutoff x₀ Δx i Q xStar = 0 := by
    rw [hval_eq, literalBSplineCellCoord_apply, ite_eq_right (fun h ↦ lt_irrefl xStar h.2)]
    norm_num
  let xSeq : ℕ → ℝ := fun n ↦ xStar - Δx * (1 / ((n : ℝ) + 1))
  have hxSeq_tendsto : Filter.Tendsto xSeq Filter.atTop (nhds xStar) := by
    have h0 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul Δx
    rw [mul_zero] at h0
    simpa only [sub_zero] using (tendsto_const_nhds (x := xStar)).sub h0
  have hlim0 : Filter.Tendsto (literalBSplineCellCutoff x₀ Δx i Q ∘ xSeq)
      Filter.atTop (nhds 0) := by
    have ht := hcont.continuousAt.tendsto.comp hxSeq_tendsto
    rwa [hat_star] at ht
  have hlim1 : Filter.Tendsto (literalBSplineCellCutoff x₀ Δx i Q ∘ xSeq)
      Filter.atTop (nhds 1) := by
    have hbase : Filter.Tendsto (fun n : ℕ ↦ ((1 : ℝ) - 1 / ((n : ℝ) + 1)) ^ 3)
        Filter.atTop (nhds ((1 - 0) ^ 3)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat).pow 3
    rw [sub_zero, one_pow] at hbase
    refine hbase.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n _
    dsimp only [Function.comp_def, xSeq]
    rw [hval_eq, literalBSplineCellCoord_apply]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hfrac_pos : 0 < 1 / ((n : ℝ) + 1) := div_pos one_pos hn
    have hfrac_le : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn).mpr (by linarith)
    have hcond : x₀ + ((i : ℝ) - 1) * Δx < xStar - Δx * (1 / ((n : ℝ) + 1)) ∧
        xStar - Δx * (1 / ((n : ℝ) + 1)) < xStar :=
      ⟨by dsimp only [xStar]; nlinarith, by nlinarith⟩
    rw [ite_eq_left hcond]
    dsimp only [xStar]
    field_simp [hΔx.ne', hn.ne']
    ring
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim0 hlim1
  norm_num at h01

/-- Immediate $C^2$ corollary of `not_continuous_literalBSplineCellCutoff`: for `0 < Δx`, the
literal fixed-index cutoff formula fails `ContDiff ℝ 2`. -/
theorem not_contDiff_two_literalBSplineCellCutoff (x₀ : ℝ) {Δx : ℝ} (hΔx : 0 < Δx) (i : ℤ) :
    ∃ Q : ℤ → ℝ, ¬ ContDiff ℝ 2 (literalBSplineCellCutoff x₀ Δx i Q) := by
  obtain ⟨Q, hQ⟩ := not_continuous_literalBSplineCellCutoff x₀ hΔx i
  exact ⟨Q, fun h2 ↦ hQ h2.continuous⟩

end CubicBSplines

end Papers.arxiv_2105_14098
