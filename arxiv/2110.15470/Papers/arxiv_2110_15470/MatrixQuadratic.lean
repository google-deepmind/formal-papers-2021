module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Zhang, Jiani Wang, Hui Zhang, "New
   insights in smoothness and strong convexity with improved convergence of gradient descent",
   arXiv:2110.15470, https://arxiv.org/abs/2110.15470. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2110_15470.Duality

import Papers.arxiv_2110_15470.StrongConvexity

/-!
# Symmetric Positive-Definite Matrix Quadratic Forms and Conjugate Smoothness

This module formalizes the worked quadratic matrix example in Section 3.2 of Lu Zhang, Jiani Wang,
and Hui Zhang, *New insights in smoothness and strong convexity with improved convergence of
gradient descent* (`arXiv:2110.15470`, 2021-10-28, line 329), directly on
`EuclideanSpace ℝ (Fin d)`.

For a non-singular symmetric positive semidefinite `d × d` real matrix `Q` (`d > 0`), `Q` is
positive definite with strictly positive smallest eigenvalue `minEigenvalue hQ`, the quadratic
form `f(x) = (1 / 2) * ⟪x, Q x⟫_ℝ` is `(minEigenvalue hQ)`-strongly convex, its Fenchel conjugate
is `f*(u) = (1 / 2) * ⟪u, Q⁻¹ u⟫_ℝ`, and `conjReal f` is `(minEigenvalue hQ)⁻¹`-smooth.

## Main declarations

- `Papers.arxiv_2110_15470.matrixQuadForm`,
  `Papers.arxiv_2110_15470.matrixQuadForm_def`,
  `Papers.arxiv_2110_15470.matrixQuadForm_apply`,
  `Papers.arxiv_2110_15470.matrixQuadForm_eq_dotProduct`.
- `Papers.arxiv_2110_15470.minEigenvalue`,
  `Papers.arxiv_2110_15470.minEigenvalue_def`,
  `Papers.arxiv_2110_15470.minEigenvalue_apply`,
  `Papers.arxiv_2110_15470.posDef_of_posSemidef_of_isUnit`,
  `Papers.arxiv_2110_15470.minEigenvalue_pos`.
- `Papers.arxiv_2110_15470.differentiable_matrixQuadForm`,
  `Papers.arxiv_2110_15470.gradient_matrixQuadForm`,
  `Papers.arxiv_2110_15470.isStronglyConvex_matrixQuadForm`,
  `Papers.arxiv_2110_15470.conj_matrixQuadForm`,
  `Papers.arxiv_2110_15470.conjReal_matrixQuadForm`,
  `Papers.arxiv_2110_15470.isSmooth_conjReal_matrixQuadForm`.

## Source correspondence

Read against `main.tex` (`arXiv:2110.15470`, Section 3.2,
line 329).

## Formalization Notes

None.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2110_15470

section MatrixQuadraticExample

/-- The quadratic form `(1 / 2) * ⟪x, Matrix.toEuclideanLin Q x⟫_ℝ` (`(1 / 2) * xᵀ Q x`) associated
with a `d × d` real matrix `Q` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def matrixQuadForm {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2) * ⟪x, Matrix.toEuclideanLin Q x⟫_ℝ

/-- Definitional unfolding of `matrixQuadForm`. -/
theorem matrixQuadForm_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    matrixQuadForm Q x = (1 / 2) * ⟪x, Matrix.toEuclideanLin Q x⟫_ℝ :=
  rfl

@[simp, grind =]
theorem matrixQuadForm_apply {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    matrixQuadForm Q x = (1 / 2) * ⟪x, Matrix.toEuclideanLin Q x⟫_ℝ :=
  rfl

/-- Representation of `matrixQuadForm Q x` via `dotProduct` and `Matrix.mulVec`:
`matrixQuadForm Q x = (1 / 2) * dotProduct x.ofLp (Q *ᵥ x.ofLp)`. -/
theorem matrixQuadForm_eq_dotProduct {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    matrixQuadForm Q x = (1 / 2) * dotProduct x.ofLp (Q *ᵥ x.ofLp) := by
  rw [matrixQuadForm_def, PiLp.inner_apply, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (Q *ᵥ x.ofLp) i * x.ofLp i = x.ofLp i * (Q *ᵥ x.ofLp) i
  ring

/-- The smallest eigenvalue `λ_min(Q)` of a positive semidefinite `d × d` real matrix `Q`
(`d > 0`). -/
@[expose] noncomputable def minEigenvalue {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosSemidef) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hQ.isHermitian.eigenvalues

/-- Definitional unfolding of `minEigenvalue`. -/
theorem minEigenvalue_def {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosSemidef) :
    minEigenvalue hQ = Finset.univ.inf' Finset.univ_nonempty hQ.isHermitian.eigenvalues :=
  rfl

@[simp, grind =]
theorem minEigenvalue_apply {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosSemidef) :
    minEigenvalue hQ = Finset.univ.inf' Finset.univ_nonempty hQ.isHermitian.eigenvalues :=
  rfl

/-- Every non-singular positive semidefinite real `d × d` matrix is positive definite. -/
theorem posDef_of_posSemidef_of_isUnit {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosSemidef) (hunit : IsUnit Q) : Q.PosDef :=
  hQ.posDef_iff_isUnit.mpr hunit

/-- For a non-singular positive semidefinite real `d × d` matrix (`d > 0`), its smallest eigenvalue
`minEigenvalue hQ` is strictly positive. -/
theorem minEigenvalue_pos {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosSemidef) (hunit : IsUnit Q) :
    0 < minEigenvalue hQ := by
  rw [minEigenvalue_def, Finset.lt_inf'_iff]
  intro i _
  exact (posDef_of_posSemidef_of_isUnit hQ hunit).eigenvalues_pos i

private lemma hasGradientAt_matrixQuadForm {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : Q.IsSymm) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (matrixQuadForm Q) (Matrix.toEuclideanLin Q x) x := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanLin Q).toContinuousLinearMap
  have hL_symm : ∀ u v : EuclideanSpace ℝ (Fin d), ⟪u, L v⟫_ℝ = ⟪L u, v⟫_ℝ := by
    intro u v
    have hIsSymm : (Matrix.toEuclideanLin Q).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hSymm)
    exact (hIsSymm u v).symm
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hquad : ∀ h : EuclideanSpace ℝ (Fin d),
      matrixQuadForm Q (x + h) - matrixQuadForm Q x - ⟪Matrix.toEuclideanLin Q x, h⟫_ℝ =
        (1 / 2) * ⟪h, L h⟫_ℝ := by
    intro h
    simp only [matrixQuadForm_apply]
    change (1 / 2) * ⟪x + h, L (x + h)⟫_ℝ - (1 / 2) * ⟪x, L x⟫_ℝ - ⟪L x, h⟫_ℝ =
      (1 / 2) * ⟪h, L h⟫_ℝ
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hL_symm x h,
      real_inner_comm h (L x)]
    ring
  simp_rw [hquad]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let M : ℝ := ‖L‖ + 1
  have hM_pos : 0 < M := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) (div_pos hc hM_pos)]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hcs : |⟪h, L h⟫_ℝ| ≤ ‖L‖ * ‖h‖ ^ 2 := by
    calc |⟪h, L h⟫_ℝ| ≤ ‖h‖ * ‖L h‖ := abs_real_inner_le_norm h (L h)
      _ ≤ ‖h‖ * (‖L‖ * ‖h‖) := mul_le_mul_of_nonneg_left (L.le_opNorm h) (norm_nonneg h)
      _ = ‖L‖ * ‖h‖ ^ 2 := by ring
  have hlt : M * ‖h‖ ≤ c := by
    have hmul := (lt_div_iff₀ hM_pos).mp hh
    linarith
  calc (1 / 2) * |⟪h, L h⟫_ℝ|
      ≤ (1 / 2) * (‖L‖ * ‖h‖ ^ 2) := by gcongr
    _ ≤ (M * ‖h‖) * ‖h‖ := by
        dsimp only [M]
        nlinarith [norm_nonneg L, sq_nonneg ‖h‖]
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hlt (norm_nonneg h)

/-- For any symmetric `d × d` real matrix `Q`, `matrixQuadForm Q` is Fréchet differentiable
everywhere on `ℝ^d`. -/
theorem differentiable_matrixQuadForm {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : Q.IsSymm) :
    Differentiable ℝ (matrixQuadForm Q) :=
  fun x ↦ (hasGradientAt_matrixQuadForm hSymm x).differentiableAt

/-- For any symmetric `d × d` real matrix `Q`, the gradient of `matrixQuadForm Q` at `x` equals
`Matrix.toEuclideanLin Q x`. -/
theorem gradient_matrixQuadForm {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : Q.IsSymm) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (matrixQuadForm Q) x = Matrix.toEuclideanLin Q x :=
  (hasGradientAt_matrixQuadForm hSymm x).gradient

private lemma rayleigh_lower_bound_minEigenvalue {d : ℕ} [NeZero d]
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef) (x : EuclideanSpace ℝ (Fin d)) :
    minEigenvalue hQ * ‖x‖ ^ 2 ≤ ⟪Matrix.toEuclideanLin Q x, x⟫_ℝ := by
  let hH := hQ.isHermitian
  let hS : (Matrix.toEuclideanLin Q).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  let b := hS.eigenvectorBasis finrank_euclideanSpace
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d := Fintype.equivOfCardEq (Fintype.card_fin _)
  have heig : ∀ j : Fin (Fintype.card (Fin d)),
      minEigenvalue hQ ≤ hS.eigenvalues finrank_euclideanSpace j := by
    intro j
    rw [minEigenvalue_def]
    have hj : hS.eigenvalues finrank_euclideanSpace j = hH.eigenvalues (e j) := by
      change _ = hH.eigenvalues₀ (e.symm (e j))
      rw [Equiv.symm_apply_apply]
      rfl
    rw [hj]
    exact Finset.inf'_le hH.eigenvalues (Finset.mem_univ _)
  have hinner_eq : ⟪Matrix.toEuclideanLin Q x, x⟫_ℝ =
      ∑ j, hS.eigenvalues finrank_euclideanSpace j * (b.repr x j) ^ 2 := by
    rw [← b.repr.inner_map_map (Matrix.toEuclideanLin Q x) x, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrepr : b.repr (Matrix.toEuclideanLin Q x) j =
        hS.eigenvalues finrank_euclideanSpace j * b.repr x j :=
      hS.eigenvectorBasis_apply_self_apply finrank_euclideanSpace x j
    change inner ℝ (b.repr (Matrix.toEuclideanLin Q x) j) (b.repr x j) = _
    rw [hrepr]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hnorm_eq : ‖x‖ ^ 2 = ∑ j, (b.repr x j) ^ 2 := by
    rw [← b.repr.norm_map x, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hinner_eq, hnorm_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (heig j) (sq_nonneg _)

/-- For a non-singular positive semidefinite `d × d` real matrix `Q` (`d > 0`), `matrixQuadForm Q`
is `(minEigenvalue hQ)`-strongly convex on `ℝ^d`. -/
theorem isStronglyConvex_matrixQuadForm {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosSemidef) (hunit : IsUnit Q) :
    IsStronglyConvex (minEigenvalue hQ) (matrixQuadForm Q) := by
  have hPD : Q.PosDef := posDef_of_posSemidef_of_isUnit hQ hunit
  have hSymm : Q.IsSymm := hPD.isHermitian.isSymm
  rw [isStronglyConvex_iff_grad_mono_lower (differentiable_matrixQuadForm hSymm)]
  intro x y
  rw [gradient_matrixQuadForm hSymm x, gradient_matrixQuadForm hSymm y, ← map_sub]
  exact rayleigh_lower_bound_minEigenvalue hPD.posSemidef (x - y)

/-- For a non-singular positive semidefinite `d × d` real matrix `Q` (`d > 0`), the Fenchel
conjugate of `matrixQuadForm Q` equals `u ↦ (matrixQuadForm Q⁻¹ u : EReal)`. -/
theorem conj_matrixQuadForm {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosSemidef) (hunit : IsUnit Q) :
    conj (matrixQuadForm Q) = fun u ↦ (matrixQuadForm Q⁻¹ u : EReal) := by
  have hSymm : Q.IsSymm := hQ.isHermitian.isSymm
  have hsc : IsStronglyConvex (minEigenvalue hQ) (matrixQuadForm Q) :=
    isStronglyConvex_matrixQuadForm hQ hunit
  have hpos : 0 < minEigenvalue hQ := minEigenvalue_pos hQ hunit
  have hconv : ConvexOn ℝ Set.univ (matrixQuadForm Q) :=
    hsc.convexOn (differentiable_matrixQuadForm hSymm) hpos.le
  funext u
  let x_u : EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanLin Q⁻¹ u
  have hQx : Matrix.toEuclideanLin Q x_u = u := by
    dsimp only [x_u]
    apply WithLp.ofLp_injective 2
    change Q *ᵥ (Q⁻¹ *ᵥ u.ofLp) = u.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q (Q.isUnit_iff_isUnit_det.mp hunit),
      Matrix.one_mulVec]
  have hgrad_eq : gradient (matrixQuadForm Q) x_u = u := by
    rw [gradient_matrixQuadForm hSymm x_u, hQx]
  have hc := conj_gradient_eq hconv (differentiable_matrixQuadForm hSymm) x_u
  rw [hgrad_eq] at hc
  rw [hc, EReal.coe_eq_coe_iff]
  simp only [matrixQuadForm_apply, hQx]
  have hsymm_in : ⟪x_u, u⟫_ℝ = ⟪u, x_u⟫_ℝ := real_inner_comm u x_u
  dsimp only [x_u] at hsymm_in ⊢
  linarith

/-- For a non-singular positive semidefinite `d × d` real matrix `Q` (`d > 0`), the real-valued
conjugate `conjReal (matrixQuadForm Q) u` equals `matrixQuadForm Q⁻¹ u`. -/
theorem conjReal_matrixQuadForm {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosSemidef) (hunit : IsUnit Q) (u : EuclideanSpace ℝ (Fin d)) :
    conjReal (matrixQuadForm Q) u = matrixQuadForm Q⁻¹ u := by
  rw [conjReal_def, conj_matrixQuadForm hQ hunit, EReal.toReal_coe]

/-- For a non-singular positive semidefinite `d × d` real matrix `Q` (`d > 0`), the conjugate
`conjReal (matrixQuadForm Q)` is `(minEigenvalue hQ)⁻¹`-smooth on `ℝ^d`. -/
theorem isSmooth_conjReal_matrixQuadForm {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosSemidef) (hunit : IsUnit Q) :
    IsSmooth (minEigenvalue hQ)⁻¹ (conjReal (matrixQuadForm Q)) := by
  have h := (isStronglyConvex_matrixQuadForm hQ hunit).isSmooth_conjReal
    (differentiable_matrixQuadForm hQ.isHermitian.isSymm) (minEigenvalue_pos hQ hunit)
  rwa [one_div] at h

end MatrixQuadraticExample

end Papers.arxiv_2110_15470
