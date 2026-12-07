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

public import Papers.arxiv_2106_08714.Prerequisites
public import Papers.arxiv_2106_08714.ImplicitCalculus
public import Papers.arxiv_2106_08714.StatePerturbation
public import Papers.arxiv_2106_08714.ConvexObjectiveCalculus

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Relative Error and Solver Perturbation Bounds for Nonlinear and Convex Systems

Formalization of Sections 3.2 and 3.3 of Uwe Naumann, *Numerical Stability of Tangents and
Adjoints of Implicit Functions* (`arXiv:2106.08714`, v1), covering first-order state-perturbation
linear deltas, operator-norm and condition-number relative error bounds
(both in `Matrix.l2CondNumber` and for arbitrary submultiplicative norms via
`Seminorm`/`AlgebraNorm`, Eqs. `(3.10)`, `(3.11)`), `C²` nonlinear solver remainder bounds,
convex unconstrained optimization specializations (Eqs. `(3.12)`, `(3.13)`), and a concrete `Fin 2`
non-vacuity witness.

## Main declarations

- `symTangentStateLinearDelta`, `symAdjointAuxStateLinearDelta`, `symAdjointStateLinearDelta`,
  `symTangentStateLinearDelta_eq_fderiv`, `symAdjointAuxStateLinearDelta_eq_fderiv`,
  `symAdjointStateLinearDelta_eq_fderiv`.
- `symTangentStateLinearDelta_relErrorWith_le`, `symAdjointAuxStateLinearDelta_relErrorWith_le`,
  `symAdjointStateLinearDelta_relErrorWith_le`,
  `symTangentStateLinearDelta_relErrorWith_le_cond`,
  `symAdjointAuxStateLinearDelta_relErrorWith_le_cond`,
  `symAdjointStateLinearDelta_relErrorWith_le_cond`.
- `symTangentStateLinearDelta_relErrorNorm_le`, `symAdjointAuxStateLinearDelta_relErrorNorm_le`,
  `symAdjointStateLinearDelta_relErrorNorm_le`,
  `symTangentStateLinearDelta_relErrorNorm_le_cond`,
  `symAdjointAuxStateLinearDelta_relErrorNorm_le_cond`,
  `symAdjointStateLinearDelta_relErrorNorm_le_cond`.
- `symTangent_finite_perturbation_bound`, `symAdjoint_finite_perturbation_bound`,
  `symTangent_solver_finite_perturbation_bound`, `symAdjoint_solver_finite_perturbation_bound`.
- `jacX_gradX_eq_hessXX`, `jacP_gradX_eq_hessXP`, `deltaTanJacX_gradX_eq_deltaTanHessXX`,
  `deltaTanJacP_gradX_eq_deltaTanHessXP`, `deltaAdjJacX_gradX_eq_deltaAdjHessXX`,
  `deltaAdjJacP_gradX_eq_deltaAdjHessXP`,
  `objSymTangentStateLinearDelta_relErrorWith_le`,
  `objSymTangentStateLinearDelta_relErrorWith_le_cond`,
  `objSymAdjointStateLinearDelta_relErrorWith_le`,
  `objSymAdjointStateLinearDelta_relErrorWith_le_cond`,
  `objSymTangentStateLinearDelta_relErrorNorm_le`,
  `objSymTangentStateLinearDelta_relErrorNorm_le_cond`,
  `objSymAdjointStateLinearDelta_relErrorNorm_le`,
  `objSymAdjointStateLinearDelta_relErrorNorm_le_cond`,
  `convexObj_stability_witness_fin_two`.

## Source correspondence

- `paper.tex` (`arXiv:2106.08714`, v1), Section 3.2
  (Eqs. `(3.10)`, `(3.11)`, lines 376–453) and Section 3.3
  (Eqs. `(3.12)`, `(3.13)`, lines 454–493).

## Implementation notes

- Section 3.2, lines 401–405 and 439–446 (`arXiv:2106.08714`, v1): Eqs. `(3.10)` and
  `(3.11)` (and likewise `(3.12)` and `(3.13)` in Section 3.3) are written with `\approx` because in
  general nonlinear systems `‖x‖` and `‖ẋ‖`, `‖z‖`, `‖p̄‖` differ by scale ratios; we prove both
  unconditional operator-norm bounds (`*_relErrorNorm_le`, `*_relErrorWith_le`) and
  condition-number product bounds (`*_relErrorNorm_le_cond`, `*_relErrorWith_le_cond`) under
  explicit scale-normalization hypotheses (and `m = n` for adjoints), and verify necessity via
  `erratum_nonlinear_cond_counterexample`.
-/

public section

open Filter Set
open scoped Topology ContDiff RealInnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2106_08714

/-! ### Private Matrix-Norm and Euclidean Helpers -/

private lemma toEuclideanLin_apply_ofLp {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    (A.toEuclideanLin v).ofLp i = ∑ j : Fin m, A i j * v.ofLp j := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_mul_apply {n m k : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  simp only [toEuclideanLin_apply_ofLp, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

private lemma toEuclideanLin_sub_apply {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    (A - B).toEuclideanLin v = A.toEuclideanLin v - B.toEuclideanLin v := by
  ext i
  simp [toEuclideanLin_apply_ofLp]

private lemma l2_opNorm_transpose_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  have hadj : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A).adjoint =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Aᵀ := by
    rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def,
    ← show Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Aᵀ =
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) Aᵀ from rfl,
    ← show Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A =
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A from rfl,
    ← hadj, LinearIsometryEquiv.norm_map]

/-! ### Section 3.2: First-Order State-Perturbation Linear Deltas -/

/-- First-order linear state-perturbation estimate
`Δẋ = -R_x⁻¹ (ΔṘ_x(ẋ) + ΔṘ_p(ṗ)) Δx` for the symbolic tangent `ẋ = symTangent R x p ṗ`. -/
noncomputable def symTangentStateLinearDelta {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (pdot : EuclideanSpace ℝ (Fin m)) (dx : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  -((jacX R x p)⁻¹ *
      (deltaTanJacX R x p (symTangent R x p pdot) + deltaTanJacP R x p pdot)).toEuclideanLin dx

/-- Definitional unfolding of `symTangentStateLinearDelta`. -/
theorem symTangentStateLinearDelta_def {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (pdot : EuclideanSpace ℝ (Fin m)) (dx : EuclideanSpace ℝ (Fin n)) :
    symTangentStateLinearDelta R x p pdot dx =
      -((jacX R x p)⁻¹ *
          (deltaTanJacX R x p (symTangent R x p pdot) +
            deltaTanJacP R x p pdot)).toEuclideanLin dx := by
  unfold symTangentStateLinearDelta; rfl

/-- Evaluation of `symTangentStateLinearDelta`. -/
@[simp, grind =]
theorem symTangentStateLinearDelta_apply {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (pdot : EuclideanSpace ℝ (Fin m)) (dx : EuclideanSpace ℝ (Fin n)) :
    symTangentStateLinearDelta R x p pdot dx =
      -((jacX R x p)⁻¹ *
          (deltaTanJacX R x p (symTangent R x p pdot) +
            deltaTanJacP R x p pdot)).toEuclideanLin dx := by
  unfold symTangentStateLinearDelta; rfl

/-- First-order linear state-perturbation estimate
`Δz = -(R_xᵀ)⁻¹ ΔR̄_x(z) Δx` for the auxiliary adjoint state `z = symAdjointAux R x p x̄`. -/
noncomputable def symAdjointAuxStateLinearDelta {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xbar : EuclideanSpace ℝ (Fin n)) (dx : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  -(((jacX R x p)ᵀ)⁻¹ * deltaAdjJacX R x p (symAdjointAux R x p xbar)).toEuclideanLin dx

/-- Definitional unfolding of `symAdjointAuxStateLinearDelta`. -/
theorem symAdjointAuxStateLinearDelta_def {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xbar : EuclideanSpace ℝ (Fin n)) (dx : EuclideanSpace ℝ (Fin n)) :
    symAdjointAuxStateLinearDelta R x p xbar dx =
      -(((jacX R x p)ᵀ)⁻¹ * deltaAdjJacX R x p (symAdjointAux R x p xbar)).toEuclideanLin dx := by
  unfold symAdjointAuxStateLinearDelta; rfl

/-- Evaluation of `symAdjointAuxStateLinearDelta`. -/
@[simp, grind =]
theorem symAdjointAuxStateLinearDelta_apply {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xbar : EuclideanSpace ℝ (Fin n)) (dx : EuclideanSpace ℝ (Fin n)) :
    symAdjointAuxStateLinearDelta R x p xbar dx =
      -(((jacX R x p)ᵀ)⁻¹ * deltaAdjJacX R x p (symAdjointAux R x p xbar)).toEuclideanLin dx := by
  unfold symAdjointAuxStateLinearDelta; rfl

/-- First-order linear state-perturbation estimate
`Δp̄ = (ΔR̄_p(z) - R_pᵀ (R_xᵀ)⁻¹ ΔR̄_x(z)) Δx` for `p̄ = symAdjoint R x p x̄`. -/
noncomputable def symAdjointStateLinearDelta {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xbar : EuclideanSpace ℝ (Fin n)) (dx : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  (deltaAdjJacP R x p (symAdjointAux R x p xbar) -
    (jacP R x p)ᵀ * ((jacX R x p)ᵀ)⁻¹ *
      deltaAdjJacX R x p (symAdjointAux R x p xbar)).toEuclideanLin dx

/-- Definitional unfolding of `symAdjointStateLinearDelta`. -/
theorem symAdjointStateLinearDelta_def {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xbar : EuclideanSpace ℝ (Fin n)) (dx : EuclideanSpace ℝ (Fin n)) :
    symAdjointStateLinearDelta R x p xbar dx =
      (deltaAdjJacP R x p (symAdjointAux R x p xbar) -
        (jacP R x p)ᵀ * ((jacX R x p)ᵀ)⁻¹ *
          deltaAdjJacX R x p (symAdjointAux R x p xbar)).toEuclideanLin dx := by
  unfold symAdjointStateLinearDelta; rfl

/-- Evaluation of `symAdjointStateLinearDelta`. -/
@[simp, grind =]
theorem symAdjointStateLinearDelta_apply {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xbar : EuclideanSpace ℝ (Fin n)) (dx : EuclideanSpace ℝ (Fin n)) :
    symAdjointStateLinearDelta R x p xbar dx =
      (deltaAdjJacP R x p (symAdjointAux R x p xbar) -
        (jacP R x p)ᵀ * ((jacX R x p)ᵀ)⁻¹ *
          deltaAdjJacX R x p (symAdjointAux R x p xbar)).toEuclideanLin dx := by
  unfold symAdjointStateLinearDelta; rfl

/-- `symTangentStateLinearDelta` agrees identically with the state Fréchet derivative of
`symTangent` at any `C²` point with nonsingular `jacX R x p`. -/
theorem symTangentStateLinearDelta_eq_fderiv {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hR : ContDiffAt ℝ 2 R (x, p)) (hdet : (jacX R x p).det ≠ 0)
    (pdot : EuclideanSpace ℝ (Fin m)) (dx : EuclideanSpace ℝ (Fin n)) :
    symTangentStateLinearDelta R x p pdot dx =
      fderiv ℝ (fun x' ↦ symTangent R x' p pdot) x dx := by
  rw [(hasFDerivAt_symTangent_state hR hdet pdot).fderiv]
  simp [Matrix.toEuclideanCLM_apply]

/-- `symAdjointAuxStateLinearDelta` agrees identically with the state Fréchet derivative of
`symAdjointAux` at any `C²` point with nonsingular `jacX R x p`. -/
theorem symAdjointAuxStateLinearDelta_eq_fderiv {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hR : ContDiffAt ℝ 2 R (x, p)) (hdet : (jacX R x p).det ≠ 0)
    (xbar : EuclideanSpace ℝ (Fin n)) (dx : EuclideanSpace ℝ (Fin n)) :
    symAdjointAuxStateLinearDelta R x p xbar dx =
      fderiv ℝ (fun x' ↦ symAdjointAux R x' p xbar) x dx := by
  rw [(hasFDerivAt_symAdjointAux_state hR hdet xbar).fderiv]
  simp [Matrix.toEuclideanCLM_apply]

/-- `symAdjointStateLinearDelta` agrees identically with the state Fréchet derivative of
`symAdjoint` at any `C²` point with nonsingular `jacX R x p`. -/
theorem symAdjointStateLinearDelta_eq_fderiv {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hR : ContDiffAt ℝ 2 R (x, p)) (hdet : (jacX R x p).det ≠ 0)
    (xbar : EuclideanSpace ℝ (Fin n)) (dx : EuclideanSpace ℝ (Fin n)) :
    symAdjointStateLinearDelta R x p xbar dx =
      fderiv ℝ (fun x' ↦ symAdjoint R x' p xbar) x dx := by
  rw [(hasFDerivAt_symAdjoint_state hR hdet xbar).fderiv]
  simp

/-! ### Section 3.2: Nonlinear Tangent & Adjoint Bounds (Eqs. `(3.10)`, `(3.11)`) -/

private noncomputable def l2OpAlgebraNorm (n : ℕ) :
    AlgebraNorm ℝ (Matrix (Fin n) (Fin n) ℝ) where
  toFun := norm
  map_zero' := norm_zero
  add_le' := norm_add_le
  neg' := norm_neg
  mul_le' := norm_mul_le
  eq_zero_of_map_eq_zero' _ := norm_eq_zero.mp
  smul' r M := norm_smul r M

/-- Arbitrary submultiplicative-norm unconditional relative error bound for `symTangent`. -/
theorem symTangentStateLinearDelta_relErrorWith_le {n m : ℕ}
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (μ : AlgebraNorm ℝ (Matrix (Fin n) (Fin n) ℝ))
    (hν : ∀ v, ν v = 0 → v = 0)
    (hcompat : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)),
      ν (M.toEuclideanLin v) ≤ μ M * ν v)
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (pdot : EuclideanSpace ℝ (Fin m)) (dx : EuclideanSpace ℝ (Fin n))
    (_hdet : (jacX R x p).det ≠ 0)
    (hxdot : symTangent R x p pdot ≠ 0) (hx : x ≠ 0) :
    relErrorWith ν (symTangent R x p pdot) (symTangentStateLinearDelta R x p pdot dx) ≤
      ((μ (jacX R x p)⁻¹ *
          μ (deltaTanJacX R x p (symTangent R x p pdot) + deltaTanJacP R x p pdot) *
          ν x) / ν (symTangent R x p pdot)) * relErrorWith ν x dx := by
  set xdot := symTangent R x p pdot
  set M := deltaTanJacX R x p xdot + deltaTanJacP R x p pdot
  have hx_pos : 0 < ν x := lt_of_le_of_ne (apply_nonneg ν x) (fun h ↦ hx (hν x h.symm))
  have hxdot_pos : 0 < ν xdot :=
    lt_of_le_of_ne (apply_nonneg ν xdot) (fun h ↦ hxdot (hν xdot h.symm))
  have hnum : ν (symTangentStateLinearDelta R x p pdot dx) ≤
      μ (jacX R x p)⁻¹ * μ M * ν dx := by
    rw [symTangentStateLinearDelta_def, map_neg_eq_map, toEuclideanLin_mul_apply]
    calc
      ν ((jacX R x p)⁻¹.toEuclideanLin (M.toEuclideanLin dx)) ≤
          μ (jacX R x p)⁻¹ * ν (M.toEuclideanLin dx) := hcompat _ _
      _ ≤ μ (jacX R x p)⁻¹ * (μ M * ν dx) :=
          mul_le_mul_of_nonneg_left (hcompat M dx) (apply_nonneg μ _)
      _ = μ (jacX R x p)⁻¹ * μ M * ν dx := by ring
  rw [relErrorWith_def, relErrorWith_def]
  have hdiv : ν (symTangentStateLinearDelta R x p pdot dx) / ν xdot ≤
      (μ (jacX R x p)⁻¹ * μ M * ν dx) / ν xdot :=
    div_le_div_of_nonneg_right hnum hxdot_pos.le
  refine hdiv.trans_eq ?_
  have hx_ne : ν x ≠ 0 := hx_pos.ne'
  field_simp

/-- Arbitrary submultiplicative-norm condition-number product bound (Eq. `(3.10)`) for
`symTangent`:
`relErrorWith ν ẋ Δẋ ≤ condWith μ R_x * condWith μ (ΔṘ_x + ΔṘ_p) * relErrorWith ν x Δx`. -/
theorem symTangentStateLinearDelta_relErrorWith_le_cond {n m : ℕ}
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (μ : AlgebraNorm ℝ (Matrix (Fin n) (Fin n) ℝ))
    (hν : ∀ v, ν v = 0 → v = 0)
    (hcompat : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)),
      ν (M.toEuclideanLin v) ≤ μ M * ν v)
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (pdot : EuclideanSpace ℝ (Fin m)) (dx : EuclideanSpace ℝ (Fin n))
    (hdet : (jacX R x p).det ≠ 0)
    (_hM : IsUnit (deltaTanJacX R x p (symTangent R x p pdot) + deltaTanJacP R x p pdot))
    (hxdot : symTangent R x p pdot ≠ 0) (hx : x ≠ 0)
    (hscale : ν x ≤
      μ (deltaTanJacX R x p (symTangent R x p pdot) + deltaTanJacP R x p pdot)⁻¹ *
        ν (symTangent R x p pdot) * μ (jacX R x p)) :
    relErrorWith ν (symTangent R x p pdot) (symTangentStateLinearDelta R x p pdot dx) ≤
      condWith μ (jacX R x p) *
        condWith μ (deltaTanJacX R x p (symTangent R x p pdot) + deltaTanJacP R x p pdot) *
        relErrorWith ν x dx := by
  set xdot := symTangent R x p pdot
  set M := deltaTanJacX R x p xdot + deltaTanJacP R x p pdot
  have hxdot_pos : 0 < ν xdot :=
    lt_of_le_of_ne (apply_nonneg ν xdot) (fun h ↦ hxdot (hν xdot h.symm))
  have hcoeff : (μ (jacX R x p)⁻¹ * μ M * ν x) / ν xdot ≤
      condWith μ (jacX R x p) * condWith μ M := by
    rw [div_le_iff₀ hxdot_pos, condWith_def, condWith_def]
    have h1 := mul_le_mul_of_nonneg_left hscale
      (mul_nonneg (apply_nonneg μ (jacX R x p)⁻¹) (apply_nonneg μ M))
    linarith [h1]
  have hbase := symTangentStateLinearDelta_relErrorWith_le
    ν μ hν hcompat R x p pdot dx hdet hxdot hx
  exact hbase.trans (mul_le_mul_of_nonneg_right hcoeff (relErrorWith_nonneg ν x dx))

/-- Arbitrary submultiplicative-norm unconditional relative error bound for `symAdjointAux`. -/
theorem symAdjointAuxStateLinearDelta_relErrorWith_le {n m : ℕ}
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (μ : AlgebraNorm ℝ (Matrix (Fin n) (Fin n) ℝ))
    (hν : ∀ v, ν v = 0 → v = 0)
    (hcompat : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)),
      ν (M.toEuclideanLin v) ≤ μ M * ν v)
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xbar : EuclideanSpace ℝ (Fin n)) (dx : EuclideanSpace ℝ (Fin n))
    (_hdet : (jacX R x p).det ≠ 0)
    (hz : symAdjointAux R x p xbar ≠ 0) (hx : x ≠ 0) :
    relErrorWith ν (symAdjointAux R x p xbar) (symAdjointAuxStateLinearDelta R x p xbar dx) ≤
      ((μ ((jacX R x p)ᵀ)⁻¹ * μ (deltaAdjJacX R x p (symAdjointAux R x p xbar)) * ν x) /
          ν (symAdjointAux R x p xbar)) *
        relErrorWith ν x dx := by
  set z := symAdjointAux R x p xbar
  set Mx := deltaAdjJacX R x p z
  have hx_pos : 0 < ν x := lt_of_le_of_ne (apply_nonneg ν x) (fun h ↦ hx (hν x h.symm))
  have hz_pos : 0 < ν z := lt_of_le_of_ne (apply_nonneg ν z) (fun h ↦ hz (hν z h.symm))
  have hnum : ν (symAdjointAuxStateLinearDelta R x p xbar dx) ≤
      μ ((jacX R x p)ᵀ)⁻¹ * μ Mx * ν dx := by
    rw [symAdjointAuxStateLinearDelta_def, map_neg_eq_map, toEuclideanLin_mul_apply]
    calc
      ν (((jacX R x p)ᵀ)⁻¹.toEuclideanLin (Mx.toEuclideanLin dx)) ≤
          μ ((jacX R x p)ᵀ)⁻¹ * ν (Mx.toEuclideanLin dx) := hcompat _ _
      _ ≤ μ ((jacX R x p)ᵀ)⁻¹ * (μ Mx * ν dx) :=
          mul_le_mul_of_nonneg_left (hcompat Mx dx) (apply_nonneg μ _)
      _ = μ ((jacX R x p)ᵀ)⁻¹ * μ Mx * ν dx := by ring
  rw [relErrorWith_def, relErrorWith_def]
  have hdiv : ν (symAdjointAuxStateLinearDelta R x p xbar dx) / ν z ≤
      (μ ((jacX R x p)ᵀ)⁻¹ * μ Mx * ν dx) / ν z :=
    div_le_div_of_nonneg_right hnum hz_pos.le
  refine hdiv.trans_eq ?_
  have hx_ne : ν x ≠ 0 := hx_pos.ne'
  field_simp

/-- Arbitrary transpose-invariant submultiplicative-norm condition-number product bound
(line 423 of `paper.tex`) for `symAdjointAux`. -/
theorem symAdjointAuxStateLinearDelta_relErrorWith_le_cond {n m : ℕ}
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (μ : AlgebraNorm ℝ (Matrix (Fin n) (Fin n) ℝ))
    (hν : ∀ v, ν v = 0 → v = 0)
    (hcompat : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)),
      ν (M.toEuclideanLin v) ≤ μ M * ν v)
    (htrans : ∀ M : Matrix (Fin n) (Fin n) ℝ, μ Mᵀ = μ M)
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xbar : EuclideanSpace ℝ (Fin n)) (dx : EuclideanSpace ℝ (Fin n))
    (hdet : (jacX R x p).det ≠ 0)
    (_hMx : IsUnit (deltaAdjJacX R x p (symAdjointAux R x p xbar)))
    (hz : symAdjointAux R x p xbar ≠ 0) (hx : x ≠ 0)
    (hscale : ν x ≤
      μ (deltaAdjJacX R x p (symAdjointAux R x p xbar))⁻¹ *
        ν (symAdjointAux R x p xbar) * μ (jacX R x p)) :
    relErrorWith ν (symAdjointAux R x p xbar) (symAdjointAuxStateLinearDelta R x p xbar dx) ≤
      condWith μ (jacX R x p) *
        condWith μ (deltaAdjJacX R x p (symAdjointAux R x p xbar)) *
        relErrorWith ν x dx := by
  set z := symAdjointAux R x p xbar
  set Mx := deltaAdjJacX R x p z
  have hz_pos : 0 < ν z := lt_of_le_of_ne (apply_nonneg ν z) (fun h ↦ hz (hν z h.symm))
  have hinvT : μ ((jacX R x p)ᵀ)⁻¹ = μ (jacX R x p)⁻¹ := by
    rw [← Matrix.transpose_nonsing_inv (jacX R x p), htrans]
  have hcoeff : (μ ((jacX R x p)ᵀ)⁻¹ * μ Mx * ν x) / ν z ≤
      condWith μ (jacX R x p) * condWith μ Mx := by
    rw [hinvT, div_le_iff₀ hz_pos, condWith_def, condWith_def]
    have h1 := mul_le_mul_of_nonneg_left hscale
      (mul_nonneg (apply_nonneg μ (jacX R x p)⁻¹) (apply_nonneg μ Mx))
    linarith [h1]
  have hbase := symAdjointAuxStateLinearDelta_relErrorWith_le
    ν μ hν hcompat R x p xbar dx hdet hz hx
  exact hbase.trans (mul_le_mul_of_nonneg_right hcoeff (relErrorWith_nonneg ν x dx))

/-- Arbitrary submultiplicative-norm unconditional relative error bound for `symAdjoint` for
general `(n, m)`. -/
theorem symAdjointStateLinearDelta_relErrorWith_le {n m : ℕ}
    (νn : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (νm : Seminorm ℝ (EuclideanSpace ℝ (Fin m)))
    (μnn : AlgebraNorm ℝ (Matrix (Fin n) (Fin n) ℝ))
    (μmn : Seminorm ℝ (Matrix (Fin m) (Fin n) ℝ))
    (hνn : ∀ v, νn v = 0 → v = 0) (hνm : ∀ v, νm v = 0 → v = 0)
    (hcompat_nn : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)),
      νn (M.toEuclideanLin v) ≤ μnn M * νn v)
    (hcompat_mn : ∀ (B : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)),
      νm (B.toEuclideanLin v) ≤ μmn B * νn v)
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xbar : EuclideanSpace ℝ (Fin n)) (dx : EuclideanSpace ℝ (Fin n))
    (_hdet : (jacX R x p).det ≠ 0)
    (hpbar : symAdjoint R x p xbar ≠ 0) (hx : x ≠ 0) :
    relErrorWith νm (symAdjoint R x p xbar) (symAdjointStateLinearDelta R x p xbar dx) ≤
      (((μmn (deltaAdjJacP R x p (symAdjointAux R x p xbar)) +
           μmn (jacP R x p)ᵀ * μnn ((jacX R x p)ᵀ)⁻¹ *
             μnn (deltaAdjJacX R x p (symAdjointAux R x p xbar))) *
         νn x) / νm (symAdjoint R x p xbar)) * relErrorWith νn x dx := by
  let z := symAdjointAux R x p xbar
  let Mp := deltaAdjJacP R x p z
  let Mx := deltaAdjJacX R x p z
  have hx_pos : 0 < νn x := lt_of_le_of_ne (apply_nonneg νn x) (fun h ↦ hx (hνn x h.symm))
  have hpbar_pos : 0 < νm (symAdjoint R x p xbar) :=
    lt_of_le_of_ne (apply_nonneg νm _) (fun h ↦ hpbar (hνm _ h.symm))
  have hnum : νm (symAdjointStateLinearDelta R x p xbar dx) ≤
      (μmn Mp + μmn (jacP R x p)ᵀ * μnn ((jacX R x p)ᵀ)⁻¹ * μnn Mx) * νn dx := by
    rw [symAdjointStateLinearDelta_def, toEuclideanLin_sub_apply, toEuclideanLin_mul_apply,
      toEuclideanLin_mul_apply]
    set v₁ := Mx.toEuclideanLin dx
    set v₂ := ((jacX R x p)ᵀ)⁻¹.toEuclideanLin v₁
    have h1 : νn v₁ ≤ μnn Mx * νn dx := hcompat_nn Mx dx
    have h2 : νn v₂ ≤ μnn ((jacX R x p)ᵀ)⁻¹ * νn v₁ := hcompat_nn _ v₁
    have h3 : νm ((jacP R x p)ᵀ.toEuclideanLin v₂) ≤ μmn (jacP R x p)ᵀ * νn v₂ := hcompat_mn _ v₂
    have h4 : νm (Mp.toEuclideanLin dx) ≤ μmn Mp * νn dx := hcompat_mn Mp dx
    have h12 : μnn ((jacX R x p)ᵀ)⁻¹ * νn v₁ ≤ μnn ((jacX R x p)ᵀ)⁻¹ * (μnn Mx * νn dx) :=
      mul_le_mul_of_nonneg_left h1 (apply_nonneg μnn _)
    have h123 : μmn (jacP R x p)ᵀ * νn v₂ ≤
        μmn (jacP R x p)ᵀ * (μnn ((jacX R x p)ᵀ)⁻¹ * (μnn Mx * νn dx)) :=
      mul_le_mul_of_nonneg_left (h2.trans h12) (apply_nonneg μmn _)
    calc
      νm (Mp.toEuclideanLin dx - (jacP R x p)ᵀ.toEuclideanLin v₂)
        ≤ νm (Mp.toEuclideanLin dx) + νm ((jacP R x p)ᵀ.toEuclideanLin v₂) :=
          map_sub_le_add νm _ _
      _ ≤ μmn Mp * νn dx + μmn (jacP R x p)ᵀ * (μnn ((jacX R x p)ᵀ)⁻¹ * (μnn Mx * νn dx)) :=
          add_le_add h4 (h3.trans h123)
      _ = (μmn Mp + μmn (jacP R x p)ᵀ * μnn ((jacX R x p)ᵀ)⁻¹ * μnn Mx) * νn dx := by ring
  rw [relErrorWith_def, relErrorWith_def]
  have hdiv : νm (symAdjointStateLinearDelta R x p xbar dx) / νm (symAdjoint R x p xbar) ≤
      ((μmn Mp + μmn (jacP R x p)ᵀ * μnn ((jacX R x p)ᵀ)⁻¹ * μnn Mx) * νn dx) /
        νm (symAdjoint R x p xbar) :=
    div_le_div_of_nonneg_right hnum hpbar_pos.le
  refine hdiv.trans_eq ?_
  have hx_ne : νn x ≠ 0 := hx_pos.ne'
  rw [div_mul_div_comm, mul_right_comm _ (νn x), mul_div_mul_right _ _ hx_ne]

/-- Arbitrary transpose-invariant submultiplicative-norm condition-number product bound
(Eq. `(3.11)`) for symbolic adjoints of square nonlinear systems (`m = n`). -/
theorem symAdjointStateLinearDelta_relErrorWith_le_cond {n : ℕ}
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (μ : AlgebraNorm ℝ (Matrix (Fin n) (Fin n) ℝ))
    (hν : ∀ v, ν v = 0 → v = 0)
    (hcompat : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)),
      ν (M.toEuclideanLin v) ≤ μ M * ν v)
    (htrans : ∀ M : Matrix (Fin n) (Fin n) ℝ, μ Mᵀ = μ M)
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x p xbar dx : EuclideanSpace ℝ (Fin n))
    (hdet : (jacX R x p).det ≠ 0)
    (_hJP : IsUnit (jacP R x p))
    (_hMx : IsUnit (deltaAdjJacX R x p (symAdjointAux R x p xbar)))
    (_hMp : IsUnit (deltaAdjJacP R x p (symAdjointAux R x p xbar)))
    (hpbar : symAdjoint R x p xbar ≠ 0) (hx : x ≠ 0)
    (hscaleP : ν x ≤
      μ (deltaAdjJacP R x p (symAdjointAux R x p xbar))⁻¹ * ν (symAdjoint R x p xbar))
    (hscaleX : ν x ≤
      μ (jacP R x p)⁻¹ * μ (jacX R x p) *
        μ (deltaAdjJacX R x p (symAdjointAux R x p xbar))⁻¹ * ν (symAdjoint R x p xbar)) :
    relErrorWith ν (symAdjoint R x p xbar) (symAdjointStateLinearDelta R x p xbar dx) ≤
      (condWith μ (deltaAdjJacP R x p (symAdjointAux R x p xbar)) +
        condWith μ (jacP R x p) * condWith μ (jacX R x p) *
          condWith μ (deltaAdjJacX R x p (symAdjointAux R x p xbar))) *
        relErrorWith ν x dx := by
  let z := symAdjointAux R x p xbar
  let pbar := symAdjoint R x p xbar
  let Mx := deltaAdjJacX R x p z
  let Mp := deltaAdjJacP R x p z
  have hpbar_pos : 0 < ν pbar :=
    lt_of_le_of_ne (apply_nonneg ν pbar) (fun h ↦ hpbar (hν pbar h.symm))
  have hinvT : μ ((jacX R x p)ᵀ)⁻¹ = μ (jacX R x p)⁻¹ := by
    rw [← Matrix.transpose_nonsing_inv, htrans]
  have hPT : μ (jacP R x p)ᵀ = μ (jacP R x p) := htrans _
  have hcoeff :
      ((μ Mp + μ (jacP R x p)ᵀ * μ ((jacX R x p)ᵀ)⁻¹ * μ Mx) * ν x) / ν pbar ≤
        condWith μ Mp + condWith μ (jacP R x p) * condWith μ (jacX R x p) * condWith μ Mx := by
    rw [hinvT, hPT, div_le_iff₀ hpbar_pos, condWith_def, condWith_def, condWith_def, condWith_def]
    have h1 : μ Mp * ν x ≤ (μ Mp * μ Mp⁻¹) * ν pbar := by
      have h := mul_le_mul_of_nonneg_left hscaleP (apply_nonneg μ Mp)
      linarith [h]
    have h2 : μ (jacP R x p) * μ (jacX R x p)⁻¹ * μ Mx * ν x ≤
        ((μ (jacP R x p) * μ (jacP R x p)⁻¹) *
          (μ (jacX R x p) * μ (jacX R x p)⁻¹) * (μ Mx * μ Mx⁻¹)) * ν pbar := by
      have h := mul_le_mul_of_nonneg_left hscaleX
        (mul_nonneg (mul_nonneg (apply_nonneg μ (jacP R x p)) (apply_nonneg μ (jacX R x p)⁻¹))
          (apply_nonneg μ Mx))
      linarith [h]
    linarith [h1, h2]
  have hbase := symAdjointStateLinearDelta_relErrorWith_le
    ν ν μ μ.toSeminorm hν hν hcompat hcompat R x p xbar dx hdet hpbar hx
  exact hbase.trans (mul_le_mul_of_nonneg_right hcoeff (relErrorWith_nonneg ν x dx))

/-- Unconditional operator-norm relative error bound for the symbolic tangent `ẋ` under a state
perturbation `Δx`. -/
theorem symTangentStateLinearDelta_relErrorNorm_le {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (pdot : EuclideanSpace ℝ (Fin m)) (dx : EuclideanSpace ℝ (Fin n))
    (hdet : (jacX R x p).det ≠ 0)
    (hxdot : symTangent R x p pdot ≠ 0) (hx : x ≠ 0) :
    relErrorNorm (symTangent R x p pdot) (symTangentStateLinearDelta R x p pdot dx) ≤
      ((‖(jacX R x p)⁻¹‖ *
          ‖deltaTanJacX R x p (symTangent R x p pdot) + deltaTanJacP R x p pdot‖ *
          ‖x‖) / ‖symTangent R x p pdot‖) * relErrorNorm x dx := by
  have h := symTangentStateLinearDelta_relErrorWith_le
    (normSeminorm ℝ (EuclideanSpace ℝ (Fin n))) (l2OpAlgebraNorm n)
    (fun _ hv ↦ norm_eq_zero.mp hv) (fun M v ↦ M.l2_opNorm_mulVec v)
    R x p pdot dx hdet hxdot hx
  rw [relErrorWith_normSeminorm, relErrorWith_normSeminorm] at h
  exact h

/-- Unconditional operator-norm relative error bound for the auxiliary adjoint state `z` under a
state perturbation `Δx`. -/
theorem symAdjointAuxStateLinearDelta_relErrorNorm_le {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xbar : EuclideanSpace ℝ (Fin n)) (dx : EuclideanSpace ℝ (Fin n))
    (hdet : (jacX R x p).det ≠ 0)
    (hz : symAdjointAux R x p xbar ≠ 0) (hx : x ≠ 0) :
    relErrorNorm (symAdjointAux R x p xbar) (symAdjointAuxStateLinearDelta R x p xbar dx) ≤
      ((‖((jacX R x p)ᵀ)⁻¹‖ *
          ‖deltaAdjJacX R x p (symAdjointAux R x p xbar)‖ *
          ‖x‖) / ‖symAdjointAux R x p xbar‖) * relErrorNorm x dx := by
  have h := symAdjointAuxStateLinearDelta_relErrorWith_le
    (normSeminorm ℝ (EuclideanSpace ℝ (Fin n))) (l2OpAlgebraNorm n)
    (fun _ hv ↦ norm_eq_zero.mp hv) (fun M v ↦ M.l2_opNorm_mulVec v)
    R x p xbar dx hdet hz hx
  rw [relErrorWith_normSeminorm, relErrorWith_normSeminorm] at h
  exact h

/-- Unconditional operator-norm relative error bound for the symbolic adjoint `p̄` under a state
perturbation `Δx`. -/
theorem symAdjointStateLinearDelta_relErrorNorm_le {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xbar : EuclideanSpace ℝ (Fin n)) (dx : EuclideanSpace ℝ (Fin n))
    (hdet : (jacX R x p).det ≠ 0)
    (hpbar : symAdjoint R x p xbar ≠ 0) (hx : x ≠ 0) :
    relErrorNorm (symAdjoint R x p xbar) (symAdjointStateLinearDelta R x p xbar dx) ≤
      (((‖deltaAdjJacP R x p (symAdjointAux R x p xbar)‖ +
           ‖(jacP R x p)ᵀ‖ * ‖((jacX R x p)ᵀ)⁻¹‖ *
             ‖deltaAdjJacX R x p (symAdjointAux R x p xbar)‖) *
         ‖x‖) / ‖symAdjoint R x p xbar‖) * relErrorNorm x dx := by
  have h := symAdjointStateLinearDelta_relErrorWith_le
    (normSeminorm ℝ (EuclideanSpace ℝ (Fin n))) (normSeminorm ℝ (EuclideanSpace ℝ (Fin m)))
    (l2OpAlgebraNorm n) (normSeminorm ℝ (Matrix (Fin m) (Fin n) ℝ))
    (fun _ hv ↦ norm_eq_zero.mp hv) (fun _ hv ↦ norm_eq_zero.mp hv)
    (fun M v ↦ M.l2_opNorm_mulVec v) (fun B v ↦ B.l2_opNorm_mulVec v)
    R x p xbar dx hdet hpbar hx
  rw [relErrorWith_normSeminorm, relErrorWith_normSeminorm] at h
  exact h

/-- Sufficient residual-action bound `‖x‖ ≤ ‖M⁻¹‖ * ‖R_x v‖` implying the scale-normalization
condition `‖x‖ ≤ ‖M⁻¹‖ * ‖v‖ * ‖R_x‖`. -/
theorem norm_le_of_norm_le_inv_mul_jacX_mul {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (M : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n))
    (h : ‖x‖ ≤ ‖M⁻¹‖ * ‖(jacX R x p).toEuclideanLin v‖) :
    ‖x‖ ≤ ‖M⁻¹‖ * ‖v‖ * ‖jacX R x p‖ := by
  have h1 : ‖M⁻¹‖ * ‖(jacX R x p).toEuclideanLin v‖ ≤ ‖M⁻¹‖ * (‖jacX R x p‖ * ‖v‖) :=
    mul_le_mul_of_nonneg_left ((jacX R x p).l2_opNorm_mulVec v) (norm_nonneg _)
  linarith [h, h1]

/-- Condition-number product relative error bound (Eq. `(3.10)`) for symbolic tangents of
nonlinear systems: `‖δẋ‖ ≤ κ₂(R_x) * κ₂(ΔṘ_x + ΔṘ_p) * ‖δx‖` under scale normalization. -/
theorem symTangentStateLinearDelta_relErrorNorm_le_cond {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (pdot : EuclideanSpace ℝ (Fin m)) (dx : EuclideanSpace ℝ (Fin n))
    (hdet : (jacX R x p).det ≠ 0)
    (hM : IsUnit (deltaTanJacX R x p (symTangent R x p pdot) + deltaTanJacP R x p pdot))
    (hxdot : symTangent R x p pdot ≠ 0) (hx : x ≠ 0)
    (hscale : ‖x‖ ≤
      ‖(deltaTanJacX R x p (symTangent R x p pdot) + deltaTanJacP R x p pdot)⁻¹‖ *
        ‖symTangent R x p pdot‖ * ‖jacX R x p‖) :
    relErrorNorm (symTangent R x p pdot) (symTangentStateLinearDelta R x p pdot dx) ≤
      (jacX R x p).l2CondNumber *
        (deltaTanJacX R x p (symTangent R x p pdot) + deltaTanJacP R x p pdot).l2CondNumber *
        relErrorNorm x dx := by
  have h := symTangentStateLinearDelta_relErrorWith_le_cond
    (normSeminorm ℝ (EuclideanSpace ℝ (Fin n))) (l2OpAlgebraNorm n)
    (fun _ hv ↦ norm_eq_zero.mp hv) (fun M v ↦ M.l2_opNorm_mulVec v)
    R x p pdot dx hdet hM hxdot hx hscale
  rw [relErrorWith_normSeminorm, relErrorWith_normSeminorm, condWith_def, condWith_def] at h
  rw [Matrix.l2CondNumber_def, Matrix.l2CondNumber_def]
  exact h

/-- Condition-number product relative error bound for the auxiliary adjoint state `z`:
`‖δz‖ ≤ κ₂(R_x) * κ₂(ΔR̄_x) * ‖δx‖` under scale normalization. -/
theorem symAdjointAuxStateLinearDelta_relErrorNorm_le_cond {n m : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xbar : EuclideanSpace ℝ (Fin n)) (dx : EuclideanSpace ℝ (Fin n))
    (hdet : (jacX R x p).det ≠ 0)
    (hMx : IsUnit (deltaAdjJacX R x p (symAdjointAux R x p xbar)))
    (hz : symAdjointAux R x p xbar ≠ 0) (hx : x ≠ 0)
    (hscale : ‖x‖ ≤
      ‖(deltaAdjJacX R x p (symAdjointAux R x p xbar))⁻¹‖ *
        ‖symAdjointAux R x p xbar‖ * ‖jacX R x p‖) :
    relErrorNorm (symAdjointAux R x p xbar) (symAdjointAuxStateLinearDelta R x p xbar dx) ≤
      (jacX R x p).l2CondNumber *
        (deltaAdjJacX R x p (symAdjointAux R x p xbar)).l2CondNumber *
        relErrorNorm x dx := by
  have h := symAdjointAuxStateLinearDelta_relErrorWith_le_cond
    (normSeminorm ℝ (EuclideanSpace ℝ (Fin n))) (l2OpAlgebraNorm n)
    (fun _ hv ↦ norm_eq_zero.mp hv) (fun M v ↦ M.l2_opNorm_mulVec v) l2_opNorm_transpose_eq
    R x p xbar dx hdet hMx hz hx hscale
  rw [relErrorWith_normSeminorm, relErrorWith_normSeminorm, condWith_def, condWith_def] at h
  rw [Matrix.l2CondNumber_def, Matrix.l2CondNumber_def]
  exact h

/-- Condition-number product relative error bound (Eq. `(3.11)`) for symbolic adjoints of
square nonlinear systems (`m = n`):
`‖δp̄‖ ≤ (κ₂(ΔR̄_p) + κ₂(R_p) * κ₂(R_x) * κ₂(ΔR̄_x)) * ‖δx‖` under scale normalization. -/
theorem symAdjointStateLinearDelta_relErrorNorm_le_cond {n : ℕ}
    (R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x p xbar dx : EuclideanSpace ℝ (Fin n))
    (hdet : (jacX R x p).det ≠ 0)
    (hJP : IsUnit (jacP R x p))
    (hMx : IsUnit (deltaAdjJacX R x p (symAdjointAux R x p xbar)))
    (hMp : IsUnit (deltaAdjJacP R x p (symAdjointAux R x p xbar)))
    (hpbar : symAdjoint R x p xbar ≠ 0) (hx : x ≠ 0)
    (hscaleP : ‖x‖ ≤
      ‖(deltaAdjJacP R x p (symAdjointAux R x p xbar))⁻¹‖ * ‖symAdjoint R x p xbar‖)
    (hscaleX : ‖x‖ ≤
      ‖(jacP R x p)⁻¹‖ * ‖jacX R x p‖ *
        ‖(deltaAdjJacX R x p (symAdjointAux R x p xbar))⁻¹‖ * ‖symAdjoint R x p xbar‖) :
    relErrorNorm (symAdjoint R x p xbar) (symAdjointStateLinearDelta R x p xbar dx) ≤
      ((deltaAdjJacP R x p (symAdjointAux R x p xbar)).l2CondNumber +
        (jacP R x p).l2CondNumber * (jacX R x p).l2CondNumber *
          (deltaAdjJacX R x p (symAdjointAux R x p xbar)).l2CondNumber) *
        relErrorNorm x dx := by
  have h := symAdjointStateLinearDelta_relErrorWith_le_cond
    (normSeminorm ℝ (EuclideanSpace ℝ (Fin n))) (l2OpAlgebraNorm n)
    (fun _ hv ↦ norm_eq_zero.mp hv) (fun M v ↦ M.l2_opNorm_mulVec v) l2_opNorm_transpose_eq
    R x p xbar dx hdet hJP hMx hMp hpbar hx hscaleP hscaleX
  rw [relErrorWith_normSeminorm, relErrorWith_normSeminorm,
    condWith_def, condWith_def, condWith_def, condWith_def] at h
  rw [Matrix.l2CondNumber_def, Matrix.l2CondNumber_def, Matrix.l2CondNumber_def,
    Matrix.l2CondNumber_def]
  exact h

/-! ### Section 3.2: Nonlinear Solver `C²` Remainder Bounds -/

/-- `C²` Taylor remainder bound for symbolic tangents under a finite state perturbation `dx`:
`‖symTangent R (x + dx) p ṗ - symTangent R x p ṗ - symTangentStateLinearDelta R x p ṗ dx‖ ≤
L₂ * ‖dx‖²`. -/
theorem symTangent_finite_perturbation_bound {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (pdot : EuclideanSpace ℝ (Fin m)) {r L₂ : ℝ}
    (hR : ContDiffAt ℝ 2 R (x, p)) (hdet : (jacX R x p).det ≠ 0)
    (hr : 0 < r) (hL₂ : 0 ≤ L₂)
    (hsmooth : ∀ z ∈ Metric.closedBall x r, ContDiffAt ℝ 2 (fun x' ↦ symTangent R x' p pdot) z)
    (hbound : ∀ z ∈ Metric.closedBall x r,
      ‖fderiv ℝ (fderiv ℝ (fun x' ↦ symTangent R x' p pdot)) z‖ ≤ L₂)
    (dx : EuclideanSpace ℝ (Fin n)) (hdx : ‖dx‖ ≤ r) :
    ‖symTangent R (x + dx) p pdot - symTangent R x p pdot -
        symTangentStateLinearDelta R x p pdot dx‖ ≤ L₂ * ‖dx‖ ^ 2 := by
  rw [symTangentStateLinearDelta_eq_fderiv hR hdet pdot dx, ← firstOrderError_def]
  exact contDiffOn_two_taylor_remainder_bound hr hL₂ hsmooth hbound dx hdx

/-- `C²` Taylor remainder bound for symbolic adjoints under a finite state perturbation `dx`:
`‖symAdjoint R (x + dx) p x̄ - symAdjoint R x p x̄ - symAdjointStateLinearDelta R x p x̄ dx‖ ≤
L₂ * ‖dx‖²`. -/
theorem symAdjoint_finite_perturbation_bound {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (xbar : EuclideanSpace ℝ (Fin n)) {r L₂ : ℝ}
    (hR : ContDiffAt ℝ 2 R (x, p)) (hdet : (jacX R x p).det ≠ 0)
    (hr : 0 < r) (hL₂ : 0 ≤ L₂)
    (hsmooth : ∀ z ∈ Metric.closedBall x r, ContDiffAt ℝ 2 (fun x' ↦ symAdjoint R x' p xbar) z)
    (hbound : ∀ z ∈ Metric.closedBall x r,
      ‖fderiv ℝ (fderiv ℝ (fun x' ↦ symAdjoint R x' p xbar)) z‖ ≤ L₂)
    (dx : EuclideanSpace ℝ (Fin n)) (hdx : ‖dx‖ ≤ r) :
    ‖symAdjoint R (x + dx) p xbar - symAdjoint R x p xbar -
        symAdjointStateLinearDelta R x p xbar dx‖ ≤ L₂ * ‖dx‖ ^ 2 := by
  rw [symAdjointStateLinearDelta_eq_fderiv hR hdet xbar dx, ← firstOrderError_def]
  exact contDiffOn_two_taylor_remainder_bound hr hL₂ hsmooth hbound dx hdx

/-- Solver specialization of `symTangent_finite_perturbation_bound` at `x = F p`,
`dx = S p - F p`. -/
theorem symTangent_solver_finite_perturbation_bound {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (F S : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin m)) (pdot : EuclideanSpace ℝ (Fin m)) {r L₂ : ℝ}
    (hR : ContDiffAt ℝ 2 R (F p, p)) (hdet : (jacX R (F p) p).det ≠ 0)
    (hr : 0 < r) (hL₂ : 0 ≤ L₂)
    (hsmooth : ∀ z ∈ Metric.closedBall (F p) r,
      ContDiffAt ℝ 2 (fun x' ↦ symTangent R x' p pdot) z)
    (hbound : ∀ z ∈ Metric.closedBall (F p) r,
      ‖fderiv ℝ (fderiv ℝ (fun x' ↦ symTangent R x' p pdot)) z‖ ≤ L₂)
    (hsolver : ‖S p - F p‖ ≤ r) :
    ‖symTangent R (S p) p pdot - symTangent R (F p) p pdot -
        symTangentStateLinearDelta R (F p) p pdot (S p - F p)‖ ≤
      L₂ * ‖S p - F p‖ ^ 2 := by
  have h := symTangent_finite_perturbation_bound pdot hR hdet hr hL₂ hsmooth hbound
    (S p - F p) hsolver
  simpa only [add_sub_cancel] using h

/-- Solver specialization of `symAdjoint_finite_perturbation_bound` at `x = F p`,
`dx = S p - F p`. -/
theorem symAdjoint_solver_finite_perturbation_bound {n m : ℕ}
    {R : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (F S : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin m)) (xbar : EuclideanSpace ℝ (Fin n)) {r L₂ : ℝ}
    (hR : ContDiffAt ℝ 2 R (F p, p)) (hdet : (jacX R (F p) p).det ≠ 0)
    (hr : 0 < r) (hL₂ : 0 ≤ L₂)
    (hsmooth : ∀ z ∈ Metric.closedBall (F p) r,
      ContDiffAt ℝ 2 (fun x' ↦ symAdjoint R x' p xbar) z)
    (hbound : ∀ z ∈ Metric.closedBall (F p) r,
      ‖fderiv ℝ (fderiv ℝ (fun x' ↦ symAdjoint R x' p xbar)) z‖ ≤ L₂)
    (hsolver : ‖S p - F p‖ ≤ r) :
    ‖symAdjoint R (S p) p xbar - symAdjoint R (F p) p xbar -
        symAdjointStateLinearDelta R (F p) p xbar (S p - F p)‖ ≤
      L₂ * ‖S p - F p‖ ^ 2 := by
  have h := symAdjoint_finite_perturbation_bound xbar hR hdet hr hL₂ hsmooth hbound
    (S p - F p) hsolver
  simpa only [add_sub_cancel] using h

/-! ### Section 3.3: Convex Unconstrained Objectives (Eqs. `(3.12)`, `(3.13)`) -/

/-- State Jacobian of the optimality residual `R_obj(x, p) = gradX f x p` equals `hessXX f x p`. -/
theorem jacX_gradX_eq_hessXX {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m)) :
    jacX (fun qp ↦ gradX f qp.1 qp.2) x p = hessXX f x p := by
  rw [hessXX_def]

/-- Parameter Jacobian of `R_obj(x, p) = gradX f x p` equals `hessXP f x p`. -/
theorem jacP_gradX_eq_hessXP {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m)) :
    jacP (fun qp ↦ gradX f qp.1 qp.2) x p = hessXP f x p := by
  rw [hessXP_def]

/-- Tangent state-perturbation contraction of `R_obj(x, p) = gradX f x p` equals
`deltaTanHessXX`. -/
theorem deltaTanJacX_gradX_eq_deltaTanHessXX {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (xdot : EuclideanSpace ℝ (Fin n)) :
    deltaTanJacX (fun qp ↦ gradX f qp.1 qp.2) x p xdot = deltaTanHessXX f x p xdot := by
  rw [deltaTanHessXX_def]

/-- Tangent parameter-perturbation contraction of `R_obj(x, p) = gradX f x p` equals
`deltaTanHessXP`. -/
theorem deltaTanJacP_gradX_eq_deltaTanHessXP {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (pdot : EuclideanSpace ℝ (Fin m)) :
    deltaTanJacP (fun qp ↦ gradX f qp.1 qp.2) x p pdot = deltaTanHessXP f x p pdot := by
  rw [deltaTanHessXP_def]

/-- Adjoint state-perturbation contraction of `R_obj(x, p) = gradX f x p` equals
`deltaAdjHessXX`. -/
theorem deltaAdjJacX_gradX_eq_deltaAdjHessXX {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    deltaAdjJacX (fun qp ↦ gradX f qp.1 qp.2) x p z = deltaAdjHessXX f x p z := by
  rw [deltaAdjHessXX_def]

/-- Adjoint parameter-perturbation contraction of `R_obj(x, p) = gradX f x p` equals
`deltaAdjHessXP`. -/
theorem deltaAdjJacP_gradX_eq_deltaAdjHessXP {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    deltaAdjJacP (fun qp ↦ gradX f qp.1 qp.2) x p z = deltaAdjHessXP f x p z := by
  rw [deltaAdjHessXP_def]

/-- Symbolic tangent of the optimality residual `R_obj(x, p) = gradX f x p` equals
`-((hessXX f x p)⁻¹ * hessXP f x p) ṗ`. -/
theorem symTangent_gradX_eq {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (pdot : EuclideanSpace ℝ (Fin m)) :
    symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot =
      -((hessXX f x p)⁻¹ * hessXP f x p).toEuclideanLin pdot := by
  rw [symTangent_def, jacX_gradX_eq_hessXX, jacP_gradX_eq_hessXP]

/-- Auxiliary adjoint of the optimality residual `R_obj(x, p) = gradX f x p` equals
`-(hessXX f x p)⁻¹ x̄` when `x' ↦ f (x', p)` is `C²` (using symmetry `f_{x,x}ᵀ = f_{x,x}`). -/
theorem symAdjointAux_gradX_eq {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ 2 (fun x' ↦ f (x', p)) x)
    (xbar : EuclideanSpace ℝ (Fin n)) :
    symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar =
      -(hessXX f x p)⁻¹.toEuclideanLin xbar := by
  rw [symAdjointAux_def, jacX_gradX_eq_hessXX, (hessXX_isSymm hf).eq]

/-- Symbolic adjoint of the optimality residual `R_obj(x, p) = gradX f x p` equals
`-((hessXP f x p)ᵀ * (hessXX f x p)⁻¹) x̄` when `x' ↦ f (x', p)` is `C²`. -/
theorem symAdjoint_gradX_eq {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ 2 (fun x' ↦ f (x', p)) x)
    (xbar : EuclideanSpace ℝ (Fin n)) :
    symAdjoint (fun qp ↦ gradX f qp.1 qp.2) x p xbar =
      -((hessXP f x p)ᵀ * (hessXX f x p)⁻¹).toEuclideanLin xbar := by
  rw [symAdjoint_eq_neg_transpose_inv_mul, jacX_gradX_eq_hessXX, jacP_gradX_eq_hessXP,
    (hessXX_isSymm hf).eq]

/-- Unconditional operator-norm relative error bound for symbolic tangents of the optimality
residual `gradX f x p = 0`. -/
theorem objSymTangentStateLinearDelta_relErrorNorm_le {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (pdot : EuclideanSpace ℝ (Fin m)) (dx : EuclideanSpace ℝ (Fin n))
    (hdet : (hessXX f x p).det ≠ 0)
    (hxdot : symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot ≠ 0) (hx : x ≠ 0) :
    relErrorNorm (symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot)
        (symTangentStateLinearDelta (fun qp ↦ gradX f qp.1 qp.2) x p pdot dx) ≤
      ((‖(hessXX f x p)⁻¹‖ *
          ‖deltaTanHessXX f x p (symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot) +
            deltaTanHessXP f x p pdot‖ *
          ‖x‖) / ‖symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot‖) * relErrorNorm x dx := by
  have hdet' : (jacX (fun qp ↦ gradX f qp.1 qp.2) x p).det ≠ 0 := by
    rwa [jacX_gradX_eq_hessXX]
  have h := symTangentStateLinearDelta_relErrorNorm_le
    (fun qp ↦ gradX f qp.1 qp.2) x p pdot dx hdet' hxdot hx
  rw [jacX_gradX_eq_hessXX, deltaTanJacX_gradX_eq_deltaTanHessXX,
    deltaTanJacP_gradX_eq_deltaTanHessXP] at h
  exact h

/-- Condition-number product relative error bound (Eq. `(3.12)`) for symbolic tangents of
convex unconstrained objectives:
`‖δẋ‖ ≤ κ₂(f_{x,x}) * κ₂(Δḟ_{x,x} + Δḟ_{x,p}) * ‖δx‖` under scale normalization. -/
theorem objSymTangentStateLinearDelta_relErrorNorm_le_cond {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (pdot : EuclideanSpace ℝ (Fin m)) (dx : EuclideanSpace ℝ (Fin n))
    (hdet : (hessXX f x p).det ≠ 0)
    (hM : IsUnit
      (deltaTanHessXX f x p (symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot) +
        deltaTanHessXP f x p pdot))
    (hxdot : symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot ≠ 0) (hx : x ≠ 0)
    (hscale : ‖x‖ ≤
      ‖(deltaTanHessXX f x p (symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot) +
          deltaTanHessXP f x p pdot)⁻¹‖ *
        ‖symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot‖ * ‖hessXX f x p‖) :
    relErrorNorm (symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot)
        (symTangentStateLinearDelta (fun qp ↦ gradX f qp.1 qp.2) x p pdot dx) ≤
      (hessXX f x p).l2CondNumber *
        (deltaTanHessXX f x p (symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot) +
          deltaTanHessXP f x p pdot).l2CondNumber *
        relErrorNorm x dx := by
  have hdet' : (jacX (fun qp ↦ gradX f qp.1 qp.2) x p).det ≠ 0 := by
    rwa [jacX_gradX_eq_hessXX]
  have hM' : IsUnit
      (deltaTanJacX (fun qp ↦ gradX f qp.1 qp.2) x p
          (symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot) +
        deltaTanJacP (fun qp ↦ gradX f qp.1 qp.2) x p pdot) := by
    rwa [deltaTanJacX_gradX_eq_deltaTanHessXX, deltaTanJacP_gradX_eq_deltaTanHessXP]
  have hscale' : ‖x‖ ≤
      ‖(deltaTanJacX (fun qp ↦ gradX f qp.1 qp.2) x p
            (symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot) +
          deltaTanJacP (fun qp ↦ gradX f qp.1 qp.2) x p pdot)⁻¹‖ *
        ‖symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot‖ *
        ‖jacX (fun qp ↦ gradX f qp.1 qp.2) x p‖ := by
    rwa [jacX_gradX_eq_hessXX, deltaTanJacX_gradX_eq_deltaTanHessXX,
      deltaTanJacP_gradX_eq_deltaTanHessXP]
  have h := symTangentStateLinearDelta_relErrorNorm_le_cond
    (fun qp ↦ gradX f qp.1 qp.2) x p pdot dx hdet' hM' hxdot hx hscale'
  rw [jacX_gradX_eq_hessXX, deltaTanJacX_gradX_eq_deltaTanHessXX,
    deltaTanJacP_gradX_eq_deltaTanHessXP] at h
  exact h

/-- Unconditional operator-norm relative error bound for symbolic adjoints of the optimality
residual `gradX f x p = 0`, simplifying `f_{x,x}ᵀ = f_{x,x}` and `Δf̄_{x,x} = Δḟ_{x,x}` for `C²`
objectives. -/
theorem objSymAdjointStateLinearDelta_relErrorNorm_le {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ 2 (fun x' ↦ f (x', p)) x)
    (xbar : EuclideanSpace ℝ (Fin n)) (dx : EuclideanSpace ℝ (Fin n))
    (hdet : (hessXX f x p).det ≠ 0)
    (hpbar : symAdjoint (fun qp ↦ gradX f qp.1 qp.2) x p xbar ≠ 0) (hx : x ≠ 0) :
    relErrorNorm (symAdjoint (fun qp ↦ gradX f qp.1 qp.2) x p xbar)
        (symAdjointStateLinearDelta (fun qp ↦ gradX f qp.1 qp.2) x p xbar dx) ≤
      (((‖deltaAdjHessXP f x p (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar)‖ +
           ‖(hessXP f x p)ᵀ‖ * ‖(hessXX f x p)⁻¹‖ *
             ‖deltaTanHessXX f x p (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar)‖) *
         ‖x‖) / ‖symAdjoint (fun qp ↦ gradX f qp.1 qp.2) x p xbar‖) * relErrorNorm x dx := by
  have hdet' : (jacX (fun qp ↦ gradX f qp.1 qp.2) x p).det ≠ 0 := by
    rwa [jacX_gradX_eq_hessXX]
  have h := symAdjointStateLinearDelta_relErrorNorm_le
    (fun qp ↦ gradX f qp.1 qp.2) x p xbar dx hdet' hpbar hx
  rw [jacX_gradX_eq_hessXX, jacP_gradX_eq_hessXP, deltaAdjJacX_gradX_eq_deltaAdjHessXX,
    deltaAdjJacP_gradX_eq_deltaAdjHessXP, (hessXX_isSymm hf).eq,
    deltaAdjHessXX_eq_deltaTanHessXX hf] at h
  exact h

/-- Condition-number product relative error bound (Eq. `(3.13)`) for symbolic adjoints of
convex unconstrained objectives (`m = n`):
`‖δp̄‖ ≤ (κ₂(Δf̄_{x,p}) + κ₂(f_{x,p}) * κ₂(f_{x,x}) * κ₂(Δḟ_{x,x})) * ‖δx‖` under scale
normalization, using `Δf̄_{x,x} = Δḟ_{x,x}`. -/
theorem objSymAdjointStateLinearDelta_relErrorNorm_le_cond {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x p : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (fun x' ↦ f (x', p)) x)
    (xbar dx : EuclideanSpace ℝ (Fin n))
    (hdet : (hessXX f x p).det ≠ 0)
    (hHXP : IsUnit (hessXP f x p))
    (hMx : IsUnit (deltaTanHessXX f x p (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar)))
    (hMp : IsUnit (deltaAdjHessXP f x p (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar)))
    (hpbar : symAdjoint (fun qp ↦ gradX f qp.1 qp.2) x p xbar ≠ 0) (hx : x ≠ 0)
    (hscaleP : ‖x‖ ≤
      ‖(deltaAdjHessXP f x p (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar))⁻¹‖ *
        ‖symAdjoint (fun qp ↦ gradX f qp.1 qp.2) x p xbar‖)
    (hscaleX : ‖x‖ ≤
      ‖(hessXP f x p)⁻¹‖ * ‖hessXX f x p‖ *
        ‖(deltaTanHessXX f x p (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar))⁻¹‖ *
        ‖symAdjoint (fun qp ↦ gradX f qp.1 qp.2) x p xbar‖) :
    relErrorNorm (symAdjoint (fun qp ↦ gradX f qp.1 qp.2) x p xbar)
        (symAdjointStateLinearDelta (fun qp ↦ gradX f qp.1 qp.2) x p xbar dx) ≤
      ((deltaAdjHessXP f x p (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar)).l2CondNumber +
        (hessXP f x p).l2CondNumber * (hessXX f x p).l2CondNumber *
          (deltaTanHessXX f x p
            (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar)).l2CondNumber) *
        relErrorNorm x dx := by
  have hdet' : (jacX (fun qp ↦ gradX f qp.1 qp.2) x p).det ≠ 0 := by
    rwa [jacX_gradX_eq_hessXX]
  have hHXP' : IsUnit (jacP (fun qp ↦ gradX f qp.1 qp.2) x p) := by
    rwa [jacP_gradX_eq_hessXP]
  have hMx' : IsUnit (deltaAdjJacX (fun qp ↦ gradX f qp.1 qp.2) x p
      (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar)) := by
    rw [deltaAdjJacX_gradX_eq_deltaAdjHessXX, deltaAdjHessXX_eq_deltaTanHessXX hf]
    exact hMx
  have hMp' : IsUnit (deltaAdjJacP (fun qp ↦ gradX f qp.1 qp.2) x p
      (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar)) := by
    rwa [deltaAdjJacP_gradX_eq_deltaAdjHessXP]
  have hscaleP' : ‖x‖ ≤
      ‖(deltaAdjJacP (fun qp ↦ gradX f qp.1 qp.2) x p
          (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar))⁻¹‖ *
        ‖symAdjoint (fun qp ↦ gradX f qp.1 qp.2) x p xbar‖ := by
    rwa [deltaAdjJacP_gradX_eq_deltaAdjHessXP]
  have hscaleX' : ‖x‖ ≤
      ‖(jacP (fun qp ↦ gradX f qp.1 qp.2) x p)⁻¹‖ * ‖jacX (fun qp ↦ gradX f qp.1 qp.2) x p‖ *
        ‖(deltaAdjJacX (fun qp ↦ gradX f qp.1 qp.2) x p
          (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar))⁻¹‖ *
        ‖symAdjoint (fun qp ↦ gradX f qp.1 qp.2) x p xbar‖ := by
    rw [jacP_gradX_eq_hessXP, jacX_gradX_eq_hessXX, deltaAdjJacX_gradX_eq_deltaAdjHessXX,
      deltaAdjHessXX_eq_deltaTanHessXX hf]
    exact hscaleX
  have h := symAdjointStateLinearDelta_relErrorNorm_le_cond
    (fun qp ↦ gradX f qp.1 qp.2) x p xbar dx hdet' hHXP' hMx' hMp' hpbar hx hscaleP' hscaleX'
  rw [jacP_gradX_eq_hessXP, jacX_gradX_eq_hessXX, deltaAdjJacX_gradX_eq_deltaAdjHessXX,
    deltaAdjJacP_gradX_eq_deltaAdjHessXP, deltaAdjHessXX_eq_deltaTanHessXX hf] at h
  exact h

/-- Arbitrary submultiplicative-norm unconditional relative error bound for symbolic tangents of
the optimality residual `gradX f x p = 0`. -/
theorem objSymTangentStateLinearDelta_relErrorWith_le {n m : ℕ}
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (μ : AlgebraNorm ℝ (Matrix (Fin n) (Fin n) ℝ))
    (hν : ∀ v, ν v = 0 → v = 0)
    (hcompat : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)),
      ν (M.toEuclideanLin v) ≤ μ M * ν v)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (pdot : EuclideanSpace ℝ (Fin m)) (dx : EuclideanSpace ℝ (Fin n))
    (hdet : (hessXX f x p).det ≠ 0)
    (hxdot : symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot ≠ 0) (hx : x ≠ 0) :
    relErrorWith ν (symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot)
        (symTangentStateLinearDelta (fun qp ↦ gradX f qp.1 qp.2) x p pdot dx) ≤
      ((μ (hessXX f x p)⁻¹ *
          μ (deltaTanHessXX f x p (symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot) +
            deltaTanHessXP f x p pdot) *
          ν x) / ν (symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot)) * relErrorWith ν x dx := by
  have hdet' : (jacX (fun qp ↦ gradX f qp.1 qp.2) x p).det ≠ 0 := by
    rwa [jacX_gradX_eq_hessXX]
  have h := symTangentStateLinearDelta_relErrorWith_le ν μ hν hcompat
    (fun qp ↦ gradX f qp.1 qp.2) x p pdot dx hdet' hxdot hx
  rwa [jacX_gradX_eq_hessXX, deltaTanJacX_gradX_eq_deltaTanHessXX,
    deltaTanJacP_gradX_eq_deltaTanHessXP] at h

/-- Arbitrary submultiplicative-norm condition-number product bound (Eq. `(3.12)`) for symbolic
tangents of convex unconstrained objectives. -/
theorem objSymTangentStateLinearDelta_relErrorWith_le_cond {n m : ℕ}
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (μ : AlgebraNorm ℝ (Matrix (Fin n) (Fin n) ℝ))
    (hν : ∀ v, ν v = 0 → v = 0)
    (hcompat : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)),
      ν (M.toEuclideanLin v) ≤ μ M * ν v)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin m))
    (pdot : EuclideanSpace ℝ (Fin m)) (dx : EuclideanSpace ℝ (Fin n))
    (hdet : (hessXX f x p).det ≠ 0)
    (hM : IsUnit
      (deltaTanHessXX f x p (symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot) +
        deltaTanHessXP f x p pdot))
    (hxdot : symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot ≠ 0) (hx : x ≠ 0)
    (hscale : ν x ≤
      μ (deltaTanHessXX f x p (symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot) +
          deltaTanHessXP f x p pdot)⁻¹ *
        ν (symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot) * μ (hessXX f x p)) :
    relErrorWith ν (symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot)
        (symTangentStateLinearDelta (fun qp ↦ gradX f qp.1 qp.2) x p pdot dx) ≤
      condWith μ (hessXX f x p) *
        condWith μ (deltaTanHessXX f x p (symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot) +
          deltaTanHessXP f x p pdot) *
        relErrorWith ν x dx := by
  have hdet' : (jacX (fun qp ↦ gradX f qp.1 qp.2) x p).det ≠ 0 := by
    rwa [jacX_gradX_eq_hessXX]
  have hM' : IsUnit
      (deltaTanJacX (fun qp ↦ gradX f qp.1 qp.2) x p
          (symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot) +
        deltaTanJacP (fun qp ↦ gradX f qp.1 qp.2) x p pdot) := by
    rwa [deltaTanJacX_gradX_eq_deltaTanHessXX, deltaTanJacP_gradX_eq_deltaTanHessXP]
  have hscale' : ν x ≤
      μ (deltaTanJacX (fun qp ↦ gradX f qp.1 qp.2) x p
            (symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot) +
          deltaTanJacP (fun qp ↦ gradX f qp.1 qp.2) x p pdot)⁻¹ *
        ν (symTangent (fun qp ↦ gradX f qp.1 qp.2) x p pdot) *
        μ (jacX (fun qp ↦ gradX f qp.1 qp.2) x p) := by
    rwa [jacX_gradX_eq_hessXX, deltaTanJacX_gradX_eq_deltaTanHessXX,
      deltaTanJacP_gradX_eq_deltaTanHessXP]
  have h := symTangentStateLinearDelta_relErrorWith_le_cond ν μ hν hcompat
    (fun qp ↦ gradX f qp.1 qp.2) x p pdot dx hdet' hM' hxdot hx hscale'
  rwa [jacX_gradX_eq_hessXX, deltaTanJacX_gradX_eq_deltaTanHessXX,
    deltaTanJacP_gradX_eq_deltaTanHessXP] at h

/-- Arbitrary submultiplicative-norm unconditional relative error bound for symbolic adjoints of
the optimality residual `gradX f x p = 0` for general `(n, m)`. -/
theorem objSymAdjointStateLinearDelta_relErrorWith_le {n m : ℕ}
    (νn : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (νm : Seminorm ℝ (EuclideanSpace ℝ (Fin m)))
    (μnn : AlgebraNorm ℝ (Matrix (Fin n) (Fin n) ℝ))
    (μmn : Seminorm ℝ (Matrix (Fin m) (Fin n) ℝ))
    (hνn : ∀ v, νn v = 0 → v = 0) (hνm : ∀ v, νm v = 0 → v = 0)
    (hcompat_nn : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)),
      νn (M.toEuclideanLin v) ≤ μnn M * νn v)
    (hcompat_mn : ∀ (B : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)),
      νm (B.toEuclideanLin v) ≤ μmn B * νn v)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ 2 (fun x' ↦ f (x', p)) x)
    (xbar : EuclideanSpace ℝ (Fin n)) (dx : EuclideanSpace ℝ (Fin n))
    (hdet : (hessXX f x p).det ≠ 0)
    (hpbar : symAdjoint (fun qp ↦ gradX f qp.1 qp.2) x p xbar ≠ 0) (hx : x ≠ 0) :
    relErrorWith νm (symAdjoint (fun qp ↦ gradX f qp.1 qp.2) x p xbar)
        (symAdjointStateLinearDelta (fun qp ↦ gradX f qp.1 qp.2) x p xbar dx) ≤
      (((μmn (deltaAdjHessXP f x p (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar)) +
           μmn (hessXP f x p)ᵀ * μnn (hessXX f x p)⁻¹ *
             μnn (deltaTanHessXX f x p (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar))) *
         νn x) / νm (symAdjoint (fun qp ↦ gradX f qp.1 qp.2) x p xbar)) * relErrorWith νn x dx := by
  have hdet' : (jacX (fun qp ↦ gradX f qp.1 qp.2) x p).det ≠ 0 := by
    rwa [jacX_gradX_eq_hessXX]
  have h := symAdjointStateLinearDelta_relErrorWith_le νn νm μnn μmn hνn hνm hcompat_nn
    hcompat_mn (fun qp ↦ gradX f qp.1 qp.2) x p xbar dx hdet' hpbar hx
  rwa [jacX_gradX_eq_hessXX, jacP_gradX_eq_hessXP, deltaAdjJacX_gradX_eq_deltaAdjHessXX,
    deltaAdjJacP_gradX_eq_deltaAdjHessXP, (hessXX_isSymm hf).eq,
    deltaAdjHessXX_eq_deltaTanHessXX hf] at h

/-- Arbitrary transpose-invariant submultiplicative-norm condition-number product bound
(Eq. `(3.13)`) for symbolic adjoints of convex unconstrained objectives (`m = n`). -/
theorem objSymAdjointStateLinearDelta_relErrorWith_le_cond {n : ℕ}
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (μ : AlgebraNorm ℝ (Matrix (Fin n) (Fin n) ℝ))
    (hν : ∀ v, ν v = 0 → v = 0)
    (hcompat : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)),
      ν (M.toEuclideanLin v) ≤ μ M * ν v)
    (htrans : ∀ M : Matrix (Fin n) (Fin n) ℝ, μ Mᵀ = μ M)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x p : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (fun x' ↦ f (x', p)) x)
    (xbar dx : EuclideanSpace ℝ (Fin n))
    (hdet : (hessXX f x p).det ≠ 0)
    (hHXP : IsUnit (hessXP f x p))
    (hMx : IsUnit (deltaTanHessXX f x p (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar)))
    (hMp : IsUnit (deltaAdjHessXP f x p (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar)))
    (hpbar : symAdjoint (fun qp ↦ gradX f qp.1 qp.2) x p xbar ≠ 0) (hx : x ≠ 0)
    (hscaleP : ν x ≤
      μ (deltaAdjHessXP f x p (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar))⁻¹ *
        ν (symAdjoint (fun qp ↦ gradX f qp.1 qp.2) x p xbar))
    (hscaleX : ν x ≤
      μ (hessXP f x p)⁻¹ * μ (hessXX f x p) *
        μ (deltaTanHessXX f x p (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar))⁻¹ *
        ν (symAdjoint (fun qp ↦ gradX f qp.1 qp.2) x p xbar)) :
    relErrorWith ν (symAdjoint (fun qp ↦ gradX f qp.1 qp.2) x p xbar)
        (symAdjointStateLinearDelta (fun qp ↦ gradX f qp.1 qp.2) x p xbar dx) ≤
      (condWith μ (deltaAdjHessXP f x p (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar)) +
        condWith μ (hessXP f x p) * condWith μ (hessXX f x p) *
          condWith μ (deltaTanHessXX f x p
            (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar))) *
        relErrorWith ν x dx := by
  have hdet' : (jacX (fun qp ↦ gradX f qp.1 qp.2) x p).det ≠ 0 := by
    rwa [jacX_gradX_eq_hessXX]
  have hHXP' : IsUnit (jacP (fun qp ↦ gradX f qp.1 qp.2) x p) := by
    rwa [jacP_gradX_eq_hessXP]
  have hMx' : IsUnit (deltaAdjJacX (fun qp ↦ gradX f qp.1 qp.2) x p
      (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar)) := by
    rw [deltaAdjJacX_gradX_eq_deltaAdjHessXX, deltaAdjHessXX_eq_deltaTanHessXX hf]
    exact hMx
  have hMp' : IsUnit (deltaAdjJacP (fun qp ↦ gradX f qp.1 qp.2) x p
      (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar)) := by
    rwa [deltaAdjJacP_gradX_eq_deltaAdjHessXP]
  have hscaleP' : ν x ≤
      μ (deltaAdjJacP (fun qp ↦ gradX f qp.1 qp.2) x p
          (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar))⁻¹ *
        ν (symAdjoint (fun qp ↦ gradX f qp.1 qp.2) x p xbar) := by
    rwa [deltaAdjJacP_gradX_eq_deltaAdjHessXP]
  have hscaleX' : ν x ≤
      μ (jacP (fun qp ↦ gradX f qp.1 qp.2) x p)⁻¹ * μ (jacX (fun qp ↦ gradX f qp.1 qp.2) x p) *
        μ (deltaAdjJacX (fun qp ↦ gradX f qp.1 qp.2) x p
          (symAdjointAux (fun qp ↦ gradX f qp.1 qp.2) x p xbar))⁻¹ *
        ν (symAdjoint (fun qp ↦ gradX f qp.1 qp.2) x p xbar) := by
    rw [jacP_gradX_eq_hessXP, jacX_gradX_eq_hessXX, deltaAdjJacX_gradX_eq_deltaAdjHessXX,
      deltaAdjHessXX_eq_deltaTanHessXX hf]
    exact hscaleX
  have h := symAdjointStateLinearDelta_relErrorWith_le_cond ν μ hν hcompat htrans
    (fun qp ↦ gradX f qp.1 qp.2) x p xbar dx hdet' hHXP' hMx' hMp' hpbar hx hscaleP' hscaleX'
  rwa [jacP_gradX_eq_hessXP, jacX_gradX_eq_hessXX, deltaAdjJacX_gradX_eq_deltaAdjHessXX,
    deltaAdjJacP_gradX_eq_deltaAdjHessXP, deltaAdjHessXX_eq_deltaTanHessXX hf] at h

/-! ### Section 3.3: Concrete `Fin 2` Intended-Domain Non-Vacuity Witness -/

private noncomputable def fin2Coord0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 ∘L
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

private noncomputable def fin2Coord1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 ∘L
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma euclidJac_fin2_eq (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) {a0 b0 a1 b1 : ℝ}
    (hd0 : HasFDerivAt (fun y ↦ (g y).ofLp 0) (a0 • fin2Coord0 + b0 • fin2Coord1) x)
    (hd1 : HasFDerivAt (fun y ↦ (g y).ofLp 1) (a1 • fin2Coord0 + b1 • fin2Coord1) x) :
    euclidJac g x = !![a0, b0; a1, b1] := by
  have hdiff : DifferentiableAt ℝ g x := by
    have heq : g = fun y ↦ WithLp.toLp 2 fun i ↦ (g y).ofLp i := by ext y i; rfl
    rw [heq]
    exact ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.differentiableAt).comp
      x (differentiableAt_pi.mpr fun i ↦ by fin_cases i <;> [exact hd0.differentiableAt;
        exact hd1.differentiableAt])
  ext i j
  rw [euclidJac_apply]
  have hcoord : fderiv ℝ (fun y ↦ (g y).ofLp i) x (EuclideanSpace.single j 1) =
      (fderiv ℝ g x (EuclideanSpace.single j 1)).ofLp i := by
    have hproj := ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt).comp x hdiff.hasFDerivAt
    exact congrArg (fun L ↦ L (EuclideanSpace.single j 1)) hproj.fderiv
  rw [← hcoord]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [hd0.fderiv]; simp [fin2Coord0, fin2Coord1, EuclideanSpace.single]
  · rw [hd0.fderiv]; simp [fin2Coord0, fin2Coord1, EuclideanSpace.single]
  · rw [hd1.fderiv]; simp [fin2Coord0, fin2Coord1, EuclideanSpace.single]
  · rw [hd1.fderiv]; simp [fin2Coord0, fin2Coord1, EuclideanSpace.single]

/-- Concrete `Fin 2` non-vacuity witness for Section 3.3 (Eq. `(3.12)`): for the globally
convex smooth objective
`f(x, p) = (1/4) x₀⁴ - x₀ p₀ + (1/12) x₁⁴ p₁ - (1/3) x₁ p₁²` at `(x₀, p₀) = ((1, 1), (1, 1))`,
`gradX f x₀ p₀ = 0`, `x₀` is a global minimizer, `κ₂(f_{x,x}) = 3`, `κ₂(f_{x,p}) = 3`,
`κ₂(Δḟ_{x,x} + Δḟ_{x,p}) = 18 / 5`, scale normalization holds jointly, and the Eq. `(3.12)`
condition-number product bound holds. -/
theorem convexObj_stability_witness_fin_two :
    let f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ := fun qp ↦
      (1 / 4 : ℝ) * (qp.1.ofLp 0) ^ 4 - (qp.1.ofLp 0) * (qp.2.ofLp 0) +
        (1 / 12 : ℝ) * (qp.1.ofLp 1) ^ 4 * (qp.2.ofLp 1) -
        (1 / 3 : ℝ) * (qp.1.ofLp 1) * (qp.2.ofLp 1) ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let pdot : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 1]
    let dx : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let Robj : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun qp ↦ gradX f qp.1 qp.2
    let xdot := symTangent Robj x₀ p₀ pdot
    let M := deltaTanHessXX f x₀ p₀ xdot + deltaTanHessXP f x₀ p₀ pdot
    ConvexOn ℝ Set.univ (fun x' ↦ f (x', p₀)) ∧
      gradX f x₀ p₀ = 0 ∧
      IsMinOn (fun x' ↦ f (x', p₀)) Set.univ x₀ ∧
      IsUnit (hessXX f x₀ p₀) ∧
      (hessXX f x₀ p₀).l2CondNumber = 3 ∧
      IsUnit (hessXP f x₀ p₀) ∧
      (hessXP f x₀ p₀).l2CondNumber = 3 ∧
      IsUnit M ∧
      M.l2CondNumber = 18 / 5 ∧
      xdot ≠ 0 ∧ x₀ ≠ 0 ∧
      ‖x₀‖ ≤ ‖M⁻¹‖ * ‖xdot‖ * ‖hessXX f x₀ p₀‖ ∧
      relErrorNorm xdot (symTangentStateLinearDelta Robj x₀ p₀ pdot dx) ≤
        (hessXX f x₀ p₀).l2CondNumber * M.l2CondNumber * relErrorNorm x₀ dx := by
  dsimp only
  set f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ := fun qp ↦
    (1 / 4 : ℝ) * (qp.1.ofLp 0) ^ 4 - (qp.1.ofLp 0) * (qp.2.ofLp 0) +
      (1 / 12 : ℝ) * (qp.1.ofLp 1) ^ 4 * (qp.2.ofLp 1) -
      (1 / 3 : ℝ) * (qp.1.ofLp 1) * (qp.2.ofLp 1) ^ 2
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  set p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  set pdot : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 1]
  set dx : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hconv : ConvexOn ℝ Set.univ (fun x' ↦ f (x', p₀)) := by
    have hpow4 : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 4) := by
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hsq1 : (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
        have hdiff : (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
          linear_combination -(a * u ^ 2 + b * v ^ 2) * hab
        nlinarith [mul_nonneg ha hb, sq_nonneg (u - v)]
      have hsq2 : (a * u ^ 2 + b * v ^ 2) ^ 2 ≤ a * (u ^ 2) ^ 2 + b * (v ^ 2) ^ 2 := by
        have hdiff : (a * (u ^ 2) ^ 2 + b * (v ^ 2) ^ 2) - (a * u ^ 2 + b * v ^ 2) ^ 2 =
            a * b * (u ^ 2 - v ^ 2) ^ 2 := by
          linear_combination -(a * (u ^ 2) ^ 2 + b * (v ^ 2) ^ 2) * hab
        nlinarith [mul_nonneg ha hb, sq_nonneg (u ^ 2 - v ^ 2)]
      have hsq3 : (a * u + b * v) ^ 4 ≤ (a * u ^ 2 + b * v ^ 2) ^ 2 := by
        have hpow : (a * u + b * v) ^ 4 = ((a * u + b * v) ^ 2) ^ 2 := by ring
        rw [hpow]
        nlinarith [sq_nonneg (a * u + b * v)]
      linarith [hsq2, hsq3]
    have hterm : ∀ (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (c₁ c₂ : ℝ),
        0 ≤ c₁ → ConvexOn ℝ Set.univ (fun x' ↦ c₁ * (L x') ^ 4 + c₂ * L x') := by
      intro L c₁ c₂ hc₁
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      simp only [map_add, map_smul, smul_eq_mul]
      have h4 := hpow4.2 (Set.mem_univ (L u)) (Set.mem_univ (L v)) ha hb hab
      simp only [smul_eq_mul] at h4
      have hlin : c₂ * (a * L u + b * L v) = a * (c₂ * L u) + b * (c₂ * L v) := by ring
      nlinarith [mul_le_mul_of_nonneg_left h4 hc₁]
    have heq : (fun x' : EuclideanSpace ℝ (Fin 2) ↦ f (x', p₀)) =
        fun x' ↦ ((1 / 4 : ℝ) * (fin2Coord0.toLinearMap x') ^ 4 +
            (-1 : ℝ) * fin2Coord0.toLinearMap x') +
          ((1 / 12 : ℝ) * (fin2Coord1.toLinearMap x') ^ 4 +
            (-(1 / 3 : ℝ)) * fin2Coord1.toLinearMap x') := by
      ext x'; simp [f, p₀, fin2Coord0, fin2Coord1]; ring
    rw [heq]
    exact (hterm fin2Coord0.toLinearMap (1 / 4) (-1) (by norm_num)).add
      (hterm fin2Coord1.toLinearMap (1 / 12) (-(1 / 3)) (by norm_num))
  have hf_slice_deriv : ∀ (x' p' : EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (fun y ↦ f (y, p'))
        (((x'.ofLp 0) ^ 3 - p'.ofLp 0) • fin2Coord0 +
          ((1 / 3 : ℝ) * (x'.ofLp 1) ^ 3 * (p'.ofLp 1) -
            (1 / 3 : ℝ) * (p'.ofLp 1) ^ 2) • fin2Coord1) x' := by
    intro x' p'
    have heq : (fun y ↦ f (y, p')) = fun y ↦
        ((1 / 4 : ℝ) * (fin2Coord0 y) ^ 4 - (fin2Coord0 y) * (p'.ofLp 0)) +
          ((1 / 12 : ℝ) * (fin2Coord1 y) ^ 4 * (p'.ofLp 1) -
            (1 / 3 : ℝ) * (fin2Coord1 y) * (p'.ofLp 1) ^ 2) := by
      ext y; simp [f, fin2Coord0, fin2Coord1]; ring
    rw [heq]
    have hd0 := (((fin2Coord0.hasFDerivAt (x := x')).pow 4 |>.const_mul (1 / 4)).sub
      ((fin2Coord0.hasFDerivAt (x := x')).mul_const (p'.ofLp 0)))
    have hd1 := (((((fin2Coord1.hasFDerivAt (x := x')).pow 4 |>.const_mul (1 / 12)).mul_const
      (p'.ofLp 1))).sub
        ((fin2Coord1.hasFDerivAt (x := x')).mul_const ((1 / 3 : ℝ) * (p'.ofLp 1) ^ 2)))
    convert hd0.add hd1 using 1
    · ext y; simp only [Pi.add_apply, Pi.sub_apply]; ring
    · ext v
      simp only [Nat.reduceSub, add_apply, sub_apply, smul_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat, fin2Coord0, fin2Coord1, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe]
      change (x'.ofLp 0 ^ 3 - p'.ofLp 0) * v.ofLp 0 +
          (1 / 3 * x'.ofLp 1 ^ 3 * p'.ofLp 1 - 1 / 3 * p'.ofLp 1 ^ 2) * v.ofLp 1 =
        1 / 4 * (4 * x'.ofLp 0 ^ 3 * v.ofLp 0) - p'.ofLp 0 * v.ofLp 0 +
          (p'.ofLp 1 * (1 / 12 * (4 * x'.ofLp 1 ^ 3 * v.ofLp 1)) -
            1 / 3 * p'.ofLp 1 ^ 2 * v.ofLp 1)
      ring
  have hgradX : ∀ x' p', gradX f x' p' =
      WithLp.toLp 2 ![(x'.ofLp 0) ^ 3 - p'.ofLp 0,
        (1 / 3 : ℝ) * (x'.ofLp 1) ^ 3 * (p'.ofLp 1) - (1 / 3 : ℝ) * (p'.ofLp 1) ^ 2] := by
    intro x' p'
    apply WithLp.ofLp_injective 2
    ext i
    rw [gradX_apply, (hf_slice_deriv x' p').fderiv]
    fin_cases i <;> simp [fin2Coord0, fin2Coord1, EuclideanSpace.single]
  have hgrad0 : gradX f x₀ p₀ = 0 := by
    rw [hgradX]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [x₀, p₀]
  have hmin0 : IsMinOn (fun x' ↦ f (x', p₀)) Set.univ x₀ :=
    (convex_isMinOn_iff_gradX_eq_zero hconv (hf_slice_deriv x₀ p₀).differentiableAt).mpr hgrad0
  have hhessXX_at : ∀ x', hessXX f x' p₀ =
      Matrix.diagonal ![3 * (x'.ofLp 0) ^ 2, (x'.ofLp 1) ^ 2] := by
    intro x'
    rw [hessXX_def, jacX_def]
    have hd0 : HasFDerivAt (fun y ↦ (gradX f y p₀).ofLp 0)
        ((3 * (x'.ofLp 0) ^ 2) • fin2Coord0 + (0 : ℝ) • fin2Coord1) x' := by
      have heq : (fun y ↦ (gradX f y p₀).ofLp 0) = fun y ↦ (fin2Coord0 y) ^ 3 - 1 := by
        ext y; simp [hgradX, p₀, fin2Coord0]
      rw [heq]
      convert ((fin2Coord0.hasFDerivAt (x := x')).pow 3).sub_const (1 : ℝ) using 1
      ext v; simp [fin2Coord0]
    have hd1 : HasFDerivAt (fun y ↦ (gradX f y p₀).ofLp 1)
        ((0 : ℝ) • fin2Coord0 + ((x'.ofLp 1) ^ 2) • fin2Coord1) x' := by
      have heq : (fun y ↦ (gradX f y p₀).ofLp 1) =
          fun y ↦ (1 / 3 : ℝ) * (fin2Coord1 y) ^ 3 - (1 / 3 : ℝ) := by
        ext y; simp [hgradX, p₀, fin2Coord1]
      rw [heq]
      convert (((fin2Coord1.hasFDerivAt (x := x')).pow 3).const_mul (1 / 3)).sub_const
        (1 / 3 : ℝ) using 1
      ext v; simp [fin2Coord1]; ring
    rw [euclidJac_fin2_eq _ x' hd0 hd1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have hhessXP_at : ∀ x', hessXP f x' p₀ =
      Matrix.diagonal ![-1, (1 / 3 : ℝ) * (x'.ofLp 1) ^ 3 - 2 / 3] := by
    intro x'
    rw [hessXP_def, jacP_def]
    have hd0 : HasFDerivAt (fun q ↦ (gradX f x' q).ofLp 0)
        ((-1 : ℝ) • fin2Coord0 + (0 : ℝ) • fin2Coord1) p₀ := by
      have heq : (fun q ↦ (gradX f x' q).ofLp 0) = fun q ↦ (x'.ofLp 0) ^ 3 - fin2Coord0 q := by
        ext q; simp [hgradX, fin2Coord0]
      rw [heq]
      convert (hasFDerivAt_const _ p₀).sub (fin2Coord0.hasFDerivAt (x := p₀)) using 1
      ext v; simp [fin2Coord0]
    have hd1 : HasFDerivAt (fun q ↦ (gradX f x' q).ofLp 1)
        ((0 : ℝ) • fin2Coord0 + ((1 / 3 : ℝ) * (x'.ofLp 1) ^ 3 - 2 / 3) • fin2Coord1) p₀ := by
      have heq : (fun q ↦ (gradX f x' q).ofLp 1) = fun q ↦
          (1 / 3 : ℝ) * (x'.ofLp 1) ^ 3 * fin2Coord1 q - (1 / 3 : ℝ) * (fin2Coord1 q) ^ 2 := by
        ext q; simp [hgradX, fin2Coord1]
      rw [heq]
      convert ((fin2Coord1.hasFDerivAt (x := p₀)).const_mul ((1 / 3 : ℝ) * (x'.ofLp 1) ^ 3)).sub
        (((fin2Coord1.hasFDerivAt (x := p₀)).pow 2).const_mul (1 / 3)) using 1
      ext v; simp [fin2Coord1, p₀]; ring
    rw [euclidJac_fin2_eq _ p₀ hd0 hd1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have hHXX₀ : hessXX f x₀ p₀ = Matrix.diagonal ![3, 1] := by
    rw [hhessXX_at]; ext i j; fin_cases i <;> fin_cases j <;> simp [x₀, Matrix.diagonal]
  have hHXP₀ : hessXP f x₀ p₀ = Matrix.diagonal ![-1, -(1 / 3 : ℝ)] := by
    rw [hhessXP_at]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [x₀, Matrix.diagonal]; norm_num
  have hdiag_cond : ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
      let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
      IsUnit D ∧ D⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] ∧
        ‖D‖ = max a b ∧ ‖D⁻¹‖ = max a⁻¹ b⁻¹ := by
    intro a b ha hb
    dsimp only
    set D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
    have hdetD : D.det = a * b := by simp [D, Matrix.det_diagonal, Fin.prod_univ_two]
    have hunitD : IsUnit D := D.isUnit_iff_isUnit_det.mpr (hdetD ▸ (mul_pos ha hb).ne'.isUnit)
    have hDinv : D⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] := Matrix.inv_eq_right_inv <| by
      rw [show D = Matrix.diagonal ![a, b] from rfl, Matrix.diagonal_mul_diagonal]
      have hmul : (fun i : Fin 2 ↦ (![a, b] i) * (![a⁻¹, b⁻¹] i)) = 1 := by
        funext i; fin_cases i <;> simp [mul_inv_cancel₀ ha.ne', mul_inv_cancel₀ hb.ne']
      rw [hmul]; rfl
    have hnormD : ‖D‖ = max a b := by
      rw [show D = Matrix.diagonal ![a, b] from rfl, Matrix.l2_opNorm_diagonal]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left ha.le)).mpr fun i ↦ ?_) ?_
      · fin_cases i <;> simp [Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb]
      · refine max_le ?_ ?_
        · simpa [Real.norm_eq_abs, abs_of_pos ha] using norm_le_pi_norm ![a, b] 0
        · simpa [Real.norm_eq_abs, abs_of_pos hb] using norm_le_pi_norm ![a, b] 1
    have hnormDinv : ‖D⁻¹‖ = max a⁻¹ b⁻¹ := by
      rw [hDinv, Matrix.l2_opNorm_diagonal]
      have ha' : 0 < a⁻¹ := inv_pos.mpr ha
      have hb' : 0 < b⁻¹ := inv_pos.mpr hb
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left ha'.le)).mpr fun i ↦ ?_) ?_
      · fin_cases i <;> simp [Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb]
      · refine max_le ?_ ?_
        · simpa [Real.norm_eq_abs, abs_of_pos ha] using norm_le_pi_norm ![a⁻¹, b⁻¹] 0
        · simpa [Real.norm_eq_abs, abs_of_pos hb] using norm_le_pi_norm ![a⁻¹, b⁻¹] 1
    exact ⟨hunitD, hDinv, hnormD, hnormDinv⟩
  obtain ⟨hunitHXX, hHXXinv, hnormHXX, hnormHXXinv⟩ := hdiag_cond 3 1 (by norm_num) (by norm_num)
  rw [← hHXX₀] at hunitHXX hHXXinv hnormHXX hnormHXXinv
  have hcondHXX : (hessXX f x₀ p₀).l2CondNumber = 3 := by
    rw [Matrix.l2CondNumber_def, hnormHXX, hnormHXXinv]; norm_num
  have hHXP_neg : hessXP f x₀ p₀ = -Matrix.diagonal ![1, (1 / 3 : ℝ)] := by
    rw [hHXP₀]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  obtain ⟨hunitD2, _, hnormD2, hnormD2inv⟩ := hdiag_cond 1 (1 / 3) (by norm_num) (by norm_num)
  have hunitHXP : IsUnit (hessXP f x₀ p₀) := by rw [hHXP_neg]; exact hunitD2.neg
  have hcondHXP : (hessXP f x₀ p₀).l2CondNumber = 3 := by
    rw [hHXP_neg, show (-Matrix.diagonal ![1, (1 / 3 : ℝ)]) =
        (-1 : ℝ) • Matrix.diagonal ![1, (1 / 3 : ℝ)] by ext i j; simp,
      Matrix.l2CondNumber_smul_of_ne_zero _ (by norm_num), Matrix.l2CondNumber_def,
      hnormD2, hnormD2inv]
    norm_num
  have hxdot : symTangent (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ pdot =
      WithLp.toLp 2 ![1, 1 / 3] := by
    rw [symTangent_gradX_eq, hHXXinv, hHXP₀]
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, pdot]
  have hdTanXX : deltaTanHessXX f x₀ p₀ (symTangent (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ pdot) =
      Matrix.diagonal ![6, 2 / 3] := by
    rw [hxdot]
    have hd0 : HasFDerivAt
        (fun y ↦ ((hessXX f y p₀).toEuclideanLin (WithLp.toLp 2 ![1, 1 / 3])).ofLp 0)
        ((6 : ℝ) • fin2Coord0 + (0 : ℝ) • fin2Coord1) x₀ := by
      have heq : (fun y ↦ ((hessXX f y p₀).toEuclideanLin (WithLp.toLp 2 ![1, 1 / 3])).ofLp 0) =
          fun y ↦ 3 * (fin2Coord0 y) ^ 2 := by
        ext y; simp [hhessXX_at, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, fin2Coord0]
      rw [heq]
      convert ((fin2Coord0.hasFDerivAt (x := x₀)).pow 2).const_mul 3 using 1
      ext v; simp [fin2Coord0, x₀]; ring
    have hd1 : HasFDerivAt
        (fun y ↦ ((hessXX f y p₀).toEuclideanLin (WithLp.toLp 2 ![1, 1 / 3])).ofLp 1)
        ((0 : ℝ) • fin2Coord0 + (2 / 3 : ℝ) • fin2Coord1) x₀ := by
      have heq : (fun y ↦ ((hessXX f y p₀).toEuclideanLin (WithLp.toLp 2 ![1, 1 / 3])).ofLp 1) =
          fun y ↦ (1 / 3 : ℝ) * (fin2Coord1 y) ^ 2 := by
        ext y; simp [hhessXX_at, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, fin2Coord1]; ring
      rw [heq]
      convert ((fin2Coord1.hasFDerivAt (x := x₀)).pow 2).const_mul (1 / 3) using 1
      ext v; simp [fin2Coord1, x₀]; ring
    ext i k
    rw [deltaTanHessXX_apply]
    fin_cases i <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hd0.fderiv]; simp [fin2Coord0, fin2Coord1, EuclideanSpace.single, Matrix.diagonal]
    · rw [hd0.fderiv]; simp [fin2Coord0, fin2Coord1, EuclideanSpace.single, Matrix.diagonal]
    · rw [hd1.fderiv]; simp [fin2Coord0, fin2Coord1, EuclideanSpace.single, Matrix.diagonal]
    · rw [hd1.fderiv]; simp [fin2Coord0, fin2Coord1, EuclideanSpace.single, Matrix.diagonal]
  have hdTanXP : deltaTanHessXP f x₀ p₀ pdot = Matrix.diagonal ![0, 1] := by
    have hd0 : HasFDerivAt (fun y ↦ ((hessXP f y p₀).toEuclideanLin pdot).ofLp 0)
        ((0 : ℝ) • fin2Coord0 + (0 : ℝ) • fin2Coord1) x₀ := by
      have heq : (fun y ↦ ((hessXP f y p₀).toEuclideanLin pdot).ofLp 0) = fun _ ↦ (-3 : ℝ) := by
        ext y; simp [hhessXP_at, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, pdot]
      rw [heq]; convert hasFDerivAt_const (-3 : ℝ) x₀ using 1; ext v; simp
    have hd1 : HasFDerivAt (fun y ↦ ((hessXP f y p₀).toEuclideanLin pdot).ofLp 1)
        ((0 : ℝ) • fin2Coord0 + (1 : ℝ) • fin2Coord1) x₀ := by
      have heq : (fun y ↦ ((hessXP f y p₀).toEuclideanLin pdot).ofLp 1) =
          fun y ↦ (1 / 3 : ℝ) * (fin2Coord1 y) ^ 3 - 2 / 3 := by
        ext y; simp [hhessXP_at, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, pdot, fin2Coord1]
      rw [heq]
      convert (((fin2Coord1.hasFDerivAt (x := x₀)).pow 3).const_mul (1 / 3)).sub_const
        (2 / 3 : ℝ) using 1
      ext v; simp [fin2Coord1, x₀]
    ext i k
    rw [deltaTanHessXP_apply]
    fin_cases i <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hd0.fderiv]; simp [fin2Coord0, fin2Coord1, EuclideanSpace.single, Matrix.diagonal]
    · rw [hd0.fderiv]; simp [fin2Coord0, fin2Coord1, EuclideanSpace.single, Matrix.diagonal]
    · rw [hd1.fderiv]; simp [fin2Coord0, fin2Coord1, EuclideanSpace.single, Matrix.diagonal]
    · rw [hd1.fderiv]; simp [fin2Coord0, fin2Coord1, EuclideanSpace.single, Matrix.diagonal]
  have hM_eq : deltaTanHessXX f x₀ p₀ (symTangent (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ pdot) +
      deltaTanHessXP f x₀ p₀ pdot = Matrix.diagonal ![6, 5 / 3] := by
    rw [hdTanXX, hdTanXP]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]; norm_num
  obtain ⟨hunitM, _, hnormM, hnormMinv⟩ := hdiag_cond 6 (5 / 3) (by norm_num) (by norm_num)
  rw [← hM_eq] at hunitM hnormM hnormMinv
  have hcondM :
      (deltaTanHessXX f x₀ p₀ (symTangent (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ pdot) +
        deltaTanHessXP f x₀ p₀ pdot).l2CondNumber = 18 / 5 := by
    rw [Matrix.l2CondNumber_def, hnormM, hnormMinv]; norm_num
  have norm_vec2 (a b : ℝ) : ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ =
      Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hx₀_norm : ‖x₀‖ = Real.sqrt 2 := by rw [norm_vec2]; norm_num
  have hxdot_norm : ‖symTangent (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ pdot‖ =
      Real.sqrt (10 / 9) := by rw [hxdot, norm_vec2]; norm_num
  have hxdot_ne : symTangent (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ pdot ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hxdot_norm]; positivity)
  have hx₀_ne : x₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hx₀_norm]; positivity)
  have hscale : ‖x₀‖ ≤
      ‖(deltaTanHessXX f x₀ p₀ (symTangent (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ pdot) +
          deltaTanHessXP f x₀ p₀ pdot)⁻¹‖ *
        ‖symTangent (fun qp ↦ gradX f qp.1 qp.2) x₀ p₀ pdot‖ * ‖hessXX f x₀ p₀‖ := by
    rw [hx₀_norm, hnormMinv, hxdot_norm, hnormHXX]
    have hmax1 : max (6 : ℝ)⁻¹ (5 / 3 : ℝ)⁻¹ = 3 / 5 := by norm_num
    have hmax2 : max (3 : ℝ) 1 = 3 := by norm_num
    rw [hmax1, hmax2]
    have hsqrt : Real.sqrt (10 / 9) = Real.sqrt 10 / 3 := by
      rw [Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq10 : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 10]
  have hdetHXX : (hessXX f x₀ p₀).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((hessXX f x₀ p₀).isUnit_iff_isUnit_det.mp hunitHXX)
  exact ⟨hconv, hgrad0, hmin0, hunitHXX, hcondHXX, hunitHXP, hcondHXP, hunitM, hcondM,
    hxdot_ne, hx₀_ne, hscale,
    objSymTangentStateLinearDelta_relErrorNorm_le_cond f x₀ p₀ pdot dx
      hdetHXX hunitM hxdot_ne hx₀_ne hscale⟩

end Papers.arxiv_2106_08714
