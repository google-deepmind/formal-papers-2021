module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siu A. Chin, Durward Cator, "The anatomy of
   Boris type solvers and the Lie operator formalism for deriving large time-step magnetic field
   integrators", arXiv:2109.01901 (v2), https://arxiv.org/abs/2109.01901, DOI:
   https://doi.org/10.1016/j.jcp.2022.111422. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal

/-!
# 3D Cross-Product Operator, Rodrigues Formula, and Orthogonal Rotations

Formalizes the cross-product operator $\mathcal{C} = \hat{\mathbf{B}} \times \cdot$,
parallel/perpendicular orthogonal decomposition, Rodrigues' formula
$\exp(\theta \mathcal{C}) = I + \sin\theta\,\mathcal{C} + (1 - \cos\theta)\,\mathcal{C}^2 \in
\mathrm{SO}(3)$, and the axis-angle rotation operator $R(\hat{\mathbf{B}}, \theta)$ from
Section 2 of Chin and Cator (`arXiv:2109.01901v2`).

## Main declarations
- `cross3`, `cross3LinearMap`, `parComp`, `perpComp`
- `crossMat`, `exp_smul_crossMat`, `exp_smul_crossMat_mem_SO3`
- `rotVec`, `rotVecLin`, `rotVec_eq_par_perp`, `rotVec_eq_exp_mulVec`, `rotVec_rotVec`,
  `norm_rotVec`, `rotVecIso`

## Source correspondence
- `ManyborRevisedFinal.tex`, Section 2, Eqs. (2.17), (2.21), and (2.22).
-/

public section

namespace Papers.arxiv_2109_01901

open Matrix
open scoped Matrix EuclideanSpace RealInnerProductSpace

/-! ### 3D Cross Product on `EuclideanSpace ℝ (Fin 3)` -/

section CrossProduct3D

/-- The 3D cross product on `EuclideanSpace ℝ (Fin 3)`, lifting `Matrix.crossProduct`. -/
@[nolint defsWithUnderscore]
def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

theorem cross3_def (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) := by
  rw [cross3]

@[simp] theorem cross3_ofLp (u v : EuclideanSpace ℝ (Fin 3)) :
    (cross3 u v).ofLp = u.ofLp ⨯₃ v.ofLp := by
  rw [cross3_def]

@[simp] theorem cross3_apply (u v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    cross3 u v i = (u.ofLp ⨯₃ v.ofLp) i := by
  rw [cross3_def]

@[simp] theorem cross3_zero_left (v : EuclideanSpace ℝ (Fin 3)) : cross3 0 v = 0 := by
  ext i; fin_cases i <;> simp

@[simp] theorem cross3_zero_right (u : EuclideanSpace ℝ (Fin 3)) : cross3 u 0 = 0 := by
  ext i; fin_cases i <;> simp

@[simp] theorem cross3_self (u : EuclideanSpace ℝ (Fin 3)) : cross3 u u = 0 := by
  ext i; simp [cross_self]

theorem cross3_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = -cross3 v u := by
  rw [cross3_def, cross3_def, ← cross_anticomm]; rfl

theorem cross3_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (u₁ + u₂) v = cross3 u₁ v + cross3 u₂ v := by
  ext i; simp [map_add]

theorem cross3_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (v₁ + v₂) = cross3 u v₁ + cross3 u v₂ := by
  ext i; simp [map_add]

theorem cross3_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (u₁ - u₂) v = cross3 u₁ v - cross3 u₂ v := by
  ext i; simp [map_sub]

theorem cross3_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (v₁ - v₂) = cross3 u v₁ - cross3 u v₂ := by
  ext i; simp [map_sub]

theorem cross3_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (c • u) v = c • cross3 u v := by
  ext i; simp [map_smul]

theorem cross3_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (c • v) = c • cross3 u v := by
  ext i; simp [map_smul]

theorem cross3_neg_left (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (-u) v = -cross3 u v := by
  ext i; simp [map_neg]

theorem cross3_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (-v) = -cross3 u v := by
  ext i; simp [map_neg]

private lemma inner_eq_dotProduct (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

@[simp] theorem inner_self_cross3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, cross3 u v⟫ = 0 := by
  rw [inner_eq_dotProduct, cross3_ofLp, dot_self_cross]

@[simp] theorem inner_cross3_self (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, cross3 u v⟫ = 0 := by
  rw [inner_eq_dotProduct, cross3_ofLp, dot_cross_self]

@[simp] theorem inner_cross3_left_self (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3 u v, u⟫ = 0 := by
  rw [real_inner_comm, inner_self_cross3]

@[simp] theorem inner_cross3_right_self (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3 u v, v⟫ = 0 := by
  rw [real_inner_comm, inner_cross3_self]

theorem cross3_cross3_eq (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (cross3 v w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w := by
  ext i
  rw [cross3_apply, cross3_ofLp, cross_cross_eq_smul_sub_smul', inner_eq_dotProduct,
    inner_eq_dotProduct, dotProduct_comm v.ofLp u.ofLp]
  simp

theorem inner_cross3_cross3 (u v w x : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3 u v, cross3 w x⟫ = ⟪u, w⟫ * ⟪v, x⟫ - ⟪u, x⟫ * ⟪v, w⟫ := by
  simp only [inner_eq_dotProduct, cross3_ofLp, cross_dot_cross]

theorem norm_sq_cross3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (cross3 u v), inner_cross3_cross3,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u]
  ring

/-- The linear endomorphism $\mathbf{v} \mapsto \mathbf{b} \times \mathbf{v}$ on
`EuclideanSpace ℝ (Fin 3)`. -/
@[nolint defsWithUnderscore]
def cross3LinearMap (b : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := cross3 b
  map_add' := cross3_add_right b
  map_smul' c v := cross3_smul_right c b v

@[simp] theorem cross3LinearMap_apply (b v : EuclideanSpace ℝ (Fin 3)) :
    cross3LinearMap b v = cross3 b v := by
  rw [cross3LinearMap]; rfl

theorem continuous_cross3_right (b : EuclideanSpace ℝ (Fin 3)) :
    Continuous (cross3 b) := by
  change Continuous (cross3LinearMap b)
  exact (cross3LinearMap b).continuous_of_finiteDimensional

theorem continuous_cross3 :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      cross3 p.1 p.2) := by
  have h : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      cross3 p.1 p.2) = fun p ↦ !₂[
        p.1 1 * p.2 2 - p.1 2 * p.2 1,
        p.1 2 * p.2 0 - p.1 0 * p.2 2,
        p.1 0 * p.2 1 - p.1 1 * p.2 0] := by
    ext p i; fin_cases i <;> simp [cross3_apply, cross_apply]
  rw [h]
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 1).continuous.comp continuous_fst).mul
      ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 2).continuous.comp continuous_snd) |>.sub
      (((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 2).continuous.comp continuous_fst).mul
      ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 1).continuous.comp continuous_snd))
  · exact ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 2).continuous.comp continuous_fst).mul
      ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 0).continuous.comp continuous_snd) |>.sub
      (((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 0).continuous.comp continuous_fst).mul
      ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 2).continuous.comp continuous_snd))
  · exact ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 0).continuous.comp continuous_fst).mul
      ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 1).continuous.comp continuous_snd) |>.sub
      (((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 1).continuous.comp continuous_fst).mul
      ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 0).continuous.comp continuous_snd))

theorem differentiable_cross3 :
    Differentiable ℝ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      cross3 p.1 p.2) := by
  have h : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      cross3 p.1 p.2) = fun p ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
        ![p.1 1 * p.2 2 - p.1 2 * p.2 1,
          p.1 2 * p.2 0 - p.1 0 * p.2 2,
          p.1 0 * p.2 1 - p.1 1 * p.2 0] := by
    ext p i; fin_cases i <;> simp [cross3_apply, cross_apply]
  rw [h]
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.differentiable.comp ?_
  refine differentiable_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 1).differentiable.comp differentiable_fst).mul
      ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 2).differentiable.comp differentiable_snd) |>.sub
      (((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 2).differentiable.comp differentiable_fst).mul
      ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 1).differentiable.comp differentiable_snd))
  · exact ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 2).differentiable.comp differentiable_fst).mul
      ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 0).differentiable.comp differentiable_snd) |>.sub
      (((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 0).differentiable.comp differentiable_fst).mul
      ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 2).differentiable.comp differentiable_snd))
  · exact ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 0).differentiable.comp differentiable_fst).mul
      ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 1).differentiable.comp differentiable_snd) |>.sub
      (((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 1).differentiable.comp differentiable_fst).mul
      ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 0).differentiable.comp differentiable_snd))

end CrossProduct3D

/-! ### Orthogonal Decomposition and the Cross-Product Operator $\mathcal{C}$ -/

section ParallelPerp

/-- Parallel component $\mathbf{v}_\parallel = (\hat{\mathbf{B}} \cdot \mathbf{v})\hat{\mathbf{B}}$
of $\mathbf{v}$ along a direction $\hat{\mathbf{B}}$. -/
@[nolint defsWithUnderscore]
noncomputable def parComp (b v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ⟪b, v⟫ • b

/-- Perpendicular component $\mathbf{v}_\perp = \mathbf{v} - \mathbf{v}_\parallel$ of
$\mathbf{v}$ orthogonal to $\hat{\mathbf{B}}$. -/
@[nolint defsWithUnderscore]
noncomputable def perpComp (b v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  v - parComp b v

theorem parComp_def (b v : EuclideanSpace ℝ (Fin 3)) :
    parComp b v = ⟪b, v⟫ • b := by
  rw [parComp]

theorem perpComp_def (b v : EuclideanSpace ℝ (Fin 3)) :
    perpComp b v = v - parComp b v := by
  rw [perpComp]

@[simp] theorem parComp_add_perpComp (b v : EuclideanSpace ℝ (Fin 3)) :
    parComp b v + perpComp b v = v := by
  rw [perpComp_def, add_sub_cancel]

@[simp] theorem cross3_parComp (b v : EuclideanSpace ℝ (Fin 3)) :
    cross3 b (parComp b v) = 0 := by
  rw [parComp_def, cross3_smul_right, cross3_self, smul_zero]

@[simp] theorem cross3_perpComp (b v : EuclideanSpace ℝ (Fin 3)) :
    cross3 b (perpComp b v) = cross3 b v := by
  rw [perpComp_def, cross3_sub_right, cross3_parComp, sub_zero]

@[simp] theorem parComp_zero (b : EuclideanSpace ℝ (Fin 3)) : parComp b 0 = 0 := by
  rw [parComp_def, inner_zero_right, zero_smul]

@[simp] theorem perpComp_zero (b : EuclideanSpace ℝ (Fin 3)) : perpComp b 0 = 0 := by
  rw [perpComp_def, parComp_zero, sub_zero]

theorem parComp_add (b u v : EuclideanSpace ℝ (Fin 3)) :
    parComp b (u + v) = parComp b u + parComp b v := by
  rw [parComp_def, parComp_def, parComp_def, inner_add_right, add_smul]

theorem perpComp_add (b u v : EuclideanSpace ℝ (Fin 3)) :
    perpComp b (u + v) = perpComp b u + perpComp b v := by
  rw [perpComp_def, perpComp_def, perpComp_def, parComp_add]; abel

theorem parComp_smul (b : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    parComp b (c • v) = c • parComp b v := by
  rw [parComp_def, parComp_def, inner_smul_right, mul_smul]

theorem perpComp_smul (b : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    perpComp b (c • v) = c • perpComp b v := by
  rw [perpComp_def, perpComp_def, parComp_smul, smul_sub]

section UnitAxis

variable {b : EuclideanSpace ℝ (Fin 3)}

private lemma inner_self_eq_one_of_norm_eq_one (hb : ‖b‖ = 1) : ⟪b, b⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hb, one_pow]

theorem inner_b_perpComp (hb : ‖b‖ = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪b, perpComp b v⟫ = 0 := by
  rw [perpComp_def, parComp_def, inner_sub_right, inner_smul_right,
    inner_self_eq_one_of_norm_eq_one hb, mul_one, sub_self]

theorem inner_parComp_perpComp (hb : ‖b‖ = 1) (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪parComp b u, perpComp b v⟫ = 0 := by
  rw [parComp_def, inner_smul_left, inner_b_perpComp hb, mul_zero]

theorem cross3_cross3_eq_neg_perpComp (hb : ‖b‖ = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    cross3 b (cross3 b v) = -perpComp b v := by
  rw [cross3_cross3_eq, inner_self_eq_one_of_norm_eq_one hb, one_smul, perpComp_def, parComp_def,
    neg_sub]

/-- Eq. (2.21) identity $\mathcal{C}^2 \mathbf{v}_\perp = -\mathbf{v}_\perp$:
on vectors perpendicular to $\hat{\mathbf{B}}$, $\mathcal{C}^2 = -\mathrm{id}$. -/
theorem cross3_cross3_of_inner_eq_zero (hb : ‖b‖ = 1) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ⟪b, v⟫ = 0) : cross3 b (cross3 b v) = -v := by
  rw [cross3_cross3_eq_neg_perpComp hb, perpComp_def, parComp_def, hv, zero_smul, sub_zero]

/-- On all of $\mathbb{R}^3$, $\mathcal{C}^3 \mathbf{v} = -\mathcal{C} \mathbf{v}$. -/
theorem cross3_cube_eq_neg (hb : ‖b‖ = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    cross3 b (cross3 b (cross3 b v)) = -cross3 b v := by
  rw [cross3_cross3_eq_neg_perpComp hb (v := cross3 b v), perpComp_def, parComp_def,
    inner_self_cross3, zero_smul, sub_zero]

theorem norm_sq_cross3_perp (hb : ‖b‖ = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3 b v‖ ^ 2 = ‖perpComp b v‖ ^ 2 := by
  rw [← cross3_perpComp b v, norm_sq_cross3, hb, one_pow, one_mul, inner_b_perpComp hb]
  norm_num

theorem norm_sq_eq_parComp_add_perpComp (hb : ‖b‖ = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = ‖parComp b v‖ ^ 2 + ‖perpComp b v‖ ^ 2 := by
  conv_lhs => rw [← parComp_add_perpComp b v]
  rw [norm_add_sq_real, inner_parComp_perpComp hb, mul_zero, add_zero]

end UnitAxis

end ParallelPerp

/-! ### Matrix Representation and Rodrigues Formula for $\exp(\theta \mathcal{C})$ -/

section MatrixExponentialRodrigues

/-- The $3 \times 3$ skew-symmetric cross-product matrix $\mathcal{C}$ associated to
$\hat{\mathbf{B}} \in \mathbb{R}^3$, reusing `TauCeti.crossProductMatrix`. -/
@[nolint defsWithUnderscore]
def crossMat (b : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  TauCeti.crossProductMatrix ℝ b.ofLp

theorem crossMat_def (b : EuclideanSpace ℝ (Fin 3)) :
    crossMat b = TauCeti.crossProductMatrix ℝ b.ofLp := by
  rw [crossMat]

theorem crossMat_mulVec (b v : EuclideanSpace ℝ (Fin 3)) :
    crossMat b *ᵥ v.ofLp = (cross3 b v).ofLp := by
  rw [crossMat_def, TauCeti.crossProductMatrix_mulVec, cross3_ofLp]

theorem transpose_crossMat (b : EuclideanSpace ℝ (Fin 3)) :
    (crossMat b)ᵀ = -crossMat b := by
  rw [crossMat_def, TauCeti.transpose_crossProductMatrix]

theorem crossMat_mem_so (b : EuclideanSpace ℝ (Fin 3)) :
    crossMat b ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  rw [crossMat_def]; exact TauCeti.crossProductMatrix_mem_so b.ofLp

theorem crossMat_cube {b : EuclideanSpace ℝ (Fin 3)} (hb : ‖b‖ = 1) :
    (crossMat b) ^ 3 = -crossMat b := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
  let vl : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 v
  have hv : vl.ofLp = v := rfl
  simp only [Matrix.toLin'_apply, Matrix.neg_mulVec]
  rw [← hv]
  have h1 : crossMat b *ᵥ vl.ofLp = (cross3 b vl).ofLp := crossMat_mulVec b vl
  have h2 : crossMat b *ᵥ (crossMat b *ᵥ vl.ofLp) = (cross3 b (cross3 b vl)).ofLp := by
    rw [h1]; exact crossMat_mulVec b _
  have h3 : crossMat b *ᵥ (crossMat b *ᵥ (crossMat b *ᵥ vl.ofLp)) =
      (cross3 b (cross3 b (cross3 b vl))).ofLp := by
    rw [h2]; exact crossMat_mulVec b _
  calc (crossMat b ^ 3) *ᵥ vl.ofLp
      = ((crossMat b * crossMat b) * crossMat b) *ᵥ vl.ofLp := by rw [pow_succ, pow_two]
    _ = crossMat b *ᵥ (crossMat b *ᵥ (crossMat b *ᵥ vl.ofLp)) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = (cross3 b (cross3 b (cross3 b vl))).ofLp := h3
    _ = (-cross3 b vl).ofLp := by rw [cross3_cube_eq_neg hb]
    _ = -(crossMat b *ᵥ vl.ofLp) := by change -(cross3 b vl).ofLp = _; rw [h1]

private lemma exp_smul_of_cube_eq_neg {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (C : 𝔸) (hC3 : C ^ 3 = -C) (θ : ℝ) :
    NormedSpace.exp (θ • C) = 1 + Real.sin θ • C + (1 - Real.cos θ) • C ^ 2 := by
  let M : ℝ → 𝔸 := fun t ↦ 1 + Real.sin t • C + (1 - Real.cos t) • C ^ 2
  let F : ℝ → 𝔸 := fun t ↦ NormedSpace.exp ((-t) • C) * M t
  have hM_deriv : ∀ t : ℝ, HasDerivAt M (Real.cos t • C + Real.sin t • C ^ 2) t := by
    intro t
    have hs : HasDerivAt (fun u : ℝ ↦ Real.sin u • C) (Real.cos t • C) t :=
      (Real.hasDerivAt_sin t).smul_const C
    have hc : HasDerivAt (fun u : ℝ ↦ (1 - Real.cos u) • C ^ 2) (Real.sin t • C ^ 2) t := by
      have hc0 := ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).smul_const (C ^ 2)
      convert hc0 using 1
      simp
    have hsum := ((hasDerivAt_const t (1 : 𝔸)).add hs).add hc
    convert hsum using 1
    rw [zero_add]
  have hM_mul : ∀ t : ℝ, M t * C = Real.cos t • C + Real.sin t • C ^ 2 := by
    intro t
    dsimp [M]
    rw [add_mul, add_mul, one_mul, smul_mul_assoc, smul_mul_assoc, ← sq, ← pow_succ, hC3,
      smul_neg, sub_smul, one_smul]
    abel
  have hE_deriv : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • C)) (-C * NormedSpace.exp ((-t) • C)) t := by
    intro t
    have h0 := (hasDerivAt_exp_smul_const' C (-t)).scomp t (hasDerivAt_neg t)
    convert h0 using 1
    · funext u; simp [neg_smul]
    · simp
  have hF_deriv : ∀ t : ℝ, HasDerivAt F 0 t := by
    intro t
    have hprod := (hE_deriv t).mul (hM_deriv t)
    have hcomm : Commute C (NormedSpace.exp ((-t) • C)) :=
      ((Commute.refl C).smul_right (-t)).exp_right
    have hCM : C * M t = M t * C := by
      dsimp [M]
      simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, sq, mul_assoc]
    have hzero : (-C * NormedSpace.exp ((-t) • C)) * M t +
        NormedSpace.exp ((-t) • C) * (Real.cos t • C + Real.sin t • C ^ 2) = 0 := by
      rw [← hM_mul t]
      calc (-C * NormedSpace.exp ((-t) • C)) * M t + NormedSpace.exp ((-t) • C) * (M t * C)
          = -(C * NormedSpace.exp ((-t) • C) * M t) +
              NormedSpace.exp ((-t) • C) * (C * M t) := by
            rw [hCM]; simp only [neg_mul]
        _ = -(NormedSpace.exp ((-t) • C) * C * M t) +
              NormedSpace.exp ((-t) • C) * (C * M t) := by
            rw [hcomm.eq]
        _ = 0 := by simp only [mul_assoc, neg_add_cancel]
    rw [hzero] at hprod
    exact hprod
  have hconst : F θ = F 0 := is_const_of_deriv_eq_zero (fun t ↦ (hF_deriv t).differentiableAt)
    (fun t ↦ (hF_deriv t).deriv) θ 0
  have hF0 : F 0 = 1 := by simp [F, M]
  rw [hF0] at hconst
  calc NormedSpace.exp (θ • C)
      = NormedSpace.exp (θ • C) * F θ := by rw [hconst, mul_one]
    _ = (NormedSpace.exp (θ • C) * NormedSpace.exp (-(θ • C))) * M θ := by
        dsimp [F]; rw [← mul_assoc, neg_smul]
    _ = M θ := by
        rw [← NormedSpace.exp_add_of_commute ((Commute.refl (θ • C)).neg_right), add_neg_cancel,
          NormedSpace.exp_zero, one_mul]

section LinftyOpExp

open scoped Matrix.Norms.Operator

private noncomputable def expOp (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  NormedSpace.exp A

private lemma expOp_smul_crossMat {b : EuclideanSpace ℝ (Fin 3)} (hb : ‖b‖ = 1) (θ : ℝ) :
    expOp (θ • crossMat b) =
      1 + Real.sin θ • crossMat b + (1 - Real.cos θ) • (crossMat b) ^ 2 :=
  exp_smul_of_cube_eq_neg (crossMat b) (crossMat_cube hb) θ

private lemma expOp_hasSum_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (A ^ k) i j) (expOp A i j) := by
  let e : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ := Matrix.entryLinearMap ℝ ℝ i j
  have he : Continuous e := e.continuous_of_finiteDimensional
  have h := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℚ) A).map e.toAddMonoidHom he
  refine h.congr fun k ↦ ?_
  simp [e, NormedSpace.expSeries_apply_eq, Rat.smul_def]

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar in
private noncomputable def expSO (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  NormedSpace.exp A

attribute [local instance 100] LieRing.ofAssociativeRing in
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar in
private lemma expSO_mem_SO3 (b : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    expSO (θ • crossMat b) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Matrix.exp_mem_specialOrthogonalGroup_of_mem_so _
    ((LieAlgebra.Orthogonal.so (Fin 3) ℝ).smul_mem θ (crossMat_mem_so b))

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar in
private lemma expSO_hasSum_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (A ^ k) i j) (expSO A i j) := by
  let e : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ := Matrix.entryLinearMap ℝ ℝ i j
  have he : Continuous e := e.continuous_of_finiteDimensional
  have h := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℚ) A).map e.toAddMonoidHom he
  refine h.congr fun k ↦ ?_
  simp [e, NormedSpace.expSeries_apply_eq, Rat.smul_def]

end LinftyOpExp

private lemma exp_eq_expOp (A : Matrix (Fin 3) (Fin 3) ℝ) :
    NormedSpace.exp A = expOp A := by
  ext i j
  exact (Matrix.exp_series_hasSum_exp_apply A i j).unique (expOp_hasSum_apply A i j)

private lemma exp_eq_expSO (A : Matrix (Fin 3) (Fin 3) ℝ) :
    NormedSpace.exp A = expSO A := by
  ext i j
  exact (Matrix.exp_series_hasSum_exp_apply A i j).unique (expSO_hasSum_apply A i j)

/-- **Rodrigues' rotation formula** for the matrix exponential of $\theta \mathcal{C}$:
for a unit axis $\hat{\mathbf{B}}$,
$\exp(\theta \mathcal{C}) = I + \sin\theta\,\mathcal{C} + (1 - \cos\theta)\,\mathcal{C}^2$. -/
theorem exp_smul_crossMat {b : EuclideanSpace ℝ (Fin 3)} (hb : ‖b‖ = 1) (θ : ℝ) :
    NormedSpace.exp (θ • crossMat b) =
      1 + Real.sin θ • crossMat b + (1 - Real.cos θ) • (crossMat b) ^ 2 := by
  rw [exp_eq_expOp]
  exact expOp_smul_crossMat hb θ

/-- For any $\hat{\mathbf{B}} \in \mathbb{R}^3$ and $\theta \in \mathbb{R}$,
$\exp(\theta \mathcal{C}) \in \mathrm{SO}(3)$. -/
theorem exp_smul_crossMat_mem_SO3 (b : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    NormedSpace.exp (θ • crossMat b) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [exp_eq_expSO]
  exact expSO_mem_SO3 b θ

end MatrixExponentialRodrigues

/-! ### Vector Rotation Operator $R(\hat{\mathbf{B}}, \theta)$ -/

section RotVec

/-- Axis-angle rotation $R(\hat{\mathbf{B}}, \theta)[\mathbf{v}] = \mathbf{v} +
\sin\theta(\hat{\mathbf{B}} \times \mathbf{v}) +
(1 - \cos\theta)\hat{\mathbf{B}} \times (\hat{\mathbf{B}} \times \mathbf{v})$ (Eq. (2.17)). -/
@[nolint defsWithUnderscore]
noncomputable def rotVec (b : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  v + Real.sin θ • cross3 b v + (1 - Real.cos θ) • cross3 b (cross3 b v)

theorem rotVec_def (b : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rotVec b θ v = v + Real.sin θ • cross3 b v + (1 - Real.cos θ) • cross3 b (cross3 b v) := by
  rw [rotVec]

@[simp] theorem rotVec_zero_angle (b v : EuclideanSpace ℝ (Fin 3)) : rotVec b 0 v = v := by
  simp [rotVec_def]

@[simp] theorem rotVec_zero_vec (b : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    rotVec b θ 0 = 0 := by
  simp [rotVec_def]

theorem rotVec_add_vec (b : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    rotVec b θ (u + v) = rotVec b θ u + rotVec b θ v := by
  simp only [rotVec_def, cross3_add_right, smul_add]; abel

theorem rotVec_smul_vec (b : EuclideanSpace ℝ (Fin 3)) (θ c : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    rotVec b θ (c • v) = c • rotVec b θ v := by
  simp only [rotVec_def, cross3_smul_right, smul_add, smul_comm c]

/-- Linear map $\mathbf{v} \mapsto R(\hat{\mathbf{B}}, \theta)[\mathbf{v}]$. -/
@[nolint defsWithUnderscore]
noncomputable def rotVecLin (b : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := rotVec b θ
  map_add' := rotVec_add_vec b θ
  map_smul' c v := rotVec_smul_vec b θ c v

@[simp] theorem rotVecLin_apply (b : EuclideanSpace ℝ (Fin 3)) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    rotVecLin b θ v = rotVec b θ v := by
  rw [rotVecLin]; rfl

/-- Eq. (2.17) equivalence: for unit $\hat{\mathbf{B}}$,
$R(\hat{\mathbf{B}}, \theta)[\mathbf{v}] = \mathbf{v}_\parallel + \cos\theta\,\mathbf{v}_\perp +
\sin\theta\,(\hat{\mathbf{B}} \times \mathbf{v}_\perp)$. -/
theorem rotVec_eq_par_perp {b : EuclideanSpace ℝ (Fin 3)} (hb : ‖b‖ = 1) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    rotVec b θ v = parComp b v + Real.cos θ • perpComp b v +
      Real.sin θ • cross3 b (perpComp b v) := by
  rw [rotVec_def, cross3_cross3_eq_neg_perpComp hb, smul_neg, ← cross3_perpComp b v]
  conv_lhs =>
    arg 1; arg 1
    rw [← parComp_add_perpComp b v]
  rw [show parComp b v + perpComp b v + Real.sin θ • cross3 b (perpComp b v) +
      -((1 - Real.cos θ) • perpComp b v) =
      parComp b v + (perpComp b v - (1 - Real.cos θ) • perpComp b v) +
        Real.sin θ • cross3 b (perpComp b v) by abel]
  have hc : perpComp b v - (1 - Real.cos θ) • perpComp b v = Real.cos θ • perpComp b v := by
    rw [sub_smul, one_smul]; abel
  rw [hc]

/-- Identification of $R(\hat{\mathbf{B}}, \theta)[\mathbf{v}]$ with the matrix exponential
$\exp(\theta \mathcal{C}) \mathbf{v}$ (Eqs. (2.17) and (2.22)). -/
theorem rotVec_eq_exp_mulVec {b : EuclideanSpace ℝ (Fin 3)} (hb : ‖b‖ = 1) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    rotVec b θ v = WithLp.toLp 2 (NormedSpace.exp (θ • crossMat b) *ᵥ v.ofLp) := by
  rw [exp_smul_crossMat hb θ]
  ext i
  rw [rotVec_def]
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sq,
    ← Matrix.mulVec_mulVec]
  rw [crossMat_mulVec, crossMat_mulVec]
  simp

/-- One-parameter group composition law $R(\hat{\mathbf{B}}, \theta_1)[R(\hat{\mathbf{B}},
\theta_2)[\mathbf{v}]] = R(\hat{\mathbf{B}}, \theta_1 + \theta_2)[\mathbf{v}]$. -/
theorem rotVec_rotVec {b : EuclideanSpace ℝ (Fin 3)} (hb : ‖b‖ = 1) (θ₁ θ₂ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    rotVec b θ₁ (rotVec b θ₂ v) = rotVec b (θ₁ + θ₂) v := by
  rw [rotVec_eq_exp_mulVec hb θ₁, rotVec_eq_exp_mulVec hb θ₂, rotVec_eq_exp_mulVec hb (θ₁ + θ₂)]
  have hcomm : Commute (θ₁ • crossMat b) (θ₂ • crossMat b) :=
    (Commute.refl (crossMat b)).smul_left θ₁ |>.smul_right θ₂
  ext i
  have hadd : (θ₁ + θ₂) • crossMat b = θ₁ • crossMat b + θ₂ • crossMat b := add_smul θ₁ θ₂ _
  have hexp : NormedSpace.exp (θ₁ • crossMat b) * NormedSpace.exp (θ₂ • crossMat b) =
      NormedSpace.exp ((θ₁ + θ₂) • crossMat b) := by
    rw [hadd, ← Matrix.exp_add_of_commute _ _ hcomm]
  change (NormedSpace.exp (θ₁ • crossMat b) *ᵥ
      (NormedSpace.exp (θ₂ • crossMat b) *ᵥ v.ofLp)) i =
    (NormedSpace.exp ((θ₁ + θ₂) • crossMat b) *ᵥ v.ofLp) i
  rw [Matrix.mulVec_mulVec, hexp]

/-- Kinetic energy / norm preservation
$\|R(\hat{\mathbf{B}}, \theta)[\mathbf{v}]\| = \|\mathbf{v}\|$ (Eq. (2.12)). -/
theorem norm_rotVec {b : EuclideanSpace ℝ (Fin 3)} (hb : ‖b‖ = 1) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖rotVec b θ v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), rotVec_eq_par_perp hb]
  have h1 : ⟪parComp b v, Real.cos θ • perpComp b v + Real.sin θ • cross3 b (perpComp b v)⟫ =
      0 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_parComp_perpComp hb,
      mul_zero, parComp_def, real_inner_smul_left, cross3_perpComp, inner_self_cross3, mul_zero,
      mul_zero, add_zero]
  have h2 : ⟪Real.cos θ • perpComp b v, Real.sin θ • cross3 b (perpComp b v)⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, cross3_perpComp, real_inner_comm,
      perpComp_def, parComp_def, inner_sub_right, inner_cross3_right_self,
      real_inner_smul_right, inner_cross3_left_self, mul_zero, sub_zero, mul_zero, mul_zero]
  rw [add_assoc, norm_add_sq_real, h1, mul_zero, add_zero, norm_add_sq_real, h2, mul_zero,
    add_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs, cross3_perpComp, norm_sq_cross3_perp hb,
    ← add_mul (Real.cos θ ^ 2) (Real.sin θ ^ 2) (‖perpComp b v‖ ^ 2),
    Real.cos_sq_add_sin_sq, one_mul, ← norm_sq_eq_parComp_add_perpComp hb]

/-- Linear isometry equivalence $R(\hat{\mathbf{B}}, \theta) \in \mathrm{O}(3)$ for a unit axis. -/
@[nolint defsWithUnderscore]
noncomputable def rotVecIso {b : EuclideanSpace ℝ (Fin 3)} (hb : ‖b‖ = 1) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv :=
    { toFun := rotVec b θ
      invFun := rotVec b (-θ)
      map_add' := rotVec_add_vec b θ
      map_smul' := rotVec_smul_vec b θ
      left_inv v := by rw [rotVec_rotVec hb, neg_add_cancel, rotVec_zero_angle]
      right_inv v := by rw [rotVec_rotVec hb, add_neg_cancel, rotVec_zero_angle] }
  norm_map' := norm_rotVec hb θ

@[simp] theorem rotVecIso_apply {b : EuclideanSpace ℝ (Fin 3)} (hb : ‖b‖ = 1) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    rotVecIso hb θ v = rotVec b θ v := by
  rw [rotVecIso]; rfl

@[simp] theorem rotVecIso_symm_apply {b : EuclideanSpace ℝ (Fin 3)} (hb : ‖b‖ = 1) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (rotVecIso hb θ).symm v = rotVec b (-θ) v := by
  rw [rotVecIso]; rfl

end RotVec

end Papers.arxiv_2109_01901
