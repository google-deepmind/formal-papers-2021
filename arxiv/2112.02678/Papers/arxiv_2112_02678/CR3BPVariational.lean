module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ethan R. Burnett and Hanspeter Schaub, "Spacecraft Relative Motion Dynamics and Control Using
Fundamental Solution Constants", arXiv:2112.02678 (v1), https://arxiv.org/abs/2112.02678.
Original paper copyright (c) 2021 Ethan R. Burnett and Hanspeter Schaub, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.Floquet
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# CR3BP Variational Equations, Symplectic Structure, and Repeated `+1` Monodromy Multiplier

Formalization of the Circular Restricted Three-Body Problem (CR3BP) dynamical and variational
foundations from Section 2.3 of Burnett and Schaub (`arXiv:2112.02678v1`):
- Non-dimensional rotating-frame CR3BP pseudo-potential, equations of motion, conservation of the
  Jacobi integral, exact Fréchet derivative, and trace-free variational Jacobian `cr3bpJacobian`.
- Autonomous periodic-orbit tangent `+1`-eigenvector theorem for `TauCeti.monodromyOp`.
- Exact CR3BP symplectic matrix `cr3bpSymplecticMatrix` in `(r, v)` coordinates, Hamiltonian skew
  identity `DFᵀ J + J DF = 0`, symplectic invariance `Mᵀ J M = J` along `TauCeti.linearPropagator`
  and `TauCeti.monodromyOp`, palindromic characteristic polynomial identity, and algebraic
  multiplicity `≥ 2` at the unity Floquet multiplier `+1` along any non-equilibrium periodic orbit.

## Main declarations

- **CR3BP equations, Jacobi integral, and variational Jacobian**:
  `Papers.arxiv_2112_02678.cr3bpPrimaryDist₁`, `Papers.arxiv_2112_02678.cr3bpPrimaryDist₁_def`,
  `Papers.arxiv_2112_02678.cr3bpPrimaryDist₂`, `Papers.arxiv_2112_02678.cr3bpPrimaryDist₂_def`,
  `Papers.arxiv_2112_02678.cr3bpPotential`, `Papers.arxiv_2112_02678.cr3bpVectorField`,
  `Papers.arxiv_2112_02678.cr3bpJacobiConstant`,
  `Papers.arxiv_2112_02678.hasDerivAt_cr3bpJacobiConstant_eq_zero`,
  `Papers.arxiv_2112_02678.cr3bpJacobian`, `Papers.arxiv_2112_02678.trace_cr3bpJacobian`,
  `Papers.arxiv_2112_02678.hasFDerivAt_cr3bpVectorField`.
- **Periodic-orbit tangent monodromy `+1`-eigenvector theorem**:
  `Papers.arxiv_2112_02678.hasDerivAt_autonomous_tangent`,
  `Papers.arxiv_2112_02678.monodromyOp_mulVec_tangent_eq`,
  `Papers.arxiv_2112_02678.cr3bp_monodromyOp_mulVec_tangent_eq`.
- **Symplectic structure and repeated `+1` monodromy eigenvalue**:
  `Papers.arxiv_2112_02678.cr3bpSymplecticMatrix`,
  `Papers.arxiv_2112_02678.cr3bpSymplecticMatrixInv`,
  `Papers.arxiv_2112_02678.isUnit_cr3bpSymplecticMatrix`,
  `Papers.arxiv_2112_02678.cr3bpJacobian_hamiltonian_skew`,
  `Papers.arxiv_2112_02678.linearPropagator_symplectic`,
  `Papers.arxiv_2112_02678.monodromyOp_symplectic`,
  `Papers.arxiv_2112_02678.cr3bp_monodromyOp_symplectic`,
  `Papers.arxiv_2112_02678.symplectic_charpoly_eval_inv`,
  `Papers.arxiv_2112_02678.symplectic_one_lt_rootMultiplicity`,
  `Papers.arxiv_2112_02678.cr3bp_monodromyOp_rootMultiplicity_one_ge_two`.
- **Concrete witness**: `Papers.arxiv_2112_02678.cr3bp_collisionFree_witness`.

## Source correspondence

Read against `Burnett_JGCD_arXiv_winter2021.tex`
(`arXiv:2112.02678v1`):
- Section 2.3: CR3BP equations, Jacobi integral, variational Jacobian, tangent `+1`
  eigenvector, Hamiltonian symplectic invariance, and algebraic multiplicity `≥ 2` at `+1`.
-/

public section

open scoped Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2112_02678

/-! ### 1. CR3BP Equations of Motion, Jacobi Integral, and Variational Jacobian -/

section CR3BP

/-- Distance `r₁ = √((x + μ)² + y² + z²)` to the primary of mass `1 - μ` in the synodic
CR3BP frame. -/
noncomputable def cr3bpPrimaryDist₁ (μ x y z : ℝ) : ℝ :=
  Real.sqrt ((x + μ) ^ 2 + y ^ 2 + z ^ 2)

/-- Distance `r₂ = √((x - (1 - μ))² + y² + z²)` to the secondary of mass `μ` in the synodic
CR3BP frame. -/
noncomputable def cr3bpPrimaryDist₂ (μ x y z : ℝ) : ℝ :=
  Real.sqrt ((x - (1 - μ)) ^ 2 + y ^ 2 + z ^ 2)

/-- Unfolded formula for `cr3bpPrimaryDist₁`. -/
theorem cr3bpPrimaryDist₁_def (μ x y z : ℝ) :
    cr3bpPrimaryDist₁ μ x y z = Real.sqrt ((x + μ) ^ 2 + y ^ 2 + z ^ 2) := by rfl

/-- Unfolded formula for `cr3bpPrimaryDist₂`. -/
theorem cr3bpPrimaryDist₂_def (μ x y z : ℝ) :
    cr3bpPrimaryDist₂ μ x y z = Real.sqrt ((x - (1 - μ)) ^ 2 + y ^ 2 + z ^ 2) := by rfl

/-- Pseudo-potential `U(x, y, z) = (x² + y²) / 2 + (1 - μ) / r₁ + μ / r₂` of the CR3BP. -/
noncomputable def cr3bpPotential (μ x y z : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2) / 2 + (1 - μ) / cr3bpPrimaryDist₁ μ x y z +
    μ / cr3bpPrimaryDist₂ μ x y z

/-- Unfolded formula for `cr3bpPotential`. -/
theorem cr3bpPotential_def (μ x y z : ℝ) :
    cr3bpPotential μ x y z = (x ^ 2 + y ^ 2) / 2 + (1 - μ) / cr3bpPrimaryDist₁ μ x y z +
      μ / cr3bpPrimaryDist₂ μ x y z := by rfl

/-- Partial derivative `∂U/∂x` of the CR3BP pseudo-potential. -/
noncomputable def cr3bpPotentialDx (μ x y z : ℝ) : ℝ :=
  x - (1 - μ) * (x + μ) / cr3bpPrimaryDist₁ μ x y z ^ 3 -
    μ * (x - (1 - μ)) / cr3bpPrimaryDist₂ μ x y z ^ 3

/-- Partial derivative `∂U/∂y` of the CR3BP pseudo-potential. -/
noncomputable def cr3bpPotentialDy (μ x y z : ℝ) : ℝ :=
  y - (1 - μ) * y / cr3bpPrimaryDist₁ μ x y z ^ 3 -
    μ * y / cr3bpPrimaryDist₂ μ x y z ^ 3

/-- Partial derivative `∂U/∂z` of the CR3BP pseudo-potential. -/
noncomputable def cr3bpPotentialDz (μ x y z : ℝ) : ℝ :=
  -(1 - μ) * z / cr3bpPrimaryDist₁ μ x y z ^ 3 -
    μ * z / cr3bpPrimaryDist₂ μ x y z ^ 3

/-- Unfolded formula for `cr3bpPotentialDx`. -/
theorem cr3bpPotentialDx_def (μ x y z : ℝ) :
    cr3bpPotentialDx μ x y z =
      x - (1 - μ) * (x + μ) / cr3bpPrimaryDist₁ μ x y z ^ 3 -
        μ * (x - (1 - μ)) / cr3bpPrimaryDist₂ μ x y z ^ 3 := by rfl

/-- Unfolded formula for `cr3bpPotentialDy`. -/
theorem cr3bpPotentialDy_def (μ x y z : ℝ) :
    cr3bpPotentialDy μ x y z =
      y - (1 - μ) * y / cr3bpPrimaryDist₁ μ x y z ^ 3 -
        μ * y / cr3bpPrimaryDist₂ μ x y z ^ 3 := by rfl

/-- Unfolded formula for `cr3bpPotentialDz`. -/
theorem cr3bpPotentialDz_def (μ x y z : ℝ) :
    cr3bpPotentialDz μ x y z =
      -(1 - μ) * z / cr3bpPrimaryDist₁ μ x y z ^ 3 -
        μ * z / cr3bpPrimaryDist₂ μ x y z ^ 3 := by rfl

/-- Rotating-frame CR3BP equations of motion
`X' = (vx, vy, vz, 2 vy + ∂U/∂x, -2 vx + ∂U/∂y, ∂U/∂z)` on `Fin 6 → ℝ`. -/
noncomputable def cr3bpVectorField (μ : ℝ) (X : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![X 3, X 4, X 5,
    2 * X 4 + cr3bpPotentialDx μ (X 0) (X 1) (X 2),
    -2 * X 3 + cr3bpPotentialDy μ (X 0) (X 1) (X 2),
    cr3bpPotentialDz μ (X 0) (X 1) (X 2)]

/-- Unfolded vector formula for `cr3bpVectorField`. -/
theorem cr3bpVectorField_def (μ : ℝ) (X : Fin 6 → ℝ) :
    cr3bpVectorField μ X =
      ![X 3, X 4, X 5,
        2 * X 4 + cr3bpPotentialDx μ (X 0) (X 1) (X 2),
        -2 * X 3 + cr3bpPotentialDy μ (X 0) (X 1) (X 2),
        cr3bpPotentialDz μ (X 0) (X 1) (X 2)] := by rfl

/-- Coordinate evaluation of `cr3bpVectorField`. -/
@[simp, grind =] theorem cr3bpVectorField_apply (μ : ℝ) (X : Fin 6 → ℝ) (i : Fin 6) :
    cr3bpVectorField μ X i =
      ![X 3, X 4, X 5,
        2 * X 4 + cr3bpPotentialDx μ (X 0) (X 1) (X 2),
        -2 * X 3 + cr3bpPotentialDy μ (X 0) (X 1) (X 2),
        cr3bpPotentialDz μ (X 0) (X 1) (X 2)] i := by rfl

/-- Jacobi integral constant `C = 2 U(x, y, z) - (vx² + vy² + vz²)` along a CR3BP state. -/
noncomputable def cr3bpJacobiConstant (μ : ℝ) (X : Fin 6 → ℝ) : ℝ :=
  2 * cr3bpPotential μ (X 0) (X 1) (X 2) - (X 3 ^ 2 + X 4 ^ 2 + X 5 ^ 2)

/-- Unfolded formula for `cr3bpJacobiConstant`. -/
theorem cr3bpJacobiConstant_def (μ : ℝ) (X : Fin 6 → ℝ) :
    cr3bpJacobiConstant μ X =
      2 * cr3bpPotential μ (X 0) (X 1) (X 2) - (X 3 ^ 2 + X 4 ^ 2 + X 5 ^ 2) := by rfl

private lemma hasDerivAt_shiftedDist_inv (a : ℝ) {x y z : ℝ → ℝ} {dx dy dz τ : ℝ}
    (hx : HasDerivAt x dx τ) (hy : HasDerivAt y dy τ) (hz : HasDerivAt z dz τ)
    (hr : 0 < Real.sqrt ((x τ + a) ^ 2 + y τ ^ 2 + z τ ^ 2)) :
    HasDerivAt (fun s ↦ (Real.sqrt ((x s + a) ^ 2 + y s ^ 2 + z s ^ 2))⁻¹)
      (-((x τ + a) * dx + y τ * dy + z τ * dz) /
        Real.sqrt ((x τ + a) ^ 2 + y τ ^ 2 + z τ ^ 2) ^ 3) τ := by
  have hrad_ne : (x τ + a) ^ 2 + y τ ^ 2 + z τ ^ 2 ≠ 0 := fun h0 ↦ by
    rw [h0, Real.sqrt_zero] at hr; linarith
  have hsq : HasDerivAt (fun s ↦ (x s + a) ^ 2 + y s ^ 2 + z s ^ 2)
      (2 * ((x τ + a) * dx + y τ * dy + z τ * dz)) τ := by
    refine ((((hx.add_const a).pow 2).add (hy.pow 2)).add (hz.pow 2)).congr_deriv ?_; ring
  have hdist : HasDerivAt (fun s ↦ Real.sqrt ((x s + a) ^ 2 + y s ^ 2 + z s ^ 2))
      (((x τ + a) * dx + y τ * dy + z τ * dz) /
        Real.sqrt ((x τ + a) ^ 2 + y τ ^ 2 + z τ ^ 2)) τ := by
    refine (hsq.sqrt hrad_ne).congr_deriv ?_
    have hr_ne := hr.ne'; field_simp [hr_ne]
  refine (hdist.inv hr.ne').congr_deriv ?_
  have hr_ne := hr.ne'; field_simp [hr_ne]

/-- **Chain rule for the CR3BP pseudo-potential `U` along any differentiable path**:
`(d/dτ) U(x(τ), y(τ), z(τ)) = (∂U/∂x) x' + (∂U/∂y) y' + (∂U/∂z) z'`. -/
theorem hasDerivAt_cr3bpPotential {μ : ℝ} {x y z : ℝ → ℝ} {dx dy dz τ : ℝ}
    (hx : HasDerivAt x dx τ) (hy : HasDerivAt y dy τ) (hz : HasDerivAt z dz τ)
    (hr₁ : 0 < cr3bpPrimaryDist₁ μ (x τ) (y τ) (z τ))
    (hr₂ : 0 < cr3bpPrimaryDist₂ μ (x τ) (y τ) (z τ)) :
    HasDerivAt (fun s ↦ cr3bpPotential μ (x s) (y s) (z s))
      (cr3bpPotentialDx μ (x τ) (y τ) (z τ) * dx +
        cr3bpPotentialDy μ (x τ) (y τ) (z τ) * dy +
        cr3bpPotentialDz μ (x τ) (y τ) (z τ) * dz) τ := by
  have hcent : HasDerivAt (fun s ↦ (x s ^ 2 + y s ^ 2) / 2) (x τ * dx + y τ * dy) τ := by
    refine (((hx.pow 2).add (hy.pow 2)).div_const 2).congr_deriv ?_; ring
  have hd1 := (hasDerivAt_shiftedDist_inv μ hx hy hz hr₁).const_mul (1 - μ)
  have hr₂' : 0 < Real.sqrt ((x τ + -(1 - μ)) ^ 2 + y τ ^ 2 + z τ ^ 2) := by
    simpa [cr3bpPrimaryDist₂_def, sub_eq_add_neg] using hr₂
  have hd2 := (hasDerivAt_shiftedDist_inv (-(1 - μ)) hx hy hz hr₂').const_mul μ
  have hpot : (fun s ↦ cr3bpPotential μ (x s) (y s) (z s)) =
      fun s ↦ (x s ^ 2 + y s ^ 2) / 2 +
        (1 - μ) * (Real.sqrt ((x s + μ) ^ 2 + y s ^ 2 + z s ^ 2))⁻¹ +
        μ * (Real.sqrt ((x s + -(1 - μ)) ^ 2 + y s ^ 2 + z s ^ 2))⁻¹ := by
    funext s
    simp only [cr3bpPotential_def, cr3bpPrimaryDist₁_def, cr3bpPrimaryDist₂_def,
      div_eq_mul_inv, sub_eq_add_neg]
  rw [hpot]
  refine ((hcent.add hd1).add hd2).congr_deriv ?_
  simp only [cr3bpPotentialDx, cr3bpPotentialDy, cr3bpPotentialDz, cr3bpPrimaryDist₁_def,
    cr3bpPrimaryDist₂_def, sub_eq_add_neg]
  ring

/-- **Conservation of the CR3BP Jacobi integral**: along any collision-free trajectory solving
`X'(τ) = cr3bpVectorField μ (X τ)`, the Jacobi constant `C(τ)` has zero derivative at `τ`. -/
theorem hasDerivAt_cr3bpJacobiConstant_eq_zero {μ : ℝ} {X : ℝ → Fin 6 → ℝ} {τ : ℝ}
    (hX : HasDerivAt X (cr3bpVectorField μ (X τ)) τ)
    (hr₁ : 0 < cr3bpPrimaryDist₁ μ (X τ 0) (X τ 1) (X τ 2))
    (hr₂ : 0 < cr3bpPrimaryDist₂ μ (X τ 0) (X τ 1) (X τ 2)) :
    HasDerivAt (fun s ↦ cr3bpJacobiConstant μ (X s)) 0 τ := by
  have h0 : HasDerivAt (fun s ↦ X s 0) (X τ 3) τ := by
    simpa [cr3bpVectorField_apply] using hasDerivAt_pi.mp hX 0
  have h1 : HasDerivAt (fun s ↦ X s 1) (X τ 4) τ := by
    simpa [cr3bpVectorField_apply] using hasDerivAt_pi.mp hX 1
  have h2 : HasDerivAt (fun s ↦ X s 2) (X τ 5) τ := by
    simpa [cr3bpVectorField_apply] using hasDerivAt_pi.mp hX 2
  have h3 : HasDerivAt (fun s ↦ X s 3)
      (2 * X τ 4 + cr3bpPotentialDx μ (X τ 0) (X τ 1) (X τ 2)) τ := by
    simpa [cr3bpVectorField_apply] using hasDerivAt_pi.mp hX 3
  have h4 : HasDerivAt (fun s ↦ X s 4)
      (-2 * X τ 3 + cr3bpPotentialDy μ (X τ 0) (X τ 1) (X τ 2)) τ := by
    simpa [cr3bpVectorField_apply] using hasDerivAt_pi.mp hX 4
  have h5 : HasDerivAt (fun s ↦ X s 5)
      (cr3bpPotentialDz μ (X τ 0) (X τ 1) (X τ 2)) τ := by
    simpa [cr3bpVectorField_apply] using hasDerivAt_pi.mp hX 5
  have hU := (hasDerivAt_cr3bpPotential (μ := μ) h0 h1 h2 hr₁ hr₂).const_mul 2
  have hKE := ((h3.pow 2).add (h4.pow 2)).add (h5.pow 2)
  refine (hU.sub hKE).congr_deriv ?_; ring

/-- Second partial derivatives `U_xx`, `U_yy`, `U_zz`, `U_xy`, `U_xz`, `U_yz` of `U`. -/
noncomputable def cr3bpUxx (μ x y z : ℝ) : ℝ :=
  1 - (1 - μ) / cr3bpPrimaryDist₁ μ x y z ^ 3 - μ / cr3bpPrimaryDist₂ μ x y z ^ 3 +
    3 * (1 - μ) * (x + μ) ^ 2 / cr3bpPrimaryDist₁ μ x y z ^ 5 +
    3 * μ * (x - (1 - μ)) ^ 2 / cr3bpPrimaryDist₂ μ x y z ^ 5

/-- Second partial derivative `∂²U/∂y²` of the CR3BP pseudo-potential. -/
noncomputable def cr3bpUyy (μ x y z : ℝ) : ℝ :=
  1 - (1 - μ) / cr3bpPrimaryDist₁ μ x y z ^ 3 - μ / cr3bpPrimaryDist₂ μ x y z ^ 3 +
    3 * (1 - μ) * y ^ 2 / cr3bpPrimaryDist₁ μ x y z ^ 5 +
    3 * μ * y ^ 2 / cr3bpPrimaryDist₂ μ x y z ^ 5

/-- Second partial derivative `∂²U/∂z²` of the CR3BP pseudo-potential. -/
noncomputable def cr3bpUzz (μ x y z : ℝ) : ℝ :=
  -(1 - μ) / cr3bpPrimaryDist₁ μ x y z ^ 3 - μ / cr3bpPrimaryDist₂ μ x y z ^ 3 +
    3 * (1 - μ) * z ^ 2 / cr3bpPrimaryDist₁ μ x y z ^ 5 +
    3 * μ * z ^ 2 / cr3bpPrimaryDist₂ μ x y z ^ 5

/-- Mixed partial derivative `∂²U/∂x∂y` of the CR3BP pseudo-potential. -/
noncomputable def cr3bpUxy (μ x y z : ℝ) : ℝ :=
  3 * (1 - μ) * (x + μ) * y / cr3bpPrimaryDist₁ μ x y z ^ 5 +
    3 * μ * (x - (1 - μ)) * y / cr3bpPrimaryDist₂ μ x y z ^ 5

/-- Mixed partial derivative `∂²U/∂x∂z` of the CR3BP pseudo-potential. -/
noncomputable def cr3bpUxz (μ x y z : ℝ) : ℝ :=
  3 * (1 - μ) * (x + μ) * z / cr3bpPrimaryDist₁ μ x y z ^ 5 +
    3 * μ * (x - (1 - μ)) * z / cr3bpPrimaryDist₂ μ x y z ^ 5

/-- Mixed partial derivative `∂²U/∂y∂z` of the CR3BP pseudo-potential. -/
noncomputable def cr3bpUyz (μ x y z : ℝ) : ℝ :=
  3 * (1 - μ) * y * z / cr3bpPrimaryDist₁ μ x y z ^ 5 +
    3 * μ * y * z / cr3bpPrimaryDist₂ μ x y z ^ 5

/-- Unfolded formula for `cr3bpUxx`. -/
theorem cr3bpUxx_def (μ x y z : ℝ) :
    cr3bpUxx μ x y z =
      1 - (1 - μ) / cr3bpPrimaryDist₁ μ x y z ^ 3 - μ / cr3bpPrimaryDist₂ μ x y z ^ 3 +
        3 * (1 - μ) * (x + μ) ^ 2 / cr3bpPrimaryDist₁ μ x y z ^ 5 +
        3 * μ * (x - (1 - μ)) ^ 2 / cr3bpPrimaryDist₂ μ x y z ^ 5 := by rfl

/-- Unfolded formula for `cr3bpUyy`. -/
theorem cr3bpUyy_def (μ x y z : ℝ) :
    cr3bpUyy μ x y z =
      1 - (1 - μ) / cr3bpPrimaryDist₁ μ x y z ^ 3 - μ / cr3bpPrimaryDist₂ μ x y z ^ 3 +
        3 * (1 - μ) * y ^ 2 / cr3bpPrimaryDist₁ μ x y z ^ 5 +
        3 * μ * y ^ 2 / cr3bpPrimaryDist₂ μ x y z ^ 5 := by rfl

/-- Unfolded formula for `cr3bpUzz`. -/
theorem cr3bpUzz_def (μ x y z : ℝ) :
    cr3bpUzz μ x y z =
      -(1 - μ) / cr3bpPrimaryDist₁ μ x y z ^ 3 - μ / cr3bpPrimaryDist₂ μ x y z ^ 3 +
        3 * (1 - μ) * z ^ 2 / cr3bpPrimaryDist₁ μ x y z ^ 5 +
        3 * μ * z ^ 2 / cr3bpPrimaryDist₂ μ x y z ^ 5 := by rfl

/-- Unfolded formula for `cr3bpUxy`. -/
theorem cr3bpUxy_def (μ x y z : ℝ) :
    cr3bpUxy μ x y z =
      3 * (1 - μ) * (x + μ) * y / cr3bpPrimaryDist₁ μ x y z ^ 5 +
        3 * μ * (x - (1 - μ)) * y / cr3bpPrimaryDist₂ μ x y z ^ 5 := by rfl

/-- Unfolded formula for `cr3bpUxz`. -/
theorem cr3bpUxz_def (μ x y z : ℝ) :
    cr3bpUxz μ x y z =
      3 * (1 - μ) * (x + μ) * z / cr3bpPrimaryDist₁ μ x y z ^ 5 +
        3 * μ * (x - (1 - μ)) * z / cr3bpPrimaryDist₂ μ x y z ^ 5 := by rfl

/-- Unfolded formula for `cr3bpUyz`. -/
theorem cr3bpUyz_def (μ x y z : ℝ) :
    cr3bpUyz μ x y z =
      3 * (1 - μ) * y * z / cr3bpPrimaryDist₁ μ x y z ^ 5 +
        3 * μ * y * z / cr3bpPrimaryDist₂ μ x y z ^ 5 := by rfl

/-- The `6 × 6` CR3BP variational Jacobian matrix `DF(X) = [[0, I₃], [U_rr, Ω]]` where
`Ω = [[0, 2, 0], [-2, 0, 0], [0, 0, 0]]`. -/
noncomputable def cr3bpJacobian (μ : ℝ) (X : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let x := X 0; let y := X 1; let z := X 2
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 3 then 1
    else if i.1 = 1 ∧ j.1 = 4 then 1
    else if i.1 = 2 ∧ j.1 = 5 then 1
    else if i.1 = 3 ∧ j.1 = 0 then cr3bpUxx μ x y z
    else if i.1 = 3 ∧ j.1 = 1 then cr3bpUxy μ x y z
    else if i.1 = 3 ∧ j.1 = 2 then cr3bpUxz μ x y z
    else if i.1 = 3 ∧ j.1 = 4 then 2
    else if i.1 = 4 ∧ j.1 = 0 then cr3bpUxy μ x y z
    else if i.1 = 4 ∧ j.1 = 1 then cr3bpUyy μ x y z
    else if i.1 = 4 ∧ j.1 = 2 then cr3bpUyz μ x y z
    else if i.1 = 4 ∧ j.1 = 3 then -2
    else if i.1 = 5 ∧ j.1 = 0 then cr3bpUxz μ x y z
    else if i.1 = 5 ∧ j.1 = 1 then cr3bpUyz μ x y z
    else if i.1 = 5 ∧ j.1 = 2 then cr3bpUzz μ x y z
    else 0

/-- Entrywise evaluation of `cr3bpJacobian`. -/
@[simp, grind =] theorem cr3bpJacobian_apply (μ : ℝ) (X : Fin 6 → ℝ) (i j : Fin 6) :
    cr3bpJacobian μ X i j =
      if i.1 = 0 ∧ j.1 = 3 then 1
      else if i.1 = 1 ∧ j.1 = 4 then 1
      else if i.1 = 2 ∧ j.1 = 5 then 1
      else if i.1 = 3 ∧ j.1 = 0 then cr3bpUxx μ (X 0) (X 1) (X 2)
      else if i.1 = 3 ∧ j.1 = 1 then cr3bpUxy μ (X 0) (X 1) (X 2)
      else if i.1 = 3 ∧ j.1 = 2 then cr3bpUxz μ (X 0) (X 1) (X 2)
      else if i.1 = 3 ∧ j.1 = 4 then 2
      else if i.1 = 4 ∧ j.1 = 0 then cr3bpUxy μ (X 0) (X 1) (X 2)
      else if i.1 = 4 ∧ j.1 = 1 then cr3bpUyy μ (X 0) (X 1) (X 2)
      else if i.1 = 4 ∧ j.1 = 2 then cr3bpUyz μ (X 0) (X 1) (X 2)
      else if i.1 = 4 ∧ j.1 = 3 then -2
      else if i.1 = 5 ∧ j.1 = 0 then cr3bpUxz μ (X 0) (X 1) (X 2)
      else if i.1 = 5 ∧ j.1 = 1 then cr3bpUyz μ (X 0) (X 1) (X 2)
      else if i.1 = 5 ∧ j.1 = 2 then cr3bpUzz μ (X 0) (X 1) (X 2)
      else 0 := by rfl

/-- The CR3BP Jacobian is identically trace-free (`det Φ = 1` along any periodic orbit). -/
@[simp] theorem trace_cr3bpJacobian (μ : ℝ) (X : Fin 6 → ℝ) :
    (cr3bpJacobian μ X).trace = 0 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_six]

private noncomputable def coordCLM (k : Fin 6) : (Fin 6 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj k

private lemma hasFDerivAt_shiftedDist_pow3_inv (a : ℝ) {X : Fin 6 → ℝ}
    (hr : 0 < Real.sqrt ((X 0 + a) ^ 2 + X 1 ^ 2 + X 2 ^ 2)) :
    HasFDerivAt (fun Y : Fin 6 → ℝ ↦ (Real.sqrt ((Y 0 + a) ^ 2 + Y 1 ^ 2 + Y 2 ^ 2) ^ 3)⁻¹)
      ((-3 / Real.sqrt ((X 0 + a) ^ 2 + X 1 ^ 2 + X 2 ^ 2) ^ 5) •
        ((X 0 + a) • coordCLM 0 + X 1 • coordCLM 1 + X 2 • coordCLM 2)) X := by
  have hrad_ne : (X 0 + a) ^ 2 + X 1 ^ 2 + X 2 ^ 2 ≠ 0 := fun h0 ↦ by
    rw [h0, Real.sqrt_zero] at hr; linarith
  have hsq : HasFDerivAt (fun Y : Fin 6 → ℝ ↦ (Y 0 + a) ^ 2 + Y 1 ^ 2 + Y 2 ^ 2)
      ((2 : ℝ) • ((X 0 + a) • coordCLM 0 + X 1 • coordCLM 1 + X 2 • coordCLM 2)) X := by
    refine (((((coordCLM 0).hasFDerivAt.add_const a).pow 2).add
      ((coordCLM 1).hasFDerivAt.pow 2)).add ((coordCLM 2).hasFDerivAt.pow 2)).congr_fderiv ?_
    ext v; simp [coordCLM]; ring
  have hr3 : HasFDerivAt (fun Y : Fin 6 → ℝ ↦ Real.sqrt ((Y 0 + a) ^ 2 + Y 1 ^ 2 + Y 2 ^ 2) ^ 3)
      (((3 : ℝ) * Real.sqrt ((X 0 + a) ^ 2 + X 1 ^ 2 + X 2 ^ 2) ^ 2) •
        ((1 / (2 * Real.sqrt ((X 0 + a) ^ 2 + X 1 ^ 2 + X 2 ^ 2))) •
          ((2 : ℝ) • ((X 0 + a) • coordCLM 0 + X 1 • coordCLM 1 + X 2 • coordCLM 2)))) X := by
    simpa [Nat.cast_ofNat] using (hsq.sqrt hrad_ne).pow 3
  refine ((hasFDerivAt_inv (pow_ne_zero 3 hr.ne')).comp X hr3).congr_fderiv ?_
  ext v
  have hr_ne := hr.ne'
  change _ = ((-3 / Real.sqrt ((X 0 + a) ^ 2 + X 1 ^ 2 + X 2 ^ 2) ^ 5) *
    ((X 0 + a) * v 0 + X 1 * v 1 + X 2 * v 2))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, add_apply, coordCLM, ContinuousLinearMap.proj_apply, smul_eq_mul]
  field_simp [hr_ne]

/-- **Exact Fréchet derivative of the CR3BP vector field** at any collision-free state `X`,
represented by the Jacobian matrix `cr3bpJacobian μ X`. -/
theorem hasFDerivAt_cr3bpVectorField {μ : ℝ} {X : Fin 6 → ℝ}
    (hr₁ : 0 < cr3bpPrimaryDist₁ μ (X 0) (X 1) (X 2))
    (hr₂ : 0 < cr3bpPrimaryDist₂ μ (X 0) (X 1) (X 2)) :
    HasFDerivAt (cr3bpVectorField μ)
      ((cr3bpJacobian μ X).mulVecLin.toContinuousLinearMap) X := by
  have hinv₁ : HasFDerivAt (fun Y : Fin 6 → ℝ ↦ (cr3bpPrimaryDist₁ μ (Y 0) (Y 1) (Y 2) ^ 3)⁻¹)
      ((-3 / cr3bpPrimaryDist₁ μ (X 0) (X 1) (X 2) ^ 5) •
        ((X 0 + μ) • coordCLM 0 + X 1 • coordCLM 1 + X 2 • coordCLM 2)) X :=
    hasFDerivAt_shiftedDist_pow3_inv μ hr₁
  have hinv₂ : HasFDerivAt (fun Y : Fin 6 → ℝ ↦ (cr3bpPrimaryDist₂ μ (Y 0) (Y 1) (Y 2) ^ 3)⁻¹)
      ((-3 / cr3bpPrimaryDist₂ μ (X 0) (X 1) (X 2) ^ 5) •
        ((X 0 - (1 - μ)) • coordCLM 0 + X 1 • coordCLM 1 + X 2 • coordCLM 2)) X := by
    have hr₂' : 0 < Real.sqrt ((X 0 + -(1 - μ)) ^ 2 + X 1 ^ 2 + X 2 ^ 2) := by
      simpa [cr3bpPrimaryDist₂_def, sub_eq_add_neg] using hr₂
    simpa [cr3bpPrimaryDist₂_def, sub_eq_add_neg] using
      hasFDerivAt_shiftedDist_pow3_inv (-(1 - μ)) hr₂'
  have h0 : HasFDerivAt (fun Y : Fin 6 → ℝ ↦ Y 0) (coordCLM 0) X := (coordCLM 0).hasFDerivAt
  have h1 : HasFDerivAt (fun Y : Fin 6 → ℝ ↦ Y 1) (coordCLM 1) X := (coordCLM 1).hasFDerivAt
  have h2 : HasFDerivAt (fun Y : Fin 6 → ℝ ↦ Y 2) (coordCLM 2) X := (coordCLM 2).hasFDerivAt
  have h3 : HasFDerivAt (fun Y : Fin 6 → ℝ ↦ Y 3) (coordCLM 3) X := (coordCLM 3).hasFDerivAt
  have h4 : HasFDerivAt (fun Y : Fin 6 → ℝ ↦ Y 4) (coordCLM 4) X := (coordCLM 4).hasFDerivAt
  have h5 : HasFDerivAt (fun Y : Fin 6 → ℝ ↦ Y 5) (coordCLM 5) X := (coordCLM 5).hasFDerivAt
  refine hasFDerivAt_pi'.mpr fun i ↦ ?_
  fin_cases i
  · refine h3.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six, cr3bpJacobian_apply, Fin.isValue, coordCLM]
    norm_num
  · refine h4.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six, cr3bpJacobian_apply, Fin.isValue, coordCLM]
    norm_num
  · refine h5.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six, cr3bpJacobian_apply, Fin.isValue, coordCLM]
    norm_num
  · have ht1 := ((h0.add_const μ).const_mul (1 - μ)).mul hinv₁
    have ht2 := ((h0.sub_const (1 - μ)).const_mul μ).mul hinv₂
    have hcomp := (((h4.const_mul 2).add h0).sub ht1).sub ht2
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y ↦ ?_)).congr_fderiv ?_
    · change cr3bpVectorField μ Y 3 = _
      simp [cr3bpVectorField_apply, cr3bpPotentialDx, div_eq_mul_inv]
      ring
    · ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
        sub_apply, add_apply, smul_apply, smul_eq_mul, coordCLM]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, cr3bpJacobian_apply, Fin.isValue,
        cr3bpUxx, cr3bpUxy, cr3bpUxz]
      norm_num
      ring
  · have ht1 := (h1.const_mul (1 - μ)).mul hinv₁
    have ht2 := (h1.const_mul μ).mul hinv₂
    have hcomp := (((h3.const_mul (-2)).add h1).sub ht1).sub ht2
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y ↦ ?_)).congr_fderiv ?_
    · change cr3bpVectorField μ Y 4 = _
      simp [cr3bpVectorField_apply, cr3bpPotentialDy, div_eq_mul_inv]
      ring
    · ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
        sub_apply, add_apply, smul_apply, smul_eq_mul, coordCLM]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, cr3bpJacobian_apply, Fin.isValue,
        cr3bpUxy, cr3bpUyy, cr3bpUyz]
      norm_num
      ring
  · have ht1 := (h2.const_mul (-(1 - μ))).mul hinv₁
    have ht2 := (h2.const_mul μ).mul hinv₂
    have hcomp := ht1.sub ht2
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y ↦ ?_)).congr_fderiv ?_
    · change cr3bpVectorField μ Y 5 = _
      simp [cr3bpVectorField_apply, cr3bpPotentialDz, div_eq_mul_inv]
    · ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
        sub_apply, add_apply, smul_apply, smul_eq_mul, coordCLM]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, cr3bpJacobian_apply, Fin.isValue,
        cr3bpUxz, cr3bpUyz, cr3bpUzz]
      norm_num
      ring

end CR3BP

/-! ### 2. Autonomous Periodic-Orbit Tangent Monodromy `+1`-Eigenvector Theorem -/

section AutonomousTangent

/-- **Variational equation along an autonomous trajectory**: if `X'(τ) = F(X(τ))` and `F` has
Fréchet derivative `DF(X(τ))` at `X(τ)`, then `V(τ) = F(X(τ))` solves `V'(τ) = DF(X(τ)) *ᵥ V(τ)`. -/
theorem hasDerivAt_autonomous_tangent {n : Type*} [Fintype n]
    {F : (n → ℝ) → (n → ℝ)} {DF : (n → ℝ) → Matrix n n ℝ} {X : ℝ → n → ℝ}
    (hX : ∀ τ, HasDerivAt X (F (X τ)) τ)
    (hF : ∀ τ, HasFDerivAt F ((DF (X τ)).mulVecLin.toContinuousLinearMap) (X τ)) (τ : ℝ) :
    HasDerivAt (fun s ↦ F (X s)) (DF (X τ) *ᵥ F (X τ)) τ := by
  simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
    using (hF τ).comp_hasDerivAt τ (hX τ)

/-- **Periodic-orbit tangent monodromy `+1`-eigenvector theorem**: along any `T`-periodic `C¹`
autonomous periodic orbit `X'(τ) = F(X(τ))`, the state rate `F(X(τ₀))` at any basepoint `τ₀` is
a `+1`-eigenvector of the monodromy matrix `TauCeti.monodromyOp (fun τ ↦ DF (X τ)) T τ₀`. -/
theorem monodromyOp_mulVec_tangent_eq {n : Type*} [Fintype n] [DecidableEq n]
    {F : (n → ℝ) → (n → ℝ)} {DF : (n → ℝ) → Matrix n n ℝ} {X : ℝ → n → ℝ} {T : ℝ}
    (hper : Function.Periodic X T)
    (hX : ∀ τ, HasDerivAt X (F (X τ)) τ)
    (hF : ∀ τ, HasFDerivAt F ((DF (X τ)).mulVecLin.toContinuousLinearMap) (X τ))
    (hDF : Continuous fun τ ↦ DF (X τ)) (τ₀ : ℝ) :
    TauCeti.monodromyOp (fun τ ↦ DF (X τ)) T τ₀ *ᵥ F (X τ₀) = F (X τ₀) := by
  let A : ℝ → Matrix n n ℝ := fun τ ↦ DF (X τ)
  let V : ℝ → n → ℝ := fun τ ↦ F (X τ)
  let L₀ : Matrix n n ℝ →ₗ[ℝ] ((n → ℝ) →L[ℝ] (n → ℝ)) :=
    { toFun := fun M ↦ M.mulVecLin.toContinuousLinearMap
      map_add' := fun M₁ M₂ ↦ by ext v i; simp
      map_smul' := fun r M ↦ by ext v i; simp }
  let L : Matrix n n ℝ →L[ℝ] ((n → ℝ) →L[ℝ] (n → ℝ)) := L₀.toContinuousLinearMap
  have hM : Continuous fun s ↦ L (A s) := L.continuous.comp hDF
  have hV_deriv : ∀ τ, HasDerivAt V (L (A τ) (V τ)) τ := fun τ ↦ by
    simpa [L, L₀, A, V] using hasDerivAt_autonomous_tangent hX hF τ
  have hP_deriv : ∀ τ,
      HasDerivAt (fun s ↦ TauCeti.linearPropagator A s τ₀ *ᵥ V τ₀)
        (L (A τ) (TauCeti.linearPropagator A τ τ₀ *ᵥ V τ₀)) τ := fun τ ↦ by
    let ev : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
      ((Matrix.mulVecBilin ℝ ℝ).flip (V τ₀)).toContinuousLinearMap
    have hprop := ev.hasFDerivAt.comp_hasDerivAt τ
      (TauCeti.hasDerivAt_linearPropagator_left hDF τ τ₀)
    refine hprop.congr_deriv ?_
    simp [ev, L, L₀, Matrix.mulVec_mulVec]
    rfl
  have h_eq : V = fun s ↦ TauCeti.linearPropagator A s τ₀ *ᵥ V τ₀ :=
    hM.eq_of_hasDerivAt_clm_apply hV_deriv hP_deriv (t₀ := τ₀)
      (by rw [TauCeti.linearPropagator_self hDF τ₀, Matrix.one_mulVec])
  have hT : V (τ₀ + T) = TauCeti.linearPropagator A (τ₀ + T) τ₀ *ᵥ V τ₀ :=
    congrFun h_eq (τ₀ + T)
  have hperV : V (τ₀ + T) = V τ₀ := by simp [V, hper τ₀]
  rw [TauCeti.monodromyOp_def]
  exact (hperV ▸ hT).symm

private lemma continuous_cr3bpJacobian_comp {μ : ℝ} {X : ℝ → Fin 6 → ℝ}
    (hX : Continuous X)
    (hr₁ : ∀ τ, 0 < cr3bpPrimaryDist₁ μ (X τ 0) (X τ 1) (X τ 2))
    (hr₂ : ∀ τ, 0 < cr3bpPrimaryDist₂ μ (X τ 0) (X τ 1) (X τ 2)) :
    Continuous fun τ ↦ cr3bpJacobian μ (X τ) := by
  have hx0 : Continuous fun τ ↦ X τ 0 := (continuous_apply 0).comp hX
  have hx1 : Continuous fun τ ↦ X τ 1 := (continuous_apply 1).comp hX
  have hx2 : Continuous fun τ ↦ X τ 2 := (continuous_apply 2).comp hX
  have hc₁ : Continuous fun τ ↦ cr3bpPrimaryDist₁ μ (X τ 0) (X τ 1) (X τ 2) :=
    Real.continuous_sqrt.comp ((((hx0.add continuous_const).pow 2).add (hx1.pow 2)).add
      (hx2.pow 2))
  have hc₂ : Continuous fun τ ↦ cr3bpPrimaryDist₂ μ (X τ 0) (X τ 1) (X τ 2) :=
    Real.continuous_sqrt.comp ((((hx0.sub continuous_const).pow 2).add (hx1.pow 2)).add
      (hx2.pow 2))
  have h1_3 : ∀ τ, cr3bpPrimaryDist₁ μ (X τ 0) (X τ 1) (X τ 2) ^ 3 ≠ 0 := fun τ ↦
    pow_ne_zero 3 (hr₁ τ).ne'
  have h2_3 : ∀ τ, cr3bpPrimaryDist₂ μ (X τ 0) (X τ 1) (X τ 2) ^ 3 ≠ 0 := fun τ ↦
    pow_ne_zero 3 (hr₂ τ).ne'
  have h1_5 : ∀ τ, cr3bpPrimaryDist₁ μ (X τ 0) (X τ 1) (X τ 2) ^ 5 ≠ 0 := fun τ ↦
    pow_ne_zero 5 (hr₁ τ).ne'
  have h2_5 : ∀ τ, cr3bpPrimaryDist₂ μ (X τ 0) (X τ 1) (X τ 2) ^ 5 ≠ 0 := fun τ ↦
    pow_ne_zero 5 (hr₂ τ).ne'
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [cr3bpJacobian_apply, cr3bpUxx, cr3bpUyy, cr3bpUzz, cr3bpUxy, cr3bpUxz, cr3bpUyz,
      Fin.isValue, and_self, and_false, false_and, ↓reduceIte,
      Nat.reduceEqDiff, zero_ne_one, one_ne_zero]
  all_goals first
    | exact continuous_const
    | exact (((continuous_const.sub (continuous_const.div (hc₁.pow 3) h1_3)).sub
        (continuous_const.div (hc₂.pow 3) h2_3)).add
        ((continuous_const.mul ((hx0.add continuous_const).pow 2)).div (hc₁.pow 5) h1_5)).add
        ((continuous_const.mul ((hx0.sub continuous_const).pow 2)).div (hc₂.pow 5) h2_5)
    | exact (((continuous_const.sub (continuous_const.div (hc₁.pow 3) h1_3)).sub
        (continuous_const.div (hc₂.pow 3) h2_3)).add
        ((continuous_const.mul (hx1.pow 2)).div (hc₁.pow 5) h1_5)).add
        ((continuous_const.mul (hx1.pow 2)).div (hc₂.pow 5) h2_5)
    | exact (((continuous_const.neg.div (hc₁.pow 3) h1_3).sub
        (continuous_const.div (hc₂.pow 3) h2_3)).add
        ((continuous_const.mul (hx2.pow 2)).div (hc₁.pow 5) h1_5)).add
        ((continuous_const.mul (hx2.pow 2)).div (hc₂.pow 5) h2_5)
    | exact (((continuous_const.mul (hx0.add continuous_const)).mul hx1).div (hc₁.pow 5) h1_5).add
        (((continuous_const.mul (hx0.sub continuous_const)).mul hx1).div (hc₂.pow 5) h2_5)
    | exact (((continuous_const.mul (hx0.add continuous_const)).mul hx2).div (hc₁.pow 5) h1_5).add
        (((continuous_const.mul (hx0.sub continuous_const)).mul hx2).div (hc₂.pow 5) h2_5)
    | exact (((continuous_const.mul hx1).mul hx2).div (hc₁.pow 5) h1_5).add
        (((continuous_const.mul hx1).mul hx2).div (hc₂.pow 5) h2_5)

/-- **CR3BP tangent monodromy `+1`-eigenvector theorem**: along any collision-free `T`-periodic
CR3BP orbit `X`, the velocity/acceleration tangent vector `cr3bpVectorField μ (X τ₀)` is a
`+1`-eigenvector of `TauCeti.monodromyOp (fun τ ↦ cr3bpJacobian μ (X τ)) T τ₀`. -/
theorem cr3bp_monodromyOp_mulVec_tangent_eq {μ : ℝ} {X : ℝ → Fin 6 → ℝ} {T : ℝ}
    (hper : Function.Periodic X T)
    (hX : ∀ τ, HasDerivAt X (cr3bpVectorField μ (X τ)) τ)
    (hr₁ : ∀ τ, 0 < cr3bpPrimaryDist₁ μ (X τ 0) (X τ 1) (X τ 2))
    (hr₂ : ∀ τ, 0 < cr3bpPrimaryDist₂ μ (X τ 0) (X τ 1) (X τ 2)) (τ₀ : ℝ) :
    TauCeti.monodromyOp (fun τ ↦ cr3bpJacobian μ (X τ)) T τ₀ *ᵥ
        cr3bpVectorField μ (X τ₀) = cr3bpVectorField μ (X τ₀) :=
  monodromyOp_mulVec_tangent_eq hper hX (fun τ ↦ hasFDerivAt_cr3bpVectorField (hr₁ τ) (hr₂ τ))
    (continuous_cr3bpJacobian_comp
      (continuous_iff_continuousAt.mpr fun τ ↦ (hX τ).differentiableAt.continuousAt) hr₁ hr₂) τ₀

end AutonomousTangent

/-! ### 3. Symplectic Invariance and Repeated `+1` Eigenvalue of the CR3BP Monodromy Matrix -/

section SymplecticStructure

/-- Symplectic form matrix `J_CR3BP = [[-Ω, I₃], [-I₃, 0]]` in CR3BP `(x, y, z, vx, vy, vz)`
velocity coordinates, obtained by pulling back the canonical symplectic form via
`p = v - (1/2) Ω r` where `Ω = [[0, 2, 0], [-2, 0, 0], [0, 0, 0]]`. -/
def cr3bpSymplecticMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 1 then -2
    else if i.1 = 0 ∧ j.1 = 3 then 1
    else if i.1 = 1 ∧ j.1 = 0 then 2
    else if i.1 = 1 ∧ j.1 = 4 then 1
    else if i.1 = 2 ∧ j.1 = 5 then 1
    else if i.1 = 3 ∧ j.1 = 0 then -1
    else if i.1 = 4 ∧ j.1 = 1 then -1
    else if i.1 = 5 ∧ j.1 = 2 then -1
    else 0

/-- Entrywise evaluation of `cr3bpSymplecticMatrix`. -/
@[simp, grind =] theorem cr3bpSymplecticMatrix_apply (i j : Fin 6) :
    cr3bpSymplecticMatrix i j =
      if i.1 = 0 ∧ j.1 = 1 then -2
      else if i.1 = 0 ∧ j.1 = 3 then 1
      else if i.1 = 1 ∧ j.1 = 0 then 2
      else if i.1 = 1 ∧ j.1 = 4 then 1
      else if i.1 = 2 ∧ j.1 = 5 then 1
      else if i.1 = 3 ∧ j.1 = 0 then -1
      else if i.1 = 4 ∧ j.1 = 1 then -1
      else if i.1 = 5 ∧ j.1 = 2 then -1
      else 0 := by rfl

/-- Explicit inverse `[[0, -I₃], [I₃, -Ω]]` of `cr3bpSymplecticMatrix`. -/
def cr3bpSymplecticMatrixInv : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 3 then -1
    else if i.1 = 1 ∧ j.1 = 4 then -1
    else if i.1 = 2 ∧ j.1 = 5 then -1
    else if i.1 = 3 ∧ j.1 = 0 then 1
    else if i.1 = 3 ∧ j.1 = 4 then -2
    else if i.1 = 4 ∧ j.1 = 1 then 1
    else if i.1 = 4 ∧ j.1 = 3 then 2
    else if i.1 = 5 ∧ j.1 = 2 then 1
    else 0

/-- Entrywise evaluation of `cr3bpSymplecticMatrixInv`. -/
@[simp, grind =] theorem cr3bpSymplecticMatrixInv_apply (i j : Fin 6) :
    cr3bpSymplecticMatrixInv i j =
      if i.1 = 0 ∧ j.1 = 3 then -1
      else if i.1 = 1 ∧ j.1 = 4 then -1
      else if i.1 = 2 ∧ j.1 = 5 then -1
      else if i.1 = 3 ∧ j.1 = 0 then 1
      else if i.1 = 3 ∧ j.1 = 4 then -2
      else if i.1 = 4 ∧ j.1 = 1 then 1
      else if i.1 = 4 ∧ j.1 = 3 then 2
      else if i.1 = 5 ∧ j.1 = 2 then 1
      else 0 := by rfl

/-- `cr3bpSymplecticMatrix` is skew-symmetric: `Jᵀ = -J`. -/
theorem cr3bpSymplecticMatrix_transpose :
    cr3bpSymplecticMatrixᵀ = -cr3bpSymplecticMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Right inverse identity for `cr3bpSymplecticMatrix`. -/
theorem cr3bpSymplecticMatrix_mul_inv :
    cr3bpSymplecticMatrix * cr3bpSymplecticMatrixInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_six, cr3bpSymplecticMatrix_apply,
      cr3bpSymplecticMatrixInv_apply]

/-- Left inverse identity for `cr3bpSymplecticMatrix`. -/
theorem cr3bpSymplecticMatrixInv_mul :
    cr3bpSymplecticMatrixInv * cr3bpSymplecticMatrix = 1 :=
  mul_eq_one_comm.mp cr3bpSymplecticMatrix_mul_inv

/-- `cr3bpSymplecticMatrix` is invertible (`IsUnit`). -/
theorem isUnit_cr3bpSymplecticMatrix : IsUnit cr3bpSymplecticMatrix :=
  ⟨⟨cr3bpSymplecticMatrix, cr3bpSymplecticMatrixInv,
    cr3bpSymplecticMatrix_mul_inv, cr3bpSymplecticMatrixInv_mul⟩, rfl⟩

/-- **Hamiltonian skew-symmetry of the CR3BP Jacobian**:
`DF(X)ᵀ * J + J * DF(X) = 0` for all `μ` and all `X : Fin 6 → ℝ`. -/
theorem cr3bpJacobian_hamiltonian_skew (μ : ℝ) (X : Fin 6 → ℝ) :
    (cr3bpJacobian μ X)ᵀ * cr3bpSymplecticMatrix +
      cr3bpSymplecticMatrix * cr3bpJacobian μ X = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_six, cr3bpJacobian_apply,
      cr3bpSymplecticMatrix_apply]

private lemma hasDerivAt_matrix_mul_gen {n : Type*} [Fintype n]
    {M N : ℝ → Matrix n n ℝ} {dM dN : Matrix n n ℝ} {τ : ℝ}
    (hM : HasDerivAt M dM τ) (hN : HasDerivAt N dN τ) :
    HasDerivAt (fun s ↦ M s * N s) (dM * N τ + M τ * dN) τ :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ by
    simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using
      HasDerivAt.fun_sum fun k _ ↦
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) k).fun_mul
          (hasDerivAt_pi.mp (hasDerivAt_pi.mp hN k) j)

/-- **Symplectic invariance of the linear propagator**: if `A : ℝ → Matrix n n ℝ` is continuous
and infinitesimally `J`-symplectic (`(A τ)ᵀ * J + J * A τ = 0` for all `τ`), then
`(Φ τ τ₀)ᵀ * J * Φ τ τ₀ = J` for all `τ, τ₀`. -/
theorem linearPropagator_symplectic {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {J : Matrix n n ℝ}
    (hJ : ∀ τ, (A τ)ᵀ * J + J * A τ = 0) (τ τ₀ : ℝ) :
    (TauCeti.linearPropagator A τ τ₀)ᵀ * J * TauCeti.linearPropagator A τ τ₀ = J := by
  let Φ : ℝ → Matrix n n ℝ := fun s ↦ TauCeti.linearPropagator A s τ₀
  let g : ℝ → Matrix n n ℝ := fun s ↦ (Φ s)ᵀ * J * Φ s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hΦ : HasDerivAt Φ (A s * Φ s) s :=
      TauCeti.hasDerivAt_linearPropagator_left hA s τ₀
    have hΦt : HasDerivAt (fun u ↦ (Φ u)ᵀ) (A s * Φ s)ᵀ s :=
      hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
        hasDerivAt_pi.mp (hasDerivAt_pi.mp hΦ j) i
    have hconstJ : HasDerivAt (fun _ : ℝ ↦ J) 0 s :=
      hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hasDerivAt_const s _
    have hleft := hasDerivAt_matrix_mul_gen hΦt hconstJ
    refine (hasDerivAt_matrix_mul_gen hleft hΦ).congr_deriv ?_
    calc
      ((A s * Φ s)ᵀ * J + (Φ s)ᵀ * 0) * Φ s + (Φ s)ᵀ * J * (A s * Φ s)
          = ((Φ s)ᵀ * (A s)ᵀ * J) * Φ s + (Φ s)ᵀ * J * A s * Φ s := by
            rw [Matrix.mul_zero, add_zero, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (Φ s)ᵀ * ((A s)ᵀ * J + J * A s) * Φ s := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hJ s, Matrix.mul_zero, Matrix.zero_mul]
  have hconst : g τ = g τ₀ :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) τ τ₀
  have hg0 : g τ₀ = J := by
    simp only [g, Φ, TauCeti.linearPropagator_self hA τ₀, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one]
  exact hconst.trans hg0

/-- **Symplectic invariance of the monodromy matrix** for any continuous infinitesimally
`J`-symplectic periodic system. -/
theorem monodromyOp_symplectic {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {J : Matrix n n ℝ}
    (hJ : ∀ τ, (A τ)ᵀ * J + J * A τ = 0) (T τ₀ : ℝ) :
    (TauCeti.monodromyOp A T τ₀)ᵀ * J * TauCeti.monodromyOp A T τ₀ = J := by
  rw [TauCeti.monodromyOp_def]
  exact linearPropagator_symplectic hA hJ (τ₀ + T) τ₀

/-- **Symplectic invariance of the CR3BP monodromy matrix**:
`Mᵀ * cr3bpSymplecticMatrix * M = cr3bpSymplecticMatrix` along any continuous CR3BP
trajectory `X`. -/
theorem cr3bp_monodromyOp_symplectic {μ : ℝ} {X : ℝ → Fin 6 → ℝ}
    (hJ : Continuous fun τ ↦ cr3bpJacobian μ (X τ)) (T τ₀ : ℝ) :
    (TauCeti.monodromyOp (fun τ ↦ cr3bpJacobian μ (X τ)) T τ₀)ᵀ * cr3bpSymplecticMatrix *
        TauCeti.monodromyOp (fun τ ↦ cr3bpJacobian μ (X τ)) T τ₀ =
      cr3bpSymplecticMatrix :=
  monodromyOp_symplectic hJ (fun τ ↦ cr3bpJacobian_hamiltonian_skew μ (X τ)) T τ₀

/-- **Palindromic characteristic polynomial identity** for any `m × m` real matrix `M` of even
dimension `m` preserving an invertible matrix `J` (`Mᵀ J M = J`) with `M.det = 1`:
`M.charpoly.eval t = t ^ m * M.charpoly.eval t⁻¹` for every `t ≠ 0`. -/
theorem symplectic_charpoly_eval_inv {m : ℕ} (hm : Even m) {M J : Matrix (Fin m) (Fin m) ℝ}
    (hJ : IsUnit J) (hSymp : Mᵀ * J * M = J) (hdet : M.det = 1) {t : ℝ} (ht : t ≠ 0) :
    M.charpoly.eval t = t ^ m * M.charpoly.eval t⁻¹ := by
  have hJ_det : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ
  have hM_det : IsUnit M.det := by rw [hdet]; exact isUnit_one
  have hJJinv : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJ_det
  have hMM_inv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_det
  have hMinv_eq : M⁻¹ = J⁻¹ * Mᵀ * J := by
    refine Matrix.inv_eq_left_inv ?_
    calc
      J⁻¹ * Mᵀ * J * M = J⁻¹ * (Mᵀ * J * M) := by simp only [Matrix.mul_assoc]
      _ = J⁻¹ * J := by rw [hSymp]
      _ = 1 := hJJinv
  have hsc : ∀ c : ℝ, Matrix.scalar (Fin m) c = c • (1 : Matrix (Fin m) (Fin m) ℝ) := fun c ↦ by
    ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  have hscalar_conj : J⁻¹ * (Matrix.scalar (Fin m) t - Mᵀ) * J =
      Matrix.scalar (Fin m) t - M⁻¹ := by
    rw [hsc t, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hJJinv, ← hMinv_eq]
  have hfactor : Matrix.scalar (Fin m) t - M⁻¹ =
      (-t) • M⁻¹ * (Matrix.scalar (Fin m) t⁻¹ - M) := by
    rw [hsc t, hsc t⁻¹]
    symm
    rw [Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul,
      hMM_inv, neg_mul, mul_inv_cancel₀ ht, neg_smul, one_smul, neg_smul, sub_neg_eq_add,
      add_comm, ← sub_eq_add_neg]
  have hJ_det_inv : J⁻¹.det * J.det = 1 := by
    rw [← Matrix.det_mul, hJJinv, Matrix.det_one]
  have hMinv_det : M⁻¹.det = 1 := by
    rw [Matrix.det_nonsing_inv, hdet, Ring.inverse_one]
  have hneg_pow : (-t) ^ m = t ^ m := by
    obtain ⟨k, rfl⟩ := hm
    rw [← two_mul, pow_mul, neg_sq, ← pow_mul]
  calc
    M.charpoly.eval t
        = (Matrix.scalar (Fin m) t - M).det := Matrix.eval_charpoly M t
    _ = ((Matrix.scalar (Fin m) t - M)ᵀ).det := (Matrix.det_transpose _).symm
    _ = (Matrix.scalar (Fin m) t - Mᵀ).det := by
          rw [Matrix.transpose_sub, hsc t, Matrix.transpose_smul, Matrix.transpose_one]
    _ = (J⁻¹ * (Matrix.scalar (Fin m) t - Mᵀ) * J).det := by
          rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hJ_det_inv, one_mul]
    _ = (Matrix.scalar (Fin m) t - M⁻¹).det := by rw [hscalar_conj]
    _ = ((-t) • M⁻¹ * (Matrix.scalar (Fin m) t⁻¹ - M)).det := by rw [hfactor]
    _ = ((-t) ^ m * M⁻¹.det) * (Matrix.scalar (Fin m) t⁻¹ - M).det := by
          rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin]
    _ = t ^ m * M.charpoly.eval t⁻¹ := by
          rw [hneg_pow, hMinv_det, mul_one, ← Matrix.eval_charpoly]

/-- **Even-dimensional symplectic root multiplicity at `+1`**: for any `M` satisfying the
palindromic symplectic identity with `M.det = 1` in even dimension `m`, if `+1` is a root of
`M.charpoly`, then its algebraic multiplicity is at least `2`. -/
theorem symplectic_one_lt_rootMultiplicity {m : ℕ} (hm : Even m) {M J : Matrix (Fin m) (Fin m) ℝ}
    (hJ : IsUnit J) (hSymp : Mᵀ * J * M = J) (hdet : M.det = 1) (hroot : M.charpoly.IsRoot 1) :
    2 ≤ M.charpoly.rootMultiplicity 1 := by
  let f : ℝ → ℝ := fun t ↦ M.charpoly.eval t
  let g : ℝ → ℝ := fun t ↦ t ^ m * M.charpoly.eval t⁻¹
  have hfg : f =ᶠ[𝓝 (1 : ℝ)] g := by
    refine Filter.eventually_of_mem
      (Ioo_mem_nhds (a := (0 : ℝ)) (b := 2) (by norm_num) (by norm_num)) fun t ht ↦ ?_
    exact symplectic_charpoly_eval_inv hm hJ hSymp hdet (by linarith [ht.1])
  have hf : HasDerivAt f (M.charpoly.derivative.eval 1) 1 := M.charpoly.hasDerivAt 1
  have hg_pow : HasDerivAt (fun t : ℝ ↦ t ^ m) (↑m * (1 : ℝ) ^ (m - 1)) 1 := hasDerivAt_pow m 1
  have hg_inv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-((1 : ℝ) ^ 2)⁻¹) 1 := hasDerivAt_inv one_ne_zero
  have hg_comp : HasDerivAt (fun t : ℝ ↦ M.charpoly.eval t⁻¹)
      (M.charpoly.derivative.eval 1 * (-((1 : ℝ) ^ 2)⁻¹)) 1 := by
    simpa only [Function.comp_def, inv_one] using
      (M.charpoly.hasDerivAt (1 : ℝ)⁻¹).comp 1 hg_inv
  have hg : HasDerivAt g
      (↑m * (1 : ℝ) ^ (m - 1) * M.charpoly.eval 1⁻¹ +
        (1 : ℝ) ^ m * (M.charpoly.derivative.eval 1 * (-((1 : ℝ) ^ 2)⁻¹))) 1 :=
    hg_pow.mul hg_comp
  have huniq : M.charpoly.derivative.eval 1 =
      ↑m * (1 : ℝ) ^ (m - 1) * M.charpoly.eval 1⁻¹ +
        (1 : ℝ) ^ m * (M.charpoly.derivative.eval 1 * (-((1 : ℝ) ^ 2)⁻¹)) :=
    (hf.congr_of_eventuallyEq hfg.symm).unique hg
  rw [inv_one, hroot.eq_zero] at huniq
  simp only [one_pow, mul_zero, zero_add, one_mul, inv_one, mul_neg, mul_one] at huniq
  have hderiv_root : M.charpoly.derivative.IsRoot 1 := by
    rw [Polynomial.IsRoot]; linarith
  have hlt : 1 < M.charpoly.rootMultiplicity 1 :=
    (Polynomial.one_lt_rootMultiplicity_iff_isRoot (Matrix.charpoly_monic M).ne_zero).mpr
      ⟨hroot, hderiv_root⟩
  omega

/-- **Repeated `+1` eigenvalue of the CR3BP monodromy matrix (Section 2.3)**: along any
collision-free non-equilibrium `T`-periodic CR3BP orbit `X` (`cr3bpVectorField μ (X τ₀) ≠ 0`),
the Floquet multiplier `+1` has algebraic multiplicity at least `2` in the characteristic
polynomial of `TauCeti.monodromyOp (fun τ ↦ cr3bpJacobian μ (X τ)) T τ₀`. -/
theorem cr3bp_monodromyOp_rootMultiplicity_one_ge_two {μ : ℝ} {X : ℝ → Fin 6 → ℝ} {T : ℝ}
    (hper : Function.Periodic X T)
    (hX : ∀ τ, HasDerivAt X (cr3bpVectorField μ (X τ)) τ)
    (hr₁ : ∀ τ, 0 < cr3bpPrimaryDist₁ μ (X τ 0) (X τ 1) (X τ 2))
    (hr₂ : ∀ τ, 0 < cr3bpPrimaryDist₂ μ (X τ 0) (X τ 1) (X τ 2)) {τ₀ : ℝ}
    (hne : cr3bpVectorField μ (X τ₀) ≠ 0) :
    2 ≤ (TauCeti.monodromyOp (fun τ ↦ cr3bpJacobian μ (X τ)) T τ₀).charpoly.rootMultiplicity 1 := by
  let A : ℝ → Matrix (Fin 6) (Fin 6) ℝ := fun τ ↦ cr3bpJacobian μ (X τ)
  let M : Matrix (Fin 6) (Fin 6) ℝ := TauCeti.monodromyOp A T τ₀
  let v : Fin 6 → ℝ := cr3bpVectorField μ (X τ₀)
  have hJ : Continuous A :=
    continuous_cr3bpJacobian_comp
      (continuous_iff_continuousAt.mpr fun τ ↦ (hX τ).differentiableAt.continuousAt) hr₁ hr₂
  have hMv : M *ᵥ v = v := cr3bp_monodromyOp_mulVec_tangent_eq hper hX hr₁ hr₂ τ₀
  have hker : (Matrix.scalar (Fin 6) 1 - M) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, hMv, Matrix.scalar_apply]
    have hdiag : Matrix.diagonal (fun _ : Fin 6 ↦ (1 : ℝ)) = 1 := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hdiag, Matrix.one_mulVec, sub_self]
  have hroot : M.charpoly.IsRoot 1 := by
    rw [Polynomial.IsRoot, Matrix.eval_charpoly]
    by_contra hdet_ne
    have hunit : IsUnit (Matrix.scalar (Fin 6) 1 - M).det := Ne.isUnit hdet_ne
    have hv0 : v = 0 := by
      calc
        v = ((Matrix.scalar (Fin 6) 1 - M)⁻¹ * (Matrix.scalar (Fin 6) 1 - M)) *ᵥ v := by
              rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
        _ = (Matrix.scalar (Fin 6) 1 - M)⁻¹ *ᵥ ((Matrix.scalar (Fin 6) 1 - M) *ᵥ v) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hker, Matrix.mulVec_zero]
    exact hne hv0
  have hAper : Function.Periodic A T := fun τ ↦ by simp [A, hper τ]
  have hdet : M.det = 1 := by
    have hd := TauCeti.det_monodromyOp_eq_exp_integral_trace hJ hAper τ₀
    simp only [A, trace_cr3bpJacobian, intervalIntegral.integral_zero, Real.exp_zero] at hd
    exact hd
  exact symplectic_one_lt_rootMultiplicity ⟨3, rfl⟩ isUnit_cr3bpSymplecticMatrix
    (cr3bp_monodromyOp_symplectic hJ T τ₀) hdet hroot

end SymplecticStructure

/-! ### 4. Concrete Collision-Free CR3BP Witnesses -/

section Witness

/-- Concrete collision-free CR3BP point witness at `μ = 1 / 10`, `X = (0, 1, 0, 0, 0, 0)` where
`r₁ > 0`, `r₂ > 0`, `(cr3bpJacobian μ X).trace = 0`, `cr3bpVectorField` has exact Fréchet
derivative `cr3bpJacobian μ X`, and `cr3bpJacobian μ X` is infinitesimally symplectic with
respect to `cr3bpSymplecticMatrix`. -/
theorem cr3bp_collisionFree_witness :
    let μ : ℝ := 1 / 10
    let X : Fin 6 → ℝ := ![0, 1, 0, 0, 0, 0]
    0 < cr3bpPrimaryDist₁ μ (X 0) (X 1) (X 2) ∧
      0 < cr3bpPrimaryDist₂ μ (X 0) (X 1) (X 2) ∧
      (cr3bpJacobian μ X).trace = 0 ∧
      HasFDerivAt (cr3bpVectorField μ)
        ((cr3bpJacobian μ X).mulVecLin.toContinuousLinearMap) X ∧
      IsUnit cr3bpSymplecticMatrix ∧
      (cr3bpJacobian μ X)ᵀ * cr3bpSymplecticMatrix +
        cr3bpSymplecticMatrix * cr3bpJacobian μ X = 0 := by
  intro μ X
  have hr₁ : 0 < cr3bpPrimaryDist₁ μ (X 0) (X 1) (X 2) := by
    rw [cr3bpPrimaryDist₁_def]; exact Real.sqrt_pos.mpr (by simp [X, μ]; norm_num)
  have hr₂ : 0 < cr3bpPrimaryDist₂ μ (X 0) (X 1) (X 2) := by
    rw [cr3bpPrimaryDist₂_def]; exact Real.sqrt_pos.mpr (by simp [X, μ]; norm_num)
  exact ⟨hr₁, hr₂, trace_cr3bpJacobian μ X, hasFDerivAt_cr3bpVectorField hr₁ hr₂,
    isUnit_cr3bpSymplecticMatrix, cr3bpJacobian_hamiltonian_skew μ X⟩

/-- **Concrete periodic collision-free non-equilibrium CR3BP orbit witness**: at `μ = 0`,
circular synodic orbit
`X(τ) = (4 cos(-7τ/8), 4 sin(-7τ/8), 0, (7/2) sin(-7τ/8), -(7/2) cos(-7τ/8), 0)`
of period `T = 16π / 7` stays strictly away from both primaries (`r₁(τ) = 4 > 0`, `r₂(τ) ≥ 3 > 0`),
satisfies `X'(τ) = cr3bpVectorField 0 (X τ)` with `cr3bpVectorField 0 (X 0) ≠ 0`, and instantiates
both `cr3bp_monodromyOp_mulVec_tangent_eq` and `cr3bp_monodromyOp_rootMultiplicity_one_ge_two`. -/
theorem cr3bp_periodicOrbit_witness :
    let μ : ℝ := 0
    let T : ℝ := 16 * Real.pi / 7
    let X : ℝ → Fin 6 → ℝ := fun τ ↦
      ![4 * Real.cos (-7 / 8 * τ), 4 * Real.sin (-7 / 8 * τ), 0,
        7 / 2 * Real.sin (-7 / 8 * τ), -7 / 2 * Real.cos (-7 / 8 * τ), 0]
    Function.Periodic X T ∧
      (∀ τ, HasDerivAt X (cr3bpVectorField μ (X τ)) τ) ∧
      (∀ τ, 0 < cr3bpPrimaryDist₁ μ (X τ 0) (X τ 1) (X τ 2)) ∧
      (∀ τ, 0 < cr3bpPrimaryDist₂ μ (X τ 0) (X τ 1) (X τ 2)) ∧
      cr3bpVectorField μ (X 0) ≠ 0 ∧
      TauCeti.monodromyOp (fun τ ↦ cr3bpJacobian μ (X τ)) T 0 *ᵥ
        cr3bpVectorField μ (X 0) = cr3bpVectorField μ (X 0) ∧
      2 ≤ (TauCeti.monodromyOp (fun τ ↦ cr3bpJacobian μ (X τ)) T 0).charpoly.rootMultiplicity
        1 := by
  intro μ T X
  have hper : Function.Periodic X T := fun τ ↦ by
    have hang : -7 / 8 * (τ + T) = -7 / 8 * τ - 2 * Real.pi := by dsimp [T]; ring
    ext i
    fin_cases i <;> simp [X, hang, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  have hr₁_eq : ∀ τ, cr3bpPrimaryDist₁ μ (X τ 0) (X τ 1) (X τ 2) = 4 := fun τ ↦ by
    rw [cr3bpPrimaryDist₁_def]
    have hsq : (X τ 0 + μ) ^ 2 + (X τ 1) ^ 2 + (X τ 2) ^ 2 = 4 ^ 2 := by
      simp [X, μ]
      linear_combination 16 * Real.cos_sq_add_sin_sq (-7 / 8 * τ)
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hr₁ : ∀ τ, 0 < cr3bpPrimaryDist₁ μ (X τ 0) (X τ 1) (X τ 2) := fun τ ↦ by
    rw [hr₁_eq τ]; norm_num
  have hr₂ : ∀ τ, 0 < cr3bpPrimaryDist₂ μ (X τ 0) (X τ 1) (X τ 2) := fun τ ↦ by
    rw [cr3bpPrimaryDist₂_def]
    refine Real.sqrt_pos.mpr ?_
    have hcos : Real.cos (-7 / 8 * τ) ≤ 1 := Real.cos_le_one _
    have hsq : (X τ 0 - (1 - μ)) ^ 2 + (X τ 1) ^ 2 + (X τ 2) ^ 2 =
        17 - 8 * Real.cos (-7 / 8 * τ) := by
      simp [X, μ]
      linear_combination 16 * Real.cos_sq_add_sin_sq (-7 / 8 * τ)
    rw [hsq]; linarith
  have hX : ∀ τ, HasDerivAt X (cr3bpVectorField μ (X τ)) τ := fun τ ↦ by
    have hang : HasDerivAt (fun s : ℝ ↦ -7 / 8 * s) (-7 / 8) τ := by
      simpa using (hasDerivAt_id τ).const_mul (-7 / 8 : ℝ)
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (-7 / 8 * s))
        (-Real.sin (-7 / 8 * τ) * (-7 / 8)) τ := (Real.hasDerivAt_cos _).comp τ hang
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (-7 / 8 * s))
        (Real.cos (-7 / 8 * τ) * (-7 / 8)) τ := (Real.hasDerivAt_sin _).comp τ hang
    have hr1_val : cr3bpPrimaryDist₁ 0 (4 * Real.cos (-7 / 8 * τ))
        (4 * Real.sin (-7 / 8 * τ)) 0 = 4 := by simpa [X, μ] using hr₁_eq τ
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · refine (hcos.const_mul 4).congr_deriv ?_
      simp [X, cr3bpVectorField_apply]; ring
    · refine (hsin.const_mul 4).congr_deriv ?_
      simp [X, cr3bpVectorField_apply]; ring
    · exact (hasDerivAt_const τ (0 : ℝ)).congr_deriv (by simp [X, cr3bpVectorField_apply])
    · refine (hsin.const_mul (7 / 2)).congr_deriv ?_
      simp [X, μ, cr3bpVectorField_apply, cr3bpPotentialDx, hr1_val]
      ring
    · refine (hcos.const_mul (-7 / 2)).congr_deriv ?_
      simp [X, μ, cr3bpVectorField_apply, cr3bpPotentialDy, hr1_val]
      ring
    · refine (hasDerivAt_const τ (0 : ℝ)).congr_deriv ?_
      simp [X, cr3bpVectorField_apply, cr3bpPotentialDz]
  have hne : cr3bpVectorField μ (X 0) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    simp [X, μ, cr3bpVectorField_apply] at h1
  exact ⟨hper, hX, hr₁, hr₂, hne,
    cr3bp_monodromyOp_mulVec_tangent_eq hper hX hr₁ hr₂ 0,
    cr3bp_monodromyOp_rootMultiplicity_one_ge_two hper hX hr₁ hr₂ hne⟩

end Witness

end Papers.arxiv_2112_02678
