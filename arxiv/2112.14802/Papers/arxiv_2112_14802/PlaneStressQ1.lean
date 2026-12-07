module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Pham, Christopher Hoyle,
   "Reliability-based topology optimization under random-field material model",
   arXiv:2112.14802v1, https://arxiv.org/abs/2112.14802. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14802.TopologyOpt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupled Vector 2D Plane-Stress Bilinear `Q_1` Finite Elements

Formalization of coupled 2D isotropic plane-stress bilinear `Q_1` finite-element stiffness assembly
with two displacement degrees of freedom per grid node (`u_x, u_y`) and general
rigid-body-eliminating Dirichlet boundary conditions (including MBB simply-supported/symmetry
conditions and L-shaped top-edge clamping), matching Section 4 of Pham and Hoyle (2021),
*Reliability-based topology optimization under random-field material model* (`arXiv:2112.14802v1`).

## Main declarations

* `q1Hat1D`, `q1HatDeriv1D`, `q1ShapeDx`, `q1ShapeDy`: reference bilinear `Q_1` shape functions and
  derivatives on `[0, 1]²`.
* `planeStressQ1RefStrainMatrix`, `planeStressQ1StrainMatrix`: `3 × 8` Voigt engineering
  strain-displacement matrix `B(ξ, η)` coupling `(u_x, u_y)` nodal displacements.
* `planeStressQ1ElemStiffness`: exact element-level `8 × 8` unit-modulus plane-stress `Q_1`
  stiffness matrix `h² ∫₀¹ ∫₀¹ B(ξ, η)ᵀ C(1, ν) B(ξ, η) dη dξ`, with scale invariance,
  positive semidefiniteness for `-1 < ν < 1`, single-element rigid-body singularity, and explicit
  Poisson-ratio cross-coupling `ν / (1 - ν²)`.
* `FreeGridDof`, `planeStressQ1GlobalElemStiffness`, `IsRigidGridEliminating`,
  `posDef_sum_planeStressQ1GlobalElemStiffness`, `planeStressQ1GridElasticMesh`: constrained global
  assembly on an `nx × ny` grid and proof of global positive definiteness via discrete rigid-body
  mode propagation.
* `mbbHalfFixed`, `mbbFullFixed`, `lShapeFixed`: standard MBB half-symmetry, MBB full
  simply-supported, and L-shaped clamped-top boundary conditions with verified
  `IsRigidGridEliminating` proofs.
-/

public section

namespace Papers.arxiv_2112_14802

open Matrix MeasureTheory Set
open scoped BigOperators MatrixOrder

section ElementAssembly

/-- 1D reference Lagrange hat function on `[0, 1]`: `1 - t` at node `0` and `t` at node `1`. -/
def q1Hat1D (a : Fin 2) (t : ℝ) : ℝ := if a = 0 then 1 - t else t

/-- Definitional expansion of `q1Hat1D`. -/
theorem q1Hat1D_def (a : Fin 2) (t : ℝ) : q1Hat1D a t = if a = 0 then 1 - t else t := by rfl

/-- Constant derivative of `q1Hat1D`: `-1` at node `0` and `1` at node `1`. -/
def q1HatDeriv1D (a : Fin 2) : ℝ := if a = 0 then -1 else 1

/-- Definitional expansion of `q1HatDeriv1D`. -/
theorem q1HatDeriv1D_def (a : Fin 2) : q1HatDeriv1D a = if a = 0 then -1 else 1 := by rfl

@[simp] theorem q1Hat1D_zero_eval (a : Fin 2) : q1Hat1D a 0 = if a = 0 then 1 else 0 := by
  fin_cases a <;> simp [q1Hat1D]

@[simp] theorem q1Hat1D_one_eval (a : Fin 2) : q1Hat1D a 1 = if a = 0 then 0 else 1 := by
  fin_cases a <;> simp [q1Hat1D]

private lemma q1Hat1D_eq_add (a : Fin 2) (t : ℝ) :
    q1Hat1D a t = (if a = 0 then 1 else 0) + t * q1HatDeriv1D a := by
  fin_cases a
  · simp [q1Hat1D, q1HatDeriv1D]; ring
  · simp [q1Hat1D, q1HatDeriv1D]

/-- Reference `ξ`-partial derivative `∂_ξ N_{a,b}(ξ, η)` of the `Q_1` bilinear shape function at
local corner `(a, b) ∈ Fin 2 × Fin 2`. -/
def q1ShapeDx (a b : Fin 2) (_ξ η : ℝ) : ℝ := q1HatDeriv1D a * q1Hat1D b η

/-- Definitional expansion of `q1ShapeDx`. -/
theorem q1ShapeDx_def (a b : Fin 2) (ξ η : ℝ) :
    q1ShapeDx a b ξ η = q1HatDeriv1D a * q1Hat1D b η := by rfl

/-- Reference `η`-partial derivative `∂_η N_{a,b}(ξ, η)` of the `Q_1` bilinear shape function at
local corner `(a, b) ∈ Fin 2 × Fin 2`. -/
def q1ShapeDy (a b : Fin 2) (ξ _η : ℝ) : ℝ := q1Hat1D a ξ * q1HatDeriv1D b

/-- Definitional expansion of `q1ShapeDy`. -/
theorem q1ShapeDy_def (a b : Fin 2) (ξ η : ℝ) :
    q1ShapeDy a b ξ η = q1Hat1D a ξ * q1HatDeriv1D b := by rfl

/-- Reference `3 × 8` Voigt engineering strain-displacement matrix `B_ref(ξ, η)` on `[0, 1]²`
mapping local nodal displacements `((a, b), c) ↦ u_c(a, b)` to `[ε_xx, ε_yy, 2 ε_xy]`. -/
def planeStressQ1RefStrainMatrix (ξ η : ℝ) : Matrix (Fin 3) ((Fin 2 × Fin 2) × Fin 2) ℝ :=
  Matrix.of fun r p ↦
    match r with
    | ⟨0, _⟩ => if p.2 = 0 then q1ShapeDx p.1.1 p.1.2 ξ η else 0
    | ⟨1, _⟩ => if p.2 = 1 then q1ShapeDy p.1.1 p.1.2 ξ η else 0
    | ⟨2, _⟩ =>
        if p.2 = 0 then q1ShapeDy p.1.1 p.1.2 ξ η else q1ShapeDx p.1.1 p.1.2 ξ η

/-- Definitional expansion of `planeStressQ1RefStrainMatrix`. -/
theorem planeStressQ1RefStrainMatrix_def (ξ η : ℝ) :
    planeStressQ1RefStrainMatrix ξ η = Matrix.of fun r p ↦
      match r with
      | ⟨0, _⟩ => if p.2 = 0 then q1ShapeDx p.1.1 p.1.2 ξ η else 0
      | ⟨1, _⟩ => if p.2 = 1 then q1ShapeDy p.1.1 p.1.2 ξ η else 0
      | ⟨2, _⟩ =>
          if p.2 = 0 then q1ShapeDy p.1.1 p.1.2 ξ η else q1ShapeDx p.1.1 p.1.2 ξ η := by rfl

/-- Physical `3 × 8` Voigt strain-displacement matrix `B(ξ, η) = h⁻¹ B_ref(ξ, η)` on a square
element of side length `h`. -/
noncomputable def planeStressQ1StrainMatrix (h ξ η : ℝ) :
    Matrix (Fin 3) ((Fin 2 × Fin 2) × Fin 2) ℝ :=
  h⁻¹ • planeStressQ1RefStrainMatrix ξ η

/-- Definitional expansion of `planeStressQ1StrainMatrix`. -/
theorem planeStressQ1StrainMatrix_def (h ξ η : ℝ) :
    planeStressQ1StrainMatrix h ξ η = h⁻¹ • planeStressQ1RefStrainMatrix ξ η := by rfl

private def refStrainB0 : Matrix (Fin 3) ((Fin 2 × Fin 2) × Fin 2) ℝ :=
  Matrix.of fun r p ↦
    match r with
    | ⟨0, _⟩ => if p.2 = 0 then q1HatDeriv1D p.1.1 * (if p.1.2 = 0 then 1 else 0) else 0
    | ⟨1, _⟩ => if p.2 = 1 then (if p.1.1 = 0 then 1 else 0) * q1HatDeriv1D p.1.2 else 0
    | ⟨2, _⟩ =>
        if p.2 = 0 then (if p.1.1 = 0 then 1 else 0) * q1HatDeriv1D p.1.2
        else q1HatDeriv1D p.1.1 * (if p.1.2 = 0 then 1 else 0)

private def refStrainB1 : Matrix (Fin 3) ((Fin 2 × Fin 2) × Fin 2) ℝ :=
  Matrix.of fun r p ↦
    match r with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => if p.2 = 1 then q1HatDeriv1D p.1.1 * q1HatDeriv1D p.1.2 else 0
    | ⟨2, _⟩ => if p.2 = 0 then q1HatDeriv1D p.1.1 * q1HatDeriv1D p.1.2 else 0

private def refStrainB2 : Matrix (Fin 3) ((Fin 2 × Fin 2) × Fin 2) ℝ :=
  Matrix.of fun r p ↦
    match r with
    | ⟨0, _⟩ => if p.2 = 0 then q1HatDeriv1D p.1.1 * q1HatDeriv1D p.1.2 else 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => if p.2 = 0 then 0 else q1HatDeriv1D p.1.1 * q1HatDeriv1D p.1.2

private lemma planeStressQ1RefStrainMatrix_eq_add (ξ η : ℝ) :
    planeStressQ1RefStrainMatrix ξ η = refStrainB0 + ξ • refStrainB1 + η • refStrainB2 := by
  ext r p
  fin_cases r <;>
    simp only [planeStressQ1RefStrainMatrix_def, refStrainB0, refStrainB1, refStrainB2,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, q1ShapeDx, q1ShapeDy,
      q1Hat1D_eq_add] <;>
    split_ifs <;> ring

private lemma quadPoly_intervalIntegral (c₀ c₁ c₂ : ℝ) :
    ∫ t in (0 : ℝ)..1, (c₀ + c₁ * t + c₂ * t ^ 2) = c₀ + c₁ / 2 + c₂ / 3 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ c₀ * s + (c₁ / 2) * s ^ 2 + (c₂ / 3) * s ^ 3)
        (c₀ + c₁ * t + c₂ * t ^ 2) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ c₀ * y) c₀ t := by
      simpa using (hasDerivAt_id t).const_mul c₀
    have h2 : HasDerivAt (fun y : ℝ ↦ (c₁ / 2) * y ^ 2) (c₁ * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (c₁ / 2) using 1; ring
    have h3 : HasDerivAt (fun y : ℝ ↦ (c₂ / 3) * y ^ 3) (c₂ * t ^ 2) t := by
      convert (hasDerivAt_pow 3 t).const_mul (c₂ / 3) using 1; ring
    exact (h1.add h2).add h3
  have hint : IntervalIntegrable (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring

/-- Unit-modulus coupled 2D plane-stress `Q_1` element stiffness matrix for a square element of
side length `h`, unit thickness `1`, and Poisson's ratio `ν`:
`K_elem(h, ν) = h² ∫₀¹ ∫₀¹ B(ξ, η)ᵀ planeStressStiffness2D(1, ν) B(ξ, η) dη dξ`. -/
noncomputable def planeStressQ1ElemStiffness (h ν : ℝ) :
    Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℝ :=
  Matrix.of fun p q ↦
    h ^ 2 * ∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1,
      ((planeStressQ1StrainMatrix h ξ η)ᵀ * Elasticity.planeStressStiffness2D 1 ν *
        planeStressQ1StrainMatrix h ξ η) p q

/-- Definitional expansion of `planeStressQ1ElemStiffness`. -/
theorem planeStressQ1ElemStiffness_def (h ν : ℝ) :
    planeStressQ1ElemStiffness h ν = Matrix.of fun p q ↦
      h ^ 2 * ∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1,
        ((planeStressQ1StrainMatrix h ξ η)ᵀ * Elasticity.planeStressStiffness2D 1 ν *
          planeStressQ1StrainMatrix h ξ η) p q := by rfl

/-- Entry formula for `planeStressQ1ElemStiffness`. -/
@[simp, grind =] theorem planeStressQ1ElemStiffness_apply (h ν : ℝ)
    (p q : (Fin 2 × Fin 2) × Fin 2) :
    planeStressQ1ElemStiffness h ν p q =
      h ^ 2 * ∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1,
        ((planeStressQ1StrainMatrix h ξ η)ᵀ * Elasticity.planeStressStiffness2D 1 ν *
          planeStressQ1StrainMatrix h ξ η) p q := by rfl

private lemma refIntegrand_eq_quadPoly (C : Matrix (Fin 3) (Fin 3) ℝ) (ξ η : ℝ)
    (p q : (Fin 2 × Fin 2) × Fin 2) :
    ((planeStressQ1RefStrainMatrix ξ η)ᵀ * C * planeStressQ1RefStrainMatrix ξ η) p q =
      ((refStrainB0ᵀ * C * refStrainB0) p q +
        ξ * ((refStrainB0ᵀ * C * refStrainB1) p q + (refStrainB1ᵀ * C * refStrainB0) p q) +
        ξ ^ 2 * (refStrainB1ᵀ * C * refStrainB1) p q) +
      ((refStrainB0ᵀ * C * refStrainB2) p q + (refStrainB2ᵀ * C * refStrainB0) p q +
        ξ * ((refStrainB1ᵀ * C * refStrainB2) p q + (refStrainB2ᵀ * C * refStrainB1) p q)) * η +
      (refStrainB2ᵀ * C * refStrainB2) p q * η ^ 2 := by
  rw [planeStressQ1RefStrainMatrix_eq_add]
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma strainQuadForm_eq_quadPoly (C : Matrix (Fin 3) (Fin 3) ℝ)
    (v : (Fin 2 × Fin 2) × Fin 2 → ℝ) (ξ η : ℝ) :
    (planeStressQ1RefStrainMatrix ξ η *ᵥ v) ⬝ᵥ (C *ᵥ (planeStressQ1RefStrainMatrix ξ η *ᵥ v)) =
      let w0 := refStrainB0 *ᵥ v
      let w1 := refStrainB1 *ᵥ v
      let w2 := refStrainB2 *ᵥ v
      (w0 ⬝ᵥ (C *ᵥ w0) + ξ * (w0 ⬝ᵥ (C *ᵥ w1) + w1 ⬝ᵥ (C *ᵥ w0)) +
        ξ ^ 2 * (w1 ⬝ᵥ (C *ᵥ w1))) +
      (w0 ⬝ᵥ (C *ᵥ w2) + w2 ⬝ᵥ (C *ᵥ w0) +
        ξ * (w1 ⬝ᵥ (C *ᵥ w2) + w2 ⬝ᵥ (C *ᵥ w1))) * η +
      (w2 ⬝ᵥ (C *ᵥ w2)) * η ^ 2 := by
  rw [planeStressQ1RefStrainMatrix_eq_add]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
    dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

/-- Scale invariance of 2D unit-thickness plane-stress `Q_1` element stiffness: for any `h ≠ 0`,
`planeStressQ1ElemStiffness h ν = planeStressQ1ElemStiffness 1 ν`. -/
theorem planeStressQ1ElemStiffness_eq_one {h : ℝ} (hh : h ≠ 0) (ν : ℝ) :
    planeStressQ1ElemStiffness h ν = planeStressQ1ElemStiffness 1 ν := by
  ext p q
  simp only [planeStressQ1ElemStiffness_apply, planeStressQ1StrainMatrix_def, inv_one, one_smul,
    one_pow, one_mul]
  have hmul : ∀ ξ η : ℝ,
      ((h⁻¹ • planeStressQ1RefStrainMatrix ξ η)ᵀ * Elasticity.planeStressStiffness2D 1 ν *
        (h⁻¹ • planeStressQ1RefStrainMatrix ξ η)) p q =
      (h⁻¹ * h⁻¹) *
        ((planeStressQ1RefStrainMatrix ξ η)ᵀ * Elasticity.planeStressStiffness2D 1 ν *
          planeStressQ1RefStrainMatrix ξ η) p q := fun ξ η ↦ by
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
      smul_eq_mul]
    ring
  simp_rw [hmul, intervalIntegral.integral_const_mul]
  rw [← mul_assoc, show h ^ 2 * (h⁻¹ * h⁻¹) = 1 by field_simp [hh], one_mul]

private lemma planeStressQ1ElemStiffness_eq_closed {h : ℝ} (hh : h ≠ 0) (ν : ℝ) :
    planeStressQ1ElemStiffness h ν =
      let C := Elasticity.planeStressStiffness2D 1 ν
      refStrainB0ᵀ * C * refStrainB0 +
        (1 / 2 : ℝ) • (refStrainB0ᵀ * C * refStrainB1 + refStrainB1ᵀ * C * refStrainB0) +
        (1 / 3 : ℝ) • (refStrainB1ᵀ * C * refStrainB1) +
        (1 / 2 : ℝ) • (refStrainB0ᵀ * C * refStrainB2 + refStrainB2ᵀ * C * refStrainB0) +
        (1 / 4 : ℝ) • (refStrainB1ᵀ * C * refStrainB2 + refStrainB2ᵀ * C * refStrainB1) +
        (1 / 3 : ℝ) • (refStrainB2ᵀ * C * refStrainB2) := by
  rw [planeStressQ1ElemStiffness_eq_one hh ν]
  ext p q
  simp only [planeStressQ1ElemStiffness_apply, planeStressQ1StrainMatrix_def, inv_one, one_smul,
    one_pow, one_mul, refIntegrand_eq_quadPoly]
  have hη : ∀ ξ : ℝ, (∫ η in (0 : ℝ)..1,
      ((refStrainB0ᵀ * Elasticity.planeStressStiffness2D 1 ν * refStrainB0) p q +
        ξ * ((refStrainB0ᵀ * Elasticity.planeStressStiffness2D 1 ν * refStrainB1) p q +
          (refStrainB1ᵀ * Elasticity.planeStressStiffness2D 1 ν * refStrainB0) p q) +
        ξ ^ 2 * (refStrainB1ᵀ * Elasticity.planeStressStiffness2D 1 ν * refStrainB1) p q) +
      ((refStrainB0ᵀ * Elasticity.planeStressStiffness2D 1 ν * refStrainB2) p q +
        (refStrainB2ᵀ * Elasticity.planeStressStiffness2D 1 ν * refStrainB0) p q +
        ξ * ((refStrainB1ᵀ * Elasticity.planeStressStiffness2D 1 ν * refStrainB2) p q +
          (refStrainB2ᵀ * Elasticity.planeStressStiffness2D 1 ν * refStrainB1) p q)) * η +
      (refStrainB2ᵀ * Elasticity.planeStressStiffness2D 1 ν * refStrainB2) p q * η ^ 2) =
      ((refStrainB0ᵀ * Elasticity.planeStressStiffness2D 1 ν * refStrainB0) p q +
        ((refStrainB0ᵀ * Elasticity.planeStressStiffness2D 1 ν * refStrainB2) p q +
          (refStrainB2ᵀ * Elasticity.planeStressStiffness2D 1 ν * refStrainB0) p q) / 2 +
        (refStrainB2ᵀ * Elasticity.planeStressStiffness2D 1 ν * refStrainB2) p q / 3) +
      (((refStrainB0ᵀ * Elasticity.planeStressStiffness2D 1 ν * refStrainB1) p q +
          (refStrainB1ᵀ * Elasticity.planeStressStiffness2D 1 ν * refStrainB0) p q) +
        ((refStrainB1ᵀ * Elasticity.planeStressStiffness2D 1 ν * refStrainB2) p q +
          (refStrainB2ᵀ * Elasticity.planeStressStiffness2D 1 ν * refStrainB1) p q) / 2) * ξ +
      (refStrainB1ᵀ * Elasticity.planeStressStiffness2D 1 ν * refStrainB1) p q * ξ ^ 2 := fun ξ ↦ by
    rw [quadPoly_intervalIntegral]; ring
  simp_rw [hη, quadPoly_intervalIntegral]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Symmetry of `planeStressQ1ElemStiffness h ν` for all `h` and `ν`. -/
theorem isSymm_planeStressQ1ElemStiffness (h ν : ℝ) :
    (planeStressQ1ElemStiffness h ν).IsSymm := by
  by_cases hh : h = 0
  · subst hh; ext p q; simp [planeStressQ1ElemStiffness_apply]
  · rw [planeStressQ1ElemStiffness_eq_closed hh ν]
    have hC : (Elasticity.planeStressStiffness2D 1 ν).IsSymm := by
      rw [Elasticity.planeStressStiffness2D_def]
      exact Elasticity.isSymm_orthotropicVoigt2D _ _ _ _
    have hself : ∀ B : Matrix (Fin 3) ((Fin 2 × Fin 2) × Fin 2) ℝ,
        (Bᵀ * Elasticity.planeStressStiffness2D 1 ν * B).IsSymm := fun B ↦ by
      ext p q
      simp only [Matrix.transpose_apply]
      have h1 : (Bᵀ * Elasticity.planeStressStiffness2D 1 ν * B)ᵀ =
          Bᵀ * (Elasticity.planeStressStiffness2D 1 ν)ᵀ * B := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hC.eq] at h1
      exact congrFun (congrFun h1 p) q
    have hpair : ∀ B A : Matrix (Fin 3) ((Fin 2 × Fin 2) × Fin 2) ℝ,
        (Bᵀ * Elasticity.planeStressStiffness2D 1 ν * A +
          Aᵀ * Elasticity.planeStressStiffness2D 1 ν * B).IsSymm := fun B A ↦ by
      ext p q
      have h1 : (Bᵀ * Elasticity.planeStressStiffness2D 1 ν * A +
          Aᵀ * Elasticity.planeStressStiffness2D 1 ν * B)ᵀ =
          Aᵀ * (Elasticity.planeStressStiffness2D 1 ν)ᵀ * B +
          Bᵀ * (Elasticity.planeStressStiffness2D 1 ν)ᵀ * A := by
        simp [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hC.eq] at h1; nth_rw 2 [add_comm] at h1
      exact congrFun (congrFun h1 p) q
    refine (((((hself refStrainB0).add ((hpair refStrainB0 refStrainB1).smul _)).add
      ((hself refStrainB1).smul _)).add ((hpair refStrainB0 refStrainB2).smul _)).add
      ((hpair refStrainB1 refStrainB2).smul _)).add ((hself refStrainB2).smul _)

/-- Exact quadratic-form integral identity for `planeStressQ1ElemStiffness h ν` when `h ≠ 0`. -/
theorem dotProduct_mulVec_planeStressQ1ElemStiffness {h : ℝ} (hh : h ≠ 0) (ν : ℝ)
    (v : (Fin 2 × Fin 2) × Fin 2 → ℝ) :
    v ⬝ᵥ (planeStressQ1ElemStiffness h ν *ᵥ v) =
      ∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1,
        (planeStressQ1RefStrainMatrix ξ η *ᵥ v) ⬝ᵥ
          (Elasticity.planeStressStiffness2D 1 ν *ᵥ (planeStressQ1RefStrainMatrix ξ η *ᵥ v)) := by
  let C := Elasticity.planeStressStiffness2D 1 ν
  let w0 := refStrainB0 *ᵥ v
  let w1 := refStrainB1 *ᵥ v
  let w2 := refStrainB2 *ᵥ v
  have hq : ∀ (A B : Matrix (Fin 3) ((Fin 2 × Fin 2) × Fin 2) ℝ),
      v ⬝ᵥ ((Aᵀ * Elasticity.planeStressStiffness2D 1 ν * B) *ᵥ v) =
        (A *ᵥ v) ⬝ᵥ (Elasticity.planeStressStiffness2D 1 ν *ᵥ (B *ᵥ v)) := fun A B ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      Matrix.mulVec_mulVec]
  rw [planeStressQ1ElemStiffness_eq_closed hh ν]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  simp_rw [hq]
  change (w0 ⬝ᵥ (C *ᵥ w0) +
      1 / 2 * (w0 ⬝ᵥ (C *ᵥ w1) + w1 ⬝ᵥ (C *ᵥ w0)) +
      1 / 3 * (w1 ⬝ᵥ (C *ᵥ w1)) +
      1 / 2 * (w0 ⬝ᵥ (C *ᵥ w2) + w2 ⬝ᵥ (C *ᵥ w0)) +
      1 / 4 * (w1 ⬝ᵥ (C *ᵥ w2) + w2 ⬝ᵥ (C *ᵥ w1)) +
      1 / 3 * (w2 ⬝ᵥ (C *ᵥ w2))) = _
  simp_rw [strainQuadForm_eq_quadPoly]
  have hη : ∀ ξ : ℝ, (∫ η in (0 : ℝ)..1,
      (w0 ⬝ᵥ (C *ᵥ w0) + ξ * (w0 ⬝ᵥ (C *ᵥ w1) + w1 ⬝ᵥ (C *ᵥ w0)) +
        ξ ^ 2 * (w1 ⬝ᵥ (C *ᵥ w1))) +
      (w0 ⬝ᵥ (C *ᵥ w2) + w2 ⬝ᵥ (C *ᵥ w0) +
        ξ * (w1 ⬝ᵥ (C *ᵥ w2) + w2 ⬝ᵥ (C *ᵥ w1))) * η +
      (w2 ⬝ᵥ (C *ᵥ w2)) * η ^ 2) =
      (w0 ⬝ᵥ (C *ᵥ w0) + (w0 ⬝ᵥ (C *ᵥ w2) + w2 ⬝ᵥ (C *ᵥ w0)) / 2 +
        (w2 ⬝ᵥ (C *ᵥ w2)) / 3) +
      ((w0 ⬝ᵥ (C *ᵥ w1) + w1 ⬝ᵥ (C *ᵥ w0)) +
        (w1 ⬝ᵥ (C *ᵥ w2) + w2 ⬝ᵥ (C *ᵥ w1)) / 2) * ξ +
      (w1 ⬝ᵥ (C *ᵥ w1)) * ξ ^ 2 := fun ξ ↦ by
    rw [quadPoly_intervalIntegral]; ring
  calc _ = ∫ ξ in (0 : ℝ)..1,
        ((w0 ⬝ᵥ (C *ᵥ w0) + (w0 ⬝ᵥ (C *ᵥ w2) + w2 ⬝ᵥ (C *ᵥ w0)) / 2 +
          (w2 ⬝ᵥ (C *ᵥ w2)) / 3) +
        ((w0 ⬝ᵥ (C *ᵥ w1) + w1 ⬝ᵥ (C *ᵥ w0)) +
          (w1 ⬝ᵥ (C *ᵥ w2) + w2 ⬝ᵥ (C *ᵥ w1)) / 2) * ξ +
        (w1 ⬝ᵥ (C *ᵥ w1)) * ξ ^ 2) := by
        rw [quadPoly_intervalIntegral]; ring
    _ = _ := by
        refine Eq.symm (intervalIntegral.integral_congr fun ξ _ ↦ ?_)
        dsimp only [w0, w1, w2, C] at hη ⊢
        exact hη ξ

/-- Every coupled plane-stress `Q_1` element stiffness matrix is positive semidefinite for
`-1 < ν < 1`. -/
theorem posSemidef_planeStressQ1ElemStiffness (h : ℝ) {ν : ℝ} (hν_lo : -1 < ν) (hν_hi : ν < 1) :
    (planeStressQ1ElemStiffness h ν).PosSemidef := by
  by_cases hh : h = 0
  · subst hh
    have hz : planeStressQ1ElemStiffness 0 ν = 0 := by
      ext p q; simp [planeStressQ1ElemStiffness_apply]
    rw [hz]; exact PosSemidef.zero
  have hC : (Elasticity.planeStressStiffness2D 1 ν).PosDef :=
    (Elasticity.posDef_planeStressStiffness2D_iff 1 ν).mpr ⟨one_pos, hν_lo, hν_hi⟩
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_planeStressQ1ElemStiffness h ν)) fun v ↦ ?_
  rw [star_trivial, dotProduct_mulVec_planeStressQ1ElemStiffness hh ν v]
  refine intervalIntegral.integral_nonneg zero_le_one fun ξ _ ↦
    intervalIntegral.integral_nonneg zero_le_one fun η _ ↦ ?_
  simpa only [star_trivial] using
    hC.posSemidef.dotProduct_mulVec_nonneg (planeStressQ1RefStrainMatrix ξ η *ᵥ v)

/-- Single-element plane-stress `Q_1` stiffness is singular (`¬ PosDef`) because rigid-body modes
have zero strain energy. -/
theorem not_posDef_planeStressQ1ElemStiffness (h ν : ℝ) :
    ¬ (planeStressQ1ElemStiffness h ν).PosDef := by
  intro hpd
  by_cases hh : h = 0
  · subst hh
    have hdiag := hpd.diag_pos (i := ((0, 0), 0))
    simp [planeStressQ1ElemStiffness_apply] at hdiag
  let v : (Fin 2 × Fin 2) × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then 1 else 0
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 ((0, 0), 0)
    simp [v] at hval
  have hpos := hpd.dotProduct_mulVec_pos hv_ne
  rw [star_trivial, dotProduct_mulVec_planeStressQ1ElemStiffness hh ν v] at hpos
  have hzero : ∀ ξ η : ℝ, planeStressQ1RefStrainMatrix ξ η *ᵥ v = 0 := fun ξ η ↦ by
    ext r; fin_cases r <;>
      simp [planeStressQ1RefStrainMatrix, Matrix.mulVec, dotProduct, v, Fintype.sum_prod_type,
        Fin.sum_univ_two, q1ShapeDx, q1ShapeDy, q1Hat1D, q1HatDeriv1D];
    ring
  simp_rw [hzero, Matrix.mulVec_zero, dotProduct_zero, intervalIntegral.integral_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Explicit Poisson-ratio coupling identity: evaluating `planeStressQ1ElemStiffness h ν` (`h ≠ 0`)
between pure `x`-extension `u_x(a, b) = a` and pure `y`-extension `u_y(a, b) = b` yields
`ν / (1 - ν²)`. -/
theorem planeStressQ1ElemStiffness_extension_coupling {h : ℝ} (hh : h ≠ 0) (ν : ℝ) :
    let vx : (Fin 2 × Fin 2) × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then (p.1.1 : ℕ) else 0
    let vy : (Fin 2 × Fin 2) × Fin 2 → ℝ := fun p ↦ if p.2 = 1 then (p.1.2 : ℕ) else 0
    vx ⬝ᵥ (planeStressQ1ElemStiffness h ν *ᵥ vy) = ν / (1 - ν ^ 2) := by
  intro vx vy
  have hvx : ∀ ξ η : ℝ, planeStressQ1RefStrainMatrix ξ η *ᵥ vx = ![1, 0, 0] := fun ξ η ↦ by
    ext r; fin_cases r <;>
      simp [planeStressQ1RefStrainMatrix, Matrix.mulVec, dotProduct, vx, Fintype.sum_prod_type,
        Fin.sum_univ_two, q1ShapeDx, q1ShapeDy, q1Hat1D, q1HatDeriv1D]
  have hvy : ∀ ξ η : ℝ, planeStressQ1RefStrainMatrix ξ η *ᵥ vy = ![0, 1, 0] := fun ξ η ↦ by
    ext r; fin_cases r <;>
      simp [planeStressQ1RefStrainMatrix, Matrix.mulVec, dotProduct, vy, Fintype.sum_prod_type,
        Fin.sum_univ_two, q1ShapeDx, q1ShapeDy, q1Hat1D, q1HatDeriv1D]
  have hpol : ∀ A : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℝ, A.IsSymm →
      2 * (vx ⬝ᵥ (A *ᵥ vy)) =
        (vx + vy) ⬝ᵥ (A *ᵥ (vx + vy)) - vx ⬝ᵥ (A *ᵥ vx) - vy ⬝ᵥ (A *ᵥ vy) := fun A hA ↦ by
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
    have hsym : vy ⬝ᵥ (A *ᵥ vx) = vx ⬝ᵥ (A *ᵥ vy) := by
      rw [dotProduct_mulVec]; nth_rw 1 [← hA.eq]; rw [vecMul_transpose, dotProduct_comm]
    linarith
  have h2 := hpol (planeStressQ1ElemStiffness h ν) (isSymm_planeStressQ1ElemStiffness h ν)
  rw [dotProduct_mulVec_planeStressQ1ElemStiffness hh ν (vx + vy),
    dotProduct_mulVec_planeStressQ1ElemStiffness hh ν vx,
    dotProduct_mulVec_planeStressQ1ElemStiffness hh ν vy] at h2
  have hvxy : ∀ ξ η : ℝ, planeStressQ1RefStrainMatrix ξ η *ᵥ (vx + vy) = ![1, 1, 0] :=
    fun ξ η ↦ by
      rw [Matrix.mulVec_add, hvx, hvy]; ext r; fin_cases r <;> simp
  simp_rw [hvxy, hvx, hvy, intervalIntegral.integral_const, sub_zero, one_smul] at h2
  have hC1 : ![(1 : ℝ), 1, 0] ⬝ᵥ (Elasticity.planeStressStiffness2D 1 ν *ᵥ ![1, 1, 0]) -
      ![1, 0, 0] ⬝ᵥ (Elasticity.planeStressStiffness2D 1 ν *ᵥ ![1, 0, 0]) -
      ![0, 1, 0] ⬝ᵥ (Elasticity.planeStressStiffness2D 1 ν *ᵥ ![0, 1, 0]) =
      2 * (ν / (1 - ν ^ 2)) := by
    simp [Elasticity.planeStressStiffness2D_def, Elasticity.orthotropicVoigt2D_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  linarith

private lemma zero_strain_iff_rigid {h : ℝ} (hh : h ≠ 0) {ν : ℝ} (hν_lo : -1 < ν) (hν_hi : ν < 1)
    {v : (Fin 2 × Fin 2) × Fin 2 → ℝ}
    (hv : v ⬝ᵥ (planeStressQ1ElemStiffness h ν *ᵥ v) ≤ 0) :
    v ((1, 0), 0) = v ((0, 0), 0) ∧
    v ((1, 1), 0) = v ((0, 1), 0) ∧
    v ((0, 1), 1) = v ((0, 0), 1) ∧
    v ((1, 1), 1) = v ((1, 0), 1) ∧
    (v ((0, 1), 0) - v ((0, 0), 0)) + (v ((1, 0), 1) - v ((0, 0), 1)) = 0 := by
  let C := Elasticity.planeStressStiffness2D 1 ν
  have hC : C.PosDef :=
    (Elasticity.posDef_planeStressStiffness2D_iff 1 ν).mpr ⟨one_pos, hν_lo, hν_hi⟩
  have hnonneg : ∀ ξ η : ℝ,
      0 ≤ (planeStressQ1RefStrainMatrix ξ η *ᵥ v) ⬝ᵥ
        (C *ᵥ (planeStressQ1RefStrainMatrix ξ η *ᵥ v)) := fun ξ η ↦ by
    simpa only [star_trivial] using
      hC.posSemidef.dotProduct_mulVec_nonneg (planeStressQ1RefStrainMatrix ξ η *ᵥ v)
  rw [dotProduct_mulVec_planeStressQ1ElemStiffness hh ν v] at hv
  let f_inner : ℝ → ℝ := fun ξ ↦ ∫ η in (0 : ℝ)..1,
    (planeStressQ1RefStrainMatrix ξ η *ᵥ v) ⬝ᵥ
      (C *ᵥ (planeStressQ1RefStrainMatrix ξ η *ᵥ v))
  have hf_eq : f_inner = fun ξ ↦
      let w0 := refStrainB0 *ᵥ v
      let w1 := refStrainB1 *ᵥ v
      let w2 := refStrainB2 *ᵥ v
      (w0 ⬝ᵥ (C *ᵥ w0) + (w0 ⬝ᵥ (C *ᵥ w2) + w2 ⬝ᵥ (C *ᵥ w0)) / 2 +
        (w2 ⬝ᵥ (C *ᵥ w2)) / 3) +
      ((w0 ⬝ᵥ (C *ᵥ w1) + w1 ⬝ᵥ (C *ᵥ w0)) +
        (w1 ⬝ᵥ (C *ᵥ w2) + w2 ⬝ᵥ (C *ᵥ w1)) / 2) * ξ +
      (w1 ⬝ᵥ (C *ᵥ w1)) * ξ ^ 2 := by
    ext ξ; dsimp [f_inner]; simp_rw [strainQuadForm_eq_quadPoly, quadPoly_intervalIntegral]; ring
  have hf_cont : ContinuousOn f_inner (Icc 0 1) := by
    rw [hf_eq]; exact (by fun_prop : Continuous _).continuousOn
  have hf_nn : ∀ ξ ∈ Icc (0 : ℝ) 1, 0 ≤ f_inner ξ := fun ξ _ ↦
    intervalIntegral.integral_nonneg zero_le_one fun η _ ↦ hnonneg ξ η
  have hf_int_zero : ∫ ξ in (0 : ℝ)..1, f_inner ξ = 0 :=
    le_antisymm hv (intervalIntegral.integral_nonneg zero_le_one fun ξ _ ↦
      intervalIntegral.integral_nonneg zero_le_one fun η _ ↦ hnonneg ξ η)
  have hzero_pt : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 1) → (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x) →
      ∫ x in (0 : ℝ)..1, g x = 0 → ∀ x ∈ Icc (0 : ℝ) 1, g x = 0 := fun {g} hg hnn hint x hx ↦ by
    refine le_antisymm ?_ (hnn x hx)
    by_contra hlt; push Not at hlt
    have hpos :=
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
        continuousOn_const hg (fun t ht ↦ hnn t (Ioc_subset_Icc_self ht)) ⟨x, hx, hlt⟩
    simp [hint] at hpos
  have hf_zero : ∀ ξ ∈ Icc (0 : ℝ) 1, f_inner ξ = 0 :=
    hzero_pt hf_cont hf_nn hf_int_zero
  have hg_zero : ∀ ξ ∈ Icc (0 : ℝ) 1, ∀ η ∈ Icc (0 : ℝ) 1,
      (planeStressQ1RefStrainMatrix ξ η *ᵥ v) ⬝ᵥ
        (C *ᵥ (planeStressQ1RefStrainMatrix ξ η *ᵥ v)) = 0 := fun ξ hξ η hη ↦ by
    have hg_cont : ContinuousOn (fun t : ℝ ↦
        (planeStressQ1RefStrainMatrix ξ t *ᵥ v) ⬝ᵥ
          (C *ᵥ (planeStressQ1RefStrainMatrix ξ t *ᵥ v))) (Icc 0 1) := by
      simp_rw [strainQuadForm_eq_quadPoly]; exact (by fun_prop : Continuous _).continuousOn
    exact hzero_pt hg_cont (fun t _ ↦ hnonneg ξ t) (hf_zero ξ hξ) η hη
  have hB00 : planeStressQ1RefStrainMatrix 0 0 *ᵥ v = 0 := by
    by_contra hnz
    have hpos := hC.dotProduct_mulVec_pos hnz
    rw [star_trivial, hg_zero 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩] at hpos
    exact lt_irrefl 0 hpos
  have hB11 : planeStressQ1RefStrainMatrix 1 1 *ᵥ v = 0 := by
    by_contra hnz
    have hpos := hC.dotProduct_mulVec_pos hnz
    rw [star_trivial, hg_zero 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩] at hpos
    exact lt_irrefl 0 hpos
  have h00_0 := congrFun hB00 0
  have h00_1 := congrFun hB00 1
  have h00_2 := congrFun hB00 2
  have h11_0 := congrFun hB11 0
  have h11_1 := congrFun hB11 1
  simp only [planeStressQ1RefStrainMatrix, Matrix.mulVec, dotProduct, Pi.zero_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, q1ShapeDx, q1ShapeDy, q1Hat1D, q1HatDeriv1D]
    at h00_0 h00_1
  simp only [planeStressQ1RefStrainMatrix, Matrix.mulVec, dotProduct, Pi.zero_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, q1ShapeDx, q1ShapeDy, q1Hat1D, q1HatDeriv1D]
    at h00_2 h11_0 h11_1
  norm_num at h00_0 h00_1 h00_2 h11_0 h11_1
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

end ElementAssembly

section GlobalGridAssembly

/-- Global DOF index on an `nx × ny` grid with Dirichlet constraints `isFixed`: pairs of
`(node, component)` not constrained by `isFixed`. -/
abbrev FreeGridDof (nx ny : ℕ)
    (isFixed : (Fin (nx + 1) × Fin (ny + 1)) × Fin 2 → Prop) : Type :=
  { d : (Fin (nx + 1) × Fin (ny + 1)) × Fin 2 // ¬ isFixed d }

/-- Zero-extension of a constrained displacement vector `v : FreeGridDof nx ny isFixed → ℝ` to all
grid nodal DOFs `(Fin (nx + 1) × Fin (ny + 1)) × Fin 2`. -/
def gridExtendZero {nx ny : ℕ}
    {isFixed : (Fin (nx + 1) × Fin (ny + 1)) × Fin 2 → Prop} [DecidablePred isFixed]
    (v : FreeGridDof nx ny isFixed → ℝ) (d : (Fin (nx + 1) × Fin (ny + 1)) × Fin 2) : ℝ :=
  if h : isFixed d then 0 else v ⟨d, h⟩

/-- Global grid DOF corresponding to element `e : Fin nx × Fin ny` and local DOF
`ld : (Fin 2 × Fin 2) × Fin 2`. -/
def elemGlobalDof {nx ny : ℕ} (e : Fin nx × Fin ny) (ld : (Fin 2 × Fin 2) × Fin 2) :
    (Fin (nx + 1) × Fin (ny + 1)) × Fin 2 :=
  ((⟨e.1.1 + ld.1.1.1, by omega⟩, ⟨e.2.1 + ld.1.2.1, by omega⟩), ld.2)

/-- Boolean local-to-global incidence matrix `L_e` mapping free global DOFs to the 8 local DOFs of
element `e`. -/
def elemRestrictMatrix (nx ny : ℕ)
    (isFixed : (Fin (nx + 1) × Fin (ny + 1)) × Fin 2 → Prop)
    (e : Fin nx × Fin ny) : Matrix ((Fin 2 × Fin 2) × Fin 2) (FreeGridDof nx ny isFixed) ℝ :=
  Matrix.of fun ld gd ↦ if gd.1 = elemGlobalDof e ld then 1 else 0

private lemma elemRestrictMatrix_mulVec {nx ny : ℕ}
    {isFixed : (Fin (nx + 1) × Fin (ny + 1)) × Fin 2 → Prop} [DecidablePred isFixed]
    (e : Fin nx × Fin ny) (v : FreeGridDof nx ny isFixed → ℝ) (ld : (Fin 2 × Fin 2) × Fin 2) :
    (elemRestrictMatrix nx ny isFixed e *ᵥ v) ld = gridExtendZero v (elemGlobalDof e ld) := by
  simp only [elemRestrictMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, gridExtendZero]
  by_cases h : isFixed (elemGlobalDof e ld)
  · simp only [h, ↓reduceDIte]
    exact Finset.sum_eq_zero fun gd _ ↦ by
      have hne : gd.1 ≠ elemGlobalDof e ld := fun heq ↦ gd.2 (heq ▸ h)
      simp [hne]
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨elemGlobalDof e ld, h⟩]
    · simp
    · intro gd _ hne
      have hne1 : gd.1 ≠ elemGlobalDof e ld := fun heq ↦ hne (Subtype.ext heq)
      simp [hne1]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Global unit-modulus element stiffness matrix `L_eᵀ K_elem(h, ν) L_e` in free global DOFs for
element `e : Fin nx × Fin ny`. -/
noncomputable def planeStressQ1GlobalElemStiffness (nx ny : ℕ)
    (isFixed : (Fin (nx + 1) × Fin (ny + 1)) × Fin 2 → Prop)
    (h ν : ℝ) (e : Fin nx × Fin ny) :
    Matrix (FreeGridDof nx ny isFixed) (FreeGridDof nx ny isFixed) ℝ :=
  (elemRestrictMatrix nx ny isFixed e)ᵀ * planeStressQ1ElemStiffness h ν *
    elemRestrictMatrix nx ny isFixed e

/-- Definitional expansion of `planeStressQ1GlobalElemStiffness`. -/
theorem planeStressQ1GlobalElemStiffness_def (nx ny : ℕ)
    (isFixed : (Fin (nx + 1) × Fin (ny + 1)) × Fin 2 → Prop)
    (h ν : ℝ) (e : Fin nx × Fin ny) :
    planeStressQ1GlobalElemStiffness nx ny isFixed h ν e =
      (elemRestrictMatrix nx ny isFixed e)ᵀ * planeStressQ1ElemStiffness h ν *
        elemRestrictMatrix nx ny isFixed e := by rfl

/-- Positive semidefiniteness of each global element stiffness matrix when `-1 < ν < 1`. -/
theorem posSemidef_planeStressQ1GlobalElemStiffness (nx ny : ℕ)
    (isFixed : (Fin (nx + 1) × Fin (ny + 1)) × Fin 2 → Prop)
    (h : ℝ) {ν : ℝ} (hν_lo : -1 < ν) (hν_hi : ν < 1) (e : Fin nx × Fin ny) :
    (planeStressQ1GlobalElemStiffness nx ny isFixed h ν e).PosSemidef := by
  simpa only [planeStressQ1GlobalElemStiffness_def, Matrix.conjTranspose_eq_transpose_of_trivial]
    using (posSemidef_planeStressQ1ElemStiffness h hν_lo hν_hi).conjTranspose_mul_mul_same
      (elemRestrictMatrix nx ny isFixed e)

/-- Dirichlet boundary conditions `isFixed` eliminate all 2D rigid-body motions
`u(i, j) = (c_x - δ j, c_y + δ i)` on the `(nx + 1) × (ny + 1)` grid. -/
def IsRigidGridEliminating (nx ny : ℕ)
    (isFixed : (Fin (nx + 1) × Fin (ny + 1)) × Fin 2 → Prop) : Prop :=
  ∀ c_x c_y δ : ℝ,
    (∀ (i : Fin (nx + 1)) (j : Fin (ny + 1)),
      isFixed ((i, j), 0) → c_x - δ * (j : ℝ) = 0) →
    (∀ (i : Fin (nx + 1)) (j : Fin (ny + 1)),
      isFixed ((i, j), 1) → c_y + δ * (i : ℝ) = 0) →
    c_x = 0 ∧ c_y = 0 ∧ δ = 0

private lemma rigid_grid_propagation {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny)
    (u : (Fin (nx + 1) × Fin (ny + 1)) × Fin 2 → ℝ)
    (hstep : ∀ (ex : ℕ) (hex : ex < nx) (ey : ℕ) (hey : ey < ny),
      u ((⟨ex + 1, by omega⟩, ⟨ey, by omega⟩), 0) = u ((⟨ex, by omega⟩, ⟨ey, by omega⟩), 0) ∧
      u ((⟨ex + 1, by omega⟩, ⟨ey + 1, by omega⟩), 0) =
        u ((⟨ex, by omega⟩, ⟨ey + 1, by omega⟩), 0) ∧
      u ((⟨ex, by omega⟩, ⟨ey + 1, by omega⟩), 1) = u ((⟨ex, by omega⟩, ⟨ey, by omega⟩), 1) ∧
      u ((⟨ex + 1, by omega⟩, ⟨ey + 1, by omega⟩), 1) =
        u ((⟨ex + 1, by omega⟩, ⟨ey, by omega⟩), 1) ∧
      (u ((⟨ex, by omega⟩, ⟨ey + 1, by omega⟩), 0) - u ((⟨ex, by omega⟩, ⟨ey, by omega⟩), 0)) +
        (u ((⟨ex + 1, by omega⟩, ⟨ey, by omega⟩), 1) -
          u ((⟨ex, by omega⟩, ⟨ey, by omega⟩), 1)) = 0) :
    ∃ c_x c_y δ : ℝ,
      (∀ (i : Fin (nx + 1)) (j : Fin (ny + 1)), u ((i, j), 0) = c_x - δ * (j : ℝ)) ∧
      (∀ (i : Fin (nx + 1)) (j : Fin (ny + 1)), u ((i, j), 1) = c_y + δ * (i : ℝ)) := by
  have hx_eq : ∀ (i : ℕ) (hi : i ≤ nx) (j : ℕ) (hj : j ≤ ny),
      u ((⟨i, by omega⟩, ⟨j, by omega⟩), 0) = u ((⟨0, by omega⟩, ⟨j, by omega⟩), 0) := by
    intro i
    induction i with
    | zero => intro _ _ _; rfl
    | succ i ih =>
      intro hi j hj
      have hi0 : i ≤ nx := by omega
      have h00 := hstep i (by omega) 0 hny
      by_cases hj0 : j = 0
      · subst hj0; exact (h00.1).trans (ih hi0 0 hj)
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hj' := hstep i (by omega) j' (by omega)
        exact (hj'.2.1).trans (ih hi0 (j' + 1) hj)
  have hy_eq : ∀ (j : ℕ) (hj : j ≤ ny) (i : ℕ) (hi : i ≤ nx),
      u ((⟨i, by omega⟩, ⟨j, by omega⟩), 1) = u ((⟨i, by omega⟩, ⟨0, by omega⟩), 1) := by
    intro j
    induction j with
    | zero => intro _ _ _; rfl
    | succ j ih =>
      intro hj i hi
      have hj0 : j ≤ ny := by omega
      have h00 := hstep 0 hnx j (by omega)
      by_cases hi0 : i = 0
      · subst hi0; exact (h00.2.2.1).trans (ih hj0 0 hi)
      · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
        have hi' := hstep i' (by omega) j (by omega)
        exact (hi'.2.2.2.1).trans (ih hj0 (i' + 1) hi)
  let δ : ℝ := u ((⟨1, by omega⟩, ⟨0, by omega⟩), 1) - u ((⟨0, by omega⟩, ⟨0, by omega⟩), 1)
  have hy_step : ∀ (i : ℕ) (hi : i < nx),
      u ((⟨i + 1, by omega⟩, ⟨0, by omega⟩), 1) - u ((⟨i, by omega⟩, ⟨0, by omega⟩), 1) = δ := by
    intro i hi
    have hshear := (hstep i hi 0 hny).2.2.2.2
    have hshear0 := (hstep 0 hnx 0 hny).2.2.2.2
    rw [hx_eq i (by omega) 1 hny, hx_eq i (by omega) 0 (Nat.zero_le _)] at hshear
    linarith
  have hx_step : ∀ (j : ℕ) (hj : j < ny),
      u ((⟨0, by omega⟩, ⟨j + 1, by omega⟩), 0) - u ((⟨0, by omega⟩, ⟨j, by omega⟩), 0) = -δ := by
    intro j hj
    have hshear := (hstep 0 hnx j hj).2.2.2.2
    rw [hy_eq j (by omega) 1 (by omega), hy_eq j (by omega) 0 (Nat.zero_le _)] at hshear
    linarith
  have hx_col : ∀ (j : ℕ) (hj : j ≤ ny),
      u ((⟨0, by omega⟩, ⟨j, by omega⟩), 0) =
        u ((⟨0, by omega⟩, ⟨0, by omega⟩), 0) - δ * (j : ℝ) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hs := hx_step j (by omega)
      have ih' := ih (by omega)
      push_cast; linarith
  have hy_row : ∀ (i : ℕ) (hi : i ≤ nx),
      u ((⟨i, by omega⟩, ⟨0, by omega⟩), 1) =
        u ((⟨0, by omega⟩, ⟨0, by omega⟩), 1) + δ * (i : ℝ) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hs := hy_step i (by omega)
      have ih' := ih (by omega)
      push_cast; linarith
  refine ⟨u ((⟨0, by omega⟩, ⟨0, by omega⟩), 0), u ((⟨0, by omega⟩, ⟨0, by omega⟩), 1), δ,
    fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [hx_eq i.1 (Nat.lt_succ_iff.mp i.2) j.1 (Nat.lt_succ_iff.mp j.2),
      hx_col j.1 (Nat.lt_succ_iff.mp j.2)]
  · rw [hy_eq j.1 (Nat.lt_succ_iff.mp j.2) i.1 (Nat.lt_succ_iff.mp i.2),
      hy_row i.1 (Nat.lt_succ_iff.mp i.2)]

/-- Global positive definiteness of the assembled coupled vector 2D plane-stress `Q_1` stiffness
matrix under any rigid-body-eliminating Dirichlet boundary conditions (`0 < nx`, `0 < ny`,
`0 < h`, `-1 < ν < 1`). -/
theorem posDef_sum_planeStressQ1GlobalElemStiffness {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny)
    (isFixed : (Fin (nx + 1) × Fin (ny + 1)) × Fin 2 → Prop)
    (hbc : IsRigidGridEliminating nx ny isFixed) {h ν : ℝ} (hh : 0 < h)
    (hν_lo : -1 < ν) (hν_hi : ν < 1) :
    (∑ e : Fin nx × Fin ny, planeStressQ1GlobalElemStiffness nx ny isFixed h ν e).PosDef := by
  classical
  have hpsd_e : ∀ e : Fin nx × Fin ny,
      (planeStressQ1GlobalElemStiffness nx ny isFixed h ν e).PosSemidef :=
    posSemidef_planeStressQ1GlobalElemStiffness nx ny isFixed h hν_lo hν_hi
  have hpsd_sum : (∑ e : Fin nx × Fin ny,
      planeStressQ1GlobalElemStiffness nx ny isFixed h ν e).PosSemidef :=
    posSemidef_sum Finset.univ fun e _ ↦ hpsd_e e
  refine PosDef.of_dotProduct_mulVec_pos hpsd_sum.isHermitian fun v hv ↦ ?_
  rw [star_trivial]
  by_contra hle; push Not at hle
  have hq : ∀ e : Fin nx × Fin ny,
      v ⬝ᵥ (planeStressQ1GlobalElemStiffness nx ny isFixed h ν e *ᵥ v) =
        (elemRestrictMatrix nx ny isFixed e *ᵥ v) ⬝ᵥ
          (planeStressQ1ElemStiffness h ν *ᵥ (elemRestrictMatrix nx ny isFixed e *ᵥ v)) :=
    fun e ↦ by
      rw [planeStressQ1GlobalElemStiffness_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        dotProduct_mulVec, vecMul_transpose, Matrix.mulVec_mulVec]
  have hsum_eq : v ⬝ᵥ ((∑ e : Fin nx × Fin ny,
      planeStressQ1GlobalElemStiffness nx ny isFixed h ν e) *ᵥ v) =
      ∑ e : Fin nx × Fin ny,
        v ⬝ᵥ (planeStressQ1GlobalElemStiffness nx ny isFixed h ν e *ᵥ v) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
  have hnn : ∀ e : Fin nx × Fin ny,
      0 ≤ v ⬝ᵥ (planeStressQ1GlobalElemStiffness nx ny isFixed h ν e *ᵥ v) := fun e ↦ by
    simpa only [star_trivial] using (hpsd_e e).dotProduct_mulVec_nonneg v
  have hzero : ∀ e : Fin nx × Fin ny,
      (elemRestrictMatrix nx ny isFixed e *ᵥ v) ⬝ᵥ
        (planeStressQ1ElemStiffness h ν *ᵥ (elemRestrictMatrix nx ny isFixed e *ᵥ v)) ≤ 0 :=
    fun e ↦ by
      rw [← hq e]
      have he_le : v ⬝ᵥ (planeStressQ1GlobalElemStiffness nx ny isFixed h ν e *ᵥ v) ≤
          ∑ e' : Fin nx × Fin ny,
            v ⬝ᵥ (planeStressQ1GlobalElemStiffness nx ny isFixed h ν e' *ᵥ v) :=
        Finset.single_le_sum (fun e' _ ↦ hnn e') (Finset.mem_univ e)
      linarith [hsum_eq]
  have hstep : ∀ (ex : ℕ) (hex : ex < nx) (ey : ℕ) (hey : ey < ny),
      let u := gridExtendZero v
      u ((⟨ex + 1, by omega⟩, ⟨ey, by omega⟩), 0) = u ((⟨ex, by omega⟩, ⟨ey, by omega⟩), 0) ∧
      u ((⟨ex + 1, by omega⟩, ⟨ey + 1, by omega⟩), 0) =
        u ((⟨ex, by omega⟩, ⟨ey + 1, by omega⟩), 0) ∧
      u ((⟨ex, by omega⟩, ⟨ey + 1, by omega⟩), 1) = u ((⟨ex, by omega⟩, ⟨ey, by omega⟩), 1) ∧
      u ((⟨ex + 1, by omega⟩, ⟨ey + 1, by omega⟩), 1) =
        u ((⟨ex + 1, by omega⟩, ⟨ey, by omega⟩), 1) ∧
      (u ((⟨ex, by omega⟩, ⟨ey + 1, by omega⟩), 0) - u ((⟨ex, by omega⟩, ⟨ey, by omega⟩), 0)) +
        (u ((⟨ex + 1, by omega⟩, ⟨ey, by omega⟩), 1) -
          u ((⟨ex, by omega⟩, ⟨ey, by omega⟩), 1)) = 0 := fun ex hex ey hey ↦ by
    have hr := zero_strain_iff_rigid hh.ne' hν_lo hν_hi (hzero (⟨ex, hex⟩, ⟨ey, hey⟩))
    simpa [elemRestrictMatrix_mulVec, elemGlobalDof] using hr
  obtain ⟨c_x, c_y, δ, hx, hy⟩ := rigid_grid_propagation hnx hny (gridExtendZero v) hstep
  have hfx : ∀ (i : Fin (nx + 1)) (j : Fin (ny + 1)),
      isFixed ((i, j), 0) → c_x - δ * (j : ℝ) = 0 := fun i j hij ↦ by
    rw [← hx i j, gridExtendZero]; simp only [hij, ↓reduceDIte]
  have hfy : ∀ (i : Fin (nx + 1)) (j : Fin (ny + 1)),
      isFixed ((i, j), 1) → c_y + δ * (i : ℝ) = 0 := fun i j hij ↦ by
    rw [← hy i j, gridExtendZero]; simp only [hij, ↓reduceDIte]
  obtain ⟨hcx, hcy, hδ⟩ := hbc c_x c_y δ hfx hfy
  apply hv
  ext ⟨⟨⟨i, j⟩, c⟩, hc⟩
  have hval : gridExtendZero v ((i, j), c) = v ⟨((i, j), c), hc⟩ := by
    simp [gridExtendZero, hc]
  rw [← hval]
  fin_cases c
  · change gridExtendZero v ((i, j), 0) = 0
    rw [hx i j, hcx, hδ, zero_mul, sub_zero]
  · change gridExtendZero v ((i, j), 1) = 0
    rw [hy i j, hcy, hδ, zero_mul, add_zero]

/-- Concrete coupled vector 2D plane-stress bilinear `Q_1` finite-element `ElasticMesh` on an
`nx × ny` square grid (`h > 0`, `-1 < ν < 1`, rigid-body-eliminating Dirichlet BCs `isFixed`). -/
noncomputable def planeStressQ1GridElasticMesh (nx ny : ℕ) (hnx : 0 < nx) (hny : 0 < ny)
    (isFixed : (Fin (nx + 1) × Fin (ny + 1)) × Fin 2 → Prop) [DecidablePred isFixed]
    (hbc : IsRigidGridEliminating nx ny isFixed) {h ν : ℝ} (hh : 0 < h)
    (hν_lo : -1 < ν) (hν_hi : ν < 1) :
    ElasticMesh (Fin nx × Fin ny) (FreeGridDof nx ny isFixed) where
  elemVol := fun _ ↦ h ^ 2
  unitStiffness := planeStressQ1GlobalElemStiffness nx ny isFixed h ν
  unitStiffness_posSemidef :=
    posSemidef_planeStressQ1GlobalElemStiffness nx ny isFixed h hν_lo hν_hi
  elemVol_pos := fun _ ↦ sq_pos_of_pos hh
  sum_unitStiffness_posDef :=
    posDef_sum_planeStressQ1GlobalElemStiffness hnx hny isFixed hbc hh hν_lo hν_hi

/-- Element volume `h ^ 2` of `planeStressQ1GridElasticMesh`. -/
theorem planeStressQ1GridElasticMesh_elemVol (nx ny : ℕ) (hnx : 0 < nx) (hny : 0 < ny)
    (isFixed : (Fin (nx + 1) × Fin (ny + 1)) × Fin 2 → Prop) [DecidablePred isFixed]
    (hbc : IsRigidGridEliminating nx ny isFixed) {h ν : ℝ} (hh : 0 < h)
    (hν_lo : -1 < ν) (hν_hi : ν < 1) (e : Fin nx × Fin ny) :
    (planeStressQ1GridElasticMesh nx ny hnx hny isFixed hbc hh hν_lo hν_hi).elemVol e =
      h ^ 2 := by
  unfold planeStressQ1GridElasticMesh; rfl

/-- Unit-modulus element stiffness matrix of `planeStressQ1GridElasticMesh`. -/
theorem planeStressQ1GridElasticMesh_unitStiffness (nx ny : ℕ) (hnx : 0 < nx) (hny : 0 < ny)
    (isFixed : (Fin (nx + 1) × Fin (ny + 1)) × Fin 2 → Prop) [DecidablePred isFixed]
    (hbc : IsRigidGridEliminating nx ny isFixed) {h ν : ℝ} (hh : 0 < h)
    (hν_lo : -1 < ν) (hν_hi : ν < 1) (e : Fin nx × Fin ny) :
    (planeStressQ1GridElasticMesh nx ny hnx hny isFixed hbc hh hν_lo hν_hi).unitStiffness e =
      planeStressQ1GlobalElemStiffness nx ny isFixed h ν e := by
  unfold planeStressQ1GridElasticMesh; rfl

end GlobalGridAssembly

section BenchmarkBoundaryConditions

/-- MBB half-symmetry Dirichlet boundary conditions on an `nx × ny` mesh: horizontal symmetry
`u_x(0, j) = 0` along the left symmetry edge and vertical roller support `u_y(nx, 0) = 0` at the
bottom-right corner. -/
def mbbHalfFixed (nx ny : ℕ) (d : (Fin (nx + 1) × Fin (ny + 1)) × Fin 2) : Prop :=
  (d.1.1.1 = 0 ∧ d.2 = 0) ∨ (d.1.1.1 = nx ∧ d.1.2.1 = 0 ∧ d.2 = 1)

/-- Decidability of `mbbHalfFixed`. -/
scoped instance instDecidablePredMbbHalfFixed (nx ny : ℕ) :
    DecidablePred (mbbHalfFixed nx ny) := fun d ↦
  inferInstanceAs (Decidable ((d.1.1.1 = 0 ∧ d.2 = 0) ∨ (d.1.1.1 = nx ∧ d.1.2.1 = 0 ∧ d.2 = 1)))

/-- Verification that `mbbHalfFixed nx ny` eliminates all 2D rigid-body modes when `0 < ny`. -/
theorem isRigidGridEliminating_mbbHalfFixed {nx ny : ℕ} (hny : 0 < ny) :
    IsRigidGridEliminating nx ny (mbbHalfFixed nx ny) := by
  intro c_x c_y δ hx hy
  have h00 := hx ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ (Or.inl ⟨rfl, rfl⟩)
  have h01 := hx ⟨0, Nat.zero_lt_succ _⟩ ⟨1, Nat.succ_lt_succ hny⟩ (Or.inl ⟨rfl, rfl⟩)
  have hr := hy ⟨nx, Nat.lt_succ_self _⟩ ⟨0, Nat.zero_lt_succ _⟩ (Or.inr ⟨rfl, rfl, rfl⟩)
  simp only [Nat.cast_zero, mul_zero, sub_zero, Nat.cast_one, mul_one] at h00 h01 hr
  have hδ : δ = 0 := by linarith
  have hcy : c_y = 0 := by rw [hδ, zero_mul, add_zero] at hr; exact hr
  exact ⟨h00, hcy, hδ⟩

/-- MBB full-beam simply-supported Dirichlet boundary conditions on an `nx × ny` mesh: pin at
the bottom-left corner `u_x(0, 0) = u_y(0, 0) = 0` and vertical roller `u_y(nx, 0) = 0` at the
bottom-right corner. -/
def mbbFullFixed (nx ny : ℕ) (d : (Fin (nx + 1) × Fin (ny + 1)) × Fin 2) : Prop :=
  (d.1.1.1 = 0 ∧ d.1.2.1 = 0) ∨ (d.1.1.1 = nx ∧ d.1.2.1 = 0 ∧ d.2 = 1)

/-- Decidability of `mbbFullFixed`. -/
scoped instance instDecidablePredMbbFullFixed (nx ny : ℕ) :
    DecidablePred (mbbFullFixed nx ny) := fun d ↦
  inferInstanceAs (Decidable ((d.1.1.1 = 0 ∧ d.1.2.1 = 0) ∨ (d.1.1.1 = nx ∧ d.1.2.1 = 0 ∧ d.2 = 1)))

/-- Verification that `mbbFullFixed nx ny` eliminates all 2D rigid-body modes when `0 < nx`. -/
theorem isRigidGridEliminating_mbbFullFixed {nx ny : ℕ} (hnx : 0 < nx) :
    IsRigidGridEliminating nx ny (mbbFullFixed nx ny) := by
  intro c_x c_y δ hx hy
  have hx0 := hx ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ (Or.inl ⟨rfl, rfl⟩)
  have hy0 := hy ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ (Or.inl ⟨rfl, rfl⟩)
  have hyr := hy ⟨nx, Nat.lt_succ_self _⟩ ⟨0, Nat.zero_lt_succ _⟩ (Or.inr ⟨rfl, rfl, rfl⟩)
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero] at hx0 hy0 hyr
  have hnx_ne : (nx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnx.ne'
  have hδ : δ = 0 := by
    have hmul : δ * (nx : ℝ) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right hnx_ne
  exact ⟨hx0, hy0, hδ⟩

/-- L-shaped beam top-edge clamping boundary conditions on an `nx × ny` mesh: both `u_x` and `u_y`
are fixed along the active top edge `y = ny`, `x ≤ k`. -/
def lShapeFixed (nx ny k : ℕ) (d : (Fin (nx + 1) × Fin (ny + 1)) × Fin 2) : Prop :=
  d.1.2.1 = ny ∧ d.1.1.1 ≤ k

/-- Decidability of `lShapeFixed`. -/
scoped instance instDecidablePredLShapeFixed (nx ny k : ℕ) :
    DecidablePred (lShapeFixed nx ny k) := fun d ↦
  inferInstanceAs (Decidable (d.1.2.1 = ny ∧ d.1.1.1 ≤ k))

/-- Verification that `lShapeFixed nx ny k` eliminates all 2D rigid-body modes when `1 ≤ k` and
`k ≤ nx`. -/
theorem isRigidGridEliminating_lShapeFixed {nx ny k : ℕ} (hk1 : 1 ≤ k) (hknx : k ≤ nx) :
    IsRigidGridEliminating nx ny (lShapeFixed nx ny k) := by
  intro c_x c_y δ hx hy
  have hx0 := hx ⟨0, Nat.zero_lt_succ _⟩ ⟨ny, Nat.lt_succ_self _⟩ ⟨rfl, Nat.zero_le k⟩
  have hy0 := hy ⟨0, Nat.zero_lt_succ _⟩ ⟨ny, Nat.lt_succ_self _⟩ ⟨rfl, Nat.zero_le k⟩
  have hy1 := hy ⟨1, Nat.succ_lt_succ (Nat.le_trans hk1 hknx)⟩ ⟨ny, Nat.lt_succ_self _⟩ ⟨rfl, hk1⟩
  simp only [Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one] at hx0 hy0 hy1
  have hδ : δ = 0 := by linarith
  have hcx : c_x = 0 := by rw [hδ, zero_mul, sub_zero] at hx0; exact hx0
  exact ⟨hcx, hy0, hδ⟩

end BenchmarkBoundaryConditions

section QuantitativeCoercivity

private lemma planeStressStiffness2D_lower_three_tenths (w : Fin 3 → ℝ) :
    (10 / 13 : ℝ) * (w 0 ^ 2 + w 1 ^ 2) + (5 / 13 : ℝ) * w 2 ^ 2 ≤
      w ⬝ᵥ (Elasticity.planeStressStiffness2D 1 (3 / 10) *ᵥ w) := by
  simp [Elasticity.planeStressStiffness2D_def, Elasticity.orthotropicVoigt2D_def,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  linarith [sq_nonneg (w 0 + w 1)]

/-- Explicit quantitative element strain coercivity bounds at `ν = 3 / 10` (`h ≠ 0`):
each edge axial difference squared is at most `6 * E_e` and the top-left corner shear difference
squared is at most `19 * E_e`, where `E_e = v ⬝ᵥ (planeStressQ1ElemStiffness h (3 / 10) *ᵥ v)`.
-/
theorem planeStressQ1ElemStiffness_strain_bounds {h : ℝ} (hh : h ≠ 0)
    (v : (Fin 2 × Fin 2) × Fin 2 → ℝ) :
    let E := v ⬝ᵥ (planeStressQ1ElemStiffness h (3 / 10) *ᵥ v)
    (v ((1, 0), 0) - v ((0, 0), 0)) ^ 2 ≤ 6 * E ∧
    (v ((1, 1), 0) - v ((0, 1), 0)) ^ 2 ≤ 6 * E ∧
    (v ((0, 1), 1) - v ((0, 0), 1)) ^ 2 ≤ 6 * E ∧
    (v ((1, 1), 1) - v ((1, 0), 1)) ^ 2 ≤ 6 * E ∧
    ((v ((0, 1), 0) - v ((0, 0), 0)) + (v ((1, 1), 1) - v ((0, 1), 1))) ^ 2 ≤ 19 * E := by
  intro E
  have hE : E = ∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1,
      (planeStressQ1RefStrainMatrix ξ η *ᵥ v) ⬝ᵥ
        (Elasticity.planeStressStiffness2D 1 (3 / 10) *ᵥ
          (planeStressQ1RefStrainMatrix ξ η *ᵥ v)) :=
    dotProduct_mulVec_planeStressQ1ElemStiffness hh (3 / 10) v
  let b0 : ℝ → ℝ → ℝ := fun ξ η ↦ (planeStressQ1RefStrainMatrix ξ η *ᵥ v) 0
  let b1 : ℝ → ℝ → ℝ := fun ξ η ↦ (planeStressQ1RefStrainMatrix ξ η *ᵥ v) 1
  let b2 : ℝ → ℝ → ℝ := fun ξ η ↦ (planeStressQ1RefStrainMatrix ξ η *ᵥ v) 2
  have hb0 : ∀ ξ η, b0 ξ η =
      (v ((1, 0), 0) - v ((0, 0), 0)) * (1 - η) +
      (v ((1, 1), 0) - v ((0, 1), 0)) * η := fun ξ η ↦ by
    simp [b0, planeStressQ1RefStrainMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, q1ShapeDx, q1ShapeDy, q1Hat1D, q1HatDeriv1D]; ring
  have hb1 : ∀ ξ η, b1 ξ η =
      (v ((0, 1), 1) - v ((0, 0), 1)) * (1 - ξ) +
      (v ((1, 1), 1) - v ((1, 0), 1)) * ξ := fun ξ η ↦ by
    simp [b1, planeStressQ1RefStrainMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, q1ShapeDx, q1ShapeDy, q1Hat1D, q1HatDeriv1D]; ring
  have hb2 : ∀ ξ η, b2 ξ η =
      ((v ((0, 1), 0) - v ((0, 0), 0)) * (1 - ξ) +
        (v ((1, 1), 0) - v ((1, 0), 0)) * ξ) +
      ((v ((1, 0), 1) - v ((0, 0), 1)) * (1 - η) +
        (v ((1, 1), 1) - v ((0, 1), 1)) * η) := fun ξ η ↦ by
    simp [b2, planeStressQ1RefStrainMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, q1ShapeDx, q1ShapeDy, q1Hat1D, q1HatDeriv1D]; ring
  let C := Elasticity.planeStressStiffness2D 1 (3 / 10)
  let w0 := refStrainB0 *ᵥ v
  let w1 := refStrainB1 *ᵥ v
  let w2 := refStrainB2 *ᵥ v
  have hrhs_eq : ∀ ξ η,
      (planeStressQ1RefStrainMatrix ξ η *ᵥ v) ⬝ᵥ (C *ᵥ (planeStressQ1RefStrainMatrix ξ η *ᵥ v)) =
      (w0 ⬝ᵥ (C *ᵥ w0) + ξ * (w0 ⬝ᵥ (C *ᵥ w1) + w1 ⬝ᵥ (C *ᵥ w0)) +
        ξ ^ 2 * (w1 ⬝ᵥ (C *ᵥ w1))) +
      (w0 ⬝ᵥ (C *ᵥ w2) + w2 ⬝ᵥ (C *ᵥ w0) +
        ξ * (w1 ⬝ᵥ (C *ᵥ w2) + w2 ⬝ᵥ (C *ᵥ w1))) * η +
      (w2 ⬝ᵥ (C *ᵥ w2)) * η ^ 2 := fun ξ η ↦ by
    dsimp only [w0, w1, w2]; exact strainQuadForm_eq_quadPoly C v ξ η
  have hrhs_int_y : ∀ ξ, IntervalIntegrable
      (fun η ↦ (planeStressQ1RefStrainMatrix ξ η *ᵥ v) ⬝ᵥ
        (C *ᵥ (planeStressQ1RefStrainMatrix ξ η *ᵥ v))) volume 0 1 := fun ξ ↦ by
    simp_rw [hrhs_eq]; exact (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hrhs_int_x : IntervalIntegrable
      (fun ξ ↦ ∫ η in (0 : ℝ)..1, (planeStressQ1RefStrainMatrix ξ η *ᵥ v) ⬝ᵥ
        (C *ᵥ (planeStressQ1RefStrainMatrix ξ η *ᵥ v))) volume 0 1 := by
    have heq : (fun ξ ↦ ∫ η in (0 : ℝ)..1, (planeStressQ1RefStrainMatrix ξ η *ᵥ v) ⬝ᵥ
          (C *ᵥ (planeStressQ1RefStrainMatrix ξ η *ᵥ v))) =
        fun ξ ↦ (w0 ⬝ᵥ (C *ᵥ w0) + (w0 ⬝ᵥ (C *ᵥ w2) + w2 ⬝ᵥ (C *ᵥ w0)) / 2 +
          (w2 ⬝ᵥ (C *ᵥ w2)) / 3) +
          ((w0 ⬝ᵥ (C *ᵥ w1) + w1 ⬝ᵥ (C *ᵥ w0)) +
          (w1 ⬝ᵥ (C *ᵥ w2) + w2 ⬝ᵥ (C *ᵥ w1)) / 2) * ξ +
          (w1 ⬝ᵥ (C *ᵥ w1)) * ξ ^ 2 := by
      ext ξ; simp_rw [hrhs_eq, quadPoly_intervalIntegral]; ring
    rw [heq]; exact (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hmono : ∀ (g : ℝ → ℝ → ℝ) (G : ℝ → ℝ),
      (∀ ξ, Continuous (g ξ)) → Continuous G →
      (∀ ξ, ∫ η in (0 : ℝ)..1, g ξ η = G ξ) →
      (∀ ξ η, g ξ η ≤ (planeStressQ1RefStrainMatrix ξ η *ᵥ v) ⬝ᵥ
        (C *ᵥ (planeStressQ1RefStrainMatrix ξ η *ᵥ v))) →
      (∫ ξ in (0 : ℝ)..1, G ξ) ≤ E := fun g G hcg hcG hG hle ↦ by
    rw [hE]
    have h1 : ∀ ξ, (∫ η in (0 : ℝ)..1, g ξ η) ≤ ∫ η in (0 : ℝ)..1,
        (planeStressQ1RefStrainMatrix ξ η *ᵥ v) ⬝ᵥ
          (C *ᵥ (planeStressQ1RefStrainMatrix ξ η *ᵥ v)) := fun ξ ↦
      intervalIntegral.integral_mono zero_le_one
        ((hcg ξ).intervalIntegrable 0 1) (hrhs_int_y ξ) (hle ξ)
    have h2 : (∫ ξ in (0 : ℝ)..1, G ξ) ≤ ∫ ξ in (0 : ℝ)..1, ∫ η in (0 : ℝ)..1,
        (planeStressQ1RefStrainMatrix ξ η *ᵥ v) ⬝ᵥ
          (C *ᵥ (planeStressQ1RefStrainMatrix ξ η *ᵥ v)) :=
      intervalIntegral.integral_mono zero_le_one (hcG.intervalIntegrable 0 1) hrhs_int_x
        fun ξ ↦ hG ξ ▸ h1 ξ
    exact h2
  let a0 := v ((1, 0), 0) - v ((0, 0), 0)
  let d0 := v ((1, 1), 0) - v ((0, 1), 0)
  have h0_bound : (10 / 13 : ℝ) * ((a0 ^ 2 + a0 * d0 + d0 ^ 2) / 3) ≤ E := by
    have hint := hmono (fun ξ η ↦ (10 / 13 : ℝ) * b0 ξ η ^ 2)
      (fun _ ↦ (10 / 13 : ℝ) * ((a0 ^ 2 + a0 * d0 + d0 ^ 2) / 3))
      (fun ξ ↦ by simp_rw [hb0]; fun_prop) continuous_const (fun ξ ↦ ?_) (fun ξ η ↦ ?_)
    · rw [intervalIntegral.integral_const, sub_zero, one_smul] at hint; exact hint
    · have hrew : (fun η ↦ (10 / 13 : ℝ) * b0 ξ η ^ 2) = fun η ↦
          (10 / 13 : ℝ) * a0 ^ 2 + (10 / 13 : ℝ) * (2 * a0 * (d0 - a0)) * η +
            (10 / 13 : ℝ) * (d0 - a0) ^ 2 * η ^ 2 := by
        ext η; rw [hb0]; change (10 / 13 : ℝ) * (a0 * (1 - η) + d0 * η) ^ 2 = _; ring
      rw [hrew, quadPoly_intervalIntegral]; ring
    · have hl := planeStressStiffness2D_lower_three_tenths (planeStressQ1RefStrainMatrix ξ η *ᵥ v)
      have hsq : (0 : ℝ) ≤ (10 / 13 : ℝ) * b1 ξ η ^ 2 + (5 / 13 : ℝ) * b2 ξ η ^ 2 := by positivity
      dsimp [b0, b1, b2] at hl hsq ⊢; linarith
  let c1 := v ((0, 1), 1) - v ((0, 0), 1)
  let d1 := v ((1, 1), 1) - v ((1, 0), 1)
  have h1_bound : (10 / 13 : ℝ) * ((c1 ^ 2 + c1 * d1 + d1 ^ 2) / 3) ≤ E := by
    have hint := hmono (fun ξ η ↦ (10 / 13 : ℝ) * b1 ξ η ^ 2)
      (fun ξ ↦ (10 / 13 : ℝ) * (c1 ^ 2 + (2 * c1 * (d1 - c1)) * ξ + (d1 - c1) ^ 2 * ξ ^ 2))
      (fun ξ ↦ by simp_rw [hb1]; fun_prop) (by fun_prop) (fun ξ ↦ ?_) (fun ξ η ↦ ?_)
    · have hint' : (10 / 13 : ℝ) * ∫ ξ in (0 : ℝ)..1,
          (c1 ^ 2 + (2 * c1 * (d1 - c1)) * ξ + (d1 - c1) ^ 2 * ξ ^ 2) ≤ E := by
        simpa only [← intervalIntegral.integral_const_mul] using hint
      rw [quadPoly_intervalIntegral] at hint'; linarith
    · simp_rw [hb1]
      rw [intervalIntegral.integral_const, sub_zero, one_smul]
      change (10 / 13 : ℝ) * (c1 * (1 - ξ) + d1 * ξ) ^ 2 = _; ring
    · have hl := planeStressStiffness2D_lower_three_tenths (planeStressQ1RefStrainMatrix ξ η *ᵥ v)
      have hsq : (0 : ℝ) ≤ (10 / 13 : ℝ) * b0 ξ η ^ 2 + (5 / 13 : ℝ) * b2 ξ η ^ 2 := by positivity
      dsimp [b0, b1, b2] at hl hsq ⊢; linarith
  let s0 := v ((0, 1), 0) - v ((0, 0), 0)
  let s1 := v ((1, 1), 0) - v ((1, 0), 0)
  let t0 := v ((1, 0), 1) - v ((0, 0), 1)
  let t1 := v ((1, 1), 1) - v ((0, 1), 1)
  let p := (s0 + s1 + t0 + t1) / 2
  let q := s1 - s0
  let r := t1 - t0
  have h2_bound : (5 / 13 : ℝ) * (p ^ 2 + q ^ 2 / 12 + r ^ 2 / 12) ≤ E := by
    have hint := hmono (fun ξ η ↦ (5 / 13 : ℝ) * b2 ξ η ^ 2)
      (fun ξ ↦ (5 / 13 : ℝ) *
        (((p - q / 2) ^ 2 + r ^ 2 / 12) + (2 * q * (p - q / 2)) * ξ + q ^ 2 * ξ ^ 2))
      (fun ξ ↦ by simp_rw [hb2]; fun_prop) (by fun_prop) (fun ξ ↦ ?_) (fun ξ η ↦ ?_)
    · have hint' : (5 / 13 : ℝ) * ∫ ξ in (0 : ℝ)..1,
          (((p - q / 2) ^ 2 + r ^ 2 / 12) + (2 * q * (p - q / 2)) * ξ + q ^ 2 * ξ ^ 2) ≤ E := by
        simpa only [← intervalIntegral.integral_const_mul] using hint
      rw [quadPoly_intervalIntegral] at hint'; linarith
    · have hrew : (fun η ↦ (5 / 13 : ℝ) * b2 ξ η ^ 2) = fun η ↦
          (5 / 13 : ℝ) * (p + q * (ξ - 1 / 2) - r / 2) ^ 2 +
          (5 / 13 : ℝ) * (2 * r * (p + q * (ξ - 1 / 2) - r / 2)) * η +
          (5 / 13 : ℝ) * r ^ 2 * η ^ 2 := by
        ext η; rw [hb2]
        change (5 / 13 : ℝ) * ((s0 * (1 - ξ) + s1 * ξ) + (t0 * (1 - η) + t1 * η)) ^ 2 = _
        dsimp only [p, q, r]; ring
      rw [hrew, quadPoly_intervalIntegral]; ring
    · have hl := planeStressStiffness2D_lower_three_tenths (planeStressQ1RefStrainMatrix ξ η *ᵥ v)
      have hsq : (0 : ℝ) ≤ (10 / 13 : ℝ) * (b0 ξ η ^ 2 + b1 ξ η ^ 2) := by positivity
      dsimp [b0, b1, b2] at hl hsq ⊢; linarith
  have hEnn : 0 ≤ E := by
    have hq : 0 ≤ (a0 ^ 2 + a0 * d0 + d0 ^ 2) / 3 := by
      linarith [sq_nonneg (a0 + d0 / 2), sq_nonneg d0]
    linarith
  have ha0 : a0 ^ 2 ≤ 4 * ((a0 ^ 2 + a0 * d0 + d0 ^ 2) / 3) := by
    linarith [sq_nonneg (a0 + 2 * d0)]
  have hd0 : d0 ^ 2 ≤ 4 * ((a0 ^ 2 + a0 * d0 + d0 ^ 2) / 3) := by
    linarith [sq_nonneg (2 * a0 + d0)]
  have hc1 : c1 ^ 2 ≤ 4 * ((c1 ^ 2 + c1 * d1 + d1 ^ 2) / 3) := by
    linarith [sq_nonneg (c1 + 2 * d1)]
  have hd1 : d1 ^ 2 ≤ 4 * ((c1 ^ 2 + c1 * d1 + d1 ^ 2) / 3) := by
    linarith [sq_nonneg (2 * c1 + d1)]
  have hst : (s0 + t1) ^ 2 ≤ 7 * (p ^ 2 + q ^ 2 / 12 + r ^ 2 / 12) := by
    have hlin : s0 + t1 = p - q / 2 + r / 2 := by dsimp only [p, q, r]; ring
    rw [hlin]
    linarith [sq_nonneg (6 * p + q / 2 - r / 2), sq_nonneg (q + r)]
  refine ⟨by change a0 ^ 2 ≤ 6 * E; linarith,
    by change d0 ^ 2 ≤ 6 * E; linarith,
    by change c1 ^ 2 ≤ 6 * E; linarith,
    by change d1 ^ 2 ≤ 6 * E; linarith,
    by change (s0 + t1) ^ 2 ≤ 19 * E; linarith⟩

private lemma planeStressQ1ElemStiffness_diag_le_two (ld : (Fin 2 × Fin 2) × Fin 2) :
    planeStressQ1ElemStiffness 1 (3 / 10) ld ld ≤ 2 := by
  let v : (Fin 2 × Fin 2) × Fin 2 → ℝ := Pi.single ld 1
  have hv : v ⬝ᵥ (planeStressQ1ElemStiffness 1 (3 / 10) *ᵥ v) =
      planeStressQ1ElemStiffness 1 (3 / 10) ld ld := by
    simp [v, dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [← hv, dotProduct_mulVec_planeStressQ1ElemStiffness one_ne_zero (3 / 10) v]
  have hle : ∀ ξ ∈ Icc (0 : ℝ) 1, ∀ η ∈ Icc (0 : ℝ) 1,
      (planeStressQ1RefStrainMatrix ξ η *ᵥ v) ⬝ᵥ
        (Elasticity.planeStressStiffness2D 1 (3 / 10) *ᵥ
          (planeStressQ1RefStrainMatrix ξ η *ᵥ v)) ≤ 2 := by
    intro ξ hξ η hη
    let w := planeStressQ1RefStrainMatrix ξ η *ᵥ v
    have hhat : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : Fin 2, q1Hat1D k t ^ 2 ≤ 1 := fun t ht k ↦ by
      fin_cases k <;> dsimp [q1Hat1D] <;> nlinarith [ht.1, ht.2]
    have hderiv : ∀ k : Fin 2, q1HatDeriv1D k ^ 2 ≤ 1 := fun k ↦ by
      fin_cases k <;> simp [q1HatDeriv1D]
    have hw_mul : ∀ a b : ℝ, a ^ 2 ≤ 1 → b ^ 2 ≤ 1 → (a * b) ^ 2 ≤ 1 := fun a b ha hb ↦ by
      nlinarith [sq_nonneg (1 - a ^ 2), mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg b)]
    have hw_sq : w 0 ^ 2 + w 1 ^ 2 ≤ 1 ∧ w 2 ^ 2 ≤ 1 ∧ w 0 * w 1 = 0 := by
      have hw_eval : ∀ r : Fin 3, w r = planeStressQ1RefStrainMatrix ξ η r ld := fun r ↦ by
        simp [w, v]
      rcases ld with ⟨⟨k1, k2⟩, c⟩
      fin_cases c
      · have hw0 : w 0 = q1ShapeDx k1 k2 ξ η := by
          rw [hw_eval 0]; simp [planeStressQ1RefStrainMatrix]
        have hw1 : w 1 = 0 := by
          rw [hw_eval 1]; simp [planeStressQ1RefStrainMatrix]
        have hw2 : w 2 = q1ShapeDy k1 k2 ξ η := by
          rw [hw_eval 2]; simp [planeStressQ1RefStrainMatrix]
        rw [hw0, hw1, hw2, q1ShapeDx, q1ShapeDy]
        refine ⟨?_, ?_, mul_zero _⟩
        · simpa [zero_pow two_ne_zero] using hw_mul _ _ (hderiv k1) (hhat η hη k2)
        · exact hw_mul _ _ (hhat ξ hξ k1) (hderiv k2)
      · have hw0 : w 0 = 0 := by
          rw [hw_eval 0]; simp [planeStressQ1RefStrainMatrix]
        have hw1 : w 1 = q1ShapeDy k1 k2 ξ η := by
          rw [hw_eval 1]; simp [planeStressQ1RefStrainMatrix]
        have hw2 : w 2 = q1ShapeDx k1 k2 ξ η := by
          rw [hw_eval 2]; simp [planeStressQ1RefStrainMatrix]
        rw [hw0, hw1, hw2, q1ShapeDx, q1ShapeDy]
        refine ⟨?_, ?_, zero_mul _⟩
        · simpa [zero_pow two_ne_zero] using hw_mul _ _ (hhat ξ hξ k1) (hderiv k2)
        · exact hw_mul _ _ (hderiv k1) (hhat η hη k2)
    have hform : w ⬝ᵥ (Elasticity.planeStressStiffness2D 1 (3 / 10) *ᵥ w) =
        (100 / 91 : ℝ) * (w 0 ^ 2 + 3 / 5 * (w 0 * w 1) + w 1 ^ 2 + 7 / 20 * w 2 ^ 2) := by
      simp [Elasticity.planeStressStiffness2D_def, Elasticity.orthotropicVoigt2D_def,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hform, hw_sq.2.2]
    linarith [hw_sq.1, hw_sq.2.1]
  let C := Elasticity.planeStressStiffness2D 1 (3 / 10)
  let w0 := refStrainB0 *ᵥ v
  let w1 := refStrainB1 *ᵥ v
  let w2 := refStrainB2 *ᵥ v
  have hrhs_eq : ∀ ξ η,
      (planeStressQ1RefStrainMatrix ξ η *ᵥ v) ⬝ᵥ (C *ᵥ (planeStressQ1RefStrainMatrix ξ η *ᵥ v)) =
      (w0 ⬝ᵥ (C *ᵥ w0) + ξ * (w0 ⬝ᵥ (C *ᵥ w1) + w1 ⬝ᵥ (C *ᵥ w0)) +
        ξ ^ 2 * (w1 ⬝ᵥ (C *ᵥ w1))) +
      (w0 ⬝ᵥ (C *ᵥ w2) + w2 ⬝ᵥ (C *ᵥ w0) +
        ξ * (w1 ⬝ᵥ (C *ᵥ w2) + w2 ⬝ᵥ (C *ᵥ w1))) * η +
      (w2 ⬝ᵥ (C *ᵥ w2)) * η ^ 2 := fun ξ η ↦ by
    dsimp only [w0, w1, w2]; exact strainQuadForm_eq_quadPoly C v ξ η
  have hinner : ∀ ξ ∈ Icc (0 : ℝ) 1,
      (∫ η in (0 : ℝ)..1, (planeStressQ1RefStrainMatrix ξ η *ᵥ v) ⬝ᵥ
        (C *ᵥ (planeStressQ1RefStrainMatrix ξ η *ᵥ v))) ≤ 2 := fun ξ hξ ↦ by
    have hint_y : IntervalIntegrable (fun η ↦ (planeStressQ1RefStrainMatrix ξ η *ᵥ v) ⬝ᵥ
        (C *ᵥ (planeStressQ1RefStrainMatrix ξ η *ᵥ v))) volume 0 1 := by
      simp_rw [hrhs_eq]; exact (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hm := intervalIntegral.integral_mono_on zero_le_one hint_y intervalIntegrable_const
      (fun η hη ↦ hle ξ hξ η hη)
    simpa using hm
  have hint_x : IntervalIntegrable (fun ξ ↦ ∫ η in (0 : ℝ)..1,
      (planeStressQ1RefStrainMatrix ξ η *ᵥ v) ⬝ᵥ
        (C *ᵥ (planeStressQ1RefStrainMatrix ξ η *ᵥ v))) volume 0 1 := by
    have heq : (fun ξ ↦ ∫ η in (0 : ℝ)..1, (planeStressQ1RefStrainMatrix ξ η *ᵥ v) ⬝ᵥ
          (C *ᵥ (planeStressQ1RefStrainMatrix ξ η *ᵥ v))) =
        fun ξ ↦ (w0 ⬝ᵥ (C *ᵥ w0) + (w0 ⬝ᵥ (C *ᵥ w2) + w2 ⬝ᵥ (C *ᵥ w0)) / 2 +
          (w2 ⬝ᵥ (C *ᵥ w2)) / 3) +
          ((w0 ⬝ᵥ (C *ᵥ w1) + w1 ⬝ᵥ (C *ᵥ w0)) +
          (w1 ⬝ᵥ (C *ᵥ w2) + w2 ⬝ᵥ (C *ᵥ w1)) / 2) * ξ +
          (w1 ⬝ᵥ (C *ᵥ w1)) * ξ ^ 2 := by
      ext ξ; simp_rw [hrhs_eq, quadPoly_intervalIntegral]; ring
    rw [heq]; exact (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hm_x := intervalIntegral.integral_mono_on zero_le_one hint_x intervalIntegrable_const hinner
  simpa using hm_x

/-- Cauchy–Schwarz inverse quadratic-form lower bound for any real symmetric positive-definite
matrix `A`: `(f ⬝ᵥ f) ^ 2 ≤ (f ⬝ᵥ (A⁻¹ *ᵥ f)) * (f ⬝ᵥ (A *ᵥ f))`. -/
theorem sq_dotProduct_le_inv_mul {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.PosDef) (f : I → ℝ) :
    (f ⬝ᵥ f) ^ 2 ≤ (f ⬝ᵥ (A⁻¹ *ᵥ f)) * (f ⬝ᵥ (A *ᵥ f)) := by
  by_cases hf : f = 0
  · subst hf; simp
  have ha_pos : 0 < f ⬝ᵥ (A *ᵥ f) := by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hf
  let t := (f ⬝ᵥ f) / (f ⬝ᵥ (A *ᵥ f))
  let w := t • f - A⁻¹ *ᵥ f
  have hw : 0 ≤ w ⬝ᵥ (A *ᵥ w) := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg w
  have hunit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAAinv : A *ᵥ (A⁻¹ *ᵥ f) = f := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
  have hsym : (A⁻¹ *ᵥ f) ⬝ᵥ (A *ᵥ f) = f ⬝ᵥ f := by
    have hsymA : A.IsSymm := hA.isHermitian
    have hvt := Matrix.vecMul_transpose A (A⁻¹ *ᵥ f)
    rw [hsymA.eq] at hvt
    rw [dotProduct_mulVec, hvt, hAAinv]
  have hexp : w ⬝ᵥ (A *ᵥ w) = t ^ 2 * (f ⬝ᵥ (A *ᵥ f)) - 2 * t * (f ⬝ᵥ f) + f ⬝ᵥ (A⁻¹ *ᵥ f) := by
    dsimp [w]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hAAinv, hsym, dotProduct_comm (A⁻¹ *ᵥ f) f]
    ring
  rw [hexp] at hw
  have hmul : 0 ≤ (t ^ 2 * (f ⬝ᵥ (A *ᵥ f)) - 2 * t * (f ⬝ᵥ f) + f ⬝ᵥ (A⁻¹ *ᵥ f)) *
      (f ⬝ᵥ (A *ᵥ f)) := mul_nonneg hw ha_pos.le
  have hsimp : (t ^ 2 * (f ⬝ᵥ (A *ᵥ f)) - 2 * t * (f ⬝ᵥ f) + f ⬝ᵥ (A⁻¹ *ᵥ f)) *
      (f ⬝ᵥ (A *ᵥ f)) = (f ⬝ᵥ (A⁻¹ *ᵥ f)) * (f ⬝ᵥ (A *ᵥ f)) - (f ⬝ᵥ f) ^ 2 := by
    dsimp [t]; field_simp [ha_pos.ne']; ring
  linarith

/-- On the `60 × 60` L-shaped coupled plane-stress mesh (`lShapeFixed 60 60 30`), the unit-modulus
diagonal stiffness entry at the loaded tip vertical DOF `dof₀ = ((60, 30), 1)` is at most `4`. -/
theorem lShape60_unit_diag_le_four :
    let dof₀ : FreeGridDof 60 60 (lShapeFixed 60 60 30) := ⟨((60, 30), 1), by decide⟩
    let f : FreeGridDof 60 60 (lShapeFixed 60 60 30) → ℝ := Pi.single dof₀ 1
    f ⬝ᵥ ((∑ e : Fin 60 × Fin 60,
      planeStressQ1GlobalElemStiffness 60 60 (lShapeFixed 60 60 30) 1 (3 / 10) e) *ᵥ f) ≤ 4 := by
  intro dof₀ f
  rw [Matrix.sum_mulVec, dotProduct_sum]
  have he_le : ∀ e : Fin 60 × Fin 60,
      f ⬝ᵥ (planeStressQ1GlobalElemStiffness 60 60 (lShapeFixed 60 60 30) 1 (3 / 10) e *ᵥ f) ≤
        if e = (⟨59, by decide⟩, ⟨29, by decide⟩) ∨
            e = (⟨59, by decide⟩, ⟨30, by decide⟩) then 2 else 0 := by
    intro e
    have hquad : f ⬝ᵥ (planeStressQ1GlobalElemStiffness 60 60 (lShapeFixed 60 60 30) 1 (3 / 10) e *ᵥ
          f) =
        (elemRestrictMatrix 60 60 (lShapeFixed 60 60 30) e *ᵥ f) ⬝ᵥ
          (planeStressQ1ElemStiffness 1 (3 / 10) *ᵥ
            (elemRestrictMatrix 60 60 (lShapeFixed 60 60 30) e *ᵥ f)) := by
      rw [planeStressQ1GlobalElemStiffness_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        dotProduct_mulVec, vecMul_transpose, Matrix.mulVec_mulVec]
    rw [hquad]
    have hv_apply : ∀ ld : (Fin 2 × Fin 2) × Fin 2,
        (elemRestrictMatrix 60 60 (lShapeFixed 60 60 30) e *ᵥ f) ld =
          if elemGlobalDof e ld = dof₀.1 then 1 else 0 := fun ld ↦ by
      rw [elemRestrictMatrix_mulVec]
      by_cases h : elemGlobalDof e ld = dof₀.1
      · have hn : ¬ lShapeFixed 60 60 30 (elemGlobalDof e ld) := h ▸ dof₀.2
        simp only [gridExtendZero, hn, ↓reduceDIte]
        rw [show (⟨elemGlobalDof e ld, hn⟩ :
          FreeGridDof 60 60 (lShapeFixed 60 60 30)) = dof₀ from Subtype.ext h]
        simp [f, h]
      · by_cases hfix : lShapeFixed 60 60 30 (elemGlobalDof e ld)
        · simp [gridExtendZero, hfix, h]
        · have hne : (⟨elemGlobalDof e ld, hfix⟩ :
              FreeGridDof 60 60 (lShapeFixed 60 60 30)) ≠ dof₀ := fun heq ↦
            h (congrArg Subtype.val heq)
          simp [gridExtendZero, hfix, f, hne, h]
    by_cases he : e = (⟨59, by decide⟩, ⟨29, by decide⟩) ∨ e = (⟨59, by decide⟩, ⟨30, by decide⟩)
    · simp only [he, ↓reduceIte]
      rcases he with rfl | rfl
      · have hsig : elemRestrictMatrix 60 60 (lShapeFixed 60 60 30)
            (⟨59, by decide⟩, ⟨29, by decide⟩) *ᵥ f = Pi.single ((1, 1), 1) 1 := by
          ext ld; rw [hv_apply ld]
          rcases ld with ⟨⟨i, j⟩, c⟩
          fin_cases i <;> fin_cases j <;> fin_cases c <;>
            simp [elemGlobalDof, dof₀, Fin.ext_iff]
        rw [hsig, Matrix.mulVec_single]
        simp only [MulOpposite.op_one, one_smul, single_dotProduct, one_mul, Matrix.col_apply]
        exact planeStressQ1ElemStiffness_diag_le_two ((1, 1), 1)
      · have hsig : elemRestrictMatrix 60 60 (lShapeFixed 60 60 30)
            (⟨59, by decide⟩, ⟨30, by decide⟩) *ᵥ f = Pi.single ((1, 0), 1) 1 := by
          ext ld; rw [hv_apply ld]
          rcases ld with ⟨⟨i, j⟩, c⟩
          fin_cases i <;> fin_cases j <;> fin_cases c <;>
            simp [elemGlobalDof, dof₀, Fin.ext_iff]
        rw [hsig, Matrix.mulVec_single]
        simp only [MulOpposite.op_one, one_smul, single_dotProduct, one_mul, Matrix.col_apply]
        exact planeStressQ1ElemStiffness_diag_le_two ((1, 0), 1)
    · simp only [he, ↓reduceIte]
      have hzero : elemRestrictMatrix 60 60 (lShapeFixed 60 60 30) e *ᵥ f = 0 := by
        ext ld; simp only [hv_apply ld, Pi.zero_apply, ite_eq_right_iff, one_ne_zero, imp_false]
        intro heq
        have h1 : e.1.1 + ld.1.1.1 = 60 := by
          have := congrArg (fun x : (Fin 61 × Fin 61) × Fin 2 ↦ x.1.1.1) heq
          simpa [elemGlobalDof, dof₀] using this
        have h2 : e.2.1 + ld.1.2.1 = 30 := by
          have := congrArg (fun x : (Fin 61 × Fin 61) × Fin 2 ↦ x.1.2.1) heq
          simpa [elemGlobalDof, dof₀] using this
        have h1_lt : e.1.1 < 60 := e.1.2
        have hld1 : ld.1.1.1 < 2 := ld.1.1.2
        have h2_lt : e.2.1 < 60 := e.2.2
        have hld2 : ld.1.2.1 < 2 := ld.1.2.2
        have he1 : e.1 = ⟨59, by decide⟩ := Fin.ext (show e.1.1 = 59 by omega)
        have h2' : e.2.1 = 29 ∨ e.2.1 = 30 := by omega
        rcases h2' with h2' | h2'
        · exact he (Or.inl (Prod.ext he1 (Fin.ext h2')))
        · exact he (Or.inr (Prod.ext he1 (Fin.ext h2')))
      rw [hzero]; simp
  calc (∑ e : Fin 60 × Fin 60,
        f ⬝ᵥ (planeStressQ1GlobalElemStiffness 60 60 (lShapeFixed 60 60 30) 1 (3 / 10) e *ᵥ f))
      ≤ ∑ e : Fin 60 × Fin 60,
          if e = (⟨59, by decide⟩, ⟨29, by decide⟩) ∨
              e = (⟨59, by decide⟩, ⟨30, by decide⟩) then (2 : ℝ) else 0 :=
        Finset.sum_le_sum fun e _ ↦ he_le e
    _ = 4 := by
        let e1 : Fin 60 × Fin 60 := (⟨59, by decide⟩, ⟨29, by decide⟩)
        let e2 : Fin 60 × Fin 60 := (⟨59, by decide⟩, ⟨30, by decide⟩)
        have hne : e1 ≠ e2 := by simp [e1, e2, Fin.ext_iff]
        have heq : ∀ e : Fin 60 × Fin 60,
            (if e = e1 ∨ e = e2 then (2 : ℝ) else 0) =
              (if e = e1 then 2 else 0) + (if e = e2 then 2 else 0) := fun e ↦ by
          by_cases h1 : e = e1
          · subst h1; simp [hne]
          · by_cases h2 : e = e2
            · subst h2; simp [hne.symm]
            · simp [h1, h2]
        rw [Finset.sum_congr rfl fun e _ ↦ heq e, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ite_true]
        norm_num

/-- Quantitative active-energy tip displacement bound on the `60 × 60` L-shaped `Q_1` mesh
(`lShapeFixed 60 60 30`, `ν = 3 / 10`, `h = 1`): for any displacement vector `v` and any
active-element energy sum `E_act` dominating all elements `(0, 30..59)` and `(0..59, 29)`,
`v ((60, 30), 1) ^ 2 ≤ 57_000_000 * E_act`. -/
theorem lShape60_disp_sq_le_activeEnergy (v : FreeGridDof 60 60 (lShapeFixed 60 60 30) → ℝ) :
    let dof₀ : FreeGridDof 60 60 (lShapeFixed 60 60 30) := ⟨((60, 30), 1), by decide⟩
    let E : Fin 60 × Fin 60 → ℝ := fun e ↦
      (elemRestrictMatrix 60 60 (lShapeFixed 60 60 30) e *ᵥ v) ⬝ᵥ
        (planeStressQ1ElemStiffness 1 (3 / 10) *ᵥ
          (elemRestrictMatrix 60 60 (lShapeFixed 60 60 30) e *ᵥ v))
    let E_act := ∑ e : Fin 60 × Fin 60, if 30 ≤ e.1.1 ∧ 30 ≤ e.2.1 then 0 else E e
    v dof₀ ^ 2 ≤ 57000000 * E_act := by
  intro dof₀ E E_act
  let u := gridExtendZero v
  let ux : ℕ → ℕ → ℝ := fun i j ↦ if h : i < 61 ∧ j < 61 then u ((⟨i, h.1⟩, ⟨j, h.2⟩), 0) else 0
  let uy : ℕ → ℕ → ℝ := fun i j ↦ if h : i < 61 ∧ j < 61 then u ((⟨i, h.1⟩, ⟨j, h.2⟩), 1) else 0
  have hEnn : ∀ e, 0 ≤ E e := fun e ↦ by
    simpa only [E, star_trivial] using
      (posSemidef_planeStressQ1ElemStiffness 1 (by norm_num) (by norm_num)).dotProduct_mulVec_nonneg
        (elemRestrictMatrix 60 60 (lShapeFixed 60 60 30) e *ᵥ v)
  have hE_act_nn : 0 ≤ E_act := Finset.sum_nonneg fun e _ ↦ by
    split_ifs <;> [exact le_rfl; exact hEnn e]
  have hstep : ∀ (ex ey : ℕ) (hex : ex < 60) (hey : ey < 60),
      let s := Real.sqrt (E (⟨ex, hex⟩, ⟨ey, hey⟩))
      |ux (ex + 1) ey - ux ex ey| ≤ 3 * s ∧
      |ux (ex + 1) (ey + 1) - ux ex (ey + 1)| ≤ 3 * s ∧
      |uy ex (ey + 1) - uy ex ey| ≤ 3 * s ∧
      |uy (ex + 1) (ey + 1) - uy (ex + 1) ey| ≤ 3 * s ∧
      |(ux ex (ey + 1) - ux ex ey) + (uy (ex + 1) (ey + 1) - uy ex (ey + 1))| ≤ 5 * s := by
    intro ex ey hex hey
    have hb := planeStressQ1ElemStiffness_strain_bounds one_ne_zero
      (elemRestrictMatrix 60 60 (lShapeFixed 60 60 30) (⟨ex, hex⟩, ⟨ey, hey⟩) *ᵥ v)
    have hloc0 : ∀ (kx ky : Fin 2),
        (elemRestrictMatrix 60 60 (lShapeFixed 60 60 30) (⟨ex, hex⟩, ⟨ey, hey⟩) *ᵥ v)
          ((kx, ky), 0) = ux (ex + kx.1) (ey + ky.1) := fun kx ky ↦ by
      rw [elemRestrictMatrix_mulVec]
      have h1 : ex + kx.1 < 61 := by have := kx.2; omega
      have h2 : ey + ky.1 < 61 := by have := ky.2; omega
      simp only [ux, h1, h2, and_self, ↓reduceDIte, u]; rfl
    have hloc1 : ∀ (kx ky : Fin 2),
        (elemRestrictMatrix 60 60 (lShapeFixed 60 60 30) (⟨ex, hex⟩, ⟨ey, hey⟩) *ᵥ v)
          ((kx, ky), 1) = uy (ex + kx.1) (ey + ky.1) := fun kx ky ↦ by
      rw [elemRestrictMatrix_mulVec]
      have h1 : ex + kx.1 < 61 := by have := kx.2; omega
      have h2 : ey + ky.1 < 61 := by have := ky.2; omega
      simp only [uy, h1, h2, and_self, ↓reduceDIte, u]; rfl
    simp only [hloc0, hloc1, Fin.val_zero, Fin.val_one, add_zero] at hb
    have hE0 := hEnn (⟨ex, hex⟩, ⟨ey, hey⟩)
    have hsq3 : ∀ x : ℝ, x ^ 2 ≤ 6 * E (⟨ex, hex⟩, ⟨ey, hey⟩) →
        |x| ≤ 3 * Real.sqrt (E (⟨ex, hex⟩, ⟨ey, hey⟩)) := fun x hx ↦ by
      have hx9 : x ^ 2 ≤ (3 * Real.sqrt (E (⟨ex, hex⟩, ⟨ey, hey⟩))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hE0]; linarith
      exact abs_le.mpr (abs_le_of_sq_le_sq' hx9 (by positivity))
    have hsq5 : ∀ x : ℝ, x ^ 2 ≤ 19 * E (⟨ex, hex⟩, ⟨ey, hey⟩) →
        |x| ≤ 5 * Real.sqrt (E (⟨ex, hex⟩, ⟨ey, hey⟩)) := fun x hx ↦ by
      have hx25 : x ^ 2 ≤ (5 * Real.sqrt (E (⟨ex, hex⟩, ⟨ey, hey⟩))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hE0]; linarith
      exact abs_le.mpr (abs_le_of_sq_le_sq' hx25 (by positivity))
    exact ⟨hsq3 _ hb.1, hsq3 _ hb.2.1, hsq3 _ hb.2.2.1, hsq3 _ hb.2.2.2.1, hsq5 _ hb.2.2.2.2⟩
  let colTerm : ℕ → ℝ := fun m ↦
    if hm : m < 60 then Real.sqrt (E (⟨0, by decide⟩, ⟨m, hm⟩)) else 0
  let rowTerm : ℕ → ℝ := fun r ↦
    if hr : r < 60 then Real.sqrt (E (⟨r, hr⟩, ⟨29, by decide⟩)) else 0
  let Scol : ℝ := ∑ m ∈ Finset.Ico 30 60, colTerm m
  let Srow : ℝ := ∑ r ∈ Finset.range 60, rowTerm r
  have hcol_le : Scol ≤ 6 * Real.sqrt E_act := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico 30 60) (fun _ ↦ (1 : ℝ)) colTerm
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    let f : Finset.Ico 30 60 ↪ Fin 60 × Fin 60 :=
      ⟨fun m ↦ (⟨0, by decide⟩, ⟨m.1, (Finset.mem_Ico.mp m.2).2⟩),
        fun a b hab ↦ Subtype.ext (by simpa [Fin.ext_iff] using congrArg (fun p ↦ p.2.1) hab)⟩
    have hsum_sq : ∑ m ∈ Finset.Ico 30 60, colTerm m ^ 2 ≤ E_act := by
      calc ∑ m ∈ Finset.Ico 30 60, colTerm m ^ 2
          = ∑ m ∈ (Finset.Ico 30 60).attach,
              if 30 ≤ (f m).1.1 ∧ 30 ≤ (f m).2.1 then 0 else E (f m) := by
            rw [← Finset.sum_attach]; refine Finset.sum_congr rfl fun m _ ↦ ?_
            simp [colTerm, (Finset.mem_Ico.mp m.2).2, f, Real.sq_sqrt (hEnn _)]
        _ ≤ E_act := by
            rw [← Finset.sum_map _ f (fun e ↦ if 30 ≤ e.1.1 ∧ 30 ≤ e.2.1 then 0 else E e)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦ by
              split_ifs <;> [exact le_rfl; exact hEnn e]
    have hcard : (Finset.Ico 30 60).card = 30 := by decide
    rw [hcard] at hcs
    have h36 : Scol ^ 2 ≤ (6 * Real.sqrt E_act) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hE_act_nn]
      have h1 : Scol ^ 2 ≤ 30 * E_act := by
        simpa [Scol] using hcs.trans (mul_le_mul_of_nonneg_left hsum_sq (by norm_num))
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h36
  have hrow_le : Srow ≤ 8 * Real.sqrt E_act := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range 60) (fun _ ↦ (1 : ℝ)) rowTerm
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_range] at hcs
    let f : Finset.range 60 ↪ Fin 60 × Fin 60 :=
      ⟨fun r ↦ (⟨r.1, Finset.mem_range.mp r.2⟩, ⟨29, by decide⟩),
        fun a b hab ↦ Subtype.ext (by simpa [Fin.ext_iff] using congrArg (fun p ↦ p.1.1) hab)⟩
    have hsum_sq : ∑ r ∈ Finset.range 60, rowTerm r ^ 2 ≤ E_act := by
      calc ∑ r ∈ Finset.range 60, rowTerm r ^ 2
          = ∑ r ∈ (Finset.range 60).attach,
              if 30 ≤ (f r).1.1 ∧ 30 ≤ (f r).2.1 then 0 else E (f r) := by
            rw [← Finset.sum_attach]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp [rowTerm, Finset.mem_range.mp r.2, f, Real.sq_sqrt (hEnn _)]
        _ ≤ E_act := by
            rw [← Finset.sum_map _ f (fun e ↦ if 30 ≤ e.1.1 ∧ 30 ≤ e.2.1 then 0 else E e)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦ by
              split_ifs <;> [exact le_rfl; exact hEnn e]
    have h64 : Srow ^ 2 ≤ (8 * Real.sqrt E_act) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hE_act_nn]
      have h1 : Srow ^ 2 ≤ 60 * E_act := by
        simpa [Srow] using hcs.trans (mul_le_mul_of_nonneg_left hsum_sq (by norm_num))
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h64
  have hrow_sub : ∀ n : ℕ, n ≤ 60 → ∑ r ∈ Finset.range n, rowTerm r ≤ Srow := fun n hn ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      fun r _ _ ↦ by dsimp [rowTerm]; split_ifs <;> positivity
  have hcol_ind : ∀ k : ℕ, k ≤ 30 →
      |uy 0 (60 - k)| ≤ 3 * ∑ m ∈ Finset.Ico (60 - k) 60, colTerm m ∧
      |uy 1 (60 - k) - uy 0 (60 - k)| ≤ 6 * ∑ m ∈ Finset.Ico (60 - k) 60, colTerm m := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : uy 0 60 = 0 := by simp [uy, u, gridExtendZero, lShapeFixed]
      have h1 : uy 1 60 = 0 := by simp [uy, u, gridExtendZero, lShapeFixed]
      simp [h0, h1]
    | succ k ih =>
      intro hk
      obtain ⟨ih0, ihdiff⟩ := ih (by omega)
      have hm60 : 60 - (k + 1) < 60 := by omega
      have hnext : 60 - (k + 1) + 1 = 60 - k := by omega
      have hico : Finset.Ico (60 - (k + 1)) 60 =
          insert (60 - (k + 1)) (Finset.Ico (60 - k) 60) := by
        ext m; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      have hsum_ins : ∑ m ∈ Finset.Ico (60 - (k + 1)) 60, colTerm m =
          colTerm (60 - (k + 1)) + ∑ m ∈ Finset.Ico (60 - k) 60, colTerm m := by
        rw [hico, Finset.sum_insert (by simp; omega)]
      have hs := hstep 0 (60 - (k + 1)) (by decide) hm60
      rw [hnext] at hs
      have hct : colTerm (60 - (k + 1)) =
          Real.sqrt (E (⟨0, by decide⟩, ⟨60 - (k + 1), hm60⟩)) := by
        dsimp only [colTerm]; split_ifs; rfl
      refine ⟨abs_le.mpr
          ⟨by linarith [abs_le.mp hs.2.2.1, abs_le.mp ih0, hsum_ins, hct],
            by linarith [abs_le.mp hs.2.2.1, abs_le.mp ih0, hsum_ins, hct]⟩,
        abs_le.mpr
          ⟨by linarith [abs_le.mp hs.2.2.1, abs_le.mp hs.2.2.2.1, abs_le.mp ihdiff, hsum_ins, hct],
            by linarith [abs_le.mp hs.2.2.1, abs_le.mp hs.2.2.2.1, abs_le.mp ihdiff, hsum_ins,
              hct]⟩⟩
  obtain ⟨hu030_raw, hudiff30_raw⟩ := hcol_ind 30 le_rfl
  have hu030 : |uy 0 30| ≤ 3 * Scol := hu030_raw
  have hudiff30 : |uy 1 30 - uy 0 30| ≤ 6 * Scol := hudiff30_raw
  have hrow_shear : ∀ i : ℕ, i ≤ 59 →
      |ux i 30 - ux i 29| ≤ 6 * Scol + 5 * rowTerm 0 + 6 * ∑ r ∈ Finset.range i, rowTerm r := by
    intro i
    induction i with
    | zero =>
      intro _
      have hs0 := (hstep 0 29 (by decide) (by decide)).2.2.2.2
      have hrt0 : rowTerm 0 = Real.sqrt (E (⟨0, by decide⟩, ⟨29, by decide⟩)) := by
        simp [rowTerm]
      simp only [Nat.reduceAdd, zero_add, ← hrt0] at hs0
      simp only [Finset.sum_range_zero, mul_zero, add_zero]
      exact abs_le.mpr ⟨by linarith [abs_le.mp hs0, abs_le.mp hudiff30],
        by linarith [abs_le.mp hs0, abs_le.mp hudiff30]⟩
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      have hs := hstep i 29 (by omega) (by decide)
      have hrt : rowTerm i = Real.sqrt (E (⟨i, by omega⟩, ⟨29, by decide⟩)) := by
        have hi60 : i < 60 := by omega
        simp [rowTerm, hi60]
      simp only [Nat.reduceAdd, ← hrt] at hs
      rw [Finset.sum_range_succ]
      exact abs_le.mpr ⟨by linarith [abs_le.mp hs.1, abs_le.mp hs.2.1, abs_le.mp ih'],
        by linarith [abs_le.mp hs.1, abs_le.mp hs.2.1, abs_le.mp ih']⟩
  have hrow_y : ∀ i : ℕ, i ≤ 60 →
      |uy i 30| ≤ 3 * Scol + (i : ℝ) * (6 * Scol + 5 * rowTerm 0 + 6 * Srow) +
          5 * ∑ r ∈ Finset.range i, rowTerm r := by
    intro i
    induction i with
    | zero => intro _; simp [hu030]
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      have hsh := hrow_shear i (by omega)
      have hsub := hrow_sub i (by omega)
      have hsh' : |ux i 30 - ux i 29| ≤ 6 * Scol + 5 * rowTerm 0 + 6 * Srow := by linarith
      have hs := (hstep i 29 (by omega) (by decide)).2.2.2.2
      have hrt : rowTerm i = Real.sqrt (E (⟨i, by omega⟩, ⟨29, by decide⟩)) := by
        have hi60 : i < 60 := by omega
        simp [rowTerm, hi60]
      simp only [Nat.reduceAdd, ← hrt] at hs
      rw [Finset.sum_range_succ]; push_cast
      exact abs_le.mpr ⟨by linarith [abs_le.mp ih', abs_le.mp hsh', abs_le.mp hs],
        by linarith [abs_le.mp ih', abs_le.mp hsh', abs_le.mp hs]⟩
  have h60 := hrow_y 60 le_rfl
  have hrt0_le : rowTerm 0 ≤ Srow := by
    have hnn : ∀ r ∈ Finset.range 60, 0 ≤ rowTerm r := fun r _ ↦ by
      dsimp [rowTerm]; split_ifs <;> positivity
    exact Finset.single_le_sum hnn (by decide)
  have hrow_60 : ∑ r ∈ Finset.range 60, rowTerm r = Srow := rfl
  rw [hrow_60] at h60
  norm_num at h60
  have hu_dof : uy 60 30 = v dof₀ := by simp [uy, u, gridExtendZero, dof₀, dof₀.2]
  have hfinal_abs : |v dof₀| ≤ 7500 * Real.sqrt E_act := by
    rw [← hu_dof]; linarith [h60, hcol_le, hrow_le, hrt0_le, Real.sqrt_nonneg E_act]
  have hsq : v dof₀ ^ 2 ≤ (7500 * Real.sqrt E_act) ^ 2 := by
    rw [← sq_abs (v dof₀)]; exact pow_le_pow_left₀ (abs_nonneg _) hfinal_abs 2
  rw [mul_pow, Real.sq_sqrt hE_act_nn] at hsq
  linarith

end QuantitativeCoercivity
end Papers.arxiv_2112_14802

end
