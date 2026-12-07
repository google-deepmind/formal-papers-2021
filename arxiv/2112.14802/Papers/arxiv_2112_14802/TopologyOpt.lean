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

public import PaperLib.Analysis.Elasticity.PlaneVoigt
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Galerkin
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Deterministic and Reliability-Based Continuum Topology Optimization

Formalization of SIMP material interpolation, 2D isotropic plane-stress and bilinear `Q_1` finite
element stiffness assembly, Loewner monotonicity and convexity of structural compliance, the cone
density filter, deterministic topology optimization (DTO), reliability-index-approach RBTO, and
monotonicity of optimal volume with respect to reliability target and Young's modulus bounds.

## Main declarations
- `simpModulus`, `simpModulus_lt_mul`, `planeStressStiffness2D_simpModulus`,
  `voigtElasticBilinForm`, `q1CellUnitStiffness`: SIMP interpolation, plane-stress scaling, and
  Galerkin/Voigt/`Q_1` element stiffness connections.
- `ElasticMesh`, `planeStressTwoElemMesh`, `q1GridElasticMesh`, `meshVolume`, `volumeFraction`,
  `assembledStiffness`, `equilibriumDisp`, `structuralCompliance`: finite-element mesh carrier,
  plane-stress and `Q_1` witnesses, positive definiteness, unique equilibrium, compliance
  antitonicity/convexity, and single-point-load displacement antitonicity.
- `coneFilterWeight`, `filteredDensity`, `forall_meshVolume_filteredDensity_eq_iff`: cone density
  filter, box-constraint preservation, and volume-preservation characterization.
- `IsAdmissibleDensity`, `IsDtoFeasible`, `dispLimitState`, `IsRbtoRiaFeasible`,
  `targetFailureProb`, `optimalDtoVolume`, `optimalRbtoVolume`,
  `optimalRbtoVolume_mono_reliability`, `optimalRbtoVolume_single_antitone_modulus`: DTO and RBTO
  RIA formulations and monotonic dependence of optimal volume on reliability and Young's modulus.

## Source correspondence
- `rbto.tex` (`arXiv:2112.14802v1`): DTO formulation, SIMP material
  interpolation, density filter, RBTO RIA formulation, uniform CDF Young's modulus mapping, plane
  stress setting, and optimization monotonicity trends in reliability index and modulus upper bound.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2112_14802
open Matrix MeasureTheory ProbabilityTheory Set
open scoped MatrixOrder

/-! ### SIMP Material Interpolation and 2D Plane-Stress Element Stiffness -/

section SimpMaterial

/-- SIMP effective Young's modulus `ρ ^ p * E₀`. -/
noncomputable def simpModulus (ρ E₀ p : ℝ) : ℝ := ρ ^ p * E₀
/-- Definitional expansion of `simpModulus`. -/
theorem simpModulus_def (ρ E₀ p : ℝ) : simpModulus ρ E₀ p = ρ ^ p * E₀ := by rfl
/-- Evaluating `simpModulus` at unit density `ρ = 1` recovers `E₀`. -/
@[simp, grind =] theorem simpModulus_one_left (E₀ p : ℝ) : simpModulus 1 E₀ p = E₀ := by
  simp [simpModulus_def]
/-- Evaluating `simpModulus` at a natural-number exponent agrees with `ρ ^ n * E₀`. -/
@[simp, grind =] theorem simpModulus_natCast (ρ E₀ : ℝ) (n : ℕ) :
    simpModulus ρ E₀ (n : ℝ) = ρ ^ n * E₀ := by simp [simpModulus_def]
/-- Evaluating `simpModulus` at exponent `p = 1` yields `ρ * E₀`. -/
@[simp, grind =] theorem simpModulus_one_right (ρ E₀ : ℝ) :
    simpModulus ρ E₀ 1 = ρ * E₀ := by simp [simpModulus_def]
/-- Evaluating `simpModulus` at exponent `p = 0` yields `E₀`. -/
@[simp, grind =] theorem simpModulus_zero_exp (ρ E₀ : ℝ) :
    simpModulus ρ E₀ 0 = E₀ := by simp [simpModulus_def]
/-- Evaluating `simpModulus` at zero nominal modulus yields `0`. -/
@[simp, grind =] theorem simpModulus_zero_modulus (ρ p : ℝ) :
    simpModulus ρ 0 p = 0 := by simp [simpModulus_def]
/-- Evaluating `simpModulus` at zero density with nonzero exponent yields `0`. -/
theorem simpModulus_zero_left (E₀ : ℝ) {p : ℝ} (hp : p ≠ 0) :
    simpModulus 0 E₀ p = 0 := by simp [simpModulus_def, Real.zero_rpow hp]
/-- Nonnegativity of `simpModulus` for nonnegative density and modulus. -/
theorem simpModulus_nonneg {ρ E₀ p : ℝ} (hρ : 0 ≤ ρ) (hE : 0 ≤ E₀) : 0 ≤ simpModulus ρ E₀ p :=
  mul_nonneg (Real.rpow_nonneg hρ p) hE
/-- Strict positivity of `simpModulus` for strictly positive density and modulus. -/
theorem simpModulus_pos {ρ E₀ p : ℝ} (hρ : 0 < ρ) (hE : 0 < E₀) : 0 < simpModulus ρ E₀ p :=
  mul_pos (Real.rpow_pos_of_pos hρ p) hE
/-- Monotonicity of `simpModulus` in density `ρ` when `0 ≤ E₀` and `0 ≤ p`. -/
theorem simpModulus_mono_density {ρ₁ ρ₂ E₀ p : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) (hE : 0 ≤ E₀)
    (hp : 0 ≤ p) : simpModulus ρ₁ E₀ p ≤ simpModulus ρ₂ E₀ p :=
  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hρ₁ hρ hp) hE
/-- Monotonicity of `simpModulus` in nominal Young's modulus `E₀` when `0 ≤ ρ`. -/
theorem simpModulus_mono_modulus {ρ E₁ E₂ p : ℝ} (hρ : 0 ≤ ρ) (hE : E₁ ≤ E₂) :
    simpModulus ρ E₁ p ≤ simpModulus ρ E₂ p := mul_le_mul_of_nonneg_left hE (Real.rpow_nonneg hρ p)
/-- Joint monotonicity of `simpModulus` in density and nominal Young's modulus. -/
theorem simpModulus_mono {ρ₁ ρ₂ E₁ E₂ p : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) (hE₁ : 0 ≤ E₁)
    (hE : E₁ ≤ E₂) (hp : 0 ≤ p) : simpModulus ρ₁ E₁ p ≤ simpModulus ρ₂ E₂ p :=
  (simpModulus_mono_density hρ₁ hρ hE₁ hp).trans (simpModulus_mono_modulus (hρ₁.trans hρ) hE)
/-- SIMP penalization inequality: for `ρ ∈ (0, 1)`, `E₀ > 0`, and `p > 1`, intermediate
densities satisfy `simpModulus ρ E₀ p < ρ * E₀`. -/
theorem simpModulus_lt_mul {ρ E₀ p : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hE : 0 < E₀) (hp : 1 < p) :
    simpModulus ρ E₀ p < ρ * E₀ :=
  mul_lt_mul_of_pos_right (by simpa using Real.rpow_lt_rpow_of_exponent_gt hρ.1 hρ.2 hp) hE

/-- SIMP-scaled isotropic plane-stress Voigt stiffness matrix factors out `ρ ^ p`. -/
theorem planeStressStiffness2D_simpModulus (ρ E₀ p ν : ℝ) :
    Elasticity.planeStressStiffness2D (simpModulus ρ E₀ p) ν =
      (ρ ^ p) • Elasticity.planeStressStiffness2D E₀ ν := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Elasticity.planeStressStiffness2D_def, simpModulus_def] <;> ring
/-- Positive-definiteness criterion for SIMP-scaled plane-stress stiffness (`0 < ρ`, `0 < E₀`). -/
theorem posDef_planeStressStiffness2D_simpModulus_iff {ρ E₀ p ν : ℝ} (hρ : 0 < ρ) (hE : 0 < E₀) :
    (Elasticity.planeStressStiffness2D (simpModulus ρ E₀ p) ν).PosDef ↔ -1 < ν ∧ ν < 1 := by
  rw [Elasticity.posDef_planeStressStiffness2D_iff]; exact and_iff_right (simpModulus_pos hρ hE)
/-- Rotational invariance of the SIMP-scaled isotropic plane-stress stiffness matrix. -/
theorem rotateStiffness2D_planeStressStiffness2D_simpModulus {ρ E₀ p ν : ℝ} (h1 : ν ≠ 1)
    (hm1 : ν ≠ -1) (θ : ℝ) :
    Elasticity.rotateStiffness2D (Elasticity.planeStressStiffness2D (simpModulus ρ E₀ p) ν) θ =
      Elasticity.planeStressStiffness2D (simpModulus ρ E₀ p) ν :=
  Elasticity.rotateStiffness2D_planeStressStiffness2D h1 hm1 θ
/-- Exact inverse relation between SIMP-scaled plane-stress stiffness and compliance matrices. -/
theorem planeStressStiffness2D_simpModulus_mul_compliance {ρ E₀ p ν : ℝ} (hρ : 0 < ρ) (hE : 0 < E₀)
    (h1 : ν ≠ 1) (hm1 : ν ≠ -1) :
    Elasticity.planeStressStiffness2D (simpModulus ρ E₀ p) ν *
        Elasticity.planeStressCompliance2D (simpModulus ρ E₀ p) ν = 1 :=
  Elasticity.planeStressStiffness2D_mul_compliance (simpModulus_pos hρ hE).ne' h1 hm1
/-- Linear elasticity bilinear form `(u, v) ↦ (B v)ᵀ C (B u)` induced by a Voigt
strain-displacement matrix `B` and constitutive matrix `C`. -/
noncomputable def voigtElasticBilinForm {Dof : Type*} [Fintype Dof]
    (B : Matrix (Fin 3) Dof ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    (Dof → ℝ) →ₗ[ℝ] (Dof → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ (B *ᵥ v) ⬝ᵥ (C *ᵥ (B *ᵥ u)))
    (fun _ _ _ ↦ by simp only [mulVec_add, dotProduct_add])
    (fun _ _ _ ↦ by simp only [mulVec_smul, dotProduct_smul, smul_eq_mul])
    (fun _ _ _ ↦ by simp only [mulVec_add, add_dotProduct])
    (fun _ _ _ ↦ by simp only [mulVec_smul, smul_dotProduct, smul_eq_mul])
/-- Definitional unfolding of `voigtElasticBilinForm`. -/
theorem voigtElasticBilinForm_def {Dof : Type*} [Fintype Dof] (B : Matrix (Fin 3) Dof ℝ)
    (C : Matrix (Fin 3) (Fin 3) ℝ) (u v : Dof → ℝ) :
    voigtElasticBilinForm B C u v = (B *ᵥ v) ⬝ᵥ (C *ᵥ (B *ᵥ u)) := by rfl
/-- Evaluation formula for `voigtElasticBilinForm`. -/
@[simp, grind =] theorem voigtElasticBilinForm_apply {Dof : Type*} [Fintype Dof]
    (B : Matrix (Fin 3) Dof ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) (u v : Dof → ℝ) :
    voigtElasticBilinForm B C u v = (B *ᵥ v) ⬝ᵥ (C *ᵥ (B *ᵥ u)) := by rfl
/-- The Galerkin stiffness matrix of `voigtElasticBilinForm B C` on the standard nodal basis
equals `Bᵀ * C * B`. -/
theorem galerkinStiffness_voigtElasticBilinForm {Dof : Type*} [Fintype Dof] [DecidableEq Dof]
    (B : Matrix (Fin 3) Dof ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.galerkinStiffness (voigtElasticBilinForm B C) (fun j ↦ Pi.single j 1) =
      Bᵀ * C * B := by
  ext i j
  simp only [Matrix.galerkinStiffness_apply, voigtElasticBilinForm_apply, Matrix.mul_apply,
    Matrix.transpose_apply, dotProduct, mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  rw [Finset.sum_comm]; simp only [Finset.sum_mul, mul_assoc]
/-- Every Voigt element stiffness matrix `Bᵀ * C * B` is positive semidefinite when `C.PosDef`. -/
theorem posSemidef_transpose_mul_mul_of_posDef {Dof : Type*}
    (B : Matrix (Fin 3) Dof ℝ) {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : C.PosDef) :
    (Bᵀ * C * B).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hC.posSemidef.conjTranspose_mul_mul_same B
/-- Every isotropic plane-stress Voigt element stiffness matrix
`Bᵀ * planeStressStiffness2D E₀ ν * B` is positive semidefinite for `E₀ > 0` and `-1 < ν < 1`. -/
theorem posSemidef_transpose_mul_planeStressStiffness2D_mul {Dof : Type*}
    (B : Matrix (Fin 3) Dof ℝ) {E₀ ν : ℝ} (hE : 0 < E₀) (hν_lo : -1 < ν) (hν_hi : ν < 1) :
    (Bᵀ * Elasticity.planeStressStiffness2D E₀ ν * B).PosSemidef :=
  posSemidef_transpose_mul_mul_of_posDef B
    ((Elasticity.posDef_planeStressStiffness2D_iff E₀ ν).mpr ⟨hE, hν_lo, hν_hi⟩)
/-- Scaling identity for the SIMP-modulated Voigt plane-stress element stiffness matrix. -/
theorem simpModulus_smul_voigtElementStiffness {Dof : Type*} (B : Matrix (Fin 3) Dof ℝ)
    (ρ E₀ p ν : ℝ) :
    Bᵀ * Elasticity.planeStressStiffness2D (simpModulus ρ E₀ p) ν * B =
      (ρ ^ p) • (Bᵀ * Elasticity.planeStressStiffness2D E₀ ν * B) := by
  rw [planeStressStiffness2D_simpModulus, Matrix.mul_smul, Matrix.smul_mul]
/-- Cell-level unit-modulus stiffness matrix for cell `(k, l)` in a uniform 2D `Q_1` mesh. -/
noncomputable def q1CellUnitStiffness (m : ℕ) (x₀ h : ℝ) (k l : Fin (m + 1)) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  Matrix.of fun p q ↦
    ∫ x in gridNode1D x₀ h k.1..gridNode1D x₀ h (k.1 + 1),
      ∫ y in gridNode1D x₀ h l.1..gridNode1D x₀ h (l.1 + 1),
        q1CellDx k l p x₀ h y * q1CellDx k l q x₀ h y +
          q1CellDy k l p x₀ h x * q1CellDy k l q x₀ h x
/-- Definitional unfolding of `q1CellUnitStiffness`. -/
theorem q1CellUnitStiffness_def (m : ℕ) (x₀ h : ℝ) (k l : Fin (m + 1)) :
    q1CellUnitStiffness m x₀ h k l = Matrix.of fun p q ↦
      ∫ x in gridNode1D x₀ h k.1..gridNode1D x₀ h (k.1 + 1),
        ∫ y in gridNode1D x₀ h l.1..gridNode1D x₀ h (l.1 + 1),
          q1CellDx k l p x₀ h y * q1CellDx k l q x₀ h y +
            q1CellDy k l p x₀ h x * q1CellDy k l q x₀ h x := by rfl
/-- Entry formula for `q1CellUnitStiffness`. -/
@[simp, grind =] theorem q1CellUnitStiffness_apply (m : ℕ) (x₀ h : ℝ) (k l : Fin (m + 1))
    (p q : Fin m × Fin m) :
    q1CellUnitStiffness m x₀ h k l p q =
      ∫ x in gridNode1D x₀ h k.1..gridNode1D x₀ h (k.1 + 1),
        ∫ y in gridNode1D x₀ h l.1..gridNode1D x₀ h (l.1 + 1),
          q1CellDx k l p x₀ h y * q1CellDx k l q x₀ h y +
            q1CellDy k l p x₀ h x * q1CellDy k l q x₀ h x := by rfl
/-- Symmetry of each cell-level `Q_1` unit stiffness matrix. -/
theorem isSymm_q1CellUnitStiffness (m : ℕ) (x₀ h : ℝ) (k l : Fin (m + 1)) :
    (q1CellUnitStiffness m x₀ h k l).IsSymm :=
  IsSymm.ext fun _ _ ↦ by
    simp only [q1CellUnitStiffness_apply]; congr 1; ext x; congr 1; ext y; ring
private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hf_rest : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfun : (fun x ↦ ∑ j ∈ s, f j x) = ∑ j ∈ s, f j := by ext x; simp
    have hsum : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b := by
      rw [hfun]; exact IntervalIntegrable.sum s hf_rest
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum, ih hf_rest]
private lemma sum_sum_integral_mul_nonneg {ι : Type*} [Fintype ι]
    (φ : ι → ℝ → ℝ) (hφ : ∀ i, Continuous (φ i)) {a b : ℝ} (hab : a ≤ b) (v : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * (v j * ∫ t in a..b, φ i t * φ j t) := by
  have hint : ∀ i j, IntervalIntegrable (fun t ↦ (v i * φ i t) * (v j * φ j t)) volume a b :=
    fun i j ↦ ((continuous_const.mul (hφ i)).mul
      (continuous_const.mul (hφ j))).intervalIntegrable _ _
  have hterm : ∀ i j, v i * (v j * ∫ t in a..b, φ i t * φ j t) =
      ∫ t in a..b, (v i * φ i t) * (v j * φ j t) := fun i j ↦ by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1; ext t; ring
  simp_rw [hterm]
  have hinner : ∀ i, (∑ j, ∫ t in a..b, (v i * φ i t) * (v j * φ j t)) =
      ∫ t in a..b, ∑ j, (v i * φ i t) * (v j * φ j t) := fun i ↦
    (intervalIntegral_sum Finset.univ _ _ _ fun j _ ↦ hint i j).symm
  simp_rw [hinner]
  rw [← intervalIntegral_sum Finset.univ _ _ _ fun i _ ↦ by
    have hfun : (fun t ↦ ∑ j, v i * φ i t * (v j * φ j t)) =
        ∑ j, (fun t ↦ v i * φ i t * (v j * φ j t)) := by ext t; simp
    rw [hfun]; exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint i j]
  refine intervalIntegral.integral_nonneg hab fun t _ ↦ ?_
  have hsq : (∑ i, ∑ j, (v i * φ i t) * (v j * φ j t)) = (∑ i, v i * φ i t) ^ 2 := by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
  simpa only [Finset.sum_apply, hsq] using sq_nonneg (∑ i, v i * φ i t)
/-- Every cell-level `Q_1` unit stiffness matrix is positive semidefinite for `0 ≤ h`. -/
theorem posSemidef_q1CellUnitStiffness (m : ℕ) (x₀ : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (k l : Fin (m + 1)) : (q1CellUnitStiffness m x₀ h k l).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_q1CellUnitStiffness m x₀ h k l)) fun v ↦ ?_
  have hk := gridNode1D_mono x₀ hh (Nat.le_succ k.1)
  have hl := gridNode1D_mono x₀ hh (Nat.le_succ l.1)
  let xk := gridNode1D x₀ h k.1; let xk1 := gridNode1D x₀ h (k.1 + 1)
  let yl := gridNode1D x₀ h l.1; let yl1 := gridNode1D x₀ h (l.1 + 1)
  have hentry : ∀ p q, q1CellUnitStiffness m x₀ h k l p q =
      (h * ∫ y in yl..yl1, q1CellDx k l p x₀ h y * q1CellDx k l q x₀ h y) +
      (h * ∫ x in xk..xk1, q1CellDy k l p x₀ h x * q1CellDy k l q x₀ h x) := fun p q ↦ by
    have hin : ∀ x, (∫ y in yl..yl1, q1CellDx k l p x₀ h y * q1CellDx k l q x₀ h y +
          q1CellDy k l p x₀ h x * q1CellDy k l q x₀ h x) =
        (∫ y in yl..yl1, q1CellDx k l p x₀ h y * q1CellDx k l q x₀ h y) +
        h * (q1CellDy k l p x₀ h x * q1CellDy k l q x₀ h x) := fun x ↦ by
      rw [intervalIntegral.integral_add
        (f := fun y ↦ q1CellDx k l p x₀ h y * q1CellDx k l q x₀ h y)
        (g := fun _ ↦ q1CellDy k l p x₀ h x * q1CellDy k l q x₀ h x)
        (((continuous_q1CellDx k l p x₀ h).mul (continuous_q1CellDx k l q x₀ h)).intervalIntegrable
          _ _) (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, gridNode1D_sub_self]
    rw [q1CellUnitStiffness_apply]
    change (∫ x in xk..xk1, ∫ y in yl..yl1,
      q1CellDx k l p x₀ h y * q1CellDx k l q x₀ h y +
        q1CellDy k l p x₀ h x * q1CellDy k l q x₀ h x) = _
    simp_rw [hin]
    rw [intervalIntegral.integral_add
      (f := fun _ ↦ ∫ y in yl..yl1, q1CellDx k l p x₀ h y * q1CellDx k l q x₀ h y)
      (g := fun x ↦ h * (q1CellDy k l p x₀ h x * q1CellDy k l q x₀ h x))
      (continuous_const.intervalIntegrable _ _) ((continuous_const.mul
        ((continuous_q1CellDy k l p x₀ h).mul
          (continuous_q1CellDy k l q x₀ h))).intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, gridNode1D_sub_self,
      intervalIntegral.integral_const_mul]
  have hdecomp : star v ⬝ᵥ (q1CellUnitStiffness m x₀ h k l *ᵥ v) =
      (h * ∑ p, ∑ q, v p * (v q * ∫ y in yl..yl1,
        q1CellDx k l p x₀ h y * q1CellDx k l q x₀ h y)) +
      (h * ∑ p, ∑ q, v p * (v q * ∫ x in xk..xk1,
        q1CellDy k l p x₀ h x * q1CellDy k l q x₀ h x)) := by
    simp only [star_trivial, dotProduct, mulVec, hentry]
    have hrow : ∀ p : Fin m × Fin m,
        v p * ∑ q, ((h * ∫ y in yl..yl1, q1CellDx k l p x₀ h y * q1CellDx k l q x₀ h y) +
          (h * ∫ x in xk..xk1, q1CellDy k l p x₀ h x * q1CellDy k l q x₀ h x)) * v q =
        (∑ q, h * (v p * (v q * ∫ y in yl..yl1, q1CellDx k l p x₀ h y * q1CellDx k l q x₀ h y))) +
        (∑ q, h * (v p * (v q * ∫ x in xk..xk1, q1CellDy k l p x₀ h x * q1CellDy k l q x₀ h x))) :=
      fun p ↦ by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ by ring
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hdecomp]
  exact add_nonneg
    (mul_nonneg hh (sum_sum_integral_mul_nonneg _ (fun p ↦ continuous_q1CellDx k l p x₀ h) hl v))
    (mul_nonneg hh (sum_sum_integral_mul_nonneg _ (fun p ↦ continuous_q1CellDy k l p x₀ h) hk v))
/-- Summing `q1CellUnitStiffness` over all cells `(k, l)` equals `Matrix.q1Stiffness2D m h`. -/
theorem sum_q1CellUnitStiffness_eq_q1Stiffness2D (m : ℕ) (x₀ h : ℝ) :
    ∑ e : Fin (m + 1) × Fin (m + 1), q1CellUnitStiffness m x₀ h e.1 e.2 =
      Matrix.q1Stiffness2D m h := by
  have hvar := Matrix.q1VarStiffness2D_const m x₀ h 1
  rw [one_smul] at hvar; rw [← hvar]; ext p q
  rw [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.q1VarStiffness2D_apply]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
    simp [q1CellUnitStiffness_apply]

private lemma poissonTridiagEigenvalue_two_val (k : Fin 2) :
    poissonTridiagEigenvalue 2 k = if k = 0 then 1 else 3 := by
  rw [poissonTridiagEigenvalue_apply]; fin_cases k
  · rw [show Real.pi * ((0 : ℕ) + 1 : ℝ) / ((2 : ℕ) + 1 : ℝ) = Real.pi / 3 by ring,
      Real.cos_pi_div_three]; norm_num
  · rw [show Real.pi * ((1 : ℕ) + 1 : ℝ) / ((2 : ℕ) + 1 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num

private lemma massTridiagEigenvalue_two_val (k : Fin 2) :
    massTridiagEigenvalue 2 k = if k = 0 then 5 else 3 := by
  rw [massTridiagEigenvalue_apply]; fin_cases k
  · rw [show Real.pi * ((0 : ℕ) + 1 : ℝ) / ((2 : ℕ) + 1 : ℝ) = Real.pi / 3 by ring,
      Real.cos_pi_div_three]; norm_num
  · rw [show Real.pi * ((1 : ℕ) + 1 : ℝ) / ((2 : ℕ) + 1 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num

/-- Exact spectrum of `q1Stiffness2D 2 1`: `5 / 3` at mode `(0, 0)` and `3` at the other three
modes. -/
theorem q1Stiffness2DEigenvalue_two_one (k : Fin 2 × Fin 2) :
    q1Stiffness2DEigenvalue 2 1 k = if k = (0, 0) then 5 / 3 else 3 := by
  rw [q1Stiffness2DEigenvalue_eq_of_ne_zero 2 one_ne_zero k,
    poissonTridiagEigenvalue_two_val, poissonTridiagEigenvalue_two_val,
    massTridiagEigenvalue_two_val, massTridiagEigenvalue_two_val]
  rcases k with ⟨k₁, k₂⟩; fin_cases k₁ <;> fin_cases k₂ <;> norm_num

private lemma inv_q1Stiffness2D_two_one_eq :
    (Matrix.q1Stiffness2D 2 1)⁻¹ =
      Matrix.dstMatrix2D 2 *
        Matrix.diagonal (fun k ↦ (Matrix.q1Stiffness2DEigenvalue 2 1 k)⁻¹) *
        Matrix.dstMatrix2D 2 := by
  let S := Matrix.dstMatrix2D 2; let K := Matrix.q1Stiffness2D 2 1
  let d := Matrix.q1Stiffness2DEigenvalue 2 1
  have hK : K = S * Matrix.diagonal d * S := by
    calc K = (S * S) * K * (S * S) := by rw [Matrix.dstMatrix2D_mul_self]; simp
      _ = S * ((S * K * S) * S) := by
          rw [Matrix.mul_assoc S S K, Matrix.mul_assoc S (S * K) (S * S),
            ← Matrix.mul_assoc (S * K) S S]
      _ = S * Matrix.diagonal d * S := by
          rw [Matrix.dstMatrix2D_mul_q1Stiffness2D_mul_dstMatrix2D 2 1, ← Matrix.mul_assoc]
  refine Matrix.inv_eq_right_inv ?_
  have hd : Matrix.diagonal d * Matrix.diagonal (fun k ↦ (d k)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ (Matrix.q1Stiffness2DEigenvalue_pos 2 one_ne_zero i).ne'
    · simp [hij]
  calc K * (S * Matrix.diagonal (fun k ↦ (d k)⁻¹) * S)
      = S * (Matrix.diagonal d * (Matrix.diagonal (fun k ↦ (d k)⁻¹) * S)) := by
          rw [hK]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc S S, Matrix.dstMatrix2D_mul_self, Matrix.one_mul]
    _ = 1 := by
          rw [← Matrix.mul_assoc (Matrix.diagonal d), hd, Matrix.one_mul,
            Matrix.dstMatrix2D_mul_self]

private lemma dotProduct_inv_q1Stiffness2D_two_one_spectral (f : Fin 2 × Fin 2 → ℝ) :
    f ⬝ᵥ ((Matrix.q1Stiffness2D 2 1)⁻¹ *ᵥ f) =
        ∑ k, (Matrix.q1Stiffness2DEigenvalue 2 1 k)⁻¹ * (Matrix.dstMatrix2D 2 *ᵥ f) k ^ 2 ∧
      f ⬝ᵥ f = ∑ k, (Matrix.dstMatrix2D 2 *ᵥ f) k ^ 2 := by
  let S := Matrix.dstMatrix2D 2
  let Dinv := Matrix.diagonal (fun k ↦ (Matrix.q1Stiffness2DEigenvalue 2 1 k)⁻¹)
  have hS_symm : Sᵀ = S := Matrix.transpose_dstMatrix2D 2
  refine ⟨?_, ?_⟩
  · have hmul : (S * Dinv * S) *ᵥ f = S *ᵥ (Dinv *ᵥ (S *ᵥ f)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [inv_q1Stiffness2D_two_one_eq, show S * Dinv * S = Matrix.dstMatrix2D 2 * Dinv * S from rfl,
      hmul, dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_symm]
    simp only [Dinv, dotProduct, mulVec_diagonal, sq]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  · have hdot : (S *ᵥ f) ⬝ᵥ (S *ᵥ f) = f ⬝ᵥ f := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_symm, Matrix.mulVec_mulVec,
        Matrix.dstMatrix2D_mul_self, Matrix.one_mulVec]
    simpa [dotProduct, sq] using hdot.symm

/-- Spectral upper bound `f ⬝ᵥ ((q1Stiffness2D 2 1)⁻¹ *ᵥ f) ≤ (3 / 5) * (f ⬝ᵥ f)` on `Fin 2 ×
Fin 2`. -/
theorem dotProduct_inv_q1Stiffness2D_two_one_le (f : Fin 2 × Fin 2 → ℝ) :
    f ⬝ᵥ ((Matrix.q1Stiffness2D 2 1)⁻¹ *ᵥ f) ≤ (3 / 5) * (f ⬝ᵥ f) := by
  obtain ⟨hq, hn⟩ := dotProduct_inv_q1Stiffness2D_two_one_spectral f
  rw [hq, hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [q1Stiffness2DEigenvalue_two_one]; split_ifs <;> norm_num

/-- Spectral lower bound `(1 / 3) * (f ⬝ᵥ f) ≤ f ⬝ᵥ ((q1Stiffness2D 2 1)⁻¹ *ᵥ f)` on `Fin 2 ×
Fin 2`. -/
theorem le_dotProduct_inv_q1Stiffness2D_two_one (f : Fin 2 × Fin 2 → ℝ) :
    (1 / 3) * (f ⬝ᵥ f) ≤ f ⬝ᵥ ((Matrix.q1Stiffness2D 2 1)⁻¹ *ᵥ f) := by
  obtain ⟨hq, hn⟩ := dotProduct_inv_q1Stiffness2D_two_one_spectral f
  rw [hq, hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [q1Stiffness2DEigenvalue_two_one]; split_ifs <;> norm_num

end SimpMaterial

/-! ### Assembled Finite-Element Stiffness, Equilibrium, Compliance, and Loewner Order -/

section ElasticAssembly

/-- Finite-element structural mesh carrier with positive element volumes, positive semidefinite
unit-modulus element stiffness matrices, and positive definite unit-modulus global assembly. -/
@[ext]
structure ElasticMesh (Elem Dof : Type*) [Fintype Elem] [Fintype Dof] [DecidableEq Dof] where
  /-- Positive volume of each finite element. -/
  elemVol : Elem → ℝ
  /-- Unit-modulus symmetric positive semidefinite element stiffness matrix in global DOFs. -/
  unitStiffness : Elem → Matrix Dof Dof ℝ
  /-- Each element stiffness matrix is symmetric positive semidefinite. -/
  unitStiffness_posSemidef : ∀ e, (unitStiffness e).PosSemidef
  /-- Each element has strictly positive volume. -/
  elemVol_pos : ∀ e, 0 < elemVol e
  /-- The unit-modulus global stiffness assembly is symmetric positive definite. -/
  sum_unitStiffness_posDef : (∑ e, unitStiffness e).PosDef

attribute [inherit_doc ElasticMesh] ElasticMesh.mk

/-- Concrete multi-DOF isotropic plane-stress Voigt mesh (`ν = 3/10`, `E₀ = 1`) with two coupled
elements on three global DOFs whose individual element matrices are singular (`¬ PosDef`) while
their global assembly is positive definite. -/
noncomputable def planeStressTwoElemMesh : ElasticMesh (Fin 2) (Fin 3) :=
  let C0 : Matrix (Fin 3) (Fin 3) ℝ := Elasticity.planeStressStiffness2D 1 (3 / 10)
  let B0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![-1, 1, 0], ![0, 0, 0]]
  let B1 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 0], ![0, 1, -1], ![0, 0, 1]]
  let B : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := ![B0, B1]
  have hC0 : C0.PosDef :=
    (Elasticity.posDef_planeStressStiffness2D_iff 1 (3 / 10)).mpr (by norm_num)
  { elemVol := ![1, 2]
    unitStiffness := fun e ↦ (B e)ᵀ * C0 * B e
    unitStiffness_posSemidef := fun e ↦ posSemidef_transpose_mul_mul_of_posDef (B e) hC0
    elemVol_pos := fun e ↦ by fin_cases e <;> norm_num
    sum_unitStiffness_posDef := by
      refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr ?_) fun v hv ↦ ?_
      · exact (posSemidef_sum Finset.univ fun e _ ↦
          posSemidef_transpose_mul_mul_of_posDef (B e) hC0).isHermitian.isSymm
      · rw [star_trivial, Fin.sum_univ_two]
        have hq : ∀ e : Fin 2, dotProduct v (((B e)ᵀ * C0 * B e) *ᵥ v) =
            dotProduct (B e *ᵥ v) (C0 *ᵥ (B e *ᵥ v)) := fun e ↦ by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
            Matrix.mulVec_mulVec]
        rw [Matrix.add_mulVec, dotProduct_add, hq 0, hq 1]
        have hnn : ∀ e, 0 ≤ dotProduct (B e *ᵥ v) (C0 *ᵥ (B e *ᵥ v)) := fun e ↦ by
          simpa only [star_trivial] using hC0.posSemidef.dotProduct_mulVec_nonneg (B e *ᵥ v)
        by_contra hle; push Not at hle
        have hBe : ∀ e, B e *ᵥ v = 0 := fun e ↦ by
          by_contra hnz; have hp := hC0.dotProduct_mulVec_pos hnz
          rw [star_trivial] at hp
          fin_cases e
          · have hp0 : 0 < dotProduct (B 0 *ᵥ v) (C0 *ᵥ (B 0 *ᵥ v)) := hp
            linarith [hnn 0, hnn 1]
          · have hp1 : 0 < dotProduct (B 1 *ᵥ v) (C0 *ᵥ (B 1 *ᵥ v)) := hp
            linarith [hnn 0, hnn 1]
        have hv0 : v 0 = 0 := by
          simpa [B, B0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (hBe 0) 0
        have hv1 : v 1 = 0 := by
          simpa [B, B0, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv0] using
            congrFun (hBe 0) 1
        have hv2 : v 2 = 0 := by
          simpa [B, B1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (hBe 1) 2
        exact hv (funext fun i ↦ by fin_cases i <;> assumption) }
/-- Concrete instantiation of `ElasticMesh` on a uniform 2D `Q_1` bilinear finite element grid. -/
noncomputable def q1GridElasticMesh (m : ℕ) (x₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    ElasticMesh (Fin (m + 1) × Fin (m + 1)) (Fin m × Fin m) where
  elemVol := fun _ ↦ h ^ 2
  unitStiffness := fun e ↦ q1CellUnitStiffness m x₀ h e.1 e.2
  unitStiffness_posSemidef := fun e ↦ posSemidef_q1CellUnitStiffness m x₀ hh.le e.1 e.2
  elemVol_pos := fun _ ↦ sq_pos_of_pos hh
  sum_unitStiffness_posDef := by
    rw [sum_q1CellUnitStiffness_eq_q1Stiffness2D]; exact Matrix.posDef_q1Stiffness2D m hh
/-- Each element stiffness matrix of `planeStressTwoElemMesh` is singular (`¬ PosDef`), so
positive definiteness arises genuinely from global assembly. -/
theorem not_posDef_planeStressTwoElemMesh_unitStiffness (e : Fin 2) :
    ¬ (planeStressTwoElemMesh.unitStiffness e).PosDef := by
  intro hpd; fin_cases e
  · have hpos := hpd.diag_pos (i := (2 : Fin 3))
    simp [planeStressTwoElemMesh, Matrix.mul_apply, Fin.sum_univ_three] at hpos
  · have hpos := hpd.diag_pos (i := (0 : Fin 3))
    simp [planeStressTwoElemMesh, Matrix.mul_apply, Fin.sum_univ_three] at hpos
/-- Loewner order monotonicity of quadratic forms `f ⬝ᵥ (A *ᵥ f)`. -/
theorem dotProduct_mulVec_le_of_le {Dof : Type*} [Fintype Dof] {A B : Matrix Dof Dof ℝ}
    (hab : A ≤ B) (f : Dof → ℝ) : f ⬝ᵥ (A *ᵥ f) ≤ f ⬝ᵥ (B *ᵥ f) := by
  have hnn := (Matrix.le_iff.mp hab).dotProduct_mulVec_nonneg f
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnn; exact hnn

section MeshVolumeAndCompliance

variable {Elem Dof : Type*} [Fintype Elem] [Fintype Dof] [DecidableEq Dof]

/-- Total structural material volume `V(ρ) = ∑ e, elemVol e * ρ e`. -/
def meshVolume (M : ElasticMesh Elem Dof) (ρ : Elem → ℝ) : ℝ := ∑ e, M.elemVol e * ρ e
/-- Definitional unfolding of `meshVolume`. -/
theorem meshVolume_def (M : ElasticMesh Elem Dof) (ρ : Elem → ℝ) :
    meshVolume M ρ = ∑ e, M.elemVol e * ρ e := by rfl
/-- Total volume of a nonempty finite element mesh is strictly positive. -/
theorem totalElemVol_pos [Nonempty Elem] (M : ElasticMesh Elem Dof) : 0 < ∑ e, M.elemVol e :=
  Finset.sum_pos (fun e _ ↦ M.elemVol_pos e) Finset.univ_nonempty
/-- Nonnegativity of `meshVolume` for nonnegative element densities. -/
theorem meshVolume_nonneg (M : ElasticMesh Elem Dof) {ρ : Elem → ℝ} (hρ : ∀ e, 0 ≤ ρ e) :
    0 ≤ meshVolume M ρ := Finset.sum_nonneg fun e _ ↦ mul_nonneg (M.elemVol_pos e).le (hρ e)
/-- Monotonicity of `meshVolume` in the element density field `ρ`. -/
theorem meshVolume_mono (M : ElasticMesh Elem Dof) {ρ₁ ρ₂ : Elem → ℝ}
    (hρ : ∀ e, ρ₁ e ≤ ρ₂ e) : meshVolume M ρ₁ ≤ meshVolume M ρ₂ :=
  Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (hρ e) (M.elemVol_pos e).le
/-- Evaluation of `meshVolume` on a constant density field. -/
@[simp] theorem meshVolume_const (M : ElasticMesh Elem Dof) (c : ℝ) :
    meshVolume M (fun _ ↦ c) = (∑ e, M.elemVol e) * c := by
  simp [meshVolume_def M, Finset.sum_mul]
/-- Additivity of `meshVolume`. -/
theorem meshVolume_add (M : ElasticMesh Elem Dof) (ρ₁ ρ₂ : Elem → ℝ) :
    meshVolume M (ρ₁ + ρ₂) = meshVolume M ρ₁ + meshVolume M ρ₂ := by
  simp [meshVolume_def M, mul_add, Finset.sum_add_distrib]
/-- Scalar homogeneity of `meshVolume`. -/
theorem meshVolume_smul (M : ElasticMesh Elem Dof) (c : ℝ) (ρ : Elem → ℝ) :
    meshVolume M (c • ρ) = c * meshVolume M ρ := by
  simp only [meshVolume_def M, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by ring
/-- Volume fraction `meshVolume M ρ / ∑ e, M.elemVol e` of a design `ρ`. -/
noncomputable def volumeFraction (M : ElasticMesh Elem Dof) (ρ : Elem → ℝ) : ℝ :=
  meshVolume M ρ / ∑ e, M.elemVol e
/-- Definitional unfolding of `volumeFraction`. -/
theorem volumeFraction_def (M : ElasticMesh Elem Dof) (ρ : Elem → ℝ) :
    volumeFraction M ρ = meshVolume M ρ / ∑ e, M.elemVol e := by rfl
/-- Monotonicity of `volumeFraction` in the element density field `ρ`. -/
theorem volumeFraction_mono (M : ElasticMesh Elem Dof) {ρ₁ ρ₂ : Elem → ℝ}
    (hρ : ∀ e, ρ₁ e ≤ ρ₂ e) : volumeFraction M ρ₁ ≤ volumeFraction M ρ₂ :=
  div_le_div_of_nonneg_right (meshVolume_mono M hρ)
    (Finset.sum_nonneg fun e _ ↦ (M.elemVol_pos e).le)
/-- Volume fraction preserves componentwise density box bounds `[ρmin, 1]` on nonempty meshes. -/
theorem volumeFraction_mem_Icc [Nonempty Elem] (M : ElasticMesh Elem Dof) {ρmin : ℝ}
    {ρ : Elem → ℝ} (hρ : ∀ e, ρ e ∈ Icc ρmin 1) : volumeFraction M ρ ∈ Icc ρmin 1 := by
  have htot := totalElemVol_pos M
  have hlo : (∑ e, M.elemVol e) * ρmin ≤ meshVolume M ρ := by
    simpa only [meshVolume_const] using meshVolume_mono M (fun e ↦ (hρ e).1)
  have hhi : meshVolume M ρ ≤ (∑ e, M.elemVol e) * 1 := by
    simpa only [meshVolume_const] using meshVolume_mono M (fun e ↦ (hρ e).2)
  exact ⟨(le_div_iff₀ htot).mpr (by linarith), (div_le_iff₀ htot).mpr (by linarith)⟩
/-- Global assembled SIMP stiffness `∑ e, simpModulus (ρ e) (E e) p • unitStiffness e`. -/
noncomputable def assembledStiffness (M : ElasticMesh Elem Dof) (p : ℝ) (ρ E : Elem → ℝ) :
    Matrix Dof Dof ℝ := ∑ e, simpModulus (ρ e) (E e) p • M.unitStiffness e
/-- Definitional unfolding of `assembledStiffness`. -/
theorem assembledStiffness_def (M : ElasticMesh Elem Dof) (p : ℝ) (ρ E : Elem → ℝ) :
    assembledStiffness M p ρ E = ∑ e, simpModulus (ρ e) (E e) p • M.unitStiffness e := by rfl
/-- Symmetry of the global assembled stiffness matrix. -/
theorem assembledStiffness_isSymm (M : ElasticMesh Elem Dof) (p : ℝ) (ρ E : Elem → ℝ) :
    (assembledStiffness M p ρ E).IsSymm := by
  have hps : ∀ e, (simpModulus (ρ e) (E e) p • M.unitStiffness e).IsSymm := fun e ↦
    (M.unitStiffness_posSemidef e).isHermitian.isSymm.smul _
  rw [assembledStiffness_def, IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun e _ ↦ (hps e).eq
/-- Positive semidefiniteness of `assembledStiffness` for nonnegative density and modulus fields. -/
theorem assembledStiffness_posSemidef (M : ElasticMesh Elem Dof) (p : ℝ) {ρ E : Elem → ℝ}
    (hρ : ∀ e, 0 ≤ ρ e) (hE : ∀ e, 0 ≤ E e) : (assembledStiffness M p ρ E).PosSemidef :=
  posSemidef_sum Finset.univ fun e _ ↦
    (M.unitStiffness_posSemidef e).smul (simpModulus_nonneg (hρ e) (hE e))
/-- Loewner lower bound comparing `assembledStiffness` to a uniform-modulus scaled assembly. -/
theorem assembledStiffness_loewner_lower_bound (M : ElasticMesh Elem Dof) {p ρmin Emin : ℝ}
    (hp : 0 ≤ p) (hρmin : 0 ≤ ρmin) (hEmin : 0 ≤ Emin) {ρ E : Elem → ℝ}
    (hρ : ∀ e, ρmin ≤ ρ e) (hE : ∀ e, Emin ≤ E e) :
    simpModulus ρmin Emin p • (∑ e, M.unitStiffness e) ≤ assembledStiffness M p ρ E := by
  rw [Matrix.le_iff, assembledStiffness_def, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine posSemidef_sum Finset.univ fun e _ ↦ ?_; rw [← sub_smul]
  exact (M.unitStiffness_posSemidef e).smul
    (sub_nonneg.mpr (simpModulus_mono hρmin (hρ e) hEmin (hE e) hp))
/-- `assembledStiffness M p ρ E` is PD when `ρ` and `E` have strictly positive lower bounds. -/
theorem assembledStiffness_posDef (M : ElasticMesh Elem Dof) {p ρmin Emin : ℝ} (hp : 0 ≤ p)
    (hρmin : 0 < ρmin) (hEmin : 0 < Emin) {ρ E : Elem → ℝ}
    (hρ : ∀ e, ρmin ≤ ρ e) (hE : ∀ e, Emin ≤ E e) : (assembledStiffness M p ρ E).PosDef := by
  have hlow := M.sum_unitStiffness_posDef.smul (simpModulus_pos (p := p) hρmin hEmin)
  have hle := assembledStiffness_loewner_lower_bound M hp hρmin.le hEmin.le hρ hE
  simpa only [add_sub_cancel] using hlow.add_posSemidef (Matrix.le_iff.mp hle)
/-- `assembledStiffness M p ρ E` is PD when `0 ≤ p` and `ρ`, `E` are everywhere positive. -/
theorem assembledStiffness_posDef_of_pos (M : ElasticMesh Elem Dof) {p : ℝ} (hp : 0 ≤ p)
    {ρ E : Elem → ℝ} (hρ : ∀ e, 0 < ρ e) (hE : ∀ e, 0 < E e) :
    (assembledStiffness M p ρ E).PosDef := by
  by_cases hne : (Finset.univ : Finset Elem).Nonempty
  · exact assembledStiffness_posDef M hp
      ((Finset.lt_inf'_iff hne).mpr fun e _ ↦ hρ e) ((Finset.lt_inf'_iff hne).mpr fun e _ ↦ hE e)
      (fun e ↦ Finset.inf'_le ρ (Finset.mem_univ e)) (fun e ↦ Finset.inf'_le E (Finset.mem_univ e))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simpa [assembledStiffness_def, hne] using M.sum_unitStiffness_posDef
/-- Joint Loewner monotonicity of `assembledStiffness` in density `ρ` and Young's modulus `E`. -/
theorem assembledStiffness_mono (M : ElasticMesh Elem Dof) {p : ℝ} (hp : 0 ≤ p)
    {ρ₁ ρ₂ E₁ E₂ : Elem → ℝ} (hρ₁ : ∀ e, 0 ≤ ρ₁ e) (hρ : ∀ e, ρ₁ e ≤ ρ₂ e)
    (hE₁ : ∀ e, 0 ≤ E₁ e) (hE : ∀ e, E₁ e ≤ E₂ e) :
    assembledStiffness M p ρ₁ E₁ ≤ assembledStiffness M p ρ₂ E₂ := by
  rw [Matrix.le_iff, assembledStiffness_def, assembledStiffness_def, ← Finset.sum_sub_distrib]
  refine posSemidef_sum Finset.univ fun e _ ↦ ?_; rw [← sub_smul]
  exact (M.unitStiffness_posSemidef e).smul
    (sub_nonneg.mpr (simpModulus_mono (hρ₁ e) (hρ e) (hE₁ e) (hE e) hp))
/-- Loewner monotonicity of `assembledStiffness` in element density `ρ`. -/
theorem assembledStiffness_mono_density (M : ElasticMesh Elem Dof) {p : ℝ} (hp : 0 ≤ p)
    {ρ₁ ρ₂ E : Elem → ℝ} (hρ₁ : ∀ e, 0 ≤ ρ₁ e) (hρ : ∀ e, ρ₁ e ≤ ρ₂ e) (hE : ∀ e, 0 ≤ E e) :
    assembledStiffness M p ρ₁ E ≤ assembledStiffness M p ρ₂ E :=
  assembledStiffness_mono M hp hρ₁ hρ hE (fun _ ↦ le_rfl)
/-- Loewner monotonicity of `assembledStiffness` in element Young's modulus `E`. -/
theorem assembledStiffness_mono_modulus (M : ElasticMesh Elem Dof) {p : ℝ} (hp : 0 ≤ p)
    {ρ E₁ E₂ : Elem → ℝ} (hρ : ∀ e, 0 ≤ ρ e) (hE₁ : ∀ e, 0 ≤ E₁ e) (hE : ∀ e, E₁ e ≤ E₂ e) :
    assembledStiffness M p ρ E₁ ≤ assembledStiffness M p ρ E₂ :=
  assembledStiffness_mono M hp hρ (fun _ ↦ le_rfl) hE₁ hE
/-- Affinity of `assembledStiffness` in density `ρ` at penalization exponent `p = 1`. -/
theorem assembledStiffness_one_convexComb (M : ElasticMesh Elem Dof) (t : ℝ) (ρ₁ ρ₂ E : Elem → ℝ) :
    assembledStiffness M 1 (fun e ↦ (1 - t) * ρ₁ e + t * ρ₂ e) E =
      (1 - t) • assembledStiffness M 1 ρ₁ E + t • assembledStiffness M 1 ρ₂ E := by
  simp only [assembledStiffness_def M, simpModulus_one_right, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [smul_smul, smul_smul, ← add_smul]; congr 1; ring
/-- Affinity of `assembledStiffness` in Young's modulus `E` for arbitrary penalization `p`. -/
theorem assembledStiffness_modulus_convexComb (M : ElasticMesh Elem Dof) (p t : ℝ)
    (ρ E₁ E₂ : Elem → ℝ) :
    assembledStiffness M p ρ (fun e ↦ (1 - t) * E₁ e + t * E₂ e) =
      (1 - t) • assembledStiffness M p ρ E₁ + t • assembledStiffness M p ρ E₂ := by
  simp only [assembledStiffness_def M, simpModulus_def, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [smul_smul, smul_smul, ← add_smul]; congr 1; ring
/-- Nodal equilibrium displacement vector `u(ρ, E) = K(ρ, E)⁻¹ f` for external load `f`. -/
noncomputable def equilibriumDisp (M : ElasticMesh Elem Dof) (p : ℝ) (ρ E : Elem → ℝ)
    (f : Dof → ℝ) : Dof → ℝ := (assembledStiffness M p ρ E)⁻¹ *ᵥ f
/-- Definitional unfolding of `equilibriumDisp`. -/
theorem equilibriumDisp_def (M : ElasticMesh Elem Dof) (p : ℝ) (ρ E : Elem → ℝ) (f : Dof → ℝ) :
    equilibriumDisp M p ρ E f = (assembledStiffness M p ρ E)⁻¹ *ᵥ f := by rfl
/-- When `assembledStiffness M p ρ E` is PD, `equilibriumDisp` solves `K(ρ, E) u = f`. -/
theorem assembledStiffness_mulVec_equilibriumDisp (M : ElasticMesh Elem Dof) {p : ℝ}
    {ρ E : Elem → ℝ} (hK : (assembledStiffness M p ρ E).PosDef) (f : Dof → ℝ) :
    assembledStiffness M p ρ E *ᵥ equilibriumDisp M p ρ E f = f := by
  let _ : Invertible (assembledStiffness M p ρ E) := hK.isUnit.invertible
  rw [equilibriumDisp_def, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
/-- Existence and uniqueness of equilibrium `K(ρ, E) u = f` when `assembledStiffness` is PD. -/
theorem existsUnique_equilibrium_eq (M : ElasticMesh Elem Dof) {p : ℝ} {ρ E : Elem → ℝ}
    (hK : (assembledStiffness M p ρ E).PosDef) (f : Dof → ℝ) :
    ∃! u : Dof → ℝ, assembledStiffness M p ρ E *ᵥ u = f :=
  ⟨equilibriumDisp M p ρ E f, assembledStiffness_mulVec_equilibriumDisp M hK f, fun _ hu ↦
    hK.mulVec_injective (hu.trans (assembledStiffness_mulVec_equilibriumDisp M hK f).symm)⟩
/-- Structural compliance `c(ρ, E) = fᵀ u(ρ, E) = fᵀ K(ρ, E)⁻¹ f`. -/
noncomputable def structuralCompliance (M : ElasticMesh Elem Dof) (p : ℝ) (ρ E : Elem → ℝ)
    (f : Dof → ℝ) : ℝ := f ⬝ᵥ equilibriumDisp M p ρ E f
/-- Definitional unfolding of `structuralCompliance`. -/
theorem structuralCompliance_def (M : ElasticMesh Elem Dof) (p : ℝ) (ρ E : Elem → ℝ)
    (f : Dof → ℝ) : structuralCompliance M p ρ E f = f ⬝ᵥ equilibriumDisp M p ρ E f := by rfl
/-- Quadratic-form representation `f ⬝ᵥ (K(ρ, E)⁻¹ *ᵥ f)` of `structuralCompliance`. -/
theorem structuralCompliance_eq_quad (M : ElasticMesh Elem Dof) (p : ℝ) (ρ E : Elem → ℝ)
    (f : Dof → ℝ) :
    structuralCompliance M p ρ E f = f ⬝ᵥ ((assembledStiffness M p ρ E)⁻¹ *ᵥ f) := by rfl
/-- Nonnegativity of structural compliance when `assembledStiffness M p ρ E` is PSD. -/
theorem structuralCompliance_nonneg (M : ElasticMesh Elem Dof) {p : ℝ} {ρ E : Elem → ℝ}
    (hK : (assembledStiffness M p ρ E).PosSemidef) (f : Dof → ℝ) :
    0 ≤ structuralCompliance M p ρ E f := by
  simpa only [structuralCompliance_eq_quad M, star_trivial] using
    hK.inv.dotProduct_mulVec_nonneg f
/-- Strict positivity of compliance for nonzero loads when `assembledStiffness` is PD. -/
theorem structuralCompliance_pos (M : ElasticMesh Elem Dof) {p : ℝ} {ρ E : Elem → ℝ}
    (hK : (assembledStiffness M p ρ E).PosDef) {f : Dof → ℝ} (hf : f ≠ 0) :
    0 < structuralCompliance M p ρ E f := by
  simpa only [structuralCompliance_eq_quad M, star_trivial] using hK.inv.dotProduct_mulVec_pos hf
/-- Joint antitonicity of structural compliance in element density `ρ` and Young's modulus `E`. -/
theorem structuralCompliance_antitone (M : ElasticMesh Elem Dof) {p : ℝ} (hp : 0 ≤ p)
    {ρ₁ ρ₂ E₁ E₂ : Elem → ℝ} (hK₁ : (assembledStiffness M p ρ₁ E₁).PosDef)
    (hρ₁ : ∀ e, 0 ≤ ρ₁ e) (hρ : ∀ e, ρ₁ e ≤ ρ₂ e)
    (hE₁ : ∀ e, 0 ≤ E₁ e) (hE : ∀ e, E₁ e ≤ E₂ e) (f : Dof → ℝ) :
    structuralCompliance M p ρ₂ E₂ f ≤ structuralCompliance M p ρ₁ E₁ f :=
  dotProduct_mulVec_le_of_le (hK₁.inv_le_inv (assembledStiffness_mono M hp hρ₁ hρ hE₁ hE)) f
/-- Antitonicity of structural compliance in element density `ρ`. -/
theorem structuralCompliance_antitone_density (M : ElasticMesh Elem Dof) {p : ℝ} (hp : 0 ≤ p)
    {ρ₁ ρ₂ E : Elem → ℝ} (hK₁ : (assembledStiffness M p ρ₁ E).PosDef)
    (hρ₁ : ∀ e, 0 ≤ ρ₁ e) (hρ : ∀ e, ρ₁ e ≤ ρ₂ e) (hE : ∀ e, 0 ≤ E e) (f : Dof → ℝ) :
    structuralCompliance M p ρ₂ E f ≤ structuralCompliance M p ρ₁ E f :=
  structuralCompliance_antitone M hp hK₁ hρ₁ hρ hE (fun _ ↦ le_rfl) f
/-- Antitonicity of structural compliance in element Young's modulus `E`. -/
theorem structuralCompliance_antitone_modulus (M : ElasticMesh Elem Dof) {p : ℝ} (hp : 0 ≤ p)
    {ρ E₁ E₂ : Elem → ℝ} (hK₁ : (assembledStiffness M p ρ E₁).PosDef)
    (hρ : ∀ e, 0 ≤ ρ e) (hE₁ : ∀ e, 0 ≤ E₁ e) (hE : ∀ e, E₁ e ≤ E₂ e) (f : Dof → ℝ) :
    structuralCompliance M p ρ E₂ f ≤ structuralCompliance M p ρ E₁ f :=
  structuralCompliance_antitone M hp hK₁ hρ (fun _ ↦ le_rfl) hE₁ hE f
/-- Convexity of `K ↦ f ⬝ᵥ (K⁻¹ *ᵥ f)` on `{K | K.PosDef}`. -/
theorem convexOn_dotProduct_inv_mulVec (f : Dof → ℝ) :
    ConvexOn ℝ {K : Matrix Dof Dof ℝ | K.PosDef} (fun K ↦ f ⬝ᵥ (K⁻¹ *ᵥ f)) := by
  refine ⟨Matrix.convexOn_posDef_inv.1, fun K₁ hK₁ K₂ hK₂ a b ha hb hab ↦ ?_⟩
  have hquad := dotProduct_mulVec_le_of_le (Matrix.convexOn_posDef_inv.2 hK₁ hK₂ ha hb hab) f
  simpa only [smul_eq_mul, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul] using hquad
/-- Convexity of structural compliance in density `ρ` at `p = 1` on `{ρ | ∀ e, ρmin ≤ ρ e}`. -/
theorem convexOn_structuralCompliance_one (M : ElasticMesh Elem Dof) {ρmin Emin : ℝ}
    (hρmin : 0 < ρmin) (hEmin : 0 < Emin) {E : Elem → ℝ} (hE : ∀ e, Emin ≤ E e) (f : Dof → ℝ) :
    ConvexOn ℝ {ρ : Elem → ℝ | ∀ e, ρmin ≤ ρ e} (fun ρ ↦ structuralCompliance M 1 ρ E f) := by
  refine ⟨fun ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab e ↦ ?_, fun ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab ↦ ?_⟩
  · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using by nlinarith [hρ₁ e, hρ₂ e]
  · obtain rfl : a = 1 - b := by linarith
    have hK₁ := assembledStiffness_posDef M zero_le_one hρmin hEmin hρ₁ hE
    have hK₂ := assembledStiffness_posDef M zero_le_one hρmin hEmin hρ₂ hE
    have haff : assembledStiffness M 1 ((1 - b) • ρ₁ + b • ρ₂) E =
        (1 - b) • assembledStiffness M 1 ρ₁ E + b • assembledStiffness M 1 ρ₂ E :=
      assembledStiffness_one_convexComb M b ρ₁ ρ₂ E
    simpa only [structuralCompliance_eq_quad, haff, smul_eq_mul] using
      (convexOn_dotProduct_inv_mulVec f).2 hK₁ hK₂ ha hb hab
/-- Explicit formula for the equilibrium displacement at a single point load `Pi.single i₀ c`. -/
theorem equilibriumDisp_single_apply (M : ElasticMesh Elem Dof) (p : ℝ) (ρ E : Elem → ℝ)
    (i₀ : Dof) (c : ℝ) :
    equilibriumDisp M p ρ E (Pi.single i₀ c) i₀ = c * (assembledStiffness M p ρ E)⁻¹ i₀ i₀ := by
  rw [equilibriumDisp_def M, mulVec, dotProduct]
  simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact mul_comm _ c
/-- For a nonzero point load `f = Pi.single i₀ c`, the loaded-DOF displacement equals
`c⁻¹ * structuralCompliance`. -/
theorem equilibriumDisp_single_eq_inv_mul_compliance (M : ElasticMesh Elem Dof) (p : ℝ)
    (ρ E : Elem → ℝ) (i₀ : Dof) {c : ℝ} (hc : c ≠ 0) :
    equilibriumDisp M p ρ E (Pi.single i₀ c) i₀ =
      c⁻¹ * structuralCompliance M p ρ E (Pi.single i₀ c) := by
  rw [structuralCompliance_def M, single_dotProduct, inv_mul_cancel_left₀ hc]
/-- For a nonnegative single point load `Pi.single i₀ c`, the loaded-DOF equilibrium displacement
is jointly antitone in element density `ρ` and Young's modulus `E`. -/
theorem equilibriumDisp_single_antitone (M : ElasticMesh Elem Dof) {p : ℝ} (hp : 0 ≤ p)
    {ρ₁ ρ₂ E₁ E₂ : Elem → ℝ} (hK₁ : (assembledStiffness M p ρ₁ E₁).PosDef)
    (hρ₁ : ∀ e, 0 ≤ ρ₁ e) (hρ : ∀ e, ρ₁ e ≤ ρ₂ e)
    (hE₁ : ∀ e, 0 ≤ E₁ e) (hE : ∀ e, E₁ e ≤ E₂ e) (i₀ : Dof) {c : ℝ} (hc : 0 ≤ c) :
    equilibriumDisp M p ρ₂ E₂ (Pi.single i₀ c) i₀ ≤
      equilibriumDisp M p ρ₁ E₁ (Pi.single i₀ c) i₀ := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [equilibriumDisp_def, Pi.single_zero, Matrix.mulVec_zero, Pi.zero_apply, le_refl]
  · rw [equilibriumDisp_single_eq_inv_mul_compliance M p ρ₂ E₂ i₀ hc_pos.ne',
      equilibriumDisp_single_eq_inv_mul_compliance M p ρ₁ E₁ i₀ hc_pos.ne']
    exact mul_le_mul_of_nonneg_left
      (structuralCompliance_antitone M hp hK₁ hρ₁ hρ hE₁ hE (Pi.single i₀ c))
      (inv_nonneg.mpr hc_pos.le)
/-- Convexity of structural compliance in Young's modulus `E` on `{E | ∀ e, Emin ≤ E e}`. -/
theorem convexOn_structuralCompliance_modulus (M : ElasticMesh Elem Dof) {p ρmin Emin : ℝ}
    (hp : 0 ≤ p) (hρmin : 0 < ρmin) (hEmin : 0 < Emin) {ρ : Elem → ℝ} (hρ : ∀ e, ρmin ≤ ρ e)
    (f : Dof → ℝ) :
    ConvexOn ℝ {E : Elem → ℝ | ∀ e, Emin ≤ E e} (fun E ↦ structuralCompliance M p ρ E f) := by
  refine ⟨fun E₁ hE₁ E₂ hE₂ a b ha hb hab e ↦ ?_, fun E₁ hE₁ E₂ hE₂ a b ha hb hab ↦ ?_⟩
  · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using by nlinarith [hE₁ e, hE₂ e]
  · obtain rfl : a = 1 - b := by linarith
    have hK₁ := assembledStiffness_posDef M hp hρmin hEmin hρ hE₁
    have hK₂ := assembledStiffness_posDef M hp hρmin hEmin hρ hE₂
    have haff : assembledStiffness M p ρ ((1 - b) • E₁ + b • E₂) =
        (1 - b) • assembledStiffness M p ρ E₁ + b • assembledStiffness M p ρ E₂ :=
      assembledStiffness_modulus_convexComb M p b ρ E₁ E₂
    simpa only [structuralCompliance_eq_quad, haff, smul_eq_mul] using
      (convexOn_dotProduct_inv_mulVec f).2 hK₁ hK₂ ha hb hab
/-- Convexity of single-load equilibrium displacement in Young's modulus `E` on
`{E | ∀ e, Emin ≤ E e}` for `0 ≤ c`. -/
theorem convexOn_equilibriumDisp_single_modulus (M : ElasticMesh Elem Dof) {p ρmin Emin : ℝ}
    (hp : 0 ≤ p) (hρmin : 0 < ρmin) (hEmin : 0 < Emin) {ρ : Elem → ℝ} (hρ : ∀ e, ρmin ≤ ρ e)
    (dof₀ : Dof) {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ {E : Elem → ℝ | ∀ e, Emin ≤ E e}
      (fun E ↦ equilibriumDisp M p ρ E (Pi.single dof₀ c) dof₀) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · refine ⟨(convexOn_structuralCompliance_modulus M hp hρmin hEmin hρ 0).1,
      fun E₁ _ E₂ _ a b _ _ _ ↦ ?_⟩
    simp only [Pi.single_zero, equilibriumDisp_def, Matrix.mulVec_zero, Pi.zero_apply,
      smul_eq_mul, mul_zero, add_zero, le_refl]
  · have hconv := (convexOn_structuralCompliance_modulus M hp hρmin hEmin hρ
      (Pi.single dof₀ c)).smul (inv_nonneg.mpr hc_pos.le)
    refine ⟨hconv.1, fun E₁ hE₁ E₂ hE₂ a b ha hb hab ↦ ?_⟩
    simpa only [equilibriumDisp_single_eq_inv_mul_compliance M p ρ _ dof₀ hc_pos.ne',
      Pi.smul_apply, smul_eq_mul] using hconv.2 hE₁ hE₂ ha hb hab

end MeshVolumeAndCompliance

end ElasticAssembly

/-! ### Mesh-Independent Cone Density Filter -/

section DensityFilter

/-- Cone-shaped radial filter weight `max 0 (rmin - dist (center e) (center j))`. -/
noncomputable def coneFilterWeight {Elem : Type*} (center : Elem → EuclideanSpace ℝ (Fin 2))
    (rmin : ℝ) (e j : Elem) : ℝ := max 0 (rmin - dist (center e) (center j))
/-- Definitional unfolding of `coneFilterWeight`. -/
theorem coneFilterWeight_def {Elem : Type*} (center : Elem → EuclideanSpace ℝ (Fin 2))
    (rmin : ℝ) (e j : Elem) :
    coneFilterWeight center rmin e j = max 0 (rmin - dist (center e) (center j)) := by rfl
/-- Nonnegativity of `coneFilterWeight`. -/
theorem coneFilterWeight_nonneg {Elem : Type*} (center : Elem → EuclideanSpace ℝ (Fin 2))
    (rmin : ℝ) (e j : Elem) : 0 ≤ coneFilterWeight center rmin e j := le_max_left 0 _
/-- Symmetry of `coneFilterWeight` in element indices. -/
theorem coneFilterWeight_symm {Elem : Type*} (center : Elem → EuclideanSpace ℝ (Fin 2))
    (rmin : ℝ) (e j : Elem) :
    coneFilterWeight center rmin e j = coneFilterWeight center rmin j e := by
  simp only [coneFilterWeight_def, dist_comm]
/-- Self-weight `coneFilterWeight center rmin e e = rmin` for `0 ≤ rmin`. -/
@[simp, grind =] theorem coneFilterWeight_self_of_nonneg {Elem : Type*}
    (center : Elem → EuclideanSpace ℝ (Fin 2)) {rmin : ℝ} (hr : 0 ≤ rmin) (e : Elem) :
    coneFilterWeight center rmin e e = rmin := by simp [coneFilterWeight_def, hr]
/-- Vanishing of `coneFilterWeight` outside the filter radius `rmin`. -/
theorem coneFilterWeight_eq_zero_of_le_dist {Elem : Type*}
    (center : Elem → EuclideanSpace ℝ (Fin 2)) {rmin : ℝ} {e j : Elem}
    (h : rmin ≤ dist (center e) (center j)) : coneFilterWeight center rmin e j = 0 :=
  max_eq_left (sub_nonpos.mpr h)

/-- Volume-weighted normalized cone density filter
`ρ̃_e = (∑ j, H_{ej} v_j ρ_j) / (∑ j, H_{ej} v_j)`. -/
noncomputable def filteredDensity {Elem : Type*} [Fintype Elem]
    (center : Elem → EuclideanSpace ℝ (Fin 2)) (elemVol : Elem → ℝ)
    (rmin : ℝ) (ρ : Elem → ℝ) (e : Elem) : ℝ :=
  (∑ j, coneFilterWeight center rmin e j * elemVol j * ρ j) /
    (∑ j, coneFilterWeight center rmin e j * elemVol j)
/-- Definitional unfolding of `filteredDensity`. -/
theorem filteredDensity_def {Elem : Type*} [Fintype Elem]
    (center : Elem → EuclideanSpace ℝ (Fin 2)) (elemVol : Elem → ℝ)
    (rmin : ℝ) (ρ : Elem → ℝ) (e : Elem) :
    filteredDensity center elemVol rmin ρ e =
      (∑ j, coneFilterWeight center rmin e j * elemVol j * ρ j) /
        (∑ j, coneFilterWeight center rmin e j * elemVol j) := by rfl
/-- Strict positivity of the cone-filter denominator when `0 < rmin` and `0 < elemVol j`. -/
theorem sum_coneFilterWeight_mul_pos {Elem : Type*} [Fintype Elem]
    (center : Elem → EuclideanSpace ℝ (Fin 2)) {elemVol : Elem → ℝ} {rmin : ℝ}
    (hr : 0 < rmin) (hvol : ∀ j, 0 < elemVol j) (e : Elem) :
    0 < ∑ j, coneFilterWeight center rmin e j * elemVol j := by
  refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (coneFilterWeight_nonneg center rmin e j)
    (hvol j).le) ⟨e, Finset.mem_univ e, ?_⟩
  rw [coneFilterWeight_self_of_nonneg center hr.le e]; exact mul_pos hr (hvol e)
/-- Additivity of `filteredDensity` in the element density field. -/
theorem filteredDensity_add {Elem : Type*} [Fintype Elem]
    (center : Elem → EuclideanSpace ℝ (Fin 2)) (elemVol : Elem → ℝ)
    (rmin : ℝ) (ρ₁ ρ₂ : Elem → ℝ) (e : Elem) :
    filteredDensity center elemVol rmin (ρ₁ + ρ₂) e =
      filteredDensity center elemVol rmin ρ₁ e + filteredDensity center elemVol rmin ρ₂ e := by
  simp only [filteredDensity_def, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
/-- Scalar homogeneity of `filteredDensity` in the element density field. -/
theorem filteredDensity_smul {Elem : Type*} [Fintype Elem]
    (center : Elem → EuclideanSpace ℝ (Fin 2)) (elemVol : Elem → ℝ)
    (rmin c : ℝ) (ρ : Elem → ℝ) (e : Elem) :
    filteredDensity center elemVol rmin (c • ρ) e =
      c * filteredDensity center elemVol rmin ρ e := by
  rw [filteredDensity_def, filteredDensity_def, mul_div_assoc', Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [Pi.smul_apply, smul_eq_mul]; ring
/-- Monotonicity of `filteredDensity` in the element density field for nonnegative volumes. -/
theorem filteredDensity_mono {Elem : Type*} [Fintype Elem]
    (center : Elem → EuclideanSpace ℝ (Fin 2)) {elemVol : Elem → ℝ}
    (hvol : ∀ j, 0 ≤ elemVol j) (rmin : ℝ) {ρ₁ ρ₂ : Elem → ℝ}
    (hρ : ∀ j, ρ₁ j ≤ ρ₂ j) (e : Elem) :
    filteredDensity center elemVol rmin ρ₁ e ≤ filteredDensity center elemVol rmin ρ₂ e := by
  refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (coneFilterWeight_nonneg center rmin e j) (hvol j))
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hρ j)
    (mul_nonneg (coneFilterWeight_nonneg center rmin e j) (hvol j))
/-- Preservation of constant density fields by `filteredDensity`. -/
theorem filteredDensity_const {Elem : Type*} [Fintype Elem]
    (center : Elem → EuclideanSpace ℝ (Fin 2)) {elemVol : Elem → ℝ} {rmin : ℝ}
    (hr : 0 < rmin) (hvol : ∀ j, 0 < elemVol j) (c : ℝ) (e : Elem) :
    filteredDensity center elemVol rmin (fun _ ↦ c) e = c := by
  rw [filteredDensity_def, ← Finset.sum_mul,
    mul_div_cancel_left₀ c (sum_coneFilterWeight_mul_pos center hr hvol e).ne']
/-- Preservation of box bounds `ρ j ∈ [ρmin, 1]` by `filteredDensity`. -/
theorem filteredDensity_mem_Icc {Elem : Type*} [Fintype Elem]
    (center : Elem → EuclideanSpace ℝ (Fin 2)) {elemVol : Elem → ℝ} {rmin ρmin : ℝ}
    (hr : 0 < rmin) (hvol : ∀ j, 0 < elemVol j) {ρ : Elem → ℝ}
    (hρ : ∀ j, ρ j ∈ Icc ρmin 1) (e : Elem) :
    filteredDensity center elemVol rmin ρ e ∈ Icc ρmin 1 := by
  have hlo := filteredDensity_mono center (fun j ↦ (hvol j).le) rmin (fun j ↦ (hρ j).1) e
  have hhi := filteredDensity_mono center (fun j ↦ (hvol j).le) rmin (fun j ↦ (hρ j).2) e
  rw [filteredDensity_const center hr hvol ρmin e] at hlo
  rw [filteredDensity_const center hr hvol 1 e] at hhi
  exact ⟨hlo, hhi⟩
/-- Exact dual-weight volume identity for `filteredDensity`. -/
theorem sum_elemVol_mul_filteredDensity {Elem : Type*} [Fintype Elem]
    (center : Elem → EuclideanSpace ℝ (Fin 2)) (elemVol : Elem → ℝ) (rmin : ℝ) (ρ : Elem → ℝ) :
    ∑ e, elemVol e * filteredDensity center elemVol rmin ρ e =
      ∑ j, (∑ e, elemVol e * (coneFilterWeight center rmin e j * elemVol j /
        (∑ k, coneFilterWeight center rmin e k * elemVol k))) * ρ j := by
  simp only [filteredDensity_def]
  have hterm : ∀ e, elemVol e * ((∑ j, coneFilterWeight center rmin e j * elemVol j * ρ j) /
        (∑ k, coneFilterWeight center rmin e k * elemVol k)) =
      ∑ j, elemVol e * (coneFilterWeight center rmin e j * elemVol j /
        (∑ k, coneFilterWeight center rmin e k * elemVol k)) * ρ j := fun e ↦ by
    rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
/-- Characterization of exact mesh-volume preservation for uniform-volume elements (`0 < v₀`):
`filteredDensity` preserves volume iff the normalized filter matrix is doubly stochastic. -/
theorem forall_meshVolume_filteredDensity_eq_iff {Elem : Type*} [Fintype Elem]
    (center : Elem → EuclideanSpace ℝ (Fin 2)) {elemVol : Elem → ℝ} {v₀ : ℝ} (rmin : ℝ)
    (hv₀ : 0 < v₀) (hvol : ∀ j, elemVol j = v₀) :
    (∀ ρ : Elem → ℝ, ∑ e, elemVol e * filteredDensity center elemVol rmin ρ e =
        ∑ e, elemVol e * ρ e) ↔
      ∀ j, ∑ e, coneFilterWeight center rmin e j / (∑ k, coneFilterWeight center rmin e k) = 1 := by
  have hsimp : ∀ j, (∑ e, elemVol e * (coneFilterWeight center rmin e j * elemVol j /
        (∑ k, coneFilterWeight center rmin e k * elemVol k))) =
      v₀ * ∑ e, coneFilterWeight center rmin e j / (∑ k, coneFilterWeight center rmin e k) := by
    intro j; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hden : ∑ k, coneFilterWeight center rmin e k * elemVol k =
        (∑ k, coneFilterWeight center rmin e k) * v₀ := by
      simp_rw [hvol]; exact (Finset.sum_mul _ _ _).symm
    rw [hvol e, hvol j, hden, mul_div_mul_right _ _ hv₀.ne']
  constructor
  · intro h j; classical
    have hj := h (Pi.single j 1); rw [sum_elemVol_mul_filteredDensity] at hj
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, hsimp, hvol j] at hj
    exact mul_left_cancel₀ hv₀.ne' (by simpa only [mul_one] using hj)
  · intro hds ρ; rw [sum_elemVol_mul_filteredDensity]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hsimp j, hds j, mul_one, hvol j]
/-- Sufficient condition for exact volume preservation: uniform-volume elements with constant
filter row sums preserve total volume under `filteredDensity`. -/
theorem meshVolume_filteredDensity_eq_of_const_rowSum {Elem : Type*} [Fintype Elem]
    (center : Elem → EuclideanSpace ℝ (Fin 2)) {elemVol : Elem → ℝ} {v₀ rmin : ℝ}
    (hv₀ : 0 < v₀) (hvol : ∀ j, elemVol j = v₀) (hr : 0 < rmin)
    (hrow : ∀ e j, ∑ k, coneFilterWeight center rmin e k = ∑ k, coneFilterWeight center rmin j k)
    (ρ : Elem → ℝ) :
    ∑ e, elemVol e * filteredDensity center elemVol rmin ρ e = ∑ e, elemVol e * ρ e := by
  refine (forall_meshVolume_filteredDensity_eq_iff center rmin hv₀ hvol).mpr (fun j ↦ ?_) ρ
  have hden : 0 < ∑ k, coneFilterWeight center rmin j k :=
    Finset.sum_pos' (fun k _ ↦ coneFilterWeight_nonneg center rmin j k)
      ⟨j, Finset.mem_univ j, by rw [coneFilterWeight_self_of_nonneg center hr.le j]; exact hr⟩
  have hnum : (∑ e, coneFilterWeight center rmin e j / (∑ k, coneFilterWeight center rmin e k)) =
      (∑ e, coneFilterWeight center rmin j e) / (∑ k, coneFilterWeight center rmin j k) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [coneFilterWeight_symm center rmin e j, hrow e j]
  rw [hnum, div_self hden.ne']

end DensityFilter

/-! ### DTO, RBTO RIA Formulations, and Section 5 Monotonicity Trends -/

section Admissibility

/-- Componentwise density box admissibility `ρmin ≤ ρ e ≤ 1` for all elements `e`. -/
def IsAdmissibleDensity {Elem : Type*} (ρmin : ℝ) (ρ : Elem → ℝ) : Prop :=
  ∀ e, ρmin ≤ ρ e ∧ ρ e ≤ 1
/-- Definitional unfolding of `IsAdmissibleDensity`. -/
theorem isAdmissibleDensity_def {Elem : Type*} (ρmin : ℝ) (ρ : Elem → ℝ) :
    IsAdmissibleDensity ρmin ρ = ∀ e, ρmin ≤ ρ e ∧ ρ e ≤ 1 := by rfl
/-- Characterization of `IsAdmissibleDensity`. -/
theorem isAdmissibleDensity_iff {Elem : Type*} (ρmin : ℝ) (ρ : Elem → ℝ) :
    IsAdmissibleDensity ρmin ρ ↔ ∀ e, ρmin ≤ ρ e ∧ ρ e ≤ 1 := Iff.rfl
/-- Constant fields inside `[ρmin, 1]` are admissible densities. -/
theorem isAdmissibleDensity_const {Elem : Type*} {ρmin c : ℝ} (hlo : ρmin ≤ c) (hhi : c ≤ 1) :
    IsAdmissibleDensity ρmin (fun _ : Elem ↦ c) := fun _ ↦ ⟨hlo, hhi⟩
/-- The full solid density field `ρ ≡ 1` is admissible whenever `ρmin ≤ 1`. -/
theorem isAdmissibleDensity_one {Elem : Type*} {ρmin : ℝ} (hρmin : ρmin ≤ 1) :
    IsAdmissibleDensity ρmin (fun _ : Elem ↦ (1 : ℝ)) := isAdmissibleDensity_const hρmin le_rfl
/-- Convexity of the admissible density box `{ρ | IsAdmissibleDensity ρmin ρ}`. -/
theorem convex_isAdmissibleDensity {Elem : Type*} (ρmin : ℝ) :
    Convex ℝ {ρ : Elem → ℝ | IsAdmissibleDensity ρmin ρ} := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab e; have h1 := hρ₁ e; have h2 := hρ₂ e
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; constructor <;> nlinarith
/-- The cone density filter preserves density box admissibility. -/
theorem isAdmissibleDensity_filteredDensity {Elem : Type*} [Fintype Elem]
    (center : Elem → EuclideanSpace ℝ (Fin 2)) {elemVol : Elem → ℝ} {rmin ρmin : ℝ}
    (hr : 0 < rmin) (hvol : ∀ j, 0 < elemVol j) {ρ : Elem → ℝ}
    (hρ : IsAdmissibleDensity ρmin ρ) :
    IsAdmissibleDensity ρmin (filteredDensity center elemVol rmin ρ) :=
  fun e ↦ filteredDensity_mem_Icc center hr hvol (fun j ↦ hρ j) e

end Admissibility

section FormulationsAndMonotonicity

variable {Elem Dof : Type*} [Fintype Elem] [Fintype Dof] [DecidableEq Dof]

/-- Deterministic topology optimization (DTO) feasibility: `0 < ρmin`, density box admissibility,
positive-definite stiffness (`K(ρ, E) u = f` uniquely), and displacement bounds. -/
def IsDtoFeasible {m : ℕ} (M : ElasticMesh Elem Dof) (p ρmin : ℝ) (E : Elem → ℝ)
    (f : Dof → ℝ) (dofIdx : Fin m → Dof) (u0 : Fin m → ℝ) (ρ : Elem → ℝ) : Prop :=
  0 < ρmin ∧ IsAdmissibleDensity ρmin ρ ∧ (assembledStiffness M p ρ E).PosDef ∧
    ∀ i : Fin m, equilibriumDisp M p ρ E f (dofIdx i) ≤ u0 i
/-- Definitional unfolding of `IsDtoFeasible`. -/
theorem isDtoFeasible_def {m : ℕ} (M : ElasticMesh Elem Dof) (p ρmin : ℝ) (E : Elem → ℝ)
    (f : Dof → ℝ) (dofIdx : Fin m → Dof) (u0 : Fin m → ℝ) (ρ : Elem → ℝ) :
    IsDtoFeasible M p ρmin E f dofIdx u0 ρ =
      (0 < ρmin ∧ IsAdmissibleDensity ρmin ρ ∧ (assembledStiffness M p ρ E).PosDef ∧
        ∀ i : Fin m, equilibriumDisp M p ρ E f (dofIdx i) ≤ u0 i) :=
  by rfl
/-- Characterization of `IsDtoFeasible`. -/
theorem isDtoFeasible_iff {m : ℕ} (M : ElasticMesh Elem Dof) (p ρmin : ℝ)
    (E : Elem → ℝ) (f : Dof → ℝ) (dofIdx : Fin m → Dof) (u0 : Fin m → ℝ) (ρ : Elem → ℝ) :
    IsDtoFeasible M p ρmin E f dofIdx u0 ρ ↔
      0 < ρmin ∧ IsAdmissibleDensity ρmin ρ ∧ (assembledStiffness M p ρ E).PosDef ∧
        ∀ i : Fin m, equilibriumDisp M p ρ E f (dofIdx i) ≤ u0 i :=
  by rfl
/-- Convenience characterization of `IsDtoFeasible` under `0 ≤ p`, `0 < ρmin`, and `E ≥ Emin > 0`.
-/
theorem isDtoFeasible_iff_of_modulus_lower {m : ℕ} (M : ElasticMesh Elem Dof) {p ρmin Emin : ℝ}
    (hp : 0 ≤ p) (hρmin : 0 < ρmin) (hEmin : 0 < Emin) {E : Elem → ℝ} (hE : ∀ e, Emin ≤ E e)
    (f : Dof → ℝ) (dofIdx : Fin m → Dof) (u0 : Fin m → ℝ) (ρ : Elem → ℝ) :
    IsDtoFeasible M p ρmin E f dofIdx u0 ρ ↔
      IsAdmissibleDensity ρmin ρ ∧ ∀ i : Fin m, equilibriumDisp M p ρ E f (dofIdx i) ≤ u0 i :=
  ⟨fun h ↦ ⟨h.2.1, h.2.2.2⟩, fun h ↦
    ⟨hρmin, h.1, assembledStiffness_posDef M hp hρmin hEmin (fun e ↦ (h.1 e).1) hE, h.2⟩⟩
/-- Every DTO-feasible design satisfies `K(ρ, E) u = f` unconditionally. -/
theorem IsDtoFeasible.equilibrium_eq {m : ℕ} {M : ElasticMesh Elem Dof} {p ρmin : ℝ}
    {E : Elem → ℝ} {f : Dof → ℝ} {dofIdx : Fin m → Dof} {u0 : Fin m → ℝ} {ρ : Elem → ℝ}
    (hfeas : IsDtoFeasible M p ρmin E f dofIdx u0 ρ) :
    assembledStiffness M p ρ E *ᵥ equilibriumDisp M p ρ E f = f :=
  assembledStiffness_mulVec_equilibriumDisp M hfeas.2.2.1 f
/-- Limit-state function `g(ρ, E) = u0 - u(ρ, E)_dof` whose strict negativity signals failure. -/
noncomputable def dispLimitState (M : ElasticMesh Elem Dof) (p u0 : ℝ) (dof : Dof)
    (f : Dof → ℝ) (ρ E : Elem → ℝ) : ℝ := u0 - equilibriumDisp M p ρ E f dof
/-- Definitional unfolding of `dispLimitState`. -/
theorem dispLimitState_def (M : ElasticMesh Elem Dof) (p u0 : ℝ) (dof : Dof)
    (f : Dof → ℝ) (ρ E : Elem → ℝ) :
    dispLimitState M p u0 dof f ρ E = u0 - equilibriumDisp M p ρ E f dof := by rfl
/-- Failure event characterization `dispLimitState ... < 0 ↔ u0 < equilibriumDisp ...`. -/
@[simp, grind =] theorem dispLimitState_lt_zero_iff (M : ElasticMesh Elem Dof) (p u0 : ℝ)
    (dof : Dof) (f : Dof → ℝ) (ρ E : Elem → ℝ) :
    dispLimitState M p u0 dof f ρ E < 0 ↔ u0 < equilibriumDisp M p ρ E f dof := sub_neg
/-- Safe-domain characterization `0 ≤ dispLimitState ... ↔ equilibriumDisp ... ≤ u0`. -/
@[simp, grind =] theorem dispLimitState_nonneg_iff (M : ElasticMesh Elem Dof) (p u0 : ℝ)
    (dof : Dof) (f : Dof → ℝ) (ρ E : Elem → ℝ) :
    0 ≤ dispLimitState M p u0 dof f ρ E ↔ equilibriumDisp M p ρ E f dof ≤ u0 := sub_nonneg
/-- Reliability-index-approach (RIA) RBTO feasibility over `(Ω, P)` and `E : Ω → Elem → ℝ`:
`0 < ρmin`, box admissibility, realization-wise PD stiffness, and failure probability bounds. -/
def IsRbtoRiaFeasible {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (M : ElasticMesh Elem Dof) (P : Measure Ω) (p ρmin : ℝ) (E : Ω → Elem → ℝ)
    (f : Dof → ℝ) (dofIdx : Fin m → Dof) (u0 P0 : Fin m → ℝ) (ρ : Elem → ℝ) : Prop :=
  0 < ρmin ∧ IsAdmissibleDensity ρmin ρ ∧
    (∀ ω, (assembledStiffness M p ρ (E ω)).PosDef) ∧
    ∀ i : Fin m, P.real {ω | dispLimitState M p (u0 i) (dofIdx i) f ρ (E ω) < 0} ≤ P0 i
/-- Definitional unfolding of `IsRbtoRiaFeasible`. -/
theorem isRbtoRiaFeasible_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (M : ElasticMesh Elem Dof) (P : Measure Ω) (p ρmin : ℝ) (E : Ω → Elem → ℝ)
    (f : Dof → ℝ) (dofIdx : Fin m → Dof) (u0 P0 : Fin m → ℝ) (ρ : Elem → ℝ) :
    IsRbtoRiaFeasible M P p ρmin E f dofIdx u0 P0 ρ =
      (0 < ρmin ∧ IsAdmissibleDensity ρmin ρ ∧
        (∀ ω, (assembledStiffness M p ρ (E ω)).PosDef) ∧
        ∀ i : Fin m, P.real {ω | dispLimitState M p (u0 i) (dofIdx i) f ρ (E ω) < 0} ≤ P0 i) :=
  by rfl
/-- Characterization of `IsRbtoRiaFeasible`. -/
theorem isRbtoRiaFeasible_iff {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (M : ElasticMesh Elem Dof) (P : Measure Ω) (p ρmin : ℝ) (E : Ω → Elem → ℝ)
    (f : Dof → ℝ) (dofIdx : Fin m → Dof) (u0 P0 : Fin m → ℝ) (ρ : Elem → ℝ) :
    IsRbtoRiaFeasible M P p ρmin E f dofIdx u0 P0 ρ ↔
      0 < ρmin ∧ IsAdmissibleDensity ρmin ρ ∧
        (∀ ω, (assembledStiffness M p ρ (E ω)).PosDef) ∧
        ∀ i : Fin m, P.real {ω | dispLimitState M p (u0 i) (dofIdx i) f ρ (E ω) < 0} ≤ P0 i :=
  by rfl
/-- Convenience characterization of `IsRbtoRiaFeasible` under `0 ≤ p`, `0 < ρmin`, and uniform
strictly positive modulus lower bound `0 < Emin ≤ E ω e`. -/
theorem isRbtoRiaFeasible_iff_of_modulus_lower {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (M : ElasticMesh Elem Dof) (P : Measure Ω) {p ρmin Emin : ℝ}
    (hp : 0 ≤ p) (hρmin : 0 < ρmin) (hEmin : 0 < Emin) {E : Ω → Elem → ℝ}
    (hE : ∀ ω e, Emin ≤ E ω e) (f : Dof → ℝ) (dofIdx : Fin m → Dof) (u0 P0 : Fin m → ℝ)
    (ρ : Elem → ℝ) :
    IsRbtoRiaFeasible M P p ρmin E f dofIdx u0 P0 ρ ↔
      IsAdmissibleDensity ρmin ρ ∧
        ∀ i : Fin m, P.real {ω | dispLimitState M p (u0 i) (dofIdx i) f ρ (E ω) < 0} ≤ P0 i :=
  ⟨fun h ↦ ⟨h.2.1, h.2.2.2⟩, fun h ↦
    ⟨hρmin, h.1, fun ω ↦ assembledStiffness_posDef M hp hρmin hEmin (fun e ↦ (h.1 e).1) (hE ω),
      h.2⟩⟩
/-- Every RBTO-RIA-feasible design satisfies equilibrium realization-wise unconditionally. -/
theorem IsRbtoRiaFeasible.equilibrium_eq {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {M : ElasticMesh Elem Dof} {P : Measure Ω} {p ρmin : ℝ} {E : Ω → Elem → ℝ}
    {f : Dof → ℝ} {dofIdx : Fin m → Dof} {u0 P0 : Fin m → ℝ} {ρ : Elem → ℝ}
    (hfeas : IsRbtoRiaFeasible M P p ρmin E f dofIdx u0 P0 ρ) (ω : Ω) :
    assembledStiffness M p ρ (E ω) *ᵥ equilibriumDisp M p ρ (E ω) f = f :=
  assembledStiffness_mulVec_equilibriumDisp M (hfeas.2.2.1 ω) f
/-- Standard normal target failure probability `Φ(-β)` associated with reliability index `β`. -/
noncomputable def targetFailureProb (β : ℝ) : ℝ := cdf (gaussianReal 0 1) (-β)
/-- Definitional unfolding of `targetFailureProb`. -/
theorem targetFailureProb_def (β : ℝ) : targetFailureProb β = cdf (gaussianReal 0 1) (-β) := by rfl
/-- Strict antitonicity of `targetFailureProb` in `β`. -/
theorem targetFailureProb_strictAnti : StrictAnti targetFailureProb :=
  fun _ _ h ↦ TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (neg_lt_neg h)
/-- Antitonicity of `targetFailureProb` in `β`. -/
theorem targetFailureProb_anti : Antitone targetFailureProb := targetFailureProb_strictAnti.antitone
/-- Strict positivity of `targetFailureProb β`. -/
theorem targetFailureProb_pos (β : ℝ) : 0 < targetFailureProb β :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-β)
/-- Strict upper bound `targetFailureProb β < 1`. -/
theorem targetFailureProb_lt_one (β : ℝ) : targetFailureProb β < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (-β)
/-- At `β = 0`, `targetFailureProb 0 = 1 / 2`. -/
@[simp, grind =] theorem targetFailureProb_zero : targetFailureProb 0 = 1 / 2 := by
  simp [targetFailureProb_def]
/-- Reflection identity `Φ(-(-β)) = 1 - Φ(-β)`. -/
theorem targetFailureProb_neg (β : ℝ) : targetFailureProb (-β) = 1 - targetFailureProb β := by
  rw [targetFailureProb_def, targetFailureProb_def, neg_neg]
  linarith [TauCeti.Probability.cdf_gaussianReal_zero_one_neg β]
/-- Optimal DTO mesh volume `inf {meshVolume M ρ | IsDtoFeasible ... ρ}`. -/
noncomputable def optimalDtoVolume {m : ℕ} (M : ElasticMesh Elem Dof) (p ρmin : ℝ)
    (E : Elem → ℝ) (f : Dof → ℝ) (dofIdx : Fin m → Dof) (u0 : Fin m → ℝ) : ℝ :=
  sInf (meshVolume M '' {ρ | IsDtoFeasible M p ρmin E f dofIdx u0 ρ})
/-- Definitional unfolding of `optimalDtoVolume`. -/
theorem optimalDtoVolume_def {m : ℕ} (M : ElasticMesh Elem Dof) (p ρmin : ℝ)
    (E : Elem → ℝ) (f : Dof → ℝ) (dofIdx : Fin m → Dof) (u0 : Fin m → ℝ) :
    optimalDtoVolume M p ρmin E f dofIdx u0 =
      sInf (meshVolume M '' {ρ | IsDtoFeasible M p ρmin E f dofIdx u0 ρ}) := by rfl
/-- Optimal RBTO RIA mesh volume `inf {meshVolume M ρ | IsRbtoRiaFeasible ... ρ}`. -/
noncomputable def optimalRbtoVolume {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (M : ElasticMesh Elem Dof) (P : Measure Ω) (p ρmin : ℝ) (E : Ω → Elem → ℝ)
    (f : Dof → ℝ) (dofIdx : Fin m → Dof) (u0 P0 : Fin m → ℝ) : ℝ :=
  sInf (meshVolume M '' {ρ | IsRbtoRiaFeasible M P p ρmin E f dofIdx u0 P0 ρ})
/-- Definitional unfolding of `optimalRbtoVolume`. -/
theorem optimalRbtoVolume_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (M : ElasticMesh Elem Dof) (P : Measure Ω) (p ρmin : ℝ) (E : Ω → Elem → ℝ)
    (f : Dof → ℝ) (dofIdx : Fin m → Dof) (u0 P0 : Fin m → ℝ) :
    optimalRbtoVolume M P p ρmin E f dofIdx u0 P0 =
      sInf (meshVolume M '' {ρ | IsRbtoRiaFeasible M P p ρmin E f dofIdx u0 P0 ρ}) := by rfl
/-- Lower boundedness of `meshVolume` on any subset of admissible densities. -/
theorem meshVolume_bddBelow_of_admissible (M : ElasticMesh Elem Dof) (ρmin : ℝ)
    {S : Set (Elem → ℝ)} (hS : ∀ ρ ∈ S, IsAdmissibleDensity ρmin ρ) :
    BddBelow (meshVolume M '' S) :=
  ⟨meshVolume M (fun _ ↦ ρmin), fun _ ⟨_, hρ, h⟩ ↦ h ▸ meshVolume_mono M fun e ↦ (hS _ hρ e).1⟩
/-- Lower boundedness of the DTO feasible volume set. -/
theorem bddBelow_dtoVolume {m : ℕ} (M : ElasticMesh Elem Dof) (p ρmin : ℝ) (E : Elem → ℝ)
    (f : Dof → ℝ) (dofIdx : Fin m → Dof) (u0 : Fin m → ℝ) :
    BddBelow (meshVolume M '' {ρ | IsDtoFeasible M p ρmin E f dofIdx u0 ρ}) :=
  meshVolume_bddBelow_of_admissible M ρmin fun _ h ↦ h.2.1
/-- Lower boundedness of the RBTO RIA feasible volume set. -/
theorem bddBelow_rbtoVolume {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (M : ElasticMesh Elem Dof) (P : Measure Ω) (p ρmin : ℝ) (E : Ω → Elem → ℝ)
    (f : Dof → ℝ) (dofIdx : Fin m → Dof) (u0 P0 : Fin m → ℝ) :
    BddBelow (meshVolume M '' {ρ | IsRbtoRiaFeasible M P p ρmin E f dofIdx u0 P0 ρ}) :=
  meshVolume_bddBelow_of_admissible M ρmin fun _ h ↦ h.2.1
/-- Reliability monotonicity of RBTO RIA feasibility: designs feasible at `β₂` are feasible at
`β₁ ≤ β₂`. -/
theorem isRbtoRiaFeasible_of_reliability_le {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {M : ElasticMesh Elem Dof} {P : Measure Ω} {p ρmin : ℝ} {E : Ω → Elem → ℝ}
    {f : Dof → ℝ} {dofIdx : Fin m → Dof} {u0 β₁ β₂ : Fin m → ℝ}
    (hβ : ∀ i, β₁ i ≤ β₂ i) {ρ : Elem → ℝ}
    (hfeas : IsRbtoRiaFeasible M P p ρmin E f dofIdx u0 (targetFailureProb ∘ β₂) ρ) :
    IsRbtoRiaFeasible M P p ρmin E f dofIdx u0 (targetFailureProb ∘ β₁) ρ :=
  ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, fun i ↦ (hfeas.2.2.2 i).trans (targetFailureProb_anti (hβ i))⟩
/-- Reliability monotonicity of the optimal RBTO volume: increasing `β₁ ≤ β₂` cannot decrease the
optimal material volume. -/
theorem optimalRbtoVolume_mono_reliability {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {M : ElasticMesh Elem Dof} {P : Measure Ω} {p ρmin : ℝ} {E : Ω → Elem → ℝ}
    {f : Dof → ℝ} {dofIdx : Fin m → Dof} {u0 β₁ β₂ : Fin m → ℝ} (hβ : ∀ i, β₁ i ≤ β₂ i)
    (hne : {ρ | IsRbtoRiaFeasible M P p ρmin E f dofIdx u0 (targetFailureProb ∘ β₂) ρ}.Nonempty) :
    optimalRbtoVolume M P p ρmin E f dofIdx u0 (targetFailureProb ∘ β₁) ≤
      optimalRbtoVolume M P p ρmin E f dofIdx u0 (targetFailureProb ∘ β₂) := by
  rw [optimalRbtoVolume_def, optimalRbtoVolume_def]
  refine csInf_le_csInf (bddBelow_rbtoVolume M P p ρmin E f dofIdx u0 (targetFailureProb ∘ β₁))
    (hne.image _) ?_
  rintro _ ⟨ρ, hρ, rfl⟩; exact ⟨ρ, isRbtoRiaFeasible_of_reliability_le hβ hρ, rfl⟩
/-- Scalar reliability-target monotonicity of the optimal RBTO volume for uniform targets. -/
theorem optimalRbtoVolume_mono_reliability_const {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {M : ElasticMesh Elem Dof} {P : Measure Ω} {p ρmin : ℝ} {E : Ω → Elem → ℝ}
    {f : Dof → ℝ} {dofIdx : Fin m → Dof} {u0 : Fin m → ℝ} {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    (hne : {ρ | IsRbtoRiaFeasible M P p ρmin E f dofIdx u0
      (fun _ ↦ targetFailureProb β₂) ρ}.Nonempty) :
    optimalRbtoVolume M P p ρmin E f dofIdx u0 (fun _ ↦ targetFailureProb β₁) ≤
      optimalRbtoVolume M P p ρmin E f dofIdx u0 (fun _ ↦ targetFailureProb β₂) :=
  optimalRbtoVolume_mono_reliability (β₁ := fun _ ↦ β₁) (β₂ := fun _ ↦ β₂) (fun _ ↦ hβ) hne
/-- Limit-state monotonicity in Young's modulus for a single nonnegative point load at `dof₀`. -/
theorem dispLimitState_single_mono_modulus (M : ElasticMesh Elem Dof) {p : ℝ} (hp : 0 ≤ p)
    {ρ E₁ E₂ : Elem → ℝ} (hK₁ : (assembledStiffness M p ρ E₁).PosDef)
    (hρ : ∀ e, 0 ≤ ρ e) (hE₁ : ∀ e, 0 ≤ E₁ e) (hE : ∀ e, E₁ e ≤ E₂ e)
    (u0 : ℝ) (dof₀ : Dof) {c : ℝ} (hc : 0 ≤ c) :
    dispLimitState M p u0 dof₀ (Pi.single dof₀ c) ρ E₁ ≤
      dispLimitState M p u0 dof₀ (Pi.single dof₀ c) ρ E₂ := by
  simp only [dispLimitState_def]
  exact sub_le_sub_left
    (equilibriumDisp_single_antitone M hp hK₁ hρ (fun _ ↦ le_rfl) hE₁ hE dof₀ hc) u0
/-- Failure-event inclusion under pointwise modulus dominance `0 < Emin ≤ E₁ ω e ≤ E₂ ω e` for
a single nonnegative point load at `dof₀`. -/
theorem failure_event_subset_of_modulus_le {Ω : Type*} (M : ElasticMesh Elem Dof) {p ρmin Emin : ℝ}
    (hp : 0 ≤ p) (hρmin : 0 < ρmin) (hEmin : 0 < Emin) {ρ : Elem → ℝ} (hρ : ∀ e, ρmin ≤ ρ e)
    {E₁ E₂ : Ω → Elem → ℝ} (hE₁ : ∀ ω e, Emin ≤ E₁ ω e) (hE : ∀ ω e, E₁ ω e ≤ E₂ ω e)
    (u0 : ℝ) (dof₀ : Dof) {c : ℝ} (hc : 0 ≤ c) :
    {ω | dispLimitState M p u0 dof₀ (Pi.single dof₀ c) ρ (E₂ ω) < 0} ⊆
      {ω | dispLimitState M p u0 dof₀ (Pi.single dof₀ c) ρ (E₁ ω) < 0} := fun ω hω ↦
  lt_of_le_of_lt (dispLimitState_single_mono_modulus M hp
    (assembledStiffness_posDef M hp hρmin hEmin hρ (hE₁ ω))
    (fun e ↦ hρmin.le.trans (hρ e)) (fun e ↦ hEmin.le.trans (hE₁ ω e)) (hE ω) u0 dof₀ hc) hω
/-- RBTO RIA feasibility transfer under `E₁ ≤ E₂` for a nonnegative point load at `dofIdx 0`. -/
theorem isRbtoRiaFeasible_single_of_modulus_le {Ω : Type*} [MeasurableSpace Ω]
    {M : ElasticMesh Elem Dof} {P : Measure Ω} [IsFiniteMeasure P] {p ρmin Emin : ℝ}
    (hp : 0 ≤ p) (hρmin : 0 < ρmin) (hEmin : 0 < Emin) {E₁ E₂ : Ω → Elem → ℝ}
    (hE₁ : ∀ ω e, Emin ≤ E₁ ω e) (hE : ∀ ω e, E₁ ω e ≤ E₂ ω e) {dofIdx : Fin 1 → Dof}
    {dof₀ : Dof} (hdof : dofIdx 0 = dof₀) {c : ℝ} (hc : 0 ≤ c) {u0 P0 : Fin 1 → ℝ}
    {ρ : Elem → ℝ} (hfeas : IsRbtoRiaFeasible M P p ρmin E₁ (Pi.single dof₀ c) dofIdx u0 P0 ρ) :
    IsRbtoRiaFeasible M P p ρmin E₂ (Pi.single dof₀ c) dofIdx u0 P0 ρ := by
  refine ⟨hfeas.1, hfeas.2.1, fun ω ↦ assembledStiffness_posDef M hp hρmin hEmin
    (fun e ↦ (hfeas.2.1 e).1) fun e ↦ (hE₁ ω e).trans (hE ω e), fun i ↦ ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0; rw [hdof]
  have hm := measureReal_mono (μ := P) (failure_event_subset_of_modulus_le M hp hρmin hEmin
    (fun e ↦ (hfeas.2.1 e).1) hE₁ hE (u0 0) dof₀ hc)
  have hf0 := hfeas.2.2.2 0; rw [hdof] at hf0; exact hm.trans hf0
/-- Material-stiffness range antitonicity for RBTO under `0 < Emin ≤ E₁ ω e ≤ E₂ ω e` and a
single nonnegative point load. -/
theorem optimalRbtoVolume_single_antitone_modulus {Ω : Type*} [MeasurableSpace Ω]
    {M : ElasticMesh Elem Dof} {P : Measure Ω} [IsFiniteMeasure P] {p ρmin Emin : ℝ}
    (hp : 0 ≤ p) (hρmin : 0 < ρmin) (hEmin : 0 < Emin) {E₁ E₂ : Ω → Elem → ℝ}
    (hE₁ : ∀ ω e, Emin ≤ E₁ ω e) (hE : ∀ ω e, E₁ ω e ≤ E₂ ω e) {dofIdx : Fin 1 → Dof}
    {dof₀ : Dof} (hdof : dofIdx 0 = dof₀) {c : ℝ} (hc : 0 ≤ c) {u0 P0 : Fin 1 → ℝ}
    (hne : {ρ | IsRbtoRiaFeasible M P p ρmin E₁ (Pi.single dof₀ c) dofIdx u0 P0 ρ}.Nonempty) :
    optimalRbtoVolume M P p ρmin E₂ (Pi.single dof₀ c) dofIdx u0 P0 ≤
      optimalRbtoVolume M P p ρmin E₁ (Pi.single dof₀ c) dofIdx u0 P0 := by
  rw [optimalRbtoVolume_def, optimalRbtoVolume_def]
  refine csInf_le_csInf
    (bddBelow_rbtoVolume M P p ρmin E₂ (Pi.single dof₀ c) dofIdx u0 P0) (hne.image _) ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  exact ⟨ρ, isRbtoRiaFeasible_single_of_modulus_le hp hρmin hEmin hE₁ hE hdof hc hρ, rfl⟩
/-- DTO feasibility transfer under `0 < Emin ≤ E₁ ≤ E₂` for a point load at `dofIdx 0`. -/
theorem isDtoFeasible_single_of_modulus_le {M : ElasticMesh Elem Dof} {p ρmin Emin : ℝ}
    (hp : 0 ≤ p) (hρmin : 0 < ρmin) (hEmin : 0 < Emin) {E₁ E₂ : Elem → ℝ}
    (hE₁ : ∀ e, Emin ≤ E₁ e) (hE : ∀ e, E₁ e ≤ E₂ e) {dofIdx : Fin 1 → Dof} {dof₀ : Dof}
    (hdof : dofIdx 0 = dof₀) {c : ℝ} (hc : 0 ≤ c) {u0 : Fin 1 → ℝ} {ρ : Elem → ℝ}
    (hfeas : IsDtoFeasible M p ρmin E₁ (Pi.single dof₀ c) dofIdx u0 ρ) :
    IsDtoFeasible M p ρmin E₂ (Pi.single dof₀ c) dofIdx u0 ρ := by
  refine ⟨hfeas.1, hfeas.2.1, assembledStiffness_posDef M hp hρmin hEmin
    (fun e ↦ (hfeas.2.1 e).1) fun e ↦ (hE₁ e).trans (hE e), fun i ↦ ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0; rw [hdof]
  have hdisp := equilibriumDisp_single_antitone M hp hfeas.2.2.1
    (fun e ↦ hρmin.le.trans (hfeas.2.1 e).1) (fun _ ↦ le_rfl)
    (fun e ↦ hEmin.le.trans (hE₁ e)) hE dof₀ hc
  have hf0 := hfeas.2.2.2 0; rw [hdof] at hf0; exact hdisp.trans hf0
/-- Material-stiffness antitonicity for optimal DTO volume under `0 < Emin ≤ E₁ ≤ E₂` and a
single nonnegative point load. -/
theorem optimalDtoVolume_single_antitone_modulus {M : ElasticMesh Elem Dof} {p ρmin Emin : ℝ}
    (hp : 0 ≤ p) (hρmin : 0 < ρmin) (hEmin : 0 < Emin) {E₁ E₂ : Elem → ℝ}
    (hE₁ : ∀ e, Emin ≤ E₁ e) (hE : ∀ e, E₁ e ≤ E₂ e) {dofIdx : Fin 1 → Dof} {dof₀ : Dof}
    (hdof : dofIdx 0 = dof₀) {c : ℝ} (hc : 0 ≤ c) {u0 : Fin 1 → ℝ}
    (hne : {ρ | IsDtoFeasible M p ρmin E₁ (Pi.single dof₀ c) dofIdx u0 ρ}.Nonempty) :
    optimalDtoVolume M p ρmin E₂ (Pi.single dof₀ c) dofIdx u0 ≤
      optimalDtoVolume M p ρmin E₁ (Pi.single dof₀ c) dofIdx u0 := by
  rw [optimalDtoVolume_def, optimalDtoVolume_def]
  refine csInf_le_csInf
    (bddBelow_dtoVolume M p ρmin E₂ (Pi.single dof₀ c) dofIdx u0) (hne.image _) ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  exact ⟨ρ, isDtoFeasible_single_of_modulus_le hp hρmin hEmin hE₁ hE hdof hc hρ, rfl⟩
/-- Lower bound `a ≤ a + (b - a) * Φ(z)` for the uniform-CDF modulus transform when `a ≤ b`. -/
theorem lower_le_affineGaussianCdf {a b : ℝ} (hab : a ≤ b) (z : ℝ) :
    a ≤ a + (b - a) * cdf (gaussianReal 0 1) z := by
  have hΦ := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z
  linarith [mul_nonneg (sub_nonneg.mpr hab) hΦ.le]
/-- Monotonicity of `a + (b - a) * Φ(z)` in the upper bound `b`. -/
theorem affineGaussianCdf_mono_upper (a : ℝ) {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) (z : ℝ) :
    a + (b₁ - a) * cdf (gaussianReal 0 1) z ≤ a + (b₂ - a) * cdf (gaussianReal 0 1) z :=
  add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_right hb a)
    (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z).le) a
/-- Strict monotonicity of `a + (b - a) * Φ(z)` in the upper bound `b` (`0 < Φ(z)`). -/
theorem affineGaussianCdf_strictMono_upper (a : ℝ) {b₁ b₂ : ℝ} (hb : b₁ < b₂) (z : ℝ) :
    a + (b₁ - a) * cdf (gaussianReal 0 1) z < a + (b₂ - a) * cdf (gaussianReal 0 1) z :=
  add_lt_add_right (mul_lt_mul_of_pos_right (sub_lt_sub_right hb a)
    (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z)) a
/-- Optimal RBTO volume is antitone in `b` for `E_b(ω, e) = a + (b - a) * Φ(y(ω, e))`. -/
theorem optimalRbtoVolume_single_antitone_uniform_upper {Ω : Type*} [MeasurableSpace Ω]
    {M : ElasticMesh Elem Dof} {P : Measure Ω} [IsFiniteMeasure P] {p ρmin a b₁ b₂ : ℝ}
    (hp : 0 ≤ p) (hρmin : 0 < ρmin) (ha : 0 < a) (hab : a ≤ b₁) (hb : b₁ ≤ b₂)
    (y : Ω → Elem → ℝ) {dofIdx : Fin 1 → Dof} {dof₀ : Dof} (hdof : dofIdx 0 = dof₀)
    {c : ℝ} (hc : 0 ≤ c) {u0 P0 : Fin 1 → ℝ}
    (hne : {ρ | IsRbtoRiaFeasible M P p ρmin
      (fun ω e ↦ a + (b₁ - a) * cdf (gaussianReal 0 1) (y ω e))
      (Pi.single dof₀ c) dofIdx u0 P0 ρ}.Nonempty) :
    optimalRbtoVolume M P p ρmin
        (fun ω e ↦ a + (b₂ - a) * cdf (gaussianReal 0 1) (y ω e))
        (Pi.single dof₀ c) dofIdx u0 P0 ≤
      optimalRbtoVolume M P p ρmin
        (fun ω e ↦ a + (b₁ - a) * cdf (gaussianReal 0 1) (y ω e))
        (Pi.single dof₀ c) dofIdx u0 P0 :=
  optimalRbtoVolume_single_antitone_modulus hp hρmin ha
    (fun ω e ↦ lower_le_affineGaussianCdf hab (y ω e))
    (fun ω e ↦ affineGaussianCdf_mono_upper a hb (y ω e)) hdof hc hne
/-- Optimal DTO volume at mean modulus `(a + b) / 2` is antitone in `b` (`0 < a ≤ b₁ ≤ b₂`). -/
theorem optimalDtoVolume_single_antitone_uniform_mean {M : ElasticMesh Elem Dof}
    {p ρmin a b₁ b₂ : ℝ} (hp : 0 ≤ p) (hρmin : 0 < ρmin) (ha : 0 < a) (hab : a ≤ b₁)
    (hb : b₁ ≤ b₂) {dofIdx : Fin 1 → Dof} {dof₀ : Dof} (hdof : dofIdx 0 = dof₀) {c : ℝ}
    (hc : 0 ≤ c) {u0 : Fin 1 → ℝ}
    (hne : {ρ | IsDtoFeasible M p ρmin (fun _ ↦ (a + b₁) / 2)
      (Pi.single dof₀ c) dofIdx u0 ρ}.Nonempty) :
    optimalDtoVolume M p ρmin (fun _ ↦ (a + b₂) / 2) (Pi.single dof₀ c) dofIdx u0 ≤
      optimalDtoVolume M p ρmin (fun _ ↦ (a + b₁) / 2) (Pi.single dof₀ c) dofIdx u0 :=
  optimalDtoVolume_single_antitone_modulus hp hρmin ha
    (fun _ ↦ by linarith) (fun _ ↦ by linarith) hdof hc hne
end FormulationsAndMonotonicity

end Papers.arxiv_2112_14802
