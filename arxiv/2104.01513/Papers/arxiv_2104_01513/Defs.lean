module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haixia Li, "Finite time blow-up for the
   heat flow of H-surface with constant mean curvature", arXiv:2104.01513v1,
   https://arxiv.org/abs/2104.01513v1. Original paper copyright (c) 2021 Haixia Li, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Papers.arxiv_2104_01513.Wente
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.Analysis.PDE.Spectrum.Basic

import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Core Definitions and Functional Identities for Constant Mean Curvature `H`-Surface Heat Flow

This module defines the canonical Sobolev carriers, cross-product and spatial differential
operators, potential energy `E(u)` and Nehari functional `N(u)`, first Dirichlet eigenvalue `λ₁(Ω)`,
stationary `H`-surfaces, and regular solutions of the constant mean curvature `H`-surface heat flow
problem on a bounded open domain `Ω ⊆ ℝ²`.

## Main declarations

* `Papers.arxiv_2104_01513.H10Vec3`: the vector-valued Sobolev space `H¹₀(Ω; ℝ³)`.
* `Papers.arxiv_2104_01513.vec3Cross`, `Papers.arxiv_2104_01513.vec3CrossBilinL`: the wedge
  (cross) product in `ℝ³ = EuclideanSpace ℝ (Fin 3)` and its continuous bilinear form.
* `Papers.arxiv_2104_01513.partialX`, `Papers.arxiv_2104_01513.partialY`: spatial partial
  derivatives `u_x` and `u_y` on `ℝ²`.
* `Papers.arxiv_2104_01513.l2NormSq`, `Papers.arxiv_2104_01513.dirichletNormSq`,
  `Papers.arxiv_2104_01513.tripleVolumeIntegral`: the squared `L²(Ω; ℝ³)` norm `‖u‖₂²`, squared
  Dirichlet seminorm `‖u‖² = ‖∇u‖₂²`, and signed volume integral `∫_Ω u · (u_x ∧ u_y)`.
* `Papers.arxiv_2104_01513.potentialEnergy`, `Papers.arxiv_2104_01513.nehariFunctional`:
  the potential energy `E(u)` and Nehari functional `N(u)`.
* `Papers.arxiv_2104_01513.firstDirichletEigenvalue2D`: the first Dirichlet eigenvalue `λ₁(Ω)`
  of `-Δ` on `Ω`, identified with `TauCeti.PDE.firstDirichletEigenvalue`.
* `Papers.arxiv_2104_01513.IsHSurface`, `Papers.arxiv_2104_01513.IsConformalMap`,
  `Papers.arxiv_2104_01513.IsRegularHSurfaceFlow`: `H`-surfaces, conformal parameterizations,
  and regular solutions of the initial-boundary value problem for `H`-surface heat flow.

## Source correspondence

* Section 1 ((1.1), (1.2), (1.3)): `IsHSurface`, `IsConformalMap`,
  `IsRegularHSurfaceFlow`.
* Section 2 ((2.1), (2.2), (2.6)): `potentialEnergy`, `nehariFunctional`,
  `firstDirichletEigenvalue2D`, `nehariFunctional_eq_three_mul`, `nehariFunctional_le_three_mul`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_01513

open Bornology InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Matrix NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Wedge Product in `ℝ³` and Spatial Partial Derivatives on `ℝ²` -/

/-- The wedge (cross) product `a ∧ b` in `ℝ³ = EuclideanSpace ℝ (Fin 3)`, lifted from
`crossProduct` on `Fin 3 → ℝ`. -/
def vec3Cross (a b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp a) (WithLp.ofLp b))

/-- Unfolding equality for `vec3Cross`. -/
theorem vec3Cross_def (a b : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross a b = WithLp.toLp 2 (crossProduct (WithLp.ofLp a) (WithLp.ofLp b)) := by rfl

@[simp, grind =]
theorem vec3Cross_apply (a b : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    vec3Cross a b i = (WithLp.ofLp a ⨯₃ WithLp.ofLp b) i := by rfl

@[simp]
theorem vec3Cross_zero_left (a : EuclideanSpace ℝ (Fin 3)) : vec3Cross 0 a = 0 := by
  ext i; fin_cases i <;> simp [vec3Cross]

@[simp]
theorem vec3Cross_zero_right (a : EuclideanSpace ℝ (Fin 3)) : vec3Cross a 0 = 0 := by
  ext i; fin_cases i <;> simp [vec3Cross]

@[simp]
theorem vec3Cross_self (a : EuclideanSpace ℝ (Fin 3)) : vec3Cross a a = 0 := by
  ext i; fin_cases i <;> simp [vec3Cross]

/-- Anticommutativity `-(a ∧ b) = b ∧ a` of the wedge product in `ℝ³`. -/
theorem vec3Cross_anticomm (a b : EuclideanSpace ℝ (Fin 3)) :
    -(vec3Cross a b) = vec3Cross b a := by
  ext i; fin_cases i <;> simp [vec3Cross, cross_apply, mul_comm]

theorem vec3Cross_add_left (a₁ a₂ b : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross (a₁ + a₂) b = vec3Cross a₁ b + vec3Cross a₂ b := by
  ext i; fin_cases i <;> simp [vec3Cross, cross_apply]

theorem vec3Cross_add_right (a b₁ b₂ : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross a (b₁ + b₂) = vec3Cross a b₁ + vec3Cross a b₂ := by
  ext i; fin_cases i <;> simp [vec3Cross, cross_apply, mul_add] <;> ring

theorem vec3Cross_sub_left (a₁ a₂ b : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross (a₁ - a₂) b = vec3Cross a₁ b - vec3Cross a₂ b := by
  ext i; fin_cases i <;> simp [vec3Cross, cross_apply]

theorem vec3Cross_sub_right (a b₁ b₂ : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross a (b₁ - b₂) = vec3Cross a b₁ - vec3Cross a b₂ := by
  ext i; fin_cases i <;> simp [vec3Cross, cross_apply, mul_sub] <;> ring

theorem vec3Cross_smul_left (c : ℝ) (a b : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross (c • a) b = c • vec3Cross a b := by
  ext i; fin_cases i <;> simp [vec3Cross, cross_apply]

theorem vec3Cross_smul_right (c : ℝ) (a b : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross a (c • b) = c • vec3Cross a b := by
  ext i; fin_cases i <;> simp [vec3Cross, cross_apply]

@[simp]
theorem inner_self_vec3Cross (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪a, vec3Cross a b⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, vec3Cross_def,
    WithLp.ofLp_toLp]
  exact dot_self_cross (WithLp.ofLp a) (WithLp.ofLp b)

@[simp]
theorem inner_vec3Cross_self (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪b, vec3Cross a b⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, vec3Cross_def,
    WithLp.ofLp_toLp]
  exact dot_cross_self (WithLp.ofLp a) (WithLp.ofLp b)

/-- Cyclic symmetry `a · (b ∧ c) = b · (c ∧ a)` of the scalar triple product in `ℝ³`. -/
theorem inner_vec3Cross_comm (a b c : EuclideanSpace ℝ (Fin 3)) :
    ⟪a, vec3Cross b c⟫_ℝ = ⟪b, vec3Cross c a⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, vec3Cross_def]
  rw [dotProduct_comm _ (WithLp.ofLp a), dotProduct_comm _ (WithLp.ofLp b)]
  exact triple_product_permutation (WithLp.ofLp a) (WithLp.ofLp b) (WithLp.ofLp c)

/-- Lagrange's norm-squared identity `‖a ∧ b‖² = ‖a‖² ‖b‖² - ⟪a, b⟫²` in `ℝ³`. -/
theorem norm_vec3Cross_sq (a b : EuclideanSpace ℝ (Fin 3)) :
    ‖vec3Cross a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq a,
    ← real_inner_self_eq_norm_sq b]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, vec3Cross_def]
  rw [cross_dot_cross (WithLp.ofLp a) (WithLp.ofLp b) (WithLp.ofLp a) (WithLp.ofLp b),
    dotProduct_comm (WithLp.ofLp b) (WithLp.ofLp a), sq]

/-- Cauchy-Schwarz norm bound `‖a ∧ b‖ ≤ ‖a‖ ‖b‖` in `ℝ³`. -/
theorem norm_vec3Cross_le (a b : EuclideanSpace ℝ (Fin 3)) :
    ‖vec3Cross a b‖ ≤ ‖a‖ * ‖b‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg a) (norm_nonneg b))
  rw [mul_pow, norm_vec3Cross_sq]
  linarith [sq_nonneg ⟪a, b⟫_ℝ]

/-- The wedge product in `ℝ³` as a continuous bilinear map. -/
def vec3CrossBilinL :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous₂
    { toFun := fun a ↦
        { toFun := fun b ↦ vec3Cross a b
          map_add' := vec3Cross_add_right a
          map_smul' := fun c b ↦ by simp [vec3Cross_smul_right] }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ vec3Cross_add_left a₁ a₂ b
      map_smul' := fun c a ↦ LinearMap.ext fun b ↦ by simp [vec3Cross_smul_left] }
    1 fun a b ↦ by simpa [one_mul] using norm_vec3Cross_le a b

@[simp]
theorem vec3CrossBilinL_apply (a b : EuclideanSpace ℝ (Fin 3)) :
    vec3CrossBilinL a b = vec3Cross a b := by rfl

/-- First spatial partial derivative `u_x = D u (e₀)` for a map `u : ℝ² → ℝ³`. -/
def partialX (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ u x (EuclideanSpace.single 0 1)

/-- Second spatial partial derivative `u_y = D u (e₁)` for a map `u : ℝ² → ℝ³`. -/
def partialY (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ u x (EuclideanSpace.single 1 1)

/-- Unfolding equality for `partialX`. -/
theorem partialX_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    partialX u = fun x ↦ fderiv ℝ u x (EuclideanSpace.single 0 1) := by rfl

/-- Unfolding equality for `partialY`. -/
theorem partialY_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    partialY u = fun x ↦ fderiv ℝ u x (EuclideanSpace.single 1 1) := by rfl

/-- Coordinate projection commutes with `partialX` on differentiable maps. -/
theorem partialX_apply {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u x) (i : Fin 3) :
    partialX u x i = fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single 0 1) := by
  have hfd : fderiv ℝ (fun y ↦ u y i) x =
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp (fderiv ℝ u x) :=
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp x
      hu.hasFDerivAt).fderiv
  rw [partialX, hfd]
  rfl

/-- Coordinate projection commutes with `partialY` on differentiable maps. -/
theorem partialY_apply {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u x) (i : Fin 3) :
    partialY u x i = fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single 1 1) := by
  have hfd : fderiv ℝ (fun y ↦ u y i) x =
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp (fderiv ℝ u x) :=
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp x
      hu.hasFDerivAt).fderiv
  rw [partialY, hfd]
  rfl

/-- Coordinate projection commutes with the Laplacian `Δ` on `C²` maps. -/
theorem laplacian_apply {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) (i : Fin 3) :
    Δ u x i = Δ (fun y ↦ u y i) x := by
  have hproj : (fun y ↦ u y i) = (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∘ u :=
    rfl
  rw [hproj, hu.laplacian_CLM_comp_left (l := EuclideanSpace.proj i)]
  rfl

/-- The squared Frobenius norm of the Fréchet derivative of `u : ℝ² → ℝ³` equals
`‖u_x‖² + ‖u_y‖²`. -/
theorem norm_fderiv_sq_eq_partialX_add_partialY
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u x) :
    ∑ i : Fin 3, ‖∇ (fun y ↦ u y i) x‖ ^ 2 = ‖partialX u x‖ ^ 2 + ‖partialY u x‖ ^ 2 := by
  have hcomp (i : Fin 3) :
      ‖∇ (fun y ↦ u y i) x‖ ^ 2 = (partialX u x i) ^ 2 + (partialY u x i) ^ 2 := by
    have h0 : ∇ (fun y ↦ u y i) x 0 = partialX u x i := by
      have hi : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), ∇ (fun y ↦ u y i) x⟫_ℝ =
          (∇ (fun y ↦ u y i) x).ofLp 0 := by
        simpa [one_mul] using EuclideanSpace.inner_single_left 0 (1 : ℝ) (∇ (fun y ↦ u y i) x)
      rw [← hi, real_inner_comm, ← toDual_apply_apply, toDual_gradient, partialX_apply hu i]
    have h1 : ∇ (fun y ↦ u y i) x 1 = partialY u x i := by
      have hi : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), ∇ (fun y ↦ u y i) x⟫_ℝ =
          (∇ (fun y ↦ u y i) x).ofLp 1 := by
        simpa [one_mul] using EuclideanSpace.inner_single_left 1 (1 : ℝ) (∇ (fun y ↦ u y i) x)
      rw [← hi, real_inner_comm, ← toDual_apply_apply, toDual_gradient, partialY_apply hu i]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h0, h1]
  simp_rw [hcomp, Finset.sum_add_distrib]
  congr 1 <;> rw [EuclideanSpace.real_norm_sq_eq]

/-! ### 2. Sobolev Space `H¹₀(Ω; ℝ³)`, Energy `E(u)`, Nehari Functional `N(u)`, and `λ₁(Ω)` -/

/-- The vector-valued Sobolev space `H¹₀(Ω; ℝ³) = (W^{1,2}_0(Ω))³` on an open set `Ω ⊆ ℝ²`,
with Euclidean `ℓ²` product norm across the three coordinate components. -/
abbrev H10Vec3 (Omega : Opens (EuclideanSpace ℝ (Fin 2))) :=
  PiLp 2 (fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2)

/-- The squared `L²(Ω; ℝ³)` norm `‖u‖₂² = ∑_{i=1}^3 ‖u_i‖_{L²(Ω)}²` for `u ∈ H¹₀(Ω; ℝ³)`. -/
def l2NormSq {Omega : Opens (EuclideanSpace ℝ (Fin 2))} (u : H10Vec3 Omega) : ℝ :=
  ∑ i : Fin 3, ‖TauCeti.W1p.value (u i : TauCeti.W1p volume Omega 2)‖ ^ 2

/-- Unfolding equality for `l2NormSq`. -/
theorem l2NormSq_def {Omega : Opens (EuclideanSpace ℝ (Fin 2))} (u : H10Vec3 Omega) :
    l2NormSq u = ∑ i : Fin 3, ‖TauCeti.W1p.value (u i : TauCeti.W1p volume Omega 2)‖ ^ 2 := by rfl

@[simp]
theorem l2NormSq_zero {Omega : Opens (EuclideanSpace ℝ (Fin 2))} :
    l2NormSq (0 : H10Vec3 Omega) = 0 := by
  simp [l2NormSq_def, ← TauCeti.W1p.valueL_apply]

theorem l2NormSq_nonneg {Omega : Opens (EuclideanSpace ℝ (Fin 2))} (u : H10Vec3 Omega) :
    0 ≤ l2NormSq u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The squared Dirichlet seminorm `‖u‖² = ‖∇u‖₂² = ∑_{i=1}^3 ‖∇u_i‖_{L²(Ω)}²` for
`u ∈ H¹₀(Ω; ℝ³)`. -/
def dirichletNormSq {Omega : Opens (EuclideanSpace ℝ (Fin 2))} (u : H10Vec3 Omega) : ℝ :=
  ∑ i : Fin 3, ‖TauCeti.W1p.gradient (u i : TauCeti.W1p volume Omega 2)‖ ^ 2

/-- Unfolding equality for `dirichletNormSq`. -/
theorem dirichletNormSq_def {Omega : Opens (EuclideanSpace ℝ (Fin 2))} (u : H10Vec3 Omega) :
    dirichletNormSq u =
      ∑ i : Fin 3, ‖TauCeti.W1p.gradient (u i : TauCeti.W1p volume Omega 2)‖ ^ 2 := by rfl

@[simp]
theorem dirichletNormSq_zero {Omega : Opens (EuclideanSpace ℝ (Fin 2))} :
    dirichletNormSq (0 : H10Vec3 Omega) = 0 := by
  simp [dirichletNormSq_def, ← TauCeti.W1p.gradientL_apply]

theorem dirichletNormSq_nonneg {Omega : Opens (EuclideanSpace ℝ (Fin 2))} (u : H10Vec3 Omega) :
    0 ≤ dirichletNormSq u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Pointwise `ℝ³`-valued representative of `u ∈ H¹₀(Ω; ℝ³)`. -/
@[expose] def sobolevValVec {Omega : Opens (EuclideanSpace ℝ (Fin 2))} (u : H10Vec3 Omega)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ TauCeti.W1p.value (u i : TauCeti.W1p volume Omega 2) x)

/-- Pointwise `ℝ³`-valued weak `x`-partial derivative `u_x` of `u ∈ H¹₀(Ω; ℝ³)`. -/
@[expose] def sobolevPartialXVec {Omega : Opens (EuclideanSpace ℝ (Fin 2))} (u : H10Vec3 Omega)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦
    TauCeti.PDE.w1pPartialDerivL 0 (u i : TauCeti.W1p volume Omega 2) x)

/-- Pointwise `ℝ³`-valued weak `y`-partial derivative `u_y` of `u ∈ H¹₀(Ω; ℝ³)`. -/
@[expose] def sobolevPartialYVec {Omega : Opens (EuclideanSpace ℝ (Fin 2))} (u : H10Vec3 Omega)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦
    TauCeti.PDE.w1pPartialDerivL 1 (u i : TauCeti.W1p volume Omega 2) x)

/-- The signed scalar triple product volume integral `∫_Ω u · (u_x ∧ u_y)` extended continuously
to all of `H¹₀(Ω; ℝ³)` via Wente's compensated-compactness trilinear form `wenteTripleBilin`. -/
def tripleVolumeIntegral {Omega : Opens (EuclideanSpace ℝ (Fin 2))} (u : H10Vec3 Omega) : ℝ :=
  wenteTripleBilin Omega u u u

/-- Unfolding equality for `tripleVolumeIntegral`. -/
theorem tripleVolumeIntegral_def {Omega : Opens (EuclideanSpace ℝ (Fin 2))} (u : H10Vec3 Omega) :
    tripleVolumeIntegral u = wenteTripleBilin Omega u u u := by rfl

@[simp]
theorem tripleVolumeIntegral_zero {Omega : Opens (EuclideanSpace ℝ (Fin 2))} :
    tripleVolumeIntegral (0 : H10Vec3 Omega) = 0 := by
  rw [tripleVolumeIntegral_def, ← zero_smul ℝ (0 : H10Vec3 Omega),
    wenteTripleBilin_smul_left, zero_mul]

/-- Continuity of `tripleVolumeIntegral` on `H¹₀(Ω; ℝ³)`. -/
theorem continuous_tripleVolumeIntegral {Omega : Opens (EuclideanSpace ℝ (Fin 2))} :
    Continuous (fun u : H10Vec3 Omega ↦ tripleVolumeIntegral u) :=
  wenteTripleBilin_continuous_diag Omega

/-- The potential energy functional `E(u) = (1/2) ‖u‖² + (2 H₀ / 3) ∫_Ω u · (u_x ∧ u_y)`
associated with the constant mean curvature `H₀` surface flow. -/
def potentialEnergy (H₀ : ℝ) {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : H10Vec3 Omega) : ℝ :=
  (1 / 2 : ℝ) * dirichletNormSq u + (2 * H₀ / 3 : ℝ) * tripleVolumeIntegral u

/-- Unfolding equality for `potentialEnergy`. -/
theorem potentialEnergy_def (H₀ : ℝ) {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : H10Vec3 Omega) :
    potentialEnergy H₀ u =
      (1 / 2 : ℝ) * dirichletNormSq u + (2 * H₀ / 3 : ℝ) * tripleVolumeIntegral u := by rfl

@[simp]
theorem potentialEnergy_zero (H₀ : ℝ) {Omega : Opens (EuclideanSpace ℝ (Fin 2))} :
    potentialEnergy H₀ (0 : H10Vec3 Omega) = 0 := by
  simp [potentialEnergy_def]

/-- Nehari's functional `N(u) = ‖u‖² + 2 H₀ ∫_Ω u · (u_x ∧ u_y)` associated with the constant
mean curvature `H₀` surface flow. -/
def nehariFunctional (H₀ : ℝ) {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : H10Vec3 Omega) : ℝ :=
  dirichletNormSq u + 2 * H₀ * tripleVolumeIntegral u

/-- Unfolding equality for `nehariFunctional`. -/
theorem nehariFunctional_def (H₀ : ℝ) {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : H10Vec3 Omega) :
    nehariFunctional H₀ u = dirichletNormSq u + 2 * H₀ * tripleVolumeIntegral u := by rfl

@[simp]
theorem nehariFunctional_zero (H₀ : ℝ) {Omega : Opens (EuclideanSpace ℝ (Fin 2))} :
    nehariFunctional H₀ (0 : H10Vec3 Omega) = 0 := by
  simp [nehariFunctional_def]

/-- Algebraic identity `N(u) = 3 [E(u) - (1/6) ‖u‖²]` relating the Nehari and potential energy
functionals. -/
theorem nehariFunctional_eq_three_mul (H₀ : ℝ) {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : H10Vec3 Omega) :
    nehariFunctional H₀ u = 3 * (potentialEnergy H₀ u - (1 / 6 : ℝ) * dirichletNormSq u) := by
  rw [nehariFunctional_def, potentialEnergy_def]; ring

/-- The first Dirichlet eigenvalue `λ₁(Ω)` of `-Δ` on an open set `Ω ⊆ ℝ²`, defined via the
Rayleigh variational supremum on `W^{1,2}_0(Ω)` and equal to
`TauCeti.PDE.firstDirichletEigenvalue` on every bounded nonempty open set. -/
def firstDirichletEigenvalue2D (Omega : Opens (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sSup {C : ℝ | ∀ u : TauCeti.W1p0 volume Omega 2,
    C * ‖TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)‖ ^ 2 ≤
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2)‖ ^ 2}

/-- Unfolding equality for `firstDirichletEigenvalue2D`. -/
theorem firstDirichletEigenvalue2D_def (Omega : Opens (EuclideanSpace ℝ (Fin 2))) :
    firstDirichletEigenvalue2D Omega =
      sSup {C : ℝ | ∀ u : TauCeti.W1p0 volume Omega 2,
        C * ‖TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)‖ ^ 2 ≤
          ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2)‖ ^ 2} := by rfl

private lemma energyFormH1_one_zero_zero_eq_norm_gradient_sq
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))} (u : TauCeti.W1p0 volume Omega 2) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
      (u : TauCeti.W1p volume Omega 2) (u : TauCeti.W1p volume Omega 2) =
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2)‖ ^ 2 := by
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_apply,
    ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- Identification of `firstDirichletEigenvalue2D Omega` with `TauCeti.PDE.firstDirichletEigenvalue`
for the Dirichlet Laplacian `-Δ`. -/
theorem firstDirichletEigenvalue2D_eq_firstDirichletEigenvalue
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand
        ((fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x)
        ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x))
      ⊤ (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hcoercive : IsCoercive (TauCeti.PDE.energyFormH1L0 hcoeff)) :
    firstDirichletEigenvalue2D Omega = TauCeti.PDE.firstDirichletEigenvalue hcoeff hcoercive := by
  have hsymm : ∀ u v : TauCeti.W1p0 volume Omega 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (u : TauCeti.W1p volume Omega 2)
        (v : TauCeti.W1p volume Omega 2) =
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (v : TauCeti.W1p volume Omega 2)
          (u : TauCeti.W1p volume Omega 2) := fun _ _ ↦
    TauCeti.PDE.energyFormH1_comm_of_isSymm_ae
      (Filter.Eventually.of_forall fun _ ↦ Matrix.isSymm_one) _ _
  have hgr := TauCeti.PDE.isGreatest_firstDirichletEigenvalue hcoeff hcoercive hsymm hOmega_ne
  have hset : {C : ℝ | ∀ u : TauCeti.W1p0 volume Omega 2,
      C * ‖TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)‖ ^ 2 ≤
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2)‖ ^ 2} =
      {C : ℝ | ∀ u : TauCeti.W1p0 volume Omega 2,
        C * ‖TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)‖ ^ 2 ≤
          TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (u : TauCeti.W1p volume Omega 2)
            (u : TauCeti.W1p volume Omega 2)} := by
    ext C
    simp_rw [energyFormH1_one_zero_zero_eq_norm_gradient_sq]
  rw [firstDirichletEigenvalue2D_def, hset]
  exact hgr.csSup_eq

private lemma exists_laplacian_coercive_of_isBounded
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ (hcoeff : MemLp
        (fun x ↦ TauCeti.PDE.energyIntegrand
          ((fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) x)
          ((0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x)
          ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x))
        ⊤ (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))),
      ∃ hcoercive : IsCoercive (TauCeti.PDE.energyFormH1L0 hcoeff),
        firstDirichletEigenvalue2D Omega =
          TauCeti.PDE.firstDirichletEigenvalue hcoeff hcoercive ∨
        (Omega : Set (EuclideanSpace ℝ (Fin 2))) = ∅ := by
  obtain ⟨hcoeff, hcoercive⟩ := TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded hOmega_bdd
  refine ⟨hcoeff, hcoercive, ?_⟩
  rcases Set.eq_empty_or_nonempty (Omega : Set (EuclideanSpace ℝ (Fin 2))) with hemp | hne
  · exact Or.inr hemp
  · exact Or.inl (firstDirichletEigenvalue2D_eq_firstDirichletEigenvalue hne hcoeff hcoercive)

/-- On any bounded nonempty open set `Ω ⊆ ℝ²`, `λ₁(Ω)` is a Dirichlet eigenvalue of `-Δ`. -/
theorem isDirichletEigenvalue_firstDirichletEigenvalue2D
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) :
    TauCeti.PDE.IsDirichletEigenvalue volume Omega (fun _ ↦ 1) 0 0
      (firstDirichletEigenvalue2D Omega) := by
  obtain ⟨hcoeff, hcoercive, heq | hemp⟩ :=
    exists_laplacian_coercive_of_isBounded hOmega_bdd
  · rw [heq]
    exact TauCeti.PDE.isDirichletEigenvalue_first hcoeff hcoercive hOmega_bdd
      (fun _ _ ↦ TauCeti.PDE.energyFormH1_comm_of_isSymm_ae
        (Filter.Eventually.of_forall fun _ ↦ Matrix.isSymm_one) _ _) hOmega_ne
  · exact absurd hemp hOmega_ne.ne_empty

/-- On any bounded nonempty open set `Ω ⊆ ℝ²`, the first Dirichlet eigenvalue `λ₁(Ω)` is
strictly positive. -/
theorem firstDirichletEigenvalue2D_pos
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) :
    0 < firstDirichletEigenvalue2D Omega := by
  obtain ⟨hcoeff, hcoercive, heq | hemp⟩ :=
    exists_laplacian_coercive_of_isBounded hOmega_bdd
  · rw [heq]
    exact TauCeti.PDE.firstDirichletEigenvalue_pos hcoeff hcoercive hOmega_bdd
      (fun _ _ ↦ TauCeti.PDE.energyFormH1_comm_of_isSymm_ae
        (Filter.Eventually.of_forall fun _ ↦ Matrix.isSymm_one) _ _) hOmega_ne
  · exact absurd hemp hOmega_ne.ne_empty

/-- Scalar Dirichlet Poincaré inequality `λ₁(Ω) ‖w‖_{L²(Ω)}² ≤ ‖∇w‖_{L²(Ω)}²` on `W^{1,2}_0(Ω)`. -/
theorem firstDirichletEigenvalue2D_mul_norm_value_sq_le
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (w : TauCeti.W1p0 volume Omega 2) :
    firstDirichletEigenvalue2D Omega *
      ‖TauCeti.W1p.value (w : TauCeti.W1p volume Omega 2)‖ ^ 2 ≤
        ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Omega 2)‖ ^ 2 := by
  obtain ⟨hcoeff, hcoercive, heq | hemp⟩ :=
    exists_laplacian_coercive_of_isBounded hOmega_bdd
  · rw [heq, ← energyFormH1_one_zero_zero_eq_norm_gradient_sq]
    exact TauCeti.PDE.firstDirichletEigenvalue_mul_norm_value_sq_le hcoeff hcoercive
      (fun _ _ ↦ TauCeti.PDE.energyFormH1_comm_of_isSymm_ae
        (Filter.Eventually.of_forall fun _ ↦ Matrix.isSymm_one) _ _) w
  · have hval : TauCeti.W1p.value (w : TauCeti.W1p volume Omega 2) = 0 := by
      refine Lp.ext ?_
      rw [Filter.EventuallyEq, ae_iff]
      have hz : volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
        rw [hemp, Measure.restrict_empty]
      simp [hz]
    simp [hval]

/-- Vector-valued Dirichlet Poincaré inequality `λ₁(Ω) ‖u‖₂² ≤ ‖u‖²` for `u ∈ H¹₀(Ω; ℝ³)`. -/
theorem firstDirichletEigenvalue2D_mul_l2NormSq_le
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (u : H10Vec3 Omega) :
    firstDirichletEigenvalue2D Omega * l2NormSq u ≤ dirichletNormSq u := by
  rw [l2NormSq_def, dirichletNormSq_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    firstDirichletEigenvalue2D_mul_norm_value_sq_le hOmega_bdd (u i)

/-- Nehari upper bound `N(u) ≤ 3 [E(u) - (λ₁(Ω) / 6) ‖u‖₂²]` for `u ∈ H¹₀(Ω; ℝ³)`. -/
theorem nehariFunctional_le_three_mul (H₀ : ℝ)
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (u : H10Vec3 Omega) :
    nehariFunctional H₀ u ≤
      3 * (potentialEnergy H₀ u - (firstDirichletEigenvalue2D Omega / 6) * l2NormSq u) := by
  rw [nehariFunctional_eq_three_mul]
  linarith [firstDirichletEigenvalue2D_mul_l2NormSq_le hOmega_bdd u]

/-! ### 3. Sobolev-to-Classical Bridges and `H`-Surface / Heat-Flow Predicates -/

/-- When `u ∈ H¹₀(Ω; ℝ³)` agrees a.e. on `Ω` with `w : ℝ² → ℝ³`, `l2NormSq u` equals
`∫_Ω ‖w x‖²`. -/
theorem l2NormSq_eq_setIntegral_of_ae_eq {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : H10Vec3 Omega} {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hw : ∀ i : Fin 3,
      (TauCeti.W1p.value (u i : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ w x i) :
    l2NormSq u = ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖w x‖ ^ 2 := by
  rw [l2NormSq_def]
  have hterm (i : Fin 3) :
      ‖TauCeti.W1p.value (u i : TauCeti.W1p volume Omega 2)‖ ^ 2 =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), (w x i) ^ 2 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
    exact integral_congr_ae ((hw i).mono fun x hx ↦ by dsimp only; rw [hx])
  have hint (i : Fin 3) :
      Integrable (fun x ↦ (w x i) ^ 2)
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
    refine ((Lp.memLp (TauCeti.W1p.value (u i : TauCeti.W1p volume Omega 2))).norm
      |>.integrable_sq).congr ((hw i).mono fun x hx ↦ ?_)
    dsimp only; rw [hx, Real.norm_eq_abs, sq_abs]
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [EuclideanSpace.real_norm_sq_eq]

/-- When `u ∈ H¹₀(Ω; ℝ³)` represents a `C¹` map `w : ℝ² → ℝ³` on `Ω`, `dirichletNormSq u` equals
`∫_Ω (‖w_x‖² + ‖w_y‖²)`. -/
theorem dirichletNormSq_eq_setIntegral_of_contDiffOn
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))} {u : H10Vec3 Omega}
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hw_cd : ContDiffOn ℝ 1 w (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hw_ae : ∀ i : Fin 3,
      (TauCeti.W1p.value (u i : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ w x i) :
    dirichletNormSq u =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        (‖partialX w x‖ ^ 2 + ‖partialY w x‖ ^ 2) := by
  have hO := Omega.isOpen
  have hdiff : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))), DifferentiableAt ℝ w x :=
    fun x hx ↦ (hw_cd.differentiableOn one_ne_zero x hx).differentiableAt (hO.mem_nhds hx)
  have hgrad_ae (i : Fin 3) :
      (TauCeti.W1p.gradient (u i : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[volume.restrict Omega]
        ∇ (fun y ↦ w y i) := by
    have hwi : ContDiffOn ℝ 1 (fun y ↦ w y i) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn hw_cd
    have hf : ContinuousOn (fderiv ℝ (fun y ↦ w y i))
        (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      hwi.continuousOn_fderiv_of_isOpen hO le_rfl
    have hdi : ∀ y ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        DifferentiableAt ℝ (fun z ↦ w z i) y :=
      fun y hy ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.comp
        y (hdiff y hy)
    have heq := ((TauCeti.W1p.hasWeakFDerivOn (u i : TauCeti.W1p volume Omega 2)).congr_ae
      (hw_ae i)).ae_eq_fderiv (hf.locallyIntegrableOn hO.measurableSet) hdi
    filter_upwards [heq] with y hy
    exact (toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective (by
      rw [toDual_gradient]
      exact hy)
  rw [dirichletNormSq_def]
  have hterm (i : Fin 3) :
      ‖TauCeti.W1p.gradient (u i : TauCeti.W1p volume Omega 2)‖ ^ 2 =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖∇ (fun y ↦ w y i) x‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    exact integral_congr_ae ((hgrad_ae i).mono fun x hx ↦ by dsimp only; rw [hx])
  have hint (i : Fin 3) :
      Integrable (fun x ↦ ‖∇ (fun y ↦ w y i) x‖ ^ 2)
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
    refine ((Lp.memLp (TauCeti.W1p.gradient (u i : TauCeti.W1p volume Omega 2))).norm
      |>.integrable_sq).congr ((hgrad_ae i).mono fun x hx ↦ ?_)
    dsimp only; rw [hx]
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
  exact norm_fderiv_sq_eq_partialX_add_partialY (hdiff x hx)

private lemma triple_scalar_congr
    {a0 a1 a2 b0 b1 b2 ax0 ax1 ax2 bx0 bx1 bx2 ay0 ay1 ay2 by0 by1 by2 : ℝ}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2)
    (hx0 : ax0 = bx0) (hx1 : ax1 = bx1) (hx2 : ax2 = bx2)
    (hy0 : ay0 = by0) (hy1 : ay1 = by1) (hy2 : ay2 = by2) :
    a0 * (ax1 * ay2 - ay1 * ax2) + a1 * (ax2 * ay0 - ay2 * ax0) +
        a2 * (ax0 * ay1 - ay0 * ax1) =
      b0 * (bx1 * by2 - by1 * bx2) + b1 * (bx2 * by0 - by2 * bx0) +
        b2 * (bx0 * by1 - by0 * bx1) := by
  subst h0 h1 h2 hx0 hx1 hx2 hy0 hy1 hy2
  rfl

/-- When `u ∈ H¹₀(Ω; ℝ³)` represents a bounded `C¹` map `w : ℝ² → ℝ³` on `Ω`,
`tripleVolumeIntegral u` equals `∫_Ω w · (w_x ∧ w_y)`. -/
theorem tripleVolumeIntegral_eq_setIntegral_of_contDiffOn
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))} {u : H10Vec3 Omega}
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hw_cd : ContDiffOn ℝ 1 w (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hw_bd : ∃ M : ℝ, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖w x‖ ≤ M)
    (hw_ae : ∀ i : Fin 3,
      (TauCeti.W1p.value (u i : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ w x i) :
    tripleVolumeIntegral u =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪w x, vec3Cross (partialX w x) (partialY w x)⟫_ℝ := by
  have hO := Omega.isOpen
  have hdiff : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))), DifferentiableAt ℝ w x :=
    fun x hx ↦ (hw_cd.differentiableOn one_ne_zero x hx).differentiableAt (hO.mem_nhds hx)
  have hgrad_ae (i : Fin 3) :
      (TauCeti.W1p.gradient (u i : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[volume.restrict Omega]
        ∇ (fun y ↦ w y i) := by
    have hwi : ContDiffOn ℝ 1 (fun y ↦ w y i) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn hw_cd
    have hf : ContinuousOn (fderiv ℝ (fun y ↦ w y i))
        (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      hwi.continuousOn_fderiv_of_isOpen hO le_rfl
    have hdi : ∀ y ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        DifferentiableAt ℝ (fun z ↦ w z i) y :=
      fun y hy ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.comp
        y (hdiff y hy)
    have heq := ((TauCeti.W1p.hasWeakFDerivOn (u i : TauCeti.W1p volume Omega 2)).congr_ae
      (hw_ae i)).ae_eq_fderiv (hf.locallyIntegrableOn hO.measurableSet) hdi
    filter_upwards [heq] with y hy
    exact (toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective (by
      rw [toDual_gradient]
      exact hy)
  have hpd_ae (j : Fin 2) (i : Fin 3) :
      (TauCeti.PDE.w1pPartialDerivL j (u i : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega]
        fun x ↦ fderiv ℝ (fun y ↦ w y i) x (EuclideanSpace.single j 1) := by
    filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae j (u i : TauCeti.W1p volume Omega 2),
      hgrad_ae i] with x hx1 hx2
    rw [hx1, hx2, ← toDual_apply_apply, toDual_gradient]
  obtain ⟨M, hM⟩ := hw_bd
  have hu_bd (i : Fin 3) : ∃ M' : ℝ, ∀ᵐ x ∂volume.restrict Omega,
      |TauCeti.W1p.value (u i : TauCeti.W1p volume Omega 2) x| ≤ M' := by
    refine ⟨M, ?_⟩
    filter_upwards [hw_ae i, ae_restrict_mem hO.measurableSet] with x hval hxΩ
    rw [hval]
    exact (Real.norm_eq_abs (w x i)).symm.le.trans ((PiLp.norm_apply_le (w x) i).trans (hM x hxΩ))
  rw [tripleVolumeIntegral_def, wenteTripleBilin_eq_setIntegral_of_bounded_left_diag hu_bd]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 hw_ae, ae_all_iff.2 (hpd_ae 0), ae_all_iff.2 (hpd_ae 1),
    ae_restrict_mem hO.measurableSet] with x hval hpx hpy hxΩ
  have hd := hdiff x hxΩ
  have h1 := triple_scalar_congr (hval 0) (hval 1) (hval 2)
    ((hpx 0).trans (partialX_apply hd 0).symm)
    ((hpx 1).trans (partialX_apply hd 1).symm)
    ((hpx 2).trans (partialX_apply hd 2).symm)
    ((hpy 0).trans (partialY_apply hd 0).symm)
    ((hpy 1).trans (partialY_apply hd 1).symm)
    ((hpy 2).trans (partialY_apply hd 2).symm)
  refine h1.trans ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  simp only [vec3Cross_apply, cross_apply, Matrix.head_cons, Matrix.tail_cons,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ring

/-- A `C²` map `u : ℝ² → ℝ³` on an open set `Ω ⊆ ℝ²` is an `H`-surface (parameterized over `Ω`)
for a continuous function `H : ℝ³ → ℝ` if `Δ u = 2 H(u) (u_x ∧ u_y)` throughout `Ω`. -/
@[expose] def IsHSurface (H : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContDiffOn ℝ 2 u (Omega : Set (EuclideanSpace ℝ (Fin 2))) ∧
    ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      Δ u x = (2 * H (u x)) • vec3Cross (partialX u x) (partialY u x)

/-- Unfolding equivalence for `IsHSurface`. -/
@[grind =]
theorem isHSurface_iff (H : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    IsHSurface H Omega u ↔
      ContDiffOn ℝ 2 u (Omega : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          Δ u x = (2 * H (u x)) • vec3Cross (partialX u x) (partialY u x) := Iff.rfl

/-- A differentiable map `u : ℝ² → ℝ³` is conformal on `Ω` if `⟪u_x, u_y⟫ = 0` and
`‖u_x‖² = ‖u_y‖²` on `Ω`. -/
@[expose] def IsConformalMap (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  DifferentiableOn ℝ u (Omega : Set (EuclideanSpace ℝ (Fin 2))) ∧
    ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪partialX u x, partialY u x⟫_ℝ = 0 ∧ ‖partialX u x‖ ^ 2 = ‖partialY u x‖ ^ 2

/-- Unfolding equivalence for `IsConformalMap`. -/
@[grind =]
theorem isConformalMap_iff (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    IsConformalMap Omega u ↔
      DifferentiableOn ℝ u (Omega : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          ⟪partialX u x, partialY u x⟫_ℝ = 0 ∧ ‖partialX u x‖ ^ 2 = ‖partialY u x‖ ^ 2 := Iff.rfl

/-- A regular solution `u : ℝ → ℝ² → ℝ³` on `Ω × [0, T)` (`T > 0`) to the initial-boundary
value problem for the constant mean curvature `H₀` surface heat flow with homogeneous Dirichlet
boundary condition `u = 0` on `∂Ω × (0, T)` and initial datum `u₀ ∈ H¹₀(Ω; ℝ³)`:
`u_t = Δ u - 2 H₀ (u_x ∧ u_y)` on `Ω × (0, T)`. -/
@[expose] def IsRegularHSurfaceFlow (H₀ : ℝ) (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (u₀ : H10Vec3 Omega) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  0 < T ∧
    ∃ (uSob utSob : ℝ → H10Vec3 Omega)
      (ut : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
      uSob 0 = u₀ ∧
      ContinuousOn uSob (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, ∀ i : Fin 3,
        (TauCeti.W1p.value (uSob t i : TauCeti.W1p volume Omega 2) :
          EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ u t x i) ∧
      (∀ t ∈ Ioo 0 T,
        HasDerivAt uSob (utSob t) t ∧
        ContDiffOn ℝ 2 (u t) (Omega : Set (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          HasDerivAt (fun s ↦ u s x) (ut t x) t ∧
          ut t x = Δ (u t) x - (2 * H₀) • vec3Cross (partialX (u t) x) (partialY (u t) x)))

end Papers.arxiv_2104_01513
