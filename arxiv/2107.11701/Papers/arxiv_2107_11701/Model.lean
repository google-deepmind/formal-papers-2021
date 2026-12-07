module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min-Jhe Lu, Wenrui Hao, Chun Liu, John
   Lowengrub, Shuwang Li, "Nonlinear simulation of vascular tumor growth with chemotaxis and the
   control of necrosis", arXiv:2107.11701v2, https://arxiv.org/abs/2107.11701, DOI:
   https://doi.org/10.1016/j.jcp.2022.111153. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Sharp-Interface Vascular Tumor Growth Model, Non-Dimensionalization, and Modified Pressure

This module formalizes the dimensional sharp-interface vascular tumor growth model with
chemotaxis and a controlled necrotic core, its non-dimensionalization, and the algebraic modified
pressure transformation reducing the pressure Poisson equation to Laplace's equation in arbitrary
Euclidean dimension `d`.

All results are proved under standard Lean axioms on canonical `EuclideanSpace ℝ (Fin d)`
carriers using Mathlib's `Laplacian.laplacian`, `gradient`, `fderiv`, and `LinearMap.trace`.
We also record a concrete smooth counterexample witnessing the omitted `λ / D` factor in the
dimensional pressure equation of the source manuscript, together with the corrected identity and
a smooth non-vacuity witness satisfying the complete non-dimensional and modified-pressure system.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_11701

open InnerProductSpace Laplacian
open scoped RealInnerProductSpace ContDiff

/-! ### Dimensional Sharp-Interface Model -/

/-- The dimensional Chemo-Darcy tumor cell velocity field `u = -μ ∇p + χ_σ ∇σ`. -/
def chemoDarcyVelocity {d : ℕ} (μ χ_σ : ℝ)
    (p σ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -(μ • gradient p x) + χ_σ • gradient σ x

/-- Definitional unfolding of `chemoDarcyVelocity`. -/
theorem chemoDarcyVelocity_def {d : ℕ} (μ χ_σ : ℝ)
    (p σ : EuclideanSpace ℝ (Fin d) → ℝ) :
    chemoDarcyVelocity μ χ_σ p σ = fun x ↦ -(μ • gradient p x) + χ_σ • gradient σ x := by
  rfl

/-- Pointwise evaluation of `chemoDarcyVelocity`. -/
@[simp]
theorem chemoDarcyVelocity_apply {d : ℕ} (μ χ_σ : ℝ)
    (p σ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    chemoDarcyVelocity μ χ_σ p σ x = -(μ • gradient p x) + χ_σ • gradient σ x := by
  rfl

/-- The Euclidean divergence `∇ · u` of a vector field on `EuclideanSpace ℝ (Fin d)`. -/
def divEuclidean {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, inner ℝ (fderiv ℝ u x (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)

/-- Definitional unfolding of `divEuclidean`. -/
theorem divEuclidean_def {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    divEuclidean u = fun x ↦
      ∑ i : Fin d,
        inner ℝ (fderiv ℝ u x (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1) := by
  rfl

/-- Pointwise evaluation of `divEuclidean`. -/
@[simp]
theorem divEuclidean_apply {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    divEuclidean u x =
      ∑ i : Fin d,
        inner ℝ (fderiv ℝ u x (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1) := by
  rfl

/-- The Euclidean divergence equals the linear-algebraic trace of the Fréchet derivative. -/
theorem divEuclidean_eq_trace {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    divEuclidean u x =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ u x).toLinearMap := by
  classical
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [divEuclidean_apply, Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [b.coe_toBasis_repr_apply, b.repr_apply_apply, real_inner_comm]
  simp [b]

/-- Divergence is additive on differentiable vector fields. -/
theorem divEuclidean_add {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    divEuclidean (fun y ↦ u y + v y) x = divEuclidean u x + divEuclidean v x := by
  rw [divEuclidean_eq_trace, divEuclidean_eq_trace, divEuclidean_eq_trace,
    fderiv_fun_add hu hv, ContinuousLinearMap.toLinearMap_add, map_add]

/-- Divergence commutes with negation on vector fields. -/
theorem divEuclidean_neg {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    divEuclidean (fun y ↦ -u y) x = -divEuclidean u x := by
  rw [divEuclidean_eq_trace, divEuclidean_eq_trace, fderiv_fun_neg,
    ContinuousLinearMap.toLinearMap_neg, map_neg]

/-- Divergence is homogeneous with respect to constant scalar multiplication. -/
theorem divEuclidean_const_smul {d : ℕ} (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) :
    divEuclidean (fun y ↦ c • u y) x = c * divEuclidean u x := by
  rw [divEuclidean_eq_trace, divEuclidean_eq_trace]
  have hfd : fderiv ℝ (fun y ↦ c • u y) x = c • fderiv ℝ u x :=
    (hu.hasFDerivAt.const_smul c).fderiv
  rw [hfd, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]

/-- The divergence of the gradient of a twice continuously differentiable function is its
Laplacian. -/
theorem divEuclidean_gradient {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) :
    divEuclidean (gradient f) x = Δ f x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hfd,
    divEuclidean_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hstep : fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.basisFun (Fin d) ℝ i)) x =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin d) ℝ i)).comp
        (fderiv ℝ (fderiv ℝ f) x) :=
    (HasFDerivAt.comp x
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin d) ℝ i)).hasFDerivAt
      hfd.hasFDerivAt).fderiv
  let dualInv :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap
  have hdual : fderiv ℝ (gradient f) x = dualInv.comp (fderiv ℝ (fderiv ℝ f) x) :=
    (dualInv.hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
  rw [hstep, hdual]
  simp only [EuclideanSpace.basisFun_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, dualInv]
  exact InnerProductSpace.toDual_symm_apply

/-- The divergence of the Chemo-Darcy velocity field equals `-μ Δp + χ_σ Δσ`. -/
theorem divEuclidean_chemoDarcyVelocity {d : ℕ} (μ χ_σ : ℝ)
    {p σ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hp : ContDiffAt ℝ 2 p x) (hσ : ContDiffAt ℝ 2 σ x) :
    divEuclidean (chemoDarcyVelocity μ χ_σ p σ) x = -μ * Δ p x + χ_σ * Δ σ x := by
  have hgradp : DifferentiableAt ℝ (gradient p) x := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ p) x :=
      (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap).differentiableAt.comp x hfd
  have hgradσ : DifferentiableAt ℝ (gradient σ) x := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ σ) x :=
      (hσ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap).differentiableAt.comp x hfd
  have h1 : DifferentiableAt ℝ (fun y ↦ -(μ • gradient p y)) x :=
    (hgradp.const_smul μ).neg
  have h2 : DifferentiableAt ℝ (fun y ↦ χ_σ • gradient σ y) x :=
    hgradσ.const_smul χ_σ
  rw [chemoDarcyVelocity_def, divEuclidean_add h1 h2, divEuclidean_neg,
    divEuclidean_const_smul μ hgradp, divEuclidean_const_smul χ_σ hgradσ,
    divEuclidean_gradient hp, divEuclidean_gradient hσ]
  ring

/-- Combining Chemo-Darcy's law with mass conservation yields the exact dimensional pressure
equation `-μ Δp = (λ_M / σ_∞) σ - χ_σ Δσ - λ_A`. -/
theorem dimensional_pressure_pde {d : ℕ} (μ χ_σ lamM sigInf lamA : ℝ)
    {p σ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hp : ContDiffAt ℝ 2 p x) (hσ : ContDiffAt ℝ 2 σ x)
    (hMass : divEuclidean (chemoDarcyVelocity μ χ_σ p σ) x = lamM * (σ x / sigInf) - lamA) :
    -μ * Δ p x = (lamM / sigInf) * σ x - χ_σ * Δ σ x - lamA := by
  rw [divEuclidean_chemoDarcyVelocity μ χ_σ hp hσ] at hMass
  have hmul : lamM * (σ x / sigInf) = (lamM / sigInf) * σ x := by ring
  linarith

/-- Under the quasi-steady nutrient balance `D Δσ = λ σ` with `D ≠ 0`, the dimensional pressure
equation takes the form `-μ Δp = (λ_M / σ_∞ - χ_σ (λ / D)) σ - λ_A`. -/
theorem dimensional_pressure_pde_quasiSteady {d : ℕ} (μ χ_σ lamM sigInf lamA D lam : ℝ)
    {p σ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hp : ContDiffAt ℝ 2 p x) (hσ : ContDiffAt ℝ 2 σ x) (hD : D ≠ 0)
    (hMass : divEuclidean (chemoDarcyVelocity μ χ_σ p σ) x = lamM * (σ x / sigInf) - lamA)
    (hNut : D * Δ σ x = lam * σ x) :
    -μ * Δ p x = (lamM / sigInf - χ_σ * (lam / D)) * σ x - lamA := by
  have hpress := dimensional_pressure_pde μ χ_σ lamM sigInf lamA hp hσ hMass
  have hΔσ : Δ σ x = (lam / D) * σ x := by
    field_simp [hD]
    linarith
  rw [hΔσ] at hpress
  linarith

/-- The dimensional normal velocity `V = u · n` of the tumor boundary. -/
def normalVelocityDim {d : ℕ} (μ χ_σ : ℝ)
    (p σ : EuclideanSpace ℝ (Fin d) → ℝ) (x n : EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ (chemoDarcyVelocity μ χ_σ p σ x) n

/-- Definitional unfolding of `normalVelocityDim`. -/
theorem normalVelocityDim_def {d : ℕ} (μ χ_σ : ℝ)
    (p σ : EuclideanSpace ℝ (Fin d) → ℝ) :
    normalVelocityDim μ χ_σ p σ = fun x n ↦ inner ℝ (chemoDarcyVelocity μ χ_σ p σ x) n := by
  rfl

/-- Pointwise evaluation of `normalVelocityDim`. -/
@[simp]
theorem normalVelocityDim_apply {d : ℕ} (μ χ_σ : ℝ)
    (p σ : EuclideanSpace ℝ (Fin d) → ℝ) (x n : EuclideanSpace ℝ (Fin d)) :
    normalVelocityDim μ χ_σ p σ x n = inner ℝ (chemoDarcyVelocity μ χ_σ p σ x) n := by
  rfl

/-- Normal velocity expressed in terms of directional derivatives `-μ ∂p/∂n + χ_σ ∂σ/∂n`. -/
theorem normalVelocityDim_eq_fderiv {d : ℕ} (μ χ_σ : ℝ)
    (p σ : EuclideanSpace ℝ (Fin d) → ℝ) (x n : EuclideanSpace ℝ (Fin d)) :
    normalVelocityDim μ χ_σ p σ x n = -μ * fderiv ℝ p x n + χ_σ * fderiv ℝ σ x n := by
  simp only [normalVelocityDim_apply, chemoDarcyVelocity_apply, inner_add_left,
    inner_neg_left, real_inner_smul_left, inner_gradient_left]
  ring

/-- The static necrotic boundary condition is equivalent to vanishing dimensional normal
velocity. -/
theorem normalVelocityDim_eq_zero_iff {d : ℕ} (μ χ_σ : ℝ)
    (p σ : EuclideanSpace ℝ (Fin d) → ℝ) (x n₀ : EuclideanSpace ℝ (Fin d)) :
    normalVelocityDim μ χ_σ p σ x n₀ = 0 ↔
      0 = -μ * fderiv ℝ p x n₀ + χ_σ * fderiv ℝ σ x n₀ := by
  rw [normalVelocityDim_eq_fderiv, eq_comm]

/-! ### Helper for Planar Exponential Test Fields and Dimensional Counterexample -/

/-- Laplacian of a coordinate exponential `x ↦ exp (c * x 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
private theorem laplacian_exp_coord0 (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (c * y 0)) x = c ^ 2 * Real.exp (c * x 0) := by
  let F : ℝ → ℝ := fun t ↦ Real.exp (c * t)
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hF_cd : ContDiff ℝ 2 F :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hq_cd : ContDiff ℝ 2 proj0 := proj0.contDiff
  have hcomp : (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (c * y 0)) = F ∘ proj0 := rfl
  rw [hcomp, ContDiffAt.laplacian_comp hF_cd.contDiffAt hq_cd.contDiffAt]
  have hderivF : ∀ t, deriv F t = c * Real.exp (c * t) := fun t ↦ by
    have hd : HasDerivAt F (Real.exp (c * t) * (c * 1)) t :=
      (hasDerivAt_id t |>.const_mul c).exp
    rw [hd.deriv]
    ring
  have hderiv2F : deriv (deriv F) (proj0 x) = c ^ 2 * Real.exp (c * proj0 x) := by
    have hfun : deriv F = fun t ↦ c * Real.exp (c * t) := funext hderivF
    rw [hfun]
    have hd : HasDerivAt (fun t ↦ c * Real.exp (c * t))
        (c * (Real.exp (c * proj0 x) * (c * 1))) (proj0 x) :=
      ((hasDerivAt_id (proj0 x) |>.const_mul c).exp).const_mul c
    rw [hd.deriv]
    ring
  have hgradq : gradient proj0 x = EuclideanSpace.single (0 : Fin 2) 1 := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    convert proj0.hasFDerivAt (x := x) using 1
    ext v
    simp [proj0, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  have hΔq : Δ (⇑proj0) x = 0 := by
    rw [TauCeti.laplacian_eq_traceL]
    have hfd : fderiv ℝ (⇑proj0) = fun _ ↦ proj0 := by
      ext y v
      rw [proj0.hasFDerivAt.fderiv]
    rw [hfd, fderiv_fun_const]
    simp
  rw [hderiv2F, hgradq, hΔq]
  simp [proj0]

/-- Counterexample showing that the dimensional pressure equation with `χ_σ` instead of
`χ_σ (λ / D)` fails on genuine smooth positive fields satisfying both Chemo-Darcy mass
conservation and the quasi-steady nutrient balance `D Δσ = λ σ`. -/
theorem dimensional_pressure_erratum_counterexample :
    ∃ (D lam μ χ_σ lamM sigInf lamA : ℝ) (p σ : EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < D ∧ 0 < lam ∧ 0 < μ ∧ 0 < χ_σ ∧ 0 < lamM ∧ 0 < sigInf ∧ 0 ≤ lamA ∧
      ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ σ ∧ (∀ x, 0 < σ x) ∧
      (∀ x, D * Δ σ x = lam * σ x) ∧
      (∀ x, divEuclidean (chemoDarcyVelocity μ χ_σ p σ) x = lamM * (σ x / sigInf) - lamA) ∧
      -μ * Δ p 0 ≠ (lamM / sigInf - χ_σ) * σ 0 - lamA := by
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let σ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (2 * x 0)
  let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (3 / 4 : ℝ) * Real.exp (2 * x 0)
  have hσ_smooth : ContDiff ℝ ∞ σ :=
    Real.contDiff_exp.comp (contDiff_const.mul proj0.contDiff)
  have hp_smooth : ContDiff ℝ ∞ p := contDiff_const.mul hσ_smooth
  have hΔσ : ∀ x, Δ σ x = 4 * Real.exp (2 * x 0) := fun x ↦ by
    have h := laplacian_exp_coord0 2 x
    norm_num at h
    exact h
  have hΔp : ∀ x, Δ p x = 3 * Real.exp (2 * x 0) := fun x ↦ by
    have hsm : p = (3 / 4 : ℝ) • σ := rfl
    rw [hsm, InnerProductSpace.laplacian_smul (3 / 4 : ℝ) (hσ_smooth.contDiffAt.of_le (by simp)),
      hΔσ x, smul_eq_mul]
    ring
  refine ⟨2, 8, 1, 1, 1, 1, 0, p, σ,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hp_smooth, hσ_smooth, fun x ↦ Real.exp_pos _, ?_, ?_, ?_⟩
  · intro x
    rw [hΔσ x]
    dsimp [σ]
    ring
  · intro x
    rw [divEuclidean_chemoDarcyVelocity 1 1
      (hp_smooth.contDiffAt.of_le (by simp)) (hσ_smooth.contDiffAt.of_le (by simp)),
      hΔp x, hΔσ x]
    dsimp [σ]
    ring
  · rw [hΔp 0]
    simp [σ]

/-! ### Non-Dimensionalization -/

/-- Characteristic nutrient diffusion length `L = √(D / λ)`. -/
def diffusionLength (D lam : ℝ) : ℝ :=
  Real.sqrt (D / lam)

/-- Definitional unfolding of `diffusionLength`. -/
theorem diffusionLength_def : diffusionLength = fun D lam ↦ Real.sqrt (D / lam) := by
  rfl

/-- Pointwise evaluation of `diffusionLength`. -/
@[simp]
theorem diffusionLength_apply (D lam : ℝ) :
    diffusionLength D lam = Real.sqrt (D / lam) := by
  rfl

/-- Square of the diffusion length for `D ≥ 0` and `λ > 0`. -/
theorem diffusionLength_sq {D lam : ℝ} (hD : 0 ≤ D) (hlam : 0 < lam) :
    (diffusionLength D lam) ^ 2 = D / lam :=
  Real.sq_sqrt (div_nonneg hD hlam.le)

/-- Positivity of the diffusion length for `D > 0` and `λ > 0`. -/
theorem diffusionLength_pos {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam) :
    0 < diffusionLength D lam :=
  Real.sqrt_pos.mpr (div_pos hD hlam)

/-- Intrinsic chemotaxis rate `λ_χ = χ̄_σ σ^∞ / L^2`. -/
def taxisRate (chiBar sigInf D lam : ℝ) : ℝ :=
  chiBar * sigInf / (diffusionLength D lam) ^ 2

/-- Definitional unfolding of `taxisRate`. -/
theorem taxisRate_def :
    taxisRate = fun chiBar sigInf D lam ↦ chiBar * sigInf / (diffusionLength D lam) ^ 2 := by
  rfl

/-- Pointwise evaluation of `taxisRate`. -/
@[simp]
theorem taxisRate_apply (chiBar sigInf D lam : ℝ) :
    taxisRate chiBar sigInf D lam = chiBar * sigInf / (diffusionLength D lam) ^ 2 := by
  rfl

/-- Characteristic pressure `p_s = χ̄_σ σ^∞ / μ`. -/
def charPressure (chiBar sigInf mu : ℝ) : ℝ :=
  chiBar * sigInf / mu

/-- Definitional unfolding of `charPressure`. -/
theorem charPressure_def : charPressure = fun chiBar sigInf mu ↦ chiBar * sigInf / mu := by
  rfl

/-- Pointwise evaluation of `charPressure`. -/
@[simp]
theorem charPressure_apply (chiBar sigInf mu : ℝ) :
    charPressure chiBar sigInf mu = chiBar * sigInf / mu := by
  rfl

/-- Identity `p_s = λ_χ L^2 / μ` relating characteristic pressure to the taxis rate. -/
theorem charPressure_eq_taxisRate {D lam : ℝ} (chiBar sigInf mu : ℝ)
    (hD : 0 < D) (hlam : 0 < lam) :
    charPressure chiBar sigInf mu =
      taxisRate chiBar sigInf D lam * (diffusionLength D lam) ^ 2 / mu := by
  have hL : (diffusionLength D lam) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (diffusionLength_pos hD hlam).ne'
  simp only [charPressure_apply, taxisRate_apply]
  rw [div_mul_cancel₀ _ hL]

/-- Dimensionless proliferation rate `𝒫 = λ_M / λ_χ`. -/
def dimlessP (lamM taxisR : ℝ) : ℝ :=
  lamM / taxisR

/-- Definitional unfolding of `dimlessP`. -/
theorem dimlessP_def : dimlessP = fun lamM taxisR ↦ lamM / taxisR := by
  rfl

/-- Pointwise evaluation of `dimlessP`. -/
@[simp]
theorem dimlessP_apply (lamM taxisR : ℝ) : dimlessP lamM taxisR = lamM / taxisR := by
  rfl

/-- Dimensionless apoptosis parameter `𝒜 = λ_A / λ_M`. -/
def dimlessA (lamA lamM : ℝ) : ℝ :=
  lamA / lamM

/-- Definitional unfolding of `dimlessA`. -/
theorem dimlessA_def : dimlessA = fun lamA lamM ↦ lamA / lamM := by
  rfl

/-- Pointwise evaluation of `dimlessA`. -/
@[simp]
theorem dimlessA_apply (lamA lamM : ℝ) : dimlessA lamA lamM = lamA / lamM := by
  rfl

/-- Dimensionless inverse adhesion parameter `𝒢̃⁻¹ = μ γ / (λ_χ L^3)`. -/
def dimlessGInv (mu gamma taxisR L : ℝ) : ℝ :=
  mu * gamma / (taxisR * L ^ 3)

/-- Definitional unfolding of `dimlessGInv`. -/
theorem dimlessGInv_def :
    dimlessGInv = fun mu gamma taxisR L ↦ mu * gamma / (taxisR * L ^ 3) := by
  rfl

/-- Pointwise evaluation of `dimlessGInv`. -/
@[simp]
theorem dimlessGInv_apply (mu gamma taxisR L : ℝ) :
    dimlessGInv mu gamma taxisR L = mu * gamma / (taxisR * L ^ 3) := by
  rfl

/-- Ratio of diffusion to taxis time scales `ε = λ_χ / λ`. -/
def dimlessEpsilon (taxisR lam : ℝ) : ℝ :=
  taxisR / lam

/-- Definitional unfolding of `dimlessEpsilon`. -/
theorem dimlessEpsilon_def : dimlessEpsilon = fun taxisR lam ↦ taxisR / lam := by
  rfl

/-- Pointwise evaluation of `dimlessEpsilon`. -/
@[simp]
theorem dimlessEpsilon_apply (taxisR lam : ℝ) :
    dimlessEpsilon taxisR lam = taxisR / lam := by
  rfl

/-- Dimensionless chemotaxis coefficient `χ̃_σ = χ_σ / χ̄_σ`. -/
def dimlessChi (chiSig chiBar : ℝ) : ℝ :=
  chiSig / chiBar

/-- Definitional unfolding of `dimlessChi`. -/
theorem dimlessChi_def : dimlessChi = fun chiSig chiBar ↦ chiSig / chiBar := by
  rfl

/-- Pointwise evaluation of `dimlessChi`. -/
@[simp]
theorem dimlessChi_apply (chiSig chiBar : ℝ) :
    dimlessChi chiSig chiBar = chiSig / chiBar := by
  rfl

/-- Dimensionless angiogenesis factor `β̃ = L β`. -/
def dimlessBeta (L beta : ℝ) : ℝ :=
  L * beta

/-- Definitional unfolding of `dimlessBeta`. -/
theorem dimlessBeta_def : dimlessBeta = fun L beta ↦ L * beta := by
  rfl

/-- Pointwise evaluation of `dimlessBeta`. -/
@[simp]
theorem dimlessBeta_apply (L beta : ℝ) : dimlessBeta L beta = L * beta := by
  rfl

/-- Dimensionless necrotic nutrient threshold `σ_under = σ^N / σ^∞`. -/
def dimlessSigmaUnder (sigN sigInf : ℝ) : ℝ :=
  sigN / sigInf

/-- Definitional unfolding of `dimlessSigmaUnder`. -/
theorem dimlessSigmaUnder_def :
    dimlessSigmaUnder = fun sigN sigInf ↦ sigN / sigInf := by
  rfl

/-- Pointwise evaluation of `dimlessSigmaUnder`. -/
@[simp]
theorem dimlessSigmaUnder_apply (sigN sigInf : ℝ) :
    dimlessSigmaUnder sigN sigInf = sigN / sigInf := by
  rfl

/-- Space-time rescaled scalar field `f̃(t', x') = f(t' / scaleT, scaleL • x') / scaleVal`. -/
def rescaledField {d : ℕ} (scaleL scaleT scaleVal : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t' : ℝ) (x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f (t' / scaleT) (scaleL • x') / scaleVal

/-- Definitional unfolding of `rescaledField`. -/
theorem rescaledField_def {d : ℕ} (scaleL scaleT scaleVal : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    rescaledField scaleL scaleT scaleVal f =
      fun t' x' ↦ f (t' / scaleT) (scaleL • x') / scaleVal := by
  rfl

/-- Pointwise evaluation of `rescaledField`. -/
@[simp]
theorem rescaledField_apply {d : ℕ} (scaleL scaleT scaleVal : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t' : ℝ) (x' : EuclideanSpace ℝ (Fin d)) :
    rescaledField scaleL scaleT scaleVal f t' x' = f (t' / scaleT) (scaleL • x') / scaleVal := by
  rfl

/-- Spatially rescaled scalar field `f̃(x') = f(scaleL • x') / scaleVal`. -/
def rescaledSpatial {d : ℕ} (scaleL scaleVal : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f (scaleL • x') / scaleVal

/-- Definitional unfolding of `rescaledSpatial`. -/
theorem rescaledSpatial_def {d : ℕ} (scaleL scaleVal : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    rescaledSpatial scaleL scaleVal f = fun x' ↦ f (scaleL • x') / scaleVal := by
  rfl

/-- Pointwise evaluation of `rescaledSpatial`. -/
@[simp]
theorem rescaledSpatial_apply {d : ℕ} (scaleL scaleVal : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x' : EuclideanSpace ℝ (Fin d)) :
    rescaledSpatial scaleL scaleVal f x' = f (scaleL • x') / scaleVal := by
  rfl

/-- Time derivative of a space-time rescaled scalar field. -/
theorem deriv_rescaledField_time {d : ℕ} (scaleL scaleT scaleVal : ℝ)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t' : ℝ} {x' : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ (fun t ↦ f t (scaleL • x')) (t' / scaleT)) :
    deriv (fun s ↦ rescaledField scaleL scaleT scaleVal f s x') t' =
      deriv (fun t ↦ f t (scaleL • x')) (t' / scaleT) / (scaleT * scaleVal) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s / scaleT) (1 / scaleT) t' :=
    (hasDerivAt_id t').div_const scaleT
  have h2 : HasDerivAt (fun s : ℝ ↦ f (s / scaleT) (scaleL • x'))
      (deriv (fun t ↦ f t (scaleL • x')) (t' / scaleT) * (1 / scaleT)) t' := by
    simpa only [Function.comp_def] using hf.hasDerivAt.comp t' h1
  have h3 : HasDerivAt (fun s : ℝ ↦ f (s / scaleT) (scaleL • x') / scaleVal)
      (deriv (fun t ↦ f t (scaleL • x')) (t' / scaleT) * (1 / scaleT) / scaleVal) t' :=
    h2.div_const scaleVal
  rw [rescaledField_def]
  dsimp only
  rw [h3.deriv]
  ring

/-- Directional Fréchet derivative of a spatially rescaled scalar field. -/
theorem fderiv_rescaledSpatial {d : ℕ} (scaleL scaleVal : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x' v : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f (scaleL • x')) :
    fderiv ℝ (rescaledSpatial scaleL scaleVal f) x' v =
      (scaleL / scaleVal) * fderiv ℝ f (scaleL • x') v := by
  have hsmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ scaleL • y)
      (scaleL • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x' :=
    (hasFDerivAt_id x').const_smul scaleL
  have hcomp : HasFDerivAt (fun y ↦ f (scaleL • y))
      ((fderiv ℝ f (scaleL • x')).comp
        (scaleL • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x' :=
    hf.hasFDerivAt.comp x' hsmul
  have hdiv : HasFDerivAt (rescaledSpatial scaleL scaleVal f)
      (scaleVal⁻¹ • ((fderiv ℝ f (scaleL • x')).comp
        (scaleL • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))) x' := by
    have hfun : rescaledSpatial scaleL scaleVal f = fun y ↦ scaleVal⁻¹ * f (scaleL • y) := by
      ext y
      rw [rescaledSpatial_apply, div_eq_inv_mul]
    rw [hfun]
    exact hcomp.const_mul scaleVal⁻¹
  rw [hdiv.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  ring

/-- Laplacian of a spatially rescaled scalar field. -/
theorem laplacian_rescaledSpatial {d : ℕ} (scaleL scaleVal : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x' : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f (scaleL • x')) :
    Δ (rescaledSpatial scaleL scaleVal f) x' =
      (scaleL ^ 2 / scaleVal) * Δ f (scaleL • x') := by
  have hlin : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ scaleL • y) x' :=
    (scaleL • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).contDiff.contDiffAt
  have hsmul_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ f (scaleL • y)) x' :=
    hf.comp x' hlin
  have hfun : rescaledSpatial scaleL scaleVal f =
      scaleVal⁻¹ • (fun y ↦ f (scaleL • y)) := by
    ext y
    simp [rescaledSpatial_apply, div_eq_inv_mul]
  rw [hfun, InnerProductSpace.laplacian_smul scaleVal⁻¹ hsmul_cd,
    TauCeti.laplacian_comp_smul_right scaleL f]
  simp only [smul_eq_mul]
  ring

/-- Non-dimensionalization of the time-dependent nutrient reaction-diffusion equation into
`ε ∂_{t̃} σ̃ = Δ̃ σ̃ - σ̃` with `ε = λ_χ / λ`. -/
theorem nondim_nutrient_rde {d : ℕ} (D lam chiBar sigInf : ℝ)
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {t' : ℝ} {x' : EuclideanSpace ℝ (Fin d)}
    (hD : 0 < D) (hlam : 0 < lam) (hsig : sigInf ≠ 0)
    (ht : DifferentiableAt ℝ (fun t ↦ σ t (diffusionLength D lam • x'))
      (t' / taxisRate chiBar sigInf D lam))
    (hx : ContDiffAt ℝ 2 (σ (t' / taxisRate chiBar sigInf D lam)) (diffusionLength D lam • x'))
    (hRDE : deriv (fun t ↦ σ t (diffusionLength D lam • x'))
      (t' / taxisRate chiBar sigInf D lam) =
        D * Δ (σ (t' / taxisRate chiBar sigInf D lam)) (diffusionLength D lam • x') -
          lam * σ (t' / taxisRate chiBar sigInf D lam) (diffusionLength D lam • x'))
    (hchi : taxisRate chiBar sigInf D lam ≠ 0) :
    let L := diffusionLength D lam
    let lamChi := taxisRate chiBar sigInf D lam
    let σTilde := rescaledField L lamChi sigInf σ
    dimlessEpsilon lamChi lam * deriv (fun s ↦ σTilde s x') t' =
      Δ (σTilde t') x' - σTilde t' x' := by
  dsimp only
  have hσ_eq : rescaledField (diffusionLength D lam) (taxisRate chiBar sigInf D lam) sigInf σ t' =
      rescaledSpatial (diffusionLength D lam) sigInf
        (σ (t' / taxisRate chiBar sigInf D lam)) := by
    rfl
  rw [deriv_rescaledField_time _ _ _ ht, hσ_eq, laplacian_rescaledSpatial _ _ hx,
    rescaledSpatial_apply, dimlessEpsilon_apply, diffusionLength_sq hD.le hlam, hRDE]
  field_simp [hlam.ne', hsig, hchi]

/-- Non-dimensionalization of the quasi-steady nutrient balance `D Δσ = λ σ` into the modified
Helmholtz equation `Δ̃ σ̃ = σ̃`. -/
theorem nondim_nutrient_quasiSteady {d : ℕ} (D lam sigInf : ℝ)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {x' : EuclideanSpace ℝ (Fin d)}
    (hD : 0 < D) (hlam : 0 < lam) (hsig : sigInf ≠ 0)
    (hσ : ContDiffAt ℝ 2 σ (diffusionLength D lam • x'))
    (hNut : D * Δ σ (diffusionLength D lam • x') = lam * σ (diffusionLength D lam • x')) :
    Δ (rescaledSpatial (diffusionLength D lam) sigInf σ) x' =
      rescaledSpatial (diffusionLength D lam) sigInf σ x' := by
  rw [laplacian_rescaledSpatial _ _ hσ, rescaledSpatial_apply, diffusionLength_sq hD.le hlam]
  have hΔ : Δ σ (diffusionLength D lam • x') =
      (lam / D) * σ (diffusionLength D lam • x') := by
    field_simp [hD.ne']
    linarith
  rw [hΔ]
  field_simp [hD.ne', hlam.ne', hsig]

/-- Non-dimensionalization of the necrotic Dirichlet boundary condition `σ = σ^N`. -/
theorem nondim_nutrient_dirichlet_bc {d : ℕ} (L sigN sigInf : ℝ)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {x' : EuclideanSpace ℝ (Fin d)}
    (hsig : sigInf ≠ 0) (hBC : σ (L • x') = sigN) :
    rescaledSpatial L sigInf σ x' = dimlessSigmaUnder sigN sigInf := by
  rw [rescaledSpatial_apply, dimlessSigmaUnder_apply, div_eq_div_iff hsig hsig, hBC]

/-- Non-dimensionalization of the tumor-boundary Robin condition `∂σ/∂n + β(σ - σ^∞) = 0` into
`∂σ̃/∂n = β̃(1 - σ̃)`. -/
theorem nondim_nutrient_robin_bc {d : ℕ} (L beta sigInf : ℝ)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {x' n : EuclideanSpace ℝ (Fin d)}
    (hsig : sigInf ≠ 0) (hσ : DifferentiableAt ℝ σ (L • x'))
    (hRobin : fderiv ℝ σ (L • x') n + beta * (σ (L • x') - sigInf) = 0) :
    fderiv ℝ (rescaledSpatial L sigInf σ) x' n =
      dimlessBeta L beta * (1 - rescaledSpatial L sigInf σ x') := by
  rw [fderiv_rescaledSpatial L sigInf hσ, rescaledSpatial_apply, dimlessBeta_apply]
  have hfd : fderiv ℝ σ (L • x') n = beta * (sigInf - σ (L • x')) := by linarith
  rw [hfd]
  field_simp [hsig]

/-- Dimensionless pressure Poisson equation derived directly from dimensionless Chemo-Darcy's
law, mass conservation, and `Δ̃ σ̃ = σ̃`. -/
theorem nondim_pressure_pde {d : ℕ} (P A chi : ℝ)
    {p σ : EuclideanSpace ℝ (Fin d) → ℝ} {x' : EuclideanSpace ℝ (Fin d)}
    (hp : ContDiffAt ℝ 2 p x') (hσ : ContDiffAt ℝ 2 σ x')
    (hMass : divEuclidean (chemoDarcyVelocity 1 chi p σ) x' = P * (σ x' - A))
    (hNut : Δ σ x' = σ x') :
    -Δ p x' = P * (σ x' - A) - chi * σ x' := by
  rw [divEuclidean_chemoDarcyVelocity 1 chi hp hσ, hNut] at hMass
  linarith

/-- Non-dimensionalization of the corrected dimensional quasi-steady pressure equation into the
dimensionless pressure Poisson equation `-Δ̃ p̃ = 𝒫(σ̃ - 𝒜) - χ̃_σ σ̃`. -/
theorem nondim_pressure_pde_from_dim {d : ℕ} (μ χ_σ chiBar lamM sigInf lamA D lam : ℝ)
    {p σ : EuclideanSpace ℝ (Fin d) → ℝ} {x' : EuclideanSpace ℝ (Fin d)}
    (hD : 0 < D) (hlam : 0 < lam) (hμ : μ ≠ 0) (hchiBar : chiBar ≠ 0)
    (hsig : sigInf ≠ 0) (hlamM : lamM ≠ 0)
    (hp : ContDiffAt ℝ 2 p (diffusionLength D lam • x'))
    (hPress : -μ * Δ p (diffusionLength D lam • x') =
      (lamM / sigInf - χ_σ * (lam / D)) * σ (diffusionLength D lam • x') - lamA) :
    let L := diffusionLength D lam;
    let lamChi := taxisRate chiBar sigInf D lam;
    let pTilde := rescaledSpatial L (charPressure chiBar sigInf μ) p;
    let σTilde := rescaledSpatial L sigInf σ;
    -Δ pTilde x' =
      dimlessP lamM lamChi * (σTilde x' - dimlessA lamA lamM) -
        dimlessChi χ_σ chiBar * σTilde x' := by
  dsimp only
  have hLsq : (diffusionLength D lam) ^ 2 = D / lam := diffusionLength_sq hD.le hlam
  rw [laplacian_rescaledSpatial _ _ hp, rescaledSpatial_apply, charPressure_apply,
    dimlessP_apply, dimlessA_apply, dimlessChi_apply, taxisRate_apply, hLsq]
  have hΔp : Δ p (diffusionLength D lam • x') =
      -((lamM / sigInf - χ_σ * (lam / D)) * σ (diffusionLength D lam • x') - lamA) / μ := by
    rw [eq_div_iff hμ]
    linarith
  rw [hΔp]
  field_simp [hD.ne', hlam.ne', hμ, hchiBar, hsig, hlamM]
  ring

/-- Non-dimensionalization of the static necrotic boundary condition
`0 = -μ ∂p/∂n₀ + χ_σ ∂σ/∂n₀` into `∂p̃/∂n₀ = χ̃_σ ∂σ̃/∂n₀`. -/
theorem nondim_static_necrotic_bc {d : ℕ} (μ χ_σ chiBar sigInf L : ℝ)
    {p σ : EuclideanSpace ℝ (Fin d) → ℝ} {x' n₀ : EuclideanSpace ℝ (Fin d)}
    (hμ : μ ≠ 0) (hchiBar : chiBar ≠ 0) (hsig : sigInf ≠ 0)
    (hp : DifferentiableAt ℝ p (L • x')) (hσ : DifferentiableAt ℝ σ (L • x'))
    (hBC : 0 = -μ * fderiv ℝ p (L • x') n₀ + χ_σ * fderiv ℝ σ (L • x') n₀) :
    fderiv ℝ (rescaledSpatial L (charPressure chiBar sigInf μ) p) x' n₀ =
      dimlessChi χ_σ chiBar * fderiv ℝ (rescaledSpatial L sigInf σ) x' n₀ := by
  rw [fderiv_rescaledSpatial _ _ hp, fderiv_rescaledSpatial _ _ hσ,
    charPressure_apply, dimlessChi_apply]
  have hfd : fderiv ℝ p (L • x') n₀ = (χ_σ / μ) * fderiv ℝ σ (L • x') n₀ := by
    field_simp [hμ]
    linarith
  rw [hfd]
  field_simp [hμ, hchiBar, hsig]

/-- Non-dimensionalization of the Laplace-Young curvature condition `p = γ (κ̃ / L)` into
`p̃ = 𝒢̃⁻¹ κ̃`. -/
theorem nondim_laplace_young_bc {d : ℕ} (μ γ chiBar sigInf D lam κTilde : ℝ)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {x' : EuclideanSpace ℝ (Fin d)}
    (hD : 0 < D) (hlam : 0 < lam) (hμ : μ ≠ 0) (hchiBar : chiBar ≠ 0) (hsig : sigInf ≠ 0)
    (hBC : p (diffusionLength D lam • x') = γ * (κTilde / diffusionLength D lam)) :
    rescaledSpatial (diffusionLength D lam) (charPressure chiBar sigInf μ) p x' =
      dimlessGInv μ γ (taxisRate chiBar sigInf D lam) (diffusionLength D lam) * κTilde := by
  have hLpos : 0 < diffusionLength D lam := diffusionLength_pos hD hlam
  rw [rescaledSpatial_apply, charPressure_apply, dimlessGInv_apply, taxisRate_apply, hBC]
  field_simp [hLpos.ne', hμ, hchiBar, hsig]

/-- Dimensionless normal velocity `Ṽ = -∂p̃/∂n + χ̃_σ ∂σ̃/∂n` of the tumor boundary. -/
def normalVelocityDimless {d : ℕ} (chi : ℝ)
    (p σ : EuclideanSpace ℝ (Fin d) → ℝ) (x' n : EuclideanSpace ℝ (Fin d)) : ℝ :=
  normalVelocityDim 1 chi p σ x' n

/-- Definitional unfolding of `normalVelocityDimless`. -/
theorem normalVelocityDimless_def {d : ℕ} (chi : ℝ)
    (p σ : EuclideanSpace ℝ (Fin d) → ℝ) :
    normalVelocityDimless chi p σ = normalVelocityDim 1 chi p σ := by
  rfl

/-- Pointwise evaluation of `normalVelocityDimless`. -/
@[simp]
theorem normalVelocityDimless_apply {d : ℕ} (chi : ℝ)
    (p σ : EuclideanSpace ℝ (Fin d) → ℝ) (x' n : EuclideanSpace ℝ (Fin d)) :
    normalVelocityDimless chi p σ x' n = -fderiv ℝ p x' n + chi * fderiv ℝ σ x' n := by
  rw [normalVelocityDimless, normalVelocityDim_eq_fderiv]
  ring

/-- Non-dimensionalization of the dimensional normal velocity by the characteristic velocity
`λ_χ L`. -/
theorem nondim_normalVelocity_from_dim {d : ℕ} (μ χ_σ chiBar sigInf D lam : ℝ)
    {p σ : EuclideanSpace ℝ (Fin d) → ℝ} {x' n : EuclideanSpace ℝ (Fin d)}
    (hD : 0 < D) (hlam : 0 < lam) (hμ : μ ≠ 0) (hchiBar : chiBar ≠ 0) (hsig : sigInf ≠ 0)
    (hp : DifferentiableAt ℝ p (diffusionLength D lam • x'))
    (hσ : DifferentiableAt ℝ σ (diffusionLength D lam • x')) :
    normalVelocityDim μ χ_σ p σ (diffusionLength D lam • x') n /
        (taxisRate chiBar sigInf D lam * diffusionLength D lam) =
      normalVelocityDimless (dimlessChi χ_σ chiBar)
        (rescaledSpatial (diffusionLength D lam) (charPressure chiBar sigInf μ) p)
        (rescaledSpatial (diffusionLength D lam) sigInf σ) x' n := by
  have hLpos : 0 < diffusionLength D lam := diffusionLength_pos hD hlam
  have hps : charPressure chiBar sigInf μ ≠ 0 := div_ne_zero (mul_ne_zero hchiBar hsig) hμ
  rw [normalVelocityDim_eq_fderiv, normalVelocityDimless_apply,
    fderiv_rescaledSpatial _ _ hp, fderiv_rescaledSpatial _ _ hσ,
    dimlessChi_apply, taxisRate_apply]
  field_simp [hLpos.ne', hps, hchiBar, hsig]
  rw [charPressure_apply]
  field_simp [hμ]

/-- Substituting the Robin boundary condition `∂σ̃/∂n = β̃(1 - σ̃)` into the dimensionless normal
velocity yields `Ṽ = -∂p̃/∂n + χ̃_σ β̃(1 - σ̃)`. -/
theorem nondim_normalVelocity_eq_robin {d : ℕ} (chi beta : ℝ)
    {p σ : EuclideanSpace ℝ (Fin d) → ℝ} {x' n : EuclideanSpace ℝ (Fin d)}
    (hRobin : fderiv ℝ σ x' n = beta * (1 - σ x')) :
    normalVelocityDimless chi p σ x' n =
      -fderiv ℝ p x' n + chi * beta * (1 - σ x') := by
  rw [normalVelocityDimless_apply, hRobin]
  ring

/-! ### Modified Pressure Transformation -/

/-- The modified pressure `p̄ = p̃ + (𝒫 - χ̃_σ) σ̃ - 𝒫 𝒜 ‖x‖² / (2d)` reducing the dimensionless
pressure Poisson equation to Laplace's equation. -/
def modifiedPressure {d : ℕ} (P A chi : ℝ)
    (p σ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  p x + (P - chi) * σ x - P * A * (‖x‖ ^ 2 / (2 * (d : ℝ)))

/-- Definitional unfolding of `modifiedPressure`. -/
theorem modifiedPressure_def {d : ℕ} (P A chi : ℝ)
    (p σ : EuclideanSpace ℝ (Fin d) → ℝ) :
    modifiedPressure P A chi p σ =
      fun x ↦ p x + (P - chi) * σ x - P * A * (‖x‖ ^ 2 / (2 * (d : ℝ))) := by
  rfl

/-- Pointwise evaluation of `modifiedPressure`. -/
@[simp]
theorem modifiedPressure_apply {d : ℕ} (P A chi : ℝ)
    (p σ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    modifiedPressure P A chi p σ x =
      p x + (P - chi) * σ x - P * A * (‖x‖ ^ 2 / (2 * (d : ℝ))) := by
  rfl

/-- Equivalent inner-product form of `modifiedPressure`, matching `x · x / (2d)`. -/
theorem modifiedPressure_eq_inner {d : ℕ} (P A chi : ℝ)
    (p σ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    modifiedPressure P A chi p σ x =
      p x + (P - chi) * σ x - P * A * (inner ℝ x x / (2 * (d : ℝ))) := by
  rw [modifiedPressure_apply, real_inner_self_eq_norm_sq]

/-- Smoothness of the squared Euclidean norm on `EuclideanSpace ℝ (Fin d)`. -/
private theorem contDiff_norm_sq_euclidean {d : ℕ} :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) := by
  have h : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) = fun y ↦ inner ℝ y y := by
    ext y
    exact (real_inner_self_eq_norm_sq y).symm
  rw [h]
  exact contDiff_id.inner ℝ contDiff_id

/-- Laplacian of the modified pressure in arbitrary dimension `d ≠ 0`. -/
theorem laplacian_modifiedPressure {d : ℕ} (hd : d ≠ 0) (P A chi : ℝ)
    {p σ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hp : ContDiffAt ℝ 2 p x) (hσ : ContDiffAt ℝ 2 σ x) :
    Δ (modifiedPressure P A chi p σ) x = Δ p x + (P - chi) * Δ σ x - P * A := by
  have hnorm_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) x :=
    contDiff_norm_sq_euclidean.contDiffAt.of_le (by simp)
  have hfun : modifiedPressure P A chi p σ =
      (p + (P - chi) • σ) - (P * A / (2 * (d : ℝ))) • (fun y ↦ ‖y‖ ^ 2) := by
    ext y
    simp only [modifiedPressure_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hσs : ContDiffAt ℝ 2 ((P - chi) • σ) x := hσ.const_smul (P - chi)
  have h1 : ContDiffAt ℝ 2 (p + (P - chi) • σ) x := hp.add hσs
  have h2 : ContDiffAt ℝ 2
      ((P * A / (2 * (d : ℝ))) • (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)) x :=
    hnorm_cd.const_smul (P * A / (2 * (d : ℝ)))
  rw [hfun, h1.laplacian_sub h2, hp.laplacian_add hσs,
    InnerProductSpace.laplacian_smul (P - chi) hσ,
    InnerProductSpace.laplacian_smul (P * A / (2 * (d : ℝ))) hnorm_cd,
    TauCeti.laplacian_norm_sq x, finrank_euclideanSpace_fin]
  have hd_real : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  simp only [smul_eq_mul]
  field_simp [hd_real]

/-- Harmonicity of the modified pressure: if `Δσ = σ` and `-Δp = (𝒫 - χ_σ) σ - 𝒫 𝒜`, then
`Δ p̄ = 0` in arbitrary dimension `d ≠ 0`. -/
theorem laplacian_modifiedPressure_eq_zero {d : ℕ} (hd : d ≠ 0) (P A chi : ℝ)
    {p σ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hp : ContDiffAt ℝ 2 p x) (hσ : ContDiffAt ℝ 2 σ x)
    (hNut : Δ σ x = σ x) (hPress : -Δ p x = (P - chi) * σ x - P * A) :
    Δ (modifiedPressure P A chi p σ) x = 0 := by
  rw [laplacian_modifiedPressure hd P A chi hp hσ, hNut]
  linarith

/-- Directional derivative of the modified pressure. -/
theorem fderiv_modifiedPressure {d : ℕ} (P A chi : ℝ)
    {p σ : EuclideanSpace ℝ (Fin d) → ℝ} {x v : EuclideanSpace ℝ (Fin d)}
    (hp : DifferentiableAt ℝ p x) (hσ : DifferentiableAt ℝ σ x) :
    fderiv ℝ (modifiedPressure P A chi p σ) x v =
      fderiv ℝ p x v + (P - chi) * fderiv ℝ σ x v - P * A * (inner ℝ v x / (d : ℝ)) := by
  have hnorm_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x) x := by
    have h := (hasFDerivAt_id x).norm_sq
    refine h.congr_fderiv ?_
    ext w
    simp [InnerProductSpace.toDual_apply_apply]
  have hquad : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ P * A * (‖y‖ ^ 2 / (2 * (d : ℝ))))
      ((P * A / (2 * (d : ℝ))) •
        ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x)) x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ P * A * (‖y‖ ^ 2 / (2 * (d : ℝ)))) =
        fun y ↦ (P * A / (2 * (d : ℝ))) * ‖y‖ ^ 2 := by
      ext y
      ring
    rw [heq]
    exact hnorm_fd.const_mul (P * A / (2 * (d : ℝ)))
  have htot : HasFDerivAt (modifiedPressure P A chi p σ)
      ((fderiv ℝ p x + (P - chi) • fderiv ℝ σ x) -
        (P * A / (2 * (d : ℝ))) •
          ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x)) x := by
    rw [modifiedPressure_def]
    exact (hp.hasFDerivAt.add (hσ.hasFDerivAt.const_mul (P - chi))).sub hquad
  rw [htot.fderiv]
  simp only [sub_apply, add_apply, smul_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  rw [real_inner_comm x v]
  by_cases hd : (d : ℝ) = 0
  · simp [hd]
  · field_simp [hd]

/-- Transformed Neumann boundary condition for the modified pressure on the static necrotic
boundary `Γ_0`. -/
theorem modifiedPressure_neumann_bc {d : ℕ} (P A chi : ℝ)
    {p σ : EuclideanSpace ℝ (Fin d) → ℝ} {x n₀ : EuclideanSpace ℝ (Fin d)}
    (hp : DifferentiableAt ℝ p x) (hσ : DifferentiableAt ℝ σ x)
    (hBC : fderiv ℝ p x n₀ = chi * fderiv ℝ σ x n₀) :
    fderiv ℝ (modifiedPressure P A chi p σ) x n₀ =
      P * fderiv ℝ σ x n₀ - P * A * (inner ℝ n₀ x / (d : ℝ)) := by
  rw [fderiv_modifiedPressure P A chi hp hσ, hBC]
  ring

/-- Transformed Dirichlet boundary condition for the modified pressure on the tumor boundary
`Γ(t)`. -/
theorem modifiedPressure_dirichlet_bc {d : ℕ} (P A chi Ginv κ : ℝ)
    {p σ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hBC : p x = Ginv * κ) :
    modifiedPressure P A chi p σ x =
      Ginv * κ + (P - chi) * σ x - P * A * (‖x‖ ^ 2 / (2 * (d : ℝ))) := by
  rw [modifiedPressure_apply, hBC]

/-- Normal velocity on the tumor boundary rewritten in terms of the modified pressure. -/
theorem normalVelocity_eq_modifiedPressure {d : ℕ} (P A chi : ℝ)
    {p σ : EuclideanSpace ℝ (Fin d) → ℝ} {x n : EuclideanSpace ℝ (Fin d)}
    (hp : DifferentiableAt ℝ p x) (hσ : DifferentiableAt ℝ σ x) :
    -fderiv ℝ p x n + chi * fderiv ℝ σ x n =
      -fderiv ℝ (modifiedPressure P A chi p σ) x n + P * fderiv ℝ σ x n -
        P * A * (inner ℝ n x / (d : ℝ)) := by
  rw [fderiv_modifiedPressure P A chi hp hσ]
  ring

/-- Normal velocity on the tumor boundary in terms of the modified pressure after substituting
the Robin boundary condition `∂σ/∂n = β(1 - σ)`. -/
theorem normalVelocity_eq_modifiedPressure_robin {d : ℕ} (P A chi beta : ℝ)
    {p σ : EuclideanSpace ℝ (Fin d) → ℝ} {x n : EuclideanSpace ℝ (Fin d)}
    (hp : DifferentiableAt ℝ p x) (hσ : DifferentiableAt ℝ σ x)
    (hRobin : fderiv ℝ σ x n = beta * (1 - σ x)) :
    -fderiv ℝ p x n + chi * fderiv ℝ σ x n =
      -fderiv ℝ (modifiedPressure P A chi p σ) x n -
        P * (A * (inner ℝ n x / (d : ℝ)) - beta * (1 - σ x)) := by
  rw [normalVelocity_eq_modifiedPressure P A chi hp hσ, hRobin]
  ring

/-! ### Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

/-- Explicit smooth non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` satisfying the complete
non-dimensional nutrient, pressure, boundary, and modified-pressure equations simultaneously with
strictly positive parameters and non-constant harmonic modified pressure. -/
theorem modifiedPressure_system_nonvacuous :
    ∃ (P A chi beta Ginv κ : ℝ) (p σ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ n₀ x₁ n₁ : EuclideanSpace ℝ (Fin 2)),
      0 < P ∧ 0 < A ∧ 0 < chi ∧ 0 < beta ∧ 0 < Ginv ∧
      ‖n₀‖ = 1 ∧ ‖n₁‖ = 1 ∧
      ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ σ ∧ (∀ x, 0 < σ x) ∧
      (∀ x, Δ σ x = σ x) ∧
      (∀ x, -Δ p x = (P - chi) * σ x - P * A) ∧
      (∀ x, Δ (modifiedPressure P A chi p σ) x = 0) ∧
      modifiedPressure P A chi p σ x₀ ≠ modifiedPressure P A chi p σ x₁ ∧
      fderiv ℝ p x₀ n₀ = chi * fderiv ℝ σ x₀ n₀ ∧
      fderiv ℝ (modifiedPressure P A chi p σ) x₀ n₀ =
        P * fderiv ℝ σ x₀ n₀ - P * A * (inner ℝ n₀ x₀ / (2 : ℝ)) ∧
      fderiv ℝ σ x₁ n₁ = beta * (1 - σ x₁) ∧
      p x₁ = Ginv * κ ∧
      modifiedPressure P A chi p σ x₁ =
        Ginv * κ + (P - chi) * σ x₁ - P * A * (‖x₁‖ ^ 2 / (2 * (2 : ℝ))) := by
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let σ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (1 * x 0)
  let p : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ 2 * x 0 - Real.exp (1 * x 0) + (1 / 2 : ℝ) * ‖x‖ ^ 2
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (-Real.log 2)
  have hproj_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := proj0.contDiff
  have hσ_cd : ContDiff ℝ ∞ σ :=
    Real.contDiff_exp.comp (contDiff_const.mul hproj_cd)
  have hp_cd : ContDiff ℝ ∞ p :=
    ((contDiff_const.mul hproj_cd).sub hσ_cd).add (contDiff_const.mul contDiff_norm_sq_euclidean)
  have hΔσ : ∀ x, Δ σ x = σ x := fun x ↦ by
    have h := laplacian_exp_coord0 1 x
    simpa [σ] using h
  have hmod : modifiedPressure 2 1 1 p σ = fun x ↦ 2 * x 0 := by
    ext x
    simp only [modifiedPressure_apply, p, σ]
    ring
  have hΔmod : ∀ x, Δ (modifiedPressure 2 1 1 p σ) x = 0 := fun x ↦ by
    rw [hmod]
    have hlin : (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y 0) = ⇑((2 : ℝ) • proj0) := by
      ext y
      simp [proj0]
    rw [hlin, TauCeti.laplacian_eq_traceL]
    have hfd : fderiv ℝ ⇑((2 : ℝ) • proj0) = fun _ ↦ ((2 : ℝ) • proj0) := by
      ext y v
      rw [((2 : ℝ) • proj0).hasFDerivAt.fderiv]
    rw [hfd, fderiv_fun_const]
    simp
  have hPress : ∀ x, -Δ p x = (2 - 1 : ℝ) * σ x - 2 * 1 := fun x ↦ by
    have h := laplacian_modifiedPressure (by decide : (2 : ℕ) ≠ 0) 2 1 1 (x := x)
      (hp_cd.contDiffAt.of_le (by simp)) (hσ_cd.contDiffAt.of_le (by simp))
    rw [hΔmod x, hΔσ x] at h
    linarith
  have hfdσ : ∀ x, fderiv ℝ σ x e₀ = Real.exp (x 0) := fun x ↦ by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 * y 0)
        ((1 : ℝ) • proj0) x := proj0.hasFDerivAt.const_mul 1
    have h2 : HasFDerivAt σ (Real.exp (1 * x 0) • ((1 : ℝ) • proj0)) x := h1.exp
    rw [h2.fderiv]
    simp [proj0, e₀]
  have hfd_mod0 : fderiv ℝ (modifiedPressure 2 1 1 p σ) x₀ e₀ = 2 := by
    rw [hmod]
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y 0)
        ((2 : ℝ) • proj0) x₀ := proj0.hasFDerivAt.const_mul 2
    rw [h1.fderiv]
    simp [proj0, e₀]
  have hfdp0 : fderiv ℝ p x₀ e₀ = 1 * fderiv ℝ σ x₀ e₀ := by
    have h := fderiv_modifiedPressure 2 1 1
      (hp_cd.differentiable (by simp) x₀) (hσ_cd.differentiable (by simp) x₀) (v := e₀)
    rw [hfd_mod0, hfdσ x₀] at h
    simp only [x₀, inner_zero_right, zero_div, mul_zero, sub_zero, PiLp.zero_apply, Real.exp_zero]
      at h
    rw [hfdσ x₀]
    simp only [x₀, PiLp.zero_apply, Real.exp_zero]
    linarith
  have hx1_0 : x₁ 0 = -Real.log 2 := by
    simp [x₁]
  have hRobin : fderiv ℝ σ x₁ e₀ = 1 * (1 - σ x₁) := by
    rw [hfdσ x₁]
    simp only [σ, hx1_0, one_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hne : modifiedPressure 2 1 1 p σ x₀ ≠ modifiedPressure 2 1 1 p σ x₁ := by
    rw [hmod]
    simp only [x₀, PiLp.zero_apply, hx1_0, mul_zero]
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  refine ⟨2, 1, 1, 1, 1, p x₁, p, σ, x₀, e₀, x₁, e₀,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by simp [e₀], by simp [e₀], hp_cd, hσ_cd, fun x ↦ Real.exp_pos _,
    hΔσ, hPress, hΔmod, hne, hfdp0, ?_, hRobin, by ring, ?_⟩
  · exact modifiedPressure_neumann_bc 2 1 1
      (hp_cd.differentiable (by simp) x₀) (hσ_cd.differentiable (by simp) x₀) hfdp0
  · exact modifiedPressure_dirichlet_bc 2 1 1 1 (p x₁) (by ring)

end Papers.arxiv_2107_11701
