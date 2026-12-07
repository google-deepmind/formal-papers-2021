module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats K. Brun, Elyes Ahmed, Jan Martin
   Nordbotten, Nils Christian Stenseth, "Modeling the process of speciation using a multi-scale
   framework including error estimates", arXiv:2102.04746 (v2),
   https://arxiv.org/abs/2102.04746. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Trait-Specific Population Level Model (PLM)

This module formalizes Section 2.1 (the continuous trait-specific Population Level Model) of
Mats K. Brun, Elyes Ahmed, Jan Martin Nordbotten, and Nils Christian Stenseth, *Modeling the
process of speciation using a multi-scale framework including error estimates*
(`arXiv:2102.04746v2`), under standard Lean axioms. The Species Level Model of Section 2.2 is
formalized in `Papers/arxiv-2102.04746/SpeciesModels.lean`, the statistical moment connection of
Section 2.3 is formalized in `Papers/arxiv-2102.04746/Moments.lean`, and the multi-scale
speciation framework of Sections 5.1–5.3 is formalized in
`Papers/arxiv-2102.04746/Speciation.lean` and
`Papers/arxiv-2102.04746/MultiScaleCoupling.lean`.

## Main declarations

* `Papers.«arxiv-2102.04746».totalPopulation`,
  `Papers.«arxiv-2102.04746».plmInteractionTerm`,
  `Papers.«arxiv-2102.04746».plmInteractionOp`, `Papers.«arxiv-2102.04746».spatialGrad`,
  `Papers.«arxiv-2102.04746».spatialDiv`, `Papers.«arxiv-2102.04746».spatialHessian`,
  `Papers.«arxiv-2102.04746».matVec`, `Papers.«arxiv-2102.04746».plmDiffusionTerm`,
  `Papers.«arxiv-2102.04746».plmPDELHS`, `Papers.«arxiv-2102.04746».IsClassicalPLMSolution`,
  and `Papers.«arxiv-2102.04746».exists_nonTrivial_isClassicalPLMSolution`: differential and
  non-local interaction operators, classical initial/boundary value problem for the PLM, and a
  strictly positive smooth witness on the 3D unit cube `FiniteElement.openBox 0 1`.

## Source correspondence

* Section 2.1 (`\label{sec:models}`, `\label{PDE}`, `\label{def_interaction}`,
  `\label{model1}`–`\label{modelIC}`): trait-specific Population Level Model.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_04746

open Function MeasureTheory Set
open scoped Matrix RealInnerProductSpace

/-! ### Section 2.1: Trait-Specific Population Level Model (PLM) -/

/-- Total population abundance $\int_\Omega n(x,t)\,\mathrm{d}x$ over the trait domain $\Omega$ at
time $t$. -/
noncomputable def totalPopulation {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, n x t

/-- Definitional formula for `totalPopulation`. -/
theorem totalPopulation_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t : ℝ) :
    totalPopulation Ω n t = ∫ x in Ω, n x t := by rfl

/-- When the population density $n(\cdot, t)$ is non-negative on $\Omega$, the total population in
$\Omega$ is non-negative. -/
theorem totalPopulation_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t : ℝ)
    (hΩ : MeasurableSet Ω) (hn : ∀ x ∈ Ω, 0 ≤ n x t) :
    0 ≤ totalPopulation Ω n t :=
  setIntegral_nonneg hΩ hn

/-- Non-local interaction term $\Phi(n)(x,t)\,n(x,t) := b(x,t)\,n(x,t)^2 -
n(x,t)\int_\Omega \alpha(x,y,t)\,n(y,t)\,\mathrm{d}y$ in the Population Level Model. -/
noncomputable def plmInteractionTerm {d : ℕ} (b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (n : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  b x t * (n x t) ^ 2 - n x t * ∫ y in Ω, α x y t * n y t

/-- Definitional formula for `plmInteractionTerm`. -/
theorem plmInteractionTerm_def {d : ℕ} (b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (n : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    plmInteractionTerm b α Ω n x t =
      b x t * (n x t) ^ 2 - n x t * ∫ y in Ω, α x y t * n y t := by rfl

/-- Two-argument interaction operator $(\Phi(u)\,v)(x) := (b(x,t)\,u(x) -
\int_\Omega \alpha(x,y,t)\,u(y)\,\mathrm{d}y)\,v(x)$, linear in its second argument $v$. -/
noncomputable def plmInteractionOp {d : ℕ} (b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u v : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (b x t * u x - ∫ y in Ω, α x y t * u y) * v x

/-- Definitional formula for `plmInteractionOp`. -/
theorem plmInteractionOp_def {d : ℕ} (b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u v : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    plmInteractionOp b α Ω u v t x =
      (b x t * u x - ∫ y in Ω, α x y t * u y) * v x := by rfl

/-- Evaluating `plmInteractionOp` on the same time-slice $u = v = n(\cdot, t)$ recovers the
nonlinear interaction term `plmInteractionTerm`. -/
@[simp]
theorem plmInteractionOp_self_eq_plmInteractionTerm {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (n : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    plmInteractionOp b α Ω (fun y ↦ n y t) (fun y ↦ n y t) t x =
      plmInteractionTerm b α Ω n x t := by
  rw [plmInteractionOp_def, plmInteractionTerm_def]; ring

@[simp, grind =]
theorem plmInteractionTerm_zero {d : ℕ} (b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    plmInteractionTerm b α Ω (fun _ _ ↦ 0) x t = 0 := by
  simp [plmInteractionTerm_def]

/-- Linearity of `plmInteractionOp` in its second argument under addition. -/
theorem plmInteractionOp_add_right {d : ℕ} (b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u v₁ v₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    plmInteractionOp b α Ω u (fun y ↦ v₁ y + v₂ y) t x =
      plmInteractionOp b α Ω u v₁ t x + plmInteractionOp b α Ω u v₂ t x := by
  simp only [plmInteractionOp_def]; ring

/-- Linearity of `plmInteractionOp` in its second argument under scalar multiplication. -/
theorem plmInteractionOp_smul_right {d : ℕ} (b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u v : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    plmInteractionOp b α Ω u (fun y ↦ c * v y) t x =
      c * plmInteractionOp b α Ω u v t x := by
  simp only [plmInteractionOp_def]; ring

/-- Spatial gradient $\nabla u(x) \in \mathbb{R}^d$ of a scalar function on trait space
$\mathbb{R}^d$, computed via directional Fréchet derivatives along the canonical orthonormal basis
vectors. -/
noncomputable def spatialGrad {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ fderiv ℝ u x (EuclideanSpace.single j 1)

/-- Definitional formula for `spatialGrad`. -/
theorem spatialGrad_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad u x = WithLp.toLp 2 fun j ↦ fderiv ℝ u x (EuclideanSpace.single j 1) := by rfl

/-- Coordinate evaluation of `spatialGrad`. -/
@[simp, grind =]
theorem spatialGrad_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    spatialGrad u x j = fderiv ℝ u x (EuclideanSpace.single j 1) := by rfl

/-- Spatial divergence $\nabla \cdot F(x) = \sum_{j=1}^d \partial_{x_j} F_j(x)$ of a vector field
on trait space $\mathbb{R}^d$. -/
noncomputable def spatialDiv {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, fderiv ℝ (fun y ↦ (F y).ofLp j) x (EuclideanSpace.single j 1)

/-- Definitional formula for `spatialDiv`. -/
theorem spatialDiv_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv F x =
      ∑ j : Fin d, fderiv ℝ (fun y ↦ (F y).ofLp j) x (EuclideanSpace.single j 1) := by rfl

/-- Spatial Hessian matrix $(\nabla\nabla u)(x) \in \mathbb{R}^{d\times d}$ of a scalar function on
trait space $\mathbb{R}^d$. -/
noncomputable def spatialHessian {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦
    fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single b 1)) x (EuclideanSpace.single a 1)

/-- Definitional formula for `spatialHessian`. -/
theorem spatialHessian_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialHessian u x = Matrix.of fun a b ↦
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single b 1)) x
        (EuclideanSpace.single a 1) := by rfl

/-- Entrywise evaluation of `spatialHessian`. -/
@[simp, grind =]
theorem spatialHessian_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    spatialHessian u x a b =
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single b 1)) x
        (EuclideanSpace.single a 1) := by rfl

/-- Action of a $d \times d$ real matrix on a vector in `EuclideanSpace ℝ (Fin d)`. -/
def matVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (A.mulVec ξ.ofLp)

/-- Definitional unfolding of `matVec`. -/
theorem matVec_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    matVec A ξ = WithLp.toLp 2 (A.mulVec ξ.ofLp) := by rfl

/-- Coordinate evaluation of `matVec`. -/
@[simp, grind =]
theorem matVec_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    matVec A ξ j = A.mulVec ξ.ofLp j := by rfl

@[simp, grind =]
theorem matVec_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : matVec A 0 = 0 := by
  ext j; simp

@[simp, grind =]
theorem zero_matVec {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    matVec (0 : Matrix (Fin d) (Fin d) ℝ) ξ = 0 := by
  ext j; simp

@[simp, grind =]
theorem one_matVec {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    matVec (1 : Matrix (Fin d) (Fin d) ℝ) ξ = ξ := by
  ext j; simp

@[simp, grind =]
theorem matVec_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    matVec A (c • ξ) = c • matVec A ξ := by
  ext j; simp [Matrix.mulVec_smul]

@[simp, grind =]
theorem matVec_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    matVec A (-ξ) = -matVec A ξ := by
  rw [← neg_one_smul ℝ ξ, matVec_smul, neg_one_smul]

@[simp, grind =]
theorem matVec_add {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (ξ η : EuclideanSpace ℝ (Fin d)) :
    matVec A (ξ + η) = matVec A ξ + matVec A η := by
  ext j; simp [Matrix.mulVec_add]

@[simp, grind =]
theorem matVec_sub {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (ξ η : EuclideanSpace ℝ (Fin d)) :
    matVec A (ξ - η) = matVec A ξ - matVec A η := by
  ext j; simp [Matrix.mulVec_sub]

/-- Left subtraction linearity of `matVec` in the matrix argument. -/
@[simp, grind =]
theorem matVec_sub_left {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    matVec (A - B) ξ = matVec A ξ - matVec B ξ := by
  ext j; simp [Matrix.sub_mulVec]

/-- The Euclidean inner product $\langle A \xi, \eta \rangle$ equals $\eta \cdot (A \xi)$. -/
@[simp, grind =]
theorem inner_matVec_eq_dotProduct {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (ξ η : EuclideanSpace ℝ (Fin d)) :
    ⟪matVec A ξ, η⟫ = η.ofLp ⬝ᵥ (A.mulVec ξ.ofLp) := by
  rw [matVec_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

@[simp, grind =]
theorem spatialGrad_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x = 0 := by
  ext j; simp

@[simp, grind =]
theorem spatialDiv_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d))) x = 0 := by
  simp [spatialDiv_def]

/-- Intergenerational trait diffusion term $\nabla \cdot (g(\cdot, t)\,\nabla n(\cdot, t))(x)$
at $(x, t)$. -/
noncomputable def plmDiffusionTerm {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (n : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  spatialDiv (fun y ↦ matVec (g y t) (spatialGrad (fun z ↦ n z t) y)) x

/-- Definitional formula for `plmDiffusionTerm`. -/
theorem plmDiffusionTerm_def {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (n : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    plmDiffusionTerm g n x t =
      spatialDiv (fun y ↦ matVec (g y t) (spatialGrad (fun z ↦ n z t) y)) x := by rfl

@[simp, grind =]
theorem plmDiffusionTerm_zero {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    plmDiffusionTerm g (fun _ _ ↦ 0) x t = 0 := by
  simp [plmDiffusionTerm_def]

/-- Pointwise left-hand side $\partial_t n - r n + \Phi(n)n - \nabla \cdot (g \nabla n)$ of the
Population Level Model PDE at $(x, t)$. -/
noncomputable def plmPDELHS {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (r b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (n : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  deriv (fun s ↦ n x s) t - r x t * n x t +
    plmInteractionTerm b α Ω n x t - plmDiffusionTerm g n x t

/-- Definitional formula for `plmPDELHS`. -/
theorem plmPDELHS_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (r b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (n : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    plmPDELHS Ω r b α g n x t =
      deriv (fun s ↦ n x s) t - r x t * n x t +
        plmInteractionTerm b α Ω n x t - plmDiffusionTerm g n x t := by rfl

@[simp, grind =]
theorem plmPDELHS_zero {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (r b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    plmPDELHS Ω r b α g (fun _ _ ↦ 0) x t = 0 := by
  simp [plmPDELHS_def]

/-- Classical initial/boundary value problem predicate for the trait-specific Population Level
Model (PLM) on $\Omega_T = \Omega \times (0, T)$:
* $d \ge 1$, $T > 0$, and $\Omega \subset \mathbb{R}^d$ is open and bounded,
* $n \in C(\overline{\Omega} \times [0, T])$ with $\partial_t n$ existing on $\Omega_T$,
  $n(\cdot, t) \in C^2(\Omega)$, $g(\cdot, t)\nabla n(\cdot, t) \in C^1(\Omega)$, and
  integrability of $n(\cdot, t)$ and $\alpha(x, \cdot, t) n(\cdot, t)$ on $\Omega$,
* $n \ge 0$ in $\Omega \times (0, T)$,
* $\partial_t n - r n + \Phi(n)n - \nabla \cdot (g \nabla n) = f$ in $\Omega \times (0, T)$,
* $n = 0$ on $\partial\Omega \times (0, T)$,
* $n(\cdot, 0) = n_0$ in $\Omega$. -/
structure IsClassicalPLMSolution {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (r b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (n₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop where
  /-- Trait space dimension is positive ($d \ge 1$). -/
  d_pos : 0 < d
  /-- Final time horizon is strictly positive ($T > 0$). -/
  T_pos : 0 < T
  /-- Trait domain $\Omega \subseteq \mathbb{R}^d$ is open. -/
  isOpen_domain : IsOpen Ω
  /-- Trait domain $\Omega \subseteq \mathbb{R}^d$ is bounded. -/
  isBounded_domain : Bornology.IsBounded Ω
  /-- Space-time continuity of $n$ on $\overline{\Omega} \times [0, T]$. -/
  continuousOn_spacetime :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ n p.1 p.2) (closure Ω ×ˢ Set.Icc 0 T)
  /-- Time differentiability of $n(x, \cdot)$ on $\Omega \times (0, T)$. -/
  differentiableAt_time : ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s ↦ n x s) t
  /-- Spatial $C^2$ regularity of $n(\cdot, t)$ on $\Omega$ for each $t \in (0, T)$. -/
  contDiffOn_space : ∀ t ∈ Set.Ioo 0 T, ContDiffOn ℝ 2 (fun x ↦ n x t) Ω
  /-- Flux $C^1$ regularity of $g(\cdot, t)\nabla n(\cdot, t)$ on $\Omega$ for $t \in (0, T)$. -/
  contDiffOn_flux : ∀ t ∈ Set.Ioo 0 T,
    ContDiffOn ℝ 1 (fun y ↦ matVec (g y t) (spatialGrad (fun z ↦ n z t) y)) Ω
  /-- Spatial integrability of $n(\cdot, t)$ on $\Omega$ for each $t \in (0, T)$. -/
  integrableOn_sol : ∀ t ∈ Set.Ioo 0 T, IntegrableOn (fun x ↦ n x t) Ω volume
  /-- Spatial integrability of $\alpha(x, \cdot, t) n(\cdot, t)$ on $\Omega$. -/
  integrableOn_alpha_mul : ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T,
    IntegrableOn (fun y ↦ α x y t * n y t) Ω volume
  /-- Non-negativity of the population density on $\Omega \times (0, T)$. -/
  nonneg : ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T, 0 ≤ n x t
  /-- Nonlinear non-local reaction-diffusion PDE on $\Omega \times (0, T)$. -/
  pde_eq : ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T, plmPDELHS Ω r b α g n x t = f x t
  /-- Homogeneous Dirichlet boundary condition on $\partial\Omega \times (0, T)$. -/
  boundary_eq : ∀ x ∈ frontier Ω, ∀ t ∈ Set.Ioo 0 T, n x t = 0
  /-- Initial condition at $t = 0$ on $\Omega$. -/
  initial_eq : ∀ x ∈ Ω, n x 0 = n₀ x

/-- The zero population density $n \equiv 0$ is a classical solution of the homogeneous PLM on any
non-degenerate open bounded domain $\Omega$ and time horizon $T > 0$. -/
theorem isClassicalPLMSolution_zero {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (hd : 0 < d) (hT : 0 < T) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (r b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ) :
    IsClassicalPLMSolution Ω T r b α g (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) where
  d_pos := hd
  T_pos := hT
  isOpen_domain := hΩ_open
  isBounded_domain := hΩ_bdd
  continuousOn_spacetime := continuousOn_const
  differentiableAt_time _ _ _ _ := differentiableAt_const 0
  contDiffOn_space _ _ := contDiffOn_const
  contDiffOn_flux t _ := by
    have h0 : (fun y ↦ matVec (g y t) (spatialGrad (fun _ ↦ (0 : ℝ)) y)) = fun _ ↦ 0 := by
      ext y j; simp
    rw [h0]
    exact contDiffOn_const
  integrableOn_sol _ _ := integrableOn_zero
  integrableOn_alpha_mul _ _ _ _ := by
    simp only [mul_zero]
    exact integrableOn_zero
  nonneg _ _ _ _ := le_rfl
  pde_eq x _ t _ := plmPDELHS_zero Ω r b α g x t
  boundary_eq _ _ _ _ := rfl
  initial_eq _ _ := rfl

/-- For any classical PLM solution, the total population at every time $t \in (0, T)$ is
non-negative. -/
theorem IsClassicalPLMSolution.totalPopulation_nonneg {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ} {r b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {n₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {n : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsClassicalPLMSolution Ω T r b α g f n₀ n)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    0 ≤ totalPopulation Ω n t :=
  Papers.arxiv_2102_04746.totalPopulation_nonneg Ω n t hsol.isOpen_domain.measurableSet
    fun x hx ↦ hsol.nonneg x hx t ht

/-- For any classical PLM solution, the total population at $t = 0$ equals
$\int_\Omega n_0(x)\,\mathrm{d}x$. -/
theorem IsClassicalPLMSolution.totalPopulation_zero_eq {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ} {r b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {n₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {n : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsClassicalPLMSolution Ω T r b α g f n₀ n) :
    totalPopulation Ω n 0 = ∫ x in Ω, n₀ x :=
  setIntegral_congr_fun hsol.isOpen_domain.measurableSet fun x hx ↦ hsol.initial_eq x hx

private noncomputable def unitCubeProfile3D (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∏ j : Fin 3, x.ofLp j * (1 - x.ofLp j)

private theorem contDiff_unitCubeProfile3D : ContDiff ℝ 2 unitCubeProfile3D := by
  unfold unitCubeProfile3D
  refine contDiff_prod fun j _ ↦ ?_
  have hj : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  exact hj.mul (contDiff_const.sub hj)

private theorem contDiff_of_coord_eucl {d : ℕ} {m : WithTop ℕ∞}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ j : Fin d, ContDiff ℝ m (fun x ↦ (F x).ofLp j)) : ContDiff ℝ m F := by
  have hEq : F = fun x ↦ ∑ j : Fin d, ((F x).ofLp j) • EuclideanSpace.single j (1 : ℝ) := by
    ext x k; simp [Pi.single_apply]
  rw [hEq]
  exact ContDiff.sum fun j _ ↦ (hF j).smul contDiff_const

private theorem fderiv_single_eq_of_lineDeriv {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {k : Fin d}
    (hu : DifferentiableAt ℝ u x) {ψ : ℝ → ℝ} {v : ℝ}
    (hψ : ∀ s : ℝ, u (x + s • EuclideanSpace.single k (1 : ℝ)) = ψ s)
    (hderiv : HasDerivAt ψ v 0) :
    fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ)) = v := by
  have hφ : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single k (1 : ℝ)) 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add x
  have hf : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by
    simpa using hu.hasFDerivAt
  have hcomp := hf.comp_hasDerivAt 0 hφ
  have hfun : (fun s : ℝ ↦ u (x + s • EuclideanSpace.single k (1 : ℝ))) = ψ := funext hψ
  rw [Function.comp_def, hfun] at hcomp
  exact hcomp.unique hderiv

private theorem spatialGrad_unitCubeProfile3D (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    spatialGrad unitCubeProfile3D x k =
      (1 - 2 * x.ofLp k) * ∏ j ∈ Finset.univ.erase k, (x.ofLp j * (1 - x.ofLp j)) := by
  let P : ℝ := ∏ j ∈ Finset.univ.erase k, (x.ofLp j * (1 - x.ofLp j))
  rw [spatialGrad_apply]
  refine fderiv_single_eq_of_lineDeriv (contDiff_unitCubeProfile3D.differentiable (by decide) x)
    (ψ := fun s ↦ (x.ofLp k + s) * (1 - (x.ofLp k + s)) * P) ?_ ?_
  · intro s
    rw [unitCubeProfile3D, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hk : (x + s • EuclideanSpace.single k (1 : ℝ)).ofLp k = x.ofLp k + s := by
      simp [PiLp.add_apply, PiLp.smul_apply]
    have hrest :
        ∏ j ∈ Finset.univ.erase k, ((x + s • EuclideanSpace.single k (1 : ℝ)).ofLp j *
          (1 - (x + s • EuclideanSpace.single k (1 : ℝ)).ofLp j)) = P :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [PiLp.add_apply, PiLp.smul_apply, (Finset.mem_erase.mp hj).1]
    rw [hk, hrest]
  · have ha : HasDerivAt (fun s : ℝ ↦ x.ofLp k + s) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (x.ofLp k)
    have hb : HasDerivAt (fun s : ℝ ↦ 1 - (x.ofLp k + s)) (-1) 0 := ha.const_sub 1
    convert (ha.mul hb).mul_const P using 1
    ring

private theorem contDiff_spatialGrad_unitCubeProfile3D_coord (k : Fin 3) :
    ContDiff ℝ 1 (fun y ↦ (spatialGrad unitCubeProfile3D y).ofLp k) := by
  have heq : (fun y ↦ (spatialGrad unitCubeProfile3D y).ofLp k) =
      fun y ↦ (1 - 2 * y.ofLp k) *
        ∏ j ∈ Finset.univ.erase k, (y.ofLp j * (1 - y.ofLp j)) := by
    ext y; exact spatialGrad_unitCubeProfile3D y k
  rw [heq]
  have hproj : ∀ j : Fin 3, ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 3) ↦ y.ofLp j) :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  exact (contDiff_const.sub (contDiff_const.mul (hproj k))).mul
    (contDiff_prod fun j _ ↦ (hproj j).mul (contDiff_const.sub (hproj j)))

private theorem spatialDiv_spatialGrad_unitCubeProfile3D (x : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv (spatialGrad unitCubeProfile3D) x =
      -2 * ∑ k : Fin 3, ∏ j ∈ Finset.univ.erase k, (x.ofLp j * (1 - x.ofLp j)) := by
  rw [spatialDiv_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let P : ℝ := ∏ j ∈ Finset.univ.erase k, (x.ofLp j * (1 - x.ofLp j))
  refine fderiv_single_eq_of_lineDeriv
    ((contDiff_spatialGrad_unitCubeProfile3D_coord k).differentiable one_ne_zero x)
    (ψ := fun s ↦ (1 - 2 * (x.ofLp k + s)) * P) ?_ ?_
  · intro s
    change (spatialGrad unitCubeProfile3D (x + s • EuclideanSpace.single k (1 : ℝ))) k = _
    rw [spatialGrad_unitCubeProfile3D]
    have hk : (x + s • EuclideanSpace.single k (1 : ℝ)).ofLp k = x.ofLp k + s := by
      simp [PiLp.add_apply, PiLp.smul_apply]
    have hrest :
        ∏ j ∈ Finset.univ.erase k, ((x + s • EuclideanSpace.single k (1 : ℝ)).ofLp j *
          (1 - (x + s • EuclideanSpace.single k (1 : ℝ)).ofLp j)) = P :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [PiLp.add_apply, PiLp.smul_apply, (Finset.mem_erase.mp hj).1]
    rw [hk, hrest]
  · have ha : HasDerivAt (fun s : ℝ ↦ 1 - 2 * (x.ofLp k + s)) (-2) 0 := by
      have hlin := ((hasDerivAt_id (0 : ℝ)).const_add (x.ofLp k)).const_mul 2
      convert hlin.const_sub 1 using 1
      · rfl
      · norm_num
    convert ha.mul_const P using 1

/-- Non-trivial strictly positive smooth classical PLM solution witness on the 3D unit cube
$\Omega = (0, 1)^3$ (`FiniteElement.openBox 0 1`) with $T = 1$, $g = I_3$, and
$n(x, t) = (1 + t)\prod_{j=0}^2 x_j(1 - x_j)$. -/
theorem exists_nonTrivial_isClassicalPLMSolution :
    ∃ (r b : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
      (α : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
      (g : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
      (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
      (n₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (n : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ),
      IsClassicalPLMSolution
        (FiniteElement.openBox (0 : Fin 3 → ℝ) (1 : Fin 3 → ℝ) :
          Set (EuclideanSpace ℝ (Fin 3)))
        1 r b α g f n₀ n ∧
      (∀ x ∈ (FiniteElement.openBox (0 : Fin 3 → ℝ) (1 : Fin 3 → ℝ) :
        Set (EuclideanSpace ℝ (Fin 3))), ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < n x t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        0 < totalPopulation
          (FiniteElement.openBox (0 : Fin 3 → ℝ) (1 : Fin 3 → ℝ) :
            Set (EuclideanSpace ℝ (Fin 3))) n t) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) :=
    (FiniteElement.openBox (0 : Fin 3 → ℝ) (1 : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 3)))
  let r : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ↦ 0
  let b : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ↦ 0
  let α : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ _ ↦ 0
  let g : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun _ _ ↦ 1
  let n : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦ unitCubeProfile3D x * (1 + t)
  let f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    unitCubeProfile3D x +
      2 * (1 + t) * ∑ k : Fin 3, ∏ j ∈ Finset.univ.erase k, (x.ofLp j * (1 - x.ofLp j))
  have hn_pos : ∀ x ∈ Ω, ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < n x t := fun x hx t ht ↦
    mul_pos (Finset.prod_pos fun j _ ↦
      mul_pos (FiniteElement.mem_openBox_iff.mp hx j).1
        (sub_pos.mpr (FiniteElement.mem_openBox_iff.mp hx j).2)) (by linarith [ht.1])
  have hcl_compact : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (FiniteElement.isBounded_openBox (0 : Fin 3 → ℝ) 1).closure
  have hn_space_cd : ∀ t : ℝ, ContDiff ℝ 2 (fun x ↦ n x t) := fun t ↦
    contDiff_unitCubeProfile3D.mul contDiff_const
  have hgrad_smul : ∀ (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)),
      spatialGrad (fun z ↦ n z t) y = (1 + t) • spatialGrad unitCubeProfile3D y := fun t y ↦ by
    ext k
    have h_eq : (fun z ↦ unitCubeProfile3D z * (1 + t)) = (1 + t) • unitCubeProfile3D := by
      ext z; simp [smul_eq_mul, mul_comm]
    change fderiv ℝ (fun z ↦ unitCubeProfile3D z * (1 + t)) y (EuclideanSpace.single k 1) = _
    rw [h_eq, fderiv_const_smul (contDiff_unitCubeProfile3D.differentiable (by decide) y)]
    simp [smul_eq_mul]
  refine ⟨r, b, α, g, f, unitCubeProfile3D, n, ?_, hn_pos, ?_⟩
  · refine
      { d_pos := by norm_num
        T_pos := by norm_num
        isOpen_domain := (FiniteElement.openBox (0 : Fin 3 → ℝ) 1).isOpen
        isBounded_domain := FiniteElement.isBounded_openBox (0 : Fin 3 → ℝ) 1
        continuousOn_spacetime :=
          ((contDiff_unitCubeProfile3D.comp contDiff_fst).mul
            (contDiff_const.add contDiff_snd)).continuous.continuousOn
        differentiableAt_time := fun x _ t _ ↦
          ((hasDerivAt_id t).const_add 1).const_mul (unitCubeProfile3D x) |>.differentiableAt
        contDiffOn_space := fun t _ ↦ (hn_space_cd t).contDiffOn
        contDiffOn_flux := fun t _ ↦ by
          have heq : (fun y ↦ matVec (g y t) (spatialGrad (fun z ↦ n z t) y)) =
              fun y ↦ (1 + t) • spatialGrad unitCubeProfile3D y := by
            ext y k; simp [g, hgrad_smul t y]
          rw [heq]
          exact (ContDiff.const_smul (1 + t)
            (contDiff_of_coord_eucl contDiff_spatialGrad_unitCubeProfile3D_coord)).contDiffOn
        integrableOn_sol := fun t _ ↦
          (hn_space_cd t).continuous.continuousOn.integrableOn_compact hcl_compact
            |>.mono_set subset_closure
        integrableOn_alpha_mul := fun _ _ _ _ ↦ by
          simp only [α, zero_mul]; exact integrableOn_zero
        nonneg := fun x hx t ht ↦ (hn_pos x hx t ht).le
        pde_eq := fun x _ t _ ↦ by
          rw [plmPDELHS_def, plmInteractionTerm_def]
          have hdt : deriv (fun s ↦ n x s) t = unitCubeProfile3D x := by
            simp [n]
          have hdiff : plmDiffusionTerm g n x t =
              (1 + t) * spatialDiv (spatialGrad unitCubeProfile3D) x := by
            rw [plmDiffusionTerm_def, spatialDiv_def, spatialDiv_def, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hfk : (fun y ↦ (matVec (g y t) (spatialGrad (fun z ↦ n z t) y)).ofLp k) =
                (1 + t) • (fun y ↦ (spatialGrad unitCubeProfile3D y).ofLp k) := by
              ext y; simp [g, hgrad_smul t y]
            rw [hfk, fderiv_const_smul
              ((contDiff_spatialGrad_unitCubeProfile3D_coord k).differentiable one_ne_zero x)]
            simp [smul_eq_mul]
          rw [hdt, hdiff, spatialDiv_spatialGrad_unitCubeProfile3D]
          simp only [r, b, α, zero_mul, mul_zero, sub_zero, add_zero, integral_zero]
          dsimp only [f]
          ring
        boundary_eq := fun x hx t _ ↦ by
          let K : Set (EuclideanSpace ℝ (Fin 3)) :=
            {y | ∀ j : Fin 3, 0 ≤ y.ofLp j ∧ y.ofLp j ≤ 1}
          have hK_closed : IsClosed K := by
            have hK_eq : K = ⋂ j : Fin 3,
                (fun y : EuclideanSpace ℝ (Fin 3) ↦ y.ofLp j) ⁻¹' Set.Icc 0 1 := by
              ext y; simp [K, Set.mem_Icc]
            rw [hK_eq]
            exact isClosed_iInter fun j ↦
              isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
          have hxK : x ∈ K := hK_closed.closure_subset_iff.mpr
            (fun y hy j ↦
              ⟨(FiniteElement.mem_openBox_iff.mp hy j).1.le,
               (FiniteElement.mem_openBox_iff.mp hy j).2.le⟩)
            (frontier_subset_closure hx)
          have hx_not : x ∉ Ω :=
            (disjoint_frontier_iff_isOpen.mpr
              (FiniteElement.openBox (0 : Fin 3 → ℝ) 1).isOpen).notMem_of_mem_left hx
          have hex : ∃ j₀ : Fin 3, x.ofLp j₀ = 0 ∨ x.ofLp j₀ = 1 := by
            by_contra hnone
            push Not at hnone
            exact hx_not (FiniteElement.mem_openBox_iff.mpr fun j ↦
              ⟨lt_of_le_of_ne (hxK j).1 (Ne.symm (hnone j).1),
               lt_of_le_of_ne (hxK j).2 (hnone j).2⟩)
          obtain ⟨j₀, hj₀⟩ := hex
          have hp0 : unitCubeProfile3D x = 0 := by
            rw [unitCubeProfile3D]
            refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
            rcases hj₀ with h0 | h1
            · simp [h0]
            · simp [h1]
          simp [n, hp0]
        initial_eq := fun x _ ↦ by simp [n] }
  · intro t ht
    rw [totalPopulation_def]
    let B : Set (EuclideanSpace ℝ (Fin 3)) :=
      (FiniteElement.openBox (fun _ : Fin 3 ↦ (1 / 4 : ℝ)) (fun _ : Fin 3 ↦ (3 / 4 : ℝ)) :
        Set (EuclideanSpace ℝ (Fin 3)))
    have hB_sub : B ⊆ Ω := fun y hy ↦ FiniteElement.mem_openBox_iff.mpr fun j ↦
      ⟨by change (0 : ℝ) < y.ofLp j; linarith [(FiniteElement.mem_openBox_iff.mp hy j).1],
       by change y.ofLp j < (1 : ℝ); linarith [(FiniteElement.mem_openBox_iff.mp hy j).2]⟩
    have hB_meas : MeasurableSet B :=
      (FiniteElement.openBox (fun _ : Fin 3 ↦ (1 / 4 : ℝ))
        (fun _ : Fin 3 ↦ (3 / 4 : ℝ))).isOpen.measurableSet
    have hΩ_meas : MeasurableSet Ω :=
      (FiniteElement.openBox (0 : Fin 3 → ℝ) 1).isOpen.measurableSet
    have hint_Ω : IntegrableOn (fun x ↦ n x t) Ω volume :=
      (hn_space_cd t).continuous.continuousOn.integrableOn_compact hcl_compact
        |>.mono_set subset_closure
    have h_low : ∀ x ∈ B, (27 / 4096 : ℝ) ≤ n x t := fun x hx ↦ by
      have hp : (27 / 4096 : ℝ) ≤ unitCubeProfile3D x := by
        rw [unitCubeProfile3D]
        have hfac : ∀ j : Fin 3, (3 / 16 : ℝ) ≤ x.ofLp j * (1 - x.ofLp j) := fun j ↦ by
          have hj := (FiniteElement.mem_openBox_iff.mp hx) j
          nlinarith [sq_nonneg (x.ofLp j - 1 / 2)]
        have hpow : (3 / 16 : ℝ) ^ 3 ≤ ∏ j : Fin 3, x.ofLp j * (1 - x.ofLp j) := by
          calc (3 / 16 : ℝ) ^ 3 = ∏ _j : Fin 3, (3 / 16 : ℝ) := by norm_num
            _ ≤ ∏ j : Fin 3, x.ofLp j * (1 - x.ofLp j) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j _ ↦ hfac j
        linarith
      nlinarith [ht.1]
    have hB_pos : 0 < ∫ x in B, n x t := by
      have h1 : (27 / 4096 : ℝ) * volume.real B = ∫ _x in B, (27 / 4096 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      have h2 := setIntegral_mono_on (integrableOn_const (FiniteElement.volume_openBox_ne_top _ _))
        (hint_Ω.mono_set hB_sub) hB_meas h_low
      have hvol_real : 0 < volume.real B := ENNReal.toReal_pos
        (FiniteElement.volume_openBox_pos fun _ ↦ by norm_num).ne'
        (FiniteElement.volume_openBox_ne_top _ _)
      linarith [mul_pos (by norm_num : (0 : ℝ) < 27 / 4096) hvol_real]
    have hB_le_Ω : ∫ x in B, n x t ≤ ∫ x in Ω, n x t :=
      setIntegral_mono_set hint_Ω
        (ae_restrict_of_forall_mem hΩ_meas fun x hx ↦ (hn_pos x hx t ht).le)
        (Filter.Eventually.of_forall hB_sub)
    linarith

end Papers.arxiv_2102_04746
