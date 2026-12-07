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

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2102_04746.Models

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Species Level Model (SLM)

This module formalizes Section 2.2 (the Species Level Model ODE system and macro-scale
coefficients) of Mats K. Brun, Elyes Ahmed, Jan Martin Nordbotten, and Nils Christian Stenseth,
*Modeling the process of speciation using a multi-scale framework including error estimates*
(`arXiv:2102.04746v2`), under standard Lean axioms. The continuous Population Level Model of
Section 2.1 is formalized in `Papers/arxiv-2102.04746/Models.lean`, and the statistical moment
connection of Section 2.3 is formalized in `Papers/arxiv-2102.04746/Moments.lean`.

## Main declarations

* `Papers.«arxiv-2102.04746».SpeciesState`, `Papers.«arxiv-2102.04746».speciesTimeDeriv`,
  `Papers.«arxiv-2102.04746».EcosystemState`, `Papers.«arxiv-2102.04746».SpeciesSource`,
  `Papers.«arxiv-2102.04746».gaussianNormFactor`, `Papers.«arxiv-2102.04746».SLMCoeffJets`,
  `Papers.«arxiv-2102.04746».slmGrowthCoeff`, `Papers.«arxiv-2102.04746».slmLimitationCoeff`,
  `Papers.«arxiv-2102.04746».slmInteractionCoeff`, `Papers.«arxiv-2102.04746».slmCovV0`,
  `Papers.«arxiv-2102.04746».slmCovV1`, `Papers.«arxiv-2102.04746».slmCovV2`,
  `Papers.«arxiv-2102.04746».slmAbundanceRHS`, `Papers.«arxiv-2102.04746».slmTraitRHS`,
  `Papers.«arxiv-2102.04746».slmCovRHS`, `Papers.«arxiv-2102.04746».slmVectorField`,
  `Papers.«arxiv-2102.04746».isSymm_slmCovRHS`, `Papers.«arxiv-2102.04746».IsSLMSolution`, and
  `Papers.«arxiv-2102.04746».exists_nonTrivial_isSLMSolution`: Species Level Model ODE system,
  covariance symmetry preservation, and positive-abundance positive-definite witness.

## Source correspondence

* Section 2.2 (`\label{ODE1}`–`\label{ODE3}`, `\label{ODEmodel}`–`\label{ODEmodelIC}`): Species
  Level Model ODE system and auxiliary macro-scale coefficients.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_04746

open Function
open scoped Matrix RealInnerProductSpace Matrix.Norms.Frobenius

/-! ### Section 2.2: Species Level Model (SLM) -/

/-- State tuple $N_i = (n_i, x_i, \upsilon_i) \in \mathbb{R} \times \mathbb{R}^d \times
\mathbb{R}^{d\times d}$ of a single species $i$ in the Species Level Model, consisting of its
abundance $n_i$, mean trait coordinate $x_i$, and trait covariance matrix $\upsilon_i$. -/
@[ext]
structure SpeciesState (d : ℕ) where
  /-- Species abundance $n_i \in \mathbb{R}$. -/
  abundance : ℝ
  /-- Species mean trait coordinate $x_i \in \mathbb{R}^d$. -/
  meanTrait : EuclideanSpace ℝ (Fin d)
  /-- Species trait covariance matrix $\upsilon_i \in \mathbb{R}^{d\times d}$. -/
  covariance : Matrix (Fin d) (Fin d) ℝ

instance {d : ℕ} : Zero (SpeciesState d) := ⟨⟨0, 0, 0⟩⟩
instance {d : ℕ} : Add (SpeciesState d) :=
  ⟨fun A B ↦ ⟨A.abundance + B.abundance, A.meanTrait + B.meanTrait, A.covariance + B.covariance⟩⟩
instance {d : ℕ} : Sub (SpeciesState d) :=
  ⟨fun A B ↦ ⟨A.abundance - B.abundance, A.meanTrait - B.meanTrait, A.covariance - B.covariance⟩⟩
instance {d : ℕ} : Neg (SpeciesState d) :=
  ⟨fun A ↦ ⟨-A.abundance, -A.meanTrait, -A.covariance⟩⟩
instance {d : ℕ} : SMul ℝ (SpeciesState d) :=
  ⟨fun c A ↦ ⟨c * A.abundance, c • A.meanTrait, c • A.covariance⟩⟩

@[simp, grind =] theorem SpeciesState.zero_abundance {d : ℕ} :
    (0 : SpeciesState d).abundance = 0 := by rfl
@[simp, grind =] theorem SpeciesState.zero_meanTrait {d : ℕ} :
    (0 : SpeciesState d).meanTrait = 0 := by rfl
@[simp, grind =] theorem SpeciesState.zero_covariance {d : ℕ} :
    (0 : SpeciesState d).covariance = 0 := by rfl
@[simp, grind =] theorem SpeciesState.add_abundance {d : ℕ} (A B : SpeciesState d) :
    (A + B).abundance = A.abundance + B.abundance := by rfl
@[simp, grind =] theorem SpeciesState.add_meanTrait {d : ℕ} (A B : SpeciesState d) :
    (A + B).meanTrait = A.meanTrait + B.meanTrait := by rfl
@[simp, grind =] theorem SpeciesState.add_covariance {d : ℕ} (A B : SpeciesState d) :
    (A + B).covariance = A.covariance + B.covariance := by rfl
@[simp, grind =] theorem SpeciesState.sub_abundance {d : ℕ} (A B : SpeciesState d) :
    (A - B).abundance = A.abundance - B.abundance := by rfl
@[simp, grind =] theorem SpeciesState.sub_meanTrait {d : ℕ} (A B : SpeciesState d) :
    (A - B).meanTrait = A.meanTrait - B.meanTrait := by rfl
@[simp, grind =] theorem SpeciesState.sub_covariance {d : ℕ} (A B : SpeciesState d) :
    (A - B).covariance = A.covariance - B.covariance := by rfl
@[simp, grind =] theorem SpeciesState.neg_abundance {d : ℕ} (A : SpeciesState d) :
    (-A).abundance = -A.abundance := by rfl
@[simp, grind =] theorem SpeciesState.neg_meanTrait {d : ℕ} (A : SpeciesState d) :
    (-A).meanTrait = -A.meanTrait := by rfl
@[simp, grind =] theorem SpeciesState.neg_covariance {d : ℕ} (A : SpeciesState d) :
    (-A).covariance = -A.covariance := by rfl
@[simp, grind =] theorem SpeciesState.smul_abundance {d : ℕ} (c : ℝ) (A : SpeciesState d) :
    (c • A).abundance = c * A.abundance := by rfl
@[simp, grind =] theorem SpeciesState.smul_meanTrait {d : ℕ} (c : ℝ) (A : SpeciesState d) :
    (c • A).meanTrait = c • A.meanTrait := by rfl
@[simp, grind =] theorem SpeciesState.smul_covariance {d : ℕ} (c : ℝ) (A : SpeciesState d) :
    (c • A).covariance = c • A.covariance := by rfl

instance {d : ℕ} : AddCommGroup (SpeciesState d) where
  add_assoc A B C := by ext <;> simp [add_assoc]
  zero_add A := by ext <;> simp
  add_zero A := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel A := by ext <;> simp
  sub_eq_add_neg A B := by ext <;> simp [sub_eq_add_neg]
  add_comm A B := by ext <;> simp [add_comm]

instance {d : ℕ} : Module ℝ (SpeciesState d) where
  one_smul A := by ext <;> simp
  mul_smul c₁ c₂ A := by ext <;> simp [mul_assoc, mul_smul]
  smul_zero c := by ext <;> simp
  smul_add c A B := by ext <;> simp [mul_add, smul_add]
  add_smul c₁ c₂ A := by ext <;> simp [add_mul, add_smul]
  zero_smul A := by ext <;> simp

/-- Componentwise time derivative $\frac{\mathrm{d}N_i}{\mathrm{d}t}(t)$ of a species trajectory
$N_i : \mathbb{R} \to \text{SpeciesState }d$. -/
noncomputable def speciesTimeDeriv {d : ℕ} (N_i : ℝ → SpeciesState d) (t : ℝ) :
    SpeciesState d where
  abundance := deriv (fun s ↦ (N_i s).abundance) t
  meanTrait := WithLp.toLp 2 fun a ↦ deriv (fun s ↦ ((N_i s).meanTrait).ofLp a) t
  covariance := Matrix.of fun a b ↦ deriv (fun s ↦ (N_i s).covariance a b) t

@[simp, grind =] theorem speciesTimeDeriv_abundance {d : ℕ} (N_i : ℝ → SpeciesState d) (t : ℝ) :
    (speciesTimeDeriv N_i t).abundance = deriv (fun s ↦ (N_i s).abundance) t := by rfl
@[simp, grind =] theorem speciesTimeDeriv_meanTrait {d : ℕ} (N_i : ℝ → SpeciesState d) (t : ℝ) :
    (speciesTimeDeriv N_i t).meanTrait =
      WithLp.toLp 2 fun a ↦ deriv (fun s ↦ ((N_i s).meanTrait).ofLp a) t := by rfl
@[simp, grind =] theorem speciesTimeDeriv_covariance {d : ℕ} (N_i : ℝ → SpeciesState d) (t : ℝ) :
    (speciesTimeDeriv N_i t).covariance =
      Matrix.of fun a b ↦ deriv (fun s ↦ (N_i s).covariance a b) t := by rfl

/-- Full $s$-species ecosystem configuration $N = (N_1, \dots, N_s)$ in trait dimension $d$. -/
abbrev EcosystemState (s d : ℕ) := Fin s → SpeciesState d

/-- Source tuple $(F_{0,i}, F_{1,i}, F_{2,i}) \in \mathbb{R} \times \mathbb{R}^d \times
\mathbb{R}^{d\times d}$ for species $i$ in the Species Level Model. -/
@[ext]
structure SpeciesSource (d : ℕ) where
  /-- Source of individuals $F_{0,i} \in \mathbb{R}$. -/
  f0 : ℝ
  /-- Mean trait source term $F_{1,i} \in \mathbb{R}^d$. -/
  f1 : EuclideanSpace ℝ (Fin d)
  /-- Trait covariance source term $F_{2,i} \in \mathbb{R}^{d\times d}$. -/
  f2 : Matrix (Fin d) (Fin d) ℝ

instance {d : ℕ} : Zero (SpeciesSource d) := ⟨⟨0, 0, 0⟩⟩

@[simp, grind =] theorem SpeciesSource.zero_f0 {d : ℕ} : (0 : SpeciesSource d).f0 = 0 := by rfl
@[simp, grind =] theorem SpeciesSource.zero_f1 {d : ℕ} : (0 : SpeciesSource d).f1 = 0 := by rfl
@[simp, grind =] theorem SpeciesSource.zero_f2 {d : ℕ} : (0 : SpeciesSource d).f2 = 0 := by rfl

/-- Gaussian normalization factor $\Lambda(\upsilon_i) := \sqrt{(2\pi)^d}\,|\det \upsilon_i|^{1/2}$
for a $d \times d$ trait covariance matrix $\upsilon_i$. -/
noncomputable def gaussianNormFactor {d : ℕ} (υ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Real.sqrt ((2 * Real.pi) ^ d) * Real.sqrt |υ.det|

/-- Definitional formula for `gaussianNormFactor`. -/
theorem gaussianNormFactor_def {d : ℕ} (υ : Matrix (Fin d) (Fin d) ℝ) :
    gaussianNormFactor υ = Real.sqrt ((2 * Real.pi) ^ d) * Real.sqrt |υ.det| := by rfl

/-- The Gaussian normalization factor $\Lambda(\upsilon_i)$ is always non-negative. -/
theorem gaussianNormFactor_nonneg {d : ℕ} (υ : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ gaussianNormFactor υ :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- When $\det \upsilon_i \ne 0$, the Gaussian normalization factor $\Lambda(\upsilon_i)$ is
strictly positive. -/
theorem gaussianNormFactor_pos {d : ℕ} {υ : Matrix (Fin d) (Fin d) ℝ} (hυ : υ.det ≠ 0) :
    0 < gaussianNormFactor υ :=
  mul_pos (Real.sqrt_pos.mpr (pow_pos (by positivity) d)) (Real.sqrt_pos.mpr (abs_pos.mpr hυ))

/-- For any positive-definite covariance matrix $\upsilon_i$, $\Lambda(\upsilon_i) > 0$. -/
theorem gaussianNormFactor_pos_of_posDef {d : ℕ} {υ : Matrix (Fin d) (Fin d) ℝ}
    (hυ : υ.PosDef) : 0 < gaussianNormFactor υ :=
  gaussianNormFactor_pos hυ.det_pos.ne'

@[simp, grind =]
theorem gaussianNormFactor_eq_zero_iff {d : ℕ} (υ : Matrix (Fin d) (Fin d) ℝ) :
    gaussianNormFactor υ = 0 ↔ υ.det = 0 := by
  rw [gaussianNormFactor_def]
  have hpi : Real.sqrt ((2 * Real.pi) ^ d) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (pow_pos (by positivity) d))
  rw [mul_eq_zero, or_iff_right hpi, Real.sqrt_eq_zero (abs_nonneg _), abs_eq_zero]

/-- Evaluation of $\Lambda(c I_d)$ on a scalar multiple of the $d \times d$ identity matrix. -/
theorem gaussianNormFactor_smul_one (d : ℕ) (c : ℝ) :
    gaussianNormFactor (c • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      Real.sqrt ((2 * Real.pi) ^ d) * Real.sqrt (|c| ^ d) := by
  simp [gaussianNormFactor_def, abs_pow]

/-- Evaluation of $\Lambda(I_d)$ on the $d \times d$ identity matrix. -/
@[simp, grind =]
theorem gaussianNormFactor_one (d : ℕ) :
    gaussianNormFactor (1 : Matrix (Fin d) (Fin d) ℝ) = Real.sqrt ((2 * Real.pi) ^ d) := by
  simp [gaussianNormFactor_def]

/-- Evaluated values, spatial gradients, and spatial Hessians of the PLM coefficients
$r, b, \alpha, g$ at the species mean trait coordinates $(x_1, \dots, x_s)$ at a given time. -/
structure SLMCoeffJets (s d : ℕ) where
  /-- Per-capita growth rate $r_i := r(x_i, t)$. -/
  rVal : Fin s → ℝ
  /-- Spatial gradient of growth rate $\nabla r_i := (\nabla r)(x_i, t)$. -/
  rGrad : Fin s → EuclideanSpace ℝ (Fin d)
  /-- Spatial Hessian of growth rate $\nabla\nabla r_i := (\nabla\nabla r)(x_i, t)$. -/
  rHess : Fin s → Matrix (Fin d) (Fin d) ℝ
  /-- Local self-limitation coefficient $b_i := b(x_i, t)$. -/
  bVal : Fin s → ℝ
  /-- Spatial gradient of self-limitation coefficient $\nabla b_i := (\nabla b)(x_i, t)$. -/
  bGrad : Fin s → EuclideanSpace ℝ (Fin d)
  /-- Spatial Hessian of self-limitation coefficient $\nabla\nabla b_i := (\nabla\nabla b)(x_i,
  t)$. -/
  bHess : Fin s → Matrix (Fin d) (Fin d) ℝ
  /-- Pairwise non-local interaction coefficient $\alpha_{i,j} := \alpha(x_i, x_j, t)$. -/
  alphaVal : Fin s → Fin s → ℝ
  /-- Gradient of $\alpha$ in its first trait argument $\nabla_i \alpha_{i,j} := (\nabla_1
  \alpha)(x_i, x_j, t)$. -/
  alphaGrad1 : Fin s → Fin s → EuclideanSpace ℝ (Fin d)
  /-- Hessian of $\alpha$ in its first trait argument $\nabla_i\nabla_i \alpha_{i,j} :=
  (\nabla_1\nabla_1 \alpha)(x_i, x_j, t)$. -/
  alphaHess11 : Fin s → Fin s → Matrix (Fin d) (Fin d) ℝ
  /-- Hessian of $\alpha$ in its second trait argument $\nabla_j\nabla_j \alpha_{i,j} :=
  (\nabla_2\nabla_2 \alpha)(x_i, x_j, t)$. -/
  alphaHess22 : Fin s → Fin s → Matrix (Fin d) (Fin d) ℝ
  /-- Intergenerational trait diffusion tensor $g_i := g(x_i, t)$. -/
  gVal : Fin s → Matrix (Fin d) (Fin d) ℝ

/-- Canonical construction of `SLMCoeffJets` by evaluating the PLM coefficient functions
$r, b, \alpha, g$ and their spatial Fréchet gradients and Hessians at the species mean traits
$x_i = (N_i)_x$ at time $t$. -/
noncomputable def SLMCoeffJets.ofFunctions {s d : ℕ}
    (r b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (N : EcosystemState s d) : SLMCoeffJets s d where
  rVal i := r (N i).meanTrait t
  rGrad i := spatialGrad (fun x ↦ r x t) (N i).meanTrait
  rHess i := spatialHessian (fun x ↦ r x t) (N i).meanTrait
  bVal i := b (N i).meanTrait t
  bGrad i := spatialGrad (fun x ↦ b x t) (N i).meanTrait
  bHess i := spatialHessian (fun x ↦ b x t) (N i).meanTrait
  alphaVal i j := α (N i).meanTrait (N j).meanTrait t
  alphaGrad1 i j := spatialGrad (fun x ↦ α x (N j).meanTrait t) (N i).meanTrait
  alphaHess11 i j := spatialHessian (fun x ↦ α x (N j).meanTrait t) (N i).meanTrait
  alphaHess22 i j := spatialHessian (fun y ↦ α (N i).meanTrait y t) (N j).meanTrait
  gVal i := g (N i).meanTrait t

@[simp, grind =] theorem SLMCoeffJets.ofFunctions_rVal {s d : ℕ}
    (r b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (N : EcosystemState s d) (i : Fin s) :
    (SLMCoeffJets.ofFunctions r b α g t N).rVal i = r (N i).meanTrait t := by rfl
@[simp, grind =] theorem SLMCoeffJets.ofFunctions_rGrad {s d : ℕ}
    (r b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (N : EcosystemState s d) (i : Fin s) :
    (SLMCoeffJets.ofFunctions r b α g t N).rGrad i =
      spatialGrad (fun x ↦ r x t) (N i).meanTrait := by rfl
@[simp, grind =] theorem SLMCoeffJets.ofFunctions_rHess {s d : ℕ}
    (r b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (N : EcosystemState s d) (i : Fin s) :
    (SLMCoeffJets.ofFunctions r b α g t N).rHess i =
      spatialHessian (fun x ↦ r x t) (N i).meanTrait := by rfl
@[simp, grind =] theorem SLMCoeffJets.ofFunctions_bVal {s d : ℕ}
    (r b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (N : EcosystemState s d) (i : Fin s) :
    (SLMCoeffJets.ofFunctions r b α g t N).bVal i = b (N i).meanTrait t := by rfl
@[simp, grind =] theorem SLMCoeffJets.ofFunctions_bGrad {s d : ℕ}
    (r b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (N : EcosystemState s d) (i : Fin s) :
    (SLMCoeffJets.ofFunctions r b α g t N).bGrad i =
      spatialGrad (fun x ↦ b x t) (N i).meanTrait := by rfl
@[simp, grind =] theorem SLMCoeffJets.ofFunctions_bHess {s d : ℕ}
    (r b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (N : EcosystemState s d) (i : Fin s) :
    (SLMCoeffJets.ofFunctions r b α g t N).bHess i =
      spatialHessian (fun x ↦ b x t) (N i).meanTrait := by rfl
@[simp, grind =] theorem SLMCoeffJets.ofFunctions_alphaVal {s d : ℕ}
    (r b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (N : EcosystemState s d) (i j : Fin s) :
    (SLMCoeffJets.ofFunctions r b α g t N).alphaVal i j =
      α (N i).meanTrait (N j).meanTrait t := by rfl
@[simp, grind =] theorem SLMCoeffJets.ofFunctions_alphaGrad1 {s d : ℕ}
    (r b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (N : EcosystemState s d) (i j : Fin s) :
    (SLMCoeffJets.ofFunctions r b α g t N).alphaGrad1 i j =
      spatialGrad (fun x ↦ α x (N j).meanTrait t) (N i).meanTrait := by rfl
@[simp, grind =] theorem SLMCoeffJets.ofFunctions_alphaHess11 {s d : ℕ}
    (r b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (N : EcosystemState s d) (i j : Fin s) :
    (SLMCoeffJets.ofFunctions r b α g t N).alphaHess11 i j =
      spatialHessian (fun x ↦ α x (N j).meanTrait t) (N i).meanTrait := by rfl
@[simp, grind =] theorem SLMCoeffJets.ofFunctions_alphaHess22 {s d : ℕ}
    (r b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (N : EcosystemState s d) (i j : Fin s) :
    (SLMCoeffJets.ofFunctions r b α g t N).alphaHess22 i j =
      spatialHessian (fun y ↦ α (N i).meanTrait y t) (N j).meanTrait := by rfl
@[simp, grind =] theorem SLMCoeffJets.ofFunctions_gVal {s d : ℕ}
    (r b : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (N : EcosystemState s d) (i : Fin s) :
    (SLMCoeffJets.ofFunctions r b α g t N).gVal i = g (N i).meanTrait t := by rfl

/-- Macro-scale effective growth coefficient
$R_i := r_i + \frac{1}{2} \nabla\nabla r_i : \upsilon_i$. -/
noncomputable def slmGrowthCoeff {s d : ℕ} (C : SLMCoeffJets s d)
    (N : EcosystemState s d) (i : Fin s) : ℝ :=
  C.rVal i + (1 / 2 : ℝ) * Matrix.frobInner (C.rHess i) (N i).covariance

/-- Definitional formula for `slmGrowthCoeff`. -/
theorem slmGrowthCoeff_def {s d : ℕ} (C : SLMCoeffJets s d)
    (N : EcosystemState s d) (i : Fin s) :
    slmGrowthCoeff C N i =
      C.rVal i + (1 / 2 : ℝ) * Matrix.frobInner (C.rHess i) (N i).covariance := by rfl

/-- Macro-scale effective self-limitation coefficient
$B_i := \frac{1}{\Lambda(\upsilon_i)}(b_i + \frac{1}{4}\nabla\nabla b_i : \upsilon_i) -
(\alpha_{i,i} + \nabla_i\nabla_i \alpha_{i,i} : \upsilon_i)$. -/
noncomputable def slmLimitationCoeff {s d : ℕ} (C : SLMCoeffJets s d)
    (N : EcosystemState s d) (i : Fin s) : ℝ :=
  (1 / gaussianNormFactor (N i).covariance) *
      (C.bVal i + (1 / 4 : ℝ) * Matrix.frobInner (C.bHess i) (N i).covariance) -
    (C.alphaVal i i + Matrix.frobInner (C.alphaHess11 i i) (N i).covariance)

/-- Definitional formula for `slmLimitationCoeff`. -/
theorem slmLimitationCoeff_def {s d : ℕ} (C : SLMCoeffJets s d)
    (N : EcosystemState s d) (i : Fin s) :
    slmLimitationCoeff C N i =
      (1 / gaussianNormFactor (N i).covariance) *
          (C.bVal i + (1 / 4 : ℝ) * Matrix.frobInner (C.bHess i) (N i).covariance) -
        (C.alphaVal i i + Matrix.frobInner (C.alphaHess11 i i) (N i).covariance) := by rfl

/-- Macro-scale inter-species interaction coefficient
$A_{i,j} := \alpha_{i,j} + \frac{1}{2}\nabla_i\nabla_i \alpha_{i,j} : \upsilon_i +
\frac{1}{2}\nabla_j\nabla_j \alpha_{i,j} : \upsilon_j$. -/
noncomputable def slmInteractionCoeff {s d : ℕ} (C : SLMCoeffJets s d)
    (N : EcosystemState s d) (i j : Fin s) : ℝ :=
  C.alphaVal i j +
    (1 / 2 : ℝ) * Matrix.frobInner (C.alphaHess11 i j) (N i).covariance +
    (1 / 2 : ℝ) * Matrix.frobInner (C.alphaHess22 i j) (N j).covariance

/-- Definitional formula for `slmInteractionCoeff`. -/
theorem slmInteractionCoeff_def {s d : ℕ} (C : SLMCoeffJets s d)
    (N : EcosystemState s d) (i j : Fin s) :
    slmInteractionCoeff C N i j =
      C.alphaVal i j +
        (1 / 2 : ℝ) * Matrix.frobInner (C.alphaHess11 i j) (N i).covariance +
        (1 / 2 : ℝ) * Matrix.frobInner (C.alphaHess22 i j) (N j).covariance := by rfl

/-- Zero-order covariance evolution matrix $V_{0,i} := 2 g_i$. -/
def slmCovV0 {s d : ℕ} (C : SLMCoeffJets s d) (i : Fin s) : Matrix (Fin d) (Fin d) ℝ :=
  (2 : ℝ) • C.gVal i

/-- Definitional formula for `slmCovV0`. -/
theorem slmCovV0_def {s d : ℕ} (C : SLMCoeffJets s d) (i : Fin s) :
    slmCovV0 C i = (2 : ℝ) • C.gVal i := by rfl

/-- First-order covariance evolution scalar coefficient
$V_{1,i} := \frac{n_i b_i}{2\Lambda(\upsilon_i)}$. -/
noncomputable def slmCovV1 {s d : ℕ} (C : SLMCoeffJets s d)
    (N : EcosystemState s d) (i : Fin s) : ℝ :=
  ((N i).abundance * C.bVal i) / (2 * gaussianNormFactor (N i).covariance)

/-- Definitional formula for `slmCovV1`. -/
theorem slmCovV1_def {s d : ℕ} (C : SLMCoeffJets s d)
    (N : EcosystemState s d) (i : Fin s) :
    slmCovV1 C N i =
      ((N i).abundance * C.bVal i) / (2 * gaussianNormFactor (N i).covariance) := by rfl

/-- Second-order covariance evolution matrix
$V_{2,i} := \nabla\nabla r_i + \frac{1}{4}\sum_{j=1}^s \nabla_i\nabla_i \alpha_{i,j}\,n_j +
\frac{n_i}{4\Lambda(\upsilon_i)}\left(\frac{1}{2}(\upsilon_i : \nabla\nabla b_i)\upsilon_i^{-1} -
\nabla\nabla b_i\right)$. -/
noncomputable def slmCovV2 {s d : ℕ} (C : SLMCoeffJets s d)
    (N : EcosystemState s d) (i : Fin s) : Matrix (Fin d) (Fin d) ℝ :=
  C.rHess i +
    (1 / 4 : ℝ) • (∑ j : Fin s, (N j).abundance • C.alphaHess11 i j) +
    ((N i).abundance / (4 * gaussianNormFactor (N i).covariance)) •
      (((1 / 2 : ℝ) * Matrix.frobInner (N i).covariance (C.bHess i)) • ((N i).covariance)⁻¹ -
        C.bHess i)

/-- Definitional formula for `slmCovV2`. -/
theorem slmCovV2_def {s d : ℕ} (C : SLMCoeffJets s d)
    (N : EcosystemState s d) (i : Fin s) :
    slmCovV2 C N i =
      C.rHess i +
        (1 / 4 : ℝ) • (∑ j : Fin s, (N j).abundance • C.alphaHess11 i j) +
        ((N i).abundance / (4 * gaussianNormFactor (N i).covariance)) •
          (((1 / 2 : ℝ) * Matrix.frobInner (N i).covariance (C.bHess i)) •
            ((N i).covariance)⁻¹ - C.bHess i) := by rfl

/-- Right-hand side $\mathbf{N}_i(N) := R_i n_i - B_i n_i^2 + n_i \sum_{j \ne i} A_{i,j} n_j +
F_{0,i}$ of the species abundance ODE in the Species Level Model. -/
noncomputable def slmAbundanceRHS {s d : ℕ} (C : SLMCoeffJets s d)
    (F : Fin s → SpeciesSource d) (N : EcosystemState s d) (i : Fin s) : ℝ :=
  slmGrowthCoeff C N i * (N i).abundance -
    slmLimitationCoeff C N i * (N i).abundance ^ 2 +
    (N i).abundance *
      (∑ j ∈ Finset.univ.erase i, slmInteractionCoeff C N i j * (N j).abundance) +
    (F i).f0

/-- Definitional formula for `slmAbundanceRHS`. -/
theorem slmAbundanceRHS_def {s d : ℕ} (C : SLMCoeffJets s d)
    (F : Fin s → SpeciesSource d) (N : EcosystemState s d) (i : Fin s) :
    slmAbundanceRHS C F N i =
      slmGrowthCoeff C N i * (N i).abundance -
        slmLimitationCoeff C N i * (N i).abundance ^ 2 +
        (N i).abundance *
          (∑ j ∈ Finset.univ.erase i, slmInteractionCoeff C N i j * (N j).abundance) +
        (F i).f0 := by rfl

/-- Right-hand side $\mathbf{X}_i(N) := \upsilon_i\left(\nabla r_i -
\frac{n_i}{2\Lambda(\upsilon_i)}\nabla b_i + \sum_{j=1}^s n_j \nabla_i \alpha_{i,j} +
F_{1,i}\right)$ of the species mean trait ODE in the Species Level Model. -/
noncomputable def slmTraitRHS {s d : ℕ} (C : SLMCoeffJets s d)
    (F : Fin s → SpeciesSource d) (N : EcosystemState s d) (i : Fin s) :
    EuclideanSpace ℝ (Fin d) :=
  matVec (N i).covariance
    (C.rGrad i -
      ((N i).abundance / (2 * gaussianNormFactor (N i).covariance)) • C.bGrad i +
      (∑ j : Fin s, (N j).abundance • C.alphaGrad1 i j) +
      (F i).f1)

/-- Definitional formula for `slmTraitRHS`. -/
theorem slmTraitRHS_def {s d : ℕ} (C : SLMCoeffJets s d)
    (F : Fin s → SpeciesSource d) (N : EcosystemState s d) (i : Fin s) :
    slmTraitRHS C F N i =
      matVec (N i).covariance
        (C.rGrad i -
          ((N i).abundance / (2 * gaussianNormFactor (N i).covariance)) • C.bGrad i +
          (∑ j : Fin s, (N j).abundance • C.alphaGrad1 i j) +
          (F i).f1) := by rfl

/-- Right-hand side $\boldsymbol{\Sigma}_i(N) := V_{0,i} + V_{1,i}\upsilon_i +
\upsilon_i V_{2,i}\upsilon_i + F_{2,i}$ of the species trait covariance ODE in the Species Level
Model. -/
noncomputable def slmCovRHS {s d : ℕ} (C : SLMCoeffJets s d)
    (F : Fin s → SpeciesSource d) (N : EcosystemState s d) (i : Fin s) :
    Matrix (Fin d) (Fin d) ℝ :=
  slmCovV0 C i +
    slmCovV1 C N i • (N i).covariance +
    (N i).covariance * slmCovV2 C N i * (N i).covariance +
    (F i).f2

/-- Definitional formula for `slmCovRHS`. -/
theorem slmCovRHS_def {s d : ℕ} (C : SLMCoeffJets s d)
    (F : Fin s → SpeciesSource d) (N : EcosystemState s d) (i : Fin s) :
    slmCovRHS C F N i =
      slmCovV0 C i +
        slmCovV1 C N i • (N i).covariance +
        (N i).covariance * slmCovV2 C N i * (N i).covariance +
        (F i).f2 := by rfl

/-- Combined right-hand side $(\mathbf{N}_i(N), \mathbf{X}_i(N), \boldsymbol{\Sigma}_i(N))$ for
species $i$ in the Species Level Model. -/
noncomputable def slmSpeciesRHS {s d : ℕ} (C : SLMCoeffJets s d)
    (F : Fin s → SpeciesSource d) (N : EcosystemState s d) (i : Fin s) :
    SpeciesState d where
  abundance := slmAbundanceRHS C F N i
  meanTrait := slmTraitRHS C F N i
  covariance := slmCovRHS C F N i

@[simp, grind =] theorem slmSpeciesRHS_abundance {s d : ℕ} (C : SLMCoeffJets s d)
    (F : Fin s → SpeciesSource d) (N : EcosystemState s d) (i : Fin s) :
    (slmSpeciesRHS C F N i).abundance = slmAbundanceRHS C F N i := by rfl
@[simp, grind =] theorem slmSpeciesRHS_meanTrait {s d : ℕ} (C : SLMCoeffJets s d)
    (F : Fin s → SpeciesSource d) (N : EcosystemState s d) (i : Fin s) :
    (slmSpeciesRHS C F N i).meanTrait = slmTraitRHS C F N i := by rfl
@[simp, grind =] theorem slmSpeciesRHS_covariance {s d : ℕ} (C : SLMCoeffJets s d)
    (F : Fin s → SpeciesSource d) (N : EcosystemState s d) (i : Fin s) :
    (slmSpeciesRHS C F N i).covariance = slmCovRHS C F N i := by rfl

/-- Full $s$-species ecosystem vector field $\mathcal{N}(N) = (\mathbf{N}_1(N), \mathbf{X}_1(N),
\boldsymbol{\Sigma}_1(N), \dots, \mathbf{N}_s(N), \mathbf{X}_s(N), \boldsymbol{\Sigma}_s(N))$.
-/
noncomputable def slmVectorField {s d : ℕ} (C : SLMCoeffJets s d)
    (F : Fin s → SpeciesSource d) (N : EcosystemState s d) : EcosystemState s d :=
  fun i ↦ slmSpeciesRHS C F N i

/-- Definitional formula for `slmVectorField`. -/
theorem slmVectorField_def {s d : ℕ} (C : SLMCoeffJets s d)
    (F : Fin s → SpeciesSource d) (N : EcosystemState s d) :
    slmVectorField C F N = fun i ↦ slmSpeciesRHS C F N i := by rfl

@[simp, grind =]
theorem slmVectorField_apply {s d : ℕ} (C : SLMCoeffJets s d)
    (F : Fin s → SpeciesSource d) (N : EcosystemState s d) (i : Fin s) :
    slmVectorField C F N i = slmSpeciesRHS C F N i := by rfl

/-- When the species $i$ has zero abundance $n_i = 0$ and zero abundance source $F_{0,i} = 0$,
its abundance ODE right-hand side vanishes: $\mathbf{N}_i(N) = 0$. -/
theorem slmAbundanceRHS_eq_zero_of_abundance_eq_zero {s d : ℕ}
    (C : SLMCoeffJets s d) (F : Fin s → SpeciesSource d) (N : EcosystemState s d) (i : Fin s)
    (hn : (N i).abundance = 0) (hf : (F i).f0 = 0) :
    slmAbundanceRHS C F N i = 0 := by
  simp [slmAbundanceRHS_def, hn, hf]

/-- Symmetry of $V_{2,i}$ when the spatial Hessians $\nabla\nabla r_i$, $\nabla\nabla b_i$,
$\nabla_i\nabla_i \alpha_{i,j}$ and the trait covariance matrix $\upsilon_i$ are symmetric. -/
theorem isSymm_slmCovV2 {s d : ℕ} (C : SLMCoeffJets s d)
    (N : EcosystemState s d) (i : Fin s)
    (hr : (C.rHess i).IsSymm) (hb : (C.bHess i).IsSymm)
    (hα : ∀ j : Fin s, (C.alphaHess11 i j).IsSymm) (hυ : ((N i).covariance).IsSymm) :
    (slmCovV2 C N i).IsSymm := by
  rw [slmCovV2_def]
  refine Matrix.IsSymm.add (Matrix.IsSymm.add hr ?_) ?_
  · rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.transpose_smul, (hα j).eq]
  · refine Matrix.IsSymm.smul ?_ _
    exact Matrix.IsSymm.sub (Matrix.IsSymm.smul hυ.inv _) hb

/-- Symmetry of the covariance ODE right-hand side $\boldsymbol{\Sigma}_i(N)$ when $g_i$, the
spatial Hessians $\nabla\nabla r_i, \nabla\nabla b_i, \nabla_i\nabla_i \alpha_{i,j}$, the
covariance source $F_{2,i}$, and the trait covariance matrix $\upsilon_i$ are symmetric. -/
theorem isSymm_slmCovRHS {s d : ℕ} (C : SLMCoeffJets s d)
    (F : Fin s → SpeciesSource d) (N : EcosystemState s d) (i : Fin s)
    (hg : (C.gVal i).IsSymm) (hr : (C.rHess i).IsSymm) (hb : (C.bHess i).IsSymm)
    (hα : ∀ j : Fin s, (C.alphaHess11 i j).IsSymm)
    (hf : ((F i).f2).IsSymm) (hυ : ((N i).covariance).IsSymm) :
    (slmCovRHS C F N i).IsSymm := by
  have hV2 : (slmCovV2 C N i).IsSymm := isSymm_slmCovV2 C N i hr hb hα hυ
  rw [slmCovRHS_def, slmCovV0_def]
  refine Matrix.IsSymm.add (Matrix.IsSymm.add (Matrix.IsSymm.add (hg.smul _) (hυ.smul _)) ?_) hf
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hυ.eq, hV2.eq, Matrix.mul_assoc]

/-- Solution predicate for the Species Level Model initial value problem on $(0, T)$:
* $s \ge 1$, $d \ge 1$, $T > 0$,
* $n_i(t) \ge 0$ and $\upsilon_i(t)$ is positive definite for all $1 \le i \le s$ and
  $t \in (0, T)$,
* $N_i$ is differentiable on $(0, T)$ and right-continuous at $t = 0$,
* $\frac{\mathrm{d}N}{\mathrm{d}t}(t) = \mathcal{N}(N(t))$ for all $t \in (0, T)$,
* $N(0) = N_0$. -/
structure IsSLMSolution {s d : ℕ} (T : ℝ)
    (C : ℝ → EcosystemState s d → SLMCoeffJets s d)
    (F : ℝ → Fin s → SpeciesSource d)
    (N₀ : EcosystemState s d) (N : ℝ → EcosystemState s d) : Prop where
  /-- Number of species is positive ($s \ge 1$). -/
  s_pos : 0 < s
  /-- Trait space dimension is positive ($d \ge 1$). -/
  d_pos : 0 < d
  /-- Final time horizon is strictly positive ($T > 0$). -/
  T_pos : 0 < T
  /-- Non-negativity of all species abundances on $(0, T)$. -/
  abundance_nonneg : ∀ t ∈ Set.Ioo 0 T, ∀ i : Fin s, 0 ≤ (N t i).abundance
  /-- Differentiability of species abundances on $(0, T)$. -/
  abundance_differentiableAt :
    ∀ t ∈ Set.Ioo 0 T, ∀ i : Fin s, DifferentiableAt ℝ (fun τ ↦ (N τ i).abundance) t
  /-- Differentiability of species mean traits on $(0, T)$. -/
  meanTrait_differentiableAt :
    ∀ t ∈ Set.Ioo 0 T, ∀ i : Fin s, ∀ a : Fin d,
      DifferentiableAt ℝ (fun τ ↦ ((N τ i).meanTrait).ofLp a) t
  /-- Differentiability of species trait covariance entries on $(0, T)$. -/
  covariance_differentiableAt :
    ∀ t ∈ Set.Ioo 0 T, ∀ i : Fin s, ∀ a b : Fin d,
      DifferentiableAt ℝ (fun τ ↦ (N τ i).covariance a b) t
  /-- Right-continuity at $t = 0$ of abundance, mean trait, and covariance. -/
  continuousWithinAt_zero :
    ∀ i : Fin s,
      ContinuousWithinAt (fun τ ↦ (N τ i).abundance) (Set.Ici 0) 0 ∧
        (∀ a : Fin d, ContinuousWithinAt (fun τ ↦ ((N τ i).meanTrait).ofLp a) (Set.Ici 0) 0) ∧
        (∀ a b : Fin d, ContinuousWithinAt (fun τ ↦ (N τ i).covariance a b) (Set.Ici 0) 0)
  /-- Positive definiteness of every species trait covariance matrix on $(0, T)$. -/
  cov_posDef : ∀ t ∈ Set.Ioo 0 T, ∀ i : Fin s, (N t i).covariance.PosDef
  /-- Species Level Model ODE system on $(0, T)$. -/
  ode_eq : ∀ t ∈ Set.Ioo 0 T, ∀ i : Fin s,
    speciesTimeDeriv (fun τ ↦ N τ i) t = slmVectorField (C t (N t)) (F t) (N t) i
  /-- Initial condition at $t = 0$. -/
  initial_eq : N 0 = N₀

/-- Non-trivial positive-abundance, positive-definite witness for `IsSLMSolution` using
`SLMCoeffJets.ofFunctions` with $s = 1$, $d = 1$, $T = 1$, $g \equiv I_1$, and
$N(t)_0 = (1, 0, (1 + 2t)I_1)$. -/
theorem exists_nonTrivial_isSLMSolution :
    ∃ (r b : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
      (α : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
      (g : EuclideanSpace ℝ (Fin 1) → ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (F : ℝ → Fin 1 → SpeciesSource 1)
      (N₀ : EcosystemState 1 1) (N : ℝ → EcosystemState 1 1),
      IsSLMSolution 1 (fun t N ↦ SLMCoeffJets.ofFunctions r b α g t N) F N₀ N ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < (N t 0).abundance) := by
  let r : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ _ ↦ 0
  let b : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ _ ↦ 0
  let α : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ _ _ ↦ 0
  let g : EuclideanSpace ℝ (Fin 1) → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
  let F : ℝ → Fin 1 → SpeciesSource 1 := fun _ _ ↦ 0
  let N : ℝ → EcosystemState 1 1 := fun t _ ↦
    ⟨1, 0, (1 + 2 * t) • (1 : Matrix (Fin 1) (Fin 1) ℝ)⟩
  have hH0 : ∀ x : EuclideanSpace ℝ (Fin 1),
      spatialHessian (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) x = 0 := by
    intro x; ext a b_idx; simp [spatialHessian_apply]
  refine ⟨r, b, α, g, F, N 0, N, ?_, fun _ _ ↦ by norm_num⟩
  refine
    { s_pos := by norm_num
      d_pos := by norm_num
      T_pos := by norm_num
      abundance_nonneg := fun _ _ _ ↦ by norm_num
      abundance_differentiableAt := fun _ _ _ ↦ differentiableAt_const 1
      meanTrait_differentiableAt := fun _ _ _ _ ↦ differentiableAt_const 0
      covariance_differentiableAt := fun t _ _ a b_idx ↦ by
        fin_cases a; fin_cases b_idx
        change DifferentiableAt ℝ (fun τ : ℝ ↦ (1 + 2 * τ) * 1) t
        exact ((differentiableAt_const 1).add ((differentiableAt_id).const_mul 2)).mul_const 1
      continuousWithinAt_zero := fun _ ↦ by
        refine ⟨continuousWithinAt_const, fun _ ↦ continuousWithinAt_const, fun a b_idx ↦ ?_⟩
        fin_cases a; fin_cases b_idx
        change ContinuousWithinAt (fun τ : ℝ ↦ (1 + 2 * τ) * 1) (Set.Ici 0) 0
        exact ((continuousWithinAt_const).add
          ((continuousWithinAt_id).const_mul 2)).mul_const 1
      cov_posDef := fun t ht _ ↦ Matrix.PosDef.one.smul (by linarith [ht.1])
      ode_eq := fun t _ i ↦ by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        refine SpeciesState.ext ?_ ?_ ?_
        · simp [N, r, b, α, F, slmAbundanceRHS_def, slmGrowthCoeff_def,
            slmLimitationCoeff_def, hH0]
        · ext a; obtain rfl : a = 0 := Subsingleton.elim _ _
          simp [N, r, b, α, F, slmTraitRHS_def]
        · ext a b_idx
          obtain rfl : a = 0 := Subsingleton.elim _ _
          obtain rfl : b_idx = 0 := Subsingleton.elim _ _
          have hderiv : deriv (fun τ : ℝ ↦ (N τ 0).covariance 0 0) t = 2 := by simp [N]
          have hV2 : slmCovV2 (SLMCoeffJets.ofFunctions r b α g t (N t)) (N t) 0 = 0 := by
            rw [slmCovV2_def]
            ext c d_idx; fin_cases c; fin_cases d_idx
            simp [r, b, α, hH0]
          have hrhs : slmCovRHS (SLMCoeffJets.ofFunctions r b α g t (N t)) (F t)
              (N t) 0 0 0 = 2 := by
            rw [slmCovRHS_def, hV2]
            simp [slmCovV0_def, slmCovV1_def, N, b, F, g]
          rw [speciesTimeDeriv_covariance, Matrix.of_apply, slmVectorField_apply,
            slmSpeciesRHS_covariance, hrhs]
          exact hderiv
      initial_eq := rfl }

end Papers.arxiv_2102_04746
