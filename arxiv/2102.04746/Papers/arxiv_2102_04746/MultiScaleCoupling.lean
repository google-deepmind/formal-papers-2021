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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2102_04746.Models
public import Papers.arxiv_2102_04746.Moments
public import Papers.arxiv_2102_04746.Speciation
public import Papers.arxiv_2102_04746.SpeciesModels

import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Multi-Scale Speciation Coupling, Compression, and Post-Speciation Recombination

This module formalizes Section 5.3 (discrete-time micro-to-macro and macro-to-micro coupling,
$m$-species least-squares compression, speciation separation criterion, and post-speciation
recombination) of Mats K. Brun, Elyes Ahmed, Jan Martin Nordbotten, and Nils Christian Stenseth,
*Modeling the process of speciation using a multi-scale framework including error estimates*
(`arXiv:2102.04746v2`), under standard Lean axioms. The trait space density regions and heuristic
splitting of Sections 5.1–5.2 are formalized in `Papers/arxiv-2102.04746/Speciation.lean`.

## Main declarations

* `Papers.«arxiv-2102.04746».microCoupling`, `Papers.«arxiv-2102.04746».macroCoupling`,
  `Papers.«arxiv-2102.04746».macroCouplingAction`,
  `Papers.«arxiv-2102.04746».compressionObjective`,
  `Papers.«arxiv-2102.04746».IsCompressionMinimizer`,
  `Papers.«arxiv-2102.04746».coupledMicroDiscretePDELHS`,
  `Papers.«arxiv-2102.04746».coupledMacroODERHS`,
  `Papers.«arxiv-2102.04746».IsCoupledMultiScaleSolution`,
  `Papers.«arxiv-2102.04746».IsSpeciationSeparated`,
  `Papers.«arxiv-2102.04746».recombineEcosystem`,
  `Papers.«arxiv-2102.04746».recombineEcosystem_of_coupledMultiScaleSolution`, and
  `Papers.«arxiv-2102.04746».exists_nonTrivial_coupledMultiScaleSolution`: discrete-time coupled
  PLM–SLM system, $m$-species least-squares compression, separation criterion, post-speciation
  recombination, and a non-trivial $s = 2, d = 1, m = 2$ witness.

## Source correspondence

* Section 5.3 (`\label{sec:micro_macro_coupling}`, `\label{HMM2}`, `\label{HMM1}`,
  `\label{compr}`): discrete-time micro/macro couplings $\mathbb{C}^\ell, \mathbb{D}^\ell$,
  $m$-species compression $\mathcal{C}_{B_{i,\nu}^k}^m$, separation, and recombination.

## Formalization notes

* In `M140522R.tex` line 595 (eq. 5.2b), the macro-scale system writes $\mathbb{D}^\ell(n^\ell)
  N^\ell$, while lines 604–608 (eq. 5.3b, specifically line 605) omit the superscript $\ell$ on
  the $(i - 1)$-th entry and write
  $\upsilon_{i-1}^2 \nabla_{i-1}\nabla_{i-1}\alpha_{i-1,i}\upsilon_{i-1}^2 / 4$ in place of
  $\upsilon_{i-1}^\ell \nabla_{i-1}\nabla_{i-1}\alpha_{i-1,i}^\ell \upsilon_{i-1}^\ell / 4$
  (compare the uniform $j = 1, i+1, s$ entries on lines 604, 606, 607). Moreover, the abundance
  and covariance entries of eq. (5.3b) already carry the factors $n_j^\ell$ and
  $\upsilon_j^\ell (\cdots) \upsilon_j^\ell$, whereas the mean-trait entry omits $\upsilon_j^\ell$;
  `macroCoupling` and `macroCouplingAction` capture this consistently with eqs. (2.5a)–(2.5c).
* In `M140522R.tex` line 616 (eq. 5.5), the $\arg\min$ subscript writes $1 \le i \le m$ instead of
  $1 \le j \le m$ (where $i$ is the speciating species index and $j$ is the summation index);
  line 620 similarly omits the superscript $\ell$ on $N_{i+1}$.
-/

public section

namespace Papers.arxiv_2102_04746

open Function MeasureTheory Set
open scoped Matrix RealInnerProductSpace ContDiff

/-! ### Section 5.3: Multi-Scale Coupling, Compression, and Post-Speciation Recombination -/

/-- Macro-to-micro coupling term
$(\mathbb{C}^\ell(N^\ell))(x) := \sum_{j \ne i} \int_{B_{j,\nu}^\ell} \alpha^\ell(x,y)\,
(\mathcal{D}N_j^\ell)(y)\,\mathrm{d}y$ representing the non-local interaction of the $s - 1$
macro-scale species with the micro-scale PLM density of the speciating species $i$. -/
noncomputable def microCoupling {s d : ℕ} (i : Fin s)
    (B : Fin s → Set (EuclideanSpace ℝ (Fin d)))
    (α_l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : SpeciesState d → EuclideanSpace ℝ (Fin d) → ℝ)
    (N_l : EcosystemState s d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ∫ y in B j, α_l x y * D (N_l j) y

/-- Definitional formula for `microCoupling`. -/
theorem microCoupling_def {s d : ℕ} (i : Fin s)
    (B : Fin s → Set (EuclideanSpace ℝ (Fin d)))
    (α_l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : SpeciesState d → EuclideanSpace ℝ (Fin d) → ℝ)
    (N_l : EcosystemState s d) (x : EuclideanSpace ℝ (Fin d)) :
    microCoupling i B α_l D N_l x =
      ∑ j ∈ Finset.univ.erase i, ∫ y in B j, α_l x y * D (N_l j) y := by rfl

/-- Ecosystem state with the speciating species $i$ zeroed out in the macro-scale SLM system:
$N^k = (N_1^k, \dots, N_{i-1}^k, 0, N_{i+1}^k, \dots, N_s^k)$. -/
def delegateSpeciesToMicro {s d : ℕ} (i : Fin s) (N : EcosystemState s d) :
    EcosystemState s d :=
  Function.update N i 0

/-- Definitional formula for `delegateSpeciesToMicro`. -/
theorem delegateSpeciesToMicro_def {s d : ℕ} (i : Fin s) (N : EcosystemState s d) :
    delegateSpeciesToMicro i N = Function.update N i 0 := by rfl

@[simp, grind =]
theorem delegateSpeciesToMicro_self {s d : ℕ} (i : Fin s) (N : EcosystemState s d) :
    delegateSpeciesToMicro i N i = 0 := by
  rw [delegateSpeciesToMicro_def, Function.update_self]

@[simp, grind =]
theorem delegateSpeciesToMicro_ne {s d : ℕ} (i : Fin s) (N : EcosystemState s d)
    {j : Fin s} (hji : j ≠ i) :
    delegateSpeciesToMicro i N j = N j := by
  rw [delegateSpeciesToMicro_def, Function.update_of_ne hji]

/-- Squared $L^2(B)$ objective functional
$\left\|n^\ell - \sum_{j=1}^m \mathcal{D}(n_j, x_j, \upsilon_j)\right\|_B^2 =
\int_B \left(n^\ell(x) - \sum_{j=1}^m (\mathcal{D}M_j)(x)\right)^2\,\mathrm{d}x$ for the
$m$-species compression operator $\mathcal{C}_B^m(n^\ell)$. -/
noncomputable def compressionObjective {d m : ℕ}
    (B : Set (EuclideanSpace ℝ (Fin d)))
    (D : SpeciesState d → EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → ℝ) (M : Fin m → SpeciesState d) : ℝ :=
  ∫ x in B, (n x - ∑ j : Fin m, D (M j) x) ^ 2

/-- Definitional formula for `compressionObjective`. -/
theorem compressionObjective_def {d m : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (D : SpeciesState d → EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → ℝ) (M : Fin m → SpeciesState d) :
    compressionObjective B D n M =
      ∫ x in B, (n x - ∑ j : Fin m, D (M j) x) ^ 2 := by rfl

/-- The $m$-species compression objective functional is always non-negative. -/
theorem compressionObjective_nonneg {d m : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (D : SpeciesState d → EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → ℝ) (M : Fin m → SpeciesState d) :
    0 ≤ compressionObjective B D n M := by
  rw [compressionObjective_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Predicate characterizing an $m$-species compression minimizer
$\hat{N}^\ell \in \arg\min_{M} \left\|n^\ell - \sum_{j=1}^m \mathcal{D}M_j\right\|_B^2$. -/
def IsCompressionMinimizer {d m : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (D : SpeciesState d → EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → ℝ) (M_hat : Fin m → SpeciesState d) : Prop :=
  ∀ M : Fin m → SpeciesState d,
    compressionObjective B D n M_hat ≤ compressionObjective B D n M

/-- Characterization of `IsCompressionMinimizer`. -/
theorem isCompressionMinimizer_iff {d m : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (D : SpeciesState d → EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → ℝ) (M_hat : Fin m → SpeciesState d) :
    IsCompressionMinimizer B D n M_hat ↔
      ∀ M : Fin m → SpeciesState d,
        compressionObjective B D n M_hat ≤ compressionObjective B D n M := by exact Iff.rfl

/-- If an $m$-species configuration $\hat{M}$ reconstructs $n^\ell$ exactly on a measurable region
$B$, its compression objective vanishes. -/
theorem compressionObjective_eq_zero_of_exact {d m : ℕ}
    (B : Set (EuclideanSpace ℝ (Fin d)))
    (D : SpeciesState d → EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → ℝ) (M_hat : Fin m → SpeciesState d)
    (hB : MeasurableSet B) (hexact : ∀ x ∈ B, n x = ∑ j : Fin m, D (M_hat j) x) :
    compressionObjective B D n M_hat = 0 := by
  rw [compressionObjective_def, ← show ∫ _x in B, (0 : ℝ) = 0 by simp]
  exact setIntegral_congr_fun hB fun x hx ↦ by simp [hexact x hx]

/-- Any $m$-species configuration $\hat{M}$ that reconstructs $n^\ell$ exactly on $B$ is a global
minimizer of the compression objective. -/
theorem isCompressionMinimizer_of_exact {d m : ℕ}
    (B : Set (EuclideanSpace ℝ (Fin d)))
    (D : SpeciesState d → EuclideanSpace ℝ (Fin d) → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → ℝ) (M_hat : Fin m → SpeciesState d)
    (hB : MeasurableSet B) (hexact : ∀ x ∈ B, n x = ∑ j : Fin m, D (M_hat j) x) :
    IsCompressionMinimizer B D n M_hat := by
  intro M
  rw [compressionObjective_eq_zero_of_exact B D n M_hat hB hexact]
  exact compressionObjective_nonneg B D n M

/-- Micro-to-macro coupling tuple $\mathbb{D}^\ell(n^\ell)$ evaluated at the 1-species compression
`N_hat_i` $= \mathcal{C}_{B_{i,\nu}^k}(n^\ell)$ of the local PLM solution $n^\ell$ on
$B_{i,\nu}^k$: for $j \ne i$, its $j$-th component is
$\left(n_j^\ell A_{j,i}^\ell, \nabla_j \alpha_{j,i}^\ell, \frac{1}{4}\upsilon_j^\ell
\nabla_j\nabla_j \alpha_{j,i}^\ell \upsilon_j^\ell\right)\Big|_{\mathcal{C}_{B_{i,\nu}^k}(n^\ell)}
\int_{B_{i,\nu}^k} n^\ell(x)\,\mathrm{d}x$, and its $i$-th component is $0$. -/
noncomputable def macroCoupling {s d : ℕ} (i : Fin s)
    (B_i : Set (EuclideanSpace ℝ (Fin d)))
    (C : EcosystemState s d → SLMCoeffJets s d)
    (N_l : EcosystemState s d) (n_l : EuclideanSpace ℝ (Fin d) → ℝ)
    (N_hat_i : SpeciesState d) :
    EcosystemState s d :=
  let N_eval := Function.update N_l i N_hat_i
  let C_eval := C N_eval
  let mass_i := zerothMoment B_i n_l
  fun j ↦
    if j = i then 0
    else
      mass_i •
        { abundance := (N_l j).abundance * slmInteractionCoeff C_eval N_eval j i
          meanTrait := C_eval.alphaGrad1 j i
          covariance :=
            (1 / 4 : ℝ) •
              ((N_l j).covariance * C_eval.alphaHess11 j i * (N_l j).covariance) }

/-- Definitional formula for `macroCoupling`. -/
theorem macroCoupling_def {s d : ℕ} (i : Fin s)
    (B_i : Set (EuclideanSpace ℝ (Fin d)))
    (C : EcosystemState s d → SLMCoeffJets s d)
    (N_l : EcosystemState s d) (n_l : EuclideanSpace ℝ (Fin d) → ℝ)
    (N_hat_i : SpeciesState d) :
    macroCoupling i B_i C N_l n_l N_hat_i =
      let N_eval := Function.update N_l i N_hat_i
      let C_eval := C N_eval
      let mass_i := zerothMoment B_i n_l
      fun j ↦
        if j = i then 0
        else
          mass_i •
            { abundance := (N_l j).abundance * slmInteractionCoeff C_eval N_eval j i
              meanTrait := C_eval.alphaGrad1 j i
              covariance :=
                (1 / 4 : ℝ) •
                  ((N_l j).covariance * C_eval.alphaHess11 j i * (N_l j).covariance) } := by rfl

@[simp, grind =]
theorem macroCoupling_self {s d : ℕ} (i : Fin s) (B_i : Set (EuclideanSpace ℝ (Fin d)))
    (C : EcosystemState s d → SLMCoeffJets s d)
    (N_l : EcosystemState s d) (n_l : EuclideanSpace ℝ (Fin d) → ℝ)
    (N_hat_i : SpeciesState d) :
    macroCoupling i B_i C N_l n_l N_hat_i i = 0 := by
  simp [macroCoupling_def]

/-- Action $\mathbb{D}^\ell(n^\ell) N^\ell$ of the micro-to-macro coupling operator on the
macro-scale state $N^\ell$ in the coupled SLM equation
$\frac{N^\ell - N^{\ell - 1}}{\tau_\ell} = \mathcal{N}(N^\ell) +
\mathbb{D}^\ell(n^\ell) N^\ell$, multiplying the gradient component by $\upsilon_j^\ell$. -/
noncomputable def macroCouplingAction {s d : ℕ} (i : Fin s)
    (B_i : Set (EuclideanSpace ℝ (Fin d)))
    (C : EcosystemState s d → SLMCoeffJets s d)
    (N_l : EcosystemState s d) (n_l : EuclideanSpace ℝ (Fin d) → ℝ)
    (N_hat_i : SpeciesState d) :
    EcosystemState s d :=
  fun j ↦
    let D_j := macroCoupling i B_i C N_l n_l N_hat_i j
    { abundance := D_j.abundance
      meanTrait := matVec (N_l j).covariance D_j.meanTrait
      covariance := D_j.covariance }

/-- Definitional formula for `macroCouplingAction`. -/
theorem macroCouplingAction_def {s d : ℕ} (i : Fin s)
    (B_i : Set (EuclideanSpace ℝ (Fin d)))
    (C : EcosystemState s d → SLMCoeffJets s d)
    (N_l : EcosystemState s d) (n_l : EuclideanSpace ℝ (Fin d) → ℝ)
    (N_hat_i : SpeciesState d) (j : Fin s) :
    macroCouplingAction i B_i C N_l n_l N_hat_i j =
      let D_j := macroCoupling i B_i C N_l n_l N_hat_i j
      { abundance := D_j.abundance
        meanTrait := matVec (N_l j).covariance D_j.meanTrait
        covariance := D_j.covariance } := by rfl

@[simp, grind =]
theorem macroCouplingAction_self {s d : ℕ} (i : Fin s) (B_i : Set (EuclideanSpace ℝ (Fin d)))
    (C : EcosystemState s d → SLMCoeffJets s d)
    (N_l : EcosystemState s d) (n_l : EuclideanSpace ℝ (Fin d) → ℝ)
    (N_hat_i : SpeciesState d) :
    macroCouplingAction i B_i C N_l n_l N_hat_i i = 0 := by
  ext <;> simp [macroCouplingAction_def]

/-- Discrete-time coupled micro-scale PDE left-hand side
$\frac{n^\ell - n^{\ell - 1}}{\tau_\ell} - r^\ell n^\ell + \Phi^\ell(n^\ell)n^\ell -
\nabla \cdot (g^\ell \nabla n^\ell) + n^\ell \mathbb{C}^\ell(N^\ell)$ on $B_{i,\nu}^k$. -/
noncomputable def coupledMicroDiscretePDELHS {s d : ℕ} (i : Fin s)
    (B : Fin s → Set (EuclideanSpace ℝ (Fin d)))
    (τ : ℕ → ℝ)
    (r b : EuclideanSpace ℝ (Fin d) → ℕ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℕ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (D : SpeciesState d → EuclideanSpace ℝ (Fin d) → ℝ)
    (N_l : EcosystemState s d) (n : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (l : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n l x - n (l - 1) x) / τ l - r x l * n l x +
    plmInteractionTerm (fun y _ ↦ b y l) (fun x' y' _ ↦ α x' y' l) (B i)
      (fun y _ ↦ n l y) x 0 -
    spatialDiv (fun y ↦ matVec (g y l) (spatialGrad (n l) y)) x +
    n l x * microCoupling i B (fun x' y' ↦ α x' y' l) D N_l x

/-- Definitional formula for `coupledMicroDiscretePDELHS`. -/
theorem coupledMicroDiscretePDELHS_def {s d : ℕ} (i : Fin s)
    (B : Fin s → Set (EuclideanSpace ℝ (Fin d)))
    (τ : ℕ → ℝ)
    (r b : EuclideanSpace ℝ (Fin d) → ℕ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℕ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (D : SpeciesState d → EuclideanSpace ℝ (Fin d) → ℝ)
    (N_l : EcosystemState s d) (n : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (l : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    coupledMicroDiscretePDELHS i B τ r b α g D N_l n l x =
      (n l x - n (l - 1) x) / τ l - r x l * n l x +
        plmInteractionTerm (fun y _ ↦ b y l) (fun x' y' _ ↦ α x' y' l) (B i)
          (fun y _ ↦ n l y) x 0 -
        spatialDiv (fun y ↦ matVec (g y l) (spatialGrad (n l) y)) x +
        n l x * microCoupling i B (fun x' y' ↦ α x' y' l) D N_l x := by rfl

/-- Coupled macro-scale ODE right-hand side $\mathcal{N}(N^\ell) + \mathbb{D}^\ell(n^\ell)N^\ell$
governing the remaining $s - 1$ macro-scale species during a speciation event of species $i$. -/
noncomputable def coupledMacroODERHS {s d : ℕ} (i : Fin s)
    (B_i : Set (EuclideanSpace ℝ (Fin d)))
    (C : EcosystemState s d → SLMCoeffJets s d)
    (F : Fin s → SpeciesSource d)
    (N_l : EcosystemState s d) (n_l : EuclideanSpace ℝ (Fin d) → ℝ)
    (N_hat_i : SpeciesState d) :
    EcosystemState s d :=
  fun j ↦ slmVectorField (C N_l) F N_l j + macroCouplingAction i B_i C N_l n_l N_hat_i j

/-- Definitional formula for `coupledMacroODERHS`. -/
theorem coupledMacroODERHS_def {s d : ℕ} (i : Fin s)
    (B_i : Set (EuclideanSpace ℝ (Fin d)))
    (C : EcosystemState s d → SLMCoeffJets s d)
    (F : Fin s → SpeciesSource d)
    (N_l : EcosystemState s d) (n_l : EuclideanSpace ℝ (Fin d) → ℝ)
    (N_hat_i : SpeciesState d) (j : Fin s) :
    coupledMacroODERHS i B_i C F N_l n_l N_hat_i j =
      slmVectorField (C N_l) F N_l j + macroCouplingAction i B_i C N_l n_l N_hat_i j := by rfl

/-- Discrete-time coupled micro-macro multi-scale solution predicate during a speciation event of
species $i$ starting at time step $k \ge 1$ (eqs. 5.2a–5.6):
* $s, d, m \ge 1$, time step sizes $\tau_\ell > 0$, density regions $B_{j,\nu}^\ell \subseteq
  \Omega$ with $B_{i,\nu}^k$ open,
* cone, homogeneous Dirichlet boundary condition, $C^2$/flux-$C^1$ regularity, and integrability
  for $n^\ell$ on $B_{i,\nu}^k$ and for the coupling integrals on $B_{j,\nu}^\ell$ ($\ell > k$),
* non-negative abundances and positive-definite covariances for $j \ne i$,
* discrete-time micro-scale equation in $B_{i,\nu}^k$, $m$-species virtual compression
  $\hat{N}^\ell \in \mathcal{C}_{B_{i,\nu}^k}^m(n^\ell)$, 1-species compression
  $\hat{N}_{\mathrm{macro}}^\ell \in \mathcal{C}_{B_{i,\nu}^k}^1(n^\ell)$ used in
  $\mathbb{D}^\ell$, and discrete-time macro-scale equation for $j \ne i$ while $N^\ell_i = 0$.
-/
structure IsCoupledMultiScaleSolution {s d m : ℕ} (i : Fin s) (k : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (B : ℕ → Fin s → Set (EuclideanSpace ℝ (Fin d)))
    (τ : ℕ → ℝ)
    (r b : EuclideanSpace ℝ (Fin d) → ℕ → ℝ)
    (α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℕ → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℕ → ℝ)
    (C : ℕ → EcosystemState s d → SLMCoeffJets s d)
    (F : ℕ → Fin s → SpeciesSource d)
    (D : SpeciesState d → EuclideanSpace ℝ (Fin d) → ℝ)
    (N_k : EcosystemState s d)
    (n : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (N : ℕ → EcosystemState s d)
    (N_hat : ℕ → Fin m → SpeciesState d)
    (N_hat_macro : ℕ → SpeciesState d) : Prop where
  /-- Number of species is positive ($s \ge 1$). -/
  s_pos : 0 < s
  /-- Trait space dimension is positive ($d \ge 1$). -/
  d_pos : 0 < d
  /-- Number of virtual child species is positive ($m \ge 1$). -/
  m_pos : 0 < m
  /-- Speciation detection step index satisfies $k \ge 1$. -/
  k_pos : 0 < k
  /-- Every discrete time increment $\tau_\ell$ is strictly positive. -/
  τ_pos : ∀ l : ℕ, 0 < τ l
  /-- Every species density region $B_{j,\nu}^\ell$ is contained in $\Omega$. -/
  B_sub : ∀ l : ℕ, ∀ j : Fin s, B l j ⊆ Ω
  /-- Local micro-scale domain $B_{i,\nu}^k$ is open. -/
  B_open_k : IsOpen (B k i)
  /-- Positive-cone constraint $n^\ell \ge 0$ on $B_{i,\nu}^k$ for $\ell > k$. -/
  micro_nonneg : ∀ l : ℕ, k < l → ∀ x ∈ B k i, 0 ≤ n l x
  /-- Homogeneous Dirichlet boundary condition $n^\ell = 0$ on $\partial B_{i,\nu}^k$. -/
  micro_boundary_eq : ∀ l : ℕ, k < l → ∀ x ∈ frontier (B k i), n l x = 0
  /-- Spatial $C^2$ regularity of $n^\ell$ on $B_{i,\nu}^k$ for $\ell > k$. -/
  micro_contDiffOn : ∀ l : ℕ, k < l → ContDiffOn ℝ 2 (n l) (B k i)
  /-- Flux $C^1$ regularity of $g^\ell \nabla n^\ell$ on $B_{i,\nu}^k$ for $\ell > k$. -/
  micro_flux_contDiffOn : ∀ l : ℕ, k < l →
    ContDiffOn ℝ 1 (fun y ↦ matVec (g y l) (spatialGrad (n l) y)) (B k i)
  /-- Spatial integrability of $n^\ell$ on $B_{i,\nu}^k$ for $\ell > k$. -/
  micro_integrable : ∀ l : ℕ, k < l → IntegrableOn (n l) (B k i) volume
  /-- Spatial integrability of $\alpha^\ell(x, \cdot) n^\ell(\cdot)$ on $B_{i,\nu}^k$. -/
  micro_integrable_alpha : ∀ l : ℕ, k < l → ∀ x ∈ B k i,
    IntegrableOn (fun y ↦ α x y l * n l y) (B k i) volume
  /-- Spatial integrability of the macro-to-micro coupling integrands on $B_{j,\nu}^\ell$. -/
  micro_coupling_integrable : ∀ l : ℕ, k < l → ∀ j : Fin s, j ≠ i → ∀ x ∈ B k i,
    IntegrableOn (fun y ↦ α x y l * D (N l j) y) (B l j) volume
  /-- Non-negativity of macro-scale species abundances for $\ell > k$. -/
  macro_nonneg : ∀ l : ℕ, k < l → ∀ j : Fin s, 0 ≤ (N l j).abundance
  /-- Positive definiteness of macro-scale trait covariance matrices for $j \ne i$. -/
  macro_cov_posDef : ∀ l : ℕ, k < l → ∀ j : Fin s, j ≠ i → (N l j).covariance.PosDef
  /-- Discrete-time coupled micro-scale PLM equation on $B_{i,\nu}^k$ for $\ell > k$. -/
  micro_pde_eq : ∀ l : ℕ, k < l → ∀ x ∈ B k i,
    coupledMicroDiscretePDELHS i (fun j ↦ if j = i then B k i else B l j)
      τ r b α g D (N l) n l x = f x l
  /-- Micro-scale initialization $n^k = \mathcal{D}N_i^k$ on $B_{i,\nu}^k$. -/
  micro_init_eq : ∀ x ∈ B k i, n k x = D (N_k i) x
  /-- General $m$-species least-squares compression
  $\hat{N}^\ell \in \mathcal{C}_{B_{i,\nu}^k}^m(n^\ell)$ for $\ell > k$. -/
  micro_compression : ∀ l : ℕ, k < l →
    IsCompressionMinimizer (B k i) D (n l) (N_hat l)
  /-- 1-species least-squares compression
  $\hat{N}_{\mathrm{macro}}^\ell \in \mathcal{C}_{B_{i,\nu}^k}^1(n^\ell)$ used in
  $\mathbb{D}^\ell$. -/
  macro_compression : ∀ l : ℕ, k < l →
    IsCompressionMinimizer (B k i) D (n l) (fun _ : Fin 1 ↦ N_hat_macro l)
  /-- Discrete-time coupled macro-scale SLM equation for $j \ne i$ and $\ell > k$. -/
  macro_ode_eq : ∀ l : ℕ, k < l → ∀ j : Fin s, j ≠ i →
    (τ l)⁻¹ • (N l j - N (l - 1) j) =
      coupledMacroODERHS i (B k i) (C l) (F l) (N l) (n l) (N_hat_macro l) j
  /-- Delegated species $i$ remains zero at the macro scale for $\ell > k$. -/
  macro_delegated : ∀ l : ℕ, k < l → N l i = 0
  /-- Macro-scale initialization $N^k = (N_1^k, \dots, N_{i-1}^k, 0, N_{i+1}^k, \dots,
  N_s^k)$. -/
  macro_init_eq : N k = delegateSpeciesToMicro i N_k

/-- Separation criterion (Section 5.3, `M140522R.tex` line 618): the speciation event is complete
once pairwise distances between the mean trait coordinates of the $m$ virtual species exceed a
specified tolerance $\mathrm{tol}$. -/
def IsSpeciationSeparated {m d : ℕ} (tol : ℝ) (M : Fin m → SpeciesState d) : Prop :=
  ∀ a b : Fin m, a ≠ b → tol < dist (M a).meanTrait (M b).meanTrait

/-- Characterization of `IsSpeciationSeparated`. -/
theorem isSpeciationSeparated_iff {m d : ℕ} (tol : ℝ) (M : Fin m → SpeciesState d) :
    IsSpeciationSeparated tol M ↔
      ∀ a b : Fin m, a ≠ b → tol < dist (M a).meanTrait (M b).meanTrait := by exact Iff.rfl

/-- Post-speciation recombination combining the $s$ remaining macro-scale species with the $m$
compressed child species $\hat{N}^\ell$ (eq. 5.6). -/
def recombineEcosystem {s m d : ℕ} (i : Fin (s + 1))
    (N : EcosystemState (s + 1) d) (N_hat : Fin m → SpeciesState d) :
    Fin s ⊕ Fin m → SpeciesState d :=
  Sum.elim (fun j ↦ N (i.succAbove j)) N_hat

@[simp, grind =]
theorem recombineEcosystem_inl {s m d : ℕ} (i : Fin (s + 1))
    (N : EcosystemState (s + 1) d) (N_hat : Fin m → SpeciesState d) (j : Fin s) :
    recombineEcosystem i N N_hat (Sum.inl j) = N (i.succAbove j) := by rfl

@[simp, grind =]
theorem recombineEcosystem_inr {s m d : ℕ} (i : Fin (s + 1))
    (N : EcosystemState (s + 1) d) (N_hat : Fin m → SpeciesState d) (k : Fin m) :
    recombineEcosystem i N N_hat (Sum.inr k) = N_hat k := by rfl

/-- Total species abundance of the recombined $(s + m)$-species ecosystem plus the removed species
$i$ equals the total pre-speciation abundance plus the sum of abundances of the $m$ compressed
child species. -/
theorem recombineEcosystem_total_abundance {s m d : ℕ} (i : Fin (s + 1))
    (N : EcosystemState (s + 1) d) (N_hat : Fin m → SpeciesState d) :
    (N i).abundance +
      (∑ idx : Fin s ⊕ Fin m, (recombineEcosystem i N N_hat idx).abundance) =
      (∑ j : Fin (s + 1), (N j).abundance) +
        (∑ k : Fin m, (N_hat k).abundance) := by
  rw [Fintype.sum_sum_type, ← add_assoc]
  congr 1
  exact (Fin.sum_univ_succAbove (fun j ↦ (N j).abundance) i).symm

/-- Recombination theorem at stopping step $\ell_{\mathrm{stop}} > k$: given a coupled multi-scale
solution satisfying the separation criterion `IsSpeciationSeparated tol (N_hat l_stop)`, the
recombined $(s + m)$-species state preserves non-negativity and positive definiteness for all
remaining macro species, preserves pairwise separation among all $m$ child species, attains the
$m$-species compression minimum, and conserves total ecosystem abundance exactly. -/
theorem recombineEcosystem_of_coupledMultiScaleSolution {s m d : ℕ}
    (i : Fin (s + 1)) (k l_stop : ℕ) (hk : k < l_stop)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {B : ℕ → Fin (s + 1) → Set (EuclideanSpace ℝ (Fin d))}
    {τ : ℕ → ℝ}
    {r b : EuclideanSpace ℝ (Fin d) → ℕ → ℝ}
    {α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℕ → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℕ → Matrix (Fin d) (Fin d) ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℕ → ℝ}
    {C : ℕ → EcosystemState (s + 1) d → SLMCoeffJets (s + 1) d}
    {F : ℕ → Fin (s + 1) → SpeciesSource d}
    {D : SpeciesState d → EuclideanSpace ℝ (Fin d) → ℝ}
    {N_k : EcosystemState (s + 1) d}
    {n : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {N : ℕ → EcosystemState (s + 1) d}
    {N_hat : ℕ → Fin m → SpeciesState d}
    {N_hat_macro : ℕ → SpeciesState d}
    (hsol : IsCoupledMultiScaleSolution i k Ω B τ r b α g f C F D N_k n N N_hat N_hat_macro)
    {tol : ℝ} (hsep : IsSpeciationSeparated tol (N_hat l_stop)) :
    let N_post := recombineEcosystem i (N l_stop) (N_hat l_stop)
    (∀ j : Fin s, 0 ≤ (N_post (Sum.inl j)).abundance ∧
        (N_post (Sum.inl j)).covariance.PosDef) ∧
      (∀ a b_idx : Fin m, a ≠ b_idx →
        tol < dist (N_post (Sum.inr a)).meanTrait (N_post (Sum.inr b_idx)).meanTrait) ∧
      IsCompressionMinimizer (B k i) D (n l_stop) (N_hat l_stop) ∧
      (∑ idx : Fin s ⊕ Fin m, (N_post idx).abundance) =
        (∑ j : Fin (s + 1), (N l_stop j).abundance) +
          (∑ k_idx : Fin m, (N_hat l_stop k_idx).abundance) := by
  refine ⟨fun j ↦ ⟨?_, ?_⟩, fun a b_idx hab ↦ ?_, hsol.micro_compression l_stop hk, ?_⟩
  · exact hsol.macro_nonneg l_stop hk (i.succAbove j)
  · exact hsol.macro_cov_posDef l_stop hk (i.succAbove j) (i.succAbove_ne j)
  · exact hsep a b_idx hab
  · have htot := recombineEcosystem_total_abundance i (N l_stop) (N_hat l_stop)
    have hzero : (N l_stop i).abundance = 0 := by
      rw [hsol.macro_delegated l_stop hk, SpeciesState.zero_abundance]
    linarith

private noncomputable def speciationTestD (M : SpeciesState 1)
    (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  M.abundance * (x.ofLp 0 * (2 - x.ofLp 0)) *
    (1 + ((M.meanTrait.ofLp 0 - 1) ^ 2 * (x.ofLp 0 - 1) ^ 2) / (1 + (M.covariance 0 0) ^ 2))

private noncomputable def speciationTestProfile (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  x.ofLp 0 * (2 - x.ofLp 0) * (1 + (1 / 8 : ℝ) * (x.ofLp 0 - 1) ^ 2)

private theorem speciationTestProfile_eq (x : EuclideanSpace ℝ (Fin 1)) :
    speciationTestProfile x =
      1 - (7 / 8 : ℝ) * (x.ofLp 0 - 1) ^ 2 - (1 / 8 : ℝ) * (x.ofLp 0 - 1) ^ 4 := by
  rw [speciationTestProfile]; ring

private theorem contDiff_coord0_sub_one :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0 - 1) :=
  (contDiff_piLp_apply (𝕜 := ℝ) (E := fun _ : Fin 1 ↦ ℝ) 2 (i := 0)).sub contDiff_const

private theorem contDiff_speciationTestProfile : ContDiff ℝ (⊤ : ℕ∞ω) speciationTestProfile := by
  have heq : speciationTestProfile = fun x : EuclideanSpace ℝ (Fin 1) ↦
      1 - (7 / 8 : ℝ) * (x.ofLp 0 - 1) ^ 2 - (1 / 8 : ℝ) * (x.ofLp 0 - 1) ^ 4 :=
    funext speciationTestProfile_eq
  have hp := contDiff_coord0_sub_one
  rw [heq]
  exact (contDiff_const.sub (contDiff_const.mul (hp.pow 2))).sub (contDiff_const.mul (hp.pow 4))

private theorem fderiv_single0_eq {u : EuclideanSpace ℝ (Fin 1) → ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} (hu : DifferentiableAt ℝ u x) {ψ : ℝ → ℝ} {v : ℝ}
    (hψ : ∀ s : ℝ, u (x + s • EuclideanSpace.single 0 (1 : ℝ)) = ψ s)
    (hd : HasDerivAt ψ v 0) :
    fderiv ℝ u x (EuclideanSpace.single 0 (1 : ℝ)) = v := by
  have hφ : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single 0 (1 : ℝ))
      (EuclideanSpace.single 0 (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 0 (1 : ℝ))).const_add x
  have hf : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) := by
    simpa using hu.hasFDerivAt
  have hcomp := hf.comp_hasDerivAt 0 hφ
  rw [show (u ∘ fun s ↦ x + s • EuclideanSpace.single 0 (1 : ℝ)) = ψ from funext hψ] at hcomp
  exact hcomp.unique hd

private theorem spatialGrad_speciationTestProfile (x : EuclideanSpace ℝ (Fin 1)) :
    spatialGrad speciationTestProfile x 0 =
      -(7 / 4 : ℝ) * (x.ofLp 0 - 1) - (1 / 2 : ℝ) * (x.ofLp 0 - 1) ^ 3 := by
  rw [spatialGrad_apply]
  refine fderiv_single0_eq
    (contDiff_speciationTestProfile.differentiable (by simp)).differentiableAt
    (ψ := fun s ↦ 1 - (7 / 8 : ℝ) * (x.ofLp 0 - 1 + s) ^ 2 -
      (1 / 8 : ℝ) * (x.ofLp 0 - 1 + s) ^ 4) (fun s ↦ ?_) ?_
  · rw [speciationTestProfile_eq]
    have hx0 : (x + s • EuclideanSpace.single 0 (1 : ℝ)).ofLp 0 = x.ofLp 0 + s := by
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hx0]; ring
  · have ha : HasDerivAt (fun s : ℝ ↦ x.ofLp 0 - 1 + s) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (x.ofLp 0 - 1)
    have h2 : HasDerivAt (fun s : ℝ ↦ (x.ofLp 0 - 1 + s) ^ 2) (2 * (x.ofLp 0 - 1)) 0 := by
      simp only [sq]; convert ha.mul ha using 1; ring
    have h4 : HasDerivAt (fun s : ℝ ↦ (x.ofLp 0 - 1 + s) ^ 4) (4 * (x.ofLp 0 - 1) ^ 3) 0 := by
      have hpow : (fun s : ℝ ↦ (x.ofLp 0 - 1 + s) ^ 4) =
          fun s ↦ (x.ofLp 0 - 1 + s) ^ 2 * (x.ofLp 0 - 1 + s) ^ 2 := by ext s; ring
      rw [hpow]; convert h2.mul h2 using 1; ring
    convert ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (h2.const_mul (7 / 8 : ℝ))).sub
      (h4.const_mul (1 / 8 : ℝ)) using 1
    ring

private theorem spatialDiv_matVec_one_speciationTestProfile (x : EuclideanSpace ℝ (Fin 1)) :
    spatialDiv (fun y ↦ matVec (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (spatialGrad speciationTestProfile y)) x =
      -(7 / 4 : ℝ) - (3 / 2 : ℝ) * (x.ofLp 0 - 1) ^ 2 := by
  rw [spatialDiv_def, Fin.sum_univ_one]
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦
    -(7 / 4 : ℝ) * (y.ofLp 0 - 1) - (1 / 2 : ℝ) * (y.ofLp 0 - 1) ^ 3
  have hF_eq : (fun y ↦ (matVec (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (spatialGrad speciationTestProfile y)).ofLp 0) = F := by
    ext y; rw [one_matVec, spatialGrad_speciationTestProfile]
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞ω) F := by
    have hp := contDiff_coord0_sub_one
    exact (contDiff_const.mul hp).sub (contDiff_const.mul (hp.pow 3))
  rw [hF_eq]
  refine fderiv_single0_eq (hF_cd.differentiable (by simp)).differentiableAt
    (ψ := fun s ↦ -(7 / 4 : ℝ) * (x.ofLp 0 - 1 + s) - (1 / 2 : ℝ) * (x.ofLp 0 - 1 + s) ^ 3)
    (fun s ↦ ?_) ?_
  · have hx0 : (x + s • EuclideanSpace.single 0 (1 : ℝ)).ofLp 0 = x.ofLp 0 + s := by
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [F, hx0]; ring
  · have ha : HasDerivAt (fun s : ℝ ↦ x.ofLp 0 - 1 + s) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (x.ofLp 0 - 1)
    have h2 : HasDerivAt (fun s : ℝ ↦ (x.ofLp 0 - 1 + s) ^ 2) (2 * (x.ofLp 0 - 1)) 0 := by
      simp only [sq]; convert ha.mul ha using 1; ring
    have h3 : HasDerivAt (fun s : ℝ ↦ (x.ofLp 0 - 1 + s) ^ 3) (3 * (x.ofLp 0 - 1) ^ 2) 0 := by
      have hpow : (fun s : ℝ ↦ (x.ofLp 0 - 1 + s) ^ 3) =
          fun s ↦ (x.ofLp 0 - 1 + s) * (x.ofLp 0 - 1 + s) ^ 2 := by ext s; ring
      rw [hpow]; convert ha.mul h2 using 1; ring
    convert (ha.const_mul (-(7 / 4 : ℝ))).sub (h3.const_mul (1 / 2 : ℝ)) using 1
    ring

/-- Non-trivial inhabited witness for `IsCoupledMultiScaleSolution` with $s = 2$, $d = 1$,
$m = 2$, strictly positive smooth $n^\ell$ on $(0, 2) \subset (0, 3)$, nonzero macro species
$N_1^\ell$ with positive-definite covariance, exact 1-species and 2-species compression minimizers,
and satisfaction of `IsSpeciationSeparated` at $\ell_{\mathrm{stop}} = 2$. -/
theorem exists_nonTrivial_coupledMultiScaleSolution :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 1))) (B : ℕ → Fin 2 → Set (EuclideanSpace ℝ (Fin 1)))
      (τ : ℕ → ℝ) (r b : EuclideanSpace ℝ (Fin 1) → ℕ → ℝ)
      (α : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℕ → ℝ)
      (g : EuclideanSpace ℝ (Fin 1) → ℕ → Matrix (Fin 1) (Fin 1) ℝ)
      (f : EuclideanSpace ℝ (Fin 1) → ℕ → ℝ) (C : ℕ → EcosystemState 2 1 → SLMCoeffJets 2 1)
      (F : ℕ → Fin 2 → SpeciesSource 1) (D : SpeciesState 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (N_k : EcosystemState 2 1) (n : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (N : ℕ → EcosystemState 2 1) (N_hat : ℕ → Fin 2 → SpeciesState 1)
      (N_hat_macro : ℕ → SpeciesState 1),
      IsCoupledMultiScaleSolution (0 : Fin 2) 1 Ω B τ r b α g f C F D N_k n N N_hat
        N_hat_macro ∧
      IsSpeciationSeparated (1 / 2 : ℝ) (N_hat 2) ∧
      (∀ l : ℕ, 1 < l → ∀ x ∈ B 1 0, 0 < n l x) ∧
      (∀ l : ℕ, 1 < l → 0 < (N l 1).abundance) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) :=
    (FiniteElement.openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ 3) : _)
  let B0 : Set (EuclideanSpace ℝ (Fin 1)) :=
    (FiniteElement.openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ 2) : _)
  let B1 : Set (EuclideanSpace ℝ (Fin 1)) :=
    (FiniteElement.openBox (fun _ : Fin 1 ↦ (2 : ℝ)) (fun _ : Fin 1 ↦ 3) : _)
  let B : ℕ → Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ j ↦ if j = 0 then B0 else B1
  let τ : ℕ → ℝ := fun _ ↦ 1
  let r : EuclideanSpace ℝ (Fin 1) → ℕ → ℝ := fun _ _ ↦ 0
  let b : EuclideanSpace ℝ (Fin 1) → ℕ → ℝ := fun _ _ ↦ 0
  let α : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℕ → ℝ := fun _ _ _ ↦ 0
  let g : EuclideanSpace ℝ (Fin 1) → ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
  let f : EuclideanSpace ℝ (Fin 1) → ℕ → ℝ :=
    fun x _ ↦ (7 / 4 : ℝ) + (3 / 2 : ℝ) * (x.ofLp 0 - 1) ^ 2
  let C : ℕ → EcosystemState 2 1 → SLMCoeffJets 2 1 := fun l N_st ↦
    SLMCoeffJets.ofFunctions (fun x _ ↦ r x l) (fun x _ ↦ b x l) (fun x y _ ↦ α x y l)
      (fun x _ ↦ g x l) 0 N_st
  let F : ℕ → Fin 2 → SpeciesSource 1 := fun _ _ ↦ 0
  let x_half : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  let x_three_half : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (3 / 2 : ℝ))
  let x_five_half : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (5 / 2 : ℝ))
  let N_k : EcosystemState 2 1 := fun j ↦
    if j = 0 then ⟨1, x_half, 1⟩
    else ⟨1, x_five_half, (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)⟩
  let n : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ speciationTestProfile x
  let N : ℕ → EcosystemState 2 1 := fun l j ↦
    if j = 0 then 0 else ⟨1, x_five_half, (1 + 2 * (l : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)⟩
  let N_hat : ℕ → Fin 2 → SpeciesState 1 := fun _ a ↦
    if a = 0 then ⟨1 / 2, x_half, 1⟩ else ⟨1 / 2, x_three_half, 1⟩
  let N_hat_macro : ℕ → SpeciesState 1 := fun _ ↦ ⟨1, x_half, 1⟩
  have hH0 : ∀ x : EuclideanSpace ℝ (Fin 1),
      spatialHessian (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) x = 0 := fun x ↦ by
    ext c d_idx; simp [spatialHessian_apply]
  have hD_macro : ∀ x : EuclideanSpace ℝ (Fin 1),
      speciationTestD ⟨1, x_half, 1⟩ x = speciationTestProfile x := fun x ↦ by
    simp only [speciationTestD, speciationTestProfile, x_half]
    change 1 * (x.ofLp 0 * (2 - x.ofLp 0)) *
      (1 + ((1 / 2 - 1 : ℝ) ^ 2 * (x.ofLp 0 - 1) ^ 2) / (1 + (1 : ℝ) ^ 2)) = _
    ring
  have hD_child : ∀ x : EuclideanSpace ℝ (Fin 1),
      speciationTestD ⟨1 / 2, x_half, 1⟩ x + speciationTestD ⟨1 / 2, x_three_half, 1⟩ x =
        speciationTestProfile x := fun x ↦ by
    simp only [speciationTestD, speciationTestProfile, x_half, x_three_half]
    change (1 / 2 : ℝ) * (x.ofLp 0 * (2 - x.ofLp 0)) *
        (1 + ((1 / 2 - 1 : ℝ) ^ 2 * (x.ofLp 0 - 1) ^ 2) / (1 + (1 : ℝ) ^ 2)) +
      (1 / 2 : ℝ) * (x.ofLp 0 * (2 - x.ofLp 0)) *
        (1 + ((3 / 2 - 1 : ℝ) ^ 2 * (x.ofLp 0 - 1) ^ 2) / (1 + (1 : ℝ) ^ 2)) = _
    ring
  have hB0_open : IsOpen B0 := (FiniteElement.openBox _ _).isOpen
  have hB0_compact : IsCompact (closure B0) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (FiniteElement.isBounded_openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ 2)).closure
  refine ⟨Ω, B, τ, r, b, α, g, f, C, F, speciationTestD, N_k, n, N, N_hat, N_hat_macro,
    ?_, ?_, ?_, ?_⟩
  · refine
      { s_pos := by norm_num, d_pos := by norm_num, m_pos := by norm_num, k_pos := by norm_num
        τ_pos := fun _ ↦ by norm_num
        B_sub := fun _ j x hx ↦ by
          fin_cases j
          · change x ∈ B0 at hx
            exact FiniteElement.mem_openBox_iff.mpr fun a ↦
              ⟨(FiniteElement.mem_openBox_iff.mp hx a).1,
               by linarith [(FiniteElement.mem_openBox_iff.mp hx a).2]⟩
          · change x ∈ B1 at hx
            exact FiniteElement.mem_openBox_iff.mpr fun a ↦
              ⟨by linarith [(FiniteElement.mem_openBox_iff.mp hx a).1],
               (FiniteElement.mem_openBox_iff.mp hx a).2⟩
        B_open_k := by simpa [B] using hB0_open
        micro_nonneg := fun _ _ x hx ↦ by
          change x ∈ B0 at hx
          have hx0 := FiniteElement.mem_openBox_iff.mp hx 0
          exact (mul_pos (mul_pos hx0.1 (sub_pos.mpr hx0.2)) (by positivity)).le
        micro_boundary_eq := fun _ _ x hx ↦ by
          let K : Set (EuclideanSpace ℝ (Fin 1)) := {y | 0 ≤ y.ofLp 0 ∧ y.ofLp 0 ≤ 2}
          have hK_closed : IsClosed K := by
            rw [show K = (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0) ⁻¹' Set.Icc 0 2 from
              by ext y; simp [K, Set.mem_Icc]]
            exact isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
          have hB0_sub : B0 ⊆ K := fun y hy ↦
            ⟨(FiniteElement.mem_openBox_iff.mp hy 0).1.le,
             (FiniteElement.mem_openBox_iff.mp hy 0).2.le⟩
          change x ∈ frontier B0 at hx
          have hxK : x ∈ K := hK_closed.closure_subset_iff.mpr hB0_sub (frontier_subset_closure hx)
          have hx_not : x ∉ B0 := (disjoint_frontier_iff_isOpen.mpr hB0_open).notMem_of_mem_left hx
          have hx_bd : x.ofLp 0 = 0 ∨ x.ofLp 0 = 2 := by
            by_contra hnone; push Not at hnone
            exact hx_not (FiniteElement.mem_openBox_iff.mpr fun j ↦ by
              fin_cases j; exact ⟨lt_of_le_of_ne hxK.1 (Ne.symm hnone.1),
                lt_of_le_of_ne hxK.2 hnone.2⟩)
          change speciationTestProfile x = 0
          rcases hx_bd with h0 | h0 <;> simp [speciationTestProfile, h0]
        micro_contDiffOn := fun _ _ ↦ contDiff_speciationTestProfile.of_le (by simp) |>.contDiffOn
        micro_flux_contDiffOn := fun _ _ ↦ by
          have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦
              matVec (1 : Matrix (Fin 1) (Fin 1) ℝ) (spatialGrad speciationTestProfile y)) =
              fun y ↦ (-(7 / 4 : ℝ) * (y.ofLp 0 - 1) - (1 / 2 : ℝ) * (y.ofLp 0 - 1) ^ 3) •
                EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
            ext y j; fin_cases j
            change (matVec 1 (spatialGrad speciationTestProfile y)) 0 = _
            rw [one_matVec, spatialGrad_speciationTestProfile]; simp [PiLp.smul_apply]
          change ContDiffOn ℝ 1
            (fun y ↦ matVec (1 : Matrix (Fin 1) (Fin 1) ℝ)
              (spatialGrad speciationTestProfile y)) (B 1 0)
          rw [heq]
          have hp := contDiff_coord0_sub_one
          exact (((contDiff_const.mul hp).sub (contDiff_const.mul (hp.pow 3))).smul
            contDiff_const).of_le (by simp) |>.contDiffOn
        micro_integrable := fun _ _ ↦
          contDiff_speciationTestProfile.continuous.continuousOn.integrableOn_compact
            hB0_compact |>.mono_set subset_closure
        micro_integrable_alpha := fun _ _ _ _ ↦ by simp only [α, zero_mul]; exact integrableOn_zero
        micro_coupling_integrable := fun _ _ _ _ _ _ ↦ by
          simp only [α, zero_mul]; exact integrableOn_zero
        macro_nonneg := fun _ _ j ↦ by fin_cases j <;> simp [N]
        macro_cov_posDef := fun l hl j hj ↦ by
          fin_cases j
          · exact absurd rfl hj
          · change ((1 + 2 * (l : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef
            exact Matrix.PosDef.one.smul (by positivity)
        micro_pde_eq := fun l _ x _ ↦ by
          rw [coupledMicroDiscretePDELHS_def, plmInteractionTerm_def, microCoupling_def]
          simp only [n, sub_self, zero_div, r, b, α, g, zero_mul, mul_zero, add_zero,
            integral_zero, Finset.sum_const_zero]
          change 0 - spatialDiv (fun y ↦ matVec 1 (spatialGrad speciationTestProfile y)) x = f x l
          rw [spatialDiv_matVec_one_speciationTestProfile]; dsimp only [f]; ring
        micro_init_eq := fun x _ ↦ (hD_macro x).symm
        micro_compression := fun _ _ ↦
          isCompressionMinimizer_of_exact _ _ _ _ hB0_open.measurableSet fun x _ ↦ by
            rw [Fin.sum_univ_two]; exact (hD_child x).symm
        macro_compression := fun _ _ ↦
          isCompressionMinimizer_of_exact _ _ _ _ hB0_open.measurableSet fun x _ ↦ by
            rw [Finset.univ_unique, Finset.sum_singleton]; exact (hD_macro x).symm
        macro_ode_eq := fun l hl j hj ↦ by
          fin_cases j
          · exact absurd rfl hj
          · have hcast : (l : ℝ) - ((l - 1 : ℕ) : ℝ) = 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]; ring
            refine SpeciesState.ext ?_ ?_ ?_
            · simp [N, τ, coupledMacroODERHS_def, macroCouplingAction_def, macroCoupling_def,
                slmVectorField_apply, slmAbundanceRHS_def, slmGrowthCoeff_def,
                slmLimitationCoeff_def, slmInteractionCoeff_def, C, r, b, α, F, hH0]
            · ext a; obtain rfl : a = 0 := Subsingleton.elim _ _
              simp [N, τ, coupledMacroODERHS_def, macroCouplingAction_def, macroCoupling_def,
                slmVectorField_apply, slmTraitRHS_def, C, r, b, α, F]
            · ext a b_idx
              obtain rfl : a = 0 := Subsingleton.elim _ _
              obtain rfl : b_idx = 0 := Subsingleton.elim _ _
              have hrhs : (coupledMacroODERHS 0 (B 1 0) (C l) (F l) (N l) (n l)
                  (N_hat_macro l) 1).covariance 0 0 = 2 := by
                rw [coupledMacroODERHS_def, SpeciesState.add_covariance, slmVectorField_apply,
                  slmSpeciesRHS_covariance, slmCovRHS_def]
                simp [slmCovV0_def, slmCovV1_def, slmCovV2_def, macroCouplingAction_def,
                  macroCoupling_def, C, r, g, b, α, F, hH0]
              have hlhs : ((τ l)⁻¹ • (N l 1 - N (l - 1) 1)).covariance 0 0 = 2 := by
                simp only [τ, inv_one, one_smul, SpeciesState.sub_covariance, N, one_ne_zero,
                  ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq]
                linear_combination 2 * hcast
              exact hlhs.trans hrhs.symm
        macro_delegated := fun _ _ ↦ rfl
        macro_init_eq := by funext j; fin_cases j <;> simp [N, N_k]; norm_num }
  · intro a b_idx hab
    have hdist1 : dist x_half x_three_half = 1 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]; simp [x_half, x_three_half, Real.dist_eq]
      norm_num
    fin_cases a <;> fin_cases b_idx
    · exact absurd rfl hab
    · change (1 / 2 : ℝ) < dist x_half x_three_half; rw [hdist1]; norm_num
    · change (1 / 2 : ℝ) < dist x_three_half x_half; rw [dist_comm, hdist1]; norm_num
    · exact absurd rfl hab
  · intro l _ x hx
    change x ∈ B0 at hx
    have hx0 := FiniteElement.mem_openBox_iff.mp hx 0
    exact mul_pos (mul_pos hx0.1 (sub_pos.mpr hx0.2)) (by positivity)
  · intro _ _; simp [N]

end Papers.arxiv_2102_04746
