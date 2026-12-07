module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew E. Levine and Andrew M. Stuart, "A Framework for Machine Learning of Model Error in
Dynamical Systems", arXiv:2107.06658 (v3), https://arxiv.org/abs/2107.06658. Original paper
copyright (c) 2021 Matthew E. Levine and Andrew M. Stuart, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Multiscale ODEs and Continuous-Time RNN Definitions (`arXiv:2107.06658`)

Dynamical systems, non-Markovian ODE approximations, and linear-coupling recurrent neural network
definitions for Matthew E. Levine and Andrew M. Stuart, *A Framework for Machine Learning of Model
Error in Dynamical Systems* (`arXiv:2107.06658v3`):

1. **Coupled multiscale ODEs and general augmented ODE models** (Sections 2.3, 4.3, and 5.3.1):
   `coupledRHS`, `coupledSol`, `generalAugmentedRHS`, `generalAugmentedSol`, global Lipschitz
   bounds, `HasBallBound` (`\label{A3gen}`, `\label{A3}`), and `IsUniformApproximatorOn`
   (`\label{Aapprox}`).
2. **Linear-coupling continuous-time RNNs and invariant-manifold system** (Section 5.3.2):
   `IsBoundedMonotoneC1` (`\label{Asigma}`), `entrywiseActivation`, `LinearCouplingRNN`
   (`\label{eq:hybridRNN_cont}`), `errorTimeDerivField` (`\label{eq:hdag}`), and
   `augmentedInvariantRHS` (`\label{eq:fgmdag2}`).

All declarations live in `namespace Papers.arxiv_2107_06658` on canonical Euclidean spaces
`EuclideanSpace ℝ (Fin d)` and `ODE.globalSolution`.

## Main declarations

* `Papers.arxiv_2107_06658.coupledRHS`, `Papers.arxiv_2107_06658.coupledSol`:
  coupled observed–hidden multiscale system \eqref{eq:fgmdag}.
* `Papers.arxiv_2107_06658.generalAugmentedRHS`,
  `Papers.arxiv_2107_06658.generalAugmentedSol`: memory-augmented ODE \eqref{eq:ml_cont_mem}.
* `Papers.arxiv_2107_06658.HasBallBound`,
  `Papers.arxiv_2107_06658.IsUniformApproximatorOn`: Assumptions 4/9 and 6.
* `Papers.arxiv_2107_06658.IsBoundedMonotoneC1`,
  `Papers.arxiv_2107_06658.entrywiseActivation`,
  `Papers.arxiv_2107_06658.LinearCouplingRNN`,
  `Papers.arxiv_2107_06658.LinearCouplingRNN.rhs`,
  `Papers.arxiv_2107_06658.LinearCouplingRNN.sol`: activation class (`Asigma`) and hybrid RNN.
* `Papers.arxiv_2107_06658.errorTimeDerivField`,
  `Papers.arxiv_2107_06658.augmentedInvariantRHS`: derived `h†` vector field and system
  \eqref{eq:fgmdag2}.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.06658v3`):
* Section 2.3 (`\label{eq:fgmdag}`): `coupledRHS`, `coupledSol`.
* Section 4.3 (`\label{eq:ml_cont_mem}`) & Section 5.3.1 (`\label{A3gen}`, `\label{Aapprox}`):
  `generalAugmentedRHS`, `generalAugmentedSol`, `HasBallBound`, `IsUniformApproximatorOn`.
* Section 5.3.2 (`\label{eq:hybridRNN_cont}`, `\label{Asigma}`, `\label{A3}`, `\label{eq:hdag}`,
  `\label{eq:fgmdag2}`): `IsBoundedMonotoneC1`, `entrywiseActivation`, `LinearCouplingRNN`,
  `errorTimeDerivField`, `augmentedInvariantRHS`.
-/

@[expose] public section

noncomputable section

open Set WithLp
open scoped NNReal

namespace Papers.arxiv_2107_06658

/-! ### 1. Coupled Multiscale ODEs and General Augmented ODE Models (Sections 2.3 & 5.3.1) -/

section MultiscaleODE

variable {dx dy dr : ℕ}

/-- Coupled observed–hidden vector field `(x, y) ↦ (f₀(x) + m†(x, y), ε⁻¹ • g†(x, y))`
from equation (2.8) (`\label{eq:fgmdag}`). -/
def coupledRHS (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (mDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dx))
    (gDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dy))
    (ε : ℝ) (p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) :=
  (f₀ p.1 + mDag p, ε⁻¹ • gDag p)

/-- Definitional unfolding of `coupledRHS`. -/
theorem coupledRHS_def (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (mDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dx))
    (gDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dy))
    (ε : ℝ) (p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    coupledRHS f₀ mDag gDag ε p = (f₀ p.1 + mDag p, ε⁻¹ • gDag p) :=
  rfl

@[simp, grind =]
theorem coupledRHS_fst (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (mDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dx))
    (gDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dy))
    (ε : ℝ) (p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    (coupledRHS f₀ mDag gDag ε p).1 = f₀ p.1 + mDag p :=
  rfl

@[simp, grind =]
theorem coupledRHS_snd (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (mDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dx))
    (gDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dy))
    (ε : ℝ) (p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    (coupledRHS f₀ mDag gDag ε p).2 = ε⁻¹ • gDag p :=
  rfl

/-- Lipschitz continuity of `coupledRHS` when `f₀`, `m†`, and `g†` are globally Lipschitz. -/
theorem lipschitzWith_coupledRHS
    {f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {mDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dx)}
    {gDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dy)}
    {Lf₀ Lm Lg : ℝ≥0} (hf₀ : LipschitzWith Lf₀ f₀) (hm : LipschitzWith Lm mDag)
    (hg : LipschitzWith Lg gDag) (ε : ℝ) :
    LipschitzWith (max (Lf₀ + Lm) (‖ε⁻¹‖₊ * Lg)) (coupledRHS f₀ mDag gDag ε) := by
  have hfst : LipschitzWith 1 (Prod.fst : EuclideanSpace ℝ (Fin dx) ×
      EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dx)) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by simp [Prod.dist_eq]
  have h1 : LipschitzWith (Lf₀ + Lm) (fun p : EuclideanSpace ℝ (Fin dx) ×
      EuclideanSpace ℝ (Fin dy) ↦ f₀ p.1 + mDag p) := by
    simpa [mul_one] using (hf₀.comp hfst).add hm
  have h2 : LipschitzWith (‖ε⁻¹‖₊ * Lg) (fun p : EuclideanSpace ℝ (Fin dx) ×
      EuclideanSpace ℝ (Fin dy) ↦ ε⁻¹ • gDag p) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [dist_smul₀, NNReal.coe_mul, coe_nnNorm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hg.dist_le_mul a b) (norm_nonneg _)
  exact h1.prodMk h2

/-- Global solution `(x(t), y(t))` of the coupled system `\label{eq:fgmdag}` with scale separation
`ε = 1` via `ODE.globalSolution`. -/
def coupledSol (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (mDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dx))
    (gDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dy))
    {K : ℝ≥0} (hLip : LipschitzWith K (coupledRHS f₀ mDag gDag 1))
    (z₀ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    ℝ → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) :=
  ODE.globalSolution (coupledRHS f₀ mDag gDag 1) hLip z₀

/-- Definitional unfolding of `coupledSol`. -/
theorem coupledSol_def (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (mDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dx))
    (gDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dy))
    {K : ℝ≥0} (hLip : LipschitzWith K (coupledRHS f₀ mDag gDag 1))
    (z₀ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    coupledSol f₀ mDag gDag hLip z₀ = ODE.globalSolution (coupledRHS f₀ mDag gDag 1) hLip z₀ :=
  rfl

@[simp, grind =]
theorem coupledSol_zero (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (mDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dx))
    (gDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dy))
    {K : ℝ≥0} (hLip : LipschitzWith K (coupledRHS f₀ mDag gDag 1))
    (z₀ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    coupledSol f₀ mDag gDag hLip z₀ 0 = z₀ :=
  ODE.globalSolution_zero _ hLip z₀

/-- The general augmented ODE right-hand side `(x, r) ↦ (f₀(x) + f₁(x, r), f₂(x, r))`
from equation (4.3) (`\label{eq:ml_cont_mem}`). -/
def generalAugmentedRHS (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (f₁ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) → EuclideanSpace ℝ (Fin dx))
    (f₂ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) → EuclideanSpace ℝ (Fin dr))
    (p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr)) :
    EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) :=
  (f₀ p.1 + f₁ p, f₂ p)

/-- Definitional unfolding of `generalAugmentedRHS`. -/
theorem generalAugmentedRHS_def (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (f₁ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) → EuclideanSpace ℝ (Fin dx))
    (f₂ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) → EuclideanSpace ℝ (Fin dr))
    (p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr)) :
    generalAugmentedRHS f₀ f₁ f₂ p = (f₀ p.1 + f₁ p, f₂ p) :=
  rfl

@[simp, grind =]
theorem generalAugmentedRHS_fst (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (f₁ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) → EuclideanSpace ℝ (Fin dx))
    (f₂ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) → EuclideanSpace ℝ (Fin dr))
    (p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr)) :
    (generalAugmentedRHS f₀ f₁ f₂ p).1 = f₀ p.1 + f₁ p :=
  rfl

@[simp, grind =]
theorem generalAugmentedRHS_snd (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (f₁ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) → EuclideanSpace ℝ (Fin dx))
    (f₂ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) → EuclideanSpace ℝ (Fin dr))
    (p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr)) :
    (generalAugmentedRHS f₀ f₁ f₂ p).2 = f₂ p :=
  rfl

/-- Lipschitz continuity of `generalAugmentedRHS` when `f₀`, `f₁`, `f₂` are globally Lipschitz. -/
theorem lipschitzWith_generalAugmentedRHS
    {f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {f₁ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) → EuclideanSpace ℝ (Fin dx)}
    {f₂ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) → EuclideanSpace ℝ (Fin dr)}
    {Lf₀ Lf₁ Lf₂ : ℝ≥0} (hf₀ : LipschitzWith Lf₀ f₀) (hf₁ : LipschitzWith Lf₁ f₁)
    (hf₂ : LipschitzWith Lf₂ f₂) :
    LipschitzWith (max (Lf₀ + Lf₁) Lf₂) (generalAugmentedRHS f₀ f₁ f₂) := by
  have hfst : LipschitzWith 1 (Prod.fst : EuclideanSpace ℝ (Fin dx) ×
      EuclideanSpace ℝ (Fin dr) → EuclideanSpace ℝ (Fin dx)) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by simp [Prod.dist_eq]
  have h1 : LipschitzWith (Lf₀ + Lf₁) (fun p : EuclideanSpace ℝ (Fin dx) ×
      EuclideanSpace ℝ (Fin dr) ↦ f₀ p.1 + f₁ p) := by
    simpa [mul_one] using (hf₀.comp hfst).add hf₁
  exact h1.prodMk hf₂

/-- Global solution of the general augmented ODE `\label{eq:ml_cont_mem}`. -/
def generalAugmentedSol (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (f₁ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) → EuclideanSpace ℝ (Fin dx))
    (f₂ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) → EuclideanSpace ℝ (Fin dr))
    {K : ℝ≥0} (hLip : LipschitzWith K (generalAugmentedRHS f₀ f₁ f₂))
    (z₀ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr)) :
    ℝ → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) :=
  ODE.globalSolution (generalAugmentedRHS f₀ f₁ f₂) hLip z₀

/-- Definitional unfolding of `generalAugmentedSol`. -/
theorem generalAugmentedSol_def (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (f₁ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) → EuclideanSpace ℝ (Fin dx))
    (f₂ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) → EuclideanSpace ℝ (Fin dr))
    {K : ℝ≥0} (hLip : LipschitzWith K (generalAugmentedRHS f₀ f₁ f₂))
    (z₀ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr)) :
    generalAugmentedSol f₀ f₁ f₂ hLip z₀ =
      ODE.globalSolution (generalAugmentedRHS f₀ f₁ f₂) hLip z₀ :=
  rfl

@[simp, grind =]
theorem generalAugmentedSol_zero (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (f₁ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) → EuclideanSpace ℝ (Fin dx))
    (f₂ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) → EuclideanSpace ℝ (Fin dr))
    {K : ℝ≥0} (hLip : LipschitzWith K (generalAugmentedRHS f₀ f₁ f₂))
    (z₀ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr)) :
    generalAugmentedSol f₀ f₁ f₂ hLip z₀ 0 = z₀ :=
  ODE.globalSolution_zero _ hLip z₀

/-- **Assumptions A4 / A9 (`\label{A3gen}`, `\label{A3}`)**: trajectories starting in the open ball
`B(0, ρ₀)` remain inside `B(0, ρ_T)` on `[0, T]`. -/
def HasBallBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (T ρ₀ ρT : ℝ) : Prop :=
  ∀ z₀ ∈ Metric.ball (0 : E) ρ₀, ∀ t ∈ Icc (0 : ℝ) T,
    ODE.globalSolution v hv z₀ t ∈ Metric.ball 0 ρT

/-- Definitional unfolding of `HasBallBound`. -/
theorem hasBallBound_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v) (T ρ₀ ρT : ℝ) :
    HasBallBound v hv T ρ₀ ρT ↔
      ∀ z₀ ∈ Metric.ball (0 : E) ρ₀, ∀ t ∈ Icc (0 : ℝ) T,
        ODE.globalSolution v hv z₀ t ∈ Metric.ball 0 ρT :=
  Iff.rfl

/-- **Assumption A6 (`\label{Aapprox}`)**: a parameterized family `F(·; n, θ)` uniformly
approximates a target vector field `target` on a set `S` (typically `B(0, ρ_T)`), with `n ≥ 1`
and `θ ∈ ℝ^n`. -/
def IsUniformApproximatorOn {E F : Type*} [NormedAddCommGroup F]
    (target : E → F)
    (family : (n : ℕ) → EuclideanSpace ℝ (Fin n) → E → F)
    (S : Set E) : Prop :=
  ∀ δ > (0 : ℝ), ∃ (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)),
    0 < n ∧ ∀ z ∈ S, ‖target z - family n θ z‖ ≤ δ

/-- Definitional unfolding of `IsUniformApproximatorOn`. -/
theorem isUniformApproximatorOn_def {E F : Type*} [NormedAddCommGroup F]
    (target : E → F)
    (family : (n : ℕ) → EuclideanSpace ℝ (Fin n) → E → F)
    (S : Set E) :
    IsUniformApproximatorOn target family S ↔
      ∀ δ > (0 : ℝ), ∃ (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)),
        0 < n ∧ ∀ z ∈ S, ‖target z - family n θ z‖ ≤ δ :=
  Iff.rfl

end MultiscaleODE

/-! ### 2. Linear-Coupling Continuous-Time RNN & Augmented Invariant System (Section 5.3.2) -/

section LinearCouplingRNN

variable {dx dy dr : ℕ}

/-- **Assumption A8 (`\label{Asigma}`)**: scalar activation function `σ₀ ∈ C¹(ℝ; ℝ)` which is
bounded, monotone, and has bounded first derivative. -/
class IsBoundedMonotoneC1 (σ₀ : ℝ → ℝ) : Prop where
  /-- `σ₀` is continuously differentiable (`C¹`). -/
  contDiff : ContDiff ℝ 1 σ₀
  /-- `σ₀` is bounded on `ℝ`. -/
  bounded : ∃ M : ℝ, ∀ t : ℝ, |σ₀ t| ≤ M
  /-- `σ₀` is monotone on `ℝ`. -/
  monotone : Monotone σ₀
  /-- The first derivative `deriv σ₀` is uniformly bounded on `ℝ`. -/
  bounded_deriv : ∃ L : ℝ, ∀ t : ℝ, |deriv σ₀ t| ≤ L

/-- Entrywise application `σ(u)_i = σ₀(u_i)` of a scalar activation `σ₀ : ℝ → ℝ` on
`EuclideanSpace ℝ (Fin p)` (`\label{Asigma}`). -/
def entrywiseActivation (σ₀ : ℝ → ℝ) {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun i ↦ σ₀ (u.ofLp i)

/-- Definitional unfolding of `entrywiseActivation`. -/
theorem entrywiseActivation_def (σ₀ : ℝ → ℝ) {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) :
    entrywiseActivation σ₀ u = WithLp.toLp 2 fun i ↦ σ₀ (u.ofLp i) :=
  rfl

@[simp, grind =]
theorem entrywiseActivation_apply (σ₀ : ℝ → ℝ) {p : ℕ} (u : EuclideanSpace ℝ (Fin p))
    (i : Fin p) :
    (entrywiseActivation σ₀ u).ofLp i = σ₀ (u.ofLp i) :=
  rfl

/-- Parameters `(A, B, C, c)` of a continuous-time linear-coupling hybrid RNN of observed dimension
`dx` and hidden dimension `dr` (`\label{eq:hybridRNN_cont}`):
`ẋ = f₀(x) + C r`, `ṙ = σ(A r + B x + c)`. -/
@[ext]
structure LinearCouplingRNN (dx dr : ℕ) where
  /-- Recurrent hidden-to-hidden weight matrix `A ∈ ℝ^{dr × dr}`. -/
  A : Matrix (Fin dr) (Fin dr) ℝ
  /-- Input-to-hidden weight matrix `B ∈ ℝ^{dr × dx}`. -/
  B : Matrix (Fin dr) (Fin dx) ℝ
  /-- Hidden-to-output linear coupling matrix `C ∈ ℝ^{dx × dr}`. -/
  C : Matrix (Fin dx) (Fin dr) ℝ
  /-- Hidden bias vector `c ∈ ℝ^{dr}`. -/
  c : EuclideanSpace ℝ (Fin dr)

namespace LinearCouplingRNN

/-- The coupled ODE vector field `(x, r) ↦ (f₀(x) + C r, σ(A r + B x + c))` of a linear-coupling
hybrid RNN (`\label{eq:hybridRNN_cont}`). -/
def rhs (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (σ₀ : ℝ → ℝ) (P : LinearCouplingRNN dx dr)
    (u : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr)) :
    EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) :=
  (f₀ u.1 + P.C.toEuclideanLin u.2,
    entrywiseActivation σ₀ (P.A.toEuclideanLin u.2 + P.B.toEuclideanLin u.1 + P.c))

/-- Definitional unfolding of `LinearCouplingRNN.rhs`. -/
theorem rhs_def (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (σ₀ : ℝ → ℝ) (P : LinearCouplingRNN dx dr)
    (u : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr)) :
    P.rhs f₀ σ₀ u =
      (f₀ u.1 + P.C.toEuclideanLin u.2,
        entrywiseActivation σ₀ (P.A.toEuclideanLin u.2 + P.B.toEuclideanLin u.1 + P.c)) :=
  rfl

@[simp, grind =]
theorem rhs_fst (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (σ₀ : ℝ → ℝ) (P : LinearCouplingRNN dx dr)
    (u : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr)) :
    (P.rhs f₀ σ₀ u).1 = f₀ u.1 + P.C.toEuclideanLin u.2 :=
  rfl

@[simp, grind =]
theorem rhs_snd (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (σ₀ : ℝ → ℝ) (P : LinearCouplingRNN dx dr)
    (u : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr)) :
    (P.rhs f₀ σ₀ u).2 =
      entrywiseActivation σ₀ (P.A.toEuclideanLin u.2 + P.B.toEuclideanLin u.1 + P.c) :=
  rfl

/-- Parameter count `n = dr * dr + dr * dx + dx * dr + dr` of a `LinearCouplingRNN dx dr`. -/
def paramDim (dx dr : ℕ) : ℕ :=
  dr * dr + dr * dx + dx * dr + dr

/-- Definitional unfolding of `paramDim`. -/
theorem paramDim_def (dx dr : ℕ) :
    paramDim dx dr = dr * dr + dr * dx + dx * dr + dr :=
  rfl

/-- Global solution `(x_δ(t), r_δ(t))` of the hybrid linear-coupling RNN `\label{eq:hybridRNN_cont}`
given a Lipschitz bound on `P.rhs f₀ σ₀`. -/
def sol (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (σ₀ : ℝ → ℝ) (P : LinearCouplingRNN dx dr)
    {K : ℝ≥0} (hLip : LipschitzWith K (P.rhs f₀ σ₀))
    (u₀ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr)) :
    ℝ → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr) :=
  ODE.globalSolution (P.rhs f₀ σ₀) hLip u₀

/-- Definitional unfolding of `LinearCouplingRNN.sol`. -/
theorem sol_def (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (σ₀ : ℝ → ℝ) (P : LinearCouplingRNN dx dr)
    {K : ℝ≥0} (hLip : LipschitzWith K (P.rhs f₀ σ₀))
    (u₀ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr)) :
    P.sol f₀ σ₀ hLip u₀ = ODE.globalSolution (P.rhs f₀ σ₀) hLip u₀ :=
  rfl

@[simp, grind =]
theorem sol_zero (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (σ₀ : ℝ → ℝ) (P : LinearCouplingRNN dx dr)
    {K : ℝ≥0} (hLip : LipschitzWith K (P.rhs f₀ σ₀))
    (u₀ : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dr)) :
    P.sol f₀ σ₀ hLip u₀ 0 = u₀ :=
  ODE.globalSolution_zero _ hLip u₀

end LinearCouplingRNN

/-- The derived vector field `h†(x, y) = D m†(x, y)(f₀(x) + m†(x, y), g†(x, y))`
from equation (5.12) (`\label{eq:hdag}`): the total Fréchet derivative of `m†` along the true
coupled flow `(f₀(x) + m†(x, y), g†(x, y))`, which equals
`∇_x m†(x, y)[f₀(x) + m†(x, y)] + ∇_y m†(x, y)[g†(x, y)]`. -/
def errorTimeDerivField
    (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (mDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dx))
    (gDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dy))
    (p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    EuclideanSpace ℝ (Fin dx) :=
  fderiv ℝ mDag p (f₀ p.1 + mDag p, gDag p)

/-- Definitional unfolding of `errorTimeDerivField`. -/
theorem errorTimeDerivField_def
    (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (mDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dx))
    (gDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dy))
    (p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    errorTimeDerivField f₀ mDag gDag p = fderiv ℝ mDag p (f₀ p.1 + mDag p, gDag p) :=
  rfl

/-- Augmented autonomous ODE vector field `(x, y, m) ↦ (f₀(x) + m, g†(x, y), h†(x, y))`
from equation (5.13) (`\label{eq:fgmdag2}`). -/
def augmentedInvariantRHS
    (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (mDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dx))
    (gDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dy))
    (w : (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) × EuclideanSpace ℝ (Fin dx)) :
    (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) × EuclideanSpace ℝ (Fin dx) :=
  ((f₀ w.1.1 + w.2, gDag w.1), errorTimeDerivField f₀ mDag gDag w.1)

/-- Definitional unfolding of `augmentedInvariantRHS`. -/
theorem augmentedInvariantRHS_def
    (f₀ : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx))
    (mDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dx))
    (gDag : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → EuclideanSpace ℝ (Fin dy))
    (w : (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) × EuclideanSpace ℝ (Fin dx)) :
    augmentedInvariantRHS f₀ mDag gDag w =
      ((f₀ w.1.1 + w.2, gDag w.1), errorTimeDerivField f₀ mDag gDag w.1) :=
  rfl

end LinearCouplingRNN

end Papers.arxiv_2107_06658
