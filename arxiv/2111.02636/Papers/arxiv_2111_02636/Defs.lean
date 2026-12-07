module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaolin Ji, Shige Peng, Ying Peng, Xichuan
   Zhang, "A Novel Control Method for Solving High-Dimensional Hamiltonian Systems Through Deep
   Neural Networks", arXiv:2111.02636, https://arxiv.org/abs/2111.02636, DOI:
   https://doi.org/10.1137/24m1647084. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ParametricLegendre
public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Trace
import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Definitions for Stochastic Hamiltonian Systems and Optimal Control Reformulation

This module defines the Euclidean and Frobenius Hilbert-space carriers, Hamiltonian partial
gradients, the monotone operator $A$, adapted solutions of the stochastic Hamiltonian system,
Assumptions 1 and 2, the Legendre-Fenchel cost functional, and the controlled state dynamics
for `arXiv:2111.02636v2`. All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace Matrix

namespace Papers.arxiv_2111_02636

/-! ### 1. Canonical Euclidean and Frobenius Carriers -/

/-- State space $\mathbb{R}^n$ with the Euclidean inner product. -/
abbrev State (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Matrix space $\mathbb{R}^{n \times d}$ with the Frobenius inner product. -/
abbrev MatrixSpace (n d : ℕ) := EuclideanSpace ℝ (Fin n × Fin d)

/-- Dual-variable space $\mathbb{R}^n \times \mathbb{R}^{n \times d}$ with $L^2$ inner product. -/
abbrev DualSpace (n d : ℕ) := WithLp 2 (State n × MatrixSpace n d)

/-- Phase space $\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}^{n \times d}$ with $L^2$
inner product. -/
abbrev PhaseSpace (n d : ℕ) := WithLp 2 (State n × DualSpace n d)

section MatrixConversions

variable {n d : ℕ}

/-- Convert a Frobenius-space matrix `z : MatrixSpace n d` to a `Matrix (Fin n) (Fin d) ℝ`. -/
def toMatrix (z : MatrixSpace n d) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i j ↦ z.ofLp (i, j)

/-- Definitional unfolding of `toMatrix`. -/
theorem toMatrix_def :
    (toMatrix : MatrixSpace n d → Matrix (Fin n) (Fin d) ℝ) =
      fun z ↦ Matrix.of fun i j ↦ z.ofLp (i, j) := by rfl

/-- Entrywise evaluation of `toMatrix`. -/
@[simp]
theorem toMatrix_apply (z : MatrixSpace n d) (i : Fin n) (j : Fin d) :
    toMatrix z i j = z.ofLp (i, j) := by rfl

/-- Convert a `Matrix (Fin n) (Fin d) ℝ` to `MatrixSpace n d`. -/
def ofMatrix (M : Matrix (Fin n) (Fin d) ℝ) : MatrixSpace n d :=
  WithLp.toLp 2 fun p : Fin n × Fin d ↦ M p.1 p.2

/-- Definitional unfolding of `ofMatrix`. -/
theorem ofMatrix_def :
    (ofMatrix : Matrix (Fin n) (Fin d) ℝ → MatrixSpace n d) =
      fun M ↦ WithLp.toLp 2 fun p : Fin n × Fin d ↦ M p.1 p.2 := by rfl

/-- Coordinatewise evaluation of `ofMatrix`. -/
@[simp]
theorem ofMatrix_apply (M : Matrix (Fin n) (Fin d) ℝ) (p : Fin n × Fin d) :
    (ofMatrix M).ofLp p = M p.1 p.2 := by rfl

/-- `toMatrix` is left inverse to `ofMatrix`. -/
@[simp]
theorem toMatrix_ofMatrix (M : Matrix (Fin n) (Fin d) ℝ) : toMatrix (ofMatrix M) = M := by
  ext i j; rfl

/-- `ofMatrix` is left inverse to `toMatrix`. -/
@[simp]
theorem ofMatrix_toMatrix (z : MatrixSpace n d) : ofMatrix (toMatrix z) = z := by
  ext ⟨i, j⟩; rfl

/-- Extract column `j : Fin d` of `z : MatrixSpace n d` as a vector in `State n`. -/
def matrixCol (z : MatrixSpace n d) (j : Fin d) : State n :=
  WithLp.toLp 2 fun i : Fin n ↦ z.ofLp (i, j)

/-- Definitional unfolding of `matrixCol`. -/
theorem matrixCol_def :
    (matrixCol : MatrixSpace n d → Fin d → State n) =
      fun z j ↦ WithLp.toLp 2 fun i : Fin n ↦ z.ofLp (i, j) := by rfl

/-- Coordinatewise evaluation of `matrixCol`. -/
@[simp]
theorem matrixCol_apply (z : MatrixSpace n d) (j : Fin d) (i : Fin n) :
    (matrixCol z j).ofLp i = z.ofLp (i, j) := by rfl

/-- Assemble a `MatrixSpace n d` from its `d` columns in `State n`. -/
def ofCols (c : Fin d → State n) : MatrixSpace n d :=
  WithLp.toLp 2 fun p : Fin n × Fin d ↦ (c p.2).ofLp p.1

/-- Definitional unfolding of `ofCols`. -/
theorem ofCols_def :
    (ofCols : (Fin d → State n) → MatrixSpace n d) =
      fun c ↦ WithLp.toLp 2 fun p : Fin n × Fin d ↦ (c p.2).ofLp p.1 := by rfl

/-- Coordinatewise evaluation of `ofCols`. -/
@[simp]
theorem ofCols_apply (c : Fin d → State n) (p : Fin n × Fin d) :
    (ofCols c).ofLp p = (c p.2).ofLp p.1 := by rfl

/-- Extracting column `j` of `ofCols c` recovers `c j`. -/
@[simp]
theorem matrixCol_ofCols (c : Fin d → State n) (j : Fin d) :
    matrixCol (ofCols c) j = c j := by ext i; rfl

/-- Reassembling `z` from its columns recovers `z`. -/
@[simp]
theorem ofCols_matrixCol (z : MatrixSpace n d) : ofCols (matrixCol z) = z := by ext ⟨i, j⟩; rfl

/-- `matrixCol` preserves addition. -/
@[simp]
theorem matrixCol_add (z₁ z₂ : MatrixSpace n d) (j : Fin d) :
    matrixCol (z₁ + z₂) j = matrixCol z₁ j + matrixCol z₂ j := by ext i; rfl

/-- `matrixCol` preserves subtraction. -/
@[simp]
theorem matrixCol_sub (z₁ z₂ : MatrixSpace n d) (j : Fin d) :
    matrixCol (z₁ - z₂) j = matrixCol z₁ j - matrixCol z₂ j := by ext i; rfl

/-- `matrixCol` preserves scalar multiplication. -/
@[simp]
theorem matrixCol_smul (c : ℝ) (z : MatrixSpace n d) (j : Fin d) :
    matrixCol (c • z) j = c • matrixCol z j := by ext i; rfl

/-- `matrixCol` sends zero to zero. -/
@[simp]
theorem matrixCol_zero (j : Fin d) : matrixCol (0 : MatrixSpace n d) j = 0 := by ext i; rfl

/-- Frobenius inner product identity $\langle z^1, z^2 \rangle = \mathrm{tr}(z^1 (z^2)^T)$. -/
theorem inner_matrixSpace_eq_trace_mul_transpose (z₁ z₂ : MatrixSpace n d) :
    ⟪z₁, z₂⟫_ℝ = (toMatrix z₁ * (toMatrix z₂)ᵀ).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [toMatrix_apply, mul_comm]

/-- The Frobenius inner product equals the sum of columnwise Euclidean inner products. -/
theorem sum_inner_matrixCol (z₁ z₂ : MatrixSpace n d) :
    ∑ j : Fin d, ⟪matrixCol z₁ j, matrixCol z₂ j⟫_ℝ = ⟪z₁, z₂⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.inner_apply]
  rfl

/-- The squared Frobenius norm equals the sum of squared Euclidean norms of the columns. -/
theorem sum_norm_sq_matrixCol (z : MatrixSpace n d) :
    ∑ j : Fin d, ‖matrixCol z j‖ ^ 2 = ‖z‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using sum_inner_matrixCol z z

end MatrixConversions

section PhaseConstructors

variable {n d : ℕ}

/-- Construct a dual-space pair `(y, z) : DualSpace n d`. -/
def mkDual (y : State n) (z : MatrixSpace n d) : DualSpace n d := WithLp.toLp 2 (y, z)

/-- Definitional unfolding of `mkDual`. -/
theorem mkDual_def :
    (mkDual : State n → MatrixSpace n d → DualSpace n d) =
      fun y z ↦ WithLp.toLp 2 (y, z) := by rfl

/-- Project the `y`-component of `yz : DualSpace n d`. -/
def dualY (yz : DualSpace n d) : State n := (WithLp.ofLp yz).1

/-- Definitional unfolding of `dualY`. -/
theorem dualY_def : (dualY : DualSpace n d → State n) = fun yz ↦ (WithLp.ofLp yz).1 := by rfl

/-- Project the `z`-component of `yz : DualSpace n d`. -/
def dualZ (yz : DualSpace n d) : MatrixSpace n d := (WithLp.ofLp yz).2

/-- Definitional unfolding of `dualZ`. -/
theorem dualZ_def :
    (dualZ : DualSpace n d → MatrixSpace n d) = fun yz ↦ (WithLp.ofLp yz).2 := by rfl

/-- `dualY` of `mkDual y z` is `y`. -/
@[simp] theorem dualY_mkDual (y : State n) (z : MatrixSpace n d) :
    dualY (mkDual y z) = y := by rfl

/-- `dualZ` of `mkDual y z` is `z`. -/
@[simp] theorem dualZ_mkDual (y : State n) (z : MatrixSpace n d) :
    dualZ (mkDual y z) = z := by rfl

/-- Eta expansion for `DualSpace n d`. -/
@[simp] theorem mkDual_eta (yz : DualSpace n d) : mkDual (dualY yz) (dualZ yz) = yz := by rfl

/-- Extensionality characterization for `DualSpace n d`. -/
theorem dual_eq_iff (yz₁ yz₂ : DualSpace n d) :
    yz₁ = yz₂ ↔ dualY yz₁ = dualY yz₂ ∧ dualZ yz₁ = dualZ yz₂ := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hy, hz⟩; rw [← mkDual_eta yz₁, ← mkDual_eta yz₂, hy, hz]

/-- `mkDual` preserves addition. -/
@[simp] theorem mkDual_add (y₁ y₂ : State n) (z₁ z₂ : MatrixSpace n d) :
    mkDual (y₁ + y₂) (z₁ + z₂) = mkDual y₁ z₁ + mkDual y₂ z₂ := by rfl

/-- `mkDual` preserves subtraction. -/
@[simp] theorem mkDual_sub (y₁ y₂ : State n) (z₁ z₂ : MatrixSpace n d) :
    mkDual (y₁ - y₂) (z₁ - z₂) = mkDual y₁ z₁ - mkDual y₂ z₂ := by rfl

/-- `mkDual` preserves negation. -/
@[simp] theorem mkDual_neg (y : State n) (z : MatrixSpace n d) :
    mkDual (-y) (-z) = -mkDual y z := by rfl

/-- `mkDual` preserves scalar multiplication. -/
@[simp] theorem mkDual_smul (c : ℝ) (y : State n) (z : MatrixSpace n d) :
    mkDual (c • y) (c • z) = c • mkDual y z := by rfl

/-- `mkDual 0 0` is zero. -/
@[simp] theorem mkDual_zero : mkDual (0 : State n) (0 : MatrixSpace n d) = 0 := by rfl

/-- `dualY` preserves subtraction. -/
@[simp] theorem dualY_sub (yz₁ yz₂ : DualSpace n d) :
    dualY (yz₁ - yz₂) = dualY yz₁ - dualY yz₂ := by rfl

/-- `dualZ` preserves subtraction. -/
@[simp] theorem dualZ_sub (yz₁ yz₂ : DualSpace n d) :
    dualZ (yz₁ - yz₂) = dualZ yz₁ - dualZ yz₂ := by rfl

/-- Inner product on `DualSpace n d`. -/
theorem inner_mkDual (y₁ y₂ : State n) (z₁ z₂ : MatrixSpace n d) :
    ⟪mkDual y₁ z₁, mkDual y₂ z₂⟫_ℝ = ⟪y₁, y₂⟫_ℝ + ⟪z₁, z₂⟫_ℝ := by rfl

/-- Squared norm on `DualSpace n d`. -/
@[simp] theorem norm_sq_mkDual (y : State n) (z : MatrixSpace n d) :
    ‖mkDual y z‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_mkDual, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Construct a phase-space triple `(x, y, z) : PhaseSpace n d`. -/
def mkPhase (x y : State n) (z : MatrixSpace n d) : PhaseSpace n d :=
  WithLp.toLp 2 (x, mkDual y z)

/-- Definitional unfolding of `mkPhase`. -/
theorem mkPhase_def :
    (mkPhase : State n → State n → MatrixSpace n d → PhaseSpace n d) =
      fun x y z ↦ WithLp.toLp 2 (x, mkDual y z) := by rfl

/-- Project the `x`-component of `w : PhaseSpace n d`. -/
def phaseX (w : PhaseSpace n d) : State n := (WithLp.ofLp w).1

/-- Definitional unfolding of `phaseX`. -/
theorem phaseX_def : (phaseX : PhaseSpace n d → State n) = fun w ↦ (WithLp.ofLp w).1 := by rfl

/-- Project the `y`-component of `w : PhaseSpace n d`. -/
def phaseY (w : PhaseSpace n d) : State n := dualY (WithLp.ofLp w).2

/-- Definitional unfolding of `phaseY`. -/
theorem phaseY_def :
    (phaseY : PhaseSpace n d → State n) = fun w ↦ dualY (WithLp.ofLp w).2 := by rfl

/-- Project the `z`-component of `w : PhaseSpace n d`. -/
def phaseZ (w : PhaseSpace n d) : MatrixSpace n d := dualZ (WithLp.ofLp w).2

/-- Definitional unfolding of `phaseZ`. -/
theorem phaseZ_def :
    (phaseZ : PhaseSpace n d → MatrixSpace n d) = fun w ↦ dualZ (WithLp.ofLp w).2 := by rfl

/-- `phaseX` of `mkPhase x y z` is `x`. -/
@[simp] theorem phaseX_mkPhase (x y : State n) (z : MatrixSpace n d) :
    phaseX (mkPhase x y z) = x := by rfl

/-- `phaseY` of `mkPhase x y z` is `y`. -/
@[simp] theorem phaseY_mkPhase (x y : State n) (z : MatrixSpace n d) :
    phaseY (mkPhase x y z) = y := by rfl

/-- `phaseZ` of `mkPhase x y z` is `z`. -/
@[simp] theorem phaseZ_mkPhase (x y : State n) (z : MatrixSpace n d) :
    phaseZ (mkPhase x y z) = z := by rfl

/-- Eta expansion for `PhaseSpace n d`. -/
@[simp] theorem mkPhase_eta (w : PhaseSpace n d) :
    mkPhase (phaseX w) (phaseY w) (phaseZ w) = w := by rfl

/-- `mkPhase` preserves addition. -/
@[simp] theorem mkPhase_add (x₁ x₂ y₁ y₂ : State n) (z₁ z₂ : MatrixSpace n d) :
    mkPhase (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) = mkPhase x₁ y₁ z₁ + mkPhase x₂ y₂ z₂ := by rfl

/-- `mkPhase` preserves subtraction. -/
@[simp] theorem mkPhase_sub (x₁ x₂ y₁ y₂ : State n) (z₁ z₂ : MatrixSpace n d) :
    mkPhase (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) = mkPhase x₁ y₁ z₁ - mkPhase x₂ y₂ z₂ := by rfl

/-- `mkPhase` preserves negation. -/
@[simp] theorem mkPhase_neg (x y : State n) (z : MatrixSpace n d) :
    mkPhase (-x) (-y) (-z) = -mkPhase x y z := by rfl

/-- `mkPhase` preserves scalar multiplication. -/
@[simp] theorem mkPhase_smul (c : ℝ) (x y : State n) (z : MatrixSpace n d) :
    mkPhase (c • x) (c • y) (c • z) = c • mkPhase x y z := by rfl

/-- `mkPhase 0 0 0` is zero. -/
@[simp] theorem mkPhase_zero :
    mkPhase (0 : State n) (0 : State n) (0 : MatrixSpace n d) = 0 := by rfl

/-- `phaseX` preserves subtraction. -/
@[simp] theorem phaseX_sub (w₁ w₂ : PhaseSpace n d) :
    phaseX (w₁ - w₂) = phaseX w₁ - phaseX w₂ := by rfl

/-- `phaseY` preserves subtraction. -/
@[simp] theorem phaseY_sub (w₁ w₂ : PhaseSpace n d) :
    phaseY (w₁ - w₂) = phaseY w₁ - phaseY w₂ := by rfl

/-- `phaseZ` preserves subtraction. -/
@[simp] theorem phaseZ_sub (w₁ w₂ : PhaseSpace n d) :
    phaseZ (w₁ - w₂) = phaseZ w₁ - phaseZ w₂ := by rfl

/-- Inner product on `PhaseSpace n d`. -/
theorem inner_mkPhase (x₁ x₂ y₁ y₂ : State n) (z₁ z₂ : MatrixSpace n d) :
    ⟪mkPhase x₁ y₁ z₁, mkPhase x₂ y₂ z₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ + ⟪z₁, z₂⟫_ℝ := by
  change ⟪x₁, x₂⟫_ℝ + (⟪y₁, y₂⟫_ℝ + ⟪z₁, z₂⟫_ℝ) = ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ + ⟪z₁, z₂⟫_ℝ
  ring

/-- Squared norm on `PhaseSpace n d`. -/
@[simp] theorem norm_sq_mkPhase (x y : State n) (z : MatrixSpace n d) :
    ‖mkPhase x y z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_mkPhase, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Continuous linear map embedding `y ↦ mkDual y 0`. -/
def dualInlCLM (n d : ℕ) : State n →L[ℝ] DualSpace n d :=
  ((WithLp.linearEquiv 2 ℝ (State n × MatrixSpace n d)).symm.toLinearMap.comp
    (LinearMap.inl ℝ (State n) (MatrixSpace n d))).toContinuousLinearMap

/-- Evaluation of `dualInlCLM`. -/
@[simp] theorem dualInlCLM_apply (y : State n) : dualInlCLM n d y = mkDual y 0 := by rfl

/-- Continuous linear map embedding `z ↦ mkDual 0 z`. -/
def dualInrCLM (n d : ℕ) : MatrixSpace n d →L[ℝ] DualSpace n d :=
  ((WithLp.linearEquiv 2 ℝ (State n × MatrixSpace n d)).symm.toLinearMap.comp
    (LinearMap.inr ℝ (State n) (MatrixSpace n d))).toContinuousLinearMap

/-- Evaluation of `dualInrCLM`. -/
@[simp] theorem dualInrCLM_apply (z : MatrixSpace n d) : dualInrCLM n d z = mkDual 0 z := by rfl

/-- Continuous linear map embedding `yz ↦ WithLp.toLp 2 (0, yz)` into `PhaseSpace n d`. -/
def phaseDualInrCLM (n d : ℕ) : DualSpace n d →L[ℝ] PhaseSpace n d :=
  ((WithLp.linearEquiv 2 ℝ (State n × DualSpace n d)).symm.toLinearMap.comp
    (LinearMap.inr ℝ (State n) (DualSpace n d))).toContinuousLinearMap

/-- Evaluation of `phaseDualInrCLM`. -/
@[simp] theorem phaseDualInrCLM_apply (yz : DualSpace n d) :
    phaseDualInrCLM n d yz = WithLp.toLp 2 (0, yz) := by rfl

end PhaseConstructors

/-! ### 2. Hamiltonian Partial Gradients and Operator $A$ -/

section HamiltonianGradients

variable {n d : ℕ}

/-- Partial gradient $H_x(t, x, y, z)$ with respect to $x \in \mathbb{R}^n$. -/
def hamGradX (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0)
    (x y : State n) (z : MatrixSpace n d) : State n :=
  gradient (fun x' ↦ H t (mkPhase x' y z)) x

/-- Definitional unfolding of `hamGradX`. -/
theorem hamGradX_def (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0) :
    hamGradX H t = fun x y z ↦ gradient (fun x' ↦ H t (mkPhase x' y z)) x := by rfl

/-- Pointwise evaluation of `hamGradX`. -/
theorem hamGradX_apply (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0)
    (x y : State n) (z : MatrixSpace n d) :
    hamGradX H t x y z = gradient (fun x' ↦ H t (mkPhase x' y z)) x := by rfl

/-- Partial gradient $H_y(t, x, y, z)$ with respect to $y \in \mathbb{R}^n$. -/
def hamGradY (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0)
    (x y : State n) (z : MatrixSpace n d) : State n :=
  gradient (fun y' ↦ H t (mkPhase x y' z)) y

/-- Definitional unfolding of `hamGradY`. -/
theorem hamGradY_def (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0) :
    hamGradY H t = fun x y z ↦ gradient (fun y' ↦ H t (mkPhase x y' z)) y := by rfl

/-- Pointwise evaluation of `hamGradY`. -/
theorem hamGradY_apply (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0)
    (x y : State n) (z : MatrixSpace n d) :
    hamGradY H t x y z = gradient (fun y' ↦ H t (mkPhase x y' z)) y := by rfl

/-- Partial gradient $H_z(t, x, y, z)$ with respect to $z \in \mathbb{R}^{n \times d}$. -/
def hamGradZ (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0)
    (x y : State n) (z : MatrixSpace n d) : MatrixSpace n d :=
  gradient (fun z' ↦ H t (mkPhase x y z')) z

/-- Definitional unfolding of `hamGradZ`. -/
theorem hamGradZ_def (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0) :
    hamGradZ H t = fun x y z ↦ gradient (fun z' ↦ H t (mkPhase x y z')) z := by rfl

/-- Pointwise evaluation of `hamGradZ`. -/
theorem hamGradZ_apply (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0)
    (x y : State n) (z : MatrixSpace n d) :
    hamGradZ H t x y z = gradient (fun z' ↦ H t (mkPhase x y z')) z := by rfl

/-- Joint partial gradient $H_{(y,z)}(t, x, yz)$ with respect to `yz : DualSpace n d`. -/
def hamGradYZ (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0)
    (x : State n) (yz : DualSpace n d) : DualSpace n d :=
  gradient (fun yz' ↦ H t (WithLp.toLp 2 (x, yz'))) yz

/-- Definitional unfolding of `hamGradYZ`. -/
theorem hamGradYZ_def (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0) :
    hamGradYZ H t = fun x yz ↦ gradient (fun yz' ↦ H t (WithLp.toLp 2 (x, yz'))) yz := by rfl

/-- Pointwise evaluation of `hamGradYZ`. -/
theorem hamGradYZ_apply (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0)
    (x : State n) (yz : DualSpace n d) :
    hamGradYZ H t x yz = gradient (fun yz' ↦ H t (WithLp.toLp 2 (x, yz'))) yz := by rfl

/-- The Hamiltonian operator $A(t, w) = (-H_x, H_y, H_z)(t, w)$ on `PhaseSpace n d`. -/
def hamOpA (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0) (w : PhaseSpace n d) : PhaseSpace n d :=
  mkPhase
    (-hamGradX H t (phaseX w) (phaseY w) (phaseZ w))
    (hamGradY H t (phaseX w) (phaseY w) (phaseZ w))
    (hamGradZ H t (phaseX w) (phaseY w) (phaseZ w))

/-- Definitional unfolding of `hamOpA`. -/
theorem hamOpA_def (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0) :
    hamOpA H t = fun w ↦ mkPhase
      (-hamGradX H t (phaseX w) (phaseY w) (phaseZ w))
      (hamGradY H t (phaseX w) (phaseY w) (phaseZ w))
      (hamGradZ H t (phaseX w) (phaseY w) (phaseZ w)) := by rfl

/-- Pointwise evaluation of `hamOpA`. -/
theorem hamOpA_apply (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0) (w : PhaseSpace n d) :
    hamOpA H t w = mkPhase
      (-hamGradX H t (phaseX w) (phaseY w) (phaseZ w))
      (hamGradY H t (phaseX w) (phaseY w) (phaseZ w))
      (hamGradZ H t (phaseX w) (phaseY w) (phaseZ w)) := by rfl

/-- Gradient $\Phi_x(x)$ of the terminal cost $\Phi : \mathbb{R}^n \to \mathbb{R}$. -/
def phiGrad (Φ : State n → ℝ) (x : State n) : State n := gradient Φ x

/-- Definitional unfolding of `phiGrad`. -/
theorem phiGrad_def (Φ : State n → ℝ) : phiGrad Φ = gradient Φ := by rfl

/-- Pointwise evaluation of `phiGrad`. -/
theorem phiGrad_apply (Φ : State n → ℝ) (x : State n) : phiGrad Φ x = gradient Φ x := by rfl

/-- When $H(t, x, \cdot)$ is differentiable at `(y, z)`, its joint dual gradient splits into
`(H_y, H_z)`. -/
theorem hamGradYZ_mkDual {H : ℝ≥0 → PhaseSpace n d → ℝ} {t : ℝ≥0}
    {x y : State n} {z : MatrixSpace n d}
    (hdiff : DifferentiableAt ℝ (fun yz' ↦ H t (WithLp.toLp 2 (x, yz'))) (mkDual y z)) :
    hamGradYZ H t x (mkDual y z) = mkDual (hamGradY H t x y z) (hamGradZ H t x y z) := by
  let g : DualSpace n d → ℝ := fun yz' ↦ H t (WithLp.toLp 2 (x, yz'))
  have hg : HasGradientAt g (hamGradYZ H t x (mkDual y z)) (mkDual y z) := hdiff.hasGradientAt
  have hY_fderiv : HasFDerivAt (fun y' ↦ H t (mkPhase x y' z))
      ((InnerProductSpace.toDual ℝ (DualSpace n d) (hamGradYZ H t x (mkDual y z))).comp
        (dualInlCLM n d)) y := by
    have h1 : (fun y' : State n ↦ dualInlCLM n d y' + mkDual 0 z) = fun y' ↦ mkDual y' z := by
      funext y'; rw [dualInlCLM_apply, ← mkDual_add, add_zero, zero_add]
    have hlin : HasFDerivAt (fun y' : State n ↦ mkDual y' z) (dualInlCLM n d) y := by
      have h2 := (dualInlCLM n d).hasFDerivAt.add_const (mkDual 0 z) (x := y)
      rwa [h1] at h2
    exact hg.hasFDerivAt.comp y hlin
  have hY_grad : HasGradientAt (fun y' ↦ H t (mkPhase x y' z))
      (dualY (hamGradYZ H t x (mkDual y z))) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hY_fderiv.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, dualInlCLM_apply,
      InnerProductSpace.toDual_apply_apply]
    rw [← mkDual_eta (hamGradYZ H t x (mkDual y z)), inner_mkDual, inner_zero_right, add_zero,
      dualY_mkDual]
  have hZ_fderiv : HasFDerivAt (fun z' ↦ H t (mkPhase x y z'))
      ((InnerProductSpace.toDual ℝ (DualSpace n d) (hamGradYZ H t x (mkDual y z))).comp
        (dualInrCLM n d)) z := by
    have h1 : (fun z' : MatrixSpace n d ↦ mkDual y 0 + dualInrCLM n d z') =
        fun z' ↦ mkDual y z' := by
      funext z'; rw [dualInrCLM_apply, ← mkDual_add, add_zero, zero_add]
    have hlin : HasFDerivAt (fun z' : MatrixSpace n d ↦ mkDual y z') (dualInrCLM n d) z := by
      have h2 := (dualInrCLM n d).hasFDerivAt.const_add (mkDual y 0) (x := z)
      rwa [h1] at h2
    exact hg.hasFDerivAt.comp z hlin
  have hZ_grad : HasGradientAt (fun z' ↦ H t (mkPhase x y z'))
      (dualZ (hamGradYZ H t x (mkDual y z))) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hZ_fderiv.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, dualInrCLM_apply,
      InnerProductSpace.toDual_apply_apply]
    rw [← mkDual_eta (hamGradYZ H t x (mkDual y z)), inner_mkDual, inner_zero_right, zero_add,
      dualZ_mkDual]
  rw [dual_eq_iff, dualY_mkDual, dualZ_mkDual]
  exact ⟨hY_grad.gradient.symm, hZ_grad.gradient.symm⟩

end HamiltonianGradients

/-! ### 3. Adapted Solutions of the Stochastic Hamiltonian System -/

section HamiltonianSystem

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Independent continuous filtered pre-Brownian motions satisfy `IsCrossOrthogonalBrownian`. -/
theorem isCrossOrthogonalBrownian_of_indep (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) :
    IsCrossOrthogonalBrownian ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) := by
  rw [isCrossOrthogonalBrownian_iff]
  intro j₁ j₂ hne H₁ H₂ hH₁ hH₂ t
  exact hB.integral_itoIntegral_mul_of_ne hne (hB_cont j₁) (hB_cont j₂) hH₁ hH₂ t

/-- Adapted solution of the stochastic Hamiltonian system (Definition 2.1):
$dx_t = H_y\,dt + H_z\,dB_t$, $-dy_t = H_x\,dt - z_t\,dB_t$, $x_0 = a$, $y_T = -\Phi_x(x_T)$. -/
def IsHamiltonianSolution (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ≥0) (a : State n) (H : ℝ≥0 → PhaseSpace n d → ℝ) (Φ : State n → ℝ)
    (X Y : ℝ≥0 → Ω → State n) (Z : ℝ≥0 → Ω → MatrixSpace n d) : Prop :=
  IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X (fun _ ↦ a)
    (fun t ω ↦ if t ≤ T then hamGradY H t (X t ω) (Y t ω) (Z t ω) else 0)
    (fun j t ω ↦ if t ≤ T then matrixCol (hamGradZ H t (X t ω) (Y t ω) (Z t ω)) j else 0) ∧
  IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y (Y 0)
    (fun t ω ↦ if t ≤ T then -hamGradX H t (X t ω) (Y t ω) (Z t ω) else 0)
    (fun j t ω ↦ if t ≤ T then matrixCol (Z t ω) j else 0) ∧
  (Y T =ᵐ[P] fun ω ↦ -phiGrad Φ (X T ω)) ∧
  (∀ i j, BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp (i, j)))

/-- Definitional unfolding of `IsHamiltonianSolution`. -/
theorem isHamiltonianSolution_def (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ≥0) (a : State n) (H : ℝ≥0 → PhaseSpace n d → ℝ) (Φ : State n → ℝ)
    (X Y : ℝ≥0 → Ω → State n) (Z : ℝ≥0 → Ω → MatrixSpace n d) :
    IsHamiltonianSolution hB T a H Φ X Y Z =
      (IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X (fun _ ↦ a)
        (fun t ω ↦ if t ≤ T then hamGradY H t (X t ω) (Y t ω) (Z t ω) else 0)
        (fun j t ω ↦ if t ≤ T then matrixCol (hamGradZ H t (X t ω) (Y t ω) (Z t ω)) j else 0) ∧
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y (Y 0)
        (fun t ω ↦ if t ≤ T then -hamGradX H t (X t ω) (Y t ω) (Z t ω) else 0)
        (fun j t ω ↦ if t ≤ T then matrixCol (Z t ω) j else 0) ∧
      (Y T =ᵐ[P] fun ω ↦ -phiGrad Φ (X T ω)) ∧
      (∀ i j, BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp (i, j)))) := by rfl

/-- Definitional `↔` characterization of `IsHamiltonianSolution`. -/
@[simp]
theorem isHamiltonianSolution_iff {hB : IsFilteredIndepPreBrownian ℱ B P}
    {T : ℝ≥0} {a : State n} {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ}
    {X Y : ℝ≥0 → Ω → State n} {Z : ℝ≥0 → Ω → MatrixSpace n d} :
    IsHamiltonianSolution hB T a H Φ X Y Z ↔
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X (fun _ ↦ a)
        (fun t ω ↦ if t ≤ T then hamGradY H t (X t ω) (Y t ω) (Z t ω) else 0)
        (fun j t ω ↦ if t ≤ T then matrixCol (hamGradZ H t (X t ω) (Y t ω) (Z t ω)) j else 0) ∧
      IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y (Y 0)
        (fun t ω ↦ if t ≤ T then -hamGradX H t (X t ω) (Y t ω) (Z t ω) else 0)
        (fun j t ω ↦ if t ≤ T then matrixCol (Z t ω) j else 0) ∧
      (Y T =ᵐ[P] fun ω ↦ -phiGrad Φ (X T ω)) ∧
      (∀ i j, BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp (i, j))) := by rfl

/-- Forward SDE projection of `IsHamiltonianSolution`. -/
theorem IsHamiltonianSolution.itoX {hB : IsFilteredIndepPreBrownian ℱ B P}
    {T : ℝ≥0} {a : State n} {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ}
    {X Y : ℝ≥0 → Ω → State n} {Z : ℝ≥0 → Ω → MatrixSpace n d}
    (h : IsHamiltonianSolution hB T a H Φ X Y Z) :
    IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X (fun _ ↦ a)
      (fun t ω ↦ if t ≤ T then hamGradY H t (X t ω) (Y t ω) (Z t ω) else 0)
      (fun j t ω ↦ if t ≤ T then matrixCol (hamGradZ H t (X t ω) (Y t ω) (Z t ω)) j else 0) := by
  exact h.1

/-- Backward SDE projection of `IsHamiltonianSolution`. -/
theorem IsHamiltonianSolution.itoY {hB : IsFilteredIndepPreBrownian ℱ B P}
    {T : ℝ≥0} {a : State n} {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ}
    {X Y : ℝ≥0 → Ω → State n} {Z : ℝ≥0 → Ω → MatrixSpace n d}
    (h : IsHamiltonianSolution hB T a H Φ X Y Z) :
    IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y (Y 0)
      (fun t ω ↦ if t ≤ T then -hamGradX H t (X t ω) (Y t ω) (Z t ω) else 0)
      (fun j t ω ↦ if t ≤ T then matrixCol (Z t ω) j else 0) := by
  exact h.2.1

/-- Terminal condition $y_T = -\Phi_x(x_T)$ a.s. of `IsHamiltonianSolution`. -/
theorem IsHamiltonianSolution.terminal_ae {hB : IsFilteredIndepPreBrownian ℱ B P}
    {T : ℝ≥0} {a : State n} {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ}
    {X Y : ℝ≥0 → Ω → State n} {Z : ℝ≥0 → Ω → MatrixSpace n d}
    (h : IsHamiltonianSolution hB T a H Φ X Y Z) :
    Y T =ᵐ[P] fun ω ↦ -phiGrad Φ (X T ω) := by
  exact h.2.2.1

/-- Square-integrability of `Z` in `IsHamiltonianSolution`. -/
theorem IsHamiltonianSolution.brownianIntegrable_Z {hB : IsFilteredIndepPreBrownian ℱ B P}
    {T : ℝ≥0} {a : State n} {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ}
    {X Y : ℝ≥0 → Ω → State n} {Z : ℝ≥0 → Ω → MatrixSpace n d}
    (h : IsHamiltonianSolution hB T a H Φ X Y Z) (i : Fin n) (j : Fin d) :
    BrownianIntegrable ℱ P (fun t ω ↦ (Z t ω).ofLp (i, j)) := by
  exact h.2.2.2 i j

end HamiltonianSystem

/-! ### 4. Assumption 1: Lipschitz and Monotonicity Conditions -/

section Assumption1

variable {n d : ℕ}

/-- Assumption 1(i): global Lipschitz continuity of $A(t, \cdot)$ and $\Phi_x$. -/
def SatisfiesAssu1Lipschitz (T : ℝ≥0) (H : ℝ≥0 → PhaseSpace n d → ℝ)
    (Φ : State n → ℝ) (β₁ : ℝ) : Prop :=
  0 < β₁ ∧
  (∀ t ≤ T, ∀ w w' : PhaseSpace n d, ‖hamOpA H t w - hamOpA H t w'‖ ≤ β₁ * ‖w - w'‖) ∧
  (∀ x x' : State n, ‖phiGrad Φ x - phiGrad Φ x'‖ ≤ β₁ * ‖x - x'‖)

/-- Definitional unfolding of `SatisfiesAssu1Lipschitz`. -/
theorem satisfiesAssu1Lipschitz_def (T : ℝ≥0) (H : ℝ≥0 → PhaseSpace n d → ℝ)
    (Φ : State n → ℝ) (β₁ : ℝ) :
    SatisfiesAssu1Lipschitz T H Φ β₁ =
      (0 < β₁ ∧
      (∀ t ≤ T, ∀ w w' : PhaseSpace n d, ‖hamOpA H t w - hamOpA H t w'‖ ≤ β₁ * ‖w - w'‖) ∧
      (∀ x x' : State n, ‖phiGrad Φ x - phiGrad Φ x'‖ ≤ β₁ * ‖x - x'‖)) := by rfl

/-- Definitional `↔` characterization of `SatisfiesAssu1Lipschitz`. -/
@[simp]
theorem satisfiesAssu1Lipschitz_iff {T : ℝ≥0} {H : ℝ≥0 → PhaseSpace n d → ℝ}
    {Φ : State n → ℝ} {β₁ : ℝ} :
    SatisfiesAssu1Lipschitz T H Φ β₁ ↔
      0 < β₁ ∧
      (∀ t ≤ T, ∀ w w' : PhaseSpace n d, ‖hamOpA H t w - hamOpA H t w'‖ ≤ β₁ * ‖w - w'‖) ∧
      (∀ x x' : State n, ‖phiGrad Φ x - phiGrad Φ x'‖ ≤ β₁ * ‖x - x'‖) := by rfl

/-- Paper's literal Assumption 1(ii) (negative monotonicity of $A$ and positive monotonicity of
$-\Phi_x$). -/
def SatisfiesAssu1NegMonotone (T : ℝ≥0) (H : ℝ≥0 → PhaseSpace n d → ℝ)
    (Φ : State n → ℝ) (β₂ : ℝ) : Prop :=
  0 < β₂ ∧
  (∀ t ≤ T, ∀ w w' : PhaseSpace n d,
    ⟪hamOpA H t w - hamOpA H t w', w - w'⟫_ℝ ≤ -β₂ * ‖w - w'‖ ^ 2) ∧
  (∀ x x' : State n,
    β₂ * ‖x - x'‖ ^ 2 ≤ ⟪-phiGrad Φ x + phiGrad Φ x', x - x'⟫_ℝ)

/-- Definitional unfolding of `SatisfiesAssu1NegMonotone`. -/
theorem satisfiesAssu1NegMonotone_def (T : ℝ≥0) (H : ℝ≥0 → PhaseSpace n d → ℝ)
    (Φ : State n → ℝ) (β₂ : ℝ) :
    SatisfiesAssu1NegMonotone T H Φ β₂ =
      (0 < β₂ ∧
      (∀ t ≤ T, ∀ w w' : PhaseSpace n d,
        ⟪hamOpA H t w - hamOpA H t w', w - w'⟫_ℝ ≤ -β₂ * ‖w - w'‖ ^ 2) ∧
      (∀ x x' : State n,
        β₂ * ‖x - x'‖ ^ 2 ≤ ⟪-phiGrad Φ x + phiGrad Φ x', x - x'⟫_ℝ)) := by rfl

/-- Definitional `↔` characterization of `SatisfiesAssu1NegMonotone`. -/
@[simp]
theorem satisfiesAssu1NegMonotone_iff {T : ℝ≥0} {H : ℝ≥0 → PhaseSpace n d → ℝ}
    {Φ : State n → ℝ} {β₂ : ℝ} :
    SatisfiesAssu1NegMonotone T H Φ β₂ ↔
      0 < β₂ ∧
      (∀ t ≤ T, ∀ w w' : PhaseSpace n d,
        ⟪hamOpA H t w - hamOpA H t w', w - w'⟫_ℝ ≤ -β₂ * ‖w - w'‖ ^ 2) ∧
      (∀ x x' : State n,
        β₂ * ‖x - x'‖ ^ 2 ≤ ⟪-phiGrad Φ x + phiGrad Φ x', x - x'⟫_ℝ) := by rfl

/-- Repaired Peng-Wu positive monotonicity condition compatible with convexity of $H$ in $(y, z)$
and convexity of $\Phi$ in $x$. -/
def SatisfiesAssu1PosMonotone (T : ℝ≥0) (H : ℝ≥0 → PhaseSpace n d → ℝ)
    (Φ : State n → ℝ) (β₂ : ℝ) : Prop :=
  0 < β₂ ∧
  (∀ t ≤ T, ∀ w w' : PhaseSpace n d,
    β₂ * ‖w - w'‖ ^ 2 ≤ ⟪hamOpA H t w - hamOpA H t w', w - w'⟫_ℝ) ∧
  (∀ x x' : State n,
    β₂ * ‖x - x'‖ ^ 2 ≤ ⟪phiGrad Φ x - phiGrad Φ x', x - x'⟫_ℝ)

/-- Definitional unfolding of `SatisfiesAssu1PosMonotone`. -/
theorem satisfiesAssu1PosMonotone_def (T : ℝ≥0) (H : ℝ≥0 → PhaseSpace n d → ℝ)
    (Φ : State n → ℝ) (β₂ : ℝ) :
    SatisfiesAssu1PosMonotone T H Φ β₂ =
      (0 < β₂ ∧
      (∀ t ≤ T, ∀ w w' : PhaseSpace n d,
        β₂ * ‖w - w'‖ ^ 2 ≤ ⟪hamOpA H t w - hamOpA H t w', w - w'⟫_ℝ) ∧
      (∀ x x' : State n,
        β₂ * ‖x - x'‖ ^ 2 ≤ ⟪phiGrad Φ x - phiGrad Φ x', x - x'⟫_ℝ)) := by rfl

/-- Definitional `↔` characterization of `SatisfiesAssu1PosMonotone`. -/
@[simp]
theorem satisfiesAssu1PosMonotone_iff {T : ℝ≥0} {H : ℝ≥0 → PhaseSpace n d → ℝ}
    {Φ : State n → ℝ} {β₂ : ℝ} :
    SatisfiesAssu1PosMonotone T H Φ β₂ ↔
      0 < β₂ ∧
      (∀ t ≤ T, ∀ w w' : PhaseSpace n d,
        β₂ * ‖w - w'‖ ^ 2 ≤ ⟪hamOpA H t w - hamOpA H t w', w - w'⟫_ℝ) ∧
      (∀ x x' : State n,
        β₂ * ‖x - x'‖ ^ 2 ≤ ⟪phiGrad Φ x - phiGrad Φ x', x - x'⟫_ℝ) := by rfl

end Assumption1

/-! ### 5. Legendre-Fenchel Transform, Optimal Control Problem, and Assumption 2 -/

section OptimalControl

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {n d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Pre-dual function $F(t, x, u, v, y, z) = \langle y, u \rangle + \langle z, v \rangle
- H(t, x, y, z)$. -/
def dualPreFunc (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0)
    (x u : State n) (v : MatrixSpace n d) (y : State n) (z : MatrixSpace n d) : ℝ :=
  ⟪y, u⟫_ℝ + ⟪z, v⟫_ℝ - H t (mkPhase x y z)

/-- Definitional unfolding of `dualPreFunc`. -/
theorem dualPreFunc_def (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0) :
    dualPreFunc H t = fun x u v y z ↦ ⟪y, u⟫_ℝ + ⟪z, v⟫_ℝ - H t (mkPhase x y z) := by rfl

/-- Pointwise evaluation of `dualPreFunc`. -/
@[simp]
theorem dualPreFunc_apply (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0)
    (x u : State n) (v : MatrixSpace n d) (y : State n) (z : MatrixSpace n d) :
    dualPreFunc H t x u v y z = ⟪y, u⟫_ℝ + ⟪z, v⟫_ℝ - H t (mkPhase x y z) := by rfl

/-- Legendre-Fenchel running cost $f(t, x, u, v) = \sup_{y, z} F(t, x, u, v, y, z)$. -/
def legendreCost (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0)
    (x u : State n) (v : MatrixSpace n d) : ℝ :=
  Convex.parametricFenchel
    (fun xp : State n × DualSpace n d ↦ H t (WithLp.toLp 2 xp)) (x, mkDual u v)

/-- Definitional unfolding of `legendreCost`. -/
theorem legendreCost_def (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0) :
    legendreCost H t = fun x u v ↦
      Convex.parametricFenchel
        (fun xp : State n × DualSpace n d ↦ H t (WithLp.toLp 2 xp)) (x, mkDual u v) := by rfl

/-- Pointwise evaluation of `legendreCost`. -/
theorem legendreCost_apply (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0)
    (x u : State n) (v : MatrixSpace n d) :
    legendreCost H t x u v =
      Convex.parametricFenchel
        (fun xp : State n × DualSpace n d ↦ H t (WithLp.toLp 2 xp)) (x, mkDual u v) := by rfl

/-- Extended Hamiltonian $h(t, x, u, v, y, z) = \langle y, u \rangle + \langle z, v \rangle
- f(t, x, u, v)$. -/
def extendedHamiltonian (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0)
    (x u : State n) (v : MatrixSpace n d) (y : State n) (z : MatrixSpace n d) : ℝ :=
  ⟪y, u⟫_ℝ + ⟪z, v⟫_ℝ - legendreCost H t x u v

/-- Definitional unfolding of `extendedHamiltonian`. -/
theorem extendedHamiltonian_def (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0) :
    extendedHamiltonian H t =
      fun x u v y z ↦ ⟪y, u⟫_ℝ + ⟪z, v⟫_ℝ - legendreCost H t x u v := by rfl

/-- Pointwise evaluation of `extendedHamiltonian`. -/
@[simp]
theorem extendedHamiltonian_apply (H : ℝ≥0 → PhaseSpace n d → ℝ) (t : ℝ≥0)
    (x u : State n) (v : MatrixSpace n d) (y : State n) (z : MatrixSpace n d) :
    extendedHamiltonian H t x u v y z = ⟪y, u⟫_ℝ + ⟪z, v⟫_ℝ - legendreCost H t x u v := by rfl

/-- Admissibility of a control pair `(u, v)`: every coordinate belongs to `BrownianIntegrable`. -/
def IsAdmissibleControl (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (u : ℝ≥0 → Ω → State n) (v : ℝ≥0 → Ω → MatrixSpace n d) : Prop :=
  (∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦ (u t ω).ofLp i)) ∧
  (∀ i : Fin n, ∀ j : Fin d, BrownianIntegrable ℱ P (fun t ω ↦ (v t ω).ofLp (i, j)))

/-- Definitional unfolding of `IsAdmissibleControl`. -/
theorem isAdmissibleControl_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (u : ℝ≥0 → Ω → State n) (v : ℝ≥0 → Ω → MatrixSpace n d) :
    IsAdmissibleControl ℱ P u v =
      ((∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦ (u t ω).ofLp i)) ∧
      (∀ i : Fin n, ∀ j : Fin d, BrownianIntegrable ℱ P (fun t ω ↦ (v t ω).ofLp (i, j)))) := by
  rfl

/-- Definitional `↔` characterization of `IsAdmissibleControl`. -/
@[simp]
theorem isAdmissibleControl_iff {u : ℝ≥0 → Ω → State n} {v : ℝ≥0 → Ω → MatrixSpace n d} :
    IsAdmissibleControl ℱ P u v ↔
      (∀ i : Fin n, BrownianIntegrable ℱ P (fun t ω ↦ (u t ω).ofLp i)) ∧
      (∀ i : Fin n, ∀ j : Fin d, BrownianIntegrable ℱ P (fun t ω ↦ (v t ω).ofLp (i, j))) := by
  rfl

/-- Controlled state trajectory $x_t = a + \int_0^t u_s\,ds + \int_0^t v_s\,dB_s$. -/
def controlledState (hB : IsFilteredIndepPreBrownian ℱ B P) (a : State n)
    (u : ℝ≥0 → Ω → State n) (v : ℝ≥0 → Ω → MatrixSpace n d) (t : ℝ≥0) (ω : Ω) : State n :=
  WithLp.toLp 2 fun i : Fin n ↦
    a.ofLp i + (∫ s in Set.Ioc 0 t, (u s ω).ofLp i ∂nnvolume) +
      ∑ j : Fin d, (hB.coord_isFilteredPreBrownianReal j).itoIntegral
        (fun s ω' ↦ (v s ω').ofLp (i, j)) t ω

/-- Definitional unfolding of `controlledState`. -/
theorem controlledState_def (hB : IsFilteredIndepPreBrownian ℱ B P) (a : State n)
    (u : ℝ≥0 → Ω → State n) (v : ℝ≥0 → Ω → MatrixSpace n d) :
    controlledState hB a u v = fun t ω ↦ WithLp.toLp 2 fun i : Fin n ↦
      a.ofLp i + (∫ s in Set.Ioc 0 t, (u s ω).ofLp i ∂nnvolume) +
        ∑ j : Fin d, (hB.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s ω' ↦ (v s ω').ofLp (i, j)) t ω := by rfl

/-- Coordinatewise evaluation of `controlledState`. -/
@[simp]
theorem controlledState_ofLp (hB : IsFilteredIndepPreBrownian ℱ B P) (a : State n)
    (u : ℝ≥0 → Ω → State n) (v : ℝ≥0 → Ω → MatrixSpace n d)
    (t : ℝ≥0) (ω : Ω) (i : Fin n) :
    (controlledState hB a u v t ω).ofLp i =
      a.ofLp i + (∫ s in Set.Ioc 0 t, (u s ω).ofLp i ∂nnvolume) +
        ∑ j : Fin d, (hB.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s ω' ↦ (v s ω').ofLp (i, j)) t ω := by rfl

private lemma memLp_integral_Ioc_of_brownianIntegrable [IsProbabilityMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) 2 P := by
  have hsq_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
    (hH.memLp_timeMeasure t).integrable_sq
  have hsq_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, (H s ω) ^ 2 ∂nnvolume) P := by
    simpa only [timeMeasure_eq_nnvolume_restrict] using hsq_prod.integral_prod_right
  have habs_meas : AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume) P := by
    have habs_prod : Integrable (fun p : ℝ≥0 × Ω ↦ |H p.1 p.2|) ((timeMeasure t).prod P) :=
      ((hH.memLp_timeMeasure t).integrable one_le_two).abs
    simpa only [timeMeasure_eq_nnvolume_restrict] using
      habs_prod.integral_prod_right.aestronglyMeasurable
  have hae_cs : ∀ᵐ ω ∂P,
      (∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume) ^ 2 ≤
        (t : ℝ) * ∫ s in Set.Ioc 0 t, (H s ω) ^ 2 ∂nnvolume := by
    filter_upwards [hsq_prod.prod_left_ae,
      ((hH.memLp_timeMeasure t).integrable one_le_two).prod_left_ae] with ω hωsq hωm
    exact sq_setIntegral_Ioc_abs_le
      ((memLp_two_iff_integrable_sq hωm.aestronglyMeasurable).mpr hωsq)
  have habs_lp : MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume) 2 P :=
    (memLp_two_iff_integrable_sq habs_meas).mpr
      ((hsq_int.const_mul (t : ℝ)).mono' (habs_meas.pow 2) (hae_cs.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω))
  have hmeas : AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) P :=
    (((isStronglyPredictable_integral_Ioc hH.isStronglyPredictable).stronglyAdapted t).mono
      (ℱ.le t)).aestronglyMeasurable
  refine habs_lp.mono hmeas (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ H s ω)

private lemma ae_continuous_integral_Ioc_of_brownianIntegrable [IsProbabilityMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) := by
  filter_upwards [hH.locallyBrownianIntegrable.ae_integrableOn] with ω hω
  exact continuous_integral_Ioc_of_forall_integrable hω

/-- The controlled state trajectory `controlledState hB a u v` is a vector multi-Brownian Itô
process with initial state `a`, drift `u`, and columnwise diffusion `matrixCol v`. -/
theorem isVectorMultiItoProcess_controlledState
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (a : State n) {u : ℝ≥0 → Ω → State n} {v : ℝ≥0 → Ω → MatrixSpace n d}
    (hadm : IsAdmissibleControl ℱ P u v) :
    IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j)
      (controlledState hB a u v) (fun _ ↦ a) u (fun j t ω ↦ matrixCol (v t ω) j) := by
  have := hB.isProbabilityMeasure
  intro i
  rw [isMultiItoProcess_iff]
  have hu := hadm.1 i
  have hv (j : Fin d) : BrownianIntegrable ℱ P (fun t ω ↦ (v t ω).ofLp (i, j)) := hadm.2 i j
  have hpred_c : IsStronglyPredictable ℱ (fun (_ : ℝ≥0) (_ : Ω) ↦ a.ofLp i) :=
    stronglyMeasurable_const
  have hpred_u : IsStronglyPredictable ℱ (fun t ω ↦ ∫ s in Set.Ioc 0 t, (u s ω).ofLp i ∂nnvolume) :=
    isStronglyPredictable_integral_Ioc hu.isStronglyPredictable
  have hpred_v : IsStronglyPredictable ℱ (fun t ω ↦
      ∑ j : Fin d, (hB.coord_isFilteredPreBrownianReal j).itoIntegral
        (fun s ω' ↦ (v s ω').ofLp (i, j)) t ω) := by
    simpa only [indepMultiIto_def] using
      hB.isStronglyPredictable_indepMultiIto hB_cont (H := fun j s ω ↦ (v s ω).ofLp (i, j)) hv
  have hcont_u := ae_continuous_integral_Ioc_of_brownianIntegrable hu
  have hcont_v : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦
      ∑ j : Fin d, (hB.coord_isFilteredPreBrownianReal j).itoIntegral
        (fun s ω' ↦ (v s ω').ofLp (i, j)) t ω) := by
    filter_upwards [hB.ae_continuous_indepMultiIto hB_cont
      (H := fun j s ω ↦ (v s ω).ofLp (i, j)) hv] with ω hc
    simpa only [indepMultiIto_apply] using hc
  have hcs_eq : (fun t ω ↦ (controlledState hB a u v t ω).ofLp i) =
      ((fun (_ : ℝ≥0) (_ : Ω) ↦ a.ofLp i) +
        fun t ω ↦ ∫ s in Set.Ioc 0 t, (u s ω).ofLp i ∂nnvolume) +
        fun t ω ↦ ∑ j : Fin d, (hB.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s ω' ↦ (v s ω').ofLp (i, j)) t ω := by
    ext t ω; rfl
  refine ⟨stronglyMeasurable_const, memLp_const _, ?_, ?_, ?_, hu, hv, ?_⟩
  · rw [hcs_eq]; exact (hpred_c.add hpred_u).add hpred_v
  · filter_upwards [hcont_u, hcont_v] with ω hcu hcv
    have heq : (fun t : ℝ≥0 ↦ (controlledState hB a u v t ω).ofLp i) =
        ((fun _ : ℝ≥0 ↦ a.ofLp i) +
          fun t ↦ ∫ s in Set.Ioc 0 t, (u s ω).ofLp i ∂nnvolume) +
          fun t ↦ ∑ j : Fin d, (hB.coord_isFilteredPreBrownianReal j).itoIntegral
            (fun s ω' ↦ (v s ω').ofLp (i, j)) t ω := by
      ext t; rfl
    rw [heq]; exact (continuous_const.add hcu).add hcv
  · intro t
    have hlp_u := memLp_integral_Ioc_of_brownianIntegrable hu t
    have hlp_v : MemLp (fun ω ↦ ∑ j : Fin d, (hB.coord_isFilteredPreBrownianReal j).itoIntegral
        (fun s ω' ↦ (v s ω').ofLp (i, j)) t ω) 2 P := by
      have hm := hB.memLp_indepMultiIto hB_cont (H := fun j s ω ↦ (v s ω).ofLp (i, j)) hv t
      rwa [show indepMultiIto hB (fun j s ω ↦ (v s ω).ofLp (i, j)) t =
          fun ω ↦ ∑ j : Fin d, (hB.coord_isFilteredPreBrownianReal j).itoIntegral
            (fun s ω' ↦ (v s ω').ofLp (i, j)) t ω from funext fun ω ↦ indepMultiIto_apply _ _ _ _]
        at hm
    have heq : (fun ω ↦ (controlledState hB a u v t ω).ofLp i) =
        ((fun _ : Ω ↦ a.ofLp i) +
          fun ω ↦ ∫ s in Set.Ioc 0 t, (u s ω).ofLp i ∂nnvolume) +
          fun ω ↦ ∑ j : Fin d, (hB.coord_isFilteredPreBrownianReal j).itoIntegral
            (fun s ω' ↦ (v s ω').ofLp (i, j)) t ω := by
      ext ω; rfl
    rw [heq]; exact ((memLp_const (a.ofLp i)).add hlp_u).add hlp_v
  · intro t
    exact Filter.EventuallyEq.rfl

/-- Stochastic optimal control cost functional
$J(u, v) = \mathbb{E}\bigl[\int_0^T f(t, x_t, u_t, v_t)\,dt + \Phi(x_T)\bigr]$. -/
def costFunctional (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ≥0) (a : State n) (H : ℝ≥0 → PhaseSpace n d → ℝ) (Φ : State n → ℝ)
    (u : ℝ≥0 → Ω → State n) (v : ℝ≥0 → Ω → MatrixSpace n d) : ℝ :=
  ∫ ω, ((∫ t in Set.Ioc 0 T,
    legendreCost H t (controlledState hB a u v t ω) (u t ω) (v t ω) ∂nnvolume) +
    Φ (controlledState hB a u v T ω)) ∂P

/-- Definitional unfolding of `costFunctional`. -/
theorem costFunctional_def (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ≥0) (a : State n) (H : ℝ≥0 → PhaseSpace n d → ℝ) (Φ : State n → ℝ) :
    costFunctional hB T a H Φ = fun u v ↦
      ∫ ω, ((∫ t in Set.Ioc 0 T,
        legendreCost H t (controlledState hB a u v t ω) (u t ω) (v t ω) ∂nnvolume) +
        Φ (controlledState hB a u v T ω)) ∂P := by rfl

/-- Pointwise evaluation of `costFunctional`. -/
theorem costFunctional_apply (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ≥0) (a : State n) (H : ℝ≥0 → PhaseSpace n d → ℝ) (Φ : State n → ℝ)
    (u : ℝ≥0 → Ω → State n) (v : ℝ≥0 → Ω → MatrixSpace n d) :
    costFunctional hB T a H Φ u v =
      ∫ ω, ((∫ t in Set.Ioc 0 T,
        legendreCost H t (controlledState hB a u v t ω) (u t ω) (v t ω) ∂nnvolume) +
        Φ (controlledState hB a u v T ω)) ∂P := by rfl

/-- Optimal control predicate: `(uStar, vStar)` is admissible and minimizes `costFunctional`. -/
def IsOptimalControl (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ≥0) (a : State n) (H : ℝ≥0 → PhaseSpace n d → ℝ) (Φ : State n → ℝ)
    (uStar : ℝ≥0 → Ω → State n) (vStar : ℝ≥0 → Ω → MatrixSpace n d) : Prop :=
  IsAdmissibleControl ℱ P uStar vStar ∧
  ∀ u v, IsAdmissibleControl ℱ P u v →
    costFunctional hB T a H Φ uStar vStar ≤ costFunctional hB T a H Φ u v

/-- Definitional unfolding of `IsOptimalControl`. -/
theorem isOptimalControl_def (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ≥0) (a : State n) (H : ℝ≥0 → PhaseSpace n d → ℝ) (Φ : State n → ℝ)
    (uStar : ℝ≥0 → Ω → State n) (vStar : ℝ≥0 → Ω → MatrixSpace n d) :
    IsOptimalControl hB T a H Φ uStar vStar =
      (IsAdmissibleControl ℱ P uStar vStar ∧
      ∀ u v, IsAdmissibleControl ℱ P u v →
        costFunctional hB T a H Φ uStar vStar ≤ costFunctional hB T a H Φ u v) := by rfl

/-- Definitional `↔` characterization of `IsOptimalControl`. -/
@[simp]
theorem isOptimalControl_iff {hB : IsFilteredIndepPreBrownian ℱ B P}
    {T : ℝ≥0} {a : State n} {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ}
    {uStar : ℝ≥0 → Ω → State n} {vStar : ℝ≥0 → Ω → MatrixSpace n d} :
    IsOptimalControl hB T a H Φ uStar vStar ↔
      IsAdmissibleControl ℱ P uStar vStar ∧
      ∀ u v, IsAdmissibleControl ℱ P u v →
        costFunctional hB T a H Φ uStar vStar ≤ costFunctional hB T a H Φ u v := by rfl

/-- Assumption 2: $C^1$-regularity and linear gradient growth of the running cost $f$. -/
def SatisfiesAssu2 (T : ℝ≥0) (f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ) (C : ℝ) : Prop :=
  0 < C ∧
  (∀ t ≤ T, ContDiff ℝ 1 (fun w : PhaseSpace n d ↦ f t (phaseX w) (phaseY w) (phaseZ w))) ∧
  (∀ t ≤ T, ∀ x u v, ‖gradient (fun x' ↦ f t x' u v) x‖ ≤ C * (‖x‖ + ‖u‖ + ‖v‖ + 1)) ∧
  (∀ t ≤ T, ∀ x u v, ‖gradient (fun u' ↦ f t x u' v) u‖ ≤ C * (‖x‖ + ‖u‖ + ‖v‖ + 1)) ∧
  (∀ t ≤ T, ∀ x u v, ‖gradient (fun v' ↦ f t x u v') v‖ ≤ C * (‖x‖ + ‖u‖ + ‖v‖ + 1)) ∧
  (∀ t ≤ T, |f t 0 0 0| ≤ C)

/-- Definitional unfolding of `SatisfiesAssu2`. -/
theorem satisfiesAssu2_def (T : ℝ≥0) (f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ) (C : ℝ) :
    SatisfiesAssu2 T f C =
      (0 < C ∧
      (∀ t ≤ T, ContDiff ℝ 1 (fun w : PhaseSpace n d ↦ f t (phaseX w) (phaseY w) (phaseZ w))) ∧
      (∀ t ≤ T, ∀ x u v, ‖gradient (fun x' ↦ f t x' u v) x‖ ≤ C * (‖x‖ + ‖u‖ + ‖v‖ + 1)) ∧
      (∀ t ≤ T, ∀ x u v, ‖gradient (fun u' ↦ f t x u' v) u‖ ≤ C * (‖x‖ + ‖u‖ + ‖v‖ + 1)) ∧
      (∀ t ≤ T, ∀ x u v, ‖gradient (fun v' ↦ f t x u v') v‖ ≤ C * (‖x‖ + ‖u‖ + ‖v‖ + 1)) ∧
      (∀ t ≤ T, |f t 0 0 0| ≤ C)) := by rfl

/-- Definitional `↔` characterization of `SatisfiesAssu2`. -/
@[simp]
theorem satisfiesAssu2_iff {T : ℝ≥0} {f : ℝ≥0 → State n → State n → MatrixSpace n d → ℝ} {C : ℝ} :
    SatisfiesAssu2 T f C ↔
      0 < C ∧
      (∀ t ≤ T, ContDiff ℝ 1 (fun w : PhaseSpace n d ↦ f t (phaseX w) (phaseY w) (phaseZ w))) ∧
      (∀ t ≤ T, ∀ x u v, ‖gradient (fun x' ↦ f t x' u v) x‖ ≤ C * (‖x‖ + ‖u‖ + ‖v‖ + 1)) ∧
      (∀ t ≤ T, ∀ x u v, ‖gradient (fun u' ↦ f t x u' v) u‖ ≤ C * (‖x‖ + ‖u‖ + ‖v‖ + 1)) ∧
      (∀ t ≤ T, ∀ x u v, ‖gradient (fun v' ↦ f t x u v') v‖ ≤ C * (‖x‖ + ‖u‖ + ‖v‖ + 1)) ∧
      (∀ t ≤ T, |f t 0 0 0| ≤ C) := by rfl

end OptimalControl

/-! ### 6. Convexity and Superlinearity Bridge from Strong Monotonicity -/

section ConvexityBridge

/-- Under Assumption 1 (repaired positive monotonicity) and $C^2$ regularity of $H(t, \cdot)$,
every dual fiber $yz \mapsto H(t, x, yz)$ is locally uniformly convex and superlinear. -/
theorem isLocallyUniformlyConvex_and_isSuperlinear_of_posMonotone
    {n d : ℕ} {T : ℝ≥0} {H : ℝ≥0 → PhaseSpace n d → ℝ} {Φ : State n → ℝ} {β₂ : ℝ}
    (hmono : SatisfiesAssu1PosMonotone T H Φ β₂)
    {t : ℝ≥0} (ht : t ≤ T) (hH_cd : ContDiff ℝ 2 (H t)) (x : State n) :
    Dynamics.IsLocallyUniformlyConvex (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz))) ∧
      Dynamics.IsSuperlinear (fun yz : DualSpace n d ↦ H t (WithLp.toLp 2 (x, yz))) := by
  let g : DualSpace n d → ℝ := fun yz ↦ H t (WithLp.toLp 2 (x, yz))
  have haff_cd : ContDiff ℝ 2 (fun yz : DualSpace n d ↦ WithLp.toLp 2 (x, yz)) := by
    have h1 : (fun yz : DualSpace n d ↦ WithLp.toLp 2 (x, yz)) =
        fun yz ↦ WithLp.toLp 2 (x, (0 : DualSpace n d)) + phaseDualInrCLM n d yz := by
      ext yz
      exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
    rw [h1]
    exact contDiff_const.add (phaseDualInrCLM n d).contDiff
  have hg_cd : ContDiff ℝ 2 g := hH_cd.comp haff_cd
  have hg_mono : ∀ p q : DualSpace n d,
      β₂ * ‖p - q‖ ^ 2 ≤ ⟪gradient g p - gradient g q, p - q⟫_ℝ := by
    intro p q
    have hgp : gradient g p =
        mkDual (hamGradY H t x (dualY p) (dualZ p)) (hamGradZ H t x (dualY p) (dualZ p)) := by
      have h := hamGradYZ_mkDual (H := H) (t := t) (x := x) (y := dualY p) (z := dualZ p)
        (by simpa [mkDual_eta] using hg_cd.differentiable (by norm_num) p)
      simpa [hamGradYZ_apply, mkDual_eta] using h
    have hgq : gradient g q =
        mkDual (hamGradY H t x (dualY q) (dualZ q)) (hamGradZ H t x (dualY q) (dualZ q)) := by
      have h := hamGradYZ_mkDual (H := H) (t := t) (x := x) (y := dualY q) (z := dualZ q)
        (by simpa [mkDual_eta] using hg_cd.differentiable (by norm_num) q)
      simpa [hamGradYZ_apply, mkDual_eta] using h
    have hA := hmono.2.1 t ht (mkPhase x (dualY p) (dualZ p)) (mkPhase x (dualY q) (dualZ q))
    rw [hamOpA_apply, hamOpA_apply, phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase,
      phaseX_mkPhase, phaseY_mkPhase, phaseZ_mkPhase, ← mkPhase_sub, ← mkPhase_sub,
      sub_self, norm_sq_mkPhase, norm_zero, sq, mul_zero, zero_add,
      inner_mkPhase, inner_zero_right, zero_add] at hA
    rw [hgp, hgq, ← mkDual_sub, ← mkDual_eta p, ← mkDual_eta q, ← mkDual_sub,
      norm_sq_mkDual, inner_mkDual]
    exact hA
  exact ⟨Convex.isLocallyUniformlyConvex_of_strongMono_gradient hg_cd hmono.1 hg_mono,
    Convex.isSuperlinear_of_strongMono_gradient
      (hg_cd.differentiable (by norm_num)) hmono.1 hg_mono⟩

end ConvexityBridge

end Papers.arxiv_2111_02636
