module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Bruna, M. Burger, A. Esposito, S. M.
   Schulz, "Phase Separation in Systems of Interacting Active Brownian Particles",
   arXiv:2110.07054 (v4), https://arxiv.org/abs/2110.07054. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07054.Models

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2110_07054.EntropyDissipation

/-!
# Non-Dimensional Rescaling of Macroscopic Active Brownian Models (Models 1–4)

This module formalizes Section 2.5 of *Phase Separation in Systems of Interacting Active Brownian
Particles* (`arXiv:2110.07054v4`), verified under standard Lean axioms.

## Main declarations

* Lifted operators (`liftDivX`, `liftLaplacianX`, `liftLaplacianTheta`,
  `unrescaledModel1RHS_lift`–`unrescaledModel4RHS_lift`, `liftModel1RHS`–`liftModel4RHS`,
  `liftModel1RHSBox`), density/polarisation scaling (`liftSpaceDensity_scale`,
  `liftPolarisation_scale`, `liftSpaceDensity_rescale`, `liftPolarisation_rescale`), and
  diffusivity ratio `phenomDiffusivity_div_eq_canonicalDe`.
* Exact rescaling identities (`unrescaledModel1RHS_rescale`–`unrescaledModel4RHS_rescale`,
  `unrescaledModel1RHS_rescale_lebesgue`, `integral_liftSpaceDensity_rescale`,
  `integral_liftPhase_rescale`).
* General `C²` discrepancy identity `unrescaledModel1RHS_rescale_sqrt_diff` (explicit
  counterexample and radial repulsive bump witnesses live in
  `Papers.arxiv_2110_07054.CoarseGrainingRescaleWitness`).

## Source correspondence

* `p1_arxivF.tex` (`arXiv:2110.07054v4`, Section 2.1 & Section 2.5):
  lines 240–258, lines 517–537 (`\label{sec:rescale}`, `\label{model1_c}`–`\label{model4_c}`).

## Formalization Notes

* In Section 2.5, `u_hat(x_hat) = u(x) / √(D_R D_T)` holds when
  `D_T = D_R` and otherwise leaves a discrepancy proportional to the interaction divergence
  (`unrescaledModel1RHS_rescale_sqrt_diff`); consistent scalings are `u / D_T` (Haar-normalized)
  or `u / D_R` (with `L²` spatial Jacobian). Explicit refutation and radial repulsive bump
  witnesses for `D_T ≠ D_R` are in `Papers.arxiv_2110_07054.CoarseGrainingRescaleWitness`.
-/

public section
noncomputable section
namespace Papers.arxiv_2110_07054

open AddCircle Filter MeasureTheory Real Set Topology TauCeti.UnitAddTorus
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace

/-! ### Non-Dimensional Rescaling of Models 1–4 -/

/-- Lifted spatial coordinate partial derivative `∂_i g(x)` on `Fin 2 → ℝ`. -/
def liftSpatialPartDeriv (g : (Fin 2 → ℝ) → ℝ) (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ g (Function.update x i s)) (x i)
@[simp, grind =] theorem liftSpatialPartDeriv_apply (g : (Fin 2 → ℝ) → ℝ) (i : Fin 2)
    (x : Fin 2 → ℝ) :
    liftSpatialPartDeriv g i x = deriv (fun s : ℝ ↦ g (Function.update x i s)) (x i) := by rfl

/-- Lifted spatial gradient `∇_x g(x)` on `Fin 2 → ℝ`. -/
def liftSpatialGrad (g : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : Vec2 :=
  WithLp.toLp 2 fun i ↦ liftSpatialPartDeriv g i x
@[simp, grind =] theorem liftSpatialGrad_apply_coord (g : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ)
    (i : Fin 2) : (liftSpatialGrad g x).ofLp i = liftSpatialPartDeriv g i x := by rfl

/-- Lifted spatial divergence `∇_x · F(x)` on `Fin 2 → ℝ`. -/
def liftSpatialDiv (F : (Fin 2 → ℝ) → Vec2) (x : Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin 2, liftSpatialPartDeriv (fun y ↦ (F y).ofLp i) i x
@[simp, grind =] theorem liftSpatialDiv_apply (F : (Fin 2 → ℝ) → Vec2) (x : Fin 2 → ℝ) :
    liftSpatialDiv F x = ∑ i : Fin 2, liftSpatialPartDeriv (fun y ↦ (F y).ofLp i) i x := by rfl

/-- Lifted spatial Laplacian `Δ_x g(x)` on `Fin 2 → ℝ`. -/
def liftSpatialLaplacian (g : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  liftSpatialDiv (liftSpatialGrad g) x
@[simp, grind =] theorem liftSpatialLaplacian_apply (g : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    liftSpatialLaplacian g x =
      ∑ i : Fin 2, liftSpatialPartDeriv (liftSpatialPartDeriv g i) i x := by rfl

/-- Lifted spatial gradient `∇_x f(x, θ)` on `(Fin 2 → ℝ) × ℝ`. -/
def liftGradX (f : ((Fin 2 → ℝ) × ℝ) → ℝ) (q : (Fin 2 → ℝ) × ℝ) : Vec2 :=
  liftSpatialGrad (fun x ↦ f (x, q.2)) q.1
@[simp, grind =] theorem liftGradX_apply_coord (f : ((Fin 2 → ℝ) × ℝ) → ℝ) (q : (Fin 2 → ℝ) × ℝ)
    (i : Fin 2) :
    (liftGradX f q).ofLp i = liftSpatialPartDeriv (fun x ↦ f (x, q.2)) i q.1 := by rfl

/-- Lifted spatial divergence `∇_x · F(x, θ)` on `(Fin 2 → ℝ) × ℝ`. -/
def liftDivX (F : ((Fin 2 → ℝ) × ℝ) → Vec2) (q : (Fin 2 → ℝ) × ℝ) : ℝ :=
  liftSpatialDiv (fun x ↦ F (x, q.2)) q.1
@[simp, grind =] theorem liftDivX_apply (F : ((Fin 2 → ℝ) × ℝ) → Vec2) (q : (Fin 2 → ℝ) × ℝ) :
    liftDivX F q =
      ∑ i : Fin 2, liftSpatialPartDeriv (fun x ↦ (F (x, q.2)).ofLp i) i q.1 := by rfl

/-- Lifted spatial Laplacian `Δ_x f(x, θ)` on `(Fin 2 → ℝ) × ℝ`. -/
def liftLaplacianX (f : ((Fin 2 → ℝ) × ℝ) → ℝ) (q : (Fin 2 → ℝ) × ℝ) : ℝ :=
  liftSpatialLaplacian (fun x ↦ f (x, q.2)) q.1
@[simp, grind =] theorem liftLaplacianX_apply (f : ((Fin 2 → ℝ) × ℝ) → ℝ) (q : (Fin 2 → ℝ) × ℝ) :
    liftLaplacianX f q = ∑ i : Fin 2,
      liftSpatialPartDeriv (liftSpatialPartDeriv (fun x ↦ f (x, q.2)) i) i q.1 := by rfl

/-- Lifted first angular derivative `∂_θ f(x, θ)` on `(Fin 2 → ℝ) × ℝ`. -/
def liftDerivTheta (f : ((Fin 2 → ℝ) × ℝ) → ℝ) (q : (Fin 2 → ℝ) × ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ f (q.1, s)) q.2
@[simp, grind =] theorem liftDerivTheta_apply (f : ((Fin 2 → ℝ) × ℝ) → ℝ) (q : (Fin 2 → ℝ) × ℝ) :
    liftDerivTheta f q = deriv (fun s : ℝ ↦ f (q.1, s)) q.2 := by rfl

/-- Lifted angular Laplacian `∂_θ² f(x, θ)` on `(Fin 2 → ℝ) × ℝ`. -/
def liftLaplacianTheta (f : ((Fin 2 → ℝ) × ℝ) → ℝ) (q : (Fin 2 → ℝ) × ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ liftDerivTheta f (q.1, s)) q.2
@[simp, grind =] theorem liftLaplacianTheta_apply (f : ((Fin 2 → ℝ) × ℝ) → ℝ)
    (q : (Fin 2 → ℝ) × ℝ) :
    liftLaplacianTheta f q = deriv (fun s : ℝ ↦ liftDerivTheta f (q.1, s)) q.2 := by rfl

/-- Lifted spatial density `ρ(x) = ∫_0^{2π} f(x, θ) dθ`. -/
def liftSpaceDensity (f : ((Fin 2 → ℝ) × ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), f (x, θ)
@[simp, grind =] theorem liftSpaceDensity_apply (f : ((Fin 2 → ℝ) × ℝ) → ℝ) (x : Fin 2 → ℝ) :
    liftSpaceDensity f x = ∫ θ in (0 : ℝ)..(2 * Real.pi), f (x, θ) := by rfl

/-- Lifted polarisation `p(x) = ∫_0^{2π} f(x, θ) e(θ) dθ`. -/
def liftPolarisation (f : ((Fin 2 → ℝ) × ℝ) → ℝ) (x : Fin 2 → ℝ) : Vec2 :=
  WithLp.toLp 2 fun i ↦
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f (x, θ) * (orientationVec (θ : AngleCircle)).ofLp i
@[simp, grind =] theorem liftPolarisation_apply_coord (f : ((Fin 2 → ℝ) × ℝ) → ℝ) (x : Fin 2 → ℝ)
    (i : Fin 2) : (liftPolarisation f x).ofLp i =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (x, θ) * (orientationVec (θ : AngleCircle)).ofLp i := by
  rfl

/-- Periodic box convolution `(u ∗_{[0,P]²} r)(x)` with Lebesgue measure `dy`. -/
def liftBoxConv (P : ℝ) (u r : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  ∫ y₀ in (0 : ℝ)..P, ∫ y₁ in (0 : ℝ)..P, u (x - ![y₀, y₁]) * r ![y₀, y₁]
@[simp, grind =] theorem liftBoxConv_apply (P : ℝ) (u r : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    liftBoxConv P u r x =
      ∫ y₀ in (0 : ℝ)..P, ∫ y₁ in (0 : ℝ)..P, u (x - ![y₀, y₁]) * r ![y₀, y₁] := by rfl

/-- Haar-normalized periodic box convolution `P⁻² ∫_{[0,P]²} u(x - y) r(y) dy`. -/
def liftNormBoxConv (P : ℝ) (u r : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  P⁻¹ ^ 2 * liftBoxConv P u r x
@[simp, grind =] theorem liftNormBoxConv_apply (P : ℝ) (u r : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    liftNormBoxConv P u r x = P⁻¹ ^ 2 * liftBoxConv P u r x := by rfl

/-- Unrescaled lifted Model 1 RHS on `(Fin 2 → ℝ) × ℝ`. -/
def unrescaledModel1RHS_lift (v₀ DT DR : ℝ) (u : (Fin 2 → ℝ) → ℝ)
    (f : ((Fin 2 → ℝ) × ℝ) → ℝ) (q : (Fin 2 → ℝ) × ℝ) : ℝ :=
  -v₀ * liftDivX (fun η ↦ f η • orientationVec (η.2 : AngleCircle)) q +
    DT * liftLaplacianX f q + DR * liftLaplacianTheta f q +
    liftDivX (fun η ↦ f η • liftSpatialGrad (liftBoxConv 1 u (liftSpaceDensity f)) η.1) q
@[simp, grind =] theorem unrescaledModel1RHS_lift_apply (v₀ DT DR : ℝ) (u : (Fin 2 → ℝ) → ℝ)
    (f : ((Fin 2 → ℝ) × ℝ) → ℝ) (q : (Fin 2 → ℝ) × ℝ) :
    unrescaledModel1RHS_lift v₀ DT DR u f q = -v₀ * liftDivX (fun η ↦
        f η • orientationVec (η.2 : AngleCircle)) q + DT * liftLaplacianX f q +
      DR * liftLaplacianTheta f q + liftDivX (fun η ↦
        f η • liftSpatialGrad (liftBoxConv 1 u (liftSpaceDensity f)) η.1) q := by rfl

/-- Unrescaled lifted Model 2 RHS on `(Fin 2 → ℝ) × ℝ`. -/
def unrescaledModel2RHS_lift (v₀ De DR φ : ℝ) (f : ((Fin 2 → ℝ) × ℝ) → ℝ)
    (q : (Fin 2 → ℝ) × ℝ) : ℝ :=
  -v₀ * liftDivX (fun η ↦
      (f η * (1 - φ * liftSpaceDensity f η.1)) • orientationVec (η.2 : AngleCircle)) q +
    De * liftLaplacianX f q + DR * liftLaplacianTheta f q
@[simp, grind =] theorem unrescaledModel2RHS_lift_apply (v₀ De DR φ : ℝ)
    (f : ((Fin 2 → ℝ) × ℝ) → ℝ) (q : (Fin 2 → ℝ) × ℝ) :
    unrescaledModel2RHS_lift v₀ De DR φ f q = -v₀ * liftDivX (fun η ↦
        (f η * (1 - φ * liftSpaceDensity f η.1)) • orientationVec (η.2 : AngleCircle)) q +
      De * liftLaplacianX f q + DR * liftLaplacianTheta f q := by rfl

/-- Unrescaled lifted Model 3 RHS on `(Fin 2 → ℝ) × ℝ`. -/
def unrescaledModel3RHS_lift (v₀ DT DR φ : ℝ) (f : ((Fin 2 → ℝ) × ℝ) → ℝ)
    (q : (Fin 2 → ℝ) × ℝ) : ℝ :=
  -v₀ * liftDivX (fun η ↦ (f η * (1 - φ * liftSpaceDensity f η.1)) •
      orientationVec (η.2 : AngleCircle) + (φ * f η) • liftPolarisation f η.1) q +
    DT * liftDivX (fun η ↦ (1 - φ * liftSpaceDensity f η.1) • liftGradX f η +
      (3 * φ * f η) • liftSpatialGrad (liftSpaceDensity f) η.1) q + DR * liftLaplacianTheta f q
@[simp, grind =] theorem unrescaledModel3RHS_lift_apply (v₀ DT DR φ : ℝ)
    (f : ((Fin 2 → ℝ) × ℝ) → ℝ) (q : (Fin 2 → ℝ) × ℝ) :
    unrescaledModel3RHS_lift v₀ DT DR φ f q = -v₀ * liftDivX (fun η ↦
        (f η * (1 - φ * liftSpaceDensity f η.1)) • orientationVec (η.2 : AngleCircle) +
          (φ * f η) • liftPolarisation f η.1) q + DT * liftDivX (fun η ↦
        (1 - φ * liftSpaceDensity f η.1) • liftGradX f η +
          (3 * φ * f η) • liftSpatialGrad (liftSpaceDensity f) η.1) q +
      DR * liftLaplacianTheta f q := by rfl

/-- Unrescaled lifted Model 4 RHS on `(Fin 2 → ℝ) × ℝ`. -/
def unrescaledModel4RHS_lift (v₀ DT DR φ : ℝ) (f : ((Fin 2 → ℝ) × ℝ) → ℝ)
    (q : (Fin 2 → ℝ) × ℝ) : ℝ :=
  -v₀ * liftDivX (fun η ↦
      (f η * (1 - φ * liftSpaceDensity f η.1)) • orientationVec (η.2 : AngleCircle)) q +
    DT * liftDivX (fun η ↦ (1 - φ * liftSpaceDensity f η.1) • liftGradX f η +
      (φ * f η) • liftSpatialGrad (liftSpaceDensity f) η.1) q + DR * liftLaplacianTheta f q
@[simp, grind =] theorem unrescaledModel4RHS_lift_apply (v₀ DT DR φ : ℝ)
    (f : ((Fin 2 → ℝ) × ℝ) → ℝ) (q : (Fin 2 → ℝ) × ℝ) :
    unrescaledModel4RHS_lift v₀ DT DR φ f q = -v₀ * liftDivX (fun η ↦
        (f η * (1 - φ * liftSpaceDensity f η.1)) • orientationVec (η.2 : AngleCircle)) q +
      DT * liftDivX (fun η ↦ (1 - φ * liftSpaceDensity f η.1) • liftGradX f η +
        (φ * f η) • liftSpatialGrad (liftSpaceDensity f) η.1) q +
      DR * liftLaplacianTheta f q := by rfl

/-- Non-dimensional rescaled lifted Model 1 RHS (`M1`) with Haar-normalized period convolution. -/
def liftModel1RHS (P Pe : ℝ) (u : (Fin 2 → ℝ) → ℝ) (f : ((Fin 2 → ℝ) × ℝ) → ℝ)
    (q : (Fin 2 → ℝ) × ℝ) : ℝ :=
  -Pe * liftDivX (fun η ↦ f η • orientationVec (η.2 : AngleCircle)) q +
    liftLaplacianX f q + liftLaplacianTheta f q +
    liftDivX (fun η ↦ f η • liftSpatialGrad (liftNormBoxConv P u (liftSpaceDensity f)) η.1) q
@[simp, grind =] theorem liftModel1RHS_apply (P Pe : ℝ) (u : (Fin 2 → ℝ) → ℝ)
    (f : ((Fin 2 → ℝ) × ℝ) → ℝ) (q : (Fin 2 → ℝ) × ℝ) :
    liftModel1RHS P Pe u f q = -Pe * liftDivX (fun η ↦
        f η • orientationVec (η.2 : AngleCircle)) q + liftLaplacianX f q + liftLaplacianTheta f q +
      liftDivX (fun η ↦
        f η • liftSpatialGrad (liftNormBoxConv P u (liftSpaceDensity f)) η.1) q := by rfl

/-- Non-dimensional rescaled lifted Model 1 RHS (`M1`) with Lebesgue box convolution. -/
def liftModel1RHSBox (P Pe : ℝ) (u : (Fin 2 → ℝ) → ℝ) (f : ((Fin 2 → ℝ) × ℝ) → ℝ)
    (q : (Fin 2 → ℝ) × ℝ) : ℝ :=
  -Pe * liftDivX (fun η ↦ f η • orientationVec (η.2 : AngleCircle)) q +
    liftLaplacianX f q + liftLaplacianTheta f q +
    liftDivX (fun η ↦ f η • liftSpatialGrad (liftBoxConv P u (liftSpaceDensity f)) η.1) q
@[simp, grind =] theorem liftModel1RHSBox_apply (P Pe : ℝ) (u : (Fin 2 → ℝ) → ℝ)
    (f : ((Fin 2 → ℝ) × ℝ) → ℝ) (q : (Fin 2 → ℝ) × ℝ) :
    liftModel1RHSBox P Pe u f q = -Pe * liftDivX (fun η ↦
        f η • orientationVec (η.2 : AngleCircle)) q + liftLaplacianX f q + liftLaplacianTheta f q +
      liftDivX (fun η ↦
        f η • liftSpatialGrad (liftBoxConv P u (liftSpaceDensity f)) η.1) q := by rfl

/-- Non-dimensional rescaled lifted Model 2 RHS (`M2`). -/
def liftModel2RHS (Pe DeHat : ℝ) (f : ((Fin 2 → ℝ) × ℝ) → ℝ) (q : (Fin 2 → ℝ) × ℝ) : ℝ :=
  -Pe * liftDivX (fun η ↦
      (f η * (1 - liftSpaceDensity f η.1)) • orientationVec (η.2 : AngleCircle)) q +
    DeHat * liftLaplacianX f q + liftLaplacianTheta f q
@[simp, grind =] theorem liftModel2RHS_apply (Pe DeHat : ℝ) (f : ((Fin 2 → ℝ) × ℝ) → ℝ)
    (q : (Fin 2 → ℝ) × ℝ) :
    liftModel2RHS Pe DeHat f q = -Pe * liftDivX (fun η ↦
        (f η * (1 - liftSpaceDensity f η.1)) • orientationVec (η.2 : AngleCircle)) q +
      DeHat * liftLaplacianX f q + liftLaplacianTheta f q := by rfl

/-- Non-dimensional rescaled lifted Model 3 RHS (`M3`). -/
def liftModel3RHS (Pe : ℝ) (f : ((Fin 2 → ℝ) × ℝ) → ℝ) (q : (Fin 2 → ℝ) × ℝ) : ℝ :=
  -Pe * liftDivX (fun η ↦ (f η * (1 - liftSpaceDensity f η.1)) •
      orientationVec (η.2 : AngleCircle) + f η • liftPolarisation f η.1) q +
    liftDivX (fun η ↦ (1 - liftSpaceDensity f η.1) • liftGradX f η +
      (3 * f η) • liftSpatialGrad (liftSpaceDensity f) η.1) q + liftLaplacianTheta f q
@[simp, grind =] theorem liftModel3RHS_apply (Pe : ℝ) (f : ((Fin 2 → ℝ) × ℝ) → ℝ)
    (q : (Fin 2 → ℝ) × ℝ) :
    liftModel3RHS Pe f q = -Pe * liftDivX (fun η ↦ (f η * (1 - liftSpaceDensity f η.1)) •
        orientationVec (η.2 : AngleCircle) + f η • liftPolarisation f η.1) q +
      liftDivX (fun η ↦ (1 - liftSpaceDensity f η.1) • liftGradX f η +
        (3 * f η) • liftSpatialGrad (liftSpaceDensity f) η.1) q +
      liftLaplacianTheta f q := by rfl

/-- Non-dimensional rescaled lifted Model 4 RHS (`M4`). -/
def liftModel4RHS (Pe : ℝ) (f : ((Fin 2 → ℝ) × ℝ) → ℝ) (q : (Fin 2 → ℝ) × ℝ) : ℝ :=
  -Pe * liftDivX (fun η ↦
      (f η * (1 - liftSpaceDensity f η.1)) • orientationVec (η.2 : AngleCircle)) q +
    liftDivX (fun η ↦ (1 - liftSpaceDensity f η.1) • liftGradX f η +
      f η • liftSpatialGrad (liftSpaceDensity f) η.1) q + liftLaplacianTheta f q
@[simp, grind =] theorem liftModel4RHS_apply (Pe : ℝ) (f : ((Fin 2 → ℝ) × ℝ) → ℝ)
    (q : (Fin 2 → ℝ) × ℝ) :
    liftModel4RHS Pe f q = -Pe * liftDivX (fun η ↦
        (f η * (1 - liftSpaceDensity f η.1)) • orientationVec (η.2 : AngleCircle)) q +
      liftDivX (fun η ↦ (1 - liftSpaceDensity f η.1) • liftGradX f η +
        f η • liftSpatialGrad (liftSpaceDensity f) η.1) q + liftLaplacianTheta f q := by rfl

private lemma coe_update_eq (z : Fin 2 → ℝ) (i : Fin 2) (s : ℝ) :
    (fun j : Fin 2 ↦ (Function.update z i s j : UnitAddCircle)) =
      Function.update (fun j : Fin 2 ↦ (z j : UnitAddCircle)) i (s : UnitAddCircle) := by
  ext j; by_cases hj : j = i <;> simp [hj]

/-- Bridge equating `liftSpaceDensity (phaseLift f)` to `spaceDensity f` on the quotient torus. -/
lemma liftSpaceDensity_phaseLift (f : PhaseTorus → ℝ) (z : Fin 2 → ℝ) :
    liftSpaceDensity (phaseLift f) z = spaceDensity f (fun i ↦ (z i : UnitAddCircle)) := by
  rw [liftSpaceDensity_apply, spaceDensity_apply,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 (fun θ ↦ f (_, θ)), zero_add]
  simp only [phaseLift_apply]

private lemma liftPolarisation_phaseLift (f : PhaseTorus → ℝ) (z : Fin 2 → ℝ) :
    liftPolarisation (phaseLift f) z = polarisation f (fun i ↦ (z i : UnitAddCircle)) := by
  ext i; rw [liftPolarisation_apply_coord, polarisation_apply_coord,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
      (fun θ ↦ f (_, θ) * (orientationVec θ).ofLp i), zero_add]
  simp only [phaseLift_apply]

/-- Bridge equating `liftSpatialPartDeriv (torusLift g)` to `torusPartDeriv g`. -/
lemma liftSpatialPartDeriv_torusLift (g : SpatialTorus → ℝ) (i : Fin 2) (z : Fin 2 → ℝ) :
    liftSpatialPartDeriv (torusLift g) i z =
      torusPartDeriv g i (fun j ↦ (z j : UnitAddCircle)) := by
  rw [liftSpatialPartDeriv_apply, torusPartDeriv_coe]

private lemma liftSpatialGrad_liftSpaceDensity_phaseLift (f : PhaseTorus → ℝ) (y : Fin 2 → ℝ) :
    liftSpatialGrad (liftSpaceDensity (phaseLift f)) y =
      spatialGrad (spaceDensity f) (fun j ↦ (y j : UnitAddCircle)) := by
  ext i; have hρ : liftSpaceDensity (phaseLift f) = torusLift (spaceDensity f) :=
    funext fun z ↦ by rw [liftSpaceDensity_phaseLift, torusLift_apply]
  simp only [liftSpatialGrad_apply_coord, spatialGrad_apply_coord, hρ,
    liftSpatialPartDeriv_torusLift]

private lemma liftGradX_phaseLift (f : PhaseTorus → ℝ) (q : (Fin 2 → ℝ) × ℝ) :
    liftGradX (phaseLift f) q =
      phaseGradX f (fun j ↦ (q.1 j : UnitAddCircle), (q.2 : AngleCircle)) := by
  ext i; rw [liftGradX_apply_coord, liftSpatialPartDeriv_apply, phaseGradX_apply_coord,
    torusPartDeriv_coe]; simp only [torusLift_apply, phaseLift_apply, coe_update_eq]

private lemma liftDivX_phaseLift (F : PhaseTorus → Vec2) (q : (Fin 2 → ℝ) × ℝ) :
    liftDivX (fun η ↦ F (fun j ↦ (η.1 j : UnitAddCircle), (η.2 : AngleCircle))) q =
      phaseDivX F (fun j ↦ (q.1 j : UnitAddCircle), (q.2 : AngleCircle)) := by
  rw [liftDivX_apply, phaseDivX_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [liftSpatialPartDeriv_apply, torusPartDeriv_coe]; simp only [torusLift_apply, coe_update_eq]

private lemma liftLaplacianX_phaseLift (f : PhaseTorus → ℝ) (q : (Fin 2 → ℝ) × ℝ) :
    liftLaplacianX (phaseLift f) q =
      phaseLaplacianX f (fun i ↦ (q.1 i : UnitAddCircle), (q.2 : AngleCircle)) := by
  rw [liftLaplacianX_apply, phaseLaplacianX_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : liftSpatialPartDeriv (fun x ↦ phaseLift f (x, q.2)) i =
      torusLift (torusPartDeriv (fun x ↦ f (x, (q.2 : AngleCircle))) i) := funext fun z ↦ by
    rw [show (fun x ↦ phaseLift f (x, q.2)) = torusLift (fun x ↦ f (x, (q.2 : AngleCircle))) from
        funext fun _ ↦ by simp [phaseLift_apply, torusLift_apply],
      liftSpatialPartDeriv_torusLift, torusLift_apply]
  rw [h1, liftSpatialPartDeriv_torusLift]

private lemma liftLaplacianTheta_phaseLift (f : PhaseTorus → ℝ) (q : (Fin 2 → ℝ) × ℝ) :
    liftLaplacianTheta (phaseLift f) q =
      phaseLaplacianTheta f (fun i ↦ (q.1 i : UnitAddCircle), (q.2 : AngleCircle)) := by
  rw [liftLaplacianTheta_apply, phaseLaplacianTheta_apply, addCircleDeriv_coe]
  congr 1; ext s; rw [addCircleDeriv_coe, liftDerivTheta_apply]; simp only [phaseLift_apply]

/-- Bridge equating `liftBoxConv 1 (torusLift u) (torusLift a)` to `torusConv u a`. -/
lemma liftBoxConv_one_torusLift {u a : SpatialTorus → ℝ} (hu : Continuous u)
    (ha : Continuous a) (z : Fin 2 → ℝ) :
    liftBoxConv 1 (torusLift u) (torusLift a) z =
      torusConv u a (fun i ↦ (z i : UnitAddCircle)) := by
  rw [liftBoxConv_apply, torusConv_apply]
  let x : SpatialTorus := fun i ↦ (z i : UnitAddCircle)
  let G : SpatialTorus → ℝ := fun y ↦ u (x - y) * a y
  have hprod : Integrable (fun p : UnitAddCircle × UnitAddCircle ↦ G ![p.1, p.2])
      (volume.prod volume) :=
    (((hu.comp (continuous_const.sub continuous_id)).mul ha).comp (continuous_pi fun i ↦ by
      fin_cases i <;> continuity)).integrable_of_hasCompactSupport (.of_compactSpace _)
  symm
  rw [← (volume_preserving_finTwoArrow UnitAddCircle).symm.integral_comp' (g := G),
    show (∫ p : UnitAddCircle × UnitAddCircle, G (MeasurableEquiv.finTwoArrow.symm p)) =
      ∫ p : UnitAddCircle × UnitAddCircle, G ![p.1, p.2] ∂(volume.prod volume) from
      integral_congr_ae (Filter.Eventually.of_forall fun p ↦
        congrArg G (by ext i; fin_cases i <;> rfl)),
    integral_prod _ hprod]
  simp_rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
  refine intervalIntegral.integral_congr fun y₀ _ ↦
    intervalIntegral.integral_congr fun y₁ _ ↦ ?_
  simp only [G, torusLift_apply]; congr 2
  · ext i; fin_cases i <;> simp [x, QuotientAddGroup.mk_sub]
  · ext i; fin_cases i <;> rfl

/-- Exact bridge equating `unrescaledModel1RHS_lift` on `(torusLift u, phaseLift f)` to
`unrescaledModel1RHS`. -/
theorem unrescaledModel1RHS_lift_phaseLift (v₀ DT DR : ℝ) {u : SpatialTorus → ℝ}
    {f : PhaseTorus → ℝ} (hu : Continuous u) (hf : Continuous f) (q : (Fin 2 → ℝ) × ℝ) :
    unrescaledModel1RHS_lift v₀ DT DR (torusLift u) (phaseLift f) q =
      unrescaledModel1RHS v₀ DT DR u f
        (fun i ↦ (q.1 i : UnitAddCircle), (q.2 : AngleCircle)) := by
  have hcv : liftBoxConv 1 (torusLift u) (liftSpaceDensity (phaseLift f)) =
      torusLift (meanFieldPotential u f) := funext fun y ↦ by
    rw [show liftSpaceDensity (phaseLift f) = torusLift (spaceDensity f) from
        funext fun z ↦ by rw [liftSpaceDensity_phaseLift, torusLift_apply],
      liftBoxConv_one_torusLift hu (continuous_spaceDensity hf) y, torusLift_apply,
      meanFieldPotential_apply]
  have hgrad : ∀ y, liftSpatialGrad (torusLift (meanFieldPotential u f)) y =
      spatialGrad (meanFieldPotential u f) (fun j ↦ (y j : UnitAddCircle)) := fun y ↦ by
    ext i; simp only [liftSpatialGrad_apply_coord, spatialGrad_apply_coord,
      liftSpatialPartDeriv_torusLift]
  rw [unrescaledModel1RHS_lift_apply, unrescaledModel1RHS_apply, liftLaplacianX_phaseLift,
    liftLaplacianTheta_phaseLift, hcv]; simp_rw [hgrad, phaseLift_apply]
  rw [← liftDivX_phaseLift (F := fun η ↦ f η • orientationVec η.2) q,
    ← liftDivX_phaseLift (F := fun η ↦ f η • spatialGrad (meanFieldPotential u f) η.1) q]

/-- Exact bridge equating `unrescaledModel2RHS_lift` on `phaseLift f` to `unrescaledModel2RHS`. -/
theorem unrescaledModel2RHS_lift_phaseLift (v₀ De DR φ : ℝ) (f : PhaseTorus → ℝ)
    (q : (Fin 2 → ℝ) × ℝ) : unrescaledModel2RHS_lift v₀ De DR φ (phaseLift f) q =
      unrescaledModel2RHS v₀ De DR φ f
        (fun i ↦ (q.1 i : UnitAddCircle), (q.2 : AngleCircle)) := by
  rw [unrescaledModel2RHS_lift_apply, unrescaledModel2RHS_apply, liftLaplacianX_phaseLift,
    liftLaplacianTheta_phaseLift]; simp_rw [liftSpaceDensity_phaseLift, phaseLift_apply]
  rw [← liftDivX_phaseLift (F := fun η ↦
    (f η * (1 - φ * spaceDensity f η.1)) • orientationVec η.2) q]

/-- Exact bridge equating `unrescaledModel3RHS_lift` on `phaseLift f` to `unrescaledModel3RHS`. -/
theorem unrescaledModel3RHS_lift_phaseLift (v₀ DT DR φ : ℝ) (f : PhaseTorus → ℝ)
    (q : (Fin 2 → ℝ) × ℝ) : unrescaledModel3RHS_lift v₀ DT DR φ (phaseLift f) q =
      unrescaledModel3RHS v₀ DT DR φ f
        (fun i ↦ (q.1 i : UnitAddCircle), (q.2 : AngleCircle)) := by
  rw [unrescaledModel3RHS_lift_apply, unrescaledModel3RHS_apply, liftLaplacianTheta_phaseLift]
  simp_rw [liftSpatialGrad_liftSpaceDensity_phaseLift, liftGradX_phaseLift,
    liftSpaceDensity_phaseLift, liftPolarisation_phaseLift, phaseLift_apply]
  rw [← liftDivX_phaseLift (F := fun η ↦ (f η * (1 - φ * spaceDensity f η.1)) •
        orientationVec η.2 + (φ * f η) • polarisation f η.1) q,
    ← liftDivX_phaseLift (F := fun η ↦ (1 - φ * spaceDensity f η.1) • phaseGradX f η +
        (3 * φ * f η) • spatialGrad (spaceDensity f) η.1) q]

/-- Exact bridge equating `unrescaledModel4RHS_lift` on `phaseLift f` to `unrescaledModel4RHS`. -/
theorem unrescaledModel4RHS_lift_phaseLift (v₀ DT DR φ : ℝ) (f : PhaseTorus → ℝ)
    (q : (Fin 2 → ℝ) × ℝ) : unrescaledModel4RHS_lift v₀ DT DR φ (phaseLift f) q =
      unrescaledModel4RHS v₀ DT DR φ f
        (fun i ↦ (q.1 i : UnitAddCircle), (q.2 : AngleCircle)) := by
  rw [unrescaledModel4RHS_lift_apply, unrescaledModel4RHS_apply, liftLaplacianTheta_phaseLift]
  simp_rw [liftSpatialGrad_liftSpaceDensity_phaseLift, liftGradX_phaseLift,
    liftSpaceDensity_phaseLift, phaseLift_apply]
  rw [← liftDivX_phaseLift (F := fun η ↦ (f η * (1 - φ * spaceDensity f η.1)) •
        orientationVec η.2) q,
    ← liftDivX_phaseLift (F := fun η ↦ (1 - φ * spaceDensity f η.1) • phaseGradX f η +
        (φ * f η) • spatialGrad (spaceDensity f) η.1) q]

private lemma cd1_diff {g : (Fin 2 → ℝ) → ℝ} (hg : ContDiff ℝ 1 g) (x : Fin 2 → ℝ) :
    DifferentiableAt ℝ g x := hg.differentiable one_ne_zero x

private lemma cd2_diff {g : (Fin 2 → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) (x : Fin 2 → ℝ) :
    DifferentiableAt ℝ g x := (hg.of_le one_le_two).differentiable one_ne_zero x

private lemma contDiff_liftSpaceDensity {n : ℕ} {f : ((Fin 2 → ℝ) × ℝ) → ℝ}
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (liftSpaceDensity f) := by
  rw [show liftSpaceDensity f = fun x : Fin 2 → ℝ ↦ ∫ s in Set.Ioc 0 (2 * Real.pi), f (x, s)
    from funext fun x ↦ by
      rw [liftSpaceDensity_apply, intervalIntegral.integral_of_le Real.two_pi_pos.le]]
  exact ContDiff.parametric_integral isCompact_Icc Ioc_subset_Icc_self
    measure_Ioc_lt_top.ne (n := (n : ℕ∞)) hf

private lemma contDiff_liftPolarisation_coord {n : ℕ} {f : ((Fin 2 → ℝ) × ℝ) → ℝ}
    (hf : ContDiff ℝ n f) (i : Fin 2) :
    ContDiff ℝ n (fun x ↦ (liftPolarisation f x).ofLp i) := by
  rw [show (fun x : Fin 2 → ℝ ↦ (liftPolarisation f x).ofLp i) = fun x ↦
      ∫ s in Set.Ioc 0 (2 * Real.pi), f (x, s) * (orientationVec (s : AngleCircle)).ofLp i from
    funext fun x ↦ by
      rw [liftPolarisation_apply_coord, intervalIntegral.integral_of_le Real.two_pi_pos.le]]
  have he : ContDiff ℝ ⊤ fun p : (Fin 2 → ℝ) × ℝ ↦
      (orientationVec (p.2 : AngleCircle)).ofLp i := by
    fin_cases i
    · simp_rw [Fin.zero_eta, orientationVec_coe_zero]; exact Real.contDiff_cos.comp contDiff_snd
    · simp_rw [Fin.mk_one, orientationVec_coe_one]; exact Real.contDiff_sin.comp contDiff_snd
  exact ContDiff.parametric_integral isCompact_Icc Ioc_subset_Icc_self
    measure_Ioc_lt_top.ne (n := (n : ℕ∞)) (hf.mul (he.of_le le_top))

private lemma contDiff_liftBoxConv {P : ℝ} (hP : 0 ≤ P) {n : ℕ} {u r : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiff ℝ n u) (hr : ContDiff ℝ n r) : ContDiff ℝ n (liftBoxConv P u r) := by
  let G₁ : (Fin 2 → ℝ) × ℝ → ℝ := fun p ↦ ∫ y₁ in Set.Ioc 0 P, u (p.1 - ![p.2, y₁]) * r ![p.2, y₁]
  have hv : ContDiff ℝ ⊤ fun q : ((Fin 2 → ℝ) × ℝ) × ℝ ↦ ![q.1.2, q.2] := contDiff_pi.2 fun k ↦ by
    fin_cases k <;> [exact contDiff_snd.comp contDiff_fst; exact contDiff_snd]
  have hG₁ : ContDiff ℝ n G₁ := ContDiff.parametric_integral (μ := volume)
    (f := fun (p : (Fin 2 → ℝ) × ℝ) y₁ ↦ u (p.1 - ![p.2, y₁]) * r ![p.2, y₁])
    isCompact_Icc Ioc_subset_Icc_self measure_Ioc_lt_top.ne (n := (n : ℕ∞))
    ((hu.comp ((contDiff_fst.comp contDiff_fst).sub (hv.of_le le_top))).mul
      (hr.comp (hv.of_le le_top)))
  rw [show liftBoxConv P u r = fun x ↦ ∫ y₀ in Set.Ioc 0 P, G₁ (x, y₀) from funext fun x ↦ by
    simp_rw [liftBoxConv_apply, intervalIntegral.integral_of_le hP, G₁]]
  exact ContDiff.parametric_integral isCompact_Icc Ioc_subset_Icc_self
    measure_Ioc_lt_top.ne (n := (n : ℕ∞)) hG₁

private lemma liftSpatialPartDeriv_eq_fderiv {g : (Fin 2 → ℝ) → ℝ} {i : Fin 2} {x : Fin 2 → ℝ}
    (hg : DifferentiableAt ℝ g x) : liftSpatialPartDeriv g i x = fderiv ℝ g x (Pi.single i 1) := by
  have hu : ∀ s : ℝ, Function.update x i s = x + (s - x i) • Pi.single i (1 : ℝ) := fun s ↦ by
    ext j; by_cases hj : j = i <;> simp [hj]
  have hl : HasDerivAt (fun s : ℝ ↦ x + (s - x i) • Pi.single i (1 : ℝ)) (Pi.single i 1) (x i) :=
    by simpa using (((hasDerivAt_id (x i)).sub_const (x i)).smul_const (Pi.single i 1)).const_add x
  rw [liftSpatialPartDeriv_apply]; simp_rw [hu]
  exact ((by simpa using hg.hasFDerivAt :
    HasFDerivAt g (fderiv ℝ g x) (x + (x i - x i) • Pi.single i 1)).comp_hasDerivAt (x i) hl).deriv

private lemma contDiff_liftSpatialPartDeriv {n : ℕ} {g : (Fin 2 → ℝ) → ℝ}
    (hg : ContDiff ℝ (n + 1) g) (i : Fin 2) : ContDiff ℝ n (liftSpatialPartDeriv g i) := by
  have h1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.le_add_left 1 n)
  rw [show liftSpatialPartDeriv g i = fun x ↦ fderiv ℝ g x (Pi.single i 1) from
    funext fun x ↦ liftSpatialPartDeriv_eq_fderiv (cd1_diff h1 x)]
  exact ((hg : ContDiff ℝ ((n : WithTop ℕ∞) + 1) g).fderiv_right le_rfl).clm_apply contDiff_const

private lemma liftSpatialPartDeriv_scale (c L : ℝ) {g : (Fin 2 → ℝ) → ℝ} (i : Fin 2)
    {x : Fin 2 → ℝ} (hg : DifferentiableAt ℝ g (L • x)) :
    liftSpatialPartDeriv (fun y ↦ c * g (L • y)) i x =
      (c * L) * liftSpatialPartDeriv g i (L • x) := by
  have hc : HasFDerivAt (fun y : Fin 2 → ℝ ↦ c * g (L • y))
      (c • ((fderiv ℝ g (L • x)).comp (L • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)))) x :=
    (hg.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul L)).const_mul c
  rw [liftSpatialPartDeriv_eq_fderiv hc.differentiableAt, hc.fderiv,
    liftSpatialPartDeriv_eq_fderiv hg]; simp [mul_assoc]

private lemma liftDivX_scale {c L : ℝ} {F₁ F₂ : ((Fin 2 → ℝ) × ℝ) → Vec2} {q : (Fin 2 → ℝ) × ℝ}
    (hF₂ : ∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ (F₂ (y, q.2)).ofLp i) (L • q.1))
    (heq : ∀ x : Fin 2 → ℝ, F₁ (x, q.2) = c • F₂ (L • x, q.2)) :
    liftDivX F₁ q = (c * L) * liftDivX F₂ (L • q.1, q.2) := by
  change liftSpatialDiv (fun x ↦ F₁ (x, q.2)) q.1 =
    (c * L) * liftSpatialDiv (fun y ↦ F₂ (y, q.2)) (L • q.1)
  rw [show (fun x ↦ F₁ (x, q.2)) = fun x ↦ c • F₂ (L • x, q.2) from funext heq,
    liftSpatialDiv_apply, liftSpatialDiv_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simpa only [PiLp.smul_apply, smul_eq_mul] using liftSpatialPartDeriv_scale c L i (hF₂ i)

private lemma liftSpatialLaplacian_scale (c L : ℝ) {g : (Fin 2 → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 g) (x : Fin 2 → ℝ) :
    liftSpatialLaplacian (fun y ↦ c * g (L • y)) x =
      (c * L ^ 2) * liftSpatialLaplacian g (L • x) := by
  rw [liftSpatialLaplacian_apply, liftSpatialLaplacian_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show liftSpatialPartDeriv (fun z ↦ c * g (L • z)) i =
      fun y ↦ (c * L) * liftSpatialPartDeriv g i (L • y) from funext fun y ↦
    liftSpatialPartDeriv_scale c L i (cd2_diff hg (L • y)),
    liftSpatialPartDeriv_scale (c * L) L i
      (cd1_diff (contDiff_liftSpatialPartDeriv (n := 1) hg i) (L • x))]; ring

private lemma liftLaplacianTheta_scale (c L : ℝ) (f : ((Fin 2 → ℝ) × ℝ) → ℝ)
    (q : (Fin 2 → ℝ) × ℝ) : liftLaplacianTheta (fun η ↦ c * f (L • η.1, η.2)) q =
      c * liftLaplacianTheta f (L • q.1, q.2) := by
  simp_rw [liftLaplacianTheta_apply, liftDerivTheta_apply, deriv_const_mul_field]

/-- Scaling identity for lifted spatial density under `(x_hat, θ) ↦ c * f(L x_hat, θ)`. -/
theorem liftSpaceDensity_scale (c L : ℝ) (f : ((Fin 2 → ℝ) × ℝ) → ℝ) (x : Fin 2 → ℝ) :
    liftSpaceDensity (fun η ↦ c * f (L • η.1, η.2)) x = c * liftSpaceDensity f (L • x) := by
  simp only [liftSpaceDensity_apply, intervalIntegral.integral_const_mul]

/-- Scaling identity for lifted polarisation under `(x_hat, θ) ↦ c * f(L x_hat, θ)`. -/
theorem liftPolarisation_scale (c L : ℝ) (f : ((Fin 2 → ℝ) × ℝ) → ℝ) (x : Fin 2 → ℝ) :
    liftPolarisation (fun η ↦ c * f (L • η.1, η.2)) x = c • liftPolarisation f (L • x) := by
  ext i; simp only [liftPolarisation_apply_coord, PiLp.smul_apply, smul_eq_mul, mul_assoc,
    intervalIntegral.integral_const_mul]

/-- Rescaled spatial density identity for `PhaseTorus` lifts (`p1_arxivF.tex:526`):
`ρ_hat(x_hat) = φ * ρ(Π₂(L x_hat))`. -/
theorem liftSpaceDensity_rescale (φ L : ℝ) (f : PhaseTorus → ℝ) (x : Fin 2 → ℝ) :
    liftSpaceDensity (fun η ↦ φ * phaseLift f (L • η.1, η.2)) x =
      φ * spaceDensity f (fun i ↦ ((L * x i : ℝ) : UnitAddCircle)) := by
  rw [liftSpaceDensity_scale, liftSpaceDensity_phaseLift]; rfl

/-- Rescaled polarisation vector identity for `PhaseTorus` lifts (`p1_arxivF.tex:526`):
`p_hat(x_hat) = φ • p(Π₂(L x_hat))`. -/
theorem liftPolarisation_rescale (φ L : ℝ) (f : PhaseTorus → ℝ) (x : Fin 2 → ℝ) :
    liftPolarisation (fun η ↦ φ * phaseLift f (L • η.1, η.2)) x =
      φ • polarisation f (fun i ↦ ((L * x i : ℝ) : UnitAddCircle)) := by
  rw [liftPolarisation_scale, liftPolarisation_phaseLift]; rfl

private lemma liftBoxConv_scale {L : ℝ} (hL : L ≠ 0) (u r : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    liftBoxConv 1 u r (L • x) =
      L ^ 2 * liftBoxConv L⁻¹ (fun z ↦ u (L • z)) (fun z ↦ r (L • z)) x := by
  rw [liftBoxConv_apply, liftBoxConv_apply]
  have hinner : ∀ y₀ : ℝ,
      (∫ y₁ in (0 : ℝ)..L⁻¹, u (L • (x - ![y₀, y₁])) * r (L • ![y₀, y₁])) =
      L⁻¹ * ∫ z₁ in (0 : ℝ)..1, u (L • x - ![L * y₀, z₁]) * r ![L * y₀, z₁] := fun y₀ ↦ by
    simp_rw [fun y₁ ↦ show u (L • (x - ![y₀, y₁])) * r (L • ![y₀, y₁]) =
        u (L • x - ![L * y₀, L * y₁]) * r ![L * y₀, L * y₁] by
      rw [smul_sub, show L • ![y₀, y₁] = ![L * y₀, L * y₁] by ext k; fin_cases k <;> simp],
      intervalIntegral.integral_comp_mul_left
        (fun z₁ ↦ u (L • x - ![L * y₀, z₁]) * r ![L * y₀, z₁]) hL]
    simp [mul_inv_cancel₀ hL]
  simp_rw [hinner, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
    (fun z₀ ↦ ∫ z₁ in (0 : ℝ)..1, u (L • x - ![z₀, z₁]) * r ![z₀, z₁]) hL]
  simp only [mul_zero, mul_inv_cancel₀ hL, smul_eq_mul]; field_simp [hL]

private lemma sqrt_div_mul_sqrt_eq_inv {DT DR : ℝ} (hDT : 0 < DT) (hDR : 0 < DR) :
    √(DT / DR) / √(DR * DT) = DR⁻¹ := by
  have h1 := Real.sqrt_ne_zero'.2 hDT
  rw [Real.sqrt_div hDT.le, Real.sqrt_mul hDR.le]
  calc √DT / √DR / (√DR * √DT) = (√DT / √DT) / (√DR * √DR) := by ring
    _ = 1 / DR := by rw [div_self h1, Real.mul_self_sqrt hDR.le]
    _ = DR⁻¹ := one_div DR

private lemma inv_sqrt_mul_eq {DT DR : ℝ} (hDT : 0 < DT) (hDR : 0 < DR) :
    (√(DR * DT))⁻¹ = DR⁻¹ * √(DR / DT) := by
  have h1 := Real.sqrt_ne_zero'.2 hDT; have h2 := Real.sqrt_ne_zero'.2 hDR
  rw [Real.sqrt_mul hDR.le, Real.sqrt_div hDR.le]
  calc (√DR * √DT)⁻¹ = (√DR * √DR)⁻¹ * (√DR / √DT) := by field_simp [h1, h2]
    _ = DR⁻¹ * (√DR / √DT) := by rw [Real.mul_self_sqrt hDR.le]

private lemma div_mul_inv_sqrt_eq {DT DR : ℝ} (hDT : 0 < DT) (hDR : 0 < DR) :
    (DT / DR) * (√(DR * DT))⁻¹ = DR⁻¹ * √(DT / DR) := by
  have h1 := Real.sqrt_ne_zero'.2 hDT; have h2 := Real.sqrt_ne_zero'.2 hDR
  rw [inv_sqrt_mul_eq hDT hDR, Real.sqrt_div hDR.le, Real.sqrt_div hDT.le]
  field_simp [h1, h2, hDR.ne']; rw [Real.sq_sqrt hDT.le, Real.sq_sqrt hDR.le, mul_comm]

private lemma contDiff_liftSpaceSlice {n : ℕ} {f : ((Fin 2 → ℝ) × ℝ) → ℝ}
    (hf : ContDiff ℝ n f) (θ : ℝ) : ContDiff ℝ n (fun x : Fin 2 → ℝ ↦ f (x, θ)) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

/-- Exact non-dimensional rescaling transformation for Model 2. -/
theorem unrescaledModel2RHS_rescale (v₀ De φ : ℝ) {DT DR : ℝ} (hDT : 0 < DT) (hDR : 0 < DR)
    {f : ((Fin 2 → ℝ) × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (q : (Fin 2 → ℝ) × ℝ) :
    DR⁻¹ * (φ * unrescaledModel2RHS_lift v₀ De DR φ f (√(DT / DR) • q.1, q.2)) =
      liftModel2RHS (v₀ / √(DR * DT)) (De / DT)
        (fun η ↦ φ * f (√(DT / DR) • η.1, η.2)) q := by
  set L : ℝ := √(DT / DR); set f_hat : ((Fin 2 → ℝ) × ℝ) → ℝ := fun η ↦ φ * f (L • η.1, η.2)
  have hf1 := cd2_diff (contDiff_liftSpaceSlice hf q.2)
  have hρ1 := cd2_diff (contDiff_liftSpaceDensity hf)
  have hadv : liftDivX (fun η ↦
      (f_hat η * (1 - liftSpaceDensity f_hat η.1)) • orientationVec (η.2 : AngleCircle)) q =
      (φ * L) * liftDivX (fun η ↦ (f η * (1 - φ * liftSpaceDensity f η.1)) •
        orientationVec (η.2 : AngleCircle)) (L • q.1, q.2) :=
    liftDivX_scale (fun _ ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact ((hf1 _).mul ((differentiableAt_const _).sub
        ((differentiableAt_const _).mul (hρ1 _)))).mul (differentiableAt_const _))
      (fun x ↦ by simp only [f_hat, liftSpaceDensity_scale, smul_smul]; ring_nf)
  have hpe : -(v₀ / √(DR * DT)) * (φ * L) = -(DR⁻¹ * (φ * v₀)) := by
    rw [show -(v₀ / √(DR * DT)) * (φ * L) = -(φ * v₀ * (L / √(DR * DT))) by ring,
      sqrt_div_mul_sqrt_eq_inv hDT hDR]; ring
  have hlapX : liftLaplacianX f_hat q = (φ * L ^ 2) * liftLaplacianX f (L • q.1, q.2) :=
    liftSpatialLaplacian_scale φ L (contDiff_liftSpaceSlice hf q.2) q.1
  rw [liftModel2RHS_apply, unrescaledModel2RHS_lift_apply, hadv, hlapX,
    liftLaplacianTheta_scale φ L f q, ← mul_assoc _ (φ * L), hpe,
    Real.sq_sqrt (div_nonneg hDT.le hDR.le), ← mul_assoc (De / DT),
    show De / DT * (φ * (DT / DR)) = DR⁻¹ * (φ * De) by field_simp [hDT.ne', hDR.ne']]
  simp only [mul_add, ← mul_assoc]
  rw [show DR⁻¹ * φ * DR = φ by field_simp [hDR.ne']]
  ring

private lemma liftDivX_adv_scale (a φ L : ℝ) {f f_hat : ((Fin 2 → ℝ) × ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hf_hat : f_hat = fun η ↦ φ * f (L • η.1, η.2))
    (q : (Fin 2 → ℝ) × ℝ) :
    liftDivX (fun η ↦ (f_hat η * (1 - liftSpaceDensity f_hat η.1)) •
        orientationVec (η.2 : AngleCircle) + (a * f_hat η) • liftPolarisation f_hat η.1) q =
      (φ * L) * liftDivX (fun η ↦ (f η * (1 - φ * liftSpaceDensity f η.1)) •
        orientationVec (η.2 : AngleCircle) + (a * φ * f η) • liftPolarisation f η.1)
        (L • q.1, q.2) := by
  subst hf_hat; have hf1 := cd2_diff (contDiff_liftSpaceSlice hf q.2)
  have hρ1 := cd2_diff (contDiff_liftSpaceDensity hf)
  exact liftDivX_scale (fun i ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact (((hf1 _).mul ((differentiableAt_const _).sub ((differentiableAt_const _).mul
      (hρ1 _)))).mul (differentiableAt_const _)).add (((differentiableAt_const _).mul
      (hf1 _)).mul (cd2_diff (contDiff_liftPolarisation_coord hf i) _))) (fun x ↦ by
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      liftSpaceDensity_scale, liftPolarisation_scale]; ring)

private lemma liftDivX_diff_scale (b φ L : ℝ) {f f_hat : ((Fin 2 → ℝ) × ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hf_hat : f_hat = fun η ↦ φ * f (L • η.1, η.2))
    (q : (Fin 2 → ℝ) × ℝ) :
    liftDivX (fun η ↦ (1 - liftSpaceDensity f_hat η.1) • liftGradX f_hat η +
        (b * f_hat η) • liftSpatialGrad (liftSpaceDensity f_hat) η.1) q =
      (φ * L ^ 2) * liftDivX (fun η ↦ (1 - φ * liftSpaceDensity f η.1) • liftGradX f η +
        (b * φ * f η) • liftSpatialGrad (liftSpaceDensity f) η.1) (L • q.1, q.2) := by
  subst hf_hat; have hf_sl := contDiff_liftSpaceSlice hf q.2
  have hρ_cd := contDiff_liftSpaceDensity hf
  have hρ_h : liftSpaceDensity (fun ζ ↦ φ * f (L • ζ.1, ζ.2)) =
      fun y ↦ φ * liftSpaceDensity f (L • y) := funext (liftSpaceDensity_scale φ L f)
  rw [show (φ * L ^ 2) = (φ * L) * L by ring]
  exact liftDivX_scale (fun i ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, liftGradX_apply_coord,
      liftSpatialGrad_apply_coord]
    exact (((differentiableAt_const _).sub ((differentiableAt_const _).mul
      (cd2_diff hρ_cd _))).mul (cd1_diff (contDiff_liftSpatialPartDeriv hf_sl i) _)).add
      (((differentiableAt_const _).mul (cd2_diff hf_sl _)).mul
        (cd1_diff (contDiff_liftSpatialPartDeriv hρ_cd i) _))) (fun x ↦ by
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, liftGradX_apply_coord,
      liftSpatialGrad_apply_coord, hρ_h]
    rw [liftSpatialPartDeriv_scale φ L i (cd2_diff hf_sl (L • x)),
      liftSpatialPartDeriv_scale φ L i (cd2_diff hρ_cd (L • x))]; ring)

private lemma unrescaledModel34_rescale_core (v₀ φ a b : ℝ) {DT DR : ℝ} (hDT : 0 < DT)
    (hDR : 0 < DR) {f f_hat : ((Fin 2 → ℝ) × ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_hat : f_hat = fun η ↦ φ * f (√(DT / DR) • η.1, η.2)) (q : (Fin 2 → ℝ) × ℝ) :
    DR⁻¹ * (φ * (-v₀ * liftDivX (fun η ↦
        (f η * (1 - φ * liftSpaceDensity f η.1)) • orientationVec (η.2 : AngleCircle) +
          (a * φ * f η) • liftPolarisation f η.1) (√(DT / DR) • q.1, q.2) +
      DT * liftDivX (fun η ↦ (1 - φ * liftSpaceDensity f η.1) • liftGradX f η +
        (b * φ * f η) • liftSpatialGrad (liftSpaceDensity f) η.1) (√(DT / DR) • q.1, q.2) +
      DR * liftLaplacianTheta f (√(DT / DR) • q.1, q.2))) =
    -(v₀ / √(DR * DT)) * liftDivX (fun η ↦ (f_hat η * (1 - liftSpaceDensity f_hat η.1)) •
        orientationVec (η.2 : AngleCircle) + (a * f_hat η) • liftPolarisation f_hat η.1) q +
      liftDivX (fun η ↦ (1 - liftSpaceDensity f_hat η.1) • liftGradX f_hat η +
        (b * f_hat η) • liftSpatialGrad (liftSpaceDensity f_hat) η.1) q +
      liftLaplacianTheta f_hat q := by
  set L : ℝ := √(DT / DR)
  have hpe : -(v₀ / √(DR * DT)) * (φ * L) = -(DR⁻¹ * (φ * v₀)) := by
    rw [show -(v₀ / √(DR * DT)) * (φ * L) = -(φ * v₀ * (L / √(DR * DT))) by ring,
      sqrt_div_mul_sqrt_eq_inv hDT hDR]; ring
  rw [liftDivX_adv_scale a φ L hf hf_hat q, liftDivX_diff_scale b φ L hf hf_hat q,
    hf_hat, liftLaplacianTheta_scale φ L f q, ← mul_assoc _ (φ * L), hpe,
    Real.sq_sqrt (div_nonneg hDT.le hDR.le)]
  simp only [mul_add, ← mul_assoc]
  rw [show DR⁻¹ * φ * DT = φ * (DT / DR) by field_simp [hDR.ne'],
    show DR⁻¹ * φ * DR = φ by field_simp [hDR.ne']]
  ring

/-- Exact non-dimensional rescaling transformation for Model 3. -/
theorem unrescaledModel3RHS_rescale (v₀ φ : ℝ) {DT DR : ℝ} (hDT : 0 < DT) (hDR : 0 < DR)
    {f : ((Fin 2 → ℝ) × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (q : (Fin 2 → ℝ) × ℝ) :
    DR⁻¹ * (φ * unrescaledModel3RHS_lift v₀ DT DR φ f (√(DT / DR) • q.1, q.2)) =
      liftModel3RHS (v₀ / √(DR * DT)) (fun η ↦ φ * f (√(DT / DR) • η.1, η.2)) q := by
  simpa only [unrescaledModel3RHS_lift_apply, liftModel3RHS_apply, one_mul] using
    unrescaledModel34_rescale_core v₀ φ 1 3 hDT hDR hf rfl q

/-- Exact non-dimensional rescaling transformation for Model 4. -/
theorem unrescaledModel4RHS_rescale (v₀ φ : ℝ) {DT DR : ℝ} (hDT : 0 < DT) (hDR : 0 < DR)
    {f : ((Fin 2 → ℝ) × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (q : (Fin 2 → ℝ) × ℝ) :
    DR⁻¹ * (φ * unrescaledModel4RHS_lift v₀ DT DR φ f (√(DT / DR) • q.1, q.2)) =
      liftModel4RHS (v₀ / √(DR * DT)) (fun η ↦ φ * f (√(DT / DR) • η.1, η.2)) q := by
  simpa only [unrescaledModel4RHS_lift_apply, liftModel4RHS_apply, zero_mul, zero_smul,
    add_zero, one_mul] using unrescaledModel34_rescale_core v₀ φ 0 1 hDT hDR hf rfl q

private lemma liftModel1RHS_int_scale (c : ℝ) {DT DR : ℝ} (hDT : 0 < DT) (hDR : 0 < DR)
    {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) {f : ((Fin 2 → ℝ) × ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (q : (Fin 2 → ℝ) × ℝ) :
    liftDivX (fun η ↦ f (√(DT / DR) • η.1, η.2) • liftSpatialGrad (liftBoxConv (√(DT / DR))⁻¹
        (fun z ↦ c * u (√(DT / DR) • z))
        (liftSpaceDensity fun ζ ↦ f (√(DT / DR) • ζ.1, ζ.2))) η.1) q =
      c * liftDivX (fun η ↦ f η • liftSpatialGrad (liftBoxConv 1 u (liftSpaceDensity f)) η.1)
        (√(DT / DR) • q.1, q.2) := by
  set L : ℝ := √(DT / DR); have hLpos : 0 < L := Real.sqrt_pos.2 (div_pos hDT hDR)
  have hf1 := cd2_diff (contDiff_liftSpaceSlice hf q.2)
  have hconv_cd := contDiff_liftBoxConv zero_le_one hu (contDiff_liftSpaceDensity hf)
  have hconv_eq : liftBoxConv L⁻¹ (fun z ↦ c * u (L • z))
      (liftSpaceDensity fun ζ ↦ f (L • ζ.1, ζ.2)) =
      fun x ↦ (c * (L ^ 2)⁻¹) * liftBoxConv 1 u (liftSpaceDensity f) (L • x) := funext fun x ↦ by
    have hρ_sc : liftSpaceDensity (fun ζ ↦ f (L • ζ.1, ζ.2)) =
        fun z ↦ liftSpaceDensity f (L • z) := funext fun z ↦ by
      simpa only [one_mul] using liftSpaceDensity_scale 1 L f z
    rw [hρ_sc, show liftBoxConv L⁻¹ (fun z ↦ c * u (L • z)) (fun z ↦ liftSpaceDensity f (L • z)) x
        = c * liftBoxConv L⁻¹ (fun z ↦ u (L • z)) (fun z ↦ liftSpaceDensity f (L • z)) x from by
      simp_rw [liftBoxConv_apply, mul_assoc, intervalIntegral.integral_const_mul],
      liftBoxConv_scale hLpos.ne' u (liftSpaceDensity f) x]; field_simp [hLpos.ne']
  have hres : liftDivX (fun η ↦ f (L • η.1, η.2) • liftSpatialGrad (liftBoxConv L⁻¹
      (fun z ↦ c * u (L • z)) (liftSpaceDensity fun ζ ↦ f (L • ζ.1, ζ.2))) η.1) q =
      ((c * (L ^ 2)⁻¹ * L) * L) * liftDivX (fun η ↦ f η •
        liftSpatialGrad (liftBoxConv 1 u (liftSpaceDensity f)) η.1) (L • q.1, q.2) :=
    liftDivX_scale (fun i ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul, liftSpatialGrad_apply_coord]
      exact (hf1 _).mul (cd1_diff (contDiff_liftSpatialPartDeriv hconv_cd i) _)) (fun x ↦ by
      ext i; simp only [PiLp.smul_apply, smul_eq_mul, liftSpatialGrad_apply_coord, hconv_eq]
      rw [liftSpatialPartDeriv_scale (c * (L ^ 2)⁻¹) L i (cd2_diff hconv_cd (L • x))]; ring)
  rwa [show (c * (L ^ 2)⁻¹ * L) * L = c by field_simp [hLpos.ne']] at hres

private lemma liftModel1RHS_lin_scale (v₀ : ℝ) {DT DR : ℝ} (hDT : 0 < DT) (hDR : 0 < DR)
    {f : ((Fin 2 → ℝ) × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (q : (Fin 2 → ℝ) × ℝ) :
    -(v₀ / √(DR * DT)) * liftDivX (fun η ↦
        f (√(DT / DR) • η.1, η.2) • orientationVec (η.2 : AngleCircle)) q +
      liftLaplacianX (fun η ↦ f (√(DT / DR) • η.1, η.2)) q +
      liftLaplacianTheta (fun η ↦ f (√(DT / DR) • η.1, η.2)) q =
      DR⁻¹ * (-v₀ * liftDivX (fun η ↦ f η • orientationVec (η.2 : AngleCircle))
          (√(DT / DR) • q.1, q.2) +
        DT * liftLaplacianX f (√(DT / DR) • q.1, q.2) +
        DR * liftLaplacianTheta f (√(DT / DR) • q.1, q.2)) := by
  set L : ℝ := √(DT / DR); have hf1 := cd2_diff (contDiff_liftSpaceSlice hf q.2)
  have hadv : liftDivX (fun η ↦ f (L • η.1, η.2) • orientationVec (η.2 : AngleCircle)) q =
      L * liftDivX (fun η ↦ f η • orientationVec (η.2 : AngleCircle)) (L • q.1, q.2) := by
    simpa only [one_mul] using liftDivX_scale (c := 1) (L := L) (q := q)
      (fun _ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul]; exact (hf1 _).mul (differentiableAt_const _))
      (fun _ ↦ by simp)
  have hlapX : liftLaplacianX (fun η ↦ f (L • η.1, η.2)) q =
      L ^ 2 * liftLaplacianX f (L • q.1, q.2) := by
    change liftSpatialLaplacian _ q.1 = L ^ 2 * liftSpatialLaplacian _ (L • q.1)
    simpa only [one_mul] using liftSpatialLaplacian_scale 1 L (contDiff_liftSpaceSlice hf q.2) q.1
  have hlapTh : liftLaplacianTheta (fun η ↦ f (L • η.1, η.2)) q =
      liftLaplacianTheta f (L • q.1, q.2) := by
    simpa only [one_mul] using liftLaplacianTheta_scale 1 L f q
  rw [hadv, hlapX, hlapTh, Real.sq_sqrt (div_nonneg hDT.le hDR.le),
    show -(v₀ / √(DR * DT)) * (L * liftDivX (fun η ↦ f η • orientationVec (η.2 : AngleCircle))
        (L • q.1, q.2)) = -(v₀ * (L / √(DR * DT))) *
      liftDivX (fun η ↦ f η • orientationVec (η.2 : AngleCircle)) (L • q.1, q.2) by ring,
    sqrt_div_mul_sqrt_eq_inv hDT hDR]; field_simp [hDT.ne', hDR.ne']

private lemma liftDivX_normBoxConv_eq (P : ℝ) (u : (Fin 2 → ℝ) → ℝ)
    (f : ((Fin 2 → ℝ) × ℝ) → ℝ) (q : (Fin 2 → ℝ) × ℝ) :
    liftDivX (fun η ↦ f η • liftSpatialGrad (liftNormBoxConv P u (liftSpaceDensity f)) η.1) q =
      P⁻¹ ^ 2 * liftDivX (fun η ↦
        f η • liftSpatialGrad (liftBoxConv P u (liftSpaceDensity f)) η.1) q := by
  have hsc : ∀ x, liftSpatialGrad (liftNormBoxConv P u (liftSpaceDensity f)) x =
      P⁻¹ ^ 2 • liftSpatialGrad (liftBoxConv P u (liftSpaceDensity f)) x := fun x ↦ by
    ext i; simp only [PiLp.smul_apply, smul_eq_mul, liftSpatialGrad_apply_coord,
      liftSpatialPartDeriv_apply, liftNormBoxConv_apply, deriv_const_mul_field]
  simp_rw [liftDivX_apply, PiLp.smul_apply, smul_eq_mul, hsc, PiLp.smul_apply, smul_eq_mul,
    mul_left_comm (f _), liftSpatialPartDeriv_apply, deriv_const_mul_field, Finset.mul_sum]

/-- Exact non-dimensional rescaling for Model 1 (`φ = 1`, Haar-normalized convolution
`liftNormBoxConv L⁻¹`) with dimensionally consistent potential scaling
`u_hat(x_hat) = u(L x_hat) / DT`. -/
theorem unrescaledModel1RHS_rescale (v₀ : ℝ) {DT DR : ℝ} (hDT : 0 < DT) (hDR : 0 < DR)
    {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) {f : ((Fin 2 → ℝ) × ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (q : (Fin 2 → ℝ) × ℝ) :
    DR⁻¹ * unrescaledModel1RHS_lift v₀ DT DR u f (√(DT / DR) • q.1, q.2) =
      liftModel1RHS (√(DT / DR))⁻¹ (v₀ / √(DR * DT))
        (fun x_hat ↦ u (√(DT / DR) • x_hat) / DT)
        (fun η ↦ f (√(DT / DR) • η.1, η.2)) q := by
  rw [liftModel1RHS_apply, unrescaledModel1RHS_lift_apply, liftModel1RHS_lin_scale v₀ hDT hDR hf q,
    liftDivX_normBoxConv_eq, show (fun x_hat ↦ u (√(DT / DR) • x_hat) / DT) =
      fun x_hat ↦ DT⁻¹ * u (√(DT / DR) • x_hat) from funext fun _ ↦ by ring,
    liftModel1RHS_int_scale DT⁻¹ hDT hDR hu hf q, inv_inv,
    Real.sq_sqrt (div_nonneg hDT.le hDR.le)]; field_simp [hDT.ne', hDR.ne']

/-- Exact non-dimensional rescaling for Model 1 (`φ = 1`, Lebesgue convolution `liftBoxConv L⁻¹`
retaining the spatial Jacobian `dy = L² dy_hat`) with potential scaling
`u_hat(x_hat) = u(L x_hat) / DR`. -/
theorem unrescaledModel1RHS_rescale_lebesgue (v₀ : ℝ) {DT DR : ℝ} (hDT : 0 < DT) (hDR : 0 < DR)
    {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) {f : ((Fin 2 → ℝ) × ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (q : (Fin 2 → ℝ) × ℝ) :
    DR⁻¹ * unrescaledModel1RHS_lift v₀ DT DR u f (√(DT / DR) • q.1, q.2) =
      liftModel1RHSBox (√(DT / DR))⁻¹ (v₀ / √(DR * DT))
        (fun x_hat ↦ u (√(DT / DR) • x_hat) / DR)
        (fun η ↦ f (√(DT / DR) • η.1, η.2)) q := by
  rw [liftModel1RHSBox_apply, unrescaledModel1RHS_lift_apply,
    liftModel1RHS_lin_scale v₀ hDT hDR hf q, show (fun x_hat ↦ u (√(DT / DR) • x_hat) / DR) =
      fun x_hat ↦ DR⁻¹ * u (√(DT / DR) • x_hat) from funext fun _ ↦ by ring,
    liftModel1RHS_int_scale DR⁻¹ hDT hDR hu hf q]; ring

/-- General `C²` rescaling discrepancy identity for Model 1 under `u_hat(x_hat) =
u(√(D_T / D_R) x_hat) / √(D_R D_T)`: for arbitrary `C²` functions `u` and `f`, the difference
between the rescaled RHS and `D_R⁻¹ * unrescaledModel1RHS_lift` isolates the interaction
divergence multiplied by `D_R⁻¹ * (√(D_T / D_R) - 1)` (for `liftModel1RHS`) or
`D_R⁻¹ * (√(D_R / D_T) - 1)` (for `liftModel1RHSBox`). -/
theorem unrescaledModel1RHS_rescale_sqrt_diff (v₀ : ℝ) {DT DR : ℝ} (hDT : 0 < DT)
    (hDR : 0 < DR) {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    {f : ((Fin 2 → ℝ) × ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (q : (Fin 2 → ℝ) × ℝ) :
    let L : ℝ := √(DT / DR); let Pe : ℝ := v₀ / √(DR * DT)
    let f_hat : ((Fin 2 → ℝ) × ℝ) → ℝ := fun η ↦ f (L • η.1, η.2)
    let u_paper : (Fin 2 → ℝ) → ℝ := fun x_hat ↦ u (L • x_hat) / √(DR * DT)
    (liftModel1RHS L⁻¹ Pe u_paper f_hat q -
        DR⁻¹ * unrescaledModel1RHS_lift v₀ DT DR u f (L • q.1, q.2) =
      DR⁻¹ * (√(DT / DR) - 1) *
        liftDivX (fun η ↦ f η • liftSpatialGrad (liftBoxConv 1 u (liftSpaceDensity f)) η.1)
          (L • q.1, q.2)) ∧
    (liftModel1RHSBox L⁻¹ Pe u_paper f_hat q -
        DR⁻¹ * unrescaledModel1RHS_lift v₀ DT DR u f (L • q.1, q.2) =
      DR⁻¹ * (√(DR / DT) - 1) *
        liftDivX (fun η ↦ f η • liftSpatialGrad (liftBoxConv 1 u (liftSpaceDensity f)) η.1)
          (L • q.1, q.2)) := by
  intro L Pe f_hat u_paper
  have hlin := liftModel1RHS_lin_scale v₀ hDT hDR hf q
  have hint_box : liftDivX (fun η ↦ f_hat η • liftSpatialGrad (liftBoxConv L⁻¹ u_paper
      (liftSpaceDensity f_hat)) η.1) q =
      (√(DR * DT))⁻¹ * liftDivX (fun η ↦ f η •
        liftSpatialGrad (liftBoxConv 1 u (liftSpaceDensity f)) η.1) (L • q.1, q.2) := by
    have hsc := liftModel1RHS_int_scale (√(DR * DT))⁻¹ hDT hDR hu hf q
    rwa [show (fun x_hat : Fin 2 → ℝ ↦ (√(DR * DT))⁻¹ * u (L • x_hat)) = u_paper from
      funext fun _ ↦ by simp [u_paper, div_eq_inv_mul]] at hsc
  refine ⟨?_, ?_⟩
  · rw [liftModel1RHS_apply, unrescaledModel1RHS_lift_apply, mul_add]
    dsimp only [Pe, f_hat] at hint_box ⊢
    rw [hlin, add_sub_add_left_eq_sub, liftDivX_normBoxConv_eq, inv_inv, hint_box,
      Real.sq_sqrt (div_nonneg hDT.le hDR.le), ← mul_assoc, div_mul_inv_sqrt_eq hDT hDR]; ring
  · rw [liftModel1RHSBox_apply, unrescaledModel1RHS_lift_apply, mul_add]
    dsimp only [Pe, f_hat] at hint_box ⊢
    rw [hlin, add_sub_add_left_eq_sub, hint_box, inv_sqrt_mul_eq hDT hDR]; ring

/-! ### Effective diffusivity ratio and mass-rescaling identities (`p1_arxivF.tex:526`) -/

/-- Non-dimensional effective diffusivity ratio `D_e(φ) / D_T = (1 - φ)²` (`canonicalDe φ`)
from Section 2.5 (`p1_arxivF.tex:526`). -/
theorem phenomDiffusivity_div_eq_canonicalDe {DT : ℝ} (hDT : DT ≠ 0) (φ : ℝ) :
    phenomDiffusivity DT φ / DT = canonicalDe φ := by
  rw [phenomDiffusivity_apply, canonicalDe_apply, mul_div_cancel_left₀ _ hDT]

private def smulFinTwoEquiv {L : ℝ} (hL : L ≠ 0) : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
  (Homeomorph.smul (Units.mk0 L hL) : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ)).toMeasurableEquiv

private lemma map_volume_smul_finTwo {L : ℝ} (hL : 0 < L) :
    Measure.map (fun x : Fin 2 → ℝ ↦ L • x) volume = ENNReal.ofReal (L⁻¹ ^ 2) • volume := by
  let eL := smulFinTwoEquiv hL.ne'
  refine Measure.ext fun s hs ↦ ?_
  change Measure.map eL volume s = (ENNReal.ofReal (L⁻¹ ^ 2) • volume) s
  rw [Measure.map_apply eL.measurable hs, smul_apply, smul_eq_mul,
    show eL ⁻¹' s = L⁻¹ • s from Set.ext fun x ↦ by
      change L • x ∈ s ↔ x ∈ L⁻¹ • s
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hL.ne'), inv_inv],
    Measure.addHaar_smul_of_nonneg volume (inv_nonneg.2 hL.le) s, Module.finrank_fin_fun]

private lemma preimage_smul_box {L : ℝ} (hL : 0 < L) :
    (fun x : Fin 2 → ℝ ↦ L • x) ⁻¹' Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) =
      Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) L⁻¹) := by
  ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, Pi.smul_apply, smul_eq_mul, Set.mem_Ioo]
  exact forall_congr' fun _ ↦ ⟨fun ⟨h0, h1⟩ ↦
    ⟨(mul_pos_iff_of_pos_left hL).1 h0, by rw [← one_div, lt_div_iff₀' hL]; exact h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨mul_pos hL h0, by rw [← one_div, lt_div_iff₀' hL] at h1; exact h1⟩⟩

private lemma integral_smul_box_aux {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (e : α ≃ᵐ α) {L φ : ℝ} (hL : 0 < L)
    (hmp : MeasurePreserving e μ (ENNReal.ofReal (L⁻¹ ^ 2) • μ))
    (S T : Set α) (hpre : e ⁻¹' T = S) (g : α → ℝ)
    (hmass : (∫ y in T, g y ∂μ) = 1) :
    (∫ x in S, φ * g (e x) ∂μ) = φ / L ^ 2 ∧
      L ^ 2 * (∫ x in S, φ * g (e x) ∂μ) = φ := by
  have hleb : (∫ x in S, φ * g (e x) ∂μ) = φ / L ^ 2 := by
    rw [integral_const_mul, ← hpre, hmp.setIntegral_preimage_emb e.measurableEmbedding g T,
      Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _),
      smul_eq_mul, hmass]; ring
  exact ⟨hleb, by rw [hleb]; field_simp [hL.ne']⟩

/-- Exact spatial mass-rescaling identity (`p1_arxivF.tex:526`): if `ρ : (Fin 2 → ℝ) → ℝ` has
unit mass `∫ x in (0, 1)², ρ x = 1`, then for `L > 0` and `φ : ℝ` the rescaled spatial
density `x_hat ↦ φ * ρ (L • x_hat)` on `(0, L⁻¹)²` has Lebesgue integral `φ / L²` and
Haar-normalized integral `L² * ∫ x_hat in (0, L⁻¹)², φ * ρ (L • x_hat) = φ`. -/
theorem integral_liftSpaceDensity_rescale {ρ : (Fin 2 → ℝ) → ℝ}
    (hmass :
      (∫ x in Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1), ρ x) = 1)
    {L : ℝ} (hL : 0 < L) (φ : ℝ) :
    (∫ x_hat in Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) L⁻¹),
        φ * ρ (L • x_hat)) = φ / L ^ 2 ∧
    L ^ 2 *
      (∫ x_hat in Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) L⁻¹),
        φ * ρ (L • x_hat)) = φ := by
  let eL := smulFinTwoEquiv hL.ne'
  have hpre : eL ⁻¹' Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) =
      Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) L⁻¹) := preimage_smul_box hL
  exact integral_smul_box_aux eL hL ⟨eL.measurable, map_volume_smul_finTwo hL⟩ _ _ hpre ρ hmass

/-- Exact phase-space mass-rescaling identity (`p1_arxivF.tex:526`): if
`f : ((Fin 2 → ℝ) × ℝ) → ℝ` has unit mass `∫ q in (0, 1)² × (0, 2π), f q = 1`, then for
`L > 0` and `φ : ℝ` the rescaled phase density `q_hat ↦ φ * f (L • q_hat.1, q_hat.2)` on
`(0, L⁻¹)² × (0, 2π)` has Lebesgue integral `φ / L²` and Haar-normalized integral
`L² * ∫ q_hat in (0, L⁻¹)² × (0, 2π), φ * f (L • q_hat.1, q_hat.2) = φ`. -/
theorem integral_liftPhase_rescale {f : ((Fin 2 → ℝ) × ℝ) → ℝ}
    (hmass :
      (∫ q in (Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1)) ×ˢ
        Set.Ioo (0 : ℝ) (2 * Real.pi), f q) = 1)
    {L : ℝ} (hL : 0 < L) (φ : ℝ) :
    (∫ q_hat in (Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) L⁻¹)) ×ˢ
        Set.Ioo (0 : ℝ) (2 * Real.pi), φ * f (L • q_hat.1, q_hat.2)) = φ / L ^ 2 ∧
    L ^ 2 *
      (∫ q_hat in (Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) L⁻¹)) ×ˢ
        Set.Ioo (0 : ℝ) (2 * Real.pi), φ * f (L • q_hat.1, q_hat.2)) = φ := by
  let eL := smulFinTwoEquiv hL.ne'
  let eP := eL.prodCongr (MeasurableEquiv.refl ℝ)
  have hmp : MeasurePreserving eP volume (ENNReal.ofReal (L⁻¹ ^ 2) • volume) := by
    refine ⟨eP.measurable, ?_⟩
    have hmap_eq : (eP : (Fin 2 → ℝ) × ℝ → (Fin 2 → ℝ) × ℝ) = Prod.map eL id := rfl
    rw [show (volume : Measure ((Fin 2 → ℝ) × ℝ)) = volume.prod volume from rfl, hmap_eq,
      ← Measure.map_prod_map volume volume eL.measurable measurable_id,
      show (eL : (Fin 2 → ℝ) → (Fin 2 → ℝ)) = fun x ↦ L • x from rfl,
      map_volume_smul_finTwo hL, Measure.map_id, Measure.prod_smul_left]
  have hpre : eP ⁻¹' ((Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1)) ×ˢ
      Set.Ioo (0 : ℝ) (2 * Real.pi)) =
      (Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) L⁻¹)) ×ˢ
        Set.Ioo (0 : ℝ) (2 * Real.pi) := by
    ext ⟨x, θ⟩; exact and_congr_left' (Set.ext_iff.1 (preimage_smul_box hL) x)
  exact integral_smul_box_aux eP hL hmp _ _ hpre f hmass

end Papers.arxiv_2110_07054
end
