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

public import Papers.arxiv_2110_07054.Defs

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Macroscopic PDE Models, Homogeneous Stationary States, and Linearized Operators

This module formalizes the unrescaled and rescaled macroscopic PDE operators (Models 1–4),
phenomenological effective diffusivity, homogeneous stationary states `f_*(x, θ) = φ / (2π)`,
and the full and symmetrized linearized generators around `f_*` for *Phase Separation in Systems of
Interacting Active Brownian Particles* (`arXiv:2110.07054v4`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_07054.unrescaledModel1RHS`,
  `Papers.arxiv_2110_07054.unrescaledModel2RHS`,
  `Papers.arxiv_2110_07054.unrescaledModel3RHS`,
  `Papers.arxiv_2110_07054.unrescaledModel4RHS`: unrescaled macroscopic PDE operators.
* `Papers.arxiv_2110_07054.model1RHS`, `Papers.arxiv_2110_07054.model2RHS`,
  `Papers.arxiv_2110_07054.model3RHS`, `Papers.arxiv_2110_07054.model4RHS`:
  non-dimensionalized macroscopic PDE operators (M1)–(M4).
* `Papers.arxiv_2110_07054.phenomDiffusivity`,
  `Papers.arxiv_2110_07054.deriv_phenomDiffusivity_zero_and_eval_one`: effective self-diffusion
  `D_e(φ) = D_T (1 - φ)²` satisfying `D_e'(0) = -2 D_T` and `D_e(1) = 0`.
* `Papers.arxiv_2110_07054.homogeneousState`,
  `Papers.arxiv_2110_07054.homogeneousState_isStationary_allModels`,
  `Papers.arxiv_2110_07054.homogeneousState_stationary_and_admissible`: stationarity and physical
  admissibility (`0 ≤ f_*`, `ρ_* = φ ∈ [0, 1]`) of the homogeneous state across Models 1–4.
* `Papers.arxiv_2110_07054.LocalModelIndex`, `Papers.arxiv_2110_07054.advectionOp`,
  `Papers.arxiv_2110_07054.alphaCoeff`, `Papers.arxiv_2110_07054.betaCoeff`,
  `Papers.arxiv_2110_07054.gammaCoeff`, `Papers.arxiv_2110_07054.linearizedFlux`,
  `Papers.arxiv_2110_07054.linearizedOp`, `Papers.arxiv_2110_07054.symmetricLinearizedOp`:
  unified full and symmetrized linearized generators `L_i` and `L_i^S` for Models 2, 3, and 4.

## Source correspondence

* `p1_arxivF.tex` (`arXiv:2110.07054v4`):
  `\label{sec:macro}`, Lemma at lines 543–545,
  `\label{op_comptact}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_07054

open AddCircle Filter MeasureTheory Real Set Topology TauCeti.UnitAddTorus
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### Phenomenological effective diffusivity and macroscopic PDE operators -/

/-- Effective phenomenological spatial diffusivity `D_e(φ) = D_T (1 - φ)²` for soft repulsive
particles. -/
def phenomDiffusivity (DT φ : ℝ) : ℝ :=
  DT * (1 - φ) ^ 2

theorem phenomDiffusivity_def (DT : ℝ) :
    phenomDiffusivity DT = fun φ ↦ DT * (1 - φ) ^ 2 := by
  rfl

@[simp, grind =]
theorem phenomDiffusivity_apply (DT φ : ℝ) :
    phenomDiffusivity DT φ = DT * (1 - φ) ^ 2 := by
  rfl

/-- Canonical rescaled phenomenological diffusivity `D_e(φ) = (1 - φ)²` for Model 2. -/
def canonicalDe (φ : ℝ) : ℝ := (1 - φ) ^ 2

theorem canonicalDe_def : canonicalDe = fun φ ↦ (1 - φ) ^ 2 := by rfl

@[simp, grind =]
theorem canonicalDe_apply (φ : ℝ) : canonicalDe φ = (1 - φ) ^ 2 := by rfl

/-- Calibration properties of `phenomDiffusivity`: `D_e(0) = D_T`, `D_e'(0) = -2 D_T`, and
`D_e(1) = 0` at close packing. -/
theorem deriv_phenomDiffusivity_zero_and_eval_one (DT : ℝ) :
    phenomDiffusivity DT 0 = DT ∧
      deriv (phenomDiffusivity DT) 0 = -2 * DT ∧
      phenomDiffusivity DT 1 = 0 := by
  refine ⟨by simp, ?_, by simp⟩
  have hd : HasDerivAt (phenomDiffusivity DT) (-2 * DT) 0 := by
    have h1 : HasDerivAt (fun φ : ℝ ↦ 1 - φ) (-1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_sub 1
    have h2 := ((h1.mul h1).const_mul DT).congr_deriv
      (by ring : DT * (-1 * (1 - 0) + (1 - 0) * -1) = -2 * DT)
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun φ ↦ by
      simp [phenomDiffusivity_apply, sq])
  exact hd.deriv

/-- Right-hand side of the rescaled mean-field active Brownian PDE (Model 1):
`∂_t f = -Pe ∇ · (f e(θ)) + Δ f + ∂_θ² f + ∇ · (f ∇(u ∗ ρ))`. -/
def model1RHS (Pe : ℝ) (u : SpatialTorus → ℝ) (f : PhaseTorus → ℝ) (ξ : PhaseTorus) : ℝ :=
  -Pe * phaseDivX (fun η ↦ f η • orientationVec η.2) ξ +
    phaseLaplacianX f ξ + phaseLaplacianTheta f ξ +
    phaseDivX (fun η ↦ f η • spatialGrad (meanFieldPotential u f) η.1) ξ

theorem model1RHS_def (Pe : ℝ) (u : SpatialTorus → ℝ) (f : PhaseTorus → ℝ) :
    model1RHS Pe u f = fun ξ ↦
      -Pe * phaseDivX (fun η ↦ f η • orientationVec η.2) ξ +
        phaseLaplacianX f ξ + phaseLaplacianTheta f ξ +
        phaseDivX (fun η ↦ f η • spatialGrad (meanFieldPotential u f) η.1) ξ := by
  rfl

@[simp, grind =]
theorem model1RHS_apply (Pe : ℝ) (u : SpatialTorus → ℝ) (f : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    model1RHS Pe u f ξ =
      -Pe * phaseDivX (fun η ↦ f η • orientationVec η.2) ξ +
        phaseLaplacianX f ξ + phaseLaplacianTheta f ξ +
        phaseDivX (fun η ↦ f η • spatialGrad (meanFieldPotential u f) η.1) ξ := by
  rfl

/-- Right-hand side of the rescaled phenomenological local PDE (Model 2):
`∂_t f = -Pe ∇ · (f (1 - ρ) e(θ)) + D_e Δ f + ∂_θ² f`. -/
def model2RHS (Pe De : ℝ) (f : PhaseTorus → ℝ) (ξ : PhaseTorus) : ℝ :=
  -Pe * phaseDivX (fun η ↦ (f η * (1 - spaceDensity f η.1)) • orientationVec η.2) ξ +
    De * phaseLaplacianX f ξ + phaseLaplacianTheta f ξ

theorem model2RHS_def (Pe De : ℝ) (f : PhaseTorus → ℝ) :
    model2RHS Pe De f = fun ξ ↦
      -Pe * phaseDivX (fun η ↦ (f η * (1 - spaceDensity f η.1)) • orientationVec η.2) ξ +
        De * phaseLaplacianX f ξ + phaseLaplacianTheta f ξ := by
  rfl

@[simp, grind =]
theorem model2RHS_apply (Pe De : ℝ) (f : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    model2RHS Pe De f ξ =
      -Pe * phaseDivX (fun η ↦ (f η * (1 - spaceDensity f η.1)) • orientationVec η.2) ξ +
        De * phaseLaplacianX f ξ + phaseLaplacianTheta f ξ := by
  rfl

/-- Right-hand side of the rescaled hard-sphere active Brownian PDE (Model 3):
`∂_t f = -Pe ∇ · [f (1 - ρ) e(θ) + f p] + ∇ · [(1 - ρ) ∇f + 3 f ∇ρ] + ∂_θ² f`. -/
def model3RHS (Pe : ℝ) (f : PhaseTorus → ℝ) (ξ : PhaseTorus) : ℝ :=
  -Pe * phaseDivX (fun η ↦
      (f η * (1 - spaceDensity f η.1)) • orientationVec η.2 + f η • polarisation f η.1) ξ +
    phaseDivX (fun η ↦
      (1 - spaceDensity f η.1) • phaseGradX f η +
        (3 * f η) • spatialGrad (spaceDensity f) η.1) ξ +
    phaseLaplacianTheta f ξ

theorem model3RHS_def (Pe : ℝ) (f : PhaseTorus → ℝ) :
    model3RHS Pe f = fun ξ ↦
      -Pe * phaseDivX (fun η ↦
          (f η * (1 - spaceDensity f η.1)) • orientationVec η.2 + f η • polarisation f η.1) ξ +
        phaseDivX (fun η ↦
          (1 - spaceDensity f η.1) • phaseGradX f η +
            (3 * f η) • spatialGrad (spaceDensity f) η.1) ξ +
        phaseLaplacianTheta f ξ := by
  rfl

@[simp, grind =]
theorem model3RHS_apply (Pe : ℝ) (f : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    model3RHS Pe f ξ =
      -Pe * phaseDivX (fun η ↦
          (f η * (1 - spaceDensity f η.1)) • orientationVec η.2 + f η • polarisation f η.1) ξ +
        phaseDivX (fun η ↦
          (1 - spaceDensity f η.1) • phaseGradX f η +
            (3 * f η) • spatialGrad (spaceDensity f) η.1) ξ +
        phaseLaplacianTheta f ξ := by
  rfl

/-- Right-hand side of the rescaled active simple exclusion PDE (Model 4):
`∂_t f = -Pe ∇ · [f (1 - ρ) e(θ)] + ∇ · [(1 - ρ) ∇f + f ∇ρ] + ∂_θ² f`. -/
def model4RHS (Pe : ℝ) (f : PhaseTorus → ℝ) (ξ : PhaseTorus) : ℝ :=
  -Pe * phaseDivX (fun η ↦ (f η * (1 - spaceDensity f η.1)) • orientationVec η.2) ξ +
    phaseDivX (fun η ↦
      (1 - spaceDensity f η.1) • phaseGradX f η +
        f η • spatialGrad (spaceDensity f) η.1) ξ +
    phaseLaplacianTheta f ξ

theorem model4RHS_def (Pe : ℝ) (f : PhaseTorus → ℝ) :
    model4RHS Pe f = fun ξ ↦
      -Pe * phaseDivX (fun η ↦ (f η * (1 - spaceDensity f η.1)) • orientationVec η.2) ξ +
        phaseDivX (fun η ↦
          (1 - spaceDensity f η.1) • phaseGradX f η +
            f η • spatialGrad (spaceDensity f) η.1) ξ +
        phaseLaplacianTheta f ξ := by
  rfl

@[simp, grind =]
theorem model4RHS_apply (Pe : ℝ) (f : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    model4RHS Pe f ξ =
      -Pe * phaseDivX (fun η ↦ (f η * (1 - spaceDensity f η.1)) • orientationVec η.2) ξ +
        phaseDivX (fun η ↦
          (1 - spaceDensity f η.1) • phaseGradX f η +
            f η • spatialGrad (spaceDensity f) η.1) ξ +
        phaseLaplacianTheta f ξ := by
  rfl

/-- Right-hand side of the unrescaled nonlocal mean-field PDE (Model 1). -/
def unrescaledModel1RHS (v₀ DT DR : ℝ) (u : SpatialTorus → ℝ) (f : PhaseTorus → ℝ)
    (ξ : PhaseTorus) : ℝ :=
  -v₀ * phaseDivX (fun η ↦ f η • orientationVec η.2) ξ +
    DT * phaseLaplacianX f ξ + DR * phaseLaplacianTheta f ξ +
    phaseDivX (fun η ↦ f η • spatialGrad (meanFieldPotential u f) η.1) ξ

@[simp, grind =]
theorem unrescaledModel1RHS_apply (v₀ DT DR : ℝ) (u : SpatialTorus → ℝ) (f : PhaseTorus → ℝ)
    (ξ : PhaseTorus) :
    unrescaledModel1RHS v₀ DT DR u f ξ =
      -v₀ * phaseDivX (fun η ↦ f η • orientationVec η.2) ξ +
        DT * phaseLaplacianX f ξ + DR * phaseLaplacianTheta f ξ +
        phaseDivX (fun η ↦ f η • spatialGrad (meanFieldPotential u f) η.1) ξ := by
  rfl

/-- Right-hand side of the unrescaled phenomenological local PDE (Model 2). -/
def unrescaledModel2RHS (v₀ De DR φ : ℝ) (f : PhaseTorus → ℝ) (ξ : PhaseTorus) : ℝ :=
  -v₀ * phaseDivX (fun η ↦ (f η * (1 - φ * spaceDensity f η.1)) • orientationVec η.2) ξ +
    De * phaseLaplacianX f ξ + DR * phaseLaplacianTheta f ξ

@[simp, grind =]
theorem unrescaledModel2RHS_apply (v₀ De DR φ : ℝ) (f : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    unrescaledModel2RHS v₀ De DR φ f ξ =
      -v₀ * phaseDivX (fun η ↦ (f η * (1 - φ * spaceDensity f η.1)) • orientationVec η.2) ξ +
        De * phaseLaplacianX f ξ + DR * phaseLaplacianTheta f ξ := by
  rfl

/-- Right-hand side of the unrescaled hard-sphere active Brownian PDE (Model 3). -/
def unrescaledModel3RHS (v₀ DT DR φ : ℝ) (f : PhaseTorus → ℝ) (ξ : PhaseTorus) : ℝ :=
  -v₀ * phaseDivX (fun η ↦
      (f η * (1 - φ * spaceDensity f η.1)) • orientationVec η.2 +
        (φ * f η) • polarisation f η.1) ξ +
    DT * phaseDivX (fun η ↦
      (1 - φ * spaceDensity f η.1) • phaseGradX f η +
        (3 * φ * f η) • spatialGrad (spaceDensity f) η.1) ξ +
    DR * phaseLaplacianTheta f ξ

@[simp, grind =]
theorem unrescaledModel3RHS_apply (v₀ DT DR φ : ℝ) (f : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    unrescaledModel3RHS v₀ DT DR φ f ξ =
      -v₀ * phaseDivX (fun η ↦
          (f η * (1 - φ * spaceDensity f η.1)) • orientationVec η.2 +
            (φ * f η) • polarisation f η.1) ξ +
        DT * phaseDivX (fun η ↦
          (1 - φ * spaceDensity f η.1) • phaseGradX f η +
            (3 * φ * f η) • spatialGrad (spaceDensity f) η.1) ξ +
        DR * phaseLaplacianTheta f ξ := by
  rfl

/-- Right-hand side of the unrescaled active simple exclusion PDE (Model 4). -/
def unrescaledModel4RHS (v₀ DT DR φ : ℝ) (f : PhaseTorus → ℝ) (ξ : PhaseTorus) : ℝ :=
  -v₀ * phaseDivX (fun η ↦ (f η * (1 - φ * spaceDensity f η.1)) • orientationVec η.2) ξ +
    DT * phaseDivX (fun η ↦
      (1 - φ * spaceDensity f η.1) • phaseGradX f η +
        (φ * f η) • spatialGrad (spaceDensity f) η.1) ξ +
    DR * phaseLaplacianTheta f ξ

@[simp, grind =]
theorem unrescaledModel4RHS_apply (v₀ DT DR φ : ℝ) (f : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    unrescaledModel4RHS v₀ DT DR φ f ξ =
      -v₀ * phaseDivX (fun η ↦ (f η * (1 - φ * spaceDensity f η.1)) • orientationVec η.2) ξ +
        DT * phaseDivX (fun η ↦
          (1 - φ * spaceDensity f η.1) • phaseGradX f η +
            (φ * f η) • spatialGrad (spaceDensity f) η.1) ξ +
        DR * phaseLaplacianTheta f ξ := by
  rfl

/-! ### Homogeneous stationary states across Models 1–4 -/

/-- Homogeneous density `f_*(x, θ) = φ / (2π)` of total phase-space mass `φ`. -/
def homogeneousState (φ : ℝ) : PhaseTorus → ℝ :=
  fun _ ↦ φ / (2 * Real.pi)

theorem homogeneousState_def (φ : ℝ) :
    homogeneousState φ = fun _ ↦ φ / (2 * Real.pi) := by
  rfl

@[simp, grind =]
theorem homogeneousState_apply (φ : ℝ) (ξ : PhaseTorus) :
    homogeneousState φ ξ = φ / (2 * Real.pi) := by
  rfl

/-- A phase-space profile `f` is a stationary state of `∂_t f = R(f)` if `R(f) = 0` everywhere. -/
def IsStationaryState (R : (PhaseTorus → ℝ) → PhaseTorus → ℝ) (f : PhaseTorus → ℝ) : Prop :=
  ∀ ξ : PhaseTorus, R f ξ = 0

@[simp, grind =]
theorem isStationaryState_iff (R : (PhaseTorus → ℝ) → PhaseTorus → ℝ) (f : PhaseTorus → ℝ) :
    IsStationaryState R f ↔ ∀ ξ : PhaseTorus, R f ξ = 0 := by
  rfl

/-- Classical time-dependent solution of an evolution equation `∂_t f = R(f)` on `PhaseTorus`. -/
def IsClassicalSolution (R : (PhaseTorus → ℝ) → PhaseTorus → ℝ)
    (f : ℝ → PhaseTorus → ℝ) : Prop :=
  ∀ (t : ℝ) (ξ : PhaseTorus), HasDerivAt (fun s ↦ f s ξ) (R (f t) ξ) t

@[simp, grind =]
theorem isClassicalSolution_iff (R : (PhaseTorus → ℝ) → PhaseTorus → ℝ)
    (f : ℝ → PhaseTorus → ℝ) :
    IsClassicalSolution R f ↔
      ∀ (t : ℝ) (ξ : PhaseTorus), HasDerivAt (fun s ↦ f s ξ) (R (f t) ξ) t := by
  rfl

/-- Every stationary state generates a constant-in-time classical solution. -/
theorem IsStationaryState.isClassicalSolution_const {R : (PhaseTorus → ℝ) → PhaseTorus → ℝ}
    {f : PhaseTorus → ℝ} (hf : IsStationaryState R f) :
    IsClassicalSolution R (fun _ ↦ f) :=
  fun t ξ ↦ by simpa [hf ξ] using hasDerivAt_const t (f ξ)

/-- Smoothness (`C^∞`) of the homogeneous state `homogeneousState φ`. -/
theorem isSmoothPhase_homogeneousState (n : WithTop ℕ∞) (φ : ℝ) :
    IsSmoothPhase n (homogeneousState φ) := by
  rw [isSmoothPhase_iff]
  have heq : phaseLift (homogeneousState φ) = fun _ ↦ φ / (2 * Real.pi) :=
    funext fun _ ↦ by simp
  rw [heq]
  exact contDiff_const

/-- Spatial density of `homogeneousState φ` equals `φ` everywhere on `SpatialTorus`. -/
theorem spaceDensity_homogeneousState (φ : ℝ) (x : SpatialTorus) :
    spaceDensity (homogeneousState φ) x = φ := by
  rw [spaceDensity_apply]
  simp only [homogeneousState_apply, integral_const, volume_real_angleCircle_univ, smul_eq_mul]
  field_simp [Real.two_pi_pos.ne']

/-- Total phase-space mass of `homogeneousState φ` equals `φ`. -/
theorem integral_homogeneousState (φ : ℝ) :
    (∫ ξ : PhaseTorus, homogeneousState φ ξ) = φ := by
  simp only [homogeneousState_apply, integral_const, volume_real_phaseTorus_univ, smul_eq_mul]
  field_simp [Real.two_pi_pos.ne']

/-- Polarisation of `homogeneousState φ` vanishes everywhere on `SpatialTorus`. -/
theorem polarisation_homogeneousState (φ : ℝ) (x : SpatialTorus) :
    polarisation (homogeneousState φ) x = 0 := by
  ext i
  simp [polarisation_apply_coord, homogeneousState_apply, integral_const_mul]

/-- Mean-field potential of `homogeneousState φ` is spatially constant (`φ ∫_Ω u`). -/
theorem meanFieldPotential_homogeneousState (u : SpatialTorus → ℝ)
    (φ : ℝ) (x : SpatialTorus) :
    meanFieldPotential u (homogeneousState φ) x = φ * ∫ y : SpatialTorus, u y := by
  rw [meanFieldPotential_apply, torusConv_apply]
  simp_rw [spaceDensity_homogeneousState, mul_comm _ φ]
  rw [integral_const_mul]
  congr 1
  let e : SpatialTorus ≃ᵐ SpatialTorus :=
    MeasurableEquiv.piCongrRight fun i ↦
      (MeasurableEquiv.neg UnitAddCircle).trans (MeasurableEquiv.addLeft (x i))
  have hmp :
      MeasurePreserving e (volume : Measure SpatialTorus) (volume : Measure SpatialTorus) := by
    change MeasurePreserving e (volume : Measure (UnitAddTorus (Fin 2)))
      (volume : Measure (UnitAddTorus (Fin 2)))
    dsimp only [e]
    rw [volume_eq_pi_haarAddCircle]
    exact MeasureTheory.measurePreserving_pi _ _ fun i ↦
      (measurePreserving_add_left (AddCircle.haarAddCircle (T := 1)) (x i)).comp
        (Measure.measurePreserving_neg (AddCircle.haarAddCircle (T := 1)))
  have he : ∀ y : SpatialTorus, u (x - y) = u (e y) := fun y ↦ by
    congr 1; ext i
    change x i - y i =
      ((MeasurableEquiv.neg UnitAddCircle).trans (MeasurableEquiv.addLeft (x i))) (y i)
    simp [sub_eq_add_neg]
  simp_rw [he]
  exact hmp.integral_comp' u

/-- For every mass `φ` and every interaction potential `u` on `SpatialTorus`, the homogeneous state
`f_*(x, θ) = φ / (2π)` has total mass `φ` and is a stationary state of all four rescaled
two-dimensional macroscopic models. -/
theorem homogeneousState_isStationary_allModels (Pe De φ : ℝ) (u : SpatialTorus → ℝ) :
    (∫ ξ : PhaseTorus, homogeneousState φ ξ) = φ ∧
      IsStationaryState (model1RHS Pe u) (homogeneousState φ) ∧
      IsStationaryState (model2RHS Pe De) (homogeneousState φ) ∧
      IsStationaryState (model3RHS Pe) (homogeneousState φ) ∧
      IsStationaryState (model4RHS Pe) (homogeneousState φ) := by
  refine ⟨integral_homogeneousState φ, ?_, ?_, ?_, ?_⟩
  · intro ξ
    have hpot : meanFieldPotential u (homogeneousState φ) =
        fun _ ↦ φ * ∫ y : SpatialTorus, u y :=
      funext (meanFieldPotential_homogeneousState u φ)
    simp [model1RHS_apply, phaseDivX_apply, phaseLaplacianX_apply,
      phaseLaplacianTheta_apply, hpot, torusPartDeriv_apply, addCircleDeriv_apply]
  · intro ξ
    simp [model2RHS_apply, phaseDivX_apply, phaseLaplacianX_apply,
      phaseLaplacianTheta_apply, torusPartDeriv_apply, addCircleDeriv_apply]
  · intro ξ
    simp [model3RHS_apply, phaseDivX_apply,
      phaseLaplacianTheta_apply, torusPartDeriv_apply, addCircleDeriv_apply]
  · intro ξ
    simp [model4RHS_apply, phaseDivX_apply,
      phaseLaplacianTheta_apply, torusPartDeriv_apply, addCircleDeriv_apply]

/-- For every occupied fraction `φ ∈ [0, 1]`, `homogeneousState φ` is nonnegative, has spatial
density `ρ_* ≡ φ ∈ [0, 1]` and total mass `φ`, and is stationary for all four rescaled models. -/
theorem homogeneousState_stationary_and_admissible (Pe De : ℝ) (u : SpatialTorus → ℝ)
    {φ : ℝ} (hφ : φ ∈ Icc (0 : ℝ) 1) :
    (∀ ξ, 0 ≤ homogeneousState φ ξ) ∧
      (∀ x, spaceDensity (homogeneousState φ) x ≤ 1) ∧
      (∫ ξ : PhaseTorus, homogeneousState φ ξ) = φ ∧
      IsStationaryState (model1RHS Pe u) (homogeneousState φ) ∧
      IsStationaryState (model2RHS Pe De) (homogeneousState φ) ∧
      IsStationaryState (model3RHS Pe) (homogeneousState φ) ∧
      IsStationaryState (model4RHS Pe) (homogeneousState φ) :=
  ⟨fun _ ↦ div_nonneg hφ.1 Real.two_pi_pos.le,
    fun x ↦ by rw [spaceDensity_homogeneousState]; exact hφ.2,
    homogeneousState_isStationary_allModels Pe De φ u⟩

/-! ### Unified full and symmetrized linearized operators for Models 2, 3, and 4 -/

/-- Index labelling the three local macroscopic models (Models 2, 3, and 4). -/
inductive LocalModelIndex : Type
  | model2
  | model3
  | model4
  deriving DecidableEq, Repr

/-- Free-propulsion advection operator `𝒯(f) = ∇_x · (f e(θ))`. -/
def advectionOp (f : PhaseTorus → ℝ) (ξ : PhaseTorus) : ℝ :=
  phaseDivX (fun η ↦ f η • orientationVec η.2) ξ

theorem advectionOp_def (f : PhaseTorus → ℝ) :
    advectionOp f = fun ξ ↦ phaseDivX (fun η ↦ f η • orientationVec η.2) ξ := by
  rfl

@[simp, grind =]
theorem advectionOp_apply (f : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    advectionOp f ξ = phaseDivX (fun η ↦ f η • orientationVec η.2) ξ := by
  rfl

/-- Effective spatial diffusion coefficient `α_i(φ)`: `α_2(φ) = D_e(φ)` and
`α_3(φ) = α_4(φ) = 1 - φ`. -/
def alphaCoeff (De : ℝ → ℝ) : LocalModelIndex → ℝ → ℝ
  | .model2, φ => De φ
  | .model3, φ => 1 - φ
  | .model4, φ => 1 - φ

@[simp, grind =]
theorem alphaCoeff_model2 (De : ℝ → ℝ) (φ : ℝ) : alphaCoeff De .model2 φ = De φ := by rfl

@[simp, grind =]
theorem alphaCoeff_model3 (De : ℝ → ℝ) (φ : ℝ) : alphaCoeff De .model3 φ = 1 - φ := by rfl

@[simp, grind =]
theorem alphaCoeff_model4 (De : ℝ → ℝ) (φ : ℝ) : alphaCoeff De .model4 φ = 1 - φ := by rfl

/-- Symmetric advection-polarisation coupling coefficient `β_i(Pe, φ)`:
`β_2 = β_4 = φ Pe / 2` and `β_3 = φ Pe`. -/
def betaCoeff (Pe φ : ℝ) : LocalModelIndex → ℝ
  | .model2 => φ * Pe / 2
  | .model3 => φ * Pe
  | .model4 => φ * Pe / 2

@[simp, grind =]
theorem betaCoeff_model2 (Pe φ : ℝ) : betaCoeff Pe φ .model2 = φ * Pe / 2 := by rfl

@[simp, grind =]
theorem betaCoeff_model3 (Pe φ : ℝ) : betaCoeff Pe φ .model3 = φ * Pe := by rfl

@[simp, grind =]
theorem betaCoeff_model4 (Pe φ : ℝ) : betaCoeff Pe φ .model4 = φ * Pe / 2 := by rfl

/-- Symmetric cross-diffusion coefficient `γ_i(φ)`: `γ_2 = 0`, `γ_3 = 3 φ`, and `γ_4 = φ`. -/
def gammaCoeff (φ : ℝ) : LocalModelIndex → ℝ
  | .model2 => 0
  | .model3 => 3 * φ
  | .model4 => φ

@[simp, grind =]
theorem gammaCoeff_model2 (φ : ℝ) : gammaCoeff φ .model2 = 0 := by rfl

@[simp, grind =]
theorem gammaCoeff_model3 (φ : ℝ) : gammaCoeff φ .model3 = 3 * φ := by rfl

@[simp, grind =]
theorem gammaCoeff_model4 (φ : ℝ) : gammaCoeff φ .model4 = φ := by rfl

/-- Nonlocal and cross-diffusion linearized flux operator `ℒ_i(f̃)` for Models 2, 3, and 4. -/
def linearizedFlux (Pe : ℝ) : LocalModelIndex → (PhaseTorus → ℝ) → PhaseTorus → Vec2
  | .model2, f, ξ => (Pe / (2 * Real.pi) * spaceDensity f ξ.1) • orientationVec ξ.2
  | .model3, f, ξ =>
      (Pe / (2 * Real.pi)) • (spaceDensity f ξ.1 • orientationVec ξ.2 - polarisation f ξ.1) +
        (3 / (2 * Real.pi)) • spatialGrad (spaceDensity f) ξ.1
  | .model4, f, ξ =>
      (Pe / (2 * Real.pi) * spaceDensity f ξ.1) • orientationVec ξ.2 +
        (1 / (2 * Real.pi)) • spatialGrad (spaceDensity f) ξ.1

@[simp, grind =]
theorem linearizedFlux_model2 (Pe : ℝ) (f : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    linearizedFlux Pe .model2 f ξ =
      (Pe / (2 * Real.pi) * spaceDensity f ξ.1) • orientationVec ξ.2 := by
  rfl

@[simp, grind =]
theorem linearizedFlux_model3 (Pe : ℝ) (f : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    linearizedFlux Pe .model3 f ξ =
      (Pe / (2 * Real.pi)) • (spaceDensity f ξ.1 • orientationVec ξ.2 - polarisation f ξ.1) +
        (3 / (2 * Real.pi)) • spatialGrad (spaceDensity f) ξ.1 := by
  rfl

@[simp, grind =]
theorem linearizedFlux_model4 (Pe : ℝ) (f : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    linearizedFlux Pe .model4 f ξ =
      (Pe / (2 * Real.pi) * spaceDensity f ξ.1) • orientationVec ξ.2 +
        (1 / (2 * Real.pi)) • spatialGrad (spaceDensity f) ξ.1 := by
  rfl

/-- Full linearized generator `L_i(f̂)` around `f_* = φ / (2π)` for Models 2, 3, and 4. -/
def linearizedOp (De : ℝ → ℝ) (Pe φ : ℝ) (idx : LocalModelIndex) (f : PhaseTorus → ℝ)
    (ξ : PhaseTorus) : ℝ :=
  -(1 - φ) * Pe * advectionOp f ξ +
    alphaCoeff De idx φ * phaseLaplacianX f ξ +
    phaseLaplacianTheta f ξ +
    φ * phaseDivX (linearizedFlux Pe idx f) ξ

theorem linearizedOp_def (De : ℝ → ℝ) (Pe φ : ℝ) (idx : LocalModelIndex) (f : PhaseTorus → ℝ) :
    linearizedOp De Pe φ idx f = fun ξ ↦
      -(1 - φ) * Pe * advectionOp f ξ +
        alphaCoeff De idx φ * phaseLaplacianX f ξ +
        phaseLaplacianTheta f ξ +
        φ * phaseDivX (linearizedFlux Pe idx f) ξ := by
  rfl

@[simp, grind =]
theorem linearizedOp_apply (De : ℝ → ℝ) (Pe φ : ℝ) (idx : LocalModelIndex) (f : PhaseTorus → ℝ)
    (ξ : PhaseTorus) :
    linearizedOp De Pe φ idx f ξ =
      -(1 - φ) * Pe * advectionOp f ξ +
        alphaCoeff De idx φ * phaseLaplacianX f ξ +
        phaseLaplacianTheta f ξ +
        φ * phaseDivX (linearizedFlux Pe idx f) ξ := by
  rfl

/-- Symmetrized linearized generator
`L_i^S(f̂) = ∇ · [α_i ∇f̂ + (β_i / (2π))(ρ̂ e(θ) - p̂) + (γ_i / (2π)) ∇ρ̂] + ∂_θ² f̂`
for Models 2, 3, and 4. -/
def symmetricLinearizedOp (De : ℝ → ℝ) (Pe φ : ℝ) (idx : LocalModelIndex) (f : PhaseTorus → ℝ)
    (ξ : PhaseTorus) : ℝ :=
  phaseDivX (fun η ↦
      alphaCoeff De idx φ • phaseGradX f η +
        (betaCoeff Pe φ idx / (2 * Real.pi)) •
          (spaceDensity f η.1 • orientationVec η.2 - polarisation f η.1) +
        (gammaCoeff φ idx / (2 * Real.pi)) • spatialGrad (spaceDensity f) η.1) ξ +
    phaseLaplacianTheta f ξ

theorem symmetricLinearizedOp_def (De : ℝ → ℝ) (Pe φ : ℝ) (idx : LocalModelIndex)
    (f : PhaseTorus → ℝ) :
    symmetricLinearizedOp De Pe φ idx f = fun ξ ↦
      phaseDivX (fun η ↦
          alphaCoeff De idx φ • phaseGradX f η +
            (betaCoeff Pe φ idx / (2 * Real.pi)) •
              (spaceDensity f η.1 • orientationVec η.2 - polarisation f η.1) +
            (gammaCoeff φ idx / (2 * Real.pi)) • spatialGrad (spaceDensity f) η.1) ξ +
        phaseLaplacianTheta f ξ := by
  rfl

@[simp, grind =]
theorem symmetricLinearizedOp_apply (De : ℝ → ℝ) (Pe φ : ℝ) (idx : LocalModelIndex)
    (f : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    symmetricLinearizedOp De Pe φ idx f ξ =
      phaseDivX (fun η ↦
          alphaCoeff De idx φ • phaseGradX f η +
            (betaCoeff Pe φ idx / (2 * Real.pi)) •
              (spaceDensity f η.1 • orientationVec η.2 - polarisation f η.1) +
            (gammaCoeff φ idx / (2 * Real.pi)) • spatialGrad (spaceDensity f) η.1) ξ +
        phaseLaplacianTheta f ξ := by
  rfl

end Papers.arxiv_2110_07054
end
