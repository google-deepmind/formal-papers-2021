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

public import Papers.arxiv_2110_07054.Dispersion2D
public import PaperLib.NumericalAnalysis.FiniteVolume.TPFA.Upwind
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Mobility-Velocity Form, Finite-Volume Upwind Positivity, and Cluster Probabilities

This module formalizes Section 3.2.2 (lines 717–818), Section 4.1–4.2 (lines 827–892), and
Appendix C (lines 1309–1316) of *Phase Separation in Systems of Interacting Active Brownian
Particles* (`arXiv:2110.07054v4`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_07054.phaseDiv3`,
  `Papers.arxiv_2110_07054.neg_phaseDiv3_model2_eq_model2RHS`,
  `Papers.arxiv_2110_07054.neg_phaseDiv3_model3_eq_model3RHS`,
  `Papers.arxiv_2110_07054.neg_phaseDiv3_model4_eq_model4RHS`,
  `Papers.arxiv_2110_07054.fderiv_model4NegVelocityPotentialLift_eq`,
  `Papers.arxiv_2110_07054.model4IntegratedMobility`,
  `Papers.arxiv_2110_07054.model4IntegratedMobility_eq`: mobility-velocity reformulation
  `-∇_ξ · (M U) = model{2,3,4}RHS`, lifted gradient potential identity, and integrated mobility
  `m₁₁ = ρ(1 - ρ)` for Model 4.
* `Papers.arxiv_2110_07054.PhaseGrid`, `Papers.arxiv_2110_07054.upwindFlux`,
  `Papers.arxiv_2110_07054.upwindFlux_eq_tpfa_upwindFlux`,
  `Papers.arxiv_2110_07054.clippedMobility`, `Papers.arxiv_2110_07054.fvSemiDiscreteRHS`,
  `Papers.arxiv_2110_07054.fvDiscreteMass`, `Papers.arxiv_2110_07054.fvEulerStep`,
  `Papers.arxiv_2110_07054.sum_fvSemiDiscreteRHS_eq_zero`,
  `Papers.arxiv_2110_07054.fvDiscreteMass_fvEulerStep`,
  `Papers.arxiv_2110_07054.fvEulerStep_nonneg_of_cfl`,
  `Papers.arxiv_2110_07054.exists_fvEulerStep_cfl_witness`,
  `Papers.arxiv_2110_07054.fvInitialPerturbation`,
  `Papers.arxiv_2110_07054.fvInitialPerturbation_mass_eq`,
  `Papers.arxiv_2110_07054.fvSymmetricMode2D`,
  `Papers.arxiv_2110_07054.fvSymmetricMode2D_eigenvalue`,
  `Papers.arxiv_2110_07054.fvPerturbationNorm`,
  `Papers.arxiv_2110_07054.IsFVLinearlyStable`,
  `Papers.arxiv_2110_07054.IsFVLyapunovStable`,
  `Papers.arxiv_2110_07054.IsFVUnstable`: periodic 3D finite-volume upwind scheme, TPFA upwind
  bridge, exact mass conservation, 6-wave CFL positivity preservation with concrete non-vacuity
  witness, initial perturbations, and empirical stability classifications.
* `Papers.arxiv_2110_07054.mooreFullClusterProb`,
  `Papers.arxiv_2110_07054.mooreFullClusterProb_eq_prod`,
  `Papers.arxiv_2110_07054.mooreFullClusterProb_pos_and_lt_one`,
  `Papers.arxiv_2110_07054.mooreUniformClusterFraction`,
  `Papers.arxiv_2110_07054.mooreClusterRelDiff`: uniform lattice Moore-neighborhood cluster
  probability `p_9(N, M)` via `TauCeti.Probability.hypergeometricMeasure`, strict bounds and
  monotonicity, and cluster fraction differences `ΔP_9`, `δP_9`.

## Source correspondence

* `p1_arxivF.tex` (`arXiv:2110.07054v4`): Section 3.2.2, Section 4.1–4.2 (lines 827–892),
  and Appendix C (`\label{eq:p9unif}`, lines 1309–1316).
* Note on rescaled Model 4 velocity potential (line 738): in the rescaled equation `\cref{model4_c}`
  the drift coefficient is the Péclet number `Pe`, whereas line 738 prints `v_0 E_θ` using the
  unrescaled speed symbol `v_0`. The lifted potential identity below uses `Pe` consistently with
  `\cref{model4_c}`.
* Note on 1D `x`-velocity stencil typography (`p1_arxivF.tex:764`): the source prints scalar
  `e(k Δθ)` in `U^x_{i+1/2,j,k}`, where the first component `cos(k Δθ) = (e(k Δθ))₀` of
  `e(k Δθ) = (cos(k Δθ), sin(k Δθ))` is meant (matching `fvModel2SpatialVel`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_07054

open AddCircle Filter MeasureTheory Real Set Topology TauCeti.UnitAddTorus TauCeti.Probability
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### Mobility-velocity reformulation of Models 2, 3, and 4 -/

/-- Three-dimensional phase-space divergence `∇_ξ · F = ∇_x · (F₀, F₁) + ∂_θ F₂` on
`PhaseTorus`. -/
def phaseDiv3 (F : PhaseTorus → Fin 3 → ℝ) (ξ : PhaseTorus) : ℝ :=
  phaseDivX (fun η ↦ WithLp.toLp 2 fun i : Fin 2 ↦ F η i.castSucc) ξ +
    phaseDerivTheta (fun η ↦ F η 2) ξ

theorem phaseDiv3_def (F : PhaseTorus → Fin 3 → ℝ) :
    phaseDiv3 F = fun ξ ↦
      phaseDivX (fun η ↦ WithLp.toLp 2 fun i : Fin 2 ↦ F η i.castSucc) ξ +
        phaseDerivTheta (fun η ↦ F η 2) ξ := by rfl

@[simp, grind =]
theorem phaseDiv3_apply (F : PhaseTorus → Fin 3 → ℝ) (ξ : PhaseTorus) :
    phaseDiv3 F ξ =
      phaseDivX (fun η ↦ WithLp.toLp 2 fun i : Fin 2 ↦ F η i.castSucc) ξ +
        phaseDerivTheta (fun η ↦ F η 2) ξ := by rfl

/-- Assemble a spatial `Vec2` and an angular component into a `Fin 3 → ℝ` phase-space vector. -/
def phaseVec3 (v : Vec2) (w : ℝ) : Fin 3 → ℝ
  | 0 => v.ofLp 0
  | 1 => v.ofLp 1
  | 2 => w

@[simp, grind =] theorem phaseVec3_zero (v : Vec2) (w : ℝ) : phaseVec3 v w 0 = v.ofLp 0 := by rfl
@[simp, grind =] theorem phaseVec3_one (v : Vec2) (w : ℝ) : phaseVec3 v w 1 = v.ofLp 1 := by rfl
@[simp, grind =] theorem phaseVec3_two (v : Vec2) (w : ℝ) : phaseVec3 v w 2 = w := by rfl

theorem phaseVec3_castSucc (v : Vec2) (w : ℝ) (i : Fin 2) :
    phaseVec3 v w i.castSucc = v.ofLp i := by fin_cases i <;> rfl

/-- Diagonal mobility entries `M = f I_3` for Model 2. -/
def model2Mobility (f : PhaseTorus → ℝ) (η : PhaseTorus) (_ : Fin 3) : ℝ := f η

@[simp, grind =]
theorem model2Mobility_apply (f : PhaseTorus → ℝ) (η : PhaseTorus) (k : Fin 3) :
    model2Mobility f η k = f η := by rfl

/-- Diagonal mobility entries `M = diag(f(1 - ρ), f(1 - ρ), f)` for Models 3 and 4. -/
def model34Mobility (f : PhaseTorus → ℝ) (η : PhaseTorus) : Fin 3 → ℝ
  | 0 => f η * (1 - spaceDensity f η.1)
  | 1 => f η * (1 - spaceDensity f η.1)
  | 2 => f η

@[simp, grind =] theorem model34Mobility_zero (f : PhaseTorus → ℝ) (η : PhaseTorus) :
    model34Mobility f η 0 = f η * (1 - spaceDensity f η.1) := by rfl

@[simp, grind =] theorem model34Mobility_one (f : PhaseTorus → ℝ) (η : PhaseTorus) :
    model34Mobility f η 1 = f η * (1 - spaceDensity f η.1) := by rfl

@[simp, grind =] theorem model34Mobility_two (f : PhaseTorus → ℝ) (η : PhaseTorus) :
    model34Mobility f η 2 = f η := by rfl

theorem model34Mobility_castSucc (f : PhaseTorus → ℝ) (η : PhaseTorus) (i : Fin 2) :
    model34Mobility f η i.castSucc = f η * (1 - spaceDensity f η.1) := by
  fin_cases i <;> rfl

/-- Phase-space velocity vector `U = (Pe (1 - ρ) e(θ) - De ∇_x log f, -∂_θ log f)` for
Model 2. -/
def model2Velocity (Pe De : ℝ) (f : PhaseTorus → ℝ) (η : PhaseTorus) : Fin 3 → ℝ :=
  phaseVec3 ((Pe * (1 - spaceDensity f η.1)) • orientationVec η.2 -
    De • phaseGradX (fun ζ ↦ Real.log (f ζ)) η) (-phaseDerivTheta (fun ζ ↦ Real.log (f ζ)) η)

@[simp, grind =]
theorem model2Velocity_apply (Pe De : ℝ) (f : PhaseTorus → ℝ) (η : PhaseTorus) (k : Fin 3) :
    model2Velocity Pe De f η k = phaseVec3 ((Pe * (1 - spaceDensity f η.1)) • orientationVec η.2 -
      De • phaseGradX (fun ζ ↦ Real.log (f ζ)) η)
      (-phaseDerivTheta (fun ζ ↦ Real.log (f ζ)) η) k := by rfl

/-- Phase-space velocity vector
`U = (Pe (e(θ) + p / (1 - ρ)) - ∇_x (log f - 3 log(1 - ρ)), -∂_θ log f)` for Model 3. -/
def model3Velocity (Pe : ℝ) (f : PhaseTorus → ℝ) (η : PhaseTorus) : Fin 3 → ℝ :=
  phaseVec3 (Pe • (orientationVec η.2 + (1 - spaceDensity f η.1)⁻¹ • polarisation f η.1) -
    phaseGradX (fun ζ ↦ Real.log (f ζ) - 3 * Real.log (1 - spaceDensity f ζ.1)) η)
    (-phaseDerivTheta (fun ζ ↦ Real.log (f ζ)) η)

@[simp, grind =]
theorem model3Velocity_apply (Pe : ℝ) (f : PhaseTorus → ℝ) (η : PhaseTorus) (k : Fin 3) :
    model3Velocity Pe f η k = phaseVec3
      (Pe • (orientationVec η.2 + (1 - spaceDensity f η.1)⁻¹ • polarisation f η.1) -
        phaseGradX (fun ζ ↦ Real.log (f ζ) - 3 * Real.log (1 - spaceDensity f ζ.1)) η)
      (-phaseDerivTheta (fun ζ ↦ Real.log (f ζ)) η) k := by rfl

/-- Phase-space velocity vector
`U = (Pe e(θ) - ∇_x (log f - log(1 - ρ)), -∂_θ log f)` for Model 4. -/
def model4Velocity (Pe : ℝ) (f : PhaseTorus → ℝ) (η : PhaseTorus) : Fin 3 → ℝ :=
  phaseVec3 (Pe • orientationVec η.2 -
    phaseGradX (fun ζ ↦ Real.log (f ζ) - Real.log (1 - spaceDensity f ζ.1)) η)
    (-phaseDerivTheta (fun ζ ↦ Real.log (f ζ)) η)

@[simp, grind =]
theorem model4Velocity_apply (Pe : ℝ) (f : PhaseTorus → ℝ) (η : PhaseTorus) (k : Fin 3) :
    model4Velocity Pe f η k = phaseVec3 (Pe • orientationVec η.2 -
      phaseGradX (fun ζ ↦ Real.log (f ζ) - Real.log (1 - spaceDensity f ζ.1)) η)
      (-phaseDerivTheta (fun ζ ↦ Real.log (f ζ)) η) k := by rfl

/-- Linear directional potential `E_θ(x) = cos θ · x₀ + sin θ · x₁` scaled by `Pe` on lifted
spatial coordinates `Fin 2 → ℝ`. -/
def model4LinearPotential (Pe : ℝ) (θ : AngleCircle) (y : Fin 2 → ℝ) : ℝ :=
  Pe * ((orientationVec θ).ofLp 0 * y 0 + (orientationVec θ).ofLp 1 * y 1)

@[simp, grind =]
theorem model4LinearPotential_apply (Pe : ℝ) (θ : AngleCircle) (y : Fin 2 → ℝ) :
    model4LinearPotential Pe θ y =
      Pe * ((orientationVec θ).ofLp 0 * y 0 + (orientationVec θ).ofLp 1 * y 1) := by rfl

/-- Lifted negative velocity potential
`-ζ(x, θ) = Pe E_θ(x) - log f(x, θ) + log(1 - ρ(x))` on `Fin 2 → ℝ` for Model 4. -/
def model4NegVelocityPotentialLift (Pe : ℝ) (f : PhaseTorus → ℝ) (θ : AngleCircle)
    (y : Fin 2 → ℝ) : ℝ :=
  model4LinearPotential Pe θ y - Real.log (torusLift (fun z ↦ f (z, θ)) y) +
    Real.log (1 - torusLift (spaceDensity f) y)

@[simp, grind =]
theorem model4NegVelocityPotentialLift_apply (Pe : ℝ) (f : PhaseTorus → ℝ) (θ : AngleCircle)
    (y : Fin 2 → ℝ) :
    model4NegVelocityPotentialLift Pe f θ y =
      model4LinearPotential Pe θ y - Real.log (torusLift (fun z ↦ f (z, θ)) y) +
        Real.log (1 - torusLift (spaceDensity f) y) := by rfl

private lemma phaseDerivTheta_log {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f)
    (hf_pos : ∀ ξ, 0 < f ξ) (η : PhaseTorus) :
    phaseDerivTheta (fun ζ ↦ Real.log (f ζ)) η = phaseDerivTheta f η / f η := by
  have hd := hasDerivAt_addCircle (u := fun θ ↦ f (η.1, θ)) (hf.angleSlice η.1) η.2 0
  have hη0 : η.2 + ((0 : ℝ) : AngleCircle) = η.2 := by simp
  rw [hη0] at hd
  have hlog := (hd.log (by simpa [hη0] using (hf_pos η).ne')).deriv
  rw [phaseDerivTheta_apply, addCircleDeriv_apply]
  simpa [hη0] using hlog

private lemma phaseGradX_log_coord {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f)
    (hf_pos : ∀ ξ, 0 < f ξ) (η : PhaseTorus) (i : Fin 2) :
    (phaseGradX (fun ζ ↦ Real.log (f ζ)) η).ofLp i = (phaseGradX f η).ofLp i / f η := by
  have hd := hasDerivAt_torus_single ((isSmoothSpatial_iff 1 _).mp (hf.spatialSlice η.2)) i η.1 0
  have hη0 : η.1 + Pi.single i ((0 : ℝ) : UnitAddCircle) = η.1 := by simp
  rw [hη0] at hd
  have hlog := (hd.log (by rw [hη0]; exact (hf_pos η).ne')).deriv
  rw [phaseGradX_apply_coord, torusPartDeriv_apply]
  simpa [hη0, phaseGradX_apply_coord] using hlog

private lemma phaseGradX_log_sub_mul_log_coord (c : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 1 f) (hf_pos : ∀ ξ, 0 < f ξ)
    (hρ : ∀ x, spaceDensity f x ≠ 1) (η : PhaseTorus) (i : Fin 2) :
    (phaseGradX (fun ζ ↦ Real.log (f ζ) - c * Real.log (1 - spaceDensity f ζ.1)) η).ofLp i =
      (phaseGradX f η).ofLp i / f η +
        c * (spatialGrad (spaceDensity f) η.1).ofLp i / (1 - spaceDensity f η.1) := by
  have hη0 : η.1 + Pi.single i ((0 : ℝ) : UnitAddCircle) = η.1 := by simp
  have hdf := hasDerivAt_torus_single ((isSmoothSpatial_iff 1 _).mp (hf.spatialSlice η.2)) i η.1 0
  have hdρ := hasDerivAt_torus_single
    ((isSmoothSpatial_iff 1 _).mp (isSmoothSpatial_spaceDensity (n := 1) hf)) i η.1 0
  rw [hη0] at hdf hdρ
  have hd_one_sub :
      HasDerivAt (fun s : ℝ ↦ 1 - spaceDensity f (η.1 + Pi.single i (s : UnitAddCircle)))
        (-(spatialGrad (spaceDensity f) η.1).ofLp i) 0 := by
    simpa [spatialGrad_apply_coord] using hdρ.const_sub 1
  have h1ρ : 1 - spaceDensity f η.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (hρ η.1))
  have hsub := ((hdf.log (by rw [hη0]; exact (hf_pos η).ne')).sub
    ((hd_one_sub.log (by rw [hη0]; exact h1ρ)).const_mul c)).deriv
  rw [phaseGradX_apply_coord, torusPartDeriv_apply]
  rw [show (fun s : ℝ ↦
      Real.log (f (η.1 + Pi.single i (s : UnitAddCircle), η.2)) -
        c * Real.log (1 - spaceDensity f (η.1 + Pi.single i (s : UnitAddCircle)))) =
      (fun s : ℝ ↦ Real.log (f (η.1 + Pi.single i (s : UnitAddCircle), η.2))) -
        (fun s : ℝ ↦ c * Real.log (1 - spaceDensity f (η.1 + Pi.single i (s : UnitAddCircle)))) by
    rfl]
  rw [hsub, hη0, phaseGradX_apply_coord]
  ring

private lemma phaseDerivTheta_mul_neg_log {f : PhaseTorus → ℝ} (hf1 : IsSmoothPhase 1 f)
    (hf_pos : ∀ ξ, 0 < f ξ) (ξ : PhaseTorus) :
    phaseDerivTheta (fun η ↦ f η * (-phaseDerivTheta (fun ζ ↦ Real.log (f ζ)) η)) ξ =
      -phaseLaplacianTheta f ξ := by
  have hfn : (fun η : PhaseTorus ↦ f η * (-phaseDerivTheta (fun ζ ↦ Real.log (f ζ)) η)) =
      fun η ↦ (-1 : ℝ) * phaseDerivTheta f η := funext fun η ↦ by
    rw [phaseDerivTheta_log hf1 hf_pos η]
    have hne : f η ≠ 0 := (hf_pos η).ne'
    field_simp [hne]
  rw [hfn, phaseDerivTheta_apply, phaseLaplacianTheta_apply]
  simp_rw [phaseDerivTheta_apply]
  rw [addCircleDeriv_const_mul]
  ring

private lemma phaseDivX_sub {F G : PhaseTorus → Vec2} {ξ : PhaseTorus}
    (hF : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦ (F (z, ξ.2)).ofLp i))
    (hG : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦ (G (z, ξ.2)).ofLp i)) :
    phaseDivX (fun η ↦ F η - G η) ξ = phaseDivX F ξ - phaseDivX G ξ := by
  have hGneg : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦ ((-1 : ℝ) • G (z, ξ.2)).ofLp i) :=
    fun i ↦ contDiff_torusLift_const_mul (-1) (hG i)
  have heq : (fun z : SpatialTorus ↦ F (z, ξ.2) - G (z, ξ.2)) =
      fun z ↦ F (z, ξ.2) + (-1 : ℝ) • G (z, ξ.2) := funext fun z ↦ by
    ext i; simp [sub_eq_add_neg]
  rw [phaseDivX_eq_spatialDiv, heq, spatialDiv_add hF hGneg, spatialDiv_smul,
    phaseDivX_eq_spatialDiv, phaseDivX_eq_spatialDiv]
  ring

private lemma contDiff_phaseGradX_slice {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f)
    (θ : AngleCircle) (i : Fin 2) :
    ContDiff ℝ 1 (torusLift fun z ↦ (phaseGradX f (z, θ)).ofLp i) := by
  simp_rw [phaseGradX_apply_coord]
  exact (isSmoothSpatial_iff 1 _).mp (isSmoothSpatial_torusPartDeriv 1 (hf.spatialSlice θ) le_rfl i)

private lemma contDiff_spatialGrad_spaceDensity_coord {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f)
    (i : Fin 2) :
    ContDiff ℝ 1 (torusLift fun z ↦ (spatialGrad (spaceDensity f) z).ofLp i) := by
  simp_rw [spatialGrad_apply_coord]
  exact (isSmoothSpatial_iff 1 _).mp
    (isSmoothSpatial_torusPartDeriv 1 (isSmoothSpatial_spaceDensity (n := 2) hf) le_rfl i)

/-- Exact mobility-velocity equivalence for Model 2:
`-∇_ξ · (M₂ U₂) = model2RHS Pe De f` for every `C²` strictly positive density `f`. -/
theorem neg_phaseDiv3_model2_eq_model2RHS (Pe De : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) (hf_pos : ∀ ξ, 0 < f ξ) (ξ : PhaseTorus) :
    -phaseDiv3 (fun η k ↦ model2Mobility f η k * model2Velocity Pe De f η k) ξ =
      model2RHS Pe De f ξ := by
  have hf1 : IsSmoothPhase 1 f := hf.of_le one_le_two
  have hflux_eq :
      (fun η : PhaseTorus ↦ WithLp.toLp 2 fun i : Fin 2 ↦
        model2Mobility f η i.castSucc * model2Velocity Pe De f η i.castSucc) =
      fun η ↦ (Pe * (f η * (1 - spaceDensity f η.1))) • orientationVec η.2 -
        De • phaseGradX f η := by
    ext η i; dsimp only
    rw [model2Mobility_apply, model2Velocity_apply, phaseVec3_castSucc]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, phaseGradX_log_coord hf1 hf_pos η i]
    have hne : f η ≠ 0 := (hf_pos η).ne'
    field_simp [hne]
  have hslice1 := (isSmoothSpatial_iff 1 _).mp (hf1.spatialSlice ξ.2)
  have hρ1 := (isSmoothSpatial_iff 1 _).mp (isSmoothSpatial_spaceDensity (n := 1) hf1)
  have hadv_cd : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦
      ((Pe * (f (z, ξ.2) * (1 - spaceDensity f z))) • orientationVec ξ.2).ofLp i) := fun _ ↦
    contDiff_torusLift_mul_const (contDiff_torusLift_const_mul Pe
      (contDiff_torusLift_mul hslice1 (contDiff_torusLift_sub (contDiff_torusLift_const 1) hρ1))) _
  have hdiff_cd : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦
      (De • phaseGradX f (z, ξ.2)).ofLp i) :=
    fun i ↦ contDiff_torusLift_const_mul De (contDiff_phaseGradX_slice hf ξ.2 i)
  rw [phaseDiv3_apply, hflux_eq, phaseDivX_sub hadv_cd hdiff_cd]
  have hang := phaseDerivTheta_mul_neg_log hf1 hf_pos ξ
  simp only [model2Mobility_apply, model2Velocity_apply, phaseVec3_two] at hang ⊢
  rw [hang]
  have hadv_pull :
      phaseDivX (fun η ↦ (Pe * (f η * (1 - spaceDensity f η.1))) • orientationVec η.2) ξ =
        Pe * phaseDivX (fun η ↦ (f η * (1 - spaceDensity f η.1)) • orientationVec η.2) ξ := by
    have heq : (fun z : SpatialTorus ↦
        (Pe * (f (z, ξ.2) * (1 - spaceDensity f z))) • orientationVec ξ.2) =
        fun z ↦ Pe • ((f (z, ξ.2) * (1 - spaceDensity f z)) • orientationVec ξ.2) := by
      ext z i; simp [smul_smul]
    rw [phaseDivX_eq_spatialDiv, heq, spatialDiv_smul, phaseDivX_eq_spatialDiv]
  have hdiff_pull : phaseDivX (fun η ↦ De • phaseGradX f η) ξ = De * phaseLaplacianX f ξ := by
    rw [phaseDivX_eq_spatialDiv, spatialDiv_smul, ← phaseLaplacianX_eq_spatialDiv]
  rw [hadv_pull, hdiff_pull, model2RHS_apply]; ring

/-- Exact mobility-velocity equivalence for Model 3:
`-∇_ξ · (M₃ U₃) = model3RHS Pe f` for every `C²` strictly positive density `f` with `ρ ≠ 1`. -/
theorem neg_phaseDiv3_model3_eq_model3RHS (Pe : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) (hf_pos : ∀ ξ, 0 < f ξ)
    (hρ : ∀ x, spaceDensity f x ≠ 1) (ξ : PhaseTorus) :
    -phaseDiv3 (fun η k ↦ model34Mobility f η k * model3Velocity Pe f η k) ξ =
      model3RHS Pe f ξ := by
  have hf1 : IsSmoothPhase 1 f := hf.of_le one_le_two
  have hflux_eq :
      (fun η : PhaseTorus ↦ WithLp.toLp 2 fun i : Fin 2 ↦
        model34Mobility f η i.castSucc * model3Velocity Pe f η i.castSucc) =
      fun η ↦ Pe • ((f η * (1 - spaceDensity f η.1)) • orientationVec η.2 +
            f η • polarisation f η.1) -
          ((1 - spaceDensity f η.1) • phaseGradX f η +
            (3 * f η) • spatialGrad (spaceDensity f) η.1) := by
    ext η i; dsimp only
    rw [model34Mobility_castSucc, model3Velocity_apply, phaseVec3_castSucc]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      phaseGradX_log_sub_mul_log_coord 3 hf1 hf_pos hρ η i]
    have hne : f η ≠ 0 := (hf_pos η).ne'
    have h1ρ : 1 - spaceDensity f η.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (hρ η.1))
    field_simp [hne, h1ρ]
  have hslice1 := (isSmoothSpatial_iff 1 _).mp (hf1.spatialSlice ξ.2)
  have hρ1 := (isSmoothSpatial_iff 1 _).mp (isSmoothSpatial_spaceDensity (n := 1) hf1)
  have hp1 : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦ (polarisation f z).ofLp i) :=
    fun i ↦ (isSmoothSpatial_iff 1 _).mp (isSmoothSpatial_polarisation_coord (n := 1) hf1 i)
  have hadv_cd : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦
      (Pe • ((f (z, ξ.2) * (1 - spaceDensity f z)) • orientationVec ξ.2 +
        f (z, ξ.2) • polarisation f z)).ofLp i) := fun i ↦
    contDiff_torusLift_const_mul Pe (contDiff_torusLift_add
      (contDiff_torusLift_mul_const (contDiff_torusLift_mul hslice1
        (contDiff_torusLift_sub (contDiff_torusLift_const 1) hρ1)) _)
      (contDiff_torusLift_mul hslice1 (hp1 i)))
  have hdiff_cd : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦
      ((1 - spaceDensity f z) • phaseGradX f (z, ξ.2) +
        (3 * f (z, ξ.2)) • spatialGrad (spaceDensity f) z).ofLp i) := fun i ↦
    contDiff_torusLift_add
      (contDiff_torusLift_mul (contDiff_torusLift_sub (contDiff_torusLift_const 1) hρ1)
        (contDiff_phaseGradX_slice hf ξ.2 i))
      (contDiff_torusLift_mul (contDiff_torusLift_const_mul 3 hslice1)
        (contDiff_spatialGrad_spaceDensity_coord hf i))
  rw [phaseDiv3_apply, hflux_eq, phaseDivX_sub hadv_cd hdiff_cd]
  have hang := phaseDerivTheta_mul_neg_log hf1 hf_pos ξ
  simp only [model34Mobility_two, model3Velocity_apply, phaseVec3_two] at hang ⊢
  rw [hang]
  have hadv_pull :
      phaseDivX (fun η ↦ Pe • ((f η * (1 - spaceDensity f η.1)) • orientationVec η.2 +
          f η • polarisation f η.1)) ξ =
        Pe * phaseDivX (fun η ↦ (f η * (1 - spaceDensity f η.1)) • orientationVec η.2 +
          f η • polarisation f η.1) ξ := by
    rw [phaseDivX_eq_spatialDiv, spatialDiv_smul, phaseDivX_eq_spatialDiv]
  rw [hadv_pull, model3RHS_apply]; ring

/-- Exact mobility-velocity equivalence for Model 4:
`-∇_ξ · (M₄ U₄) = model4RHS Pe f` for every `C²` strictly positive density `f` with `ρ ≠ 1`. -/
theorem neg_phaseDiv3_model4_eq_model4RHS (Pe : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) (hf_pos : ∀ ξ, 0 < f ξ)
    (hρ : ∀ x, spaceDensity f x ≠ 1) (ξ : PhaseTorus) :
    -phaseDiv3 (fun η k ↦ model34Mobility f η k * model4Velocity Pe f η k) ξ =
      model4RHS Pe f ξ := by
  have hf1 : IsSmoothPhase 1 f := hf.of_le one_le_two
  have hflux_eq :
      (fun η : PhaseTorus ↦ WithLp.toLp 2 fun i : Fin 2 ↦
        model34Mobility f η i.castSucc * model4Velocity Pe f η i.castSucc) =
      fun η ↦ Pe • ((f η * (1 - spaceDensity f η.1)) • orientationVec η.2) -
          ((1 - spaceDensity f η.1) • phaseGradX f η +
            f η • spatialGrad (spaceDensity f) η.1) := by
    ext η i; dsimp only
    rw [model34Mobility_castSucc, model4Velocity_apply, phaseVec3_castSucc]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      show Real.log (f _) - Real.log (1 - spaceDensity f _) =
        Real.log (f _) - 1 * Real.log (1 - spaceDensity f _) from by ring,
      phaseGradX_log_sub_mul_log_coord 1 hf1 hf_pos hρ η i]
    have hne : f η ≠ 0 := (hf_pos η).ne'
    have h1ρ : 1 - spaceDensity f η.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (hρ η.1))
    field_simp [hne, h1ρ]
  have hslice1 := (isSmoothSpatial_iff 1 _).mp (hf1.spatialSlice ξ.2)
  have hρ1 := (isSmoothSpatial_iff 1 _).mp (isSmoothSpatial_spaceDensity (n := 1) hf1)
  have hadv_cd : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦
      (Pe • ((f (z, ξ.2) * (1 - spaceDensity f z)) • orientationVec ξ.2)).ofLp i) := fun _ ↦
    contDiff_torusLift_const_mul Pe (contDiff_torusLift_mul_const
      (contDiff_torusLift_mul hslice1 (contDiff_torusLift_sub (contDiff_torusLift_const 1) hρ1)) _)
  have hdiff_cd : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦
      ((1 - spaceDensity f z) • phaseGradX f (z, ξ.2) +
        f (z, ξ.2) • spatialGrad (spaceDensity f) z).ofLp i) := fun i ↦
    contDiff_torusLift_add
      (contDiff_torusLift_mul (contDiff_torusLift_sub (contDiff_torusLift_const 1) hρ1)
        (contDiff_phaseGradX_slice hf ξ.2 i))
      (contDiff_torusLift_mul hslice1 (contDiff_spatialGrad_spaceDensity_coord hf i))
  rw [phaseDiv3_apply, hflux_eq, phaseDivX_sub hadv_cd hdiff_cd]
  have hang := phaseDerivTheta_mul_neg_log hf1 hf_pos ξ
  simp only [model34Mobility_two, model4Velocity_apply, phaseVec3_two] at hang ⊢
  rw [hang]
  have hadv_pull :
      phaseDivX (fun η ↦ Pe • ((f η * (1 - spaceDensity f η.1)) • orientationVec η.2)) ξ =
        Pe * phaseDivX (fun η ↦ (f η * (1 - spaceDensity f η.1)) • orientationVec η.2) ξ := by
    rw [phaseDivX_eq_spatialDiv, spatialDiv_smul, phaseDivX_eq_spatialDiv]
  rw [hadv_pull, model4RHS_apply]; ring

/-- Lifted spatial gradient identity for the Model 4 velocity potential (corrected from `v₀` to
rescaled `Pe`): on `Fin 2 → ℝ`,
`∇_x (Pe (e₀ x₀ + e₁ x₁) - log f + log(1 - ρ)) = Pe e(θ) - ∇_x log f - ∇_x ρ / (1 - ρ)`,
matching the spatial components of `model4Velocity Pe f`. -/
theorem fderiv_model4NegVelocityPotentialLift_eq (Pe : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) (hf_pos : ∀ ξ, 0 < f ξ)
    (hρ : ∀ x, spaceDensity f x ≠ 1) (θ : AngleCircle) (y : Fin 2 → ℝ) :
    let x : SpatialTorus := fun j ↦ (y j : UnitAddCircle)
    (WithLp.toLp 2 fun i : Fin 2 ↦
        fderiv ℝ (model4NegVelocityPotentialLift Pe f θ) y (Pi.single i 1)) =
      Pe • orientationVec θ - phaseGradX (fun ζ ↦ Real.log (f ζ)) (x, θ) -
        (1 - spaceDensity f x)⁻¹ • spatialGrad (spaceDensity f) x ∧
    (WithLp.toLp 2 fun i : Fin 2 ↦
        fderiv ℝ (model4NegVelocityPotentialLift Pe f θ) y (Pi.single i 1)) =
      WithLp.toLp 2 fun i : Fin 2 ↦ model4Velocity Pe f (x, θ) i.castSucc := by
  intro x
  have hf1 : IsSmoothPhase 1 f := hf.of_le one_le_two
  have hf_diff := ((isSmoothSpatial_iff 1 _).mp (hf1.spatialSlice θ)).differentiable one_ne_zero y
  have hρ_diff :=
    ((isSmoothSpatial_iff 1 _).mp (isSmoothSpatial_spaceDensity (n := 1) hf1)).differentiable
      one_ne_zero y
  have hd_lin : HasFDerivAt (model4LinearPotential Pe θ)
      (Pe • (((orientationVec θ).ofLp 0 •
          (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ)) +
        ((orientationVec θ).ofLp 1 •
          (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ)))) y :=
    (((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt.const_mul
        ((orientationVec θ).ofLp 0)).add
      ((ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt.const_mul
        ((orientationVec θ).ofLp 1))).const_mul Pe
  have hf_ne : torusLift (fun z ↦ f (z, θ)) y ≠ 0 := by
    rw [torusLift_apply]; exact (hf_pos (x, θ)).ne'
  have h1ρ_ne : 1 - torusLift (spaceDensity f) y ≠ 0 := by
    rw [torusLift_apply]; exact sub_ne_zero.mpr (Ne.symm (hρ x))
  have hd_logf : HasFDerivAt (fun z : Fin 2 → ℝ ↦ Real.log (torusLift (fun w ↦ f (w, θ)) z))
      ((torusLift (fun w ↦ f (w, θ)) y)⁻¹ • fderiv ℝ (torusLift fun w ↦ f (w, θ)) y) y :=
    ((Real.hasDerivAt_log hf_ne).comp_hasFDerivAt y hf_diff.hasFDerivAt).congr_fderiv
      (by ext h; simp [smul_eq_mul])
  have hd_one_sub : HasFDerivAt (fun z : Fin 2 → ℝ ↦ 1 - torusLift (spaceDensity f) z)
      (-fderiv ℝ (torusLift (spaceDensity f)) y) y :=
    ((hasFDerivAt_const (1 : ℝ) y).sub hρ_diff.hasFDerivAt).congr_fderiv (by simp)
  have hd_logρ : HasFDerivAt
      (fun z : Fin 2 → ℝ ↦ Real.log (1 - torusLift (spaceDensity f) z))
      ((1 - torusLift (spaceDensity f) y)⁻¹ • (-fderiv ℝ (torusLift (spaceDensity f)) y)) y := by
    have hc := (Real.hasDerivAt_log h1ρ_ne).comp_hasFDerivAt y hd_one_sub
    exact hc.congr_fderiv (by ext h; simp [smul_eq_mul])
  have hpot_fn : model4NegVelocityPotentialLift Pe f θ =
      (model4LinearPotential Pe θ - fun z ↦ Real.log (torusLift (fun w ↦ f (w, θ)) z)) +
        fun z ↦ Real.log (1 - torusLift (spaceDensity f) z) := by rfl
  have hd_pot := (hd_lin.sub hd_logf).add hd_logρ
  have hpot_vec :
      (WithLp.toLp 2 fun i : Fin 2 ↦
          fderiv ℝ (model4NegVelocityPotentialLift Pe f θ) y (Pi.single i 1)) =
        Pe • orientationVec θ - phaseGradX (fun ζ ↦ Real.log (f ζ)) (x, θ) -
          (1 - spaceDensity f x)⁻¹ • spatialGrad (spaceDensity f) x := by
    ext i; dsimp only
    rw [hpot_fn, hd_pot.fderiv]
    simp only [add_apply, sub_apply, smul_apply, neg_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, PiLp.sub_apply, PiLp.smul_apply,
      phaseGradX_log_coord hf1 hf_pos (x, θ) i, spatialGrad_apply_coord]
    have hpf := torusPartDeriv_coe_eq_fderiv hf_diff (i := i)
    have hpρ := torusPartDeriv_coe_eq_fderiv hρ_diff (i := i)
    change _ = Pe * (orientationVec θ).ofLp i - (phaseGradX f (x, θ)).ofLp i / f (x, θ) -
      (1 - spaceDensity f x)⁻¹ * torusPartDeriv (spaceDensity f) i x
    rw [phaseGradX_apply_coord]
    have hx_eq : (fun j ↦ (y j : UnitAddCircle)) = x := by rfl
    rw [hx_eq] at hpf hpρ
    rw [hpf, hpρ, torusLift_apply, torusLift_apply]
    fin_cases i <;> simp <;> ring
  refine ⟨hpot_vec, ?_⟩
  rw [hpot_vec]; ext i; dsimp only
  rw [model4Velocity_apply, phaseVec3_castSucc]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    show Real.log (f _) - Real.log (1 - spaceDensity f _) =
      Real.log (f _) - 1 * Real.log (1 - spaceDensity f _) from by ring,
    phaseGradX_log_sub_mul_log_coord 1 hf1 hf_pos hρ (x, θ) i,
    phaseGradX_log_coord hf1 hf_pos (x, θ) i]
  ring

/-! ### Periodic 3D finite-volume upwind scheme, mass conservation, and 6-wave CFL positivity -/

/-- Periodic three-dimensional finite-volume cell index space
`ZMod Nx × ZMod Ny × ZMod Nθ` (`N_x × N_y × N_θ`). -/
abbrev PhaseGrid (Nx Ny Nθ : ℕ) : Type := ZMod Nx × ZMod Ny × ZMod Nθ

/-- Spatial x-mesh step `Δx = 1 / N_x`. -/
def fvDx (Nx : ℕ) : ℝ := 1 / (Nx : ℝ)

/-- Spatial y-mesh step `Δy = 1 / N_y`. -/
def fvDy (Ny : ℕ) : ℝ := 1 / (Ny : ℝ)

/-- Angular mesh step `Δθ = 2π / N_θ`. -/
def fvDtheta (Nθ : ℕ) : ℝ := (2 * Real.pi) / (Nθ : ℝ)

theorem fvDx_pos (Nx : ℕ) [NeZero Nx] : 0 < fvDx Nx :=
  div_pos one_pos (Nat.cast_pos.mpr (NeZero.pos Nx))

theorem fvDy_pos (Ny : ℕ) [NeZero Ny] : 0 < fvDy Ny :=
  div_pos one_pos (Nat.cast_pos.mpr (NeZero.pos Ny))

theorem fvDtheta_pos (Nθ : ℕ) [NeZero Nθ] : 0 < fvDtheta Nθ :=
  div_pos Real.two_pi_pos (Nat.cast_pos.mpr (NeZero.pos Nθ))

/-- Positive part `u⁺ = max(u, 0)` used in upwind flux splitting. -/
def posPart (u : ℝ) : ℝ := max u 0
theorem posPart_def : posPart = fun u ↦ max u 0 := by rfl
@[simp, grind =] theorem posPart_apply (u : ℝ) : posPart u = max u 0 := by rfl

/-- Negative part `u⁻ = min(u, 0)` used in upwind flux splitting. -/
def negPart (u : ℝ) : ℝ := min u 0
theorem negPart_def : negPart = fun u ↦ min u 0 := by rfl
@[simp, grind =] theorem negPart_apply (u : ℝ) : negPart u = min u 0 := by rfl

theorem posPart_nonneg (u : ℝ) : 0 ≤ posPart u := le_max_right u 0
theorem negPart_nonpos (u : ℝ) : negPart u ≤ 0 := min_le_right u 0
theorem posPart_le_abs (u : ℝ) : posPart u ≤ |u| := max_le (le_abs_self u) (abs_nonneg u)

theorem neg_negPart_le_abs (u : ℝ) : -negPart u ≤ |u| := by
  rw [negPart_apply, neg_le]; exact le_min (neg_abs_le u) (neg_nonpos.mpr (abs_nonneg u))

theorem posPart_add_negPart (u : ℝ) : posPart u + negPart u = u :=
  (max_add_min u 0).trans (add_zero u)

theorem posPart_sub_negPart (u : ℝ) : posPart u - negPart u = |u| := by
  rw [posPart_apply, negPart_apply]
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu, min_eq_left hu, abs_of_nonpos hu]; ring
  · rw [max_eq_left hu, min_eq_right hu, abs_of_nonneg hu]; ring

/-- First-order upwind numerical flux `F(u, f_L, f_R) = u⁺ f_L + u⁻ f_R`. -/
def upwindFlux (u fL fR : ℝ) : ℝ := posPart u * fL + negPart u * fR
theorem upwindFlux_def : upwindFlux = fun u fL fR ↦ posPart u * fL + negPart u * fR := by rfl
@[simp, grind =]
theorem upwindFlux_apply (u fL fR : ℝ) :
    upwindFlux u fL fR = posPart u * fL + negPart u * fR := by rfl

/-- Clipped interface mobility `\tilde M = max(M, 0)` used for Model 3 when `ρ > 1`. -/
def clippedMobility (m : ℝ) : ℝ := max m 0
theorem clippedMobility_def : clippedMobility = fun m ↦ max m 0 := by rfl
@[simp, grind =] theorem clippedMobility_apply (m : ℝ) : clippedMobility m = max m 0 := by rfl
theorem clippedMobility_nonneg (m : ℝ) : 0 ≤ clippedMobility m := le_max_right m 0

/-- Even when `f * (1 - ρ) < 0` at `ρ > 1`, `clippedMobility (f * (1 - ρ))` remains nonnegative. -/
theorem clippedMobility_neg_of_one_lt_density {f ρ : ℝ} (hf : 0 < f) (hρ : 1 < ρ) :
    f * (1 - ρ) < 0 ∧ 0 ≤ clippedMobility (f * (1 - ρ)) :=
  ⟨mul_neg_of_pos_of_neg hf (sub_neg.mpr hρ), clippedMobility_nonneg _⟩

/-- Whenever `0 ≤ ρ`, the clipped crowding mobility factor `max(1 - ρ, 0)` lies in `[0, 1]`. -/
theorem clippedMobility_one_sub_mem_Icc {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ clippedMobility (1 - ρ) ∧ clippedMobility (1 - ρ) ≤ 1 :=
  ⟨clippedMobility_nonneg _, max_le (by linarith) zero_le_one⟩

/-- Discrete spatial density `ρ_{i,j} = Δθ ∑_{k=0}^{N_θ - 1} f_{i,j,k}`. -/
def fvSpaceDensity {Nx Ny Nθ : ℕ} [NeZero Nθ] (Δθ : ℝ) (f : PhaseGrid Nx Ny Nθ → ℝ)
    (i : ZMod Nx) (j : ZMod Ny) : ℝ :=
  Δθ * ∑ k : ZMod Nθ, f (i, j, k)

@[simp, grind =]
theorem fvSpaceDensity_apply {Nx Ny Nθ : ℕ} [NeZero Nθ] (Δθ : ℝ) (f : PhaseGrid Nx Ny Nθ → ℝ)
    (i : ZMod Nx) (j : ZMod Ny) :
    fvSpaceDensity Δθ f i j = Δθ * ∑ k : ZMod Nθ, f (i, j, k) := by rfl

/-- Centered angular velocity `U^θ_{i,j,k+1/2} = -(log f_{i,j,k+1} - log f_{i,j,k}) / Δθ`. -/
def fvAngularVel {Nx Ny Nθ : ℕ} (Δθ : ℝ) (f : PhaseGrid Nx Ny Nθ → ℝ)
    (c : PhaseGrid Nx Ny Nθ) : ℝ :=
  -(Real.log (f (c.1, c.2.1, c.2.2 + 1)) - Real.log (f c)) / Δθ

@[simp, grind =]
theorem fvAngularVel_apply {Nx Ny Nθ : ℕ} (Δθ : ℝ) (f : PhaseGrid Nx Ny Nθ → ℝ)
    (c : PhaseGrid Nx Ny Nθ) :
    fvAngularVel Δθ f c = -(Real.log (f (c.1, c.2.1, c.2.2 + 1)) - Real.log (f c)) / Δθ := by rfl

/-- Interpolated spatial x-velocity for Model 2:
`U^x_{i+1/2,j,k} = Pe cos(k Δθ)(1 - (ρ_{i,j}+ρ_{i+1,j})/2) - De (log f_{i+1,j,k}-log f_{i,j,k})/Δx`.

Note on source typography (`p1_arxivF.tex:764`): the source prints scalar `e(k Δθ)` in this 1D
`x`-velocity formula where the first component `cos(k Δθ) = (e(k Δθ))₀` of the orientation vector
`e(k Δθ) = (cos(k Δθ), sin(k Δθ))` is meant (matching `fvModel2SpatialVelY` having `sin(k Δθ)`).
-/
def fvModel2SpatialVel {Nx Ny Nθ : ℕ} [NeZero Nθ] (Pe De Δx Δθ : ℝ)
    (f : PhaseGrid Nx Ny Nθ → ℝ) (c : PhaseGrid Nx Ny Nθ) : ℝ :=
  Pe * Real.cos ((c.2.2.val : ℝ) * Δθ) *
      (1 - (fvSpaceDensity Δθ f c.1 c.2.1 + fvSpaceDensity Δθ f (c.1 + 1) c.2.1) / 2) -
    De * (Real.log (f (c.1 + 1, c.2.1, c.2.2)) - Real.log (f c)) / Δx

@[simp, grind =]
theorem fvModel2SpatialVel_apply {Nx Ny Nθ : ℕ} [NeZero Nθ] (Pe De Δx Δθ : ℝ)
    (f : PhaseGrid Nx Ny Nθ → ℝ) (c : PhaseGrid Nx Ny Nθ) :
    fvModel2SpatialVel Pe De Δx Δθ f c = Pe * Real.cos ((c.2.2.val : ℝ) * Δθ) *
        (1 - (fvSpaceDensity Δθ f c.1 c.2.1 + fvSpaceDensity Δθ f (c.1 + 1) c.2.1) / 2) -
      De * (Real.log (f (c.1 + 1, c.2.1, c.2.2)) - Real.log (f c)) / Δx := by rfl

/-- Interpolated spatial y-velocity for Model 2:
`U^y_{i,j+1/2,k} = Pe sin(k Δθ)(1 - (ρ_{i,j}+ρ_{i,j+1})/2) - De (log f_{i,j+1,k}-log f_{i,j,k})/Δy`.
-/
def fvModel2SpatialVelY {Nx Ny Nθ : ℕ} [NeZero Nθ] (Pe De Δy Δθ : ℝ)
    (f : PhaseGrid Nx Ny Nθ → ℝ) (c : PhaseGrid Nx Ny Nθ) : ℝ :=
  Pe * Real.sin ((c.2.2.val : ℝ) * Δθ) *
      (1 - (fvSpaceDensity Δθ f c.1 c.2.1 + fvSpaceDensity Δθ f c.1 (c.2.1 + 1)) / 2) -
    De * (Real.log (f (c.1, c.2.1 + 1, c.2.2)) - Real.log (f c)) / Δy

@[simp, grind =]
theorem fvModel2SpatialVelY_apply {Nx Ny Nθ : ℕ} [NeZero Nθ] (Pe De Δy Δθ : ℝ)
    (f : PhaseGrid Nx Ny Nθ → ℝ) (c : PhaseGrid Nx Ny Nθ) :
    fvModel2SpatialVelY Pe De Δy Δθ f c = Pe * Real.sin ((c.2.2.val : ℝ) * Δθ) *
        (1 - (fvSpaceDensity Δθ f c.1 c.2.1 + fvSpaceDensity Δθ f c.1 (c.2.1 + 1)) / 2) -
      De * (Real.log (f (c.1, c.2.1 + 1, c.2.2)) - Real.log (f c)) / Δy := by rfl

/-- Semi-discrete 3D periodic upwind finite-volume operator with nonnegative
interface mobility factors `mx, my, mθ` and interface velocities `Ux, Uy, Uθ`. -/
def fvSemiDiscreteRHS {Nx Ny Nθ : ℕ} (Δx Δy Δθ : ℝ)
    (mx my mθ Ux Uy Uθ f : PhaseGrid Nx Ny Nθ → ℝ) (c : PhaseGrid Nx Ny Nθ) : ℝ :=
  -(mx c * upwindFlux (Ux c) (f c) (f (c.1 + 1, c.2.1, c.2.2)) -
      mx (c.1 - 1, c.2.1, c.2.2) *
        upwindFlux (Ux (c.1 - 1, c.2.1, c.2.2)) (f (c.1 - 1, c.2.1, c.2.2)) (f c)) / Δx -
    (my c * upwindFlux (Uy c) (f c) (f (c.1, c.2.1 + 1, c.2.2)) -
      my (c.1, c.2.1 - 1, c.2.2) *
        upwindFlux (Uy (c.1, c.2.1 - 1, c.2.2)) (f (c.1, c.2.1 - 1, c.2.2)) (f c)) / Δy -
    (mθ c * upwindFlux (Uθ c) (f c) (f (c.1, c.2.1, c.2.2 + 1)) -
      mθ (c.1, c.2.1, c.2.2 - 1) *
        upwindFlux (Uθ (c.1, c.2.1, c.2.2 - 1)) (f (c.1, c.2.1, c.2.2 - 1)) (f c)) / Δθ

@[simp, grind =]
theorem fvSemiDiscreteRHS_apply {Nx Ny Nθ : ℕ} (Δx Δy Δθ : ℝ)
    (mx my mθ Ux Uy Uθ f : PhaseGrid Nx Ny Nθ → ℝ) (c : PhaseGrid Nx Ny Nθ) :
    fvSemiDiscreteRHS Δx Δy Δθ mx my mθ Ux Uy Uθ f c =
      -(mx c * upwindFlux (Ux c) (f c) (f (c.1 + 1, c.2.1, c.2.2)) -
          mx (c.1 - 1, c.2.1, c.2.2) *
            upwindFlux (Ux (c.1 - 1, c.2.1, c.2.2)) (f (c.1 - 1, c.2.1, c.2.2)) (f c)) / Δx -
        (my c * upwindFlux (Uy c) (f c) (f (c.1, c.2.1 + 1, c.2.2)) -
          my (c.1, c.2.1 - 1, c.2.2) *
            upwindFlux (Uy (c.1, c.2.1 - 1, c.2.2)) (f (c.1, c.2.1 - 1, c.2.2)) (f c)) / Δy -
        (mθ c * upwindFlux (Uθ c) (f c) (f (c.1, c.2.1, c.2.2 + 1)) -
          mθ (c.1, c.2.1, c.2.2 - 1) *
            upwindFlux (Uθ (c.1, c.2.1, c.2.2 - 1)) (f (c.1, c.2.1, c.2.2 - 1)) (f c)) / Δθ :=
  by rfl

/-- Discrete total mass `Δx Δy Δθ ∑_{i,j,k} f_{i,j,k}` on `PhaseGrid`. -/
def fvDiscreteMass {Nx Ny Nθ : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nθ]
    (Δx Δy Δθ : ℝ) (f : PhaseGrid Nx Ny Nθ → ℝ) : ℝ :=
  Δx * Δy * Δθ * ∑ c : PhaseGrid Nx Ny Nθ, f c

@[simp, grind =]
theorem fvDiscreteMass_apply {Nx Ny Nθ : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nθ]
    (Δx Δy Δθ : ℝ) (f : PhaseGrid Nx Ny Nθ → ℝ) :
    fvDiscreteMass Δx Δy Δθ f = Δx * Δy * Δθ * ∑ c : PhaseGrid Nx Ny Nθ, f c := by rfl

/-- Explicit forward Euler update `f^{n+1} = f^n + Δt · fvSemiDiscreteRHS(...)`. -/
def fvEulerStep {Nx Ny Nθ : ℕ} (Δt Δx Δy Δθ : ℝ)
    (mx my mθ Ux Uy Uθ f : PhaseGrid Nx Ny Nθ → ℝ) (c : PhaseGrid Nx Ny Nθ) : ℝ :=
  f c + Δt * fvSemiDiscreteRHS Δx Δy Δθ mx my mθ Ux Uy Uθ f c

@[simp, grind =]
theorem fvEulerStep_apply {Nx Ny Nθ : ℕ} (Δt Δx Δy Δθ : ℝ)
    (mx my mθ Ux Uy Uθ f : PhaseGrid Nx Ny Nθ → ℝ) (c : PhaseGrid Nx Ny Nθ) :
    fvEulerStep Δt Δx Δy Δθ mx my mθ Ux Uy Uθ f c =
      f c + Δt * fvSemiDiscreteRHS Δx Δy Δθ mx my mθ Ux Uy Uθ f c := by rfl

/-- Exact discrete periodic telescoping: the sum of `fvSemiDiscreteRHS` over all grid cells
vanishes identically. -/
theorem sum_fvSemiDiscreteRHS_eq_zero {Nx Ny Nθ : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nθ]
    (Δx Δy Δθ : ℝ) (mx my mθ Ux Uy Uθ f : PhaseGrid Nx Ny Nθ → ℝ) :
    ∑ c : PhaseGrid Nx Ny Nθ, fvSemiDiscreteRHS Δx Δy Δθ mx my mθ Ux Uy Uθ f c = 0 := by
  let Fx : PhaseGrid Nx Ny Nθ → ℝ :=
    fun c ↦ mx c * upwindFlux (Ux c) (f c) (f (c.1 + 1, c.2.1, c.2.2))
  let Fy : PhaseGrid Nx Ny Nθ → ℝ :=
    fun c ↦ my c * upwindFlux (Uy c) (f c) (f (c.1, c.2.1 + 1, c.2.2))
  let Fθ : PhaseGrid Nx Ny Nθ → ℝ :=
    fun c ↦ mθ c * upwindFlux (Uθ c) (f c) (f (c.1, c.2.1, c.2.2 + 1))
  let sX : PhaseGrid Nx Ny Nθ ≃ PhaseGrid Nx Ny Nθ :=
    ⟨fun c ↦ (c.1 - 1, c.2.1, c.2.2), fun c ↦ (c.1 + 1, c.2.1, c.2.2),
      fun _ ↦ by simp, fun _ ↦ by simp⟩
  let sY : PhaseGrid Nx Ny Nθ ≃ PhaseGrid Nx Ny Nθ :=
    ⟨fun c ↦ (c.1, c.2.1 - 1, c.2.2), fun c ↦ (c.1, c.2.1 + 1, c.2.2),
      fun _ ↦ by simp, fun _ ↦ by simp⟩
  let sθ : PhaseGrid Nx Ny Nθ ≃ PhaseGrid Nx Ny Nθ :=
    ⟨fun c ↦ (c.1, c.2.1, c.2.2 - 1), fun c ↦ (c.1, c.2.1, c.2.2 + 1),
      fun _ ↦ by simp, fun _ ↦ by simp⟩
  have hFx := Fintype.sum_equiv sX (fun c ↦ Fx (c.1 - 1, c.2.1, c.2.2)) Fx fun _ ↦ rfl
  have hFy := Fintype.sum_equiv sY (fun c ↦ Fy (c.1, c.2.1 - 1, c.2.2)) Fy fun _ ↦ rfl
  have hFθ := Fintype.sum_equiv sθ (fun c ↦ Fθ (c.1, c.2.1, c.2.2 - 1)) Fθ fun _ ↦ rfl
  have hterm : ∀ c : PhaseGrid Nx Ny Nθ,
      fvSemiDiscreteRHS Δx Δy Δθ mx my mθ Ux Uy Uθ f c =
        -(Fx c - Fx (c.1 - 1, c.2.1, c.2.2)) / Δx -
          (Fy c - Fy (c.1, c.2.1 - 1, c.2.2)) / Δy -
          (Fθ c - Fθ (c.1, c.2.1, c.2.2 - 1)) / Δθ := fun c ↦ by
    simp only [fvSemiDiscreteRHS_apply, Fx, Fy, Fθ, sub_add_cancel]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
    ← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, hFx, hFy, hFθ]
  ring

/-- Exact discrete mass conservation under one forward Euler step. -/
theorem fvDiscreteMass_fvEulerStep {Nx Ny Nθ : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nθ]
    (Δt Δx Δy Δθ : ℝ) (mx my mθ Ux Uy Uθ f : PhaseGrid Nx Ny Nθ → ℝ) :
    fvDiscreteMass Δx Δy Δθ (fvEulerStep Δt Δx Δy Δθ mx my mθ Ux Uy Uθ f) =
      fvDiscreteMass Δx Δy Δθ f := by
  simp only [fvDiscreteMass_apply, fvEulerStep_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_fvSemiDiscreteRHS_eq_zero, mul_zero, add_zero]

private lemma cfl_dir_le_third {Δt Δs bd mR mL uR uL : ℝ}
    (hΔt : 0 ≤ Δt) (hΔs : 0 < Δs) (hbd : bd * Δt ≤ Δs / 6)
    (hmR1 : mR ≤ 1) (hmL1 : mL ≤ 1) (huR : |uR| ≤ bd) (huL : |uL| ≤ bd) :
    (Δt / Δs) * (mR * posPart uR - mL * negPart uL) ≤ 1 / 3 := by
  have h1 : mR * posPart uR ≤ bd :=
    le_trans (mul_le_mul_of_nonneg_right hmR1 (posPart_nonneg uR))
      (by simpa using (posPart_le_abs uR).trans huR)
  have h2 : mL * (-negPart uL) ≤ bd :=
    le_trans (mul_le_mul_of_nonneg_right hmL1 (neg_nonneg.mpr (negPart_nonpos uL)))
      (by simpa using (neg_negPart_le_abs uL).trans huL)
  have hsum : mR * posPart uR - mL * negPart uL ≤ 2 * bd := by linarith
  calc (Δt / Δs) * (mR * posPart uR - mL * negPart uL)
      ≤ (Δt / Δs) * (2 * bd) := mul_le_mul_of_nonneg_left hsum (div_nonneg hΔt hΔs.le)
    _ = 2 * (bd * Δt) / Δs := by ring
    _ ≤ 2 * (Δs / 6) / Δs := div_le_div_of_nonneg_right (by linarith) hΔs.le
    _ = 1 / 3 := by field_simp [hΔs.ne']; ring

/-- Unified 6-wave CFL positivity preservation theorem: for arbitrary nonnegative interface
mobilities `0 ≤ mx, my, mθ ≤ 1` (covering Models 2 and 4 as well as clipped mobility in Model 3)
and velocity bounds `|Ux| ≤ a`, `|Uy| ≤ b`, `|Uθ| ≤ c_bd`, the forward Euler step preserves
pointwise nonnegativity `0 ≤ f` under `a * Δt ≤ Δx / 6`, `b * Δt ≤ Δy / 6`, `c_bd * Δt ≤ Δθ / 6`.
-/
theorem fvEulerStep_nonneg_of_cfl {Nx Ny Nθ : ℕ}
    {Δt Δx Δy Δθ a b c_bd : ℝ} {mx my mθ Ux Uy Uθ f : PhaseGrid Nx Ny Nθ → ℝ}
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hΔθ : 0 < Δθ)
    (hmx : ∀ d, 0 ≤ mx d ∧ mx d ≤ 1) (hmy : ∀ d, 0 ≤ my d ∧ my d ≤ 1)
    (hmθ : ∀ d, 0 ≤ mθ d ∧ mθ d ≤ 1)
    (hUx : ∀ d, |Ux d| ≤ a) (hUy : ∀ d, |Uy d| ≤ b) (hUθ : ∀ d, |Uθ d| ≤ c_bd)
    (hcfl_x : a * Δt ≤ Δx / 6) (hcfl_y : b * Δt ≤ Δy / 6) (hcfl_θ : c_bd * Δt ≤ Δθ / 6)
    (hf : ∀ d, 0 ≤ f d) (c : PhaseGrid Nx Ny Nθ) :
    0 ≤ fvEulerStep Δt Δx Δy Δθ mx my mθ Ux Uy Uθ f c := by
  let cLx : PhaseGrid Nx Ny Nθ := (c.1 - 1, c.2.1, c.2.2)
  let cRx : PhaseGrid Nx Ny Nθ := (c.1 + 1, c.2.1, c.2.2)
  let cLy : PhaseGrid Nx Ny Nθ := (c.1, c.2.1 - 1, c.2.2)
  let cRy : PhaseGrid Nx Ny Nθ := (c.1, c.2.1 + 1, c.2.2)
  let cLθ : PhaseGrid Nx Ny Nθ := (c.1, c.2.1, c.2.2 - 1)
  let cRθ : PhaseGrid Nx Ny Nθ := (c.1, c.2.1, c.2.2 + 1)
  have hdecomp :
      fvEulerStep Δt Δx Δy Δθ mx my mθ Ux Uy Uθ f c =
        (1 - (Δt / Δx) * (mx c * posPart (Ux c) - mx cLx * negPart (Ux cLx)) -
            (Δt / Δy) * (my c * posPart (Uy c) - my cLy * negPart (Uy cLy)) -
            (Δt / Δθ) * (mθ c * posPart (Uθ c) - mθ cLθ * negPart (Uθ cLθ))) * f c +
          ((Δt / Δx) * mx cLx * posPart (Ux cLx) * f cLx +
            (Δt / Δx) * mx c * (-negPart (Ux c)) * f cRx +
            (Δt / Δy) * my cLy * posPart (Uy cLy) * f cLy +
            (Δt / Δy) * my c * (-negPart (Uy c)) * f cRy +
            (Δt / Δθ) * mθ cLθ * posPart (Uθ cLθ) * f cLθ +
            (Δt / Δθ) * mθ c * (-negPart (Uθ c)) * f cRθ) := by
    simp only [fvEulerStep_apply, fvSemiDiscreteRHS_apply, upwindFlux_apply,
      cLx, cRx, cLy, cRy, cLθ, cRθ]
    ring
  have hdx := cfl_dir_le_third hΔt hΔx hcfl_x (hmx c).2 (hmx cLx).2 (hUx c) (hUx cLx)
  have hdy := cfl_dir_le_third hΔt hΔy hcfl_y (hmy c).2 (hmy cLy).2 (hUy c) (hUy cLy)
  have hdθ := cfl_dir_le_third hΔt hΔθ hcfl_θ (hmθ c).2 (hmθ cLθ).2 (hUθ c) (hUθ cLθ)
  have hdiag : 0 ≤ 1 - (Δt / Δx) * (mx c * posPart (Ux c) - mx cLx * negPart (Ux cLx)) -
      (Δt / Δy) * (my c * posPart (Uy c) - my cLy * negPart (Uy cLy)) -
      (Δt / Δθ) * (mθ c * posPart (Uθ c) - mθ cLθ * negPart (Uθ cLθ)) := by linarith
  have hneg : ∀ u, 0 ≤ -negPart u := fun u ↦ neg_nonneg.mpr (negPart_nonpos u)
  have hpos := posPart_nonneg
  rw [hdecomp]
  refine add_nonneg (mul_nonneg hdiag (hf c))
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_)
  · exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hΔt hΔx.le) (hmx cLx).1) (hpos _))
      (hf cLx)
  · exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hΔt hΔx.le) (hmx c).1) (hneg _))
      (hf cRx)
  · exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hΔt hΔy.le) (hmy cLy).1) (hpos _))
      (hf cLy)
  · exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hΔt hΔy.le) (hmy c).1) (hneg _))
      (hf cRy)
  · exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hΔt hΔθ.le) (hmθ cLθ).1) (hpos _))
      (hf cLθ)
  · exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hΔt hΔθ.le) (hmθ c).1) (hneg _))
      (hf cRθ)

/-- CFL positivity corollary in the explicit `min` form:
`Δt ≤ min (Δx / (6 a)) (min (Δy / (6 b)) (Δθ / (6 c_bd)))` when `0 < a, b, c_bd`. -/
theorem fvEulerStep_nonneg_of_cfl_min {Nx Ny Nθ : ℕ}
    {Δt Δx Δy Δθ a b c_bd : ℝ} {mx my mθ Ux Uy Uθ f : PhaseGrid Nx Ny Nθ → ℝ}
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hΔθ : 0 < Δθ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c_bd)
    (hmx : ∀ d, 0 ≤ mx d ∧ mx d ≤ 1) (hmy : ∀ d, 0 ≤ my d ∧ my d ≤ 1)
    (hmθ : ∀ d, 0 ≤ mθ d ∧ mθ d ≤ 1)
    (hUx : ∀ d, |Ux d| ≤ a) (hUy : ∀ d, |Uy d| ≤ b) (hUθ : ∀ d, |Uθ d| ≤ c_bd)
    (hcfl : Δt ≤ min (Δx / (6 * a)) (min (Δy / (6 * b)) (Δθ / (6 * c_bd))))
    (hf : ∀ d, 0 ≤ f d) (c : PhaseGrid Nx Ny Nθ) :
    0 ≤ fvEulerStep Δt Δx Δy Δθ mx my mθ Ux Uy Uθ f c := by
  have hcfl_x : a * Δt ≤ Δx / 6 := by
    have := (le_div_iff₀ (mul_pos (by norm_num) ha)).mp (le_trans hcfl (min_le_left _ _)); linarith
  have h23 := le_trans hcfl (min_le_right _ _)
  have hcfl_y : b * Δt ≤ Δy / 6 := by
    have := (le_div_iff₀ (mul_pos (by norm_num) hb)).mp (le_trans h23 (min_le_left _ _)); linarith
  have hcfl_θ : c_bd * Δt ≤ Δθ / 6 := by
    have := (le_div_iff₀ (mul_pos (by norm_num) hc)).mp (le_trans h23 (min_le_right _ _)); linarith
  exact fvEulerStep_nonneg_of_cfl hΔt hΔx hΔy hΔθ hmx hmy hmθ hUx hUy hUθ
    hcfl_x hcfl_y hcfl_θ hf c

/-- CFL positivity corollary specialized to Model 3 with `clippedMobility (1 - ρ)` on spatial
interfaces (preserving positivity even when `ρ > 1` on some cells/interfaces). -/
theorem fvEulerStep_nonneg_of_clippedMobility_cfl {Nx Ny Nθ : ℕ}
    {Δt Δx Δy Δθ a b c_bd : ℝ} {ρx ρy Ux Uy Uθ f : PhaseGrid Nx Ny Nθ → ℝ}
    (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hΔθ : 0 < Δθ)
    (hρx : ∀ d, 0 ≤ ρx d) (hρy : ∀ d, 0 ≤ ρy d)
    (hUx : ∀ d, |Ux d| ≤ a) (hUy : ∀ d, |Uy d| ≤ b) (hUθ : ∀ d, |Uθ d| ≤ c_bd)
    (hcfl_x : a * Δt ≤ Δx / 6) (hcfl_y : b * Δt ≤ Δy / 6) (hcfl_θ : c_bd * Δt ≤ Δθ / 6)
    (hf : ∀ d, 0 ≤ f d) (c : PhaseGrid Nx Ny Nθ) :
    0 ≤ fvEulerStep Δt Δx Δy Δθ
      (fun d ↦ clippedMobility (1 - ρx d)) (fun d ↦ clippedMobility (1 - ρy d))
      (fun _ ↦ 1) Ux Uy Uθ f c :=
  fvEulerStep_nonneg_of_cfl hΔt hΔx hΔy hΔθ
    (fun d ↦ clippedMobility_one_sub_mem_Icc (hρx d))
    (fun d ↦ clippedMobility_one_sub_mem_Icc (hρy d))
    (fun _ ↦ ⟨zero_le_one, le_rfl⟩) hUx hUy hUθ hcfl_x hcfl_y hcfl_θ hf c

/-- Discrete `L²` perturbation norm `e(f, f_*) = Δx Δy Δθ (∑_{i,j,k} |f_{i,j,k} - f_*|²)^{1/2}`. -/
def fvPerturbationNorm {Nx Ny Nθ : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nθ]
    (Δx Δy Δθ : ℝ) (f fStar : PhaseGrid Nx Ny Nθ → ℝ) : ℝ :=
  Δx * Δy * Δθ * Real.sqrt (∑ c : PhaseGrid Nx Ny Nθ, (f c - fStar c) ^ 2)

@[simp, grind =]
theorem fvPerturbationNorm_apply {Nx Ny Nθ : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nθ]
    (Δx Δy Δθ : ℝ) (f fStar : PhaseGrid Nx Ny Nθ → ℝ) :
    fvPerturbationNorm Δx Δy Δθ f fStar =
      Δx * Δy * Δθ * Real.sqrt (∑ c : PhaseGrid Nx Ny Nθ, (f c - fStar c) ^ 2) := by rfl

theorem fvPerturbationNorm_nonneg {Nx Ny Nθ : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nθ]
    {Δx Δy Δθ : ℝ} (hΔx : 0 ≤ Δx) (hΔy : 0 ≤ Δy) (hΔθ : 0 ≤ Δθ)
    (f fStar : PhaseGrid Nx Ny Nθ → ℝ) : 0 ≤ fvPerturbationNorm Δx Δy Δθ f fStar := by
  rw [fvPerturbationNorm_apply]; positivity

theorem fvPerturbationNorm_self {Nx Ny Nθ : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nθ]
    (Δx Δy Δθ : ℝ) (f : PhaseGrid Nx Ny Nθ → ℝ) : fvPerturbationNorm Δx Δy Δθ f f = 0 := by
  simp [fvPerturbationNorm_apply]

theorem fvPerturbationNorm_symm {Nx Ny Nθ : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nθ]
    (Δx Δy Δθ : ℝ) (f g : PhaseGrid Nx Ny Nθ → ℝ) :
    fvPerturbationNorm Δx Δy Δθ f g = fvPerturbationNorm Δx Δy Δθ g f := by
  simp only [fvPerturbationNorm_apply]; congr 2
  exact Finset.sum_congr rfl fun c _ ↦ by ring

theorem fvPerturbationNorm_eq_zero_iff {Nx Ny Nθ : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nθ]
    {Δx Δy Δθ : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hΔθ : 0 < Δθ)
    (f fStar : PhaseGrid Nx Ny Nθ → ℝ) :
    fvPerturbationNorm Δx Δy Δθ f fStar = 0 ↔ f = fStar := by
  rw [fvPerturbationNorm_apply]
  have hvol : Δx * Δy * Δθ ≠ 0 := (mul_pos (mul_pos hΔx hΔy) hΔθ).ne'
  rw [mul_eq_zero, or_iff_right hvol,
    Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h ↦ funext fun c ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h c (Finset.mem_univ c))),
    fun h ↦ by subst h; intro c _; simp⟩

/-- Empirical linear stability criterion from Section 3.2.2: `e(Δt) - e(0) < 0`. -/
def IsFVLinearlyStable {Nx Ny Nθ : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nθ]
    (Δx Δy Δθ Δt : ℝ) (f : ℝ → PhaseGrid Nx Ny Nθ → ℝ) (fStar : PhaseGrid Nx Ny Nθ → ℝ) : Prop :=
  fvPerturbationNorm Δx Δy Δθ (f Δt) fStar - fvPerturbationNorm Δx Δy Δθ (f 0) fStar < 0

@[simp, grind =]
theorem isFVLinearlyStable_iff {Nx Ny Nθ : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nθ]
    (Δx Δy Δθ Δt : ℝ) (f : ℝ → PhaseGrid Nx Ny Nθ → ℝ) (fStar : PhaseGrid Nx Ny Nθ → ℝ) :
    IsFVLinearlyStable Δx Δy Δθ Δt f fStar ↔
      fvPerturbationNorm Δx Δy Δθ (f Δt) fStar - fvPerturbationNorm Δx Δy Δθ (f 0) fStar < 0 :=
  by rfl

/-- Empirical Lyapunov stability criterion from Section 3.2.2:
initial growth `e(Δt) - e(0) > 0` followed by decay below initial amplitude `e(T) - e(0) < 0`. -/
def IsFVLyapunovStable {Nx Ny Nθ : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nθ]
    (Δx Δy Δθ Δt T : ℝ) (f : ℝ → PhaseGrid Nx Ny Nθ → ℝ)
    (fStar : PhaseGrid Nx Ny Nθ → ℝ) : Prop :=
  0 < fvPerturbationNorm Δx Δy Δθ (f Δt) fStar - fvPerturbationNorm Δx Δy Δθ (f 0) fStar ∧
    fvPerturbationNorm Δx Δy Δθ (f T) fStar - fvPerturbationNorm Δx Δy Δθ (f 0) fStar < 0

@[simp, grind =]
theorem isFVLyapunovStable_iff {Nx Ny Nθ : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nθ]
    (Δx Δy Δθ Δt T : ℝ) (f : ℝ → PhaseGrid Nx Ny Nθ → ℝ) (fStar : PhaseGrid Nx Ny Nθ → ℝ) :
    IsFVLyapunovStable Δx Δy Δθ Δt T f fStar ↔
      0 < fvPerturbationNorm Δx Δy Δθ (f Δt) fStar - fvPerturbationNorm Δx Δy Δθ (f 0) fStar ∧
        fvPerturbationNorm Δx Δy Δθ (f T) fStar - fvPerturbationNorm Δx Δy Δθ (f 0) fStar < 0 :=
  by rfl

/-- Empirical instability criterion from Section 3.2.2: `e(T) - e(0) > 0`. -/
def IsFVUnstable {Nx Ny Nθ : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nθ]
    (Δx Δy Δθ T : ℝ) (f : ℝ → PhaseGrid Nx Ny Nθ → ℝ) (fStar : PhaseGrid Nx Ny Nθ → ℝ) : Prop :=
  0 < fvPerturbationNorm Δx Δy Δθ (f T) fStar - fvPerturbationNorm Δx Δy Δθ (f 0) fStar

@[simp, grind =]
theorem isFVUnstable_iff {Nx Ny Nθ : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nθ]
    (Δx Δy Δθ T : ℝ) (f : ℝ → PhaseGrid Nx Ny Nθ → ℝ) (fStar : PhaseGrid Nx Ny Nθ → ℝ) :
    IsFVUnstable Δx Δy Δθ T f fStar ↔
      0 < fvPerturbationNorm Δx Δy Δθ (f T) fStar - fvPerturbationNorm Δx Δy Δθ (f 0) fStar :=
  by rfl

theorem not_isFVLinearlyStable_and_lyapunov {Nx Ny Nθ : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nθ]
    (Δx Δy Δθ Δt T : ℝ) (f : ℝ → PhaseGrid Nx Ny Nθ → ℝ) (fStar : PhaseGrid Nx Ny Nθ → ℝ) :
    ¬ (IsFVLinearlyStable Δx Δy Δθ Δt f fStar ∧ IsFVLyapunovStable Δx Δy Δθ Δt T f fStar) := by
  rintro ⟨h1, h2⟩; rw [isFVLinearlyStable_iff] at h1; rw [isFVLyapunovStable_iff] at h2; linarith

theorem not_isFVLyapunovStable_and_unstable {Nx Ny Nθ : ℕ} [NeZero Nx] [NeZero Ny] [NeZero Nθ]
    (Δx Δy Δθ Δt T : ℝ) (f : ℝ → PhaseGrid Nx Ny Nθ → ℝ) (fStar : PhaseGrid Nx Ny Nθ → ℝ) :
    ¬ (IsFVLyapunovStable Δx Δy Δθ Δt T f fStar ∧ IsFVUnstable Δx Δy Δθ T f fStar) := by
  rintro ⟨h1, h2⟩; rw [isFVLyapunovStable_iff] at h1; rw [isFVUnstable_iff] at h2; linarith

/-! ### Uniform lattice Moore-neighborhood cluster probability `p_9(N, M)` -/

/-- Exact probability `p_9(N, M)` that a tagged particle among `N` uniformly distributed particles
on an `M`-site lattice has all 8 of its Moore neighboring sites occupied, defined via the
hypergeometric law of sampling `8` neighbors without replacement from `M - 1` remaining sites of
which `N - 1` are occupied. -/
def mooreFullClusterProb (N M : ℕ) : ℝ :=
  (TauCeti.Probability.hypergeometricMeasure (M - 1) (N - 1) 8).real {8}

theorem mooreFullClusterProb_def :
    mooreFullClusterProb =
      fun N M ↦ (TauCeti.Probability.hypergeometricMeasure (M - 1) (N - 1) 8).real {8} := by rfl

@[simp, grind =]
theorem mooreFullClusterProb_apply (N M : ℕ) :
    mooreFullClusterProb N M =
      (TauCeti.Probability.hypergeometricMeasure (M - 1) (N - 1) 8).real {8} := by rfl

private lemma prod_ico_one_nine_nat_eq_descFactorial (n : ℕ) (hn : 9 ≤ n) :
    ∏ k ∈ Finset.Ico (1 : ℕ) 9, (n - k) = (n - 1).descFactorial 8 := by
  rw [Nat.descFactorial_eq_prod_range]
  refine Finset.prod_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
  · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk; rw [Finset.mem_Ico] at hk; omega

private lemma prod_ico_one_nine_real_eq_nat (n : ℕ) (hn : 9 ≤ n) :
    ∏ k ∈ Finset.Ico (1 : ℕ) 9, ((n : ℝ) - (k : ℝ)) = (((n - 1).descFactorial 8 : ℕ) : ℝ) := by
  rw [← prod_ico_one_nine_nat_eq_descFactorial n hn, Nat.cast_prod]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk; rw [Nat.cast_sub (by omega)]

private lemma prod_ico_one_nine_pos {x : ℝ} (hx : 8 < x) :
    0 < ∏ k ∈ Finset.Ico (1 : ℕ) 9, (x - (k : ℝ)) := by
  refine Finset.prod_pos fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hk8 : (k : ℝ) ≤ 8 := by exact_mod_cast (by omega : k ≤ 8)
  linarith

private lemma prod_ico_one_nine_lt {x y : ℝ} (hx : 8 < x) (hxy : x < y) :
    ∏ k ∈ Finset.Ico (1 : ℕ) 9, (x - (k : ℝ)) < ∏ k ∈ Finset.Ico (1 : ℕ) 9, (y - (k : ℝ)) := by
  refine Finset.prod_lt_prod_of_nonempty₀ (fun k hk ↦ ?_) (fun k _ ↦ by linarith)
    ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by norm_num⟩⟩
  rw [Finset.mem_Ico] at hk
  have hk8 : (k : ℝ) ≤ 8 := by exact_mod_cast (by omega : k ≤ 8)
  linarith

/-- Exact product formula:
`p_9(N, M) = ((N-1)(N-2)...(N-8)) / ((M-1)(M-2)...(M-8))` for `9 ≤ N ≤ M`. -/
theorem mooreFullClusterProb_eq_prod_of_le {N M : ℕ} (hN : 9 ≤ N) (hNM : N ≤ M) :
    mooreFullClusterProb N M =
      (∏ k ∈ Finset.Ico (1 : ℕ) 9, ((N : ℝ) - (k : ℝ))) /
        (∏ k ∈ Finset.Ico (1 : ℕ) 9, ((M : ℝ) - (k : ℝ))) := by
  have hKM : N - 1 ≤ M - 1 := by omega
  have hM : 9 ≤ M := le_trans hN hNM
  rw [mooreFullClusterProb_apply, hypergeometricMeasure_real_singleton hKM 8]
  simp only [le_refl, ↓reduceIte, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [prod_ico_one_nine_real_eq_nat N hN, prod_ico_one_nine_real_eq_nat M hM,
    Nat.descFactorial_eq_factorial_mul_choose (N - 1) 8,
    Nat.descFactorial_eq_factorial_mul_choose (M - 1) 8]
  push_cast
  have h8fact : (Nat.factorial 8 : ℝ) ≠ 0 := by positivity
  field_simp [h8fact]

/-- Exact product formula for `9 ≤ N < M`. -/
theorem mooreFullClusterProb_eq_prod {N M : ℕ} (hN : 9 ≤ N) (hNM : N < M) :
    mooreFullClusterProb N M =
      (∏ k ∈ Finset.Ico (1 : ℕ) 9, ((N : ℝ) - (k : ℝ))) /
        (∏ k ∈ Finset.Ico (1 : ℕ) 9, ((M : ℝ) - (k : ℝ))) :=
  mooreFullClusterProb_eq_prod_of_le hN hNM.le

/-- Strict interior probability bounds `0 < p_9(N, M) < 1` whenever `9 ≤ N < M`. -/
theorem mooreFullClusterProb_pos_and_lt_one {N M : ℕ} (hN : 9 ≤ N) (hNM : N < M) :
    0 < mooreFullClusterProb N M ∧ mooreFullClusterProb N M < 1 := by
  have hN8 : (8 : ℝ) < N := by exact_mod_cast (by omega : 8 < N)
  have hM8 : (8 : ℝ) < M := by exact_mod_cast (by omega : 8 < M)
  have hNM' : (N : ℝ) < M := by exact_mod_cast hNM
  rw [mooreFullClusterProb_eq_prod hN hNM]
  have hnum := prod_ico_one_nine_pos hN8
  have hden := prod_ico_one_nine_pos hM8
  exact ⟨div_pos hnum hden, (div_lt_one hden).mpr (prod_ico_one_nine_lt hN8 hNM')⟩

/-- Strict monotonicity of `p_9(N, M)` in the particle number `N` for `9 ≤ N₁ < N₂ ≤ M`. -/
theorem mooreFullClusterProb_strictMono_left {N₁ N₂ M : ℕ}
    (hN₁ : 9 ≤ N₁) (h12 : N₁ < N₂) (h2M : N₂ ≤ M) :
    mooreFullClusterProb N₁ M < mooreFullClusterProb N₂ M := by
  have hN₁8 : (8 : ℝ) < N₁ := by exact_mod_cast (by omega : 8 < N₁)
  have hM8 : (8 : ℝ) < M := by exact_mod_cast (by omega : 8 < M)
  have h12' : (N₁ : ℝ) < N₂ := by exact_mod_cast h12
  rw [mooreFullClusterProb_eq_prod_of_le hN₁ (le_trans h12.le h2M),
    mooreFullClusterProb_eq_prod_of_le (le_trans hN₁ h12.le) h2M]
  exact div_lt_div_of_pos_right (prod_ico_one_nine_lt hN₁8 h12') (prod_ico_one_nine_pos hM8)

/-- Weak monotonicity of `p_9(N, M)` in `N` for `9 ≤ N₁ ≤ N₂ ≤ M`. -/
theorem mooreFullClusterProb_mono_left {N₁ N₂ M : ℕ}
    (hN₁ : 9 ≤ N₁) (h12 : N₁ ≤ N₂) (h2M : N₂ ≤ M) :
    mooreFullClusterProb N₁ M ≤ mooreFullClusterProb N₂ M := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · exact (mooreFullClusterProb_strictMono_left hN₁ hlt h2M).le

/-- Strict antitonicity of `p_9(N, M)` in the lattice size `M` for `9 ≤ N ≤ M₁ < M₂`. -/
theorem mooreFullClusterProb_strictAnti_right {N M₁ M₂ : ℕ}
    (hN : 9 ≤ N) (hNM : N ≤ M₁) (h12 : M₁ < M₂) :
    mooreFullClusterProb N M₂ < mooreFullClusterProb N M₁ := by
  have hN8 : (8 : ℝ) < N := by exact_mod_cast (by omega : 8 < N)
  have hM18 : (8 : ℝ) < M₁ := by exact_mod_cast (by omega : 8 < M₁)
  have h12' : (M₁ : ℝ) < M₂ := by exact_mod_cast h12
  rw [mooreFullClusterProb_eq_prod_of_le hN (le_trans hNM h12.le),
    mooreFullClusterProb_eq_prod_of_le hN hNM]
  exact div_lt_div_of_pos_left (prod_ico_one_nine_pos hN8) (prod_ico_one_nine_pos hM18)
    (prod_ico_one_nine_lt hM18 h12')

/-- Weak antitonicity of `p_9(N, M)` in `M` for `9 ≤ N ≤ M₁ ≤ M₂`. -/
theorem mooreFullClusterProb_anti_right {N M₁ M₂ : ℕ}
    (hN : 9 ≤ N) (hNM : N ≤ M₁) (h12 : M₁ ≤ M₂) :
    mooreFullClusterProb N M₂ ≤ mooreFullClusterProb N M₁ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · exact (mooreFullClusterProb_strictAnti_right hN hNM hlt).le

/-- Continuous rational extension of `p_9(N, M)` to real site counts `M : ℝ`. -/
def mooreClusterProbReal (N : ℕ) (M : ℝ) : ℝ :=
  (∏ k ∈ Finset.Ico (1 : ℕ) 9, ((N : ℝ) - (k : ℝ))) /
    (∏ k ∈ Finset.Ico (1 : ℕ) 9, (M - (k : ℝ)))

@[simp, grind =]
theorem mooreClusterProbReal_apply (N : ℕ) (M : ℝ) :
    mooreClusterProbReal N M =
      (∏ k ∈ Finset.Ico (1 : ℕ) 9, ((N : ℝ) - (k : ℝ))) /
        (∏ k ∈ Finset.Ico (1 : ℕ) 9, (M - (k : ℝ))) := by rfl

/-- Uniform cluster fraction `P_{9,\mathrm{unif}}(\phi) := p_9(N, N / \phi)` at occupied
volume fraction `φ` (Section 4.2 and Appendix C). -/
def mooreUniformClusterFraction (N : ℕ) (φ : ℝ) : ℝ :=
  mooreClusterProbReal N ((N : ℝ) / φ)

@[simp, grind =]
theorem mooreUniformClusterFraction_apply (N : ℕ) (φ : ℝ) :
    mooreUniformClusterFraction N φ =
      (∏ k ∈ Finset.Ico (1 : ℕ) 9, ((N : ℝ) - (k : ℝ))) /
        (∏ k ∈ Finset.Ico (1 : ℕ) 9, ((N : ℝ) / φ - (k : ℝ))) := by rfl

/-- At rational occupation `φ = N / M` with `9 ≤ N ≤ M`, `P_{9,\mathrm{unif}}(N / M)` agrees
exactly with the hypergeometric cluster probability `mooreFullClusterProb N M`. -/
theorem mooreUniformClusterFraction_eq_mooreFullClusterProb {N M : ℕ}
    (hN : 9 ≤ N) (hNM : N ≤ M) :
    mooreUniformClusterFraction N ((N : ℝ) / (M : ℝ)) = mooreFullClusterProb N M := by
  have hNpos : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hMpos : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  rw [mooreUniformClusterFraction_apply, mooreFullClusterProb_eq_prod_of_le hN hNM]
  have hdiv : (N : ℝ) / ((N : ℝ) / (M : ℝ)) = (M : ℝ) := by field_simp [hNpos, hMpos]
  simp_rw [hdiv]

theorem mooreUniformClusterFraction_pos_and_lt_one {N : ℕ} (hN : 9 ≤ N)
    {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) :
    0 < mooreUniformClusterFraction N φ ∧ mooreUniformClusterFraction N φ < 1 := by
  have hN8 : (8 : ℝ) < N := by exact_mod_cast (by omega : 8 < N)
  have hNM : (N : ℝ) < (N : ℝ) / φ := (lt_div_iff₀ hφ0).mpr (by nlinarith)
  rw [mooreUniformClusterFraction_apply]
  have hnum := prod_ico_one_nine_pos hN8
  have hden := prod_ico_one_nine_pos (lt_trans hN8 hNM)
  exact ⟨div_pos hnum hden, (div_lt_one hden).mpr (prod_ico_one_nine_lt hN8 hNM)⟩

theorem mooreUniformClusterFraction_strictMono {N : ℕ} (hN : 9 ≤ N)
    {φ₁ φ₂ : ℝ} (hφ₁ : 0 < φ₁) (h12 : φ₁ < φ₂) (hφ₂ : φ₂ ≤ 1) :
    mooreUniformClusterFraction N φ₁ < mooreUniformClusterFraction N φ₂ := by
  have hN8 : (8 : ℝ) < N := by exact_mod_cast (by omega : 8 < N)
  have hN0 : (0 : ℝ) < N := by linarith
  have h2_ge : (N : ℝ) ≤ (N : ℝ) / φ₂ := (le_div_iff₀ (lt_trans hφ₁ h12)).mpr (by nlinarith)
  have hdiv_lt : (N : ℝ) / φ₂ < (N : ℝ) / φ₁ :=
    div_lt_div_of_pos_left hN0 hφ₁ h12
  rw [mooreUniformClusterFraction_apply, mooreUniformClusterFraction_apply]
  exact div_lt_div_of_pos_left (prod_ico_one_nine_pos hN8)
    (prod_ico_one_nine_pos (lt_of_lt_of_le hN8 h2_ge))
    (prod_ico_one_nine_lt (lt_of_lt_of_le hN8 h2_ge) hdiv_lt)

/-- Absolute cluster excess `ΔP_9 = P_9 - P_{9,\mathrm{unif}}` relative to the uniform lattice
baseline (Section 4.2 and Appendix C). -/
def mooreClusterDiff (P9 P9Unif : ℝ) : ℝ := P9 - P9Unif

@[simp, grind =]
theorem mooreClusterDiff_apply (P9 P9Unif : ℝ) : mooreClusterDiff P9 P9Unif = P9 - P9Unif := by rfl

/-- Relative cluster excess `δP_9 = ΔP_9 / P_9` (set to `0` when `P_9 = 0`, Appendix C). -/
def mooreClusterRelDiff (P9 P9Unif : ℝ) : ℝ :=
  if P9 = 0 then 0 else (P9 - P9Unif) / P9

theorem mooreClusterRelDiff_def :
    mooreClusterRelDiff = fun P9 P9Unif ↦ if P9 = 0 then 0 else (P9 - P9Unif) / P9 := by rfl

@[simp, grind =]
theorem mooreClusterRelDiff_zero (P9Unif : ℝ) : mooreClusterRelDiff 0 P9Unif = 0 := by
  simp [mooreClusterRelDiff]

theorem mooreClusterRelDiff_of_ne_zero {P9 : ℝ} (hP9 : P9 ≠ 0) (P9Unif : ℝ) :
    mooreClusterRelDiff P9 P9Unif = mooreClusterDiff P9 P9Unif / P9 := by
  simp [mooreClusterRelDiff, mooreClusterDiff, hP9]

theorem mooreClusterRelDiff_nonneg_and_lt_one {P9 P9Unif : ℝ}
    (hP9 : P9Unif ≤ P9) (hUnif : 0 < P9Unif) :
    0 ≤ mooreClusterRelDiff P9 P9Unif ∧ mooreClusterRelDiff P9 P9Unif < 1 := by
  have hP9_pos : 0 < P9 := lt_of_lt_of_le hUnif hP9
  rw [mooreClusterRelDiff_of_ne_zero hP9_pos.ne', mooreClusterDiff_apply]
  refine ⟨div_nonneg (sub_nonneg.mpr hP9) hP9_pos.le, ?_⟩
  rw [div_lt_one hP9_pos]; linarith

/-! ### TPFA upwind bridge, integrated mobility, initial perturbations, and CFL witness -/

/-- Bridge lemma identifying the directional 1D upwind flux `upwindFlux u fL fR` with the
canonical two-point flux-approximation upwind flux `NumericalAnalysis.TPFA.upwindFlux 1 u 0 fL fR`
from `PaperLib.NumericalAnalysis.TPFA.Upwind`. -/
theorem upwindFlux_eq_tpfa_upwindFlux (u fL fR : ℝ) :
    upwindFlux u fL fR = PaperLib.NumericalAnalysis.TPFA.upwindFlux 1 u 0 fL fR := by
  rw [upwindFlux_apply, posPart_apply, negPart_apply,
    PaperLib.NumericalAnalysis.TPFA.upwindFlux_eq_pos_part]
  simp only [sub_zero, zero_sub, one_mul]
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu, min_eq_left hu, max_eq_left (neg_nonneg.mpr hu)]; ring
  · rw [max_eq_left hu, min_eq_right hu, max_eq_right (neg_nonpos.mpr hu)]; ring

/-- Angle-averaged mobility `m₁₁(f, x) = ∫_0^{2π} M̃₁₁(f, (x, θ)) dθ` (`p1_arxivF.tex:832, 1094`),
where `M̃₁₁ = max(M₁₁, 0)` is the clipped first spatial diagonal mobility of `model34Mobility`. -/
def model4IntegratedMobility (f : PhaseTorus → ℝ) (x : SpatialTorus) : ℝ :=
  ∫ θ : AngleCircle, clippedMobility (model34Mobility f (x, θ) 0)

theorem model4IntegratedMobility_def (f : PhaseTorus → ℝ) :
    model4IntegratedMobility f =
      fun x ↦ ∫ θ : AngleCircle, clippedMobility (model34Mobility f (x, θ) 0) := by rfl

@[simp, grind =]
theorem model4IntegratedMobility_apply (f : PhaseTorus → ℝ) (x : SpatialTorus) :
    model4IntegratedMobility f x =
      ∫ θ : AngleCircle, clippedMobility (model34Mobility f (x, θ) 0) := by rfl

/-- Exact formula `m₁₁(f, x) = ρ_f(x)(1 - ρ_f(x))` (`p1_arxivF.tex:832`) whenever `0 ≤ f(x, ·)` and
`spaceDensity f x ≤ 1`. -/
theorem model4IntegratedMobility_eq {f : PhaseTorus → ℝ} {x : SpatialTorus}
    (hf : ∀ θ : AngleCircle, 0 ≤ f (x, θ)) (hρ : spaceDensity f x ≤ 1) :
    model4IntegratedMobility f x = spaceDensity f x * (1 - spaceDensity f x) := by
  have h1ρ : 0 ≤ 1 - spaceDensity f x := sub_nonneg.mpr hρ
  have hclip : (fun θ : AngleCircle ↦ clippedMobility (model34Mobility f (x, θ) 0)) =
      fun θ ↦ f (x, θ) * (1 - spaceDensity f x) := funext fun θ ↦ by
    rw [clippedMobility_apply, model34Mobility_zero]
    exact max_eq_left (mul_nonneg (hf θ) h1ρ)
  rw [model4IntegratedMobility_apply, hclip, integral_mul_const, ← spaceDensity_apply]

/-- Initial perturbation around the homogeneous state (`\cref{sec:num_instability}`, lines 777–779):
`f₀(ξ) = f_* + δ (a(x) + ⟨b(x), e(θ)⟩)` with `a(x) = cos(2π x₀)` and
`b(x) = (β_i a'(x)/(1 + Λ), 0) = (β_i/(1 + Λ)) ∇_x a(x)`. -/
def fvInitialPerturbation (Pe φ δ : ℝ) (idx : LocalModelIndex) (ξ : PhaseTorus) : ℝ :=
  homogeneousState φ ξ + δ * symUnstableMode Pe φ idx ξ

theorem fvInitialPerturbation_def (Pe φ δ : ℝ) (idx : LocalModelIndex) :
    fvInitialPerturbation Pe φ δ idx =
      fun ξ ↦ homogeneousState φ ξ + δ * symUnstableMode Pe φ idx ξ := by rfl

@[simp, grind =]
theorem fvInitialPerturbation_apply (Pe φ δ : ℝ) (idx : LocalModelIndex) (ξ : PhaseTorus) :
    fvInitialPerturbation Pe φ δ idx ξ =
      homogeneousState φ ξ + δ * symUnstableMode Pe φ idx ξ := by rfl

/-- Explicit component formula confirming `b(x) = (β_i a'(x)/(1 + Λ), 0)` in
`fvInitialPerturbation` (since `∂_{x₁} cos(2π x₀) = 0`). -/
theorem fvInitialPerturbation_symUnstableMode_eq (Pe φ : ℝ) (idx : LocalModelIndex)
    (x : SpatialTorus) (θ : AngleCircle) :
    symUnstableMode Pe φ idx (x, θ) = symFirstMode x +
      (betaCoeff Pe φ idx * torusPartDeriv symFirstMode 0 x /
        (1 + symEigenmodeLambda Pe φ idx)) * (orientationVec θ).ofLp 0 := by
  have h1 : torusPartDeriv symFirstMode 1 x = 0 := by
    obtain ⟨y, rfl⟩ := surjective_coe x
    rw [torusPartDeriv_coe, show (fun r : ℝ ↦ torusLift symFirstMode (Function.update y 1 r)) =
        fun _ ↦ Real.cos (2 * Real.pi * y 0) from funext fun r ↦ by
      rw [torusLift_symFirstMode, Function.update_of_ne (by decide)], deriv_const]
  rw [symUnstableMode_apply, inner_smul_left, RCLike.conj_to_real, PiLp.inner_apply,
    Fin.sum_univ_two, spatialGrad_apply_coord, spatialGrad_apply_coord, h1]
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  ring

/-- Total phase-space mass of `fvInitialPerturbation` equals `φ` identically. -/
theorem fvInitialPerturbation_mass_eq (Pe φ δ : ℝ) (idx : LocalModelIndex) :
    (∫ ξ : PhaseTorus, fvInitialPerturbation Pe φ δ idx ξ) = φ := by
  have hi1 : Integrable (fun ξ : PhaseTorus ↦ homogeneousState φ ξ) :=
    (isSmoothPhase_homogeneousState 1 φ).continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hi2 : Integrable (fun ξ : PhaseTorus ↦ δ * symUnstableMode Pe φ idx ξ) :=
    ((isSmoothPhase_symUnstableMode Pe φ idx).continuous.const_mul
      δ).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [fvInitialPerturbation_apply]
  rw [integral_add hi1 hi2, integral_const_mul, integral_homogeneousState,
    integral_symUnstableMode_eq_zero, mul_zero, add_zero]

/-- Two-dimensional symmetric initial spatial mode `a(x) = cos(2π x₀) cos(2π x₁)` used in
Section 4.1 (`p1_arxivF.tex:827`), corresponding to `μ = -8π²` in `\eqref{Lambda_def}`. -/
def fvSymmetricMode2D (x : SpatialTorus) : ℝ := symFourierMode 1 1 x

theorem fvSymmetricMode2D_def : fvSymmetricMode2D = symFourierMode 1 1 := by rfl

@[simp, grind =]
theorem fvSymmetricMode2D_apply (x : SpatialTorus) :
    fvSymmetricMode2D x = symFourierMode 1 1 x := by rfl

/-- Periodic lift of `fvSymmetricMode2D` equals `y ↦ cos(2π y₀) cos(2π y₁)`. -/
theorem torusLift_fvSymmetricMode2D (y : Fin 2 → ℝ) :
    torusLift fvSymmetricMode2D y =
      Real.cos (2 * Real.pi * y 0) * Real.cos (2 * Real.pi * y 1) := by
  rw [fvSymmetricMode2D_def, torusLift_symFourierMode]; simp

/-- Spatial Laplacian eigenvalue `Δ_x (fvSymmetricMode2D) = -8π² fvSymmetricMode2D`
(`p1_arxivF.tex:827`). -/
theorem fvSymmetricMode2D_eigenvalue (x : SpatialTorus) :
    spatialLaplacian fvSymmetricMode2D x = -(8 * Real.pi ^ 2) * fvSymmetricMode2D x := by
  rw [fvSymmetricMode2D_def, spatialLaplacian_symFourierMode 1 1 x,
    symEigenmodeMu_eq_neg_four_pi_sq.2.2]
  ring

/-- Concrete non-vacuity witness for `fvEulerStep_nonneg_of_cfl` and
`fvEulerStep_nonneg_of_clippedMobility_cfl`: exhibits positive grid dimensions `(2, 2, 4)`,
positive steps `Δt = 1/12`, `Δx = 1/2`, `Δy = 1/2`, `Δθ = π/2`, active equality CFL bound
`a * Δt = Δx / 6`, nonconstant velocities and densities (including `ρy = 3/2 > 1` triggering
`clippedMobility`), and strictly positive nonconstant cell values `0 < f`, proving all CFL
positivity hypotheses are jointly satisfied. -/
theorem exists_fvEulerStep_cfl_witness :
    ∃ (Nx Ny Nθ : ℕ) (_ : NeZero Nx) (_ : NeZero Ny) (_ : NeZero Nθ)
      (Δt Δx Δy Δθ a b c_bd : ℝ) (ρx ρy Ux Uy Uθ f : PhaseGrid Nx Ny Nθ → ℝ),
      0 < Δt ∧ 0 < Δx ∧ 0 < Δy ∧ 0 < Δθ ∧ 0 < a ∧ 0 < b ∧ 0 < c_bd ∧
      (∀ d, 0 ≤ ρx d) ∧ (∀ d, 0 ≤ ρy d) ∧
      (∀ d, 0 ≤ clippedMobility (1 - ρx d) ∧ clippedMobility (1 - ρx d) ≤ 1) ∧
      (∀ d, 0 ≤ clippedMobility (1 - ρy d) ∧ clippedMobility (1 - ρy d) ≤ 1) ∧
      (∀ d, |Ux d| ≤ a) ∧ (∀ d, |Uy d| ≤ b) ∧ (∀ d, |Uθ d| ≤ c_bd) ∧
      a * Δt ≤ Δx / 6 ∧ b * Δt ≤ Δy / 6 ∧ c_bd * Δt ≤ Δθ / 6 ∧
      Δt ≤ min (Δx / (6 * a)) (min (Δy / (6 * b)) (Δθ / (6 * c_bd))) ∧
      (∀ d, 0 < f d) ∧
      (∀ c, 0 ≤ fvEulerStep Δt Δx Δy Δθ
        (fun d ↦ clippedMobility (1 - ρx d)) (fun d ↦ clippedMobility (1 - ρy d))
        (fun _ ↦ 1) Ux Uy Uθ f c) := by
  let instX : NeZero 2 := ⟨by decide⟩
  let instY : NeZero 2 := ⟨by decide⟩
  let instθ : NeZero 4 := ⟨by decide⟩
  let Δt : ℝ := 1 / 12
  let Δx : ℝ := fvDx 2
  let Δy : ℝ := fvDy 2
  let Δθ : ℝ := fvDtheta 4
  let ρx : PhaseGrid 2 2 4 → ℝ := fun _ ↦ 1 / 2
  let ρy : PhaseGrid 2 2 4 → ℝ := fun d ↦ if d.2.1 = 0 then 3 / 2 else 1 / 2
  let Ux : PhaseGrid 2 2 4 → ℝ := fun d ↦ if d.1 = 0 then 1 else -1
  let Uy : PhaseGrid 2 2 4 → ℝ := fun _ ↦ 1 / 2
  let Uθ : PhaseGrid 2 2 4 → ℝ := fun _ ↦ -1 / 2
  let f : PhaseGrid 2 2 4 → ℝ := fun d ↦ if d.1 = 0 then 1 / 2 else 1 / 4
  have hΔt : 0 < Δt := by norm_num [Δt]
  have hΔx : Δx = 1 / 2 := by norm_num [Δx, fvDx]
  have hΔy : Δy = 1 / 2 := by norm_num [Δy, fvDy]
  have hΔθ : Δθ = Real.pi / 2 := by simp [Δθ, fvDtheta]; ring
  have hΔθ_pos : 0 < Δθ := fvDtheta_pos 4
  have hρx_nn : ∀ d, 0 ≤ ρx d := fun _ ↦ by norm_num [ρx]
  have hρy_nn : ∀ d, 0 ≤ ρy d := fun d ↦ by
    dsimp only [ρy]; split_ifs <;> norm_num
  have hUx : ∀ d, |Ux d| ≤ (1 : ℝ) := fun d ↦ by
    dsimp only [Ux]; split_ifs <;> norm_num
  have hUy : ∀ d, |Uy d| ≤ (1 : ℝ) := fun _ ↦ by norm_num [Uy]
  have hUθ : ∀ d, |Uθ d| ≤ (1 : ℝ) := fun _ ↦ by norm_num [Uθ]
  have hcfl_x : (1 : ℝ) * Δt ≤ Δx / 6 := by rw [hΔx]; norm_num [Δt]
  have hcfl_y : (1 : ℝ) * Δt ≤ Δy / 6 := by rw [hΔy]; norm_num [Δt]
  have hcfl_θ : (1 : ℝ) * Δt ≤ Δθ / 6 := by
    rw [hΔθ]; linarith [Real.two_le_pi]
  have hcfl_min : Δt ≤ min (Δx / (6 * 1)) (min (Δy / (6 * 1)) (Δθ / (6 * 1))) := by
    rw [mul_one]
    exact le_min (by linarith) (le_min (by linarith) (by linarith))
  have hf_pos : ∀ d, 0 < f d := fun d ↦ by
    dsimp only [f]; split_ifs <;> norm_num
  refine ⟨2, 2, 4, instX, instY, instθ, Δt, Δx, Δy, Δθ, 1, 1, 1, ρx, ρy, Ux, Uy, Uθ, f,
    hΔt, fvDx_pos 2, fvDy_pos 2, hΔθ_pos, zero_lt_one, zero_lt_one, zero_lt_one,
    hρx_nn, hρy_nn, fun d ↦ clippedMobility_one_sub_mem_Icc (hρx_nn d),
    fun d ↦ clippedMobility_one_sub_mem_Icc (hρy_nn d), hUx, hUy, hUθ,
    hcfl_x, hcfl_y, hcfl_θ, hcfl_min, hf_pos, fun c ↦ ?_⟩
  exact fvEulerStep_nonneg_of_clippedMobility_cfl hΔt.le (fvDx_pos 2) (fvDy_pos 2) hΔθ_pos
    hρx_nn hρy_nn hUx hUy hUθ hcfl_x hcfl_y hcfl_θ (fun d ↦ (hf_pos d).le) c

end Papers.arxiv_2110_07054
end
