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

public import Papers.arxiv_2110_07054.Linearization2D

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Skew-Symmetric Split, Critical Péclet Curves, and Unstable Eigenmodes in Two Dimensions

Formalizes Lemma 3.3, Lemma 3.5, the operator splitting
`L_i = L_i^S + L_i^{AS}`, the reduced auxiliary operator
`\eqref{eig_reduced}`, the dispersion relation `\eqref{Lambda_def}` for general `(m, n)` Fourier
modes, the critical Péclet dispersion curves `Pe_2(φ)`, `Pe_3(φ)`, `Pe_4(φ)`,
and the smooth zero-mean positive-eigenvalue eigenmodes of `L_i^S` above `Pe_i(φ)` for Models 2–4
(`arXiv:2110.07054v4`, Section 3.2, `p1_arxivF.tex`), verified under
standard Lean axioms. Errata: None.

## Main declarations

* `phaseInner_advectionOp_skew`, `phaseInner_advectionOp_self_eq_zero`: Lemma 3.3.
* `phaseInner_phaseDivX_spaceDensity_orientationVec`: Lemma 3.5.
* `antisymmetricLinearizedOp`, `linearizedOp_eq_symmetricLinearizedOp_add_antisymmetric`,
  `phaseInner_antisymmetricLinearizedOp_skew`, `phaseInner_linearizedOp_eq_symmetricLinearizedOp`.
* `criticalPe2`, `criticalPe3`, `criticalPe4`, `criticalPe`, `lt_criticalPe_iff`,
  `criticalPe_lt_iff`, `symEigenmode`, `symUnstableMode`, `symmetricLinearizedOp_symUnstableMode`,
  `exists_positive_eigenmode_symmetricLinearizedOp`.
* `symEigenmodeMu`, `symEigenmodeMu_eq_neg_four_pi_sq`, `symFourierMode`, `symDispersionPoly`,
  `auxSymLinearizedOp`, `reducedSymLinearizedOp`, `reducedSymLinearizedOp_symUnstableMode`,
  `reducedSymLinearizedOp_eigenvalue_eq`.
-/

public section
noncomputable section
namespace Papers.arxiv_2110_07054

open AddCircle Filter MeasureTheory Real Set Topology TauCeti.UnitAddTorus
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### Continuity, `phaseInner` bilinearity, and moment differentiation helpers -/

private lemma integrable_phase {g : PhaseTorus → ℝ} (hg : Continuous g) : Integrable g volume :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)
private lemma integrable_angle {g : AngleCircle → ℝ} (hg : Continuous g) : Integrable g volume :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)
private lemma continuous_fst_phase :
    Continuous (Prod.fst : PhaseTorus → SpatialTorus) := continuous_fst
private lemma continuous_snd_phase :
    Continuous (Prod.snd : PhaseTorus → AngleCircle) := continuous_snd

/-- Left additivity of `phaseInner` for continuous phase-space functions. -/
theorem phaseInner_add_left {f₁ f₂ h : PhaseTorus → ℝ} (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) (hh : Continuous h) :
    phaseInner (fun ξ ↦ f₁ ξ + f₂ ξ) h = phaseInner f₁ h + phaseInner f₂ h := by
  rw [phaseInner_apply, phaseInner_apply, phaseInner_apply,
    ← integral_add (f := fun ξ ↦ f₁ ξ * h ξ) (g := fun ξ ↦ f₂ ξ * h ξ)
      (integrable_phase (hf₁.mul hh)) (integrable_phase (hf₂.mul hh))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
/-- Right additivity of `phaseInner` for continuous phase-space functions. -/
theorem phaseInner_add_right {f h₁ h₂ : PhaseTorus → ℝ} (hf : Continuous f)
    (hh₁ : Continuous h₁) (hh₂ : Continuous h₂) :
    phaseInner f (fun ξ ↦ h₁ ξ + h₂ ξ) = phaseInner f h₁ + phaseInner f h₂ := by
  rw [phaseInner_comm f _, phaseInner_add_left hh₁ hh₂ hf, phaseInner_comm h₁ f,
    phaseInner_comm h₂ f]
/-- Left homogeneity of `phaseInner` under constant scalar multiplication. -/
theorem phaseInner_const_mul_left (c : ℝ) (f h : PhaseTorus → ℝ) :
    phaseInner (fun ξ ↦ c * f ξ) h = c * phaseInner f h := by
  rw [phaseInner_apply, phaseInner_apply, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
/-- Right homogeneity of `phaseInner` under constant scalar multiplication. -/
theorem phaseInner_const_mul_right (c : ℝ) (f h : PhaseTorus → ℝ) :
    phaseInner f (fun ξ ↦ c * h ξ) = c * phaseInner f h := by
  rw [phaseInner_comm f _, phaseInner_const_mul_left, phaseInner_comm h f]

private lemma phaseDivX_smul_orientationVec_eq (f : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    phaseDivX (fun η ↦ f η • orientationVec η.2) ξ = ⟪phaseGradX f ξ, orientationVec ξ.2⟫ := by
  rw [phaseDivX_apply, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [phaseGradX_apply_coord, torusPartDeriv_apply, torusPartDeriv_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, RCLike.conj_to_real]
  rw [deriv_mul_const_field, mul_comm]
private lemma phaseDivX_spatial_smul_orientationVec (a : SpatialTorus → ℝ) (ξ : PhaseTorus) :
    phaseDivX (fun η ↦ a η.1 • orientationVec η.2) ξ = ⟪spatialGrad a ξ.1, orientationVec ξ.2⟫ := by
  rw [phaseDivX_apply, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [spatialGrad_apply_coord, torusPartDeriv_apply, torusPartDeriv_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, RCLike.conj_to_real]
  rw [deriv_mul_const_field, mul_comm]

private lemma cd_rho {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f) :
    ContDiff ℝ 1 (torusLift (spaceDensity f)) :=
  (isSmoothSpatial_iff 1 _).mp (isSmoothSpatial_spaceDensity (n := 1) hf)
private lemma cd_pol {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f) (i : Fin 2) :
    ContDiff ℝ 1 (torusLift fun z ↦ (polarisation f z).ofLp i) :=
  (isSmoothSpatial_iff 1 _).mp (isSmoothSpatial_polarisation_coord (n := 1) hf i)
private lemma cd_gradRho {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f) (i : Fin 2) :
    ContDiff ℝ 1 (torusLift fun z ↦ (spatialGrad (spaceDensity f) z).ofLp i) := by
  simp_rw [spatialGrad_apply_coord]
  exact (isSmoothSpatial_iff 1 _).mp
    (isSmoothSpatial_torusPartDeriv 1 (isSmoothSpatial_spaceDensity (n := 2) hf) le_rfl i)
private lemma cd_phaseGradX {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f) (θ : AngleCircle)
    (i : Fin 2) : ContDiff ℝ 1 (torusLift fun z ↦ (phaseGradX f (z, θ)).ofLp i) := by
  simp_rw [phaseGradX_apply_coord]
  exact (isSmoothSpatial_iff 1 _).mp (isSmoothSpatial_torusPartDeriv 1 (hf.spatialSlice θ) le_rfl i)
private lemma continuous_spatialDiv_of_cd {F : SpatialTorus → Vec2}
    (hF : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦ (F z).ofLp i)) :
    Continuous (spatialDiv F) := by
  rw [show spatialDiv F = fun x ↦ ∑ i : Fin 2, torusPartDeriv (fun y ↦ (F y).ofLp i) i x from
    funext fun x ↦ spatialDiv_apply _ x]
  exact continuous_finsetSum _ fun i _ ↦ continuous_torusPartDeriv (hF i) i

/-- Continuity of `phaseGradX f` on `PhaseTorus` when `f` is `C¹`. -/
theorem continuous_phaseGradX_self {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f) :
    Continuous (phaseGradX f) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ continuous_phaseGradX_coord hf i)

/-- Continuity of `spatialGrad (spaceDensity f)` on `SpatialTorus` when `f` is `C¹`. -/
theorem continuous_spatialGrad_spaceDensity_self {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 1 f) : Continuous (spatialGrad (spaceDensity f)) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
    simp_rw [spatialGrad_apply_coord]; exact continuous_torusPartDeriv (cd_rho hf) i)

/-- Continuity of `polarisation f` on `SpatialTorus` when `f` is `C¹`. -/
theorem continuous_polarisation_self {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f) :
    Continuous (polarisation f) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun j ↦ continuous_of_contDiff_torusLift (cd_pol hf j))

/-- Continuity of `spatialDiv (polarisation f)` on `SpatialTorus` when `f` is `C¹`. -/
theorem continuous_spatialDiv_polarisation {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f) :
    Continuous (spatialDiv (polarisation f)) :=
  continuous_spatialDiv_of_cd (cd_pol hf)

/-- Continuity of `spatialDiv (spatialGrad (spaceDensity f))` on `SpatialTorus` when `f` is `C²`. -/
theorem continuous_spatialDiv_spatialGrad_spaceDensity {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) : Continuous (spatialDiv (spatialGrad (spaceDensity f))) :=
  continuous_spatialDiv_of_cd (cd_gradRho hf)

/-- Continuity of `∇_x · (ρ_f e(θ))` on `PhaseTorus` when `f` is `C¹`. -/
theorem continuous_phaseDivX_spaceDensity_orientationVec {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 1 f) :
    Continuous fun ξ : PhaseTorus ↦
      phaseDivX (fun η ↦ spaceDensity f η.1 • orientationVec η.2) ξ := by
  simp_rw [phaseDivX_spatial_smul_orientationVec]
  exact Continuous.inner ((continuous_spatialGrad_spaceDensity_self hf).comp continuous_fst_phase)
    (continuous_orientationVec.comp continuous_snd_phase)

private lemma torusPartDeriv_integral_angleCircle {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f)
    {w : AngleCircle → ℝ} (hw : Continuous w) (i : Fin 2) (x : SpatialTorus) :
    torusPartDeriv (fun z ↦ ∫ θ : AngleCircle, f (z, θ) * w θ) i x =
      ∫ θ : AngleCircle, (phaseGradX f (x, θ)).ofLp i * w θ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (((continuous_phaseGradX_coord hf i).mul (hw.comp continuous_snd_phase)).continuousOn)
  let F : ℝ → AngleCircle → ℝ := fun s θ ↦ f (x + Pi.single i (s : UnitAddCircle), θ) * w θ
  let F' : ℝ → AngleCircle → ℝ := fun s θ ↦
    (phaseGradX f (x + Pi.single i (s : UnitAddCircle), θ)).ofLp i * w θ
  have hF (s : ℝ) : Continuous (F s) :=
    (hf.continuous.comp (continuous_const.prodMk continuous_id)).mul hw
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ)
    (α := AngleCircle) (μ := volume) (F := F) (F' := F') (x₀ := (0 : ℝ)) (bound := fun _ ↦ M)
    (s := univ) Filter.univ_mem (Filter.Eventually.of_forall fun s ↦ (hF s).aestronglyMeasurable)
    (integrable_angle (hF 0))
    (((continuous_phaseGradX_coord hf i).comp (continuous_const.prodMk continuous_id)).mul
      hw).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ s _ ↦ hM (x + Pi.single i (s : UnitAddCircle), θ)
      (mem_univ _)) (integrable_const M) (Filter.Eventually.of_forall fun θ s _ ↦ by
      dsimp only [F, F']; rw [phaseGradX_apply_coord]
      exact (hasDerivAt_torus_single ((isSmoothSpatial_iff 1 _).1 (hf.spatialSlice θ))
        i x s).mul_const (w θ))).2
  rw [torusPartDeriv_apply]; change deriv (fun s : ℝ ↦ ∫ θ : AngleCircle, F s θ) 0 = _
  rw [hd.deriv]; exact integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by simp [F'])

/-- Commutation `∂_{x_i} ρ_f(x) = ∫_0^{2π} (∇_x f(x, θ))_i dθ`. -/
theorem torusPartDeriv_spaceDensity {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f)
    (i : Fin 2) (x : SpatialTorus) :
    torusPartDeriv (spaceDensity f) i x = ∫ θ : AngleCircle, (phaseGradX f (x, θ)).ofLp i := by
  simpa only [mul_one, spaceDensity_def] using
    torusPartDeriv_integral_angleCircle hf (w := fun _ ↦ (1 : ℝ)) continuous_const i x

/-- Commutation `∂_{x_i} (p_f)_j(x) = ∫_0^{2π} (∇_x f(x, θ))_i e_j(θ) dθ`. -/
theorem torusPartDeriv_polarisation_coord {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f)
    (i j : Fin 2) (x : SpatialTorus) :
    torusPartDeriv (fun z ↦ (polarisation f z).ofLp j) i x =
      ∫ θ : AngleCircle, (phaseGradX f (x, θ)).ofLp i * (orientationVec θ).ofLp j := by
  simpa only [polarisation_apply_coord] using
    torusPartDeriv_integral_angleCircle hf (continuous_orientationVec_coord j) i x

/-- Spatial divergence of polarisation equals `∫_0^{2π} ⟨∇_x f(x, θ), e(θ)⟩ dθ`. -/
theorem spatialDiv_polarisation_eq {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f)
    (x : SpatialTorus) : spatialDiv (polarisation f) x =
      ∫ θ : AngleCircle, ⟪phaseGradX f (x, θ), orientationVec θ⟫ := by
  rw [spatialDiv_apply, show (fun i ↦ torusPartDeriv (fun y ↦ (polarisation f y).ofLp i) i x) =
      fun i ↦ ∫ θ, (phaseGradX f (x, θ)).ofLp i * (orientationVec θ).ofLp i from
      funext fun i ↦ torusPartDeriv_polarisation_coord hf i i x,
    ← integral_finsetSum (f := fun i θ ↦ (phaseGradX f (x, θ)).ofLp i * (orientationVec θ).ofLp i)
      Finset.univ fun i _ ↦ integrable_angle (((continuous_phaseGradX_coord hf i).comp
        (continuous_const.prodMk continuous_id)).mul (continuous_orientationVec_coord i))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only; rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]

/-! ### Lemma 3.3, Lemma 3.5, and symmetric-antisymmetric operator splitting -/

private lemma continuous_advectionOp {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f) :
    Continuous (advectionOp f) := by
  rw [show advectionOp f = fun ξ ↦ ⟪phaseGradX f ξ, orientationVec ξ.2⟫ from
    funext fun ξ ↦ by rw [advectionOp_apply, phaseDivX_smul_orientationVec_eq]]
  exact Continuous.inner (continuous_phaseGradX_self hf)
    (continuous_orientationVec.comp continuous_snd_phase)
private lemma integral_spatialDiv_smul_orientationVec_mul {a : SpatialTorus → ℝ}
    (ha : ContDiff ℝ 1 (torusLift a)) {h : PhaseTorus → ℝ} (hh : IsSmoothPhase 1 h)
    (θ : AngleCircle) :
    (∫ x : SpatialTorus, spatialDiv (fun z ↦ a z • orientationVec θ) x * h (x, θ)) =
      -∫ x : SpatialTorus, a x * ⟪phaseGradX h (x, θ), orientationVec θ⟫ := by
  rw [show (fun x ↦ spatialDiv (fun z ↦ a z • orientationVec θ) x * h (x, θ)) =
      fun x ↦ h (x, θ) * spatialDiv (fun z ↦ a z • orientationVec θ) x from
      funext fun _ ↦ mul_comm _ _,
    integral_mul_spatialDiv ((isSmoothSpatial_iff 1 _).mp (hh.spatialSlice θ))
      (fun _ ↦ contDiff_torusLift_mul_const ha _)]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [inner_smul_right, PiLp.inner_apply, PiLp.inner_apply]
  simp [phaseGradX_apply_coord, spatialGrad_apply_coord, RCLike.inner_apply]

/-- **Lemma 3.3**: `𝒯(f) = ∇_x · (f e(θ))` is
skew-symmetric in `L²(Υ)`. -/
theorem phaseInner_advectionOp_skew {f h : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f)
    (hh : IsSmoothPhase 1 h) :
    phaseInner (advectionOp f) h = -phaseInner f (advectionOp h) := by
  rw [phaseInner_apply, integral_phaseTorus_eq_symm (f := fun ξ ↦ advectionOp f ξ * h ξ)
    ((continuous_advectionOp hf).mul hh.continuous)]
  have hslice (θ : AngleCircle) : (∫ x : SpatialTorus, advectionOp f (x, θ) * h (x, θ)) =
      -∫ x : SpatialTorus, f (x, θ) * advectionOp h (x, θ) := by
    rw [show (fun x : SpatialTorus ↦ advectionOp f (x, θ) * h (x, θ)) = fun x ↦
        spatialDiv (fun z ↦ f (z, θ) • orientationVec θ) x * h (x, θ) from
      funext fun x ↦ by rw [advectionOp_apply, phaseDivX_eq_spatialDiv],
      integral_spatialDiv_smul_orientationVec_mul ((isSmoothSpatial_iff 1 _).mp
        (hf.spatialSlice θ)) hh θ]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [advectionOp_apply, phaseDivX_smul_orientationVec_eq]
  simp_rw [hslice, integral_neg]
  rw [← integral_phaseTorus_eq_symm (f := fun ξ ↦ f ξ * advectionOp h ξ)
    (hf.continuous.mul (continuous_advectionOp hh)), phaseInner_apply]

/-- Corollary of Lemma 3.3: `⟨𝒯(f), f⟩_{L²(Υ)} = 0` for every `C¹` profile `f`. -/
theorem phaseInner_advectionOp_self_eq_zero {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f) :
    phaseInner (advectionOp f) f = 0 :=
  phaseInner_eq_zero_of_skewSymmetric (phaseInner_advectionOp_skew hf hf)

/-- **Lemma 3.5**: the formal `L²(Υ)` adjoint of `f ↦ ∇_x · (ρ_f e(θ))` is `h ↦ -∇_x · p_h`. -/
theorem phaseInner_phaseDivX_spaceDensity_orientationVec {f h : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 1 f) (hh : IsSmoothPhase 1 h) :
    phaseInner (fun ξ ↦ phaseDivX (fun η ↦ spaceDensity f η.1 • orientationVec η.2) ξ) h =
      -phaseInner f (fun ξ ↦ spatialDiv (polarisation h) ξ.1) := by
  rw [phaseInner_apply, integral_phaseTorus_eq_symm (f := fun ξ ↦
      phaseDivX (fun η ↦ spaceDensity f η.1 • orientationVec η.2) ξ * h ξ)
    ((continuous_phaseDivX_spaceDensity_orientationVec hf).mul hh.continuous)]
  have hρ1 := cd_rho hf
  have hslice (θ : AngleCircle) : (∫ x : SpatialTorus,
        phaseDivX (fun η ↦ spaceDensity f η.1 • orientationVec η.2) (x, θ) * h (x, θ)) =
      -∫ x : SpatialTorus, spaceDensity f x * ⟪phaseGradX h (x, θ), orientationVec θ⟫ := by
    simp_rw [phaseDivX_eq_spatialDiv]; exact integral_spatialDiv_smul_orientationVec_mul hρ1 hh θ
  simp_rw [hslice, integral_neg]
  have hc_mid : Continuous fun ξ : PhaseTorus ↦
      spaceDensity f ξ.1 * ⟪phaseGradX h ξ, orientationVec ξ.2⟫ :=
    ((continuous_of_contDiff_torusLift hρ1).comp continuous_fst_phase).mul
      (Continuous.inner (continuous_phaseGradX_self hh)
        (continuous_orientationVec.comp continuous_snd_phase))
  rw [← integral_phaseTorus_eq_symm hc_mid, integral_phaseTorus_eq hc_mid]
  simp_rw [fun x : SpatialTorus ↦ show (∫ θ, spaceDensity f x * ⟪phaseGradX h (x, θ),
      orientationVec θ⟫) = ∫ θ', f (x, θ') * spatialDiv (polarisation h) x from by
    rw [integral_const_mul, ← spatialDiv_polarisation_eq hh x, spaceDensity_apply,
      ← integral_mul_const]]
  rw [← integral_phaseTorus_eq (f := fun ξ ↦ f ξ * spatialDiv (polarisation h) ξ.1)
    (hf.continuous.mul ((continuous_spatialDiv_polarisation hh).comp continuous_fst_phase)),
    phaseInner_apply]

/-- Antisymmetric part `L_i^{AS}` of `L_i` for Models 2, 3, and 4. -/
def antisymmetricLinearizedOp (Pe φ : ℝ) (idx : LocalModelIndex) (f : PhaseTorus → ℝ)
    (ξ : PhaseTorus) : ℝ :=
  match idx with
  | .model2 | .model4 => -(1 - φ) * Pe * advectionOp f ξ + (φ * Pe / (4 * Real.pi)) *
      (phaseDivX (fun η ↦ spaceDensity f η.1 • orientationVec η.2) ξ +
        spatialDiv (polarisation f) ξ.1)
  | .model3 => -(1 - φ) * Pe * advectionOp f ξ

theorem antisymmetricLinearizedOp_def (Pe φ : ℝ) (idx : LocalModelIndex) (f : PhaseTorus → ℝ) :
    antisymmetricLinearizedOp Pe φ idx f = fun ξ ↦ match idx with
      | .model2 | .model4 => -(1 - φ) * Pe * advectionOp f ξ + (φ * Pe / (4 * Real.pi)) *
          (phaseDivX (fun η ↦ spaceDensity f η.1 • orientationVec η.2) ξ +
            spatialDiv (polarisation f) ξ.1)
      | .model3 => -(1 - φ) * Pe * advectionOp f ξ := by rfl
@[simp, grind =]
theorem antisymmetricLinearizedOp_model2 (Pe φ : ℝ) (f : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    antisymmetricLinearizedOp Pe φ .model2 f ξ = -(1 - φ) * Pe * advectionOp f ξ +
      (φ * Pe / (4 * Real.pi)) * (phaseDivX (fun η ↦ spaceDensity f η.1 • orientationVec η.2) ξ +
        spatialDiv (polarisation f) ξ.1) := by rfl
@[simp, grind =]
theorem antisymmetricLinearizedOp_model3 (Pe φ : ℝ) (f : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    antisymmetricLinearizedOp Pe φ .model3 f ξ = -(1 - φ) * Pe * advectionOp f ξ := by rfl
@[simp, grind =]
theorem antisymmetricLinearizedOp_model4 (Pe φ : ℝ) (f : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    antisymmetricLinearizedOp Pe φ .model4 f ξ = -(1 - φ) * Pe * advectionOp f ξ +
      (φ * Pe / (4 * Real.pi)) * (phaseDivX (fun η ↦ spaceDensity f η.1 • orientationVec η.2) ξ +
        spatialDiv (polarisation f) ξ.1) := by rfl

/-- Expansion of the spatial-divergence part of `symmetricLinearizedOp` on `C²` profiles. -/
theorem phaseDivX_symmetric_expand (α β γ : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) (ξ : PhaseTorus) :
    phaseDivX (fun η ↦ α • phaseGradX f η +
        (β / (2 * Real.pi)) • (spaceDensity f η.1 • orientationVec η.2 - polarisation f η.1) +
        (γ / (2 * Real.pi)) • spatialGrad (spaceDensity f) η.1) ξ =
      α * phaseLaplacianX f ξ + (β / (2 * Real.pi)) *
          (phaseDivX (fun η ↦ spaceDensity f η.1 • orientationVec η.2) ξ -
            spatialDiv (polarisation f) ξ.1) +
        (γ / (2 * Real.pi)) * spatialDiv (spatialGrad (spaceDensity f)) ξ.1 := by
  have hf1 := hf.of_le one_le_two; have hρ1 := cd_rho hf1; have hp := cd_pol hf1
  have h1 : ∀ i, ContDiff ℝ 1 (torusLift fun z ↦ (α • phaseGradX f (z, ξ.2)).ofLp i) :=
    fun i ↦ contDiff_torusLift_const_mul α (cd_phaseGradX hf ξ.2 i)
  have h2 : ∀ i, ContDiff ℝ 1 (torusLift fun z ↦ ((β / (2 * Real.pi)) •
      (spaceDensity f z • orientationVec ξ.2 - polarisation f z)).ofLp i) := fun i ↦
    contDiff_torusLift_const_mul _
      (contDiff_torusLift_sub (contDiff_torusLift_mul_const hρ1 _) (hp i))
  rw [phaseDivX_eq_spatialDiv]
  change spatialDiv (fun z ↦ (α • phaseGradX f (z, ξ.2) + (β / (2 * Real.pi)) •
        (spaceDensity f z • orientationVec ξ.2 - polarisation f z)) +
      (γ / (2 * Real.pi)) • spatialGrad (spaceDensity f) z) ξ.1 = _
  rw [spatialDiv_add (fun i ↦ contDiff_torusLift_add (h1 i) (h2 i))
      (fun i ↦ contDiff_torusLift_const_mul _ (cd_gradRho hf i)),
    spatialDiv_add h1 h2, spatialDiv_smul, spatialDiv_smul, spatialDiv_smul,
    ← phaseLaplacianX_eq_spatialDiv, show (fun z : SpatialTorus ↦
      spaceDensity f z • orientationVec ξ.2 - polarisation f z) = fun z ↦
        spaceDensity f z • orientationVec ξ.2 + (-1 : ℝ) • polarisation f z from
      funext fun z ↦ by simp [sub_eq_add_neg],
    spatialDiv_add (fun _ ↦ contDiff_torusLift_mul_const hρ1 _)
      (fun i ↦ contDiff_torusLift_const_mul (-1) (hp i)), spatialDiv_smul,
    ← phaseDivX_eq_spatialDiv (fun η ↦ spaceDensity f η.1 • orientationVec η.2) ξ]; ring

/-- Continuity of `symmetricLinearizedOp De Pe φ idx f` when `f` is `C²`. -/
theorem continuous_symmetricLinearizedOp (De : ℝ → ℝ) (Pe φ : ℝ) (idx : LocalModelIndex)
    {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f) :
    Continuous (symmetricLinearizedOp De Pe φ idx f) := by
  rw [show symmetricLinearizedOp De Pe φ idx f = fun ξ ↦
      alphaCoeff De idx φ * phaseLaplacianX f ξ + (betaCoeff Pe φ idx / (2 * Real.pi)) *
        (phaseDivX (fun η ↦ spaceDensity f η.1 • orientationVec η.2) ξ -
          spatialDiv (polarisation f) ξ.1) +
        (gammaCoeff φ idx / (2 * Real.pi)) * spatialDiv (spatialGrad (spaceDensity f)) ξ.1 +
        phaseLaplacianTheta f ξ from funext fun ξ ↦ by
    rw [symmetricLinearizedOp_apply, phaseDivX_symmetric_expand _ _ _ hf ξ]]
  have hf1 := hf.of_le one_le_two
  exact (((continuous_const.mul (continuous_phaseLaplacianX hf)).add
    (continuous_const.mul ((continuous_phaseDivX_spaceDensity_orientationVec hf1).sub
      ((continuous_spatialDiv_polarisation hf1).comp continuous_fst_phase)))).add
    (continuous_const.mul ((continuous_spatialDiv_spatialGrad_spaceDensity hf).comp
      continuous_fst_phase))).add (continuous_phaseLaplacianTheta hf)

/-- Continuity of `antisymmetricLinearizedOp Pe φ idx f` when `f` is `C¹`. -/
theorem continuous_antisymmetricLinearizedOp (Pe φ : ℝ) (idx : LocalModelIndex)
    {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f) :
    Continuous (antisymmetricLinearizedOp Pe φ idx f) := by
  have hnl := (continuous_phaseDivX_spaceDensity_orientationVec hf).add
    ((continuous_spatialDiv_polarisation hf).comp continuous_fst_phase)
  cases idx
  · exact (continuous_const.mul (continuous_advectionOp hf)).add (continuous_const.mul hnl)
  · exact continuous_const.mul (continuous_advectionOp hf)
  · exact (continuous_const.mul (continuous_advectionOp hf)).add (continuous_const.mul hnl)

/-- Exact decomposition `L_i = L_i^S + L_i^{AS}` on `C²` functions. -/
theorem linearizedOp_eq_symmetricLinearizedOp_add_antisymmetric (De : ℝ → ℝ) (Pe φ : ℝ)
    (idx : LocalModelIndex) {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f) (ξ : PhaseTorus) :
    linearizedOp De Pe φ idx f ξ =
      symmetricLinearizedOp De Pe φ idx f ξ + antisymmetricLinearizedOp Pe φ idx f ξ := by
  have hf1 := hf.of_le one_le_two; have hρ1 := cd_rho hf1; have hp := cd_pol hf1
  have hgradρ := cd_gradRho hf
  rw [linearizedOp_apply, symmetricLinearizedOp_apply, phaseDivX_symmetric_expand _ _ _ hf ξ]
  cases idx
  · have hf2 : phaseDivX (linearizedFlux Pe .model2 f) ξ = (Pe / (2 * Real.pi)) *
        phaseDivX (fun η ↦ spaceDensity f η.1 • orientationVec η.2) ξ := by
      rw [phaseDivX_eq_spatialDiv, show (fun z ↦ linearizedFlux Pe .model2 f (z, ξ.2)) =
          fun z ↦ (Pe / (2 * Real.pi)) • (spaceDensity f z • orientationVec ξ.2) from by
        ext z i; simp [linearizedFlux_model2]; ring, spatialDiv_smul,
        ← phaseDivX_eq_spatialDiv (fun η ↦ spaceDensity f η.1 • orientationVec η.2) ξ]
    simp only [alphaCoeff_model2, betaCoeff_model2, gammaCoeff_model2,
      antisymmetricLinearizedOp_model2, hf2]; ring
  · have hf3 : phaseDivX (linearizedFlux Pe .model3 f) ξ = (Pe / (2 * Real.pi)) *
          (phaseDivX (fun η ↦ spaceDensity f η.1 • orientationVec η.2) ξ -
            spatialDiv (polarisation f) ξ.1) +
          (3 / (2 * Real.pi)) * spatialDiv (spatialGrad (spaceDensity f)) ξ.1 := by
      rw [phaseDivX_eq_spatialDiv, show (fun z ↦ linearizedFlux Pe .model3 f (z, ξ.2)) =
          fun z ↦ (Pe / (2 * Real.pi)) • (spaceDensity f z • orientationVec ξ.2 +
            (-1 : ℝ) • polarisation f z) + (3 / (2 * Real.pi)) • spatialGrad (spaceDensity f) z
          from by ext z i; simp [linearizedFlux_model3]; ring,
        spatialDiv_add (fun i ↦ contDiff_torusLift_const_mul _ (contDiff_torusLift_add
          (contDiff_torusLift_mul_const hρ1 _) (contDiff_torusLift_const_mul (-1) (hp i))))
          (fun i ↦ contDiff_torusLift_const_mul _ (hgradρ i)), spatialDiv_smul, spatialDiv_smul,
        spatialDiv_add (fun _ ↦ contDiff_torusLift_mul_const hρ1 _)
          (fun i ↦ contDiff_torusLift_const_mul (-1) (hp i)), spatialDiv_smul,
        ← phaseDivX_eq_spatialDiv (fun η ↦ spaceDensity f η.1 • orientationVec η.2) ξ]; ring
    simp only [alphaCoeff_model3, betaCoeff_model3, gammaCoeff_model3,
      antisymmetricLinearizedOp_model3, hf3]; ring
  · have hf4 : phaseDivX (linearizedFlux Pe .model4 f) ξ = (Pe / (2 * Real.pi)) *
          phaseDivX (fun η ↦ spaceDensity f η.1 • orientationVec η.2) ξ +
          (1 / (2 * Real.pi)) * spatialDiv (spatialGrad (spaceDensity f)) ξ.1 := by
      rw [phaseDivX_eq_spatialDiv, show (fun z ↦ linearizedFlux Pe .model4 f (z, ξ.2)) =
          fun z ↦ (Pe / (2 * Real.pi)) • (spaceDensity f z • orientationVec ξ.2) +
            (1 / (2 * Real.pi)) • spatialGrad (spaceDensity f) z from by
        ext z i; simp [linearizedFlux_model4]; ring, spatialDiv_add (fun _ ↦
          contDiff_torusLift_const_mul _ (contDiff_torusLift_mul_const hρ1 _))
          (fun i ↦ contDiff_torusLift_const_mul _ (hgradρ i)), spatialDiv_smul, spatialDiv_smul,
        ← phaseDivX_eq_spatialDiv (fun η ↦ spaceDensity f η.1 • orientationVec η.2) ξ]
    simp only [alphaCoeff_model4, betaCoeff_model4, gammaCoeff_model4,
      antisymmetricLinearizedOp_model4, hf4]; ring

/-- Skew-symmetry of `antisymmetricLinearizedOp` in `L²(Υ)`:
`⟨L_i^{AS} f, h⟩ = -⟨f, L_i^{AS} h⟩`. -/
theorem phaseInner_antisymmetricLinearizedOp_skew (Pe φ : ℝ) (idx : LocalModelIndex)
    {f h : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f) (hh : IsSmoothPhase 1 h) :
    phaseInner (antisymmetricLinearizedOp Pe φ idx f) h =
      -phaseInner f (antisymmetricLinearizedOp Pe φ idx h) := by
  have hadv := phaseInner_advectionOp_skew hf hh
  have hm3 (g : PhaseTorus → ℝ) : (fun ξ ↦ -(1 - φ) * Pe * advectionOp g ξ) =
      fun ξ ↦ (-(1 - φ) * Pe) * advectionOp g ξ := funext fun _ ↦ by ring
  let nl (g : PhaseTorus → ℝ) (ξ : PhaseTorus) : ℝ :=
    phaseDivX (fun η ↦ spaceDensity g η.1 • orientationVec η.2) ξ +
      spatialDiv (polarisation g) ξ.1
  have hnlc (g : PhaseTorus → ℝ) (hg : IsSmoothPhase 1 g) : Continuous (nl g) :=
    (continuous_phaseDivX_spaceDensity_orientationVec hg).add
      ((continuous_spatialDiv_polarisation hg).comp continuous_fst_phase)
  have h1 := phaseInner_phaseDivX_spaceDensity_orientationVec hf hh
  have h2 := phaseInner_phaseDivX_spaceDensity_orientationVec hh hf
  rw [phaseInner_comm _ f, phaseInner_comm h _] at h2
  have hnl_skew : phaseInner (nl f) h = -phaseInner f (nl h) := by
    rw [phaseInner_add_left (f₂ := fun ξ ↦ spatialDiv (polarisation f) ξ.1)
        (continuous_phaseDivX_spaceDensity_orientationVec hf)
        ((continuous_spatialDiv_polarisation hf).comp continuous_fst_phase) hh.continuous,
      phaseInner_add_right (h₂ := fun ξ ↦ spatialDiv (polarisation h) ξ.1) hf.continuous
        (continuous_phaseDivX_spaceDensity_orientationVec hh)
        ((continuous_spatialDiv_polarisation hh).comp continuous_fst_phase)]; linarith
  have h24 : phaseInner (fun ξ ↦ -(1 - φ) * Pe * advectionOp f ξ +
        (φ * Pe / (4 * Real.pi)) * nl f ξ) h =
      -phaseInner f (fun ξ ↦ -(1 - φ) * Pe * advectionOp h ξ +
        (φ * Pe / (4 * Real.pi)) * nl h ξ) := by
    rw [phaseInner_add_left (f₁ := fun ξ ↦ -(1 - φ) * Pe * advectionOp f ξ) (f₂ := fun ξ ↦
          (φ * Pe / (4 * Real.pi)) * nl f ξ) (continuous_const.mul (continuous_advectionOp hf))
        (continuous_const.mul (hnlc f hf)) hh.continuous,
      phaseInner_add_right (h₁ := fun ξ ↦ -(1 - φ) * Pe * advectionOp h ξ) (h₂ := fun ξ ↦
          (φ * Pe / (4 * Real.pi)) * nl h ξ) hf.continuous
        (continuous_const.mul (continuous_advectionOp hh)) (continuous_const.mul (hnlc h hh)),
      hm3 f, hm3 h, phaseInner_const_mul_left, phaseInner_const_mul_left,
      phaseInner_const_mul_right, phaseInner_const_mul_right, hadv, hnl_skew]; ring
  cases idx
  · simpa only [antisymmetricLinearizedOp_def] using h24
  · simp only [antisymmetricLinearizedOp_def]
    rw [hm3 f, hm3 h, phaseInner_const_mul_left, phaseInner_const_mul_right, hadv]; ring
  · simpa only [antisymmetricLinearizedOp_def] using h24

/-- The quadratic form of `antisymmetricLinearizedOp` vanishes identically on `C¹` profiles. -/
theorem phaseInner_antisymmetricLinearizedOp_self_eq_zero (Pe φ : ℝ) (idx : LocalModelIndex)
    {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f) :
    phaseInner (antisymmetricLinearizedOp Pe φ idx f) f = 0 :=
  phaseInner_eq_zero_of_skewSymmetric (phaseInner_antisymmetricLinearizedOp_skew Pe φ idx hf hf)

/-- Reduction `⟨L_i f, f⟩_{L²(Υ)} = ⟨L_i^S f, f⟩_{L²(Υ)}` for every `C²` profile `f`. -/
theorem phaseInner_linearizedOp_eq_symmetricLinearizedOp (De : ℝ → ℝ) (Pe φ : ℝ)
    (idx : LocalModelIndex) {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f) :
    phaseInner (linearizedOp De Pe φ idx f) f =
      phaseInner (symmetricLinearizedOp De Pe φ idx f) f := by
  have hf1 := hf.of_le one_le_two
  exact phaseInner_add_antisymmetric
    (linearizedOp_eq_symmetricLinearizedOp_add_antisymmetric De Pe φ idx hf)
    (integrable_phase ((continuous_symmetricLinearizedOp De Pe φ idx hf).mul hf.continuous))
    (integrable_phase ((continuous_antisymmetricLinearizedOp Pe φ idx hf1).mul hf.continuous))
    (phaseInner_antisymmetricLinearizedOp_skew Pe φ idx hf1 hf1)

/-! ### Exact critical Péclet dispersion curves -/

/-- Critical symmetric dispersion curve `Pe_2(φ)` for Model 2 with `D_e(φ) = (1 - φ)²`. -/
def criticalPe2 (φ : ℝ) : ℝ := 2 * (1 - φ) * Real.sqrt (2 + 8 * Real.pi ^ 2 * (1 - φ) ^ 2) / φ
theorem criticalPe2_def : criticalPe2 = fun φ ↦
    2 * (1 - φ) * Real.sqrt (2 + 8 * Real.pi ^ 2 * (1 - φ) ^ 2) / φ := by rfl
@[simp, grind =] theorem criticalPe2_apply (φ : ℝ) :
    criticalPe2 φ = 2 * (1 - φ) * Real.sqrt (2 + 8 * Real.pi ^ 2 * (1 - φ) ^ 2) / φ := by rfl

/-- Critical symmetric dispersion curve `Pe_3(φ)` for Model 3. -/
def criticalPe3 (φ : ℝ) : ℝ :=
  Real.sqrt (2 * (1 + 2 * φ) * (1 + 4 * Real.pi ^ 2 * (1 - φ))) / φ
theorem criticalPe3_def : criticalPe3 = fun φ ↦
    Real.sqrt (2 * (1 + 2 * φ) * (1 + 4 * Real.pi ^ 2 * (1 - φ))) / φ := by rfl
@[simp, grind =] theorem criticalPe3_apply (φ : ℝ) :
    criticalPe3 φ = Real.sqrt (2 * (1 + 2 * φ) * (1 + 4 * Real.pi ^ 2 * (1 - φ))) / φ := by rfl

/-- Critical symmetric dispersion curve `Pe_4(φ)` for Model 4. -/
def criticalPe4 (φ : ℝ) : ℝ := 2 * Real.sqrt (2 + 8 * Real.pi ^ 2 * (1 - φ)) / φ
theorem criticalPe4_def :
    criticalPe4 = fun φ ↦ 2 * Real.sqrt (2 + 8 * Real.pi ^ 2 * (1 - φ)) / φ := by rfl
@[simp, grind =] theorem criticalPe4_apply (φ : ℝ) :
    criticalPe4 φ = 2 * Real.sqrt (2 + 8 * Real.pi ^ 2 * (1 - φ)) / φ := by rfl

/-- Unified critical symmetric dispersion curve `Pe_i(φ)` for Models 2–4. -/
def criticalPe : LocalModelIndex → ℝ → ℝ
  | .model2, φ => criticalPe2 φ | .model3, φ => criticalPe3 φ | .model4, φ => criticalPe4 φ
@[simp, grind =] theorem criticalPe_model2 (φ : ℝ) :
    criticalPe .model2 φ = criticalPe2 φ := by rfl
@[simp, grind =] theorem criticalPe_model3 (φ : ℝ) :
    criticalPe .model3 φ = criticalPe3 φ := by rfl
@[simp, grind =] theorem criticalPe_model4 (φ : ℝ) :
    criticalPe .model4 φ = criticalPe4 φ := by rfl

/-- Positivity of `criticalPe idx φ` on `φ ∈ (0, 1)`. -/
theorem criticalPe_pos (idx : LocalModelIndex) {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 1) :
    0 < criticalPe idx φ := by
  have h1φ : 0 < 1 - φ := by linarith [hφ.2]
  have h12φ : 0 < 1 + 2 * φ := by linarith [hφ.1]
  cases idx <;> simp only [criticalPe_model2, criticalPe_model3, criticalPe_model4,
    criticalPe2_apply, criticalPe3_apply, criticalPe4_apply]
  · exact div_pos (mul_pos (mul_pos two_pos h1φ) (Real.sqrt_pos.mpr (by positivity))) hφ.1
  · exact div_pos (Real.sqrt_pos.mpr (by positivity)) hφ.1
  · exact div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity))) hφ.1

private lemma cmp_criticalPe_iff (idx : LocalModelIndex) {Pe φ : ℝ} (hPe : 0 ≤ Pe)
    (hφ : φ ∈ Ioo (0 : ℝ) 1) :
    (Pe < criticalPe idx φ ↔ betaCoeff Pe φ idx ^ 2 < 2 * (alphaCoeff canonicalDe idx φ +
        gammaCoeff φ idx) * (1 + 4 * Real.pi ^ 2 * alphaCoeff canonicalDe idx φ)) ∧
    (criticalPe idx φ < Pe ↔ 2 * (alphaCoeff canonicalDe idx φ + gammaCoeff φ idx) *
        (1 + 4 * Real.pi ^ 2 * alphaCoeff canonicalDe idx φ) < betaCoeff Pe φ idx ^ 2) := by
  have h1φ : 0 < 1 - φ := by linarith [hφ.2]
  have h12φ : 0 < 1 + 2 * φ := by linarith [hφ.1]
  have hφne := hφ.1.ne'; have hcpos := (criticalPe_pos idx hφ).le
  have hmul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a < b ↔ (φ * a) ^ 2 < (φ * b) ^ 2 :=
    ⟨fun h ↦ (sq_lt_sq₀ (mul_nonneg hφ.1.le ha) (mul_nonneg hφ.1.le hb)).mpr
        (mul_lt_mul_of_pos_left h hφ.1), fun h ↦ lt_of_mul_lt_mul_left
        ((sq_lt_sq₀ (mul_nonneg hφ.1.le ha) (mul_nonneg hφ.1.le hb)).mp h) hφ.1.le⟩
  rw [hmul hPe hcpos, hmul hcpos hPe]
  cases idx
  · rw [show (φ * criticalPe .model2 φ) ^ 2 = 4 * (2 * (alphaCoeff canonicalDe .model2 φ +
        gammaCoeff φ .model2) * (1 + 4 * Real.pi ^ 2 * alphaCoeff canonicalDe .model2 φ)) from by
      simp only [criticalPe_model2, criticalPe2_apply, alphaCoeff_model2, canonicalDe_apply,
        gammaCoeff_model2, add_zero]
      rw [mul_div_cancel₀ _ hφne, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring,
      betaCoeff_model2]; constructor <;> (constructor <;> intro h <;> linarith)
  · rw [show (φ * criticalPe .model3 φ) ^ 2 = 2 * (alphaCoeff canonicalDe .model3 φ +
        gammaCoeff φ .model3) * (1 + 4 * Real.pi ^ 2 * alphaCoeff canonicalDe .model3 φ) from by
      simp only [criticalPe_model3, criticalPe3_apply, alphaCoeff_model3, gammaCoeff_model3]
      rw [mul_div_cancel₀ _ hφne, Real.sq_sqrt (by positivity)]; ring, betaCoeff_model3]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · rw [show (φ * criticalPe .model4 φ) ^ 2 = 4 * (2 * (alphaCoeff canonicalDe .model4 φ +
        gammaCoeff φ .model4) * (1 + 4 * Real.pi ^ 2 * alphaCoeff canonicalDe .model4 φ)) from by
      simp only [criticalPe_model4, criticalPe4_apply, alphaCoeff_model4, gammaCoeff_model4]
      rw [mul_div_cancel₀ _ hφne, mul_pow, Real.sq_sqrt (by positivity)]; ring, betaCoeff_model4]
    constructor <;> (constructor <;> intro h <;> linarith)

/-- Subcritical equivalence `Pe < criticalPe idx φ ↔ β_i² < 2(α_i + γ_i)(1 + 4π² α_i)`. -/
theorem lt_criticalPe_iff (idx : LocalModelIndex) {Pe φ : ℝ} (hPe : 0 ≤ Pe)
    (hφ : φ ∈ Ioo (0 : ℝ) 1) : Pe < criticalPe idx φ ↔ betaCoeff Pe φ idx ^ 2 <
      2 * (alphaCoeff canonicalDe idx φ + gammaCoeff φ idx) *
        (1 + 4 * Real.pi ^ 2 * alphaCoeff canonicalDe idx φ) := (cmp_criticalPe_iff idx hPe hφ).1

/-- Supercritical equivalence `criticalPe idx φ < Pe ↔ 2(α_i + γ_i)(1 + 4π² α_i) < β_i²`. -/
theorem criticalPe_lt_iff (idx : LocalModelIndex) {Pe φ : ℝ} (hPe : 0 ≤ Pe)
    (hφ : φ ∈ Ioo (0 : ℝ) 1) : criticalPe idx φ < Pe ↔
      2 * (alphaCoeff canonicalDe idx φ + gammaCoeff φ idx) *
        (1 + 4 * Real.pi ^ 2 * alphaCoeff canonicalDe idx φ) < betaCoeff Pe φ idx ^ 2 :=
  (cmp_criticalPe_iff idx hPe hφ).2

/-- Supercritical Péclet `criticalPe idx φ < Pe` implies `2(α_i + γ_i)(1 + 4π² α_i) < β_i²`. -/
theorem disc_gt_of_criticalPe_lt (idx : LocalModelIndex) {Pe φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 1)
    (hgt : criticalPe idx φ < Pe) : 2 * (alphaCoeff canonicalDe idx φ + gammaCoeff φ idx) *
      (1 + 4 * Real.pi ^ 2 * alphaCoeff canonicalDe idx φ) < betaCoeff Pe φ idx ^ 2 :=
  (criticalPe_lt_iff idx (le_trans (criticalPe_pos idx hφ).le hgt.le) hφ).mp hgt

/-! ### Exact smooth unstable eigenmodes above `criticalPe` (`§3.2.1`) -/

/-- Auxiliary eigenvalue `Λ` solving `2 Λ (1 + Λ) = -4π² (2 (1 + Λ) γ_i - β_i²)`. -/
def symEigenmodeLambda (Pe φ : ℝ) (idx : LocalModelIndex) : ℝ :=
  (-(1 + 4 * Real.pi ^ 2 * gammaCoeff φ idx) + Real.sqrt ((1 - 4 * Real.pi ^ 2 *
    gammaCoeff φ idx) ^ 2 + 8 * Real.pi ^ 2 * betaCoeff Pe φ idx ^ 2)) / 2
theorem symEigenmodeLambda_def (Pe φ : ℝ) (idx : LocalModelIndex) :
    symEigenmodeLambda Pe φ idx = (-(1 + 4 * Real.pi ^ 2 * gammaCoeff φ idx) +
      Real.sqrt ((1 - 4 * Real.pi ^ 2 * gammaCoeff φ idx) ^ 2 +
        8 * Real.pi ^ 2 * betaCoeff Pe φ idx ^ 2)) / 2 := by rfl
@[simp, grind =] theorem symEigenmodeLambda_apply (Pe φ : ℝ) (idx : LocalModelIndex) :
    symEigenmodeLambda Pe φ idx = (-(1 + 4 * Real.pi ^ 2 * gammaCoeff φ idx) +
      Real.sqrt ((1 - 4 * Real.pi ^ 2 * gammaCoeff φ idx) ^ 2 +
        8 * Real.pi ^ 2 * betaCoeff Pe φ idx ^ 2)) / 2 := by rfl

/-- Full symmetric growth eigenvalue `λ = Λ - 4π² α_i` of `symmetricLinearizedOp`. -/
def symEigenmodeRate (De : ℝ → ℝ) (Pe φ : ℝ) (idx : LocalModelIndex) : ℝ :=
  symEigenmodeLambda Pe φ idx - 4 * Real.pi ^ 2 * alphaCoeff De idx φ
theorem symEigenmodeRate_def (De : ℝ → ℝ) (Pe φ : ℝ) (idx : LocalModelIndex) :
    symEigenmodeRate De Pe φ idx =
      symEigenmodeLambda Pe φ idx - 4 * Real.pi ^ 2 * alphaCoeff De idx φ := by rfl
@[simp, grind =] theorem symEigenmodeRate_apply (De : ℝ → ℝ) (Pe φ : ℝ) (idx : LocalModelIndex) :
    symEigenmodeRate De Pe φ idx =
      symEigenmodeLambda Pe φ idx - 4 * Real.pi ^ 2 * alphaCoeff De idx φ := by rfl

private lemma symEigenmodeLambda_sq_identity (Pe φ : ℝ) (idx : LocalModelIndex) :
    2 * Real.pi ^ 2 * betaCoeff Pe φ idx ^ 2 - 4 * Real.pi ^ 2 * gammaCoeff φ idx *
      (1 + symEigenmodeLambda Pe φ idx) =
      symEigenmodeLambda Pe φ idx * (1 + symEigenmodeLambda Pe φ idx) := by
  set Λ := symEigenmodeLambda Pe φ idx
  set D := (1 - 4 * Real.pi ^ 2 * gammaCoeff φ idx) ^ 2 + 8 * Real.pi ^ 2 * betaCoeff Pe φ idx ^ 2
  have hsq : (2 * Λ + (1 + 4 * Real.pi ^ 2 * gammaCoeff φ idx)) ^ 2 = D := by
    rw [show 2 * Λ + (1 + 4 * Real.pi ^ 2 * gammaCoeff φ idx) = Real.sqrt D from by
      dsimp only [Λ, symEigenmodeLambda, D]; ring, Real.sq_sqrt (by dsimp only [D]; positivity)]
  dsimp only [D] at hsq; linarith

/-- Positivity of `symEigenmodeRate canonicalDe Pe φ idx` when `φ ∈ (0, 1)` and
`Pe > criticalPe idx φ`. -/
theorem symEigenmodeRate_pos_of_criticalPe_lt (idx : LocalModelIndex) {Pe φ : ℝ}
    (hφ : φ ∈ Ioo (0 : ℝ) 1) (hgt : criticalPe idx φ < Pe) :
    0 < symEigenmodeRate canonicalDe Pe φ idx ∧ 0 < 1 + symEigenmodeLambda Pe φ idx := by
  set α := alphaCoeff canonicalDe idx φ; set β := betaCoeff Pe φ idx; set γ := gammaCoeff φ idx
  set D := (1 - 4 * Real.pi ^ 2 * γ) ^ 2 + 8 * Real.pi ^ 2 * β ^ 2
  have hdisc := disc_gt_of_criticalPe_lt idx hφ hgt
  have hdiff : (1 + 4 * Real.pi ^ 2 * γ + 8 * Real.pi ^ 2 * α) ^ 2 < D := by
    have : D - (1 + 4 * Real.pi ^ 2 * γ + 8 * Real.pi ^ 2 * α) ^ 2 =
        8 * Real.pi ^ 2 * (β ^ 2 - 2 * (α + γ) * (1 + 4 * Real.pi ^ 2 * α)) := by
      dsimp only [D]; ring
    nlinarith [show 0 < 8 * Real.pi ^ 2 by positivity]
  have hlt_sqrt := Real.lt_sqrt_of_sq_lt hdiff
  have hrate : 0 < symEigenmodeRate canonicalDe Pe φ idx := by
    rw [symEigenmodeRate_apply, symEigenmodeLambda_apply]
    change 0 < (-(1 + 4 * Real.pi ^ 2 * γ) + Real.sqrt D) / 2 - 4 * Real.pi ^ 2 * α; linarith
  have hα_nn : 0 ≤ α := by
    cases idx <;> simp only [α, alphaCoeff_model2, alphaCoeff_model3, alphaCoeff_model4,
      canonicalDe_apply]
    exacts [sq_nonneg _, by linarith [hφ.2], by linarith [hφ.2]]
  rw [symEigenmodeRate_apply] at hrate
  exact ⟨hrate, by nlinarith [show 0 ≤ 4 * Real.pi ^ 2 * α by positivity]⟩

/-- First spatial cosine harmonic `a(x) = cos(2π x₀)` on `SpatialTorus = (ℝ / ℤ)²`. -/
def symFirstMode (x : SpatialTorus) : ℝ := (AddCircle.toCircle (x 0) : ℂ).re
theorem symFirstMode_def :
    symFirstMode = fun x : SpatialTorus ↦ (AddCircle.toCircle (x 0) : ℂ).re := by rfl
@[simp, grind =] theorem symFirstMode_apply (x : SpatialTorus) :
    symFirstMode x = (AddCircle.toCircle (x 0) : ℂ).re := by rfl

/-- Periodic lift of `symFirstMode` equals `y ↦ cos(2π y₀)`. -/
theorem torusLift_symFirstMode (y : Fin 2 → ℝ) :
    torusLift symFirstMode y = Real.cos (2 * Real.pi * y 0) := by
  rw [torusLift_apply, symFirstMode_apply]
  have h := fourier_coe_apply (T := (1 : ℝ)) (n := (1 : ℤ)) (x := y 0); rw [fourier_one] at h
  rw [show (AddCircle.toCircle (y 0 : UnitAddCircle) : ℂ) =
      Complex.exp ((2 * Real.pi * y 0 : ℝ) * Complex.I) by rw [h]; congr 1; push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- `C^∞` spatial regularity of `symFirstMode`. -/
theorem isSmoothSpatial_symFirstMode (n : WithTop ℕ∞) : IsSmoothSpatial n symFirstMode := by
  rw [isSmoothSpatial_iff, show torusLift symFirstMode = fun y : Fin 2 → ℝ ↦
      Real.cos (2 * Real.pi * y 0) from funext torusLift_symFirstMode]
  exact Real.contDiff_cos.comp
    (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)))

private lemma hasDerivAt_cos_two_pi (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s))
      (-(2 * Real.pi) * Real.sin (2 * Real.pi * r)) r :=
  ((Real.hasDerivAt_cos _).comp r
    (by simpa using (hasDerivAt_id r).const_mul (2 * Real.pi))).congr_deriv (by ring)
private lemma hasDerivAt_sin_two_pi (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
      (2 * Real.pi * Real.cos (2 * Real.pi * r)) r :=
  ((Real.hasDerivAt_sin _).comp r
    (by simpa using (hasDerivAt_id r).const_mul (2 * Real.pi))).congr_deriv (by ring)
private lemma torusPartDeriv_symFirstMode_zero (y : Fin 2 → ℝ) :
    torusPartDeriv symFirstMode 0 (fun j ↦ (y j : UnitAddCircle)) =
      -(2 * Real.pi) * Real.sin (2 * Real.pi * y 0) := by
  rw [torusPartDeriv_coe, show (fun r : ℝ ↦ torusLift symFirstMode (Function.update y 0 r)) =
      fun r ↦ Real.cos (2 * Real.pi * r) from funext fun r ↦ by
    rw [torusLift_symFirstMode, Function.update_self]]
  exact (hasDerivAt_cos_two_pi (y 0)).deriv
private lemma torusPartDeriv_symFirstMode_one (x : SpatialTorus) :
    torusPartDeriv symFirstMode 1 x = 0 := by
  obtain ⟨y, rfl⟩ := surjective_coe x
  rw [torusPartDeriv_coe, show (fun r : ℝ ↦ torusLift symFirstMode (Function.update y 1 r)) =
      fun _ ↦ Real.cos (2 * Real.pi * y 0) from funext fun r ↦ by
    rw [torusLift_symFirstMode, Function.update_of_ne (by decide)], deriv_const]
private lemma torusPartDeriv_torusPartDeriv_symFirstMode_zero (x : SpatialTorus) :
    torusPartDeriv (torusPartDeriv symFirstMode 0) 0 x = -(4 * Real.pi ^ 2) * symFirstMode x := by
  obtain ⟨y, rfl⟩ := surjective_coe x
  rw [torusPartDeriv_coe, show (fun r : ℝ ↦ torusLift (torusPartDeriv symFirstMode 0)
      (Function.update y 0 r)) = fun r ↦ -(2 * Real.pi) * Real.sin (2 * Real.pi * r) from
    funext fun r ↦ by rw [torusLift_apply, torusPartDeriv_symFirstMode_zero, Function.update_self],
    ((hasDerivAt_sin_two_pi (y 0)).const_mul (-(2 * Real.pi))).deriv,
    ← torusLift_symFirstMode y, torusLift_apply]; ring

/-- Spatial Laplacian eigenvalue identity `Δ_x a = -4π² a` for `a = symFirstMode`. -/
theorem spatialLaplacian_symFirstMode (x : SpatialTorus) :
    spatialLaplacian symFirstMode x = -(4 * Real.pi ^ 2) * symFirstMode x := by
  rw [spatialLaplacian_apply, Fin.sum_univ_two, torusPartDeriv_torusPartDeriv_symFirstMode_zero,
    show torusPartDeriv symFirstMode 1 = fun _ ↦ (0 : ℝ) from
      funext torusPartDeriv_symFirstMode_one, torusPartDeriv_const, add_zero]

/-- Smooth ansatz `f_hat(x, θ) = a(x) + ⟨b(x), e(θ)⟩` for eigenmodes of `L_i^S`. -/
def symEigenmode (a : SpatialTorus → ℝ) (b : SpatialTorus → Vec2) (ξ : PhaseTorus) : ℝ :=
  a ξ.1 + ⟪b ξ.1, orientationVec ξ.2⟫
theorem symEigenmode_def (a : SpatialTorus → ℝ) (b : SpatialTorus → Vec2) :
    symEigenmode a b = fun ξ ↦ a ξ.1 + ⟪b ξ.1, orientationVec ξ.2⟫ := by rfl
@[simp, grind =] theorem symEigenmode_apply (a : SpatialTorus → ℝ) (b : SpatialTorus → Vec2)
    (ξ : PhaseTorus) : symEigenmode a b ξ = a ξ.1 + ⟪b ξ.1, orientationVec ξ.2⟫ := by rfl

/-- Concrete unstable eigenmode `f_hat(x, θ) = a(x) + (β_i / (1 + Λ)) ⟨∇a(x), e(θ)⟩`. -/
def symUnstableMode (Pe φ : ℝ) (idx : LocalModelIndex) (ξ : PhaseTorus) : ℝ :=
  symEigenmode symFirstMode (fun x ↦
    (betaCoeff Pe φ idx / (1 + symEigenmodeLambda Pe φ idx)) • spatialGrad symFirstMode x) ξ
theorem symUnstableMode_def (Pe φ : ℝ) (idx : LocalModelIndex) :
    symUnstableMode Pe φ idx = fun ξ ↦ symEigenmode symFirstMode (fun x ↦
      (betaCoeff Pe φ idx / (1 + symEigenmodeLambda Pe φ idx)) • spatialGrad symFirstMode x) ξ :=
  by rfl
@[simp, grind =]
theorem symUnstableMode_apply (Pe φ : ℝ) (idx : LocalModelIndex) (ξ : PhaseTorus) :
    symUnstableMode Pe φ idx ξ = symFirstMode ξ.1 + ⟪(betaCoeff Pe φ idx /
      (1 + symEigenmodeLambda Pe φ idx)) • spatialGrad symFirstMode ξ.1, orientationVec ξ.2⟫ :=
  by rfl

/-- `C^∞` phase-space smoothness of `symUnstableMode Pe φ idx`. -/
theorem isSmoothPhase_symUnstableMode (Pe φ : ℝ) (idx : LocalModelIndex) :
    IsSmoothPhase ⊤ (symUnstableMode Pe φ idx) := by
  set c := betaCoeff Pe φ idx / (1 + symEigenmodeLambda Pe φ idx)
  have hga (j : Fin 2) :
      IsSmoothPhase ⊤ fun ξ : PhaseTorus ↦ (spatialGrad symFirstMode ξ.1).ofLp j := by
    rw [show (fun ξ : PhaseTorus ↦ (spatialGrad symFirstMode ξ.1).ofLp j) =
      fun ξ ↦ torusPartDeriv symFirstMode j ξ.1 from funext fun ξ ↦ spatialGrad_apply_coord _ _ j]
    exact isSmoothPhase_of_spatial (isSmoothSpatial_torusPartDeriv ⊤
      (isSmoothSpatial_symFirstMode ⊤) le_rfl j)
  rw [show symUnstableMode Pe φ idx = fun ξ ↦ symFirstMode ξ.1 +
      c * ((spatialGrad symFirstMode ξ.1).ofLp 0 * (orientationVec ξ.2).ofLp 0 +
        (spatialGrad symFirstMode ξ.1).ofLp 1 * (orientationVec ξ.2).ofLp 1) from by
    ext ξ; rw [symUnstableMode_apply, inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, RCLike.conj_to_real]; ring]
  exact (isSmoothPhase_of_spatial (isSmoothSpatial_symFirstMode ⊤)).add
    ((((hga 0).mul (isSmoothPhase_orientationVec_coord ⊤ 0)).add
      ((hga 1).mul (isSmoothPhase_orientationVec_coord ⊤ 1))).const_mul c)

private lemma spaceDensity_symEigenmode (a : SpatialTorus → ℝ) (b : SpatialTorus → Vec2)
    (x : SpatialTorus) : spaceDensity (symEigenmode a b) x = 2 * Real.pi * a x := by
  have hi (k : Fin 2) :
      Integrable (fun θ : AngleCircle ↦ (b x).ofLp k * (orientationVec θ).ofLp k) :=
    integrable_angle ((continuous_orientationVec_coord k).const_mul _)
  rw [spaceDensity_apply, show (fun θ : AngleCircle ↦ symEigenmode a b (x, θ)) = fun θ ↦ a x +
      ((b x).ofLp 0 * (orientationVec θ).ofLp 0 + (b x).ofLp 1 * (orientationVec θ).ofLp 1) from
    funext fun θ ↦ by rw [symEigenmode_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp; ring,
    integral_add (f := fun _ ↦ a x) (g := fun θ ↦ (b x).ofLp 0 * (orientationVec θ).ofLp 0 +
      (b x).ofLp 1 * (orientationVec θ).ofLp 1) (integrable_const _) ((hi 0).add (hi 1)),
    integral_add (hi 0) (hi 1), integral_const, volume_real_angleCircle_univ, smul_eq_mul,
    integral_const_mul, integral_const_mul, integral_orientationVec_coord 0,
    integral_orientationVec_coord 1]; ring
private lemma polarisation_symEigenmode (a : SpatialTorus → ℝ) (b : SpatialTorus → Vec2)
    (x : SpatialTorus) : polarisation (symEigenmode a b) x = Real.pi • b x := by
  ext j
  have hi (k : Fin 2) : Integrable (fun θ : AngleCircle ↦
      (b x).ofLp k * ((orientationVec θ).ofLp k * (orientationVec θ).ofLp j)) :=
    integrable_angle (((continuous_orientationVec_coord k).mul
      (continuous_orientationVec_coord j)).const_mul _)
  rw [polarisation_apply_coord, PiLp.smul_apply, smul_eq_mul,
    show (fun θ : AngleCircle ↦ symEigenmode a b (x, θ) * (orientationVec θ).ofLp j) = fun θ ↦
        a x * (orientationVec θ).ofLp j + ((b x).ofLp 0 * ((orientationVec θ).ofLp 0 *
          (orientationVec θ).ofLp j) + (b x).ofLp 1 * ((orientationVec θ).ofLp 1 *
          (orientationVec θ).ofLp j)) from funext fun θ ↦ by
      rw [symEigenmode_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp; ring,
    integral_add (f := fun θ ↦ a x * (orientationVec θ).ofLp j) (g := fun θ ↦
        (b x).ofLp 0 * ((orientationVec θ).ofLp 0 * (orientationVec θ).ofLp j) +
          (b x).ofLp 1 * ((orientationVec θ).ofLp 1 * (orientationVec θ).ofLp j))
      (integrable_angle ((continuous_orientationVec_coord j).const_mul _)) ((hi 0).add (hi 1)),
    integral_add (hi 0) (hi 1), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_orientationVec_coord j, integral_orientationVec_mul 0 j,
    integral_orientationVec_mul 1 j]; fin_cases j <;> simp <;> ring

/-- The unstable eigenmode `symUnstableMode Pe φ idx` has zero mean over `PhaseTorus`. -/
theorem integral_symUnstableMode_eq_zero (Pe φ : ℝ) (idx : LocalModelIndex) :
    (∫ ξ : PhaseTorus, symUnstableMode Pe φ idx ξ) = 0 := by
  rw [← integral_spaceDensity_eq (isSmoothPhase_symUnstableMode Pe φ idx).continuous]
  simp_rw [symUnstableMode_def, spaceDensity_symEigenmode, integral_const_mul]
  have hz := integral_torusPartDeriv_eq_zero ((isSmoothSpatial_iff 1 _).mp
    (isSmoothSpatial_torusPartDeriv 1 ((isSmoothSpatial_symFirstMode ⊤).of_le le_top) le_rfl 0)) 0
  simp_rw [torusPartDeriv_torusPartDeriv_symFirstMode_zero, integral_const_mul] at hz
  rw [(mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr (by positivity)), mul_zero]

/-- Strict positivity of `phaseL2Sq (symUnstableMode Pe φ idx)` (the eigenmode is nonzero). -/
theorem phaseL2Sq_symUnstableMode_pos (Pe φ : ℝ) (idx : LocalModelIndex) :
    0 < phaseL2Sq (symUnstableMode Pe φ idx) := by
  have hc : Continuous fun ξ : PhaseTorus ↦ symUnstableMode Pe φ idx ξ ^ 2 :=
    (isSmoothPhase_symUnstableMode Pe φ idx).continuous.pow 2
  have hz : (0 : SpatialTorus) = fun j ↦ (((0 : Fin 2 → ℝ) j) : UnitAddCircle) := by ext j; simp
  have hg0 : spatialGrad symFirstMode (0 : SpatialTorus) = 0 := by
    ext i; rw [spatialGrad_apply_coord]; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hz, torusPartDeriv_symFirstMode_zero]; simp
    · exact torusPartDeriv_symFirstMode_one 0
  have hval : symUnstableMode Pe φ idx (0, (0 : AngleCircle)) = 1 := by
    rw [symUnstableMode_apply, hg0, smul_zero, inner_zero_left, add_zero, hz,
      ← torusLift_apply symFirstMode 0, torusLift_symFirstMode]; simp
  rw [phaseL2Sq_apply]
  exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (.of_compactSpace _)
    (fun _ ↦ sq_nonneg _) (by rw [hval]; norm_num)

private lemma phaseLaplacianX_symUnstableMode (Pe φ : ℝ) (idx : LocalModelIndex) (ξ : PhaseTorus) :
    phaseLaplacianX (symUnstableMode Pe φ idx) ξ =
      -(4 * Real.pi ^ 2) * symUnstableMode Pe φ idx ξ := by
  rcases ξ with ⟨x, θ⟩; set f_hat := symUnstableMode Pe φ idx
  set B : ℝ := -(2 * Real.pi * (betaCoeff Pe φ idx / (1 + symEigenmodeLambda Pe φ idx)) *
    (orientationVec θ).ofLp 0)
  have hlift (y : Fin 2 → ℝ) : torusLift (fun z ↦ f_hat (z, θ)) y =
      Real.cos (2 * Real.pi * y 0) + B * Real.sin (2 * Real.pi * y 0) := by
    rw [torusLift_apply]; simp only [f_hat, symUnstableMode_apply, inner_smul_left,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real,
      spatialGrad_apply_coord, torusPartDeriv_symFirstMode_zero, torusPartDeriv_symFirstMode_one]
    rw [← torusLift_apply symFirstMode y, torusLift_symFirstMode]; dsimp only [B]; ring
  have hd0 (y : Fin 2 → ℝ) : torusPartDeriv (fun z ↦ f_hat (z, θ)) 0
      (fun j ↦ (y j : UnitAddCircle)) = -(2 * Real.pi) * Real.sin (2 * Real.pi * y 0) +
        (2 * Real.pi * B) * Real.cos (2 * Real.pi * y 0) := by
    have hd : HasDerivAt (fun r ↦ Real.cos (2 * Real.pi * r) + B * Real.sin (2 * Real.pi * r))
        (-(2 * Real.pi) * Real.sin (2 * Real.pi * y 0) +
          B * (2 * Real.pi * Real.cos (2 * Real.pi * y 0))) (y 0) :=
      (hasDerivAt_cos_two_pi (y 0)).add ((hasDerivAt_sin_two_pi (y 0)).const_mul B)
    rw [torusPartDeriv_coe, show (fun r : ℝ ↦ torusLift (fun z ↦ f_hat (z, θ))
        (Function.update y 0 r)) = fun r ↦ Real.cos (2 * Real.pi * r) +
        B * Real.sin (2 * Real.pi * r) from funext fun r ↦ by rw [hlift, Function.update_self],
      hd.deriv]; ring
  have hd1 (z : SpatialTorus) : torusPartDeriv (fun w ↦ f_hat (w, θ)) 1 z = 0 := by
    obtain ⟨y, rfl⟩ := surjective_coe z
    rw [torusPartDeriv_coe, show (fun r : ℝ ↦ torusLift (fun w ↦ f_hat (w, θ))
        (Function.update y 1 r)) = fun _ ↦ Real.cos (2 * Real.pi * y 0) +
        B * Real.sin (2 * Real.pi * y 0) from funext fun r ↦ by
      rw [hlift, Function.update_of_ne (by decide)], deriv_const]
  obtain ⟨y, rfl⟩ := surjective_coe x
  have hd2 : HasDerivAt (fun r ↦ -(2 * Real.pi) * Real.sin (2 * Real.pi * r) +
      (2 * Real.pi * B) * Real.cos (2 * Real.pi * r)) (-(2 * Real.pi) * (2 * Real.pi *
        Real.cos (2 * Real.pi * y 0)) + 2 * Real.pi * B * (-(2 * Real.pi) *
        Real.sin (2 * Real.pi * y 0))) (y 0) :=
    ((hasDerivAt_sin_two_pi (y 0)).const_mul (-(2 * Real.pi))).add
      ((hasDerivAt_cos_two_pi (y 0)).const_mul (2 * Real.pi * B))
  rw [phaseLaplacianX_apply, Fin.sum_univ_two, show torusPartDeriv (fun z ↦ f_hat (z, θ)) 1 =
      fun _ ↦ (0 : ℝ) from funext hd1, torusPartDeriv_const, add_zero, torusPartDeriv_coe,
    show (fun r : ℝ ↦ torusLift (torusPartDeriv (fun z ↦ f_hat (z, θ)) 0)
        (Function.update y 0 r)) = fun r ↦ -(2 * Real.pi) * Real.sin (2 * Real.pi * r) +
        (2 * Real.pi * B) * Real.cos (2 * Real.pi * r) from funext fun r ↦ by
      rw [torusLift_apply, hd0, Function.update_self], hd2.deriv,
    ← torusLift_apply (fun z ↦ f_hat (z, θ)) y, hlift y]; ring

private lemma phaseLaplacianTheta_symUnstableMode (Pe φ : ℝ) (idx : LocalModelIndex)
    (ξ : PhaseTorus) : phaseLaplacianTheta (symUnstableMode Pe φ idx) ξ =
      -((betaCoeff Pe φ idx / (1 + symEigenmodeLambda Pe φ idx)) *
        ⟪spatialGrad symFirstMode ξ.1, orientationVec ξ.2⟫) := by
  rcases ξ with ⟨x, θ⟩; set c := betaCoeff Pe φ idx / (1 + symEigenmodeLambda Pe φ idx)
  set f_hat := symUnstableMode Pe φ idx
  set b₀ := c * (spatialGrad symFirstMode x).ofLp 0
  set b₁ := c * (spatialGrad symFirstMode x).ofLp 1
  have hval (r : ℝ) : f_hat (x, (r : AngleCircle)) =
      symFirstMode x + (b₀ * Real.cos r + b₁ * Real.sin r) := by
    simp only [f_hat, symUnstableMode_apply, inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, RCLike.conj_to_real, orientationVec_coe_zero, orientationVec_coe_one]
    dsimp only [b₀, b₁, c]; ring
  have hd1 (ψ : AngleCircle) : addCircleDeriv (fun φ ↦ f_hat (x, φ)) ψ =
      -b₀ * (orientationVec ψ).ofLp 1 + b₁ * (orientationVec ψ).ofLp 0 := by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective ψ
    have hd : HasDerivAt (fun s ↦ symFirstMode x + (b₀ * Real.cos s + b₁ * Real.sin s))
        (b₀ * -Real.sin r + b₁ * Real.cos r) r :=
      (((Real.hasDerivAt_cos r).const_mul b₀).add
        ((Real.hasDerivAt_sin r).const_mul b₁)).const_add (symFirstMode x)
    rw [addCircleDeriv_coe, show (fun s : ℝ ↦ f_hat (x, (s : AngleCircle))) =
        fun s ↦ symFirstMode x + (b₀ * Real.cos s + b₁ * Real.sin s) from funext hval,
      orientationVec_coe_one, orientationVec_coe_zero, hd.deriv]; ring
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hd2 : HasDerivAt (fun r ↦ -b₀ * Real.sin r + b₁ * Real.cos r)
      (-b₀ * Real.cos s + b₁ * -Real.sin s) s :=
    ((Real.hasDerivAt_sin s).const_mul (-b₀)).add ((Real.hasDerivAt_cos s).const_mul b₁)
  rw [phaseLaplacianTheta_apply, addCircleDeriv_coe, show (fun r : ℝ ↦ addCircleDeriv
      (fun φ ↦ f_hat (x, φ)) (r : AngleCircle)) = fun r ↦ -b₀ * Real.sin r + b₁ * Real.cos r
      from funext fun r ↦ by rw [hd1, orientationVec_coe_one, orientationVec_coe_zero],
    hd2.deriv, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, orientationVec_coe_zero,
    orientationVec_coe_one]; dsimp only [b₀, b₁, c]; ring

/-- Exact eigenvalue equation `L_i^S f_hat = λ f_hat` for `symUnstableMode` with
`λ = symEigenmodeRate canonicalDe Pe φ idx > 0` for `φ ∈ (0, 1)`, `Pe > criticalPe idx φ`. -/
theorem symmetricLinearizedOp_symUnstableMode (idx : LocalModelIndex) {Pe φ : ℝ}
    (hφ : φ ∈ Ioo (0 : ℝ) 1) (hgt : criticalPe idx φ < Pe) (ξ : PhaseTorus) :
    symmetricLinearizedOp canonicalDe Pe φ idx (symUnstableMode Pe φ idx) ξ =
      symEigenmodeRate canonicalDe Pe φ idx * symUnstableMode Pe φ idx ξ := by
  rcases ξ with ⟨x, θ⟩
  set Λ := symEigenmodeLambda Pe φ idx; set α := alphaCoeff canonicalDe idx φ
  set β := betaCoeff Pe φ idx; set γ := gammaCoeff φ idx; set c := β / (1 + Λ)
  set f_hat := symUnstableMode Pe φ idx
  have h1Λ_ne : 1 + Λ ≠ 0 := (symEigenmodeRate_pos_of_criticalPe_lt idx hφ hgt).2.ne'
  have hρ : spaceDensity f_hat = fun z ↦ 2 * Real.pi * symFirstMode z := funext fun z ↦ by
    dsimp only [f_hat]; rw [symUnstableMode_def, spaceDensity_symEigenmode]
  have hp : polarisation f_hat = fun z ↦ (Real.pi * c) • spatialGrad symFirstMode z := by
    ext z j; simp only [f_hat, symUnstableMode_def, polarisation_symEigenmode,
      PiLp.smul_apply, smul_eq_mul, c]; ring
  have hadvρ : phaseDivX (fun η ↦ spaceDensity f_hat η.1 • orientationVec η.2) (x, θ) =
      2 * Real.pi * ⟪spatialGrad symFirstMode x, orientationVec θ⟫ := by
    rw [phaseDivX_spatial_smul_orientationVec, hρ, PiLp.inner_apply, PiLp.inner_apply,
      Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [spatialGrad_apply_coord, RCLike.inner_apply, RCLike.conj_to_real]
    rw [torusPartDeriv_const_mul]; ring
  have hdiv_s (k : ℝ) : spatialDiv (fun z ↦ k • spatialGrad symFirstMode z) x =
      -(4 * Real.pi ^ 2 * k * symFirstMode x) := by
    rw [spatialDiv_smul, spatialDiv_apply]
    simp_rw [spatialGrad_apply_coord, ← spatialLaplacian_apply, spatialLaplacian_symFirstMode]; ring
  have hdivp : spatialDiv (polarisation f_hat) x = -(4 * Real.pi ^ 3 * c * symFirstMode x) := by
    rw [hp, hdiv_s]; ring
  have hdivgradρ : spatialDiv (spatialGrad (spaceDensity f_hat)) x =
      -(8 * Real.pi ^ 3 * symFirstMode x) := by
    have hρg : spatialGrad (spaceDensity f_hat) =
        fun z ↦ (2 * Real.pi) • spatialGrad symFirstMode z := by
      ext z i; simp only [spatialGrad_apply_coord, PiLp.smul_apply, smul_eq_mul, hρ]
      exact torusPartDeriv_const_mul _ _ _ _
    rw [hρg, hdiv_s]; ring
  have hsq_id := symEigenmodeLambda_sq_identity Pe φ idx
  have hca : 2 * Real.pi ^ 2 * β * c - 4 * Real.pi ^ 2 * γ = Λ := by
    dsimp only [c]; field_simp [h1Λ_ne]; linarith
  have hcb : β - c = Λ * c := by dsimp only [c]; field_simp [h1Λ_ne]; ring
  have hf_val : f_hat (x, θ) =
      symFirstMode x + c * ⟪spatialGrad symFirstMode x, orientationVec θ⟫ := by
    dsimp only [f_hat]; rw [symUnstableMode_apply, inner_smul_left, RCLike.conj_to_real]
  rw [symmetricLinearizedOp_apply, phaseDivX_symmetric_expand _ _ _
      ((isSmoothPhase_symUnstableMode Pe φ idx).of_le le_top) (x, θ),
    phaseLaplacianX_symUnstableMode, hadvρ, hdivp, hdivgradρ, phaseLaplacianTheta_symUnstableMode,
    symEigenmodeRate_apply, show α * (-(4 * Real.pi ^ 2) * f_hat (x, θ)) + (β / (2 * Real.pi)) *
        (2 * Real.pi * ⟪spatialGrad symFirstMode x, orientationVec θ⟫ -
          -(4 * Real.pi ^ 3 * c * symFirstMode x)) + (γ / (2 * Real.pi)) *
        -(8 * Real.pi ^ 3 * symFirstMode x) + -(c * ⟪spatialGrad symFirstMode x,
          orientationVec θ⟫) = -(4 * Real.pi ^ 2 * α) * f_hat (x, θ) +
        (2 * Real.pi ^ 2 * β * c - 4 * Real.pi ^ 2 * γ) * symFirstMode x +
        (β - c) * ⟪spatialGrad symFirstMode x, orientationVec θ⟫ by
      field_simp [Real.pi_ne_zero]; ring, hca, hcb, hf_val]; ring

/-- Existence of a `C^∞` non-zero zero-mean positive-eigenvalue eigenmode of
`symmetricLinearizedOp canonicalDe Pe φ idx` whenever `φ ∈ (0, 1)` and `Pe > criticalPe idx φ`. -/
theorem exists_positive_eigenmode_symmetricLinearizedOp (idx : LocalModelIndex) {Pe φ : ℝ}
    (hφ : φ ∈ Ioo (0 : ℝ) 1) (hgt : criticalPe idx φ < Pe) :
    ∃ (f_hat : PhaseTorus → ℝ) (lam : ℝ),
      IsSmoothPhase ⊤ f_hat ∧ (∫ ξ : PhaseTorus, f_hat ξ) = 0 ∧
      0 < phaseL2Sq f_hat ∧ 0 < lam ∧
      ∀ ξ : PhaseTorus, symmetricLinearizedOp canonicalDe Pe φ idx f_hat ξ = lam * f_hat ξ :=
  ⟨symUnstableMode Pe φ idx, symEigenmodeRate canonicalDe Pe φ idx,
    isSmoothPhase_symUnstableMode Pe φ idx, integral_symUnstableMode_eq_zero Pe φ idx,
    phaseL2Sq_symUnstableMode_pos Pe φ idx, (symEigenmodeRate_pos_of_criticalPe_lt idx hφ hgt).1,
    symmetricLinearizedOp_symUnstableMode idx hφ hgt⟩

/-! ### Reduced `\eqref{eig_reduced}`, `(m, n)` Fourier modes, and `\eqref{Lambda_def}` -/

/-- Spatial Laplacian eigenvalue `μ(m, n) = -4π² (m² + n²)` on `SpatialTorus = (ℝ / ℤ)²`
(`\eqref{Lambda_def}`). -/
def symEigenmodeMu (m n : ℤ) : ℝ := -4 * Real.pi ^ 2 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)
theorem symEigenmodeMu_def (m n : ℤ) :
    symEigenmodeMu m n = -4 * Real.pi ^ 2 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by rfl
@[simp, grind =] theorem symEigenmodeMu_apply (m n : ℤ) :
    symEigenmodeMu m n = -4 * Real.pi ^ 2 * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by rfl

/-- Explicit values `μ(1, 0) = -4π²`, `μ(0, 1) = -4π²`, and `μ(1, 1) = -8π²`. -/
theorem symEigenmodeMu_eq_neg_four_pi_sq :
    symEigenmodeMu 1 0 = -4 * Real.pi ^ 2 ∧ symEigenmodeMu 0 1 = -4 * Real.pi ^ 2 ∧
      symEigenmodeMu 1 1 = -8 * Real.pi ^ 2 := by
  simp only [symEigenmodeMu_apply]
  exact ⟨by norm_num, by norm_num, by norm_num; ring⟩

/-- Nonpositivity `symEigenmodeMu m n ≤ 0`. -/
theorem symEigenmodeMu_nonpos (m n : ℤ) : symEigenmodeMu m n ≤ 0 := by
  rw [symEigenmodeMu_apply]
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) (by positivity)

/-- Spectral gap `symEigenmodeMu m n ≤ -4π²` for every nonzero mode `(m, n) ≠ (0, 0)`. -/
theorem symEigenmodeMu_le_neg_four_pi_sq {m n : ℤ} (hmn : (m, n) ≠ (0, 0)) :
    symEigenmodeMu m n ≤ -4 * Real.pi ^ 2 := by
  have hz : m ≠ 0 ∨ n ≠ 0 := by by_contra h; push Not at h; exact hmn (Prod.ext h.1 h.2)
  have sq_ge_one : ∀ k : ℤ, k ≠ 0 → (1 : ℤ) ≤ k ^ 2 := fun k hk ↦ by
    rcases Int.lt_trichotomy k 0 with h | rfl | h
    · nlinarith
    · exact absurd rfl hk
    · nlinarith
  have hi : (1 : ℤ) ≤ m ^ 2 + n ^ 2 := by
    rcases hz with hm0 | hn0
    · linarith [sq_ge_one m hm0, sq_nonneg n]
    · linarith [sq_ge_one n hn0, sq_nonneg m]
  have hsum : (1 : ℝ) ≤ (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by exact_mod_cast hi
  rw [symEigenmodeMu_apply]; nlinarith [show (0 : ℝ) ≤ 4 * Real.pi ^ 2 by positivity]

/-- General `(m, n) : ℤ × ℤ` spatial cosine Fourier mode `a_{m,n}(x) = cos(2π m x₀) cos(2π n x₁)`
on `SpatialTorus = (ℝ / ℤ)²`. -/
def symFourierMode (m n : ℤ) (x : SpatialTorus) : ℝ :=
  (fourier (T := (1 : ℝ)) m (x 0) : ℂ).re * (fourier (T := (1 : ℝ)) n (x 1) : ℂ).re
theorem symFourierMode_def (m n : ℤ) : symFourierMode m n = fun x : SpatialTorus ↦
    (fourier (T := (1 : ℝ)) m (x 0) : ℂ).re * (fourier (T := (1 : ℝ)) n (x 1) : ℂ).re := by rfl
@[simp, grind =] theorem symFourierMode_apply (m n : ℤ) (x : SpatialTorus) :
    symFourierMode m n x =
      (fourier (T := (1 : ℝ)) m (x 0) : ℂ).re * (fourier (T := (1 : ℝ)) n (x 1) : ℂ).re := by rfl

/-- `symFourierMode 1 0` agrees pointwise with `symFirstMode`. -/
theorem symFourierMode_one_zero (x : SpatialTorus) : symFourierMode 1 0 x = symFirstMode x := by
  rw [symFourierMode_apply, symFirstMode_apply, fourier_one, fourier_zero]; simp

private lemma fourier_unitAddCircle_re (k : ℤ) (r : ℝ) :
    (fourier (T := (1 : ℝ)) k (r : UnitAddCircle) : ℂ).re =
      Real.cos (2 * Real.pi * (k : ℝ) * r) := by
  rw [fourier_coe_apply, show (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / ((1 : ℝ) : ℂ)) =
      ((2 * Real.pi * (k : ℝ) * r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- Periodic lift of `symFourierMode m n` equals `y ↦ cos(2π m y₀) cos(2π n y₁)`. -/
theorem torusLift_symFourierMode (m n : ℤ) (y : Fin 2 → ℝ) :
    torusLift (symFourierMode m n) y =
      Real.cos (2 * Real.pi * (m : ℝ) * y 0) * Real.cos (2 * Real.pi * (n : ℝ) * y 1) := by
  rw [torusLift_apply, symFourierMode_apply, fourier_unitAddCircle_re, fourier_unitAddCircle_re]

/-- `C^∞` spatial regularity of `symFourierMode m n`. -/
theorem isSmoothSpatial_symFourierMode (m n : ℤ) (k : WithTop ℕ∞) :
    IsSmoothSpatial k (symFourierMode m n) := by
  rw [isSmoothSpatial_iff, show torusLift (symFourierMode m n) = fun y : Fin 2 → ℝ ↦
      Real.cos (2 * Real.pi * (m : ℝ) * y 0) * Real.cos (2 * Real.pi * (n : ℝ) * y 1) from
    funext (torusLift_symFourierMode m n)]
  exact (Real.contDiff_cos.comp
    (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)))).mul
    (Real.contDiff_cos.comp
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2))))

/-- Value at the origin `symFourierMode m n 0 = 1`. -/
theorem symFourierMode_zero_point (m n : ℤ) : symFourierMode m n 0 = 1 := by
  have hz : (0 : SpatialTorus) = fun j ↦ (((0 : Fin 2 → ℝ) j) : UnitAddCircle) := by ext j; simp
  rw [hz, ← torusLift_apply (symFourierMode m n) 0, torusLift_symFourierMode]; simp

private lemma hasDerivAt_cos_two_pi_mul (c r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * c * s))
      (-(2 * Real.pi * c) * Real.sin (2 * Real.pi * c * r)) r :=
  ((Real.hasDerivAt_cos _).comp r
    (by simpa using (hasDerivAt_id r).const_mul (2 * Real.pi * c))).congr_deriv (by ring)

private lemma hasDerivAt_sin_two_pi_mul (c r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * c * s))
      (2 * Real.pi * c * Real.cos (2 * Real.pi * c * r)) r :=
  ((Real.hasDerivAt_sin _).comp r
    (by simpa using (hasDerivAt_id r).const_mul (2 * Real.pi * c))).congr_deriv (by ring)

/-- Spatial Laplacian eigenvalue identity
`Δ_x (symFourierMode m n) = symEigenmodeMu m n * symFourierMode m n`. -/
theorem spatialLaplacian_symFourierMode (m n : ℤ) (x : SpatialTorus) :
    spatialLaplacian (symFourierMode m n) x = symEigenmodeMu m n * symFourierMode m n x := by
  obtain ⟨y, rfl⟩ := surjective_coe x
  have hd0 (z : Fin 2 → ℝ) : torusPartDeriv (symFourierMode m n) 0
      (fun j ↦ (z j : UnitAddCircle)) = -(2 * Real.pi * (m : ℝ)) *
        Real.sin (2 * Real.pi * (m : ℝ) * z 0) * Real.cos (2 * Real.pi * (n : ℝ) * z 1) := by
    rw [torusPartDeriv_coe, show (fun r : ℝ ↦ torusLift (symFourierMode m n)
        (Function.update z 0 r)) = fun r ↦ Real.cos (2 * Real.pi * (m : ℝ) * r) *
        Real.cos (2 * Real.pi * (n : ℝ) * z 1) from funext fun r ↦ by
      rw [torusLift_symFourierMode, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]]
    exact ((hasDerivAt_cos_two_pi_mul m (z 0)).mul_const _).deriv
  have hd1 (z : Fin 2 → ℝ) : torusPartDeriv (symFourierMode m n) 1
      (fun j ↦ (z j : UnitAddCircle)) = Real.cos (2 * Real.pi * (m : ℝ) * z 0) *
        (-(2 * Real.pi * (n : ℝ)) * Real.sin (2 * Real.pi * (n : ℝ) * z 1)) := by
    rw [torusPartDeriv_coe, show (fun r : ℝ ↦ torusLift (symFourierMode m n)
        (Function.update z 1 r)) = fun r ↦ Real.cos (2 * Real.pi * (m : ℝ) * z 0) *
        Real.cos (2 * Real.pi * (n : ℝ) * r) from funext fun r ↦ by
      rw [torusLift_symFourierMode, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Function.update_self]]
    exact ((hasDerivAt_cos_two_pi_mul n (z 1)).const_mul _).deriv
  have hd00 : torusPartDeriv (torusPartDeriv (symFourierMode m n) 0) 0
      (fun j ↦ (y j : UnitAddCircle)) = -(4 * Real.pi ^ 2 * (m : ℝ) ^ 2) *
        (Real.cos (2 * Real.pi * (m : ℝ) * y 0) * Real.cos (2 * Real.pi * (n : ℝ) * y 1)) := by
    rw [torusPartDeriv_coe, show (fun r : ℝ ↦ torusLift (torusPartDeriv (symFourierMode m n) 0)
        (Function.update y 0 r)) = fun r ↦ (-(2 * Real.pi * (m : ℝ)) *
        Real.cos (2 * Real.pi * (n : ℝ) * y 1)) * Real.sin (2 * Real.pi * (m : ℝ) * r) from
      funext fun r ↦ by
        rw [torusLift_apply, hd0, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; ring,
      ((hasDerivAt_sin_two_pi_mul m (y 0)).const_mul _).deriv]; ring
  have hd11 : torusPartDeriv (torusPartDeriv (symFourierMode m n) 1) 1
      (fun j ↦ (y j : UnitAddCircle)) = -(4 * Real.pi ^ 2 * (n : ℝ) ^ 2) *
        (Real.cos (2 * Real.pi * (m : ℝ) * y 0) * Real.cos (2 * Real.pi * (n : ℝ) * y 1)) := by
    rw [torusPartDeriv_coe, show (fun r : ℝ ↦ torusLift (torusPartDeriv (symFourierMode m n) 1)
        (Function.update y 1 r)) = fun r ↦ (-(2 * Real.pi * (n : ℝ)) *
        Real.cos (2 * Real.pi * (m : ℝ) * y 0)) * Real.sin (2 * Real.pi * (n : ℝ) * r) from
      funext fun r ↦ by
        rw [torusLift_apply, hd1, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Function.update_self]; ring,
      ((hasDerivAt_sin_two_pi_mul n (y 1)).const_mul _).deriv]; ring
  rw [spatialLaplacian_apply, Fin.sum_univ_two, hd00, hd11,
    ← torusLift_symFourierMode m n y, torusLift_apply, symEigenmodeMu_apply]; ring

/-- Auxiliary phase-space operator `\eqref{eig_reduced}` without the `α_i Δ_x` term:
`∇_x · [β_i (ρ̂ e(θ) - p̂)/(2π) + γ_i ∇_x ρ̂/(2π)] + ∂_θ² f̂`. -/
def auxSymLinearizedOp (Pe φ : ℝ) (idx : LocalModelIndex) (f : PhaseTorus → ℝ)
    (ξ : PhaseTorus) : ℝ :=
  phaseDivX (fun η ↦
      (betaCoeff Pe φ idx / (2 * Real.pi)) •
        (spaceDensity f η.1 • orientationVec η.2 - polarisation f η.1) +
      (gammaCoeff φ idx / (2 * Real.pi)) • spatialGrad (spaceDensity f) η.1) ξ +
    phaseLaplacianTheta f ξ
theorem auxSymLinearizedOp_def (Pe φ : ℝ) (idx : LocalModelIndex) (f : PhaseTorus → ℝ) :
    auxSymLinearizedOp Pe φ idx f = fun ξ ↦
      phaseDivX (fun η ↦
          (betaCoeff Pe φ idx / (2 * Real.pi)) •
            (spaceDensity f η.1 • orientationVec η.2 - polarisation f η.1) +
          (gammaCoeff φ idx / (2 * Real.pi)) • spatialGrad (spaceDensity f) η.1) ξ +
        phaseLaplacianTheta f ξ := by rfl
@[simp, grind =]
theorem auxSymLinearizedOp_apply (Pe φ : ℝ) (idx : LocalModelIndex) (f : PhaseTorus → ℝ)
    (ξ : PhaseTorus) : auxSymLinearizedOp Pe φ idx f ξ =
      phaseDivX (fun η ↦
          (betaCoeff Pe φ idx / (2 * Real.pi)) •
            (spaceDensity f η.1 • orientationVec η.2 - polarisation f η.1) +
          (gammaCoeff φ idx / (2 * Real.pi)) • spatialGrad (spaceDensity f) η.1) ξ +
        phaseLaplacianTheta f ξ := by rfl

/-- Decomposition `L_i^S f = α_i Δ_x f + auxSymLinearizedOp f` on `C²` profiles. -/
theorem symmetricLinearizedOp_eq_alpha_phaseLaplacianX_add_aux (De : ℝ → ℝ) (Pe φ : ℝ)
    (idx : LocalModelIndex) {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f) (ξ : PhaseTorus) :
    symmetricLinearizedOp De Pe φ idx f ξ =
      alphaCoeff De idx φ * phaseLaplacianX f ξ + auxSymLinearizedOp Pe φ idx f ξ := by
  have hf1 := hf.of_le one_le_two
  have h1 : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦
      (alphaCoeff De idx φ • phaseGradX f (z, ξ.2)).ofLp i) :=
    fun i ↦ contDiff_torusLift_const_mul _ (cd_phaseGradX hf ξ.2 i)
  have h2 : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦
      ((betaCoeff Pe φ idx / (2 * Real.pi)) •
          (spaceDensity f z • orientationVec ξ.2 - polarisation f z) +
        (gammaCoeff φ idx / (2 * Real.pi)) • spatialGrad (spaceDensity f) z).ofLp i) := fun i ↦
    contDiff_torusLift_add
      (contDiff_torusLift_const_mul _
        (contDiff_torusLift_sub (contDiff_torusLift_mul_const (cd_rho hf1) _) (cd_pol hf1 i)))
      (contDiff_torusLift_const_mul _ (cd_gradRho hf i))
  rw [symmetricLinearizedOp_apply, auxSymLinearizedOp_apply, phaseDivX_eq_spatialDiv,
    phaseDivX_eq_spatialDiv, show (fun z : SpatialTorus ↦
      alphaCoeff De idx φ • phaseGradX f (z, ξ.2) +
        (betaCoeff Pe φ idx / (2 * Real.pi)) •
          (spaceDensity f z • orientationVec ξ.2 - polarisation f z) +
        (gammaCoeff φ idx / (2 * Real.pi)) • spatialGrad (spaceDensity f) z) =
      fun z ↦ alphaCoeff De idx φ • phaseGradX f (z, ξ.2) +
        ((betaCoeff Pe φ idx / (2 * Real.pi)) •
            (spaceDensity f z • orientationVec ξ.2 - polarisation f z) +
          (gammaCoeff φ idx / (2 * Real.pi)) • spatialGrad (spaceDensity f) z) from
      funext fun _ ↦ by rw [add_assoc],
    spatialDiv_add h1 h2, spatialDiv_smul, ← phaseLaplacianX_eq_spatialDiv]; ring

/-- Reduced 3-component spatial operator
`(a, b₁, b₂) ↦ (γ_i Δ_x a - (β_i/2) ∇_x · b, β_i ∇_x a - b)` corresponding to
`\eqref{eig_reduced}` on `f̂(x, θ) = a(x) + b₁(x) cos θ + b₂(x) sin θ`. -/
def reducedSymLinearizedOp (Pe φ : ℝ) (idx : LocalModelIndex)
    (a : SpatialTorus → ℝ) (b : SpatialTorus → Vec2) (x : SpatialTorus) : ℝ × Vec2 :=
  (gammaCoeff φ idx * spatialLaplacian a x - (betaCoeff Pe φ idx / 2) * spatialDiv b x,
    betaCoeff Pe φ idx • spatialGrad a x - b x)
theorem reducedSymLinearizedOp_def (Pe φ : ℝ) (idx : LocalModelIndex)
    (a : SpatialTorus → ℝ) (b : SpatialTorus → Vec2) :
    reducedSymLinearizedOp Pe φ idx a b = fun x ↦
      (gammaCoeff φ idx * spatialLaplacian a x - (betaCoeff Pe φ idx / 2) * spatialDiv b x,
        betaCoeff Pe φ idx • spatialGrad a x - b x) := by rfl
@[simp, grind =]
theorem reducedSymLinearizedOp_apply (Pe φ : ℝ) (idx : LocalModelIndex)
    (a : SpatialTorus → ℝ) (b : SpatialTorus → Vec2) (x : SpatialTorus) :
    reducedSymLinearizedOp Pe φ idx a b x =
      (gammaCoeff φ idx * spatialLaplacian a x - (betaCoeff Pe φ idx / 2) * spatialDiv b x,
        betaCoeff Pe φ idx • spatialGrad a x - b x) := by rfl

private lemma phaseLaplacianTheta_symEigenmode (a : SpatialTorus → ℝ) (b : SpatialTorus → Vec2)
    (ξ : PhaseTorus) : phaseLaplacianTheta (symEigenmode a b) ξ = -⟪b ξ.1, orientationVec ξ.2⟫ := by
  rcases ξ with ⟨x, θ⟩; set b₀ := (b x).ofLp 0; set b₁ := (b x).ofLp 1
  have hval (r : ℝ) : symEigenmode a b (x, (r : AngleCircle)) =
      a x + (b₀ * Real.cos r + b₁ * Real.sin r) := by
    simp only [symEigenmode_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      RCLike.conj_to_real, orientationVec_coe_zero, orientationVec_coe_one]
    dsimp only [b₀, b₁]; ring
  have hd1 (ψ : AngleCircle) : addCircleDeriv (fun φ ↦ symEigenmode a b (x, φ)) ψ =
      -b₀ * (orientationVec ψ).ofLp 1 + b₁ * (orientationVec ψ).ofLp 0 := by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective ψ
    have hd : HasDerivAt (fun s ↦ a x + (b₀ * Real.cos s + b₁ * Real.sin s))
        (b₀ * -Real.sin r + b₁ * Real.cos r) r :=
      (((Real.hasDerivAt_cos r).const_mul b₀).add
        ((Real.hasDerivAt_sin r).const_mul b₁)).const_add (a x)
    rw [addCircleDeriv_coe, show (fun s : ℝ ↦ symEigenmode a b (x, (s : AngleCircle))) =
        fun s ↦ a x + (b₀ * Real.cos s + b₁ * Real.sin s) from funext hval,
      orientationVec_coe_one, orientationVec_coe_zero, hd.deriv]; ring
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hd2 : HasDerivAt (fun r ↦ -b₀ * Real.sin r + b₁ * Real.cos r)
      (-b₀ * Real.cos s + b₁ * -Real.sin s) s :=
    ((Real.hasDerivAt_sin s).const_mul (-b₀)).add ((Real.hasDerivAt_cos s).const_mul b₁)
  rw [phaseLaplacianTheta_apply, addCircleDeriv_coe, show (fun r : ℝ ↦ addCircleDeriv
      (fun φ ↦ symEigenmode a b (x, φ)) (r : AngleCircle)) = fun r ↦
        -b₀ * Real.sin r + b₁ * Real.cos r from funext fun r ↦ by
      rw [hd1, orientationVec_coe_one, orientationVec_coe_zero],
    hd2.deriv, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, orientationVec_coe_zero,
    orientationVec_coe_one]; dsimp only [b₀, b₁]; ring

/-- Reduction of `auxSymLinearizedOp` on `symEigenmode a b` to `reducedSymLinearizedOp`. -/
theorem auxSymLinearizedOp_symEigenmode (Pe φ : ℝ) (idx : LocalModelIndex)
    {a : SpatialTorus → ℝ} {b : SpatialTorus → Vec2}
    (ha : IsSmoothSpatial 2 a) (hb : ∀ j : Fin 2, IsSmoothSpatial 1 (fun z ↦ (b z).ofLp j))
    (ξ : PhaseTorus) :
    auxSymLinearizedOp Pe φ idx (symEigenmode a b) ξ =
      symEigenmode (fun z ↦ (reducedSymLinearizedOp Pe φ idx a b z).1)
        (fun z ↦ (reducedSymLinearizedOp Pe φ idx a b z).2) ξ := by
  set β := betaCoeff Pe φ idx; set γ := gammaCoeff φ idx
  have ha2 : ContDiff ℝ 2 (torusLift a) := (isSmoothSpatial_iff 2 a).mp ha
  have ha1 : ContDiff ℝ 1 (torusLift a) := ha2.of_le one_le_two
  have hb1 : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦ (b z).ofLp i) :=
    fun i ↦ (isSmoothSpatial_iff 1 _).mp (hb i)
  have hga1 : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦ (spatialGrad a z).ofLp i) := fun i ↦ by
    simp_rw [spatialGrad_apply_coord]
    exact (isSmoothSpatial_iff 1 _).mp (isSmoothSpatial_torusPartDeriv 1 ha le_rfl i)
  have hρ : spaceDensity (symEigenmode a b) = fun z ↦ 2 * Real.pi * a z :=
    funext (spaceDensity_symEigenmode a b)
  have hp : polarisation (symEigenmode a b) = fun z ↦ Real.pi • b z :=
    funext (polarisation_symEigenmode a b)
  have hgradρ : spatialGrad (spaceDensity (symEigenmode a b)) =
      fun z ↦ (2 * Real.pi) • spatialGrad a z := by
    ext z i; simp only [spatialGrad_apply_coord, PiLp.smul_apply, smul_eq_mul, hρ]
    exact torusPartDeriv_const_mul _ _ _ _
  have hvec : (fun z : SpatialTorus ↦
      (β / (2 * Real.pi)) • (spaceDensity (symEigenmode a b) z • orientationVec ξ.2 -
        polarisation (symEigenmode a b) z) +
      (γ / (2 * Real.pi)) • spatialGrad (spaceDensity (symEigenmode a b)) z) =
      fun z ↦ (β • (a z • orientationVec ξ.2) + (-(β / 2)) • b z) + γ • spatialGrad a z := by
    ext z i; rw [hgradρ, hρ, hp]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [Real.pi_ne_zero]; ring
  have h1 : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦ (β • (a z • orientationVec ξ.2)).ofLp i) :=
    fun _ ↦ contDiff_torusLift_const_mul _ (contDiff_torusLift_mul_const ha1 _)
  have h2 : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦ ((-(β / 2)) • b z).ofLp i) :=
    fun i ↦ contDiff_torusLift_const_mul _ (hb1 i)
  have h3 : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun z ↦ (γ • spatialGrad a z).ofLp i) :=
    fun i ↦ contDiff_torusLift_const_mul _ (hga1 i)
  have hadv : spatialDiv (fun z ↦ a z • orientationVec ξ.2) ξ.1 =
      ⟪spatialGrad a ξ.1, orientationVec ξ.2⟫ := by
    rw [← phaseDivX_spatial_smul_orientationVec a ξ, phaseDivX_eq_spatialDiv]
  have hlap_eq : spatialDiv (spatialGrad a) ξ.1 = spatialLaplacian a ξ.1 := by
    rw [spatialLaplacian_apply, spatialDiv_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp_rw [spatialGrad_apply_coord]
  rw [auxSymLinearizedOp_apply, phaseDivX_eq_spatialDiv, hvec,
    spatialDiv_add (fun i ↦ contDiff_torusLift_add (h1 i) (h2 i)) h3,
    spatialDiv_add h1 h2, spatialDiv_smul, spatialDiv_smul, spatialDiv_smul, hadv, hlap_eq,
    phaseLaplacianTheta_symEigenmode, symEigenmode_apply, reducedSymLinearizedOp_apply,
    inner_sub_left, inner_smul_left, RCLike.conj_to_real]; ring

/-- Dispersion polynomial `\eqref{Lambda_def}` relating `λ = α μ + Λ`, `μ = symEigenmodeMu m n`,
and `(α, β, γ)`:
`symDispersionPoly α β γ μ λ = 2 (λ - α μ) (1 + λ - α μ) - μ (2 (1 + λ - α μ) γ - β²)`. -/
def symDispersionPoly (α β γ μ lam : ℝ) : ℝ :=
  2 * (lam - α * μ) * (1 + lam - α * μ) - μ * (2 * (1 + lam - α * μ) * γ - β ^ 2)
theorem symDispersionPoly_def (α β γ μ lam : ℝ) : symDispersionPoly α β γ μ lam =
    2 * (lam - α * μ) * (1 + lam - α * μ) - μ * (2 * (1 + lam - α * μ) * γ - β ^ 2) := by rfl
@[simp, grind =] theorem symDispersionPoly_apply (α β γ μ lam : ℝ) :
    symDispersionPoly α β γ μ lam =
      2 * (lam - α * μ) * (1 + lam - α * μ) - μ * (2 * (1 + lam - α * μ) * γ - β ^ 2) := by rfl

/-- Quadratic expansion of `symDispersionPoly α β γ μ lam` in `lam`. -/
theorem symDispersionPoly_eq_quadratic (α β γ μ lam : ℝ) :
    symDispersionPoly α β γ μ lam = 2 * lam ^ 2 + 2 * (1 - 2 * α * μ - μ * γ) * lam +
        (-μ) * (2 * (α + γ) * (1 - α * μ) - β ^ 2) := by
  rw [symDispersionPoly_apply]; ring

/-- Relation between `symDispersionPoly` at `λ = α μ + Λ` and `\eqref{Lambda_def}` in `Λ`. -/
theorem symDispersionPoly_add_alpha_mul (α β γ μ Λ : ℝ) :
    symDispersionPoly α β γ μ (α * μ + Λ) =
      2 * Λ * (1 + Λ) - μ * (2 * (1 + Λ) * γ - β ^ 2) := by
  rw [symDispersionPoly_apply]; ring

/-- `symEigenmodeRate De Pe φ idx` is a root of `symDispersionPoly` at `μ = -4π²`. -/
theorem symDispersionPoly_symEigenmodeRate (De : ℝ → ℝ) (Pe φ : ℝ) (idx : LocalModelIndex) :
    symDispersionPoly (alphaCoeff De idx φ) (betaCoeff Pe φ idx) (gammaCoeff φ idx)
      (symEigenmodeMu 1 0) (symEigenmodeRate De Pe φ idx) = 0 := by
  have h1 := symEigenmodeLambda_sq_identity Pe φ idx
  rw [symDispersionPoly_apply, symEigenmodeMu_eq_neg_four_pi_sq.1, symEigenmodeRate_apply]
  linarith

/-- Reduced-operator eigenvalue equation for `symUnstableMode Pe φ idx`, connecting
`reducedSymLinearizedOp` and `auxSymLinearizedOp` directly to `symEigenmodeLambda`. -/
theorem reducedSymLinearizedOp_symUnstableMode (Pe φ : ℝ) (idx : LocalModelIndex)
    (hΛ : 1 + symEigenmodeLambda Pe φ idx ≠ 0) (x : SpatialTorus) (θ : AngleCircle) :
    let b : SpatialTorus → Vec2 :=
      fun z ↦ (betaCoeff Pe φ idx / (1 + symEigenmodeLambda Pe φ idx)) • spatialGrad symFirstMode z
    reducedSymLinearizedOp Pe φ idx symFirstMode b x =
        (symEigenmodeLambda Pe φ idx * symFirstMode x, symEigenmodeLambda Pe φ idx • b x) ∧
      auxSymLinearizedOp Pe φ idx (symUnstableMode Pe φ idx) (x, θ) =
        symEigenmodeLambda Pe φ idx * symUnstableMode Pe φ idx (x, θ) := by
  intro b
  set Λ := symEigenmodeLambda Pe φ idx; set β := betaCoeff Pe φ idx; set γ := gammaCoeff φ idx
  set c := β / (1 + Λ)
  have hdiv_b : spatialDiv b x = -(4 * Real.pi ^ 2 * c * symFirstMode x) := by
    change spatialDiv (fun z ↦ c • spatialGrad symFirstMode z) x = _
    rw [spatialDiv_smul, spatialDiv_apply]
    simp_rw [spatialGrad_apply_coord, ← spatialLaplacian_apply, spatialLaplacian_symFirstMode]; ring
  have h1 : γ * spatialLaplacian symFirstMode x - (β / 2) * spatialDiv b x =
    Λ * symFirstMode x := by
    rw [spatialLaplacian_symFirstMode, hdiv_b]
    have hsq := symEigenmodeLambda_sq_identity Pe φ idx
    have hca : 2 * Real.pi ^ 2 * β * c - 4 * Real.pi ^ 2 * γ = Λ := by
      dsimp only [c]; field_simp [hΛ]; linarith
    calc γ * (-(4 * Real.pi ^ 2) * symFirstMode x) - β / 2 * -(4 * Real.pi ^ 2 * c * symFirstMode x)
        = (2 * Real.pi ^ 2 * β * c - 4 * Real.pi ^ 2 * γ) * symFirstMode x := by ring
      _ = Λ * symFirstMode x := by rw [hca]
  have h2 : β • spatialGrad symFirstMode x - b x = Λ • b x := by
    ext i; dsimp only [b]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hcb : β - c = Λ * c := by dsimp only [c]; field_simp [hΛ]; ring
    calc β * (spatialGrad symFirstMode x).ofLp i - c * (spatialGrad symFirstMode x).ofLp i
        = (β - c) * (spatialGrad symFirstMode x).ofLp i := by ring
      _ = Λ * (c * (spatialGrad symFirstMode x).ofLp i) := by rw [hcb]; ring
  have hb_sm : ∀ j : Fin 2, IsSmoothSpatial 1 (fun z ↦ (b z).ofLp j) := fun j ↦ by
    rw [show (fun z : SpatialTorus ↦ (b z).ofLp j) = fun z ↦ c * torusPartDeriv symFirstMode j z
        from funext fun z ↦ by dsimp only [b, c, β, Λ]; rw [PiLp.smul_apply, smul_eq_mul,
          spatialGrad_apply_coord]]
    exact (isSmoothSpatial_iff 1 _).mpr (contDiff_torusLift_const_mul c
      ((isSmoothSpatial_iff 1 _).mp (isSmoothSpatial_torusPartDeriv 1
        ((isSmoothSpatial_symFirstMode ⊤).of_le le_top) le_rfl j)))
  refine ⟨Prod.ext h1 h2, ?_⟩
  rw [show symUnstableMode Pe φ idx = symEigenmode symFirstMode b from rfl,
    auxSymLinearizedOp_symEigenmode Pe φ idx
      ((isSmoothSpatial_symFirstMode ⊤).of_le le_top) hb_sm (x, θ),
    symEigenmode_apply, reducedSymLinearizedOp_apply, h1, h2, symEigenmode_apply, inner_smul_left,
    RCLike.conj_to_real]; ring

private lemma torusPartDeriv_comm {u : SpatialTorus → ℝ} (hu : IsSmoothSpatial 2 u)
    (p q : Fin 2) (x : SpatialTorus) :
    torusPartDeriv (torusPartDeriv u p) q x = torusPartDeriv (torusPartDeriv u q) p x := by
  obtain ⟨y, rfl⟩ := surjective_coe x
  have hu2 : ContDiff ℝ 2 (torusLift u) := (isSmoothSpatial_iff 2 u).mp hu
  have hu1 : ContDiff ℝ 1 (torusLift u) := hu2.of_le one_le_two
  have hf (i j : Fin 2) :
      torusPartDeriv (torusPartDeriv u i) j (fun m ↦ (y m : UnitAddCircle)) =
        fderiv ℝ (fderiv ℝ (torusLift u)) y (Pi.single j 1) (Pi.single i 1) := by
    have hi1 : ContDiff ℝ 1 (torusLift (torusPartDeriv u i)) :=
      (isSmoothSpatial_iff 1 _).mp (isSmoothSpatial_torusPartDeriv 1 hu (by norm_num) i)
    rw [torusPartDeriv_coe_eq_fderiv (hi1.differentiable one_ne_zero y)]
    have heq : torusLift (torusPartDeriv u i) = fun w : Fin 2 → ℝ ↦
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))) (fderiv ℝ (torusLift u) w) := by
      ext w; rw [torusLift_apply, torusPartDeriv_coe_eq_fderiv (hu1.differentiable one_ne_zero w)]
      rfl
    rw [heq]; change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))) ∘
      fderiv ℝ (torusLift u)) y (Pi.single j 1) = _
    rw [((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).hasFDerivAt.comp y
      ((hu2.fderiv_right (by norm_num)).differentiable one_ne_zero y).hasFDerivAt).fderiv]; rfl
  rw [hf p q, hf q p]
  exact (hu2.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (Pi.single q 1) (Pi.single p 1)

private lemma torusPartDeriv_comm_spatialLaplacian {a : SpatialTorus → ℝ} (ha : IsSmoothSpatial 3 a)
    (j : Fin 2) (x : SpatialTorus) :
    spatialLaplacian (torusPartDeriv a j) x = torusPartDeriv (spatialLaplacian a) j x := by
  have ha2 : IsSmoothSpatial 2 a := ha.of_le (by norm_num)
  have hterm (i : Fin 2) : torusPartDeriv (torusPartDeriv (torusPartDeriv a j) i) i x =
      torusPartDeriv (torusPartDeriv (torusPartDeriv a i) i) j x := by
    rw [show torusPartDeriv (torusPartDeriv a j) i = torusPartDeriv (torusPartDeriv a i) j from
      funext (torusPartDeriv_comm ha2 j i)]
    exact torusPartDeriv_comm (isSmoothSpatial_torusPartDeriv 2 ha (by norm_num) i) j i x
  have hcd (i : Fin 2) : ContDiff ℝ 1 (torusLift (torusPartDeriv (torusPartDeriv a i) i)) :=
    (isSmoothSpatial_iff 1 _).mp (isSmoothSpatial_torusPartDeriv 1
      (isSmoothSpatial_torusPartDeriv 2 ha (by norm_num) i) (by norm_num) i)
  rw [spatialLaplacian_apply, show spatialLaplacian a = fun z ↦
      torusPartDeriv (torusPartDeriv a 0) 0 z + torusPartDeriv (torusPartDeriv a 1) 1 z from
    funext fun z ↦ by rw [spatialLaplacian_apply, Fin.sum_univ_two],
    torusPartDeriv_add (hcd 0) (hcd 1), Fin.sum_univ_two, hterm 0, hterm 1]

/-- General eigenvalue theorem for `\eqref{eig_reduced}` and `\eqref{op_comptact}`: for any `C³`
spatial Laplacian eigenfunction `Δ_x a = μ a` and any root `Λ` of `symDispersionPoly` with
`1 + Λ ≠ 0`, setting `b = (β_i / (1 + Λ)) ∇_x a` gives `reducedSymLinearizedOp a b = (Λ a, Λ b)`,
`auxSymLinearizedOp (symEigenmode a b) = Λ (symEigenmode a b)`, and
`L_i^S (symEigenmode a b) = (α_i μ + Λ) (symEigenmode a b)`. -/
theorem reducedSymLinearizedOp_eigenvalue_eq (De : ℝ → ℝ) (Pe φ : ℝ) (idx : LocalModelIndex)
    {a : SpatialTorus → ℝ} {μ Λ : ℝ} (ha : IsSmoothSpatial 3 a)
    (hΔ : ∀ x : SpatialTorus, spatialLaplacian a x = μ * a x) (h1Λ : 1 + Λ ≠ 0)
    (hpoly : symDispersionPoly (alphaCoeff De idx φ) (betaCoeff Pe φ idx) (gammaCoeff φ idx) μ
      (alphaCoeff De idx φ * μ + Λ) = 0) (x : SpatialTorus) (θ : AngleCircle) :
    let b : SpatialTorus → Vec2 :=
      fun z ↦ (betaCoeff Pe φ idx / (1 + Λ)) • spatialGrad a z
    reducedSymLinearizedOp Pe φ idx a b x = (Λ * a x, Λ • b x) ∧
      auxSymLinearizedOp Pe φ idx (symEigenmode a b) (x, θ) = Λ * symEigenmode a b (x, θ) ∧
      symmetricLinearizedOp De Pe φ idx (symEigenmode a b) (x, θ) =
        (alphaCoeff De idx φ * μ + Λ) * symEigenmode a b (x, θ) := by
  intro b
  set α := alphaCoeff De idx φ; set β := betaCoeff Pe φ idx; set γ := gammaCoeff φ idx
  set c := β / (1 + Λ)
  have hpoly' : 2 * Λ * (1 + Λ) - μ * (2 * (1 + Λ) * γ - β ^ 2) = 0 := by
    rwa [symDispersionPoly_add_alpha_mul] at hpoly
  have hdiv_b : spatialDiv b x = μ * c * a x := by
    change spatialDiv (fun z ↦ c • spatialGrad a z) x = _
    rw [spatialDiv_smul, spatialDiv_apply]
    simp_rw [spatialGrad_apply_coord, ← spatialLaplacian_apply, hΔ x]; ring
  have h1 : γ * spatialLaplacian a x - (β / 2) * spatialDiv b x = Λ * a x := by
    rw [hΔ x, hdiv_b]
    have hca : γ * μ - β / 2 * (μ * c) = Λ := by dsimp only [c]; field_simp [h1Λ]; linarith
    calc γ * (μ * a x) - β / 2 * (μ * c * a x) = (γ * μ - β / 2 * (μ * c)) * a x := by ring
      _ = Λ * a x := by rw [hca]
  have h2 : β • spatialGrad a x - b x = Λ • b x := by
    ext i; dsimp only [b]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hcb : β - c = Λ * c := by dsimp only [c]; field_simp [h1Λ]; ring
    calc β * (spatialGrad a x).ofLp i - c * (spatialGrad a x).ofLp i
        = (β - c) * (spatialGrad a x).ofLp i := by ring
      _ = Λ * (c * (spatialGrad a x).ofLp i) := by rw [hcb]; ring
  have ha2 : IsSmoothSpatial 2 a := ha.of_le (by norm_num)
  have hga : ∀ j : Fin 2, IsSmoothSpatial 2 (torusPartDeriv a j) :=
    fun j ↦ isSmoothSpatial_torusPartDeriv 2 ha (by norm_num) j
  have hb_eq : ∀ j : Fin 2, (fun z : SpatialTorus ↦ (b z).ofLp j) =
      fun z ↦ c * torusPartDeriv a j z := fun j ↦ funext fun z ↦ by
    dsimp only [b, c, β]; rw [PiLp.smul_apply, smul_eq_mul, spatialGrad_apply_coord]
  have hb_sm2 : ∀ j : Fin 2, IsSmoothSpatial 2 (fun z ↦ (b z).ofLp j) := fun j ↦ by
    rw [hb_eq j]
    exact (isSmoothSpatial_iff 2 _).mpr (contDiff_torusLift_const_mul c
      ((isSmoothSpatial_iff 2 _).mp (hga j)))
  have haux : auxSymLinearizedOp Pe φ idx (symEigenmode a b) (x, θ) =
      Λ * symEigenmode a b (x, θ) := by
    rw [auxSymLinearizedOp_symEigenmode Pe φ idx ha2 (fun j ↦ (hb_sm2 j).of_le one_le_two) (x, θ),
      symEigenmode_apply, reducedSymLinearizedOp_apply, h1, h2, symEigenmode_apply, inner_smul_left,
      RCLike.conj_to_real]; ring
  have hphase2 : IsSmoothPhase 2 (symEigenmode a b) := by
    rw [show symEigenmode a b = fun ξ ↦ a ξ.1 +
        ((b ξ.1).ofLp 0 * (orientationVec ξ.2).ofLp 0 +
          (b ξ.1).ofLp 1 * (orientationVec ξ.2).ofLp 1) from by
      ext ξ; rw [symEigenmode_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, RCLike.conj_to_real]; ring]
    exact (isSmoothPhase_of_spatial ha2).add
      (((isSmoothPhase_of_spatial (hb_sm2 0)).mul (isSmoothPhase_orientationVec_coord 2 0)).add
        ((isSmoothPhase_of_spatial (hb_sm2 1)).mul (isSmoothPhase_orientationVec_coord 2 1)))
  have h_smul_lap (k : ℝ) (u : SpatialTorus → ℝ) :
      spatialLaplacian (fun z ↦ k * u z) x = k * spatialLaplacian u x := by
    rw [spatialLaplacian_apply, spatialLaplacian_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show torusPartDeriv (fun z ↦ k * u z) i = fun z ↦ k * torusPartDeriv u i z from
      funext (torusPartDeriv_const_mul k u i), torusPartDeriv_const_mul]
  have hΔb : ∀ j : Fin 2, spatialLaplacian (fun z ↦ (b z).ofLp j) x = μ * (b x).ofLp j := fun j ↦ by
    rw [hb_eq j, h_smul_lap, torusPartDeriv_comm_spatialLaplacian ha j x,
      show spatialLaplacian a = fun z ↦ μ * a z from funext hΔ, torusPartDeriv_const_mul]
    dsimp only [b, c, β]; rw [PiLp.smul_apply, smul_eq_mul, spatialGrad_apply_coord]; ring
  have h_lin_lap (u v : SpatialTorus → ℝ) (hu : IsSmoothSpatial 2 u) (hv : IsSmoothSpatial 2 v) :
      spatialLaplacian (fun z ↦ u z + v z) x = spatialLaplacian u x + spatialLaplacian v x := by
    have hu1 := (isSmoothSpatial_iff 1 _).mp (hu.of_le one_le_two)
    have hv1 := (isSmoothSpatial_iff 1 _).mp (hv.of_le one_le_two)
    have hui (i : Fin 2) := (isSmoothSpatial_iff 1 _).mp
      (isSmoothSpatial_torusPartDeriv 1 hu (by norm_num) i)
    have hvi (i : Fin 2) := (isSmoothSpatial_iff 1 _).mp
      (isSmoothSpatial_torusPartDeriv 1 hv (by norm_num) i)
    rw [spatialLaplacian_apply, spatialLaplacian_apply, spatialLaplacian_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show torusPartDeriv (fun z ↦ u z + v z) i =
        fun z ↦ torusPartDeriv u i z + torusPartDeriv v i z from
      funext (torusPartDeriv_add hu1 hv1 i), torusPartDeriv_add (hui i) (hvi i)]
  have hΔphase : phaseLaplacianX (symEigenmode a b) (x, θ) = μ * symEigenmode a b (x, θ) := by
    have hslice : (fun z : SpatialTorus ↦ symEigenmode a b (z, θ)) = fun z ↦
        a z + ((orientationVec θ).ofLp 0 * (b z).ofLp 0 +
          (orientationVec θ).ofLp 1 * (b z).ofLp 1) := funext fun z ↦ by
      rw [symEigenmode_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, RCLike.conj_to_real]
    have hb0_sm : IsSmoothSpatial 2 fun z ↦ (orientationVec θ).ofLp 0 * (b z).ofLp 0 :=
      (isSmoothSpatial_iff 2 _).mpr (contDiff_torusLift_const_mul _
        ((isSmoothSpatial_iff 2 _).mp (hb_sm2 0)))
    have hb1_sm : IsSmoothSpatial 2 fun z ↦ (orientationVec θ).ofLp 1 * (b z).ofLp 1 :=
      (isSmoothSpatial_iff 2 _).mpr (contDiff_torusLift_const_mul _
        ((isSmoothSpatial_iff 2 _).mp (hb_sm2 1)))
    have hb_sum : IsSmoothSpatial 2 fun z ↦ (orientationVec θ).ofLp 0 * (b z).ofLp 0 +
        (orientationVec θ).ofLp 1 * (b z).ofLp 1 :=
      (isSmoothSpatial_iff 2 _).mpr (contDiff_torusLift_add
        ((isSmoothSpatial_iff 2 _).mp hb0_sm) ((isSmoothSpatial_iff 2 _).mp hb1_sm))
    rw [phaseLaplacianX_apply, ← spatialLaplacian_apply, hslice, h_lin_lap _ _ ha2 hb_sum,
      h_lin_lap _ _ hb0_sm hb1_sm, h_smul_lap, h_smul_lap, hΔ x, hΔb 0, hΔb 1,
      symEigenmode_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, RCLike.conj_to_real]; ring
  refine ⟨Prod.ext h1 h2, haux, ?_⟩
  rw [symmetricLinearizedOp_eq_alpha_phaseLaplacianX_add_aux De Pe φ idx hphase2 (x, θ),
    hΔphase, haux]; ring

end Papers.arxiv_2110_07054
end
