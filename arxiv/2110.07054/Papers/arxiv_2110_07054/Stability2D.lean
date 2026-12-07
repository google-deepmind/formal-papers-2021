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

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Angular Decomposition, Coercivity, and Linear Stability in Two Dimensions

Formalizes the angular Fourier decomposition `f = ρ/(2π) + ⟨p, e(θ)⟩/π + g`, `L²(Υ)`
Pythagorean identities, exact symmetric quadratic form of `L_i^S`, rescaled angular
Poincaré–Wirtinger inequality, sharp `L²(Υ)` coercivity below `criticalPe`, and exponential `L²`
linear stability (Theorem 3.4 `\label{th:stable}`) for `arXiv:2110.07054v4`
(`p1_arxivF.tex`), under standard Lean axioms. Errata: None.

## Main declarations

* `angularRemainder`, `phaseL2Sq_eq_ortho_decomp`,
  `integral_norm_sq_phaseGradX_eq_ortho_decomp`, `integral_sq_phaseDerivTheta_eq_ortho_decomp`.
* `phaseInner_symmetricLinearizedOp_self`, `integral_angleCircle_sub_integral_sq_le`.
* `coerciveRate`, `phaseInner_symmetricLinearizedOp_le_neg_coerciveRate`,
  `phaseInner_symmetricLinearizedOp_le_neg_below_criticalPe`.
* `integral_linearizedOp_eq_zero`, `phaseL2Sq_linearizedOp_le_exp`,
  `linearized_homogeneousState_stable_of_small_phi`,
  `linearized_homogeneousState_stable_below_criticalPe`,
  `exists_nonconstant_linearized2D_solution_witness`,
  `symDispersionEigenvalue_neg_of_lt_criticalPe`.
-/

public section
noncomputable section
namespace Papers.arxiv_2110_07054

open AddCircle Filter MeasureTheory Real Set Topology TauCeti.UnitAddTorus
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### Private integration, continuity, angular-moment, and pairing helpers -/

private lemma int_cpt {X E : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X} [IsFiniteMeasure μ]
    {g : X → E} (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)
private lemma int_add_c {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    (∫ x, a x + b x ∂μ) = (∫ x, a x ∂μ) + ∫ x, b x ∂μ := integral_add (int_cpt ha) (int_cpt hb)
private lemma int_sub_c {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    (∫ x, a x - b x ∂μ) = (∫ x, a x ∂μ) - ∫ x, b x ∂μ := integral_sub (int_cpt ha) (int_cpt hb)
private lemma cont_sq {α : Type*} [TopologicalSpace α] {f : α → ℝ} (hf : Continuous f) :
    Continuous fun x ↦ f x ^ 2 := hf.pow 2
private lemma cont_mul {α : Type*} [TopologicalSpace α] {f g : α → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x ↦ f x * g x := hf.mul hg
private lemma cont_add {α : Type*} [TopologicalSpace α] {f g : α → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x ↦ f x + g x := hf.add hg
private lemma cont_sub {α : Type*} [TopologicalSpace α] {f g : α → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x ↦ f x - g x := hf.sub hg
private lemma cont_cmul {α : Type*} [TopologicalSpace α] (c : ℝ) {f : α → ℝ}
    (hf : Continuous f) : Continuous fun x ↦ c * f x := continuous_const.mul hf
private lemma cont_div {α : Type*} [TopologicalSpace α] (c : ℝ) {f : α → ℝ}
    (hf : Continuous f) : Continuous fun x ↦ f x / c := hf.div_const c
private lemma cont_angle_slice {g : PhaseTorus → ℝ} (hg : Continuous g) (x : SpatialTorus) :
    Continuous fun θ : AngleCircle ↦ g (x, θ) := hg.comp (continuous_const.prodMk continuous_id)
private lemma cont_fst_comp {β : Type*} [TopologicalSpace β] {a : SpatialTorus → β}
    (ha : Continuous a) : Continuous fun ξ : PhaseTorus ↦ a ξ.1 := ha.comp continuous_fst
private lemma cont_inner_const (v : Vec2) :
    Continuous fun θ : AngleCircle ↦ ⟪v, orientationVec θ⟫ :=
  Continuous.inner continuous_const continuous_orientationVec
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
private lemma cd_div_const {u : SpatialTorus → ℝ} (hu : ContDiff ℝ 1 (torusLift u)) (c : ℝ) :
    ContDiff ℝ 1 (torusLift fun z ↦ u z / c) := by
  rw [show (fun z ↦ u z / c) = fun z ↦ u z * c⁻¹ from funext fun _ ↦ by ring]
  exact contDiff_torusLift_mul_const hu _
private lemma norm_sq_vec2 (v : Vec2) : ‖v‖ ^ 2 = ∑ i : Fin 2, v.ofLp i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
private lemma int_sq_add_orth {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hab : (∫ x, a x * b x ∂μ) = 0) :
    (∫ x, (a x + b x) ^ 2 ∂μ) = (∫ x, a x ^ 2 ∂μ) + ∫ x, b x ^ 2 ∂μ := by
  rw [show (fun x ↦ (a x + b x) ^ 2) = fun x ↦ (a x ^ 2 + b x ^ 2) + 2 * (a x * b x) from
      funext fun _ ↦ by ring,
    int_add_c (cont_add (cont_sq ha) (cont_sq hb)) (cont_cmul 2 (cont_mul ha hb)),
    int_add_c (cont_sq ha) (cont_sq hb), integral_const_mul, hab, mul_zero, add_zero]

private lemma inner_vec_orientationVec (v : Vec2) (θ : AngleCircle) :
    ⟪v, orientationVec θ⟫ =
      v.ofLp 0 * (orientationVec θ).ofLp 0 + v.ofLp 1 * (orientationVec θ).ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply]; ring

private lemma integral_inner_orientationVec (v : Vec2) :
    (∫ θ : AngleCircle, ⟪v, orientationVec θ⟫) = 0 := by
  simp_rw [inner_vec_orientationVec]
  rw [int_add_c (cont_cmul _ (continuous_orientationVec_coord 0))
      (cont_cmul _ (continuous_orientationVec_coord 1)),
    integral_const_mul, integral_const_mul, integral_orientationVec_coord 0,
    integral_orientationVec_coord 1]; ring

private lemma integral_inner_orientationVec_mul_coord (v : Vec2) (j : Fin 2) :
    (∫ θ : AngleCircle, ⟪v, orientationVec θ⟫ * (orientationVec θ).ofLp j) =
      Real.pi * v.ofLp j := by
  have hc (k : Fin 2) := cont_cmul (v.ofLp k)
    (cont_mul (continuous_orientationVec_coord k) (continuous_orientationVec_coord j))
  rw [show (fun θ : AngleCircle ↦ ⟪v, orientationVec θ⟫ * (orientationVec θ).ofLp j) = fun θ ↦
      v.ofLp 0 * ((orientationVec θ).ofLp 0 * (orientationVec θ).ofLp j) +
        v.ofLp 1 * ((orientationVec θ).ofLp 1 * (orientationVec θ).ofLp j) from funext fun θ ↦
      by rw [inner_vec_orientationVec]; ring,
    int_add_c (hc 0) (hc 1), integral_const_mul, integral_const_mul,
    integral_orientationVec_mul 0 j, integral_orientationVec_mul 1 j]
  fin_cases j <;> simp <;> ring

private lemma integral_sq_inner_orientationVec (v : Vec2) :
    (∫ θ : AngleCircle, ⟪v, orientationVec θ⟫ ^ 2) = Real.pi * ‖v‖ ^ 2 := by
  have hc (k : Fin 2) :=
    cont_cmul (v.ofLp k) (cont_mul (cont_inner_const v) (continuous_orientationVec_coord k))
  rw [show (fun θ : AngleCircle ↦ ⟪v, orientationVec θ⟫ ^ 2) = fun θ ↦
      v.ofLp 0 * (⟪v, orientationVec θ⟫ * (orientationVec θ).ofLp 0) +
        v.ofLp 1 * (⟪v, orientationVec θ⟫ * (orientationVec θ).ofLp 1) from funext fun θ ↦ by
      rw [inner_vec_orientationVec]; ring,
    int_add_c (hc 0) (hc 1), integral_const_mul, integral_const_mul,
    integral_inner_orientationVec_mul_coord v 0, integral_inner_orientationVec_mul_coord v 1,
    norm_sq_vec2, Fin.sum_univ_two]; ring

private lemma continuous_integral_angle {g : PhaseTorus → ℝ} (hg : Continuous g) :
    Continuous fun x : SpatialTorus ↦ ∫ θ : AngleCircle, g (x, θ) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact continuous_of_dominated (fun x ↦ (cont_angle_slice hg x).aestronglyMeasurable)
    (fun x ↦ Filter.Eventually.of_forall fun θ ↦ hM (x, θ) (mem_univ _)) (integrable_const M)
    (Filter.Eventually.of_forall fun _ ↦ hg.comp (continuous_id.prodMk continuous_const))

private lemma phaseInner_spatial_left {a : SpatialTorus → ℝ} (ha : Continuous a)
    {f : PhaseTorus → ℝ} (hf : Continuous f) :
    phaseInner (fun ξ ↦ a ξ.1) f = ∫ x : SpatialTorus, a x * spaceDensity f x := by
  rw [phaseInner_apply, integral_phaseTorus_eq (cont_mul (cont_fst_comp ha) hf)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [integral_const_mul, spaceDensity_apply])

private lemma torusPartDeriv_sub {u v : SpatialTorus → ℝ} (hu : ContDiff ℝ 1 (torusLift u))
    (hv : ContDiff ℝ 1 (torusLift v)) (i : Fin 2) (x : SpatialTorus) :
    torusPartDeriv (fun z ↦ u z - v z) i x = torusPartDeriv u i x - torusPartDeriv v i x := by
  rw [show (fun z ↦ u z - v z) = fun z ↦ u z + (-1 : ℝ) * v z from funext fun _ ↦ by ring,
    torusPartDeriv_add hu (contDiff_torusLift_const_mul (-1) hv), torusPartDeriv_const_mul]; ring

private lemma torusPartDeriv_div_const (c : ℝ) (u : SpatialTorus → ℝ) (i : Fin 2)
    (x : SpatialTorus) : torusPartDeriv (fun z ↦ u z / c) i x = torusPartDeriv u i x / c := by
  rw [show (fun z ↦ u z / c) = fun z ↦ c⁻¹ * u z from funext fun _ ↦ by ring,
    torusPartDeriv_const_mul]; ring

/-! ### Angular orthogonal decomposition and exact `L²(Υ)` symmetric energy identity -/

/-- Higher angular harmonic remainder `g(x, θ) = f(x, θ) - ρ_f(x) / (2π) - ⟨p_f(x), e(θ)⟩ / π`
obtained by projecting out the `0`-th and `1`-st angular Fourier modes at each spatial point. -/
def angularRemainder (f : PhaseTorus → ℝ) (ξ : PhaseTorus) : ℝ :=
  f ξ - spaceDensity f ξ.1 / (2 * Real.pi) - ⟪polarisation f ξ.1, orientationVec ξ.2⟫ / Real.pi

theorem angularRemainder_def (f : PhaseTorus → ℝ) :
    angularRemainder f = fun ξ ↦ f ξ - spaceDensity f ξ.1 / (2 * Real.pi) -
      ⟪polarisation f ξ.1, orientationVec ξ.2⟫ / Real.pi := by rfl

@[simp, grind =] theorem angularRemainder_apply (f : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    angularRemainder f ξ = f ξ - spaceDensity f ξ.1 / (2 * Real.pi) -
      ⟪polarisation f ξ.1, orientationVec ξ.2⟫ / Real.pi := by rfl

/-- Smoothness (`C^n`) of `angularRemainder f` when `f` is `C^n` on `PhaseTorus`. -/
theorem isSmoothPhase_angularRemainder {n : ℕ∞} {f : PhaseTorus → ℝ} (hf : IsSmoothPhase n f) :
    IsSmoothPhase n (angularRemainder f) := by
  have hρ : IsSmoothPhase n fun ξ : PhaseTorus ↦ spaceDensity f ξ.1 / (2 * Real.pi) := by
    rw [show (fun ξ : PhaseTorus ↦ spaceDensity f ξ.1 / (2 * Real.pi)) = fun ξ ↦
        (2 * Real.pi)⁻¹ * spaceDensity f ξ.1 from funext fun _ ↦ by ring]
    exact (isSmoothPhase_of_spatial (isSmoothSpatial_spaceDensity hf)).const_mul _
  have hp : IsSmoothPhase n fun ξ : PhaseTorus ↦
      ⟪polarisation f ξ.1, orientationVec ξ.2⟫ / Real.pi := by
    have hq (j : Fin 2) := (isSmoothPhase_of_spatial (isSmoothSpatial_polarisation_coord hf j)).mul
      (isSmoothPhase_orientationVec_coord n j)
    rw [show (fun ξ : PhaseTorus ↦ ⟪polarisation f ξ.1, orientationVec ξ.2⟫ / Real.pi) = fun ξ ↦
        Real.pi⁻¹ * ((polarisation f ξ.1).ofLp 0 * (orientationVec ξ.2).ofLp 0 +
          (polarisation f ξ.1).ofLp 1 * (orientationVec ξ.2).ofLp 1) from
      funext fun ξ ↦ by rw [inner_vec_orientationVec]; ring]
    exact ((hq 0).add (hq 1)).const_mul _
  rw [angularRemainder_def]; exact (hf.sub hρ).sub hp

/-- The higher-harmonic remainder `angularRemainder f` has vanishing angular integral at every
spatial point `x`. -/
theorem integral_angularRemainder_angle {f : PhaseTorus → ℝ} (hf : Continuous f)
    (x : SpatialTorus) : (∫ θ : AngleCircle, angularRemainder f (x, θ)) = 0 := by
  have hfx := cont_angle_slice hf x; simp_rw [angularRemainder_apply]
  rw [int_sub_c (cont_sub hfx continuous_const)
      (cont_div Real.pi (cont_inner_const (polarisation f x))),
    int_sub_c hfx continuous_const, integral_const, volume_real_angleCircle_univ, smul_eq_mul,
    ← spaceDensity_apply, integral_div, integral_inner_orientationVec, zero_div]
  field_simp [Real.two_pi_pos.ne']; ring

/-- The higher-harmonic remainder `angularRemainder f` is angularly orthogonal to both
coordinates of `orientationVec` at every spatial point `x`. -/
theorem integral_angularRemainder_mul_orientationVec {f : PhaseTorus → ℝ} (hf : Continuous f)
    (x : SpatialTorus) (j : Fin 2) :
    (∫ θ : AngleCircle, angularRemainder f (x, θ) * (orientationVec θ).ofLp j) = 0 := by
  have he := continuous_orientationVec_coord j
  have hp : (∫ θ : AngleCircle, (⟪polarisation f x, orientationVec θ⟫ / Real.pi) *
      (orientationVec θ).ofLp j) = (polarisation f x).ofLp j := by
    rw [show (fun θ : AngleCircle ↦ (⟪polarisation f x, orientationVec θ⟫ / Real.pi) *
        (orientationVec θ).ofLp j) = fun θ ↦ Real.pi⁻¹ *
        (⟪polarisation f x, orientationVec θ⟫ * (orientationVec θ).ofLp j) from funext fun _ ↦
      by ring, integral_const_mul, integral_inner_orientationVec_mul_coord]
    field_simp [Real.pi_ne_zero]
  rw [show (fun θ : AngleCircle ↦ angularRemainder f (x, θ) * (orientationVec θ).ofLp j) = fun θ ↦
      (f (x, θ) * (orientationVec θ).ofLp j - spaceDensity f x / (2 * Real.pi) *
        (orientationVec θ).ofLp j) - (⟪polarisation f x, orientationVec θ⟫ / Real.pi) *
        (orientationVec θ).ofLp j from funext fun θ ↦ by rw [angularRemainder_apply]; ring,
    int_sub_c (cont_sub (cont_mul (cont_angle_slice hf x) he) (cont_cmul _ he))
      (cont_mul (cont_div Real.pi (cont_inner_const _)) he),
    int_sub_c (cont_mul (cont_angle_slice hf x) he) (cont_cmul _ he),
    integral_const_mul, integral_orientationVec_coord j, mul_zero, sub_zero, hp,
    ← polarisation_apply_coord, sub_self]

private lemma integral_sq_angleCircle_ortho_decomp (c : ℝ) (v : Vec2) {u : AngleCircle → ℝ}
    (hu : Continuous u) (hu0 : (∫ θ : AngleCircle, u θ) = 0)
    (hu1 : ∀ j : Fin 2, (∫ θ : AngleCircle, u θ * (orientationVec θ).ofLp j) = 0) :
    (∫ θ : AngleCircle, (c / (2 * Real.pi) + ⟪v, orientationVec θ⟫ / Real.pi + u θ) ^ 2) =
      c ^ 2 / (2 * Real.pi) + ‖v‖ ^ 2 / Real.pi + ∫ θ : AngleCircle, u θ ^ 2 := by
  let a₀ := c / (2 * Real.pi); have ha₁ := cont_div Real.pi (cont_inner_const v)
  have hc01 : (∫ θ : AngleCircle, a₀ * (⟪v, orientationVec θ⟫ / Real.pi)) = 0 := by
    rw [show (fun θ ↦ a₀ * (⟪v, orientationVec θ⟫ / Real.pi)) = fun θ ↦
        (a₀ / Real.pi) * ⟪v, orientationVec θ⟫ from funext fun _ ↦ by ring,
      integral_const_mul, integral_inner_orientationVec, mul_zero]
  have hc1u : (∫ θ : AngleCircle, (⟪v, orientationVec θ⟫ / Real.pi) * u θ) = 0 := by
    have hci (j : Fin 2) :=
      cont_cmul (v.ofLp j / Real.pi) (cont_mul hu (continuous_orientationVec_coord j))
    rw [show (fun θ ↦ (⟪v, orientationVec θ⟫ / Real.pi) * u θ) = fun θ ↦
        (v.ofLp 0 / Real.pi) * (u θ * (orientationVec θ).ofLp 0) +
          (v.ofLp 1 / Real.pi) * (u θ * (orientationVec θ).ofLp 1) from funext fun θ ↦ by
      rw [inner_vec_orientationVec]; ring, int_add_c (hci 0) (hci 1), integral_const_mul,
      integral_const_mul, hu1 0, hu1 1]; ring
  have hc01u : (∫ θ : AngleCircle, (a₀ + ⟪v, orientationVec θ⟫ / Real.pi) * u θ) = 0 := by
    rw [show (fun θ ↦ (a₀ + ⟪v, orientationVec θ⟫ / Real.pi) * u θ) = fun θ ↦
        a₀ * u θ + (⟪v, orientationVec θ⟫ / Real.pi) * u θ from funext fun _ ↦ by ring,
      int_add_c (cont_cmul a₀ hu) (cont_mul ha₁ hu), integral_const_mul, hu0, hc1u]; ring
  have ha₁_sq : (∫ θ : AngleCircle, (⟪v, orientationVec θ⟫ / Real.pi) ^ 2) = ‖v‖ ^ 2 / Real.pi := by
    rw [show (fun θ ↦ (⟪v, orientationVec θ⟫ / Real.pi) ^ 2) = fun θ ↦
        (Real.pi ^ 2)⁻¹ * ⟪v, orientationVec θ⟫ ^ 2 from funext fun _ ↦ by ring,
      integral_const_mul, integral_sq_inner_orientationVec]; field_simp [Real.pi_ne_zero]
  rw [int_sq_add_orth (cont_add continuous_const ha₁) hu hc01u,
    int_sq_add_orth continuous_const ha₁ hc01, integral_const, volume_real_angleCircle_univ,
    smul_eq_mul, ha₁_sq]
  dsimp only [a₀]; field_simp [Real.pi_ne_zero]

private lemma continuous_polarisation_cont {f : PhaseTorus → ℝ} (hf : Continuous f) :
    Continuous (polarisation f) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j ↦ by
    simp_rw [polarisation_apply_coord]
    exact continuous_integral_angle (cont_mul hf ((continuous_orientationVec_coord j).comp
      continuous_snd)))

/-- Exact `L²(Υ)` Pythagorean identity for the angular Fourier decomposition
`f = ρ/(2π) + ⟨p, e(θ)⟩/π + g`. -/
theorem phaseL2Sq_eq_ortho_decomp {f : PhaseTorus → ℝ} (hf : Continuous f) :
    phaseL2Sq f = (∫ x : SpatialTorus, spaceDensity f x ^ 2) / (2 * Real.pi) +
      (∫ x : SpatialTorus, ‖polarisation f x‖ ^ 2) / Real.pi +
      phaseL2Sq (angularRemainder f) := by
  have hc_ρ : Continuous (spaceDensity f) := by
    rw [spaceDensity_def]; exact continuous_integral_angle hf
  have hc_p := continuous_polarisation_cont hf
  have hc_g : Continuous (angularRemainder f) := by
    rw [angularRemainder_def]
    exact (hf.sub ((cont_fst_comp hc_ρ).div_const _)).sub (cont_div Real.pi
      (Continuous.inner (cont_fst_comp hc_p) (continuous_orientationVec.comp continuous_snd)))
  rw [phaseL2Sq_apply, phaseL2Sq_apply, integral_phaseTorus_eq (cont_sq hf),
    integral_phaseTorus_eq (cont_sq hc_g)]
  simp_rw [fun x : SpatialTorus ↦ show (∫ θ : AngleCircle, f (x, θ) ^ 2) =
      spaceDensity f x ^ 2 / (2 * Real.pi) + ‖polarisation f x‖ ^ 2 / Real.pi +
        ∫ θ : AngleCircle, angularRemainder f (x, θ) ^ 2 from by
    rw [show (fun θ : AngleCircle ↦ f (x, θ) ^ 2) = fun θ ↦ (spaceDensity f x / (2 * Real.pi) +
        ⟪polarisation f x, orientationVec θ⟫ / Real.pi + angularRemainder f (x, θ)) ^ 2 from
      funext fun θ ↦ by rw [angularRemainder_apply]; ring]
    exact integral_sq_angleCircle_ortho_decomp _ _ (cont_angle_slice hc_g x)
      (integral_angularRemainder_angle hf x) (integral_angularRemainder_mul_orientationVec hf x)]
  rw [int_add_c (cont_add (cont_div (2 * Real.pi) (cont_sq hc_ρ))
      (cont_div Real.pi (cont_sq hc_p.norm))) (continuous_integral_angle (cont_sq hc_g)),
    int_add_c (cont_div (2 * Real.pi) (cont_sq hc_ρ)) (cont_div Real.pi (cont_sq hc_p.norm)),
    integral_div, integral_div]

/-- Exact `L²(Υ)` Pythagorean identity for the spatial gradient `∇_x f`. -/
theorem integral_norm_sq_phaseGradX_eq_ortho_decomp {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f) :
    (∫ ξ : PhaseTorus, ‖phaseGradX f ξ‖ ^ 2) =
      (∫ x : SpatialTorus, ‖spatialGrad (spaceDensity f) x‖ ^ 2) / (2 * Real.pi) +
        (∫ x : SpatialTorus, ∑ j : Fin 2,
          ‖spatialGrad (fun z ↦ (polarisation f z).ofLp j) x‖ ^ 2) / Real.pi +
        ∫ ξ : PhaseTorus, ‖phaseGradX (angularRemainder f) ξ‖ ^ 2 := by
  have hg1 := isSmoothPhase_angularRemainder hf
  have hρ0 : spaceDensity (angularRemainder f) = fun _ ↦ 0 :=
    funext fun z ↦ by rw [spaceDensity_apply, integral_angularRemainder_angle hf.continuous z]
  have hp0 (j : Fin 2) : (fun z ↦ (polarisation (angularRemainder f) z).ofLp j) = fun _ ↦ 0 :=
    funext fun z ↦ by
      rw [polarisation_apply_coord, integral_angularRemainder_mul_orientationVec hf.continuous z j]
  have hgrad_decomp (i : Fin 2) (x : SpatialTorus) (θ : AngleCircle) :
      (phaseGradX f (x, θ)).ofLp i = torusPartDeriv (spaceDensity f) i x / (2 * Real.pi) +
        ⟪WithLp.toLp 2 fun j ↦ torusPartDeriv (fun z ↦ (polarisation f z).ofLp j) i x,
          orientationVec θ⟫ / Real.pi + (phaseGradX (angularRemainder f) (x, θ)).ofLp i := by
    have h3 (j : Fin 2) :=
      contDiff_torusLift_const_mul ((orientationVec θ).ofLp j / Real.pi) (cd_pol hf j)
    have hfθ := (isSmoothSpatial_iff 1 _).mp (hf.spatialSlice θ)
    rw [phaseGradX_apply_coord (angularRemainder f) (x, θ) i, show (fun z : SpatialTorus ↦
        angularRemainder f (z, θ)) = fun z ↦ f (z, θ) - spaceDensity f z / (2 * Real.pi) -
        ((orientationVec θ).ofLp 0 / Real.pi * (polarisation f z).ofLp 0 +
          (orientationVec θ).ofLp 1 / Real.pi * (polarisation f z).ofLp 1) from funext fun z ↦
        by rw [angularRemainder_apply, inner_vec_orientationVec]; ring,
      torusPartDeriv_sub (contDiff_torusLift_sub hfθ (cd_div_const (cd_rho hf) _))
        (contDiff_torusLift_add (h3 0) (h3 1)),
      torusPartDeriv_sub hfθ (cd_div_const (cd_rho hf) _), torusPartDeriv_add (h3 0) (h3 1),
      torusPartDeriv_div_const, torusPartDeriv_const_mul, torusPartDeriv_const_mul,
      ← phaseGradX_apply_coord f (x, θ) i, inner_vec_orientationVec]; ring
  have hslice (x : SpatialTorus) : (∫ θ : AngleCircle, ‖phaseGradX f (x, θ)‖ ^ 2) =
      ‖spatialGrad (spaceDensity f) x‖ ^ 2 / (2 * Real.pi) +
        (∑ j : Fin 2, ‖spatialGrad (fun z ↦ (polarisation f z).ofLp j) x‖ ^ 2) / Real.pi +
        ∫ θ : AngleCircle, ‖phaseGradX (angularRemainder f) (x, θ)‖ ^ 2 := by
    have hterm (i : Fin 2) : (∫ θ : AngleCircle, (phaseGradX f (x, θ)).ofLp i ^ 2) =
        torusPartDeriv (spaceDensity f) i x ^ 2 / (2 * Real.pi) +
          (∑ j : Fin 2, torusPartDeriv (fun z ↦ (polarisation f z).ofLp j) i x ^ 2) /
            Real.pi + ∫ θ : AngleCircle, (phaseGradX (angularRemainder f) (x, θ)).ofLp i ^ 2 := by
      let v : Vec2 := WithLp.toLp 2 fun j ↦ torusPartDeriv (fun z ↦ (polarisation f z).ofLp j) i x
      have hu0 : (∫ θ : AngleCircle, (phaseGradX (angularRemainder f) (x, θ)).ofLp i) = 0 := by
        rw [← torusPartDeriv_spaceDensity hg1 i x, hρ0, torusPartDeriv_const]
      have hu1 (j : Fin 2) : (∫ θ : AngleCircle,
          (phaseGradX (angularRemainder f) (x, θ)).ofLp i * (orientationVec θ).ofLp j) = 0 := by
        rw [← torusPartDeriv_polarisation_coord hg1 i j x, hp0 j, torusPartDeriv_const]
      rw [show (fun θ : AngleCircle ↦ (phaseGradX f (x, θ)).ofLp i ^ 2) = fun θ ↦
          (torusPartDeriv (spaceDensity f) i x / (2 * Real.pi) + ⟪v, orientationVec θ⟫ / Real.pi +
            (phaseGradX (angularRemainder f) (x, θ)).ofLp i) ^ 2 from funext fun θ ↦ by
          rw [hgrad_decomp i x θ],
        integral_sq_angleCircle_ortho_decomp _ _
          (cont_angle_slice (continuous_phaseGradX_coord hg1 i) x) hu0 hu1, norm_sq_vec2]
    simp_rw [norm_sq_vec2]
    rw [integral_finsetSum Finset.univ fun i _ ↦ int_cpt
        (cont_sq (cont_angle_slice (continuous_phaseGradX_coord hf i) x)),
      integral_finsetSum Finset.univ fun i _ ↦ int_cpt
        (cont_sq (cont_angle_slice (continuous_phaseGradX_coord hg1 i) x))]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div, spatialGrad_apply_coord]
    rw [Finset.sum_comm (f := fun j i ↦ torusPartDeriv (fun z ↦ (polarisation f z).ofLp j) i x ^ 2)]
  have hc_gradp (j : Fin 2) : Continuous (spatialGrad (fun z ↦ (polarisation f z).ofLp j)) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
      simp_rw [spatialGrad_apply_coord]; exact continuous_torusPartDeriv (cd_pol hf j) i)
  rw [integral_phaseTorus_eq (cont_sq (continuous_phaseGradX_self hf).norm),
    integral_phaseTorus_eq (cont_sq (continuous_phaseGradX_self hg1).norm)]
  simp_rw [hslice]
  have hiρ := cont_div (2 * Real.pi) (cont_sq (continuous_spatialGrad_spaceDensity_self hf).norm)
  have hip := cont_div Real.pi
    (continuous_finsetSum Finset.univ fun j _ ↦ cont_sq (hc_gradp j).norm)
  rw [int_add_c (cont_add hiρ hip)
      (continuous_integral_angle (cont_sq (continuous_phaseGradX_self hg1).norm)),
    int_add_c hiρ hip, integral_div, integral_div]

/-- Exact `L²(Υ)` Pythagorean identity for the angular derivative `∂_θ f`. -/
theorem integral_sq_phaseDerivTheta_eq_ortho_decomp {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 1 f) :
    (∫ ξ : PhaseTorus, phaseDerivTheta f ξ ^ 2) =
      (∫ x : SpatialTorus, ‖polarisation f x‖ ^ 2) / Real.pi +
        ∫ ξ : PhaseTorus, phaseDerivTheta (angularRemainder f) ξ ^ 2 := by
  have hg1 := isSmoothPhase_angularRemainder hf
  have hslice (x : SpatialTorus) : (∫ θ : AngleCircle, phaseDerivTheta f (x, θ) ^ 2) =
      ‖polarisation f x‖ ^ 2 / Real.pi +
        ∫ θ : AngleCircle, phaseDerivTheta (angularRemainder f) (x, θ) ^ 2 := by
    let v : Vec2 := WithLp.toLp 2 ![(polarisation f x).ofLp 1, -(polarisation f x).ofLp 0]
    have hv_norm : ‖v‖ ^ 2 = ‖polarisation f x‖ ^ 2 := by
      simp only [norm_sq_vec2, Fin.sum_univ_two, v]; simp; ring
    have hθ_dec (θ : AngleCircle) : phaseDerivTheta f (x, θ) =
        ⟪v, orientationVec θ⟫ / Real.pi + phaseDerivTheta (angularRemainder f) (x, θ) := by
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
      rw [phaseDerivTheta_apply, phaseDerivTheta_apply, addCircleDeriv_coe, addCircleDeriv_coe]
      have hd_sub := (((hf.angleSlice x).differentiable one_ne_zero s).hasDerivAt.sub_const
          (spaceDensity f x / (2 * Real.pi))).sub ((((Real.hasDerivAt_cos s).const_mul
          ((polarisation f x).ofLp 0)).add ((Real.hasDerivAt_sin s).const_mul
          ((polarisation f x).ofLp 1))).div_const Real.pi)
      rw [show (fun r : ℝ ↦ angularRemainder f (x, (r : AngleCircle))) = ((fun r : ℝ ↦
          f (x, (r : AngleCircle)) - spaceDensity f x / (2 * Real.pi)) - fun r : ℝ ↦
          ((fun y ↦ (polarisation f x).ofLp 0 * Real.cos y) +
            fun y ↦ (polarisation f x).ofLp 1 * Real.sin y) r / Real.pi) from funext fun r ↦ by
          simp [angularRemainder_apply, inner_vec_orientationVec, orientationVec_coe_zero,
            orientationVec_coe_one],
        hd_sub.deriv, inner_vec_orientationVec]
      simp [v, orientationVec_coe_zero, orientationVec_coe_one]; ring
    have hu0 : (∫ θ : AngleCircle, phaseDerivTheta (angularRemainder f) (x, θ)) = 0 := by
      simp_rw [phaseDerivTheta_apply]; exact integral_addCircleDeriv_eq_zero (hg1.angleSlice x)
    have hu1 (j : Fin 2) : (∫ θ : AngleCircle,
        phaseDerivTheta (angularRemainder f) (x, θ) * (orientationVec θ).ofLp j) = 0 := by
      rw [show (fun θ ↦ phaseDerivTheta (angularRemainder f) (x, θ) * (orientationVec θ).ofLp j) =
          fun θ ↦ (orientationVec θ).ofLp j *
            addCircleDeriv (fun ψ ↦ angularRemainder f (x, ψ)) θ from
        funext fun θ ↦ by rw [phaseDerivTheta_apply, mul_comm],
        integral_mul_addCircleDeriv (contDiff_orientationVec_coe_coord j) (hg1.angleSlice x)]
      have hed (k : Fin 2) (θ : AngleCircle) :
          addCircleDeriv (fun ψ ↦ (orientationVec ψ).ofLp k) θ =
            if k = 0 then -(orientationVec θ).ofLp 1 else (orientationVec θ).ofLp 0 := by
        obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
        rw [addCircleDeriv_coe]; fin_cases k <;> simp [orientationVec_coe_zero,
          orientationVec_coe_one]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, hed, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide]
      · simp_rw [neg_mul, integral_neg, mul_comm _ (angularRemainder f (x, _)),
          integral_angularRemainder_mul_orientationVec hf.continuous x 1, neg_zero]
      · simp_rw [mul_comm _ (angularRemainder f (x, _)),
          integral_angularRemainder_mul_orientationVec hf.continuous x 0, neg_zero]
    have hdec := integral_sq_angleCircle_ortho_decomp 0 v
      (cont_angle_slice (continuous_phaseDerivTheta hg1) x) hu0 hu1
    simp only [zero_div, zero_pow two_ne_zero, zero_add, hv_norm] at hdec
    rw [show (fun θ : AngleCircle ↦ phaseDerivTheta f (x, θ) ^ 2) = fun θ ↦
        (⟪v, orientationVec θ⟫ / Real.pi + phaseDerivTheta (angularRemainder f) (x, θ)) ^ 2 from
      funext fun θ ↦ by rw [hθ_dec θ], hdec]
  rw [integral_phaseTorus_eq (cont_sq (continuous_phaseDerivTheta hf)),
    integral_phaseTorus_eq (cont_sq (continuous_phaseDerivTheta hg1))]
  simp_rw [hslice]
  rw [int_add_c (cont_div Real.pi (cont_sq (continuous_polarisation_self hf).norm))
      (continuous_integral_angle (cont_sq (continuous_phaseDerivTheta hg1))), integral_div]

/-- Exact `L²(Υ)` quadratic form identity for the symmetrized linearized operator `L_i^S`:
`⟨L_i^S f, f⟩ = -α_i ‖∇_x f‖² - ‖∂_θ f‖² - (γ_i / (2π)) ‖∇_x ρ‖² + (β_i / π) ∫_Ω ⟨∇_x ρ, p⟩`. -/
theorem phaseInner_symmetricLinearizedOp_self (De : ℝ → ℝ) (Pe φ : ℝ) (idx : LocalModelIndex)
    {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f) :
    phaseInner (symmetricLinearizedOp De Pe φ idx f) f =
      -alphaCoeff De idx φ * (∫ ξ : PhaseTorus, ‖phaseGradX f ξ‖ ^ 2) -
        (∫ ξ : PhaseTorus, phaseDerivTheta f ξ ^ 2) -
        (gammaCoeff φ idx / (2 * Real.pi)) *
          (∫ x : SpatialTorus, ‖spatialGrad (spaceDensity f) x‖ ^ 2) +
        (betaCoeff Pe φ idx / Real.pi) *
          (∫ x : SpatialTorus, ⟪spatialGrad (spaceDensity f) x, polarisation f x⟫) := by
  have hf1 := hf.of_le one_le_two
  have hI_lapX : phaseInner (phaseLaplacianX f) f = -∫ ξ : PhaseTorus, ‖phaseGradX f ξ‖ ^ 2 := by
    rw [phaseInner_apply,
      integral_phaseTorus_eq_symm (cont_mul (continuous_phaseLaplacianX hf) hf.continuous)]
    simp_rw [fun θ : AngleCircle ↦ show (∫ x : SpatialTorus, phaseLaplacianX f (x, θ) * f (x, θ)) =
        -∫ x : SpatialTorus, ‖phaseGradX f (x, θ)‖ ^ 2 from by
      rw [show (fun x ↦ phaseLaplacianX f (x, θ) * f (x, θ)) = fun x ↦ f (x, θ) *
          spatialDiv (fun z ↦ phaseGradX f (z, θ)) x from funext fun x ↦ by
        rw [phaseLaplacianX_eq_spatialDiv, mul_comm],
        integral_mul_spatialDiv ((isSmoothSpatial_iff 1 _).mp (hf1.spatialSlice θ))
          (cd_phaseGradX hf θ)]
      congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [show spatialGrad (fun z ↦ f (z, θ)) x = phaseGradX f (x, θ) by
          ext i; simp [spatialGrad_apply_coord, phaseGradX_apply_coord],
          real_inner_self_eq_norm_sq])]
    rw [integral_neg, ← integral_phaseTorus_eq_symm (cont_sq (continuous_phaseGradX_self hf1).norm)]
  have hI_lapθ : phaseInner (phaseLaplacianTheta f) f =
      -∫ ξ : PhaseTorus, phaseDerivTheta f ξ ^ 2 := by
    rw [phaseInner_apply,
      integral_phaseTorus_eq (cont_mul (continuous_phaseLaplacianTheta hf) hf.continuous)]
    simp_rw [fun x : SpatialTorus ↦ show (∫ θ : AngleCircle, phaseLaplacianTheta f (x, θ) *
        f (x, θ)) = -∫ θ : AngleCircle, phaseDerivTheta f (x, θ) ^ 2 from by
      rw [show (fun θ ↦ phaseLaplacianTheta f (x, θ) * f (x, θ)) = fun θ ↦
          f (x, θ) * addCircleDeriv (fun ψ ↦ phaseDerivTheta f (x, ψ)) θ from funext fun θ ↦ by
          rw [phaseLaplacianTheta_apply, mul_comm]; simp_rw [phaseDerivTheta_apply],
        integral_mul_addCircleDeriv (hf1.angleSlice x)
          ((isSmoothPhase_phaseDerivTheta hf le_rfl).angleSlice x)]
      congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by
        dsimp only; rw [phaseDerivTheta_apply, sq])]
    rw [integral_neg, ← integral_phaseTorus_eq (cont_sq (continuous_phaseDerivTheta hf1))]
  have hI_p : phaseInner (fun ξ ↦ spatialDiv (polarisation f) ξ.1) f =
      -∫ x : SpatialTorus, ⟪spatialGrad (spaceDensity f) x, polarisation f x⟫ := by
    rw [phaseInner_spatial_left (continuous_spatialDiv_polarisation hf1) hf.continuous,
      show (fun x ↦ spatialDiv (polarisation f) x * spaceDensity f x) = fun x ↦
        spaceDensity f x * spatialDiv (polarisation f) x from funext fun _ ↦ mul_comm _ _,
      integral_mul_spatialDiv (cd_rho hf1) (cd_pol hf1)]
  have hI_advρ : phaseInner (fun ξ ↦
      phaseDivX (fun η ↦ spaceDensity f η.1 • orientationVec η.2) ξ) f =
      ∫ x : SpatialTorus, ⟪spatialGrad (spaceDensity f) x, polarisation f x⟫ := by
    rw [phaseInner_phaseDivX_spaceDensity_orientationVec hf1 hf1, phaseInner_comm f _,
      hI_p, neg_neg]
  have hI_gradρ : phaseInner (fun ξ ↦ spatialDiv (spatialGrad (spaceDensity f)) ξ.1) f =
      -∫ x : SpatialTorus, ‖spatialGrad (spaceDensity f) x‖ ^ 2 := by
    rw [phaseInner_spatial_left (continuous_spatialDiv_spatialGrad_spaceDensity hf) hf.continuous,
      show (fun x ↦ spatialDiv (spatialGrad (spaceDensity f)) x * spaceDensity f x) = fun x ↦
        spaceDensity f x * spatialDiv (spatialGrad (spaceDensity f)) x from
        funext fun _ ↦ mul_comm _ _, integral_mul_spatialDiv (cd_rho hf1) (cd_gradRho hf),
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_self_eq_norm_sq _)]
  have hcA := cont_cmul (alphaCoeff De idx φ) (continuous_phaseLaplacianX hf)
  have hcB := cont_cmul (betaCoeff Pe φ idx / (2 * Real.pi))
    (continuous_phaseDivX_spaceDensity_orientationVec hf1)
  have hcC := cont_cmul (-(betaCoeff Pe φ idx / (2 * Real.pi)))
    (cont_fst_comp (continuous_spatialDiv_polarisation hf1))
  have hcD := cont_cmul (gammaCoeff φ idx / (2 * Real.pi))
    (cont_fst_comp (continuous_spatialDiv_spatialGrad_spaceDensity hf))
  rw [show symmetricLinearizedOp De Pe φ idx f = fun ξ ↦
      ((alphaCoeff De idx φ * phaseLaplacianX f ξ + (betaCoeff Pe φ idx / (2 * Real.pi)) *
        phaseDivX (fun η ↦ spaceDensity f η.1 • orientationVec η.2) ξ) +
        (-(betaCoeff Pe φ idx / (2 * Real.pi)) * spatialDiv (polarisation f) ξ.1)) +
        (gammaCoeff φ idx / (2 * Real.pi)) * spatialDiv (spatialGrad (spaceDensity f)) ξ.1 +
        phaseLaplacianTheta f ξ from funext fun ξ ↦ by
      rw [symmetricLinearizedOp_apply, phaseDivX_symmetric_expand _ _ _ hf ξ]; ring,
    phaseInner_add_left (cont_add (cont_add (cont_add hcA hcB) hcC) hcD)
      (continuous_phaseLaplacianTheta hf) hf.continuous,
    phaseInner_add_left (cont_add (cont_add hcA hcB) hcC) hcD hf.continuous,
    phaseInner_add_left (cont_add hcA hcB) hcC hf.continuous,
    phaseInner_add_left hcA hcB hf.continuous, phaseInner_const_mul_left,
    phaseInner_const_mul_left, phaseInner_const_mul_left, phaseInner_const_mul_left,
    hI_lapX, hI_advρ, hI_p, hI_gradρ, hI_lapθ]
  field_simp [Real.pi_ne_zero]; ring

/-! ### Rescaled `AngleCircle` Poincaré–Wirtinger, sharp coercivity, and Theorem 3.4 -/

private lemma integral_angleCircle_eq_two_pi_mul_unitAddCircle {h : AngleCircle → ℝ} :
    (∫ θ : AngleCircle, h θ) = (2 * Real.pi) * ∫ t : UnitAddCircle, h
      (AddCircle.equivAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero Real.two_pi_pos.ne' t) := by
  let e := AddCircle.equivAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero Real.two_pi_pos.ne'
  have h1 := AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 h; rw [zero_add] at h1
  rw [← UnitAddCircle.intervalIntegral_preimage 0 (fun t : UnitAddCircle ↦ h (e t)), zero_add,
    intervalIntegral.integral_congr fun s _ ↦ show h (e (s : UnitAddCircle)) =
      h ((2 * Real.pi * s : ℝ) : AngleCircle) from by
        dsimp only [e]; rw [AddCircle.equivAddCircle_apply_mk]
        exact congrArg (fun r : ℝ ↦ h (r : AngleCircle)) (by ring),
    intervalIntegral.integral_comp_mul_left (fun r : ℝ ↦ h (r : AngleCircle))
      Real.two_pi_pos.ne', mul_zero, mul_one, smul_eq_mul, h1,
    mul_inv_cancel_left₀ Real.two_pi_pos.ne']

/-- Sharp `L²` Poincaré–Wirtinger inequality on `AngleCircle = ℝ / (2πℤ)`:
`∫_0^{2π} (u(θ) - (2π)⁻¹ ∫_0^{2π} u)² dθ ≤ ∫_0^{2π} (∂_θ u(θ))² dθ`. -/
theorem integral_angleCircle_sub_integral_sq_le {u : AngleCircle → ℝ}
    (hu : ContDiff ℝ 1 fun s : ℝ ↦ u (s : AngleCircle)) :
    (∫ θ : AngleCircle, (u θ - (2 * Real.pi)⁻¹ * ∫ ψ : AngleCircle, u ψ) ^ 2) ≤
      ∫ θ : AngleCircle, addCircleDeriv u θ ^ 2 := by
  let e := AddCircle.equivAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero Real.two_pi_pos.ne'
  have he_coe : ∀ r : ℝ, e (r : UnitAddCircle) = ((2 * Real.pi * r : ℝ) : AngleCircle) := by
    intro r; dsimp only [e]; rw [AddCircle.equivAddCircle_apply_mk]
    exact congrArg ((↑) : ℝ → AngleCircle) (by ring)
  let f : UnitAddCircle → ℝ := fun t ↦ u (e t)
  have hf_cd : ContDiff ℝ 1 fun s : ℝ ↦ f (s : UnitAddCircle) := by
    rw [show (fun s : ℝ ↦ f (s : UnitAddCircle)) = (fun r : ℝ ↦ u (r : AngleCircle)) ∘
        (fun s : ℝ ↦ 2 * Real.pi * s) from funext fun s ↦ by
      dsimp only [f]; rw [he_coe, Function.comp_apply]]
    exact hu.comp (contDiff_const.mul contDiff_id)
  have hmean : (∫ s : UnitAddCircle, f s) = (2 * Real.pi)⁻¹ * ∫ ψ : AngleCircle, u ψ := by
    rw [integral_angleCircle_eq_two_pi_mul_unitAddCircle (h := u)]
    exact (inv_mul_cancel_left₀ Real.two_pi_pos.ne' (∫ t : UnitAddCircle, f t)).symm
  have hderiv (t : UnitAddCircle) : deriv (fun s : ℝ ↦ f (t + (s : UnitAddCircle))) 0 =
      2 * Real.pi * addCircleDeriv u (e t) := by
    obtain ⟨r₀, rfl⟩ := QuotientAddGroup.mk_surjective t
    have harg : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * r₀ + 2 * Real.pi * s) (2 * Real.pi) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)).const_add (2 * Real.pi * r₀)
    have hu_diff : HasDerivAt (fun q : ℝ ↦ u (q : AngleCircle))
        (addCircleDeriv u ((2 * Real.pi * r₀ : ℝ) : AngleCircle)) (2 * Real.pi * r₀) := by
      rw [addCircleDeriv_coe]; exact (hu.differentiable one_ne_zero _).hasDerivAt
    rw [show (fun s : ℝ ↦ f ((r₀ : UnitAddCircle) + (s : UnitAddCircle))) =
        (fun q : ℝ ↦ u (q : AngleCircle)) ∘ (fun s : ℝ ↦ 2 * Real.pi * r₀ + 2 * Real.pi * s) from
      funext fun s ↦ by
        dsimp only [f]
        rw [← QuotientAddGroup.mk_add, he_coe, Function.comp_apply, mul_add]]
    simpa only [he_coe r₀, mul_comm] using (hu_diff.comp_of_eq (0 : ℝ) harg (by ring)).deriv
  rw [integral_angleCircle_eq_two_pi_mul_unitAddCircle, ← hmean,
    integral_angleCircle_eq_two_pi_mul_unitAddCircle (h := fun θ ↦ addCircleDeriv u θ ^ 2)]
  exact mul_le_mul_of_nonneg_left ((integral_unitAddCircle_sub_integral_sq_le hf_cd).trans_eq <| by
    simp_rw [hderiv, mul_pow, integral_const_mul]; field_simp [Real.two_pi_pos.ne']; rfl)
    Real.two_pi_pos.le

private lemma phaseL2Sq_angularRemainder_le {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f) :
    phaseL2Sq (angularRemainder f) ≤
      ∫ ξ : PhaseTorus, phaseDerivTheta (angularRemainder f) ξ ^ 2 := by
  have hg1 := isSmoothPhase_angularRemainder hf
  rw [phaseL2Sq_apply, integral_phaseTorus_eq (cont_sq hg1.continuous),
    integral_phaseTorus_eq (cont_sq (continuous_phaseDerivTheta hg1))]
  refine integral_mono (int_cpt (cont_sq hg1.continuous)).integral_prod_left
    (int_cpt (cont_sq (continuous_phaseDerivTheta hg1))).integral_prod_left fun x ↦ ?_
  have hp := integral_angleCircle_sub_integral_sq_le (u := fun θ ↦ angularRemainder f (x, θ))
    (by simpa using hg1.angleSlice x)
  rw [integral_angularRemainder_angle hf.continuous x, mul_zero] at hp
  simpa only [sub_zero, phaseDerivTheta_apply] using hp

private lemma integral_sq_spaceDensity_le {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f)
    (hzero : (∫ ξ : PhaseTorus, f ξ) = 0) :
    4 * Real.pi ^ 2 * ∫ x : SpatialTorus, spaceDensity f x ^ 2 ≤
      ∫ x : SpatialTorus, ‖spatialGrad (spaceDensity f) x‖ ^ 2 := by
  have hp := integral_sub_integral_sq_le_sum_torusPartDeriv_sq (cd_rho hf)
  simp_rw [integral_spaceDensity_eq hf.continuous, hzero, sub_zero, show ∀ x : SpatialTorus,
    (∑ i : Fin 2, torusPartDeriv (spaceDensity f) i x ^ 2) = ‖spatialGrad (spaceDensity f) x‖ ^ 2
    from fun x ↦ by rw [EuclideanSpace.norm_sq_eq]; simp [spatialGrad_apply_coord]] at hp
  have h4 := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 4 * Real.pi ^ 2)
  rwa [← mul_assoc, show 4 * Real.pi ^ 2 * (1 / (2 * Real.pi) ^ 2) = 1 from by
    field_simp [Real.pi_ne_zero]; ring, one_mul] at h4

private lemma ofLp_integral_spatialTorus (p : SpatialTorus → Vec2) (hp : Continuous p) (j : Fin 2) :
    (∫ x : SpatialTorus, p x).ofLp j = ∫ x : SpatialTorus, (p x).ofLp j :=
  ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (int_cpt hp)).symm

private lemma integral_norm_sq_polarisation_decomp {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f) :
    let p₀ : Vec2 := ∫ x : SpatialTorus, polarisation f x
    (∫ x : SpatialTorus, ‖polarisation f x‖ ^ 2) =
      ‖p₀‖ ^ 2 + ∫ x : SpatialTorus, ‖polarisation f x - p₀‖ ^ 2 := by
  intro p₀; have hc_p := continuous_polarisation_self hf
  have hc_sub : Continuous fun x : SpatialTorus ↦ polarisation f x - p₀ :=
    hc_p.sub continuous_const
  have hcross : (∫ x : SpatialTorus, ⟪p₀, polarisation f x - p₀⟫) = 0 := by
    rw [show (fun x ↦ ⟪p₀, polarisation f x - p₀⟫) = fun x ↦ innerSL ℝ p₀ (polarisation f x - p₀)
        from funext fun _ ↦ rfl, (innerSL ℝ p₀).integral_comp_comm (int_cpt hc_sub),
      integral_sub (int_cpt hc_p) (integrable_const _), integral_const,
      volume_real_spatialTorus_univ, one_smul, sub_self, map_zero]
  have hc2 := cont_cmul 2 ((continuous_const : Continuous fun _ ↦ p₀).inner hc_sub)
  rw [show (fun x : SpatialTorus ↦ ‖polarisation f x‖ ^ 2) = fun x ↦
      ‖p₀‖ ^ 2 + (2 * ⟪p₀, polarisation f x - p₀⟫ + ‖polarisation f x - p₀‖ ^ 2) from
      funext fun x ↦ by
        have hx := norm_add_sq_real p₀ (polarisation f x - p₀); rw [add_sub_cancel] at hx; linarith,
    int_add_c continuous_const (cont_add hc2 (cont_sq hc_sub.norm)),
    int_add_c hc2 (cont_sq hc_sub.norm), integral_const, volume_real_spatialTorus_univ,
    smul_eq_mul, one_mul, integral_const_mul, hcross, mul_zero, zero_add]

private lemma integral_norm_sq_polarisation_sub_mean_le {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 1 f) :
    let p₀ : Vec2 := ∫ x : SpatialTorus, polarisation f x
    4 * Real.pi ^ 2 * ∫ x : SpatialTorus, ‖polarisation f x - p₀‖ ^ 2 ≤
      ∫ x : SpatialTorus, ∑ j : Fin 2,
        ‖spatialGrad (fun z ↦ (polarisation f z).ofLp j) x‖ ^ 2 := by
  intro p₀; have hc_p := continuous_polarisation_self hf
  have hcj (j : Fin 2) : Continuous fun x : SpatialTorus ↦ (polarisation f x - p₀).ofLp j :=
    (continuous_apply j).comp (PiLp.continuous_ofLp 2 _ |>.comp (hc_p.sub continuous_const))
  have hcoord (j : Fin 2) :
      4 * Real.pi ^ 2 * ∫ x : SpatialTorus, (polarisation f x - p₀).ofLp j ^ 2 ≤
        ∫ x : SpatialTorus, ∑ i : Fin 2,
          torusPartDeriv (fun z ↦ (polarisation f z).ofLp j) i x ^ 2 := by
    have hp := integral_sub_integral_sq_le_sum_torusPartDeriv_sq (cd_pol hf j)
    rw [(ofLp_integral_spatialTorus (polarisation f) hc_p j).symm] at hp
    have h4 := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 4 * Real.pi ^ 2)
    rwa [← mul_assoc, show 4 * Real.pi ^ 2 * (1 / (2 * Real.pi) ^ 2) = 1 from by
      field_simp [Real.pi_ne_zero]; ring, one_mul] at h4
  rw [show (fun x : SpatialTorus ↦ ‖polarisation f x - p₀‖ ^ 2) = fun x ↦ ∑ j : Fin 2,
        (polarisation f x - p₀).ofLp j ^ 2 from funext fun x ↦ by
      rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs],
    show (fun x : SpatialTorus ↦ ∑ j : Fin 2,
        ‖spatialGrad (fun z ↦ (polarisation f z).ofLp j) x‖ ^ 2) = fun x ↦ ∑ j : Fin 2,
        ∑ i : Fin 2, torusPartDeriv (fun z ↦ (polarisation f z).ofLp j) i x ^ 2 from
      funext fun x ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [EuclideanSpace.norm_sq_eq]; simp_rw [spatialGrad_apply_coord, Real.norm_eq_abs, sq_abs],
    integral_finsetSum Finset.univ fun j _ ↦ int_cpt (cont_sq (hcj j)),
    integral_finsetSum Finset.univ fun j _ ↦ int_cpt (continuous_finsetSum _ fun i _ ↦
      cont_sq (continuous_torusPartDeriv (cd_pol hf j) i)), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ hcoord j

private lemma integral_inner_spatialGrad_spaceDensity_polarisation_eq {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 1 f) :
    let p₀ : Vec2 := ∫ x : SpatialTorus, polarisation f x
    (∫ x : SpatialTorus, ⟪spatialGrad (spaceDensity f) x, polarisation f x⟫) =
      ∫ x : SpatialTorus, ⟪spatialGrad (spaceDensity f) x, polarisation f x - p₀⟫ := by
  intro p₀; have hc_gradρ := continuous_spatialGrad_spaceDensity_self hf
  have hc_psub : Continuous fun x : SpatialTorus ↦ polarisation f x - p₀ :=
    (continuous_polarisation_self hf).sub continuous_const
  have hp0 : (∫ x : SpatialTorus, ⟪spatialGrad (spaceDensity f) x, p₀⟫) = 0 := by
    rw [show (fun x ↦ ⟪spatialGrad (spaceDensity f) x, p₀⟫) = fun x ↦
        innerSL ℝ p₀ (spatialGrad (spaceDensity f) x) from
        funext fun x ↦ (real_inner_comm (spatialGrad (spaceDensity f) x) p₀).symm,
      (innerSL ℝ p₀).integral_comp_comm (int_cpt hc_gradρ),
      show (∫ x : SpatialTorus, spatialGrad (spaceDensity f) x) = 0 from by
        ext i; rw [ofLp_integral_spatialTorus _ hc_gradρ i]
        simp_rw [spatialGrad_apply_coord]; exact integral_torusPartDeriv_eq_zero (cd_rho hf) i,
      map_zero]
  rw [show (fun x : SpatialTorus ↦ ⟪spatialGrad (spaceDensity f) x, polarisation f x⟫) = fun x ↦
      ⟪spatialGrad (spaceDensity f) x, p₀⟫ + ⟪spatialGrad (spaceDensity f) x,
        polarisation f x - p₀⟫ from funext fun x ↦ by rw [← inner_add_right, add_sub_cancel],
    int_add_c (hc_gradρ.inner continuous_const) (hc_gradρ.inner hc_psub), hp0, zero_add]

private lemma abs_integral_inner_le_sqrt_mul_sqrt {u v : SpatialTorus → Vec2} (hu : Continuous u)
    (hv : Continuous v) : |∫ x : SpatialTorus, ⟪u x, v x⟫| ≤
      Real.sqrt (∫ x : SpatialTorus, ‖u x‖ ^ 2) * Real.sqrt (∫ x : SpatialTorus, ‖v x‖ ^ 2) := by
  set A := ∫ x, ‖u x‖ ^ 2; set B := ∫ x, ‖v x‖ ^ 2; set C := ∫ x, ⟪u x, v x⟫
  have hAnn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hBnn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad (t : ℝ) : 0 ≤ A - 2 * t * C + t ^ 2 * B := by
    have hnn : 0 ≤ ∫ x : SpatialTorus, ‖u x - t • v x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    rw [show (fun x : SpatialTorus ↦ ‖u x - t • v x‖ ^ 2) = fun x ↦
        (‖u x‖ ^ 2 - 2 * t * ⟪u x, v x⟫) + t ^ 2 * ‖v x‖ ^ 2 from funext fun x ↦ by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring,
      int_add_c (cont_sub (cont_sq hu.norm) (cont_cmul _ (hu.inner hv)))
        (cont_cmul _ (cont_sq hv.norm)),
      int_sub_c (cont_sq hu.norm) (cont_cmul _ (hu.inner hv)),
      integral_const_mul, integral_const_mul] at hnn; exact hnn
  by_cases hB0 : B = 0
  · have hC0 : C = 0 := by_contra fun hne ↦ by
      have h := hquad ((A + 1) / (2 * C)); rw [hB0, mul_zero, add_zero] at h
      have hs : 2 * ((A + 1) / (2 * C)) * C = A + 1 := by field_simp [mul_ne_zero two_ne_zero hne]
      linarith
    simp [hC0, hB0]
  · have hBp : 0 < B := lt_of_le_of_ne hBnn (Ne.symm hB0)
    have h := hquad (C / B); have : 2 * (C / B) * C - (C / B) ^ 2 * B = C ^ 2 / B := by
      field_simp [hBp.ne']; ring
    calc |C| = Real.sqrt (C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
      _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt ((div_le_iff₀ hBp).mp (by linarith))
      _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hAnn B

/-- Sharp explicit coercivity rate
`κ(α, β, γ) = min(1, (2(α + γ)(1 + 4π² α) - β²) / (2(α + γ) + 4(1 + 4π² α)))`
for the symmetrized linearized operator `L_i^S`. -/
def coerciveRate (α β γ : ℝ) : ℝ :=
  min 1 ((2 * (α + γ) * (1 + 4 * Real.pi ^ 2 * α) - β ^ 2) /
    (2 * (α + γ) + 4 * (1 + 4 * Real.pi ^ 2 * α)))

theorem coerciveRate_def (α β γ : ℝ) :
    coerciveRate α β γ = min 1 ((2 * (α + γ) * (1 + 4 * Real.pi ^ 2 * α) - β ^ 2) /
      (2 * (α + γ) + 4 * (1 + 4 * Real.pi ^ 2 * α))) := by rfl

@[simp, grind =] theorem coerciveRate_apply (α β γ : ℝ) :
    coerciveRate α β γ = min 1 ((2 * (α + γ) * (1 + 4 * Real.pi ^ 2 * α) - β ^ 2) /
      (2 * (α + γ) + 4 * (1 + 4 * Real.pi ^ 2 * α))) := by rfl

/-- Strict positivity of `coerciveRate α β γ` under `0 ≤ α`, `0 < α + γ`, and
`β² < 2 (α + γ)(1 + 4π² α)`. -/
theorem coerciveRate_pos {α β γ : ℝ} (hα : 0 ≤ α) (hαγ : 0 < α + γ)
    (hdisc : β ^ 2 < 2 * (α + γ) * (1 + 4 * Real.pi ^ 2 * α)) : 0 < coerciveRate α β γ := by
  rw [coerciveRate_apply]; have h1 : 0 < 1 + 4 * Real.pi ^ 2 * α := by positivity
  exact lt_min zero_lt_one (div_pos (by linarith) (by linarith))

private lemma quad_form_coercive_bound {α β γ GR₂ Posc : ℝ} (hα : 0 ≤ α) (hαγ : 0 < α + γ)
    (hdisc : β ^ 2 < 2 * (α + γ) * (1 + 4 * Real.pi ^ 2 * α))
    (hGR₂ : 0 ≤ GR₂) (hPosc : 0 ≤ Posc) :
    ((2 * (α + γ) * (1 + 4 * Real.pi ^ 2 * α) - β ^ 2) /
      (2 * (α + γ) + 4 * (1 + 4 * Real.pi ^ 2 * α))) * (GR₂ + Posc) ≤
      ((α + γ) / 2) * GR₂ - |β| * (Real.sqrt GR₂ * Real.sqrt Posc) +
        (1 + 4 * Real.pi ^ 2 * α) * Posc := by
  set A := (α + γ) / 2; set C := 1 + 4 * Real.pi ^ 2 * α
  set c := (2 * (α + γ) * C - β ^ 2) / (2 * (α + γ) + 4 * C)
  have hAC : 0 < A ∧ 0 < C := ⟨by dsimp only [A]; linarith, by dsimp only [C]; positivity⟩
  have hden : 2 * (α + γ) + 4 * C = 4 * (A + C) := by dsimp only [A]; ring
  have hc_lt_A : c < A := by
    rw [show c = (2 * (α + γ) * C - β ^ 2) / (4 * (A + C)) from by dsimp only [c]; rw [hden],
      div_lt_iff₀ (by positivity)]
    have : 2 * (α + γ) * C - β ^ 2 ≤ 4 * A * C := by dsimp only [A]; nlinarith [sq_nonneg β]
    nlinarith [sq_nonneg A, hAC.1]
  set u := A - c; set v := C - c
  have hdisc_uv : 4 * u * v - |β| ^ 2 = 4 * c ^ 2 := by
    have : 4 * c * (A + C) = 4 * A * C - |β| ^ 2 := by
      dsimp only [c]; rw [hden, sq_abs]; field_simp [show A + C ≠ 0 by positivity]
      dsimp only [A]; ring
    dsimp only [u, v]; nlinarith
  have hsq : 0 ≤ 4 * u * (u * GR₂ - |β| * (Real.sqrt GR₂ * Real.sqrt Posc) + v * Posc) := by
    rw [← show (2 * u * Real.sqrt GR₂ - |β| * Real.sqrt Posc) ^ 2 + (4 * u * v - |β| ^ 2) * Posc =
        4 * u * (u * GR₂ - |β| * (Real.sqrt GR₂ * Real.sqrt Posc) + v * Posc) from by
      calc _ = 4 * u ^ 2 * (Real.sqrt GR₂ ^ 2) - 4 * u * |β| * (Real.sqrt GR₂ * Real.sqrt Posc) +
              |β| ^ 2 * (Real.sqrt Posc ^ 2) + (4 * u * v - |β| ^ 2) * Posc := by ring
        _ = _ := by rw [Real.sq_sqrt hGR₂, Real.sq_sqrt hPosc]; ring, hdisc_uv]; positivity
  have huv := nonneg_of_mul_nonneg_right hsq (by linarith); dsimp only [u, v] at huv; linarith

/-- Sharp `L²(Υ)` coercivity of `symmetricLinearizedOp`: whenever `0 ≤ α_i`, `0 < α_i + γ_i`,
and `β_i² < 2 (α_i + γ_i)(1 + 4π² α_i)`, every `C²` zero-mean profile satisfies
`⟨L_i^S f, f⟩ ≤ -coerciveRate α_i β_i γ_i * ‖f‖²_{L²(Υ)}`. -/
theorem phaseInner_symmetricLinearizedOp_le_neg_coerciveRate (De : ℝ → ℝ) (Pe φ : ℝ)
    (idx : LocalModelIndex) (hα : 0 ≤ alphaCoeff De idx φ)
    (hαγ : 0 < alphaCoeff De idx φ + gammaCoeff φ idx)
    (hdisc : betaCoeff Pe φ idx ^ 2 <
      2 * (alphaCoeff De idx φ + gammaCoeff φ idx) * (1 + 4 * Real.pi ^ 2 * alphaCoeff De idx φ))
    {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f) (hzero : (∫ ξ : PhaseTorus, f ξ) = 0) :
    phaseInner (symmetricLinearizedOp De Pe φ idx f) f ≤
      -coerciveRate (alphaCoeff De idx φ) (betaCoeff Pe φ idx) (gammaCoeff φ idx) *
        phaseL2Sq f := by
  have hf1 := hf.of_le one_le_two
  set α := alphaCoeff De idx φ; set β := betaCoeff Pe φ idx; set γ := gammaCoeff φ idx
  set p₀ : Vec2 := ∫ x : SpatialTorus, polarisation f x
  set R₂ := ∫ x, spaceDensity f x ^ 2; set GR₂ := ∫ x, ‖spatialGrad (spaceDensity f) x‖ ^ 2
  set P₀ := ‖p₀‖ ^ 2; set Posc := ∫ x, ‖polarisation f x - p₀‖ ^ 2
  set GP₂ := ∫ x, ∑ j : Fin 2, ‖spatialGrad (fun z ↦ (polarisation f z).ofLp j) x‖ ^ 2
  set G₂ := phaseL2Sq (angularRemainder f)
  set GGx := ∫ ξ, ‖phaseGradX (angularRemainder f) ξ‖ ^ 2
  set GGθ := ∫ ξ, phaseDerivTheta (angularRemainder f) ξ ^ 2
  set Cross := ∫ x, ⟪spatialGrad (spaceDensity f) x, polarisation f x - p₀⟫
  have hR₂_poinc := integral_sq_spaceDensity_le hf1 hzero
  have hP_poinc := integral_norm_sq_polarisation_sub_mean_le hf1
  have hG_poinc := phaseL2Sq_angularRemainder_le hf1
  have hGGx_nn : 0 ≤ GGx := integral_nonneg fun _ ↦ sq_nonneg _
  have hR₂_nn : 0 ≤ R₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hGR₂_nn : 0 ≤ GR₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hPosc_nn : 0 ≤ Posc := integral_nonneg fun _ ↦ sq_nonneg _
  have hCross_bd : β * Cross ≤ |β| * (Real.sqrt GR₂ * Real.sqrt Posc) :=
    (le_abs_self _).trans_eq (abs_mul _ _) |>.trans (mul_le_mul_of_nonneg_left
      (abs_integral_inner_le_sqrt_mul_sqrt (continuous_spatialGrad_spaceDensity_self hf1)
        ((continuous_polarisation_self hf1).sub continuous_const)) (abs_nonneg _))
  set A := (α + γ) / 2; set C := 1 + 4 * Real.pi ^ 2 * α
  set c := (2 * (α + γ) * C - β ^ 2) / (2 * (α + γ) + 4 * C)
  have hc_pos : 0 < c := by dsimp only [c, C]; exact div_pos (by linarith) (by positivity)
  have hquad := quad_form_coercive_bound hα hαγ hdisc hGR₂_nn hPosc_nn
  have hL2 : phaseL2Sq f = R₂ / (2 * Real.pi) + (P₀ + Posc) / Real.pi + G₂ := by
    rw [phaseL2Sq_eq_ortho_decomp hf.continuous, integral_norm_sq_polarisation_decomp hf1]
  have hE : phaseInner (symmetricLinearizedOp De Pe φ idx f) f =
      -(A / Real.pi * GR₂ + α / Real.pi * GP₂ + Posc / Real.pi - β / Real.pi * Cross +
        P₀ / Real.pi + (α * GGx + GGθ)) := by
    rw [phaseInner_symmetricLinearizedOp_self De Pe φ idx hf,
      integral_norm_sq_phaseGradX_eq_ortho_decomp hf1,
      integral_sq_phaseDerivTheta_eq_ortho_decomp hf1, integral_norm_sq_polarisation_decomp hf1,
      integral_inner_spatialGrad_spaceDensity_polarisation_eq hf1]
    change -α * (GR₂ / (2 * Real.pi) + GP₂ / Real.pi + GGx) - ((P₀ + Posc) / Real.pi + GGθ) -
      γ / (2 * Real.pi) * GR₂ + β / Real.pi * Cross = _; dsimp only [A]; ring
  have hC_lower : c * (4 * Real.pi ^ 2 * R₂ + Posc) ≤
      A * GR₂ + α * (4 * Real.pi ^ 2 * Posc) + Posc - β * Cross := by
    change c * (GR₂ + Posc) ≤ A * GR₂ - |β| * (Real.sqrt GR₂ * Real.sqrt Posc) + C * Posc at hquad
    dsimp only [C] at hquad; nlinarith
  have hC_div : c * (R₂ / (2 * Real.pi) + Posc / Real.pi) ≤
      A / Real.pi * GR₂ + α / Real.pi * GP₂ + Posc / Real.pi - β / Real.pi * Cross := by
    have hpi2 : (1 : ℝ) ≤ 8 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    have hR₂_8 : R₂ / (2 * Real.pi) ≤ 4 * Real.pi ^ 2 * R₂ / Real.pi := by
      rw [show 4 * Real.pi ^ 2 * R₂ / Real.pi = (8 * Real.pi ^ 2 * R₂) / (2 * Real.pi) by
        field_simp [Real.pi_ne_zero]; ring]
      exact div_le_div_of_nonneg_right (by nlinarith) Real.two_pi_pos.le
    have hGP := mul_le_mul_of_nonneg_left hP_poinc (div_nonneg hα Real.pi_pos.le)
    have h1 := mul_le_mul_of_nonneg_left (add_le_add_right hR₂_8 (Posc / Real.pi)) hc_pos.le
    have h2 := div_le_div_of_nonneg_right hC_lower Real.pi_pos.le
    linarith [show c * (4 * Real.pi ^ 2 * R₂ / Real.pi + Posc / Real.pi) =
      c * (4 * Real.pi ^ 2 * R₂ + Posc) / Real.pi by ring,
      show (A * GR₂ + α * (4 * Real.pi ^ 2 * Posc) + Posc - β * Cross) / Real.pi =
      A / Real.pi * GR₂ + α / Real.pi * (4 * Real.pi ^ 2 * Posc) + Posc / Real.pi -
        β / Real.pi * Cross by ring]
  have hκ_eq : coerciveRate α β γ = min 1 c := coerciveRate_apply α β γ
  have hAB : coerciveRate α β γ * (P₀ / Real.pi + G₂) ≤ P₀ / Real.pi + (α * GGx + GGθ) := by
    have h1 := mul_le_mul_of_nonneg_right (hκ_eq ▸ min_le_left 1 c) (add_nonneg
      (div_nonneg (sq_nonneg ‖p₀‖) Real.pi_pos.le) (phaseL2Sq_nonneg (angularRemainder f)))
    linarith [mul_nonneg hα hGGx_nn]
  have hC_κ := mul_le_mul_of_nonneg_right (hκ_eq ▸ min_le_right 1 c)
    (add_nonneg (div_nonneg hR₂_nn Real.two_pi_pos.le) (div_nonneg hPosc_nn Real.pi_pos.le))
  rw [hE, hL2, show -coerciveRate α β γ * (R₂ / (2 * Real.pi) + (P₀ + Posc) / Real.pi + G₂) =
      -(coerciveRate α β γ * (R₂ / (2 * Real.pi) + Posc / Real.pi)) -
        coerciveRate α β γ * (P₀ / Real.pi + G₂) by ring]; linarith

private lemma canonicalDe_coeffs_pos (idx : LocalModelIndex) {φ : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 1) :
    0 ≤ alphaCoeff canonicalDe idx φ ∧ 0 < alphaCoeff canonicalDe idx φ + gammaCoeff φ idx := by
  have h1φ : 0 < 1 - φ := by linarith [hφ.2]
  cases idx <;> simp only [alphaCoeff_model2, alphaCoeff_model3, alphaCoeff_model4,
    gammaCoeff_model2, gammaCoeff_model3, gammaCoeff_model4, canonicalDe_apply]
  exacts [⟨sq_nonneg _, by positivity⟩, ⟨h1φ.le, by linarith [hφ.1]⟩, ⟨h1φ.le, by linarith⟩]

/-- Positivity of `coerciveRate` for `canonicalDe` on `φ ∈ (0, 1)` and `0 ≤ Pe < criticalPe`. -/
theorem coerciveRate_canonicalDe_pos (idx : LocalModelIndex) {Pe φ : ℝ} (hPe : 0 ≤ Pe)
    (hφ : φ ∈ Ioo (0 : ℝ) 1) (hlt : Pe < criticalPe idx φ) :
    0 < coerciveRate (alphaCoeff canonicalDe idx φ) (betaCoeff Pe φ idx) (gammaCoeff φ idx) :=
  let ⟨hα, hαγ⟩ := canonicalDe_coeffs_pos idx hφ
  coerciveRate_pos hα hαγ ((lt_criticalPe_iff idx hPe hφ).mp hlt)

/-- Sharp `L²(Υ)` coercivity of `symmetricLinearizedOp canonicalDe` throughout the entire
subcritical region `φ ∈ (0, 1)` and `0 ≤ Pe < criticalPe idx φ`. -/
theorem phaseInner_symmetricLinearizedOp_le_neg_below_criticalPe (idx : LocalModelIndex) {Pe φ : ℝ}
    (hPe : 0 ≤ Pe) (hφ : φ ∈ Ioo (0 : ℝ) 1) (hlt : Pe < criticalPe idx φ)
    {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f) (hzero : (∫ ξ : PhaseTorus, f ξ) = 0) :
    phaseInner (symmetricLinearizedOp canonicalDe Pe φ idx f) f ≤
      -coerciveRate (alphaCoeff canonicalDe idx φ) (betaCoeff Pe φ idx) (gammaCoeff φ idx) *
        phaseL2Sq f :=
  let ⟨hα, hαγ⟩ := canonicalDe_coeffs_pos idx hφ
  phaseInner_symmetricLinearizedOp_le_neg_coerciveRate canonicalDe Pe φ idx hα hαγ
    ((lt_criticalPe_iff idx hPe hφ).mp hlt) hf hzero

private lemma isQuotientMap_timePhase : IsQuotientMap (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦
    (p.1, ((fun i ↦ (p.2.1 i : UnitAddCircle), (p.2.2 : AngleCircle)) : PhaseTorus))) :=
  (IsOpenQuotientMap.id.prodMap
    (isOpenQuotientMap_coe.prodMap QuotientAddGroup.isOpenQuotientMap_mk)).isQuotientMap

private lemma continuous_uncurry_of_joint_lift {f : ℝ → PhaseTorus → ℝ}
    (hcd : ContDiff ℝ 1 (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦ phaseLift (f p.1) p.2)) :
    Continuous (Function.uncurry f) :=
  isQuotientMap_timePhase.continuous_iff.2 <| by
    simpa only [Function.comp_def, Function.uncurry, phaseLift_apply] using hcd.continuous

private lemma continuous_uncurry_deriv_of_joint_lift {R : (PhaseTorus → ℝ) → PhaseTorus → ℝ}
    {f : ℝ → PhaseTorus → ℝ} (hsol : IsClassicalSolution R f)
    (hcd : ContDiff ℝ 1 (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦ phaseLift (f p.1) p.2)) :
    Continuous (fun p : ℝ × PhaseTorus ↦ R (f p.1) p.2) := by
  rw [isClassicalSolution_iff] at hsol; refine isQuotientMap_timePhase.continuous_iff.2 ?_
  let Φ : ℝ × ((Fin 2 → ℝ) × ℝ) → ℝ := fun p ↦ phaseLift (f p.1) p.2
  rw [show ((fun p : ℝ × PhaseTorus ↦ R (f p.1) p.2) ∘ fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦
      (p.1, ((fun i ↦ (p.2.1 i : UnitAddCircle), (p.2.2 : AngleCircle)) : PhaseTorus))) =
      fun p ↦ fderiv ℝ Φ p (1, 0) from funext fun p ↦
    ((by simpa only [Function.comp_def, Φ, phaseLift_apply] using hsol p.1 _ :
      HasDerivAt (Φ ∘ fun s : ℝ ↦ (s, p.2)) (R (f p.1) _) p.1)).unique
      ((hcd.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)))]
  exact (hcd.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Total integral of `linearizedOp De Pe φ idx f` over `PhaseTorus` vanishes for every `C²`
profile `f`. -/
theorem integral_linearizedOp_eq_zero (De : ℝ → ℝ) (Pe φ : ℝ) (idx : LocalModelIndex)
    {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f) :
    (∫ ξ : PhaseTorus, linearizedOp De Pe φ idx f ξ) = 0 := by
  have hf1 := hf.of_le one_le_two
  have hS_cont := continuous_symmetricLinearizedOp De Pe φ idx hf
  have hAS_cont := continuous_antisymmetricLinearizedOp Pe φ idx hf1
  have hAS_0 : (∫ ξ : PhaseTorus, antisymmetricLinearizedOp Pe φ idx f ξ) = 0 := by
    have hp1 : polarisation (fun _ : PhaseTorus ↦ (1 : ℝ)) = fun _ ↦ 0 :=
      funext fun _ ↦ by ext i; simp [polarisation_apply_coord]
    have hAS1 : antisymmetricLinearizedOp Pe φ idx (fun _ : PhaseTorus ↦ (1 : ℝ)) = fun _ ↦ 0 := by
      ext ξ; cases idx <;> simp [hp1, advectionOp_apply, spaceDensity_apply, phaseDivX_apply,
        spatialDiv_apply, torusPartDeriv_apply]
    have hsk := phaseInner_antisymmetricLinearizedOp_skew Pe φ idx hf1 (IsSmoothPhase.const 1 1)
    rw [phaseInner_apply, hAS1] at hsk; simp_rw [phaseInner_apply, mul_one, mul_zero] at hsk
    simpa [integral_zero] using hsk
  have hS_0 : (∫ ξ : PhaseTorus, symmetricLinearizedOp De Pe φ idx f ξ) = 0 := by
    let F : PhaseTorus → Vec2 := fun η ↦ alphaCoeff De idx φ • phaseGradX f η +
      (betaCoeff Pe φ idx / (2 * Real.pi)) • (spaceDensity f η.1 • orientationVec η.2 -
        polarisation f η.1) +
      (gammaCoeff φ idx / (2 * Real.pi)) • spatialGrad (spaceDensity f) η.1
    have hdivF : Continuous (phaseDivX F) := by
      rw [show phaseDivX F = fun ξ ↦ symmetricLinearizedOp De Pe φ idx f ξ -
          phaseLaplacianTheta f ξ from funext fun ξ ↦ by rw [symmetricLinearizedOp_apply]; ring]
      exact hS_cont.sub (continuous_phaseLaplacianTheta hf)
    have hF0 (θ : AngleCircle) : (∫ x : SpatialTorus, phaseDivX F (x, θ)) = 0 := by
      simp_rw [phaseDivX_eq_spatialDiv]
      exact integral_spatialDiv_eq_zero fun i ↦ by
        simpa [F] using contDiff_torusLift_add (contDiff_torusLift_add
          (contDiff_torusLift_const_mul _ (cd_phaseGradX hf θ i)) (contDiff_torusLift_const_mul _
          (contDiff_torusLift_sub (contDiff_torusLift_mul_const (cd_rho hf1) _) (cd_pol hf1 i))))
          (contDiff_torusLift_const_mul _ (cd_gradRho hf i))
    have hθ0 (x : SpatialTorus) : (∫ θ : AngleCircle, phaseLaplacianTheta f (x, θ)) = 0 := by
      rw [show (fun θ : AngleCircle ↦ phaseLaplacianTheta f (x, θ)) =
          addCircleDeriv (fun ψ ↦ phaseDerivTheta f (x, ψ)) from funext fun θ ↦ by
        rw [phaseLaplacianTheta_apply]; simp_rw [phaseDerivTheta_apply]]
      exact integral_addCircleDeriv_eq_zero
        (by simpa using (isSmoothPhase_phaseDerivTheta (m := 1) hf (by norm_num)).angleSlice x)
    rw [show symmetricLinearizedOp De Pe φ idx f = fun ξ ↦
        phaseDivX F ξ + phaseLaplacianTheta f ξ from
        funext (symmetricLinearizedOp_apply De Pe φ idx f),
      int_add_c hdivF (continuous_phaseLaplacianTheta hf), integral_phaseTorus_eq_symm hdivF,
      integral_phaseTorus_eq (continuous_phaseLaplacianTheta hf)]
    simp_rw [hF0, hθ0, integral_zero, add_zero]
  rw [show linearizedOp De Pe φ idx f = fun ξ ↦
      symmetricLinearizedOp De Pe φ idx f ξ + antisymmetricLinearizedOp Pe φ idx f ξ from
      funext (linearizedOp_eq_symmetricLinearizedOp_add_antisymmetric De Pe φ idx hf),
    int_add_c hS_cont hAS_cont, hS_0, hAS_0, add_zero]

/-- Mass conservation along classical solutions of the linearized PDE `∂_t f = L_i f`. -/
theorem integral_linearizedOp_solution_eq_initial (De : ℝ → ℝ) (Pe φ : ℝ) (idx : LocalModelIndex)
    {f : ℝ → PhaseTorus → ℝ} (hsol : IsClassicalSolution (linearizedOp De Pe φ idx) f)
    (hcd : ContDiff ℝ 1 (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦ phaseLift (f p.1) p.2))
    (hf2 : ∀ s, IsSmoothPhase 2 (f s)) (t : ℝ) :
    (∫ ξ : PhaseTorus, f t ξ) = ∫ ξ : PhaseTorus, f 0 ξ := by
  have hf_cont := continuous_uncurry_of_joint_lift hcd
  have hL_cont := continuous_uncurry_deriv_of_joint_lift hsol hcd
  have hint (s : ℝ) : HasDerivAt (fun r : ℝ ↦ ∫ ξ : PhaseTorus, f r ξ)
      (∫ ξ : PhaseTorus, linearizedOp De Pe φ idx (f s) ξ) s := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set PhaseTorus)))
      |>.exists_bound_of_continuousOn hL_cont.continuousOn (s := Icc (s - 1) (s + 1) ×ˢ univ)
    rw [isClassicalSolution_iff] at hsol
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Icc_mem_nhds (a := s - 1) (b := s + 1) (by linarith) (by linarith))
      (Filter.Eventually.of_forall fun r ↦
        (hf_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (int_cpt (hf_cont.comp (continuous_const.prodMk continuous_id)))
      (hL_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ r hr ↦ hM (r, ξ) ⟨hr, trivial⟩) (integrable_const M)
      (Filter.Eventually.of_forall fun ξ r _ ↦ hsol r ξ)).2
  exact is_const_of_deriv_eq_zero (fun s ↦ (hint s).differentiableAt)
    (fun s ↦ by rw [(hint s).deriv, integral_linearizedOp_eq_zero De Pe φ idx (hf2 s)]) t 0

/-- Exponential `L²(Υ)` stability from uniform symmetric coercivity along any zero-mean classical
solution of `∂_t f = L_i f`. -/
theorem phaseL2Sq_linearizedOp_le_exp (De : ℝ → ℝ) (Pe φ : ℝ) (idx : LocalModelIndex) {κ : ℝ}
    (hcoerc : ∀ g : PhaseTorus → ℝ, IsSmoothPhase 2 g → (∫ ξ : PhaseTorus, g ξ) = 0 →
      phaseInner (symmetricLinearizedOp De Pe φ idx g) g ≤ -κ * phaseL2Sq g)
    {f : ℝ → PhaseTorus → ℝ} (hsol : IsClassicalSolution (linearizedOp De Pe φ idx) f)
    (hcd : ContDiff ℝ 1 (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦ phaseLift (f p.1) p.2))
    (hf2 : ∀ s, IsSmoothPhase 2 (f s)) (hzero : (∫ ξ : PhaseTorus, f 0 ξ) = 0)
    {t : ℝ} (ht : 0 ≤ t) : phaseL2Sq (f t) ≤ Real.exp (-2 * κ * t) * phaseL2Sq (f 0) :=
  phaseL2Sq_le_exp_of_symmetric_coercive (LS := symmetricLinearizedOp De Pe φ idx)
    (LAS := antisymmetricLinearizedOp Pe φ idx) hsol (continuous_uncurry_of_joint_lift hcd)
    (continuous_uncurry_deriv_of_joint_lift hsol hcd)
    (fun s ξ ↦ linearizedOp_eq_symmetricLinearizedOp_add_antisymmetric De Pe φ idx (hf2 s) ξ)
    (fun s ↦ continuous_symmetricLinearizedOp De Pe φ idx (hf2 s))
    (fun s ↦ phaseInner_antisymmetricLinearizedOp_skew Pe φ idx
      ((hf2 s).of_le one_le_two) ((hf2 s).of_le one_le_two))
    (fun s _ ↦ hcoerc (f s) (hf2 s)
      ((integral_linearizedOp_solution_eq_initial De Pe φ idx hsol hcd hf2 s).trans hzero)) ht

/-- **Theorem 3.4**: for every Péclet number `Pe`, model `idx`, and
diffusivity `De` continuous at `0` with `De 0 = 1`, there exist `φ₀ > 0` and `κ > 0` such that
for all `φ ∈ [0, φ₀]`, every `C²` zero-mean classical solution of `∂_t f = L_i f` decays
exponentially in `L²(Υ)`: `‖f(t)‖²_{L²(Υ)} ≤ exp(-2 κ t) ‖f(0)‖²_{L²(Υ)}` for all `t ≥ 0`. -/
theorem linearized_homogeneousState_stable_of_small_phi (Pe : ℝ) (idx : LocalModelIndex)
    {De : ℝ → ℝ} (hDe0 : De 0 = 1) (hDe_cont : ContinuousAt De 0) :
    ∃ (φ₀ : ℝ) (κ : ℝ), 0 < φ₀ ∧ 0 < κ ∧
      ∀ φ ∈ Icc (0 : ℝ) φ₀, ∀ f : ℝ → PhaseTorus → ℝ,
        IsClassicalSolution (linearizedOp De Pe φ idx) f →
        ContDiff ℝ 1 (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦ phaseLift (f p.1) p.2) →
        (∀ s, IsSmoothPhase 2 (f s)) → (∫ ξ : PhaseTorus, f 0 ξ) = 0 →
        ∀ t ≥ 0, phaseL2Sq (f t) ≤ Real.exp (-2 * κ * t) * phaseL2Sq (f 0) := by
  let a : ℝ → ℝ := alphaCoeff De idx; let b : ℝ → ℝ := fun φ ↦ betaCoeff Pe φ idx
  let c : ℝ → ℝ := fun φ ↦ gammaCoeff φ idx
  have ha_cont : ContinuousAt a 0 := by
    cases idx
    exacts [hDe_cont.congr (Filter.Eventually.of_forall fun _ ↦ (alphaCoeff_model2 _ _).symm),
      (continuousAt_const.sub continuousAt_id).congr
        (Filter.Eventually.of_forall fun _ ↦ (alphaCoeff_model3 _ _).symm),
      (continuousAt_const.sub continuousAt_id).congr
        (Filter.Eventually.of_forall fun _ ↦ (alphaCoeff_model4 _ _).symm)]
  have hb_cont : ContinuousAt b 0 := by
    cases idx <;> simp only [b, betaCoeff_model2, betaCoeff_model3, betaCoeff_model4] <;> fun_prop
  have hc_cont : ContinuousAt c 0 := by
    cases idx <;>
      simp only [c, gammaCoeff_model2, gammaCoeff_model3, gammaCoeff_model4] <;> fun_prop
  have h0 : a 0 = 1 ∧ b 0 = 0 ∧ c 0 = 0 := by cases idx <;> simp [a, b, c, hDe0]
  let disc : ℝ → ℝ := fun φ ↦ 2 * (a φ + c φ) * (1 + 4 * Real.pi ^ 2 * a φ) - b φ ^ 2
  let rate : ℝ → ℝ := fun φ ↦ coerciveRate (a φ) (b φ) (c φ)
  have hdisc_cont : ContinuousAt disc 0 :=
    ((continuousAt_const.mul (ha_cont.add hc_cont)).mul
      (continuousAt_const.add (continuousAt_const.mul ha_cont))).sub (hb_cont.pow 2)
  have hrate_cont : ContinuousAt rate 0 := continuousAt_const.min
    (hdisc_cont.div ((continuousAt_const.mul (ha_cont.add hc_cont)).add
      (continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul ha_cont))))
      (by simp only [h0.1, h0.2.2]; positivity))
  have hrate0 : 0 < rate 0 := by
    dsimp only [rate]; rw [h0.1, h0.2.1, h0.2.2]
    exact coerciveRate_pos zero_le_one (by norm_num) (by norm_num; positivity)
  have hdisc0 : 0 < disc 0 := by dsimp only [disc]; rw [h0.1, h0.2.1, h0.2.2]; norm_num; positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((ha_cont.eventually (Ici_mem_nhds (by linarith [h0.1] : (0 : ℝ) < a 0))).and
      (((ha_cont.add hc_cont).eventually
        (Ioi_mem_nhds (by simp [h0.1, h0.2.2] : (0 : ℝ) < (a + c) 0))).and
      ((hdisc_cont.eventually (Ioi_mem_nhds hdisc0)).and
      (hrate_cont.eventually (Ici_mem_nhds (by linarith [hrate0] : rate 0 / 2 < rate 0))))))
  refine ⟨δ / 2, rate 0 / 2, half_pos hδ_pos, half_pos hrate0,
    fun φ hφ f hsol hcd hf2 hzero t ht ↦ ?_⟩
  obtain ⟨haφ, hacφ, hdiscφ, hrateφ⟩ := hδ (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hφ.1]; linarith [hφ.2])
  refine phaseL2Sq_linearizedOp_le_exp De Pe φ idx (fun g hg2 hg0 ↦ ?_) hsol hcd hf2 hzero ht
  exact (phaseInner_symmetricLinearizedOp_le_neg_coerciveRate De Pe φ idx haφ hacφ
    (by dsimp only [disc] at hdiscφ; linarith) hg2 hg0).trans
    (mul_le_mul_of_nonneg_right (neg_le_neg hrateφ) (phaseL2Sq_nonneg g))

/-- Exponential `L²(Υ)` linear stability of `linearizedOp canonicalDe` throughout the full
subcritical regime `φ ∈ (0, 1)` and `0 ≤ Pe < criticalPe idx φ`, with explicit exponential decay
rate `coerciveRate (alphaCoeff canonicalDe idx φ) (betaCoeff Pe φ idx) (gammaCoeff φ idx) > 0`. -/
theorem linearized_homogeneousState_stable_below_criticalPe (idx : LocalModelIndex) {Pe φ : ℝ}
    (hPe : 0 ≤ Pe) (hφ : φ ∈ Ioo (0 : ℝ) 1) (hlt : Pe < criticalPe idx φ)
    {f : ℝ → PhaseTorus → ℝ} (hsol : IsClassicalSolution (linearizedOp canonicalDe Pe φ idx) f)
    (hcd : ContDiff ℝ 1 (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦ phaseLift (f p.1) p.2))
    (hf2 : ∀ s, IsSmoothPhase 2 (f s)) (hzero : (∫ ξ : PhaseTorus, f 0 ξ) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    phaseL2Sq (f t) ≤ Real.exp (-2 * coerciveRate (alphaCoeff canonicalDe idx φ)
      (betaCoeff Pe φ idx) (gammaCoeff φ idx) * t) * phaseL2Sq (f 0) :=
  phaseL2Sq_linearizedOp_le_exp canonicalDe Pe φ idx
    (fun _ hg2 hg0 ↦
      phaseInner_symmetricLinearizedOp_le_neg_below_criticalPe idx hPe hφ hlt hg2 hg0)
    hsol hcd hf2 hzero ht

/-! ### Non-vacuity witness and subcritical symmetric eigenvalue negativity converse -/

private lemma linearizedOp_exp_cos_solution (D : ℝ → ℝ) (Pe φ : ℝ) (idx : LocalModelIndex) :
    let f : ℝ → PhaseTorus → ℝ := fun t ξ ↦ Real.exp (-t) * (orientationVec ξ.2).ofLp 0
    (∀ t, spaceDensity (f t) = fun _ ↦ 0) ∧
      (∀ t x, polarisation (f t) x = WithLp.toLp 2 ![Real.pi * Real.exp (-t), 0]) ∧
      IsClassicalSolution (linearizedOp D Pe φ idx) f ∧
      ContDiff ℝ 1 (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦ phaseLift (f p.1) p.2) ∧
      (∀ s, IsSmoothPhase 2 (f s)) ∧
      (∫ ξ : PhaseTorus, f 0 ξ) = 0 ∧
      f 0 ≠ 0 ∧
      0 < phaseL2Sq (f 0) := by
  intro f
  have hρ : ∀ t, spaceDensity (f t) = fun _ ↦ 0 := fun t ↦ funext fun x ↦ by
    rw [spaceDensity_apply]
    change (∫ θ : AngleCircle, Real.exp (-t) * (orientationVec θ).ofLp 0) = 0
    rw [integral_const_mul, integral_orientationVec_coord 0, mul_zero]
  have hp : ∀ t x, polarisation (f t) x = WithLp.toLp 2 ![Real.pi * Real.exp (-t), 0] :=
    fun t x ↦ by
      ext j
      rw [polarisation_apply_coord]
      change (∫ θ : AngleCircle, (Real.exp (-t) * (orientationVec θ).ofLp 0) *
          (orientationVec θ).ofLp j) = _
      simp_rw [mul_assoc, integral_const_mul, integral_orientationVec_mul 0 j]
      fin_cases j <;> simp [mul_comm]
  have hlift_joint : ContDiff ℝ 1 (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦ phaseLift (f p.1) p.2) := by
    have heq : (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦ phaseLift (f p.1) p.2) =
        fun p ↦ Real.exp (-p.1) * Real.cos p.2.2 := funext fun p ↦ by
      simp only [phaseLift_apply, f, orientationVec_coe_zero]
    rw [heq]
    exact (Real.contDiff_exp.comp contDiff_fst.neg).mul
      (Real.contDiff_cos.comp (contDiff_snd.comp contDiff_snd))
  have hsm : ∀ s, IsSmoothPhase 2 (f s) := fun s ↦ by
    rw [isSmoothPhase_iff]
    have heq : phaseLift (f s) = fun q : (Fin 2 → ℝ) × ℝ ↦ Real.exp (-s) * Real.cos q.2 :=
      funext fun q ↦ by simp only [phaseLift_apply, f, orientationVec_coe_zero]
    rw [heq]
    exact contDiff_const.mul (Real.contDiff_cos.comp contDiff_snd)
  have hsol : IsClassicalSolution (linearizedOp D Pe φ idx) f := by
    rw [isClassicalSolution_iff]; intro t ξ
    have hL : linearizedOp D Pe φ idx (f t) ξ = -f t ξ := by
      have hadv : advectionOp (f t) ξ = 0 := by
        rw [advectionOp_apply, phaseDivX_eq_spatialDiv]
        exact spatialDiv_const (f t ξ • orientationVec ξ.2) ξ.1
      have hlapX : phaseLaplacianX (f t) ξ = 0 := by
        rw [phaseLaplacianX_apply]
        exact Finset.sum_eq_zero fun i _ ↦ by
          have hc : (fun z : SpatialTorus ↦ f t (z, ξ.2)) = fun _ ↦ f t ξ := funext fun _ ↦ rfl
          rw [hc, show torusPartDeriv (fun _ : SpatialTorus ↦ f t ξ) i = fun _ ↦ 0 from
            funext (torusPartDeriv_const _ i), torusPartDeriv_const]
      have hflux : phaseDivX (linearizedFlux Pe idx (f t)) ξ = 0 := by
        rw [phaseDivX_eq_spatialDiv]
        have hgradρ : spatialGrad (spaceDensity (f t)) = fun _ ↦ (0 : Vec2) := funext fun z ↦ by
          ext i; rw [spatialGrad_apply_coord, hρ t, torusPartDeriv_const]; rfl
        cases idx
        · have heq : (fun z : SpatialTorus ↦ linearizedFlux Pe .model2 (f t) (z, ξ.2)) =
              fun _ ↦ (0 : Vec2) := funext fun z ↦ by
            simp only [linearizedFlux_model2, hρ t, mul_zero, zero_smul]
          rw [heq, spatialDiv_const]
        · have heq : (fun z : SpatialTorus ↦ linearizedFlux Pe .model3 (f t) (z, ξ.2)) =
              fun _ ↦ (Pe / (2 * Real.pi)) •
                (-WithLp.toLp 2 ![Real.pi * Real.exp (-t), 0]) := funext fun z ↦ by
            rw [linearizedFlux_model3, hgradρ, hρ t, hp t z]; simp
          rw [heq, spatialDiv_const]
        · have heq : (fun z : SpatialTorus ↦ linearizedFlux Pe .model4 (f t) (z, ξ.2)) =
              fun _ ↦ (0 : Vec2) := funext fun z ↦ by
            rw [linearizedFlux_model4, hgradρ, hρ t]; simp
          rw [heq, spatialDiv_const]
      have hlapθ : phaseLaplacianTheta (f t) ξ = -f t ξ := by
        have hd1 : (fun θ : AngleCircle ↦ addCircleDeriv (fun ψ ↦ f t (ξ.1, ψ)) θ) =
            fun θ ↦ Real.exp (-t) * addCircleDeriv (fun ψ ↦ (orientationVec ψ).ofLp 0) θ :=
          funext fun θ ↦ addCircleDeriv_const_mul (Real.exp (-t))
            (fun ψ ↦ (orientationVec ψ).ofLp 0) θ
        rw [phaseLaplacianTheta_apply, hd1, addCircleDeriv_const_mul,
          addCircleDeriv_two_orientationVec 0 ξ.2]
        simp only [f]; ring
      rw [linearizedOp_apply, hadv, hlapX, hflux, hlapθ]; ring
    rw [hL]
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) * (orientationVec ξ.2).ofLp 0)
        (-(Real.exp (-t) * (orientationVec ξ.2).ofLp 0)) t := by
      have hexp := ((hasDerivAt_id t).neg.exp).mul_const ((orientationVec ξ.2).ofLp 0)
      exact hexp.congr_deriv (by simp)
    exact hd
  have hzero : (∫ ξ : PhaseTorus, f 0 ξ) = 0 := by
    rw [← integral_spaceDensity_eq (hsm 0).continuous, hρ 0, integral_zero]
  have hpt : f 0 (0, (0 : AngleCircle)) = 1 := by
    change Real.exp (-0) * (orientationVec ((0 : ℝ) : AngleCircle)).ofLp 0 = 1
    rw [orientationVec_coe_zero]; simp
  have hne : f 0 ≠ 0 := fun h ↦ by
    have := congrFun h (0, (0 : AngleCircle))
    rw [hpt] at this; norm_num at this
  have hl2 : 0 < phaseL2Sq (f 0) := by
    rw [phaseL2Sq_apply]
    refine ((hsm 0).continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (.of_compactSpace _) (fun _ ↦ sq_nonneg _) (x := (0, (0 : AngleCircle))) ?_
    rw [hpt]; norm_num
  exact ⟨hρ, hp, hsol, hlift_joint, hsm, hzero, hne, hl2⟩

/-- Concrete non-vacuity witness for the 2D linearized stability theorems: for every
`idx : LocalModelIndex` and `Pe φ De : ℝ`, the smooth spatially-constant profile
`f(t, (x, θ)) = exp (-t) * cos θ` satisfies `spaceDensity (f t) = 0`,
`polarisation (f t) x = (π exp (-t), 0)`, `∂_t f = linearizedOp ... (f t)`, zero initial mean,
`f 0 ≠ 0`, `0 < phaseL2Sq (f 0)`, and every hypothesis of
`linearized_homogeneousState_stable_of_small_phi` and
`linearized_homogeneousState_stable_below_criticalPe` (at `Pe = 0`, `φ = 1/2`, `De = canonicalDe`).
-/
theorem exists_nonconstant_linearized2D_solution_witness
    (idx : LocalModelIndex) (Pe φ De : ℝ) :
    ∃ f : ℝ → PhaseTorus → ℝ,
      (∀ t, spaceDensity (f t) = fun _ ↦ 0) ∧
      (∀ t x, polarisation (f t) x = WithLp.toLp 2 ![Real.pi * Real.exp (-t), 0]) ∧
      IsClassicalSolution (linearizedOp (fun _ ↦ De) Pe φ idx) f ∧
      IsClassicalSolution (linearizedOp canonicalDe Pe φ idx) f ∧
      ContDiff ℝ 1 (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦ phaseLift (f p.1) p.2) ∧
      (∀ s, IsSmoothPhase 2 (f s)) ∧
      (∫ ξ : PhaseTorus, f 0 ξ) = 0 ∧
      f 0 ≠ 0 ∧
      0 < phaseL2Sq (f 0) ∧
      (canonicalDe 0 = 1 ∧ ContinuousAt canonicalDe 0 ∧
        (0 : ℝ) ≤ 0 ∧ (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ (0 : ℝ) < criticalPe idx (1 / 2) ∧
        IsClassicalSolution (linearizedOp canonicalDe 0 (1 / 2) idx) f) := by
  have h1 := linearizedOp_exp_cos_solution (fun _ ↦ De) Pe φ idx
  have h2 := linearizedOp_exp_cos_solution canonicalDe Pe φ idx
  have h3 := linearizedOp_exp_cos_solution canonicalDe 0 (1 / 2) idx
  have hDe0 : canonicalDe 0 = 1 := by simp [canonicalDe_apply]
  have hDe_cont : ContinuousAt canonicalDe 0 := by
    rw [canonicalDe_def]; fun_prop
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨fun t ξ ↦ Real.exp (-t) * (orientationVec ξ.2).ofLp 0,
    h1.1, h1.2.1, h1.2.2.1, h2.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2,
    ⟨hDe0, hDe_cont, le_rfl, hhalf, criticalPe_pos idx hhalf, h3.2.2.1⟩⟩

/-- Subcritical symmetric eigenvalue negativity converse: for any `idx : LocalModelIndex`,
physical volume fraction `φ ∈ (0, 1]` (with `φ < 1` automatically enforced for Model 2 since
`criticalPe .model2 1 = 0`), subcritical `0 ≤ Pe < criticalPe idx φ`, and nonzero Fourier mode
`(m, n) ≠ (0, 0)`, every real eigenvalue `lam` of `symDispersionPoly` at `μ = symEigenmodeMu m n`
is strictly negative (`lam < 0`). -/
theorem symDispersionEigenvalue_neg_of_lt_criticalPe (idx : LocalModelIndex) {Pe φ : ℝ}
    (hPe : 0 ≤ Pe) (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) (hlt : Pe < criticalPe idx φ)
    {m n : ℤ} (hmn : (m, n) ≠ (0, 0)) {lam : ℝ}
    (hroot : symDispersionPoly (alphaCoeff canonicalDe idx φ) (betaCoeff Pe φ idx)
      (gammaCoeff φ idx) (symEigenmodeMu m n) lam = 0) : lam < 0 := by
  set α := alphaCoeff canonicalDe idx φ
  set β := betaCoeff Pe φ idx
  set γ := gammaCoeff φ idx
  set μ := symEigenmodeMu m n
  have hμ_le : μ ≤ -4 * Real.pi ^ 2 := symEigenmodeMu_le_neg_four_pi_sq hmn
  have hμ_neg : 0 < -μ := by
    have : 0 < 4 * Real.pi ^ 2 := by positivity
    linarith
  have hα : 0 ≤ α := by
    cases idx <;> simp only [α, alphaCoeff_model2, alphaCoeff_model3, alphaCoeff_model4,
      canonicalDe_apply]
    exacts [sq_nonneg _, sub_nonneg.mpr hφ1, sub_nonneg.mpr hφ1]
  have hγ : 0 ≤ γ := by
    cases idx <;> simp only [γ, gammaCoeff_model2, gammaCoeff_model3, gammaCoeff_model4]
    exacts [le_rfl, by linarith, hφ0.le]
  have hdisc : β ^ 2 < 2 * (α + γ) * (1 + 4 * Real.pi ^ 2 * α) := by
    rcases eq_or_lt_of_le hφ1 with rfl | hφ_lt
    · cases idx
      · simp only [criticalPe_model2, criticalPe2_apply, sub_self, mul_zero, zero_mul,
          zero_div] at hlt
        linarith
      · simp only [criticalPe_model3, criticalPe3_apply, sub_self, mul_zero, add_zero, mul_one,
          div_one] at hlt
        simp only [α, β, γ, alphaCoeff_model3, betaCoeff_model3, gammaCoeff_model3, sub_self,
          mul_zero, add_zero, mul_one, one_mul, zero_add]
        have hsq : Pe ^ 2 < Real.sqrt (2 * (1 + 2)) ^ 2 :=
          (sq_lt_sq₀ hPe (Real.sqrt_nonneg _)).mpr hlt
        rw [Real.sq_sqrt (by norm_num)] at hsq; linarith
      · simp only [criticalPe_model4, criticalPe4_apply, sub_self, mul_zero, add_zero,
          div_one] at hlt
        simp only [α, β, γ, alphaCoeff_model4, betaCoeff_model4, gammaCoeff_model4, sub_self,
          mul_zero, add_zero, zero_add]
        have hsq : Pe ^ 2 < (2 * Real.sqrt 2) ^ 2 :=
          (sq_lt_sq₀ hPe (by positivity)).mpr hlt
        rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq; linarith
    · exact (lt_criticalPe_iff idx hPe ⟨hφ0, hφ_lt⟩).mp hlt
  have hαγ : 0 < α + γ := by
    rcases eq_or_lt_of_le hφ1 with rfl | hφ_lt
    · cases idx
      · simp only [criticalPe_model2, criticalPe2_apply, sub_self, mul_zero, zero_mul,
          zero_div] at hlt
        linarith
      · simp only [α, γ, alphaCoeff_model3, gammaCoeff_model3]; linarith
      · simp only [α, γ, alphaCoeff_model4, gammaCoeff_model4]; linarith
    · exact (canonicalDe_coeffs_pos idx ⟨hφ0, hφ_lt⟩).2
  have h1αμ : 1 + 4 * Real.pi ^ 2 * α ≤ 1 - α * μ := by
    have : 4 * Real.pi ^ 2 ≤ -μ := by linarith
    nlinarith
  have hconst_pos : 0 < (-μ) * (2 * (α + γ) * (1 - α * μ) - β ^ 2) := by
    have h2 : 2 * (α + γ) * (1 + 4 * Real.pi ^ 2 * α) ≤ 2 * (α + γ) * (1 - α * μ) :=
      mul_le_mul_of_nonneg_left h1αμ (by linarith)
    exact mul_pos hμ_neg (by linarith)
  by_contra hge
  push Not at hge
  have hlin : 0 ≤ 2 * (1 - 2 * α * μ - μ * γ) * lam := by
    have hc : 0 ≤ 1 - 2 * α * μ - μ * γ := by nlinarith
    exact mul_nonneg (mul_nonneg (by norm_num) hc) hge
  have hq : symDispersionPoly α β γ μ lam = 2 * lam ^ 2 + 2 * (1 - 2 * α * μ - μ * γ) * lam +
      (-μ) * (2 * (α + γ) * (1 - α * μ) - β ^ 2) :=
    symDispersionPoly_eq_quadratic α β γ μ lam
  have hpos : 0 < symDispersionPoly α β γ μ lam := by
    rw [hq]; linarith [sq_nonneg lam]
  linarith

/-- Corollary of `symDispersionEigenvalue_neg_of_lt_criticalPe` in `(Λ, λ)` form: if `Λ` solves
`\eqref{Lambda_def}` for `(m, n) ≠ (0, 0)` and `lam = α_i μ + Λ`, then `lam < 0` below
`criticalPe idx φ`. -/
theorem symDispersionEigenvalue_add_neg_of_lt_criticalPe (idx : LocalModelIndex) {Pe φ : ℝ}
    (hPe : 0 ≤ Pe) (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) (hlt : Pe < criticalPe idx φ)
    {m n : ℤ} (hmn : (m, n) ≠ (0, 0)) {Λ : ℝ}
    (hΛ : 2 * Λ * (1 + Λ) = symEigenmodeMu m n *
      (2 * (1 + Λ) * gammaCoeff φ idx - betaCoeff Pe φ idx ^ 2)) :
    alphaCoeff canonicalDe idx φ * symEigenmodeMu m n + Λ < 0 := by
  refine symDispersionEigenvalue_neg_of_lt_criticalPe idx hPe hφ0 hφ1 hlt hmn ?_
  rw [symDispersionPoly_add_alpha_mul]; linarith

end Papers.arxiv_2110_07054
end
