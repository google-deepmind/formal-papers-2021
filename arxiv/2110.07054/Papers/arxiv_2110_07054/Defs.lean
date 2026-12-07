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

public import PaperLib.Analysis.Sobolev.TorusChannel
public import PaperLib.Probability.LogSobolev.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Phase-Space Tori, Angular Moments, and Periodic Differential Operators

This module establishes the canonical geometric carriers, self-propulsion orientation vector,
angular moments, periodic spatial and angular differential and convolution operators, and
integration-by-parts identities on `SpatialTorus`, `AngleCircle`, and `PhaseTorus` for
*Phase Separation in Systems of Interacting Active Brownian Particles* (`arXiv:2110.07054v4`),
verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_07054.SpatialTorus`, `Papers.arxiv_2110_07054.AngleCircle`,
  `Papers.arxiv_2110_07054.PhaseTorus`: the spatial torus `Ω = (ℝ / ℤ)²`, orientation circle
  `ℝ / (2πℤ)`, and three-dimensional phase space `Υ = Ω × (ℝ / 2πℤ)`.
* `Papers.arxiv_2110_07054.orientationVec`, `Papers.arxiv_2110_07054.spaceDensity`,
  `Papers.arxiv_2110_07054.polarisation`, `Papers.arxiv_2110_07054.orientationalSecondMoment`,
  `Papers.arxiv_2110_07054.meanDirection`: self-propulsion direction `e(θ) = (cos θ, sin θ)` and
  orientational moments `ρ`, `p`, `P`, and `q = p / ρ` (with `‖q‖ ≤ 1`).
* `Papers.arxiv_2110_07054.spatialGrad`, `Papers.arxiv_2110_07054.spatialDiv`,
  `Papers.arxiv_2110_07054.spatialLaplacian`, `Papers.arxiv_2110_07054.phaseGradX`,
  `Papers.arxiv_2110_07054.phaseDivX`, `Papers.arxiv_2110_07054.phaseLaplacianX`,
  `Papers.arxiv_2110_07054.phaseDerivTheta`, `Papers.arxiv_2110_07054.phaseLaplacianTheta`,
  `Papers.arxiv_2110_07054.torusConv`, `Papers.arxiv_2110_07054.meanFieldPotential`:
  canonical periodic differential and convolution operators on `Ω` and `Υ`.
* `Papers.arxiv_2110_07054.integral_addCircleDeriv_eq_zero`,
  `Papers.arxiv_2110_07054.integral_mul_addCircleDeriv`,
  `Papers.arxiv_2110_07054.integral_spatialDiv_eq_zero`,
  `Papers.arxiv_2110_07054.integral_mul_spatialDiv`: periodic integration-by-parts identities.
* `Papers.arxiv_2110_07054.continuous_orientationVec_coord`,
  `Papers.arxiv_2110_07054.continuous_phaseGradX_coord`,
  `Papers.arxiv_2110_07054.continuous_phaseDerivTheta`: continuity of orientation coordinates
  and first-order phase-space derivatives.

## Source correspondence

* `p1_arxivF.tex` (`arXiv:2110.07054v4`):
  `\label{sec:macro}`,
  `\label{mean_direction}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_07054

open AddCircle Filter MeasureTheory Real Set Topology TauCeti.UnitAddTorus
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### Phase-space tori, periodic lifts, and smoothness predicates -/

/-- Two-dimensional periodic spatial domain `Ω = 𝕋² = (ℝ / ℤ)²` of unit area. -/
abbrev SpatialTorus : Type := UnitAddTorus (Fin 2)

/-- Periodic angular domain `ℝ / (2πℤ)` of period `2π`. -/
abbrev AngleCircle : Type := AddCircle (2 * Real.pi)

/-- Three-dimensional phase space `Υ = Ω × (ℝ / 2πℤ)` for planar active Brownian particles. -/
abbrev PhaseTorus : Type := SpatialTorus × AngleCircle

/-- Two-dimensional Euclidean vector space `ℝ²` equipped with the `L²` inner product. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Positivity of the angular period `2π`. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- `SpatialTorus` has normalized Haar probability measure of total mass `1`. -/
scoped instance instIsProbabilityMeasureSpatialTorus :
    IsProbabilityMeasure (volume : Measure SpatialTorus) := by
  dsimp only [SpatialTorus]
  rw [volume_pi]
  infer_instance

/-- Periodic lift `(y, s) ↦ f (Π₂ y, π_{2π} s)` of `f : PhaseTorus → ℝ` to `(Fin 2 → ℝ) × ℝ`. -/
def phaseLift (f : PhaseTorus → ℝ) (q : (Fin 2 → ℝ) × ℝ) : ℝ :=
  f (fun i ↦ (q.1 i : UnitAddCircle), (q.2 : AngleCircle))

theorem phaseLift_def (f : PhaseTorus → ℝ) :
    phaseLift f = fun q ↦ f (fun i ↦ (q.1 i : UnitAddCircle), (q.2 : AngleCircle)) := by
  rfl

@[simp, grind =]
theorem phaseLift_apply (f : PhaseTorus → ℝ) (q : (Fin 2 → ℝ) × ℝ) :
    phaseLift f q = f (fun i ↦ (q.1 i : UnitAddCircle), (q.2 : AngleCircle)) := by
  rfl

/-- `C^n` regularity of a scalar field on `SpatialTorus` via its periodic lift on `Fin 2 → ℝ`. -/
def IsSmoothSpatial (n : WithTop ℕ∞) (a : SpatialTorus → ℝ) : Prop :=
  ContDiff ℝ n (torusLift a)

@[simp, grind =]
theorem isSmoothSpatial_iff (n : WithTop ℕ∞) (a : SpatialTorus → ℝ) :
    IsSmoothSpatial n a ↔ ContDiff ℝ n (torusLift a) := by
  rfl

/-- `C^n` regularity of a phase-space density `f : PhaseTorus → ℝ` via `phaseLift f`. -/
def IsSmoothPhase (n : WithTop ℕ∞) (f : PhaseTorus → ℝ) : Prop :=
  ContDiff ℝ n (phaseLift f)

@[simp, grind =]
theorem isSmoothPhase_iff (n : WithTop ℕ∞) (f : PhaseTorus → ℝ) :
    IsSmoothPhase n f ↔ ContDiff ℝ n (phaseLift f) := by
  rfl

private lemma isOpenQuotientMap_phaseLift_proj :
    IsOpenQuotientMap (fun q : (Fin 2 → ℝ) × ℝ ↦
      ((fun i ↦ (q.1 i : UnitAddCircle), (q.2 : AngleCircle)) : PhaseTorus)) :=
  isOpenQuotientMap_coe.prodMap QuotientAddGroup.isOpenQuotientMap_mk

/-- Any `f : PhaseTorus → ℝ` whose periodic lift is continuous is continuous on `PhaseTorus`. -/
theorem continuous_of_continuous_phaseLift {f : PhaseTorus → ℝ} (hf : Continuous (phaseLift f)) :
    Continuous f :=
  isOpenQuotientMap_phaseLift_proj.isQuotientMap.continuous_iff.2 hf

/-- Any `C^n` phase-space function (`1 ≤ n` or `n = 0`) is continuous on `PhaseTorus`. -/
theorem IsSmoothPhase.continuous {n : WithTop ℕ∞} {f : PhaseTorus → ℝ} (hf : IsSmoothPhase n f) :
    Continuous f :=
  continuous_of_continuous_phaseLift (ContDiff.continuous hf)

/-- Monotonicity of `IsSmoothPhase` in the regularity order. -/
theorem IsSmoothPhase.of_le {m n : WithTop ℕ∞} {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase n f) (hmn : m ≤ n) : IsSmoothPhase m f :=
  ContDiff.of_le hf hmn

/-- Monotonicity of `IsSmoothSpatial` in the regularity order. -/
theorem IsSmoothSpatial.of_le {m n : WithTop ℕ∞} {a : SpatialTorus → ℝ}
    (ha : IsSmoothSpatial n a) (hmn : m ≤ n) : IsSmoothSpatial m a :=
  ContDiff.of_le ha hmn

/-- Total volume of `SpatialTorus` equals `1`. -/
theorem volume_real_spatialTorus_univ :
    (volume : Measure SpatialTorus).real univ = 1 :=
  probReal_univ

/-- Total volume of `AngleCircle` equals `2π`. -/
@[simp]
theorem volume_real_angleCircle_univ :
    (volume : Measure AngleCircle).real univ = 2 * Real.pi := by
  rw [Measure.real_def, AddCircle.measure_univ, ENNReal.toReal_ofReal Real.two_pi_pos.le]

/-- Total volume of `PhaseTorus` equals `2π`. -/
@[simp]
theorem volume_real_phaseTorus_univ :
    (volume : Measure PhaseTorus).real univ = 2 * Real.pi := by
  change ((volume : Measure SpatialTorus).prod (volume : Measure AngleCircle)).real univ = _
  rw [Measure.real_def, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul,
    ← Measure.real_def, ← Measure.real_def, volume_real_spatialTorus_univ,
    volume_real_angleCircle_univ, one_mul]

/-- Fubini decomposition of Bochner integrals on `PhaseTorus` into spatial and angular integrals. -/
theorem integral_phaseTorus_eq {f : PhaseTorus → ℝ} (hf : Continuous f) :
    (∫ ξ : PhaseTorus, f ξ) = ∫ x : SpatialTorus, ∫ θ : AngleCircle, f (x, θ) :=
  integral_prod f (hf.integrable_of_hasCompactSupport (.of_compactSpace _))

/-- Swapped Fubini decomposition on `PhaseTorus`. -/
theorem integral_phaseTorus_eq_symm {f : PhaseTorus → ℝ} (hf : Continuous f) :
    (∫ ξ : PhaseTorus, f ξ) = ∫ θ : AngleCircle, ∫ x : SpatialTorus, f (x, θ) :=
  integral_prod_symm f (hf.integrable_of_hasCompactSupport (.of_compactSpace _))

/-! ### Self-propulsion orientation vector `e(θ)` and angular identities -/

/-- Self-propulsion unit direction `e(θ) = (cos θ, sin θ)` on `AngleCircle = ℝ / (2πℤ)`. -/
def orientationVec (θ : AngleCircle) : Vec2 :=
  WithLp.toLp 2 ![((AddCircle.toCircle θ : ℂ).re), ((AddCircle.toCircle θ : ℂ).im)]

theorem orientationVec_def (θ : AngleCircle) :
    orientationVec θ =
      WithLp.toLp 2 ![((AddCircle.toCircle θ : ℂ).re), ((AddCircle.toCircle θ : ℂ).im)] := by
  rfl

private lemma toCircle_angleCircle_coe (s : ℝ) :
    (AddCircle.toCircle (s : AngleCircle) : ℂ) = Complex.exp (s * Complex.I) := by
  have h := fourier_coe_apply (T := 2 * Real.pi) (n := (1 : ℤ)) (x := s)
  rw [fourier_one] at h
  rw [h]
  congr 1
  have hne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  field_simp [hne]
  push_cast
  ring

/-- First coordinate of `orientationVec (s : AngleCircle)` is `cos s`. -/
@[simp]
theorem orientationVec_coe_zero (s : ℝ) :
    (orientationVec (s : AngleCircle)).ofLp 0 = Real.cos s := by
  simp [orientationVec, toCircle_angleCircle_coe, Complex.exp_ofReal_mul_I_re]

/-- Second coordinate of `orientationVec (s : AngleCircle)` is `sin s`. -/
@[simp]
theorem orientationVec_coe_one (s : ℝ) :
    (orientationVec (s : AngleCircle)).ofLp 1 = Real.sin s := by
  simp [orientationVec, toCircle_angleCircle_coe, Complex.exp_ofReal_mul_I_im]

/-- Continuity of `orientationVec` on `AngleCircle`. -/
theorem continuous_orientationVec : Continuous orientationVec := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Complex.continuous_re.comp
      (continuous_subtype_val.comp (AddCircle.continuous_toCircle (T := 2 * Real.pi)))
  · exact Complex.continuous_im.comp
      (continuous_subtype_val.comp (AddCircle.continuous_toCircle (T := 2 * Real.pi)))

/-- `orientationVec θ` has unit Euclidean norm for every `θ : AngleCircle`. -/
@[simp]
theorem norm_orientationVec (θ : AngleCircle) : ‖orientationVec θ‖ = 1 := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, orientationVec_coe_zero, orientationVec_coe_one]
  simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]

private lemma intervalIntegral_cos_two_pi :
    (∫ s : ℝ in (0 : ℝ)..(2 * Real.pi), Real.cos s) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_sin x)
    (Real.continuous_cos.intervalIntegrable _ _)]
  simp [Real.sin_two_pi]

private lemma intervalIntegral_sin_two_pi :
    (∫ s : ℝ in (0 : ℝ)..(2 * Real.pi), Real.sin s) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ (Real.hasDerivAt_cos x).neg.congr_deriv (neg_neg _))
    (Real.continuous_sin.intervalIntegrable _ _)]
  simp [Real.cos_two_pi]

private lemma intervalIntegral_cos_two_mul_two_pi :
    (∫ s : ℝ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * s)) = 0 := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x) / 2) (Real.cos (2 * s)) s := fun s _ ↦ by
    have h1 := (Real.hasDerivAt_sin (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)
    exact (h1.div_const 2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  have h4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_two_pi]
  simp [h4pi]

private lemma intervalIntegral_sin_two_mul_two_pi :
    (∫ s : ℝ in (0 : ℝ)..(2 * Real.pi), Real.sin (2 * s)) = 0 := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x : ℝ ↦ -Real.cos (2 * x) / 2) (Real.sin (2 * s)) s := fun s _ ↦ by
    have h1 := ((Real.hasDerivAt_cos (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)).neg
    exact (h1.div_const 2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  have h4pi : Real.cos (2 * (2 * Real.pi)) = 1 := by
    rw [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_two_pi]
  simp [h4pi]

/-- Integral of each coordinate of `orientationVec` over `AngleCircle` vanishes. -/
@[simp]
theorem integral_orientationVec_coord (i : Fin 2) :
    (∫ θ : AngleCircle, (orientationVec θ).ofLp i) = 0 := by
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
    (fun θ ↦ (orientationVec θ).ofLp i), zero_add]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp_rw [orientationVec_coe_zero]; exact intervalIntegral_cos_two_pi
  · simp_rw [orientationVec_coe_one]; exact intervalIntegral_sin_two_pi

/-- Orthogonality and half-period integral `∫_0^{2π} e_i(θ) e_j(θ) dθ = π δ_{ij}`. -/
theorem integral_orientationVec_mul (i j : Fin 2) :
    (∫ θ : AngleCircle, (orientationVec θ).ofLp i * (orientationVec θ).ofLp j) =
      if i = j then Real.pi else 0 := by
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
    (fun θ ↦ (orientationVec θ).ofLp i * (orientationVec θ).ofLp j), zero_add]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [↓reduceIte]
    simp_rw [orientationVec_coe_zero]
    have hcos : (fun s : ℝ ↦ Real.cos s * Real.cos s) =
        fun s ↦ (1 : ℝ) / 2 + (1 / 2 : ℝ) * Real.cos (2 * s) := funext fun s ↦ by
      rw [Real.cos_two_mul]; ring
    have hint : IntervalIntegrable (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.cos (2 * s))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [hcos, intervalIntegral.integral_add intervalIntegrable_const hint,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral_cos_two_mul_two_pi]
    simp; ring
  · have hne : (0 : Fin 2) ≠ 1 := by decide
    simp only [hne, ↓reduceIte]
    simp_rw [orientationVec_coe_zero, orientationVec_coe_one]
    have hsc : (fun s : ℝ ↦ Real.cos s * Real.sin s) =
        fun s ↦ (1 / 2 : ℝ) * Real.sin (2 * s) := funext fun s ↦ by
      rw [Real.sin_two_mul]; ring
    rw [hsc, intervalIntegral.integral_const_mul, intervalIntegral_sin_two_mul_two_pi, mul_zero]
  · have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [hne, ↓reduceIte]
    simp_rw [orientationVec_coe_one, orientationVec_coe_zero]
    have hsc : (fun s : ℝ ↦ Real.sin s * Real.cos s) =
        fun s ↦ (1 / 2 : ℝ) * Real.sin (2 * s) := funext fun s ↦ by
      rw [Real.sin_two_mul]; ring
    rw [hsc, intervalIntegral.integral_const_mul, intervalIntegral_sin_two_mul_two_pi, mul_zero]
  · simp only [↓reduceIte]
    simp_rw [orientationVec_coe_one]
    have hsin : (fun s : ℝ ↦ Real.sin s * Real.sin s) =
        fun s ↦ (1 : ℝ) / 2 - (1 / 2 : ℝ) * Real.cos (2 * s) := funext fun s ↦ by
      have h1 := Real.cos_sq_add_sin_sq s
      have h2 := Real.cos_two_mul s
      linarith [sq (Real.sin s), sq (Real.cos s)]
    have hint : IntervalIntegrable (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.cos (2 * s))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [hsin, intervalIntegral.integral_sub intervalIntegrable_const hint,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral_cos_two_mul_two_pi]
    simp; ring

/-- Second angular derivative of `orientationVec` satisfies `∂_θ² e_i(θ) = -e_i(θ)`. -/
theorem addCircleDeriv_two_orientationVec (i : Fin 2) (θ : AngleCircle) :
    addCircleDeriv (addCircleDeriv (fun φ ↦ (orientationVec φ).ofLp i)) θ =
      -(orientationVec θ).ofLp i := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have h1 : addCircleDeriv (fun φ : AngleCircle ↦ (orientationVec φ).ofLp 0) =
        fun φ ↦ -(orientationVec φ).ofLp 1 := by
      ext φ; obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective φ
      rw [addCircleDeriv_coe]
      simp_rw [orientationVec_coe_zero, orientationVec_coe_one]
      exact (Real.hasDerivAt_cos r).deriv
    rw [h1, addCircleDeriv_coe]
    simp_rw [orientationVec_coe_one, orientationVec_coe_zero]
    exact (Real.hasDerivAt_sin s).neg.deriv
  · have h1 : addCircleDeriv (fun φ : AngleCircle ↦ (orientationVec φ).ofLp 1) =
        fun φ ↦ (orientationVec φ).ofLp 0 := by
      ext φ; obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective φ
      rw [addCircleDeriv_coe]
      simp_rw [orientationVec_coe_one, orientationVec_coe_zero]
      exact (Real.hasDerivAt_sin r).deriv
    rw [h1, addCircleDeriv_coe]
    simp_rw [orientationVec_coe_zero, orientationVec_coe_one]
    exact (Real.hasDerivAt_cos s).deriv

/-! ### Space density `ρ`, polarisation `p`, second moment `P`, and mean direction `q` -/

/-- Spatial particle density `ρ(x) = ∫_0^{2π} f(x, θ) dθ`. -/
def spaceDensity (f : PhaseTorus → ℝ) (x : SpatialTorus) : ℝ :=
  ∫ θ : AngleCircle, f (x, θ)

theorem spaceDensity_def (f : PhaseTorus → ℝ) :
    spaceDensity f = fun x ↦ ∫ θ : AngleCircle, f (x, θ) := by
  rfl

@[simp, grind =]
theorem spaceDensity_apply (f : PhaseTorus → ℝ) (x : SpatialTorus) :
    spaceDensity f x = ∫ θ : AngleCircle, f (x, θ) := by
  rfl

/-- Polarisation (orientational order parameter) `p(x) = ∫_0^{2π} f(x, θ) e(θ) dθ`. -/
def polarisation (f : PhaseTorus → ℝ) (x : SpatialTorus) : Vec2 :=
  WithLp.toLp 2 fun i ↦ ∫ θ : AngleCircle, f (x, θ) * (orientationVec θ).ofLp i

theorem polarisation_def (f : PhaseTorus → ℝ) :
    polarisation f = fun x ↦
      WithLp.toLp 2 fun i ↦ ∫ θ : AngleCircle, f (x, θ) * (orientationVec θ).ofLp i := by
  rfl

@[simp, grind =]
theorem polarisation_apply_coord (f : PhaseTorus → ℝ) (x : SpatialTorus) (i : Fin 2) :
    (polarisation f x).ofLp i = ∫ θ : AngleCircle, f (x, θ) * (orientationVec θ).ofLp i := by
  rfl

/-- Second orientational moment tensor `P_{ij}(x) = ∫_0^{2π} f(x, θ) e_i(θ) e_j(θ) dθ`. -/
def orientationalSecondMoment (f : PhaseTorus → ℝ) (x : SpatialTorus) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ ∫ θ : AngleCircle, f (x, θ) * (orientationVec θ).ofLp i * (orientationVec θ).ofLp j

@[simp, grind =]
theorem orientationalSecondMoment_apply (f : PhaseTorus → ℝ) (x : SpatialTorus) (i j : Fin 2) :
    orientationalSecondMoment f x i j =
      ∫ θ : AngleCircle, f (x, θ) * (orientationVec θ).ofLp i * (orientationVec θ).ofLp j := by
  rfl

/-- Mean angular direction `q(x) = p(x) / ρ(x)`. -/
def meanDirection (f : PhaseTorus → ℝ) (x : SpatialTorus) : Vec2 :=
  (spaceDensity f x)⁻¹ • polarisation f x

@[simp, grind =]
theorem meanDirection_apply (f : PhaseTorus → ℝ) (x : SpatialTorus) :
    meanDirection f x = (spaceDensity f x)⁻¹ • polarisation f x := by
  rfl

/-- Polarisation norm bound `‖p(x)‖ ≤ ρ(x)` for nonnegative integrable angular profiles. -/
theorem norm_polarisation_le_spaceDensity {f : PhaseTorus → ℝ} {x : SpatialTorus}
    (hf_int : Integrable (fun θ ↦ f (x, θ))) (hf_nonneg : ∀ θ, 0 ≤ f (x, θ)) :
    ‖polarisation f x‖ ≤ spaceDensity f x := by
  set p := polarisation f x
  by_cases hp : ‖p‖ = 0
  · rw [hp, spaceDensity_apply]
    exact integral_nonneg hf_nonneg
  · have hp_pos : 0 < ‖p‖ := lt_of_le_of_ne (norm_nonneg p) (Ne.symm hp)
    let u : Vec2 := (‖p‖)⁻¹ • p
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']
    have hup : ⟪u, p⟫ = ‖p‖ := by
      dsimp only [u]
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      field_simp [hp_pos.ne']
    have hcoord_int : ∀ i : Fin 2, Integrable (fun θ : AngleCircle ↦
        u.ofLp i * (f (x, θ) * (orientationVec θ).ofLp i)) := fun i ↦ by
      have hc : Continuous fun θ : AngleCircle ↦ (orientationVec θ).ofLp i := by
        fin_cases i
        · exact Complex.continuous_re.comp
            (continuous_subtype_val.comp (AddCircle.continuous_toCircle (T := 2 * Real.pi)))
        · exact Complex.continuous_im.comp
            (continuous_subtype_val.comp (AddCircle.continuous_toCircle (T := 2 * Real.pi)))
      have h1 : Integrable (fun θ : AngleCircle ↦ (orientationVec θ).ofLp i * f (x, θ)) :=
        hf_int.bdd_mul hc.aestronglyMeasurable
          (Eventually.of_forall fun θ ↦ by
            obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
            fin_cases i
            · simpa [Real.norm_eq_abs] using Real.abs_cos_le_one s
            · simpa [Real.norm_eq_abs] using Real.abs_sin_le_one s)
      have h2 : Integrable (fun θ : AngleCircle ↦ f (x, θ) * (orientationVec θ).ofLp i) := by
        simpa only [mul_comm] using h1
      exact h2.const_mul (u.ofLp i)
    have hinner_eq : ⟪u, p⟫ = ∫ θ : AngleCircle, f (x, θ) * ⟪u, orientationVec θ⟫ := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      dsimp only [p]
      simp only [polarisation_apply_coord, RCLike.inner_apply, RCLike.conj_to_real]
      have h0 : u.ofLp 0 * (∫ θ : AngleCircle, f (x, θ) * (orientationVec θ).ofLp 0) =
          ∫ θ : AngleCircle, u.ofLp 0 * (f (x, θ) * (orientationVec θ).ofLp 0) :=
        (integral_const_mul _ _).symm
      have h1 : u.ofLp 1 * (∫ θ : AngleCircle, f (x, θ) * (orientationVec θ).ofLp 1) =
          ∫ θ : AngleCircle, u.ofLp 1 * (f (x, θ) * (orientationVec θ).ofLp 1) :=
        (integral_const_mul _ _).symm
      rw [mul_comm _ (u.ofLp 0), mul_comm _ (u.ofLp 1), h0, h1,
        ← integral_add (hcoord_int 0) (hcoord_int 1)]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      dsimp only
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, RCLike.conj_to_real]
      ring
    have hfi_int : Integrable (fun θ : AngleCircle ↦ f (x, θ) * ⟪u, orientationVec θ⟫) := by
      have heq : (fun θ : AngleCircle ↦ f (x, θ) * ⟪u, orientationVec θ⟫) =
          fun θ ↦ u.ofLp 0 * (f (x, θ) * (orientationVec θ).ofLp 0) +
            u.ofLp 1 * (f (x, θ) * (orientationVec θ).ofLp 1) := funext fun θ ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, RCLike.conj_to_real]
        ring
      rw [heq]
      exact (hcoord_int 0).add (hcoord_int 1)
    rw [← hup, hinner_eq, spaceDensity_apply]
    refine integral_mono hfi_int hf_int fun θ ↦ ?_
    dsimp only
    have hcs : ⟪u, orientationVec θ⟫ ≤ 1 := by
      calc ⟪u, orientationVec θ⟫ ≤ ‖u‖ * ‖orientationVec θ‖ := real_inner_le_norm _ _
        _ = 1 := by rw [hu_norm, norm_orientationVec, mul_one]
    calc f (x, θ) * ⟪u, orientationVec θ⟫
        ≤ f (x, θ) * 1 := mul_le_mul_of_nonneg_left hcs (hf_nonneg θ)
      _ = f (x, θ) := mul_one _

/-- Order-parameter magnitude bound `‖q(x)‖ ≤ 1` for nonnegative densities: whenever `f(x, ·) ≥ 0`
is integrable and `ρ(x) > 0`, `‖p(x) / ρ(x)‖ ≤ 1`. -/
theorem norm_meanDirection_le_one {f : PhaseTorus → ℝ} {x : SpatialTorus}
    (hf_int : Integrable (fun θ ↦ f (x, θ))) (hf_nonneg : ∀ θ, 0 ≤ f (x, θ))
    (hρ : 0 < spaceDensity f x) :
    ‖meanDirection f x‖ ≤ 1 := by
  rw [meanDirection_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ,
    inv_mul_le_iff₀ hρ, mul_one]
  exact norm_polarisation_le_spaceDensity hf_int hf_nonneg

/-! ### Differential and convolution operators on `SpatialTorus` and `PhaseTorus` -/

/-- Spatial gradient `∇_x a` on `SpatialTorus = 𝕋²`. -/
def spatialGrad (a : SpatialTorus → ℝ) (x : SpatialTorus) : Vec2 :=
  WithLp.toLp 2 fun i ↦ torusPartDeriv a i x

@[simp, grind =]
theorem spatialGrad_apply_coord (a : SpatialTorus → ℝ) (x : SpatialTorus) (i : Fin 2) :
    (spatialGrad a x).ofLp i = torusPartDeriv a i x := by
  rfl

/-- Spatial divergence `∇_x · F` of a vector field `F : SpatialTorus → Vec2`. -/
def spatialDiv (F : SpatialTorus → Vec2) (x : SpatialTorus) : ℝ :=
  ∑ i : Fin 2, torusPartDeriv (fun y ↦ (F y).ofLp i) i x

@[simp, grind =]
theorem spatialDiv_apply (F : SpatialTorus → Vec2) (x : SpatialTorus) :
    spatialDiv F x = ∑ i : Fin 2, torusPartDeriv (fun y ↦ (F y).ofLp i) i x := by
  rfl

/-- Spatial Laplacian `Δ_x a = ∇_x · ∇_x a` on `SpatialTorus`. -/
def spatialLaplacian (a : SpatialTorus → ℝ) (x : SpatialTorus) : ℝ :=
  spatialDiv (spatialGrad a) x

@[simp, grind =]
theorem spatialLaplacian_apply (a : SpatialTorus → ℝ) (x : SpatialTorus) :
    spatialLaplacian a x = ∑ i : Fin 2, torusPartDeriv (torusPartDeriv a i) i x := by
  rfl

/-- Spatial gradient `∇_x f(x, θ)` of a phase-space function `f : PhaseTorus → ℝ`. -/
def phaseGradX (f : PhaseTorus → ℝ) (ξ : PhaseTorus) : Vec2 :=
  spatialGrad (fun x ↦ f (x, ξ.2)) ξ.1

@[simp, grind =]
theorem phaseGradX_apply_coord (f : PhaseTorus → ℝ) (ξ : PhaseTorus) (i : Fin 2) :
    (phaseGradX f ξ).ofLp i = torusPartDeriv (fun x ↦ f (x, ξ.2)) i ξ.1 := by
  rfl

/-- Spatial divergence `∇_x · F(x, θ)` of a phase-space spatial vector field. -/
def phaseDivX (F : PhaseTorus → Vec2) (ξ : PhaseTorus) : ℝ :=
  spatialDiv (fun x ↦ F (x, ξ.2)) ξ.1

@[simp, grind =]
theorem phaseDivX_apply (F : PhaseTorus → Vec2) (ξ : PhaseTorus) :
    phaseDivX F ξ = ∑ i : Fin 2, torusPartDeriv (fun x ↦ (F (x, ξ.2)).ofLp i) i ξ.1 := by
  rfl

/-- Spatial Laplacian `Δ_x f(x, θ)` on `PhaseTorus`. -/
def phaseLaplacianX (f : PhaseTorus → ℝ) (ξ : PhaseTorus) : ℝ :=
  spatialLaplacian (fun x ↦ f (x, ξ.2)) ξ.1

@[simp, grind =]
theorem phaseLaplacianX_apply (f : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    phaseLaplacianX f ξ =
      ∑ i : Fin 2, torusPartDeriv (torusPartDeriv (fun x ↦ f (x, ξ.2)) i) i ξ.1 := by
  rfl

/-- First angular derivative `∂_θ f(x, θ)` on `PhaseTorus`. -/
def phaseDerivTheta (f : PhaseTorus → ℝ) (ξ : PhaseTorus) : ℝ :=
  addCircleDeriv (fun θ ↦ f (ξ.1, θ)) ξ.2

@[simp, grind =]
theorem phaseDerivTheta_apply (f : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    phaseDerivTheta f ξ = addCircleDeriv (fun θ ↦ f (ξ.1, θ)) ξ.2 := by
  rfl

/-- Angular Laplacian `∂_θ² f(x, θ)` on `PhaseTorus`. -/
def phaseLaplacianTheta (f : PhaseTorus → ℝ) (ξ : PhaseTorus) : ℝ :=
  addCircleDeriv (fun θ ↦ phaseDerivTheta f (ξ.1, θ)) ξ.2

@[simp, grind =]
theorem phaseLaplacianTheta_apply (f : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    phaseLaplacianTheta f ξ =
      addCircleDeriv (fun θ ↦ addCircleDeriv (fun φ ↦ f (ξ.1, φ)) θ) ξ.2 := by
  rfl

/-- Spatial convolution `(u ∗ a)(x) = ∫_Ω u(x - y) a(y) dy` on `SpatialTorus`. -/
def torusConv (u a : SpatialTorus → ℝ) (x : SpatialTorus) : ℝ :=
  ∫ y : SpatialTorus, u (x - y) * a y

@[simp, grind =]
theorem torusConv_apply (u a : SpatialTorus → ℝ) (x : SpatialTorus) :
    torusConv u a x = ∫ y : SpatialTorus, u (x - y) * a y := by
  rfl

/-- Mean-field interaction potential `𝒰(f)(x) = (u ∗ ρ_f)(x)` associated with an interaction
kernel `u` on `SpatialTorus`. -/
def meanFieldPotential (u : SpatialTorus → ℝ) (f : PhaseTorus → ℝ) (x : SpatialTorus) : ℝ :=
  torusConv u (spaceDensity f) x

@[simp, grind =]
theorem meanFieldPotential_apply (u : SpatialTorus → ℝ) (f : PhaseTorus → ℝ) (x : SpatialTorus) :
    meanFieldPotential u f x = torusConv u (spaceDensity f) x := by
  rfl

/-! ### Periodic integration-by-parts identities on `AngleCircle` and `SpatialTorus` -/

/-- Periodic fundamental theorem of calculus on `AddCircle T`: `∫_0^T g'(θ) dθ = 0`. -/
theorem integral_addCircleDeriv_eq_zero {T : ℝ} [hT : Fact (0 < T)] {g : AddCircle T → ℝ}
    (hg : ContDiff ℝ 1 fun s : ℝ ↦ g (s : AddCircle T)) :
    (∫ θ : AddCircle T, addCircleDeriv g θ) = 0 := by
  rw [← AddCircle.intervalIntegral_preimage T 0 (addCircleDeriv g), zero_add]
  simp_rw [addCircleDeriv_coe]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ (hg.differentiable one_ne_zero s).hasDerivAt)
    ((hg.continuous_deriv le_rfl).intervalIntegrable 0 T)]
  simp [AddCircle.coe_period]

/-- Periodic integration by parts on `AddCircle T`: `∫ f g' = - ∫ f' g`. -/
theorem integral_mul_addCircleDeriv {T : ℝ} [hT : Fact (0 < T)] {f g : AddCircle T → ℝ}
    (hf : ContDiff ℝ 1 fun s : ℝ ↦ f (s : AddCircle T))
    (hg : ContDiff ℝ 1 fun s : ℝ ↦ g (s : AddCircle T)) :
    (∫ θ : AddCircle T, f θ * addCircleDeriv g θ) =
      -∫ θ : AddCircle T, addCircleDeriv f θ * g θ := by
  have hprod : ContDiff ℝ 1 fun s : ℝ ↦ (f * g) (s : AddCircle T) := hf.mul hg
  have hzero := integral_addCircleDeriv_eq_zero hprod
  have hleib : ∀ θ : AddCircle T,
      addCircleDeriv (f * g) θ = addCircleDeriv f θ * g θ + f θ * addCircleDeriv g θ := fun θ ↦ by
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [addCircleDeriv_coe, addCircleDeriv_coe, addCircleDeriv_coe]
    exact (((hf.differentiable one_ne_zero s).hasDerivAt.mul
      (hg.differentiable one_ne_zero s).hasDerivAt).deriv)
  simp_rw [hleib] at hzero
  have hf_cont : Continuous f :=
    QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 hf.continuous
  have hg_cont : Continuous g :=
    QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 hg.continuous
  have hi1 : Integrable (fun θ ↦ addCircleDeriv f θ * g θ) :=
    ((continuous_addCircleDeriv hf).mul hg_cont).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hi2 : Integrable (fun θ ↦ f θ * addCircleDeriv g θ) :=
    (hf_cont.mul (continuous_addCircleDeriv hg)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [integral_add hi1 hi2] at hzero
  linarith

/-- Spatial divergence theorem on `SpatialTorus`: `∫_Ω (∇ · F) dx = 0`. -/
theorem integral_spatialDiv_eq_zero {F : SpatialTorus → Vec2}
    (hF : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun x ↦ (F x).ofLp i)) :
    (∫ x : SpatialTorus, spatialDiv F x) = 0 := by
  simp_rw [spatialDiv_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    (continuous_torusPartDeriv (hF i) i).integrable_of_hasCompactSupport (.of_compactSpace _)]
  exact Finset.sum_eq_zero fun i _ ↦ integral_torusPartDeriv_eq_zero (hF i) i

/-- Spatial integration by parts on `SpatialTorus`: `∫_Ω a (∇ · F) dx = - ∫_Ω ⟨∇a, F⟩ dx`. -/
theorem integral_mul_spatialDiv {a : SpatialTorus → ℝ} {F : SpatialTorus → Vec2}
    (ha : ContDiff ℝ 1 (torusLift a))
    (hF : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun x ↦ (F x).ofLp i)) :
    (∫ x : SpatialTorus, a x * spatialDiv F x) =
      -∫ x : SpatialTorus, ⟪spatialGrad a x, F x⟫ := by
  have ha_cont : Continuous a := continuous_of_contDiff_torusLift ha
  have hF_cont : ∀ i : Fin 2, Continuous fun x ↦ (F x).ofLp i :=
    fun i ↦ continuous_of_contDiff_torusLift (hF i)
  simp_rw [spatialDiv_apply, Finset.mul_sum]
  rw [integral_finsetSum (f := fun i x ↦ a x * torusPartDeriv (fun y ↦ (F y).ofLp i) i x)
    Finset.univ fun i _ ↦
      (ha_cont.mul (continuous_torusPartDeriv (hF i) i)).integrable_of_hasCompactSupport
        (.of_compactSpace _)]
  have hcoord : ∀ i : Fin 2,
      (∫ x : SpatialTorus, a x * torusPartDeriv (fun y ↦ (F y).ofLp i) i x) =
        -∫ x : SpatialTorus, torusPartDeriv a i x * (F x).ofLp i :=
    fun i ↦ integral_mul_torusPartDeriv ha (hF i) i
  simp_rw [hcoord, Finset.sum_neg_distrib]
  congr 1
  rw [← integral_finsetSum (f := fun i x ↦ torusPartDeriv a i x * (F x).ofLp i)
    Finset.univ fun i _ ↦
      ((continuous_torusPartDeriv ha i).mul (hF_cont i)).integrable_of_hasCompactSupport
        (.of_compactSpace _)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Spatial slice regularity: if `f` is `C^n` on `PhaseTorus`, then for every `θ : AngleCircle` the
spatial slice `x ↦ f (x, θ)` is `C^n` on `SpatialTorus`. -/
theorem IsSmoothPhase.spatialSlice {n : WithTop ℕ∞} {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase n f) (θ : AngleCircle) :
    IsSmoothSpatial n (fun x ↦ f (x, θ)) := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [isSmoothSpatial_iff]
  have heq : torusLift (fun x ↦ f (x, (s : AngleCircle))) =
      fun y : Fin 2 → ℝ ↦ phaseLift f (y, s) :=
    funext fun y ↦ by simp [torusLift_apply]
  rw [heq]
  exact hf.comp (contDiff_id.prodMk contDiff_const)

/-- Angular slice regularity: if `f` is `C^n` on `PhaseTorus`, then for every `x : SpatialTorus`
the lifted angular slice `s ↦ f (x, s)` is `C^n` on `ℝ`. -/
theorem IsSmoothPhase.angleSlice {n : WithTop ℕ∞} {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase n f) (x : SpatialTorus) :
    ContDiff ℝ n (fun s : ℝ ↦ f (x, (s : AngleCircle))) := by
  obtain ⟨y, rfl⟩ := surjective_coe x
  have heq : (fun s : ℝ ↦ f ((fun i ↦ (y i : UnitAddCircle)), (s : AngleCircle))) =
      fun s : ℝ ↦ phaseLift f (y, s) :=
    funext fun s ↦ by simp
  rw [heq]
  exact hf.comp (contDiff_const.prodMk contDiff_id)

/-- Total mass conservation identity `∫_Ω ρ(x) dx = ∫_Υ f(ξ) dξ` for continuous densities. -/
theorem integral_spaceDensity_eq {f : PhaseTorus → ℝ} (hf : Continuous f) :
    (∫ x : SpatialTorus, spaceDensity f x) = ∫ ξ : PhaseTorus, f ξ :=
  (integral_phaseTorus_eq hf).symm

/-- Continuity of each coordinate of `orientationVec` on `AngleCircle`. -/
theorem continuous_orientationVec_coord (i : Fin 2) :
    Continuous fun θ : AngleCircle ↦ (orientationVec θ).ofLp i :=
  ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp continuous_orientationVec

/-- Continuity of each spatial gradient coordinate `(∇_x f)_i` for `C¹` phase-space densities. -/
theorem continuous_phaseGradX_coord {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f)
    (i : Fin 2) : Continuous fun ξ : PhaseTorus ↦ (phaseGradX f ξ).ofLp i := by
  rw [isSmoothPhase_iff] at hf
  refine continuous_of_continuous_phaseLift ?_
  have heq : phaseLift (fun ξ : PhaseTorus ↦ (phaseGradX f ξ).ofLp i) =
      fun q : (Fin 2 → ℝ) × ℝ ↦ fderiv ℝ (phaseLift f) q (Pi.single i 1, 0) := funext fun q ↦ by
    rw [phaseLift_apply, phaseGradX_apply_coord, torusPartDeriv_coe]
    have hdiff : DifferentiableAt ℝ (phaseLift f) q := hf.differentiable one_ne_zero q
    have hupd : ∀ r : ℝ, Function.update q.1 i r = q.1 + (r - q.1 i) • Pi.single i (1 : ℝ) :=
      fun r ↦ by
        ext j
        by_cases hj : j = i
        · subst hj; simp [Pi.single_eq_same]
        · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    have h1 : HasDerivAt (fun r : ℝ ↦ (q.1 + (r - q.1 i) • Pi.single i (1 : ℝ), q.2))
        (Pi.single i (1 : ℝ), (0 : ℝ)) (q.1 i) := by
      have hx : HasDerivAt (fun r : ℝ ↦ q.1 + (r - q.1 i) • Pi.single i (1 : ℝ))
          (Pi.single i (1 : ℝ)) (q.1 i) := by
        simpa using (((hasDerivAt_id (q.1 i)).sub_const (q.1 i)).smul_const
          (Pi.single i (1 : ℝ))).const_add q.1
      exact hx.prodMk (hasDerivAt_const (q.1 i) q.2)
    have hfun : (fun r : ℝ ↦ torusLift (fun x ↦ f (x, (q.2 : AngleCircle)))
        (Function.update q.1 i r)) =
        phaseLift f ∘ fun r : ℝ ↦ (q.1 + (r - q.1 i) • Pi.single i (1 : ℝ), q.2) :=
      funext fun r ↦ by simp only [torusLift_apply, Function.comp_apply, phaseLift_apply, hupd r]
    have hdf : HasFDerivAt (phaseLift f) (fderiv ℝ (phaseLift f) q)
        (q.1 + (q.1 i - q.1 i) • Pi.single i (1 : ℝ), q.2) := by
      rw [show (q.1 + (q.1 i - q.1 i) • Pi.single i (1 : ℝ), q.2) = q by simp]
      exact hdiff.hasFDerivAt
    rw [hfun]
    exact (hdf.comp_hasDerivAt (q.1 i) h1).deriv
  rw [heq]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Continuity of the angular derivative `phaseDerivTheta f` for `C¹` phase-space densities. -/
theorem continuous_phaseDerivTheta {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f) :
    Continuous (phaseDerivTheta f) := by
  rw [isSmoothPhase_iff] at hf
  refine continuous_of_continuous_phaseLift ?_
  have heq : phaseLift (phaseDerivTheta f) =
      fun q : (Fin 2 → ℝ) × ℝ ↦ fderiv ℝ (phaseLift f) q (0, 1) := funext fun q ↦ by
    rw [phaseLift_apply, phaseDerivTheta_apply, addCircleDeriv_coe]
    have hdiff : DifferentiableAt ℝ (phaseLift f) q := hf.differentiable one_ne_zero q
    have h1 : HasDerivAt (fun s : ℝ ↦ (q.1, s)) (0, (1 : ℝ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    have hfun : (fun s : ℝ ↦ f (fun i ↦ (q.1 i : UnitAddCircle), (s : AngleCircle))) =
        phaseLift f ∘ fun s : ℝ ↦ (q.1, s) :=
      funext fun s ↦ by simp only [Function.comp_apply, phaseLift_apply]
    rw [hfun]
    exact (hdiff.hasFDerivAt.comp_hasDerivAt q.2 h1).deriv
  rw [heq]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

end Papers.arxiv_2110_07054
end

