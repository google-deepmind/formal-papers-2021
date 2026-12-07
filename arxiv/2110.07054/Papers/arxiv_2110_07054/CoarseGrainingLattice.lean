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
public import Papers.arxiv_2110_07054.EntropyDissipation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Active ASEP Lattice Hydrodynamic Limit (Model 4)

This module formalizes Section 2.4 of *Phase Separation in Systems of Interacting Active Brownian
Particles* (`arXiv:2110.07054v4`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_07054.IsIsotropicJumpStencil`,
  `Papers.arxiv_2110_07054.squareJumpStencil`,
  `Papers.arxiv_2110_07054.isIsotropicJumpStencil_squareJumpStencil`: isotropic stencil
  conditions `∑ e_j = 0`, `∑ e_j ⊗ e_j = c I`, and verification for `c = 2`.
* `Papers.arxiv_2110_07054.asepJumpRate`, `Papers.arxiv_2110_07054.asepMeanFieldPair`,
  `Papers.arxiv_2110_07054.asepMasterRHS`, `Papers.arxiv_2110_07054.asepRescaledMasterRHS`:
  mean-field active ASEP jump rates and master equation operators.
* `Papers.arxiv_2110_07054.tendsto_asepRescaledMasterRHS`,
  `Papers.arxiv_2110_07054.integral_unrescaledModel4RHS`: hydrodynamic Taylor limit to
  `unrescaledModel4RHS` and macroscopic continuity equation for Model 4.

## Source correspondence

* `p1_arxivF.tex` (`arXiv:2110.07054v4`, Section 2.4):
  lines 467–516.
-/

public section
noncomputable section
namespace Papers.arxiv_2110_07054

open AddCircle Filter MeasureTheory Real Set Topology TauCeti.UnitAddTorus
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### Private torus regularity and calculus helpers -/

private lemma integrable_of_continuous_angle {g : AngleCircle → ℝ} (hg : Continuous g) :
    Integrable g volume := hg.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma isSmoothSpatial_torusPartDeriv_one {g : SpatialTorus → ℝ}
    (hg : IsSmoothSpatial 2 g) (i : Fin 2) : IsSmoothSpatial 1 (torusPartDeriv g i) := by
  rw [isSmoothSpatial_iff] at hg ⊢
  rw [show torusLift (torusPartDeriv g i) =
      fun z : Fin 2 → ℝ ↦ fderiv ℝ (torusLift g) z (Pi.single i 1) from funext fun z ↦ by
    rw [torusLift_apply, torusPartDeriv_coe_eq_fderiv
      ((hg.of_le one_le_two).differentiable one_ne_zero z)]]
  exact ((hg : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) _).fderiv_right le_rfl).clm_apply contDiff_const

private lemma isSmoothPhase_phaseGradX_coord_one {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f)
    (i : Fin 2) : IsSmoothPhase 1 (fun ξ : PhaseTorus ↦ (phaseGradX f ξ).ofLp i) := by
  rw [isSmoothPhase_iff] at hf ⊢; have h1 := hf.of_le one_le_two
  rw [show phaseLift (fun ξ : PhaseTorus ↦ (phaseGradX f ξ).ofLp i) =
      fun q : (Fin 2 → ℝ) × ℝ ↦ fderiv ℝ (phaseLift f) q (Pi.single i 1, 0) from funext fun q ↦ by
    have htl : torusLift (fun x ↦ f (x, (q.2 : AngleCircle))) = fun z ↦ phaseLift f (z, q.2) :=
      funext fun _ ↦ by simp [torusLift_apply]
    have hcd : ContDiff ℝ 1 (torusLift fun x ↦ f (x, (q.2 : AngleCircle))) := by
      rw [htl]; exact h1.comp (contDiff_id.prodMk contDiff_const)
    have hdf : HasFDerivAt (fun z : Fin 2 → ℝ ↦ phaseLift f (z, q.2))
        ((fderiv ℝ (phaseLift f) q).comp ((ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).prod 0)) q.1 :=
      (h1.differentiable one_ne_zero q).hasFDerivAt.comp q.1
        ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1))
    rw [phaseLift_apply, phaseGradX_apply_coord,
      torusPartDeriv_coe_eq_fderiv (hcd.differentiable one_ne_zero q.1), htl, hdf.fderiv]; simp]
  exact ((hf : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) _).fderiv_right le_rfl).clm_apply contDiff_const

private lemma isSmoothSpatial_spaceDensity_nat {n : ℕ} {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase n f) : IsSmoothSpatial n (spaceDensity f) := by
  rw [isSmoothPhase_iff] at hf; rw [isSmoothSpatial_iff]
  rw [show torusLift (spaceDensity f) =
      fun z : Fin 2 → ℝ ↦ ∫ s : ℝ in Set.Ioc 0 (2 * Real.pi), phaseLift f (z, s) from
    funext fun z ↦ by
      rw [torusLift_apply, spaceDensity_apply, ← AddCircle.intervalIntegral_preimage (2 * Real.pi)
        0 (fun θ ↦ f (_, θ)), zero_add, intervalIntegral.integral_of_le Real.two_pi_pos.le]
      simp only [phaseLift_apply]]
  exact ContDiff.parametric_integral isCompact_Icc Ioc_subset_Icc_self
    measure_Ioc_lt_top.ne (n := (n : ℕ∞)) hf

private lemma torusPartDeriv_integral_angleCircle {G : SpatialTorus → AngleCircle → ℝ} (i : Fin 2)
    (hGc : Continuous (Function.uncurry G))
    (hGsm : ∀ θ : AngleCircle, ContDiff ℝ 1 (torusLift fun y ↦ G y θ))
    (hG'c : Continuous fun p : PhaseTorus ↦ torusPartDeriv (fun y ↦ G y p.2) i p.1)
    (x : SpatialTorus) : torusPartDeriv (fun y ↦ ∫ θ : AngleCircle, G y θ) i x =
      ∫ θ : AngleCircle, torusPartDeriv (fun y ↦ G y θ) i x := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hG'c.continuousOn
  have hGφ : ∀ s : ℝ, Continuous fun θ : AngleCircle ↦ G (x + Pi.single i (s : UnitAddCircle)) θ :=
    fun _ ↦ hGc.comp (continuous_const.prodMk continuous_id)
  have hG'0 : Continuous fun θ : AngleCircle ↦
      torusPartDeriv (fun y ↦ G y θ) i (x + Pi.single i ((0 : ℝ) : UnitAddCircle)) :=
    hG'c.comp (continuous_const.prodMk continuous_id)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ)
    (α := AngleCircle) (μ := volume) (x₀ := (0 : ℝ)) (bound := fun _ ↦ M)
    (F := fun s θ ↦ G (x + Pi.single i (s : UnitAddCircle)) θ)
    (F' := fun s θ ↦ torusPartDeriv (fun y ↦ G y θ) i (x + Pi.single i (s : UnitAddCircle)))
    Filter.univ_mem (Filter.Eventually.of_forall fun s ↦ (hGφ s).aestronglyMeasurable)
    (integrable_of_continuous_angle (hGφ 0)) hG'0.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ s _ ↦ hM (_, θ) (mem_univ _)) (integrable_const M)
    (Filter.Eventually.of_forall fun θ s _ ↦ hasDerivAt_torus_single (hGsm θ) i x s)).2
  rw [torusPartDeriv_apply]; change deriv (fun s : ℝ ↦ ∫ θ, _) 0 = _; rw [hd.deriv]
  exact integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by simp)

/-! ### Active Simple Exclusion Lattice Model and Hydrodynamic Limit -/

/-- Isotropy conditions on a discrete lattice jump stencil `e : Fin m → Vec2`:
`0 < c`, `∑ j, e j = 0`, and `∑ j, ⟪e j, u⟫ • e j = c • u`. -/
def IsIsotropicJumpStencil {m : ℕ} (e : Fin m → Vec2) (c : ℝ) : Prop :=
  0 < c ∧ (∑ j : Fin m, e j = 0) ∧ ∀ u : Vec2, (∑ j : Fin m, ⟪e j, u⟫ • e j) = c • u
theorem isIsotropicJumpStencil_def {m : ℕ} (e : Fin m → Vec2) (c : ℝ) :
    IsIsotropicJumpStencil e c = (0 < c ∧ (∑ j : Fin m, e j = 0) ∧
      ∀ u : Vec2, (∑ j : Fin m, ⟪e j, u⟫ • e j) = c • u) := by rfl
@[simp, grind =] theorem isIsotropicJumpStencil_iff {m : ℕ} (e : Fin m → Vec2) (c : ℝ) :
    IsIsotropicJumpStencil e c ↔ (0 < c ∧ (∑ j : Fin m, e j = 0) ∧
      ∀ u : Vec2, (∑ j : Fin m, ⟪e j, u⟫ • e j) = c • u) := by rfl

/-- Coordinatewise zero-sum property of an isotropic jump stencil. -/
theorem IsIsotropicJumpStencil.sum_coord {m : ℕ} {e : Fin m → Vec2} {c : ℝ}
    (he : IsIsotropicJumpStencil e c) (r : Fin 2) : ∑ j : Fin m, (e j).ofLp r = 0 := by
  simpa using congrArg (fun v : Vec2 ↦ v.ofLp r) he.2.1

/-- Matrix-entry isotropy identity `∑ j, (e j)_r (e j)_s = c δ_{rs}`. -/
theorem IsIsotropicJumpStencil.sum_mul_coord {m : ℕ} {e : Fin m → Vec2} {c : ℝ}
    (he : IsIsotropicJumpStencil e c) (r s : Fin 2) :
    ∑ j : Fin m, (e j).ofLp r * (e j).ofLp s = if r = s then c else 0 := by
  let u : Vec2 := WithLp.toLp 2 (Pi.single s (1 : ℝ))
  have hu := congrArg (fun v : Vec2 ↦ v.ofLp r) (he.2.2 u)
  have hlhs : (∑ j : Fin m, ⟪e j, u⟫ • e j).ofLp r = ∑ j : Fin m, (e j).ofLp r * (e j).ofLp s := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases s <;> simp [u, mul_comm]
  have hrhs : (c • u).ofLp r = if r = s then c else 0 := by fin_cases r <;> fin_cases s <;> simp [u]
  linarith

/-- Equivalence between `IsIsotropicJumpStencil e c` and the coordinatewise tensor form. -/
theorem isIsotropicJumpStencil_iff_matrix {m : ℕ} (e : Fin m → Vec2) (c : ℝ) :
    IsIsotropicJumpStencil e c ↔ 0 < c ∧ (∑ j : Fin m, e j = 0) ∧
      ∀ r s : Fin 2, ∑ j : Fin m, (e j).ofLp r * (e j).ofLp s = if r = s then c else 0 := by
  refine ⟨fun he ↦ ⟨he.1, he.2.1, he.sum_mul_coord⟩, fun ⟨hc, h0, hmat⟩ ↦ ⟨hc, h0, fun u ↦ ?_⟩⟩
  ext r; rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  have hinner : ∀ j : Fin m, (⟪e j, u⟫ • e j).ofLp r =
      ∑ s : Fin 2, ((e j).ofLp r * (e j).ofLp s) * u.ofLp s := fun j ↦ by
    rw [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, RCLike.conj_to_real]; fin_cases r <;> simp <;> ring
  simp_rw [hinner]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hmat]; fin_cases r <;> simp

/-- Standard two-dimensional square-lattice jump stencil `{(1, 0), (-1, 0), (0, 1), (0, -1)}`. -/
def squareJumpStencil : Fin 4 → Vec2 :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1]]
theorem squareJumpStencil_def : squareJumpStencil = ![WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1]] := by rfl
@[simp, grind =] theorem squareJumpStencil_apply_zero :
    squareJumpStencil 0 = WithLp.toLp 2 ![1, 0] := by rfl
@[simp, grind =] theorem squareJumpStencil_apply_one :
    squareJumpStencil 1 = WithLp.toLp 2 ![-1, 0] := by rfl
@[simp, grind =] theorem squareJumpStencil_apply_two :
    squareJumpStencil 2 = WithLp.toLp 2 ![0, 1] := by rfl
@[simp, grind =] theorem squareJumpStencil_apply_three :
    squareJumpStencil 3 = WithLp.toLp 2 ![0, -1] := by rfl

/-- Each jump direction in `squareJumpStencil` has unit Euclidean length `‖e_j‖ = 1`. -/
theorem norm_squareJumpStencil (j : Fin 4) : ‖squareJumpStencil j‖ = 1 := by
  fin_cases j <;> simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- The square-lattice jump stencil satisfies `IsIsotropicJumpStencil squareJumpStencil 2`. -/
theorem isIsotropicJumpStencil_squareJumpStencil : IsIsotropicJumpStencil squareJumpStencil 2 := by
  rw [isIsotropicJumpStencil_iff_matrix]; refine ⟨by norm_num, ?_, fun r s ↦ ?_⟩
  · ext i; fin_cases i <;> simp [Fin.sum_univ_four]
  · fin_cases r <;> fin_cases s <;> simp [Fin.sum_univ_four] <;> norm_num

/-- Projection of a displacement vector `v : Vec2` onto `SpatialTorus`. -/
def torusVecStep (v : Vec2) : SpatialTorus := fun i ↦ (v.ofLp i : UnitAddCircle)
@[simp, grind =] theorem torusVecStep_apply (v : Vec2) (i : Fin 2) :
    torusVecStep v i = (v.ofLp i : UnitAddCircle) := by rfl

/-- Mean-field ASEP jump rate `π_j(θ) = α exp(β ⟨e(θ), e_j⟩)`. -/
def asepJumpRate (α β : ℝ) (θ : AngleCircle) (ej : Vec2) : ℝ :=
  α * Real.exp (β * ⟪orientationVec θ, ej⟫)
theorem asepJumpRate_def (α β : ℝ) (θ : AngleCircle) :
    asepJumpRate α β θ = fun ej ↦ α * Real.exp (β * ⟪orientationVec θ, ej⟫) := by rfl
@[simp, grind =] theorem asepJumpRate_apply (α β : ℝ) (θ : AngleCircle) (ej : Vec2) :
    asepJumpRate α β θ ej = α * Real.exp (β * ⟪orientationVec θ, ej⟫) := by rfl

/-- Mean-field exclusion pair density `Q_ε(x, θ, y) = f_ε(x, θ)(1 - ρ_ε(y))`. -/
def asepMeanFieldPair (fEps : PhaseTorus → ℝ) (θ : AngleCircle) (x y : SpatialTorus) : ℝ :=
  fEps (x, θ) * (1 - spaceDensity fEps y)
theorem asepMeanFieldPair_def (fEps : PhaseTorus → ℝ) (θ : AngleCircle) :
    asepMeanFieldPair fEps θ = fun x y ↦ fEps (x, θ) * (1 - spaceDensity fEps y) := by rfl
@[simp, grind =] theorem asepMeanFieldPair_apply (fEps : PhaseTorus → ℝ) (θ : AngleCircle)
    (x y : SpatialTorus) :
    asepMeanFieldPair fEps θ x y = fEps (x, θ) * (1 - spaceDensity fEps y) := by rfl

/-- Right-hand side of the mean-field closed active ASEP master equation on `PhaseTorus`. -/
def asepMasterRHS {m : ℕ} (e : Fin m → Vec2) (α β DR ε : ℝ) (fEps : PhaseTorus → ℝ)
    (ξ : PhaseTorus) : ℝ :=
  ∑ j : Fin m, asepJumpRate α β ξ.2 (e j) *
    (asepMeanFieldPair fEps ξ.2 (ξ.1 - torusVecStep (ε • e j)) ξ.1 -
      asepMeanFieldPair fEps ξ.2 ξ.1 (ξ.1 + torusVecStep (ε • e j))) +
    DR * phaseLaplacianTheta fEps ξ
theorem asepMasterRHS_def {m : ℕ} (e : Fin m → Vec2) (α β DR ε : ℝ) (fEps : PhaseTorus → ℝ) :
    asepMasterRHS e α β DR ε fEps = fun ξ ↦ ∑ j : Fin m, asepJumpRate α β ξ.2 (e j) *
      (asepMeanFieldPair fEps ξ.2 (ξ.1 - torusVecStep (ε • e j)) ξ.1 -
        asepMeanFieldPair fEps ξ.2 ξ.1 (ξ.1 + torusVecStep (ε • e j))) +
      DR * phaseLaplacianTheta fEps ξ := by rfl
@[simp, grind =] theorem asepMasterRHS_apply {m : ℕ} (e : Fin m → Vec2) (α β DR ε : ℝ)
    (fEps : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    asepMasterRHS e α β DR ε fEps ξ = ∑ j : Fin m, asepJumpRate α β ξ.2 (e j) *
      (asepMeanFieldPair fEps ξ.2 (ξ.1 - torusVecStep (ε • e j)) ξ.1 -
        asepMeanFieldPair fEps ξ.2 ξ.1 (ξ.1 + torusVecStep (ε • e j))) +
      DR * phaseLaplacianTheta fEps ξ := by rfl

/-- Rescaled ASEP master equation RHS `φ⁻¹ asepMasterRHS(φ f)` for `φ = N ε²`. -/
def asepRescaledMasterRHS {m : ℕ} (e : Fin m → Vec2) (α β DR φ ε : ℝ) (f : PhaseTorus → ℝ)
    (ξ : PhaseTorus) : ℝ := φ⁻¹ * asepMasterRHS e α β DR ε (fun η ↦ φ * f η) ξ
theorem asepRescaledMasterRHS_def {m : ℕ} (e : Fin m → Vec2) (α β DR φ ε : ℝ)
    (f : PhaseTorus → ℝ) : asepRescaledMasterRHS e α β DR φ ε f =
      fun ξ ↦ φ⁻¹ * asepMasterRHS e α β DR ε (fun η ↦ φ * f η) ξ := by rfl
@[simp, grind =] theorem asepRescaledMasterRHS_apply {m : ℕ} (e : Fin m → Vec2) (α β DR φ ε : ℝ)
    (f : PhaseTorus → ℝ) (ξ : PhaseTorus) : asepRescaledMasterRHS e α β DR φ ε f ξ =
      φ⁻¹ * asepMasterRHS e α β DR ε (fun η ↦ φ * f η) ξ := by rfl

/-- Simplified closed form of `asepRescaledMasterRHS` when `φ ≠ 0`. -/
theorem asepRescaledMasterRHS_eq_of_ne_zero {m : ℕ} (e : Fin m → Vec2) (α β DR : ℝ)
    {φ : ℝ} (hφ : φ ≠ 0) (ε : ℝ) (f : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    asepRescaledMasterRHS e α β DR φ ε f ξ = ∑ j : Fin m, asepJumpRate α β ξ.2 (e j) *
      (f (ξ.1 - torusVecStep (ε • e j), ξ.2) * (1 - φ * spaceDensity f ξ.1) -
        f ξ * (1 - φ * spaceDensity f (ξ.1 + torusVecStep (ε • e j)))) +
      DR * phaseLaplacianTheta f ξ := by
  have hρ : ∀ y, spaceDensity (fun η ↦ φ * f η) y = φ * spaceDensity f y := fun y ↦ by
    rw [spaceDensity_apply, spaceDensity_apply, integral_const_mul]
  have hθ : phaseLaplacianTheta (fun η ↦ φ * f η) ξ = φ * phaseLaplacianTheta f ξ := by
    rw [phaseLaplacianTheta_apply, phaseLaplacianTheta_apply,
      show (fun θ ↦ addCircleDeriv (fun ψ ↦ φ * f (ξ.1, ψ)) θ) =
        fun θ ↦ φ * addCircleDeriv (fun ψ ↦ f (ξ.1, ψ)) θ from funext fun θ ↦ by
          rw [addCircleDeriv_apply, addCircleDeriv_apply]; exact deriv_const_mul_field φ,
      addCircleDeriv_apply, addCircleDeriv_apply]; exact deriv_const_mul_field φ
  rw [asepRescaledMasterRHS_apply, asepMasterRHS_apply]
  simp only [asepMeanFieldPair_apply, hρ, hθ, mul_add, Finset.mul_sum]; congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hφ]
  · field_simp [hφ]

private lemma torusVecStep_zero_eq : torusVecStep (0 : Vec2) = 0 := by ext i; simp
private lemma torusVecStep_smul_coe (z : Fin 2 → ℝ) (t : ℝ) (v : Vec2) :
    (fun i : Fin 2 ↦ (z i : UnitAddCircle)) + torusVecStep (t • v) =
      fun i : Fin 2 ↦ ((z + t • v.ofLp) i : UnitAddCircle) := by
  ext i; simp [torusVecStep_apply, QuotientAddGroup.mk_add]

private lemma hasDerivAt_torus_vecStep {g : SpatialTorus → ℝ} (hg : IsSmoothSpatial 1 g)
    (x : SpatialTorus) (v : Vec2) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ g (x + torusVecStep (s • v)))
      (∑ r : Fin 2, v.ofLp r * torusPartDeriv g r (x + torusVecStep (t • v))) t := by
  obtain ⟨z, rfl⟩ := surjective_coe x; rw [isSmoothSpatial_iff] at hg
  have hdiff := hg.differentiable one_ne_zero (z + t • v.ofLp)
  refine (hdiff.hasFDerivAt.comp_hasDerivAt t
    ((((hasDerivAt_id t).smul_const v.ofLp).const_add z).congr_deriv (one_smul _ _))
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      simp [Function.comp_apply, torusLift_apply, torusVecStep_smul_coe])).congr_deriv ?_
  have hv : v.ofLp = ∑ r : Fin 2, v.ofLp r • Pi.single r (1 : ℝ) := by ext j; simp [Pi.single_apply]
  conv_lhs => arg 2; rw [hv]
  rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ by
    rw [map_smul, smul_eq_mul, ← torusPartDeriv_coe_eq_fderiv hdiff, torusVecStep_smul_coe]

private lemma exists_taylor_bound_torus_step {g : SpatialTorus → ℝ} (hg : IsSmoothSpatial 3 g)
    (x : SpatialTorus) (v : Vec2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 →
      |g (x + torusVecStep (t • v)) - (g x + t * ⟪spatialGrad g x, v⟫ + (t ^ 2 / 2) *
        ∑ r : Fin 2, v.ofLp r * ∑ s : Fin 2,
          v.ofLp s * torusPartDeriv (torusPartDeriv g r) s x)| ≤ C * |t| ^ 3 := by
  let ψ : ℝ → ℝ := fun s ↦ g (x + torusVecStep (s • v))
  have hψ_cd : ContDiff ℝ 3 ψ := by
    obtain ⟨z, rfl⟩ := surjective_coe x; rw [isSmoothSpatial_iff] at hg
    rw [show ψ = torusLift g ∘ fun s : ℝ ↦ z + s • v.ofLp from funext fun s ↦ by
      simp [ψ, torusLift_apply, torusVecStep_smul_coe]]
    exact hg.comp (contDiff_const.add ((contDiff_id (𝕜 := ℝ)).smul contDiff_const))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hψ_cd.continuous_iteratedDeriv 3 le_rfl).norm.continuousOn :
      ContinuousOn (fun s ↦ ‖iteratedDeriv 3 ψ s‖) (Icc (-1 : ℝ) 1))
  have hd1 : ∀ s : ℝ, deriv ψ s =
      ∑ r : Fin 2, v.ofLp r * torusPartDeriv g r (x + torusVecStep (s • v)) :=
    fun s ↦ (hasDerivAt_torus_vecStep (hg.of_le (by norm_num)) x v s).deriv
  have hd1_0 : deriv ψ 0 = ⟪spatialGrad g x, v⟫ := by
    rw [hd1 0, zero_smul, torusVecStep_zero_eq, add_zero, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [spatialGrad_apply_coord]
  have hd2_0 : deriv (deriv ψ) 0 = ∑ r : Fin 2, v.ofLp r * ∑ s : Fin 2,
      v.ofLp s * torusPartDeriv (torusPartDeriv g r) s x := by
    rw [show deriv ψ = fun s ↦
        ∑ r : Fin 2, v.ofLp r * torusPartDeriv g r (x + torusVecStep (s • v)) from funext hd1]
    exact (HasDerivAt.fun_sum fun r _ ↦ by
      simpa only [zero_smul, torusVecStep_zero_eq, add_zero] using (hasDerivAt_torus_vecStep
        (isSmoothSpatial_torusPartDeriv_one (hg.of_le (by norm_num)) r) x v 0).const_mul
          (v.ofLp r)).deriv
  refine ⟨M / 6, div_nonneg (le_trans (norm_nonneg _) (hM 0 ⟨by norm_num, by norm_num⟩))
    (by norm_num), fun t ht ↦ ?_⟩
  have hsub : uIcc (0 : ℝ) t ⊆ Icc (-1 : ℝ) 1 := by
    rw [abs_le] at ht; exact uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ht
  have htb := TauCeti.abs_sub_taylorWithinEval_le (f := ψ) (n := 2) (M := M) (x₀ := 0) (x := t)
    (fun _ _ ↦ hψ_cd.contDiffAt)
    (fun s hs ↦ by simpa [Real.norm_eq_abs] using hM s (hsub (uIoo_subset_uIcc_self hs)))
  rw [TauCeti.taylorWithinEval_univ_two, sub_zero, hd1_0, hd2_0,
    show ψ 0 = g x by simp [ψ, torusVecStep_zero_eq],
    show (Nat.factorial (2 + 1) : ℝ) = 6 by norm_num [Nat.factorial],
    show (2 : ℕ) + 1 = 3 from rfl] at htb
  calc |g (x + torusVecStep (t • v)) - (g x + t * ⟪spatialGrad g x, v⟫ + (t ^ 2 / 2) *
          ∑ r : Fin 2, v.ofLp r * ∑ s : Fin 2, v.ofLp s * torusPartDeriv (torusPartDeriv g r) s x)|
      = |ψ t - (g x + ⟪spatialGrad g x, v⟫ * t + (1 / 2 * ∑ r : Fin 2, v.ofLp r *
          ∑ s : Fin 2, v.ofLp s * torusPartDeriv (torusPartDeriv g r) s x) * t ^ 2)| := by
          congr 2; ring
    _ ≤ M * |t| ^ 3 / 6 := htb
    _ = (M / 6) * |t| ^ 3 := by ring

private lemma abs_sub_taylor_neg_step {g : SpatialTorus → ℝ} (hg : IsSmoothSpatial 3 g)
    (x : SpatialTorus) (v : Vec2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      |g (x - torusVecStep (ε • v)) - (g x - ε * ⟪spatialGrad g x, v⟫ + (ε ^ 2 / 2) *
        ∑ r : Fin 2, v.ofLp r * ∑ s : Fin 2,
          v.ofLp s * torusPartDeriv (torusPartDeriv g r) s x)| ≤ C * ε ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := exists_taylor_bound_torus_step hg x v
  refine ⟨C, hC0, fun ε hε0 hε1 ↦ ?_⟩
  have hneg : x - torusVecStep (ε • v) = x + torusVecStep ((-ε) • v) := by
    ext i; simp [torusVecStep_apply, sub_eq_add_neg, QuotientAddGroup.mk_neg]
  simpa only [← hneg, neg_mul, neg_sq, abs_neg, abs_of_pos hε0, ← sub_eq_add_neg] using
    hC (-ε) (by rw [abs_neg, abs_of_pos hε0]; exact hε1)

private lemma sum_isotropic_hessian_eq {m : ℕ} {e : Fin m → Vec2} {c : ℝ}
    (he : IsIsotropicJumpStencil e c) (g : SpatialTorus → ℝ) (x : SpatialTorus) :
    (∑ j : Fin m, ∑ r : Fin 2, (e j).ofLp r *
        ∑ s : Fin 2, (e j).ofLp s * torusPartDeriv (torusPartDeriv g r) s x) =
      c * spatialLaplacian g x := by
  simp_rw [Finset.mul_sum]
  calc ∑ j : Fin m, ∑ r : Fin 2, ∑ s : Fin 2,
        (e j).ofLp r * ((e j).ofLp s * torusPartDeriv (torusPartDeriv g r) s x)
      = ∑ r : Fin 2, ∑ s : Fin 2, (∑ j : Fin m, (e j).ofLp r * (e j).ofLp s) *
          torusPartDeriv (torusPartDeriv g r) s x := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm, Finset.sum_congr rfl]; intro s _
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ r : Fin 2, ∑ s : Fin 2, (if r = s then c else 0) *
          torusPartDeriv (torusPartDeriv g r) s x := by simp_rw [he.sum_mul_coord]
    _ = c * spatialLaplacian g x := by
        rw [spatialLaplacian_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by fin_cases r <;> simp

private lemma tendsto_sum_bound_zero {m : ℕ} (F : Fin m → ℝ → ℝ) (g h : ℝ → ℝ) (Lg : ℝ)
    (hg : Tendsto g (𝓝[>] 0) (𝓝 Lg)) (hh : Tendsto h (𝓝[>] 0) (𝓝 0))
    (hb : ∀ j : Fin m, ∃ K : ℝ, ∀ᶠ ε in 𝓝[>] 0, |F j ε| ≤ K * ‖g ε‖ * ‖h ε‖) :
    Tendsto (fun ε ↦ ∑ j : Fin m, F j ε) (𝓝[>] 0) (𝓝 0) := by
  have h0 : ∀ j : Fin m, Tendsto (F j) (𝓝[>] 0) (𝓝 0) := fun j ↦ by
    obtain ⟨K, hK⟩ := hb j
    exact squeeze_zero_norm' (a := fun ε ↦ K * ‖g ε‖ * ‖h ε‖) hK
      (by simpa [mul_zero] using ((tendsto_const_nhds (x := K)).mul hg.norm).mul hh.norm)
  classical
  have hs : ∀ s : Finset (Fin m), Tendsto (fun ε ↦ ∑ j ∈ s, F j ε) (𝓝[>] 0) (𝓝 0) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; simpa using (h0 a).add ih
  exact hs Finset.univ

private def model4AdvFlux (φ : ℝ) (f : PhaseTorus → ℝ) (η : PhaseTorus) : Vec2 :=
  (f η * (1 - φ * spaceDensity f η.1)) • orientationVec η.2

private def model4DiffFlux (φ : ℝ) (f : PhaseTorus → ℝ) (η : PhaseTorus) : Vec2 :=
  (1 - φ * spaceDensity f η.1) • phaseGradX f η + (φ * f η) • spatialGrad (spaceDensity f) η.1

private lemma torusPartDeriv_model4AdvFlux (φ : ℝ) {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f)
    (hρ1 : ContDiff ℝ 1 (torusLift (spaceDensity f))) (r : Fin 2) (η : PhaseTorus) :
    torusPartDeriv (fun y ↦ (model4AdvFlux φ f (y, η.2)).ofLp r) r η.1 =
      ((phaseGradX f η).ofLp r * (1 - φ * spaceDensity f η.1) -
        φ * f η * torusPartDeriv (spaceDensity f) r η.1) * (orientationVec η.2).ofLp r := by
  have h1 := hasDerivAt_torus_single ((isSmoothSpatial_iff 1 _).1 (hf.spatialSlice η.2)) r η.1 0
  have hρ := hasDerivAt_torus_single hρ1 r η.1 0
  have hd : HasDerivAt (fun s : ℝ ↦ (model4AdvFlux φ f (η.1 + Pi.single r ↑s, η.2)).ofLp r)
      ((torusPartDeriv (fun x ↦ f (x, η.2)) r (η.1 + Pi.single r ↑0) *
          (1 - φ * spaceDensity f (η.1 + Pi.single r ↑0)) +
        f (η.1 + Pi.single r ↑0, η.2) *
          (0 - φ * torusPartDeriv (spaceDensity f) r (η.1 + Pi.single r ↑0))) *
        (orientationVec η.2).ofLp r) 0 :=
    ((h1.mul ((hasDerivAt_const 0 (1 : ℝ)).sub (hρ.const_mul φ))).mul_const _).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by
        simp only [Pi.mul_apply, Pi.sub_apply, model4AdvFlux, PiLp.smul_apply, smul_eq_mul])
  rw [torusPartDeriv_apply, hd.deriv]
  simp only [Pi.single_zero, add_zero, phaseGradX_apply_coord]; ring

private lemma torusPartDeriv_model4DiffFlux (φ : ℝ) {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f)
    (hρ2 : IsSmoothSpatial 2 (spaceDensity f)) (r : Fin 2) (η : PhaseTorus) :
    torusPartDeriv (fun y ↦ (model4DiffFlux φ f (y, η.2)).ofLp r) r η.1 =
      (1 - φ * spaceDensity f η.1) *
          torusPartDeriv (fun y ↦ (phaseGradX f (y, η.2)).ofLp r) r η.1 +
        (φ * f η) * torusPartDeriv (torusPartDeriv (spaceDensity f) r) r η.1 := by
  have h1 := hasDerivAt_torus_single
    ((isSmoothSpatial_iff 1 _).1 ((hf.of_le one_le_two).spatialSlice η.2)) r η.1 0
  have hρ := hasDerivAt_torus_single ((isSmoothSpatial_iff 1 _).1 (hρ2.of_le one_le_two)) r η.1 0
  have hgf := hasDerivAt_torus_single
    ((isSmoothSpatial_iff 1 _).1 ((isSmoothPhase_phaseGradX_coord_one hf r).spatialSlice η.2))
    r η.1 0
  have hgρ := hasDerivAt_torus_single
    ((isSmoothSpatial_iff 1 _).1 (isSmoothSpatial_torusPartDeriv_one hρ2 r)) r η.1 0
  have hd : HasDerivAt (fun s : ℝ ↦ (model4DiffFlux φ f (η.1 + Pi.single r ↑s, η.2)).ofLp r)
      (((0 - φ * torusPartDeriv (spaceDensity f) r (η.1 + Pi.single r ↑0)) *
          (phaseGradX f (η.1 + Pi.single r ↑0, η.2)).ofLp r +
        (1 - φ * spaceDensity f (η.1 + Pi.single r ↑0)) *
          torusPartDeriv (fun x ↦ (phaseGradX f (x, η.2)).ofLp r) r (η.1 + Pi.single r ↑0)) +
       (φ * torusPartDeriv (fun x ↦ f (x, η.2)) r (η.1 + Pi.single r ↑0) *
          torusPartDeriv (spaceDensity f) r (η.1 + Pi.single r ↑0) +
        φ * f (η.1 + Pi.single r ↑0, η.2) *
          torusPartDeriv (torusPartDeriv (spaceDensity f) r) r (η.1 + Pi.single r ↑0))) 0 :=
    ((((hasDerivAt_const 0 (1 : ℝ)).sub (hρ.const_mul φ)).mul hgf).add
      ((h1.const_mul φ).mul hgρ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, model4DiffFlux, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, spatialGrad_apply_coord])
  rw [torusPartDeriv_apply, hd.deriv]
  simp only [Pi.single_zero, add_zero, phaseGradX_apply_coord]; ring

private lemma unrescaledModel4RHS_expanded (v₀ DT DR φ : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) (x : SpatialTorus) (θ : AngleCircle) :
    unrescaledModel4RHS v₀ DT DR φ f (x, θ) =
      -v₀ * ((1 - φ * spaceDensity f x) * ⟪spatialGrad (fun y ↦ f (y, θ)) x, orientationVec θ⟫ -
          φ * f (x, θ) * ⟪spatialGrad (spaceDensity f) x, orientationVec θ⟫) +
        DT * ((1 - φ * spaceDensity f x) * spatialLaplacian (fun y ↦ f (y, θ)) x +
          φ * f (x, θ) * spatialLaplacian (spaceDensity f) x) +
        DR * phaseLaplacianTheta f (x, θ) := by
  have hρ2 := isSmoothSpatial_spaceDensity_nat hf
  have hρ1 := (isSmoothSpatial_iff 1 _).1 (hρ2.of_le one_le_two)
  have hadv : phaseDivX (model4AdvFlux φ f) (x, θ) =
      (1 - φ * spaceDensity f x) * ⟪spatialGrad (fun y ↦ f (y, θ)) x, orientationVec θ⟫ -
        φ * f (x, θ) * ⟪spatialGrad (spaceDensity f) x, orientationVec θ⟫ := by
    rw [phaseDivX_apply, PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [torusPartDeriv_model4AdvFlux φ (hf.of_le one_le_two) hρ1 r (x, θ), phaseGradX_apply_coord]
    simp only [spatialGrad_apply_coord, RCLike.inner_apply, RCLike.conj_to_real]; ring
  have hdiff : phaseDivX (model4DiffFlux φ f) (x, θ) =
      (1 - φ * spaceDensity f x) * spatialLaplacian (fun y ↦ f (y, θ)) x +
        φ * f (x, θ) * spatialLaplacian (spaceDensity f) x := by
    rw [phaseDivX_apply, spatialLaplacian_apply, spatialLaplacian_apply, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [torusPartDeriv_model4DiffFlux φ hf hρ2 r (x, θ)]; simp only [phaseGradX_apply_coord]
  rw [unrescaledModel4RHS_apply]
  change -v₀ * phaseDivX (model4AdvFlux φ f) (x, θ) +
    DT * phaseDivX (model4DiffFlux φ f) (x, θ) + DR * phaseLaplacianTheta f (x, θ) = _
  rw [hadv, hdiff]

/-- Rigorous hydrodynamic Taylor limit (`ε → 0⁺`) of the rescaled mean-field active ASEP master
equation (`unrescaledModel4RHS`) for any `C³` density `f` and isotropic jump stencil `e`. -/
theorem tendsto_asepRescaledMasterRHS {m : ℕ} {e : Fin m → Vec2} {c : ℝ}
    (he : IsIsotropicJumpStencil e c) {α β : ℝ → ℝ} (v₀ DT DR φ : ℝ) (hφ : φ ≠ 0)
    {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 3 f) (ξ : PhaseTorus)
    (hα : Tendsto (fun ε ↦ (c / 2) * ε ^ 2 * α ε) (𝓝[>] 0) (𝓝 DT))
    (hαβ : Tendsto (fun ε ↦ c * ε * α ε * β ε) (𝓝[>] 0) (𝓝 v₀))
    (hβ : Tendsto β (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ asepRescaledMasterRHS e (α ε) (β ε) DR φ ε f ξ)
      (𝓝[>] 0) (𝓝 (unrescaledModel4RHS v₀ DT DR φ f ξ)) := by
  rcases ξ with ⟨x, θ⟩
  let f₀ := f (x, θ); let ρ₀ := spaceDensity f x
  let fθ : SpatialTorus → ℝ := fun y ↦ f (y, θ); let ρ : SpatialTorus → ℝ := spaceDensity f
  let D1f : Fin m → ℝ := fun j ↦ ⟪spatialGrad fθ x, e j⟫
  let D1ρ : Fin m → ℝ := fun j ↦ ⟪spatialGrad ρ x, e j⟫
  let D2f : Fin m → ℝ := fun j ↦ ∑ r : Fin 2,
    (e j).ofLp r * ∑ s : Fin 2, (e j).ofLp s * torusPartDeriv (torusPartDeriv fθ r) s x
  let D2ρ : Fin m → ℝ := fun j ↦ ∑ r : Fin 2,
    (e j).ofLp r * ∑ s : Fin 2, (e j).ofLp s * torusPartDeriv (torusPartDeriv ρ r) s x
  let A : Fin m → ℝ := fun j ↦ -(1 - φ * ρ₀) * D1f j + φ * f₀ * D1ρ j
  let Q : Fin m → ℝ := fun j ↦ (1 - φ * ρ₀) * D2f j + φ * f₀ * D2ρ j
  let R : Fin m → ℝ → ℝ := fun j ε ↦ (1 - φ * ρ₀) * (fθ (x - torusVecStep (ε • e j)) -
      (f₀ - ε * D1f j + (ε ^ 2 / 2) * D2f j)) +
    φ * f₀ * (ρ (x + torusVecStep (ε • e j)) - (ρ₀ + ε * D1ρ j + (ε ^ 2 / 2) * D2ρ j))
  have hR_bound : ∀ j : Fin m, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → |R j ε| ≤ C * ε ^ 3 :=
    fun j ↦ by
      obtain ⟨Cf, _, hCf⟩ := abs_sub_taylor_neg_step (hf.spatialSlice θ) x (e j)
      obtain ⟨Cρ, _, hCρ⟩ := exists_taylor_bound_torus_step
        (isSmoothSpatial_spaceDensity_nat hf) x (e j)
      refine ⟨|1 - φ * ρ₀| * Cf + |φ * f₀| * Cρ, by positivity, fun ε hε0 hε1 ↦ ?_⟩
      calc |R j ε| ≤ |1 - φ * ρ₀| * |fθ (x - torusVecStep (ε • e j)) -
              (f₀ - ε * D1f j + (ε ^ 2 / 2) * D2f j)| +
            |φ * f₀| * |ρ (x + torusVecStep (ε • e j)) -
              (ρ₀ + ε * D1ρ j + (ε ^ 2 / 2) * D2ρ j)| :=
            le_trans (abs_add_le _ _) (by rw [abs_mul, abs_mul])
        _ ≤ |1 - φ * ρ₀| * (Cf * ε ^ 3) + |φ * f₀| * (Cρ * ε ^ 3) := by
            gcongr; exacts [hCf ε hε0 hε1,
              by simpa only [ρ, ρ₀, D1ρ, D2ρ, abs_of_pos hε0] using hCρ ε (by rwa [abs_of_pos hε0])]
        _ = (|1 - φ * ρ₀| * Cf + |φ * f₀| * Cρ) * ε ^ 3 := by ring
  let s : Fin m → ℝ → ℝ := fun j ε ↦ β ε * ⟪orientationVec θ, e j⟫
  let expRem : Fin m → ℝ → ℝ := fun j ε ↦ Real.exp (s j ε) - (1 + s j ε)
  have hsumA0 : ∑ j : Fin m, A j = 0 := by
    have h1 : ∑ j : Fin m, D1f j = 0 := by simp only [D1f, ← inner_sum, he.2.1, inner_zero_right]
    have h2 : ∑ j : Fin m, D1ρ j = 0 := by simp only [D1ρ, ← inner_sum, he.2.1, inner_zero_right]
    simp only [A, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, mul_zero, add_zero]
  have hsumQ : ∑ j : Fin m, Q j =
      c * ((1 - φ * ρ₀) * spatialLaplacian fθ x + φ * f₀ * spatialLaplacian ρ x) := by
    simp only [Q, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_isotropic_hessian_eq he fθ x, sum_isotropic_hessian_eq he ρ x]; ring
  have hsum_sA : ∑ j : Fin m, ⟪orientationVec θ, e j⟫ * A j = c *
      (-(1 - φ * ρ₀) * ⟪spatialGrad fθ x, orientationVec θ⟫ +
        φ * f₀ * ⟪spatialGrad ρ x, orientationVec θ⟫) := by
    have h1 : ∀ w : Vec2, ∑ j : Fin m, ⟪orientationVec θ, e j⟫ * ⟪w, e j⟫ =
        c * ⟪w, orientationVec θ⟫ := fun w ↦ by
      calc ∑ j : Fin m, ⟪orientationVec θ, e j⟫ * ⟪w, e j⟫
          = ∑ j : Fin m, ⟪w, ⟪e j, orientationVec θ⟫ • e j⟫ := Finset.sum_congr rfl fun j _ ↦ by
            rw [inner_smul_right, real_inner_comm (e j) (orientationVec θ), mul_comm]
        _ = c * ⟪w, orientationVec θ⟫ := by rw [← inner_sum, he.2.2, inner_smul_right]
    rw [show (fun j : Fin m ↦ ⟪orientationVec θ, e j⟫ * A j) = fun j ↦
        -(1 - φ * ρ₀) * (⟪orientationVec θ, e j⟫ * D1f j) +
          φ * f₀ * (⟪orientationVec θ, e j⟫ * D1ρ j) from funext fun j ↦ by dsimp only [A]; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp only [D1f, D1ρ]; rw [h1, h1]; ring
  have hcpos : 0 < c := he.1; have hcne : c ≠ 0 := hcpos.ne'
  have hterm2 : Tendsto (fun ε ↦ ∑ j : Fin m, (α ε * (ε ^ 2 / 2)) * Q j) (𝓝[>] 0)
      (𝓝 (DT * ((1 - φ * ρ₀) * spatialLaplacian fθ x + φ * f₀ * spatialLaplacian ρ x))) := by
    rw [show (fun ε ↦ ∑ j : Fin m, (α ε * (ε ^ 2 / 2)) * Q j) = fun ε ↦ ((c / 2) * ε ^ 2 * α ε) *
        ((1 - φ * ρ₀) * spatialLaplacian fθ x + φ * f₀ * spatialLaplacian ρ x) from funext fun ε ↦
      by rw [← Finset.mul_sum, hsumQ]; field_simp [hcne]]
    exact hα.mul_const _
  have hterm4 : Tendsto (fun ε ↦ ∑ j : Fin m, (α ε * s j ε) * (ε * A j)) (𝓝[>] 0)
      (𝓝 (-v₀ * ((1 - φ * ρ₀) * ⟪spatialGrad fθ x, orientationVec θ⟫ -
          φ * f₀ * ⟪spatialGrad ρ x, orientationVec θ⟫))) := by
    rw [show (fun ε ↦ ∑ j : Fin m, (α ε * s j ε) * (ε * A j)) = fun ε ↦ (c * ε * α ε * β ε) *
        (-(1 - φ * ρ₀) * ⟪spatialGrad fθ x, orientationVec θ⟫ +
          φ * f₀ * ⟪spatialGrad ρ x, orientationVec θ⟫) from funext fun ε ↦ by
      rw [show (fun j : Fin m ↦ (α ε * s j ε) * (ε * A j)) =
          fun j ↦ (ε * α ε * β ε) * (⟪orientationVec θ, e j⟫ * A j) from
        funext fun j ↦ by dsimp only [s]; ring, ← Finset.mul_sum, hsum_sA]
      field_simp [hcne]]
    convert hαβ.mul_const _ using 2; ring
  have hIoc : Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT zero_lt_one
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hterm3 : Tendsto (fun ε ↦ ∑ j : Fin m, α ε * R j ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_sum_bound_zero (fun j ε ↦ α ε * R j ε) (fun ε ↦ (c / 2) * ε ^ 2 * α ε) id DT hα hid
      fun j ↦ by
        obtain ⟨Cj, _, hCj⟩ := hR_bound j; refine ⟨(2 / c) * Cj, ?_⟩
        filter_upwards [hIoc] with ε ⟨hε0, hε1⟩
        have habs : |α ε| = (2 / c) * ‖(c / 2) * ε ^ 2 * α ε‖ * (ε ^ 2)⁻¹ := by
          conv_lhs => rw [show α ε = (2 / c) * ((c / 2) * ε ^ 2 * α ε) * (ε ^ 2)⁻¹ by
            field_simp [hcne, hε0.ne']]
          rw [abs_mul, abs_mul, abs_of_pos (div_pos two_pos hcpos), abs_inv,
            abs_of_pos (sq_pos_of_pos hε0), Real.norm_eq_abs]
        rw [abs_mul, habs]
        calc _ ≤ (2 / c * ‖c / 2 * ε ^ 2 * α ε‖ * (ε ^ 2)⁻¹) * (Cj * ε ^ 3) := by
                gcongr; exact hCj ε hε0 hε1
          _ = (2 / c * Cj) * ‖c / 2 * ε ^ 2 * α ε‖ * ‖(id ε : ℝ)‖ := by
                simp_rw [id_eq, Real.norm_eq_abs, abs_of_pos hε0]; field_simp [hε0.ne']
  have hterm5 : Tendsto (fun ε ↦ ∑ j : Fin m, (α ε * s j ε) * ((ε ^ 2 / 2) * Q j + R j ε))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_sum_bound_zero (fun j ε ↦ (α ε * s j ε) * ((ε ^ 2 / 2) * Q j + R j ε))
      (fun ε ↦ c * ε * α ε * β ε) id v₀ hαβ hid fun j ↦ by
        obtain ⟨Cj, _, hCj⟩ := hR_bound j
        refine ⟨c⁻¹ * |⟪orientationVec θ, e j⟫| * (|Q j| / 2 + Cj), ?_⟩
        filter_upwards [hIoc] with ε ⟨hε0, hε1⟩
        have hcub : ε ^ 3 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
        have hrem : |(ε ^ 2 / 2) * Q j + R j ε| ≤ (|Q j| / 2 + Cj) * ε ^ 2 :=
          calc |(ε ^ 2 / 2) * Q j + R j ε| ≤ (ε ^ 2 / 2) * |Q j| + Cj * ε ^ 3 :=
                le_trans (abs_add_le _ _) (by
                  rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg ε) two_pos.le)]
                  gcongr; exact hCj ε hε0 hε1)
            _ ≤ (ε ^ 2 / 2) * |Q j| + Cj * ε ^ 2 := by gcongr
            _ = (|Q j| / 2 + Cj) * ε ^ 2 := by ring
        have habs : |α ε * s j ε| =
            c⁻¹ * |⟪orientationVec θ, e j⟫| * ‖c * ε * α ε * β ε‖ * ε⁻¹ := by
          conv_lhs => rw [show α ε * s j ε = c⁻¹ * ⟪orientationVec θ, e j⟫ *
            (c * ε * α ε * β ε) * ε⁻¹ by dsimp only [s]; field_simp [hcne, hε0.ne']]
          rw [abs_mul, abs_mul, abs_mul, abs_inv, abs_of_pos hcpos, abs_inv,
            abs_of_pos hε0, Real.norm_eq_abs]
        rw [abs_mul, habs]
        calc _ ≤ (c⁻¹ * |⟪orientationVec θ, e j⟫| * ‖c * ε * α ε * β ε‖ * ε⁻¹) *
                ((|Q j| / 2 + Cj) * ε ^ 2) := by gcongr
          _ = (c⁻¹ * |⟪orientationVec θ, e j⟫| * (|Q j| / 2 + Cj)) *
                ‖c * ε * α ε * β ε‖ * ‖(id ε : ℝ)‖ := by
                simp_rw [id_eq, Real.norm_eq_abs, abs_of_pos hε0]; field_simp [hε0.ne']
  have hterm6 : Tendsto (fun ε ↦ ∑ j : Fin m, α ε * expRem j ε *
      (ε * A j + (ε ^ 2 / 2) * Q j + R j ε)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_sum_bound_zero (fun j ε ↦ α ε * expRem j ε * (ε * A j + (ε ^ 2 / 2) * Q j + R j ε))
      (fun ε ↦ c * ε * α ε * β ε) β v₀ hαβ hβ fun j ↦ by
        obtain ⟨Cj, _, hCj⟩ := hR_bound j
        have hs_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |s j ε| ≤ 1 :=
          ((by simpa only [s, zero_mul] using hβ.mul_const ⟪orientationVec θ, e j⟫ :
            Tendsto (s j) (𝓝[>] 0) (𝓝 0)).eventually (Metric.ball_mem_nhds 0 zero_lt_one)).mono
            fun ε hε ↦ (by rwa [Real.dist_eq, sub_zero] at hε : |s j ε| < 1).le
        refine ⟨(3 / 4 : ℝ) * c⁻¹ * ⟪orientationVec θ, e j⟫ ^ 2 * (|A j| + |Q j| / 2 + Cj), ?_⟩
        filter_upwards [hIoc, hs_le] with ε ⟨hε0, hε1⟩ hs1
        have hexp : |expRem j ε| ≤ (3 / 4) * s j ε ^ 2 := by
          have hb := Real.exp_bound hs1 (n := 2) (by norm_num)
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
            Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one,
            Nat.reduceSucc, Nat.factorial_two, Nat.cast_ofNat] at hb
          rw [show Real.exp (s j ε) - (1 + s j ε) = expRem j ε from rfl, sq_abs] at hb
          exact le_trans hb (by norm_num; rw [mul_comm])
        have hB_bd : |ε * A j + (ε ^ 2 / 2) * Q j + R j ε| ≤ (|A j| + |Q j| / 2 + Cj) * ε := by
          have hsq : ε ^ 2 ≤ ε := by nlinarith
          have hcub : ε ^ 3 ≤ ε := le_trans (by nlinarith [sq_nonneg ε]) hsq
          calc |ε * A j + (ε ^ 2 / 2) * Q j + R j ε|
              ≤ |ε * A j + (ε ^ 2 / 2) * Q j| + |R j ε| := abs_add_le _ _
            _ ≤ (ε * |A j| + (ε ^ 2 / 2) * |Q j|) + Cj * ε ^ 3 :=
                add_le_add (le_trans (abs_add_le _ _) (by
                  rw [abs_mul, abs_mul, abs_of_pos hε0,
                    abs_of_nonneg (div_nonneg (sq_nonneg ε) two_pos.le)])) (hCj ε hε0 hε1)
            _ ≤ (ε * |A j| + (ε / 2) * |Q j|) + Cj * ε := by gcongr
            _ = (|A j| + |Q j| / 2 + Cj) * ε := by ring
        have hα_s2 : |α ε| * (s j ε ^ 2 * ε) =
            c⁻¹ * ⟪orientationVec θ, e j⟫ ^ 2 * ‖c * ε * α ε * β ε‖ * ‖β ε‖ := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, show c * ε * α ε * β ε = (c * ε) * (α ε * β ε) by
            ring, abs_mul, abs_of_pos (mul_pos hcpos hε0), abs_mul]
          dsimp only [s]; rw [mul_pow, ← sq_abs (β ε)]; field_simp [hcne]
        rw [abs_mul, abs_mul]
        calc |α ε| * |expRem j ε| * |ε * A j + (ε ^ 2 / 2) * Q j + R j ε|
            ≤ |α ε| * ((3 / 4) * s j ε ^ 2) * ((|A j| + |Q j| / 2 + Cj) * ε) := by gcongr
          _ = (3 / 4) * (|A j| + |Q j| / 2 + Cj) * (|α ε| * (s j ε ^ 2 * ε)) := by ring
          _ = _ := by rw [hα_s2]; ring
  have hcomb := ((hterm2.add hterm4).add ((hterm3.add hterm5).add hterm6)).add
    (tendsto_const_nhds (x := DR * phaseLaplacianTheta f (x, θ)))
  simp only [add_zero] at hcomb
  rw [show DT * ((1 - φ * ρ₀) * spatialLaplacian fθ x + φ * f₀ * spatialLaplacian ρ x) +
      -v₀ * ((1 - φ * ρ₀) * ⟪spatialGrad fθ x, orientationVec θ⟫ -
        φ * f₀ * ⟪spatialGrad ρ x, orientationVec θ⟫) +
      DR * phaseLaplacianTheta f (x, θ) = unrescaledModel4RHS v₀ DT DR φ f (x, θ) by
    rw [unrescaledModel4RHS_expanded v₀ DT DR φ (hf.of_le (by norm_num)) x θ]
    dsimp only [fθ, ρ, f₀, ρ₀]; ring] at hcomb
  refine hcomb.congr fun ε ↦ ?_
  rw [asepRescaledMasterRHS_eq_of_ne_zero e (α ε) (β ε) DR hφ ε f (x, θ)]
  have hterm1_0 : ∑ j : Fin m, α ε * (ε * A j) = 0 := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, hsumA0, mul_zero, mul_zero]
  have hpt : ∀ j : Fin m, asepJumpRate (α ε) (β ε) θ (e j) *
      (f (x - torusVecStep (ε • e j), θ) * (1 - φ * spaceDensity f x) -
        f (x, θ) * (1 - φ * spaceDensity f (x + torusVecStep (ε • e j)))) =
      α ε * (ε * A j) + (α ε * (ε ^ 2 / 2)) * Q j + (α ε * s j ε) * (ε * A j) +
        α ε * R j ε + (α ε * s j ε) * ((ε ^ 2 / 2) * Q j + R j ε) +
        α ε * expRem j ε * (ε * A j + (ε ^ 2 / 2) * Q j + R j ε) := fun j ↦ by
    rw [asepJumpRate_apply, show α ε * Real.exp (β ε * ⟪orientationVec θ, e j⟫) =
      α ε * (1 + s j ε + expRem j ε) by dsimp only [s, expRem]; ring]
    dsimp only [A, Q, R, fθ, ρ, f₀, ρ₀]; ring
  simp_rw [hpt, Finset.sum_add_distrib, hterm1_0]; ring

/-- Hydrodynamic Taylor limit of `asepRescaledMasterRHS` assuming `β = O(ε)` at `0⁺`. -/
theorem tendsto_asepRescaledMasterRHS_of_isBigO {m : ℕ} {e : Fin m → Vec2} {c : ℝ}
    (he : IsIsotropicJumpStencil e c) {α β : ℝ → ℝ} (v₀ DT DR φ : ℝ) (hφ : φ ≠ 0)
    {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 3 f) (ξ : PhaseTorus)
    (hα : Tendsto (fun ε ↦ (c / 2) * ε ^ 2 * α ε) (𝓝[>] 0) (𝓝 DT))
    (hαβ : Tendsto (fun ε ↦ c * ε * α ε * β ε) (𝓝[>] 0) (𝓝 v₀))
    (hβ : β =O[𝓝[>] 0] id) :
    Tendsto (fun ε ↦ asepRescaledMasterRHS e (α ε) (β ε) DR φ ε f ξ)
      (𝓝[>] 0) (𝓝 (unrescaledModel4RHS v₀ DT DR φ f ξ)) :=
  tendsto_asepRescaledMasterRHS he v₀ DT DR φ hφ hf ξ hα hαβ
    (hβ.trans_tendsto (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))

/-- Hydrodynamic limit on the standard square lattice (`c = 2`, `α_ε = D_T / ε²`,
`β_ε = v₀ ε / (2 D_T)`). -/
theorem tendsto_asepRescaledMasterRHS_square (v₀ : ℝ) {DT : ℝ} (hDT : DT ≠ 0)
    (DR φ : ℝ) (hφ : φ ≠ 0) {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 3 f) (ξ : PhaseTorus) :
    Tendsto (fun ε ↦ asepRescaledMasterRHS squareJumpStencil (DT / ε ^ 2)
        (v₀ * ε / (2 * DT)) DR φ ε f ξ)
      (𝓝[>] 0) (𝓝 (unrescaledModel4RHS v₀ DT DR φ f ξ)) := by
  have hev_α : (fun ε : ℝ ↦ (2 / 2 : ℝ) * ε ^ 2 * (DT / ε ^ 2)) =ᶠ[𝓝[>] 0] fun _ ↦ DT := by
    filter_upwards [self_mem_nhdsWithin] with ε hε; field_simp [ne_of_gt hε]
  have hev_αβ : (fun ε : ℝ ↦ (2 : ℝ) * ε * (DT / ε ^ 2) * (v₀ * ε / (2 * DT))) =ᶠ[𝓝[>] 0]
      fun _ ↦ v₀ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε; field_simp [ne_of_gt hε, hDT]
  have hβ0 : Tendsto (fun ε : ℝ ↦ (v₀ / (2 * DT)) * ε) (𝓝[>] 0) (𝓝 ((v₀ / (2 * DT)) * 0)) :=
    tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  rw [mul_zero] at hβ0
  exact tendsto_asepRescaledMasterRHS isIsotropicJumpStencil_squareJumpStencil v₀ DT DR φ hφ hf ξ
    (tendsto_const_nhds.congr' hev_α.symm) (tendsto_const_nhds.congr' hev_αβ.symm)
    (hβ0.congr fun ε ↦ by ring)

/-- Macroscopic continuity equation for Model 4 obtained by integrating `unrescaledModel4RHS` over
the orientation circle (`∂_t ρ + v₀ ∇ · [(1 - φ ρ) p] = D_T Δρ`). -/
theorem integral_unrescaledModel4RHS (v₀ DT DR φ : ℝ) {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 2 f) (x : SpatialTorus) :
    (∫ θ : AngleCircle, unrescaledModel4RHS v₀ DT DR φ f (x, θ)) =
      -v₀ * spatialDiv (fun y ↦ (1 - φ * spaceDensity f y) • polarisation f y) x +
        DT * spatialLaplacian (spaceDensity f) x := by
  have hf1 := hf.of_le one_le_two; have hρ_2 := isSmoothSpatial_spaceDensity_nat hf
  have hρ_1 : ContDiff ℝ 1 (torusLift (spaceDensity f)) :=
    (isSmoothSpatial_iff 1 _).1 (hρ_2.of_le one_le_two)
  have hρ_c := continuous_of_contDiff_torusLift hρ_1
  have hgf_diag_c : ∀ i : Fin 2, Continuous fun η : PhaseTorus ↦
      torusPartDeriv (fun y ↦ (phaseGradX f (y, η.2)).ofLp i) i η.1 := fun i ↦
    (continuous_phaseGradX_coord (isSmoothPhase_phaseGradX_coord_one hf i) i).congr
      fun η ↦ by simp [phaseGradX_apply_coord]
  have hadv_part_c : ∀ i : Fin 2, Continuous fun p : PhaseTorus ↦
      torusPartDeriv (fun y ↦ (model4AdvFlux φ f (y, p.2)).ofLp i) i p.1 := fun i ↦ by
    simp_rw [torusPartDeriv_model4AdvFlux φ hf1 hρ_1 i]
    exact (((continuous_phaseGradX_coord hf1 i).mul (continuous_const.sub (continuous_const.mul
      (hρ_c.comp continuous_fst)))).sub ((continuous_const.mul hf1.continuous).mul
      ((continuous_torusPartDeriv hρ_1 i).comp continuous_fst))).mul
      ((continuous_orientationVec_coord i).comp continuous_snd)
  have hadv_c : Continuous fun η ↦ phaseDivX (model4AdvFlux φ f) η := by
    simp_rw [phaseDivX_apply]; exact continuous_finsetSum _ fun i _ ↦ hadv_part_c i
  have hdiff_c : Continuous fun η ↦ phaseDivX (model4DiffFlux φ f) η := by
    simp_rw [phaseDivX_apply, torusPartDeriv_model4DiffFlux φ hf hρ_2]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    have hd2ρ := continuous_torusPartDeriv
      ((isSmoothSpatial_iff 1 _).1 (isSmoothSpatial_torusPartDeriv_one hρ_2 i)) i
    exact ((continuous_const.sub (continuous_const.mul (hρ_c.comp continuous_fst))).mul
      (hgf_diag_c i)).add ((continuous_const.mul hf1.continuous).mul (hd2ρ.comp continuous_fst))
  have hθ_cd : ContDiff ℝ 1 fun s : ℝ ↦ phaseDerivTheta f (x, (s : AngleCircle)) := by
    obtain ⟨z, rfl⟩ := surjective_coe x
    have hf2' : ContDiff ℝ 2 (phaseLift f) := (isSmoothPhase_iff 2 f).mp hf
    rw [show (fun s : ℝ ↦ phaseDerivTheta f ((fun j ↦ (z j : UnitAddCircle)), (s : AngleCircle))) =
        fun s : ℝ ↦ fderiv ℝ (phaseLift f) (z, s) (0, 1) from funext fun s ↦ by
      rw [phaseDerivTheta_apply, addCircleDeriv_coe,
        show (fun r : ℝ ↦ f ((fun j ↦ (z j : UnitAddCircle)), (r : AngleCircle))) =
          phaseLift f ∘ fun r : ℝ ↦ (z, r) from funext fun r ↦ by simp [phaseLift_apply]]
      have hl : HasDerivAt (fun r : ℝ ↦ (z, r)) (0, (1 : ℝ)) s :=
        (hasDerivAt_const s z).prodMk (hasDerivAt_id s)
      exact ((hf2'.differentiable (by norm_num) (z, s)).hasFDerivAt.comp_hasDerivAt s hl).deriv]
    exact ((hf2' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) _).fderiv_right le_rfl).comp
      (contDiff_const.prodMk contDiff_id) |>.clm_apply contDiff_const
  have hθ_c : Continuous fun θ : AngleCircle ↦ phaseLaplacianTheta f (x, θ) := by
    rw [show (fun θ : AngleCircle ↦ phaseLaplacianTheta f (x, θ)) =
        addCircleDeriv (fun θ ↦ phaseDerivTheta f (x, θ)) from
      funext fun θ ↦ by simp only [phaseLaplacianTheta_apply, phaseDerivTheta_apply]]
    exact continuous_addCircleDeriv hθ_cd
  have hcx : Continuous (fun θ : AngleCircle ↦ (x, θ)) := continuous_const.prodMk continuous_id
  have hi1 : Integrable (fun θ : AngleCircle ↦ -v₀ * phaseDivX (model4AdvFlux φ f) (x, θ))
      volume :=
    ((integrable_of_continuous_angle (hadv_c.comp hcx)).const_mul (-v₀))
  have hi2 : Integrable (fun θ : AngleCircle ↦ DT * phaseDivX (model4DiffFlux φ f) (x, θ))
      volume :=
    ((integrable_of_continuous_angle (hdiff_c.comp hcx)).const_mul DT)
  have hi3 : Integrable (fun θ : AngleCircle ↦ DR * phaseLaplacianTheta f (x, θ)) volume :=
    (integrable_of_continuous_angle hθ_c).const_mul DR
  have hi12 : Integrable (fun θ : AngleCircle ↦
      -v₀ * phaseDivX (model4AdvFlux φ f) (x, θ) +
        DT * phaseDivX (model4DiffFlux φ f) (x, θ)) volume := hi1.add hi2
  have hsplit : (∫ θ : AngleCircle, unrescaledModel4RHS v₀ DT DR φ f (x, θ)) =
      -v₀ * (∫ θ : AngleCircle, phaseDivX (model4AdvFlux φ f) (x, θ)) +
        DT * (∫ θ : AngleCircle, phaseDivX (model4DiffFlux φ f) (x, θ)) +
        DR * (∫ θ : AngleCircle, phaseLaplacianTheta f (x, θ)) := by
    rw [show (fun θ ↦ unrescaledModel4RHS v₀ DT DR φ f (x, θ)) = fun θ ↦
        (-v₀ * phaseDivX (model4AdvFlux φ f) (x, θ) +
          DT * phaseDivX (model4DiffFlux φ f) (x, θ)) + DR * phaseLaplacianTheta f (x, θ) from
      funext fun θ ↦ by simp [unrescaledModel4RHS_apply, model4AdvFlux, model4DiffFlux],
      integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hθ0 : (∫ θ : AngleCircle, phaseLaplacianTheta f (x, θ)) = 0 := by
    rw [show (fun θ : AngleCircle ↦ phaseLaplacianTheta f (x, θ)) =
        addCircleDeriv (fun θ ↦ phaseDerivTheta f (x, θ)) from
      funext fun θ ↦ by simp only [phaseLaplacianTheta_apply, phaseDerivTheta_apply]]
    exact integral_addCircleDeriv_eq_zero hθ_cd
  have hadv_int : (∫ θ : AngleCircle, phaseDivX (model4AdvFlux φ f) (x, θ)) =
      spatialDiv (fun y ↦ (1 - φ * spaceDensity f y) • polarisation f y) x := by
    have hcomm : ∀ i : Fin 2,
        (∫ θ : AngleCircle, torusPartDeriv (fun y ↦ (model4AdvFlux φ f (y, θ)).ofLp i) i x) =
          torusPartDeriv (fun y ↦ (1 - φ * spaceDensity f y) * (polarisation f y).ofLp i) i x :=
      fun i ↦ by
        have hGc : Continuous (Function.uncurry fun y θ ↦ (model4AdvFlux φ f (y, θ)).ofLp i) :=
          (hf1.continuous.mul (continuous_const.sub (continuous_const.mul
            (hρ_c.comp continuous_fst)))).mul
            ((continuous_orientationVec_coord i).comp continuous_snd)
        have hGsm : ∀ θ : AngleCircle,
            ContDiff ℝ 1 (torusLift fun y ↦ (model4AdvFlux φ f (y, θ)).ofLp i) := fun θ ↦ by
          rw [show torusLift (fun y ↦ (model4AdvFlux φ f (y, θ)).ofLp i) = fun z ↦
              torusLift (fun y ↦ f (y, θ)) z * (1 - φ * torusLift (spaceDensity f) z) *
                (orientationVec θ).ofLp i from funext fun _ ↦ by
            simp [model4AdvFlux, torusLift_apply]]
          exact (((isSmoothSpatial_iff 1 _).1 (hf1.spatialSlice θ)).mul
            (contDiff_const.sub (contDiff_const.mul hρ_1))).mul contDiff_const
        rw [← torusPartDeriv_integral_angleCircle i hGc hGsm (hadv_part_c i) x]; congr 1; ext y
        simp only [model4AdvFlux, PiLp.smul_apply, smul_eq_mul, polarisation_apply_coord,
          ← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by ring)
    simp_rw [phaseDivX_apply]
    rw [integral_finsetSum Finset.univ
      (f := fun i θ ↦ torusPartDeriv (fun y ↦ (model4AdvFlux φ f (y, θ)).ofLp i) i x) fun i _ ↦
      integrable_of_continuous_angle ((hadv_part_c i).comp hcx)]
    simp_rw [hcomm, spatialDiv_apply]; rfl
  have hdiff_int : (∫ θ : AngleCircle, phaseDivX (model4DiffFlux φ f) (x, θ)) =
      spatialLaplacian (spaceDensity f) x := by
    have hpt : (fun θ ↦ phaseDivX (model4DiffFlux φ f) (x, θ)) = fun θ ↦
        (1 - φ * spaceDensity f x) * spatialLaplacian (fun y ↦ f (y, θ)) x +
          φ * f (x, θ) * spatialLaplacian (spaceDensity f) x := funext fun θ ↦ by
      simpa [unrescaledModel4RHS_apply, model4DiffFlux] using
        unrescaledModel4RHS_expanded 0 1 0 φ hf x θ
    have hlap_f_c : Continuous fun θ : AngleCircle ↦ spatialLaplacian (fun y ↦ f (y, θ)) x := by
      simp_rw [spatialLaplacian_apply]; exact continuous_finsetSum _ fun i _ ↦
        (hgf_diag_c i).comp hcx |>.congr fun θ ↦ by simp [phaseGradX_apply_coord]
    have hcomm_lap : (∫ θ : AngleCircle, spatialLaplacian (fun y ↦ f (y, θ)) x) =
        spatialLaplacian (spaceDensity f) x := by
      simp_rw [spatialLaplacian_apply]
      rw [integral_finsetSum Finset.univ
        (f := fun i θ ↦ torusPartDeriv (torusPartDeriv (fun y ↦ f (y, θ)) i) i x) fun i _ ↦
        integrable_of_continuous_angle
          ((hgf_diag_c i).comp hcx |>.congr fun θ ↦ by simp [phaseGradX_apply_coord])]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hGc : Continuous (Function.uncurry fun y θ ↦ torusPartDeriv (fun z ↦ f (z, θ)) i y) :=
        (continuous_phaseGradX_coord hf1 i).congr fun p ↦ by rw [phaseGradX_apply_coord]; rfl
      have hGsm : ∀ θ : AngleCircle,
          ContDiff ℝ 1 (torusLift fun y ↦ torusPartDeriv (fun z ↦ f (z, θ)) i y) := fun θ ↦ by
        rw [show torusLift (fun y ↦ torusPartDeriv (fun z ↦ f (z, θ)) i y) =
            torusLift (fun y ↦ (phaseGradX f (y, θ)).ofLp i) from funext fun _ ↦ by
          simp [torusLift_apply, phaseGradX_apply_coord]]
        exact (isSmoothSpatial_iff 1 _).1 ((isSmoothPhase_phaseGradX_coord_one hf i).spatialSlice θ)
      have hG'c : Continuous fun p : PhaseTorus ↦
          torusPartDeriv (fun y ↦ torusPartDeriv (fun z ↦ f (z, p.2)) i y) i p.1 :=
        (hgf_diag_c i).congr fun p ↦ by simp [phaseGradX_apply_coord]
      rw [← torusPartDeriv_integral_angleCircle i hGc hGsm hG'c x]
      exact congrArg (fun g ↦ torusPartDeriv g i x) (funext fun y ↦ by
        rw [← spatialGrad_apply_coord (spaceDensity f) y i, spatialGrad_spaceDensity_coord hf1 y i]
        simp [phaseGradX_apply_coord])
    have hiA : Integrable (fun θ : AngleCircle ↦
        (1 - φ * spaceDensity f x) * spatialLaplacian (fun y ↦ f (y, θ)) x) volume :=
      (integrable_of_continuous_angle hlap_f_c).const_mul (1 - φ * spaceDensity f x)
    have hiB : Integrable (fun θ : AngleCircle ↦
        φ * f (x, θ) * spatialLaplacian (spaceDensity f) x) volume :=
      ((integrable_of_continuous_angle (hf1.continuous.comp hcx)).const_mul φ).mul_const
        (spatialLaplacian (spaceDensity f) x)
    rw [hpt, integral_add hiA hiB, integral_const_mul, integral_mul_const, integral_const_mul,
      hcomm_lap, ← spaceDensity_apply f x]; ring
  rw [hsplit, hadv_int, hdiff_int, hθ0]; ring


end Papers.arxiv_2110_07054
end
