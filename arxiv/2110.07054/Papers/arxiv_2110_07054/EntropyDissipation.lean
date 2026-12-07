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

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Relative-Entropy Dissipation and Mass Conservation for Model 1

This module formalizes the relative-entropy functional, phase-space Fisher information, repulsive
mean-field potential condition, periodic advection vanishing, mass conservation, and exact
relative-entropy dissipation identity along classical solutions of the nonlocal mean-field active
Brownian PDE (Model 1) around `f_*(x, θ) = φ / (2π)` on `PhaseTorus` for *Phase Separation in
Systems of Interacting Active Brownian Particles* (`arXiv:2110.07054v4`), verified under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2110_07054.relativeEntropy`,
  `Papers.arxiv_2110_07054.phaseFisherInfo`,
  `Papers.arxiv_2110_07054.IsRepulsivePotential`,
  `Papers.arxiv_2110_07054.model1LSIConst`: phase-space relative entropy, Fisher information,
  repulsive mean-field interaction condition, and logarithmic Sobolev rate `1 / (10 π²)`.
* `Papers.arxiv_2110_07054.continuous_phaseGradX`,
  `Papers.arxiv_2110_07054.continuous_spaceDensity`: phase-space gradient and spatial-density
  continuity lemmas.
* `Papers.arxiv_2110_07054.phaseDivX_smul_orientationVec`,
  `Papers.arxiv_2110_07054.integral_inner_phaseGradX_orientationVec_eq_zero`: periodic
  self-propulsion advection vanishing identities on `PhaseTorus`.
* `Papers.arxiv_2110_07054.spatialGrad_spaceDensity_coord`,
  `Papers.arxiv_2110_07054.integral_inner_phaseGradX_spatialGrad`,
  `Papers.arxiv_2110_07054.local_limit_repulsive_integral`,
  `Papers.arxiv_2110_07054.exists_local_limit_repulsive_integral_pos`: commutation of spatial
  gradient with angular integration, reduction of the phase-space interaction integral to
  `SpatialTorus`, and nonnegativity and non-vacuity in the local mean-field asymptotic limit.
* `Papers.arxiv_2110_07054.IsPeriodicConcave`,
  `Papers.arxiv_2110_07054.eq_const_of_isPeriodicConcave`,
  `Papers.arxiv_2110_07054.spatialGrad_meanFieldPotential_eq_zero_of_isPeriodicConcave`,
  `Papers.arxiv_2110_07054.phaseInteractionIntegral_eq_zero_of_isPeriodicConcave`,
  `Papers.arxiv_2110_07054.interactionIntegral_eq_zero_of_isPeriodicConcave`: periodic concavity
  obstruction on `SpatialTorus` and vanishing of the mean-field interaction functional.
* `Papers.arxiv_2110_07054.not_localLimit_of_nonconst`,
  `Papers.arxiv_2110_07054.not_meanFieldPotential_localLimit_of_nonconst`,
  `Papers.arxiv_2110_07054.exists_nonconst_potential_not_localLimit`: refutation of the global
  local-limit identity `u ∗ ρ = c ρ` for continuous non-constant periodic potentials.
* `Papers.arxiv_2110_07054.integral_model1RHS_eq_zero`,
  `Papers.arxiv_2110_07054.integral_model1_solution_eq_initial`: total phase-space mass
  conservation along smooth classical solutions of Model 1.
* `Papers.arxiv_2110_07054.integral_log_div_add_one_mul_model1RHS`,
  `Papers.arxiv_2110_07054.hasDerivAt_relativeEntropy_model1`,
  `Papers.arxiv_2110_07054.deriv_relativeEntropy_le_neg_phaseFisherInfo`: exact relative-entropy
  dissipation identity and Fisher-information dissipation bound along classical solutions.

## Source correspondence

* `p1_arxivF.tex` (`arXiv:2110.07054v4`):
  `\label{condition_u_1}` (lines 250–254), `\label{nonlinear-term_mfa}` (lines 255–257),
  `\label{sec:stabmodel1}` (lines 552–562).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_07054

open AddCircle Filter MeasureTheory Real Set Topology TauCeti.UnitAddTorus
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### Relative entropy, phase-space Fisher information, and repulsive potentials -/

/-- Relative entropy functional `∫_Υ f(ξ) log(f(ξ) / f_*(ξ)) dξ` on `PhaseTorus`. -/
def relativeEntropy (f fStar : PhaseTorus → ℝ) : ℝ :=
  ∫ ξ : PhaseTorus, f ξ * Real.log (f ξ / fStar ξ)

theorem relativeEntropy_def :
    relativeEntropy = fun f fStar ↦ ∫ ξ : PhaseTorus, f ξ * Real.log (f ξ / fStar ξ) := by
  rfl

@[simp, grind =]
theorem relativeEntropy_apply (f fStar : PhaseTorus → ℝ) :
    relativeEntropy f fStar = ∫ ξ : PhaseTorus, f ξ * Real.log (f ξ / fStar ξ) := by
  rfl

/-- Phase-space Fisher information `∫_Υ (‖∇_x f(ξ)‖² + |∂_θ f(ξ)|²) / f(ξ) dξ` on `PhaseTorus`. -/
def phaseFisherInfo (f : PhaseTorus → ℝ) : ℝ :=
  ∫ ξ : PhaseTorus, (‖phaseGradX f ξ‖ ^ 2 + phaseDerivTheta f ξ ^ 2) / f ξ

theorem phaseFisherInfo_def :
    phaseFisherInfo =
      fun f ↦ ∫ ξ : PhaseTorus, (‖phaseGradX f ξ‖ ^ 2 + phaseDerivTheta f ξ ^ 2) / f ξ := by
  rfl

@[simp, grind =]
theorem phaseFisherInfo_apply (f : PhaseTorus → ℝ) :
    phaseFisherInfo f =
      ∫ ξ : PhaseTorus, (‖phaseGradX f ξ‖ ^ 2 + phaseDerivTheta f ξ ^ 2) / f ξ := by
  rfl

/-- Repulsive mean-field potential condition requiring `∫_Υ ⟨∇_x g, ∇_x (u ∗ ρ_g)⟩ dξ ≥ 0`
for every `C¹` nonnegative phase-space density `g`. -/
def IsRepulsivePotential (u : SpatialTorus → ℝ) : Prop :=
  ∀ g : PhaseTorus → ℝ, IsSmoothPhase 1 g → (∀ ξ, 0 ≤ g ξ) →
    0 ≤ ∫ ξ : PhaseTorus, ⟪phaseGradX g ξ, spatialGrad (meanFieldPotential u g) ξ.1⟫

theorem isRepulsivePotential_def :
    IsRepulsivePotential = fun u ↦
      ∀ g : PhaseTorus → ℝ, IsSmoothPhase 1 g → (∀ ξ, 0 ≤ g ξ) →
        0 ≤ ∫ ξ : PhaseTorus, ⟪phaseGradX g ξ, spatialGrad (meanFieldPotential u g) ξ.1⟫ := by
  rfl

@[simp, grind =]
theorem isRepulsivePotential_iff (u : SpatialTorus → ℝ) :
    IsRepulsivePotential u ↔
      ∀ g : PhaseTorus → ℝ, IsSmoothPhase 1 g → (∀ ξ, 0 ≤ g ξ) →
        0 ≤ ∫ ξ : PhaseTorus, ⟪phaseGradX g ξ, spatialGrad (meanFieldPotential u g) ξ.1⟫ := by
  rfl

/-- Explicit logarithmic Sobolev constant `c = 1 / (10 π²)` on `PhaseTorus`. -/
def model1LSIConst : ℝ :=
  1 / (10 * Real.pi ^ 2)

theorem model1LSIConst_def : model1LSIConst = 1 / (10 * Real.pi ^ 2) := by rfl

/-- Strict positivity of `model1LSIConst`. -/
theorem model1LSIConst_pos : 0 < model1LSIConst := by
  rw [model1LSIConst_def]
  positivity

/-! ### Phase-space continuity and convolution regularity helpers -/

private lemma integrable_of_continuous_phase {g : PhaseTorus → ℝ} (hg : Continuous g) :
    Integrable g volume :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma integrable_of_continuous_spatial {g : SpatialTorus → ℝ} (hg : Continuous g) :
    Integrable g volume :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma integral_add₄ {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    (∫ x, (f₁ x + f₂ x + f₃ x + f₄ x) ∂μ) =
      (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + (∫ x, f₃ x ∂μ) + (∫ x, f₄ x ∂μ) := by
  have h₁₂ : Integrable (fun x ↦ f₁ x + f₂ x) μ := h₁.add h₂
  have h₁₂₃ : Integrable (fun x ↦ f₁ x + f₂ x + f₃ x) μ := h₁₂.add h₃
  rw [integral_add h₁₂₃ h₄, integral_add h₁₂ h₃, integral_add h₁ h₂]

/-- Continuity of the spatial gradient `phaseGradX f` for `C¹` phase-space densities. -/
theorem continuous_phaseGradX {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 1 f) :
    Continuous (phaseGradX f) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ continuous_phaseGradX_coord hf i)

private lemma isSmoothPhase_one_phaseGradX_coord {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f)
    (i : Fin 2) : IsSmoothPhase 1 (fun ξ : PhaseTorus ↦ (phaseGradX f ξ).ofLp i) := by
  rw [isSmoothPhase_iff] at hf ⊢
  have heq : phaseLift (fun ξ : PhaseTorus ↦ (phaseGradX f ξ).ofLp i) =
      fun q : (Fin 2 → ℝ) × ℝ ↦ fderiv ℝ (phaseLift f) q (Pi.single i 1, 0) := funext fun q ↦ by
    rw [phaseLift_apply, phaseGradX_apply_coord, torusPartDeriv_coe]
    have hdiff : DifferentiableAt ℝ (phaseLift f) q :=
      (hf.of_le one_le_two).differentiable one_ne_zero q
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
  have hf' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (phaseLift f) := hf
  exact (hf'.fderiv_right le_rfl).clm_apply contDiff_const

private lemma isSmoothPhase_one_phaseDerivTheta {f : PhaseTorus → ℝ} (hf : IsSmoothPhase 2 f) :
    IsSmoothPhase 1 (phaseDerivTheta f) := by
  rw [isSmoothPhase_iff] at hf ⊢
  have heq : phaseLift (phaseDerivTheta f) =
      fun q : (Fin 2 → ℝ) × ℝ ↦ fderiv ℝ (phaseLift f) q (0, 1) := funext fun q ↦ by
    rw [phaseLift_apply, phaseDerivTheta_apply, addCircleDeriv_coe]
    have hdiff : DifferentiableAt ℝ (phaseLift f) q :=
      (hf.of_le one_le_two).differentiable one_ne_zero q
    have h1 : HasDerivAt (fun s : ℝ ↦ (q.1, s)) (0, (1 : ℝ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    have hfun : (fun s : ℝ ↦ f (fun i ↦ (q.1 i : UnitAddCircle), (s : AngleCircle))) =
        phaseLift f ∘ fun s : ℝ ↦ (q.1, s) :=
      funext fun s ↦ by simp only [Function.comp_apply, phaseLift_apply]
    rw [hfun]
    exact (hdiff.hasFDerivAt.comp_hasDerivAt q.2 h1).deriv
  rw [heq]
  have hf' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (phaseLift f) := hf
  exact (hf'.fderiv_right le_rfl).clm_apply contDiff_const

private lemma isSmoothSpatial_one_torusPartDeriv {u : SpatialTorus → ℝ}
    (hu : IsSmoothSpatial 2 u) (i : Fin 2) :
    IsSmoothSpatial 1 (torusPartDeriv u i) := by
  rw [isSmoothSpatial_iff] at hu ⊢
  have heq : torusLift (torusPartDeriv u i) =
      fun z : Fin 2 → ℝ ↦ fderiv ℝ (torusLift u) z (Pi.single i 1) := funext fun z ↦ by
    rw [torusLift_apply,
      torusPartDeriv_coe_eq_fderiv ((hu.of_le one_le_two).differentiable one_ne_zero z)]
  rw [heq]
  have hu' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (torusLift u) := hu
  exact (hu'.fderiv_right le_rfl).clm_apply contDiff_const

/-- Continuity of the spatial density `spaceDensity f` for any continuous `f : PhaseTorus → ℝ`. -/
theorem continuous_spaceDensity {f : PhaseTorus → ℝ} (hf : Continuous f) :
    Continuous (spaceDensity f) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  rw [spaceDensity_def]
  exact continuous_of_dominated
    (fun x ↦ (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun x ↦ Filter.Eventually.of_forall fun θ ↦ hM (x, θ) (mem_univ _))
    (integrable_const M)
    (Filter.Eventually.of_forall fun θ ↦ hf.comp (continuous_id.prodMk continuous_const))

private lemma continuous_torusConv {g a : SpatialTorus → ℝ} (hg : Continuous g)
    (ha : Integrable a volume) : Continuous (torusConv g a) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hsh : ∀ x : SpatialTorus, Continuous fun y : SpatialTorus ↦ x - y :=
    fun _ ↦ continuous_const.sub continuous_id
  have hshR : ∀ y : SpatialTorus, Continuous fun x : SpatialTorus ↦ x - y :=
    fun _ ↦ continuous_id.sub continuous_const
  rw [show torusConv g a = fun x ↦ ∫ y : SpatialTorus, g (x - y) * a y from
    funext (torusConv_apply g a)]
  refine continuous_of_dominated
    (fun x ↦ ((hg.comp (hsh x)).aestronglyMeasurable).mul ha.aestronglyMeasurable)
    (fun x ↦ Filter.Eventually.of_forall fun y ↦ ?_)
    (ha.norm.const_mul M)
    (Filter.Eventually.of_forall fun y ↦ (hg.comp (hshR y)).mul continuous_const)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM (x - y) (mem_univ _)) (norm_nonneg _)

private lemma hasFDerivAt_torusLift_shift {v : SpatialTorus → ℝ} (hv : IsSmoothSpatial 1 v)
    (y : SpatialTorus) (z : Fin 2 → ℝ) :
    HasFDerivAt (fun q : Fin 2 → ℝ ↦ v ((fun j ↦ (q j : UnitAddCircle)) - y))
      (∑ i : Fin 2,
        torusPartDeriv v i ((fun j ↦ (z j : UnitAddCircle)) - y) •
          (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ)) z := by
  rw [isSmoothSpatial_iff] at hv
  obtain ⟨w, rfl⟩ := surjective_coe y
  have hfun : (fun q : Fin 2 → ℝ ↦
      v ((fun j ↦ (q j : UnitAddCircle)) - fun j ↦ (w j : UnitAddCircle))) =
      fun q : Fin 2 → ℝ ↦ torusLift v (q - w) := funext fun q ↦ by
    rw [torusLift_apply]
    congr 1
  rw [hfun]
  have hd : HasFDerivAt (fun q : Fin 2 → ℝ ↦ torusLift v (q - w))
      (fderiv ℝ (torusLift v) (z - w)) z :=
    ((hv.differentiable one_ne_zero (z - w)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const w)).congr_fderiv (ContinuousLinearMap.comp_id _)
  refine hd.congr_fderiv ?_
  ext h
  have hdecomp : h = ∑ i : Fin 2, h i • Pi.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpt := torusPartDeriv_coe_eq_fderiv (hv.differentiable one_ne_zero (z - w)) (i := i)
  have hsub : (fun j ↦ ((z - w) j : UnitAddCircle)) =
      (fun j ↦ (z j : UnitAddCircle)) - fun j ↦ (w j : UnitAddCircle) := by
    ext j; rfl
  rw [hsub] at hpt
  rw [← hpt, mul_comm]

private lemma hasFDerivAt_torusLift_torusConv {v a : SpatialTorus → ℝ}
    (hv : IsSmoothSpatial 1 v) (ha : Integrable a volume) (z : Fin 2 → ℝ) :
    HasFDerivAt (torusLift (torusConv v a))
      (∑ i : Fin 2,
        torusConv (torusPartDeriv v i) a (fun j ↦ (z j : UnitAddCircle)) •
          (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ)) z := by
  have hv1 : ContDiff ℝ 1 (torusLift v) := (isSmoothSpatial_iff 1 v).1 hv
  obtain ⟨L, hL⟩ : ∃ L : SpatialTorus → (Fin 2 → ℝ) →L[ℝ] ℝ,
      L = fun x ↦ ∑ i : Fin 2,
        torusPartDeriv v i x • (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ) := ⟨_, rfl⟩
  obtain ⟨πx, hπx⟩ : ∃ πx : (Fin 2 → ℝ) → SpatialTorus,
      πx = fun q j ↦ (q j : UnitAddCircle) := ⟨_, rfl⟩
  have hL_cont : Continuous L := by
    rw [hL]
    exact continuous_finsetSum _ fun i _ ↦ (continuous_torusPartDeriv hv1 i).smul continuous_const
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hL_cont.continuousOn
  have hv_cont : Continuous v := continuous_of_contDiff_torusLift hv1
  have hsh : ∀ q : Fin 2 → ℝ, Continuous fun y : SpatialTorus ↦ πx q - y :=
    fun _ ↦ continuous_const.sub continuous_id
  have hF_int : ∀ q : Fin 2 → ℝ,
      Integrable (fun y : SpatialTorus ↦ v (πx q - y) * a y) volume := fun q ↦ by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hv_cont.continuousOn
    exact ha.bdd_mul (hv_cont.comp (hsh q)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ hC _ (mem_univ _))
  have hF'_cont : ∀ q : Fin 2 → ℝ, Continuous fun y : SpatialTorus ↦ L (πx q - y) :=
    fun q ↦ hL_cont.comp (hsh q)
  have hF'_int : Integrable (fun y : SpatialTorus ↦ a y • L (πx z - y)) volume :=
    ha.smul_bdd M (hF'_cont z).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ hM _ (mem_univ _))
  have hdom : HasFDerivAt
      (fun q : Fin 2 → ℝ ↦ ∫ y : SpatialTorus, v (πx q - y) * a y)
      (∫ y : SpatialTorus, a y • L (πx z - y)) z := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (𝕜 := ℝ) (E := ℝ) (H := Fin 2 → ℝ) (α := SpatialTorus) (μ := volume)
      (F := fun q y ↦ v (πx q - y) * a y)
      (F' := fun q y ↦ a y • L (πx q - y))
      (x₀ := z) (bound := fun y ↦ ‖a y‖ * M) (s := univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun q ↦ (hF_int q).aestronglyMeasurable)
      (hF_int z) hF'_int.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y q _ ↦ ?_)
      (ha.norm.mul_const M)
      (Filter.Eventually.of_forall fun y q _ ↦ ?_)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hM _ (mem_univ _)) (norm_nonneg _)
    · have hd : HasFDerivAt (fun r : Fin 2 → ℝ ↦ v (πx r - y) * a y) (a y • L (πx q - y)) q := by
        rw [hπx, hL]
        exact ((hasFDerivAt_torusLift_shift hv y q).mul_const (a y)).congr_fderiv
          (by ext h; simp [mul_comm])
      exact hd
  have heq : torusLift (torusConv v a) =
      fun q : Fin 2 → ℝ ↦ ∫ y : SpatialTorus, v (πx q - y) * a y :=
    funext fun q ↦ by rw [torusLift_apply, torusConv_apply, hπx]
  rw [heq]
  refine hdom.congr_fderiv ?_
  ext h
  have eval_int :
      (∫ y : SpatialTorus, a y • L (πx z - y)) h =
        ∫ y : SpatialTorus, (a y • L (πx z - y)) h :=
    ((ContinuousLinearMap.apply ℝ ℝ h).integral_comp_comm hF'_int).symm
  rw [eval_int]
  have hpt : (fun y : SpatialTorus ↦ (a y • L (πx z - y)) h) =
      fun y : SpatialTorus ↦
        ∑ i : Fin 2, (torusPartDeriv v i (πx z - y) * a y) * h i := funext fun y ↦ by
    rw [hL]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hpt]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [integral_finsetSum Finset.univ fun i _ ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_mul_const, torusConv_apply, hπx]
  · obtain ⟨Ci, hCi⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_torusPartDeriv hv1 i).continuousOn
    exact (ha.bdd_mul ((continuous_torusPartDeriv hv1 i).comp (hsh z)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ hCi _ (mem_univ _))).mul_const (h i)

private lemma torusPartDeriv_torusConv {v a : SpatialTorus → ℝ}
    (hv : IsSmoothSpatial 1 v) (ha : Integrable a volume) (i : Fin 2) (x : SpatialTorus) :
    torusPartDeriv (torusConv v a) i x = torusConv (torusPartDeriv v i) a x := by
  obtain ⟨z, rfl⟩ := surjective_coe x
  have hd := hasFDerivAt_torusLift_torusConv hv ha z
  rw [torusPartDeriv_coe_eq_fderiv hd.differentiableAt, hd.fderiv]
  fin_cases i <;> simp

private lemma isSmoothSpatial_one_torusConv {v a : SpatialTorus → ℝ}
    (hv : IsSmoothSpatial 1 v) (ha : Integrable a volume) :
    IsSmoothSpatial 1 (torusConv v a) := by
  rw [isSmoothSpatial_iff, contDiff_one_iff_fderiv]
  refine ⟨fun z ↦ (hasFDerivAt_torusLift_torusConv hv ha z).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ (torusLift (torusConv v a)) = fun z : Fin 2 → ℝ ↦
      ∑ i : Fin 2,
        torusConv (torusPartDeriv v i) a (fun j ↦ (z j : UnitAddCircle)) •
          (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ) :=
    funext fun z ↦ (hasFDerivAt_torusLift_torusConv hv ha z).fderiv
  rw [hfderiv]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have hproj : Continuous fun z : Fin 2 → ℝ ↦ (fun j ↦ (z j : UnitAddCircle) : SpatialTorus) :=
    continuous_pi fun j ↦ (AddCircle.continuous_mk' 1).comp (continuous_apply j)
  have hcd_v : ContDiff ℝ 1 (torusLift v) := (isSmoothSpatial_iff 1 v).1 hv
  exact ((continuous_torusConv (continuous_torusPartDeriv hcd_v i) ha).comp hproj).smul
    continuous_const

private lemma isSmoothSpatial_one_spatialGrad_meanFieldPotential {u : SpatialTorus → ℝ}
    {f : PhaseTorus → ℝ} (hu : IsSmoothSpatial 2 u) (hf : Continuous f) (i : Fin 2) :
    IsSmoothSpatial 1 (fun x ↦ (spatialGrad (meanFieldPotential u f) x).ofLp i) := by
  have ha : Integrable (spaceDensity f) volume :=
    integrable_of_continuous_spatial (continuous_spaceDensity hf)
  have heq : (fun x ↦ (spatialGrad (meanFieldPotential u f) x).ofLp i) =
      torusConv (torusPartDeriv u i) (spaceDensity f) := funext fun x ↦ by
    rw [spatialGrad_apply_coord,
      show meanFieldPotential u f = torusConv u (spaceDensity f) from
        funext (meanFieldPotential_apply u f),
      torusPartDeriv_torusConv (hu.of_le one_le_two) ha i x]
  rw [heq]
  exact isSmoothSpatial_one_torusConv (isSmoothSpatial_one_torusPartDeriv hu i) ha

private lemma phaseDivX_slice (F : PhaseTorus → Vec2) (x : SpatialTorus) (θ : AngleCircle) :
    phaseDivX F (x, θ) = spatialDiv (fun y ↦ F (y, θ)) x := by
  simp only [phaseDivX_apply, spatialDiv_apply]

private lemma phaseLaplacianX_slice (f : PhaseTorus → ℝ) (x : SpatialTorus) (θ : AngleCircle) :
    phaseLaplacianX f (x, θ) = spatialDiv (spatialGrad (fun y ↦ f (y, θ))) x := by
  simp only [phaseLaplacianX_apply, spatialDiv_apply, spatialGrad_apply_coord]

private lemma spatialGrad_slice (f : PhaseTorus → ℝ) (x : SpatialTorus) (θ : AngleCircle) :
    spatialGrad (fun y ↦ f (y, θ)) x = phaseGradX f (x, θ) := by
  ext i; simp only [spatialGrad_apply_coord, phaseGradX_apply_coord]

/-! ### Periodic advection vanishing on `PhaseTorus` -/

/-- Pointwise divergence identity `∇_x · (f(ξ) e(θ)) = ⟨∇_x f(ξ), e(θ)⟩` on `PhaseTorus`. -/
theorem phaseDivX_smul_orientationVec (f : PhaseTorus → ℝ) (ξ : PhaseTorus) :
    phaseDivX (fun η ↦ f η • orientationVec η.2) ξ = ⟪phaseGradX f ξ, orientationVec ξ.2⟫ := by
  rw [phaseDivX_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [phaseGradX_apply_coord, torusPartDeriv_apply, torusPartDeriv_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, RCLike.conj_to_real]
  rw [deriv_mul_const_field, mul_comm]

/-- Periodic self-propulsion advection vanishing: for every `C¹` density `f` on `PhaseTorus`,
`∫_Υ ⟨∇_x f(ξ), e(θ)⟩ dξ = ∫_Υ ∇_x · (f(ξ) e(θ)) dξ = 0`. -/
theorem integral_inner_phaseGradX_orientationVec_eq_zero {f : PhaseTorus → ℝ}
    (hf : IsSmoothPhase 1 f) :
    (∫ ξ : PhaseTorus, ⟪phaseGradX f ξ, orientationVec ξ.2⟫) =
        (∫ ξ : PhaseTorus, phaseDivX (fun η ↦ f η • orientationVec η.2) ξ) ∧
      (∫ ξ : PhaseTorus, phaseDivX (fun η ↦ f η • orientationVec η.2) ξ) = 0 := by
  have hpt : (fun ξ : PhaseTorus ↦ ⟪phaseGradX f ξ, orientationVec ξ.2⟫) =
      fun ξ ↦ phaseDivX (fun η ↦ f η • orientationVec η.2) ξ :=
    funext (fun ξ ↦ (phaseDivX_smul_orientationVec f ξ).symm)
  refine ⟨by rw [hpt], ?_⟩
  have hcont : Continuous fun ξ : PhaseTorus ↦ phaseDivX (fun η ↦ f η • orientationVec η.2) ξ := by
    rw [← hpt]
    exact Continuous.inner (continuous_phaseGradX hf)
      (continuous_orientationVec.comp continuous_snd)
  rw [integral_phaseTorus_eq_symm hcont]
  have hslice : ∀ θ : AngleCircle,
      (∫ x : SpatialTorus, phaseDivX (fun η ↦ f η • orientationVec η.2) (x, θ)) = 0 := fun θ ↦ by
    simp_rw [phaseDivX_slice]
    refine integral_spatialDiv_eq_zero fun i ↦ ?_
    have hfl : ContDiff ℝ 1 (torusLift fun x ↦ f (x, θ)) :=
      (isSmoothSpatial_iff 1 _).1 (hf.spatialSlice θ)
    have hmul : (torusLift fun x : SpatialTorus ↦ (f (x, θ) • orientationVec θ).ofLp i) =
        fun y : Fin 2 → ℝ ↦ torusLift (fun x ↦ f (x, θ)) y * (orientationVec θ).ofLp i :=
      funext fun y ↦ by simp only [torusLift_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hmul]
    exact hfl.mul contDiff_const
  simp_rw [hslice, integral_zero]

/-! ### Exact relative-entropy dissipation identity and mass conservation -/

/-- Total mass integration identity `∫_Υ model1RHS Pe u f(ξ) dξ = 0` for `C²` profiles `f` and
`C²` potentials `u`. -/
theorem integral_model1RHS_eq_zero (Pe : ℝ) {u : SpatialTorus → ℝ} {f : PhaseTorus → ℝ}
    (hu : IsSmoothSpatial 2 u) (hf : IsSmoothPhase 2 f) :
    (∫ ξ : PhaseTorus, model1RHS Pe u f ξ) = 0 := by
  have hf1 : IsSmoothPhase 1 f := hf.of_le one_le_two
  have hf_cont : Continuous f := hf1.continuous
  have hA_cont : Continuous fun ξ : PhaseTorus ↦
      -Pe * phaseDivX (fun η ↦ f η • orientationVec η.2) ξ := by
    simp_rw [phaseDivX_smul_orientationVec]
    exact continuous_const.mul (Continuous.inner (continuous_phaseGradX hf1)
      (continuous_orientationVec.comp continuous_snd))
  have hB_cont : Continuous (phaseLaplacianX f) := by
    rw [show phaseLaplacianX f = fun ξ : PhaseTorus ↦
        ∑ i : Fin 2, (phaseGradX (fun η ↦ (phaseGradX f η).ofLp i) ξ).ofLp i from
      funext fun ξ ↦ by simp only [phaseLaplacianX_apply, phaseGradX_apply_coord]]
    exact continuous_finsetSum _ fun i _ ↦
      continuous_phaseGradX_coord (isSmoothPhase_one_phaseGradX_coord hf i) i
  have hC_cont : Continuous (phaseLaplacianTheta f) := by
    rw [show phaseLaplacianTheta f = phaseDerivTheta (phaseDerivTheta f) from
      funext fun ξ ↦ by simp only [phaseLaplacianTheta_apply, phaseDerivTheta_apply]]
    exact continuous_phaseDerivTheta (isSmoothPhase_one_phaseDerivTheta hf)
  have hU_grad : ∀ i : Fin 2,
      ContDiff ℝ 1 (torusLift fun x ↦ (spatialGrad (meanFieldPotential u f) x).ofLp i) :=
    fun i ↦ (isSmoothSpatial_iff 1 _).1 (isSmoothSpatial_one_spatialGrad_meanFieldPotential hu
      hf_cont i)
  have hD_cont : Continuous fun ξ : PhaseTorus ↦
      phaseDivX (fun η ↦ f η • spatialGrad (meanFieldPotential u f) η.1) ξ := by
    have hpt : ∀ ξ : PhaseTorus,
        phaseDivX (fun η ↦ f η • spatialGrad (meanFieldPotential u f) η.1) ξ =
          ∑ i : Fin 2, ((phaseGradX f ξ).ofLp i * (spatialGrad (meanFieldPotential u f) ξ.1).ofLp i
            + f ξ * torusPartDeriv (fun x ↦ (spatialGrad (meanFieldPotential u f) x).ofLp i) i ξ.1)
        := fun ξ ↦ by
      rw [phaseDivX_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.smul_apply, smul_eq_mul, phaseGradX_apply_coord]
      exact torusPartDeriv_mul ((isSmoothSpatial_iff 1 _).1 (hf1.spatialSlice ξ.2))
        (hU_grad i) i ξ.1
    rw [funext hpt]
    exact continuous_finsetSum _ fun i _ ↦ ((continuous_phaseGradX_coord hf1 i).mul
      ((continuous_of_contDiff_torusLift (hU_grad i)).comp continuous_fst)).add
      (hf_cont.mul ((continuous_torusPartDeriv (hU_grad i) i).comp continuous_fst))
  have hA0 : (∫ ξ : PhaseTorus, -Pe * phaseDivX (fun η ↦ f η • orientationVec η.2) ξ) = 0 := by
    rw [integral_const_mul, (integral_inner_phaseGradX_orientationVec_eq_zero hf1).2, mul_zero]
  have hB0 : (∫ ξ : PhaseTorus, phaseLaplacianX f ξ) = 0 := by
    rw [integral_phaseTorus_eq_symm hB_cont]
    have hsl : ∀ θ : AngleCircle, (∫ x : SpatialTorus, phaseLaplacianX f (x, θ)) = 0 := fun θ ↦ by
      simp_rw [phaseLaplacianX_slice]; refine integral_spatialDiv_eq_zero fun i ↦ ?_
      rw [show (torusLift fun x ↦ (spatialGrad (fun y ↦ f (y, θ)) x).ofLp i) =
          torusLift (torusPartDeriv (fun y ↦ f (y, θ)) i) from
        funext fun z ↦ by simp only [torusLift_apply, spatialGrad_apply_coord]]
      exact (isSmoothSpatial_iff 1 _).1 (isSmoothSpatial_one_torusPartDeriv (hf.spatialSlice θ) i)
    simp_rw [hsl, integral_zero]
  have hC0 : (∫ ξ : PhaseTorus, phaseLaplacianTheta f ξ) = 0 := by
    rw [integral_phaseTorus_eq hC_cont]
    have hsl : ∀ x : SpatialTorus, (∫ θ : AngleCircle, phaseLaplacianTheta f (x, θ)) = 0 :=
      fun x ↦ by
        rw [show (fun θ ↦ phaseLaplacianTheta f (x, θ)) =
            addCircleDeriv (fun θ ↦ phaseDerivTheta f (x, θ)) from
          funext fun θ ↦ by simp only [phaseLaplacianTheta_apply, phaseDerivTheta_apply]]
        exact integral_addCircleDeriv_eq_zero ((isSmoothPhase_one_phaseDerivTheta hf).angleSlice x)
    simp_rw [hsl, integral_zero]
  have hD0 : (∫ ξ : PhaseTorus,
      phaseDivX (fun η ↦ f η • spatialGrad (meanFieldPotential u f) η.1) ξ) = 0 := by
    rw [integral_phaseTorus_eq_symm hD_cont]
    have hsl : ∀ θ : AngleCircle, (∫ x : SpatialTorus,
          phaseDivX (fun η ↦ f η • spatialGrad (meanFieldPotential u f) η.1) (x, θ)) = 0 :=
      fun θ ↦ by
        simp_rw [phaseDivX_slice]; refine integral_spatialDiv_eq_zero fun i ↦ ?_
        rw [show (torusLift fun x : SpatialTorus ↦
            (f (x, θ) • spatialGrad (meanFieldPotential u f) x).ofLp i) = fun y ↦
            torusLift (fun x ↦ f (x, θ)) y *
              torusLift (fun x ↦ (spatialGrad (meanFieldPotential u f) x).ofLp i) y from
          funext fun y ↦ by simp only [torusLift_apply, PiLp.smul_apply, smul_eq_mul]]
        exact ((isSmoothSpatial_iff 1 _).1 (hf1.spatialSlice θ)).mul (hU_grad i)
    simp_rw [hsl, integral_zero]
  simp_rw [model1RHS_apply]
  rw [integral_add₄ (integrable_of_continuous_phase hA_cont)
    (integrable_of_continuous_phase hB_cont)
    (integrable_of_continuous_phase hC_cont) (integrable_of_continuous_phase hD_cont),
    hA0, hB0, hC0, hD0]; ring

/-- Stationary-profile relative-entropy integration-by-parts identity for Model 1:
for every `φ > 0`, `C²` potential `u`, and strictly positive `C²` density `f` on `PhaseTorus`,
`∫_Υ (log(f / f_*) + 1) model1RHS Pe u f dξ` equals
`-∫_Υ [-Pe ⟨∇_x f, e(θ)⟩ + ‖∇_x f‖² / f + |∂_θ f|² / f + ⟨∇_x f, ∇_x (u ∗ ρ)⟩] dξ`
and simplifies to `-phaseFisherInfo f - ∫_Υ ⟨∇_x f, ∇_x (u ∗ ρ)⟩ dξ`. -/
theorem integral_log_div_add_one_mul_model1RHS (Pe : ℝ) {φ : ℝ} (hφ : 0 < φ)
    {u : SpatialTorus → ℝ} {f : PhaseTorus → ℝ}
    (hu : IsSmoothSpatial 2 u) (hf : IsSmoothPhase 2 f) (hf_pos : ∀ ξ, 0 < f ξ) :
    (∫ ξ : PhaseTorus,
        (Real.log (f ξ / homogeneousState φ ξ) + 1) * model1RHS Pe u f ξ) =
      -(∫ ξ : PhaseTorus,
          (-Pe * ⟪phaseGradX f ξ, orientationVec ξ.2⟫ +
            ‖phaseGradX f ξ‖ ^ 2 / f ξ +
            phaseDerivTheta f ξ ^ 2 / f ξ +
            ⟪phaseGradX f ξ, spatialGrad (meanFieldPotential u f) ξ.1⟫)) ∧
    (∫ ξ : PhaseTorus,
        (Real.log (f ξ / homogeneousState φ ξ) + 1) * model1RHS Pe u f ξ) =
      -phaseFisherInfo f -
        ∫ ξ : PhaseTorus, ⟪phaseGradX f ξ, spatialGrad (meanFieldPotential u f) ξ.1⟫ := by
  have hf1 : IsSmoothPhase 1 f := hf.of_le one_le_two
  have hf_cont : Continuous f := hf1.continuous
  have hfStar_pos : 0 < φ / (2 * Real.pi) := div_pos hφ Real.two_pi_pos
  let L : PhaseTorus → ℝ := fun ξ ↦ Real.log (f ξ / homogeneousState φ ξ) + 1
  have hL_cont : Continuous L := by
    rw [show L = fun ξ ↦ Real.log (f ξ / (φ / (2 * Real.pi))) + 1 from
      funext fun ξ ↦ by simp only [L, homogeneousState_apply]]
    exact ((hf_cont.div_const _).log fun ξ ↦ (div_pos (hf_pos ξ) hfStar_pos).ne').add
      continuous_const
  have hL_x_cd : ∀ θ : AngleCircle, ContDiff ℝ 1 (torusLift fun x ↦ L (x, θ)) := fun θ ↦ by
    have hfx := (isSmoothSpatial_iff 1 _).1 (hf1.spatialSlice θ)
    rw [show (torusLift fun x ↦ L (x, θ)) =
        fun y ↦ Real.log (torusLift (fun x ↦ f (x, θ)) y / (φ / (2 * Real.pi))) + 1 from
      funext fun y ↦ by simp only [L, torusLift_apply, homogeneousState_apply]]
    exact ((hfx.div_const _).log fun y ↦ by
      rw [torusLift_apply]; exact (div_pos (hf_pos _) hfStar_pos).ne').add contDiff_const
  have hL_grad : ∀ (x : SpatialTorus) (θ : AngleCircle),
      spatialGrad (fun y ↦ L (y, θ)) x = (f (x, θ))⁻¹ • phaseGradX f (x, θ) := fun x θ ↦ by
    ext i; rw [spatialGrad_apply_coord]
    simp only [PiLp.smul_apply, smul_eq_mul, phaseGradX_apply_coord]
    have h0 := hasDerivAt_torus_single ((isSmoothSpatial_iff 1 _).1 (hf1.spatialSlice θ)) i x 0
    have hx0 : x + Pi.single i ((0 : ℝ) : UnitAddCircle) = x := by simp
    rw [hx0] at h0
    have hlog := (((h0.div_const (φ / (2 * Real.pi))).log
      (by rw [hx0]; exact (div_pos (hf_pos (x, θ)) hfStar_pos).ne')).add_const 1).deriv
    rw [hx0] at hlog; rw [torusPartDeriv_apply]
    rw [show (fun s : ℝ ↦ L (x + Pi.single i (s : UnitAddCircle), θ)) =
        fun s : ℝ ↦ Real.log (f (x + Pi.single i (s : UnitAddCircle), θ) /
          (φ / (2 * Real.pi))) + 1 from funext fun s ↦ by simp only [L, homogeneousState_apply],
      hlog]
    have hne : f (x, θ) ≠ 0 := (hf_pos (x, θ)).ne'
    have hcne : φ / (2 * Real.pi) ≠ 0 := hfStar_pos.ne'
    field_simp [hne, hcne]
  have hL_θ_cd : ∀ x : SpatialTorus, ContDiff ℝ 1 fun s : ℝ ↦ L (x, (s : AngleCircle)) :=
    fun x ↦ by
      rw [show (fun s : ℝ ↦ L (x, (s : AngleCircle))) =
          fun s : ℝ ↦ Real.log (f (x, (s : AngleCircle)) / (φ / (2 * Real.pi))) + 1 from
        funext fun s ↦ by simp only [L, homogeneousState_apply]]
      exact (((hf1.angleSlice x).div_const _).log fun s ↦
        (div_pos (hf_pos _) hfStar_pos).ne').add contDiff_const
  have hL_derivθ : ∀ (x : SpatialTorus) (θ : AngleCircle),
      addCircleDeriv (fun ψ ↦ L (x, ψ)) θ = phaseDerivTheta f (x, θ) / f (x, θ) := fun x θ ↦ by
    have h0 := hasDerivAt_addCircle (u := fun ψ ↦ f (x, ψ)) (hf1.angleSlice x) θ 0
    have hθ0 : θ + ((0 : ℝ) : AngleCircle) = θ := by simp
    rw [hθ0] at h0
    have hlog := (((h0.div_const (φ / (2 * Real.pi))).log
      (by rw [hθ0]; exact (div_pos (hf_pos (x, θ)) hfStar_pos).ne')).add_const 1).deriv
    rw [hθ0] at hlog; rw [addCircleDeriv_apply, phaseDerivTheta_apply]
    rw [show (fun s : ℝ ↦ L (x, θ + (s : AngleCircle))) =
        fun s : ℝ ↦ Real.log (f (x, θ + (s : AngleCircle)) / (φ / (2 * Real.pi))) + 1 from
      funext fun s ↦ by simp only [L, homogeneousState_apply], hlog]
    have hne : f (x, θ) ≠ 0 := (hf_pos (x, θ)).ne'
    have hcne : φ / (2 * Real.pi) ≠ 0 := hfStar_pos.ne'
    field_simp [hne, hcne]
  have hU_grad : ∀ i : Fin 2,
      ContDiff ℝ 1 (torusLift fun x ↦ (spatialGrad (meanFieldPotential u f) x).ofLp i) :=
    fun i ↦ (isSmoothSpatial_iff 1 _).1 (isSmoothSpatial_one_spatialGrad_meanFieldPotential hu
      hf_cont i)
  have hA_cont : Continuous fun ξ : PhaseTorus ↦
      -Pe * phaseDivX (fun η ↦ f η • orientationVec η.2) ξ := by
    simp_rw [phaseDivX_smul_orientationVec]
    exact continuous_const.mul (Continuous.inner (continuous_phaseGradX hf1)
      (continuous_orientationVec.comp continuous_snd))
  have hB_cont : Continuous (phaseLaplacianX f) := by
    rw [show phaseLaplacianX f = fun ξ : PhaseTorus ↦
        ∑ i : Fin 2, (phaseGradX (fun η ↦ (phaseGradX f η).ofLp i) ξ).ofLp i from
      funext fun ξ ↦ by simp only [phaseLaplacianX_apply, phaseGradX_apply_coord]]
    exact continuous_finsetSum _ fun i _ ↦
      continuous_phaseGradX_coord (isSmoothPhase_one_phaseGradX_coord hf i) i
  have hC_cont : Continuous (phaseLaplacianTheta f) := by
    rw [show phaseLaplacianTheta f = phaseDerivTheta (phaseDerivTheta f) from
      funext fun ξ ↦ by simp only [phaseLaplacianTheta_apply, phaseDerivTheta_apply]]
    exact continuous_phaseDerivTheta (isSmoothPhase_one_phaseDerivTheta hf)
  have hD_cont : Continuous fun ξ : PhaseTorus ↦
      phaseDivX (fun η ↦ f η • spatialGrad (meanFieldPotential u f) η.1) ξ := by
    have hpt : ∀ ξ : PhaseTorus,
        phaseDivX (fun η ↦ f η • spatialGrad (meanFieldPotential u f) η.1) ξ =
          ∑ i : Fin 2, ((phaseGradX f ξ).ofLp i * (spatialGrad (meanFieldPotential u f) ξ.1).ofLp i
            + f ξ * torusPartDeriv (fun x ↦ (spatialGrad (meanFieldPotential u f) x).ofLp i) i ξ.1)
        := fun ξ ↦ by
      rw [phaseDivX_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.smul_apply, smul_eq_mul, phaseGradX_apply_coord]
      exact torusPartDeriv_mul ((isSmoothSpatial_iff 1 _).1 (hf1.spatialSlice ξ.2))
        (hU_grad i) i ξ.1
    rw [funext hpt]
    exact continuous_finsetSum _ fun i _ ↦ ((continuous_phaseGradX_coord hf1 i).mul
      ((continuous_of_contDiff_torusLift (hU_grad i)).comp continuous_fst)).add
      (hf_cont.mul ((continuous_torusPartDeriv (hU_grad i) i).comp continuous_fst))
  have hI_adv : (∫ ξ : PhaseTorus, L ξ * (-Pe * phaseDivX (fun η ↦ f η • orientationVec η.2) ξ)) =
      -∫ ξ : PhaseTorus, -Pe * ⟪phaseGradX f ξ, orientationVec ξ.2⟫ := by
    rw [show (fun ξ : PhaseTorus ↦ L ξ * (-Pe * phaseDivX (fun η ↦ f η • orientationVec η.2) ξ)) =
        fun ξ ↦ -Pe * (L ξ * phaseDivX (fun η ↦ f η • orientationVec η.2) ξ) from
      funext fun _ ↦ by ring, integral_const_mul, integral_const_mul]
    have hLA : Continuous fun ξ : PhaseTorus ↦
        L ξ * phaseDivX (fun η ↦ f η • orientationVec η.2) ξ := by
      simp_rw [phaseDivX_smul_orientationVec]
      exact hL_cont.mul (Continuous.inner (continuous_phaseGradX hf1)
        (continuous_orientationVec.comp continuous_snd))
    rw [integral_phaseTorus_eq_symm hLA]
    have hsl : ∀ θ : AngleCircle,
        (∫ x : SpatialTorus, L (x, θ) * phaseDivX (fun η ↦ f η • orientationVec η.2) (x, θ)) =
          -∫ x : SpatialTorus, ⟪phaseGradX f (x, θ), orientationVec θ⟫ := fun θ ↦ by
      simp_rw [phaseDivX_slice]
      have hF : ∀ i : Fin 2, ContDiff ℝ 1
          (torusLift fun x : SpatialTorus ↦ (f (x, θ) • orientationVec θ).ofLp i) := fun i ↦ by
        rw [show (torusLift fun x : SpatialTorus ↦ (f (x, θ) • orientationVec θ).ofLp i) =
            fun y ↦ torusLift (fun x ↦ f (x, θ)) y * (orientationVec θ).ofLp i from
          funext fun y ↦ by simp only [torusLift_apply, PiLp.smul_apply, smul_eq_mul]]
        exact ((isSmoothSpatial_iff 1 _).1 (hf1.spatialSlice θ)).mul contDiff_const
      rw [integral_mul_spatialDiv (hL_x_cd θ) hF]; congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
      rw [hL_grad x θ, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        inv_mul_cancel_left₀ (hf_pos (x, θ)).ne']
    simp_rw [hsl, integral_neg]
    rw [← integral_phaseTorus_eq_symm (show Continuous fun ξ : PhaseTorus ↦
      ⟪phaseGradX f ξ, orientationVec ξ.2⟫ from Continuous.inner (continuous_phaseGradX hf1)
        (continuous_orientationVec.comp continuous_snd))]; ring
  have hI_lapX : (∫ ξ : PhaseTorus, L ξ * phaseLaplacianX f ξ) =
      -∫ ξ : PhaseTorus, ‖phaseGradX f ξ‖ ^ 2 / f ξ := by
    rw [integral_phaseTorus_eq_symm
      (show Continuous fun ξ ↦ L ξ * phaseLaplacianX f ξ from hL_cont.mul hB_cont)]
    have hsl : ∀ θ : AngleCircle,
        (∫ x : SpatialTorus, L (x, θ) * phaseLaplacianX f (x, θ)) =
          -∫ x : SpatialTorus, ‖phaseGradX f (x, θ)‖ ^ 2 / f (x, θ) := fun θ ↦ by
      simp_rw [phaseLaplacianX_slice]
      have hF : ∀ i : Fin 2,
          ContDiff ℝ 1 (torusLift fun x ↦ (spatialGrad (fun y ↦ f (y, θ)) x).ofLp i) := fun i ↦ by
        rw [show (torusLift fun x ↦ (spatialGrad (fun y ↦ f (y, θ)) x).ofLp i) =
            torusLift (torusPartDeriv (fun y ↦ f (y, θ)) i) from
          funext fun z ↦ by simp only [torusLift_apply, spatialGrad_apply_coord]]
        exact (isSmoothSpatial_iff 1 _).1 (isSmoothSpatial_one_torusPartDeriv (hf.spatialSlice θ) i)
      rw [integral_mul_spatialDiv (hL_x_cd θ) hF]; congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
      rw [hL_grad x θ, spatialGrad_slice, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, div_eq_inv_mul]
    simp_rw [hsl, integral_neg]
    rw [← integral_phaseTorus_eq_symm (show Continuous fun ξ : PhaseTorus ↦
      ‖phaseGradX f ξ‖ ^ 2 / f ξ from
        ((continuous_phaseGradX hf1).norm.pow 2).div hf_cont fun ξ ↦ (hf_pos ξ).ne')]
  have hI_lapθ : (∫ ξ : PhaseTorus, L ξ * phaseLaplacianTheta f ξ) =
      -∫ ξ : PhaseTorus, phaseDerivTheta f ξ ^ 2 / f ξ := by
    rw [integral_phaseTorus_eq
      (show Continuous fun ξ ↦ L ξ * phaseLaplacianTheta f ξ from hL_cont.mul hC_cont)]
    have hsl : ∀ x : SpatialTorus,
        (∫ θ : AngleCircle, L (x, θ) * phaseLaplacianTheta f (x, θ)) =
           -∫ θ : AngleCircle, phaseDerivTheta f (x, θ) ^ 2 / f (x, θ) := fun x ↦ by
      rw [show (fun θ : AngleCircle ↦ L (x, θ) * phaseLaplacianTheta f (x, θ)) =
          fun θ ↦ L (x, θ) * addCircleDeriv (fun ψ ↦ phaseDerivTheta f (x, ψ)) θ from
        funext fun θ ↦ by simp only [phaseLaplacianTheta_apply, phaseDerivTheta_apply],
        integral_mul_addCircleDeriv (hL_θ_cd x)
          ((isSmoothPhase_one_phaseDerivTheta hf).angleSlice x)]
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
      dsimp only; rw [hL_derivθ x θ]; ring
    simp_rw [hsl, integral_neg]
    rw [← integral_phaseTorus_eq (show Continuous fun ξ : PhaseTorus ↦
      phaseDerivTheta f ξ ^ 2 / f ξ from
        ((continuous_phaseDerivTheta hf1).pow 2).div hf_cont fun ξ ↦ (hf_pos ξ).ne')]
  have hI_pot : (∫ ξ : PhaseTorus,
      L ξ * phaseDivX (fun η ↦ f η • spatialGrad (meanFieldPotential u f) η.1) ξ) =
      -∫ ξ : PhaseTorus, ⟪phaseGradX f ξ, spatialGrad (meanFieldPotential u f) ξ.1⟫ := by
    rw [integral_phaseTorus_eq_symm (show Continuous fun ξ ↦
      L ξ * phaseDivX (fun η ↦ f η • spatialGrad (meanFieldPotential u f) η.1) ξ from
        hL_cont.mul hD_cont)]
    have hsl : ∀ θ : AngleCircle, (∫ x : SpatialTorus,
          L (x, θ) * phaseDivX (fun η ↦ f η • spatialGrad (meanFieldPotential u f) η.1) (x, θ)) =
          -∫ x : SpatialTorus, ⟪phaseGradX f (x, θ), spatialGrad (meanFieldPotential u f) x⟫ :=
      fun θ ↦ by
        simp_rw [phaseDivX_slice]
        have hF : ∀ i : Fin 2, ContDiff ℝ 1 (torusLift fun x : SpatialTorus ↦
            (f (x, θ) • spatialGrad (meanFieldPotential u f) x).ofLp i) := fun i ↦ by
          rw [show (torusLift fun x : SpatialTorus ↦
              (f (x, θ) • spatialGrad (meanFieldPotential u f) x).ofLp i) = fun y ↦
              torusLift (fun x ↦ f (x, θ)) y *
                torusLift (fun x ↦ (spatialGrad (meanFieldPotential u f) x).ofLp i) y from
            funext fun y ↦ by simp only [torusLift_apply, PiLp.smul_apply, smul_eq_mul]]
          exact ((isSmoothSpatial_iff 1 _).1 (hf1.spatialSlice θ)).mul (hU_grad i)
        rw [integral_mul_spatialDiv (hL_x_cd θ) hF]; congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
        rw [hL_grad x θ, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          inv_mul_cancel_left₀ (hf_pos (x, θ)).ne']
    simp_rw [hsl, integral_neg]
    have hcU : Continuous (spatialGrad (meanFieldPotential u f)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ continuous_of_contDiff_torusLift (hU_grad i))
    rw [← integral_phaseTorus_eq_symm (show Continuous fun ξ : PhaseTorus ↦
      ⟪phaseGradX f ξ, spatialGrad (meanFieldPotential u f) ξ.1⟫ from
        Continuous.inner (continuous_phaseGradX hf1) (hcU.comp continuous_fst))]
  have hiLA : Integrable (fun ξ ↦
      L ξ * (-Pe * phaseDivX (fun η ↦ f η • orientationVec η.2) ξ)) volume :=
    integrable_of_continuous_phase (hL_cont.mul hA_cont)
  have hiLB : Integrable (fun ξ ↦ L ξ * phaseLaplacianX f ξ) volume :=
    integrable_of_continuous_phase (hL_cont.mul hB_cont)
  have hiLC : Integrable (fun ξ ↦ L ξ * phaseLaplacianTheta f ξ) volume :=
    integrable_of_continuous_phase (hL_cont.mul hC_cont)
  have hiLD : Integrable (fun ξ ↦
      L ξ * phaseDivX (fun η ↦ f η • spatialGrad (meanFieldPotential u f) η.1) ξ) volume :=
    integrable_of_continuous_phase (hL_cont.mul hD_cont)
  have h1_int : Integrable (fun ξ ↦ -Pe * ⟪phaseGradX f ξ, orientationVec ξ.2⟫) volume :=
    integrable_of_continuous_phase (continuous_const.mul
      (Continuous.inner (continuous_phaseGradX hf1)
        (continuous_orientationVec.comp continuous_snd)))
  have h2_int : Integrable (fun ξ ↦ ‖phaseGradX f ξ‖ ^ 2 / f ξ) volume :=
    integrable_of_continuous_phase
      (((continuous_phaseGradX hf1).norm.pow 2).div hf_cont fun ξ ↦ (hf_pos ξ).ne')
  have h3_int : Integrable (fun ξ ↦ phaseDerivTheta f ξ ^ 2 / f ξ) volume :=
    integrable_of_continuous_phase
      (((continuous_phaseDerivTheta hf1).pow 2).div hf_cont fun ξ ↦ (hf_pos ξ).ne')
  have hcU : Continuous (spatialGrad (meanFieldPotential u f)) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ continuous_of_contDiff_torusLift (hU_grad i))
  have h4_int : Integrable
      (fun ξ ↦ ⟪phaseGradX f ξ, spatialGrad (meanFieldPotential u f) ξ.1⟫) volume :=
    integrable_of_continuous_phase
      (Continuous.inner (continuous_phaseGradX hf1) (hcU.comp continuous_fst))
  have hlhs : (∫ ξ : PhaseTorus, L ξ * model1RHS Pe u f ξ) =
      (∫ ξ : PhaseTorus, L ξ * (-Pe * phaseDivX (fun η ↦ f η • orientationVec η.2) ξ)) +
        (∫ ξ : PhaseTorus, L ξ * phaseLaplacianX f ξ) +
        (∫ ξ : PhaseTorus, L ξ * phaseLaplacianTheta f ξ) +
        (∫ ξ : PhaseTorus,
          L ξ * phaseDivX (fun η ↦ f η • spatialGrad (meanFieldPotential u f) η.1) ξ) := by
    rw [show (fun ξ : PhaseTorus ↦ L ξ * model1RHS Pe u f ξ) = fun ξ ↦
        L ξ * (-Pe * phaseDivX (fun η ↦ f η • orientationVec η.2) ξ) + L ξ * phaseLaplacianX f ξ +
          L ξ * phaseLaplacianTheta f ξ +
          L ξ * phaseDivX (fun η ↦ f η • spatialGrad (meanFieldPotential u f) η.1) ξ from
      funext fun ξ ↦ by rw [model1RHS_apply]; ring, integral_add₄ hiLA hiLB hiLC hiLD]
  have hid1 : (∫ ξ : PhaseTorus, L ξ * model1RHS Pe u f ξ) =
      -(∫ ξ : PhaseTorus, (-Pe * ⟪phaseGradX f ξ, orientationVec ξ.2⟫ +
          ‖phaseGradX f ξ‖ ^ 2 / f ξ + phaseDerivTheta f ξ ^ 2 / f ξ +
          ⟪phaseGradX f ξ, spatialGrad (meanFieldPotential u f) ξ.1⟫)) := by
    rw [hlhs, hI_adv, hI_lapX, hI_lapθ, hI_pot, integral_add₄ h1_int h2_int h3_int h4_int]; ring
  refine ⟨hid1, ?_⟩
  rw [hid1, integral_add₄ h1_int h2_int h3_int h4_int, integral_const_mul,
    (integral_inner_phaseGradX_orientationVec_eq_zero hf1).1,
    (integral_inner_phaseGradX_orientationVec_eq_zero hf1).2, mul_zero, zero_add,
    ← integral_add h2_int h3_int, phaseFisherInfo_apply,
    integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ (add_div _ _ _).symm)]; ring

/-! ### Time differentiation along classical solutions of Model 1 -/

private lemma continuous_uncurry_of_joint_lift {f : ℝ → PhaseTorus → ℝ}
    (hcd : ContDiff ℝ 1 (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦ phaseLift (f p.1) p.2)) :
    Continuous (Function.uncurry f) := by
  have hq : IsOpenQuotientMap (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦
      (p.1, ((fun i ↦ (p.2.1 i : UnitAddCircle), (p.2.2 : AngleCircle)) : PhaseTorus))) :=
    IsOpenQuotientMap.id.prodMap
      (isOpenQuotientMap_coe.prodMap QuotientAddGroup.isOpenQuotientMap_mk)
  refine hq.isQuotientMap.continuous_iff.2 ?_
  have heq : (Function.uncurry f ∘ fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦
      (p.1, ((fun i ↦ (p.2.1 i : UnitAddCircle), (p.2.2 : AngleCircle)) : PhaseTorus))) =
      fun p ↦ phaseLift (f p.1) p.2 :=
    funext fun p ↦ by simp only [Function.comp_apply, Function.uncurry, phaseLift_apply]
  rw [heq]
  exact hcd.continuous

private lemma continuous_uncurry_deriv_of_joint_lift {R : (PhaseTorus → ℝ) → PhaseTorus → ℝ}
    {f : ℝ → PhaseTorus → ℝ} (hsol : IsClassicalSolution R f)
    (hcd : ContDiff ℝ 1 (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦ phaseLift (f p.1) p.2)) :
    Continuous (Function.uncurry fun t ξ ↦ R (f t) ξ) := by
  rw [isClassicalSolution_iff] at hsol
  have hq : IsOpenQuotientMap (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦
      (p.1, ((fun i ↦ (p.2.1 i : UnitAddCircle), (p.2.2 : AngleCircle)) : PhaseTorus))) :=
    IsOpenQuotientMap.id.prodMap
      (isOpenQuotientMap_coe.prodMap QuotientAddGroup.isOpenQuotientMap_mk)
  refine hq.isQuotientMap.continuous_iff.2 ?_
  let Φ : ℝ × ((Fin 2 → ℝ) × ℝ) → ℝ := fun p ↦ phaseLift (f p.1) p.2
  have hcdΦ : ContDiff ℝ 1 Φ := hcd
  have heq : ((Function.uncurry fun t ξ ↦ R (f t) ξ) ∘
      fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦
        (p.1, ((fun i ↦ (p.2.1 i : UnitAddCircle), (p.2.2 : AngleCircle)) : PhaseTorus))) =
      fun p ↦ fderiv ℝ Φ p (1, 0) := funext fun p ↦ by
    have hd1 := hsol p.1 (fun i ↦ (p.2.1 i : UnitAddCircle), (p.2.2 : AngleCircle))
    have hline : HasDerivAt (fun s : ℝ ↦ (s, p.2)) (1, (0 : (Fin 2 → ℝ) × ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hd2 : HasDerivAt (Φ ∘ fun s : ℝ ↦ (s, p.2)) (fderiv ℝ Φ p (1, 0)) p.1 :=
      (hcdΦ.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 hline
    have hd1' : HasDerivAt (Φ ∘ fun s : ℝ ↦ (s, p.2))
        (R (f p.1) (fun i ↦ (p.2.1 i : UnitAddCircle), (p.2.2 : AngleCircle))) p.1 := by
      simpa only [Function.comp_def, Φ, phaseLift_apply] using hd1
    exact hd1'.unique hd2
  rw [heq]
  exact (hcdΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma hasDerivAt_phaseTorus_integral_loc {F F' : ℝ → PhaseTorus → ℝ} {t₀ δ : ℝ}
    (hδ : 0 < δ) (hF_cont : Continuous (Function.uncurry F))
    (hF'_cont : ContinuousOn (Function.uncurry F') (Icc (t₀ - δ) (t₀ + δ) ×ˢ univ))
    (hderiv : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ ξ, HasDerivAt (fun s ↦ F s ξ) (F' t ξ) t) :
    HasDerivAt (fun t ↦ ∫ ξ : PhaseTorus, F t ξ) (∫ ξ : PhaseTorus, F' t₀ ξ) t₀ := by
  let s : Set ℝ := Icc (t₀ - δ) (t₀ + δ)
  have hs_nhds : s ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  have ht₀_mem : t₀ ∈ s := ⟨by linarith, by linarith⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set PhaseTorus)))
    |>.exists_bound_of_continuousOn hF'_cont
  have hFt : ∀ t : ℝ, Continuous (F t) :=
    fun t ↦ hF_cont.comp (continuous_const.prodMk continuous_id)
  have hF't₀ : Continuous (F' t₀) :=
    hF'_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun ξ ↦ ⟨ht₀_mem, mem_univ ξ⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    (Filter.Eventually.of_forall fun t ↦ (hFt t).aestronglyMeasurable)
    (integrable_of_continuous_phase (hFt t₀))
    hF't₀.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ t ht ↦ hM (t, ξ) ⟨ht, mem_univ ξ⟩)
    (integrable_const M)
    (Filter.Eventually.of_forall fun ξ t ht ↦ hderiv t ht ξ)).2

/-- Mass conservation along smooth classical solutions of Model 1:
`(d/dt) ∫_Υ f(t, ξ) dξ = 0` and `∫_Υ f(t, ξ) dξ = ∫_Υ f(0, ξ) dξ` for all `t : ℝ`. -/
theorem integral_model1_solution_eq_initial (Pe : ℝ) {u : SpatialTorus → ℝ}
    {f : ℝ → PhaseTorus → ℝ} (hu : IsSmoothSpatial 2 u)
    (hsol : IsClassicalSolution (model1RHS Pe u) f)
    (hcd : ContDiff ℝ 1 (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦ phaseLift (f p.1) p.2))
    (hf2 : ∀ t, IsSmoothPhase 2 (f t)) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ ξ : PhaseTorus, f s ξ) 0 t ∧
      (∫ ξ : PhaseTorus, f t ξ) = ∫ ξ : PhaseTorus, f 0 ξ := by
  have hF_cont := continuous_uncurry_of_joint_lift hcd
  have hF'_cont := continuous_uncurry_deriv_of_joint_lift hsol hcd
  have hd_all : ∀ r : ℝ, HasDerivAt (fun s ↦ ∫ ξ : PhaseTorus, f s ξ) 0 r := fun r ↦ by
    have hd := hasDerivAt_phaseTorus_integral_loc (t₀ := r) zero_lt_one hF_cont
      hF'_cont.continuousOn fun τ _ ξ ↦ (isClassicalSolution_iff _ _).1 hsol τ ξ
    rwa [integral_model1RHS_eq_zero Pe hu (hf2 r)] at hd
  refine ⟨hd_all t, ?_⟩
  exact is_const_of_deriv_eq_zero (fun r ↦ (hd_all r).differentiableAt)
    (fun r ↦ (hd_all r).deriv) t 0

/-- Exact relative-entropy dissipation rate along positive `C^{1,2}` classical solutions of
Model 1. -/
theorem hasDerivAt_relativeEntropy_model1 (Pe : ℝ) {φ : ℝ} (hφ : 0 < φ)
    {u : SpatialTorus → ℝ} {f : ℝ → PhaseTorus → ℝ}
    (hu : IsSmoothSpatial 2 u) (hsol : IsClassicalSolution (model1RHS Pe u) f)
    (hcd : ContDiff ℝ 1 (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦ phaseLift (f p.1) p.2))
    {t : ℝ} (hf2 : IsSmoothPhase 2 (f t)) (hpos : ∀ ξ, 0 < f t ξ) :
    HasDerivAt (fun s ↦ relativeEntropy (f s) (homogeneousState φ))
      (-phaseFisherInfo (f t) -
        ∫ ξ : PhaseTorus,
          ⟪phaseGradX (f t) ξ, spatialGrad (meanFieldPotential u (f t)) ξ.1⟫) t := by
  have hF_cont := continuous_uncurry_of_joint_lift hcd
  have hR_cont := continuous_uncurry_deriv_of_joint_lift hsol hcd
  have hfStar_pos : 0 < φ / (2 * Real.pi) := div_pos hφ Real.two_pi_pos
  obtain ⟨W, V, hWo, _, htW, hV, hWV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := t)) (isCompact_univ : IsCompact (univ : Set PhaseTorus))
    (isOpen_lt continuous_const hF_cont) fun p hp ↦ by rcases hp with ⟨rfl, _⟩; exact hpos p.2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hWo t (htW rfl)
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hpos_loc : ∀ s ∈ Icc (t - δ) (t + δ), ∀ ξ : PhaseTorus, 0 < f s ξ := fun s hs ξ ↦ by
    have hs_ball : s ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp only [δ] at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact hWV (mk_mem_prod (hball hs_ball) (hV (mem_univ ξ)))
  let G : ℝ → PhaseTorus → ℝ := fun s ξ ↦ f s ξ * Real.log (f s ξ / homogeneousState φ ξ)
  let G' : ℝ → PhaseTorus → ℝ :=
    fun s ξ ↦ (Real.log (f s ξ / homogeneousState φ ξ) + 1) * model1RHS Pe u (f s) ξ
  have hG_cont : Continuous (Function.uncurry G) := by
    have hmul_log := Real.continuous_mul_log.comp (hF_cont.div_const (φ / (2 * Real.pi)))
    rw [show Function.uncurry G = fun p : ℝ × PhaseTorus ↦ (φ / (2 * Real.pi)) *
        ((f p.1 p.2 / (φ / (2 * Real.pi))) * Real.log (f p.1 p.2 / (φ / (2 * Real.pi)))) from
      funext fun p ↦ by simp only [Function.uncurry, G, homogeneousState_apply]
                        have hcne : φ / (2 * Real.pi) ≠ 0 := hfStar_pos.ne'; field_simp [hcne]]
    exact continuous_const.mul hmul_log
  have hG'_cont : ContinuousOn (Function.uncurry G') (Icc (t - δ) (t + δ) ×ˢ univ) := by
    refine ContinuousOn.mul (ContinuousOn.add ?_ continuousOn_const) hR_cont.continuousOn
    rw [show (fun p : ℝ × PhaseTorus ↦ Real.log (f p.1 p.2 / homogeneousState φ p.2)) =
        fun p ↦ Real.log (Function.uncurry f p / (φ / (2 * Real.pi))) from
      funext fun p ↦ by simp only [Function.uncurry, homogeneousState_apply]]
    exact (hF_cont.div_const (φ / (2 * Real.pi))).continuousOn.log fun p hp ↦
      (div_pos (hpos_loc p.1 hp.1 p.2) hfStar_pos).ne'
  have hG_deriv : ∀ s ∈ Icc (t - δ) (t + δ), ∀ ξ : PhaseTorus,
      HasDerivAt (fun τ ↦ G τ ξ) (G' s ξ) s := fun s hs ξ ↦ by
    have hdf := (isClassicalSolution_iff _ _).1 hsol s ξ
    have hfs_pos : 0 < f s ξ := hpos_loc s hs ξ
    have hdiv := hdf.div_const (homogeneousState φ ξ)
    have hlog := hdiv.log (by rw [homogeneousState_apply]; exact (div_pos hfs_pos hfStar_pos).ne')
    refine (hdf.mul hlog).congr_deriv ?_
    simp only [G', homogeneousState_apply]
    have hne : f s ξ ≠ 0 := hfs_pos.ne'
    have hcne : φ / (2 * Real.pi) ≠ 0 := hfStar_pos.ne'
    field_simp [hne, hcne]
  have hd := hasDerivAt_phaseTorus_integral_loc hδ hG_cont hG'_cont hG_deriv
  rw [show (fun s ↦ relativeEntropy (f s) (homogeneousState φ)) =
      fun s ↦ ∫ ξ : PhaseTorus, G s ξ from funext fun s ↦ by simp only [relativeEntropy_apply, G]]
  exact hd.congr_deriv (integral_log_div_add_one_mul_model1RHS Pe hφ hu hf2 hpos).2

/-- Under `IsRepulsivePotential u`, the relative entropy dissipates at least as fast as the
negative Fisher information: `(d/dt) relativeEntropy (f t) f_* ≤ -phaseFisherInfo (f t)`. -/
theorem deriv_relativeEntropy_le_neg_phaseFisherInfo (Pe : ℝ) {φ : ℝ} (hφ : 0 < φ)
    {u : SpatialTorus → ℝ} (hu : IsSmoothSpatial 2 u) (hrep : IsRepulsivePotential u)
    {f : ℝ → PhaseTorus → ℝ} (hsol : IsClassicalSolution (model1RHS Pe u) f)
    (hcd : ContDiff ℝ 1 (fun p : ℝ × ((Fin 2 → ℝ) × ℝ) ↦ phaseLift (f p.1) p.2))
    {t : ℝ} (hf2 : IsSmoothPhase 2 (f t)) (hpos : ∀ ξ, 0 < f t ξ) :
    deriv (fun s ↦ relativeEntropy (f s) (homogeneousState φ)) t ≤ -phaseFisherInfo (f t) := by
  have hd := hasDerivAt_relativeEntropy_model1 Pe hφ hu hsol hcd hf2 hpos
  rw [hd.deriv]
  have hrep_t := (isRepulsivePotential_iff u).1 hrep (f t) (hf2.of_le one_le_two)
    fun ξ ↦ (hpos ξ).le
  linarith

/-- Commutation of spatial gradient and angular integration (`(∇_x ρ_g)_i = ∫_0^{2π} (∇_x g)_i dθ`)
for `C¹` phase-space densities on `PhaseTorus`. -/
theorem spatialGrad_spaceDensity_coord {g : PhaseTorus → ℝ} (hg : IsSmoothPhase 1 g)
    (x : SpatialTorus) (i : Fin 2) :
    (spatialGrad (spaceDensity g) x).ofLp i =
      ∫ θ : AngleCircle, (phaseGradX g (x, θ)).ofLp i := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_phaseGradX_coord hg i).continuousOn
  let F : ℝ → AngleCircle → ℝ := fun s θ ↦ g (x + Pi.single i (s : UnitAddCircle), θ)
  let F' : ℝ → AngleCircle → ℝ :=
    fun s θ ↦ (phaseGradX g (x + Pi.single i (s : UnitAddCircle), θ)).ofLp i
  have hFt : ∀ s : ℝ, Continuous (F s) :=
    fun s ↦ hg.continuous.comp (continuous_const.prodMk continuous_id)
  have hF'0 : Continuous (F' 0) :=
    (continuous_phaseGradX_coord hg i).comp (continuous_const.prodMk continuous_id)
  have hd : HasDerivAt (fun s : ℝ ↦ ∫ θ : AngleCircle, F s θ) (∫ θ : AngleCircle, F' 0 θ) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ) (α := AngleCircle)
      (μ := volume) (F := F) (F' := F') (x₀ := (0 : ℝ)) (bound := fun _ ↦ M) (s := univ)
      Filter.univ_mem (Filter.Eventually.of_forall fun s ↦ (hFt s).aestronglyMeasurable)
      ((hFt 0).integrable_of_hasCompactSupport (.of_compactSpace _)) hF'0.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ s _ ↦ hM _ (mem_univ _)) (integrable_const M)
      (Filter.Eventually.of_forall fun θ s _ ↦ by
        dsimp only [F, F']; rw [phaseGradX_apply_coord]
        exact hasDerivAt_torus_single ((isSmoothSpatial_iff 1 _).1 (hg.spatialSlice θ)) i x s)).2
  rw [spatialGrad_apply_coord, torusPartDeriv_apply, show (fun s : ℝ ↦
      spaceDensity g (x + Pi.single i (s : UnitAddCircle))) =
      fun s : ℝ ↦ ∫ θ : AngleCircle, F s θ from funext fun s ↦ spaceDensity_apply g _, hd.deriv]
  have hx0 : x + Pi.single i ((0 : ℝ) : UnitAddCircle) = x := by simp
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_); dsimp only [F']; rw [hx0]

/-- Continuity of `spatialGrad (spaceDensity g)` for `C¹` phase-space densities. -/
theorem continuous_spatialGrad_spaceDensity {g : PhaseTorus → ℝ} (hg : IsSmoothPhase 1 g) :
    Continuous (spatialGrad (spaceDensity g)) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  rw [show (fun x : SpatialTorus ↦ (spatialGrad (spaceDensity g) x).ofLp i) =
      spaceDensity (fun ξ ↦ (phaseGradX g ξ).ofLp i) from
    funext fun x ↦ by rw [spatialGrad_spaceDensity_coord hg x i, spaceDensity_apply]]
  exact continuous_spaceDensity (continuous_phaseGradX_coord hg i)

/-- Phase-to-spatial reduction `∫_Υ ⟨∇_x g(ξ), ∇_x h(x)⟩ dξ = ∫_Ω ⟨∇_x ρ_g(x), ∇_x h(x)⟩ dx`
for any `C¹` phase-space density `g` and potential `h : SpatialTorus → ℝ` with continuous
spatial gradient. -/
theorem integral_inner_phaseGradX_spatialGrad {g : PhaseTorus → ℝ} {h : SpatialTorus → ℝ}
    (hg : IsSmoothPhase 1 g) (hh : Continuous (spatialGrad h)) :
    (∫ ξ : PhaseTorus, ⟪phaseGradX g ξ, spatialGrad h ξ.1⟫) =
      ∫ x : SpatialTorus, ⟪spatialGrad (spaceDensity g) x, spatialGrad h x⟫ := by
  rw [integral_phaseTorus_eq (show Continuous fun ξ : PhaseTorus ↦
    ⟪phaseGradX g ξ, spatialGrad h ξ.1⟫ from
      Continuous.inner (continuous_phaseGradX hg) (hh.comp continuous_fst))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
  have hpt : (fun θ : AngleCircle ↦ ⟪phaseGradX g (x, θ), spatialGrad h x⟫) =
      fun θ ↦ ∑ i : Fin 2, (phaseGradX g (x, θ)).ofLp i * (spatialGrad h x).ofLp i :=
    funext fun θ ↦ by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ (by simp [mul_comm])
  have hi : ∀ i : Fin 2, Integrable
      (fun θ : AngleCircle ↦ (phaseGradX g (x, θ)).ofLp i * (spatialGrad h x).ofLp i) volume :=
    fun i ↦ (((continuous_phaseGradX_coord hg i).comp
      (continuous_const.prodMk continuous_id)).mul continuous_const).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  rw [hpt, integral_finsetSum Finset.univ fun i _ ↦ hi i, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_mul_const, ← spatialGrad_spaceDensity_coord hg x i]; simp [mul_comm]

/-- Local mean-field asymptotic repulsion identity and nonnegativity: when the effective potential
takes the local form `x ↦ (c * ∫_Ω u) * ρ_f(x)` with `c ≥ 0` and `∫_Ω u ≥ 0`, the phase-space
interaction integral equals the spatial integral and simplifies to
`c * (∫_Ω ‖∇_x ρ_f‖²) * (∫_Ω u) ≥ 0`. -/
theorem local_limit_repulsive_integral {f : PhaseTorus → ℝ} {u : SpatialTorus → ℝ} {c : ℝ}
    (hf : IsSmoothPhase 1 f) (hc : 0 ≤ c) (hu : 0 ≤ ∫ y : SpatialTorus, u y) :
    (∫ ξ : PhaseTorus,
        ⟪phaseGradX f ξ,
          spatialGrad (fun x ↦ (c * ∫ y : SpatialTorus, u y) * spaceDensity f x) ξ.1⟫) =
      (∫ x : SpatialTorus,
        ⟪spatialGrad (spaceDensity f) x,
          spatialGrad (fun y ↦ (c * ∫ z : SpatialTorus, u z) * spaceDensity f y) x⟫) ∧
    (∫ x : SpatialTorus,
        ⟪spatialGrad (spaceDensity f) x,
          spatialGrad (fun y ↦ (c * ∫ z : SpatialTorus, u z) * spaceDensity f y) x⟫) =
      c * (∫ x : SpatialTorus, ‖spatialGrad (spaceDensity f) x‖ ^ 2) *
        (∫ y : SpatialTorus, u y) ∧
    0 ≤ c * (∫ x : SpatialTorus, ‖spatialGrad (spaceDensity f) x‖ ^ 2) *
      (∫ y : SpatialTorus, u y) := by
  let Uloc : SpatialTorus → ℝ := fun x ↦ (c * ∫ y : SpatialTorus, u y) * spaceDensity f x
  have hgrad_scale : ∀ x : SpatialTorus,
      spatialGrad Uloc x = (c * ∫ y : SpatialTorus, u y) • spatialGrad (spaceDensity f) x :=
    fun x ↦ by
      ext i
      rw [spatialGrad_apply_coord, PiLp.smul_apply, smul_eq_mul, spatialGrad_apply_coord,
        torusPartDeriv_apply, torusPartDeriv_apply]
      dsimp only [Uloc]; exact deriv_const_mul_field (c * ∫ y : SpatialTorus, u y)
  have hU_cont : Continuous (spatialGrad Uloc) := by
    rw [funext hgrad_scale]
    exact (continuous_const (y := c * ∫ y : SpatialTorus, u y)).smul
      (continuous_spatialGrad_spaceDensity hf)
  refine ⟨integral_inner_phaseGradX_spatialGrad hf hU_cont, ?_,
    mul_nonneg (mul_nonneg hc (integral_nonneg fun _ ↦ sq_nonneg _)) hu⟩
  rw [show (fun x : SpatialTorus ↦ ⟪spatialGrad (spaceDensity f) x, spatialGrad Uloc x⟫) =
      fun x ↦ (c * ∫ y : SpatialTorus, u y) * ‖spatialGrad (spaceDensity f) x‖ ^ 2 from
    funext fun x ↦ by rw [hgrad_scale x, inner_smul_right, real_inner_self_eq_norm_sq],
    integral_const_mul]; ring

private lemma toCircle_unit_re_coe' (r : ℝ) :
    (AddCircle.toCircle (r : UnitAddCircle) : ℂ).re = Real.cos (2 * Real.pi * r) := by
  have h := fourier_coe_apply (T := (1 : ℝ)) (n := (1 : ℤ)) (x := r); rw [fourier_one] at h
  rw [show (AddCircle.toCircle (r : UnitAddCircle) : ℂ) =
      Complex.exp ((2 * Real.pi * r : ℝ) * Complex.I) by rw [h]; congr 1; push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- Non-vacuity and strict-positivity witness for `local_limit_repulsive_integral`. -/
theorem exists_local_limit_repulsive_integral_pos :
    ∃ (f : PhaseTorus → ℝ) (u : SpatialTorus → ℝ) (c : ℝ),
      IsSmoothPhase 1 f ∧ (∀ ξ, 0 < f ξ) ∧
      IsSmoothSpatial 2 u ∧ (∃ x y : SpatialTorus, u x ≠ u y) ∧
      0 < c ∧ 0 < ∫ y : SpatialTorus, u y ∧
      0 < ∫ ξ : PhaseTorus,
        ⟪phaseGradX f ξ,
          spatialGrad (fun x ↦ (c * ∫ y : SpatialTorus, u y) * spaceDensity f x) ξ.1⟫ := by
  let u : SpatialTorus → ℝ := fun x ↦ 2 + (AddCircle.toCircle (x 0) : ℂ).re
  let f : PhaseTorus → ℝ := fun ξ ↦ u ξ.1 / (2 * Real.pi)
  have hu_lift : torusLift u = fun z : Fin 2 → ℝ ↦ 2 + Real.cos (2 * Real.pi * z 0) :=
    funext fun z ↦ by simp only [u, torusLift_apply, toCircle_unit_re_coe']
  have hu_sm : IsSmoothSpatial 2 u := by
    rw [isSmoothSpatial_iff, hu_lift]
    exact contDiff_const.add
      (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)))
  have hu_ge : ∀ x : SpatialTorus, 1 ≤ u x := fun x ↦ by
    obtain ⟨z, rfl⟩ := surjective_coe x; simp only [u, toCircle_unit_re_coe']
    linarith [Real.neg_one_le_cos (2 * Real.pi * z 0)]
  have hu_ne : u 0 ≠ u (fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)) := by
    have h0 : u 0 = 3 := by
      change 2 + (AddCircle.toCircle ((0 : ℝ) : UnitAddCircle) : ℂ).re = 3
      rw [toCircle_unit_re_coe', mul_zero, Real.cos_zero]; norm_num
    have h1 : u (fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)) = 1 := by
      simp only [u, toCircle_unit_re_coe',
        show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]; norm_num
    linarith
  have hf_sm : IsSmoothPhase 1 f := by
    rw [isSmoothPhase_iff, show phaseLift f = fun q : (Fin 2 → ℝ) × ℝ ↦
        (2 + Real.cos (2 * Real.pi * q.1 0)) / (2 * Real.pi) from
      funext fun q ↦ by simp only [f, u, phaseLift_apply, toCircle_unit_re_coe']]
    exact (contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul
      ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_fst)))).div_const _
  have hu_cont : Continuous u :=
    continuous_of_contDiff_torusLift ((isSmoothSpatial_iff 1 u).1 (hu_sm.of_le one_le_two))
  have hu_int_pos : 0 < ∫ y : SpatialTorus, u y := by
    have h1 : (∫ _ : SpatialTorus, (1 : ℝ)) = 1 := by
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    linarith [integral_mono (integrable_const 1) (integrable_of_continuous_spatial hu_cont) hu_ge]
  have hρ : spaceDensity f = u := funext fun x ↦ by
    simp only [spaceDensity_apply, f, integral_const, volume_real_angleCircle_univ, smul_eq_mul]
    field_simp [Real.two_pi_pos.ne']
  have hloc := local_limit_repulsive_integral (u := u) (c := 1) hf_sm zero_le_one hu_int_pos.le
  have hgrad_pos : 0 < ∫ x : SpatialTorus, ‖spatialGrad (spaceDensity f) x‖ ^ 2 := by
    have hcont_g : Continuous fun x : SpatialTorus ↦ ‖spatialGrad (spaceDensity f) x‖ ^ 2 :=
      (continuous_spatialGrad_spaceDensity hf_sm).norm.pow 2
    have hopen : Measure.IsOpenPosMeasure (volume : Measure SpatialTorus) := by
      change Measure.IsOpenPosMeasure (volume : Measure (UnitAddTorus (Fin 2)))
      rw [volume_pi]; infer_instance
    refine (integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _)
      (integrable_of_continuous_spatial hcont_g)).2 ?_
    let x₀ : SpatialTorus := fun _ ↦ ((1 / 4 : ℝ) : UnitAddCircle)
    have hx₀_pos : 0 < ‖spatialGrad (spaceDensity f) x₀‖ ^ 2 := by
      have hd0 : (spatialGrad (spaceDensity f) x₀).ofLp 0 = -2 * Real.pi := by
        rw [hρ, spatialGrad_apply_coord, torusPartDeriv_coe, hu_lift,
          show (fun r : ℝ ↦ 2 + Real.cos (2 * Real.pi * Function.update
              (fun _ : Fin 2 ↦ (1 / 4 : ℝ)) 0 r 0)) =
            fun r : ℝ ↦ 2 + Real.cos (2 * Real.pi * r) from funext fun r ↦ by simp,
          (((hasDerivAt_id' (1 / 4 : ℝ)).const_mul (2 * Real.pi)).cos.const_add 2).deriv,
          show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; ring
      have hle_norm : ((spatialGrad (spaceDensity f) x₀).ofLp 0) ^ 2 ≤
          ‖spatialGrad (spaceDensity f) x₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
        linarith [sq_nonneg ((spatialGrad (spaceDensity f) x₀).ofLp 1)]
      linarith [hd0 ▸ hle_norm, sq_pos_of_ne_zero (by positivity : (-2 * Real.pi) ≠ 0)]
    exact hcont_g.isOpen_support.measure_pos volume ⟨x₀, hx₀_pos.ne'⟩
  refine ⟨f, u, 1, hf_sm, fun ξ ↦ div_pos (by linarith [hu_ge ξ.1]) Real.two_pi_pos, hu_sm,
    ⟨0, fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle), hu_ne⟩, zero_lt_one, hu_int_pos, ?_⟩
  rw [hloc.1, hloc.2.1, one_mul]; exact mul_pos hgrad_pos hu_int_pos

/-! ### Periodic concavity obstruction on `SpatialTorus` -/

/-- Global concavity of a periodic spatial potential `u : SpatialTorus → ℝ`. -/
def IsPeriodicConcave (u : SpatialTorus → ℝ) : Prop := ConcaveOn ℝ Set.univ (torusLift u)

theorem isPeriodicConcave_def :
    IsPeriodicConcave = fun u ↦ ConcaveOn ℝ Set.univ (torusLift u) := by rfl

@[simp, grind =]
theorem isPeriodicConcave_iff (u : SpatialTorus → ℝ) :
    IsPeriodicConcave u ↔ ConcaveOn ℝ Set.univ (torusLift u) := by rfl

/-- Periodic concavity obstruction: any continuous `IsPeriodicConcave` potential is constant. -/
theorem eq_const_of_isPeriodicConcave {u : SpatialTorus → ℝ}
    (hu : Continuous u) (hconc : IsPeriodicConcave u) : ∀ x y : SpatialTorus, u x = u y := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  have hlow : ∀ z : Fin 2 → ℝ, -M ≤ torusLift u z := fun z ↦ by
    rw [torusLift_apply]
    exact neg_le_of_abs_le (by simpa only [Real.norm_eq_abs] using hM _ (mem_univ _))
  have hle : ∀ a b : Fin 2 → ℝ, torusLift u a ≤ torusLift u b := fun a b ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ((torusLift u b + M) / ε)
    have hn_pos : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (by linarith [hlow b]) hε.le) hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    let c : Fin 2 → ℝ := ((n : ℝ) + 1) • b - (n : ℝ) • a
    have hcomb : ((n : ℝ) / ((n : ℝ) + 1)) • a + (1 / ((n : ℝ) + 1)) • c = b := by
      ext i; simp only [c, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hn1_pos.ne']; ring
    have hcv := hconc.2 (mem_univ a) (mem_univ c) (div_nonneg hn_pos.le hn1_pos.le)
      (div_nonneg zero_le_one hn1_pos.le) (by field_simp [hn1_pos.ne'])
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hcv
    have hmul : (n : ℝ) * torusLift u a + torusLift u c ≤ ((n : ℝ) + 1) * torusLift u b := by
      have h1 := mul_le_mul_of_nonneg_left hcv hn1_pos.le
      have h2 : ((n : ℝ) + 1) * (((n : ℝ) / ((n : ℝ) + 1)) * torusLift u a +
          (1 / ((n : ℝ) + 1)) * torusLift u c) = (n : ℝ) * torusLift u a + torusLift u c := by
        field_simp [hn1_pos.ne']
      linarith
    have hdiv : torusLift u a - torusLift u b ≤ (torusLift u b + M) / (n : ℝ) :=
      (le_div_iff₀' hn_pos).2 (by linarith [hlow c])
    have hlt_eps : (torusLift u b + M) / (n : ℝ) < ε := by
      rw [div_lt_iff₀ hn_pos]; rw [div_lt_iff₀ hε] at hn; linarith
    linarith
  intro x y; obtain ⟨zx, rfl⟩ := surjective_coe x; obtain ⟨zy, rfl⟩ := surjective_coe y
  rw [← torusLift_apply u zx, ← torusLift_apply u zy]; exact le_antisymm (hle zx zy) (hle zy zx)

/-- Mean-field gradient `∇_x (u ∗ ρ_g)` vanishes for continuous periodically concave `u`. -/
theorem spatialGrad_meanFieldPotential_eq_zero_of_isPeriodicConcave
    {u : SpatialTorus → ℝ} (hu : Continuous u) (hconc : IsPeriodicConcave u)
    (g : PhaseTorus → ℝ) (x : SpatialTorus) :
    spatialGrad (meanFieldPotential u g) x = 0 := by
  have hconst := eq_const_of_isPeriodicConcave hu hconc
  have hpot : meanFieldPotential u g = fun _ ↦ ∫ y : SpatialTorus, u 0 * spaceDensity g y :=
    funext fun z ↦ by
      rw [meanFieldPotential_apply, torusConv_apply]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp; rw [hconst (z - y) 0])
  ext i; rw [spatialGrad_apply_coord, hpot, torusPartDeriv_apply, deriv_const]; rfl

/-- Phase-space `(condition_u_1)` interaction integral vanishes for periodically concave `u`. -/
theorem phaseInteractionIntegral_eq_zero_of_isPeriodicConcave
    {u : SpatialTorus → ℝ} (hu : Continuous u) (hconc : IsPeriodicConcave u)
    (g : PhaseTorus → ℝ) :
    (∫ ξ : PhaseTorus, ⟪phaseGradX g ξ, spatialGrad (meanFieldPotential u g) ξ.1⟫) = 0 := by
  simp_rw [spatialGrad_meanFieldPotential_eq_zero_of_isPeriodicConcave hu hconc g,
    inner_zero_right, integral_zero]

/-- Vanishing of the mean-field interaction and `(condition_u_1)` functionals on mean-zero
perturbations for any continuous periodically concave `u : SpatialTorus → ℝ`. -/
theorem interactionIntegral_eq_zero_of_isPeriodicConcave
    {u : SpatialTorus → ℝ} (hu : Continuous u) (hconc : IsPeriodicConcave u)
    {g : PhaseTorus → ℝ} (hg : Continuous g) (hmean : (∫ ξ : PhaseTorus, g ξ) = 0) :
    (∀ x : SpatialTorus, meanFieldPotential u g x = 0) ∧
    (∫ x : SpatialTorus, spaceDensity g x * meanFieldPotential u g x) = 0 ∧
    (∫ ξ : PhaseTorus, ⟪phaseGradX g ξ, spatialGrad (meanFieldPotential u g) ξ.1⟫) = 0 ∧
    (∫ x : SpatialTorus,
      ⟪spatialGrad (spaceDensity g) x, spatialGrad (meanFieldPotential u g) x⟫) = 0 := by
  have hconst := eq_const_of_isPeriodicConcave hu hconc
  have hpot : ∀ x : SpatialTorus, meanFieldPotential u g x = 0 := fun x ↦ by
    rw [meanFieldPotential_apply, torusConv_apply,
      show (fun y : SpatialTorus ↦ u (x - y) * spaceDensity g y) =
          fun y ↦ u 0 * spaceDensity g y from funext fun y ↦ by rw [hconst (x - y) 0],
      integral_const_mul, integral_spaceDensity_eq hg, hmean, mul_zero]
  refine ⟨hpot, ?_, phaseInteractionIntegral_eq_zero_of_isPeriodicConcave hu hconc g, ?_⟩
  · simp_rw [hpot, mul_zero, integral_zero]
  · simp_rw [spatialGrad_meanFieldPotential_eq_zero_of_isPeriodicConcave hu hconc g,
      inner_zero_right, integral_zero]

/-! ### Refutation of the global local-limit identity for non-constant potentials -/

/-- Refutation of the global local-limit identity `u ∗ ρ = c ρ` for non-constant periodic
potentials: for any continuous non-constant `u : SpatialTorus → ℝ`, there is no constant
`c : ℝ` such that `torusConv u ρ x = c * ρ x` for all `C^∞` strictly positive `ρ`. -/
theorem not_localLimit_of_nonconst {u : SpatialTorus → ℝ} (hu : Continuous u)
    (hnonconst : ∃ x y : SpatialTorus, u x ≠ u y) :
    ¬ ∃ c : ℝ, ∀ ρ : SpatialTorus → ℝ, IsSmoothSpatial ⊤ ρ → (∀ x, 0 < ρ x) →
      ∀ x : SpatialTorus, torusConv u ρ x = c * ρ x := by
  rintro ⟨c, hc⟩
  obtain ⟨p, hp0, hup0⟩ : ∃ p : SpatialTorus, p ≠ 0 ∧ u p ≠ 0 := by
    by_contra! hall
    have hu0 : ∀ z : SpatialTorus, u z = 0 := fun z ↦ by
      by_cases hz : z = 0
      · subst hz
        let seq : ℕ → SpatialTorus := fun k i ↦
          if i = 0 then ((1 / ((k : ℝ) + 2) : ℝ) : UnitAddCircle) else 0
        have hseq_ne : ∀ k : ℕ, seq k ≠ 0 := fun k hk ↦ by
          have hk0 := congrFun hk 0; dsimp only [seq] at hk0; simp only [ite_true] at hk0
          obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 hk0
          rw [zsmul_eq_mul, mul_one] at hm
          have h1 : 0 < m := Int.cast_pos.1 (by rw [hm]; positivity)
          have h2 : m < 1 := Int.cast_lt.1 (by
            rw [hm, Int.cast_one, div_lt_one (by positivity)]; linarith)
          omega
        have htend : Tendsto seq atTop (𝓝 (0 : SpatialTorus)) := by
          refine tendsto_pi_nhds.2 fun i ↦ ?_
          fin_cases i
          · change Tendsto (fun k : ℕ ↦ ((1 / ((k : ℝ) + 2) : ℝ) : UnitAddCircle)) atTop (𝓝 0)
            rw [← QuotientAddGroup.mk_zero]
            exact (QuotientAddGroup.continuous_mk.tendsto 0).comp (tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
          · exact tendsto_const_nhds
        exact tendsto_nhds_unique (hu.continuousAt.tendsto.comp htend)
          ((tendsto_const_nhds (x := (0 : ℝ))).congr fun k ↦ (hall (seq k) (hseq_ne k)).symm)
      · exact hall z hz
    obtain ⟨x, y, hxy⟩ := hnonconst; exact hxy ((hu0 x).trans (hu0 y).symm)
  let b : SpatialTorus → ℝ := fun y ↦
    ((1 + (AddCircle.toCircle (y 0) : ℂ).re) / 2) * ((1 + (AddCircle.toCircle (y 1) : ℂ).re) / 2)
  have hb_cont : Continuous b := by
    have hc0 : ∀ i : Fin 2, Continuous fun y : SpatialTorus ↦
        (1 + (AddCircle.toCircle (y i) : ℂ).re) / 2 := fun i ↦ by continuity
    exact (hc0 0).mul (hc0 1)
  have hb_lift : torusLift b = fun z : Fin 2 → ℝ ↦
      ((1 + Real.cos (2 * Real.pi * z 0)) / 2) * ((1 + Real.cos (2 * Real.pi * z 1)) / 2) :=
    funext fun z ↦ by simp only [b, torusLift_apply, toCircle_unit_re_coe']
  have hb_fac : ∀ y : SpatialTorus, ∀ i : Fin 2,
      0 ≤ (1 + (AddCircle.toCircle (y i) : ℂ).re) / 2 ∧
      (1 + (AddCircle.toCircle (y i) : ℂ).re) / 2 ≤ 1 := fun y i ↦ by
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (y i); rw [← hr, toCircle_unit_re_coe']
    exact ⟨by linarith [Real.neg_one_le_cos (2 * Real.pi * r)],
      by linarith [Real.cos_le_one (2 * Real.pi * r)]⟩
  have hb_nn : ∀ y, 0 ≤ b y := fun y ↦ mul_nonneg (hb_fac y 0).1 (hb_fac y 1).1
  have hb_le1 : ∀ y, b y ≤ 1 := fun y ↦
    (mul_le_mul_of_nonneg_right (hb_fac y 0).2 (hb_fac y 1).1).trans (by linarith [(hb_fac y 1).2])
  have hb0 : b 0 = 1 := by
    simp only [b, show (0 : SpatialTorus) 0 = ((0 : ℝ) : UnitAddCircle) from rfl,
      show (0 : SpatialTorus) 1 = ((0 : ℝ) : UnitAddCircle) from rfl,
      toCircle_unit_re_coe', mul_zero, Real.cos_zero]; norm_num
  have hb_lt1 : ∀ y : SpatialTorus, y ≠ 0 → b y < 1 := fun y hy ↦ by
    by_contra! hge; have hbe : b y = 1 := le_antisymm (hb_le1 y) hge
    have hfac1 : ∀ i : Fin 2, (1 + (AddCircle.toCircle (y i) : ℂ).re) / 2 = 1 := fun i ↦ by
      match i with
      | ⟨0, _⟩ =>
        change (1 + (AddCircle.toCircle (y 0) : ℂ).re) / 2 = 1
        have hm := mul_le_mul_of_nonneg_left (hb_fac y 1).2 (hb_fac y 0).1
        change b y ≤ (1 + (AddCircle.toCircle (y 0) : ℂ).re) / 2 * 1 at hm
        linarith [(hb_fac y 0).2]
      | ⟨1, _⟩ =>
        change (1 + (AddCircle.toCircle (y 1) : ℂ).re) / 2 = 1
        have hm := mul_le_mul_of_nonneg_right (hb_fac y 0).2 (hb_fac y 1).1
        change b y ≤ 1 * ((1 + (AddCircle.toCircle (y 1) : ℂ).re) / 2) at hm
        linarith [(hb_fac y 1).2]
    apply hy; ext i
    have hre1 : (AddCircle.toCircle (y i) : ℂ).re = 1 := by linarith [hfac1 i]
    have hnorm := Circle.normSq_coe (AddCircle.toCircle (y i))
    rw [Complex.normSq_apply, ← sq, ← sq] at hnorm
    have him0 : (AddCircle.toCircle (y i) : ℂ).im = 0 := by nlinarith
    exact AddCircle.injective_toCircle one_ne_zero
      ((Subtype.ext (Complex.ext hre1 him0)).trans AddCircle.toCircle_zero.symm)
  have hb_conv : ∀ (k : ℕ) (x : SpatialTorus),
      torusConv u (fun y ↦ b y ^ k) x = c * b x ^ k := fun k x ↦ by
    have h1 : IsSmoothSpatial ⊤ (fun _ : SpatialTorus ↦ (1 : ℝ)) := by
      rw [isSmoothSpatial_iff, show torusLift (fun _ : SpatialTorus ↦ (1 : ℝ)) = fun _ ↦ 1 from
        funext fun _ ↦ torusLift_apply _ _]; exact contDiff_const
    have h2 : IsSmoothSpatial ⊤ (fun y ↦ 1 + b y ^ k) := by
      rw [isSmoothSpatial_iff, show torusLift (fun y ↦ 1 + b y ^ k) =
          fun z ↦ 1 + (torusLift b z) ^ k from funext fun z ↦ by simp only [torusLift_apply],
        hb_lift]
      refine contDiff_const.add (ContDiff.pow (ContDiff.mul ?_ ?_) k)
      · exact (contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul
          (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)))).div_const 2
      · exact (contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul
          (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)))).div_const 2
    have hux : Continuous fun y : SpatialTorus ↦ u (x - y) :=
      hu.comp ((continuous_const (y := x)).sub continuous_id)
    have hsplit : torusConv u (fun y ↦ 1 + b y ^ k) x =
        torusConv u (fun _ ↦ 1) x + torusConv u (fun y ↦ b y ^ k) x := by
      simp only [torusConv_apply, mul_add]
      exact integral_add (integrable_of_continuous_spatial (hux.mul (continuous_const (y := 1))))
        (integrable_of_continuous_spatial (hux.mul (hb_cont.pow k)))
    linarith [hc _ h1 (fun _ ↦ zero_lt_one) x,
      hc _ h2 (fun y ↦ by linarith [pow_nonneg (hb_nn y) k]) x]
  let U : Set SpatialTorus := {y | |u (p - y) - u p| < |u p| / 2}
  have hU_open : IsOpen U := isOpen_lt (continuous_abs.comp ((hu.comp
    ((continuous_const (y := p)).sub continuous_id)).sub continuous_const)) continuous_const
  have h0U : (0 : SpatialTorus) ∈ U := by simp [U, abs_pos.2 hup0]
  obtain ⟨γ, hγ0, hγ1, hbpγ, hUγ⟩ :
      ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧ b p ≤ γ ∧ ∀ y ∉ U, b y ≤ γ := by
    by_cases hne : (Uᶜ : Set SpatialTorus).Nonempty
    · obtain ⟨y₀, hy₀U, hy₀_max⟩ :=
        hU_open.isClosed_compl.isCompact.exists_isMaxOn hne hb_cont.continuousOn
      exact ⟨max (b p) (b y₀), le_max_of_le_left (hb_nn p),
        max_lt (hb_lt1 p hp0) (hb_lt1 y₀ fun h ↦ hy₀U (h ▸ h0U)), le_max_left _ _,
        fun y hy ↦ (hy₀_max hy).trans (le_max_right _ _)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨b p, hb_nn p, hb_lt1 p hp0, le_rfl,
        fun y hy ↦ absurd hy (Set.eq_empty_iff_forall_notMem.1 hne y)⟩
  obtain ⟨β, hγβ, hβ1⟩ : ∃ β : ℝ, γ < β ∧ β < 1 := ⟨(γ + 1) / 2, by linarith, by linarith⟩
  have hβ_pos : 0 < β := by linarith
  let W : Set SpatialTorus := U ∩ {y | β < b y}
  have hW_open : IsOpen W := hU_open.inter (isOpen_lt continuous_const hb_cont)
  have hopen : Measure.IsOpenPosMeasure (volume : Measure SpatialTorus) := by
    change Measure.IsOpenPosMeasure (volume : Measure (UnitAddTorus (Fin 2)))
    rw [volume_pi]; infer_instance
  have hW_pos : 0 < volume.real W := ENNReal.toReal_pos
    (hW_open.measure_pos volume ⟨0, h0U, by change β < b 0; rw [hb0]; exact hβ1⟩).ne'
    (measure_ne_top volume W)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (show Continuous fun y : SpatialTorus ↦ u (p - y) - u p from
      (hu.comp ((continuous_const (y := p)).sub continuous_id)).sub continuous_const).continuousOn
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_univ _))
  have hbound : ∀ k : ℕ, (|u p| / 2) * volume.real W ≤ (|c| + M) * (γ / β) ^ k := fun k ↦ by
    have hib : Integrable (fun y : SpatialTorus ↦ b y ^ k) volume :=
      integrable_of_continuous_spatial (hb_cont.pow k)
    have hlow_int : volume.real W * β ^ k ≤ ∫ y : SpatialTorus, b y ^ k := by
      calc volume.real W * β ^ k = ∫ _ in W, β ^ k := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ y in W, b y ^ k := setIntegral_mono_on (integrable_const _).integrableOn
            hib.integrableOn hW_open.measurableSet fun y hy ↦ pow_le_pow_left₀ hβ_pos.le hy.2.le k
        _ ≤ ∫ y : SpatialTorus, b y ^ k := setIntegral_le_integral hib
            (Filter.Eventually.of_forall fun y ↦ pow_nonneg (hb_nn y) k)
    have hid : (∫ y : SpatialTorus, u p * b y ^ k) =
        c * b p ^ k - ∫ y : SpatialTorus, (u (p - y) - u p) * b y ^ k := by
      have hi_diff : Integrable (fun y : SpatialTorus ↦ (u (p - y) - u p) * b y ^ k) volume :=
        integrable_of_continuous_spatial (((hu.comp ((continuous_const (y := p)).sub
          continuous_id)).sub continuous_const).mul (hb_cont.pow k))
      have hi_u : Integrable (fun y : SpatialTorus ↦ u (p - y) * b y ^ k) volume :=
        integrable_of_continuous_spatial
          ((hu.comp ((continuous_const (y := p)).sub continuous_id)).mul (hb_cont.pow k))
      rw [← hb_conv k p, torusConv_apply, ← integral_sub hi_u hi_diff]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; ring)
    have hpt_err : ∀ y : SpatialTorus,
        |u (p - y) - u p| * b y ^ k ≤ (|u p| / 2) * b y ^ k + M * γ ^ k := fun y ↦ by
      by_cases hy : y ∈ U
      · linarith [mul_le_mul_of_nonneg_right hy.le (pow_nonneg (hb_nn y) k),
          mul_nonneg hM_nn (pow_nonneg hγ0 k)]
      · have hMy : |u (p - y) - u p| ≤ M := hM y (mem_univ y)
        linarith [mul_le_mul hMy (pow_le_pow_left₀ (hb_nn y) (hUγ y hy) k)
          (pow_nonneg (hb_nn y) k) hM_nn,
          mul_nonneg (half_pos (abs_pos.2 hup0)).le (pow_nonneg (hb_nn y) k)]
    have herr_int : |∫ y : SpatialTorus, (u (p - y) - u p) * b y ^ k| ≤
        (|u p| / 2) * (∫ y : SpatialTorus, b y ^ k) + M * γ ^ k := by
      have hi_abs : Integrable (fun y : SpatialTorus ↦ |u (p - y) - u p| * b y ^ k) volume :=
        integrable_of_continuous_spatial ((((hu.comp ((continuous_const (y := p)).sub
          continuous_id)).sub continuous_const).abs).mul (hb_cont.pow k))
      calc |∫ y : SpatialTorus, (u (p - y) - u p) * b y ^ k|
          ≤ ∫ y : SpatialTorus, |(u (p - y) - u p) * b y ^ k| := abs_integral_le_integral_abs
        _ = ∫ y : SpatialTorus, |u (p - y) - u p| * b y ^ k :=
            integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
              dsimp only; rw [abs_mul, abs_of_nonneg (pow_nonneg (hb_nn y) k)])
        _ ≤ ∫ y : SpatialTorus, ((|u p| / 2) * b y ^ k + M * γ ^ k) :=
            integral_mono hi_abs ((hib.const_mul _).add (integrable_const _)) hpt_err
        _ = (|u p| / 2) * (∫ y : SpatialTorus, b y ^ k) + M * γ ^ k := by
            rw [integral_add (hib.const_mul _) (integrable_const _), integral_const_mul,
              integral_const, probReal_univ, smul_eq_mul, one_mul]
    have htri : |u p| * ∫ y : SpatialTorus, b y ^ k ≤
        |c| * γ ^ k + ((|u p| / 2) * (∫ y : SpatialTorus, b y ^ k) + M * γ ^ k) := by
      rw [show |u p| * ∫ y : SpatialTorus, b y ^ k = |∫ y : SpatialTorus, u p * b y ^ k| by
          rw [integral_const_mul, abs_mul, abs_of_nonneg (integral_nonneg fun y ↦
            pow_nonneg (hb_nn y) k)], hid]
      exact (abs_sub _ _).trans (add_le_add (by
        rw [abs_mul, abs_of_nonneg (pow_nonneg (hb_nn p) k)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hb_nn p) hbpγ k) (abs_nonneg c))
        herr_int)
    have hhalf : (|u p| / 2) * (volume.real W * β ^ k) ≤ (|c| + M) * γ ^ k := by
      linarith [mul_le_mul_of_nonneg_left hlow_int (half_pos (abs_pos.2 hup0)).le]
    calc (|u p| / 2) * volume.real W
        = ((|u p| / 2) * (volume.real W * β ^ k)) / β ^ k := by field_simp [(pow_pos hβ_pos k).ne']
      _ ≤ ((|c| + M) * γ ^ k) / β ^ k := div_le_div_of_nonneg_right hhalf (pow_pos hβ_pos k).le
      _ = (|c| + M) * (γ / β) ^ k := by rw [div_pow, mul_div_assoc]
  have htend : Tendsto (fun k : ℕ ↦ (|c| + M) * (γ / β) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := |c| + M)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hγ0 hβ_pos.le)
        ((div_lt_one hβ_pos).2 hγβ))
  linarith [ge_of_tendsto htend (Eventually.of_forall hbound),
    mul_pos (half_pos (abs_pos.2 hup0)) hW_pos]

/-- Phase-space version of `not_localLimit_of_nonconst`. -/
theorem not_meanFieldPotential_localLimit_of_nonconst {u : SpatialTorus → ℝ}
    (hu : Continuous u) (hnonconst : ∃ x y : SpatialTorus, u x ≠ u y) :
    ¬ ∃ c : ℝ, ∀ f : PhaseTorus → ℝ, IsSmoothPhase ⊤ f → (∀ ξ, 0 < f ξ) →
      ∀ x : SpatialTorus,
        meanFieldPotential u f x = (c * ∫ y : SpatialTorus, u y) * spaceDensity f x := by
  rintro ⟨c, hc⟩
  refine not_localLimit_of_nonconst hu hnonconst ⟨c * ∫ y : SpatialTorus, u y, ?_⟩
  intro ρ hρ_sm hρ_pos x
  let f : PhaseTorus → ℝ := fun ξ ↦ ρ ξ.1 / (2 * Real.pi)
  have hf_sm : IsSmoothPhase ⊤ f := by
    rw [isSmoothPhase_iff, show phaseLift f = fun q : (Fin 2 → ℝ) × ℝ ↦
        torusLift ρ q.1 / (2 * Real.pi) from funext fun q ↦ by
      simp only [f, phaseLift_apply, torusLift_apply]]
    exact (((isSmoothSpatial_iff ⊤ ρ).1 hρ_sm).comp contDiff_fst).div_const _
  have hsd : spaceDensity f = ρ := funext fun z ↦ by
    simp only [spaceDensity_apply, f, integral_const, volume_real_angleCircle_univ, smul_eq_mul]
    field_simp [Real.two_pi_pos.ne']
  have hfx := hc f hf_sm (fun ξ ↦ div_pos (hρ_pos ξ.1) Real.two_pi_pos) x
  rwa [meanFieldPotential_apply, hsd] at hfx

/-- Explicit smooth non-constant potential witnessing `not_localLimit_of_nonconst` and
`not_meanFieldPotential_localLimit_of_nonconst`. -/
theorem exists_nonconst_potential_not_localLimit :
    ∃ u : SpatialTorus → ℝ,
      IsSmoothSpatial ⊤ u ∧ (∃ x y : SpatialTorus, u x ≠ u y) ∧
      (¬ ∃ c : ℝ, ∀ ρ : SpatialTorus → ℝ, IsSmoothSpatial ⊤ ρ → (∀ x, 0 < ρ x) →
        ∀ x : SpatialTorus, torusConv u ρ x = c * ρ x) ∧
      (¬ ∃ c : ℝ, ∀ f : PhaseTorus → ℝ, IsSmoothPhase ⊤ f → (∀ ξ, 0 < f ξ) →
        ∀ x : SpatialTorus,
          meanFieldPotential u f x = (c * ∫ y : SpatialTorus, u y) * spaceDensity f x) := by
  let u : SpatialTorus → ℝ := fun x ↦ (AddCircle.toCircle (x 0) : ℂ).re
  let x₁ : SpatialTorus := fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)
  have hu_sm : IsSmoothSpatial ⊤ u := by
    rw [isSmoothSpatial_iff, show torusLift u = fun z : Fin 2 → ℝ ↦ Real.cos (2 * Real.pi * z 0)
      from funext fun z ↦ by simp only [u, torusLift_apply, toCircle_unit_re_coe']]
    exact Real.contDiff_cos.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0))
  have hu_ne : u 0 ≠ u x₁ := by
    have h0 : u 0 = 1 := by simp [u]
    have h1 : u x₁ = -1 := by
      dsimp only [u, x₁]
      rw [toCircle_unit_re_coe', show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
    linarith
  have hu_cont : Continuous u := by continuity
  exact ⟨u, hu_sm, ⟨0, x₁, hu_ne⟩, not_localLimit_of_nonconst hu_cont ⟨0, x₁, hu_ne⟩,
    not_meanFieldPotential_localLimit_of_nonconst hu_cont ⟨0, x₁, hu_ne⟩⟩

end Papers.arxiv_2110_07054
end
