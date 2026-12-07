module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Pham, Christopher Hoyle,
   "Reliability-based topology optimization under random-field material model",
   arXiv:2112.14802v1, https://arxiv.org/abs/2112.14802. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Stochastic.MomentChance.GaussianHalfspace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2112_14802.TopologyOpt
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2112_14802.HermiteSRS
import Papers.arxiv_2112_14802.KarhunenLoeve
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Distributions.Uniform.Quantile

/-!
# Inverse Reliability Analysis, SORA, and Isoprobabilistic Material Mapping

Formalization of Section 3.2.2 (Inverse reliability and SORA), the isoprobabilistic Young's
modulus transform in Section 3.2.4, and Section 5 reliability/DTO comparisons from Pham and Hoyle
(2021), *Reliability-based topology optimization under random-field material model*
(`arXiv:2112.14802v1`), under standard Lean axioms.

## Main declarations

- `youngsModulusIso`, `map_youngsModulusIso_gaussianReal`, `uniformYoungsModulus`,
  `uniformYoungsModulus_eq_youngsModulusIso`, `uniformYoungsModulus_mem_Ioo`,
  `hasLaw_uniformYoungsModulus`, `integral_uniformYoungsModulus`, `variance_uniformYoungsModulus`,
  `dto_failureProb_eq_one_half`: isoprobabilistic CDF/quantile transformation, uniform Young's
  modulus law, physical positivity, exact mean/variance, and DTO failure probability `1 / 2`.
- `mppSphere`, `pmaTargetVal`, `exists_isLeast_mppSphere`, `isLeast_affine_mppSphere`,
  `ria_iff_pma_affine`, `nonlinear_pma_feasible_ria_infeasible`: inverse reliability analysis on
  the $\beta$-sphere, exact RIA–PMA equivalence for affine limit states, and quadratic
  limit-state divergence between PMA and exact RIA.
- `IsRbtoPmaFeasible`, `IsLiteralRelia2Feasible`, `literal_relia2_infeasible_of_pma_ria_feasible`:
  repaired double-loop PMA formulation vs. literal almost-sure reading of Eq. (8).
- `IsSoraDtoStepFeasible`, `IsSoraStationary`, `IsSoraSequence`,
  `isGlobalMin_rbtoPma_of_soraStationary`, `sora_one_step_of_elementwise_min_modulus`,
  `isSoraStationary_planeStressTwoElemMesh`: SORA alternating scheme, fixed-point equivalence
  with double-loop PMA, one-step convergence under monotone modulus fields, and plane-stress
  mesh instantiation.

## Source correspondence

- `rbto.tex`, lines 132–150,
  lines 150–175, lines 205–223, and line 412 (DTO failure probability `0.5` / `β = 0`).

## Formalization Notes

- `rbto.tex` lines 133–140: the PMA problem states the limit-state constraint
  literally as $u_i^0 - u_i(\boldsymbol{\rho}, y) \ge 0$ with the random field $y$ unquantified,
  before lines 142–149 specify that $y$ is evaluated at the inverse-reliability MPP solving
  Eq. (9). Interpreting Eq. (8) literally as almost-sure nonnegativity forces
  probability-one feasibility (empty feasible set for unbounded Gaussian fields and worst-case
  $E \equiv a$ feasibility for bounded uniform fields), whereas at finite reliability $\beta > 0$
  admissible designs satisfying both RIA and the repaired PMA formulation fail with probability
  $\Phi(-\beta) > 0$.
-/

public section

namespace Papers.arxiv_2112_14802

open Matrix MeasureTheory PaperLib ProbabilityTheory Set
open scoped BigOperators MatrixOrder NNReal RealInnerProductSpace

/-! ### Isoprobabilistic Young's Modulus Transform and DTO Failure Probability `1 / 2` -/

section IsoprobabilisticModulus

/-- General isoprobabilistic Young's modulus transformation `F⁻¹(Φ(z))` mapping a standard normal
value `z` through the standard normal CDF and a target inverse CDF `invCdf`. -/
noncomputable def youngsModulusIso (invCdf : ℝ → ℝ) (z : ℝ) : ℝ := invCdf (cdf (gaussianReal 0 1) z)
/-- Definitional expansion of `youngsModulusIso`. -/
theorem youngsModulusIso_def (invCdf : ℝ → ℝ) (z : ℝ) :
    youngsModulusIso invCdf z = invCdf (cdf (gaussianReal 0 1) z) := by rfl
/-- Evaluation formula for `youngsModulusIso`. -/
@[simp, grind =] theorem youngsModulusIso_apply (invCdf : ℝ → ℝ) (z : ℝ) :
    youngsModulusIso invCdf z = invCdf (cdf (gaussianReal 0 1) z) := by rfl
/-- Exact probability pushforward of `youngsModulusIso ν.quantile` under `gaussianReal 0 1`:
for any probability measure `ν` on `ℝ`, `ν.quantile (Φ(Z))` has law `ν`. -/
theorem map_youngsModulusIso_gaussianReal (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (gaussianReal 0 1).map (youngsModulusIso ν.quantile) = ν := by
  let _ : NullSingletonClass (gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hcomp : youngsModulusIso ν.quantile = ν.quantile ∘ cdf (gaussianReal 0 1) := by rfl
  have hmeas_cdf : Measurable (cdf (gaussianReal 0 1)) := (cdf (gaussianReal 0 1)).mono.measurable
  rw [hcomp, ← Measure.map_map (Measure.measurable_quantile ν) hmeas_cdf,
    Measure.cdf_map_eq_volume_restrict, ← MeasureTheory.restrict_Ioo_eq_restrict_Icc,
    Measure.map_quantile_volume_Ioo]
/-- If `Y` has standard normal law `gaussianReal 0 1` under `P`, then
`youngsModulusIso ν.quantile ∘ Y` has exact law `ν` under `P`. -/
theorem hasLaw_youngsModulusIso {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    (hY : HasLaw Y (gaussianReal 0 1) P) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    HasLaw (fun ω ↦ youngsModulusIso ν.quantile (Y ω)) ν P := by
  have hmeas : Measurable (youngsModulusIso ν.quantile) :=
    (Measure.measurable_quantile ν).comp (cdf (gaussianReal 0 1)).mono.measurable
  refine ⟨hmeas.aemeasurable.comp_aemeasurable hY.aemeasurable, ?_⟩
  change Measure.map (youngsModulusIso ν.quantile ∘ Y) P = ν
  rw [← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hY.aemeasurable,
    hY.map_eq, map_youngsModulusIso_gaussianReal]
/-- Uniform-distribution isoprobabilistic Young's modulus map `a + (b - a) * Φ(z)`. -/
noncomputable def uniformYoungsModulus (a b z : ℝ) : ℝ := a + (b - a) * cdf (gaussianReal 0 1) z
/-- Definitional expansion of `uniformYoungsModulus`. -/
theorem uniformYoungsModulus_def (a b z : ℝ) :
    uniformYoungsModulus a b z = a + (b - a) * cdf (gaussianReal 0 1) z := by rfl
/-- Evaluation formula for `uniformYoungsModulus`. -/
@[simp, grind =] theorem uniformYoungsModulus_apply (a b z : ℝ) :
    uniformYoungsModulus a b z = a + (b - a) * cdf (gaussianReal 0 1) z := by rfl
/-- Measurability of `uniformYoungsModulus a b`. -/
@[fun_prop] theorem measurable_uniformYoungsModulus (a b : ℝ) :
    Measurable (uniformYoungsModulus a b) :=
  ((cdf (gaussianReal 0 1)).mono.measurable.const_mul _).const_add _
/-- Continuity of `uniformYoungsModulus a b`. -/
@[fun_prop] theorem continuous_uniformYoungsModulus (a b : ℝ) :
    Continuous (uniformYoungsModulus a b) := by
  have hcdf : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have hfun : uniformYoungsModulus a b = fun z ↦ a + (b - a) * cdf (gaussianReal 0 1) z := by rfl
  rw [hfun]; exact continuous_const.add (continuous_const.mul hcdf)
/-- For `a < b`, `uniformYoungsModulus a b` agrees with `youngsModulusIso` applied to the quantile
function of `TauCeti.Probability.uniformMeasure a b`. -/
theorem uniformYoungsModulus_eq_youngsModulusIso {a b : ℝ} (hab : a < b) (z : ℝ) :
    uniformYoungsModulus a b z =
      youngsModulusIso (TauCeti.Probability.uniformMeasure a b).quantile z := by
  have hmem : cdf (gaussianReal 0 1) z ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z⟩
  rw [youngsModulusIso_apply, TauCeti.Probability.quantile_uniformMeasure hab hmem,
    uniformYoungsModulus_apply]
/-- Strict bounds `a < uniformYoungsModulus a b z < b` whenever `a < b`. -/
theorem uniformYoungsModulus_mem_Ioo {a b : ℝ} (hab : a < b) (z : ℝ) :
    uniformYoungsModulus a b z ∈ Set.Ioo a b := by
  have hpos := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z
  have hlt := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [uniformYoungsModulus_apply]; exact ⟨by nlinarith, by nlinarith⟩
/-- Strict positivity of `uniformYoungsModulus a b z` whenever `0 ≤ a < b`. -/
theorem uniformYoungsModulus_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (z : ℝ) :
    0 < uniformYoungsModulus a b z := ha.trans_lt (uniformYoungsModulus_mem_Ioo hab z).1
/-- Strict monotonicity of `uniformYoungsModulus a b` when `a < b`. -/
theorem strictMono_uniformYoungsModulus {a b : ℝ} (hab : a < b) :
    StrictMono (uniformYoungsModulus a b) := by
  intro x y hxy
  rw [uniformYoungsModulus_apply, uniformYoungsModulus_apply]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcdf := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hxy
  nlinarith
/-- Symmetry value of `uniformYoungsModulus` at `z = 0`: `(a + b) / 2`. -/
theorem uniformYoungsModulus_zero (a b : ℝ) :
    uniformYoungsModulus a b 0 = (a + b) / 2 := by
  rw [uniformYoungsModulus_apply, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]; ring
/-- Reflection symmetry `uniformYoungsModulus a b (-z) = a + b - uniformYoungsModulus a b z`. -/
theorem uniformYoungsModulus_neg (a b z : ℝ) :
    uniformYoungsModulus a b (-z) = a + b - uniformYoungsModulus a b z := by
  rw [uniformYoungsModulus_apply, uniformYoungsModulus_apply,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg z]; ring
/-- Exact pushforward law `(gaussianReal 0 1).map (uniformYoungsModulus a b) = uniformMeasure a b`
whenever `a < b`. -/
theorem map_uniformYoungsModulus_gaussianReal {a b : ℝ} (hab : a < b) :
    (gaussianReal 0 1).map (uniformYoungsModulus a b) =
      TauCeti.Probability.uniformMeasure a b := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hfun : uniformYoungsModulus a b =
      youngsModulusIso (TauCeti.Probability.uniformMeasure a b).quantile :=
    funext fun z ↦ uniformYoungsModulus_eq_youngsModulusIso hab z
  rw [hfun, map_youngsModulusIso_gaussianReal]
/-- For `a < b` and standard normal `Y`, `uniformYoungsModulus a b ∘ Y` has exact law
`TauCeti.Probability.uniformMeasure a b`. -/
theorem hasLaw_uniformYoungsModulus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    {a b : ℝ} (hab : a < b) (hY : HasLaw Y (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ uniformYoungsModulus a b (Y ω)) (TauCeti.Probability.uniformMeasure a b) P := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hfun : (fun ω ↦ uniformYoungsModulus a b (Y ω)) =
      fun ω ↦ youngsModulusIso (TauCeti.Probability.uniformMeasure a b).quantile (Y ω) :=
    funext fun ω ↦ uniformYoungsModulus_eq_youngsModulusIso hab (Y ω)
  rw [hfun]; exact hasLaw_youngsModulusIso hY (TauCeti.Probability.uniformMeasure a b)
/-- Exact expectation `(a + b) / 2` of `uniformYoungsModulus a b (Y ω)` for `a < b` and
standard normal `Y`. -/
theorem integral_uniformYoungsModulus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    {a b : ℝ} (hab : a < b) (hY : HasLaw Y (gaussianReal 0 1) P) :
    ∫ ω, uniformYoungsModulus a b (Y ω) ∂P = (a + b) / 2 := by
  rw [(hasLaw_uniformYoungsModulus hab hY).integral_eq,
    TauCeti.Probability.integral_id_uniformMeasure hab]
/-- Exact variance `(b - a) ^ 2 / 12` of `uniformYoungsModulus a b (Y ω)` for `a < b` and
standard normal `Y`. -/
theorem variance_uniformYoungsModulus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    {a b : ℝ} (hab : a < b) (hY : HasLaw Y (gaussianReal 0 1) P) :
    variance (fun ω ↦ uniformYoungsModulus a b (Y ω)) P = (b - a) ^ 2 / 12 := by
  have hlaw := hasLaw_uniformYoungsModulus hab hY
  have hvar := variance_map aemeasurable_id hlaw.aemeasurable
  simp only [Function.id_comp, hlaw.map_eq] at hvar
  rw [← hvar, TauCeti.Probability.variance_id_uniformMeasure hab]

section DtoFailureProb

variable {Elem Dof : Type*} [Fintype Elem] [Fintype Dof] [DecidableEq Dof]

/-- Spatially uniform Young's modulus `E₀` factors out of `assembledStiffness`. -/
theorem assembledStiffness_const_modulus (M : ElasticMesh Elem Dof) (p : ℝ) (ρ : Elem → ℝ)
    (E₀ : ℝ) :
    assembledStiffness M p ρ (fun _ ↦ E₀) = E₀ • assembledStiffness M p ρ (fun _ ↦ 1) := by
  simp only [assembledStiffness_def M, simpModulus_def, mul_one, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [mul_comm (ρ e ^ p) E₀]

/-- Inverse homogeneity of `equilibriumDisp` with respect to a nonzero spatially uniform
Young's modulus `E₀` when `assembledStiffness M p ρ (fun _ ↦ 1)` is positive definite. -/
theorem equilibriumDisp_const_modulus (M : ElasticMesh Elem Dof) {p E₀ : ℝ}
    {ρ : Elem → ℝ} (hK : (assembledStiffness M p ρ (fun _ ↦ 1)).PosDef) (hE : E₀ ≠ 0)
    (f : Dof → ℝ) :
    equilibriumDisp M p ρ (fun _ ↦ E₀) f = E₀⁻¹ • equilibriumDisp M p ρ (fun _ ↦ 1) f := by
  let K1 := assembledStiffness M p ρ (fun _ ↦ 1)
  have hunit : IsUnit K1 := hK.isUnit
  have hinv_smul : (E₀ • K1)⁻¹ = E₀⁻¹ • K1⁻¹ := by
    let _ : Invertible K1 := hunit.invertible
    let _ : Invertible E₀ := invertibleOfNonzero hE
    have hmul : (E₀ • K1) * (E₀⁻¹ • K1⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hE, one_smul,
        Matrix.mul_inv_of_invertible]
    exact Matrix.inv_eq_right_inv hmul
  rw [equilibriumDisp_def, assembledStiffness_const_modulus, hinv_smul, Matrix.smul_mulVec,
    equilibriumDisp_def]

/-- Entrywise inverse homogeneity of `equilibriumDisp` in a spatially uniform Young's modulus
`E₀ ≠ 0`. -/
theorem equilibriumDisp_const_modulus_apply (M : ElasticMesh Elem Dof) {p E₀ : ℝ}
    {ρ : Elem → ℝ} (hK : (assembledStiffness M p ρ (fun _ ↦ 1)).PosDef) (hE : E₀ ≠ 0)
    (f : Dof → ℝ) (dof : Dof) :
    equilibriumDisp M p ρ (fun _ ↦ E₀) f dof =
      E₀⁻¹ * equilibriumDisp M p ρ (fun _ ↦ 1) f dof := by
  rw [equilibriumDisp_const_modulus M hK hE f, Pi.smul_apply, smul_eq_mul]

/-- Loaded-DOF displacement under a strictly positive single point load `Pi.single dof₀ c` is
strictly positive whenever `assembledStiffness` is positive definite. -/
theorem equilibriumDisp_single_pos (M : ElasticMesh Elem Dof) (p : ℝ) {ρ E : Elem → ℝ}
    (hK : (assembledStiffness M p ρ E).PosDef) (dof₀ : Dof) {c : ℝ} (hc : 0 < c) :
    0 < equilibriumDisp M p ρ E (Pi.single dof₀ c) dof₀ := by
  rw [equilibriumDisp_single_eq_inv_mul_compliance M p ρ E dof₀ hc.ne']
  have hne : Pi.single dof₀ c ≠ (0 : Dof → ℝ) := fun h ↦ by
    have h0 := congrFun h dof₀
    simp only [Pi.single_eq_same, Pi.zero_apply] at h0
    exact hc.ne' h0
  exact mul_pos (inv_pos.mpr hc) (structuralCompliance_pos M hK hne)

/-- **DTO failure probability = `1 / 2` (`β = 0`)**: when a design `ρ` has a tight deterministic
displacement constraint `u(ρ, (a + b) / 2)_{dof₀} = u0` at the mean modulus `(a + b) / 2` under a
strictly positive point load response, replacing the constant modulus by the uniform random field
`E(ω, e) = uniformYoungsModulus a b (Y ω)` (`0 < a < b`, `Y ∼ N(0, 1)`) yields exact failure
probability `1 / 2 = targetFailureProb 0`. -/
theorem dto_failureProb_eq_one_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : ElasticMesh Elem Dof) {p ρmin a b u0 : ℝ} (hp : 0 ≤ p) (hρmin : 0 < ρmin)
    (ha : 0 < a) (hab : a < b) {ρ : Elem → ℝ} (hρ : ∀ e, ρmin ≤ ρ e)
    {Y : Ω → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P) {f : Dof → ℝ} {dof₀ : Dof}
    (hu1 : 0 < equilibriumDisp M p ρ (fun _ ↦ 1) f dof₀)
    (htight : equilibriumDisp M p ρ (fun _ ↦ (a + b) / 2) f dof₀ = u0) :
    P.real {ω | dispLimitState M p u0 dof₀ f ρ (fun _ ↦ uniformYoungsModulus a b (Y ω)) < 0} =
        1 / 2 ∧
      P.real {ω | dispLimitState M p u0 dof₀ f ρ (fun _ ↦ uniformYoungsModulus a b (Y ω)) < 0} =
        targetFailureProb 0 := by
  have hK1 : (assembledStiffness M p ρ (fun _ ↦ 1)).PosDef :=
    assembledStiffness_posDef M hp hρmin zero_lt_one hρ (fun _ ↦ le_rfl)
  have hmean_pos : 0 < (a + b) / 2 := by linarith
  have hu0_eq : u0 = ((a + b) / 2)⁻¹ * equilibriumDisp M p ρ (fun _ ↦ 1) f dof₀ := by
    rw [← htight, equilibriumDisp_const_modulus_apply M hK1 hmean_pos.ne' f dof₀]
  have hevent :
      {ω | dispLimitState M p u0 dof₀ f ρ (fun _ ↦ uniformYoungsModulus a b (Y ω)) < 0} =
        {ω | Y ω < 0} := by
    ext ω
    have hEpos : 0 < uniformYoungsModulus a b (Y ω) := uniformYoungsModulus_pos ha.le hab (Y ω)
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, dispLimitState_lt_zero_iff,
      equilibriumDisp_const_modulus_apply M hK1 hEpos.ne' f dof₀, hu0_eq,
      mul_lt_mul_iff_left₀ hu1, inv_lt_inv₀ hmean_pos hEpos, ← uniformYoungsModulus_zero a b,
      (strictMono_uniformYoungsModulus hab).lt_iff_lt]
  have hprob : P.real {ω | Y ω < 0} = 1 / 2 := by
    have _ : NullSingletonClass (gaussianReal 0 1) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    rw [hY.measureReal_eq (p := fun y : ℝ ↦ y < 0) measurableSet_Iio,
      show {y : ℝ | y < 0} = Set.Iio 0 from rfl,
      measureReal_congr (Iio_ae_eq_Iic' (measure_singleton 0)), ← cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  rw [hevent, hprob, targetFailureProb_zero]
  exact ⟨rfl, rfl⟩

/-- Specialization of `dto_failureProb_eq_one_half` to any positive single point load
`f = Pi.single dof₀ c` (`0 < c`). -/
theorem dto_failureProb_single_eq_one_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : ElasticMesh Elem Dof) {p ρmin a b u0 c : ℝ} (hp : 0 ≤ p) (hρmin : 0 < ρmin)
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) {ρ : Elem → ℝ} (hρ : ∀ e, ρmin ≤ ρ e)
    {Y : Ω → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P) (dof₀ : Dof)
    (htight : equilibriumDisp M p ρ (fun _ ↦ (a + b) / 2) (Pi.single dof₀ c) dof₀ = u0) :
    P.real {ω | dispLimitState M p u0 dof₀ (Pi.single dof₀ c) ρ
        (fun _ ↦ uniformYoungsModulus a b (Y ω)) < 0} = 1 / 2 := by
  have hK1 : (assembledStiffness M p ρ (fun _ ↦ 1)).PosDef :=
    assembledStiffness_posDef M hp hρmin zero_lt_one hρ (fun _ ↦ le_rfl)
  exact (dto_failureProb_eq_one_half M hp hρmin ha hab hρ hY
    (equilibriumDisp_single_pos M p hK1 dof₀ hc) htight).1

end DtoFailureProb

end IsoprobabilisticModulus

/-! ### Inverse Reliability Analysis on the $\beta$-Sphere -/

section InverseReliabilitySphere

/-- The $\beta$-hypersphere `{ψ : EuclideanSpace ℝ (Fin n) | ‖ψ‖ = β}` in standard normal
coordinates. -/
def mppSphere (n : ℕ) (β : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {ψ | ‖ψ‖ = β}
/-- Definitional expansion of `mppSphere`. -/
theorem mppSphere_def (n : ℕ) (β : ℝ) :
    mppSphere n β = {ψ : EuclideanSpace ℝ (Fin n) | ‖ψ‖ = β} := by rfl
/-- Membership characterization for `mppSphere`. -/
@[simp, grind =] theorem mem_mppSphere_iff {n : ℕ} (β : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n)) : ψ ∈ mppSphere n β ↔ ‖ψ‖ = β := Iff.rfl
/-- `mppSphere n β` coincides with the metric sphere `Metric.sphere 0 β`. -/
theorem mppSphere_eq_metric_sphere (n : ℕ) (β : ℝ) :
    mppSphere n β = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) β := by ext ψ; simp [mppSphere_def]
/-- Compactness of `mppSphere n β` in finite-dimensional Euclidean space. -/
theorem isCompact_mppSphere (n : ℕ) (β : ℝ) : IsCompact (mppSphere n β) := by
  rw [mppSphere_eq_metric_sphere]; exact isCompact_sphere 0 β
private lemma norm_toLp_single {n : ℕ} (i : Fin n) (c : ℝ) :
    ‖(WithLp.toLp 2 (Pi.single i c) : EuclideanSpace ℝ (Fin n))‖ = |c| := by
  have hsq : ‖(WithLp.toLp 2 (Pi.single i c) : EuclideanSpace ℝ (Fin n))‖ ^ 2 = |c| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg c)).mp (by rw [hsq, sq_abs])
/-- Nonemptiness of `mppSphere n β` for `1 ≤ n` holds iff `0 ≤ β`. -/
theorem nonempty_mppSphere_iff {n : ℕ} (hn : 1 ≤ n) (β : ℝ) :
    (mppSphere n β).Nonempty ↔ 0 ≤ β := by
  constructor
  · rintro ⟨ψ, hψ⟩; rw [mem_mppSphere_iff] at hψ; exact hψ ▸ norm_nonneg ψ
  · intro hβ; refine ⟨WithLp.toLp 2 (Pi.single ⟨0, hn⟩ β), ?_⟩
    rw [mem_mppSphere_iff, norm_toLp_single, abs_of_nonneg hβ]
/-- Performance Measure Approach (PMA) target value `inf {g ψ | ‖ψ‖ = β}` on `mppSphere n β`. -/
noncomputable def pmaTargetVal {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ) : ℝ :=
  sInf (g '' mppSphere n β)
/-- Definitional expansion of `pmaTargetVal`. -/
theorem pmaTargetVal_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ) :
    pmaTargetVal g β = sInf (g '' mppSphere n β) := by rfl
/-- Existence of a most probable point (MPP) attaining the minimum performance value on
`mppSphere n β` for every continuous limit-state function `g` (`1 ≤ n`, `0 ≤ β`). -/
theorem exists_isLeast_mppSphere {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : 0 ≤ β)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) :
    ∃ ψ ∈ mppSphere n β, IsLeast (g '' mppSphere n β) (g ψ) := by
  obtain ⟨ψ, hψ, hmin⟩ := (isCompact_mppSphere n β).exists_isMinOn
    ((nonempty_mppSphere_iff hn β).mpr hβ) hg.continuousOn
  exact ⟨ψ, hψ, ⟨⟨ψ, hψ, rfl⟩, fun _ ⟨φ, hφ, h⟩ ↦ h ▸ hmin hφ⟩⟩
/-- When `IsLeast (g '' mppSphere n β) val`, `pmaTargetVal g β = val`. -/
theorem pmaTargetVal_eq_of_isLeast {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} {β val : ℝ}
    (hleast : IsLeast (g '' mppSphere n β) val) : pmaTargetVal g β = val := hleast.csInf_eq
/-- For continuous `g` (`1 ≤ n`, `0 ≤ β`), `0 ≤ pmaTargetVal g β` iff `0 ≤ g ψ` everywhere on
`mppSphere n β`. -/
theorem nonneg_pmaTargetVal_iff {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : 0 ≤ β)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) :
    0 ≤ pmaTargetVal g β ↔ ∀ ψ ∈ mppSphere n β, 0 ≤ g ψ := by
  obtain ⟨ψ, hψ, hleast⟩ := exists_isLeast_mppSphere hn hβ hg
  rw [pmaTargetVal_eq_of_isLeast hleast]
  exact ⟨fun h φ hφ ↦ h.trans (hleast.2 ⟨φ, hφ, rfl⟩), fun h ↦ h ψ hψ⟩
/-- Closed-form most probable point (MPP) `-(β / ‖v‖) • v` for an affine limit-state function
`ψ ↦ c + ⟪v, ψ⟫` (`v ≠ 0`). -/
noncomputable def affineMpp {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    EuclideanSpace ℝ (Fin n) := -(β / ‖v‖) • v
/-- Definitional expansion of `affineMpp`. -/
theorem affineMpp_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    affineMpp v β = -(β / ‖v‖) • v := by rfl
/-- For `v ≠ 0` and `0 ≤ β`, `affineMpp v β` lies on `mppSphere n β`. -/
theorem affineMpp_mem_mppSphere {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0)
    {β : ℝ} (hβ : 0 ≤ β) : affineMpp v β ∈ mppSphere n β := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [mem_mppSphere_iff, affineMpp_def, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (div_nonneg hβ hv_pos.le), div_mul_cancel₀ β hv_pos.ne']
/-- Value of `c + ⟪v, ψ⟫` at `affineMpp v β` (`v ≠ 0`) equals `c - β * ‖v‖`. -/
theorem affine_eval_affineMpp {n : ℕ} (c : ℝ) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0)
    (β : ℝ) : c + ⟪v, affineMpp v β⟫ = c - β * ‖v‖ := by
  have hv_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [affineMpp_def, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hv_ne]; ring
/-- Global optimality of `affineMpp v β` on `mppSphere n β` for `c + ⟪v, ψ⟫` (`v ≠ 0`,
`0 ≤ β`). -/
theorem isLeast_affine_mppSphere {n : ℕ} {c β : ℝ} (hβ : 0 ≤ β)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    IsLeast ((fun ψ ↦ c + ⟪v, ψ⟫) '' mppSphere n β) (c - β * ‖v‖) := by
  refine ⟨⟨affineMpp v β, affineMpp_mem_mppSphere hv hβ, affine_eval_affineMpp c hv β⟩, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩; rw [mem_mppSphere_iff] at hψ
  have hcs : |⟪v, ψ⟫| ≤ ‖v‖ * ‖ψ‖ := abs_real_inner_le_norm v ψ
  rw [hψ] at hcs; have hlo : -(β * ‖v‖) ≤ ⟪v, ψ⟫ := by linarith [(abs_le.mp hcs).1]
  linarith
/-- Uniqueness of the MPP on `mppSphere n β` for a non-constant affine limit state (`v ≠ 0`). -/
theorem eq_affineMpp_of_mem_mppSphere_of_eq {n : ℕ} {c β : ℝ}
    {v ψ : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (hψ : ψ ∈ mppSphere n β)
    (heq : c + ⟪v, ψ⟫ = c - β * ‖v‖) : ψ = affineMpp v β := by
  have hv_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hnorm : ‖ψ‖ = β := hψ
  have hinner : ⟪ψ, v⟫ = -(β * ‖v‖) := by rw [real_inner_comm]; linarith
  have hdiff : ψ - affineMpp v β = ψ + (β / ‖v‖) • v := by
    rw [affineMpp_def, neg_smul, sub_neg_eq_add]
  have hsq : ‖ψ - affineMpp v β‖ ^ 2 = 0 := by
    rw [hdiff, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hnorm, inner_smul_right, hinner,
      mul_pow, sq_abs]
    field_simp [hv_ne]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
/-- Exact PMA target value `c - β * ‖v‖` for any affine limit-state function (`1 ≤ n`,
`0 ≤ β`). -/
theorem pmaTargetVal_affine {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : 0 ≤ β) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    pmaTargetVal (fun ψ ↦ c + ⟪v, ψ⟫) β = c - β * ‖v‖ := by
  by_cases hv : v = 0
  · subst hv; obtain ⟨ψ₀, hψ₀⟩ := (nonempty_mppSphere_iff hn β).mpr hβ
    have himg : (fun ψ : EuclideanSpace ℝ (Fin n) ↦ c + ⟪(0 : EuclideanSpace ℝ (Fin n)), ψ⟫) ''
        mppSphere n β = {c} := by
      ext y; simp only [inner_zero_left, add_zero, mem_image, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨ψ₀, hψ₀, hy.symm⟩⟩
    rw [pmaTargetVal_def, himg, csInf_singleton, norm_zero, mul_zero, sub_zero]
  · exact pmaTargetVal_eq_of_isLeast (isLeast_affine_mppSphere hβ hv)
/-- `ChanceConstrained.gaussianReliabilityIndex (targetFailureProb β) = β`. -/
@[simp] theorem gaussianReliabilityIndex_targetFailureProb (β : ℝ) :
    ChanceConstrained.gaussianReliabilityIndex (targetFailureProb β) = β := by
  rw [ChanceConstrained.gaussianReliabilityIndex_def, targetFailureProb_def]
  have hmono : StrictMonoOn (cdf (gaussianReal 0 1)) (cdf (gaussianReal 0 1) ⁻¹' Ioo 0 1) :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _
  have hmem : cdf (gaussianReal 0 1) (-β) ∈ Ioo (0 : ℝ) 1 :=
    ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-β),
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (-β)⟩
  rw [Measure.quantile_cdf (gaussianReal 0 1) hmono hmem, neg_neg]

/-- **Exact RIA–PMA equivalence for affine limit states** under the standard normal law
`multivariateGaussian 0 1` (`1 ≤ n`, `0 ≤ β`). -/
theorem ria_iff_pma_affine {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : 0 ≤ β) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1).real {ψ | c + ⟪v, ψ⟫ < 0} ≤
        targetFailureProb β ↔
      0 ≤ pmaTargetVal (fun ψ ↦ c + ⟪v, ψ⟫) β := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := multivariateGaussian 0 1
  have hε : targetFailureProb β ∈ Ioo (0 : ℝ) 1 :=
    ⟨targetFailureProb_pos β, targetFailureProb_lt_one β⟩
  have hset : {ψ : EuclideanSpace ℝ (Fin n) | c + ⟪v, ψ⟫ < 0} =
      ({ψ : EuclideanSpace ℝ (Fin n) | -c + ⟪-v, ψ⟫ ≤ 0})ᶜ := by
    ext ψ; simp only [mem_ofPred_eq, mem_compl_iff, inner_neg_left, not_le]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hmeas : MeasurableSet {ψ : EuclideanSpace ℝ (Fin n) | -c + ⟪-v, ψ⟫ ≤ 0} :=
    measurableSet_le (by fun_prop) measurable_const
  have hcompl : μ.real {ψ | c + ⟪v, ψ⟫ < 0} = 1 - μ.real {ψ | -c + ⟪-v, ψ⟫ ≤ 0} := by
    rw [hset, probReal_compl_eq_one_sub hmeas]
  have hone : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (-v) = -v := by ext i; simp
  rw [hcompl, show 1 - μ.real {ψ | -c + ⟪-v, ψ⟫ ≤ 0} ≤ targetFailureProb β ↔
      1 - targetFailureProb β ≤ μ.real {ψ | -c + ⟪-v, ψ⟫ ≤ 0} from
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    ChanceConstrained.multivariateGaussian_halfspace_ge_iff 0 (-v) (-c) Matrix.PosSemidef.one hε,
    gaussianReliabilityIndex_targetFailureProb, inner_zero_right, add_zero,
    CFC.sqrt_one, hone, norm_neg, pmaTargetVal_affine hn hβ c v]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Smooth quadratic limit-state function `g(ψ) = 4 - ‖ψ‖ ^ 2` on `ℝ²` (`n = 2`), exact in the
`n = 2, p = 3` Hermite SRS basis, vanishing everywhere on `mppSphere 2 2`. -/
noncomputable def quadLimitState (ψ : EuclideanSpace ℝ (Fin 2)) : ℝ := 4 - ‖ψ‖ ^ 2

/-- Definitional expansion of `quadLimitState`. -/
theorem quadLimitState_def (ψ : EuclideanSpace ℝ (Fin 2)) :
    quadLimitState ψ = 4 - ‖ψ‖ ^ 2 := by rfl

/-- Coordinate representation `4 - ((ψ 0) ^ 2 + (ψ 1) ^ 2)` of `quadLimitState`. -/
theorem quadLimitState_eq_coords (ψ : EuclideanSpace ℝ (Fin 2)) :
    quadLimitState ψ = 4 - (ψ 0 ^ 2 + ψ 1 ^ 2) := by
  rw [quadLimitState_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]

/-- Continuity of `quadLimitState`. -/
@[fun_prop] theorem continuous_quadLimitState : Continuous quadLimitState := by
  have hfun : quadLimitState = fun ψ ↦ 4 - ‖ψ‖ ^ 2 := by rfl
  rw [hfun]; exact continuous_const.sub (continuous_norm.pow 2)

/-- `quadLimitState` vanishes identically on the radius-`2` sphere, so `pmaTargetVal = 0`. -/
theorem pmaTargetVal_quadLimitState : pmaTargetVal quadLimitState 2 = 0 := by
  have himg : quadLimitState '' mppSphere 2 2 = {0} := by
    ext y; simp only [mem_image, mem_mppSphere_iff, mem_singleton_iff]
    constructor
    · rintro ⟨ψ, hψ, rfl⟩; rw [quadLimitState_def, hψ]; norm_num
    · rintro rfl; refine ⟨WithLp.toLp 2 (Pi.single 0 (2 : ℝ)), ?_, ?_⟩
      · rw [norm_toLp_single, abs_of_nonneg (by norm_num)]
      · rw [quadLimitState_def, norm_toLp_single, abs_of_nonneg (by norm_num)]; norm_num
  rw [pmaTargetVal_def, himg, csInf_singleton]

/-- Nonzero Fréchet derivative of `quadLimitState` at every point of `mppSphere 2 2`. -/
theorem hasFDerivAt_quadLimitState (ψ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt quadLimitState (-(2 • (innerSL ℝ ψ))) ψ := by
  have h := (hasFDerivAt_const (4 : ℝ) ψ).sub (hasStrictFDerivAt_norm_sq ψ).hasFDerivAt
  rw [zero_sub] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- The Fréchet derivative of `quadLimitState` is nonzero everywhere on `mppSphere 2 2`. -/
theorem fderiv_quadLimitState_ne_zero {ψ : EuclideanSpace ℝ (Fin 2)}
    (hψ : ψ ∈ mppSphere 2 2) : -(2 • (innerSL ℝ ψ)) ≠ 0 := by
  intro h0
  have heval := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L ψ) h0
  simp only [neg_apply, smul_apply, innerSL_apply_apply, zero_apply, neg_eq_zero] at heval
  rw [real_inner_self_eq_norm_sq, (mem_mppSphere_iff 2 ψ).mp hψ] at heval
  norm_num at heval

/-- **Nonlinear FORM/PMA vs. exact RIA divergence counterexample**: `quadLimitState` on `ℝ²` is
PMA-feasible at `β = 2` (`0 ≤ pmaTargetVal quadLimitState 2`) yet strictly violates the exact RIA
chance constraint under `multivariateGaussian 0 1` (`targetFailureProb 2 < P(quadLimitState < 0)`).
-/
theorem nonlinear_pma_feasible_ria_infeasible :
    0 ≤ pmaTargetVal quadLimitState 2 ∧
      targetFailureProb 2 <
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).real
          {ψ | quadLimitState ψ < 0} := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 1
  have hpma : 0 ≤ pmaTargetVal quadLimitState 2 := by rw [pmaTargetVal_quadLimitState]
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {ψ | 2 < ψ 0}
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {ψ | ψ 0 < -2}
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  have hB_meas : MeasurableSet B := measurableSet_lt (by fun_prop) measurable_const
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun ψ hA hB ↦ by
    simp only [A, B, Set.mem_ofPred_eq] at hA hB; linarith
  have hsub : A ∪ B ⊆ {ψ | quadLimitState ψ < 0} := by
    intro ψ hψ; rw [Set.mem_ofPred_eq, quadLimitState_eq_coords, sub_lt_zero]
    have h0sq : 4 < ψ 0 ^ 2 := by
      rcases hψ with hA | hB
      · simp only [A, Set.mem_ofPred_eq] at hA; nlinarith
      · simp only [B, Set.mem_ofPred_eq] at hB; nlinarith
    linarith [sq_nonneg (ψ 1)]
  have hlaw0 : HasLaw (fun ψ : EuclideanSpace ℝ (Fin 2) ↦ ψ 0) (gaussianReal 0 1) μ :=
    hasLaw_klGaussianCoord ⟨aemeasurable_id, Measure.map_id⟩ 0
  have _ : NullSingletonClass (gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hB_prob : μ.real B = targetFailureProb 2 := by
    rw [show B = {ψ : EuclideanSpace ℝ (Fin 2) | ψ 0 < -2} from rfl,
      hlaw0.measureReal_eq (p := fun y : ℝ ↦ y < -2) measurableSet_Iio,
      show {y : ℝ | y < -2} = Set.Iio (-2) from rfl,
      measureReal_congr (Iio_ae_eq_Iic' (measure_singleton (-2))), ← cdf_eq_real,
      ← targetFailureProb_def]
  have hA_prob : μ.real A = targetFailureProb 2 := by
    rw [show A = {ψ : EuclideanSpace ℝ (Fin 2) | 2 < ψ 0} from rfl,
      hlaw0.measureReal_eq (p := fun y : ℝ ↦ 2 < y) measurableSet_Ioi,
      show {y : ℝ | 2 < y} = Set.Ioi 2 from rfl,
      TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero 2]
    simp [targetFailureProb_def]
  have hunion : μ.real (A ∪ B) = 2 * targetFailureProb 2 := by
    rw [measureReal_union hdisj hB_meas, hA_prob, hB_prob]; ring
  have hmono : μ.real (A ∪ B) ≤ μ.real {ψ | quadLimitState ψ < 0} := measureReal_mono hsub
  have hpos : 0 < targetFailureProb 2 := targetFailureProb_pos 2
  exact ⟨hpma, by linarith⟩

end InverseReliabilitySphere

/-! ### Repaired Double-Loop PMA vs. Literal Almost-Sure Eq. (8) -/

section PmaAndLiteralRelia2Erratum

section PmaDefinitions

variable {Elem Dof : Type*} [Fintype Elem] [Fintype Dof] [DecidableEq Dof]

/-- Repaired double-loop PMA RBTO feasibility: `0 < ρmin`, admissible density box, positive-definite
stiffness everywhere on each $\beta_i$-sphere, and nonnegative worst-case limit state. -/
def IsRbtoPmaFeasible {m n : ℕ} (M : ElasticMesh Elem Dof) (p ρmin : ℝ)
    (E_param : EuclideanSpace ℝ (Fin n) → Elem → ℝ) (f : Dof → ℝ)
    (dofIdx : Fin m → Dof) (u0 β : Fin m → ℝ) (ρ : Elem → ℝ) : Prop :=
  0 < ρmin ∧ IsAdmissibleDensity ρmin ρ ∧
    (∀ i : Fin m, ∀ ψ ∈ mppSphere n (β i), (assembledStiffness M p ρ (E_param ψ)).PosDef) ∧
    ∀ i : Fin m,
      0 ≤ pmaTargetVal (fun ψ ↦ dispLimitState M p (u0 i) (dofIdx i) f ρ (E_param ψ)) (β i)

/-- Definitional expansion of `IsRbtoPmaFeasible`. -/
theorem isRbtoPmaFeasible_def {m n : ℕ} (M : ElasticMesh Elem Dof) (p ρmin : ℝ)
    (E_param : EuclideanSpace ℝ (Fin n) → Elem → ℝ) (f : Dof → ℝ)
    (dofIdx : Fin m → Dof) (u0 β : Fin m → ℝ) (ρ : Elem → ℝ) :
    IsRbtoPmaFeasible M p ρmin E_param f dofIdx u0 β ρ =
      (0 < ρmin ∧ IsAdmissibleDensity ρmin ρ ∧
        (∀ i : Fin m, ∀ ψ ∈ mppSphere n (β i), (assembledStiffness M p ρ (E_param ψ)).PosDef) ∧
        ∀ i : Fin m, 0 ≤ pmaTargetVal
          (fun ψ ↦ dispLimitState M p (u0 i) (dofIdx i) f ρ (E_param ψ)) (β i)) := by rfl

/-- Characterization of `IsRbtoPmaFeasible`. -/
theorem isRbtoPmaFeasible_iff {m n : ℕ} (M : ElasticMesh Elem Dof) (p ρmin : ℝ)
    (E_param : EuclideanSpace ℝ (Fin n) → Elem → ℝ) (f : Dof → ℝ)
    (dofIdx : Fin m → Dof) (u0 β : Fin m → ℝ) (ρ : Elem → ℝ) :
    IsRbtoPmaFeasible M p ρmin E_param f dofIdx u0 β ρ ↔
      0 < ρmin ∧ IsAdmissibleDensity ρmin ρ ∧
        (∀ i : Fin m, ∀ ψ ∈ mppSphere n (β i), (assembledStiffness M p ρ (E_param ψ)).PosDef) ∧
        ∀ i : Fin m, 0 ≤ pmaTargetVal
          (fun ψ ↦ dispLimitState M p (u0 i) (dofIdx i) f ρ (E_param ψ)) (β i) := by rfl

/-- Optimal mesh volume of the double-loop PMA RBTO problem. -/
noncomputable def optimalRbtoPmaVolume {m n : ℕ} (M : ElasticMesh Elem Dof) (p ρmin : ℝ)
    (E_param : EuclideanSpace ℝ (Fin n) → Elem → ℝ) (f : Dof → ℝ)
    (dofIdx : Fin m → Dof) (u0 β : Fin m → ℝ) : ℝ :=
  sInf (meshVolume M '' {ρ | IsRbtoPmaFeasible M p ρmin E_param f dofIdx u0 β ρ})

/-- Definitional expansion of `optimalRbtoPmaVolume`. -/
theorem optimalRbtoPmaVolume_def {m n : ℕ} (M : ElasticMesh Elem Dof) (p ρmin : ℝ)
    (E_param : EuclideanSpace ℝ (Fin n) → Elem → ℝ) (f : Dof → ℝ)
    (dofIdx : Fin m → Dof) (u0 β : Fin m → ℝ) :
    optimalRbtoPmaVolume M p ρmin E_param f dofIdx u0 β =
      sInf (meshVolume M '' {ρ | IsRbtoPmaFeasible M p ρmin E_param f dofIdx u0 β ρ}) := by rfl

/-- Lower boundedness of the double-loop PMA feasible volume set. -/
theorem bddBelow_rbtoPmaVolume {m n : ℕ} (M : ElasticMesh Elem Dof) (p ρmin : ℝ)
    (E_param : EuclideanSpace ℝ (Fin n) → Elem → ℝ) (f : Dof → ℝ)
    (dofIdx : Fin m → Dof) (u0 β : Fin m → ℝ) :
    BddBelow (meshVolume M '' {ρ | IsRbtoPmaFeasible M p ρmin E_param f dofIdx u0 β ρ}) :=
  meshVolume_bddBelow_of_admissible M ρmin fun _ h ↦ h.2.1

/-- Continuity of `assembledStiffness` with respect to a continuous modulus family `E_param`. -/
theorem continuous_assembledStiffness {X : Type*} [TopologicalSpace X]
    (M : ElasticMesh Elem Dof) (p : ℝ) (ρ : Elem → ℝ) {E_param : X → Elem → ℝ}
    (hE : ∀ e, Continuous (fun x ↦ E_param x e)) :
    Continuous (fun x ↦ assembledStiffness M p ρ (E_param x)) := by
  have hfun : (fun x ↦ assembledStiffness M p ρ (E_param x)) =
      fun x ↦ ∑ e, (ρ e ^ p * E_param x e) • M.unitStiffness e := by
    ext x i j
    simp [assembledStiffness_def, simpModulus_def]
  rw [hfun]
  fun_prop

/-- Continuity of `equilibriumDisp` with respect to a uniformly positive continuous modulus family
`E_param`. -/
theorem continuous_equilibriumDisp {X : Type*} [TopologicalSpace X]
    (M : ElasticMesh Elem Dof) {p ρmin Emin : ℝ} (hp : 0 ≤ p) (hρmin : 0 < ρmin)
    (hEmin : 0 < Emin) {ρ : Elem → ℝ} (hρ : ∀ e, ρmin ≤ ρ e) {E_param : X → Elem → ℝ}
    (hE_lo : ∀ x e, Emin ≤ E_param x e) (hE_cont : ∀ e, Continuous (fun x ↦ E_param x e))
    (f : Dof → ℝ) :
    Continuous (fun x ↦ equilibriumDisp M p ρ (E_param x) f) := by
  have hK_cont : Continuous (fun x ↦ assembledStiffness M p ρ (E_param x)) :=
    continuous_assembledStiffness M p ρ hE_cont
  have hinv_cont : Continuous (fun x ↦ (assembledStiffness M p ρ (E_param x))⁻¹) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hposDef : (assembledStiffness M p ρ (E_param x)).PosDef :=
      assembledStiffness_posDef M hp hρmin hEmin hρ (hE_lo x)
    have hdet_ne : (assembledStiffness M p ρ (E_param x)).det ≠ 0 := hposDef.det_pos.ne'
    have hinv_eq : (fun y ↦ (assembledStiffness M p ρ (E_param y))⁻¹) =
        fun y ↦ ((assembledStiffness M p ρ (E_param y)).det)⁻¹ •
          (assembledStiffness M p ρ (E_param y)).adjugate := by
      ext y i j
      simp [Matrix.inv_def]
    rw [hinv_eq]
    have hdet_cont : ContinuousAt (fun y ↦ (assembledStiffness M p ρ (E_param y)).det) x :=
      hK_cont.matrix_det.continuousAt
    have hadj_cont : ContinuousAt (fun y ↦ (assembledStiffness M p ρ (E_param y)).adjugate) x :=
      hK_cont.matrix_adjugate.continuousAt
    exact (hdet_cont.inv₀ hdet_ne).smul hadj_cont
  have hmul : (fun x ↦ equilibriumDisp M p ρ (E_param x) f) =
      fun x ↦ (assembledStiffness M p ρ (E_param x))⁻¹ *ᵥ f := by
    ext x i
    rw [equilibriumDisp_def]
  rw [hmul, continuous_pi_iff]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  have hentry : ∀ j, Continuous (fun x ↦ (assembledStiffness M p ρ (E_param x))⁻¹ i j) := fun j ↦
    (continuous_apply j).comp ((continuous_apply i).comp hinv_cont)
  have hsum : ∀ s : Finset Dof,
      Continuous (fun x ↦ ∑ j ∈ s, (assembledStiffness M p ρ (E_param x))⁻¹ i j * f j) :=
    fun s ↦ Finset.induction_on s continuous_const fun j s hj hs ↦ by
      simp only [Finset.sum_insert hj]
      exact ((hentry j).mul continuous_const).add hs
  exact hsum Finset.univ

/-- Continuity of `dispLimitState` with respect to a uniformly positive continuous modulus family.
-/
theorem continuous_dispLimitState_param {X : Type*} [TopologicalSpace X]
    (M : ElasticMesh Elem Dof) {p ρmin Emin : ℝ} (hp : 0 ≤ p) (hρmin : 0 < ρmin)
    (hEmin : 0 < Emin) (u0 : ℝ) (dof : Dof) (f : Dof → ℝ) {ρ : Elem → ℝ} (hρ : ∀ e, ρmin ≤ ρ e)
    {E_param : X → Elem → ℝ} (hE_lo : ∀ x e, Emin ≤ E_param x e)
    (hE_cont : ∀ e, Continuous (fun x ↦ E_param x e)) :
    Continuous (fun x ↦ dispLimitState M p u0 dof f ρ (E_param x)) := by
  have hfun : (fun x ↦ dispLimitState M p u0 dof f ρ (E_param x)) =
      fun x ↦ u0 - equilibriumDisp M p ρ (E_param x) f dof := by ext x; rw [dispLimitState_def]
  rw [hfun]
  exact continuous_const.sub
    ((continuous_apply dof).comp (continuous_equilibriumDisp M hp hρmin hEmin hρ hE_lo hE_cont f))

/-- For any spatially varying symmetric random field `y` (`Measure.map (fun ω e ↦ -y ω e) P =
Measure.map y P`), a tight mean-modulus DTO design (`u(ρ, (a + b) / 2) = u0`) has non-strict
failure probability `P(g ≤ 0) ≥ 1 / 2` and strict safety probability `≤` strict failure
probability. -/
theorem dto_nonStrictFailureProb_ge_one_half_of_symm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : ElasticMesh Elem Dof) {p ρmin a b u0 c : ℝ}
    (hp : 0 ≤ p) (hρmin : 0 < ρmin) (ha : 0 < a) (hab : a < b) (hc : 0 ≤ c)
    {ρ : Elem → ℝ} (hρ : ∀ e, ρmin ≤ ρ e) (y : Ω → Elem → ℝ) (hy_meas : Measurable y)
    (hy_symm : Measure.map (fun ω e ↦ -y ω e) P = Measure.map y P) (dof₀ : Dof)
    (htight : equilibriumDisp M p ρ (fun _ ↦ (a + b) / 2) (Pi.single dof₀ c) dof₀ = u0) :
    let E : Ω → Elem → ℝ := fun ω e ↦ uniformYoungsModulus a b (y ω e)
    P.real {ω | 0 < dispLimitState M p u0 dof₀ (Pi.single dof₀ c) ρ (E ω)} ≤
        P.real {ω | dispLimitState M p u0 dof₀ (Pi.single dof₀ c) ρ (E ω) < 0} ∧
      1 / 2 ≤ P.real {ω | dispLimitState M p u0 dof₀ (Pi.single dof₀ c) ρ (E ω) ≤ 0} := by
  intro E
  let g : (Elem → ℝ) → ℝ := fun z ↦
    dispLimitState M p u0 dof₀ (Pi.single dof₀ c) ρ (fun e ↦ uniformYoungsModulus a b (z e))
  have hg_cont : Continuous g := continuous_dispLimitState_param M hp hρmin ha u0 dof₀
    (Pi.single dof₀ c) hρ (fun z e ↦ (uniformYoungsModulus_mem_Ioo hab (z e)).1.le)
    (fun e ↦ (continuous_uniformYoungsModulus a b).comp (continuous_apply e))
  have hconv := convexOn_equilibriumDisp_single_modulus M hp hρmin ha hρ dof₀ hc
  have hneg_imp : ∀ z : Elem → ℝ, 0 < g z → g (-z) < 0 := fun z hz ↦ by
    have hmid : (1 / 2 : ℝ) • (fun e ↦ uniformYoungsModulus a b (z e)) +
        (1 / 2 : ℝ) • (fun e ↦ uniformYoungsModulus a b ((-z) e)) = fun _ ↦ (a + b) / 2 := by
      ext e
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply,
        uniformYoungsModulus_neg a b (z e)]
      ring
    have hle := hconv.2 (fun e ↦ (uniformYoungsModulus_mem_Ioo hab (z e)).1.le)
      (fun e ↦ (uniformYoungsModulus_mem_Ioo hab ((-z) e)).1.le)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    dsimp only at hle
    rw [hmid, smul_eq_mul, smul_eq_mul, htight] at hle
    simp only [g, dispLimitState_def] at hz ⊢; linarith
  have hsafe_le : P.real {ω | 0 < g (y ω)} ≤ P.real {ω | g (y ω) < 0} := by
    have hsub : P.real {ω | 0 < g (y ω)} ≤ P.real {ω | g (-y ω) < 0} :=
      measureReal_mono fun ω hω ↦ hneg_imp (y ω) hω
    have hmap1 : (Measure.map (fun ω e ↦ -y ω e) P).real {z | g z < 0} =
        P.real {ω | g (-y ω) < 0} := by
      change (Measure.map (Neg.neg ∘ y) P).real (g ⁻¹' Iio 0) =
        P.real ((Neg.neg ∘ y) ⁻¹' (g ⁻¹' Iio 0))
      exact map_measureReal_apply (measurable_neg.comp hy_meas)
        (hg_cont.measurable measurableSet_Iio)
    have hmap2 : (Measure.map y P).real {z | g z < 0} = P.real {ω | g (y ω) < 0} := by
      change (Measure.map y P).real (g ⁻¹' Iio 0) = P.real (y ⁻¹' (g ⁻¹' Iio 0))
      exact map_measureReal_apply hy_meas (hg_cont.measurable measurableSet_Iio)
    rw [← hmap1, hy_symm, hmap2] at hsub; exact hsub
  have hcompl : P.real {ω | g (y ω) ≤ 0} = 1 - P.real {ω | 0 < g (y ω)} := by
    have hset : {ω | g (y ω) ≤ 0} = ({ω | 0 < g (y ω)})ᶜ := by ext ω; simp [not_lt]
    have hm : MeasurableSet {ω | 0 < g (y ω)} :=
      measurableSet_lt measurable_const (hg_cont.measurable.comp hy_meas)
    rw [hset, probReal_compl_eq_one_sub hm]
  have hle_le : P.real {ω | g (y ω) < 0} ≤ P.real {ω | g (y ω) ≤ 0} :=
    measureReal_mono fun ω h ↦ by simp only [Set.mem_ofPred_eq] at h ⊢; exact le_of_lt h
  exact ⟨hsafe_le, by linarith⟩

/-- Equivalence of `IsRbtoPmaFeasible` with sphere-wise nonnegativity of every limit state under
continuity and positivity (`1 ≤ n`, `0 ≤ β i`). -/
theorem isRbtoPmaFeasible_iff_forall_sphere {m n : ℕ} (hn : 1 ≤ n)
    (M : ElasticMesh Elem Dof) {p ρmin Emin : ℝ} (hp : 0 ≤ p) (hρmin : 0 < ρmin)
    (hEmin : 0 < Emin) {E_param : EuclideanSpace ℝ (Fin n) → Elem → ℝ}
    (hE_lo : ∀ ψ e, Emin ≤ E_param ψ e) (hE_cont : ∀ e, Continuous (fun ψ ↦ E_param ψ e))
    (f : Dof → ℝ) (dofIdx : Fin m → Dof) (u0 β : Fin m → ℝ) (hβ : ∀ i, 0 ≤ β i)
    {ρ : Elem → ℝ} :
    IsRbtoPmaFeasible M p ρmin E_param f dofIdx u0 β ρ ↔
      IsAdmissibleDensity ρmin ρ ∧
        ∀ i : Fin m, ∀ ψ ∈ mppSphere n (β i),
          0 ≤ dispLimitState M p (u0 i) (dofIdx i) f ρ (E_param ψ) := by
  constructor
  · rintro ⟨_, hρ, _, hpma⟩
    refine ⟨hρ, fun i ψ hψ ↦ ?_⟩
    have hg := continuous_dispLimitState_param M hp hρmin hEmin (u0 i) (dofIdx i) f
      (fun e ↦ ((isAdmissibleDensity_iff ρmin ρ).mp hρ e).1) hE_lo hE_cont
    exact (nonneg_pmaTargetVal_iff hn (hβ i) hg).mp (hpma i) ψ hψ
  · rintro ⟨hρ, hsph⟩
    refine ⟨hρmin, hρ, fun _ ψ _ ↦ assembledStiffness_posDef M hp hρmin hEmin
      (fun e ↦ ((isAdmissibleDensity_iff ρmin ρ).mp hρ e).1) (hE_lo ψ), fun i ↦ ?_⟩
    have hg := continuous_dispLimitState_param M hp hρmin hEmin (u0 i) (dofIdx i) f
      (fun e ↦ ((isAdmissibleDensity_iff ρmin ρ).mp hρ e).1) hE_lo hE_cont
    exact (nonneg_pmaTargetVal_iff hn (hβ i) hg).mpr (hsph i)

/-- Literal almost-sure reading of the unquantified PMA limit-state constraint with random modulus
`E`: requires `0 < ρmin`, density box admissibility, almost-sure PD stiffness, and
`0 ≤ dispLimitState M p (u0 i) (dofIdx i) f ρ (E ω)` almost surely under `P`. -/
def IsLiteralRelia2Feasible {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (M : ElasticMesh Elem Dof) (P : Measure Ω) (p ρmin : ℝ) (E : Ω → Elem → ℝ)
    (f : Dof → ℝ) (dofIdx : Fin m → Dof) (u0 : Fin m → ℝ) (ρ : Elem → ℝ) : Prop :=
  0 < ρmin ∧ IsAdmissibleDensity ρmin ρ ∧
    (∀ᵐ ω ∂P, (assembledStiffness M p ρ (E ω)).PosDef) ∧
    ∀ i : Fin m, ∀ᵐ ω ∂P, 0 ≤ dispLimitState M p (u0 i) (dofIdx i) f ρ (E ω)

/-- Definitional expansion of `IsLiteralRelia2Feasible`. -/
theorem isLiteralRelia2Feasible_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (M : ElasticMesh Elem Dof) (P : Measure Ω) (p ρmin : ℝ) (E : Ω → Elem → ℝ)
    (f : Dof → ℝ) (dofIdx : Fin m → Dof) (u0 : Fin m → ℝ) (ρ : Elem → ℝ) :
    IsLiteralRelia2Feasible M P p ρmin E f dofIdx u0 ρ =
      (0 < ρmin ∧ IsAdmissibleDensity ρmin ρ ∧
        (∀ᵐ ω ∂P, (assembledStiffness M p ρ (E ω)).PosDef) ∧
        ∀ i : Fin m, ∀ᵐ ω ∂P, 0 ≤ dispLimitState M p (u0 i) (dofIdx i) f ρ (E ω)) := by rfl

/-- Characterization of `IsLiteralRelia2Feasible`. -/
theorem isLiteralRelia2Feasible_iff {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (M : ElasticMesh Elem Dof) (P : Measure Ω) (p ρmin : ℝ) (E : Ω → Elem → ℝ)
    (f : Dof → ℝ) (dofIdx : Fin m → Dof) (u0 : Fin m → ℝ) (ρ : Elem → ℝ) :
    IsLiteralRelia2Feasible M P p ρmin E f dofIdx u0 ρ ↔
      0 < ρmin ∧ IsAdmissibleDensity ρmin ρ ∧
        (∀ᵐ ω ∂P, (assembledStiffness M p ρ (E ω)).PosDef) ∧
        ∀ i : Fin m, ∀ᵐ ω ∂P, 0 ≤ dispLimitState M p (u0 i) (dofIdx i) f ρ (E ω) := by rfl

/-- Any design satisfying `IsLiteralRelia2Feasible` has zero failure probability (`P_f = 0`). -/
theorem failureProb_eq_zero_of_isLiteralRelia2Feasible {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {M : ElasticMesh Elem Dof} {P : Measure Ω} {p ρmin : ℝ} {E : Ω → Elem → ℝ}
    {f : Dof → ℝ} {dofIdx : Fin m → Dof} {u0 : Fin m → ℝ} {ρ : Elem → ℝ}
    (hlit : IsLiteralRelia2Feasible M P p ρmin E f dofIdx u0 ρ) (i : Fin m) :
    P.real {ω | dispLimitState M p (u0 i) (dofIdx i) f ρ (E ω) < 0} = 0 := by
  have hnull : P {ω | dispLimitState M p (u0 i) (dofIdx i) f ρ (E ω) < 0} = 0 :=
    measure_mono_null (fun ω (hω : dispLimitState M p (u0 i) (dofIdx i) f ρ (E ω) < 0) ↦
      not_le.mpr hω) (ae_iff.mp (hlit.2.2.2 i))
  rw [Measure.real, hnull, ENNReal.toReal_zero]

end PmaDefinitions

section ErratumDisproofs

/-- For any non-constant affine Gaussian limit state `c + ⟪v, ψ⟫` (`v ≠ 0`) under
`multivariateGaussian 0 1`, almost-sure nonnegativity fails. -/
theorem not_ae_nonneg_affine_of_ne_zero {n : ℕ} (c : ℝ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    ¬ ∀ᵐ ψ ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1), 0 ≤ c + ⟪v, ψ⟫ := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := multivariateGaussian 0 1
  intro hae
  have hnull : μ {ψ | c + ⟪v, ψ⟫ < 0} = 0 :=
    measure_mono_null (fun ψ (hψ : c + ⟪v, ψ⟫ < 0) ↦ not_le.mpr hψ) (ae_iff.mp hae)
  have hmap : μ.map (fun ψ ↦ ⟪v, ψ⟫) = gaussianReal 0 (‖v‖ ^ 2).toNNReal := by
    have hinner := TauCeti.Probability.map_inner_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) v Matrix.PosSemidef.one
    have hone : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by ext i; simp
    have hquad : ⟪v, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v⟫ = ‖v‖ ^ 2 := by
      rw [hone, real_inner_self_eq_norm_sq]
    rw [inner_zero_right, hquad] at hinner; exact hinner
  have hv_sq_ne : (‖v‖ ^ 2).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact sq_pos_iff.mpr (norm_ne_zero_iff.mpr hv)
  have hpos : 0 < (gaussianReal 0 (‖v‖ ^ 2).toNNReal).real (Iio (-c)) :=
    TauCeti.Probability.measureReal_gaussianReal_pos 0 hv_sq_ne
      (l := (⊥ : EReal)) (r := ((-c : ℝ) : EReal)) (EReal.bot_lt_coe (-c))
      fun _ hx ↦ EReal.coe_lt_coe_iff.mp hx.2
  have hmeas : Measurable (fun ψ : EuclideanSpace ℝ (Fin n) ↦ ⟪v, ψ⟫) := by fun_prop
  have hpre : (fun ψ : EuclideanSpace ℝ (Fin n) ↦ ⟪v, ψ⟫) ⁻¹' Iio (-c) =
      {ψ | c + ⟪v, ψ⟫ < 0} := by
    ext ψ; simp only [mem_preimage, mem_Iio, mem_ofPred_eq]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hzero : (gaussianReal 0 (‖v‖ ^ 2).toNNReal).real (Iio (-c)) = 0 := by
    rw [← hmap, map_measureReal_apply hmeas measurableSet_Iio, hpre, Measure.real, hnull,
      ENNReal.toReal_zero]
  linarith

/-- Two-mode uniform KL modulus field `E(ψ, e) = uniformYoungsModulus a b (klTruncatedField ...)`
with equal eigenvalues `1 / 2` and constant modes `1`, giving an exact `N(0, 1)` KL projection
along `![√(1 / 2), √(1 / 2)]`. -/
noncomputable def twoModeUniformKlField {Elem : Type*} (a b : ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2)) (e : Elem) : ℝ :=
  uniformYoungsModulus a b
    (klTruncatedField (fun _ ↦ 0) ![1 / 2, 1 / 2] (fun i φ ↦ φ i) ![fun _ ↦ 1, fun _ ↦ 1] ψ e)

/-- Unit diagonal direction `WithLp.toLp 2 ![√(1 / 2), √(1 / 2)]` in `EuclideanSpace ℝ (Fin 2)`.
-/
noncomputable def unitDiag2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![√(1 / 2), √(1 / 2)]

/-- Definitional expansion of `unitDiag2`. -/
theorem unitDiag2_def : unitDiag2 = WithLp.toLp 2 ![√(1 / 2), √(1 / 2)] := by rfl

/-- Unit Euclidean norm `‖unitDiag2‖ = 1`. -/
theorem norm_unitDiag2 : ‖unitDiag2‖ = 1 := by
  have hsq : ‖unitDiag2‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [unitDiag2_def, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

private lemma twoModeUniformKlField_eq {Elem : Type*} (a b : ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2)) (e : Elem) :
    twoModeUniformKlField a b ψ e = uniformYoungsModulus a b ⟪unitDiag2, ψ⟫ := by
  rw [twoModeUniformKlField, klTruncatedField_apply, Fin.sum_univ_two]
  simp only [zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, unitDiag2_def,
    Fin.sum_univ_two]
  exact congrArg (uniformYoungsModulus a b) (by ring)

private lemma continuous_twoModeUniformKlField {Elem : Type*} (a b : ℝ) (e : Elem) :
    Continuous (fun ψ ↦ twoModeUniformKlField a b ψ e) := by
  simp_rw [twoModeUniformKlField_eq]
  exact (continuous_uniformYoungsModulus a b).comp
    (continuous_inner.comp (continuous_const.prodMk continuous_id))

private lemma hasLaw_inner_unitDiag2 :
    HasLaw (fun ψ : EuclideanSpace ℝ (Fin 2) ↦ ⟪unitDiag2, ψ⟫) (gaussianReal 0 1)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  refine ⟨(by fun_prop : Measurable fun ψ ↦ ⟪unitDiag2, ψ⟫).aemeasurable, ?_⟩
  have hinner := TauCeti.Probability.map_inner_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 2)) unitDiag2 Matrix.PosSemidef.one
  have hone : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin unitDiag2 = unitDiag2 := by ext i; simp
  have hquad : ⟪unitDiag2, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin unitDiag2⟫ = 1 := by
    rw [hone, real_inner_self_eq_norm_sq, norm_unitDiag2, one_pow]
  rw [inner_zero_right, hquad, Real.toNNReal_one] at hinner; exact hinner

/-- For `twoModeUniformKlField a b` (`0 < a < b`) on any `ElasticMesh` with single positive load,
any design satisfying the almost-sure PMA reading is necessarily DTO-feasible at the worst-case
lower modulus `E ≡ a` (reliability `1` / `β = ∞`). -/
theorem isDtoFeasible_lower_of_isLiteralRelia2Feasible {Elem Dof : Type*}
    [Fintype Elem] [Fintype Dof] [DecidableEq Dof]
    (M : ElasticMesh Elem Dof) {p ρmin a b u0 c : ℝ} (hp : 0 ≤ p) (hρmin : 0 < ρmin)
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (dof₀ : Dof) {ρ : Elem → ℝ}
    (hlit : IsLiteralRelia2Feasible M (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1)
      p ρmin (twoModeUniformKlField a b) (Pi.single dof₀ c) ![dof₀] ![u0] ρ) :
    IsDtoFeasible M p ρmin (fun _ ↦ a) (Pi.single dof₀ c) ![dof₀] ![u0] ρ := by
  refine (isDtoFeasible_iff_of_modulus_lower M hp hρmin ha (fun _ ↦ le_rfl)
    (Pi.single dof₀ c) ![dof₀] ![u0] ρ).mpr ⟨hlit.2.1, fun i ↦ ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0
  have hK1 : (assembledStiffness M p ρ (fun _ ↦ 1)).PosDef :=
    assembledStiffness_posDef M hp hρmin zero_lt_one
      (fun e ↦ ((isAdmissibleDensity_iff ρmin ρ).mp hlit.2.1 e).1) (fun _ ↦ le_rfl)
  let u1 := equilibriumDisp M p ρ (fun _ ↦ 1) (Pi.single dof₀ c) dof₀
  have hu1_pos : 0 < u1 := equilibriumDisp_single_pos M p hK1 dof₀ hc
  have hbound : ∀ R : ℝ, ((uniformYoungsModulus a b R)⁻¹ * u1) ≤ u0 := by
    intro R
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {ψ | ⟪unitDiag2, ψ⟫ < R}
    have hS_pos : 0 < (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).real S := by
      rw [show S = {ψ | ⟪unitDiag2, ψ⟫ < R} from rfl,
        hasLaw_inner_unitDiag2.measureReal_eq (p := fun y : ℝ ↦ y < R) measurableSet_Iio]
      exact TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
        (l := (⊥ : EReal)) (r := ((R : ℝ) : EReal)) (EReal.bot_lt_coe R)
        fun _ hx ↦ EReal.coe_lt_coe_iff.mp hx.2
    have hnot : ¬ (S ⊆ {ψ | ¬ 0 ≤ dispLimitState M p u0 dof₀ (Pi.single dof₀ c) ρ
        (twoModeUniformKlField a b ψ)}) := by
      intro hsub
      have hnull : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1) S = 0 :=
        measure_mono_null hsub (ae_iff.mp (hlit.2.2.2 0))
      rw [Measure.real, hnull, ENNReal.toReal_zero] at hS_pos; exact lt_irrefl 0 hS_pos
    rw [Set.not_subset] at hnot
    obtain ⟨ψ, hψS, hψ_good⟩ := hnot
    simp only [Set.mem_ofPred_eq, not_not, dispLimitState_nonneg_iff] at hψ_good
    have hE_eq : twoModeUniformKlField (Elem := Elem) a b ψ =
        fun _ ↦ uniformYoungsModulus a b ⟪unitDiag2, ψ⟫ :=
      funext fun e ↦ twoModeUniformKlField_eq a b ψ e
    have hE_pos : 0 < uniformYoungsModulus a b ⟪unitDiag2, ψ⟫ :=
      uniformYoungsModulus_pos ha.le hab _
    rw [hE_eq, equilibriumDisp_const_modulus_apply M hK1 hE_pos.ne' (Pi.single dof₀ c) dof₀]
      at hψ_good
    have hlt : uniformYoungsModulus a b ⟪unitDiag2, ψ⟫ < uniformYoungsModulus a b R :=
      strictMono_uniformYoungsModulus hab hψS
    have hinv : (uniformYoungsModulus a b R)⁻¹ < (uniformYoungsModulus a b ⟪unitDiag2, ψ⟫)⁻¹ :=
      inv_strictAnti₀ hE_pos hlt
    exact (mul_le_mul_iff_left₀ hu1_pos).mpr hinv.le |>.trans hψ_good
  have htend : Filter.Tendsto (fun R : ℝ ↦ (uniformYoungsModulus a b R)⁻¹ * u1)
      Filter.atBot (nhds (a⁻¹ * u1)) := by
    have hcdf_bot : Filter.Tendsto (cdf (gaussianReal 0 1)) Filter.atBot (nhds 0) :=
      tendsto_cdf_atBot (gaussianReal 0 1)
    have hE_bot : Filter.Tendsto (uniformYoungsModulus a b) Filter.atBot (nhds a) := by
      have hfun : uniformYoungsModulus a b = fun z ↦ a + (b - a) * cdf (gaussianReal 0 1) z := rfl
      rw [hfun]; simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hcdf_bot)
    exact (hE_bot.inv₀ ha.ne').mul_const u1
  rw [Matrix.cons_val_fin_one, equilibriumDisp_const_modulus_apply M hK1 ha.ne'
    (Pi.single dof₀ c) dof₀]
  exact le_of_tendsto htend (Filter.Eventually.of_forall hbound)

/-- **Erratum counterexample for the unquantified PMA limit-state constraint**: on any `ElasticMesh`
with `0 < a < b`, `0 < β`, `0 < ρmin ≤ 1`, and positive point load `Pi.single dof₀ c`, taking `u0`
tight at the `β`-sphere minimum modulus `E_pma = uniformYoungsModulus a b (-β)` makes the design
`ρ ≡ 1` simultaneously feasible for both repaired PMA (`IsRbtoPmaFeasible`) and RIA
(`IsRbtoRiaFeasible` with exact failure probability `targetFailureProb β > 0`), while **no**
admissible design satisfies the literal almost-sure reading `IsLiteralRelia2Feasible`. -/
theorem literal_relia2_infeasible_of_pma_ria_feasible {Elem Dof : Type*}
    [Fintype Elem] [Fintype Dof] [DecidableEq Dof]
    (M : ElasticMesh Elem Dof) {p ρmin a b β c : ℝ} (hp : 0 ≤ p) (hρmin : 0 < ρmin)
    (hρ1 : ρmin ≤ 1) (ha : 0 < a) (hab : a < b) (hβ : 0 < β) (hc : 0 < c) (dof₀ : Dof) :
    let E_param := twoModeUniformKlField (Elem := Elem) a b
    let u0 := (uniformYoungsModulus a b (-β))⁻¹ *
      equilibriumDisp M p (fun _ ↦ 1) (fun _ ↦ 1) (Pi.single dof₀ c) dof₀
    let f := Pi.single dof₀ c
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1
    IsRbtoPmaFeasible M p ρmin E_param f ![dof₀] ![u0] ![β] (fun _ ↦ 1) ∧
      IsRbtoRiaFeasible M μ p ρmin E_param f ![dof₀] ![u0] ![targetFailureProb β]
        (fun _ ↦ 1) ∧
      μ.real {ψ | dispLimitState M p u0 dof₀ f (fun _ ↦ 1) (E_param ψ) < 0} =
        targetFailureProb β ∧
      (0 < μ.real {ψ | dispLimitState M p u0 dof₀ f (fun _ ↦ 1) (E_param ψ) < 0}) ∧
      (∀ ρ : Elem → ℝ, ¬ IsLiteralRelia2Feasible M μ p ρmin E_param f ![dof₀] ![u0] ρ) := by
  intro E_param u0 f μ
  have hK1 : (assembledStiffness M p (fun _ ↦ 1) (fun _ ↦ 1)).PosDef :=
    assembledStiffness_posDef M hp zero_lt_one zero_lt_one (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  have hu1_pos : 0 < equilibriumDisp M p (fun _ ↦ 1) (fun _ ↦ 1) f dof₀ :=
    equilibriumDisp_single_pos M p hK1 dof₀ hc
  have hEpma_pos : 0 < uniformYoungsModulus a b (-β) := uniformYoungsModulus_pos ha.le hab (-β)
  have hE_lo : ∀ ψ e, a ≤ E_param ψ e := fun ψ e ↦ (uniformYoungsModulus_mem_Ioo hab _).1.le
  have hρ_adm : IsAdmissibleDensity ρmin (fun _ : Elem ↦ (1 : ℝ)) := isAdmissibleDensity_one hρ1
  have hpma : IsRbtoPmaFeasible M p ρmin E_param f ![dof₀] ![u0] ![β] (fun _ ↦ 1) := by
    refine (isRbtoPmaFeasible_iff_forall_sphere (by norm_num) M hp hρmin ha hE_lo
      (continuous_twoModeUniformKlField a b) f ![dof₀] ![u0] ![β]
      (fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; exact hβ.le)).mpr
        ⟨hρ_adm, fun i ψ hψ ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [Matrix.cons_val_fin_one, Matrix.cons_val_fin_one, dispLimitState_nonneg_iff]
    have hE_eq : E_param ψ = fun _ ↦ uniformYoungsModulus a b ⟪unitDiag2, ψ⟫ :=
      funext fun e ↦ twoModeUniformKlField_eq a b ψ e
    have hE_pos : 0 < uniformYoungsModulus a b ⟪unitDiag2, ψ⟫ :=
      uniformYoungsModulus_pos ha.le hab _
    rw [hE_eq, equilibriumDisp_const_modulus_apply M hK1 hE_pos.ne' f dof₀]
    have hcs : -β ≤ ⟪unitDiag2, ψ⟫ := by
      have habs : |⟪unitDiag2, ψ⟫| ≤ ‖unitDiag2‖ * ‖ψ‖ := abs_real_inner_le_norm unitDiag2 ψ
      rw [norm_unitDiag2, (mem_mppSphere_iff (![β] 0) ψ).mp hψ, Matrix.cons_val_fin_one,
        one_mul] at habs
      exact (abs_le.mp habs).1
    have hE_ge : uniformYoungsModulus a b (-β) ≤ uniformYoungsModulus a b ⟪unitDiag2, ψ⟫ :=
      (strictMono_uniformYoungsModulus hab).monotone hcs
    exact (mul_le_mul_iff_left₀ hu1_pos).mpr (inv_anti₀ hEpma_pos hE_ge)
  have hevent : {ψ | dispLimitState M p u0 dof₀ f (fun _ ↦ 1) (E_param ψ) < 0} =
      {ψ | ⟪unitDiag2, ψ⟫ < -β} := by
    ext ψ
    have hE_eq : E_param ψ = fun _ ↦ uniformYoungsModulus a b ⟪unitDiag2, ψ⟫ :=
      funext fun e ↦ twoModeUniformKlField_eq a b ψ e
    have hE_pos : 0 < uniformYoungsModulus a b ⟪unitDiag2, ψ⟫ :=
      uniformYoungsModulus_pos ha.le hab _
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, dispLimitState_lt_zero_iff, hE_eq,
      equilibriumDisp_const_modulus_apply M hK1 hE_pos.ne' f dof₀,
      mul_lt_mul_iff_left₀ hu1_pos, inv_lt_inv₀ hEpma_pos hE_pos,
      (strictMono_uniformYoungsModulus hab).lt_iff_lt]
  have hprob : μ.real {ψ | dispLimitState M p u0 dof₀ f (fun _ ↦ 1) (E_param ψ) < 0} =
      targetFailureProb β := by
    have _ : NullSingletonClass (gaussianReal 0 1) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    rw [hevent, hasLaw_inner_unitDiag2.measureReal_eq (p := fun y : ℝ ↦ y < -β) measurableSet_Iio,
      show {y : ℝ | y < -β} = Set.Iio (-β) from rfl,
      measureReal_congr (Iio_ae_eq_Iic' (measure_singleton (-β))), ← cdf_eq_real,
      ← targetFailureProb_def]
  have hria : IsRbtoRiaFeasible M μ p ρmin E_param f ![dof₀] ![u0] ![targetFailureProb β]
      (fun _ ↦ 1) := by
    refine (isRbtoRiaFeasible_iff_of_modulus_lower M μ hp hρmin ha hE_lo f ![dof₀] ![u0]
      ![targetFailureProb β] (fun _ ↦ 1)).mpr ⟨hρ_adm, fun i ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [Matrix.cons_val_fin_one, Matrix.cons_val_fin_one, Matrix.cons_val_fin_one, hprob]
  have hfail_pos : 0 < μ.real {ψ | dispLimitState M p u0 dof₀ f (fun _ ↦ 1) (E_param ψ) < 0} :=
    hprob.symm ▸ targetFailureProb_pos β
  have hno_lit :
      ∀ ρ : Elem → ℝ, ¬ IsLiteralRelia2Feasible M μ p ρmin E_param f ![dof₀] ![u0] ρ := by
    intro ρ hlit
    have hdto := isDtoFeasible_lower_of_isLiteralRelia2Feasible M hp hρmin ha hab hc dof₀ hlit
    have hKa : (assembledStiffness M p ρ (fun _ ↦ a)).PosDef :=
      assembledStiffness_posDef M hp hρmin ha
        (fun e ↦ ((isAdmissibleDensity_iff ρmin ρ).mp hlit.2.1 e).1) (fun _ ↦ le_rfl)
    have hdisp_mono : equilibriumDisp M p (fun _ ↦ 1) (fun _ ↦ a) f dof₀ ≤
        equilibriumDisp M p ρ (fun _ ↦ a) f dof₀ :=
      equilibriumDisp_single_antitone M hp hKa
        (fun e ↦ hρmin.le.trans ((isAdmissibleDensity_iff ρmin ρ).mp hlit.2.1 e).1)
        (fun e ↦ ((isAdmissibleDensity_iff ρmin ρ).mp hlit.2.1 e).2) (fun _ ↦ ha.le)
        (fun _ ↦ le_rfl) dof₀ hc.le
    have hdto0 := ((isDtoFeasible_iff M p ρmin (fun _ ↦ a) f ![dof₀] ![u0] ρ).mp hdto).2.2.2 0
    simp only [Matrix.cons_val_fin_one] at hdto0
    rw [equilibriumDisp_const_modulus_apply M hK1 ha.ne' f dof₀] at hdisp_mono
    have ha_lt : a < uniformYoungsModulus a b (-β) := (uniformYoungsModulus_mem_Ioo hab (-β)).1
    have hu0_lt : u0 < a⁻¹ * equilibriumDisp M p (fun _ ↦ 1) (fun _ ↦ 1) f dof₀ :=
      (mul_lt_mul_iff_left₀ hu1_pos).mpr (inv_strictAnti₀ ha ha_lt)
    linarith
  exact ⟨hpma, hria, hprob, hfail_pos, hno_lit⟩

/-- Benchmark instantiation of the almost-sure PMA infeasibility counterexample on
`planeStressTwoElemMesh` (`p = 3`, `ρmin = 1 / 1000`, `a = 1`, `b = 3 / 2`, `β = 2`). -/
theorem literal_relia2_infeasible_planeStressTwoElemMesh :
    let E_param := twoModeUniformKlField (Elem := Fin 2) 1 (3 / 2)
    let u0 := (uniformYoungsModulus 1 (3 / 2) (-2))⁻¹ *
      equilibriumDisp planeStressTwoElemMesh 3 (fun _ ↦ 1) (fun _ ↦ 1) (Pi.single 0 1) 0
    let f := Pi.single (0 : Fin 3) (1 : ℝ)
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1
    IsRbtoPmaFeasible planeStressTwoElemMesh 3 (1 / 1000) E_param f ![0] ![u0] ![2]
        (fun _ ↦ 1) ∧
      IsRbtoRiaFeasible planeStressTwoElemMesh μ 3 (1 / 1000) E_param f ![0] ![u0]
        ![targetFailureProb 2] (fun _ ↦ 1) ∧
      0 < μ.real {ψ | dispLimitState planeStressTwoElemMesh 3 u0 0 f (fun _ ↦ 1)
        (E_param ψ) < 0} ∧
      ∀ ρ : Fin 2 → ℝ,
        ¬ IsLiteralRelia2Feasible planeStressTwoElemMesh μ 3 (1 / 1000) E_param f ![0] ![u0] ρ := by
  have h := literal_relia2_infeasible_of_pma_ria_feasible planeStressTwoElemMesh
    (p := 3) (ρmin := 1 / 1000) (a := 1) (b := 3 / 2) (β := 2) (c := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 0
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

end ErratumDisproofs

end PmaAndLiteralRelia2Erratum

/-! ### SORA Alternating Scheme and Equivalence with Double-Loop PMA -/

section SoraFramework

section SoraDefinitions

variable {Elem Dof : Type*} [Fintype Elem] [Fintype Dof] [DecidableEq Dof]

/-- Feasibility of the `k`-th SORA deterministic topology optimization (DTO) subproblem with
Young's modulus evaluated at the previous-iteration MPPs `ψ_prev i`. -/
def IsSoraDtoStepFeasible {m n : ℕ} (M : ElasticMesh Elem Dof) (p ρmin : ℝ)
    (E_param : EuclideanSpace ℝ (Fin n) → Elem → ℝ) (f : Dof → ℝ)
    (dofIdx : Fin m → Dof) (u0 : Fin m → ℝ)
    (ψ_prev : Fin m → EuclideanSpace ℝ (Fin n)) (ρ : Elem → ℝ) : Prop :=
  0 < ρmin ∧ IsAdmissibleDensity ρmin ρ ∧
    (∀ i : Fin m, (assembledStiffness M p ρ (E_param (ψ_prev i))).PosDef) ∧
    ∀ i : Fin m, 0 ≤ dispLimitState M p (u0 i) (dofIdx i) f ρ (E_param (ψ_prev i))

/-- Definitional expansion of `IsSoraDtoStepFeasible`. -/
theorem isSoraDtoStepFeasible_def {m n : ℕ} (M : ElasticMesh Elem Dof) (p ρmin : ℝ)
    (E_param : EuclideanSpace ℝ (Fin n) → Elem → ℝ) (f : Dof → ℝ) (dofIdx : Fin m → Dof)
    (u0 : Fin m → ℝ) (ψ_prev : Fin m → EuclideanSpace ℝ (Fin n)) (ρ : Elem → ℝ) :
    IsSoraDtoStepFeasible M p ρmin E_param f dofIdx u0 ψ_prev ρ =
      (0 < ρmin ∧ IsAdmissibleDensity ρmin ρ ∧
        (∀ i : Fin m, (assembledStiffness M p ρ (E_param (ψ_prev i))).PosDef) ∧
        ∀ i : Fin m, 0 ≤ dispLimitState M p (u0 i) (dofIdx i) f ρ (E_param (ψ_prev i))) := by rfl

/-- Characterization of `IsSoraDtoStepFeasible`. -/
theorem isSoraDtoStepFeasible_iff {m n : ℕ} (M : ElasticMesh Elem Dof)
    (p ρmin : ℝ) (E_param : EuclideanSpace ℝ (Fin n) → Elem → ℝ) (f : Dof → ℝ)
    (dofIdx : Fin m → Dof) (u0 : Fin m → ℝ) (ψ_prev : Fin m → EuclideanSpace ℝ (Fin n))
    (ρ : Elem → ℝ) :
    IsSoraDtoStepFeasible M p ρmin E_param f dofIdx u0 ψ_prev ρ ↔
      0 < ρmin ∧ IsAdmissibleDensity ρmin ρ ∧
        (∀ i : Fin m, (assembledStiffness M p ρ (E_param (ψ_prev i))).PosDef) ∧
        ∀ i : Fin m, 0 ≤ dispLimitState M p (u0 i) (dofIdx i) f ρ (E_param (ψ_prev i)) := by rfl

/-- For `m = 1`, `IsSoraDtoStepFeasible` coincides with `IsDtoFeasible` at `E_param (ψ_prev 0)`. -/
theorem isSoraDtoStepFeasible_fin_one_iff_isDtoFeasible {n : ℕ} (M : ElasticMesh Elem Dof)
    (p ρmin : ℝ) (E_param : EuclideanSpace ℝ (Fin n) → Elem → ℝ) (f : Dof → ℝ)
    (dofIdx : Fin 1 → Dof) (u0 : Fin 1 → ℝ) (ψ_prev : Fin 1 → EuclideanSpace ℝ (Fin n))
    (ρ : Elem → ℝ) :
    IsSoraDtoStepFeasible M p ρmin E_param f dofIdx u0 ψ_prev ρ ↔
      IsDtoFeasible M p ρmin (E_param (ψ_prev 0)) f dofIdx u0 ρ := by
  simp only [isSoraDtoStepFeasible_iff M, isDtoFeasible_iff M, Fin.forall_fin_one,
    dispLimitState_nonneg_iff]

/-- Converged / stationary pair `(ρ_star, ψ_star)` of the SORA alternating scheme:
`ρ_star` globally minimizes `meshVolume M` on the DTO step defined by `ψ_star`, while each
`ψ_star i` globally minimizes `ψ ↦ dispLimitState ... (E_param ψ)` on `mppSphere n (β i)`. -/
def IsSoraStationary {m n : ℕ} (M : ElasticMesh Elem Dof) (p ρmin : ℝ)
    (E_param : EuclideanSpace ℝ (Fin n) → Elem → ℝ) (f : Dof → ℝ)
    (dofIdx : Fin m → Dof) (u0 β : Fin m → ℝ)
    (ρ_star : Elem → ℝ) (ψ_star : Fin m → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsSoraDtoStepFeasible M p ρmin E_param f dofIdx u0 ψ_star ρ_star ∧
    (∀ ρ, IsSoraDtoStepFeasible M p ρmin E_param f dofIdx u0 ψ_star ρ →
      meshVolume M ρ_star ≤ meshVolume M ρ) ∧
    ∀ i : Fin m, ψ_star i ∈ mppSphere n (β i) ∧
      IsLeast ((fun ψ ↦ dispLimitState M p (u0 i) (dofIdx i) f ρ_star (E_param ψ)) ''
          mppSphere n (β i))
        (dispLimitState M p (u0 i) (dofIdx i) f ρ_star (E_param (ψ_star i)))

/-- Definitional expansion of `IsSoraStationary`. -/
theorem isSoraStationary_def {m n : ℕ} (M : ElasticMesh Elem Dof) (p ρmin : ℝ)
    (E_param : EuclideanSpace ℝ (Fin n) → Elem → ℝ) (f : Dof → ℝ) (dofIdx : Fin m → Dof)
    (u0 β : Fin m → ℝ) (ρ_star : Elem → ℝ) (ψ_star : Fin m → EuclideanSpace ℝ (Fin n)) :
    IsSoraStationary M p ρmin E_param f dofIdx u0 β ρ_star ψ_star =
      (IsSoraDtoStepFeasible M p ρmin E_param f dofIdx u0 ψ_star ρ_star ∧
        (∀ ρ, IsSoraDtoStepFeasible M p ρmin E_param f dofIdx u0 ψ_star ρ →
          meshVolume M ρ_star ≤ meshVolume M ρ) ∧
        ∀ i : Fin m, ψ_star i ∈ mppSphere n (β i) ∧
          IsLeast ((fun ψ ↦ dispLimitState M p (u0 i) (dofIdx i) f ρ_star (E_param ψ)) ''
              mppSphere n (β i))
            (dispLimitState M p (u0 i) (dofIdx i) f ρ_star (E_param (ψ_star i)))) := by rfl

/-- Characterization of `IsSoraStationary`. -/
theorem isSoraStationary_iff {m n : ℕ} (M : ElasticMesh Elem Dof) (p ρmin : ℝ)
    (E_param : EuclideanSpace ℝ (Fin n) → Elem → ℝ) (f : Dof → ℝ) (dofIdx : Fin m → Dof)
    (u0 β : Fin m → ℝ) (ρ_star : Elem → ℝ) (ψ_star : Fin m → EuclideanSpace ℝ (Fin n)) :
    IsSoraStationary M p ρmin E_param f dofIdx u0 β ρ_star ψ_star ↔
      IsSoraDtoStepFeasible M p ρmin E_param f dofIdx u0 ψ_star ρ_star ∧
        (∀ ρ, IsSoraDtoStepFeasible M p ρmin E_param f dofIdx u0 ψ_star ρ →
          meshVolume M ρ_star ≤ meshVolume M ρ) ∧
        ∀ i : Fin m, ψ_star i ∈ mppSphere n (β i) ∧
          IsLeast ((fun ψ ↦ dispLimitState M p (u0 i) (dofIdx i) f ρ_star (E_param ψ)) ''
              mppSphere n (β i))
            (dispLimitState M p (u0 i) (dofIdx i) f ρ_star (E_param (ψ_star i))) := by rfl

/-- Full alternating SORA iterate sequence `(ρSeq k, ψSeq k)`: each iteration solves the DTO
subproblem at `ψSeq k` to produce `ρSeq k`, then solves the inverse reliability subproblem on
each $\beta_i$-sphere at `ρSeq k` to produce `ψSeq (k + 1)`. -/
def IsSoraSequence {m n : ℕ} (M : ElasticMesh Elem Dof) (p ρmin : ℝ)
    (E_param : EuclideanSpace ℝ (Fin n) → Elem → ℝ) (f : Dof → ℝ) (dofIdx : Fin m → Dof)
    (u0 β : Fin m → ℝ) (ρSeq : ℕ → Elem → ℝ) (ψSeq : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  (∀ i, ψSeq 0 i ∈ mppSphere n (β i)) ∧
    ∀ k : ℕ,
      (IsSoraDtoStepFeasible M p ρmin E_param f dofIdx u0 (ψSeq k) (ρSeq k) ∧
        ∀ ρ, IsSoraDtoStepFeasible M p ρmin E_param f dofIdx u0 (ψSeq k) ρ →
          meshVolume M (ρSeq k) ≤ meshVolume M ρ) ∧
      ∀ i : Fin m, ψSeq (k + 1) i ∈ mppSphere n (β i) ∧
        IsLeast ((fun ψ ↦ dispLimitState M p (u0 i) (dofIdx i) f (ρSeq k) (E_param ψ)) ''
            mppSphere n (β i))
          (dispLimitState M p (u0 i) (dofIdx i) f (ρSeq k) (E_param (ψSeq (k + 1) i)))

/-- If a SORA sequence reaches a fixed point `ψSeq (k + 1) = ψSeq k`, then `(ρSeq k, ψSeq k)` is
a SORA stationary pair. -/
theorem isSoraStationary_of_isSoraSequence_eq {m n : ℕ} {M : ElasticMesh Elem Dof}
    {p ρmin : ℝ} {E_param : EuclideanSpace ℝ (Fin n) → Elem → ℝ} {f : Dof → ℝ}
    {dofIdx : Fin m → Dof} {u0 β : Fin m → ℝ}
    {ρSeq : ℕ → Elem → ℝ} {ψSeq : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hseq : IsSoraSequence M p ρmin E_param f dofIdx u0 β ρSeq ψSeq)
    {k : ℕ} (hfix : ψSeq (k + 1) = ψSeq k) :
    IsSoraStationary M p ρmin E_param f dofIdx u0 β (ρSeq k) (ψSeq k) := by
  refine ⟨(hseq.2 k).1.1, (hseq.2 k).1.2, fun i ↦ ?_⟩
  simpa only [hfix] using (hseq.2 k).2 i

end SoraDefinitions

section SoraPmaEquivalence

variable {Elem Dof : Type*} [Fintype Elem] [Fintype Dof] [DecidableEq Dof]

/-- Any SORA stationary design `ρ_star` is double-loop PMA feasible (`IsRbtoPmaFeasible`) under
`0 ≤ p` and physically positive Young's modulus on each $\beta_i$-sphere. -/
theorem isRbtoPmaFeasible_of_soraStationary {m n : ℕ} {M : ElasticMesh Elem Dof}
    {p ρmin : ℝ} (hp : 0 ≤ p) {E_param : EuclideanSpace ℝ (Fin n) → Elem → ℝ}
    {f : Dof → ℝ} {dofIdx : Fin m → Dof} {u0 β : Fin m → ℝ}
    (hE_pos : ∀ i : Fin m, ∀ ψ ∈ mppSphere n (β i), ∀ e, 0 < E_param ψ e)
    {ρ_star : Elem → ℝ} {ψ_star : Fin m → EuclideanSpace ℝ (Fin n)}
    (hstat : IsSoraStationary M p ρmin E_param f dofIdx u0 β ρ_star ψ_star) :
    IsRbtoPmaFeasible M p ρmin E_param f dofIdx u0 β ρ_star := by
  refine ⟨hstat.1.1, hstat.1.2.1, fun i ψ hψ ↦ assembledStiffness_posDef_of_pos M hp
    (fun e ↦ hstat.1.1.trans_le ((isAdmissibleDensity_iff ρmin ρ_star).mp hstat.1.2.1 e).1)
    (hE_pos i ψ hψ), fun i ↦ ?_⟩
  rw [pmaTargetVal_eq_of_isLeast (hstat.2.2 i).2]
  exact hstat.1.2.2.2 i

/-- **SORA–Double-Loop PMA Global Equivalence Theorem**: because design variables `ρ` are purely
deterministic, any SORA stationary pair `(ρ_star, ψ_star)` yields a **global minimizer** of
`meshVolume M` over the entire double-loop PMA feasible set. -/
theorem isGlobalMin_rbtoPma_of_soraStationary {m n : ℕ} {M : ElasticMesh Elem Dof}
    {p ρmin Emin : ℝ} (hp : 0 ≤ p) (hρmin : 0 < ρmin) (hEmin : 0 < Emin)
    {E_param : EuclideanSpace ℝ (Fin n) → Elem → ℝ} (hE_lo : ∀ ψ e, Emin ≤ E_param ψ e)
    (hE_cont : ∀ e, Continuous (fun ψ ↦ E_param ψ e)) {f : Dof → ℝ} {dofIdx : Fin m → Dof}
    {u0 β : Fin m → ℝ} {ρ_star : Elem → ℝ} {ψ_star : Fin m → EuclideanSpace ℝ (Fin n)}
    (hstat : IsSoraStationary M p ρmin E_param f dofIdx u0 β ρ_star ψ_star) :
    IsRbtoPmaFeasible M p ρmin E_param f dofIdx u0 β ρ_star ∧
      ∀ ρ, IsRbtoPmaFeasible M p ρmin E_param f dofIdx u0 β ρ →
        meshVolume M ρ_star ≤ meshVolume M ρ := by
  refine ⟨isRbtoPmaFeasible_of_soraStationary hp
    (fun _ ψ _ e ↦ hEmin.trans_le (hE_lo ψ e)) hstat, fun ρ hPma ↦ ?_⟩
  refine hstat.2.1 ρ ⟨hPma.1, hPma.2.1, fun i ↦ hPma.2.2.1 i (ψ_star i) (hstat.2.2 i).1,
    fun i ↦ ?_⟩
  have hg_cont : Continuous
      (fun ψ ↦ dispLimitState M p (u0 i) (dofIdx i) f ρ (E_param ψ)) :=
    continuous_dispLimitState_param M hp hρmin hEmin (u0 i) (dofIdx i) f
      (fun e ↦ ((isAdmissibleDensity_iff ρmin ρ).mp hPma.2.1 e).1) hE_lo hE_cont
  have hbdd : BddBelow
      ((fun ψ ↦ dispLimitState M p (u0 i) (dofIdx i) f ρ (E_param ψ)) '' mppSphere n (β i)) :=
    ((isCompact_mppSphere n (β i)).image hg_cont).bddBelow
  have hle : pmaTargetVal
      (fun ψ ↦ dispLimitState M p (u0 i) (dofIdx i) f ρ (E_param ψ)) (β i) ≤
      dispLimitState M p (u0 i) (dofIdx i) f ρ (E_param (ψ_star i)) :=
    csInf_le hbdd ⟨ψ_star i, (hstat.2.2 i).1, rfl⟩
  exact (hPma.2.2.2 i).trans hle

/-- Under a single nonnegative point load at `dof₀`, any point `ψ_worst` achieving elementwise
minimum modulus on `mppSphere n βi` attains the global minimum of `dispLimitState` on that sphere
for every admissible density `ρ`. -/
theorem isLeast_dispLimitState_of_elementwise_min_modulus {n : ℕ} (M : ElasticMesh Elem Dof)
    {p ρmin Emin : ℝ} (hp : 0 ≤ p) (hρmin : 0 < ρmin) (hEmin : 0 < Emin)
    {E_param : EuclideanSpace ℝ (Fin n) → Elem → ℝ} (hE_lo : ∀ ψ e, Emin ≤ E_param ψ e)
    (u0 : ℝ) (dof₀ : Dof) {c : ℝ} (hc : 0 ≤ c) {βi : ℝ}
    {ψ_worst : EuclideanSpace ℝ (Fin n)} (hmem : ψ_worst ∈ mppSphere n βi)
    (hminE : ∀ ψ ∈ mppSphere n βi, ∀ e, E_param ψ_worst e ≤ E_param ψ e)
    {ρ : Elem → ℝ} (hρ : IsAdmissibleDensity ρmin ρ) :
    IsLeast
      ((fun ψ ↦ dispLimitState M p u0 dof₀ (Pi.single dof₀ c) ρ (E_param ψ)) ''
        mppSphere n βi)
      (dispLimitState M p u0 dof₀ (Pi.single dof₀ c) ρ (E_param ψ_worst)) := by
  refine ⟨⟨ψ_worst, hmem, rfl⟩, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  have hKw : (assembledStiffness M p ρ (E_param ψ_worst)).PosDef :=
    assembledStiffness_posDef M hp hρmin hEmin
      (fun e ↦ ((isAdmissibleDensity_iff ρmin ρ).mp hρ e).1) (hE_lo ψ_worst)
  exact dispLimitState_single_mono_modulus M hp hKw
    (fun e ↦ hρmin.le.trans ((isAdmissibleDensity_iff ρmin ρ).mp hρ e).1)
    (fun e ↦ hEmin.le.trans (hE_lo ψ_worst e)) (hminE ψ hψ) u0 dof₀ hc

/-- When each `ψ_worst i` achieves elementwise minimum modulus on `mppSphere n (β i)`, double-loop
PMA feasibility coincides identically with SORA DTO step feasibility at `ψ_worst`. -/
theorem isRbtoPmaFeasible_iff_isSoraDtoStepFeasible_of_elementwise_min {m n : ℕ}
    (M : ElasticMesh Elem Dof) {p ρmin Emin : ℝ} (hp : 0 ≤ p) (hρmin : 0 < ρmin)
    (hEmin : 0 < Emin) {E_param : EuclideanSpace ℝ (Fin n) → Elem → ℝ}
    (hE_lo : ∀ ψ e, Emin ≤ E_param ψ e) {dofIdx : Fin m → Dof} {dof₀ : Dof}
    (hdof : ∀ i, dofIdx i = dof₀) (u0 β : Fin m → ℝ) {c : ℝ} (hc : 0 ≤ c)
    {ψ_worst : Fin m → EuclideanSpace ℝ (Fin n)} (hmem : ∀ i, ψ_worst i ∈ mppSphere n (β i))
    (hminE : ∀ i, ∀ ψ ∈ mppSphere n (β i), ∀ e, E_param (ψ_worst i) e ≤ E_param ψ e)
    (ρ : Elem → ℝ) :
    IsRbtoPmaFeasible M p ρmin E_param (Pi.single dof₀ c) dofIdx u0 β ρ ↔
      IsSoraDtoStepFeasible M p ρmin E_param (Pi.single dof₀ c) dofIdx u0 ψ_worst ρ := by
  constructor
  · rintro ⟨hpos, hρ, hK, hpma⟩
    refine ⟨hpos, hρ, fun i ↦ hK i (ψ_worst i) (hmem i), fun i ↦ ?_⟩
    have hleast := isLeast_dispLimitState_of_elementwise_min_modulus M hp hρmin hEmin hE_lo
      (u0 i) dof₀ hc (hmem i) (hminE i) hρ
    have hval := pmaTargetVal_eq_of_isLeast hleast
    have hpma_i := hpma i
    rw [hdof i] at hpma_i ⊢
    exact hval ▸ hpma_i
  · rintro ⟨hpos, hρ, _, hdto⟩
    refine ⟨hpos, hρ, fun i ψ _ ↦ assembledStiffness_posDef M hp hρmin hEmin
      (fun e ↦ ((isAdmissibleDensity_iff ρmin ρ).mp hρ e).1) (hE_lo ψ), fun i ↦ ?_⟩
    have hleast := isLeast_dispLimitState_of_elementwise_min_modulus M hp hρmin hEmin hE_lo
      (u0 i) dof₀ hc (hmem i) (hminE i) hρ
    rw [hdof i, pmaTargetVal_eq_of_isLeast hleast]
    simpa only [hdof i] using hdto i

/-- Bidirectional equivalence between SORA stationarity at `(ρ_star, ψ_worst)` and global
optimality in double-loop PMA under elementwise minimum modulus `ψ_worst`. -/
theorem isSoraStationary_iff_isGlobalMin_rbtoPma_of_elementwise_min {m n : ℕ}
    (M : ElasticMesh Elem Dof) {p ρmin Emin : ℝ} (hp : 0 ≤ p) (hρmin : 0 < ρmin)
    (hEmin : 0 < Emin) {E_param : EuclideanSpace ℝ (Fin n) → Elem → ℝ}
    (hE_lo : ∀ ψ e, Emin ≤ E_param ψ e) {dofIdx : Fin m → Dof} {dof₀ : Dof}
    (hdof : ∀ i, dofIdx i = dof₀) (u0 β : Fin m → ℝ) {c : ℝ} (hc : 0 ≤ c)
    {ψ_worst : Fin m → EuclideanSpace ℝ (Fin n)} (hmem : ∀ i, ψ_worst i ∈ mppSphere n (β i))
    (hminE : ∀ i, ∀ ψ ∈ mppSphere n (β i), ∀ e, E_param (ψ_worst i) e ≤ E_param ψ e)
    (ρ_star : Elem → ℝ) :
    IsSoraStationary M p ρmin E_param (Pi.single dof₀ c) dofIdx u0 β ρ_star ψ_worst ↔
      IsRbtoPmaFeasible M p ρmin E_param (Pi.single dof₀ c) dofIdx u0 β ρ_star ∧
        ∀ ρ, IsRbtoPmaFeasible M p ρmin E_param (Pi.single dof₀ c) dofIdx u0 β ρ →
          meshVolume M ρ_star ≤ meshVolume M ρ := by
  have heq_feas := fun ρ ↦ isRbtoPmaFeasible_iff_isSoraDtoStepFeasible_of_elementwise_min M hp
    hρmin hEmin hE_lo hdof u0 β hc hmem hminE ρ
  constructor
  · rintro ⟨hDto, hMin, _⟩
    exact ⟨(heq_feas ρ_star).mpr hDto, fun ρ hPma ↦ hMin ρ ((heq_feas ρ).mp hPma)⟩
  · rintro ⟨hPma, hMin⟩
    refine ⟨(heq_feas ρ_star).mp hPma, fun ρ hDto ↦ hMin ρ ((heq_feas ρ).mpr hDto), fun i ↦ ?_⟩
    refine ⟨hmem i, ?_⟩; rw [hdof i]
    exact isLeast_dispLimitState_of_elementwise_min_modulus M hp hρmin hEmin hE_lo (u0 i) dof₀ hc
      (hmem i) (hminE i) hPma.2.1

/-- **One-step SORA convergence**: whenever `ψ_worst i` achieves elementwise minimum modulus on
each $\beta_i$-sphere, starting from any initial sphere points `ψ₀` with `k = 0` DTO optimizer `ρ₀`
and `k = 1` DTO optimizer `ρ_star` at `ψ_worst`, the alternating sequence converges in a single
cycle (`k ≥ 1`) to a SORA stationary global minimizer of the double-loop PMA problem. -/
theorem sora_one_step_of_elementwise_min_modulus {m n : ℕ} (M : ElasticMesh Elem Dof)
    {p ρmin Emin : ℝ} (hp : 0 ≤ p) (hρmin : 0 < ρmin) (hEmin : 0 < Emin)
    {E_param : EuclideanSpace ℝ (Fin n) → Elem → ℝ} (hE_lo : ∀ ψ e, Emin ≤ E_param ψ e)
    {dofIdx : Fin m → Dof} {dof₀ : Dof} (hdof : ∀ i, dofIdx i = dof₀) (u0 β : Fin m → ℝ)
    {c : ℝ} (hc : 0 ≤ c) {ψ₀ ψ_worst : Fin m → EuclideanSpace ℝ (Fin n)}
    (hψ₀ : ∀ i, ψ₀ i ∈ mppSphere n (β i)) (hmem : ∀ i, ψ_worst i ∈ mppSphere n (β i))
    (hminE : ∀ i, ∀ ψ ∈ mppSphere n (β i), ∀ e, E_param (ψ_worst i) e ≤ E_param ψ e)
    {ρ₀ ρ_star : Elem → ℝ}
    (hρ₀_feas : IsSoraDtoStepFeasible M p ρmin E_param (Pi.single dof₀ c) dofIdx u0 ψ₀ ρ₀)
    (hρ₀_min : ∀ ρ, IsSoraDtoStepFeasible M p ρmin E_param (Pi.single dof₀ c) dofIdx u0 ψ₀ ρ →
      meshVolume M ρ₀ ≤ meshVolume M ρ)
    (hρs_feas : IsSoraDtoStepFeasible M p ρmin E_param (Pi.single dof₀ c) dofIdx u0 ψ_worst ρ_star)
    (hρs_min : ∀ ρ,
      IsSoraDtoStepFeasible M p ρmin E_param (Pi.single dof₀ c) dofIdx u0 ψ_worst ρ →
        meshVolume M ρ_star ≤ meshVolume M ρ) :
    let ρSeq : ℕ → Elem → ℝ := fun k ↦ if k = 0 then ρ₀ else ρ_star
    let ψSeq : ℕ → Fin m → EuclideanSpace ℝ (Fin n) := fun k ↦ if k = 0 then ψ₀ else ψ_worst
    IsSoraSequence M p ρmin E_param (Pi.single dof₀ c) dofIdx u0 β ρSeq ψSeq ∧
      ∀ k ≥ 1,
        IsSoraStationary M p ρmin E_param (Pi.single dof₀ c) dofIdx u0 β (ρSeq k) (ψSeq k) ∧
        IsRbtoPmaFeasible M p ρmin E_param (Pi.single dof₀ c) dofIdx u0 β (ρSeq k) ∧
        ∀ ρ, IsRbtoPmaFeasible M p ρmin E_param (Pi.single dof₀ c) dofIdx u0 β ρ →
          meshVolume M (ρSeq k) ≤ meshVolume M ρ := by
  intro ρSeq ψSeq
  have hseq : IsSoraSequence M p ρmin E_param (Pi.single dof₀ c) dofIdx u0 β ρSeq ψSeq := by
    refine ⟨hψ₀, fun k ↦ ?_⟩
    constructor
    · cases k with | zero => exact ⟨hρ₀_feas, hρ₀_min⟩ | succ _ => exact ⟨hρs_feas, hρs_min⟩
    · intro i
      have hρk : IsAdmissibleDensity ρmin (ρSeq k) := by
        cases k with | zero => exact hρ₀_feas.2.1 | succ _ => exact hρs_feas.2.1
      refine ⟨hmem i, ?_⟩
      simp only [ψSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hdof i]
      exact isLeast_dispLimitState_of_elementwise_min_modulus M hp hρmin hEmin hE_lo (u0 i) dof₀
        hc (hmem i) (hminE i) hρk
  refine ⟨hseq, fun k hk ↦ ?_⟩
  have hk_ne : k ≠ 0 := Nat.ne_of_gt hk
  have hstat : IsSoraStationary M p ρmin E_param (Pi.single dof₀ c) dofIdx u0 β
      (ρSeq k) (ψSeq k) := isSoraStationary_of_isSoraSequence_eq hseq (by simp [ψSeq, hk_ne])
  have hpma : IsRbtoPmaFeasible M p ρmin E_param (Pi.single dof₀ c) dofIdx u0 β (ρSeq k) ∧
      ∀ ρ, IsRbtoPmaFeasible M p ρmin E_param (Pi.single dof₀ c) dofIdx u0 β ρ →
        meshVolume M (ρSeq k) ≤ meshVolume M ρ := by
    have hstat' : IsSoraStationary M p ρmin E_param (Pi.single dof₀ c) dofIdx u0 β
        ρ_star ψ_worst := by simpa [ρSeq, ψSeq, hk_ne] using hstat
    simpa [ρSeq, ψSeq, hk_ne] using
      (isSoraStationary_iff_isGlobalMin_rbtoPma_of_elementwise_min M hp hρmin hEmin hE_lo hdof
        u0 β hc hmem hminE ρ_star).mp hstat'
  exact ⟨hstat, hpma⟩

/-- Variational compliance sensitivity lower bound on any `ElasticMesh`:
`u₁ ⬝ᵥ ((K₁ - K₂) *ᵥ u₁) ≤ c₂ - c₁`, where `K₁ = K(ρ₁, E)`, `K₂ = K(ρ₂, E)`, `u₁ = K₁⁻¹ f`. -/
theorem compliance_sub_ge_quadForm {M : ElasticMesh Elem Dof} {p : ℝ}
    {ρ₁ ρ₂ E : Elem → ℝ} (hK₁ : (assembledStiffness M p ρ₁ E).PosDef)
    (hK₂ : (assembledStiffness M p ρ₂ E).PosDef) (f : Dof → ℝ) :
    let u₁ := equilibriumDisp M p ρ₁ E f
    u₁ ⬝ᵥ ((assembledStiffness M p ρ₁ E - assembledStiffness M p ρ₂ E) *ᵥ u₁) ≤
      structuralCompliance M p ρ₂ E f - structuralCompliance M p ρ₁ E f := by
  intro u₁
  let K₁ := assembledStiffness M p ρ₁ E
  let K₂ := assembledStiffness M p ρ₂ E
  let u₂ := equilibriumDisp M p ρ₂ E f
  have hsym₂ : K₂.IsSymm := assembledStiffness_isSymm M p ρ₂ E
  have hKu₁ : K₁ *ᵥ u₁ = f := assembledStiffness_mulVec_equilibriumDisp M hK₁ f
  have hKu₂ : K₂ *ᵥ u₂ = f := assembledStiffness_mulVec_equilibriumDisp M hK₂ f
  have hq_nn : 0 ≤ (u₁ - u₂) ⬝ᵥ (K₂ *ᵥ (u₁ - u₂)) := by
    simpa only [star_trivial] using hK₂.posSemidef.dotProduct_mulVec_nonneg (u₁ - u₂)
  have hu₁K₂u₂ : u₁ ⬝ᵥ (K₂ *ᵥ u₂) = structuralCompliance M p ρ₁ E f := by
    rw [hKu₂, structuralCompliance_def, dotProduct_comm]
  have hu₂K₂u₁ : u₂ ⬝ᵥ (K₂ *ᵥ u₁) = structuralCompliance M p ρ₁ E f := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym₂.eq, dotProduct_comm, hu₁K₂u₂]
  have hu₂K₂u₂ : u₂ ⬝ᵥ (K₂ *ᵥ u₂) = structuralCompliance M p ρ₂ E f := by
    rw [hKu₂, structuralCompliance_def, dotProduct_comm]
  have hu₁K₁u₁ : u₁ ⬝ᵥ (K₁ *ᵥ u₁) = structuralCompliance M p ρ₁ E f := by
    rw [hKu₁, structuralCompliance_def, dotProduct_comm]
  have hexp : (u₁ - u₂) ⬝ᵥ (K₂ *ᵥ (u₁ - u₂)) =
      u₁ ⬝ᵥ (K₂ *ᵥ u₁) - 2 * structuralCompliance M p ρ₁ E f +
        structuralCompliance M p ρ₂ E f := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hu₁K₂u₂, hu₂K₂u₁,
      hu₂K₂u₂]
    ring
  rw [Matrix.sub_mulVec, dotProduct_sub, hu₁K₁u₁]
  linarith

/-- Concrete instantiation of `IsSoraStationary`, `IsRbtoPmaFeasible`, and `IsSoraSequence` on
`planeStressTwoElemMesh` (`p = 3`, `ρmin = 1 / 1000`, `β = 2`, `(a, b) = (1, 3 / 2)`), showing
one-step convergence from `ψ₀ = ![2, 0]` to the stationary global PMA minimizer. -/
theorem isSoraStationary_planeStressTwoElemMesh :
    let M := planeStressTwoElemMesh
    let E_param := twoModeUniformKlField (Elem := Fin 2) 1 (3 / 2)
    let ψ_worst : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![(-2 : ℝ) • unitDiag2]
    let ψ₀ : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 (Pi.single 0 (2 : ℝ))]
    let u0 := equilibriumDisp M 3 (fun _ ↦ 1 / 1000) (E_param (ψ_worst 0)) (Pi.single 0 1) 0
    let ρ_star : Fin 2 → ℝ := fun _ ↦ 1 / 1000
    let ρSeq : ℕ → Fin 2 → ℝ := fun _ ↦ ρ_star
    let ψSeq : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then ψ₀ else ψ_worst
    IsSoraStationary M 3 (1 / 1000) E_param (Pi.single 0 1) ![0] ![u0] ![2] ρ_star ψ_worst ∧
      IsRbtoPmaFeasible M 3 (1 / 1000) E_param (Pi.single 0 1) ![0] ![u0] ![2] ρ_star ∧
      (∀ ρ, IsRbtoPmaFeasible M 3 (1 / 1000) E_param (Pi.single 0 1) ![0] ![u0] ![2] ρ →
        meshVolume M ρ_star ≤ meshVolume M ρ) ∧
      IsSoraSequence M 3 (1 / 1000) E_param (Pi.single 0 1) ![0] ![u0] ![2] ρSeq ψSeq := by
  intro M E_param ψ_worst ψ₀ u0 ρ_star ρSeq ψSeq
  have hmem_w : ∀ i : Fin 1, ψ_worst i ∈ mppSphere 2 (![2] i) := fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [mem_mppSphere_iff, ψ_worst, Matrix.cons_val_fin_one, norm_smul,
      Real.norm_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0), norm_unitDiag2]; norm_num
  have hmem_0 : ∀ i : Fin 1, ψ₀ i ∈ mppSphere 2 (![2] i) := fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [mem_mppSphere_iff, ψ₀, Matrix.cons_val_fin_one, norm_toLp_single]
    norm_num
  have hminE : ∀ i : Fin 1, ∀ ψ ∈ mppSphere 2 (![2] i), ∀ e : Fin 2,
      E_param (ψ_worst i) e ≤ E_param ψ e := fun i ψ hψ e ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [E_param, twoModeUniformKlField_eq, ψ_worst, Matrix.cons_val_fin_one]
    refine (strictMono_uniformYoungsModulus (by norm_num : (1 : ℝ) < 3 / 2)).monotone ?_
    have hleft : ⟪unitDiag2, (-2 : ℝ) • unitDiag2⟫ = -2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_unitDiag2]; norm_num
    have habs : |⟪unitDiag2, ψ⟫| ≤ ‖unitDiag2‖ * ‖ψ‖ := abs_real_inner_le_norm unitDiag2 ψ
    rw [norm_unitDiag2, (mem_mppSphere_iff (![2] 0) ψ).mp hψ, Matrix.cons_val_fin_one,
      one_mul] at habs
    linarith [(abs_le.mp habs).1, hleft]
  have hE_lo : ∀ ψ (e : Fin 2), (1 : ℝ) ≤ E_param ψ e := fun ψ e ↦
    (uniformYoungsModulus_mem_Ioo (by norm_num : (1 : ℝ) < 3 / 2) _).1.le
  have hρ_adm : IsAdmissibleDensity (1 / 1000) ρ_star :=
    isAdmissibleDensity_const le_rfl (by norm_num)
  have hK_all : ∀ ψ, (assembledStiffness M 3 ρ_star (E_param ψ)).PosDef := fun ψ ↦
    assembledStiffness_posDef M (p := 3) (ρmin := 1 / 1000) (Emin := 1)
      (by norm_num) (by norm_num) (by norm_num)
      (fun e ↦ ((isAdmissibleDensity_iff (1 / 1000) ρ_star).mp hρ_adm e).1) (hE_lo ψ)
  have hρ_feas_w : IsSoraDtoStepFeasible M 3 (1 / 1000) E_param (Pi.single 0 1) ![0] ![u0]
      ψ_worst ρ_star := by
    refine ⟨by norm_num, hρ_adm, fun i ↦ hK_all (ψ_worst i), fun i ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [Matrix.cons_val_fin_one, Matrix.cons_val_fin_one, dispLimitState_nonneg_iff]
  have hρ_min_all : ∀ ψ_p ρ,
      IsSoraDtoStepFeasible M 3 (1 / 1000) E_param (Pi.single 0 1) ![0] ![u0] ψ_p ρ →
      meshVolume M ρ_star ≤ meshVolume M ρ := fun _ ρ hfeas ↦
    meshVolume_mono M fun e ↦ ((isAdmissibleDensity_iff (1 / 1000) ρ).mp hfeas.2.1 e).1
  have hρ_feas_0 : IsSoraDtoStepFeasible M 3 (1 / 1000) E_param (Pi.single 0 1) ![0] ![u0]
      ψ₀ ρ_star := by
    refine ⟨by norm_num, hρ_adm, fun i ↦ hK_all (ψ₀ i), fun i ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [Matrix.cons_val_fin_one, Matrix.cons_val_fin_one, dispLimitState_nonneg_iff]
    exact equilibriumDisp_single_antitone M (by norm_num) (hK_all (ψ_worst 0))
      (fun e ↦ (by norm_num : (0 : ℝ) ≤ 1 / 1000).trans
        ((isAdmissibleDensity_iff (1 / 1000) ρ_star).mp hρ_adm e).1)
      (fun _ ↦ le_rfl) (fun e ↦ (by norm_num : (0 : ℝ) ≤ 1).trans (hE_lo _ e))
      (hminE 0 (ψ₀ 0) (hmem_0 0)) 0 zero_le_one
  have hstep := sora_one_step_of_elementwise_min_modulus M (p := 3) (ρmin := 1 / 1000) (Emin := 1)
    (by norm_num) (by norm_num) (by norm_num) hE_lo
    (fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; rfl) ![u0] ![2] zero_le_one
    hmem_0 hmem_w hminE hρ_feas_0 (hρ_min_all ψ₀) hρ_feas_w (hρ_min_all ψ_worst)
  have h1 := hstep.2 1 le_rfl
  have hseq_eq : (fun k ↦ if k = 0 then ρ_star else ρ_star) = ρSeq := by
    ext k e; split_ifs <;> rfl
  rw [hseq_eq] at hstep
  exact ⟨h1.1, h1.2.1, h1.2.2, hstep.1⟩

end SoraPmaEquivalence

end SoraFramework
end Papers.arxiv_2112_14802
