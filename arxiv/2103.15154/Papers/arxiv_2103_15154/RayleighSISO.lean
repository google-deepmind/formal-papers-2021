module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai, Xibi Chen,
   Changhao Liu, Fan Yang, Robert Schober, H. Vincent Poor, "Active RIS vs. Passive RIS: Which
   Will Prevail in 6G?", arXiv:2103.15154 (v8), https://arxiv.org/abs/2103.15154, DOI:
   https://doi.org/10.1109/TCOMM.2022.3231893. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2103_15154.SystemModel
public import TauCeti.Probability.Distributions.Chi.Moments
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Rayleigh Channel Moments and Exact Finite-`N` SU-SISO SNR Optimization

Formalizes the complex Gaussian / Rayleigh modulus moment calculations and the exact finite-`N`
SU-SISO SNR optimization for both passive and active RIS aided links without direct path:
1. chi-distribution pushforward and first/second moments of `stdComplexGaussianMeasure` and scaled
   `properComplexGaussianMeasure 0 ((ϱ^2) • 1)`;
2. `sisoPassiveSNR`, `sisoActiveSNR`, power constraints, bridge to `ActiveRISSystem`
   (`sisoActiveSNR_eq_userSINR`), and exact closed-form global optima (`sisoPassiveSNR_le_opt`,
   `sisoActiveSNR_le_opt`).

## Main declarations

* `map_norm_stdComplexGaussianMeasure`, `integral_norm_stdComplexGaussianMeasure`,
  `properComplexGaussianMeasure_sq_smul_one_eq_pi`,
  `integral_norm_eval_properComplexGaussianMeasure`,
  `integral_norm_sq_eval_properComplexGaussianMeasure`
* `sisoPassiveSNR`, `sisoActiveSNR`, `sisoActiveBSConstraint`, `sisoActiveRISConstraint`,
  `sisoActiveSNR_eq_userSINR`
* `sisoOptW`, `sisoOptTheta`, `sisoOptP`, `sisoOpt_feasible`, `sisoPassiveSNR_opt_eq`,
  `sisoPassiveSNR_le_opt`, `sisoActiveSNR_opt_eq`, `sisoActiveSNR_le_opt`

## Source correspondence

Corresponds to `ActiveRIS-double.tex` (`arXiv:2103.15154v8`):
* Appendix A: SU-SISO model Eqs. (38)-(41).
* Appendix B: Passive vs. active SISO SNR formulas Eq. (42a).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2103_15154

/-! ### 1. Rayleigh First and Second Moments of Circularly Symmetric Complex Gaussians -/

/-- The modulus pushforward of `stdComplexGaussianMeasure` is the two-degree chi law with scale
`√(1 / 2)` (standard Rayleigh distribution). -/
theorem map_norm_stdComplexGaussianMeasure :
    stdComplexGaussianMeasure.map (fun z : ℂ ↦ ‖z‖) = chiMeasure 2 (Real.sqrt (1 / 2)) := by
  let μ1 : Measure (Fin 1 → ℂ) := properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1
  have hZ : HasLaw (id : (Fin 1 → ℂ) → Fin 1 → ℂ) μ1 μ1 := ⟨aemeasurable_id, Measure.map_id⟩
  have hnorm := hZ.norm_sub_eval_properComplexGaussianMeasure Matrix.PosSemidef.one 0
    (by simp)
  rw [stdComplexGaussianMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def, Pi.zero_apply, sub_zero, Matrix.one_apply_eq,
    Complex.one_re, id_eq] using hnorm.map_eq

/-- Integrability of `‖z‖` under `stdComplexGaussianMeasure`. -/
theorem integrable_norm_stdComplexGaussianMeasure :
    Integrable (fun z : ℂ ↦ ‖z‖) stdComplexGaussianMeasure := by
  have hint : Integrable (fun x : ℝ ↦ x) (chiMeasure 2 (Real.sqrt (1 / 2))) := by
    simpa only [pow_one] using integrable_pow_chiMeasure 2 (Real.sqrt (1 / 2)) 1
  rw [← map_norm_stdComplexGaussianMeasure] at hint
  exact (integrable_map_measure (continuous_id.aestronglyMeasurable)
    continuous_norm.measurable.aemeasurable).mp hint

/-- First moment of the modulus of a standard complex Gaussian:
`∫ z, ‖z‖ ∂CN(0, 1) = √π / 2`. -/
theorem integral_norm_stdComplexGaussianMeasure :
    ∫ z : ℂ, ‖z‖ ∂stdComplexGaussianMeasure = Real.sqrt Real.pi / 2 := by
  have hmap : ∫ z : ℂ, ‖z‖ ∂stdComplexGaussianMeasure =
      ∫ x : ℝ, x ∂(stdComplexGaussianMeasure.map (fun z : ℂ ↦ ‖z‖)) :=
    (integral_map continuous_norm.measurable.aemeasurable
      continuous_id.aestronglyMeasurable).symm
  rw [hmap, map_norm_stdComplexGaussianMeasure,
    TauCeti.Probability.integral_id_chiMeasure (by norm_num) (by positivity)]
  have hsqrt : Real.sqrt (1 / 2) * Real.sqrt 2 = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have hgamma1 : Real.Gamma (((2 : ℝ) + 1) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hgamma2 : Real.Gamma ((2 : ℝ) / 2) = 1 := by
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one]
  rw [hgamma1, hgamma2, div_one, mul_assoc]
  calc
    Real.sqrt (1 / 2) * (Real.sqrt 2 * ((1 / 2) * Real.sqrt Real.pi))
        = (Real.sqrt (1 / 2) * Real.sqrt 2) * (1 / 2 * Real.sqrt Real.pi) := by ring
    _ = Real.sqrt Real.pi / 2 := by rw [hsqrt]; ring

/-- Integrability of `‖z‖ ^ 2` under `stdComplexGaussianMeasure`. -/
theorem integrable_norm_sq_stdComplexGaussianMeasure :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) stdComplexGaussianMeasure := by
  have hint : Integrable (fun x : ℝ ↦ x ^ 2) (chiMeasure 2 (Real.sqrt (1 / 2))) :=
    integrable_pow_chiMeasure 2 (Real.sqrt (1 / 2)) 2
  rw [← map_norm_stdComplexGaussianMeasure] at hint
  exact (integrable_map_measure ((continuous_pow 2).aestronglyMeasurable)
    continuous_norm.measurable.aemeasurable).mp hint

private lemma scalar_cov_posSemidef (ι : Type*) [DecidableEq ι] (ϱ : ℝ) :
    ((ϱ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  convert (Matrix.PosSemidef.one (n := ι) (R := ℂ)).smul (sq_nonneg ϱ) using 1
  ext i j
  simp [Complex.real_smul]

/-- Scaling `stdComplexGaussianMeasure` by `ϱ : ℝ` yields the `Fin 1` coordinate marginal of
`properComplexGaussianMeasure 0 ((ϱ^2 : ℂ) • 1)`. -/
theorem map_eval_properComplexGaussianMeasure_sq_smul_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] (ϱ : ℝ) (i : ι) :
    (properComplexGaussianMeasure (0 : ι → ℂ) ((ϱ ^ 2 : ℂ) • 1)).map (fun w ↦ w i) =
      stdComplexGaussianMeasure.map (fun z : ℂ ↦ (ϱ : ℂ) * z) := by
  have haff := map_affine_properComplexGaussianMeasure (0 : ι → ℂ)
    (Matrix.PosSemidef.one (n := ι) (R := ℂ)) ((ϱ : ℂ) • (1 : Matrix ι ι ℂ)) 0
  have hcov : ((ϱ : ℂ) • (1 : Matrix ι ι ℂ)) * 1 *
      ((ϱ : ℂ) • (1 : Matrix ι ι ℂ))ᴴ = (ϱ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ) := by
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.mul_one,
      Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal, sq]
  rw [Matrix.mulVec_zero, add_zero, hcov] at haff
  have hcomp := map_comp_properComplexGaussianMeasure (0 : ι → ℂ)
    (Matrix.PosSemidef.one (n := ι) (R := ℂ)) (fun _ : Fin 1 ↦ i)
  have hsub : (1 : Matrix ι ι ℂ).submatrix (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ i) = 1 := by
    ext a b
    fin_cases a
    fin_cases b
    simp
  rw [show (0 : ι → ℂ) ∘ (fun _ : Fin 1 ↦ i) = 0 from rfl, hsub] at hcomp
  rw [← haff, Measure.map_map (by fun_prop) (by fun_prop), stdComplexGaussianMeasure_def,
    ← hcomp, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext w
  simp [Matrix.smul_mulVec, Matrix.one_mulVec]

/-- For any finite index type `ι` and real scale `ϱ`, `properComplexGaussianMeasure 0 ((ϱ^2) • 1)`
equals the product measure of `stdComplexGaussianMeasure.map (fun z ↦ (ϱ : ℂ) * z)`. -/
theorem properComplexGaussianMeasure_sq_smul_one_eq_pi (ι : Type*) [Fintype ι] [DecidableEq ι]
    (ϱ : ℝ) :
    properComplexGaussianMeasure (0 : ι → ℂ) ((ϱ ^ 2 : ℂ) • 1) =
      Measure.pi (fun _ : ι ↦ stdComplexGaussianMeasure.map (fun z : ℂ ↦ (ϱ : ℂ) * z)) := by
  have haff := map_affine_properComplexGaussianMeasure (0 : ι → ℂ)
    (Matrix.PosSemidef.one (n := ι) (R := ℂ)) ((ϱ : ℂ) • (1 : Matrix ι ι ℂ)) 0
  have hcov : ((ϱ : ℂ) • (1 : Matrix ι ι ℂ)) * 1 *
      ((ϱ : ℂ) • (1 : Matrix ι ι ℂ))ᴴ = (ϱ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ) := by
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.mul_one,
      Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal, sq]
  rw [Matrix.mulVec_zero, add_zero, hcov] at haff
  rw [← haff, properComplexGaussianMeasure_zero_one_eq_pi]
  have hind : iIndepFun (fun (i : ι) (z : ι → ℂ) ↦ (ϱ : ℂ) * z i)
      (Measure.pi fun _ : ι ↦ stdComplexGaussianMeasure) :=
    (iIndepFun_pi (μ := fun _ : ι ↦ stdComplexGaussianMeasure)
      (fun _ ↦ aemeasurable_id)).comp (fun _ z ↦ (ϱ : ℂ) * z) (fun _ ↦ by fun_prop)
  have hlaw (i : ι) : HasLaw (fun z : ι → ℂ ↦ (ϱ : ℂ) * z i)
      (stdComplexGaussianMeasure.map (fun z : ℂ ↦ (ϱ : ℂ) * z))
      (Measure.pi fun _ : ι ↦ stdComplexGaussianMeasure) :=
    (HasLaw.mk (by fun_prop) rfl).comp
      ⟨(measurable_pi_apply i).aemeasurable,
        (measurePreserving_eval (fun _ : ι ↦ stdComplexGaussianMeasure) i).map_eq⟩
  have hpi := (hind.hasLaw_pi hlaw).map_eq
  rw [show (fun z : ι → ℂ ↦ ((ϱ : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ z + 0) =
      (fun z i ↦ (ϱ : ℂ) * z i) by
    ext z i; simp [Matrix.smul_mulVec, Matrix.one_mulVec]]
  exact hpi

/-- Integrability of `‖z‖` under `stdComplexGaussianMeasure.map (fun z ↦ (ϱ : ℂ) * z)`. -/
theorem integrable_norm_map_mul_stdComplexGaussianMeasure (ϱ : ℝ) :
    Integrable (fun z : ℂ ↦ ‖z‖)
      (stdComplexGaussianMeasure.map (fun z : ℂ ↦ (ϱ : ℂ) * z)) := by
  rw [integrable_map_measure continuous_norm.aestronglyMeasurable
    (continuous_const_mul (ϱ : ℂ)).measurable.aemeasurable]
  simp only [Function.comp_def, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact integrable_norm_stdComplexGaussianMeasure.const_mul |ϱ|

/-- First moment of the modulus under `CN(0, ϱ^2)`: `∫ z, ‖z‖ = ϱ * √π / 2` for `0 ≤ ϱ`. -/
theorem integral_norm_map_mul_stdComplexGaussianMeasure {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    ∫ z : ℂ, ‖z‖ ∂(stdComplexGaussianMeasure.map (fun z : ℂ ↦ (ϱ : ℂ) * z)) =
      ϱ * Real.sqrt Real.pi / 2 := by
  rw [integral_map (continuous_const_mul (ϱ : ℂ)).measurable.aemeasurable
    continuous_norm.aestronglyMeasurable]
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hϱ,
    integral_const_mul, integral_norm_stdComplexGaussianMeasure]
  ring

/-- Integrability of `‖z‖ ^ 2` under `stdComplexGaussianMeasure.map (fun z ↦ (ϱ : ℂ) * z)`. -/
theorem integrable_norm_sq_map_mul_stdComplexGaussianMeasure (ϱ : ℝ) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2)
      (stdComplexGaussianMeasure.map (fun z : ℂ ↦ (ϱ : ℂ) * z)) := by
  rw [integrable_map_measure
    (by fun_prop : Continuous fun z : ℂ ↦ ‖z‖ ^ 2).aestronglyMeasurable
    (continuous_const_mul (ϱ : ℂ)).measurable.aemeasurable]
  simp only [Function.comp_def, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact integrable_norm_sq_stdComplexGaussianMeasure.const_mul (ϱ ^ 2)

/-- Second moment of the modulus under `CN(0, ϱ^2)`: `∫ z, ‖z‖ ^ 2 = ϱ ^ 2`. -/
theorem integral_norm_sq_map_mul_stdComplexGaussianMeasure (ϱ : ℝ) :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂(stdComplexGaussianMeasure.map (fun z : ℂ ↦ (ϱ : ℂ) * z)) = ϱ ^ 2 := by
  rw [integral_map (continuous_const_mul (ϱ : ℂ)).measurable.aemeasurable
    (by fun_prop : Continuous fun z : ℂ ↦ ‖z‖ ^ 2).aestronglyMeasurable]
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    integral_const_mul, integral_norm_sq_stdComplexGaussianMeasure, mul_one]

/-- Coordinate first moment of `properComplexGaussianMeasure 0 ((ϱ^2 : ℂ) • 1)` for `0 ≤ ϱ`. -/
theorem integral_norm_eval_properComplexGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) (i : ι) :
    ∫ w : ι → ℂ, ‖w i‖ ∂properComplexGaussianMeasure (0 : ι → ℂ) ((ϱ ^ 2 : ℂ) • 1) =
      ϱ * Real.sqrt Real.pi / 2 := by
  have hmap : ∫ w : ι → ℂ, ‖w i‖
      ∂properComplexGaussianMeasure (0 : ι → ℂ) ((ϱ ^ 2 : ℂ) • 1) =
      ∫ z : ℂ, ‖z‖ ∂((properComplexGaussianMeasure (0 : ι → ℂ)
        ((ϱ ^ 2 : ℂ) • 1)).map (fun w ↦ w i)) :=
    (integral_map (measurable_pi_apply i).aemeasurable
      continuous_norm.aestronglyMeasurable).symm
  rw [hmap, map_eval_properComplexGaussianMeasure_sq_smul_one,
    integral_norm_map_mul_stdComplexGaussianMeasure hϱ]

/-- Coordinate second moment of `properComplexGaussianMeasure 0 ((ϱ^2 : ℂ) • 1)`. -/
theorem integral_norm_sq_eval_properComplexGaussianMeasure {ι : Type*} [Fintype ι]
    [DecidableEq ι] (ϱ : ℝ) (i : ι) :
    ∫ w : ι → ℂ, ‖w i‖ ^ 2 ∂properComplexGaussianMeasure (0 : ι → ℂ) ((ϱ ^ 2 : ℂ) • 1) =
      ϱ ^ 2 := by
  have h := integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : ι → ℂ)
    (scalar_cov_posSemidef ι ϱ) i
  simpa only [Pi.zero_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, ← Complex.ofReal_pow, Complex.ofReal_re] using h

/-! ### 2. SU-SISO Channel Model and Exact Optimization (Eqs. (38)-(41), (42a)) -/

/-- Received SNR of a passive RIS aided SU-SISO system without direct link for beamforming scalar
`w : ℂ` and phase shifts `θ : Fin N → ℝ`. -/
def sisoPassiveSNR {N : ℕ} (f g : Fin N → ℂ) (σsq : ℝ) (w : ℂ) (θ : Fin N → ℝ) : ℝ :=
  ‖(star f ⬝ᵥ (passiveReflectionMatrix θ *ᵥ g)) * w‖ ^ 2 / σsq

lemma sisoPassiveSNR_def {N : ℕ} :
    sisoPassiveSNR (N := N) =
      fun f g σsq w θ ↦ ‖(star f ⬝ᵥ (passiveReflectionMatrix θ *ᵥ g)) * w‖ ^ 2 / σsq := by rfl

@[simp] lemma sisoPassiveSNR_apply {N : ℕ} (f g : Fin N → ℂ) (σsq : ℝ) (w : ℂ)
    (θ : Fin N → ℝ) :
    sisoPassiveSNR f g σsq w θ =
      ‖(star f ⬝ᵥ (passiveReflectionMatrix θ *ᵥ g)) * w‖ ^ 2 / σsq := by rfl

/-- Received SNR `γ` of an active RIS aided SU-SISO system without direct link. -/
def sisoActiveSNR {N : ℕ} (f g : Fin N → ℂ) (σsq σvsq : ℝ)
    (w : ℂ) (p : ℝ) (θ : Fin N → ℝ) : ℝ :=
  ‖(p : ℂ) * (star f ⬝ᵥ (passiveReflectionMatrix θ *ᵥ g)) * w‖ ^ 2 /
    (p ^ 2 * vecNormSq ((passiveReflectionMatrix θ)ᴴ *ᵥ f) * σvsq + σsq)

lemma sisoActiveSNR_def {N : ℕ} :
    sisoActiveSNR (N := N) =
      fun (f g : Fin N → ℂ) (σsq σvsq : ℝ) (w : ℂ) (p : ℝ) (θ : Fin N → ℝ) ↦
        ‖(p : ℂ) * (star f ⬝ᵥ (passiveReflectionMatrix θ *ᵥ g)) * w‖ ^ 2 /
          (p ^ 2 * vecNormSq ((passiveReflectionMatrix θ)ᴴ *ᵥ f) * σvsq + σsq) := by rfl

@[simp] lemma sisoActiveSNR_apply {N : ℕ} (f g : Fin N → ℂ) (σsq σvsq : ℝ)
    (w : ℂ) (p : ℝ) (θ : Fin N → ℝ) :
    sisoActiveSNR f g σsq σvsq w p θ =
      ‖(p : ℂ) * (star f ⬝ᵥ (passiveReflectionMatrix θ *ᵥ g)) * w‖ ^ 2 /
        (p ^ 2 * vecNormSq ((passiveReflectionMatrix θ)ᴴ *ᵥ f) * σvsq + σsq) := by rfl

/-- BS transmit power constraint `|w|^2 ≤ P_BS^max` for the SU-SISO problem. -/
def sisoActiveBSConstraint (P_bs_max : ℝ) (w : ℂ) : Prop :=
  ‖w‖ ^ 2 ≤ P_bs_max

lemma sisoActiveBSConstraint_def :
    sisoActiveBSConstraint = fun P_bs_max w ↦ ‖w‖ ^ 2 ≤ P_bs_max := by rfl

lemma sisoActiveBSConstraint_iff (P_bs_max : ℝ) (w : ℂ) :
    sisoActiveBSConstraint P_bs_max w ↔ ‖w‖ ^ 2 ≤ P_bs_max := by rfl

/-- Active RIS reflect power constraint `p^2 ‖Θ g w‖^2 + p^2 N σ_v^2 ≤ P_A^max` for the
SU-SISO problem. -/
def sisoActiveRISConstraint {N : ℕ} (g : Fin N → ℂ) (σvsq P_a_max : ℝ)
    (w : ℂ) (p : ℝ) (θ : Fin N → ℝ) : Prop :=
  p ^ 2 * vecNormSq (passiveReflectionMatrix θ *ᵥ (w • g)) + p ^ 2 * (N : ℝ) * σvsq ≤ P_a_max

lemma sisoActiveRISConstraint_def {N : ℕ} :
    sisoActiveRISConstraint (N := N) =
      fun g σvsq P_a_max w p θ ↦
        p ^ 2 * vecNormSq (passiveReflectionMatrix θ *ᵥ (w • g)) +
          p ^ 2 * (N : ℝ) * σvsq ≤ P_a_max := by rfl

lemma sisoActiveRISConstraint_iff {N : ℕ} (g : Fin N → ℂ) (σvsq P_a_max : ℝ)
    (w : ℂ) (p : ℝ) (θ : Fin N → ℝ) :
    sisoActiveRISConstraint g σvsq P_a_max w p θ ↔
      p ^ 2 * vecNormSq (passiveReflectionMatrix θ *ᵥ (w • g)) +
        p ^ 2 * (N : ℝ) * σvsq ≤ P_a_max := by rfl

/-- Bridge connecting `sisoActiveSNR` and its power constraints to `ActiveRISSystem` from
`SystemModel.lean` when `M = 1`, `K = 1`, `h = 0`, `Ψ = (p : ℂ) • Θ`. -/
theorem sisoActiveSNR_eq_userSINR {N : ℕ} (f g : Fin N → ℂ) {σsq σvsq P_bs_max P_a_max : ℝ}
    (hσ : 0 < σsq) (hσv : 0 < σvsq) (hP_bs : 0 < P_bs_max) (hP_a : 0 < P_a_max)
    (w : ℂ) (p : ℝ) (θ : Fin N → ℝ) :
    let sys : ActiveRISSystem :=
      { M := 1, N := N, K := 1, G := Matrix.of (fun n (_ : Fin 1) ↦ g n), h := 0,
        f := fun _ ↦ f, σsq := σsq, σvsq := σvsq, pBsMax := P_bs_max, pAMax := P_a_max,
        hσsq := hσ, hσvsq := hσv, hP_bs := hP_bs, hP_a := hP_a }
    let Ψ : Matrix (Fin N) (Fin N) ℂ := (p : ℂ) • passiveReflectionMatrix θ
    let wVec : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ w
    userSINR sys Ψ wVec 0 = sisoActiveSNR f g σsq σvsq w p θ ∧
      (bsPower sys wVec ≤ P_bs_max ↔ sisoActiveBSConstraint P_bs_max w) ∧
      (risPower sys Ψ wVec ≤ P_a_max ↔ sisoActiveRISConstraint g σvsq P_a_max w p θ) := by
  intro sys Ψ wVec
  have hcol : sys.G *ᵥ wVec 0 = w • g := by
    ext n
    simp [sys, wVec, Matrix.mulVec, dotProduct, mul_comm]
  have hΨf : vecNormSq (Ψᴴ *ᵥ f) = p ^ 2 * vecNormSq ((passiveReflectionMatrix θ)ᴴ *ᵥ f) := by
    simp only [Ψ, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mulVec, vecNormSq_apply, Pi.smul_apply, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  have hΨw : vecNormSq (Ψ *ᵥ (w • g)) =
      p ^ 2 * vecNormSq (passiveReflectionMatrix θ *ᵥ (w • g)) := by
    simp only [Ψ, Matrix.smul_mulVec, vecNormSq_apply, Pi.smul_apply, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  have hfrob : frobNormSq Ψ = p ^ 2 * (N : ℝ) := by
    rw [show Ψ = Matrix.diagonal fun n ↦ (p : ℂ) * Complex.exp (Complex.I * θ n) by
      ext i j
      by_cases hij : i = j <;> simp [Ψ, passiveReflectionMatrix_apply, hij]]
    rw [frobNormSq_diagonal, vecNormSq_apply]
    have hterm (n : Fin N) : ‖(p : ℂ) * Complex.exp (Complex.I * θ n)‖ ^ 2 = p ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm (N : ℝ)]
  refine ⟨?_, ?_, ?_⟩
  · have hnum : star (equivChannel sys Ψ 0) ⬝ᵥ wVec 0 =
        (p : ℂ) * (star f ⬝ᵥ (passiveReflectionMatrix θ *ᵥ g)) * w := by
      rw [star_equivChannel_dotProduct, hcol]
      simp only [sys, wVec, Pi.zero_apply, star_zero, zero_dotProduct, zero_add, Ψ,
        Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      ring
    have hden : userInterferencePlusNoise sys Ψ wVec 0 =
        p ^ 2 * vecNormSq ((passiveReflectionMatrix θ)ᴴ *ᵥ f) * σvsq + σsq := by
      have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
      simp only [userInterferencePlusNoise_apply, herase, Finset.sum_empty, zero_add, sys, hΨf]
    rw [userSINR_apply, sisoActiveSNR_apply, hnum, hden]
  · simp [bsPower_apply, sys, wVec, vecNormSq_apply, sisoActiveBSConstraint_iff]
  · simp only [risPower_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hcol, hΨw, hfrob, sys, sisoActiveRISConstraint_iff]

/-- Optimal BS transmit scalar `w^opt = √(P_BS^max)`. -/
def sisoOptW (P_bs_max : ℝ) : ℂ :=
  (Real.sqrt P_bs_max : ℂ)

lemma sisoOptW_def : sisoOptW = fun P_bs_max ↦ (Real.sqrt P_bs_max : ℂ) := by rfl

@[simp] lemma sisoOptW_apply (P_bs_max : ℝ) :
    sisoOptW P_bs_max = (Real.sqrt P_bs_max : ℂ) := by rfl

/-- Optimal RIS phase shift `θ_n^opt = arg(f_n) - arg(g_n)`. -/
def sisoOptTheta {N : ℕ} (f g : Fin N → ℂ) (n : Fin N) : ℝ :=
  Complex.arg (f n) - Complex.arg (g n)

lemma sisoOptTheta_def {N : ℕ} :
    sisoOptTheta (N := N) = fun f g n ↦ Complex.arg (f n) - Complex.arg (g n) := by rfl

@[simp] lemma sisoOptTheta_apply {N : ℕ} (f g : Fin N → ℂ) (n : Fin N) :
    sisoOptTheta f g n = Complex.arg (f n) - Complex.arg (g n) := by rfl

/-- Optimal common active RIS amplification factor `p^opt`. -/
def sisoOptP {N : ℕ} (g : Fin N → ℂ) (σvsq P_bs_max P_a_max : ℝ) : ℝ :=
  Real.sqrt (P_a_max / (P_bs_max * vecNormSq g + (N : ℝ) * σvsq))

lemma sisoOptP_def {N : ℕ} :
    sisoOptP (N := N) =
      fun g σvsq P_bs_max P_a_max ↦
        Real.sqrt (P_a_max / (P_bs_max * vecNormSq g + (N : ℝ) * σvsq)) := by rfl

@[simp] lemma sisoOptP_apply {N : ℕ} (g : Fin N → ℂ) (σvsq P_bs_max P_a_max : ℝ) :
    sisoOptP g σvsq P_bs_max P_a_max =
      Real.sqrt (P_a_max / (P_bs_max * vecNormSq g + (N : ℝ) * σvsq)) := by rfl

private lemma vecNormSq_passiveReflectionMatrix_conjTranspose_mulVec {N : ℕ}
    (θ : Fin N → ℝ) (f : Fin N → ℂ) :
    vecNormSq ((passiveReflectionMatrix θ)ᴴ *ᵥ f) = vecNormSq f := by
  simp only [vecNormSq_apply, passiveReflectionMatrix_apply, Matrix.diagonal_conjTranspose,
    Matrix.mulVec_diagonal, Pi.star_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hconj : star (Complex.exp (Complex.I * (θ n : ℂ))) =
      Complex.exp (((-(θ n) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal, mul_comm]
  rw [hconj, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma vecNormSq_passiveReflectionMatrix_mulVec {N : ℕ}
    (θ : Fin N → ℝ) (x : Fin N → ℂ) :
    vecNormSq (passiveReflectionMatrix θ *ᵥ x) = vecNormSq x := by
  simp only [vecNormSq_apply, passiveReflectionMatrix_apply, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma vecNormSq_smul {N : ℕ} (w : ℂ) (g : Fin N → ℂ) :
    vecNormSq (w • g) = ‖w‖ ^ 2 * vecNormSq g := by
  simp only [vecNormSq_apply, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]

/-- Unconditional elementwise phase alignment for `θ_n^opt = arg(f_n) - arg(g_n)`:
`star (f n) * exp (I * θ_n^opt) * g n = ‖f n‖ * ‖g n‖`. -/
theorem star_mul_exp_sisoOptTheta_mul (z w : ℂ) :
    star z * Complex.exp (Complex.I * ((Complex.arg z - Complex.arg w : ℝ) : ℂ)) * w =
      ((‖z‖ * ‖w‖ : ℝ) : ℂ) := by
  have hz : star z = (‖z‖ : ℂ) * Complex.exp (-(Complex.arg z * Complex.I)) := by
    have h := congrArg star (Complex.norm_mul_exp_arg_mul_I z)
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj] at h
    simpa [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_comm] using h.symm
  have hexp :
      Complex.exp (-(Complex.arg z * Complex.I)) *
        Complex.exp (Complex.I * ((Complex.arg z - Complex.arg w : ℝ) : ℂ)) *
        Complex.exp (Complex.arg w * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have hzero : -(Complex.arg z * Complex.I) +
        Complex.I * ((Complex.arg z - Complex.arg w : ℝ) : ℂ) +
        Complex.arg w * Complex.I = 0 := by
      push_cast
      ring
    rw [hzero, Complex.exp_zero]
  conv_lhs =>
    arg 1; arg 1; rw [hz]
  conv_lhs =>
    arg 2; rw [← Complex.norm_mul_exp_arg_mul_I w]
  calc
    ((‖z‖ : ℂ) * Complex.exp (-(Complex.arg z * Complex.I))) *
        Complex.exp (Complex.I * ((Complex.arg z - Complex.arg w : ℝ) : ℂ)) *
        ((‖w‖ : ℂ) * Complex.exp (Complex.arg w * Complex.I))
        = (‖z‖ : ℂ) * (‖w‖ : ℂ) *
            (Complex.exp (-(Complex.arg z * Complex.I)) *
              Complex.exp (Complex.I * ((Complex.arg z - Complex.arg w : ℝ) : ℂ)) *
              Complex.exp (Complex.arg w * Complex.I)) := by ring
    _ = ((‖z‖ * ‖w‖ : ℝ) : ℂ) := by rw [hexp, mul_one, Complex.ofReal_mul]

/-- Coherent summation under `sisoOptTheta`:
`f^H Θ^opt g = ∑ n, ‖f n‖ * ‖g n‖`. -/
theorem dotProduct_passiveReflectionMatrix_sisoOptTheta {N : ℕ} (f g : Fin N → ℂ) :
    star f ⬝ᵥ (passiveReflectionMatrix (sisoOptTheta f g) *ᵥ g) =
      ((∑ n : Fin N, ‖f n‖ * ‖g n‖ : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, passiveReflectionMatrix_apply, Matrix.mulVec_diagonal,
    sisoOptTheta_apply]
  simp_rw [← mul_assoc, star_mul_exp_sisoOptTheta_mul, Complex.ofReal_sum]

/-- Triangle inequality bound for the cascaded channel inner product under any phase shifts `θ`. -/
theorem norm_dotProduct_passiveReflectionMatrix_le {N : ℕ}
    (f g : Fin N → ℂ) (θ : Fin N → ℝ) :
    ‖star f ⬝ᵥ (passiveReflectionMatrix θ *ᵥ g)‖ ≤ ∑ n : Fin N, ‖f n‖ * ‖g n‖ := by
  simp only [dotProduct, Pi.star_apply, passiveReflectionMatrix_apply, Matrix.mulVec_diagonal]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_star, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Feasibility of `(sisoOptW, sisoOptP, sisoOptTheta)` for the BS and active RIS power
constraints. -/
theorem sisoOpt_feasible {N : ℕ} (f g : Fin N → ℂ) {σvsq P_bs_max P_a_max : ℝ}
    (hσv : 0 ≤ σvsq) (hP_bs : 0 ≤ P_bs_max) (hP_a : 0 ≤ P_a_max) :
    sisoActiveBSConstraint P_bs_max (sisoOptW P_bs_max) ∧
      sisoActiveRISConstraint g σvsq P_a_max (sisoOptW P_bs_max)
        (sisoOptP g σvsq P_bs_max P_a_max) (sisoOptTheta f g) := by
  have hw : ‖sisoOptW P_bs_max‖ ^ 2 = P_bs_max := by
    rw [sisoOptW_apply, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hP_bs]
  refine ⟨by rw [sisoActiveBSConstraint_iff, hw], ?_⟩
  rw [sisoActiveRISConstraint_iff, vecNormSq_passiveReflectionMatrix_mulVec, vecNormSq_smul, hw]
  have hg_nonneg : 0 ≤ vecNormSq g := vecNormSq_nonneg g
  set denom : ℝ := P_bs_max * vecNormSq g + (N : ℝ) * σvsq
  have hdenom : 0 ≤ denom := by positivity
  rw [sisoOptP_apply, Real.sq_sqrt (div_nonneg hP_a hdenom)]
  rw [mul_assoc (P_a_max / denom) (N : ℝ) σvsq, ← mul_add]
  have hsimp : P_a_max / denom * (P_bs_max * vecNormSq g + (N : ℝ) * σvsq) =
      (P_a_max / denom) * denom := rfl
  rw [hsimp]
  by_cases h0 : denom = 0
  · simp [h0, hP_a]
  · rw [div_mul_cancel₀ _ h0]

/-- Closed-form maximum achievable passive RIS SNR. -/
theorem sisoPassiveSNR_opt_eq {N : ℕ} (f g : Fin N → ℂ) (σsq : ℝ)
    {P_bs_max : ℝ} (hP_bs : 0 ≤ P_bs_max) :
    sisoPassiveSNR f g σsq (sisoOptW P_bs_max) (sisoOptTheta f g) =
      P_bs_max * (∑ n : Fin N, ‖f n‖ * ‖g n‖) ^ 2 / σsq := by
  rw [sisoPassiveSNR_apply, dotProduct_passiveReflectionMatrix_sisoOptTheta, sisoOptW_apply,
    norm_mul, mul_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hP_bs, mul_comm _ P_bs_max]

/-- Global optimality of `(sisoOptW, sisoOptTheta)` for the passive RIS SU-SISO SNR. -/
theorem sisoPassiveSNR_le_opt {N : ℕ} (f g : Fin N → ℂ) {σsq P_bs_max : ℝ}
    (hσ : 0 ≤ σsq) (hP_bs : 0 ≤ P_bs_max) {w : ℂ} {θ : Fin N → ℝ}
    (hw : sisoActiveBSConstraint P_bs_max w) :
    sisoPassiveSNR f g σsq w θ ≤
      sisoPassiveSNR f g σsq (sisoOptW P_bs_max) (sisoOptTheta f g) := by
  rw [sisoPassiveSNR_opt_eq f g σsq hP_bs, sisoPassiveSNR_apply, norm_mul, mul_pow]
  refine div_le_div_of_nonneg_right ?_ hσ
  have hS_nonneg : 0 ≤ ∑ n : Fin N, ‖f n‖ * ‖g n‖ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h1 : ‖star f ⬝ᵥ (passiveReflectionMatrix θ *ᵥ g)‖ ^ 2 ≤
      (∑ n : Fin N, ‖f n‖ * ‖g n‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (star f ⬝ᵥ (passiveReflectionMatrix θ *ᵥ g))])
      (norm_dotProduct_passiveReflectionMatrix_le f g θ)
  have h2 : ‖w‖ ^ 2 ≤ P_bs_max := (sisoActiveBSConstraint_iff P_bs_max w).mp hw
  calc
    ‖star f ⬝ᵥ (passiveReflectionMatrix θ *ᵥ g)‖ ^ 2 * ‖w‖ ^ 2
        ≤ (∑ n : Fin N, ‖f n‖ * ‖g n‖) ^ 2 * P_bs_max :=
      mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
    _ = P_bs_max * (∑ n : Fin N, ‖f n‖ * ‖g n‖) ^ 2 := mul_comm _ _

/-- Closed-form maximum achievable active RIS SNR. -/
theorem sisoActiveSNR_opt_eq {N : ℕ} (f g : Fin N → ℂ) {σsq σvsq P_bs_max P_a_max : ℝ}
    (hσ : 0 < σsq) (hσv : 0 < σvsq) (hP_bs : 0 ≤ P_bs_max) (hP_a : 0 ≤ P_a_max) :
    sisoActiveSNR f g σsq σvsq (sisoOptW P_bs_max)
        (sisoOptP g σvsq P_bs_max P_a_max) (sisoOptTheta f g) =
      (P_bs_max * P_a_max * (∑ n : Fin N, ‖f n‖ * ‖g n‖) ^ 2) /
        (P_a_max * σvsq * vecNormSq f + σsq * (P_bs_max * vecNormSq g + (N : ℝ) * σvsq)) := by
  have hf_nonneg : 0 ≤ vecNormSq f := vecNormSq_nonneg f
  have hg_nonneg : 0 ≤ vecNormSq g := vecNormSq_nonneg g
  set denom : ℝ := P_bs_max * vecNormSq g + (N : ℝ) * σvsq
  set S : ℝ := ∑ n : Fin N, ‖f n‖ * ‖g n‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hdenom : 0 ≤ denom := by positivity
  rw [sisoActiveSNR_apply, dotProduct_passiveReflectionMatrix_sisoOptTheta,
    vecNormSq_passiveReflectionMatrix_conjTranspose_mulVec, sisoOptW_apply, sisoOptP_apply]
  have hnum :
      ‖((Real.sqrt (P_a_max / denom) : ℝ) : ℂ) * (S : ℂ) * (Real.sqrt P_bs_max : ℂ)‖ ^ 2 =
        P_bs_max * (P_a_max / denom) * S ^ 2 := by
    rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hS,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg hP_a hdenom),
      Real.sq_sqrt hP_bs]
    ring
  rw [hnum, Real.sq_sqrt (div_nonneg hP_a hdenom)]
  by_cases h0 : denom = 0
  · have hN0 : N = 0 := by
      have : (N : ℝ) * σvsq = 0 := by
        linarith [mul_nonneg hP_bs hg_nonneg,
          mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hσv.le]
      rcases mul_eq_zero.mp this with hN | hσ0
      · exact Nat.cast_eq_zero.mp hN
      · exact absurd hσ0 hσv.ne'
    subst hN0
    simp [S]
  · have hden_pos : 0 < P_a_max * σvsq * vecNormSq f + σsq * denom :=
      add_pos_of_nonneg_of_pos (by positivity) (mul_pos hσ (lt_of_le_of_ne hdenom (Ne.symm h0)))
    have hden_lhs : 0 < P_a_max / denom * vecNormSq f * σvsq + σsq := by positivity
    field_simp [h0, hden_pos.ne', hden_lhs.ne']

/-- Global optimality of `(sisoOptW, sisoOptP, sisoOptTheta)` over all feasible `(w, p, θ)` for
the active RIS SU-SISO SNR maximization problem. -/
theorem sisoActiveSNR_le_opt {N : ℕ} (f g : Fin N → ℂ) {σsq σvsq P_bs_max P_a_max : ℝ}
    (hσ : 0 < σsq) (hσv : 0 < σvsq) (hP_bs : 0 ≤ P_bs_max) (hP_a : 0 ≤ P_a_max)
    {w : ℂ} {p : ℝ} {θ : Fin N → ℝ}
    (hw : sisoActiveBSConstraint P_bs_max w)
    (hp : sisoActiveRISConstraint g σvsq P_a_max w p θ) :
    sisoActiveSNR f g σsq σvsq w p θ ≤
      sisoActiveSNR f g σsq σvsq (sisoOptW P_bs_max)
        (sisoOptP g σvsq P_bs_max P_a_max) (sisoOptTheta f g) := by
  have hf_nonneg : 0 ≤ vecNormSq f := vecNormSq_nonneg f
  have hg_nonneg : 0 ≤ vecNormSq g := vecNormSq_nonneg g
  rw [sisoActiveSNR_opt_eq f g hσ hσv hP_bs hP_a]
  by_cases hN : N = 0
  · subst hN
    simp [sisoActiveSNR_apply]
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [sisoActiveSNR_apply, vecNormSq_passiveReflectionMatrix_conjTranspose_mulVec]
    set S : ℝ := ∑ n : Fin N, ‖f n‖ * ‖g n‖
    have hS_nonneg : 0 ≤ S :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    set u : ℝ := ‖w‖ ^ 2
    set q : ℝ := p ^ 2
    have hu_nonneg : 0 ≤ u := sq_nonneg _
    have hq_nonneg : 0 ≤ q := sq_nonneg _
    have hu_le : u ≤ P_bs_max := (sisoActiveBSConstraint_iff P_bs_max w).mp hw
    have hq_le : q * (u * vecNormSq g + (N : ℝ) * σvsq) ≤ P_a_max := by
      have hp' := (sisoActiveRISConstraint_iff g σvsq P_a_max w p θ).mp hp
      rw [vecNormSq_passiveReflectionMatrix_mulVec, vecNormSq_smul] at hp'
      linarith
    have hden1 : 0 < q * vecNormSq f * σvsq + σsq := by positivity
    have hden2 : 0 < P_a_max * σvsq * vecNormSq f +
        σsq * (P_bs_max * vecNormSq g + (N : ℝ) * σvsq) :=
      add_pos_of_nonneg_of_pos (by positivity)
        (mul_pos hσ (add_pos_of_nonneg_of_pos (by positivity) (mul_pos hN_pos hσv)))
    rw [div_le_div_iff₀ hden1 hden2]
    have hnum_le : ‖(p : ℂ) * (star f ⬝ᵥ (passiveReflectionMatrix θ *ᵥ g)) * w‖ ^ 2 ≤
        q * u * S ^ 2 := by
      rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have htri : ‖star f ⬝ᵥ (passiveReflectionMatrix θ *ᵥ g)‖ ^ 2 ≤ S ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (star f ⬝ᵥ (passiveReflectionMatrix θ *ᵥ g))])
          (norm_dotProduct_passiveReflectionMatrix_le f g θ)
      calc
        q * ‖star f ⬝ᵥ (passiveReflectionMatrix θ *ᵥ g)‖ ^ 2 * u
            = q * u * ‖star f ⬝ᵥ (passiveReflectionMatrix θ *ᵥ g)‖ ^ 2 := by ring
        _ ≤ q * u * S ^ 2 := mul_le_mul_of_nonneg_left htri (mul_nonneg hq_nonneg hu_nonneg)
    have hdiff :
        P_bs_max * P_a_max * (q * vecNormSq f * σvsq + σsq) -
          q * u * (P_a_max * σvsq * vecNormSq f +
            σsq * (P_bs_max * vecNormSq g + (N : ℝ) * σvsq)) =
        q * (P_bs_max - u) * (P_a_max * σvsq * vecNormSq f + σsq * (N : ℝ) * σvsq) +
          σsq * P_bs_max * (P_a_max - q * (u * vecNormSq g + (N : ℝ) * σvsq)) := by
      ring
    have hdiff_nonneg :
        q * u * (P_a_max * σvsq * vecNormSq f +
          σsq * (P_bs_max * vecNormSq g + (N : ℝ) * σvsq)) ≤
        P_bs_max * P_a_max * (q * vecNormSq f * σvsq + σsq) := by
      have hterm1 : 0 ≤ q * (P_bs_max - u) *
          (P_a_max * σvsq * vecNormSq f + σsq * (N : ℝ) * σvsq) :=
        mul_nonneg (mul_nonneg hq_nonneg (sub_nonneg.mpr hu_le)) (by positivity)
      have hterm2 : 0 ≤ σsq * P_bs_max *
          (P_a_max - q * (u * vecNormSq g + (N : ℝ) * σvsq)) :=
        mul_nonneg (mul_nonneg hσ.le hP_bs) (sub_nonneg.mpr hq_le)
      linarith
    calc
      ‖(p : ℂ) * (star f ⬝ᵥ (passiveReflectionMatrix θ *ᵥ g)) * w‖ ^ 2 *
          (P_a_max * σvsq * vecNormSq f + σsq * (P_bs_max * vecNormSq g + (N : ℝ) * σvsq))
          ≤ q * u * S ^ 2 *
              (P_a_max * σvsq * vecNormSq f + σsq * (P_bs_max * vecNormSq g + (N : ℝ) * σvsq)) :=
        mul_le_mul_of_nonneg_right hnum_le hden2.le
      _ = S ^ 2 * (q * u * (P_a_max * σvsq * vecNormSq f +
            σsq * (P_bs_max * vecNormSq g + (N : ℝ) * σvsq))) := by ring
      _ ≤ S ^ 2 * (P_bs_max * P_a_max * (q * vecNormSq f * σvsq + σsq)) :=
        mul_le_mul_of_nonneg_left hdiff_nonneg (sq_nonneg _)
      _ = P_bs_max * P_a_max * S ^ 2 * (q * vecNormSq f * σvsq + σsq) := by ring

end Papers.arxiv_2103_15154
