module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingya Long, Zhengbang Li, Wei Zhang,
   Qizhai Li, "The Cauchy Combination Test under Arbitrary Dependence Structures",
   arXiv:2107.06040 (v4), https://arxiv.org/abs/2107.06040. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Distributions.GaussianResolvent
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Bivariate Normal Upper-Tail Asymptotics

Uniform upper-tail asymptotics for bivariate standard normal random vectors `(X, Y)` with
correlation `ρ ∈ [-δ, δ]`, `0 < δ < 1`, corresponding to Proposition 1 (`\label{le3}`, Berman 1962)
of `arXiv:2107.06040v4` (*The Cauchy Combination Test under Arbitrary Dependence Structures* by
Mingya Long, Zhengbang Li, Wei Zhang, and Qizhai Li):

1. The asymptotic upper-tail rate
   `bivariateNormalTailAsymp ρ c =`
   `(2 * π * √(1 - ρ) * c ^ 2)⁻¹ * exp (-c ^ 2 / (1 + ρ)) * (1 + ρ) ^ (3 / 2)`.
2. Exact 2D Gaussian integral representation for `P(X > c, Y > c)` when `(X, Y)` has bivariate
   standard normal distribution with correlation `ρ ∈ (-1, 1)`, plus a `HasLaw` constructor from
   independent standard normal variables `X, W`.
3. Explicit uniform sandwich bounds valid for all `c > 0` and `|ρ| ≤ δ < 1`:
   `bivariateNormalTailAsymp ρ c * (1 - 16 / ((1 - δ) * c ^ 2)) ≤ P(X > c, Y > c) ≤`
   `bivariateNormalTailAsymp ρ c`.
4. Uniform convergence `P(X > c, Y > c) / bivariateNormalTailAsymp ρ c → 1` as `c → ∞`, uniformly
   for `ρ ∈ [-δ, δ]`.

## Main declarations

- `Papers.«arxiv-2107.06040».bivariateNormalTailAsymp`,
  `Papers.«arxiv-2107.06040».bivariateNormalTailAsymp_def`,
  `Papers.«arxiv-2107.06040».bivariateNormalTailAsymp_apply`,
  `Papers.«arxiv-2107.06040».bivariateNormalTailAsymp_pos`,
  `Papers.«arxiv-2107.06040».bivariateNormalTailAsymp_eq_inv_sqrt_one_sub_sq`
- `Papers.«arxiv-2107.06040».hasLaw_bivariate_of_iid_gaussianReal`,
  `Papers.«arxiv-2107.06040».measureReal_bivariate_Ioi_eq_multivariateGaussian`,
  `Papers.«arxiv-2107.06040».measureReal_multivariateGaussian_bivariate_Ioi_eq_integral`
- `Papers.«arxiv-2107.06040».measureReal_multivariateGaussian_bivariate_Ioi_le`,
  `Papers.«arxiv-2107.06040».bivariateNormalTailAsymp_mul_sub_le_measureReal_bivariate_Ioi`
- `Papers.«arxiv-2107.06040».tendstoUniformlyOn_multivariateGaussian_bivariate_Ioi_div_asymp`,
  `Papers.«arxiv-2107.06040».proposition1_berman_bivariate_normal_tail`

## Source correspondence

- `ArkivCCT.tex` (`arXiv:2107.06040v4`):
  - Section 5, Proposition 1 (`\label{le3}`, `ArkivCCT.tex:342–347`):
    `bivariateNormalTailAsymp`,
    `tendstoUniformlyOn_multivariateGaussian_bivariate_Ioi_div_asymp`,
    `proposition1_berman_bivariate_normal_tail`.

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_06040

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Bivariate Normal Upper-Tail Asymptotic Rate -/

/-- The asymptotic upper-tail rate `[2π(1 - ρ)^{1/2} c^2]^{-1} exp(-c^2 / (1 + ρ)) (1 + ρ)^{3/2}`
for a standard bivariate normal vector with correlation `ρ` at threshold `c`. -/
@[expose] def bivariateNormalTailAsymp (ρ c : ℝ) : ℝ :=
  (2 * π * Real.sqrt (1 - ρ) * c ^ 2)⁻¹ * Real.exp (-c ^ 2 / (1 + ρ)) *
    (1 + ρ) ^ ((3 : ℝ) / 2)

/-- Definitional unfolding of `bivariateNormalTailAsymp`. -/
theorem bivariateNormalTailAsymp_def (ρ c : ℝ) :
    bivariateNormalTailAsymp ρ c =
      (2 * π * Real.sqrt (1 - ρ) * c ^ 2)⁻¹ * Real.exp (-c ^ 2 / (1 + ρ)) *
        (1 + ρ) ^ ((3 : ℝ) / 2) := rfl

/-- Pointwise evaluation of `bivariateNormalTailAsymp`. -/
@[simp, grind =]
theorem bivariateNormalTailAsymp_apply (ρ c : ℝ) :
    bivariateNormalTailAsymp ρ c =
      (2 * π * Real.sqrt (1 - ρ) * c ^ 2)⁻¹ * Real.exp (-c ^ 2 / (1 + ρ)) *
        (1 + ρ) ^ ((3 : ℝ) / 2) := rfl

/-- Positivity of `bivariateNormalTailAsymp ρ c` for `ρ ∈ (-1, 1)` and `c ≠ 0`. -/
theorem bivariateNormalTailAsymp_pos {ρ c : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hc : c ≠ 0) :
    0 < bivariateNormalTailAsymp ρ c := by
  rw [bivariateNormalTailAsymp_def]
  have h1 : 0 < 1 - ρ := by linarith
  have h2 : 0 < 1 + ρ := by linarith
  have h3 : 0 < (1 + ρ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos h2 _
  positivity

/-- Equivalent factored expression for `bivariateNormalTailAsymp ρ c` separating the 2D Gaussian
normalizing constant `(2 * π * √(1 - ρ ^ 2))⁻¹`, the Jacobian `c⁻¹ ^ 2`, the leading exponential
`exp (-c ^ 2 / (1 + ρ))`, and the double exponential integral `(1 + ρ) ^ 2`. -/
theorem bivariateNormalTailAsymp_eq_inv_sqrt_one_sub_sq {ρ c : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (hc : 0 < c) :
    bivariateNormalTailAsymp ρ c =
      (2 * π * Real.sqrt (1 - ρ ^ 2))⁻¹ * c⁻¹ ^ 2 * Real.exp (-c ^ 2 / (1 + ρ)) *
        (1 + ρ) ^ 2 := by
  have hsub : 0 < 1 - ρ := by linarith
  have hadd : 0 < 1 + ρ := by linarith
  have hsq : Real.sqrt (1 - ρ ^ 2) = Real.sqrt (1 - ρ) * Real.sqrt (1 + ρ) := by
    have hfac : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
    rw [hfac, Real.sqrt_mul hsub.le]
  have hrpow : (1 + ρ) ^ ((3 : ℝ) / 2) = (1 + ρ) ^ 2 * (Real.sqrt (1 + ρ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hadd.le, ← Real.rpow_natCast (1 + ρ) 2,
      ← Real.rpow_add hadd]
    norm_num
  rw [bivariateNormalTailAsymp_def, hsq, hrpow]
  have hne1 : Real.sqrt (1 - ρ) ≠ 0 := (Real.sqrt_pos.mpr hsub).ne'
  have hne2 : Real.sqrt (1 + ρ) ≠ 0 := (Real.sqrt_pos.mpr hadd).ne'
  field_simp [pi_ne_zero, hc.ne', hne1, hne2]

/-! ### 2. Bivariate Normal Joint Upper-Tail Probability as a 2D Integral -/

private noncomputable def bivariateCholeskyMap (ρ : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p.1 else ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)

private lemma continuous_bivariateCholeskyMap (ρ : ℝ) : Continuous (bivariateCholeskyMap ρ) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · have : (fun p : ℝ × ℝ ↦ if (0 : Fin 2) = 0 then p.1 else
        ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2) = fun p ↦ p.1 := by ext p; simp
    change Continuous (fun p : ℝ × ℝ ↦ if (0 : Fin 2) = 0 then p.1 else
      ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)
    rw [this]; fun_prop
  · have : (fun p : ℝ × ℝ ↦ if (1 : Fin 2) = 0 then p.1 else
        ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2) =
        fun p ↦ ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2 := by ext p; simp
    change Continuous (fun p : ℝ × ℝ ↦ if (1 : Fin 2) = 0 then p.1 else
      ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)
    rw [this]; fun_prop

private lemma variance_linear_unit_bivariate {ρ : ℝ}
    (hS : (bivariateCovMatrix 1 1 ρ).PosSemidef) (a b : ℝ) :
    Var[fun z : EuclideanSpace ℝ (Fin 2) ↦ a * z 0 + b * z 1;
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ)] =
      a ^ 2 + 2 * a * b * ρ + b ^ 2 := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ)
  have hid : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 μ :=
    IsGaussian.memLp_id μ 2 (by simp)
  have h0 : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) 2 μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp_memLp' hid
  have h1 : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) 2 μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp_memLp' hid
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ a * z 0 + b * z 1) =
      (fun z ↦ a * z 0) + (fun z ↦ b * z 1) := rfl
  rw [heq, variance_add (h0.const_mul a) (h1.const_mul b),
    variance_const_mul, variance_const_mul, covariance_const_mul_left, covariance_const_mul_right]
  have hc00 : Var[fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0; μ] = 1 := by
    rw [← covariance_self h0.aemeasurable]
    simpa [μ] using covariance_eval_multivariateGaussian hS 0 0
  have hc11 : Var[fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1; μ] = 1 := by
    rw [← covariance_self h1.aemeasurable]
    simpa [μ] using covariance_eval_multivariateGaussian hS 1 1
  have hc01 : cov[fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0,
      fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1; μ] = ρ := by
    simpa [μ] using covariance_eval_multivariateGaussian hS 0 1
  rw [hc00, hc11, hc01]
  ring

private lemma multivariateGaussian_bivariate_unit_eq_map {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (bivariateCholeskyMap ρ) := by
  have hD : 0 < 1 ^ 2 * 1 ^ 2 - ρ ^ 2 := by nlinarith
  have hS : (bivariateCovMatrix 1 1 ρ).PosSemidef :=
    posSemidef_bivariateCovMatrix zero_lt_one hD.le
  apply Measure.ext_of_charFunDual
  ext L
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  set t₀ : ℝ := L e0
  set t₁ : ℝ := L e1
  have hL_apply : ∀ z : EuclideanSpace ℝ (Fin 2), L z = t₀ * z 0 + t₁ * z 1 := fun z ↦ by
    have hz : z = z 0 • e0 + z 1 • e1 := by
      ext i; fin_cases i <;> simp [e0, e1]
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (z 0), mul_comm (z 1)]
  have hφ_meas : Measurable (bivariateCholeskyMap ρ) :=
    (continuous_bivariateCholeskyMap ρ).measurable
  have hrhs : charFunDual
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).map (bivariateCholeskyMap ρ)) L =
      Complex.exp (-(((t₀ ^ 2 + 2 * t₀ * t₁ * ρ + t₁ ^ 2 : ℝ) : ℂ) / 2)) := by
    rw [charFunDual_apply, integral_map hφ_meas.aemeasurable (by fun_prop)]
    have hfn : (fun p : ℝ × ℝ ↦ Complex.exp ((L (bivariateCholeskyMap ρ p) : ℂ) * Complex.I)) =
        fun p : ℝ × ℝ ↦
          Complex.exp (((t₀ + t₁ * ρ : ℝ) : ℂ) * (p.1 : ℂ) * Complex.I) *
          Complex.exp (((t₁ * Real.sqrt (1 - ρ ^ 2) : ℝ) : ℂ) * (p.2 : ℂ) * Complex.I) := by
      ext p
      rw [hL_apply, ← Complex.exp_add]
      congr 1
      simp only [bivariateCholeskyMap, ↓reduceIte, one_ne_zero]
      push_cast
      ring
    rw [hfn, integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (fun u : ℝ ↦ Complex.exp (((t₀ + t₁ * ρ : ℝ) : ℂ) * (u : ℂ) * Complex.I))
      (fun v : ℝ ↦ Complex.exp (((t₁ * Real.sqrt (1 - ρ ^ 2) : ℝ) : ℂ) * (v : ℂ) * Complex.I)),
      ← charFun_apply_real, ← charFun_apply_real, charFun_gaussianReal, charFun_gaussianReal,
      ← Complex.exp_add]
    congr 1
    have hquad : (t₀ + t₁ * ρ) ^ 2 + (t₁ * Real.sqrt (1 - ρ ^ 2)) ^ 2 =
        t₀ ^ 2 + 2 * t₀ * t₁ * ρ + t₁ ^ 2 := by
      have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith)
      nlinarith [hsq]
    have hqC := congrArg Complex.ofReal hquad
    simp only [Complex.ofReal_zero, zero_mul, mul_zero, zero_sub, NNReal.coe_one,
      Complex.ofReal_one, one_mul]
    push_cast at hqC ⊢
    linear_combination -hqC / 2
  have hlhs : charFunDual
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ)) L =
      Complex.exp (-(((t₀ ^ 2 + 2 * t₀ * t₁ * ρ + t₁ ^ 2 : ℝ) : ℂ) / 2)) := by
    rw [IsGaussian.charFunDual_eq, integral_complex_ofReal]
    have hmean : ∫ x, L x ∂(multivariateGaussian 0 (bivariateCovMatrix 1 1 ρ)) = 0 := by
      have hid1 : Integrable (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (multivariateGaussian 0 (bivariateCovMatrix 1 1 ρ)) :=
        (IsGaussian.memLp_id _ 1 (by simp)).integrable le_rfl
      have hcomm := L.integral_comp_comm hid1
      simpa only [id_eq, integral_id_multivariateGaussian, map_zero] using hcomm
    have hvar : Var[L; multivariateGaussian 0 (bivariateCovMatrix 1 1 ρ)] =
        t₀ ^ 2 + 2 * t₀ * t₁ * ρ + t₁ ^ 2 := by
      have hL_eq : (L : EuclideanSpace ℝ (Fin 2) → ℝ) =
          fun z ↦ t₀ * z 0 + t₁ * z 1 := funext hL_apply
      rw [hL_eq]
      exact variance_linear_unit_bivariate hS t₀ t₁
    rw [hmean, hvar]
    simp [div_eq_mul_inv, mul_comm]
  rw [hlhs, hrhs]

/-- If `X` and `W` are independent `N(0, 1)` random variables and `ρ ∈ (-1, 1)`, then
`(X, ρ * X + √(1 - ρ ^ 2) * W)` has law `multivariateGaussian 0 (bivariateCovMatrix 1 1 ρ)`. -/
theorem hasLaw_bivariate_of_iid_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X W : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) (hW : HasLaw W (gaussianReal 0 1) P)
    (hindep : IndepFun X W P) {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    HasLaw
      (fun ω ↦ WithLp.toLp 2
        (fun i : Fin 2 ↦ if i = 0 then X ω else ρ * X ω + Real.sqrt (1 - ρ ^ 2) * W ω))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ)) P := by
  have hprod : HasLaw (fun ω ↦ (X ω, W ω)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P :=
    hindep.hasLaw_prod hX hW
  have hφ_meas : Measurable (bivariateCholeskyMap ρ) :=
    (continuous_bivariateCholeskyMap ρ).measurable
  refine ⟨hφ_meas.comp_aemeasurable hprod.aemeasurable, ?_⟩
  have hcomp :
      (fun ω ↦ WithLp.toLp 2
        (fun i : Fin 2 ↦ if i = 0 then X ω else ρ * X ω + Real.sqrt (1 - ρ ^ 2) * W ω)) =
      bivariateCholeskyMap ρ ∘ fun ω ↦ (X ω, W ω) := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable hprod.aemeasurable,
    hprod.map_eq, ← multivariateGaussian_bivariate_unit_eq_map hρ₁ hρ₂]

/-- Pushing a bivariate standard normal law forward along coordinate projection identifies
`P(X > c, Y > c)` with the canonical `multivariateGaussian` quadrant probability. -/
theorem measureReal_bivariate_Ioi_eq_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} {ρ : ℝ}
    (hXY : HasLaw (fun ω ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then X ω else Y ω))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ)) P)
    (c : ℝ) :
    P.real {ω | c < X ω ∧ c < Y ω} =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ)).real
        {z : EuclideanSpace ℝ (Fin 2) | c < z 0 ∧ c < z 1} := by
  have hset : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | c < z 0 ∧ c < z 1} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
      |>.measurableSet
  rw [measureReal_def, measureReal_def, ← hXY.map_eq,
    Measure.map_apply_of_aemeasurable hXY.aemeasurable hset]
  congr 2

private noncomputable def bivariateNormalPDFReal (ρ x y : ℝ) : ℝ :=
  (2 * π * Real.sqrt (1 - ρ ^ 2))⁻¹ *
    Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))

private lemma bivariateNormalPDFReal_nonneg {ρ : ℝ} (x y : ℝ) :
    0 ≤ bivariateNormalPDFReal ρ x y := by
  dsimp only [bivariateNormalPDFReal]
  positivity

private lemma bivariateNormalPDFReal_eq_gaussianPDF_mul {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (x y : ℝ) :
    bivariateNormalPDFReal ρ x y =
      gaussianPDFReal 0 1 x *
        ((Real.sqrt (1 - ρ ^ 2))⁻¹ *
          gaussianPDFReal 0 1 ((y - ρ * x) / Real.sqrt (1 - ρ ^ 2))) := by
  have hD : 0 < 1 - ρ ^ 2 := by nlinarith
  have hs : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hD
  have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt hD.le
  rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one]
  dsimp only [bivariateNormalPDFReal]
  have hpi : 0 < 2 * π := by positivity
  have hsqrt_pi : Real.sqrt (2 * π) ^ 2 = 2 * π := Real.sq_sqrt hpi.le
  have hexp :
      Real.exp (-(x ^ 2 / 2)) * Real.exp (-(((y - ρ * x) / Real.sqrt (1 - ρ ^ 2)) ^ 2 / 2)) =
      Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2))) := by
    rw [← Real.exp_add]
    congr 1
    rw [div_pow, hsq]
    field_simp [hD.ne']
    ring
  calc (2 * π * Real.sqrt (1 - ρ ^ 2))⁻¹ *
        Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))
      = ((Real.sqrt (2 * π))⁻¹ * (Real.sqrt (2 * π))⁻¹ * (Real.sqrt (1 - ρ ^ 2))⁻¹) *
          (Real.exp (-(x ^ 2 / 2)) *
            Real.exp (-(((y - ρ * x) / Real.sqrt (1 - ρ ^ 2)) ^ 2 / 2))) := by
        rw [hexp]
        congr 1
        have h1 : (Real.sqrt (2 * π))⁻¹ * (Real.sqrt (2 * π))⁻¹ = (2 * π)⁻¹ := by
          rw [← mul_inv, ← sq, hsqrt_pi]
        rw [h1, mul_inv]
    _ = (Real.sqrt (2 * π))⁻¹ * Real.exp (-(x ^ 2 / 2)) *
          ((Real.sqrt (1 - ρ ^ 2))⁻¹ *
            ((Real.sqrt (2 * π))⁻¹ *
              Real.exp (-(((y - ρ * x) / Real.sqrt (1 - ρ ^ 2)) ^ 2 / 2)))) := by
        ring

/-- Exact 2D Lebesgue integral formula for the bivariate standard normal upper-tail probability
`P(Z 0 > c, Z 1 > c)` when `|ρ| < 1`. -/
theorem measureReal_multivariateGaussian_bivariate_Ioi_eq_integral {ρ : ℝ}
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (c : ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ)).real
        {z : EuclideanSpace ℝ (Fin 2) | c < z 0 ∧ c < z 1} =
      ∫ x : ℝ, ∫ y : ℝ,
        (Set.Ioi c).indicator (fun _ : ℝ ↦ (1 : ℝ)) x *
          (Set.Ioi c).indicator (fun _ : ℝ ↦ (1 : ℝ)) y *
          ((2 * π * Real.sqrt (1 - ρ ^ 2))⁻¹ *
            Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))) := by
  have hD : 0 < 1 - ρ ^ 2 := by nlinarith
  have hs : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hD
  have hset : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | c < z 0 ∧ c < z 1} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
      |>.measurableSet
  rw [multivariateGaussian_bivariate_unit_eq_map hρ₁ hρ₂, measureReal_def,
    Measure.map_apply (continuous_bivariateCholeskyMap ρ).measurable hset]
  set E : Set (ℝ × ℝ) := {p : ℝ × ℝ | c < p.1 ∧ c < ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2}
  have hpre :
      bivariateCholeskyMap ρ ⁻¹' {z : EuclideanSpace ℝ (Fin 2) | c < z 0 ∧ c < z 1} = E := by
    ext p; simp [bivariateCholeskyMap, E]
  have hE_meas : MeasurableSet E := by
    rw [← hpre]; exact hset.preimage (continuous_bivariateCholeskyMap ρ).measurable
  rw [hpre, ← measureReal_def, ← integral_indicator_one hE_meas]
  have hint_prod : Integrable (E.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine Integrable.of_bound
      ((integrable_const (1 : ℝ)).indicator hE_meas).aestronglyMeasurable 1 (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) p)]
    exact indicator_le_self' (fun _ _ ↦ zero_le_one) p
  change ∫ z : ℝ × ℝ, E.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) z
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = _
  rw [integral_prod _ hint_prod]
  have hv1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [integral_gaussianReal_eq_integral_smul hv1]
  congr 1
  ext x
  rw [smul_eq_mul, integral_gaussianReal_eq_integral_smul hv1]
  set g : ℝ → ℝ := fun w ↦
    gaussianPDFReal 0 1 w * E.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (x, w)
  have hcov_w : ∫ w : ℝ, g w =
      (Real.sqrt (1 - ρ ^ 2))⁻¹ * ∫ y : ℝ, g ((y - ρ * x) / Real.sqrt (1 - ρ ^ 2)) := by
    have h1 := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun t : ℝ ↦ g (t / Real.sqrt (1 - ρ ^ 2))) (ρ * x)
    have h2 := MeasureTheory.Measure.integral_comp_div g (Real.sqrt (1 - ρ ^ 2))
    rw [smul_eq_mul, abs_of_pos hs] at h2
    rw [h1, h2, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have hpt : ∀ y : ℝ,
      gaussianPDFReal 0 1 x *
          ((Real.sqrt (1 - ρ ^ 2))⁻¹ * g ((y - ρ * x) / Real.sqrt (1 - ρ ^ 2))) =
        (Set.Ioi c).indicator (fun _ : ℝ ↦ (1 : ℝ)) x *
          (Set.Ioi c).indicator (fun _ : ℝ ↦ (1 : ℝ)) y *
          ((2 * π * Real.sqrt (1 - ρ ^ 2))⁻¹ *
            Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))) := by
    intro y
    dsimp only [g]
    have hcond : (x, (y - ρ * x) / Real.sqrt (1 - ρ ^ 2)) ∈ E ↔ c < x ∧ c < y := by
      simp only [E, mem_ofPred_eq]
      rw [mul_div_cancel₀ _ hs.ne', add_sub_cancel]
    have hind : E.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (x, (y - ρ * x) / Real.sqrt (1 - ρ ^ 2)) =
        (Set.Ioi c).indicator (fun _ : ℝ ↦ (1 : ℝ)) x *
          (Set.Ioi c).indicator (fun _ : ℝ ↦ (1 : ℝ)) y := by
      by_cases hx : c < x
      · by_cases hy : c < y
        · have hmem : (x, (y - ρ * x) / Real.sqrt (1 - ρ ^ 2)) ∈ E := hcond.mpr ⟨hx, hy⟩
          simp [hmem, hx, hy]
        · have hmem : (x, (y - ρ * x) / Real.sqrt (1 - ρ ^ 2)) ∉ E :=
            fun h ↦ hy (hcond.mp h).2
          simp [hmem, hy]
      · have hmem : (x, (y - ρ * x) / Real.sqrt (1 - ρ ^ 2)) ∉ E :=
          fun h ↦ hx (hcond.mp h).1
        simp [hmem, hx]
    rw [hind]
    change gaussianPDFReal 0 1 x *
        ((Real.sqrt (1 - ρ ^ 2))⁻¹ *
          (gaussianPDFReal 0 1 ((y - ρ * x) / Real.sqrt (1 - ρ ^ 2)) *
            ((Set.Ioi c).indicator (fun _ : ℝ ↦ (1 : ℝ)) x *
              (Set.Ioi c).indicator (fun _ : ℝ ↦ (1 : ℝ)) y))) =
      (Set.Ioi c).indicator (fun _ : ℝ ↦ (1 : ℝ)) x *
        (Set.Ioi c).indicator (fun _ : ℝ ↦ (1 : ℝ)) y * bivariateNormalPDFReal ρ x y
    rw [bivariateNormalPDFReal_eq_gaussianPDF_mul hρ₁ hρ₂ x y]
    ring
  calc gaussianPDFReal 0 1 x * ∫ w : ℝ, gaussianPDFReal 0 1 w • E.indicator (fun _ ↦ (1 : ℝ)) (x, w)
      = gaussianPDFReal 0 1 x * ∫ w : ℝ, g w := by
        simp only [g, smul_eq_mul]
    _ = gaussianPDFReal 0 1 x *
          ((Real.sqrt (1 - ρ ^ 2))⁻¹ * ∫ y : ℝ, g ((y - ρ * x) / Real.sqrt (1 - ρ ^ 2))) := by
        rw [hcov_w]
    _ = ∫ y : ℝ, gaussianPDFReal 0 1 x *
          ((Real.sqrt (1 - ρ ^ 2))⁻¹ * g ((y - ρ * x) / Real.sqrt (1 - ρ ^ 2))) := by
        rw [← integral_const_mul, ← integral_const_mul]
    _ = ∫ y : ℝ,
          (Set.Ioi c).indicator (fun _ : ℝ ↦ (1 : ℝ)) x *
            (Set.Ioi c).indicator (fun _ : ℝ ↦ (1 : ℝ)) y *
            ((2 * π * Real.sqrt (1 - ρ ^ 2))⁻¹ *
              Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))) := by
        congr 1; ext y; exact hpt y

/-! ### 3. Explicit Uniform Sandwich Bounds -/

private lemma quadratic_exponent_decomp {ρ c u v : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (hc : c ≠ 0) :
    ((c + u / c) ^ 2 - 2 * ρ * (c + u / c) * (c + v / c) + (c + v / c) ^ 2) /
        (2 * (1 - ρ ^ 2)) =
      c ^ 2 / (1 + ρ) + (u + v) / (1 + ρ) +
        (u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2) := by
  have h1 : 1 + ρ ≠ 0 := by linarith
  have h2 : 1 - ρ ≠ 0 := by linarith
  have h3 : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  field_simp [hc, h1, h2, h3]
  ring

private lemma quadratic_remainder_nonneg {ρ c u v : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (hc : c ≠ 0) :
    0 ≤ (u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2) := by
  have hD : 0 < 1 - ρ ^ 2 := by nlinarith
  have hnum : 0 ≤ u ^ 2 - 2 * ρ * u * v + v ^ 2 := by
    have habs : |ρ| ≤ 1 := abs_le.mpr ⟨hρ₁.le, hρ₂.le⟩
    have h1 : 2 * ρ * u * v ≤ 2 * |u| * |v| := by
      calc 2 * ρ * u * v ≤ |2 * ρ * u * v| := le_abs_self _
        _ = 2 * |ρ| * |u| * |v| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * 1 * |u| * |v| := by
          gcongr
        _ = 2 * |u| * |v| := by ring
    have h2 : 2 * |u| * |v| ≤ u ^ 2 + v ^ 2 := by
      have hsq : 0 ≤ (|u| - |v|) ^ 2 := sq_nonneg _
      have hu2 : |u| ^ 2 = u ^ 2 := sq_abs u
      have hv2 : |v| ^ 2 = v ^ 2 := sq_abs v
      linarith
    linarith
  exact div_nonneg hnum (by positivity)

private lemma quadratic_remainder_le {δ ρ c u v : ℝ} (hδ₁ : δ < 1) (hρ : |ρ| ≤ δ)
    (hc : 0 < c) :
    (u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2) ≤
      (u ^ 2 + v ^ 2) / (2 * (1 - δ) * c ^ 2) := by
  have hρ_lt1 : |ρ| < 1 := hρ.trans_lt hδ₁
  have h1m : 0 < 1 - |ρ| := by linarith
  have h1p : 0 < 1 + |ρ| := by positivity
  have h1δ : 0 < 1 - δ := by linarith
  have hnum : u ^ 2 - 2 * ρ * u * v + v ^ 2 ≤ (1 + |ρ|) * (u ^ 2 + v ^ 2) := by
    have h1 : -2 * ρ * u * v ≤ 2 * |ρ| * |u| * |v| := by
      calc -2 * ρ * u * v ≤ |-2 * ρ * u * v| := le_abs_self _
        _ = 2 * |ρ| * |u| * |v| := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : 2 * |u| * |v| ≤ u ^ 2 + v ^ 2 := by
      have hsq : 0 ≤ (|u| - |v|) ^ 2 := sq_nonneg _
      have hu2 : |u| ^ 2 = u ^ 2 := sq_abs u
      have hv2 : |v| ^ 2 = v ^ 2 := sq_abs v
      linarith
    have h3 : 2 * |ρ| * |u| * |v| ≤ |ρ| * (u ^ 2 + v ^ 2) := by
      calc 2 * |ρ| * |u| * |v| = |ρ| * (2 * |u| * |v|) := by ring
        _ ≤ |ρ| * (u ^ 2 + v ^ 2) := mul_le_mul_of_nonneg_left h2 (abs_nonneg ρ)
    linarith
  have hden : 1 - ρ ^ 2 = (1 - |ρ|) * (1 + |ρ|) := by
    have : |ρ| ^ 2 = ρ ^ 2 := sq_abs ρ
    linarith
  calc (u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2)
      ≤ ((1 + |ρ|) * (u ^ 2 + v ^ 2)) / (2 * ((1 - |ρ|) * (1 + |ρ|)) * c ^ 2) := by
        rw [hden]
        exact div_le_div_of_nonneg_right hnum (by positivity)
    _ = (u ^ 2 + v ^ 2) / (2 * (1 - |ρ|) * c ^ 2) := by
        field_simp [h1p.ne', h1m.ne', hc.ne']
    _ ≤ (u ^ 2 + v ^ 2) / (2 * (1 - δ) * c ^ 2) := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

private lemma integrableOn_exp_neg_mul_Ioi {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-β * u)) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun u ↦ -β⁻¹ * Real.exp (-β * u)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt g (Real.exp (-β * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ ↦ -β * t) (-β) u := by
      simpa using (hasDerivAt_id u).const_mul (-β)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-β * t)) (Real.exp (-β * u) * (-β)) u :=
      h1.exp
    convert h2.const_mul (-β⁻¹) using 1
    field_simp [hβ.ne']
  have htend : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ β * u) atTop atTop :=
      tendsto_id.const_mul_atTop hβ
    have h2 : Tendsto (fun u : ℝ ↦ Real.exp (-(β * u))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    have h3 : Tendsto (fun u : ℝ ↦ -β⁻¹ * Real.exp (-(β * u))) atTop (𝓝 (-β⁻¹ * 0)) :=
      h2.const_mul (-β⁻¹)
    rw [mul_zero] at h3
    refine h3.congr fun u ↦ ?_
    simp only [g, neg_mul]
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun u _ ↦ (Real.exp_pos _).le) htend

private lemma integral_exp_neg_mul_Ioi {β : ℝ} (hβ : 0 < β) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-β * u) = β⁻¹ := by
  let g : ℝ → ℝ := fun u ↦ -β⁻¹ * Real.exp (-β * u)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt g (Real.exp (-β * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ ↦ -β * t) (-β) u := by
      simpa using (hasDerivAt_id u).const_mul (-β)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-β * t)) (Real.exp (-β * u) * (-β)) u :=
      h1.exp
    convert h2.const_mul (-β⁻¹) using 1
    field_simp [hβ.ne']
  have htend : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ β * u) atTop atTop :=
      tendsto_id.const_mul_atTop hβ
    have h2 : Tendsto (fun u : ℝ ↦ Real.exp (-(β * u))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    have h3 : Tendsto (fun u : ℝ ↦ -β⁻¹ * Real.exp (-(β * u))) atTop (𝓝 (-β⁻¹ * 0)) :=
      h2.const_mul (-β⁻¹)
    rw [mul_zero] at h3
    refine h3.congr fun u ↦ ?_
    simp only [g, neg_mul]
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_exp_neg_mul_Ioi hβ) htend]
  simp [g]

private lemma integrableOn_sq_mul_exp_neg_mul_Ioi {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun u : ℝ ↦ u ^ 2 * Real.exp (-β * u)) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun u ↦ -(u ^ 2 / β + 2 * u / β ^ 2 + 2 / β ^ 3) * Real.exp (-β * u)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt g (u ^ 2 * Real.exp (-β * u)) u := by
    intro u _
    have hp : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / β + 2 * t / β ^ 2 + 2 / β ^ 3))
        (-(2 * u / β + 2 / β ^ 2)) u := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / β) (2 * u / β) u := by
        simpa using ((hasDerivAt_pow 2 u).div_const β)
      have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t / β ^ 2) (2 / β ^ 2) u := by
        simpa using (((hasDerivAt_id u).const_mul 2).div_const (β ^ 2))
      exact ((h1.add h2).add_const (2 / β ^ 3)).neg
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-β * t)) (Real.exp (-β * u) * (-β)) u := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -β * t) (-β) u := by
        simpa using (hasDerivAt_id u).const_mul (-β)
      exact h1.exp
    convert hp.mul he using 1
    field_simp [hβ.ne']
    ring
  have htend : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ β * u) atTop atTop :=
      tendsto_id.const_mul_atTop hβ
    have ht2 : Tendsto (fun u : ℝ ↦ (β * u) ^ 2 * Real.exp (-(β * u))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h1
    have ht1 : Tendsto (fun u : ℝ ↦ (β * u) ^ 1 * Real.exp (-(β * u))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h1
    have ht0 : Tendsto (fun u : ℝ ↦ Real.exp (-(β * u))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    have hsum : Tendsto (fun u : ℝ ↦
        -((β ^ 3)⁻¹) * ((β * u) ^ 2 * Real.exp (-(β * u))) -
        (2 * (β ^ 3)⁻¹) * ((β * u) ^ 1 * Real.exp (-(β * u))) -
        (2 * (β ^ 3)⁻¹) * Real.exp (-(β * u))) atTop (𝓝 0) := by
      simpa using ((ht2.const_mul (-((β ^ 3)⁻¹))).sub (ht1.const_mul (2 * (β ^ 3)⁻¹))).sub
        (ht0.const_mul (2 * (β ^ 3)⁻¹))
    refine hsum.congr fun u ↦ ?_
    dsimp only [g]
    have hneg : -β * u = -(β * u) := by ring
    rw [hneg]
    field_simp [hβ.ne']
    ring
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun u _ ↦ by positivity) htend

private lemma integral_sq_mul_exp_neg_mul_Ioi {β : ℝ} (hβ : 0 < β) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * Real.exp (-β * u) = 2 / β ^ 3 := by
  let g : ℝ → ℝ := fun u ↦ -(u ^ 2 / β + 2 * u / β ^ 2 + 2 / β ^ 3) * Real.exp (-β * u)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt g (u ^ 2 * Real.exp (-β * u)) u := by
    intro u _
    have hp : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / β + 2 * t / β ^ 2 + 2 / β ^ 3))
        (-(2 * u / β + 2 / β ^ 2)) u := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / β) (2 * u / β) u := by
        simpa using ((hasDerivAt_pow 2 u).div_const β)
      have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t / β ^ 2) (2 / β ^ 2) u := by
        simpa using (((hasDerivAt_id u).const_mul 2).div_const (β ^ 2))
      exact ((h1.add h2).add_const (2 / β ^ 3)).neg
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-β * t)) (Real.exp (-β * u) * (-β)) u := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -β * t) (-β) u := by
        simpa using (hasDerivAt_id u).const_mul (-β)
      exact h1.exp
    convert hp.mul he using 1
    field_simp [hβ.ne']
    ring
  have htend : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ β * u) atTop atTop :=
      tendsto_id.const_mul_atTop hβ
    have ht2 : Tendsto (fun u : ℝ ↦ (β * u) ^ 2 * Real.exp (-(β * u))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h1
    have ht1 : Tendsto (fun u : ℝ ↦ (β * u) ^ 1 * Real.exp (-(β * u))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h1
    have ht0 : Tendsto (fun u : ℝ ↦ Real.exp (-(β * u))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    have hsum : Tendsto (fun u : ℝ ↦
        -((β ^ 3)⁻¹) * ((β * u) ^ 2 * Real.exp (-(β * u))) -
        (2 * (β ^ 3)⁻¹) * ((β * u) ^ 1 * Real.exp (-(β * u))) -
        (2 * (β ^ 3)⁻¹) * Real.exp (-(β * u))) atTop (𝓝 0) := by
      simpa using ((ht2.const_mul (-((β ^ 3)⁻¹))).sub (ht1.const_mul (2 * (β ^ 3)⁻¹))).sub
        (ht0.const_mul (2 * (β ^ 3)⁻¹))
    refine hsum.congr fun u ↦ ?_
    dsimp only [g]
    have hneg : -β * u = -(β * u) := by ring
    rw [hneg]
    field_simp [hβ.ne']
    ring
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_sq_mul_exp_neg_mul_Ioi hβ) htend]
  simp [g]

private lemma exp_sub_add_div_eq {ρ u v : ℝ} (h1p : 1 + ρ ≠ 0) :
    Real.exp (-(u + v) / (1 + ρ)) =
      Real.exp (-(1 + ρ)⁻¹ * u) * Real.exp (-(1 + ρ)⁻¹ * v) := by
  rw [← Real.exp_add]
  congr 1
  field_simp [h1p]
  ring

private lemma integrable_v_exp_sub_add_div {ρ : ℝ} (hρ₁ : -1 < ρ) (u : ℝ) :
    Integrable (fun v : ℝ ↦
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
        Real.exp (-(u + v) / (1 + ρ))) := by
  have h1p : 0 < 1 + ρ := by linarith
  have hβ : 0 < (1 + ρ)⁻¹ := inv_pos.mpr h1p
  have hint0 : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-(1 + ρ)⁻¹ * t))) :=
    (integrableOn_exp_neg_mul_Ioi hβ).integrable_indicator measurableSet_Ioi
  have hfn : (fun v : ℝ ↦
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
        Real.exp (-(u + v) / (1 + ρ))) =
      fun v : ℝ ↦
        ((Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u * Real.exp (-(1 + ρ)⁻¹ * u)) *
          (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-(1 + ρ)⁻¹ * t)) v := by
    ext v
    rw [exp_sub_add_div_eq h1p.ne']
    by_cases hv : v ∈ Set.Ioi (0 : ℝ) <;> simp [hv, mul_assoc, mul_left_comm]
  rw [hfn]
  exact hint0.const_mul _

private lemma integral_v_exp_sub_add_div {ρ : ℝ} (hρ₁ : -1 < ρ) (u : ℝ) :
    (∫ v : ℝ,
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
        Real.exp (-(u + v) / (1 + ρ))) =
      (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-(1 + ρ)⁻¹ * t)) u * (1 + ρ) := by
  have h1p : 0 < 1 + ρ := by linarith
  have hβ : 0 < (1 + ρ)⁻¹ := inv_pos.mpr h1p
  have hfn : (fun v : ℝ ↦
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
        Real.exp (-(u + v) / (1 + ρ))) =
      fun v : ℝ ↦
        ((Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u * Real.exp (-(1 + ρ)⁻¹ * u)) *
          (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-(1 + ρ)⁻¹ * t)) v := by
    ext v
    rw [exp_sub_add_div_eq h1p.ne']
    by_cases hv : v ∈ Set.Ioi (0 : ℝ) <;> simp [hv, mul_assoc, mul_left_comm]
  rw [hfn, integral_const_mul, integral_indicator measurableSet_Ioi,
    integral_exp_neg_mul_Ioi hβ, inv_inv]
  by_cases hu : u ∈ Set.Ioi (0 : ℝ) <;> simp [hu]

private lemma integrable_indicator_exp_neg_inv_one_add {ρ : ℝ} (hρ₁ : -1 < ρ) :
    Integrable ((Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-(1 + ρ)⁻¹ * t))) :=
  (integrableOn_exp_neg_mul_Ioi (inv_pos.mpr (by linarith))).integrable_indicator measurableSet_Ioi

private lemma integrable_indicator_sq_mul_exp_neg_inv_one_add {ρ : ℝ} (hρ₁ : -1 < ρ) :
    Integrable
      ((Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ t ^ 2 * Real.exp (-(1 + ρ)⁻¹ * t))) :=
  (integrableOn_sq_mul_exp_neg_mul_Ioi (inv_pos.mpr (by linarith))).integrable_indicator
    measurableSet_Ioi

private lemma v_sq_add_sq_mul_exp_eq {ρ : ℝ} (hρ₁ : -1 < ρ) (u : ℝ) :
    (fun v : ℝ ↦
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
        ((u ^ 2 + v ^ 2) * Real.exp (-(u + v) / (1 + ρ)))) =
      (fun v : ℝ ↦
        (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ t ^ 2 * Real.exp (-(1 + ρ)⁻¹ * t)) u *
          (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-(1 + ρ)⁻¹ * t)) v) +
      (fun v : ℝ ↦
        (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-(1 + ρ)⁻¹ * t)) u *
          (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ t ^ 2 * Real.exp (-(1 + ρ)⁻¹ * t)) v) := by
  have h1p : 0 < 1 + ρ := by linarith
  ext v
  rw [Pi.add_apply, exp_sub_add_div_eq h1p.ne']
  by_cases hu : u ∈ Set.Ioi (0 : ℝ)
  · by_cases hv : v ∈ Set.Ioi (0 : ℝ)
    · simp [hu, hv]; ring
    · simp [hu, hv]
  · by_cases hv : v ∈ Set.Ioi (0 : ℝ) <;> simp [hu, hv]

private lemma integrable_v_sq_add_sq_mul_exp {ρ : ℝ} (hρ₁ : -1 < ρ) (u : ℝ) :
    Integrable (fun v : ℝ ↦
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
        ((u ^ 2 + v ^ 2) * Real.exp (-(u + v) / (1 + ρ)))) := by
  rw [v_sq_add_sq_mul_exp_eq hρ₁ u]
  exact ((integrable_indicator_exp_neg_inv_one_add hρ₁).const_mul _).add
    ((integrable_indicator_sq_mul_exp_neg_inv_one_add hρ₁).const_mul _)

private lemma integral_v_sq_add_sq_mul_exp {ρ : ℝ} (hρ₁ : -1 < ρ) (u : ℝ) :
    (∫ v : ℝ,
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
        ((u ^ 2 + v ^ 2) * Real.exp (-(u + v) / (1 + ρ)))) =
      (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ t ^ 2 * Real.exp (-(1 + ρ)⁻¹ * t)) u * (1 + ρ) +
      (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-(1 + ρ)⁻¹ * t)) u *
        (2 * (1 + ρ) ^ 3) := by
  have hβ : 0 < (1 + ρ)⁻¹ := inv_pos.mpr (by linarith)
  rw [v_sq_add_sq_mul_exp_eq hρ₁ u]
  change ∫ v : ℝ,
      ((Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ t ^ 2 * Real.exp (-(1 + ρ)⁻¹ * t)) u *
        (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-(1 + ρ)⁻¹ * t)) v +
       (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-(1 + ρ)⁻¹ * t)) u *
        (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ t ^ 2 * Real.exp (-(1 + ρ)⁻¹ * t)) v) = _
  rw [integral_add ((integrable_indicator_exp_neg_inv_one_add hρ₁).const_mul _)
      ((integrable_indicator_sq_mul_exp_neg_inv_one_add hρ₁).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi,
    integral_exp_neg_mul_Ioi hβ, integral_sq_mul_exp_neg_mul_Ioi hβ,
    inv_inv, inv_pow, div_inv_eq_mul]

private lemma integral_iterated_exp_sub_add_div {ρ : ℝ} (hρ₁ : -1 < ρ) :
    ∫ u : ℝ, ∫ v : ℝ,
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
        Real.exp (-(u + v) / (1 + ρ)) =
      (1 + ρ) ^ 2 := by
  have hβ : 0 < (1 + ρ)⁻¹ := inv_pos.mpr (by linarith)
  simp_rw [integral_v_exp_sub_add_div hρ₁]
  rw [integral_mul_const, integral_indicator measurableSet_Ioi,
    integral_exp_neg_mul_Ioi hβ, inv_inv]
  ring

private lemma integral_iterated_sq_add_sq_mul_exp {ρ : ℝ} (hρ₁ : -1 < ρ) :
    ∫ u : ℝ, ∫ v : ℝ,
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
        ((u ^ 2 + v ^ 2) * Real.exp (-(u + v) / (1 + ρ))) =
      4 * (1 + ρ) ^ 4 := by
  have hβ : 0 < (1 + ρ)⁻¹ := inv_pos.mpr (by linarith)
  simp_rw [integral_v_sq_add_sq_mul_exp hρ₁]
  rw [integral_add ((integrable_indicator_sq_mul_exp_neg_inv_one_add hρ₁).mul_const _)
      ((integrable_indicator_exp_neg_inv_one_add hρ₁).mul_const _),
    integral_mul_const, integral_mul_const,
    integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi,
    integral_sq_mul_exp_neg_mul_Ioi hβ, integral_exp_neg_mul_Ioi hβ,
    inv_inv, inv_pow, div_inv_eq_mul]
  ring

private lemma measureReal_multivariateGaussian_bivariate_Ioi_eq_scaled_integral {ρ c : ℝ}
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hc : 0 < c) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ)).real
        {z : EuclideanSpace ℝ (Fin 2) | c < z 0 ∧ c < z 1} =
      (2 * π * Real.sqrt (1 - ρ ^ 2))⁻¹ * c⁻¹ ^ 2 * Real.exp (-c ^ 2 / (1 + ρ)) *
        ∫ u : ℝ, ∫ v : ℝ,
          (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
            (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
            (Real.exp (-(u + v) / (1 + ρ)) *
              Real.exp (-((u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2)))) := by
  rw [measureReal_multivariateGaussian_bivariate_Ioi_eq_integral hρ₁ hρ₂ c]
  set F : ℝ → ℝ → ℝ := fun x y ↦
    (Set.Ioi c).indicator (fun _ : ℝ ↦ (1 : ℝ)) x *
      (Set.Ioi c).indicator (fun _ : ℝ ↦ (1 : ℝ)) y *
      ((2 * π * Real.sqrt (1 - ρ ^ 2))⁻¹ *
        Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2))))
  have hcov_x : ∫ x : ℝ, ∫ y : ℝ, F x y =
      c⁻¹ * ∫ u : ℝ, ∫ y : ℝ, F (c + u / c) y := by
    have h1 :=
      MeasureTheory.integral_add_left_eq_self (μ := volume) (fun x : ℝ ↦ ∫ y : ℝ, F x y) c
    have h2 := MeasureTheory.Measure.integral_comp_div (fun t : ℝ ↦ ∫ y : ℝ, F (c + t) y) c
    rw [smul_eq_mul, abs_of_pos hc] at h2
    rw [← h1, h2, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have hcov_y : ∀ u : ℝ, ∫ y : ℝ, F (c + u / c) y =
      c⁻¹ * ∫ v : ℝ, F (c + u / c) (c + v / c) := by
    intro u
    have h1 := MeasureTheory.integral_add_left_eq_self (μ := volume) (F (c + u / c)) c
    have h2 := MeasureTheory.Measure.integral_comp_div (fun t : ℝ ↦ F (c + u / c) (c + t)) c
    rw [smul_eq_mul, abs_of_pos hc] at h2
    rw [← h1, h2, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  rw [hcov_x]
  simp_rw [hcov_y]
  rw [integral_const_mul, ← mul_assoc, ← sq]
  have hpt : ∀ u v : ℝ,
      F (c + u / c) (c + v / c) =
        ((2 * π * Real.sqrt (1 - ρ ^ 2))⁻¹ * Real.exp (-c ^ 2 / (1 + ρ))) *
          ((Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
            (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
            (Real.exp (-(u + v) / (1 + ρ)) *
              Real.exp (-((u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2))))) := by
    intro u v
    dsimp only [F]
    have hcu : c + u / c ∈ Set.Ioi c ↔ u ∈ Set.Ioi (0 : ℝ) := by
      simp only [mem_Ioi, lt_add_iff_pos_right, div_pos_iff_of_pos_right hc]
    have hcv : c + v / c ∈ Set.Ioi c ↔ v ∈ Set.Ioi (0 : ℝ) := by
      simp only [mem_Ioi, lt_add_iff_pos_right, div_pos_iff_of_pos_right hc]
    have hind_u : (Set.Ioi c).indicator (fun _ : ℝ ↦ (1 : ℝ)) (c + u / c) =
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u := by
      by_cases hu : u ∈ Set.Ioi (0 : ℝ)
      · have hcu' : c + u / c ∈ Set.Ioi c := hcu.mpr hu
        simp [hu, hcu']
      · have hcu' : c + u / c ∉ Set.Ioi c := fun h ↦ hu (hcu.mp h)
        simp [hu, hcu']
    have hind_v : (Set.Ioi c).indicator (fun _ : ℝ ↦ (1 : ℝ)) (c + v / c) =
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v := by
      by_cases hv : v ∈ Set.Ioi (0 : ℝ)
      · have hcv' : c + v / c ∈ Set.Ioi c := hcv.mpr hv
        simp [hv, hcv']
      · have hcv' : c + v / c ∉ Set.Ioi c := fun h ↦ hv (hcv.mp h)
        simp [hv, hcv']
    have hexp : Real.exp (-((c + u / c) ^ 2 - 2 * ρ * (c + u / c) * (c + v / c) +
          (c + v / c) ^ 2) / (2 * (1 - ρ ^ 2))) =
        Real.exp (-c ^ 2 / (1 + ρ)) *
          (Real.exp (-(u + v) / (1 + ρ)) *
            Real.exp (-((u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2)))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have hd := quadratic_exponent_decomp hρ₁ hρ₂ hc.ne' (u := u) (v := v)
      calc -((c + u / c) ^ 2 - 2 * ρ * (c + u / c) * (c + v / c) + (c + v / c) ^ 2) /
            (2 * (1 - ρ ^ 2))
          = -(((c + u / c) ^ 2 - 2 * ρ * (c + u / c) * (c + v / c) + (c + v / c) ^ 2) /
              (2 * (1 - ρ ^ 2))) := by ring
        _ = -(c ^ 2 / (1 + ρ) + (u + v) / (1 + ρ) +
              (u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2)) := by rw [hd]
        _ = -c ^ 2 / (1 + ρ) +
              (-(u + v) / (1 + ρ) +
                -((u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2))) := by ring
    rw [hind_u, hind_v, hexp]
    ring
  simp_rw [hpt, integral_const_mul]
  ring

private lemma scaled_bivariate_integrand_le_exp {ρ c : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (hc : c ≠ 0) (u v : ℝ) :
    (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
      (Real.exp (-(u + v) / (1 + ρ)) *
        Real.exp (-((u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2)))) ≤
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
        Real.exp (-(u + v) / (1 + ρ)) := by
  have hrem := quadratic_remainder_nonneg hρ₁ hρ₂ hc (u := u) (v := v)
  have hexp_le :
      Real.exp (-((u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hu_nn : 0 ≤ (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) u
  have hv_nn : 0 ≤ (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) v
  have hprod_nn : 0 ≤ (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
      Real.exp (-(u + v) / (1 + ρ)) := by positivity
  calc (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
        (Real.exp (-(u + v) / (1 + ρ)) *
          Real.exp (-((u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2))))
      = ((Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
          (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
          Real.exp (-(u + v) / (1 + ρ))) *
          Real.exp (-((u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2))) := by ring
    _ ≤ (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
          (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
          Real.exp (-(u + v) / (1 + ρ)) :=
        mul_le_of_le_one_right hprod_nn hexp_le

private lemma integrable_scaled_bivariate_integrand_v {ρ c : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (hc : 0 < c) (u : ℝ) :
    Integrable (fun v : ℝ ↦
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
        (Real.exp (-(u + v) / (1 + ρ)) *
          Real.exp (-((u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2))))) := by
  have hmeas_v : Measurable (fun v : ℝ ↦
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
        (Real.exp (-(u + v) / (1 + ρ)) *
          Real.exp (-((u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2))))) :=
    ((measurable_const.indicator measurableSet_Ioi).const_mul _).mul (by fun_prop)
  refine (integrable_v_exp_sub_add_div hρ₁ u).mono' hmeas_v.aestronglyMeasurable
    (.of_forall fun v ↦ ?_)
  have hu_nn : 0 ≤ (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) u
  have hv_nn : 0 ≤ (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) v
  have hnonneg : 0 ≤ (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
      (Real.exp (-(u + v) / (1 + ρ)) *
        Real.exp (-((u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2)))) := by
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact scaled_bivariate_integrand_le_exp hρ₁ hρ₂ hc.ne' u v

private lemma integrable_scaled_bivariate_integrand_u {ρ c : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (hc : 0 < c) :
    Integrable (fun u : ℝ ↦ ∫ v : ℝ,
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
        (Real.exp (-(u + v) / (1 + ρ)) *
          Real.exp (-((u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2))))) := by
  have hint0 := integrable_indicator_exp_neg_inv_one_add hρ₁
  have hmeas_prod : Measurable (fun p : ℝ × ℝ ↦
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) p.1 *
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) p.2 *
        (Real.exp (-(p.1 + p.2) / (1 + ρ)) *
          Real.exp (-((p.1 ^ 2 - 2 * ρ * p.1 * p.2 + p.2 ^ 2) /
            (2 * (1 - ρ ^ 2) * c ^ 2))))) :=
    (((measurable_const.indicator measurableSet_Ioi).comp measurable_fst).mul
      ((measurable_const.indicator measurableSet_Ioi).comp measurable_snd)).mul (by fun_prop)
  have haes : AEStronglyMeasurable (fun u : ℝ ↦ ∫ v : ℝ,
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
        (Real.exp (-(u + v) / (1 + ρ)) *
          Real.exp (-((u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2))))) volume :=
    hmeas_prod.aestronglyMeasurable.integral_prod_right'
  refine (hint0.mul_const (1 + ρ)).mono' haes (.of_forall fun u ↦ ?_)
  have hnonneg : 0 ≤ ∫ v : ℝ,
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
        (Real.exp (-(u + v) / (1 + ρ)) *
          Real.exp (-((u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2)))) := by
    refine integral_nonneg fun v ↦ ?_
    have : 0 ≤ (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) u
    have : 0 ≤ (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) v
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, ← integral_v_exp_sub_add_div hρ₁ u]
  exact integral_mono (integrable_scaled_bivariate_integrand_v hρ₁ hρ₂ hc u)
    (integrable_v_exp_sub_add_div hρ₁ u) (scaled_bivariate_integrand_le_exp hρ₁ hρ₂ hc.ne' u)

/-- **Uniform upper bound on the bivariate normal joint upper tail**:
for every `ρ ∈ (-1, 1)` and `c > 0`, `P(Z 0 > c, Z 1 > c) ≤ bivariateNormalTailAsymp ρ c`. -/
theorem measureReal_multivariateGaussian_bivariate_Ioi_le {ρ c : ℝ}
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (hc : 0 < c) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ)).real
        {z : EuclideanSpace ℝ (Fin 2) | c < z 0 ∧ c < z 1} ≤
      bivariateNormalTailAsymp ρ c := by
  rw [measureReal_multivariateGaussian_bivariate_Ioi_eq_scaled_integral hρ₁ hρ₂ hc,
    bivariateNormalTailAsymp_eq_inv_sqrt_one_sub_sq hρ₁ hρ₂ hc]
  have hint0 := integrable_indicator_exp_neg_inv_one_add hρ₁
  have hdom_u : Integrable (fun u : ℝ ↦ ∫ v : ℝ,
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
        Real.exp (-(u + v) / (1 + ρ))) := by
    simp_rw [integral_v_exp_sub_add_div hρ₁]
    exact hint0.mul_const _
  have hint_le : (∫ u : ℝ, ∫ v : ℝ,
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
        (Real.exp (-(u + v) / (1 + ρ)) *
          Real.exp (-((u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2))))) ≤
      (1 + ρ) ^ 2 := by
    rw [← integral_iterated_exp_sub_add_div hρ₁]
    refine integral_mono (integrable_scaled_bivariate_integrand_u hρ₁ hρ₂ hc) hdom_u fun u ↦ ?_
    exact integral_mono (integrable_scaled_bivariate_integrand_v hρ₁ hρ₂ hc u)
      (integrable_v_exp_sub_add_div hρ₁ u) (scaled_bivariate_integrand_le_exp hρ₁ hρ₂ hc.ne' u)
  have hD : 0 < 1 - ρ ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_left hint_le (by positivity)

/-- **Uniform lower bound on the bivariate normal joint upper tail**:
for `0 < δ < 1`, `|ρ| ≤ δ`, and `c > 0`,
`bivariateNormalTailAsymp ρ c * (1 - 16 / ((1 - δ) * c ^ 2)) ≤ P(Z 0 > c, Z 1 > c)`. -/
theorem bivariateNormalTailAsymp_mul_sub_le_measureReal_bivariate_Ioi
    {δ ρ c : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hρ : |ρ| ≤ δ) (hc : 0 < c) :
    bivariateNormalTailAsymp ρ c * (1 - 16 / ((1 - δ) * c ^ 2)) ≤
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ)).real
        {z : EuclideanSpace ℝ (Fin 2) | c < z 0 ∧ c < z 1} := by
  have hρ_bounds : -δ ≤ ρ ∧ ρ ≤ δ := abs_le.mp hρ
  have hρ₁ : -1 < ρ := by linarith
  have hρ₂ : ρ < 1 := by linarith
  have h1p : 0 < 1 + ρ := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  rw [measureReal_multivariateGaussian_bivariate_Ioi_eq_scaled_integral hρ₁ hρ₂ hc,
    bivariateNormalTailAsymp_eq_inv_sqrt_one_sub_sq hρ₁ hρ₂ hc]
  set α : ℝ := (2 * (1 - δ) * c ^ 2)⁻¹
  have hα : 0 < α := inv_pos.mpr (by positivity)
  have hint0 := integrable_indicator_exp_neg_inv_one_add hρ₁
  have hint2 := integrable_indicator_sq_mul_exp_neg_inv_one_add hρ₁
  have hlow_v : ∀ u : ℝ, Integrable (fun v : ℝ ↦
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
        (Real.exp (-(u + v) / (1 + ρ)) -
          α * ((u ^ 2 + v ^ 2) * Real.exp (-(u + v) / (1 + ρ))))) := by
    intro u
    have heq : (fun v : ℝ ↦
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
          (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
          (Real.exp (-(u + v) / (1 + ρ)) -
            α * ((u ^ 2 + v ^ 2) * Real.exp (-(u + v) / (1 + ρ))))) =
        (fun v : ℝ ↦
          (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
            (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
            Real.exp (-(u + v) / (1 + ρ))) -
        (fun v : ℝ ↦ α *
          ((Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
            (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
            ((u ^ 2 + v ^ 2) * Real.exp (-(u + v) / (1 + ρ))))) := by
      ext v; simp only [Pi.sub_apply]; ring
    rw [heq]
    exact (integrable_v_exp_sub_add_div hρ₁ u).sub
      ((integrable_v_sq_add_sq_mul_exp hρ₁ u).const_mul α)
  have hlow_u : Integrable (fun u : ℝ ↦ ∫ v : ℝ,
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
        (Real.exp (-(u + v) / (1 + ρ)) -
          α * ((u ^ 2 + v ^ 2) * Real.exp (-(u + v) / (1 + ρ))))) := by
    have heq : (fun u : ℝ ↦ ∫ v : ℝ,
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
          (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
          (Real.exp (-(u + v) / (1 + ρ)) -
            α * ((u ^ 2 + v ^ 2) * Real.exp (-(u + v) / (1 + ρ))))) =
        (fun u : ℝ ↦
          (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-(1 + ρ)⁻¹ * t)) u * (1 + ρ)) -
        (fun u : ℝ ↦ α *
          ((Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ t ^ 2 * Real.exp (-(1 + ρ)⁻¹ * t)) u *
              (1 + ρ) +
           (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-(1 + ρ)⁻¹ * t)) u *
              (2 * (1 + ρ) ^ 3))) := by
      ext u
      have hsub : (fun v : ℝ ↦
          (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
            (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
            (Real.exp (-(u + v) / (1 + ρ)) -
              α * ((u ^ 2 + v ^ 2) * Real.exp (-(u + v) / (1 + ρ))))) =
          (fun v : ℝ ↦
            (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
              (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
              Real.exp (-(u + v) / (1 + ρ))) -
          (fun v : ℝ ↦ α *
            ((Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
              (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
              ((u ^ 2 + v ^ 2) * Real.exp (-(u + v) / (1 + ρ))))) := by
        ext v; simp only [Pi.sub_apply]; ring
      rw [hsub]
      change ∫ v : ℝ,
          ((Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
            (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
            Real.exp (-(u + v) / (1 + ρ)) -
           α * ((Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
            (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
            ((u ^ 2 + v ^ 2) * Real.exp (-(u + v) / (1 + ρ))))) = _
      rw [integral_sub (integrable_v_exp_sub_add_div hρ₁ u)
          ((integrable_v_sq_add_sq_mul_exp hρ₁ u).const_mul α),
        integral_const_mul, integral_v_exp_sub_add_div hρ₁ u, integral_v_sq_add_sq_mul_exp hρ₁ u]
      rfl
    rw [heq]
    exact (hint0.mul_const _).sub (((hint2.mul_const _).add (hint0.mul_const _)).const_mul α)
  have hlow_val : (∫ u : ℝ, ∫ v : ℝ,
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
        (Real.exp (-(u + v) / (1 + ρ)) -
          α * ((u ^ 2 + v ^ 2) * Real.exp (-(u + v) / (1 + ρ))))) =
      (1 + ρ) ^ 2 * (1 - 2 * (1 + ρ) ^ 2 / ((1 - δ) * c ^ 2)) := by
    have hsplit_u : (fun u : ℝ ↦ ∫ v : ℝ,
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
          (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
          (Real.exp (-(u + v) / (1 + ρ)) -
            α * ((u ^ 2 + v ^ 2) * Real.exp (-(u + v) / (1 + ρ))))) =
        (fun u : ℝ ↦ ∫ v : ℝ,
          (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
            (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
            Real.exp (-(u + v) / (1 + ρ))) -
        (fun u : ℝ ↦ α * ∫ v : ℝ,
          (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
            (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
            ((u ^ 2 + v ^ 2) * Real.exp (-(u + v) / (1 + ρ)))) := by
      ext u
      have hsub : (fun v : ℝ ↦
          (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
            (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
            (Real.exp (-(u + v) / (1 + ρ)) -
              α * ((u ^ 2 + v ^ 2) * Real.exp (-(u + v) / (1 + ρ))))) =
          (fun v : ℝ ↦
            (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
              (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
              Real.exp (-(u + v) / (1 + ρ))) -
          (fun v : ℝ ↦ α *
            ((Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
              (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
              ((u ^ 2 + v ^ 2) * Real.exp (-(u + v) / (1 + ρ))))) := by
        ext v; simp only [Pi.sub_apply]; ring
      rw [hsub]
      change ∫ v : ℝ,
          ((Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
            (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
            Real.exp (-(u + v) / (1 + ρ)) -
           α * ((Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
            (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
            ((u ^ 2 + v ^ 2) * Real.exp (-(u + v) / (1 + ρ))))) = _
      rw [integral_sub (integrable_v_exp_sub_add_div hρ₁ u)
          ((integrable_v_sq_add_sq_mul_exp hρ₁ u).const_mul α),
        integral_const_mul]
      rfl
    have hint_ua : Integrable (fun u : ℝ ↦ ∫ v : ℝ,
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
          (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
          Real.exp (-(u + v) / (1 + ρ))) := by
      simp_rw [integral_v_exp_sub_add_div hρ₁]
      exact hint0.mul_const _
    have hint_ub : Integrable (fun u : ℝ ↦ α * ∫ v : ℝ,
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
          (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
          ((u ^ 2 + v ^ 2) * Real.exp (-(u + v) / (1 + ρ)))) := by
      simp_rw [integral_v_sq_add_sq_mul_exp hρ₁]
      exact ((hint2.mul_const _).add (hint0.mul_const _)).const_mul α
    rw [hsplit_u]
    change ∫ u : ℝ,
        ((∫ v : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
            (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
            Real.exp (-(u + v) / (1 + ρ))) -
         α * ∫ v : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
            (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
            ((u ^ 2 + v ^ 2) * Real.exp (-(u + v) / (1 + ρ)))) = _
    rw [integral_sub hint_ua hint_ub, integral_const_mul,
      integral_iterated_exp_sub_add_div hρ₁, integral_iterated_sq_add_sq_mul_exp hρ₁]
    dsimp only [α]
    field_simp [h1δ.ne', hc.ne']
    ring
  have hint_ge : (1 + ρ) ^ 2 * (1 - 2 * (1 + ρ) ^ 2 / ((1 - δ) * c ^ 2)) ≤
      ∫ u : ℝ, ∫ v : ℝ,
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
          (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
          (Real.exp (-(u + v) / (1 + ρ)) *
            Real.exp (-((u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2)))) := by
    rw [← hlow_val]
    refine integral_mono hlow_u (integrable_scaled_bivariate_integrand_u hρ₁ hρ₂ hc) fun u ↦ ?_
    refine integral_mono (hlow_v u)
      (integrable_scaled_bivariate_integrand_v hρ₁ hρ₂ hc u) fun v ↦ ?_
    have hrem := quadratic_remainder_le hδ₁ hρ hc (u := u) (v := v)
    have hexp_ge : 1 - α * (u ^ 2 + v ^ 2) ≤
        Real.exp (-((u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2))) := by
      have h1 : 1 - (u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2) ≤
          Real.exp (-((u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2))) := by
        linarith [Real.add_one_le_exp
          (-((u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2)))]
      have h2 : α * (u ^ 2 + v ^ 2) = (u ^ 2 + v ^ 2) / (2 * (1 - δ) * c ^ 2) := by
        dsimp only [α]; ring
      linarith
    have hu_nn : 0 ≤ (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) u
    have hv_nn : 0 ≤ (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) v
    have he_pos : 0 < Real.exp (-(u + v) / (1 + ρ)) := Real.exp_pos _
    have hprod_nn : 0 ≤ (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
        (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
        Real.exp (-(u + v) / (1 + ρ)) := by positivity
    calc (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
          (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
          (Real.exp (-(u + v) / (1 + ρ)) -
            α * ((u ^ 2 + v ^ 2) * Real.exp (-(u + v) / (1 + ρ))))
        = ((Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
            (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
            Real.exp (-(u + v) / (1 + ρ))) * (1 - α * (u ^ 2 + v ^ 2)) := by ring
      _ ≤ ((Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
            (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
            Real.exp (-(u + v) / (1 + ρ))) *
            Real.exp (-((u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2))) :=
          mul_le_mul_of_nonneg_left hexp_ge hprod_nn
      _ = (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
            (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
            (Real.exp (-(u + v) / (1 + ρ)) *
              Real.exp (-((u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2)))) := by
          ring
  have h16 : 1 - 16 / ((1 - δ) * c ^ 2) ≤ 1 - 2 * (1 + ρ) ^ 2 / ((1 - δ) * c ^ 2) := by
    have hsq_le : (1 + ρ) ^ 2 ≤ 4 := by nlinarith
    have hdiv_le : 2 * (1 + ρ) ^ 2 / ((1 - δ) * c ^ 2) ≤ 16 / ((1 - δ) * c ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hD : 0 < 1 - ρ ^ 2 := by nlinarith
  have hpref_nn :
      0 ≤ (2 * π * Real.sqrt (1 - ρ ^ 2))⁻¹ * c⁻¹ ^ 2 * Real.exp (-c ^ 2 / (1 + ρ)) := by
    positivity
  calc (2 * π * Real.sqrt (1 - ρ ^ 2))⁻¹ * c⁻¹ ^ 2 * Real.exp (-c ^ 2 / (1 + ρ)) *
        (1 + ρ) ^ 2 * (1 - 16 / ((1 - δ) * c ^ 2))
      = ((2 * π * Real.sqrt (1 - ρ ^ 2))⁻¹ * c⁻¹ ^ 2 * Real.exp (-c ^ 2 / (1 + ρ))) *
          ((1 + ρ) ^ 2 * (1 - 16 / ((1 - δ) * c ^ 2))) := by ring
    _ ≤ ((2 * π * Real.sqrt (1 - ρ ^ 2))⁻¹ * c⁻¹ ^ 2 * Real.exp (-c ^ 2 / (1 + ρ))) *
          ((1 + ρ) ^ 2 * (1 - 2 * (1 + ρ) ^ 2 / ((1 - δ) * c ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h16 (by positivity)) hpref_nn
    _ ≤ ((2 * π * Real.sqrt (1 - ρ ^ 2))⁻¹ * c⁻¹ ^ 2 * Real.exp (-c ^ 2 / (1 + ρ))) *
          ∫ u : ℝ, ∫ v : ℝ,
            (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) u *
              (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) v *
              (Real.exp (-(u + v) / (1 + ρ)) *
                Real.exp (-((u ^ 2 - 2 * ρ * u * v + v ^ 2) / (2 * (1 - ρ ^ 2) * c ^ 2)))) :=
        mul_le_mul_of_nonneg_left hint_ge hpref_nn

/-! ### 4. Uniform Tail Convergence (Proposition 1) -/

/-- **Proposition 1 (`\label{le3}` of `arXiv:2107.06040v4`) — uniform convergence on `[-δ, δ]`**:
for any `0 < δ < 1`, the ratio of the bivariate normal upper-tail probability
`P(Z 0 > c, Z 1 > c)` to `bivariateNormalTailAsymp ρ c` converges to `1` as `c → ∞`, uniformly
for `ρ ∈ [-δ, δ]`. -/
theorem tendstoUniformlyOn_multivariateGaussian_bivariate_Ioi_div_asymp
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    TendstoUniformlyOn
      (fun c ρ ↦
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ)).real
            {z : EuclideanSpace ℝ (Fin 2) | c < z 0 ∧ c < z 1} /
          bivariateNormalTailAsymp ρ c)
      (fun _ ↦ 1) atTop (Set.Icc (-δ) δ) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h1δ : 0 < 1 - δ := by linarith
  filter_upwards [eventually_gt_atTop (max 1 (Real.sqrt (16 / ((1 - δ) * ε))))] with c hc ρ hρ
  have hc1 : 1 < c := (le_max_left 1 _).trans_lt hc
  have hc0 : 0 < c := zero_lt_one.trans hc1
  have hcsqrt : Real.sqrt (16 / ((1 - δ) * ε)) < c := (le_max_right 1 _).trans_lt hc
  have hρ_abs : |ρ| ≤ δ := abs_le.mpr hρ
  have hρ₁ : -1 < ρ := by linarith [hρ.1]
  have hρ₂ : ρ < 1 := by linarith [hρ.2]
  have hasymp_pos : 0 < bivariateNormalTailAsymp ρ c :=
    bivariateNormalTailAsymp_pos hρ₁ hρ₂ hc0.ne'
  have hup := measureReal_multivariateGaussian_bivariate_Ioi_le hρ₁ hρ₂ hc0
  have hlo :=
    bivariateNormalTailAsymp_mul_sub_le_measureReal_bivariate_Ioi
      hδ₀ hδ₁ hρ_abs hc0
  have hratio_le :
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ)).real
          {z : EuclideanSpace ℝ (Fin 2) | c < z 0 ∧ c < z 1} /
        bivariateNormalTailAsymp ρ c ≤ 1 :=
    (div_le_one hasymp_pos).mpr hup
  have hratio_ge :
      1 - 16 / ((1 - δ) * c ^ 2) ≤
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ)).real
            {z : EuclideanSpace ℝ (Fin 2) | c < z 0 ∧ c < z 1} /
          bivariateNormalTailAsymp ρ c := by
    rw [le_div_iff₀ hasymp_pos, mul_comm]
    exact hlo
  have hsq : 16 / ((1 - δ) * ε) < c ^ 2 := by
    have hnonneg : 0 ≤ 16 / ((1 - δ) * ε) := by positivity
    calc 16 / ((1 - δ) * ε) = Real.sqrt (16 / ((1 - δ) * ε)) ^ 2 :=
          (Real.sq_sqrt hnonneg).symm
      _ < c ^ 2 := sq_lt_sq.mpr (by
          rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hc0]
          exact hcsqrt)
  have herr : 16 / ((1 - δ) * c ^ 2) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 16 < c ^ 2 * ((1 - δ) * ε) := (div_lt_iff₀ (by positivity)).mp hsq
    linarith
  rw [Real.dist_eq, abs_sub_comm, abs_lt]
  constructor <;> linarith

/-- **Proposition 1 (`\label{le3}` of `arXiv:2107.06040v4`) — random-variable formulation**:
for any `0 < δ < 1` and `ε > 0`, there exists `C : ℝ` such that for all `c ≥ C`, all probability
spaces `(Ω, P)`, all correlations `ρ ∈ [-δ, δ]`, and all bivariate standard normal vectors `(X, Y)`
with correlation `ρ`,
`|(P.real {ω | c < X ω ∧ c < Y ω} / bivariateNormalTailAsymp ρ c) - 1| < ε`. -/
theorem proposition1_berman_bivariate_normal_tail {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∀ ε > 0, ∃ C : ℝ, ∀ c ≥ C,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {ρ : ℝ},
        ρ ∈ Set.Icc (-δ) δ →
        HasLaw (fun ω ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then X ω else Y ω))
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (bivariateCovMatrix 1 1 ρ)) P →
        dist (P.real {ω | c < X ω ∧ c < Y ω} / bivariateNormalTailAsymp ρ c) 1 < ε := by
  intro ε hε
  have htend :=
    (Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_multivariateGaussian_bivariate_Ioi_div_asymp hδ₀ hδ₁)) ε hε
  rw [Filter.eventually_atTop] at htend
  obtain ⟨C, hC⟩ := htend
  refine ⟨C, fun c hc {Ω} _ {P} {X} {Y} {ρ} hρ hXY ↦ ?_⟩
  rw [measureReal_bivariate_Ioi_eq_multivariateGaussian hXY c, dist_comm]
  exact hC c hc ρ hρ

end Papers.arxiv_2107_06040
