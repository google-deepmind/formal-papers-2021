module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Gil Choi, "Cameron-Storvick theorem
   associated with Gaussian paths on function space", arXiv:2104.06542,
   https://arxiv.org/abs/2104.06542. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_06542.GaussianPaths
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.ComplexMGF

/-!
# Cameron--Martin Translation Theorem and Orthogonal Disintegration on `C_{a,b}[0, T]`

This module formalizes the full `L²`-level Cameron--Martin translation (Radon--Nikodym shift)
theorem on the generalized Brownian motion space `(C_{a,b}[0, T], \mu)` and the orthogonal
disintegration `(Y, X)` for nonzero Cameron--Martin directions `h \in C'_{a,b}[0, T]`, providing
the measure-theoretic foundation for Theorem 3.3 (`\label{lemma:translation-Z}`) and Theorem 3.4
(`\label{byparts-step1}`) in Section 3 of Jae Gil Choi, *Cameron--Storvick theorem associated with
Gaussian paths on function space* (`arXiv:2104.06542v2`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2104.06542».GBMPParams.cameronMartinInner_stepCM`: step-function reproducing
  identity `(\Phi_t, h)_{C'_{a,b}} = h(t)`.
* `Papers.«arxiv-2104.06542».GBMPParams.eq_zero_of_cameronMartinNormSq_eq_zero`,
  `Papers.«arxiv-2104.06542».GBMPParams.pwzIntegral_eq_zero_of_cameronMartinNormSq_eq_zero`,
  `Papers.«arxiv-2104.06542».GBMPParams.pwzIntegral_ae_zero_of_cameronMartinNormSq_eq_zero`:
  characterization of zero Cameron--Martin norm elements and vanishing PWZ integrals.
* `Papers.«arxiv-2104.06542».GBMPParams.cameronMartinDensity`,
  `Papers.«arxiv-2104.06542».GBMPParams.integrable_cameronMartinDensity`,
  `Papers.«arxiv-2104.06542».GBMPParams.integral_cameronMartinDensity`,
  `Papers.«arxiv-2104.06542».GBMPParams.map_add_toPath_gbmpMeasure`,
  `Papers.«arxiv-2104.06542».GBMPParams.lintegral_add_toPath_gbmpMeasure`,
  `Papers.«arxiv-2104.06542».GBMPParams.integrable_add_toPath_iff`,
  `Papers.«arxiv-2104.06542».GBMPParams.integral_add_toPath_gbmpMeasure`: full Cameron--Martin
  Radon--Nikodym translation theorem on `(C_{a,b}[0, T], \mu)`.
* `Papers.«arxiv-2104.06542».GBMPParams.cameronMartinNormSq_unit`,
  `Papers.«arxiv-2104.06542».GBMPParams.orthoCoord`,
  `Papers.«arxiv-2104.06542».GBMPParams.orthoProj`,
  `Papers.«arxiv-2104.06542».GBMPParams.indepFun_orthoProj_orthoCoord`,
  `Papers.«arxiv-2104.06542».GBMPParams.map_pair_orthoProj_orthoCoord`,
  `Papers.«arxiv-2104.06542».GBMPParams.pwzIntegral_orthoProj_add_ae`,
  `Papers.«arxiv-2104.06542».GBMPParams.pwzIntegral_orthoProj_add_scaled_ae`: orthogonal
  disintegration `(Y, X)` of `gbmpMeasure` along a nonzero Cameron--Martin direction `h`.

## Source correspondence

* `main.tex` (`arXiv:2104.06542v2`), foundational shift and
  orthogonal disintegration machinery supporting Section 3 (`\ref{lemma:translation-Z}` and
  `\ref{byparts-step1}`, lines 570--663).
-/

public section

namespace Papers.arxiv_2104_06542

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace

namespace GBMPParams

variable (P : GBMPParams)

/-! ### 1. Step pairing, zero-norm characterization, and joint Gaussian covariance of PWZ -/

/-- Step-function pairing identity `(\Phi_t, h)_{C'_{a,b}} = h(t)` for every
`t \in [0, T]` and `h \in C'_{a,b}[0, T]`. -/
theorem cameronMartinInner_stepCM (t : P.TimeInterval) (h : P.CameronMartinSpace) :
    P.cameronMartinInner (P.stepCM t) h = PathSpace.eval t h.toPath := by
  rw [cameronMartinInner_def, P.integral_bMeasure, h.eval_eq_integral_derivOp t,
    intervalIntegral.integral_of_le t.2.1, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae ?_
  have hb_sub : Icc (0 : ℝ) t.1 ⊆ Icc 0 P.T := Icc_subset_Icc_right t.2.2
  have hae := (ae_restrict_iff' measurableSet_Icc).mp (P.stepStar t).dk_ae_eq_derivOp
  rw [P.toCM_stepStar] at hae
  filter_upwards [hae] with s hs
  by_cases hsT : s ∈ Icc 0 P.T
  · rw [indicator_of_mem hsT, ← hs hsT, P.dk_stepStar]
    by_cases hst : s ∈ Icc (0 : ℝ) t.1
    · simp [hst, mul_comm]
    · simp [hst]
  · have hs_not : s ∉ Icc (0 : ℝ) t.1 := fun hmem ↦ hsT (hb_sub hmem)
    simp [hsT, hs_not]

@[simp, grind =]
theorem cameronMartinNormSq_zero : P.cameronMartinNormSq 0 = 0 := by
  rw [cameronMartinNormSq_def, P.cameronMartinInner_zero_left]

/-- If `‖h‖²_{C'_{a,b}} = 0`, then `h.toPath = 0`. -/
theorem toPath_eq_zero_of_cameronMartinNormSq_eq_zero {h : P.CameronMartinSpace}
    (hh : P.cameronMartinNormSq h = 0) : h.toPath = 0 := by
  have hnorm : ‖P.toTimeLp h‖ = 0 := by
    have hsq : ‖P.toTimeLp h‖ ^ 2 = 0 := by rwa [P.norm_sq_toTimeLp]
    exact sq_eq_zero_iff.mp hsq
  have hLp : P.toTimeLp h = 0 := norm_eq_zero.mp hnorm
  ext t
  rw [← P.cameronMartinInner_stepCM t h, ← P.inner_toTimeLp, hLp, inner_zero_right,
    PathSpace.eval_zero_path]

/-- If `‖h‖²_{C'_{a,b}} = 0`, then `h = 0` in `C'_{a,b}[0, T]`. -/
theorem eq_zero_of_cameronMartinNormSq_eq_zero {h : P.CameronMartinSpace}
    (hh : P.cameronMartinNormSq h = 0) : h = 0 :=
  CameronMartinSpace.ext (P.toPath_eq_zero_of_cameronMartinNormSq_eq_zero hh)

@[simp, grind =]
theorem pwzIntegral_zero_cm (x : PathSpace P) : P.pwzIntegral 0 x = 0 := by
  have heq : (fun n ↦ P.pwzPartialSum 0 n x) = fun _ ↦ (0 : ℝ) := by
    ext n
    rw [P.pwzPartialSum_def]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [P.cameronMartinInner_zero_left, zero_mul]
  exact P.pwzIntegral_eq_of_tendsto (heq ▸ tendsto_const_nhds)

/-- If `‖h‖²_{C'_{a,b}} = 0`, then `(h, x)^~ = 0` everywhere on `C_{a,b}[0, T]`. -/
theorem pwzIntegral_eq_zero_of_cameronMartinNormSq_eq_zero {h : P.CameronMartinSpace}
    (hh : P.cameronMartinNormSq h = 0) (x : PathSpace P) : P.pwzIntegral h x = 0 := by
  rw [P.eq_zero_of_cameronMartinNormSq_eq_zero hh, P.pwzIntegral_zero_cm]

/-- If `‖h‖²_{C'_{a,b}} = 0`, then `(h, x)^~ = 0` for `μ`-almost every `x \in C_{a,b}[0, T]`. -/
theorem pwzIntegral_ae_zero_of_cameronMartinNormSq_eq_zero {h : P.CameronMartinSpace}
    (hh : P.cameronMartinNormSq h = 0) : ∀ᵐ x ∂P.gbmpMeasure, P.pwzIntegral h x = 0 :=
  Eventually.of_forall (P.pwzIntegral_eq_zero_of_cameronMartinNormSq_eq_zero hh)

private theorem cameronMartinInner_sub_left (w₁ w₂ w₃ : P.CameronMartinSpace) :
    P.cameronMartinInner (w₁ - w₂) w₃ =
      P.cameronMartinInner w₁ w₃ - P.cameronMartinInner w₂ w₃ := by
  have hsub : w₁ - w₂ = w₁ + (-1 : ℝ) • w₂ := by ext t; simp [sub_eq_add_neg]
  rw [hsub, P.cameronMartinInner_add_left, P.cameronMartinInner_smul_left]
  ring

private theorem cameronMartinInner_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → P.CameronMartinSpace) (u : P.CameronMartinSpace) :
    P.cameronMartinInner (∑ i ∈ s, f i) u = ∑ i ∈ s, P.cameronMartinInner (f i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [P.cameronMartinInner_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, P.cameronMartinInner_add_left, ih]

private theorem pwzIntegral_sum_ae {ι : Type*} (s : Finset ι) (f : ι → P.CameronMartinSpace) :
    ∀ᵐ x ∂P.gbmpMeasure,
      P.pwzIntegral (∑ i ∈ s, f i) x = ∑ i ∈ s, P.pwzIntegral (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [P.pwzIntegral_zero_cm]
  | insert a s ha ih =>
    filter_upwards [P.pwzIntegral_add_ae (f a) (∑ i ∈ s, f i), ih] with x hadd hsum
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, hsum]

private theorem pwzIntegral_sub_ae (w₁ w₂ : P.CameronMartinSpace) :
    ∀ᵐ x ∂P.gbmpMeasure,
      P.pwzIntegral (w₁ - w₂) x = P.pwzIntegral w₁ x - P.pwzIntegral w₂ x := by
  have hsub : w₁ - w₂ = w₁ + (-1 : ℝ) • w₂ := by ext t; simp [sub_eq_add_neg]
  rw [hsub]
  filter_upwards [P.pwzIntegral_add_ae w₁ ((-1 : ℝ) • w₂),
    P.pwzIntegral_smul_ae (-1 : ℝ) w₂] with x h1 h2
  rw [h1, h2]
  ring

private theorem hasGaussianLaw_pair_pwzIntegral (w₁ w₂ : P.CameronMartinSpace) :
    HasGaussianLaw (fun x ↦ (P.pwzIntegral w₁ x, P.pwzIntegral w₂ x)) P.gbmpMeasure := by
  have hmeas : Measurable (fun x ↦ (P.pwzIntegral w₁ x, P.pwzIntegral w₂ x)) :=
    (P.measurable_pwzIntegral w₁).prodMk (P.measurable_pwzIntegral w₂)
  refine ⟨hmeas.aemeasurable, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  let c₁ : ℝ := L (1, 0)
  let c₂ : ℝ := L (0, 1)
  have hL_eq (p : ℝ × ℝ) : L p = c₁ * p.1 + c₂ * p.2 := by
    have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  let w : P.CameronMartinSpace := c₁ • w₁ + c₂ • w₂
  refine ⟨P.cameronMartinInner w (CameronMartinSpace.driftElem P), ‖P.toTimeLp w‖₊ ^ 2, ?_⟩
  have hae : L ∘ (fun x ↦ (P.pwzIntegral w₁ x, P.pwzIntegral w₂ x)) =ᵐ[P.gbmpMeasure]
      P.pwzIntegral w := by
    filter_upwards [P.pwzIntegral_add_ae (c₁ • w₁) (c₂ • w₂),
      P.pwzIntegral_smul_ae c₁ w₁, P.pwzIntegral_smul_ae c₂ w₂] with x hadd h1 h2
    simp only [Function.comp_apply, hL_eq, w]
    rw [hadd, h1, h2]
  rw [Measure.map_map L.continuous.measurable hmeas, Measure.map_congr hae,
    (P.hasLaw_pwzIntegral_gbmpMeasure w).map_eq]

private theorem covariance_pwzIntegral (w₁ w₂ : P.CameronMartinSpace) :
    cov[P.pwzIntegral w₁, P.pwzIntegral w₂; P.gbmpMeasure] = P.cameronMartinInner w₁ w₂ := by
  have h1 : MemLp (P.pwzIntegral w₁) 2 P.gbmpMeasure := P.memLp_pwzIntegral_gbmpMeasure w₁ 2
  have h2 : MemLp (P.pwzIntegral w₂) 2 P.gbmpMeasure := P.memLp_pwzIntegral_gbmpMeasure w₂ 2
  have hvar_add :
      Var[P.pwzIntegral (w₁ + w₂); P.gbmpMeasure] =
        Var[P.pwzIntegral w₁; P.gbmpMeasure] +
          2 * cov[P.pwzIntegral w₁, P.pwzIntegral w₂; P.gbmpMeasure] +
          Var[P.pwzIntegral w₂; P.gbmpMeasure] := by
    have hcongr : Var[P.pwzIntegral (w₁ + w₂); P.gbmpMeasure] =
        Var[P.pwzIntegral w₁ + P.pwzIntegral w₂; P.gbmpMeasure] := by
      refine variance_congr ?_
      filter_upwards [P.pwzIntegral_add_ae w₁ w₂] with x hx
      exact hx
    rw [hcongr, variance_add h1 h2]
  rw [P.variance_pwzIntegral_gbmpMeasure (w₁ + w₂), P.variance_pwzIntegral_gbmpMeasure w₁,
    P.variance_pwzIntegral_gbmpMeasure w₂] at hvar_add
  have hnorm_add : P.cameronMartinNormSq (w₁ + w₂) =
      P.cameronMartinNormSq w₁ + 2 * P.cameronMartinInner w₁ w₂ +
        P.cameronMartinNormSq w₂ := by
    rw [cameronMartinNormSq_def, P.cameronMartinInner_add_left,
      P.cameronMartinInner_comm w₁ (w₁ + w₂), P.cameronMartinInner_comm w₂ (w₁ + w₂),
      P.cameronMartinInner_add_left, P.cameronMartinInner_add_left,
      P.cameronMartinInner_comm w₂ w₁]
    simp only [cameronMartinInner_self]
    ring
  linarith

private theorem integral_cexp_pwzIntegral (w : P.CameronMartinSpace) (z : ℂ) :
    ∫ x, Complex.exp (z * P.pwzIntegral w x) ∂P.gbmpMeasure =
      Complex.exp (z * P.cameronMartinInner w (CameronMartinSpace.driftElem P) +
        (P.cameronMartinNormSq w : ℂ) * z ^ 2 / 2) := by
  have h := complexMGF_gaussianReal (P.hasLaw_pwzIntegral_gbmpMeasure w) z
  change ∫ x, Complex.exp (z * P.pwzIntegral w x) ∂P.gbmpMeasure = _ at h
  rw [h]
  have hcoe : ((‖P.toTimeLp w‖₊ ^ 2 : ℝ≥0) : ℂ) = (P.cameronMartinNormSq w : ℂ) := by
    congr 1
    rw [NNReal.coe_pow, coe_nnNorm, P.norm_sq_toTimeLp]
  rw [hcoe]

/-! ### 2. Full `L²` Cameron--Martin Radon--Nikodym translation theorem -/

/-- The Cameron--Martin Radon--Nikodym density
`x ↦ exp((h, x)^~ - ½ ‖h‖²_{C'_{a,b}} - (h, a)_{C'_{a,b}})` for translating `gbmpMeasure` by
`h.toPath` on `C_{a,b}[0, T]`. -/
noncomputable def cameronMartinDensity (h : P.CameronMartinSpace) (x : PathSpace P) : ℝ :=
  Real.exp (P.pwzIntegral h x - P.cameronMartinNormSq h / 2 -
    P.cameronMartinInner h (CameronMartinSpace.driftElem P))

theorem cameronMartinDensity_def (h : P.CameronMartinSpace) (x : PathSpace P) :
    P.cameronMartinDensity h x =
      Real.exp (P.pwzIntegral h x - P.cameronMartinNormSq h / 2 -
        P.cameronMartinInner h (CameronMartinSpace.driftElem P)) := by
  rfl

theorem cameronMartinDensity_pos (h : P.CameronMartinSpace) (x : PathSpace P) :
    0 < P.cameronMartinDensity h x :=
  Real.exp_pos _

theorem measurable_cameronMartinDensity (h : P.CameronMartinSpace) :
    Measurable (P.cameronMartinDensity h) :=
  Real.continuous_exp.measurable.comp
    (((P.measurable_pwzIntegral h).sub measurable_const).sub measurable_const)

private theorem cameronMartinDensity_eq_mul_exp (h : P.CameronMartinSpace) (x : PathSpace P) :
    P.cameronMartinDensity h x =
      Real.exp (-P.cameronMartinNormSq h / 2 -
        P.cameronMartinInner h (CameronMartinSpace.driftElem P)) *
        Real.exp (P.pwzIntegral h x) := by
  rw [cameronMartinDensity_def, ← Real.exp_add]
  congr 1
  ring

/-- `gbmpMeasure`-integrability of the Cameron--Martin Radon--Nikodym density. -/
theorem integrable_cameronMartinDensity (h : P.CameronMartinSpace) :
    Integrable (P.cameronMartinDensity h) P.gbmpMeasure := by
  have hlaw := P.hasLaw_pwzIntegral_gbmpMeasure h
  have hint_real :
      Integrable (fun y : ℝ ↦ Real.exp (1 * y))
        (gaussianReal (P.cameronMartinInner h (CameronMartinSpace.driftElem P))
          (‖P.toTimeLp h‖₊ ^ 2)) :=
    integrable_exp_mul_gaussianReal 1
  rw [← hlaw.map_eq] at hint_real
  have hint_exp : Integrable (fun x ↦ Real.exp (P.pwzIntegral h x)) P.gbmpMeasure := by
    refine ((integrable_map_measure (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id)).aestronglyMeasurable
      hlaw.aemeasurable).mp hint_real).congr (Eventually.of_forall fun x ↦ by simp)
  have hmul := hint_exp.const_mul
    (Real.exp (-P.cameronMartinNormSq h / 2 -
      P.cameronMartinInner h (CameronMartinSpace.driftElem P)))
  exact hmul.congr (Eventually.of_forall fun x ↦ (P.cameronMartinDensity_eq_mul_exp h x).symm)

/-- Normalization `∫ x, cameronMartinDensity h x ∂gbmpMeasure = 1`. -/
theorem integral_cameronMartinDensity (h : P.CameronMartinSpace) :
    ∫ x, P.cameronMartinDensity h x ∂P.gbmpMeasure = 1 := by
  have heq : (fun x ↦ P.cameronMartinDensity h x) =
      fun x ↦ Real.exp (-P.cameronMartinNormSq h / 2 -
        P.cameronMartinInner h (CameronMartinSpace.driftElem P)) *
        Real.exp (1 * P.pwzIntegral h x) := by
    ext x
    rw [P.cameronMartinDensity_eq_mul_exp, one_mul]
  rw [heq, integral_const_mul]
  have hmgf := mgf_gaussianReal (P.hasLaw_pwzIntegral_gbmpMeasure h) 1
  change ∫ x, Real.exp (1 * P.pwzIntegral h x) ∂P.gbmpMeasure = _ at hmgf
  rw [hmgf, mul_one, one_pow, mul_one, NNReal.coe_pow, coe_nnNorm, P.norm_sq_toTimeLp,
    ← Real.exp_add]
  have hexp0 : -P.cameronMartinNormSq h / 2 -
      P.cameronMartinInner h (CameronMartinSpace.driftElem P) +
      (P.cameronMartinInner h (CameronMartinSpace.driftElem P) +
        P.cameronMartinNormSq h / 2) = 0 := by ring
  rw [hexp0, Real.exp_zero]

private theorem measurable_add_path (u : PathSpace P) :
    Measurable (fun x : PathSpace P ↦ x + u) := by
  refine PathSpace.measurable_of_toContinuousMap (ContinuousMap.measurable_iff_eval.mpr fun t ↦ ?_)
  have heq : (fun x : PathSpace P ↦ (x + u).toContinuousMap t) =
      fun x ↦ PathSpace.eval t x + PathSpace.eval t u := by
    ext x
    simp only [← PathSpace.eval_apply, PathSpace.eval_add]
  rw [heq]
  exact (PathSpace.measurable_eval t).add measurable_const

private theorem measurable_sub_smul_path {u : PathSpace P} {f : PathSpace P → ℝ}
    (hf : Measurable f) :
    Measurable (fun x : PathSpace P ↦ x - f x • u) := by
  refine PathSpace.measurable_of_toContinuousMap (ContinuousMap.measurable_iff_eval.mpr fun t ↦ ?_)
  have heq : (fun x : PathSpace P ↦ (x - f x • u).toContinuousMap t) =
      fun x ↦ PathSpace.eval t x - f x * PathSpace.eval t u := by
    ext x
    simp only [← PathSpace.eval_apply, PathSpace.eval_sub, PathSpace.eval_smul]
  rw [heq]
  exact (PathSpace.measurable_eval t).sub (hf.mul measurable_const)

private noncomputable def translateEquiv (h : P.CameronMartinSpace) :
    PathSpace P ≃ᵐ PathSpace P where
  toFun := (· + h.toPath)
  invFun := (· - h.toPath)
  left_inv x := add_sub_cancel_right x h.toPath
  right_inv x := sub_add_cancel x h.toPath
  measurable_toFun := P.measurable_add_path h.toPath
  measurable_invFun := P.measurable_add_path (-h.toPath)

private theorem borel_pathSpace_eq_iSup_comap_eval :
    (inferInstance : MeasurableSpace (PathSpace P)) =
      ⨆ t : P.TimeInterval, Real.measurableSpace.comap (PathSpace.eval t) := by
  have hm_cm : (inferInstance : MeasurableSpace C(P.TimeInterval, ℝ)) =
      ⨆ t : P.TimeInterval, Real.measurableSpace.comap (fun f : C(P.TimeInterval, ℝ) ↦ f t) :=
    ContinuousMap.measurableSpace_eq_iSup_comap_eval
  have hm_sub : (inferInstance : MeasurableSpace (PathSpace P)) =
      MeasurableSpace.comap PathSpace.toContinuousMap
        (inferInstance : MeasurableSpace C(P.TimeInterval, ℝ)) := rfl
  rw [hm_sub, hm_cm, MeasurableSpace.comap_iSup]
  refine iSup_congr fun t ↦ ?_
  have heq : ((fun f : C(P.TimeInterval, ℝ) ↦ f t) ∘ PathSpace.toContinuousMap) =
      PathSpace.eval t := by
    ext x
    rw [Function.comp_apply, PathSpace.eval_apply]
  rw [MeasurableSpace.comap_comp, heq]

private theorem map_add_toPath_gbmpMeasure_of_pos {h : P.CameronMartinSpace}
    (hh : 0 < P.cameronMartinNormSq h) :
    P.gbmpMeasure.map (· + h.toPath) =
      P.gbmpMeasure.withDensity (fun x ↦ ENNReal.ofReal (P.cameronMartinDensity h x)) := by
  let cylMap (I : Finset P.TimeInterval) (x : PathSpace P) : I → ℝ :=
    I.restrict (fun t ↦ PathSpace.eval t x)
  have hmeas_cyl (I : Finset P.TimeInterval) : Measurable (cylMap I) :=
    measurable_pi_iff.mpr fun i ↦ PathSpace.measurable_eval i.1
  let Cyl : Set (Set (PathSpace P)) :=
    {S | ∃ (I : Finset P.TimeInterval) (A : Set (I → ℝ)),
      MeasurableSet A ∧ S = cylMap I ⁻¹' A}
  have hpi : IsPiSystem Cyl := by
    rintro _ ⟨I₁, A₁, hA₁, rfl⟩ _ ⟨I₂, A₂, hA₂, rfl⟩ _
    classical
    let I := I₁ ∪ I₂
    let π₁ : (I → ℝ) → (I₁ → ℝ) := fun v i ↦ v ⟨i.1, Finset.mem_union_left I₂ i.2⟩
    let π₂ : (I → ℝ) → (I₂ → ℝ) := fun v i ↦ v ⟨i.1, Finset.mem_union_right I₁ i.2⟩
    have hπ₁ : Measurable π₁ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
    have hπ₂ : Measurable π₂ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
    exact ⟨I, π₁ ⁻¹' A₁ ∩ π₂ ⁻¹' A₂, (hπ₁ hA₁).inter (hπ₂ hA₂), by ext x; rfl⟩
  have hgen :
      (inferInstance : MeasurableSpace (PathSpace P)) = MeasurableSpace.generateFrom Cyl := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [P.borel_pathSpace_eq_iSup_comap_eval, iSup_le_iff]
      rintro t _ ⟨B, hB, rfl⟩
      let A : Set (({t} : Finset P.TimeInterval) → ℝ) :=
        {v | v ⟨t, Finset.mem_singleton_self t⟩ ∈ B}
      have hA : MeasurableSet A :=
        hB.preimage (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ :
          ({t} : Finset P.TimeInterval)))
      exact MeasurableSpace.measurableSet_generateFrom ⟨{t}, A, hA, by ext x; simp [cylMap, A]⟩
    · rintro _ ⟨I, A, hA, rfl⟩
      exact (hmeas_cyl I) hA
  let μ₁ : Measure (PathSpace P) := P.gbmpMeasure.map (· + h.toPath)
  let μ₂ : Measure (PathSpace P) :=
    P.gbmpMeasure.withDensity (fun x ↦ ENNReal.ofReal (P.cameronMartinDensity h x))
  have : IsFiniteMeasure μ₁ :=
    ⟨by
      rw [Measure.map_apply (P.measurable_add_path h.toPath) MeasurableSet.univ, preimage_univ,
        measure_univ]
      exact ENNReal.one_lt_top⟩
  have huniv : μ₁ univ = μ₂ univ := by
    rw [Measure.map_apply (P.measurable_add_path h.toPath) MeasurableSet.univ, preimage_univ,
      measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (P.integrable_cameronMartinDensity h)
        (Eventually.of_forall fun x ↦ (P.cameronMartinDensity_pos h x).le),
      P.integral_cameronMartinDensity, ENNReal.ofReal_one]
  have : IsFiniteMeasure μ₂ := ⟨by rw [← huniv]; exact measure_lt_top μ₁ univ⟩
  refine MeasureTheory.ext_of_generate_finite Cyl hgen hpi ?_ huniv
  rintro _ ⟨I, A, hA, rfl⟩
  suffices hmap : μ₁.map (cylMap I) = μ₂.map (cylMap I) by
    have := congrArg (fun m : Measure (I → ℝ) ↦ m A) hmap
    rwa [Measure.map_apply (hmeas_cyl I) hA, Measure.map_apply (hmeas_cyl I) hA] at this
  refine (MeasurableEquiv.toLp 2 (I → ℝ)).map_measurableEquiv_injective ?_
  let evalLp : PathSpace P → EuclideanSpace ℝ I := fun x ↦ WithLp.toLp 2 (cylMap I x)
  have hmeas_evalLp : Measurable evalLp :=
    (MeasurableEquiv.toLp 2 (I → ℝ)).measurable.comp (hmeas_cyl I)
  rw [Measure.map_map (MeasurableEquiv.toLp 2 (I → ℝ)).measurable (hmeas_cyl I),
    Measure.map_map (MeasurableEquiv.toLp 2 (I → ℝ)).measurable (hmeas_cyl I)]
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  let w_ξ : P.CameronMartinSpace := ∑ i : I, ξ i • P.stepCM i.1
  have hinner_w (u : P.CameronMartinSpace) :
      P.cameronMartinInner w_ξ u = ∑ i : I, ξ i * PathSpace.eval i.1 u.toPath := by
    simp only [w_ξ, P.cameronMartinInner_sum_left, P.cameronMartinInner_smul_left,
      P.cameronMartinInner_stepCM]
  have hae_eval_pwz : ∀ᵐ x ∂P.gbmpMeasure, ⟪evalLp x, ξ⟫_ℝ = P.pwzIntegral w_ξ x := by
    filter_upwards [P.pwzIntegral_sum_ae Finset.univ (fun i : I ↦ ξ i • P.stepCM i.1),
      ae_all_iff.mpr fun i : I ↦ P.pwzIntegral_stepCM_ae i.1,
      ae_all_iff.mpr fun i : I ↦ P.pwzIntegral_smul_ae (ξ i) (P.stepCM i.1)]
      with x hsum hev hsm
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, evalLp, cylMap, Finset.restrict, w_ξ]
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [hsm i, hev i]
  have hmeas_inner_evalLp : Measurable (fun x ↦ ⟪evalLp x, ξ⟫_ℝ) :=
    continuous_inner.measurable.comp (hmeas_evalLp.prodMk measurable_const)
  have hmeas_char_eucl (μ : Measure (EuclideanSpace ℝ I)) :
      AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ I ↦ Complex.exp ((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) μ :=
    (Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp
        (continuous_inner.measurable.comp (measurable_id.prodMk measurable_const))).mul
        measurable_const)).aestronglyMeasurable
  have hlhs : charFun (μ₁.map evalLp) ξ =
      Complex.exp (Complex.I * (P.cameronMartinInner w_ξ h +
        P.cameronMartinInner w_ξ (CameronMartinSpace.driftElem P)) -
        (P.cameronMartinNormSq w_ξ : ℂ) / 2) := by
    have hmeas_char_path :
        AEStronglyMeasurable (fun x ↦ Complex.exp ((⟪evalLp x, ξ⟫_ℝ : ℂ) * Complex.I)) μ₁ :=
      (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp hmeas_inner_evalLp).mul
          measurable_const)).aestronglyMeasurable
    rw [charFun_apply, integral_map hmeas_evalLp.aemeasurable (hmeas_char_eucl (μ₁.map evalLp)),
      integral_map (P.measurable_add_path h.toPath).aemeasurable hmeas_char_path]
    have heq_shift :
        (fun x ↦ Complex.exp ((⟪evalLp (x + h.toPath), ξ⟫_ℝ : ℂ) * Complex.I)) =
          fun x ↦ Complex.exp ((P.cameronMartinInner w_ξ h : ℂ) * Complex.I) *
            Complex.exp ((⟪evalLp x, ξ⟫_ℝ : ℂ) * Complex.I) := by
      ext x
      have hadd_inner : ⟪evalLp (x + h.toPath), ξ⟫_ℝ =
          P.cameronMartinInner w_ξ h + ⟪evalLp x, ξ⟫_ℝ := by
        rw [PiLp.inner_apply, PiLp.inner_apply, hinner_w h]
        simp only [RCLike.inner_apply, conj_trivial, evalLp, cylMap, Finset.restrict,
          PathSpace.eval_add]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hadd_inner, Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [heq_shift, integral_const_mul]
    have hcongr_pwz :
        (∫ x, Complex.exp ((⟪evalLp x, ξ⟫_ℝ : ℂ) * Complex.I) ∂P.gbmpMeasure) =
          ∫ x, Complex.exp (Complex.I * P.pwzIntegral w_ξ x) ∂P.gbmpMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [hae_eval_pwz] with x hx
      rw [hx, mul_comm]
    rw [hcongr_pwz, P.integral_cexp_pwzIntegral w_ξ Complex.I, ← Complex.exp_add]
    congr 1
    rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
    ring
  let α : ℝ := P.cameronMartinInner w_ξ h / P.cameronMartinNormSq h
  let w_perp : P.CameronMartinSpace := w_ξ - α • h
  have horth : P.cameronMartinInner w_perp h = 0 := by
    dsimp only [w_perp, α]
    rw [P.cameronMartinInner_sub_left, P.cameronMartinInner_smul_left, cameronMartinInner_self,
      div_mul_cancel₀ _ hh.ne', sub_self]
  have hinner_a :
      P.cameronMartinInner w_perp (CameronMartinSpace.driftElem P) =
        P.cameronMartinInner w_ξ (CameronMartinSpace.driftElem P) -
          α * P.cameronMartinInner h (CameronMartinSpace.driftElem P) := by
    dsimp only [w_perp]
    rw [P.cameronMartinInner_sub_left, P.cameronMartinInner_smul_left]
  have hnorm_perp :
      P.cameronMartinNormSq w_perp =
        P.cameronMartinNormSq w_ξ - α ^ 2 * P.cameronMartinNormSq h := by
    have hsq : P.cameronMartinNormSq w_ξ =
        P.cameronMartinNormSq w_perp + 2 * α * P.cameronMartinInner w_perp h +
          α ^ 2 * P.cameronMartinNormSq h := by
      conv_lhs => rw [(sub_add_cancel w_ξ (α • h)).symm]
      rw [cameronMartinNormSq_def, P.cameronMartinInner_add_left,
        P.cameronMartinInner_comm w_perp (w_perp + α • h),
        P.cameronMartinInner_comm (α • h) (w_perp + α • h),
        P.cameronMartinInner_add_left, P.cameronMartinInner_add_left,
        P.cameronMartinInner_comm w_perp (α • h), P.cameronMartinInner_smul_left,
        P.cameronMartinInner_smul_left, P.cameronMartinInner_comm h w_perp,
        P.cameronMartinInner_comm h (α • h), P.cameronMartinInner_smul_left]
      simp only [cameronMartinInner_self]
      ring
    rw [horth] at hsq
    linarith
  have hrhs : charFun (μ₂.map evalLp) ξ =
      Complex.exp (Complex.I * (P.cameronMartinInner w_ξ h +
        P.cameronMartinInner w_ξ (CameronMartinSpace.driftElem P)) -
        (P.cameronMartinNormSq w_ξ : ℂ) / 2) := by
    rw [charFun_apply, integral_map hmeas_evalLp.aemeasurable (hmeas_char_eucl (μ₂.map evalLp)),
      integral_withDensity_eq_integral_toReal_smul
        (P.measurable_cameronMartinDensity h).ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hae_dens :
        (fun x ↦ (ENNReal.ofReal (P.cameronMartinDensity h x)).toReal •
            Complex.exp ((⟪evalLp x, ξ⟫_ℝ : ℂ) * Complex.I)) =ᵐ[P.gbmpMeasure]
          fun x ↦ Complex.exp (-(P.cameronMartinNormSq h : ℂ) / 2 -
              (P.cameronMartinInner h (CameronMartinSpace.driftElem P) : ℂ)) *
            (Complex.exp (Complex.I * P.pwzIntegral w_perp x) *
              Complex.exp ((1 + Complex.I * (α : ℂ)) * P.pwzIntegral h x)) := by
      have hae_w : P.pwzIntegral w_ξ =ᵐ[P.gbmpMeasure]
          fun x ↦ P.pwzIntegral w_perp x + α * P.pwzIntegral h x := by
        filter_upwards [P.pwzIntegral_sub_ae w_ξ (α • h),
          P.pwzIntegral_smul_ae α h] with x h1 h2
        dsimp only [w_perp]; rw [h1, h2]; ring
      filter_upwards [hae_eval_pwz, hae_w] with x hx1 hx2
      rw [ENNReal.toReal_ofReal (P.cameronMartinDensity_pos h x).le,
        P.cameronMartinDensity_eq_mul_exp, Complex.real_smul, Complex.ofReal_mul,
        Complex.ofReal_exp, Complex.ofReal_exp, hx1, hx2]
      push_cast; simp only [← Complex.exp_add]; congr 1; ring
    rw [integral_congr_ae hae_dens, integral_const_mul]
    have hindep : IndepFun (P.pwzIntegral w_perp) (P.pwzIntegral h) P.gbmpMeasure :=
      (P.hasGaussianLaw_pair_pwzIntegral w_perp h).indepFun_of_covariance_eq_zero
        (by rw [P.covariance_pwzIntegral, horth])
    have hindep_cexp :
        IndepFun (fun x ↦ Complex.exp (Complex.I * P.pwzIntegral w_perp x))
          (fun x ↦ Complex.exp ((1 + Complex.I * (α : ℂ)) * P.pwzIntegral h x))
          P.gbmpMeasure :=
      hindep.comp
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))
    have hmeas_cexp (z : ℂ) (w : P.CameronMartinSpace) :
        AEStronglyMeasurable (fun x ↦ Complex.exp (z * P.pwzIntegral w x)) P.gbmpMeasure :=
      (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          (P.measurable_pwzIntegral w)))).aestronglyMeasurable
    rw [hindep_cexp.integral_fun_mul_eq_mul_integral (hmeas_cexp Complex.I w_perp)
        (hmeas_cexp (1 + Complex.I * (α : ℂ)) h),
      P.integral_cexp_pwzIntegral w_perp Complex.I,
      P.integral_cexp_pwzIntegral h (1 + Complex.I * (α : ℂ)),
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [hinner_a, hnorm_perp]
    push_cast
    have hα : (α : ℂ) * (P.cameronMartinNormSq h : ℂ) = (P.cameronMartinInner w_ξ h : ℂ) := by
      dsimp only [α]; norm_cast; exact div_mul_cancel₀ _ hh.ne'
    rw [← hα, add_sq]
    simp only [mul_pow, Complex.I_sq]
    ring
  exact hlhs.trans hrhs.symm

/-- Full `L²` Cameron--Martin Radon--Nikodym shift theorem on `C_{a,b}[0, T]`:
`(· + h)_* μ = exp((h, ·)^~ - ½ ‖h‖²_{C'_{a,b}} - (h, a)_{C'_{a,b}}) · μ`. -/
theorem map_add_toPath_gbmpMeasure (h : P.CameronMartinSpace) :
    P.gbmpMeasure.map (· + h.toPath) =
      P.gbmpMeasure.withDensity (fun x ↦ ENNReal.ofReal (P.cameronMartinDensity h x)) := by
  rcases eq_or_lt_of_le (P.cameronMartinNormSq_nonneg h) with h0 | hpos
  · have hzero : h = 0 := P.eq_zero_of_cameronMartinNormSq_eq_zero h0.symm
    subst hzero
    have hid : (fun x : PathSpace P ↦ x + (0 : P.CameronMartinSpace).toPath) = id := by
      ext x t
      simp
    have hdens : (fun x ↦ ENNReal.ofReal (P.cameronMartinDensity 0 x)) =
        (1 : PathSpace P → ℝ≥0∞) := by
      ext x
      simp [cameronMartinDensity_def, P.cameronMartinInner_zero_left]
    rw [hid, Measure.map_id, hdens, withDensity_one]
  · exact P.map_add_toPath_gbmpMeasure_of_pos hpos

/-- Lebesgue integral shift formula under `gbmpMeasure`. -/
theorem lintegral_add_toPath_gbmpMeasure (h : P.CameronMartinSpace)
    (f : PathSpace P → ℝ≥0∞) :
    ∫⁻ x, f (x + h.toPath) ∂P.gbmpMeasure =
      ENNReal.ofReal (Real.exp (-P.cameronMartinNormSq h / 2 -
        P.cameronMartinInner h (CameronMartinSpace.driftElem P))) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (P.pwzIntegral h x)) * f x ∂P.gbmpMeasure := by
  let c : ℝ := Real.exp (-P.cameronMartinNormSq h / 2 -
    P.cameronMartinInner h (CameronMartinSpace.driftElem P))
  calc ∫⁻ x, f (x + h.toPath) ∂P.gbmpMeasure
      = ∫⁻ y, f y ∂(P.gbmpMeasure.map (P.translateEquiv h)) :=
        (lintegral_map_equiv f (P.translateEquiv h)).symm
    _ = ∫⁻ y, f y ∂(P.gbmpMeasure.withDensity
          (fun x ↦ ENNReal.ofReal (P.cameronMartinDensity h x))) := by
        change ∫⁻ y, f y ∂(P.gbmpMeasure.map (· + h.toPath)) = _
        rw [P.map_add_toPath_gbmpMeasure h]
    _ = ∫⁻ x, ENNReal.ofReal (P.cameronMartinDensity h x) * f x ∂P.gbmpMeasure :=
        lintegral_withDensity_eq_lintegral_mul_non_measurable _
          (P.measurable_cameronMartinDensity h).ennreal_ofReal
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f
    _ = ∫⁻ x, ENNReal.ofReal c * (ENNReal.ofReal (Real.exp (P.pwzIntegral h x)) * f x)
          ∂P.gbmpMeasure := by
        refine lintegral_congr fun x ↦ ?_
        rw [P.cameronMartinDensity_eq_mul_exp, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    _ = ENNReal.ofReal c *
          ∫⁻ x, ENNReal.ofReal (Real.exp (P.pwzIntegral h x)) * f x ∂P.gbmpMeasure :=
        lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_ne_top

/-- Integrability equivalence under Cameron--Martin translation `x ↦ x + h`. -/
theorem integrable_add_toPath_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : P.CameronMartinSpace) (f : PathSpace P → E) :
    Integrable (fun x ↦ f (x + h.toPath)) P.gbmpMeasure ↔
      Integrable (fun x ↦ Real.exp (P.pwzIntegral h x) • f x) P.gbmpMeasure := by
  let c : ℝ := Real.exp (-P.cameronMartinNormSq h / 2 -
    P.cameronMartinInner h (CameronMartinSpace.driftElem P))
  have hc_ne : c ≠ 0 := (Real.exp_pos _).ne'
  calc Integrable (fun x ↦ f (x + h.toPath)) P.gbmpMeasure
      ↔ Integrable f (P.gbmpMeasure.map (P.translateEquiv h)) :=
        (integrable_map_equiv (P.translateEquiv h) f).symm
    _ ↔ Integrable f (P.gbmpMeasure.withDensity
          (fun x ↦ ENNReal.ofReal (P.cameronMartinDensity h x))) := by
        change Integrable f (P.gbmpMeasure.map (· + h.toPath)) ↔ _
        rw [P.map_add_toPath_gbmpMeasure h]
    _ ↔ Integrable (fun x ↦ (ENNReal.ofReal (P.cameronMartinDensity h x)).toReal • f x)
          P.gbmpMeasure :=
        integrable_withDensity_iff_integrable_smul'
          (P.measurable_cameronMartinDensity h).ennreal_ofReal
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
    _ ↔ Integrable (fun x ↦ c • (Real.exp (P.pwzIntegral h x) • f x)) P.gbmpMeasure := by
        refine integrable_congr (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (P.cameronMartinDensity_pos h x).le,
          P.cameronMartinDensity_eq_mul_exp, mul_smul]
    _ ↔ Integrable (fun x ↦ Real.exp (P.pwzIntegral h x) • f x) P.gbmpMeasure :=
        integrable_smul_iff hc_ne _

/-- Bochner integral Cameron--Martin translation formula for Banach-valued functionals
`f : PathSpace P → E`. -/
theorem integral_add_toPath_gbmpMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : P.CameronMartinSpace) (f : PathSpace P → E) :
    ∫ x, f (x + h.toPath) ∂P.gbmpMeasure =
      Real.exp (-P.cameronMartinNormSq h / 2 -
        P.cameronMartinInner h (CameronMartinSpace.driftElem P)) •
        ∫ x, Real.exp (P.pwzIntegral h x) • f x ∂P.gbmpMeasure := by
  let c : ℝ := Real.exp (-P.cameronMartinNormSq h / 2 -
    P.cameronMartinInner h (CameronMartinSpace.driftElem P))
  calc ∫ x, f (x + h.toPath) ∂P.gbmpMeasure
      = ∫ y, f y ∂(P.gbmpMeasure.map (P.translateEquiv h)) :=
        (integral_map_equiv (P.translateEquiv h) f).symm
    _ = ∫ y, f y ∂(P.gbmpMeasure.withDensity
          (fun x ↦ ENNReal.ofReal (P.cameronMartinDensity h x))) := by
        change ∫ y, f y ∂(P.gbmpMeasure.map (· + h.toPath)) = _
        rw [P.map_add_toPath_gbmpMeasure h]
    _ = ∫ x, (ENNReal.ofReal (P.cameronMartinDensity h x)).toReal • f x ∂P.gbmpMeasure :=
        integral_withDensity_eq_integral_toReal_smul
          (P.measurable_cameronMartinDensity h).ennreal_ofReal
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f
    _ = ∫ x, c • (Real.exp (P.pwzIntegral h x) • f x) ∂P.gbmpMeasure := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (P.cameronMartinDensity_pos h x).le,
          P.cameronMartinDensity_eq_mul_exp, mul_smul]
    _ = c • ∫ x, Real.exp (P.pwzIntegral h x) • f x ∂P.gbmpMeasure :=
        integral_smul c _

/-! ### 3. Orthogonal disintegration `(Y, X)` along a nonzero direction `h` -/

/-- Standard normal coordinate `X(x) = (‖h‖⁻¹ • h, x)^~` along a Cameron--Martin direction `h`. -/
noncomputable def orthoCoord (h : P.CameronMartinSpace) (x : PathSpace P) : ℝ :=
  P.pwzIntegral ((Real.sqrt (P.cameronMartinNormSq h))⁻¹ • h) x

theorem orthoCoord_def (h : P.CameronMartinSpace) (x : PathSpace P) :
    P.orthoCoord h x = P.pwzIntegral ((Real.sqrt (P.cameronMartinNormSq h))⁻¹ • h) x := by
  rfl

/-- Orthogonal path component `Y(x) = x - X(x) • (‖h‖⁻¹ • h)` in `C_{a,b}[0, T]`. -/
noncomputable def orthoProj (h : P.CameronMartinSpace) (x : PathSpace P) : PathSpace P :=
  x - P.orthoCoord h x • ((Real.sqrt (P.cameronMartinNormSq h))⁻¹ • h).toPath

theorem orthoProj_def (h : P.CameronMartinSpace) (x : PathSpace P) :
    P.orthoProj h x =
      x - P.orthoCoord h x • ((Real.sqrt (P.cameronMartinNormSq h))⁻¹ • h).toPath := by
  rfl

theorem measurable_orthoCoord (h : P.CameronMartinSpace) :
    Measurable (P.orthoCoord h) :=
  P.measurable_pwzIntegral _

theorem measurable_orthoProj (h : P.CameronMartinSpace) :
    Measurable (P.orthoProj h) :=
  P.measurable_sub_smul_path (P.measurable_orthoCoord h)

theorem orthoProj_add_orthoCoord (h : P.CameronMartinSpace) (x : PathSpace P) :
    P.orthoProj h x + P.orthoCoord h x • ((Real.sqrt (P.cameronMartinNormSq h))⁻¹ • h).toPath =
      x :=
  sub_add_cancel x _

/-- Unit-norm normalization `‖‖h‖⁻¹ • h‖²_{C'_{a,b}} = 1` when `0 < ‖h‖²_{C'_{a,b}}`. -/
theorem cameronMartinNormSq_unit (h : P.CameronMartinSpace) (hr : 0 < P.cameronMartinNormSq h) :
    P.cameronMartinNormSq ((Real.sqrt (P.cameronMartinNormSq h))⁻¹ • h) = 1 := by
  rw [P.cameronMartinNormSq_smul, inv_pow, Real.sq_sqrt hr.le, inv_mul_cancel₀ hr.ne']

/-- Exact unit-variance Gaussian law `X ~ \mathcal{N}((e₀, a)_{C'_{a,b}}, 1)` for
`e₀ = ‖h‖⁻¹ • h`. -/
theorem hasLaw_orthoCoord (h : P.CameronMartinSpace) (hr : 0 < P.cameronMartinNormSq h) :
    HasLaw (P.orthoCoord h)
      (gaussianReal
        (P.cameronMartinInner ((Real.sqrt (P.cameronMartinNormSq h))⁻¹ • h)
          (CameronMartinSpace.driftElem P))
        1)
      P.gbmpMeasure := by
  have hlaw := P.hasLaw_pwzIntegral_gbmpMeasure ((Real.sqrt (P.cameronMartinNormSq h))⁻¹ • h)
  have hvar : ‖P.toTimeLp ((Real.sqrt (P.cameronMartinNormSq h))⁻¹ • h)‖₊ ^ 2 = 1 := by
    ext
    rw [NNReal.coe_pow, coe_nnNorm, P.norm_sq_toTimeLp, P.cameronMartinNormSq_unit h hr,
      NNReal.coe_one]
  rwa [hvar] at hlaw

/-- Independence of the orthogonal projection `Y = orthoProj h` and the Gaussian coordinate
`X = orthoCoord h` under `gbmpMeasure` for `0 < ‖h‖²_{C'_{a,b}}`. -/
theorem indepFun_orthoProj_orthoCoord (h : P.CameronMartinSpace)
    (hr : 0 < P.cameronMartinNormSq h) :
    IndepFun (P.orthoProj h) (P.orthoCoord h) P.gbmpMeasure := by
  let e₀ : P.CameronMartinSpace := (Real.sqrt (P.cameronMartinNormSq h))⁻¹ • h
  have he₀_norm : P.cameronMartinNormSq e₀ = 1 := P.cameronMartinNormSq_unit h hr
  have hfin_indep (I : Finset P.TimeInterval) :
      IndepFun (fun x ↦ I.restrict (fun t ↦ PathSpace.eval t (P.orthoProj h x)))
        (P.orthoCoord h) P.gbmpMeasure := by
    let Y_I : I → PathSpace P → ℝ := fun i x ↦ PathSpace.eval i.1 (P.orthoProj h x)
    let X_U : Unit → PathSpace P → ℝ := fun _ x ↦ P.orthoCoord h x
    have hmeas_Y (i : I) : Measurable (Y_I i) :=
      (PathSpace.measurable_eval i.1).comp (P.measurable_orthoProj h)
    have hmeas_pair :
        Measurable (fun x ↦ (fun i : I ↦ Y_I i x, fun u : Unit ↦ X_U u x)) :=
      (measurable_pi_iff.mpr hmeas_Y).prodMk
        (measurable_pi_iff.mpr fun _ ↦ P.measurable_orthoCoord h)
    have hgauss_pair :
        HasGaussianLaw (fun x ↦ (fun i : I ↦ Y_I i x, fun u : Unit ↦ X_U u x))
          P.gbmpMeasure := by
      refine ⟨hmeas_pair.aemeasurable, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
      let c : I → ℝ := fun i ↦ L (Pi.single i 1, 0)
      let c_X : ℝ := L (0, fun _ ↦ 1)
      have hL_decomp (v : I → ℝ) (u : Unit → ℝ) :
          L (v, u) = (∑ i : I, c i * v i) + c_X * u () := by
        have hvu : (v, u) = (∑ i : I, v i • (Pi.single i (1 : ℝ), (0 : Unit → ℝ))) +
            u () • ((0 : I → ℝ), fun _ ↦ (1 : ℝ)) := by
          refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
          · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
          · cases i; simp [Prod.snd_sum]
        conv_lhs => rw [hvu]
        rw [map_add, map_sum]
        congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
        · rw [map_smul, smul_eq_mul, mul_comm]
      let w_L : P.CameronMartinSpace :=
        (∑ i : I, c i • P.stepCM i.1) +
          (c_X - ∑ i : I, c i * PathSpace.eval i.1 e₀.toPath) • e₀
      refine ⟨P.cameronMartinInner w_L (CameronMartinSpace.driftElem P),
        ‖P.toTimeLp w_L‖₊ ^ 2, ?_⟩
      have hae_L :
          L ∘ (fun x ↦ (fun i : I ↦ Y_I i x, fun u : Unit ↦ X_U u x)) =ᵐ[P.gbmpMeasure]
            P.pwzIntegral w_L := by
        filter_upwards [ae_all_iff.mpr fun i : I ↦ P.pwzIntegral_stepCM_ae i.1,
          ae_all_iff.mpr fun i : I ↦ P.pwzIntegral_smul_ae (c i) (P.stepCM i.1),
          P.pwzIntegral_sum_ae Finset.univ (fun i : I ↦ c i • P.stepCM i.1),
          P.pwzIntegral_add_ae (∑ i : I, c i • P.stepCM i.1)
            ((c_X - ∑ i : I, c i * PathSpace.eval i.1 e₀.toPath) • e₀),
          P.pwzIntegral_smul_ae (c_X - ∑ i : I, c i * PathSpace.eval i.1 e₀.toPath) e₀]
          with x h1 h2 hsum hadd hsc
        simp only [Function.comp_apply, hL_decomp, Y_I, X_U, w_L]
        rw [hadd, hsum, hsc]
        have hY_eq (i : I) : PathSpace.eval i.1 (P.orthoProj h x) =
            P.pwzIntegral (P.stepCM i.1) x -
              P.orthoCoord h x * PathSpace.eval i.1 e₀.toPath := by
          rw [P.orthoProj_def, PathSpace.eval_sub, PathSpace.eval_smul, h1 i]
        simp_rw [hY_eq, P.orthoCoord_def, mul_sub, Finset.sum_sub_distrib]
        have hsum_eq : (∑ i : I, P.pwzIntegral (c i • P.stepCM i.1) x) =
            ∑ i : I, c i * P.pwzIntegral (P.stepCM i.1) x :=
          Finset.sum_congr rfl fun i _ ↦ h2 i
        have hfactor :
            (∑ i : I, c i * (P.pwzIntegral e₀ x * PathSpace.eval i.1 e₀.toPath)) =
              (∑ i : I, c i * PathSpace.eval i.1 e₀.toPath) * P.pwzIntegral e₀ x := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum_eq, hfactor]
        ring
      rw [Measure.map_map L.continuous.measurable hmeas_pair, Measure.map_congr hae_L,
        (P.hasLaw_pwzIntegral_gbmpMeasure w_L).map_eq]
    have hcov_zero (i : I) (u : Unit) : cov[Y_I i, X_U u; P.gbmpMeasure] = 0 := by
      let v_i : P.CameronMartinSpace := P.stepCM i.1 - PathSpace.eval i.1 e₀.toPath • e₀
      have hae_Y : Y_I i =ᵐ[P.gbmpMeasure] P.pwzIntegral v_i := by
        filter_upwards [P.pwzIntegral_stepCM_ae i.1,
          P.pwzIntegral_sub_ae (P.stepCM i.1) (PathSpace.eval i.1 e₀.toPath • e₀),
          P.pwzIntegral_smul_ae (PathSpace.eval i.1 e₀.toPath) e₀] with x h1 h2 h3
        simp only [Y_I, P.orthoProj_def, PathSpace.eval_sub, PathSpace.eval_smul, v_i, h2, h3,
          h1, P.orthoCoord_def]
        change PathSpace.eval i.1 x - P.pwzIntegral e₀ x * PathSpace.eval i.1 e₀.toPath = _
        ring
      have hcov_ae : cov[Y_I i, X_U u; P.gbmpMeasure] =
          cov[P.pwzIntegral v_i, P.pwzIntegral e₀; P.gbmpMeasure] := by
        simp only [covariance, X_U]
        rw [integral_congr_ae hae_Y]
        exact integral_congr_ae
          (hae_Y.mono fun x hx ↦ by dsimp only; simp only [hx, P.orthoCoord_def]; rfl)
      rw [hcov_ae, P.covariance_pwzIntegral]
      dsimp only [v_i]
      rw [P.cameronMartinInner_sub_left, P.cameronMartinInner_smul_left,
        P.cameronMartinInner_stepCM, cameronMartinInner_self, he₀_norm, mul_one, sub_self]
    have hindep_unit : IndepFun (fun x i ↦ Y_I i x) (fun x u ↦ X_U u x) P.gbmpMeasure :=
      hgauss_pair.indepFun_of_covariance_eval hcov_zero
    exact hindep_unit.comp measurable_id (measurable_pi_apply ())
  let mΩ : MeasurableSpace (PathSpace P) := inferInstance
  let m : Finset P.TimeInterval → MeasurableSpace (PathSpace P) := fun I ↦
    MeasurableSpace.comap (fun x ↦ I.restrict (fun t ↦ PathSpace.eval t (P.orthoProj h x)))
      inferInstance
  have hm_eq (I : Finset P.TimeInterval) :
      m I = ⨆ i : I,
        Real.measurableSpace.comap (fun x ↦ PathSpace.eval i.1 (P.orthoProj h x)) := by
    dsimp only [m]
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_congr fun i ↦ ?_
    rw [MeasurableSpace.comap_comp]; rfl
  have hm_mono : Monotone m := by
    intro I J hIJ
    rw [hm_eq I, hm_eq J, iSup_le_iff]
    exact fun i ↦ le_iSup_of_le ⟨i.1, hIJ i.2⟩ le_rfl
  have hm_le (I : Finset P.TimeInterval) : m I ≤ mΩ :=
    (measurable_pi_iff.mpr fun (i : I) ↦
      (PathSpace.measurable_eval i.1).comp (P.measurable_orthoProj h)).comap_le
  have hm_sup : ⨆ I : Finset P.TimeInterval, m I =
      MeasurableSpace.comap (P.orthoProj h) mΩ := by
    refine le_antisymm (iSup_le fun I ↦ ?_) ?_
    · rw [hm_eq I, iSup_le_iff]
      intro i
      dsimp only [mΩ]
      rw [P.borel_pathSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
      refine le_iSup_of_le i.1 ?_
      rw [MeasurableSpace.comap_comp]; rfl
    · dsimp only [mΩ]
      rw [P.borel_pathSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup, iSup_le_iff]
      intro t
      refine le_iSup_of_le ({t} : Finset P.TimeInterval) ?_
      rw [hm_eq {t}]
      refine le_iSup_of_le ⟨t, Finset.mem_singleton_self t⟩ ?_
      rw [MeasurableSpace.comap_comp]; rfl
  have hindep_sup := ProbabilityTheory.indep_iSup_of_monotone (fun I ↦ hfin_indep I) hm_le
    (P.measurable_orthoCoord h).comap_le hm_mono
  change Indep (MeasurableSpace.comap (P.orthoProj h) mΩ)
    (Real.measurableSpace.comap (P.orthoCoord h)) P.gbmpMeasure
  rwa [← hm_sup]

/-- Product-measure disintegration of `(orthoProj h, orthoCoord h)` under `gbmpMeasure` when
`0 < ‖h‖²_{C'_{a,b}}`. -/
theorem map_pair_orthoProj_orthoCoord (h : P.CameronMartinSpace)
    (hr : 0 < P.cameronMartinNormSq h) :
    P.gbmpMeasure.map (fun x ↦ (P.orthoProj h x, P.orthoCoord h x)) =
      (P.gbmpMeasure.map (P.orthoProj h)).prod
        (gaussianReal
          (P.cameronMartinInner ((Real.sqrt (P.cameronMartinNormSq h))⁻¹ • h)
            (CameronMartinSpace.driftElem P))
          1) := by
  rw [(P.indepFun_orthoProj_orthoCoord h hr).map_prod_eq_prod_map_map
    (P.measurable_orthoProj h).aemeasurable (P.measurable_orthoCoord h).aemeasurable,
    (P.hasLaw_orthoCoord h hr).map_eq]

private theorem measurableSet_hasPWZIntegral (w : P.CameronMartinSpace) :
    MeasurableSet {y : PathSpace P | P.HasPWZIntegral w y} := by
  have heq : {y : PathSpace P | P.HasPWZIntegral w y} =
      {y : PathSpace P | ∃ L : ℝ, Tendsto (fun n ↦ P.pwzPartialSum w n y) atTop (𝓝 L)} := by
    ext y
    exact P.hasPWZIntegral_iff
  rw [heq]
  exact measurableSet_exists_tendsto fun n ↦ P.measurable_pwzPartialSum w n

private theorem ae_orthoProj_good (h : P.CameronMartinSpace) (hr : 0 < P.cameronMartinNormSq h) :
    ∀ᵐ y ∂(P.gbmpMeasure.map (P.orthoProj h)),
      P.HasPWZIntegral ((Real.sqrt (P.cameronMartinNormSq h))⁻¹ • h) y ∧
        P.pwzIntegral ((Real.sqrt (P.cameronMartinNormSq h))⁻¹ • h) y = 0 := by
  let e₀ : P.CameronMartinSpace := (Real.sqrt (P.cameronMartinNormSq h))⁻¹ • h
  have he₀_norm : P.cameronMartinNormSq e₀ = 1 := P.cameronMartinNormSq_unit h hr
  have hmeas_good : MeasurableSet {y : PathSpace P | P.HasPWZIntegral e₀ y ∧
      P.pwzIntegral e₀ y = 0} :=
    (P.measurableSet_hasPWZIntegral e₀).inter
      ((P.measurable_pwzIntegral e₀) (measurableSet_singleton 0))
  change ∀ᵐ y ∂(P.gbmpMeasure.map (P.orthoProj h)),
    P.HasPWZIntegral e₀ y ∧ P.pwzIntegral e₀ y = 0
  rw [ae_map_iff (P.measurable_orthoProj h).aemeasurable hmeas_good]
  filter_upwards [P.ae_hasPWZIntegral_gbmpMeasure e₀] with x hx
  have hx_sub : P.orthoProj h x = x + (-(P.orthoCoord h x) • e₀).toPath := by
    ext t
    rw [P.orthoProj_def, PathSpace.eval_sub, PathSpace.eval_add,
      CameronMartinSpace.toPath_smul, PathSpace.eval_smul, PathSpace.eval_smul]
    simp [e₀]
    ring
  refine ⟨?_, ?_⟩
  · rw [hx_sub, P.hasPWZIntegral_add_toPath_iff]
    exact hx
  · rw [hx_sub, P.pwzIntegral_add_toPath_of_hasPWZIntegral hx,
      P.cameronMartinInner_comm, P.cameronMartinInner_smul_left, cameronMartinInner_self,
      he₀_norm, mul_one, P.orthoCoord_def]
    ring

/-- Almost-everywhere evaluation `(e₀, y + u • e₀)^~ = u` along slices `y` distributed
according to `gbmpMeasure.map (orthoProj h)` for `e₀ = ‖h‖⁻¹ • h` when `0 < ‖h‖²_{C'_{a,b}}`. -/
theorem pwzIntegral_orthoProj_add_ae (h : P.CameronMartinSpace)
    (hr : 0 < P.cameronMartinNormSq h) :
    ∀ᵐ y ∂(P.gbmpMeasure.map (P.orthoProj h)), ∀ u : ℝ,
      P.pwzIntegral ((Real.sqrt (P.cameronMartinNormSq h))⁻¹ • h)
        (y + u • ((Real.sqrt (P.cameronMartinNormSq h))⁻¹ • h).toPath) = u := by
  let e₀ : P.CameronMartinSpace := (Real.sqrt (P.cameronMartinNormSq h))⁻¹ • h
  have he₀_norm : P.cameronMartinNormSq e₀ = 1 := P.cameronMartinNormSq_unit h hr
  filter_upwards [P.ae_orthoProj_good h hr] with y hy u
  change P.pwzIntegral e₀ (y + (u • e₀).toPath) = u
  rw [P.pwzIntegral_add_toPath_of_hasPWZIntegral hy.1, hy.2, zero_add,
    P.cameronMartinInner_comm, P.cameronMartinInner_smul_left, cameronMartinInner_self,
    he₀_norm, mul_one]

/-- Almost-everywhere scaled evaluation `(h, y + u • e₀)^~ = ‖h‖ * u` along slices `y`
distributed according to `gbmpMeasure.map (orthoProj h)` when `0 < ‖h‖²_{C'_{a,b}}`. -/
theorem pwzIntegral_orthoProj_add_scaled_ae (h : P.CameronMartinSpace)
    (hr : 0 < P.cameronMartinNormSq h) :
    ∀ᵐ y ∂(P.gbmpMeasure.map (P.orthoProj h)), ∀ u : ℝ,
      P.pwzIntegral h (y + u • ((Real.sqrt (P.cameronMartinNormSq h))⁻¹ • h).toPath) =
        Real.sqrt (P.cameronMartinNormSq h) * u := by
  let r : ℝ := Real.sqrt (P.cameronMartinNormSq h)
  let e₀ : P.CameronMartinSpace := r⁻¹ • h
  have hr_eq : h = r • e₀ := by
    dsimp only [e₀]
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hr).ne', one_smul]
  filter_upwards [P.ae_orthoProj_good h hr, P.pwzIntegral_orthoProj_add_ae h hr] with y hy hu u
  have hy_add : P.HasPWZIntegral e₀ (y + u • e₀.toPath) := by
    change P.HasPWZIntegral e₀ (y + (u • e₀).toPath)
    exact (P.hasPWZIntegral_add_toPath_iff e₀ (u • e₀) y).mpr hy.1
  obtain ⟨L, hL⟩ := P.hasPWZIntegral_iff.mp hy_add
  have hL_sc : Tendsto (fun n ↦ P.pwzPartialSum (r • e₀) n (y + u • e₀.toPath)) atTop
      (𝓝 (r * L)) := by
    have heq (n : ℕ) : P.pwzPartialSum (r • e₀) n (y + u • e₀.toPath) =
        r * P.pwzPartialSum e₀ n (y + u • e₀.toPath) := by
      simp only [pwzPartialSum_def, P.cameronMartinInner_smul_left, mul_assoc, Finset.mul_sum]
    simpa only [heq] using hL.const_mul r
  have hL_eq : L = u := (P.pwzIntegral_eq_of_tendsto hL).symm.trans (hu u)
  rw [show P.pwzIntegral h (y + u • e₀.toPath) = P.pwzIntegral (r • e₀) (y + u • e₀.toPath)
      by rw [← hr_eq], P.pwzIntegral_eq_of_tendsto hL_sc, hL_eq]

end GBMPParams

end Papers.arxiv_2104_06542
