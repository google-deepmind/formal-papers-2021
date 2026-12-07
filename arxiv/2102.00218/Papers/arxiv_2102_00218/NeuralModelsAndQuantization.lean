module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari Pakman, Amin Nejatbakhsh, Dar Gilboa,
   Abdullah Makkeh, Luca Mazzucato, Michael Wibral, Elad Schneidman, "Estimating the Unique
   Information of Continuous Variables", arXiv:2102.00218 (v5),
   https://arxiv.org/abs/2102.00218. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00218.GaussianExamples
public import Papers.arxiv_2102_00218.CopulaParametrization
public import PaperLib.Probability.Distributions.BivariateGaussian.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate

import PaperLib.Probability.Copula.Gaussian
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Measure.Atom
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Quantile

/-!
# Neural Models, Max-Entropy Quantization, and Dynamical Experiments

Formalization of Section 4 and Appendix E of `arXiv:2102.00218` under standard Lean axioms:
* Section 4 Neural Models M1 (`tanh`/linear) & M2 (`eq:models12`, `Fig. 1`): `strictMono_tanh`
  PID & Sklar copula invariance, graph singularity, range bounds, zero-weight vanishing, symmetry,
  and exact `U₁`.
* Appendix E Max-Entropy Quantization: 2D Gaussian grid (`gridBinPMF`), marginal-conserving
  `maxEntQuantizedDist`/`maxEntQuantizedPMF`, and equiprobable `1 / N_y` `quantileMaxEntBins`.
* Section 4 Dynamical & Generative Systems (`Fig. 3`, `Fig. 4`): `transferEntropyRV` PID
  refinement (`TE = U₁ + S`), unidirectionally decoupled Rössler + 100-neuron rate ODE, 2D
  circular GMM (`circularGmmMeasure`), and `T = 10` `tanh` RNN (`W_hh = 0` convexity vs.
  recurrent non-convex / non-hyperplane receptive fields).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_00218

open Filter Function MeasureTheory InformationTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

section NeuralModels

/-- Linear Model 1 `(Y, X₁, X₂)` with `(X₁, X₂) ~ bivariateStdNormal ρ₁₂` and
`Y = w₁ X₁ + w₂ X₂`. -/
noncomputable def model1LinearMeasure (ρ₁₂ w₁ w₂ : ℝ) : Measure (ℝ × ℝ × ℝ) :=
  (bivariateStdNormal ρ₁₂).map fun x ↦ (w₁ * x.1 + w₂ * x.2, x.1, x.2)
/-- Definitional unfolding of `model1LinearMeasure`. -/
theorem model1LinearMeasure_def (ρ₁₂ w₁ w₂ : ℝ) : model1LinearMeasure ρ₁₂ w₁ w₂ =
    (bivariateStdNormal ρ₁₂).map fun x ↦ (w₁ * x.1 + w₂ * x.2, x.1, x.2) := (rfl)
private lemma measurable_model1Linear (w₁ w₂ : ℝ) :
    Measurable fun x : ℝ × ℝ ↦ (w₁ * x.1 + w₂ * x.2, x.1, x.2) := by fun_prop
/-- Every `model1LinearMeasure ρ₁₂ w₁ w₂` is a probability measure. -/
scoped instance instIsProbabilityMeasureModel1LinearMeasure (ρ₁₂ w₁ w₂ : ℝ) :
    IsProbabilityMeasure (model1LinearMeasure ρ₁₂ w₁ w₂) :=
  model1LinearMeasure_def .. ▸
    (Measure.isProbabilityMeasure_map_iff (measurable_model1Linear w₁ w₂).aemeasurable).mpr
      inferInstance

private lemma measurable_model1 (w₁ w₂ : ℝ) :
    Measurable fun x : ℝ × ℝ ↦ (Real.tanh (w₁ * x.1 + w₂ * x.2), x.1, x.2) :=
  (Real.continuous_tanh.measurable.comp (by fun_prop)).prodMk
    (measurable_fst.prodMk measurable_snd)
/-- Section 4 Model 1 (`eq:models12`): `Y = Real.tanh (w₁ * X₁ + w₂ * X₂)` on a bivariate
Gaussian. -/
noncomputable def model1Measure (ρ₁₂ w₁ w₂ : ℝ) : Measure (ℝ × ℝ × ℝ) :=
  (bivariateStdNormal ρ₁₂).map fun x ↦ (Real.tanh (w₁ * x.1 + w₂ * x.2), x.1, x.2)
/-- Definitional unfolding of `model1Measure`. -/
theorem model1Measure_def (ρ₁₂ w₁ w₂ : ℝ) : model1Measure ρ₁₂ w₁ w₂ =
    (bivariateStdNormal ρ₁₂).map fun x ↦ (Real.tanh (w₁ * x.1 + w₂ * x.2), x.1, x.2) := (rfl)
/-- Every `model1Measure ρ₁₂ w₁ w₂` is a probability measure. -/
scoped instance instIsProbabilityMeasureModel1Measure (ρ₁₂ w₁ w₂ : ℝ) :
    IsProbabilityMeasure (model1Measure ρ₁₂ w₁ w₂) :=
  model1Measure_def .. ▸
    (Measure.isProbabilityMeasure_map_iff (measurable_model1 w₁ w₂).aemeasurable).mpr
      inferInstance

/-- Section 4 Model 2 (`eq:models12`): `Y = X₁ ^ 2 / (1 / 10 + w₁ * X₁ ^ 2 + w₂ * X₂ ^ 2)`. -/
noncomputable def model2Measure (ρ₁₂ w₁ w₂ : ℝ) : Measure (ℝ × ℝ × ℝ) :=
  (bivariateStdNormal ρ₁₂).map fun x ↦
    (x.1 ^ 2 / (1 / 10 + w₁ * x.1 ^ 2 + w₂ * x.2 ^ 2), x.1, x.2)
/-- Definitional unfolding of `model2Measure`. -/
theorem model2Measure_def (ρ₁₂ w₁ w₂ : ℝ) : model2Measure ρ₁₂ w₁ w₂ =
    (bivariateStdNormal ρ₁₂).map fun x ↦
      (x.1 ^ 2 / (1 / 10 + w₁ * x.1 ^ 2 + w₂ * x.2 ^ 2), x.1, x.2) := (rfl)
/-- Every `model2Measure ρ₁₂ w₁ w₂` is a probability measure. -/
scoped instance instIsProbabilityMeasureModel2Measure (ρ₁₂ w₁ w₂ : ℝ) :
    IsProbabilityMeasure (model2Measure ρ₁₂ w₁ w₂) :=
  model2Measure_def .. ▸ (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- `Real.tanh` is strictly monotone on `ℝ`. -/
theorem strictMono_tanh : StrictMono Real.tanh := Real.tanh_strictMono
/-- Every value of `Real.tanh` lies in `(-1, 1)`. -/
theorem tanh_mem_Ioo (x : ℝ) : Real.tanh x ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [show 0 < 1 + Real.tanh x by rw [Real.one_add_tanh]; positivity],
   by linarith [show 0 < 1 - Real.tanh x by rw [Real.one_sub_tanh]; positivity]⟩

/-- Model 1 is the coordinatewise `Real.tanh` pushforward of its linear activation variant. -/
theorem model1Measure_eq_map_model1LinearMeasure (ρ₁₂ w₁ w₂ : ℝ) : model1Measure ρ₁₂ w₁ w₂ =
    (model1LinearMeasure ρ₁₂ w₁ w₂).map (Prod.map Real.tanh (Prod.map id id)) := by
  rw [model1Measure_def, model1LinearMeasure_def, Measure.map_map
    (Real.continuous_tanh.measurable.prodMap (measurable_id.prodMap measurable_id))
    (measurable_model1Linear w₁ w₂)]
  rfl
/-- BROJA unique information `U₁` of Model 1 equals that of its linear activation variant. -/
theorem brojaUniqueInfoOne_model1Measure (ρ₁₂ w₁ w₂ : ℝ) :
    brojaUniqueInfoOne (model1Measure ρ₁₂ w₁ w₂) =
      brojaUniqueInfoOne (model1LinearMeasure ρ₁₂ w₁ w₂) :=
  model1Measure_eq_map_model1LinearMeasure .. ▸
    brojaUniqueInfoOne_map_strictMono _ strictMono_tanh strictMono_id strictMono_id
/-- BROJA unique information `U₂` of Model 1 equals that of its linear activation variant. -/
theorem brojaUniqueInfoTwo_model1Measure (ρ₁₂ w₁ w₂ : ℝ) :
    brojaUniqueInfoTwo (model1Measure ρ₁₂ w₁ w₂) =
      brojaUniqueInfoTwo (model1LinearMeasure ρ₁₂ w₁ w₂) :=
  model1Measure_eq_map_model1LinearMeasure .. ▸
    brojaUniqueInfoTwo_map_strictMono _ strictMono_tanh strictMono_id strictMono_id
/-- BROJA redundant information `R` of Model 1 equals that of its linear activation variant. -/
theorem brojaRedundantInfo_model1Measure (ρ₁₂ w₁ w₂ : ℝ) :
    brojaRedundantInfo (model1Measure ρ₁₂ w₁ w₂) =
      brojaRedundantInfo (model1LinearMeasure ρ₁₂ w₁ w₂) :=
  model1Measure_eq_map_model1LinearMeasure .. ▸
    brojaRedundantInfo_map_strictMono _ strictMono_tanh strictMono_id strictMono_id
/-- BROJA synergistic information `S` of Model 1 equals that of its linear activation variant. -/
theorem brojaSynergisticInfo_model1Measure (ρ₁₂ w₁ w₂ : ℝ) :
    brojaSynergisticInfo (model1Measure ρ₁₂ w₁ w₂) =
      brojaSynergisticInfo (model1LinearMeasure ρ₁₂ w₁ w₂) :=
  model1Measure_eq_map_model1LinearMeasure .. ▸
    brojaSynergisticInfo_map_strictMono _ strictMono_tanh strictMono_id strictMono_id
/-- BROJA co-information `Δ` of Model 1 equals that of its linear activation variant. -/
theorem brojaCoInfo_model1Measure (ρ₁₂ w₁ w₂ : ℝ) :
    brojaCoInfo (model1Measure ρ₁₂ w₁ w₂) = brojaCoInfo (model1LinearMeasure ρ₁₂ w₁ w₂) :=
  model1Measure_eq_map_model1LinearMeasure .. ▸
    brojaCoInfo_map_strictMono _ strictMono_tanh strictMono_id strictMono_id

private lemma linear_var_pos_of_mem_Ioo {ρ₁₂ w₁ w₂ : ℝ} (hρ : ρ₁₂ ∈ Set.Ioo (-1 : ℝ) 1)
    (hw : (w₁, w₂) ≠ (0, 0)) : 0 < w₁ ^ 2 + 2 * ρ₁₂ * w₁ * w₂ + w₂ ^ 2 := by
  have h1ρ : 0 < 1 - ρ₁₂ ^ 2 := by nlinarith [hρ.1, hρ.2]
  rcases eq_or_ne w₂ 0 with rfl | hw₂
  · nlinarith [sq_pos_of_ne_zero fun h ↦ hw (Prod.ext h rfl)]
  · nlinarith [sq_nonneg (w₁ + ρ₁₂ * w₂), mul_pos h1ρ (sq_pos_of_ne_zero hw₂)]

private lemma model1LinearMeasure_eq_stdTrivariateGaussian_of_ne_zero {ρ₁₂ w₁ w₂ : ℝ}
    (hρ : ρ₁₂ ∈ Set.Ioo (-1 : ℝ) 1) (hw : (w₁, w₂) ≠ (0, 0)) :
    let σ := Real.sqrt (w₁ ^ 2 + 2 * ρ₁₂ * w₁ * w₂ + w₂ ^ 2)
    let ρ₁ := (w₁ + ρ₁₂ * w₂) / σ; let ρ₂ := (ρ₁₂ * w₁ + w₂) / σ
    (trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂).PosSemidef ∧
      (model1LinearMeasure ρ₁₂ w₁ w₂).map (Prod.map (fun y ↦ σ⁻¹ * y) (Prod.map id id)) =
        stdTrivariateGaussian ρ₁ ρ₂ ρ₁₂ := by
  intro σ ρ₁ ρ₂
  have hvar := linear_var_pos_of_mem_Ioo hρ hw; have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  let S := corrMatrix ρ₁₂
  have hS : S.PosSemidef := posSemidef_corrMatrix_iff.mpr (abs_le.mpr ⟨hρ.1.le, hρ.2.le⟩)
  let M : Matrix (Fin 3) (Fin 2) ℝ := !![w₁ / σ, w₂ / σ; 1, 0; 0, 1]
  have hMSMt : M * S * M.transpose = trivariateCorrMatrix ρ₁ ρ₂ ρ₁₂ := by
    ext i j; simp only [M, S, corrMatrix_def, trivariateCorrMatrix_def, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> norm_num [ρ₁, ρ₂] <;> field_simp [hσ_pos.ne']
    rw [Real.sq_sqrt hvar.le]; ring
  refine ⟨hMSMt ▸ hS.mul_mul_conjTranspose_same M, ?_⟩
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 2)) hS M 0
  rw [show M.toEuclideanLin (0 : EuclideanSpace ℝ (Fin 2)) + 0 = 0 by simp, hMSMt] at haff
  rw [stdTrivariateGaussian_def, ← haff, model1LinearMeasure_def, bivariateStdNormal_def,
    Measure.map_map (by fun_prop) (measurable_model1Linear w₁ w₂),
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext x <;> simp [M, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Target marginal of `model1LinearMeasure` is atomless for `ρ₁₂ ∈ (-1, 1)`, `(w₁, w₂) ≠ 0`. -/
theorem nullSingletonClass_fst_model1LinearMeasure {ρ₁₂ w₁ w₂ : ℝ}
    (hρ : ρ₁₂ ∈ Set.Ioo (-1 : ℝ) 1) (hw : (w₁, w₂) ≠ (0, 0)) :
    NullSingletonClass ((model1LinearMeasure ρ₁₂ w₁ w₂).map Prod.fst) := by
  set σ := Real.sqrt (w₁ ^ 2 + 2 * ρ₁₂ * w₁ * w₂ + w₂ ^ 2); set ρ₁ := (w₁ + ρ₁₂ * w₂) / σ
  have hvar := linear_var_pos_of_mem_Ioo hρ hw; have hσ : 0 < σ := Real.sqrt_pos.mpr hvar
  have h1ρ₁ : 0 ≤ 1 - ρ₁ ^ 2 := by
    rw [show 1 - ρ₁ ^ 2 = (1 - ρ₁₂ ^ 2) * w₂ ^ 2 / σ ^ 2 by
      dsimp [ρ₁]; field_simp [hσ.ne']; rw [Real.sq_sqrt hvar.le]; ring]
    exact div_nonneg (mul_nonneg (by nlinarith [hρ.1, hρ.2]) (sq_nonneg _)) (sq_nonneg _)
  obtain ⟨hS3, hmap⟩ := model1LinearMeasure_eq_stdTrivariateGaussian_of_ne_zero hρ hw
  have hfst : ((model1LinearMeasure ρ₁₂ w₁ w₂).map Prod.fst).map (fun y ↦ σ⁻¹ * y) =
      (bivariateStdNormal ρ₁).fst := by
    rw [Measure.map_map (by fun_prop) measurable_fst, show ((fun y ↦ σ⁻¹ * y) ∘ Prod.fst) =
        Prod.fst ∘ Prod.map (fun y ↦ σ⁻¹ * y) (Prod.map id id) from rfl,
      ← Measure.map_map measurable_fst (by fun_prop), hmap, show (Prod.fst : ℝ × ℝ × ℝ → ℝ) =
        Prod.fst ∘ fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1) from rfl,
      ← Measure.map_map measurable_fst (by fun_prop), map_fst_stdTrivariateGaussian hS3]; rfl
  have _ := nullSingletonClass_fst_bivariateStdNormal (ρ := ρ₁) ⟨by nlinarith, by nlinarith⟩
  refine ⟨fun c ↦ measure_mono_null
    (t := (fun y : ℝ ↦ σ⁻¹ * y) ⁻¹' {σ⁻¹ * c}) (Set.singleton_subset_iff.mpr rfl) ?_⟩
  rw [← Measure.map_apply (by fun_prop : Measurable fun y : ℝ ↦ σ⁻¹ * y)
    (measurableSet_singleton _), hfst]; exact measure_singleton _
/-- First source marginal of `model1LinearMeasure` is atomless for `ρ₁₂ ∈ [-1, 1]`. -/
theorem nullSingletonClass_snd1_model1LinearMeasure {ρ₁₂ w₁ w₂ : ℝ}
    (hρ : ρ₁₂ ∈ Set.Icc (-1 : ℝ) 1) :
    NullSingletonClass ((model1LinearMeasure ρ₁₂ w₁ w₂).map fun p ↦ p.2.1) :=
  (model1LinearMeasure_def .. ▸
    Measure.map_map (measurable_fst.comp measurable_snd) (measurable_model1Linear w₁ w₂)).symm ▸
    nullSingletonClass_fst_bivariateStdNormal hρ
/-- Second source marginal of `model1LinearMeasure` is atomless for `ρ₁₂ ∈ [-1, 1]`. -/
theorem nullSingletonClass_snd2_model1LinearMeasure {ρ₁₂ w₁ w₂ : ℝ}
    (hρ : ρ₁₂ ∈ Set.Icc (-1 : ℝ) 1) :
    NullSingletonClass ((model1LinearMeasure ρ₁₂ w₁ w₂).map fun p ↦ p.2.2) :=
  (model1LinearMeasure_def .. ▸
    Measure.map_map (measurable_snd.comp measurable_snd) (measurable_model1Linear w₁ w₂)).symm ▸
    nullSingletonClass_snd_bivariateStdNormal hρ

/-- Target marginal of `model1Measure` is atomless for `ρ₁₂ ∈ (-1, 1)` and `(w₁, w₂) ≠ 0`. -/
theorem nullSingletonClass_fst_model1Measure {ρ₁₂ w₁ w₂ : ℝ}
    (hρ : ρ₁₂ ∈ Set.Ioo (-1 : ℝ) 1) (hw : (w₁, w₂) ≠ (0, 0)) :
    NullSingletonClass ((model1Measure ρ₁₂ w₁ w₂).map Prod.fst) := by
  rw [show (model1Measure ρ₁₂ w₁ w₂).map Prod.fst =
      ((model1LinearMeasure ρ₁₂ w₁ w₂).map Prod.fst).map Real.tanh from by
    rw [model1Measure_eq_map_model1LinearMeasure, Measure.map_map measurable_fst
        (Real.continuous_tanh.measurable.prodMap (measurable_id.prodMap measurable_id)),
      Measure.map_map Real.continuous_tanh.measurable measurable_fst]; rfl]
  have _ := nullSingletonClass_fst_model1LinearMeasure hρ hw
  exact Measure.nullSingletonClass_map_of_injective
    Real.continuous_tanh.measurable Real.tanh_strictMono.injective
/-- First source marginal of `model1Measure` is atomless for `ρ₁₂ ∈ [-1, 1]`. -/
theorem nullSingletonClass_snd1_model1Measure {ρ₁₂ w₁ w₂ : ℝ}
    (hρ : ρ₁₂ ∈ Set.Icc (-1 : ℝ) 1) :
    NullSingletonClass ((model1Measure ρ₁₂ w₁ w₂).map fun p ↦ p.2.1) :=
  (model1Measure_def .. ▸
    Measure.map_map (measurable_fst.comp measurable_snd) (measurable_model1 w₁ w₂)).symm ▸
    nullSingletonClass_fst_bivariateStdNormal hρ
/-- Second source marginal of `model1Measure` is atomless for `ρ₁₂ ∈ [-1, 1]`. -/
theorem nullSingletonClass_snd2_model1Measure {ρ₁₂ w₁ w₂ : ℝ}
    (hρ : ρ₁₂ ∈ Set.Icc (-1 : ℝ) 1) :
    NullSingletonClass ((model1Measure ρ₁₂ w₁ w₂).map fun p ↦ p.2.2) :=
  (model1Measure_def .. ▸
    Measure.map_map (measurable_snd.comp measurable_snd) (measurable_model1 w₁ w₂)).symm ▸
    nullSingletonClass_snd_bivariateStdNormal hρ

private lemma multivariateSklarCopula_congr {d : ℕ} {π₁ π₂ : Measure (Fin d → ℝ)} (h : π₁ = π₂)
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    [∀ i : Fin d, NullSingletonClass (π₁.map fun x ↦ x i)]
    [∀ i : Fin d, NullSingletonClass (π₂.map fun x ↦ x i)] :
    multivariateSklarCopula π₁ = multivariateSklarCopula π₂ := by subst h; rfl

/-- **Model 1 Sklar copula invariance (`eq:models12`)**: `tanh` preserves the 3D Sklar copula. -/
theorem sklarCopula₃_model1Measure_eq {ρ₁₂ w₁ w₂ : ℝ}
    (hρ : ρ₁₂ ∈ Set.Ioo (-1 : ℝ) 1) (hw : (w₁, w₂) ≠ (0, 0)) :
    @sklarCopula₃ (model1Measure ρ₁₂ w₁ w₂) inferInstance
      (nullSingletonClass_fst_model1Measure hρ hw)
      (nullSingletonClass_snd1_model1Measure ⟨hρ.1.le, hρ.2.le⟩)
      (nullSingletonClass_snd2_model1Measure ⟨hρ.1.le, hρ.2.le⟩) =
    @sklarCopula₃ (model1LinearMeasure ρ₁₂ w₁ w₂) inferInstance
      (nullSingletonClass_fst_model1LinearMeasure hρ hw)
      (nullSingletonClass_snd1_model1LinearMeasure ⟨hρ.1.le, hρ.2.le⟩)
      (nullSingletonClass_snd2_model1LinearMeasure ⟨hρ.1.le, hρ.2.le⟩) := by
  have _ := nullSingletonClass_fst_model1Measure (w₁ := w₁) (w₂ := w₂) hρ hw
  have _ := nullSingletonClass_snd1_model1Measure (w₁ := w₁) (w₂ := w₂) ⟨hρ.1.le, hρ.2.le⟩
  have _ := nullSingletonClass_snd2_model1Measure (w₁ := w₁) (w₂ := w₂) ⟨hρ.1.le, hρ.2.le⟩
  have _ := nullSingletonClass_fst_model1LinearMeasure (w₁ := w₁) (w₂ := w₂) hρ hw
  have _ := nullSingletonClass_snd1_model1LinearMeasure (w₁ := w₁) (w₂ := w₂) ⟨hρ.1.le, hρ.2.le⟩
  have _ := nullSingletonClass_snd2_model1LinearMeasure (w₁ := w₁) (w₂ := w₂) ⟨hρ.1.le, hρ.2.le⟩
  let φ : Fin 3 → ℝ → ℝ := ![Real.tanh, id, id]
  have hφ : ∀ i, StrictMono (φ i) := fun i ↦ by
    fin_cases i <;> [exact strictMono_tanh; exact strictMono_id; exact strictMono_id]
  have hmφ : Measurable fun x : Fin 3 → ℝ ↦ fun i ↦ φ i (x i) :=
    measurable_pi_iff.mpr fun i ↦ (hφ i).monotone.measurable.comp (measurable_pi_apply i)
  have hmap : (model1Measure ρ₁₂ w₁ w₂).map tripleToFin =
      ((model1LinearMeasure ρ₁₂ w₁ w₂).map tripleToFin).map (fun x i ↦ φ i (x i)) := by
    rw [model1Measure_eq_map_model1LinearMeasure, Measure.map_map measurable_tripleToFin
        (Real.continuous_tanh.measurable.prodMap (measurable_id.prodMap measurable_id)),
      Measure.map_map hmφ measurable_tripleToFin]
    congr 1; ext ⟨y, x₁, x₂⟩ i; fin_cases i <;> simp [φ]
  have _ : IsProbabilityMeasure ((model1Measure ρ₁₂ w₁ w₂).map tripleToFin) :=
    (Measure.isProbabilityMeasure_map_iff measurable_tripleToFin.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure ((model1LinearMeasure ρ₁₂ w₁ w₂).map tripleToFin) :=
    (Measure.isProbabilityMeasure_map_iff measurable_tripleToFin.aemeasurable).mpr inferInstance
  rw [sklarCopula₃_def, sklarCopula₃_def]
  exact (@multivariateSklarCopula_congr 3 _ _ hmap inferInstance
    (isProbabilityMeasure_map_pi_map _ fun i ↦ (hφ i).monotone.measurable)
    (nullSingletonClass_map_tripleToFin (model1Measure ρ₁₂ w₁ w₂))
    (fun i ↦ @nullSingletonClass_map_eval_pi_map 3 _ φ hφ i
      (nullSingletonClass_map_tripleToFin (model1LinearMeasure ρ₁₂ w₁ w₂) i))).trans
      (@multivariateSklarCopula_map_pi_map 3 _ inferInstance
        (nullSingletonClass_map_tripleToFin (model1LinearMeasure ρ₁₂ w₁ w₂)) φ hφ)

/-- Deterministic graph `ν.map fun x ↦ (f x, x.1, x.2)` is singular to 3D `volume`. -/
theorem not_ac_map_graph_volume (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    ¬ (ν.map (fun x ↦ (f x, x.1, x.2)) ≪ (volume : Measure (ℝ × ℝ × ℝ))) := by
  intro hac; let G : Set (ℝ × ℝ × ℝ) := {p | p.1 = f (p.2.1, p.2.2)}
  have hG : MeasurableSet G := measurableSet_eq_fun measurable_fst (hf.comp measurable_snd)
  refine one_ne_zero ((?_ : (ν.map (fun x ↦ (f x, x.1, x.2))) G = 1).symm.trans (hac ?_))
  · rw [Measure.map_apply (hf.prodMk (measurable_fst.prodMk measurable_snd)) hG,
      show (fun x ↦ (f x, x.1, x.2)) ⁻¹' G = Set.univ from by ext; simp [G], measure_univ]
  · rw [Measure.volume_eq_prod, Measure.prod_apply_symm hG, lintegral_congr fun q ↦ by
      rw [show (fun y : ℝ ↦ (y, q)) ⁻¹' G = {f q} from by ext; simp [G],
        Real.volume_singleton], lintegral_zero]
/-- `model1LinearMeasure` is singular with respect to 3D Lebesgue measure. -/
theorem not_ac_model1LinearMeasure_volume (ρ₁₂ w₁ w₂ : ℝ) :
    ¬ (model1LinearMeasure ρ₁₂ w₁ w₂ ≪ (volume : Measure (ℝ × ℝ × ℝ))) :=
  not_ac_map_graph_volume (bivariateStdNormal ρ₁₂) (by fun_prop)
/-- `model1Measure` is singular with respect to 3D Lebesgue measure. -/
theorem not_ac_model1Measure_volume (ρ₁₂ w₁ w₂ : ℝ) :
    ¬ (model1Measure ρ₁₂ w₁ w₂ ≪ (volume : Measure (ℝ × ℝ × ℝ))) :=
  not_ac_map_graph_volume (bivariateStdNormal ρ₁₂)
    (Real.continuous_tanh.measurable.comp (by fun_prop))
/-- `model2Measure` is singular with respect to 3D Lebesgue measure. -/
theorem not_ac_model2Measure_volume (ρ₁₂ w₁ w₂ : ℝ) :
    ¬ (model2Measure ρ₁₂ w₁ w₂ ≪ (volume : Measure (ℝ × ℝ × ℝ))) :=
  not_ac_map_graph_volume (bivariateStdNormal ρ₁₂) (by fun_prop)
private def finThreeProdEquiv : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow))
private lemma volume_preserving_finThreeProdEquiv :
    MeasurePreserving finThreeProdEquiv volume volume :=
  (((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)).comp
    (PiLp.volume_preserving_symm_measurableEquiv_toLp (F := fun _ : Fin 3 ↦ ℝ))
/-- No deterministic graph law `ν.map (fun x ↦ (f x, x.1, x.2))` equals a nondegenerate
3D Gaussian `(multivariateGaussian m S).map fun z ↦ (z 0, z 1, z 2)` (`S.PosDef`). -/
theorem not_eq_posDef_multivariateGaussian_of_graph (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) (m : EuclideanSpace ℝ (Fin 3))
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef) : ν.map (fun x ↦ (f x, x.1, x.2)) ≠
      (multivariateGaussian m S).map fun z : EuclideanSpace ℝ (Fin 3) ↦ (z 0, z 1, z 2) := by
  intro heq; refine not_ac_map_graph_volume ν hf ?_
  have hac := (multivariateGaussian_absolutelyContinuous_volume m hS).map
    finThreeProdEquiv.measurable
  rwa [volume_preserving_finThreeProdEquiv.map_eq, show (finThreeProdEquiv :
    EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ) = fun z ↦ (z 0, z 1, z 2) from rfl, ← heq] at hac
/-- Linear Model 1 (`model1LinearMeasure`) is never a nondegenerate 3D Gaussian (`S.PosDef`). -/
theorem not_eq_posDef_multivariateGaussian_model1LinearMeasure (ρ₁₂ w₁ w₂ : ℝ)
    (m : EuclideanSpace ℝ (Fin 3)) {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef) :
    model1LinearMeasure ρ₁₂ w₁ w₂ ≠
      (multivariateGaussian m S).map fun z : EuclideanSpace ℝ (Fin 3) ↦ (z 0, z 1, z 2) :=
  not_eq_posDef_multivariateGaussian_of_graph (bivariateStdNormal ρ₁₂) (by fun_prop) m hS
/-- Model 1 (`model1Measure`) is never a nondegenerate 3D multivariate Gaussian (`S.PosDef`). -/
theorem not_eq_posDef_multivariateGaussian_model1Measure (ρ₁₂ w₁ w₂ : ℝ)
    (m : EuclideanSpace ℝ (Fin 3)) {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef) :
    model1Measure ρ₁₂ w₁ w₂ ≠
      (multivariateGaussian m S).map fun z : EuclideanSpace ℝ (Fin 3) ↦ (z 0, z 1, z 2) :=
  not_eq_posDef_multivariateGaussian_of_graph (bivariateStdNormal ρ₁₂)
    (Real.continuous_tanh.measurable.comp (by fun_prop)) m hS
/-- Model 2 (`model2Measure`) is never a nondegenerate 3D multivariate Gaussian (`S.PosDef`). -/
theorem not_eq_posDef_multivariateGaussian_model2Measure (ρ₁₂ w₁ w₂ : ℝ)
    (m : EuclideanSpace ℝ (Fin 3)) {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef) :
    model2Measure ρ₁₂ w₁ w₂ ≠
      (multivariateGaussian m S).map fun z : EuclideanSpace ℝ (Fin 3) ↦ (z 0, z 1, z 2) :=
  not_eq_posDef_multivariateGaussian_of_graph (bivariateStdNormal ρ₁₂) (by fun_prop) m hS

/-- In Model 1, the target `Y` lies in `(-1, 1)` almost surely. -/
theorem ae_mem_Ioo_model1Measure (ρ₁₂ w₁ w₂ : ℝ) :
    ∀ᵐ p ∂(model1Measure ρ₁₂ w₁ w₂), p.1 ∈ Set.Ioo (-1 : ℝ) 1 :=
  (ae_map_iff (measurable_model1 w₁ w₂).aemeasurable
    (measurableSet_Ioo.preimage measurable_fst)).mpr <|
    Filter.Eventually.of_forall fun x ↦ tanh_mem_Ioo (w₁ * x.1 + w₂ * x.2)
/-- In Model 2 with `0 ≤ w₁` and `0 ≤ w₂`, `0 ≤ Y` almost surely. -/
theorem ae_nonneg_model2Measure {ρ₁₂ w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    ∀ᵐ p ∂(model2Measure ρ₁₂ w₁ w₂), 0 ≤ p.1 :=
  (ae_map_iff (by fun_prop) (measurableSet_le measurable_const measurable_fst)).mpr <|
    Filter.Eventually.of_forall fun x ↦ div_nonneg (sq_nonneg _) (by positivity)
/-- In Model 2 with `0 < w₁` and `0 ≤ w₂`, `Y < 1 / w₁` almost surely. -/
theorem ae_lt_inv_model2Measure {ρ₁₂ w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 ≤ w₂) :
    ∀ᵐ p ∂(model2Measure ρ₁₂ w₁ w₂), p.1 < 1 / w₁ :=
  (ae_map_iff (by fun_prop) (measurableSet_lt measurable_fst measurable_const)).mpr <|
    Filter.Eventually.of_forall fun x ↦ by
      change x.1 ^ 2 / (1 / 10 + w₁ * x.1 ^ 2 + w₂ * x.2 ^ 2) < 1 / w₁
      rw [div_lt_div_iff₀ (by positivity) hw₁, one_mul, mul_comm _ w₁]
      linarith [mul_nonneg hw₂ (sq_nonneg x.2)]

private lemma brojaUniqueInfoOne_eq_zero_of_snd_comp (ν : Measure (ℝ × ℝ))
    [IsProbabilityMeasure ν] {g : ℝ → ℝ} (hg : Measurable g) :
    brojaUniqueInfoOne (ν.map fun x ↦ (g x.2, x.1, x.2)) = 0 := by
  refine le_antisymm ((brojaUniqueInfoOne_le_self _).trans_eq ?_) bot_le
  have h2 : AEMeasurable (fun x : ℝ × ℝ ↦ g x.2) ν := (hg.comp measurable_snd).aemeasurable
  rw [condIndepMutualInfo_map_eq_condMutualInfoRV h2 measurable_fst.aemeasurable
      measurable_snd.aemeasurable,
    condMutualInfoRV_comm h2 measurable_fst.aemeasurable measurable_snd.aemeasurable]
  exact condMutualInfoRV_eq_zero_of_indepFun_of_comp measurable_fst.aemeasurable
    measurable_snd.aemeasurable measurable_const.aemeasurable (hg.comp measurable_fst)
    (ProbabilityTheory.indepFun_const_left () _)

private lemma brojaUniqueInfoTwo_eq_zero_of_fst_comp (ν : Measure (ℝ × ℝ))
    [IsProbabilityMeasure ν] {g : ℝ → ℝ} (hg : Measurable g) :
    brojaUniqueInfoTwo (ν.map fun x ↦ (g x.1, x.1, x.2)) = 0 := by
  have hm1 : Measurable fun x : ℝ × ℝ ↦ (g x.1, x.1, x.2) := by fun_prop
  have hm2 : Measurable fun x : ℝ × ℝ ↦ (g x.2, x.1, x.2) := by fun_prop
  have hsw : (ν.map fun x ↦ (g x.1, x.1, x.2)).map (swapSourcesEquiv ℝ ℝ ℝ) =
      (ν.map Prod.swap).map fun x ↦ (g x.2, x.1, x.2) := by
    rw [Measure.map_map (swapSourcesEquiv ℝ ℝ ℝ).measurable hm1,
      Measure.map_map hm2 measurable_swap]
    congr 1; ext ⟨x₁, x₂⟩ <;> simp [swapSourcesEquiv_apply]
  rw [brojaUniqueInfoTwo_eq_brojaUniqueInfoOne_map_swapSourcesEquiv, hsw]
  exact brojaUniqueInfoOne_eq_zero_of_snd_comp (ν.map Prod.swap) hg
/-- When `w₂ = 0`, `U₂ = 0` for linear Model 1 (`model1LinearMeasure`). -/
theorem brojaUniqueInfoTwo_model1LinearMeasure_zero_right (ρ₁₂ w₁ : ℝ) :
    brojaUniqueInfoTwo (model1LinearMeasure ρ₁₂ w₁ 0) = 0 :=
  (show model1LinearMeasure ρ₁₂ w₁ 0 = (bivariateStdNormal ρ₁₂).map fun x ↦ (w₁ * x.1, x.1, x.2)
    from by rw [model1LinearMeasure_def]; congr 1; ext x <;> simp) ▸
    brojaUniqueInfoTwo_eq_zero_of_fst_comp (bivariateStdNormal ρ₁₂) (by fun_prop)
/-- When `w₁ = 0`, `U₁ = 0` for linear Model 1 (`model1LinearMeasure`). -/
theorem brojaUniqueInfoOne_model1LinearMeasure_zero_left (ρ₁₂ w₂ : ℝ) :
    brojaUniqueInfoOne (model1LinearMeasure ρ₁₂ 0 w₂) = 0 :=
  (show model1LinearMeasure ρ₁₂ 0 w₂ = (bivariateStdNormal ρ₁₂).map fun x ↦ (w₂ * x.2, x.1, x.2)
    from by rw [model1LinearMeasure_def]; congr 1; ext x <;> simp) ▸
    brojaUniqueInfoOne_eq_zero_of_snd_comp (bivariateStdNormal ρ₁₂) (by fun_prop)
/-- When `w₂ = 0`, `U₂ = 0` for Model 1 (`model1Measure`). -/
theorem brojaUniqueInfoTwo_model1Measure_zero_right (ρ₁₂ w₁ : ℝ) :
    brojaUniqueInfoTwo (model1Measure ρ₁₂ w₁ 0) = 0 :=
  brojaUniqueInfoTwo_model1Measure .. ▸ brojaUniqueInfoTwo_model1LinearMeasure_zero_right _ _
/-- When `w₁ = 0`, `U₁ = 0` for Model 1 (`model1Measure`). -/
theorem brojaUniqueInfoOne_model1Measure_zero_left (ρ₁₂ w₂ : ℝ) :
    brojaUniqueInfoOne (model1Measure ρ₁₂ 0 w₂) = 0 :=
  brojaUniqueInfoOne_model1Measure .. ▸ brojaUniqueInfoOne_model1LinearMeasure_zero_left _ _
/-- When `w₂ = 0`, `U₂ = 0` for Model 2 (`model2Measure`). -/
theorem brojaUniqueInfoTwo_model2Measure_zero_right (ρ₁₂ w₁ : ℝ) :
    brojaUniqueInfoTwo (model2Measure ρ₁₂ w₁ 0) = 0 :=
  (show model2Measure ρ₁₂ w₁ 0 = (bivariateStdNormal ρ₁₂).map fun x ↦
    (x.1 ^ 2 / (1 / 10 + w₁ * x.1 ^ 2), x.1, x.2) from by
      rw [model2Measure_def]; congr 1; ext x <;> simp) ▸
    brojaUniqueInfoTwo_eq_zero_of_fst_comp (bivariateStdNormal ρ₁₂)
      (by fun_prop : Measurable fun t : ℝ ↦ t ^ 2 / (1 / 10 + w₁ * t ^ 2))
/-- Swapping sources `(X₁, X₂)` in `model1LinearMeasure` exchanges weights `(w₁, w₂)`. -/
theorem model1LinearMeasure_map_swapSourcesEquiv (ρ₁₂ w₁ w₂ : ℝ) :
    (model1LinearMeasure ρ₁₂ w₁ w₂).map (swapSourcesEquiv ℝ ℝ ℝ) =
      model1LinearMeasure ρ₁₂ w₂ w₁ := by
  rw [model1LinearMeasure_def, model1LinearMeasure_def,
    Measure.map_map (swapSourcesEquiv ℝ ℝ ℝ).measurable (measurable_model1Linear w₁ w₂)]
  conv_rhs =>
    rw [← bivariateStdGaussian_map_swap ρ₁₂,
      Measure.map_map (measurable_model1Linear w₂ w₁) measurable_swap]
  congr 1; ext ⟨x₁, x₂⟩ <;> simp [swapSourcesEquiv_apply, add_comm]
/-- Swapping sources `(X₁, X₂)` in `model1Measure` exchanges weights `(w₁, w₂)`. -/
theorem model1Measure_map_swapSourcesEquiv (ρ₁₂ w₁ w₂ : ℝ) :
    (model1Measure ρ₁₂ w₁ w₂).map (swapSourcesEquiv ℝ ℝ ℝ) = model1Measure ρ₁₂ w₂ w₁ := by
  have hm : Measurable (Prod.map Real.tanh (Prod.map (id : ℝ → ℝ) (id : ℝ → ℝ))) :=
    Real.continuous_tanh.measurable.prodMap (measurable_id.prodMap measurable_id)
  conv_lhs =>
    rw [model1Measure_eq_map_model1LinearMeasure,
      Measure.map_map (swapSourcesEquiv ℝ ℝ ℝ).measurable hm]
  conv_rhs =>
    rw [model1Measure_eq_map_model1LinearMeasure, ← model1LinearMeasure_map_swapSourcesEquiv,
      Measure.map_map hm (swapSourcesEquiv ℝ ℝ ℝ).measurable]
  congr 1; ext ⟨y, x₁, x₂⟩ <;> simp [swapSourcesEquiv_apply]
/-- When `w₁ = w₂`, Model 1 has equal BROJA unique informations `U₁ = U₂`. -/
theorem brojaUniqueInfoOne_eq_two_model1Measure (ρ₁₂ w : ℝ) :
    brojaUniqueInfoOne (model1Measure ρ₁₂ w w) = brojaUniqueInfoTwo (model1Measure ρ₁₂ w w) := by
  rw [brojaUniqueInfoTwo_eq_brojaUniqueInfoOne_map_swapSourcesEquiv,
    model1Measure_map_swapSourcesEquiv]
/-- Exact BROJA `U₁` formula for Model 1 (`eq:models12`, `Fig. 1 left`) when `ρ₁₂ ∈ (-1, 1)` and
`w₁ ≠ 0`, `w₂ ≠ 0`: `U₁ = (1 / 2) * log ((1 - ρ₂²) / (1 - ρ₁²))` if `|w₂| < |w₁|`, else `0`. -/
theorem brojaUniqueInfoOne_model1Measure_of_ne_zero {ρ₁₂ w₁ w₂ : ℝ}
    (hρ : ρ₁₂ ∈ Set.Ioo (-1 : ℝ) 1) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    let σ := Real.sqrt (w₁ ^ 2 + 2 * ρ₁₂ * w₁ * w₂ + w₂ ^ 2)
    let ρ₁ := (w₁ + ρ₁₂ * w₂) / σ; let ρ₂ := (ρ₁₂ * w₁ + w₂) / σ
    brojaUniqueInfoOne (model1Measure ρ₁₂ w₁ w₂) = ENNReal.ofReal
      (if |w₂| < |w₁| then (1 / 2) * Real.log ((1 - ρ₂ ^ 2) / (1 - ρ₁ ^ 2)) else 0) := by
  intro σ ρ₁ ρ₂
  have hw : (w₁, w₂) ≠ (0, 0) := fun h ↦ hw₁ (congrArg Prod.fst h)
  have hvar := linear_var_pos_of_mem_Ioo hρ hw; have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hσ_sq : σ ^ 2 = w₁ ^ 2 + 2 * ρ₁₂ * w₁ * w₂ + w₂ ^ 2 := Real.sq_sqrt hvar.le
  have h1ρ : 0 < 1 - ρ₁₂ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have h1ρ₁ : 0 < 1 - ρ₁ ^ 2 := by
    rw [show 1 - ρ₁ ^ 2 = (1 - ρ₁₂ ^ 2) * w₂ ^ 2 / σ ^ 2 by
      dsimp [ρ₁]; field_simp [hσ_pos.ne']; rw [hσ_sq]; ring]; positivity
  have h1ρ₂ : 0 < 1 - ρ₂ ^ 2 := by
    rw [show 1 - ρ₂ ^ 2 = (1 - ρ₁₂ ^ 2) * w₁ ^ 2 / σ ^ 2 by
      dsimp [ρ₂]; field_simp [hσ_pos.ne']; rw [hσ_sq]; ring]; positivity
  have hiff : |ρ₂| < |ρ₁| ↔ |w₂| < |w₁| := by
    rw [← sq_lt_sq, ← sq_lt_sq, ← sub_pos, ← sub_pos (a := w₁ ^ 2), show ρ₁ ^ 2 - ρ₂ ^ 2 =
        ((1 - ρ₁₂ ^ 2) / σ ^ 2) * (w₁ ^ 2 - w₂ ^ 2) by
      dsimp [ρ₁, ρ₂]; field_simp [hσ_pos.ne']; ring]
    exact mul_pos_iff_of_pos_left (div_pos h1ρ (sq_pos_of_ne_zero hσ_pos.ne'))
  obtain ⟨hS3, hmap⟩ := model1LinearMeasure_eq_stdTrivariateGaussian_of_ne_zero hρ hw
  rw [brojaUniqueInfoOne_model1Measure, ← brojaUniqueInfoOne_map_strictMono
      (model1LinearMeasure ρ₁₂ w₁ w₂) (strictMono_mul_left_of_pos (inv_pos.mpr hσ_pos))
      strictMono_id strictMono_id,
    hmap, brojaUniqueInfoOne_stdTrivariateGaussian ⟨by nlinarith, by nlinarith⟩
      ⟨by nlinarith, by nlinarith⟩ hS3]
  congr 1; exact if_congr hiff rfl rfl
/-- Model 1 weight comparison (`Fig. 1 left`): for `ρ₁₂ ∈ (-1, 1)` and `|w₁| ≤ |w₂|`, `U₁ = 0`. -/
theorem brojaUniqueInfoOne_model1Measure_eq_zero_of_abs_le {ρ₁₂ w₁ w₂ : ℝ}
    (hρ : ρ₁₂ ∈ Set.Ioo (-1 : ℝ) 1) (hw : |w₁| ≤ |w₂|) :
    brojaUniqueInfoOne (model1Measure ρ₁₂ w₁ w₂) = 0 := by
  by_cases hw₁ : w₁ = 0
  · subst hw₁; exact brojaUniqueInfoOne_model1Measure_zero_left ρ₁₂ w₂
  · have hw₂ : w₂ ≠ 0 := fun h0 ↦ hw₁ <| by simpa [h0] using hw
    rw [brojaUniqueInfoOne_model1Measure_of_ne_zero hρ hw₁ hw₂,
      ite_eq_right_iff.mpr fun hlt ↦ (not_lt_of_ge hw hlt).elim]; simp
/-- Model 1 weight comparison (`Fig. 1 left`): for `ρ₁₂ ∈ (-1, 1)` and `|w₂| ≤ |w₁|`, `U₂ = 0`. -/
theorem brojaUniqueInfoTwo_model1Measure_eq_zero_of_abs_le {ρ₁₂ w₁ w₂ : ℝ}
    (hρ : ρ₁₂ ∈ Set.Ioo (-1 : ℝ) 1) (hw : |w₂| ≤ |w₁|) :
    brojaUniqueInfoTwo (model1Measure ρ₁₂ w₁ w₂) = 0 := by
  rw [brojaUniqueInfoTwo_eq_brojaUniqueInfoOne_map_swapSourcesEquiv,
    model1Measure_map_swapSourcesEquiv]
  exact brojaUniqueInfoOne_model1Measure_eq_zero_of_abs_le hρ hw
/-- When `w₁ = w₂`, both BROJA unique informations vanish for Model 1 (`ρ₁₂ ∈ (-1, 1)`). -/
theorem brojaUniqueInfo_model1Measure_eq_zero_of_eq {ρ₁₂ w : ℝ} (hρ : ρ₁₂ ∈ Set.Ioo (-1 : ℝ) 1) :
    brojaUniqueInfoOne (model1Measure ρ₁₂ w w) = 0 ∧
      brojaUniqueInfoTwo (model1Measure ρ₁₂ w w) = 0 :=
  ⟨brojaUniqueInfoOne_model1Measure_eq_zero_of_abs_le hρ le_rfl,
    brojaUniqueInfoTwo_model1Measure_eq_zero_of_abs_le hρ le_rfl⟩

end NeuralModels

section MaxEntropyQuantization

open scoped Papers.arxiv_2102_00218

/-- Grid endpoint `-L + (2 * L / N_x) * k` dividing `[-L, L]` into `N_x` equal segments. -/
noncomputable def gridEndpoint (L : ℝ) (N_x k : ℕ) : ℝ := -L + (2 * L / (N_x : ℝ)) * (k : ℝ)
/-- Application formula for `gridEndpoint`. -/
@[simp, grind =] theorem gridEndpoint_apply (L : ℝ) (N_x k : ℕ) :
    gridEndpoint L N_x k = -L + (2 * L / (N_x : ℝ)) * (k : ℝ) := (rfl)
/-- The zero-th grid endpoint equals `-L`. -/
theorem gridEndpoint_zero (L : ℝ) (N_x : ℕ) : gridEndpoint L N_x 0 = -L := by simp
/-- For `0 < N_x`, the `N_x`-th grid endpoint equals `L`. -/
theorem gridEndpoint_self {L : ℝ} {N_x : ℕ} (hN : 0 < N_x) : gridEndpoint L N_x N_x = L := by
  rw [gridEndpoint_apply, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]; ring
/-- For `0 < L` and `0 < N_x`, `k ↦ gridEndpoint L N_x k` is strictly monotone in `k`. -/
theorem strictMono_gridEndpoint {L : ℝ} (hL : 0 < L) {N_x : ℕ} (hN : 0 < N_x) :
    StrictMono (gridEndpoint L N_x) := fun _ _ hab ↦ by
  have hw : 0 < 2 * L / (N_x : ℝ) := by positivity
  rw [gridEndpoint_apply, gridEndpoint_apply]; gcongr

/-- Midpoint `(gridEndpoint L N_x i + gridEndpoint L N_x (i + 1)) / 2` of the `i`-th grid bin. -/
noncomputable def gridBinMidpoint (L : ℝ) (N_x : ℕ) (i : Fin N_x) : ℝ :=
  (gridEndpoint L N_x i.1 + gridEndpoint L N_x (i.1 + 1)) / 2
/-- Application formula for `gridBinMidpoint`. -/
@[simp, grind =] theorem gridBinMidpoint_apply (L : ℝ) (N_x : ℕ) (i : Fin N_x) :
    gridBinMidpoint L N_x i = (gridEndpoint L N_x i.1 + gridEndpoint L N_x (i.1 + 1)) / 2 := (rfl)
/-- For `0 < L` and `0 < N_x`, `gridBinMidpoint` lies in
`[gridEndpoint i, gridEndpoint (i+1))`. -/
theorem gridBinMidpoint_mem_Ico {L : ℝ} (hL : 0 < L) {N_x : ℕ} (hN : 0 < N_x) (i : Fin N_x) :
    gridBinMidpoint L N_x i ∈
      Set.Ico (gridEndpoint L N_x i.1) (gridEndpoint L N_x (i.1 + 1)) :=
  let hlt := strictMono_gridEndpoint hL hN (Nat.lt_succ_self i.1)
  ⟨by rw [gridBinMidpoint_apply]; linarith, by rw [gridBinMidpoint_apply]; linarith⟩

/-- 2D square cell `[x_i, x_{i+1}) × [x_j, x_{j+1})` in `[-L, L)²`. -/
noncomputable def gridBinCell (L : ℝ) (N_x : ℕ) (i j : Fin N_x) : Set (ℝ × ℝ) :=
  Set.Ico (gridEndpoint L N_x i.1) (gridEndpoint L N_x (i.1 + 1)) ×ˢ
    Set.Ico (gridEndpoint L N_x j.1) (gridEndpoint L N_x (j.1 + 1))
/-- Application formula for `gridBinCell`. -/
@[simp, grind =] theorem gridBinCell_apply (L : ℝ) (N_x : ℕ) (i j : Fin N_x) :
    gridBinCell L N_x i j =
      Set.Ico (gridEndpoint L N_x i.1) (gridEndpoint L N_x (i.1 + 1)) ×ˢ
        Set.Ico (gridEndpoint L N_x j.1) (gridEndpoint L N_x (j.1 + 1)) := (rfl)
/-- Every grid cell `gridBinCell L N_x i j` is Borel measurable. -/
theorem measurableSet_gridBinCell (L : ℝ) (N_x : ℕ) (i j : Fin N_x) :
    MeasurableSet (gridBinCell L N_x i j) := measurableSet_Ico.prod measurableSet_Ico

/-- For `0 < L` and `0 < N_x`, distinct grid cells are pairwise disjoint. -/
theorem pairwiseDisjoint_gridBinCell {L : ℝ} (hL : 0 < L) {N_x : ℕ} (hN : 0 < N_x) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin N_x × Fin N_x))
      fun p ↦ gridBinCell L N_x p.1 p.2 := by
  intro p _ q _ hpq; refine Set.disjoint_left.mpr fun x hxp hxq ↦ ?_
  simp only [gridBinCell_apply, Set.mem_prod, Set.mem_Ico] at hxp hxq
  have hm := (strictMono_gridEndpoint hL hN).monotone
  by_cases h1 : p.1 = q.1 <;>
    [rcases lt_or_gt_of_ne (Fin.val_ne_of_ne fun h2 ↦ hpq (Prod.ext h1 h2)) with hlt | hlt;
     rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h1) with hlt | hlt] <;>
    have := hm (Nat.succ_le_of_lt hlt) <;>
    linarith [hxp.1.1, hxp.1.2, hxq.1.1, hxq.1.2, hxp.2.1, hxp.2.2, hxq.2.1, hxq.2.2]

/-- For `0 < L` and `0 < N_x`, `gridBinCell L N_x p.1 p.2` partitions `[-L, L) × [-L, L)`. -/
theorem iUnion_gridBinCell_eq {L : ℝ} (hL : 0 < L) {N_x : ℕ} (hN : 0 < N_x) :
    (⋃ p : Fin N_x × Fin N_x, gridBinCell L N_x p.1 p.2) =
      Set.Ico (-L) L ×ˢ Set.Ico (-L) L := by
  have hm := (strictMono_gridEndpoint hL hN).monotone
  have hw : 0 < 2 * L / (N_x : ℝ) := by positivity
  have find_bin {x : ℝ} (hx : x ∈ Set.Ico (-L) L) :
      ∃ i : Fin N_x, x ∈ Set.Ico (gridEndpoint L N_x i.1) (gridEndpoint L N_x (i.1 + 1)) := by
    let t := (x + L) / (2 * L / (N_x : ℝ))
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hx.1]) hw.le
    have htN : t < N_x := (div_lt_iff₀ hw).mpr <| by
      rw [show (N_x : ℝ) * (2 * L / N_x) = 2 * L by field_simp [Nat.cast_ne_zero.mpr hN.ne']]
      linarith [hx.2]
    refine ⟨⟨Nat.floor t, (Nat.floor_lt ht0).mpr htN⟩, ?_, ?_⟩
    · have h1 := (le_div_iff₀ hw).mp (Nat.floor_le ht0); rw [mul_comm] at h1
      change -L + (2 * L / (N_x : ℝ)) * (Nat.floor t : ℝ) ≤ x; dsimp only [t] at *; linarith
    · have h2 := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one t); rw [mul_comm] at h2
      change x < -L + (2 * L / (N_x : ℝ)) * ((Nat.floor t + 1 : ℕ) : ℝ)
      dsimp only [t] at *; push_cast; linarith
  have bnd {a : Fin N_x} {y : ℝ}
      (hy : y ∈ Set.Ico (gridEndpoint L N_x a.1) (gridEndpoint L N_x (a.1 + 1))) :
      y ∈ Set.Ico (-L) L :=
    ⟨((gridEndpoint_zero L N_x).symm.trans_le (hm (Nat.zero_le _))).trans hy.1,
     hy.2.trans_le ((hm (Nat.succ_le_of_lt a.2)).trans_eq (gridEndpoint_self hN))⟩
  ext ⟨x₁, x₂⟩; simp only [Set.mem_iUnion, gridBinCell_apply, Set.mem_prod, Prod.exists]
  exact ⟨fun ⟨_, _, hx₁, hx₂⟩ ↦ ⟨bnd hx₁, bnd hx₂⟩, fun ⟨hx₁, hx₂⟩ ↦ by
    obtain ⟨i, hi⟩ := find_bin hx₁; obtain ⟨j, hj⟩ := find_bin hx₂; exact ⟨i, j, hi, hj⟩⟩
/-- Unnormalized grid probability mass assigned to cell `(i, j)` under
`bivariateStdNormal ρ`. -/
noncomputable def gridBinRawWeight (ρ L : ℝ) (N_x : ℕ) (i j : Fin N_x) : ℝ :=
  (bivariateStdNormal ρ).real (gridBinCell L N_x i j)
/-- Application formula for `gridBinRawWeight`. -/
@[simp, grind =] theorem gridBinRawWeight_apply (ρ L : ℝ) (N_x : ℕ) (i j : Fin N_x) :
    gridBinRawWeight ρ L N_x i j = (bivariateStdNormal ρ).real (gridBinCell L N_x i j) := (rfl)
/-- **Appendix E bin probability**: `gridBinRawWeight` equals the density integral over cell. -/
theorem gridBinRawWeight_eq_integral {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (L : ℝ) (N_x : ℕ) (i j : Fin N_x) :
    gridBinRawWeight ρ L N_x i j =
      ∫ p in gridBinCell L N_x i j, bivariateStdGaussianPDF p.1 p.2 ρ := by
  have hρabs : |ρ| < 1 := abs_lt.mpr hρ
  have hnn (p : ℝ × ℝ) : 0 ≤ bivariateStdGaussianPDF p.1 p.2 ρ :=
    (bivariateStdGaussianPDF_pos p.1 p.2 hρabs).le
  have hst : (bivariateStdNormal ρ) (gridBinCell L N_x i j) =
      ∫⁻ p in gridBinCell L N_x i j, ENNReal.ofReal (bivariateStdGaussianPDF p.1 p.2 ρ) :=
    (bivariateStdGaussian_eq_withDensity hρabs).symm ▸
      withDensity_apply _ (measurableSet_gridBinCell L N_x i j)
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ bivariateStdGaussianPDF p.1 p.2 ρ)
      (gridBinCell L N_x i j) volume :=
    ⟨(measurable_bivariateStdGaussianPDF ρ).aestronglyMeasurable.restrict, by
      rw [hasFiniteIntegral_iff_norm]; simp_rw [Real.norm_of_nonneg (hnn _), ← hst]
      exact prob_le_one.trans_lt ENNReal.one_lt_top⟩
  rw [gridBinRawWeight_apply, measureReal_def, hst,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn)]
/-- Total mass of `bivariateStdNormal ρ` across all `N_x × N_x` cells in `[-L, L)²`. -/
noncomputable def gridBinTotal (ρ L : ℝ) (N_x : ℕ) : ℝ :=
  ∑ p : Fin N_x × Fin N_x, gridBinRawWeight ρ L N_x p.1 p.2
/-- Definitional unfolding of `gridBinTotal`. -/
theorem gridBinTotal_def (ρ L : ℝ) (N_x : ℕ) :
    gridBinTotal ρ L N_x = ∑ p : Fin N_x × Fin N_x, gridBinRawWeight ρ L N_x p.1 p.2 := (rfl)
/-- For `0 < L` and `0 < N_x`, `gridBinTotal` equals
`(bivariateStdNormal ρ).real ([-L, L)²)`. -/
theorem gridBinTotal_eq_measureReal (ρ : ℝ) {L : ℝ} (hL : 0 < L) {N_x : ℕ} (hN : 0 < N_x) :
    gridBinTotal ρ L N_x = (bivariateStdNormal ρ).real (Set.Ico (-L) L ×ˢ Set.Ico (-L) L) := by
  have hsum := measureReal_biUnion_finset (μ := bivariateStdNormal ρ)
    (s := (Finset.univ : Finset (Fin N_x × Fin N_x)))
    (fun _ _ _ _ h ↦ pairwiseDisjoint_gridBinCell hL hN trivial trivial h)
    fun p _ ↦ measurableSet_gridBinCell L N_x p.1 p.2
  simp only [Finset.mem_univ, Set.iUnion_true, iUnion_gridBinCell_eq hL hN] at hsum
  rw [gridBinTotal_def]; simp_rw [gridBinRawWeight_apply]; rw [← hsum]
/-- For `ρ ∈ (-1, 1)`, `0 < L`, and `0 < N_x`, `gridBinTotal ρ L N_x` is strictly positive. -/
theorem gridBinTotal_pos {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) {L : ℝ} (hL : 0 < L)
    {N_x : ℕ} (hN : 0 < N_x) : 0 < gridBinTotal ρ L N_x := by
  have hρabs : |ρ| < 1 := abs_lt.mpr hρ
  rw [gridBinTotal_eq_measureReal ρ hL hN, measureReal_def]
  let U : Set (ℝ × ℝ) := Set.Ioo (-L) L ×ˢ Set.Ioo (-L) L
  have hU_vol : 0 < (volume : Measure (ℝ × ℝ)) U := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hU_pos : 0 < (bivariateStdNormal ρ) U := by
    rw [bivariateStdGaussian_eq_withDensity hρabs,
      withDensity_apply _ (measurableSet_Ioo.prod measurableSet_Ioo)]
    by_contra hle
    have h0 : ∫⁻ a in U, ENNReal.ofReal (bivariateStdGaussianPDF a.1 a.2 ρ) = 0 :=
      le_antisymm (not_lt.mp hle) bot_le
    rw [lintegral_eq_zero_iff (measurable_bivariateStdGaussianPDF ρ).ennreal_ofReal] at h0
    have _ : NeZero (volume.restrict U) := ⟨fun hz ↦ hU_vol.ne' <| by
      simpa [U] using congrArg (fun m : Measure (ℝ × ℝ) ↦ m Set.univ) hz⟩
    obtain ⟨p, hp⟩ := h0.exists
    exact (bivariateStdGaussianPDF_pos p.1 p.2 hρabs).not_ge (ENNReal.ofReal_eq_zero.mp hp)
  exact ENNReal.toReal_pos (hU_pos.trans_le (measure_mono
    (Set.prod_mono Set.Ioo_subset_Ico_self Set.Ioo_subset_Ico_self))).ne' (measure_ne_top _ _)

/-- Normalized bivariate grid distribution `p(x̂₁, x̂₂)` on `Fin N_x × Fin N_x`. -/
noncomputable def gridBinWeights (ρ L : ℝ) (N_x : ℕ) (p : Fin N_x × Fin N_x) : ℝ :=
  gridBinRawWeight ρ L N_x p.1 p.2 / gridBinTotal ρ L N_x
/-- Application formula for `gridBinWeights`. -/
@[simp, grind =] theorem gridBinWeights_apply (ρ L : ℝ) (N_x : ℕ) (p : Fin N_x × Fin N_x) :
    gridBinWeights ρ L N_x p = gridBinRawWeight ρ L N_x p.1 p.2 / gridBinTotal ρ L N_x := (rfl)
/-- For `ρ ∈ (-1, 1)`, `0 < L`, `0 < N_x`, `gridBinWeights` is a valid `IsProbDist`. -/
theorem isProbDist_gridBinWeights {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) {L : ℝ} (hL : 0 < L)
    {N_x : ℕ} (hN : 0 < N_x) : IsProbDist (gridBinWeights ρ L N_x) := by
  have htot := gridBinTotal_pos hρ hL hN
  refine isProbDist_iff.mpr ⟨fun p ↦ div_nonneg measureReal_nonneg htot.le, ?_⟩
  simp_rw [gridBinWeights_apply, ← Finset.sum_div, ← gridBinTotal_def]; exact div_self htot.ne'
/-- Discrete probability mass function `PMF (Fin N_x × Fin N_x)` induced by `gridBinWeights`. -/
noncomputable def gridBinPMF {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) {L : ℝ} (hL : 0 < L)
    {N_x : ℕ} (hN : 0 < N_x) : PMF (Fin N_x × Fin N_x) :=
  (isProbDist_gridBinWeights hρ hL hN).toPMF
/-- Evaluation formula for `gridBinPMF`. -/
@[simp, grind =] theorem gridBinPMF_apply {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) {L : ℝ}
    (hL : 0 < L) {N_x : ℕ} (hN : 0 < N_x) (p : Fin N_x × Fin N_x) :
    gridBinPMF hρ hL hN p = ENNReal.ofReal (gridBinWeights ρ L N_x p) :=
  IsProbDist.toPMF_apply _ p

/-- **Appendix E discrete joint distribution `p(ŷ, x̂₁, x̂₂)`**: assigns `p₁₂ (i, j)` when
`Y_fn (x_mid i, x_mid j) ∈ s y`, and `0` otherwise. -/
noncomputable def maxEntQuantizedDist {N_x N_y : ℕ} (p₁₂ : Fin N_x × Fin N_x → ℝ)
    (Y_fn : ℝ × ℝ → ℝ) (x_mid : Fin N_x → ℝ) (s : Fin N_y → Set ℝ)
    (z : Fin N_y × Fin N_x × Fin N_x) : ℝ :=
  (s z.1).indicator (fun _ ↦ p₁₂ (z.2.1, z.2.2)) (Y_fn (x_mid z.2.1, x_mid z.2.2))
/-- Application formula for `maxEntQuantizedDist`. -/
@[simp, grind =] theorem maxEntQuantizedDist_apply {N_x N_y : ℕ} (p₁₂ : Fin N_x × Fin N_x → ℝ)
    (Y_fn : ℝ × ℝ → ℝ) (x_mid : Fin N_x → ℝ) (s : Fin N_y → Set ℝ)
    (z : Fin N_y × Fin N_x × Fin N_x) : maxEntQuantizedDist p₁₂ Y_fn x_mid s z =
      (s z.1).indicator (fun _ ↦ p₁₂ (z.2.1, z.2.2)) (Y_fn (x_mid z.2.1, x_mid z.2.2)) := (rfl)
/-- **Marginal conservation of `(X₁, X₂)`**: summing `maxEntQuantizedDist` over `y` gives
`p₁₂`. -/
theorem maxEntQuantizedDist_sum_y_eq {N_x N_y : ℕ} (p₁₂ : Fin N_x × Fin N_x → ℝ)
    (Y_fn : ℝ × ℝ → ℝ) (x_mid : Fin N_x → ℝ) {s : Fin N_y → Set ℝ}
    (hs : ∀ r : ℝ, ∃! y : Fin N_y, r ∈ s y) (i j : Fin N_x) :
    ∑ y : Fin N_y, maxEntQuantizedDist p₁₂ Y_fn x_mid s (y, i, j) = p₁₂ (i, j) := by
  obtain ⟨y₀, hy₀, huniq⟩ := hs (Y_fn (x_mid i, x_mid j))
  exact (Finset.sum_eq_single y₀ (fun y _ hy ↦ by
    rw [maxEntQuantizedDist_apply, Set.indicator_of_notMem fun h ↦ absurd (huniq y h) hy])
    fun hm ↦ (hm (Finset.mem_univ _)).elim).trans (by simp [hy₀])
/-- If `p₁₂` is an `IsProbDist` and `s` partitions `ℝ`, `maxEntQuantizedDist` is valid. -/
theorem isProbDist_maxEntQuantizedDist {N_x N_y : ℕ} {p₁₂ : Fin N_x × Fin N_x → ℝ}
    (hp₁₂ : IsProbDist p₁₂) (Y_fn : ℝ × ℝ → ℝ) (x_mid : Fin N_x → ℝ) {s : Fin N_y → Set ℝ}
    (hs : ∀ r : ℝ, ∃! y : Fin N_y, r ∈ s y) :
    IsProbDist (maxEntQuantizedDist p₁₂ Y_fn x_mid s) :=
  isProbDist_iff.mpr ⟨fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ hp₁₂.nonneg _) _, by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [fun p : Fin N_x × Fin N_x ↦
      maxEntQuantizedDist_sum_y_eq p₁₂ Y_fn x_mid hs p.1 p.2]
    exact hp₁₂.sum_eq_one⟩
/-- Probability mass function `PMF (Fin N_y × Fin N_x × Fin N_x)` induced by
`maxEntQuantizedDist`. -/
noncomputable def maxEntQuantizedPMF {N_x N_y : ℕ} {p₁₂ : Fin N_x × Fin N_x → ℝ}
    (hp₁₂ : IsProbDist p₁₂) (Y_fn : ℝ × ℝ → ℝ) (x_mid : Fin N_x → ℝ) {s : Fin N_y → Set ℝ}
    (hs : ∀ r : ℝ, ∃! y : Fin N_y, r ∈ s y) : PMF (Fin N_y × Fin N_x × Fin N_x) :=
  (isProbDist_maxEntQuantizedDist hp₁₂ Y_fn x_mid hs).toPMF
/-- Evaluation formula for `maxEntQuantizedPMF`. -/
@[simp, grind =] theorem maxEntQuantizedPMF_apply {N_x N_y : ℕ} {p₁₂ : Fin N_x × Fin N_x → ℝ}
    (hp₁₂ : IsProbDist p₁₂) (Y_fn : ℝ × ℝ → ℝ) (x_mid : Fin N_x → ℝ) {s : Fin N_y → Set ℝ}
    (hs : ∀ r : ℝ, ∃! y : Fin N_y, r ∈ s y) (z : Fin N_y × Fin N_x × Fin N_x) :
    maxEntQuantizedPMF hp₁₂ Y_fn x_mid hs z =
      ENNReal.ofReal (maxEntQuantizedDist p₁₂ Y_fn x_mid s z) :=
  IsProbDist.toPMF_apply _ z

/-- **Equiprobable quantile binning** (`quantileMaxEntBins`): splits `ℝ` into `N_y` quantile
intervals `(-∞, q(1/N_y))`, `[q(k/N_y), q((k+1)/N_y))`, ..., `[q((N_y-1)/N_y), ∞)`. -/
noncomputable def quantileMaxEntBins (ν : Measure ℝ) (N_y : ℕ) (y : Fin N_y) : Set ℝ :=
  if N_y ≤ 1 then Set.univ
  else if y.1 = 0 then Set.Iio (ν.quantile (1 / (N_y : ℝ)))
  else if y.1 + 1 = N_y then Set.Ici (ν.quantile ((y.1 : ℝ) / (N_y : ℝ)))
  else Set.Ico (ν.quantile ((y.1 : ℝ) / (N_y : ℝ)))
    (ν.quantile (((y.1 + 1 : ℕ) : ℝ) / (N_y : ℝ)))
/-- Definitional unfolding of `quantileMaxEntBins`. -/
theorem quantileMaxEntBins_def (ν : Measure ℝ) (N_y : ℕ) (y : Fin N_y) :
    quantileMaxEntBins ν N_y y =
      if N_y ≤ 1 then Set.univ
      else if y.1 = 0 then Set.Iio (ν.quantile (1 / (N_y : ℝ)))
      else if y.1 + 1 = N_y then Set.Ici (ν.quantile ((y.1 : ℝ) / (N_y : ℝ)))
      else Set.Ico (ν.quantile ((y.1 : ℝ) / (N_y : ℝ)))
        (ν.quantile (((y.1 + 1 : ℕ) : ℝ) / (N_y : ℝ))) := (rfl)
/-- Every quantile bin `quantileMaxEntBins ν N_y y` is Borel measurable. -/
theorem measurableSet_quantileMaxEntBins (ν : Measure ℝ) (N_y : ℕ) (y : Fin N_y) :
    MeasurableSet (quantileMaxEntBins ν N_y y) := by
  rw [quantileMaxEntBins_def]; split_ifs
  exacts [MeasurableSet.univ, measurableSet_Iio, measurableSet_Ici, measurableSet_Ico]
private lemma quantile_grid_mono (ν : Measure ℝ) {N_y j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k < N_y) :
    ν.quantile ((j : ℝ) / N_y) ≤ ν.quantile ((k : ℝ) / N_y) :=
  have hN : (0 : ℝ) < N_y := Nat.cast_pos.mpr (by omega)
  Measure.monotoneOn_quantile ν ⟨div_pos (by exact_mod_cast hj) hN,
      (div_lt_one hN).mpr (by exact_mod_cast hjk.trans_lt hk)⟩
    ⟨div_pos (by exact_mod_cast hj.trans hjk) hN, (div_lt_one hN).mpr (by exact_mod_cast hk)⟩
    (by gcongr)
/-- For any measure `ν` on `ℝ` and `0 < N_y`, `quantileMaxEntBins ν N_y` partitions `ℝ`. -/
theorem existsUnique_mem_quantileMaxEntBins (ν : Measure ℝ) {N_y : ℕ} (hN : 0 < N_y) (r : ℝ) :
    ∃! y : Fin N_y, r ∈ quantileMaxEntBins ν N_y y := by
  by_cases hN1 : N_y ≤ 1
  · have : N_y = 1 := le_antisymm hN1 hN; subst this
    exact ⟨⟨0, hN⟩, by simp [quantileMaxEntBins_def], fun y _ ↦ Fin.ext (by omega)⟩
  · have hN2 : 2 ≤ N_y := Nat.lt_of_not_ge hN1
    let q : ℕ → ℝ := fun k ↦ ν.quantile ((k : ℝ) / N_y)
    have hq (y : Fin N_y) : quantileMaxEntBins ν N_y y = if y.1 = 0 then Set.Iio (q 1)
        else if y.1 + 1 = N_y then Set.Ici (q y.1) else Set.Ico (q y.1) (q (y.1 + 1)) := by
      simp [quantileMaxEntBins_def, hN1, q]
    have hr_lo {y : Fin N_y} (hy : 0 < y.1) (hr : r ∈ quantileMaxEntBins ν N_y y) :
        q y.1 ≤ r := by rw [hq] at hr; split_ifs at hr <;> [omega; exact hr; exact hr.1]
    have hr_hi {y : Fin N_y} (hy : y.1 + 1 < N_y) (hr : r ∈ quantileMaxEntBins ν N_y y) :
        r < q (y.1 + 1) := by
      rw [hq] at hr; split_ifs at hr with h0 <;> [simpa [h0] using hr; omega; exact hr.2]
    have hex : ∃ y : Fin N_y, r ∈ quantileMaxEntBins ν N_y y := by
      by_cases hr1 : r < q 1
      · exact ⟨⟨0, hN⟩, by rw [hq]; simp [hr1]⟩
      · let S := (Finset.Ico 1 N_y).filter fun k ↦ q k ≤ r
        have h1S : 1 ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hN2⟩, not_lt.mp hr1⟩
        let k := S.max' ⟨1, h1S⟩; have hkm := Finset.mem_filter.mp (Finset.max'_mem S ⟨1, h1S⟩)
        have hk := Finset.mem_Ico.mp hkm.1; refine ⟨⟨k, hk.2⟩, ?_⟩; rw [hq]; split_ifs with h0 hL
        · exact absurd h0 (Nat.ne_of_gt hk.1)
        · exact hkm.2
        · exact ⟨hkm.2, by_contra fun hle ↦ (Nat.lt_succ_self k).not_ge (Finset.le_max' S (k + 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
              ⟨Nat.le_succ_of_le hk.1, lt_of_le_of_ne hk.2 hL⟩, not_lt.mp hle⟩))⟩
    obtain ⟨y, hy⟩ := hex; refine ⟨y, hy, fun z hz ↦ by_contra fun hne ↦ ?_⟩
    have hc {a b : Fin N_y} (hab : a.1 < b.1) (ha : r ∈ quantileMaxEntBins ν N_y a)
        (hb : r ∈ quantileMaxEntBins ν N_y b) : False :=
      ((quantile_grid_mono ν (Nat.succ_pos a.1) hab b.2).trans
        (hr_lo (by omega) hb)).not_gt (hr_hi (by omega) ha)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt <;>
      [exact hc hlt hz hy; exact hc hlt hy hz]
private lemma measureReal_Iio_eq_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (x : ℝ) : ν.real (Set.Iio x) = cdf ν x := by
  rw [cdf_eq_real]; refine measureReal_eq_measureReal_of_null_sdiff Set.Iio_subset_Iic_self ?_
  rw [Set.Iic_sdiff_Iio, Set.Icc_self, measureReal_eq_zero_iff]; exact measure_singleton x
/-- **Appendix E equiprobable binning property**: for any atomless probability measure `ν` on `ℝ`
and `0 < N_y`, every quantile bin `quantileMaxEntBins ν N_y y` has exact probability `1 / N_y`. -/
theorem measureReal_quantileMaxEntBins (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {N_y : ℕ} (hN : 0 < N_y) (y : Fin N_y) :
    ν.real (quantileMaxEntBins ν N_y y) = 1 / (N_y : ℝ) := by
  have huniv : ν.real Set.univ = 1 := by simp [measureReal_def]
  by_cases hN1 : N_y ≤ 1
  · have : N_y = 1 := le_antisymm hN1 hN; subst this; rw [quantileMaxEntBins_def]; simp [huniv]
  · have hN2 : 2 ≤ N_y := Nat.lt_of_not_ge hN1; have hN_pos : (0 : ℝ) < N_y := by positivity
    have hIoo {k : ℕ} (hk1 : 0 < k) (hk2 : k < N_y) : (k : ℝ) / N_y ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by positivity) hN_pos, (div_lt_one hN_pos).mpr (by exact_mod_cast hk2)⟩
    rw [quantileMaxEntBins_def, ite_eq_right_iff.mpr fun h ↦ absurd h hN1]
    split_ifs with hy0 hyL
    · have h01 := hIoo one_pos hN2
      rw [measureReal_Iio_eq_cdf]; simpa using Measure.cdf_quantile_of_noAtoms ν h01.1 h01.2
    · let qy := ν.quantile ((y.1 : ℝ) / N_y); have h0y := hIoo (Nat.pos_of_ne_zero hy0) y.2
      have hadd := measureReal_union (μ := ν) (Set.Iio_disjoint_Ici (le_refl qy))
        measurableSet_Ici (measure_ne_top _ _) (measure_ne_top _ _)
      rw [Set.Iio_union_Ici, huniv, measureReal_Iio_eq_cdf,
        Measure.cdf_quantile_of_noAtoms ν h0y.1 h0y.2] at hadd
      have : (y.1 : ℝ) + 1 = N_y := by exact_mod_cast hyL
      rw [show ν.real (Set.Ici qy) = 1 - (y.1 : ℝ) / N_y by linarith]
      field_simp [hN_pos.ne']; linarith
    · have hyL' : y.1 + 1 < N_y := lt_of_le_of_ne y.2 hyL
      have h0y := hIoo (Nat.pos_of_ne_zero hy0) y.2; have h0y1 := hIoo (Nat.succ_pos y.1) hyL'
      have hq := quantile_grid_mono ν (Nat.pos_of_ne_zero hy0) (Nat.le_add_right y.1 1) hyL'
      rw [← show Set.Iio (ν.quantile (((y.1 + 1 : ℕ) : ℝ) / N_y)) \
            Set.Iio (ν.quantile ((y.1 : ℝ) / N_y)) =
            Set.Ico (ν.quantile ((y.1 : ℝ) / N_y)) (ν.quantile (((y.1 + 1 : ℕ) : ℝ) / N_y)) from
          by ext x; simp only [Set.mem_sdiff, Set.mem_Iio, Set.mem_Ico, not_lt]; tauto,
        measureReal_sdiff (Set.Iio_subset_Iio hq) measurableSet_Iio (measure_ne_top _ _),
        measureReal_Iio_eq_cdf, measureReal_Iio_eq_cdf,
        Measure.cdf_quantile_of_noAtoms ν h0y1.1 h0y1.2,
        Measure.cdf_quantile_of_noAtoms ν h0y.1 h0y.2]
      push_cast; field_simp [hN_pos.ne']; ring
private lemma sq_eq_mem_sqrt_pair {x r : ℝ} (h : x ^ 2 = r) :
    x ∈ ({Real.sqrt r, -Real.sqrt r} : Set ℝ) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (Real.sq_sqrt (h ▸ sq_nonneg x)).symm) with
    h1 | h1 <;> simp [h1]
/-- For `ρ₁₂ ∈ (-1, 1)` and `0 ≤ w₁, 0 ≤ w₂`, the target marginal of Model 2 is atomless. -/
theorem nullSingletonClass_fst_model2Measure {ρ₁₂ w₁ w₂ : ℝ}
    (hρ : ρ₁₂ ∈ Set.Ioo (-1 : ℝ) 1) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    NullSingletonClass ((model2Measure ρ₁₂ w₁ w₂).map Prod.fst) := by
  refine ⟨fun c ↦ ?_⟩
  let f : ℝ × ℝ → ℝ := fun x ↦ x.1 ^ 2 / (1 / 10 + w₁ * x.1 ^ 2 + w₂ * x.2 ^ 2)
  rw [show (model2Measure ρ₁₂ w₁ w₂).map Prod.fst = (bivariateStdNormal ρ₁₂).map f from by
      rw [model2Measure_def, Measure.map_map measurable_fst (by fun_prop)]; rfl,
    Measure.map_apply (by fun_prop) (measurableSet_singleton c)]
  refine ((bivariateStdGaussian_eq_withDensity (abs_lt.mpr hρ)).symm ▸
    withDensity_absolutelyContinuous _ _) ?_
  rw [Measure.volume_eq_prod,
    Measure.prod_apply ((measurableSet_singleton c).preimage (by fun_prop))]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  change ∀ᵐ x₁ ∂volume, (volume : Measure ℝ) (Prod.mk x₁ ⁻¹' (f ⁻¹' {c})) = 0
  have hd (x₁ x₂ : ℝ) : 0 < 1 / 10 + w₁ * x₁ ^ 2 + w₂ * x₂ ^ 2 := by positivity
  by_cases hc0 : c = 0
  · filter_upwards [ae_iff.mpr (by simp : (volume : Measure ℝ) {x : ℝ | ¬x ≠ 0} = 0)]
      with x₁ hx₁
    rw [show Prod.mk x₁ ⁻¹' (f ⁻¹' {c}) = ∅ from Set.eq_empty_iff_forall_notMem.mpr
        fun x₂ h ↦ by
      dsimp [f] at h; rw [hc0] at h
      rcases div_eq_zero_iff.mp h with h0 | h0
      exacts [hx₁ (sq_eq_zero_iff.mp h0), (hd x₁ x₂).ne' h0], measure_empty]
  · by_cases hw₂0 : w₂ = 0
    · let r := (c / 10) / (1 - c * w₁)
      filter_upwards [((Set.countable_singleton (-Real.sqrt r)).insert
        (Real.sqrt r)).ae_notMem volume] with x₁ hx₁
      rw [show Prod.mk x₁ ⁻¹' (f ⁻¹' {c}) = ∅ from Set.eq_empty_iff_forall_notMem.mpr
          fun x₂ h ↦ by
        have h' := (div_eq_iff (hd x₁ x₂).ne').mp (by simpa [f] using h)
        rw [hw₂0, zero_mul, add_zero] at h'
        exact (eq_or_ne (1 - c * w₁) 0).elim (fun hcw ↦ hc0 (by nlinarith))
          fun hcw ↦ hx₁ (sq_eq_mem_sqrt_pair (by dsimp [r]; rw [eq_div_iff hcw]; linarith)),
        measure_empty]
    · refine Filter.Eventually.of_forall fun x₁ ↦ measure_mono_null (fun x₂ hx₂ ↦
        sq_eq_mem_sqrt_pair (r := (x₁ ^ 2 - c * (1 / 10 + w₁ * x₁ ^ 2)) / (c * w₂)) <| by
          have := (div_eq_iff (hd x₁ x₂).ne').mp (by simpa [f] using hx₂)
          rw [eq_div_iff (mul_ne_zero hc0 hw₂0)]; linarith) ((Set.toFinite _).measure_zero _)

/-- Paper Appendix E grid half-width `L = 8`. -/
def paperGridL : ℝ := 8
/-- Definitional unfolding of `paperGridL`. -/
theorem paperGridL_def : paperGridL = 8 := (rfl)
/-- Paper Appendix E grid resolution `N_x = 16`. -/
def paperGridNx : ℕ := 16
/-- Definitional unfolding of `paperGridNx`. -/
theorem paperGridNx_def : paperGridNx = 16 := (rfl)
/-- Paper Appendix E target bin count `N_y = 3`. -/
def paperQuantNy : ℕ := 3
/-- Definitional unfolding of `paperQuantNy`. -/
theorem paperQuantNy_def : paperQuantNy = 3 := (rfl)
private lemma quantized_equiprobable_aux {ρ₁₂ L : ℝ} (hρ : ρ₁₂ ∈ Set.Ioo (-1 : ℝ) 1)
    (hL : 0 < L) {N_x N_y : ℕ} (hNx : 0 < N_x) (hNy : 0 < N_y) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] (Y_fn : ℝ × ℝ → ℝ) (y : Fin N_y) :
    let s := quantileMaxEntBins ν N_y; let p₁₂ := gridBinWeights ρ₁₂ L N_x
    let x_mid := gridBinMidpoint L N_x
    ν.real (s y) = 1 / (N_y : ℝ) ∧ IsProbDist (maxEntQuantizedDist p₁₂ Y_fn x_mid s) ∧
      (∀ i j : Fin N_x, ∑ y' : Fin N_y, maxEntQuantizedDist p₁₂ Y_fn x_mid s (y', i, j) =
        p₁₂ (i, j)) :=
  have hs := existsUnique_mem_quantileMaxEntBins ν hNy
  ⟨measureReal_quantileMaxEntBins _ hNy y,
    isProbDist_maxEntQuantizedDist (isProbDist_gridBinWeights hρ hL hNx) _ _ hs,
    fun i j ↦ maxEntQuantizedDist_sum_y_eq _ _ _ hs i j⟩
/-- **Appendix E instantiation for Model 1**: equiprobable `1 / N_y` bins and marginal-conserving
`maxEntQuantizedDist`. -/
theorem model1Quantized_equiprobable_and_isProbDist {ρ₁₂ w₁ w₂ L : ℝ}
    (hρ : ρ₁₂ ∈ Set.Ioo (-1 : ℝ) 1) (hw : (w₁, w₂) ≠ (0, 0)) (hL : 0 < L)
    {N_x N_y : ℕ} (hNx : 0 < N_x) (hNy : 0 < N_y) (y : Fin N_y) :
    let ν := (model1Measure ρ₁₂ w₁ w₂).map Prod.fst
    let s := quantileMaxEntBins ν N_y; let p₁₂ := gridBinWeights ρ₁₂ L N_x
    let x_mid := gridBinMidpoint L N_x
    let Y_fn := fun x : ℝ × ℝ ↦ Real.tanh (w₁ * x.1 + w₂ * x.2)
    ν.real (s y) = 1 / (N_y : ℝ) ∧ IsProbDist (maxEntQuantizedDist p₁₂ Y_fn x_mid s) ∧
      (∀ i j : Fin N_x, ∑ y' : Fin N_y, maxEntQuantizedDist p₁₂ Y_fn x_mid s (y', i, j) =
        p₁₂ (i, j)) := by
  have _ := nullSingletonClass_fst_model1Measure (w₁ := w₁) (w₂ := w₂) hρ hw
  exact quantized_equiprobable_aux hρ hL hNx hNy _ _ y
/-- **Appendix E instantiation for Model 2**: equiprobable `1 / N_y` bins and marginal-conserving
`maxEntQuantizedDist` (`0 ≤ w₁, 0 ≤ w₂`). -/
theorem model2Quantized_equiprobable_and_isProbDist {ρ₁₂ w₁ w₂ L : ℝ}
    (hρ : ρ₁₂ ∈ Set.Ioo (-1 : ℝ) 1) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hL : 0 < L)
    {N_x N_y : ℕ} (hNx : 0 < N_x) (hNy : 0 < N_y) (y : Fin N_y) :
    let ν := (model2Measure ρ₁₂ w₁ w₂).map Prod.fst
    let s := quantileMaxEntBins ν N_y; let p₁₂ := gridBinWeights ρ₁₂ L N_x
    let x_mid := gridBinMidpoint L N_x
    let Y_fn := fun x : ℝ × ℝ ↦ x.1 ^ 2 / (1 / 10 + w₁ * x.1 ^ 2 + w₂ * x.2 ^ 2)
    ν.real (s y) = 1 / (N_y : ℝ) ∧ IsProbDist (maxEntQuantizedDist p₁₂ Y_fn x_mid s) ∧
      (∀ i j : Fin N_x, ∑ y' : Fin N_y, maxEntQuantizedDist p₁₂ Y_fn x_mid s (y', i, j) =
        p₁₂ (i, j)) := by
  have _ := nullSingletonClass_fst_model2Measure (w₁ := w₁) (w₂ := w₂) hρ hw₁ hw₂
  exact quantized_equiprobable_aux hρ hL hNx hNy _ _ y

end MaxEntropyQuantization

section TransferEntropyAndRateODE

/-- Transfer entropy `TE(X → Y) = I(Y⁺ : X⁻ | Y⁻)` via conditional mutual information. -/
noncomputable def transferEntropyRV {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β] [MeasurableSpace γ]
    [StandardBorelSpace γ] [Nonempty γ] (X_past : Ω → α) (Y_past : Ω → β) (Y_next : Ω → γ)
    (P : Measure Ω) [IsFiniteMeasure P] : ℝ≥0∞ :=
  condMutualInfoRV Y_next X_past Y_past P
/-- Application formula for `transferEntropyRV`. -/
@[simp, grind =] theorem transferEntropyRV_apply {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ] (X_past : Ω → α) (Y_past : Ω → β)
    (Y_next : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] :
    transferEntropyRV X_past Y_past Y_next P = condMutualInfoRV Y_next X_past Y_past P := (rfl)
/-- **Section 4 & Appendix (`apx:experiments`) transfer entropy and storage PID refinement**:
`TE = U₁ + S`, `I(Y⁺ : Y⁻) = U₂ + R`, and `I(Y⁺ : (X⁻, Y⁻)) = I(Y⁺ : Y⁻) + TE(X → Y)`. -/
theorem transferEntropy_rateNetwork_eq {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace γ] [Nonempty γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X_past : Ω → α} {Y_past : Ω → β} {Y_next : Ω → γ}
    (hX : AEMeasurable X_past P) (hY : AEMeasurable Y_past P) (hYn : AEMeasurable Y_next P)
    (hfin : mutualInfo (P.map fun ω ↦ (Y_next ω, X_past ω, Y_past ω)) ≠ ∞) :
    let μ := P.map fun ω ↦ (Y_next ω, X_past ω, Y_past ω)
    (transferEntropyRV X_past Y_past Y_next P).toReal =
        (brojaUniqueInfoOne μ).toReal + brojaSynergisticInfo μ ∧
      (mutualInfoRV Y_next Y_past P).toReal =
        (brojaUniqueInfoTwo μ).toReal + brojaRedundantInfo μ ∧
      (mutualInfoRV Y_next (fun ω ↦ (X_past ω, Y_past ω)) P).toReal =
        (mutualInfoRV Y_next Y_past P).toReal +
          (transferEntropyRV X_past Y_past Y_next P).toReal := by
  intro μ
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hYn.prodMk (hX.prodMk hY))).mpr inferInstance
  have hcmi : condIndepMutualInfo μ = transferEntropyRV X_past Y_past Y_next P :=
    transferEntropyRV_apply X_past Y_past Y_next P ▸
      condIndepMutualInfo_map_eq_condMutualInfoRV hYn hX hY
  have hmi : mutualInfo (μ.map fun p : γ × α × β ↦ (p.1, p.2.2)) =
      mutualInfoRV Y_next Y_past P := by
    rw [show μ.map (fun p : γ × α × β ↦ (p.1, p.2.2)) = P.map fun ω ↦ (Y_next ω, Y_past ω) from
      Measure.ext fun s hs ↦ by
        rw [Measure.map_apply (by fun_prop) hs, Measure.map_apply_of_aemeasurable
            (hYn.prodMk (hX.prodMk hY)) (hs.preimage (by fun_prop)),
          Measure.map_apply_of_aemeasurable (hYn.prodMk hY) hs]; rfl, mutualInfoRV_def]
  have hchain := congrArg ENNReal.toReal (mutualInfo_eq_add_condIndepMutualInfo μ)
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hfin (mutualInfo_snd_le_mutualInfo μ))
    (ne_top_of_le_ne_top hfin (condIndepMutualInfo_le_mutualInfo μ)),
    hmi, hcmi, ← mutualInfoRV_def] at hchain
  exact ⟨hcmi ▸ transferEntropy_eq_unique_add_synergy μ hfin,
    hmi ▸ mutualInfo_past_eq_unique_add_redundancy μ
      (ne_top_of_le_ne_top hfin (mutualInfo_fst_le_mutualInfo μ))
      (ne_top_of_le_ne_top hfin (mutualInfo_snd_le_mutualInfo μ)), hchain⟩

/-- Upstream Rössler oscillator vector field on `ℝ³` (`results.tex`, `Fig. 3`). -/
def rosslerVectorField (α β γ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-x 1 - x 2, x 0 + α * x 1, β + x 2 * (x 0 - γ)]
/-- Definitional unfolding of `rosslerVectorField`. -/
theorem rosslerVectorField_def (α β γ : ℝ) : rosslerVectorField α β γ =
    fun x : Fin 3 → ℝ ↦ ![-x 1 - x 2, x 0 + α * x 1, β + x 2 * (x 0 - γ)] := (rfl)
/-- Application formula for `rosslerVectorField`. -/
@[simp, grind =] theorem rosslerVectorField_apply (α β γ : ℝ) (x : Fin 3 → ℝ) :
    rosslerVectorField α β γ x = ![-x 1 - x 2, x 0 + α * x 1, β + x 2 * (x 0 - γ)] := (rfl)
/-- Paper Rössler vector field with parameters `(α, β, γ) = (0.2, 0.2, 5.7)`. -/
noncomputable def paperRossler : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  rosslerVectorField (1 / 5) (1 / 5) (57 / 10)
/-- Definitional unfolding of `paperRossler`. -/
theorem paperRossler_def : paperRossler = rosslerVectorField (1 / 5) (1 / 5) (57 / 10) := (rfl)
/-- Feedforward coupling matrix `J_{YX} ∈ ℝ^{100 × 3}` with all entries `0.1`. -/
noncomputable def paperJyx : Matrix (Fin 100) (Fin 3) ℝ := Matrix.of fun _ _ ↦ 1 / 10
/-- Application formula for `paperJyx`. -/
@[simp, grind =] theorem paperJyx_apply (i : Fin 100) (j : Fin 3) : paperJyx i j = 1 / 10 := (rfl)
/-- Downstream 100-neuron rate network vector field
`dY / dt = -λ Y + 10 tanh (J_{YX} X + J_{YY} Y)`. -/
noncomputable def downstreamRateVectorField (lam : ℝ) (J_yx : Matrix (Fin 100) (Fin 3) ℝ)
    (J_yy : Matrix (Fin 100) (Fin 100) ℝ) (x : Fin 3 → ℝ) (y : Fin 100 → ℝ) : Fin 100 → ℝ :=
  fun i ↦ -lam * y i + 10 * Real.tanh (J_yx.mulVec x i + J_yy.mulVec y i)
/-- Definitional unfolding of `downstreamRateVectorField`. -/
theorem downstreamRateVectorField_def (lam : ℝ) (J_yx : Matrix (Fin 100) (Fin 3) ℝ)
    (J_yy : Matrix (Fin 100) (Fin 100) ℝ) : downstreamRateVectorField lam J_yx J_yy =
      fun x y i ↦ -lam * y i + 10 * Real.tanh (J_yx.mulVec x i + J_yy.mulVec y i) := (rfl)
/-- Application formula for `downstreamRateVectorField`. -/
@[simp, grind =] theorem downstreamRateVectorField_apply (lam : ℝ)
    (J_yx : Matrix (Fin 100) (Fin 3) ℝ) (J_yy : Matrix (Fin 100) (Fin 100) ℝ)
    (x : Fin 3 → ℝ) (y : Fin 100 → ℝ) (i : Fin 100) :
    downstreamRateVectorField lam J_yx J_yy x y i =
      -lam * y i + 10 * Real.tanh (J_yx.mulVec x i + J_yy.mulVec y i) := (rfl)
/-- Coupled 103-dimensional `(X, Y)` rate-network vector field (`results.tex`, `Fig. 3`). -/
noncomputable def rateNetworkVectorField (α β γ lam : ℝ) (J_yx : Matrix (Fin 100) (Fin 3) ℝ)
    (J_yy : Matrix (Fin 100) (Fin 100) ℝ) (z : (Fin 3 → ℝ) × (Fin 100 → ℝ)) :
    (Fin 3 → ℝ) × (Fin 100 → ℝ) :=
  (rosslerVectorField α β γ z.1, downstreamRateVectorField lam J_yx J_yy z.1 z.2)
/-- Definitional unfolding of `rateNetworkVectorField`. -/
theorem rateNetworkVectorField_def (α β γ lam : ℝ) (J_yx : Matrix (Fin 100) (Fin 3) ℝ)
    (J_yy : Matrix (Fin 100) (Fin 100) ℝ) : rateNetworkVectorField α β γ lam J_yx J_yy =
      fun z ↦ (rosslerVectorField α β γ z.1,
        downstreamRateVectorField lam J_yx J_yy z.1 z.2) := (rfl)
/-- Application formula for `rateNetworkVectorField`. -/
@[simp, grind =] theorem rateNetworkVectorField_apply (α β γ lam : ℝ)
    (J_yx : Matrix (Fin 100) (Fin 3) ℝ) (J_yy : Matrix (Fin 100) (Fin 100) ℝ)
    (z : (Fin 3 → ℝ) × (Fin 100 → ℝ)) : rateNetworkVectorField α β γ lam J_yx J_yy z =
      (rosslerVectorField α β γ z.1, downstreamRateVectorField lam J_yx J_yy z.1 z.2) := (rfl)
private lemma contDiff_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ContDiff ℝ ⊤ (fun v : Fin n → ℝ ↦ M.mulVec v i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j)
/-- `rosslerVectorField α β γ` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_rosslerVectorField (α β γ : ℝ) : ContDiff ℝ ⊤ (rosslerVectorField α β γ) := by
  have c : ∀ k : Fin 3, ContDiff ℝ ⊤ (fun x : Fin 3 → ℝ ↦ x k) :=
    fun k ↦ contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) k
  refine contDiff_pi.mpr fun i ↦ by
    fin_cases i; exacts [((c 1).neg).sub (c 2), (c 0).add (contDiff_const.mul (c 1)),
      contDiff_const.add ((c 2).mul ((c 0).sub contDiff_const))]
/-- `downstreamRateVectorField` is smooth (`ContDiff ℝ ⊤`) jointly in `(x, y)`. -/
theorem contDiff_downstreamRateVectorField (lam : ℝ) (J_yx : Matrix (Fin 100) (Fin 3) ℝ)
    (J_yy : Matrix (Fin 100) (Fin 100) ℝ) :
    ContDiff ℝ ⊤ (fun z : (Fin 3 → ℝ) × (Fin 100 → ℝ) ↦
      downstreamRateVectorField lam J_yx J_yy z.1 z.2) :=
  contDiff_pi.mpr fun i ↦
    (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 100 ↦ ℝ) i).comp contDiff_snd)).add
      (contDiff_const.mul (Real.contDiff_tanh.comp
        (((contDiff_mulVec J_yx i).comp contDiff_fst).add
          ((contDiff_mulVec J_yy i).comp contDiff_snd))))
/-- The full 103-dimensional coupled rate network vector field is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_rateNetworkVectorField (α β γ lam : ℝ) (J_yx : Matrix (Fin 100) (Fin 3) ℝ)
    (J_yy : Matrix (Fin 100) (Fin 100) ℝ) :
    ContDiff ℝ ⊤ (rateNetworkVectorField α β γ lam J_yx J_yy) :=
  rateNetworkVectorField_def .. ▸ ((contDiff_rosslerVectorField α β γ).comp contDiff_fst).prodMk
    (contDiff_downstreamRateVectorField lam J_yx J_yy)
/-- **Unidirectional Jacobian decoupling (`results.tex`)**: `Y`-derivative of `X`-drift is
zero. -/
theorem fderiv_fst_rateNetworkVectorField_eq_zero (α β γ lam : ℝ)
    (J_yx : Matrix (Fin 100) (Fin 3) ℝ) (J_yy : Matrix (Fin 100) (Fin 100) ℝ)
    (x : Fin 3 → ℝ) (y : Fin 100 → ℝ) :
    fderiv ℝ (fun y' : Fin 100 → ℝ ↦
      (rateNetworkVectorField α β γ lam J_yx J_yy (x, y')).1) y = 0 := by
  simp [rateNetworkVectorField_apply]
/-- Solution of `rateNetworkVectorField` projects to an autonomous `rosslerVectorField` ODE. -/
theorem hasDerivAt_fst_of_hasDerivAt_rateNetwork {α β γ lam : ℝ}
    {J_yx : Matrix (Fin 100) (Fin 3) ℝ} {J_yy : Matrix (Fin 100) (Fin 100) ℝ}
    {z : ℝ → (Fin 3 → ℝ) × (Fin 100 → ℝ)} {t : ℝ}
    (hz : HasDerivAt z (rateNetworkVectorField α β γ lam J_yx J_yy (z t)) t) :
    HasDerivAt (fun s ↦ (z s).1) (rosslerVectorField α β γ (z t).1) t :=
  (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 100 → ℝ)).hasFDerivAt.comp_hasDerivAt t hz
/-- `rosslerVectorField α β γ` is Lipschitz on every closed ball `Metric.closedBall 0 R`. -/
theorem lipschitzOnWith_rosslerVectorField (α β γ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, LipschitzOnWith K (rosslerVectorField α β γ) (Metric.closedBall 0 R) := by
  let k : ℝ := max 2 (max (1 + |α|) (2 * R + |γ|))
  let K : ℝ≥0 := ⟨k, le_trans (by norm_num) (le_max_left _ _)⟩
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  have hd (j : Fin 3) : |x j - y j| ≤ ‖x - y‖ := norm_le_pi_norm (x - y) j
  have hn := norm_nonneg (x - y)
  intro i; change |rosslerVectorField α β γ x i - rosslerVectorField α β γ y i| ≤ k * ‖x - y‖
  fin_cases i <;> dsimp [rosslerVectorField]
  · have h0 : |(-x 1 - x 2) - (-y 1 - y 2)| ≤ ‖x - y‖ + ‖x - y‖ := by
      rw [show (-x 1 - x 2) - (-y 1 - y 2) = -(x 1 - y 1) - (x 2 - y 2) by ring]
      exact (abs_sub _ _).trans (by rw [abs_neg]; exact add_le_add (hd 1) (hd 2))
    nlinarith [le_max_left 2 (max (1 + |α|) (2 * R + |γ|))]
  · have h1 : |(x 0 + α * x 1) - (y 0 + α * y 1)| ≤ ‖x - y‖ + |α| * ‖x - y‖ := by
      rw [show (x 0 + α * x 1) - (y 0 + α * y 1) = (x 0 - y 0) + α * (x 1 - y 1) by ring]
      exact (abs_add_le _ _).trans (by rw [abs_mul]; gcongr; exacts [hd 0, hd 1])
    nlinarith [(le_max_left (1 + |α|) (2 * R + |γ|)).trans (le_max_right 2 _)]
  · have h2 : |(β + x 2 * (x 0 - γ)) - (β + y 2 * (y 0 - γ))| ≤
        ‖x - y‖ * (R + |γ|) + R * ‖x - y‖ := by
      rw [show (β + x 2 * (x 0 - γ)) - (β + y 2 * (y 0 - γ)) =
          (x 2 - y 2) * (x 0 - γ) + y 2 * (x 0 - y 0) by ring]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]; gcongr
      exacts [hd 2, (abs_sub _ _).trans (add_le_add ((norm_le_pi_norm x 0).trans hx) le_rfl),
        (norm_le_pi_norm y 2).trans hy, hd 0]
    nlinarith [(le_max_right (1 + |α|) (2 * R + |γ|)).trans (le_max_right 2 _)]
/-- **Unidirectional ODE trajectory decoupling (`results.tex`, `Fig. 3`)**: shared `(α, β, γ)`
and `(z₁ t₀).1 = (z₂ t₀).1` imply `(z₁ t).1 = (z₂ t).1` for all `t`. -/
theorem eq_fst_of_hasDerivAt_rateNetwork {α β γ lam₁ lam₂ : ℝ}
    {J_yx₁ J_yx₂ : Matrix (Fin 100) (Fin 3) ℝ} {J_yy₁ J_yy₂ : Matrix (Fin 100) (Fin 100) ℝ}
    {z₁ z₂ : ℝ → (Fin 3 → ℝ) × (Fin 100 → ℝ)} {t₀ : ℝ}
    (hz₁ : ∀ t, HasDerivAt z₁ (rateNetworkVectorField α β γ lam₁ J_yx₁ J_yy₁ (z₁ t)) t)
    (hz₂ : ∀ t, HasDerivAt z₂ (rateNetworkVectorField α β γ lam₂ J_yx₂ J_yy₂ (z₂ t)) t)
    (heq : (z₁ t₀).1 = (z₂ t₀).1) (t : ℝ) : (z₁ t).1 = (z₂ t).1 := by
  let A : ℝ := min t₀ t - 1; let B : ℝ := max t₀ t + 1
  have ht₀ : t₀ ∈ Set.Ioo A B := ⟨by linarith [min_le_left t₀ t], by linarith [le_max_left t₀ t]⟩
  have ht : t ∈ Set.Ioo A B := ⟨by linarith [min_le_right t₀ t], by linarith [le_max_right t₀ t]⟩
  have bd {z : ℝ → (Fin 3 → ℝ) × (Fin 100 → ℝ)} {lam : ℝ} {Jy : Matrix (Fin 100) (Fin 3) ℝ}
      {Jyy : Matrix (Fin 100) (Fin 100) ℝ}
      (hz : ∀ s, HasDerivAt z (rateNetworkVectorField α β γ lam Jy Jyy (z s)) s) :
      ∃ R, ∀ s ∈ Set.Icc A B, ‖(z s).1‖ ≤ R :=
    let ⟨s, _, hs⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, ht₀.1.le, ht₀.2.le⟩
      (continuous_norm.comp (continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_fst_of_hasDerivAt_rateNetwork (hz s)).continuousAt)).continuousOn
    ⟨‖(z s).1‖, fun _ hu ↦ hs hu⟩
  obtain ⟨R₁, hR₁⟩ := bd hz₁; obtain ⟨R₂, hR₂⟩ := bd hz₂
  obtain ⟨K, hK⟩ := lipschitzOnWith_rosslerVectorField α β γ (R := max R₁ R₂)
    ((norm_nonneg (z₁ t₀).1).trans ((hR₁ t₀ ⟨ht₀.1.le, ht₀.2.le⟩).trans (le_max_left _ _)))
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ ↦ rosslerVectorField α β γ)
    (s := fun _ ↦ Metric.closedBall 0 (max R₁ R₂)) (f := fun s ↦ (z₁ s).1) (g := fun s ↦ (z₂ s).1)
    (fun _ _ ↦ hK) ht₀
    (fun s hs ↦ ⟨hasDerivAt_fst_of_hasDerivAt_rateNetwork (hz₁ s), Metric.mem_closedBall.mpr
      ((dist_zero_right _).trans_le ((hR₁ s ⟨hs.1.le, hs.2.le⟩).trans (le_max_left _ _)))⟩)
    (fun s hs ↦ ⟨hasDerivAt_fst_of_hasDerivAt_rateNetwork (hz₂ s), Metric.mem_closedBall.mpr
      ((dist_zero_right _).trans_le ((hR₂ s ⟨hs.1.le, hs.2.le⟩).trans (le_max_right _ _)))⟩)
    heq ht

end TransferEntropyAndRateODE

section CircularGMMAndRNN

/-- Means `μ_k = (cos (2π k / K), sin (2π k / K))` on the unit circle (`results.tex`,
`Fig. 4a`). -/
noncomputable def circularGmmMeans (K : ℕ) (k : Fin K) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * (k.1 : ℝ) / (K : ℝ)),
    Real.sin (2 * Real.pi * (k.1 : ℝ) / (K : ℝ))]
/-- Application formula for `circularGmmMeans`. -/
@[simp, grind =] theorem circularGmmMeans_apply (K : ℕ) (k : Fin K) :
    circularGmmMeans K k = WithLp.toLp 2 ![Real.cos (2 * Real.pi * (k.1 : ℝ) / (K : ℝ)),
      Real.sin (2 * Real.pi * (k.1 : ℝ) / (K : ℝ))] := (rfl)
/-- Every mixture mean `circularGmmMeans K k` lies on the unit circle (`‖μ_k‖ = 1`). -/
theorem norm_circularGmmMeans (K : ℕ) (k : Fin K) : ‖circularGmmMeans K k‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]; simp only [circularGmmMeans_apply, Fin.sum_univ_two, Real.norm_eq_abs,
    sq_abs]; change √(Real.cos _ ^ 2 + Real.sin _ ^ 2) = 1
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
/-- Uniform simplex weight vector `(1/K, ..., 1/K)` in `Convexity.StdSimplex ℝ≥0 (Fin K)`. -/
noncomputable def circularGmmWeights (K : ℕ) (hK : 0 < K) : Convexity.StdSimplex ℝ≥0 (Fin K) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (K : ℝ≥0)⁻¹
  nonneg _ := by simp
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hK.ne' : (K : ℝ≥0) ≠ 0)]
/-- Evaluation formula for `circularGmmWeights`. -/
@[simp, grind =] theorem circularGmmWeights_apply (K : ℕ) (hK : 0 < K) (k : Fin K) :
    (circularGmmWeights K hK).weights k = (K : ℝ≥0)⁻¹ := by simp [circularGmmWeights]
/-- Isotropic 2D covariance matrix `v • I` for the circular Gaussian Mixture Model. -/
def circularGmmCov (v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := v • (1 : Matrix (Fin 2) (Fin 2) ℝ)
/-- Definitional unfolding of `circularGmmCov`. -/
theorem circularGmmCov_def (v : ℝ) :
    circularGmmCov v = v • (1 : Matrix (Fin 2) (Fin 2) ℝ) := (rfl)
/-- Application formula for `circularGmmCov`. -/
@[simp, grind =] theorem circularGmmCov_apply (v : ℝ) (i j : Fin 2) :
    circularGmmCov v i j = if i = j then v else 0 := by
  rw [circularGmmCov_def, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; split_ifs <;> simp
/-- For `0 < v`, `circularGmmCov v` is positive definite. -/
theorem posDef_circularGmmCov {v : ℝ} (hv : 0 < v) : (circularGmmCov v).PosDef :=
  circularGmmCov_def v ▸ Matrix.PosDef.one.smul hv
/-- 2D `K`-component circular Gaussian Mixture Model (`results.tex`, `Fig. 4a`):
`∑_{k=0}^{K-1} (1/K) N(μ_k, v I)`. -/
noncomputable def circularGmmMeasure (K : ℕ) (hK : 0 < K) (v : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.Probability.multivariateGaussianMixtureMeasure (circularGmmWeights K hK)
    (circularGmmMeans K) (fun _ ↦ circularGmmCov v)
/-- Definitional unfolding of `circularGmmMeasure`. -/
theorem circularGmmMeasure_def (K : ℕ) (hK : 0 < K) (v : ℝ) :
    circularGmmMeasure K hK v = TauCeti.Probability.multivariateGaussianMixtureMeasure
      (circularGmmWeights K hK) (circularGmmMeans K) (fun _ ↦ circularGmmCov v) := (rfl)
/-- Every `circularGmmMeasure K hK v` is a probability measure. -/
scoped instance isProbabilityMeasure_circularGmmMeasure (K : ℕ) (hK : 0 < K) (v : ℝ) :
    IsProbabilityMeasure (circularGmmMeasure K hK v) :=
  circularGmmMeasure_def K hK v ▸ inferInstance
/-- Real-valued Lebesgue density of the 2D `K`-component circular GMM. -/
noncomputable def circularGmmPDFReal (K : ℕ) (hK : 0 < K) (v : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  TauCeti.Probability.multivariateGaussianMixturePDFReal (circularGmmWeights K hK)
    (circularGmmMeans K) (fun _ ↦ circularGmmCov v) x
/-- Application formula for `circularGmmPDFReal`. -/
@[simp, grind =] theorem circularGmmPDFReal_apply (K : ℕ) (hK : 0 < K) (v : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : circularGmmPDFReal K hK v x =
      TauCeti.Probability.multivariateGaussianMixturePDFReal (circularGmmWeights K hK)
        (circularGmmMeans K) (fun _ ↦ circularGmmCov v) x := (rfl)
/-- For `0 < v`, `circularGmmMeasure K hK v` has density `ofReal ∘ circularGmmPDFReal`. -/
theorem circularGmmMeasure_eq_withDensity {K : ℕ} (hK : 0 < K) {v : ℝ} (hv : 0 < v) :
    circularGmmMeasure K hK v =
      volume.withDensity (fun x ↦ ENNReal.ofReal (circularGmmPDFReal K hK v x)) := by
  rw [circularGmmMeasure_def,
    TauCeti.Probability.multivariateGaussianMixtureMeasure_eq_withDensity
      (p := circularGmmWeights K hK) (m := circularGmmMeans K) (S := fun _ ↦ circularGmmCov v)
      fun _ _ ↦ posDef_circularGmmCov hv]
  congr 1; ext x
  rw [TauCeti.Probability.multivariateGaussianMixturePDF_eq_ofReal, circularGmmPDFReal_apply]
/-- Explicit uniform-mixture sum formula for `circularGmmPDFReal` when `0 < v`. -/
theorem circularGmmPDFReal_eq_sum {K : ℕ} (hK : 0 < K) {v : ℝ} (hv : 0 < v)
    (x : EuclideanSpace ℝ (Fin 2)) :
    circularGmmPDFReal K hK v x = ∑ k : Fin K, (K : ℝ)⁻¹ *
      TauCeti.Probability.multivariateGaussianPDFReal (circularGmmMeans K k)
        (circularGmmCov v) x := by
  rw [circularGmmPDFReal_apply,
    TauCeti.Probability.multivariateGaussianMixturePDFReal_eq_sum_of_posDef
      (fun _ _ ↦ posDef_circularGmmCov hv)]; simp
/-- For `0 < v`, `circularGmmPDFReal K hK v` is strictly positive everywhere. -/
theorem circularGmmPDFReal_pos {K : ℕ} (hK : 0 < K) {v : ℝ} (hv : 0 < v)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 < circularGmmPDFReal K hK v x :=
  have hk : ∃ k : Fin K, 0 < (circularGmmWeights K hK).weights k ∧ (circularGmmCov v).PosDef :=
    ⟨⟨0, hK⟩, by simpa using inv_pos.mpr (Nat.cast_pos (α := ℝ≥0).mpr hK),
      posDef_circularGmmCov hv⟩
  TauCeti.Probability.multivariateGaussianMixturePDFReal_pos hk x
/-- For `0 < v`, `circularGmmPDFReal K hK v` integrates to `1` over `ℝ²`. -/
theorem integral_circularGmmPDFReal_eq_one {K : ℕ} (hK : 0 < K) {v : ℝ} (hv : 0 < v) :
    ∫ x : EuclideanSpace ℝ (Fin 2), circularGmmPDFReal K hK v x = 1 := by
  have hu := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ Set.univ)
    (circularGmmMeasure_eq_withDensity hK hv)
  rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
  have hnn (x) : 0 ≤ circularGmmPDFReal K hK v x := (circularGmmPDFReal_pos hK hv x).le
  have hint : Integrable (circularGmmPDFReal K hK v) volume :=
    ⟨(TauCeti.Probability.measurable_multivariateGaussianMixturePDFReal
        _ _ _).aestronglyMeasurable,
      by rw [hasFiniteIntegral_iff_norm]; simp_rw [Real.norm_of_nonneg (hnn _), ← hu]
         exact ENNReal.one_lt_top⟩
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) zero_le_one).mp <| by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn), ← hu,
      ENNReal.ofReal_one]
/-- Generalized XOR binary class label (`false` for even component index `k`, `true` for odd). -/
def circularGmmClassLabel {K : ℕ} (k : Fin K) : Bool := decide (k.1 % 2 = 1)
/-- Application formula for `circularGmmClassLabel`. -/
@[simp, grind =] theorem circularGmmClassLabel_apply {K : ℕ} (k : Fin K) :
    circularGmmClassLabel k = decide (k.1 % 2 = 1) := (rfl)
/-- Component `0` carries even class label `false`. -/
theorem circularGmmClassLabel_zero {K : ℕ} [NeZero K] :
    circularGmmClassLabel (0 : Fin K) = false := by simp

/-- Single recurrent `tanh` update on the 5 hidden neurons (`results.tex`, `Fig. 4b`). -/
noncomputable def rnnStep (W_hh : Matrix (Fin 5) (Fin 5) ℝ) (b_h : Fin 5 → ℝ)
    (h : Fin 5 → ℝ) : Fin 5 → ℝ := fun i ↦ Real.tanh (W_hh.mulVec h i + b_h i)
/-- Definitional unfolding of `rnnStep`. -/
theorem rnnStep_def (W_hh : Matrix (Fin 5) (Fin 5) ℝ) (b_h : Fin 5 → ℝ) :
    rnnStep W_hh b_h = fun h i ↦ Real.tanh (W_hh.mulVec h i + b_h i) := (rfl)
/-- Application formula for `rnnStep`. -/
@[simp, grind =] theorem rnnStep_apply (W_hh : Matrix (Fin 5) (Fin 5) ℝ) (b_h : Fin 5 → ℝ)
    (h : Fin 5 → ℝ) (i : Fin 5) :
    rnnStep W_hh b_h h i = Real.tanh (W_hh.mulVec h i + b_h i) := (rfl)
/-- Unfolded RNN hidden-state trajectory (`results.tex`, `Fig. 4b`): input `x_in` enters at
`t = 0` and is withdrawn for `t ≥ 1`, iterating `rnnStep W_hh b_h`. -/
noncomputable def rnnRollout (W_xh : Matrix (Fin 5) (Fin 2) ℝ) (W_hh : Matrix (Fin 5) (Fin 5) ℝ)
    (b_h : Fin 5 → ℝ) (x_in : Fin 2 → ℝ) : ℕ → (Fin 5 → ℝ)
  | 0 => fun i ↦ Real.tanh (W_xh.mulVec x_in i + b_h i)
  | t + 1 => rnnStep W_hh b_h (rnnRollout W_xh W_hh b_h x_in t)
/-- Base step (`t = 0`) of `rnnRollout`. -/
@[simp, grind =] theorem rnnRollout_zero (W_xh : Matrix (Fin 5) (Fin 2) ℝ)
    (W_hh : Matrix (Fin 5) (Fin 5) ℝ) (b_h : Fin 5 → ℝ) (x_in : Fin 2 → ℝ) (i : Fin 5) :
    rnnRollout W_xh W_hh b_h x_in 0 i = Real.tanh (W_xh.mulVec x_in i + b_h i) := (rfl)
/-- Recursive step (`t + 1`) of `rnnRollout`. -/
@[simp, grind =] theorem rnnRollout_succ (W_xh : Matrix (Fin 5) (Fin 2) ℝ)
    (W_hh : Matrix (Fin 5) (Fin 5) ℝ) (b_h : Fin 5 → ℝ) (x_in : Fin 2 → ℝ) (t : ℕ) :
    rnnRollout W_xh W_hh b_h x_in (t + 1) =
      rnnStep W_hh b_h (rnnRollout W_xh W_hh b_h x_in t) := (rfl)
/-- Linear scalar readout `Y = W_hy ⬝ᵥ h(10) + b_y` at reporting time `T = 10`. -/
noncomputable def rnnReadout (W_xh : Matrix (Fin 5) (Fin 2) ℝ) (W_hh : Matrix (Fin 5) (Fin 5) ℝ)
    (b_h : Fin 5 → ℝ) (W_hy : Fin 5 → ℝ) (b_y : ℝ) (x_in : Fin 2 → ℝ) : ℝ :=
  W_hy ⬝ᵥ rnnRollout W_xh W_hh b_h x_in 10 + b_y
/-- Definitional unfolding of `rnnReadout`. -/
theorem rnnReadout_def (W_xh : Matrix (Fin 5) (Fin 2) ℝ) (W_hh : Matrix (Fin 5) (Fin 5) ℝ)
    (b_h : Fin 5 → ℝ) (W_hy : Fin 5 → ℝ) (b_y : ℝ) : rnnReadout W_xh W_hh b_h W_hy b_y =
      fun x_in ↦ W_hy ⬝ᵥ rnnRollout W_xh W_hh b_h x_in 10 + b_y := (rfl)
/-- Application formula for `rnnReadout`. -/
@[simp, grind =] theorem rnnReadout_apply (W_xh : Matrix (Fin 5) (Fin 2) ℝ)
    (W_hh : Matrix (Fin 5) (Fin 5) ℝ) (b_h : Fin 5 → ℝ) (W_hy : Fin 5 → ℝ) (b_y : ℝ)
    (x_in : Fin 2 → ℝ) :
    rnnReadout W_xh W_hh b_h W_hy b_y x_in =
      W_hy ⬝ᵥ rnnRollout W_xh W_hh b_h x_in 10 + b_y := (rfl)
/-- Every RNN hidden unit activation at every step `t` lies in `(-1, 1)`. -/
theorem rnnRollout_mem_Ioo (W_xh : Matrix (Fin 5) (Fin 2) ℝ) (W_hh : Matrix (Fin 5) (Fin 5) ℝ)
    (b_h : Fin 5 → ℝ) (x_in : Fin 2 → ℝ) (t : ℕ) (i : Fin 5) :
    rnnRollout W_xh W_hh b_h x_in t i ∈ Set.Ioo (-1 : ℝ) 1 := by
  cases t <;> exact tanh_mem_Ioo _
/-- The RNN scalar readout is globally bounded by `∑ i, |W_hy i| + |b_y|`. -/
theorem abs_rnnReadout_le (W_xh : Matrix (Fin 5) (Fin 2) ℝ) (W_hh : Matrix (Fin 5) (Fin 5) ℝ)
    (b_h : Fin 5 → ℝ) (W_hy : Fin 5 → ℝ) (b_y : ℝ) (x_in : Fin 2 → ℝ) :
    |rnnReadout W_xh W_hh b_h W_hy b_y x_in| ≤ (∑ i : Fin 5, |W_hy i|) + |b_y| := by
  rw [rnnReadout_apply]; refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have h := rnnRollout_mem_Ioo W_xh W_hh b_h x_in 10 i
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨h.1.le, h.2.le⟩)
/-- `rnnStep W_hh b_h` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_rnnStep (W_hh : Matrix (Fin 5) (Fin 5) ℝ) (b_h : Fin 5 → ℝ) :
    ContDiff ℝ ⊤ (rnnStep W_hh b_h) :=
  rnnStep_def .. ▸ contDiff_pi.mpr fun i ↦
    Real.contDiff_tanh.comp ((contDiff_mulVec W_hh i).add contDiff_const)
/-- For every time step `t`, `x_in ↦ rnnRollout W_xh W_hh b_h x_in t` is `ContDiff ℝ ⊤`. -/
theorem contDiff_rnnRollout (W_xh : Matrix (Fin 5) (Fin 2) ℝ) (W_hh : Matrix (Fin 5) (Fin 5) ℝ)
    (b_h : Fin 5 → ℝ) (t : ℕ) : ContDiff ℝ ⊤ (fun x_in ↦ rnnRollout W_xh W_hh b_h x_in t) := by
  induction t with
  | zero => exact contDiff_pi.mpr fun i ↦
      Real.contDiff_tanh.comp ((contDiff_mulVec W_xh i).add contDiff_const)
  | succ _ ih => exact (contDiff_rnnStep W_hh b_h).comp ih
/-- `rnnReadout W_xh W_hh b_h W_hy b_y` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_rnnReadout (W_xh : Matrix (Fin 5) (Fin 2) ℝ) (W_hh : Matrix (Fin 5) (Fin 5) ℝ)
    (b_h : Fin 5 → ℝ) (W_hy : Fin 5 → ℝ) (b_y : ℝ) :
    ContDiff ℝ ⊤ (rnnReadout W_xh W_hh b_h W_hy b_y) :=
  rnnReadout_def .. ▸ (ContDiff.sum fun i _ ↦ contDiff_const.mul
    ((contDiff_apply ℝ (fun _ : Fin 5 ↦ ℝ) i).comp (contDiff_rnnRollout W_xh W_hh b_h 10))).add
    contDiff_const
/-- **Feedforward affine hyperplane fiber (`t = 0`)**: for `c ∈ (-1, 1)`, the level set of hidden
unit `i` at `t = 0` is an exact affine hyperplane in 2D input space. -/
theorem rnnRollout_zero_eq_iff (W_xh : Matrix (Fin 5) (Fin 2) ℝ) (W_hh : Matrix (Fin 5) (Fin 5) ℝ)
    (b_h : Fin 5 → ℝ) (x_in : Fin 2 → ℝ) (i : Fin 5) {c : ℝ} (hc : c ∈ Set.Ioo (-1 : ℝ) 1) :
    rnnRollout W_xh W_hh b_h x_in 0 i = c ↔
      (fun j ↦ W_xh i j) ⬝ᵥ x_in + b_h i = Real.artanh c := by
  rw [rnnRollout_zero]; change Real.tanh ((fun j ↦ W_xh i j) ⬝ᵥ x_in + b_h i) = c ↔ _
  exact ⟨fun h ↦ by rw [← h, Real.artanh_tanh], fun h ↦ by rw [h, Real.tanh_artanh hc]⟩
/-- For `θ ∈ (-1, 1)`, `{x_in | θ < rnnRollout ... 0 i}` is the exact open half-space
`{x_in | Real.artanh θ < row_i(W_xh) ⬝ᵥ x_in + b_h i}`. -/
theorem rnnRollout_zero_gt_iff (W_xh : Matrix (Fin 5) (Fin 2) ℝ) (W_hh : Matrix (Fin 5) (Fin 5) ℝ)
    (b_h : Fin 5 → ℝ) (x_in : Fin 2 → ℝ) (i : Fin 5) {θ : ℝ} (hθ : θ ∈ Set.Ioo (-1 : ℝ) 1) :
    θ < rnnRollout W_xh W_hh b_h x_in 0 i ↔
      Real.artanh θ < (fun j ↦ W_xh i j) ⬝ᵥ x_in + b_h i := by
  rw [rnnRollout_zero]; change θ < Real.tanh ((fun j ↦ W_xh i j) ⬝ᵥ x_in + b_h i) ↔ _
  conv_lhs => rw [← Real.tanh_artanh hθ]
  exact Real.tanh_lt_tanh_iff
private lemma convex_dotProduct_gt (v : Fin 2 → ℝ) (c : ℝ) :
    Convex ℝ {x : Fin 2 → ℝ | c < v ⬝ᵥ x} := by
  intro x hx y hy a b ha hb hab; simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; simpa using hy
  · rw [show c = a * c + b * c by rw [← add_mul, hab, one_mul]]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
      (mul_le_mul_of_nonneg_left hy.le hb)
/-- At `t = 0`, every threshold receptive field `{x_in | θ < rnnRollout W_xh W_hh b_h x_in 0 i}`
is convex (an open half-space, `univ`, or `∅`). -/
theorem convex_rnnRollout_zero_superlevel (W_xh : Matrix (Fin 5) (Fin 2) ℝ)
    (W_hh : Matrix (Fin 5) (Fin 5) ℝ) (b_h : Fin 5 → ℝ) (i : Fin 5) (θ : ℝ) :
    Convex ℝ {x_in : Fin 2 → ℝ | θ < rnnRollout W_xh W_hh b_h x_in 0 i} := by
  by_cases hhi : 1 ≤ θ
  · rw [show {x_in : Fin 2 → ℝ | θ < rnnRollout W_xh W_hh b_h x_in 0 i} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun x h ↦
        not_lt_of_ge ((rnnRollout_mem_Ioo _ _ _ x 0 i).2.le.trans hhi) h]
    exact convex_empty
  · by_cases hlo : θ ≤ -1
    · rw [show {x_in : Fin 2 → ℝ | θ < rnnRollout W_xh W_hh b_h x_in 0 i} = Set.univ from
        Set.eq_univ_iff_forall.mpr fun x ↦ hlo.trans_lt (rnnRollout_mem_Ioo _ _ _ x 0 i).1]
      exact convex_univ
    · simp_rw [rnnRollout_zero_gt_iff W_xh W_hh b_h _ i ⟨lt_of_not_ge hlo, lt_of_not_ge hhi⟩,
        ← sub_lt_iff_lt_add]
      exact convex_dotProduct_gt (fun j ↦ W_xh i j) (Real.artanh θ - b_h i)
/-- **Feedforward convexity at all steps (`results.tex`, `W_hh = 0`)**: when `W_hh = 0`,
every hidden unit receptive field `{x_in | θ < rnnRollout ... t i}` is convex for all `t`. -/
theorem convex_rnnRollout_superlevel_of_W_hh_eq_zero (W_xh : Matrix (Fin 5) (Fin 2) ℝ)
    (b_h : Fin 5 → ℝ) (t : ℕ) (i : Fin 5) (θ : ℝ) :
    Convex ℝ {x_in : Fin 2 → ℝ | θ < rnnRollout W_xh 0 b_h x_in t i} := by
  cases t with
  | zero => exact convex_rnnRollout_zero_superlevel W_xh 0 b_h i θ
  | succ k =>
    simp only [rnnRollout_succ, rnnStep_apply, Matrix.zero_mulVec, Pi.zero_apply, zero_add]
    by_cases h : θ < Real.tanh (b_h i) <;>
      [simpa [h] using convex_univ; simpa [h] using convex_empty]
/-- **Recurrent non-hyperplane / non-convex receptive field (`results.tex`, `Fig. 4`)**:
there exist `(W_xh, W_hh, b_h)` with `S = {x_in | 0 < rnnRollout W_xh W_hh b_h x_in 1 0}`
neither convex nor an affine half-space. -/
theorem exists_nonconvex_rnnRollout_superlevel :
    ∃ (W_xh : Matrix (Fin 5) (Fin 2) ℝ) (W_hh : Matrix (Fin 5) (Fin 5) ℝ) (b_h : Fin 5 → ℝ),
      let S := {x_in : Fin 2 → ℝ | 0 < rnnRollout W_xh W_hh b_h x_in 1 0}
      ¬ Convex ℝ S ∧ ¬ ∃ (v : Fin 2 → ℝ) (c : ℝ), S = {x_in : Fin 2 → ℝ | c < v ⬝ᵥ x_in} := by
  let W_xh : Matrix (Fin 5) (Fin 2) ℝ := !![0, 0; 2, 0; -2, 0; 0, 0; 0, 0]
  let W_hh : Matrix (Fin 5) (Fin 5) ℝ :=
    !![0, -1, -1, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]
  let b_h : Fin 5 → ℝ := ![1, 2, 2, 0, 0]
  refine ⟨W_xh, W_hh, b_h, ?_⟩; intro S
  have hf (x : Fin 2 → ℝ) : rnnRollout W_xh W_hh b_h x 1 0 =
      Real.tanh (1 - Real.tanh (2 * x 0 + 2) - Real.tanh (-2 * x 0 + 2)) := by
    simp [W_hh, W_xh, b_h, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two]
    ring_nf
  have htanh2 : (1 / 2 : ℝ) < Real.tanh 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      div_div_div_cancel_right₀ (by norm_num), lt_div_iff₀ (by positivity)]
    linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0),
      Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
  have hmem (z : Fin 2 → ℝ) (hz : z 0 = 2 ∨ z 0 = -2) : z ∈ S := by
    simp only [S, Set.mem_ofPred_eq, hf]; rcases hz with h | h <;> rw [h] <;> norm_num <;>
      rw [← Real.tanh_zero, Real.tanh_lt_tanh_iff] <;> linarith [(tanh_mem_Ioo 6).2]
  have hmid : ((1 / 2 : ℝ) • (![2, 0] : Fin 2 → ℝ) + (1 / 2 : ℝ) • ![-2, 0]) ∉ S := by
    rw [show (1 / 2 : ℝ) • (![2, 0] : Fin 2 → ℝ) + (1 / 2 : ℝ) • ![-2, 0] = 0 from by
      ext j; fin_cases j <;> simp]
    simpa [S, hf] using
      (Real.tanh_neg_iff.mpr (by linarith : 1 - Real.tanh 2 - Real.tanh 2 < 0)).le
  have hnc : ¬ Convex ℝ S := fun hc ↦ hmid (hc (hmem ![2, 0] (Or.inl rfl))
    (hmem ![-2, 0] (Or.inr rfl)) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨hnc, fun ⟨v, c, heq⟩ ↦ hnc (heq ▸ convex_dotProduct_gt v c)⟩

end CircularGMMAndRNN

end Papers.arxiv_2102_00218
