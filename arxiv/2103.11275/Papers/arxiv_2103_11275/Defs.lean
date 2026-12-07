module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao-Hung Hubert Tsai, Martin Q. Ma, Muqiao
   Yang, Han Zhao, Louis-Philippe Morency, Ruslan Salakhutdinov, "Self-supervised Representation
   Learning with Relative Predictive Coding", arXiv:2103.11275 (v3),
   https://arxiv.org/abs/2103.11275. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Definitions for Relative Predictive Coding

Core measure-theoretic, variational, empirical, and neural-network definitions for
*Self-supervised Representation Learning with Relative Predictive Coding* (`arXiv:2103.11275v3`).

## Main declarations

- `Papers.arxiv_2103_11275.marginalProd`: product of marginal distributions `P_X ⊗ P_Y` of a
  joint distribution `P_XY` on `𝒳 × 𝒴`.
- `Papers.arxiv_2103_11275.densityRatio`: Radon-Nikodym density ratio
  `r(x, y) = (dP_XY / d(P_X ⊗ P_Y))(x, y)`.
- `Papers.arxiv_2103_11275.relativeRatioScalar`, `Papers.arxiv_2103_11275.relativeDensityRatio`,
  `Papers.arxiv_2103_11275.inverseRelativeRatioScalar`: scalar and measure-level relative density
  ratio `r_{α,β,γ}(x, y) = (r(x, y) - α) / (β r(x, y) + γ)` and its inverse recovery map.
- `Papers.arxiv_2103_11275.rpcMixture`: mixture measure
  `P' = (β / (β + γ)) P_XY + (γ / (β + γ)) (P_X ⊗ P_Y)`.
- `Papers.arxiv_2103_11275.admissibleCritics`, `Papers.arxiv_2103_11275.rpcPopulationScore`,
  `Papers.arxiv_2103_11275.jRPC`: square-integrable critic class `L²(P_XY) ∩ L²(P_X ⊗ P_Y)`,
  population RPC functional `𝔼[Ĵ_{RPC,f}]`, and population objective `J_{RPC}(X, Y)`.
- `Papers.arxiv_2103_11275.dvScore`, `Papers.arxiv_2103_11275.jDV`,
  `Papers.arxiv_2103_11275.nwjScore`, `Papers.arxiv_2103_11275.jNWJ`,
  `Papers.arxiv_2103_11275.cpcScore`, `Papers.arxiv_2103_11275.jCPC`,
  `Papers.arxiv_2103_11275.jsScore`, `Papers.arxiv_2103_11275.jJS`,
  `Papers.arxiv_2103_11275.jWPC`: baseline contrastive representation learning objectives.
- `Papers.arxiv_2103_11275.rpcSampleMeasure`, `Papers.arxiv_2103_11275.rpcEmpiricalScore`,
  `Papers.arxiv_2103_11275.jRPCEmpirical`, `Papers.arxiv_2103_11275.rpcUniformDiscrepancy`,
  `Papers.arxiv_2103_11275.rpcApproxBias`: joint sample measure for `n` positive and `m`
  negative pairs, empirical critic score `Ĵ^{m,n}_{RPC,θ}`, empirical RPC objective
  `Ĵ^{m,n}_{RPC}`, uniform empirical discrepancy, and population approximation bias.
- `Papers.arxiv_2103_11275.IsBoundedCriticFamily`,
  `Papers.arxiv_2103_11275.IsSmoothCriticFamily`: uniform boundedness and parameter-Lipschitz
  assumptions on a parameterized critic family.
- `Papers.arxiv_2103_11275.rpcSigmoidANN`, `Papers.arxiv_2103_11275.rpcSigmoidEval`,
  `Papers.arxiv_2103_11275.rpcSigmoidBox`: canonical three-layer sigmoid `NeuralNetwork.ANN`
  architecture and compact parameter box taking concatenated Euclidean pairs `(x, y)` to `[cL, cU]`.

## Source correspondence

- `sections/2_method.tex` (``, ``, ``,
  ``), `sections/3_experiments.tex` (``),
  `sections/proofs/proof_chi_RPC.tex` (``),
  `sections/proofs/proof_prop1.tex` (``, ``,
  ``, ``, ``),
  `sections/experiment/vision.tex`, and `sections/experiment/speech.tex` in `arXiv:2103.11275v3`.

## Formalization Notes

None in definitions; see `README.md#formalization-notes` for downstream concentration and bias-rate
statements.
-/

public section

namespace Papers.arxiv_2103_11275

open MeasureTheory ProbabilityTheory InformationTheory NeuralNetwork
open scoped ENNReal NNReal

/-! ### Joint and Marginal Product Distributions and Density Ratios -/

section Distributions

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- The product of marginal distributions `P_X ⊗ P_Y = P_XY.fst.prod P_XY.snd` associated with a
joint measure `P_XY` on `𝒳 × 𝒴`, modeling negatively paired (independent) samples. -/
noncomputable def marginalProd (P_XY : Measure (𝒳 × 𝒴)) : Measure (𝒳 × 𝒴) :=
  P_XY.fst.prod P_XY.snd

lemma marginalProd_def (P_XY : Measure (𝒳 × 𝒴)) :
    marginalProd P_XY = P_XY.fst.prod P_XY.snd := by rfl

/-- When `P_XY` is a probability measure, its marginal product `marginalProd P_XY` is also a
probability measure. -/
instance instIsProbabilityMeasureMarginalProd (P_XY : Measure (𝒳 × 𝒴))
    [IsProbabilityMeasure P_XY] : IsProbabilityMeasure (marginalProd P_XY) := by
  rw [marginalProd_def]
  infer_instance

/-- When `P_XY` is a finite measure, its marginal product `marginalProd P_XY` is a finite
measure (and hence `σ`-finite). -/
instance instIsFiniteMeasureMarginalProd (P_XY : Measure (𝒳 × 𝒴))
    [IsFiniteMeasure P_XY] : IsFiniteMeasure (marginalProd P_XY) := by
  rw [marginalProd_def]
  infer_instance

/-- Real-valued Radon-Nikodym density ratio `r(x, y) = (dP_XY / d(P_X ⊗ P_Y))(x, y)` of the joint
distribution with respect to the product of marginals. -/
noncomputable def densityRatio (P_XY : Measure (𝒳 × 𝒴)) (z : 𝒳 × 𝒴) : ℝ :=
  (P_XY.rnDeriv (marginalProd P_XY) z).toReal

lemma densityRatio_def (P_XY : Measure (𝒳 × 𝒴)) :
    densityRatio P_XY = fun z ↦ (P_XY.rnDeriv (marginalProd P_XY) z).toReal := by rfl

@[simp]
lemma densityRatio_apply (P_XY : Measure (𝒳 × 𝒴)) (z : 𝒳 × 𝒴) :
    densityRatio P_XY z = (P_XY.rnDeriv (marginalProd P_XY) z).toReal := by rfl

/-- The density ratio `r(x, y)` is pointwise nonnegative. -/
lemma densityRatio_nonneg (P_XY : Measure (𝒳 × 𝒴)) (z : 𝒳 × 𝒴) :
    0 ≤ densityRatio P_XY z :=
  ENNReal.toReal_nonneg

/-- The density ratio `r` is measurable on `𝒳 × 𝒴`. -/
@[fun_prop]
lemma measurable_densityRatio (P_XY : Measure (𝒳 × 𝒴)) :
    Measurable (densityRatio P_XY) :=
  (Measure.measurable_rnDeriv P_XY (marginalProd P_XY)).ennreal_toReal

/-- Scalar relative density ratio transformation `r ↦ (r - α) / (β r + γ)`. -/
noncomputable def relativeRatioScalar (α β γ r : ℝ) : ℝ :=
  (r - α) / (β * r + γ)

lemma relativeRatioScalar_def (α β γ r : ℝ) :
    relativeRatioScalar α β γ r = (r - α) / (β * r + γ) := by rfl

/-- Inverse transformation `u ↦ (γ / β + α) / (1 - β u) - γ / β` recovering the density ratio `r`
from the optimal RPC critic value `u = r_{α,β,γ}`. -/
noncomputable def inverseRelativeRatioScalar (α β γ u : ℝ) : ℝ :=
  (γ / β + α) / (1 - β * u) - γ / β

lemma inverseRelativeRatioScalar_def (α β γ u : ℝ) :
    inverseRelativeRatioScalar α β γ u = (γ / β + α) / (1 - β * u) - γ / β := by rfl

/-- Relative density ratio `r_{α,β,γ}(x, y) = (r(x, y) - α) / (β r(x, y) + γ)` associated with
joint measure `P_XY` and relative parameters `α, β, γ`. -/
noncomputable def relativeDensityRatio (α β γ : ℝ) (P_XY : Measure (𝒳 × 𝒴)) (z : 𝒳 × 𝒴) : ℝ :=
  relativeRatioScalar α β γ (densityRatio P_XY z)

lemma relativeDensityRatio_def (α β γ : ℝ) (P_XY : Measure (𝒳 × 𝒴)) :
    relativeDensityRatio α β γ P_XY =
      fun z ↦ (densityRatio P_XY z - α) / (β * densityRatio P_XY z + γ) := by rfl

@[simp]
lemma relativeDensityRatio_apply (α β γ : ℝ) (P_XY : Measure (𝒳 × 𝒴)) (z : 𝒳 × 𝒴) :
    relativeDensityRatio α β γ P_XY z =
      (densityRatio P_XY z - α) / (β * densityRatio P_XY z + γ) := by rfl

/-- The relative density ratio `r_{α,β,γ}` is measurable on `𝒳 × 𝒴`. -/
@[fun_prop]
lemma measurable_relativeDensityRatio (α β γ : ℝ) (P_XY : Measure (𝒳 × 𝒴)) :
    Measurable (relativeDensityRatio α β γ P_XY) := by
  unfold relativeDensityRatio relativeRatioScalar
  fun_prop

/-- Mixture measure `P' = (β / (β + γ)) P_XY + (γ / (β + γ)) (P_X ⊗ P_Y)` combining positive and
negative pair distributions with weights proportional to `β` and `γ`. -/
noncomputable def rpcMixture (β γ : ℝ) (P_XY : Measure (𝒳 × 𝒴)) : Measure (𝒳 × 𝒴) :=
  ENNReal.ofReal (β / (β + γ)) • P_XY + ENNReal.ofReal (γ / (β + γ)) • marginalProd P_XY

lemma rpcMixture_def (β γ : ℝ) (P_XY : Measure (𝒳 × 𝒴)) :
    rpcMixture β γ P_XY =
      ENNReal.ofReal (β / (β + γ)) • P_XY +
        ENNReal.ofReal (γ / (β + γ)) • marginalProd P_XY := by rfl

/-- For `β > 0` and `γ > 0`, `rpcMixture β γ P_XY` is a probability measure whenever `P_XY` is a
probability measure. -/
theorem isProbabilityMeasure_rpcMixture {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (P_XY : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure P_XY] :
    IsProbabilityMeasure (rpcMixture β γ P_XY) := by
  constructor
  rw [rpcMixture_def, add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hsum : β / (β + γ) + γ / (β + γ) = 1 := by
    rw [← add_div, div_self (by positivity)]
  simp [hsum]

end Distributions

/-! ### Population RPC Objective and Baseline Contrastive Objectives -/

section PopulationObjectives

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- Admissible critic class `L²(P_XY) ∩ L²(P_X ⊗ P_Y)` on which all linear and quadratic
expectations in the RPC objective are well-defined and finite. -/
def admissibleCritics (P_XY : Measure (𝒳 × 𝒴)) : Set (𝒳 × 𝒴 → ℝ) :=
  {f | MemLp f 2 P_XY ∧ MemLp f 2 (marginalProd P_XY)}

lemma admissibleCritics_def (P_XY : Measure (𝒳 × 𝒴)) :
    admissibleCritics P_XY = {f | MemLp f 2 P_XY ∧ MemLp f 2 (marginalProd P_XY)} := by rfl

@[simp]
lemma mem_admissibleCritics_iff {P_XY : Measure (𝒳 × 𝒴)} {f : 𝒳 × 𝒴 → ℝ} :
    f ∈ admissibleCritics P_XY ↔ MemLp f 2 P_XY ∧ MemLp f 2 (marginalProd P_XY) := by rfl

/-- Population RPC score `𝔼[Ĵ_{RPC,f}]` of a critic `f : 𝒳 × 𝒴 → ℝ`:
`𝔼_{P_XY}[f] - α 𝔼_{P_X P_Y}[f] - (β / 2) 𝔼_{P_XY}[f²] - (γ / 2) 𝔼_{P_X P_Y}[f²]`. -/
noncomputable def rpcPopulationScore (α β γ : ℝ) (P_XY : Measure (𝒳 × 𝒴)) (f : 𝒳 × 𝒴 → ℝ) : ℝ :=
  (∫ z, f z ∂P_XY) - α * (∫ z, f z ∂marginalProd P_XY) -
    (β / 2) * (∫ z, f z ^ 2 ∂P_XY) - (γ / 2) * (∫ z, f z ^ 2 ∂marginalProd P_XY)

lemma rpcPopulationScore_def (α β γ : ℝ) (P_XY : Measure (𝒳 × 𝒴)) (f : 𝒳 × 𝒴 → ℝ) :
    rpcPopulationScore α β γ P_XY f =
      (∫ z, f z ∂P_XY) - α * (∫ z, f z ∂marginalProd P_XY) -
        (β / 2) * (∫ z, f z ^ 2 ∂P_XY) -
        (γ / 2) * (∫ z, f z ^ 2 ∂marginalProd P_XY) := by rfl

@[simp]
lemma rpcPopulationScore_zero (α β γ : ℝ) (P_XY : Measure (𝒳 × 𝒴)) :
    rpcPopulationScore α β γ P_XY 0 = 0 := by
  simp [rpcPopulationScore]

/-- Population Relative Predictive Coding objective `J_{RPC}(X, Y)` defined as the supremum of
`rpcPopulationScore α β γ P_XY` over `admissibleCritics P_XY`. -/
noncomputable def jRPC (α β γ : ℝ) (P_XY : Measure (𝒳 × 𝒴)) : ℝ :=
  sSup (rpcPopulationScore α β γ P_XY '' admissibleCritics P_XY)

lemma jRPC_def (α β γ : ℝ) (P_XY : Measure (𝒳 × 𝒴)) :
    jRPC α β γ P_XY = sSup (rpcPopulationScore α β γ P_XY '' admissibleCritics P_XY) := by rfl

/-- Donsker-Varadhan critic score `𝔼_{P_XY}[f] - log(𝔼_{P_X P_Y}[exp f])`. -/
noncomputable def dvScore (P_XY : Measure (𝒳 × 𝒴)) (f : 𝒳 × 𝒴 → ℝ) : ℝ :=
  (∫ z, f z ∂P_XY) - Real.log (∫ z, Real.exp (f z) ∂marginalProd P_XY)

lemma dvScore_def (P_XY : Measure (𝒳 × 𝒴)) (f : 𝒳 × 𝒴 → ℝ) :
    dvScore P_XY f =
      (∫ z, f z ∂P_XY) - Real.log (∫ z, Real.exp (f z) ∂marginalProd P_XY) := by rfl

/-- Donsker-Varadhan contrastive objective `J_{DV}(X, Y)` over critics `f` with integrable `f`
under `P_XY` and integrable `exp ∘ f` under `P_X ⊗ P_Y`. -/
noncomputable def jDV (P_XY : Measure (𝒳 × 𝒴)) : ℝ :=
  sSup (dvScore P_XY ''
    {f | Integrable f P_XY ∧ Integrable (fun z ↦ Real.exp (f z)) (marginalProd P_XY)})

lemma jDV_def (P_XY : Measure (𝒳 × 𝒴)) :
    jDV P_XY = sSup (dvScore P_XY ''
      {f | Integrable f P_XY ∧
        Integrable (fun z ↦ Real.exp (f z)) (marginalProd P_XY)}) := by rfl

/-- Nguyen-Wainwright-Jordan critic score `𝔼_{P_XY}[f] - 𝔼_{P_X P_Y}[exp(f - 1)]`. -/
noncomputable def nwjScore (P_XY : Measure (𝒳 × 𝒴)) (f : 𝒳 × 𝒴 → ℝ) : ℝ :=
  (∫ z, f z ∂P_XY) - ∫ z, Real.exp (f z - 1) ∂marginalProd P_XY

lemma nwjScore_def (P_XY : Measure (𝒳 × 𝒴)) (f : 𝒳 × 𝒴 → ℝ) :
    nwjScore P_XY f = (∫ z, f z ∂P_XY) - ∫ z, Real.exp (f z - 1) ∂marginalProd P_XY := by rfl

/-- Nguyen-Wainwright-Jordan contrastive objective `J_{NWJ}(X, Y)` over critics `f` with integrable
`f` under `P_XY` and integrable `exp(f - 1)` under `P_X ⊗ P_Y`. -/
noncomputable def jNWJ (P_XY : Measure (𝒳 × 𝒴)) : ℝ :=
  sSup (nwjScore P_XY ''
    {f | Integrable f P_XY ∧ Integrable (fun z ↦ Real.exp (f z - 1)) (marginalProd P_XY)})

lemma jNWJ_def (P_XY : Measure (𝒳 × 𝒴)) :
    jNWJ P_XY = sSup (nwjScore P_XY ''
      {f | Integrable f P_XY ∧
        Integrable (fun z ↦ Real.exp (f z - 1)) (marginalProd P_XY)}) := by rfl

/-- Jensen-Shannon f-GAN critic score
`𝔼_{P_XY}[-log(1 + exp(-f))] - 𝔼_{P_X P_Y}[log(1 + exp f)]`. -/
noncomputable def jsScore (P_XY : Measure (𝒳 × 𝒴)) (f : 𝒳 × 𝒴 → ℝ) : ℝ :=
  (∫ z, -Real.log (1 + Real.exp (-f z)) ∂P_XY) -
    ∫ z, Real.log (1 + Real.exp (f z)) ∂marginalProd P_XY

lemma jsScore_def (P_XY : Measure (𝒳 × 𝒴)) (f : 𝒳 × 𝒴 → ℝ) :
    jsScore P_XY f =
      (∫ z, -Real.log (1 + Real.exp (-f z)) ∂P_XY) -
        ∫ z, Real.log (1 + Real.exp (f z)) ∂marginalProd P_XY := by rfl

/-- Jensen-Shannon contrastive objective `J_{JS}(X, Y)` over critics for which both logistic-loss
terms are integrable. -/
noncomputable def jJS (P_XY : Measure (𝒳 × 𝒴)) : ℝ :=
  sSup (jsScore P_XY ''
    {f | Integrable (fun z ↦ Real.log (1 + Real.exp (-f z))) P_XY ∧
      Integrable (fun z ↦ Real.log (1 + Real.exp (f z))) (marginalProd P_XY)})

lemma jJS_def (P_XY : Measure (𝒳 × 𝒴)) :
    jJS P_XY = sSup (jsScore P_XY ''
      {f | Integrable (fun z ↦ Real.log (1 + Real.exp (-f z))) P_XY ∧
        Integrable (fun z ↦ Real.log (1 + Real.exp (f z))) (marginalProd P_XY)}) := by rfl

/-- Joint batch measure `(x, y₁) ~ P_XY` and `(y₂, ..., y_N) ~ P_Y^{⊗ (N - 1)}` for Contrastive
Predictive Coding with minibatch size `N = k + 1`. -/
noncomputable def cpcBatchMeasure (P_XY : Measure (𝒳 × 𝒴)) (k : ℕ) :
    Measure ((𝒳 × 𝒴) × (Fin k → 𝒴)) :=
  P_XY.prod (Measure.pi fun _ : Fin k ↦ P_XY.snd)

lemma cpcBatchMeasure_def (P_XY : Measure (𝒳 × 𝒴)) (k : ℕ) :
    cpcBatchMeasure P_XY k = P_XY.prod (Measure.pi fun _ : Fin k ↦ P_XY.snd) := by rfl

end PopulationObjectives

section CpcIntegrand

/-- Pointwise InfoNCE integrand
`log(exp f(x, y₁) / ((1 / (k + 1)) (exp f(x, y₁) + ∑_{j} exp f(x, y_j))))` for a positive pair
`(x, y₁)` and `k` negative samples `ys : Fin k → 𝒴`. -/
noncomputable def cpcIntegrand {𝒳 𝒴 : Type*} {k : ℕ} (f : 𝒳 × 𝒴 → ℝ)
    (b : (𝒳 × 𝒴) × (Fin k → 𝒴)) : ℝ :=
  Real.log (Real.exp (f b.1) /
    (((k + 1 : ℕ) : ℝ)⁻¹ * (Real.exp (f b.1) + ∑ j : Fin k, Real.exp (f (b.1.1, b.2 j)))))

lemma cpcIntegrand_def {𝒳 𝒴 : Type*} {k : ℕ} (f : 𝒳 × 𝒴 → ℝ) (b : (𝒳 × 𝒴) × (Fin k → 𝒴)) :
    cpcIntegrand f b = Real.log (Real.exp (f b.1) /
      (((k + 1 : ℕ) : ℝ)⁻¹ *
        (Real.exp (f b.1) + ∑ j : Fin k, Real.exp (f (b.1.1, b.2 j))))) := by rfl

end CpcIntegrand

section CpcObjectives

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- Contrastive Predictive Coding score of a critic `f` at minibatch size `N = k + 1`. -/
noncomputable def cpcScore (P_XY : Measure (𝒳 × 𝒴)) (k : ℕ) (f : 𝒳 × 𝒴 → ℝ) : ℝ :=
  ∫ b, cpcIntegrand f b ∂cpcBatchMeasure P_XY k

lemma cpcScore_def (P_XY : Measure (𝒳 × 𝒴)) (k : ℕ) (f : 𝒳 × 𝒴 → ℝ) :
    cpcScore P_XY k f = ∫ b, cpcIntegrand f b ∂cpcBatchMeasure P_XY k := by rfl

/-- Contrastive Predictive Coding objective `J_{CPC}(X, Y)` at minibatch size `N = k + 1` over
critics with integrable InfoNCE score. -/
noncomputable def jCPC (P_XY : Measure (𝒳 × 𝒴)) (k : ℕ) : ℝ :=
  sSup (cpcScore P_XY k '' {f | Integrable (cpcIntegrand (k := k) f) (cpcBatchMeasure P_XY k)})

lemma jCPC_def (P_XY : Measure (𝒳 × 𝒴)) (k : ℕ) :
    jCPC P_XY k = sSup (cpcScore P_XY k ''
      {f | Integrable (cpcIntegrand (k := k) f) (cpcBatchMeasure P_XY k)}) := by rfl

/-- Wasserstein Predictive Coding objective `J_{WPC}(X, Y)` at minibatch size `N = k + 1`,
restricting `J_{CPC}` to `1`-Lipschitz critics on a pseudo-metric product space `𝒳 × 𝒴`. -/
noncomputable def jWPC {𝒳' 𝒴' : Type*} [PseudoMetricSpace 𝒳'] [PseudoMetricSpace 𝒴']
    [MeasurableSpace 𝒳'] [MeasurableSpace 𝒴'] (P_XY : Measure (𝒳' × 𝒴')) (k : ℕ) : ℝ :=
  sSup (cpcScore P_XY k ''
    {f | LipschitzWith 1 f ∧ Integrable (cpcIntegrand (k := k) f) (cpcBatchMeasure P_XY k)})

lemma jWPC_def {𝒳' 𝒴' : Type*} [PseudoMetricSpace 𝒳'] [PseudoMetricSpace 𝒴']
    [MeasurableSpace 𝒳'] [MeasurableSpace 𝒴'] (P_XY : Measure (𝒳' × 𝒴')) (k : ℕ) :
    jWPC P_XY k = sSup (cpcScore P_XY k ''
      {f | LipschitzWith 1 f ∧
        Integrable (cpcIntegrand (k := k) f) (cpcBatchMeasure P_XY k)}) := by rfl

end CpcObjectives

section BatchLosses

/-- Per-pair SimCLR-style vision RPC loss `ℓ^{RPC}_{i,j}` for `2 N` augmented views (`N ≥ 2`),
given similarity matrix `s : Fin (2 * N) → Fin (2 * N) → ℝ`. -/
noncomputable def visionPairLoss (α β γ : ℝ) {N : ℕ}
    (s : Fin (2 * N) → Fin (2 * N) → ℝ) (i j : Fin (2 * N)) : ℝ :=
  -(s i j -
    (α / (2 * ((N : ℝ) - 1))) * (∑ k : Fin (2 * N), if k ≠ i then s i k else 0) -
    (β / 2) * s i j ^ 2 -
    (γ / (4 * ((N : ℝ) - 1))) * (∑ k : Fin (2 * N), if k ≠ i then s i k ^ 2 else 0))

lemma visionPairLoss_def (α β γ : ℝ) {N : ℕ}
    (s : Fin (2 * N) → Fin (2 * N) → ℝ) (i j : Fin (2 * N)) :
    visionPairLoss α β γ s i j =
      -(s i j -
        (α / (2 * ((N : ℝ) - 1))) * (∑ k : Fin (2 * N), if k ≠ i then s i k else 0) -
        (β / 2) * s i j ^ 2 -
        (γ / (4 * ((N : ℝ) - 1))) *
          (∑ k : Fin (2 * N), if k ≠ i then s i k ^ 2 else 0)) := by rfl

/-- Per-step speech RPC loss `ℓ^{RPC}_{t,k}` contrasting positive pair `(hPos, c)` against a
negative batch `negBatch : Fin m → H` using look-ahead critic `f_k : H → C → ℝ`. -/
noncomputable def speechStepLoss {H C : Type*} (α β γ : ℝ) {m : ℕ}
    (f_k : H → C → ℝ) (hPos : H) (c : C) (negBatch : Fin m → H) : ℝ :=
  -(f_k hPos c -
    (α / (m : ℝ)) * (∑ i : Fin m, f_k (negBatch i) c) -
    (β / 2) * f_k hPos c ^ 2 -
    (γ / (2 * (m : ℝ))) * (∑ i : Fin m, f_k (negBatch i) c ^ 2))

lemma speechStepLoss_def {H C : Type*} (α β γ : ℝ) {m : ℕ}
    (f_k : H → C → ℝ) (hPos : H) (c : C) (negBatch : Fin m → H) :
    speechStepLoss α β γ f_k hPos c negBatch =
      -(f_k hPos c -
        (α / (m : ℝ)) * (∑ i : Fin m, f_k (negBatch i) c) -
        (β / 2) * f_k hPos c ^ 2 -
        (γ / (2 * (m : ℝ))) * (∑ i : Fin m, f_k (negBatch i) c ^ 2)) := by rfl

end BatchLosses

/-! ### Empirical RPC Estimator and Parameterized Critic Assumptions -/

section EmpiricalFormulas

variable {𝒳 𝒴 Θ_type : Type*}

/-- Empirical RPC score `Ĵ^{m,n}_{RPC,f}` of a fixed critic `f : 𝒳 × 𝒴 → ℝ` on `n` positive
samples `posSamples` and `m` negative samples `negSamples`. -/
noncomputable def rpcEmpiricalScore (α β γ : ℝ) {n m : ℕ}
    (posSamples : Fin n → 𝒳 × 𝒴) (negSamples : Fin m → 𝒳 × 𝒴) (f : 𝒳 × 𝒴 → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * (∑ i : Fin n, f (posSamples i)) -
    (m : ℝ)⁻¹ * (∑ j : Fin m, α * f (negSamples j)) -
    (n : ℝ)⁻¹ * (∑ i : Fin n, (β / 2) * f (posSamples i) ^ 2) -
    (m : ℝ)⁻¹ * (∑ j : Fin m, (γ / 2) * f (negSamples j) ^ 2)

lemma rpcEmpiricalScore_def (α β γ : ℝ) {n m : ℕ}
    (posSamples : Fin n → 𝒳 × 𝒴) (negSamples : Fin m → 𝒳 × 𝒴) (f : 𝒳 × 𝒴 → ℝ) :
    rpcEmpiricalScore α β γ posSamples negSamples f =
      (n : ℝ)⁻¹ * (∑ i : Fin n, f (posSamples i)) -
        (m : ℝ)⁻¹ * (∑ j : Fin m, α * f (negSamples j)) -
        (n : ℝ)⁻¹ * (∑ i : Fin n, (β / 2) * f (posSamples i) ^ 2) -
        (m : ℝ)⁻¹ * (∑ j : Fin m, (γ / 2) * f (negSamples j) ^ 2) := by rfl

@[simp]
lemma rpcEmpiricalScore_zero (α β γ : ℝ) {n m : ℕ}
    (posSamples : Fin n → 𝒳 × 𝒴) (negSamples : Fin m → 𝒳 × 𝒴) :
    rpcEmpiricalScore α β γ posSamples negSamples 0 = 0 := by
  simp [rpcEmpiricalScore]

/-- Empirical RPC objective `Ĵ^{m,n}_{RPC} = sup_{θ ∈ Θ} Ĵ^{m,n}_{RPC,θ}` over a parameterized
critic family `F : Θ_type → 𝒳 × 𝒴 → ℝ` restricted to parameter domain `Θ`. -/
noncomputable def jRPCEmpirical (α β γ : ℝ) (Θ : Set Θ_type) (F : Θ_type → 𝒳 × 𝒴 → ℝ) {n m : ℕ}
    (posSamples : Fin n → 𝒳 × 𝒴) (negSamples : Fin m → 𝒳 × 𝒴) : ℝ :=
  sSup ((fun θ ↦ rpcEmpiricalScore α β γ posSamples negSamples (F θ)) '' Θ)

lemma jRPCEmpirical_def (α β γ : ℝ) (Θ : Set Θ_type) (F : Θ_type → 𝒳 × 𝒴 → ℝ) {n m : ℕ}
    (posSamples : Fin n → 𝒳 × 𝒴) (negSamples : Fin m → 𝒳 × 𝒴) :
    jRPCEmpirical α β γ Θ F posSamples negSamples =
      sSup ((fun θ ↦ rpcEmpiricalScore α β γ posSamples negSamples (F θ)) '' Θ) := by rfl

@[simp]
lemma jRPCEmpirical_empty (α β γ : ℝ) (F : Θ_type → 𝒳 × 𝒴 → ℝ) {n m : ℕ}
    (posSamples : Fin n → 𝒳 × 𝒴) (negSamples : Fin m → 𝒳 × 𝒴) :
    jRPCEmpirical α β γ ∅ F posSamples negSamples = 0 := by
  simp [jRPCEmpirical]

/-- Uniform range width `M = cU - cL` of bounded critics taking values in `[cL, cU]`. -/
def criticRange (cL cU : ℝ) : ℝ := cU - cL

lemma criticRange_def (cL cU : ℝ) : criticRange cL cU = cU - cL := by rfl

/-- Uniform magnitude bound `U = max |cU| |cL|` of bounded critics taking values in `[cL, cU]`. -/
def criticSupBound (cL cU : ℝ) : ℝ := max |cU| |cL|

lemma criticSupBound_def (cL cU : ℝ) : criticSupBound cL cU = max |cU| |cL| := by rfl

/-- Parameter-smoothness (Lipschitz) assumption on a critic family `{F θ : θ ∈ Θ}` restricted to
an input subset `S ⊆ 𝒳 × 𝒴`: `|F θ₁ z - F θ₂ z| ≤ ρ * dist θ₁ θ₂` for all `z ∈ S` and
`θ₁, θ₂ ∈ Θ`. Use `S = Set.univ` for global Lipschitz continuity on `𝒳 × 𝒴`. -/
def IsSmoothCriticFamilyOn [PseudoMetricSpace Θ_type] (S : Set (𝒳 × 𝒴)) (Θ : Set Θ_type)
    (F : Θ_type → 𝒳 × 𝒴 → ℝ) (ρ : ℝ) : Prop :=
  ∀ z ∈ S, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, |F θ₁ z - F θ₂ z| ≤ ρ * dist θ₁ θ₂

lemma isSmoothCriticFamilyOn_def [PseudoMetricSpace Θ_type] (S : Set (𝒳 × 𝒴)) (Θ : Set Θ_type)
    (F : Θ_type → 𝒳 × 𝒴 → ℝ) (ρ : ℝ) :
    IsSmoothCriticFamilyOn S Θ F ρ ↔
      ∀ z ∈ S, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, |F θ₁ z - F θ₂ z| ≤ ρ * dist θ₁ θ₂ := by rfl

@[simp]
lemma isSmoothCriticFamilyOn_iff [PseudoMetricSpace Θ_type] {S : Set (𝒳 × 𝒴)} {Θ : Set Θ_type}
    {F : Θ_type → 𝒳 × 𝒴 → ℝ} {ρ : ℝ} :
    IsSmoothCriticFamilyOn S Θ F ρ ↔
      ∀ z ∈ S, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, |F θ₁ z - F θ₂ z| ≤ ρ * dist θ₁ θ₂ := by rfl

/-- Global parameter-smoothness assumption `|F θ₁ z - F θ₂ z| ≤ ρ * dist θ₁ θ₂` across all
`z : 𝒳 × 𝒴` and `θ₁, θ₂ ∈ Θ`. -/
def IsSmoothCriticFamily [PseudoMetricSpace Θ_type] (Θ : Set Θ_type)
    (F : Θ_type → 𝒳 × 𝒴 → ℝ) (ρ : ℝ) : Prop :=
  IsSmoothCriticFamilyOn Set.univ Θ F ρ

lemma isSmoothCriticFamily_def [PseudoMetricSpace Θ_type] (Θ : Set Θ_type)
    (F : Θ_type → 𝒳 × 𝒴 → ℝ) (ρ : ℝ) :
    IsSmoothCriticFamily Θ F ρ ↔
      ∀ (z : 𝒳 × 𝒴), ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, |F θ₁ z - F θ₂ z| ≤ ρ * dist θ₁ θ₂ := by
  simp [IsSmoothCriticFamily]

@[simp]
lemma isSmoothCriticFamily_iff [PseudoMetricSpace Θ_type] {Θ : Set Θ_type}
    {F : Θ_type → 𝒳 × 𝒴 → ℝ} {ρ : ℝ} :
    IsSmoothCriticFamily Θ F ρ ↔
      ∀ (z : 𝒳 × 𝒴), ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, |F θ₁ z - F θ₂ z| ≤ ρ * dist θ₁ θ₂ :=
  isSmoothCriticFamily_def Θ F ρ

end EmpiricalFormulas

section EmpiricalMeasureAssumptions

variable {𝒳 𝒴 Θ_type : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- Joint law `P_XY^{⊗ n} ⊗ (P_X ⊗ P_Y)^{⊗ m}` of `n` i.i.d. positive pairs and `m` independent
i.i.d. negative pairs. -/
noncomputable def rpcSampleMeasure (n m : ℕ) (P_XY : Measure (𝒳 × 𝒴)) :
    Measure ((Fin n → 𝒳 × 𝒴) × (Fin m → 𝒳 × 𝒴)) :=
  (Measure.pi fun _ : Fin n ↦ P_XY).prod (Measure.pi fun _ : Fin m ↦ marginalProd P_XY)

lemma rpcSampleMeasure_def (n m : ℕ) (P_XY : Measure (𝒳 × 𝒴)) :
    rpcSampleMeasure n m P_XY =
      (Measure.pi fun _ : Fin n ↦ P_XY).prod
        (Measure.pi fun _ : Fin m ↦ marginalProd P_XY) := by rfl

/-- When `P_XY` is a probability measure, `rpcSampleMeasure n m P_XY` is a probability measure. -/
instance instIsProbabilityMeasureRpcSampleMeasure (n m : ℕ) (P_XY : Measure (𝒳 × 𝒴))
    [IsProbabilityMeasure P_XY] : IsProbabilityMeasure (rpcSampleMeasure n m P_XY) := by
  rw [rpcSampleMeasure_def]
  infer_instance

/-- Uniform boundedness assumption on a parameterized critic family `{F θ : θ ∈ Θ}`: each `F θ`
is measurable and satisfies `cL ≤ F θ z ≤ cU` for all `z : 𝒳 × 𝒴`. -/
def IsBoundedCriticFamily (Θ : Set Θ_type) (F : Θ_type → 𝒳 × 𝒴 → ℝ) (cL cU : ℝ) : Prop :=
  ∀ θ ∈ Θ, Measurable (F θ) ∧ ∀ z : 𝒳 × 𝒴, cL ≤ F θ z ∧ F θ z ≤ cU

lemma isBoundedCriticFamily_def (Θ : Set Θ_type) (F : Θ_type → 𝒳 × 𝒴 → ℝ) (cL cU : ℝ) :
    IsBoundedCriticFamily Θ F cL cU ↔
      ∀ θ ∈ Θ, Measurable (F θ) ∧ ∀ z : 𝒳 × 𝒴, cL ≤ F θ z ∧ F θ z ≤ cU := by rfl

@[simp]
lemma isBoundedCriticFamily_iff {Θ : Set Θ_type} {F : Θ_type → 𝒳 × 𝒴 → ℝ} {cL cU : ℝ} :
    IsBoundedCriticFamily Θ F cL cU ↔
      ∀ θ ∈ Θ, Measurable (F θ) ∧ ∀ z : 𝒳 × 𝒴, cL ≤ F θ z ∧ F θ z ≤ cU := by rfl

/-- Uniform empirical estimation discrepancy
`sup_{θ ∈ Θ} |Ĵ^{m,n}_{RPC,θ} - 𝔼[Ĵ_{RPC,θ}]|` over a parameter set `Θ`. -/
noncomputable def rpcUniformDiscrepancy (α β γ : ℝ) (P_XY : Measure (𝒳 × 𝒴))
    (Θ : Set Θ_type) (F : Θ_type → 𝒳 × 𝒴 → ℝ) {n m : ℕ}
    (posSamples : Fin n → 𝒳 × 𝒴) (negSamples : Fin m → 𝒳 × 𝒴) : ℝ :=
  sSup ((fun θ ↦ |rpcEmpiricalScore α β γ posSamples negSamples (F θ) -
    rpcPopulationScore α β γ P_XY (F θ)|) '' Θ)

lemma rpcUniformDiscrepancy_def (α β γ : ℝ) (P_XY : Measure (𝒳 × 𝒴))
    (Θ : Set Θ_type) (F : Θ_type → 𝒳 × 𝒴 → ℝ) {n m : ℕ}
    (posSamples : Fin n → 𝒳 × 𝒴) (negSamples : Fin m → 𝒳 × 𝒴) :
    rpcUniformDiscrepancy α β γ P_XY Θ F posSamples negSamples =
      sSup ((fun θ ↦ |rpcEmpiricalScore α β γ posSamples negSamples (F θ) -
        rpcPopulationScore α β γ P_XY (F θ)|) '' Θ) := by rfl

@[simp]
lemma rpcUniformDiscrepancy_empty (α β γ : ℝ) (P_XY : Measure (𝒳 × 𝒴))
    (F : Θ_type → 𝒳 × 𝒴 → ℝ) {n m : ℕ}
    (posSamples : Fin n → 𝒳 × 𝒴) (negSamples : Fin m → 𝒳 × 𝒴) :
    rpcUniformDiscrepancy α β γ P_XY ∅ F posSamples negSamples = 0 := by
  simp [rpcUniformDiscrepancy]

/-- Approximation bias `inf_{θ ∈ Θ} |𝔼[Ĵ_{RPC,θ}] - J_{RPC}|` of a parameterized critic family
with respect to the population RPC objective. -/
noncomputable def rpcApproxBias (α β γ : ℝ) (P_XY : Measure (𝒳 × 𝒴))
    (Θ : Set Θ_type) (F : Θ_type → 𝒳 × 𝒴 → ℝ) : ℝ :=
  sInf ((fun θ ↦ |rpcPopulationScore α β γ P_XY (F θ) - jRPC α β γ P_XY|) '' Θ)

lemma rpcApproxBias_def (α β γ : ℝ) (P_XY : Measure (𝒳 × 𝒴))
    (Θ : Set Θ_type) (F : Θ_type → 𝒳 × 𝒴 → ℝ) :
    rpcApproxBias α β γ P_XY Θ F =
      sInf ((fun θ ↦ |rpcPopulationScore α β γ P_XY (F θ) - jRPC α β γ P_XY|) '' Θ) := by rfl

end EmpiricalMeasureAssumptions

/-! ### Canonical Three-Layer Sigmoid `NeuralNetwork.ANN` Critic Family -/

section NeuralNetworkCritics

/-- Concatenation of Euclidean feature vectors `x : EuclideanSpace ℝ (Fin dx)` and
`y : EuclideanSpace ℝ (Fin dy)` into `EuclideanSpace ℝ (Fin (dx + dy))`. -/
def concatEuclid {dx dy : ℕ}
    (z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    EuclideanSpace ℝ (Fin (dx + dy)) :=
  WithLp.toLp 2 (Fin.addCases z.1.ofLp z.2.ofLp)

lemma concatEuclid_def {dx dy : ℕ}
    (z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    concatEuclid z = WithLp.toLp 2 (Fin.addCases z.1.ofLp z.2.ofLp) := by rfl

@[simp]
lemma concatEuclid_ofLp {dx dy : ℕ}
    (z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    (concatEuclid z).ofLp = Fin.addCases z.1.ofLp z.2.ofLp := by rfl

/-- Continuity of Euclidean pair concatenation `concatEuclid`. -/
@[fun_prop]
lemma continuous_concatEuclid {dx dy : ℕ} :
    Continuous (concatEuclid (dx := dx) (dy := dy)) := by
  unfold concatEuclid
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (dx + dy) ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simpa only [Fin.addCases_left, Function.comp_def] using
      (PiLp.continuous_apply 2 (fun _ : Fin dx ↦ ℝ) i).comp continuous_fst
  · simpa only [Fin.addCases_right, Function.comp_def] using
      (PiLp.continuous_apply 2 (fun _ : Fin dy ↦ ℝ) j).comp continuous_snd

/-- Parameter dimension `N * (dx + dy) + N + N + 3` of a three-layer feedforward neural network
with input dimension `dx + dy`, hidden widths `[N, 1]`, and scalar output. -/
abbrev rpcSigmoidParamDim (dx dy N : ℕ) : ℕ :=
  N * (dx + dy) + N + N + 1 + 2

/-- Canonical three-layer feedforward `NeuralNetwork.ANN` (`dims = [dx + dy, N, 1, 1]`) decoded
from a flat parameter vector `θ : Fin (rpcSigmoidParamDim dx dy N) → ℝ`. Under `Real.sigmoid`
activation, the first two affine layers compute a width-`N` single-hidden-layer network, the
second activation squashes its scalar output into `(0, 1)`, and the final `1 × 1` affine layer
scales and shifts into the target range. -/
def rpcSigmoidANN {dx dy N : ℕ} (θ : Fin (rpcSigmoidParamDim dx dy N) → ℝ) : ANN :=
  let θ12 : Fin (N * (dx + dy) + N + N + 1) → ℝ := fun i ↦ θ (Fin.castAdd 2 i)
  let θ3 : Fin 2 → ℝ := fun i ↦ θ (Fin.natAdd (N * (dx + dy) + N + N + 1) i)
  let θW1b1w2 : Fin (N * (dx + dy) + N + N) → ℝ := fun i ↦ θ12 (Fin.castAdd 1 i)
  let b₂ : ℝ := θ12 (Fin.natAdd (N * (dx + dy) + N + N) 0)
  let θW1b1 : Fin (N * (dx + dy) + N) → ℝ := fun i ↦ θW1b1w2 (Fin.castAdd N i)
  let w₂ : Fin N → ℝ := fun i ↦ θW1b1w2 (Fin.natAdd (N * (dx + dy) + N) i)
  let θW1 : Fin (N * (dx + dy)) → ℝ := fun i ↦ θW1b1 (Fin.castAdd N i)
  let b₁ : Fin N → ℝ := fun i ↦ θW1b1 (Fin.natAdd (N * (dx + dy)) i)
  let W₁ : Matrix (Fin N) (Fin (dx + dy)) ℝ :=
    Matrix.of fun r c ↦ θW1 (finProdFinEquiv (r, c))
  let L₁ : AffineLayer (dx + dy) N := ⟨W₁, b₁⟩
  let L₂ : AffineLayer N 1 := ⟨Matrix.of fun _ k ↦ w₂ k, fun _ ↦ b₂⟩
  let L₃ : AffineLayer 1 1 := ⟨Matrix.of fun _ _ ↦ θ3 0, fun _ ↦ θ3 1⟩
  ⟨dx + dy, 1, ANNChain.cons L₁ (ANNChain.cons L₂ (ANNChain.single L₃))⟩

@[simp]
lemma inDim_rpcSigmoidANN {dx dy N : ℕ} (θ : Fin (rpcSigmoidParamDim dx dy N) → ℝ) :
    (rpcSigmoidANN θ).inDim = dx + dy := by rfl

@[simp]
lemma outDim_rpcSigmoidANN {dx dy N : ℕ} (θ : Fin (rpcSigmoidParamDim dx dy N) → ℝ) :
    (rpcSigmoidANN θ).outDim = 1 := by rfl

/-- Evaluation of the three-layer `Real.sigmoid`-activated network `rpcSigmoidANN θ` on a pair
`z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)`. -/
noncomputable def rpcSigmoidEval {dx dy N : ℕ}
    (θ : Fin (rpcSigmoidParamDim dx dy N) → ℝ)
    (z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) : ℝ :=
  (rpcSigmoidANN θ).realizeEuclidScalar Real.sigmoid
    (inDim_rpcSigmoidANN θ) (outDim_rpcSigmoidANN θ) (concatEuclid z)

lemma rpcSigmoidEval_def {dx dy N : ℕ}
    (θ : Fin (rpcSigmoidParamDim dx dy N) → ℝ)
    (z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    rpcSigmoidEval θ z =
      (rpcSigmoidANN θ).realizeEuclidScalar Real.sigmoid
        (inDim_rpcSigmoidANN θ) (outDim_rpcSigmoidANN θ) (concatEuclid z) := by rfl

/-- Explicit algebraic formula for `rpcSigmoidEval θ z` in terms of the flat parameter vector `θ`.
-/
theorem rpcSigmoidEval_eq {dx dy N : ℕ}
    (θ : Fin (rpcSigmoidParamDim dx dy N) → ℝ)
    (z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    rpcSigmoidEval θ z =
      θ (Fin.natAdd (N * (dx + dy) + N + N + 1) 0) *
        Real.sigmoid
          ((∑ k : Fin N,
              θ (Fin.castAdd 2 (Fin.castAdd 1 (Fin.natAdd (N * (dx + dy) + N) k))) *
                Real.sigmoid
                  ((∑ j : Fin (dx + dy),
                      θ (Fin.castAdd 2 (Fin.castAdd 1 (Fin.castAdd N
                        (Fin.castAdd N (finProdFinEquiv (k, j)))))) *
                        (concatEuclid z).ofLp j) +
                    θ (Fin.castAdd 2 (Fin.castAdd 1 (Fin.castAdd N
                      (Fin.natAdd (N * (dx + dy)) k)))))) +
            θ (Fin.castAdd 2 (Fin.natAdd (N * (dx + dy) + N + N) 0))) +
      θ (Fin.natAdd (N * (dx + dy) + N + N + 1) 1) := by
  unfold rpcSigmoidEval
  have hin : inDim_rpcSigmoidANN θ = (rfl : (rpcSigmoidANN θ).inDim = dx + dy) :=
    Subsingleton.elim _ _
  have hout : outDim_rpcSigmoidANN θ = (rfl : (rpcSigmoidANN θ).outDim = 1) :=
    Subsingleton.elim _ _
  rw [hin, hout]
  unfold rpcSigmoidANN
  simp [ANN.realizeEuclidScalar_apply, Matrix.mulVec, dotProduct]

/-- Encoding of explicit single-hidden-layer parameters `(W₁, b₁, w₂, b₂)` together with output
affine scale `sOut` and shift `bOut` into a flat parameter vector in
`Fin (rpcSigmoidParamDim dx dy N) → ℝ`. -/
noncomputable def packRpcSigmoidParams {dx dy N : ℕ}
    (W₁ : Matrix (Fin N) (Fin (dx + dy)) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ sOut bOut : ℝ) :
    Fin (rpcSigmoidParamDim dx dy N) → ℝ :=
  Fin.addCases
    (Fin.addCases
      (Fin.addCases
        (Fin.addCases
          (fun idx : Fin (N * (dx + dy)) ↦
            let rc := finProdFinEquiv.symm idx
            W₁ rc.1 rc.2)
          b₁)
        w₂)
      (fun _ : Fin 1 ↦ b₂))
    ![sOut, bOut]

/-- Evaluating `rpcSigmoidEval` on packed parameters `(W₁, b₁, w₂, b₂, sOut, bOut)` produces
`sOut * Real.sigmoid ((ANN.singleHiddenLayer W₁ b₁ w₂ b₂)(concatEuclid z)) + bOut`. -/
theorem rpcSigmoidEval_packRpcSigmoidParams {dx dy N : ℕ}
    (W₁ : Matrix (Fin N) (Fin (dx + dy)) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ sOut bOut : ℝ)
    (z : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :
    rpcSigmoidEval (packRpcSigmoidParams W₁ b₁ w₂ b₂ sOut bOut) z =
      sOut * Real.sigmoid
        ((ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar
          Real.sigmoid rfl rfl (concatEuclid z)) + bOut := by
  rw [rpcSigmoidEval_eq, ANN.realizeEuclidScalar_singleHiddenLayer]
  simp only [packRpcSigmoidParams, Fin.addCases_left, Fin.addCases_right,
    Equiv.symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec, dotProduct]

/-- Compact hyperrectangle `Θ ⊆ ℝ^d` of three-layer sigmoid network parameters whose hidden weights
and biases are bounded by `B` in magnitude and whose output layer fixes scale `cU - cL` and shift
`cL`, guaranteeing outputs in `[cL, cU]` everywhere on `ℝ^{dx} × ℝ^{dy}`. -/
def rpcSigmoidBox (dx dy N : ℕ) (B cL cU : ℝ) :
    Set (Fin (rpcSigmoidParamDim dx dy N) → ℝ) :=
  Set.pi Set.univ (Fin.addCases
    (fun _ : Fin (N * (dx + dy) + N + N + 1) ↦ Set.Icc (-B) B)
    ![Set.Icc (cU - cL) (cU - cL), Set.Icc cL cL])

lemma rpcSigmoidBox_def (dx dy N : ℕ) (B cL cU : ℝ) :
    rpcSigmoidBox dx dy N B cL cU =
      Set.pi Set.univ (Fin.addCases
        (fun _ : Fin (N * (dx + dy) + N + N + 1) ↦ Set.Icc (-B) B)
        ![Set.Icc (cU - cL) (cU - cL), Set.Icc cL cL]) := by rfl

/-- Compactness of the parameter hyperrectangle `rpcSigmoidBox dx dy N B cL cU`. -/
theorem isCompact_rpcSigmoidBox (dx dy N : ℕ) (B cL cU : ℝ) :
    IsCompact (rpcSigmoidBox dx dy N B cL cU) := by
  rw [rpcSigmoidBox_def]
  refine isCompact_univ_pi fun k ↦ Fin.addCases (fun _ ↦ ?_) (fun i ↦ ?_) k
  · simpa only [Fin.addCases_left] using isCompact_Icc
  · fin_cases i <;>
      simpa only [Fin.addCases_right, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one] using isCompact_Icc

end NeuralNetworkCritics

end Papers.arxiv_2103_11275
