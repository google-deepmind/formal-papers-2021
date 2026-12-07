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

public import «Papers».arxiv_2104_06542.PWZComposition
public import «Papers».arxiv_2104_06542.CameronMartinTranslation

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# First Variation, Translation Formula, and Integration by Parts for Gaussian Paths

This module formalizes Section 3 (`main.tex`, lines 496--663) of Jae Gil Choi, *Cameron--Storvick
theorem associated with Gaussian paths on function space* (`arXiv:2104.06542v2`):

* The first variation `δ_{k₁, k₂} F(x | w)` (Definition 3.1, `\eqref{eq:1st}`) and its classical
  specialization `δ_{b, b} F(x | w) = δ F(x | w)` (Remark 3.2, `\label{re:2020oct}`).
* The `\mathcal{Z}_k`-function space integral `E_x[F(\mathcal{Z}_k(x, ·))]` and equivalence of
  Bochner integrals over the Borel probability space `gbmpMeasure` and its completion
  `gbmpCompleteMeasure`.
* The Hadamard shift identities relating `\mathcal{Z}_{k₁}(x) + α \mathcal{Z}_{k₂}(θ ⊙ k₁)` to
  `\mathcal{Z}_{k₁}(x + α (θ ⊙ k₂))`.
* Theorem 3.3 (`\label{lemma:translation-Z}`, `\eqref{eq:tt001-v2}`): unconditional `ℝ≥0∞`
  Lebesgue translation identity, exact integrability equivalence, repaired Bochner translation
  theorems (`translation_Z`, `translation_Z_of_integrable_mul`), and explicit counterexample
  (`wienerUnitParams`) showing that `\mu`-integrability of `F(\mathcal{Z}_{k₁}(x, ·))` alone
  does not suffice for Bochner or signed extended-real integrability after translation.
* Theorem 3.4 (`\label{byparts-step1}`, `\eqref{eq:byparts-step1-show}`): integration by parts
  for functionals in Gaussian paths, proved under standard Lean axioms by orthogonal
  disintegration `(Y, X)` and a one-dimensional Gaussian first-moment bound via FTC.

## Source correspondence

* `main.tex` (`arXiv:2104.06542v2`), Section 3 (lines 496--663):
  Definition 3.1 (`\eqref{eq:1st}`), Remark 3.2 (`\label{re:2020oct}`), Theorem 3.3
  (`\label{lemma:translation-Z}`, `\eqref{eq:tt001-v2}`), and Theorem 3.4 (`\label{byparts-step1}`,
  `\eqref{eq:byparts-step1-show}`).

* Note on Theorem 3.3 (`\label{lemma:translation-Z}`): `main.tex` (lines 583--600) assumes only
  that `F(\mathcal{Z}_{k₁}(x, ·))` is `\mu`-integrable, omitting integrability of the translated
  or exponentially weighted integrand. `translation_Z_erratum_counterexample` constructs both a
  nonnegative `F₀` and a signed `F₁` on `wienerUnitParams` showing this omission fails even for
  extended-real integration (`+∞ - ∞`). `translation_Z` repairs Theorem 3.3 under the sharp
  integrability hypothesis.
-/

public section

namespace Papers.arxiv_2104_06542

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace GBMPParams

variable (P : GBMPParams)

/-! ### 1. First variation (Definition 3.1 and Remark 3.2) -/

/-- Directional Gâteaux first variation predicate `HasDerivAt (fun α ↦ F (y + α • v)) δv 0` on
`C_{a,b}[0, T]` (Remark 3.2, `main.tex` lines 543--549). -/
def HasDirectionalFirstVariation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : PathSpace P → E) (y v : PathSpace P) (δv : E) : Prop :=
  HasDerivAt (fun α : ℝ ↦ F (y + α • v)) δv 0

theorem hasDirectionalFirstVariation_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : PathSpace P → E) (y v : PathSpace P) (δv : E) :
    P.HasDirectionalFirstVariation F y v δv = HasDerivAt (fun α : ℝ ↦ F (y + α • v)) δv 0 := by
  rfl

@[simp, grind =]
theorem hasDirectionalFirstVariation_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : PathSpace P → E) (y v : PathSpace P) (δv : E) :
    P.HasDirectionalFirstVariation F y v δv ↔ HasDerivAt (fun α : ℝ ↦ F (y + α • v)) δv 0 := by
  rfl

/-- Directional Gâteaux first variation `δ F(y | v) = ∂/∂α|_{α=0} F(y + α v)`. -/
noncomputable def directionalFirstVariation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : PathSpace P → E) (y v : PathSpace P) : E :=
  deriv (fun α : ℝ ↦ F (y + α • v)) 0

theorem directionalFirstVariation_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : PathSpace P → E) (y v : PathSpace P) :
    P.directionalFirstVariation F y v = deriv (fun α : ℝ ↦ F (y + α • v)) 0 := by
  rfl

theorem directionalFirstVariation_eq_of_hasDirectionalFirstVariation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : PathSpace P → E} {y v : PathSpace P} {δv : E}
    (h : P.HasDirectionalFirstVariation F y v δv) :
    P.directionalFirstVariation F y v = δv :=
  h.deriv

/-- First variation existence predicate along Gaussian paths
`δ F(\mathcal{Z}_{k₁}(x, ·) | \mathcal{Z}_{k₂}(w, ·)) = δv` (Definition 3.1, `\eqref{eq:1st}`,
`main.tex` lines 522--535). -/
def HasFirstVariation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : PathSpace P → E) (k₁ k₂ : P.CameronMartinStar) (x w : PathSpace P) (δv : E) : Prop :=
  P.HasDirectionalFirstVariation F (P.gaussianPath k₁ x) (P.gaussianPath k₂ w) δv

theorem hasFirstVariation_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : PathSpace P → E) (k₁ k₂ : P.CameronMartinStar) (x w : PathSpace P) (δv : E) :
    P.HasFirstVariation F k₁ k₂ x w δv =
      P.HasDirectionalFirstVariation F (P.gaussianPath k₁ x) (P.gaussianPath k₂ w) δv := by
  rfl

@[simp, grind =]
theorem hasFirstVariation_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : PathSpace P → E) (k₁ k₂ : P.CameronMartinStar) (x w : PathSpace P) (δv : E) :
    P.HasFirstVariation F k₁ k₂ x w δv ↔
      HasDerivAt (fun α : ℝ ↦ F (P.gaussianPath k₁ x + α • P.gaussianPath k₂ w)) δv 0 := by
  rfl

/-- First variation `δ_{k₁, k₂} F(x | w) = δ F(\mathcal{Z}_{k₁}(x, ·) | \mathcal{Z}_{k₂}(w, ·))`
(Definition 3.1, `\eqref{eq:1st}`, `main.tex` lines 527--532). -/
noncomputable def firstVariation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : PathSpace P → E) (k₁ k₂ : P.CameronMartinStar) (x w : PathSpace P) : E :=
  P.directionalFirstVariation F (P.gaussianPath k₁ x) (P.gaussianPath k₂ w)

theorem firstVariation_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : PathSpace P → E) (k₁ k₂ : P.CameronMartinStar) (x w : PathSpace P) :
    P.firstVariation F k₁ k₂ x w =
      P.directionalFirstVariation F (P.gaussianPath k₁ x) (P.gaussianPath k₂ w) := by
  rfl

theorem firstVariation_eq_of_hasFirstVariation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : PathSpace P → E} {k₁ k₂ : P.CameronMartinStar} {x w : PathSpace P} {δv : E}
    (h : P.HasFirstVariation F k₁ k₂ x w δv) :
    P.firstVariation F k₁ k₂ x w = δv :=
  h.deriv

theorem hasFirstVariation_varStar_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : PathSpace P → E) (x w : PathSpace P) (δv : E) :
    P.HasFirstVariation F (CameronMartinStar.varStar P) (CameronMartinStar.varStar P) x w δv ↔
      P.HasDirectionalFirstVariation F x w δv := by
  simp

/-- Remark 3.2 (`\label{re:2020oct}`, `main.tex` lines 543--549): setting `k₁ = k₂ = b` reduces
`δ_{b, b} F(x | w)` to the classical directional first variation `δ F(x | w)`. -/
theorem firstVariation_varStar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : PathSpace P → E) (x w : PathSpace P) :
    P.firstVariation F (CameronMartinStar.varStar P) (CameronMartinStar.varStar P) x w =
      P.directionalFirstVariation F x w := by
  rw [firstVariation_def, P.gaussianPath_varStar, P.gaussianPath_varStar]

/-! ### 2. `\mathcal{Z}_k`-function space integral and completion equivalence -/

/-- The `\mathcal{Z}_k`-function space integral
`E_x[F(\mathcal{Z}_k(x, ·))] = ∫_{C_{a,b}[0, T]} F(\mathcal{Z}_k(x, ·)) dμ(x)`
(`main.tex` lines 554--565). -/
noncomputable def pathExpectation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : P.CameronMartinStar) (F : PathSpace P → E) : E :=
  ∫ x, F (P.gaussianPath k x) ∂P.gbmpMeasure

theorem pathExpectation_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : P.CameronMartinStar) (F : PathSpace P → E) :
    P.pathExpectation k F = ∫ x, F (P.gaussianPath k x) ∂P.gbmpMeasure := by
  rfl

theorem pathExpectation_varStar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : PathSpace P → E) :
    P.pathExpectation (CameronMartinStar.varStar P) F = ∫ x, F x ∂P.gbmpMeasure := by
  simp [pathExpectation_def]

/-- For second countable Borel Banach codomains, `\mathcal{W}(C_{a,b}[0, T])`-measurability
(`NullMeasurable` w.r.t. `gbmpMeasure`) coincides with `AEStronglyMeasurable`. -/
theorem nullMeasurable_iff_aestronglyMeasurable {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (g : PathSpace P → E) :
    NullMeasurable g P.gbmpMeasure ↔ AEStronglyMeasurable g P.gbmpMeasure :=
  ⟨fun hg ↦ aestronglyMeasurable_iff_nullMeasurable_separable.mpr
    ⟨hg, univ, TopologicalSpace.isSeparable_univ_iff.mpr inferInstance,
      Filter.Eventually.of_forall fun _ ↦ mem_univ _⟩,
    fun hg ↦ hg.aemeasurable.nullMeasurable⟩

/-- Bochner integrals over the completion `(C_{a,b}[0, T], \mathcal{W}(C_{a,b}[0, T]), μ)`
(`gbmpCompleteMeasure`) agree with Bochner integrals over the Borel measure `gbmpMeasure`. -/
theorem integral_nullMeasurable_completion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : PathSpace P → E) :
    ∫ x : NullMeasurableSpace (PathSpace P) P.gbmpMeasure, g x ∂P.gbmpCompleteMeasure =
      ∫ x, g x ∂P.gbmpMeasure := by
  let idNM : NullMeasurableSpace (PathSpace P) P.gbmpMeasure → PathSpace P := id
  have hid_meas : Measurable idNM := fun _ hs ↦
    (hs.nullMeasurableSet : NullMeasurableSet _ P.gbmpMeasure)
  have hmap : P.gbmpCompleteMeasure.map idNM = P.gbmpMeasure := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hid_meas hs, gbmpCompleteMeasure_def]
    exact Measure.completion_apply P.gbmpMeasure (idNM ⁻¹' s)
  change ∫ x, g (idNM x) ∂P.gbmpCompleteMeasure = ∫ x, g x ∂P.gbmpMeasure
  by_cases hg : AEStronglyMeasurable g P.gbmpMeasure
  · have hg_map : AEStronglyMeasurable g (P.gbmpCompleteMeasure.map idNM) := by rwa [hmap]
    rw [← integral_map hid_meas.aemeasurable hg_map, hmap]
  · have hnot : ¬ AEStronglyMeasurable (fun x ↦ g (idNM x)) P.gbmpCompleteMeasure := by
      rintro ⟨g', hg'_sm, hgg'⟩
      borelize E
      let g₀ : PathSpace P → E := fun x ↦ g' x
      have hnull_g₀ : NullMeasurable g₀ P.gbmpMeasure := fun s hs ↦
        (hg'_sm.measurable hs : NullMeasurableSet (g₀ ⁻¹' s) P.gbmpMeasure)
      have hgg'_m : g =ᵐ[P.gbmpMeasure] g₀ := by
        rw [gbmpCompleteMeasure_def, Measure.ae_completion] at hgg'
        exact hgg'
      refine hg (aestronglyMeasurable_iff_nullMeasurable_separable.mpr
        ⟨hnull_g₀.congr hgg'_m.symm, range g₀, hg'_sm.isSeparable_range, ?_⟩)
      filter_upwards [hgg'_m] with x hx
      exact ⟨x, hx.symm⟩
    rw [integral_non_aestronglyMeasurable hnot, integral_non_aestronglyMeasurable hg]

/-! ### 3. Hadamard shift identities -/

/-- Symmetry of iterated Gaussian paths on Hadamard products:
`\mathcal{Z}_{k₂}(θ ⊙ k₁, ·) = \mathcal{Z}_{k₁}(θ ⊙ k₂, ·)`. -/
theorem gaussianPath_hadamardProd_comm (k₁ k₂ : P.CameronMartinStar)
    (θ : P.CameronMartinSpace) :
    P.gaussianPath k₂ (P.hadamardProd θ k₁).toPath =
      P.gaussianPath k₁ (P.hadamardProd θ k₂).toPath := by
  rw [P.gaussianPath_toPath, P.gaussianPath_toPath, P.hadamardProd_starMul,
    P.hadamardProd_starMul,
    show P.starMul k₁ k₂ = P.starMul k₂ k₁ from
      CameronMartinStar.ext (funext fun t ↦ by rw [P.dk_starMul, P.dk_starMul, mul_comm])]

/-- Shift absorption along Hadamard products:
`\mathcal{Z}_{k₁}(x, ·) + α \mathcal{Z}_{k₂}(θ ⊙ k₁, ·) = \mathcal{Z}_{k₁}(x + α(θ ⊙ k₂), ·)`. -/
theorem gaussianPath_add_hadamardProd (k₁ k₂ : P.CameronMartinStar)
    (θ : P.CameronMartinSpace) (x : PathSpace P) (α : ℝ) :
    P.gaussianPath k₁ x + α • P.gaussianPath k₂ (P.hadamardProd θ k₁).toPath =
      P.gaussianPath k₁ (x + (α • P.hadamardProd θ k₂).toPath) := by
  rw [P.gaussianPath_hadamardProd_comm k₁ k₂ θ, ← P.gaussianPath_smul_path k₁ α _,
    ← P.gaussianPath_add_path, CameronMartinSpace.toPath_smul]

/-- Characterization of the first variation `HasFirstVariation F k₁ k₂ x (θ ⊙ k₁)` as the
derivative at `α = 0` of `α ↦ F(\mathcal{Z}_{k₁}(x + α (θ ⊙ k₂)))`. -/
theorem hasFirstVariation_shift_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : PathSpace P → E) (k₁ k₂ : P.CameronMartinStar) (θ : P.CameronMartinSpace)
    (x : PathSpace P) (δv : E) :
    P.HasFirstVariation F k₁ k₂ x (P.hadamardProd θ k₁).toPath δv ↔
      HasDerivAt (fun α : ℝ ↦
        F (P.gaussianPath k₁ (x + α • (P.hadamardProd θ k₂).toPath))) δv 0 := by
  rw [hasFirstVariation_iff]
  simp_rw [P.gaussianPath_add_hadamardProd k₁ k₂ θ x _, CameronMartinSpace.toPath_smul]

theorem firstVariation_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : PathSpace P → E) (k₁ k₂ : P.CameronMartinStar) (θ : P.CameronMartinSpace)
    (x : PathSpace P) :
    P.firstVariation F k₁ k₂ x (P.hadamardProd θ k₁).toPath =
      deriv (fun α : ℝ ↦
        F (P.gaussianPath k₁ (x + α • (P.hadamardProd θ k₂).toPath))) 0 := by
  rw [firstVariation_def, directionalFirstVariation_def]
  simp_rw [P.gaussianPath_add_hadamardProd k₁ k₂ θ x _, CameronMartinSpace.toPath_smul]

/-! ### 4. Translation theorem for `\mathcal{Z}_{k₁}`-function space integrals (Theorem 3.3) -/

private lemma gaussianPath_add_hadamardProd_one (k₁ k₂ : P.SuppStar) (θ : P.CameronMartinSpace)
    (x : PathSpace P) :
    P.gaussianPath k₁.toCameronMartinStar x +
      P.gaussianPath k₂.toCameronMartinStar (P.hadamardProd θ k₁.toCameronMartinStar).toPath =
      P.gaussianPath k₁.toCameronMartinStar
        (x + (P.hadamardProd θ k₂.toCameronMartinStar).toPath) := by
  simpa only [one_smul] using
    P.gaussianPath_add_hadamardProd k₁.toCameronMartinStar k₂.toCameronMartinStar θ x 1

/-- Unconditional `ℝ≥0∞` Lebesgue integral form of Theorem 3.3 (`\label{lemma:translation-Z}`,
`\eqref{eq:tt001-v2}`, `main.tex` lines 583--600). -/
theorem translation_Z_lintegral (k₁ k₂ : P.SuppStar) (θ : P.CameronMartinSpace)
    (F : PathSpace P → ℝ≥0∞) :
    ∫⁻ x, F (P.gaussianPath k₁.toCameronMartinStar x +
        P.gaussianPath k₂.toCameronMartinStar
          (P.hadamardProd θ k₁.toCameronMartinStar).toPath) ∂P.gbmpMeasure =
      ENNReal.ofReal (Real.exp
          (-P.cameronMartinNormSq (P.hadamardProd θ k₂.toCameronMartinStar) / 2 -
            P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
              (CameronMartinSpace.driftElem P))) *
        ∫⁻ x, ENNReal.ofReal
            (Real.exp (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x))) *
          F (P.gaussianPath k₁.toCameronMartinStar x) ∂P.gbmpMeasure := by
  simp_rw [P.gaussianPath_add_hadamardProd_one k₁ k₂ θ]
  rw [P.lintegral_add_toPath_gbmpMeasure (P.hadamardProd θ k₂.toCameronMartinStar)
    (fun y ↦ F (P.gaussianPath k₁.toCameronMartinStar y))]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [P.pwzIntegral_gaussianPath_ae θ k₂.toCameronMartinStar] with x hx
  rw [hx]

/-- Exact integrability equivalence for Theorem 3.3 (`\label{lemma:translation-Z}`,
`main.tex` lines 583--600). -/
theorem translation_Z_integrable_iff (k₁ k₂ : P.SuppStar) (θ : P.CameronMartinSpace)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : PathSpace P → E) :
    Integrable (fun x ↦ F (P.gaussianPath k₁.toCameronMartinStar x +
        P.gaussianPath k₂.toCameronMartinStar
          (P.hadamardProd θ k₁.toCameronMartinStar).toPath)) P.gbmpMeasure ↔
      Integrable (fun x ↦
        Real.exp (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x)) •
          F (P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure := by
  simp_rw [P.gaussianPath_add_hadamardProd_one k₁ k₂ θ]
  rw [P.integrable_add_toPath_iff (P.hadamardProd θ k₂.toCameronMartinStar)
    (fun y ↦ F (P.gaussianPath k₁.toCameronMartinStar y))]
  refine integrable_congr ?_
  filter_upwards [P.pwzIntegral_gaussianPath_ae θ k₂.toCameronMartinStar] with x hx
  rw [hx]

/-- Repaired Theorem 3.3 (`\label{lemma:translation-Z}`, `\eqref{eq:tt001-v2}`, `main.tex` lines
583--600) assuming `gbmpMeasure`-integrability of the translated functional. -/
theorem translation_Z (k₁ k₂ : P.SuppStar) (θ : P.CameronMartinSpace)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : PathSpace P → E)
    (hF_int : Integrable (fun x ↦ F (P.gaussianPath k₁.toCameronMartinStar x +
      P.gaussianPath k₂.toCameronMartinStar
        (P.hadamardProd θ k₁.toCameronMartinStar).toPath)) P.gbmpMeasure) :
    Integrable (fun x ↦
      Real.exp (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x)) •
        F (P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure ∧
    ∫ x, F (P.gaussianPath k₁.toCameronMartinStar x +
        P.gaussianPath k₂.toCameronMartinStar
          (P.hadamardProd θ k₁.toCameronMartinStar).toPath) ∂P.gbmpMeasure =
      Real.exp
          (-P.cameronMartinNormSq (P.hadamardProd θ k₂.toCameronMartinStar) / 2 -
            P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
              (CameronMartinSpace.driftElem P)) •
        ∫ x, Real.exp (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x)) •
          F (P.gaussianPath k₁.toCameronMartinStar x) ∂P.gbmpMeasure := by
  refine ⟨(P.translation_Z_integrable_iff k₁ k₂ θ F).mp hF_int, ?_⟩
  simp_rw [P.gaussianPath_add_hadamardProd_one k₁ k₂ θ]
  rw [P.integral_add_toPath_gbmpMeasure (P.hadamardProd θ k₂.toCameronMartinStar)
    (fun y ↦ F (P.gaussianPath k₁.toCameronMartinStar y))]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [P.pwzIntegral_gaussianPath_ae θ k₂.toCameronMartinStar] with x hx
  rw [hx]

/-- Equivalent form of Theorem 3.3 (`translation_Z`) assuming `gbmpMeasure`-integrability of the
exponentially weighted right-hand side. -/
theorem translation_Z_of_integrable_mul (k₁ k₂ : P.SuppStar) (θ : P.CameronMartinSpace)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : PathSpace P → E)
    (hF_int : Integrable (fun x ↦
      Real.exp (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x)) •
        F (P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure) :
    Integrable (fun x ↦ F (P.gaussianPath k₁.toCameronMartinStar x +
      P.gaussianPath k₂.toCameronMartinStar
        (P.hadamardProd θ k₁.toCameronMartinStar).toPath)) P.gbmpMeasure ∧
    ∫ x, F (P.gaussianPath k₁.toCameronMartinStar x +
        P.gaussianPath k₂.toCameronMartinStar
          (P.hadamardProd θ k₁.toCameronMartinStar).toPath) ∂P.gbmpMeasure =
      Real.exp
          (-P.cameronMartinNormSq (P.hadamardProd θ k₂.toCameronMartinStar) / 2 -
            P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
              (CameronMartinSpace.driftElem P)) •
        ∫ x, Real.exp (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x)) •
          F (P.gaussianPath k₁.toCameronMartinStar x) ∂P.gbmpMeasure := by
  have hshift := (P.translation_Z_integrable_iff k₁ k₂ θ F).mpr hF_int
  exact ⟨hshift, (P.translation_Z k₁ k₂ θ F hshift).2⟩

/-! ### 5. One-dimensional Gaussian first-moment bound and Theorem 3.4 -/

private lemma integrable_sub_mul_gaussianPDFReal (m : ℝ) :
    Integrable (fun u : ℝ ↦ (u - m) * gaussianPDFReal m 1 u) volume := by
  have hid : Integrable (fun u : ℝ ↦ u - m) (gaussianReal m 1) :=
    ((memLp_id_gaussianReal' (μ := m) (v := 1) 1 (by simp)).integrable le_rfl).sub
      (integrable_const m)
  have hpdf := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := m) (v := 1) one_ne_zero (g := fun u : ℝ ↦ u - m)).mp hid
  refine hpdf.congr (Filter.Eventually.of_forall fun u ↦ ?_)
  simp [smul_eq_mul, mul_comm]

private lemma setIntegral_sub_mul_gaussianPDFReal_Ioi (m a : ℝ) :
    ∫ u in Ioi a, (u - m) * gaussianPDFReal m 1 u = gaussianPDFReal m 1 a := by
  have hderiv : ∀ u ∈ Ici a,
      HasDerivAt (fun x ↦ -gaussianPDFReal m 1 x) ((u - m) * gaussianPDFReal m 1 u) u := by
    intro u _
    have hd := (TauCeti.Probability.hasDerivAt_gaussianPDFReal m 1 u).neg
    convert hd using 1
    simp only [NNReal.coe_one, div_one]
    ring
  have htend : Tendsto (fun x : ℝ ↦ -gaussianPDFReal m 1 x) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = -((Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ * 0) by ring]
    refine Filter.Tendsto.neg (Filter.Tendsto.const_mul _ ?_)
    refine Real.tendsto_exp_atBot.comp ?_
    have hsq : Tendsto (fun x : ℝ ↦ (x - m) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_id.atTop_add (tendsto_const_nhds))
    have hneg : Tendsto (fun x : ℝ ↦ -((x - m) ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hsq
    have hdiv := hneg.atBot_mul_const (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    refine hdiv.congr fun x ↦ ?_
    simp [div_eq_mul_inv]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrable_sub_mul_gaussianPDFReal m).integrableOn htend
  linarith

private lemma setLIntegral_sub_mul_gaussianPDFReal_Ioi (m a : ℝ) (hma : m ≤ a) :
    ∫⁻ u in Ioi a, ENNReal.ofReal ((u - m) * gaussianPDFReal m 1 u) =
      ENNReal.ofReal (gaussianPDFReal m 1 a) := by
  have hnn : ∀ᵐ u ∂(volume.restrict (Ioi a)), 0 ≤ (u - m) * gaussianPDFReal m 1 u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (sub_nonneg.mpr (hma.trans hu.le)) (gaussianPDFReal_nonneg m 1 u)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_sub_mul_gaussianPDFReal m).integrableOn hnn,
    setIntegral_sub_mul_gaussianPDFReal_Ioi m a]

private lemma gaussianPDFReal_le_of_abs_sub_le {m x y : ℝ} (h : |x - m| ≤ |y - m|) :
    gaussianPDFReal m 1 y ≤ gaussianPDFReal m 1 x := by
  rw [gaussianPDFReal_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hsq : (x - m) ^ 2 ≤ (y - m) ^ 2 := by
    rw [← sq_abs (x - m), ← sq_abs (y - m)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  simp only [NNReal.coe_one, mul_one]
  linarith

private lemma aestronglyMeasurable_deriv_of_integrable_gaussianReal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℝ} {g : ℝ → E}
    (hdg : Integrable (deriv g) (gaussianReal m 1)) :
    AEStronglyMeasurable (deriv g) volume := by
  have hpdf : Integrable (fun t ↦ gaussianPDFReal m 1 t • deriv g t) volume :=
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero).mp hdg
  have hcont : Continuous (fun t : ℝ ↦ (gaussianPDFReal m 1 t)⁻¹) := by
    refine Continuous.inv₀ ?_ fun t ↦ (gaussianPDFReal_pos m 1 t one_ne_zero).ne'
    rw [gaussianPDFReal_def]
    exact continuous_const.mul (Real.continuous_exp.comp
      (((continuous_id.sub continuous_const).pow 2).neg.div_const _))
  refine (hcont.aestronglyMeasurable.smul hpdf.aestronglyMeasurable).congr
    (Filter.Eventually.of_forall fun t ↦ ?_)
  change (gaussianPDFReal m 1 t)⁻¹ • (gaussianPDFReal m 1 t • deriv g t) = deriv g t
  rw [smul_smul, inv_mul_cancel₀ (gaussianPDFReal_pos m 1 t one_ne_zero).ne', one_smul]

private lemma integrableOn_deriv_of_integrable_gaussianReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℝ} {g : ℝ → E} (hdg : Integrable (deriv g) (gaussianReal m 1))
    (a b : ℝ) : IntegrableOn (deriv g) (Icc a b) volume := by
  have hpdf : Integrable (fun t ↦ gaussianPDFReal m 1 t • deriv g t) volume :=
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero).mp hdg
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ (gaussianPDFReal m 1 t)⁻¹) (Icc a b) := by
    refine Continuous.continuousOn (Continuous.inv₀ ?_ fun t ↦
      (gaussianPDFReal_pos m 1 t one_ne_zero).ne')
    rw [gaussianPDFReal_def]
    exact continuous_const.mul (Real.continuous_exp.comp
      (((continuous_id.sub continuous_const).pow 2).neg.div_const _))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_inv
  refine (hpdf.norm.const_mul C).restrict.mono'
    (aestronglyMeasurable_deriv_of_integrable_gaussianReal hdg).restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hle : ‖(gaussianPDFReal m 1 t)⁻¹‖ ≤ C := hC t ht
  calc ‖deriv g t‖ = ‖(gaussianPDFReal m 1 t)⁻¹ • (gaussianPDFReal m 1 t • deriv g t)‖ := by
        rw [smul_smul, inv_mul_cancel₀ (gaussianPDFReal_pos m 1 t one_ne_zero).ne', one_smul]
    _ = ‖(gaussianPDFReal m 1 t)⁻¹‖ * ‖gaussianPDFReal m 1 t • deriv g t‖ := norm_smul _ _
    _ ≤ C * ‖gaussianPDFReal m 1 t • deriv g t‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)

private lemma lintegral_Ioi_sub_mul_norm_gaussianReal_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (m : ℝ) (g : ℝ → E)
    (hg_diff : Differentiable ℝ g)
    (hg_int : Integrable g (gaussianReal m 1))
    (hdg_int : Integrable (deriv g) (gaussianReal m 1)) :
    ∫⁻ u in Ioi (m + 1), ENNReal.ofReal ((u - m) * ‖g u‖) ∂(gaussianReal m 1) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ u, ‖g u‖ ∂(gaussianReal m 1) +
        ∫ u, ‖deriv g u‖ ∂(gaussianReal m 1)) := by
  let p := gaussianPDFReal m 1
  have hlhs_eq :
      ∫⁻ u in Ioi (m + 1), ENNReal.ofReal ((u - m) * ‖g u‖) ∂(gaussianReal m 1) =
        ∫⁻ u in Ioi (m + 1), ENNReal.ofReal ((u - m) * p u * ‖g u‖) := by
    have hmeas_g : Measurable (fun u : ℝ ↦ ENNReal.ofReal ((u - m) * ‖g u‖)) :=
      ENNReal.measurable_ofReal.comp ((measurable_id.sub measurable_const).mul
        hg_diff.continuous.norm.measurable)
    rw [gaussianReal_of_var_ne_zero m one_ne_zero,
      setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF m 1) hmeas_g
        measurableSet_Ioi]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg m 1 u)]
    congr 1; ring
  have hdg_vol : AEStronglyMeasurable (deriv g) volume :=
    aestronglyMeasurable_deriv_of_integrable_gaussianReal hdg_int
  have hswap :
      ∫⁻ u in Ioi (m + 1),
          ENNReal.ofReal ((u - m) * p u) * ∫⁻ t in Ioc (m - 1) u, ENNReal.ofReal ‖deriv g t‖ ≤
        ENNReal.ofReal (∫ u, ‖deriv g u‖ ∂(gaussianReal m 1)) := by
    let μu := volume.restrict (Ioi (m + 1))
    let μt := volume.restrict (Ioi (m - 1))
    let K : ℝ → ℝ → ℝ≥0∞ := fun u t ↦
      if t ≤ u then ENNReal.ofReal ((u - m) * p u) * ENNReal.ofReal ‖deriv g t‖ else 0
    have hK_meas : AEMeasurable (Function.uncurry K) (μu.prod μt) := by
      have hset : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} :=
        isClosed_le continuous_snd continuous_fst |>.measurableSet
      have hbody : AEMeasurable (fun q : ℝ × ℝ ↦
          ENNReal.ofReal ((q.1 - m) * p q.1) * ENNReal.ofReal ‖deriv g q.2‖) (μu.prod μt) := by
        have h1 : Measurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal ((q.1 - m) * p q.1)) :=
          ENNReal.measurable_ofReal.comp ((measurable_fst.sub measurable_const).mul
            ((measurable_gaussianPDFReal m 1).comp measurable_fst))
        have h2 : AEMeasurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal ‖deriv g q.2‖) (μu.prod μt) :=
          ENNReal.measurable_ofReal.comp_aemeasurable
            (hdg_vol.restrict.norm.comp_snd.aemeasurable)
        exact h1.aemeasurable.mul h2
      have hind : Function.uncurry K = {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun q : ℝ × ℝ ↦
          ENNReal.ofReal ((q.1 - m) * p q.1) * ENNReal.ofReal ‖deriv g q.2‖) := by
        ext ⟨u, t⟩
        simp only [Function.uncurry_apply_pair, K, indicator, Set.mem_ofPred_eq]
      rw [hind]
      exact hbody.indicator hset
    have hlhs_K :
        ∫⁻ u in Ioi (m + 1),
            ENNReal.ofReal ((u - m) * p u) * ∫⁻ t in Ioc (m - 1) u, ENNReal.ofReal ‖deriv g t‖ =
          ∫⁻ u, ∫⁻ t, K u t ∂μt ∂μu := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      have hinter : Iic u ∩ Ioi (m - 1) = Ioc (m - 1) u := by ext t; simp [and_comm]
      have hLHS : ∫⁻ t in Ioc (m - 1) u, ENNReal.ofReal ‖deriv g t‖ =
          ∫⁻ t, (Iic u).indicator (fun t ↦ ENNReal.ofReal ‖deriv g t‖) t ∂μt := by
        rw [← hinter, ← Measure.restrict_restrict measurableSet_Iic,
          lintegral_indicator measurableSet_Iic]
      rw [hLHS, ← lintegral_const_mul'' _
        ((hdg_vol.norm.aemeasurable.restrict.ennreal_ofReal).indicator measurableSet_Iic)]
      refine lintegral_congr fun t ↦ ?_
      by_cases htu : t ≤ u <;> simp [K, htu]
    have hrhs_K :
        ∫⁻ t, ∫⁻ u, K u t ∂μu ∂μt ≤ ENNReal.ofReal (∫ u, ‖deriv g u‖ ∂(gaussianReal m 1)) := by
      have hterm : ∀ t ∈ Ioi (m - 1),
          ∫⁻ u, K u t ∂μu ≤ ENNReal.ofReal (p t * ‖deriv g t‖) := by
        intro t ht
        have heq_in : ∫⁻ u, K u t ∂μu =
            (∫⁻ u in Ioi (m + 1) ∩ Ici t, ENNReal.ofReal ((u - m) * p u)) *
              ENNReal.ofReal ‖deriv g t‖ := by
          have hinter : ∫⁻ u, K u t ∂μu =
              ∫⁻ u in Ioi (m + 1) ∩ Ici t,
                ENNReal.ofReal ((u - m) * p u) * ENNReal.ofReal ‖deriv g t‖ := by
            have hinter1 : Ici t ∩ Ioi (m + 1) = Ioi (m + 1) ∩ Ici t := inter_comm _ _
            conv_rhs =>
              rw [← hinter1, ← Measure.restrict_restrict measurableSet_Ici,
                ← lintegral_indicator measurableSet_Ici]
            refine lintegral_congr fun u ↦ ?_
            by_cases htu : t ≤ u <;> simp [K, htu]
          rw [hinter, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        have hset_ae : (Ioi (m + 1) ∩ Ici t : Set ℝ) =ᵐ[volume] Ioi (max t (m + 1)) := by
          rcases le_or_gt t (m + 1) with htm | hmt
          · have h1 : Ioi (m + 1) ∩ Ici t = Ioi (m + 1) :=
              inter_eq_left.mpr fun u (hu : m + 1 < u) ↦ htm.trans hu.le
            rw [max_eq_right htm, h1]
          · have h1 : Ioi (m + 1) ∩ Ici t = Ici t :=
              inter_eq_right.mpr fun u (hu : t ≤ u) ↦ hmt.trans_le hu
            rw [max_eq_left hmt.le, h1]
            exact Ioi_ae_eq_Ici.symm
        have htail : ∫⁻ u in Ioi (m + 1) ∩ Ici t, ENNReal.ofReal ((u - m) * p u) ≤
            ENNReal.ofReal (p t) := by
          rw [setLIntegral_congr hset_ae,
            setLIntegral_sub_mul_gaussianPDFReal_Ioi m (max t (m + 1))
              (by linarith [le_max_right t (m + 1)])]
          refine ENNReal.ofReal_le_ofReal (gaussianPDFReal_le_of_abs_sub_le ?_)
          rcases le_or_gt t (m + 1) with htm | hmt
          · rw [max_eq_right htm, show m + 1 - m = 1 by ring, abs_one]
            exact abs_le.mpr ⟨by linarith [ht.out], by linarith⟩
          · rw [max_eq_left hmt.le]
        rw [heq_in, ENNReal.ofReal_mul (gaussianPDFReal_nonneg m 1 t)]
        exact mul_le_mul_of_nonneg_right htail bot_le
      have hint_norm : Integrable (fun t ↦ p t * ‖deriv g t‖) volume := by
        have hpdf :=
          (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
            one_ne_zero).mp hdg_int
        refine hpdf.norm.congr (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (gaussianPDFReal_nonneg m 1 t)]
      have hint_eq : ∫ t, p t * ‖deriv g t‖ = ∫ u, ‖deriv g u‖ ∂(gaussianReal m 1) := by
        rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
        refine integral_congr_ae
          (Filter.Eventually.of_forall fun t ↦ by dsimp only; rw [smul_eq_mul])
      calc ∫⁻ t, ∫⁻ u, K u t ∂μu ∂μt
          ≤ ∫⁻ t in Ioi (m - 1), ENNReal.ofReal (p t * ‖deriv g t‖) :=
            setLIntegral_mono' measurableSet_Ioi hterm
        _ ≤ ∫⁻ t, ENNReal.ofReal (p t * ‖deriv g t‖) :=
            le_of_le_of_eq (lintegral_mono_set (subset_univ _)) (setLIntegral_univ _)
        _ = ENNReal.ofReal (∫ u, ‖deriv g u‖ ∂(gaussianReal m 1)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hint_norm
              (Filter.Eventually.of_forall fun t ↦
                mul_nonneg (gaussianPDFReal_nonneg m 1 t) (norm_nonneg _)), hint_eq]
    rw [hlhs_K, lintegral_lintegral_swap hK_meas]
    exact hrhs_K
  have hpoint : ∀ c ∈ Icc (m - 1) (m + 1),
      ∫⁻ u in Ioi (m + 1), ENNReal.ofReal ((u - m) * p u * ‖g u‖) ≤
        ENNReal.ofReal (p c * ‖g c‖) + ENNReal.ofReal (∫ u, ‖deriv g u‖ ∂(gaussianReal m 1)) := by
    intro c hc
    have hpt_u : ∀ u ∈ Ioi (m + 1),
        ENNReal.ofReal ((u - m) * p u * ‖g u‖) ≤
          ENNReal.ofReal ((u - m) * p u * ‖g c‖) +
            ENNReal.ofReal ((u - m) * p u) * ∫⁻ t in Ioc (m - 1) u, ENNReal.ofReal ‖deriv g t‖ := by
      intro u hu
      have hcu : c ≤ u := hc.2.trans hu.out.le
      have hint_cu : IntervalIntegrable (deriv g) volume c u :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hcu).mpr
          (integrableOn_deriv_of_integrable_gaussianReal hdg_int c u)
      have hftc : ∫ t in c..u, deriv g t = g u - g c :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (hg_diff x).hasDerivAt) hint_cu
      have hnorm_u : ‖g u‖ ≤ ‖g c‖ + ∫ t in Ioc (m - 1) u, ‖deriv g t‖ := by
        have h1 : ‖g u‖ ≤ ‖g c‖ + ‖∫ t in c..u, deriv g t‖ := by
          calc ‖g u‖ = ‖g c + ∫ t in c..u, deriv g t‖ := by rw [hftc, add_sub_cancel]
            _ ≤ ‖g c‖ + ‖∫ t in c..u, deriv g t‖ := norm_add_le _ _
        have h2 : ‖∫ t in c..u, deriv g t‖ ≤ ∫ t in c..u, ‖deriv g t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hcu
        have h3 : ∫ t in c..u, ‖deriv g t‖ ≤ ∫ t in Ioc (m - 1) u, ‖deriv g t‖ := by
          rw [intervalIntegral.integral_of_le hcu]
          exact setIntegral_mono_set
            (IntegrableOn.mono_set
              (integrableOn_deriv_of_integrable_gaussianReal hdg_int (m - 1) u).norm
              Ioc_subset_Icc_self)
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Filter.Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioc_left hc.1 hx)
        linarith
      have hum : 0 ≤ (u - m) * p u :=
        mul_nonneg (by linarith [hu.out]) (gaussianPDFReal_nonneg m 1 u)
      have hmul : (u - m) * p u * ‖g u‖ ≤
          (u - m) * p u * ‖g c‖ + (u - m) * p u * ∫ t in Ioc (m - 1) u, ‖deriv g t‖ := by
        have := mul_le_mul_of_nonneg_left hnorm_u hum
        linarith
      refine (ENNReal.ofReal_le_ofReal hmul).trans ?_
      rw [ENNReal.ofReal_add (by positivity)
        (mul_nonneg hum (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _))]
      refine add_le_add le_rfl ?_
      rw [ENNReal.ofReal_mul hum,
        ofReal_integral_eq_lintegral_ofReal
          (IntegrableOn.mono_set
            (integrableOn_deriv_of_integrable_gaussianReal hdg_int (m - 1) u).norm
            Ioc_subset_Icc_self)
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)]
    have hp_meas : Measurable (fun u ↦ ENNReal.ofReal ((u - m) * p u)) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_id.sub measurable_const).mul (measurable_gaussianPDFReal m 1))
    have hf_meas : Measurable (fun u ↦ ENNReal.ofReal ((u - m) * p u * ‖g c‖)) :=
      ENNReal.measurable_ofReal.comp (((measurable_id.sub measurable_const).mul
        (measurable_gaussianPDFReal m 1)).mul measurable_const)
    have hsum : ∫⁻ u in Ioi (m + 1), ENNReal.ofReal ((u - m) * p u * ‖g u‖) ≤
        (∫⁻ u in Ioi (m + 1), ENNReal.ofReal ((u - m) * p u * ‖g c‖)) +
          ∫⁻ u in Ioi (m + 1), ENNReal.ofReal ((u - m) * p u) *
            ∫⁻ t in Ioc (m - 1) u, ENNReal.ofReal ‖deriv g t‖ := by
      refine (setLIntegral_mono' measurableSet_Ioi hpt_u).trans_eq ?_
      exact lintegral_add_left hf_meas _
    have hconst_term :
        ∫⁻ u in Ioi (m + 1), ENNReal.ofReal ((u - m) * p u * ‖g c‖) ≤
          ENNReal.ofReal (p c * ‖g c‖) := by
      have heq_m : ∫⁻ u in Ioi (m + 1), ENNReal.ofReal ((u - m) * p u * ‖g c‖) =
          (∫⁻ u in Ioi (m + 1), ENNReal.ofReal ((u - m) * p u)) * ENNReal.ofReal ‖g c‖ := by
        rw [← lintegral_mul_const _ hp_meas]
        refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        rw [ENNReal.ofReal_mul (mul_nonneg (by linarith [hu.out]) (gaussianPDFReal_nonneg m 1 u))]
      rw [heq_m, setLIntegral_sub_mul_gaussianPDFReal_Ioi m (m + 1) (by linarith),
        ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg m 1 (m + 1))]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      refine gaussianPDFReal_le_of_abs_sub_le ?_
      rw [show m + 1 - m = 1 by ring, abs_one]
      exact abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
    exact hsum.trans (add_le_add hconst_term hswap)
  have havg :
      (2 : ℝ≥0∞) * ∫⁻ u in Ioi (m + 1), ENNReal.ofReal ((u - m) * p u * ‖g u‖) ≤
        ENNReal.ofReal (∫ u, ‖g u‖ ∂(gaussianReal m 1)) +
          (2 : ℝ≥0∞) * ENNReal.ofReal (∫ u, ‖deriv g u‖ ∂(gaussianReal m 1)) := by
    have hvol : volume (Icc (m - 1) (m + 1)) = (2 : ℝ≥0∞) := by
      rw [Real.volume_Icc, show m + 1 - (m - 1) = (2 : ℝ) by ring, ENNReal.ofReal_ofNat]
    have hint_c :
        ∫⁻ c in Icc (m - 1) (m + 1),
            (∫⁻ u in Ioi (m + 1), ENNReal.ofReal ((u - m) * p u * ‖g u‖)) ≤
          ∫⁻ c in Icc (m - 1) (m + 1),
            (ENNReal.ofReal (p c * ‖g c‖) +
              ENNReal.ofReal (∫ u, ‖deriv g u‖ ∂(gaussianReal m 1))) :=
      setLIntegral_mono' measurableSet_Icc hpoint
    have hint_g : ∫⁻ c in Icc (m - 1) (m + 1), ENNReal.ofReal (p c * ‖g c‖) ≤
        ENNReal.ofReal (∫ u, ‖g u‖ ∂(gaussianReal m 1)) := by
      have hpdf_g : Integrable (fun c ↦ p c * ‖g c‖) volume := by
        have h1 := ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
          one_ne_zero).mp hg_int).norm
        refine h1.congr (Filter.Eventually.of_forall fun c ↦ ?_)
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (gaussianPDFReal_nonneg m 1 c)]
      have hint_eq : ∫ c, p c * ‖g c‖ = ∫ u, ‖g u‖ ∂(gaussianReal m 1) := by
        rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
        exact integral_congr_ae
          (Filter.Eventually.of_forall fun c ↦ by dsimp only; rw [smul_eq_mul])
      refine (lintegral_mono_set (subset_univ _)).trans_eq ?_
      rw [setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal hpdf_g
        (Filter.Eventually.of_forall fun c ↦
          mul_nonneg (gaussianPDFReal_nonneg m 1 c) (norm_nonneg _)), hint_eq]
    rw [setLIntegral_const, hvol, mul_comm, lintegral_add_right _ measurable_const,
      setLIntegral_const, hvol, mul_comm (ENNReal.ofReal _) 2] at hint_c
    exact hint_c.trans (add_le_add hint_g le_rfl)
  have hhalf :
      ∫⁻ u in Ioi (m + 1), ENNReal.ofReal ((u - m) * p u * ‖g u‖) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * ∫ u, ‖g u‖ ∂(gaussianReal m 1) +
          ∫ u, ‖deriv g u‖ ∂(gaussianReal m 1)) := by
    have hmul := mul_le_mul_of_nonneg_left havg (bot_le : 0 ≤ (2⁻¹ : ℝ≥0∞))
    have h2 : (2⁻¹ : ℝ≥0∞) * (2 : ℝ≥0∞) = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    rw [← mul_assoc, h2, one_mul, mul_add, ← mul_assoc, h2, one_mul,
      show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ norm_nonneg _))
        (integral_nonneg fun _ ↦ norm_nonneg _)] at hmul
    exact hmul
  rwa [hlhs_eq]

private lemma gaussianReal_map_reflect (m : ℝ) :
    (gaussianReal m 1).map (fun v : ℝ ↦ 2 * m - v) = gaussianReal m 1 := by
  have heq : (fun v : ℝ ↦ 2 * m - v) = (fun x : ℝ ↦ x + 2 * m) ∘ Neg.neg := by
    ext v; simp [sub_eq_add_neg, add_comm]
  rw [heq, ← Measure.map_map (measurable_add_const (2 * m)) measurable_neg,
    gaussianReal_map_neg, gaussianReal_map_add_const, show -m + 2 * m = m by ring]

private lemma lintegral_Iio_sub_mul_norm_gaussianReal_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (m : ℝ) (g : ℝ → E)
    (hg_diff : Differentiable ℝ g)
    (hg_int : Integrable g (gaussianReal m 1))
    (hdg_int : Integrable (deriv g) (gaussianReal m 1)) :
    ∫⁻ u in Iio (m - 1), ENNReal.ofReal ((m - u) * ‖g u‖) ∂(gaussianReal m 1) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ u, ‖g u‖ ∂(gaussianReal m 1) +
        ∫ u, ‖deriv g u‖ ∂(gaussianReal m 1)) := by
  let gtilde : ℝ → E := fun v ↦ g (2 * m - v)
  have hmeas_refl : Measurable (fun v : ℝ ↦ 2 * m - v) := measurable_const.sub measurable_id
  have hgt_diff : Differentiable ℝ gtilde := fun v ↦
    (hg_diff (2 * m - v)).comp v ((hasDerivAt_id' v).const_sub (2 * m)).differentiableAt
  have hgt_deriv (v : ℝ) : deriv gtilde v = -deriv g (2 * m - v) := by
    have hd : HasDerivAt gtilde ((-1 : ℝ) • deriv g (2 * m - v)) v :=
      (hg_diff (2 * m - v)).hasDerivAt.scomp v ((hasDerivAt_id' v).const_sub (2 * m))
    simpa [neg_one_smul] using hd.deriv
  have hgt_int : Integrable gtilde (gaussianReal m 1) := by
    rw [← gaussianReal_map_reflect m] at hg_int
    exact hg_int.comp_measurable hmeas_refl
  have hdg_t_int : Integrable (deriv gtilde) (gaussianReal m 1) := by
    have hneg : Integrable (fun v ↦ -deriv g (2 * m - v)) (gaussianReal m 1) := by
      rw [← gaussianReal_map_reflect m] at hdg_int
      exact hdg_int.neg.comp_measurable hmeas_refl
    exact hneg.congr (Filter.Eventually.of_forall fun v ↦ (hgt_deriv v).symm)
  have hup := lintegral_Ioi_sub_mul_norm_gaussianReal_le m gtilde hgt_diff hgt_int hdg_t_int
  have hnorm_g : ∫ v, ‖gtilde v‖ ∂(gaussianReal m 1) = ∫ u, ‖g u‖ ∂(gaussianReal m 1) := by
    conv_rhs => rw [← gaussianReal_map_reflect m]
    exact (integral_map hmeas_refl.aemeasurable
      (hg_diff.continuous.norm.aestronglyMeasurable)).symm
  have hnorm_dg : ∫ v, ‖deriv gtilde v‖ ∂(gaussianReal m 1) =
      ∫ u, ‖deriv g u‖ ∂(gaussianReal m 1) := by
    have heq : (fun v ↦ ‖deriv gtilde v‖) = fun v ↦ ‖deriv g (2 * m - v)‖ := by
      ext v; rw [hgt_deriv, norm_neg]
    rw [heq]
    have hsm : AEStronglyMeasurable (fun u ↦ ‖deriv g u‖)
        ((gaussianReal m 1).map (fun v : ℝ ↦ 2 * m - v)) := by
      rw [gaussianReal_map_reflect m]
      exact (aestronglyMeasurable_deriv_of_integrable_gaussianReal hdg_int).norm.mono_ac
        (gaussianReal_absolutelyContinuous m one_ne_zero)
    conv_rhs => rw [← gaussianReal_map_reflect m]
    exact (integral_map hmeas_refl.aemeasurable hsm).symm
  have htail_eq :
      ∫⁻ u in Iio (m - 1), ENNReal.ofReal ((m - u) * ‖g u‖) ∂(gaussianReal m 1) =
        ∫⁻ v in Ioi (m + 1), ENNReal.ofReal ((v - m) * ‖gtilde v‖) ∂(gaussianReal m 1) := by
    let e : ℝ ≃ᵐ ℝ :=
      { toFun := fun v ↦ 2 * m - v
        invFun := fun u ↦ 2 * m - u
        left_inv := fun v ↦ by ring
        right_inv := fun u ↦ by ring
        measurable_toFun := hmeas_refl
        measurable_invFun := hmeas_refl }
    rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi]
    conv_lhs => rw [← gaussianReal_map_reflect m]
    change ∫⁻ u, (Iio (m - 1)).indicator (fun x ↦ ENNReal.ofReal ((m - x) * ‖g x‖)) u
        ∂((gaussianReal m 1).map e) = _
    rw [lintegral_map_equiv _ e]
    refine lintegral_congr fun v ↦ ?_
    by_cases hv : m + 1 < v
    · have hve : e v ∈ Iio (m - 1) := by change 2 * m - v < m - 1; linarith
      rw [indicator_of_mem hve, indicator_of_mem hv]
      simp [e, gtilde]; ring_nf
    · have hve : e v ∉ Iio (m - 1) := by change ¬ (2 * m - v < m - 1); linarith
      rw [indicator_of_notMem hve, indicator_of_notMem hv]
  rw [htail_eq, ← hnorm_g, ← hnorm_dg]
  exact hup

private lemma lintegral_abs_sub_mul_norm_gaussianReal_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (m : ℝ) (g : ℝ → E)
    (hg_diff : Differentiable ℝ g)
    (hg_int : Integrable g (gaussianReal m 1))
    (hdg_int : Integrable (deriv g) (gaussianReal m 1)) :
    ∫⁻ u, ENNReal.ofReal (|u - m| * ‖g u‖) ∂(gaussianReal m 1) ≤
      ENNReal.ofReal (2 * ∫ u, ‖g u‖ ∂(gaussianReal m 1) +
        2 * ∫ u, ‖deriv g u‖ ∂(gaussianReal m 1)) := by
  let γ := gaussianReal m 1
  let f : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (|u - m| * ‖g u‖)
  have huniv : (univ : Set ℝ) = Iio (m - 1) ∪ (Icc (m - 1) (m + 1) ∪ Ioi (m + 1)) := by
    ext u
    simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
    rcases lt_trichotomy u (m - 1) with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h1.symm.le, by linarith⟩)
    · rcases le_or_gt u (m + 1) with h2 | h2
      · exact Or.inr (Or.inl ⟨h1.le, h2⟩)
      · exact Or.inr (Or.inr h2)
  have hdecomp : ∫⁻ u, f u ∂γ ≤
      ∫⁻ u in Iio (m - 1), f u ∂γ +
        (∫⁻ u in Icc (m - 1) (m + 1), f u ∂γ + ∫⁻ u in Ioi (m + 1), f u ∂γ) := by
    rw [← setLIntegral_univ, huniv]
    exact (lintegral_union_le f _ _).trans (add_le_add le_rfl (lintegral_union_le f _ _))
  have h1 : ∫⁻ u in Iio (m - 1), f u ∂γ ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ u, ‖g u‖ ∂γ + ∫ u, ‖deriv g u‖ ∂γ) := by
    refine (setLIntegral_congr_fun measurableSet_Iio fun u hu ↦ ?_).le.trans
      (lintegral_Iio_sub_mul_norm_gaussianReal_le m g hg_diff hg_int hdg_int)
    dsimp only [f]
    rw [abs_of_neg (by linarith [hu.out]), neg_sub]
  have h2 : ∫⁻ u in Icc (m - 1) (m + 1), f u ∂γ ≤ ENNReal.ofReal (∫ u, ‖g u‖ ∂γ) := by
    have hle : ∫⁻ u in Icc (m - 1) (m + 1), f u ∂γ ≤ ∫⁻ u, ENNReal.ofReal ‖g u‖ ∂γ :=
      (setLIntegral_mono' measurableSet_Icc fun u hu ↦ ENNReal.ofReal_le_ofReal <|
        mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
        ).trans (le_of_le_of_eq (lintegral_mono_set (subset_univ _)) (setLIntegral_univ _))
    refine hle.trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int.norm
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)]
  have h3 : ∫⁻ u in Ioi (m + 1), f u ∂γ ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ u, ‖g u‖ ∂γ + ∫ u, ‖deriv g u‖ ∂γ) := by
    refine (setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_).le.trans
      (lintegral_Ioi_sub_mul_norm_gaussianReal_le m g hg_diff hg_int hdg_int)
    dsimp only [f]
    rw [abs_of_pos (by linarith [hu.out])]
  have hg_nn : 0 ≤ (1 / 2 : ℝ) * ∫ u, ‖g u‖ ∂γ + ∫ u, ‖deriv g u‖ ∂γ :=
    add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ norm_nonneg _))
      (integral_nonneg fun _ ↦ norm_nonneg _)
  calc ∫⁻ u, f u ∂γ
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ∫ u, ‖g u‖ ∂γ + ∫ u, ‖deriv g u‖ ∂γ) +
          (ENNReal.ofReal (∫ u, ‖g u‖ ∂γ) +
            ENNReal.ofReal ((1 / 2 : ℝ) * ∫ u, ‖g u‖ ∂γ + ∫ u, ‖deriv g u‖ ∂γ)) :=
          hdecomp.trans (add_le_add h1 (add_le_add h2 h3))
    _ = ENNReal.ofReal (2 * ∫ u, ‖g u‖ ∂γ + 2 * ∫ u, ‖deriv g u‖ ∂γ) := by
          rw [← ENNReal.ofReal_add (integral_nonneg fun _ ↦ norm_nonneg _) hg_nn,
            ← ENNReal.ofReal_add hg_nn (add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) hg_nn)]
          congr 1; ring

private lemma integrable_sub_smul_of_differentiable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (m : ℝ) (g : ℝ → E)
    (hg_diff : Differentiable ℝ g)
    (hg_int : Integrable g (gaussianReal m 1))
    (hdg_int : Integrable (deriv g) (gaussianReal m 1)) :
    Integrable (fun u : ℝ ↦ (u - m) • g u) (gaussianReal m 1) := by
  refine ⟨((continuous_id.sub continuous_const).smul hg_diff.continuous).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hbd := lintegral_abs_sub_mul_norm_gaussianReal_le m g hg_diff hg_int hdg_int
  have heq : (fun u : ℝ ↦ ENNReal.ofReal ‖(u - m) • g u‖) =
      fun u : ℝ ↦ ENNReal.ofReal (|u - m| * ‖g u‖) := by
    ext u; rw [norm_smul, Real.norm_eq_abs]
  rw [heq]
  exact hbd.trans_lt ENNReal.ofReal_lt_top

private lemma integral_norm_sub_smul_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (m : ℝ) (g : ℝ → E)
    (hg_diff : Differentiable ℝ g)
    (hg_int : Integrable g (gaussianReal m 1))
    (hdg_int : Integrable (deriv g) (gaussianReal m 1)) :
    ∫ u, ‖(u - m) • g u‖ ∂(gaussianReal m 1) ≤
      2 * ∫ u, ‖g u‖ ∂(gaussianReal m 1) + 2 * ∫ u, ‖deriv g u‖ ∂(gaussianReal m 1) := by
  have hint := integrable_sub_smul_of_differentiable m g hg_diff hg_int hdg_int
  have hbd := lintegral_abs_sub_mul_norm_gaussianReal_le m g hg_diff hg_int hdg_int
  have heq : ∫⁻ u, ENNReal.ofReal (|u - m| * ‖g u‖) ∂(gaussianReal m 1) =
      ∫⁻ u, ENNReal.ofReal ‖(u - m) • g u‖ ∂(gaussianReal m 1) :=
    lintegral_congr fun u ↦ by rw [norm_smul, Real.norm_eq_abs]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint.norm
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)] at hbd
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbd

private lemma measurable_add_smul_path (u : PathSpace P) :
    Measurable (fun p : PathSpace P × ℝ ↦ p.1 + p.2 • u) := by
  refine PathSpace.measurable_of_toContinuousMap (ContinuousMap.measurable_iff_eval.mpr fun t ↦ ?_)
  have heq : (fun p : PathSpace P × ℝ ↦ (p.1 + p.2 • u).toContinuousMap t) =
      fun p ↦ PathSpace.eval t p.1 + p.2 * PathSpace.eval t u := by
    ext p; simp only [← PathSpace.eval_apply, PathSpace.eval_add, PathSpace.eval_smul]
  rw [heq]
  exact (PathSpace.measurable_eval t |>.comp measurable_fst).add
    (measurable_snd.mul measurable_const)

private lemma byparts_step1_core
    (k₁ k₂ : P.SuppStar) (θ : P.CameronMartinSpace)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : PathSpace P → E)
    (hF_int : Integrable (fun x ↦ F (P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure)
    (hdiff : ∀ x : PathSpace P, DifferentiableAt ℝ (fun α : ℝ ↦
      F (P.gaussianPath k₁.toCameronMartinStar x +
        α • P.gaussianPath k₂.toCameronMartinStar
          (P.hadamardProd θ k₁.toCameronMartinStar).toPath)) 0)
    (hvar_int : Integrable (fun x ↦
      P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar x
        (P.hadamardProd θ k₁.toCameronMartinStar).toPath) P.gbmpMeasure) :
    Integrable (fun x ↦
        P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) •
          F (P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure ∧
      ∫ x, P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar x
          (P.hadamardProd θ k₁.toCameronMartinStar).toPath ∂P.gbmpMeasure =
        ∫ x, P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) •
            F (P.gaussianPath k₁.toCameronMartinStar x) ∂P.gbmpMeasure -
          P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
              (CameronMartinSpace.driftElem P) •
            ∫ x, F (P.gaussianPath k₁.toCameronMartinStar x) ∂P.gbmpMeasure := by
  let h := P.hadamardProd θ k₂.toCameronMartinStar
  rcases eq_or_lt_of_le (P.cameronMartinNormSq_nonneg h) with hr0 | hr
  · have hh0 : h = 0 := P.eq_zero_of_cameronMartinNormSq_eq_zero hr0.symm
    have hdrift0 : P.cameronMartinInner h (CameronMartinSpace.driftElem P) = 0 := by
      rw [hh0, P.cameronMartinInner_zero_left]
    have hpath0 : P.gaussianPath k₂.toCameronMartinStar
        (P.hadamardProd θ k₁.toCameronMartinStar).toPath = 0 := by
      rw [P.gaussianPath_hadamardProd_comm k₁.toCameronMartinStar k₂.toCameronMartinStar θ,
        show P.hadamardProd θ k₂.toCameronMartinStar = h from rfl, hh0,
        CameronMartinSpace.toPath_zero, P.gaussianPath_zero_path]
    have hvar0 : ∀ x, P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar x
        (P.hadamardProd θ k₁.toCameronMartinStar).toPath = 0 := fun x ↦ by
      rw [firstVariation_def, directionalFirstVariation_def, hpath0]
      simp [smul_zero]
    have hae_pwz : (fun x ↦ P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) •
        F (P.gaussianPath k₁.toCameronMartinStar x)) =ᵐ[P.gbmpMeasure] 0 := by
      filter_upwards [P.pwzIntegral_gaussianPath_ae θ k₂.toCameronMartinStar] with x hx
      rw [hx, P.pwzIntegral_eq_zero_of_cameronMartinNormSq_eq_zero hr0.symm, zero_smul,
        Pi.zero_apply]
    refine ⟨(integrable_zero _ _ P.gbmpMeasure).congr hae_pwz.symm, ?_⟩
    rw [integral_congr_ae (Filter.Eventually.of_forall hvar0), integral_congr_ae hae_pwz,
      hdrift0, zero_smul, sub_zero]
    simp only [Pi.zero_apply, integral_zero]
  · let σ : ℝ := Real.sqrt (P.cameronMartinNormSq h)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hr
    let e₀ : P.CameronMartinSpace := σ⁻¹ • h
    have hh_eq : h = σ • e₀ := by
      dsimp only [e₀]; rw [smul_smul, mul_inv_cancel₀ hσ_pos.ne', one_smul]
    let m : ℝ := P.cameronMartinInner e₀ (CameronMartinSpace.driftElem P)
    have hdrift_eq : P.cameronMartinInner h (CameronMartinSpace.driftElem P) = σ * m := by
      conv_lhs => rw [hh_eq, P.cameronMartinInner_smul_left]
    let ν : Measure (PathSpace P) := P.gbmpMeasure.map (P.orthoProj h)
    let γ : Measure ℝ := gaussianReal m 1
    have hν_prob : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff (P.measurable_orthoProj h).aemeasurable).mpr
        inferInstance
    let T : PathSpace P → PathSpace P × ℝ := fun x ↦ (P.orthoProj h x, P.orthoCoord h x)
    have hT_meas : Measurable T := (P.measurable_orthoProj h).prodMk (P.measurable_orthoCoord h)
    have hmap_T : P.gbmpMeasure.map T = ν.prod γ := P.map_pair_orthoProj_orthoCoord h hr
    let addMap : PathSpace P × ℝ → PathSpace P := fun p ↦ p.1 + p.2 • e₀.toPath
    have hadd_meas : Measurable addMap := P.measurable_add_smul_path e₀.toPath
    have hadd_T : addMap ∘ T = id := funext fun x ↦ P.orthoProj_add_orthoCoord h x
    have hmap_add : (ν.prod γ).map addMap = P.gbmpMeasure := by
      rw [← hmap_T, Measure.map_map hadd_meas hT_meas, hadd_T, Measure.map_id]
    have hproj (x : PathSpace P) : P.orthoProj h x + P.orthoCoord h x • e₀.toPath = x :=
      P.orthoProj_add_orthoCoord h x
    let Φ : PathSpace P → E := fun x ↦ F (P.gaussianPath k₁.toCameronMartinStar x)
    let dΦ : PathSpace P → E := fun x ↦
      P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar x
        (P.hadamardProd θ k₁.toCameronMartinStar).toPath
    let g : PathSpace P → ℝ → E := fun y u ↦ Φ (y + u • e₀.toPath)
    have hshift_g (y : PathSpace P) (u α : ℝ) :
        F (P.gaussianPath k₁.toCameronMartinStar (y + u • e₀.toPath) +
            α • P.gaussianPath k₂.toCameronMartinStar
              (P.hadamardProd θ k₁.toCameronMartinStar).toPath) =
          g y (u + α * σ) := by
      rw [P.gaussianPath_add_hadamardProd k₁.toCameronMartinStar k₂.toCameronMartinStar θ _ α]
      dsimp only [g, Φ]
      have hdir : (α • P.hadamardProd θ k₂.toCameronMartinStar).toPath = (α * σ) • e₀.toPath := by
        rw [show P.hadamardProd θ k₂.toCameronMartinStar = σ • e₀ from hh_eq, smul_smul,
          CameronMartinSpace.toPath_smul]
      refine congrArg F (congrArg (P.gaussianPath k₁.toCameronMartinStar) ?_)
      rw [hdir, add_assoc, ← add_smul]
    have hg_diff (y : PathSpace P) : Differentiable ℝ (g y) := fun u ↦ by
      have hα := hdiff (y + u • e₀.toPath)
      have hψ : HasDerivAt (fun v : ℝ ↦ (v - u) / σ) σ⁻¹ u := by
        simpa using ((hasDerivAt_id u).sub_const u).div_const σ
      have heq_v : (fun v : ℝ ↦ F (P.gaussianPath k₁.toCameronMartinStar (y + u • e₀.toPath) +
          ((v - u) / σ) • P.gaussianPath k₂.toCameronMartinStar
            (P.hadamardProd θ k₁.toCameronMartinStar).toPath)) = g y := by
        ext v
        rw [hshift_g y u ((v - u) / σ), div_mul_cancel₀ _ hσ_pos.ne', add_sub_cancel]
      have hα0 : DifferentiableAt ℝ (fun α : ℝ ↦
          F (P.gaussianPath k₁.toCameronMartinStar (y + u • e₀.toPath) +
            α • P.gaussianPath k₂.toCameronMartinStar
              (P.hadamardProd θ k₁.toCameronMartinStar).toPath)) ((u - u) / σ) := by
        simpa using hα
      rw [← heq_v]
      exact (hα0.hasDerivAt.scomp u hψ).differentiableAt
    have hdΦ_eq (y : PathSpace P) (u : ℝ) :
        dΦ (addMap (y, u)) = σ • deriv (g y) u := by
      change P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar (y + u • e₀.toPath)
          (P.hadamardProd θ k₁.toCameronMartinStar).toPath = σ • deriv (g y) u
      rw [firstVariation_def, directionalFirstVariation_def]
      have hcomp_eq : (fun α : ℝ ↦ F (P.gaussianPath k₁.toCameronMartinStar (y + u • e₀.toPath) +
          α • P.gaussianPath k₂.toCameronMartinStar
            (P.hadamardProd θ k₁.toCameronMartinStar).toPath)) = fun α : ℝ ↦ g y (u + α * σ) :=
        funext fun α ↦ hshift_g y u α
      rw [hcomp_eq]
      have hd1 : HasDerivAt (fun α : ℝ ↦ u + α * σ) σ (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const σ).const_add u
      have hgu : HasDerivAt (g y) (deriv (g y) u) (u + (0 : ℝ) * σ) := by
        simpa using (hg_diff y u).hasDerivAt
      have hd2 := hgu.scomp (0 : ℝ) hd1
      exact hd2.deriv
    have hΦ_prod : Integrable (fun p : PathSpace P × ℝ ↦ g p.1 p.2) (ν.prod γ) := by
      have h1 : Integrable Φ (Measure.map addMap (ν.prod γ)) := by rwa [hmap_add]
      exact (integrable_map_measure h1.aestronglyMeasurable hadd_meas.aemeasurable).mp h1
    have hdΦ_prod : Integrable (fun p : PathSpace P × ℝ ↦ deriv (g p.1) p.2) (ν.prod γ) := by
      have h1 : Integrable dΦ (Measure.map addMap (ν.prod γ)) := by rwa [hmap_add]
      have h2 := (integrable_map_measure h1.aestronglyMeasurable hadd_meas.aemeasurable).mp h1
      have hσ_int := h2.smul σ⁻¹
      refine hσ_int.congr (Filter.Eventually.of_forall fun p ↦ ?_)
      simp only [Pi.smul_apply, Function.comp_apply]
      rw [hdΦ_eq p.1 p.2, smul_smul, inv_mul_cancel₀ hσ_pos.ne', one_smul]
    have hprod_slices := (integrable_prod_iff hΦ_prod.aestronglyMeasurable).mp hΦ_prod
    have hdprod_slices := (integrable_prod_iff hdΦ_prod.aestronglyMeasurable).mp hdΦ_prod
    have hcent_prod :
        Integrable (fun p : PathSpace P × ℝ ↦ (p.2 - m) • g p.1 p.2) (ν.prod γ) := by
      have haesm : AEStronglyMeasurable
          (fun p : PathSpace P × ℝ ↦ (p.2 - m) • g p.1 p.2) (ν.prod γ) :=
        (continuous_snd.sub continuous_const).aestronglyMeasurable.smul
          hΦ_prod.aestronglyMeasurable
      refine (integrable_prod_iff haesm).mpr ⟨?_, ?_⟩
      · filter_upwards [hprod_slices.1, hdprod_slices.1] with y hy hdy
        exact integrable_sub_smul_of_differentiable m (g y) (hg_diff y) hy hdy
      · have hdom : Integrable (fun y ↦
            2 * ∫ u, ‖g y u‖ ∂γ + 2 * ∫ u, ‖deriv (g y) u‖ ∂γ) ν :=
          (hprod_slices.2.const_mul 2).add (hdprod_slices.2.const_mul 2)
        refine hdom.mono' haesm.norm.integral_prod_right' ?_
        filter_upwards [hprod_slices.1, hdprod_slices.1] with y hy hdy
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact integral_norm_sub_smul_le m (g y) (hg_diff y) hy hdy
    have hfull_prod :
        Integrable (fun p : PathSpace P × ℝ ↦ (σ * p.2) • g p.1 p.2) (ν.prod γ) := by
      have heq : (fun p : PathSpace P × ℝ ↦ (σ * p.2) • g p.1 p.2) =
          fun p ↦ σ • ((p.2 - m) • g p.1 p.2) + (σ * m) • g p.1 p.2 := by
        ext p
        rw [smul_smul, ← add_smul]
        congr 1; ring
      rw [heq]
      exact (hcent_prod.smul σ).add (hΦ_prod.smul (σ * m))
    have hfull_gbmp :
        Integrable (fun x ↦ (σ * P.orthoCoord h x) • Φ x) P.gbmpMeasure := by
      have heq : (fun x ↦ (σ * P.orthoCoord h x) • Φ x) =
          (fun p : PathSpace P × ℝ ↦ (σ * p.2) • g p.1 p.2) ∘ T := by
        ext x
        simp only [Function.comp_apply, g, T, hproj]
      rw [heq]
      have hfull_map : Integrable (fun p : PathSpace P × ℝ ↦ (σ * p.2) • g p.1 p.2)
          (P.gbmpMeasure.map T) := by rwa [hmap_T]
      exact (integrable_map_measure hfull_map.aestronglyMeasurable hT_meas.aemeasurable).mp
        hfull_map
    have hae_pwz :
        (fun x ↦ P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) • Φ x) =ᵐ[P.gbmpMeasure]
          fun x ↦ (σ * P.orthoCoord h x) • Φ x := by
      filter_upwards [P.pwzIntegral_gaussianPath_ae θ k₂.toCameronMartinStar,
        P.pwzIntegral_smul_ae σ e₀] with x hx1 hx2
      have hx2' : P.pwzIntegral (σ • e₀) x = σ * P.orthoCoord h x := by
        rw [hx2, P.orthoCoord_def]
      rw [hx1, show P.hadamardProd θ k₂.toCameronMartinStar = σ • e₀ from hh_eq, hx2']
    have hpwz_int : Integrable (fun x ↦
        P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) • Φ x) P.gbmpMeasure :=
      hfull_gbmp.congr hae_pwz.symm
    refine ⟨hpwz_int, ?_⟩
    have hL : ∫ x, dΦ x ∂P.gbmpMeasure = σ • ∫ y, ∫ u, deriv (g y) u ∂γ ∂ν := by
      have hdΦ_sm : AEStronglyMeasurable dΦ (Measure.map addMap (ν.prod γ)) := by
        rw [hmap_add]; exact hvar_int.aestronglyMeasurable
      rw [← hmap_add, integral_map hadd_meas.aemeasurable hdΦ_sm]
      simp_rw [hdΦ_eq]
      rw [integral_smul, integral_prod _ hdΦ_prod]
    have hR : ∫ x, (σ * (P.orthoCoord h x - m)) • Φ x ∂P.gbmpMeasure =
        σ • ∫ y, ∫ u, (u - m) • g y u ∂γ ∂ν := by
      have heq : (fun x ↦ (σ * (P.orthoCoord h x - m)) • Φ x) =
          fun x ↦ (fun p : PathSpace P × ℝ ↦ σ • ((p.2 - m) • g p.1 p.2)) (T x) := by
        ext x
        simp only [T, g, smul_smul, hproj]
      have hsm_map : AEStronglyMeasurable
          (fun p : PathSpace P × ℝ ↦ σ • ((p.2 - m) • g p.1 p.2)) (P.gbmpMeasure.map T) := by
        rw [hmap_T]; exact (hcent_prod.smul σ).aestronglyMeasurable
      rw [heq, ← integral_map hT_meas.aemeasurable hsm_map, hmap_T, integral_smul,
        integral_prod _ hcent_prod]
    have hfib : ∫ y, ∫ u, (u - m) • g y u ∂γ ∂ν = ∫ y, ∫ u, deriv (g y) u ∂γ ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hprod_slices.1, hdprod_slices.1] with y hy hdy
      have hxf : Integrable (fun u ↦ (u - m) • g y u) γ :=
        integrable_sub_smul_of_differentiable m (g y) (hg_diff y) hy hdy
      exact (TauCeti.Probability.integral_sub_smul_eq_smul_integral_deriv_gaussianReal
        m 1 (g y) (hg_diff y) hxf hdy).trans (by dsimp only [γ]; simp)
    have hcent_gbmp :
        ∫ x, (σ * (P.orthoCoord h x - m)) • Φ x ∂P.gbmpMeasure =
          ∫ x, P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) • Φ x ∂P.gbmpMeasure -
            (σ * m) • ∫ x, Φ x ∂P.gbmpMeasure := by
      have heq_sub : (fun x ↦ (σ * (P.orthoCoord h x - m)) • Φ x) =
          fun x ↦ (σ * P.orthoCoord h x) • Φ x - (σ * m) • Φ x := by
        ext x; rw [← sub_smul]; congr 1; ring
      have hsmul_int : Integrable (fun x ↦ (σ * m) • Φ x) P.gbmpMeasure := hF_int.smul (σ * m)
      rw [heq_sub, integral_sub hfull_gbmp hsmul_int, integral_smul,
        integral_congr_ae hae_pwz]
    dsimp only [Φ, h] at hcent_gbmp ⊢
    rw [hL, ← hfib, ← hR, hcent_gbmp, hdrift_eq]

/-- Integrability of the PWZ-weighted functional in Theorem 3.4 (`\label{byparts-step1}`,
`main.tex` lines 614--636). -/
theorem integrable_pwz_smul_of_byparts
    (k₁ k₂ : P.SuppStar) (θ : P.CameronMartinSpace)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : PathSpace P → E)
    (hF_int : Integrable (fun x ↦ F (P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure)
    (hdiff : ∀ x : PathSpace P, DifferentiableAt ℝ (fun α : ℝ ↦
      F (P.gaussianPath k₁.toCameronMartinStar x +
        α • P.gaussianPath k₂.toCameronMartinStar
          (P.hadamardProd θ k₁.toCameronMartinStar).toPath)) 0)
    (hvar_int : Integrable (fun x ↦
      P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar x
        (P.hadamardProd θ k₁.toCameronMartinStar).toPath) P.gbmpMeasure) :
    Integrable (fun x ↦
      P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) •
        F (P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure :=
  (P.byparts_step1_core k₁ k₂ θ F hF_int hdiff hvar_int).1

/-- Theorem 3.4 (`\label{byparts-step1}`, `\eqref{eq:byparts-step1-show}`, `main.tex` lines
614--636): integration by parts formula for functionals in Gaussian paths on `C_{a,b}[0, T]`. -/
theorem byparts_step1
    (k₁ k₂ : P.SuppStar) (θ : P.CameronMartinSpace)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : PathSpace P → E)
    (hF_int : Integrable (fun x ↦ F (P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure)
    (hdiff : ∀ x : PathSpace P, DifferentiableAt ℝ (fun α : ℝ ↦
      F (P.gaussianPath k₁.toCameronMartinStar x +
        α • P.gaussianPath k₂.toCameronMartinStar
          (P.hadamardProd θ k₁.toCameronMartinStar).toPath)) 0)
    (hvar_int : Integrable (fun x ↦
      P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar x
        (P.hadamardProd θ k₁.toCameronMartinStar).toPath) P.gbmpMeasure) :
    ∫ x, P.firstVariation F k₁.toCameronMartinStar k₂.toCameronMartinStar x
        (P.hadamardProd θ k₁.toCameronMartinStar).toPath ∂P.gbmpMeasure =
      ∫ x, P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x) •
          F (P.gaussianPath k₁.toCameronMartinStar x) ∂P.gbmpMeasure -
        P.cameronMartinInner (P.hadamardProd θ k₂.toCameronMartinStar)
            (CameronMartinSpace.driftElem P) •
          ∫ x, F (P.gaussianPath k₁.toCameronMartinStar x) ∂P.gbmpMeasure :=
  (P.byparts_step1_core k₁ k₂ θ F hF_int hdiff hvar_int).2

end GBMPParams

/-! ### 6. Classical Wiener space `wienerUnitParams` and Erratum 1 counterexample -/

/-- Canonical classical Wiener space parameters `(T = 1, a = 0, b(t) = t)` on `[0, 1]`. -/
def wienerUnitParams : GBMPParams where
  T := 1
  hT := one_pos
  a := fun _ ↦ 0
  b := id
  ha_ac := (contDiffOn_const (c := (0 : ℝ))).absolutelyContinuousOnInterval
  ha_zero := rfl
  ha_L2 := by rw [show deriv (fun _ : ℝ ↦ (0 : ℝ)) = 0 by ext t; simp]; exact MemLp.zero
  ha_var := by
    rw [show (fun t : ℝ ↦ (deriv (fun _ : ℝ ↦ (0 : ℝ)) t) ^ 2 *
      |deriv (fun _ : ℝ ↦ (0 : ℝ)) t|) = 0 by ext t; simp]
    exact integrableOn_zero
  hb_c1 := contDiffOn_id
  hb_zero := rfl
  hb_deriv_pos t ht := by
    rw [derivWithin_id t (Icc 0 1) (uniqueDiffOn_Icc one_pos t ht)]
    exact one_pos

@[simp, grind =]
theorem wienerUnitParams_T : wienerUnitParams.T = 1 := by
  rfl

theorem wienerUnitParams_a : wienerUnitParams.a = fun _ ↦ 0 := by
  rfl

@[simp, grind =]
theorem wienerUnitParams_a_apply (t : ℝ) : wienerUnitParams.a t = 0 := by
  rfl

theorem wienerUnitParams_b : wienerUnitParams.b = id := by
  rfl

@[simp, grind =]
theorem wienerUnitParams_b_apply (t : ℝ) : wienerUnitParams.b t = t := by
  rfl

theorem wienerUnitParams_bDeriv {t : ℝ} (ht : t ∈ Icc 0 wienerUnitParams.T) :
    wienerUnitParams.bDeriv t = 1 := by
  rw [GBMPParams.bDeriv_apply, wienerUnitParams_b]
  exact derivWithin_id t (Icc 0 wienerUnitParams.T) (uniqueDiffOn_Icc wienerUnitParams.hT t ht)

@[simp, grind =]
theorem wienerUnitParams_driftElem :
    GBMPParams.CameronMartinSpace.driftElem wienerUnitParams = 0 := by
  ext t
  simp

/-- Midpoint time `1 / 2 ∈ [0, 1]` for `wienerUnitParams`. -/
noncomputable def wienerUnitParams_halfTime : wienerUnitParams.TimeInterval :=
  ⟨1 / 2, by norm_num, by norm_num [wienerUnitParams_T]⟩

@[simp, grind =]
theorem coe_wienerUnitParams_halfTime : (wienerUnitParams_halfTime : ℝ) = 1 / 2 := by
  rfl

/-- Exact marginal law `x(t) ~ \mathcal{N}(0, t)` on `wienerUnitParams`. -/
theorem wienerUnitParams_hasLaw_eval (t : wienerUnitParams.TimeInterval) :
    HasLaw (PathSpace.eval t) (gaussianReal 0 ⟨t.1, t.2.1⟩) wienerUnitParams.gbmpMeasure := by
  have h := wienerUnitParams.hasLaw_eval_gbmpMeasure t
  have hb : wienerUnitParams.bNNReal t = ⟨t.1, t.2.1⟩ := by
    ext; rw [GBMPParams.coe_bNNReal, wienerUnitParams_b_apply]; rfl
  simpa [wienerUnitParams_a_apply, hb] using h

/-- Exact terminal marginal law `x(1) ~ \mathcal{N}(0, 1)` on `wienerUnitParams`. -/
theorem wienerUnitParams_hasLaw_eval_endTime :
    HasLaw (PathSpace.eval wienerUnitParams.endTime) (gaussianReal 0 1)
      wienerUnitParams.gbmpMeasure := by
  have h := wienerUnitParams_hasLaw_eval wienerUnitParams.endTime
  have heq : (⟨(wienerUnitParams.endTime : ℝ), wienerUnitParams.endTime.2.1⟩ : ℝ≥0) = 1 := by
    ext; simp [GBMPParams.coe_endTime, wienerUnitParams_T]
  rwa [heq] at h

private lemma integrable_exp_neg_two_sqrt :
    Integrable (fun u : ℝ ↦ Real.exp (-2 * Real.sqrt (u ^ 2 + 1))) volume := by
  have hpos : IntegrableOn (fun u : ℝ ↦ Real.exp (-2 * Real.sqrt (u ^ 2 + 1))) (Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have hle : u ≤ Real.sqrt (u ^ 2 + 1) :=
      (Real.sqrt_sq hu.out.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    linarith
  have hneg : IntegrableOn (fun u : ℝ ↦ Real.exp (-2 * Real.sqrt (u ^ 2 + 1))) (Iic 0) volume := by
    have hcomp : IntegrableOn (fun u : ℝ ↦ Real.exp (-2 * Real.sqrt ((-u) ^ 2 + 1)))
        (Neg.neg ⁻¹' Iic 0) volume := by
      rw [show (Neg.neg ⁻¹' Iic (0 : ℝ)) = Ici 0 by ext u; simp]
      simp_rw [neg_sq]
      exact hpos.congr_set_ae Ioi_ae_eq_Ici.symm
    exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mp hcomp
  rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from (Iic_union_Ioi).symm]
  exact hneg.union hpos

private lemma lintegral_cos_phase_erratum_top (φ : ℝ) (hφ_nn : 0 ≤ φ) :
    ∫⁻ u : ℝ, ENNReal.ofReal (max (Real.cos (u - φ) *
        gaussianPDFReal 0 1 u *
          Real.exp ((u + 3) ^ 2 / 2 - 2 * Real.sqrt ((u + 3) ^ 2 + 1))) 0) = ⊤ := by
  let I (n : ℕ) : Set ℝ :=
    Icc (2 * Real.pi * n + φ - Real.pi / 3) (2 * Real.pi * n + φ + Real.pi / 3)
  let c : ℝ := (1 / 2 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹
  have hc_pos : 0 < c := by positivity
  have hI_meas (n : ℕ) : MeasurableSet (I n) := measurableSet_Icc
  have hI_disj : Pairwise (fun m n ↦ Disjoint (I m) (I n)) := by
    have haux : ∀ a b : ℕ, a < b → Disjoint (I a) (I b) := fun a b hab ↦ by
      refine Set.disjoint_left.mpr fun x hxa hxb ↦ ?_
      have ha_le : (a : ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt hab
      have hgap : 2 * Real.pi * (a : ℝ) + φ + Real.pi / 3 <
          2 * Real.pi * (b : ℝ) + φ - Real.pi / 3 := by
        nlinarith [Real.pi_pos]
      linarith [hxa.2, hxb.1]
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · exact haux m n hlt
    · exact (haux n m hlt).symm
  have h_bound : ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (c * (2 * Real.pi / 3)) ≤
        ∫⁻ u in I n, ENNReal.ofReal (max (Real.cos (u - φ) *
          gaussianPDFReal 0 1 u *
            Real.exp ((u + 3) ^ 2 / 2 - 2 * Real.sqrt ((u + 3) ^ 2 + 1))) 0) := by
    intro n hn
    have hvol : volume (I n) = ENNReal.ofReal (2 * Real.pi / 3) := by
      rw [Real.volume_Icc]
      congr 1; ring
    have hpt : ∀ u ∈ I n, ENNReal.ofReal c ≤
        ENNReal.ofReal (max (Real.cos (u - φ) * gaussianPDFReal 0 1 u *
          Real.exp ((u + 3) ^ 2 / 2 - 2 * Real.sqrt ((u + 3) ^ 2 + 1))) 0) := by
      intro u hu
      have hu4 : 4 ≤ u := by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have h2pi : 2 * Real.pi ≤ 2 * Real.pi * (n : ℝ) :=
          le_mul_of_one_le_right (by positivity) hn1
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        linarith [hu.1]
      have hcos : 1 / 2 ≤ Real.cos (u - φ) := by
        let t := u - φ - 2 * Real.pi * n
        have ht_bd : |t| ≤ Real.pi / 3 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hper : Real.cos (u - φ) = Real.cos t := by
          rw [show u - φ = t + (n : ℝ) * (2 * Real.pi) by dsimp only [t]; ring,
            Real.cos_add_nat_mul_two_pi]
        rw [hper, ← Real.cos_abs t, ← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg t, ht_bd.trans (by linarith [Real.pi_pos])⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ht_bd
      have hexp_ge : 1 ≤ gaussianPDFReal 0 1 u * Real.sqrt (2 * Real.pi) *
          Real.exp ((u + 3) ^ 2 / 2 - 2 * Real.sqrt ((u + 3) ^ 2 + 1)) := by
        rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_comm _ (Real.sqrt (2 * Real.pi)),
          ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr Real.two_pi_pos), one_mul,
          ← Real.exp_add]
        refine Real.one_le_exp ?_
        have hsq : Real.sqrt ((u + 3) ^ 2 + 1) ≤ u + 4 := by
          refine Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
        linarith
      have hprod : c ≤ Real.cos (u - φ) * gaussianPDFReal 0 1 u *
          Real.exp ((u + 3) ^ 2 / 2 - 2 * Real.sqrt ((u + 3) ^ 2 + 1)) := by
        have hpdf_eq : gaussianPDFReal 0 1 u *
            Real.exp ((u + 3) ^ 2 / 2 - 2 * Real.sqrt ((u + 3) ^ 2 + 1)) =
            (Real.sqrt (2 * Real.pi))⁻¹ * (gaussianPDFReal 0 1 u * Real.sqrt (2 * Real.pi) *
              Real.exp ((u + 3) ^ 2 / 2 - 2 * Real.sqrt ((u + 3) ^ 2 + 1))) := by
          have hs : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr Real.two_pi_pos
          field_simp
        rw [mul_assoc, hpdf_eq]
        calc c = (1 / 2 : ℝ) * ((Real.sqrt (2 * Real.pi))⁻¹ * 1) := by dsimp only [c]; ring
          _ ≤ Real.cos (u - φ) * ((Real.sqrt (2 * Real.pi))⁻¹ *
                (gaussianPDFReal 0 1 u * Real.sqrt (2 * Real.pi) *
                  Real.exp ((u + 3) ^ 2 / 2 - 2 * Real.sqrt ((u + 3) ^ 2 + 1)))) :=
              mul_le_mul hcos (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
                (by positivity) (by linarith [hcos])
      exact ENNReal.ofReal_le_ofReal (hprod.trans (le_max_left _ _))
    refine le_trans ?_ (setLIntegral_mono' (hI_meas n) hpt)
    rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul hc_pos.le]
  have hsum_top :
      (∑' _ : {n : ℕ // 1 ≤ n}, ENNReal.ofReal (c * (2 * Real.pi / 3))) = ⊤ :=
    ENNReal.tsum_const_eq_top_of_ne_zero
      (ENNReal.ofReal_pos.mpr (mul_pos hc_pos (by positivity))).ne'
  have hle_union :
      (∑' _ : {n : ℕ // 1 ≤ n}, ENNReal.ofReal (c * (2 * Real.pi / 3))) ≤
        ∫⁻ u in ⋃ n : {n : ℕ // 1 ≤ n}, I n.1,
          ENNReal.ofReal (max (Real.cos (u - φ) * gaussianPDFReal 0 1 u *
            Real.exp ((u + 3) ^ 2 / 2 - 2 * Real.sqrt ((u + 3) ^ 2 + 1))) 0) := by
    rw [lintegral_iUnion (fun n ↦ hI_meas n.1)
      (fun m n hmn ↦ hI_disj (fun h ↦ hmn (Subtype.ext h)))]
    exact tsum_le_tsum fun n ↦ h_bound n.1 n.2
  exact top_unique (hsum_top ▸ hle_union.trans
    (le_of_le_of_eq (lintegral_mono_set (subset_univ _)) (setLIntegral_univ _)))

/-- Erratum 1 counterexample (`main.tex` lines 583--600): on classical Wiener space
`wienerUnitParams` with `k₁ = k₂ = varSupp`, `θ = 3 • varElem`, and both the nonnegative
functional `F₀(x) = exp(x(1)² / 2 - 2√(x(1)² + 1))` and the oscillatory signed functional
`F₁(x) = cos(x(1)) F₀(x)`, `F_i(\mathcal{Z}_{k₁}(x, ·))` is `μ`-integrable, yet both the
translated functional and the exponentially weighted right-hand side fail to be integrable (and for
`F₁`, both positive and negative parts after translation have `∫⁻ = ⊤`). -/
theorem translation_Z_erratum_counterexample :
    let P := wienerUnitParams
    let k₁ := GBMPParams.SuppStar.varSupp P
    let k₂ := GBMPParams.SuppStar.varSupp P
    let θ := (3 : ℝ) • GBMPParams.CameronMartinSpace.varElem P
    let F₀ : PathSpace P → ℝ := fun x ↦
      Real.exp ((PathSpace.eval P.endTime x) ^ 2 / 2 -
        2 * Real.sqrt ((PathSpace.eval P.endTime x) ^ 2 + 1))
    let F₁ : PathSpace P → ℝ := fun x ↦
      Real.cos (PathSpace.eval P.endTime x) * F₀ x
    Integrable (fun x ↦ F₀ (P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure ∧
    ¬ Integrable (fun x ↦ F₀ (P.gaussianPath k₁.toCameronMartinStar x +
      P.gaussianPath k₂.toCameronMartinStar
        (P.hadamardProd θ k₁.toCameronMartinStar).toPath)) P.gbmpMeasure ∧
    ¬ Integrable (fun x ↦
      Real.exp (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x)) *
        F₀ (P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure ∧
    Integrable (fun x ↦ F₁ (P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure ∧
    (∫⁻ x, ENNReal.ofReal (max (F₁ (P.gaussianPath k₁.toCameronMartinStar x +
      P.gaussianPath k₂.toCameronMartinStar
        (P.hadamardProd θ k₁.toCameronMartinStar).toPath)) 0) ∂P.gbmpMeasure = ⊤) ∧
    (∫⁻ x, ENNReal.ofReal (max (-F₁ (P.gaussianPath k₁.toCameronMartinStar x +
      P.gaussianPath k₂.toCameronMartinStar
        (P.hadamardProd θ k₁.toCameronMartinStar).toPath)) 0) ∂P.gbmpMeasure = ⊤) ∧
    ¬ Integrable (fun x ↦ F₁ (P.gaussianPath k₁.toCameronMartinStar x +
      P.gaussianPath k₂.toCameronMartinStar
        (P.hadamardProd θ k₁.toCameronMartinStar).toPath)) P.gbmpMeasure ∧
    ¬ Integrable (fun x ↦
      Real.exp (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x)) *
        F₁ (P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure := by
  intro P k₁ k₂ θ F₀ F₁
  let shifted : PathSpace P → PathSpace P := fun x ↦
    P.gaussianPath k₁.toCameronMartinStar x +
      P.gaussianPath k₂.toCameronMartinStar (P.hadamardProd θ k₁.toCameronMartinStar).toPath
  have hk1 : k₁.toCameronMartinStar = GBMPParams.CameronMartinStar.varStar P :=
    GBMPParams.SuppStar.toStar_varSupp
  have hZ1 (x : PathSpace P) : P.gaussianPath k₁.toCameronMartinStar x = x := by
    rw [hk1, P.gaussianPath_varStar]
  have hshift_eval (x : PathSpace P) :
      PathSpace.eval P.endTime (shifted x) = PathSpace.eval P.endTime x + 3 := by
    dsimp only [shifted]
    rw [hZ1, hk1, P.gaussianPath_varStar, P.hadamardProd_varStar]
    dsimp only [θ]
    rw [GBMPParams.CameronMartinSpace.toPath_smul, PathSpace.eval_add, PathSpace.eval_smul,
      GBMPParams.CameronMartinSpace.toPath_varElem, PathSpace.eval_varPath,
      GBMPParams.coe_endTime, wienerUnitParams_b_apply, wienerUnitParams_T, mul_one]
  let f₀ : ℝ → ℝ := fun u ↦ Real.exp (u ^ 2 / 2 - 2 * Real.sqrt (u ^ 2 + 1))
  have hf0_meas : Measurable f₀ :=
    Real.continuous_exp.measurable.comp
      (((measurable_id.pow_const 2).div_const 2).sub
        (measurable_const.mul (Real.continuous_sqrt.measurable.comp
          ((measurable_id.pow_const 2).add_const 1))))
  have hf0_int_g : Integrable f₀ (gaussianReal 0 1) := by
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero]
    have heq : (fun u : ℝ ↦ gaussianPDFReal 0 1 u • f₀ u) =
        fun u ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2 * Real.sqrt (u ^ 2 + 1)) := by
      ext u
      rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one, mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [heq]
    exact integrable_exp_neg_two_sqrt.const_mul _
  have hF0_base : Integrable F₀ P.gbmpMeasure :=
    wienerUnitParams_hasLaw_eval_endTime.integrable_comp hf0_int_g
  have hF0_int :
      Integrable (fun x ↦ F₀ (P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure := by
    simp_rw [hZ1]; exact hF0_base
  have hF1_base : Integrable F₁ P.gbmpMeasure := by
    have hsm : AEStronglyMeasurable F₁ P.gbmpMeasure :=
      ((Real.continuous_cos.measurable.comp (PathSpace.measurable_eval P.endTime)).mul
        (hf0_meas.comp (PathSpace.measurable_eval P.endTime))).aestronglyMeasurable
    refine hF0_base.mono' hsm (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [F₁, F₀]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hF1_int :
      Integrable (fun x ↦ F₁ (P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure := by
    simp_rw [hZ1]; exact hF1_base
  have hpos_part_eq (s : ℝ) :
      ∫⁻ x, ENNReal.ofReal (max (s * Real.cos (PathSpace.eval P.endTime (shifted x)) *
          f₀ (PathSpace.eval P.endTime (shifted x))) 0) ∂P.gbmpMeasure =
        ∫⁻ u, ENNReal.ofReal (max (s * Real.cos (u + 3) * gaussianPDFReal 0 1 u *
          Real.exp ((u + 3) ^ 2 / 2 - 2 * Real.sqrt ((u + 3) ^ 2 + 1))) 0) := by
    let ψ : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (max (s * Real.cos (u + 3) * f₀ (u + 3)) 0)
    have hψ_meas : Measurable ψ :=
      ENNReal.measurable_ofReal.comp
        ((((measurable_const.mul (Real.continuous_cos.measurable.comp
            (measurable_id.add_const 3))).mul (hf0_meas.comp (measurable_id.add_const 3))).max
          measurable_const))
    have h1 :
        ∫⁻ x, ENNReal.ofReal (max (s * Real.cos (PathSpace.eval P.endTime (shifted x)) *
            f₀ (PathSpace.eval P.endTime (shifted x))) 0) ∂P.gbmpMeasure =
          ∫⁻ x, ψ (PathSpace.eval P.endTime x) ∂P.gbmpMeasure :=
      lintegral_congr fun x ↦ by dsimp only [ψ]; rw [hshift_eval]
    rw [h1, wienerUnitParams_hasLaw_eval_endTime.lintegral_comp hψ_meas.aemeasurable,
      gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hψ_meas]
    refine lintegral_congr fun u ↦ ?_
    rw [Pi.mul_apply, gaussianPDF]
    dsimp only [ψ, f₀]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 u),
      mul_max_of_nonneg _ _ (gaussianPDFReal_nonneg 0 1 u), mul_zero]
    congr 2; ring
  have hF1_pos_top :
      ∫⁻ x, ENNReal.ofReal (max (F₁ (shifted x)) 0) ∂P.gbmpMeasure = ⊤ := by
    have h1 := hpos_part_eq 1
    have hcos_eq (u : ℝ) : 1 * Real.cos (u + 3) = Real.cos (u - (2 * Real.pi - 3)) := by
      rw [one_mul, show u + 3 = (u - (2 * Real.pi - 3)) + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
    simp_rw [hcos_eq] at h1
    simpa only [F₁, F₀, f₀, one_mul] using
      h1.trans (lintegral_cos_phase_erratum_top (2 * Real.pi - 3)
        (by linarith [Real.pi_gt_three]))
  have hF1_neg_top :
      ∫⁻ x, ENNReal.ofReal (max (-F₁ (shifted x)) 0) ∂P.gbmpMeasure = ⊤ := by
    have h1 := hpos_part_eq (-1)
    have hcos_eq (u : ℝ) : (-1) * Real.cos (u + 3) = Real.cos (u - (Real.pi - 3)) := by
      rw [show u - (Real.pi - 3) = (u + 3) - Real.pi by ring, Real.cos_sub_pi]; ring
    simp_rw [hcos_eq] at h1
    have heq : (fun x ↦ ENNReal.ofReal (max (-F₁ (shifted x)) 0)) =
        fun x ↦ ENNReal.ofReal (max ((-1) * Real.cos (PathSpace.eval P.endTime (shifted x)) *
          f₀ (PathSpace.eval P.endTime (shifted x))) 0) := by
      ext x; simp only [F₁, F₀, f₀]; ring_nf
    rw [heq]
    exact h1.trans (lintegral_cos_phase_erratum_top (Real.pi - 3) (by linarith [Real.pi_gt_three]))
  have hF1_not_int : ¬ Integrable (fun x ↦ F₁ (shifted x)) P.gbmpMeasure := by
    intro h
    have hfin := h.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at hfin
    have hle : ∫⁻ x, ENNReal.ofReal (max (F₁ (shifted x)) 0) ∂P.gbmpMeasure ≤
        ∫⁻ x, ENNReal.ofReal ‖F₁ (shifted x)‖ ∂P.gbmpMeasure := by
      refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_eq_abs]
      exact max_le (le_abs_self _) (abs_nonneg _)
    rw [hF1_pos_top] at hle
    exact not_top_lt (hle.trans_lt hfin)
  have hF0_not_int : ¬ Integrable (fun x ↦ F₀ (shifted x)) P.gbmpMeasure := by
    intro h
    have hfin := h.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at hfin
    have hle : ∫⁻ x, ENNReal.ofReal (max (F₁ (shifted x)) 0) ∂P.gbmpMeasure ≤
        ∫⁻ x, ENNReal.ofReal ‖F₀ (shifted x)‖ ∂P.gbmpMeasure := by
      refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
      dsimp only [F₁, F₀]
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact max_le (mul_le_of_le_one_left (Real.exp_pos _).le (Real.cos_le_one _))
        (Real.exp_pos _).le
    rw [hF1_pos_top] at hle
    exact not_top_lt (hle.trans_lt hfin)
  have hF0_rhs_not_int : ¬ Integrable (fun x ↦
      Real.exp (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x)) *
        F₀ (P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure := fun h ↦
    hF0_not_int ((P.translation_Z_integrable_iff k₁ k₂ θ F₀).mpr h)
  have hF1_rhs_not_int : ¬ Integrable (fun x ↦
      Real.exp (P.pwzIntegral θ (P.gaussianPath k₂.toCameronMartinStar x)) *
        F₁ (P.gaussianPath k₁.toCameronMartinStar x)) P.gbmpMeasure := fun h ↦
    hF1_not_int ((P.translation_Z_integrable_iff k₁ k₂ θ F₁).mpr h)
  exact ⟨hF0_int, hF0_not_int, hF0_rhs_not_int, hF1_int, hF1_pos_top, hF1_neg_top,
    hF1_not_int, hF1_rhs_not_int⟩

end Papers.arxiv_2104_06542
