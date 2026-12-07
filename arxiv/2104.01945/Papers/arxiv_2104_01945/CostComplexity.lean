module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terrence Alsup, Luca Venturi, Benjamin
   Peherstorfer, "Multilevel Stein variational gradient descent with applications to Bayesian
   inverse problems", arXiv:2104.01945, https://arxiv.org/abs/2104.01945. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01945.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Density

/-!
# Cost Complexity of Continuous Single-Level and Multilevel SVGD

This module formalizes the cost-complexity assumptions, the three-measure Kullback–Leibler
triangle-like identity with remainder, the high-fidelity truncation level choice, and the
continuous-time mean-field cost complexity bounds for single-level SVGD and multilevel SVGD
(MLSVGD) from Section 3.2, Section 3.3, and Appendix C of Alsup, Venturi, and Peherstorfer
(`arXiv:2104.01945v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2104.01945».IsCostBounded`, `Papers.«arxiv-2104.01945».IsBiasConvergent`,
  `Papers.«arxiv-2104.01945».IsSVGDContracting`, `Papers.«arxiv-2104.01945».IsMLBiasConvergent`,
  `Papers.«arxiv-2104.01945».IsMLBiasConvergentFromOne`: geometric cost growth, fidelity bias
  decay, exponential SVGD Kullback–Leibler contraction, and consecutive-level bias decay.
* `Papers.«arxiv-2104.01945».klRemainder`, `Papers.«arxiv-2104.01945».klRemainderDensity`,
  `Papers.«arxiv-2104.01945».klDiv_triangle_with_remainder`,
  `Papers.«arxiv-2104.01945».klRemainder_eq_klRemainderDensity`,
  `Papers.«arxiv-2104.01945».klDiv_triangle_with_density_remainder`: three-measure
  Kullback–Leibler decomposition with remainder and its `σ`-finite density representation.
* `Papers.«arxiv-2104.01945».highFidelityLevel`,
  `Papers.«arxiv-2104.01945».one_le_highFidelityLevel`,
  `Papers.«arxiv-2104.01945».highFidelityLevel_le`,
  `Papers.«arxiv-2104.01945».rpow_neg_highFidelityLevel_le`,
  `Papers.«arxiv-2104.01945».rpow_gamma_highFidelityLevel_le`,
  `Papers.«arxiv-2104.01945».sum_Icc_rpow_le`: high-fidelity level selection and geometric cost
  summation bounds.
* `Papers.«arxiv-2104.01945».singleLevelSVGD_cost_complexity`,
  `Papers.«arxiv-2104.01945».singleLevelSVGD_cost_complexity_unconditional`: single-level SVGD
  computational cost complexity bounds.
* `Papers.«arxiv-2104.01945».mlsvgd_cost_complexity`,
  `Papers.«arxiv-2104.01945».mlsvgd_cost_complexity_general_init`,
  `Papers.«arxiv-2104.01945».mlsvgd_cost_complexity_convergent_remainder`,
  `Papers.«arxiv-2104.01945».mlsvgd_cost_complexity_convergent_remainder_general_init`: continuous
  multilevel SVGD cost complexity bounds under bounded and geometrically decaying remainders.

## Source correspondence

* `arXiv:2104.01945v1`, Section 3.2: cost growth (Assumption 1), fidelity bias decay
  (Assumption 2), and exponential SVGD KL contraction (Assumption 3).
* `arXiv:2104.01945v1`, Section 3.3: consecutive-level bias decay (Assumption 4), single-level
  SVGD cost complexity (Proposition 1, repaired Eq. (7), level choice Eq. (9)), KL triangle
  decomposition (Eq. (12), Eq. (13)), bounded-remainder MLSVGD cost complexity (Proposition 2),
  and fast-remainder MLSVGD cost complexity (Proposition 3, Eq. (24)).
* `arXiv:2104.01945v1`, Appendix C: three-measure Kullback–Leibler identity with remainder.
-/

public section

open MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2104_01945

/-! ### Assumptions for cost complexity analysis -/

section Assumptions

/-- Geometric growth bound on per-level density evaluation costs `c l ≤ c₀ * s ^ (γ * l)` for
all `1 ≤ l`, with `0 < c₀`, `1 < s`, and `0 < γ`. -/
@[expose] def IsCostBounded (c : ℕ → ℝ) (c₀ s γ : ℝ) : Prop :=
  0 < c₀ ∧ 1 < s ∧ 0 < γ ∧ ∀ l : ℕ, 1 ≤ l → 0 ≤ c l ∧ c l ≤ c₀ * s ^ (γ * (l : ℝ))

/-- Uniform initial Kullback–Leibler bound `klDiv μ₀ (πseq l) ≤ k₀` and geometric target bias
decay `klDiv (πseq l) πtar ≤ k₁ * s ^ (-α * l)` for all `1 ≤ l`, with `1 < s` and
`0 < α, k₀, k₁`. -/
@[expose] def IsBiasConvergent {Θ : Type*} [MeasurableSpace Θ] (μ₀ : ProbabilityMeasure Θ)
    (πseq : ℕ → ProbabilityMeasure Θ) (πtar : ProbabilityMeasure Θ) (s α k₀ k₁ : ℝ) : Prop :=
  1 < s ∧ 0 < α ∧ 0 < k₀ ∧ 0 < k₁ ∧
    ∀ l : ℕ, 1 ≤ l →
      InformationTheory.klDiv (μ₀ : Measure Θ) (πseq l) ≤ ENNReal.ofReal k₀ ∧
        InformationTheory.klDiv (πseq l : Measure Θ) πtar ≤
          ENNReal.ofReal (k₁ * s ^ (-α * (l : ℝ)))

/-- Uniform exponential Kullback–Leibler contraction of the level-`l` SVGD flow toward `πseq l`
at rate `0 < lam` for all `1 ≤ l` and `0 ≤ t`. -/
@[expose] def IsSVGDContracting {Θ : Type*} [MeasurableSpace Θ]
    (flow : ℕ → ℝ → ProbabilityMeasure Θ → ProbabilityMeasure Θ)
    (πseq : ℕ → ProbabilityMeasure Θ) (lam : ℝ) : Prop :=
  0 < lam ∧
    ∀ (l : ℕ) (t : ℝ) (ν₀ : ProbabilityMeasure Θ), 1 ≤ l → 0 ≤ t →
      InformationTheory.klDiv (flow l t ν₀ : Measure Θ) (πseq l) ≤
        ENNReal.ofReal (Real.exp (-lam * t)) *
          InformationTheory.klDiv (ν₀ : Measure Θ) (πseq l)

/-- Geometric Kullback–Leibler decay between consecutive levels `πseq (l - 1)` and `πseq l`
for all `1 ≤ l`, with `1 < s`, `0 < α`, and `0 < k₂`. -/
@[expose] def IsMLBiasConvergent {Θ : Type*} [MeasurableSpace Θ]
    (πseq : ℕ → ProbabilityMeasure Θ) (s α k₂ : ℝ) : Prop :=
  1 < s ∧ 0 < α ∧ 0 < k₂ ∧
    ∀ l : ℕ, 1 ≤ l →
      InformationTheory.klDiv (πseq (l - 1) : Measure Θ) (πseq l) ≤
        ENNReal.ofReal (k₂ * s ^ (-α * (l : ℝ)))

/-- Geometric Kullback–Leibler decay between consecutive levels `πseq (l - 1)` and `πseq l`
for all `2 ≤ l`, used when `πseq 0` is not anchored to `μ₀`. -/
@[expose] def IsMLBiasConvergentFromOne {Θ : Type*} [MeasurableSpace Θ]
    (πseq : ℕ → ProbabilityMeasure Θ) (s α k₂ : ℝ) : Prop :=
  1 < s ∧ 0 < α ∧ 0 < k₂ ∧
    ∀ l : ℕ, 2 ≤ l →
      InformationTheory.klDiv (πseq (l - 1) : Measure Θ) (πseq l) ≤
        ENNReal.ofReal (k₂ * s ^ (-α * (l : ℝ)))

end Assumptions

/-! ### Three-measure Kullback–Leibler identity with remainder -/

section KLTriangleRemainder

/-- Three-measure Kullback–Leibler remainder
`∫ x, llr ρ₁ ρ₂ x ∂ρ₀ - ∫ x, llr ρ₁ ρ₂ x ∂ρ₁`. -/
noncomputable def klRemainder {Θ : Type*} [MeasurableSpace Θ]
    (ρ₀ ρ₁ ρ₂ : Measure Θ) : ℝ :=
  ∫ x, llr ρ₁ ρ₂ x ∂ρ₀ - ∫ x, llr ρ₁ ρ₂ x ∂ρ₁

/-- Definitional formula for `klRemainder`. -/
theorem klRemainder_def {Θ : Type*} [MeasurableSpace Θ] (ρ₀ ρ₁ ρ₂ : Measure Θ) :
    klRemainder ρ₀ ρ₁ ρ₂ =
      ∫ x, llr ρ₁ ρ₂ x ∂ρ₀ - ∫ x, llr ρ₁ ρ₂ x ∂ρ₁ := by
  rfl

/-- Density representation of the three-measure Kullback–Leibler remainder with respect to a
reference measure `ξ`: `∫ x, (p₀ x - p₁ x) * Real.log (p₁ x / p₂ x) ∂ξ`. -/
noncomputable def klRemainderDensity {Θ : Type*} [MeasurableSpace Θ]
    (ξ : Measure Θ) (p₀ p₁ p₂ : Θ → ℝ) : ℝ :=
  ∫ x, (p₀ x - p₁ x) * Real.log (p₁ x / p₂ x) ∂ξ

/-- Definitional formula for `klRemainderDensity`. -/
theorem klRemainderDensity_def {Θ : Type*} [MeasurableSpace Θ]
    (ξ : Measure Θ) (p₀ p₁ p₂ : Θ → ℝ) :
    klRemainderDensity ξ p₀ p₁ p₂ =
      ∫ x, (p₀ x - p₁ x) * Real.log (p₁ x / p₂ x) ∂ξ := by
  rfl

/-- Three-measure Kullback–Leibler decomposition for probability measures `ρ₀ ≪ ρ₁ ≪ ρ₂`:
`(klDiv ρ₀ ρ₂).toReal = (klDiv ρ₀ ρ₁).toReal + (klDiv ρ₁ ρ₂).toReal + klRemainder ρ₀ ρ₁ ρ₂`. -/
theorem klDiv_triangle_with_remainder {Θ : Type*} [MeasurableSpace Θ]
    {ρ₀ ρ₁ ρ₂ : Measure Θ} [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ₁]
    [IsProbabilityMeasure ρ₂]
    (h01 : ρ₀ ≪ ρ₁) (h12 : ρ₁ ≪ ρ₂)
    (hint01 : Integrable (llr ρ₀ ρ₁) ρ₀)
    (hint12 : Integrable (llr ρ₁ ρ₂) ρ₁)
    (hint012 : Integrable (llr ρ₁ ρ₂) ρ₀) :
    (InformationTheory.klDiv ρ₀ ρ₂).toReal =
      (InformationTheory.klDiv ρ₀ ρ₁).toReal +
        (InformationTheory.klDiv ρ₁ ρ₂).toReal +
        klRemainder ρ₀ ρ₁ ρ₂ := by
  rw [klRemainder_def]
  exact InformationTheory.toReal_klDiv_eq_add_integral_llr_sub
    h01 h12 (by simp) hint01 hint12 hint012

private lemma ac_withDensity_ofReal_of_ae_pos {Θ : Type*} [MeasurableSpace Θ]
    {ξ : Measure Θ} {q : Θ → ℝ} (hq : Measurable q) (hq_pos : ∀ᵐ x ∂ξ, 0 < q x) :
    ξ ≪ ξ.withDensity (fun x ↦ ENNReal.ofReal (q x)) :=
  withDensity_absolutelyContinuous' hq.ennreal_ofReal.aemeasurable
    (hq_pos.mono fun _ hx ↦ (ENNReal.ofReal_pos.mpr hx).ne')

/-- Identification of `klRemainder ρ₀ ρ₁ ρ₂` with `klRemainderDensity ξ p₀ p₁ p₂` when
`ρ₀, ρ₁, ρ₂` have densities `p₀ ≥ 0`, `p₁ > 0`, `p₂ > 0` with respect to a `σ`-finite measure
`ξ`. -/
theorem klRemainder_eq_klRemainderDensity {Θ : Type*} [MeasurableSpace Θ]
    {ξ : Measure Θ} [SigmaFinite ξ] {ρ₀ ρ₁ ρ₂ : Measure Θ} [IsProbabilityMeasure ρ₁]
    {p₀ p₁ p₂ : Θ → ℝ}
    (hρ₀ : ρ₀ = ξ.withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hρ₁ : ρ₁ = ξ.withDensity (fun x ↦ ENNReal.ofReal (p₁ x)))
    (hρ₂ : ρ₂ = ξ.withDensity (fun x ↦ ENNReal.ofReal (p₂ x)))
    (hp₀ : Measurable p₀) (hp₁ : Measurable p₁) (hp₂ : Measurable p₂)
    (hp₀_nn : 0 ≤ᵐ[ξ] p₀) (hp₁_pos : ∀ᵐ x ∂ξ, 0 < p₁ x) (hp₂_pos : ∀ᵐ x ∂ξ, 0 < p₂ x)
    (hint12 : Integrable (llr ρ₁ ρ₂) ρ₁)
    (hint012 : Integrable (fun x ↦ p₀ x * Real.log (p₁ x / p₂ x)) ξ) :
    klRemainder ρ₀ ρ₁ ρ₂ = klRemainderDensity ξ p₀ p₁ p₂ := by
  have hξρ₁ : ξ ≪ ρ₁ := hρ₁ ▸ ac_withDensity_ofReal_of_ae_pos hp₁ hp₁_pos
  have hξρ₂ : ξ ≪ ρ₂ := hρ₂ ▸ ac_withDensity_ofReal_of_ae_pos hp₂ hp₂_pos
  have hρ₀ξ : ρ₀ ≪ ξ := hρ₀ ▸ withDensity_absolutelyContinuous ξ _
  have hρ₁ξ : ρ₁ ≪ ξ := hρ₁ ▸ withDensity_absolutelyContinuous ξ _
  have h_right :
      ρ₁.rnDeriv (ξ.withDensity fun x ↦ ENNReal.ofReal (p₂ x)) =ᵐ[ξ]
        fun x ↦ (ENNReal.ofReal (p₂ x))⁻¹ * ρ₁.rnDeriv ξ x :=
    Measure.rnDeriv_withDensity_right_of_absolutelyContinuous hρ₁ξ
      hp₂.ennreal_ofReal.aemeasurable (hp₂_pos.mono fun _ hx ↦ (ENNReal.ofReal_pos.mpr hx).ne')
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have h_left : ρ₁.rnDeriv ξ =ᵐ[ξ] fun x ↦ ENNReal.ofReal (p₁ x) := by
    rw [hρ₁]; exact Measure.rnDeriv_withDensity ξ hp₁.ennreal_ofReal
  have hllr_ξ : llr ρ₁ ρ₂ =ᵐ[ξ] fun x ↦ Real.log (p₁ x / p₂ x) := by
    filter_upwards [h_right, h_left, hp₁_pos, hp₂_pos] with x hxr hxl hp1 hp2
    rw [llr_def, hρ₂]
    dsimp only
    rw [hxr, hxl, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hp2.le, ENNReal.toReal_ofReal hp1.le, inv_mul_eq_div]
  have hllr_ρ₀ : llr ρ₁ ρ₂ =ᵐ[ρ₀] fun x ↦ Real.log (p₁ x / p₂ x) := hρ₀ξ.ae_le hllr_ξ
  have hllr_ρ₁ : llr ρ₁ ρ₂ =ᵐ[ρ₁] fun x ↦ Real.log (p₁ x / p₂ x) := hρ₁ξ.ae_le hllr_ξ
  have hint12_ξ : Integrable (fun x ↦ p₁ x * Real.log (p₁ x / p₂ x)) ξ := by
    have h1 := (integrable_congr hllr_ρ₁).1 hint12
    rw [hρ₁, TauCeti.Probability.integrable_withDensity_ofReal_iff hp₁.aemeasurable
      (hp₁_pos.mono fun _ h ↦ h.le)] at h1
    simpa only [smul_eq_mul] using h1
  have hint_eq₀ : ∫ x, llr ρ₁ ρ₂ x ∂ρ₀ = ∫ x, p₀ x * Real.log (p₁ x / p₂ x) ∂ξ := by
    rw [integral_congr_ae hllr_ρ₀, hρ₀,
      TauCeti.Probability.integral_withDensity_ofReal hp₀.aemeasurable hp₀_nn]
    simp only [smul_eq_mul]
  have hint_eq₁ : ∫ x, llr ρ₁ ρ₂ x ∂ρ₁ = ∫ x, p₁ x * Real.log (p₁ x / p₂ x) ∂ξ := by
    rw [integral_congr_ae hllr_ρ₁, hρ₁,
      TauCeti.Probability.integral_withDensity_ofReal hp₁.aemeasurable
        (hp₁_pos.mono fun _ h ↦ h.le)]
    simp only [smul_eq_mul]
  rw [klRemainder_def, klRemainderDensity_def, hint_eq₀, hint_eq₁,
    ← integral_sub hint012 hint12_ξ]
  congr 2; ext x; ring

/-- Density specialization of the three-measure Kullback–Leibler decomposition over a
`σ`-finite reference measure `ξ`. -/
theorem klDiv_triangle_with_density_remainder {Θ : Type*} [MeasurableSpace Θ]
    {ξ : Measure Θ} [SigmaFinite ξ] {ρ₀ ρ₁ ρ₂ : Measure Θ}
    [IsProbabilityMeasure ρ₀] [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    {p₀ p₁ p₂ : Θ → ℝ}
    (hρ₀ : ρ₀ = ξ.withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hρ₁ : ρ₁ = ξ.withDensity (fun x ↦ ENNReal.ofReal (p₁ x)))
    (hρ₂ : ρ₂ = ξ.withDensity (fun x ↦ ENNReal.ofReal (p₂ x)))
    (hp₀ : Measurable p₀) (hp₁ : Measurable p₁) (hp₂ : Measurable p₂)
    (hp₀_nn : 0 ≤ᵐ[ξ] p₀) (hp₁_pos : ∀ᵐ x ∂ξ, 0 < p₁ x) (hp₂_pos : ∀ᵐ x ∂ξ, 0 < p₂ x)
    (hint01 : Integrable (llr ρ₀ ρ₁) ρ₀)
    (hint12 : Integrable (llr ρ₁ ρ₂) ρ₁)
    (hint012 : Integrable (fun x ↦ p₀ x * Real.log (p₁ x / p₂ x)) ξ) :
    (InformationTheory.klDiv ρ₀ ρ₂).toReal =
      (InformationTheory.klDiv ρ₀ ρ₁).toReal +
        (InformationTheory.klDiv ρ₁ ρ₂).toReal +
        klRemainderDensity ξ p₀ p₁ p₂ := by
  rw [klRemainderDensity_def]
  exact InformationTheory.toReal_klDiv_withDensity_eq_add_integral
    hρ₀ hρ₁ hρ₂ hp₀ hp₁ hp₂ hp₀_nn hp₁_pos hp₂_pos hint01 hint12 hint012

end KLTriangleRemainder

/-! ### High-fidelity level choice and geometric summation -/

section HighFidelityLevel

/-- High-fidelity truncation level `⌈log(2 * k₁ / ε²) / (α * log s)⌉` chosen so that the
discretization Hellinger error `dHell (πseq L) πtar` is at most `ε / 2`. -/
noncomputable def highFidelityLevel (s α k₁ ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (2 * k₁ / ε ^ 2) / (α * Real.log s))

/-- Definitional formula for `highFidelityLevel`. -/
theorem highFidelityLevel_def (s α k₁ ε : ℝ) :
    highFidelityLevel s α k₁ ε =
      Nat.ceil (Real.log (2 * k₁ / ε ^ 2) / (α * Real.log s)) := by
  rfl

private lemma two_mul_pos_of_lt_sqrt {k₁ ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < √(2 * k₁)) :
    0 < 2 * k₁ := by
  by_contra hle
  push Not at hle
  rw [Real.sqrt_eq_zero_of_nonpos hle] at hε_lt
  linarith

private lemma log_ratio_pos {s α k₁ ε : ℝ} (hs : 1 < s) (hα : 0 < α)
    (hε_pos : 0 < ε) (hε_lt : ε < √(2 * k₁)) :
    0 < Real.log (2 * k₁ / ε ^ 2) / (α * Real.log s) := by
  have hk₁_pos : 0 < 2 * k₁ := two_mul_pos_of_lt_sqrt hε_pos hε_lt
  have hsq_lt : ε ^ 2 < 2 * k₁ := by
    calc ε ^ 2 < (√(2 * k₁)) ^ 2 := sq_lt_sq' (by linarith) hε_lt
      _ = 2 * k₁ := Real.sq_sqrt hk₁_pos.le
  have hratio : 1 < 2 * k₁ / ε ^ 2 := (one_lt_div (sq_pos_of_pos hε_pos)).mpr hsq_lt
  exact div_pos (Real.log_pos hratio) (mul_pos hα (Real.log_pos hs))

/-- When `1 < s`, `0 < α`, and `0 < ε < √(2 * k₁)`, the selected high-fidelity level satisfies
`1 ≤ highFidelityLevel s α k₁ ε`. -/
theorem one_le_highFidelityLevel {s α k₁ ε : ℝ} (hs : 1 < s) (hα : 0 < α)
    (hε_pos : 0 < ε) (hε_lt : ε < √(2 * k₁)) :
    1 ≤ highFidelityLevel s α k₁ ε :=
  Nat.ceil_pos.mpr (log_ratio_pos hs hα hε_pos hε_lt)

/-- Upper bound
`(highFidelityLevel s α k₁ ε : ℝ) ≤ Real.log (2 * k₁ / ε ^ 2) / (α * Real.log s) + 1`
when `1 < s`, `0 < α`, and `0 < ε < √(2 * k₁)`. -/
theorem highFidelityLevel_le {s α k₁ ε : ℝ} (hs : 1 < s) (hα : 0 < α)
    (hε_pos : 0 < ε) (hε_lt : ε < √(2 * k₁)) :
    (highFidelityLevel s α k₁ ε : ℝ) ≤
      Real.log (2 * k₁ / ε ^ 2) / (α * Real.log s) + 1 :=
  (Nat.ceil_lt_add_one (log_ratio_pos hs hα hε_pos hε_lt).le).le

/-- Bias bound `k₁ * s ^ (-α * (highFidelityLevel s α k₁ ε : ℝ)) ≤ ε ^ 2 / 2` for `1 < s`,
`0 < α`, `0 < k₁`, and `0 < ε`. -/
theorem rpow_neg_highFidelityLevel_le {s α k₁ ε : ℝ} (hs : 1 < s) (hα : 0 < α)
    (hk₁ : 0 < k₁) (hε_pos : 0 < ε) :
    k₁ * s ^ (-α * (highFidelityLevel s α k₁ ε : ℝ)) ≤ ε ^ 2 / 2 := by
  have hs_pos : 0 < s := by linarith
  have hden_pos : 0 < α * Real.log s := mul_pos hα (Real.log_pos hs)
  have hceil : Real.log (2 * k₁ / ε ^ 2) / (α * Real.log s) ≤
      (highFidelityLevel s α k₁ ε : ℝ) :=
    Nat.le_ceil _
  have hmul : Real.log (2 * k₁ / ε ^ 2) ≤
      (highFidelityLevel s α k₁ ε : ℝ) * (α * Real.log s) :=
    (div_le_iff₀ hden_pos).mp hceil
  have harg_pos : 0 < ε ^ 2 / (2 * k₁) := div_pos (sq_pos_of_pos hε_pos) (by positivity)
  have hexp_le : Real.log s * (-α * (highFidelityLevel s α k₁ ε : ℝ)) ≤
      Real.log (ε ^ 2 / (2 * k₁)) := by
    have hlog_inv : Real.log (ε ^ 2 / (2 * k₁)) = -Real.log (2 * k₁ / ε ^ 2) := by
      rw [← Real.log_inv, inv_div]
    linarith
  have hrpow : s ^ (-α * (highFidelityLevel s α k₁ ε : ℝ)) ≤ ε ^ 2 / (2 * k₁) := by
    rw [Real.rpow_def_of_pos hs_pos]
    calc Real.exp (Real.log s * (-α * (highFidelityLevel s α k₁ ε : ℝ)))
        ≤ Real.exp (Real.log (ε ^ 2 / (2 * k₁))) := Real.exp_le_exp.mpr hexp_le
      _ = ε ^ 2 / (2 * k₁) := Real.exp_log harg_pos
  calc k₁ * s ^ (-α * (highFidelityLevel s α k₁ ε : ℝ))
      ≤ k₁ * (ε ^ 2 / (2 * k₁)) := mul_le_mul_of_nonneg_left hrpow hk₁.le
    _ = ε ^ 2 / 2 := by field_simp

/-- Cost-growth bound `s ^ (γ * (highFidelityLevel s α k₁ ε : ℝ)) ≤
s ^ γ * (√(2 * k₁) / ε) ^ (2 * γ / α)` when `1 < s`, `0 < α`, `0 < γ`, and
`0 < ε < √(2 * k₁)`. -/
theorem rpow_gamma_highFidelityLevel_le {s α γ k₁ ε : ℝ} (hs : 1 < s) (hα : 0 < α)
    (hγ : 0 < γ) (hε_pos : 0 < ε) (hε_lt : ε < √(2 * k₁)) :
    s ^ (γ * (highFidelityLevel s α k₁ ε : ℝ)) ≤
      s ^ γ * (√(2 * k₁) / ε) ^ (2 * γ / α) := by
  have hs_pos : 0 < s := by linarith
  have hk₁_pos : 0 < 2 * k₁ := two_mul_pos_of_lt_sqrt hε_pos hε_lt
  have hq_pos : 0 < √(2 * k₁) / ε := div_pos (Real.sqrt_pos.mpr hk₁_pos) hε_pos
  have hL := highFidelityLevel_le hs hα hε_pos hε_lt
  have hexp1 : s ^ (γ * (highFidelityLevel s α k₁ ε : ℝ)) ≤
      s ^ (γ * (Real.log (2 * k₁ / ε ^ 2) / (α * Real.log s) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hs.le (mul_le_mul_of_nonneg_left hL hγ.le)
  have hlog_eq : Real.log (2 * k₁ / ε ^ 2) = 2 * Real.log (√(2 * k₁) / ε) := by
    rw [show 2 * k₁ / ε ^ 2 = (√(2 * k₁) / ε) ^ 2 by
      rw [div_pow, Real.sq_sqrt hk₁_pos.le], Real.log_pow, Nat.cast_ofNat]
  have hlogs_ne : Real.log s ≠ 0 := (Real.log_pos hs).ne'
  have h_ident :
      Real.log s * (γ * (Real.log (2 * k₁ / ε ^ 2) / (α * Real.log s) + 1)) =
        Real.log s * γ + Real.log (√(2 * k₁) / ε) * (2 * γ / α) := by
    rw [hlog_eq]
    field_simp
    ring
  refine hexp1.trans_eq ?_
  rw [Real.rpow_def_of_pos hs_pos, Real.rpow_def_of_pos hs_pos,
    Real.rpow_def_of_pos hq_pos, h_ident, Real.exp_add]

/-- Telescoping geometric sum upper bound for `1 < s` and `0 < γ`:
`∑ l ∈ Finset.Icc 1 L, s ^ (γ * (l : ℝ)) ≤ s ^ (γ * ((L : ℝ) + 1)) / (γ * Real.log s)`. -/
theorem sum_Icc_rpow_le {s γ : ℝ} (hs : 1 < s) (hγ : 0 < γ) (L : ℕ) :
    ∑ l ∈ Finset.Icc 1 L, s ^ (γ * (l : ℝ)) ≤
      s ^ (γ * ((L : ℝ) + 1)) / (γ * Real.log s) := by
  have hs_pos : 0 < s := by linarith
  set r : ℝ := s ^ γ
  have hr_gt : 1 < r := Real.one_lt_rpow hs hγ
  have hr_pos : 0 < r := by linarith
  have hr_pow : ∀ l : ℕ, s ^ (γ * (l : ℝ)) = r ^ l := fun l ↦ by
    rw [Real.rpow_mul hs_pos.le, Real.rpow_natCast]
  have htele : (r - 1) * ∑ l ∈ Finset.Icc 1 L, r ^ l ≤ r ^ (L + 1) := by
    induction L with
    | zero => simp [hr_pos.le]
    | succ n ih =>
        rw [Finset.sum_Icc_succ_top (by omega), mul_add]
        have hstep : (r - 1) * r ^ (n + 1) = r ^ (n + 2) - r ^ (n + 1) := by ring
        linarith
  have hsum_eq : ∑ l ∈ Finset.Icc 1 L, s ^ (γ * (l : ℝ)) = ∑ l ∈ Finset.Icc 1 L, r ^ l :=
    Finset.sum_congr rfl fun l _ ↦ hr_pow l
  have hlog_le : γ * Real.log s ≤ r - 1 := by
    have h := Real.log_le_sub_one_of_pos hr_pos
    rwa [Real.log_rpow hs_pos] at h
  have hden_pos : 0 < γ * Real.log s := mul_pos hγ (Real.log_pos hs)
  have hsum_nn : 0 ≤ ∑ l ∈ Finset.Icc 1 L, r ^ l :=
    Finset.sum_nonneg fun l _ ↦ pow_nonneg hr_pos.le l
  have hmul_le : (γ * Real.log s) * ∑ l ∈ Finset.Icc 1 L, r ^ l ≤
      s ^ (γ * ((L : ℝ) + 1)) := by
    have h1 := (mul_le_mul_of_nonneg_right hlog_le hsum_nn).trans htele
    rwa [← hr_pow (L + 1), Nat.cast_add, Nat.cast_one] at h1
  rw [hsum_eq, le_div_iff₀ hden_pos, mul_comm]
  exact hmul_le

end HighFidelityLevel

/-! ### Private cost-complexity and multilevel contraction helpers -/

section PrivateComplexityHelpers

private lemma dHell_le_of_klDiv_highFidelityLevel {Θ : Type*} [MeasurableSpace Θ]
    {μ₀ : ProbabilityMeasure Θ} {πseq : ℕ → ProbabilityMeasure Θ}
    {πtar : ProbabilityMeasure Θ} {s α k₀ k₁ ε : ℝ}
    (hbias : IsBiasConvergent μ₀ πseq πtar s α k₀ k₁)
    (hε_pos : 0 < ε) (hε_lt : ε < √(2 * k₁)) {ν : ProbabilityMeasure Θ}
    (hν : InformationTheory.klDiv (ν : Measure Θ) (πseq (highFidelityLevel s α k₁ ε)) ≤
      ENNReal.ofReal (ε ^ 2 / 2)) :
    dHell (ν : Measure Θ) πtar ≤ ε := by
  rcases hbias with ⟨hs, hα, _, hk₁, hbias_bound⟩
  set L := highFidelityLevel s α k₁ ε
  have hL_ge : 1 ≤ L := one_le_highFidelityLevel hs hα hε_pos hε_lt
  have hd1 : dHell (ν : Measure Θ) (πseq L) ≤ ε / 2 :=
    dHell_le_half_of_klDiv_le hε_pos.le hν
  have hkl2 : InformationTheory.klDiv (πseq L : Measure Θ) πtar ≤ ENNReal.ofReal (ε ^ 2 / 2) :=
    (hbias_bound L hL_ge).2.trans
      (ENNReal.ofReal_le_ofReal (rpow_neg_highFidelityLevel_le hs hα hk₁ hε_pos))
  have hd2 : dHell (πseq L : Measure Θ) πtar ≤ ε / 2 :=
    dHell_le_half_of_klDiv_le hε_pos.le hkl2
  linarith [dHell_triangle (ν : Measure Θ) (πseq L) πtar]

private lemma klDiv_mlsvgdMeasure_succ_le {Θ : Type*} [MeasurableSpace Θ]
    {flow : ℕ → ℝ → ProbabilityMeasure Θ → ProbabilityMeasure Θ}
    {μ₀ : ProbabilityMeasure Θ} {πseq : ℕ → ProbabilityMeasure Θ}
    {lam : ℝ} (hsvgd : IsSVGDContracting flow πseq lam)
    (T : ℕ → ℝ) (m : ℕ) (hT : 0 ≤ T (m + 1))
    {A B C D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hm : InformationTheory.klDiv (mlsvgdMeasure flow μ₀ T m : Measure Θ) (πseq m) ≤
      ENNReal.ofReal A)
    (hstep : InformationTheory.klDiv (πseq m : Measure Θ) (πseq (m + 1)) ≤
      ENNReal.ofReal B)
    (hint : Integrable (llr (πseq m : Measure Θ) (πseq (m + 1)))
      (mlsvgdMeasure flow μ₀ T m))
    (hrem : klRemainder (mlsvgdMeasure flow μ₀ T m : Measure Θ) (πseq m) (πseq (m + 1)) ≤ C)
    (hexp : Real.exp (-lam * T (m + 1)) * (A + B + C) ≤ D) :
    InformationTheory.klDiv (mlsvgdMeasure flow μ₀ T (m + 1) : Measure Θ) (πseq (m + 1)) ≤
      ENNReal.ofReal D := by
  set ν := mlsvgdMeasure flow μ₀ T m
  have hfin01 : InformationTheory.klDiv (ν : Measure Θ) (πseq m) ≠ ⊤ :=
    (hm.trans_lt ENNReal.ofReal_lt_top).ne
  have hfin12 : InformationTheory.klDiv (πseq m : Measure Θ) (πseq (m + 1)) ≠ ⊤ :=
    (hstep.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨h01, hint01⟩ := klDiv_ne_top_iff.mp hfin01
  obtain ⟨h12, hint12⟩ := klDiv_ne_top_iff.mp hfin12
  have htoReal01 : (InformationTheory.klDiv (ν : Measure Θ) (πseq m)).toReal ≤ A :=
    ENNReal.toReal_le_of_le_ofReal hA hm
  have htoReal12 : (InformationTheory.klDiv (πseq m : Measure Θ) (πseq (m + 1))).toReal ≤ B :=
    ENNReal.toReal_le_of_le_ofReal hB hstep
  have htri :
      (InformationTheory.klDiv (ν : Measure Θ) (πseq (m + 1))).toReal ≤ A + B + C := by
    linarith [klDiv_triangle_with_remainder h01 h12 hint01 hint12 hint]
  have hfin02 : InformationTheory.klDiv (ν : Measure Θ) (πseq (m + 1)) ≠ ⊤ :=
    klDiv_ne_top_of_three_measure h01 h12 hint01 hint
  have hkl02 :
      InformationTheory.klDiv (ν : Measure Θ) (πseq (m + 1)) ≤ ENNReal.ofReal (A + B + C) := by
    rw [← ENNReal.ofReal_toReal hfin02]
    exact ENNReal.ofReal_le_ofReal htri
  have hcontract := hsvgd.2 (m + 1) (T (m + 1)) ν (by omega) hT
  calc InformationTheory.klDiv (mlsvgdMeasure flow μ₀ T (m + 1) : Measure Θ) (πseq (m + 1))
      = InformationTheory.klDiv (flow (m + 1) (T (m + 1)) ν : Measure Θ) (πseq (m + 1)) := by
          rw [mlsvgdMeasure_succ]
    _ ≤ ENNReal.ofReal (Real.exp (-lam * T (m + 1))) *
          InformationTheory.klDiv (ν : Measure Θ) (πseq (m + 1)) := hcontract
    _ ≤ ENNReal.ofReal (Real.exp (-lam * T (m + 1))) * ENNReal.ofReal (A + B + C) :=
          mul_le_mul_of_nonneg_left hkl02 bot_le
    _ = ENNReal.ofReal (Real.exp (-lam * T (m + 1)) * (A + B + C)) :=
          (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
    _ ≤ ENNReal.ofReal D := ENNReal.ofReal_le_ofReal hexp

private lemma mlsvgdCost_const_le {c T : ℕ → ℝ} {c₀ s γ α k₁ ε T_val : ℝ}
    (hc : IsCostBounded c c₀ s γ) (hα : 0 < α)
    (hε_pos : 0 < ε) (hε_lt : ε < √(2 * k₁)) (hT_val : 0 ≤ T_val)
    (hT : ∀ l ∈ Finset.Icc 1 (highFidelityLevel s α k₁ ε), T l ≤ T_val) :
    mlsvgdCost c T (highFidelityLevel s α k₁ ε) ≤
      (c₀ * s ^ (2 * γ) / (γ * Real.log s)) * T_val * (√(2 * k₁) / ε) ^ (2 * γ / α) := by
  rcases hc with ⟨hc₀, hs, hγ, hc_bound⟩
  have hs_pos : 0 < s := by linarith
  set L := highFidelityLevel s α k₁ ε
  have hsum1 : mlsvgdCost c T L ≤ (c₀ * T_val) * ∑ l ∈ Finset.Icc 1 L, s ^ (γ * (l : ℝ)) := by
    rw [mlsvgdCost_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hcl := hc_bound l (Finset.mem_Icc.mp hl).1
    calc c l * T l ≤ c l * T_val := mul_le_mul_of_nonneg_left (hT l hl) hcl.1
      _ ≤ (c₀ * s ^ (γ * (l : ℝ))) * T_val := mul_le_mul_of_nonneg_right hcl.2 hT_val
      _ = (c₀ * T_val) * s ^ (γ * (l : ℝ)) := by ring
  have hsum2 : ∑ l ∈ Finset.Icc 1 L, s ^ (γ * (l : ℝ)) ≤
      s ^ (2 * γ) * (√(2 * k₁) / ε) ^ (2 * γ / α) / (γ * Real.log s) := by
    have hden_pos : 0 < γ * Real.log s := mul_pos hγ (Real.log_pos hs)
    refine (sum_Icc_rpow_le hs hγ L).trans ((div_le_div_iff_of_pos_right hden_pos).mpr ?_)
    calc s ^ (γ * ((L : ℝ) + 1))
        = s ^ (γ * (L : ℝ)) * s ^ γ := by rw [mul_add, mul_one, Real.rpow_add hs_pos]
      _ ≤ (s ^ γ * (√(2 * k₁) / ε) ^ (2 * γ / α)) * s ^ γ :=
          mul_le_mul_of_nonneg_right (rpow_gamma_highFidelityLevel_le hs hα hγ hε_pos hε_lt)
            (Real.rpow_nonneg hs_pos.le _)
      _ = (s ^ γ * s ^ γ) * (√(2 * k₁) / ε) ^ (2 * γ / α) := by ring
      _ = s ^ (2 * γ) * (√(2 * k₁) / ε) ^ (2 * γ / α) := by
          rw [← Real.rpow_add hs_pos, ← two_mul]
  calc mlsvgdCost c T L
      ≤ (c₀ * T_val) * ∑ l ∈ Finset.Icc 1 L, s ^ (γ * (l : ℝ)) := hsum1
    _ ≤ (c₀ * T_val) * (s ^ (2 * γ) * (√(2 * k₁) / ε) ^ (2 * γ / α) / (γ * Real.log s)) :=
        mul_le_mul_of_nonneg_left hsum2 (mul_nonneg hc₀.le hT_val)
    _ = (c₀ * s ^ (2 * γ) / (γ * Real.log s)) * T_val * (√(2 * k₁) / ε) ^ (2 * γ / α) := by
        ring

private lemma mlsvgdCost_with_init_le {c T : ℕ → ℝ} {c₀ s γ α k₁ ε U T_val : ℝ}
    (hc : IsCostBounded c c₀ s γ) (hα : 0 < α)
    (hε_pos : 0 < ε) (hε_lt : ε < √(2 * k₁)) (hU : 0 ≤ U) (hT_val : 0 ≤ T_val)
    (hT1 : T 1 ≤ U + T_val)
    (hT_rest : ∀ l ∈ Finset.Icc 1 (highFidelityLevel s α k₁ ε), l ≠ 1 → T l ≤ T_val) :
    mlsvgdCost c T (highFidelityLevel s α k₁ ε) ≤
      c₀ * s ^ γ * U +
        (c₀ * s ^ (2 * γ) / (γ * Real.log s)) * T_val * (√(2 * k₁) / ε) ^ (2 * γ / α) := by
  have hc_copy := hc
  rcases hc with ⟨hc₀, hs, hγ, hc_bound⟩
  set L := highFidelityLevel s α k₁ ε
  have hmem1 : (1 : ℕ) ∈ Finset.Icc 1 L :=
    Finset.mem_Icc.mpr ⟨le_rfl, one_le_highFidelityLevel hs hα hε_pos hε_lt⟩
  let T' : ℕ → ℝ := fun _ ↦ T_val
  have hsum_split : mlsvgdCost c T L ≤ c 1 * U + mlsvgdCost c T' L := by
    rw [mlsvgdCost_def, mlsvgdCost_def]
    have hle : ∀ l ∈ Finset.Icc 1 L,
        c l * T l ≤ (if l = 1 then c 1 * U else 0) + c l * T' l := by
      intro l hl
      have hcl := (hc_bound l (Finset.mem_Icc.mp hl).1).1
      by_cases h1 : l = 1
      · subst h1; simp only [ite_true, T']
        calc c 1 * T 1 ≤ c 1 * (U + T_val) := mul_le_mul_of_nonneg_left hT1 hcl
          _ = c 1 * U + c 1 * T_val := by ring
      · simp only [h1, ite_false, zero_add, T']
        exact mul_le_mul_of_nonneg_left (hT_rest l hl h1) hcl
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.Icc 1 L) 1 (fun _ ↦ c 1 * U)]
    simp [hmem1]
  have hc1 : c 1 * U ≤ c₀ * s ^ γ * U := by
    have h1 := (hc_bound 1 le_rfl).2
    rw [Nat.cast_one, mul_one] at h1
    exact mul_le_mul_of_nonneg_right h1 hU
  have hrest := mlsvgdCost_const_le (T := T') hc_copy hα hε_pos hε_lt hT_val (fun _ _ ↦ le_rfl)
  linarith

private lemma log_div_sq_eq_two_mul_log_sqrt {A : ℝ} (ε : ℝ) (hA : 0 ≤ A) :
    Real.log (A / ε ^ 2) = 2 * Real.log (√A / ε) := by
  rw [show A / ε ^ 2 = (√A / ε) ^ 2 by rw [div_pow, Real.sq_sqrt hA],
    Real.log_pow, Nat.cast_ofNat]

private lemma max_zero_inv_mul_log_eq {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) :
    max 0 (lam⁻¹ * Real.log x) = lam⁻¹ * Real.log (max 1 x) := by
  rcases le_total 1 x with hx1 | hx1
  · rw [max_eq_right hx1, max_eq_right (mul_nonneg (inv_nonneg.mpr hlam.le) (Real.log_nonneg hx1))]
  · rw [max_eq_left hx1, Real.log_one, mul_zero,
      max_eq_left (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hlam.le)
        (Real.log_nonpos hx.le hx1))]

private lemma klDiv_flow_one_le {Θ : Type*} [MeasurableSpace Θ]
    {flow : ℕ → ℝ → ProbabilityMeasure Θ → ProbabilityMeasure Θ}
    {μ₀ : ProbabilityMeasure Θ} {πseq : ℕ → ProbabilityMeasure Θ}
    {lam k₀ target : ℝ} (hsvgd : IsSVGDContracting flow πseq lam)
    (hk₀ : 0 < k₀) (htarget : 0 < target)
    (hbias1 : InformationTheory.klDiv (μ₀ : Measure Θ) (πseq 1) ≤ ENNReal.ofReal k₀)
    (T : ℕ → ℝ) (hT1_nn : 0 ≤ T 1) (hT1 : lam⁻¹ * Real.log (k₀ / target) ≤ T 1) :
    InformationTheory.klDiv (mlsvgdMeasure flow μ₀ T 1 : Measure Θ) (πseq 1) ≤
      ENNReal.ofReal target := by
  rw [mlsvgdMeasure_one]
  have hlog_inv : -Real.log (k₀ / target) = Real.log (target / k₀) := by
    rw [← Real.log_inv, inv_div]
  have hexp_le : -lam * T 1 ≤ Real.log (target / k₀) := by
    have hmul : Real.log (k₀ / target) ≤ lam * T 1 := by
      calc Real.log (k₀ / target) = lam * (lam⁻¹ * Real.log (k₀ / target)) := by
            field_simp [hsvgd.1.ne']
        _ ≤ lam * T 1 := mul_le_mul_of_nonneg_left hT1 hsvgd.1.le
    linarith
  have hexp1 : Real.exp (-lam * T 1) ≤ target / k₀ :=
    (Real.exp_le_exp.mpr hexp_le).trans_eq (Real.exp_log (div_pos htarget hk₀))
  calc InformationTheory.klDiv (flow 1 (T 1) μ₀ : Measure Θ) (πseq 1)
      ≤ ENNReal.ofReal (Real.exp (-lam * T 1)) *
          InformationTheory.klDiv (μ₀ : Measure Θ) (πseq 1) :=
        hsvgd.2 1 (T 1) μ₀ le_rfl hT1_nn
    _ ≤ ENNReal.ofReal (target / k₀) * ENNReal.ofReal k₀ :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hexp1) hbias1
    _ = ENNReal.ofReal ((target / k₀) * k₀) :=
        (ENNReal.ofReal_mul (div_pos htarget hk₀).le).symm
    _ = ENNReal.ofReal target := by congr 1; field_simp

private lemma klDiv_mlsvgdMeasure_const_rem_le {Θ : Type*} [MeasurableSpace Θ]
    {flow : ℕ → ℝ → ProbabilityMeasure Θ → ProbabilityMeasure Θ}
    {μ₀ : ProbabilityMeasure Θ} {πseq : ℕ → ProbabilityMeasure Θ}
    {lam s α k₂ R ε : ℝ} (hsvgd : IsSVGDContracting flow πseq lam)
    (hs : 1 < s) (hα : 0 < α) (hk₂ : 0 < k₂) (hk2R : 0 ≤ k₂ + R) (hε_pos : 0 < ε)
    (m₀ : ℕ)
    (hml_bound : ∀ l, m₀ + 1 ≤ l →
      InformationTheory.klDiv (πseq (l - 1) : Measure Θ) (πseq l) ≤
        ENNReal.ofReal (k₂ * s ^ (-α * (l : ℝ))))
    (T : ℕ → ℝ) (hT_nn : ∀ l, 0 ≤ T l)
    (hT_eq : ∀ l, m₀ + 1 ≤ l → T l = lam⁻¹ * Real.log (1 + 2 * (k₂ + R) / ε ^ 2))
    (hbase : InformationTheory.klDiv (mlsvgdMeasure flow μ₀ T m₀ : Measure Θ) (πseq m₀) ≤
      ENNReal.ofReal (ε ^ 2 / 2))
    (hint : ∀ l, m₀ + 1 ≤ l →
      Integrable (llr (πseq (l - 1) : Measure Θ) (πseq l)) (mlsvgdMeasure flow μ₀ T (l - 1)))
    (hR : ∀ l, m₀ + 1 ≤ l →
      klRemainder (mlsvgdMeasure flow μ₀ T (l - 1) : Measure Θ) (πseq (l - 1)) (πseq l) ≤ R) :
    ∀ l, m₀ ≤ l →
      InformationTheory.klDiv (mlsvgdMeasure flow μ₀ T l : Measure Θ) (πseq l) ≤
        ENNReal.ofReal (ε ^ 2 / 2) := by
  have hden_pos : 0 < ε ^ 2 + 2 * (k₂ + R) := by positivity
  have hexp_val :
      Real.exp (-lam * (lam⁻¹ * Real.log (1 + 2 * (k₂ + R) / ε ^ 2))) =
        ε ^ 2 / (ε ^ 2 + 2 * (k₂ + R)) := by
    have h1 : 1 + 2 * (k₂ + R) / ε ^ 2 = (ε ^ 2 + 2 * (k₂ + R)) / ε ^ 2 := by field_simp
    have hlog_inv : -Real.log (1 + 2 * (k₂ + R) / ε ^ 2) =
        Real.log (ε ^ 2 / (ε ^ 2 + 2 * (k₂ + R))) := by rw [h1, ← Real.log_inv, inv_div]
    rw [show -lam * (lam⁻¹ * Real.log (1 + 2 * (k₂ + R) / ε ^ 2)) =
        Real.log (ε ^ 2 / (ε ^ 2 + 2 * (k₂ + R))) by rw [← hlog_inv]; field_simp [hsvgd.1.ne']]
    exact Real.exp_log (div_pos (sq_pos_of_pos hε_pos) hden_pos)
  intro l hl
  induction l with
  | zero =>
      obtain rfl : m₀ = 0 := by omega
      exact hbase
  | succ m ih =>
      rcases eq_or_lt_of_le hl with hm0 | hm_gt
      · cases hm0; exact hbase
      · have hm_ge : m₀ ≤ m := by omega
        have hstep_rpow : k₂ * s ^ (-α * ((m + 1 : ℕ) : ℝ)) ≤ k₂ := by
          have hexp_le : -α * ((m + 1 : ℕ) : ℝ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (Nat.cast_nonneg _)
          have hrpow_le : s ^ (-α * ((m + 1 : ℕ) : ℝ)) ≤ 1 :=
            (Real.rpow_le_rpow_of_exponent_le hs.le hexp_le).trans_eq (Real.rpow_zero s)
          exact (mul_le_mul_of_nonneg_left hrpow_le hk₂.le).trans_eq (mul_one k₂)
        have hstep : InformationTheory.klDiv (πseq m : Measure Θ) (πseq (m + 1)) ≤
            ENNReal.ofReal k₂ := by
          simpa using (hml_bound (m + 1) (by omega)).trans (ENNReal.ofReal_le_ofReal hstep_rpow)
        have hexp_le : Real.exp (-lam * T (m + 1)) * (ε ^ 2 / 2 + k₂ + R) ≤ ε ^ 2 / 2 := by
          rw [hT_eq (m + 1) (by omega), hexp_val]
          have heq : (ε ^ 2 / (ε ^ 2 + 2 * (k₂ + R))) * (ε ^ 2 / 2 + k₂ + R) = ε ^ 2 / 2 := by
            field_simp; ring
          exact heq.le
        exact klDiv_mlsvgdMeasure_succ_le hsvgd T m (hT_nn (m + 1))
          (div_nonneg (sq_nonneg ε) two_pos.le) hk₂.le (ih hm_ge) hstep
          (hint (m + 1) (by omega)) (hR (m + 1) (by omega)) hexp_le

private lemma klDiv_mlsvgdMeasure_decay_rem_le {Θ : Type*} [MeasurableSpace Θ]
    {flow : ℕ → ℝ → ProbabilityMeasure Θ → ProbabilityMeasure Θ}
    {μ₀ : ProbabilityMeasure Θ} {πseq : ℕ → ProbabilityMeasure Θ}
    {lam s α k₁ k₂ k₃ : ℝ} (hsvgd : IsSVGDContracting flow πseq lam)
    (hs : 1 < s) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk23 : 0 ≤ k₂ + k₃)
    (m₀ : ℕ)
    (hml_bound : ∀ l, m₀ + 1 ≤ l →
      InformationTheory.klDiv (πseq (l - 1) : Measure Θ) (πseq l) ≤
        ENNReal.ofReal (k₂ * s ^ (-α * (l : ℝ))))
    (T : ℕ → ℝ) (hT_nn : ∀ l, 0 ≤ T l)
    (hT_eq : ∀ l, m₀ + 1 ≤ l → T l = lam⁻¹ * Real.log (s ^ α + (k₂ + k₃) / k₁))
    (hbase : InformationTheory.klDiv (mlsvgdMeasure flow μ₀ T m₀ : Measure Θ) (πseq m₀) ≤
      ENNReal.ofReal (k₁ * s ^ (-α * (m₀ : ℝ))))
    (hint : ∀ l, m₀ + 1 ≤ l →
      Integrable (llr (πseq (l - 1) : Measure Θ) (πseq l)) (mlsvgdMeasure flow μ₀ T (l - 1)))
    (hR : ∀ l, m₀ + 1 ≤ l →
      klRemainder (mlsvgdMeasure flow μ₀ T (l - 1) : Measure Θ) (πseq (l - 1)) (πseq l) ≤
        k₃ * s ^ (-α * (l : ℝ))) :
    ∀ l, m₀ ≤ l →
      InformationTheory.klDiv (mlsvgdMeasure flow μ₀ T l : Measure Θ) (πseq l) ≤
        ENNReal.ofReal (k₁ * s ^ (-α * (l : ℝ))) := by
  have hs_pos : 0 < s := by linarith
  have hnum_pos : 0 < k₁ * s ^ α + k₂ + k₃ := by
    linarith [mul_pos hk₁ (Real.rpow_pos_of_pos hs_pos α)]
  have hexp_star :
      Real.exp (-lam * (lam⁻¹ * Real.log (s ^ α + (k₂ + k₃) / k₁))) =
        k₁ / (k₁ * s ^ α + k₂ + k₃) := by
    have h1 : s ^ α + (k₂ + k₃) / k₁ = (k₁ * s ^ α + k₂ + k₃) / k₁ := by field_simp; ring
    have hlog_inv : -Real.log (s ^ α + (k₂ + k₃) / k₁) =
        Real.log (k₁ / (k₁ * s ^ α + k₂ + k₃)) := by rw [h1, ← Real.log_inv, inv_div]
    rw [show -lam * (lam⁻¹ * Real.log (s ^ α + (k₂ + k₃) / k₁)) =
        Real.log (k₁ / (k₁ * s ^ α + k₂ + k₃)) by rw [← hlog_inv]; field_simp [hsvgd.1.ne']]
    exact Real.exp_log (div_pos hk₁ hnum_pos)
  intro l hl
  induction l with
  | zero =>
      obtain rfl : m₀ = 0 := by omega
      exact hbase
  | succ m ih =>
      rcases eq_or_lt_of_le hl with hm0 | hm_gt
      · cases hm0; exact hbase
      · have hm_ge : m₀ ≤ m := by omega
        have hstep : InformationTheory.klDiv (πseq m : Measure Θ) (πseq (m + 1)) ≤
            ENNReal.ofReal (k₂ * s ^ (-α * ((m + 1 : ℕ) : ℝ))) := by
          simpa using hml_bound (m + 1) (by omega)
        have hexp_le : Real.exp (-lam * T (m + 1)) *
            (k₁ * s ^ (-α * (m : ℝ)) + k₂ * s ^ (-α * ((m + 1 : ℕ) : ℝ)) +
              k₃ * s ^ (-α * ((m + 1 : ℕ) : ℝ))) ≤
            k₁ * s ^ (-α * ((m + 1 : ℕ) : ℝ)) := by
          have hrpow_rel : s ^ (-α * (m : ℝ)) = s ^ α * s ^ (-α * ((m + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hs_pos, Nat.cast_add, Nat.cast_one]; congr 1; ring
          rw [hT_eq (m + 1) (by omega), hrpow_rel, hexp_star]
          have heq : (k₁ / (k₁ * s ^ α + k₂ + k₃)) *
              (k₁ * (s ^ α * s ^ (-α * ((m + 1 : ℕ) : ℝ))) +
                k₂ * s ^ (-α * ((m + 1 : ℕ) : ℝ)) +
                k₃ * s ^ (-α * ((m + 1 : ℕ) : ℝ))) =
              k₁ * s ^ (-α * ((m + 1 : ℕ) : ℝ)) := by field_simp
          exact heq.le
        exact klDiv_mlsvgdMeasure_succ_le hsvgd T m (hT_nn (m + 1))
          (mul_nonneg hk₁.le (Real.rpow_nonneg hs_pos.le _))
          (mul_nonneg hk₂.le (Real.rpow_nonneg hs_pos.le _))
          (ih hm_ge) hstep (hint (m + 1) (by omega)) (hR (m + 1) (by omega)) hexp_le

end PrivateComplexityHelpers

/-! ### Single-level SVGD cost complexity -/

section SingleLevelComplexity

/-- Cost complexity bound for continuous single-level SVGD when
`ε ^ 2 / 2 ≤ (klDiv μ₀ (πseq L)).toReal`, where `L = highFidelityLevel s α k₁ ε`. -/
theorem singleLevelSVGD_cost_complexity {Θ : Type*} [MeasurableSpace Θ]
    {c : ℕ → ℝ} {c₀ s γ α k₀ k₁ lam ε : ℝ}
    {μ₀ : ProbabilityMeasure Θ} {πseq : ℕ → ProbabilityMeasure Θ}
    {πtar : ProbabilityMeasure Θ}
    {flow : ℕ → ℝ → ProbabilityMeasure Θ → ProbabilityMeasure Θ}
    (hc : IsCostBounded c c₀ s γ)
    (hbias : IsBiasConvergent μ₀ πseq πtar s α k₀ k₁)
    (hsvgd : IsSVGDContracting flow πseq lam)
    (hε_pos : 0 < ε) (hε_lt : ε < √(2 * k₁))
    (hkl_low : ε ^ 2 / 2 ≤
      (InformationTheory.klDiv (μ₀ : Measure Θ)
        (πseq (highFidelityLevel s α k₁ ε))).toReal) :
    let L := highFidelityLevel s α k₁ ε
    ∃ T : ℝ, 0 ≤ T ∧
      dHell (flow L T μ₀ : Measure Θ) πtar ≤ ε ∧
      singleLevelCost (c L) T ≤
        (2 * c₀ * s ^ γ / lam) * (√(2 * k₁) / ε) ^ (2 * γ / α) *
          Real.log (√(2 * (InformationTheory.klDiv (μ₀ : Measure Θ) (πseq L)).toReal) / ε) := by
  set L := highFidelityLevel s α k₁ ε
  have hL_ge : 1 ≤ L := one_le_highFidelityLevel hc.2.1 hbias.2.1 hε_pos hε_lt
  set D : ℝ := (InformationTheory.klDiv (μ₀ : Measure Θ) (πseq L)).toReal
  have hD_pos : 0 < D := lt_of_lt_of_le (div_pos (sq_pos_of_pos hε_pos) two_pos) hkl_low
  set T : ℝ := lam⁻¹ * Real.log (2 * D / ε ^ 2)
  have hT_nn : 0 ≤ T := mul_nonneg (inv_nonneg.mpr hsvgd.1.le)
    (Real.log_nonneg ((one_le_div (sq_pos_of_pos hε_pos)).mpr (by linarith)))
  have hkl_fin : InformationTheory.klDiv (μ₀ : Measure Θ) (πseq L) ≠ ⊤ :=
    ((hbias.2.2.2.2 L hL_ge).1.trans_lt ENNReal.ofReal_lt_top).ne
  have hexp_eq : Real.exp (-lam * T) = ε ^ 2 / (2 * D) := by
    have hlog_inv : -Real.log (2 * D / ε ^ 2) = Real.log (ε ^ 2 / (2 * D)) := by
      rw [← Real.log_inv, inv_div]
    rw [show -lam * T = Real.log (ε ^ 2 / (2 * D)) by
      dsimp [T]; rw [← hlog_inv]; field_simp [hsvgd.1.ne']]
    exact Real.exp_log (div_pos (sq_pos_of_pos hε_pos) (by positivity))
  have hkl_flow : InformationTheory.klDiv (flow L T μ₀ : Measure Θ) (πseq L) ≤
      ENNReal.ofReal (ε ^ 2 / 2) := by
    calc InformationTheory.klDiv (flow L T μ₀ : Measure Θ) (πseq L)
        ≤ ENNReal.ofReal (Real.exp (-lam * T)) *
            InformationTheory.klDiv (μ₀ : Measure Θ) (πseq L) :=
          hsvgd.2 L T μ₀ hL_ge hT_nn
      _ = ENNReal.ofReal (ε ^ 2 / (2 * D)) * ENNReal.ofReal D := by
          rw [hexp_eq, ENNReal.ofReal_toReal hkl_fin]
      _ = ENNReal.ofReal ((ε ^ 2 / (2 * D)) * D) :=
          (ENNReal.ofReal_mul (div_pos (sq_pos_of_pos hε_pos) (by positivity)).le).symm
      _ = ENNReal.ofReal (ε ^ 2 / 2) := by congr 1; field_simp
  have hd_total : dHell (flow L T μ₀ : Measure Θ) πtar ≤ ε :=
    dHell_le_of_klDiv_highFidelityLevel hbias hε_pos hε_lt hkl_flow
  have hlog_sqrt_nn : 0 ≤ Real.log (√(2 * D) / ε) := Real.log_nonneg ((one_le_div hε_pos).mpr
    (by calc ε = √(ε ^ 2) := (Real.sqrt_sq hε_pos.le).symm
      _ ≤ √(2 * D) := Real.sqrt_le_sqrt (by linarith)))
  have hcost : singleLevelCost (c L) T ≤
      (2 * c₀ * s ^ γ / lam) * (√(2 * k₁) / ε) ^ (2 * γ / α) * Real.log (√(2 * D) / ε) := by
    rw [singleLevelCost_apply]
    calc c L * T
        ≤ (c₀ * s ^ (γ * (L : ℝ))) * T :=
          mul_le_mul_of_nonneg_right (hc.2.2.2 L hL_ge).2 hT_nn
      _ = (2 * c₀ / lam) * s ^ (γ * (L : ℝ)) * Real.log (√(2 * D) / ε) := by
          dsimp [T]; rw [log_div_sq_eq_two_mul_log_sqrt ε (by positivity)]; ring
      _ ≤ (2 * c₀ / lam) * (s ^ γ * (√(2 * k₁) / ε) ^ (2 * γ / α)) *
            Real.log (√(2 * D) / ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (rpow_gamma_highFidelityLevel_le hc.2.1 hbias.2.1 hc.2.2.1 hε_pos hε_lt)
            (div_nonneg (mul_nonneg two_pos.le hc.1.le) hsvgd.1.le)) hlog_sqrt_nn
      _ = (2 * c₀ * s ^ γ / lam) * (√(2 * k₁) / ε) ^ (2 * γ / α) *
            Real.log (√(2 * D) / ε) := by ring
  exact ⟨T, hT_nn, hd_total, hcost⟩

/-- Unconditional cost complexity bound for continuous single-level SVGD valid for all
`0 < ε < √(2 * k₁)`, clamping the logarithm argument at `1`. -/
theorem singleLevelSVGD_cost_complexity_unconditional {Θ : Type*} [MeasurableSpace Θ]
    {c : ℕ → ℝ} {c₀ s γ α k₀ k₁ lam ε : ℝ}
    {μ₀ πtar : ProbabilityMeasure Θ} {πseq : ℕ → ProbabilityMeasure Θ}
    {flow : ℕ → ℝ → ProbabilityMeasure Θ → ProbabilityMeasure Θ}
    (hc : IsCostBounded c c₀ s γ) (hbias : IsBiasConvergent μ₀ πseq πtar s α k₀ k₁)
    (hsvgd : IsSVGDContracting flow πseq lam) (hε_pos : 0 < ε) (hε_lt : ε < √(2 * k₁)) :
    let L := highFidelityLevel s α k₁ ε
    ∃ T : ℝ, 0 ≤ T ∧
      dHell (flow L T μ₀ : Measure Θ) πtar ≤ ε ∧
      singleLevelCost (c L) T ≤
        (2 * c₀ * s ^ γ / lam) * (√(2 * k₁) / ε) ^ (2 * γ / α) *
          Real.log (max 1
            (√(2 * (InformationTheory.klDiv (μ₀ : Measure Θ) (πseq L)).toReal) / ε)) := by
  set L := highFidelityLevel s α k₁ ε
  set D : ℝ := (InformationTheory.klDiv (μ₀ : Measure Θ) (πseq L)).toReal
  rcases le_or_gt (ε ^ 2 / 2) D with hlow | hhigh
  · obtain ⟨T, hT_nn, hd, hcost⟩ :=
      singleLevelSVGD_cost_complexity hc hbias hsvgd hε_pos hε_lt hlow
    have h1 : 1 ≤ √(2 * D) / ε := (one_le_div hε_pos).mpr
      (by calc ε = √(ε ^ 2) := (Real.sqrt_sq hε_pos.le).symm
        _ ≤ √(2 * D) := Real.sqrt_le_sqrt (by linarith))
    rw [← max_eq_right h1] at hcost
    exact ⟨T, hT_nn, hd, hcost⟩
  · have hL_ge : 1 ≤ L := one_le_highFidelityLevel hc.2.1 hbias.2.1 hε_pos hε_lt
    have hkl_fin : InformationTheory.klDiv (μ₀ : Measure Θ) (πseq L) ≠ ⊤ :=
      ((hbias.2.2.2.2 L hL_ge).1.trans_lt ENNReal.ofReal_lt_top).ne
    have hkl_flow : InformationTheory.klDiv (flow L 0 μ₀ : Measure Θ) (πseq L) ≤
        ENNReal.ofReal (ε ^ 2 / 2) := by
      have h0 := hsvgd.2 L 0 μ₀ hL_ge le_rfl
      rw [mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul,
        ← ENNReal.ofReal_toReal hkl_fin] at h0
      exact h0.trans (ENNReal.ofReal_le_ofReal hhigh.le)
    have hd_total : dHell (flow L 0 μ₀ : Measure Θ) πtar ≤ ε :=
      dHell_le_of_klDiv_highFidelityLevel hbias hε_pos hε_lt hkl_flow
    have hcost_nn : 0 ≤ (2 * c₀ * s ^ γ / lam) * (√(2 * k₁) / ε) ^ (2 * γ / α) *
        Real.log (max 1 (√(2 * D) / ε)) :=
      mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg two_pos.le hc.1.le)
        (Real.rpow_nonneg (by linarith [hc.2.1]) _)) hsvgd.1.le)
        (Real.rpow_nonneg (div_nonneg (Real.sqrt_nonneg _) hε_pos.le) _))
        (Real.log_nonneg (le_max_left 1 _))
    exact ⟨0, le_rfl, hd_total, by simpa [singleLevelCost_apply] using hcost_nn⟩

end SingleLevelComplexity

/-! ### Multilevel SVGD cost complexity -/

section MultilevelComplexity

/-- Cost complexity bound for continuous multilevel SVGD when `πseq 0 = μ₀` and the three-measure
Kullback–Leibler remainder along the multilevel trajectory is uniformly bounded above by `R`
(with `0 ≤ k₂ + R`). -/
theorem mlsvgd_cost_complexity {Θ : Type*} [MeasurableSpace Θ]
    {c : ℕ → ℝ} {c₀ s γ α k₀ k₁ k₂ lam R ε : ℝ}
    {μ₀ πtar : ProbabilityMeasure Θ} {πseq : ℕ → ProbabilityMeasure Θ}
    {flow : ℕ → ℝ → ProbabilityMeasure Θ → ProbabilityMeasure Θ}
    (hc : IsCostBounded c c₀ s γ) (hbias : IsBiasConvergent μ₀ πseq πtar s α k₀ k₁)
    (hsvgd : IsSVGDContracting flow πseq lam) (hmlbias : IsMLBiasConvergent πseq s α k₂)
    (h0 : πseq 0 = μ₀) (hk2R : 0 ≤ k₂ + R) (hε_pos : 0 < ε) (hε_lt : ε < √(2 * k₁))
    (hint : ∀ l : ℕ, 1 ≤ l →
      Integrable (llr (πseq (l - 1) : Measure Θ) (πseq l))
        (mlsvgdMeasure flow μ₀
          (fun _ ↦ lam⁻¹ * Real.log (1 + 2 * (k₂ + R) / ε ^ 2)) (l - 1)))
    (hR : ∀ l : ℕ, 1 ≤ l →
      klRemainder
        (mlsvgdMeasure flow μ₀
          (fun _ ↦ lam⁻¹ * Real.log (1 + 2 * (k₂ + R) / ε ^ 2)) (l - 1) : Measure Θ)
        (πseq (l - 1)) (πseq l) ≤ R) :
    ∃ (L : ℕ) (T : ℕ → ℝ), 1 ≤ L ∧ (∀ l, 0 ≤ T l) ∧
      dHell (mlsvgdMeasure flow μ₀ T L : Measure Θ) πtar ≤ ε ∧
      mlsvgdCost c T L ≤
        (2 * c₀ * s ^ (2 * γ) / (lam * γ * Real.log s)) *
          (√(2 * k₁) / ε) ^ (2 * γ / α) *
          Real.log (√(ε ^ 2 + 2 * (k₂ + R)) / ε) := by
  set L := highFidelityLevel s α k₁ ε
  have hL_ge : 1 ≤ L := one_le_highFidelityLevel hc.2.1 hbias.2.1 hε_pos hε_lt
  set T_val : ℝ := lam⁻¹ * Real.log (1 + 2 * (k₂ + R) / ε ^ 2)
  let T : ℕ → ℝ := fun _ ↦ T_val
  have harg_ge : 1 ≤ 1 + 2 * (k₂ + R) / ε ^ 2 := by
    linarith [div_nonneg (by linarith : 0 ≤ 2 * (k₂ + R)) (sq_nonneg ε)]
  have hT_nn : 0 ≤ T_val := mul_nonneg (inv_nonneg.mpr hsvgd.1.le) (Real.log_nonneg harg_ge)
  have hkl_ind := klDiv_mlsvgdMeasure_const_rem_le hsvgd hc.2.1 hbias.2.1 hmlbias.2.2.1 hk2R
    hε_pos 0 (fun l hl ↦ hmlbias.2.2.2 l hl) T (fun _ ↦ hT_nn) (fun _ _ ↦ rfl)
    (by rw [mlsvgdMeasure_zero, h0, InformationTheory.klDiv_self]; exact bot_le)
    hint hR
  have hd_total : dHell (mlsvgdMeasure flow μ₀ T L : Measure Θ) πtar ≤ ε :=
    dHell_le_of_klDiv_highFidelityLevel hbias hε_pos hε_lt (hkl_ind L (Nat.zero_le L))
  have hlog_eq : Real.log (1 + 2 * (k₂ + R) / ε ^ 2) =
      2 * Real.log (√(ε ^ 2 + 2 * (k₂ + R)) / ε) := by
    rw [show 1 + 2 * (k₂ + R) / ε ^ 2 = (ε ^ 2 + 2 * (k₂ + R)) / ε ^ 2 by field_simp]
    exact log_div_sq_eq_two_mul_log_sqrt ε (add_nonneg (sq_nonneg ε) (mul_nonneg two_pos.le hk2R))
  have hcost : mlsvgdCost c T L ≤
      (2 * c₀ * s ^ (2 * γ) / (lam * γ * Real.log s)) *
        (√(2 * k₁) / ε) ^ (2 * γ / α) * Real.log (√(ε ^ 2 + 2 * (k₂ + R)) / ε) := by
    have hbase := mlsvgdCost_const_le (T := T) hc hbias.2.1 hε_pos hε_lt hT_nn (fun _ _ ↦ le_rfl)
    refine hbase.trans_eq ?_; dsimp [T_val]; rw [hlog_eq]; ring
  exact ⟨L, T, hL_ge, fun _ ↦ hT_nn, hd_total, hcost⟩

/-- Cost complexity bound for continuous multilevel SVGD for an arbitrary initial distribution
`μ₀` (without `πseq 0 = μ₀`), incurring an additional level-`1` initial-KL term
`(c₀ * s ^ γ / lam) * Real.log (max 1 (2 * k₀ / ε ^ 2))`. -/
theorem mlsvgd_cost_complexity_general_init {Θ : Type*} [MeasurableSpace Θ]
    {c : ℕ → ℝ} {c₀ s γ α k₀ k₁ k₂ lam R ε : ℝ}
    {μ₀ πtar : ProbabilityMeasure Θ} {πseq : ℕ → ProbabilityMeasure Θ}
    {flow : ℕ → ℝ → ProbabilityMeasure Θ → ProbabilityMeasure Θ}
    (hc : IsCostBounded c c₀ s γ) (hbias : IsBiasConvergent μ₀ πseq πtar s α k₀ k₁)
    (hsvgd : IsSVGDContracting flow πseq lam) (hmlbias : IsMLBiasConvergentFromOne πseq s α k₂)
    (hk2R : 0 ≤ k₂ + R) (hε_pos : 0 < ε) (hε_lt : ε < √(2 * k₁))
    (hint : ∀ l : ℕ, 2 ≤ l →
      Integrable (llr (πseq (l - 1) : Measure Θ) (πseq l))
        (mlsvgdMeasure flow μ₀
          (fun j ↦ if j = 1 then lam⁻¹ * Real.log (max 1 (2 * k₀ / ε ^ 2))
            else lam⁻¹ * Real.log (1 + 2 * (k₂ + R) / ε ^ 2)) (l - 1)))
    (hR : ∀ l : ℕ, 2 ≤ l →
      klRemainder
        (mlsvgdMeasure flow μ₀
          (fun j ↦ if j = 1 then lam⁻¹ * Real.log (max 1 (2 * k₀ / ε ^ 2))
            else lam⁻¹ * Real.log (1 + 2 * (k₂ + R) / ε ^ 2)) (l - 1) : Measure Θ)
        (πseq (l - 1)) (πseq l) ≤ R) :
    ∃ (L : ℕ) (T : ℕ → ℝ), 1 ≤ L ∧ (∀ l, 0 ≤ T l) ∧
      dHell (mlsvgdMeasure flow μ₀ T L : Measure Θ) πtar ≤ ε ∧
      mlsvgdCost c T L ≤
        (c₀ * s ^ γ / lam) * Real.log (max 1 (2 * k₀ / ε ^ 2)) +
          (2 * c₀ * s ^ (2 * γ) / (lam * γ * Real.log s)) *
            (√(2 * k₁) / ε) ^ (2 * γ / α) *
            Real.log (√(ε ^ 2 + 2 * (k₂ + R)) / ε) := by
  set L := highFidelityLevel s α k₁ ε
  have hL_ge : 1 ≤ L := one_le_highFidelityLevel hc.2.1 hbias.2.1 hε_pos hε_lt
  set T₁ : ℝ := lam⁻¹ * Real.log (max 1 (2 * k₀ / ε ^ 2))
  set T_val : ℝ := lam⁻¹ * Real.log (1 + 2 * (k₂ + R) / ε ^ 2)
  let T : ℕ → ℝ := fun j ↦ if j = 1 then T₁ else T_val
  have hT₁_nn : 0 ≤ T₁ := mul_nonneg (inv_nonneg.mpr hsvgd.1.le) (Real.log_nonneg (le_max_left 1 _))
  have harg_ge : 1 ≤ 1 + 2 * (k₂ + R) / ε ^ 2 := by
    linarith [div_nonneg (by linarith : 0 ≤ 2 * (k₂ + R)) (sq_nonneg ε)]
  have hT_val_nn : 0 ≤ T_val := mul_nonneg (inv_nonneg.mpr hsvgd.1.le) (Real.log_nonneg harg_ge)
  have hT_nn : ∀ l, 0 ≤ T l := fun l ↦ by dsimp [T]; split_ifs <;> assumption
  have hkl_one : InformationTheory.klDiv (mlsvgdMeasure flow μ₀ T 1 : Measure Θ) (πseq 1) ≤
      ENNReal.ofReal (ε ^ 2 / 2) := by
    refine klDiv_flow_one_le hsvgd hbias.2.2.1 (div_pos (sq_pos_of_pos hε_pos) two_pos)
      (hbias.2.2.2.2 1 le_rfl).1 T (hT_nn 1) ?_
    have hq_pos : 0 < 2 * k₀ / ε ^ 2 :=
      div_pos (mul_pos two_pos hbias.2.2.1) (sq_pos_of_pos hε_pos)
    have hlog_le : Real.log (k₀ / (ε ^ 2 / 2)) ≤ Real.log (max 1 (2 * k₀ / ε ^ 2)) := by
      rw [show k₀ / (ε ^ 2 / 2) = 2 * k₀ / ε ^ 2 by field_simp]
      exact Real.log_le_log hq_pos (le_max_right 1 _)
    simpa [T, T₁] using mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hsvgd.1.le)
  have hkl_ind := klDiv_mlsvgdMeasure_const_rem_le hsvgd hc.2.1 hbias.2.1 hmlbias.2.2.1 hk2R
    hε_pos 1 (fun l hl ↦ hmlbias.2.2.2 l hl) T hT_nn
    (fun l hl ↦ by dsimp [T]; split_ifs with h <;> [omega; rfl]) hkl_one hint hR
  have hd_total : dHell (mlsvgdMeasure flow μ₀ T L : Measure Θ) πtar ≤ ε :=
    dHell_le_of_klDiv_highFidelityLevel hbias hε_pos hε_lt (hkl_ind L hL_ge)
  have hlog_eq : Real.log (1 + 2 * (k₂ + R) / ε ^ 2) =
      2 * Real.log (√(ε ^ 2 + 2 * (k₂ + R)) / ε) := by
    rw [show 1 + 2 * (k₂ + R) / ε ^ 2 = (ε ^ 2 + 2 * (k₂ + R)) / ε ^ 2 by field_simp]
    exact log_div_sq_eq_two_mul_log_sqrt ε (add_nonneg (sq_nonneg ε) (mul_nonneg two_pos.le hk2R))
  have hcost : mlsvgdCost c T L ≤
      (c₀ * s ^ γ / lam) * Real.log (max 1 (2 * k₀ / ε ^ 2)) +
        (2 * c₀ * s ^ (2 * γ) / (lam * γ * Real.log s)) *
          (√(2 * k₁) / ε) ^ (2 * γ / α) * Real.log (√(ε ^ 2 + 2 * (k₂ + R)) / ε) := by
    have hbase := mlsvgdCost_with_init_le (T := T) (U := T₁) (T_val := T_val)
      hc hbias.2.1 hε_pos hε_lt hT₁_nn hT_val_nn (by dsimp [T]; linarith)
      (fun l _ hl1 ↦ by simp [T, hl1])
    refine hbase.trans_eq ?_; dsimp [T₁, T_val]; rw [hlog_eq]; ring
  exact ⟨L, T, hL_ge, hT_nn, hd_total, hcost⟩

/-- Improved cost complexity bound for continuous multilevel SVGD when `πseq 0 = μ₀` and the
three-measure Kullback–Leibler remainder decays geometrically as
`klRemainder ... ≤ k₃ * s ^ (-α * l)` along the constant-time trajectory
`T_star = lam⁻¹ * Real.log (s ^ α + (k₂ + k₃) / k₁)`, removing the `log(ε⁻¹)` factor. -/
theorem mlsvgd_cost_complexity_convergent_remainder {Θ : Type*} [MeasurableSpace Θ]
    {c : ℕ → ℝ} {c₀ s γ α k₀ k₁ k₂ k₃ lam ε : ℝ}
    {μ₀ πtar : ProbabilityMeasure Θ} {πseq : ℕ → ProbabilityMeasure Θ}
    {flow : ℕ → ℝ → ProbabilityMeasure Θ → ProbabilityMeasure Θ}
    (hc : IsCostBounded c c₀ s γ) (hbias : IsBiasConvergent μ₀ πseq πtar s α k₀ k₁)
    (hsvgd : IsSVGDContracting flow πseq lam) (hmlbias : IsMLBiasConvergent πseq s α k₂)
    (h0 : πseq 0 = μ₀) (hk23 : 0 ≤ k₂ + k₃) (hε_pos : 0 < ε) (hε_lt : ε < √(2 * k₁))
    (hint : ∀ l : ℕ, 1 ≤ l →
      Integrable (llr (πseq (l - 1) : Measure Θ) (πseq l))
        (mlsvgdMeasure flow μ₀
          (fun _ ↦ lam⁻¹ * Real.log (s ^ α + (k₂ + k₃) / k₁)) (l - 1)))
    (hR : ∀ l : ℕ, 1 ≤ l →
      klRemainder
        (mlsvgdMeasure flow μ₀
          (fun _ ↦ lam⁻¹ * Real.log (s ^ α + (k₂ + k₃) / k₁)) (l - 1) : Measure Θ)
        (πseq (l - 1)) (πseq l) ≤ k₃ * s ^ (-α * (l : ℝ))) :
    ∃ (L : ℕ) (T : ℕ → ℝ), 1 ≤ L ∧ (∀ l, 0 ≤ T l) ∧
      dHell (mlsvgdMeasure flow μ₀ T L : Measure Θ) πtar ≤ ε ∧
      mlsvgdCost c T L ≤
        (c₀ * s ^ (2 * γ) / (lam * γ * Real.log s)) *
          Real.log (s ^ α + (k₂ + k₃) / k₁) * (√(2 * k₁) / ε) ^ (2 * γ / α) := by
  set L := highFidelityLevel s α k₁ ε
  have hL_ge : 1 ≤ L := one_le_highFidelityLevel hc.2.1 hbias.2.1 hε_pos hε_lt
  set T_star : ℝ := lam⁻¹ * Real.log (s ^ α + (k₂ + k₃) / k₁)
  let T : ℕ → ℝ := fun _ ↦ T_star
  have harg_gt : 1 < s ^ α + (k₂ + k₃) / k₁ := by
    linarith [Real.one_lt_rpow hc.2.1 hbias.2.1, div_nonneg hk23 hbias.2.2.2.1.le]
  have hT_nn : 0 ≤ T_star := mul_nonneg (inv_nonneg.mpr hsvgd.1.le) (Real.log_pos harg_gt).le
  have hkl_ind := klDiv_mlsvgdMeasure_decay_rem_le hsvgd hc.2.1 hbias.2.2.2.1
    hmlbias.2.2.1 hk23 0 (fun l hl ↦ hmlbias.2.2.2 l hl) T (fun _ ↦ hT_nn) (fun _ _ ↦ rfl)
    (by rw [mlsvgdMeasure_zero, h0, InformationTheory.klDiv_self]; exact bot_le)
    hint hR
  have hkl_L : InformationTheory.klDiv (mlsvgdMeasure flow μ₀ T L : Measure Θ) (πseq L) ≤
      ENNReal.ofReal (ε ^ 2 / 2) :=
    (hkl_ind L (Nat.zero_le L)).trans
      (ENNReal.ofReal_le_ofReal
        (rpow_neg_highFidelityLevel_le hc.2.1 hbias.2.1 hbias.2.2.2.1 hε_pos))
  have hd_total : dHell (mlsvgdMeasure flow μ₀ T L : Measure Θ) πtar ≤ ε :=
    dHell_le_of_klDiv_highFidelityLevel hbias hε_pos hε_lt hkl_L
  have hcost : mlsvgdCost c T L ≤
      (c₀ * s ^ (2 * γ) / (lam * γ * Real.log s)) *
        Real.log (s ^ α + (k₂ + k₃) / k₁) * (√(2 * k₁) / ε) ^ (2 * γ / α) := by
    have hbase := mlsvgdCost_const_le (T := T) hc hbias.2.1 hε_pos hε_lt hT_nn (fun _ _ ↦ le_rfl)
    refine hbase.trans_eq ?_; dsimp [T_star]; ring
  exact ⟨L, T, hL_ge, fun _ ↦ hT_nn, hd_total, hcost⟩

/-- Improved cost complexity bound for continuous multilevel SVGD for an arbitrary initial
distribution `μ₀` (without `πseq 0 = μ₀`) when the three-measure Kullback–Leibler remainder
decays geometrically as `klRemainder ... ≤ k₃ * s ^ (-α * l)`, using
`T 1 = max T_star (lam⁻¹ * Real.log (k₀ * s ^ α / k₁))`. -/
theorem mlsvgd_cost_complexity_convergent_remainder_general_init {Θ : Type*} [MeasurableSpace Θ]
    {c : ℕ → ℝ} {c₀ s γ α k₀ k₁ k₂ k₃ lam ε : ℝ}
    {μ₀ πtar : ProbabilityMeasure Θ} {πseq : ℕ → ProbabilityMeasure Θ}
    {flow : ℕ → ℝ → ProbabilityMeasure Θ → ProbabilityMeasure Θ}
    (hc : IsCostBounded c c₀ s γ) (hbias : IsBiasConvergent μ₀ πseq πtar s α k₀ k₁)
    (hsvgd : IsSVGDContracting flow πseq lam) (hmlbias : IsMLBiasConvergentFromOne πseq s α k₂)
    (hk23 : 0 ≤ k₂ + k₃) (hε_pos : 0 < ε) (hε_lt : ε < √(2 * k₁))
    (hint : ∀ l : ℕ, 2 ≤ l →
      Integrable (llr (πseq (l - 1) : Measure Θ) (πseq l))
        (mlsvgdMeasure flow μ₀
          (fun j ↦ if j = 1 then
            max (lam⁻¹ * Real.log (s ^ α + (k₂ + k₃) / k₁)) (lam⁻¹ * Real.log (k₀ * s ^ α / k₁))
            else lam⁻¹ * Real.log (s ^ α + (k₂ + k₃) / k₁)) (l - 1)))
    (hR : ∀ l : ℕ, 2 ≤ l →
      klRemainder
        (mlsvgdMeasure flow μ₀
          (fun j ↦ if j = 1 then
            max (lam⁻¹ * Real.log (s ^ α + (k₂ + k₃) / k₁)) (lam⁻¹ * Real.log (k₀ * s ^ α / k₁))
            else lam⁻¹ * Real.log (s ^ α + (k₂ + k₃) / k₁)) (l - 1) : Measure Θ)
        (πseq (l - 1)) (πseq l) ≤ k₃ * s ^ (-α * (l : ℝ))) :
    ∃ (L : ℕ) (T : ℕ → ℝ), 1 ≤ L ∧ (∀ l, 0 ≤ T l) ∧
      dHell (mlsvgdMeasure flow μ₀ T L : Measure Θ) πtar ≤ ε ∧
      mlsvgdCost c T L ≤
        (c₀ * s ^ γ / lam) * Real.log (max 1 (k₀ * s ^ α / k₁)) +
          (c₀ * s ^ (2 * γ) / (lam * γ * Real.log s)) *
            Real.log (s ^ α + (k₂ + k₃) / k₁) * (√(2 * k₁) / ε) ^ (2 * γ / α) := by
  have hs_pos : 0 < s := by linarith [hc.2.1]
  have hs_alpha_pos : 0 < s ^ α := Real.rpow_pos_of_pos hs_pos α
  set L := highFidelityLevel s α k₁ ε
  have hL_ge : 1 ≤ L := one_le_highFidelityLevel hc.2.1 hbias.2.1 hε_pos hε_lt
  set T_star : ℝ := lam⁻¹ * Real.log (s ^ α + (k₂ + k₃) / k₁)
  set T₁_alt : ℝ := lam⁻¹ * Real.log (k₀ * s ^ α / k₁)
  let T : ℕ → ℝ := fun j ↦ if j = 1 then max T_star T₁_alt else T_star
  have harg_gt : 1 < s ^ α + (k₂ + k₃) / k₁ := by
    linarith [Real.one_lt_rpow hc.2.1 hbias.2.1, div_nonneg hk23 hbias.2.2.2.1.le]
  have hT_star_nn : 0 ≤ T_star := mul_nonneg (inv_nonneg.mpr hsvgd.1.le) (Real.log_pos harg_gt).le
  have hT_nn : ∀ l, 0 ≤ T l := fun l ↦ by
    dsimp [T]; split_ifs
    · exact le_max_of_le_left hT_star_nn
    · exact hT_star_nn
  have hkl_one : InformationTheory.klDiv (mlsvgdMeasure flow μ₀ T 1 : Measure Θ) (πseq 1) ≤
      ENNReal.ofReal (k₁ * s ^ (-α * ((1 : ℕ) : ℝ))) := by
    have htarget_pos : 0 < k₁ * s ^ (-α * ((1 : ℕ) : ℝ)) :=
      mul_pos hbias.2.2.2.1 (Real.rpow_pos_of_pos hs_pos _)
    refine klDiv_flow_one_le hsvgd hbias.2.2.1 htarget_pos (hbias.2.2.2.2 1 le_rfl).1 T
      (hT_nn 1) ?_
    have hdiv_eq : k₀ / (k₁ * s ^ (-α * ((1 : ℕ) : ℝ))) = k₀ * s ^ α / k₁ := by
      rw [Nat.cast_one, mul_one, Real.rpow_neg hs_pos.le]; field_simp
    rw [hdiv_eq]
    dsimp [T]; exact le_max_right _ _
  have hkl_ind := klDiv_mlsvgdMeasure_decay_rem_le hsvgd hc.2.1 hbias.2.2.2.1
    hmlbias.2.2.1 hk23 1 (fun l hl ↦ hmlbias.2.2.2 l hl) T hT_nn
    (fun l hl ↦ by dsimp [T]; split_ifs with h <;> [omega; rfl]) hkl_one hint hR
  have hkl_L : InformationTheory.klDiv (mlsvgdMeasure flow μ₀ T L : Measure Θ) (πseq L) ≤
      ENNReal.ofReal (ε ^ 2 / 2) :=
    (hkl_ind L hL_ge).trans
      (ENNReal.ofReal_le_ofReal
        (rpow_neg_highFidelityLevel_le hc.2.1 hbias.2.1 hbias.2.2.2.1 hε_pos))
  have hd_total : dHell (mlsvgdMeasure flow μ₀ T L : Measure Θ) πtar ≤ ε :=
    dHell_le_of_klDiv_highFidelityLevel hbias hε_pos hε_lt hkl_L
  have hcost : mlsvgdCost c T L ≤
      (c₀ * s ^ γ / lam) * Real.log (max 1 (k₀ * s ^ α / k₁)) +
        (c₀ * s ^ (2 * γ) / (lam * γ * Real.log s)) *
          Real.log (s ^ α + (k₂ + k₃) / k₁) * (√(2 * k₁) / ε) ^ (2 * γ / α) := by
    set U : ℝ := lam⁻¹ * Real.log (max 1 (k₀ * s ^ α / k₁))
    have hU_nn : 0 ≤ U := mul_nonneg (inv_nonneg.mpr hsvgd.1.le) (Real.log_nonneg (le_max_left 1 _))
    have hT1_le : T 1 ≤ U + T_star := by
      have hU_eq : max 0 T₁_alt = U :=
        max_zero_inv_mul_log_eq hsvgd.1 (div_pos (mul_pos hbias.2.2.1 hs_alpha_pos) hbias.2.2.2.1)
      dsimp [T]; rw [← hU_eq]
      exact max_le (by linarith [le_max_left 0 T₁_alt]) (by linarith [le_max_right 0 T₁_alt])
    have hbase := mlsvgdCost_with_init_le (T := T) (U := U) (T_val := T_star)
      hc hbias.2.1 hε_pos hε_lt hU_nn hT_star_nn hT1_le (fun l _ hl1 ↦ by simp [T, hl1])
    refine hbase.trans_eq ?_; dsimp [U, T_star]; ring
  exact ⟨L, T, hL_ge, hT_nn, hd_total, hcost⟩

end MultilevelComplexity

end Papers.arxiv_2104_01945

end
