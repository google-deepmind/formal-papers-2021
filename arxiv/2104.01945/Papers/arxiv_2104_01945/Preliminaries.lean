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

public import PaperLib.InformationTheory.KullbackLeibler.ReferenceTriangle
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Preliminaries for Multilevel Stein Variational Gradient Descent

This module formalizes the foundational probability divergences, $L^2(\mu)$ norms, continuous
and discrete Stein variational gradient descent (SVGD) dynamics, weak mean-field continuity
equation, and multilevel cost/measure recursions from Section 2, Section 3.1, and Appendix A of
Alsup, Venturi, and Peherstorfer (`arXiv:2104.01945v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2104.01945».dHell`, `Papers.«arxiv-2104.01945».dHell_def`,
  `Papers.«arxiv-2104.01945».dHell_self`, `Papers.«arxiv-2104.01945».dHell_comm`,
  `Papers.«arxiv-2104.01945».dHell_nonneg`, `Papers.«arxiv-2104.01945».dHell_triangle`,
  `Papers.«arxiv-2104.01945».dHell_eq_zero_iff`,
  `Papers.«arxiv-2104.01945».two_mul_sq_dHell_eq_integral_of_ac`,
  `Papers.«arxiv-2104.01945».two_mul_sq_dHell_le_klDiv`,
  `Papers.«arxiv-2104.01945».two_mul_sq_dHell_le_toReal_klDiv`,
  `Papers.«arxiv-2104.01945».dHell_le_half_of_klDiv_le`,
  `Papers.«arxiv-2104.01945».dHell_le_one`: scaled Hellinger distance $d_{\mathrm{H}}(\mu, \eta)$
  and its metric and Kullback–Leibler comparison properties.
* `Papers.«arxiv-2104.01945».l2Norm`, `Papers.«arxiv-2104.01945».l2Norm_def`,
  `Papers.«arxiv-2104.01945».l2Norm_nonneg`,
  `Papers.«arxiv-2104.01945».sq_l2Norm_eq_integral`: $L^2(\mu)$ norm $\|f\|_{L^2(\mu)}$ and its
  Bochner integral identity for square-integrable functions.
* `Papers.«arxiv-2104.01945».svgdVelocityField`,
  `Papers.«arxiv-2104.01945».svgdVelocityField_def`,
  `Papers.«arxiv-2104.01945».svgdVelocityField_apply`,
  `Papers.«arxiv-2104.01945».svgdVelocityField_empirical`,
  `Papers.«arxiv-2104.01945».IsSVGDParticleODE`,
  `Papers.«arxiv-2104.01945».svgdEulerStep`, `Papers.«arxiv-2104.01945».svgdEulerStep_def`,
  `Papers.«arxiv-2104.01945».svgdEulerStep_apply`,
  `Papers.«arxiv-2104.01945».svgdEulerTrajectory`,
  `Papers.«arxiv-2104.01945».svgdEulerTrajectory_zero`,
  `Papers.«arxiv-2104.01945».svgdEulerTrajectory_succ`,
  `Papers.«arxiv-2104.01945».svgdEulerStep_eq_add_smul_svgdVelocityField`,
  `Papers.«arxiv-2104.01945».IsWeakMeanFieldSVGD`,
  `Papers.«arxiv-2104.01945».isWeakMeanFieldSVGD_empirical_of_ODE`: SVGD velocity field,
  particle ODE, forward Euler discretization, and weak mean-field PDE solved by empirical
  particle trajectories.
* `Papers.«arxiv-2104.01945».singleLevelCost`, `Papers.«arxiv-2104.01945».singleLevelCost_def`,
  `Papers.«arxiv-2104.01945».singleLevelCost_apply`,
  `Papers.«arxiv-2104.01945».singleLevelCost_nonneg`,
  `Papers.«arxiv-2104.01945».mlsvgdMeasure`, `Papers.«arxiv-2104.01945».mlsvgdMeasure_zero`,
  `Papers.«arxiv-2104.01945».mlsvgdMeasure_succ`, `Papers.«arxiv-2104.01945».mlsvgdMeasure_one`,
  `Papers.«arxiv-2104.01945».mlsvgdCost`, `Papers.«arxiv-2104.01945».mlsvgdCost_def`,
  `Papers.«arxiv-2104.01945».mlsvgdCost_zero`, `Papers.«arxiv-2104.01945».mlsvgdCost_one`,
  `Papers.«arxiv-2104.01945».mlsvgdCost_succ`, `Papers.«arxiv-2104.01945».mlsvgdCost_nonneg`,
  `Papers.«arxiv-2104.01945».mlsvgdCost_le_of_le`: single-level computational cost, multilevel
  hierarchy evolution, and multilevel cost complexity sum.

## Source correspondence

* `arXiv:2104.01945v1`, Section 2.1: SVGD particle ODE (Eq. (1)), forward Euler update
  (Eq. (2)), and mean-field PDE (Eq. (3)).
* `arXiv:2104.01945v1`, Section 2.2: single-level computational cost (Eq. (4)) and
  Hellinger–KL divergence inequality (Remark 1, Eq. (5)).
* `arXiv:2104.01945v1`, Section 3.1: continuous multilevel SVGD measure recursion and total
  computational cost (Eq. (6)).
* `arXiv:2104.01945v1`, Appendix A: Hellinger distance (Eq. (46)), Kullback–Leibler divergence
  (Eq. (47)), and $L^2(\mu)$ norm (Eq. (49)).
-/

public section

open MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2104_01945

/-! ### Private empirical-measure integration helpers -/

section PrivateHelpers

private lemma integrable_finset_sum_dirac {ι X E : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [NormedAddCommGroup E] (s : Finset ι) (y : ι → X)
    (f : X → E) :
    Integrable f (∑ j ∈ s, Measure.dirac (y j)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [integrable_zero_measure]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact integrable_add_measure.mpr ⟨integrable_dirac eNorm_lt_top, ih⟩

private lemma integral_finset_sum_dirac {ι X E : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (y : ι → X) (f : X → E) :
    ∫ x, f x ∂(∑ j ∈ s, Measure.dirac (y j)) = ∑ j ∈ s, f (y j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha,
        integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_finset_sum_dirac s y f),
        integral_dirac, ih, Finset.sum_insert ha]

private lemma integral_empirical {d N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → E) :
    ∫ θ, f θ ∂(ENNReal.ofReal (N : ℝ)⁻¹ • ∑ j : Fin N, Measure.dirac (x j)) =
      (N : ℝ)⁻¹ • ∑ j : Fin N, f (x j) := by
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_finset_sum_dirac Finset.univ x f]

end PrivateHelpers

/-! ### Divergences and $L^2(\mu)$ norm -/

section DivergencesAndL2

/-- The scaled Hellinger distance $d_{\mathrm{H}}(\mu, \eta)$ between measures `μ` and `η` on a
measurable space `Θ`, defined as `InformationTheory.hellingerMetric μ η`. -/
noncomputable def dHell {Θ : Type*} [MeasurableSpace Θ] (μ η : Measure Θ) : ℝ :=
  InformationTheory.hellingerMetric μ η

/-- Definitional formula for `dHell`. -/
theorem dHell_def {Θ : Type*} [MeasurableSpace Θ] (μ η : Measure Θ) :
    dHell μ η = InformationTheory.hellingerMetric μ η := by
  rfl

/-- The scaled Hellinger distance from any measure to itself is zero. -/
@[simp, grind =]
theorem dHell_self {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) :
    dHell μ μ = 0 := by
  simp [dHell_def]

/-- Symmetry of the scaled Hellinger distance. -/
theorem dHell_comm {Θ : Type*} [MeasurableSpace Θ] (μ η : Measure Θ) :
    dHell μ η = dHell η μ :=
  InformationTheory.hellingerMetric_comm μ η

/-- The scaled Hellinger distance is always nonnegative. -/
theorem dHell_nonneg {Θ : Type*} [MeasurableSpace Θ] (μ η : Measure Θ) :
    0 ≤ dHell μ η :=
  InformationTheory.hellingerMetric_nonneg μ η

/-- Triangle inequality for the scaled Hellinger distance on finite measures. -/
theorem dHell_triangle {Θ : Type*} [MeasurableSpace Θ] (μ ν η : Measure Θ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure η] :
    dHell μ η ≤ dHell μ ν + dHell ν η :=
  InformationTheory.hellingerMetric_triangle μ ν η

/-- For finite measures `μ` and `η`, `dHell μ η = 0` if and only if `μ = η`. -/
@[simp, grind =]
theorem dHell_eq_zero_iff {Θ : Type*} [MeasurableSpace Θ] {μ η : Measure Θ}
    [IsFiniteMeasure μ] [IsFiniteMeasure η] :
    dHell μ η = 0 ↔ μ = η :=
  InformationTheory.hellingerMetric_eq_zero_iff

/-- Dominating-measure integral formula for `2 * dHell μ η ^ 2` on finite measures. -/
theorem two_mul_sq_dHell_eq_integral_of_ac {Θ : Type*} [MeasurableSpace Θ]
    {μ η ξ : Measure Θ} [IsFiniteMeasure μ] [IsFiniteMeasure η] [SigmaFinite ξ]
    (hμ : μ ≪ ξ) (hη : η ≪ ξ) :
    2 * dHell μ η ^ 2 =
      ∫ θ, (√((μ.rnDeriv ξ θ).toReal) - √((η.rnDeriv ξ θ).toReal)) ^ 2 ∂ξ :=
  InformationTheory.two_mul_sq_hellingerMetric_eq_integral_of_ac hμ hη

/-- Comparison between squared scaled Hellinger distance and Kullback–Leibler divergence on
finite measures: `ENNReal.ofReal (2 * dHell μ η ^ 2) ≤ InformationTheory.klDiv μ η`. -/
theorem two_mul_sq_dHell_le_klDiv {Θ : Type*} [MeasurableSpace Θ]
    (μ η : Measure Θ) [IsFiniteMeasure μ] [IsFiniteMeasure η] :
    ENNReal.ofReal (2 * dHell μ η ^ 2) ≤ InformationTheory.klDiv μ η :=
  InformationTheory.ofReal_two_mul_sq_hellingerMetric_le_klDiv μ η

/-- Real-valued comparison `2 * dHell μ η ^ 2 ≤ (InformationTheory.klDiv μ η).toReal` when
`InformationTheory.klDiv μ η ≠ ⊤` on finite measures. -/
theorem two_mul_sq_dHell_le_toReal_klDiv {Θ : Type*} [MeasurableSpace Θ]
    {μ η : Measure Θ} [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (hfin : InformationTheory.klDiv μ η ≠ ⊤) :
    2 * dHell μ η ^ 2 ≤ (InformationTheory.klDiv μ η).toReal :=
  InformationTheory.two_mul_sq_hellingerMetric_le_toReal_klDiv hfin

/-- If `InformationTheory.klDiv μ η ≤ ENNReal.ofReal (ε ^ 2 / 2)` for `0 ≤ ε`, then
`dHell μ η ≤ ε / 2`. -/
theorem dHell_le_half_of_klDiv_le {Θ : Type*} [MeasurableSpace Θ]
    {μ η : Measure Θ} [IsFiniteMeasure μ] [IsFiniteMeasure η]
    {ε : ℝ} (hε : 0 ≤ ε) (hkl : InformationTheory.klDiv μ η ≤ ENNReal.ofReal (ε ^ 2 / 2)) :
    dHell μ η ≤ ε / 2 :=
  InformationTheory.hellingerMetric_le_half_of_klDiv_le hε hkl

/-- For probability measures `μ` and `η`, `dHell μ η ≤ 1`. -/
theorem dHell_le_one {Θ : Type*} [MeasurableSpace Θ]
    (μ η : Measure Θ) [IsProbabilityMeasure μ] [IsProbabilityMeasure η] :
    dHell μ η ≤ 1 :=
  InformationTheory.hellingerMetric_le_one μ η

/-- The $L^2(\mu)$ norm $\|f\|_{L^2(\mu)}$ of a function `f : Θ → F` with values in a normed
additive commutative group `F`, defined via `MeasureTheory.eLpNorm`. -/
noncomputable def l2Norm {Θ F : Type*} [MeasurableSpace Θ] [NormedAddCommGroup F]
    (μ : Measure Θ) (f : Θ → F) : ℝ :=
  (MeasureTheory.eLpNorm f 2 μ).toReal

/-- Definitional formula for `l2Norm`. -/
theorem l2Norm_def {Θ F : Type*} [MeasurableSpace Θ] [NormedAddCommGroup F]
    (μ : Measure Θ) (f : Θ → F) :
    l2Norm μ f = (MeasureTheory.eLpNorm f 2 μ).toReal := by
  rfl

/-- The $L^2(\mu)$ norm is always nonnegative. -/
theorem l2Norm_nonneg {Θ F : Type*} [MeasurableSpace Θ] [NormedAddCommGroup F]
    (μ : Measure Θ) (f : Θ → F) :
    0 ≤ l2Norm μ f :=
  ENNReal.toReal_nonneg

/-- For a square-integrable function `f` (`MemLp f 2 μ`), the squared $L^2(\mu)$ norm equals the
Bochner integral `∫ θ, ‖f θ‖ ^ 2 ∂μ`. -/
theorem sq_l2Norm_eq_integral {Θ F : Type*} [MeasurableSpace Θ] [NormedAddCommGroup F]
    {μ : Measure Θ} {f : Θ → F} (hf : MemLp f 2 μ) :
    (l2Norm μ f) ^ 2 = ∫ θ, ‖f θ‖ ^ 2 ∂μ := by
  rw [l2Norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable, ← ENNReal.toReal_rpow,
    ← integral_toReal (hf.aestronglyMeasurable.eNorm.pow_const _)
      (ae_of_all _ fun θ ↦ ENNReal.rpow_lt_top_of_nonneg (by positivity) eNorm_ne_top),
    ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]
  simp

end DivergencesAndL2

/-! ### SVGD velocity field, particle ODE, forward Euler scheme, and weak mean-field PDE -/

section SVGD

/-- The SVGD velocity field at `θ ∈ ℝ^d` induced by kernel `K`, first-argument kernel gradient
`grad1K`, target score `scoreEta = ∇ log η`, and measure `μ`:
`∫ θ', K θ' θ • scoreEta θ' + grad1K θ' θ ∂μ`. -/
noncomputable def svgdVelocityField {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scoreEta : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ θ', K θ' θ • scoreEta θ' + grad1K θ' θ ∂μ

/-- Definitional formula for `svgdVelocityField`. -/
theorem svgdVelocityField_def {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scoreEta : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d)) :
    svgdVelocityField K grad1K scoreEta μ θ =
      ∫ θ', K θ' θ • scoreEta θ' + grad1K θ' θ ∂μ := by
  rfl

/-- Pointwise evaluation of `svgdVelocityField`. -/
@[simp, grind =]
theorem svgdVelocityField_apply {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scoreEta : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d)) :
    svgdVelocityField K grad1K scoreEta μ θ =
      ∫ θ', K θ' θ • scoreEta θ' + grad1K θ' θ ∂μ := by
  rfl

/-- Evaluation of the SVGD velocity field at an empirical measure of `N` particles (`0 < N`). -/
theorem svgdVelocityField_empirical {d N : ℕ} (hN : 0 < N)
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scoreEta : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    svgdVelocityField K grad1K scoreEta
        (ENNReal.ofReal (N : ℝ)⁻¹ • ∑ j : Fin N, Measure.dirac (x j)) θ =
      (N : ℝ)⁻¹ • ∑ j : Fin N, (K (x j) θ • scoreEta (x j) + grad1K (x j) θ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [svgdVelocityField_apply, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hN_pos.le),
    integral_finset_sum_dirac Finset.univ x _]

/-- The continuous-time SVGD particle system of ordinary differential equations for `N` particles
in `ℝ^d`. -/
@[expose] def IsSVGDParticleODE {d N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scoreEta : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (i : Fin N) (t : ℝ),
    HasDerivAt (θ i)
      ((N : ℝ)⁻¹ • ∑ j : Fin N, (K (θ j t) (θ i t) • scoreEta (θ j t) + grad1K (θ j t) (θ i t)))
      t

/-- One forward Euler step of step size `δ` for the SVGD particle ODE. -/
noncomputable def svgdEulerStep {d N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scoreEta : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  θ i + (δ / (N : ℝ)) •
    (∑ j : Fin N, grad1K (θ j) (θ i) + ∑ j : Fin N, K (θ j) (θ i) • scoreEta (θ j))

/-- Definitional formula for `svgdEulerStep`. -/
theorem svgdEulerStep_def {d N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scoreEta : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    svgdEulerStep K grad1K scoreEta δ θ i =
      θ i + (δ / (N : ℝ)) •
        (∑ j : Fin N, grad1K (θ j) (θ i) + ∑ j : Fin N, K (θ j) (θ i) • scoreEta (θ j)) := by
  rfl

/-- Pointwise evaluation of `svgdEulerStep`. -/
@[simp, grind =]
theorem svgdEulerStep_apply {d N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scoreEta : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    svgdEulerStep K grad1K scoreEta δ θ i =
      θ i + (δ / (N : ℝ)) •
        (∑ j : Fin N, grad1K (θ j) (θ i) + ∑ j : Fin N, K (θ j) (θ i) • scoreEta (θ j)) := by
  rfl

/-- Discrete-time forward Euler SVGD trajectory starting from initial particle configuration `θ₀`
with constant step size `δ`. -/
noncomputable def svgdEulerTrajectory {d N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scoreEta : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : ℝ) (θ₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin N → EuclideanSpace ℝ (Fin d)
  | 0 => θ₀
  | k + 1 => svgdEulerStep K grad1K scoreEta δ (svgdEulerTrajectory K grad1K scoreEta δ θ₀ k)

/-- Initial particle configuration of `svgdEulerTrajectory` at step `0`. -/
@[simp, grind =]
theorem svgdEulerTrajectory_zero {d N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scoreEta : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : ℝ) (θ₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    svgdEulerTrajectory K grad1K scoreEta δ θ₀ 0 = θ₀ := by
  rfl

/-- Recursive step relation for `svgdEulerTrajectory`. -/
@[simp, grind =]
theorem svgdEulerTrajectory_succ {d N : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scoreEta : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : ℝ) (θ₀ : Fin N → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    svgdEulerTrajectory K grad1K scoreEta δ θ₀ (k + 1) =
      svgdEulerStep K grad1K scoreEta δ (svgdEulerTrajectory K grad1K scoreEta δ θ₀ k) := by
  rfl

/-- Expressing the forward Euler SVGD step in terms of the SVGD velocity field evaluated at the
empirical particle distribution. -/
theorem svgdEulerStep_eq_add_smul_svgdVelocityField {d N : ℕ} (hN : 0 < N)
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scoreEta : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    svgdEulerStep K grad1K scoreEta δ θ i =
      θ i + δ • svgdVelocityField K grad1K scoreEta
        (ENNReal.ofReal (N : ℝ)⁻¹ • ∑ j : Fin N, Measure.dirac (θ j)) (θ i) := by
  rw [svgdEulerStep_apply, svgdVelocityField_empirical hN, smul_smul, ← div_eq_mul_inv,
    ← Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ add_comm _ _

/-- Weak formulation of the mean-field SVGD continuity PDE on `[0, ∞)`: for every compactly
supported differentiable test function `φ` and every `t ≥ 0`,
`d/dt ∫ φ dμ_t = ∫ ⟨∇φ, svgdVelocityField K grad1K scoreEta (μ t)⟩ dμ_t`. -/
@[expose] def IsWeakMeanFieldSVGD {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scoreEta : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : ℝ → Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ), Differentiable ℝ φ → HasCompactSupport φ →
    ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s ↦ ∫ θ, φ θ ∂(μ s))
        (∫ θ, ⟪gradient φ θ, svgdVelocityField K grad1K scoreEta (μ t) θ⟫_ℝ ∂(μ t)) t

/-- Any `N`-particle solution (`0 < N`) of the SVGD particle ODE induces an empirical measure
trajectory satisfying the weak mean-field SVGD continuity equation. -/
theorem isWeakMeanFieldSVGD_empirical_of_ODE {d N : ℕ} (hN : 0 < N)
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad1K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (scoreEta : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (hODE : IsSVGDParticleODE K grad1K scoreEta θ) :
    IsWeakMeanFieldSVGD K grad1K scoreEta
      (fun t ↦ ENNReal.ofReal (N : ℝ)⁻¹ • ∑ i : Fin N, Measure.dirac (θ i t)) := by
  intro φ hφ hsupp t ht
  let μ : ℝ → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun s ↦ ENNReal.ofReal (N : ℝ)⁻¹ • ∑ i : Fin N, Measure.dirac (θ i s)
  have hLHS : ∀ s, ∫ x, φ x ∂(μ s) = (N : ℝ)⁻¹ * ∑ i : Fin N, φ (θ i s) := fun s ↦ by
    simpa only [smul_eq_mul] using integral_empirical (fun i ↦ θ i s) φ
  have hRHS :
      ∫ x, ⟪gradient φ x, svgdVelocityField K grad1K scoreEta (μ t) x⟫_ℝ ∂(μ t) =
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          ⟪gradient φ (θ i t), svgdVelocityField K grad1K scoreEta (μ t) (θ i t)⟫_ℝ := by
    simpa only [smul_eq_mul] using
      integral_empirical (fun i ↦ θ i t)
        (fun x ↦ ⟪gradient φ x, svgdVelocityField K grad1K scoreEta (μ t) x⟫_ℝ)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (fun s ↦ φ (θ i s))
        ⟪gradient φ (θ i t), svgdVelocityField K grad1K scoreEta (μ t) (θ i t)⟫_ℝ t := by
    intro i _
    have hθi : HasDerivAt (θ i) (svgdVelocityField K grad1K scoreEta (μ t) (θ i t)) t := by
      dsimp only [μ]
      rw [svgdVelocityField_empirical hN]
      exact hODE i t
    simpa only [InnerProductSpace.toDual_apply_apply, Function.comp_def] using
      (hφ (θ i t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hθi
  have hsum : HasDerivAt (fun s ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, φ (θ i s))
      ((N : ℝ)⁻¹ * ∑ i : Fin N,
        ⟪gradient φ (θ i t), svgdVelocityField K grad1K scoreEta (μ t) (θ i t)⟫_ℝ) t := by
    simpa only [Finset.sum_apply] using (HasDerivAt.sum hterm).const_mul (N : ℝ)⁻¹
  rw [hRHS]
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall hLHS)

end SVGD

/-! ### Single-level and multilevel cost and measure hierarchy -/

section CostAndHierarchy

/-- Computational cost `c_L * T` of continuous single-level SVGD at level `L` up to time `T`. -/
def singleLevelCost (cL T : ℝ) : ℝ := cL * T

/-- Definitional formula for `singleLevelCost`. -/
theorem singleLevelCost_def (cL T : ℝ) : singleLevelCost cL T = cL * T := by
  rfl

/-- Evaluation of `singleLevelCost`. -/
@[simp, grind =]
theorem singleLevelCost_apply (cL T : ℝ) : singleLevelCost cL T = cL * T := by
  rfl

/-- Nonnegativity of `singleLevelCost` when unit cost `cL` and integration time `T` are
nonnegative. -/
theorem singleLevelCost_nonneg {cL T : ℝ} (hc : 0 ≤ cL) (hT : 0 ≤ T) :
    0 ≤ singleLevelCost cL T :=
  mul_nonneg hc hT

/-- Iterative measure hierarchy generated by continuous multilevel SVGD: starting at `μ₀` at level
`0`, level `l + 1` evolves the level-`l` measure for time `T (l + 1)` under `flow (l + 1)`. -/
def mlsvgdMeasure {Θ : Type*} [MeasurableSpace Θ]
    (flow : ℕ → ℝ → ProbabilityMeasure Θ → ProbabilityMeasure Θ)
    (μ₀ : ProbabilityMeasure Θ) (T : ℕ → ℝ) : ℕ → ProbabilityMeasure Θ
  | 0 => μ₀
  | l + 1 => flow (l + 1) (T (l + 1)) (mlsvgdMeasure flow μ₀ T l)

/-- Level-`0` base distribution of `mlsvgdMeasure`. -/
@[simp, grind =]
theorem mlsvgdMeasure_zero {Θ : Type*} [MeasurableSpace Θ]
    (flow : ℕ → ℝ → ProbabilityMeasure Θ → ProbabilityMeasure Θ)
    (μ₀ : ProbabilityMeasure Θ) (T : ℕ → ℝ) :
    mlsvgdMeasure flow μ₀ T 0 = μ₀ := by
  rfl

/-- Level-`l + 1` transition of `mlsvgdMeasure`. -/
@[simp, grind =]
theorem mlsvgdMeasure_succ {Θ : Type*} [MeasurableSpace Θ]
    (flow : ℕ → ℝ → ProbabilityMeasure Θ → ProbabilityMeasure Θ)
    (μ₀ : ProbabilityMeasure Θ) (T : ℕ → ℝ) (l : ℕ) :
    mlsvgdMeasure flow μ₀ T (l + 1) =
      flow (l + 1) (T (l + 1)) (mlsvgdMeasure flow μ₀ T l) := by
  rfl

/-- Level-`1` distribution of `mlsvgdMeasure`. -/
theorem mlsvgdMeasure_one {Θ : Type*} [MeasurableSpace Θ]
    (flow : ℕ → ℝ → ProbabilityMeasure Θ → ProbabilityMeasure Θ)
    (μ₀ : ProbabilityMeasure Θ) (T : ℕ → ℝ) :
    mlsvgdMeasure flow μ₀ T 1 = flow 1 (T 1) μ₀ := by
  rfl

/-- Total computational cost `∑ l ∈ Finset.Icc 1 L, c l * T l` of multilevel SVGD across levels
`1, …, L`. -/
def mlsvgdCost (c T : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 L, c l * T l

/-- Definitional formula for `mlsvgdCost`. -/
theorem mlsvgdCost_def (c T : ℕ → ℝ) (L : ℕ) :
    mlsvgdCost c T L = ∑ l ∈ Finset.Icc 1 L, c l * T l := by
  rfl

/-- At level `L = 0`, `mlsvgdCost` vanishes. -/
@[simp, grind =]
theorem mlsvgdCost_zero (c T : ℕ → ℝ) : mlsvgdCost c T 0 = 0 := by
  simp [mlsvgdCost_def]

/-- At level `L = 1`, `mlsvgdCost` equals `c 1 * T 1`. -/
theorem mlsvgdCost_one (c T : ℕ → ℝ) : mlsvgdCost c T 1 = c 1 * T 1 := by
  simp [mlsvgdCost_def]

/-- Recursive decomposition of `mlsvgdCost` at level `L + 1`. -/
theorem mlsvgdCost_succ (c T : ℕ → ℝ) (L : ℕ) :
    mlsvgdCost c T (L + 1) = mlsvgdCost c T L + c (L + 1) * T (L + 1) := by
  rw [mlsvgdCost_def, mlsvgdCost_def, Finset.sum_Icc_succ_top (by omega)]

/-- Nonnegativity of `mlsvgdCost` when per-level unit costs and integration times are nonnegative
on levels `1, …, L`. -/
theorem mlsvgdCost_nonneg {c T : ℕ → ℝ} (L : ℕ)
    (hc : ∀ l ∈ Finset.Icc 1 L, 0 ≤ c l) (hT : ∀ l ∈ Finset.Icc 1 L, 0 ≤ T l) :
    0 ≤ mlsvgdCost c T L :=
  Finset.sum_nonneg fun l hl ↦ mul_nonneg (hc l hl) (hT l hl)

/-- Monotonicity of `mlsvgdCost` under levelwise upper bounds on `c l * T l` over `1, …, L`. -/
theorem mlsvgdCost_le_of_le {c₁ T₁ c₂ T₂ : ℕ → ℝ} (L : ℕ)
    (h : ∀ l ∈ Finset.Icc 1 L, c₁ l * T₁ l ≤ c₂ l * T₂ l) :
    mlsvgdCost c₁ T₁ L ≤ mlsvgdCost c₂ T₂ L :=
  Finset.sum_le_sum h

end CostAndHierarchy

end Papers.arxiv_2104_01945

end
