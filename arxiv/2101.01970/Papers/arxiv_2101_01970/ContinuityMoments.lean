module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Michael Herty, Dante Kalise,
   Chiara Segala, "Moment-Driven Predictive Control of Mean-Field Collective Dynamics",
   arXiv:2101.01970, https://arxiv.org/abs/2101.01970, DOI: https://doi.org/10.1137/21m1391559.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01970.MeasureMoments
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Endpoint
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Basic

/-!
# Empirical Measures, Liouville's Identity, and Continuity-Equation Moment Calculus

This module develops empirical particle measures, Liouville differentiation, Lagrangian
continuity-equation solutions for finite-agent trajectories, and compact-support first-order and
phase-space velocity-marginal moment evolution along `TauCeti.IsContinuityEquation` on
`EuclideanSpace ℝ (Fin d)` under standard Lean axioms:

1. **Empirical measures and Liouville's identity**: `empiricalMeasure` and `empiricalJointMeasure`
   via `TauCeti.Probability.empiricalMeasureOfFintype`, marginal projections, instantaneous
   Liouville differentiation, and `isContinuityEquation_empiricalMeasureOfFintype`.
2. **Compact-support continuity-equation test-function and moment calculus**: spatial `C¹` cutoff
   formulas, `integral_sub_integral_eq_intervalIntegral_fderiv`, `HasDerivAt` of `firstMoment`,
   `secondMoment`, `measureVariance`, and joint inner-product cross-moments.
3. **Kinetic phase-space velocity-marginal moment calculus**: continuity and `HasDerivAt` of
   `firstMoment (g r).snd`, `secondMoment (g r).snd`, and `measureVariance (g r).snd` along
   phase-space solutions of `TauCeti.IsContinuityEquation`.

## Main declarations
* `Papers.«arxiv-2101.01970».empiricalMeasure`, `empiricalJointMeasure`,
  `hasDerivAt_integral_empiricalJointMeasure`, `isContinuityEquation_empiricalMeasureOfFintype`.
* `Papers.«arxiv-2101.01970».integral_sub_integral_eq_intervalIntegral_fderiv`,
  `hasDerivAt_firstMoment_of_isContinuityEquation`,
  `hasDerivAt_secondMoment_of_isContinuityEquation`,
  `hasDerivAt_measureVariance_of_isContinuityEquation`,
  `hasDerivAt_integral_inner_of_isContinuityEquation`.
* `Papers.«arxiv-2101.01970».hasDerivAt_firstMoment_snd_of_isContinuityEquation`,
  `hasDerivAt_secondMoment_snd_of_isContinuityEquation`,
  `hasDerivAt_measureVariance_snd_of_isContinuityEquation`.

## Source correspondence
* `arXiv:2101.01970v2` (`AHKS21.tex`):
  * Section 3 (`\label{sec:mean-field}`, lines 263–575): empirical laws, joint continuity-equation
    moment and cross-moment evolution (`\label{lem:sigmaFFA}`, `\label{sigma_CL}`).
  * Section 5.2 (`\eqref{eq:MF_CS}`, lines 808–815): kinetic phase-space velocity-marginal moment
    and variance evolution (`hasDerivAt_firstMoment_snd_of_isContinuityEquation`,
    `hasDerivAt_secondMoment_snd_of_isContinuityEquation`,
    `hasDerivAt_measureVariance_snd_of_isContinuityEquation`).

## Formalization notes
None.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2101_01970

section EmpiricalAndContinuityMoments

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Phase(" d ")" => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

/-- Empirical probability measure of `N` particles in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def empiricalMeasure {d N : ℕ} [NeZero N] (v : Fin N → Euc(d)) :
    ProbabilityMeasure (Euc(d)) :=
  TauCeti.Probability.empiricalMeasureOfFintype v

theorem empiricalMeasure_def {d N : ℕ} [NeZero N] (v : Fin N → Euc(d)) :
    empiricalMeasure v = TauCeti.Probability.empiricalMeasureOfFintype v := by rfl

/-- Empirical joint probability measure of coupled `N`-particle configurations `(v, w)`. -/
noncomputable def empiricalJointMeasure {d N : ℕ} [NeZero N] (v w : Fin N → Euc(d)) :
    ProbabilityMeasure (Phase(d)) :=
  TauCeti.Probability.empiricalMeasureOfFintype fun i ↦ (v i, w i)

theorem empiricalJointMeasure_def {d N : ℕ} [NeZero N] (v w : Fin N → Euc(d)) :
    empiricalJointMeasure v w =
      TauCeti.Probability.empiricalMeasureOfFintype fun i ↦ (v i, w i) := by rfl

/-- Averaging formula for integrating a strongly measurable function against `empiricalMeasure`. -/
theorem integral_empiricalMeasure {d N : ℕ} [NeZero N] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (v : Fin N → Euc(d)) {f : Euc(d) → F} (hf : StronglyMeasurable f) :
    ∫ y, f y ∂(empiricalMeasure v : Measure (Euc(d))) = (N : ℝ)⁻¹ • ∑ i : Fin N, f (v i) := by
  rw [empiricalMeasure_def, TauCeti.Probability.integral_empiricalMeasureOfFintype hf,
    Fintype.card_fin]

/-- Averaging formula for integrating against `empiricalJointMeasure`. -/
theorem integral_empiricalJointMeasure {d N : ℕ} [NeZero N] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (v w : Fin N → Euc(d)) {f : Phase(d) → F} (hf : StronglyMeasurable f) :
    ∫ p, f p ∂(empiricalJointMeasure v w : Measure (Phase(d))) =
      (N : ℝ)⁻¹ • ∑ i : Fin N, f (v i, w i) := by
  rw [empiricalJointMeasure_def, TauCeti.Probability.integral_empiricalMeasureOfFintype hf,
    Fintype.card_fin]

/-- First marginal of `empiricalJointMeasure v w` equals `empiricalMeasure v`. -/
@[simp]
theorem fst_empiricalJointMeasure {d N : ℕ} [NeZero N] (v w : Fin N → Euc(d)) :
    (empiricalJointMeasure v w : Measure (Phase(d))).fst =
      (empiricalMeasure v : Measure (Euc(d))) := by
  rw [Measure.fst, empiricalJointMeasure_def, empiricalMeasure_def,
    ← ProbabilityMeasure.toMeasure_map,
    TauCeti.Probability.map_empiricalMeasureOfFintype measurable_fst]; rfl

/-- Second marginal of `empiricalJointMeasure v w` equals `empiricalMeasure w`. -/
@[simp]
theorem snd_empiricalJointMeasure {d N : ℕ} [NeZero N] (v w : Fin N → Euc(d)) :
    (empiricalJointMeasure v w : Measure (Phase(d))).snd =
      (empiricalMeasure w : Measure (Euc(d))) := by
  rw [Measure.snd, empiricalJointMeasure_def, empiricalMeasure_def,
    ← ProbabilityMeasure.toMeasure_map,
    TauCeti.Probability.map_empiricalMeasureOfFintype measurable_snd]; rfl

/-- First moment of `empiricalMeasure v` is the arithmetic mean `(N : ℝ)⁻¹ • ∑ i, v i`. -/
theorem firstMoment_empiricalMeasure {d N : ℕ} [NeZero N] (v : Fin N → Euc(d)) :
    firstMoment (empiricalMeasure v : Measure (Euc(d))) = (N : ℝ)⁻¹ • ∑ i : Fin N, v i := by
  rw [firstMoment_def,
    integral_empiricalMeasure v (f := fun w ↦ w) continuous_id.stronglyMeasurable]

/-- Second moment of `empiricalMeasure v` is `(N : ℝ)⁻¹ * ∑ i, ‖v i‖ ^ 2`. -/
theorem secondMoment_empiricalMeasure {d N : ℕ} [NeZero N] (v : Fin N → Euc(d)) :
    secondMoment (empiricalMeasure v : Measure (Euc(d))) = (N : ℝ)⁻¹ * ∑ i : Fin N, ‖v i‖ ^ 2 := by
  rw [secondMoment_def,
    integral_empiricalMeasure v (f := fun w ↦ ‖w‖ ^ 2) (continuous_norm.pow 2).stronglyMeasurable,
    smul_eq_mul]

/-- Nonlocal interaction drift against `empiricalMeasure v` reduces to the discrete `1 / N` sum. -/
theorem nonlocalDrift_empiricalMeasure {d N : ℕ} [NeZero N] {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (v : Fin N → Euc(d)) (x : Euc(d)) :
    nonlocalDrift P (empiricalMeasure v : Measure (Euc(d))) x =
      (N : ℝ)⁻¹ • ∑ i : Fin N, P x (v i) • (v i - x) := by
  rw [nonlocalDrift_apply]
  exact integral_empiricalMeasure v
    ((hPm.comp measurable_prodMk_left).smul (measurable_id.sub measurable_const)).stronglyMeasurable

/-- Support bound for `empiricalMeasure v` when all particle positions satisfy `‖v i‖ ≤ R`. -/
theorem isSupportedInBall_empiricalMeasure {d N : ℕ} [NeZero N] {v : Fin N → Euc(d)} {R : ℝ}
    (hv : ∀ i, ‖v i‖ ≤ R) : IsSupportedInBall (empiricalMeasure v : Measure (Euc(d))) R := by
  rw [isSupportedInBall_iff, empiricalMeasure_def,
    TauCeti.Probability.empiricalMeasureOfFintype_apply
      Metric.isClosed_closedBall.measurableSet.compl,
    Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (by simp [hv i]) _, mul_zero]

/-- Support bound for `empiricalJointMeasure v w` when `‖v i‖ ≤ R` and `‖w i‖ ≤ R` for all `i`. -/
theorem isSupportedInBall_empiricalJointMeasure {d N : ℕ} [NeZero N] {v w : Fin N → Euc(d)} {R : ℝ}
    (hv : ∀ i, ‖v i‖ ≤ R) (hw : ∀ i, ‖w i‖ ≤ R) :
    IsSupportedInBall (empiricalJointMeasure v w : Measure (Phase(d))) R := by
  rw [isSupportedInBall_iff, empiricalJointMeasure_def,
    TauCeti.Probability.empiricalMeasureOfFintype_apply
      Metric.isClosed_closedBall.measurableSet.compl,
    Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem
      (by simp [Prod.norm_def, hv i, hw i]) _, mul_zero]

/-- Instantaneous Liouville identity for the empirical joint distribution along differentiable
particle trajectories `(v s, w s)`. -/
theorem hasDerivAt_integral_empiricalJointMeasure {d N : ℕ} [NeZero N] {φ : Phase(d) → ℝ}
    (hφ : ContDiff ℝ 1 φ) {v w : ℝ → Fin N → Euc(d)} {v' w' : Fin N → Euc(d)} {t : ℝ}
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (v' i) t)
    (hw : ∀ i, HasDerivAt (fun s ↦ w s i) (w' i) t) :
    HasDerivAt (fun s ↦ ∫ p, φ p ∂(empiricalJointMeasure (v s) (w s) : Measure (Phase(d))))
      ((N : ℝ)⁻¹ * ∑ i : Fin N, fderiv ℝ φ (v t i, w t i) (v' i, w' i)) t := by
  have heq : (fun s ↦ ∫ p, φ p ∂(empiricalJointMeasure (v s) (w s) : Measure (Phase(d)))) =
      fun s ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, φ (v s i, w s i) := by
    ext s; rw [integral_empiricalJointMeasure (v s) (w s) hφ.continuous.stronglyMeasurable,
      smul_eq_mul]
  rw [heq]
  refine HasDerivAt.const_mul (N : ℝ)⁻¹ (HasDerivAt.fun_sum fun i _ ↦ ?_)
  have hp : HasDerivAt (fun s ↦ (v s i, w s i)) (v' i, w' i) t := by
    simpa using ((hv i).hasFDerivAt.prodMk (hw i).hasFDerivAt).hasDerivAt
  exact ((hφ.differentiable one_ne_zero (v t i, w t i)).hasFDerivAt).comp_hasDerivAt t hp

/-- Narrow continuity on `Set.Icc a b` of the empirical law along continuous trajectories. -/
theorem continuousOn_empiricalMeasureOfFintype_curve {E : Type*} {N : ℕ} [NeZero N]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {γ : Fin N → ℝ → E} {a b : ℝ} (hγ : ∀ i, ContinuousOn (γ i) (Set.Icc a b)) :
    ContinuousOn (fun t ↦ TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ γ i t))
      (Set.Icc a b) :=
  TauCeti.Probability.continuous_empiricalMeasureOfFintype.comp_continuousOn
    (continuousOn_pi.mpr hγ)

/-- Uniform closed-ball support on `Set.Icc a b` for the empirical law of continuous
trajectories. -/
theorem exists_isSupportedInBall_empiricalMeasureOfFintype_curve {E : Type*} {N : ℕ} [NeZero N]
    [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {γ : Fin N → ℝ → E} {a b : ℝ} (hab : a ≤ b) (hγ : ∀ i, ContinuousOn (γ i) (Set.Icc a b)) :
    ∃ R ≥ 0, ∀ t ∈ Set.Icc a b,
      IsSupportedInBall
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ γ i t) : Measure E) R := by
  have _hne : (Set.Icc a b).Nonempty := nonempty_Icc.mpr hab
  choose R_i hR_i using fun i : Fin N ↦ isCompact_Icc.exists_bound_of_continuousOn (hγ i)
  let R : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty R_i)
  refine ⟨R, le_max_left _ _, fun t ht ↦ ?_⟩
  rw [isSupportedInBall_iff, TauCeti.Probability.empiricalMeasureOfFintype_apply
    Metric.isClosed_closedBall.measurableSet.compl,
    Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem ?_ _, mul_zero]
  have hi : ‖γ i t‖ ≤ R := (hR_i i t ht).trans
    ((Finset.le_sup' R_i (Finset.mem_univ i)).trans (le_max_right 0 _))
  simp [hi]

/-- Empirical distributions of `N` trajectories solving `HasDerivAt (γ i) (V t (γ i t)) t` on
`Set.Ioo a b` satisfy `TauCeti.IsContinuityEquation` on `(a, b)`. -/
theorem isContinuityEquation_empiricalMeasureOfFintype {E : Type*} {N : ℕ} [NeZero N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ E]
    [BorelSpace E] {γ : Fin N → ℝ → E} {V : ℝ → E → E} {a b : ℝ}
    (hab : a ≤ b) (hγ_meas : ∀ i, Measurable (γ i))
    (hγ_cont : ∀ i, ContinuousOn (γ i) (Set.Icc a b))
    (hV_meas : Measurable (Function.uncurry V))
    (hV_bound : ∀ R : ℝ, ∃ C : ℝ, ∀ t ∈ Set.Ioo a b, ∀ x ∈ Metric.closedBall (0 : E) R,
      ‖V t x‖ ≤ C)
    (hderiv : ∀ i, ∀ t ∈ Set.Ioo a b, HasDerivAt (γ i) (V t (γ i t)) t) :
    TauCeti.IsContinuityEquation
      (fun t ↦ (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ γ i t) : Measure E))
      V a b := by
  let P : Measure (Fin N) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin N))
  choose R_i hR_i using fun i : Fin N ↦ isCompact_Icc.exists_bound_of_continuousOn (hγ_cont i)
  let R : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty R_i)
  obtain ⟨C, hC⟩ := hV_bound R
  let C₀ : ℝ := max C 0
  have hVC : ∀ i : Fin N, ∀ t ∈ Set.Ioo a b, ‖V t (γ i t)‖ ≤ C₀ := fun i t ht ↦ by
    refine (hC t ht (γ i t) ?_).trans (le_max_left C 0)
    rw [mem_closedBall_zero_iff]
    exact (hR_i i t (Ioo_subset_Icc_self ht)).trans
      ((Finset.le_sup' R_i (Finset.mem_univ i)).trans (le_max_right 0 _))
  have hac : ∀ i : Fin N, AbsolutelyContinuousOnInterval (γ i) a b := fun i ↦ by
    refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (f' := fun t ↦ V t (γ i t)) (s := ∅)
      (by rw [uIcc_of_le hab]; exact hγ_cont i) countable_empty ?_ ?_
    · intro t ht; rw [min_eq_left hab, max_eq_right hab, sdiff_empty] at ht; exact hderiv i t ht
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
      refine Integrable.of_bound
        (hV_meas.comp (measurable_id.prodMk (hγ_meas i))).aestronglyMeasurable C₀ ?_
      rw [ae_restrict_iff' measurableSet_Ioo]; exact Filter.Eventually.of_forall (hVC i)
  have hγ_unc : Measurable (Function.uncurry γ) := by
    intro s hs
    have hpre : Function.uncurry γ ⁻¹' s = ⋃ i : Fin N, ({i} : Set (Fin N)) ×ˢ (γ i ⁻¹' s) := by
      ext ⟨i, t⟩; simp
    rw [hpre]; exact MeasurableSet.iUnion fun i ↦ (measurableSet_singleton i).prod (hγ_meas i hs)
  have heq : (fun t ↦
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ γ i t) : Measure E)) =
      fun t ↦ P.map (fun i ↦ γ i t) :=
    funext fun t ↦ TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn fun i ↦ γ i t
  rw [heq]
  refine TauCeti.isContinuityEquation_map P hγ_unc hV_meas (Filter.Eventually.of_forall hac)
    (Filter.Eventually.of_forall fun i ↦ Filter.Eventually.of_forall (hderiv i)) ?_
  calc ∫⁻ i, (∫⁻ t in Set.Ioo a b, ‖V t (γ i t)‖ₑ) ∂P
      ≤ ∫⁻ _, ENNReal.ofReal C₀ * volume (Set.Ioo a b) ∂P := lintegral_mono fun i ↦ by
        calc ∫⁻ t in Set.Ioo a b, ‖V t (γ i t)‖ₑ
            ≤ ∫⁻ _ in Set.Ioo a b, ENNReal.ofReal C₀ :=
              setLIntegral_mono' measurableSet_Ioo fun t ht ↦
                ofReal_norm (V t (γ i t)) ▸ ENNReal.ofReal_le_ofReal (hVC i t ht)
          _ = ENNReal.ofReal C₀ * volume (Set.Ioo a b) := by
              rw [lintegral_const, Measure.restrict_apply_univ]
    _ = (ENNReal.ofReal C₀ * volume (Set.Ioo a b)) * P Set.univ := lintegral_const _
    _ < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top) (measure_lt_top P _)

/-- Continuity of `t ↦ ∫ x, ψ x ∂(μ t : Measure E)` on `Set.Icc a b` along a narrowly continuous
curve of probability measures uniformly supported in `Metric.closedBall 0 R`. -/
theorem continuousOn_integral_of_isSupportedInBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : ℝ → ProbabilityMeasure E} {a b R : ℝ} (hμ_cont : ContinuousOn μ (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (μ t : Measure E) R)
    {ψ : E → ℝ} (hψ : ContinuousOn ψ (Metric.closedBall 0 R)) :
    ContinuousOn (fun t ↦ ∫ x, ψ x ∂(μ t : Measure E)) (Set.Icc a b) := fun t₀ ht₀ ↦
  FiniteMeasure.tendsto_integral_of_tendstoUniformlyOn_closedBall
    (ProbabilityMeasure.toFiniteMeasure_continuous.continuousWithinAt.comp (hμ_cont t₀ ht₀)
      (mapsTo_univ _ _))
    (eventually_mem_nhdsWithin.mono fun t ht ↦ (isSupportedInBall_iff _ _).mp (hsupp t ht))
    ((isSupportedInBall_iff _ _).mp (hsupp t₀ ht₀)) (fun _ ↦ hψ) hψ
    (Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦
      Filter.Eventually.of_forall fun _ _ _ ↦ by simpa using hε)

private lemma exists_spatial_cutoff_c1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (R : ℝ) {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∃ (u : ℝ × E → ℝ) (M M' : ℝ),
      ContDiff ℝ 1 u ∧ (∀ q, ‖u q‖ ≤ M) ∧ (∀ q, ‖fderiv ℝ u q‖ ≤ M') ∧
        (∀ r, ∀ x ∈ Metric.closedBall (0 : E) R, u (r, x) = ψ x) ∧
        (∀ r v, ∀ x ∈ Metric.closedBall (0 : E) R, fderiv ℝ u (r, x) (1, v) = fderiv ℝ ψ x v) := by
  let R₀ : ℝ := max R 0
  obtain ⟨χ, hχ_smooth, _, hχ_one, hχ_supp, _⟩ :=
    (isCompact_closedBall (0 : E) R₀).exists_contDiff_cutoff Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by linarith : R₀ < R₀ + 1))
  let ψ_cut : E → ℝ := fun x ↦ χ x * ψ x
  have hψ_cut : ContDiff ℝ 1 ψ_cut := (hχ_smooth.of_le (by simp)).mul hψ
  have hψ_cut_supp : HasCompactSupport ψ_cut := hχ_supp.mul_right
  obtain ⟨M, hM⟩ := hψ_cut.continuous.bounded_above_of_compact_support hψ_cut_supp
  obtain ⟨M', hM'⟩ :=
    (hψ_cut.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hψ_cut_supp.fderiv ℝ)
  have hM'_nn : 0 ≤ M' := (norm_nonneg _).trans (hM' 0)
  let u : ℝ × E → ℝ := ψ_cut ∘ ContinuousLinearMap.snd ℝ ℝ E
  have hu : ContDiff ℝ 1 u := hψ_cut.comp contDiff_snd
  have hfdu : ∀ r x, fderiv ℝ u (r, x) =
      (fderiv ℝ ψ_cut x).comp (ContinuousLinearMap.snd ℝ ℝ E) := fun r x ↦
    (((hψ_cut.differentiable one_ne_zero x).hasFDerivAt).comp (r, x)
      (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt).fderiv
  refine ⟨u, M, M', hu, fun q ↦ hM q.2, fun q ↦ ?_, fun r x hx ↦ ?_, fun r v x hx ↦ ?_⟩
  · rw [hfdu q.1 q.2]
    refine ContinuousLinearMap.opNorm_le_bound _ hM'_nn fun dq ↦ ?_
    calc ‖(fderiv ℝ ψ_cut q.2) dq.2‖ ≤ ‖fderiv ℝ ψ_cut q.2‖ * ‖dq.2‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M' * ‖dq‖ := mul_le_mul (hM' q.2) (norm_snd_le dq) (norm_nonneg _) hM'_nn
  · have hχx : χ x = 1 := interior_subset
      (hχ_one (Metric.closedBall_subset_closedBall (le_max_left R 0) hx))
    simp [u, ψ_cut, hχx]
  · have hx₀ := hχ_one (Metric.closedBall_subset_closedBall (le_max_left R 0) hx)
    have hev : ψ_cut =ᶠ[𝓝 x] ψ :=
      Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hx₀) fun y hy ↦ by
        have hχy : χ y = 1 := mem_singleton_iff.mp hy
        simp [ψ_cut, hχy]
    rw [hfdu r x, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', Prod.snd,
      hev.fderiv_eq]

/-- Compact-support interval-integral continuity-equation formula for any `C¹` test function `ψ`. -/
theorem integral_sub_integral_eq_intervalIntegral_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : ℝ → ProbabilityMeasure E} {V : ℝ → E → E} {a b R : ℝ}
    (h : TauCeti.IsContinuityEquation (fun t ↦ (μ t : Measure E)) V a b)
    (hμ_cont : ContinuousOn μ (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (μ t : Measure E) R)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    ∫ x, ψ x ∂(μ t : Measure E) - ∫ x, ψ x ∂(μ s : Measure E) =
      ∫ r in s..t, ∫ x, fderiv ℝ ψ x (V r x) ∂(μ r : Measure E) := by
  obtain ⟨u, M, M', hu, huM, hDu, hu_eq, hfdu_eq⟩ := exists_spatial_cutoff_c1 R hψ
  have hν_cont : ContinuousOn (fun r ↦ (μ r).toFiniteMeasure) (Set.Icc a b) :=
    ProbabilityMeasure.toFiniteMeasure_continuous.comp_continuousOn hμ_cont
  have hbase := (TauCeti.IsContinuityEquation.intervalIntegral_integral_fderiv_eq_sub
    (ν := fun r ↦ (μ r).toFiniteMeasure) h hν_cont hu huM hDu hs ht).symm
  simp only [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] at hbase
  have hval : ∀ r ∈ Set.Icc a b, ∫ x, u (r, x) ∂(μ r : Measure E) = ∫ x, ψ x ∂(μ r : Measure E) :=
    fun r hr ↦ integral_congr_ae ((hsupp r hr).ae_mem_closedBall.mono fun x hx ↦ hu_eq r x hx)
  rw [hval t ht, hval s hs] at hbase; rw [hbase]
  exact intervalIntegral.integral_congr fun r hr ↦ integral_congr_ae
    ((hsupp r ((uIcc_subset_Icc hs ht) hr)).ae_mem_closedBall.mono
      fun x hx ↦ hfdu_eq r (V r x) x hx)

/-- Integrability on `Set.Ioo a b` of `r ↦ ∫ x, fderiv ℝ ψ x (V r x) ∂(μ r : Measure E)`. -/
theorem integrableOn_integral_fderiv_of_isSupportedInBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : ℝ → ProbabilityMeasure E} {V : ℝ → E → E} {a b R : ℝ}
    (h : TauCeti.IsContinuityEquation (fun t ↦ (μ t : Measure E)) V a b)
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (μ t : Measure E) R)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    IntegrableOn (fun r ↦ ∫ x, fderiv ℝ ψ x (V r x) ∂(μ r : Measure E)) (Set.Ioo a b) volume := by
  obtain ⟨u, _, M', _, _, hDu, _, hfdu_eq⟩ := exists_spatial_cutoff_c1 R hψ
  refine (h.integrableOn_integral_fderiv_of_norm_fderiv_le hDu).congr_fun (fun r hr ↦ ?_)
    measurableSet_Ioo
  exact integral_congr_ae ((hsupp r (Ioo_subset_Icc_self hr)).ae_mem_closedBall.mono
    fun x hx ↦ hfdu_eq r (V r x) x hx)

/-- Pointwise time differentiation `HasDerivAt` of `r ↦ ∫ x, ψ x ∂(μ r : Measure E)`. -/
theorem hasDerivAt_integral_of_isContinuityEquation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : ℝ → ProbabilityMeasure E} {V : ℝ → E → E} {a b R : ℝ}
    (h : TauCeti.IsContinuityEquation (fun t ↦ (μ t : Measure E)) V a b)
    (hμ_cont : ContinuousOn μ (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (μ t : Measure E) R)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) {t : ℝ} (ht : t ∈ Set.Ioo a b)
    (hg_cont : ContinuousAt (fun r ↦ ∫ x, fderiv ℝ ψ x (V r x) ∂(μ r : Measure E)) t) :
    HasDerivAt (fun r ↦ ∫ x, ψ x ∂(μ r : Measure E))
      (∫ x, fderiv ℝ ψ x (V t x) ∂(μ t : Measure E)) t := by
  let g : ℝ → ℝ := fun r ↦ ∫ x, fderiv ℝ ψ x (V r x) ∂(μ r : Measure E)
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, (ht.1.trans ht.2).le⟩
  have hg_int := integrableOn_integral_fderiv_of_isSupportedInBall h hsupp hψ
  have hg_ii : IntervalIntegrable g volume a t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr
      (hg_int.mono_set (Ioo_subset_Ioo_right ht.2.le))
  have hg_meas : StronglyMeasurableAtFilter g (𝓝 t) volume :=
    ⟨Set.Ioo a b, isOpen_Ioo.mem_nhds ht, hg_int.aestronglyMeasurable⟩
  have hftc : HasDerivAt (fun r ↦ (∫ x, ψ x ∂(μ a : Measure E)) + ∫ τ in a..r, g τ) (g t) t :=
    (intervalIntegral.integral_hasDerivAt_right hg_ii hg_meas hg_cont).const_add _
  refine hftc.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  linarith [integral_sub_integral_eq_intervalIntegral_fderiv h hμ_cont hsupp hψ ha
    (Ioo_subset_Icc_self hr)]

private lemma continuousOn_integral_clm {E : Type*} {d : ℕ} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : ℝ → ProbabilityMeasure E} {a b R : ℝ} (hμ_cont : ContinuousOn μ (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (μ t : Measure E) R) (L : E →L[ℝ] Euc(d)) :
    ContinuousOn (fun t ↦ ∫ x, L x ∂(μ t : Measure E)) (Set.Icc a b) := by
  have hsum : ∀ t ∈ Set.Icc a b,
      (∑ j : Fin d, (∫ x, (L x) j ∂(μ t : Measure E)) • EuclideanSpace.single j (1 : ℝ)) =
        ∫ x, L x ∂(μ t : Measure E) := fun t ht ↦ by
    ext j
    have hproj := (EuclideanSpace.proj j : Euc(d) →L[ℝ] ℝ).integral_comp_comm
      ((hsupp t ht).integrable_of_continuous L.continuous)
    simp only [EuclideanSpace.coe_proj] at hproj
    rw [← hproj]; simp [Pi.single_apply]
  refine (continuousOn_finsetSum Finset.univ fun j _ ↦ ?_).congr fun t ht ↦ (hsum t ht).symm
  exact (continuousOn_integral_of_isSupportedInBall hμ_cont hsupp
    ((EuclideanSpace.proj j : Euc(d) →L[ℝ] ℝ).comp L).continuous.continuousOn).smul
    continuousOn_const

private lemma integrableOn_integral_clm {E : Type*} {d : ℕ} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : ℝ → ProbabilityMeasure E} {V : ℝ → E → E} {a b R : ℝ}
    (h : TauCeti.IsContinuityEquation (fun t ↦ (μ t : Measure E)) V a b)
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (μ t : Measure E) R) (L : E →L[ℝ] Euc(d)) :
    IntegrableOn (fun r ↦ ∫ x, L (V r x) ∂(μ r : Measure E)) (Set.Ioo a b) volume := by
  have hcomp : ∀ j : Fin d, IntegrableOn
      (fun r ↦ ∫ x, (L (V r x)) j ∂(μ r : Measure E)) (Set.Ioo a b) volume := fun j ↦ by
    let Lj : E →L[ℝ] ℝ := (EuclideanSpace.proj j).comp L
    have hfd : ∀ x w : E, fderiv ℝ (fun y : E ↦ (L y) j) x w = (L w) j :=
      fun x w ↦ DFunLike.congr_fun (Lj.fderiv (x := x)) w
    simpa only [hfd] using integrableOn_integral_fderiv_of_isSupportedInBall h hsupp
      (ψ := fun y : E ↦ (L y) j) Lj.contDiff
  have hsum : IntegrableOn
      (fun r ↦ ∑ j : Fin d, (∫ x, (L (V r x)) j ∂(μ r : Measure E)) •
        EuclideanSpace.single j (1 : ℝ)) (Set.Ioo a b) volume :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hcomp j).smul_const _
  refine hsum.congr_fun_ae (h.ae_isFiniteMeasure_and_integrable.mono fun r hr ↦ ?_)
  ext j
  have hproj := (EuclideanSpace.proj j : Euc(d) →L[ℝ] ℝ).integral_comp_comm (L.integrable_comp hr.2)
  simp only [EuclideanSpace.coe_proj] at hproj
  rw [← hproj]; simp [Pi.single_apply]

private lemma integral_clm_sub_eq_intervalIntegral {E : Type*} {d : ℕ} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : ℝ → ProbabilityMeasure E} {V : ℝ → E → E} {a b R : ℝ}
    (h : TauCeti.IsContinuityEquation (fun t ↦ (μ t : Measure E)) V a b)
    (hμ_cont : ContinuousOn μ (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (μ t : Measure E) R)
    (L : E →L[ℝ] Euc(d)) {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    (∫ x, L x ∂(μ t : Measure E)) - (∫ x, L x ∂(μ s : Measure E)) =
      ∫ r in s..t, ∫ x, L (V r x) ∂(μ r : Measure E) := by
  have hvec_int := integrableOn_integral_clm h hsupp L
  have hii : IntervalIntegrable (fun r ↦ ∫ x, L (V r x) ∂(μ r : Measure E)) volume s t := by
    rcases le_total s t with hst | hts
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hst).mpr
        (hvec_int.mono_set (Ioo_subset_Ioo hs.1 ht.2))
    · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hts).mpr
        (hvec_int.mono_set (Ioo_subset_Ioo ht.1 hs.2))).symm
  ext j
  let Pj : Euc(d) →L[ℝ] ℝ := EuclideanSpace.proj j
  let Lj : E →L[ℝ] ℝ := Pj.comp L
  have hfd : ∀ x w : E, fderiv ℝ (fun y : E ↦ (L y) j) x w = (L w) j :=
    fun x w ↦ DFunLike.congr_fun (Lj.fderiv (x := x)) w
  have hscalar := integral_sub_integral_eq_intervalIntegral_fderiv h hμ_cont hsupp
    (ψ := fun y : E ↦ (L y) j) Lj.contDiff hs ht
  simp only [hfd] at hscalar
  have ht_eval := (Pj.integral_comp_comm ((hsupp t ht).integrable_of_continuous L.continuous)).symm
  have hs_eval := (Pj.integral_comp_comm ((hsupp s hs).integrable_of_continuous L.continuous)).symm
  simp only [Pj, EuclideanSpace.coe_proj] at ht_eval hs_eval
  change (∫ x, L x ∂(μ t : Measure E)) j - (∫ x, L x ∂(μ s : Measure E)) j = _
  rw [ht_eval, hs_eval, hscalar]
  have hrhs_proj := (Pj.intervalIntegral_comp_comm hii).symm
  simp only [Pj, EuclideanSpace.coe_proj] at hrhs_proj
  rw [hrhs_proj]
  refine intervalIntegral.integral_congr_ae ?_
  have hae_unres : ∀ᵐ r ∂volume, r ∈ Set.Ioo a b → Integrable (V r) (μ r : Measure E) :=
    (ae_restrict_iff' measurableSet_Ioo).mp
      (h.ae_isFiniteMeasure_and_integrable.mono fun r hr ↦ hr.2)
  have hae_ne : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ b := by
    rw [ae_iff]; simp [Set.ofPred_eq_eq_singleton]
  filter_upwards [hae_unres, hae_ne] with r hr hrb hmem
  have h1 : min s t < r ∧ r ≤ max s t := by simpa [uIoc] using hmem
  have h_in_ab : r ∈ Set.Ioo a b := ⟨lt_of_le_of_lt (le_min hs.1 ht.1) h1.1,
    lt_of_le_of_ne (h1.2.trans (max_le hs.2 ht.2)) hrb⟩
  simpa only [Pj, EuclideanSpace.coe_proj] using
    Pj.integral_comp_comm (L.integrable_comp (hr h_in_ab))

private lemma hasDerivAt_integral_clm_of_isContinuityEquation {E : Type*} {d : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ E]
    [BorelSpace E] {μ : ℝ → ProbabilityMeasure E} {V : ℝ → E → E} {a b R : ℝ}
    (h : TauCeti.IsContinuityEquation (fun t ↦ (μ t : Measure E)) V a b)
    (hμ_cont : ContinuousOn μ (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (μ t : Measure E) R)
    (L : E →L[ℝ] Euc(d)) {t : ℝ} (ht : t ∈ Set.Ioo a b)
    (hg_cont : ContinuousAt (fun r ↦ ∫ x, L (V r x) ∂(μ r : Measure E)) t) :
    HasDerivAt (fun r ↦ ∫ x, L x ∂(μ r : Measure E)) (∫ x, L (V t x) ∂(μ t : Measure E)) t := by
  let g := fun r ↦ ∫ x, L (V r x) ∂(μ r : Measure E)
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, (ht.1.trans ht.2).le⟩
  have hg_int := integrableOn_integral_clm h hsupp L
  have hg_ii : IntervalIntegrable g volume a t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr
      (hg_int.mono_set (Ioo_subset_Ioo_right ht.2.le))
  have hg_meas : StronglyMeasurableAtFilter g (𝓝 t) volume :=
    ⟨Set.Ioo a b, isOpen_Ioo.mem_nhds ht, hg_int.aestronglyMeasurable⟩
  have hftc : HasDerivAt (fun r ↦ (∫ x, L x ∂(μ a : Measure E)) + ∫ τ in a..r, g τ) (g t) t :=
    (intervalIntegral.integral_hasDerivAt_right hg_ii hg_meas hg_cont).const_add _
  refine hftc.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact eq_add_of_sub_eq' (integral_clm_sub_eq_intervalIntegral h hμ_cont hsupp L ha
    (Ioo_subset_Icc_self hr))

/-- Continuity of `t ↦ firstMoment (μ t : Measure _)` on `Set.Icc a b`. -/
theorem continuousOn_firstMoment {d : ℕ} {μ : ℝ → ProbabilityMeasure (Euc(d))} {a b R : ℝ}
    (hμ_cont : ContinuousOn μ (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (μ t : Measure (Euc(d))) R) :
    ContinuousOn (fun t ↦ firstMoment (μ t : Measure (Euc(d)))) (Set.Icc a b) := by
  simp_rw [firstMoment_def]
  exact continuousOn_integral_clm hμ_cont hsupp (ContinuousLinearMap.id ℝ _)

/-- Interval-integral evolution of `firstMoment` along a compactly supported solution of
`TauCeti.IsContinuityEquation`. -/
theorem firstMoment_sub_firstMoment_eq_intervalIntegral {d : ℕ}
    {μ : ℝ → ProbabilityMeasure (Euc(d))} {V : ℝ → Euc(d) → Euc(d)} {a b R : ℝ}
    (h : TauCeti.IsContinuityEquation (fun t ↦ (μ t : Measure (Euc(d)))) V a b)
    (hμ_cont : ContinuousOn μ (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (μ t : Measure (Euc(d))) R)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    firstMoment (μ t : Measure (Euc(d))) - firstMoment (μ s : Measure (Euc(d))) =
      ∫ r in s..t, ∫ v, V r v ∂(μ r : Measure (Euc(d))) := by
  rw [firstMoment_def, firstMoment_def]
  exact integral_clm_sub_eq_intervalIntegral h hμ_cont hsupp (ContinuousLinearMap.id ℝ _) hs ht

/-- Pointwise `HasDerivAt` of `firstMoment` along a compactly supported solution of
`TauCeti.IsContinuityEquation`. -/
theorem hasDerivAt_firstMoment_of_isContinuityEquation {d : ℕ}
    {μ : ℝ → ProbabilityMeasure (Euc(d))} {V : ℝ → Euc(d) → Euc(d)} {a b R : ℝ}
    (h : TauCeti.IsContinuityEquation (fun t ↦ (μ t : Measure (Euc(d)))) V a b)
    (hμ_cont : ContinuousOn μ (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (μ t : Measure (Euc(d))) R)
    {t : ℝ} (ht : t ∈ Set.Ioo a b)
    (hg_cont : ContinuousAt (fun r ↦ ∫ v, V r v ∂(μ r : Measure (Euc(d)))) t) :
    HasDerivAt (fun r ↦ firstMoment (μ r : Measure (Euc(d))))
      (∫ v, V t v ∂(μ t : Measure (Euc(d)))) t := by
  simp_rw [firstMoment_def]
  exact hasDerivAt_integral_clm_of_isContinuityEquation h hμ_cont hsupp
    (ContinuousLinearMap.id ℝ _) ht hg_cont

/-- Continuity of `t ↦ secondMoment (μ t : Measure _)` on `Set.Icc a b`. -/
theorem continuousOn_secondMoment {d : ℕ} {μ : ℝ → ProbabilityMeasure (Euc(d))} {a b R : ℝ}
    (hμ_cont : ContinuousOn μ (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (μ t : Measure (Euc(d))) R) :
    ContinuousOn (fun t ↦ secondMoment (μ t : Measure (Euc(d)))) (Set.Icc a b) := by
  simp_rw [secondMoment_def]
  exact continuousOn_integral_of_isSupportedInBall hμ_cont hsupp
    (continuous_norm.pow 2).continuousOn

/-- Continuity of `t ↦ measureVariance (μ t : Measure _)` on `Set.Icc a b`. -/
theorem continuousOn_measureVariance {d : ℕ} {μ : ℝ → ProbabilityMeasure (Euc(d))} {a b R : ℝ}
    (hμ_cont : ContinuousOn μ (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (μ t : Measure (Euc(d))) R) :
    ContinuousOn (fun t ↦ measureVariance (μ t : Measure (Euc(d)))) (Set.Icc a b) := by
  simp_rw [measureVariance_def]
  exact (continuousOn_secondMoment hμ_cont hsupp).sub
    (((continuousOn_firstMoment hμ_cont hsupp).norm).pow 2)

/-- Interval-integral evolution of `secondMoment` along a compactly supported solution of
`TauCeti.IsContinuityEquation`. -/
theorem secondMoment_sub_secondMoment_eq_intervalIntegral {d : ℕ}
    {μ : ℝ → ProbabilityMeasure (Euc(d))} {V : ℝ → Euc(d) → Euc(d)} {a b R : ℝ}
    (h : TauCeti.IsContinuityEquation (fun t ↦ (μ t : Measure (Euc(d)))) V a b)
    (hμ_cont : ContinuousOn μ (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (μ t : Measure (Euc(d))) R)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    secondMoment (μ t : Measure (Euc(d))) - secondMoment (μ s : Measure (Euc(d))) =
      ∫ r in s..t, 2 * ∫ v, inner ℝ v (V r v) ∂(μ r : Measure (Euc(d))) := by
  rw [secondMoment_def, secondMoment_def,
    integral_sub_integral_eq_intervalIntegral_fderiv h hμ_cont hsupp (contDiff_norm_sq ℝ) hs ht]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have h2 : ∀ v : Euc(d), fderiv ℝ (fun x : Euc(d) ↦ ‖x‖ ^ 2) v (V r v) =
      2 * inner ℝ v (V r v) := fun v ↦ by
    rw [fderiv_norm_sq_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
  simp_rw [h2, integral_const_mul]

/-- Pointwise `HasDerivAt` of `secondMoment` along a compactly supported solution of
`TauCeti.IsContinuityEquation`. -/
theorem hasDerivAt_secondMoment_of_isContinuityEquation {d : ℕ}
    {μ : ℝ → ProbabilityMeasure (Euc(d))} {V : ℝ → Euc(d) → Euc(d)} {a b R : ℝ}
    (h : TauCeti.IsContinuityEquation (fun t ↦ (μ t : Measure (Euc(d)))) V a b)
    (hμ_cont : ContinuousOn μ (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (μ t : Measure (Euc(d))) R)
    {t : ℝ} (ht : t ∈ Set.Ioo a b)
    (hg_cont : ContinuousAt (fun r ↦ ∫ v, inner ℝ v (V r v) ∂(μ r : Measure (Euc(d)))) t) :
    HasDerivAt (fun r ↦ secondMoment (μ r : Measure (Euc(d))))
      (2 * ∫ v, inner ℝ v (V t v) ∂(μ t : Measure (Euc(d)))) t := by
  have h2 : ∀ r, (∫ v, fderiv ℝ (fun x : Euc(d) ↦ ‖x‖ ^ 2) v (V r v) ∂(μ r : Measure (Euc(d)))) =
      2 * ∫ v, inner ℝ v (V r v) ∂(μ r : Measure (Euc(d))) := fun r ↦ by
    have hv : ∀ v : Euc(d), fderiv ℝ (fun x : Euc(d) ↦ ‖x‖ ^ 2) v (V r v) =
        2 * inner ℝ v (V r v) := fun v ↦ by
      rw [fderiv_norm_sq_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
    simp_rw [hv, integral_const_mul]
  have hcont2 : ContinuousAt
      (fun r ↦ ∫ v, fderiv ℝ (fun x : Euc(d) ↦ ‖x‖ ^ 2) v (V r v) ∂(μ r : Measure (Euc(d)))) t := by
    simpa only [h2] using hg_cont.const_mul 2
  simpa only [secondMoment_def, h2] using
    hasDerivAt_integral_of_isContinuityEquation h hμ_cont hsupp (contDiff_norm_sq ℝ) ht hcont2

/-- Pointwise `HasDerivAt` of `measureVariance` along a compactly supported solution of
`TauCeti.IsContinuityEquation`. -/
theorem hasDerivAt_measureVariance_of_isContinuityEquation {d : ℕ}
    {μ : ℝ → ProbabilityMeasure (Euc(d))} {V : ℝ → Euc(d) → Euc(d)} {a b R : ℝ}
    (h : TauCeti.IsContinuityEquation (fun t ↦ (μ t : Measure (Euc(d)))) V a b)
    (hμ_cont : ContinuousOn μ (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (μ t : Measure (Euc(d))) R)
    {t : ℝ} (ht : t ∈ Set.Ioo a b)
    (hm₁_cont : ContinuousAt (fun r ↦ ∫ v, V r v ∂(μ r : Measure (Euc(d)))) t)
    (hm₂_cont : ContinuousAt (fun r ↦ ∫ v, inner ℝ v (V r v) ∂(μ r : Measure (Euc(d)))) t) :
    HasDerivAt (fun r ↦ measureVariance (μ r : Measure (Euc(d))))
      (2 * ∫ v, inner ℝ v (V t v) ∂(μ t : Measure (Euc(d))) -
        2 * inner ℝ (firstMoment (μ t : Measure (Euc(d))))
          (∫ v, V t v ∂(μ t : Measure (Euc(d))))) t := by
  simp_rw [measureVariance_def]
  exact (hasDerivAt_secondMoment_of_isContinuityEquation h hμ_cont hsupp ht hm₂_cont).sub
    (hasDerivAt_firstMoment_of_isContinuityEquation h hμ_cont hsupp ht hm₁_cont).norm_sq

private lemma fderiv_inner_prod_apply {d : ℕ} (p w : Phase(d)) :
    fderiv ℝ (fun q : Phase(d) ↦ inner ℝ q.1 q.2) p w = inner ℝ w.1 p.2 + inner ℝ p.1 w.2 := by
  have h := fderiv_inner_apply (𝕜 := ℝ) (f := Prod.fst) (g := Prod.snd) (x := p)
    differentiableAt_fst differentiableAt_snd w
  simpa only [fderiv_fst, fderiv_snd, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    add_comm] using h

/-- Interval-integral evolution of the joint cross-moment `∫ p, inner ℝ p.1 p.2 ∂(lam t)`. -/
theorem integral_inner_sub_eq_intervalIntegral {d : ℕ} {lam : ℝ → ProbabilityMeasure (Phase(d))}
    {V₁ V₂ : ℝ → Phase(d) → Euc(d)} {a b R : ℝ}
    (h : TauCeti.IsContinuityEquation (fun t ↦ (lam t : Measure (Phase(d))))
      (fun r p ↦ (V₁ r p, V₂ r p)) a b)
    (hlam_cont : ContinuousOn lam (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (lam t : Measure (Phase(d))) R)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    (∫ p, inner ℝ p.1 p.2 ∂(lam t : Measure (Phase(d)))) -
      (∫ p, inner ℝ p.1 p.2 ∂(lam s : Measure (Phase(d)))) =
      ∫ r in s..t, ∫ p, (inner ℝ (V₁ r p) p.2 + inner ℝ p.1 (V₂ r p))
        ∂(lam r : Measure (Phase(d))) := by
  rw [integral_sub_integral_eq_intervalIntegral_fderiv h hlam_cont hsupp
    (contDiff_fst.inner ℝ contDiff_snd) hs ht]
  exact intervalIntegral.integral_congr fun r _ ↦ integral_congr_ae
    (Filter.Eventually.of_forall fun p ↦ fderiv_inner_prod_apply p (V₁ r p, V₂ r p))

/-- Pointwise `HasDerivAt` of the joint cross-moment `∫ p, inner ℝ p.1 p.2 ∂(lam r)`. -/
theorem hasDerivAt_integral_inner_of_isContinuityEquation {d : ℕ}
    {lam : ℝ → ProbabilityMeasure (Phase(d))} {V₁ V₂ : ℝ → Phase(d) → Euc(d)} {a b R : ℝ}
    (h : TauCeti.IsContinuityEquation (fun t ↦ (lam t : Measure (Phase(d))))
      (fun r p ↦ (V₁ r p, V₂ r p)) a b)
    (hlam_cont : ContinuousOn lam (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (lam t : Measure (Phase(d))) R)
    {t : ℝ} (ht : t ∈ Set.Ioo a b)
    (hg_cont : ContinuousAt (fun r ↦ ∫ p, (inner ℝ (V₁ r p) p.2 + inner ℝ p.1 (V₂ r p))
      ∂(lam r : Measure (Phase(d)))) t) :
    HasDerivAt (fun r ↦ ∫ p, inner ℝ p.1 p.2 ∂(lam r : Measure (Phase(d))))
      (∫ p, (inner ℝ (V₁ t p) p.2 + inner ℝ p.1 (V₂ t p)) ∂(lam t : Measure (Phase(d)))) t := by
  have hfd_eq : ∀ r, (∫ p, fderiv ℝ (fun q : Phase(d) ↦ inner ℝ q.1 q.2) p (V₁ r p, V₂ r p)
      ∂(lam r : Measure (Phase(d)))) =
      ∫ p, (inner ℝ (V₁ r p) p.2 + inner ℝ p.1 (V₂ r p)) ∂(lam r : Measure (Phase(d))) := fun r ↦
    integral_congr_ae (Filter.Eventually.of_forall
      fun p ↦ fderiv_inner_prod_apply p (V₁ r p, V₂ r p))
  have hcont' : ContinuousAt (fun r ↦ ∫ p, fderiv ℝ (fun q : Phase(d) ↦ inner ℝ q.1 q.2) p
      (V₁ r p, V₂ r p) ∂(lam r : Measure (Phase(d)))) t := by simpa only [hfd_eq] using hg_cont
  simpa only [hfd_eq] using hasDerivAt_integral_of_isContinuityEquation h hlam_cont hsupp
    (contDiff_fst.inner ℝ contDiff_snd) ht hcont'

/-! ### Velocity-marginal moment evolution along phase-space continuity equations -/

/-- Continuity of `t ↦ firstMoment (g t : Measure _).snd` on `Set.Icc a b`. -/
theorem continuousOn_firstMoment_snd {d : ℕ} {g : ℝ → ProbabilityMeasure (Phase(d))} {a b R : ℝ}
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (g t : Measure (Phase(d))) R) :
    ContinuousOn (fun t ↦ firstMoment (g t : Measure (Phase(d))).snd) (Set.Icc a b) := by
  simp_rw [← integral_snd_eq_firstMoment_snd]
  exact continuousOn_integral_clm hg_cont hsupp (ContinuousLinearMap.snd ℝ (Euc(d)) (Euc(d)))

/-- Continuity of `t ↦ secondMoment (g t : Measure _).snd` on `Set.Icc a b`. -/
theorem continuousOn_secondMoment_snd {d : ℕ} {g : ℝ → ProbabilityMeasure (Phase(d))} {a b R : ℝ}
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (g t : Measure (Phase(d))) R) :
    ContinuousOn (fun t ↦ secondMoment (g t : Measure (Phase(d))).snd) (Set.Icc a b) := by
  have heq : ∀ t, secondMoment (g t : Measure (Phase(d))).snd =
      ∫ q, ‖q.2‖ ^ 2 ∂(g t : Measure (Phase(d))) := fun t ↦ by
    rw [secondMoment_def]
    exact integral_map measurable_snd.aemeasurable (continuous_norm.pow 2).aestronglyMeasurable
  simp_rw [heq]
  exact continuousOn_integral_of_isSupportedInBall hg_cont hsupp
    ((continuous_snd.norm).pow 2).continuousOn

/-- Continuity of `t ↦ measureVariance (g t : Measure _).snd` on `Set.Icc a b`. -/
theorem continuousOn_measureVariance_snd {d : ℕ} {g : ℝ → ProbabilityMeasure (Phase(d))}
    {a b R : ℝ} (hg_cont : ContinuousOn g (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (g t : Measure (Phase(d))) R) :
    ContinuousOn (fun t ↦ measureVariance (g t : Measure (Phase(d))).snd) (Set.Icc a b) := by
  simp_rw [measureVariance_def]
  exact (continuousOn_secondMoment_snd hg_cont hsupp).sub
    (((continuousOn_firstMoment_snd hg_cont hsupp).norm).pow 2)

/-- Pointwise `HasDerivAt` of `firstMoment (g r : Measure _).snd` along a compactly supported
phase-space solution of `TauCeti.IsContinuityEquation`. -/
theorem hasDerivAt_firstMoment_snd_of_isContinuityEquation {d : ℕ}
    {g : ℝ → ProbabilityMeasure (Phase(d))} {V₁ V₂ : ℝ → Phase(d) → Euc(d)} {a b R : ℝ}
    (h : TauCeti.IsContinuityEquation (fun t ↦ (g t : Measure (Phase(d))))
      (fun t q ↦ (V₁ t q, V₂ t q)) a b)
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (g t : Measure (Phase(d))) R)
    {t : ℝ} (ht : t ∈ Set.Ioo a b)
    (hm₁_cont : ContinuousAt (fun r ↦ ∫ q, V₂ r q ∂(g r : Measure (Phase(d)))) t) :
    HasDerivAt (fun r ↦ firstMoment (g r : Measure (Phase(d))).snd)
      (∫ q, V₂ t q ∂(g t : Measure (Phase(d)))) t := by
  simp_rw [← integral_snd_eq_firstMoment_snd]
  exact hasDerivAt_integral_clm_of_isContinuityEquation h hg_cont hsupp
    (ContinuousLinearMap.snd ℝ (Euc(d)) (Euc(d))) ht hm₁_cont

private lemma fderiv_norm_sq_snd_apply {d : ℕ} (q w : Phase(d)) :
    fderiv ℝ (fun p : Phase(d) ↦ ‖p.2‖ ^ 2) q w = 2 * inner ℝ q.2 w.2 := by
  have hcomp : HasFDerivAt (fun p : Phase(d) ↦ ‖p.2‖ ^ 2)
      ((fderiv ℝ (fun v : Euc(d) ↦ ‖v‖ ^ 2) q.2).comp
        (ContinuousLinearMap.snd ℝ (Euc(d)) (Euc(d)))) q :=
    ((contDiff_norm_sq ℝ).differentiable one_ne_zero q.2).hasFDerivAt.comp q hasFDerivAt_snd
  simp only [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    fderiv_norm_sq_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]

/-- Pointwise `HasDerivAt` of `secondMoment (g r : Measure _).snd` along a compactly supported
phase-space solution of `TauCeti.IsContinuityEquation`. -/
theorem hasDerivAt_secondMoment_snd_of_isContinuityEquation {d : ℕ}
    {g : ℝ → ProbabilityMeasure (Phase(d))} {V₁ V₂ : ℝ → Phase(d) → Euc(d)} {a b R : ℝ}
    (h : TauCeti.IsContinuityEquation (fun t ↦ (g t : Measure (Phase(d))))
      (fun t q ↦ (V₁ t q, V₂ t q)) a b)
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (g t : Measure (Phase(d))) R)
    {t : ℝ} (ht : t ∈ Set.Ioo a b)
    (hm₂_cont : ContinuousAt (fun r ↦ ∫ q, inner ℝ q.2 (V₂ r q) ∂(g r : Measure (Phase(d)))) t) :
    HasDerivAt (fun r ↦ secondMoment (g r : Measure (Phase(d))).snd)
      (2 * ∫ q, inner ℝ q.2 (V₂ t q) ∂(g t : Measure (Phase(d)))) t := by
  have heq : ∀ r, secondMoment (g r : Measure (Phase(d))).snd =
      ∫ q, ‖q.2‖ ^ 2 ∂(g r : Measure (Phase(d))) := fun r ↦ by
    rw [secondMoment_def]
    exact integral_map measurable_snd.aemeasurable (continuous_norm.pow 2).aestronglyMeasurable
  have h2 : ∀ r, (∫ q, fderiv ℝ (fun p : Phase(d) ↦ ‖p.2‖ ^ 2) q (V₁ r q, V₂ r q)
      ∂(g r : Measure (Phase(d)))) =
      2 * ∫ q, inner ℝ q.2 (V₂ r q) ∂(g r : Measure (Phase(d))) := fun r ↦ by
    simp_rw [fderiv_norm_sq_snd_apply, integral_const_mul]
  have hcont2 : ContinuousAt (fun r ↦ ∫ q, fderiv ℝ (fun p : Phase(d) ↦ ‖p.2‖ ^ 2) q
      (V₁ r q, V₂ r q) ∂(g r : Measure (Phase(d)))) t := by
    simpa only [h2] using hm₂_cont.const_mul 2
  have hcd : ContDiff ℝ 1 (fun p : Phase(d) ↦ ‖p.2‖ ^ 2) := (contDiff_norm_sq ℝ).comp contDiff_snd
  simpa only [heq, h2] using hasDerivAt_integral_of_isContinuityEquation h hg_cont hsupp hcd ht
    hcont2

/-- Pointwise `HasDerivAt` of `measureVariance (g r : Measure _).snd` along a compactly supported
phase-space solution of `TauCeti.IsContinuityEquation`. -/
theorem hasDerivAt_measureVariance_snd_of_isContinuityEquation {d : ℕ}
    {g : ℝ → ProbabilityMeasure (Phase(d))} {V₁ V₂ : ℝ → Phase(d) → Euc(d)} {a b R : ℝ}
    (h : TauCeti.IsContinuityEquation (fun t ↦ (g t : Measure (Phase(d))))
      (fun t q ↦ (V₁ t q, V₂ t q)) a b)
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (g t : Measure (Phase(d))) R)
    {t : ℝ} (ht : t ∈ Set.Ioo a b)
    (hm₁_cont : ContinuousAt (fun r ↦ ∫ q, V₂ r q ∂(g r : Measure (Phase(d)))) t)
    (hm₂_cont : ContinuousAt (fun r ↦ ∫ q, inner ℝ q.2 (V₂ r q) ∂(g r : Measure (Phase(d)))) t) :
    HasDerivAt (fun r ↦ measureVariance (g r : Measure (Phase(d))).snd)
      (2 * ∫ q, inner ℝ q.2 (V₂ t q) ∂(g t : Measure (Phase(d))) -
        2 * inner ℝ (firstMoment (g t : Measure (Phase(d))).snd)
          (∫ q, V₂ t q ∂(g t : Measure (Phase(d))))) t := by
  simp_rw [measureVariance_def]
  exact (hasDerivAt_secondMoment_snd_of_isContinuityEquation h hg_cont hsupp ht hm₂_cont).sub
    (hasDerivAt_firstMoment_snd_of_isContinuityEquation h hg_cont hsupp ht hm₁_cont).norm_sq

end EmpiricalAndContinuityMoments

end Papers.arxiv_2101_01970
