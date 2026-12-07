module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adrián Esteban-Pérez and Juan M. Morales, "Distributionally Robust Optimal Power Flow with
Contextual Information", arXiv:2109.07896v3 (2021), https://arxiv.org/abs/2109.07896.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Optimization.ChanceConstrained.TrimmingUnivariate
public import Papers.arxiv_2109_07896.Trimmings

/-!
# General-Norm Covariate Aggregate Space and Objective Dual Formulation

General-covariate infrastructure for Section 4 (Proposition 2, `arxiv_new.tex:605-631`) of
Adrián Esteban-Pérez and Juan M. Morales, *Distributionally Robust Optimal Power Flow with
Contextual Information* (`arXiv:2109.07896v3`), all inside
`namespace Papers.arxiv_2109_07896.DCOPF`:

1. **General-norm aggregate feature-error space**: `AggCovSpace Z := WithLp 1 (Z × ℝ)` with
   norm `‖(z, Ω)‖ = ‖z‖ + |Ω|` for an arbitrary normed covariate space `(Z, ‖·‖)`
   (`aggCovSpace_norm_eq`, `aggCovSpace_norm_sub_eq`, `aggCovSpace_dist_eq`).
2. **Covariate-general aggregate ambiguity set and worst-case expected OPF cost**:
   `opfCovAggMinTransportBudget`, `opfCovAggAmbiguitySet`, `opfCovAggWorstCaseExpectedCost`,
   integrability, upper boundedness, and nonemptiness threshold.
3. **Univariate affine cost representation and dual LP formulation**: `opfCostSlope`,
   `opfCostIntercept`, `totalGenCost_affine_eq_sumMaxAffine`, `IsOPFCovObjectiveDualFeasible`,
   `opfObjectiveDualObj`, `isOPFCovObjectiveDualFeasible_iff_univariate`,
   `exists_isGreatest_opfCovAggWorstCaseExpectedCost_and_isLeast_dual`,
   `opfCovAggWorstCaseExpectedCost_eq_sInf_dual`, and the non-`\ell_1` (`\ell_2`) witness
   `opfCovAggWorstCaseExpectedCost_l2_witness`.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2109_07896.DCOPF`:

- `AggCovSpace`, `aggCovSpace_norm_eq`, `aggCovSpace_norm_sub_eq`, `aggCovSpace_dist_eq`.
- `opfCovAggMinTransportBudget`, `opfCovAggMinTransportBudget_def`,
  `opfCovAggMinTransportBudget_nonneg`, `opfCovAggMinTransportBudget_eq_formula`,
  `exists_optimal_opfCovAggMinTransportBudget`, `opfCovAggAmbiguitySet`,
  `opfCovAggAmbiguitySet_def`, `mem_opfCovAggAmbiguitySet_iff`,
  `isProbabilityMeasure_of_mem_opfCovAggAmbiguitySet`, `opfCovAggAmbiguitySet_nonempty_iff`,
  `opfCovAggWorstCaseExpectedCost`, `opfCovAggWorstCaseExpectedCost_def`, `aggOpCostFun`,
  `aggOpCostFun_def`, `continuous_aggOpCostFun`, `continuous_aggCovSpaceOpCost`,
  `integrable_aggCovOpCost_of_mem_opfCovAggAmbiguitySet`,
  `bddAbove_opfCovAggWorstCaseExpectedCost`, `integral_le_opfCovAggWorstCaseExpectedCost`,
  `opfCovAggWorstCaseExpectedCost_le_of_forall`.
- `opfCostSlope`, `opfCostIntercept`, `opfCostSlope_mul_add_opfCostIntercept`,
  `totalGenCost_affine_eq_sumMaxAffine`, `totalGenCost_affine_eq_sum_sup'`,
  `dispatchOpCost_eq_sumMaxAffine`, `IsOPFCovObjectiveDualFeasible`,
  `isOPFCovObjectiveDualFeasible_def`, `isOPFCovObjectiveDualFeasible_iff`, `opfObjectiveDualObj`,
  `opfObjectiveDualObj_def`, `opfObjectiveDualObj_eq_univariate`,
  `isOPFCovObjectiveDualFeasible_iff_univariate`,
  `exists_isGreatest_opfCovAggWorstCaseExpectedCost_and_isLeast_dual`,
  `opfCovAggWorstCaseExpectedCost_eq_sInf_dual`, `l2WitnessGrid`, `l2WitnessDispatch`,
  `opfCovAggWorstCaseExpectedCost_l2_witness`.
-/

public section

namespace Papers.arxiv_2109_07896.DCOPF

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

/-! ### 1. General-norm covariate aggregate feature-error space -/

section CovariateSpace

/-- General aggregate feature-error space `Z × ℝ` equipped with the product norm
`‖(z, Ω)‖ = ‖z‖ + |Ω|` induced by an arbitrary norm `‖·‖` on the covariate space `Z`. -/
abbrev AggCovSpace (Z : Type*) := WithLp 1 (Z × ℝ)

/-- Exact product-norm expansion on `AggCovSpace Z`: `‖y‖ = ‖y.fst‖ + |y.snd|`. -/
theorem aggCovSpace_norm_eq {Z : Type*} [NormedAddCommGroup Z] (y : AggCovSpace Z) :
    ‖y‖ = ‖y.fst‖ + |y.snd| := by
  rw [WithLp.prod_norm_eq_of_L1, Real.norm_eq_abs]

/-- Product-norm identity for differences on `AggCovSpace Z`:
`‖x - y‖ = ‖x.fst - y.fst‖ + |x.snd - y.snd|`. -/
theorem aggCovSpace_norm_sub_eq {Z : Type*} [NormedAddCommGroup Z] (x y : AggCovSpace Z) :
    ‖x - y‖ = ‖x.fst - y.fst‖ + |x.snd - y.snd| := by
  simpa only [WithLp.sub_fst, WithLp.sub_snd] using aggCovSpace_norm_eq (x - y)

/-- Product-metric identity on `AggCovSpace Z`:
`dist x y = ‖x.fst - y.fst‖ + |x.snd - y.snd|`. -/
theorem aggCovSpace_dist_eq {Z : Type*} [NormedAddCommGroup Z] (x y : AggCovSpace Z) :
    dist x y = ‖x.fst - y.fst‖ + |x.snd - y.snd| := by
  rw [dist_eq_norm, aggCovSpace_norm_sub_eq]

private lemma properSpace_aggCovSpace {Z : Type*} [PseudoMetricSpace Z] [ProperSpace Z] :
    ProperSpace (AggCovSpace Z) := by
  refine ⟨fun x r ↦ ?_⟩
  have hsub : Metric.closedBall x r ⊆
      (WithLp.homeomorphProd 1 Z ℝ) ⁻¹'
        (Metric.closedBall x.fst r ×ˢ Metric.closedBall x.snd r) := by
    intro y hy
    rw [Metric.mem_closedBall, WithLp.prod_dist_eq_add (by norm_num)] at hy
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one] at hy
    exact ⟨(le_add_of_nonneg_right dist_nonneg).trans hy,
      (le_add_of_nonneg_left dist_nonneg).trans hy⟩
  have hcomp : IsCompact ((WithLp.homeomorphProd 1 Z ℝ) ⁻¹'
      (Metric.closedBall x.fst r ×ˢ Metric.closedBall x.snd r)) :=
    (WithLp.homeomorphProd 1 Z ℝ).isCompact_preimage.mpr
      ((isCompact_closedBall x.fst r).prod (isCompact_closedBall x.snd r))
  exact hcomp.of_isClosed_subset Metric.isClosed_closedBall hsub

end CovariateSpace

/-! ### 2. Covariate-general aggregate ambiguity set and worst-case expected cost -/

section CovariateAggregateAmbiguity

variable {B L G W Z : Type*} [Fintype W]

/-- Minimum transportation budget required to transport an empirical `(1 - α)`-trimming of
aggregate covariate-error samples `η : Fin N → AggCovSpace Z` onto
`contextAggEvent zStar f grid.windCap`. -/
@[expose] noncomputable def opfCovAggMinTransportBudget [PseudoMetricSpace Z] [MeasurableSpace Z]
    {N : ℕ} (grid : PowerGrid B L G W) (zStar : Z) (f : W → ℝ)
    (η : Fin N → AggCovSpace Z) (α : ℝ) : ℝ :=
  ChanceConstrained.minTransportBudget α η (contextAggEvent zStar f grid.windCap)

/-- Definitional unfolding of `opfCovAggMinTransportBudget`. -/
theorem opfCovAggMinTransportBudget_def [PseudoMetricSpace Z] [MeasurableSpace Z] {N : ℕ}
    (grid : PowerGrid B L G W) (zStar : Z) (f : W → ℝ)
    (η : Fin N → AggCovSpace Z) (α : ℝ) :
    opfCovAggMinTransportBudget grid zStar f η α =
      ChanceConstrained.minTransportBudget α η (contextAggEvent zStar f grid.windCap) := rfl

/-- Nonnegativity of `opfCovAggMinTransportBudget`. -/
theorem opfCovAggMinTransportBudget_nonneg [PseudoMetricSpace Z] [MeasurableSpace Z] {N : ℕ}
    (grid : PowerGrid B L G W) (zStar : Z) (f : W → ℝ)
    (η : Fin N → AggCovSpace Z) (α : ℝ) :
    0 ≤ opfCovAggMinTransportBudget grid zStar f η α :=
  ChanceConstrained.minTransportBudget_nonneg α η (contextAggEvent zStar f grid.windCap)

/-- Closed-form evaluation of `opfCovAggMinTransportBudget` via
`ChanceConstrained.minTransportBudgetFormula` for `0 < N`, `0 < α ≤ 1`, and a physical grid. -/
theorem opfCovAggMinTransportBudget_eq_formula [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {N : ℕ} (hN : 0 < N) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid)
    (zStar : Z) (f : W → ℝ) (η : Fin N → AggCovSpace Z) :
    opfCovAggMinTransportBudget grid zStar f η α =
      ChanceConstrained.minTransportBudgetFormula α η (contextAggEvent zStar f grid.windCap) :=
  ChanceConstrained.minTransportBudget_eq_formula hN hα0 hα1 η
    (nonempty_contextAggEvent zStar hgrid.windCap_nonneg)
    (isClosed_contextAggEvent zStar f grid.windCap).measurableSet

/-- Attainment of `opfCovAggMinTransportBudget` on any proper Borel metric covariate space `Z`. -/
theorem exists_optimal_opfCovAggMinTransportBudget [MetricSpace Z] [ProperSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {N : ℕ} (hN : 0 < N) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid)
    (zStar : Z) (f : W → ℝ) (η : Fin N → AggCovSpace Z) :
    ∃ B ∈ ChanceConstrained.empiricalTrimmingSet α η, ∃ P : Measure (AggCovSpace Z),
      IsProbabilityMeasure P ∧ P (contextAggEvent zStar f grid.windCap)ᶜ = 0 ∧
        TauCeti.wassersteinEDist 1 B P ≤
          ENNReal.ofReal (opfCovAggMinTransportBudget grid zStar f η α) := by
  have : ProperSpace (AggCovSpace Z) := properSpace_aggCovSpace
  exact ChanceConstrained.exists_optimal_minTransportBudget hN hα0 hα1 η
    (nonempty_contextAggEvent zStar hgrid.windCap_nonneg)
    (isClosed_contextAggEvent zStar f grid.windCap)

/-- Covariate-general univariate aggregate trimmings-based 1-Wasserstein ambiguity set
`\widehat{\mathcal{U}}_N^{\Omega}(α, ρ)` of probability measures supported on
`contextAggEvent zStar f grid.windCap` within `1`-Wasserstein distance `ρ` of some
`(1 - α)`-trimming of `η : Fin N → AggCovSpace Z` (empty for `ρ < 0`). -/
@[expose] noncomputable def opfCovAggAmbiguitySet [PseudoMetricSpace Z] [MeasurableSpace Z] {N : ℕ}
    (grid : PowerGrid B L G W) (zStar : Z) (f : W → ℝ)
    (η : Fin N → AggCovSpace Z) (α ρ : ℝ) : Set (Measure (AggCovSpace Z)) :=
  ChanceConstrained.trimmingsWassersteinBall α (contextAggEvent zStar f grid.windCap) η ρ

/-- Definitional unfolding of `opfCovAggAmbiguitySet`. -/
theorem opfCovAggAmbiguitySet_def [PseudoMetricSpace Z] [MeasurableSpace Z] {N : ℕ}
    (grid : PowerGrid B L G W) (zStar : Z) (f : W → ℝ)
    (η : Fin N → AggCovSpace Z) (α ρ : ℝ) :
    opfCovAggAmbiguitySet grid zStar f η α ρ =
      ChanceConstrained.trimmingsWassersteinBall α (contextAggEvent zStar f grid.windCap) η ρ :=
  rfl

/-- Membership characterization for `opfCovAggAmbiguitySet`. -/
@[grind =]
theorem mem_opfCovAggAmbiguitySet_iff [PseudoMetricSpace Z] [MeasurableSpace Z] {N : ℕ}
    {grid : PowerGrid B L G W} {zStar : Z} {f : W → ℝ}
    {η : Fin N → AggCovSpace Z} {α ρ : ℝ} {P : Measure (AggCovSpace Z)} :
    P ∈ opfCovAggAmbiguitySet grid zStar f η α ρ ↔
      0 ≤ ρ ∧ IsProbabilityMeasure P ∧ P (contextAggEvent zStar f grid.windCap)ᶜ = 0 ∧
        ∃ B ∈ ChanceConstrained.empiricalTrimmingSet α η,
          TauCeti.wassersteinEDist 1 B P ≤ ENNReal.ofReal ρ :=
  ChanceConstrained.mem_trimmingsWassersteinBall_iff

/-- Every measure belonging to `opfCovAggAmbiguitySet` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_opfCovAggAmbiguitySet [PseudoMetricSpace Z]
    [MeasurableSpace Z] {N : ℕ} {grid : PowerGrid B L G W} {zStar : Z} {f : W → ℝ}
    {η : Fin N → AggCovSpace Z} {α ρ : ℝ} {P : Measure (AggCovSpace Z)}
    (hP : P ∈ opfCovAggAmbiguitySet grid zStar f η α ρ) : IsProbabilityMeasure P := hP.2.1

/-- Nonemptiness characterization of `opfCovAggAmbiguitySet` on any proper Borel metric covariate
space `Z` for `0 < N`, `0 < α ≤ 1`, and a physical grid. -/
theorem opfCovAggAmbiguitySet_nonempty_iff [MetricSpace Z] [ProperSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {N : ℕ} (hN : 0 < N) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid)
    (zStar : Z) (f : W → ℝ) (η : Fin N → AggCovSpace Z) (ρ : ℝ) :
    (opfCovAggAmbiguitySet grid zStar f η α ρ).Nonempty ↔
      opfCovAggMinTransportBudget grid zStar f η α ≤ ρ := by
  have : ProperSpace (AggCovSpace Z) := properSpace_aggCovSpace
  exact ChanceConstrained.trimmingsWassersteinBall_nonempty_iff hN hα0 hα1
    (nonempty_contextAggEvent zStar hgrid.windCap_nonneg)
    (isClosed_contextAggEvent zStar f grid.windCap) η ρ

end CovariateAggregateAmbiguity

section CovariateAggregateWorstCaseCost

/-- Total operational cost function `C(g - β Ω) + ⟨c^D, r^D⟩ + ⟨c^U, r^U⟩` as a function of the
univariate aggregate wind forecast error `Ω : ℝ`. -/
@[expose] noncomputable def aggOpCostFun {B L G W : Type*} [Fintype G]
    (grid : PowerGrid B L G W) (x : DispatchDecision G) (Ω : ℝ) : ℝ :=
  totalGenCost grid (fun j ↦ x.g j - x.beta j * Ω) +
    dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp

/-- Definitional unfolding of `aggOpCostFun`. -/
theorem aggOpCostFun_def {B L G W : Type*} [Fintype G]
    (grid : PowerGrid B L G W) (x : DispatchDecision G) (Ω : ℝ) :
    aggOpCostFun grid x Ω =
      totalGenCost grid (fun j ↦ x.g j - x.beta j * Ω) +
        dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp := rfl

/-- Continuity of `aggOpCostFun grid x` in `Ω : ℝ`. -/
theorem continuous_aggOpCostFun {B L G W : Type*} [Fintype G]
    (grid : PowerGrid B L G W) (x : DispatchDecision G) :
    Continuous (aggOpCostFun grid x) :=
  ((continuous_totalGenCost_affine grid x).add continuous_const).add continuous_const

/-- Continuity of `y ↦ aggOpCostFun grid x y.snd` on `AggCovSpace Z`. -/
theorem continuous_aggCovSpaceOpCost {B L G W Z : Type*} [Fintype G] [TopologicalSpace Z]
    (grid : PowerGrid B L G W) (x : DispatchDecision G) :
    Continuous (fun y : AggCovSpace Z ↦ aggOpCostFun grid x y.snd) :=
  (continuous_aggOpCostFun grid x).comp (WithLp.continuous_snd 1 Z ℝ)

variable {B L G W Z : Type*} [Fintype G] [Fintype W]

/-- Covariate-general worst-case expected total operational cost over `opfCovAggAmbiguitySet`:
`\sup_{P \in \widehat{\mathcal{U}}_N^{\Omega}(α, ρ)} \mathbb{E}_P[C(g - β Ω) + ⟨c^D, r^D⟩ +
⟨c^U, r^U⟩]`. -/
@[expose] noncomputable def opfCovAggWorstCaseExpectedCost [PseudoMetricSpace Z] [MeasurableSpace Z]
    {N : ℕ} (grid : PowerGrid B L G W) (x : DispatchDecision G) (zStar : Z) (f : W → ℝ)
    (η : Fin N → AggCovSpace Z) (α ρ : ℝ) : ℝ :=
  sSup ((fun P : Measure (AggCovSpace Z) ↦
    ∫ y, (totalGenCost grid (fun j ↦ x.g j - x.beta j * y.snd) +
      dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp) ∂P) ''
        opfCovAggAmbiguitySet grid zStar f η α ρ)

/-- Definitional unfolding of `opfCovAggWorstCaseExpectedCost`. -/
theorem opfCovAggWorstCaseExpectedCost_def [PseudoMetricSpace Z] [MeasurableSpace Z] {N : ℕ}
    (grid : PowerGrid B L G W) (x : DispatchDecision G) (zStar : Z) (f : W → ℝ)
    (η : Fin N → AggCovSpace Z) (α ρ : ℝ) :
    opfCovAggWorstCaseExpectedCost grid x zStar f η α ρ =
      sSup ((fun P : Measure (AggCovSpace Z) ↦
        ∫ y, (totalGenCost grid (fun j ↦ x.g j - x.beta j * y.snd) +
          dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp) ∂P) ''
            opfCovAggAmbiguitySet grid zStar f η α ρ) := rfl

private lemma exists_aggCovOpCost_bounds [MetricSpace Z] [MeasurableSpace Z] {N : ℕ}
    {grid : PowerGrid B L G W} (x : DispatchDecision G) {zStar : Z} {f : W → ℝ}
    {η : Fin N → AggCovSpace Z} {α ρ : ℝ} {P₀ : Measure (AggCovSpace Z)}
    (hP₀ : P₀ ∈ opfCovAggAmbiguitySet grid zStar f η α ρ) :
    ∃ ym yM : AggCovSpace Z, ym ∈ contextAggEvent zStar f grid.windCap ∧
      ∀ y ∈ contextAggEvent zStar f grid.windCap,
        aggOpCostFun grid x ym.snd ≤ aggOpCostFun grid x y.snd ∧
          aggOpCostFun grid x y.snd ≤ aggOpCostFun grid x yM.snd := by
  let S := contextAggEvent zStar f grid.windCap
  have hSne : S.Nonempty := by
    rw [mem_opfCovAggAmbiguitySet_iff] at hP₀
    have hP₀_prob : IsProbabilityMeasure P₀ := hP₀.2.1
    by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne; dsimp only [S] at hne
    exact zero_ne_one (hP₀.2.2.1.symm.trans
      (by rw [hne, Set.compl_empty]; exact hP₀_prob.measure_univ))
  have hSc := isCompact_contextAggEvent zStar f grid.windCap
  obtain ⟨yM, _, hyM⟩ := hSc.exists_isMaxOn hSne
    (continuous_aggCovSpaceOpCost (Z := Z) grid x).continuousOn
  obtain ⟨ym, hymS, hym⟩ := hSc.exists_isMinOn hSne
    (continuous_aggCovSpaceOpCost (Z := Z) grid x).continuousOn
  exact ⟨ym, yM, hymS, fun y hy ↦ ⟨hym hy, hyM hy⟩⟩

/-- Every `P ∈ opfCovAggAmbiguitySet` integrates the aggregate operational cost finitely. -/
theorem integrable_aggCovOpCost_of_mem_opfCovAggAmbiguitySet [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {N : ℕ} {grid : PowerGrid B L G W} (x : DispatchDecision G) {zStar : Z}
    {f : W → ℝ} {η : Fin N → AggCovSpace Z} {α ρ : ℝ} {P : Measure (AggCovSpace Z)}
    (hP : P ∈ opfCovAggAmbiguitySet grid zStar f η α ρ) :
    Integrable (fun y : AggCovSpace Z ↦
      totalGenCost grid (fun j ↦ x.g j - x.beta j * y.snd) +
        dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp) P := by
  have _ := isProbabilityMeasure_of_mem_opfCovAggAmbiguitySet hP
  obtain ⟨ym, yM, _, hbounds⟩ := exists_aggCovOpCost_bounds x hP
  rw [mem_opfCovAggAmbiguitySet_iff] at hP
  refine Integrable.of_bound
    (continuous_aggCovSpaceOpCost (Z := Z) grid x).aestronglyMeasurable
    (max |aggOpCostFun grid x ym.snd| |aggOpCostFun grid x yM.snd|) ?_
  filter_upwards [mem_ae_iff.mpr hP.2.2.1] with y hy
  change ‖aggOpCostFun grid x y.snd‖ ≤ _
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hbounds y hy).1, neg_abs_le (aggOpCostFun grid x ym.snd),
      le_max_left |aggOpCostFun grid x ym.snd| |aggOpCostFun grid x yM.snd|],
    (hbounds y hy).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

/-- Boundedness from above of the expected-cost image set defining
`opfCovAggWorstCaseExpectedCost`. -/
theorem bddAbove_opfCovAggWorstCaseExpectedCost [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {N : ℕ} (grid : PowerGrid B L G W) (x : DispatchDecision G) (zStar : Z) (f : W → ℝ)
    (η : Fin N → AggCovSpace Z) (α ρ : ℝ) :
    BddAbove ((fun P : Measure (AggCovSpace Z) ↦
      ∫ y, (totalGenCost grid (fun j ↦ x.g j - x.beta j * y.snd) +
        dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp) ∂P) ''
          opfCovAggAmbiguitySet grid zStar f η α ρ) := by
  by_cases hne : (opfCovAggAmbiguitySet grid zStar f η α ρ).Nonempty
  · obtain ⟨P₀, hP₀⟩ := hne
    obtain ⟨_, yM, _, hbounds⟩ := exists_aggCovOpCost_bounds x hP₀
    refine ⟨aggOpCostFun grid x yM.snd, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    have _ := isProbabilityMeasure_of_mem_opfCovAggAmbiguitySet hP
    have hPint := integrable_aggCovOpCost_of_mem_opfCovAggAmbiguitySet x hP
    rw [mem_opfCovAggAmbiguitySet_iff] at hP
    have hae : ∀ᵐ y ∂P, aggOpCostFun grid x y.snd ≤ aggOpCostFun grid x yM.snd := by
      filter_upwards [mem_ae_iff.mpr hP.2.2.1] with y hy; exact (hbounds y hy).2
    simpa using integral_mono_ae hPint (integrable_const _) hae
  · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [hne]

/-- Every `P ∈ opfCovAggAmbiguitySet` has expected operational cost at most
`opfCovAggWorstCaseExpectedCost`. -/
theorem integral_le_opfCovAggWorstCaseExpectedCost [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {N : ℕ} {grid : PowerGrid B L G W} {x : DispatchDecision G} {zStar : Z}
    {f : W → ℝ} {η : Fin N → AggCovSpace Z} {α ρ : ℝ} {P : Measure (AggCovSpace Z)}
    (hP : P ∈ opfCovAggAmbiguitySet grid zStar f η α ρ) :
    ∫ y, (totalGenCost grid (fun j ↦ x.g j - x.beta j * y.snd) +
      dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp) ∂P ≤
        opfCovAggWorstCaseExpectedCost grid x zStar f η α ρ :=
  le_csSup (bddAbove_opfCovAggWorstCaseExpectedCost grid x zStar f η α ρ) ⟨P, hP, rfl⟩

/-- Uniform upper-bound characterization of `opfCovAggWorstCaseExpectedCost` when nonempty. -/
theorem opfCovAggWorstCaseExpectedCost_le_of_forall [PseudoMetricSpace Z] [MeasurableSpace Z]
    {N : ℕ} {grid : PowerGrid B L G W} {x : DispatchDecision G} {zStar : Z} {f : W → ℝ}
    {η : Fin N → AggCovSpace Z} {α ρ c : ℝ}
    (hne : (opfCovAggAmbiguitySet grid zStar f η α ρ).Nonempty)
    (hc : ∀ P ∈ opfCovAggAmbiguitySet grid zStar f η α ρ,
      ∫ y, (totalGenCost grid (fun j ↦ x.g j - x.beta j * y.snd) +
        dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp) ∂P ≤ c) :
    opfCovAggWorstCaseExpectedCost grid x zStar f η α ρ ≤ c := by
  refine csSup_le (hne.image _) ?_; rintro _ ⟨P, hP, rfl⟩; exact hc P hP

end CovariateAggregateWorstCaseCost

/-! ### 3. Univariate affine cost representation and general dual LP predicate -/

section ObjectiveDualDefs

/-- Univariate aggregate-error slope `-m_{js} β_j` of block `s` for generator `j`. -/
@[expose] def opfCostSlope {B L G W : Type*} (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (j : G) (s : Fin (grid.numBlocks j)) : ℝ := -grid.blockSlope j s * x.beta j

/-- Definitional unfolding of `opfCostSlope`. -/
theorem opfCostSlope_def {B L G W : Type*} (grid : PowerGrid B L G W) (x : DispatchDecision G) :
    opfCostSlope grid x = fun j s ↦ -grid.blockSlope j s * x.beta j := rfl

@[simp, grind =] theorem opfCostSlope_apply {B L G W : Type*} (grid : PowerGrid B L G W)
    (x : DispatchDecision G) (j : G) (s : Fin (grid.numBlocks j)) :
    opfCostSlope grid x j s = -grid.blockSlope j s * x.beta j := rfl

/-- Univariate aggregate-error intercept `m_{js} g_j + n_{js}` of block `s` for generator `j`. -/
@[expose] def opfCostIntercept {B L G W : Type*} (grid : PowerGrid B L G W)
    (x : DispatchDecision G) (j : G) (s : Fin (grid.numBlocks j)) : ℝ :=
  grid.blockSlope j s * x.g j + grid.blockIntercept j s

/-- Definitional unfolding of `opfCostIntercept`. -/
theorem opfCostIntercept_def {B L G W : Type*} (grid : PowerGrid B L G W)
    (x : DispatchDecision G) :
    opfCostIntercept grid x = fun j s ↦ grid.blockSlope j s * x.g j + grid.blockIntercept j s := rfl

@[simp, grind =] theorem opfCostIntercept_apply {B L G W : Type*} (grid : PowerGrid B L G W)
    (x : DispatchDecision G) (j : G) (s : Fin (grid.numBlocks j)) :
    opfCostIntercept grid x j s = grid.blockSlope j s * x.g j + grid.blockIntercept j s := rfl

/-- Rearrangement of each generator's cost block as an affine function of `Ω`. -/
theorem opfCostSlope_mul_add_opfCostIntercept {B L G W : Type*} (grid : PowerGrid B L G W)
    (x : DispatchDecision G) (j : G) (s : Fin (grid.numBlocks j)) (Ω : ℝ) :
    opfCostSlope grid x j s * Ω + opfCostIntercept grid x j s =
      grid.blockSlope j s * (x.g j - x.beta j * Ω) + grid.blockIntercept j s := by
  rw [opfCostSlope_apply grid x, opfCostIntercept_apply grid x]; ring

/-- Identification of `totalGenCost grid (fun j ↦ x.g j - x.beta j * Ω)` with
`ChanceConstrained.sumMaxAffine`. -/
theorem totalGenCost_affine_eq_sumMaxAffine {B L G W : Type*} [Fintype G]
    (grid : PowerGrid B L G W) (x : DispatchDecision G) (Ω : ℝ) :
    totalGenCost grid (fun j ↦ x.g j - x.beta j * Ω) =
      ChanceConstrained.sumMaxAffine grid.numBlocks
        (opfCostSlope grid x) (opfCostIntercept grid x) Ω := by
  rw [totalGenCost_def, ChanceConstrained.sumMaxAffine_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [genBlockCost_def]; split_ifs with h
  · exact Finset.sup'_congr _ rfl fun s _ ↦
      (opfCostSlope_mul_add_opfCostIntercept grid x j s Ω).symm
  · rfl

/-- On a physical grid (`0 < grid.numBlocks j`), the univariate generation cost equals the sum of
nonempty block maxima `\sum_j \max_s (m_{js}(g_j - β_j Ω) + n_{js})`. -/
theorem totalGenCost_affine_eq_sum_sup' {B L G W : Type*} [Fintype G]
    {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid) (x : DispatchDecision G) (Ω : ℝ) :
    totalGenCost grid (fun j ↦ x.g j - x.beta j * Ω) =
      ∑ j : G, (Finset.univ : Finset (Fin (grid.numBlocks j))).sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (hgrid.numBlocks_pos j)))
        (fun s ↦ grid.blockSlope j s * (x.g j - x.beta j * Ω) + grid.blockIntercept j s) := by
  rw [totalGenCost_def]
  exact Finset.sum_congr rfl fun j _ ↦ genBlockCost_of_pos grid j _ (hgrid.numBlocks_pos j)

/-- Representation of `dispatchOpCost` via `ChanceConstrained.sumMaxAffine` evaluated at
`aggWindError ω` plus reserve procurement costs. -/
theorem dispatchOpCost_eq_sumMaxAffine {B L G W : Type*} [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (x : DispatchDecision G) (ω : W → ℝ) :
    dispatchOpCost grid x ω =
      ChanceConstrained.sumMaxAffine grid.numBlocks
        (opfCostSlope grid x) (opfCostIntercept grid x) (aggWindError ω) +
        dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp := by
  rw [dispatchOpCost_eq_affine grid x, totalGenCost_affine_eq_sumMaxAffine]

/-- Feasibility predicate for the continuous linear program of Proposition 2
(`arxiv_new.tex:605-631`) over an arbitrary normed covariate space `(Z, ‖·‖)` with aggregate sample
points `η : Fin N → AggCovSpace Z`, partitioning `i : Fin N` by `(η i).snd < Ω_lo`,
`Ω_lo ≤ (η i).snd ∧ (η i).snd ≤ Ω_hi`, and `Ω_hi < (η i).snd`. -/
@[expose] def IsOPFCovObjectiveDualFeasible {B L G W Z : Type*} [Fintype G] [Fintype W]
    [NormedAddCommGroup Z] {N : ℕ} (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar : Z) (f : W → ℝ) (η : Fin N → AggCovSpace Z)
    (lam θ : ℝ) (muBar t : Fin N → ℝ) (tLo tHi tHat : Fin N → G → ℝ) : Prop :=
  let Ω_lo := -∑ m, f m; let Ω_hi := ∑ m, (grid.windCap m - f m)
  let ωAgg : Fin N → ℝ := fun i ↦ (η i).snd
  0 ≤ lam ∧ (∀ i, 0 ≤ muBar i) ∧ (∀ i, t i ≤ muBar i + θ + lam * ‖zStar - (η i).fst‖) ∧
    (∀ i, ωAgg i < Ω_lo → (∑ j, tLo i j) - lam * (Ω_lo - ωAgg i) ≤ t i ∧
      (∑ j, tHi i j) - lam * (Ω_hi - ωAgg i) ≤ t i) ∧
    (∀ i, Ω_hi < ωAgg i → (∑ j, tLo i j) + lam * (Ω_lo - ωAgg i) ≤ t i ∧
      (∑ j, tHi i j) + lam * (Ω_hi - ωAgg i) ≤ t i) ∧
    (∀ i, Ω_lo ≤ ωAgg i ∧ ωAgg i ≤ Ω_hi → (∑ j, tHi i j) - lam * (Ω_hi - ωAgg i) ≤ t i ∧
      (∑ j, tLo i j) + lam * (Ω_lo - ωAgg i) ≤ t i ∧ ∑ j, tHat i j ≤ t i) ∧
    (∀ i j s, grid.blockSlope j s * (x.g j - x.beta j * Ω_lo) + grid.blockIntercept j s ≤ tLo i j) ∧
    (∀ i j s, grid.blockSlope j s * (x.g j - x.beta j * Ω_hi) + grid.blockIntercept j s ≤ tHi i j) ∧
    (∀ i j s, grid.blockSlope j s * (x.g j - x.beta j * ωAgg i) + grid.blockIntercept j s ≤
      tHat i j)

/-- Definitional unfolding of `IsOPFCovObjectiveDualFeasible`. -/
theorem isOPFCovObjectiveDualFeasible_def {B L G W Z : Type*} [Fintype G] [Fintype W]
    [NormedAddCommGroup Z] {N : ℕ} (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar : Z) (f : W → ℝ) (η : Fin N → AggCovSpace Z)
    (lam θ : ℝ) (muBar t : Fin N → ℝ) (tLo tHi tHat : Fin N → G → ℝ) :
    IsOPFCovObjectiveDualFeasible grid x zStar f η lam θ muBar t tLo tHi tHat =
      (let Ω_lo := -∑ m, f m; let Ω_hi := ∑ m, (grid.windCap m - f m)
       let ωAgg : Fin N → ℝ := fun i ↦ (η i).snd
       0 ≤ lam ∧ (∀ i, 0 ≤ muBar i) ∧ (∀ i, t i ≤ muBar i + θ + lam * ‖zStar - (η i).fst‖) ∧
         (∀ i, ωAgg i < Ω_lo → (∑ j, tLo i j) - lam * (Ω_lo - ωAgg i) ≤ t i ∧
           (∑ j, tHi i j) - lam * (Ω_hi - ωAgg i) ≤ t i) ∧
         (∀ i, Ω_hi < ωAgg i → (∑ j, tLo i j) + lam * (Ω_lo - ωAgg i) ≤ t i ∧
           (∑ j, tHi i j) + lam * (Ω_hi - ωAgg i) ≤ t i) ∧
         (∀ i, Ω_lo ≤ ωAgg i ∧ ωAgg i ≤ Ω_hi → (∑ j, tHi i j) - lam * (Ω_hi - ωAgg i) ≤ t i ∧
           (∑ j, tLo i j) + lam * (Ω_lo - ωAgg i) ≤ t i ∧ ∑ j, tHat i j ≤ t i) ∧
         (∀ i j s, grid.blockSlope j s * (x.g j - x.beta j * Ω_lo) + grid.blockIntercept j s ≤
           tLo i j) ∧
         (∀ i j s, grid.blockSlope j s * (x.g j - x.beta j * Ω_hi) + grid.blockIntercept j s ≤
           tHi i j) ∧
         (∀ i j s, grid.blockSlope j s * (x.g j - x.beta j * ωAgg i) + grid.blockIntercept j s ≤
           tHat i j)) := rfl

@[grind =]
theorem isOPFCovObjectiveDualFeasible_iff {B L G W Z : Type*} [Fintype G] [Fintype W]
    [NormedAddCommGroup Z] {N : ℕ} {grid : PowerGrid B L G W} {x : DispatchDecision G}
    {zStar : Z} {f : W → ℝ} {η : Fin N → AggCovSpace Z}
    {lam θ : ℝ} {muBar t : Fin N → ℝ} {tLo tHi tHat : Fin N → G → ℝ} :
    IsOPFCovObjectiveDualFeasible grid x zStar f η lam θ muBar t tLo tHi tHat ↔
      let Ω_lo := -∑ m, f m; let Ω_hi := ∑ m, (grid.windCap m - f m)
      let ωAgg : Fin N → ℝ := fun i ↦ (η i).snd
      0 ≤ lam ∧ (∀ i, 0 ≤ muBar i) ∧ (∀ i, t i ≤ muBar i + θ + lam * ‖zStar - (η i).fst‖) ∧
        (∀ i, ωAgg i < Ω_lo → (∑ j, tLo i j) - lam * (Ω_lo - ωAgg i) ≤ t i ∧
          (∑ j, tHi i j) - lam * (Ω_hi - ωAgg i) ≤ t i) ∧
        (∀ i, Ω_hi < ωAgg i → (∑ j, tLo i j) + lam * (Ω_lo - ωAgg i) ≤ t i ∧
          (∑ j, tHi i j) + lam * (Ω_hi - ωAgg i) ≤ t i) ∧
        (∀ i, Ω_lo ≤ ωAgg i ∧ ωAgg i ≤ Ω_hi → (∑ j, tHi i j) - lam * (Ω_hi - ωAgg i) ≤ t i ∧
          (∑ j, tLo i j) + lam * (Ω_lo - ωAgg i) ≤ t i ∧ ∑ j, tHat i j ≤ t i) ∧
        (∀ i j s, grid.blockSlope j s * (x.g j - x.beta j * Ω_lo) + grid.blockIntercept j s ≤
          tLo i j) ∧
        (∀ i j s, grid.blockSlope j s * (x.g j - x.beta j * Ω_hi) + grid.blockIntercept j s ≤
          tHi i j) ∧
        (∀ i j s, grid.blockSlope j s * (x.g j - x.beta j * ωAgg i) + grid.blockIntercept j s ≤
          tHat i j) := Iff.rfl

/-- Objective value of the continuous dual linear program for the aggregate worst-case expected
OPF cost: `λ ρ + θ + (N α)⁻¹ ∑ i, μ̄_i + ⟨c^D, r^D⟩ + ⟨c^U, r^U⟩`. -/
@[expose] noncomputable def opfObjectiveDualObj {B L G W : Type*} [Fintype G]
    (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (N : ℕ) (α ρ lam θ : ℝ) (muBar : Fin N → ℝ) : ℝ :=
  lam * ρ + θ + ((N : ℝ) * α)⁻¹ * (∑ i, muBar i) +
    dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp

/-- Definitional unfolding of `opfObjectiveDualObj`. -/
theorem opfObjectiveDualObj_def {B L G W : Type*} [Fintype G]
    (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (N : ℕ) (α ρ lam θ : ℝ) (muBar : Fin N → ℝ) :
    opfObjectiveDualObj grid x N α ρ lam θ muBar =
      lam * ρ + θ + ((N : ℝ) * α)⁻¹ * (∑ i, muBar i) +
        dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp := rfl

/-- Decomposition of `opfObjectiveDualObj` into
`ChanceConstrained.trimmingsUnivariateDualObj` plus deterministic reserve procurement costs. -/
theorem opfObjectiveDualObj_eq_univariate {B L G W : Type*} [Fintype G]
    (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (N : ℕ) (α ρ lam θ : ℝ) (muBar : Fin N → ℝ) :
    opfObjectiveDualObj grid x N α ρ lam θ muBar =
      ChanceConstrained.trimmingsUnivariateDualObj N α ρ lam θ muBar +
        dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp := by
  rw [opfObjectiveDualObj_def grid x, ChanceConstrained.trimmingsUnivariateDualObj_def]

/-- Exact equivalence between `IsOPFCovObjectiveDualFeasible` and
`ChanceConstrained.IsTrimmingsUnivariateDualFeasible` instantiated with `opfCostSlope` and
`opfCostIntercept` over an arbitrary normed covariate space `(Z, ‖·‖)`. -/
theorem isOPFCovObjectiveDualFeasible_iff_univariate {B L G W Z : Type*} [Fintype G] [Fintype W]
    [NormedAddCommGroup Z] {N : ℕ} (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar : Z) (f : W → ℝ) (η : Fin N → AggCovSpace Z)
    (lam θ : ℝ) (muBar t : Fin N → ℝ) (tLo tHi tHat : Fin N → G → ℝ) :
    IsOPFCovObjectiveDualFeasible grid x zStar f η lam θ muBar t tLo tHi tHat ↔
      ChanceConstrained.IsTrimmingsUnivariateDualFeasible
        zStar (-∑ m, f m) (∑ m, (grid.windCap m - f m))
        η grid.numBlocks (opfCostSlope grid x) (opfCostIntercept grid x)
        lam θ muBar t tLo tHi tHat := by
  rw [isOPFCovObjectiveDualFeasible_iff (grid := grid) (x := x),
    ChanceConstrained.isTrimmingsUnivariateDualFeasible_iff]
  simp_rw [dist_eq_norm, opfCostSlope_mul_add_opfCostIntercept, and_imp]

end ObjectiveDualDefs

/-! ### 4. Proposition 2 in arbitrary normed covariate spaces and non-`\ell_1` witness -/

section GeneralNormProposition2

private lemma contextAggEvent_cov_eq_setOf_Icc {W Z : Type*} [Fintype W]
    (zStar : Z) (f windCap : W → ℝ) :
    contextAggEvent zStar f windCap =
      {y : AggCovSpace Z | y.fst = zStar ∧
        y.snd ∈ Set.Icc (-∑ m, f m) (∑ m, (windCap m - f m))} := by
  ext y; rw [mem_contextAggEvent_iff, aggErrorInterval_def]; rfl

private lemma integral_aggCovOpCost_eq_sumMaxAffine_add {B L G W Z : Type*} [Fintype G]
    [Fintype W] [NormedAddCommGroup Z] [MeasurableSpace Z] [BorelSpace Z] {N : ℕ}
    {grid : PowerGrid B L G W} (x : DispatchDecision G) {zStar : Z} {f : W → ℝ}
    {η : Fin N → AggCovSpace Z} {α ρ : ℝ} {P : Measure (AggCovSpace Z)}
    (hP : P ∈ opfCovAggAmbiguitySet grid zStar f η α ρ) :
    ∫ y, (totalGenCost grid (fun j ↦ x.g j - x.beta j * y.snd) +
        dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp) ∂P =
      (∫ y, ChanceConstrained.sumMaxAffine grid.numBlocks
        (opfCostSlope grid x) (opfCostIntercept grid x) y.snd ∂P) +
        dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp := by
  have _ := isProbabilityMeasure_of_mem_opfCovAggAmbiguitySet hP
  let cRes : ℝ := dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp
  have htot_int : Integrable (fun y : AggCovSpace Z ↦
      totalGenCost grid (fun j ↦ x.g j - x.beta j * y.snd)) P :=
    ((integrable_aggCovOpCost_of_mem_opfCovAggAmbiguitySet x hP).sub
      (integrable_const cRes)).congr (Filter.Eventually.of_forall fun _ ↦ by dsimp [cRes]; ring)
  rw [show (fun y : AggCovSpace Z ↦ totalGenCost grid (fun j ↦ x.g j - x.beta j * y.snd) +
        dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp) =
      fun y ↦ totalGenCost grid (fun j ↦ x.g j - x.beta j * y.snd) + cRes from
        funext fun _ ↦ by dsimp [cRes]; ring,
    integral_add htot_int (integrable_const cRes), integral_const, probReal_univ, one_smul]
  simp_rw [totalGenCost_affine_eq_sumMaxAffine]; dsimp [cRes]; ring

/-- **Simultaneous attainment and strong continuous LP duality for Proposition 2
(`arxiv_new.tex:605-631`) over an arbitrary normed covariate space `(Z, ‖·‖)`**:
for any `[NormedAddCommGroup Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]`
(with product ground norm `‖(z, Ω)‖ = ‖z‖ + |Ω|`), `0 < N`, `0 < α ≤ 1`, a physical grid `grid`,
and `opfCovAggMinTransportBudget ≤ ρ`, there exist an optimal distribution
`PStar ∈ opfCovAggAmbiguitySet` attaining `opfCovAggWorstCaseExpectedCost` and an optimal dual
solution attaining the infimum of `opfObjectiveDualObj`, with equal objective values. -/
theorem exists_isGreatest_opfCovAggWorstCaseExpectedCost_and_isLeast_dual
    {B L G W Z : Type*} [Fintype G] [Fintype W] [NormedAddCommGroup Z] [MeasurableSpace Z]
    [BorelSpace Z] [SecondCountableTopology Z] {N : ℕ} (hN : 0 < N)
    {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid) (x : DispatchDecision G)
    (zStar : Z) (f : W → ℝ) (η : Fin N → AggCovSpace Z)
    (hρ : opfCovAggMinTransportBudget grid zStar f η α ≤ ρ) :
    ∃ (PStar : Measure (AggCovSpace Z)) (lam θ : ℝ) (muBar t : Fin N → ℝ)
      (tLo tHi tHat : Fin N → G → ℝ),
      PStar ∈ opfCovAggAmbiguitySet grid zStar f η α ρ ∧
      IsOPFCovObjectiveDualFeasible grid x zStar f η lam θ muBar t tLo tHi tHat ∧
      IsGreatest ((fun P : Measure (AggCovSpace Z) ↦
        ∫ y, (totalGenCost grid (fun j ↦ x.g j - x.beta j * y.snd) +
          dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp) ∂P) ''
            opfCovAggAmbiguitySet grid zStar f η α ρ)
        (∫ y, (totalGenCost grid (fun j ↦ x.g j - x.beta j * y.snd) +
          dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp) ∂PStar) ∧
      IsLeast {val : ℝ | ∃ (lam' θ' : ℝ) (muBar' t' : Fin N → ℝ)
        (tLo' tHi' tHat' : Fin N → G → ℝ),
          IsOPFCovObjectiveDualFeasible grid x zStar f η lam' θ' muBar' t' tLo' tHi' tHat' ∧
          val = opfObjectiveDualObj grid x N α ρ lam' θ' muBar'}
        (opfObjectiveDualObj grid x N α ρ lam θ muBar) ∧
      ∫ y, (totalGenCost grid (fun j ↦ x.g j - x.beta j * y.snd) +
        dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp) ∂PStar =
          opfObjectiveDualObj grid x N α ρ lam θ muBar := by
  have hl : -∑ m, f m ≤ ∑ m, (grid.windCap m - f m) := by
    rw [Finset.sum_sub_distrib]
    linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) ↦ hgrid.windCap_nonneg m]
  have hρ' : ChanceConstrained.minTransportBudget α η
      {y : AggCovSpace Z | y.fst = zStar ∧
        y.snd ∈ Set.Icc (-∑ m, f m) (∑ m, (grid.windCap m - f m))} ≤ ρ := by
    rwa [← contextAggEvent_cov_eq_setOf_Icc, ← opfCovAggMinTransportBudget_def]
  obtain ⟨PStar, lam, θ, muBar, t, tLo, tHi, tHat, hPStar_mem', hdual_uni, hMax_uni, hMin_uni,
      hEq_uni⟩ :=
    ChanceConstrained.exists_isGreatest_integral_sumMaxAffine_and_isLeast_univariateDual
      hN hα0 hα1 zStar hl η hgrid.numBlocks_pos
      (opfCostSlope grid x) (opfCostIntercept grid x) hρ'
  have hPStar_mem : PStar ∈ opfCovAggAmbiguitySet grid zStar f η α ρ := by
    rwa [opfCovAggAmbiguitySet_def, contextAggEvent_cov_eq_setOf_Icc]
  have hdual : IsOPFCovObjectiveDualFeasible grid x zStar f η lam θ muBar t tLo tHi tHat :=
    (isOPFCovObjectiveDualFeasible_iff_univariate grid x zStar f η lam θ muBar t tLo tHi tHat).mpr
      hdual_uni
  refine ⟨PStar, lam, θ, muBar, t, tLo, tHi, tHat, hPStar_mem, hdual,
    ⟨⟨PStar, hPStar_mem, rfl⟩, ?_⟩, ⟨⟨lam, θ, muBar, t, tLo, tHi, tHat, hdual, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨P, hP, rfl⟩; dsimp only
    rw [integral_aggCovOpCost_eq_sumMaxAffine_add x hP,
      integral_aggCovOpCost_eq_sumMaxAffine_add x hPStar_mem]
    have hP' : P ∈ ChanceConstrained.trimmingsWassersteinBall α
        {y : AggCovSpace Z | y.fst = zStar ∧
          y.snd ∈ Set.Icc (-∑ m, f m) (∑ m, (grid.windCap m - f m))} η ρ := by
      rwa [← contextAggEvent_cov_eq_setOf_Icc, ← opfCovAggAmbiguitySet_def]
    linarith [hMax_uni.2 ⟨P, hP', rfl⟩]
  · rintro _ ⟨lam', θ', muBar', t', tLo', tHi', tHat', hdual', rfl⟩
    rw [opfObjectiveDualObj_eq_univariate, opfObjectiveDualObj_eq_univariate]
    linarith [hMin_uni.2 ⟨lam', θ', muBar', t', tLo', tHi', tHat',
      (isOPFCovObjectiveDualFeasible_iff_univariate grid x zStar f η
        lam' θ' muBar' t' tLo' tHi' tHat').mp hdual', rfl⟩]
  · rw [integral_aggCovOpCost_eq_sumMaxAffine_add x hPStar_mem, opfObjectiveDualObj_eq_univariate,
      hEq_uni]

/-- **Proposition 2 (`arxiv_new.tex:605-631`) in full arbitrary-norm generality**: for an
arbitrary normed covariate space `(Z, ‖·‖)` (`[NormedAddCommGroup Z] [MeasurableSpace Z]
[BorelSpace Z] [SecondCountableTopology Z]`) equipped with product ground norm `‖(z, Ω)‖ = ‖z‖ +
|Ω|`, `0 < N`, `0 < α ≤ 1`, a physical grid `grid`, and `opfCovAggMinTransportBudget ≤ ρ`,
`opfCovAggWorstCaseExpectedCost` equals the infimum of `opfObjectiveDualObj` over
`IsOPFCovObjectiveDualFeasible`. -/
theorem opfCovAggWorstCaseExpectedCost_eq_sInf_dual
    {B L G W Z : Type*} [Fintype G] [Fintype W] [NormedAddCommGroup Z] [MeasurableSpace Z]
    [BorelSpace Z] [SecondCountableTopology Z] {N : ℕ} (hN : 0 < N)
    {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid) (x : DispatchDecision G)
    (zStar : Z) (f : W → ℝ) (η : Fin N → AggCovSpace Z)
    (hρ : opfCovAggMinTransportBudget grid zStar f η α ≤ ρ) :
    opfCovAggWorstCaseExpectedCost grid x zStar f η α ρ =
      sInf {val : ℝ | ∃ (lam θ : ℝ) (muBar t : Fin N → ℝ) (tLo tHi tHat : Fin N → G → ℝ),
        IsOPFCovObjectiveDualFeasible grid x zStar f η lam θ muBar t tLo tHi tHat ∧
        val = opfObjectiveDualObj grid x N α ρ lam θ muBar} := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hMax, hMin, hEq⟩ :=
    exists_isGreatest_opfCovAggWorstCaseExpectedCost_and_isLeast_dual
      hN hα0 hα1 hgrid x zStar f η hρ
  rw [opfCovAggWorstCaseExpectedCost_def, hMax.csSup_eq, hMin.csInf_eq, hEq]

/-- Physical 1-bus, 1-line, 1-generator, 1-wind-plant `PowerGrid` for the Euclidean `\ell_2`
covariate witness of Proposition 2 (`opfCovAggWorstCaseExpectedCost_l2_witness`). -/
@[expose] noncomputable def l2WitnessGrid : PowerGrid (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
  { load := fun _ ↦ 3, gMin := fun _ ↦ 0, gMax := fun _ ↦ 4, lineCap := fun _ ↦ 10
    ptdfGen := 0, ptdfWind := 0, ptdfBus := 0, windCap := fun _ ↦ 2
    costDown := fun _ ↦ 0, costUp := fun _ ↦ 0, numBlocks := fun _ ↦ 1
    blockSlope := fun _ _ ↦ 1, blockIntercept := fun _ _ ↦ 0, shedCost := fun _ ↦ 100 }

/-- Deterministically feasible dispatch decision (`g = 2, β = 1, r^D = 2, r^U = 0`) for
`l2WitnessGrid`. -/
@[expose] noncomputable def l2WitnessDispatch : DispatchDecision (Fin 1) :=
  { g := fun _ ↦ 2, beta := fun _ ↦ 1, rDown := fun _ ↦ 2, rUp := fun _ ↦ 0 }

/-- Unfolding lemma for `l2WitnessGrid`. -/
theorem l2WitnessGrid_def :
    l2WitnessGrid =
      { load := fun _ ↦ 3, gMin := fun _ ↦ 0, gMax := fun _ ↦ 4, lineCap := fun _ ↦ 10
        ptdfGen := 0, ptdfWind := 0, ptdfBus := 0, windCap := fun _ ↦ 2
        costDown := fun _ ↦ 0, costUp := fun _ ↦ 0, numBlocks := fun _ ↦ 1
        blockSlope := fun _ _ ↦ 1, blockIntercept := fun _ _ ↦ 0, shedCost := fun _ ↦ 100 } := by
  rfl

/-- Unfolding lemma for `l2WitnessDispatch`. -/
theorem l2WitnessDispatch_def :
    l2WitnessDispatch =
      { g := fun _ ↦ 2, beta := fun _ ↦ 1, rDown := fun _ ↦ 2, rUp := fun _ ↦ 0 } := by
  rfl

private lemma l2WitnessGrid_load : l2WitnessGrid.load = fun _ ↦ 3 := rfl
private lemma l2WitnessGrid_gMin : l2WitnessGrid.gMin = fun _ ↦ 0 := rfl
private lemma l2WitnessGrid_gMax : l2WitnessGrid.gMax = fun _ ↦ 4 := rfl
private lemma l2WitnessGrid_lineCap : l2WitnessGrid.lineCap = fun _ ↦ 10 := rfl
private lemma l2WitnessGrid_ptdfGen : l2WitnessGrid.ptdfGen = 0 := rfl
private lemma l2WitnessGrid_ptdfWind : l2WitnessGrid.ptdfWind = 0 := rfl
private lemma l2WitnessGrid_ptdfBus : l2WitnessGrid.ptdfBus = 0 := rfl
private lemma l2WitnessGrid_windCap : l2WitnessGrid.windCap = fun _ ↦ 2 := rfl
private lemma l2WitnessGrid_numBlocks : l2WitnessGrid.numBlocks = fun _ ↦ 1 := rfl
private lemma l2WitnessGrid_blockSlope : l2WitnessGrid.blockSlope = fun _ _ ↦ 1 := rfl
private lemma l2WitnessGrid_blockIntercept : l2WitnessGrid.blockIntercept = fun _ _ ↦ 0 := rfl
private lemma l2WitnessGrid_costDown : l2WitnessGrid.costDown = fun _ ↦ 0 := rfl
private lemma l2WitnessGrid_costUp : l2WitnessGrid.costUp = fun _ ↦ 0 := rfl
private lemma l2WitnessDispatch_g : l2WitnessDispatch.g = fun _ ↦ 2 := rfl
private lemma l2WitnessDispatch_beta : l2WitnessDispatch.beta = fun _ ↦ 1 := rfl
private lemma l2WitnessDispatch_rDown : l2WitnessDispatch.rDown = fun _ ↦ 2 := rfl
private lemma l2WitnessDispatch_rUp : l2WitnessDispatch.rUp = fun _ ↦ 0 := rfl

/-- **Concrete non-`\ell_1` (`\ell_2`) covariate witness for Proposition 2**: on Euclidean
`Z := PiLp 2 (fun _ : Fin 2 ↦ ℝ)` (where `‖![3, 4]‖ = 5 ≠ 7`), with `l2WitnessGrid`, `zStar = 0`,
`f = 1`, `η 0 = (WithLp.toLp 2 ![3, 4], 0)`, `N = 1`, `α = 1`, and `ρ = 6`, we have
`opfCovAggMinTransportBudget = 5 ≤ 6`, and both the primal worst-case expected OPF cost
`opfCovAggWorstCaseExpectedCost` and the dual LP infimum equal `3`, realized by the explicit
feasible dual solution `(λ, θ, μ̄, t, tLo, tHi, tHat) = (1, -3, 0, 2, 3, 1, 2)`. -/
theorem opfCovAggWorstCaseExpectedCost_l2_witness :
    let Z := PiLp 2 (fun _ : Fin 2 ↦ ℝ)
    let zStar : Z := WithLp.toLp 2 ![0, 0]
    let f : Fin 1 → ℝ := fun _ ↦ 1
    let η : Fin 1 → AggCovSpace Z := fun _ ↦ WithLp.toLp 1 (WithLp.toLp 2 ![3, 4], (0 : ℝ))
    IsPhysicalGrid l2WitnessGrid ∧
      IsDeterministicFeasible l2WitnessGrid f l2WitnessDispatch ∧
      ‖(η 0).fst‖ = 5 ∧
      opfCovAggMinTransportBudget l2WitnessGrid zStar f η 1 = 5 ∧
      IsOPFCovObjectiveDualFeasible l2WitnessGrid l2WitnessDispatch zStar f η
        1 (-3) 0 (fun _ ↦ 2) (fun _ _ ↦ 3) (fun _ _ ↦ 1) (fun _ _ ↦ 2) ∧
      opfObjectiveDualObj l2WitnessGrid l2WitnessDispatch 1 1 6 1 (-3) 0 = 3 ∧
      opfCovAggWorstCaseExpectedCost l2WitnessGrid l2WitnessDispatch zStar f η 1 6 = 3 ∧
      sInf {val : ℝ | ∃ (lam θ : ℝ) (muBar t : Fin 1 → ℝ) (tLo tHi tHat : Fin 1 → Fin 1 → ℝ),
        IsOPFCovObjectiveDualFeasible l2WitnessGrid l2WitnessDispatch
          zStar f η lam θ muBar t tLo tHi tHat ∧
        val = opfObjectiveDualObj l2WitnessGrid l2WitnessDispatch 1 1 6 lam θ muBar} = 3 := by
  intro Z zStar f η
  have hphys : IsPhysicalGrid l2WitnessGrid := by
    rw [isPhysicalGrid_iff]
    exact ⟨fun _ ↦ by norm_num [l2WitnessGrid_windCap],
      fun _ ↦ by norm_num [l2WitnessGrid_numBlocks],
      fun _ ↦ by norm_num [l2WitnessGrid_gMin, l2WitnessGrid_gMax],
      fun _ ↦ by norm_num [l2WitnessGrid_lineCap],
      fun _ ↦ by norm_num [l2WitnessGrid_load],
      fun _ ↦ ⟨by norm_num [l2WitnessGrid_costDown], by norm_num [l2WitnessGrid_costUp]⟩⟩
  have hdet : IsDeterministicFeasible l2WitnessGrid f l2WitnessDispatch := by
    rw [isDeterministicFeasible_iff]
    exact ⟨fun _ ↦ by norm_num [l2WitnessDispatch_g, l2WitnessDispatch_rUp, l2WitnessGrid_gMax],
      fun _ ↦ by norm_num [l2WitnessGrid_gMin, l2WitnessDispatch_g, l2WitnessDispatch_rDown],
      by norm_num [l2WitnessDispatch_g, f, l2WitnessGrid_load, Fin.sum_univ_one],
      ⟨by norm_num [l2WitnessDispatch_beta, Fin.sum_univ_one],
        fun _ ↦ by norm_num [l2WitnessDispatch_beta]⟩⟩
  have hnorm_fst : ‖(η 0).fst‖ = 5 := by
    rw [PiLp.norm_eq_of_L2]
    simp only [η, WithLp.toLp_fst, PiLp.toLp_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [show (3 : ℝ) ^ 2 + (4 : ℝ) ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnorm_sub : ‖zStar - (η 0).fst‖ = 5 := by
    have hz : zStar = 0 := by ext i; fin_cases i <;> rfl
    rw [hz, zero_sub, norm_neg, hnorm_fst]
  let S_agg := contextAggEvent zStar f l2WitnessGrid.windCap
  let y0 : AggCovSpace Z := WithLp.toLp 1 (zStar, (0 : ℝ))
  have hy0_mem : y0 ∈ S_agg := by
    rw [mem_contextAggEvent_iff, aggErrorInterval_def]
    exact ⟨rfl, by norm_num [y0, f, l2WitnessGrid_windCap, Fin.sum_univ_one]⟩
  have hinf : Metric.infDist (η 0) S_agg = 5 := by
    refine le_antisymm ?_ ?_
    · refine (Metric.infDist_le_dist_of_mem hy0_mem).trans_eq ?_
      rw [aggCovSpace_dist_eq]
      simp only [y0, η, WithLp.toLp_fst, WithLp.toLp_snd]
      rw [show (WithLp.toLp 2 ![3, 4] : Z) = (η 0).fst from rfl, norm_sub_rev, hnorm_sub]
      norm_num
    · refine (Metric.le_infDist ⟨y0, hy0_mem⟩).mpr fun y hy ↦ ?_
      rw [mem_contextAggEvent_iff] at hy
      rw [aggCovSpace_dist_eq, hy.1, norm_sub_rev, hnorm_sub]
      linarith [abs_nonneg ((η 0).snd - y.snd)]
  have hmt : opfCovAggMinTransportBudget l2WitnessGrid zStar f η 1 = 5 := by
    rw [opfCovAggMinTransportBudget_eq_formula one_pos zero_lt_one le_rfl hphys,
      ChanceConstrained.minTransportBudgetFormula_one, Fin.sum_univ_one, hinf]
    norm_num
  have hdual_feas : IsOPFCovObjectiveDualFeasible l2WitnessGrid l2WitnessDispatch zStar f η
      1 (-3) 0 (fun _ ↦ 2) (fun _ _ ↦ 3) (fun _ _ ↦ 1) (fun _ _ ↦ 2) := by
    rw [isOPFCovObjectiveDualFeasible_iff]
    have hlo : -∑ m : Fin 1, f m = -1 := by norm_num [f, Fin.sum_univ_one]
    have hhi : ∑ m : Fin 1, (l2WitnessGrid.windCap m - f m) = 1 := by
      norm_num [f, l2WitnessGrid_windCap, Fin.sum_univ_one]
    have hω0 : (η 0).snd = 0 := rfl
    dsimp only; rw [hlo, hhi]
    refine ⟨zero_le_one, fun _ ↦ le_rfl, fun i ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_,
      fun i _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun i _ _ ↦ ?_⟩
    · rw [Fin.eq_zero i, hnorm_sub]; norm_num
    · rw [Fin.eq_zero i, hω0] at hi; norm_num at hi
    · rw [Fin.eq_zero i, hω0] at hi; norm_num at hi
    · rw [Fin.eq_zero i, hω0]; norm_num
    · norm_num [l2WitnessGrid_blockSlope, l2WitnessGrid_blockIntercept, l2WitnessDispatch_g,
        l2WitnessDispatch_beta]
    · norm_num [l2WitnessGrid_blockSlope, l2WitnessGrid_blockIntercept, l2WitnessDispatch_g,
        l2WitnessDispatch_beta]
    · rw [Fin.eq_zero i, hω0]
      norm_num [l2WitnessGrid_blockSlope, l2WitnessGrid_blockIntercept, l2WitnessDispatch_g,
        l2WitnessDispatch_beta]
  have hdual_obj : opfObjectiveDualObj l2WitnessGrid l2WitnessDispatch 1 1 6 1 (-3) 0 = 3 := by
    rw [opfObjectiveDualObj_def]
    norm_num [dotProduct, Fin.sum_univ_one, l2WitnessGrid_costDown, l2WitnessGrid_costUp,
      l2WitnessDispatch_rDown, l2WitnessDispatch_rUp]
  have hmin : opfCovAggMinTransportBudget l2WitnessGrid zStar f η 1 ≤ 6 := by rw [hmt]; norm_num
  have hduality := opfCovAggWorstCaseExpectedCost_eq_sInf_dual
    one_pos zero_lt_one le_rfl hphys l2WitnessDispatch zStar f η hmin
  let yLo : AggCovSpace Z := WithLp.toLp 1 (zStar, (-1 : ℝ))
  have hyLo_mem : yLo ∈ S_agg := by
    rw [mem_contextAggEvent_iff, aggErrorInterval_def]
    exact ⟨rfl, by norm_num [yLo, f, l2WitnessGrid_windCap, Fin.sum_univ_one]⟩
  have hP_lo_mem : Measure.dirac yLo ∈
      opfCovAggAmbiguitySet l2WitnessGrid zStar f η 1 6 := by
    rw [mem_opfCovAggAmbiguitySet_iff]
    have hB_emp_mem := ChanceConstrained.empiricalFiniteMeasure_mem_empiricalTrimmingSet
      one_pos zero_lt_one le_rfl η
    have hB_emp_eq : (TauCeti.Probability.empiricalFiniteMeasure η : Measure (AggCovSpace Z)) =
        Measure.dirac (η 0) := by
      rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure, Fintype.card_fin,
        Fin.sum_univ_one]
      simp
    refine ⟨by norm_num, inferInstance, ?_, _, hB_emp_mem, ?_⟩
    · rw [Measure.dirac_apply' _ (isClosed_contextAggEvent _ _ _).measurableSet.compl,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hyLo_mem)]
    · rw [hB_emp_eq, TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist,
        aggCovSpace_dist_eq]
      simp only [yLo, η, WithLp.toLp_fst, WithLp.toLp_snd]
      rw [show (WithLp.toLp 2 ![3, 4] : Z) = (η 0).fst from rfl, norm_sub_rev, hnorm_sub]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hval_yLo : aggOpCostFun l2WitnessGrid l2WitnessDispatch yLo.snd = 3 := by
    rw [aggOpCostFun_def]; dsimp only [yLo]
    have hgen : genBlockCost l2WitnessGrid 0
        (l2WitnessDispatch.g 0 - l2WitnessDispatch.beta 0 * (-1 : ℝ)) = 3 := by
      refine le_antisymm ?_ ?_
      · rw [genBlockCost_le_iff _ _ _ _ (by norm_num [l2WitnessGrid_numBlocks])]
        intro s
        norm_num [l2WitnessGrid_blockSlope, l2WitnessGrid_blockIntercept, l2WitnessDispatch_g,
          l2WitnessDispatch_beta]
      · exact (by norm_num [l2WitnessGrid_blockSlope, l2WitnessGrid_blockIntercept,
          l2WitnessDispatch_g, l2WitnessDispatch_beta] :
          (3 : ℝ) ≤ l2WitnessGrid.blockSlope 0 ⟨0, by norm_num [l2WitnessGrid_numBlocks]⟩ *
            (l2WitnessDispatch.g 0 - l2WitnessDispatch.beta 0 * (-1 : ℝ)) +
            l2WitnessGrid.blockIntercept 0 ⟨0, by norm_num [l2WitnessGrid_numBlocks]⟩).trans
          (block_le_genBlockCost _ _ _ ⟨0, by norm_num [l2WitnessGrid_numBlocks]⟩)
    rw [totalGenCost_def, Fin.sum_univ_one, WithLp.toLp_snd, hgen]
    norm_num [dotProduct, Fin.sum_univ_one, l2WitnessGrid_costDown, l2WitnessGrid_costUp,
      l2WitnessDispatch_rDown, l2WitnessDispatch_rUp]
  have hprim_ge :
      3 ≤ opfCovAggWorstCaseExpectedCost l2WitnessGrid l2WitnessDispatch zStar f η 1 6 := by
    have hcont := continuous_aggCovSpaceOpCost (Z := Z) l2WitnessGrid l2WitnessDispatch
    have hdirac : ∫ y, aggOpCostFun l2WitnessGrid l2WitnessDispatch y.snd ∂Measure.dirac yLo =
        3 := by
      rw [integral_dirac' _ yLo hcont.measurable.stronglyMeasurable]; exact hval_yLo
    have hdirac' : ∫ y, (totalGenCost l2WitnessGrid
        (fun j ↦ l2WitnessDispatch.g j - l2WitnessDispatch.beta j * y.snd) +
        dotProduct l2WitnessGrid.costDown l2WitnessDispatch.rDown +
        dotProduct l2WitnessGrid.costUp l2WitnessDispatch.rUp) ∂Measure.dirac yLo = 3 := by
      simpa only [aggOpCostFun_def] using hdirac
    exact hdirac'.symm.le.trans (integral_le_opfCovAggWorstCaseExpectedCost hP_lo_mem)
  have hprim_le :
      opfCovAggWorstCaseExpectedCost l2WitnessGrid l2WitnessDispatch zStar f η 1 6 ≤ 3 := by
    rw [hduality, ← hdual_obj]
    refine csInf_le ⟨3, ?_⟩ ⟨1, -3, 0, fun _ ↦ 2, fun _ _ ↦ 3, fun _ _ ↦ 1, fun _ _ ↦ 2,
      hdual_feas, rfl⟩
    rintro _ ⟨lam', θ', muBar', t', tLo', tHi', tHat', hfeas', rfl⟩
    rw [isOPFCovObjectiveDualFeasible_iff] at hfeas'
    obtain ⟨_, _, hti, _, _, hmid, htLo, _, _⟩ := hfeas'
    have hω0 : (η 0).snd = 0 := rfl
    have h1 := hti 0
    have h2 := (hmid 0 ⟨by dsimp only; rw [hω0]; norm_num [f, Fin.sum_univ_one],
      by dsimp only; rw [hω0]; norm_num [f, l2WitnessGrid_windCap, Fin.sum_univ_one]⟩).2.1
    have h3 := htLo 0 0 ⟨0, by norm_num [l2WitnessGrid_numBlocks]⟩
    norm_num [f, l2WitnessDispatch_g, l2WitnessDispatch_beta, l2WitnessGrid_blockSlope,
      l2WitnessGrid_blockIntercept, Fin.sum_univ_one] at h1 h2 h3
    rw [hnorm_sub] at h1
    rw [hω0] at h2
    rw [opfObjectiveDualObj_def]
    norm_num [dotProduct, Fin.sum_univ_one, l2WitnessGrid_costDown, l2WitnessGrid_costUp,
      l2WitnessDispatch_rDown, l2WitnessDispatch_rUp]
    linarith
  have hprim : opfCovAggWorstCaseExpectedCost l2WitnessGrid l2WitnessDispatch zStar f η 1 6 = 3 :=
    le_antisymm hprim_le hprim_ge
  exact ⟨hphys, hdet, hnorm_fst, hmt, hdual_feas, hdual_obj, hprim, hduality.symm.trans hprim⟩

end GeneralNormProposition2

end Papers.arxiv_2109_07896.DCOPF
