module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adrián Esteban-Pérez and Juan M. Morales, "Distributionally Robust Optimal Power Flow with
Contextual Information", arXiv:2109.07896v3 (2021), https://arxiv.org/abs/2109.07896.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Optimization.ChanceConstrained.TrimmingAggregate
public import PaperLib.Optimization.ChanceConstrained.TrimmingUnivariate
public import Papers.arxiv_2109_07896.ObjectiveCovariate
public import Papers.arxiv_2109_07896.Trimmings

/-!
# Exact LP Reformulation and Pushforward Analysis of the Worst-Case Expected OPF Cost

Formalization of Section 4 of Adrián Esteban-Pérez and Juan M. Morales,
*Distributionally Robust Optimal Power Flow with Contextual Information* (`arXiv:2109.07896v3`),
all inside `namespace Papers.arxiv_2109_07896.DCOPF`:

1. **Aggregate feature-error space and contextual ambiguity set**: `AggSpace`, `opfAggMap`,
   `opfAggSample`, `opfAggMinTransportBudget`, `opfAggAmbiguitySet`, and
   `opfAggWorstCaseExpectedCost` (specializing the general-norm covariate definitions
   `AggCovSpace`, `opfCovAggMinTransportBudget`, `opfCovAggAmbiguitySet`, and
   `opfCovAggWorstCaseExpectedCost` from `ObjectiveCovariate` to `Z = PiLp 1 (fun _ : W ↦ ℝ)`).
2. **Univariate piecewise-linear cost structure and continuous LP reduction (Proposition 2)**:
   `PiLp 1` DC-OPF specializations `IsOPFObjectiveDualFeasible`,
   `isOPFObjectiveDualFeasible_iff_cov`, `isOPFObjectiveDualFeasible_iff_univariate`,
   `exists_isGreatest_opfAggWorstCaseExpectedCost_and_isLeast_dual`,
   `opfAggWorstCaseExpectedCost_eq_sInf_dual`, and
   `opfAggWorstCaseExpectedCost_eq_sInf_dual_of_opfMinTransportBudget_le` (derived from the
   arbitrary-norm covariate theorems `opfCovAggWorstCaseExpectedCost_eq_sInf_dual` and
   `exists_isGreatest_opfCovAggWorstCaseExpectedCost_and_isLeast_dual` in `ObjectiveCovariate`).
3. **Aggregate pushforward comparison, boundary alignment, and counterexample**:
   `map_opfAggMap_mem_opfAggAmbiguitySet`, `opfAggMinTransportBudget_le`,
   `opfWorstCaseExpectedCost_le_opfAggWorstCaseExpectedCost`, exact equality under boundary
   alignment (`opfAggMinTransportBudget_eq_of_aligned`, `opfAggAmbiguitySet_eq_map_of_aligned`,
   `opfWorstCaseExpectedCost_eq_opfAggWorstCaseExpectedCost_of_aligned`) and under
   `[Subsingleton W]`, plus the physical 2-wind-plant `PowerGrid` counterexample
   `opfWorstCaseExpectedCost_strict_lt_agg_counterexample`.
4. **Three-bus LP-reduction witness**: boundary alignment, aggregate minimum transportation budget,
   exact worst-case expected cost `1115`, and an explicit optimal dual LP witness on
   `sampleThreeBusGrid`.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2109_07896.DCOPF`:

- `AggSpace`, `aggSpace_norm_eq`, `aggSpace_norm_sub_eq`, `aggSpace_dist_eq`, `opfAggMap`,
  `opfAggSample`, `opfAggMinTransportBudget`, `opfAggMinTransportBudget_eq_formula`,
  `exists_optimal_opfAggMinTransportBudget`, `opfAggAmbiguitySet`, `mem_opfAggAmbiguitySet_iff`,
  `opfAggAmbiguitySet_nonempty_iff`, `convex_opfAggAmbiguitySet`,
  `isCompact_opfAggAmbiguitySet_probabilityMeasure`, `opfAggWorstCaseExpectedCost`,
  `bddAbove_opfAggWorstCaseExpectedCost`, `exists_optimal_opfAggWorstCaseExpectedCost`,
  `opfAggWorstCaseExpectedCost_le_of_forall`.
- `IsOPFObjectiveDualFeasible`, `isOPFObjectiveDualFeasible_iff_cov`,
  `isOPFObjectiveDualFeasible_iff_univariate`,
  `exists_isGreatest_opfAggWorstCaseExpectedCost_and_isLeast_dual`,
  `opfAggWorstCaseExpectedCost_eq_sInf_dual`,
  `opfAggWorstCaseExpectedCost_eq_sInf_dual_of_opfMinTransportBudget_le`.
- `map_opfAggMap_mem_opfAggAmbiguitySet`, `opfAggMinTransportBudget_le`,
  `opfWorstCaseExpectedCost_le_opfAggWorstCaseExpectedCost`,
  `opfAggMinTransportBudget_eq_of_aligned`, `opfAggAmbiguitySet_eq_map_of_aligned`,
  `opfWorstCaseExpectedCost_eq_opfAggWorstCaseExpectedCost_of_aligned`,
  `opfWorstCaseExpectedCost_eq_opfAggWorstCaseExpectedCost_of_subsingleton`,
  `opfWorstCaseExpectedCost_eq_sInf_dual_of_aligned`, `counterexampleGrid`,
  `counterexampleForecast`, `counterexampleDispatch`, `counterexampleSample`,
  `opfWorstCaseExpectedCost_strict_lt_agg_counterexample`.
- `threeBusTrainSample_aligned`, `opfAggMinTransportBudget_threeBus_witness`,
  `opfAggWorstCaseExpectedCost_threeBus_witness`, `isOPFObjectiveDualFeasible_threeBus_witness`,
  `opfObjectiveDualObj_threeBus_witness`, `isLeast_opfObjectiveDualObj_threeBus_witness`.

## Source correspondence

Corresponds to `arxiv_new.tex`:

- Section 4: `opfCostSlope`,
  `opfCostIntercept`, `totalGenCost_affine_eq_sumMaxAffine`, `totalGenCost_affine_eq_sum_sup'`,
  `dispatchOpCost_eq_sumMaxAffine`.
- Section 4: `AggSpace`,
  `opfAggMap`, `opfAggSample`, `opfAggMinTransportBudget`, `opfAggAmbiguitySet`,
  `opfAggWorstCaseExpectedCost`, `map_opfAggMap_mem_opfAggAmbiguitySet`,
  `opfAggMinTransportBudget_le`, `opfWorstCaseExpectedCost_le_opfAggWorstCaseExpectedCost`,
  `opfAggMinTransportBudget_eq_of_aligned`, `opfAggAmbiguitySet_eq_map_of_aligned`,
  `opfWorstCaseExpectedCost_eq_opfAggWorstCaseExpectedCost_of_aligned`,
  `opfWorstCaseExpectedCost_strict_lt_agg_counterexample`.
- Section 4 (Proposition 2, `arxiv_new.tex:605-631`):
  `IsOPFCovObjectiveDualFeasible`, `opfCovAggWorstCaseExpectedCost_eq_sInf_dual`,
  `exists_isGreatest_opfCovAggWorstCaseExpectedCost_and_isLeast_dual`,
  `opfCovAggWorstCaseExpectedCost_l2_witness` (in `ObjectiveCovariate`),
  and the `\ell_1` DC-OPF specialization `IsOPFObjectiveDualFeasible`, `opfObjectiveDualObj`,
  `isOPFObjectiveDualFeasible_iff_univariate`,
  `exists_isGreatest_opfAggWorstCaseExpectedCost_and_isLeast_dual`,
  `opfAggWorstCaseExpectedCost_eq_sInf_dual`,
  `opfAggWorstCaseExpectedCost_eq_sInf_dual_of_opfMinTransportBudget_le`.

## Formalization Notes

In Section 4 (`arxiv_new.tex:591-601`, Eq. (19) and Eq. (20)), the narrative states that
replacing the joint vector ambiguity set `\widehat{\mathcal{U}}_N(\alpha, \rho)` with the
univariate aggregate ambiguity set `\widehat{\mathcal{U}}_N^{\Omega}(\alpha, \rho)` under
`\boldsymbol{\omega} \mapsto \sum_{m \in \mathcal{W}} \omega_m` yields an equivalent inner
supremum for Eq. (9) (`arxiv_new.tex:338`). Because coordinate summation is `1`-Lipschitz in
`\ell_1`, pushing any `Q \in \widehat{\mathcal{U}}_N(\alpha, \rho)` forward along `opfAggMap`
always produces a measure in `\widehat{\mathcal{U}}_N^{\Omega}(\alpha, \rho)`
(`map_opfAggMap_mem_opfAggAmbiguitySet`), so the aggregate formulation has a smaller or equal
minimum transportation budget (`opfAggMinTransportBudget_le`) and provides a valid conservative
upper bound (`opfWorstCaseExpectedCost_le_opfAggWorstCaseExpectedCost`). However, when
`|\mathcal{W}| \ge 2` and a historical forecast-error sample violates opposite plant-level
conditional bounds relative to the current forecast `\widehat{\omega}_{i,m} < -f_m` on one wind
plant and `\widehat{\omega}_{i,m'} > \overline{C}_{m'} - f_{m'}` on another, opposite violations
cancel in `\widehat{\Omega}_i = \sum_m \widehat{\omega}_{i,m}`. As proved on a physical
2-wind-plant network in `opfWorstCaseExpectedCost_strict_lt_agg_counterexample`, this cancellation
strictly lowers the minimum transportation budget (`4 < 8`), makes
`\widehat{\mathcal{U}}_N^{\Omega}` nonempty at `ρ = 7` where `\widehat{\mathcal{U}}_N` is empty,
and creates a strict worst-case expected-cost gap (`7 < 13`) at `ρ = 8 = opfMinTransportBudget`.
Exact equality holds whenever `[Subsingleton W]`
(`opfWorstCaseExpectedCost_eq_opfAggWorstCaseExpectedCost_of_subsingleton`) or every sample
satisfies boundary alignment (`opfWorstCaseExpectedCost_eq_opfAggWorstCaseExpectedCost_of_aligned`).
Proposition 2 is formalized both in full generality over any normed covariate space `(Z, ‖·‖)` with
product norm `‖(z, Ω)‖ = ‖z‖ + |Ω|` (`opfCovAggWorstCaseExpectedCost_eq_sInf_dual`) and in the
`\ell_1` wind-forecast specialization (`opfAggWorstCaseExpectedCost_eq_sInf_dual`).
-/

public section

namespace Papers.arxiv_2109_07896.DCOPF

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

/-! ### 1. Aggregate feature-error space, ambiguity set, and worst-case expected cost -/

section AggregateAmbiguity

/-- Aggregate feature-error space `\mathbb{R}^{|\mathcal{W}|} \times \mathbb{R}` equipped with
the product `\ell_1`-norm `‖(z, Ω)‖ = ‖z‖_1 + |Ω|`. -/
abbrev AggSpace (W : Type*) :=
  WithLp 1 (PiLp 1 (fun _ : W ↦ ℝ) × ℝ)

variable {W : Type*} [Fintype W]

/-- Exact `\ell_1`-norm expansion on `AggSpace W`: `‖y‖ = ∑ m, |y.fst m| + |y.snd|`. -/
theorem aggSpace_norm_eq (y : AggSpace W) : ‖y‖ = ∑ m, |y.fst m| + |y.snd| := by
  rw [WithLp.prod_norm_eq_add (by simp)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, PiLp.norm_eq_of_L1,
    Real.norm_eq_abs]

/-- Coordinatewise `\ell_1`-norm identity for differences on `AggSpace W`. -/
theorem aggSpace_norm_sub_eq (x y : AggSpace W) :
    ‖x - y‖ = ∑ m, |x.fst m - y.fst m| + |x.snd - y.snd| := by
  simpa only [WithLp.sub_fst, WithLp.sub_snd, PiLp.sub_apply] using aggSpace_norm_eq (x - y)

/-- Coordinatewise `\ell_1`-distance identity on `AggSpace W`. -/
theorem aggSpace_dist_eq (x y : AggSpace W) :
    dist x y = ∑ m, |x.fst m - y.fst m| + |x.snd - y.snd| := by
  rw [dist_eq_norm, aggSpace_norm_sub_eq]

/-- Linear feature-preserving wind-error aggregation map `(z, ω) ↦ (z, ∑ m, ω m)` from
`JointSpace W` to `AggSpace W`. -/
@[expose] def opfAggMap (p : JointSpace W) : AggSpace W := ChanceConstrained.aggCoordMap p

/-- Definitional unfolding of `opfAggMap`. -/
theorem opfAggMap_def : (opfAggMap : JointSpace W → AggSpace W) = ChanceConstrained.aggCoordMap :=
  rfl
@[simp, grind =] theorem opfAggMap_apply (p : JointSpace W) :
    opfAggMap p = WithLp.toLp 1 (p.fst, aggWindError (WithLp.ofLp p.snd)) := by
  rw [opfAggMap_def, ChanceConstrained.aggCoordMap_apply, aggWindError_def]
@[continuity, fun_prop] theorem continuous_opfAggMap : Continuous (opfAggMap (W := W)) :=
  ChanceConstrained.continuous_aggCoordMap
@[fun_prop] theorem measurable_opfAggMap : Measurable (opfAggMap (W := W)) :=
  ChanceConstrained.measurable_aggCoordMap

/-- `opfAggMap` is `1`-Lipschitz with respect to the product `\ell_1` metrics. -/
theorem lipschitzWith_opfAggMap : LipschitzWith 1 (opfAggMap (W := W)) :=
  ChanceConstrained.lipschitzWith_aggCoordMap

/-- Aggregated historical training sample `i ↦ (ẑ_i, Ω̂_i)` obtained by applying `opfAggMap`
pointwise to `ξ : Fin N → JointSpace W`. -/
@[expose] def opfAggSample {N : ℕ} (ξ : Fin N → JointSpace W) : Fin N → AggSpace W :=
  opfAggMap ∘ ξ

/-- Definitional unfolding of `opfAggSample`. -/
theorem opfAggSample_def {N : ℕ} (ξ : Fin N → JointSpace W) : opfAggSample ξ = opfAggMap ∘ ξ := rfl
@[simp, grind =] theorem opfAggSample_apply {N : ℕ} (ξ : Fin N → JointSpace W) (i : Fin N) :
    opfAggSample ξ i = opfAggMap (ξ i) := rfl

/-- Minimum transportation budget required to transport an empirical `(1 - α)`-trimming of the
aggregated sample `opfAggSample ξ` onto `contextAggEvent zStar f grid.windCap`. -/
@[expose] noncomputable def opfAggMinTransportBudget {B L G : Type*} {N : ℕ}
    (grid : PowerGrid B L G W) (zStar f : PiLp 1 (fun _ : W ↦ ℝ))
    (ξ : Fin N → JointSpace W) (α : ℝ) : ℝ :=
  ChanceConstrained.minTransportBudget α (opfAggSample ξ)
    (contextAggEvent zStar (WithLp.ofLp f) grid.windCap)

/-- Definitional unfolding of `opfAggMinTransportBudget`. -/
theorem opfAggMinTransportBudget_def {B L G : Type*} {N : ℕ}
    (grid : PowerGrid B L G W) (zStar f : PiLp 1 (fun _ : W ↦ ℝ))
    (ξ : Fin N → JointSpace W) (α : ℝ) :
    opfAggMinTransportBudget grid zStar f ξ α =
      ChanceConstrained.minTransportBudget α (opfAggSample ξ)
        (contextAggEvent zStar (WithLp.ofLp f) grid.windCap) := rfl

/-- Nonnegativity of `opfAggMinTransportBudget`. -/
theorem opfAggMinTransportBudget_nonneg {B L G : Type*} {N : ℕ}
    (grid : PowerGrid B L G W) (zStar f : PiLp 1 (fun _ : W ↦ ℝ))
    (ξ : Fin N → JointSpace W) (α : ℝ) :
    0 ≤ opfAggMinTransportBudget grid zStar f ξ α :=
  ChanceConstrained.minTransportBudget_nonneg α (opfAggSample ξ)
    (contextAggEvent zStar (WithLp.ofLp f) grid.windCap)

/-- Closed-form evaluation of `opfAggMinTransportBudget` via the sorted-distance greedy
formula `ChanceConstrained.minTransportBudgetFormula` for `0 < N`, `0 < α ≤ 1`, and a physical
grid. -/
theorem opfAggMinTransportBudget_eq_formula {B L G : Type*} {N : ℕ}
    (hN : 0 < N) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) :
    opfAggMinTransportBudget grid zStar f ξ α =
      ChanceConstrained.minTransportBudgetFormula α (opfAggSample ξ)
        (contextAggEvent zStar (WithLp.ofLp f) grid.windCap) :=
  ChanceConstrained.minTransportBudget_eq_formula hN hα0 hα1 (opfAggSample ξ)
    (nonempty_contextAggEvent zStar hgrid.windCap_nonneg)
    (isClosed_contextAggEvent zStar (WithLp.ofLp f) grid.windCap).measurableSet

/-- Attainment of `opfAggMinTransportBudget` for `0 < N`, `0 < α ≤ 1`, and a physical grid. -/
theorem exists_optimal_opfAggMinTransportBudget {B L G : Type*} {N : ℕ}
    (hN : 0 < N) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) :
    ∃ B ∈ ChanceConstrained.empiricalTrimmingSet α (opfAggSample ξ), ∃ P : Measure (AggSpace W),
      IsProbabilityMeasure P ∧ P (contextAggEvent zStar (WithLp.ofLp f) grid.windCap)ᶜ = 0 ∧
        TauCeti.wassersteinEDist 1 B P ≤
          ENNReal.ofReal (opfAggMinTransportBudget grid zStar f ξ α) :=
  ChanceConstrained.exists_optimal_minTransportBudget hN hα0 hα1 (opfAggSample ξ)
    (nonempty_contextAggEvent zStar hgrid.windCap_nonneg)
    (isClosed_contextAggEvent zStar (WithLp.ofLp f) grid.windCap)

/-- Univariate aggregate trimmings-based 1-Wasserstein ambiguity set
`\widehat{\mathcal{U}}_N^{\Omega}(α, ρ)` of probability measures supported on
`contextAggEvent zStar f grid.windCap` within `1`-Wasserstein distance `ρ` of some
`(1 - α)`-trimming of `opfAggSample ξ` (empty for `ρ < 0`). -/
@[expose] noncomputable def opfAggAmbiguitySet {B L G : Type*} {N : ℕ}
    (grid : PowerGrid B L G W) (zStar f : PiLp 1 (fun _ : W ↦ ℝ))
    (ξ : Fin N → JointSpace W) (α ρ : ℝ) : Set (Measure (AggSpace W)) :=
  ChanceConstrained.trimmingsWassersteinBall α
    (contextAggEvent zStar (WithLp.ofLp f) grid.windCap) (opfAggSample ξ) ρ

/-- Definitional unfolding of `opfAggAmbiguitySet`. -/
theorem opfAggAmbiguitySet_def {B L G : Type*} {N : ℕ}
    (grid : PowerGrid B L G W) (zStar f : PiLp 1 (fun _ : W ↦ ℝ))
    (ξ : Fin N → JointSpace W) (α ρ : ℝ) :
    opfAggAmbiguitySet grid zStar f ξ α ρ =
      ChanceConstrained.trimmingsWassersteinBall α
        (contextAggEvent zStar (WithLp.ofLp f) grid.windCap) (opfAggSample ξ) ρ := rfl

/-- Membership characterization for `opfAggAmbiguitySet`. -/
@[grind =] theorem mem_opfAggAmbiguitySet_iff {B L G : Type*} {N : ℕ}
    {grid : PowerGrid B L G W} {zStar f : PiLp 1 (fun _ : W ↦ ℝ)}
    {ξ : Fin N → JointSpace W} {α ρ : ℝ} {P : Measure (AggSpace W)} :
    P ∈ opfAggAmbiguitySet grid zStar f ξ α ρ ↔
      0 ≤ ρ ∧ IsProbabilityMeasure P ∧
        P (contextAggEvent zStar (WithLp.ofLp f) grid.windCap)ᶜ = 0 ∧
        ∃ B ∈ ChanceConstrained.empiricalTrimmingSet α (opfAggSample ξ),
          TauCeti.wassersteinEDist 1 B P ≤ ENNReal.ofReal ρ :=
  ChanceConstrained.mem_trimmingsWassersteinBall_iff

/-- Every measure belonging to `opfAggAmbiguitySet` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_opfAggAmbiguitySet {B L G : Type*} {N : ℕ}
    {grid : PowerGrid B L G W} {zStar f : PiLp 1 (fun _ : W ↦ ℝ)}
    {ξ : Fin N → JointSpace W} {α ρ : ℝ} {P : Measure (AggSpace W)}
    (hP : P ∈ opfAggAmbiguitySet grid zStar f ξ α ρ) : IsProbabilityMeasure P := hP.2.1

/-- Monotonicity of `opfAggAmbiguitySet` in the transportation budget `ρ`. -/
theorem opfAggAmbiguitySet_mono_radius {B L G : Type*} {N : ℕ}
    (grid : PowerGrid B L G W) (zStar f : PiLp 1 (fun _ : W ↦ ℝ))
    (ξ : Fin N → JointSpace W) (α : ℝ) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    opfAggAmbiguitySet grid zStar f ξ α ρ₁ ⊆ opfAggAmbiguitySet grid zStar f ξ α ρ₂ :=
  ChanceConstrained.trimmingsWassersteinBall_mono_radius α
    (contextAggEvent zStar (WithLp.ofLp f) grid.windCap) (opfAggSample ξ) hρ

/-- Antitonicity of `opfAggAmbiguitySet` in the trimming level `α` for `0 < α₁ ≤ α₂`. -/
theorem opfAggAmbiguitySet_antitone_alpha {B L G : Type*} {N : ℕ}
    (grid : PowerGrid B L G W) (zStar f : PiLp 1 (fun _ : W ↦ ℝ))
    (ξ : Fin N → JointSpace W) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) (ρ : ℝ) :
    opfAggAmbiguitySet grid zStar f ξ α₂ ρ ⊆ opfAggAmbiguitySet grid zStar f ξ α₁ ρ :=
  ChanceConstrained.trimmingsWassersteinBall_antitone_alpha hα₁ hα
    (contextAggEvent zStar (WithLp.ofLp f) grid.windCap) (opfAggSample ξ) ρ

/-- Nonemptiness characterization of `opfAggAmbiguitySet` for `0 < N`, `0 < α ≤ 1`, and a
physical grid: it is nonempty iff the transportation budget `ρ` meets
`opfAggMinTransportBudget`. -/
theorem opfAggAmbiguitySet_nonempty_iff {B L G : Type*} {N : ℕ}
    (hN : 0 < N) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (ρ : ℝ) :
    (opfAggAmbiguitySet grid zStar f ξ α ρ).Nonempty ↔
      opfAggMinTransportBudget grid zStar f ξ α ≤ ρ :=
  ChanceConstrained.trimmingsWassersteinBall_nonempty_iff hN hα0 hα1
    (nonempty_contextAggEvent zStar hgrid.windCap_nonneg)
    (isClosed_contextAggEvent zStar (WithLp.ofLp f) grid.windCap) (opfAggSample ξ) ρ

/-- Closure of `opfAggAmbiguitySet` under convex combinations for `t ∈ [0, 1]`. -/
theorem convex_opfAggAmbiguitySet {B L G : Type*} {N : ℕ}
    (grid : PowerGrid B L G W) (zStar f : PiLp 1 (fun _ : W ↦ ℝ))
    (ξ : Fin N → JointSpace W) (α ρ : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {P₁ P₂ : Measure (AggSpace W)}
    (hP₁ : P₁ ∈ opfAggAmbiguitySet grid zStar f ξ α ρ)
    (hP₂ : P₂ ∈ opfAggAmbiguitySet grid zStar f ξ α ρ) :
    ENNReal.ofReal t • P₁ + ENNReal.ofReal (1 - t) • P₂ ∈
      opfAggAmbiguitySet grid zStar f ξ α ρ :=
  ChanceConstrained.convex_trimmingsWassersteinBall α
    (contextAggEvent zStar (WithLp.ofLp f) grid.windCap) (opfAggSample ξ) ρ ht hP₁ hP₂

/-- Weak compactness of `opfAggAmbiguitySet` inside `ProbabilityMeasure (AggSpace W)`. -/
theorem isCompact_opfAggAmbiguitySet_probabilityMeasure {B L G : Type*} {N : ℕ}
    (grid : PowerGrid B L G W) (zStar f : PiLp 1 (fun _ : W ↦ ℝ))
    (ξ : Fin N → JointSpace W) (α ρ : ℝ) :
    IsCompact {P : ProbabilityMeasure (AggSpace W) |
      (P : Measure (AggSpace W)) ∈ opfAggAmbiguitySet grid zStar f ξ α ρ} :=
  ChanceConstrained.isCompact_trimmingsWassersteinBall_probabilityMeasure α
    (isCompact_contextAggEvent zStar (WithLp.ofLp f) grid.windCap) (opfAggSample ξ) ρ

end AggregateAmbiguity

section AggregateWorstCaseCost

private lemma continuous_aggSpaceOpCost {B L G W : Type*} [Fintype G]
    (grid : PowerGrid B L G W) (x : DispatchDecision G) :
    Continuous (fun y : AggSpace W ↦ aggOpCostFun grid x y.snd) :=
  (continuous_aggOpCostFun grid x).comp (WithLp.continuous_snd 1 (PiLp 1 (fun _ : W ↦ ℝ)) ℝ)

variable {B L G W : Type*} [Fintype G] [Fintype W]

/-- Worst-case expected total operational cost over `opfAggAmbiguitySet`:
`\sup_{P \in \widehat{\mathcal{U}}_N^{\Omega}(α, ρ)} \mathbb{E}_P[C(g - β Ω) + ⟨c^D, r^D⟩ +
⟨c^U, r^U⟩]`. -/
@[expose] noncomputable def opfAggWorstCaseExpectedCost {N : ℕ}
    (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α ρ : ℝ) : ℝ :=
  sSup ((fun P : Measure (AggSpace W) ↦
    ∫ y, (totalGenCost grid (fun j ↦ x.g j - x.beta j * y.snd) +
      dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp) ∂P) ''
        opfAggAmbiguitySet grid zStar f ξ α ρ)

/-- Definitional unfolding of `opfAggWorstCaseExpectedCost`. -/
theorem opfAggWorstCaseExpectedCost_def {N : ℕ}
    (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α ρ : ℝ) :
    opfAggWorstCaseExpectedCost grid x zStar f ξ α ρ =
      sSup ((fun P : Measure (AggSpace W) ↦
        ∫ y, (totalGenCost grid (fun j ↦ x.g j - x.beta j * y.snd) +
          dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp) ∂P) ''
            opfAggAmbiguitySet grid zStar f ξ α ρ) := rfl

private lemma exists_aggOpCost_bounds {N : ℕ} {grid : PowerGrid B L G W}
    (x : DispatchDecision G) {zStar f : PiLp 1 (fun _ : W ↦ ℝ)}
    {ξ : Fin N → JointSpace W} {α ρ : ℝ} {P₀ : Measure (AggSpace W)}
    (hP₀ : P₀ ∈ opfAggAmbiguitySet grid zStar f ξ α ρ) :
    ∃ ym yM : AggSpace W, ym ∈ contextAggEvent zStar (WithLp.ofLp f) grid.windCap ∧
      ∀ y ∈ contextAggEvent zStar (WithLp.ofLp f) grid.windCap,
        aggOpCostFun grid x ym.snd ≤ aggOpCostFun grid x y.snd ∧
          aggOpCostFun grid x y.snd ≤ aggOpCostFun grid x yM.snd := by
  let S := contextAggEvent zStar (WithLp.ofLp f) grid.windCap
  have hSne : S.Nonempty := by
    rw [mem_opfAggAmbiguitySet_iff] at hP₀; have hP₀_prob : IsProbabilityMeasure P₀ := hP₀.2.1
    by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne; dsimp only [S] at hne
    exact zero_ne_one (hP₀.2.2.1.symm.trans
      (by rw [hne, Set.compl_empty]; exact hP₀_prob.measure_univ))
  have hSc := isCompact_contextAggEvent zStar (WithLp.ofLp f) grid.windCap
  obtain ⟨yM, _, hyM⟩ := hSc.exists_isMaxOn hSne (continuous_aggSpaceOpCost grid x).continuousOn
  obtain ⟨ym, hymS, hym⟩ := hSc.exists_isMinOn hSne (continuous_aggSpaceOpCost grid x).continuousOn
  exact ⟨ym, yM, hymS, fun y hy ↦ ⟨hym hy, hyM hy⟩⟩

/-- Every `P ∈ opfAggAmbiguitySet` integrates the aggregate operational cost finitely. -/
theorem integrable_aggOpCost_of_mem_opfAggAmbiguitySet {N : ℕ} {grid : PowerGrid B L G W}
    (x : DispatchDecision G) {zStar f : PiLp 1 (fun _ : W ↦ ℝ)}
    {ξ : Fin N → JointSpace W} {α ρ : ℝ} {P : Measure (AggSpace W)}
    (hP : P ∈ opfAggAmbiguitySet grid zStar f ξ α ρ) :
    Integrable (fun y : AggSpace W ↦
      totalGenCost grid (fun j ↦ x.g j - x.beta j * y.snd) +
        dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp) P := by
  have _ := isProbabilityMeasure_of_mem_opfAggAmbiguitySet hP
  obtain ⟨ym, yM, _, hbounds⟩ := exists_aggOpCost_bounds x hP
  rw [mem_opfAggAmbiguitySet_iff] at hP
  refine Integrable.of_bound (continuous_aggSpaceOpCost grid x).aestronglyMeasurable
    (max |aggOpCostFun grid x ym.snd| |aggOpCostFun grid x yM.snd|) ?_
  filter_upwards [mem_ae_iff.mpr hP.2.2.1] with y hy
  change ‖aggOpCostFun grid x y.snd‖ ≤ _
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hbounds y hy).1, neg_abs_le (aggOpCostFun grid x ym.snd),
      le_max_left |aggOpCostFun grid x ym.snd| |aggOpCostFun grid x yM.snd|],
    (hbounds y hy).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

/-- Boundedness from above of the expected-cost image set defining
`opfAggWorstCaseExpectedCost`. -/
theorem bddAbove_opfAggWorstCaseExpectedCost {N : ℕ}
    (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α ρ : ℝ) :
    BddAbove ((fun P : Measure (AggSpace W) ↦
      ∫ y, (totalGenCost grid (fun j ↦ x.g j - x.beta j * y.snd) +
        dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp) ∂P) ''
          opfAggAmbiguitySet grid zStar f ξ α ρ) := by
  by_cases hne : (opfAggAmbiguitySet grid zStar f ξ α ρ).Nonempty
  · obtain ⟨P₀, hP₀⟩ := hne
    obtain ⟨_, yM, _, hbounds⟩ := exists_aggOpCost_bounds x hP₀
    refine ⟨aggOpCostFun grid x yM.snd, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    have _ := isProbabilityMeasure_of_mem_opfAggAmbiguitySet hP
    have hPint := integrable_aggOpCost_of_mem_opfAggAmbiguitySet x hP
    rw [mem_opfAggAmbiguitySet_iff] at hP
    have hae : ∀ᵐ y ∂P, aggOpCostFun grid x y.snd ≤ aggOpCostFun grid x yM.snd := by
      filter_upwards [mem_ae_iff.mpr hP.2.2.1] with y hy; exact (hbounds y hy).2
    simpa using integral_mono_ae hPint (integrable_const _) hae
  · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [hne]

/-- Every `P ∈ opfAggAmbiguitySet` has expected operational cost at most
`opfAggWorstCaseExpectedCost`. -/
theorem integral_le_opfAggWorstCaseExpectedCost {N : ℕ} {grid : PowerGrid B L G W}
    {x : DispatchDecision G} {zStar f : PiLp 1 (fun _ : W ↦ ℝ)}
    {ξ : Fin N → JointSpace W} {α ρ : ℝ} {P : Measure (AggSpace W)}
    (hP : P ∈ opfAggAmbiguitySet grid zStar f ξ α ρ) :
    ∫ y, (totalGenCost grid (fun j ↦ x.g j - x.beta j * y.snd) +
      dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp) ∂P ≤
        opfAggWorstCaseExpectedCost grid x zStar f ξ α ρ :=
  le_csSup (bddAbove_opfAggWorstCaseExpectedCost grid x zStar f ξ α ρ) ⟨P, hP, rfl⟩

/-- Uniform upper-bound characterization of `opfAggWorstCaseExpectedCost` when nonempty. -/
theorem opfAggWorstCaseExpectedCost_le_of_forall {N : ℕ} {grid : PowerGrid B L G W}
    {x : DispatchDecision G} {zStar f : PiLp 1 (fun _ : W ↦ ℝ)}
    {ξ : Fin N → JointSpace W} {α ρ c : ℝ}
    (hne : (opfAggAmbiguitySet grid zStar f ξ α ρ).Nonempty)
    (hc : ∀ P ∈ opfAggAmbiguitySet grid zStar f ξ α ρ,
      ∫ y, (totalGenCost grid (fun j ↦ x.g j - x.beta j * y.snd) +
        dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp) ∂P ≤ c) :
    opfAggWorstCaseExpectedCost grid x zStar f ξ α ρ ≤ c := by
  refine csSup_le (hne.image _) ?_; rintro _ ⟨P, hP, rfl⟩; exact hc P hP

/-- Monotonicity of `opfAggWorstCaseExpectedCost` in `ρ` when the smaller set is nonempty. -/
theorem opfAggWorstCaseExpectedCost_mono_radius_of_nonempty {N : ℕ}
    (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α : ℝ) {ρ₁ ρ₂ : ℝ}
    (hne : (opfAggAmbiguitySet grid zStar f ξ α ρ₁).Nonempty) (hρ : ρ₁ ≤ ρ₂) :
    opfAggWorstCaseExpectedCost grid x zStar f ξ α ρ₁ ≤
      opfAggWorstCaseExpectedCost grid x zStar f ξ α ρ₂ :=
  csSup_le_csSup (bddAbove_opfAggWorstCaseExpectedCost grid x zStar f ξ α ρ₂) (hne.image _)
    (Set.image_mono (opfAggAmbiguitySet_mono_radius grid zStar f ξ α hρ))

/-- Monotonicity of `opfAggWorstCaseExpectedCost` in `ρ` above `opfAggMinTransportBudget`. -/
theorem opfAggWorstCaseExpectedCost_mono_radius {N : ℕ}
    (hN : 0 < N) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) {ρ₁ ρ₂ : ℝ}
    (hmin : opfAggMinTransportBudget grid zStar f ξ α ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) :
    opfAggWorstCaseExpectedCost grid x zStar f ξ α ρ₁ ≤
      opfAggWorstCaseExpectedCost grid x zStar f ξ α ρ₂ :=
  opfAggWorstCaseExpectedCost_mono_radius_of_nonempty grid x zStar f ξ α
    ((opfAggAmbiguitySet_nonempty_iff hN hα0 hα1 hgrid zStar f ξ ρ₁).mpr hmin) hρ

/-- **Attainment of the aggregate worst-case expected operational cost**: whenever
`opfAggAmbiguitySet` is nonempty, there exists `P ∈ opfAggAmbiguitySet` realizing
`opfAggWorstCaseExpectedCost`. -/
theorem exists_optimal_opfAggWorstCaseExpectedCost {N : ℕ}
    (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α ρ : ℝ)
    (hne : (opfAggAmbiguitySet grid zStar f ξ α ρ).Nonempty) :
    ∃ P ∈ opfAggAmbiguitySet grid zStar f ξ α ρ,
      ∫ y, (totalGenCost grid (fun j ↦ x.g j - x.beta j * y.snd) +
        dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp) ∂P =
          opfAggWorstCaseExpectedCost grid x zStar f ξ α ρ := by
  obtain ⟨P₀, hP₀⟩ := hne
  let φ : AggSpace W → ℝ := fun y ↦ aggOpCostFun grid x y.snd
  obtain ⟨ym, yM, hymS, hbounds⟩ := exists_aggOpCost_bounds x hP₀
  have hymM : φ ym ≤ φ yM := (hbounds ym hymS).1.trans (hbounds ym hymS).2
  let C : ℝ := max |φ ym| |φ yM|
  let ψFun : AggSpace W → ℝ := fun y ↦ max (φ ym) (min (φ yM) (φ y))
  have hmem : ∀ y, φ ym ≤ ψFun y ∧ ψFun y ≤ φ yM := fun _ ↦
    ⟨le_max_left _ _, max_le hymM (min_le_left _ _)⟩
  let ψ : BoundedContinuousFunction (AggSpace W) ℝ := BoundedContinuousFunction.mkOfBound
    ⟨ψFun, continuous_const.max (continuous_const.min (continuous_aggSpaceOpCost grid x))⟩ (2 * C)
    fun y₁ y₂ ↦ by
      change dist (ψFun y₁) (ψFun y₂) ≤ 2 * C
      rw [Real.dist_eq, abs_le]
      have hlo : -C ≤ φ ym := by linarith [neg_abs_le (φ ym), le_max_left |φ ym| |φ yM|]
      have hhi : φ yM ≤ C := (le_abs_self (φ yM)).trans (le_max_right |φ ym| |φ yM|)
      exact ⟨by linarith [(hmem y₁).1, (hmem y₂).2], by linarith [(hmem y₁).2, (hmem y₂).1]⟩
  have hint_eq : ∀ P ∈ opfAggAmbiguitySet grid zStar f ξ α ρ, ∫ y, φ y ∂P = ∫ y, ψ y ∂P :=
    fun P hP ↦ by
      rw [mem_opfAggAmbiguitySet_iff] at hP; refine integral_congr_ae ?_
      filter_upwards [mem_ae_iff.mpr hP.2.2.1] with y hy
      change φ y = max (φ ym) (min (φ yM) (φ y))
      rw [min_eq_right (hbounds y hy).2, max_eq_right (hbounds y hy).1]
  let Kpm : Set (ProbabilityMeasure (AggSpace W)) :=
    {Q : ProbabilityMeasure (AggSpace W) |
      (Q : Measure (AggSpace W)) ∈ opfAggAmbiguitySet grid zStar f ξ α ρ}
  have hP₀_prob := isProbabilityMeasure_of_mem_opfAggAmbiguitySet hP₀
  obtain ⟨Pmax, hPmax_mem, hPmax_max⟩ :=
    (isCompact_opfAggAmbiguitySet_probabilityMeasure grid zStar f ξ α ρ).exists_isMaxOn
      ⟨⟨P₀, hP₀_prob⟩, hP₀⟩
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction ψ).continuousOn
  refine ⟨(Pmax : Measure (AggSpace W)), hPmax_mem,
    le_antisymm (integral_le_opfAggWorstCaseExpectedCost hPmax_mem) ?_⟩
  refine opfAggWorstCaseExpectedCost_le_of_forall ⟨P₀, hP₀⟩ fun P hP ↦ ?_
  have hP_prob := isProbabilityMeasure_of_mem_opfAggAmbiguitySet hP
  change ∫ y, φ y ∂P ≤ ∫ y, φ y ∂(Pmax : Measure (AggSpace W))
  rw [hint_eq P hP, hint_eq _ hPmax_mem]
  exact hPmax_max (show (⟨P, hP_prob⟩ : ProbabilityMeasure (AggSpace W)) ∈ Kpm from hP)

end AggregateWorstCaseCost

/-! ### 2. Continuous LP reduction (Proposition 2) in the `\ell_1` wind-forecast specialization -/

section ObjectiveLPReduction

/-- Feasibility predicate for the continuous linear program dualizing the univariate aggregate
worst-case expected OPF cost in the `\ell_1` wind-forecast covariate specialization, partitioning
`i : Fin N` by `ωAgg i < Ω_lo`, `Ω_lo ≤ ωAgg i ∧ ωAgg i ≤ Ω_hi`, and `Ω_hi < ωAgg i`. -/
@[expose] def IsOPFObjectiveDualFeasible {B L G W : Type*} [Fintype G] [Fintype W] {N : ℕ}
    (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W)
    (lam θ : ℝ) (muBar t : Fin N → ℝ) (tLo tHi tHat : Fin N → G → ℝ) : Prop :=
  let Ω_lo := -∑ m, WithLp.ofLp f m; let Ω_hi := ∑ m, (grid.windCap m - WithLp.ofLp f m)
  let ωAgg : Fin N → ℝ := fun i ↦ aggWindError (WithLp.ofLp (ξ i).snd)
  0 ≤ lam ∧ (∀ i, 0 ≤ muBar i) ∧ (∀ i, t i ≤ muBar i + θ + lam * ‖zStar - (ξ i).fst‖) ∧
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

/-- Definitional unfolding of `IsOPFObjectiveDualFeasible`. -/
theorem isOPFObjectiveDualFeasible_def {B L G W : Type*} [Fintype G] [Fintype W] {N : ℕ}
    (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W)
    (lam θ : ℝ) (muBar t : Fin N → ℝ) (tLo tHi tHat : Fin N → G → ℝ) :
    IsOPFObjectiveDualFeasible grid x zStar f ξ lam θ muBar t tLo tHi tHat =
      (let Ω_lo := -∑ m, WithLp.ofLp f m; let Ω_hi := ∑ m, (grid.windCap m - WithLp.ofLp f m)
       let ωAgg : Fin N → ℝ := fun i ↦ aggWindError (WithLp.ofLp (ξ i).snd)
       0 ≤ lam ∧ (∀ i, 0 ≤ muBar i) ∧ (∀ i, t i ≤ muBar i + θ + lam * ‖zStar - (ξ i).fst‖) ∧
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

@[grind =] theorem isOPFObjectiveDualFeasible_iff {B L G W : Type*} [Fintype G] [Fintype W]
    {N : ℕ} {grid : PowerGrid B L G W} {x : DispatchDecision G}
    {zStar f : PiLp 1 (fun _ : W ↦ ℝ)} {ξ : Fin N → JointSpace W}
    {lam θ : ℝ} {muBar t : Fin N → ℝ} {tLo tHi tHat : Fin N → G → ℝ} :
    IsOPFObjectiveDualFeasible grid x zStar f ξ lam θ muBar t tLo tHi tHat ↔
      let Ω_lo := -∑ m, WithLp.ofLp f m; let Ω_hi := ∑ m, (grid.windCap m - WithLp.ofLp f m)
      let ωAgg : Fin N → ℝ := fun i ↦ aggWindError (WithLp.ofLp (ξ i).snd)
      0 ≤ lam ∧ (∀ i, 0 ≤ muBar i) ∧ (∀ i, t i ≤ muBar i + θ + lam * ‖zStar - (ξ i).fst‖) ∧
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

/-- Exact identification of `IsOPFObjectiveDualFeasible` as the `Z = PiLp 1 (fun _ : W ↦ ℝ)` and
`η = opfAggSample ξ` specialization of `IsOPFCovObjectiveDualFeasible`. -/
theorem isOPFObjectiveDualFeasible_iff_cov {B L G W : Type*} [Fintype G] [Fintype W] {N : ℕ}
    (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W)
    (lam θ : ℝ) (muBar t : Fin N → ℝ) (tLo tHi tHat : Fin N → G → ℝ) :
    IsOPFObjectiveDualFeasible grid x zStar f ξ lam θ muBar t tLo tHi tHat ↔
      IsOPFCovObjectiveDualFeasible grid x zStar (WithLp.ofLp f) (opfAggSample ξ)
        lam θ muBar t tLo tHi tHat := by
  rw [isOPFObjectiveDualFeasible_iff (grid := grid) (x := x),
    isOPFCovObjectiveDualFeasible_iff (grid := grid) (x := x)]
  have hfst : ∀ i, (opfAggSample ξ i).fst = (ξ i).fst := fun i ↦ by
    simp [opfAggSample_apply, opfAggMap_apply]
  have hsnd : ∀ i, (opfAggSample ξ i).snd = aggWindError (WithLp.ofLp (ξ i).snd) := fun i ↦ by
    simp [opfAggSample_apply, opfAggMap_apply]
  simp_rw [hfst, hsnd]

/-- Exact equivalence between `IsOPFObjectiveDualFeasible` and
`ChanceConstrained.IsTrimmingsUnivariateDualFeasible` instantiated with `opfCostSlope` and
`opfCostIntercept`. -/
theorem isOPFObjectiveDualFeasible_iff_univariate {B L G W : Type*} [Fintype G] [Fintype W]
    {N : ℕ} (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W)
    (lam θ : ℝ) (muBar t : Fin N → ℝ) (tLo tHi tHat : Fin N → G → ℝ) :
    IsOPFObjectiveDualFeasible grid x zStar f ξ lam θ muBar t tLo tHi tHat ↔
      ChanceConstrained.IsTrimmingsUnivariateDualFeasible
        zStar (-∑ m, WithLp.ofLp f m) (∑ m, (grid.windCap m - WithLp.ofLp f m))
        (opfAggSample ξ) grid.numBlocks (opfCostSlope grid x) (opfCostIntercept grid x)
        lam θ muBar t tLo tHi tHat := by
  rw [isOPFObjectiveDualFeasible_iff_cov grid x,
    isOPFCovObjectiveDualFeasible_iff_univariate grid x]

/-- **Simultaneous attainment and strong continuous LP duality for the aggregate OPF objective**
(the `Z = PiLp 1 (fun _ : W ↦ ℝ)`, `η = opfAggSample ξ` specialization of
`exists_isGreatest_opfCovAggWorstCaseExpectedCost_and_isLeast_dual`): for `0 < N`, `0 < α ≤ 1`,
a physical grid `grid`, and `opfAggMinTransportBudget ≤ ρ`, there exist an optimal distribution
`PStar ∈ opfAggAmbiguitySet` attaining `opfAggWorstCaseExpectedCost` and an optimal dual solution
attaining the infimum of `opfObjectiveDualObj`, with equal objective values. -/
theorem exists_isGreatest_opfAggWorstCaseExpectedCost_and_isLeast_dual
    {B L G W : Type*} [Fintype G] [Fintype W] {N : ℕ} (hN : 0 < N)
    {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W)
    (hρ : opfAggMinTransportBudget grid zStar f ξ α ≤ ρ) :
    ∃ (PStar : Measure (AggSpace W)) (lam θ : ℝ) (muBar t : Fin N → ℝ)
      (tLo tHi tHat : Fin N → G → ℝ),
      PStar ∈ opfAggAmbiguitySet grid zStar f ξ α ρ ∧
      IsOPFObjectiveDualFeasible grid x zStar f ξ lam θ muBar t tLo tHi tHat ∧
      IsGreatest ((fun P : Measure (AggSpace W) ↦
        ∫ y, (totalGenCost grid (fun j ↦ x.g j - x.beta j * y.snd) +
          dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp) ∂P) ''
            opfAggAmbiguitySet grid zStar f ξ α ρ)
        (∫ y, (totalGenCost grid (fun j ↦ x.g j - x.beta j * y.snd) +
          dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp) ∂PStar) ∧
      IsLeast {val : ℝ | ∃ (lam' θ' : ℝ) (muBar' t' : Fin N → ℝ)
        (tLo' tHi' tHat' : Fin N → G → ℝ),
          IsOPFObjectiveDualFeasible grid x zStar f ξ lam' θ' muBar' t' tLo' tHi' tHat' ∧
          val = opfObjectiveDualObj grid x N α ρ lam' θ' muBar'}
        (opfObjectiveDualObj grid x N α ρ lam θ muBar) ∧
      ∫ y, (totalGenCost grid (fun j ↦ x.g j - x.beta j * y.snd) +
        dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp) ∂PStar =
          opfObjectiveDualObj grid x N α ρ lam θ muBar := by
  obtain ⟨PStar, lam, θ, muBar, t, tLo, tHi, tHat, hPStar, hdual, hMax, hMin, hEq⟩ :=
    exists_isGreatest_opfCovAggWorstCaseExpectedCost_and_isLeast_dual
      hN hα0 hα1 hgrid x zStar (WithLp.ofLp f) (opfAggSample ξ) hρ
  have hdual' :=
    (isOPFObjectiveDualFeasible_iff_cov grid x zStar f ξ lam θ muBar t tLo tHi tHat).mpr hdual
  refine ⟨PStar, lam, θ, muBar, t, tLo, tHi, tHat, hPStar, hdual', hMax, ?_, hEq⟩
  have hset : {val : ℝ | ∃ (lam' θ' : ℝ) (muBar' t' : Fin N → ℝ)
        (tLo' tHi' tHat' : Fin N → G → ℝ),
          IsOPFObjectiveDualFeasible grid x zStar f ξ lam' θ' muBar' t' tLo' tHi' tHat' ∧
          val = opfObjectiveDualObj grid x N α ρ lam' θ' muBar'} =
      {val : ℝ | ∃ (lam' θ' : ℝ) (muBar' t' : Fin N → ℝ) (tLo' tHi' tHat' : Fin N → G → ℝ),
        IsOPFCovObjectiveDualFeasible grid x zStar (WithLp.ofLp f) (opfAggSample ξ)
          lam' θ' muBar' t' tLo' tHi' tHat' ∧
        val = opfObjectiveDualObj grid x N α ρ lam' θ' muBar'} := by
    ext val; simp_rw [isOPFObjectiveDualFeasible_iff_cov]
  rwa [hset]

/-- **Exact continuous LP reformulation of the aggregate worst-case expected OPF cost** (the
`Z = PiLp 1 (fun _ : W ↦ ℝ)` specialization of `opfCovAggWorstCaseExpectedCost_eq_sInf_dual`):
for `0 < N`, `0 < α ≤ 1`, a physical grid `grid`, and `opfAggMinTransportBudget ≤ ρ`,
`opfAggWorstCaseExpectedCost` equals the infimum of `opfObjectiveDualObj` over all
feasible dual variables. -/
theorem opfAggWorstCaseExpectedCost_eq_sInf_dual
    {B L G W : Type*} [Fintype G] [Fintype W] {N : ℕ} (hN : 0 < N)
    {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W)
    (hρ : opfAggMinTransportBudget grid zStar f ξ α ≤ ρ) :
    opfAggWorstCaseExpectedCost grid x zStar f ξ α ρ =
      sInf {val : ℝ | ∃ (lam θ : ℝ) (muBar t : Fin N → ℝ) (tLo tHi tHat : Fin N → G → ℝ),
        IsOPFObjectiveDualFeasible grid x zStar f ξ lam θ muBar t tLo tHi tHat ∧
        val = opfObjectiveDualObj grid x N α ρ lam θ muBar} := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hMax, hMin, hEq⟩ :=
    exists_isGreatest_opfAggWorstCaseExpectedCost_and_isLeast_dual
      hN hα0 hα1 hgrid x zStar f ξ hρ
  rw [opfAggWorstCaseExpectedCost_def, hMax.csSup_eq, hMin.csInf_eq, hEq]

end ObjectiveLPReduction

/-! ### 3. Aggregate comparison, boundary alignment, and physical `PowerGrid` counterexample -/

section AggregateComparison

private lemma contextEvent_eq_vecBox {W : Type*} (zStar f : PiLp 1 (fun _ : W ↦ ℝ))
    (windCap : W → ℝ) :
    contextEvent (WithLp.ofLp zStar) (WithLp.ofLp f) windCap =
      {x : JointSpace W | x.fst = zStar ∧
        WithLp.ofLp x.snd ∈ Set.univ.pi fun m ↦
          Set.Icc (-WithLp.ofLp f m) (windCap m - WithLp.ofLp f m)} := by
  ext p
  simp only [mem_contextEvent_iff, mem_condWindSupport_iff, Set.mem_ofPred_eq,
    Set.mem_univ_pi, Set.mem_Icc, WithLp.toLp_ofLp]

private lemma contextAggEvent_eq_sumBox {W : Type*} [Fintype W]
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (windCap : W → ℝ) :
    contextAggEvent zStar (WithLp.ofLp f) windCap =
      {y : AggSpace W | y.fst = zStar ∧
        y.snd ∈ Set.Icc (∑ m, -WithLp.ofLp f m) (∑ m, (windCap m - WithLp.ofLp f m))} := by
  ext y; rw [mem_contextAggEvent_iff, aggErrorInterval_def, Finset.sum_neg_distrib]; rfl

/-- **Aggregate pushforward inclusion**: pushing any distribution `Q ∈ opfAmbiguitySet` forward
along `opfAggMap` produces a distribution in `opfAggAmbiguitySet`. -/
theorem map_opfAggMap_mem_opfAggAmbiguitySet {B L G W : Type*} [Fintype W] {N : ℕ}
    {grid : PowerGrid B L G W} {zStar f : PiLp 1 (fun _ : W ↦ ℝ)}
    {ξ : Fin N → JointSpace W} {α ρ : ℝ} {Q : Measure (JointSpace W)}
    (hQ : Q ∈ opfAmbiguitySet grid zStar f ξ α ρ) :
    Q.map opfAggMap ∈ opfAggAmbiguitySet grid zStar f ξ α ρ := by
  rw [opfAmbiguitySet_def, contextEvent_eq_vecBox] at hQ
  rw [opfAggAmbiguitySet_def, contextAggEvent_eq_sumBox, opfAggSample_def, opfAggMap_def]
  exact ChanceConstrained.map_aggCoordMap_mem_trimmingsWassersteinBall α zStar
    (fun m ↦ -WithLp.ofLp f m) (fun m ↦ grid.windCap m - WithLp.ofLp f m) ξ ρ hQ

/-- **Minimum transportation budget domination**: for `0 < N`, `0 < α ≤ 1`, and a physical grid,
the aggregate minimum transportation budget never exceeds the vector minimum transportation
budget. -/
theorem opfAggMinTransportBudget_le {B L G W : Type*} [Fintype W] {N : ℕ}
    (hN : 0 < N) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) :
    opfAggMinTransportBudget grid zStar f ξ α ≤ opfMinTransportBudget grid zStar f ξ α := by
  rw [opfAggMinTransportBudget_def, opfMinTransportBudget_def, contextAggEvent_eq_sumBox,
    contextEvent_eq_vecBox, opfAggSample_def, opfAggMap_def]
  exact ChanceConstrained.minTransportBudget_aggCoordMap_le hN hα0 hα1 zStar
    (fun m ↦ by linarith [hgrid.windCap_nonneg m]) ξ

/-- **Exact continuous LP reformulation under the vector transportation budget threshold**:
since `opfAggMinTransportBudget ≤ opfMinTransportBudget`, the continuous LP reduction holds
whenever `opfMinTransportBudget ≤ ρ`. -/
theorem opfAggWorstCaseExpectedCost_eq_sInf_dual_of_opfMinTransportBudget_le
    {B L G W : Type*} [Fintype G] [Fintype W] {N : ℕ} (hN : 0 < N)
    {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W)
    (hρ : opfMinTransportBudget grid zStar f ξ α ≤ ρ) :
    opfAggWorstCaseExpectedCost grid x zStar f ξ α ρ =
      sInf {val : ℝ | ∃ (lam θ : ℝ) (muBar t : Fin N → ℝ) (tLo tHi tHat : Fin N → G → ℝ),
        IsOPFObjectiveDualFeasible grid x zStar f ξ lam θ muBar t tLo tHi tHat ∧
        val = opfObjectiveDualObj grid x N α ρ lam θ muBar} :=
  opfAggWorstCaseExpectedCost_eq_sInf_dual hN hα0 hα1 hgrid x zStar f ξ
    ((opfAggMinTransportBudget_le hN hα0 hα1 hgrid zStar f ξ).trans hρ)

/-- **Conservative worst-case expected cost inequality**: whenever `opfAmbiguitySet` is
nonempty, `opfWorstCaseExpectedCost` is bounded above by
`opfAggWorstCaseExpectedCost`. -/
theorem opfWorstCaseExpectedCost_le_opfAggWorstCaseExpectedCost
    {B L G W : Type*} [Fintype G] [Fintype W] {N : ℕ}
    (grid : PowerGrid B L G W) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α ρ : ℝ)
    (hne : (opfAmbiguitySet grid zStar f ξ α ρ).Nonempty) :
    opfWorstCaseExpectedCost grid x zStar f ξ α ρ ≤
      opfAggWorstCaseExpectedCost grid x zStar f ξ α ρ := by
  refine opfWorstCaseExpectedCost_le_of_forall hne fun Q hQ ↦ ?_
  have hQ_map := map_opfAggMap_mem_opfAggAmbiguitySet hQ
  have hsm : AEStronglyMeasurable (fun y : AggSpace W ↦ aggOpCostFun grid x y.snd)
      (Q.map opfAggMap) := (continuous_aggSpaceOpCost grid x).aestronglyMeasurable
  have heq : ∫ p, dispatchOpCost grid x (WithLp.ofLp p.snd) ∂Q =
      ∫ y, aggOpCostFun grid x y.snd ∂(Q.map opfAggMap) := by
    rw [integral_map measurable_opfAggMap.aemeasurable hsm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [opfAggMap_apply, WithLp.toLp_snd, dispatchOpCost_eq_affine]; rfl
  rw [heq]; exact integral_le_opfAggWorstCaseExpectedCost hQ_map

private lemma aligned_iff_box {W : Type*} (f windCap : W → ℝ) (ω : PiLp 1 (fun _ : W ↦ ℝ)) :
    (ω ∈ condWindSupport f windCap ∨
      (∀ m, ω m ≤ -f m) ∨ (∀ m, windCap m - f m ≤ ω m)) ↔
    ((WithLp.ofLp ω ∈ Set.univ.pi fun m ↦ Set.Icc (-f m) (windCap m - f m)) ∨
      (∀ m, ω m ≤ -f m) ∨ (∀ m, windCap m - f m ≤ ω m)) := by
  simp only [mem_condWindSupport_iff, Set.mem_univ_pi, Set.mem_Icc]

/-- **Boundary-alignment minimum transportation budget equality**: on a physical grid, if every
historical sample `ξ i` either lies inside `condWindSupport` or violates all plant bounds in the
same direction, then `opfAggMinTransportBudget = opfMinTransportBudget`. -/
theorem opfAggMinTransportBudget_eq_of_aligned {B L G W : Type*} [Fintype W] {N : ℕ}
    {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α : ℝ)
    (halign : ∀ i, (ξ i).snd ∈ condWindSupport (WithLp.ofLp f) grid.windCap ∨
      (∀ m, (ξ i).snd m ≤ -WithLp.ofLp f m) ∨
      (∀ m, grid.windCap m - WithLp.ofLp f m ≤ (ξ i).snd m)) :
    opfAggMinTransportBudget grid zStar f ξ α = opfMinTransportBudget grid zStar f ξ α := by
  rw [opfAggMinTransportBudget_def, opfMinTransportBudget_def, contextAggEvent_eq_sumBox,
    contextEvent_eq_vecBox, opfAggSample_def, opfAggMap_def]
  exact ChanceConstrained.minTransportBudget_aggCoordMap_eq_of_aligned α zStar
    (fun m ↦ by linarith [hgrid.windCap_nonneg m]) ξ
    (fun i ↦ (aligned_iff_box (WithLp.ofLp f) grid.windCap (ξ i).snd).mp (halign i))

/-- **Boundary-alignment pushforward surjectivity**: on a physical grid, under sample boundary
alignment, `opfAggAmbiguitySet` equals the pushforward image of `opfAmbiguitySet` under
`opfAggMap`. -/
theorem opfAggAmbiguitySet_eq_map_of_aligned {B L G W : Type*} [Fintype W] {N : ℕ}
    {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α ρ : ℝ)
    (halign : ∀ i, (ξ i).snd ∈ condWindSupport (WithLp.ofLp f) grid.windCap ∨
      (∀ m, (ξ i).snd m ≤ -WithLp.ofLp f m) ∨
      (∀ m, grid.windCap m - WithLp.ofLp f m ≤ (ξ i).snd m)) :
    opfAggAmbiguitySet grid zStar f ξ α ρ =
      (·.map opfAggMap) '' opfAmbiguitySet grid zStar f ξ α ρ := by
  rw [opfAggAmbiguitySet_def, opfAmbiguitySet_def, contextAggEvent_eq_sumBox,
    contextEvent_eq_vecBox, opfAggSample_def, opfAggMap_def]
  exact ChanceConstrained.trimmingsWassersteinBall_agg_eq_map_of_aligned α zStar
    (fun m ↦ by linarith [hgrid.windCap_nonneg m]) ξ ρ
    (fun i ↦ (aligned_iff_box (WithLp.ofLp f) grid.windCap (ξ i).snd).mp (halign i))

/-- **Boundary-alignment worst-case expected cost equality**: on a physical grid, when every
historical sample satisfies boundary alignment, the vector and aggregate worst-case expected OPF
costs coincide identically for every `α` and `ρ`. -/
theorem opfWorstCaseExpectedCost_eq_opfAggWorstCaseExpectedCost_of_aligned
    {B L G W : Type*} [Fintype G] [Fintype W] {N : ℕ}
    {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α ρ : ℝ)
    (halign : ∀ i, (ξ i).snd ∈ condWindSupport (WithLp.ofLp f) grid.windCap ∨
      (∀ m, (ξ i).snd m ≤ -WithLp.ofLp f m) ∨
      (∀ m, grid.windCap m - WithLp.ofLp f m ≤ (ξ i).snd m)) :
    opfWorstCaseExpectedCost grid x zStar f ξ α ρ =
      opfAggWorstCaseExpectedCost grid x zStar f ξ α ρ := by
  have heq := ChanceConstrained.sSup_integral_aggCoordMap_eq_of_aligned α zStar
    (l := fun m ↦ -WithLp.ofLp f m) (u := fun m ↦ grid.windCap m - WithLp.ofLp f m)
    (fun m ↦ by linarith [hgrid.windCap_nonneg m]) ξ ρ
    (fun i ↦ (aligned_iff_box (WithLp.ofLp f) grid.windCap (ξ i).snd).mp (halign i))
    (h := aggOpCostFun grid x) (continuous_aggOpCostFun grid x).measurable
  rw [opfWorstCaseExpectedCost_def, opfAggWorstCaseExpectedCost_def, opfAmbiguitySet_def,
    opfAggAmbiguitySet_def, contextEvent_eq_vecBox, contextAggEvent_eq_sumBox,
    opfAggSample_def, opfAggMap_def]
  have hlhs : (fun Q : Measure (JointSpace W) ↦
      ∫ p, dispatchOpCost grid x (WithLp.ofLp p.snd) ∂Q) =
      fun Q ↦ ∫ p, aggOpCostFun grid x (∑ m, p.snd m) ∂Q := by
    ext Q; refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [dispatchOpCost_eq_affine, aggWindError_def]; rfl
  rw [hlhs]; exact heq

/-- Under sample boundary alignment on a physical grid, the original vector worst-case expected
OPF cost equals the infimum of the continuous dual LP whenever `opfMinTransportBudget ≤ ρ`. -/
theorem opfWorstCaseExpectedCost_eq_sInf_dual_of_aligned
    {B L G W : Type*} [Fintype G] [Fintype W] {N : ℕ} (hN : 0 < N)
    {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W)
    (halign : ∀ i, (ξ i).snd ∈ condWindSupport (WithLp.ofLp f) grid.windCap ∨
      (∀ m, (ξ i).snd m ≤ -WithLp.ofLp f m) ∨
      (∀ m, grid.windCap m - WithLp.ofLp f m ≤ (ξ i).snd m))
    (hρ : opfMinTransportBudget grid zStar f ξ α ≤ ρ) :
    opfWorstCaseExpectedCost grid x zStar f ξ α ρ =
      sInf {val : ℝ | ∃ (lam θ : ℝ) (muBar t : Fin N → ℝ) (tLo tHi tHat : Fin N → G → ℝ),
        IsOPFObjectiveDualFeasible grid x zStar f ξ lam θ muBar t tLo tHi tHat ∧
        val = opfObjectiveDualObj grid x N α ρ lam θ muBar} := by
  rw [opfWorstCaseExpectedCost_eq_opfAggWorstCaseExpectedCost_of_aligned
    hgrid x zStar f ξ α ρ halign]
  exact opfAggWorstCaseExpectedCost_eq_sInf_dual_of_opfMinTransportBudget_le
    hN hα0 hα1 hgrid x zStar f ξ hρ

private lemma aligned_of_subsingleton {W : Type*} [Subsingleton W] (f windCap : W → ℝ)
    (ω : PiLp 1 (fun _ : W ↦ ℝ)) :
    ω ∈ condWindSupport f windCap ∨
      (∀ m, ω m ≤ -f m) ∨ (∀ m, windCap m - f m ≤ ω m) := by
  by_cases hne : Nonempty W
  · obtain ⟨m₀⟩ := hne
    rcases lt_or_ge (ω m₀) (-f m₀) with hlo | hlo
    · exact Or.inr (Or.inl fun m ↦ Subsingleton.elim m m₀ ▸ hlo.le)
    · rcases lt_or_ge (windCap m₀ - f m₀) (ω m₀) with hhi | hhi
      · exact Or.inr (Or.inr fun m ↦ Subsingleton.elim m m₀ ▸ hhi.le)
      · exact Or.inl fun m ↦ Subsingleton.elim m m₀ ▸ ⟨hlo, hhi⟩
  · rw [not_nonempty_iff] at hne
    exact Or.inl fun m ↦ IsEmpty.elim hne m

/-- When `[Subsingleton W]`, `opfAggMinTransportBudget = opfMinTransportBudget` on any physical
grid. -/
theorem opfAggMinTransportBudget_eq_of_subsingleton {B L G W : Type*} [Fintype W] [Subsingleton W]
    {N : ℕ} {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α : ℝ) :
    opfAggMinTransportBudget grid zStar f ξ α = opfMinTransportBudget grid zStar f ξ α :=
  opfAggMinTransportBudget_eq_of_aligned hgrid zStar f ξ α
    fun i ↦ aligned_of_subsingleton (WithLp.ofLp f) grid.windCap (ξ i).snd

/-- When `[Subsingleton W]`, `opfAggAmbiguitySet` equals the pushforward of `opfAmbiguitySet`
under `opfAggMap` on any physical grid. -/
theorem opfAggAmbiguitySet_eq_map_of_subsingleton {B L G W : Type*} [Fintype W] [Subsingleton W]
    {N : ℕ} {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α ρ : ℝ) :
    opfAggAmbiguitySet grid zStar f ξ α ρ =
      (·.map opfAggMap) '' opfAmbiguitySet grid zStar f ξ α ρ :=
  opfAggAmbiguitySet_eq_map_of_aligned hgrid zStar f ξ α ρ
    fun i ↦ aligned_of_subsingleton (WithLp.ofLp f) grid.windCap (ξ i).snd

/-- When `[Subsingleton W]`, the vector and aggregate worst-case expected OPF costs coincide
identically on any physical grid. -/
theorem opfWorstCaseExpectedCost_eq_opfAggWorstCaseExpectedCost_of_subsingleton
    {B L G W : Type*} [Fintype G] [Fintype W] [Subsingleton W] {N : ℕ}
    {grid : PowerGrid B L G W} (hgrid : IsPhysicalGrid grid) (x : DispatchDecision G)
    (zStar f : PiLp 1 (fun _ : W ↦ ℝ)) (ξ : Fin N → JointSpace W) (α ρ : ℝ) :
    opfWorstCaseExpectedCost grid x zStar f ξ α ρ =
      opfAggWorstCaseExpectedCost grid x zStar f ξ α ρ :=
  opfWorstCaseExpectedCost_eq_opfAggWorstCaseExpectedCost_of_aligned hgrid x zStar f ξ α ρ
    fun i ↦ aligned_of_subsingleton (WithLp.ofLp f) grid.windCap (ξ i).snd

/-- Concrete physical 1-bus, 1-line, 1-generator, 2-wind-plant `PowerGrid` for the aggregate
pushforward strict-gap counterexample, with installed wind capacities `![5, 5]`, load `10`, and
convex two-block generation cost `max(p, 2p - 9)`. -/
@[expose] noncomputable def counterexampleGrid : PowerGrid (Fin 1) (Fin 1) (Fin 1) (Fin 2) :=
  { load := fun _ ↦ 10, gMin := fun _ ↦ 0, gMax := fun _ ↦ 15, lineCap := fun _ ↦ 20
    ptdfGen := 0, ptdfWind := 0, ptdfBus := 0, windCap := ![5, 5]
    costDown := fun _ ↦ 1 / 8, costUp := fun _ ↦ 1 / 2, numBlocks := fun _ ↦ 2
    blockSlope := fun _ s ↦ if (s : ℕ) = 0 then 1 else 2
    blockIntercept := fun _ s ↦ if (s : ℕ) = 0 then 0 else -9, shedCost := fun _ ↦ 500 }

/-- Current wind forecast `f = ![1, 1]` [MW] within `[0, 5]²` for `counterexampleGrid`. -/
@[expose] noncomputable def counterexampleForecast : Fin 2 → ℝ := ![1, 1]

/-- Deterministically feasible dispatch `g = 8, β = 1, r^D = 8, r^U = 2` for
`counterexampleGrid` and `counterexampleForecast`. -/
@[expose] noncomputable def counterexampleDispatch : DispatchDecision (Fin 1) :=
  { g := fun _ ↦ 8, beta := fun _ ↦ 1, rDown := fun _ ↦ 8, rUp := fun _ ↦ 2 }

/-- Single-point historical training sample `(ẑ₀, ω̂₀) = (![4, 0], ![-4, 5])` where `ẑ₀ ∈ [0, 5]²`
and `ẑ₀ + ω̂₀ = ![0, 5] ∈ [0, 5]²` are physically valid past wind forecasts and errors, yet
`ω̂₀` violates opposite bounds of `[-1, 4]²` around `counterexampleForecast = ![1, 1]`. -/
@[expose] noncomputable def counterexampleSample : Fin 1 → JointSpace (Fin 2) :=
  fun _ ↦ WithLp.toLp 1 (WithLp.toLp 1 ![4, 0], WithLp.toLp 1 ![-4, 5])

private noncomputable def counterexampleVecTarget : JointSpace (Fin 2) :=
  WithLp.toLp 1 (WithLp.toLp 1 counterexampleForecast, WithLp.toLp 1 ![-1, 4])

private lemma counterexampleVecTarget_mem :
    counterexampleVecTarget ∈
      contextEvent counterexampleForecast counterexampleForecast counterexampleGrid.windCap := by
  rw [mem_contextEvent_iff, mem_condWindSupport_iff]
  refine ⟨rfl, fun m ↦ ?_⟩
  fin_cases m <;> norm_num [counterexampleVecTarget, counterexampleForecast, counterexampleGrid,
    PiLp.toLp_apply]

private lemma dist_counterexampleSample_eq_eight_add (p : JointSpace (Fin 2))
    (hp : p ∈ contextEvent counterexampleForecast counterexampleForecast
      counterexampleGrid.windCap) :
    dist (counterexampleSample 0) p = 8 + dist counterexampleVecTarget p := by
  rw [mem_contextEvent_iff, mem_condWindSupport_iff] at hp
  have hp0 := hp.2 0; have hp1 := hp.2 1
  norm_num [counterexampleForecast, counterexampleGrid] at hp0 hp1
  rw [jointSpace_dist_eq, jointSpace_dist_eq, hp.1]
  simp only [Fin.sum_univ_two, Fin.isValue, counterexampleSample, counterexampleVecTarget,
    counterexampleForecast, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, abs_zero, add_zero, zero_add]
  rw [abs_of_nonpos (show (-4 : ℝ) - p.snd 0 ≤ 0 by linarith [hp0.1]),
    abs_of_nonneg (show 0 ≤ (5 : ℝ) - p.snd 1 by linarith [hp1.2]),
    abs_of_nonpos (show (-1 : ℝ) - p.snd 0 ≤ 0 by linarith [hp0.1]),
    abs_of_nonneg (show 0 ≤ (4 : ℝ) - p.snd 1 by linarith [hp1.2])]
  norm_num; ring

private lemma counterexample_genBlockCost_eq (p : ℝ) :
    genBlockCost counterexampleGrid 0 p = max p (2 * p - 9) := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [genBlockCost_le_iff _ _ _ _ (by norm_num [counterexampleGrid])]
    rintro ⟨_ | _ | s, hs⟩
    · change 1 * p + 0 ≤ max p (2 * p - 9); linarith [le_max_left p (2 * p - 9)]
    · change 2 * p + (-9) ≤ max p (2 * p - 9); linarith [le_max_right p (2 * p - 9)]
    · dsimp [counterexampleGrid] at hs; omega
  · have h0 := block_le_genBlockCost counterexampleGrid 0 p ⟨0, by decide⟩
    change 1 * p + 0 ≤ genBlockCost counterexampleGrid 0 p at h0; linarith
  · have h1 := block_le_genBlockCost counterexampleGrid 0 p ⟨1, by decide⟩
    change 2 * p + (-9) ≤ genBlockCost counterexampleGrid 0 p at h1; linarith

/-- **Genuine `PowerGrid` counterexample to exactness of univariate ambiguity-set aggregation**:
on `counterexampleGrid` (`1` bus, `1` line, `1` generator, `2` wind plants) with forecast
`zStar = f = ![1, 1]`, deterministically feasible dispatch `counterexampleDispatch`, physically
valid historical observation `ẑ₀ = ![4, 0]`, `ω̂₀ = ![-4, 5]`, `N = 1`, and `α = 1`,
`opfAggMinTransportBudget = 4 < 8 = opfMinTransportBudget`, `opfAmbiguitySet = ∅` while
`opfAggAmbiguitySet` is nonempty at `ρ = 7`, and `opfWorstCaseExpectedCost = 7 < 13 =
opfAggWorstCaseExpectedCost` at `ρ = 8 = opfMinTransportBudget`. -/
theorem opfWorstCaseExpectedCost_strict_lt_agg_counterexample :
    let zStar : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 counterexampleForecast
    IsPhysicalGrid counterexampleGrid ∧
      IsDeterministicFeasible counterexampleGrid counterexampleForecast counterexampleDispatch ∧
      (∀ m, 0 ≤ counterexampleForecast m ∧
        counterexampleForecast m ≤ counterexampleGrid.windCap m) ∧
      (∀ m, 0 ≤ (counterexampleSample 0).fst m ∧
        (counterexampleSample 0).fst m ≤ counterexampleGrid.windCap m) ∧
      (counterexampleSample 0).snd ∈
        condWindSupport (WithLp.ofLp (counterexampleSample 0).fst) counterexampleGrid.windCap ∧
      opfAggMinTransportBudget counterexampleGrid zStar zStar counterexampleSample 1 = 4 ∧
      opfMinTransportBudget counterexampleGrid zStar zStar counterexampleSample 1 = 8 ∧
      opfAggMinTransportBudget counterexampleGrid zStar zStar counterexampleSample 1 <
        opfMinTransportBudget counterexampleGrid zStar zStar counterexampleSample 1 ∧
      opfAmbiguitySet counterexampleGrid zStar zStar counterexampleSample 1 7 = ∅ ∧
      (opfAggAmbiguitySet counterexampleGrid zStar zStar counterexampleSample 1 7).Nonempty ∧
      (opfAmbiguitySet counterexampleGrid zStar zStar counterexampleSample 1 8).Nonempty ∧
      opfWorstCaseExpectedCost counterexampleGrid counterexampleDispatch
        zStar zStar counterexampleSample 1 8 = 7 ∧
      opfAggWorstCaseExpectedCost counterexampleGrid counterexampleDispatch
        zStar zStar counterexampleSample 1 8 = 13 ∧
      opfWorstCaseExpectedCost counterexampleGrid counterexampleDispatch
        zStar zStar counterexampleSample 1 8 <
          opfAggWorstCaseExpectedCost counterexampleGrid counterexampleDispatch
            zStar zStar counterexampleSample 1 8 := by
  intro zStar
  have hphys : IsPhysicalGrid counterexampleGrid := by
    rw [isPhysicalGrid_iff]
    refine ⟨fun m ↦ by fin_cases m <;> norm_num [counterexampleGrid],
      fun j ↦ by fin_cases j; norm_num [counterexampleGrid],
      fun j ↦ by fin_cases j; norm_num [counterexampleGrid],
      fun l ↦ by fin_cases l; norm_num [counterexampleGrid],
      fun b ↦ by fin_cases b; norm_num [counterexampleGrid],
      fun j ↦ ⟨by fin_cases j; norm_num [counterexampleGrid],
        by fin_cases j; norm_num [counterexampleGrid]⟩⟩
  have hdet : IsDeterministicFeasible counterexampleGrid
      counterexampleForecast counterexampleDispatch := by
    rw [isDeterministicFeasible_iff]
    exact ⟨fun j ↦ by fin_cases j; norm_num [counterexampleGrid, counterexampleDispatch],
      fun j ↦ by fin_cases j; norm_num [counterexampleGrid, counterexampleDispatch],
      by norm_num [counterexampleGrid, counterexampleForecast, counterexampleDispatch,
        Fin.sum_univ_one, Fin.sum_univ_two],
      by norm_num [counterexampleDispatch, Fin.sum_univ_one],
      fun j ↦ by fin_cases j; norm_num [counterexampleDispatch]⟩
  have hf_valid : ∀ m, 0 ≤ counterexampleForecast m ∧
      counterexampleForecast m ≤ counterexampleGrid.windCap m := fun m ↦ by
    fin_cases m <;> norm_num [counterexampleForecast, counterexampleGrid]
  have hz_valid : ∀ m, 0 ≤ (counterexampleSample 0).fst m ∧
      (counterexampleSample 0).fst m ≤ counterexampleGrid.windCap m := fun m ↦ by
    fin_cases m <;> norm_num [counterexampleSample, counterexampleGrid, PiLp.toLp_apply]
  have hω_valid : (counterexampleSample 0).snd ∈
      condWindSupport (WithLp.ofLp (counterexampleSample 0).fst) counterexampleGrid.windCap := by
    rw [mem_condWindSupport_iff]
    intro m; fin_cases m <;> norm_num [counterexampleSample, counterexampleGrid, PiLp.toLp_apply]
  let S_agg := contextAggEvent zStar (WithLp.ofLp zStar) counterexampleGrid.windCap
  let yNear : AggSpace (Fin 2) := WithLp.toLp 1 (zStar, (1 : ℝ))
  have hyNear_mem : yNear ∈ S_agg := by
    rw [mem_contextAggEvent_iff, aggErrorInterval_def]
    exact ⟨rfl, by norm_num [yNear, zStar, counterexampleForecast, counterexampleGrid,
      Fin.sum_univ_two]⟩
  have hinf_agg : Metric.infDist (opfAggSample counterexampleSample 0) S_agg = 4 := by
    refine le_antisymm ?_ ?_
    · refine (Metric.infDist_le_dist_of_mem hyNear_mem).trans_eq ?_
      rw [aggSpace_dist_eq, Fin.sum_univ_two]
      simp only [opfAggSample_apply, opfAggMap_apply, aggWindError_def, Fin.sum_univ_two,
        counterexampleSample, yNear, zStar, counterexampleForecast, WithLp.toLp_fst,
        WithLp.toLp_snd, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · refine (Metric.le_infDist ⟨yNear, hyNear_mem⟩).mpr fun y hy ↦ ?_
      rw [mem_contextAggEvent_iff] at hy
      rw [aggSpace_dist_eq, hy.1, Fin.sum_univ_two]
      simp only [opfAggSample_apply, opfAggMap_apply, counterexampleSample, zStar,
        counterexampleForecast, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h4 : |(4 : ℝ) - 1| + |(0 : ℝ) - 1| = 4 := by norm_num
      linarith [h4, abs_nonneg (aggWindError ![-4, 5] - y.snd)]
  have hmt_agg : opfAggMinTransportBudget counterexampleGrid zStar zStar
      counterexampleSample 1 = 4 := by
    rw [opfAggMinTransportBudget_eq_formula one_pos zero_lt_one le_rfl hphys,
      ChanceConstrained.minTransportBudgetFormula_one, Fin.sum_univ_one, hinf_agg]; norm_num
  let S_vec := contextEvent (WithLp.ofLp zStar) (WithLp.ofLp zStar) counterexampleGrid.windCap
  have hinf_vec : Metric.infDist (counterexampleSample 0) S_vec = 8 :=
    le_antisymm ((Metric.infDist_le_dist_of_mem counterexampleVecTarget_mem).trans_eq
      (by rw [dist_counterexampleSample_eq_eight_add _ counterexampleVecTarget_mem, dist_self,
        add_zero]))
      ((Metric.le_infDist ⟨_, counterexampleVecTarget_mem⟩).mpr fun p hp ↦ by
        rw [dist_counterexampleSample_eq_eight_add p hp]
        linarith [dist_nonneg (x := counterexampleVecTarget) (y := p)])
  have hmt_vec : opfMinTransportBudget counterexampleGrid zStar zStar counterexampleSample 1 = 8 :=
    by rw [opfMinTransportBudget_eq_formula one_pos zero_lt_one le_rfl hphys,
      ChanceConstrained.minTransportBudgetFormula_one, Fin.sum_univ_one, hinf_vec]; norm_num
  have hempty_7 : opfAmbiguitySet counterexampleGrid zStar zStar counterexampleSample 1 7 = ∅ := by
    by_contra hne
    linarith [(opfAmbiguitySet_nonempty_iff one_pos zero_lt_one le_rfl hphys zStar zStar
      counterexampleSample 7).mp (Set.nonempty_iff_ne_empty.mpr hne), hmt_vec]
  have hne_agg_7 : (opfAggAmbiguitySet counterexampleGrid zStar zStar counterexampleSample 1
      7).Nonempty := by rw [opfAggAmbiguitySet_nonempty_iff one_pos zero_lt_one le_rfl hphys zStar
    zStar counterexampleSample 7, hmt_agg]; norm_num
  have hne_vec_8 : (opfAmbiguitySet counterexampleGrid zStar zStar counterexampleSample 1
      8).Nonempty := by rw [opfAmbiguitySet_nonempty_iff one_pos zero_lt_one le_rfl hphys zStar
    zStar counterexampleSample 8, hmt_vec]
  have hcost_vec_pt : dispatchOpCost counterexampleGrid counterexampleDispatch ![-1, 4] = 7 := by
    have hagg : aggWindError (![-1, 4] : Fin 2 → ℝ) = 3 := by
      rw [aggWindError_def, Fin.sum_univ_two]; norm_num
    rw [dispatchOpCost_eq_affine, totalGenCost_def, Fin.sum_univ_one, hagg]
    dsimp only [counterexampleDispatch]; rw [counterexample_genBlockCost_eq]
    norm_num [dotProduct, Fin.sum_univ_one, counterexampleGrid]
  have hcost_vec : opfWorstCaseExpectedCost counterexampleGrid counterexampleDispatch
      zStar zStar counterexampleSample 1 8 = 7 := by
    have hall : ∀ Q ∈ opfAmbiguitySet counterexampleGrid zStar zStar counterexampleSample 1 8,
        ∫ p, dispatchOpCost counterexampleGrid counterexampleDispatch (WithLp.ofLp p.snd) ∂Q =
          7 := fun Q hQ ↦ by
      rw [mem_opfAmbiguitySet_iff] at hQ
      obtain ⟨_, hQ_prob, hQS, B, hB, hW⟩ := hQ
      rw [opfTrimmingSet_one one_pos, Set.mem_singleton_iff] at hB
      have hB_dirac : B = Measure.dirac (counterexampleSample 0) := by
        rw [hB, TauCeti.Probability.empiricalFiniteMeasure_toMeasure, Fintype.card_fin,
          Fin.sum_univ_one]; simp
      rw [opfWassersteinDist_def, hB_dirac, TauCeti.wassersteinEDist_dirac_left measurable_edist,
        eLpNorm_one_eq_lintegral_eNorm measurable_edist_right.aestronglyMeasurable] at hW
      simp_rw [eNorm_eq_self] at hW
      have hae_edist : (fun p : JointSpace (Fin 2) ↦ edist (counterexampleSample 0) p) =ᵐ[Q]
          fun p ↦ ENNReal.ofReal 8 + edist counterexampleVecTarget p := by
        filter_upwards [mem_ae_iff.mpr hQS] with p hp
        rw [edist_dist, dist_counterexampleSample_eq_eight_add p hp,
          ENNReal.ofReal_add (by norm_num) dist_nonneg, edist_dist]
      rw [lintegral_congr_ae hae_edist, lintegral_add_left measurable_const, lintegral_const,
        hQ_prob.measure_univ, mul_one] at hW
      have hzero : ∫⁻ p : JointSpace (Fin 2), edist counterexampleVecTarget p ∂Q = 0 :=
        le_antisymm ((ENNReal.add_le_add_iff_left (a := ENNReal.ofReal 8) ENNReal.ofReal_ne_top).mp
          (by simpa using hW)) bot_le
      have hae_cost : (fun p : JointSpace (Fin 2) ↦
          dispatchOpCost counterexampleGrid counterexampleDispatch (WithLp.ofLp p.snd)) =ᵐ[Q]
          fun _ ↦ 7 := by
        filter_upwards [(lintegral_eq_zero_iff measurable_edist_right).mp hzero] with p hp
        rw [(edist_eq_zero.mp hp).symm]; exact hcost_vec_pt
      rw [integral_congr_ae hae_cost, integral_const, probReal_univ, one_smul]
    have ⟨Q₀, hQ₀⟩ := hne_vec_8
    exact le_antisymm (opfWorstCaseExpectedCost_le_of_forall hne_vec_8 fun Q hQ ↦ (hall Q hQ).le)
      ((hall Q₀ hQ₀).symm.le.trans (integral_dispatchOpCost_le_opfWorstCaseExpectedCost hQ₀))
  have hcost_agg : opfAggWorstCaseExpectedCost counterexampleGrid counterexampleDispatch
      zStar zStar counterexampleSample 1 8 = 13 := by
    let yLo : AggSpace (Fin 2) := WithLp.toLp 1 (zStar, (-2 : ℝ))
    have hyLo_mem : yLo ∈ S_agg := by
      rw [mem_contextAggEvent_iff, aggErrorInterval_def]
      exact ⟨rfl, by norm_num [yLo, zStar, counterexampleForecast, counterexampleGrid,
        Fin.sum_univ_two]⟩
    have hP_lo_mem : Measure.dirac yLo ∈
        opfAggAmbiguitySet counterexampleGrid zStar zStar counterexampleSample 1 8 := by
      rw [mem_opfAggAmbiguitySet_iff]
      have hB_emp_mem := ChanceConstrained.empiricalFiniteMeasure_mem_empiricalTrimmingSet
        one_pos zero_lt_one le_rfl (opfAggSample counterexampleSample)
      have hB_emp_eq : (TauCeti.Probability.empiricalFiniteMeasure
          (opfAggSample counterexampleSample) : Measure (AggSpace (Fin 2))) =
          Measure.dirac (opfAggSample counterexampleSample 0) := by
        rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure, Fintype.card_fin,
          Fin.sum_univ_one]; simp
      refine ⟨by norm_num, inferInstance, ?_, _, hB_emp_mem, ?_⟩
      · rw [Measure.dirac_apply' _ (isClosed_contextAggEvent _ _ _).measurableSet.compl,
          Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hyLo_mem)]
      · rw [hB_emp_eq, TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist,
          aggSpace_dist_eq, Fin.sum_univ_two]
        simp only [opfAggSample_apply, opfAggMap_apply, aggWindError_def, Fin.sum_univ_two,
          counterexampleSample, yLo, zStar, counterexampleForecast, WithLp.toLp_fst,
          WithLp.toLp_snd, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
    have hval_yLo : aggOpCostFun counterexampleGrid counterexampleDispatch yLo.snd = 13 := by
      rw [aggOpCostFun_def]; dsimp only [counterexampleDispatch, yLo]
      rw [totalGenCost_def, Fin.sum_univ_one]
      simp only [WithLp.toLp_snd, counterexample_genBlockCost_eq]
      norm_num [dotProduct, Fin.sum_univ_one, counterexampleGrid]
    refine le_antisymm ?_ ?_
    · refine opfAggWorstCaseExpectedCost_le_of_forall ⟨Measure.dirac yLo, hP_lo_mem⟩ fun P hP ↦ ?_
      have _ := isProbabilityMeasure_of_mem_opfAggAmbiguitySet hP
      have hP_int := integrable_aggOpCost_of_mem_opfAggAmbiguitySet counterexampleDispatch hP
      rw [mem_opfAggAmbiguitySet_iff] at hP
      have hae : ∀ᵐ y ∂P, aggOpCostFun counterexampleGrid counterexampleDispatch y.snd ≤ 13 := by
        filter_upwards [mem_ae_iff.mpr hP.2.2.1] with y hy
        rw [mem_contextAggEvent_iff, aggErrorInterval_def] at hy
        have hy_lo : -2 ≤ y.snd := by
          have hlo := hy.2.1; norm_num [zStar, counterexampleForecast, Fin.sum_univ_two] at hlo
          exact hlo
        rw [aggOpCostFun_def]; dsimp only [counterexampleDispatch]
        rw [totalGenCost_def, Fin.sum_univ_one, counterexample_genBlockCost_eq]
        have hres : dotProduct counterexampleGrid.costDown (fun _ : Fin 1 ↦ (8 : ℝ)) +
            dotProduct counterexampleGrid.costUp (fun _ : Fin 1 ↦ (2 : ℝ)) = 2 := by
          norm_num [dotProduct, Fin.sum_univ_one, counterexampleGrid]
        have hmax : max (8 - 1 * y.snd) (2 * (8 - 1 * y.snd) - 9) ≤ 11 :=
          max_le (by linarith) (by linarith)
        linarith
      simpa using integral_mono_ae hP_int (integrable_const 13) hae
    · have hcont := continuous_aggSpaceOpCost counterexampleGrid counterexampleDispatch
      have hdirac_int : ∫ y, aggOpCostFun counterexampleGrid counterexampleDispatch y.snd
          ∂Measure.dirac yLo = 13 := by
        rw [integral_dirac' _ yLo hcont.measurable.stronglyMeasurable]; exact hval_yLo
      exact hdirac_int.symm.le.trans (integral_le_opfAggWorstCaseExpectedCost hP_lo_mem)
  exact ⟨hphys, hdet, hf_valid, hz_valid, hω_valid, hmt_agg, hmt_vec, by linarith,
    hempty_7, hne_agg_7, hne_vec_8, hcost_vec, hcost_agg, by linarith⟩

end AggregateComparison

/-! ### 4. Three-bus continuous LP-reduction witness -/

section ThreeBusWitness

private lemma sampleThreeBusGrid_windCap_eq : sampleThreeBusGrid.windCap = ![30, 40] := rfl
private lemma sampleThreeBusGrid_costDown_eq : sampleThreeBusGrid.costDown = ![5, 6] := rfl
private lemma sampleThreeBusGrid_costUp_eq : sampleThreeBusGrid.costUp = ![7, 8] := rfl
private lemma sampleThreeBusGrid_numBlocks_eq (j : Fin 2) :
    sampleThreeBusGrid.numBlocks j = 2 := rfl
private lemma sampleForecast_eq : sampleForecast = ![15, 25] := rfl
private lemma sampleDispatch_g_eq : sampleDispatch.g = ![25, 35] := rfl
private lemma sampleDispatch_beta_eq : sampleDispatch.beta = ![1 / 2, 1 / 2] := rfl
private lemma sampleDispatch_rDown_eq : sampleDispatch.rDown = ![10, 10] := rfl
private lemma sampleDispatch_rUp_eq : sampleDispatch.rUp = ![15, 15] := rfl
private lemma threeBusTrainSample_zero_fst :
    (threeBusTrainSample 0).fst = WithLp.toLp 1 ![14, 25] := rfl
private lemma threeBusTrainSample_zero_snd :
    (threeBusTrainSample 0).snd = WithLp.toLp 1 ![-4, 2] := rfl
private lemma threeBusTrainSample_one_fst :
    (threeBusTrainSample 1).fst = WithLp.toLp 1 ![5, 15] := rfl
private lemma threeBusTrainSample_one_snd :
    (threeBusTrainSample 1).snd = WithLp.toLp 1 ![12, 12] := rfl
private lemma sampleThreeBusGrid_block_zero (j : Fin 2) (hn : 0 < sampleThreeBusGrid.numBlocks j) :
    sampleThreeBusGrid.blockSlope j ⟨0, hn⟩ = (if j = 0 then 10 else 12) ∧
      sampleThreeBusGrid.blockIntercept j ⟨0, hn⟩ = 0 := by fin_cases j <;> exact ⟨rfl, rfl⟩
private lemma sampleThreeBusGrid_block_one (j : Fin 2) (hn : 1 < sampleThreeBusGrid.numBlocks j) :
    sampleThreeBusGrid.blockSlope j ⟨1, hn⟩ = (if j = 0 then 20 else 25) ∧
      sampleThreeBusGrid.blockIntercept j ⟨1, hn⟩ = (if j = 0 then -250 else -390) := by
  fin_cases j <;> exact ⟨rfl, rfl⟩

/-- Both points in `threeBusTrainSample` lie inside `condWindSupport` around
`sampleForecast`, so boundary alignment holds on `sampleThreeBusGrid`. -/
theorem threeBusTrainSample_aligned :
    ∀ i : Fin 2,
      (threeBusTrainSample i).snd ∈
          condWindSupport sampleForecast sampleThreeBusGrid.windCap ∨
        (∀ m, (threeBusTrainSample i).snd m ≤ -sampleForecast m) ∨
        (∀ m, sampleThreeBusGrid.windCap m - sampleForecast m ≤
          (threeBusTrainSample i).snd m) := by
  intro i; left; rw [mem_condWindSupport_iff]
  fin_cases i <;> intro m <;> fin_cases m <;>
    norm_num [threeBusTrainSample_zero_snd, threeBusTrainSample_one_snd, sampleForecast_eq,
      sampleThreeBusGrid_windCap_eq, PiLp.toLp_apply]

/-- Exact aggregate minimum transportation budget on `sampleThreeBusGrid` with
`threeBusTrainSample` and `α = 1 / 2`: `opfAggMinTransportBudget = 1`. -/
theorem opfAggMinTransportBudget_threeBus_witness :
    opfAggMinTransportBudget sampleThreeBusGrid (WithLp.toLp 1 sampleForecast)
      (WithLp.toLp 1 sampleForecast) threeBusTrainSample (1 / 2) = 1 := by
  rw [opfAggMinTransportBudget_eq_of_aligned isPhysicalGrid_sampleThreeBusGrid
    (WithLp.toLp 1 sampleForecast) (WithLp.toLp 1 sampleForecast) threeBusTrainSample (1 / 2)
    threeBusTrainSample_aligned]
  exact opfMinTransportBudget_threeBus_witness

/-- Exact equality of the vector and aggregate worst-case expected operational costs on
`sampleThreeBusGrid` at `α = 1 / 2` and `ρ = 1`, both evaluating to `1115`. -/
theorem opfAggWorstCaseExpectedCost_threeBus_witness :
    opfAggWorstCaseExpectedCost sampleThreeBusGrid sampleDispatch
        (WithLp.toLp 1 sampleForecast) (WithLp.toLp 1 sampleForecast)
        threeBusTrainSample (1 / 2) 1 = 1115 ∧
      opfWorstCaseExpectedCost sampleThreeBusGrid sampleDispatch
        (WithLp.toLp 1 sampleForecast) (WithLp.toLp 1 sampleForecast)
        threeBusTrainSample (1 / 2) 1 =
      opfAggWorstCaseExpectedCost sampleThreeBusGrid sampleDispatch
        (WithLp.toLp 1 sampleForecast) (WithLp.toLp 1 sampleForecast)
        threeBusTrainSample (1 / 2) 1 := by
  have heq := opfWorstCaseExpectedCost_eq_opfAggWorstCaseExpectedCost_of_aligned
    isPhysicalGrid_sampleThreeBusGrid sampleDispatch
    (WithLp.toLp 1 sampleForecast) (WithLp.toLp 1 sampleForecast)
    threeBusTrainSample (1 / 2) 1 threeBusTrainSample_aligned
  exact ⟨heq.symm.trans opfWorstCaseExpectedCost_threeBus_witness, heq⟩

/-- Explicit dual variable `t = ![780, 1730]` for the three-bus objective LP witness. -/
@[expose] def threeBusDualT : Fin 2 → ℝ := ![780, 1730]

/-- Explicit lower-endpoint block epigraph dual variables `tLo i = ![650, 985]` for the three-bus
objective LP witness. -/
@[expose] def threeBusDualTLo : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![650, 985]

/-- Explicit upper-endpoint block epigraph dual variables `tHi i = ![100, 240]` for the three-bus
objective LP witness. -/
@[expose] def threeBusDualTHi : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![100, 240]

/-- Explicit sample-point block epigraph dual variables `tHat = ![![270, 510], ![130, 276]]` for
the three-bus objective LP witness. -/
@[expose] def threeBusDualTHat : Fin 2 → Fin 2 → ℝ :=
  fun i ↦ if i = 0 then ![270, 510] else ![130, 276]

/-- Explicit verification of `IsOPFObjectiveDualFeasible` on `sampleThreeBusGrid` with
`λ = 50`, `θ = 730`, `μ̄ = 0`, `threeBusDualT`, `threeBusDualTLo`, `threeBusDualTHi`, and
`threeBusDualTHat`. -/
theorem isOPFObjectiveDualFeasible_threeBus_witness :
    IsOPFObjectiveDualFeasible sampleThreeBusGrid sampleDispatch
      (WithLp.toLp 1 sampleForecast) (WithLp.toLp 1 sampleForecast) threeBusTrainSample
      50 730 0 threeBusDualT threeBusDualTLo threeBusDualTHi threeBusDualTHat := by
  rw [isOPFObjectiveDualFeasible_iff]
  have hlo : -∑ m : Fin 2, (WithLp.ofLp (WithLp.toLp 1 sampleForecast)) m = -40 := by
    norm_num [sampleForecast_eq, Fin.sum_univ_two]
  have hhi : ∑ m : Fin 2, (sampleThreeBusGrid.windCap m -
      (WithLp.ofLp (WithLp.toLp 1 sampleForecast)) m) = 30 := by
    norm_num [sampleThreeBusGrid_windCap_eq, sampleForecast_eq, Fin.sum_univ_two]
  have hω0 : aggWindError (WithLp.ofLp (threeBusTrainSample 0).snd) = -2 := by
    rw [aggWindError_def, threeBusTrainSample_zero_snd, Fin.sum_univ_two]; norm_num
  have hω1 : aggWindError (WithLp.ofLp (threeBusTrainSample 1).snd) = 24 := by
    rw [aggWindError_def, threeBusTrainSample_one_snd, Fin.sum_univ_two]; norm_num
  have hnorm0 : ‖WithLp.toLp 1 sampleForecast - (threeBusTrainSample 0).fst‖ = 1 := by
    rw [threeBusTrainSample_zero_fst, PiLp.norm_eq_of_L1, Fin.sum_univ_two, sampleForecast_eq]
    norm_num
  have hnorm1 : ‖WithLp.toLp 1 sampleForecast - (threeBusTrainSample 1).fst‖ = 20 := by
    rw [threeBusTrainSample_one_fst, PiLp.norm_eq_of_L1, Fin.sum_univ_two, sampleForecast_eq]
    norm_num
  have hblk : ∀ (j : Fin 2) (s : Fin (sampleThreeBusGrid.numBlocks j)) (Ω c : ℝ),
      (if j = 0 then 10 * (25 - 1 / 2 * Ω) ≤ c ∧ 20 * (25 - 1 / 2 * Ω) - 250 ≤ c
        else 12 * (35 - 1 / 2 * Ω) ≤ c ∧ 25 * (35 - 1 / 2 * Ω) - 390 ≤ c) →
      sampleThreeBusGrid.blockSlope j s * (sampleDispatch.g j - sampleDispatch.beta j * Ω) +
        sampleThreeBusGrid.blockIntercept j s ≤ c := fun j s Ω c hc ↦ by
    rcases s with ⟨_ | _ | n, hn⟩
    · rw [(sampleThreeBusGrid_block_zero j hn).1, (sampleThreeBusGrid_block_zero j hn).2]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, sampleDispatch_g_eq,
        sampleDispatch_beta_eq, Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, add_zero] at hc ⊢ <;> exact hc.1
    · rw [(sampleThreeBusGrid_block_one j hn).1, (sampleThreeBusGrid_block_one j hn).2]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, sampleDispatch_g_eq,
        sampleDispatch_beta_eq, Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hc ⊢ <;> linarith [hc.2]
    · rw [sampleThreeBusGrid_numBlocks_eq] at hn; omega
  dsimp only; rw [hlo, hhi]
  refine ⟨by norm_num, fun _ ↦ le_rfl, fun i ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_,
    fun i _ ↦ ?_, fun _ j s ↦ hblk j s (-40) _ ?_, fun _ j s ↦ hblk j s 30 _ ?_,
    fun i j s ↦ hblk j s _ _ ?_⟩
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      [rw [hnorm0]; rw [hnorm1]] <;> norm_num [threeBusDualT]
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at hi <;>
      [rw [hω0] at hi; rw [hω1] at hi] <;> norm_num at hi
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at hi <;>
      [rw [hω0] at hi; rw [hω1] at hi] <;> norm_num at hi
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> [rw [hω0]; rw [hω1]] <;>
      norm_num [threeBusDualT, threeBusDualTLo, threeBusDualTHi, threeBusDualTHat, Fin.sum_univ_two]
  · fin_cases j <;> norm_num [threeBusDualTLo]
  · fin_cases j <;> norm_num [threeBusDualTHi]
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> [rw [hω0]; rw [hω1]] <;>
      fin_cases j <;> norm_num [threeBusDualTHat]

/-- Evaluation of `opfObjectiveDualObj` on the explicit three-bus dual witness at `α = 1 / 2`
and `ρ = 1`, yielding `1115`. -/
theorem opfObjectiveDualObj_threeBus_witness :
    opfObjectiveDualObj sampleThreeBusGrid sampleDispatch 2 (1 / 2) 1 50 730 0 = 1115 := by
  rw [opfObjectiveDualObj_def]
  norm_num [dotProduct, Fin.sum_univ_two, sampleThreeBusGrid_costDown_eq,
    sampleThreeBusGrid_costUp_eq, sampleDispatch_rDown_eq, sampleDispatch_rUp_eq]

/-- Optimality (`IsLeast`) of the explicit three-bus dual witness for the continuous LP reduction
of `sampleThreeBusGrid` at `α = 1 / 2` and `ρ = 1`. -/
theorem isLeast_opfObjectiveDualObj_threeBus_witness :
    IsLeast {val : ℝ | ∃ (lam θ : ℝ) (muBar t : Fin 2 → ℝ) (tLo tHi tHat : Fin 2 → Fin 2 → ℝ),
      IsOPFObjectiveDualFeasible sampleThreeBusGrid sampleDispatch
        (WithLp.toLp 1 sampleForecast) (WithLp.toLp 1 sampleForecast) threeBusTrainSample
        lam θ muBar t tLo tHi tHat ∧
      val = opfObjectiveDualObj sampleThreeBusGrid sampleDispatch 2 (1 / 2) 1 lam θ muBar}
      1115 := by
  have hmin : opfAggMinTransportBudget sampleThreeBusGrid (WithLp.toLp 1 sampleForecast)
      (WithLp.toLp 1 sampleForecast) threeBusTrainSample (1 / 2) ≤ 1 := by
    rw [opfAggMinTransportBudget_threeBus_witness]
  obtain ⟨_, lam, θ, muBar, _, _, _, _, _, _, hMax, hMin, hEq⟩ :=
    exists_isGreatest_opfAggWorstCaseExpectedCost_and_isLeast_dual
      (by norm_num) (by norm_num) (by norm_num) isPhysicalGrid_sampleThreeBusGrid
      sampleDispatch (WithLp.toLp 1 sampleForecast) (WithLp.toLp 1 sampleForecast)
      threeBusTrainSample hmin
  have hval : opfObjectiveDualObj sampleThreeBusGrid sampleDispatch 2 (1 / 2) 1 lam θ muBar =
      1115 := by
    rw [← hEq, ← hMax.csSup_eq, ← opfAggWorstCaseExpectedCost_def,
      opfAggWorstCaseExpectedCost_threeBus_witness.1]
  rwa [hval] at hMin

end ThreeBusWitness

end Papers.arxiv_2109_07896.DCOPF
