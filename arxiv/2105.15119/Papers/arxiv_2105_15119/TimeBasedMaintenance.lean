module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paulo da Costa, Peter Verleijsdonk, Simon Voorberg, Alp Akcay, Stella Kapodistria,
Willem van Jaarsveld, and Yingqian Zhang, "Policies for the Dynamic Traveling Maintainer Problem
with Alerts", arXiv:2105.15119 (v1, dated 2021-05-31),
https://arxiv.org/abs/2105.15119. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Probability.Renewal.DiscountedReward
public import Papers.arxiv_2105_15119.Model
public import Papers.arxiv_2105_15119.Trajectory
public import Papers.arxiv_2105_15119.TravelingMaintainer

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Time-Based Maintenance Renewal Process, Closed-Form Discounted Cost, and Truncation Horizon

Formalization of the single-asset $\tau$-time-based maintenance ($\tau$-TBM) renewal reward process
at zero response time, its regenerative Bellman equation and closed-form expected discounted cost,
independence factorization of single-cycle discount weights, the boundary divergence witness at
$\gamma = 1$, the vanishing-discount average-cost limit as $\gamma \to 1^-$, finite-grid optimal
deadline selection bridged to TMH, and the logarithmic finite-horizon truncation threshold from
da Costa et al. (`arXiv:2105.15119v2`), proved under standard Lean axioms.

## Main declarations

- `tbmCycleLaw`, `tbmTrajMeasure`, `tbmCycleLength`, `tbmCycleCost`, `tbmDiscountedCost`:
  single-cycle product law, trajectory measure, cycle length/cost, and expected discounted cost.
- `tbmCMDiscountWeight`, `tbmPMDiscountWeight`, `tbmCMDiscountWeight_eq_mul`,
  `tbmPMDiscountWeight_eq_mul`: corrective/preventive discount weights and product factorizations.
- `tbmDiscountedCost_eq_regenerative_min`, `tbmDiscountedCost_eq_regenerative`,
  `tbmDiscountedCost_mul_denom_eq`, `one_sub_tbmDiscountWeights_pos`, `tbmDiscountedCost_eq_div`:
  regenerative fixed-point equations, strict denominator positivity, and closed-form quotient.
- `tbmDenominator`, `tbmDenominator_one_eq_zero`, `not_summable_tbmTerm_at_one`: boundary
  sharpness and erratum witnesses at $\gamma = 1$.
- `tbmExpectedUndiscountedCycleCost`, `tbmExpectedCycleLength`, `tbmAverageCost`,
  `tendsto_one_sub_mul_tbmDiscountedCost`: vanishing-discount average-cost limit ($\gamma \to 1^-$).
- `tbmOptimalDeadlineIn`, `tbmDiscountedCost_tbmOptimalDeadlineIn_le`,
  `tmhMachineDeadline_alert_tbmOptimalDeadlineIn`, `tbmDiscountedCost_twoAssetWitness_zero`:
  finite-grid optimal $\tau^*$, TMH deadline bridge, and rational evaluation on `twoAssetWitness`.
- `abs_discountedPolicyCost_sub_finiteHorizon_lt_of_log_lt`,
  `abs_tbmDiscountedCost_sub_partialSum_lt_of_log_lt`: logarithmic finite-horizon truncation bounds.

## Source correspondence

- `appendix.tex` (`arXiv:2105.15119v2`), Theorem 1
  (``, lines 14–32):
  `tbmCycleLaw`, `tbmTrajMeasure`, `tbmCycleLength`, `tbmCycleCost`, `tbmDiscountedCost`,
  `tbmCMDiscountWeight`, `tbmPMDiscountWeight`, `tbmDiscountedCost_eq_regenerative`,
  `one_sub_tbmDiscountWeights_pos`, `tbmDiscountedCost_eq_div`.
- `solutions.tex`, Section 5.2 (``, lines 29–37)
  and Footnote 1 (line 34): `tbmCMDiscountWeight_eq_mul`, `tbmPMDiscountWeight_eq_mul`,
  `tbmAverageCost`, `tendsto_one_sub_mul_tbmDiscountedCost`, `tbmOptimalDeadlineIn`.
- `numresults.tex`, Section 6.4, Footnote 2 (line 73):
  `abs_discountedPolicyCost_sub_finiteHorizon_lt_of_log_lt`.

## Formalization Notes

In `appendix.tex` (`arXiv:2105.15119v2`, dated 2021-05-31),
Appendix A, Theorem 1 (``, line 15) states the closed-form formula on $\gamma \in
[0, 1]$. At $\gamma = 1$, the denominator vanishes identically (`tbmDenominator_one_eq_zero`) and
the renewal series diverges on `twoAssetWitness.assets 0` (`not_summable_tbmTerm_at_one`). The
quotient holds on $0 \le \gamma < 1$ (`tbmDiscountedCost_eq_div`), with $\gamma \to 1^-$ scaling
limit `tendsto_one_sub_mul_tbmDiscountedCost`.
-/

public section

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2105_15119
open ProbabilityTheory

/-! ### Subsection 1: Single-machine $\tau$-TBM renewal reward process -/

/-- Single-cycle product probability measure on $\mathbb{N} \times \mathbb{N}$ for an independent
draw $(T_m^{\mathrm{a}}, T_m^{\mathrm{f}})$ starting from $x_m^{\mathrm{h}}$. -/
noncomputable def tbmCycleLaw (a : AssetDegradation) : Measure (ℕ × ℕ) :=
  a.timeToAlertPMF.toMeasure.prod a.residualLifetimePMF.toMeasure
lemma tbmCycleLaw_def (a : AssetDegradation) :
    tbmCycleLaw a = a.timeToAlertPMF.toMeasure.prod a.residualLifetimePMF.toMeasure := by rfl

/-- `tbmCycleLaw a` is a probability measure for every asset `a`. -/
instance instIsProbabilityMeasure_tbmCycleLaw (a : AssetDegradation) :
    IsProbabilityMeasure (tbmCycleLaw a) := by rw [tbmCycleLaw_def]; infer_instance

private lemma integrable_of_bounded_cycleLaw {a : AssetDegradation} (f : ℕ × ℕ → ℝ) (C : ℝ)
    (hC : ∀ p, |f p| ≤ C) : Integrable f (tbmCycleLaw a) :=
  Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hC p)

/-- Infinite-horizon i.i.d. renewal trajectory measure with single-cycle law `tbmCycleLaw a`. -/
noncomputable def tbmTrajMeasure (a : AssetDegradation) : Measure (ℕ → ℕ × ℕ) :=
  Measure.infinitePi fun _ : ℕ ↦ tbmCycleLaw a
lemma tbmTrajMeasure_def (a : AssetDegradation) :
    tbmTrajMeasure a = Measure.infinitePi fun _ : ℕ ↦ tbmCycleLaw a := by rfl

/-- `tbmTrajMeasure a` is a probability measure on sample paths `ℕ → ℕ × ℕ`. -/
instance instIsProbabilityMeasure_tbmTrajMeasure (a : AssetDegradation) :
    IsProbabilityMeasure (tbmTrajMeasure a) := by rw [tbmTrajMeasure_def]; infer_instance

private lemma hasLaw_eval_tbmTrajMeasure (a : AssetDegradation) (k : ℕ) :
    HasLaw (fun ω : ℕ → ℕ × ℕ ↦ ω k) (tbmCycleLaw a) (tbmTrajMeasure a) :=
  ⟨(measurable_pi_apply k).aemeasurable, by
    rw [tbmTrajMeasure_def]; exact Measure.infinitePi_map_eval _ k⟩
private lemma integral_comp_zero_tbmTrajMeasure (a : AssetDegradation) (f : ℕ × ℕ → ℝ) :
    (∫ ω, f (ω 0) ∂(tbmTrajMeasure a)) = ∫ p, f p ∂(tbmCycleLaw a) :=
  (hasLaw_eval_tbmTrajMeasure a 0).integral_comp (measurable_of_countable f).aestronglyMeasurable
private def tbmSingleCycleLength (a : AssetDegradation) (τ : ℕ) (p : ℕ × ℕ) : ℕ :=
  p.1 + min p.2 τ + if p.2 ≤ τ then (a.cmDuration : ℕ) else (a.pmDuration : ℕ)
private def tbmSingleCycleCost (a : AssetDegradation) (γ : ℝ) (τ : ℕ) (p : ℕ × ℕ) : ℝ :=
  γ ^ (p.1 + min p.2 τ) * if p.2 ≤ τ then combinedCMCost a γ else combinedPMCost a γ

/-- Duration $T_m^{\mathrm{a}} + \min(T_m^{\mathrm{f}}, \tau) + t_m^{\mathrm{CM}}
\mathbf{1}_{\{T_m^{\mathrm{f}} \le \tau\}} + t_m^{\mathrm{PM}}
\mathbf{1}_{\{T_m^{\mathrm{f}} > \tau\}}$ of cycle $k$. -/
def tbmCycleLength (a : AssetDegradation) (τ : ℕ) (k : ℕ) (ω : ℕ → ℕ × ℕ) : ℕ :=
  (ω k).1 + min (ω k).2 τ + if (ω k).2 ≤ τ then (a.cmDuration : ℕ) else (a.pmDuration : ℕ)
lemma tbmCycleLength_def (a : AssetDegradation) (τ k : ℕ) : tbmCycleLength a τ k = fun ω ↦
    (ω k).1 + min (ω k).2 τ +
      if (ω k).2 ≤ τ then (a.cmDuration : ℕ) else (a.pmDuration : ℕ) := by rfl
@[simp, grind =] lemma tbmCycleLength_apply (a : AssetDegradation) (τ k : ℕ) (ω : ℕ → ℕ × ℕ) :
    tbmCycleLength a τ k ω = (ω k).1 + min (ω k).2 τ +
      if (ω k).2 ≤ τ then (a.cmDuration : ℕ) else (a.pmDuration : ℕ) := by rfl

/-- Every $\tau$-TBM renewal cycle lasts at least $1$ period (`cmDuration, pmDuration : ℕ+`). -/
theorem one_le_tbmCycleLength (a : AssetDegradation) (τ k : ℕ) (ω : ℕ → ℕ × ℕ) :
    1 ≤ tbmCycleLength a τ k ω := by
  rw [tbmCycleLength_apply]; split_ifs
  · have hcm : 1 ≤ (a.cmDuration : ℕ) := a.cmDuration.2; omega
  · have hpm : 1 ≤ (a.pmDuration : ℕ) := a.pmDuration.2; omega
/-- Measurability of `tbmCycleLength a τ k` on the product trajectory space. -/
@[fun_prop] theorem measurable_tbmCycleLength (a : AssetDegradation) (τ k : ℕ) :
    Measurable (tbmCycleLength a τ k) :=
  (measurable_of_countable (tbmSingleCycleLength a τ)).comp (measurable_pi_apply k)

/-- Discounted cost $\gamma^{T_m^{\mathrm{a}} + \min(T_m^{\mathrm{f}}, \tau)}
(\bar{c}_m^{\mathrm{CM}} \mathbf{1}_{\{T_m^{\mathrm{f}} \le \tau\}} +
\bar{c}_m^{\mathrm{PM}} \mathbf{1}_{\{T_m^{\mathrm{f}} > \tau\}})$ incurred in cycle $k$. -/
def tbmCycleCost (a : AssetDegradation) (γ : ℝ) (τ : ℕ) (k : ℕ) (ω : ℕ → ℕ × ℕ) : ℝ :=
  γ ^ ((ω k).1 + min (ω k).2 τ) * if (ω k).2 ≤ τ then combinedCMCost a γ else combinedPMCost a γ
lemma tbmCycleCost_def (a : AssetDegradation) (γ : ℝ) (τ k : ℕ) : tbmCycleCost a γ τ k = fun ω ↦
    γ ^ ((ω k).1 + min (ω k).2 τ) *
      if (ω k).2 ≤ τ then combinedCMCost a γ else combinedPMCost a γ := by rfl
@[simp, grind =] lemma tbmCycleCost_apply (a : AssetDegradation) (γ : ℝ) (τ k : ℕ)
    (ω : ℕ → ℕ × ℕ) : tbmCycleCost a γ τ k ω = γ ^ ((ω k).1 + min (ω k).2 τ) *
      if (ω k).2 ≤ τ then combinedCMCost a γ else combinedPMCost a γ := by rfl
/-- Measurability of `tbmCycleCost a γ τ k` on the product trajectory space. -/
@[fun_prop] theorem measurable_tbmCycleCost (a : AssetDegradation) (γ : ℝ) (τ k : ℕ) :
    Measurable (tbmCycleCost a γ τ k) :=
  (measurable_of_countable (tbmSingleCycleCost a γ τ)).comp (measurable_pi_apply k)
private lemma integral_tbmCycleCost_zero_eq (a : AssetDegradation) (γ : ℝ) (τ : ℕ) :
    (∫ ω, tbmCycleCost a γ τ 0 ω ∂(tbmTrajMeasure a)) =
      ∫ p, tbmSingleCycleCost a γ τ p ∂(tbmCycleLaw a) :=
  integral_comp_zero_tbmTrajMeasure a (tbmSingleCycleCost a γ τ)
private lemma integral_pow_tbmCycleLength_zero_eq (a : AssetDegradation) (γ : ℝ) (τ : ℕ) :
    (∫ ω, γ ^ tbmCycleLength a τ 0 ω ∂(tbmTrajMeasure a)) =
      ∫ p, γ ^ tbmSingleCycleLength a τ p ∂(tbmCycleLaw a) :=
  integral_comp_zero_tbmTrajMeasure a (fun p ↦ γ ^ tbmSingleCycleLength a τ p)

/-- Nonnegativity of the single-cycle discounted cost for $\gamma \ge 0$. -/
theorem tbmCycleCost_nonneg (a : AssetDegradation) {γ : ℝ} (hγ : 0 ≤ γ) (τ k : ℕ)
    (ω : ℕ → ℕ × ℕ) : 0 ≤ tbmCycleCost a γ τ k ω := by
  rw [tbmCycleCost_apply]; refine mul_nonneg (pow_nonneg hγ _) ?_
  split_ifs; exacts [combinedCMCost_nonneg a hγ, combinedPMCost_nonneg a hγ]
/-- Uniform bound on `|tbmCycleCost a γ τ k ω|` across cycles and paths for $\gamma \in [0, 1]$. -/
theorem abs_tbmCycleCost_le (a : AssetDegradation) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (τ k : ℕ) (ω : ℕ → ℕ × ℕ) :
    |tbmCycleCost a γ τ k ω| ≤ max (combinedCMCost a γ) (combinedPMCost a γ) := by
  rw [abs_of_nonneg (tbmCycleCost_nonneg a hγ₀ τ k ω), tbmCycleCost_apply]
  have hnn : 0 ≤ if (ω k).2 ≤ τ then combinedCMCost a γ else combinedPMCost a γ := by
    split_ifs; exacts [combinedCMCost_nonneg a hγ₀, combinedPMCost_nonneg a hγ₀]
  refine (mul_le_of_le_one_left hnn (pow_le_one₀ hγ₀ hγ₁)).trans ?_
  split_ifs; exacts [le_max_left _ _, le_max_right _ _]
/-- Integrability of `tbmCycleCost a γ τ k` under `tbmTrajMeasure a` for $\gamma \in [0, 1]$. -/
theorem integrable_tbmCycleCost (a : AssetDegradation) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (τ k : ℕ) : Integrable (tbmCycleCost a γ τ k) (tbmTrajMeasure a) :=
  Integrable.of_bound (measurable_tbmCycleCost a γ τ k).aestronglyMeasurable
    (max (combinedCMCost a γ) (combinedPMCost a γ)) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_tbmCycleCost_le a hγ₀ hγ₁ τ k ω)
private lemma iIndepFun_tbmCyclePair (a : AssetDegradation) (γ : ℝ) (τ : ℕ) :
    iIndepFun (fun k ω ↦ (tbmCycleLength a τ k ω, tbmCycleCost a γ τ k ω)) (tbmTrajMeasure a) := by
  rw [tbmTrajMeasure_def]
  exact iIndepFun_infinitePi
    (X := fun _ p ↦ (tbmSingleCycleLength a τ p, tbmSingleCycleCost a γ τ p))
    fun _ ↦ measurable_of_countable _
private lemma identDistrib_tbmCyclePair (a : AssetDegradation) (γ : ℝ) (τ k : ℕ) :
    IdentDistrib (fun ω ↦ (tbmCycleLength a τ k ω, tbmCycleCost a γ τ k ω))
      (fun ω ↦ (tbmCycleLength a τ 0 ω, tbmCycleCost a γ τ 0 ω))
      (tbmTrajMeasure a) (tbmTrajMeasure a) :=
  ((hasLaw_eval_tbmTrajMeasure a k).identDistrib (hasLaw_eval_tbmTrajMeasure a 0)).comp
    (measurable_of_countable fun p : ℕ × ℕ ↦
      (tbmSingleCycleLength a τ p, tbmSingleCycleCost a γ τ p))

/-- Total expected infinite-horizon discounted cost $J(\pi^{\mathbf{L}}(\tau))$ of $\tau$-TBM. -/
noncomputable def tbmDiscountedCost (a : AssetDegradation) (γ : ℝ) (τ : ℕ) : ℝ :=
  discountedRenewalValue (tbmTrajMeasure a) γ (tbmCycleLength a τ) (tbmCycleCost a γ τ)
lemma tbmDiscountedCost_def (a : AssetDegradation) (γ : ℝ) (τ : ℕ) : tbmDiscountedCost a γ τ =
    discountedRenewalValue (tbmTrajMeasure a) γ (tbmCycleLength a τ) (tbmCycleCost a γ τ) := by rfl
/-- Pathwise summability of the $\tau$-TBM discounted renewal series for $\gamma \in [0, 1)$. -/
theorem summable_tbmRenewalTerm (a : AssetDegradation) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (τ : ℕ) (ω : ℕ → ℕ × ℕ) : Summable fun k : ℕ ↦
      γ ^ discountedRenewalEpoch (tbmCycleLength a τ) k ω * tbmCycleCost a γ τ k ω :=
  summable_discountedRenewalTerm hγ₀ hγ₁ (fun k ↦ one_le_tbmCycleLength a τ k ω)
    (fun k ↦ abs_tbmCycleCost_le a hγ₀ hγ₁.le τ k ω)
/-- Integrability of the pathwise $\tau$-TBM discounted cost sum for $\gamma \in [0, 1)$. -/
theorem integrable_tbmRenewalSum (a : AssetDegradation) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (τ : ℕ) : Integrable (discountedRenewalSum γ (tbmCycleLength a τ) (tbmCycleCost a γ τ))
      (tbmTrajMeasure a) :=
  integrable_discountedRenewalSum hγ₀ hγ₁ (measurable_tbmCycleLength a τ)
    (measurable_tbmCycleCost a γ τ)
    (Filter.Eventually.of_forall fun ω k ↦ one_le_tbmCycleLength a τ k ω)
    (fun k ω ↦ abs_tbmCycleCost_le a hγ₀ hγ₁.le τ k ω)
/-- Nonnegativity of `tbmDiscountedCost a γ τ` for $\gamma \ge 0$. -/
theorem tbmDiscountedCost_nonneg (a : AssetDegradation) {γ : ℝ} (hγ₀ : 0 ≤ γ) (τ : ℕ) :
    0 ≤ tbmDiscountedCost a γ τ := by
  rw [tbmDiscountedCost_def, discountedRenewalValue_def]; refine integral_nonneg fun ω ↦ ?_
  rw [discountedRenewalSum_def]
  exact tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hγ₀ _) (tbmCycleCost_nonneg a hγ₀ τ k ω)
/-- Geometric upper bound on `tbmDiscountedCost a γ τ` for $\gamma \in [0, 1)$. -/
theorem tbmDiscountedCost_le_div (a : AssetDegradation) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (τ : ℕ) :
    tbmDiscountedCost a γ τ ≤ max (combinedCMCost a γ) (combinedPMCost a γ) / (1 - γ) := by
  rw [tbmDiscountedCost_def, discountedRenewalValue_def]
  refine (integral_mono (integrable_tbmRenewalSum a hγ₀ hγ₁ τ) (integrable_const _) fun ω ↦
    (le_abs_self _).trans (abs_discountedRenewalSum_le hγ₀ hγ₁
      (fun k ↦ one_le_tbmCycleLength a τ k ω)
      (fun k ↦ abs_tbmCycleCost_le a hγ₀ hγ₁.le τ k ω))).trans_eq (by simp)

/-! ### Subsection 2: Single-cycle discount weights and closed-form renewal cost -/

/-- Single-cycle corrective maintenance discount weight
$\mathbb{E}[\gamma^{T_m^{\mathrm{a}} + T_m^{\mathrm{f}}}
\mathbf{1}_{\{T_m^{\mathrm{f}} \le \tau\}}]$. -/
noncomputable def tbmCMDiscountWeight (a : AssetDegradation) (γ : ℝ) (τ : ℕ) : ℝ :=
  ∫ p, (if p.2 ≤ τ then γ ^ (p.1 + p.2) else 0) ∂(tbmCycleLaw a)
lemma tbmCMDiscountWeight_def (a : AssetDegradation) (γ : ℝ) (τ : ℕ) : tbmCMDiscountWeight a γ τ =
    ∫ p, (if p.2 ≤ τ then γ ^ (p.1 + p.2) else 0) ∂(tbmCycleLaw a) := by rfl
/-- Single-cycle preventive maintenance discount weight
$\mathbb{E}[\gamma^{T_m^{\mathrm{a}} + \tau} \mathbf{1}_{\{T_m^{\mathrm{f}} > \tau\}}]$. -/
noncomputable def tbmPMDiscountWeight (a : AssetDegradation) (γ : ℝ) (τ : ℕ) : ℝ :=
  ∫ p, (if τ < p.2 then γ ^ (p.1 + τ) else 0) ∂(tbmCycleLaw a)
lemma tbmPMDiscountWeight_def (a : AssetDegradation) (γ : ℝ) (τ : ℕ) : tbmPMDiscountWeight a γ τ =
    ∫ p, (if τ < p.2 then γ ^ (p.1 + τ) else 0) ∂(tbmCycleLaw a) := by rfl
/-- Nonnegativity of `tbmCMDiscountWeight` for $\gamma \ge 0$. -/
theorem tbmCMDiscountWeight_nonneg (a : AssetDegradation) {γ : ℝ} (hγ₀ : 0 ≤ γ) (τ : ℕ) :
    0 ≤ tbmCMDiscountWeight a γ τ := by
  rw [tbmCMDiscountWeight_def]; refine integral_nonneg fun p ↦ ?_
  split_ifs; exacts [pow_nonneg hγ₀ _, le_rfl]
/-- Nonnegativity of `tbmPMDiscountWeight` for $\gamma \ge 0$. -/
theorem tbmPMDiscountWeight_nonneg (a : AssetDegradation) {γ : ℝ} (hγ₀ : 0 ≤ γ) (τ : ℕ) :
    0 ≤ tbmPMDiscountWeight a γ τ := by
  rw [tbmPMDiscountWeight_def]; refine integral_nonneg fun p ↦ ?_
  split_ifs; exacts [pow_nonneg hγ₀ _, le_rfl]

private lemma integrable_indicatorPow (a : AssetDegradation) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (P : ℕ → Prop) [DecidablePred P] (e : ℕ × ℕ → ℕ) :
    Integrable (fun p : ℕ × ℕ ↦ if P p.2 then γ ^ e p else 0) (tbmCycleLaw a) :=
  integrable_of_bounded_cycleLaw _ 1 fun p ↦ by
    split_ifs; exacts [(abs_of_nonneg (pow_nonneg hγ₀ _)).trans_le (pow_le_one₀ hγ₀ hγ₁), by simp]
private lemma integral_prod_mul_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] (f : α → ℝ) (g : β → ℝ) :
    (∫ z, f z.1 * g z.2 ∂μ.prod ν) = (∫ x, f x ∂μ) * ∫ y, g y ∂ν := by
  by_cases h : Integrable (fun z : α × β ↦ f z.1 * g z.2) (μ.prod ν)
  · rw [integral_prod _ h]; simp_rw [integral_const_mul, integral_mul_const]
  · have H : ¬Integrable f μ ∨ ¬Integrable g ν := by contrapose! h; exact h.1.mul_prod h.2
    rcases H with H | H <;> simp [integral_undef h, integral_undef H]

/-- Independence factorization of `tbmCMDiscountWeight` into marginal expectations. -/
theorem tbmCMDiscountWeight_eq_mul (a : AssetDegradation) (γ : ℝ) (τ : ℕ) :
    tbmCMDiscountWeight a γ τ = (∫ n, γ ^ n ∂a.timeToAlertPMF.toMeasure) *
        ∫ m, (if m ≤ τ then γ ^ m else 0) ∂a.residualLifetimePMF.toMeasure := by
  rw [tbmCMDiscountWeight_def, tbmCycleLaw_def]
  have hpt : (fun p : ℕ × ℕ ↦ if p.2 ≤ τ then γ ^ (p.1 + p.2) else 0) =
      fun p : ℕ × ℕ ↦ (γ ^ p.1) * (if p.2 ≤ τ then γ ^ p.2 else 0) := by
    ext p; split_ifs; exacts [pow_add γ p.1 p.2, (mul_zero _).symm]
  rw [hpt]; exact integral_prod_mul_real (fun n ↦ γ ^ n) (fun m ↦ if m ≤ τ then γ ^ m else 0)

/-- Independence factorization of `tbmPMDiscountWeight` into marginal expectations. -/
theorem tbmPMDiscountWeight_eq_mul (a : AssetDegradation) (γ : ℝ) (τ : ℕ) :
    tbmPMDiscountWeight a γ τ = (∫ n, γ ^ n ∂a.timeToAlertPMF.toMeasure) *
        ∫ m, (if τ < m then γ ^ τ else 0) ∂a.residualLifetimePMF.toMeasure := by
  rw [tbmPMDiscountWeight_def, tbmCycleLaw_def]
  have hpt : (fun p : ℕ × ℕ ↦ if τ < p.2 then γ ^ (p.1 + τ) else 0) =
      fun p : ℕ × ℕ ↦ (γ ^ p.1) * (if τ < p.2 then γ ^ τ else 0) := by
    ext p; split_ifs; exacts [pow_add γ p.1 τ, (mul_zero _).symm]
  rw [hpt]; exact integral_prod_mul_real (fun n ↦ γ ^ n) (fun m ↦ if τ < m then γ ^ τ else 0)

/-- Decomposition of the expected first-cycle discounted cost for $\gamma \in [0, 1]$. -/
theorem integral_tbmCycleCost_zero (a : AssetDegradation) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (τ : ℕ) : ∫ ω, tbmCycleCost a γ τ 0 ω ∂(tbmTrajMeasure a) =
      combinedCMCost a γ * tbmCMDiscountWeight a γ τ +
        combinedPMCost a γ * tbmPMDiscountWeight a γ τ := by
  rw [integral_tbmCycleCost_zero_eq]
  have hpt : (fun p : ℕ × ℕ ↦ tbmSingleCycleCost a γ τ p) = fun p : ℕ × ℕ ↦
      combinedCMCost a γ * (if p.2 ≤ τ then γ ^ (p.1 + p.2) else 0) +
        combinedPMCost a γ * (if τ < p.2 then γ ^ (p.1 + τ) else 0) := by
    ext p; dsimp [tbmSingleCycleCost]; by_cases h : p.2 ≤ τ
    · simp [h, not_lt.mpr h, mul_comm]
    · have hlt : τ < p.2 := not_le.mp h; simp [h, hlt, min_eq_right hlt.le, mul_comm]
  rw [hpt, integral_add
    ((integrable_indicatorPow a hγ₀ hγ₁ (· ≤ τ) (fun p ↦ p.1 + p.2)).const_mul _)
    ((integrable_indicatorPow a hγ₀ hγ₁ (τ < ·) (fun p ↦ p.1 + τ)).const_mul _),
    integral_const_mul, integral_const_mul, ← tbmCMDiscountWeight_def, ← tbmPMDiscountWeight_def]

/-- Decomposition of the single-cycle discount expectation $\mathbb{E}[\gamma^{L_0}]$. -/
theorem integral_pow_tbmCycleLength_zero (a : AssetDegradation) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) (τ : ℕ) : ∫ ω, γ ^ tbmCycleLength a τ 0 ω ∂(tbmTrajMeasure a) =
      γ ^ (a.cmDuration : ℕ) * tbmCMDiscountWeight a γ τ +
        γ ^ (a.pmDuration : ℕ) * tbmPMDiscountWeight a γ τ := by
  rw [integral_pow_tbmCycleLength_zero_eq]
  have hpt : (fun p : ℕ × ℕ ↦ γ ^ tbmSingleCycleLength a τ p) = fun p : ℕ × ℕ ↦
      γ ^ (a.cmDuration : ℕ) * (if p.2 ≤ τ then γ ^ (p.1 + p.2) else 0) +
        γ ^ (a.pmDuration : ℕ) * (if τ < p.2 then γ ^ (p.1 + τ) else 0) := by
    ext p; dsimp [tbmSingleCycleLength]; by_cases h : p.2 ≤ τ
    · simp [h, not_lt.mpr h, pow_add, mul_comm]
    · have hlt : τ < p.2 := not_le.mp h; simp [h, hlt, min_eq_right hlt.le, pow_add, mul_comm]
  rw [hpt, integral_add
    ((integrable_indicatorPow a hγ₀ hγ₁ (· ≤ τ) (fun p ↦ p.1 + p.2)).const_mul _)
    ((integrable_indicatorPow a hγ₀ hγ₁ (τ < ·) (fun p ↦ p.1 + τ)).const_mul _),
    integral_const_mul, integral_const_mul, ← tbmCMDiscountWeight_def, ← tbmPMDiscountWeight_def]

/-- Regenerative fixed-point equation in $\min(T_m^{\mathrm{f}}, \tau)$ form for $\gamma < 1$. -/
theorem tbmDiscountedCost_eq_regenerative_min (a : AssetDegradation) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (τ : ℕ) : tbmDiscountedCost a γ τ =
      ∫ p, γ ^ (p.1 + min p.2 τ) *
          (if p.2 ≤ τ then combinedCMCost a γ + γ ^ (a.cmDuration : ℕ) * tbmDiscountedCost a γ τ
          else combinedPMCost a γ + γ ^ (a.pmDuration : ℕ) * tbmDiscountedCost a γ τ)
        ∂(tbmCycleLaw a) := by
  have hfp := discountedRenewalValue_eq_add_mul hγ₀ hγ₁
    (measurable_tbmCycleLength a τ) (measurable_tbmCycleCost a γ τ)
    (Filter.Eventually.of_forall fun ω ↦ one_le_tbmCycleLength a τ 0 ω)
    (integrable_tbmCycleCost a hγ₀ hγ₁.le τ 0)
    (iIndepFun_tbmCyclePair a γ τ) (identDistrib_tbmCyclePair a γ τ)
  rw [← tbmDiscountedCost_def, integral_tbmCycleCost_zero_eq,
    integral_pow_tbmCycleLength_zero_eq] at hfp
  have hint1 : Integrable (tbmSingleCycleCost a γ τ) (tbmCycleLaw a) :=
    integrable_of_bounded_cycleLaw _ (max (combinedCMCost a γ) (combinedPMCost a γ)) fun p ↦ by
      simpa [tbmSingleCycleCost] using abs_tbmCycleCost_le a hγ₀ hγ₁.le τ 0 (fun _ ↦ p)
  have hint2 : Integrable
      (fun p : ℕ × ℕ ↦ γ ^ tbmSingleCycleLength a τ p * tbmDiscountedCost a γ τ) (tbmCycleLaw a) :=
    (integrable_of_bounded_cycleLaw _ 1 fun p ↦ by
      rw [abs_of_nonneg (pow_nonneg hγ₀ _)]; exact pow_le_one₀ hγ₀ hγ₁.le).mul_const _
  rw [← integral_mul_const, ← integral_add hint1 hint2] at hfp
  refine hfp.trans (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_))
  dsimp [tbmSingleCycleCost, tbmSingleCycleLength]; split_ifs <;> rw [pow_add] <;> ring

/-- Regenerative fixed-point equation splitting $\{T_m^{\mathrm{f}} \le \tau\}$ and
$\{T_m^{\mathrm{f}} > \tau\}$ for $\gamma \in [0, 1)$. -/
theorem tbmDiscountedCost_eq_regenerative (a : AssetDegradation) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (τ : ℕ) : tbmDiscountedCost a γ τ =
      ∫ p, ((if p.2 ≤ τ then
          γ ^ (p.1 + p.2) * (combinedCMCost a γ + γ ^ (a.cmDuration : ℕ) * tbmDiscountedCost a γ τ)
        else 0) +
        (if τ < p.2 then
          γ ^ (p.1 + τ) * (combinedPMCost a γ + γ ^ (a.pmDuration : ℕ) * tbmDiscountedCost a γ τ)
        else 0)) ∂(tbmCycleLaw a) := by
  conv_lhs => rw [tbmDiscountedCost_eq_regenerative_min a hγ₀ hγ₁ τ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_); dsimp only
  by_cases h : p.2 ≤ τ
  · simp [h, not_lt.mpr h]
  · have hlt : τ < p.2 := not_le.mp h; simp [h, hlt, min_eq_right hlt.le]

/-- Denominator of the $\tau$-TBM closed-form discounted cost formula. -/
noncomputable def tbmDenominator (a : AssetDegradation) (γ : ℝ) (τ : ℕ) : ℝ :=
  1 - γ ^ (a.cmDuration : ℕ) * tbmCMDiscountWeight a γ τ -
    γ ^ (a.pmDuration : ℕ) * tbmPMDiscountWeight a γ τ
lemma tbmDenominator_def (a : AssetDegradation) (γ : ℝ) (τ : ℕ) : tbmDenominator a γ τ =
    1 - γ ^ (a.cmDuration : ℕ) * tbmCMDiscountWeight a γ τ -
      γ ^ (a.pmDuration : ℕ) * tbmPMDiscountWeight a γ τ := by rfl

/-- Strict positivity of the $\tau$-TBM closed-form denominator for $\gamma \in [0, 1)$. -/
theorem one_sub_tbmDiscountWeights_pos (a : AssetDegradation) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (τ : ℕ) : 0 < 1 - γ ^ (a.cmDuration : ℕ) * tbmCMDiscountWeight a γ τ -
      γ ^ (a.pmDuration : ℕ) * tbmPMDiscountWeight a γ τ := by
  have hpos := one_sub_integral_pow_pos_of_one_le (P := tbmTrajMeasure a) hγ₀ hγ₁
    (measurable_tbmCycleLength a τ 0)
    (Filter.Eventually.of_forall fun ω ↦ one_le_tbmCycleLength a τ 0 ω)
  rwa [integral_pow_tbmCycleLength_zero a hγ₀ hγ₁.le τ, sub_add_eq_sub_sub] at hpos

/-- `tbmDenominator a γ τ` is strictly positive whenever $\gamma \in [0, 1)$. -/
theorem tbmDenominator_pos (a : AssetDegradation) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (τ : ℕ) :
    0 < tbmDenominator a γ τ := by
  rw [tbmDenominator_def]; exact one_sub_tbmDiscountWeights_pos a hγ₀ hγ₁ τ

/-- Rearranged linear fixed-point identity isolating `tbmDiscountedCost a γ τ` for $\gamma < 1$. -/
theorem tbmDiscountedCost_mul_denom_eq (a : AssetDegradation) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (τ : ℕ) : tbmDiscountedCost a γ τ *
        (1 - γ ^ (a.cmDuration : ℕ) * tbmCMDiscountWeight a γ τ -
          γ ^ (a.pmDuration : ℕ) * tbmPMDiscountWeight a γ τ) =
      combinedCMCost a γ * tbmCMDiscountWeight a γ τ +
        combinedPMCost a γ * tbmPMDiscountWeight a γ τ := by
  have hfp := discountedRenewalValue_eq_add_mul hγ₀ hγ₁
    (measurable_tbmCycleLength a τ) (measurable_tbmCycleCost a γ τ)
    (Filter.Eventually.of_forall fun ω ↦ one_le_tbmCycleLength a τ 0 ω)
    (integrable_tbmCycleCost a hγ₀ hγ₁.le τ 0)
    (iIndepFun_tbmCyclePair a γ τ) (identDistrib_tbmCyclePair a γ τ)
  rw [← tbmDiscountedCost_def, integral_tbmCycleCost_zero a hγ₀ hγ₁.le τ,
    integral_pow_tbmCycleLength_zero a hγ₀ hγ₁.le τ] at hfp
  linarith

/-- Closed-form total expected discounted cost of the $\tau$-TBM policy for $\gamma \in [0, 1)$. -/
theorem tbmDiscountedCost_eq_div (a : AssetDegradation) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (τ : ℕ) : tbmDiscountedCost a γ τ =
      (combinedCMCost a γ * tbmCMDiscountWeight a γ τ +
        combinedPMCost a γ * tbmPMDiscountWeight a γ τ) /
      (1 - γ ^ (a.cmDuration : ℕ) * tbmCMDiscountWeight a γ τ -
        γ ^ (a.pmDuration : ℕ) * tbmPMDiscountWeight a γ τ) :=
  eq_div_of_mul_eq (one_sub_tbmDiscountWeights_pos a hγ₀ hγ₁ τ).ne'
    (tbmDiscountedCost_mul_denom_eq a hγ₀ hγ₁ τ)

/-! ### Subsection 3: Boundary sharpness and divergence witnesses at $\gamma = 1$ -/

/-- At $\gamma = 1$, the $\tau$-TBM closed-form denominator vanishes identically for every
`AssetDegradation` and every maintenance deadline $\tau \in \mathbb{N}$. -/
theorem tbmDenominator_one_eq_zero (a : AssetDegradation) (τ : ℕ) :
    1 - (1 : ℝ) ^ (a.cmDuration : ℕ) * tbmCMDiscountWeight a 1 τ -
      (1 : ℝ) ^ (a.pmDuration : ℕ) * tbmPMDiscountWeight a 1 τ = 0 := by
  have hsum : tbmCMDiscountWeight a 1 τ + tbmPMDiscountWeight a 1 τ = 1 := by
    simpa using (integral_pow_tbmCycleLength_zero a zero_le_one le_rfl τ).symm
  simp only [one_pow, one_mul]; linarith

@[simp, grind =] lemma tbmDenominator_one (a : AssetDegradation) (τ : ℕ) :
    tbmDenominator a 1 τ = 0 := by rw [tbmDenominator_def]; exact tbmDenominator_one_eq_zero a τ

private lemma not_summable_tbmTerm_at_one_of_pos (a : AssetDegradation)
    (hpm : 0 < combinedPMCost a 1) (hcm : 0 < combinedCMCost a 1) (τ : ℕ) (ω : ℕ → ℕ × ℕ) :
    ¬ Summable fun k : ℕ ↦
      (1 : ℝ) ^ discountedRenewalEpoch (tbmCycleLength a τ) k ω * tbmCycleCost a 1 τ k ω := by
  intro hsum
  have hc : 0 < min (combinedCMCost a 1) (combinedPMCost a 1) := lt_min hcm hpm
  have hge : ∀ k : ℕ, min (combinedCMCost a 1) (combinedPMCost a 1) ≤
      (1 : ℝ) ^ discountedRenewalEpoch (tbmCycleLength a τ) k ω * tbmCycleCost a 1 τ k ω := by
    intro k; simp only [one_pow, one_mul, tbmCycleCost_apply]
    split_ifs; exacts [min_le_left _ _, min_le_right _ _]
  linarith [ge_of_tendsto hsum.tendsto_atTop_zero (Filter.Eventually.of_forall hge)]

/-- On `twoAssetWitness.assets 0`, the infinite $\tau$-TBM discounted renewal series at $\gamma = 1$
diverges along every trajectory $\omega$ and for every $\tau \in \mathbb{N}$. -/
theorem not_summable_tbmTerm_at_one (τ : ℕ) (ω : ℕ → ℕ × ℕ) :
    ¬ Summable fun k : ℕ ↦
      (1 : ℝ) ^ discountedRenewalEpoch (tbmCycleLength (twoAssetWitness.assets 0) τ) k ω *
        tbmCycleCost (twoAssetWitness.assets 0) 1 τ k ω := by
  let a0 := twoAssetWitness.assets 0
  have hpm_c : a0.pmCost = 1 := rfl; have hcm_c : a0.cmCost = 4 := rfl
  have hdt_c : a0.dtCost = 1 := rfl
  have hpm_d : (a0.pmDuration : ℕ) = 1 := rfl; have hcm_d : (a0.cmDuration : ℕ) = 2 := rfl
  refine not_summable_tbmTerm_at_one_of_pos a0 ?_ ?_ τ ω
  · rw [combinedPMCost_one, hpm_c, hdt_c, hpm_d]; norm_num
  · rw [combinedCMCost_one, hcm_c, hdt_c, hcm_d]; norm_num

/-! ### Subsection 4: Vanishing-discount average-cost limit as $\gamma \to 1^-$ -/

/-- Expected undiscounted single-cycle maintenance cost under `tbmCycleLaw a`. -/
noncomputable def tbmExpectedUndiscountedCycleCost (a : AssetDegradation) (τ : ℕ) : ℝ :=
  ∫ p, (if p.2 ≤ τ then combinedCMCost a 1 else combinedPMCost a 1) ∂(tbmCycleLaw a)
lemma tbmExpectedUndiscountedCycleCost_def (a : AssetDegradation) (τ : ℕ) :
    tbmExpectedUndiscountedCycleCost a τ =
      ∫ p, (if p.2 ≤ τ then combinedCMCost a 1 else combinedPMCost a 1) ∂(tbmCycleLaw a) := by rfl

/-- Reduction of `tbmExpectedUndiscountedCycleCost` to `a.residualLifetimePMF.toMeasure`. -/
theorem tbmExpectedUndiscountedCycleCost_eq_residual (a : AssetDegradation) (τ : ℕ) :
    tbmExpectedUndiscountedCycleCost a τ =
      ∫ m, (if m ≤ τ then combinedCMCost a 1 else combinedPMCost a 1)
        ∂a.residualLifetimePMF.toMeasure := by
  rw [tbmExpectedUndiscountedCycleCost_def, tbmCycleLaw_def]
  simpa using MeasureTheory.integral_fun_snd (μ := a.timeToAlertPMF.toMeasure)
    (fun m : ℕ ↦ if m ≤ τ then combinedCMCost a 1 else combinedPMCost a 1)

/-- Expected single-cycle renewal duration under `tbmCycleLaw a`. -/
noncomputable def tbmExpectedCycleLength (a : AssetDegradation) (τ : ℕ) : ℝ :=
  ∫ p, ((p.1 + min p.2 τ +
    if p.2 ≤ τ then (a.cmDuration : ℕ) else (a.pmDuration : ℕ) : ℕ) : ℝ) ∂(tbmCycleLaw a)
lemma tbmExpectedCycleLength_def (a : AssetDegradation) (τ : ℕ) : tbmExpectedCycleLength a τ =
    ∫ p, ((p.1 + min p.2 τ +
      if p.2 ≤ τ then (a.cmDuration : ℕ) else (a.pmDuration : ℕ) : ℕ) : ℝ) ∂(tbmCycleLaw a) := by
  rfl

/-- Long-run average cost criterion for a single-asset $\tau$-TBM policy. -/
noncomputable def tbmAverageCost (a : AssetDegradation) (τ : ℕ) : ℝ :=
  tbmExpectedUndiscountedCycleCost a τ / tbmExpectedCycleLength a τ
lemma tbmAverageCost_def (a : AssetDegradation) (τ : ℕ) :
    tbmAverageCost a τ = tbmExpectedUndiscountedCycleCost a τ / tbmExpectedCycleLength a τ := by
  rfl

private lemma integrable_tbmSingleCycleLength_of_timeToAlert (a : AssetDegradation) (τ : ℕ)
    (hint : Integrable (fun n : ℕ ↦ (n : ℝ)) a.timeToAlertPMF.toMeasure) :
    Integrable (fun p : ℕ × ℕ ↦ (tbmSingleCycleLength a τ p : ℝ)) (tbmCycleLaw a) := by
  have hfst : Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) (tbmCycleLaw a) := by
    rw [tbmCycleLaw_def]; exact hint.comp_fst a.residualLifetimePMF.toMeasure
  let rest : ℕ × ℕ → ℝ := fun p ↦
    ((min p.2 τ + if p.2 ≤ τ then (a.cmDuration : ℕ) else (a.pmDuration : ℕ) : ℕ) : ℝ)
  have hrest : Integrable rest (tbmCycleLaw a) :=
    integrable_of_bounded_cycleLaw rest
      ((τ + max (a.cmDuration : ℕ) (a.pmDuration : ℕ) : ℕ) : ℝ) fun p ↦ by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr (Nat.add_le_add (min_le_right p.2 τ)
          (by split_ifs; exacts [le_max_left _ _, le_max_right _ _]))
  have heq : (fun p : ℕ × ℕ ↦ (tbmSingleCycleLength a τ p : ℝ)) = fun p ↦ (p.1 : ℝ) + rest p := by
    ext p; simp [tbmSingleCycleLength, rest, Nat.cast_add, add_assoc]
  rw [heq]; exact hfst.add hrest
private lemma tendsto_integral_tbmSingleCycleCost_nhdsLT_one (a : AssetDegradation) (τ : ℕ) :
    Tendsto (fun γ : ℝ ↦ ∫ p, tbmSingleCycleCost a γ τ p ∂(tbmCycleLaw a))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (tbmExpectedUndiscountedCycleCost a τ)) := by
  let B : ℝ := max (combinedCMCost a 1) (combinedPMCost a 1)
  have hmeas : ∀ᶠ γ : ℝ in nhdsWithin 1 (Set.Iio 1),
      AEStronglyMeasurable (tbmSingleCycleCost a γ τ) (tbmCycleLaw a) :=
    Filter.Eventually.of_forall fun γ ↦
      (measurable_of_countable (tbmSingleCycleCost a γ τ)).aestronglyMeasurable
  have hbound : ∀ᶠ γ : ℝ in nhdsWithin 1 (Set.Iio 1),
      ∀ᵐ p ∂(tbmCycleLaw a), ‖tbmSingleCycleCost a γ τ p‖ ≤ B := by
    refine Filter.Eventually.mono (Ioo_mem_nhdsLT one_pos) fun γ hγ ↦
      Filter.Eventually.of_forall fun p ↦ ?_
    rw [Real.norm_eq_abs]
    have h1 : |tbmSingleCycleCost a γ τ p| ≤ max (combinedCMCost a γ) (combinedPMCost a γ) := by
      simpa [tbmSingleCycleCost] using abs_tbmCycleCost_le a hγ.1.le hγ.2.le τ 0 (fun _ ↦ p)
    exact h1.trans (max_le_max (combinedCMCost_mono a hγ.1.le hγ.2.le)
      (combinedPMCost_mono a hγ.1.le hγ.2.le))
  have hlim_pt : ∀ᵐ p ∂(tbmCycleLaw a),
      Tendsto (fun γ : ℝ ↦ tbmSingleCycleCost a γ τ p) (nhdsWithin 1 (Set.Iio 1))
        (nhds (if p.2 ≤ τ then combinedCMCost a 1 else combinedPMCost a 1)) := by
    refine Filter.Eventually.of_forall fun p ↦ ?_
    have hcont_cm : Continuous fun γ : ℝ ↦ combinedCMCost a γ := by
      simp only [funext (combinedCMCost_def a)]; fun_prop
    have hcont_pm : Continuous fun γ : ℝ ↦ combinedPMCost a γ := by
      simp only [funext (combinedPMCost_def a)]; fun_prop
    have hcont : Continuous fun γ : ℝ ↦ tbmSingleCycleCost a γ τ p :=
      (continuous_pow (p.1 + min p.2 τ)).mul (by split_ifs; exacts [hcont_cm, hcont_pm])
    have hval : tbmSingleCycleCost a 1 τ p =
        if p.2 ≤ τ then combinedCMCost a 1 else combinedPMCost a 1 := by simp [tbmSingleCycleCost]
    rw [← hval]; exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [tbmExpectedUndiscountedCycleCost_def]
  exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) hmeas hbound
    (integrable_const B) hlim_pt

/-- **Vanishing-Discount Average-Cost Limit**: whenever the expected time until alert is finite,
$(1 - \gamma) J(\tau)$ converges to `tbmAverageCost a τ` as $\gamma \to 1^-$. -/
theorem tendsto_one_sub_mul_tbmDiscountedCost (a : AssetDegradation) (τ : ℕ)
    (hint : Integrable (fun n : ℕ ↦ (n : ℝ)) a.timeToAlertPMF.toMeasure) :
    Tendsto (fun γ ↦ (1 - γ) * tbmDiscountedCost a γ τ)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (tbmAverageCost a τ)) := by
  have hLint_traj : Integrable (fun ω : ℕ → ℕ × ℕ ↦ (tbmCycleLength a τ 0 ω : ℝ))
      (tbmTrajMeasure a) := (hasLaw_eval_tbmTrajMeasure a 0).integrable_comp
    (integrable_tbmSingleCycleLength_of_timeToAlert a τ hint)
  have hlen_eq : ∫ ω, (tbmCycleLength a τ 0 ω : ℝ) ∂(tbmTrajMeasure a) =
      tbmExpectedCycleLength a τ := by
    rw [tbmExpectedCycleLength_def]
    exact integral_comp_zero_tbmTrajMeasure a (fun p ↦ (tbmSingleCycleLength a τ p : ℝ))
  have hden_lim : Tendsto
      (fun γ : ℝ ↦ (1 - γ) * 1 / (1 - ∫ ω, γ ^ tbmCycleLength a τ 0 ω ∂(tbmTrajMeasure a)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (1 / tbmExpectedCycleLength a τ)) := by
    rw [← hlen_eq]
    exact tendsto_one_sub_mul_div_one_sub_integral_pow (measurable_tbmCycleLength a τ 0)
      (Filter.Eventually.of_forall fun ω ↦ one_le_tbmCycleLength a τ 0 ω) hLint_traj 1
  have hprod := (tendsto_integral_tbmSingleCycleCost_nhdsLT_one a τ).mul hden_lim
  rw [mul_one_div, ← tbmAverageCost_def] at hprod
  refine hprod.congr' (Filter.Eventually.mono (Ioo_mem_nhdsLT one_pos) fun γ hγ ↦ ?_); dsimp only
  have hdiv := discountedRenewalValue_eq_div hγ.1.le hγ.2
    (measurable_tbmCycleLength a τ) (measurable_tbmCycleCost a γ τ)
    (Filter.Eventually.of_forall fun ω ↦ one_le_tbmCycleLength a τ 0 ω)
    (integrable_tbmCycleCost a hγ.1.le hγ.2.le τ 0)
    (iIndepFun_tbmCyclePair a γ τ) (identDistrib_tbmCyclePair a γ τ)
  rw [tbmDiscountedCost_def, hdiv, integral_tbmCycleCost_zero_eq]; ring

/-! ### Subsection 5: Finite-grid optimal $\tau^*$ and TMH deadline connection -/

private lemma exists_tbmOptimalDeadlineIn (a : AssetDegradation) (γ : ℝ) (K : ℕ) :
    ∃ τ ∈ Finset.range (K + 1),
      ∀ τ' ∈ Finset.range (K + 1), tbmDiscountedCost a γ τ ≤ tbmDiscountedCost a γ τ' :=
  Finset.exists_min_image (Finset.range (K + 1)) (tbmDiscountedCost a γ)
    Finset.nonempty_range_add_one

/-- Optimal maintenance deadline $\tau^* \in \{0, \dots, K\}$ minimizing `tbmDiscountedCost`. -/
noncomputable def tbmOptimalDeadlineIn (a : AssetDegradation) (γ : ℝ) (K : ℕ) : ℕ :=
  (exists_tbmOptimalDeadlineIn a γ K).choose
/-- `tbmOptimalDeadlineIn a γ K` belongs to `Finset.range (K + 1)`. -/
theorem tbmOptimalDeadlineIn_mem_range (a : AssetDegradation) (γ : ℝ) (K : ℕ) :
    tbmOptimalDeadlineIn a γ K ∈ Finset.range (K + 1) :=
  (exists_tbmOptimalDeadlineIn a γ K).choose_spec.1
/-- `tbmOptimalDeadlineIn a γ K` is bounded above by the grid horizon $K$. -/
theorem tbmOptimalDeadlineIn_le (a : AssetDegradation) (γ : ℝ) (K : ℕ) :
    tbmOptimalDeadlineIn a γ K ≤ K :=
  Nat.lt_succ_iff.mp (Finset.mem_range.mp (tbmOptimalDeadlineIn_mem_range a γ K))
@[simp, grind =] lemma tbmOptimalDeadlineIn_zero (a : AssetDegradation) (γ : ℝ) :
    tbmOptimalDeadlineIn a γ 0 = 0 := by have hle := tbmOptimalDeadlineIn_le a γ 0; omega

/-- Optimality of `tbmOptimalDeadlineIn a γ K` across $\tau \in \mathrm{Finset.range}(K + 1)$. -/
theorem tbmDiscountedCost_tbmOptimalDeadlineIn_le (a : AssetDegradation) (γ : ℝ) {K τ : ℕ}
    (hτ : τ ∈ Finset.range (K + 1)) :
    tbmDiscountedCost a γ (tbmOptimalDeadlineIn a γ K) ≤ tbmDiscountedCost a γ τ :=
  (exists_tbmOptimalDeadlineIn a γ K).choose_spec.2 τ hτ
/-- Inequality-bound form of `tbmDiscountedCost_tbmOptimalDeadlineIn_le` for $\tau \le K$. -/
theorem tbmDiscountedCost_tbmOptimalDeadlineIn_le_of_le (a : AssetDegradation) (γ : ℝ) {K τ : ℕ}
    (hτ : τ ≤ K) : tbmDiscountedCost a γ (tbmOptimalDeadlineIn a γ K) ≤ tbmDiscountedCost a γ τ :=
  tbmDiscountedCost_tbmOptimalDeadlineIn_le a γ (Finset.mem_range.mpr (Nat.lt_succ_of_le hτ))
/-- Attainment of the grid minimum over `Finset.range (K + 1)`. -/
theorem tbmDiscountedCost_tbmOptimalDeadlineIn_eq_inf' (a : AssetDegradation) (γ : ℝ) (K : ℕ) :
    tbmDiscountedCost a γ (tbmOptimalDeadlineIn a γ K) =
      (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one (tbmDiscountedCost a γ) :=
  le_antisymm (Finset.le_inf' Finset.nonempty_range_add_one _ fun _ hτ ↦
      tbmDiscountedCost_tbmOptimalDeadlineIn_le a γ hτ)
    (Finset.inf'_le _ (tbmOptimalDeadlineIn_mem_range a γ K))
/-- Bounds on `tmhDeadline t tAlert (tbmOptimalDeadlineIn a γ K)`. -/
theorem tmhDeadline_tbmOptimalDeadlineIn_bounds (a : AssetDegradation) (γ : ℝ) (K t tAlert : ℕ) :
    t ≤ tmhDeadline t tAlert (tbmOptimalDeadlineIn a γ K) ∧
      tAlert + 1 ≤ tmhDeadline t tAlert (tbmOptimalDeadlineIn a γ K) ∧
      tmhDeadline t tAlert (tbmOptimalDeadlineIn a γ K) ≤ max t (tAlert + K + 1) := by
  have hK := tbmOptimalDeadlineIn_le a γ K
  refine ⟨le_tmhDeadline _ _ _,
    le_trans (by omega) (alert_add_le_tmhDeadline t tAlert (tbmOptimalDeadlineIn a γ K)), ?_⟩
  rw [tmhDeadline_def]; exact max_le_max le_rfl (by omega)
/-- Connection between `tbmOptimalDeadlineIn`, `tmhMachineDeadline`, and `tmhAction` on alerts. -/
theorem tmhMachineDeadline_alert_tbmOptimalDeadlineIn {M : ℕ} (net : MaintenanceNetwork M)
    (o : ObsState M) (t K : ℕ) (alertTime : Fin M → ℕ) (γ : ℝ) {m : Fin M}
    (halert : o.phase m = .alert) :
    tmhMachineDeadline o t alertTime (fun i ↦ tbmOptimalDeadlineIn (net.assets i) γ K) m =
      tmhDeadline t (alertTime m) (tbmOptimalDeadlineIn (net.assets m) γ K) ∧
      tmhAction net o t alertTime
        (fun i ↦ tbmOptimalDeadlineIn (net.assets i) γ K) γ ∈ obsAdmissibleActions o :=
  ⟨by rw [tmhMachineDeadline_def, halert], tmhAction_mem_obsAdmissibleActions net o t alertTime _ γ⟩

/-! ### Subsection 6: Concrete non-vacuity evaluations on `twoAssetWitness.assets 0` -/

private lemma timeToAlertPMF_twoAssetWitness_zero_succ (k : ℕ) :
    ((twoAssetWitness.assets 0).timeToAlertPMF (k + 1)).toReal =
      (1 / 5 : ℝ) * (4 / 5 : ℝ) ^ k := by
  let a0 := twoAssetWitness.assets 0
  have h0lt : 0 < (a0.healthyStates : ℕ) + (a0.alertStates : ℕ) := by decide
  let P : Fin 1 → PMF ℕ+ := fun i ↦ a0.stepLaw ⟨i.1, by have hi : i.1 < 1 := i.2; omega⟩
  have hpmf : a0.timeToAlertPMF = finSumPNatPMF P := rfl; let kp : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
  have h1 : finSumPNatPMF P (k + 1) = P 0 kp := by
    rw [finSumPNatPMF_succ_apply]
    have htail : ∀ n ∈ Finset.Icc 1 (k + 1),
        (P 0).map PNat.val n * finSumPNatPMF (fun i : Fin 0 ↦ P i.succ) (k + 1 - n) =
          if n = k + 1 then (P 0).map PNat.val (k + 1) else 0 := by
      intro n hn; rw [finSumPNatPMF_zero, PMF.pure_apply]
      have hle : n ≤ k + 1 := (Finset.mem_Icc.mp hn).2
      by_cases heq : n = k + 1
      · subst heq; simp
      · simp [heq, show k + 1 - n ≠ 0 by omega]
    have hmem : k + 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, le_rfl⟩
    simp only [Finset.sum_congr rfl htail, Finset.sum_ite_eq', hmem, ↓reduceIte]
    exact a0.stepNatPMF_pnat ⟨0, h0lt⟩ kp
  have hp : (1 / 5 : ℝ) ∈ Set.Ioo 0 1 := Set.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩
  have hlaw : P 0 = geometricPNatPMF hp := rfl
  rw [hpmf, h1, hlaw, geometricPNatPMF_apply hp]
  have hsub : kp.1 - 1 = k := Nat.add_sub_cancel k 1
  rw [hsub, show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num]
  exact ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) k))

/-- Exact evaluation of `tbmCMDiscountWeight`, `tbmPMDiscountWeight`, `tbmDenominator`, and
`tbmDiscountedCost` on `twoAssetWitness.assets 0` at $\gamma = 1 / 2$ and $\tau = 0$. -/
theorem tbmDiscountedCost_twoAssetWitness_zero :
    tbmCMDiscountWeight (twoAssetWitness.assets 0) (1 / 2) 0 = 0 ∧
      tbmPMDiscountWeight (twoAssetWitness.assets 0) (1 / 2) 0 = 1 / 6 ∧
      tbmDenominator (twoAssetWitness.assets 0) (1 / 2) 0 = 11 / 12 ∧
      0 < tbmDenominator (twoAssetWitness.assets 0) (1 / 2) 0 ∧
      tbmDiscountedCost (twoAssetWitness.assets 0) (1 / 2) 0 = 4 / 11 ∧
      0 < tbmDiscountedCost (twoAssetWitness.assets 0) (1 / 2) 0 ∧
      tbmDiscountedCost (twoAssetWitness.assets 0) (1 / 2) 0 < 1 := by
  let a0 := twoAssetWitness.assets 0
  have hnull0 : a0.residualLifetimePMF.toMeasure ({0} : Set ℕ) = 0 := by
    rw [PMF.toMeasure_apply_singleton _ 0 MeasurableSet.of_discrete]
    exact a0.residualLifetimePMF_apply_zero
  have hae_pos : ∀ᵐ m ∂a0.residualLifetimePMF.toMeasure, 0 < m := by
    rw [ae_iff]; convert hnull0 using 2; ext m; simp
  have hcm_res : (∫ m, (if m ≤ 0 then (1 / 2 : ℝ) ^ m else 0)
      ∂a0.residualLifetimePMF.toMeasure) = 0 := by
    rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ))
      (by filter_upwards [hae_pos] with m hm; simp [not_le.mpr hm])]; simp
  have hpm_res : (∫ m, (if 0 < m then (1 / 2 : ℝ) ^ 0 else 0)
      ∂a0.residualLifetimePMF.toMeasure) = 1 := by
    rw [integral_congr_ae (g := fun _ ↦ (1 : ℝ))
      (by filter_upwards [hae_pos] with m hm; simp [hm])]; simp
  have halert_int : Integrable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) a0.timeToAlertPMF.toMeasure :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun n ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by norm_num) n)]
        exact pow_le_one₀ (by norm_num) (by norm_num))
  have halert_val : (∫ n, (1 / 2 : ℝ) ^ n ∂a0.timeToAlertPMF.toMeasure) = 1 / 6 := by
    rw [PMF.integral_eq_tsum _ _ halert_int]
    have hsum : Summable fun n : ℕ ↦ (a0.timeToAlertPMF n).toReal • (1 / 2 : ℝ) ^ n := by
      refine Summable.of_norm_bounded (g := fun n ↦ (1 / 2 : ℝ) ^ n)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun n ↦ ?_
      rw [smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (by norm_num) n))]
      exact mul_le_of_le_one_left (pow_nonneg (by norm_num) n)
        (ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using PMF.coe_le_one a0.timeToAlertPMF n))
    rw [hsum.tsum_eq_zero_add, a0.timeToAlertPMF_apply_zero, ENNReal.toReal_zero, zero_smul,
      zero_add]
    have hterm : (fun k : ℕ ↦ (a0.timeToAlertPMF (k + 1)).toReal • (1 / 2 : ℝ) ^ (k + 1)) =
        fun k : ℕ ↦ (1 / 10 : ℝ) * (2 / 5 : ℝ) ^ k := by
      ext k; rw [smul_eq_mul, timeToAlertPMF_twoAssetWitness_zero_succ k, pow_succ,
        ← mul_assoc, mul_assoc (1 / 5 : ℝ), ← mul_pow]; norm_num; ring
    rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hcm_w : tbmCMDiscountWeight a0 (1 / 2) 0 = 0 := by
    rw [tbmCMDiscountWeight_eq_mul, hcm_res, mul_zero]
  have hpm_w : tbmPMDiscountWeight a0 (1 / 2) 0 = 1 / 6 := by
    rw [tbmPMDiscountWeight_eq_mul, halert_val, hpm_res, mul_one]
  have hpmdur : (a0.pmDuration : ℕ) = 1 := rfl
  have hpm_c : a0.pmCost = 1 := rfl; have hdt_c : a0.dtCost = 1 := rfl
  have hden : tbmDenominator a0 (1 / 2) 0 = 11 / 12 := by
    rw [tbmDenominator_def, hcm_w, hpm_w, hpmdur]; norm_num
  have hpmcost : combinedPMCost a0 (1 / 2) = 2 := by
    rw [combinedPMCost_def, hpmdur, hpm_c, hdt_c]; norm_num
  have hcost : tbmDiscountedCost a0 (1 / 2) 0 = 4 / 11 := by
    rw [tbmDiscountedCost_eq_div a0 (by norm_num) (by norm_num) 0, ← tbmDenominator_def,
      hden, hcm_w, hpm_w, hpmcost]; norm_num
  exact ⟨hcm_w, hpm_w, hden, by linarith, hcost, by linarith, by linarith⟩

private lemma integrable_natCast_toMeasure_of_summable {p : PMF ℕ}
    (hsum : Summable fun n : ℕ ↦ (n : ℝ) * (p n).toReal) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) p.toMeasure := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  change (∫⁻ n : ℕ, ‖(n : ℝ)‖ₑ ∂p.toMeasure) < ⊤; rw [lintegral_countable']
  have heq : (∑' n : ℕ, ‖(n : ℝ)‖ₑ * p.toMeasure {n}) =
      ∑' n : ℕ, ENNReal.ofReal ((n : ℝ) * (p n).toReal) := tsum_congr fun n ↦ by
    rw [PMF.toMeasure_apply_singleton _ n MeasurableSet.of_discrete,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg n),
      ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_toReal (PMF.apply_ne_top p n)]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg) hsum]
  exact ENNReal.ofReal_lt_top

/-- Non-vacuity of the vanishing-discount integrability hypothesis on `twoAssetWitness.assets 0`. -/
theorem integrable_timeToAlert_twoAssetWitness_zero :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (twoAssetWitness.assets 0).timeToAlertPMF.toMeasure := by
  refine integrable_natCast_toMeasure_of_summable ?_; rw [← _root_.summable_nat_add_iff 1]
  have h1 : Summable fun k : ℕ ↦ (k : ℝ) * (4 / 5 : ℝ) ^ k := by
    simpa only [pow_one] using
      summable_pow_mul_geometric_of_norm_lt_one 1 (r := (4 / 5 : ℝ)) (by norm_num)
  have h2 : Summable fun k : ℕ ↦ (4 / 5 : ℝ) ^ k :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine ((h1.add h2).mul_left (1 / 5 : ℝ)).congr fun k ↦ ?_
  rw [timeToAlertPMF_twoAssetWitness_zero_succ k]; push_cast; ring

/-! ### Subsection 7: Finite-horizon truncation threshold bounds -/

/-- Logarithmic horizon threshold for DTMPA network evaluation with truncation error $< \xi$. -/
theorem abs_discountedPolicyCost_sub_finiteHorizon_lt_of_log_lt {M : ℕ}
    (net : MaintenanceNetwork M) (π : HistoryPolicy net) {γ ξ : ℝ}
    (hB : 0 < networkCostBound net) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hξ : 0 < ξ)
    (s₀ : NetworkState net) {T : ℕ}
    (hT : Real.log (ξ * (1 - γ) / networkCostBound net) / Real.log γ - 1 < (T : ℝ)) :
    |discountedPolicyCost net π γ s₀ -
        ∫ ω, finiteHorizonPathCost net γ T ω ∂(policyTrajMeasure net π s₀)| < ξ :=
  (abs_discountedPolicyCost_sub_finiteHorizon_le net π hγ₀.le hγ₁ s₀ T).trans_lt
    (pow_div_one_sub_lt_of_log_lt hγ₀ hγ₁ hB hξ hT)

/-- Expected finite-cycle truncation error bound for `tbmDiscountedCost` after $T + 1$ cycles. -/
theorem abs_tbmDiscountedCost_sub_partialSum_le (a : AssetDegradation) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (τ T : ℕ) :
    |tbmDiscountedCost a γ τ -
        ∫ ω, discountedRenewalPartialSum γ (tbmCycleLength a τ) (tbmCycleCost a γ τ) (T + 1) ω
          ∂(tbmTrajMeasure a)| ≤
      max (combinedCMCost a γ) (combinedPMCost a γ) * γ ^ (T + 1) / (1 - γ) :=
  abs_discountedRenewalValue_sub_integral_partialSum_le hγ₀ hγ₁
    (measurable_tbmCycleLength a τ) (measurable_tbmCycleCost a γ τ)
    (Filter.Eventually.of_forall fun ω k ↦ one_le_tbmCycleLength a τ k ω)
    (fun k ω ↦ abs_tbmCycleCost_le a hγ₀ hγ₁.le τ k ω) T

/-- Logarithmic cycle-horizon threshold ensuring $(T + 1)$-cycle truncation error $< \xi$. -/
theorem abs_tbmDiscountedCost_sub_partialSum_lt_of_log_lt (a : AssetDegradation) {γ ξ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (τ : ℕ)
    (hB : 0 < max (combinedCMCost a γ) (combinedPMCost a γ)) (hξ : 0 < ξ) {T : ℕ}
    (hT : Real.log (ξ * (1 - γ) / max (combinedCMCost a γ) (combinedPMCost a γ)) /
        Real.log γ - 1 < (T : ℝ)) :
    |tbmDiscountedCost a γ τ -
        ∫ ω, discountedRenewalPartialSum γ (tbmCycleLength a τ) (tbmCycleCost a γ τ) (T + 1) ω
          ∂(tbmTrajMeasure a)| < ξ :=
  (abs_tbmDiscountedCost_sub_partialSum_le a hγ₀.le hγ₁ τ T).trans_lt
    (pow_div_one_sub_lt_of_log_lt hγ₀ hγ₁ hB hξ hT)

/-- Concrete verification of `0 < networkCostBound twoAssetWitness` (`= 6`). -/
theorem networkCostBound_twoAssetWitness_pos :
    networkCostBound twoAssetWitness = 6 ∧ 0 < networkCostBound twoAssetWitness := by
  let a := twoAssetWitness.assets
  have hcm0 : (a 0).cmCost = 4 := rfl; have hpm0 : (a 0).pmCost = 1 := rfl
  have hcm1 : (a 1).cmCost = 4 := rfl; have hpm1 : (a 1).pmCost = 1 := rfl
  have hdt0 : (a 0).dtCost = 1 := rfl; have hdt1 : (a 1).dtCost = 1 := rfl
  have heq : networkCostBound twoAssetWitness = 6 := by
    rw [networkCostBound_def, Fin.sum_univ_two, hdt0, hdt1]
    have hsup : (Finset.univ.sup fun m : Fin 2 ↦ max (a m).cmCost (a m).pmCost) = 4 := by
      refine le_antisymm (Finset.sup_le fun m _ ↦ ?_) ?_
      · revert m
        exact Fin.forall_fin_two.mpr ⟨by rw [hcm0, hpm0]; norm_num, by rw [hcm1, hpm1]; norm_num⟩
      · have h0 := Finset.le_sup (f := fun m : Fin 2 ↦ max (a m).cmCost (a m).pmCost)
          (Finset.mem_univ (0 : Fin 2))
        rw [hcm0, hpm0] at h0; exact le_trans (by norm_num) h0
    rw [hsup]; norm_num
  exact ⟨heq, by linarith⟩

end Papers.arxiv_2105_15119
end
