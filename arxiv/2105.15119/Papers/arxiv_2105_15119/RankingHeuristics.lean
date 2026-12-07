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

public import Papers.arxiv_2105_15119.Model
public import Papers.arxiv_2105_15119.Trajectory

/-!
# Dynamic Traveling Maintainer Problem with Alerts: Ranking Heuristics

Formalization of the reactive and greedy $\mathbf{L}_1$ asset-ranking heuristics of da Costa et al.
(`arXiv:2105.15119v2`), including the failure-time `(F)`, travel-time `(T)`, and cost-savings `(C)`
criteria, lexicographic multi-criterion asset selection, admissible observable history-policy lifts,
structural comparison theorems, and concrete witnesses on `twoAssetWitness`, proved under standard
Lean axioms.

## Main declarations

- `RankingCriterion`, `ftcOrder`, `estimatedFailureTime`, `meanResidualLifetime`,
  `assetEstimatedFailureTime`, `travelProximityScore`, `economicRiskScore`: criterion tags, `[F, T,
  C]` order, per-asset criterion scores, and nonnegativity/lower bounds.
- `reactiveCandidates`, `greedyCandidates`, `heuristicCandidates`,
  `reactiveCandidates_subset_greedyCandidates`: candidate asset sets for reactive vs. greedy.
- `criterionKey`, `criterionBetter`, `assetRankedLe`, `selectRankedAsset`: lexicographic comparison
  along any `List RankingCriterion` with deterministic tie-breaking and unique top selection.
- `rankingHeuristicAction`, `reactiveAction`, `greedyAction`, `rankingHeuristicPolicy`,
  `reactivePolicy`, `greedyPolicy`: action dispatch and `HistoryPolicy` lifts, together with
  admissibility, observable measurability, $\mathbf{L}_1$ eligibility, structural theorems
  (`reactiveAction_eq_idle_of_no_failed`, `greedyAction_ne_idle_of_alert`,
  `greedy_prioritizes_failed_of_F_first`), and witnesses on `twoAssetWitness`.

## Source correspondence

In `solutions.tex` (`arXiv:2105.15119v2`):

- ``: `RankingCriterion`, `ftcOrder`, `estimatedFailureTime`,
  `meanResidualLifetime`, `travelProximityScore`, `economicRiskScore`, `reactiveCandidates`,
  `greedyCandidates`, `criterionBetter`, `assetRankedLe`, `selectRankedAsset`,
  `rankingHeuristicAction`, `reactivePolicy`, `greedyPolicy`,
  `greedy_prioritizes_failed_of_F_first`.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2105_15119

open ProbabilityTheory

/-! ### Subsection 1: Ranking criteria and per-asset score functions -/

/-- Single-criterion asset-ranking dimension: failure time `(F)`, travel proximity `(T)`, or
economic cost savings `(C)`. -/
inductive RankingCriterion : Type
  /-- Failure time `(F)`: failed assets precede alerted assets, ranked by
  $\tilde{T}_m^{\mathrm{f}}$. -/
  | failureTime
  /-- Travel time `(T)`: maintaining at `loc` precedes traveling, ranked by $\theta_{\ell,m}$. -/
  | travelTime
  /-- Cost savings `(C)`: higher immediate PM-over-CM benefit or CM downtime risk precedes lower. -/
  | costSavings
  deriving DecidableEq

/-- Canonical equivalence between `RankingCriterion` and `Fin 3`. -/
def RankingCriterion.equivFin3 : RankingCriterion ≃ Fin 3 where
  toFun | .failureTime => 0 | .travelTime => 1 | .costSavings => 2
  invFun | ⟨0, _⟩ => .failureTime | ⟨1, _⟩ => .travelTime | ⟨2, _⟩ => .costSavings
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite enumeration of the three ranking criteria. -/
instance instFintypeRankingCriterion : Fintype RankingCriterion :=
  Fintype.ofEquiv (Fin 3) RankingCriterion.equivFin3.symm
@[simp, grind =] lemma card_rankingCriterion : Fintype.card RankingCriterion = 3 := by
  simpa using Fintype.card_congr RankingCriterion.equivFin3

/-- Default lexicographic criterion order `[F, T, C]`. -/
def ftcOrder : List RankingCriterion := [.failureTime, .travelTime, .costSavings]
lemma ftcOrder_def : ftcOrder = [.failureTime, .travelTime, .costSavings] := by rfl

/-- Estimated failure time $\tilde{T}_m^{\mathrm{f}} = \max\{t, t_m^{\mathrm{a}} +
\mathbb{E}[T_m^{\mathrm{f}}]\}$ under criterion `(F)`. -/
def estimatedFailureTime (t lastAlertTime : ℕ) (meanResidual : ℝ) : ℝ :=
  max (t : ℝ) ((lastAlertTime : ℝ) + meanResidual)
lemma estimatedFailureTime_def (t lastAlertTime : ℕ) (meanResidual : ℝ) :
    estimatedFailureTime t lastAlertTime meanResidual =
      max (t : ℝ) ((lastAlertTime : ℝ) + meanResidual) := by rfl
@[simp, grind =] lemma estimatedFailureTime_apply (t lastAlertTime : ℕ) (meanResidual : ℝ) :
    estimatedFailureTime t lastAlertTime meanResidual =
      max (t : ℝ) ((lastAlertTime : ℝ) + meanResidual) := by rfl

/-- Current time $t$ is a lower bound on `estimatedFailureTime t lastAlertTime meanResidual`. -/
theorem le_estimatedFailureTime (t lastAlertTime : ℕ) (meanResidual : ℝ) :
    (t : ℝ) ≤ estimatedFailureTime t lastAlertTime meanResidual := by
  rw [estimatedFailureTime_def]; exact le_max_left _ _
/-- `lastAlertTime + meanResidual` is at most `estimatedFailureTime`. -/
theorem add_le_estimatedFailureTime (t lastAlertTime : ℕ) (meanResidual : ℝ) :
    (lastAlertTime : ℝ) + meanResidual ≤ estimatedFailureTime t lastAlertTime meanResidual := by
  rw [estimatedFailureTime_def]; exact le_max_right _ _
/-- Nonnegativity of `estimatedFailureTime`. -/
theorem estimatedFailureTime_nonneg (t lastAlertTime : ℕ) (meanResidual : ℝ) :
    0 ≤ estimatedFailureTime t lastAlertTime meanResidual :=
  (Nat.cast_nonneg t).trans (le_estimatedFailureTime t lastAlertTime meanResidual)
/-- Monotonicity of `estimatedFailureTime` in `lastAlertTime` and `meanResidual`. -/
theorem estimatedFailureTime_mono (t : ℕ) {a₁ a₂ : ℕ} {μ₁ μ₂ : ℝ} (ha : a₁ ≤ a₂) (hμ : μ₁ ≤ μ₂) :
    estimatedFailureTime t a₁ μ₁ ≤ estimatedFailureTime t a₂ μ₂ := by
  rw [estimatedFailureTime_def, estimatedFailureTime_def]
  exact max_le_max le_rfl (add_le_add (Nat.cast_le.mpr ha) hμ)

/-- Expected residual lifetime $\mathbb{E}[T_m^{\mathrm{f}}]$ after alert under
`a.residualLifetimePMF`. -/
noncomputable def meanResidualLifetime (a : AssetDegradation) : ℝ :=
  ∫ n : ℕ, (n : ℝ) ∂a.residualLifetimePMF.toMeasure
lemma meanResidualLifetime_def (a : AssetDegradation) :
    meanResidualLifetime a = ∫ n : ℕ, (n : ℝ) ∂a.residualLifetimePMF.toMeasure := by rfl
/-- Nonnegativity of `meanResidualLifetime`. -/
theorem meanResidualLifetime_nonneg (a : AssetDegradation) : 0 ≤ meanResidualLifetime a := by
  rw [meanResidualLifetime_def]; exact integral_nonneg fun n ↦ Nat.cast_nonneg n

/-- When $T_m^{\mathrm{f}}$ is integrable, `meanResidualLifetime a` is at least `a.alertStates`. -/
theorem alertStates_le_meanResidualLifetime (a : AssetDegradation)
    (hint : Integrable (fun n : ℕ ↦ (n : ℝ)) a.residualLifetimePMF.toMeasure) :
    (a.alertStates : ℝ) ≤ meanResidualLifetime a := by
  have hae : ∀ᵐ (n : ℕ) ∂a.residualLifetimePMF.toMeasure, (a.alertStates : ℝ) ≤ (n : ℝ) := by
    rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete, Set.disjoint_left]
    exact fun n hn hlt ↦
      hlt (Nat.cast_le.mpr (a.alertStates_le_of_mem_support_residualLifetimePMF hn))
  rw [meanResidualLifetime_def]
  calc (a.alertStates : ℝ)
      = ∫ _ : ℕ, (a.alertStates : ℝ) ∂a.residualLifetimePMF.toMeasure := by simp
    _ ≤ ∫ n : ℕ, (n : ℝ) ∂a.residualLifetimePMF.toMeasure :=
        integral_mono_ae (integrable_const _) hint hae

/-- Per-asset estimated failure time in observable state `o` at step `t`, deriving the alert arrival
epoch $t_m^{\mathrm{a}} = t - \tilde{t}_m$. -/
noncomputable def assetEstimatedFailureTime {M : ℕ} (net : MaintenanceNetwork M) (t : ℕ)
    (o : ObsState M) (m : Fin M) : ℝ :=
  estimatedFailureTime t (t - o.obsElapsed m) (meanResidualLifetime (net.assets m))
lemma assetEstimatedFailureTime_def {M : ℕ} (net : MaintenanceNetwork M) (t : ℕ)
    (o : ObsState M) (m : Fin M) :
    assetEstimatedFailureTime net t o m =
      estimatedFailureTime t (t - o.obsElapsed m) (meanResidualLifetime (net.assets m)) := by rfl
theorem le_assetEstimatedFailureTime {M : ℕ} (net : MaintenanceNetwork M) (t : ℕ)
    (o : ObsState M) (m : Fin M) : (t : ℝ) ≤ assetEstimatedFailureTime net t o m := by
  rw [assetEstimatedFailureTime_def]; exact le_estimatedFailureTime _ _ _

/-- Travel-time proximity score $\theta_{\ell, m} \in \mathbb{N}$ under criterion `(T)`. -/
def travelProximityScore {M : ℕ} (net : MaintenanceNetwork M) (loc m : Fin M) : ℕ :=
  net.travelTime loc m
lemma travelProximityScore_def {M : ℕ} (net : MaintenanceNetwork M) (loc m : Fin M) :
    travelProximityScore net loc m = net.travelTime loc m := by rfl
@[simp, grind =] lemma travelProximityScore_apply {M : ℕ} (net : MaintenanceNetwork M)
    (loc m : Fin M) : travelProximityScore net loc m = net.travelTime loc m := by rfl

/-- Economic risk / cost-savings score $c_m \in \mathbb{R}$ under criterion `(C)`:
$(\theta_{\ell, m} + t_m^{\mathrm{CM}}) c_m^{\mathrm{DT}}$ when failed,
$(c_m^{\mathrm{CM}} - c_m^{\mathrm{PM}}) +
(t_m^{\mathrm{CM}} - t_m^{\mathrm{PM}}) c_m^{\mathrm{DT}}$ when alerted, and $0$ when healthy. -/
def economicRiskScore {M : ℕ} (net : MaintenanceNetwork M) (o : ObsState M) (m : Fin M) : ℝ :=
  match o.phase m with
  | .failed =>
    ((net.travelTime o.loc m : ℝ) + ((net.assets m).cmDuration : ℝ)) * ((net.assets m).dtCost : ℝ)
  | .alert =>
    (((net.assets m).cmCost : ℝ) - ((net.assets m).pmCost : ℝ)) +
      ((((net.assets m).cmDuration : ℝ) - ((net.assets m).pmDuration : ℝ)) *
        ((net.assets m).dtCost : ℝ))
  | .healthy => 0
lemma economicRiskScore_def {M : ℕ} (net : MaintenanceNetwork M) (o : ObsState M) (m : Fin M) :
    economicRiskScore net o m =
      match o.phase m with
      | .failed =>
        ((net.travelTime o.loc m : ℝ) + ((net.assets m).cmDuration : ℝ)) *
          ((net.assets m).dtCost : ℝ)
      | .alert =>
        (((net.assets m).cmCost : ℝ) - ((net.assets m).pmCost : ℝ)) +
          ((((net.assets m).cmDuration : ℝ) - ((net.assets m).pmDuration : ℝ)) *
            ((net.assets m).dtCost : ℝ))
      | .healthy => 0 := by rfl
@[simp, grind =] lemma economicRiskScore_of_failed {M : ℕ} (net : MaintenanceNetwork M)
    {o : ObsState M} {m : Fin M} (hm : o.phase m = .failed) :
    economicRiskScore net o m =
      ((net.travelTime o.loc m : ℝ) + ((net.assets m).cmDuration : ℝ)) *
        ((net.assets m).dtCost : ℝ) := by rw [economicRiskScore_def, hm]
@[simp, grind =] lemma economicRiskScore_of_alert {M : ℕ} (net : MaintenanceNetwork M)
    {o : ObsState M} {m : Fin M} (hm : o.phase m = .alert) :
    economicRiskScore net o m =
      (((net.assets m).cmCost : ℝ) - ((net.assets m).pmCost : ℝ)) +
        ((((net.assets m).cmDuration : ℝ) - ((net.assets m).pmDuration : ℝ)) *
          ((net.assets m).dtCost : ℝ)) := by rw [economicRiskScore_def, hm]
@[simp, grind =] lemma economicRiskScore_of_healthy {M : ℕ} (net : MaintenanceNetwork M)
    {o : ObsState M} {m : Fin M} (hm : o.phase m = .healthy) :
    economicRiskScore net o m = 0 := by rw [economicRiskScore_def, hm]

/-- On any failed asset, `economicRiskScore` is unconditionally nonnegative. -/
theorem economicRiskScore_nonneg_of_failed {M : ℕ} (net : MaintenanceNetwork M) {o : ObsState M}
    {m : Fin M} (hm : o.phase m = .failed) : 0 ≤ economicRiskScore net o m := by
  rw [economicRiskScore_of_failed net hm]
  exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (NNReal.coe_nonneg _)
/-- On any alerted asset satisfying `IsCostOrdered` and $t_m^{\mathrm{PM}} \le t_m^{\mathrm{CM}}$,
`economicRiskScore` is nonnegative. -/
theorem economicRiskScore_nonneg_of_alert {M : ℕ} (net : MaintenanceNetwork M) {o : ObsState M}
    {m : Fin M} (hm : o.phase m = .alert) (hcost : (net.assets m).IsCostOrdered)
    (hdur : ((net.assets m).pmDuration : ℕ) ≤ ((net.assets m).cmDuration : ℕ)) :
    0 ≤ economicRiskScore net o m := by
  rw [economicRiskScore_of_alert net hm]
  have hc : ((net.assets m).pmCost : ℝ) ≤ ((net.assets m).cmCost : ℝ) := by
    exact_mod_cast ((net.assets m).isCostOrdered_iff.mp hcost)
  exact add_nonneg (sub_nonneg.mpr hc)
    (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hdur)) (NNReal.coe_nonneg _))
/-- Network-wide nonnegativity of `economicRiskScore` under `IsCostOrdered` and
$t_m^{\mathrm{PM}} \le t_m^{\mathrm{CM}}$. -/
theorem economicRiskScore_nonneg {M : ℕ} {net : MaintenanceNetwork M} (o : ObsState M) (m : Fin M)
    (hcost : net.IsCostOrdered)
    (hdur : ∀ k : Fin M, ((net.assets k).pmDuration : ℕ) ≤ ((net.assets k).cmDuration : ℕ)) :
    0 ≤ economicRiskScore net o m := by
  cases hph : o.phase m with
  | healthy => rw [economicRiskScore_of_healthy net hph]
  | alert => exact economicRiskScore_nonneg_of_alert net hph (hcost m) (hdur m)
  | failed => exact economicRiskScore_nonneg_of_failed net hph

/-! ### Subsection 2: Candidate asset sets and lexicographic multi-criterion ranking -/

/-- Candidate assets considered by the reactive heuristic: failed assets only. -/
def reactiveCandidates {M : ℕ} (o : ObsState M) : Finset (Fin M) :=
  Finset.univ.filter fun m ↦ o.phase m = .failed
lemma reactiveCandidates_def {M : ℕ} (o : ObsState M) :
    reactiveCandidates o = Finset.univ.filter fun m ↦ o.phase m = .failed := by rfl
@[simp, grind =] lemma mem_reactiveCandidates_iff {M : ℕ} {o : ObsState M} {m : Fin M} :
    m ∈ reactiveCandidates o ↔ o.phase m = .failed := by simp [reactiveCandidates_def]
lemma reactiveCandidates_eq_empty_iff {M : ℕ} {o : ObsState M} :
    reactiveCandidates o = ∅ ↔ ∀ m : Fin M, o.phase m ≠ .failed := by
  simp [Finset.eq_empty_iff_forall_notMem]
/-- Candidate assets considered by the greedy heuristic: both alerted and failed assets. -/
def greedyCandidates {M : ℕ} (o : ObsState M) : Finset (Fin M) :=
  Finset.univ.filter fun m ↦ o.phase m ≠ .healthy
lemma greedyCandidates_def {M : ℕ} (o : ObsState M) :
    greedyCandidates o = Finset.univ.filter fun m ↦ o.phase m ≠ .healthy := by rfl
@[simp, grind =] lemma mem_greedyCandidates_iff {M : ℕ} {o : ObsState M} {m : Fin M} :
    m ∈ greedyCandidates o ↔ o.phase m ≠ .healthy := by simp [greedyCandidates_def]
lemma mem_greedyCandidates_iff_alert_or_failed {M : ℕ} {o : ObsState M} {m : Fin M} :
    m ∈ greedyCandidates o ↔ o.phase m = .alert ∨ o.phase m = .failed := by
  rw [mem_greedyCandidates_iff]; cases o.phase m <;> decide
/-- Every reactive candidate is also a greedy candidate. -/
theorem reactiveCandidates_subset_greedyCandidates {M : ℕ} (o : ObsState M) :
    reactiveCandidates o ⊆ greedyCandidates o := by
  intro m hm; rw [mem_reactiveCandidates_iff] at hm; rw [mem_greedyCandidates_iff, hm]; decide
/-- Candidate asset pool parameterized by `reactiveOnly` (`true` = reactive, `false` = greedy). -/
def heuristicCandidates (reactiveOnly : Bool) {M : ℕ} (o : ObsState M) : Finset (Fin M) :=
  if reactiveOnly then reactiveCandidates o else greedyCandidates o
@[simp, grind =] lemma heuristicCandidates_true {M : ℕ} (o : ObsState M) :
    heuristicCandidates true o = reactiveCandidates o := by rfl
@[simp, grind =] lemma heuristicCandidates_false {M : ℕ} (o : ObsState M) :
    heuristicCandidates false o = greedyCandidates o := by rfl

/-- Two-component lexicographic rank key in `ℝ ×ₗ ℝ` (smaller is higher priority) for a single
`RankingCriterion`: `(0, 0)` vs. `(1, assetEstimatedFailureTime)` on `.failureTime`; `(0, 0)` at
`o.loc` vs. `(1, travelProximityScore)` on `.travelTime`; and `(- economicRiskScore, 0)` on
`.costSavings`. -/
noncomputable def criterionKey {M : ℕ} (c : RankingCriterion) (net : MaintenanceNetwork M) (t : ℕ)
    (o : ObsState M) (m : Fin M) : ℝ ×ₗ ℝ :=
  match c with
  | .failureTime =>
    if o.phase m = .failed then toLex (0, 0) else toLex (1, assetEstimatedFailureTime net t o m)
  | .travelTime =>
    if m = o.loc then toLex (0, 0) else toLex (1, (travelProximityScore net o.loc m : ℝ))
  | .costSavings => toLex (- economicRiskScore net o m, 0)
lemma criterionKey_failureTime {M : ℕ} (net : MaintenanceNetwork M) (t : ℕ) (o : ObsState M)
    (m : Fin M) : criterionKey .failureTime net t o m =
      if o.phase m = .failed then toLex (0, 0)
      else toLex (1, assetEstimatedFailureTime net t o m) := by rfl
lemma criterionKey_travelTime {M : ℕ} (net : MaintenanceNetwork M) (t : ℕ) (o : ObsState M)
    (m : Fin M) : criterionKey .travelTime net t o m =
      if m = o.loc then toLex (0, 0)
      else toLex (1, (travelProximityScore net o.loc m : ℝ)) := by rfl
lemma criterionKey_costSavings {M : ℕ} (net : MaintenanceNetwork M) (t : ℕ) (o : ObsState M)
    (m : Fin M) : criterionKey .costSavings net t o m = toLex (- economicRiskScore net o m, 0) := by
  rfl
/-- Strict single-criterion preference: `m₁` is strictly preferred to `m₂` under criterion `c`. -/
def criterionBetter {M : ℕ} (c : RankingCriterion) (net : MaintenanceNetwork M) (t : ℕ)
    (o : ObsState M) (m₁ m₂ : Fin M) : Prop :=
  criterionKey c net t o m₁ < criterionKey c net t o m₂
lemma criterionBetter_def {M : ℕ} (c : RankingCriterion) (net : MaintenanceNetwork M) (t : ℕ)
    (o : ObsState M) (m₁ m₂ : Fin M) :
    criterionBetter c net t o m₁ m₂ = (criterionKey c net t o m₁ < criterionKey c net t o m₂) := by
  rfl
/-- Explicit characterization of `(F)` preference: failed assets strictly precede non-failed assets,
and non-failed assets are ordered by strictly smaller `assetEstimatedFailureTime`. -/
theorem criterionBetter_failureTime_iff {M : ℕ} (net : MaintenanceNetwork M) (t : ℕ)
    (o : ObsState M) (m₁ m₂ : Fin M) :
    criterionBetter .failureTime net t o m₁ m₂ ↔
      (o.phase m₁ = .failed ∧ o.phase m₂ ≠ .failed) ∨
        (o.phase m₁ ≠ .failed ∧ o.phase m₂ ≠ .failed ∧
          assetEstimatedFailureTime net t o m₁ < assetEstimatedFailureTime net t o m₂) := by
  rw [criterionBetter_def, criterionKey_failureTime, criterionKey_failureTime]
  split_ifs with h1 h2 h2 <;> simp [Prod.Lex.lt_iff, h1, h2]
/-- Explicit characterization of `(T)` preference: `m₁ = o.loc` strictly precedes `m₂ ≠ o.loc`,
and off-location assets are ordered by strictly smaller `travelProximityScore`. -/
theorem criterionBetter_travelTime_iff {M : ℕ} (net : MaintenanceNetwork M) (t : ℕ)
    (o : ObsState M) (m₁ m₂ : Fin M) :
    criterionBetter .travelTime net t o m₁ m₂ ↔
      (m₁ = o.loc ∧ m₂ ≠ o.loc) ∨
        (m₁ ≠ o.loc ∧ m₂ ≠ o.loc ∧
          travelProximityScore net o.loc m₁ < travelProximityScore net o.loc m₂) := by
  rw [criterionBetter_def, criterionKey_travelTime, criterionKey_travelTime]
  split_ifs with h1 h2 h2 <;> simp [Prod.Lex.lt_iff, h1, h2]
/-- Explicit characterization of `(C)` preference: larger `economicRiskScore` is strictly
preferred. -/
theorem criterionBetter_costSavings_iff {M : ℕ} (net : MaintenanceNetwork M) (t : ℕ)
    (o : ObsState M) (m₁ m₂ : Fin M) :
    criterionBetter .costSavings net t o m₁ m₂ ↔
      economicRiskScore net o m₂ < economicRiskScore net o m₁ := by
  rw [criterionBetter_def, criterionKey_costSavings, criterionKey_costSavings, Prod.Lex.lt_iff]
  simp

/-- Weak lexicographic preference along an arbitrary list of criteria `order`, breaking final ties
deterministically by asset index `m₁ ≤ m₂`. -/
def assetRankedLe {M : ℕ} (order : List RankingCriterion) (net : MaintenanceNetwork M) (t : ℕ)
    (o : ObsState M) (m₁ m₂ : Fin M) : Prop :=
  match order with
  | [] => m₁ ≤ m₂
  | c :: cs =>
    criterionKey c net t o m₁ < criterionKey c net t o m₂ ∨
      (criterionKey c net t o m₁ = criterionKey c net t o m₂ ∧ assetRankedLe cs net t o m₁ m₂)
@[simp, grind =] lemma assetRankedLe_nil {M : ℕ} (net : MaintenanceNetwork M) (t : ℕ)
    (o : ObsState M) (m₁ m₂ : Fin M) : assetRankedLe [] net t o m₁ m₂ ↔ m₁ ≤ m₂ := by rfl
@[simp, grind =] lemma assetRankedLe_cons {M : ℕ} (c : RankingCriterion)
    (cs : List RankingCriterion) (net : MaintenanceNetwork M) (t : ℕ) (o : ObsState M)
    (m₁ m₂ : Fin M) : assetRankedLe (c :: cs) net t o m₁ m₂ ↔
      criterionKey c net t o m₁ < criterionKey c net t o m₂ ∨
        (criterionKey c net t o m₁ = criterionKey c net t o m₂ ∧
          assetRankedLe cs net t o m₁ m₂) := by rfl
/-- Reflexivity of `assetRankedLe`. -/
theorem assetRankedLe_refl {M : ℕ} (order : List RankingCriterion) (net : MaintenanceNetwork M)
    (t : ℕ) (o : ObsState M) (m : Fin M) : assetRankedLe order net t o m m := by
  induction order with
  | nil => exact le_rfl
  | cons c cs ih => rw [assetRankedLe_cons]; exact Or.inr ⟨rfl, ih⟩
/-- Antisymmetry of `assetRankedLe`, guaranteeing uniqueness of top-ranked assets. -/
theorem assetRankedLe_antisymm {M : ℕ} (order : List RankingCriterion)
    (net : MaintenanceNetwork M) (t : ℕ) (o : ObsState M) {m₁ m₂ : Fin M}
    (h12 : assetRankedLe order net t o m₁ m₂) (h21 : assetRankedLe order net t o m₂ m₁) :
    m₁ = m₂ := by
  induction order with
  | nil => exact le_antisymm h12 h21
  | cons c cs ih =>
    rw [assetRankedLe_cons] at h12 h21
    rcases h12 with hlt12 | ⟨heq12, hcs12⟩ <;> rcases h21 with hlt21 | ⟨heq21, hcs21⟩
    exacts [absurd (lt_trans hlt12 hlt21) (lt_irrefl _), absurd (heq21 ▸ hlt12) (lt_irrefl _),
      absurd (heq12 ▸ hlt21) (lt_irrefl _), ih hcs12 hcs21]
/-- Transitivity of `assetRankedLe`. -/
theorem assetRankedLe_trans {M : ℕ} (order : List RankingCriterion) (net : MaintenanceNetwork M)
    (t : ℕ) (o : ObsState M) {m₁ m₂ m₃ : Fin M}
    (h12 : assetRankedLe order net t o m₁ m₂) (h23 : assetRankedLe order net t o m₂ m₃) :
    assetRankedLe order net t o m₁ m₃ := by
  induction order with
  | nil => exact le_trans h12 h23
  | cons c cs ih =>
    rw [assetRankedLe_cons] at h12 h23 ⊢
    rcases h12 with hlt12 | ⟨heq12, hcs12⟩ <;> rcases h23 with hlt23 | ⟨heq23, hcs23⟩
    exacts [Or.inl (lt_trans hlt12 hlt23), Or.inl (heq23 ▸ hlt12), Or.inl (heq12.symm ▸ hlt23),
      Or.inr ⟨heq12.trans heq23, ih hcs12 hcs23⟩]
/-- Totality of `assetRankedLe`. -/
theorem assetRankedLe_total {M : ℕ} (order : List RankingCriterion) (net : MaintenanceNetwork M)
    (t : ℕ) (o : ObsState M) (m₁ m₂ : Fin M) :
    assetRankedLe order net t o m₁ m₂ ∨ assetRankedLe order net t o m₂ m₁ := by
  induction order with
  | nil => exact le_total m₁ m₂
  | cons c cs ih =>
    rw [assetRankedLe_cons, assetRankedLe_cons]
    rcases lt_trichotomy (criterionKey c net t o m₁) (criterionKey c net t o m₂) with
      hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact ih.imp (fun h12 ↦ Or.inr ⟨heq, h12⟩) (fun h21 ↦ Or.inr ⟨heq.symm, h21⟩)
    · exact Or.inr (Or.inl hgt)

/-- Existence of a minimum element of any nonempty `s : Finset (Fin M)` under `assetRankedLe`. -/
lemma exists_min_assetRankedLe {M : ℕ} (order : List RankingCriterion)
    (net : MaintenanceNetwork M) (t : ℕ) (o : ObsState M) {s : Finset (Fin M)} (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ m' ∈ s, assetRankedLe order net t o m m' := by
  classical
  refine Finset.induction_on s (fun h ↦ absurd h Finset.not_nonempty_empty)
    (fun {a s'} _ ih _ ↦ ?_) hs
  rcases s'.eq_empty_or_nonempty with rfl | hs'
  · exact ⟨a, Finset.mem_singleton_self a, fun m' hm' ↦ by
      rw [Finset.mem_singleton.mp hm']; exact assetRankedLe_refl order net t o a⟩
  · obtain ⟨b, hb, hmin⟩ := ih hs'
    rcases assetRankedLe_total order net t o a b with hab | hba
    · refine ⟨a, Finset.mem_insert_self a s', fun m' hm' ↦ ?_⟩
      rcases Finset.mem_insert.mp hm' with rfl | hm'
      exacts [assetRankedLe_refl order net t o m',
        assetRankedLe_trans order net t o hab (hmin _ hm')]
    · refine ⟨b, Finset.mem_insert_of_mem hb, fun m' hm' ↦ ?_⟩
      rcases Finset.mem_insert.mp hm' with rfl | hm'
      exacts [hba, hmin _ hm']

/-- Unique top-ranked candidate asset selected from `candidates` under `assetRankedLe`, returning
`none` when `candidates = ∅`. -/
noncomputable def selectRankedAsset {M : ℕ} (order : List RankingCriterion)
    (net : MaintenanceNetwork M) (t : ℕ) (o : ObsState M) (candidates : Finset (Fin M)) :
    Option (Fin M) :=
  if h : 0 < candidates.card then
    some (exists_min_assetRankedLe order net t o (Finset.card_pos.mp h)).choose
  else none
lemma selectRankedAsset_def {M : ℕ} (order : List RankingCriterion) (net : MaintenanceNetwork M)
    (t : ℕ) (o : ObsState M) (candidates : Finset (Fin M)) :
    selectRankedAsset order net t o candidates =
      if h : 0 < candidates.card then
        some (exists_min_assetRankedLe order net t o (Finset.card_pos.mp h)).choose
      else none := by rfl
@[simp, grind =] lemma selectRankedAsset_empty {M : ℕ} (order : List RankingCriterion)
    (net : MaintenanceNetwork M) (t : ℕ) (o : ObsState M) :
    selectRankedAsset order net t o ∅ = none := by simp [selectRankedAsset_def]
/-- `selectRankedAsset` returns `none` if and only if `candidates = ∅`. -/
theorem selectRankedAsset_eq_none_iff {M : ℕ} (order : List RankingCriterion)
    (net : MaintenanceNetwork M) (t : ℕ) (o : ObsState M) (candidates : Finset (Fin M)) :
    selectRankedAsset order net t o candidates = none ↔ candidates = ∅ := by
  rw [selectRankedAsset_def]; split_ifs with h
  · simp [(Finset.card_pos.mp h).ne_empty]
  · simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h)]
/-- Universal characterization of `selectRankedAsset`: `some m` is returned if and only if
`m ∈ candidates` and `m` precedes every `m' ∈ candidates` under `assetRankedLe`. -/
theorem selectRankedAsset_eq_some_iff {M : ℕ} (order : List RankingCriterion)
    (net : MaintenanceNetwork M) (t : ℕ) (o : ObsState M) (candidates : Finset (Fin M))
    (m : Fin M) : selectRankedAsset order net t o candidates = some m ↔
      m ∈ candidates ∧ ∀ m' ∈ candidates, assetRankedLe order net t o m m' := by
  rw [selectRankedAsset_def]; constructor
  · intro hsel; split_ifs at hsel with hcard
    · injection hsel with hm; subst hm
      exact (exists_min_assetRankedLe order net t o (Finset.card_pos.mp hcard)).choose_spec
  · rintro ⟨hm, hmin⟩
    have hcard : 0 < candidates.card := Finset.card_pos.mpr ⟨m, hm⟩
    rw [dite_eq_left hcard]; congr 1
    obtain ⟨hm0, hmin0⟩ :=
      (exists_min_assetRankedLe order net t o (Finset.card_pos.mp hcard)).choose_spec
    exact assetRankedLe_antisymm order net t o (hmin0 m hm) (hmin _ hm0)
@[simp] theorem selectRankedAsset_singleton {M : ℕ} (order : List RankingCriterion)
    (net : MaintenanceNetwork M) (t : ℕ) (o : ObsState M) (m : Fin M) :
    selectRankedAsset order net t o {m} = some m :=
  (selectRankedAsset_eq_some_iff order net t o {m} m).mpr
    ⟨Finset.mem_singleton_self m, fun m' hm' ↦ by
      rw [Finset.mem_singleton.mp hm']; exact assetRankedLe_refl order net t o m⟩

/-! ### Subsection 3: Action dispatch, history-policy lifts, and structural theorems -/

/-- Ranking-heuristic action dispatched at step `t` in observable state `o`: continues current
activity (`.travel o.loc`) when `o.remTime ≠ 0`, and when `o.remTime = 0` dispatches `.maintain` at
`o.loc`, `.travel mStar` to the top-ranked candidate `mStar ≠ o.loc`, or `.travel o.loc` when no
candidates exist. -/
noncomputable def rankingHeuristicAction (reactiveOnly : Bool) (order : List RankingCriterion)
    {M : ℕ} (net : MaintenanceNetwork M) (t : ℕ) (o : ObsState M) : MaintAction M :=
  if o.remTime ≠ 0 then .travel o.loc
  else match selectRankedAsset order net t o (heuristicCandidates reactiveOnly o) with
    | none => .travel o.loc
    | some m => if m = o.loc then .maintain else .travel m
lemma rankingHeuristicAction_def (reactiveOnly : Bool) (order : List RankingCriterion) {M : ℕ}
    (net : MaintenanceNetwork M) (t : ℕ) (o : ObsState M) :
    rankingHeuristicAction reactiveOnly order net t o =
      if o.remTime ≠ 0 then .travel o.loc
      else match selectRankedAsset order net t o (heuristicCandidates reactiveOnly o) with
        | none => .travel o.loc
        | some m => if m = o.loc then .maintain else .travel m := by rfl
@[simp] lemma rankingHeuristicAction_of_remTime_ne_zero (reactiveOnly : Bool)
    (order : List RankingCriterion) {M : ℕ} (net : MaintenanceNetwork M) (t : ℕ) {o : ObsState M}
    (ho : o.remTime ≠ 0) :
    rankingHeuristicAction reactiveOnly order net t o = .travel o.loc := by
  rw [rankingHeuristicAction_def, ite_eq_left ho]
lemma rankingHeuristicAction_of_remTime_eq_zero (reactiveOnly : Bool)
    (order : List RankingCriterion) {M : ℕ} (net : MaintenanceNetwork M) (t : ℕ) {o : ObsState M}
    (ho : o.remTime = 0) :
    rankingHeuristicAction reactiveOnly order net t o =
      match selectRankedAsset order net t o (heuristicCandidates reactiveOnly o) with
      | none => .travel o.loc
      | some m => if m = o.loc then .maintain else .travel m := by
  rw [rankingHeuristicAction_def, ite_eq_right (not_not.mpr ho)]

/-- Reactive ranking-heuristic action (`reactiveOnly = true`). -/
noncomputable def reactiveAction (order : List RankingCriterion) {M : ℕ}
    (net : MaintenanceNetwork M) (t : ℕ) (o : ObsState M) : MaintAction M :=
  rankingHeuristicAction true order net t o
lemma reactiveAction_def (order : List RankingCriterion) {M : ℕ} (net : MaintenanceNetwork M)
    (t : ℕ) (o : ObsState M) :
    reactiveAction order net t o = rankingHeuristicAction true order net t o := by rfl
/-- Greedy ranking-heuristic action (`reactiveOnly = false`). -/
noncomputable def greedyAction (order : List RankingCriterion) {M : ℕ}
    (net : MaintenanceNetwork M) (t : ℕ) (o : ObsState M) : MaintAction M :=
  rankingHeuristicAction false order net t o
lemma greedyAction_def (order : List RankingCriterion) {M : ℕ} (net : MaintenanceNetwork M)
    (t : ℕ) (o : ObsState M) :
    greedyAction order net t o = rankingHeuristicAction false order net t o := by rfl
/-- Deterministic `HistoryPolicy` lift of `rankingHeuristicAction`. -/
noncomputable def rankingHeuristicPolicy (reactiveOnly : Bool) (order : List RankingCriterion)
    {M : ℕ} (net : MaintenanceNetwork M) : HistoryPolicy net where
  choose t hs _ :=
    PMF.pure (rankingHeuristicAction reactiveOnly order net t
      (hs ⟨t, Nat.lt_succ_self t⟩).toObsState)
lemma rankingHeuristicPolicy_choose (reactiveOnly : Bool) (order : List RankingCriterion) {M : ℕ}
    (net : MaintenanceNetwork M) (t : ℕ) (hs : Fin (t + 1) → NetworkState net)
    (as : Fin t → MaintAction M) :
    (rankingHeuristicPolicy reactiveOnly order net).choose t hs as =
      PMF.pure (rankingHeuristicAction reactiveOnly order net t
        (hs ⟨t, Nat.lt_succ_self t⟩).toObsState) := by rfl
/-- Reactive ranking heuristic lifted to `HistoryPolicy net`. -/
noncomputable def reactivePolicy (order : List RankingCriterion) {M : ℕ}
    (net : MaintenanceNetwork M) : HistoryPolicy net := rankingHeuristicPolicy true order net
lemma reactivePolicy_def (order : List RankingCriterion) {M : ℕ} (net : MaintenanceNetwork M) :
    reactivePolicy order net = rankingHeuristicPolicy true order net := by rfl
lemma reactivePolicy_choose (order : List RankingCriterion) {M : ℕ}
    (net : MaintenanceNetwork M) (t : ℕ) (hs : Fin (t + 1) → NetworkState net)
    (as : Fin t → MaintAction M) : (reactivePolicy order net).choose t hs as =
      PMF.pure (reactiveAction order net t (hs ⟨t, Nat.lt_succ_self t⟩).toObsState) := by rfl
/-- Greedy ranking heuristic lifted to `HistoryPolicy net`. -/
noncomputable def greedyPolicy (order : List RankingCriterion) {M : ℕ}
    (net : MaintenanceNetwork M) : HistoryPolicy net := rankingHeuristicPolicy false order net
lemma greedyPolicy_def (order : List RankingCriterion) {M : ℕ} (net : MaintenanceNetwork M) :
    greedyPolicy order net = rankingHeuristicPolicy false order net := by rfl
lemma greedyPolicy_choose (order : List RankingCriterion) {M : ℕ}
    (net : MaintenanceNetwork M) (t : ℕ) (hs : Fin (t + 1) → NetworkState net)
    (as : Fin t → MaintAction M) : (greedyPolicy order net).choose t hs as =
      PMF.pure (greedyAction order net t (hs ⟨t, Nat.lt_succ_self t⟩).toObsState) := by rfl

/-- Every action dispatched by `rankingHeuristicAction` is admissible in `o`. -/
theorem rankingHeuristicAction_mem_obsAdmissibleActions (reactiveOnly : Bool)
    (order : List RankingCriterion) {M : ℕ} (net : MaintenanceNetwork M) (t : ℕ) (o : ObsState M) :
    rankingHeuristicAction reactiveOnly order net t o ∈ obsAdmissibleActions o := by
  rw [mem_obsAdmissibleActions_iff]
  by_cases ho : o.remTime = 0
  exacts [Or.inl ho, Or.inr (rankingHeuristicAction_of_remTime_ne_zero reactiveOnly order net t ho)]
/-- Admissibility of `rankingHeuristicPolicy` for every `reactiveOnly` flag and criterion order. -/
theorem rankingHeuristicPolicy_isAdmissible (reactiveOnly : Bool) (order : List RankingCriterion)
    {M : ℕ} (net : MaintenanceNetwork M) :
    (rankingHeuristicPolicy reactiveOnly order net).IsAdmissible := by
  intro t hs as u hu
  rw [rankingHeuristicPolicy_choose, PMF.mem_support_pure_iff] at hu
  rw [hu, ← obsAdmissibleActions_eq_admissibleActions (NetworkState.toObsState_loc _)
    (NetworkState.toObsState_remTime _)]
  exact rankingHeuristicAction_mem_obsAdmissibleActions reactiveOnly order net t _
/-- `reactivePolicy` is admissible in every network state. -/
theorem reactivePolicy_isAdmissible (order : List RankingCriterion) {M : ℕ}
    (net : MaintenanceNetwork M) : (reactivePolicy order net).IsAdmissible := by
  rw [reactivePolicy_def]; exact rankingHeuristicPolicy_isAdmissible true order net
/-- `greedyPolicy` is admissible in every network state. -/
theorem greedyPolicy_isAdmissible (order : List RankingCriterion) {M : ℕ}
    (net : MaintenanceNetwork M) : (greedyPolicy order net).IsAdmissible := by
  rw [greedyPolicy_def]; exact rankingHeuristicPolicy_isAdmissible false order net
/-- Observable measurability of `rankingHeuristicPolicy`. -/
theorem rankingHeuristicPolicy_isObsMeasurable (reactiveOnly : Bool)
    (order : List RankingCriterion) {M : ℕ} (net : MaintenanceNetwork M) :
    (rankingHeuristicPolicy reactiveOnly order net).IsObsMeasurable := by
  intro t hs₁ hs₂ as hobs; simp only [rankingHeuristicPolicy_choose, hobs ⟨t, Nat.lt_succ_self t⟩]
/-- `reactivePolicy` is observable-measurable. -/
theorem reactivePolicy_isObsMeasurable (order : List RankingCriterion) {M : ℕ}
    (net : MaintenanceNetwork M) : (reactivePolicy order net).IsObsMeasurable := by
  rw [reactivePolicy_def]; exact rankingHeuristicPolicy_isObsMeasurable true order net
/-- `greedyPolicy` is observable-measurable. -/
theorem greedyPolicy_isObsMeasurable (order : List RankingCriterion) {M : ℕ}
    (net : MaintenanceNetwork M) : (greedyPolicy order net).IsObsMeasurable := by
  rw [greedyPolicy_def]; exact rankingHeuristicPolicy_isObsMeasurable false order net
/-- `reactivePolicy` is eligible at information level $\mathbf{L}_1$. -/
theorem reactivePolicy_isAllowedAt_L1 (order : List RankingCriterion) {M : ℕ}
    (net : MaintenanceNetwork M) : (reactivePolicy order net).IsAllowedAt .L1 :=
  ⟨reactivePolicy_isAdmissible order net, fun _ ↦ reactivePolicy_isObsMeasurable order net⟩
/-- `greedyPolicy` is eligible at information level $\mathbf{L}_1$. -/
theorem greedyPolicy_isAllowedAt_L1 (order : List RankingCriterion) {M : ℕ}
    (net : MaintenanceNetwork M) : (greedyPolicy order net).IsAllowedAt .L1 :=
  ⟨greedyPolicy_isAdmissible order net, fun _ ↦ greedyPolicy_isObsMeasurable order net⟩

/-- Whenever no machine in `o` is failed, the reactive heuristic idles/continues (`.travel o.loc`)
even if machines are in the alert phase. -/
theorem reactiveAction_eq_idle_of_no_failed (order : List RankingCriterion) {M : ℕ}
    (net : MaintenanceNetwork M) (t : ℕ) {o : ObsState M} (hno : ∀ m : Fin M, o.phase m ≠ .failed) :
    reactiveAction order net t o = .travel o.loc := by
  rw [reactiveAction_def, rankingHeuristicAction_def]; split_ifs with hrem
  · rfl
  · rw [heuristicCandidates_true, reactiveCandidates_eq_empty_iff.mpr hno, selectRankedAsset_empty]

/-- Whenever the engineer is idle (`o.remTime = 0`) and some machine `m` is alerted, the greedy
heuristic never idles (`greedyAction order net t o ≠ .travel o.loc`). -/
theorem greedyAction_ne_idle_of_alert (order : List RankingCriterion) {M : ℕ}
    (net : MaintenanceNetwork M) (t : ℕ) {o : ObsState M} (hrem : o.remTime = 0)
    (halert : ∃ m : Fin M, o.phase m = .alert) :
    greedyAction order net t o ≠ .travel o.loc := by
  obtain ⟨m₀, hm₀⟩ := halert
  have hpos : 0 < (greedyCandidates o).card :=
    Finset.card_pos.mpr ⟨m₀, mem_greedyCandidates_iff.mpr (by rw [hm₀]; decide)⟩
  rw [greedyAction_def, rankingHeuristicAction_of_remTime_eq_zero false order net t hrem,
    heuristicCandidates_false]
  cases hsel : selectRankedAsset order net t o (greedyCandidates o) with
  | none =>
    rw [(selectRankedAsset_eq_none_iff order net t o (greedyCandidates o)).mp hsel] at hpos
    exact absurd hpos (Nat.lt_irrefl 0)
  | some m =>
    dsimp only; split_ifs with hloc
    · rintro ⟨⟩
    · exact fun h ↦ hloc (MaintAction.travel.inj h)

/-- When `order` begins with `.failureTime` (`F`) and at least one machine is failed, greedy ranking
prioritizes failed machines over alerted ones: the selected asset of `greedyCandidates o` is failed,
agrees with `selectRankedAsset` on `reactiveCandidates o`, and dispatches the exact same action as
`reactiveAction`. -/
theorem greedy_prioritizes_failed_of_F_first (cs : List RankingCriterion) {M : ℕ}
    (net : MaintenanceNetwork M) (t : ℕ) {o : ObsState M}
    (hfail : ∃ m : Fin M, o.phase m = .failed) :
    (∃ mStar ∈ reactiveCandidates o,
      selectRankedAsset (.failureTime :: cs) net t o (greedyCandidates o) = some mStar ∧
      selectRankedAsset (.failureTime :: cs) net t o (reactiveCandidates o) = some mStar) ∧
    greedyAction (.failureTime :: cs) net t o = reactiveAction (.failureTime :: cs) net t o := by
  obtain ⟨m₀, hm₀⟩ := hfail
  have hm₀_greedy : m₀ ∈ greedyCandidates o :=
    reactiveCandidates_subset_greedyCandidates o (mem_reactiveCandidates_iff.mpr hm₀)
  obtain ⟨mStar, hmStar_mem, hmStar_min⟩ :=
    exists_min_assetRankedLe (.failureTime :: cs) net t o ⟨m₀, hm₀_greedy⟩
  have hsel_greedy :
      selectRankedAsset (.failureTime :: cs) net t o (greedyCandidates o) = some mStar :=
    (selectRankedAsset_eq_some_iff _ net t o _ mStar).mpr ⟨hmStar_mem, hmStar_min⟩
  have hmStar_fail : o.phase mStar = .failed := by
    by_contra hnf
    have hle := hmStar_min m₀ hm₀_greedy
    rw [assetRankedLe_cons, criterionKey_failureTime, criterionKey_failureTime,
      ite_eq_right hnf, ite_eq_left hm₀] at hle
    rcases hle with hlt | ⟨heq, _⟩
    · simp [Prod.Lex.lt_iff] at hlt; norm_num at hlt
    · have hfst := congrArg (fun p ↦ (ofLex p).1) heq; norm_num at hfst
  have hmStar_reac : mStar ∈ reactiveCandidates o := mem_reactiveCandidates_iff.mpr hmStar_fail
  have hsel_reac :
      selectRankedAsset (.failureTime :: cs) net t o (reactiveCandidates o) = some mStar :=
    (selectRankedAsset_eq_some_iff _ net t o _ mStar).mpr
      ⟨hmStar_reac, fun m' hm' ↦ hmStar_min m' (reactiveCandidates_subset_greedyCandidates o hm')⟩
  refine ⟨⟨mStar, hmStar_reac, hsel_greedy, hsel_reac⟩, ?_⟩
  rw [greedyAction_def, reactiveAction_def, rankingHeuristicAction_def, rankingHeuristicAction_def,
    heuristicCandidates_false, heuristicCandidates_true, hsel_greedy, hsel_reac]

/-! ### Subsection 4: Concrete evaluation and contrast on `twoAssetWitness` -/

/-- Explicit evaluation of `reactivePolicy` vs. `greedyPolicy` on `twoAssetWitness` at
`twoAssetInitialNetworkState` (`twoAssetAlertState`): asset `0` is alerted at `loc = 0` while asset
`1` is healthy, so `reactivePolicy` idles (`.travel 0`, immediate cost `0`) whereas `greedyPolicy`
initiates preventive maintenance on asset `0` (`.maintain`, immediate cost `2`). -/
theorem twoAssetWitness_reactive_vs_greedy_eval (order : List RankingCriterion) :
    reactiveAction order twoAssetWitness 0 twoAssetInitialNetworkState.toObsState = .travel 0 ∧
      greedyAction order twoAssetWitness 0 twoAssetInitialNetworkState.toObsState = .maintain ∧
      (reactivePolicy order twoAssetWitness).choose 0
          (fun _ ↦ twoAssetInitialNetworkState) Fin.elim0 = PMF.pure (.travel 0) ∧
      (greedyPolicy order twoAssetWitness).choose 0
          (fun _ ↦ twoAssetInitialNetworkState) Fin.elim0 = PMF.pure .maintain ∧
      reactivePolicy order twoAssetWitness ≠ greedyPolicy order twoAssetWitness ∧
      stepCost twoAssetWitness twoAssetAlertState
          (reactiveAction order twoAssetWitness 0 twoAssetInitialNetworkState.toObsState) = 0 ∧
      stepCost twoAssetWitness twoAssetAlertState
          (greedyAction order twoAssetWitness 0 twoAssetInitialNetworkState.toObsState) = 2 := by
  let o₀ := twoAssetInitialNetworkState.toObsState
  have hloc : o₀.loc = 0 := rfl
  have hph0 : o₀.phase 0 = .alert := (twoAssetWitness.assets 0).phaseOf_alertIdx
  have hph1 : o₀.phase 1 = .healthy := (twoAssetWitness.assets 1).phaseOf_healthyIdx
  have hreac : reactiveAction order twoAssetWitness 0 o₀ = .travel 0 := by
    refine hloc ▸ reactiveAction_eq_idle_of_no_failed order twoAssetWitness 0 fun m ↦ ?_
    fin_cases m
    · change o₀.phase 0 ≠ .failed; rw [hph0]; decide
    · change o₀.phase 1 ≠ .failed; rw [hph1]; decide
  have hcand : greedyCandidates o₀ = {0} := by
    ext m; fin_cases m
    · change (0 : Fin 2) ∈ greedyCandidates o₀ ↔ (0 : Fin 2) ∈ ({0} : Finset (Fin 2))
      simp [mem_greedyCandidates_iff, hph0]
    · change (1 : Fin 2) ∈ greedyCandidates o₀ ↔ (1 : Fin 2) ∈ ({0} : Finset (Fin 2))
      simp [mem_greedyCandidates_iff, hph1]
  have hgreedy : greedyAction order twoAssetWitness 0 o₀ = .maintain := by
    rw [greedyAction_def, rankingHeuristicAction_of_remTime_eq_zero false order twoAssetWitness 0
      rfl, heuristicCandidates_false, hcand, selectRankedAsset_singleton, hloc]
    dsimp only; rw [ite_eq_left rfl]
  have hpol_ne : reactivePolicy order twoAssetWitness ≠ greedyPolicy order twoAssetWitness := by
    intro heq
    have hch := congrArg (fun π : HistoryPolicy twoAssetWitness ↦
      π.choose 0 (fun _ ↦ twoAssetInitialNetworkState) Fin.elim0 .maintain) heq
    rw [reactivePolicy_choose, greedyPolicy_choose] at hch; simp [o₀, hreac, hgreedy] at hch
  have hcost_idle : stepCost twoAssetWitness twoAssetAlertState (.travel 0) = 0 := by
    have h0ne : twoAssetAlertState.state 0 ≠ (twoAssetWitness.assets 0).failedIdx :=
      (twoAssetWitness.assets 0).alertIdx_lt_failedIdx.ne
    have h1ne : twoAssetAlertState.state 1 ≠ (twoAssetWitness.assets 1).failedIdx :=
      (twoAssetWitness.assets 1).healthyIdx_lt_failedIdx.ne
    rw [stepCost_eq_stepCostLiteral_of_not_pm _ _ _ (by simp), stepCostLiteral_def,
      Fin.sum_univ_two, ite_eq_right h0ne, ite_eq_right h1ne,
      show maintInitCost twoAssetWitness twoAssetAlertState (.travel 0) = 0 from rfl]
    norm_num
  refine ⟨hreac, hgreedy, ?_, ?_, hpol_ne, hreac ▸ hcost_idle,
    hgreedy ▸ stepCost_twoAssetWitness_eval.1⟩
  · rw [reactivePolicy_choose]; simp [o₀, hreac]
  · rw [greedyPolicy_choose]; simp [o₀, hgreedy]

/-- Concrete two-candidate observable state on `twoAssetWitness` with asset `0` alerted at the
engineer's location (`loc = 0`) and asset `1` failed (`loc = 1`). -/
def twoAssetAlertAndFailedObs : ObsState 2 where
  phase m := if m = 0 then .alert else .failed
  loc := 0; maintaining := false; remTime := 0; obsElapsed _ := 0
/-- Criterion-order sensitivity on `twoAssetWitness`: at `twoAssetAlertAndFailedObs`, `[F, T, C]`
travels to failed asset `1`, whereas `[T, F, C]` maintains alerted asset `0` at the engineer's
current location. -/
theorem twoAssetWitness_order_sensitivity :
    greedyAction ftcOrder twoAssetWitness 0 twoAssetAlertAndFailedObs = .travel 1 ∧
      greedyAction [.travelTime, .failureTime, .costSavings] twoAssetWitness 0
        twoAssetAlertAndFailedObs = .maintain := by
  let o := twoAssetAlertAndFailedObs
  have hph0 : o.phase 0 = .alert := rfl
  have hph1 : o.phase 1 = .failed := rfl
  have hcand : greedyCandidates o = Finset.univ := by
    ext m; fin_cases m <;> dsimp only
    exacts [by simp [mem_greedyCandidates_iff, hph0], by simp [mem_greedyCandidates_iff, hph1]]
  have hreac_cand : reactiveCandidates o = {1} := by
    ext m; fin_cases m <;> dsimp only
    exacts [by simp [mem_reactiveCandidates_iff, hph0], by simp [mem_reactiveCandidates_iff, hph1]]
  have hftc : greedyAction ftcOrder twoAssetWitness 0 o = .travel 1 := by
    obtain ⟨_, hact⟩ := greedy_prioritizes_failed_of_F_first [.travelTime, .costSavings]
      twoAssetWitness 0 (o := o) ⟨1, hph1⟩
    rw [ftcOrder_def, hact, reactiveAction_def,
      rankingHeuristicAction_of_remTime_eq_zero true _ _ 0 rfl,
      heuristicCandidates_true, hreac_cand, selectRankedAsset_singleton]; decide
  have htfc_sel : selectRankedAsset [.travelTime, .failureTime, .costSavings] twoAssetWitness 0 o
      Finset.univ = some 0 := by
    refine (selectRankedAsset_eq_some_iff _ _ 0 o Finset.univ 0).mpr ⟨Finset.mem_univ 0, ?_⟩
    intro m' _; fin_cases m' <;> dsimp only
    · exact assetRankedLe_refl _ _ 0 o 0
    · rw [assetRankedLe_cons]
      exact Or.inl ((criterionBetter_travelTime_iff _ 0 o 0 1).mpr (Or.inl ⟨rfl, by decide⟩))
  have htfc : greedyAction [.travelTime, .failureTime, .costSavings] twoAssetWitness 0 o =
      .maintain := by
    rw [greedyAction_def, rankingHeuristicAction_of_remTime_eq_zero false _ _ 0 rfl,
      heuristicCandidates_false, hcand, htfc_sel]; rfl
  exact ⟨hftc, htfc⟩

end Papers.arxiv_2105_15119

end
