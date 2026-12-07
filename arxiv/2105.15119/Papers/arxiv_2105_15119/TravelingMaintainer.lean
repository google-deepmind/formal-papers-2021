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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2105_15119.Model
public import Papers.arxiv_2105_15119.ScheduleOptimization
public import Papers.arxiv_2105_15119.Trajectory

/-!
# Traveling Maintainer Heuristic (TMH): Schedule Optimality, Route Selection, and Policy

Formalization of the schedule-optimality analysis, statement-discrepancy counterexamples, full
permutation route optimization, longest-duration uniform random tie-breaking, and $\mathbf{L}_2$
history-policy lift of the Traveling Maintainer Heuristic (TMH) from Section 5.2 and Appendix B of
da Costa et al. (`arXiv:2105.15119v2`), proved under standard Lean axioms.

## Main declarations

- `LiteralConditionsIThroughIV`, `WeightedConditionsIThroughIV`,
  `exists_literalConditions_counterexample`, `exists_weightedConditions_witness`,
  `tmhLiteralOptimize_erratum_early_and_late`, `card_perm_gt_two_pow`,
  `mul_two_pow_lt_card_perm`, `forall_exists_mul_two_pow_lt_card_perm`,
  `eventually_mul_two_pow_lt_card_perm`, `not_card_perm_isBigO_two_pow`: unweighted vs.
  horizon-weighted cost inequalities, explicit counterexamples, joint-satisfiability witness, and
  pointwise and asymptotic permutation-count lower bounds refuting $M! = \mathcal{O}(2^M)$.
- `tmhOptimizeStarts_optimal_deadlineRespecting`, `suffix_delay_suboptimal_of_conditions`,
  `unit_suffix_delay_suboptimal_of_conditions`, `tmhOptimizeStarts_global_optimal_of_weighted`:
  sharp repaired schedule-optimality theorems for `tmhOptimizeStarts`.
- `activeAssets`, `tmhMachineDeadline`, `tmhPermDuration`, `tmhBestPermCost`, `tmhMinCostPerms`,
  `tmhMaxDuration`, `tmhOptimalTiedPerms`, `tmhBestPerm`, `tmhUniformTiedPermPMF`,
  `tmhPermFirstAction`, `tmhAction`, `tmhActionPMF`, `tmhPolicy`, `tmhPolicy_isAdmissible`,
  `tmhPolicy_isObsMeasurable`, `tmhPolicy_isAllowedAt_L2`: permutation route optimization, uniform
  longest-duration tie-breaking `PMF`, admissible DTMPA actions, and $\mathbf{L}_2$-eligible
  `HistoryPolicy` lift.

## Source correspondence

In `solutions.tex` and `appendix.tex` (`arXiv:2105.15119v2`):

- Section 5.2 (``, lines 20–48): `LiteralConditionsIThroughIV`,
  `WeightedConditionsIThroughIV`, `exists_weightedConditions_witness`, `card_perm_gt_two_pow`,
  `mul_two_pow_lt_card_perm`, `forall_exists_mul_two_pow_lt_card_perm`,
  `eventually_mul_two_pow_lt_card_perm`, `not_card_perm_isBigO_two_pow`,
  `tmhOptimizeStarts_optimal_deadlineRespecting`, `suffix_delay_suboptimal_of_conditions`,
  `unit_suffix_delay_suboptimal_of_conditions`, `tmhOptimizeStarts_global_optimal_of_weighted`,
  `activeAssets`, `tmhMachineDeadline`, `tmhPermDuration`, `tmhBestPermCost`,
  `tmhOptimalTiedPerms`, `tmhUniformTiedPermPMF`, `tmhAction`, `tmhActionPMF`, `tmhPolicy`.
- Appendix B (``): `tmpScheduleCost_lt_tmhLiteralOptimize_of_late`,
  `tmhLiteralOptimize_erratum_early_and_late`.

## Formalization Notes

In `solutions.tex` and `appendix.tex` (`arXiv:2105.15119v2`, dated
2021-05-31):

1. Section 5.2 (line 41): conditions `(i)–(iv)` omit the discount factor $\gamma^{d_m - 1}$ (or
   $\gamma^H$ on bounded horizons) on the left-hand sides of `(iii)` and `(iv)`. An explicit
   two-asset witness satisfying all of `(i)–(iv)` (`exists_literalConditions_counterexample`) shows
   voluntary deadline violation achieving strictly lower cost (`22.336 < 22.8`). Repaired in
   `tmhOptimizeStarts_optimal_deadlineRespecting`, `suffix_delay_suboptimal_of_conditions`,
   `unit_suffix_delay_suboptimal_of_conditions`, and `tmhOptimizeStarts_global_optimal_of_weighted`.
2. Appendix B (``, lines 68–75): `δ = t^σ_opt(2i) - T^f_{σ(i)}` reverses the
   sign of slack and omits the `- 1` PM margin, leaving slack-positive early PM schedules unchanged
   while delaying already-late CM schedules and increasing cost under `(ii)`, and accesses
   out-of-bounds index `0` when `i = 0` (`tmhLiteralOptimize_erratum_early_and_late`).
3. Section 5.2 (line 45): `|\Sigma_{\mathcal{M}_t}| = |\mathcal{M}_t|!` strictly exceeds $2^M$ for
   all $M \ge 4$ (`card_perm_gt_two_pow`) and strictly exceeds $C \cdot 2^M$ for all $M \ge C + 4$
   (`mul_two_pow_lt_card_perm`, `forall_exists_mul_two_pow_lt_card_perm`,
   `eventually_mul_two_pow_lt_card_perm`), so $M!$ is not $\mathcal{O}(2^M)$
   (`not_card_perm_isBigO_two_pow`).
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2105_15119

open Asymptotics Filter ProbabilityTheory

/-! ### Subsection 1: Counterexamples, asymptotic complexity, and schedule-optimality theorems -/

/-- Unweighted four-part cost-dominance predicate requiring for every asset $m \in \mathrm{Fin}\,M$
that $\gamma \bar{c}_m^{\mathrm{CM}} > \bar{c}_m^{\mathrm{PM}}$,
$c_m^{\mathrm{DT}} + \gamma \bar{c}_m^{\mathrm{CM}} > \bar{c}_m^{\mathrm{CM}}$, and both marginal
penalties strictly exceed $\sum_{m' \ne m} (1 - \gamma) \bar{c}_{m'}^{\mathrm{PM}}$. -/
def LiteralConditionsIThroughIV {M : ℕ} (a : Fin M → AssetDegradation) (γ : ℝ) : Prop :=
  ∀ m : Fin M,
    γ * combinedCMCost (a m) γ > combinedPMCost (a m) γ ∧
    (a m).dtCost + γ * combinedCMCost (a m) γ > combinedCMCost (a m) γ ∧
    γ * combinedCMCost (a m) γ - combinedPMCost (a m) γ >
      ∑ m' ∈ Finset.univ.erase m, (1 - γ) * combinedPMCost (a m') γ ∧
    (a m).dtCost + (γ - 1) * combinedCMCost (a m) γ >
      ∑ m' ∈ Finset.univ.erase m, (1 - γ) * combinedPMCost (a m') γ

/-- Horizon-discount-weighted cost-dominance predicate weighting the marginal deadline-crossing and
corrective-delay penalties on asset $m$ by $\gamma^H$ relative to
$\sum_{m' \ne m} (1 - \gamma) \bar{c}_{m'}^{\mathrm{PM}}$. -/
def WeightedConditionsIThroughIV {M : ℕ} (a : Fin M → AssetDegradation) (γ : ℝ) (H : ℕ) :
    Prop :=
  ∀ m : Fin M,
    γ * combinedCMCost (a m) γ > combinedPMCost (a m) γ ∧
    (a m).dtCost + γ * combinedCMCost (a m) γ > combinedCMCost (a m) γ ∧
    γ ^ H * (γ * combinedCMCost (a m) γ - combinedPMCost (a m) γ) >
      ∑ m' ∈ Finset.univ.erase m, (1 - γ) * combinedPMCost (a m') γ ∧
    γ ^ H * ((a m).dtCost + (γ - 1) * combinedCMCost (a m) γ) >
      ∑ m' ∈ Finset.univ.erase m, (1 - γ) * combinedPMCost (a m') γ

private lemma sum_erase_comp_le {k M : ℕ} {f : Fin M → ℝ} (hf : ∀ m, 0 ≤ f m)
    {r : Fin k → Fin M} (hr : Function.Injective r) (j : Fin k) :
    ∑ i ∈ Finset.univ.erase j, f (r i) ≤ ∑ m' ∈ Finset.univ.erase (r j), f m' := by
  have hinj : ∀ i ∈ Finset.univ.erase j, ∀ i' ∈ Finset.univ.erase j, r i = r i' → i = i' :=
    fun _ _ _ _ h ↦ hr h
  rw [← Finset.sum_image (f := f) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun m _ _ ↦ hf m)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
  exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hi).1 (hr h), Finset.mem_univ _⟩

/-- Transfer of `WeightedConditionsIThroughIV` from a network to any injective route when
$0 \le \gamma \le 1$. -/
theorem WeightedConditionsIThroughIV.comp_injective {k M : ℕ} {a : Fin M → AssetDegradation}
    {γ : ℝ} {H : ℕ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hcond : WeightedConditionsIThroughIV a γ H) {r : Fin k → Fin M} (hr : Function.Injective r) :
    WeightedConditionsIThroughIV (a ∘ r) γ H := by
  intro j
  rcases hcond (r j) with ⟨h1, h2, h3, h4⟩
  have hsum : ∑ i ∈ Finset.univ.erase j, (1 - γ) * combinedPMCost (a (r i)) γ ≤
      ∑ m' ∈ Finset.univ.erase (r j), (1 - γ) * combinedPMCost (a m') γ :=
    sum_erase_comp_le (fun m ↦ mul_nonneg (sub_nonneg.mpr hγ₁) (combinedPMCost_nonneg _ hγ₀)) hr j
  exact ⟨h1, h2, lt_of_le_of_lt hsum h3, lt_of_le_of_lt hsum h4⟩

/-- Explicit two-asset network with $\gamma = 4/5$, unit travel and maintenance durations,
`IsCostOrdered`, and deadlines $(10, 3)$ where `LiteralConditionsIThroughIV` holds for both assets,
`tmhOptimizeStarts` (`![0, 2]`) respects both deadlines with cost $22.8$, yet `![1, 3]` voluntarily
violates asset `1`'s deadline and achieves strictly lower cost $22.336 < 22.8$. -/
theorem exists_literalConditions_counterexample :
    ∃ (net : MaintenanceNetwork 2) (d sOpt sViol : Fin 2 → ℕ) (γ : ℝ),
      net.IsCostOrdered ∧ net.travelTime 0 1 = 1 ∧
      (∀ m, (net.assets m).pmDuration = 1 ∧ (net.assets m).cmDuration = 1) ∧
      0 < γ ∧ γ < 1 ∧ LiteralConditionsIThroughIV net.assets γ ∧
      sOpt = tmhOptimizeStarts 0 (fun _ ↦ net.travelTime 0 1) net.assets d ∧
      IsFeasibleSchedule 0 (fun _ ↦ net.travelTime 0 1) net.assets d sOpt ∧
      IsDeadlineRespecting d sOpt ∧
      IsFeasibleSchedule 0 (fun _ ↦ net.travelTime 0 1) net.assets d sViol ∧
      ¬ IsDeadlineRespecting d sViol ∧
      tmpScheduleCost net.assets γ d sOpt = 114 / 5 ∧
      tmpScheduleCost net.assets γ d sViol = 2792 / 125 ∧
      tmpScheduleCost net.assets γ d sViol < tmpScheduleCost net.assets γ d sOpt := by
  let a0 : AssetDegradation :=
    { healthyStates := 1, alertStates := 1, stepLaw := fun _ ↦ PMF.pure 1,
      pmDuration := 1, cmDuration := 1, pmCost := 0, cmCost := 15, dtCost := 10 }
  let a1 : AssetDegradation :=
    { healthyStates := 1, alertStates := 1, stepLaw := fun _ ↦ PMF.pure 1,
      pmDuration := 1, cmDuration := 1, pmCost := 0, cmCost := 8, dtCost := 20 }
  let net : MaintenanceNetwork 2 :=
    { assets := ![a0, a1], travelTime := fun i j ↦ if i = j then 0 else 1 }
  let d : Fin 2 → ℕ := ![10, 3]
  let sOpt : Fin 2 → ℕ := ![0, 2]
  let sViol : Fin 2 → ℕ := ![1, 3]
  have h0 : tmhInitialStarts 0 (fun _ ↦ net.travelTime 0 1) net.assets d ⟨0, by decide⟩ = 0 :=
    tmhInitialStarts_zero _ _ _ _ (by decide)
  have h1 : tmhInitialStarts 0 (fun _ ↦ net.travelTime 0 1) net.assets d ⟨1, by decide⟩ = 2 := by
    rw [show (⟨1, by decide⟩ : Fin 2) = ⟨0 + 1, by decide⟩ from rfl, tmhInitialStarts_succ]
    dsimp only; rw [h0]; simp [net, a0, d]
  have hdel1 : tmhDelay d (tmhInitialStarts 0 (fun _ ↦ net.travelTime 0 1) net.assets d)
      ⟨1, by decide⟩ = 0 := by
    rw [show (⟨1, by decide⟩ : Fin 2) = ⟨2 - 1, by decide⟩ from rfl,
      tmhDelay_last _ _ (by decide), tmhSlackCap_def, ite_eq_left (by rw [h1]; decide), h1]
    decide
  have hdel0 : tmhDelay d (tmhInitialStarts 0 (fun _ ↦ net.travelTime 0 1) net.assets d)
      ⟨0, by decide⟩ = 0 := by
    rw [show (⟨0, by decide⟩ : Fin 2) = ⟨0, Nat.lt_of_succ_lt (by decide)⟩ from rfl,
      tmhDelay_succ _ _ (i := 0) (by decide), hdel1]
    exact min_zero _
  have hcOpt : tmpScheduleCost net.assets (4 / 5) d sOpt = 114 / 5 := by
    simp [tmpScheduleCost_def, Fin.sum_univ_two, tmpMachineCost_def,
      combinedPMCost_def, net, a0, a1, d, sOpt]
    norm_num
  have hcViol : tmpScheduleCost net.assets (4 / 5) d sViol = 2792 / 125 := by
    simp [tmpScheduleCost_def, Fin.sum_univ_two, tmpMachineCost_def,
      combinedPMCost_def, combinedCMCost_def, net, a0, a1, d, sViol]
    norm_num
  refine ⟨net, d, sOpt, sViol, 4 / 5, ?_, rfl, ?_, by norm_num, by norm_num, ?_,
    ?_, ?_, ?_, ?_, ?_, hcOpt, hcViol, by rw [hcOpt, hcViol]; norm_num⟩
  · rw [MaintenanceNetwork.isCostOrdered_iff]
    intro m; fin_cases m <;> simp [net, a0, a1]
  · intro m; fin_cases m <;> simp [net, a0, a1]
  · intro m; fin_cases m <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [net, a0, a1, combinedPMCost_def, combinedCMCost_def, Fin.sum_univ_two] <;> norm_num
  · ext i; fin_cases i
    · change sOpt ⟨0, by decide⟩ = tmhOptimizeStarts 0 (fun _ ↦ net.travelTime 0 1)
        net.assets d ⟨0, by decide⟩
      rw [tmhOptimizeStarts_def, h0, hdel0]; rfl
    · change sOpt ⟨1, by decide⟩ = tmhOptimizeStarts 0 (fun _ ↦ net.travelTime 0 1)
        net.assets d ⟨1, by decide⟩
      rw [tmhOptimizeStarts_def, h1, hdel1]; rfl
  · refine ⟨fun _ ↦ le_rfl, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    simp [sOpt, net, a0, d]
  · intro i; fin_cases i <;> decide
  · refine ⟨fun _ ↦ Nat.zero_le 1, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    simp [sViol, net, a0, d]
  · intro h; exact absurd (h 1) (by simp [sViol, d])

/-- On late schedules (`∀ i, d i ≤ s i` and `d (k - 1) < s (k - 1)`) where corrective delay
strictly increases cost (`c^{\mathrm{DT}} + \gamma \bar{c}^{\mathrm{CM}} > \bar{c}^{\mathrm{CM}}`),
`tmhLiteralOptimize` strictly increases total discounted cost for $\gamma > 0$. -/
theorem tmpScheduleCost_lt_tmhLiteralOptimize_of_late {k : ℕ} (hk : 0 < k)
    {a : Fin k → AssetDegradation} {d s : Fin k → ℕ} {γ : ℝ} (hγ₀ : 0 < γ)
    (hii : ∀ i : Fin k, (a i).dtCost + γ * combinedCMCost (a i) γ > combinedCMCost (a i) γ)
    (hlate : ∀ i : Fin k, d i ≤ s i)
    (hlast : d ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ < s ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) :
    tmpScheduleCost a γ d s < tmpScheduleCost a γ d (tmhLiteralOptimize s d) := by
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  have hlt_last := tmhLiteralOptimize_last_gt_of_lt hk hlast
  have hle_all : ∀ i, tmpMachineCost (a i) γ (d i) (s i) ≤
      tmpMachineCost (a i) γ (d i) (tmhLiteralOptimize s d i) := fun i ↦
    tmpMachineCost_cm_mono hγ₀ (hii i) (hlate i) (self_le_tmhLiteralOptimize s d i)
  have hlt_cost : tmpMachineCost (a last) γ (d last) (s last) <
      tmpMachineCost (a last) γ (d last) (tmhLiteralOptimize s d last) :=
    tmpMachineCost_cm_lt_of_lt hγ₀ (hii last) (hlate last) hlt_last
  exact Finset.sum_lt_sum (fun i _ ↦ hle_all i) ⟨last, Finset.mem_univ last, hlt_cost⟩

/-- Single-asset witness showing `tmhLiteralOptimize` leaves an early slack-positive PM schedule
unchanged (strictly suboptimal relative to `tmhOptimizeStarts`), while on an already-late CM
schedule it strictly delays repair and strictly increases discounted cost. -/
theorem tmhLiteralOptimize_erratum_early_and_late :
    ∃ (a : Fin 1 → AssetDegradation) (dEarly dLate sEarly sLate : Fin 1 → ℕ) (γ : ℝ),
      (a 0).IsCostOrdered ∧ 0 < γ ∧ γ < 1 ∧ LiteralConditionsIThroughIV a γ ∧
      sEarly = tmhInitialStarts 0 (fun j ↦ Fin.elim0 j) a dEarly ∧
      tmhLiteralOptimize sEarly dEarly = sEarly ∧
      tmpScheduleCost a γ dEarly (tmhOptimizeStarts 0 (fun j ↦ Fin.elim0 j) a dEarly) <
        tmpScheduleCost a γ dEarly (tmhLiteralOptimize sEarly dEarly) ∧
      dLate 0 < sLate 0 ∧
      sLate 0 < tmhLiteralOptimize sLate dLate 0 ∧
      tmpScheduleCost a γ dLate sLate <
        tmpScheduleCost a γ dLate (tmhLiteralOptimize sLate dLate) := by
  let a0 : AssetDegradation :=
    { healthyStates := 1, alertStates := 1, stepLaw := fun _ ↦ PMF.pure 1,
      pmDuration := 1, cmDuration := 1, pmCost := 0, cmCost := 10, dtCost := 5 }
  let a : Fin 1 → AssetDegradation := fun _ ↦ a0
  let dEarly : Fin 1 → ℕ := fun _ ↦ 3
  let dLate : Fin 1 → ℕ := fun _ ↦ 1
  let sEarly : Fin 1 → ℕ := tmhInitialStarts 0 (fun j ↦ Fin.elim0 j) a dEarly
  let sLate : Fin 1 → ℕ := fun _ ↦ 2
  have hs0 : sEarly ⟨0, Nat.zero_lt_one⟩ = 0 := tmhInitialStarts_zero _ _ _ _ Nat.zero_lt_one
  have hs_lt : sEarly ⟨0, Nat.zero_lt_one⟩ < dEarly ⟨0, Nat.zero_lt_one⟩ := by rw [hs0]; decide
  have hlit : tmhLiteralOptimize sEarly dEarly = sEarly :=
    tmhLiteralOptimize_eq_self_of_lt Nat.zero_lt_one hs_lt
  have hdel : tmhDelay dEarly sEarly ⟨0, Nat.zero_lt_one⟩ = 2 := by
    rw [show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = ⟨1 - 1, Nat.sub_lt Nat.zero_lt_one Nat.zero_lt_one⟩
      from rfl, tmhDelay_last dEarly sEarly Nat.zero_lt_one, tmhSlackCap_def, ite_eq_left hs_lt,
      hs0]
    decide
  have hopt : tmhOptimizeStarts 0 (fun j ↦ Fin.elim0 j) a dEarly 0 = 2 := by
    change sEarly ⟨0, Nat.zero_lt_one⟩ + tmhDelay dEarly sEarly ⟨0, Nat.zero_lt_one⟩ = 2
    rw [hs0, hdel]
  refine ⟨a, dEarly, dLate, sEarly, sLate, 4 / 5, ?_, by norm_num, by norm_num, ?_,
    rfl, hlit, ?_, by decide, tmhLiteralOptimize_last_gt_of_lt Nat.zero_lt_one (by decide), ?_⟩
  · rw [AssetDegradation.isCostOrdered_iff]; norm_num [a, a0]
  · intro m; fin_cases m
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [Finset.univ_unique, a, a0, combinedPMCost_def, combinedCMCost_def] <;> norm_num
  · rw [hlit, tmpScheduleCost_def, Fin.sum_univ_one, tmpScheduleCost_def, Fin.sum_univ_one]
    have hopt_lt : tmhOptimizeStarts 0 (fun j ↦ Fin.elim0 j) a dEarly 0 < dEarly 0 := by
      rw [hopt]; decide
    have hs_lt0 : sEarly 0 < dEarly 0 := hs_lt
    rw [tmpMachineCost_of_lt _ _ hopt_lt, tmpMachineCost_of_lt _ _ hs_lt0, hopt]
    have hs0' : sEarly 0 = 0 := hs0
    rw [hs0']
    simp [combinedPMCost_def, a, a0]; norm_num
  · refine tmpScheduleCost_lt_tmhLiteralOptimize_of_late Nat.zero_lt_one (by norm_num) ?_
      (fun _ ↦ by decide) (by decide)
    intro i; simp [a, a0, combinedCMCost_def]; norm_num

/-- The number of permutations of `Fin M` equals $M!$ and strictly exceeds $2^M$ for all
$M \ge 4$. -/
theorem card_perm_gt_two_pow {M : ℕ} (hM : 4 ≤ M) :
    Fintype.card (Equiv.Perm (Fin M)) = Nat.factorial M ∧
      2 ^ M < Fintype.card (Equiv.Perm (Fin M)) := by
  have hcard : Fintype.card (Equiv.Perm (Fin M)) = Nat.factorial M := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hgt : ∀ n : ℕ, 4 ≤ n → 2 ^ n < Nat.factorial n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ, Nat.factorial_succ]
      calc 2 ^ n * 2 < Nat.factorial n * 2 := Nat.mul_lt_mul_of_pos_right ih (by norm_num)
        _ ≤ Nat.factorial n * (n + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = (n + 1) * Nat.factorial n := Nat.mul_comm _ _
  exact ⟨hcard, hcard ▸ hgt M hM⟩

private lemma two_pow_mul_two_pow_add_four_lt_factorial (k : ℕ) :
    2 ^ k * 2 ^ (k + 4) < Nat.factorial (k + 4) := by
  induction k with
  | zero => decide
  | succ k ih =>
    calc 2 ^ (k + 1) * 2 ^ (k + 1 + 4)
        = 2 ^ k * 2 ^ (k + 4) * 4 := by ring
      _ < Nat.factorial (k + 4) * 4 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ Nat.factorial (k + 4) * (k + 5) := Nat.mul_le_mul_left _ (by omega)
      _ = Nat.factorial (k + 1 + 4) := by
        rw [show k + 1 + 4 = (k + 4) + 1 by omega, Nat.factorial_succ (k + 4), Nat.mul_comm]

/-- Quantitative super-exponential lower bound: for every constant $C \in \mathbb{N}$ and every
$M \ge C + 4$, $C \cdot 2^M < |\mathrm{Perm}(\mathrm{Fin}\,M)| = M!$. -/
theorem mul_two_pow_lt_card_perm {C M : ℕ} (hM : C + 4 ≤ M) :
    C * 2 ^ M < Fintype.card (Equiv.Perm (Fin M)) := by
  rw [Fintype.card_perm, Fintype.card_fin]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, M = k + 4 := ⟨M - 4, by omega⟩
  have hCk : C ≤ k := by omega
  have hCpow : C ≤ 2 ^ k :=
    le_trans C.lt_two_pow_self.le (Nat.pow_le_pow_right (by decide) hCk)
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hCpow)
    (two_pow_mul_two_pow_add_four_lt_factorial k)

/-- For every constant $C \in \mathbb{N}$, there exists $M \in \mathbb{N}$ such that
$C \cdot 2^M < |\mathrm{Perm}(\mathrm{Fin}\,M)|$. -/
theorem forall_exists_mul_two_pow_lt_card_perm (C : ℕ) :
    ∃ M : ℕ, C * 2 ^ M < Fintype.card (Equiv.Perm (Fin M)) :=
  ⟨C + 4, mul_two_pow_lt_card_perm le_rfl⟩

/-- Eventual super-exponential dominance: for every real constant $c \in \mathbb{R}$,
$c \cdot 2^M < |\mathrm{Perm}(\mathrm{Fin}\,M)|$ holds eventually as $M \to \infty$. -/
theorem eventually_mul_two_pow_lt_card_perm (c : ℝ) :
    ∀ᶠ M : ℕ in Filter.atTop, c * (2 : ℝ) ^ M < (Fintype.card (Equiv.Perm (Fin M)) : ℝ) := by
  obtain ⟨C, hC⟩ := exists_nat_ge c
  refine Filter.eventually_atTop.mpr ⟨C + 4, fun M hM ↦ ?_⟩
  have hle : c * (2 : ℝ) ^ M ≤ (C : ℝ) * (2 : ℝ) ^ M :=
    mul_le_mul_of_nonneg_right hC (pow_nonneg (by norm_num) M)
  have hlt : ((C * 2 ^ M : ℕ) : ℝ) < (Fintype.card (Equiv.Perm (Fin M)) : ℝ) := by
    exact_mod_cast mul_two_pow_lt_card_perm hM
  push_cast at hlt
  exact lt_of_le_of_lt hle hlt

/-- Asymptotic big-$\mathcal{O}$ refutation: the permutation count
$M \mapsto |\mathrm{Perm}(\mathrm{Fin}\,M)| = M!$ is not $\mathcal{O}(2^M)$ as $M \to \infty$. -/
theorem not_card_perm_isBigO_two_pow :
    ¬ ((fun M : ℕ ↦ (Fintype.card (Equiv.Perm (Fin M)) : ℝ)) =O[Filter.atTop]
      (fun M : ℕ ↦ (2 : ℝ) ^ M)) := by
  rw [Asymptotics.isBigO_iff]
  rintro ⟨c, hc⟩
  obtain ⟨M, hle, hlt⟩ := (hc.and (eventually_mul_two_pow_lt_card_perm c)).exists
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (by norm_num) M)] at hle
  linarith

private lemma sched_excess_step_le {k : ℕ} {θ₀ : ℕ} {θ : Fin (k - 1) → ℕ}
    {a : Fin k → AssetDegradation} {d s₁ s₂ : Fin k → ℕ}
    (h2 : IsFeasibleSchedule θ₀ θ a d s₂) (hle : ∀ i : Fin k, s₁ i ≤ s₂ i)
    (hdur : ∀ i : Fin k, maintDuration (a i) (d i) (s₁ i) ≤ maintDuration (a i) (d i) (s₂ i))
    (hs1 : ∀ (i : ℕ) (hi : i + 1 < k),
      s₁ ⟨i + 1, hi⟩ = s₁ ⟨i, Nat.lt_of_succ_lt hi⟩ +
        maintDuration (a ⟨i, Nat.lt_of_succ_lt hi⟩) (d ⟨i, Nat.lt_of_succ_lt hi⟩)
          (s₁ ⟨i, Nat.lt_of_succ_lt hi⟩) + θ ⟨i, Nat.lt_sub_of_add_lt hi⟩)
    {i : ℕ} (hi : i + 1 < k) :
    s₂ ⟨i, Nat.lt_of_succ_lt hi⟩ - s₁ ⟨i, Nat.lt_of_succ_lt hi⟩ ≤
      s₂ ⟨i + 1, hi⟩ - s₁ ⟨i + 1, hi⟩ := by
  have h1le := hle ⟨i, Nat.lt_of_succ_lt hi⟩
  have h2le := hle ⟨i + 1, hi⟩
  have hf := h2.2 i hi
  change s₂ ⟨i, _⟩ + maintDuration _ _ _ + θ ⟨i, _⟩ ≤ s₂ ⟨i + 1, hi⟩ at hf
  have hdur_i := hdur ⟨i, Nat.lt_of_succ_lt hi⟩
  have htight := hs1 i hi
  omega

private lemma sched_excess_le_of_le {k : ℕ} {θ₀ : ℕ} {θ : Fin (k - 1) → ℕ}
    {a : Fin k → AssetDegradation} {d s : Fin k → ℕ}
    (hdur : ∀ i : Fin k, (a i).pmDuration ≤ (a i).cmDuration)
    (hs : IsFeasibleSchedule θ₀ θ a d s) {i j : Fin k} (hij : i ≤ j) :
    s i - tmhInitialStarts θ₀ θ a d i ≤ s j - tmhInitialStarts θ₀ θ a d j := by
  let sInit := tmhInitialStarts θ₀ θ a d
  have hinit_le : ∀ x, sInit x ≤ s x := tmhInitialStarts_le_of_feasible hdur hs
  have hstep : ∀ (n : ℕ) (hn : n + 1 < k),
      s ⟨n, Nat.lt_of_succ_lt hn⟩ - sInit ⟨n, Nat.lt_of_succ_lt hn⟩ ≤
        s ⟨n + 1, hn⟩ - sInit ⟨n + 1, hn⟩ := fun n hn ↦
    sched_excess_step_le hs hinit_le
      (fun x ↦ maintDuration_le_of_le (hdur x) (d x) (hinit_le x))
      (fun m hm ↦ by dsimp only [sInit]; rw [tmhInitialStarts_succ θ₀ θ a d hm]; rfl) hn
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show i.1 ≤ j.1 from hij)
  induction m generalizing j with
  | zero => exact (Fin.ext hm ▸ le_rfl)
  | succ m ih =>
    have hm1 : i.1 + m < k := by omega
    have hj_lt : i.1 + m + 1 < k := by omega
    rw [show j = ⟨i.1 + m + 1, hj_lt⟩ from Fin.ext (by omega)]
    exact le_trans (ih (Fin.mk_le_mk.mpr (by omega)) rfl) (hstep (i.1 + m) hj_lt)

/-- For $0 \le \gamma \le 1$, whenever the tight schedule `tmhInitialStarts` respects all
deadlines, `tmhOptimizeStarts` minimizes `tmpScheduleCost` over all feasible deadline-respecting
schedules. -/
theorem tmhOptimizeStarts_optimal_deadlineRespecting {k : ℕ} {θ₀ : ℕ} {θ : Fin (k - 1) → ℕ}
    {a : Fin k → AssetDegradation} {d s : Fin k → ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hinit : IsDeadlineRespecting d (tmhInitialStarts θ₀ θ a d))
    (hs : IsFeasibleSchedule θ₀ θ a d s) (hsd : IsDeadlineRespecting d s) :
    tmpScheduleCost a γ d (tmhOptimizeStarts θ₀ θ a d) ≤ tmpScheduleCost a γ d s := by
  let sInit := tmhInitialStarts θ₀ θ a d; let sOpt := tmhOptimizeStarts θ₀ θ a d
  have hinit_le : ∀ i, sInit i ≤ s i := tmhInitialStarts_le_of_deadlineRespecting hinit hs hsd
  have hcap : ∀ i, s i - sInit i ≤ tmhSlackCap d sInit i := fun i ↦ by
    have hsi := hsd i; rw [tmhSlackCap_def, ite_eq_left (hinit i)]; omega
  have hmono : ∀ (i : ℕ) (hi : i + 1 < k),
      s ⟨i, Nat.lt_of_succ_lt hi⟩ - sInit ⟨i, Nat.lt_of_succ_lt hi⟩ ≤
        s ⟨i + 1, hi⟩ - sInit ⟨i + 1, hi⟩ := fun i hi ↦
    sched_excess_step_le hs hinit_le
      (fun j ↦ by dsimp only [sInit]; simp [hinit j, hsd j])
      (fun n hn ↦ by dsimp only [sInit]; rw [tmhInitialStarts_succ θ₀ θ a d hn]; rfl) hi
  have hs_le_opt : ∀ i, s i ≤ sOpt i := fun i ↦ by
    have hd := le_tmhDelay_of_mono_le hcap hmono i; have hi := hinit_le i
    have hopt_def : sOpt i = sInit i + tmhDelay d sInit i := rfl; omega
  have hopt_dr := isDeadlineRespecting_tmhOptimizeStarts θ₀ θ a d hinit
  exact Finset.sum_le_sum fun i _ ↦
    tmpMachineCost_antitone_lt (a i) hγ₀ hγ₁ (hs_le_opt i) (hopt_dr i)

/-- Under `LiteralConditionsIThroughIV` and $t_m^{\mathrm{PM}} \le t_m^{\mathrm{CM}}$, any feasible
schedule agreeing with a reference schedule `sRef` on prefix $0 \dots j-1$ and delaying $j$ across
its deadline (or delaying an already-late CM $j$) is strictly suboptimal relative to clamping $j$
back (`d j - 1` or `sRef j`), which remains feasible. -/
theorem suffix_delay_suboptimal_of_conditions {k : ℕ} {θ₀ : ℕ} {θ : Fin (k - 1) → ℕ}
    {a : Fin k → AssetDegradation} {d sRef s : Fin k → ℕ} {γ : ℝ} (hγ₀ : 0 < γ)
    (hcond : LiteralConditionsIThroughIV a γ)
    (hdur : ∀ i : Fin k, (a i).pmDuration ≤ (a i).cmDuration)
    (href : IsFeasibleSchedule θ₀ θ a d sRef) (hs : IsFeasibleSchedule θ₀ θ a d s)
    (j : Fin k) (hpref : ∀ i : Fin k, i < j → s i = sRef i)
    (hdelay : (sRef j < d j ∧ d j ≤ s j) ∨ (d j ≤ sRef j ∧ sRef j < s j)) :
    let clamped := if sRef j < d j then d j - 1 else sRef j
    IsFeasibleSchedule θ₀ θ a d (Function.update s j clamped) ∧
      tmpScheduleCost a γ d (Function.update s j clamped) < tmpScheduleCost a γ d s := by
  intro clamped; let s' := Function.update s j clamped
  have hcl_lt_s : clamped < s j := by
    rcases hdelay with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [clamped, ite_eq_left h1]; omega
    · simp only [clamped, ite_eq_right (not_lt.mpr h1)]; exact h2
  have href_le_cl : sRef j ≤ clamped := by
    rcases hdelay with ⟨h1, _⟩ | ⟨h1, _⟩
    · simp only [clamped, ite_eq_left h1]; omega
    · simp only [clamped, ite_eq_right (not_lt.mpr h1)]; exact le_rfl
  have hfeas' : IsFeasibleSchedule θ₀ θ a d s' := by
    refine ⟨fun hk ↦ ?_, fun i hi ↦ ?_⟩
    · by_cases hj0 : j = ⟨0, hk⟩
      · subst hj0; simpa [s'] using le_trans (href.1 hk) href_le_cl
      · simpa [s', Function.update_of_ne (Ne.symm hj0)] using hs.1 hk
    · by_cases hi1 : (⟨i + 1, hi⟩ : Fin k) = j
      · have hne : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin k) ≠ j := by
          intro h; apply_fun Fin.val at h hi1; simp at h hi1; omega
        have hltj : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin k) < j := by
          rw [← hi1]; exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)
        have heq_prev : s' ⟨i, Nat.lt_of_succ_lt hi⟩ = sRef ⟨i, Nat.lt_of_succ_lt hi⟩ := by
          simpa [s', Function.update_of_ne hne] using hpref _ hltj
        have heq_next : s' ⟨i + 1, hi⟩ = clamped := by simp [s', hi1]
        have hrf := href.2 i hi; rw [hi1] at hrf; rw [heq_prev, heq_next]; omega
      · by_cases hi0 : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin k) = j
        · have hdur_cl := maintDuration_le_of_le (hdur j) (d j) hcl_lt_s.le
          have hs_step := hs.2 i hi
          change s ⟨i, _⟩ + maintDuration _ _ _ + θ ⟨i, _⟩ ≤ s ⟨i + 1, hi⟩ at hs_step
          simp only [s', Function.update_of_ne hi1, hi0, Function.update_self]
          change clamped + maintDuration (a j) (d j) clamped + θ ⟨i, _⟩ ≤ s ⟨i + 1, hi⟩
          rw [hi0] at hs_step; omega
        · simpa [s', Function.update_of_ne hi0, Function.update_of_ne hi1] using hs.2 i hi
  have hcost_j : tmpMachineCost (a j) γ (d j) clamped < tmpMachineCost (a j) γ (d j) (s j) := by
    rcases hcond j with ⟨hc1, hc2, _, _⟩
    rcases hdelay with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hcl_eq : clamped = d j - 1 := ite_eq_left h1
      have hstep := tmpMachineCost_succ_sub_at_deadline (a j) γ (lt_of_le_of_lt (Nat.zero_le _) h1)
      have hpos : 0 < γ ^ (d j - 1) * (γ * combinedCMCost (a j) γ - combinedPMCost (a j) γ) :=
        mul_pos (pow_pos hγ₀ _) (by linarith)
      have hcm := tmpMachineCost_cm_mono hγ₀ hc2 le_rfl h2
      rw [hcl_eq]; linarith
    · rw [show clamped = sRef j from ite_eq_right (not_lt.mpr h1)]
      exact tmpMachineCost_cm_lt_of_lt hγ₀ hc2 h1 h2
  refine ⟨hfeas', Finset.sum_lt_sum (fun i _ ↦ ?_)
    ⟨j, Finset.mem_univ j, by simpa [s'] using hcost_j⟩⟩
  by_cases hij : i = j
  · subst hij; simpa [s'] using hcost_j.le
  · change tmpMachineCost _ _ _ (Function.update s j clamped i) ≤ _
    rw [Function.update_of_ne hij]

private lemma cost_diff_unit_step_bound {a : AssetDegradation} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hi : γ * combinedCMCost a γ > combinedPMCost a γ)
    (hii : (a.dtCost : ℝ) + γ * combinedCMCost a γ > combinedCMCost a γ)
    {d u : ℕ} {w : ℝ} (hw : 0 < w) (hw_le : γ ^ u ≤ w) :
    -(w * ((1 - γ) * combinedPMCost a γ)) ≤
      tmpMachineCost a γ d (u + 1) - tmpMachineCost a γ d u := by
  have hcpm : 0 ≤ (1 - γ) * combinedPMCost a γ :=
    mul_nonneg (sub_nonneg.mpr hγ₁.le) (combinedPMCost_nonneg a hγ₀.le)
  have hnn : 0 ≤ w * ((1 - γ) * combinedPMCost a γ) := mul_nonneg hw.le hcpm
  by_cases hlt1 : u + 1 < d
  · rw [← neg_sub (tmpMachineCost a γ d u), tmpMachineCost_sub_succ_of_lt a γ hlt1]; nlinarith
  · by_cases hlt0 : u < d
    · have hdeq : d = u + 1 := by omega
      subst d; have hsub := tmpMachineCost_succ_sub_at_deadline a γ (show 0 < u + 1 by omega)
      rw [Nat.add_sub_cancel] at hsub
      have hpos : 0 ≤ γ ^ u * (γ * combinedCMCost a γ - combinedPMCost a γ) :=
        mul_nonneg (pow_nonneg hγ₀.le _) (by linarith)
      linarith
    · have hsub := tmpMachineCost_succ_sub_of_le a γ (not_lt.mp hlt0)
      have hpos : 0 ≤ γ ^ u * ((a.dtCost : ℝ) + (γ - 1) * combinedCMCost a γ) :=
        mul_nonneg (pow_nonneg hγ₀.le _) (by linarith)
      linarith

private lemma sum_cost_diff_gt_of_weighted_unit_step {k : ℕ} {a : Fin k → AssetDegradation}
    {d u v : Fin k → ℕ} {γ wL wR : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hwR : 0 < wR)
    (h12 : ∀ i, γ * combinedCMCost (a i) γ > combinedPMCost (a i) γ ∧
      (a i).dtCost + γ * combinedCMCost (a i) γ > combinedCMCost (a i) γ)
    (j : Fin k) (hwj : wL ≤ γ ^ (u j)) (hvj : v j = u j + 1) (hdj : d j ≤ v j)
    (h3j : wL * (γ * combinedCMCost (a j) γ - combinedPMCost (a j) γ) >
      ∑ i ∈ Finset.univ.erase j, wR * ((1 - γ) * combinedPMCost (a i) γ))
    (h4j : wL * ((a j).dtCost + (γ - 1) * combinedCMCost (a j) γ) >
      ∑ i ∈ Finset.univ.erase j, wR * ((1 - γ) * combinedPMCost (a i) γ))
    (hother : ∀ i ∈ Finset.univ.erase j,
      (v i = u i) ∨ (v i = u i + 1 ∧ γ ^ (u i) ≤ wR)) :
    tmpScheduleCost a γ d u < tmpScheduleCost a γ d v := by
  have hj_diff : ∑ i ∈ Finset.univ.erase j, wR * ((1 - γ) * combinedPMCost (a i) γ) <
      tmpMachineCost (a j) γ (d j) (v j) - tmpMachineCost (a j) γ (d j) (u j) := by
    rw [hvj]; by_cases hlt : u j < d j
    · have hdeq : d j = u j + 1 := by omega
      have hsub := tmpMachineCost_succ_sub_at_deadline (a j) γ (show 0 < d j by omega)
      rw [hdeq, Nat.add_sub_cancel] at hsub; rw [hdeq, hsub]
      have hpos : 0 < γ * combinedCMCost (a j) γ - combinedPMCost (a j) γ := by linarith [(h12 j).1]
      nlinarith
    · rw [tmpMachineCost_succ_sub_of_le (a j) γ (not_lt.mp hlt)]
      have hpos : 0 < (a j).dtCost + (γ - 1) * combinedCMCost (a j) γ := by linarith [(h12 j).2]
      nlinarith
  have hsum_erase : -(∑ i ∈ Finset.univ.erase j, wR * ((1 - γ) * combinedPMCost (a i) γ)) ≤
      ∑ i ∈ Finset.univ.erase j,
        (tmpMachineCost (a i) γ (d i) (v i) - tmpMachineCost (a i) γ (d i) (u i)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun i hi ↦ ?_
    rcases hother i hi with heq | ⟨hsucc, hpow⟩
    · rw [heq, sub_self]
      exact neg_nonpos.mpr (mul_nonneg hwR.le
        (mul_nonneg (sub_nonneg.mpr hγ₁.le) (combinedPMCost_nonneg _ hγ₀.le)))
    · rw [hsucc]; exact cost_diff_unit_step_bound hγ₀ hγ₁ (h12 i).1 (h12 i).2 hwR hpow
  have hsplit : tmpScheduleCost a γ d v - tmpScheduleCost a γ d u =
      (tmpMachineCost (a j) γ (d j) (v j) - tmpMachineCost (a j) γ (d j) (u j)) +
        ∑ i ∈ Finset.univ.erase j,
          (tmpMachineCost (a i) γ (d i) (v i) - tmpMachineCost (a i) γ (d i) (u i)) := by
    rw [tmpScheduleCost_def, tmpScheduleCost_def, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  linarith

/-- Under `LiteralConditionsIThroughIV`, shifting a feasible suffix `j .. k - 1` forward by $1$
step from a schedule where asset $j$ starts at $d_j - 1$ or already satisfies $d_j \le s_j$
strictly increases total discounted cost for $0 < \gamma < 1$. -/
theorem unit_suffix_delay_suboptimal_of_conditions {k : ℕ} {θ₀ : ℕ} {θ : Fin (k - 1) → ℕ}
    {a : Fin k → AssetDegradation} {d s : Fin k → ℕ} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hcond : LiteralConditionsIThroughIV a γ) (hs : IsFeasibleSchedule θ₀ θ a d s)
    (j : Fin k) (hj : (0 < d j ∧ s j = d j - 1) ∨ d j ≤ s j) :
    let sShift := fun i : Fin k ↦ if j ≤ i then s i + 1 else s i
    tmpScheduleCost a γ d s < tmpScheduleCost a γ d sShift := by
  intro sShift; have hwpos : 0 < γ ^ (s j) := pow_pos hγ₀ _
  refine sum_cost_diff_gt_of_weighted_unit_step hγ₀ hγ₁ hwpos
    (fun i ↦ ⟨(hcond i).1, (hcond i).2.1⟩) j le_rfl (by simp [sShift]) ?_ ?_ ?_ ?_
  · rcases hj with ⟨hdpos, hsj⟩ | hlate <;> simp [sShift, *] <;> omega
  · rw [← Finset.mul_sum]; exact mul_lt_mul_of_pos_left (hcond j).2.2.1 hwpos
  · rw [← Finset.mul_sum]; exact mul_lt_mul_of_pos_left (hcond j).2.2.2 hwpos
  · intro i hi; by_cases hij : j ≤ i
    · right; have hs_lt := hs.lt_of_lt (lt_of_le_of_ne hij (Ne.symm (Finset.mem_erase.mp hi).1))
      exact ⟨by simp [sShift, hij], pow_le_pow_of_le_one hγ₀.le hγ₁.le hs_lt.le⟩
    · left; simp [sShift, hij]

/-- Under `WeightedConditionsIThroughIV a γ H` and $t_m^{\mathrm{PM}} \le t_m^{\mathrm{CM}}$ for
$0 < \gamma < 1$, `tmhOptimizeStarts` minimizes `tmpScheduleCost` over all feasible schedules
bounded by $H$. -/
theorem tmhOptimizeStarts_global_optimal_of_weighted {k H : ℕ} {θ₀ : ℕ} {θ : Fin (k - 1) → ℕ}
    {a : Fin k → AssetDegradation} {d s : Fin k → ℕ} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hcond : WeightedConditionsIThroughIV a γ H)
    (hdur : ∀ i : Fin k, (a i).pmDuration ≤ (a i).cmDuration)
    (hs : IsFeasibleSchedule θ₀ θ a d s) (hsH : ∀ i : Fin k, s i ≤ H) :
    tmpScheduleCost a γ d (tmhOptimizeStarts θ₀ θ a d) ≤ tmpScheduleCost a γ d s := by
  let sInit := tmhInitialStarts θ₀ θ a d; let sOpt := tmhOptimizeStarts θ₀ θ a d
  have hopt_feas := isFeasibleSchedule_tmhOptimizeStarts θ₀ θ a d
  have hs₁_feas : IsFeasibleSchedule θ₀ θ a d (fun i ↦ max (s i) (sOpt i)) := by
    refine ⟨fun hk ↦ le_trans (hs.1 hk) (le_max_left _ _), fun i hi ↦ ?_⟩; dsimp only
    by_cases hcmp : s ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ sOpt ⟨i, Nat.lt_of_succ_lt hi⟩
    · simp only [max_eq_right hcmp]; exact le_trans (hopt_feas.2 i hi) (le_max_right _ _)
    · simp only [max_eq_left (le_of_not_ge hcmp)]; exact le_trans (hs.2 i hi) (le_max_left _ _)
  have hs₁_cost : tmpScheduleCost a γ d (fun i ↦ max (s i) (sOpt i)) ≤
      tmpScheduleCost a γ d s := by
    refine Finset.sum_le_sum fun i _ ↦ ?_; dsimp only
    by_cases hcmp : s i ≤ sOpt i
    · rw [max_eq_right hcmp]; by_cases hopt_lt : sOpt i < d i
      · exact tmpMachineCost_antitone_lt (a i) hγ₀.le hγ₁.le hcmp hopt_lt
      · have hinit_ge : d i ≤ sInit i :=
          not_lt.mp fun h ↦ hopt_lt ((tmhOptimizeStarts_lt_iff θ₀ θ a d i).mpr h)
        have hdel0 : tmhDelay d sInit i = 0 := by
          have hcap := tmhDelay_le_slackCap d sInit i
          rw [tmhSlackCap_def, ite_eq_right (not_lt.mpr hinit_ge)] at hcap; omega
        have hopt_eq : sOpt i = sInit i := by
          dsimp only [sOpt, sInit]; rw [tmhOptimizeStarts_def, hdel0, add_zero]
        rw [le_antisymm hcmp (hopt_eq ▸ tmhInitialStarts_le_of_feasible hdur hs i)]
    · rw [max_eq_left (le_of_not_ge hcmp)]
  have hstrong : ∀ (N : ℕ) (u : Fin k → ℕ),
      IsFeasibleSchedule θ₀ θ a d u → (∀ i, sOpt i ≤ u i) →
      (∀ i, sOpt i < u i → u i ≤ H) → (∑ i : Fin k, (u i - sOpt i)) = N →
      tmpScheduleCost a γ d sOpt ≤ tmpScheduleCost a γ d u := by
    intro N; induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro u hu hle_u huH hN; by_cases hzero : N = 0
      · subst hzero
        have heq : u = sOpt := funext fun i ↦ by
          have hi0 := Finset.sum_eq_zero_iff.mp hN i (Finset.mem_univ i); have := hle_u i; omega
        rw [heq]
      · obtain ⟨i₀, hi₀⟩ : ∃ i : Fin k, sOpt i < u i := by
          by_contra hnone; push Not at hnone
          exact hzero (hN ▸ Finset.sum_eq_zero fun i _ ↦ Nat.sub_eq_zero_of_le (hnone i))
        let u' : Fin k → ℕ := fun i ↦ if sOpt i < u i then u i - 1 else u i
        have hle_u' : ∀ i, sOpt i ≤ u' i := fun i ↦ by
          have hli := hle_u i; dsimp [u']; split_ifs <;> omega
        have hu'H : ∀ i, sOpt i < u' i → u' i ≤ H := fun i hi' ↦ by
          have hi_u : sOpt i < u i := by
            by_cases hc : sOpt i < u i; · exact hc
            · simp [u', hc] at hi'
          exact le_trans (by dsimp [u']; split_ifs; omega) (huH i hi_u)
        have hu'_feas : IsFeasibleSchedule θ₀ θ a d u' := by
          refine ⟨fun hk ↦ le_trans (hopt_feas.1 hk) (hle_u' ⟨0, hk⟩), fun i hi ↦ ?_⟩
          let iL : Fin k := ⟨i, Nat.lt_of_succ_lt hi⟩; let iR : Fin k := ⟨i + 1, hi⟩
          have hR_lb : u iR - 1 ≤ u' iR := by dsimp [u']; split_ifs <;> omega
          by_cases hL : sOpt iL < u iL
          · have hL_eq : u' iL = u iL - 1 := ite_eq_left hL
            have hdur_le := maintDuration_le_of_le (hdur iL) (d iL) (show u iL - 1 ≤ u iL by omega)
            have hf := hu.2 i hi
            change u iL + maintDuration (a iL) (d iL) (u iL) + θ ⟨i, _⟩ ≤ u iR at hf
            change u' iL + maintDuration (a iL) (d iL) (u' iL) + θ ⟨i, _⟩ ≤ u' iR
            have := maintDuration_pos (a iL) (d iL) (u iL); rw [hL_eq]; omega
          · have hL_eq : u' iL = sOpt iL := by
              simp [u', le_antisymm (not_lt.mp hL) (hle_u iL)]
            have hf := hopt_feas.2 i hi
            change sOpt iL + maintDuration (a iL) (d iL) (sOpt iL) + θ ⟨i, _⟩ ≤ sOpt iR at hf
            change u' iL + maintDuration (a iL) (d iL) (u' iL) + θ ⟨i, _⟩ ≤ u' iR
            rw [hL_eq]; exact le_trans hf (hle_u' iR)
        obtain ⟨j, hjle, hjeq⟩ := exists_slackCap_eq_tmhDelay d sInit i₀
        have hopt_i₀ : sOpt i₀ = sInit i₀ + tmhDelay d sInit i₀ := rfl
        have hopt_j : sOpt j = sInit j + tmhDelay d sInit j := rfl
        have hinit_i₀ : sInit i₀ ≤ u i₀ :=
          (tmhInitialStarts_le_tmhOptimizeStarts _ _ _ _ i₀).trans (hle_u i₀)
        have hinit_j : sInit j ≤ u j :=
          (tmhInitialStarts_le_tmhOptimizeStarts _ _ _ _ j).trans (hle_u j)
        have hex_le : u i₀ - sInit i₀ ≤ u j - sInit j := sched_excess_le_of_le hdur hu hjle
        have hcap_j : tmhDelay d sInit j ≤ tmhSlackCap d sInit j := tmhDelay_le_slackCap d sInit j
        have hj_cap_lt : tmhSlackCap d sInit j < u j - sInit j := by omega
        have hj_opt_lt : sOpt j < u j := by omega
        have hdj_le : d j ≤ u j := by
          rw [tmhSlackCap_def] at hj_cap_lt; split_ifs at hj_cap_lt <;> omega
        have hcost_lt : tmpScheduleCost a γ d u' < tmpScheduleCost a γ d u := by
          refine sum_cost_diff_gt_of_weighted_unit_step hγ₀ hγ₁ one_pos
            (fun i ↦ ⟨(hcond i).1, (hcond i).2.1⟩) j ?_
            (by simp only [u', ite_eq_left hj_opt_lt]; omega) hdj_le
            (by simpa only [one_mul] using (hcond j).2.2.1)
            (by simpa only [one_mul] using (hcond j).2.2.2) ?_
          · have huH_j := huH j hj_opt_lt
            exact pow_le_pow_of_le_one hγ₀.le hγ₁.le
              (by simp only [u', ite_eq_left hj_opt_lt]; omega)
          · intro i _; by_cases hi_opt : sOpt i < u i
            · exact Or.inr ⟨by simp only [u', ite_eq_left hi_opt]; omega,
                by simpa only [one_mul] using pow_le_one₀ hγ₀.le hγ₁.le⟩
            · exact Or.inl (by simp [u', hi_opt])
        have hsum_lt : ∑ i : Fin k, (u' i - sOpt i) < N := by
          rw [← hN]
          refine Finset.sum_lt_sum (fun i _ ↦ by dsimp [u']; split_ifs <;> omega)
            ⟨j, Finset.mem_univ j, by simp only [u', ite_eq_left hj_opt_lt]; omega⟩
        exact le_trans (ih _ hsum_lt u' hu'_feas hle_u' hu'H rfl) hcost_lt.le
  refine le_trans (hstrong _ (fun i ↦ max (s i) (sOpt i)) hs₁_feas (fun i ↦ le_max_right _ _)
    (fun i hi ↦ ?_) rfl) hs₁_cost
  have hlt : sOpt i < s i := by by_contra hle; simp [max_eq_right (not_lt.mp hle)] at hi
  rw [max_eq_left hlt.le]; exact hsH i

/-! ### Subsection 2: Full TMH route selection, tie-breaking, and $\mathbf{L}_2$ policy -/

/-- Ordered list of active (alerted or failed) assets in observable state `o`. -/
def activeAssets {M : ℕ} (o : ObsState M) : List (Fin M) :=
  (List.finRange M).filter fun m ↦ o.phase m ≠ .healthy
lemma mem_activeAssets_iff {M : ℕ} (o : ObsState M) (m : Fin M) :
    m ∈ activeAssets o ↔ o.phase m ≠ .healthy := by simp [activeAssets]
lemma nodup_activeAssets {M : ℕ} (o : ObsState M) : (activeAssets o).Nodup :=
  (List.nodup_finRange M).filter _

/-- Deterministic TMH deadline $t_m$ for asset $m$ at time $t$: failure time
$t - \tilde{t}_m \le t$ when failed, `tmhDeadline t (alertTime m) (tauStar m)` when alerted, and
$t$ when healthy. -/
def tmhMachineDeadline {M : ℕ} (o : ObsState M) (t : ℕ) (alertTime tauStar : Fin M → ℕ)
    (m : Fin M) : ℕ :=
  match o.phase m with
  | .failed => t - o.obsElapsed m
  | .alert => tmhDeadline t (alertTime m) (tauStar m)
  | .healthy => t
lemma tmhMachineDeadline_def {M : ℕ} (o : ObsState M) (t : ℕ) (alertTime tauStar : Fin M → ℕ)
    (m : Fin M) :
    tmhMachineDeadline o t alertTime tauStar m =
      match o.phase m with
      | .failed => t - o.obsElapsed m
      | .alert => tmhDeadline t (alertTime m) (tauStar m)
      | .healthy => t := rfl

/-- Ordered route `Fin active.length → Fin M` induced by a permutation `σ` of active assets. -/
def tmhPermRoute {M : ℕ} (active : List (Fin M)) (σ : Equiv.Perm (Fin active.length))
    (i : Fin active.length) : Fin M :=
  active[(σ i).1]'(σ i).2
lemma tmhPermRoute_injective {M : ℕ} {active : List (Fin M)} (hnodup : active.Nodup)
    (σ : Equiv.Perm (Fin active.length)) : Function.Injective (tmhPermRoute active σ) :=
  fun _ _ hij ↦ σ.injective (Fin.ext (hnodup.getElem_inj_iff.mp hij))

/-- Initial arrival time `t + θ_{loc, σ(0)}` for permutation `σ` of `active` (defaulting to `t`
when `active` is empty). -/
def tmhPermTheta0 {M : ℕ} (net : MaintenanceNetwork M) (loc : Fin M) (t : ℕ)
    (active : List (Fin M)) (σ : Equiv.Perm (Fin active.length)) : ℕ :=
  if hk : 0 < active.length then t + net.travelTime loc (tmhPermRoute active σ ⟨0, hk⟩) else t

/-- Consecutive inter-asset travel times along permutation route `σ` of `active`. -/
def tmhPermTheta {M : ℕ} (net : MaintenanceNetwork M) (active : List (Fin M))
    (σ : Equiv.Perm (Fin active.length)) (i : Fin (active.length - 1)) : ℕ :=
  net.travelTime (tmhPermRoute active σ ⟨i.1, by omega⟩) (tmhPermRoute active σ ⟨i.1 + 1, by omega⟩)

/-- Backward-slack-optimized start-time schedule for a permutation `σ` of `active`. -/
def tmhPermStarts {M : ℕ} (net : MaintenanceNetwork M) (loc : Fin M) (t : ℕ)
    (active : List (Fin M)) (d : Fin M → ℕ) (σ : Equiv.Perm (Fin active.length)) :
    Fin active.length → ℕ :=
  tmhOptimizeStarts (tmhPermTheta0 net loc t active σ) (tmhPermTheta net active σ)
    (net.assets ∘ tmhPermRoute active σ) (d ∘ tmhPermRoute active σ)

/-- Total schedule completion time $\mathbf{t}^\sigma_{\mathrm{opt}}(2|\mathcal{M}_t| + 1)$ of the
optimized schedule for permutation `σ` of `active` (equal to `t` when `active` is empty). -/
def tmhPermDuration {M : ℕ} (net : MaintenanceNetwork M) (loc : Fin M) (t : ℕ)
    (active : List (Fin M)) (d : Fin M → ℕ) (σ : Equiv.Perm (Fin active.length)) : ℕ :=
  if hk : 0 < active.length then
    let last : Fin active.length := ⟨active.length - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
    let sLast := tmhPermStarts net loc t active d σ last
    let mLast := tmhPermRoute active σ last
    sLast + maintDuration (net.assets mLast) (d mLast) sLast
  else t
lemma tmhPermDuration_def {M : ℕ} (net : MaintenanceNetwork M) (loc : Fin M) (t : ℕ)
    (active : List (Fin M)) (d : Fin M → ℕ) (σ : Equiv.Perm (Fin active.length)) :
    tmhPermDuration net loc t active d σ =
      if hk : 0 < active.length then
        let last : Fin active.length := ⟨active.length - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
        let sLast := tmhPermStarts net loc t active d σ last
        let mLast := tmhPermRoute active σ last
        sLast + maintDuration (net.assets mLast) (d mLast) sLast
      else t := rfl

/-- Optimized discounted route cost `c(σ, t^σ_opt)` for a permutation `σ` of `active`. -/
def tmhPermCost {M : ℕ} (net : MaintenanceNetwork M) (loc : Fin M) (t : ℕ) (γ : ℝ)
    (active : List (Fin M)) (d : Fin M → ℕ) (σ : Equiv.Perm (Fin active.length)) : ℝ :=
  tmpScheduleCost (net.assets ∘ tmhPermRoute active σ) γ (d ∘ tmhPermRoute active σ)
    (tmhPermStarts net loc t active d σ)
lemma tmhPermCost_def {M : ℕ} (net : MaintenanceNetwork M) (loc : Fin M) (t : ℕ) (γ : ℝ)
    (active : List (Fin M)) (d : Fin M → ℕ) (σ : Equiv.Perm (Fin active.length)) :
    tmhPermCost net loc t γ active d σ =
      tmpScheduleCost (net.assets ∘ tmhPermRoute active σ) γ (d ∘ tmhPermRoute active σ)
        (tmhPermStarts net loc t active d σ) := rfl

/-- Minimum TMH route cost $\min_{\sigma \in \Sigma_{\mathcal{M}_t}} c(\sigma,
\mathbf{t}^\sigma_{\mathrm{opt}})$ over all permutations of `active`. -/
def tmhBestPermCost {M : ℕ} (net : MaintenanceNetwork M) (loc : Fin M) (t : ℕ) (γ : ℝ)
    (active : List (Fin M)) (d : Fin M → ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (tmhPermCost net loc t γ active d)
lemma tmhBestPermCost_def {M : ℕ} (net : MaintenanceNetwork M) (loc : Fin M) (t : ℕ) (γ : ℝ)
    (active : List (Fin M)) (d : Fin M → ℕ) :
    tmhBestPermCost net loc t γ active d =
      Finset.univ.inf' Finset.univ_nonempty (tmhPermCost net loc t γ active d) := rfl

/-- `tmhBestPermCost` is at most the cost of every permutation `σ`. -/
theorem tmhBestPermCost_le {M : ℕ} (net : MaintenanceNetwork M) (loc : Fin M) (t : ℕ) (γ : ℝ)
    (active : List (Fin M)) (d : Fin M → ℕ) (σ : Equiv.Perm (Fin active.length)) :
    tmhBestPermCost net loc t γ active d ≤ tmhPermCost net loc t γ active d σ :=
  Finset.inf'_le _ (Finset.mem_univ σ)

/-- Existence of a cost-minimizing permutation achieving `tmhBestPermCost`. -/
theorem exists_perm_eq_tmhBestPermCost {M : ℕ} (net : MaintenanceNetwork M) (loc : Fin M) (t : ℕ)
    (γ : ℝ) (active : List (Fin M)) (d : Fin M → ℕ) :
    ∃ σ : Equiv.Perm (Fin active.length),
      tmhPermCost net loc t γ active d σ = tmhBestPermCost net loc t γ active d :=
  let ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (tmhPermCost net loc t γ active d)
  ⟨σ, hσ.symm⟩

/-- Subset of permutations of `active` achieving the minimum discounted route cost
`tmhBestPermCost`. -/
noncomputable def tmhMinCostPerms {M : ℕ} (net : MaintenanceNetwork M) (loc : Fin M) (t : ℕ)
    (γ : ℝ) (active : List (Fin M)) (d : Fin M → ℕ) : Finset (Equiv.Perm (Fin active.length)) := by
  classical
  exact Finset.univ.filter fun σ ↦
    tmhPermCost net loc t γ active d σ = tmhBestPermCost net loc t γ active d

@[simp, grind =] theorem mem_tmhMinCostPerms_iff {M : ℕ} (net : MaintenanceNetwork M)
    (loc : Fin M) (t : ℕ) (γ : ℝ) (active : List (Fin M)) (d : Fin M → ℕ)
    (σ : Equiv.Perm (Fin active.length)) :
    σ ∈ tmhMinCostPerms net loc t γ active d ↔
      tmhPermCost net loc t γ active d σ = tmhBestPermCost net loc t γ active d := by
  classical
  simp [tmhMinCostPerms]

/-- Nonemptiness of the set `tmhMinCostPerms` of cost-minimizing permutations. -/
theorem tmhMinCostPerms_nonempty {M : ℕ} (net : MaintenanceNetwork M) (loc : Fin M) (t : ℕ)
    (γ : ℝ) (active : List (Fin M)) (d : Fin M → ℕ) :
    (tmhMinCostPerms net loc t γ active d).Nonempty :=
  let ⟨σ, hσ⟩ := exists_perm_eq_tmhBestPermCost net loc t γ active d
  ⟨σ, (mem_tmhMinCostPerms_iff net loc t γ active d σ).mpr hσ⟩

/-- Maximum total completion time $\mathbf{t}^\sigma_{\mathrm{opt}}(2|\mathcal{M}_t| + 1)$ among
all cost-minimizing permutations in `tmhMinCostPerms`. -/
noncomputable def tmhMaxDuration {M : ℕ} (net : MaintenanceNetwork M) (loc : Fin M) (t : ℕ)
    (γ : ℝ) (active : List (Fin M)) (d : Fin M → ℕ) : ℕ :=
  (tmhMinCostPerms net loc t γ active d).sup'
    (tmhMinCostPerms_nonempty net loc t γ active d) (tmhPermDuration net loc t active d)

/-- Cost-minimizing permutations that also maximize total schedule duration
$\mathbf{t}^\sigma_{\mathrm{opt}}(2|\mathcal{M}_t| + 1)$, forming the tie-breaking support. -/
noncomputable def tmhOptimalTiedPerms {M : ℕ} (net : MaintenanceNetwork M) (loc : Fin M) (t : ℕ)
    (γ : ℝ) (active : List (Fin M)) (d : Fin M → ℕ) : Finset (Equiv.Perm (Fin active.length)) :=
  (tmhMinCostPerms net loc t γ active d).filter fun σ ↦
    tmhPermDuration net loc t active d σ = tmhMaxDuration net loc t γ active d

@[simp, grind =] theorem mem_tmhOptimalTiedPerms_iff {M : ℕ} (net : MaintenanceNetwork M)
    (loc : Fin M) (t : ℕ) (γ : ℝ) (active : List (Fin M)) (d : Fin M → ℕ)
    (σ : Equiv.Perm (Fin active.length)) :
    σ ∈ tmhOptimalTiedPerms net loc t γ active d ↔
      tmhPermCost net loc t γ active d σ = tmhBestPermCost net loc t γ active d ∧
        tmhPermDuration net loc t active d σ = tmhMaxDuration net loc t γ active d := by
  simp [tmhOptimalTiedPerms]

/-- Nonemptiness of the longest-duration minimum-cost permutation set `tmhOptimalTiedPerms`. -/
theorem tmhOptimalTiedPerms_nonempty {M : ℕ} (net : MaintenanceNetwork M) (loc : Fin M) (t : ℕ)
    (γ : ℝ) (active : List (Fin M)) (d : Fin M → ℕ) :
    (tmhOptimalTiedPerms net loc t γ active d).Nonempty := by
  obtain ⟨σ, hmem, hsup⟩ := Finset.exists_mem_eq_sup'
    (tmhMinCostPerms_nonempty net loc t γ active d) (tmhPermDuration net loc t active d)
  exact ⟨σ, Finset.mem_filter.mpr ⟨hmem, hsup.symm⟩⟩

/-- Every permutation in `tmhOptimalTiedPerms` minimizes route cost globally and maximizes total
duration among all cost-minimizing permutations. -/
theorem tmhOptimalTiedPerms_cost_and_duration_optimal {M : ℕ} {net : MaintenanceNetwork M}
    {loc : Fin M} {t : ℕ} {γ : ℝ} {active : List (Fin M)} {d : Fin M → ℕ}
    {σ : Equiv.Perm (Fin active.length)}
    (hσ : σ ∈ tmhOptimalTiedPerms net loc t γ active d) :
    (∀ σ', tmhPermCost net loc t γ active d σ ≤ tmhPermCost net loc t γ active d σ') ∧
      ∀ σ', tmhPermCost net loc t γ active d σ' = tmhBestPermCost net loc t γ active d →
        tmhPermDuration net loc t active d σ' ≤ tmhPermDuration net loc t active d σ := by
  rcases (mem_tmhOptimalTiedPerms_iff net loc t γ active d σ).mp hσ with ⟨hc, hd⟩
  refine ⟨fun σ' ↦ hc ▸ tmhBestPermCost_le net loc t γ active d σ', fun σ' hσ' ↦ ?_⟩
  rw [hd]; exact Finset.le_sup' (tmhPermDuration net loc t active d)
    ((mem_tmhMinCostPerms_iff net loc t γ active d σ').mpr hσ')

/-- Representative optimal permutation `σ*` drawn from `tmhOptimalTiedPerms`. -/
noncomputable def tmhBestPerm {M : ℕ} (net : MaintenanceNetwork M) (loc : Fin M) (t : ℕ) (γ : ℝ)
    (active : List (Fin M)) (d : Fin M → ℕ) : Equiv.Perm (Fin active.length) :=
  (tmhOptimalTiedPerms_nonempty net loc t γ active d).choose

/-- `tmhBestPerm` lies in `tmhOptimalTiedPerms`. -/
theorem tmhBestPerm_mem_tmhOptimalTiedPerms {M : ℕ} (net : MaintenanceNetwork M) (loc : Fin M)
    (t : ℕ) (γ : ℝ) (active : List (Fin M)) (d : Fin M → ℕ) :
    tmhBestPerm net loc t γ active d ∈ tmhOptimalTiedPerms net loc t γ active d :=
  (tmhOptimalTiedPerms_nonempty net loc t γ active d).choose_spec

lemma tmhBestPerm_spec {M : ℕ} (net : MaintenanceNetwork M) (loc : Fin M) (t : ℕ) (γ : ℝ)
    (active : List (Fin M)) (d : Fin M → ℕ) :
    tmhPermCost net loc t γ active d (tmhBestPerm net loc t γ active d) =
      tmhBestPermCost net loc t γ active d :=
  ((mem_tmhOptimalTiedPerms_iff net loc t γ active d _).mp
    (tmhBestPerm_mem_tmhOptimalTiedPerms net loc t γ active d)).1

/-- `tmhBestPerm` achieves the maximum schedule duration `tmhMaxDuration`. -/
theorem tmhBestPerm_duration_eq_tmhMaxDuration {M : ℕ} (net : MaintenanceNetwork M) (loc : Fin M)
    (t : ℕ) (γ : ℝ) (active : List (Fin M)) (d : Fin M → ℕ) :
    tmhPermDuration net loc t active d (tmhBestPerm net loc t γ active d) =
      tmhMaxDuration net loc t γ active d :=
  ((mem_tmhOptimalTiedPerms_iff net loc t γ active d _).mp
    (tmhBestPerm_mem_tmhOptimalTiedPerms net loc t γ active d)).2

/-- Global optimality of `tmhBestPermCost` across all permutations and $H$-bounded feasible
schedules under `WeightedConditionsIThroughIV` and $t_m^{\mathrm{PM}} \le t_m^{\mathrm{CM}}$. -/
theorem tmhBestPermCost_le_of_weighted {M H : ℕ} {net : MaintenanceNetwork M} {loc : Fin M}
    {t : ℕ} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hcond : WeightedConditionsIThroughIV net.assets γ H)
    (hdur : ∀ m : Fin M, (net.assets m).pmDuration ≤ (net.assets m).cmDuration)
    {active : List (Fin M)} (hnodup : active.Nodup) (d : Fin M → ℕ)
    (σ : Equiv.Perm (Fin active.length)) {s : Fin active.length → ℕ}
    (hs : IsFeasibleSchedule (tmhPermTheta0 net loc t active σ) (tmhPermTheta net active σ)
      (net.assets ∘ tmhPermRoute active σ) (d ∘ tmhPermRoute active σ) s)
    (hsH : ∀ i, s i ≤ H) :
    tmhBestPermCost net loc t γ active d ≤
      tmpScheduleCost (net.assets ∘ tmhPermRoute active σ) γ (d ∘ tmhPermRoute active σ) s := by
  refine le_trans (tmhBestPermCost_le net loc t γ active d σ) ?_
  rw [tmhPermCost_def, tmhPermStarts]
  exact tmhOptimizeStarts_global_optimal_of_weighted hγ₀ hγ₁
    (hcond.comp_injective hγ₀.le hγ₁.le (tmhPermRoute_injective hnodup σ))
    (fun i ↦ hdur _) hs hsH

/-- Joint-satisfiability witness for `WeightedConditionsIThroughIV`, `pmDuration ≤ cmDuration`,
`IsCostOrdered`, and bounded route schedule feasibility (`∀ i, s i ≤ H`) on a two-asset geometric
degradation network with unit inter-asset travel times at $\gamma = 99 / 100$ and $H = 5$,
achieving strict cost improvement from the tight schedule to `tmhBestPermCost`. -/
theorem exists_weightedConditions_witness :
    ∃ (net : MaintenanceNetwork 2) (loc : Fin 2) (active : List (Fin 2)) (d : Fin 2 → ℕ)
      (σ : Equiv.Perm (Fin active.length)) (s : Fin active.length → ℕ) (γ : ℝ) (H : ℕ),
      0 < γ ∧ γ < 1 ∧ 0 < H ∧
      net.IsCostOrdered ∧ net.travelTime 0 1 = 1 ∧ active.length = 2 ∧ active.Nodup ∧
      (∀ m : Fin 2, (net.assets m).pmDuration ≤ (net.assets m).cmDuration) ∧
      WeightedConditionsIThroughIV net.assets γ H ∧
      IsFeasibleSchedule (tmhPermTheta0 net loc 0 active σ) (tmhPermTheta net active σ)
        (net.assets ∘ tmhPermRoute active σ) (d ∘ tmhPermRoute active σ) s ∧
      (∀ i, s i ≤ H) ∧
      tmhBestPermCost net loc 0 γ active d <
        tmpScheduleCost (net.assets ∘ tmhPermRoute active σ) γ (d ∘ tmhPermRoute active σ) s := by
  have hpH : (1 / 5 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hpA : (3 / 10 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  let a0 : AssetDegradation :=
    { healthyStates := 1, alertStates := 3,
      stepLaw := fun x ↦ if x.1 = 0 then geometricPNatPMF hpH else geometricPNatPMF hpA,
      pmDuration := 1, cmDuration := 1, pmCost := 0, cmCost := 9, dtCost := 1 }
  let net : MaintenanceNetwork 2 :=
    { assets := fun _ ↦ a0, travelTime := fun i j ↦ if i = j then 0 else 1 }
  let active : List (Fin 2) := [0, 1]
  let d : Fin 2 → ℕ := ![4, 5]
  let σ : Equiv.Perm (Fin active.length) := 1
  let s : Fin active.length → ℕ := ![0, 2]
  have h0 : tmhInitialStarts (tmhPermTheta0 net 0 0 active σ) (tmhPermTheta net active σ)
      (net.assets ∘ tmhPermRoute active σ) (d ∘ tmhPermRoute active σ) ⟨0, by decide⟩ = 0 := rfl
  have h1 : tmhInitialStarts (tmhPermTheta0 net 0 0 active σ) (tmhPermTheta net active σ)
      (net.assets ∘ tmhPermRoute active σ) (d ∘ tmhPermRoute active σ) ⟨1, by decide⟩ = 2 := by
    rw [show (⟨1, by decide⟩ : Fin active.length) = ⟨0 + 1, by decide⟩ from rfl,
      tmhInitialStarts_succ]; dsimp only; rw [h0]; rfl
  have hdel1 : tmhDelay (d ∘ tmhPermRoute active σ)
      (tmhInitialStarts (tmhPermTheta0 net 0 0 active σ) (tmhPermTheta net active σ)
        (net.assets ∘ tmhPermRoute active σ) (d ∘ tmhPermRoute active σ)) ⟨1, by decide⟩ = 2 := by
    have hidx1 : (⟨active.length - 1, by decide⟩ : Fin active.length) = ⟨1, by decide⟩ := rfl
    rw [← hidx1, tmhDelay_last (k := active.length) _ _ (by decide), tmhSlackCap_def, hidx1,
      ite_eq_left (by rw [h1]; decide), h1]; rfl
  have hdel0 : tmhDelay (d ∘ tmhPermRoute active σ)
      (tmhInitialStarts (tmhPermTheta0 net 0 0 active σ) (tmhPermTheta net active σ)
        (net.assets ∘ tmhPermRoute active σ) (d ∘ tmhPermRoute active σ)) ⟨0, by decide⟩ = 2 := by
    rw [show (⟨0, by decide⟩ : Fin active.length) = ⟨0, Nat.lt_of_succ_lt (by decide)⟩ from rfl,
      tmhDelay_succ (k := active.length) _ _ (i := 0) (by decide), hdel1, tmhSlackCap_def,
      ite_eq_left (by rw [h0]; decide), h0]; decide
  have hsOpt0 : tmhPermStarts net 0 0 active d σ ⟨0, by decide⟩ = 2 := by
    change tmhOptimizeStarts _ _ _ _ ⟨0, by decide⟩ = 2; rw [tmhOptimizeStarts_def, h0, hdel0]
  have hsOpt1 : tmhPermStarts net 0 0 active d σ ⟨1, by decide⟩ = 4 := by
    change tmhOptimizeStarts _ _ _ _ ⟨1, by decide⟩ = 4; rw [tmhOptimizeStarts_def, h1, hdel1]
  have hsum2 : ∀ f : Fin active.length → ℝ, (∑ i, f i) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
    fun f ↦ Fin.sum_univ_two f
  refine ⟨net, 0, active, d, σ, s, 99 / 100, 5, by norm_num, by norm_num, by decide, ?_,
    rfl, rfl, by decide, fun _ ↦ le_rfl, ?_, ?_, ?_, ?_⟩
  · rw [MaintenanceNetwork.isCostOrdered_iff]
    intro m; norm_num [net, a0]
  · intro m; fin_cases m <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [net, a0, combinedPMCost_def, combinedCMCost_def] <;> norm_num
  · refine ⟨fun _ ↦ le_rfl, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by change i + 1 < 2 at hi; omega
    simp [s, net, a0, d, active, tmhPermRoute, tmhPermTheta, σ]
  · intro i; fin_cases i <;> decide
  · refine lt_of_le_of_lt (tmhBestPermCost_le net 0 0 (99 / 100) active d σ) ?_
    rw [tmhPermCost_def, tmpScheduleCost_def, tmpScheduleCost_def, hsum2, hsum2, hsOpt0, hsOpt1]
    simp [combinedPMCost_def, net, a0, active, tmhPermRoute, σ, d, s]
    norm_num

/-- Uniform probability mass function over `tmhOptimalTiedPerms`, breaking minimum-cost ties
uniformly at random among longest-duration schedules. -/
noncomputable def tmhUniformTiedPermPMF {M : ℕ} (net : MaintenanceNetwork M) (loc : Fin M)
    (t : ℕ) (γ : ℝ) (active : List (Fin M)) (d : Fin M → ℕ) :
    PMF (Equiv.Perm (Fin active.length)) :=
  let S := tmhOptimalTiedPerms net loc t γ active d
  PMF.ofFinset (fun σ ↦ if σ ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) S
    (by
      have hne : (S.card : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (tmhOptimalTiedPerms_nonempty net loc t γ active d).card_pos.ne'
      rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top S.card))
    (fun _ hσ ↦ ite_eq_right_iff.mpr fun h ↦ (hσ h).elim)

@[simp, grind =] theorem tmhUniformTiedPermPMF_apply {M : ℕ} (net : MaintenanceNetwork M)
    (loc : Fin M) (t : ℕ) (γ : ℝ) (active : List (Fin M)) (d : Fin M → ℕ)
    (σ : Equiv.Perm (Fin active.length)) :
    tmhUniformTiedPermPMF net loc t γ active d σ =
      if σ ∈ tmhOptimalTiedPerms net loc t γ active d then
        ((tmhOptimalTiedPerms net loc t γ active d).card : ℝ≥0∞)⁻¹
      else 0 := rfl

/-- Support characterization of `tmhUniformTiedPermPMF`. -/
@[grind =] theorem mem_support_tmhUniformTiedPermPMF_iff {M : ℕ} (net : MaintenanceNetwork M)
    (loc : Fin M) (t : ℕ) (γ : ℝ) (active : List (Fin M)) (d : Fin M → ℕ)
    (σ : Equiv.Perm (Fin active.length)) :
    σ ∈ (tmhUniformTiedPermPMF net loc t γ active d).support ↔
      σ ∈ tmhOptimalTiedPerms net loc t γ active d := by
  rw [tmhUniformTiedPermPMF, PMF.mem_support_ofFinset_iff]
  refine ⟨fun h ↦ h.1, fun hσ ↦ ⟨hσ, ?_⟩⟩
  rw [ite_eq_left_iff.mpr fun h ↦ (h hσ).elim]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- Immediate DTMPA action induced at time `t` in observable state `o` by permutation `σ` of
nonempty `activeAssets o` under deadlines `d`: travel to the first asset `m₀` when `m₀ ≠ o.loc`,
initiate maintenance when at `m₀` and `sOpt 0 ≤ t`, or idle at `o.loc` while waiting. -/
def tmhPermFirstAction {M : ℕ} (net : MaintenanceNetwork M) (o : ObsState M) (t : ℕ)
    (d : Fin M → ℕ) {hk : 0 < (activeAssets o).length}
    (σ : Equiv.Perm (Fin (activeAssets o).length)) : MaintAction M :=
  let active := activeAssets o
  let m₀ := tmhPermRoute active σ ⟨0, hk⟩
  if m₀ = o.loc then
    if tmhPermStarts net o.loc t active d σ ⟨0, hk⟩ ≤ t then .maintain else .travel o.loc
  else .travel m₀

/-- Deterministic TMH policy action following the canonical representative `tmhBestPerm`. -/
noncomputable def tmhAction {M : ℕ} (net : MaintenanceNetwork M) (o : ObsState M) (t : ℕ)
    (alertTime tauStar : Fin M → ℕ) (γ : ℝ) : MaintAction M :=
  if o.remTime = 0 then
    let active := activeAssets o
    if hk : 0 < active.length then
      let d := tmhMachineDeadline o t alertTime tauStar
      let σ := tmhBestPerm net o.loc t γ active d
      let m₀ := tmhPermRoute active σ ⟨0, hk⟩
      if m₀ = o.loc then
        let sOpt := tmhPermStarts net o.loc t active d σ
        if sOpt ⟨0, hk⟩ ≤ t then .maintain else .travel o.loc
      else .travel m₀
    else .travel o.loc
  else .travel o.loc
lemma tmhAction_def {M : ℕ} (net : MaintenanceNetwork M) (o : ObsState M) (t : ℕ)
    (alertTime tauStar : Fin M → ℕ) (γ : ℝ) :
    tmhAction net o t alertTime tauStar γ =
      if o.remTime = 0 then
        let active := activeAssets o
        if hk : 0 < active.length then
          let d := tmhMachineDeadline o t alertTime tauStar
          let σ := tmhBestPerm net o.loc t γ active d
          let m₀ := tmhPermRoute active σ ⟨0, hk⟩
          if m₀ = o.loc then
            if tmhPermStarts net o.loc t active d σ ⟨0, hk⟩ ≤ t then .maintain else .travel o.loc
          else .travel m₀
        else .travel o.loc
      else .travel o.loc := rfl
lemma tmhAction_of_remTime_ne_zero {M : ℕ} (net : MaintenanceNetwork M) {o : ObsState M}
    (ho : o.remTime ≠ 0) (t : ℕ) (alertTime tauStar : Fin M → ℕ) (γ : ℝ) :
    tmhAction net o t alertTime tauStar γ = .travel o.loc := by
  rw [tmhAction_def, ite_eq_right ho]

/-- Randomized TMH action distribution `PMF (MaintAction M)` in observable state `o` at time `t`,
breaking minimum-cost ties uniformly at random over `tmhOptimalTiedPerms` (schedules of longest
duration $\mathbf{t}^\sigma_{\mathrm{opt}}(2|\mathcal{M}_t| + 1)$). -/
noncomputable def tmhActionPMF {M : ℕ} (net : MaintenanceNetwork M) (o : ObsState M) (t : ℕ)
    (alertTime tauStar : Fin M → ℕ) (γ : ℝ) : PMF (MaintAction M) :=
  if o.remTime = 0 then
    let active := activeAssets o
    if hk : 0 < active.length then
      let d := tmhMachineDeadline o t alertTime tauStar
      (tmhUniformTiedPermPMF net o.loc t γ active d).map
        (tmhPermFirstAction net o t d (hk := hk))
    else PMF.pure (.travel o.loc)
  else PMF.pure (.travel o.loc)
lemma tmhActionPMF_def {M : ℕ} (net : MaintenanceNetwork M) (o : ObsState M) (t : ℕ)
    (alertTime tauStar : Fin M → ℕ) (γ : ℝ) :
    tmhActionPMF net o t alertTime tauStar γ =
      if o.remTime = 0 then
        let active := activeAssets o
        if hk : 0 < active.length then
          let d := tmhMachineDeadline o t alertTime tauStar
          (tmhUniformTiedPermPMF net o.loc t γ active d).map
            (tmhPermFirstAction net o t d (hk := hk))
        else PMF.pure (.travel o.loc)
      else PMF.pure (.travel o.loc) := rfl
lemma tmhActionPMF_of_remTime_ne_zero {M : ℕ} (net : MaintenanceNetwork M) {o : ObsState M}
    (ho : o.remTime ≠ 0) (t : ℕ) (alertTime tauStar : Fin M → ℕ) (γ : ℝ) :
    tmhActionPMF net o t alertTime tauStar γ = PMF.pure (.travel o.loc) := by
  rw [tmhActionPMF_def, ite_eq_right ho]

/-- The deterministic representative `tmhAction` always lies in the support of `tmhActionPMF`. -/
theorem tmhAction_mem_support_tmhActionPMF {M : ℕ} (net : MaintenanceNetwork M) (o : ObsState M)
    (t : ℕ) (alertTime tauStar : Fin M → ℕ) (γ : ℝ) :
    tmhAction net o t alertTime tauStar γ ∈
      (tmhActionPMF net o t alertTime tauStar γ).support := by
  rw [tmhAction_def, tmhActionPMF_def]
  by_cases ho : o.remTime = 0
  · rw [ite_eq_left ho, ite_eq_left ho]; dsimp only
    by_cases hk : 0 < (activeAssets o).length
    · rw [dite_eq_left hk, dite_eq_left hk, PMF.mem_support_map_iff]
      exact ⟨tmhBestPerm net o.loc t γ (activeAssets o) (tmhMachineDeadline o t alertTime tauStar),
        (mem_support_tmhUniformTiedPermPMF_iff _ _ _ _ _ _ _).mpr
          (tmhBestPerm_mem_tmhOptimalTiedPerms _ _ _ _ _ _), rfl⟩
    · rw [dite_eq_right hk, dite_eq_right hk]; simp
  · rw [ite_eq_right ho, ite_eq_right ho]; simp

/-- Every action in the support of `tmhActionPMF` belongs to `obsAdmissibleActions o`. -/
theorem tmhActionPMF_mem_obsAdmissibleActions {M : ℕ} (net : MaintenanceNetwork M) (o : ObsState M)
    (t : ℕ) (alertTime tauStar : Fin M → ℕ) (γ : ℝ) {u : MaintAction M}
    (hu : u ∈ (tmhActionPMF net o t alertTime tauStar γ).support) :
    u ∈ obsAdmissibleActions o := by
  rw [mem_obsAdmissibleActions_iff]
  by_cases ho : o.remTime = 0
  · exact Or.inl ho
  · rw [tmhActionPMF_of_remTime_ne_zero net ho t alertTime tauStar γ, PMF.support_pure,
      Set.mem_singleton_iff] at hu
    exact Or.inr hu

/-- Every action chosen by `tmhAction` belongs to the observable admissible action set
`obsAdmissibleActions o`. -/
theorem tmhAction_mem_obsAdmissibleActions {M : ℕ} (net : MaintenanceNetwork M) (o : ObsState M)
    (t : ℕ) (alertTime tauStar : Fin M → ℕ) (γ : ℝ) :
    tmhAction net o t alertTime tauStar γ ∈ obsAdmissibleActions o :=
  tmhActionPMF_mem_obsAdmissibleActions net o t alertTime tauStar γ
    (tmhAction_mem_support_tmhActionPMF net o t alertTime tauStar γ)

/-- Randomized Traveling Maintainer Heuristic lifted to a `HistoryPolicy net`, deriving each
alerted asset's phase-entry epoch $t_a = t - \tilde{t}_m$ from the observable state `toObsState`. -/
noncomputable def tmhPolicy {M : ℕ} (net : MaintenanceNetwork M) (tauStar : Fin M → ℕ)
    (γ : ℝ) : HistoryPolicy net where
  choose t hs _ :=
    let o := (hs ⟨t, Nat.lt_succ_self t⟩).toObsState
    tmhActionPMF net o t (fun m ↦ t - o.obsElapsed m) tauStar γ

lemma tmhPolicy_choose {M : ℕ} (net : MaintenanceNetwork M) (tauStar : Fin M → ℕ) (γ : ℝ)
    (t : ℕ) (hs : Fin (t + 1) → NetworkState net) (as : Fin t → MaintAction M) :
    (tmhPolicy net tauStar γ).choose t hs as =
      let o := (hs ⟨t, Nat.lt_succ_self t⟩).toObsState
      tmhActionPMF net o t (fun m ↦ t - o.obsElapsed m) tauStar γ := rfl

/-- `tmhPolicy` is an admissible history-dependent policy on every `MaintenanceNetwork M`. -/
theorem tmhPolicy_isAdmissible {M : ℕ} (net : MaintenanceNetwork M) (tauStar : Fin M → ℕ)
    (γ : ℝ) : (tmhPolicy net tauStar γ).IsAdmissible := by
  rw [HistoryPolicy.isAdmissible_iff]
  intro t hs as u hu
  rw [tmhPolicy_choose] at hu
  have hobs := tmhActionPMF_mem_obsAdmissibleActions net (hs ⟨t, Nat.lt_succ_self t⟩).toObsState
    t _ tauStar γ hu
  rw [mem_obsAdmissibleActions_iff, NetworkState.toObsState_remTime,
    NetworkState.toObsState_loc] at hobs
  exact mem_admissibleActions_iff.mpr hobs

/-- `tmhPolicy` depends only on the censored observable state history. -/
theorem tmhPolicy_isObsMeasurable {M : ℕ} (net : MaintenanceNetwork M) (tauStar : Fin M → ℕ)
    (γ : ℝ) : (tmhPolicy net tauStar γ).IsObsMeasurable := by
  rw [HistoryPolicy.isObsMeasurable_iff]
  intro t hs₁ hs₂ as hobs
  simp only [tmhPolicy_choose, hobs ⟨t, Nat.lt_succ_self t⟩]

/-- `tmhPolicy` is an admissible $\mathbf{L}_2$-eligible policy (`IsAllowedAt .L2`). -/
theorem tmhPolicy_isAllowedAt_L2 {M : ℕ} (net : MaintenanceNetwork M) (tauStar : Fin M → ℕ)
    (γ : ℝ) : (tmhPolicy net tauStar γ).IsAllowedAt .L2 := by
  rw [HistoryPolicy.isAllowedAt_iff]
  exact ⟨tmhPolicy_isAdmissible net tauStar γ, fun _ ↦ tmhPolicy_isObsMeasurable net tauStar γ⟩

end Papers.arxiv_2105_15119
end
