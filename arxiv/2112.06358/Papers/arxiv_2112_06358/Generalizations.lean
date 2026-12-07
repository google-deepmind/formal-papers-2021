module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwei Zhao, Hao Wang, Jianwei Huang,
   Xiaojun Lin, "Time-of-use Pricing for Energy Storage Investment", arXiv:2112.06358 (v3),
   https://arxiv.org/abs/2112.06358. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_06358.SupportGrouping

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elastic Demand and Imperfect Storage Model Generalizations

Formalization under standard Lean axioms of the two model generalizations in Appendices H and I
of Dongwei Zhao, Hao Wang, Jianwei Huang, and Xiaojun Lin, *"Time-of-use Pricing for Energy
Storage Investment"* (`arXiv:2112.06358v3`).

## Main declarations

* `elasticPeriod2Bill`, `elasticPeriod2Feasible`, `elasticPeriod2Value`, `elasticOptShift`,
  `isMinOn_elasticPeriod2Bill`, `elasticPeriod2Value_eq`, `elasticStage2Objective`,
  `elasticOptCapRV`, `elasticStage2Objective_eq_twoStageObjective_of_lt`,
  `isMinOn_elasticStage2Objective_elasticOptCapRV`, `elasticThresholdFinset`,
  `elasticAllThresholds`, `card_elasticAllThresholds_le`, `elasticStage1SocialCost`,
  `elasticStage1SocialCost_eq_of_disjoint_Ico`, `elastic_period2_constraint_counterexample`:
  elastic demand generalization and Period-2 constraint decoupling analysis.
* `equivPriceSpread`, `equivCap`, `equivPeakDemand`, `equivStorageCost`, `imperfectShiftOffset`,
  `imperfectPeriod2Bill`, `imperfectPeriod2Feasible`, `imperfectOptCharge`,
  `isMinOn_imperfectPeriod2Bill`, `imperfectOptCapRV`, `imperfectStage2Objective`,
  `isMinOn_imperfectStage2Objective_imperfectOptCapRV`, `imperfectThresholdFinset`,
  `equivPriceSpread_mem_thresholdFinsetRV_iff`, `imperfectAllThresholds`,
  `card_imperfectAllThresholds_le`, `imperfectStage1SocialCost`,
  `imperfectStage1SocialCost_eq_of_disjoint_Ico`: imperfect charge/discharge efficiency and
  linear degradation-cost generalization.

## Source correspondence

* Appendix H (`\label{fig:elastic1}`, `Appendix.tex` lines 1001–1091) in
  `Appendix.tex`: `elasticPeriod2Bill`, `elasticPeriod2Feasible`,
  `elasticPeriod2Value`, `elasticStage2Objective`, `elasticOptCapRV`,
  `isMinOn_elasticStage2Objective_elasticOptCapRV`, `elasticThresholdFinset`,
  `elasticStage1SocialCost_eq_of_disjoint_Ico`, `elastic_period2_constraint_counterexample`.
* Appendix I (`\label{fig:eff1}`, `Appendix.tex` lines 1107–1206) in
  `Appendix.tex`: `equivPriceSpread`, `imperfectPeriod2Bill`,
  `imperfectPeriod2Feasible`, `imperfectStage2Objective`,
  `isMinOn_imperfectStage2Objective_imperfectOptCapRV`, `imperfectThresholdFinset`,
  `equivPriceSpread_mem_thresholdFinsetRV_iff`, `imperfectStage1SocialCost_eq_of_disjoint_Ico`.

## Formalization Notes

* Appendix H (`Appendix.tex` lines 1049–1088, `arXiv:2112.06358v3`): the Period-2 display states
  `s_k ≤ D_k^p` (alongside the typographical grouping `(p^p D_k^p - q_k - s_k)` for
  `p^p * (D_k^p - q_k - s_k)`), while the Stage-II derivation in `Appendix.tex` lines 1080–1081
  reduces storage sizing for `p^Δ > e_k` to the residual inelastic peak demand
  `D_k^{p'} = D_k^p - D_k^e`. Under either literal `s_k ≤ D_k^p` or coupled `q_k + s_k ≤ D_k^p`,
  already-installed storage displaces inconvenience-bearing elastic shifting in low-demand
  scenarios, refuting the `D_k^p - D_k^e` Stage-II reduction on stochastic demands
  (`elastic_period2_constraint_counterexample`); decoupling inelastic storage dispatch as
  `s_k ≤ D_k^p - D_k^e` (`elasticPeriod2Feasible`) and evaluating `P_k` on `D_k^p - D_k^e`
  (`elasticThresholdFinset`) yields the exact Stage-II and Stage-I structure stated in
  Appendix H. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2112_06358

/-! ### 1. Model generalization for elastic demand -/

section ElasticDemand

/-- Period-2 daily operational cost combining linear elastic shift inconvenience `e * q`,
peak bill `pp * (dp - q - s)`, and off-peak bill `po * (dOff + q + s)`. -/
def elasticPeriod2Bill (pp po e dp dOff q s : ℝ) : ℝ :=
  e * q + pp * (dp - q - s) + po * (dOff + q + s)
theorem elasticPeriod2Bill_def (pp po e dp dOff q s : ℝ) :
    elasticPeriod2Bill pp po e dp dOff q s =
      e * q + pp * (dp - q - s) + po * (dOff + q + s) := by rfl
@[simp, grind =] theorem elasticPeriod2Bill_apply (pp po e dp dOff q s : ℝ) :
    elasticPeriod2Bill pp po e dp dOff q s =
      e * q + pp * (dp - q - s) + po * (dOff + q + s) := by rfl

/-- Affine decomposition `pp * dp + po * dOff - (pp - po - e) * q - (pp - po) * s`. -/
theorem elasticPeriod2Bill_eq_sub (pp po e dp dOff q s : ℝ) :
    elasticPeriod2Bill pp po e dp dOff q s =
      pp * dp + po * dOff - (pp - po - e) * q - (pp - po) * s := by
  rw [elasticPeriod2Bill_apply]; ring

/-- Feasible Period-2 decoupled elastic demand shift `q ∈ [0, de]` and storage dispatch
`s ∈ [0, min c (dp - de)]` serving the remaining inelastic peak demand `dp - de`. -/
def elasticPeriod2Feasible (c dp de : ℝ) : Set (ℝ × ℝ) :=
  {qs | 0 ≤ qs.1 ∧ qs.1 ≤ de ∧ 0 ≤ qs.2 ∧ qs.2 ≤ c ∧ qs.2 ≤ dp - de}
theorem elasticPeriod2Feasible_def (c dp de : ℝ) :
    elasticPeriod2Feasible c dp de =
      {qs | 0 ≤ qs.1 ∧ qs.1 ≤ de ∧ 0 ≤ qs.2 ∧ qs.2 ≤ c ∧ qs.2 ≤ dp - de} := by rfl
@[simp, grind =] theorem mem_elasticPeriod2Feasible {c dp de : ℝ} {qs : ℝ × ℝ} :
    qs ∈ elasticPeriod2Feasible c dp de ↔
      0 ≤ qs.1 ∧ qs.1 ≤ de ∧ 0 ≤ qs.2 ∧ qs.2 ≤ c ∧ qs.2 ≤ dp - de := by rfl

/-- Canonical optimal Period-2 elastic shift: `0` for `pDelta ≤ e`, `de` for `e < pDelta`. -/
noncomputable def elasticOptShift (pDelta e de : ℝ) : ℝ := if pDelta ≤ e then 0 else de
theorem elasticOptShift_def (pDelta e de : ℝ) :
    elasticOptShift pDelta e de = if pDelta ≤ e then 0 else de := by rfl
@[simp, grind =] theorem elasticOptShift_apply (pDelta e de : ℝ) :
    elasticOptShift pDelta e de = if pDelta ≤ e then 0 else de := by rfl

/-- In the low-spread regime `pDelta ≤ e`, `elasticOptShift` vanishes. -/
theorem elasticOptShift_eq_zero_of_le {pDelta e : ℝ} (de : ℝ) (hp : pDelta ≤ e) :
    elasticOptShift pDelta e de = 0 := by
  rw [elasticOptShift_apply, ite_eq_left_iff.mpr (absurd hp ·)]

/-- In the high-spread regime `e < pDelta`, `elasticOptShift` shifts all elastic demand `de`. -/
theorem elasticOptShift_eq_of_lt {pDelta e : ℝ} (de : ℝ) (hp : e < pDelta) :
    elasticOptShift pDelta e de = de := by
  rw [elasticOptShift_apply, ite_eq_right_iff.mpr fun h ↦ absurd hp (not_lt_of_ge h)]

/-- Optimal Period-2 dispatch with elastic demand: for `po ≤ pp`, `0 ≤ c`, `0 ≤ de`, and
`de ≤ dp`, `(elasticOptShift (pp - po) e de, min c (dp - de))` is feasible and minimizes
`elasticPeriod2Bill` over `elasticPeriod2Feasible c dp de`. -/
theorem isMinOn_elasticPeriod2Bill {pp po e dp dOff c de : ℝ} (hpo : po ≤ pp) (hc : 0 ≤ c)
    (hde : 0 ≤ de) (hdedp : de ≤ dp) :
    (elasticOptShift (pp - po) e de, min c (dp - de)) ∈ elasticPeriod2Feasible c dp de ∧
      IsMinOn (fun qs ↦ elasticPeriod2Bill pp po e dp dOff qs.1 qs.2)
        (elasticPeriod2Feasible c dp de)
        (elasticOptShift (pp - po) e de, min c (dp - de)) := by
  have hqMem : 0 ≤ elasticOptShift (pp - po) e de ∧ elasticOptShift (pp - po) e de ≤ de := by
    rw [elasticOptShift_apply]; split_ifs <;> simp [hde]
  refine ⟨⟨hqMem.1, hqMem.2, le_min hc (sub_nonneg.mpr hdedp), min_le_left _ _,
      min_le_right _ _⟩, isMinOn_iff.mpr fun qs hqs ↦ ?_⟩
  rw [mem_elasticPeriod2Feasible] at hqs
  dsimp only; rw [elasticPeriod2Bill_eq_sub, elasticPeriod2Bill_eq_sub]
  have hsLe : (pp - po) * qs.2 ≤ (pp - po) * min c (dp - de) :=
    mul_le_mul_of_nonneg_left (le_min hqs.2.2.2.1 hqs.2.2.2.2) (sub_nonneg.mpr hpo)
  have hqLe : (pp - po - e) * qs.1 ≤ (pp - po - e) * elasticOptShift (pp - po) e de := by
    rw [elasticOptShift_apply]; split_ifs with hSpread
    · rw [mul_zero]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hSpread) hqs.1
    · exact mul_le_mul_of_nonneg_left hqs.2.1 (sub_nonneg.mpr (le_of_not_ge hSpread))
  linarith

/-- Optimal Period-2 operational value `sInf` over `elasticPeriod2Feasible c dp de`. -/
noncomputable def elasticPeriod2Value (pp po e dp dOff c de : ℝ) : ℝ :=
  sInf ((fun qs : ℝ × ℝ ↦ elasticPeriod2Bill pp po e dp dOff qs.1 qs.2) ''
    elasticPeriod2Feasible c dp de)
theorem elasticPeriod2Value_def (pp po e dp dOff c de : ℝ) :
    elasticPeriod2Value pp po e dp dOff c de =
      sInf ((fun qs : ℝ × ℝ ↦ elasticPeriod2Bill pp po e dp dOff qs.1 qs.2) ''
        elasticPeriod2Feasible c dp de) := by rfl
@[simp, grind =] theorem elasticPeriod2Value_apply (pp po e dp dOff c de : ℝ) :
    elasticPeriod2Value pp po e dp dOff c de =
      sInf ((fun qs : ℝ × ℝ ↦ elasticPeriod2Bill pp po e dp dOff qs.1 qs.2) ''
        elasticPeriod2Feasible c dp de) := by rfl

/-- Closed-form Period-2 value under `po ≤ pp`, `0 ≤ c`, `0 ≤ de`, and `de ≤ dp`. -/
theorem elasticPeriod2Value_eq {pp po e dp dOff c de : ℝ} (hpo : po ≤ pp) (hc : 0 ≤ c)
    (hde : 0 ≤ de) (hdedp : de ≤ dp) :
    elasticPeriod2Value pp po e dp dOff c de =
      elasticPeriod2Bill pp po e dp dOff
        (elasticOptShift (pp - po) e de) (min c (dp - de)) := by
  obtain ⟨hMem, hMin⟩ := isMinOn_elasticPeriod2Bill (e := e) (dOff := dOff) hpo hc hde hdedp
  have hLeast :
      IsLeast ((fun qs : ℝ × ℝ ↦ elasticPeriod2Bill pp po e dp dOff qs.1 qs.2) ''
        elasticPeriod2Feasible c dp de)
        (elasticPeriod2Bill pp po e dp dOff
          (elasticOptShift (pp - po) e de) (min c (dp - de))) :=
    ⟨Set.mem_image_of_mem _ hMem, by rintro _ ⟨qs, hqs, rfl⟩; exact hMin hqs⟩
  rw [elasticPeriod2Value_apply, hLeast.csInf_eq]

/-- Stage-II discrete expected cost combining daily storage investment `θ * c` and expected
optimal Period-2 value `elasticPeriod2Value` over `elasticPeriod2Feasible`. -/
noncomputable def elasticStage2Objective (θ pp po e : ℝ) {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Dp Do De : Ω → ℝ) (c : ℝ) : ℝ :=
  θ * c + ∑ ω, w ω * elasticPeriod2Value pp po e (Dp ω) (Do ω) c (De ω)
theorem elasticStage2Objective_def (θ pp po e : ℝ) {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Dp Do De : Ω → ℝ) (c : ℝ) :
    elasticStage2Objective θ pp po e w Dp Do De c =
      θ * c + ∑ ω, w ω * elasticPeriod2Value pp po e (Dp ω) (Do ω) c (De ω) := by rfl
@[simp, grind =] theorem elasticStage2Objective_apply (θ pp po e : ℝ) {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Dp Do De : Ω → ℝ) (c : ℝ) :
    elasticStage2Objective θ pp po e w Dp Do De c =
      θ * c + ∑ ω, w ω * elasticPeriod2Value pp po e (Dp ω) (Do ω) c (De ω) := by rfl

/-- Canonical Stage-II optimal capacity for elastic demand: `0` when `pDelta ≤ e`, and
`optCapRV θ pDelta w (fun ω ↦ Dp ω - De ω)` when `e < pDelta`. -/
noncomputable def elasticOptCapRV (θ e pDelta : ℝ) {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Dp De : Ω → ℝ) : ℝ :=
  if pDelta ≤ e then 0 else optCapRV θ pDelta w (fun ω ↦ Dp ω - De ω)
theorem elasticOptCapRV_def (θ e pDelta : ℝ) {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Dp De : Ω → ℝ) :
    elasticOptCapRV θ e pDelta w Dp De =
      if pDelta ≤ e then 0 else optCapRV θ pDelta w (fun ω ↦ Dp ω - De ω) := by rfl
@[simp, grind =] theorem elasticOptCapRV_apply (θ e pDelta : ℝ) {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Dp De : Ω → ℝ) :
    elasticOptCapRV θ e pDelta w Dp De =
      if pDelta ≤ e then 0 else optCapRV θ pDelta w (fun ω ↦ Dp ω - De ω) := by rfl

/-- When `pDelta ≤ e`, optimal storage capacity vanishes (`elasticOptCapRV = 0`). -/
theorem elasticOptCapRV_eq_zero_of_le_shiftCost {e pDelta : ℝ} (θ : ℝ) {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Dp De : Ω → ℝ) (hp : pDelta ≤ e) :
    elasticOptCapRV θ e pDelta w Dp De = 0 := by
  rw [elasticOptCapRV_apply, ite_eq_left_iff.mpr (absurd hp ·)]

/-- When `e < θ`, `elasticOptCapRV θ e pDelta w Dp De` coincides with `optCapRV` on `Dp - De`
across all `pDelta : ℝ`. -/
theorem elasticOptCapRV_eq_optCapRV_of_lt {θ e : ℝ} (pDelta : ℝ) {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Dp De : Ω → ℝ) (heθ : e < θ) :
    elasticOptCapRV θ e pDelta w Dp De = optCapRV θ pDelta w (fun ω ↦ Dp ω - De ω) := by
  rw [elasticOptCapRV_apply]
  split_ifs with hp
  · exact (optCapRV_eq_zero_of_le w _ (hp.trans heθ.le)).symm
  · rfl

/-- In the high-spread regime `e < pp - po` with `po ≤ pp`, `0 ≤ c`, and `0 ≤ De ω ≤ Dp ω`,
`elasticStage2Objective` equals expected shift cost plus `Optimization.twoStageObjective` on
`(Dp - De, Do + De)`. -/
theorem elasticStage2Objective_eq_twoStageObjective_of_lt {θ pp po e c : ℝ}
    {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) {Dp De : Ω → ℝ} (Do : Ω → ℝ)
    (hpo : po ≤ pp) (he : e < pp - po) (hc : 0 ≤ c)
    (hDe : ∀ ω, 0 ≤ De ω) (hDeDp : ∀ ω, De ω ≤ Dp ω) :
    elasticStage2Objective θ pp po e w Dp Do De c =
      (∑ ω, w ω * e * De ω) +
        Optimization.twoStageObjective (fun x ↦ θ * x) w
          (fun ω x ↦ period2Bill pp po (Dp ω - De ω) (Do ω + De ω) (min x (Dp ω - De ω))) c := by
  rw [elasticStage2Objective_apply, Optimization.twoStageObjective_apply]
  have hSum :
      (∑ ω, w ω * elasticPeriod2Value pp po e (Dp ω) (Do ω) c (De ω)) =
      (∑ ω, w ω * e * De ω) +
        ∑ ω, w ω * period2Bill pp po (Dp ω - De ω) (Do ω + De ω) (min c (Dp ω - De ω)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [elasticPeriod2Value_eq hpo hc (hDe ω) (hDeDp ω),
      elasticOptShift_eq_of_lt (De ω) he, elasticPeriod2Bill_apply, period2Bill_apply]; ring
  rw [hSum]; ring

/-- Stage-II optimality under elastic demand: for probability weights `w`, `po ≤ pp`,
`0 ≤ e < θ`, and `0 ≤ De ω ≤ Dp ω`, `elasticOptCapRV θ e (pp - po) w Dp De` minimizes
`elasticStage2Objective` over `Set.Ici 0`. -/
theorem isMinOn_elasticStage2Objective_elasticOptCapRV {θ pp po e : ℝ}
    {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw : Optimization.IsProbWeights w)
    {Dp De : Ω → ℝ} (Do : Ω → ℝ) (hpo : po ≤ pp) (he : 0 ≤ e) (heθ : e < θ)
    (hDe : ∀ ω, 0 ≤ De ω) (hDeDp : ∀ ω, De ω ≤ Dp ω) :
    IsMinOn (elasticStage2Objective θ pp po e w Dp Do De) (Set.Ici 0)
      (elasticOptCapRV θ e (pp - po) w Dp De) := by
  have hObj : ∀ c : ℝ, 0 ≤ c → elasticStage2Objective θ pp po e w Dp Do De c =
      (∑ ω, w ω * (pp * Dp ω + po * Do ω - (pp - po - e) * elasticOptShift (pp - po) e (De ω))) +
        rvStage2ReducedCost θ (pp - po) w (fun ω ↦ Dp ω - De ω) c := fun c hc ↦ by
    rw [elasticStage2Objective_apply, rvStage2ReducedCost_apply]
    have hEq : ∑ ω : Ω, w ω * elasticPeriod2Value pp po e (Dp ω) (Do ω) c (De ω) =
        (∑ ω : Ω, w ω * (pp * Dp ω + po * Do ω -
          (pp - po - e) * elasticOptShift (pp - po) e (De ω))) -
          (pp - po) * ∑ ω : Ω, w ω * min c (Dp ω - De ω) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [elasticPeriod2Value_eq hpo hc (hDe ω) (hDeDp ω), elasticPeriod2Bill_eq_sub]; ring
    rw [hEq]; ring
  have hcOpt : 0 ≤ elasticOptCapRV θ e (pp - po) w Dp De := by
    rw [elasticOptCapRV_eq_optCapRV_of_lt (pp - po) w Dp De heθ]
    exact optCapRV_nonneg θ (pp - po) hw fun ω ↦ sub_nonneg.mpr (hDeDp ω)
  rw [isMinOn_iff]; intro c hc
  rw [hObj _ hcOpt, hObj c hc, elasticOptCapRV_eq_optCapRV_of_lt (pp - po) w Dp De heθ]
  linarith [isMinOn_iff.mp (isMinOn_rvStage2ReducedCost_optCapRV θ (pp - po) hw
    (he.trans_lt heθ) fun ω ↦ sub_nonneg.mpr (hDeDp ω)) c hc]

/-- Type `k`'s extended Stage-I price threshold finset `P_k ∪ {e_j | j ∈ K}`. -/
noncomputable def elasticThresholdFinset {K Ω : Type*} [Fintype K] [Fintype Ω]
    (θ e : K → ℝ) (w : Ω → ℝ) (Dp De : K → Ω → ℝ) (k : K) : Finset ℝ :=
  thresholdFinsetRV (θ k) w (fun ω ↦ Dp k ω - De k ω) ∪ Finset.univ.image e
theorem elasticThresholdFinset_def {K Ω : Type*} [Fintype K] [Fintype Ω]
    (θ e : K → ℝ) (w : Ω → ℝ) (Dp De : K → Ω → ℝ) (k : K) :
    elasticThresholdFinset θ e w Dp De k =
      thresholdFinsetRV (θ k) w (fun ω ↦ Dp k ω - De k ω) ∪ Finset.univ.image e := by rfl
@[simp, grind =] theorem elasticThresholdFinset_apply {K Ω : Type*} [Fintype K] [Fintype Ω]
    (θ e : K → ℝ) (w : Ω → ℝ) (Dp De : K → Ω → ℝ) (k : K) :
    elasticThresholdFinset θ e w Dp De k =
      thresholdFinsetRV (θ k) w (fun ω ↦ Dp k ω - De k ω) ∪ Finset.univ.image e := by rfl

/-- Union threshold finset `{0} ∪ ⋃ k, elasticThresholdFinset θ e w Dp De k`. -/
noncomputable def elasticAllThresholds {K Ω : Type*} [Fintype K] [Fintype Ω]
    (θ e : K → ℝ) (w : Ω → ℝ) (Dp De : K → Ω → ℝ) : Finset ℝ :=
  insert 0 (Finset.univ.biUnion (elasticThresholdFinset θ e w Dp De))
theorem elasticAllThresholds_def {K Ω : Type*} [Fintype K] [Fintype Ω]
    (θ e : K → ℝ) (w : Ω → ℝ) (Dp De : K → Ω → ℝ) :
    elasticAllThresholds θ e w Dp De =
      insert 0 (Finset.univ.biUnion (elasticThresholdFinset θ e w Dp De)) := by rfl
@[simp, grind =] theorem elasticAllThresholds_apply {K Ω : Type*} [Fintype K] [Fintype Ω]
    (θ e : K → ℝ) (w : Ω → ℝ) (Dp De : K → Ω → ℝ) :
    elasticAllThresholds θ e w Dp De =
      insert 0 (Finset.univ.biUnion (elasticThresholdFinset θ e w Dp De)) := by rfl

/-- Cardinality bound `(elasticAllThresholds θ e w Dp De).card ≤ |K| * (|Ω| + 1) + 1`. -/
theorem card_elasticAllThresholds_le {K Ω : Type*} [Fintype K] [Fintype Ω]
    (θ e : K → ℝ) (w : Ω → ℝ) (Dp De : K → Ω → ℝ) :
    (elasticAllThresholds θ e w Dp De).card ≤ Fintype.card K * (Fintype.card Ω + 1) + 1 := by
  classical
  let dSet : Finset ℝ := Finset.univ.biUnion fun k ↦
    Finset.univ.image (discreteThreshold (θ k) (sortedPeakProb w (fun ω ↦ Dp k ω - De k ω)))
  have hSub : elasticAllThresholds θ e w Dp De ⊆ insert 0 (dSet ∪ Finset.univ.image e) := by
    intro x hx
    rw [elasticAllThresholds_apply, Finset.mem_insert, Finset.mem_biUnion] at hx
    rcases hx with rfl | ⟨k, _, hk⟩
    · exact Finset.mem_insert_self 0 _
    · rw [elasticThresholdFinset_apply, Finset.mem_union, thresholdFinsetRV_apply,
        discreteThresholdFinset_apply, Finset.mem_insert] at hk
      rcases hk with (rfl | hImg) | hE
      · exact Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hImg⟩))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hE)
  refine (Finset.card_le_card hSub).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_union_le _ _).trans ?_) 1))
  have h1 : dSet.card ≤ Fintype.card K * Fintype.card Ω :=
    Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun k _ ↦ Finset.card_image_le.trans
      (by simpa using sortedCard_le w (fun ω ↦ Dp k ω - De k ω))).trans_eq (by simp)
  have h2 : (Finset.univ.image e).card ≤ Fintype.card K := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset K)) (f := e)
  exact (Nat.add_le_add h1 h2).trans_eq (by ring)

/-- Stage-I social cost under elastic demand: storage investment, expected demand-shift cost,
and expected quadratic supply cost on residual peak `Dp - q - s` and off-peak `Do + q + s`. -/
noncomputable def elasticStage1SocialCost {K Ω : Type*} [Fintype K] [Fintype Ω]
    (α β γ Hp Ho : ℝ) (θ e : K → ℝ) (w : Ω → ℝ) (Dp Do De : K → Ω → ℝ) (pDelta : ℝ) : ℝ :=
  let c k := elasticOptCapRV (θ k) (e k) pDelta w (Dp k) (De k)
  let q k ω := elasticOptShift pDelta (e k) (De k ω)
  let s k ω := min (c k) (Dp k ω - De k ω)
  (∑ k, θ k * c k) + (∑ k, ∑ ω, w ω * (e k * q k ω)) + ∑ ω, w ω *
    (periodSupplyCost α β γ Hp (∑ k, (Dp k ω - q k ω - s k ω)) +
      periodSupplyCost α β γ Ho (∑ k, (Do k ω + q k ω + s k ω)))
theorem elasticStage1SocialCost_def {K Ω : Type*} [Fintype K] [Fintype Ω]
    (α β γ Hp Ho : ℝ) (θ e : K → ℝ) (w : Ω → ℝ) (Dp Do De : K → Ω → ℝ) (pDelta : ℝ) :
    elasticStage1SocialCost α β γ Hp Ho θ e w Dp Do De pDelta =
      let c k := elasticOptCapRV (θ k) (e k) pDelta w (Dp k) (De k)
      let q k ω := elasticOptShift pDelta (e k) (De k ω)
      let s k ω := min (c k) (Dp k ω - De k ω)
      (∑ k, θ k * c k) + (∑ k, ∑ ω, w ω * (e k * q k ω)) + ∑ ω, w ω *
        (periodSupplyCost α β γ Hp (∑ k, (Dp k ω - q k ω - s k ω)) +
          periodSupplyCost α β γ Ho (∑ k, (Do k ω + q k ω + s k ω))) := by rfl
@[simp, grind =] theorem elasticStage1SocialCost_apply {K Ω : Type*} [Fintype K] [Fintype Ω]
    (α β γ Hp Ho : ℝ) (θ e : K → ℝ) (w : Ω → ℝ) (Dp Do De : K → Ω → ℝ) (pDelta : ℝ) :
    elasticStage1SocialCost α β γ Hp Ho θ e w Dp Do De pDelta =
      (∑ k, θ k * elasticOptCapRV (θ k) (e k) pDelta w (Dp k) (De k)) +
        (∑ k, ∑ ω, w ω * (e k * elasticOptShift pDelta (e k) (De k ω))) +
        ∑ ω, w ω * (periodSupplyCost α β γ Hp
          (∑ k, (Dp k ω - elasticOptShift pDelta (e k) (De k ω) -
            min (elasticOptCapRV (θ k) (e k) pDelta w (Dp k) (De k)) (Dp k ω - De k ω))) +
          periodSupplyCost α β γ Ho (∑ k, (Do k ω + elasticOptShift pDelta (e k) (De k ω) +
            min (elasticOptCapRV (θ k) (e k) pDelta w (Dp k) (De k)) (Dp k ω - De k ω)))) := by
  rfl

private lemma optCapRV_eq_of_disjoint_Ico_loc {Ω : Type*} [Fintype Ω] {θ p₁ p₂ : ℝ}
    {w : Ω → ℝ} (Dp : Ω → ℝ) (hw : Optimization.IsProbWeights w) (hθ : 0 < θ) (hp : p₁ ≤ p₂)
    (hDisj : ∀ t ∈ (thresholdFinsetRV θ w Dp).erase 0, t ∉ Set.Ico p₁ p₂) :
    optCapRV θ p₁ w Dp = optCapRV θ p₂ w Dp := by
  let hM := sortedCard_pos hw Dp
  set ρ := sortedPeakProb w Dp
  have hIff : ∀ m, discreteThreshold θ ρ m < p₁ ↔ discreteThreshold θ ρ m < p₂ := fun m ↦
    ⟨(·.trans_le hp), fun hLt ↦ by_contra fun hNotLt ↦ hDisj _ (by
      rw [Finset.mem_erase, thresholdFinsetRV_apply, discreteThresholdFinset_apply]
      exact ⟨(discreteThreshold_pos hθ (sortedPeakProb_pos w Dp) m).ne',
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ m))⟩)
      ⟨not_lt.mp hNotLt, hLt⟩⟩
  have hθIff : p₁ ≤ θ ↔ p₂ ≤ θ := by
    have h0 := hIff ⟨0, hM⟩
    rw [discreteThreshold_zero hM θ (sum_sortedPeakProb_eq_one hw Dp)] at h0
    exact not_lt.symm.trans (not_congr h0 |>.trans not_lt)
  rw [optCapRV_apply, optCapRV_apply, optCapTable_apply, optCapTable_apply]
  by_cases hp₁ : p₁ ≤ θ
  · simp [hp₁, hθIff.mp hp₁]
  · have hp₂ : ¬ p₂ ≤ θ := fun h ↦ hp₁ (hθIff.mpr h)
    have hF : Finset.univ.filter (discreteThreshold θ ρ · < p₁) =
        Finset.univ.filter (discreteThreshold θ ρ · < p₂) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hIff m
    simp only [hp₁, hp₂, ↓reduceIte]; rw [hF]

/-- Step-wise constancy of `elasticStage1SocialCost`: when `p₁ ≤ p₂` and `Set.Ico p₁ p₂` avoids
`elasticAllThresholds θ e w Dp De`, `elasticStage1SocialCost` agrees at `p₁` and `p₂`. -/
theorem elasticStage1SocialCost_eq_of_disjoint_Ico {K Ω : Type*} [Fintype K] [Fintype Ω]
    (α β γ Hp Ho : ℝ) {θ e : K → ℝ} {w : Ω → ℝ} (Dp Do De : K → Ω → ℝ) {p₁ p₂ : ℝ}
    (hw : Optimization.IsProbWeights w) (he : ∀ k, 0 ≤ e k) (heθ : ∀ k, e k < θ k)
    (hp : p₁ ≤ p₂) (hDisj : ∀ t ∈ elasticAllThresholds θ e w Dp De, t ∉ Set.Ico p₁ p₂) :
    elasticStage1SocialCost α β γ Hp Ho θ e w Dp Do De p₁ =
      elasticStage1SocialCost α β γ Hp Ho θ e w Dp Do De p₂ := by
  classical
  have hCap : ∀ k, elasticOptCapRV (θ k) (e k) p₁ w (Dp k) (De k) =
      elasticOptCapRV (θ k) (e k) p₂ w (Dp k) (De k) := fun k ↦ by
    rw [elasticOptCapRV_eq_optCapRV_of_lt p₁ w (Dp k) (De k) (heθ k),
      elasticOptCapRV_eq_optCapRV_of_lt p₂ w (Dp k) (De k) (heθ k)]
    refine optCapRV_eq_of_disjoint_Ico_loc (fun ω ↦ Dp k ω - De k ω) hw
      ((he k).trans_lt (heθ k)) hp fun t ht ↦ hDisj t ?_
    rw [elasticAllThresholds_apply]
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
      Finset.mem_union_left _ (Finset.mem_of_mem_erase ht)⟩)
  have hShift : ∀ k ω,
      elasticOptShift p₁ (e k) (De k ω) = elasticOptShift p₂ (e k) (De k ω) := fun k ω ↦ by
    have heMem : e k ∈ elasticAllThresholds θ e w Dp De := by
      rw [elasticAllThresholds_apply]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩)
    have hIff : p₁ ≤ e k ↔ p₂ ≤ e k :=
      ⟨fun h1 ↦ by_contra fun h2 ↦ hDisj (e k) heMem ⟨h1, lt_of_not_ge h2⟩, (hp.trans ·)⟩
    simp only [elasticOptShift_apply, hIff]
  simp only [elasticStage1SocialCost_apply, hCap, hShift]

/-- Literal Period-2 feasible set `{qs | 0 ≤ qs.1 ≤ de ∧ 0 ≤ qs.2 ≤ c ∧ qs.2 ≤ dp}` with
unreduced peak bound `qs.2 ≤ dp`. -/
def literalElasticPeriod2Feasible (c dp de : ℝ) : Set (ℝ × ℝ) :=
  {qs | 0 ≤ qs.1 ∧ qs.1 ≤ de ∧ 0 ≤ qs.2 ∧ qs.2 ≤ c ∧ qs.2 ≤ dp}
theorem literalElasticPeriod2Feasible_def (c dp de : ℝ) :
    literalElasticPeriod2Feasible c dp de =
      {qs | 0 ≤ qs.1 ∧ qs.1 ≤ de ∧ 0 ≤ qs.2 ∧ qs.2 ≤ c ∧ qs.2 ≤ dp} := by rfl
@[simp, grind =] theorem mem_literalElasticPeriod2Feasible {c dp de : ℝ} {qs : ℝ × ℝ} :
    qs ∈ literalElasticPeriod2Feasible c dp de ↔
      0 ≤ qs.1 ∧ qs.1 ≤ de ∧ 0 ≤ qs.2 ∧ qs.2 ≤ c ∧ qs.2 ≤ dp := by rfl

/-- Coupled Period-2 feasible set `{qs | 0 ≤ qs.1 ≤ de ∧ 0 ≤ qs.2 ≤ c ∧ qs.1 + qs.2 ≤ dp}`
with joint non-negative peak load constraint `qs.1 + qs.2 ≤ dp`. -/
def coupledElasticPeriod2Feasible (c dp de : ℝ) : Set (ℝ × ℝ) :=
  {qs | 0 ≤ qs.1 ∧ qs.1 ≤ de ∧ 0 ≤ qs.2 ∧ qs.2 ≤ c ∧ qs.1 + qs.2 ≤ dp}
theorem coupledElasticPeriod2Feasible_def (c dp de : ℝ) :
    coupledElasticPeriod2Feasible c dp de =
      {qs | 0 ≤ qs.1 ∧ qs.1 ≤ de ∧ 0 ≤ qs.2 ∧ qs.2 ≤ c ∧ qs.1 + qs.2 ≤ dp} := by rfl
@[simp, grind =] theorem mem_coupledElasticPeriod2Feasible {c dp de : ℝ} {qs : ℝ × ℝ} :
    qs ∈ coupledElasticPeriod2Feasible c dp de ↔
      0 ≤ qs.1 ∧ qs.1 ≤ de ∧ 0 ≤ qs.2 ∧ qs.2 ≤ c ∧ qs.1 + qs.2 ≤ dp := by rfl

/-- Stage-II expected cost under `literalElasticPeriod2Feasible` (`s_k ≤ D_k^p`). -/
noncomputable def literalElasticStage2Obj (θ pp po e : ℝ) {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Dp Do De : Ω → ℝ) (c : ℝ) : ℝ :=
  θ * c + ∑ ω, w ω *
    sInf ((fun qs : ℝ × ℝ ↦ elasticPeriod2Bill pp po e (Dp ω) (Do ω) qs.1 qs.2) ''
      literalElasticPeriod2Feasible c (Dp ω) (De ω))
theorem literalElasticStage2Obj_def (θ pp po e : ℝ) {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Dp Do De : Ω → ℝ) (c : ℝ) :
    literalElasticStage2Obj θ pp po e w Dp Do De c =
      θ * c + ∑ ω, w ω *
        sInf ((fun qs : ℝ × ℝ ↦ elasticPeriod2Bill pp po e (Dp ω) (Do ω) qs.1 qs.2) ''
          literalElasticPeriod2Feasible c (Dp ω) (De ω)) := by rfl
@[simp, grind =] theorem literalElasticStage2Obj_apply (θ pp po e : ℝ) {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Dp Do De : Ω → ℝ) (c : ℝ) :
    literalElasticStage2Obj θ pp po e w Dp Do De c =
      θ * c + ∑ ω, w ω *
        sInf ((fun qs : ℝ × ℝ ↦ elasticPeriod2Bill pp po e (Dp ω) (Do ω) qs.1 qs.2) ''
          literalElasticPeriod2Feasible c (Dp ω) (De ω)) := by rfl

/-- Stage-II expected cost under `coupledElasticPeriod2Feasible` (`q_k + s_k ≤ D_k^p`). -/
noncomputable def coupledElasticStage2Obj (θ pp po e : ℝ) {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Dp Do De : Ω → ℝ) (c : ℝ) : ℝ :=
  θ * c + ∑ ω, w ω *
    sInf ((fun qs : ℝ × ℝ ↦ elasticPeriod2Bill pp po e (Dp ω) (Do ω) qs.1 qs.2) ''
      coupledElasticPeriod2Feasible c (Dp ω) (De ω))
theorem coupledElasticStage2Obj_def (θ pp po e : ℝ) {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Dp Do De : Ω → ℝ) (c : ℝ) :
    coupledElasticStage2Obj θ pp po e w Dp Do De c =
      θ * c + ∑ ω, w ω *
        sInf ((fun qs : ℝ × ℝ ↦ elasticPeriod2Bill pp po e (Dp ω) (Do ω) qs.1 qs.2) ''
          coupledElasticPeriod2Feasible c (Dp ω) (De ω)) := by rfl
@[simp, grind =] theorem coupledElasticStage2Obj_apply (θ pp po e : ℝ) {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Dp Do De : Ω → ℝ) (c : ℝ) :
    coupledElasticStage2Obj θ pp po e w Dp Do De c =
      θ * c + ∑ ω, w ω *
        sInf ((fun qs : ℝ × ℝ ↦ elasticPeriod2Bill pp po e (Dp ω) (Do ω) qs.1 qs.2) ''
          coupledElasticPeriod2Feasible c (Dp ω) (De ω)) := by rfl

/-- Two-scenario counterexample (`w = (1/2, 1/2)`, `Dp = (10, 20)`, `De = (3, 6)`, `θ = 5`,
`e = 4`, `pp = 8`, `po = 0`) showing that neither `literalElasticStage2Obj` (`s_k ≤ D_k^p`) nor
`coupledElasticStage2Obj` (`q_k + s_k ≤ D_k^p`) is minimized at the residual-demand capacity
`optCapRV 5 8 w (Dp - De) = 7`, since `c = 10` achieves strictly lower expected cost in both. -/
theorem elastic_period2_constraint_counterexample :
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let Dp : Fin 2 → ℝ := ![10, 20]
    let De : Fin 2 → ℝ := ![3, 6]
    let Do : Fin 2 → ℝ := ![0, 0]
    Optimization.IsProbWeights w ∧
      (∀ ω, 0 ≤ De ω ∧ De ω ≤ Dp ω) ∧
      optCapRV 5 8 w (fun ω ↦ Dp ω - De ω) = 7 ∧
      literalElasticStage2Obj 5 8 0 4 w Dp Do De 10 <
        literalElasticStage2Obj 5 8 0 4 w Dp Do De 7 ∧
      ¬ IsMinOn (literalElasticStage2Obj 5 8 0 4 w Dp Do De) (Set.Ici 0)
          (optCapRV 5 8 w (fun ω ↦ Dp ω - De ω)) ∧
      coupledElasticStage2Obj 5 8 0 4 w Dp Do De 10 <
        coupledElasticStage2Obj 5 8 0 4 w Dp Do De 7 ∧
      ¬ IsMinOn (coupledElasticStage2Obj 5 8 0 4 w Dp Do De) (Set.Ici 0)
          (optCapRV 5 8 w (fun ω ↦ Dp ω - De ω)) := by
  intro w Dp De Do
  have hw : Optimization.IsProbWeights w := by
    rw [Optimization.isProbWeights_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [w], ?_⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, w]; norm_num
  have hDeDp : ∀ ω, 0 ≤ De ω ∧ De ω ≤ Dp ω := fun ω ↦ by fin_cases ω <;> norm_num [Dp, De]
  have hResOpt : optCapRV 5 8 w (fun ω ↦ Dp ω - De ω) = 7 := by
    let D' : Fin 2 → ℝ := fun ω ↦ Dp ω - De ω
    have hMin := isMinOn_rvStage2ReducedCost_optCapRV 5 8 hw (Dp := D') (by norm_num)
      (fun ω ↦ by fin_cases ω <;> norm_num [D', Dp, De])
    set c0 := optCapRV 5 8 w D'
    have hLe7 : rvStage2ReducedCost 5 8 w D' c0 ≤ rvStage2ReducedCost 5 8 w D' 7 :=
      isMinOn_iff.mp hMin 7 (by norm_num)
    rw [rvStage2ReducedCost_apply, rvStage2ReducedCost_apply, Fin.sum_univ_two,
      Fin.sum_univ_two] at hLe7
    simp only [D', w, Dp, De, Matrix.cons_val_zero, Matrix.cons_val_one] at hLe7
    by_contra hNe
    rcases lt_or_gt_of_ne hNe with hLt | hGt
    · have h1 : min c0 (10 - 3) = c0 := min_eq_left (by linarith)
      have h2 : min c0 (20 - 6) = c0 := min_eq_left (by linarith)
      rw [h1, h2] at hLe7; norm_num at hLe7; linarith
    · have h1 : min c0 7 = 7 := min_eq_right hGt.le
      have h2 : min c0 14 ≤ c0 := min_le_left _ _
      norm_num at hLe7
      rw [h1] at hLe7; linarith
  have hBddLit : ∀ c dp de : ℝ, BddBelow
      ((fun qs : ℝ × ℝ ↦ elasticPeriod2Bill 8 0 4 dp 0 qs.1 qs.2) ''
        literalElasticPeriod2Feasible c dp de) := fun c dp de ↦
    ⟨8 * dp - 4 * max de 0 - 8 * max c 0, by
      rintro _ ⟨qs, ⟨_, hq1, _, hs1, _⟩, rfl⟩
      dsimp only; rw [elasticPeriod2Bill_apply]
      have : qs.1 ≤ max de 0 := hq1.trans (le_max_left _ _)
      have : qs.2 ≤ max c 0 := hs1.trans (le_max_left _ _)
      linarith⟩
  have hBddCoup : ∀ c dp de : ℝ, BddBelow
      ((fun qs : ℝ × ℝ ↦ elasticPeriod2Bill 8 0 4 dp 0 qs.1 qs.2) ''
        coupledElasticPeriod2Feasible c dp de) := fun c dp de ↦
    ⟨8 * dp - 4 * max de 0 - 8 * max c 0, by
      rintro _ ⟨qs, ⟨_, hq1, _, hs1, _⟩, rfl⟩
      dsimp only; rw [elasticPeriod2Bill_apply]
      have : qs.1 ≤ max de 0 := hq1.trans (le_max_left _ _)
      have : qs.2 ≤ max c 0 := hs1.trans (le_max_left _ _)
      linarith⟩
  have hLit10 : literalElasticStage2Obj 5 8 0 4 w Dp Do De 10 ≤ 72 := by
    rw [literalElasticStage2Obj_apply, Fin.sum_univ_two]
    simp only [w, Dp, De, Do, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : sInf ((fun qs : ℝ × ℝ ↦ elasticPeriod2Bill 8 0 4 10 0 qs.1 qs.2) ''
        literalElasticPeriod2Feasible 10 10 3) ≤ -12 :=
      (csInf_le (hBddLit 10 10 3)
        ⟨(3, 10), by norm_num [mem_literalElasticPeriod2Feasible], rfl⟩).trans
        (by norm_num [elasticPeriod2Bill_apply])
    have h1 : sInf ((fun qs : ℝ × ℝ ↦ elasticPeriod2Bill 8 0 4 20 0 qs.1 qs.2) ''
        literalElasticPeriod2Feasible 10 20 6) ≤ 56 :=
      (csInf_le (hBddLit 10 20 6)
        ⟨(6, 10), by norm_num [mem_literalElasticPeriod2Feasible], rfl⟩).trans
        (by norm_num [elasticPeriod2Bill_apply])
    linarith
  have hLit7 : 81 ≤ literalElasticStage2Obj 5 8 0 4 w Dp Do De 7 := by
    rw [literalElasticStage2Obj_apply, Fin.sum_univ_two]
    simp only [w, Dp, De, Do, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : 12 ≤ sInf ((fun qs : ℝ × ℝ ↦ elasticPeriod2Bill 8 0 4 10 0 qs.1 qs.2) ''
        literalElasticPeriod2Feasible 7 10 3) :=
      le_csInf ⟨_, ⟨(0, 0), by norm_num [mem_literalElasticPeriod2Feasible], rfl⟩⟩ <| by
        rintro _ ⟨qs, ⟨_, hq, _, hs, _⟩, rfl⟩
        dsimp only; rw [elasticPeriod2Bill_apply]; linarith
    have h1 : 80 ≤ sInf ((fun qs : ℝ × ℝ ↦ elasticPeriod2Bill 8 0 4 20 0 qs.1 qs.2) ''
        literalElasticPeriod2Feasible 7 20 6) :=
      le_csInf ⟨_, ⟨(0, 0), by norm_num [mem_literalElasticPeriod2Feasible], rfl⟩⟩ <| by
        rintro _ ⟨qs, ⟨_, hq, _, hs, _⟩, rfl⟩
        dsimp only; rw [elasticPeriod2Bill_apply]; linarith
    linarith
  have hCoup10 : coupledElasticStage2Obj 5 8 0 4 w Dp Do De 10 ≤ 78 := by
    rw [coupledElasticStage2Obj_apply, Fin.sum_univ_two]
    simp only [w, Dp, De, Do, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : sInf ((fun qs : ℝ × ℝ ↦ elasticPeriod2Bill 8 0 4 10 0 qs.1 qs.2) ''
        coupledElasticPeriod2Feasible 10 10 3) ≤ 0 :=
      (csInf_le (hBddCoup 10 10 3)
        ⟨(0, 10), by norm_num [mem_coupledElasticPeriod2Feasible], rfl⟩).trans
        (by norm_num [elasticPeriod2Bill_apply])
    have h1 : sInf ((fun qs : ℝ × ℝ ↦ elasticPeriod2Bill 8 0 4 20 0 qs.1 qs.2) ''
        coupledElasticPeriod2Feasible 10 20 6) ≤ 56 :=
      (csInf_le (hBddCoup 10 20 6)
        ⟨(6, 10), by norm_num [mem_coupledElasticPeriod2Feasible], rfl⟩).trans
        (by norm_num [elasticPeriod2Bill_apply])
    linarith
  have hCoup7 : 81 ≤ coupledElasticStage2Obj 5 8 0 4 w Dp Do De 7 := by
    rw [coupledElasticStage2Obj_apply, Fin.sum_univ_two]
    simp only [w, Dp, De, Do, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : 12 ≤ sInf ((fun qs : ℝ × ℝ ↦ elasticPeriod2Bill 8 0 4 10 0 qs.1 qs.2) ''
        coupledElasticPeriod2Feasible 7 10 3) :=
      le_csInf ⟨_, ⟨(0, 0), by norm_num [mem_coupledElasticPeriod2Feasible], rfl⟩⟩ <| by
        rintro _ ⟨qs, ⟨_, hq, _, hs, _⟩, rfl⟩
        dsimp only; rw [elasticPeriod2Bill_apply]; linarith
    have h1 : 80 ≤ sInf ((fun qs : ℝ × ℝ ↦ elasticPeriod2Bill 8 0 4 20 0 qs.1 qs.2) ''
        coupledElasticPeriod2Feasible 7 20 6) :=
      le_csInf ⟨_, ⟨(0, 0), by norm_num [mem_coupledElasticPeriod2Feasible], rfl⟩⟩ <| by
        rintro _ ⟨qs, ⟨_, hq, _, hs, _⟩, rfl⟩
        dsimp only; rw [elasticPeriod2Bill_apply]; linarith
    linarith
  have hLitLt : literalElasticStage2Obj 5 8 0 4 w Dp Do De 10 <
      literalElasticStage2Obj 5 8 0 4 w Dp Do De 7 := by linarith
  have hCoupLt : coupledElasticStage2Obj 5 8 0 4 w Dp Do De 10 <
      coupledElasticStage2Obj 5 8 0 4 w Dp Do De 7 := by linarith
  refine ⟨hw, hDeDp, hResOpt, hLitLt, ?_, hCoupLt, ?_⟩
  · rw [hResOpt]; intro hMin
    exact hLitLt.not_ge (isMinOn_iff.mp hMin 10 (by norm_num))
  · rw [hResOpt]; intro hMin
    exact hCoupLt.not_ge (isMinOn_iff.mp hMin 10 (by norm_num))

end ElasticDemand

/-! ### 2. Imperfect efficiency and linear degradation cost -/

section ImperfectStorage

/-- Equivalent price spread `p_k^{Δ†}` for efficiencies `(ηc, ηd)` and degradation `τ`. -/
def equivPriceSpread (pDelta po ηc ηd τ : ℝ) : ℝ :=
  pDelta * (ηd * ηc) - po * (1 - ηd * ηc) - τ * (1 + ηd * ηc)
theorem equivPriceSpread_def (pDelta po ηc ηd τ : ℝ) : equivPriceSpread pDelta po ηc ηd τ =
    pDelta * (ηd * ηc) - po * (1 - ηd * ηc) - τ * (1 + ηd * ηc) := by rfl
@[simp, grind =] theorem equivPriceSpread_apply (pDelta po ηc ηd τ : ℝ) :
    equivPriceSpread pDelta po ηc ηd τ =
      pDelta * (ηd * ηc) - po * (1 - ηd * ηc) - τ * (1 + ηd * ηc) := by rfl

/-- Equivalent storage capacity `c_k^† = c / ηc`. -/
noncomputable def equivCap (ηc c : ℝ) : ℝ := c / ηc
theorem equivCap_def (ηc c : ℝ) : equivCap ηc c = c / ηc := by rfl
@[simp, grind =] theorem equivCap_apply (ηc c : ℝ) : equivCap ηc c = c / ηc := by rfl

/-- Equivalent peak demand `D_k^{p†} = dp / (ηc * ηd)`. -/
noncomputable def equivPeakDemand (ηc ηd dp : ℝ) : ℝ := dp / (ηc * ηd)
theorem equivPeakDemand_def (ηc ηd dp : ℝ) : equivPeakDemand ηc ηd dp = dp / (ηc * ηd) := by rfl
@[simp, grind =] theorem equivPeakDemand_apply (ηc ηd dp : ℝ) :
    equivPeakDemand ηc ηd dp = dp / (ηc * ηd) := by rfl

/-- Equivalent daily unit storage cost `θ_k^† = ηc * θ`. -/
def equivStorageCost (ηc θ : ℝ) : ℝ := ηc * θ
theorem equivStorageCost_def (ηc θ : ℝ) : equivStorageCost ηc θ = ηc * θ := by rfl
@[simp, grind =] theorem equivStorageCost_apply (ηc θ : ℝ) :
    equivStorageCost ηc θ = ηc * θ := by rfl

/-- Threshold shift offset `A_k = (τ * (1 + ηd * ηc) + po * (1 - ηc * ηd)) / (ηc * ηd)`. -/
noncomputable def imperfectShiftOffset (po ηc ηd τ : ℝ) : ℝ :=
  (τ * (1 + ηd * ηc) + po * (1 - ηc * ηd)) / (ηc * ηd)
theorem imperfectShiftOffset_def (po ηc ηd τ : ℝ) : imperfectShiftOffset po ηc ηd τ =
    (τ * (1 + ηd * ηc) + po * (1 - ηc * ηd)) / (ηc * ηd) := by rfl
@[simp, grind =] theorem imperfectShiftOffset_apply (po ηc ηd τ : ℝ) :
    imperfectShiftOffset po ηc ηd τ =
      (τ * (1 + ηd * ηc) + po * (1 - ηc * ηd)) / (ηc * ηd) := by rfl

/-- Period-2 daily operational electricity and degradation cost under efficiencies `(ηc, ηd)`
and unit degradation cost `τ`. -/
def imperfectPeriod2Bill (pp po ηc ηd τ dp dOff s : ℝ) : ℝ :=
  pp * (dp - ηd * ηc * s) + po * (dOff + s) + τ * s * (1 + ηd * ηc)
theorem imperfectPeriod2Bill_def (pp po ηc ηd τ dp dOff s : ℝ) :
    imperfectPeriod2Bill pp po ηc ηd τ dp dOff s =
      pp * (dp - ηd * ηc * s) + po * (dOff + s) + τ * s * (1 + ηd * ηc) := by rfl
@[simp, grind =] theorem imperfectPeriod2Bill_apply (pp po ηc ηd τ dp dOff s : ℝ) :
    imperfectPeriod2Bill pp po ηc ηd τ dp dOff s =
      pp * (dp - ηd * ηc * s) + po * (dOff + s) + τ * s * (1 + ηd * ηc) := by rfl

/-- Feasible Period-2 charging set `{s | 0 ≤ ηc * s ∧ ηc * s ≤ c ∧ ηc * ηd * s ≤ dp}`. -/
def imperfectPeriod2Feasible (ηc ηd c dp : ℝ) : Set ℝ :=
  {s | 0 ≤ ηc * s ∧ ηc * s ≤ c ∧ ηc * ηd * s ≤ dp}
theorem imperfectPeriod2Feasible_def (ηc ηd c dp : ℝ) : imperfectPeriod2Feasible ηc ηd c dp =
    {s | 0 ≤ ηc * s ∧ ηc * s ≤ c ∧ ηc * ηd * s ≤ dp} := by rfl
@[simp, grind =] theorem mem_imperfectPeriod2Feasible {ηc ηd c dp s : ℝ} :
    s ∈ imperfectPeriod2Feasible ηc ηd c dp ↔
      0 ≤ ηc * s ∧ ηc * s ≤ c ∧ ηc * ηd * s ≤ dp := by rfl

/-- Exact equivalence between `imperfectPeriod2Feasible` and `period2Feasible` on
`(equivCap ηc c, equivPeakDemand ηc ηd dp)`. -/
theorem imperfectPeriod2Feasible_eq_period2Feasible {ηc ηd : ℝ} (c dp : ℝ)
    (hηc : 0 < ηc) (hηd : 0 < ηd) :
    imperfectPeriod2Feasible ηc ηd c dp =
      period2Feasible (equivCap ηc c) (equivPeakDemand ηc ηd dp) := by
  ext s
  rw [mem_imperfectPeriod2Feasible, mem_period2Feasible, equivCap_apply, equivPeakDemand_apply]
  have hηcd : 0 < ηc * ηd := mul_pos hηc hηd
  exact ⟨fun ⟨h0, hc, hdp⟩ ↦ ⟨(mul_nonneg_iff_of_pos_left hηc).mp h0,
      (le_div_iff₀ hηc).mpr (by linarith), (le_div_iff₀ hηcd).mpr (by linarith)⟩,
    fun ⟨h0, hc, hdp⟩ ↦ ⟨mul_nonneg hηc.le h0, by linarith [(le_div_iff₀ hηc).mp hc],
      by linarith [(le_div_iff₀ hηcd).mp hdp]⟩⟩

/-- Affine reduction of `imperfectPeriod2Bill` in terms of `equivPriceSpread (pp - po)`. -/
theorem imperfectPeriod2Bill_eq_sub (pp po ηc ηd τ dp dOff s : ℝ) :
    imperfectPeriod2Bill pp po ηc ηd τ dp dOff s =
      pp * dp + po * dOff - equivPriceSpread (pp - po) po ηc ηd τ * s := by
  rw [imperfectPeriod2Bill_apply, equivPriceSpread_apply]; ring

/-- Storage investment equivalence `θ * c = equivStorageCost ηc θ * equivCap ηc c`. -/
theorem mul_equivCap_eq (θ c : ℝ) {ηc : ℝ} (hηc : 0 < ηc) :
    θ * c = equivStorageCost ηc θ * equivCap ηc c := by
  rw [equivStorageCost_apply, equivCap_apply]; field_simp [hηc.ne']

/-- Optimal Period-2 charge decision `s*(pDelta, po)` under imperfect efficiencies and
degradation cost. -/
noncomputable def imperfectOptCharge (pDelta po ηc ηd τ c dp : ℝ) : ℝ :=
  if equivPriceSpread pDelta po ηc ηd τ ≤ 0 then 0
  else min (equivCap ηc c) (equivPeakDemand ηc ηd dp)
theorem imperfectOptCharge_def (pDelta po ηc ηd τ c dp : ℝ) :
    imperfectOptCharge pDelta po ηc ηd τ c dp =
      if equivPriceSpread pDelta po ηc ηd τ ≤ 0 then 0
      else min (equivCap ηc c) (equivPeakDemand ηc ηd dp) := by rfl
@[simp, grind =] theorem imperfectOptCharge_apply (pDelta po ηc ηd τ c dp : ℝ) :
    imperfectOptCharge pDelta po ηc ηd τ c dp =
      if equivPriceSpread pDelta po ηc ηd τ ≤ 0 then 0
      else min (equivCap ηc c) (equivPeakDemand ηc ηd dp) := by rfl

/-- Period-2 optimality of `imperfectOptCharge` over `imperfectPeriod2Feasible` for all
`(pp, po)` when `0 < ηc`, `0 < ηd`, `0 ≤ c`, and `0 ≤ dp`. -/
theorem isMinOn_imperfectPeriod2Bill {pp po ηc ηd τ c dp dOff : ℝ} (hηc : 0 < ηc)
    (hηd : 0 < ηd) (hc : 0 ≤ c) (hdp : 0 ≤ dp) :
    imperfectOptCharge (pp - po) po ηc ηd τ c dp ∈ imperfectPeriod2Feasible ηc ηd c dp ∧
      IsMinOn (imperfectPeriod2Bill pp po ηc ηd τ dp dOff)
        (imperfectPeriod2Feasible ηc ηd c dp)
        (imperfectOptCharge (pp - po) po ηc ηd τ c dp) := by
  classical
  rw [imperfectPeriod2Feasible_eq_period2Feasible c dp hηc hηd]
  have hcEq : 0 ≤ equivCap ηc c := div_nonneg hc hηc.le
  have hdpEq : 0 ≤ equivPeakDemand ηc ηd dp := div_nonneg hdp (mul_pos hηc hηd).le
  refine ⟨?_, isMinOn_iff.mpr fun s hs ↦ ?_⟩
  · rw [imperfectOptCharge_apply, mem_period2Feasible]; split_ifs
    · exact ⟨le_rfl, hcEq, hdpEq⟩
    · exact ⟨le_min hcEq hdpEq, min_le_left _ _, min_le_right _ _⟩
  · rw [mem_period2Feasible] at hs
    rw [imperfectPeriod2Bill_eq_sub, imperfectPeriod2Bill_eq_sub, imperfectOptCharge_apply]
    split_ifs with hSpread
    · linarith [mul_nonpos_of_nonpos_of_nonneg hSpread hs.1]
    · exact sub_le_sub_left (mul_le_mul_of_nonneg_left (le_min hs.2.1 hs.2.2)
        (le_of_not_ge hSpread)) _

/-- Canonical Stage-II optimal capacity `imperfectOptCapRV = ηc * c*` via reduction to
equivalent parameters `(equivStorageCost, equivPriceSpread, equivPeakDemand)`. -/
noncomputable def imperfectOptCapRV (θ pDelta po ηc ηd τ : ℝ) {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Dp : Ω → ℝ) : ℝ :=
  ηc * optCapRV (equivStorageCost ηc θ) (equivPriceSpread pDelta po ηc ηd τ) w
    (fun ω ↦ equivPeakDemand ηc ηd (Dp ω))
theorem imperfectOptCapRV_def (θ pDelta po ηc ηd τ : ℝ) {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Dp : Ω → ℝ) :
    imperfectOptCapRV θ pDelta po ηc ηd τ w Dp =
      ηc * optCapRV (equivStorageCost ηc θ) (equivPriceSpread pDelta po ηc ηd τ) w
        (fun ω ↦ equivPeakDemand ηc ηd (Dp ω)) := by rfl
@[simp, grind =] theorem imperfectOptCapRV_apply (θ pDelta po ηc ηd τ : ℝ) {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Dp : Ω → ℝ) :
    imperfectOptCapRV θ pDelta po ηc ηd τ w Dp =
      ηc * optCapRV (equivStorageCost ηc θ) (equivPriceSpread pDelta po ηc ηd τ) w
        (fun ω ↦ equivPeakDemand ηc ηd (Dp ω)) := by rfl

/-- At `c = imperfectOptCapRV`, `imperfectOptCharge` simplifies to
`min (equivCap ηc c) (equivPeakDemand ηc ηd (Dp ω))` in every price regime. -/
theorem imperfectOptCharge_at_imperfectOptCapRV {θ pDelta po ηc ηd τ : ℝ}
    {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) {Dp : Ω → ℝ}
    (hηc : 0 < ηc) (hηd : 0 < ηd) (hθ : 0 < θ) (hDp : ∀ ω, 0 ≤ Dp ω) (ω : Ω) :
    imperfectOptCharge pDelta po ηc ηd τ (imperfectOptCapRV θ pDelta po ηc ηd τ w Dp) (Dp ω) =
      min (equivCap ηc (imperfectOptCapRV θ pDelta po ηc ηd τ w Dp))
        (equivPeakDemand ηc ηd (Dp ω)) := by
  classical
  rw [imperfectOptCharge_apply]; split_ifs with hSpread
  · have hθEq : 0 < equivStorageCost ηc θ := by rw [equivStorageCost_apply]; exact mul_pos hηc hθ
    have hCap0 : optCapRV (equivStorageCost ηc θ) (equivPriceSpread pDelta po ηc ηd τ) w
        (fun ω' ↦ equivPeakDemand ηc ηd (Dp ω')) = 0 :=
      optCapRV_eq_zero_of_le _ _ (hSpread.trans hθEq.le)
    rw [equivCap_apply, imperfectOptCapRV_apply, hCap0, mul_zero, zero_div, equivPeakDemand_apply,
      min_eq_left (div_nonneg (hDp ω) (mul_pos hηc hηd).le)]
  · rfl

/-- Stage-II expected cost objective for imperfect efficiencies and linear degradation cost. -/
noncomputable def imperfectStage2Objective (θ pp po ηc ηd τ : ℝ) {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Dp Do : Ω → ℝ) (c : ℝ) : ℝ :=
  θ * c + ∑ ω, w ω * sInf (imperfectPeriod2Bill pp po ηc ηd τ (Dp ω) (Do ω) ''
    imperfectPeriod2Feasible ηc ηd c (Dp ω))
theorem imperfectStage2Objective_def (θ pp po ηc ηd τ : ℝ) {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Dp Do : Ω → ℝ) (c : ℝ) :
    imperfectStage2Objective θ pp po ηc ηd τ w Dp Do c =
      θ * c + ∑ ω, w ω * sInf (imperfectPeriod2Bill pp po ηc ηd τ (Dp ω) (Do ω) ''
        imperfectPeriod2Feasible ηc ηd c (Dp ω)) := by rfl
@[simp, grind =] theorem imperfectStage2Objective_apply (θ pp po ηc ηd τ : ℝ)
    {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (Dp Do : Ω → ℝ) (c : ℝ) :
    imperfectStage2Objective θ pp po ηc ηd τ w Dp Do c =
      θ * c + ∑ ω, w ω * sInf (imperfectPeriod2Bill pp po ηc ηd τ (Dp ω) (Do ω) ''
        imperfectPeriod2Feasible ηc ηd c (Dp ω)) := by rfl

/-- Stage-II optimality under imperfect efficiency and degradation cost:
`imperfectOptCapRV θ (pp - po) po ηc ηd τ w Dp` minimizes `imperfectStage2Objective` over
`Set.Ici 0`. -/
theorem isMinOn_imperfectStage2Objective_imperfectOptCapRV {θ pp po ηc ηd τ : ℝ}
    {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw : Optimization.IsProbWeights w)
    {Dp : Ω → ℝ} (Do : Ω → ℝ) (hηc : 0 < ηc) (hηd : 0 < ηd) (hθ : 0 < θ)
    (hDp : ∀ ω, 0 ≤ Dp ω) :
    IsMinOn (imperfectStage2Objective θ pp po ηc ηd τ w Dp Do) (Set.Ici 0)
      (imperfectOptCapRV θ (pp - po) po ηc ηd τ w Dp) := by
  classical
  have hsInfEq : ∀ c ∈ Set.Ici (0 : ℝ), ∀ ω : Ω,
      sInf (imperfectPeriod2Bill pp po ηc ηd τ (Dp ω) (Do ω) ''
        imperfectPeriod2Feasible ηc ηd c (Dp ω)) =
        imperfectPeriod2Bill pp po ηc ηd τ (Dp ω) (Do ω)
          (imperfectOptCharge (pp - po) po ηc ηd τ c (Dp ω)) := fun c hc ω ↦ by
    obtain ⟨hMem, hMin⟩ := isMinOn_imperfectPeriod2Bill (pp := pp) (po := po) (τ := τ)
      (dOff := Do ω) hηc hηd hc (hDp ω)
    exact IsLeast.csInf_eq ⟨Set.mem_image_of_mem _ hMem, by rintro _ ⟨s, hs, rfl⟩; exact hMin hs⟩
  have hθEq : 0 < equivStorageCost ηc θ := by rw [equivStorageCost_apply]; exact mul_pos hηc hθ
  have hDpEq : ∀ ω, 0 ≤ equivPeakDemand ηc ηd (Dp ω) := fun ω ↦ by
    rw [equivPeakDemand_apply]; exact div_nonneg (hDp ω) (mul_pos hηc hηd).le
  have hStarNonneg : 0 ≤ imperfectOptCapRV θ (pp - po) po ηc ηd τ w Dp := by
    rw [imperfectOptCapRV_apply]; exact mul_nonneg hηc.le (optCapRV_nonneg _ _ hw hDpEq)
  have hRewrite : ∀ x ∈ Set.Ici (0 : ℝ), imperfectStage2Objective θ pp po ηc ηd τ w Dp Do x =
      θ * x + ∑ ω, w ω * imperfectPeriod2Bill pp po ηc ηd τ (Dp ω) (Do ω)
        (imperfectOptCharge (pp - po) po ηc ηd τ x (Dp ω)) := fun x hx ↦ by
    rw [imperfectStage2Objective_apply]
    exact congrArg (θ * x + ·)
      (Finset.sum_congr rfl fun ω _ ↦ congrArg (w ω * ·) (hsInfEq x hx ω))
  rw [isMinOn_iff]; intro c hc
  rw [hRewrite _ hStarNonneg, hRewrite c hc]
  by_cases hSpread : equivPriceSpread (pp - po) po ηc ηd τ ≤ 0
  · have hCap0 : imperfectOptCapRV θ (pp - po) po ηc ηd τ w Dp = 0 := by
      rw [imperfectOptCapRV_apply, optCapRV_eq_zero_of_le _ _ (hSpread.trans hθEq.le), mul_zero]
    have hCh0 : ∀ x : ℝ, ∀ ω : Ω, imperfectOptCharge (pp - po) po ηc ηd τ x (Dp ω) = 0 :=
      fun x ω ↦ by rw [imperfectOptCharge_apply, ite_eq_left_iff.mpr (absurd hSpread ·)]
    simp only [hCap0, mul_zero, zero_add, hCh0]; linarith [mul_nonneg hθ.le hc]
  · have hObjRed : ∀ x : ℝ,
        θ * x + ∑ ω, w ω * imperfectPeriod2Bill pp po ηc ηd τ (Dp ω) (Do ω)
          (imperfectOptCharge (pp - po) po ηc ηd τ x (Dp ω)) =
        (∑ ω, w ω * (pp * Dp ω + po * Do ω)) +
          rvStage2ReducedCost (equivStorageCost ηc θ) (equivPriceSpread (pp - po) po ηc ηd τ) w
            (fun ω ↦ equivPeakDemand ηc ηd (Dp ω)) (equivCap ηc x) := fun x ↦ by
      rw [rvStage2ReducedCost_apply, mul_equivCap_eq θ x hηc]
      have hSplit : ∑ ω : Ω, w ω * imperfectPeriod2Bill pp po ηc ηd τ (Dp ω) (Do ω)
            (imperfectOptCharge (pp - po) po ηc ηd τ x (Dp ω)) =
          (∑ ω : Ω, w ω * (pp * Dp ω + po * Do ω)) - equivPriceSpread (pp - po) po ηc ηd τ *
            ∑ ω : Ω, w ω * min (equivCap ηc x) (equivPeakDemand ηc ηd (Dp ω)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [imperfectOptCharge_apply, ite_eq_right_iff.mpr (absurd · hSpread),
          imperfectPeriod2Bill_eq_sub]; ring
      rw [hSplit]; ring
    have hEqCapStar : equivCap ηc (imperfectOptCapRV θ (pp - po) po ηc ηd τ w Dp) =
        optCapRV (equivStorageCost ηc θ) (equivPriceSpread (pp - po) po ηc ηd τ) w
          (fun ω ↦ equivPeakDemand ηc ηd (Dp ω)) := by
      rw [equivCap_apply, imperfectOptCapRV_apply]; field_simp [hηc.ne']
    rw [hObjRed, hObjRed, hEqCapStar]
    linarith [isMinOn_iff.mp (isMinOn_rvStage2ReducedCost_optCapRV (equivStorageCost ηc θ)
      (equivPriceSpread (pp - po) po ηc ηd τ) hw hθEq hDpEq)
      (equivCap ηc c) (div_nonneg hc hηc.le)]

/-- Fixed-`po` Stage-I threshold finset `P_k^†` for `pDelta` under `(ηc, ηd, τ)`. -/
noncomputable def imperfectThresholdFinset (θ po ηc ηd τ : ℝ) {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Dp : Ω → ℝ) : Finset ℝ :=
  insert (imperfectShiftOffset po ηc ηd τ)
    (Finset.univ.image (fun m : Fin (sortedCard w (fun ω ↦ equivPeakDemand ηc ηd (Dp ω))) ↦
      (θ / ηd) / tailProb (sortedPeakProb w (fun ω ↦ equivPeakDemand ηc ηd (Dp ω))) m.val +
        imperfectShiftOffset po ηc ηd τ))
theorem imperfectThresholdFinset_def (θ po ηc ηd τ : ℝ) {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (Dp : Ω → ℝ) :
    imperfectThresholdFinset θ po ηc ηd τ w Dp =
      insert (imperfectShiftOffset po ηc ηd τ)
        (Finset.univ.image (fun m : Fin (sortedCard w (fun ω ↦ equivPeakDemand ηc ηd (Dp ω))) ↦
          (θ / ηd) / tailProb (sortedPeakProb w (fun ω ↦ equivPeakDemand ηc ηd (Dp ω))) m.val +
            imperfectShiftOffset po ηc ηd τ)) := by rfl
@[simp, grind =] theorem imperfectThresholdFinset_apply (θ po ηc ηd τ : ℝ)
    {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (Dp : Ω → ℝ) :
    imperfectThresholdFinset θ po ηc ηd τ w Dp =
      insert (imperfectShiftOffset po ηc ηd τ)
        (Finset.univ.image (fun m : Fin (sortedCard w (fun ω ↦ equivPeakDemand ηc ηd (Dp ω))) ↦
          (θ / ηd) / tailProb (sortedPeakProb w (fun ω ↦ equivPeakDemand ηc ηd (Dp ω))) m.val +
            imperfectShiftOffset po ηc ηd τ)) := by rfl

private lemma equivPriceSpread_eq_mul_sub (pDelta po ηc ηd τ : ℝ)
    (hηc : ηc ≠ 0) (hηd : ηd ≠ 0) :
    equivPriceSpread pDelta po ηc ηd τ =
      (ηc * ηd) * (pDelta - imperfectShiftOffset po ηc ηd τ) := by
  rw [equivPriceSpread_apply, imperfectShiftOffset_apply]; field_simp; ring

private lemma equivPriceSpread_le_zero_iff {pDelta po ηc ηd τ : ℝ} (hηc : 0 < ηc) (hηd : 0 < ηd) :
    equivPriceSpread pDelta po ηc ηd τ ≤ 0 ↔ pDelta ≤ imperfectShiftOffset po ηc ηd τ := by
  rw [equivPriceSpread_eq_mul_sub pDelta po ηc ηd τ hηc.ne' hηd.ne']
  have hηcd : 0 < ηc * ηd := mul_pos hηc hηd
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hηcd.le (sub_nonpos.mpr h)⟩

/-- Exact correspondence between `thresholdFinsetRV` on equivalent parameters and
`imperfectThresholdFinset` at fixed `po`. -/
theorem equivPriceSpread_mem_thresholdFinsetRV_iff {θ pDelta po ηc ηd τ : ℝ}
    {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (Dp : Ω → ℝ) (hηc : 0 < ηc) (hηd : 0 < ηd) :
    equivPriceSpread pDelta po ηc ηd τ ∈
        thresholdFinsetRV (equivStorageCost ηc θ) w (fun ω ↦ equivPeakDemand ηc ηd (Dp ω)) ↔
      pDelta ∈ imperfectThresholdFinset θ po ηc ηd τ w Dp := by
  classical
  have hηcd : ηc * ηd ≠ 0 := (mul_pos hηc hηd).ne'
  have h0 : equivPriceSpread pDelta po ηc ηd τ = 0 ↔
      pDelta = imperfectShiftOffset po ηc ηd τ := by
    rw [equivPriceSpread_eq_mul_sub pDelta po ηc ηd τ hηc.ne' hηd.ne', mul_eq_zero,
      or_iff_right hηcd, sub_eq_zero]
  have hm : ∀ m : Fin (sortedCard w (fun ω ↦ equivPeakDemand ηc ηd (Dp ω))),
      discreteThreshold (equivStorageCost ηc θ)
          (sortedPeakProb w (fun ω ↦ equivPeakDemand ηc ηd (Dp ω))) m =
        equivPriceSpread pDelta po ηc ηd τ ↔
      (θ / ηd) / tailProb (sortedPeakProb w (fun ω ↦ equivPeakDemand ηc ηd (Dp ω))) m.val +
          imperfectShiftOffset po ηc ηd τ = pDelta := fun m ↦ by
    rw [discreteThreshold_apply, equivStorageCost_apply,
      equivPriceSpread_eq_mul_sub pDelta po ηc ηd τ hηc.ne' hηd.ne']
    by_cases hT : tailProb (sortedPeakProb w (fun ω ↦ equivPeakDemand ηc ηd (Dp ω))) m.val = 0
    · rw [hT, div_zero, div_zero, zero_add]
      exact ⟨fun h ↦ (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hηcd)).symm,
        fun h ↦ by rw [← h, sub_self, mul_zero]⟩
    · have hScale : (ηc * θ) /
          tailProb (sortedPeakProb w (fun ω ↦ equivPeakDemand ηc ηd (Dp ω))) m.val =
          (ηc * ηd) * ((θ / ηd) /
            tailProb (sortedPeakProb w (fun ω ↦ equivPeakDemand ηc ηd (Dp ω))) m.val) := by
        rw [div_div, mul_div_assoc', mul_right_comm ηc ηd θ, mul_comm ηd _,
          mul_div_mul_right _ _ hηd.ne']
      rw [hScale, mul_right_inj' hηcd]; constructor <;> intro h <;> linarith
  rw [thresholdFinsetRV_apply, discreteThresholdFinset_apply, imperfectThresholdFinset_apply]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  exact or_congr h0 (exists_congr hm)

/-- Union of fixed-`po` Stage-I threshold finsets across all user types `k : K`. -/
noncomputable def imperfectAllThresholds {K Ω : Type*} [Fintype K] [Fintype Ω]
    (θ : K → ℝ) (po : ℝ) (ηc ηd τ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ) : Finset ℝ :=
  Finset.univ.biUnion fun k ↦ imperfectThresholdFinset (θ k) po (ηc k) (ηd k) (τ k) w (Dp k)
theorem imperfectAllThresholds_def {K Ω : Type*} [Fintype K] [Fintype Ω]
    (θ : K → ℝ) (po : ℝ) (ηc ηd τ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ) :
    imperfectAllThresholds θ po ηc ηd τ w Dp =
      Finset.univ.biUnion fun k ↦
        imperfectThresholdFinset (θ k) po (ηc k) (ηd k) (τ k) w (Dp k) := by rfl
@[simp, grind =] theorem imperfectAllThresholds_apply {K Ω : Type*} [Fintype K] [Fintype Ω]
    (θ : K → ℝ) (po : ℝ) (ηc ηd τ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ) :
    imperfectAllThresholds θ po ηc ηd τ w Dp =
      Finset.univ.biUnion fun k ↦
        imperfectThresholdFinset (θ k) po (ηc k) (ηd k) (τ k) w (Dp k) := by rfl

/-- Cardinality bound `(imperfectAllThresholds θ po ηc ηd τ w Dp).card ≤ |K| * (|Ω| + 1)`. -/
theorem card_imperfectAllThresholds_le {K Ω : Type*} [Fintype K] [Fintype Ω]
    (θ : K → ℝ) (po : ℝ) (ηc ηd τ : K → ℝ) (w : Ω → ℝ) (Dp : K → Ω → ℝ) :
    (imperfectAllThresholds θ po ηc ηd τ w Dp).card ≤ Fintype.card K * (Fintype.card Ω + 1) := by
  classical
  rw [imperfectAllThresholds_apply]
  refine Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (g := fun _ ↦ Fintype.card Ω + 1) fun k _ ↦ ?_).trans_eq (by simp))
  rw [imperfectThresholdFinset_apply]
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    (Finset.card_image_le.trans (by
      simpa using sortedCard_le w (fun ω ↦ equivPeakDemand (ηc k) (ηd k) (Dp k ω)))) 1)

/-- Step-wise constancy of `imperfectOptCapRV` at fixed `po` when `Set.Ico p₁ p₂` avoids
`imperfectThresholdFinset`. -/
theorem imperfectOptCapRV_eq_of_disjoint_Ico {θ po ηc ηd τ p₁ p₂ : ℝ}
    {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (Dp : Ω → ℝ)
    (hw : Optimization.IsProbWeights w) (hηc : 0 < ηc) (hηd : 0 < ηd) (hθ : 0 < θ)
    (hp : p₁ ≤ p₂) (hDisj : ∀ t ∈ imperfectThresholdFinset θ po ηc ηd τ w Dp, t ∉ Set.Ico p₁ p₂) :
    imperfectOptCapRV θ p₁ po ηc ηd τ w Dp = imperfectOptCapRV θ p₂ po ηc ηd τ w Dp := by
  have hSpreadLe : equivPriceSpread p₁ po ηc ηd τ ≤ equivPriceSpread p₂ po ηc ηd τ := by
    rw [equivPriceSpread_apply, equivPriceSpread_apply]
    nlinarith [mul_le_mul_of_nonneg_right hp (mul_nonneg hηd.le hηc.le)]
  have hθEq : 0 < equivStorageCost ηc θ := by rw [equivStorageCost_apply]; exact mul_pos hηc hθ
  rw [imperfectOptCapRV_apply, imperfectOptCapRV_apply]; congr 1
  refine optCapRV_eq_of_disjoint_Ico_loc (fun ω ↦ equivPeakDemand ηc ηd (Dp ω)) hw hθEq
    hSpreadLe fun q hq ⟨hqLo, hqHi⟩ ↦ ?_
  let p : ℝ := q / (ηc * ηd) + imperfectShiftOffset po ηc ηd τ
  have hpEq : equivPriceSpread p po ηc ηd τ = q := by
    rw [equivPriceSpread_eq_mul_sub p po ηc ηd τ hηc.ne' hηd.ne']
    dsimp [p]; field_simp [hηc.ne', hηd.ne']; ring
  have hpMem : p ∈ imperfectThresholdFinset θ po ηc ηd τ w Dp :=
    (equivPriceSpread_mem_thresholdFinsetRV_iff w Dp hηc hηd).mp
      (hpEq ▸ Finset.mem_of_mem_erase hq)
  rw [equivPriceSpread_eq_mul_sub p₁ po ηc ηd τ hηc.ne' hηd.ne', ← hpEq,
    equivPriceSpread_eq_mul_sub p po ηc ηd τ hηc.ne' hηd.ne'] at hqLo
  rw [equivPriceSpread_eq_mul_sub p₂ po ηc ηd τ hηc.ne' hηd.ne', ← hpEq,
    equivPriceSpread_eq_mul_sub p po ηc ηd τ hηc.ne' hηd.ne'] at hqHi
  have hηcdPos : 0 < ηc * ηd := mul_pos hηc hηd
  exact hDisj p hpMem ⟨by linarith [le_of_mul_le_mul_left hqLo hηcdPos],
    by linarith [lt_of_mul_lt_mul_left hqHi hηcdPos.le]⟩

/-- Stage-I expected social cost at `(pDelta, po)` under imperfect efficiencies and linear
degradation cost. -/
noncomputable def imperfectStage1SocialCost {K Ω : Type*} [Fintype K] [Fintype Ω]
    (α β γ Hp Ho : ℝ) (θ : K → ℝ) (po : ℝ) (ηc ηd τ : K → ℝ) (w : Ω → ℝ)
    (Dp Do : K → Ω → ℝ) (pDelta : ℝ) : ℝ :=
  let c k := imperfectOptCapRV (θ k) pDelta po (ηc k) (ηd k) (τ k) w (Dp k)
  let s k ω := imperfectOptCharge pDelta po (ηc k) (ηd k) (τ k) (c k) (Dp k ω)
  (∑ k, θ k * c k) + (∑ k, ∑ ω, w ω * (τ k * (1 + ηd k * ηc k) * s k ω)) +
    ∑ ω, w ω * (periodSupplyCost α β γ Hp (∑ k, (Dp k ω - ηd k * ηc k * s k ω)) +
      periodSupplyCost α β γ Ho (∑ k, (Do k ω + s k ω)))
theorem imperfectStage1SocialCost_def {K Ω : Type*} [Fintype K] [Fintype Ω]
    (α β γ Hp Ho : ℝ) (θ : K → ℝ) (po : ℝ) (ηc ηd τ : K → ℝ) (w : Ω → ℝ)
    (Dp Do : K → Ω → ℝ) (pDelta : ℝ) :
    imperfectStage1SocialCost α β γ Hp Ho θ po ηc ηd τ w Dp Do pDelta =
      let c k := imperfectOptCapRV (θ k) pDelta po (ηc k) (ηd k) (τ k) w (Dp k)
      let s k ω := imperfectOptCharge pDelta po (ηc k) (ηd k) (τ k) (c k) (Dp k ω)
      (∑ k, θ k * c k) + (∑ k, ∑ ω, w ω * (τ k * (1 + ηd k * ηc k) * s k ω)) +
        ∑ ω, w ω * (periodSupplyCost α β γ Hp (∑ k, (Dp k ω - ηd k * ηc k * s k ω)) +
          periodSupplyCost α β γ Ho (∑ k, (Do k ω + s k ω))) := by rfl
@[simp, grind =] theorem imperfectStage1SocialCost_apply {K Ω : Type*} [Fintype K] [Fintype Ω]
    (α β γ Hp Ho : ℝ) (θ : K → ℝ) (po : ℝ) (ηc ηd τ : K → ℝ) (w : Ω → ℝ)
    (Dp Do : K → Ω → ℝ) (pDelta : ℝ) :
    imperfectStage1SocialCost α β γ Hp Ho θ po ηc ηd τ w Dp Do pDelta =
      (∑ k, θ k * imperfectOptCapRV (θ k) pDelta po (ηc k) (ηd k) (τ k) w (Dp k)) +
        (∑ k, ∑ ω, w ω * (τ k * (1 + ηd k * ηc k) *
          imperfectOptCharge pDelta po (ηc k) (ηd k) (τ k)
            (imperfectOptCapRV (θ k) pDelta po (ηc k) (ηd k) (τ k) w (Dp k)) (Dp k ω))) +
        ∑ ω, w ω * (periodSupplyCost α β γ Hp (∑ k, (Dp k ω - ηd k * ηc k *
          imperfectOptCharge pDelta po (ηc k) (ηd k) (τ k)
            (imperfectOptCapRV (θ k) pDelta po (ηc k) (ηd k) (τ k) w (Dp k)) (Dp k ω))) +
          periodSupplyCost α β γ Ho (∑ k, (Do k ω +
            imperfectOptCharge pDelta po (ηc k) (ηd k) (τ k)
              (imperfectOptCapRV (θ k) pDelta po (ηc k) (ηd k) (τ k) w (Dp k)) (Dp k ω)))) := by
  rfl

/-- Stage-I step-wise constancy in `pDelta` at fixed `po`: when `p₁ ≤ p₂` and `Set.Ico p₁ p₂`
avoids `imperfectAllThresholds θ po ηc ηd τ w Dp`, `imperfectStage1SocialCost` agrees at
`p₁` and `p₂`. -/
theorem imperfectStage1SocialCost_eq_of_disjoint_Ico {K Ω : Type*} [Fintype K] [Fintype Ω]
    (α β γ Hp Ho : ℝ) {θ : K → ℝ} (po : ℝ) {ηc ηd : K → ℝ} (τ : K → ℝ) {w : Ω → ℝ}
    (Dp Do : K → Ω → ℝ) {p₁ p₂ : ℝ} (hw : Optimization.IsProbWeights w)
    (hηc : ∀ k, 0 < ηc k) (hηd : ∀ k, 0 < ηd k) (hθ : ∀ k, 0 < θ k) (hp : p₁ ≤ p₂)
    (hDisj : ∀ t ∈ imperfectAllThresholds θ po ηc ηd τ w Dp, t ∉ Set.Ico p₁ p₂) :
    imperfectStage1SocialCost α β γ Hp Ho θ po ηc ηd τ w Dp Do p₁ =
      imperfectStage1SocialCost α β γ Hp Ho θ po ηc ηd τ w Dp Do p₂ := by
  classical
  have hCap : ∀ k, imperfectOptCapRV (θ k) p₁ po (ηc k) (ηd k) (τ k) w (Dp k) =
      imperfectOptCapRV (θ k) p₂ po (ηc k) (ηd k) (τ k) w (Dp k) := fun k ↦
    imperfectOptCapRV_eq_of_disjoint_Ico (Dp k) hw (hηc k) (hηd k) (hθ k) hp fun t ht ↦
      hDisj t (by
        rw [imperfectAllThresholds_apply]
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ht⟩)
  have hCharge : ∀ k c ω, imperfectOptCharge p₁ po (ηc k) (ηd k) (τ k) c (Dp k ω) =
      imperfectOptCharge p₂ po (ηc k) (ηd k) (τ k) c (Dp k ω) := fun k c ω ↦ by
    have hMemA : imperfectShiftOffset po (ηc k) (ηd k) (τ k) ∈
        imperfectAllThresholds θ po ηc ηd τ w Dp := by
      rw [imperfectAllThresholds_apply]
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, by
        rw [imperfectThresholdFinset_apply]; exact Finset.mem_insert_self _ _⟩
    have hLeIff : equivPriceSpread p₁ po (ηc k) (ηd k) (τ k) ≤ 0 ↔
        equivPriceSpread p₂ po (ηc k) (ηd k) (τ k) ≤ 0 := by
      rw [equivPriceSpread_le_zero_iff (hηc k) (hηd k),
        equivPriceSpread_le_zero_iff (hηc k) (hηd k)]
      exact ⟨fun h1 ↦ by_contra fun h2 ↦ hDisj _ hMemA ⟨h1, lt_of_not_ge h2⟩, (hp.trans ·)⟩
    simp only [imperfectOptCharge_apply, hLeIff]
  simp only [imperfectStage1SocialCost_apply, hCap, hCharge]

end ImperfectStorage

end Papers.arxiv_2112_06358
