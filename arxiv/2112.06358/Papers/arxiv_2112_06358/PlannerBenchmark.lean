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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Social-Optimum Planner Benchmark (`SO`)

This module formalizes the centralized social-planner storage investment and operational dispatch
benchmark (`Benchmark SO`) from Section VI-A and Appendix D.1 of Dongwei Zhao, Hao Wang,
Jianwei Huang, and Xiaojun Lin, *"Time-of-use Pricing for Energy Storage Investment"*
(`arXiv:2112.06358v3`), under standard Lean axioms:

1. **Period-2 operational problem and closed-form clamped dispatch**:
   `soPeriod2Feasible`, `soPeriod2Cost`, and `soPeriod2Value`, together with the box-sum image
   characterization `image_sum_soPeriod2Feasible`, the unconstrained and clamped aggregate load
   shifts `unconstrainedShift` and `clampedShift`, exact quadratic completion of the square around
   `unconstrainedShift`, closed-form Period-2 value `soPeriod2Value_eq_clamped` and attainment
   `exists_isMinOn_soPeriod2Cost`, the flattened aggregate supply cost formula
   `soPeriod2Value_eq_flattened_of_le`, nonnegativity `soPeriod2Value_nonneg`, antitonicity in
   aggregate effective capacity `soPeriod2Value_antitone_sum_min`, and demand-cap invariance
   `soPeriod2Value_min_cap_eq`.
2. **Period-1 social-planner investment problem and global attainment**:
   `soFeasible`, `soObjective`, and optimal social cost `scSO`, proving global attainment
   `exists_isMinOn_soObjective` on the unbounded orthant `soFeasible I` via reduction to a compact
   scenario-wise peak-demand box, along with `scSO_eq_of_isMinOn`, `scSO_le_soObjective`,
   `scSO_le_of_feasible_dispatch`, and `scSO_nonneg`.

## Main declarations

* `soPeriod2Feasible`, `soPeriod2Cost`, `soPeriod2Value`, `image_sum_soPeriod2Feasible`:
  Period-2 centralized operational problem and aggregate shift interval reduction.
* `unconstrainedShift`, `clampedShift`, `unconstrainedShift_le_dap`,
  `periodSupplyCost_sub_add_eq_unconstrainedShift_sq`, `periodSupplyCost_at_unconstrainedShift`,
  `exists_isMinOn_soPeriod2Cost`, `soPeriod2Value_eq_clamped`, `flattened_le_soPeriod2Value`,
  `soPeriod2Value_eq_flattened_of_le`, `soPeriod2Value_eq_flattened_of_dp_le`,
  `soPeriod2Value_nonneg`, `soPeriod2Value_antitone_sum_min`, `soPeriod2Value_min_cap_eq`:
  closed-form Period-2 value, flattened regime, and monotonicity properties.
* `soFeasible`, `soObjective`, `scSO`, `scSO_eq_of_isMinOn`, `exists_isMinOn_soObjective`,
  `scSO_le_soObjective`, `scSO_le_of_feasible_dispatch`, `scSO_nonneg`,
  `scSO_eq_flattened_of_theta_eq_zero`: Period-1 planner investment problem, global minimizer
  existence, social-cost bounds, and zero-storage-cost flattened limit.

## Source correspondence

* Section VI-A, Problem Benchmark SO, Period-2 (Eqs. (15)–(17)) in
  `Appendix.tex`: `soPeriod2Feasible`, `soPeriod2Cost`,
  `soPeriod2Value`, `exists_isMinOn_soPeriod2Cost`, `soPeriod2Value_eq_clamped`.
* Appendix D.1, Eq. (18) in `Appendix.tex`:
  `unconstrainedShift`, `periodSupplyCost_at_unconstrainedShift`, `flattened_le_soPeriod2Value`,
  `soPeriod2Value_eq_flattened_of_le`, `unconstrainedShift_le_dap`,
  `scSO_eq_flattened_of_theta_eq_zero`.
* Section VI-A, Problem Benchmark SO, Period-1 (Eqs. (12)–(14)) in
  `Appendix.tex`: `soFeasible`, `soObjective`, `scSO`,
  `exists_isMinOn_soObjective`, `scSO_le_soObjective`, `scSO_le_of_feasible_dispatch`,
  `scSO_nonneg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_06358

/-! ### 1. Period-2 centralized operational problem and closed-form clamped solution -/

section Period2

/-- Feasible Period-2 centralized dispatch set `{s | ∀ i, 0 ≤ s i ∧ s i ≤ c i ∧ s i ≤ Dp i}`
under user storage capacities `c` and realized peak demands `Dp`. -/
def soPeriod2Feasible {I : Type*} (c Dp : I → ℝ) : Set (I → ℝ) :=
  {s | ∀ i, 0 ≤ s i ∧ s i ≤ c i ∧ s i ≤ Dp i}

/-- Unfolding lemma for `soPeriod2Feasible`. -/
theorem soPeriod2Feasible_def {I : Type*} (c Dp : I → ℝ) :
    soPeriod2Feasible c Dp = {s | ∀ i, 0 ≤ s i ∧ s i ≤ c i ∧ s i ≤ Dp i} := by rfl

/-- Membership characterization for `soPeriod2Feasible`. -/
@[simp, grind =]
theorem mem_soPeriod2Feasible {I : Type*} {c Dp s : I → ℝ} :
    s ∈ soPeriod2Feasible c Dp ↔ ∀ i, 0 ≤ s i ∧ s i ≤ c i ∧ s i ≤ Dp i := by rfl

/-- Zero dispatch is feasible whenever capacities `c` and peak demands `Dp` are nonnegative. -/
theorem zero_mem_soPeriod2Feasible {I : Type*} {c Dp : I → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hDp : ∀ i, 0 ≤ Dp i) :
    (0 : I → ℝ) ∈ soPeriod2Feasible c Dp := by
  rw [mem_soPeriod2Feasible]
  intro i
  exact ⟨le_rfl, hc i, hDp i⟩

/-- Period-2 total generation supply cost across peak duration `Hp` and off-peak duration `Ho`
under user demands `(Dp, Do)` and storage charge/discharge profile `s`. -/
noncomputable def soPeriod2Cost (α β γ Hp Ho : ℝ) {I : Type*} [Fintype I]
    (Dp Do s : I → ℝ) : ℝ :=
  periodSupplyCost α β γ Hp (∑ i, (Dp i - s i)) +
    periodSupplyCost α β γ Ho (∑ i, (Do i + s i))

/-- Unfolding lemma for `soPeriod2Cost`. -/
theorem soPeriod2Cost_def (α β γ Hp Ho : ℝ) {I : Type*} [Fintype I] (Dp Do : I → ℝ) :
    soPeriod2Cost α β γ Hp Ho Dp Do = fun s ↦
      periodSupplyCost α β γ Hp (∑ i, (Dp i - s i)) +
        periodSupplyCost α β γ Ho (∑ i, (Do i + s i)) := by rfl

/-- Pointwise evaluation of `soPeriod2Cost`. -/
@[simp, grind =]
theorem soPeriod2Cost_apply (α β γ Hp Ho : ℝ) {I : Type*} [Fintype I] (Dp Do s : I → ℝ) :
    soPeriod2Cost α β γ Hp Ho Dp Do s =
      periodSupplyCost α β γ Hp (∑ i, (Dp i - s i)) +
        periodSupplyCost α β γ Ho (∑ i, (Do i + s i)) := by rfl

/-- `soPeriod2Cost` depends on the dispatch vector `s` only through its aggregate shift
`∑ i, s i`. -/
theorem soPeriod2Cost_eq_aggregate (α β γ Hp Ho : ℝ) {I : Type*} [Fintype I]
    (Dp Do s : I → ℝ) :
    soPeriod2Cost α β γ Hp Ho Dp Do s =
      periodSupplyCost α β γ Hp ((∑ i, Dp i) - ∑ i, s i) +
        periodSupplyCost α β γ Ho ((∑ i, Do i) + ∑ i, s i) := by
  rw [soPeriod2Cost_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Optimal Period-2 operational generation cost
`sInf (soPeriod2Cost ... '' soPeriod2Feasible c Dp)` for capacity `c` and demands `(Dp, Do)`. -/
noncomputable def soPeriod2Value (α β γ Hp Ho : ℝ) {I : Type*} [Fintype I]
    (Dp Do c : I → ℝ) : ℝ :=
  sInf (soPeriod2Cost α β γ Hp Ho Dp Do '' soPeriod2Feasible c Dp)

/-- Unfolding lemma for `soPeriod2Value`. -/
theorem soPeriod2Value_def (α β γ Hp Ho : ℝ) {I : Type*} [Fintype I] (Dp Do c : I → ℝ) :
    soPeriod2Value α β γ Hp Ho Dp Do c =
      sInf (soPeriod2Cost α β γ Hp Ho Dp Do '' soPeriod2Feasible c Dp) := by rfl

/-- Pointwise evaluation of `soPeriod2Value`. -/
@[simp, grind =]
theorem soPeriod2Value_apply (α β γ Hp Ho : ℝ) {I : Type*} [Fintype I] (Dp Do c : I → ℝ) :
    soPeriod2Value α β γ Hp Ho Dp Do c =
      sInf (soPeriod2Cost α β γ Hp Ho Dp Do '' soPeriod2Feasible c Dp) := by rfl

/-- The image of `soPeriod2Feasible c Dp` under the coordinate sum `s ↦ ∑ i, s i` equals the
closed interval `[0, ∑ i, min (c i) (Dp i)]` whenever `c` and `Dp` are nonnegative. -/
theorem image_sum_soPeriod2Feasible {I : Type*} [Fintype I] {c Dp : I → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hDp : ∀ i, 0 ≤ Dp i) :
    (fun s : I → ℝ ↦ ∑ i, s i) '' soPeriod2Feasible c Dp =
      Set.Icc 0 (∑ i, min (c i) (Dp i)) := by
  ext S
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [mem_soPeriod2Feasible] at hs
    exact ⟨Finset.sum_nonneg fun i _ ↦ (hs i).1,
      Finset.sum_le_sum fun i _ ↦ le_min (hs i).2.1 (hs i).2.2⟩
  · intro hS
    set U : ℝ := ∑ i, min (c i) (Dp i)
    have hMinNonneg : ∀ i, 0 ≤ min (c i) (Dp i) := fun i ↦ le_min (hc i) (hDp i)
    have hUNonneg : 0 ≤ U := Finset.sum_nonneg fun i _ ↦ hMinNonneg i
    by_cases hU : U = 0
    · have hS0 : S = 0 := le_antisymm (hS.2.trans_eq hU) hS.1
      refine ⟨0, zero_mem_soPeriod2Feasible hc hDp, ?_⟩
      simp [hS0]
    · have hUPos : 0 < U := lt_of_le_of_ne hUNonneg (Ne.symm hU)
      have hDivNonneg : 0 ≤ S / U := div_nonneg hS.1 hUNonneg
      have hDivLeOne : S / U ≤ 1 := (div_le_one hUPos).mpr hS.2
      refine ⟨fun i ↦ (S / U) * min (c i) (Dp i), ?_, ?_⟩
      · rw [mem_soPeriod2Feasible]
        intro i
        have hLeMin : (S / U) * min (c i) (Dp i) ≤ min (c i) (Dp i) :=
          mul_le_of_le_one_left (hMinNonneg i) hDivLeOne
        exact ⟨mul_nonneg hDivNonneg (hMinNonneg i),
          hLeMin.trans (min_le_left _ _), hLeMin.trans (min_le_right _ _)⟩
      · dsimp only
        rw [← Finset.mul_sum]
        exact div_mul_cancel₀ S hU

/-- Unconstrained aggregate load shift `(Ho * Dap - Hp * Dao) / (Hp + Ho)` equalizing average
hourly load across peak duration `Hp` and off-peak duration `Ho`. -/
noncomputable def unconstrainedShift (Hp Ho Dap Dao : ℝ) : ℝ :=
  (Ho * Dap - Hp * Dao) / (Hp + Ho)

/-- Unfolding lemma for `unconstrainedShift`. -/
theorem unconstrainedShift_def (Hp Ho Dap Dao : ℝ) :
    unconstrainedShift Hp Ho Dap Dao = (Ho * Dap - Hp * Dao) / (Hp + Ho) := by rfl

/-- Pointwise evaluation of `unconstrainedShift`. -/
@[simp, grind =]
theorem unconstrainedShift_apply (Hp Ho Dap Dao : ℝ) :
    unconstrainedShift Hp Ho Dap Dao = (Ho * Dap - Hp * Dao) / (Hp + Ho) := by rfl

/-- For positive period durations `Hp, Ho` and nonnegative aggregate demands `Dap, Dao`, the
unconstrained shift never exceeds aggregate peak demand `Dap`. -/
theorem unconstrainedShift_le_dap {Hp Ho Dap Dao : ℝ}
    (hHp : 0 < Hp) (hHo : 0 < Ho) (hDap : 0 ≤ Dap) (hDao : 0 ≤ Dao) :
    unconstrainedShift Hp Ho Dap Dao ≤ Dap := by
  rw [unconstrainedShift_apply, div_le_iff₀ (add_pos hHp hHo)]
  have hNonneg : 0 ≤ Hp * Dap + Hp * Dao := by positivity
  linarith

/-- Aggregate load shift `max 0 (min U (unconstrainedShift Hp Ho Dap Dao))` clamped to `[0, U]`.
-/
noncomputable def clampedShift (Hp Ho Dap Dao U : ℝ) : ℝ :=
  max 0 (min U (unconstrainedShift Hp Ho Dap Dao))

/-- Unfolding lemma for `clampedShift`. -/
theorem clampedShift_def (Hp Ho Dap Dao U : ℝ) :
    clampedShift Hp Ho Dap Dao U = max 0 (min U (unconstrainedShift Hp Ho Dap Dao)) := by rfl

/-- Pointwise evaluation of `clampedShift`. -/
@[simp, grind =]
theorem clampedShift_apply (Hp Ho Dap Dao U : ℝ) :
    clampedShift Hp Ho Dap Dao U = max 0 (min U (unconstrainedShift Hp Ho Dap Dao)) := by rfl

/-- Whenever `0 ≤ U`, `clampedShift Hp Ho Dap Dao U` lies in `Set.Icc 0 U`. -/
theorem clampedShift_mem_Icc (Hp Ho Dap Dao : ℝ) {U : ℝ} (hU : 0 ≤ U) :
    clampedShift Hp Ho Dap Dao U ∈ Set.Icc 0 U := by
  rw [clampedShift_apply]
  exact ⟨le_max_left _ _, max_le hU (min_le_left _ _)⟩

/-- Quadratic completion of the square for two-period supply cost around `unconstrainedShift`. -/
theorem periodSupplyCost_sub_add_eq_unconstrainedShift_sq {α β γ Hp Ho Dap Dao S : ℝ}
    (hHp : 0 < Hp) (hHo : 0 < Ho) :
    periodSupplyCost α β γ Hp (Dap - S) + periodSupplyCost α β γ Ho (Dao + S) =
      periodSupplyCost α β γ Hp (Dap - unconstrainedShift Hp Ho Dap Dao) +
        periodSupplyCost α β γ Ho (Dao + unconstrainedShift Hp Ho Dap Dao) +
        α * ((Hp + Ho) / (Hp * Ho)) * (S - unconstrainedShift Hp Ho Dap Dao) ^ 2 := by
  have hHpNe : Hp ≠ 0 := hHp.ne'
  have hHoNe : Ho ≠ 0 := hHo.ne'
  have hSumNe : Hp + Ho ≠ 0 := (add_pos hHp hHo).ne'
  rw [periodSupplyCost_eq_div hHpNe, periodSupplyCost_eq_div hHoNe,
    periodSupplyCost_eq_div hHpNe, periodSupplyCost_eq_div hHoNe, unconstrainedShift_apply]
  field_simp
  ring

/-- Closed-form flattened supply cost achieved at `unconstrainedShift Hp Ho Dap Dao`. -/
theorem periodSupplyCost_at_unconstrainedShift {α β γ Hp Ho Dap Dao : ℝ}
    (hHp : 0 < Hp) (hHo : 0 < Ho) :
    periodSupplyCost α β γ Hp (Dap - unconstrainedShift Hp Ho Dap Dao) +
      periodSupplyCost α β γ Ho (Dao + unconstrainedShift Hp Ho Dap Dao) =
      α * (Hp + Ho) * ((Dap + Dao) / (Hp + Ho)) ^ 2 + β * (Dap + Dao) + γ * (Hp + Ho) := by
  have hHpNe : Hp ≠ 0 := hHp.ne'
  have hHoNe : Ho ≠ 0 := hHo.ne'
  have hSumNe : Hp + Ho ≠ 0 := (add_pos hHp hHo).ne'
  rw [periodSupplyCost_eq_div hHpNe, periodSupplyCost_eq_div hHoNe, unconstrainedShift_apply]
  field_simp
  ring

private lemma clampedShift_sq_dist_le (Hp Ho Dap Dao : ℝ) {U S : ℝ}
    (hU : 0 ≤ U) (hS : S ∈ Set.Icc 0 U) :
    (clampedShift Hp Ho Dap Dao U - unconstrainedShift Hp Ho Dap Dao) ^ 2 ≤
      (S - unconstrainedShift Hp Ho Dap Dao) ^ 2 := by
  rw [clampedShift_apply]
  set S₀ := unconstrainedShift Hp Ho Dap Dao
  rcases hS with ⟨hS0, hSU⟩
  by_cases h1 : S₀ ≤ 0
  · rw [min_eq_right (h1.trans hU), max_eq_left h1]
    nlinarith
  · push Not at h1
    by_cases h2 : U ≤ S₀
    · rw [min_eq_left h2, max_eq_right hU]
      nlinarith
    · push Not at h2
      rw [min_eq_right h2.le, max_eq_right h1.le]
      nlinarith

/-- One-dimensional optimality of `clampedShift Hp Ho Dap Dao U` for the two-period aggregate
supply cost over `Set.Icc 0 U`. -/
theorem isMinOn_periodSupplyCost_clampedShift {α Hp Ho U : ℝ} (β γ Dap Dao : ℝ)
    (hα : 0 < α) (hHp : 0 < Hp) (hHo : 0 < Ho) (hU : 0 ≤ U) :
    IsMinOn (fun S ↦ periodSupplyCost α β γ Hp (Dap - S) + periodSupplyCost α β γ Ho (Dao + S))
      (Set.Icc 0 U) (clampedShift Hp Ho Dap Dao U) := by
  rw [isMinOn_iff]
  intro S hS
  rw [periodSupplyCost_sub_add_eq_unconstrainedShift_sq hHp hHo (S := clampedShift _ _ _ _ _),
    periodSupplyCost_sub_add_eq_unconstrainedShift_sq hHp hHo (S := S)]
  have hCoeffPos : 0 < α * ((Hp + Ho) / (Hp * Ho)) := by positivity
  have hSq :=
    mul_le_mul_of_nonneg_left (clampedShift_sq_dist_le Hp Ho Dap Dao hU hS) hCoeffPos.le
  linarith

/-- Existence of an optimal Period-2 centralized dispatch `sStar ∈ soPeriod2Feasible c Dp` whose
aggregate shift equals `clampedShift`. -/
theorem exists_isMinOn_soPeriod2Cost {α Hp Ho : ℝ} (β γ : ℝ) {I : Type*} [Fintype I]
    {Dp c : I → ℝ} (Do : I → ℝ) (hα : 0 < α) (hHp : 0 < Hp) (hHo : 0 < Ho)
    (hc : ∀ i, 0 ≤ c i) (hDp : ∀ i, 0 ≤ Dp i) :
    ∃ sStar ∈ soPeriod2Feasible c Dp,
      (∑ i, sStar i) =
        clampedShift Hp Ho (∑ i, Dp i) (∑ i, Do i) (∑ i, min (c i) (Dp i)) ∧
      IsMinOn (soPeriod2Cost α β γ Hp Ho Dp Do) (soPeriod2Feasible c Dp) sStar := by
  set U : ℝ := ∑ i, min (c i) (Dp i)
  have hU : 0 ≤ U := Finset.sum_nonneg fun i _ ↦ le_min (hc i) (hDp i)
  have hMemIcc : clampedShift Hp Ho (∑ i, Dp i) (∑ i, Do i) U ∈ Set.Icc 0 U :=
    clampedShift_mem_Icc _ _ _ _ hU
  rw [← image_sum_soPeriod2Feasible hc hDp] at hMemIcc
  rcases hMemIcc with ⟨sStar, hsStarMem, hsStarSum⟩
  dsimp only at hsStarSum
  refine ⟨sStar, hsStarMem, hsStarSum, ?_⟩
  rw [isMinOn_iff]
  intro s hs
  have hsSumMem : (∑ i, s i) ∈ Set.Icc 0 U := by
    rw [← image_sum_soPeriod2Feasible hc hDp]
    exact Set.mem_image_of_mem _ hs
  rw [soPeriod2Cost_eq_aggregate, soPeriod2Cost_eq_aggregate, hsStarSum]
  exact isMinOn_periodSupplyCost_clampedShift β γ (∑ i, Dp i) (∑ i, Do i) hα hHp hHo hU hsSumMem

/-- Closed-form Period-2 optimal value evaluated at the clamped aggregate shift `clampedShift`. -/
theorem soPeriod2Value_eq_clamped {α β γ Hp Ho : ℝ} {I : Type*} [Fintype I]
    {Dp Do c : I → ℝ} (hα : 0 < α) (hHp : 0 < Hp) (hHo : 0 < Ho)
    (hc : ∀ i, 0 ≤ c i) (hDp : ∀ i, 0 ≤ Dp i) :
    soPeriod2Value α β γ Hp Ho Dp Do c =
      periodSupplyCost α β γ Hp
        ((∑ i, Dp i) -
          clampedShift Hp Ho (∑ i, Dp i) (∑ i, Do i) (∑ i, min (c i) (Dp i))) +
        periodSupplyCost α β γ Ho
          ((∑ i, Do i) +
            clampedShift Hp Ho (∑ i, Dp i) (∑ i, Do i) (∑ i, min (c i) (Dp i))) := by
  obtain ⟨sStar, hsStarMem, hsStarSum, hsStarMin⟩ :=
    exists_isMinOn_soPeriod2Cost β γ Do hα hHp hHo hc hDp
  have hLeast :
      IsLeast (soPeriod2Cost α β γ Hp Ho Dp Do '' soPeriod2Feasible c Dp)
        (soPeriod2Cost α β γ Hp Ho Dp Do sStar) :=
    ⟨Set.mem_image_of_mem _ hsStarMem, by
      rintro _ ⟨s, hs, rfl⟩
      exact hsStarMin hs⟩
  rw [soPeriod2Value_apply, hLeast.csInf_eq, soPeriod2Cost_eq_aggregate, hsStarSum]

/-- Any feasible Period-2 dispatch `s ∈ soPeriod2Feasible c Dp` upper-bounds `soPeriod2Value`. -/
theorem soPeriod2Value_le_soPeriod2Cost {α β γ Hp Ho : ℝ} {I : Type*} [Fintype I]
    {Dp Do c s : I → ℝ} (hα : 0 < α) (hHp : 0 < Hp) (hHo : 0 < Ho)
    (hc : ∀ i, 0 ≤ c i) (hDp : ∀ i, 0 ≤ Dp i) (hs : s ∈ soPeriod2Feasible c Dp) :
    soPeriod2Value α β γ Hp Ho Dp Do c ≤ soPeriod2Cost α β γ Hp Ho Dp Do s := by
  obtain ⟨sStar, hsStarMem, _, hsStarMin⟩ :=
    exists_isMinOn_soPeriod2Cost β γ Do hα hHp hHo hc hDp
  have hLeast :
      IsLeast (soPeriod2Cost α β γ Hp Ho Dp Do '' soPeriod2Feasible c Dp)
        (soPeriod2Cost α β γ Hp Ho Dp Do sStar) :=
    ⟨Set.mem_image_of_mem _ hsStarMem, by
      rintro _ ⟨s', hs', rfl⟩
      exact hsStarMin hs'⟩
  rw [soPeriod2Value_apply, hLeast.csInf_eq]
  exact hsStarMin hs

/-- The unconstrained flattened supply cost lower-bounds `soPeriod2Value` for every nonnegative
capacity vector `c` and peak demand `Dp`. -/
theorem flattened_le_soPeriod2Value {α β γ Hp Ho : ℝ} {I : Type*} [Fintype I]
    {Dp Do c : I → ℝ} (hα : 0 < α) (hHp : 0 < Hp) (hHo : 0 < Ho)
    (hc : ∀ i, 0 ≤ c i) (hDp : ∀ i, 0 ≤ Dp i) :
    α * (Hp + Ho) * (((∑ i, Dp i) + ∑ i, Do i) / (Hp + Ho)) ^ 2 +
      β * ((∑ i, Dp i) + ∑ i, Do i) + γ * (Hp + Ho) ≤
      soPeriod2Value α β γ Hp Ho Dp Do c := by
  rw [soPeriod2Value_eq_clamped hα hHp hHo hc hDp,
    periodSupplyCost_sub_add_eq_unconstrainedShift_sq hHp hHo,
    periodSupplyCost_at_unconstrainedShift hHp hHo]
  have hSqNonneg :
      0 ≤ α * ((Hp + Ho) / (Hp * Ho)) *
        (clampedShift Hp Ho (∑ i, Dp i) (∑ i, Do i) (∑ i, min (c i) (Dp i)) -
          unconstrainedShift Hp Ho (∑ i, Dp i) (∑ i, Do i)) ^ 2 := by
    positivity
  linarith

/-- Flattened Period-2 optimal supply cost when peak average load is at least off-peak average
load and aggregate effective storage capacity `∑ i, min (c i) (Dp i)` covers `unconstrainedShift`.
-/
theorem soPeriod2Value_eq_flattened_of_le {α β γ Hp Ho : ℝ} {I : Type*} [Fintype I]
    {Dp Do c : I → ℝ} (hα : 0 < α) (hHp : 0 < Hp) (hHo : 0 < Ho)
    (hc : ∀ i, 0 ≤ c i) (hDp : ∀ i, 0 ≤ Dp i)
    (hSpread : 0 ≤ Ho * (∑ i, Dp i) - Hp * (∑ i, Do i))
    (hCap : unconstrainedShift Hp Ho (∑ i, Dp i) (∑ i, Do i) ≤ ∑ i, min (c i) (Dp i)) :
    soPeriod2Value α β γ Hp Ho Dp Do c =
      α * (Hp + Ho) * (((∑ i, Dp i) + ∑ i, Do i) / (Hp + Ho)) ^ 2 +
        β * ((∑ i, Dp i) + ∑ i, Do i) + γ * (Hp + Ho) := by
  have hShiftNonneg : 0 ≤ unconstrainedShift Hp Ho (∑ i, Dp i) (∑ i, Do i) := by
    rw [unconstrainedShift_apply]
    exact div_nonneg hSpread (add_pos hHp hHo).le
  have hClamped :
      clampedShift Hp Ho (∑ i, Dp i) (∑ i, Do i) (∑ i, min (c i) (Dp i)) =
        unconstrainedShift Hp Ho (∑ i, Dp i) (∑ i, Do i) := by
    rw [clampedShift_apply, min_eq_right hCap, max_eq_right hShiftNonneg]
  rw [soPeriod2Value_eq_clamped hα hHp hHo hc hDp, hClamped,
    periodSupplyCost_at_unconstrainedShift hHp hHo]

/-- When user capacities cover peak demand (`∀ i, Dp i ≤ c i`) and demands are nonnegative with
`0 ≤ Ho * (∑ i, Dp i) - Hp * (∑ i, Do i)`, `soPeriod2Value` achieves the flattened minimum. -/
theorem soPeriod2Value_eq_flattened_of_dp_le {α β γ Hp Ho : ℝ} {I : Type*} [Fintype I]
    {Dp Do c : I → ℝ} (hα : 0 < α) (hHp : 0 < Hp) (hHo : 0 < Ho)
    (hDp : ∀ i, 0 ≤ Dp i) (hDo : ∀ i, 0 ≤ Do i) (hCap : ∀ i, Dp i ≤ c i)
    (hSpread : 0 ≤ Ho * (∑ i, Dp i) - Hp * (∑ i, Do i)) :
    soPeriod2Value α β γ Hp Ho Dp Do c =
      α * (Hp + Ho) * (((∑ i, Dp i) + ∑ i, Do i) / (Hp + Ho)) ^ 2 +
        β * ((∑ i, Dp i) + ∑ i, Do i) + γ * (Hp + Ho) := by
  have hc : ∀ i, 0 ≤ c i := fun i ↦ (hDp i).trans (hCap i)
  have hSumMin : (∑ i, min (c i) (Dp i)) = ∑ i, Dp i :=
    Finset.sum_congr rfl fun i _ ↦ min_eq_right (hCap i)
  refine soPeriod2Value_eq_flattened_of_le hα hHp hHo hc hDp hSpread ?_
  rw [hSumMin]
  exact unconstrainedShift_le_dap hHp hHo
    (Finset.sum_nonneg fun i _ ↦ hDp i) (Finset.sum_nonneg fun i _ ↦ hDo i)

/-- Nonnegativity of `soPeriod2Value` under positive `α, Hp, Ho` and nonnegative `β, γ, c, Dp,
Do`. -/
theorem soPeriod2Value_nonneg {α β γ Hp Ho : ℝ} {I : Type*} [Fintype I]
    {Dp Do c : I → ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hHp : 0 < Hp) (hHo : 0 < Ho)
    (hc : ∀ i, 0 ≤ c i) (hDp : ∀ i, 0 ≤ Dp i) (hDo : ∀ i, 0 ≤ Do i) :
    0 ≤ soPeriod2Value α β γ Hp Ho Dp Do c := by
  rw [soPeriod2Value_apply]
  refine le_csInf ⟨_, Set.mem_image_of_mem _ (zero_mem_soPeriod2Feasible hc hDp)⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  rw [mem_soPeriod2Feasible] at hs
  rw [soPeriod2Cost_apply]
  have hPeakLoad : 0 ≤ ∑ i, (Dp i - s i) :=
    Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hs i).2.2
  have hOffLoad : 0 ≤ ∑ i, (Do i + s i) :=
    Finset.sum_nonneg fun i _ ↦ add_nonneg (hDo i) (hs i).1
  exact add_nonneg (periodSupplyCost_nonneg hα hβ hγ hHp hPeakLoad)
    (periodSupplyCost_nonneg hα hβ hγ hHo hOffLoad)

/-- `soPeriod2Value` is antitone in the aggregate effective storage capacity
`∑ i, min (c i) (Dp i)`. -/
theorem soPeriod2Value_antitone_sum_min {α β γ Hp Ho : ℝ} {I : Type*} [Fintype I]
    {Dp Do c₁ c₂ : I → ℝ} (hc₁ : ∀ i, 0 ≤ c₁ i) (hc₂ : ∀ i, 0 ≤ c₂ i)
    (hDp : ∀ i, 0 ≤ Dp i) (hα : 0 < α) (hHp : 0 < Hp) (hHo : 0 < Ho)
    (hSum : (∑ i, min (c₁ i) (Dp i)) ≤ ∑ i, min (c₂ i) (Dp i)) :
    soPeriod2Value α β γ Hp Ho Dp Do c₂ ≤ soPeriod2Value α β γ Hp Ho Dp Do c₁ := by
  set U₁ : ℝ := ∑ i, min (c₁ i) (Dp i)
  set U₂ : ℝ := ∑ i, min (c₂ i) (Dp i)
  have hU₁ : 0 ≤ U₁ := Finset.sum_nonneg fun i _ ↦ le_min (hc₁ i) (hDp i)
  have hU₂ : 0 ≤ U₂ := hU₁.trans hSum
  have hMem : clampedShift Hp Ho (∑ i, Dp i) (∑ i, Do i) U₁ ∈ Set.Icc 0 U₂ := by
    have h1 := clampedShift_mem_Icc Hp Ho (∑ i, Dp i) (∑ i, Do i) hU₁
    exact ⟨h1.1, h1.2.trans hSum⟩
  rw [soPeriod2Value_eq_clamped hα hHp hHo hc₂ hDp, soPeriod2Value_eq_clamped hα hHp hHo hc₁ hDp]
  exact isMinOn_periodSupplyCost_clampedShift β γ (∑ i, Dp i) (∑ i, Do i) hα hHp hHo hU₂ hMem

/-- Truncating user capacities at any pointwise upper bound `dMax` of `Dp` leaves
`soPeriod2Feasible` unchanged. -/
theorem soPeriod2Feasible_min_cap_eq {I : Type*} (c : I → ℝ) {Dp dMax : I → ℝ}
    (hdMax : ∀ i, Dp i ≤ dMax i) :
    soPeriod2Feasible (fun i ↦ min (c i) (dMax i)) Dp = soPeriod2Feasible c Dp := by
  ext s
  simp only [mem_soPeriod2Feasible, le_min_iff]
  exact forall_congr' fun i ↦
    ⟨fun h ↦ ⟨h.1, h.2.1.1, h.2.2⟩,
     fun h ↦ ⟨h.1, ⟨h.2.1, h.2.2.trans (hdMax i)⟩, h.2.2⟩⟩

/-- Truncating user capacities at any pointwise upper bound `dMax` of `Dp` leaves
`soPeriod2Value` unchanged. -/
theorem soPeriod2Value_min_cap_eq {α β γ Hp Ho : ℝ} {I : Type*} [Fintype I]
    {Dp Do c dMax : I → ℝ} (hdMax : ∀ i, Dp i ≤ dMax i) :
    soPeriod2Value α β γ Hp Ho Dp Do (fun i ↦ min (c i) (dMax i)) =
      soPeriod2Value α β γ Hp Ho Dp Do c := by
  rw [soPeriod2Value_apply, soPeriod2Value_apply, soPeriod2Feasible_min_cap_eq c hdMax]

end Period2

/-! ### 2. Period-1 social-planner investment problem, global attainment, and `scSO` -/

section Period1

/-- Feasible Period-1 user capacity orthant `{c : I → ℝ | ∀ i, 0 ≤ c i}`. -/
def soFeasible (I : Type*) : Set (I → ℝ) :=
  {c | ∀ i, 0 ≤ c i}

/-- Unfolding lemma for `soFeasible`. -/
theorem soFeasible_def (I : Type*) :
    soFeasible I = {c | ∀ i, 0 ≤ c i} := by rfl

/-- Membership characterization for `soFeasible`. -/
@[simp, grind =]
theorem mem_soFeasible {I : Type*} {c : I → ℝ} :
    c ∈ soFeasible I ↔ ∀ i, 0 ≤ c i := by rfl

/-- Zero storage capacity vector belongs to `soFeasible I`. -/
theorem zero_mem_soFeasible (I : Type*) :
    (0 : I → ℝ) ∈ soFeasible I :=
  fun _ ↦ le_rfl

/-- Period-1 social-planner objective combining daily storage investment cost `∑ i, θ i * c i`
and expected Period-2 operational generation cost across scenarios `(Ω, w)`. -/
noncomputable def soObjective {I Ω : Type*} [Fintype I] [Fintype Ω] (α β γ Hp Ho : ℝ)
    (θ : I → ℝ) (w : Ω → ℝ) (Dp Do : I → Ω → ℝ) (c : I → ℝ) : ℝ :=
  (∑ i, θ i * c i) +
    ∑ ω, w ω * soPeriod2Value α β γ Hp Ho (fun i ↦ Dp i ω) (fun i ↦ Do i ω) c

/-- Unfolding lemma for `soObjective`. -/
theorem soObjective_def {I Ω : Type*} [Fintype I] [Fintype Ω] (α β γ Hp Ho : ℝ)
    (θ : I → ℝ) (w : Ω → ℝ) (Dp Do : I → Ω → ℝ) :
    soObjective α β γ Hp Ho θ w Dp Do = fun c ↦
      (∑ i, θ i * c i) +
        ∑ ω, w ω * soPeriod2Value α β γ Hp Ho (fun i ↦ Dp i ω) (fun i ↦ Do i ω) c := by rfl

/-- Pointwise evaluation of `soObjective`. -/
@[simp, grind =]
theorem soObjective_apply {I Ω : Type*} [Fintype I] [Fintype Ω] (α β γ Hp Ho : ℝ)
    (θ : I → ℝ) (w : Ω → ℝ) (Dp Do : I → Ω → ℝ) (c : I → ℝ) :
    soObjective α β γ Hp Ho θ w Dp Do c =
      (∑ i, θ i * c i) +
        ∑ ω, w ω * soPeriod2Value α β γ Hp Ho (fun i ↦ Dp i ω) (fun i ↦ Do i ω) c := by rfl

/-- Optimal social cost `sInf (soObjective ... '' soFeasible I)` under centralized storage
investment and operational dispatch. -/
noncomputable def scSO {I Ω : Type*} [Fintype I] [Fintype Ω] (α β γ Hp Ho : ℝ)
    (θ : I → ℝ) (w : Ω → ℝ) (Dp Do : I → Ω → ℝ) : ℝ :=
  sInf (soObjective α β γ Hp Ho θ w Dp Do '' soFeasible I)

/-- Unfolding lemma for `scSO`. -/
theorem scSO_def {I Ω : Type*} [Fintype I] [Fintype Ω] (α β γ Hp Ho : ℝ)
    (θ : I → ℝ) (w : Ω → ℝ) (Dp Do : I → Ω → ℝ) :
    scSO α β γ Hp Ho θ w Dp Do =
      sInf (soObjective α β γ Hp Ho θ w Dp Do '' soFeasible I) := by rfl

/-- Pointwise evaluation of `scSO`. -/
@[simp, grind =]
theorem scSO_apply {I Ω : Type*} [Fintype I] [Fintype Ω] (α β γ Hp Ho : ℝ)
    (θ : I → ℝ) (w : Ω → ℝ) (Dp Do : I → Ω → ℝ) :
    scSO α β γ Hp Ho θ w Dp Do =
      sInf (soObjective α β γ Hp Ho θ w Dp Do '' soFeasible I) := by rfl

/-- Whenever `cStar ∈ soFeasible I` minimizes `soObjective` over `soFeasible I`, `scSO` equals
`soObjective ... cStar`. -/
theorem scSO_eq_of_isMinOn {I Ω : Type*} [Fintype I] [Fintype Ω]
    {α β γ Hp Ho : ℝ} {θ : I → ℝ} {w : Ω → ℝ} {Dp Do : I → Ω → ℝ} {cStar : I → ℝ}
    (hc : cStar ∈ soFeasible I)
    (hMin : IsMinOn (soObjective α β γ Hp Ho θ w Dp Do) (soFeasible I) cStar) :
    scSO α β γ Hp Ho θ w Dp Do = soObjective α β γ Hp Ho θ w Dp Do cStar := by
  have hLeast :
      IsLeast (soObjective α β γ Hp Ho θ w Dp Do '' soFeasible I)
        (soObjective α β γ Hp Ho θ w Dp Do cStar) :=
    ⟨Set.mem_image_of_mem _ hc, by
      rintro _ ⟨c, hcMem, rfl⟩
      exact hMin hcMem⟩
  rw [scSO_apply, hLeast.csInf_eq]

private lemma continuous_periodSupplyCost (α β γ H : ℝ) :
    Continuous (periodSupplyCost α β γ H) := by
  have hEq : periodSupplyCost α β γ H = fun L ↦ H * (α * (L / H) ^ 2 + β * (L / H) + γ) := by
    funext L
    rw [periodSupplyCost_apply, hourlySupplyCost_apply]
  rw [hEq]
  fun_prop

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i, f i x) := by
  classical
  have hFinset : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  exact hFinset Finset.univ

/-- Global existence of an optimal Period-1 planner storage investment vector
`cStar ∈ soFeasible I` attaining `scSO`. -/
theorem exists_isMinOn_soObjective {I Ω : Type*} [Fintype I] [Fintype Ω]
    {α Hp Ho : ℝ} (β γ : ℝ) {θ : I → ℝ} {w : Ω → ℝ} {Dp : I → Ω → ℝ} (Do : I → Ω → ℝ)
    (hα : 0 < α) (hHp : 0 < Hp) (hHo : 0 < Ho) (hw : Optimization.IsProbWeights w)
    (hθ : ∀ i, 0 ≤ θ i) (hDp : ∀ i ω, 0 ≤ Dp i ω) :
    ∃ cStar ∈ soFeasible I,
      IsMinOn (soObjective α β γ Hp Ho θ w Dp Do) (soFeasible I) cStar ∧
      scSO α β γ Hp Ho θ w Dp Do = soObjective α β γ Hp Ho θ w Dp Do cStar := by
  have hUnivNe : (Finset.univ : Finset Ω).Nonempty :=
    Finset.univ_nonempty_iff.mpr hw.nonempty
  let dMax : I → ℝ := fun i ↦ Finset.univ.sup' hUnivNe (fun ω ↦ Dp i ω)
  have hdMaxBound : ∀ i ω, Dp i ω ≤ dMax i :=
    fun i ω ↦ Finset.le_sup' (fun ω' ↦ Dp i ω') (Finset.mem_univ ω)
  have hdMaxNonneg : ∀ i, 0 ≤ dMax i := by
    rcases hUnivNe with ⟨ω₀, _⟩
    exact fun i ↦ (hDp i ω₀).trans (hdMaxBound i ω₀)
  let S : Ω → (I → ℝ) → ℝ := fun ω c ↦
    clampedShift Hp Ho (∑ i, Dp i ω) (∑ i, Do i ω) (∑ i, min (c i) (Dp i ω))
  let F : (I → ℝ) → ℝ := fun c ↦
    (∑ i, θ i * c i) + ∑ ω, w ω *
      (periodSupplyCost α β γ Hp ((∑ i, Dp i ω) - S ω c) +
        periodSupplyCost α β γ Ho ((∑ i, Do i ω) + S ω c))
  have hSCont : ∀ ω, Continuous (S ω) := by
    intro ω
    have hSumCont : Continuous (fun c : I → ℝ ↦ ∑ i, min (c i) (Dp i ω)) :=
      continuous_sum_univ fun i ↦ (continuous_apply i).min continuous_const
    have hEq : S ω = fun c ↦
        max 0 (min (∑ i, min (c i) (Dp i ω))
          (unconstrainedShift Hp Ho (∑ i, Dp i ω) (∑ i, Do i ω))) := by
      funext c
      dsimp only [S]
      rw [clampedShift_apply]
    rw [hEq]
    exact continuous_const.max (hSumCont.min continuous_const)
  have hFCont : Continuous F := by
    refine (continuous_sum_univ fun i ↦ continuous_const.mul (continuous_apply i)).add ?_
    refine continuous_sum_univ fun ω ↦ continuous_const.mul ?_
    exact ((continuous_periodSupplyCost α β γ Hp).comp (continuous_const.sub (hSCont ω))).add
      ((continuous_periodSupplyCost α β γ Ho).comp (continuous_const.add (hSCont ω)))
  have hFEqOn : ∀ c ∈ soFeasible I, soObjective α β γ Hp Ho θ w Dp Do c = F c := by
    intro c hc
    rw [mem_soFeasible] at hc
    rw [soObjective_apply]
    congr 1
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [soPeriod2Value_eq_clamped hα hHp hHo hc (fun i ↦ hDp i ω)]
  let B : Set (I → ℝ) := Set.pi Set.univ (fun i ↦ Set.Icc 0 (dMax i))
  have hBCompact : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hZeroMemB : (0 : I → ℝ) ∈ B := fun i _ ↦ ⟨le_rfl, hdMaxNonneg i⟩
  have hBSub : B ⊆ soFeasible I := fun c hc i ↦ (hc i (Set.mem_univ i)).1
  obtain ⟨cStar, hcStarB, hcStarMinB⟩ :=
    hBCompact.exists_isMinOn ⟨0, hZeroMemB⟩ hFCont.continuousOn
  have hcStarFeas : cStar ∈ soFeasible I := hBSub hcStarB
  have hcStarMin : IsMinOn (soObjective α β γ Hp Ho θ w Dp Do) (soFeasible I) cStar := by
    rw [isMinOn_iff]
    intro c hc
    rw [mem_soFeasible] at hc
    let c' : I → ℝ := fun i ↦ min (c i) (dMax i)
    have hc'B : c' ∈ B := fun i _ ↦ ⟨le_min (hc i) (hdMaxNonneg i), min_le_right _ _⟩
    have hc'Feas : c' ∈ soFeasible I := hBSub hc'B
    have h1 : soObjective α β γ Hp Ho θ w Dp Do cStar ≤
        soObjective α β γ Hp Ho θ w Dp Do c' := by
      rw [hFEqOn cStar hcStarFeas, hFEqOn c' hc'Feas]
      exact hcStarMinB hc'B
    have h2 : soObjective α β γ Hp Ho θ w Dp Do c' ≤
        soObjective α β γ Hp Ho θ w Dp Do c := by
      rw [soObjective_apply, soObjective_apply]
      have hInv : (∑ i, θ i * c' i) ≤ ∑ i, θ i * c i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (min_le_left _ _) (hθ i)
      have hOp : (∑ ω, w ω * soPeriod2Value α β γ Hp Ho (fun i ↦ Dp i ω) (fun i ↦ Do i ω) c') =
          ∑ ω, w ω * soPeriod2Value α β γ Hp Ho (fun i ↦ Dp i ω) (fun i ↦ Do i ω) c := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [soPeriod2Value_min_cap_eq (fun i ↦ hdMaxBound i ω)]
      linarith
    exact h1.trans h2
  exact ⟨cStar, hcStarFeas, hcStarMin, scSO_eq_of_isMinOn hcStarFeas hcStarMin⟩

/-- Optimal social cost `scSO` is bounded above by `soObjective` at any feasible capacity vector
`c ∈ soFeasible I`. -/
theorem scSO_le_soObjective {I Ω : Type*} [Fintype I] [Fintype Ω]
    {α β γ Hp Ho : ℝ} {θ : I → ℝ} {w : Ω → ℝ} {Dp Do : I → Ω → ℝ} {c : I → ℝ}
    (hα : 0 < α) (hHp : 0 < Hp) (hHo : 0 < Ho) (hw : Optimization.IsProbWeights w)
    (hθ : ∀ i, 0 ≤ θ i) (hDp : ∀ i ω, 0 ≤ Dp i ω) (hc : c ∈ soFeasible I) :
    scSO α β γ Hp Ho θ w Dp Do ≤ soObjective α β γ Hp Ho θ w Dp Do c := by
  obtain ⟨_, _, hMin, hEq⟩ := exists_isMinOn_soObjective β γ Do hα hHp hHo hw hθ hDp
  rw [hEq]
  exact hMin hc

/-- Optimal social cost `scSO` is bounded above by the Period-1 investment cost plus expected
Period-2 supply cost of any feasible capacity `c ∈ soFeasible I` and scenario-wise feasible
dispatch `s : Ω → I → ℝ`. -/
theorem scSO_le_of_feasible_dispatch {I Ω : Type*} [Fintype I] [Fintype Ω]
    {α β γ Hp Ho : ℝ} {θ : I → ℝ} {w : Ω → ℝ} {Dp Do : I → Ω → ℝ}
    {c : I → ℝ} {s : Ω → I → ℝ}
    (hα : 0 < α) (hHp : 0 < Hp) (hHo : 0 < Ho) (hw : Optimization.IsProbWeights w)
    (hθ : ∀ i, 0 ≤ θ i) (hDp : ∀ i ω, 0 ≤ Dp i ω) (hc : c ∈ soFeasible I)
    (hs : ∀ ω, s ω ∈ soPeriod2Feasible c (fun i ↦ Dp i ω)) :
    scSO α β γ Hp Ho θ w Dp Do ≤
      (∑ i, θ i * c i) +
        ∑ ω, w ω * soPeriod2Cost α β γ Hp Ho (fun i ↦ Dp i ω) (fun i ↦ Do i ω) (s ω) := by
  refine (scSO_le_soObjective hα hHp hHo hw hθ hDp hc).trans ?_
  rw [soObjective_apply]
  have hcNonneg : ∀ i, 0 ≤ c i := mem_soFeasible.mp hc
  have hSumLe :
      (∑ ω, w ω * soPeriod2Value α β γ Hp Ho (fun i ↦ Dp i ω) (fun i ↦ Do i ω) c) ≤
        ∑ ω, w ω * soPeriod2Cost α β γ Hp Ho (fun i ↦ Dp i ω) (fun i ↦ Do i ω) (s ω) :=
    Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
      (soPeriod2Value_le_soPeriod2Cost hα hHp hHo hcNonneg (fun i ↦ hDp i ω) (hs ω))
      (hw.nonneg ω)
  linarith

/-- Nonnegativity of `scSO` under positive `α, Hp, Ho`, nonnegative `β, γ, θ`, probability weights
`w`, and nonnegative demands `(Dp, Do)`. -/
theorem scSO_nonneg {I Ω : Type*} [Fintype I] [Fintype Ω]
    {α β γ Hp Ho : ℝ} {θ : I → ℝ} {w : Ω → ℝ} {Dp Do : I → Ω → ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hHp : 0 < Hp) (hHo : 0 < Ho)
    (hw : Optimization.IsProbWeights w) (hθ : ∀ i, 0 ≤ θ i)
    (hDp : ∀ i ω, 0 ≤ Dp i ω) (hDo : ∀ i ω, 0 ≤ Do i ω) :
    0 ≤ scSO α β γ Hp Ho θ w Dp Do := by
  obtain ⟨cStar, hcStar, _, hEq⟩ := exists_isMinOn_soObjective β γ Do hα hHp hHo hw hθ hDp
  rw [hEq, soObjective_apply]
  have hcNonneg : ∀ i, 0 ≤ cStar i := mem_soFeasible.mp hcStar
  have hInv : 0 ≤ ∑ i, θ i * cStar i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hθ i) (hcNonneg i)
  have hOp : 0 ≤ ∑ ω, w ω * soPeriod2Value α β γ Hp Ho (fun i ↦ Dp i ω) (fun i ↦ Do i ω) cStar :=
    Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hw.nonneg ω)
      (soPeriod2Value_nonneg hα hβ hγ hHp hHo hcNonneg (fun i ↦ hDp i ω) (fun i ↦ hDo i ω))
  linarith

/-- When storage investment costs vanish (`∀ i, θ i = 0`) and peak average demand is at least
off-peak average demand in every scenario, `scSO` equals the expected flattened supply cost. -/
theorem scSO_eq_flattened_of_theta_eq_zero {I Ω : Type*} [Fintype I] [Fintype Ω]
    {α β γ Hp Ho : ℝ} {θ : I → ℝ} {w : Ω → ℝ} {Dp Do : I → Ω → ℝ}
    (hα : 0 < α) (hHp : 0 < Hp) (hHo : 0 < Ho) (hw : Optimization.IsProbWeights w)
    (hθ0 : ∀ i, θ i = 0) (hDp : ∀ i ω, 0 ≤ Dp i ω) (hDo : ∀ i ω, 0 ≤ Do i ω)
    (hSpread : ∀ ω, 0 ≤ Ho * (∑ i, Dp i ω) - Hp * (∑ i, Do i ω)) :
    scSO α β γ Hp Ho θ w Dp Do =
      ∑ ω, w ω *
        (α * (Hp + Ho) * (((∑ i, Dp i ω) + ∑ i, Do i ω) / (Hp + Ho)) ^ 2 +
          β * ((∑ i, Dp i ω) + ∑ i, Do i ω) + γ * (Hp + Ho)) := by
  have hθNonneg : ∀ i, 0 ≤ θ i := fun i ↦ (hθ0 i).symm.le
  have hUnivNe : (Finset.univ : Finset Ω).Nonempty :=
    Finset.univ_nonempty_iff.mpr hw.nonempty
  let dMax : I → ℝ := fun i ↦ Finset.univ.sup' hUnivNe (fun ω ↦ Dp i ω)
  have hdMaxBound : ∀ i ω, Dp i ω ≤ dMax i :=
    fun i ω ↦ Finset.le_sup' (fun ω' ↦ Dp i ω') (Finset.mem_univ ω)
  have hdMaxFeas : dMax ∈ soFeasible I := by
    rw [mem_soFeasible]
    rcases hUnivNe with ⟨ω₀, _⟩
    exact fun i ↦ (hDp i ω₀).trans (hdMaxBound i ω₀)
  refine le_antisymm ?_ ?_
  · refine (scSO_le_soObjective hα hHp hHo hw hθNonneg hDp hdMaxFeas).trans_eq ?_
    rw [soObjective_apply]
    have hInvZero : (∑ i, θ i * dMax i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hθ0 i, zero_mul]
    rw [hInvZero, zero_add]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [soPeriod2Value_eq_flattened_of_dp_le hα hHp hHo (fun i ↦ hDp i ω) (fun i ↦ hDo i ω)
      (fun i ↦ hdMaxBound i ω) (hSpread ω)]
  · obtain ⟨cStar, hcStar, _, hEq⟩ := exists_isMinOn_soObjective β γ Do hα hHp hHo hw hθNonneg hDp
    rw [hEq, soObjective_apply]
    have hInvZero : (∑ i, θ i * cStar i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hθ0 i, zero_mul]
    rw [hInvZero, zero_add]
    exact Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
      (flattened_le_soPeriod2Value hα hHp hHo (mem_soFeasible.mp hcStar) (fun i ↦ hDp i ω))
      (hw.nonneg ω)

end Period1

end Papers.arxiv_2112_06358
