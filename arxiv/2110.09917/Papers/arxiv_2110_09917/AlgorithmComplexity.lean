module

/- Source paper attribution (adapted work):
Source: Blake Wilson, Jeffrey Hudack, and Shreyas Sundaram,
"Planning for Package Deliveries in Risky Environments Over Multiple Epochs",
arXiv:2110.09917 (arXiv:2110.09917v1, 2021-10-19), https://arxiv.org/abs/2110.09917.
Copyright © 2021 Blake Wilson, Jeffrey Hudack, and Shreyas Sundaram.
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
The source work is provided as-is without warranties (CC BY 4.0 Section 5).
This Lean 4 formalization is an AI-generated adapted work derived from the source preprint.
No endorsement by the original authors or arXiv is implied. -/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import PaperLib.Computability.Complexity.AsymptoticCostBound
public import Papers.arxiv_2110_09917.FiniteHorizonOptimal
public import Papers.arxiv_2110_09917.InfiniteHorizonOptimal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2110_09917.TimedAlgorithms

/-!
# Heterogeneous-Epoch (`Kn + O(n log n)`) and Infinite-Horizon (`O(n)`) Timed Solvers

Formalizes operation-counted `TimeM ℕ` solvers for Corollary 3 (heterogeneous epoch package sets
$\mathcal{T}_h$) and Corollary 5 (`IHRSPD`), proving exact feasibility, ordering, global
optimality, exact operation-count upper bounds, and Guéneau–Charguéraud–Pottier asymptotic bounds
(`Cslib.CostIsBigO`).

## Main declarations

* `Papers.arxiv_2110_09917.hetEpochScan`, `Papers.arxiv_2110_09917.hetBackwardPass`,
  `Papers.arxiv_2110_09917.solveHetRSPDTimed`, `Papers.arxiv_2110_09917.solveHetRSPDTimedPlan`:
  heterogeneous-epoch `TimeM ℕ` solver sorting all $n$ packages once with `mergeSortTimed` and
  scanning the sorted list once per epoch.
* `Papers.arxiv_2110_09917.solveHetRSPDTimed_mem_avail`,
  `Papers.arxiv_2110_09917.solveHetRSPDTimed_pairwise`,
  `Papers.arxiv_2110_09917.solveHetRSPDTimed_optimal`,
  `Papers.arxiv_2110_09917.solveHetRSPDTimed_time_le`,
  `Papers.arxiv_2110_09917.solveHetRSPDTimed_costIsBigO`: feasibility, ordering, global optimality,
  `≤ K * n + K + n + n * Nat.clog 2 n` operation bound (0 when `n = 0`), and Corollary 3's
  `O(K n + n log n)` asymptotic bound.
* `Papers.arxiv_2110_09917.solveIHRSPDTimed`,
  `Papers.arxiv_2110_09917.ihrExpectedReward_solveIHRSPDTimed`,
  `Papers.arxiv_2110_09917.solveIHRSPDTimed_optimal`,
  `Papers.arxiv_2110_09917.solveIHRSPDTimed_time_le`,
  `Papers.arxiv_2110_09917.solveIHRSPDTimed_costIsBigO`: linear-scan `TimeM ℕ` solver for
  `IHRSPD`, global optimality, `≤ n + 1` operation bound, and `O(n)` asymptotic bound.

## Source correspondence

* `variants.tex` lines 97–102 (Corollary 3): `solveHetRSPDTimed`, `solveHetRSPDTimed_optimal`,
  `solveHetRSPDTimed_costIsBigO`.
* `variants.tex` lines 284–289 (Corollary 5 / $O(n)$ algorithm): `solveIHRSPDTimed`,
  `solveIHRSPDTimed_optimal`, `solveIHRSPDTimed_costIsBigO`.
-/

public section
noncomputable section

open Asymptotics Cslib Filter Cslib.Algorithms.Lean

namespace Papers.arxiv_2110_09917

/-! ### Corollary 3: Heterogeneous-Epoch Timed Solver (`Kn + O(n log n)`) -/

section HetRSPDTimed

/-- Single-epoch linear scan over a pre-sorted list of `(pkg, γ)` pairs, filtering by
`i ∈ S` and `θ + vtail < γ` while accumulating `(epochGrossReward, epochSurvProb)` in `O(n)`
operations. -/
def hetEpochScan {ι : Type} (P : PackageDeliveryProblem ι) (S : Finset ι) (vtail : ℝ) :
    List (ι × WithTop ℝ) → TimeM ℕ (List ι × ℝ × ℝ)
  | [] => pure ([], 0, 1)
  | (i, γ) :: rest => do
    TimeM.tick 1
    let (tailPlan, tailGross, tailSurv) ← hetEpochScan P S vtail rest
    if @decide (i ∈ S ∧ (P.failureCost + vtail : WithTop ℝ) < γ)
        (Classical.propDecidable _) then
      pure (i :: tailPlan,
        P.reward i * P.survProb i + P.survProb i ^ 2 * tailGross,
        P.survProb i ^ 2 * tailSurv)
    else
      pure (tailPlan, tailGross, tailSurv)

private lemma hetEpochScan_ret {ι : Type} (P : PackageDeliveryProblem ι) (S : Finset ι)
    (vtail : ℝ) (pairs : List (ι × WithTop ℝ))
    (hγ : ∀ p ∈ pairs, p.2 = rewardToRiskRatio P p.1) :
    let plan := (pairs.map Prod.fst).filter fun i ↦
      @decide (i ∈ S ∧ (P.failureCost + vtail : WithTop ℝ) < rewardToRiskRatio P i)
        (Classical.propDecidable _)
    (hetEpochScan P S vtail pairs).ret =
      (plan, epochGrossReward P plan, epochSurvProb P plan) := by
  induction pairs with
  | nil => simp [hetEpochScan]
  | cons p rest ih =>
    rcases p with ⟨i, γ⟩
    have hpi : γ = rewardToRiskRatio P i := hγ (i, γ) (by simp)
    have hrest : ∀ q ∈ rest, q.2 = rewardToRiskRatio P q.1 := fun q hq ↦ hγ q (by simp [hq])
    have ih' := ih hrest
    dsimp only at ih' ⊢
    simp only [hetEpochScan, TimeM.ret_bind, List.map_cons, List.filter_cons]
    rw [ih', hpi]
    split_ifs <;> simp

private lemma hetEpochScan_time {ι : Type} (P : PackageDeliveryProblem ι) (S : Finset ι)
    (vtail : ℝ) (pairs : List (ι × WithTop ℝ)) :
    (hetEpochScan P S vtail pairs).time = pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨i, γ⟩
    simp only [hetEpochScan, TimeM.time_bind, TimeM.time_tick, List.length_cons, ih]
    split_ifs <;> simp <;> omega

/-- Backward $K$-epoch dynamic-programming pass over a pre-sorted `(pkg, γ)` list for
heterogeneous available package sets `avail : Fin K → Finset ι`. -/
def hetBackwardPass {ι : Type} (P : PackageDeliveryProblem ι)
    (sortedPairs : List (ι × WithTop ℝ)) :
    (K : ℕ) → (Fin K → Finset ι) → TimeM ℕ (ℝ × (Fin K → List ι))
  | 0, _ => pure (0, Fin.elim0)
  | K + 1, avail => do
    let (vtail, tailPlans) ← hetBackwardPass P sortedPairs K (fun j ↦ avail j.succ)
    TimeM.tick 1
    let (plan, gross, surv) ← hetEpochScan P (avail 0) vtail sortedPairs
    let vhead := (gross - P.failureCost * (1 - surv)) + surv * vtail
    pure (vhead, Fin.cases plan tailPlans)

private lemma hetBackwardPass_time {ι : Type} (P : PackageDeliveryProblem ι)
    (sortedPairs : List (ι × WithTop ℝ)) (K : ℕ) (avail : Fin K → Finset ι) :
    (hetBackwardPass P sortedPairs K avail).time = K * (sortedPairs.length + 1) := by
  induction K with
  | zero => simp [hetBackwardPass]
  | succ K ih =>
    simp only [hetBackwardPass, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, ih,
      hetEpochScan_time]
    ring

private lemma hetBackwardPass_nodup {ι : Type} (P : PackageDeliveryProblem ι)
    (sortedPairs : List (ι × WithTop ℝ)) (hnodup : (sortedPairs.map Prod.fst).Nodup)
    (hγ : ∀ p ∈ sortedPairs, p.2 = rewardToRiskRatio P p.1)
    (K : ℕ) (avail : Fin K → Finset ι) (h : Fin K) :
    ((hetBackwardPass P sortedPairs K avail).ret.2 h).Nodup := by
  induction K with
  | zero => exact Fin.elim0 h
  | succ K ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) h
    · simp only [hetBackwardPass, TimeM.ret_bind]
      rw [hetEpochScan_ret P (avail 0) _ sortedPairs hγ]
      exact hnodup.filter _
    · simp only [hetBackwardPass, TimeM.ret_bind]
      exact ih (fun k ↦ avail k.succ) j

private lemma hetBackwardPass_spec {ι : Type} [Fintype ι] (P : PackageDeliveryProblem ι)
    (sortedPairs : List (ι × WithTop ℝ))
    (hperm : List.Perm (sortedPairs.map Prod.fst) Finset.univ.toList)
    (hpw : (sortedPairs.map Prod.fst).Pairwise
      (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a))
    (hγ : ∀ p ∈ sortedPairs, p.2 = rewardToRiskRatio P p.1)
    (K : ℕ) (avail : Fin K → Finset ι) :
    (hetBackwardPass P sortedPairs K avail).ret.1 = hetRemainingBellmanValue P K avail ∧
    (∀ h : Fin K,
      ((hetBackwardPass P sortedPairs K avail).ret.2 h).Pairwise
        (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a) ∧
      (∀ i : ι, i ∈ (hetBackwardPass P sortedPairs K avail).ret.2 h → i ∈ avail h)) ∧
    totalExpectedReward P (fun h ↦
      ⟨(hetBackwardPass P sortedPairs K avail).ret.2 h,
        hetBackwardPass_nodup P sortedPairs (hperm.nodup_iff.mpr (Finset.nodup_toList _))
          hγ K avail h⟩) =
      hetRemainingBellmanValue P K avail := by
  have hnodup : (sortedPairs.map Prod.fst).Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  induction K with
  | zero =>
    refine ⟨by rw [hetRemainingBellmanValue_zero]; rfl, fun h ↦ Fin.elim0 h, ?_⟩
    rw [hetRemainingBellmanValue_zero]
    simp
  | succ K ih =>
    obtain ⟨ih_val, ih_prop, ih_tot⟩ := ih (fun j ↦ avail j.succ)
    have hscan := hetEpochScan_ret P (avail 0)
      (hetBackwardPass P sortedPairs K (fun j ↦ avail j.succ)).ret.1 sortedPairs hγ
    dsimp only at hscan
    set plan0 := (sortedPairs.map Prod.fst).filter fun i ↦
      @decide (i ∈ avail 0 ∧ (P.failureCost +
        (hetBackwardPass P sortedPairs K (fun j ↦ avail j.succ)).ret.1 : WithTop ℝ) <
          rewardToRiskRatio P i) (Classical.propDecidable _)
    have hplan0_eq : (hetBackwardPass P sortedPairs (K + 1) avail).ret.2 0 = plan0 := by
      simp only [hetBackwardPass, TimeM.ret_bind, TimeM.ret_pure, Fin.cases_zero]
      rw [hscan]
    have htail_eq : ∀ j : Fin K,
        (hetBackwardPass P sortedPairs (K + 1) avail).ret.2 j.succ =
          (hetBackwardPass P sortedPairs K (fun k ↦ avail k.succ)).ret.2 j := fun j ↦ by
      simp only [hetBackwardPass, TimeM.ret_bind, TimeM.ret_pure, Fin.cases_succ]
    have hmem0 : ∀ i : ι, i ∈ plan0 → i ∈ avail 0 := fun i hi ↦ by
      rw [List.mem_filter] at hi
      have hdec : @decide (i ∈ avail 0 ∧ (P.failureCost +
          (hetBackwardPass P sortedPairs K (fun j ↦ avail j.succ)).ret.1 : WithTop ℝ) <
            rewardToRiskRatio P i) (Classical.propDecidable _) = true := hi.2
      rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hdec
      exact hdec.1
    have hpw0 : plan0.Pairwise (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a) :=
      hpw.filter _
    let C0_sub : EpochPlan { i : ι // i ∈ avail 0 } :=
      ⟨plan0.attachWith (· ∈ avail 0) hmem0,
        List.Nodup.of_map Subtype.val (by simpa using hnodup.filter _)⟩
    have hC0_val : C0_sub.1.map Subtype.val = plan0 := by simp [C0_sub]
    have hmem_sub : ∀ x : { i : ι // i ∈ avail 0 },
        x ∈ C0_sub.1 ↔
          ((P.restrict (avail 0)).failureCost +
            hetRemainingBellmanValue P K (fun j ↦ avail j.succ) : WithTop ℝ) <
            rewardToRiskRatio (P.restrict (avail 0)) x := by
      intro x
      have hx_mem : x.1 ∈ sortedPairs.map Prod.fst :=
        hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ x.1))
      have hval_mem : x ∈ C0_sub.1 ↔ x.1 ∈ plan0 := by
        simp [C0_sub]
      rw [hval_mem]
      simp only [plan0, List.mem_filter, hx_mem, true_and]
      rw [rewardToRiskRatio_restrict, restrict_failureCost, ih_val, ← WithTop.coe_add]
      rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨x.2, h⟩⟩
    have hpw_sub : C0_sub.1.Pairwise (fun a b ↦
        rewardToRiskRatio (P.restrict (avail 0)) b ≤
          rewardToRiskRatio (P.restrict (avail 0)) a) := by
      have hmap_pw : (C0_sub.1.map Subtype.val).Pairwise
          (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a) := by
        rw [hC0_val]; exact hpw0
      rw [List.pairwise_map] at hmap_pw
      simpa [rewardToRiskRatio_restrict] using hmap_pw
    have hopt := optimal_plan_of_r2r_threshold (P.restrict (avail 0))
      (hetRemainingBellmanValue_nonneg P K (fun j ↦ avail j.succ)) hmem_sub hpw_sub
    have hvhead_eq : (hetBackwardPass P sortedPairs (K + 1) avail).ret.1 =
        hetRemainingBellmanValue P (K + 1) avail := by
      simp only [hetBackwardPass, TimeM.ret_bind, hscan, TimeM.ret_pure]
      rw [ih_val, ← epochExpectedReward_def,
        ← epochValue_def P (hetRemainingBellmanValue P K (fun j ↦ avail j.succ)) plan0,
        ← hC0_val, epochValue_map_val, hetRemainingBellmanValue_succ]
      refine le_antisymm ?_ ?_
      · exact Finset.le_sup' (f := fun C : EpochPlan { i : ι // i ∈ avail 0 } ↦
          epochValue (P.restrict (avail 0))
            (hetRemainingBellmanValue P K (fun j ↦ avail j.succ)) C.1)
          (Finset.mem_univ C0_sub)
      · exact Finset.sup'_le Finset.univ_nonempty _ fun D _ ↦ hopt D
    refine ⟨hvhead_eq, ?_, ?_⟩
    · intro h
      refine Fin.cases ?_ (fun j ↦ ?_) h
      · rw [hplan0_eq]; exact ⟨hpw0, hmem0⟩
      · rw [htail_eq j]; exact ih_prop j
    · rw [totalExpectedReward_succ]
      have h0_plan : (⟨(hetBackwardPass P sortedPairs (K + 1) avail).ret.2 0,
          hetBackwardPass_nodup P sortedPairs hnodup hγ (K + 1) avail 0⟩ : EpochPlan ι).1 =
          plan0 := hplan0_eq
      have htail_plan : (fun j : Fin K ↦
          (⟨(hetBackwardPass P sortedPairs (K + 1) avail).ret.2 j.succ,
            hetBackwardPass_nodup P sortedPairs hnodup hγ (K + 1) avail j.succ⟩ : EpochPlan ι)) =
          (fun j : Fin K ↦
            ⟨(hetBackwardPass P sortedPairs K (fun k ↦ avail k.succ)).ret.2 j,
              hetBackwardPass_nodup P sortedPairs hnodup hγ K (fun k ↦ avail k.succ) j⟩) := by
        ext j x
        simp [htail_eq j]
      rw [htail_plan, ih_tot, h0_plan, ← epochValue_def]
      have hv_eq : epochValue P (hetRemainingBellmanValue P K (fun j ↦ avail j.succ)) plan0 =
          (hetBackwardPass P sortedPairs (K + 1) avail).ret.1 := by
        simp only [hetBackwardPass, TimeM.ret_bind, TimeM.ret_pure]
        rw [hscan, ih_val, epochValue_def, epochExpectedReward_def]
      rw [hv_eq, hvhead_eq]

/-- Heterogeneous-epoch `TimeM ℕ` solver (Corollary 3, `variants.tex` lines 97–102):
sorts all packages once with `mergeSortTimed` ($O(n \log n)$) and runs `hetBackwardPass` scanning
the sorted list once per epoch ($O(K n)$), returning `[]` immediately when `n = 0`. -/
def solveHetRSPDTimed {ι : Type} [Fintype ι] (P : PackageDeliveryProblem ι)
    (K : ℕ) (avail : Fin K → Finset ι) : TimeM ℕ (Fin K → List ι) :=
  let pkgs := (Finset.univ : Finset ι).toList
  if pkgs.isEmpty then
    pure (fun _ ↦ [])
  else do
    let withRatios ← mapTimed (fun i ↦ (i, rewardToRiskRatio P i)) pkgs
    let sortedPairs ← mergeSortTimed withRatios
      (fun a b ↦ @decide (b.2 ≤ a.2) (Classical.propDecidable _))
    let res ← hetBackwardPass P sortedPairs K avail
    pure res.2

private lemma solveHetRSPDTimed_hetBackwardPass_spec {ι : Type} [Fintype ι]
    (P : PackageDeliveryProblem ι) (K : ℕ) (avail : Fin K → Finset ι)
    (hemp : ((Finset.univ : Finset ι).toList).isEmpty = false) :
    let pkgs := (Finset.univ : Finset ι).toList
    let cmp : (ι × WithTop ℝ) → (ι × WithTop ℝ) → Bool :=
      fun a b ↦ @decide (b.2 ≤ a.2) (Classical.propDecidable _)
    let sortedPairs := (mergeSortTimed (pkgs.map fun i ↦ (i, rewardToRiskRatio P i)) cmp).ret
    (∀ h : Fin K, (solveHetRSPDTimed P K avail).ret h =
      (hetBackwardPass P sortedPairs K avail).ret.2 h) ∧
    (∀ h : Fin K, ((hetBackwardPass P sortedPairs K avail).ret.2 h).Nodup) ∧
    (hetBackwardPass P sortedPairs K avail).ret.1 = hetRemainingBellmanValue P K avail ∧
    (∀ h : Fin K,
      ((hetBackwardPass P sortedPairs K avail).ret.2 h).Pairwise
        (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a) ∧
      (∀ i : ι, i ∈ (hetBackwardPass P sortedPairs K avail).ret.2 h → i ∈ avail h)) ∧
    (∃ hnd : ∀ h : Fin K, ((hetBackwardPass P sortedPairs K avail).ret.2 h).Nodup,
      totalExpectedReward P (fun h ↦ ⟨(hetBackwardPass P sortedPairs K avail).ret.2 h, hnd h⟩) =
        hetRemainingBellmanValue P K avail) := by
  dsimp only
  set pkgs := (Finset.univ : Finset ι).toList
  set cmp : (ι × WithTop ℝ) → (ι × WithTop ℝ) → Bool :=
    fun a b ↦ @decide (b.2 ≤ a.2) (Classical.propDecidable _)
  set sortedPairs := (mergeSortTimed (pkgs.map fun i ↦ (i, rewardToRiskRatio P i)) cmp).ret
  have hperm_pairs : List.Perm sortedPairs (pkgs.map fun i ↦ (i, rewardToRiskRatio P i)) :=
    mergeSortTimed_perm _ _
  have hperm : List.Perm (sortedPairs.map Prod.fst) pkgs := by
    simpa [List.map_map, Function.comp_def] using hperm_pairs.map Prod.fst
  have hnodup : (sortedPairs.map Prod.fst).Nodup :=
    hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hpw : (sortedPairs.map Prod.fst).Pairwise
      (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a) :=
    sortedPairs_pairwise_r2r P pkgs
  have hγ : ∀ p ∈ sortedPairs, p.2 = rewardToRiskRatio P p.1 := by
    intro p hp
    rcases List.mem_map.mp (hperm_pairs.mem_iff.mp hp) with ⟨j, _, rfl⟩
    rfl
  have hspec := hetBackwardPass_spec P sortedPairs hperm hpw hγ K avail
  refine ⟨fun h ↦ ?_, fun h ↦ hetBackwardPass_nodup P sortedPairs hnodup hγ K avail h,
    hspec.1, hspec.2.1, _, hspec.2.2⟩
  have hemp' : ((Finset.univ : Finset ι).toList).isEmpty = false := hemp
  simp only [solveHetRSPDTimed, hemp', Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind,
    TimeM.ret_pure, mapTimed_ret]
  rfl

/-- Duplicate-freeness of every epoch plan produced by `solveHetRSPDTimed`. -/
lemma solveHetRSPDTimed_nodup {ι : Type} [Fintype ι] (P : PackageDeliveryProblem ι)
    (K : ℕ) (avail : Fin K → Finset ι) (h : Fin K) :
    ((solveHetRSPDTimed P K avail).ret h).Nodup := by
  by_cases hemp : ((Finset.univ : Finset ι).toList).isEmpty
  · simp [solveHetRSPDTimed, hemp]
  · have hne := Bool.eq_false_iff.mpr hemp
    have hsp := solveHetRSPDTimed_hetBackwardPass_spec P K avail hne
    rw [hsp.1 h]
    exact hsp.2.1 h

/-- Packages the epoch plan returned by `solveHetRSPDTimed` as an `EpochPlan ι`. -/
def solveHetRSPDTimedPlan {ι : Type} [Fintype ι] (P : PackageDeliveryProblem ι)
    (K : ℕ) (avail : Fin K → Finset ι) (h : Fin K) : EpochPlan ι :=
  ⟨(solveHetRSPDTimed P K avail).ret h, solveHetRSPDTimed_nodup P K avail h⟩

/-- Feasibility of `solveHetRSPDTimed`: every delivery in epoch `h` belongs to `avail h`. -/
theorem solveHetRSPDTimed_mem_avail {ι : Type} [Fintype ι] (P : PackageDeliveryProblem ι)
    (K : ℕ) (avail : Fin K → Finset ι) (h : Fin K) (i : ι)
    (hi : i ∈ (solveHetRSPDTimedPlan P K avail h).1) :
    i ∈ avail h := by
  by_cases hemp : ((Finset.univ : Finset ι).toList).isEmpty
  · simp [solveHetRSPDTimedPlan, solveHetRSPDTimed, hemp] at hi
  · have hne := Bool.eq_false_iff.mpr hemp
    have hsp := solveHetRSPDTimed_hetBackwardPass_spec P K avail hne
    dsimp [solveHetRSPDTimedPlan] at hi
    rw [hsp.1 h] at hi
    exact (hsp.2.2.2.1 h).2 i hi

/-- Ordering of `solveHetRSPDTimed`: every epoch plan is ordered non-increasingly by
`rewardToRiskRatio`. -/
theorem solveHetRSPDTimed_pairwise {ι : Type} [Fintype ι] (P : PackageDeliveryProblem ι)
    (K : ℕ) (avail : Fin K → Finset ι) (h : Fin K) :
    (solveHetRSPDTimedPlan P K avail h).1.Pairwise
      (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a) := by
  by_cases hemp : ((Finset.univ : Finset ι).toList).isEmpty
  · simp [solveHetRSPDTimedPlan, solveHetRSPDTimed, hemp]
  · have hne := Bool.eq_false_iff.mpr hemp
    have hsp := solveHetRSPDTimed_hetBackwardPass_spec P K avail hne
    dsimp [solveHetRSPDTimedPlan]
    rw [hsp.1 h]
    exact (hsp.2.2.2.1 h).1

/-- Global optimality of `solveHetRSPDTimed` (Corollary 3): attains
`hetRemainingBellmanValue P K avail` and maximizes `totalExpectedReward` over all `K`-epoch plans
constrained to `avail h`. -/
theorem solveHetRSPDTimed_optimal {ι : Type} [Fintype ι] (P : PackageDeliveryProblem ι)
    (K : ℕ) (avail : Fin K → Finset ι) :
    totalExpectedReward P (solveHetRSPDTimedPlan P K avail) = hetRemainingBellmanValue P K avail ∧
      ∀ C : Fin K → EpochPlan ι, (∀ h i, i ∈ (C h).1 → i ∈ avail h) →
        totalExpectedReward P C ≤ totalExpectedReward P (solveHetRSPDTimedPlan P K avail) := by
  have heq : totalExpectedReward P (solveHetRSPDTimedPlan P K avail) =
      hetRemainingBellmanValue P K avail := by
    by_cases hemp : ((Finset.univ : Finset ι).toList).isEmpty
    · have hempty : IsEmpty ι := ⟨fun i ↦ by
        have hm : i ∈ (Finset.univ : Finset ι).toList := Finset.mem_toList.mpr (Finset.mem_univ i)
        rw [List.isEmpty_iff.mp hemp] at hm
        simp at hm⟩
      have hplan : solveHetRSPDTimedPlan P K avail = solveHetRSPD P K avail := by
        funext h
        apply Subtype.ext
        exact (List.eq_nil_iff_forall_not_mem.mpr fun a _ ↦ hempty.false a).trans
          (List.eq_nil_iff_forall_not_mem.mpr fun a _ ↦ hempty.false a).symm
      rw [hplan, (solveHetRSPD_optimal P K avail).1]
    · have hne := Bool.eq_false_iff.mpr hemp
      have hsp := solveHetRSPDTimed_hetBackwardPass_spec P K avail hne
      obtain ⟨hnd, htot⟩ := hsp.2.2.2.2
      have hplan_eq : solveHetRSPDTimedPlan P K avail = fun h ↦ ⟨_, hnd h⟩ := by
        funext h
        exact Subtype.ext (hsp.1 h)
      rw [hplan_eq]
      exact htot
  refine ⟨heq, fun C hC ↦ ?_⟩
  rw [heq, ← (solveHetRSPD_optimal P K avail).1]
  exact (solveHetRSPD_optimal P K avail).2 C hC

/-- Exact operation-count upper bound for `solveHetRSPDTimed` (Corollary 3):
`0` when `Fintype.card ι = 0`, and at most `K * n + K + n + n * Nat.clog 2 n` in general. -/
theorem solveHetRSPDTimed_time_le {ι : Type} [Fintype ι] (P : PackageDeliveryProblem ι)
    (K : ℕ) (avail : Fin K → Finset ι) :
    (solveHetRSPDTimed P K avail).time ≤
      if Fintype.card ι = 0 then 0
      else K * Fintype.card ι + K + Fintype.card ι +
        Fintype.card ι * Nat.clog 2 (Fintype.card ι) := by
  unfold solveHetRSPDTimed
  dsimp only
  by_cases hcard0 : Fintype.card ι = 0
  · have hemp : ((Finset.univ : Finset ι).toList).isEmpty = true :=
      List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp
        ((Finset.length_toList _).trans (Finset.card_univ.trans hcard0)))
    simp [hcard0, hemp]
  · have hne : ((Finset.univ : Finset ι).toList).isEmpty = false :=
      Bool.eq_false_iff.mpr fun h ↦
        hcard0 (by
          rw [← Finset.card_univ, ← Finset.length_toList (Finset.univ : Finset ι)]
          exact List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp h))
    simp only [hcard0, hne, ↓reduceIte, Bool.false_eq_true]
    let pkgs := (Finset.univ : Finset ι).toList
    have hpkgs_len : pkgs.length = Fintype.card ι := Finset.length_toList _
    let cmp : (ι × WithTop ℝ) → (ι × WithTop ℝ) → Bool :=
      fun a b ↦ @decide (b.2 ≤ a.2) (Classical.propDecidable _)
    let wr := (mapTimed (fun i ↦ (i, rewardToRiskRatio P i)) pkgs).ret
    have hlen_wr : wr.length = pkgs.length := by simp [wr]
    have h2 : (mergeSortTimed wr cmp).time ≤ pkgs.length * Nat.clog 2 pkgs.length := by
      simpa [hlen_wr] using mergeSortTimed_time wr cmp
    have hlen_sp : (mergeSortTimed wr cmp).ret.length = pkgs.length := by simp [hlen_wr]
    have h3 : (hetBackwardPass P (mergeSortTimed wr cmp).ret K avail).time =
        K * (pkgs.length + 1) := by
      rw [hetBackwardPass_time, hlen_sp]
    simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
    change (mapTimed (fun i ↦ (i, rewardToRiskRatio P i)) pkgs).time +
        ((mergeSortTimed wr cmp).time +
          (hetBackwardPass P (mergeSortTimed wr cmp).ret K avail).time) ≤ _
    rw [mapTimed_time, h3, ← hpkgs_len]
    have : K * (pkgs.length + 1) = K * pkgs.length + K := by ring
    omega

/-- Bundled problem instance for asymptotic complexity quantification of Corollary 3. -/
structure HetRSPDInput where
  /-- Number of epochs $K$. -/
  horizon : ℕ
  /-- Number of packages $n$. -/
  numPackages : ℕ
  /-- Underlying `PackageDeliveryProblem (Fin numPackages)`. -/
  problem : PackageDeliveryProblem (Fin numPackages)
  /-- Epoch-dependent available package subsets $\mathcal{T}_h$. -/
  avail : Fin horizon → Finset (Fin numPackages)

/-- Asymptotic complexity of `solveHetRSPDTimed` (Corollary 3, `variants.tex` lines 97–102):
$K n + O(n \log n)$, proved in `Cslib.CostIsBigO` over `HetRSPDInput`. -/
theorem solveHetRSPDTimed_costIsBigO :
    CostIsBigO Filter.atTop (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) * Real.log p.2)
      (fun x : HetRSPDInput ↦ (x.horizon, x.numPackages))
      (fun x : HetRSPDInput ↦ (solveHetRSPDTimed x.problem x.horizon x.avail).time) := by
  let C : ℝ := 2 + 3 / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_gt_two : 2 < C := by
    dsimp [C]
    linarith [div_pos (by norm_num : (0 : ℝ) < 3) hlog2_pos]
  let f : ℕ × ℕ → ℝ := fun p ↦ C * ((p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) * Real.log p.2) + 1
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    dsimp [f]
    have hK : (p.1 : ℝ) ≤ q.1 := by exact_mod_cast hpq.1
    have hn : (p.2 : ℝ) ≤ q.2 := by exact_mod_cast hpq.2
    have hmul : (p.1 : ℝ) * p.2 ≤ q.1 * q.2 :=
      mul_le_mul hK hn (Nat.cast_nonneg p.2) (Nat.cast_nonneg q.1)
    have hlog : (p.2 : ℝ) * Real.log p.2 ≤ (q.2 : ℝ) * Real.log q.2 := mul_log_monotone hpq.2
    have hC0 : 0 ≤ C := by linarith
    have hmulC : C * ((p.1 : ℝ) * p.2 + p.2 * Real.log p.2) ≤
        C * ((q.1 : ℝ) * q.2 + q.2 * Real.log q.2) :=
      mul_le_mul_of_nonneg_left (add_le_add hmul hlog) hC0
    linarith
  · intro p
    dsimp [f]
    have hnonneg : 0 ≤ (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) * Real.log p.2 :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg p.1) (Nat.cast_nonneg p.2)) (mul_log_nonneg p.2)
    have hC0 : 0 ≤ C := by linarith
    linarith [mul_nonneg hC0 hnonneg]
  · refine Asymptotics.IsBigO.of_bound (C + 1) ?_
    filter_upwards [Filter.eventually_ge_atTop (1, 1)] with p hp
    have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp.1
    have hp2 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp.2
    have hprod1 : (1 : ℝ) ≤ (p.1 : ℝ) * (p.2 : ℝ) := by nlinarith
    have hg_nonneg : 0 ≤ (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) * Real.log p.2 :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg p.1) (Nat.cast_nonneg p.2)) (mul_log_nonneg p.2)
    have hf_nonneg : 0 ≤ f p := by dsimp [f]; nlinarith [hC_gt_two]
    have h1_le : (1 : ℝ) ≤ (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) * Real.log p.2 := by
      have := mul_log_nonneg p.2
      linarith
    rw [Real.norm_of_nonneg hf_nonneg, Real.norm_of_nonneg hg_nonneg]
    dsimp [f]
    linarith
  · intro x
    have htime := solveHetRSPDTimed_time_le x.problem x.horizon x.avail
    rw [Fintype.card_fin] at htime
    by_cases hn0 : x.numPackages = 0
    · simp only [hn0, ↓reduceIte, Nat.le_zero] at htime
      change ((solveHetRSPDTimed x.problem x.horizon x.avail).time : ℝ) ≤
        f (x.horizon, x.numPackages)
      rw [htime]
      dsimp [f]
      have hnonneg : 0 ≤ (x.horizon : ℝ) * (x.numPackages : ℝ) +
          (x.numPackages : ℝ) * Real.log x.numPackages :=
        add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (mul_log_nonneg _)
      have hC0 : 0 ≤ C := by linarith
      simp only [Nat.cast_zero]
      linarith [mul_nonneg hC0 hnonneg]
    · simp only [hn0, ↓reduceIte] at htime
      have hn1 : 1 ≤ x.numPackages := Nat.pos_of_ne_zero hn0
      have hK_le_Kn : (x.horizon : ℝ) ≤ (x.horizon : ℝ) * (x.numPackages : ℝ) := by
        have : (1 : ℝ) ≤ x.numPackages := by exact_mod_cast hn1
        nlinarith [(Nat.cast_nonneg x.horizon : (0 : ℝ) ≤ x.horizon)]
      have hR : ((solveHetRSPDTimed x.problem x.horizon x.avail).time : ℝ) ≤
          (x.horizon : ℝ) * x.numPackages + x.horizon + x.numPackages +
            (x.numPackages : ℝ) * (Nat.clog 2 x.numPackages : ℝ) := by
        exact_mod_cast htime
      refine hR.trans ?_
      dsimp [f]
      by_cases hn2 : 2 ≤ x.numPackages
      · have hlin := linear_le_mul_log_of_two_le hn2
        have hclog := PaperLib.Complexity.cast_clog_two_le_mul_log hn2
        have hmul_clog : (x.numPackages : ℝ) * (Nat.clog 2 x.numPackages : ℝ) ≤
            (2 / Real.log 2) * ((x.numPackages : ℝ) * Real.log x.numPackages) := by
          calc
            (x.numPackages : ℝ) * (Nat.clog 2 x.numPackages : ℝ)
              ≤ (x.numPackages : ℝ) * ((2 / Real.log 2) * Real.log x.numPackages) :=
                mul_le_mul_of_nonneg_left hclog (Nat.cast_nonneg _)
            _ = (2 / Real.log 2) * ((x.numPackages : ℝ) * Real.log x.numPackages) := by ring
        have h3_eq : 1 / Real.log 2 + 2 / Real.log 2 = 3 / Real.log 2 := by ring
        have h3_le_C : 1 / Real.log 2 + 2 / Real.log 2 ≤ C := by dsimp [C]; linarith
        have hKn_part : (x.horizon : ℝ) * x.numPackages + x.horizon ≤
            C * ((x.horizon : ℝ) * x.numPackages) := by
          have : (x.horizon : ℝ) * x.numPackages + x.horizon ≤
              2 * ((x.horizon : ℝ) * x.numPackages) := by linarith
          have hmul : 0 ≤ (x.horizon : ℝ) * x.numPackages :=
            mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          nlinarith [hC_gt_two]
        have hn_part : (x.numPackages : ℝ) +
            (x.numPackages : ℝ) * (Nat.clog 2 x.numPackages : ℝ) ≤
            C * ((x.numPackages : ℝ) * Real.log x.numPackages) := by
          calc
            (x.numPackages : ℝ) + (x.numPackages : ℝ) * (Nat.clog 2 x.numPackages : ℝ)
              ≤ (1 / Real.log 2 + 2 / Real.log 2) *
                  ((x.numPackages : ℝ) * Real.log x.numPackages) := by linarith
            _ ≤ C * ((x.numPackages : ℝ) * Real.log x.numPackages) :=
                mul_le_mul_of_nonneg_right h3_le_C (mul_log_nonneg x.numPackages)
        linarith
      · have hn_eq1 : x.numPackages = 1 := by omega
        rw [hn_eq1]
        have hclog1 : Nat.clog 2 1 = 0 := by decide
        rw [hclog1]
        simp only [Nat.cast_one, mul_one, Real.log_one, mul_zero, Nat.cast_zero, add_zero]
        nlinarith [hC_gt_two, (Nat.cast_nonneg x.horizon : (0 : ℝ) ≤ x.horizon)]

end HetRSPDTimed

/-! ### Corollary 5: Linear-Time Infinite-Horizon Solver (`O(n)`) -/

section IHRSPDTimed

private def maxR2RScanAux {ι : Type} (P : PackageDeliveryProblem ι) :
    ι → WithTop ℝ → List ι → TimeM ℕ (ι × WithTop ℝ)
  | best, bestR, [] => pure (best, bestR)
  | best, bestR, i :: rest => do
    TimeM.tick 1
    let ri := rewardToRiskRatio P i
    if @decide (bestR < ri) (Classical.propDecidable _) then
      maxR2RScanAux P i ri rest
    else
      maxR2RScanAux P best bestR rest

private lemma maxR2RScanAux_spec {ι : Type} (P : PackageDeliveryProblem ι)
    (best : ι) (bestR : WithTop ℝ) (hbest : bestR = rewardToRiskRatio P best)
    (rest : List ι) :
    let res := (maxR2RScanAux P best bestR rest).ret
    res.2 = rewardToRiskRatio P res.1 ∧
      rewardToRiskRatio P best ≤ res.2 ∧
      (∀ i ∈ rest, rewardToRiskRatio P i ≤ res.2) := by
  induction rest generalizing best bestR with
  | nil =>
    simp [maxR2RScanAux, hbest]
  | cons i rest ih =>
    simp only [maxR2RScanAux, TimeM.ret_bind]
    split_ifs with hlt
    · simp only [@decide_eq_true_eq _ (Classical.propDecidable _)] at hlt
      obtain ⟨h1, h2, h3⟩ := ih i (rewardToRiskRatio P i) rfl
      refine ⟨h1, ?_, fun j hj ↦ ?_⟩
      · rw [← hbest]; exact hlt.le.trans h2
      · rcases List.mem_cons.mp hj with rfl | hj'
        · exact h2
        · exact h3 j hj'
    · simp only [@decide_eq_true_eq _ (Classical.propDecidable _), not_lt] at hlt
      obtain ⟨h1, h2, h3⟩ := ih best bestR hbest
      refine ⟨h1, h2, fun j hj ↦ ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj'
      · rw [hbest] at hlt
        exact hlt.trans h2
      · exact h3 j hj'

private lemma maxR2RScanAux_time {ι : Type} (P : PackageDeliveryProblem ι)
    (best : ι) (bestR : WithTop ℝ) (rest : List ι) :
    (maxR2RScanAux P best bestR rest).time = rest.length := by
  induction rest generalizing best bestR with
  | nil => rfl
  | cons i rest ih =>
    simp only [maxR2RScanAux, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs <;> simp only [ih] <;> omega

/-- Linear-time `TimeM ℕ` implementation of the threshold-gated `IHRSPD` solver (`variants.tex`
lines 284–289): finds the maximum-ratio package in one linear pass and compares against
`P.failureCost`. -/
def solveIHRSPDTimed {ι : Type} [Fintype ι] (P : PackageDeliveryProblem ι) :
    TimeM ℕ (EpochPlan ι) :=
  match (Finset.univ : Finset ι).toList with
  | [] => pure (emptyEpochPlan ι)
  | head :: tail => do
    TimeM.tick 1
    let (best, bestR) ← maxR2RScanAux P head (rewardToRiskRatio P head) tail
    TimeM.tick 1
    if @decide ((P.failureCost : WithTop ℝ) < bestR) (Classical.propDecidable _) then
      pure (singletonEpochPlan best)
    else
      pure (emptyEpochPlan ι)

/-- Exact infinite-horizon expected reward achieved by `(solveIHRSPDTimed P).ret` under strict
riskiness: `max 0 (rewardToRiskRatioReal P (maxR2RPackage P) - P.failureCost)`. -/
theorem ihrExpectedReward_solveIHRSPDTimed {ι : Type} [Fintype ι] [Nonempty ι]
    (P : PackageDeliveryProblem ι) (hP : P.IsStrictlyRisky) :
    ihrExpectedReward P (fun _ ↦ (solveIHRSPDTimed P).ret) =
      max 0 (rewardToRiskRatioReal P (maxR2RPackage P) - P.failureCost) := by
  unfold solveIHRSPDTimed
  cases hlist : (Finset.univ : Finset ι).toList with
  | nil =>
    exfalso
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hm : i₀ ∈ (Finset.univ : Finset ι).toList := Finset.mem_toList.mpr (Finset.mem_univ i₀)
    rw [hlist] at hm
    simp at hm
  | cons head tail =>
    have hspec := maxR2RScanAux_spec P head (rewardToRiskRatio P head) rfl tail
    dsimp only at hspec
    obtain ⟨hres_eq, hhead_le, htail_le⟩ := hspec
    set best := (maxR2RScanAux P head (rewardToRiskRatio P head) tail).ret.1
    set bestR := (maxR2RScanAux P head (rewardToRiskRatio P head) tail).ret.2
    have hall : ∀ i : ι, rewardToRiskRatio P i ≤ bestR := fun i ↦ by
      have hm : i ∈ (Finset.univ : Finset ι).toList := Finset.mem_toList.mpr (Finset.mem_univ i)
      rw [hlist, List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact hhead_le
      · exact htail_le i hm'
    have hmax_eq : bestR = rewardToRiskRatio P (maxR2RPackage P) :=
      le_antisymm (by rw [hres_eq]; exact rewardToRiskRatio_le_maxR2RPackage P best)
        (hall (maxR2RPackage P))
    have hbestR_coe : bestR = (rewardToRiskRatioReal P (maxR2RPackage P) : WithTop ℝ) := by
      rw [hmax_eq, rewardToRiskRatio_coe_of_lt_one P (hP (maxR2RPackage P))]
    have hbest_real : rewardToRiskRatioReal P best =
        rewardToRiskRatioReal P (maxR2RPackage P) := by
      have h1 : rewardToRiskRatio P best = rewardToRiskRatio P (maxR2RPackage P) :=
        hres_eq.symm.trans hmax_eq
      rw [rewardToRiskRatio_coe_of_lt_one P (hP best),
        rewardToRiskRatio_coe_of_lt_one P (hP (maxR2RPackage P)), WithTop.coe_eq_coe] at h1
      exact h1
    simp only [TimeM.ret_bind]
    change ihrExpectedReward P (fun _ ↦
      (if @decide ((P.failureCost : WithTop ℝ) < bestR) (Classical.propDecidable _) then
        (pure (singletonEpochPlan best) : TimeM ℕ (EpochPlan ι))
      else pure (emptyEpochPlan ι)).ret) = _
    split_ifs with hlt
    · simp only [@decide_eq_true_eq _ (Classical.propDecidable _)] at hlt
      rw [hbestR_coe, WithTop.coe_lt_coe] at hlt
      have hsurv : epochSurvProb P (singletonEpochPlan best).1 < 1 :=
        epochSurvProb_lt_one_of_ne_nil P hP (by simp)
      simp only [TimeM.ret_pure]
      rw [ihrExpectedReward_const_eq_epochRiskRatio P hsurv, singletonEpochPlan_val,
        epochRiskRatio_singleton P (hP best), hbest_real, max_eq_right (by linarith)]
    · simp only [@decide_eq_true_eq _ (Classical.propDecidable _), not_lt] at hlt
      rw [hbestR_coe, WithTop.coe_le_coe] at hlt
      simp only [TimeM.ret_pure]
      rw [ihrExpectedReward_const_empty, max_eq_left (by linarith)]

/-- Global infinite-horizon optimality of `solveIHRSPDTimed` over all (possibly non-stationary)
infinite-horizon plans. -/
theorem solveIHRSPDTimed_optimal {ι : Type} [Fintype ι] [Nonempty ι]
    (P : PackageDeliveryProblem ι) (hP : P.IsStrictlyRisky) :
    ∀ C : ℕ → EpochPlan ι,
      ihrExpectedReward P C ≤ ihrExpectedReward P (fun _ ↦ (solveIHRSPDTimed P).ret) := by
  intro C
  rw [ihrExpectedReward_solveIHRSPDTimed P hP, ← ihrExpectedReward_solveIHRSPD P hP]
  exact solveIHRSPD_optimal P hP C

/-- Exact linear operation-count bound for `solveIHRSPDTimed`: at most `Fintype.card ι + 1`
operations. -/
theorem solveIHRSPDTimed_time_le {ι : Type} [Fintype ι] (P : PackageDeliveryProblem ι) :
    (solveIHRSPDTimed P).time ≤ Fintype.card ι + 1 := by
  unfold solveIHRSPDTimed
  cases hlist : (Finset.univ : Finset ι).toList with
  | nil => simp
  | cons head tail =>
    have hlen : tail.length + 1 = Fintype.card ι := by
      have h := Finset.length_toList (Finset.univ : Finset ι)
      rw [hlist, List.length_cons] at h
      exact h
    have htime := maxR2RScanAux_time P head (rewardToRiskRatio P head) tail
    simp only [TimeM.time_bind, TimeM.time_tick, htime]
    split_ifs <;> simp <;> omega

/-- Bundled problem instance for asymptotic complexity quantification of `solveIHRSPDTimed`. -/
structure IHRSPDInput where
  /-- Package count minus one (`n = sizeMinusOne + 1 ≥ 1`). -/
  sizeMinusOne : ℕ
  /-- Underlying `PackageDeliveryProblem (Fin (sizeMinusOne + 1))`. -/
  problem : PackageDeliveryProblem (Fin (sizeMinusOne + 1))

/-- Asymptotic complexity of `solveIHRSPDTimed` (`variants.tex` line 289): `O(n)` in
`Cslib.CostIsBigO`. -/
theorem solveIHRSPDTimed_costIsBigO :
    CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun x : IHRSPDInput ↦ x.sizeMinusOne + 1)
      (fun x : IHRSPDInput ↦ (solveIHRSPDTimed x.problem).time) := by
  refine CostIsBigO.of_le_add_mul 1 1 fun x ↦ ?_
  have h := solveIHRSPDTimed_time_le x.problem
  rw [Fintype.card_fin] at h
  omega

end IHRSPDTimed

end Papers.arxiv_2110_09917

end
end
