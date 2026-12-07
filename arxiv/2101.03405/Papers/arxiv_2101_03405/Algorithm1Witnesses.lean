module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheyda Zarandi, Hina Tabassum, "Delay
   Minimization in Sliced Multi-Cell Mobile Edge Computing (MEC) Systems", arXiv:2101.03405
   (v1), https://arxiv.org/abs/2101.03405. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2101_03405.Algorithm1
public import Papers.arxiv_2101_03405.AugmentedLagrangian
public import Papers.arxiv_2101_03405.Convexification
public import Papers.arxiv_2101_03405.Decomposition
public import Papers.arxiv_2101_03405.Defs

import PaperLib.Optimization.Fractional.ConvexSurrogates
import PaperLib.Optimization.Fractional.RatioQuadTransform
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 and Augmented Lagrangian Non-Vacuity Witnesses

Concrete 2-cell, 2-subchannel, 2-slice, 2-user joint non-vacuity witnesses for the Augmented
Lagrangian, inner `P2` MM and ALM+MM descent/convergence theorems, outer alternating optimization,
and full Algorithm 1 loop formalized in `Papers.arxiv_2101_03405.Algorithm1`.

## Main declarations

- `exists_augLag_and_alternating_witness`: joint witness for `IsActiveOffloadingPair`,
  `AugLagMultipliers.IsNonneg`, `augLagFun_zero_eq_delaySurrogate_of_feasible`,
  `augLagMultiplierUpdate_isNonneg`, and strict `P1` descent.
- `exists_active_outer_alternating_witness`: joint witness for `outer_alternating_step_le`,
  `outer_alternating_antitone`, and `outer_alternating_tendsto` on `net.p1FeasibleSet` and
  `net.p2FeasibleSet`.
- `exists_algorithm1_witness`: joint witness for `algorithm1_step_le`, `algorithm1_antitone`, and
  `algorithm1_tendsto` over the non-fixed-`X` continuous feasible set
  `net.continuousRelaxedFeasibleSet` with finite `IsInnerAlmMmChain`.
- `exists_p2_mm_witness`: joint witness on a non-degenerate continuum feasible box `C` for
  `p2_mm_step_le`, `p2_mm_antitone`, and `p2_mm_tendsto`.
- `exists_p2_alm_mm_witness`: joint witness on a non-degenerate continuum feasible box with full
  4D subchannel hypercube `X ∈ [0, 1]^(2×2)` and active nonzero dual fixed point for
  `p2_alm_mm_step_le`, `p2_alm_mm_antitone`, and `p2_alm_mm_tendsto`.
-/

public section

namespace Papers.arxiv_2101_03405

section Witness

private lemma isWellFormed_twoCell {fLoc capStor hOff pMax bwQ cpuQ : ℝ}
    (hfLoc : 0 < fLoc) (hCap : 0 < capStor) (hHo : 0 ≤ hOff)
    (hpMax : 0 ≤ pMax) (hBw : 0 ≤ bwQ) (hCpu : 0 ≤ cpuQ) :
    (⟨1, 1, fun u ↦ u, fun u ↦ u, fun _ _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ fLoc,
      fun _ ↦ 1, fun _ ↦ capStor, fun m j ↦ if m = j then 0 else hOff, fun _ ↦ pMax,
      fun _ ↦ bwQ, fun _ ↦ cpuQ, fun _ ↦ 1, fun _ ↦ 1⟩ : MECNetwork 2 2 2 2).IsWellFormed := by
  refine ⟨by norm_num, by norm_num, fun _ _ _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ hfLoc, fun _ ↦ by norm_num, fun _ ↦ hCap,
    fun m j ↦ ?_, fun _ ↦ hpMax, fun _ ↦ hBw, fun _ ↦ hCpu, fun _ ↦ by norm_num⟩
  dsimp only
  split_ifs
  · exact le_rfl
  · exact hHo

/-- Concrete 2-cell, 2-subchannel, 2-slice, 2-user active-offloading witness demonstrating joint
non-vacuity of `IsActiveOffloadingPair`, `AugLagMultipliers.IsNonneg`,
`augLagFun_zero_eq_delaySurrogate_of_feasible`, `augLagMultiplierUpdate_isNonneg`, and strict
objective descent in `P1` under `exists_isMinOn_p1`. -/
theorem exists_augLag_and_alternating_witness :
    ∃ (net : MECNetwork 2 2 2 2) (alloc : RadioComputeAlloc 2 2 2)
      (y0 y1 : OffloadingPlan 2 2) (mult : AugLagMultipliers 2 2 2 2),
      net.IsWellFormed ∧
      net.IsContinuousRelaxedFeasible alloc ∧
      net.IsOffloadingFeasible y0 ∧
      net.IsOffloadingFeasible y1 ∧
      net.IsActiveOffloadingPair alloc y0 ∧
      net.IsActiveOffloadingPair alloc y1 ∧
      (∀ u, 0 < net.powerUserRate alloc.power u) ∧
      (∀ u j, 0 < alloc.cpuFreq u j) ∧
      0 < y1.edgeFrac 0 0 ∧
      (mult.IsNonneg ∧ 0 < mult.c3Mult 0) ∧
      (net.augLagMultiplierUpdate mult 2 alloc).IsNonneg ∧
      net.augLagFun y1 (net.p2QuadAux alloc.power) (net.rateSurrogateAux alloc.power) 0 2
        alloc = net.powerWeightedDelay y1 alloc.power alloc.cpuFreq ∧
      net.weightedDelayDeviation alloc y1 < net.weightedDelayDeviation alloc y0 := by
  let net : MECNetwork 2 2 2 2 := ⟨1, 1, fun u ↦ u, fun u ↦ u, fun _ _ _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 2, fun m j ↦ if m = j then 0 else 1, fun _ ↦ 2,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
  let alloc : RadioComputeAlloc 2 2 2 :=
    ⟨fun u n ↦ if u = n then 1 else 0, fun u n ↦ if u = n then 1 else 0,
      fun _ _ ↦ 1⟩
  let y0 : OffloadingPlan 2 2 := ⟨fun _ ↦ 0, fun u j ↦ if u = j then 1 else 0⟩
  let y1 : OffloadingPlan 2 2 := ⟨fun _ ↦ 1 / 2, fun u j ↦ if u = j then 1 / 2 else 0⟩
  let mult : AugLagMultipliers 2 2 2 2 := ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ 1,
    fun _ _ ↦ 1, fun _ _ ↦ 1⟩
  have hNet : net.IsWellFormed :=
    isWellFormed_twoCell (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hCard : ∀ k : Fin 2, (Finset.univ.filter fun u : Fin 2 ↦ u = k).card = 1 := by decide
  have hDec : net.IsDecoupledRadioComputeFeasible alloc := by
    rw [isDecoupledRadioComputeFeasible_iff]
    refine ⟨fun j n ↦ ?_, fun u n ↦ ?_, fun u ↦ ?_, fun u n ↦ ?_, fun k ↦ ?_, fun k ↦ ?_,
      fun u j ↦ ?_⟩
    · fin_cases j <;> fin_cases n <;> simp [net, alloc, cellUsers_def]
    · fin_cases u <;> fin_cases n <;> simp [alloc, Optimization.isBinary_iff]
    · fin_cases u <;> simp [net, alloc]
    · fin_cases u <;> fin_cases n <;> simp [alloc, net]
    · simp [net, alloc, sliceUsers_def, hCard k]; norm_num
    · simp [net, alloc, sliceUsers_def, totalEdgeCpu_def, hCard k]
    · fin_cases u <;> fin_cases j <;> simp [alloc]
  have hCont : net.IsContinuousRelaxedFeasible alloc :=
    (isDecoupledRadioComputeFeasible_iff_continuousRelaxed net alloc).mp hDec
  have hy0 : net.IsOffloadingFeasible y0 := by
    rw [isOffloadingFeasible_iff]
    refine ⟨fun u ↦ by fin_cases u <;> simp [net, y0],
      fun j ↦ by fin_cases j <;> simp [net, y0],
      fun u ↦ by fin_cases u <;> simp [y0],
      fun _ ↦ by simp [y0],
      fun u j ↦ by fin_cases u <;> fin_cases j <;> simp [y0]⟩
  have hy1 : net.IsOffloadingFeasible y1 := by
    rw [isOffloadingFeasible_iff]
    refine ⟨fun u ↦ by norm_num [net, y1],
      fun j ↦ by rw [Fin.sum_univ_two]; fin_cases j <;> norm_num [net, y1],
      fun u ↦ by rw [Fin.sum_univ_two]; fin_cases u <;> norm_num [y1],
      fun _ ↦ by norm_num [y1],
      fun u j ↦ by fin_cases u <;> fin_cases j <;> norm_num [y1]⟩
  have hUserRate : ∀ u : Fin 2, net.userDataRate alloc u = 1 := by
    intro u
    have hlog : Real.logb 2 (1 + 1) = 1 := by
      rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.logb_self_eq_one one_lt_two]
    rw [userDataRate_apply, Fin.sum_univ_two]
    fin_cases u <;> simp [subchannelRate_apply, interCellInterference_apply, cellUsers_def,
      net, alloc, hlog]
  have hCpuPos : ∀ u j : Fin 2, 0 < alloc.cpuFreq u j := fun _ _ ↦ by norm_num [alloc]
  have hAct0 : net.IsActiveOffloadingPair alloc y0 :=
    ⟨fun u _ ↦ by rw [hUserRate u]; norm_num, fun u j _ ↦ hCpuPos u j⟩
  have hAct1 : net.IsActiveOffloadingPair alloc y1 :=
    ⟨fun u _ ↦ by rw [hUserRate u]; norm_num, fun u j _ ↦ hCpuPos u j⟩
  have hMult : mult.IsNonneg := by simp [isNonneg_iff, mult]
  have hMultPos : 0 < mult.c3Mult 0 := by norm_num [mult]
  have hEdgePos : 0 < y1.edgeFrac 0 0 := by norm_num [y1]
  have hP : ∀ u n : Fin 2, 0 ≤ alloc.power u n :=
    fun u n ↦ (hCont.2.2.2.2.1 u n).1
  have hRate : ∀ u : Fin 2, 0 < net.powerUserRate alloc.power u := fun u ↦
    powerUserRate_pos_of_subchannelRate_pos hNet hP
      (powerSubchannelRate_pos_of_pos hNet hP (n := u) (by simp [alloc]) (by simp [net]))
  have hZeroEq : net.augLagFun y1 (net.p2QuadAux alloc.power)
      (net.rateSurrogateAux alloc.power) 0 2 alloc =
      net.powerWeightedDelay y1 alloc.power alloc.cpuFreq := by
    rw [augLagFun_zero_eq_delaySurrogate_of_feasible y1 _ _ (by norm_num) hCont,
      delaySurrogate_aux_eq hNet y1 hP alloc.cpuFreq hRate]
  have hDesc : net.weightedDelayDeviation alloc y1 < net.weightedDelayDeviation alloc y0 := by
    have hVal1 : net.weightedDelayDeviation alloc y1 = 1 := by
      rw [weightedDelayDeviation_eq_sum_users, Fin.sum_univ_two]
      simp [net, y1, alloc, totalUserDelay_apply, localDelay_apply, edgeDelay_apply,
        commDelay_apply, offloadedBits_apply, handoffDelaySum_apply, offloadCompDelay_apply]
      norm_num
    have hVal0 : net.weightedDelayDeviation alloc y0 = 2 := by
      rw [weightedDelayDeviation_eq_sum_users, Fin.sum_univ_two]
      simp [net, y0, alloc, totalUserDelay_apply, localDelay_apply, edgeDelay_apply,
        commDelay_apply, offloadedBits_apply, handoffDelaySum_apply, offloadCompDelay_apply]
      norm_num
    linarith
  exact ⟨net, alloc, y0, y1, mult, hNet, hCont, hy0, hy1, hAct0, hAct1, hRate, hCpuPos,
    hEdgePos, ⟨hMult, hMultPos⟩, augLagMultiplierUpdate_isNonneg net mult 2 alloc, hZeroEq, hDesc⟩

private lemma mul_le_ineqAugLagTerm {ψ μ g : ℝ} (hψ : 0 < ψ) (hμ : 0 ≤ μ) :
    μ * g ≤ Optimization.ineqAugLagTerm ψ μ g := by
  by_cases h : μ + ψ * g ≤ 0
  · rw [Optimization.ineqAugLagTerm_def, max_eq_left h]
    have h2 : μ + 2 * ψ * g ≤ 0 := by linarith
    have hnum : 0 ≤ μ * -(μ + 2 * ψ * g) := mul_nonneg hμ (neg_nonneg.mpr h2)
    have hden : (0 : ℝ) < 2 * ψ := by positivity
    have hdiff : 0 ≤ (0 ^ 2 - μ ^ 2) / (2 * ψ) - μ * g := by
      have : (0 ^ 2 - μ ^ 2) / (2 * ψ) - μ * g = μ * -(μ + 2 * ψ * g) / (2 * ψ) := by
        field_simp; ring
      rw [this]
      exact div_nonneg hnum hden.le
    linarith
  · rw [Optimization.ineqAugLagTerm_eq_of_add_mul_nonneg hψ (le_of_not_ge h)]
    have hsq : 0 ≤ ψ / 2 * g ^ 2 := by positivity
    linarith

private noncomputable def alg1TwoCellNet : MECNetwork 2 2 2 2 :=
  ⟨1, 1, fun u ↦ u, fun u ↦ u, fun _ _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1 / 10,
    fun _ ↦ 1, fun _ ↦ 1 / 2, fun m j ↦ if m = j then 0 else 10, fun _ ↦ 1, fun _ ↦ 1 / 4,
    fun _ ↦ 1 / 2, fun _ ↦ 1, fun _ ↦ 1⟩

private noncomputable def alg1TwoCellAlloc₀ : RadioComputeAlloc 2 2 2 :=
  ⟨fun u n ↦ if u = n then 1 else 0, fun u n ↦ if u = n then 1 else 0, fun _ _ ↦ 1 / 4⟩

private noncomputable def alg1TwoCellAlloc₁ : RadioComputeAlloc 2 2 2 :=
  ⟨fun u n ↦ if u = n then 1 else 0, fun u n ↦ if u = n then 1 else 0,
    fun u j ↦ if u = j then 1 / 2 else 0⟩

private noncomputable def alg1TwoCellY₀ : OffloadingPlan 2 2 :=
  ⟨fun _ ↦ 3 / 4, fun u j ↦ if u = j then 1 / 4 else 0⟩

private noncomputable def alg1TwoCellY₁ : OffloadingPlan 2 2 :=
  ⟨fun _ ↦ 1 / 2, fun u j ↦ if u = j then 1 / 2 else 0⟩

private lemma alg1TwoCellRateCpuLe (hNet : alg1TwoCellNet.IsWellFormed)
    (hSlice : ∀ k : Fin 2, alg1TwoCellNet.sliceUsers k = {k})
    (hTotCpu : alg1TwoCellNet.totalEdgeCpu = 1)
    {a : RadioComputeAlloc 2 2 2} (hA : alg1TwoCellNet.IsRadioComputeFeasible a) (u : Fin 2) :
    alg1TwoCellNet.userDataRate a u ≤ 1 ∧ a.cpuFreq u u ≤ 1 / 2 := by
  have hSubLe : ∀ n : Fin 2, alg1TwoCellNet.subchannelRate a u n ≤ a.subchannel u n := by
    intro n
    rw [subchannelRate_apply]
    rcases hA.2.1 u n with hx0 | hx1
    · simp [hx0]
    · have hPowLe : a.power u n ≤ 1 := by
        have hTerm := Finset.single_le_sum (fun n' _ ↦
          mul_nonneg (hA.subchannel_nonneg u n') (hA.power_nonneg u n')) (Finset.mem_univ n)
        rw [hx1, one_mul] at hTerm
        have hMax : alg1TwoCellNet.maxPower u = 1 := rfl
        linarith [(hA.2.2.1 u).2]
      have hIntNn : 0 ≤ alg1TwoCellNet.interCellInterference a u n :=
        interCellInterference_nonneg hNet hA u n
      have hPowNn : 0 ≤ a.power u n := hA.power_nonneg u n
      have hNoise : alg1TwoCellNet.noisePower = 1 := rfl
      have hGain : alg1TwoCellNet.channelGain u (alg1TwoCellNet.assignedServer u) n = 1 := rfl
      have hFracLe : a.subchannel u n * a.power u n *
          alg1TwoCellNet.channelGain u (alg1TwoCellNet.assignedServer u) n /
          (alg1TwoCellNet.noisePower + alg1TwoCellNet.interCellInterference a u n) ≤ 1 := by
        rw [hx1, one_mul, hGain, mul_one, div_le_one (by linarith)]; linarith
      have hArgPos : 0 < 1 + a.subchannel u n * a.power u n *
          alg1TwoCellNet.channelGain u (alg1TwoCellNet.assignedServer u) n /
          (alg1TwoCellNet.noisePower + alg1TwoCellNet.interCellInterference a u n) := by
        rw [hx1, hGain]; have : 0 ≤ a.power u n := hPowNn; positivity
      have hLogLe : Real.logb 2 (1 + a.subchannel u n * a.power u n *
            alg1TwoCellNet.channelGain u (alg1TwoCellNet.assignedServer u) n /
            (alg1TwoCellNet.noisePower + alg1TwoCellNet.interCellInterference a u n)) ≤ 1 :=
        (Real.logb_le_logb_of_le one_lt_two hArgPos (by linarith)).trans_eq
          (Real.logb_self_eq_one one_lt_two)
      have hBw : alg1TwoCellNet.bandwidth = 1 := rfl
      rw [hBw, one_mul]; exact hLogLe.trans_eq hx1.symm
  have hC6 := hA.2.2.2.2.1 u
  rw [hSlice u, Finset.sum_singleton] at hC6
  have hQ6 : alg1TwoCellNet.sliceBwQuota u * ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 1 := by
    norm_num [alg1TwoCellNet]
  have hC7 := hA.2.2.2.2.2.1 u
  rw [hSlice u, Finset.sum_singleton, hTotCpu] at hC7
  have hQ7 : alg1TwoCellNet.sliceCpuQuota u * 1 = 1 / 2 := by norm_num [alg1TwoCellNet]
  refine ⟨?_, (Finset.single_le_sum (fun j _ ↦ hA.cpuFreq_nonneg u j) (Finset.mem_univ u)).trans
    (hQ7 ▸ hC7)⟩
  rw [userDataRate_apply]; exact (Finset.sum_le_sum fun n _ ↦ hSubLe n).trans (hQ6 ▸ hC6)

private lemma alg1TwoCellSetup :
    let net := alg1TwoCellNet
    let alloc : ℕ → RadioComputeAlloc 2 2 2 :=
      fun m ↦ if m = 0 then alg1TwoCellAlloc₀ else alg1TwoCellAlloc₁
    let y : ℕ → OffloadingPlan 2 2 := fun m ↦ if m = 0 then alg1TwoCellY₀ else alg1TwoCellY₁
    net.IsWellFormed ∧
    net.IsContinuousRelaxedFeasible alg1TwoCellAlloc₀ ∧
    net.IsContinuousRelaxedFeasible alg1TwoCellAlloc₁ ∧
    (∀ m, (alloc m, y m) ∈ net.problemFeasibleSet) ∧
    (∀ m, (alloc m, y (m + 1)) ∈ net.problemFeasibleSet) ∧
    (∀ m, IsMinOn (fun y' ↦ net.weightedDelayDeviation (alloc m) y')
      (net.p1FeasibleSet (alloc m)) (y (m + 1))) ∧
    (∀ m, IsMinOn (fun alloc' ↦ net.weightedDelayDeviation alloc' (y (m + 1)))
      (net.p2FeasibleSet (y (m + 1))) (alloc (m + 1))) ∧
    (∀ m, 0 < (y m).edgeFrac 0 0) ∧
    net.weightedDelayDeviation (alloc 0) (y 1) < net.weightedDelayDeviation (alloc 0) (y 0) ∧
    net.weightedDelayDeviation (alloc 1) (y 1) < net.weightedDelayDeviation (alloc 0) (y 1) ∧
    (∀ u : Fin 2, net.powerUserRate alg1TwoCellAlloc₁.power u = 1) ∧
    (∀ q : RadioComputeAlloc 2 2 2, net.IsRadioComputeFeasible q →
      ∀ u : Fin 2, net.userDataRate q u ≤ 1 ∧ q.cpuFreq u u ≤ 1 / 2) := by
  let net := alg1TwoCellNet; let alloc₀ := alg1TwoCellAlloc₀; let alloc₁ := alg1TwoCellAlloc₁
  let y₀ := alg1TwoCellY₀; let y₁ := alg1TwoCellY₁
  let alloc : ℕ → RadioComputeAlloc 2 2 2 := fun m ↦ if m = 0 then alloc₀ else alloc₁
  let y : ℕ → OffloadingPlan 2 2 := fun m ↦ if m = 0 then y₀ else y₁
  have hNet : net.IsWellFormed :=
    isWellFormed_twoCell (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hSlice : ∀ k : Fin 2, net.sliceUsers k = {k} := fun k ↦ by
    ext u; simp [net, alg1TwoCellNet, mem_sliceUsers_iff]
  have hCell : ∀ j : Fin 2, net.cellUsers j = {j} := fun j ↦ by
    ext u; simp [net, alg1TwoCellNet, mem_cellUsers_iff]
  have hTotCpu : net.totalEdgeCpu = 1 := by
    rw [totalEdgeCpu_def, Fin.sum_univ_two]; norm_num [net, alg1TwoCellNet]
  have hCont₀ : net.IsContinuousRelaxedFeasible alloc₀ := by
    rw [isContinuousRelaxedFeasible_iff]
    refine ⟨fun j n ↦ by rw [hCell j, Finset.sum_singleton]; fin_cases j <;> fin_cases n <;>
        norm_num [alloc₀, alg1TwoCellAlloc₀],
      fun u n ↦ by fin_cases u <;> fin_cases n <;> norm_num [alloc₀, alg1TwoCellAlloc₀],
      fun u n ↦ by fin_cases u <;> fin_cases n <;> norm_num [alloc₀, alg1TwoCellAlloc₀],
      fun u ↦ by rw [Fin.sum_univ_two]; fin_cases u <;> norm_num [net, alg1TwoCellNet, alloc₀,
        alg1TwoCellAlloc₀],
      fun u n ↦ by fin_cases u <;> fin_cases n <;> norm_num [net, alg1TwoCellNet, alloc₀,
        alg1TwoCellAlloc₀],
      fun k ↦ by rw [hSlice k, Finset.sum_singleton, Fin.sum_univ_two]; fin_cases k <;>
        norm_num [net, alg1TwoCellNet, alloc₀, alg1TwoCellAlloc₀],
      fun k ↦ by rw [hSlice k, Finset.sum_singleton, Fin.sum_univ_two, hTotCpu]; fin_cases k <;>
        norm_num [net, alg1TwoCellNet, alloc₀, alg1TwoCellAlloc₀],
      fun _ _ ↦ by norm_num [alloc₀, alg1TwoCellAlloc₀]⟩
  have hCont₁ : net.IsContinuousRelaxedFeasible alloc₁ := by
    rw [isContinuousRelaxedFeasible_iff]
    refine ⟨fun j n ↦ by rw [hCell j, Finset.sum_singleton]; fin_cases j <;> fin_cases n <;>
        norm_num [alloc₁, alg1TwoCellAlloc₁],
      fun u n ↦ by fin_cases u <;> fin_cases n <;> norm_num [alloc₁, alg1TwoCellAlloc₁],
      fun u n ↦ by fin_cases u <;> fin_cases n <;> norm_num [alloc₁, alg1TwoCellAlloc₁],
      fun u ↦ by rw [Fin.sum_univ_two]; fin_cases u <;> norm_num [net, alg1TwoCellNet, alloc₁,
        alg1TwoCellAlloc₁],
      fun u n ↦ by fin_cases u <;> fin_cases n <;> norm_num [net, alg1TwoCellNet, alloc₁,
        alg1TwoCellAlloc₁],
      fun k ↦ by rw [hSlice k, Finset.sum_singleton, Fin.sum_univ_two]; fin_cases k <;>
        norm_num [net, alg1TwoCellNet, alloc₁, alg1TwoCellAlloc₁],
      fun k ↦ by rw [hSlice k, Finset.sum_singleton, Fin.sum_univ_two, hTotCpu]; fin_cases k <;>
        norm_num [net, alg1TwoCellNet, alloc₁, alg1TwoCellAlloc₁],
      fun u j ↦ by fin_cases u <;> fin_cases j <;> norm_num [alloc₁, alg1TwoCellAlloc₁]⟩
  have hAlloc₀ := ((isDecoupledRadioComputeFeasible_iff_continuousRelaxed net alloc₀).mpr hCont₀
    ).toRadioComputeFeasible
  have hAlloc₁ := ((isDecoupledRadioComputeFeasible_iff_continuousRelaxed net alloc₁).mpr hCont₁
    ).toRadioComputeFeasible
  have hy₀ : net.IsOffloadingFeasible y₀ := by
    rw [isOffloadingFeasible_iff]
    refine ⟨fun u ↦ by norm_num [net, alg1TwoCellNet, y₀, alg1TwoCellY₀],
      fun j ↦ by rw [Fin.sum_univ_two]; fin_cases j <;> norm_num [net, alg1TwoCellNet, y₀,
        alg1TwoCellY₀],
      fun u ↦ by rw [Fin.sum_univ_two]; fin_cases u <;> norm_num [y₀, alg1TwoCellY₀],
      fun _ ↦ by norm_num [y₀, alg1TwoCellY₀],
      fun u j ↦ by fin_cases u <;> fin_cases j <;> norm_num [y₀, alg1TwoCellY₀]⟩
  have hy₁ : net.IsOffloadingFeasible y₁ := by
    rw [isOffloadingFeasible_iff]
    refine ⟨fun u ↦ by norm_num [net, alg1TwoCellNet, y₁, alg1TwoCellY₁],
      fun j ↦ by rw [Fin.sum_univ_two]; fin_cases j <;> norm_num [net, alg1TwoCellNet, y₁,
        alg1TwoCellY₁],
      fun u ↦ by rw [Fin.sum_univ_two]; fin_cases u <;> norm_num [y₁, alg1TwoCellY₁],
      fun _ ↦ by norm_num [y₁, alg1TwoCellY₁],
      fun u j ↦ by fin_cases u <;> fin_cases j <;> norm_num [y₁, alg1TwoCellY₁]⟩
  have hRate₀ : ∀ u : Fin 2, net.userDataRate alloc₀ u = 1 := fun u ↦ by
    have hlog : Real.logb 2 (1 + 1) = 1 := by
      rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.logb_self_eq_one one_lt_two]
    rw [userDataRate_apply, Fin.sum_univ_two]
    fin_cases u <;> simp [subchannelRate_apply, net, alg1TwoCellNet, alloc₀, alg1TwoCellAlloc₀,
      hlog]
  have hRate₁ : ∀ u : Fin 2, net.userDataRate alloc₁ u = 1 := fun u ↦ by
    rw [← hRate₀ u]; simp [userDataRate_apply, subchannelRate_apply, interCellInterference_apply,
      alloc₀, alg1TwoCellAlloc₀, alloc₁, alg1TwoCellAlloc₁]
  have hPowRate₁ : ∀ u : Fin 2, net.powerUserRate alloc₁.power u = 1 := fun u ↦ by
    rw [← userDataRate_eq_powerUserRate_of_continuousFeasible hCont₁ u, hRate₁ u]
  have hAct₀₀ : net.IsActiveOffloadingPair alloc₀ y₀ :=
    ⟨fun u _ ↦ by rw [hRate₀ u]; norm_num, fun _ _ _ ↦ by norm_num [alloc₀, alg1TwoCellAlloc₀]⟩
  have hAct₀₁ : net.IsActiveOffloadingPair alloc₀ y₁ :=
    ⟨fun u _ ↦ by rw [hRate₀ u]; norm_num, fun _ _ _ ↦ by norm_num [alloc₀, alg1TwoCellAlloc₀]⟩
  have hAct₁₁ : net.IsActiveOffloadingPair alloc₁ y₁ := ⟨fun u _ ↦ by rw [hRate₁ u]; norm_num,
    fun u j hj ↦ by fin_cases u <;> fin_cases j <;> simp [y₁, alg1TwoCellY₁, alloc₁,
      alg1TwoCellAlloc₁] at hj ⊢⟩
  have hFeas : ∀ m, (alloc m, y m) ∈ net.problemFeasibleSet := by
    rintro (_ | m)
    · exact ⟨hAlloc₀, hy₀, hAct₀₀⟩
    · exact ⟨hAlloc₁, hy₁, hAct₁₁⟩
  have hFeas' : ∀ m, (alloc m, y (m + 1)) ∈ net.problemFeasibleSet := by
    rintro (_ | m)
    · exact ⟨hAlloc₀, hy₁, hAct₀₁⟩
    · exact ⟨hAlloc₁, hy₁, hAct₁₁⟩
  have hConst : net.p1ConstTerm = -2 := by
    rw [p1ConstTerm_def, Fin.sum_univ_two, hSlice 0, hSlice 1]; norm_num [net, alg1TwoCellNet]
  have hLoc : ∀ u : Fin 2, net.p1LocalCoeff u = 10 := fun u ↦ by
    rw [p1LocalCoeff_apply]; norm_num [net, alg1TwoCellNet]
  have hEdge₀ : ∀ u j : Fin 2, net.p1EdgeCoeff alloc₀ u j = if u = j then 5 else 15 := fun u j ↦ by
    rw [p1EdgeCoeff_apply, hRate₀ u]
    fin_cases u <;> fin_cases j <;> norm_num [net, alg1TwoCellNet, alloc₀, alg1TwoCellAlloc₀]
  have hEdge₁ : ∀ u : Fin 2, net.p1EdgeCoeff alloc₁ u u = 3 := fun u ↦ by
    rw [p1EdgeCoeff_apply, hRate₁ u]; fin_cases u <;> norm_num [net, alg1TwoCellNet, alloc₁,
      alg1TwoCellAlloc₁]
  have hVal₀₀ : net.weightedDelayDeviation alloc₀ y₀ = 31 / 2 := by
    rw [weightedDelayDeviation_eq_affine_offloading, hConst, Fin.sum_univ_two]
    simp [hLoc, hEdge₀, y₀, alg1TwoCellY₀]; norm_num
  have hVal₀₁ : net.weightedDelayDeviation alloc₀ y₁ = 13 := by
    rw [weightedDelayDeviation_eq_affine_offloading, hConst, Fin.sum_univ_two]
    simp [hLoc, hEdge₀, y₁, alg1TwoCellY₁]; norm_num
  have hVal₁₁ : net.weightedDelayDeviation alloc₁ y₁ = 11 := by
    rw [weightedDelayDeviation_eq_affine_offloading, hConst, Fin.sum_univ_two]
    simp [hLoc, hEdge₁, y₁, alg1TwoCellY₁]; norm_num
  have hMinP1₀ : IsMinOn (fun y' ↦ net.weightedDelayDeviation alloc₀ y')
      (net.p1FeasibleSet alloc₀) y₁ := by
    rintro y' ⟨hy'F, _⟩; rw [isOffloadingFeasible_iff] at hy'F
    change net.weightedDelayDeviation alloc₀ y₁ ≤ net.weightedDelayDeviation alloc₀ y'
    rw [hVal₀₁, weightedDelayDeviation_eq_affine_offloading, hConst, Fin.sum_univ_two]
    have hCap0 := hy'F.2.1 0; have hCap1 := hy'F.2.1 1
    have hSum0 := hy'F.2.2.1 0; have hSum1 := hy'F.2.2.1 1
    rw [Fin.sum_univ_two] at hCap0 hCap1 hSum0 hSum1
    have h01 := (hy'F.2.2.2.2 0 1).1; have h10 := (hy'F.2.2.2.2 1 0).1
    simp only [Fin.sum_univ_two, hLoc, hEdge₀, ↓reduceIte, Fin.reduceEq]
    dsimp only [net, alg1TwoCellNet] at hCap0 hCap1; linarith
  have hMinP1₁ : IsMinOn (fun y' ↦ net.weightedDelayDeviation alloc₁ y')
      (net.p1FeasibleSet alloc₁) y₁ := by
    rintro y' ⟨hy'F, hy'A⟩; rw [isOffloadingFeasible_iff] at hy'F
    change net.weightedDelayDeviation alloc₁ y₁ ≤ net.weightedDelayDeviation alloc₁ y'
    rw [hVal₁₁, weightedDelayDeviation_eq_affine_offloading, hConst, Fin.sum_univ_two]
    have hz01 : y'.edgeFrac 0 1 = 0 := by
      by_contra hne
      have hcpu := hy'A.2 0 1 (lt_of_le_of_ne (hy'F.2.2.2.2 0 1).1 (Ne.symm hne))
      norm_num [alloc₁, alg1TwoCellAlloc₁] at hcpu
    have hz10 : y'.edgeFrac 1 0 = 0 := by
      by_contra hne
      have hcpu := hy'A.2 1 0 (lt_of_le_of_ne (hy'F.2.2.2.2 1 0).1 (Ne.symm hne))
      norm_num [alloc₁, alg1TwoCellAlloc₁] at hcpu
    have hCap0 := hy'F.2.1 0; have hCap1 := hy'F.2.1 1
    have hSum0 := hy'F.2.2.1 0; have hSum1 := hy'F.2.2.1 1
    rw [Fin.sum_univ_two] at hCap0 hCap1 hSum0 hSum1
    simp only [Fin.sum_univ_two, hLoc, hEdge₁, hz01, hz10, mul_zero, add_zero, zero_add]
    dsimp only [net, alg1TwoCellNet] at hCap0 hCap1; linarith
  have hMinP1 : ∀ m, IsMinOn (fun y' ↦ net.weightedDelayDeviation (alloc m) y')
      (net.p1FeasibleSet (alloc m)) (y (m + 1)) := by
    rintro (_ | m)
    · exact hMinP1₀
    · exact hMinP1₁
  have hMinP2₁ : IsMinOn (fun alloc' ↦ net.weightedDelayDeviation alloc' y₁)
      (net.p2FeasibleSet y₁) alloc₁ := by
    rintro a' ⟨hAF, hAA⟩
    change net.weightedDelayDeviation alloc₁ y₁ ≤ net.weightedDelayDeviation a' y₁
    have hBnd : ∀ u : Fin 2, 11 / 2 ≤ net.sliceWeight (net.userSlice u) *
        (net.totalUserDelay a' y₁ u - net.delayThreshold (net.userSlice u)) := by
      intro u
      have hRP := hAA.1 u (by rw [Fin.sum_univ_two]; fin_cases u <;> norm_num [y₁, alg1TwoCellY₁])
      have hCP := hAA.2 u u (by fin_cases u <;> norm_num [y₁, alg1TwoCellY₁])
      obtain ⟨hRL, hCL⟩ := alg1TwoCellRateCpuLe hNet hSlice hTotCpu hAF u
      have hLoc : net.localDelay y₁ u = 5 := by
        rw [localDelay_apply]; norm_num [net, alg1TwoCellNet, y₁, alg1TwoCellY₁]
      have hComm : 1 / 2 ≤ net.commDelay a' y₁ u := by
        rw [commDelay_apply, show net.offloadedBits y₁ u = 1 / 2 by
          rw [offloadedBits_apply, Fin.sum_univ_two]; fin_cases u <;> norm_num [net, alg1TwoCellNet,
            y₁, alg1TwoCellY₁], le_div_iff₀ hRP]
        linarith
      have hHo : net.handoffDelaySum y₁ u = 0 := by
        rw [handoffDelaySum_apply]; refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hju : u ≠ j := Ne.symm (by simpa [net, alg1TwoCellNet] using hj)
        simp [y₁, alg1TwoCellY₁, hju]
      have hComp : 1 ≤ net.offloadCompDelay a'.cpuFreq y₁ u := by
        rw [offloadCompDelay_apply, Finset.sum_eq_single u
          (fun j _ hju ↦ by simp [y₁, alg1TwoCellY₁, hju.symm])
          (fun hu ↦ (hu (Finset.mem_univ u)).elim)]
        simp only [y₁, alg1TwoCellY₁, net, alg1TwoCellNet, ↓reduceIte, mul_one, le_div_iff₀ hCP]
        linarith
      have hW : net.sliceWeight (net.userSlice u) = 1 := rfl
      have hTh : net.delayThreshold (net.userSlice u) = 1 := rfl
      rw [hW, hTh, one_mul, totalUserDelay_apply, edgeDelay_apply]; linarith
    rw [hVal₁₁, weightedDelayDeviation_eq_sum_users, Fin.sum_univ_two]; linarith [hBnd 0, hBnd 1]
  have hMinP2 : ∀ m, IsMinOn (fun alloc' ↦ net.weightedDelayDeviation alloc' (y (m + 1)))
      (net.p2FeasibleSet (y (m + 1))) (alloc (m + 1)) := fun m ↦ by
    have hm1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simpa only [alloc, y, hm1, ↓reduceIte] using hMinP2₁
  have hPosEdge : ∀ m, 0 < (y m).edgeFrac 0 0 := fun m ↦ by
    by_cases hm : m = 0 <;> simp [y, hm, y₀, y₁, alg1TwoCellY₀, alg1TwoCellY₁]
  have hD1 : net.weightedDelayDeviation (alloc 0) (y 1) <
      net.weightedDelayDeviation (alloc 0) (y 0) := by
    simp only [alloc, y, ↓reduceIte, one_ne_zero]
    linarith
  have hD2 : net.weightedDelayDeviation (alloc 1) (y 1) <
      net.weightedDelayDeviation (alloc 0) (y 1) := by
    simp only [alloc, y, ↓reduceIte, one_ne_zero]
    linarith
  exact ⟨hNet, hCont₀, hCont₁, hFeas, hFeas', hMinP1, hMinP2, hPosEdge, hD1, hD2, hPowRate₁,
    fun q hq u ↦ alg1TwoCellRateCpuLe hNet hSlice hTotCpu hq u⟩

/-- Concrete 2-cell, 2-subchannel, 2-slice, 2-user active-offloading witness demonstrating joint
non-vacuity of `outer_alternating_step_le`, `outer_alternating_antitone`, and
`outer_alternating_tendsto` on `net.p1FeasibleSet` and `net.p2FeasibleSet`, with strictly positive
edge offloading and strict descent across both the `P1` and `P2` steps. -/
theorem exists_active_outer_alternating_witness :
    ∃ (net : MECNetwork 2 2 2 2) (alloc : ℕ → RadioComputeAlloc 2 2 2)
      (y : ℕ → OffloadingPlan 2 2),
      net.IsWellFormed ∧
      (∀ m, (alloc m, y m) ∈ net.problemFeasibleSet) ∧
      (∀ m, (alloc m, y (m + 1)) ∈ net.problemFeasibleSet) ∧
      (∀ m, IsMinOn (fun y' ↦ net.weightedDelayDeviation (alloc m) y')
        (net.p1FeasibleSet (alloc m)) (y (m + 1))) ∧
      (∀ m, IsMinOn (fun alloc' ↦ net.weightedDelayDeviation alloc' (y (m + 1)))
        (net.p2FeasibleSet (y (m + 1))) (alloc (m + 1))) ∧
      (∀ m, 0 < (y m).edgeFrac 0 0) ∧
      net.weightedDelayDeviation (alloc 0) (y 1) < net.weightedDelayDeviation (alloc 0) (y 0) ∧
      net.weightedDelayDeviation (alloc 1) (y 1) < net.weightedDelayDeviation (alloc 0) (y 1) := by
  obtain ⟨hNet, _, _, hFeas, hFeas', hMinP1, hMinP2, hPosEdge, hDesc1, hDesc2, _⟩ :=
    alg1TwoCellSetup
  exact ⟨alg1TwoCellNet, fun m ↦ if m = 0 then alg1TwoCellAlloc₀ else alg1TwoCellAlloc₁,
    fun m ↦ if m = 0 then alg1TwoCellY₀ else alg1TwoCellY₁,
    hNet, hFeas, hFeas', hMinP1, hMinP2, hPosEdge, hDesc1, hDesc2⟩

/-- Concrete 2-cell, 2-subchannel, 2-slice, 2-user witness instantiating `algorithm1_step_le`,
`algorithm1_antitone`, and `algorithm1_tendsto` over the non-fixed-`X` continuous feasible set
`S = net.continuousRelaxedFeasibleSet`, with strictly positive edge offloading and strict descent
across both the `P1` and `P2` steps (without assuming exact global `P2` minimizers). -/
theorem exists_algorithm1_witness :
    ∃ (net : MECNetwork 2 2 2 2) (S : Set (RadioComputeAlloc 2 2 2))
      (alloc : ℕ → RadioComputeAlloc 2 2 2) (y : ℕ → OffloadingPlan 2 2),
      net.IsWellFormed ∧
      S.Nontrivial ∧
      (∀ m, (alloc m, y m) ∈ net.problemFeasibleSet) ∧
      (∀ m, (alloc m, y (m + 1)) ∈ net.problemFeasibleSet) ∧
      (∀ m, IsMinOn (fun y' ↦ net.weightedDelayDeviation (alloc m) y')
        (net.p1FeasibleSet (alloc m)) (y (m + 1))) ∧
      (∀ m, net.IsInnerAlmMmChain S (y (m + 1)) (alloc m) (alloc (m + 1))) ∧
      (∀ m, 0 < (y m).edgeFrac 0 0) ∧
      net.weightedDelayDeviation (alloc 0) (y 1) < net.weightedDelayDeviation (alloc 0) (y 0) ∧
      net.weightedDelayDeviation (alloc 1) (y 1) < net.weightedDelayDeviation (alloc 0) (y 1) := by
  obtain ⟨hNet, hCont₀, hCont₁, hFeas, hFeas', hMinP1, _, hPosEdge, hDesc1, hDesc2,
    hPowRate₁, hBound⟩ := alg1TwoCellSetup
  let net := alg1TwoCellNet
  let alloc : ℕ → RadioComputeAlloc 2 2 2 :=
    fun m ↦ if m = 0 then alg1TwoCellAlloc₀ else alg1TwoCellAlloc₁
  let y : ℕ → OffloadingPlan 2 2 := fun m ↦ if m = 0 then alg1TwoCellY₀ else alg1TwoCellY₁
  have hS_nontriv : net.continuousRelaxedFeasibleSet.Nontrivial :=
    ⟨alg1TwoCellAlloc₀, hCont₀, alg1TwoCellAlloc₁, hCont₁, fun h ↦ by
      have h0 := congrFun (congrFun (congrArg RadioComputeAlloc.cpuFreq h) 0) 1
      norm_num [alg1TwoCellAlloc₀, alg1TwoCellAlloc₁] at h0⟩
  have hChain : ∀ m, net.IsInnerAlmMmChain net.continuousRelaxedFeasibleSet (y (m + 1))
      (alloc m) (alloc (m + 1)) := by
    intro m
    refine ⟨1, ![alloc m, alloc (m + 1)], fun _ ↦ 0, fun _ ↦ 1, rfl, rfl, ?_, ?_, ?_,
      fun _ ↦ zero_lt_one, ?_, ?_, ?_, ?_⟩
    · intro r; fin_cases r
      · by_cases hm : m = 0
        · simp only [alloc, hm, ↓reduceIte]; exact hCont₀
        · simp only [alloc, hm, ↓reduceIte]; exact hCont₁
      · exact hCont₁
    · intro r; fin_cases r
      · by_cases hm : m = 0
        · simp only [alloc, hm, ↓reduceIte]; exact hCont₀
        · simp only [alloc, hm, ↓reduceIte]; exact hCont₁
      · exact hCont₁
    · intro _ u j huj
      fin_cases u <;> fin_cases j <;>
        simp [y, alloc, alg1TwoCellY₁, alg1TwoCellAlloc₁] at huj ⊢
    · intro r; obtain rfl := Fin.eq_zero r
      have hm1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
      change net.augLagMultiplierUpdate 0 1 (alloc (m + 1)) = 0
      simp only [alloc, hm1, ↓reduceIte]
      ext u
      · rw [augLagMultiplierUpdate_c3Mult]
        exact Optimization.ineqAugLagUpdate_eq_zero_of_add_mul_nonpos
          (by simpa using c3Residual_nonpos_of_feasible hCont₁ _)
      · rw [augLagMultiplierUpdate_c7Mult]
        exact Optimization.ineqAugLagUpdate_eq_zero_of_add_mul_nonpos
          (by simpa using c7Residual_nonpos_of_feasible hCont₁ _)
      · rw [augLagMultiplierUpdate_c1Mult]
        exact Optimization.ineqAugLagUpdate_eq_zero_of_add_mul_nonpos
          (by simpa using c1Residual_nonpos_of_feasible hCont₁ _ _)
      · rw [augLagMultiplierUpdate_c6Mult]
        exact Optimization.ineqAugLagUpdate_eq_zero_of_add_mul_nonpos
          (by simpa using c6Residual_nonpos_of_feasible hCont₁ _)
      · rw [augLagMultiplierUpdate_c22Mult]
        exact Optimization.ineqAugLagUpdate_eq_zero_of_add_mul_nonpos
          (by simpa using c22Residual_nonpos_of_feasible hCont₁ _ _)
      · rw [augLagMultiplierUpdate_c31Mult]
        exact Optimization.ineqAugLagUpdate_eq_zero_of_add_mul_nonpos
          (by simpa using c31Residual_nonpos_of_feasible hCont₁ _ _)
    · intro r u _ n; obtain rfl := Fin.eq_zero r
      have hP : ∀ u' n', 0 ≤ alg1TwoCellAlloc₁.power u' n' := fun u' n' ↦
        (hCont₁.2.2.2.2.1 u' n').1
      have hPowEq : (alloc m).power = alg1TwoCellAlloc₁.power := by
        by_cases hm : m = 0 <;> simp [alloc, hm, alg1TwoCellAlloc₀, alg1TwoCellAlloc₁]
      simpa [Matrix.cons_val_zero, alloc, hPowEq] using
        one_add_rateSurrogateArg_aux_pos hNet hP u n
    · intro r u _; obtain rfl := Fin.eq_zero r
      have hP : ∀ u' n', 0 ≤ alg1TwoCellAlloc₁.power u' n' := fun u' n' ↦
        (hCont₁.2.2.2.2.1 u' n').1
      have hPowEq : (alloc m).power = alg1TwoCellAlloc₁.power := by
        by_cases hm : m = 0 <;> simp [alloc, hm, alg1TwoCellAlloc₀, alg1TwoCellAlloc₁]
      have hm1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
      simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, alloc, hm1, ↓reduceIte, hPowEq]
      rw [totalRateSurrogate_rateSurrogateAux hNet hP u, hPowRate₁ u]; exact zero_lt_one
    · intro r q ⟨hqCont, hqCpu, hqSurr⟩; obtain rfl := Fin.eq_zero r
      have hm1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
      have hPowEq : (alloc m).power = alg1TwoCellAlloc₁.power := by
        by_cases hm : m = 0 <;> simp [alloc, hm, alg1TwoCellAlloc₀, alg1TwoCellAlloc₁]
      have hP₁ : ∀ u' n', 0 ≤ alg1TwoCellAlloc₁.power u' n' := fun u' n' ↦
        (hCont₁.2.2.2.2.1 u' n').1
      have hPq : ∀ u' n', 0 ≤ q.power u' n' := fun u' n' ↦ (hqCont.2.2.2.2.1 u' n').1
      have hRadioQ := ((isDecoupledRadioComputeFeasible_iff_continuousRelaxed net q).mpr hqCont
        ).toRadioComputeFeasible
      change net.augLagFun (y (m + 1)) (net.p2QuadAuxSafe (alloc m).power)
          (net.rateSurrogateAux (alloc m).power) 0 1 (alloc (m + 1)) ≤
        net.augLagFun (y (m + 1)) (net.p2QuadAuxSafe (alloc m).power)
          (net.rateSurrogateAux (alloc m).power) 0 1 q
      simp only [alloc, y, hm1, ↓reduceIte, hPowEq]
      rw [augLagFun_zero_eq_delaySurrogate_of_feasible _ _ _ zero_lt_one hCont₁,
        augLagFun_zero_eq_delaySurrogate_of_feasible _ _ _ zero_lt_one hqCont,
        delaySurrogate_def, delaySurrogate_def]
      refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (hNet.sliceWeight_pos k).le
      have hSumPos : 0 < ∑ j : Fin 2, alg1TwoCellY₁.edgeFrac u j := by
        rw [Fin.sum_univ_two]; fin_cases u <;> norm_num [alg1TwoCellY₁]
      obtain ⟨hRateLe, hCpuLe⟩ := hBound q hRadioQ u
      have hTotLe : net.totalRateSurrogate q.power
            (net.rateSurrogateAux alg1TwoCellAlloc₁.power) u ≤
          net.totalRateSurrogate alg1TwoCellAlloc₁.power
            (net.rateSurrogateAux alg1TwoCellAlloc₁.power) u := by
        rw [totalRateSurrogate_rateSurrogateAux hNet hP₁ u, hPowRate₁ u]
        have hqt1 := (hqSurr u hSumPos).1
        simp only [Fin.castSucc_zero, Matrix.cons_val_zero, hPowEq] at hqt1
        calc net.totalRateSurrogate q.power (net.rateSurrogateAux alg1TwoCellAlloc₁.power) u
            ≤ net.powerUserRate q.power u :=
              totalRateSurrogate_le hNet hPq _ u hqt1
          _ = net.userDataRate q u :=
              (userDataRate_eq_powerUserRate_of_continuousFeasible hqCont u).symm
          _ ≤ 1 := hRateLe
      have htPos := p2QuadAuxSafe_pos net alg1TwoCellAlloc₁.power u
      have hQuadLe :
          Optimization.quadMinSurrogate 1
              (net.totalRateSurrogate alg1TwoCellAlloc₁.power
                (net.rateSurrogateAux alg1TwoCellAlloc₁.power) u)
              (net.p2QuadAuxSafe alg1TwoCellAlloc₁.power u) ≤
            Optimization.quadMinSurrogate 1
              (net.totalRateSurrogate q.power (net.rateSurrogateAux alg1TwoCellAlloc₁.power) u)
              (net.p2QuadAuxSafe alg1TwoCellAlloc₁.power u) := by
        rw [Optimization.quadMinSurrogate_def, Optimization.quadMinSurrogate_def]
        have hqt := (hqSurr u hSumPos).2
        simp only [Fin.castSucc_zero, Matrix.cons_val_zero, hPowEq] at hqt
        have hsq := sq_le_sq' (by linarith) hTotLe
        have hdenPos : 0 < 4 * net.p2QuadAuxSafe alg1TwoCellAlloc₁.power u *
            net.totalRateSurrogate q.power (net.rateSurrogateAux alg1TwoCellAlloc₁.power) u ^ 2 :=
          by positivity
        have hdenLe : 4 * net.p2QuadAuxSafe alg1TwoCellAlloc₁.power u *
              net.totalRateSurrogate q.power
                (net.rateSurrogateAux alg1TwoCellAlloc₁.power) u ^ 2 ≤
            4 * net.p2QuadAuxSafe alg1TwoCellAlloc₁.power u *
              net.totalRateSurrogate alg1TwoCellAlloc₁.power
                (net.rateSurrogateAux alg1TwoCellAlloc₁.power) u ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        linarith [one_div_le_one_div_of_le hdenPos hdenLe]
      have hCompLe : net.offloadCompDelay alg1TwoCellAlloc₁.cpuFreq alg1TwoCellY₁ u ≤
          net.offloadCompDelay q.cpuFreq alg1TwoCellY₁ u := by
        have hCpuPos : 0 < q.cpuFreq u u :=
          hqCpu u u (by fin_cases u <;> norm_num [y, hm1, alg1TwoCellY₁])
        rw [offloadCompDelay_apply, offloadCompDelay_apply,
          Finset.sum_eq_single u (fun j _ hju ↦ by simp [alg1TwoCellY₁, hju.symm])
            (fun hu ↦ (hu (Finset.mem_univ u)).elim),
          Finset.sum_eq_single u (fun j _ hju ↦ by simp [alg1TwoCellY₁, hju.symm])
            (fun hu ↦ (hu (Finset.mem_univ u)).elim)]
        simp only [alg1TwoCellY₁, net, alg1TwoCellNet, ↓reduceIte, mul_one, alg1TwoCellAlloc₁]
        exact div_le_div_of_nonneg_left (by norm_num) hCpuPos hCpuLe
      have hBitsNn : 0 ≤ net.offloadedBits alg1TwoCellY₁ u := by
        rw [offloadedBits_apply, Fin.sum_univ_two]; fin_cases u <;> norm_num [net, alg1TwoCellNet,
          alg1TwoCellY₁]
      linarith [mul_le_mul_of_nonneg_left hQuadLe hBitsNn]
  exact ⟨net, net.continuousRelaxedFeasibleSet, alloc, y, hNet, hS_nontriv, hFeas, hFeas', hMinP1,
    hChain, hPosEdge, hDesc1, hDesc2⟩

private noncomputable def p2TwoCellNet : MECNetwork 2 2 2 2 :=
  ⟨1, 1, fun u ↦ u, fun u ↦ u, fun _ _ _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 2, fun m j ↦ if m = j then 0 else 1, fun _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩

private noncomputable def p2TwoCellY : OffloadingPlan 2 2 :=
  ⟨fun _ ↦ 1 / 2, fun u j ↦ if u = j then 1 / 2 else 0⟩

private def p2TwoCellC : Set ((Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ)) :=
  {q | (∀ u n, 0 ≤ q.1 u n ∧ q.1 u n ≤ if u = n then 1 else 0) ∧
    (∀ u, 1 / 2 ≤ q.1 u u) ∧ (∀ u j, 1 / 4 ≤ q.2 u j ∧ q.2 u j ≤ 1 / 2)}

private noncomputable def p2TwoCellPf₀ : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) :=
  (fun u n ↦ if u = n then 1 / 2 else 0, fun _ _ ↦ 1 / 4)

private noncomputable def p2TwoCellPf₁ : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) :=
  (fun u n ↦ if u = n then 1 else 0, fun _ _ ↦ 1 / 2)

private lemma p2TwoCellSetup :
    let net := p2TwoCellNet; let y := p2TwoCellY; let C := p2TwoCellC
    let pf : ℕ → (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) :=
      fun m ↦ if m = 0 then p2TwoCellPf₀ else p2TwoCellPf₁
    net.IsWellFormed ∧
    net.IsOffloadingFeasible y ∧
    (∀ u j, 0 ≤ y.edgeFrac u j) ∧
    0 < y.edgeFrac 0 0 ∧
    C.Nontrivial ∧
    (∀ q ∈ C, ∀ u n, 0 ≤ q.1 u n) ∧
    (∀ q ∈ C, ∀ u j, 0 ≤ q.2 u j) ∧
    (∀ q ∈ C, ∀ u, 0 < net.powerUserRate q.1 u) ∧
    (∀ m, pf m ∈ C) ∧
    (∀ m u n, 0 < net.rateSurrogateArg (pf (m + 1)).1 (net.rateSurrogateAux (pf m).1) u n) ∧
    (∀ m u, 0 < net.totalRateSurrogate (pf (m + 1)).1 (net.rateSurrogateAux (pf m).1) u) ∧
    (∀ m, IsMinOn
      (fun q ↦ net.delaySurrogate y (net.p2QuadAux (pf m).1) (net.rateSurrogateAux (pf m).1)
        q.1 q.2)
      {q ∈ C | (∀ u n, 0 < net.rateSurrogateArg q.1 (net.rateSurrogateAux (pf m).1) u n) ∧
        ∀ u, 0 < net.totalRateSurrogate q.1 (net.rateSurrogateAux (pf m).1) u}
      (pf (m + 1))) ∧
    net.powerWeightedDelay y (pf 1).1 (pf 1).2 < net.powerWeightedDelay y (pf 0).1 (pf 0).2 ∧
    (∀ m (q : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ)), q ∈ C →
      (∀ n, 0 < net.rateSurrogateArg q.1 (net.rateSurrogateAux (pf m).1) 0 n) →
      0 < net.totalRateSurrogate q.1 (net.rateSurrogateAux (pf m).1) 0 →
      (1 / 100 : ℝ) * (1 - q.1 0 0) ≤
        net.delaySurrogate y (net.p2QuadAux (pf m).1) (net.rateSurrogateAux (pf m).1) q.1 q.2 -
          net.delaySurrogate y (net.p2QuadAux (pf m).1) (net.rateSurrogateAux (pf m).1)
            p2TwoCellPf₁.1 p2TwoCellPf₁.2) := by
  let net := p2TwoCellNet; let y := p2TwoCellY; let C := p2TwoCellC
  let pf₀ := p2TwoCellPf₀; let pf₁ := p2TwoCellPf₁
  let pf : ℕ → (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) := fun m ↦ if m = 0 then pf₀ else pf₁
  have hNet : net.IsWellFormed :=
    isWellFormed_twoCell (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hSlice : ∀ k : Fin 2, net.sliceUsers k = {k} := fun k ↦ by
    ext u; simp [net, p2TwoCellNet, mem_sliceUsers_iff]
  have hCell : ∀ j : Fin 2, net.cellUsers j = {j} := fun j ↦ by
    ext u; simp [net, p2TwoCellNet, mem_cellUsers_iff]
  have hyFeas : net.IsOffloadingFeasible y := by
    rw [isOffloadingFeasible_iff]
    refine ⟨fun u ↦ by norm_num [net, p2TwoCellNet, y, p2TwoCellY],
      fun j ↦ by rw [Fin.sum_univ_two]; fin_cases j <;> norm_num [net, p2TwoCellNet, y,
        p2TwoCellY],
      fun u ↦ by rw [Fin.sum_univ_two]; fin_cases u <;> norm_num [y, p2TwoCellY],
      fun _ ↦ by norm_num [y, p2TwoCellY],
      fun u j ↦ by fin_cases u <;> fin_cases j <;> norm_num [y, p2TwoCellY]⟩
  have hyNn : ∀ u j : Fin 2, 0 ≤ y.edgeFrac u j := fun u j ↦ (hyFeas.2.2.2.2 u j).1
  have hpf₀ : pf₀ ∈ C :=
    ⟨fun u n ↦ by fin_cases u <;> fin_cases n <;> norm_num [pf₀, p2TwoCellPf₀],
      fun u ↦ by simp [pf₀, p2TwoCellPf₀], fun _ _ ↦ by norm_num [pf₀, p2TwoCellPf₀]⟩
  have hpf₁ : pf₁ ∈ C :=
    ⟨fun u n ↦ by fin_cases u <;> fin_cases n <;> norm_num [pf₁, p2TwoCellPf₁],
      fun u ↦ by norm_num [pf₁, p2TwoCellPf₁], fun _ _ ↦ by norm_num [pf₁, p2TwoCellPf₁]⟩
  have hC_P : ∀ q ∈ C, ∀ u n : Fin 2, 0 ≤ q.1 u n := fun _ hq u n ↦ (hq.1 u n).1
  have hC_F : ∀ q ∈ C, ∀ u j : Fin 2, 0 ≤ q.2 u j := fun _ hq u j ↦ by linarith [(hq.2.2 u j).1]
  have hC_rate : ∀ q ∈ C, ∀ u : Fin 2, 0 < net.powerUserRate q.1 u := fun q hq u ↦
    powerUserRate_pos_of_subchannelRate_pos hNet (hC_P q hq)
      (powerSubchannelRate_pos_of_pos hNet (hC_P q hq) (n := u)
        (by linarith [hq.2.1 u]) (by norm_num [net, p2TwoCellNet]))
  have hpf : ∀ m, pf m ∈ C := by
    rintro (_ | m)
    · exact hpf₀
    · exact hpf₁
  have hOffDiag : ∀ q ∈ C, ∀ u n : Fin 2, u ≠ n → q.1 u n = 0 := fun q hq u n hun ↦ by
    have hle := (hq.1 u n).2; simp only [hun, ↓reduceIte] at hle; linarith [(hq.1 u n).1]
  have hDiagInt : ∀ q ∈ C, ∀ u : Fin 2, net.powerInterference q.1 u u = 0 := fun q hq u ↦ by
    rw [powerInterference_apply]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hju : j ≠ u := by simpa [net, p2TwoCellNet] using hj
    rw [hCell j, Finset.sum_singleton, hOffDiag q hq j u hju, zero_mul]
  have hAuxOff : ∀ p ∈ C, ∀ u n : Fin 2, u ≠ n → net.rateSurrogateAux p.1 u n = 0 :=
    fun p hp u n hun ↦ by simp [rateSurrogateAux_apply, Optimization.quadMaxAux_def,
      hOffDiag p hp u n hun]
  have hAuxDiag : ∀ p ∈ C, ∀ u : Fin 2, net.rateSurrogateAux p.1 u u = √(p.1 u u) :=
    fun p hp u ↦ by rw [rateSurrogateAux_apply, Optimization.quadMaxAux_def, hDiagInt p hp u]
                    simp [net, p2TwoCellNet]
  have hArgOff : ∀ p ∈ C, ∀ q ∈ C, ∀ u n : Fin 2, u ≠ n →
      net.rateSurrogateArg q.1 (net.rateSurrogateAux p.1) u n = 1 := fun p hp q _ u n hun ↦ by
    rw [rateSurrogateArg_apply, Optimization.quadMaxSurrogate_def, hAuxOff p hp u n hun]; simp
  have hArgDiag : ∀ p ∈ C, ∀ q ∈ C, ∀ u : Fin 2,
      net.rateSurrogateArg q.1 (net.rateSurrogateAux p.1) u u =
        1 + 2 * √(p.1 u u) * √(q.1 u u) - p.1 u u := fun p hp q hq u ↦ by
    rw [rateSurrogateArg_apply, Optimization.quadMaxSurrogate_def, hAuxDiag p hp u,
      hDiagInt q hq u]
    have hsq : √(p.1 u u) ^ 2 = p.1 u u := Real.sq_sqrt (by linarith [hp.2.1 u])
    dsimp only [net, p2TwoCellNet]; rw [one_mul, zero_add, mul_one, hsq]; ring
  have hRateOff : ∀ p ∈ C, ∀ q ∈ C, ∀ u n : Fin 2, u ≠ n →
      net.rateSurrogate q.1 (net.rateSurrogateAux p.1) u n = 0 := fun p hp q hq u n hun ↦ by
    rw [rateSurrogate_eq_bandwidth_mul_logb, hArgOff p hp q hq u n hun, Real.logb_one, mul_zero]
  have hArgPf1GtOne : ∀ p ∈ C, ∀ u : Fin 2,
      1 < net.rateSurrogateArg pf₁.1 (net.rateSurrogateAux p.1) u u := fun p hp u ↦ by
    rw [hArgDiag p hp pf₁ hpf₁ u]
    have hp1 : p.1 u u ≤ 1 := by simpa using (hp.1 u u).2
    have hq1 : pf₁.1 u u = 1 := by simp [pf₁, p2TwoCellPf₁]
    have hsp : 0 < √(p.1 u u) := Real.sqrt_pos.mpr (by linarith [hp.2.1 u])
    have hsq : √(p.1 u u) ^ 2 = p.1 u u := Real.sq_sqrt (by linarith [hp.2.1 u])
    rw [hq1, Real.sqrt_one, mul_one]; nlinarith
  have hArg : ∀ m u n,
      0 < net.rateSurrogateArg (pf (m + 1)).1 (net.rateSurrogateAux (pf m).1) u n := fun m u n ↦ by
    have hm1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [pf, hm1, ↓reduceIte]
    by_cases hun : u = n
    · subst hun; linarith [hArgPf1GtOne (pf m) (hpf m) u]
    · rw [hArgOff (pf m) (hpf m) pf₁ hpf₁ u n hun]; norm_num
  have hTot : ∀ m u,
      0 < net.totalRateSurrogate (pf (m + 1)).1 (net.rateSurrogateAux (pf m).1) u := fun m u ↦ by
    have hm1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [pf, hm1, ↓reduceIte]; rw [totalRateSurrogate_apply, Finset.sum_eq_single u
      (fun n _ hnu ↦ hRateOff (pf m) (hpf m) pf₁ hpf₁ u n hnu.symm)
      (fun hu ↦ (hu (Finset.mem_univ u)).elim), rateSurrogate_eq_bandwidth_mul_logb]
    exact mul_pos hNet.bandwidth_pos (Real.logb_pos one_lt_two (hArgPf1GtOne (pf m) (hpf m) u))
  have hUserDiff : ∀ m (q : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ)), q ∈ C →
      (∀ u n, 0 < net.rateSurrogateArg q.1 (net.rateSurrogateAux (pf m).1) u n) →
      (∀ u, 0 < net.totalRateSurrogate q.1 (net.rateSurrogateAux (pf m).1) u) →
      ∀ u,
      net.offloadedBits y u * Optimization.quadMinSurrogate 1
          (net.totalRateSurrogate pf₁.1 (net.rateSurrogateAux (pf m).1) u)
          (net.p2QuadAux (pf m).1 u) + net.offloadCompDelay pf₁.2 y u ≤
        net.offloadedBits y u * Optimization.quadMinSurrogate 1
          (net.totalRateSurrogate q.1 (net.rateSurrogateAux (pf m).1) u)
          (net.p2QuadAux (pf m).1 u) + net.offloadCompDelay q.2 y u := by
    intro m q hqC hqArg hqTot u
    have hBitsNn : 0 ≤ net.offloadedBits y u := by
      rw [offloadedBits_apply]
      exact mul_nonneg (Finset.sum_nonneg fun j _ ↦ hyNn u j) (hNet.taskSize_pos u).le
    have hTotLe : net.totalRateSurrogate q.1 (net.rateSurrogateAux (pf m).1) u ≤
        net.totalRateSurrogate pf₁.1 (net.rateSurrogateAux (pf m).1) u := by
      rw [totalRateSurrogate_apply, totalRateSurrogate_apply,
        Finset.sum_eq_single u (fun n _ hnu ↦ hRateOff (pf m) (hpf m) q hqC u n hnu.symm)
          (fun hu ↦ (hu (Finset.mem_univ u)).elim),
        Finset.sum_eq_single u (fun n _ hnu ↦ hRateOff (pf m) (hpf m) pf₁ hpf₁ u n hnu.symm)
          (fun hu ↦ (hu (Finset.mem_univ u)).elim),
        rateSurrogate_eq_bandwidth_mul_logb, rateSurrogate_eq_bandwidth_mul_logb]
      refine mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le one_lt_two (hqArg u u) ?_) hNet.bandwidth_pos.le
      rw [hArgDiag (pf m) (hpf m) q hqC u, hArgDiag (pf m) (hpf m) pf₁ hpf₁ u]
      have hSqrtLe : √(q.1 u u) ≤ 1 :=
        Real.sqrt_le_one.mpr (by simpa using (hqC.1 u u).2)
      have hpf1 : pf₁.1 u u = 1 := by simp [pf₁, p2TwoCellPf₁]
      rw [hpf1, Real.sqrt_one]
      have hsp : 0 ≤ √((pf m).1 u u) := Real.sqrt_nonneg _
      nlinarith only [hSqrtLe, hsp]
    have hQuadLe :
        Optimization.quadMinSurrogate 1
            (net.totalRateSurrogate pf₁.1 (net.rateSurrogateAux (pf m).1) u)
            (net.p2QuadAux (pf m).1 u) ≤
          Optimization.quadMinSurrogate 1
            (net.totalRateSurrogate q.1 (net.rateSurrogateAux (pf m).1) u)
            (net.p2QuadAux (pf m).1 u) := by
      have htPos := p2QuadAux_pos net (hC_rate (pf m) (hpf m) u)
      rw [Optimization.quadMinSurrogate_def, Optimization.quadMinSurrogate_def]
      have hqt := hqTot u
      have hsq := sq_le_sq' (by linarith) hTotLe
      have hdenPos : 0 < 4 * net.p2QuadAux (pf m).1 u *
          net.totalRateSurrogate q.1 (net.rateSurrogateAux (pf m).1) u ^ 2 := by positivity
      have hdenLe : 4 * net.p2QuadAux (pf m).1 u *
            net.totalRateSurrogate q.1 (net.rateSurrogateAux (pf m).1) u ^ 2 ≤
          4 * net.p2QuadAux (pf m).1 u *
            net.totalRateSurrogate pf₁.1 (net.rateSurrogateAux (pf m).1) u ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith [one_div_le_one_div_of_le hdenPos hdenLe]
    have hCompLe : net.offloadCompDelay pf₁.2 y u ≤ net.offloadCompDelay q.2 y u := by
      rw [offloadCompDelay_apply, offloadCompDelay_apply]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hNumNn : 0 ≤ y.edgeFrac u j * net.taskSize u * net.cpuPerBit u :=
        mul_nonneg (mul_nonneg (hyNn u j) (hNet.taskSize_pos u).le) (hNet.cpuPerBit_pos u).le
      exact div_le_div_of_nonneg_left hNumNn (by linarith [(hqC.2.2 u j).1])
        (by simpa [pf₁, p2TwoCellPf₁] using (hqC.2.2 u j).2)
    linarith [mul_le_mul_of_nonneg_left hQuadLe hBitsNn]
  have hMin : ∀ m, IsMinOn
      (fun q ↦ net.delaySurrogate y (net.p2QuadAux (pf m).1) (net.rateSurrogateAux (pf m).1)
        q.1 q.2)
      {q ∈ C | (∀ u n, 0 < net.rateSurrogateArg q.1 (net.rateSurrogateAux (pf m).1) u n) ∧
        ∀ u, 0 < net.totalRateSurrogate q.1 (net.rateSurrogateAux (pf m).1) u}
      (pf (m + 1)) := by
    intro m; have hm1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [pf, hm1, ↓reduceIte]; rw [isMinOn_iff]; rintro q ⟨hqC, hqArg, hqTot⟩
    rw [delaySurrogate_def, delaySurrogate_def]
    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (hNet.sliceWeight_pos k).le
    linarith [hUserDiff m q hqC hqArg hqTot u]
  have hRateEq : ∀ q ∈ C, ∀ u : Fin 2,
      net.powerUserRate q.1 u = Real.logb 2 (1 + q.1 u u) := fun q hq u ↦ by
    rw [powerUserRate_apply, Finset.sum_eq_single u
      (fun n _ hnu ↦ by rw [powerSubchannelRate_apply, hOffDiag q hq u n hnu.symm]; simp)
      (fun hu ↦ (hu (Finset.mem_univ u)).elim), powerSubchannelRate_apply, hDiagInt q hq u]
    simp [net, p2TwoCellNet]
  have hDesc : net.powerWeightedDelay y (pf 1).1 (pf 1).2 <
      net.powerWeightedDelay y (pf 0).1 (pf 0).2 := by
    simp only [pf, one_ne_zero, ↓reduceIte]
    have hTermLt : ∀ u : Fin 2,
        net.sliceWeight u * (net.offloadedBits y u / net.powerUserRate pf₁.1 u +
          net.handoffDelaySum y u + net.offloadCompDelay pf₁.2 y u - net.delayThreshold u) <
        net.sliceWeight u * (net.offloadedBits y u / net.powerUserRate pf₀.1 u +
          net.handoffDelaySum y u + net.offloadCompDelay pf₀.2 y u - net.delayThreshold u) := by
      intro u; rw [hRateEq pf₁ hpf₁ u, hRateEq pf₀ hpf₀ u]
      have hR0Pos : 0 < Real.logb 2 (1 + pf₀.1 u u) := by
        apply Real.logb_pos one_lt_two; simp [pf₀, p2TwoCellPf₀]
      have hRLe : Real.logb 2 (1 + pf₀.1 u u) ≤ Real.logb 2 (1 + pf₁.1 u u) :=
        Real.logb_le_logb_of_le one_lt_two (by simp [pf₀, p2TwoCellPf₀]; norm_num)
          (by simp [pf₀, pf₁, p2TwoCellPf₀, p2TwoCellPf₁]; norm_num)
      have hBitsNn : 0 ≤ net.offloadedBits y u := by
        rw [offloadedBits_apply]
        exact mul_nonneg (Finset.sum_nonneg fun j _ ↦ hyNn u j) (hNet.taskSize_pos u).le
      have hCommLe := div_le_div_of_nonneg_left hBitsNn hR0Pos hRLe
      have hComp0 : net.offloadCompDelay pf₀.2 y u = 2 := by
        rw [offloadCompDelay_apply, Fin.sum_univ_two]; fin_cases u <;>
          norm_num [net, p2TwoCellNet, y, p2TwoCellY, pf₀, p2TwoCellPf₀]
      have hComp1 : net.offloadCompDelay pf₁.2 y u = 1 := by
        rw [offloadCompDelay_apply, Fin.sum_univ_two]; fin_cases u <;>
          norm_num [net, p2TwoCellNet, y, p2TwoCellY, pf₁, p2TwoCellPf₁]
      have hW : net.sliceWeight u = 1 := rfl
      have hTh : net.delayThreshold u = 1 := rfl
      rw [hComp0, hComp1, hW, hTh]
      linarith
    rw [powerWeightedDelay_def, powerWeightedDelay_def, Fin.sum_univ_two, Fin.sum_univ_two,
      hSlice 0, hSlice 1]
    simp only [Finset.sum_singleton]; linarith [hTermLt 0, hTermLt 1]
  have hSlack : ∀ m (q : (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ)), q ∈ C →
      (∀ n, 0 < net.rateSurrogateArg q.1 (net.rateSurrogateAux (pf m).1) 0 n) →
      0 < net.totalRateSurrogate q.1 (net.rateSurrogateAux (pf m).1) 0 →
      (1 / 100 : ℝ) * (1 - q.1 0 0) ≤
        net.delaySurrogate y (net.p2QuadAux (pf m).1) (net.rateSurrogateAux (pf m).1) q.1 q.2 -
          net.delaySurrogate y (net.p2QuadAux (pf m).1) (net.rateSurrogateAux (pf m).1)
            pf₁.1 pf₁.2 := by
    intro m q hqC hqArg0 hqTot0
    have hqArg : ∀ u n, 0 < net.rateSurrogateArg q.1 (net.rateSurrogateAux (pf m).1) u n := by
      intro u n
      have hu01 : u = 0 ∨ u = 1 := by fin_cases u <;> decide
      rcases hu01 with rfl | rfl
      · exact hqArg0 n
      · by_cases hn : n = 1
        · subst hn; rw [hArgDiag (pf m) (hpf m) q hqC 1]
          have hpm0 : 1 / 2 ≤ (pf m).1 1 1 := (hpf m).2.1 1
          have hpm1 : (pf m).1 1 1 ≤ 1 := by simpa using ((hpf m).1 1 1).2
          have hq0 : 1 / 2 ≤ q.1 1 1 := hqC.2.1 1
          have hsp : (1 / 2 : ℝ) < √((pf m).1 1 1) := by
            have := Real.lt_sqrt_of_sq_lt (by linarith : (1 / 2 : ℝ) ^ 2 < (pf m).1 1 1); linarith
          have hsq' : (1 / 2 : ℝ) < √(q.1 1 1) := by
            have := Real.lt_sqrt_of_sq_lt (by linarith : (1 / 2 : ℝ) ^ 2 < q.1 1 1); linarith
          nlinarith only [hpm1, hsp, hsq']
        · have hne : (1 : Fin 2) ≠ n := fun h ↦ hn h.symm
          rw [hArgOff (pf m) (hpf m) q hqC 1 n hne]; exact zero_lt_one
    have hqTot : ∀ u, 0 < net.totalRateSurrogate q.1 (net.rateSurrogateAux (pf m).1) u := by
      intro u
      have hu01 : u = 0 ∨ u = 1 := by fin_cases u <;> decide
      rcases hu01 with rfl | rfl
      · exact hqTot0
      · rw [totalRateSurrogate_apply, Finset.sum_eq_single 1
          (fun n _ hnu ↦ hRateOff (pf m) (hpf m) q hqC 1 n hnu.symm)
          (fun hu ↦ (hu (Finset.mem_univ 1)).elim), rateSurrogate_eq_bandwidth_mul_logb]
        refine mul_pos hNet.bandwidth_pos (Real.logb_pos one_lt_two ?_)
        rw [hArgDiag (pf m) (hpf m) q hqC 1]
        have hpm1 : (pf m).1 1 1 ≤ 1 := by simpa using ((hpf m).1 1 1).2
        have hsp : 0 < √((pf m).1 1 1) :=
          Real.sqrt_pos.mpr (by linarith [(hpf m).2.1 1])
        have hsp1 : √((pf m).1 1 1) ≤ 1 := Real.sqrt_le_one.mpr hpm1
        have hsq : (1 / 2 : ℝ) < √(q.1 1 1) :=
          Real.lt_sqrt_of_sq_lt (by linarith [hqC.2.1 1] : (1 / 2 : ℝ) ^ 2 < q.1 1 1)
        have hlt : √((pf m).1 1 1) * √((pf m).1 1 1) <
            √((pf m).1 1 1) * (2 * √(q.1 1 1)) :=
          mul_lt_mul_of_pos_left (by linarith only [hsp1, hsq]) hsp
        have hsq₀ : √((pf m).1 1 1) * √((pf m).1 1 1) = (pf m).1 1 1 :=
          Real.mul_self_sqrt (by linarith [(hpf m).2.1 1])
        linarith only [hlt, hsq₀]
    have hp₀Lo : 1 / 2 ≤ (pf m).1 0 0 := (hpf m).2.1 0
    have hp₀Hi : (pf m).1 0 0 ≤ 1 := by simpa using ((hpf m).1 0 0).2
    have hqLo : 1 / 2 ≤ q.1 0 0 := hqC.2.1 0
    have hqHi : q.1 0 0 ≤ 1 := by simpa using (hqC.1 0 0).2
    let p₀ := (pf m).1 0 0; let p := q.1 0 0
    let A1 := net.rateSurrogateArg pf₁.1 (net.rateSurrogateAux (pf m).1) 0 0
    let Ap := net.rateSurrogateArg q.1 (net.rateSurrogateAux (pf m).1) 0 0
    have hA1Eq : A1 = 1 + 2 * √p₀ - p₀ := by
      dsimp only [A1, p₀]; rw [hArgDiag (pf m) (hpf m) pf₁ hpf₁ 0]
      simp [pf₁, p2TwoCellPf₁]
    have hApEq : Ap = 1 + 2 * √p₀ * √p - p₀ := hArgDiag (pf m) (hpf m) q hqC 0
    have hApPos : 0 < Ap := hqArg 0 0
    have hA1Gt1 : 1 < A1 := hArgPf1GtOne (pf m) (hpf m) 0
    have hA1Le2 : A1 ≤ 2 := by
      rw [hA1Eq]
      have hsq : √p₀ ^ 2 = p₀ := Real.sq_sqrt (by linarith)
      nlinarith [sq_nonneg (√p₀ - 1)]
    have hApLeA1 : Ap ≤ A1 := by
      rw [hApEq, hA1Eq]; have hsp : 0 ≤ √p₀ := Real.sqrt_nonneg _
      have hsq1 : √p ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      nlinarith
    have hA_diff : (1 - p) / 2 ≤ A1 - Ap := by
      rw [hA1Eq, hApEq]
      have hsp : 1 / 2 ≤ √p₀ :=
        Real.le_sqrt_of_sq_le (by linarith : (1 / 2 : ℝ) ^ 2 ≤ p₀)
      have hsqrt_nonneg : 0 ≤ √p := Real.sqrt_nonneg p
      have hsqrt_le : √p ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      have hsqp : √p ^ 2 = p := Real.sq_sqrt (by linarith)
      have hmul : (1 - √p) * (1 + √p) = 1 - p := by nlinarith
      have h1p : (1 - p) / 2 ≤ 1 - √p := by nlinarith
      nlinarith
    have hLog2Pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hLog2Lt1 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    let R₁ := net.totalRateSurrogate pf₁.1 (net.rateSurrogateAux (pf m).1) 0
    let Rp := net.totalRateSurrogate q.1 (net.rateSurrogateAux (pf m).1) 0
    have hR₁Eq : R₁ = Real.logb 2 A1 := by
      dsimp only [R₁]; rw [totalRateSurrogate_apply, Finset.sum_eq_single 0
        (fun n _ hn ↦ hRateOff (pf m) (hpf m) pf₁ hpf₁ 0 n hn.symm)
        (fun hu ↦ (hu (Finset.mem_univ 0)).elim), rateSurrogate_eq_bandwidth_mul_logb]
      simp [net, p2TwoCellNet, A1]
    have hRpEq : Rp = Real.logb 2 Ap := by
      dsimp only [Rp]; rw [totalRateSurrogate_apply, Finset.sum_eq_single 0
        (fun n _ hn ↦ hRateOff (pf m) (hpf m) q hqC 0 n hn.symm)
        (fun hu ↦ (hu (Finset.mem_univ 0)).elim), rateSurrogate_eq_bandwidth_mul_logb]
      simp [net, p2TwoCellNet, Ap]
    have hR₁Pos : 0 < R₁ := hTot m 0
    have hRpPos : 0 < Rp := hqTot 0
    have hRpLeR₁ : Rp ≤ R₁ := by
      rw [hRpEq, hR₁Eq]; exact Real.logb_le_logb_of_le one_lt_two hApPos hApLeA1
    have hR₁Le1 : R₁ ≤ 1 := by
      rw [hR₁Eq]; exact (Real.logb_le_logb_of_le one_lt_two (by linarith) hA1Le2).trans_eq
        (Real.logb_self_eq_one one_lt_two)
    have hLogRatio : (1 - p) / 4 ≤ Real.log (A1 / Ap) := by
      have hle := Real.log_le_sub_one_of_pos (div_pos hApPos (by linarith : 0 < A1))
      have hneg : -Real.log (Ap / A1) = Real.log (A1 / Ap) := by
        rw [← Real.log_inv, inv_div]
      have hdiv : (1 - p) / 4 ≤ (A1 - Ap) / A1 := by
        rw [le_div_iff₀ (by linarith : 0 < A1)]; nlinarith
      have hid : 1 - Ap / A1 = (A1 - Ap) / A1 := by field_simp
      linarith
    have hRDiff : (1 - p) / 4 ≤ R₁ - Rp := by
      rw [hR₁Eq, hRpEq, Real.logb, Real.logb, ← sub_div, ← Real.log_div (by linarith) hApPos.ne']
      exact hLogRatio.trans (le_div_self (by linarith) hLog2Pos hLog2Lt1.le)
    have hR₀ : 1 / 2 ≤ net.powerUserRate (pf m).1 0 := by
      rw [hRateEq (pf m) (hpf m) 0, Real.logb]
      have h2log : 2 * Real.log (1 + p₀) = Real.log ((1 + p₀) ^ (2 : ℕ)) := by
        rw [Real.log_pow]; norm_num
      have hle2 : Real.log 2 ≤ 2 * Real.log (1 + p₀) := by
        rw [h2log]; exact Real.log_le_log (by norm_num) (by nlinarith only [hp₀Lo])
      rw [le_div_iff₀ hLog2Pos]; linarith only [hle2]
    have ht₀Inv : net.offloadedBits y 0 / (4 * net.p2QuadAux (pf m).1 0) =
        net.powerUserRate (pf m).1 0 / 4 := by
      have htEq : net.p2QuadAux (pf m).1 0 = 1 / (2 * net.powerUserRate (pf m).1 0) := by
        rw [p2QuadAux_apply, Optimization.quadMinAux_def, mul_one]
      have hBits0 : net.offloadedBits y 0 = 1 / 2 := by
        rw [offloadedBits_apply, Fin.sum_univ_two]; norm_num [net, p2TwoCellNet, y, p2TwoCellY]
      rw [htEq, hBits0]
      have hRpos := hC_rate (pf m) (hpf m) 0
      field_simp
    have hFracQuad : (1 - p) / 4 ≤ (1 / Rp ^ 2 - 1 / R₁ ^ 2) := by
      have hid : 1 / Rp ^ 2 - 1 / R₁ ^ 2 = (R₁ - Rp) * (R₁ + Rp) / (Rp ^ 2 * R₁ ^ 2) := by
        field_simp; ring
      have hden : Rp ^ 2 * R₁ ^ 2 ≤ R₁ + Rp := by
        have h1 : Rp ^ 2 ≤ 1 := by nlinarith only [hRpPos, hRpLeR₁, hR₁Le1]
        have h2 : R₁ ^ 2 ≤ R₁ := by nlinarith only [hR₁Pos, hR₁Le1]
        have h3 : Rp ^ 2 * R₁ ^ 2 ≤ 1 * R₁ := mul_le_mul h1 h2 (by positivity) (by norm_num)
        linarith only [h3, hRpPos]
      have hge1 : 1 ≤ (R₁ + Rp) / (Rp ^ 2 * R₁ ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; linarith only [hden]
      rw [hid, mul_div_assoc]
      calc (1 - p) / 4 ≤ R₁ - Rp := hRDiff
        _ = (R₁ - Rp) * 1 := (mul_one _).symm
        _ ≤ (R₁ - Rp) * ((R₁ + Rp) / (Rp ^ 2 * R₁ ^ 2)) :=
          mul_le_mul_of_nonneg_left hge1 (by linarith only [hRpLeR₁])
    have hCommDiff : (1 / 100 : ℝ) * (1 - p) ≤
        net.offloadedBits y 0 * Optimization.quadMinSurrogate 1 Rp (net.p2QuadAux (pf m).1 0) -
          net.offloadedBits y 0 *
            Optimization.quadMinSurrogate 1 R₁ (net.p2QuadAux (pf m).1 0) := by
      simp only [Optimization.quadMinSurrogate_def, one_pow, mul_one]
      have htPos := p2QuadAux_pos net (hC_rate (pf m) (hpf m) 0)
      have hMul : net.offloadedBits y 0 *
            (net.p2QuadAux (pf m).1 0 + 1 / (4 * net.p2QuadAux (pf m).1 0 * Rp ^ 2)) -
          net.offloadedBits y 0 *
            (net.p2QuadAux (pf m).1 0 + 1 / (4 * net.p2QuadAux (pf m).1 0 * R₁ ^ 2)) =
          (net.offloadedBits y 0 / (4 * net.p2QuadAux (pf m).1 0)) * (1 / Rp ^ 2 - 1 / R₁ ^ 2) := by
        field_simp; ring
      rw [hMul, ht₀Inv]
      have hProd : (1 / 8 : ℝ) * ((1 - p) / 4) ≤
          (net.powerUserRate (pf m).1 0 / 4) * (1 / Rp ^ 2 - 1 / R₁ ^ 2) :=
        mul_le_mul (by linarith only [hR₀]) hFracQuad (by linarith only [hqHi]) (by positivity)
      linarith only [hProd, hqHi]
    have hComp0 : net.offloadCompDelay pf₁.2 y 0 ≤ net.offloadCompDelay q.2 y 0 := by
      rw [offloadCompDelay_apply, offloadCompDelay_apply]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have hNumNn : 0 ≤ y.edgeFrac 0 j * net.taskSize 0 * net.cpuPerBit 0 :=
        mul_nonneg (mul_nonneg (hyNn 0 j) (hNet.taskSize_pos 0).le) (hNet.cpuPerBit_pos 0).le
      exact div_le_div_of_nonneg_left hNumNn (by linarith [(hqC.2.2 0 j).1])
        (by simpa [pf₁, p2TwoCellPf₁] using (hqC.2.2 0 j).2)
    have hUser1 := hUserDiff m q hqC hqArg hqTot 1
    have hW : ∀ k : Fin 2, net.sliceWeight k = 1 := fun _ ↦ rfl
    have hTh : ∀ k : Fin 2, net.delayThreshold k = 1 := fun _ ↦ rfl
    rw [delaySurrogate_def, delaySurrogate_def, Fin.sum_univ_two, Fin.sum_univ_two,
      hSlice 0, hSlice 1]
    simp only [Finset.sum_singleton, hW, hTh, one_mul]
    dsimp only [R₁, Rp] at hCommDiff
    linarith only [hCommDiff, hComp0, hUser1]
  exact ⟨hNet, hyFeas, hyNn, by norm_num [y, p2TwoCellY],
    ⟨pf₀, hpf₀, pf₁, hpf₁, fun h ↦ by
      have h0 := congrFun (congrFun (congrArg Prod.fst h) 0) 0
      norm_num [pf₀, pf₁, p2TwoCellPf₀, p2TwoCellPf₁] at h0⟩,
    hC_P, hC_F, hC_rate, hpf, hArg, hTot, hMin, hDesc, hSlack⟩

/-- Concrete 2-cell, 2-subchannel, 2-slice, 2-user witness on a non-degenerate continuum feasible
box `C` directly instantiating all hypotheses of `p2_mm_step_le`, `p2_mm_antitone`, and
`p2_mm_tendsto`, with strictly positive edge offloading and strict first-step MM descent. -/
theorem exists_p2_mm_witness :
    ∃ (net : MECNetwork 2 2 2 2) (y : OffloadingPlan 2 2)
      (C : Set ((Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ)))
      (pf : ℕ → (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ)),
      net.IsWellFormed ∧
      net.IsOffloadingFeasible y ∧
      (∀ u j, 0 ≤ y.edgeFrac u j) ∧
      0 < y.edgeFrac 0 0 ∧
      C.Nontrivial ∧
      (∀ q ∈ C, ∀ u n, 0 ≤ q.1 u n) ∧
      (∀ q ∈ C, ∀ u j, 0 ≤ q.2 u j) ∧
      (∀ q ∈ C, ∀ u, 0 < net.powerUserRate q.1 u) ∧
      (∀ m, pf m ∈ C) ∧
      (∀ m u n,
        0 < net.rateSurrogateArg (pf (m + 1)).1 (net.rateSurrogateAux (pf m).1) u n) ∧
      (∀ m u,
        0 < net.totalRateSurrogate (pf (m + 1)).1 (net.rateSurrogateAux (pf m).1) u) ∧
      (∀ m, IsMinOn
        (fun q ↦ net.delaySurrogate y (net.p2QuadAux (pf m).1) (net.rateSurrogateAux (pf m).1)
          q.1 q.2)
        {q ∈ C | (∀ u n, 0 < net.rateSurrogateArg q.1 (net.rateSurrogateAux (pf m).1) u n) ∧
          ∀ u, 0 < net.totalRateSurrogate q.1 (net.rateSurrogateAux (pf m).1) u}
        (pf (m + 1))) ∧
      net.powerWeightedDelay y (pf 1).1 (pf 1).2 <
        net.powerWeightedDelay y (pf 0).1 (pf 0).2 := by
  obtain ⟨hNet, hyFeas, hyNn, hyPos, hNontriv, hC_P, hC_F, hC_rate, hpf, hArg, hTot, hMin,
    hDesc, _⟩ := p2TwoCellSetup
  exact ⟨p2TwoCellNet, p2TwoCellY, p2TwoCellC,
    fun m ↦ if m = 0 then p2TwoCellPf₀ else p2TwoCellPf₁,
    hNet, hyFeas, hyNn, hyPos, hNontriv, hC_P, hC_F, hC_rate, hpf, hArg, hTot, hMin, hDesc⟩

/-- Concrete 2-cell, 2-subchannel, 2-slice, 2-user witness instantiating `p2_alm_mm_step_le`,
`p2_alm_mm_antitone`, and `p2_alm_mm_tendsto` over a full 4D subchannel hypercube
`a.subchannel ∈ [0, 1]^(2×2)` (non-fixed `X`) with an active nonzero dual multiplier fixed point
`0 < (mult 1).c3Mult 0` and strict first-step `weightedDelayDeviation` descent. -/
theorem exists_p2_alm_mm_witness :
    ∃ (net : MECNetwork 2 2 2 2) (y : OffloadingPlan 2 2)
      (S : Set (RadioComputeAlloc 2 2 2))
      (alloc : ℕ → RadioComputeAlloc 2 2 2)
      (mult : ℕ → AugLagMultipliers 2 2 2 2) (ψ : ℕ → ℝ),
      net.IsWellFormed ∧
      net.IsOffloadingFeasible y ∧
      0 < y.edgeFrac 0 0 ∧
      S.Nontrivial ∧
      (∀ m, alloc m ∈ S) ∧
      (∀ m, net.IsContinuousRelaxedFeasible (alloc m)) ∧
      (∀ m, net.IsActiveOffloadingPair (alloc m) y) ∧
      (∀ m, 0 < ψ (m + 1)) ∧
      (0 < (mult 1).c3Mult 0) ∧
      (∀ m, net.augLagMultiplierUpdate (mult (m + 1)) (ψ (m + 1)) (alloc (m + 1)) =
        mult (m + 1)) ∧
      (∀ m u, 0 < ∑ j : Fin 2, y.edgeFrac u j →
        ∀ n, 0 < net.rateSurrogateArg (alloc (m + 1)).power
          (net.rateSurrogateAux (alloc m).power) u n) ∧
      (∀ m u, 0 < ∑ j : Fin 2, y.edgeFrac u j →
        0 < net.totalRateSurrogate (alloc (m + 1)).power
          (net.rateSurrogateAux (alloc m).power) u) ∧
      (∀ m, IsMinOn
        (fun a ↦ net.augLagFun y (net.p2QuadAuxSafe (alloc m).power)
          (net.rateSurrogateAux (alloc m).power) (mult (m + 1)) (ψ (m + 1)) a)
        {a ∈ S | (∀ u j, 0 < y.edgeFrac u j → 0 < a.cpuFreq u j) ∧
          ∀ u, 0 < ∑ j : Fin 2, y.edgeFrac u j →
            (∀ n, 0 < net.rateSurrogateArg a.power (net.rateSurrogateAux (alloc m).power) u n) ∧
            0 < net.totalRateSurrogate a.power (net.rateSurrogateAux (alloc m).power) u}
        (alloc (m + 1))) ∧
      net.weightedDelayDeviation (alloc 1) y < net.weightedDelayDeviation (alloc 0) y := by
  obtain ⟨hNet, hyFeas, _, hyPos, _, hC_P, _, hC_rate, hpf, hArg, hTot, _, hDesc,
    hSlack⟩ := p2TwoCellSetup
  let net := p2TwoCellNet; let y := p2TwoCellY
  let S : Set (RadioComputeAlloc 2 2 2) :=
    {a | (∀ u n, a.subchannel u n ∈ Set.Icc (0 : ℝ) 1) ∧ (a.power, a.cpuFreq) ∈ p2TwoCellC}
  let a₀ : RadioComputeAlloc 2 2 2 :=
    ⟨fun u n ↦ if u = n then 1 else 0, p2TwoCellPf₀.1, p2TwoCellPf₀.2⟩
  let a₁ : RadioComputeAlloc 2 2 2 :=
    ⟨fun u n ↦ if u = n then 1 else 0, p2TwoCellPf₁.1, p2TwoCellPf₁.2⟩
  let alloc : ℕ → RadioComputeAlloc 2 2 2 := fun m ↦ if m = 0 then a₀ else a₁
  let mult₁ : AugLagMultipliers 2 2 2 2 :=
    ⟨fun u ↦ if u = 0 then 1 / 100 else 0, 0, 0, 0, 0, 0⟩
  let mult : ℕ → AugLagMultipliers 2 2 2 2 := fun _ ↦ mult₁
  let ψ : ℕ → ℝ := fun _ ↦ 1
  have hSlice : ∀ k : Fin 2, net.sliceUsers k = {k} := fun k ↦ by
    ext u; simp [net, p2TwoCellNet, mem_sliceUsers_iff]
  have hCell : ∀ j : Fin 2, net.cellUsers j = {j} := fun j ↦ by
    ext u; simp [net, p2TwoCellNet, mem_cellUsers_iff]
  have hTotCpu : net.totalEdgeCpu = 4 := by
    rw [totalEdgeCpu_def, Fin.sum_univ_two]; norm_num [net, p2TwoCellNet]
  have ha₀S : a₀ ∈ S := ⟨fun u n ↦ by fin_cases u <;> fin_cases n <;> norm_num [a₀], hpf 0⟩
  have ha₁S : a₁ ∈ S := ⟨fun u n ↦ by fin_cases u <;> fin_cases n <;> norm_num [a₁], hpf 1⟩
  have haS : ∀ m, alloc m ∈ S := by
    rintro (_ | m)
    · exact ha₀S
    · exact ha₁S
  have hCont₀ : net.IsContinuousRelaxedFeasible a₀ := by
    rw [isContinuousRelaxedFeasible_iff]
    refine ⟨fun j n ↦ by rw [hCell j, Finset.sum_singleton]; fin_cases j <;> fin_cases n <;>
        norm_num [a₀],
      fun u n ↦ by fin_cases u <;> fin_cases n <;> norm_num [a₀],
      fun u n ↦ by fin_cases u <;> fin_cases n <;> norm_num [a₀],
      fun u ↦ by rw [Fin.sum_univ_two]; fin_cases u <;> norm_num [net, p2TwoCellNet, a₀,
        p2TwoCellPf₀],
      fun u n ↦ by fin_cases u <;> fin_cases n <;> norm_num [net, p2TwoCellNet, a₀, p2TwoCellPf₀],
      fun k ↦ by rw [hSlice k, Finset.sum_singleton, Fin.sum_univ_two]; fin_cases k <;>
        norm_num [net, p2TwoCellNet, a₀],
      fun k ↦ by rw [hSlice k, Finset.sum_singleton, Fin.sum_univ_two, hTotCpu]; fin_cases k <;>
        norm_num [net, p2TwoCellNet, a₀, p2TwoCellPf₀],
      fun _ _ ↦ by norm_num [a₀, p2TwoCellPf₀]⟩
  have hCont₁ : net.IsContinuousRelaxedFeasible a₁ := by
    rw [isContinuousRelaxedFeasible_iff]
    refine ⟨fun j n ↦ by rw [hCell j, Finset.sum_singleton]; fin_cases j <;> fin_cases n <;>
        norm_num [a₁],
      fun u n ↦ by fin_cases u <;> fin_cases n <;> norm_num [a₁],
      fun u n ↦ by fin_cases u <;> fin_cases n <;> norm_num [a₁],
      fun u ↦ by rw [Fin.sum_univ_two]; fin_cases u <;> norm_num [net, p2TwoCellNet, a₁,
        p2TwoCellPf₁],
      fun u n ↦ by fin_cases u <;> fin_cases n <;> norm_num [net, p2TwoCellNet, a₁, p2TwoCellPf₁],
      fun k ↦ by rw [hSlice k, Finset.sum_singleton, Fin.sum_univ_two]; fin_cases k <;>
        norm_num [net, p2TwoCellNet, a₁],
      fun k ↦ by rw [hSlice k, Finset.sum_singleton, Fin.sum_univ_two, hTotCpu]; fin_cases k <;>
        norm_num [net, p2TwoCellNet, a₁, p2TwoCellPf₁],
      fun _ _ ↦ by norm_num [a₁, p2TwoCellPf₁]⟩
  have hFeas : ∀ m, net.IsContinuousRelaxedFeasible (alloc m) := by
    rintro (_ | m)
    · exact hCont₀
    · exact hCont₁
  have hAct : ∀ m, net.IsActiveOffloadingPair (alloc m) y := fun m ↦ by
    refine ⟨fun u _ ↦ ?_, fun u j _ ↦ ?_⟩
    · rw [userDataRate_eq_powerUserRate_of_continuousFeasible (hFeas m) u]
      exact hC_rate _ (haS m).2 u
    · have h := ((haS m).2.2.2 u j).1; linarith
  have hFix : ∀ m, net.augLagMultiplierUpdate (mult (m + 1)) (ψ (m + 1)) (alloc (m + 1)) =
      mult (m + 1) := fun m ↦ by
    have hm1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [alloc, mult, ψ, hm1, ↓reduceIte]
    ext u
    · have hu01 : u = 0 ∨ u = 1 := by fin_cases u <;> decide
      rcases hu01 with rfl | rfl
      · rw [augLagMultiplierUpdate_c3Mult, Optimization.ineqAugLagUpdate_def]
        have h0 : net.c3Residual a₁.power 0 = 0 := by
          simp [c3Residual_apply, a₁, p2TwoCellPf₁, net, p2TwoCellNet]
        rw [h0]; norm_num [mult₁]
      · rw [augLagMultiplierUpdate_c3Mult, Optimization.ineqAugLagUpdate_def]
        have h1 : net.c3Residual a₁.power 1 = 0 := by
          simp [c3Residual_apply, a₁, p2TwoCellPf₁, net, p2TwoCellNet]
        rw [h1]; norm_num [mult₁]
    · rw [augLagMultiplierUpdate_c7Mult]
      exact Optimization.ineqAugLagUpdate_eq_zero_of_add_mul_nonpos
        (by simpa [mult₁] using c7Residual_nonpos_of_feasible hCont₁ _)
    · rw [augLagMultiplierUpdate_c1Mult]
      exact Optimization.ineqAugLagUpdate_eq_zero_of_add_mul_nonpos
        (by simpa [mult₁] using c1Residual_nonpos_of_feasible hCont₁ _ _)
    · rw [augLagMultiplierUpdate_c6Mult]
      exact Optimization.ineqAugLagUpdate_eq_zero_of_add_mul_nonpos
        (by simpa [mult₁] using c6Residual_nonpos_of_feasible hCont₁ _)
    · rw [augLagMultiplierUpdate_c22Mult]
      exact Optimization.ineqAugLagUpdate_eq_zero_of_add_mul_nonpos
        (by simpa [mult₁] using c22Residual_nonpos_of_feasible hCont₁ _ _)
    · rw [augLagMultiplierUpdate_c31Mult]
      exact Optimization.ineqAugLagUpdate_eq_zero_of_add_mul_nonpos
        (by simpa [mult₁] using c31Residual_nonpos_of_feasible hCont₁ _ _)
  have hPowEqAll : ∀ m,
      (alloc m).power = (if m = 0 then p2TwoCellPf₀ else p2TwoCellPf₁).1 := by
    intro m; by_cases hm : m = 0 <;> simp [alloc, hm, a₀, a₁]
  have hMin : ∀ m, IsMinOn
      (fun a ↦ net.augLagFun y (net.p2QuadAuxSafe (alloc m).power)
        (net.rateSurrogateAux (alloc m).power) (mult (m + 1)) (ψ (m + 1)) a)
      {a ∈ S | (∀ u j, 0 < y.edgeFrac u j → 0 < a.cpuFreq u j) ∧
        ∀ u, 0 < ∑ j : Fin 2, y.edgeFrac u j →
          (∀ n, 0 < net.rateSurrogateArg a.power (net.rateSurrogateAux (alloc m).power) u n) ∧
          0 < net.totalRateSurrogate a.power (net.rateSurrogateAux (alloc m).power) u}
      (alloc (m + 1)) := by
    intro m q ⟨hqS, _, hqSurr⟩
    have hm1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have hSumPos : ∀ u : Fin 2, 0 < ∑ j : Fin 2, y.edgeFrac u j := fun u ↦ by
      rw [Fin.sum_univ_two]; fin_cases u <;> norm_num [y, p2TwoCellY]
    have hPowEq := hPowEqAll m
    have hAuxSafe : net.p2QuadAuxSafe (alloc m).power = net.p2QuadAux (alloc m).power := by
      funext u
      exact p2QuadAuxSafe_eq_p2QuadAux net _ (hC_rate _ (haS m).2 u)
    change net.augLagFun y (net.p2QuadAuxSafe (alloc m).power)
        (net.rateSurrogateAux (alloc m).power) (mult (m + 1)) (ψ (m + 1)) (alloc (m + 1)) ≤
      net.augLagFun y (net.p2QuadAuxSafe (alloc m).power)
        (net.rateSurrogateAux (alloc m).power) (mult (m + 1)) (ψ (m + 1)) q
    simp only [alloc, mult, ψ, hm1, ↓reduceIte]
    rw [hAuxSafe, hPowEq,
      augLagFun_eq_delaySurrogate_of_fixedPoint y _ _ zero_lt_one hCont₁
        (by simpa [alloc, mult, ψ, hm1] using hFix m)]
    have hqSurr0 := hqSurr 0 (hSumPos 0)
    dsimp only [net, y] at hqSurr0
    rw [hPowEq] at hqSurr0
    have hSlackM := hSlack m (q.power, q.cpuFreq) hqS.2 hqSurr0.1 hqSurr0.2
    have hqOff : q.power 0 1 = 0 := by
      have hle := (hqS.2.1 0 1).2; simp only [Fin.reduceEq, ↓reduceIte] at hle
      linarith [(hqS.2.1 0 1).1]
    have hc3_0 : (1 / 100 : ℝ) * (q.power 0 0 - 1) ≤
        Optimization.ineqAugLagTerm 1 (mult₁.c3Mult 0) (net.c3Residual q.power 0) := by
      have hc3Res : net.c3Residual q.power 0 = q.power 0 0 - 1 := by
        rw [c3Residual_apply, Fin.sum_univ_two, hqOff]; simp [net, p2TwoCellNet]
      rw [hc3Res]
      simpa [mult₁] using mul_le_ineqAugLagTerm zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 100)
    have hZeroTerm : ∀ μ g : ℝ, μ = 0 → 0 ≤ Optimization.ineqAugLagTerm 1 μ g := by
      rintro μ g rfl
      have h := Optimization.ineqAugLagTerm_ge (ψ := (1 : ℝ)) zero_lt_one (μ := 0) (g := g)
      linarith
    have hc3_1 : 0 ≤ Optimization.ineqAugLagTerm 1 (mult₁.c3Mult 1) (net.c3Residual q.power 1) :=
      hZeroTerm _ _ (by simp [mult₁])
    have hc7 : 0 ≤ ∑ k : Fin 2,
        Optimization.ineqAugLagTerm 1 (mult₁.c7Mult k) (net.c7Residual q.cpuFreq k) :=
      Finset.sum_nonneg fun k _ ↦ hZeroTerm _ _ rfl
    have hc1 : 0 ≤ ∑ j : Fin 2, ∑ n : Fin 2,
        Optimization.ineqAugLagTerm 1 (mult₁.c1Mult j n) (net.c1Residual q.subchannel j n) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hZeroTerm _ _ rfl
    have hc6 : 0 ≤ ∑ k : Fin 2,
        Optimization.ineqAugLagTerm 1 (mult₁.c6Mult k) (net.c6Residual q.subchannel k) :=
      Finset.sum_nonneg fun _ _ ↦ hZeroTerm _ _ rfl
    have hc22 : 0 ≤ ∑ u : Fin 2, ∑ n : Fin 2,
        Optimization.ineqAugLagTerm 1 (mult₁.c22Mult u n) (c22Residual q.subchannel u n) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hZeroTerm _ _ rfl
    have hc31 : 0 ≤ ∑ u : Fin 2, ∑ n : Fin 2,
        Optimization.ineqAugLagTerm 1 (mult₁.c31Mult u n)
          (net.c31Residual q.subchannel q.power u n) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hZeroTerm _ _ rfl
    rw [augLagFun_def, Fin.sum_univ_two (f := fun u ↦
      Optimization.ineqAugLagTerm 1 (mult₁.c3Mult u) (net.c3Residual q.power u))]
    dsimp only [a₁] at hSlackM ⊢
    linarith
  have hXP0 : ∀ u n, a₀.subchannel u n * a₀.power u n = a₀.power u n :=
    subchannel_mul_power_eq_of_c31
      ((isDecoupledRadioComputeFeasible_iff_continuousRelaxed net a₀).mpr hCont₀)
  have hXP1 : ∀ u n, a₁.subchannel u n * a₁.power u n = a₁.power u n :=
    subchannel_mul_power_eq_of_c31
      ((isDecoupledRadioComputeFeasible_iff_continuousRelaxed net a₁).mpr hCont₁)
  have hDesc0 : net.powerWeightedDelay y p2TwoCellPf₁.1 p2TwoCellPf₁.2 <
      net.powerWeightedDelay y p2TwoCellPf₀.1 p2TwoCellPf₀.2 := hDesc
  have hDesc' : net.weightedDelayDeviation (alloc 1) y <
      net.weightedDelayDeviation (alloc 0) y := by
    simp only [alloc, one_ne_zero, ↓reduceIte]
    rw [weightedDelayDeviation_eq_powerWeightedDelay_add_localDelay net a₁ y hXP1,
      weightedDelayDeviation_eq_powerWeightedDelay_add_localDelay net a₀ y hXP0]
    dsimp only [a₀, a₁]
    linarith [hDesc0]
  have hArg' : ∀ m u, 0 < ∑ j : Fin 2, y.edgeFrac u j →
      ∀ n, 0 < net.rateSurrogateArg (alloc (m + 1)).power
        (net.rateSurrogateAux (alloc m).power) u n := by
    intro m u _ n
    dsimp only [net]
    rw [hPowEqAll (m + 1), hPowEqAll m]
    exact hArg m u n
  have hTot' : ∀ m u, 0 < ∑ j : Fin 2, y.edgeFrac u j →
      0 < net.totalRateSurrogate (alloc (m + 1)).power
        (net.rateSurrogateAux (alloc m).power) u := by
    intro m u _
    dsimp only [net]
    rw [hPowEqAll (m + 1), hPowEqAll m]
    exact hTot m u
  refine ⟨net, y, S, alloc, mult, ψ, hNet, hyFeas, hyPos, ?_, haS, hFeas, hAct,
    fun _ ↦ zero_lt_one, by norm_num [mult, mult₁], hFix, hArg', hTot', hMin, hDesc'⟩
  exact ⟨a₀, ha₀S, a₁, ha₁S, fun h ↦ by
    have h0 := congrFun (congrFun (congrArg RadioComputeAlloc.cpuFreq h) 0) 0
    norm_num [a₀, a₁, p2TwoCellPf₀, p2TwoCellPf₁] at h0⟩

end Witness

end Papers.arxiv_2101_03405
