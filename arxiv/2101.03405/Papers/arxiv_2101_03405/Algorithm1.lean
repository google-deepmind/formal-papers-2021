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

public import PaperLib.Optimization.Fractional.ConvexSurrogates
public import PaperLib.Optimization.Fractional.RatioQuadTransform
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2101_03405.AugmentedLagrangian
public import Papers.arxiv_2101_03405.Convexification
public import Papers.arxiv_2101_03405.Decomposition
public import Papers.arxiv_2101_03405.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Algorithm 1 Auxiliary Optimality, MM Descent, and Alternating Convergence

Formalization of Step 3's closed-form auxiliary slack variable updates, Majorization-Minimization
(MM) descent for the convexified `P2` subproblem, full Augmented Lagrangian + MM inner convergence
over `RadioComputeAlloc`, and global alternating-minimization descent and convergence for
Algorithm 1 in Sheyda Zarandi and Hina Tabassum (*Delay Minimization in Sliced Multi-Cell Mobile
Edge Computing (MEC) Systems*, `arXiv:2101.03405v1`). Joint 2-cell non-vacuity witnesses for these
theorems are formalized in `Papers.arxiv_2101_03405.Algorithm1Witnesses`.

## Main declarations

- **Closed-form auxiliary variable optimality**: `rateSurrogate_le_aux`,
  `isMaxOn_rateSurrogate_aux`, `isMinOn_p2QuadSurrogate_aux`, and `MECNetwork.p2QuadAuxSafe`.
- **Inner MM and ALM+MM descent and convergence for `P2`**: `powerWeightedDelay_ge_of_nonneg`,
  `p2_mm_step_le`, `p2_mm_antitone`, `p2_mm_tendsto`, `ineqAugLagTerm_eq_zero_of_update_eq`,
  `augLagFun_eq_delaySurrogate_of_fixedPoint`, `p2_alm_mm_step_le`, `p2_alm_mm_antitone`, and
  `p2_alm_mm_tendsto`.
- **Outer alternating optimization between `P1` and `P2` (Algorithm 1)**:
  `outer_alternating_step_le`, `outer_alternating_antitone`, `outer_alternating_tendsto`,
  `MECNetwork.IsInnerAlmMmChain`, `algorithm1_step_le`, `algorithm1_antitone`, and
  `algorithm1_tendsto`.

## Source correspondence

Formalizes Section IV (Step 3 slack-variable update and Algorithm 1) of
`minor_revision_paper.tex` (`arXiv:2101.03405v1`).

## Formalization notes

Step 3 / Algorithm 1 line 8 states `z_{u,n} = \sqrt{p^*_{u,n} h_{u,m_u,n}} / (I_{u,n} + \sigma^2)`
without recording the domain restriction `0 < net.rateSurrogateArg P Z u n` needed for
`MECNetwork.rateSurrogate` majorization; `isMaxOn_rateSurrogate_aux` proves global optimality on
that positive-argument domain.
-/

public section

namespace Papers.arxiv_2101_03405

/-! ### Step 3 closed-form auxiliary variable optimality -/

section Step3AuxiliaryOptimality

variable {M N K U : ℕ}

/-- Pointwise optimality of `net.rateSurrogateAux P`: on `{Z | 0 < net.rateSurrogateArg P Z u n}`
for `0 ≤ P`, `net.rateSurrogateAux P` maximizes `net.rateSurrogate P · u n`. -/
theorem rateSurrogate_le_aux {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (Z : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N)
    (hArg : 0 < net.rateSurrogateArg P Z u n) :
    net.rateSurrogate P Z u n ≤ net.rateSurrogate P (net.rateSurrogateAux P) u n := by
  rw [rateSurrogate_rateSurrogateAux hNet hP u n]
  exact rateSurrogate_le hNet hP Z u n hArg

/-- Exact per-coordinate global optimality of `z* = net.rateSurrogateAux P u n` maximizing
`z ↦ Optimization.logSinrSurrogate net.bandwidth (h_{u,m_u,n} p_{u,n}) (I_{u,n}(P) + \sigma^2) z`
over the positive-SINR-argument domain `{z | 0 < 1 + quadMaxSurrogate ... z}`. -/
theorem isMaxOn_rateSurrogate_aux {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (u : Fin U) (n : Fin N) :
    IsMaxOn
      (fun z : ℝ ↦ Optimization.logSinrSurrogate net.bandwidth
        (net.channelGain u (net.assignedServer u) n * P u n)
        (net.powerInterference P u n + net.noisePower) z)
      {z : ℝ | 0 < 1 + Optimization.quadMaxSurrogate
        (net.channelGain u (net.assignedServer u) n * P u n)
        (net.powerInterference P u n + net.noisePower) z}
      (net.rateSurrogateAux P u n) := by
  rw [isMaxOn_iff]
  intro z hz
  have hs : 0 ≤ net.channelGain u (net.assignedServer u) n * P u n :=
    mul_nonneg (hNet.channelGain_nonneg u (net.assignedServer u) n) (hP u n)
  have hd : 0 < net.powerInterference P u n + net.noisePower :=
    add_pos_of_nonneg_of_pos (powerInterference_nonneg hNet hP u n) hNet.noisePower_pos
  rw [rateSurrogateAux_apply, Optimization.logSinrSurrogate_quadMaxAux hs hd]
  exact Optimization.logSinrSurrogate_le hNet.bandwidth_pos.le hs hd hz

/-- Exact positive-domain global optimality of `t* = net.p2QuadAux P` minimizing
`t ↦ net.p2QuadSurrogate y P F t` over `{t : Fin U → ℝ | ∀ u, 0 < t u}`. -/
theorem isMinOn_p2QuadSurrogate_aux {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    {P : Fin U → Fin N → ℝ} (F : Fin U → Fin M → ℝ)
    (hRate : ∀ u : Fin U, 0 < net.powerUserRate P u) :
    IsMinOn (fun t : Fin U → ℝ ↦ net.p2QuadSurrogate y P F t)
      {t : Fin U → ℝ | ∀ u : Fin U, 0 < t u} (net.p2QuadAux P) := by
  rw [isMinOn_iff]
  intro t ht
  rw [p2QuadSurrogate_p2QuadAux net y P F hRate]
  exact powerWeightedDelay_le_p2QuadSurrogate hNet hy P F ht (fun u _ ↦ hRate u)

end Step3AuxiliaryOptimality

/-! ### Inner MM descent and outer alternating optimization convergence -/

section Algorithm1Convergence

variable {M N K U : ℕ}

/-- Lower bound on `MECNetwork.powerWeightedDelay` for `0 ≤ y.edgeFrac`, `0 ≤ P`, and `0 ≤ F`. -/
theorem powerWeightedDelay_ge_of_nonneg {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    {F : Fin U → Fin M → ℝ} (hF : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ F u j) :
    - ∑ k : Fin K, ∑ _ ∈ net.sliceUsers k, net.sliceWeight k * net.delayThreshold k ≤
      net.powerWeightedDelay y P F := by
  rw [powerWeightedDelay_def]
  simp_rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
  have hBits : 0 ≤ net.offloadedBits y u := by
    rw [offloadedBits_apply]
    exact mul_nonneg (Finset.sum_nonneg fun j _ ↦ hy u j) (hNet.taskSize_pos u).le
  have hComm : 0 ≤ net.offloadedBits y u / net.powerUserRate P u :=
    div_nonneg hBits (powerUserRate_nonneg hNet hP u)
  have hHo : 0 ≤ net.handoffDelaySum y u := by
    rw [handoffDelaySum_apply]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hy u j) (hNet.handoffDelay_nonneg (net.assignedServer u) j)
  have hComp : 0 ≤ net.offloadCompDelay F y u := by
    rw [offloadCompDelay_apply]
    exact Finset.sum_nonneg fun j _ ↦
      div_nonneg
        (mul_nonneg (mul_nonneg (hy u j) (hNet.taskSize_pos u).le) (hNet.cpuPerBit_pos u).le)
        (hF u j)
  have hW : 0 ≤ net.sliceWeight k := (hNet.sliceWeight_pos k).le
  nlinarith

/-- Single-step Majorization-Minimization (MM) descent for the `P2` two-stage delay surrogate
`MECNetwork.delaySurrogate`. -/
theorem p2_mm_step_le {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    (C : Set ((Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ)))
    (hC_P : ∀ pf ∈ C, ∀ u n, 0 ≤ pf.1 u n)
    (hC_rate : ∀ pf ∈ C, ∀ u, 0 < net.powerUserRate pf.1 u)
    {pf₀ pf₁ : (Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ)}
    (hpf₀ : pf₀ ∈ C) (hpf₁ : pf₁ ∈ C)
    (hArg₁ : ∀ u n, 0 < net.rateSurrogateArg pf₁.1 (net.rateSurrogateAux pf₀.1) u n)
    (hTot₁ : ∀ u, 0 < net.totalRateSurrogate pf₁.1 (net.rateSurrogateAux pf₀.1) u)
    (hMin : IsMinOn
      (fun pf ↦ net.delaySurrogate y (net.p2QuadAux pf₀.1) (net.rateSurrogateAux pf₀.1)
        pf.1 pf.2)
      {pf ∈ C | (∀ u n, 0 < net.rateSurrogateArg pf.1 (net.rateSurrogateAux pf₀.1) u n) ∧
        ∀ u, 0 < net.totalRateSurrogate pf.1 (net.rateSurrogateAux pf₀.1) u}
      pf₁) :
    net.powerWeightedDelay y pf₁.1 pf₁.2 ≤ net.powerWeightedDelay y pf₀.1 pf₀.2 := by
  let t₀ := net.p2QuadAux pf₀.1
  let Z₀ := net.rateSurrogateAux pf₀.1
  have ht₀ : ∀ u, 0 < t₀ u := fun u ↦ p2QuadAux_pos net (hC_rate pf₀ hpf₀ u)
  have hArg₀ : ∀ u n, 0 < net.rateSurrogateArg pf₀.1 Z₀ u n :=
    fun u n ↦ one_add_rateSurrogateArg_aux_pos hNet (hC_P pf₀ hpf₀) u n
  have hTot₀ : ∀ u, 0 < net.totalRateSurrogate pf₀.1 Z₀ u := fun u ↦ by
    rw [totalRateSurrogate_rateSurrogateAux hNet (hC_P pf₀ hpf₀) u]
    exact hC_rate pf₀ hpf₀ u
  have hLow : net.powerWeightedDelay y pf₁.1 pf₁.2 ≤ net.delaySurrogate y t₀ Z₀ pf₁.1 pf₁.2 :=
    powerWeightedDelay_le_delaySurrogate hNet hy (hC_P pf₁ hpf₁) pf₁.2 ht₀ Z₀ hArg₁ hTot₁
  rw [isMinOn_iff] at hMin
  have hStep := hMin pf₀ ⟨hpf₀, hArg₀, hTot₀⟩
  rw [delaySurrogate_aux_eq hNet y (hC_P pf₀ hpf₀) pf₀.2 (hC_rate pf₀ hpf₀)] at hStep
  exact hLow.trans hStep

/-- Sequence Majorization-Minimization (MM) antitonicity for the `P2` two-stage delay surrogate.
-/
theorem p2_mm_antitone {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    (C : Set ((Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ)))
    (hC_P : ∀ pf ∈ C, ∀ u n, 0 ≤ pf.1 u n)
    (hC_rate : ∀ pf ∈ C, ∀ u, 0 < net.powerUserRate pf.1 u)
    (pf : ℕ → (Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ))
    (hpf : ∀ m, pf m ∈ C)
    (hArg : ∀ m u n, 0 < net.rateSurrogateArg (pf (m + 1)).1 (net.rateSurrogateAux (pf m).1) u n)
    (hTot : ∀ m u, 0 < net.totalRateSurrogate (pf (m + 1)).1 (net.rateSurrogateAux (pf m).1) u)
    (hMin : ∀ m, IsMinOn
      (fun q ↦ net.delaySurrogate y (net.p2QuadAux (pf m).1) (net.rateSurrogateAux (pf m).1)
        q.1 q.2)
      {q ∈ C | (∀ u n, 0 < net.rateSurrogateArg q.1 (net.rateSurrogateAux (pf m).1) u n) ∧
        ∀ u, 0 < net.totalRateSurrogate q.1 (net.rateSurrogateAux (pf m).1) u}
      (pf (m + 1))) :
    Antitone (fun m ↦ net.powerWeightedDelay y (pf m).1 (pf m).2) :=
  antitone_nat_of_succ_le fun m ↦
    p2_mm_step_le hNet hy C hC_P hC_rate (hpf m) (hpf (m + 1)) (hArg m) (hTot m) (hMin m)

/-- Convergence of the `P2` Majorization-Minimization objective sequence to its infimum when `F`
remains entrywise nonnegative. -/
theorem p2_mm_tendsto {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    (C : Set ((Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ)))
    (hC_P : ∀ pf ∈ C, ∀ u n, 0 ≤ pf.1 u n)
    (hC_F : ∀ pf ∈ C, ∀ u j, 0 ≤ pf.2 u j)
    (hC_rate : ∀ pf ∈ C, ∀ u, 0 < net.powerUserRate pf.1 u)
    (pf : ℕ → (Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ))
    (hpf : ∀ m, pf m ∈ C)
    (hArg : ∀ m u n, 0 < net.rateSurrogateArg (pf (m + 1)).1 (net.rateSurrogateAux (pf m).1) u n)
    (hTot : ∀ m u, 0 < net.totalRateSurrogate (pf (m + 1)).1 (net.rateSurrogateAux (pf m).1) u)
    (hMin : ∀ m, IsMinOn
      (fun q ↦ net.delaySurrogate y (net.p2QuadAux (pf m).1) (net.rateSurrogateAux (pf m).1)
        q.1 q.2)
      {q ∈ C | (∀ u n, 0 < net.rateSurrogateArg q.1 (net.rateSurrogateAux (pf m).1) u n) ∧
        ∀ u, 0 < net.totalRateSurrogate q.1 (net.rateSurrogateAux (pf m).1) u}
      (pf (m + 1))) :
    Filter.Tendsto (fun m ↦ net.powerWeightedDelay y (pf m).1 (pf m).2)
      Filter.atTop (nhds (⨅ m, net.powerWeightedDelay y (pf m).1 (pf m).2)) := by
  have hAnti := p2_mm_antitone hNet hy C hC_P hC_rate pf hpf hArg hTot hMin
  refine tendsto_atTop_ciInf hAnti ?_
  refine ⟨- ∑ k : Fin K, ∑ _ ∈ net.sliceUsers k, net.sliceWeight k * net.delayThreshold k, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact powerWeightedDelay_ge_of_nonneg hNet hy (hC_P (pf m) (hpf m)) (hC_F (pf m) (hpf m))

/-- Single outer alternating-optimization cycle between active `P1` (`net.p1FeasibleSet alloc₀`)
and active `P2` (`net.p2FeasibleSet y₁`) on `net.problemFeasibleSet` produces nonincreasing
weighted delay deviation. -/
theorem outer_alternating_step_le (net : MECNetwork M N K U)
    {alloc₀ alloc₁ : RadioComputeAlloc M N U} {y₀ y₁ : OffloadingPlan M U}
    (h₀₀ : (alloc₀, y₀) ∈ net.problemFeasibleSet)
    (h₀₁ : (alloc₀, y₁) ∈ net.problemFeasibleSet)
    (hy₁ : IsMinOn (fun y ↦ net.weightedDelayDeviation alloc₀ y)
      (net.p1FeasibleSet alloc₀) y₁)
    (halloc₁ : IsMinOn (fun alloc ↦ net.weightedDelayDeviation alloc y₁)
      (net.p2FeasibleSet y₁) alloc₁) :
    net.weightedDelayDeviation alloc₁ y₁ ≤ net.weightedDelayDeviation alloc₀ y₁ ∧
      net.weightedDelayDeviation alloc₀ y₁ ≤ net.weightedDelayDeviation alloc₀ y₀ := by
  rw [mem_problemFeasibleSet, isProblemFeasible_iff] at h₀₀ h₀₁
  rw [isMinOn_iff] at hy₁ halloc₁
  exact ⟨halloc₁ alloc₀ ⟨h₀₁.1, h₀₁.2.2⟩, hy₁ y₀ ⟨h₀₀.2.1, h₀₀.2.2⟩⟩

/-- Outer alternating optimization between active `P1` (`net.p1FeasibleSet (alloc m)`) and active
`P2` (`net.p2FeasibleSet (y (m + 1))`) generates a monotonically nonincreasing sequence of
objective values `m ↦ net.weightedDelayDeviation (alloc m) (y m)`. -/
theorem outer_alternating_antitone (net : MECNetwork M N K U)
    (alloc : ℕ → RadioComputeAlloc M N U) (y : ℕ → OffloadingPlan M U)
    (hxy : ∀ m, (alloc m, y m) ∈ net.problemFeasibleSet)
    (hxy' : ∀ m, (alloc m, y (m + 1)) ∈ net.problemFeasibleSet)
    (hy_min : ∀ m, IsMinOn (fun y' ↦ net.weightedDelayDeviation (alloc m) y')
      (net.p1FeasibleSet (alloc m)) (y (m + 1)))
    (halloc_min : ∀ m, IsMinOn (fun alloc' ↦ net.weightedDelayDeviation alloc' (y (m + 1)))
      (net.p2FeasibleSet (y (m + 1))) (alloc (m + 1))) :
    Antitone (fun m ↦ net.weightedDelayDeviation (alloc m) (y m)) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  have hStep := outer_alternating_step_le net (hxy m) (hxy' m) (hy_min m) (halloc_min m)
  exact hStep.1.trans hStep.2

/-- Global convergence of outer alternating optimization (`Algorithm 1`) over the active subproblem
fibers `net.p1FeasibleSet (alloc m)` and `net.p2FeasibleSet (y (m + 1))` for any well-formed
network: the monotonically nonincreasing weighted delay deviation sequence is bounded below and
converges to its infimum. -/
theorem outer_alternating_tendsto {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    (alloc : ℕ → RadioComputeAlloc M N U) (y : ℕ → OffloadingPlan M U)
    (hxy : ∀ m, (alloc m, y m) ∈ net.problemFeasibleSet)
    (hxy' : ∀ m, (alloc m, y (m + 1)) ∈ net.problemFeasibleSet)
    (hy_min : ∀ m, IsMinOn (fun y' ↦ net.weightedDelayDeviation (alloc m) y')
      (net.p1FeasibleSet (alloc m)) (y (m + 1)))
    (halloc_min : ∀ m, IsMinOn (fun alloc' ↦ net.weightedDelayDeviation alloc' (y (m + 1)))
      (net.p2FeasibleSet (y (m + 1))) (alloc (m + 1))) :
    Filter.Tendsto (fun m ↦ net.weightedDelayDeviation (alloc m) (y m))
      Filter.atTop (nhds (⨅ m, net.weightedDelayDeviation (alloc m) (y m))) := by
  have hAnti := outer_alternating_antitone net alloc y hxy hxy' hy_min halloc_min
  refine tendsto_atTop_ciInf hAnti ?_
  refine ⟨- ∑ k : Fin K, ∑ _ ∈ net.sliceUsers k, net.sliceWeight k * net.delayThreshold k, ?_⟩
  rintro _ ⟨m, rfl⟩
  have hm := hxy m
  rw [mem_problemFeasibleSet] at hm
  exact weightedDelayDeviation_ge_of_feasible hNet hm

/-- Positive-valued extension of `MECNetwork.p2QuadAux` defined to be `1` when
`net.powerUserRate P u ≤ 0` and `net.p2QuadAux P u` when `0 < net.powerUserRate P u`. -/
@[expose]
noncomputable def MECNetwork.p2QuadAuxSafe (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (u : Fin U) : ℝ :=
  if 0 < net.powerUserRate P u then net.p2QuadAux P u else 1

/-- `MECNetwork.p2QuadAuxSafe` is always strictly positive. -/
theorem p2QuadAuxSafe_pos (net : MECNetwork M N K U) (P : Fin U → Fin N → ℝ) (u : Fin U) :
    0 < net.p2QuadAuxSafe P u := by
  dsimp only [MECNetwork.p2QuadAuxSafe]
  split_ifs with hR
  · exact p2QuadAux_pos net hR
  · exact zero_lt_one

/-- `MECNetwork.p2QuadAuxSafe` agrees with `MECNetwork.p2QuadAux` whenever `0 < powerUserRate P u`.
-/
lemma p2QuadAuxSafe_eq_p2QuadAux (net : MECNetwork M N K U) (P : Fin U → Fin N → ℝ) {u : Fin U}
    (hR : 0 < net.powerUserRate P u) :
    net.p2QuadAuxSafe P u = net.p2QuadAux P u := by
  change (if 0 < net.powerUserRate P u then net.p2QuadAux P u else 1) = net.p2QuadAux P u
  split_ifs
  rfl

/-- ALM dual fixed-point complementarity: if `0 < ψ`, `g ≤ 0`, and
`Optimization.ineqAugLagUpdate ψ μ g = μ`, then the Augmented Lagrangian penalty term
`Optimization.ineqAugLagTerm ψ μ g` vanishes. -/
theorem ineqAugLagTerm_eq_zero_of_update_eq {ψ μ g : ℝ} (hψ : 0 < ψ) (hg : g ≤ 0)
    (hFix : Optimization.ineqAugLagUpdate ψ μ g = μ) :
    Optimization.ineqAugLagTerm ψ μ g = 0 := by
  have hμNn : 0 ≤ μ := by
    rw [← hFix]
    exact Optimization.ineqAugLagUpdate_nonneg ψ μ g
  by_cases hInact : μ + ψ * g ≤ 0
  · have hμ0 : μ = 0 := by
      rw [← hFix, Optimization.ineqAugLagUpdate_eq_zero_of_add_mul_nonpos hInact]
    exact Optimization.ineqAugLagTerm_eq_zero_of_add_mul_nonpos hψ hμ0 hInact
  · have hPos : 0 ≤ μ + ψ * g := le_of_not_ge hInact
    have hEq : μ + ψ * g = μ := by
      calc μ + ψ * g = Optimization.ineqAugLagUpdate ψ μ g := by
            rw [Optimization.ineqAugLagUpdate_def, max_eq_right hPos]
        _ = μ := hFix
    have hg0 : g = 0 := by nlinarith
    rw [Optimization.ineqAugLagTerm_eq_of_add_mul_nonneg hψ (by linarith), hg0]
    ring

/-- At any continuous-relaxed feasible allocation `alloc` and dual multiplier fixed point
`net.augLagMultiplierUpdate mult ψ alloc = mult` with `0 < ψ`, all six Augmented Lagrangian
penalty blocks vanish and `MECNetwork.augLagFun` equals `MECNetwork.delaySurrogate`. -/
theorem augLagFun_eq_delaySurrogate_of_fixedPoint {net : MECNetwork M N K U}
    (y : OffloadingPlan M U) (t : Fin U → ℝ) (Z : Fin U → Fin N → ℝ)
    {mult : AugLagMultipliers M N K U} {ψ : ℝ} (hψ : 0 < ψ)
    {alloc : RadioComputeAlloc M N U} (hAlloc : net.IsContinuousRelaxedFeasible alloc)
    (hFix : net.augLagMultiplierUpdate mult ψ alloc = mult) :
    net.augLagFun y t Z mult ψ alloc = net.delaySurrogate y t Z alloc.power alloc.cpuFreq := by
  have hc3 : ∀ u, Optimization.ineqAugLagTerm ψ (mult.c3Mult u)
      (net.c3Residual alloc.power u) = 0 := fun u ↦
    ineqAugLagTerm_eq_zero_of_update_eq hψ (c3Residual_nonpos_of_feasible hAlloc u)
      (congrFun (congrArg AugLagMultipliers.c3Mult hFix) u)
  have hc7 : ∀ k, Optimization.ineqAugLagTerm ψ (mult.c7Mult k)
      (net.c7Residual alloc.cpuFreq k) = 0 := fun k ↦
    ineqAugLagTerm_eq_zero_of_update_eq hψ (c7Residual_nonpos_of_feasible hAlloc k)
      (congrFun (congrArg AugLagMultipliers.c7Mult hFix) k)
  have hc1 : ∀ j n, Optimization.ineqAugLagTerm ψ (mult.c1Mult j n)
      (net.c1Residual alloc.subchannel j n) = 0 := fun j n ↦
    ineqAugLagTerm_eq_zero_of_update_eq hψ (c1Residual_nonpos_of_feasible hAlloc j n)
      (congrFun (congrFun (congrArg AugLagMultipliers.c1Mult hFix) j) n)
  have hc6 : ∀ k, Optimization.ineqAugLagTerm ψ (mult.c6Mult k)
      (net.c6Residual alloc.subchannel k) = 0 := fun k ↦
    ineqAugLagTerm_eq_zero_of_update_eq hψ (c6Residual_nonpos_of_feasible hAlloc k)
      (congrFun (congrArg AugLagMultipliers.c6Mult hFix) k)
  have hc22 : ∀ u n, Optimization.ineqAugLagTerm ψ (mult.c22Mult u n)
      (c22Residual alloc.subchannel u n) = 0 := fun u n ↦
    ineqAugLagTerm_eq_zero_of_update_eq hψ (c22Residual_nonpos_of_feasible hAlloc u n)
      (congrFun (congrFun (congrArg AugLagMultipliers.c22Mult hFix) u) n)
  have hc31 : ∀ u n, Optimization.ineqAugLagTerm ψ (mult.c31Mult u n)
      (net.c31Residual alloc.subchannel alloc.power u n) = 0 := fun u n ↦
    ineqAugLagTerm_eq_zero_of_update_eq hψ (c31Residual_nonpos_of_feasible hAlloc u n)
      (congrFun (congrFun (congrArg AugLagMultipliers.c31Mult hFix) u) n)
  rw [augLagFun_def net y t Z mult ψ alloc]
  simp only [hc3, hc7, hc1, hc6, hc22, hc31, Finset.sum_const_zero, add_zero]

lemma userDataRate_eq_powerUserRate_of_continuousFeasible {net : MECNetwork M N K U}
    {alloc : RadioComputeAlloc M N U} (hAlloc : net.IsContinuousRelaxedFeasible alloc)
    (u : Fin U) :
    net.userDataRate alloc u = net.powerUserRate alloc.power u := by
  have hDec : net.IsDecoupledRadioComputeFeasible alloc :=
    (isDecoupledRadioComputeFeasible_iff_continuousRelaxed net alloc).mpr hAlloc
  have hXP : ∀ u' n', alloc.subchannel u' n' * alloc.power u' n' = alloc.power u' n' :=
    subchannel_mul_power_eq_of_c31 hDec
  rw [userDataRate_apply, powerUserRate_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [subchannelRate_apply, powerSubchannelRate_apply, hXP u n]
  have hInt : net.interCellInterference alloc u n = net.powerInterference alloc.power u n := by
    rw [interCellInterference_apply, powerInterference_apply]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u' _ ↦ ?_
    rw [hXP u' n]
  rw [hInt]

/-- Single-step inner MM + ALM descent over full `RadioComputeAlloc M N U` allocations
`(X, P, F)`: minimizing `MECNetwork.augLagFun` (repaired Eq. (15)) at fixed `t₀, Z₀` and dual
fixed point `net.augLagMultiplierUpdate mult₁ ψ₁ alloc₁ = mult₁` over `S` (including `X`, `P`,
and `F`) yields nonincreasing `MECNetwork.weightedDelayDeviation`. -/
theorem p2_alm_mm_step_le {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    (S : Set (RadioComputeAlloc M N U))
    {alloc₀ alloc₁ : RadioComputeAlloc M N U}
    (halloc₀S : alloc₀ ∈ S) (_halloc₁S : alloc₁ ∈ S)
    (hFeas₀ : net.IsContinuousRelaxedFeasible alloc₀)
    (hFeas₁ : net.IsContinuousRelaxedFeasible alloc₁)
    (hAct₀ : net.IsActiveOffloadingPair alloc₀ y)
    {mult₁ : AugLagMultipliers M N K U} {ψ₁ : ℝ} (hψ₁ : 0 < ψ₁)
    (hFix₁ : net.augLagMultiplierUpdate mult₁ ψ₁ alloc₁ = mult₁)
    (hArg₁ : ∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j →
      ∀ n : Fin N, 0 < net.rateSurrogateArg alloc₁.power (net.rateSurrogateAux alloc₀.power) u n)
    (hTot₁ : ∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j →
      0 < net.totalRateSurrogate alloc₁.power (net.rateSurrogateAux alloc₀.power) u)
    (hMin : IsMinOn
      (fun a ↦ net.augLagFun y (net.p2QuadAuxSafe alloc₀.power)
        (net.rateSurrogateAux alloc₀.power) mult₁ ψ₁ a)
      {a ∈ S | (∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < a.cpuFreq u j) ∧
        ∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j →
          (∀ n : Fin N,
            0 < net.rateSurrogateArg a.power (net.rateSurrogateAux alloc₀.power) u n) ∧
          0 < net.totalRateSurrogate a.power (net.rateSurrogateAux alloc₀.power) u}
      alloc₁) :
    net.weightedDelayDeviation alloc₁ y ≤ net.weightedDelayDeviation alloc₀ y := by
  have hDec₀ : net.IsDecoupledRadioComputeFeasible alloc₀ :=
    (isDecoupledRadioComputeFeasible_iff_continuousRelaxed net alloc₀).mpr hFeas₀
  have hDec₁ : net.IsDecoupledRadioComputeFeasible alloc₁ :=
    (isDecoupledRadioComputeFeasible_iff_continuousRelaxed net alloc₁).mpr hFeas₁
  have hXP₀ : ∀ u n, alloc₀.subchannel u n * alloc₀.power u n = alloc₀.power u n :=
    subchannel_mul_power_eq_of_c31 hDec₀
  have hXP₁ : ∀ u n, alloc₁.subchannel u n * alloc₁.power u n = alloc₁.power u n :=
    subchannel_mul_power_eq_of_c31 hDec₁
  have hP₀ : ∀ u n, 0 ≤ alloc₀.power u n := fun u n ↦ (hFeas₀.2.2.2.2.1 u n).1
  have hP₁ : ∀ u n, 0 ≤ alloc₁.power u n := fun u n ↦ (hFeas₁.2.2.2.2.1 u n).1
  have hRate₀ : ∀ u, 0 < ∑ j : Fin M, y.edgeFrac u j → 0 < net.powerUserRate alloc₀.power u := by
    intro u hu
    rw [← userDataRate_eq_powerUserRate_of_continuousFeasible hFeas₀ u]
    exact hAct₀.1 u hu
  have hMem₀ : alloc₀ ∈ {a ∈ S |
      (∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < a.cpuFreq u j) ∧
      ∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j →
        (∀ n : Fin N,
          0 < net.rateSurrogateArg a.power (net.rateSurrogateAux alloc₀.power) u n) ∧
        0 < net.totalRateSurrogate a.power (net.rateSurrogateAux alloc₀.power) u} := by
    refine ⟨halloc₀S, hAct₀.2,
      fun u hu ↦ ⟨fun n ↦ one_add_rateSurrogateArg_aux_pos hNet hP₀ u n, ?_⟩⟩
    rw [totalRateSurrogate_rateSurrogateAux hNet hP₀ u]
    exact hRate₀ u hu
  have hMult₁ : mult₁.IsNonneg := by
    rw [← hFix₁]
    exact augLagMultiplierUpdate_isNonneg net mult₁ ψ₁ alloc₁
  have hLow : net.powerWeightedDelay y alloc₁.power alloc₁.cpuFreq ≤
      net.delaySurrogate y (net.p2QuadAuxSafe alloc₀.power) (net.rateSurrogateAux alloc₀.power)
        alloc₁.power alloc₁.cpuFreq :=
    powerWeightedDelay_le_delaySurrogate_of_active hNet hy hP₁ alloc₁.cpuFreq
      (fun u ↦ p2QuadAuxSafe_pos net alloc₀.power u) (net.rateSurrogateAux alloc₀.power)
      hArg₁ hTot₁
  have hEq₁ : net.delaySurrogate y (net.p2QuadAuxSafe alloc₀.power)
        (net.rateSurrogateAux alloc₀.power) alloc₁.power alloc₁.cpuFreq =
      net.augLagFun y (net.p2QuadAuxSafe alloc₀.power) (net.rateSurrogateAux alloc₀.power)
        mult₁ ψ₁ alloc₁ :=
    (augLagFun_eq_delaySurrogate_of_fixedPoint y (net.p2QuadAuxSafe alloc₀.power)
      (net.rateSurrogateAux alloc₀.power) hψ₁ hFeas₁ hFix₁).symm
  have hStep : net.augLagFun y (net.p2QuadAuxSafe alloc₀.power)
        (net.rateSurrogateAux alloc₀.power) mult₁ ψ₁ alloc₁ ≤
      net.augLagFun y (net.p2QuadAuxSafe alloc₀.power) (net.rateSurrogateAux alloc₀.power)
        mult₁ ψ₁ alloc₀ :=
    hMin hMem₀
  have hUp₀ : net.augLagFun y (net.p2QuadAuxSafe alloc₀.power)
        (net.rateSurrogateAux alloc₀.power) mult₁ ψ₁ alloc₀ ≤
      net.delaySurrogate y (net.p2QuadAuxSafe alloc₀.power) (net.rateSurrogateAux alloc₀.power)
        alloc₀.power alloc₀.cpuFreq :=
    augLagFun_le_delaySurrogate_of_feasible y (net.p2QuadAuxSafe alloc₀.power)
      (net.rateSurrogateAux alloc₀.power) hMult₁ hψ₁ hFeas₀
  have hEq₀ : net.delaySurrogate y (net.p2QuadAuxSafe alloc₀.power)
        (net.rateSurrogateAux alloc₀.power) alloc₀.power alloc₀.cpuFreq =
      net.powerWeightedDelay y alloc₀.power alloc₀.cpuFreq :=
    delaySurrogate_aux_eq_of_active hNet hy hP₀ alloc₀.cpuFreq (net.p2QuadAuxSafe alloc₀.power)
      hRate₀ (fun u hu ↦ p2QuadAuxSafe_eq_p2QuadAux net alloc₀.power (hRate₀ u hu))
  have hPowLe : net.powerWeightedDelay y alloc₁.power alloc₁.cpuFreq ≤
      net.powerWeightedDelay y alloc₀.power alloc₀.cpuFreq :=
    hLow.trans (hEq₁ ▸ hStep.trans (hUp₀.trans hEq₀.le))
  rw [weightedDelayDeviation_eq_powerWeightedDelay_add_localDelay net alloc₁ y hXP₁,
    weightedDelayDeviation_eq_powerWeightedDelay_add_localDelay net alloc₀ y hXP₀]
  linarith

/-- Sequence antitonicity for the full inner ALM + MM loop over `RadioComputeAlloc M N U`. -/
theorem p2_alm_mm_antitone {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    (S : Set (RadioComputeAlloc M N U))
    (alloc : ℕ → RadioComputeAlloc M N U)
    (hallocS : ∀ m, alloc m ∈ S)
    (hFeas : ∀ m, net.IsContinuousRelaxedFeasible (alloc m))
    (hAct : ∀ m, net.IsActiveOffloadingPair (alloc m) y)
    (mult : ℕ → AugLagMultipliers M N K U) (ψ : ℕ → ℝ)
    (hψ : ∀ m, 0 < ψ (m + 1))
    (hFix : ∀ m, net.augLagMultiplierUpdate (mult (m + 1)) (ψ (m + 1)) (alloc (m + 1)) =
      mult (m + 1))
    (hArg : ∀ m u, 0 < ∑ j : Fin M, y.edgeFrac u j →
      ∀ n : Fin N, 0 < net.rateSurrogateArg (alloc (m + 1)).power
        (net.rateSurrogateAux (alloc m).power) u n)
    (hTot : ∀ m u, 0 < ∑ j : Fin M, y.edgeFrac u j →
      0 < net.totalRateSurrogate (alloc (m + 1)).power
        (net.rateSurrogateAux (alloc m).power) u)
    (hMin : ∀ m, IsMinOn
      (fun a ↦ net.augLagFun y (net.p2QuadAuxSafe (alloc m).power)
        (net.rateSurrogateAux (alloc m).power) (mult (m + 1)) (ψ (m + 1)) a)
      {a ∈ S | (∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < a.cpuFreq u j) ∧
        ∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j →
          (∀ n : Fin N,
            0 < net.rateSurrogateArg a.power (net.rateSurrogateAux (alloc m).power) u n) ∧
          0 < net.totalRateSurrogate a.power (net.rateSurrogateAux (alloc m).power) u}
      (alloc (m + 1))) :
    Antitone (fun m ↦ net.weightedDelayDeviation (alloc m) y) :=
  antitone_nat_of_succ_le fun m ↦
    p2_alm_mm_step_le hNet hy S (hallocS m) (hallocS (m + 1)) (hFeas m) (hFeas (m + 1))
      (hAct m) (hψ m) (hFix m) (hArg m) (hTot m) (hMin m)

/-- Global convergence of the full inner ALM + MM sequence `m ↦ net.weightedDelayDeviation
(alloc m) y` over `RadioComputeAlloc M N U` (including `X`, `P`, `F`, and dual fixed points
`mult m`) to its infimum. -/
theorem p2_alm_mm_tendsto {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : net.IsOffloadingFeasible y)
    (S : Set (RadioComputeAlloc M N U))
    (alloc : ℕ → RadioComputeAlloc M N U)
    (hallocS : ∀ m, alloc m ∈ S)
    (hFeas : ∀ m, net.IsContinuousRelaxedFeasible (alloc m))
    (hAct : ∀ m, net.IsActiveOffloadingPair (alloc m) y)
    (mult : ℕ → AugLagMultipliers M N K U) (ψ : ℕ → ℝ)
    (hψ : ∀ m, 0 < ψ (m + 1))
    (hFix : ∀ m, net.augLagMultiplierUpdate (mult (m + 1)) (ψ (m + 1)) (alloc (m + 1)) =
      mult (m + 1))
    (hArg : ∀ m u, 0 < ∑ j : Fin M, y.edgeFrac u j →
      ∀ n : Fin N, 0 < net.rateSurrogateArg (alloc (m + 1)).power
        (net.rateSurrogateAux (alloc m).power) u n)
    (hTot : ∀ m u, 0 < ∑ j : Fin M, y.edgeFrac u j →
      0 < net.totalRateSurrogate (alloc (m + 1)).power
        (net.rateSurrogateAux (alloc m).power) u)
    (hMin : ∀ m, IsMinOn
      (fun a ↦ net.augLagFun y (net.p2QuadAuxSafe (alloc m).power)
        (net.rateSurrogateAux (alloc m).power) (mult (m + 1)) (ψ (m + 1)) a)
      {a ∈ S | (∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < a.cpuFreq u j) ∧
        ∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j →
          (∀ n : Fin N,
            0 < net.rateSurrogateArg a.power (net.rateSurrogateAux (alloc m).power) u n) ∧
          0 < net.totalRateSurrogate a.power (net.rateSurrogateAux (alloc m).power) u}
      (alloc (m + 1))) :
    Filter.Tendsto (fun m ↦ net.weightedDelayDeviation (alloc m) y)
      Filter.atTop (nhds (⨅ m, net.weightedDelayDeviation (alloc m) y)) := by
  have hAnti := p2_alm_mm_antitone hNet hy.edgeFrac_nonneg S alloc hallocS hFeas hAct
    mult ψ hψ hFix hArg hTot hMin
  refine tendsto_atTop_ciInf hAnti ?_
  refine ⟨- ∑ k : Fin K, ∑ _ ∈ net.sliceUsers k, net.sliceWeight k * net.delayThreshold k, ?_⟩
  rintro _ ⟨m, rfl⟩
  have hRadio : net.IsRadioComputeFeasible (alloc m) :=
    ((isDecoupledRadioComputeFeasible_iff_continuousRelaxed net (alloc m)).mpr (hFeas m)
      ).toRadioComputeFeasible
  exact weightedDelayDeviation_ge_of_feasible hNet ⟨hRadio, hy, hAct m⟩

/-- An allocation `alloc₁` is reachable from `alloc₀` at fixed offloading plan `y` via a finite
sequence of `K_in` inner Majorization-Minimization + Augmented Lagrangian steps (Algorithm 1
lines 3–8) over `S`. -/
@[expose]
def MECNetwork.IsInnerAlmMmChain (net : MECNetwork M N K U)
    (S : Set (RadioComputeAlloc M N U)) (y : OffloadingPlan M U)
    (alloc₀ alloc₁ : RadioComputeAlloc M N U) : Prop :=
  ∃ (K_in : ℕ) (a : Fin (K_in + 1) → RadioComputeAlloc M N U)
    (mult : Fin K_in → AugLagMultipliers M N K U) (ψ : Fin K_in → ℝ),
    a 0 = alloc₀ ∧ a (Fin.last K_in) = alloc₁ ∧
    (∀ r, a r ∈ S) ∧
    (∀ r, net.IsContinuousRelaxedFeasible (a r)) ∧
    (∀ r : Fin K_in, ∀ u j, 0 < y.edgeFrac u j → 0 < (a r.succ).cpuFreq u j) ∧
    (∀ r : Fin K_in, 0 < ψ r) ∧
    (∀ r : Fin K_in, net.augLagMultiplierUpdate (mult r) (ψ r) (a r.succ) = mult r) ∧
    (∀ r : Fin K_in, ∀ u, 0 < ∑ j : Fin M, y.edgeFrac u j →
      ∀ n : Fin N, 0 < net.rateSurrogateArg (a r.succ).power
        (net.rateSurrogateAux (a r.castSucc).power) u n) ∧
    (∀ r : Fin K_in, ∀ u, 0 < ∑ j : Fin M, y.edgeFrac u j →
      0 < net.totalRateSurrogate (a r.succ).power
        (net.rateSurrogateAux (a r.castSucc).power) u) ∧
    (∀ r : Fin K_in, IsMinOn
      (fun q ↦ net.augLagFun y (net.p2QuadAuxSafe (a r.castSucc).power)
        (net.rateSurrogateAux (a r.castSucc).power) (mult r) (ψ r) q)
      {q ∈ S | (∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < q.cpuFreq u j) ∧
        ∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j →
          (∀ n : Fin N, 0 < net.rateSurrogateArg q.power
            (net.rateSurrogateAux (a r.castSucc).power) u n) ∧
          0 < net.totalRateSurrogate q.power
            (net.rateSurrogateAux (a r.castSucc).power) u}
      (a r.succ))

/-- Single outer cycle of Algorithm 1 without exact global `P2` minimizers: `y₁` solves convex
subproblem `P1` over `net.p1FeasibleSet alloc₀`, and `alloc₁` is obtained from `alloc₀` via
`MECNetwork.IsInnerAlmMmChain`. Both half-steps produce nonincreasing weighted delay deviation. -/
theorem algorithm1_step_le {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    (S : Set (RadioComputeAlloc M N U))
    {alloc₀ alloc₁ : RadioComputeAlloc M N U} {y₀ y₁ : OffloadingPlan M U}
    (h₀₀ : (alloc₀, y₀) ∈ net.problemFeasibleSet)
    (h₀₁ : (alloc₀, y₁) ∈ net.problemFeasibleSet)
    (hy₁ : IsMinOn (fun y ↦ net.weightedDelayDeviation alloc₀ y)
      (net.p1FeasibleSet alloc₀) y₁)
    (hChain : net.IsInnerAlmMmChain S y₁ alloc₀ alloc₁) :
    net.weightedDelayDeviation alloc₁ y₁ ≤ net.weightedDelayDeviation alloc₀ y₁ ∧
      net.weightedDelayDeviation alloc₀ y₁ ≤ net.weightedDelayDeviation alloc₀ y₀ := by
  rw [mem_problemFeasibleSet, isProblemFeasible_iff] at h₀₀ h₀₁
  rw [isMinOn_iff] at hy₁
  have hP1 : net.weightedDelayDeviation alloc₀ y₁ ≤ net.weightedDelayDeviation alloc₀ y₀ :=
    hy₁ y₀ ⟨h₀₀.2.1, h₀₀.2.2⟩
  rcases hChain with ⟨K_in, a, mult, ψ, ha₀, haLast, haS, haFeas, haCpu, hψ, hFix, hArg, hTot,
    hMin⟩
  have hInd : ∀ (r : ℕ) (hr : r ≤ K_in),
      net.weightedDelayDeviation (a ⟨r, Nat.lt_succ_of_le hr⟩) y₁ ≤
        net.weightedDelayDeviation alloc₀ y₁ ∧
      net.IsActiveOffloadingPair (a ⟨r, Nat.lt_succ_of_le hr⟩) y₁ := by
    intro r
    induction r with
    | zero =>
      intro hr
      change net.weightedDelayDeviation (a 0) y₁ ≤ net.weightedDelayDeviation alloc₀ y₁ ∧
        net.IsActiveOffloadingPair (a 0) y₁
      rw [ha₀]
      exact ⟨le_rfl, h₀₁.2.2⟩
    | succ r ih =>
      intro hr
      have hr0 : r ≤ K_in := Nat.le_of_succ_le hr
      obtain ⟨hLePrev, hActPrev⟩ := ih hr0
      let k : Fin K_in := ⟨r, hr⟩
      have hkCast : a k.castSucc = a ⟨r, Nat.lt_succ_of_le hr0⟩ := rfl
      have hkSucc : a k.succ = a ⟨r + 1, Nat.lt_succ_of_le hr⟩ := rfl
      have hStep := p2_alm_mm_step_le hNet h₀₁.2.1.edgeFrac_nonneg S (haS k.castSucc) (haS k.succ)
        (haFeas k.castSucc) (haFeas k.succ) (hkCast ▸ hActPrev) (hψ k) (hFix k) (hArg k)
        (hTot k) (hMin k)
      have hActSucc : net.IsActiveOffloadingPair (a k.succ) y₁ := by
        refine ⟨fun u hu ↦ ?_, haCpu k⟩
        rw [userDataRate_eq_powerUserRate_of_continuousFeasible (haFeas k.succ) u]
        have hP : ∀ u' n', 0 ≤ (a k.succ).power u' n' := fun u' n' ↦
          ((haFeas k.succ).2.2.2.2.1 u' n').1
        exact (hTot k u hu).trans_le
          (totalRateSurrogate_le hNet hP (net.rateSurrogateAux (a k.castSucc).power) u
            (hArg k u hu))
      exact ⟨(hkSucc ▸ hStep).trans (hkCast ▸ hLePrev), hkSucc ▸ hActSucc⟩
  have hLast := (hInd K_in le_rfl).1
  have hEqLast : (⟨K_in, Nat.lt_succ_self K_in⟩ : Fin (K_in + 1)) = Fin.last K_in := rfl
  rw [hEqLast, haLast] at hLast
  exact ⟨hLast, hP1⟩

/-- Antitonicity of Algorithm 1 under exact `P1` minimization and finite inner MM+ALM steps
`MECNetwork.IsInnerAlmMmChain` on `P2` (without assuming exact global `P2` minimizers). -/
theorem algorithm1_antitone {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    (S : Set (RadioComputeAlloc M N U))
    (alloc : ℕ → RadioComputeAlloc M N U) (y : ℕ → OffloadingPlan M U)
    (hxy : ∀ m, (alloc m, y m) ∈ net.problemFeasibleSet)
    (hxy' : ∀ m, (alloc m, y (m + 1)) ∈ net.problemFeasibleSet)
    (hy_min : ∀ m, IsMinOn (fun y' ↦ net.weightedDelayDeviation (alloc m) y')
      (net.p1FeasibleSet (alloc m)) (y (m + 1)))
    (hChain : ∀ m, net.IsInnerAlmMmChain S (y (m + 1)) (alloc m) (alloc (m + 1))) :
    Antitone (fun m ↦ net.weightedDelayDeviation (alloc m) (y m)) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  have hStep := algorithm1_step_le hNet S (hxy m) (hxy' m) (hy_min m) (hChain m)
  exact hStep.1.trans hStep.2

/-- Global convergence of Algorithm 1 under exact `P1` minimization and finite inner MM+ALM
steps `MECNetwork.IsInnerAlmMmChain` on `P2`: `m ↦ net.weightedDelayDeviation (alloc m) (y m)`
is bounded below and converges to its infimum. -/
theorem algorithm1_tendsto {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    (S : Set (RadioComputeAlloc M N U))
    (alloc : ℕ → RadioComputeAlloc M N U) (y : ℕ → OffloadingPlan M U)
    (hxy : ∀ m, (alloc m, y m) ∈ net.problemFeasibleSet)
    (hxy' : ∀ m, (alloc m, y (m + 1)) ∈ net.problemFeasibleSet)
    (hy_min : ∀ m, IsMinOn (fun y' ↦ net.weightedDelayDeviation (alloc m) y')
      (net.p1FeasibleSet (alloc m)) (y (m + 1)))
    (hChain : ∀ m, net.IsInnerAlmMmChain S (y (m + 1)) (alloc m) (alloc (m + 1))) :
    Filter.Tendsto (fun m ↦ net.weightedDelayDeviation (alloc m) (y m))
      Filter.atTop (nhds (⨅ m, net.weightedDelayDeviation (alloc m) (y m))) := by
  have hAnti := algorithm1_antitone hNet S alloc y hxy hxy' hy_min hChain
  refine tendsto_atTop_ciInf hAnti ?_
  refine ⟨- ∑ k : Fin K, ∑ _ ∈ net.sliceUsers k, net.sliceWeight k * net.delayThreshold k, ?_⟩
  rintro _ ⟨m, rfl⟩
  have hm := hxy m
  rw [mem_problemFeasibleSet] at hm
  exact weightedDelayDeviation_ge_of_feasible hNet hm

end Algorithm1Convergence

end Papers.arxiv_2101_03405
