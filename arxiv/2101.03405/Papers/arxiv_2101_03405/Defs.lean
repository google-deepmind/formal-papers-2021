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

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sliced Multi-Cell MEC System Model and Problem Definitions

Core system model, communication and computation latency equations, and mixed-integer nonlinear
programming (MINLP) constraints for the sliced multi-cell mobile edge computing (MEC) network
studied by Sheyda Zarandi and Hina Tabassum (*Delay Minimization in Sliced Multi-Cell Mobile
Edge Computing (MEC) Systems*, `arXiv:2101.03405v1`).

## Main declarations

- **Network parameters and partition helpers**: `MECNetwork`, `MECNetwork.IsWellFormed`,
  `isWellFormed_def`, `isWellFormed_iff`, `MECNetwork.cellUsers`, `MECNetwork.sliceUsers`,
  `mem_cellUsers_iff`, `mem_sliceUsers_iff`, `sum_cellUsers_eq_sum`, `sum_sliceUsers_eq_sum`,
  `MECNetwork.totalEdgeCpu`, `totalEdgeCpu_def`, `totalEdgeCpu_nonneg`.
- **Decision variable structures**: `OffloadingPlan`, `RadioComputeAlloc`.
- **Communication and computation delay model**: `MECNetwork.interCellInterference`,
  `interCellInterference_eq_sum_filter`, `MECNetwork.subchannelRate`, `MECNetwork.userDataRate`,
  `MECNetwork.offloadedBits`, `MECNetwork.commDelay`, `MECNetwork.localDelay`,
  `MECNetwork.handoffDelaySum`, `MECNetwork.offloadCompDelay`,
  `singleServerCompDelay_le_offloadCompDelay`, `MECNetwork.edgeDelay`,
  `MECNetwork.totalUserDelay`, `MECNetwork.weightedDelayDeviation`.
- **Constraints and feasibility predicates**: `MECNetwork.IsOffloadingFeasible`,
  `MECNetwork.IsRawOffloadingFeasible`, `MECNetwork.IsOffloadingFeasible.toRaw`,
  `MECNetwork.IsRadioComputeFeasible`, `MECNetwork.IsActiveOffloadingPair`,
  `MECNetwork.IsProblemFeasible`, together with `_def` and `_iff` lemmas.
- **Nonnegativity, global lower bound, and witnesses**: `interCellInterference_nonneg`,
  `subchannelRate_nonneg`, `userDataRate_nonneg`, `offloadedBits_nonneg`, `commDelay_nonneg`,
  `localDelay_nonneg`, `handoffDelaySum_nonneg`, `offloadCompDelay_nonneg`, `edgeDelay_nonneg`,
  `totalUserDelay_nonneg`, `weightedDelayDeviation_ge_of_feasible`,
  `exists_feasible_active_mecNetwork`, and `exists_rawOffloadingFeasible_neg_localFrac`.

## Source correspondence

Formalizes Section II (Eqs. (1)–(6)) and Section III (Eq. (7),
constraints `C_1`–`C_9`) of `minor_revision_paper.tex`
(`arXiv:2101.03405v1`).

## Formalization notes

In `arXiv:2101.03405v1`, Section III (Eq. (7)), constraint `C_9` states
`y_{u,j} ∈ [0, 1]` for all `u ∈ U` and `j ∈ M`, omitting the local offloading fraction
`y_{u,0}` (whereas `C_8` sums over `j ∈ M ∪ {0}`). When `M ≥ 2`, literal `C_9`
(`MECNetwork.IsRawOffloadingFeasible`) admits feasible plans with `y_{u,0} < 0` and negative
local delay (`exists_rawOffloadingFeasible_neg_localFrac`); `MECNetwork.IsOffloadingFeasible`
enforces `y_{u,j} ∈ [0, 1]` for both `j = 0` and `j ∈ M`.
-/

public section

namespace Papers.arxiv_2101_03405

/-! ### Network parameters and user partitions -/

/-- Physical, SLA, and task parameters of a sliced multi-cell MEC network with `M` edge servers,
`N` orthogonal subchannels per cell, `K` network slices, and `U` mobile users. -/
@[ext]
structure MECNetwork (M N K U : ℕ) where
  /-- Bandwidth `B` of each subchannel. -/
  bandwidth : ℝ
  /-- Receiver noise power `σ^2`. -/
  noisePower : ℝ
  /-- Assigned home MEC server `m_u` for each user `u`. -/
  assignedServer : Fin U → Fin M
  /-- Service slice `k_u` to which each user `u` belongs. -/
  userSlice : Fin U → Fin K
  /-- Channel path-gain `h_{u,j,n}` between user `u` and base station `j` on subchannel `n`. -/
  channelGain : Fin U → Fin M → Fin N → ℝ
  /-- Input task data size `L_u` (in bits) of user `u`. -/
  taskSize : Fin U → ℝ
  /-- Computational demand `C_u` (CPU cycles per bit) of user `u`. -/
  cpuPerBit : Fin U → ℝ
  /-- Local CPU clock frequency `f_u^L` (cycles per second) of user `u`. -/
  localCpuFreq : Fin U → ℝ
  /-- Maximum local computation capacity `F_u^L` of user `u`. -/
  localCpuCap : Fin U → ℝ
  /-- Total computation capacity `F_j^E` of edge server `j`. -/
  serverCpuCap : Fin M → ℝ
  /-- Inter-server hand-off delay `T_{m,j}^{\mathrm{ho}}` from server `m` to server `j`. -/
  handoffDelay : Fin M → Fin M → ℝ
  /-- Maximum uplink transmit power `P_{\max,u}` of user `u`. -/
  maxPower : Fin U → ℝ
  /-- Reserved spectrum quota proportion `α_k` for slice `k`. -/
  sliceBwQuota : Fin K → ℝ
  /-- Reserved edge computation quota proportion `β_k^E` for slice `k`. -/
  sliceCpuQuota : Fin K → ℝ
  /-- Desired delay threshold `\bar{T}_k` for users in slice `k`. -/
  delayThreshold : Fin K → ℝ
  /-- Priority weight `λ_k` assigned to slice `k`. -/
  sliceWeight : Fin K → ℝ

section NetworkModel

variable {M N K U : ℕ}

/-- Physical positivity and nonnegativity conditions on the parameters of `net`. -/
@[expose]
def MECNetwork.IsWellFormed (net : MECNetwork M N K U) : Prop :=
  0 < net.bandwidth ∧ 0 < net.noisePower ∧ (∀ u j n, 0 ≤ net.channelGain u j n) ∧
  (∀ u, 0 < net.taskSize u) ∧ (∀ u, 0 < net.cpuPerBit u) ∧ (∀ u, 0 < net.localCpuFreq u) ∧
  (∀ u, 0 ≤ net.localCpuCap u) ∧ (∀ j, 0 < net.serverCpuCap j) ∧
  (∀ m j, 0 ≤ net.handoffDelay m j) ∧ (∀ u, 0 ≤ net.maxPower u) ∧
  (∀ k, 0 ≤ net.sliceBwQuota k) ∧ (∀ k, 0 ≤ net.sliceCpuQuota k) ∧ (∀ k, 0 < net.sliceWeight k)

/-- Definitional unfolding of `MECNetwork.IsWellFormed`. -/
lemma isWellFormed_def (net : MECNetwork M N K U) :
    net.IsWellFormed = (0 < net.bandwidth ∧ 0 < net.noisePower ∧
      (∀ u j n, 0 ≤ net.channelGain u j n) ∧ (∀ u, 0 < net.taskSize u) ∧
      (∀ u, 0 < net.cpuPerBit u) ∧ (∀ u, 0 < net.localCpuFreq u) ∧
      (∀ u, 0 ≤ net.localCpuCap u) ∧ (∀ j, 0 < net.serverCpuCap j) ∧
      (∀ m j, 0 ≤ net.handoffDelay m j) ∧ (∀ u, 0 ≤ net.maxPower u) ∧
      (∀ k, 0 ≤ net.sliceBwQuota k) ∧ (∀ k, 0 ≤ net.sliceCpuQuota k) ∧
      (∀ k, 0 < net.sliceWeight k)) := rfl

@[grind =]
lemma isWellFormed_iff (net : MECNetwork M N K U) :
    net.IsWellFormed ↔ 0 < net.bandwidth ∧ 0 < net.noisePower ∧
      (∀ u j n, 0 ≤ net.channelGain u j n) ∧ (∀ u, 0 < net.taskSize u) ∧
      (∀ u, 0 < net.cpuPerBit u) ∧ (∀ u, 0 < net.localCpuFreq u) ∧
      (∀ u, 0 ≤ net.localCpuCap u) ∧ (∀ j, 0 < net.serverCpuCap j) ∧
      (∀ m j, 0 ≤ net.handoffDelay m j) ∧ (∀ u, 0 ≤ net.maxPower u) ∧
      (∀ k, 0 ≤ net.sliceBwQuota k) ∧ (∀ k, 0 ≤ net.sliceCpuQuota k) ∧
      (∀ k, 0 < net.sliceWeight k) := by rfl

namespace MECNetwork.IsWellFormed

variable {net : MECNetwork M N K U}

/-- Subchannel bandwidth is positive in a well-formed network. -/
lemma bandwidth_pos (h : net.IsWellFormed) : 0 < net.bandwidth := h.1

/-- Receiver noise power is positive in a well-formed network. -/
lemma noisePower_pos (h : net.IsWellFormed) : 0 < net.noisePower := h.2.1

/-- Channel path-gains are nonnegative in a well-formed network. -/
lemma channelGain_nonneg (h : net.IsWellFormed) (u : Fin U) (j : Fin M) (n : Fin N) :
    0 ≤ net.channelGain u j n := h.2.2.1 u j n

/-- User task sizes are positive in a well-formed network. -/
lemma taskSize_pos (h : net.IsWellFormed) (u : Fin U) : 0 < net.taskSize u := h.2.2.2.1 u

/-- Computational demand per bit is positive in a well-formed network. -/
lemma cpuPerBit_pos (h : net.IsWellFormed) (u : Fin U) : 0 < net.cpuPerBit u := h.2.2.2.2.1 u

/-- Local CPU clock frequencies are positive in a well-formed network. -/
lemma localCpuFreq_pos (h : net.IsWellFormed) (u : Fin U) :
    0 < net.localCpuFreq u := h.2.2.2.2.2.1 u

/-- Edge server CPU capacities are positive in a well-formed network. -/
lemma serverCpuCap_pos (h : net.IsWellFormed) (j : Fin M) :
    0 < net.serverCpuCap j := h.2.2.2.2.2.2.2.1 j

/-- Inter-server hand-off delays are nonnegative in a well-formed network. -/
lemma handoffDelay_nonneg (h : net.IsWellFormed) (m j : Fin M) :
    0 ≤ net.handoffDelay m j := h.2.2.2.2.2.2.2.2.1 m j

/-- Slice priority weights are positive in a well-formed network. -/
lemma sliceWeight_pos (h : net.IsWellFormed) (k : Fin K) :
    0 < net.sliceWeight k := h.2.2.2.2.2.2.2.2.2.2.2.2 k

end MECNetwork.IsWellFormed

/-- Set of users associated with MEC server `j`, denoted `\hat{\mathcal{U}}_j`. -/
@[expose]
def MECNetwork.cellUsers (net : MECNetwork M N K U) (j : Fin M) : Finset (Fin U) :=
  Finset.univ.filter fun u ↦ net.assignedServer u = j

/-- Definitional unfolding of `MECNetwork.cellUsers`. -/
lemma cellUsers_def (net : MECNetwork M N K U) (j : Fin M) :
    net.cellUsers j = Finset.univ.filter (fun u ↦ net.assignedServer u = j) := rfl

@[simp, grind =]
lemma mem_cellUsers_iff (net : MECNetwork M N K U) (j : Fin M) (u : Fin U) :
    u ∈ net.cellUsers j ↔ net.assignedServer u = j := by rw [cellUsers_def net j]; simp

/-- Set of users belonging to network slice `k`, denoted `\mathcal{U}_k`. -/
@[expose]
def MECNetwork.sliceUsers (net : MECNetwork M N K U) (k : Fin K) : Finset (Fin U) :=
  Finset.univ.filter fun u ↦ net.userSlice u = k

/-- Definitional unfolding of `MECNetwork.sliceUsers`. -/
lemma sliceUsers_def (net : MECNetwork M N K U) (k : Fin K) :
    net.sliceUsers k = Finset.univ.filter (fun u ↦ net.userSlice u = k) := rfl

@[simp, grind =]
lemma mem_sliceUsers_iff (net : MECNetwork M N K U) (k : Fin K) (u : Fin U) :
    u ∈ net.sliceUsers k ↔ net.userSlice u = k := by rw [sliceUsers_def net k]; simp

/-- Partitioning a user sum across cells `net.cellUsers j` recovers the total user sum. -/
theorem sum_cellUsers_eq_sum {α : Type*} [AddCommMonoid α]
    (net : MECNetwork M N K U) (f : Fin U → α) :
    ∑ j : Fin M, ∑ u ∈ net.cellUsers j, f u = ∑ u : Fin U, f u := by
  simpa [MECNetwork.cellUsers] using
    (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := net.assignedServer) (fun _ _ ↦ Finset.mem_univ _) f)

/-- Partitioning a user sum across slices `net.sliceUsers k` recovers the total user sum. -/
theorem sum_sliceUsers_eq_sum {α : Type*} [AddCommMonoid α]
    (net : MECNetwork M N K U) (f : Fin U → α) :
    ∑ k : Fin K, ∑ u ∈ net.sliceUsers k, f u = ∑ u : Fin U, f u := by
  simpa [MECNetwork.sliceUsers] using
    (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := net.userSlice) (fun _ _ ↦ Finset.mem_univ _) f)

/-- Total edge computation capacity `S^E = \sum_{j \in \mathcal{M}} F_j^E`. -/
@[expose]
def MECNetwork.totalEdgeCpu (net : MECNetwork M N K U) : ℝ := ∑ j : Fin M, net.serverCpuCap j

/-- Definitional unfolding of `MECNetwork.totalEdgeCpu`. -/
lemma totalEdgeCpu_def (net : MECNetwork M N K U) :
    net.totalEdgeCpu = ∑ j : Fin M, net.serverCpuCap j := rfl

/-- Total edge computation capacity is nonnegative for any well-formed network. -/
theorem totalEdgeCpu_nonneg {net : MECNetwork M N K U} (hNet : net.IsWellFormed) :
    0 ≤ net.totalEdgeCpu :=
  Finset.sum_nonneg fun j _ ↦ le_of_lt (hNet.serverCpuCap_pos j)

end NetworkModel

/-! ### Decision variables -/

/-- Partial task offloading decision variables `\mathbf{Y}` for `U` users and `M` MEC servers. -/
@[ext]
structure OffloadingPlan (M U : ℕ) where
  /-- Fraction `y_{u,0}` of user `u`'s task executed locally. -/
  localFrac : Fin U → ℝ
  /-- Fraction `y_{u,j}` of user `u`'s task offloaded to MEC server `j`. -/
  edgeFrac : Fin U → Fin M → ℝ

/-- Joint radio and edge computation resource allocation `(\mathbf{X}, \mathbf{P}, \mathbf{F})`. -/
@[ext]
structure RadioComputeAlloc (M N U : ℕ) where
  /-- Subchannel allocation variable `x_{u,n} \in \{0, 1\}`. -/
  subchannel : Fin U → Fin N → ℝ
  /-- Uplink transmit power `p_{u,n}` of user `u` on subchannel `n`. -/
  power : Fin U → Fin N → ℝ
  /-- Edge CPU frequency `f_{u,j}` allocated to user `u` on MEC server `j`. -/
  cpuFreq : Fin U → Fin M → ℝ

/-! ### Communication and computation delay model -/

section DelayModel

variable {M N K U : ℕ}

/-- Inter-cell interference `I_{u,n}` experienced by user `u` at its assigned server `m_u` on
subchannel `n` from users associated with other cells `j \ne m_u`. -/
@[expose]
def MECNetwork.interCellInterference (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (u : Fin U) (n : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase (net.assignedServer u), ∑ u' ∈ net.cellUsers j,
    alloc.subchannel u' n * alloc.power u' n * net.channelGain u' (net.assignedServer u) n

/-- Functional unfolding of `MECNetwork.interCellInterference`. -/
lemma interCellInterference_def (net : MECNetwork M N K U) (alloc : RadioComputeAlloc M N U) :
    net.interCellInterference alloc = fun u n ↦ ∑ j ∈ Finset.univ.erase (net.assignedServer u),
      ∑ u' ∈ net.cellUsers j,
        alloc.subchannel u' n * alloc.power u' n *
          net.channelGain u' (net.assignedServer u) n := rfl

@[simp, grind =]
lemma interCellInterference_apply (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (u : Fin U) (n : Fin N) :
    net.interCellInterference alloc u n = ∑ j ∈ Finset.univ.erase (net.assignedServer u),
      ∑ u' ∈ net.cellUsers j,
        alloc.subchannel u' n * alloc.power u' n *
          net.channelGain u' (net.assignedServer u) n := rfl

/-- Single-sum reformulation of `MECNetwork.interCellInterference` over out-of-cell users
`u'` with `net.assignedServer u' ≠ net.assignedServer u`. -/
theorem interCellInterference_eq_sum_filter (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (u : Fin U) (n : Fin N) :
    net.interCellInterference alloc u n =
      ∑ u' ∈ Finset.univ.filter (fun u' ↦ net.assignedServer u' ≠ net.assignedServer u),
        alloc.subchannel u' n * alloc.power u' n *
          net.channelGain u' (net.assignedServer u) n := by
  classical
  rw [interCellInterference_apply]
  let s : Finset (Fin U) :=
    Finset.univ.filter fun u' ↦ net.assignedServer u' ≠ net.assignedServer u
  let t : Finset (Fin M) := Finset.univ.erase (net.assignedServer u)
  let f : Fin U → ℝ := fun u' ↦
    alloc.subchannel u' n * alloc.power u' n * net.channelGain u' (net.assignedServer u) n
  have hMaps : ∀ u' ∈ s, net.assignedServer u' ∈ t := fun u' hu' ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hu').2, Finset.mem_univ _⟩
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to hMaps f)
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjNe : j ≠ net.assignedServer u := Finset.ne_of_mem_erase hj
  congr 1; ext u'
  simp only [MECNetwork.cellUsers, s, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨h ▸ hjNe, h⟩, fun h ↦ h.2⟩

/-- Achievable uplink data rate `r_{u,n}` (in bps) of user `u` on subchannel `n`. -/
@[expose]
noncomputable def MECNetwork.subchannelRate (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (u : Fin U) (n : Fin N) : ℝ :=
  net.bandwidth * Real.logb 2
    (1 + alloc.subchannel u n * alloc.power u n * net.channelGain u (net.assignedServer u) n /
      (net.noisePower + net.interCellInterference alloc u n))

/-- Functional unfolding of `MECNetwork.subchannelRate`. -/
lemma subchannelRate_def (net : MECNetwork M N K U) (alloc : RadioComputeAlloc M N U) :
    net.subchannelRate alloc = fun u n ↦ net.bandwidth * Real.logb 2
      (1 + alloc.subchannel u n * alloc.power u n * net.channelGain u (net.assignedServer u) n /
        (net.noisePower + net.interCellInterference alloc u n)) := rfl

@[simp, grind =]
lemma subchannelRate_apply (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (u : Fin U) (n : Fin N) :
    net.subchannelRate alloc u n = net.bandwidth * Real.logb 2
      (1 + alloc.subchannel u n * alloc.power u n * net.channelGain u (net.assignedServer u) n /
        (net.noisePower + net.interCellInterference alloc u n)) := rfl

/-- Total uplink data rate `R_u(\mathbf{X}, \mathbf{P}) = \sum_{n \in \mathcal{N}} r_{u,n}`
of user `u`. -/
@[expose]
noncomputable def MECNetwork.userDataRate (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (u : Fin U) : ℝ :=
  ∑ n : Fin N, net.subchannelRate alloc u n

/-- Functional unfolding of `MECNetwork.userDataRate`. -/
lemma userDataRate_def (net : MECNetwork M N K U) (alloc : RadioComputeAlloc M N U) :
    net.userDataRate alloc = fun u ↦ ∑ n : Fin N, net.subchannelRate alloc u n := rfl

@[simp, grind =]
lemma userDataRate_apply (net : MECNetwork M N K U) (alloc : RadioComputeAlloc M N U) (u : Fin U) :
    net.userDataRate alloc u = ∑ n : Fin N, net.subchannelRate alloc u n := rfl

/-- Total offloaded task volume `\sum_{j \in \mathcal{M}} y_{u,j} L_u` of user `u`. -/
@[expose]
def MECNetwork.offloadedBits (net : MECNetwork M N K U) (y : OffloadingPlan M U) (u : Fin U) : ℝ :=
  (∑ j : Fin M, y.edgeFrac u j) * net.taskSize u

/-- Functional unfolding of `MECNetwork.offloadedBits`. -/
lemma offloadedBits_def (net : MECNetwork M N K U) (y : OffloadingPlan M U) :
    net.offloadedBits y = fun u ↦ (∑ j : Fin M, y.edgeFrac u j) * net.taskSize u := rfl

@[simp, grind =]
lemma offloadedBits_apply (net : MECNetwork M N K U) (y : OffloadingPlan M U) (u : Fin U) :
    net.offloadedBits y u = (∑ j : Fin M, y.edgeFrac u j) * net.taskSize u := rfl

/-- Uplink communication delay `T_{u, m_u}^{\mathrm{comm}}(\mathbf{X}, \mathbf{P}, \mathbf{Y})`
for transmitting user `u`'s offloaded task bits to its assigned server `m_u`. -/
@[expose]
noncomputable def MECNetwork.commDelay (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) (u : Fin U) : ℝ :=
  net.offloadedBits y u / net.userDataRate alloc u

/-- Functional unfolding of `MECNetwork.commDelay`. -/
lemma commDelay_def (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) :
    net.commDelay alloc y = fun u ↦ net.offloadedBits y u / net.userDataRate alloc u := rfl

@[simp, grind =]
lemma commDelay_apply (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) (u : Fin U) :
    net.commDelay alloc y u = net.offloadedBits y u / net.userDataRate alloc u := rfl

/-- Local computation delay `T_u^L(\mathbf{Y}) = y_{u,0} L_u C_u / f_u^L` of user `u`. -/
@[expose]
noncomputable def MECNetwork.localDelay (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) (u : Fin U) : ℝ :=
  y.localFrac u * net.taskSize u * net.cpuPerBit u / net.localCpuFreq u

/-- Functional unfolding of `MECNetwork.localDelay`. -/
lemma localDelay_def (net : MECNetwork M N K U) (y : OffloadingPlan M U) :
    net.localDelay y =
      fun u ↦ y.localFrac u * net.taskSize u * net.cpuPerBit u / net.localCpuFreq u := rfl

@[simp, grind =]
lemma localDelay_apply (net : MECNetwork M N K U) (y : OffloadingPlan M U) (u : Fin U) :
    net.localDelay y u =
      y.localFrac u * net.taskSize u * net.cpuPerBit u / net.localCpuFreq u := rfl

/-- Backhaul hand-off delay
`\sum_{j \in \mathcal{M} \setminus \{m_u\}} y_{u,j} T_{m_u,j}^{\mathrm{ho}}`
incurred when forwarding user `u`'s task fragments to non-home edge servers. -/
@[expose]
def MECNetwork.handoffDelaySum (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) (u : Fin U) : ℝ :=
  ∑ j ∈ Finset.univ.erase (net.assignedServer u),
    y.edgeFrac u j * net.handoffDelay (net.assignedServer u) j

/-- Functional unfolding of `MECNetwork.handoffDelaySum`. -/
lemma handoffDelaySum_def (net : MECNetwork M N K U) (y : OffloadingPlan M U) :
    net.handoffDelaySum y = fun u ↦ ∑ j ∈ Finset.univ.erase (net.assignedServer u),
      y.edgeFrac u j * net.handoffDelay (net.assignedServer u) j := rfl

@[simp, grind =]
lemma handoffDelaySum_apply (net : MECNetwork M N K U) (y : OffloadingPlan M U) (u : Fin U) :
    net.handoffDelaySum y u = ∑ j ∈ Finset.univ.erase (net.assignedServer u),
      y.edgeFrac u j * net.handoffDelay (net.assignedServer u) j := rfl

/-- Edge computation delay `T_u^{\mathrm{comp}}(\mathbf{F}, \mathbf{Y})` of user `u`, modeled as
the sum `\sum_{j \in \mathcal{M}} y_{u,j} L_u C_u / f_{u,j}` across all MEC servers. -/
@[expose]
noncomputable def MECNetwork.offloadCompDelay (net : MECNetwork M N K U)
    (cpuFreq : Fin U → Fin M → ℝ) (y : OffloadingPlan M U) (u : Fin U) : ℝ :=
  ∑ j : Fin M, y.edgeFrac u j * net.taskSize u * net.cpuPerBit u / cpuFreq u j

/-- Functional unfolding of `MECNetwork.offloadCompDelay`. -/
lemma offloadCompDelay_def (net : MECNetwork M N K U)
    (cpuFreq : Fin U → Fin M → ℝ) (y : OffloadingPlan M U) :
    net.offloadCompDelay cpuFreq y = fun u ↦
      ∑ j : Fin M, y.edgeFrac u j * net.taskSize u * net.cpuPerBit u / cpuFreq u j := rfl

@[simp, grind =]
lemma offloadCompDelay_apply (net : MECNetwork M N K U)
    (cpuFreq : Fin U → Fin M → ℝ) (y : OffloadingPlan M U) (u : Fin U) :
    net.offloadCompDelay cpuFreq y u =
      ∑ j : Fin M, y.edgeFrac u j * net.taskSize u * net.cpuPerBit u / cpuFreq u j := rfl

/-- Sequential-sum upper bound on parallel server execution: each server `j`'s computation delay
`y_{u,j} L_u C_u / f_{u,j}` is bounded above by `net.offloadCompDelay cpuFreq y u` whenever all
per-server delay terms are nonnegative. -/
theorem singleServerCompDelay_le_offloadCompDelay (net : MECNetwork M N K U)
    (cpuFreq : Fin U → Fin M → ℝ) (y : OffloadingPlan M U) (u : Fin U) (j : Fin M)
    (hNonneg : ∀ j' : Fin M,
      0 ≤ y.edgeFrac u j' * net.taskSize u * net.cpuPerBit u / cpuFreq u j') :
    y.edgeFrac u j * net.taskSize u * net.cpuPerBit u / cpuFreq u j ≤
      net.offloadCompDelay cpuFreq y u := by
  rw [offloadCompDelay_apply net cpuFreq y u]
  exact Finset.single_le_sum (fun j' _ ↦ hNonneg j') (Finset.mem_univ j)

/-- Total edge delay `T_u^E(\mathbf{X}, \mathbf{P}, \mathbf{F}, \mathbf{Y})` combining uplink
transmission, inter-server hand-off, and edge computation delays. -/
@[expose]
noncomputable def MECNetwork.edgeDelay (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) (u : Fin U) : ℝ :=
  net.commDelay alloc y u + net.handoffDelaySum y u + net.offloadCompDelay alloc.cpuFreq y u

/-- Functional unfolding of `MECNetwork.edgeDelay`. -/
lemma edgeDelay_def (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) :
    net.edgeDelay alloc y = fun u ↦ net.commDelay alloc y u + net.handoffDelaySum y u +
      net.offloadCompDelay alloc.cpuFreq y u := rfl

@[simp, grind =]
lemma edgeDelay_apply (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) (u : Fin U) :
    net.edgeDelay alloc y u = net.commDelay alloc y u + net.handoffDelaySum y u +
      net.offloadCompDelay alloc.cpuFreq y u := rfl

/-- Total end-to-end delay `T_u(\mathbf{X}, \mathbf{P}, \mathbf{F}, \mathbf{Y})` of user `u`. -/
@[expose]
noncomputable def MECNetwork.totalUserDelay (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) (u : Fin U) : ℝ :=
  net.localDelay y u + net.edgeDelay alloc y u

/-- Functional unfolding of `MECNetwork.totalUserDelay`. -/
lemma totalUserDelay_def (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) :
    net.totalUserDelay alloc y = fun u ↦ net.localDelay y u + net.edgeDelay alloc y u := rfl

@[simp, grind =]
lemma totalUserDelay_apply (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) (u : Fin U) :
    net.totalUserDelay alloc y u = net.localDelay y u + net.edgeDelay alloc y u := rfl

/-- Global objective function: slice-weighted sum of delay deviations
`\sum_{k \in \mathcal{K}} \sum_{u \in \mathcal{U}_k} \lambda_k (T_u - \bar{T}_k)`. -/
@[expose]
noncomputable def MECNetwork.weightedDelayDeviation (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) : ℝ :=
  ∑ k : Fin K, ∑ u ∈ net.sliceUsers k,
    net.sliceWeight k * (net.totalUserDelay alloc y u - net.delayThreshold k)

/-- Definitional unfolding of `MECNetwork.weightedDelayDeviation`. -/
lemma weightedDelayDeviation_def (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) :
    net.weightedDelayDeviation alloc y = ∑ k : Fin K, ∑ u ∈ net.sliceUsers k,
      net.sliceWeight k * (net.totalUserDelay alloc y u - net.delayThreshold k) := rfl

end DelayModel

/-! ### Constraints and feasibility predicates -/

section Feasibility

variable {M N K U : ℕ}

/-- Feasibility of partial offloading plan `y` under local CPU capacity (`C_4`), edge server CPU
capacities (`C_5`), unit-sum partitioning (`C_8`), and complete `[0, 1]` bounds (`C_9` including
`y_{u,0} \in [0, 1]`). -/
@[expose]
def MECNetwork.IsOffloadingFeasible (net : MECNetwork M N K U) (y : OffloadingPlan M U) : Prop :=
  (∀ u, y.localFrac u * net.taskSize u * net.cpuPerBit u ≤ net.localCpuCap u) ∧
  (∀ j, ∑ u, y.edgeFrac u j * net.taskSize u * net.cpuPerBit u ≤ net.serverCpuCap j) ∧
  (∀ u, y.localFrac u + ∑ j, y.edgeFrac u j = 1) ∧
  (∀ u, y.localFrac u ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ u j, y.edgeFrac u j ∈ Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `MECNetwork.IsOffloadingFeasible`. -/
lemma isOffloadingFeasible_def (net : MECNetwork M N K U) (y : OffloadingPlan M U) :
    net.IsOffloadingFeasible y =
      ((∀ u, y.localFrac u * net.taskSize u * net.cpuPerBit u ≤ net.localCpuCap u) ∧
      (∀ j, ∑ u, y.edgeFrac u j * net.taskSize u * net.cpuPerBit u ≤ net.serverCpuCap j) ∧
      (∀ u, y.localFrac u + ∑ j, y.edgeFrac u j = 1) ∧
      (∀ u, y.localFrac u ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ u j, y.edgeFrac u j ∈ Set.Icc (0 : ℝ) 1)) := rfl

@[grind =]
lemma isOffloadingFeasible_iff (net : MECNetwork M N K U) (y : OffloadingPlan M U) :
    net.IsOffloadingFeasible y ↔
      (∀ u, y.localFrac u * net.taskSize u * net.cpuPerBit u ≤ net.localCpuCap u) ∧
      (∀ j, ∑ u, y.edgeFrac u j * net.taskSize u * net.cpuPerBit u ≤ net.serverCpuCap j) ∧
      (∀ u, y.localFrac u + ∑ j, y.edgeFrac u j = 1) ∧
      (∀ u, y.localFrac u ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ u j, y.edgeFrac u j ∈ Set.Icc (0 : ℝ) 1) :=
  by rfl

namespace MECNetwork.IsOffloadingFeasible

/-- Local offloading fraction is nonnegative under `MECNetwork.IsOffloadingFeasible`. -/
lemma localFrac_nonneg {net : MECNetwork M N K U} {y : OffloadingPlan M U}
    (h : net.IsOffloadingFeasible y) (u : Fin U) : 0 ≤ y.localFrac u := (h.2.2.2.1 u).1

/-- Edge offloading fraction is nonnegative under `MECNetwork.IsOffloadingFeasible`. -/
lemma edgeFrac_nonneg {net : MECNetwork M N K U} {y : OffloadingPlan M U}
    (h : net.IsOffloadingFeasible y) (u : Fin U) (j : Fin M) : 0 ≤ y.edgeFrac u j :=
  (h.2.2.2.2 u j).1

end MECNetwork.IsOffloadingFeasible

/-- Literal offloading constraints `C_4, C_5, C_8, C_9` without `y_{u,0} \in [0, 1]`. -/
@[expose]
def MECNetwork.IsRawOffloadingFeasible (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) : Prop :=
  (∀ u, y.localFrac u * net.taskSize u * net.cpuPerBit u ≤ net.localCpuCap u) ∧
  (∀ j, ∑ u, y.edgeFrac u j * net.taskSize u * net.cpuPerBit u ≤ net.serverCpuCap j) ∧
  (∀ u, y.localFrac u + ∑ j, y.edgeFrac u j = 1) ∧ (∀ u j, y.edgeFrac u j ∈ Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `MECNetwork.IsRawOffloadingFeasible`. -/
lemma isRawOffloadingFeasible_def (net : MECNetwork M N K U) (y : OffloadingPlan M U) :
    net.IsRawOffloadingFeasible y =
      ((∀ u, y.localFrac u * net.taskSize u * net.cpuPerBit u ≤ net.localCpuCap u) ∧
      (∀ j, ∑ u, y.edgeFrac u j * net.taskSize u * net.cpuPerBit u ≤ net.serverCpuCap j) ∧
      (∀ u, y.localFrac u + ∑ j, y.edgeFrac u j = 1) ∧
      (∀ u j, y.edgeFrac u j ∈ Set.Icc (0 : ℝ) 1)) := rfl

@[grind =]
lemma isRawOffloadingFeasible_iff (net : MECNetwork M N K U) (y : OffloadingPlan M U) :
    net.IsRawOffloadingFeasible y ↔
      (∀ u, y.localFrac u * net.taskSize u * net.cpuPerBit u ≤ net.localCpuCap u) ∧
      (∀ j, ∑ u, y.edgeFrac u j * net.taskSize u * net.cpuPerBit u ≤ net.serverCpuCap j) ∧
      (∀ u, y.localFrac u + ∑ j, y.edgeFrac u j = 1) ∧
      (∀ u j, y.edgeFrac u j ∈ Set.Icc (0 : ℝ) 1) := by rfl

/-- Complete offloading feasibility implies literal `C_4, C_5, C_8, C_9`. -/
theorem MECNetwork.IsOffloadingFeasible.toRaw {net : MECNetwork M N K U} {y : OffloadingPlan M U}
    (hy : net.IsOffloadingFeasible y) : net.IsRawOffloadingFeasible y :=
  ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.2⟩

/-- Equivalence between `MECNetwork.IsOffloadingFeasible` and `MECNetwork.IsRawOffloadingFeasible`
augmented with `y.localFrac u ∈ Set.Icc 0 1`. -/
theorem isOffloadingFeasible_iff_raw_and_localFrac (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) :
    net.IsOffloadingFeasible y ↔
      net.IsRawOffloadingFeasible y ∧ ∀ u : Fin U, y.localFrac u ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [isOffloadingFeasible_iff net y, isRawOffloadingFeasible_iff net y]
  tauto

/-- Feasibility of radio and edge computation allocation `alloc` under per-cell subchannel
exclusivity (`C_1`), binary subchannel selection (`C_2`), uplink power budget (`C_3`) with
entrywise power nonnegativity, slice spectrum quota (`C_6`), slice edge CPU quota (`C_7`), and
edge CPU frequency nonnegativity. -/
@[expose]
def MECNetwork.IsRadioComputeFeasible (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) : Prop :=
  (∀ j n, ∑ u ∈ net.cellUsers j, alloc.subchannel u n ≤ 1) ∧
  (∀ u n, Optimization.IsBinary (alloc.subchannel u n)) ∧
  (∀ u, 0 ≤ ∑ n, alloc.subchannel u n * alloc.power u n ∧
    ∑ n, alloc.subchannel u n * alloc.power u n ≤ net.maxPower u) ∧
  (∀ u n, 0 ≤ alloc.power u n) ∧
  (∀ k, ∑ u ∈ net.sliceUsers k, ∑ n, alloc.subchannel u n ≤
    net.sliceBwQuota k * (M : ℝ) * (N : ℝ)) ∧
  (∀ k, ∑ u ∈ net.sliceUsers k, ∑ j, alloc.cpuFreq u j ≤
    net.sliceCpuQuota k * net.totalEdgeCpu) ∧ (∀ u j, 0 ≤ alloc.cpuFreq u j)

/-- Definitional unfolding of `MECNetwork.IsRadioComputeFeasible`. -/
lemma isRadioComputeFeasible_def (net : MECNetwork M N K U) (alloc : RadioComputeAlloc M N U) :
    net.IsRadioComputeFeasible alloc =
      ((∀ j n, ∑ u ∈ net.cellUsers j, alloc.subchannel u n ≤ 1) ∧
      (∀ u n, Optimization.IsBinary (alloc.subchannel u n)) ∧
      (∀ u, 0 ≤ ∑ n, alloc.subchannel u n * alloc.power u n ∧
        ∑ n, alloc.subchannel u n * alloc.power u n ≤ net.maxPower u) ∧
      (∀ u n, 0 ≤ alloc.power u n) ∧
      (∀ k, ∑ u ∈ net.sliceUsers k, ∑ n, alloc.subchannel u n ≤
        net.sliceBwQuota k * (M : ℝ) * (N : ℝ)) ∧
      (∀ k, ∑ u ∈ net.sliceUsers k, ∑ j, alloc.cpuFreq u j ≤
        net.sliceCpuQuota k * net.totalEdgeCpu) ∧ (∀ u j, 0 ≤ alloc.cpuFreq u j)) := rfl

@[grind =]
lemma isRadioComputeFeasible_iff (net : MECNetwork M N K U) (alloc : RadioComputeAlloc M N U) :
    net.IsRadioComputeFeasible alloc ↔
      (∀ j n, ∑ u ∈ net.cellUsers j, alloc.subchannel u n ≤ 1) ∧
      (∀ u n, Optimization.IsBinary (alloc.subchannel u n)) ∧
      (∀ u, 0 ≤ ∑ n, alloc.subchannel u n * alloc.power u n ∧
        ∑ n, alloc.subchannel u n * alloc.power u n ≤ net.maxPower u) ∧
      (∀ u n, 0 ≤ alloc.power u n) ∧
      (∀ k, ∑ u ∈ net.sliceUsers k, ∑ n, alloc.subchannel u n ≤
        net.sliceBwQuota k * (M : ℝ) * (N : ℝ)) ∧
      (∀ k, ∑ u ∈ net.sliceUsers k, ∑ j, alloc.cpuFreq u j ≤
        net.sliceCpuQuota k * net.totalEdgeCpu) ∧ (∀ u j, 0 ≤ alloc.cpuFreq u j) := by rfl

namespace MECNetwork.IsRadioComputeFeasible

/-- Subchannel allocation variable is nonnegative under `MECNetwork.IsRadioComputeFeasible`. -/
lemma subchannel_nonneg {net : MECNetwork M N K U} {alloc : RadioComputeAlloc M N U}
    (h : net.IsRadioComputeFeasible alloc) (u : Fin U) (n : Fin N) :
    0 ≤ alloc.subchannel u n := (h.2.1 u n).nonneg

/-- Entrywise uplink transmit power nonnegativity extracted from `IsRadioComputeFeasible`. -/
lemma power_nonneg {net : MECNetwork M N K U} {alloc : RadioComputeAlloc M N U}
    (h : net.IsRadioComputeFeasible alloc) (u : Fin U) (n : Fin N) :
    0 ≤ alloc.power u n := h.2.2.2.1 u n

/-- Edge CPU frequency nonnegativity extracted from `MECNetwork.IsRadioComputeFeasible`. -/
lemma cpuFreq_nonneg {net : MECNetwork M N K U} {alloc : RadioComputeAlloc M N U}
    (h : net.IsRadioComputeFeasible alloc) (u : Fin U) (j : Fin M) :
    0 ≤ alloc.cpuFreq u j := h.2.2.2.2.2.2 u j

/-- Constructor for `MECNetwork.IsRadioComputeFeasible` deriving `0 ≤ ∑ n, x_{u,n} p_{u,n}`
from binary subchannels and nonnegative powers. -/
theorem of_bounds {net : MECNetwork M N K U} {alloc : RadioComputeAlloc M N U}
    (hC1 : ∀ j : Fin M, ∀ n : Fin N, ∑ u ∈ net.cellUsers j, alloc.subchannel u n ≤ 1)
    (hC2 : ∀ u : Fin U, ∀ n : Fin N, Optimization.IsBinary (alloc.subchannel u n))
    (hC3 : ∀ u : Fin U, ∑ n : Fin N, alloc.subchannel u n * alloc.power u n ≤ net.maxPower u)
    (hPow : ∀ u : Fin U, ∀ n : Fin N, 0 ≤ alloc.power u n)
    (hC6 : ∀ k : Fin K, ∑ u ∈ net.sliceUsers k, ∑ n : Fin N, alloc.subchannel u n ≤
      net.sliceBwQuota k * (M : ℝ) * (N : ℝ))
    (hC7 : ∀ k : Fin K, ∑ u ∈ net.sliceUsers k, ∑ j : Fin M, alloc.cpuFreq u j ≤
      net.sliceCpuQuota k * net.totalEdgeCpu)
    (hCpu : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ alloc.cpuFreq u j) :
    net.IsRadioComputeFeasible alloc := by
  refine ⟨hC1, hC2, fun u ↦ ⟨?_, hC3 u⟩, hPow, hC6, hC7, hCpu⟩
  exact Finset.sum_nonneg fun n _ ↦ mul_nonneg (hC2 u n).nonneg (hPow u n)

end MECNetwork.IsRadioComputeFeasible

/-- Positivity condition ensuring every user with positive total offloading fraction receives
positive uplink rate and every active user-server offloading link has positive CPU frequency. -/
@[expose]
def MECNetwork.IsActiveOffloadingPair (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) : Prop :=
  (∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j → 0 < net.userDataRate alloc u) ∧
  (∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < alloc.cpuFreq u j)

/-- Definitional unfolding of `MECNetwork.IsActiveOffloadingPair`. -/
lemma isActiveOffloadingPair_def (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) :
    net.IsActiveOffloadingPair alloc y =
      ((∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j → 0 < net.userDataRate alloc u) ∧
      (∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < alloc.cpuFreq u j)) := rfl

@[grind =]
lemma isActiveOffloadingPair_iff (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) :
    net.IsActiveOffloadingPair alloc y ↔
      (∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j → 0 < net.userDataRate alloc u) ∧
      (∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < alloc.cpuFreq u j) := by rfl

/-- Joint feasibility of `(alloc, y)` for the global problem (`C_1`–`C_9` with complete `[0, 1]`
bounds, entrywise nonnegativity of powers and CPU frequencies, and active offloading rate/CPU
positivity `MECNetwork.IsActiveOffloadingPair`). -/
@[expose]
def MECNetwork.IsProblemFeasible (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) : Prop :=
  net.IsRadioComputeFeasible alloc ∧ net.IsOffloadingFeasible y ∧
    net.IsActiveOffloadingPair alloc y

/-- Definitional unfolding of `MECNetwork.IsProblemFeasible`. -/
lemma isProblemFeasible_def (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) :
    net.IsProblemFeasible alloc y =
      (net.IsRadioComputeFeasible alloc ∧ net.IsOffloadingFeasible y ∧
        net.IsActiveOffloadingPair alloc y) := rfl

@[grind =]
lemma isProblemFeasible_iff (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) :
    net.IsProblemFeasible alloc y ↔
      net.IsRadioComputeFeasible alloc ∧ net.IsOffloadingFeasible y ∧
        net.IsActiveOffloadingPair alloc y := by rfl

end Feasibility

/-! ### Nonnegativity, positivity, and global objective lower bound -/

section Nonnegativity

variable {M N K U : ℕ} {net : MECNetwork M N K U} {alloc : RadioComputeAlloc M N U}
  {y : OffloadingPlan M U}

/-- Inter-cell interference is nonnegative for any well-formed network and feasible radio/compute
allocation. -/
theorem interCellInterference_nonneg (hNet : net.IsWellFormed)
    (hAlloc : net.IsRadioComputeFeasible alloc) (u : Fin U) (n : Fin N) :
    0 ≤ net.interCellInterference alloc u n := by
  rw [interCellInterference_apply]
  refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun u' _ ↦ ?_
  exact mul_nonneg (mul_nonneg (hAlloc.subchannel_nonneg u' n) (hAlloc.power_nonneg u' n))
    (hNet.channelGain_nonneg u' (net.assignedServer u) n)

/-- Per-subchannel data rate is nonnegative for any well-formed network and feasible radio/compute
allocation. -/
theorem subchannelRate_nonneg (hNet : net.IsWellFormed)
    (hAlloc : net.IsRadioComputeFeasible alloc) (u : Fin U) (n : Fin N) :
    0 ≤ net.subchannelRate alloc u n := by
  rw [subchannelRate_apply]
  have hNum : 0 ≤ alloc.subchannel u n * alloc.power u n *
      net.channelGain u (net.assignedServer u) n :=
    mul_nonneg (mul_nonneg (hAlloc.subchannel_nonneg u n) (hAlloc.power_nonneg u n))
      (hNet.channelGain_nonneg u (net.assignedServer u) n)
  have hDen : 0 ≤ net.noisePower + net.interCellInterference alloc u n :=
    add_nonneg (le_of_lt hNet.noisePower_pos) (interCellInterference_nonneg hNet hAlloc u n)
  exact mul_nonneg (le_of_lt hNet.bandwidth_pos)
    (Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right (div_nonneg hNum hDen)))

/-- Total user uplink data rate is nonnegative for any well-formed network and feasible
radio/compute allocation. -/
theorem userDataRate_nonneg (hNet : net.IsWellFormed)
    (hAlloc : net.IsRadioComputeFeasible alloc) (u : Fin U) :
    0 ≤ net.userDataRate alloc u :=
  Finset.sum_nonneg fun n _ ↦ subchannelRate_nonneg hNet hAlloc u n

/-- Positivity of per-subchannel rate when subchannel `n` is assigned (`x_{u,n} = 1`), transmit
power is positive (`0 < p_{u,n}`), and direct channel gain is positive (`0 < h_{u,m_u,n}`). -/
theorem subchannelRate_pos_of_pos (hNet : net.IsWellFormed)
    (hAlloc : net.IsRadioComputeFeasible alloc) {u : Fin U} {n : Fin N}
    (hx : alloc.subchannel u n = 1) (hp : 0 < alloc.power u n)
    (hh : 0 < net.channelGain u (net.assignedServer u) n) :
    0 < net.subchannelRate alloc u n := by
  rw [subchannelRate_apply]
  have hNum : 0 < alloc.subchannel u n * alloc.power u n *
      net.channelGain u (net.assignedServer u) n := by rw [hx, one_mul]; exact mul_pos hp hh
  have hDen : 0 < net.noisePower + net.interCellInterference alloc u n :=
    add_pos_of_pos_of_nonneg hNet.noisePower_pos (interCellInterference_nonneg hNet hAlloc u n)
  exact mul_pos hNet.bandwidth_pos
    (Real.logb_pos (by norm_num) (lt_add_of_pos_right 1 (div_pos hNum hDen)))

/-- Positivity of total user data rate whenever at least one subchannel achieves positive rate. -/
theorem userDataRate_pos_of_subchannelRate_pos (hNet : net.IsWellFormed)
    (hAlloc : net.IsRadioComputeFeasible alloc) {u : Fin U} {n : Fin N}
    (hr : 0 < net.subchannelRate alloc u n) : 0 < net.userDataRate alloc u := by
  rw [userDataRate_apply]
  exact lt_of_lt_of_le hr
    (Finset.single_le_sum (fun n' _ ↦ subchannelRate_nonneg hNet hAlloc u n') (Finset.mem_univ n))

/-- Offloaded task bit volume is nonnegative for any well-formed network and feasible offloading
plan. -/
theorem offloadedBits_nonneg (hNet : net.IsWellFormed) (hy : net.IsOffloadingFeasible y)
    (u : Fin U) : 0 ≤ net.offloadedBits y u :=
  mul_nonneg (Finset.sum_nonneg fun j _ ↦ hy.edgeFrac_nonneg u j) (le_of_lt (hNet.taskSize_pos u))

/-- Uplink communication delay is nonnegative under well-formedness and feasibility. -/
theorem commDelay_nonneg (hNet : net.IsWellFormed) (hAlloc : net.IsRadioComputeFeasible alloc)
    (hy : net.IsOffloadingFeasible y) (u : Fin U) : 0 ≤ net.commDelay alloc y u :=
  div_nonneg (offloadedBits_nonneg hNet hy u) (userDataRate_nonneg hNet hAlloc u)

/-- Local computation delay is nonnegative under well-formedness and offloading feasibility. -/
theorem localDelay_nonneg (hNet : net.IsWellFormed) (hy : net.IsOffloadingFeasible y)
    (u : Fin U) : 0 ≤ net.localDelay y u :=
  div_nonneg (mul_nonneg (mul_nonneg (hy.localFrac_nonneg u) (le_of_lt (hNet.taskSize_pos u)))
    (le_of_lt (hNet.cpuPerBit_pos u))) (le_of_lt (hNet.localCpuFreq_pos u))

/-- Inter-server hand-off delay sum is nonnegative under well-formedness and offloading
feasibility. -/
theorem handoffDelaySum_nonneg (hNet : net.IsWellFormed) (hy : net.IsOffloadingFeasible y)
    (u : Fin U) : 0 ≤ net.handoffDelaySum y u :=
  Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hy.edgeFrac_nonneg u j) (hNet.handoffDelay_nonneg (net.assignedServer u) j)

/-- Edge computation delay is nonnegative under well-formedness and feasibility. -/
theorem offloadCompDelay_nonneg (hNet : net.IsWellFormed)
    (hAlloc : net.IsRadioComputeFeasible alloc) (hy : net.IsOffloadingFeasible y) (u : Fin U) :
    0 ≤ net.offloadCompDelay alloc.cpuFreq y u :=
  Finset.sum_nonneg fun j _ ↦
    div_nonneg (mul_nonneg (mul_nonneg (hy.edgeFrac_nonneg u j) (le_of_lt (hNet.taskSize_pos u)))
      (le_of_lt (hNet.cpuPerBit_pos u))) (hAlloc.cpuFreq_nonneg u j)

/-- Sequential-sum upper bound on parallel server execution under network well-formedness and
joint feasibility. -/
theorem singleServerCompDelay_le_offloadCompDelay_of_feasible (hNet : net.IsWellFormed)
    (hAlloc : net.IsRadioComputeFeasible alloc) (hy : net.IsOffloadingFeasible y)
    (u : Fin U) (j : Fin M) :
    y.edgeFrac u j * net.taskSize u * net.cpuPerBit u / alloc.cpuFreq u j ≤
      net.offloadCompDelay alloc.cpuFreq y u := by
  refine singleServerCompDelay_le_offloadCompDelay net alloc.cpuFreq y u j fun j' ↦ ?_
  exact div_nonneg (mul_nonneg (mul_nonneg (hy.edgeFrac_nonneg u j')
    (le_of_lt (hNet.taskSize_pos u))) (le_of_lt (hNet.cpuPerBit_pos u)))
    (hAlloc.cpuFreq_nonneg u j')

/-- Total edge delay is nonnegative under well-formedness and feasibility. -/
theorem edgeDelay_nonneg (hNet : net.IsWellFormed) (hAlloc : net.IsRadioComputeFeasible alloc)
    (hy : net.IsOffloadingFeasible y) (u : Fin U) : 0 ≤ net.edgeDelay alloc y u :=
  add_nonneg (add_nonneg (commDelay_nonneg hNet hAlloc hy u) (handoffDelaySum_nonneg hNet hy u))
    (offloadCompDelay_nonneg hNet hAlloc hy u)

/-- Total end-to-end user delay is nonnegative under well-formedness and feasibility. -/
theorem totalUserDelay_nonneg (hNet : net.IsWellFormed) (hAlloc : net.IsRadioComputeFeasible alloc)
    (hy : net.IsOffloadingFeasible y) (u : Fin U) : 0 ≤ net.totalUserDelay alloc y u :=
  add_nonneg (localDelay_nonneg hNet hy u) (edgeDelay_nonneg hNet hAlloc hy u)

/-- Rewriting the slice-grouped objective `MECNetwork.weightedDelayDeviation` as a single sum
over all users `u : Fin U`. -/
theorem weightedDelayDeviation_eq_sum_users (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) :
    net.weightedDelayDeviation alloc y = ∑ u : Fin U, net.sliceWeight (net.userSlice u) *
      (net.totalUserDelay alloc y u - net.delayThreshold (net.userSlice u)) := by
  rw [weightedDelayDeviation_def net alloc y, ← sum_sliceUsers_eq_sum net]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u hu ↦ ?_
  rw [(mem_sliceUsers_iff net k u).mp hu]

/-- Global lower bound on `MECNetwork.weightedDelayDeviation` over all feasible solutions of a
well-formed network: since `0 ≤ T_u` and `0 < λ_k`, the objective is bounded below by
`- ∑ k : Fin K, ∑ _ ∈ net.sliceUsers k, net.sliceWeight k * net.delayThreshold k`. -/
theorem weightedDelayDeviation_ge_of_feasible (hNet : net.IsWellFormed)
    (hFeas : net.IsProblemFeasible alloc y) :
    - ∑ k : Fin K, ∑ _ ∈ net.sliceUsers k, net.sliceWeight k * net.delayThreshold k ≤
      net.weightedDelayDeviation alloc y := by
  rw [weightedDelayDeviation_def]
  simp_rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
  have hDelay : 0 ≤ net.totalUserDelay alloc y u :=
    totalUserDelay_nonneg hNet hFeas.1 hFeas.2.1 u
  have hWeight : 0 ≤ net.sliceWeight k := le_of_lt (hNet.sliceWeight_pos k)
  nlinarith

end Nonnegativity

/-! ### Non-vacuity and `C_9` boundary witnesses -/

/-- Canonical 2-cell, 2-subchannel, 2-slice, 2-user network witnessing that well-formedness,
joint problem feasibility, and positive partial offloading are simultaneously inhabited. -/
theorem exists_feasible_active_mecNetwork :
    ∃ (net : MECNetwork 2 2 2 2) (alloc : RadioComputeAlloc 2 2 2) (y : OffloadingPlan 2 2),
      net.IsWellFormed ∧ net.IsProblemFeasible alloc y ∧ 0 < y.edgeFrac 0 0 := by
  let net : MECNetwork 2 2 2 2 := ⟨1, 1, fun u ↦ u, fun u ↦ u, fun _ _ _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 2, fun m j ↦ if m = j then 0 else 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
  let alloc : RadioComputeAlloc 2 2 2 :=
    ⟨fun u n ↦ if u = n then 1 else 0, fun u n ↦ if u = n then 1 else 0,
      fun u j ↦ if u = j then 1 else 0⟩
  let y : OffloadingPlan 2 2 := ⟨fun _ ↦ 1 / 2, fun u j ↦ if u = j then 1 / 2 else 0⟩
  have hNet : net.IsWellFormed := by
    refine ⟨by norm_num, by norm_num, fun _ _ _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun m j ↦ ?_, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num⟩
    dsimp only [net]; split_ifs <;> norm_num
  have hCard : ∀ k : Fin 2, (Finset.univ.filter fun u : Fin 2 ↦ u = k).card = 1 := by decide
  have hAlloc : net.IsRadioComputeFeasible alloc := by
    refine MECNetwork.IsRadioComputeFeasible.of_bounds ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro j n; fin_cases j <;> fin_cases n <;> simp [net, alloc, MECNetwork.cellUsers]
    · intro u n; fin_cases u <;> fin_cases n <;> simp [alloc, Optimization.isBinary_iff]
    · intro u; fin_cases u <;> simp [net, alloc]
    · intro u n; fin_cases u <;> fin_cases n <;> simp [alloc]
    · intro k; simp [net, alloc, MECNetwork.sliceUsers, hCard k]; norm_num
    · intro k; simp [net, alloc, MECNetwork.sliceUsers, MECNetwork.totalEdgeCpu, hCard k]; norm_num
    · intro u j; fin_cases u <;> fin_cases j <;> simp [alloc]
  have hy : net.IsOffloadingFeasible y := ⟨fun u ↦ by fin_cases u <;> simp [net, y] <;> norm_num,
    fun j ↦ by fin_cases j <;> simp [net, y] <;> norm_num,
    fun u ↦ by fin_cases u <;> simp [y] <;> norm_num, fun _ ↦ by simp [y]; norm_num,
    fun u j ↦ by fin_cases u <;> fin_cases j <;> simp [y] <;> norm_num⟩
  have hAct : net.IsActiveOffloadingPair alloc y := by
    refine ⟨fun u _ ↦ ?_, fun u j huj ↦ ?_⟩
    · exact userDataRate_pos_of_subchannelRate_pos hNet hAlloc
        (subchannelRate_pos_of_pos hNet hAlloc (n := u)
          (by simp [alloc]) (by simp [alloc]) (by simp [net]))
    · fin_cases u <;> fin_cases j <;> simp [y, alloc] at huj ⊢
  exact ⟨net, alloc, y, hNet, ⟨hAlloc, hy, hAct⟩, by simp [y]⟩

/-- Counterexample witness on a 2-cell well-formed network showing that literal `C_9`
(`MECNetwork.IsRawOffloadingFeasible`, which omits `y_{u,0} \in [0, 1]`) admits feasible plans
with negative local offloading fraction `y_{u,0} = -1` and negative local computation delay. -/
theorem exists_rawOffloadingFeasible_neg_localFrac :
    ∃ (net : MECNetwork 2 1 1 1) (y : OffloadingPlan 2 1),
      net.IsWellFormed ∧ net.IsRawOffloadingFeasible y ∧
        y.localFrac 0 < 0 ∧ net.localDelay y 0 < 0 ∧ ¬ net.IsOffloadingFeasible y := by
  let net : MECNetwork 2 1 1 1 := ⟨1, 1, fun _ ↦ 0, fun _ ↦ 0, fun _ _ _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
  let y : OffloadingPlan 2 1 := ⟨fun _ ↦ -1, fun _ _ ↦ 1⟩
  have hNet : net.IsWellFormed := ⟨by norm_num, by norm_num, fun _ _ _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hRaw : net.IsRawOffloadingFeasible y := ⟨fun u ↦ by fin_cases u; simp [net, y],
    fun j ↦ by fin_cases j <;> simp [net, y], fun u ↦ by fin_cases u; simp [y]; norm_num,
    fun u j ↦ by fin_cases u; fin_cases j <;> simp [y]⟩
  have hNotFeas : ¬ net.IsOffloadingFeasible y := by
    intro hFeas; have h0 := hFeas.localFrac_nonneg 0; simp [y] at h0; linarith
  exact ⟨net, y, hNet, hRaw, by simp [y], by simp [net, y], hNotFeas⟩

end Papers.arxiv_2101_03405
