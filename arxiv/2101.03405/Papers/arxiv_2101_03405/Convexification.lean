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

public import PaperLib.Optimization.Fractional.RatioQuadTransform
public import Papers.arxiv_2101_03405.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Filter.Extr

import PaperLib.Optimization.Fractional.ConvexSurrogates
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convexification of the Resource Allocation Subproblem

Two-stage fractional-programming convexification of the joint radio and edge computation resource
allocation subproblem (`P2`) in the sliced multi-cell MEC model of Sheyda Zarandi and Hina
Tabassum (*Delay Minimization in Sliced Multi-Cell Mobile Edge Computing (MEC) Systems*,
`arXiv:2101.03405v1`).

## Main declarations

- **Power-domain communication and delay functions**: `MECNetwork.powerInterference`,
  `MECNetwork.powerSubchannelRate`, `MECNetwork.powerUserRate`, `MECNetwork.powerWeightedDelay`,
  together with `_def` / `_apply` lemmas, nonnegativity/positivity properties, and the exact
  identity `weightedDelayDeviation_eq_powerWeightedDelay_add_localDelay` under the variable
  substitution `x_{u,n} p_{u,n} = p_{u,n}`.
- **Quadratic transform for communication delay**: `MECNetwork.p2QuadSurrogate`,
  `MECNetwork.p2QuadAux`, `MECNetwork.p2QuadSurrogateUnfactored`,
  `p2QuadSurrogateUnfactored_eq_p2QuadSurrogate`, `powerWeightedDelay_le_p2QuadSurrogate`,
  `p2QuadSurrogate_p2QuadAux`, `p2QuadSurrogate_eq_powerWeightedDelay_of_active`, and
  `isMinOn_powerWeightedDelay_iff_exists_isMinOn_p2QuadSurrogate`.
- **Logarithmic SINR rate surrogate and convexity**: `MECNetwork.rateSurrogateArg`,
  `MECNetwork.rateSurrogate`, `MECNetwork.totalRateSurrogate`, `MECNetwork.rateSurrogateAux`,
  `rateSurrogate_le`, `totalRateSurrogate_le`, `one_add_rateSurrogateArg_aux_pos`,
  `rateSurrogate_rateSurrogateAux`, `totalRateSurrogate_rateSurrogateAux`,
  `concaveOn_rateSurrogate`, `concaveOn_totalRateSurrogate`, and
  `convexOn_inv_sq_totalRateSurrogate`.
- **Two-stage delay surrogate and joint convexity in `(P, F)`**: `MECNetwork.delaySurrogate`,
  `p2QuadSurrogate_le_delaySurrogate`, `powerWeightedDelay_le_delaySurrogate`,
  `delaySurrogate_aux_eq`, `p2QuadSurrogate_le_delaySurrogate_of_active`,
  `powerWeightedDelay_le_delaySurrogate_of_active`, `delaySurrogate_aux_eq_of_active`,
  `isMinOn_powerWeightedDelay_iff_exists_isMinOn_delaySurrogate`,
  `convexOn_delaySurrogate_power_compute`, `exists_convexification_surrogate_witness`, and
  `exists_inactive_pair_convexification_witness`.

## Source correspondence

Formalizes Section IV (Eq. (9), Eqs. (12)–(14), Lemma 1 and
Lemma 2) of `minor_revision_paper.tex` (`arXiv:2101.03405v1`).

## Formalization notes

1. In Section IV (Eq. (12)), Lemma 1 writes the transformed communication delay term as
   `y_{u,j} L_u \frac{1}{2 R_u(\mathbf{P})^2}`, leaving `j` unbound, omitting the auxiliary
   variable `t_u > 0` and its additive term `t_u` (from Eq. (13) with `B_u = 1`,
   `A_u = R_u(\mathbf{P})`), and omitting the local computation delay `T_u^L(\mathbf{Y})` (which
   is constant in `(\mathbf{X}, \mathbf{P}, \mathbf{F})`). `MECNetwork.p2QuadSurrogate` restores
   the factored Shen–Yu surrogate `(\sum_{j \in \mathcal{M}} y_{u,j} L_u) (t_u + 1 / (4 t_u
   R_u(\mathbf{P})^2))`, and `MECNetwork.p2QuadSurrogateUnfactored` records the equivalent
   unfactored form with numerator `B_u = \sum_{j \in \mathcal{M}} y_{u,j} L_u`.
2. In Section IV (Eq. (14)), Lemma 2 omits the subchannel bandwidth factor `B` in front
   of `\log_2(...)` relative to the rate definition in Section II, and requires strict positivity
   of the surrogate SINR argument (`0 < net.rateSurrogateArg P Z u n`) for majorization and
   concavity of `\hat{r}_{u,n}` as well as `0 < net.totalRateSurrogate P Z u` for convexity of
   `1 / R_u(\mathbf{P})^2`.
-/

public section

namespace Papers.arxiv_2101_03405

/-! ### Power-domain interference, rates, and subproblem objective -/

section PowerDomainModel

variable {M N K U : ℕ}

/-- Inter-cell interference `I_{u,n}(\mathbf{P})` after substituting `x_{u',n} p_{u',n} \mapsto
p_{u',n}`. -/
@[expose]
def MECNetwork.powerInterference (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase (net.assignedServer u),
    ∑ u' ∈ net.cellUsers j, P u' n * net.channelGain u' (net.assignedServer u) n

/-- Functional unfolding of `MECNetwork.powerInterference`. -/
lemma powerInterference_def (net : MECNetwork M N K U) (P : Fin U → Fin N → ℝ) :
    net.powerInterference P = fun u n ↦ ∑ j ∈ Finset.univ.erase (net.assignedServer u),
      ∑ u' ∈ net.cellUsers j, P u' n * net.channelGain u' (net.assignedServer u) n := rfl

/-- Pointwise evaluation of `MECNetwork.powerInterference`. -/
@[simp, grind =]
lemma powerInterference_apply (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) :
    net.powerInterference P u n = ∑ j ∈ Finset.univ.erase (net.assignedServer u),
      ∑ u' ∈ net.cellUsers j, P u' n * net.channelGain u' (net.assignedServer u) n := rfl

/-- Per-subchannel achievable uplink rate `r_{u,n}(\mathbf{P})` after substituting
`x_{u,n} p_{u,n} \mapsto p_{u,n}`. -/
@[expose]
noncomputable def MECNetwork.powerSubchannelRate (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) : ℝ :=
  net.bandwidth * Real.logb 2
    (1 + P u n * net.channelGain u (net.assignedServer u) n /
      (net.noisePower + net.powerInterference P u n))

/-- Functional unfolding of `MECNetwork.powerSubchannelRate`. -/
lemma powerSubchannelRate_def (net : MECNetwork M N K U) (P : Fin U → Fin N → ℝ) :
    net.powerSubchannelRate P = fun u n ↦ net.bandwidth * Real.logb 2
      (1 + P u n * net.channelGain u (net.assignedServer u) n /
        (net.noisePower + net.powerInterference P u n)) := rfl

/-- Pointwise evaluation of `MECNetwork.powerSubchannelRate`. -/
@[simp, grind =]
lemma powerSubchannelRate_apply (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) :
    net.powerSubchannelRate P u n = net.bandwidth * Real.logb 2
      (1 + P u n * net.channelGain u (net.assignedServer u) n /
        (net.noisePower + net.powerInterference P u n)) := rfl

/-- Total user uplink data rate `R_u(\mathbf{P}) = \sum_{n \in \mathcal{N}} r_{u,n}(\mathbf{P})`.
-/
@[expose]
noncomputable def MECNetwork.powerUserRate (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (u : Fin U) : ℝ :=
  ∑ n : Fin N, net.powerSubchannelRate P u n

/-- Functional unfolding of `MECNetwork.powerUserRate`. -/
lemma powerUserRate_def (net : MECNetwork M N K U) (P : Fin U → Fin N → ℝ) :
    net.powerUserRate P = fun u ↦ ∑ n : Fin N, net.powerSubchannelRate P u n := rfl

/-- Pointwise evaluation of `MECNetwork.powerUserRate`. -/
@[simp, grind =]
lemma powerUserRate_apply (net : MECNetwork M N K U) (P : Fin U → Fin N → ℝ) (u : Fin U) :
    net.powerUserRate P u = ∑ n : Fin N, net.powerSubchannelRate P u n := rfl

/-- Subproblem objective `T(\mathbf{P}, \mathbf{F})` for fixed offloading plan `y`, omitting
the constant local computation delay `T_u^L(\mathbf{Y})`. -/
@[expose]
noncomputable def MECNetwork.powerWeightedDelay (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) (P : Fin U → Fin N → ℝ) (F : Fin U → Fin M → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ u ∈ net.sliceUsers k,
    net.sliceWeight k * (net.offloadedBits y u / net.powerUserRate P u +
      net.handoffDelaySum y u + net.offloadCompDelay F y u - net.delayThreshold k)

/-- Definitional unfolding of `MECNetwork.powerWeightedDelay`. -/
lemma powerWeightedDelay_def (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) (P : Fin U → Fin N → ℝ) (F : Fin U → Fin M → ℝ) :
    net.powerWeightedDelay y P F = ∑ k : Fin K, ∑ u ∈ net.sliceUsers k,
      net.sliceWeight k * (net.offloadedBits y u / net.powerUserRate P u +
        net.handoffDelaySum y u + net.offloadCompDelay F y u - net.delayThreshold k) := rfl

/-- Nonnegativity of `MECNetwork.powerInterference` for entrywise nonnegative power matrices. -/
theorem powerInterference_nonneg {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (u : Fin U) (n : Fin N) : 0 ≤ net.powerInterference P u n := by
  rw [powerInterference_apply]
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun u' _ ↦
    mul_nonneg (hP u' n) (hNet.channelGain_nonneg u' (net.assignedServer u) n)

/-- Nonnegativity of `MECNetwork.powerSubchannelRate` for entrywise nonnegative power matrices. -/
theorem powerSubchannelRate_nonneg {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (u : Fin U) (n : Fin N) : 0 ≤ net.powerSubchannelRate P u n := by
  rw [powerSubchannelRate_apply]
  have hNum : 0 ≤ P u n * net.channelGain u (net.assignedServer u) n :=
    mul_nonneg (hP u n) (hNet.channelGain_nonneg u (net.assignedServer u) n)
  have hDen : 0 ≤ net.noisePower + net.powerInterference P u n :=
    add_nonneg hNet.noisePower_pos.le (powerInterference_nonneg hNet hP u n)
  exact mul_nonneg hNet.bandwidth_pos.le
    (Real.logb_nonneg one_lt_two (le_add_of_nonneg_right (div_nonneg hNum hDen)))

/-- Nonnegativity of `MECNetwork.powerUserRate` for entrywise nonnegative power matrices. -/
theorem powerUserRate_nonneg {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n') (u : Fin U) :
    0 ≤ net.powerUserRate P u :=
  Finset.sum_nonneg fun n _ ↦ powerSubchannelRate_nonneg hNet hP u n

/-- Positivity of `MECNetwork.powerSubchannelRate` when transmit power and direct channel gain are
strictly positive. -/
theorem powerSubchannelRate_pos_of_pos {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    {u : Fin U} {n : Fin N} (hp : 0 < P u n)
    (hh : 0 < net.channelGain u (net.assignedServer u) n) :
    0 < net.powerSubchannelRate P u n := by
  rw [powerSubchannelRate_apply]
  have hNum : 0 < P u n * net.channelGain u (net.assignedServer u) n := mul_pos hp hh
  have hDen : 0 < net.noisePower + net.powerInterference P u n :=
    add_pos_of_pos_of_nonneg hNet.noisePower_pos (powerInterference_nonneg hNet hP u n)
  exact mul_pos hNet.bandwidth_pos
    (Real.logb_pos one_lt_two (lt_add_of_pos_right 1 (div_pos hNum hDen)))

/-- Positivity of `MECNetwork.powerUserRate` whenever at least one subchannel achieves positive
rate. -/
theorem powerUserRate_pos_of_subchannelRate_pos {net : MECNetwork M N K U}
    (hNet : net.IsWellFormed) {P : Fin U → Fin N → ℝ}
    (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n') {u : Fin U} {n : Fin N}
    (hr : 0 < net.powerSubchannelRate P u n) : 0 < net.powerUserRate P u := by
  rw [powerUserRate_apply]
  exact lt_of_lt_of_le hr
    (Finset.single_le_sum (fun n' _ ↦ powerSubchannelRate_nonneg hNet hP u n') (Finset.mem_univ n))

private lemma offloadedBits_nonneg_of_nonneg {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j) (u : Fin U) :
    0 ≤ net.offloadedBits y u := by
  rw [offloadedBits_apply]
  exact mul_nonneg (Finset.sum_nonneg fun j _ ↦ hy u j) (hNet.taskSize_pos u).le

/-- Exact relation between `MECNetwork.weightedDelayDeviation` and `MECNetwork.powerWeightedDelay`
whenever `alloc.subchannel u n * alloc.power u n = alloc.power u n` for all `u` and `n`. -/
theorem weightedDelayDeviation_eq_powerWeightedDelay_add_localDelay (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U)
    (hXP : ∀ u : Fin U, ∀ n : Fin N, alloc.subchannel u n * alloc.power u n = alloc.power u n) :
    net.weightedDelayDeviation alloc y =
      net.powerWeightedDelay y alloc.power alloc.cpuFreq +
        ∑ k : Fin K, ∑ u ∈ net.sliceUsers k, net.sliceWeight k * net.localDelay y u := by
  have hInt : ∀ u : Fin U, ∀ n : Fin N,
      net.interCellInterference alloc u n = net.powerInterference alloc.power u n := by
    intro u n
    rw [interCellInterference_apply, powerInterference_apply]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u' _ ↦ by rw [hXP u' n]
  have hRate : ∀ u : Fin U, net.userDataRate alloc u = net.powerUserRate alloc.power u := by
    intro u
    rw [userDataRate_apply, powerUserRate_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [subchannelRate_apply, powerSubchannelRate_apply, hXP u n, hInt u n]
  rw [weightedDelayDeviation_def net alloc y, powerWeightedDelay_def net y,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [totalUserDelay_apply, edgeDelay_apply, commDelay_apply, hRate u]
  ring

end PowerDomainModel

/-! ### Repaired Lemma 1: Shen–Yu quadratic transform for communication delay -/

section QuadraticTransformDelay

variable {M N K U : ℕ}

/-- Factored Shen–Yu quadratic-transform surrogate for `MECNetwork.powerWeightedDelay` using
`Optimization.quadMinSurrogate 1 (net.powerUserRate P u) (t u)` for each user. -/
@[expose]
noncomputable def MECNetwork.p2QuadSurrogate (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) (P : Fin U → Fin N → ℝ) (F : Fin U → Fin M → ℝ)
    (t : Fin U → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ u ∈ net.sliceUsers k,
    net.sliceWeight k *
      (net.offloadedBits y u * Optimization.quadMinSurrogate 1 (net.powerUserRate P u) (t u) +
        net.handoffDelaySum y u + net.offloadCompDelay F y u - net.delayThreshold k)

/-- Definitional unfolding of `MECNetwork.p2QuadSurrogate`. -/
lemma p2QuadSurrogate_def (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) (P : Fin U → Fin N → ℝ) (F : Fin U → Fin M → ℝ)
    (t : Fin U → ℝ) :
    net.p2QuadSurrogate y P F t = ∑ k : Fin K, ∑ u ∈ net.sliceUsers k,
      net.sliceWeight k *
        (net.offloadedBits y u * Optimization.quadMinSurrogate 1 (net.powerUserRate P u) (t u) +
          net.handoffDelaySum y u + net.offloadCompDelay F y u - net.delayThreshold k) := rfl

/-- Optimal auxiliary variable `t_u^*(P) = 1 / (2 R_u(P))` minimizing
`MECNetwork.p2QuadSurrogate` over `t > 0`. -/
@[expose]
noncomputable def MECNetwork.p2QuadAux (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (u : Fin U) : ℝ :=
  Optimization.quadMinAux 1 (net.powerUserRate P u)

/-- Functional unfolding of `MECNetwork.p2QuadAux`. -/
lemma p2QuadAux_def (net : MECNetwork M N K U) (P : Fin U → Fin N → ℝ) :
    net.p2QuadAux P = fun u ↦ Optimization.quadMinAux 1 (net.powerUserRate P u) := rfl

/-- Pointwise evaluation of `MECNetwork.p2QuadAux`. -/
@[simp, grind =]
lemma p2QuadAux_apply (net : MECNetwork M N K U) (P : Fin U → Fin N → ℝ) (u : Fin U) :
    net.p2QuadAux P u = Optimization.quadMinAux 1 (net.powerUserRate P u) := rfl

/-- Positivity of `MECNetwork.p2QuadAux` whenever the user's uplink rate is positive. -/
theorem p2QuadAux_pos (net : MECNetwork M N K U) {P : Fin U → Fin N → ℝ} {u : Fin U}
    (hRate : 0 < net.powerUserRate P u) : 0 < net.p2QuadAux P u := by
  rw [p2QuadAux_apply net P u]
  exact Optimization.quadMinAux_pos zero_lt_one hRate

/-- Unfactored Shen–Yu quadratic-transform surrogate for `MECNetwork.powerWeightedDelay` with
numerator `B_u = net.offloadedBits y u` and auxiliary vector `t'`. -/
@[expose]
noncomputable def MECNetwork.p2QuadSurrogateUnfactored (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) (P : Fin U → Fin N → ℝ) (F : Fin U → Fin M → ℝ)
    (t' : Fin U → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ u ∈ net.sliceUsers k,
    net.sliceWeight k *
      (Optimization.quadMinSurrogate (net.offloadedBits y u) (net.powerUserRate P u) (t' u) +
        net.handoffDelaySum y u + net.offloadCompDelay F y u - net.delayThreshold k)

/-- Definitional unfolding of `MECNetwork.p2QuadSurrogateUnfactored`. -/
lemma p2QuadSurrogateUnfactored_def (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) (P : Fin U → Fin N → ℝ) (F : Fin U → Fin M → ℝ)
    (t' : Fin U → ℝ) :
    net.p2QuadSurrogateUnfactored y P F t' = ∑ k : Fin K, ∑ u ∈ net.sliceUsers k,
      net.sliceWeight k *
        (Optimization.quadMinSurrogate (net.offloadedBits y u) (net.powerUserRate P u) (t' u) +
          net.handoffDelaySum y u + net.offloadCompDelay F y u - net.delayThreshold k) := rfl

private lemma quadMinSurrogate_div_eq_mul {L R t : ℝ} (hL : L ≠ 0) :
    Optimization.quadMinSurrogate L R (t / L) = L * Optimization.quadMinSurrogate 1 R t := by
  simp only [Optimization.quadMinSurrogate_def]
  by_cases ht : t = 0
  · simp [ht]
  · by_cases hR : R = 0
    · simp [hR]; field_simp
    · field_simp

/-- Exact algebraic equivalence between `MECNetwork.p2QuadSurrogateUnfactored` at
`t' u = t u / net.offloadedBits y u` and `MECNetwork.p2QuadSurrogate` at `t` when
`0 < net.offloadedBits y u`. -/
theorem p2QuadSurrogateUnfactored_eq_p2QuadSurrogate (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) (P : Fin U → Fin N → ℝ) (F : Fin U → Fin M → ℝ)
    (t : Fin U → ℝ) (hyPos : ∀ u : Fin U, 0 < net.offloadedBits y u) :
    net.p2QuadSurrogateUnfactored y P F (fun u ↦ t u / net.offloadedBits y u) =
      net.p2QuadSurrogate y P F t := by
  rw [p2QuadSurrogateUnfactored_def net y, p2QuadSurrogate_def net y]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [quadMinSurrogate_div_eq_mul (hyPos u).ne']

/-- Pointwise majorization of `MECNetwork.powerWeightedDelay` by `MECNetwork.p2QuadSurrogate` for
any `t > 0` whenever active offloading users receive positive uplink data rate. -/
theorem powerWeightedDelay_le_p2QuadSurrogate {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    (P : Fin U → Fin N → ℝ) (F : Fin U → Fin M → ℝ) {t : Fin U → ℝ}
    (ht : ∀ u : Fin U, 0 < t u)
    (hRate : ∀ u : Fin U, 0 < net.offloadedBits y u → 0 < net.powerUserRate P u) :
    net.powerWeightedDelay y P F ≤ net.p2QuadSurrogate y P F t := by
  rw [powerWeightedDelay_def, p2QuadSurrogate_def]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hNet.sliceWeight_pos k).le
  have hBits : 0 ≤ net.offloadedBits y u := offloadedBits_nonneg_of_nonneg hNet hy u
  have hComm : net.offloadedBits y u / net.powerUserRate P u ≤
      net.offloadedBits y u * Optimization.quadMinSurrogate 1 (net.powerUserRate P u) (t u) := by
    rcases hBits.eq_or_lt with hZero | hPos
    · rw [← hZero, zero_div, zero_mul]
    · have hR : net.powerUserRate P u ≠ 0 := (hRate u hPos).ne'
      rw [div_eq_mul_one_div, one_div]
      exact mul_le_mul_of_nonneg_left (Optimization.inv_le_quadMinSurrogate hR (ht u)) hBits
  linarith

/-- Exact attainment of `MECNetwork.powerWeightedDelay` by `MECNetwork.p2QuadSurrogate` at
`t = net.p2QuadAux P` when every user has positive uplink rate. -/
theorem p2QuadSurrogate_p2QuadAux (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) (P : Fin U → Fin N → ℝ) (F : Fin U → Fin M → ℝ)
    (hRate : ∀ u : Fin U, 0 < net.powerUserRate P u) :
    net.p2QuadSurrogate y P F (net.p2QuadAux P) = net.powerWeightedDelay y P F := by
  rw [p2QuadSurrogate_def net y, powerWeightedDelay_def net y]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [p2QuadAux_apply, Optimization.quadMinSurrogate_quadMinAux zero_lt_one (hRate u), mul_one_div]

/-- Exact attainment of `MECNetwork.powerWeightedDelay` by `MECNetwork.p2QuadSurrogate` when
`t u = net.p2QuadAux P u` on active offloading users (`0 < ∑ j, y.edgeFrac u j`), permitting zero
rate on inactive offloading users. -/
theorem p2QuadSurrogate_eq_powerWeightedDelay_of_active (net : MECNetwork M N K U)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    (P : Fin U → Fin N → ℝ) (F : Fin U → Fin M → ℝ) (t : Fin U → ℝ)
    (hRate : ∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j → 0 < net.powerUserRate P u)
    (ht : ∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j → t u = net.p2QuadAux P u) :
    net.p2QuadSurrogate y P F t = net.powerWeightedDelay y P F := by
  rw [p2QuadSurrogate_def, powerWeightedDelay_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  have hSumNn : 0 ≤ ∑ j : Fin M, y.edgeFrac u j := Finset.sum_nonneg fun j _ ↦ hy u j
  rcases hSumNn.eq_or_lt with hZero | hPos
  · have hBitsZero : net.offloadedBits y u = 0 := by
      rw [offloadedBits_apply, ← hZero, zero_mul]
    rw [hBitsZero, zero_mul, zero_div]
  · rw [ht u hPos, p2QuadAux_apply,
      Optimization.quadMinSurrogate_quadMinAux zero_lt_one (hRate u hPos), mul_one_div]

/-- Exact global minimization equivalence: for any constraint set `C` and active subset
`C_act = {pf ∈ C | (∀ u, 0 < ∑ j, y.edgeFrac u j → 0 < powerUserRate pf.1 u) ∧
∀ u j, 0 < y.edgeFrac u j → 0 < pf.2 u j}`, `pfStar ∈ C_act` minimizes
`MECNetwork.powerWeightedDelay y` over `C_act` if and only if there exists `tStar > 0` such that
`(pfStar, tStar)` jointly minimizes `MECNetwork.p2QuadSurrogate y` over
`C_act ×ˢ {t | ∀ u, 0 < t u}`. -/
theorem isMinOn_powerWeightedDelay_iff_exists_isMinOn_p2QuadSurrogate
    {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    (C : Set ((Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ)))
    (pfStar : (Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ))
    (hpfStar : pfStar ∈ C ∧
      (∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j → 0 < net.powerUserRate pfStar.1 u) ∧
      ∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < pfStar.2 u j) :
    IsMinOn (fun pf ↦ net.powerWeightedDelay y pf.1 pf.2)
        {pf ∈ C | (∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j → 0 < net.powerUserRate pf.1 u) ∧
          ∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < pf.2 u j} pfStar ↔
      ∃ tStar : Fin U → ℝ, (∀ u : Fin U, 0 < tStar u) ∧
        IsMinOn (fun q : ((Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ)) × (Fin U → ℝ) ↦
            net.p2QuadSurrogate y q.1.1 q.1.2 q.2)
          ({pf ∈ C |
              (∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j → 0 < net.powerUserRate pf.1 u) ∧
              ∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < pf.2 u j} ×ˢ
            {t : Fin U → ℝ | ∀ u : Fin U, 0 < t u}) (pfStar, tStar) := by
  classical
  let tChoice : (Fin U → Fin N → ℝ) → Fin U → ℝ := fun P u ↦
    if 0 < net.powerUserRate P u then net.p2QuadAux P u else 1
  have htChoice_pos : ∀ P u, 0 < tChoice P u := fun P u ↦ by
    dsimp only [tChoice]
    split_ifs with hR
    · exact p2QuadAux_pos net hR
    · exact zero_lt_one
  have hEq_of_active : ∀ (pf : (Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ)),
      (∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j → 0 < net.powerUserRate pf.1 u) →
      net.p2QuadSurrogate y pf.1 pf.2 (tChoice pf.1) = net.powerWeightedDelay y pf.1 pf.2 := by
    intro pf hR
    refine p2QuadSurrogate_eq_powerWeightedDelay_of_active net hy pf.1 pf.2 (tChoice pf.1) hR
      fun u hu ↦ ?_
    simp only [tChoice, hR u hu, ↓reduceIte]
  constructor
  · intro hMin
    refine ⟨tChoice pfStar.1, htChoice_pos pfStar.1, ?_⟩
    rintro ⟨pf, t⟩ ⟨hpf, ht⟩
    change net.p2QuadSurrogate y pfStar.1 pfStar.2 (tChoice pfStar.1) ≤
      net.p2QuadSurrogate y pf.1 pf.2 t
    rw [hEq_of_active pfStar hpfStar.2.1]
    refine (hMin hpf).trans (powerWeightedDelay_le_p2QuadSurrogate hNet hy pf.1 pf.2 ht ?_)
    intro u hBits
    rw [offloadedBits_apply] at hBits
    have hSumPos : 0 < ∑ j : Fin M, y.edgeFrac u j :=
      pos_of_mul_pos_left hBits (hNet.taskSize_pos u).le
    exact hpf.2.1 u hSumPos
  · rintro ⟨tStar, htStar, hMin⟩ pf hpf
    have hLow : net.powerWeightedDelay y pfStar.1 pfStar.2 ≤
        net.p2QuadSurrogate y pfStar.1 pfStar.2 tStar := by
      refine powerWeightedDelay_le_p2QuadSurrogate hNet hy pfStar.1 pfStar.2 htStar ?_
      intro u hBits
      rw [offloadedBits_apply] at hBits
      have hSumPos : 0 < ∑ j : Fin M, y.edgeFrac u j :=
        pos_of_mul_pos_left hBits (hNet.taskSize_pos u).le
      exact hpfStar.2.1 u hSumPos
    have hMem : (pf, tChoice pf.1) ∈
        {pf ∈ C |
            (∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j → 0 < net.powerUserRate pf.1 u) ∧
            ∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < pf.2 u j} ×ˢ
          {t : Fin U → ℝ | ∀ u : Fin U, 0 < t u} :=
      Set.mk_mem_prod hpf (htChoice_pos pf.1)
    have hMid := hMin hMem
    change net.p2QuadSurrogate y pfStar.1 pfStar.2 tStar ≤
      net.p2QuadSurrogate y pf.1 pf.2 (tChoice pf.1) at hMid
    rw [hEq_of_active pf hpf.2.1] at hMid
    exact hLow.trans hMid

end QuadraticTransformDelay

/-! ### Repaired Lemma 2: Logarithmic SINR rate surrogate and convexity -/

section RateConvexification

variable {M N K U : ℕ}

/-- Inside argument `1 + 2 z_{u,n} \sqrt{h_{u,m_u,n} p_{u,n}} - z_{u,n}^2 (I_{u,n}(\mathbf{P}) +
\sigma^2)` of the logarithmic SINR rate surrogate. -/
@[expose]
noncomputable def MECNetwork.rateSurrogateArg (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (Z : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) : ℝ :=
  1 + Optimization.quadMaxSurrogate
    (net.channelGain u (net.assignedServer u) n * P u n)
    (net.powerInterference P u n + net.noisePower) (Z u n)

/-- Functional unfolding of `MECNetwork.rateSurrogateArg`. -/
lemma rateSurrogateArg_def (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (Z : Fin U → Fin N → ℝ) :
    net.rateSurrogateArg P Z = fun u n ↦ 1 + Optimization.quadMaxSurrogate
      (net.channelGain u (net.assignedServer u) n * P u n)
      (net.powerInterference P u n + net.noisePower) (Z u n) := rfl

/-- Pointwise evaluation of `MECNetwork.rateSurrogateArg`. -/
@[simp, grind =]
lemma rateSurrogateArg_apply (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (Z : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) :
    net.rateSurrogateArg P Z u n = 1 + Optimization.quadMaxSurrogate
      (net.channelGain u (net.assignedServer u) n * P u n)
      (net.powerInterference P u n + net.noisePower) (Z u n) := rfl

/-- Concave per-subchannel rate surrogate `\hat{r}_{u,n}(\mathbf{P}, z_{u,n}) = B \log_2(1 + 2
z_{u,n} \sqrt{h_{u,m_u,n} p_{u,n}} - z_{u,n}^2 (I_{u,n}(\mathbf{P}) + \sigma^2))`. -/
@[expose]
noncomputable def MECNetwork.rateSurrogate (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (Z : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) : ℝ :=
  Optimization.logSinrSurrogate net.bandwidth
    (net.channelGain u (net.assignedServer u) n * P u n)
    (net.powerInterference P u n + net.noisePower) (Z u n)

/-- Functional unfolding of `MECNetwork.rateSurrogate`. -/
lemma rateSurrogate_def (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (Z : Fin U → Fin N → ℝ) :
    net.rateSurrogate P Z = fun u n ↦ Optimization.logSinrSurrogate net.bandwidth
      (net.channelGain u (net.assignedServer u) n * P u n)
      (net.powerInterference P u n + net.noisePower) (Z u n) := rfl

/-- Pointwise evaluation of `MECNetwork.rateSurrogate`. -/
@[simp, grind =]
lemma rateSurrogate_apply (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (Z : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) :
    net.rateSurrogate P Z u n = Optimization.logSinrSurrogate net.bandwidth
      (net.channelGain u (net.assignedServer u) n * P u n)
      (net.powerInterference P u n + net.noisePower) (Z u n) := rfl

/-- Expressing `MECNetwork.rateSurrogate` in terms of `MECNetwork.rateSurrogateArg`. -/
lemma rateSurrogate_eq_bandwidth_mul_logb (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (Z : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) :
    net.rateSurrogate P Z u n = net.bandwidth * Real.logb 2 (net.rateSurrogateArg P Z u n) := by
  rw [rateSurrogate_apply net P Z u n, Optimization.logSinrSurrogate_def,
    rateSurrogateArg_apply net P Z u n]

/-- Concave total user data-rate surrogate `\hat{R}_u(\mathbf{P}, \mathbf{Z}) =
\sum_{n \in \mathcal{N}} \hat{r}_{u,n}(\mathbf{P}, z_{u,n})`. -/
@[expose]
noncomputable def MECNetwork.totalRateSurrogate (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (Z : Fin U → Fin N → ℝ) (u : Fin U) : ℝ :=
  ∑ n : Fin N, net.rateSurrogate P Z u n

/-- Functional unfolding of `MECNetwork.totalRateSurrogate`. -/
lemma totalRateSurrogate_def (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (Z : Fin U → Fin N → ℝ) :
    net.totalRateSurrogate P Z = fun u ↦ ∑ n : Fin N, net.rateSurrogate P Z u n := rfl

/-- Pointwise evaluation of `MECNetwork.totalRateSurrogate`. -/
@[simp, grind =]
lemma totalRateSurrogate_apply (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (Z : Fin U → Fin N → ℝ) (u : Fin U) :
    net.totalRateSurrogate P Z u = ∑ n : Fin N, net.rateSurrogate P Z u n := rfl

/-- Closed-form optimal SINR auxiliary variable
`z_{u,n}^*(\mathbf{P}) = \sqrt{h_{u,m_u,n} p_{u,n}} / (I_{u,n}(\mathbf{P}) + \sigma^2)`. -/
@[expose]
noncomputable def MECNetwork.rateSurrogateAux (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) : ℝ :=
  Optimization.quadMaxAux
    (net.channelGain u (net.assignedServer u) n * P u n)
    (net.powerInterference P u n + net.noisePower)

/-- Functional unfolding of `MECNetwork.rateSurrogateAux`. -/
lemma rateSurrogateAux_def (net : MECNetwork M N K U) (P : Fin U → Fin N → ℝ) :
    net.rateSurrogateAux P = fun u n ↦ Optimization.quadMaxAux
      (net.channelGain u (net.assignedServer u) n * P u n)
      (net.powerInterference P u n + net.noisePower) := rfl

/-- Pointwise evaluation of `MECNetwork.rateSurrogateAux`. -/
@[simp, grind =]
lemma rateSurrogateAux_apply (net : MECNetwork M N K U)
    (P : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N) :
    net.rateSurrogateAux P u n = Optimization.quadMaxAux
      (net.channelGain u (net.assignedServer u) n * P u n)
      (net.powerInterference P u n + net.noisePower) := rfl

/-- Nonnegativity of `MECNetwork.rateSurrogateAux` for entrywise nonnegative power matrices. -/
theorem rateSurrogateAux_nonneg {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (u : Fin U) (n : Fin N) : 0 ≤ net.rateSurrogateAux P u n := by
  rw [rateSurrogateAux_apply]
  exact Optimization.quadMaxAux_nonneg
    (mul_nonneg (hNet.channelGain_nonneg u (net.assignedServer u) n) (hP u n))
    (add_pos_of_nonneg_of_pos (powerInterference_nonneg hNet hP u n) hNet.noisePower_pos)

/-- Per-subchannel rate minorization: `net.rateSurrogate P Z u n ≤ net.powerSubchannelRate P u n`
whenever `0 ≤ P` and `0 < net.rateSurrogateArg P Z u n`. -/
theorem rateSurrogate_le {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (Z : Fin U → Fin N → ℝ) (u : Fin U) (n : Fin N)
    (hPos : 0 < net.rateSurrogateArg P Z u n) :
    net.rateSurrogate P Z u n ≤ net.powerSubchannelRate P u n := by
  rw [rateSurrogate_apply, powerSubchannelRate_apply]
  have hs : 0 ≤ net.channelGain u (net.assignedServer u) n * P u n :=
    mul_nonneg (hNet.channelGain_nonneg u (net.assignedServer u) n) (hP u n)
  have hd : 0 < net.powerInterference P u n + net.noisePower :=
    add_pos_of_nonneg_of_pos (powerInterference_nonneg hNet hP u n) hNet.noisePower_pos
  have hPos' : 0 < 1 + Optimization.quadMaxSurrogate
      (net.channelGain u (net.assignedServer u) n * P u n)
      (net.powerInterference P u n + net.noisePower) (Z u n) := by
    simpa only [rateSurrogateArg_apply] using hPos
  have hle := Optimization.logSinrSurrogate_le hNet.bandwidth_pos.le hs hd hPos'
  simpa only [mul_comm (net.channelGain u (net.assignedServer u) n) (P u n),
    add_comm (net.powerInterference P u n) net.noisePower] using hle

/-- Total user rate minorization: `net.totalRateSurrogate P Z u ≤ net.powerUserRate P u` whenever
`0 ≤ P` and `0 < net.rateSurrogateArg P Z u n` for all subchannels `n`. -/
theorem totalRateSurrogate_le {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (Z : Fin U → Fin N → ℝ) (u : Fin U)
    (hPos : ∀ n : Fin N, 0 < net.rateSurrogateArg P Z u n) :
    net.totalRateSurrogate P Z u ≤ net.powerUserRate P u := by
  rw [totalRateSurrogate_apply, powerUserRate_apply]
  exact Finset.sum_le_sum fun n _ ↦ rateSurrogate_le hNet hP Z u n (hPos n)

/-- Strict positivity of `net.rateSurrogateArg P (net.rateSurrogateAux P) u n` for entrywise
nonnegative power matrices. -/
theorem one_add_rateSurrogateArg_aux_pos {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (u : Fin U) (n : Fin N) : 0 < net.rateSurrogateArg P (net.rateSurrogateAux P) u n := by
  rw [rateSurrogateArg_apply, rateSurrogateAux_apply]
  exact Optimization.one_add_quadMaxSurrogate_quadMaxAux_pos
    (mul_nonneg (hNet.channelGain_nonneg u (net.assignedServer u) n) (hP u n))
    (add_pos_of_nonneg_of_pos (powerInterference_nonneg hNet hP u n) hNet.noisePower_pos)

/-- Exact recovery of `net.powerSubchannelRate P u n` by `net.rateSurrogate` at
`Z = net.rateSurrogateAux P`. -/
theorem rateSurrogate_rateSurrogateAux {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (u : Fin U) (n : Fin N) :
    net.rateSurrogate P (net.rateSurrogateAux P) u n = net.powerSubchannelRate P u n := by
  rw [rateSurrogate_apply, rateSurrogateAux_apply, powerSubchannelRate_apply]
  have hs : 0 ≤ net.channelGain u (net.assignedServer u) n * P u n :=
    mul_nonneg (hNet.channelGain_nonneg u (net.assignedServer u) n) (hP u n)
  have hd : 0 < net.powerInterference P u n + net.noisePower :=
    add_pos_of_nonneg_of_pos (powerInterference_nonneg hNet hP u n) hNet.noisePower_pos
  rw [Optimization.logSinrSurrogate_quadMaxAux hs hd,
    mul_comm (net.channelGain u (net.assignedServer u) n) (P u n),
    add_comm (net.powerInterference P u n) net.noisePower]

/-- Exact recovery of `net.powerUserRate P u` by `net.totalRateSurrogate` at
`Z = net.rateSurrogateAux P`. -/
theorem totalRateSurrogate_rateSurrogateAux {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n') (u : Fin U) :
    net.totalRateSurrogate P (net.rateSurrogateAux P) u = net.powerUserRate P u := by
  rw [totalRateSurrogate_apply, powerUserRate_apply]
  exact Finset.sum_congr rfl fun n _ ↦ rateSurrogate_rateSurrogateAux hNet hP u n

private lemma convex_nonnegPowerSet (U N : ℕ) :
    Convex ℝ {P : Fin U → Fin N → ℝ | ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n'} := by
  intro P₁ hP₁ P₂ hP₂ a b ha hb _ u' n'
  exact add_nonneg (mul_nonneg ha (hP₁ u' n')) (mul_nonneg hb (hP₂ u' n'))

private lemma concaveOn_finset_sum {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, ConcaveOn ℝ S (f i)) :
    ConcaveOn ℝ S (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using concaveOn_const (0 : ℝ) hS
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    refine (h1.add h2).congr fun x _ ↦ ?_
    simp only [Pi.add_apply, Finset.sum_insert hi]

private lemma convexOn_finset_sum {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, ConvexOn ℝ S (f i)) :
    ConvexOn ℝ S (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using convexOn_const (0 : ℝ) hS
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    refine (h1.add h2).congr fun x _ ↦ ?_
    simp only [Pi.add_apply, Finset.sum_insert hi]

private lemma concaveOn_rateSurrogateArg {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {Z : Fin U → Fin N → ℝ} (hZ : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ Z u' n')
    (u : Fin U) (n : Fin N) :
    ConcaveOn ℝ {P : Fin U → Fin N → ℝ | ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n'}
      (fun P ↦ net.rateSurrogateArg P Z u n) := by
  let C₀ : Set (Fin U → Fin N → ℝ) := {P | ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n'}
  have hC₀ : Convex ℝ C₀ := convex_nonnegPowerSet U N
  have hCoord : ConcaveOn ℝ C₀ (fun P : Fin U → Fin N → ℝ ↦ P u n) :=
    ⟨hC₀, fun _ _ _ _ _ _ _ _ _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, le_refl]⟩
  have hSqrt : ConcaveOn ℝ C₀
      (fun P ↦ Real.sqrt (net.channelGain u (net.assignedServer u) n * P u n)) := by
    have hSub : {P ∈ C₀ | 0 ≤ P u n} = C₀ := by ext P; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h u n⟩⟩
    have hComp := Optimization.concaveOn_sqrt_mul_comp
      (hNet.channelGain_nonneg u (net.assignedServer u) n) hC₀ hCoord
    rwa [hSub] at hComp
  have hSqrtScaled : ConcaveOn ℝ C₀
      (fun P ↦ 2 * Z u n * Real.sqrt (net.channelGain u (net.assignedServer u) n * P u n)) :=
    (hSqrt.smul (mul_nonneg zero_le_two (hZ u n))).congr fun P _ ↦ by
      simp only [smul_eq_mul, mul_assoc]
  have hDen : ConvexOn ℝ C₀ (fun P ↦ net.powerInterference P u n + net.noisePower) := by
    refine ⟨hC₀, fun P₁ _ P₂ _ a b _ _ hab ↦ ?_⟩
    simp only [powerInterference_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hLin :
        ∑ j ∈ Finset.univ.erase (net.assignedServer u), ∑ u' ∈ net.cellUsers j,
          (a * P₁ u' n + b * P₂ u' n) * net.channelGain u' (net.assignedServer u) n +
          net.noisePower =
        a * (∑ j ∈ Finset.univ.erase (net.assignedServer u), ∑ u' ∈ net.cellUsers j,
          P₁ u' n * net.channelGain u' (net.assignedServer u) n + net.noisePower) +
        b * (∑ j ∈ Finset.univ.erase (net.assignedServer u), ∑ u' ∈ net.cellUsers j,
          P₂ u' n * net.channelGain u' (net.assignedServer u) n + net.noisePower) := by
      calc
        ∑ j ∈ Finset.univ.erase (net.assignedServer u), ∑ u' ∈ net.cellUsers j,
            (a * P₁ u' n + b * P₂ u' n) * net.channelGain u' (net.assignedServer u) n +
            net.noisePower
            = ∑ j ∈ Finset.univ.erase (net.assignedServer u), ∑ u' ∈ net.cellUsers j,
                (a * (P₁ u' n * net.channelGain u' (net.assignedServer u) n) +
                  b * (P₂ u' n * net.channelGain u' (net.assignedServer u) n)) +
                (a + b) * net.noisePower := by
              rw [hab, one_mul]; congr 1
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u' _ ↦ ?_
              ring
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    exact le_of_eq hLin
  have hNegTerm : ConcaveOn ℝ C₀
      (fun P ↦ - ((Z u n) ^ 2 * (net.powerInterference P u n + net.noisePower))) :=
    (hDen.smul (sq_nonneg (Z u n))).neg
  refine (((concaveOn_const (1 : ℝ) hC₀).add hSqrtScaled).add hNegTerm).congr fun P _ ↦ ?_
  simp only [Pi.add_apply, rateSurrogateArg_apply, Optimization.quadMaxSurrogate_def,
    sub_eq_add_neg, add_assoc]

/-- Concavity of `P ↦ net.rateSurrogate P Z u n` on
`{P | (∀ u' n', 0 ≤ P u' n') ∧ 0 < net.rateSurrogateArg P Z u n}` for fixed `Z ≥ 0`. -/
theorem concaveOn_rateSurrogate {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {Z : Fin U → Fin N → ℝ} (hZ : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ Z u' n')
    (u : Fin U) (n : Fin N) :
    ConcaveOn ℝ
      {P : Fin U → Fin N → ℝ |
        (∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n') ∧ 0 < net.rateSurrogateArg P Z u n}
      (fun P ↦ net.rateSurrogate P Z u n) := by
  have hLog := Optimization.concaveOn_logb_comp one_lt_two (convex_nonnegPowerSet U N)
    (concaveOn_rateSurrogateArg hNet hZ u n)
  refine (hLog.smul hNet.bandwidth_pos.le).congr fun P _ ↦ ?_
  simp only [smul_eq_mul, rateSurrogate_eq_bandwidth_mul_logb]

/-- Concavity of `P ↦ net.totalRateSurrogate P Z u` on
`{P | (∀ u' n', 0 ≤ P u' n') ∧ ∀ n, 0 < net.rateSurrogateArg P Z u n}` for fixed `Z ≥ 0`. -/
theorem concaveOn_totalRateSurrogate {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {Z : Fin U → Fin N → ℝ} (hZ : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ Z u' n') (u : Fin U) :
    ConcaveOn ℝ
      {P : Fin U → Fin N → ℝ |
        (∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n') ∧
          ∀ n : Fin N, 0 < net.rateSurrogateArg P Z u n}
      (fun P ↦ net.totalRateSurrogate P Z u) := by
  let D : Set (Fin U → Fin N → ℝ) :=
    {P | (∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n') ∧
      ∀ n : Fin N, 0 < net.rateSurrogateArg P Z u n}
  have hD : Convex ℝ D := by
    intro P₁ hP₁ P₂ hP₂ a b ha hb hab
    refine ⟨convex_nonnegPowerSet U N hP₁.1 hP₂.1 ha hb hab, fun n ↦ ?_⟩
    exact ((concaveOn_rateSurrogate hNet hZ u n).1 ⟨hP₁.1, hP₁.2 n⟩ ⟨hP₂.1, hP₂.2 n⟩
      ha hb hab).2
  have hSum := concaveOn_finset_sum hD Finset.univ (fun n P ↦ net.rateSurrogate P Z u n)
    (fun n _ ↦ (concaveOn_rateSurrogate hNet hZ u n).subset (fun P hP ↦ ⟨hP.1, hP.2 n⟩) hD)
  exact hSum.congr fun P _ ↦ (totalRateSurrogate_apply net P Z u).symm

/-- Convexity of `P ↦ 1 / (net.totalRateSurrogate P Z u) ^ 2` on
`{P | (∀ u' n', 0 ≤ P u' n') ∧ (∀ n, 0 < net.rateSurrogateArg P Z u n) ∧
0 < net.totalRateSurrogate P Z u}` for fixed `Z ≥ 0`. -/
theorem convexOn_inv_sq_totalRateSurrogate {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {Z : Fin U → Fin N → ℝ} (hZ : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ Z u' n') (u : Fin U) :
    ConvexOn ℝ
      {P : Fin U → Fin N → ℝ |
        (∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n') ∧
          (∀ n : Fin N, 0 < net.rateSurrogateArg P Z u n) ∧
          0 < net.totalRateSurrogate P Z u}
      (fun P ↦ 1 / (net.totalRateSurrogate P Z u) ^ 2) := by
  have hConc := concaveOn_totalRateSurrogate hNet hZ u
  have hConv := Optimization.convexOn_inv_sq_comp hConc.1 hConc
  have hSetEq :
      {P ∈ {P : Fin U → Fin N → ℝ |
        (∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n') ∧
          ∀ n : Fin N, 0 < net.rateSurrogateArg P Z u n} |
        0 < net.totalRateSurrogate P Z u} =
      {P : Fin U → Fin N → ℝ |
        (∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n') ∧
          (∀ n : Fin N, 0 < net.rateSurrogateArg P Z u n) ∧
          0 < net.totalRateSurrogate P Z u} := by
    ext P
    simp only [Set.mem_ofPred_eq, and_assoc]
  rwa [hSetEq] at hConv

end RateConvexification

/-! ### Full two-stage delay surrogate and joint convexity in `(P, F)` -/

section TwoStageDelaySurrogate

variable {M N K U : ℕ}

/-- Full two-stage convex upper-bound surrogate for `MECNetwork.powerWeightedDelay` combining the
Shen–Yu communication-delay quadratic transform (`t`) and the concave logarithmic SINR rate
surrogate (`Z`). -/
@[expose]
noncomputable def MECNetwork.delaySurrogate (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) (t : Fin U → ℝ) (Z : Fin U → Fin N → ℝ)
    (P : Fin U → Fin N → ℝ) (F : Fin U → Fin M → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ u ∈ net.sliceUsers k,
    net.sliceWeight k *
      (net.offloadedBits y u *
          Optimization.quadMinSurrogate 1 (net.totalRateSurrogate P Z u) (t u) +
        net.handoffDelaySum y u + net.offloadCompDelay F y u - net.delayThreshold k)

/-- Definitional unfolding of `MECNetwork.delaySurrogate`. -/
lemma delaySurrogate_def (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) (t : Fin U → ℝ) (Z : Fin U → Fin N → ℝ)
    (P : Fin U → Fin N → ℝ) (F : Fin U → Fin M → ℝ) :
    net.delaySurrogate y t Z P F = ∑ k : Fin K, ∑ u ∈ net.sliceUsers k,
      net.sliceWeight k *
        (net.offloadedBits y u *
            Optimization.quadMinSurrogate 1 (net.totalRateSurrogate P Z u) (t u) +
          net.handoffDelaySum y u + net.offloadCompDelay F y u - net.delayThreshold k) := rfl

private lemma quadMinSurrogate_one_antitone {t r₁ r₂ : ℝ}
    (ht : 0 < t) (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    Optimization.quadMinSurrogate 1 r₂ t ≤ Optimization.quadMinSurrogate 1 r₁ t := by
  rw [Optimization.quadMinSurrogate_def, Optimization.quadMinSurrogate_def]
  have hsq : r₁ ^ 2 ≤ r₂ ^ 2 := sq_le_sq' (by linarith) hle
  have hden_pos : 0 < 4 * t * r₁ ^ 2 := by positivity
  have hden_le : 4 * t * r₁ ^ 2 ≤ 4 * t * r₂ ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
  linarith [one_div_le_one_div_of_le hden_pos hden_le]

/-- Stage-two majorization: `MECNetwork.p2QuadSurrogate` is bounded above by
`MECNetwork.delaySurrogate` on the positive-surrogate-rate domain. -/
theorem p2QuadSurrogate_le_delaySurrogate {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (F : Fin U → Fin M → ℝ) {t : Fin U → ℝ} (ht : ∀ u : Fin U, 0 < t u)
    (Z : Fin U → Fin N → ℝ)
    (hArg : ∀ u : Fin U, ∀ n : Fin N, 0 < net.rateSurrogateArg P Z u n)
    (hSurr : ∀ u : Fin U, 0 < net.totalRateSurrogate P Z u) :
    net.p2QuadSurrogate y P F t ≤ net.delaySurrogate y t Z P F := by
  rw [p2QuadSurrogate_def, delaySurrogate_def]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hNet.sliceWeight_pos k).le
  have hBits : 0 ≤ net.offloadedBits y u := offloadedBits_nonneg_of_nonneg hNet hy u
  have hRateLe : net.totalRateSurrogate P Z u ≤ net.powerUserRate P u :=
    totalRateSurrogate_le hNet hP Z u (hArg u)
  have hQuad :
      net.offloadedBits y u * Optimization.quadMinSurrogate 1 (net.powerUserRate P u) (t u) ≤
      net.offloadedBits y u *
        Optimization.quadMinSurrogate 1 (net.totalRateSurrogate P Z u) (t u) :=
    mul_le_mul_of_nonneg_left (quadMinSurrogate_one_antitone (ht u) (hSurr u) hRateLe) hBits
  linarith

/-- End-to-end majorization: `MECNetwork.powerWeightedDelay` is bounded above by
`MECNetwork.delaySurrogate`. -/
theorem powerWeightedDelay_le_delaySurrogate {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (F : Fin U → Fin M → ℝ) {t : Fin U → ℝ} (ht : ∀ u : Fin U, 0 < t u)
    (Z : Fin U → Fin N → ℝ)
    (hArg : ∀ u : Fin U, ∀ n : Fin N, 0 < net.rateSurrogateArg P Z u n)
    (hSurr : ∀ u : Fin U, 0 < net.totalRateSurrogate P Z u) :
    net.powerWeightedDelay y P F ≤ net.delaySurrogate y t Z P F := by
  have hRatePos : ∀ u : Fin U, 0 < net.offloadedBits y u → 0 < net.powerUserRate P u :=
    fun u _ ↦ (hSurr u).trans_le (totalRateSurrogate_le hNet hP Z u (hArg u))
  exact (powerWeightedDelay_le_p2QuadSurrogate hNet hy P F ht hRatePos).trans
    (p2QuadSurrogate_le_delaySurrogate hNet hy hP F ht Z hArg hSurr)

/-- Exact tangency of `MECNetwork.delaySurrogate` to `MECNetwork.powerWeightedDelay` at
`(t, Z) = (net.p2QuadAux P, net.rateSurrogateAux P)`. -/
theorem delaySurrogate_aux_eq {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    (y : OffloadingPlan M U)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (F : Fin U → Fin M → ℝ) (hRate : ∀ u : Fin U, 0 < net.powerUserRate P u) :
    net.delaySurrogate y (net.p2QuadAux P) (net.rateSurrogateAux P) P F =
      net.powerWeightedDelay y P F := by
  rw [delaySurrogate_def net y, powerWeightedDelay_def net y]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [totalRateSurrogate_rateSurrogateAux hNet hP u, p2QuadAux_apply,
    Optimization.quadMinSurrogate_quadMinAux zero_lt_one (hRate u), mul_one_div]

/-- Active-offloading stage-two majorization: `MECNetwork.p2QuadSurrogate` is bounded above by
`MECNetwork.delaySurrogate` when every user with positive edge offloading
(`0 < ∑ j, y.edgeFrac u j`) has positive surrogate arguments and positive total surrogate rate. -/
theorem p2QuadSurrogate_le_delaySurrogate_of_active {net : MECNetwork M N K U}
    (hNet : net.IsWellFormed) {y : OffloadingPlan M U}
    (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (F : Fin U → Fin M → ℝ) {t : Fin U → ℝ} (ht : ∀ u : Fin U, 0 < t u)
    (Z : Fin U → Fin N → ℝ)
    (hArg : ∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j →
      ∀ n : Fin N, 0 < net.rateSurrogateArg P Z u n)
    (hSurr : ∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j →
      0 < net.totalRateSurrogate P Z u) :
    net.p2QuadSurrogate y P F t ≤ net.delaySurrogate y t Z P F := by
  rw [p2QuadSurrogate_def, delaySurrogate_def]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hNet.sliceWeight_pos k).le
  have hSumNn : 0 ≤ ∑ j : Fin M, y.edgeFrac u j := Finset.sum_nonneg fun j _ ↦ hy u j
  rcases hSumNn.eq_or_lt with hZero | hPos
  · have hBitsZero : net.offloadedBits y u = 0 := by
      rw [offloadedBits_apply, ← hZero, zero_mul]
    rw [hBitsZero, zero_mul, zero_mul]
  · have hBits : 0 ≤ net.offloadedBits y u := offloadedBits_nonneg_of_nonneg hNet hy u
    have hRateLe : net.totalRateSurrogate P Z u ≤ net.powerUserRate P u :=
      totalRateSurrogate_le hNet hP Z u (hArg u hPos)
    have hQuad :
        net.offloadedBits y u * Optimization.quadMinSurrogate 1 (net.powerUserRate P u) (t u) ≤
        net.offloadedBits y u *
          Optimization.quadMinSurrogate 1 (net.totalRateSurrogate P Z u) (t u) :=
      mul_le_mul_of_nonneg_left
        (quadMinSurrogate_one_antitone (ht u) (hSurr u hPos) hRateLe) hBits
    linarith

/-- Active-offloading end-to-end majorization: `MECNetwork.powerWeightedDelay` is bounded above by
`MECNetwork.delaySurrogate` under active-offloading surrogate positivity. -/
theorem powerWeightedDelay_le_delaySurrogate_of_active {net : MECNetwork M N K U}
    (hNet : net.IsWellFormed) {y : OffloadingPlan M U}
    (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (F : Fin U → Fin M → ℝ) {t : Fin U → ℝ} (ht : ∀ u : Fin U, 0 < t u)
    (Z : Fin U → Fin N → ℝ)
    (hArg : ∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j →
      ∀ n : Fin N, 0 < net.rateSurrogateArg P Z u n)
    (hSurr : ∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j →
      0 < net.totalRateSurrogate P Z u) :
    net.powerWeightedDelay y P F ≤ net.delaySurrogate y t Z P F := by
  have hRatePos : ∀ u : Fin U, 0 < net.offloadedBits y u → 0 < net.powerUserRate P u := by
    intro u hBits
    rw [offloadedBits_apply] at hBits
    have hSumPos : 0 < ∑ j : Fin M, y.edgeFrac u j :=
      pos_of_mul_pos_left hBits (hNet.taskSize_pos u).le
    exact (hSurr u hSumPos).trans_le (totalRateSurrogate_le hNet hP Z u (hArg u hSumPos))
  exact (powerWeightedDelay_le_p2QuadSurrogate hNet hy P F ht hRatePos).trans
    (p2QuadSurrogate_le_delaySurrogate_of_active hNet hy hP F ht Z hArg hSurr)

/-- Active-offloading exact tangency of `MECNetwork.delaySurrogate` to
`MECNetwork.powerWeightedDelay` when `t u = net.p2QuadAux P u` on active offloading users and
`Z = net.rateSurrogateAux P`. -/
theorem delaySurrogate_aux_eq_of_active {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    {P : Fin U → Fin N → ℝ} (hP : ∀ u' : Fin U, ∀ n' : Fin N, 0 ≤ P u' n')
    (F : Fin U → Fin M → ℝ) (t : Fin U → ℝ)
    (hRate : ∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j → 0 < net.powerUserRate P u)
    (ht : ∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j → t u = net.p2QuadAux P u) :
    net.delaySurrogate y t (net.rateSurrogateAux P) P F = net.powerWeightedDelay y P F := by
  rw [delaySurrogate_def, powerWeightedDelay_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  have hSumNn : 0 ≤ ∑ j : Fin M, y.edgeFrac u j := Finset.sum_nonneg fun j _ ↦ hy u j
  rcases hSumNn.eq_or_lt with hZero | hPos
  · have hBitsZero : net.offloadedBits y u = 0 := by
      rw [offloadedBits_apply, ← hZero, zero_mul]
    rw [hBitsZero, zero_mul, zero_div]
  · rw [totalRateSurrogate_rateSurrogateAux hNet hP u, ht u hPos, p2QuadAux_apply,
      Optimization.quadMinSurrogate_quadMinAux zero_lt_one (hRate u hPos), mul_one_div]

/-- Combined two-stage global minimization equivalence unifying Lemma 1 and Lemma 2: on the active
domain `C_act = {pf ∈ C | (∀ u n, 0 ≤ pf.1 u n) ∧
(∀ u, 0 < ∑ j, y.edgeFrac u j → 0 < powerUserRate pf.1 u) ∧
∀ u j, 0 < y.edgeFrac u j → 0 < pf.2 u j}`, `pfStar ∈ C_act` minimizes
`MECNetwork.powerWeightedDelay y` over `C_act` if and only if there exist auxiliary variables
`(tStar, ZStar)` in the positive-surrogate domain minimizing `MECNetwork.delaySurrogate y`. -/
theorem isMinOn_powerWeightedDelay_iff_exists_isMinOn_delaySurrogate
    {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    (C : Set ((Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ)))
    (pfStar : (Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ))
    (hpfStar : pfStar ∈ C ∧ (∀ u n, 0 ≤ pfStar.1 u n) ∧
      (∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j → 0 < net.powerUserRate pfStar.1 u) ∧
      ∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < pfStar.2 u j) :
    IsMinOn (fun pf ↦ net.powerWeightedDelay y pf.1 pf.2)
        {pf ∈ C | (∀ u n, 0 ≤ pf.1 u n) ∧
          (∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j → 0 < net.powerUserRate pf.1 u) ∧
          ∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < pf.2 u j} pfStar ↔
      ∃ (tStar : Fin U → ℝ) (ZStar : Fin U → Fin N → ℝ),
        (∀ u, 0 < tStar u) ∧
        (∀ u, 0 < ∑ j : Fin M, y.edgeFrac u j →
          (∀ n, 0 < net.rateSurrogateArg pfStar.1 ZStar u n) ∧
          0 < net.totalRateSurrogate pfStar.1 ZStar u) ∧
        IsMinOn
          (fun q : ((Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ)) ×
              (Fin U → ℝ) × (Fin U → Fin N → ℝ) ↦
            net.delaySurrogate y q.2.1 q.2.2 q.1.1 q.1.2)
          {q | q.1 ∈ C ∧ (∀ u n, 0 ≤ q.1.1 u n) ∧
            (∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j → 0 < net.powerUserRate q.1.1 u) ∧
            (∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < q.1.2 u j) ∧
            (∀ u, 0 < q.2.1 u) ∧
            (∀ u, 0 < ∑ j : Fin M, y.edgeFrac u j →
              (∀ n, 0 < net.rateSurrogateArg q.1.1 q.2.2 u n) ∧
              0 < net.totalRateSurrogate q.1.1 q.2.2 u)}
          (pfStar, tStar, ZStar) := by
  classical
  let tChoice : (Fin U → Fin N → ℝ) → Fin U → ℝ := fun P u ↦
    if 0 < net.powerUserRate P u then net.p2QuadAux P u else 1
  have htChoice_pos : ∀ P u, 0 < tChoice P u := fun P u ↦ by
    dsimp only [tChoice]
    split_ifs with hR
    · exact p2QuadAux_pos net hR
    · exact zero_lt_one
  have htChoice_active : ∀ (P : Fin U → Fin N → ℝ),
      (∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j → 0 < net.powerUserRate P u) →
      ∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j → tChoice P u = net.p2QuadAux P u := by
    intro P hR u hu
    simp only [tChoice, hR u hu, ↓reduceIte]
  constructor
  · intro hMin
    have hArgStar : ∀ u, 0 < ∑ j : Fin M, y.edgeFrac u j →
        (∀ n, 0 < net.rateSurrogateArg pfStar.1 (net.rateSurrogateAux pfStar.1) u n) ∧
        0 < net.totalRateSurrogate pfStar.1 (net.rateSurrogateAux pfStar.1) u := by
      intro u hu
      refine ⟨fun n ↦ one_add_rateSurrogateArg_aux_pos hNet hpfStar.2.1 u n, ?_⟩
      rw [totalRateSurrogate_rateSurrogateAux hNet hpfStar.2.1 u]
      exact hpfStar.2.2.1 u hu
    refine ⟨tChoice pfStar.1, net.rateSurrogateAux pfStar.1, htChoice_pos pfStar.1, hArgStar, ?_⟩
    rintro ⟨pf, t, Z⟩ ⟨hpfC, hP, hR, hF, ht, hSurrDom⟩
    change net.delaySurrogate y (tChoice pfStar.1) (net.rateSurrogateAux pfStar.1)
        pfStar.1 pfStar.2 ≤ net.delaySurrogate y t Z pf.1 pf.2
    rw [delaySurrogate_aux_eq_of_active hNet hy hpfStar.2.1 pfStar.2 (tChoice pfStar.1)
      hpfStar.2.2.1 (htChoice_active pfStar.1 hpfStar.2.2.1)]
    exact (hMin ⟨hpfC, hP, hR, hF⟩).trans
      (powerWeightedDelay_le_delaySurrogate_of_active hNet hy hP pf.2 ht Z
        (fun u hu ↦ (hSurrDom u hu).1) (fun u hu ↦ (hSurrDom u hu).2))
  · rintro ⟨tStar, ZStar, htStar, hSurrStar, hMin⟩ pf ⟨hpfC, hP, hR, hF⟩
    have hLow : net.powerWeightedDelay y pfStar.1 pfStar.2 ≤
        net.delaySurrogate y tStar ZStar pfStar.1 pfStar.2 :=
      powerWeightedDelay_le_delaySurrogate_of_active hNet hy hpfStar.2.1 pfStar.2 htStar ZStar
        (fun u hu ↦ (hSurrStar u hu).1) (fun u hu ↦ (hSurrStar u hu).2)
    have hSurrDom : ∀ u, 0 < ∑ j : Fin M, y.edgeFrac u j →
        (∀ n, 0 < net.rateSurrogateArg pf.1 (net.rateSurrogateAux pf.1) u n) ∧
        0 < net.totalRateSurrogate pf.1 (net.rateSurrogateAux pf.1) u := by
      intro u hu
      refine ⟨fun n ↦ one_add_rateSurrogateArg_aux_pos hNet hP u n, ?_⟩
      rw [totalRateSurrogate_rateSurrogateAux hNet hP u]
      exact hR u hu
    have hMem : (pf, tChoice pf.1, net.rateSurrogateAux pf.1) ∈
        {q : ((Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ)) ×
            (Fin U → ℝ) × (Fin U → Fin N → ℝ) |
          q.1 ∈ C ∧ (∀ u n, 0 ≤ q.1.1 u n) ∧
          (∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j → 0 < net.powerUserRate q.1.1 u) ∧
          (∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < q.1.2 u j) ∧
          (∀ u, 0 < q.2.1 u) ∧
          (∀ u, 0 < ∑ j : Fin M, y.edgeFrac u j →
            (∀ n, 0 < net.rateSurrogateArg q.1.1 q.2.2 u n) ∧
            0 < net.totalRateSurrogate q.1.1 q.2.2 u)} :=
      ⟨hpfC, hP, hR, hF, htChoice_pos pf.1, hSurrDom⟩
    have hMid := hMin hMem
    change net.delaySurrogate y tStar ZStar pfStar.1 pfStar.2 ≤
      net.delaySurrogate y (tChoice pf.1) (net.rateSurrogateAux pf.1) pf.1 pf.2 at hMid
    rw [delaySurrogate_aux_eq_of_active hNet hy hP pf.2 (tChoice pf.1) hR
      (htChoice_active pf.1 hR)] at hMid
    exact hLow.trans hMid

private def cpuCoordProj (U M : ℕ) (u : Fin U) (j : Fin M) :
    ((Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ)) →ₗ[ℝ] ℝ where
  toFun pf := pf.2 u j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma convex_posCombo {a b x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    0 < a * x + b * y := by
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab; subst hab; simpa using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)

/-- Joint convexity of `pf ↦ net.delaySurrogate y t Z pf.1 pf.2` with respect to
`pf = (P, F)` on the active offloading domain where `P ≥ 0`, `F ≥ 0`, `0 < F u j` whenever
`0 < y.edgeFrac u j`, and `0 < net.rateSurrogateArg P Z u n`, `0 < net.totalRateSurrogate P Z u`
whenever `0 < ∑ j, y.edgeFrac u j`, for fixed `y ≥ 0`, `t > 0`, and `Z ≥ 0`. -/
theorem convexOn_delaySurrogate_power_compute {net : MECNetwork M N K U} (hNet : net.IsWellFormed)
    {y : OffloadingPlan M U} (hy : ∀ u : Fin U, ∀ j : Fin M, 0 ≤ y.edgeFrac u j)
    {t : Fin U → ℝ} (ht : ∀ u : Fin U, 0 < t u)
    {Z : Fin U → Fin N → ℝ} (hZ : ∀ u : Fin U, ∀ n : Fin N, 0 ≤ Z u n) :
    ConvexOn ℝ
      {pf : (Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ) |
        (∀ u : Fin U, ∀ n : Fin N, 0 ≤ pf.1 u n) ∧
          (∀ u : Fin U, ∀ j : Fin M, 0 ≤ pf.2 u j) ∧
          (∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < pf.2 u j) ∧
          (∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j →
            (∀ n : Fin N, 0 < net.rateSurrogateArg pf.1 Z u n) ∧
            0 < net.totalRateSurrogate pf.1 Z u)}
      (fun pf ↦ net.delaySurrogate y t Z pf.1 pf.2) := by
  let S : Set ((Fin U → Fin N → ℝ) × (Fin U → Fin M → ℝ)) :=
    {pf | (∀ u : Fin U, ∀ n : Fin N, 0 ≤ pf.1 u n) ∧
      (∀ u : Fin U, ∀ j : Fin M, 0 ≤ pf.2 u j) ∧
      (∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < pf.2 u j) ∧
      (∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j →
        (∀ n : Fin N, 0 < net.rateSurrogateArg pf.1 Z u n) ∧
        0 < net.totalRateSurrogate pf.1 Z u)}
  have hS : Convex ℝ S := by
    intro pf₁ h₁ pf₂ h₂ a b ha hb hab
    refine ⟨convex_nonnegPowerSet U N h₁.1 h₂.1 ha hb hab, fun u j ↦ ?_,
      fun u j hyj ↦ ?_, fun u hu ↦ ⟨fun n ↦ ?_, ?_⟩⟩
    · simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (h₁.2.1 u j)) (mul_nonneg hb (h₂.2.1 u j))
    · simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact convex_posCombo (h₁.2.2.1 u j hyj) (h₂.2.2.1 u j hyj) ha hb hab
    · exact ((concaveOn_rateSurrogate hNet hZ u n).1 ⟨h₁.1, (h₁.2.2.2 u hu).1 n⟩
        ⟨h₂.1, (h₂.2.2.2 u hu).1 n⟩ ha hb hab).2
    · have hConc := (concaveOn_totalRateSurrogate hNet hZ u).2
        ⟨h₁.1, (h₁.2.2.2 u hu).1⟩ ⟨h₂.1, (h₂.2.2.2 u hu).1⟩ ha hb hab
      exact (convex_posCombo (h₁.2.2.2 u hu).2 (h₂.2.2.2 u hu).2 ha hb hab).trans_le hConc
  have hComm : ∀ u : Fin U, ConvexOn ℝ S
      (fun pf ↦ net.offloadedBits y u *
        Optimization.quadMinSurrogate 1 (net.totalRateSurrogate pf.1 Z u) (t u)) := by
    intro u
    have hSumNn : 0 ≤ ∑ j : Fin M, y.edgeFrac u j := Finset.sum_nonneg fun j _ ↦ hy u j
    rcases hSumNn.eq_or_lt with hZero | hPos
    · have hBitsZero : net.offloadedBits y u = 0 := by
        rw [offloadedBits_apply, ← hZero, zero_mul]
      refine (convexOn_const 0 hS).congr fun pf _ ↦ ?_
      rw [hBitsZero, zero_mul]
    · have hInvSq : ConvexOn ℝ S (fun pf ↦ 1 / (net.totalRateSurrogate pf.1 Z u) ^ 2) :=
        ((convexOn_inv_sq_totalRateSurrogate hNet hZ u).comp_linearMap
          (LinearMap.fst ℝ (Fin U → Fin N → ℝ) (Fin U → Fin M → ℝ))).subset
          (fun pf hpf ↦ ⟨hpf.1, (hpf.2.2.2 u hPos).1, (hpf.2.2.2 u hPos).2⟩) hS
      have hCoeff : 0 ≤ net.offloadedBits y u / (4 * t u) :=
        div_nonneg (offloadedBits_nonneg_of_nonneg hNet hy u) (by positivity [ht u])
      refine ((convexOn_const (net.offloadedBits y u * t u) hS).add (hInvSq.smul hCoeff)).congr
        fun pf _ ↦ ?_
      simp only [Pi.add_apply, Optimization.quadMinSurrogate_def, smul_eq_mul]
      ring
  have hComp : ∀ u : Fin U, ConvexOn ℝ S (fun pf ↦ net.offloadCompDelay pf.2 y u) := by
    intro u
    have hTerm : ∀ j ∈ (Finset.univ : Finset (Fin M)), ConvexOn ℝ S
        (fun pf ↦ y.edgeFrac u j * net.taskSize u * net.cpuPerBit u / pf.2 u j) := by
      intro j _
      rcases (hy u j).eq_or_lt with hZero | hPos
      · refine (convexOn_const 0 hS).congr fun pf _ ↦ ?_
        rw [← hZero, zero_mul, zero_mul, zero_div]
      · have hNum : 0 ≤ y.edgeFrac u j * net.taskSize u * net.cpuPerBit u :=
          mul_nonneg (mul_nonneg (hy u j) (hNet.taskSize_pos u).le) (hNet.cpuPerBit_pos u).le
        exact ((Optimization.convexOn_Ioi_const_div hNum).comp_linearMap
          (cpuCoordProj U M u j)).subset (fun pf hpf ↦ hpf.2.2.1 u j hPos) hS
    exact (convexOn_finset_sum hS Finset.univ _ hTerm).congr fun pf _ ↦
      (offloadCompDelay_apply net pf.2 y u).symm
  have hUser : ∀ (k : Fin K) (u : Fin U), ConvexOn ℝ S
      (fun pf ↦ net.sliceWeight k *
        (net.offloadedBits y u *
            Optimization.quadMinSurrogate 1 (net.totalRateSurrogate pf.1 Z u) (t u) +
          net.handoffDelaySum y u + net.offloadCompDelay pf.2 y u - net.delayThreshold k)) := by
    intro k u
    have hInner := (((hComm u).add (convexOn_const (net.handoffDelaySum y u) hS)).add
      (hComp u)).add_const (- net.delayThreshold k)
    refine (hInner.smul (hNet.sliceWeight_pos k).le).congr fun pf _ ↦ ?_
    simp only [Pi.add_apply, smul_eq_mul, sub_eq_add_neg]
  have hSlice : ∀ k ∈ (Finset.univ : Finset (Fin K)), ConvexOn ℝ S
      (fun pf ↦ ∑ u ∈ net.sliceUsers k, net.sliceWeight k *
        (net.offloadedBits y u *
            Optimization.quadMinSurrogate 1 (net.totalRateSurrogate pf.1 Z u) (t u) +
          net.handoffDelaySum y u + net.offloadCompDelay pf.2 y u - net.delayThreshold k)) :=
    fun k _ ↦ convexOn_finset_sum hS (net.sliceUsers k) _ (fun u _ ↦ hUser k u)
  exact (convexOn_finset_sum hS Finset.univ _ hSlice).congr fun pf _ ↦
    (delaySurrogate_def net y t Z pf.1 pf.2).symm

end TwoStageDelaySurrogate

/-! ### Non-vacuity witness on a 2-cell interfering MEC network -/

section Witness

/-- Concrete 2-cell, 2-subchannel, 2-slice, 2-user witness with nonzero cross-cell interference
showing that well-formedness, offloading feasibility, positive rates, positive surrogate arguments,
positive CPU allocations, exact surrogate tangency, and strict majorization gap off the auxiliary
optimum are simultaneously inhabited. -/
theorem exists_convexification_surrogate_witness :
    ∃ (net : MECNetwork 2 2 2 2) (y : OffloadingPlan 2 2)
      (P : Fin 2 → Fin 2 → ℝ) (F : Fin 2 → Fin 2 → ℝ)
      (t' : Fin 2 → ℝ) (Z' : Fin 2 → Fin 2 → ℝ),
      net.IsWellFormed ∧
      net.IsOffloadingFeasible y ∧
      (∀ u n, 0 ≤ P u n) ∧
      (∀ u j, 0 < F u j) ∧
      (∀ u, 0 < net.powerUserRate P u) ∧
      (∀ u, 0 < t' u) ∧
      (∀ u n, 0 ≤ Z' u n) ∧
      (∀ u n, 0 < net.rateSurrogateArg P Z' u n) ∧
      (∀ u, 0 < net.totalRateSurrogate P Z' u) ∧
      net.delaySurrogate y (net.p2QuadAux P) (net.rateSurrogateAux P) P F =
        net.powerWeightedDelay y P F ∧
      net.powerWeightedDelay y P F < net.delaySurrogate y t' Z' P F := by
  let net : MECNetwork 2 2 2 2 := ⟨1, 1, fun u ↦ u, fun u ↦ u, fun _ _ _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 2, fun m j ↦ if m = j then 0 else 1, fun _ ↦ 2,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
  let y : OffloadingPlan 2 2 := ⟨fun _ ↦ 1 / 2, fun u j ↦ if u = j then 1 / 2 else 0⟩
  let P : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let F : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let t' : Fin 2 → ℝ := fun _ ↦ 1
  let Z' : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  have hNet : net.IsWellFormed := by
    refine ⟨by norm_num, by norm_num, fun _ _ _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun m j ↦ ?_, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num⟩
    dsimp only [net]; split_ifs <;> norm_num
  have hCell : ∀ j : Fin 2, net.cellUsers j = {j} := fun j ↦ by
    ext u'; simp [mem_cellUsers_iff, net, eq_comm]
  have hy : net.IsOffloadingFeasible y := ⟨fun u ↦ by fin_cases u <;> simp [net, y] <;> norm_num,
    fun j ↦ by fin_cases j <;> simp [net, y] <;> norm_num,
    fun u ↦ by fin_cases u <;> simp [y] <;> norm_num, fun _ ↦ by simp [y]; norm_num,
    fun u j ↦ by fin_cases u <;> fin_cases j <;> simp [y] <;> norm_num⟩
  have hP : ∀ u n : Fin 2, 0 ≤ P u n := fun _ _ ↦ by norm_num [P]
  have hF : ∀ u j : Fin 2, 0 < F u j := fun _ _ ↦ by norm_num [F]
  have hRate : ∀ u : Fin 2, 0 < net.powerUserRate P u := fun u ↦
    powerUserRate_pos_of_subchannelRate_pos hNet hP
      (powerSubchannelRate_pos_of_pos hNet hP (n := 0) (by norm_num [P]) (by norm_num [net]))
  have ht' : ∀ u : Fin 2, 0 < t' u := fun _ ↦ by norm_num [t']
  have hZ' : ∀ u n : Fin 2, 0 ≤ Z' u n := fun _ _ ↦ by norm_num [Z']
  have hInt : ∀ u n : Fin 2, net.powerInterference P u n = 1 := fun u n ↦ by
    rw [powerInterference_apply, Finset.sum_erase_eq_sub (Finset.mem_univ (net.assignedServer u))]
    simp [hCell, net, P]
    norm_num
  have hArgVal : ∀ u n : Fin 2, net.rateSurrogateArg P Z' u n = 3 / 2 := fun u n ↦ by
    rw [rateSurrogateArg_apply, Optimization.quadMaxSurrogate_def, hInt u n]
    simp only [net, P, Z', one_mul, Real.sqrt_one]
    norm_num
  have hArg : ∀ u n : Fin 2, 0 < net.rateSurrogateArg P Z' u n := fun u n ↦ by
    rw [hArgVal u n]; norm_num
  have hTotSurr : ∀ u : Fin 2, 0 < net.totalRateSurrogate P Z' u := fun u ↦ by
    rw [totalRateSurrogate_apply]
    refine Finset.sum_pos (fun n _ ↦ ?_) Finset.univ_nonempty
    rw [rateSurrogate_eq_bandwidth_mul_logb, hArgVal u n]
    exact mul_pos hNet.bandwidth_pos (Real.logb_pos one_lt_two (by norm_num))
  have hTang : net.delaySurrogate y (net.p2QuadAux P) (net.rateSurrogateAux P) P F =
      net.powerWeightedDelay y P F := delaySurrogate_aux_eq hNet y hP F hRate
  have hGap : net.powerWeightedDelay y P F < net.delaySurrogate y t' Z' P F := by
    have h1 : net.powerWeightedDelay y P F < net.p2QuadSurrogate y P F t' := by
      rw [powerWeightedDelay_def, p2QuadSurrogate_def]
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ ?_
      refine Finset.sum_lt_sum_of_nonempty ⟨k, by simp [net]⟩ fun u _ ↦ ?_
      refine mul_lt_mul_of_pos_left ?_ (hNet.sliceWeight_pos k)
      have hBitsPos : 0 < net.offloadedBits y u := by
        fin_cases u <;> simp [net, y]
      have hSubRateVal : ∀ n : Fin 2, net.powerSubchannelRate P u n = Real.logb 2 (3 / 2) :=
        fun n ↦ by
          rw [powerSubchannelRate_apply, hInt u n]
          simp only [net, P, one_mul]; norm_num
      have hUserRateVal : net.powerUserRate P u = 2 * Real.logb 2 (3 / 2) := by
        rw [powerUserRate_apply, Fin.sum_univ_two, hSubRateVal 0, hSubRateVal 1]; ring
      have hGt : 1 < 4 * Real.logb 2 (3 / 2) := by
        have hpow : (2 : ℝ) < (3 / 2 : ℝ) ^ (4 : ℕ) := by norm_num
        have hlog : Real.logb 2 2 < Real.logb 2 ((3 / 2 : ℝ) ^ (4 : ℕ)) :=
          Real.logb_lt_logb one_lt_two (by norm_num) hpow
        rw [Real.logb_self_eq_one one_lt_two, Real.logb_pow] at hlog
        simpa using hlog
      have hNe : t' u ≠ Optimization.quadMinAux 1 (net.powerUserRate P u) := by
        rw [Optimization.quadMinAux_def, hUserRateVal]
        intro hEq
        have ht1 : t' u = 1 := rfl
        rw [ht1] at hEq
        have hpos : 0 < 4 * Real.logb 2 (3 / 2) := by linarith
        have hEq' : (1 : ℝ) = 1 / (4 * Real.logb 2 (3 / 2)) := by
          calc
            (1 : ℝ) = 1 / (2 * 1 * (2 * Real.logb 2 (3 / 2))) := hEq
            _ = 1 / (4 * Real.logb 2 (3 / 2)) := by ring_nf
        have hMul : 4 * Real.logb 2 (3 / 2) = 1 := by
          have := (eq_div_iff hpos.ne').mp hEq'
          linarith
        linarith
      have hDivLt := Optimization.div_lt_quadMinSurrogate zero_lt_one (hRate u) (ht' u) hNe
      rw [one_div] at hDivLt
      have hMulLt := mul_lt_mul_of_pos_left hDivLt hBitsPos
      rw [← div_eq_mul_inv] at hMulLt
      linarith
    exact h1.trans_le
      (p2QuadSurrogate_le_delaySurrogate hNet hy.edgeFrac_nonneg hP F ht' Z' hArg hTotSurr)
  exact ⟨net, y, P, F, t', Z', hNet, hy, hP, hF, hRate, ht', hZ', hArg, hTotSurr, hTang, hGap⟩

/-- Concrete 2-cell witness where user `1` performs pure local execution (`y.edgeFrac 1 j = 0`),
has zero uplink rate (`net.powerUserRate P 1 = 0`), and receives zero edge CPU (`F 1 0 = 0`),
demonstrating that the active-offloading convexification domain permits zero rate and CPU on
inactive pairs while preserving exact surrogate tangency. -/
theorem exists_inactive_pair_convexification_witness :
    ∃ (net : MECNetwork 2 2 2 2) (y : OffloadingPlan 2 2)
      (P : Fin 2 → Fin 2 → ℝ) (F : Fin 2 → Fin 2 → ℝ) (t : Fin 2 → ℝ),
      net.IsWellFormed ∧
      net.IsOffloadingFeasible y ∧
      (∀ u n, 0 ≤ P u n) ∧
      (∀ u j, 0 ≤ F u j) ∧
      (∀ u, 0 < ∑ j : Fin 2, y.edgeFrac u j → 0 < net.powerUserRate P u) ∧
      (∀ u j, 0 < y.edgeFrac u j → 0 < F u j) ∧
      (∀ u, 0 < t u) ∧
      net.powerUserRate P 1 = 0 ∧
      F 1 0 = 0 ∧
      net.delaySurrogate y t (net.rateSurrogateAux P) P F = net.powerWeightedDelay y P F := by
  let net : MECNetwork 2 2 2 2 := ⟨1, 1, fun u ↦ u, fun u ↦ u, fun _ _ _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 2, fun m j ↦ if m = j then 0 else 1, fun _ ↦ 2,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
  let y : OffloadingPlan 2 2 :=
    ⟨fun u ↦ if u = 0 then 1 / 2 else 1, fun u j ↦ if u = 0 ∧ j = 0 then 1 / 2 else 0⟩
  let P : Fin 2 → Fin 2 → ℝ := fun u n ↦ if u = 0 ∧ n = 0 then 1 else 0
  let F : Fin 2 → Fin 2 → ℝ := fun u j ↦ if u = 0 ∧ j = 0 then 1 else 0
  let t : Fin 2 → ℝ := fun u ↦ if u = 0 then net.p2QuadAux P 0 else 1
  have hNet : net.IsWellFormed := by
    refine ⟨by norm_num, by norm_num, fun _ _ _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun m j ↦ ?_, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num⟩
    dsimp only [net]; split_ifs <;> norm_num
  have hy : net.IsOffloadingFeasible y := by
    rw [isOffloadingFeasible_iff]
    refine ⟨fun u ↦ by fin_cases u <;> norm_num [net, y],
      fun j ↦ by rw [Fin.sum_univ_two]; fin_cases j <;> norm_num [net, y],
      fun u ↦ by rw [Fin.sum_univ_two]; fin_cases u <;> norm_num [y],
      fun u ↦ by fin_cases u <;> norm_num [y],
      fun u j ↦ by fin_cases u <;> fin_cases j <;> norm_num [y]⟩
  have hP : ∀ u n : Fin 2, 0 ≤ P u n := fun u n ↦ by
    fin_cases u <;> fin_cases n <;> norm_num [P]
  have hF : ∀ u j : Fin 2, 0 ≤ F u j := fun u j ↦ by
    fin_cases u <;> fin_cases j <;> norm_num [F]
  have hRate0 : 0 < net.powerUserRate P 0 :=
    powerUserRate_pos_of_subchannelRate_pos hNet hP
      (powerSubchannelRate_pos_of_pos hNet hP (n := 0) (by norm_num [P]) (by norm_num [net]))
  have hRateAct : ∀ u : Fin 2, 0 < ∑ j : Fin 2, y.edgeFrac u j → 0 < net.powerUserRate P u := by
    intro u hu
    fin_cases u
    · exact hRate0
    · simp [y] at hu
  have hCpuAct : ∀ u j : Fin 2, 0 < y.edgeFrac u j → 0 < F u j := by
    intro u j huj
    fin_cases u <;> fin_cases j <;> simp [y, F] at huj ⊢
  have htPos : ∀ u : Fin 2, 0 < t u := fun u ↦ by
    fin_cases u
    · exact p2QuadAux_pos net hRate0
    · norm_num [t]
  have hRate1 : net.powerUserRate P 1 = 0 := by
    rw [powerUserRate_apply, Fin.sum_univ_two]
    simp [powerSubchannelRate_apply, P, net]
  have hF10 : F 1 0 = 0 := by simp [F]
  have htAct : ∀ u : Fin 2, 0 < ∑ j : Fin 2, y.edgeFrac u j → t u = net.p2QuadAux P u := by
    intro u hu
    fin_cases u
    · rfl
    · simp [y] at hu
  have hTang : net.delaySurrogate y t (net.rateSurrogateAux P) P F =
      net.powerWeightedDelay y P F :=
    delaySurrogate_aux_eq_of_active hNet hy.edgeFrac_nonneg hP F t hRateAct htAct
  exact ⟨net, y, P, F, t, hNet, hy, hP, hF, hRateAct, hCpuAct, htPos, hRate1, hF10, hTang⟩

end Witness

end Papers.arxiv_2101_03405
