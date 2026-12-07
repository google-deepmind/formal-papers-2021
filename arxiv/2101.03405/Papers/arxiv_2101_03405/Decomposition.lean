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

public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Defs.Basic
public import Papers.arxiv_2101_03405.Defs

import PaperLib.Optimization.Fractional.ConvexSurrogates
import PaperLib.Optimization.NonlinearProgramming.QuadraticRatio
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Set.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Problem Decomposition and Reformulations for Sliced Multi-Cell MEC Systems

Formalization of Section IV's problem decomposition, affine offloading structure, bilinear
power-subchannel decoupling, and continuous quadratic binary-relaxation equivalences for the
sliced multi-cell MEC delay-minimization problem (`arXiv:2101.03405v1`).

## Main declarations

- **Feasible sets and coupled block decoupling (`P1`, `P2`)**: `MECNetwork.offloadingFeasibleSet`,
  `MECNetwork.radioComputeFeasibleSet`, `MECNetwork.p1FeasibleSet`, `MECNetwork.p2FeasibleSet`,
  `MECNetwork.problemFeasibleSet`, `problemFeasibleSet_eq_prod_inter_active`, and
  `blockOptimal_of_isMinOn_problem`.
- **Affine structure, compactness, and global attainment of `P1`**: `MECNetwork.p1ConstTerm`,
  `MECNetwork.p1LocalCoeff`, `MECNetwork.p1EdgeCoeff`,
  `weightedDelayDeviation_eq_affine_offloading`, `offloadingPlanEquiv`,
  `convex_offloadingFeasibleSet`, `convex_p1FeasibleSet`, `convex_image_offloadingFeasibleSet`,
  `isClosed_image_offloadingFeasibleSet`, `isBounded_image_offloadingFeasibleSet`,
  `isCompact_image_offloadingFeasibleSet`, `isCompact_image_p1FeasibleSet`,
  `continuous_p1Objective_comp`, and `exists_isMinOn_p1`.
- **Bilinear product linearization (`C_{3,1}`)**: `MECNetwork.decoupledInterference`,
  `MECNetwork.decoupledSubchannelRate`, `MECNetwork.decoupledUserRate`,
  `MECNetwork.decoupledCommDelay`, `MECNetwork.decoupledEdgeDelay`,
  `MECNetwork.decoupledTotalDelay`, `MECNetwork.decoupledWeightedDelay`,
  `MECNetwork.IsDecoupledRadioComputeFeasible`, `MECNetwork.decoupledRadioComputeFeasibleSet`,
  `MECNetwork.IsActiveDecoupledPair`, `MECNetwork.decoupledP2FeasibleSet`,
  `subchannel_mul_power_eq_of_c31`, `decoupledWeightedDelay_eq_of_c31`, and
  `isMinOn_p2_iff_decoupled`.
- **Continuous quadratic characterization of binary subchannels (`C_{2,1}`, `C_{2,2}`)**:
  `MECNetwork.IsContinuousRelaxedFeasible`, `MECNetwork.IsContinuousRelaxedAggFeasible`,
  `MECNetwork.continuousRelaxedFeasibleSet`, `MECNetwork.continuousRelaxedAggFeasibleSet`,
  `MECNetwork.continuousRelaxedP2FeasibleSet`,
  `isDecoupledRadioComputeFeasible_iff_continuousRelaxed`, `isContinuousRelaxedFeasible_iff_agg`,
  `isMinOn_p2_iff_continuousRelaxed`, and `exists_feasible_decomposition_witness`.

## Source correspondence

Formalizes Section IV (Eqs. (8)–(9), constraint `C_{3,1}` in Eq. (10), constraints `C_{2,1}` and
`C_{2,2}` in Eq. (11), and Remark 2) of `minor_revision_paper.tex`
(`arXiv:2101.03405v1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_03405

/-! ### Subproblem feasible sets and Cartesian product decoupling -/

section ProblemDecoupling

variable {M N K U : ℕ}

/-- Uncoupled constraint set of partial offloading decisions (`C_4`, `C_5`, `C_8`, `C_9` with
`y_{u,0} \in [0, 1]`). -/
@[expose]
def MECNetwork.offloadingFeasibleSet (net : MECNetwork M N K U) : Set (OffloadingPlan M U) :=
  {y | net.IsOffloadingFeasible y}

/-- Definitional unfolding of `MECNetwork.offloadingFeasibleSet`. -/
lemma offloadingFeasibleSet_def (net : MECNetwork M N K U) :
    net.offloadingFeasibleSet = {y | net.IsOffloadingFeasible y} := rfl

@[simp, grind =]
lemma mem_offloadingFeasibleSet (net : MECNetwork M N K U) (y : OffloadingPlan M U) :
    y ∈ net.offloadingFeasibleSet ↔ net.IsOffloadingFeasible y := by rfl

/-- Uncoupled constraint set of joint radio and edge computation allocations
(`C_1`–`C_3`, `C_6`, `C_7` with entrywise nonnegativity of powers and CPU frequencies). -/
@[expose]
def MECNetwork.radioComputeFeasibleSet (net : MECNetwork M N K U) :
    Set (RadioComputeAlloc M N U) :=
  {alloc | net.IsRadioComputeFeasible alloc}

/-- Definitional unfolding of `MECNetwork.radioComputeFeasibleSet`. -/
lemma radioComputeFeasibleSet_def (net : MECNetwork M N K U) :
    net.radioComputeFeasibleSet = {alloc | net.IsRadioComputeFeasible alloc} := rfl

@[simp, grind =]
lemma mem_radioComputeFeasibleSet (net : MECNetwork M N K U) (alloc : RadioComputeAlloc M N U) :
    alloc ∈ net.radioComputeFeasibleSet ↔ net.IsRadioComputeFeasible alloc := by rfl

/-- Active offloading fiber for subproblem `P1` at fixed radio/compute allocation `alloc`,
enforcing `C_4, C_5, C_8, C_9` together with `MECNetwork.IsActiveOffloadingPair alloc y` so all
active communication and computation delay denominators are strictly positive. -/
@[expose]
def MECNetwork.p1FeasibleSet (net : MECNetwork M N K U) (alloc : RadioComputeAlloc M N U) :
    Set (OffloadingPlan M U) :=
  {y | net.IsOffloadingFeasible y ∧ net.IsActiveOffloadingPair alloc y}

/-- Definitional unfolding of `MECNetwork.p1FeasibleSet`. -/
lemma p1FeasibleSet_def (net : MECNetwork M N K U) (alloc : RadioComputeAlloc M N U) :
    net.p1FeasibleSet alloc =
      {y | net.IsOffloadingFeasible y ∧ net.IsActiveOffloadingPair alloc y} := rfl

@[grind =]
lemma mem_p1FeasibleSet (net : MECNetwork M N K U) (alloc : RadioComputeAlloc M N U)
    (y : OffloadingPlan M U) :
    y ∈ net.p1FeasibleSet alloc ↔
      net.IsOffloadingFeasible y ∧ net.IsActiveOffloadingPair alloc y := by rfl

/-- Active radio/compute allocation fiber for subproblem `P2` at fixed offloading plan `y`,
enforcing `C_1`–`C_3`, `C_6`, `C_7` together with `MECNetwork.IsActiveOffloadingPair alloc y` so
every user/server receiving offloaded bits has strictly positive rate and CPU frequency. -/
@[expose]
def MECNetwork.p2FeasibleSet (net : MECNetwork M N K U) (y : OffloadingPlan M U) :
    Set (RadioComputeAlloc M N U) :=
  {alloc | net.IsRadioComputeFeasible alloc ∧ net.IsActiveOffloadingPair alloc y}

/-- Definitional unfolding of `MECNetwork.p2FeasibleSet`. -/
lemma p2FeasibleSet_def (net : MECNetwork M N K U) (y : OffloadingPlan M U) :
    net.p2FeasibleSet y =
      {alloc | net.IsRadioComputeFeasible alloc ∧ net.IsActiveOffloadingPair alloc y} := rfl

@[grind =]
lemma mem_p2FeasibleSet (net : MECNetwork M N K U) (y : OffloadingPlan M U)
    (alloc : RadioComputeAlloc M N U) :
    alloc ∈ net.p2FeasibleSet y ↔
      net.IsRadioComputeFeasible alloc ∧ net.IsActiveOffloadingPair alloc y := by rfl

/-- Joint feasible set of `(alloc, y)` pairs for the global MINLP problem `P`. -/
@[expose]
def MECNetwork.problemFeasibleSet (net : MECNetwork M N K U) :
    Set (RadioComputeAlloc M N U × OffloadingPlan M U) :=
  {p | net.IsProblemFeasible p.1 p.2}

/-- Definitional unfolding of `MECNetwork.problemFeasibleSet`. -/
lemma problemFeasibleSet_def (net : MECNetwork M N K U) :
    net.problemFeasibleSet = {p | net.IsProblemFeasible p.1 p.2} := rfl

@[simp, grind =]
lemma mem_problemFeasibleSet (net : MECNetwork M N K U)
    (p : RadioComputeAlloc M N U × OffloadingPlan M U) :
    p ∈ net.problemFeasibleSet ↔ net.IsProblemFeasible p.1 p.2 := by rfl

/-- The joint feasible set of the global MINLP problem `P` decomposes as the Cartesian product of
the `P2` and `P1` constraint sets intersected with active denominator positivity
`MECNetwork.IsActiveOffloadingPair`. -/
theorem problemFeasibleSet_eq_prod_inter_active (net : MECNetwork M N K U) :
    net.problemFeasibleSet =
      (net.radioComputeFeasibleSet ×ˢ net.offloadingFeasibleSet) ∩
        {p | net.IsActiveOffloadingPair p.1 p.2} := by
  ext ⟨alloc, y⟩
  simp only [mem_problemFeasibleSet, isProblemFeasible_iff, Set.mem_inter_iff, Set.mem_prod,
    mem_radioComputeFeasibleSet, mem_offloadingFeasibleSet, Set.mem_ofPred_eq, and_assoc]

/-- Any feasible global minimizer `(allocStar, yStar)` of `P` is block-optimal for both `P1`
(`net.p1FeasibleSet allocStar`) and `P2` (`net.p2FeasibleSet yStar`). -/
theorem blockOptimal_of_isMinOn_problem (net : MECNetwork M N K U)
    {allocStar : RadioComputeAlloc M N U} {yStar : OffloadingPlan M U}
    (hFeas : (allocStar, yStar) ∈ net.problemFeasibleSet)
    (hMin : IsMinOn (fun p ↦ net.weightedDelayDeviation p.1 p.2)
      net.problemFeasibleSet (allocStar, yStar)) :
    IsMinOn (fun y ↦ net.weightedDelayDeviation allocStar y)
      (net.p1FeasibleSet allocStar) yStar ∧
    IsMinOn (fun alloc ↦ net.weightedDelayDeviation alloc yStar)
      (net.p2FeasibleSet yStar) allocStar := by
  rw [mem_problemFeasibleSet, isProblemFeasible_iff] at hFeas
  rw [isMinOn_iff] at hMin
  refine ⟨isMinOn_iff.mpr fun y hy ↦ ?_, isMinOn_iff.mpr fun alloc hAlloc ↦ ?_⟩
  · rw [mem_p1FeasibleSet] at hy
    exact hMin (allocStar, y) ⟨hFeas.1, hy.1, hy.2⟩
  · rw [mem_p2FeasibleSet] at hAlloc
    exact hMin (alloc, yStar) ⟨hAlloc.1, hFeas.2.1, hAlloc.2⟩

end ProblemDecoupling

/-! ### Affine structure, compactness, and global attainment of subproblem `P1` -/

section SubproblemP1AffineAndAttainment

section AffineCoefficients

variable {M N K U : ℕ}

/-- Constant term `- \sum_{k \in \mathcal{K}} \sum_{u \in \mathcal{U}_k} \lambda_k \bar{T}_k`
in the affine expansion of `MECNetwork.weightedDelayDeviation` with respect to offloading
decisions `y`. -/
@[expose]
def MECNetwork.p1ConstTerm (net : MECNetwork M N K U) : ℝ :=
  - ∑ k : Fin K, ∑ _ ∈ net.sliceUsers k, net.sliceWeight k * net.delayThreshold k

/-- Definitional unfolding of `MECNetwork.p1ConstTerm`. -/
lemma p1ConstTerm_def (net : MECNetwork M N K U) :
    net.p1ConstTerm =
      - ∑ k : Fin K, ∑ _ ∈ net.sliceUsers k, net.sliceWeight k * net.delayThreshold k := rfl

/-- Linear coefficient `\lambda_{k_u} L_u C_u / f_u^L` of local offloading fraction `y_{u,0}` in
`MECNetwork.weightedDelayDeviation`. -/
@[expose]
noncomputable def MECNetwork.p1LocalCoeff (net : MECNetwork M N K U) (u : Fin U) : ℝ :=
  net.sliceWeight (net.userSlice u) * (net.taskSize u * net.cpuPerBit u / net.localCpuFreq u)

/-- Functional unfolding of `MECNetwork.p1LocalCoeff`. -/
lemma p1LocalCoeff_def (net : MECNetwork M N K U) :
    net.p1LocalCoeff = fun u ↦
      net.sliceWeight (net.userSlice u) * (net.taskSize u * net.cpuPerBit u / net.localCpuFreq u) :=
  rfl

/-- Evaluation of `MECNetwork.p1LocalCoeff` at user `u`. -/
lemma p1LocalCoeff_apply (net : MECNetwork M N K U) (u : Fin U) :
    net.p1LocalCoeff u =
      net.sliceWeight (net.userSlice u) * (net.taskSize u * net.cpuPerBit u / net.localCpuFreq u) :=
  rfl

/-- Linear coefficient of edge offloading fraction `y_{u,j}` in `MECNetwork.weightedDelayDeviation`
for fixed radio/compute allocation `alloc`. -/
@[expose]
noncomputable def MECNetwork.p1EdgeCoeff (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (u : Fin U) (j : Fin M) : ℝ :=
  net.sliceWeight (net.userSlice u) *
    (net.taskSize u / net.userDataRate alloc u +
      (if j = net.assignedServer u then 0 else net.handoffDelay (net.assignedServer u) j) +
      net.taskSize u * net.cpuPerBit u / alloc.cpuFreq u j)

/-- Functional unfolding of `MECNetwork.p1EdgeCoeff`. -/
lemma p1EdgeCoeff_def (net : MECNetwork M N K U) (alloc : RadioComputeAlloc M N U) :
    net.p1EdgeCoeff alloc = fun u j ↦ net.sliceWeight (net.userSlice u) *
      (net.taskSize u / net.userDataRate alloc u +
        (if j = net.assignedServer u then 0 else net.handoffDelay (net.assignedServer u) j) +
        net.taskSize u * net.cpuPerBit u / alloc.cpuFreq u j) := rfl

/-- Evaluation of `MECNetwork.p1EdgeCoeff` at `(alloc, u, j)`. -/
lemma p1EdgeCoeff_apply (net : MECNetwork M N K U) (alloc : RadioComputeAlloc M N U)
    (u : Fin U) (j : Fin M) :
    net.p1EdgeCoeff alloc u j = net.sliceWeight (net.userSlice u) *
      (net.taskSize u / net.userDataRate alloc u +
        (if j = net.assignedServer u then 0 else net.handoffDelay (net.assignedServer u) j) +
        net.taskSize u * net.cpuPerBit u / alloc.cpuFreq u j) := rfl

/-- Exact affine representation of `MECNetwork.weightedDelayDeviation` with respect to the
partial offloading plan `y` for any fixed radio and compute allocation `alloc`. -/
theorem weightedDelayDeviation_eq_affine_offloading (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) :
    net.weightedDelayDeviation alloc y = net.p1ConstTerm +
      ∑ u, (net.p1LocalCoeff u * y.localFrac u +
        ∑ j, net.p1EdgeCoeff alloc u j * y.edgeFrac u j) := by
  rw [weightedDelayDeviation_eq_sum_users]
  have hUser : ∀ u : Fin U,
      net.sliceWeight (net.userSlice u) *
        (net.totalUserDelay alloc y u - net.delayThreshold (net.userSlice u)) =
      -(net.sliceWeight (net.userSlice u) * net.delayThreshold (net.userSlice u)) +
        (net.p1LocalCoeff u * y.localFrac u +
          ∑ j : Fin M, net.p1EdgeCoeff alloc u j * y.edgeFrac u j) := by
    intro u
    have hComm : net.commDelay alloc y u =
        ∑ j : Fin M, (net.taskSize u / net.userDataRate alloc u) * y.edgeFrac u j := by
      rw [commDelay_apply, offloadedBits_apply, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hHo : net.handoffDelaySum y u = ∑ j : Fin M,
        (if j = net.assignedServer u then 0 else net.handoffDelay (net.assignedServer u) j) *
          y.edgeFrac u j := by
      rw [handoffDelaySum_apply]
      have hErase := Finset.add_sum_erase Finset.univ
        (fun j : Fin M ↦
          (if j = net.assignedServer u then 0 else net.handoffDelay (net.assignedServer u) j) *
            y.edgeFrac u j)
        (Finset.mem_univ (net.assignedServer u))
      simp only [↓reduceIte, zero_mul, zero_add] at hErase
      rw [← hErase]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjNe : j ≠ net.assignedServer u := Finset.ne_of_mem_erase hj
      rw [ite_eq_right hjNe, mul_comm]
    have hComp : net.offloadCompDelay alloc.cpuFreq y u =
        ∑ j : Fin M, (net.taskSize u * net.cpuPerBit u / alloc.cpuFreq u j) * y.edgeFrac u j := by
      rw [offloadCompDelay_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hEdge : net.edgeDelay alloc y u = ∑ j : Fin M,
        (net.taskSize u / net.userDataRate alloc u +
          (if j = net.assignedServer u then 0 else net.handoffDelay (net.assignedServer u) j) +
          net.taskSize u * net.cpuPerBit u / alloc.cpuFreq u j) * y.edgeFrac u j := by
      rw [edgeDelay_apply, hComm, hHo, hComp]
      simp_rw [← Finset.sum_add_distrib, add_mul]
    rw [totalUserDelay_apply, localDelay_apply, hEdge, mul_sub, mul_add, Finset.mul_sum]
    simp only [p1LocalCoeff_apply, p1EdgeCoeff_apply]
    have hLoc : net.sliceWeight (net.userSlice u) *
        (y.localFrac u * net.taskSize u * net.cpuPerBit u / net.localCpuFreq u) =
        net.sliceWeight (net.userSlice u) *
          (net.taskSize u * net.cpuPerBit u / net.localCpuFreq u) * y.localFrac u := by ring
    rw [hLoc]
    have hSum : (∑ j : Fin M, net.sliceWeight (net.userSlice u) *
        ((net.taskSize u / net.userDataRate alloc u +
          (if j = net.assignedServer u then 0 else net.handoffDelay (net.assignedServer u) j) +
          net.taskSize u * net.cpuPerBit u / alloc.cpuFreq u j) * y.edgeFrac u j)) =
        ∑ j : Fin M, net.sliceWeight (net.userSlice u) *
          (net.taskSize u / net.userDataRate alloc u +
            (if j = net.assignedServer u then 0 else net.handoffDelay (net.assignedServer u) j) +
            net.taskSize u * net.cpuPerBit u / alloc.cpuFreq u j) * y.edgeFrac u j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hSum]
    ring
  simp_rw [hUser, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [p1ConstTerm_def, ← sum_sliceUsers_eq_sum net
    (fun u ↦ net.sliceWeight (net.userSlice u) * net.delayThreshold (net.userSlice u))]
  have hConst : (∑ k : Fin K, ∑ u ∈ net.sliceUsers k,
      net.sliceWeight (net.userSlice u) * net.delayThreshold (net.userSlice u)) =
      ∑ k : Fin K, ∑ _ ∈ net.sliceUsers k, net.sliceWeight k * net.delayThreshold k := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u hu ↦ ?_
    rw [(mem_sliceUsers_iff net k u).mp hu]
  rw [hConst, add_comm]

end AffineCoefficients

/-! ### Vector space structure and linear equivalence for `OffloadingPlan` -/

section OffloadingPlanVectorSpace

instance instZeroOffloadingPlan (M U : ℕ) : Zero (OffloadingPlan M U) where
  zero := ⟨0, 0⟩

instance instAddOffloadingPlan (M U : ℕ) : Add (OffloadingPlan M U) where
  add y₁ y₂ := ⟨y₁.localFrac + y₂.localFrac, y₁.edgeFrac + y₂.edgeFrac⟩

instance instNegOffloadingPlan (M U : ℕ) : Neg (OffloadingPlan M U) where
  neg y := ⟨-y.localFrac, -y.edgeFrac⟩

instance instSubOffloadingPlan (M U : ℕ) : Sub (OffloadingPlan M U) where
  sub y₁ y₂ := ⟨y₁.localFrac - y₂.localFrac, y₁.edgeFrac - y₂.edgeFrac⟩

@[simp]
lemma zero_localFrac (M U : ℕ) : (0 : OffloadingPlan M U).localFrac = 0 := rfl

@[simp]
lemma zero_edgeFrac (M U : ℕ) : (0 : OffloadingPlan M U).edgeFrac = 0 := rfl

@[simp]
lemma add_localFrac {M U : ℕ} (y₁ y₂ : OffloadingPlan M U) :
    (y₁ + y₂).localFrac = y₁.localFrac + y₂.localFrac := rfl

@[simp]
lemma add_edgeFrac {M U : ℕ} (y₁ y₂ : OffloadingPlan M U) :
    (y₁ + y₂).edgeFrac = y₁.edgeFrac + y₂.edgeFrac := rfl

@[simp]
lemma neg_localFrac {M U : ℕ} (y : OffloadingPlan M U) : (-y).localFrac = -y.localFrac := rfl

@[simp]
lemma neg_edgeFrac {M U : ℕ} (y : OffloadingPlan M U) : (-y).edgeFrac = -y.edgeFrac := rfl

@[simp]
lemma sub_localFrac {M U : ℕ} (y₁ y₂ : OffloadingPlan M U) :
    (y₁ - y₂).localFrac = y₁.localFrac - y₂.localFrac := rfl

@[simp]
lemma sub_edgeFrac {M U : ℕ} (y₁ y₂ : OffloadingPlan M U) :
    (y₁ - y₂).edgeFrac = y₁.edgeFrac - y₂.edgeFrac := rfl

instance instAddCommGroupOffloadingPlan (M U : ℕ) : AddCommGroup (OffloadingPlan M U) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul n y := ⟨n • y.localFrac, n • y.edgeFrac⟩
  nsmul_zero y := by ext <;> rfl
  nsmul_succ n y := by ext <;> exact succ_nsmul _ _
  zsmul n y := ⟨n • y.localFrac, n • y.edgeFrac⟩
  zsmul_zero' y := by ext <;> rfl
  zsmul_succ' n y := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n y := by ext <;> exact SubNegMonoid.zsmul_neg' n _

instance instSMulRealOffloadingPlan (M U : ℕ) : SMul ℝ (OffloadingPlan M U) where
  smul c y := ⟨c • y.localFrac, c • y.edgeFrac⟩

@[simp]
lemma smul_localFrac {M U : ℕ} (c : ℝ) (y : OffloadingPlan M U) :
    (c • y).localFrac = c • y.localFrac := rfl

@[simp]
lemma smul_edgeFrac {M U : ℕ} (c : ℝ) (y : OffloadingPlan M U) :
    (c • y).edgeFrac = c • y.edgeFrac := rfl

instance instModuleRealOffloadingPlan (M U : ℕ) : Module ℝ (OffloadingPlan M U) where
  one_smul y := by ext <;> simp
  mul_smul a b y := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a x y := by ext <;> simp [mul_add]
  add_smul a b y := by ext <;> simp [add_mul]
  zero_smul y := by ext <;> simp

/-- Bundled `ℝ`-linear equivalence identifying `OffloadingPlan M U` with the coordinate product
`(Fin U → ℝ) × (Fin U → Fin M → ℝ)`. -/
@[expose]
def offloadingPlanEquiv (M U : ℕ) :
    OffloadingPlan M U ≃ₗ[ℝ] (Fin U → ℝ) × (Fin U → Fin M → ℝ) where
  toFun y := (y.localFrac, y.edgeFrac)
  invFun p := ⟨p.1, p.2⟩
  left_inv y := by ext <;> rfl
  right_inv p := by ext <;> rfl
  map_add' y₁ y₂ := rfl
  map_smul' c y := rfl

@[simp, grind =]
lemma offloadingPlanEquiv_apply (M U : ℕ) (y : OffloadingPlan M U) :
    offloadingPlanEquiv M U y = (y.localFrac, y.edgeFrac) := rfl

@[simp, grind =]
lemma offloadingPlanEquiv_symm_apply (M U : ℕ)
    (p : (Fin U → ℝ) × (Fin U → Fin M → ℝ)) :
    (offloadingPlanEquiv M U).symm p = ⟨p.1, p.2⟩ := rfl

end OffloadingPlanVectorSpace

/-! ### Convexity, compactness, and global attainment of subproblem `P1` -/

section SubproblemP1Properties

variable {M N K U : ℕ}

/-- The feasible offloading set `net.offloadingFeasibleSet` is convex in `OffloadingPlan M U`. -/
theorem convex_offloadingFeasibleSet (net : MECNetwork M N K U) :
    Convex ℝ net.offloadingFeasibleSet := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_offloadingFeasibleSet, isOffloadingFeasible_iff] at hy₁ hy₂ ⊢
  refine ⟨fun u ↦ ?_, fun j ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u j ↦ ?_⟩
  · simp only [add_localFrac, smul_localFrac, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      (a * y₁.localFrac u + b * y₂.localFrac u) * net.taskSize u * net.cpuPerBit u
          = a * (y₁.localFrac u * net.taskSize u * net.cpuPerBit u) +
              b * (y₂.localFrac u * net.taskSize u * net.cpuPerBit u) := by ring
      _ ≤ a * net.localCpuCap u + b * net.localCpuCap u :=
          add_le_add (mul_le_mul_of_nonneg_left (hy₁.1 u) ha)
            (mul_le_mul_of_nonneg_left (hy₂.1 u) hb)
      _ = (a + b) * net.localCpuCap u := by ring
      _ = net.localCpuCap u := by rw [hab, one_mul]
  · simp only [add_edgeFrac, smul_edgeFrac, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ u : Fin U, (a * y₁.edgeFrac u j + b * y₂.edgeFrac u j) * net.taskSize u * net.cpuPerBit u
          = a * (∑ u : Fin U, y₁.edgeFrac u j * net.taskSize u * net.cpuPerBit u) +
              b * (∑ u : Fin U, y₂.edgeFrac u j * net.taskSize u * net.cpuPerBit u) := by
            simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
            refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun u _ ↦ by ring)
              (Finset.sum_congr rfl fun u _ ↦ by ring)
      _ ≤ a * net.serverCpuCap j + b * net.serverCpuCap j :=
          add_le_add (mul_le_mul_of_nonneg_left (hy₁.2.1 j) ha)
            (mul_le_mul_of_nonneg_left (hy₂.2.1 j) hb)
      _ = (a + b) * net.serverCpuCap j := by ring
      _ = net.serverCpuCap j := by rw [hab, one_mul]
  · simp only [add_localFrac, add_edgeFrac, smul_localFrac, smul_edgeFrac, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    calc
      a * y₁.localFrac u + b * y₂.localFrac u +
          ∑ j : Fin M, (a * y₁.edgeFrac u j + b * y₂.edgeFrac u j)
          = a * (y₁.localFrac u + ∑ j : Fin M, y₁.edgeFrac u j) +
              b * (y₂.localFrac u + ∑ j : Fin M, y₂.edgeFrac u j) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            ring
      _ = a * 1 + b * 1 := by rw [hy₁.2.2.1 u, hy₂.2.2.1 u]
      _ = 1 := by linarith
  · exact convex_Icc (0 : ℝ) 1 (hy₁.2.2.2.1 u) (hy₂.2.2.2.1 u) ha hb hab
  · exact convex_Icc (0 : ℝ) 1 (hy₁.2.2.2.2 u j) (hy₂.2.2.2.2 u j) ha hb hab

/-- The image of `net.offloadingFeasibleSet` in `(Fin U → ℝ) × (Fin U → Fin M → ℝ)` is convex. -/
theorem convex_image_offloadingFeasibleSet (net : MECNetwork M N K U) :
    Convex ℝ (offloadingPlanEquiv M U '' net.offloadingFeasibleSet) :=
  (convex_offloadingFeasibleSet net).linear_image (offloadingPlanEquiv M U).toLinearMap

private lemma mem_image_offloadingFeasibleSet_iff (net : MECNetwork M N K U)
    (p : (Fin U → ℝ) × (Fin U → Fin M → ℝ)) :
    p ∈ offloadingPlanEquiv M U '' net.offloadingFeasibleSet ↔
      (∀ u, p.1 u * net.taskSize u * net.cpuPerBit u ≤ net.localCpuCap u) ∧
      (∀ j, ∑ u, p.2 u j * net.taskSize u * net.cpuPerBit u ≤ net.serverCpuCap j) ∧
      (∀ u, p.1 u + ∑ j, p.2 u j = 1) ∧
      (∀ u, p.1 u ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ u j, p.2 u j ∈ Set.Icc (0 : ℝ) 1) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [mem_offloadingFeasibleSet, isOffloadingFeasible_iff, offloadingPlanEquiv_apply]
      using hy
  · intro hp
    refine ⟨(offloadingPlanEquiv M U).symm p, ?_, (offloadingPlanEquiv M U).apply_symm_apply p⟩
    simpa only [mem_offloadingFeasibleSet, isOffloadingFeasible_iff,
      offloadingPlanEquiv_symm_apply] using hp

/-- The image of `net.offloadingFeasibleSet` in `(Fin U → ℝ) × (Fin U → Fin M → ℝ)` is closed. -/
theorem isClosed_image_offloadingFeasibleSet (net : MECNetwork M N K U) :
    IsClosed (offloadingPlanEquiv M U '' net.offloadingFeasibleSet) := by
  have hEq : offloadingPlanEquiv M U '' net.offloadingFeasibleSet =
      (⋂ u : Fin U, {p : (Fin U → ℝ) × (Fin U → Fin M → ℝ) |
        p.1 u * net.taskSize u * net.cpuPerBit u ≤ net.localCpuCap u}) ∩
      (⋂ j : Fin M, {p : (Fin U → ℝ) × (Fin U → Fin M → ℝ) |
        ∑ u : Fin U, p.2 u j * net.taskSize u * net.cpuPerBit u ≤ net.serverCpuCap j}) ∩
      (⋂ u : Fin U, {p : (Fin U → ℝ) × (Fin U → Fin M → ℝ) |
        p.1 u + ∑ j : Fin M, p.2 u j = 1}) ∩
      (⋂ u : Fin U, {p : (Fin U → ℝ) × (Fin U → Fin M → ℝ) |
        p.1 u ∈ Set.Icc (0 : ℝ) 1}) ∩
      (⋂ u : Fin U, ⋂ j : Fin M, {p : (Fin U → ℝ) × (Fin U → Fin M → ℝ) |
        p.2 u j ∈ Set.Icc (0 : ℝ) 1}) := by
    ext p
    rw [mem_image_offloadingFeasibleSet_iff]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, and_assoc]
  rw [hEq]
  refine (((IsClosed.inter ?_ ?_).inter ?_).inter ?_).inter ?_
  · refine isClosed_iInter fun u ↦ isClosed_le ?_ continuous_const
    fun_prop
  · refine isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
    fun_prop
  · refine isClosed_iInter fun u ↦ isClosed_eq ?_ continuous_const
    fun_prop
  · refine isClosed_iInter fun u ↦ isClosed_Icc.preimage ?_
    fun_prop
  · refine isClosed_iInter fun u ↦ isClosed_iInter fun j ↦ isClosed_Icc.preimage ?_
    fun_prop

/-- The image of `net.offloadingFeasibleSet` in `(Fin U → ℝ) × (Fin U → Fin M → ℝ)` is
bounded. -/
theorem isBounded_image_offloadingFeasibleSet (net : MECNetwork M N K U) :
    Bornology.IsBounded (offloadingPlanEquiv M U '' net.offloadingFeasibleSet) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1, fun p hp ↦ ?_⟩
  rw [mem_image_offloadingFeasibleSet_iff] at hp
  have h1 : ‖p.1‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro u
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hp.2.2.2.1 u).1], (hp.2.2.2.1 u).2⟩
  have h2 : ‖p.2‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro u
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hp.2.2.2.2 u j).1], (hp.2.2.2.2 u j).2⟩
  exact max_le h1 h2

/-- The image of `net.offloadingFeasibleSet` in `(Fin U → ℝ) × (Fin U → Fin M → ℝ)` is
compact. -/
theorem isCompact_image_offloadingFeasibleSet (net : MECNetwork M N K U) :
    IsCompact (offloadingPlanEquiv M U '' net.offloadingFeasibleSet) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_image_offloadingFeasibleSet net)
    (isBounded_image_offloadingFeasibleSet net)

/-- For any fixed `alloc`, the active `P1` offloading fiber `net.p1FeasibleSet alloc` is convex
in `OffloadingPlan M U`. -/
theorem convex_p1FeasibleSet (net : MECNetwork M N K U) (alloc : RadioComputeAlloc M N U) :
    Convex ℝ (net.p1FeasibleSet alloc) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_p1FeasibleSet] at hy₁ hy₂ ⊢
  refine ⟨convex_offloadingFeasibleSet net hy₁.1 hy₂.1 ha hb hab, ?_, ?_⟩
  · intro u hSumPos
    simp only [add_edgeFrac, smul_edgeFrac, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hSumPos
    have hEq : ∑ j : Fin M, (a * y₁.edgeFrac u j + b * y₂.edgeFrac u j) =
        a * ∑ j : Fin M, y₁.edgeFrac u j + b * ∑ j : Fin M, y₂.edgeFrac u j := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hEq] at hSumPos
    by_contra hNotPos
    have h1le : ∑ j : Fin M, y₁.edgeFrac u j ≤ 0 := by
      by_contra hpos
      exact hNotPos (hy₁.2.1 u (lt_of_not_ge hpos))
    have h2le : ∑ j : Fin M, y₂.edgeFrac u j ≤ 0 := by
      by_contra hpos
      exact hNotPos (hy₂.2.1 u (lt_of_not_ge hpos))
    linarith [mul_nonpos_of_nonneg_of_nonpos ha h1le, mul_nonpos_of_nonneg_of_nonpos hb h2le]
  · intro u j hujPos
    simp only [add_edgeFrac, smul_edgeFrac, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hujPos
    by_contra hNotPos
    have h1le : y₁.edgeFrac u j ≤ 0 := by
      by_contra hpos
      exact hNotPos (hy₁.2.2 u j (lt_of_not_ge hpos))
    have h2le : y₂.edgeFrac u j ≤ 0 := by
      by_contra hpos
      exact hNotPos (hy₂.2.2 u j (lt_of_not_ge hpos))
    linarith [mul_nonpos_of_nonneg_of_nonpos ha h1le, mul_nonpos_of_nonneg_of_nonpos hb h2le]

private lemma mem_p1FeasibleSet_iff_zero_on_inactive (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) :
    y ∈ net.p1FeasibleSet alloc ↔
      y ∈ net.offloadingFeasibleSet ∧
      (∀ u : Fin U, ¬ 0 < net.userDataRate alloc u → ∀ j : Fin M, y.edgeFrac u j = 0) ∧
      (∀ u : Fin U, ∀ j : Fin M, ¬ 0 < alloc.cpuFreq u j → y.edgeFrac u j = 0) := by
  rw [mem_p1FeasibleSet, mem_offloadingFeasibleSet]
  refine and_congr_right fun hy ↦ ?_
  rw [isActiveOffloadingPair_iff]
  constructor
  · rintro ⟨hR, hF⟩
    refine ⟨fun u hNotR j ↦ ?_, fun u j hNotF ↦ ?_⟩
    · have hnn : 0 ≤ y.edgeFrac u j := hy.edgeFrac_nonneg u j
      by_contra hne
      have hpos : 0 < y.edgeFrac u j := lt_of_le_of_ne hnn (Ne.symm hne)
      have hSumPos : 0 < ∑ j' : Fin M, y.edgeFrac u j' :=
        lt_of_lt_of_le hpos
          (Finset.single_le_sum (fun j' _ ↦ hy.edgeFrac_nonneg u j') (Finset.mem_univ j))
      exact hNotR (hR u hSumPos)
    · have hnn : 0 ≤ y.edgeFrac u j := hy.edgeFrac_nonneg u j
      by_contra hne
      exact hNotF (hF u j (lt_of_le_of_ne hnn (Ne.symm hne)))
  · rintro ⟨hZeroR, hZeroF⟩
    refine ⟨fun u hSumPos ↦ ?_, fun u j hujPos ↦ ?_⟩
    · by_contra hNotR
      have hSumZero : ∑ j : Fin M, y.edgeFrac u j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ hZeroR u hNotR j
      linarith
    · by_contra hNotF
      linarith [hZeroF u j hNotF]

/-- For any fixed `alloc`, the image of the active `P1` offloading fiber `net.p1FeasibleSet alloc`
in `(Fin U → ℝ) × (Fin U → Fin M → ℝ)` is compact. -/
theorem isCompact_image_p1FeasibleSet (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) :
    IsCompact (offloadingPlanEquiv M U '' net.p1FeasibleSet alloc) := by
  let Z : Set ((Fin U → ℝ) × (Fin U → Fin M → ℝ)) :=
    (⋂ u : Fin U, ⋂ (_ : ¬ 0 < net.userDataRate alloc u), ⋂ j : Fin M,
      {p : (Fin U → ℝ) × (Fin U → Fin M → ℝ) | p.2 u j = 0}) ∩
    (⋂ u : Fin U, ⋂ j : Fin M, ⋂ (_ : ¬ 0 < alloc.cpuFreq u j),
      {p : (Fin U → ℝ) × (Fin U → Fin M → ℝ) | p.2 u j = 0})
  have hClosedZ : IsClosed Z := by
    refine IsClosed.inter ?_ ?_
    · refine isClosed_iInter fun u ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun j ↦
        isClosed_eq ?_ continuous_const
      fun_prop
    · refine isClosed_iInter fun u ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_eq ?_ continuous_const
      fun_prop
  have hEq : offloadingPlanEquiv M U '' net.p1FeasibleSet alloc =
      (offloadingPlanEquiv M U '' net.offloadingFeasibleSet) ∩ Z := by
    ext p
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_p1FeasibleSet_iff_zero_on_inactive] at hy
      refine ⟨Set.mem_image_of_mem _ hy.1, ?_⟩
      simp only [Z, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        offloadingPlanEquiv_apply]
      exact ⟨hy.2.1, hy.2.2⟩
    · rintro ⟨⟨y, hy, rfl⟩, hpZ⟩
      refine ⟨y, ?_, rfl⟩
      rw [mem_p1FeasibleSet_iff_zero_on_inactive]
      simp only [Z, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        offloadingPlanEquiv_apply] at hpZ
      exact ⟨hy, hpZ.1, hpZ.2⟩
  rw [hEq]
  exact (isCompact_image_offloadingFeasibleSet net).inter_right hClosedZ

/-- For any fixed radio and computation allocation `alloc`, the `P1` objective composed with
`(offloadingPlanEquiv M U).symm` is continuous on `(Fin U → ℝ) × (Fin U → Fin M → ℝ)`. -/
theorem continuous_p1Objective_comp (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) :
    Continuous (fun p : (Fin U → ℝ) × (Fin U → Fin M → ℝ) ↦
      net.weightedDelayDeviation alloc ((offloadingPlanEquiv M U).symm p)) := by
  simp_rw [weightedDelayDeviation_eq_affine_offloading net alloc, offloadingPlanEquiv_symm_apply]
  fun_prop

/-- Global attainment for subproblem `P1`: whenever the active offloading fiber
`net.p1FeasibleSet alloc` is nonempty, there exists an optimal partial offloading plan
`yStar ∈ net.p1FeasibleSet alloc` minimizing `net.weightedDelayDeviation alloc` over
`net.p1FeasibleSet alloc`. -/
theorem exists_isMinOn_p1 (net : MECNetwork M N K U) (alloc : RadioComputeAlloc M N U)
    (hNonempty : (net.p1FeasibleSet alloc).Nonempty) :
    ∃ yStar ∈ net.p1FeasibleSet alloc,
      IsMinOn (fun y ↦ net.weightedDelayDeviation alloc y) (net.p1FeasibleSet alloc) yStar := by
  obtain ⟨pStar, hpStarMem, hpStarMin⟩ :=
    (isCompact_image_p1FeasibleSet net alloc).exists_isMinOn
      (hNonempty.image _)
      (continuous_p1Objective_comp net alloc).continuousOn
  rcases hpStarMem with ⟨yStar, hyStarMem, rfl⟩
  refine ⟨yStar, hyStarMem, fun y hy ↦ ?_⟩
  have hle := hpStarMin (Set.mem_image_of_mem _ hy)
  change net.weightedDelayDeviation alloc
      ((offloadingPlanEquiv M U).symm (offloadingPlanEquiv M U yStar)) ≤
    net.weightedDelayDeviation alloc
      ((offloadingPlanEquiv M U).symm (offloadingPlanEquiv M U y)) at hle
  rwa [(offloadingPlanEquiv M U).symm_apply_apply, (offloadingPlanEquiv M U).symm_apply_apply] at
    hle

end SubproblemP1Properties

end SubproblemP1AffineAndAttainment

/-! ### Bilinear product linearization `C_{3,1}` in subproblem `P2` -/

section BilinearDecoupling

variable {M N K U : ℕ}

/-- Decoupled inter-cell interference `I_{u,n}(\mathbf{P})` obtained by replacing bilinear
products `x_{u',n} p_{u',n}` with `p_{u',n}`. -/
@[expose]
def MECNetwork.decoupledInterference (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (u : Fin U) (n : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase (net.assignedServer u), ∑ u' ∈ net.cellUsers j,
    alloc.power u' n * net.channelGain u' (net.assignedServer u) n

/-- Functional unfolding of `MECNetwork.decoupledInterference`. -/
lemma decoupledInterference_def (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) :
    net.decoupledInterference alloc = fun u n ↦
      ∑ j ∈ Finset.univ.erase (net.assignedServer u), ∑ u' ∈ net.cellUsers j,
        alloc.power u' n * net.channelGain u' (net.assignedServer u) n := rfl

@[simp, grind =]
lemma decoupledInterference_apply (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (u : Fin U) (n : Fin N) :
    net.decoupledInterference alloc u n =
      ∑ j ∈ Finset.univ.erase (net.assignedServer u), ∑ u' ∈ net.cellUsers j,
        alloc.power u' n * net.channelGain u' (net.assignedServer u) n := rfl

/-- Decoupled achievable uplink data rate `r_{u,n}(\mathbf{P})` of user `u` on subchannel `n`
after replacing `x_{u,n} p_{u,n}` with `p_{u,n}`. -/
@[expose]
noncomputable def MECNetwork.decoupledSubchannelRate (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (u : Fin U) (n : Fin N) : ℝ :=
  net.bandwidth * Real.logb 2
    (1 + alloc.power u n * net.channelGain u (net.assignedServer u) n /
      (net.noisePower + net.decoupledInterference alloc u n))

/-- Functional unfolding of `MECNetwork.decoupledSubchannelRate`. -/
lemma decoupledSubchannelRate_def (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) :
    net.decoupledSubchannelRate alloc = fun u n ↦ net.bandwidth * Real.logb 2
      (1 + alloc.power u n * net.channelGain u (net.assignedServer u) n /
        (net.noisePower + net.decoupledInterference alloc u n)) := rfl

@[simp, grind =]
lemma decoupledSubchannelRate_apply (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (u : Fin U) (n : Fin N) :
    net.decoupledSubchannelRate alloc u n = net.bandwidth * Real.logb 2
      (1 + alloc.power u n * net.channelGain u (net.assignedServer u) n /
        (net.noisePower + net.decoupledInterference alloc u n)) := rfl

/-- Decoupled total uplink data rate
`R_u(\mathbf{P}) = \sum_{n \in \mathcal{N}} r_{u,n}(\mathbf{P})` of user `u`. -/
@[expose]
noncomputable def MECNetwork.decoupledUserRate (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (u : Fin U) : ℝ :=
  ∑ n : Fin N, net.decoupledSubchannelRate alloc u n

/-- Functional unfolding of `MECNetwork.decoupledUserRate`. -/
lemma decoupledUserRate_def (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) :
    net.decoupledUserRate alloc = fun u ↦ ∑ n : Fin N, net.decoupledSubchannelRate alloc u n :=
  rfl

@[simp, grind =]
lemma decoupledUserRate_apply (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (u : Fin U) :
    net.decoupledUserRate alloc u = ∑ n : Fin N, net.decoupledSubchannelRate alloc u n := rfl

/-- Decoupled uplink communication delay `T_{u, m_u}^{\mathrm{comm}}(\mathbf{P}, \mathbf{Y})`
using `MECNetwork.decoupledUserRate`. -/
@[expose]
noncomputable def MECNetwork.decoupledCommDelay (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) (u : Fin U) : ℝ :=
  net.offloadedBits y u / net.decoupledUserRate alloc u

/-- Functional unfolding of `MECNetwork.decoupledCommDelay`. -/
lemma decoupledCommDelay_def (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) :
    net.decoupledCommDelay alloc y =
      fun u ↦ net.offloadedBits y u / net.decoupledUserRate alloc u := rfl

@[simp, grind =]
lemma decoupledCommDelay_apply (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) (u : Fin U) :
    net.decoupledCommDelay alloc y u = net.offloadedBits y u / net.decoupledUserRate alloc u := rfl

/-- Decoupled total edge delay `T_u^E(\mathbf{P}, \mathbf{F}, \mathbf{Y})` combining
decoupled communication delay, hand-off delay, and edge computation delay. -/
@[expose]
noncomputable def MECNetwork.decoupledEdgeDelay (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) (u : Fin U) : ℝ :=
  net.decoupledCommDelay alloc y u + net.handoffDelaySum y u +
    net.offloadCompDelay alloc.cpuFreq y u

/-- Functional unfolding of `MECNetwork.decoupledEdgeDelay`. -/
lemma decoupledEdgeDelay_def (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) :
    net.decoupledEdgeDelay alloc y = fun u ↦
      net.decoupledCommDelay alloc y u + net.handoffDelaySum y u +
        net.offloadCompDelay alloc.cpuFreq y u := rfl

@[simp, grind =]
lemma decoupledEdgeDelay_apply (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) (u : Fin U) :
    net.decoupledEdgeDelay alloc y u =
      net.decoupledCommDelay alloc y u + net.handoffDelaySum y u +
        net.offloadCompDelay alloc.cpuFreq y u := rfl

/-- Decoupled total end-to-end delay `T_u(\mathbf{P}, \mathbf{F}, \mathbf{Y})` of user `u`. -/
@[expose]
noncomputable def MECNetwork.decoupledTotalDelay (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) (u : Fin U) : ℝ :=
  net.localDelay y u + net.decoupledEdgeDelay alloc y u

/-- Functional unfolding of `MECNetwork.decoupledTotalDelay`. -/
lemma decoupledTotalDelay_def (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) :
    net.decoupledTotalDelay alloc y =
      fun u ↦ net.localDelay y u + net.decoupledEdgeDelay alloc y u := rfl

@[simp, grind =]
lemma decoupledTotalDelay_apply (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) (u : Fin U) :
    net.decoupledTotalDelay alloc y u = net.localDelay y u + net.decoupledEdgeDelay alloc y u := rfl

/-- Decoupled global objective obtained by replacing bilinear products `x_{u,n} p_{u,n}` with
`p_{u,n}` in the communication rate and interference formulas. -/
@[expose]
noncomputable def MECNetwork.decoupledWeightedDelay (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) : ℝ :=
  ∑ k : Fin K, ∑ u ∈ net.sliceUsers k,
    net.sliceWeight k * (net.decoupledTotalDelay alloc y u - net.delayThreshold k)

/-- Functional unfolding of `MECNetwork.decoupledWeightedDelay`. -/
lemma decoupledWeightedDelay_def (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) :
    net.decoupledWeightedDelay alloc = fun y ↦ ∑ k : Fin K, ∑ u ∈ net.sliceUsers k,
      net.sliceWeight k * (net.decoupledTotalDelay alloc y u - net.delayThreshold k) := rfl

@[simp, grind =]
lemma decoupledWeightedDelay_apply (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) :
    net.decoupledWeightedDelay alloc y = ∑ k : Fin K, ∑ u ∈ net.sliceUsers k,
      net.sliceWeight k * (net.decoupledTotalDelay alloc y u - net.delayThreshold k) := rfl

/-- Bilinearly decoupled feasibility predicate for subproblem `P2`, replacing `C_3` with
`0 ≤ \sum_n p_{u,n} ≤ P_{\max,u}` and adding `C_{3,1}: 0 ≤ p_{u,n} ≤ x_{u,n} P_{\max,u}`. -/
@[expose]
def MECNetwork.IsDecoupledRadioComputeFeasible (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) : Prop :=
  (∀ j n, ∑ u ∈ net.cellUsers j, alloc.subchannel u n ≤ 1) ∧
  (∀ u n, Optimization.IsBinary (alloc.subchannel u n)) ∧
  (∀ u, 0 ≤ ∑ n, alloc.power u n ∧ ∑ n, alloc.power u n ≤ net.maxPower u) ∧
  (∀ u n, 0 ≤ alloc.power u n ∧ alloc.power u n ≤ alloc.subchannel u n * net.maxPower u) ∧
  (∀ k, ∑ u ∈ net.sliceUsers k, ∑ n, alloc.subchannel u n ≤
    net.sliceBwQuota k * (M : ℝ) * (N : ℝ)) ∧
  (∀ k, ∑ u ∈ net.sliceUsers k, ∑ j, alloc.cpuFreq u j ≤
    net.sliceCpuQuota k * net.totalEdgeCpu) ∧
  (∀ u j, 0 ≤ alloc.cpuFreq u j)

/-- Definitional unfolding of `MECNetwork.IsDecoupledRadioComputeFeasible`. -/
lemma isDecoupledRadioComputeFeasible_def (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) :
    net.IsDecoupledRadioComputeFeasible alloc =
      ((∀ j n, ∑ u ∈ net.cellUsers j, alloc.subchannel u n ≤ 1) ∧
      (∀ u n, Optimization.IsBinary (alloc.subchannel u n)) ∧
      (∀ u, 0 ≤ ∑ n, alloc.power u n ∧ ∑ n, alloc.power u n ≤ net.maxPower u) ∧
      (∀ u n, 0 ≤ alloc.power u n ∧ alloc.power u n ≤ alloc.subchannel u n * net.maxPower u) ∧
      (∀ k, ∑ u ∈ net.sliceUsers k, ∑ n, alloc.subchannel u n ≤
        net.sliceBwQuota k * (M : ℝ) * (N : ℝ)) ∧
      (∀ k, ∑ u ∈ net.sliceUsers k, ∑ j, alloc.cpuFreq u j ≤
        net.sliceCpuQuota k * net.totalEdgeCpu) ∧
      (∀ u j, 0 ≤ alloc.cpuFreq u j)) := rfl

@[grind =]
lemma isDecoupledRadioComputeFeasible_iff (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) :
    net.IsDecoupledRadioComputeFeasible alloc ↔
      (∀ j n, ∑ u ∈ net.cellUsers j, alloc.subchannel u n ≤ 1) ∧
      (∀ u n, Optimization.IsBinary (alloc.subchannel u n)) ∧
      (∀ u, 0 ≤ ∑ n, alloc.power u n ∧ ∑ n, alloc.power u n ≤ net.maxPower u) ∧
      (∀ u n, 0 ≤ alloc.power u n ∧ alloc.power u n ≤ alloc.subchannel u n * net.maxPower u) ∧
      (∀ k, ∑ u ∈ net.sliceUsers k, ∑ n, alloc.subchannel u n ≤
        net.sliceBwQuota k * (M : ℝ) * (N : ℝ)) ∧
      (∀ k, ∑ u ∈ net.sliceUsers k, ∑ j, alloc.cpuFreq u j ≤
        net.sliceCpuQuota k * net.totalEdgeCpu) ∧
      (∀ u j, 0 ≤ alloc.cpuFreq u j) := by rfl

/-- Feasible set for the bilinearly decoupled subproblem `P2`. -/
@[expose]
def MECNetwork.decoupledRadioComputeFeasibleSet (net : MECNetwork M N K U) :
    Set (RadioComputeAlloc M N U) :=
  {alloc | net.IsDecoupledRadioComputeFeasible alloc}

/-- Definitional unfolding of `MECNetwork.decoupledRadioComputeFeasibleSet`. -/
lemma decoupledRadioComputeFeasibleSet_def (net : MECNetwork M N K U) :
    net.decoupledRadioComputeFeasibleSet = {alloc | net.IsDecoupledRadioComputeFeasible alloc} :=
  rfl

@[simp, grind =]
lemma mem_decoupledRadioComputeFeasibleSet (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) :
    alloc ∈ net.decoupledRadioComputeFeasibleSet ↔ net.IsDecoupledRadioComputeFeasible alloc :=
  by rfl

/-- Active denominator positivity condition for decoupled `P2` allocations with respect to
`MECNetwork.decoupledUserRate` and `alloc.cpuFreq`. -/
@[expose]
def MECNetwork.IsActiveDecoupledPair (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) : Prop :=
  (∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j → 0 < net.decoupledUserRate alloc u) ∧
  (∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < alloc.cpuFreq u j)

/-- Definitional unfolding of `MECNetwork.IsActiveDecoupledPair`. -/
lemma isActiveDecoupledPair_def (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) :
    net.IsActiveDecoupledPair alloc y =
      ((∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j → 0 < net.decoupledUserRate alloc u) ∧
      (∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < alloc.cpuFreq u j)) := rfl

@[grind =]
lemma isActiveDecoupledPair_iff (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) (y : OffloadingPlan M U) :
    net.IsActiveDecoupledPair alloc y ↔
      (∀ u : Fin U, 0 < ∑ j : Fin M, y.edgeFrac u j → 0 < net.decoupledUserRate alloc u) ∧
      (∀ u : Fin U, ∀ j : Fin M, 0 < y.edgeFrac u j → 0 < alloc.cpuFreq u j) := by rfl

/-- Active feasible fiber for the bilinearly decoupled subproblem `P2` at fixed offloading plan
`y`. -/
@[expose]
def MECNetwork.decoupledP2FeasibleSet (net : MECNetwork M N K U) (y : OffloadingPlan M U) :
    Set (RadioComputeAlloc M N U) :=
  {alloc | net.IsDecoupledRadioComputeFeasible alloc ∧ net.IsActiveDecoupledPair alloc y}

/-- Definitional unfolding of `MECNetwork.decoupledP2FeasibleSet`. -/
lemma decoupledP2FeasibleSet_def (net : MECNetwork M N K U) (y : OffloadingPlan M U) :
    net.decoupledP2FeasibleSet y =
      {alloc | net.IsDecoupledRadioComputeFeasible alloc ∧ net.IsActiveDecoupledPair alloc y} :=
  rfl

@[grind =]
lemma mem_decoupledP2FeasibleSet (net : MECNetwork M N K U) (y : OffloadingPlan M U)
    (alloc : RadioComputeAlloc M N U) :
    alloc ∈ net.decoupledP2FeasibleSet y ↔
      net.IsDecoupledRadioComputeFeasible alloc ∧ net.IsActiveDecoupledPair alloc y := by rfl

/-- Under binary subchannel selection `C_2` and constraint `C_{3,1}`
(`0 ≤ p_{u,n} ≤ x_{u,n} P_{\max,u}`), the bilinear product `x_{u,n} * p_{u,n}` equals
`p_{u,n}`. -/
theorem subchannel_mul_power_eq_of_c31 {net : MECNetwork M N K U}
    {alloc : RadioComputeAlloc M N U} (hAlloc : net.IsDecoupledRadioComputeFeasible alloc)
    (u : Fin U) (n : Fin N) :
    alloc.subchannel u n * alloc.power u n = alloc.power u n := by
  rcases hAlloc.2.1 u n with hx0 | hx1
  · have hp0 : 0 ≤ alloc.power u n := (hAlloc.2.2.2.1 u n).1
    have hpMax : alloc.power u n ≤ alloc.subchannel u n * net.maxPower u :=
      (hAlloc.2.2.2.1 u n).2
    rw [hx0, zero_mul] at hpMax ⊢
    exact (le_antisymm hpMax hp0).symm
  · rw [hx1, one_mul]

/-- Any decoupled-feasible allocation `alloc` satisfies the original `P2` constraints
`MECNetwork.IsRadioComputeFeasible`. -/
theorem MECNetwork.IsDecoupledRadioComputeFeasible.toRadioComputeFeasible
    {net : MECNetwork M N K U} {alloc : RadioComputeAlloc M N U}
    (hAlloc : net.IsDecoupledRadioComputeFeasible alloc) :
    net.IsRadioComputeFeasible alloc := by
  refine ⟨hAlloc.1, hAlloc.2.1, fun u ↦ ?_, fun u n ↦ (hAlloc.2.2.2.1 u n).1,
    hAlloc.2.2.2.2.1, hAlloc.2.2.2.2.2.1, hAlloc.2.2.2.2.2.2⟩
  simp_rw [subchannel_mul_power_eq_of_c31 hAlloc]
  exact hAlloc.2.2.1 u

private lemma decoupledUserRate_eq_of_c31 {net : MECNetwork M N K U}
    {alloc : RadioComputeAlloc M N U} (hAlloc : net.IsDecoupledRadioComputeFeasible alloc)
    (u : Fin U) :
    net.decoupledUserRate alloc u = net.userDataRate alloc u := by
  have hInt : ∀ n : Fin N,
      net.decoupledInterference alloc u n = net.interCellInterference alloc u n := by
    intro n
    rw [decoupledInterference_apply, interCellInterference_apply]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u' _ ↦ ?_
    rw [subchannel_mul_power_eq_of_c31 hAlloc u' n]
  rw [decoupledUserRate_apply, userDataRate_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [decoupledSubchannelRate_apply, subchannelRate_apply, hInt n,
    subchannel_mul_power_eq_of_c31 hAlloc u n]

private lemma isActiveDecoupledPair_iff_active {net : MECNetwork M N K U}
    {alloc : RadioComputeAlloc M N U} (hAlloc : net.IsDecoupledRadioComputeFeasible alloc)
    (y : OffloadingPlan M U) :
    net.IsActiveDecoupledPair alloc y ↔ net.IsActiveOffloadingPair alloc y := by
  simp only [isActiveDecoupledPair_iff, isActiveOffloadingPair_iff,
    decoupledUserRate_eq_of_c31 hAlloc]

/-- Under constraint `C_{3,1}` and binary subchannel selection, the decoupled objective
`MECNetwork.decoupledWeightedDelay` agrees identically with `MECNetwork.weightedDelayDeviation`. -/
theorem decoupledWeightedDelay_eq_of_c31 {net : MECNetwork M N K U}
    {alloc : RadioComputeAlloc M N U} (hAlloc : net.IsDecoupledRadioComputeFeasible alloc)
    (y : OffloadingPlan M U) :
    net.decoupledWeightedDelay alloc y = net.weightedDelayDeviation alloc y := by
  rw [decoupledWeightedDelay_apply net alloc y, weightedDelayDeviation_def net alloc y]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [decoupledTotalDelay_apply, decoupledEdgeDelay_apply, decoupledCommDelay_apply,
    totalUserDelay_apply, edgeDelay_apply, commDelay_apply, decoupledUserRate_eq_of_c31 hAlloc u]

private noncomputable def maskInactivePower (alloc : RadioComputeAlloc M N U) :
    RadioComputeAlloc M N U where
  subchannel := alloc.subchannel
  power u n := alloc.subchannel u n * alloc.power u n
  cpuFreq := alloc.cpuFreq

private lemma isDecoupledRadioComputeFeasible_maskInactivePower
    {net : MECNetwork M N K U}
    {alloc : RadioComputeAlloc M N U} (hAlloc : net.IsRadioComputeFeasible alloc) :
    net.IsDecoupledRadioComputeFeasible (maskInactivePower alloc) := by
  refine ⟨hAlloc.1, hAlloc.2.1, fun u ↦ hAlloc.2.2.1 u, fun u n ↦ ?_,
    hAlloc.2.2.2.2.1, hAlloc.2.2.2.2.2.1, hAlloc.2.2.2.2.2.2⟩
  refine ⟨mul_nonneg (hAlloc.subchannel_nonneg u n) (hAlloc.power_nonneg u n), ?_⟩
  rcases hAlloc.2.1 u n with hx0 | hx1
  · dsimp only [maskInactivePower]
    rw [hx0, zero_mul, zero_mul]
  · dsimp only [maskInactivePower]
    calc
      alloc.subchannel u n * alloc.power u n
          ≤ ∑ n' : Fin N, alloc.subchannel u n' * alloc.power u n' :=
            Finset.single_le_sum
              (fun n' _ ↦ mul_nonneg (hAlloc.subchannel_nonneg u n') (hAlloc.power_nonneg u n'))
              (Finset.mem_univ n)
      _ ≤ net.maxPower u := (hAlloc.2.2.1 u).2
      _ = alloc.subchannel u n * net.maxPower u := by rw [hx1, one_mul]

private lemma userDataRate_maskInactivePower
    {net : MECNetwork M N K U} {alloc : RadioComputeAlloc M N U}
    (hAlloc : net.IsRadioComputeFeasible alloc) (u : Fin U) :
    net.userDataRate (maskInactivePower alloc) u = net.userDataRate alloc u := by
  have hMul : ∀ u' n,
      (maskInactivePower alloc).subchannel u' n * (maskInactivePower alloc).power u' n =
        alloc.subchannel u' n * alloc.power u' n := by
    intro u' n
    dsimp only [maskInactivePower]
    rw [← mul_assoc, (hAlloc.2.1 u' n).mul_self]
  have hInt : ∀ n : Fin N,
      net.interCellInterference (maskInactivePower alloc) u n =
        net.interCellInterference alloc u n := by
    intro n
    rw [interCellInterference_apply, interCellInterference_apply]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u' _ ↦ ?_
    rw [hMul u' n]
  rw [userDataRate_apply, userDataRate_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [subchannelRate_apply, subchannelRate_apply, hInt n, hMul u n]

private lemma weightedDelayDeviation_maskInactivePower
    {net : MECNetwork M N K U} {alloc : RadioComputeAlloc M N U}
    (hAlloc : net.IsRadioComputeFeasible alloc) (y : OffloadingPlan M U) :
    net.weightedDelayDeviation (maskInactivePower alloc) y =
      net.weightedDelayDeviation alloc y := by
  rw [weightedDelayDeviation_def, weightedDelayDeviation_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [totalUserDelay_apply, edgeDelay_apply, commDelay_apply,
    userDataRate_maskInactivePower hAlloc u]
  simp only [totalUserDelay_apply, edgeDelay_apply, commDelay_apply, maskInactivePower]

/-- Exact optimality equivalence between active subproblem `P2` (`net.p2FeasibleSet y`) and its
bilinearly decoupled reformulation (`net.decoupledP2FeasibleSet y`) under `C_{3,1}`. -/
theorem isMinOn_p2_iff_decoupled (net : MECNetwork M N K U) (y : OffloadingPlan M U)
    {allocStar : RadioComputeAlloc M N U}
    (hAlloc : allocStar ∈ net.decoupledP2FeasibleSet y) :
    IsMinOn (fun alloc ↦ net.weightedDelayDeviation alloc y)
      (net.p2FeasibleSet y) allocStar ↔
    IsMinOn (fun alloc ↦ net.decoupledWeightedDelay alloc y)
      (net.decoupledP2FeasibleSet y) allocStar := by
  rw [mem_decoupledP2FeasibleSet] at hAlloc
  constructor
  · intro hMin alloc hAlloc'
    rw [mem_decoupledP2FeasibleSet] at hAlloc'
    change net.decoupledWeightedDelay allocStar y ≤ net.decoupledWeightedDelay alloc y
    rw [decoupledWeightedDelay_eq_of_c31 hAlloc.1, decoupledWeightedDelay_eq_of_c31 hAlloc'.1]
    exact hMin ⟨hAlloc'.1.toRadioComputeFeasible,
      (isActiveDecoupledPair_iff_active hAlloc'.1 y).mp hAlloc'.2⟩
  · intro hMin alloc hAlloc'
    rw [mem_p2FeasibleSet] at hAlloc'
    change net.weightedDelayDeviation allocStar y ≤ net.weightedDelayDeviation alloc y
    have hMaskDec : net.IsDecoupledRadioComputeFeasible (maskInactivePower alloc) :=
      isDecoupledRadioComputeFeasible_maskInactivePower hAlloc'.1
    have hMaskAct : net.IsActiveDecoupledPair (maskInactivePower alloc) y := by
      rw [isActiveDecoupledPair_iff_active hMaskDec y, isActiveOffloadingPair_iff]
      refine ⟨fun u hu ↦ ?_, fun u j huj ↦ hAlloc'.2.2 u j huj⟩
      rw [userDataRate_maskInactivePower hAlloc'.1 u]
      exact hAlloc'.2.1 u hu
    calc
      net.weightedDelayDeviation allocStar y
          = net.decoupledWeightedDelay allocStar y :=
            (decoupledWeightedDelay_eq_of_c31 hAlloc.1 y).symm
      _ ≤ net.decoupledWeightedDelay (maskInactivePower alloc) y := hMin ⟨hMaskDec, hMaskAct⟩
      _ = net.weightedDelayDeviation (maskInactivePower alloc) y :=
            decoupledWeightedDelay_eq_of_c31 hMaskDec y
      _ = net.weightedDelayDeviation alloc y :=
            weightedDelayDeviation_maskInactivePower hAlloc'.1 y

end BilinearDecoupling

/-! ### Continuous quadratic characterization of binary subchannels `C_{2,1}, C_{2,2}` -/

section ContinuousBinaryRelaxation

variable {M N K U : ℕ}

/-- Continuous quadratic reformulation of decoupled `P2` feasibility replacing
`Optimization.IsBinary (alloc.subchannel u n)` with `C_{2,1}: x_{u,n} \in [0, 1]` and
`C_{2,2}: x_{u,n} - x_{u,n}^2 ≤ 0`. -/
@[expose]
def MECNetwork.IsContinuousRelaxedFeasible (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) : Prop :=
  (∀ j n, ∑ u ∈ net.cellUsers j, alloc.subchannel u n ≤ 1) ∧
  (∀ u n, alloc.subchannel u n ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ u n, alloc.subchannel u n - (alloc.subchannel u n) ^ 2 ≤ 0) ∧
  (∀ u, 0 ≤ ∑ n, alloc.power u n ∧ ∑ n, alloc.power u n ≤ net.maxPower u) ∧
  (∀ u n, 0 ≤ alloc.power u n ∧ alloc.power u n ≤ alloc.subchannel u n * net.maxPower u) ∧
  (∀ k, ∑ u ∈ net.sliceUsers k, ∑ n, alloc.subchannel u n ≤
    net.sliceBwQuota k * (M : ℝ) * (N : ℝ)) ∧
  (∀ k, ∑ u ∈ net.sliceUsers k, ∑ j, alloc.cpuFreq u j ≤
    net.sliceCpuQuota k * net.totalEdgeCpu) ∧
  (∀ u j, 0 ≤ alloc.cpuFreq u j)

/-- Definitional unfolding of `MECNetwork.IsContinuousRelaxedFeasible`. -/
lemma isContinuousRelaxedFeasible_def (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) :
    net.IsContinuousRelaxedFeasible alloc =
      ((∀ j n, ∑ u ∈ net.cellUsers j, alloc.subchannel u n ≤ 1) ∧
      (∀ u n, alloc.subchannel u n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ u n, alloc.subchannel u n - (alloc.subchannel u n) ^ 2 ≤ 0) ∧
      (∀ u, 0 ≤ ∑ n, alloc.power u n ∧ ∑ n, alloc.power u n ≤ net.maxPower u) ∧
      (∀ u n, 0 ≤ alloc.power u n ∧ alloc.power u n ≤ alloc.subchannel u n * net.maxPower u) ∧
      (∀ k, ∑ u ∈ net.sliceUsers k, ∑ n, alloc.subchannel u n ≤
        net.sliceBwQuota k * (M : ℝ) * (N : ℝ)) ∧
      (∀ k, ∑ u ∈ net.sliceUsers k, ∑ j, alloc.cpuFreq u j ≤
        net.sliceCpuQuota k * net.totalEdgeCpu) ∧
      (∀ u j, 0 ≤ alloc.cpuFreq u j)) := rfl

@[grind =]
lemma isContinuousRelaxedFeasible_iff (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) :
    net.IsContinuousRelaxedFeasible alloc ↔
      (∀ j n, ∑ u ∈ net.cellUsers j, alloc.subchannel u n ≤ 1) ∧
      (∀ u n, alloc.subchannel u n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ u n, alloc.subchannel u n - (alloc.subchannel u n) ^ 2 ≤ 0) ∧
      (∀ u, 0 ≤ ∑ n, alloc.power u n ∧ ∑ n, alloc.power u n ≤ net.maxPower u) ∧
      (∀ u n, 0 ≤ alloc.power u n ∧ alloc.power u n ≤ alloc.subchannel u n * net.maxPower u) ∧
      (∀ k, ∑ u ∈ net.sliceUsers k, ∑ n, alloc.subchannel u n ≤
        net.sliceBwQuota k * (M : ℝ) * (N : ℝ)) ∧
      (∀ k, ∑ u ∈ net.sliceUsers k, ∑ j, alloc.cpuFreq u j ≤
        net.sliceCpuQuota k * net.totalEdgeCpu) ∧
      (∀ u j, 0 ≤ alloc.cpuFreq u j) := by rfl

/-- Aggregated continuous quadratic reformulation of decoupled `P2` feasibility replacing
entrywise `C_{2,2}` with the single aggregated inequality
`\sum_{u} \sum_{n} (x_{u,n} - x_{u,n}^2) ≤ 0`. -/
@[expose]
def MECNetwork.IsContinuousRelaxedAggFeasible (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) : Prop :=
  (∀ j n, ∑ u ∈ net.cellUsers j, alloc.subchannel u n ≤ 1) ∧
  (∀ u n, alloc.subchannel u n ∈ Set.Icc (0 : ℝ) 1) ∧
  (∑ u : Fin U, ∑ n : Fin N, (alloc.subchannel u n - (alloc.subchannel u n) ^ 2) ≤ 0) ∧
  (∀ u, 0 ≤ ∑ n, alloc.power u n ∧ ∑ n, alloc.power u n ≤ net.maxPower u) ∧
  (∀ u n, 0 ≤ alloc.power u n ∧ alloc.power u n ≤ alloc.subchannel u n * net.maxPower u) ∧
  (∀ k, ∑ u ∈ net.sliceUsers k, ∑ n, alloc.subchannel u n ≤
    net.sliceBwQuota k * (M : ℝ) * (N : ℝ)) ∧
  (∀ k, ∑ u ∈ net.sliceUsers k, ∑ j, alloc.cpuFreq u j ≤
    net.sliceCpuQuota k * net.totalEdgeCpu) ∧
  (∀ u j, 0 ≤ alloc.cpuFreq u j)

/-- Definitional unfolding of `MECNetwork.IsContinuousRelaxedAggFeasible`. -/
lemma isContinuousRelaxedAggFeasible_def (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) :
    net.IsContinuousRelaxedAggFeasible alloc =
      ((∀ j n, ∑ u ∈ net.cellUsers j, alloc.subchannel u n ≤ 1) ∧
      (∀ u n, alloc.subchannel u n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ u : Fin U, ∑ n : Fin N, (alloc.subchannel u n - (alloc.subchannel u n) ^ 2) ≤ 0) ∧
      (∀ u, 0 ≤ ∑ n, alloc.power u n ∧ ∑ n, alloc.power u n ≤ net.maxPower u) ∧
      (∀ u n, 0 ≤ alloc.power u n ∧ alloc.power u n ≤ alloc.subchannel u n * net.maxPower u) ∧
      (∀ k, ∑ u ∈ net.sliceUsers k, ∑ n, alloc.subchannel u n ≤
        net.sliceBwQuota k * (M : ℝ) * (N : ℝ)) ∧
      (∀ k, ∑ u ∈ net.sliceUsers k, ∑ j, alloc.cpuFreq u j ≤
        net.sliceCpuQuota k * net.totalEdgeCpu) ∧
      (∀ u j, 0 ≤ alloc.cpuFreq u j)) := rfl

@[grind =]
lemma isContinuousRelaxedAggFeasible_iff (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) :
    net.IsContinuousRelaxedAggFeasible alloc ↔
      (∀ j n, ∑ u ∈ net.cellUsers j, alloc.subchannel u n ≤ 1) ∧
      (∀ u n, alloc.subchannel u n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ u : Fin U, ∑ n : Fin N, (alloc.subchannel u n - (alloc.subchannel u n) ^ 2) ≤ 0) ∧
      (∀ u, 0 ≤ ∑ n, alloc.power u n ∧ ∑ n, alloc.power u n ≤ net.maxPower u) ∧
      (∀ u n, 0 ≤ alloc.power u n ∧ alloc.power u n ≤ alloc.subchannel u n * net.maxPower u) ∧
      (∀ k, ∑ u ∈ net.sliceUsers k, ∑ n, alloc.subchannel u n ≤
        net.sliceBwQuota k * (M : ℝ) * (N : ℝ)) ∧
      (∀ k, ∑ u ∈ net.sliceUsers k, ∑ j, alloc.cpuFreq u j ≤
        net.sliceCpuQuota k * net.totalEdgeCpu) ∧
      (∀ u j, 0 ≤ alloc.cpuFreq u j) := by rfl

/-- Feasible set for the continuous quadratic binary-relaxed formulation of `P2`. -/
@[expose]
def MECNetwork.continuousRelaxedFeasibleSet (net : MECNetwork M N K U) :
    Set (RadioComputeAlloc M N U) :=
  {alloc | net.IsContinuousRelaxedFeasible alloc}

/-- Definitional unfolding of `MECNetwork.continuousRelaxedFeasibleSet`. -/
lemma continuousRelaxedFeasibleSet_def (net : MECNetwork M N K U) :
    net.continuousRelaxedFeasibleSet = {alloc | net.IsContinuousRelaxedFeasible alloc} := rfl

@[simp, grind =]
lemma mem_continuousRelaxedFeasibleSet (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) :
    alloc ∈ net.continuousRelaxedFeasibleSet ↔ net.IsContinuousRelaxedFeasible alloc := by rfl

/-- Active feasible fiber for the continuous quadratic binary-relaxed formulation of `P2` at fixed
offloading plan `y`. -/
@[expose]
def MECNetwork.continuousRelaxedP2FeasibleSet (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) : Set (RadioComputeAlloc M N U) :=
  {alloc | net.IsContinuousRelaxedFeasible alloc ∧ net.IsActiveDecoupledPair alloc y}

/-- Definitional unfolding of `MECNetwork.continuousRelaxedP2FeasibleSet`. -/
lemma continuousRelaxedP2FeasibleSet_def (net : MECNetwork M N K U) (y : OffloadingPlan M U) :
    net.continuousRelaxedP2FeasibleSet y =
      {alloc | net.IsContinuousRelaxedFeasible alloc ∧ net.IsActiveDecoupledPair alloc y} := rfl

@[grind =]
lemma mem_continuousRelaxedP2FeasibleSet (net : MECNetwork M N K U) (y : OffloadingPlan M U)
    (alloc : RadioComputeAlloc M N U) :
    alloc ∈ net.continuousRelaxedP2FeasibleSet y ↔
      net.IsContinuousRelaxedFeasible alloc ∧ net.IsActiveDecoupledPair alloc y := by rfl

/-- Feasible set for the aggregated continuous quadratic binary-relaxed formulation of `P2`. -/
@[expose]
def MECNetwork.continuousRelaxedAggFeasibleSet (net : MECNetwork M N K U) :
    Set (RadioComputeAlloc M N U) :=
  {alloc | net.IsContinuousRelaxedAggFeasible alloc}

/-- Definitional unfolding of `MECNetwork.continuousRelaxedAggFeasibleSet`. -/
lemma continuousRelaxedAggFeasibleSet_def (net : MECNetwork M N K U) :
    net.continuousRelaxedAggFeasibleSet = {alloc | net.IsContinuousRelaxedAggFeasible alloc} := rfl

@[simp, grind =]
lemma mem_continuousRelaxedAggFeasibleSet (net : MECNetwork M N K U)
    (alloc : RadioComputeAlloc M N U) :
    alloc ∈ net.continuousRelaxedAggFeasibleSet ↔ net.IsContinuousRelaxedAggFeasible alloc :=
  by rfl

/-- Exact equivalence between binary subchannel feasibility (`IsDecoupledRadioComputeFeasible`)
and the continuous `[0, 1]` + quadratic penalty formulation (`IsContinuousRelaxedFeasible`,
Remark 2). -/
theorem isDecoupledRadioComputeFeasible_iff_continuousRelaxed
    (net : MECNetwork M N K U) (alloc : RadioComputeAlloc M N U) :
    net.IsDecoupledRadioComputeFeasible alloc ↔ net.IsContinuousRelaxedFeasible alloc := by
  simp only [isDecoupledRadioComputeFeasible_iff net alloc,
    isContinuousRelaxedFeasible_iff net alloc,
    Optimization.isBinary_iff_mem_Icc_and_sub_sq_nonpos, Set.mem_Icc, forall_and]
  tauto

/-- Under `C_{2,1}` (`x_{u,n} \in [0, 1]`), entrywise `C_{2,2}` (`x_{u,n} - x_{u,n}^2 ≤ 0`) is
equivalent to the aggregated sum constraint `\sum_{u} \sum_{n} (x_{u,n} - x_{u,n}^2) ≤ 0`. -/
theorem isContinuousRelaxedFeasible_iff_agg
    (net : MECNetwork M N K U) (alloc : RadioComputeAlloc M N U) :
    net.IsContinuousRelaxedFeasible alloc ↔ net.IsContinuousRelaxedAggFeasible alloc := by
  simp only [isContinuousRelaxedFeasible_iff net alloc,
    isContinuousRelaxedAggFeasible_iff net alloc]
  refine and_congr_right fun _ ↦ and_congr_right fun hC21 ↦ and_congr_left fun _ ↦ ?_
  constructor
  · intro hEntry
    exact Finset.sum_nonpos fun u _ ↦ Finset.sum_nonpos fun n _ ↦ hEntry u n
  · intro hSum u n
    have hNonneg : ∀ u' : Fin U, ∀ n' : Fin N,
        0 ≤ alloc.subchannel u' n' - (alloc.subchannel u' n') ^ 2 :=
      fun u' n' ↦ Optimization.sub_sq_nonneg_of_mem_Icc (hC21 u' n')
    have hSumZero :
        ∑ u' : Fin U, ∑ n' : Fin N,
          (alloc.subchannel u' n' - (alloc.subchannel u' n') ^ 2) = 0 :=
      le_antisymm hSum
        (Finset.sum_nonneg fun u' _ ↦ Finset.sum_nonneg fun n' _ ↦ hNonneg u' n')
    have huZero : ∑ n' : Fin N, (alloc.subchannel u n' - (alloc.subchannel u n') ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u' _ ↦
        Finset.sum_nonneg fun n' _ ↦ hNonneg u' n').mp hSumZero u (Finset.mem_univ u)
    have hunZero : alloc.subchannel u n - (alloc.subchannel u n) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun n' _ ↦ hNonneg u n').mp huZero n (Finset.mem_univ n)
    exact le_of_eq hunZero

/-- Exact optimality equivalence between active subproblem `P2` (`net.p2FeasibleSet y`) and its
continuous quadratic binary relaxation (`net.continuousRelaxedP2FeasibleSet y`, `C_{2,1}`,
`C_{2,2}`). -/
theorem isMinOn_p2_iff_continuousRelaxed (net : MECNetwork M N K U)
    (y : OffloadingPlan M U) {allocStar : RadioComputeAlloc M N U}
    (hAlloc : allocStar ∈ net.continuousRelaxedP2FeasibleSet y) :
    IsMinOn (fun alloc ↦ net.weightedDelayDeviation alloc y)
      (net.p2FeasibleSet y) allocStar ↔
    IsMinOn (fun alloc ↦ net.decoupledWeightedDelay alloc y)
      (net.continuousRelaxedP2FeasibleSet y) allocStar := by
  have hSetEq : net.decoupledP2FeasibleSet y = net.continuousRelaxedP2FeasibleSet y := by
    ext alloc
    simp only [mem_decoupledP2FeasibleSet, mem_continuousRelaxedP2FeasibleSet,
      isDecoupledRadioComputeFeasible_iff_continuousRelaxed]
  rw [← hSetEq] at hAlloc ⊢
  exact isMinOn_p2_iff_decoupled net y hAlloc

end ContinuousBinaryRelaxation

/-! ### Intended-domain non-vacuity witness -/

section DecompositionWitness

/-- Canonical 2-cell, 2-subchannel, 2-slice, 2-user network witnessing that well-formedness,
decoupled and continuous-relaxed active `P2` feasibility, and global active `P1` attainment are
simultaneously inhabited. -/
theorem exists_feasible_decomposition_witness :
    ∃ (net : MECNetwork 2 2 2 2) (alloc : RadioComputeAlloc 2 2 2) (y0 : OffloadingPlan 2 2),
      net.IsWellFormed ∧
      alloc ∈ net.decoupledP2FeasibleSet y0 ∧
      alloc ∈ net.continuousRelaxedP2FeasibleSet y0 ∧
      net.IsContinuousRelaxedAggFeasible alloc ∧
      0 < y0.edgeFrac 0 0 ∧
      (∃ yStar ∈ net.p1FeasibleSet alloc,
        IsMinOn (fun y ↦ net.weightedDelayDeviation alloc y)
          (net.p1FeasibleSet alloc) yStar) := by
  let net : MECNetwork 2 2 2 2 := ⟨1, 1, fun u ↦ u, fun u ↦ u, fun _ _ _ ↦ 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 2, fun m j ↦ if m = j then 0 else 1, fun _ ↦ 1,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
  let alloc : RadioComputeAlloc 2 2 2 :=
    ⟨fun u n ↦ if u = n then 1 else 0, fun u n ↦ if u = n then 1 else 0,
      fun u j ↦ if u = j then 1 else 0⟩
  let y0 : OffloadingPlan 2 2 := ⟨fun _ ↦ 1 / 2, fun u j ↦ if u = j then 1 / 2 else 0⟩
  have hNet : net.IsWellFormed := by
    refine ⟨by norm_num, by norm_num, fun _ _ _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun m j ↦ ?_, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num⟩
    dsimp only [net]
    split_ifs <;> norm_num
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
    · simp [net, alloc, sliceUsers_def, totalEdgeCpu_def, hCard k]; norm_num
    · fin_cases u <;> fin_cases j <;> simp [alloc]
  have hCont : net.IsContinuousRelaxedFeasible alloc :=
    (isDecoupledRadioComputeFeasible_iff_continuousRelaxed net alloc).mp hDec
  have hAgg : net.IsContinuousRelaxedAggFeasible alloc :=
    (isContinuousRelaxedFeasible_iff_agg net alloc).mp hCont
  have hy0 : y0 ∈ net.offloadingFeasibleSet := by
    rw [mem_offloadingFeasibleSet, isOffloadingFeasible_iff]
    refine ⟨fun u ↦ by fin_cases u <;> simp [net, y0] <;> norm_num,
      fun j ↦ by fin_cases j <;> simp [net, y0] <;> norm_num,
      fun u ↦ by fin_cases u <;> simp [y0] <;> norm_num,
      fun _ ↦ by simp [y0]; norm_num,
      fun u j ↦ by fin_cases u <;> fin_cases j <;> simp [y0] <;> norm_num⟩
  have hAllocOrig : net.IsRadioComputeFeasible alloc := hDec.toRadioComputeFeasible
  have hAct : net.IsActiveOffloadingPair alloc y0 := by
    refine ⟨fun u _ ↦ ?_, fun u j huj ↦ ?_⟩
    · exact userDataRate_pos_of_subchannelRate_pos hNet hAllocOrig
        (subchannelRate_pos_of_pos hNet hAllocOrig (n := u)
          (by simp [alloc]) (by simp [alloc]) (by simp [net]))
    · fin_cases u <;> fin_cases j <;> simp [y0, alloc] at huj ⊢
  have hActDec : net.IsActiveDecoupledPair alloc y0 :=
    (isActiveDecoupledPair_iff_active hDec y0).mpr hAct
  exact ⟨net, alloc, y0, hNet, ⟨hDec, hActDec⟩, ⟨hCont, hActDec⟩, hAgg, by simp [y0],
    exists_isMinOn_p1 net alloc ⟨y0, hy0, hAct⟩⟩

end DecompositionWitness

end Papers.arxiv_2101_03405
