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

public import Papers.arxiv_2110_09917.FiniteHorizonOptimal
public import Papers.arxiv_2110_09917.InfiniteHorizonFormulation
public import Papers.arxiv_2110_09917.TotalRewardMdp

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2110_09917.CompactActionTheorem1
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Isomorphic Markov Decision Process (`MIHRSPD`) and Stationary Optimality for `IHRSPD`

Constructs the finite-state Markov decision process `MIHRSPD` isomorphic to `IHRSPD` directly on
`PMF`, verifies transition and reward continuity, proves uniform absolute stage-reward summability
across all history-dependent randomized policies under `P.IsStrictlyRisky`, establishes the exact
total-reward correspondence between `MIHRSPD` and `IHRSPD`, derives Lemma 5 (`MIHRSPD` stationary
optimality) directly from the full compact-metric Theorem 1
(`compactAction_stationary_optimal_totalReward`) together with `.dead` absorption for nonempty
policies, and deduces Corollary 4 (existence of a stationary optimal package delivery plan for
`IHRSPD`).

## Main declarations

* `Papers.arxiv_2110_09917.MIHRSPDState`,
  `Papers.arxiv_2110_09917.planOfAction`,
  `Papers.arxiv_2110_09917.deliveredFinset`,
  `Papers.arxiv_2110_09917.mihrspdKernel`,
  `Papers.arxiv_2110_09917.mihrspdReward`: state space, canonical ratio-ordered action
  mapping, transition kernel, and reward function of `MIHRSPD`.
* `Papers.arxiv_2110_09917.mihrspdKernel_continuous`,
  `Papers.arxiv_2110_09917.mihrspdReward_continuous`,
  `Papers.arxiv_2110_09917.mihrspdKernel_alive_succ_eq`,
  `Papers.arxiv_2110_09917.mihrspd_oneStep_expectedReward_alive`: continuity and exact
  single-epoch survival and expected-reward identities.
* `Papers.arxiv_2110_09917.mihrspd_stageExpectedReward_summable`,
  `Papers.arxiv_2110_09917.actionSeqPolicy`,
  `Papers.arxiv_2110_09917.mihrspd_totalReward_eq_ihrExpectedReward`,
  `Papers.arxiv_2110_09917.mihrspd_totalReward_detStationary`: uniform stage-reward
  summability and exact `IHRSPD`/`MIHRSPD` total-reward correspondence.
* `Papers.arxiv_2110_09917.mihrspd_optimal_stationary_policy`,
  `Papers.arxiv_2110_09917.mihrspd_historyPMF_dead`,
  `Papers.arxiv_2110_09917.mihrspd_dead_absorption_of_ne_empty`,
  `Papers.arxiv_2110_09917.exists_stationary_optimal_ihrPlan`: Lemma 5 (derived from
  `compactAction_stationary_optimal_totalReward`), dead-state absorption, and Corollary 4.

## Source correspondence

Corresponds to the second half of Subsection III-B (`variants.tex` lines 158–210 and 223–239) of
`arXiv:2110.09917v1`:
* Definitions 5–7 (`variants.tex` lines 163–208, Eq. (21)):
  `MIHRSPDState`, `planOfAction`, `deliveredFinset`, `mihrspdKernel`, `mihrspdReward`,
  `mihrspd_totalReward_eq_ihrExpectedReward`.
* Lemma 5 (`variants.tex` lines 226–231): `mihrspd_optimal_stationary_policy`,
  `mihrspdKernel_continuous`, `mihrspdReward_continuous`,
  `mihrspd_dead_absorption_of_ne_empty`.
* Corollary 4 (`variants.tex` lines 233–238): `exists_stationary_optimal_ihrPlan`.

## Formalization Notes

* Lemma 5 and Corollary 4 inherit the `P.IsStrictlyRisky` ($\forall i, \rho_i < 1$) condition from
  Lemma 4 (`variants.tex` lines 121–140) for finite expected reward and stage-reward summability.
* In the proof of Lemma 5 (`variants.tex` lines 224 and 230), the source states $\mathbf{N}^\tau =
  1$ for every stationary policy; because Definition 5 tacitly fixes $p_{x_d, x_d} = 1$, choosing
  $\mathbf{a} = \mathbf{0}$ creates two positive recurrent classes ($\{x_s, x_{1,\mathbf{0}}\}$ and
  $\{x_d\}$, so $\mathbf{N}^\tau = 2$, and likewise when $\mathbf{a} \ne \mathbf{0}$ selects only
  $\rho_i = 1$ packages). Since `A = Finset ι` is finite (discrete), $\mathbf{N}^\tau$ is
  nevertheless continuous even when it takes values $1$ and $2$, allowing
  `mihrspd_optimal_stationary_policy` to be derived directly from
  `compactAction_stationary_optimal_totalReward`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2110_09917

/-! ### `MIHRSPD` State Space, Kernel, Reward, and Continuity -/

section MIHRSPDKernelAndReward

/-- State space of `MIHRSPD`: $S = \{x_s, x_d\} \cup (\{0, 1\} \times 2^{\mathcal{T}})$,
represented cleanly as `alive`, `dead`, `fail delivered`, and `succ delivered`. -/
inductive MIHRSPDState (ι : Type*) where
  | alive : MIHRSPDState ι
  | dead : MIHRSPDState ι
  | fail (delivered : Finset ι) : MIHRSPDState ι
  | succ (delivered : Finset ι) : MIHRSPDState ι

/-- Equivalence between `MIHRSPDState ι` and `Unit ⊕ Unit ⊕ (Bool × Finset ι)`. -/
def MIHRSPDState.equivSum (ι : Type*) :
    MIHRSPDState ι ≃ Unit ⊕ Unit ⊕ (Bool × Finset ι) where
  toFun
    | .alive => Sum.inl ()
    | .dead => Sum.inr (Sum.inl ())
    | .fail f => Sum.inr (Sum.inr (false, f))
    | .succ f => Sum.inr (Sum.inr (true, f))
  invFun
    | Sum.inl () => .alive
    | Sum.inr (Sum.inl ()) => .dead
    | Sum.inr (Sum.inr (false, f)) => .fail f
    | Sum.inr (Sum.inr (true, f)) => .succ f
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | ⟨_ | _, _⟩ <;> rfl

/-- Fintype instance on `MIHRSPDState ι` induced from `MIHRSPDState.equivSum`. -/
instance {ι : Type*} [Fintype ι] : Fintype (MIHRSPDState ι) :=
  Fintype.ofEquiv _ (MIHRSPDState.equivSum ι).symm

/-- Canonical ordered `EpochPlan` associated to action subset `a : Finset ι`, ordered
non-increasingly by `rewardToRiskRatio P`. -/
def planOfAction {ι : Type*} [Fintype ι] (P : PackageDeliveryProblem ι) (a : Finset ι) :
    EpochPlan ι :=
  ⟨(sortedPackages P).filter fun i ↦ @decide (i ∈ a) (Classical.propDecidable _),
    (sortedPackages_nodup P).filter _⟩

@[simp]
lemma mem_planOfAction {ι : Type*} [Fintype ι] (P : PackageDeliveryProblem ι) (a : Finset ι)
    (i : ι) :
    i ∈ (planOfAction P a).1 ↔ i ∈ a := by
  rw [planOfAction, List.mem_filter]
  simp only [mem_sortedPackages P, decide_eq_true_eq, true_and]

/-- `planOfAction P a` is ordered non-increasingly by `rewardToRiskRatio P`. -/
lemma planOfAction_pairwise {ι : Type*} [Fintype ι] (P : PackageDeliveryProblem ι) (a : Finset ι) :
    (planOfAction P a).1.Pairwise (fun x y ↦ rewardToRiskRatio P y ≤ rewardToRiskRatio P x) :=
  (sortedPackages_pairwise P).filter _

@[simp]
lemma planOfAction_empty {ι : Type*} [Fintype ι] (P : PackageDeliveryProblem ι) :
    (planOfAction P ∅).1 = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro i hi
  exact Finset.notMem_empty i ((mem_planOfAction P ∅ i).mp hi)

@[simp]
lemma planOfAction_eq_nil_iff {ι : Type*} [Fintype ι] (P : PackageDeliveryProblem ι)
    (a : Finset ι) : (planOfAction P a).1 = [] ↔ a = ∅ := by
  constructor
  · intro h
    ext i
    simp only [Finset.notMem_empty, iff_false]
    intro hi
    have him : i ∈ (planOfAction P a).1 := (mem_planOfAction P a i).mpr hi
    simp [h] at him
  · rintro rfl
    exact planOfAction_empty P

private lemma epochExpectedReward_le_orderedInsert {ι : Type*} (P : PackageDeliveryProblem ι)
    (a : ι) (l : List ι) :
    let r : ι → ι → Prop := fun x y ↦ rewardToRiskRatio P y ≤ rewardToRiskRatio P x
    epochExpectedReward P (a :: l) ≤
      epochExpectedReward P (@List.orderedInsert ι r (Classical.decRel r) a l) := by
  classical
  induction l with
  | nil => simp
  | cons b l ih =>
    dsimp only
    rw [List.orderedInsert_cons]
    split_ifs with hr
    · exact le_rfl
    · have hlt : rewardToRiskRatio P a < rewardToRiskRatio P b := lt_of_not_ge hr
      have hcross := (rewardToRiskRatio_lt_iff_cross P a b).mp hlt
      have hswap := epochValue_swap_adjacent P 0 [] a b l
      simp only [List.nil_append, epochValue_zero, epochSurvProb_nil, one_mul] at hswap
      have h1 : epochExpectedReward P (a :: b :: l) ≤ epochExpectedReward P (b :: a :: l) := by
        linarith
      have h2 : epochExpectedReward P (b :: a :: l) ≤
          epochExpectedReward P (b :: @List.orderedInsert ι
            (fun x y ↦ rewardToRiskRatio P y ≤ rewardToRiskRatio P x)
            (Classical.decRel _) a l) := by
        rw [epochExpectedReward_cons P b (a :: l), epochExpectedReward_cons P b _]
        exact add_le_add_right (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) _
      exact h1.trans h2

private lemma epochExpectedReward_le_insertionSort {ι : Type*} (P : PackageDeliveryProblem ι)
    (l : List ι) :
    let r : ι → ι → Prop := fun x y ↦ rewardToRiskRatio P y ≤ rewardToRiskRatio P x
    epochExpectedReward P l ≤
      epochExpectedReward P (@List.insertionSort ι r (Classical.decRel r) l) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    dsimp only
    rw [List.insertionSort_cons]
    have h1 : epochExpectedReward P (a :: l) ≤
        epochExpectedReward P (a :: @List.insertionSort ι
          (fun x y ↦ rewardToRiskRatio P y ≤ rewardToRiskRatio P x) (Classical.decRel _) l) := by
      rw [epochExpectedReward_cons, epochExpectedReward_cons]
      exact add_le_add_right (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) _
    exact h1.trans (epochExpectedReward_le_orderedInsert P a _)

/-- Replacing any epoch plan `C` with `planOfAction P (C.1.toFinset)` preserves survival
probability and never decreases `epochExpectedReward`. -/
theorem epochSurvProb_planOfAction_eq_and_expectedReward_le {ι : Type*} [Fintype ι]
    (P : PackageDeliveryProblem ι) (C : EpochPlan ι) :
    let a : Finset ι := @List.toFinset ι (Classical.decEq ι) C.1
    epochSurvProb P (planOfAction P a).1 = epochSurvProb P C.1 ∧
      epochExpectedReward P C.1 ≤ epochExpectedReward P (planOfAction P a).1 := by
  classical
  let a : Finset ι := @List.toFinset ι (Classical.decEq ι) C.1
  let r : ι → ι → Prop := fun x y ↦ rewardToRiskRatio P y ≤ rewardToRiskRatio P x
  let Csort : List ι := @List.insertionSort ι r (Classical.decRel r) C.1
  have hperm_sort : List.Perm Csort C.1 := @List.perm_insertionSort ι r (Classical.decRel r) C.1
  have hperm_act : List.Perm Csort (planOfAction P a).1 := by
    refine (List.perm_ext_iff_of_nodup (hperm_sort.nodup_iff.mpr C.2)
      (planOfAction P a).2).mpr fun i ↦ ?_
    simp [Csort, a, List.mem_toFinset]
  have hsurv : epochSurvProb P (planOfAction P a).1 = epochSurvProb P C.1 :=
    epochSurvProb_perm P (hperm_act.symm.trans hperm_sort)
  have htot : Std.Total r := ⟨fun x y ↦ le_total (rewardToRiskRatio P y) (rewardToRiskRatio P x)⟩
  have htrans : IsTrans ι r := ⟨fun _ _ _ h1 h2 ↦ h2.trans h1⟩
  have hsort_pw : Csort.Pairwise r := @List.pairwise_insertionSort ι r (Classical.decRel r)
    htot htrans C.1
  have heq_val : epochExpectedReward P Csort = epochExpectedReward P (planOfAction P a).1 := by
    simpa [epochValue_zero] using
      epochValue_perm_of_pairwise P 0 hperm_act hsort_pw (planOfAction_pairwise P a)
  exact ⟨hsurv, (epochExpectedReward_le_insertionSort P C.1).trans_eq heq_val⟩

/-- Subset of packages delivered before failure outcome `o : Option (Fin C.length × Bool)`. -/
def deliveredFinset {ι : Type*} (C : List ι) : Option (Fin C.length × Bool) → Finset ι
  | none => @List.toFinset ι (Classical.decEq ι) C
  | some (j, false) => @List.toFinset ι (Classical.decEq ι) (C.take j.1)
  | some (j, true) => @List.toFinset ι (Classical.decEq ι) (C.take (j.1 + 1))

private lemma sum_take_toFinset_eq {ι : Type*} (P : PackageDeliveryProblem ι) :
    ∀ (C : List ι), C.Nodup → ∀ (n : ℕ),
      (∑ i ∈ @List.toFinset ι (Classical.decEq ι) (C.take n), P.reward i) =
        ∑ k : Fin C.length, if k.1 < n then P.reward C[k] else 0
  | [], _, _ => by simp
  | x :: xs, hnodup, 0 => by simp
  | x :: xs, hnodup, n + 1 => by
    classical
    obtain ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnodup
    have hnot_take : x ∉ (xs.take n).toFinset := by
      simp only [List.mem_toFinset]
      exact fun h ↦ hxnot (List.mem_of_mem_take h)
    have htoFinset_cons : @List.toFinset ι (Classical.decEq ι) ((x :: xs).take (n + 1)) =
        insert x (xs.take n).toFinset := by
      ext y
      simp [List.take_succ_cons, List.mem_toFinset]
    rw [htoFinset_cons, Finset.sum_insert hnot_take]
    have hrhs :
        (∑ k : Fin (x :: xs).length, if k.1 < n + 1 then P.reward (x :: xs)[k] else 0) =
          P.reward x + ∑ k : Fin xs.length, if k.1 < n then P.reward xs[k] else 0 := by
      change (∑ k : Fin (xs.length + 1), if k.1 < n + 1 then P.reward (x :: xs)[k] else 0) = _
      rw [Fin.sum_univ_succ]
      simp
    rw [hrhs]
    congr 1
    simpa [List.mem_toFinset] using sum_take_toFinset_eq P xs hxs n

private lemma sum_deliveredFinset_eq {ι : Type*} (P : PackageDeliveryProblem ι)
    {C : List ι} (hC : C.Nodup) (o : Option (Fin C.length × Bool)) :
    (∑ i ∈ deliveredFinset C o, P.reward i) - (if o.isSome then P.failureCost else 0) =
      epochRealizedReward P C o := by
  cases o with
  | none =>
    simp only [deliveredFinset, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, sub_zero]
    rw [epochRealizedReward_none]
    have htake : C = C.take C.length := (List.take_length).symm
    nth_rw 1 [htake]
    rw [sum_take_toFinset_eq P C hC C.length]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [k.isLt]
  | some p =>
    rcases p with ⟨j, false | true⟩
    · simp only [deliveredFinset, Option.isSome_some, ↓reduceIte]
      rw [epochRealizedReward_some_false, sum_take_toFinset_eq P C hC j.1]
      rfl
    · simp only [deliveredFinset, Option.isSome_some, ↓reduceIte]
      rw [epochRealizedReward_some_true, sum_take_toFinset_eq P C hC (j.1 + 1)]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp

/-- Transition probability kernel for `MIHRSPD`. -/
def mihrspdKernel {ι : Type*} [Fintype ι] (P : PackageDeliveryProblem ι) :
    MIHRSPDState ι → Finset ι → PMF (MIHRSPDState ι)
  | .alive, a =>
    let C := planOfAction P a
    (epochExecPMF P C.1).map fun o ↦
      match o with
      | none => .succ a
      | some p => .fail (deliveredFinset C.1 (some p))
  | .dead, _ => PMF.pure .dead
  | .fail _, _ => PMF.pure .dead
  | .succ _, _ => PMF.pure .alive

/-- Reward function for `MIHRSPD`. -/
def mihrspdReward {ι : Type*} (P : PackageDeliveryProblem ι) :
    MIHRSPDState ι → Finset ι → ℝ
  | .alive, _ => 0
  | .dead, _ => 0
  | .fail f, _ => (∑ i ∈ f, P.reward i) - P.failureCost
  | .succ f, _ => ∑ i ∈ f, P.reward i

/-- From `.dead`, `mihrspdKernel` transitions deterministically back to `.dead`. -/
lemma mihrspdKernel_dead {ι : Type*} [Fintype ι] (P : PackageDeliveryProblem ι) (a : Finset ι) :
    mihrspdKernel P .dead a = PMF.pure .dead := by rfl

/-- From `.fail f`, `mihrspdKernel` transitions deterministically to `.dead`. -/
lemma mihrspdKernel_fail {ι : Type*} [Fintype ι] (P : PackageDeliveryProblem ι) (f a : Finset ι) :
    mihrspdKernel P (.fail f) a = PMF.pure .dead := by rfl

/-- From `.succ f`, `mihrspdKernel` returns deterministically to `.alive`. -/
lemma mihrspdKernel_succ {ι : Type*} [Fintype ι] (P : PackageDeliveryProblem ι) (f a : Finset ι) :
    mihrspdKernel P (.succ f) a = PMF.pure .alive := by rfl

/-- Choosing the empty action `∅` from `.alive` transitions deterministically to `.succ ∅`. -/
lemma mihrspdKernel_alive_empty {ι : Type*} [Fintype ι] (P : PackageDeliveryProblem ι) :
    mihrspdKernel P .alive ∅ = PMF.pure (.succ ∅) := by
  ext s
  rw [mihrspdKernel, PMF.map_apply]
  have hnone_only : ∀ o : Option (Fin (planOfAction P ∅).1.length × Bool), o = none := by
    rintro (rfl | ⟨j, _⟩)
    · rfl
    · have hlt := j.isLt
      simp [planOfAction_empty] at hlt
  rw [tsum_eq_single none (fun o ho ↦ absurd (hnone_only o) ho)]
  have h1 : epochExecPMF P (planOfAction P ∅).1 none = 1 := by
    rw [← ENNReal.toReal_eq_one_iff, epochExecPMF_survProb_eq, planOfAction_empty,
      epochSurvProb_nil]
  simp [h1, PMF.pure_apply]

/-- At `.alive`, `mihrspdReward` is identically `0`. -/
lemma mihrspdReward_alive {ι : Type*} (P : PackageDeliveryProblem ι) (a : Finset ι) :
    mihrspdReward P .alive a = 0 := by rfl

/-- At `.dead`, `mihrspdReward` is identically `0`. -/
lemma mihrspdReward_dead {ι : Type*} (P : PackageDeliveryProblem ι) (a : Finset ι) :
    mihrspdReward P .dead a = 0 := by rfl

/-- In `MIHRSPD`, transitions depend continuously on the action `a : Finset ι` (for any discrete
topology on the finite action set `Finset ι`). -/
theorem mihrspdKernel_continuous {ι : Type*} [Fintype ι] [TopologicalSpace (Finset ι)]
    [DiscreteTopology (Finset ι)] (P : PackageDeliveryProblem ι) (x y : MIHRSPDState ι) :
    Continuous fun a : Finset ι ↦ (mihrspdKernel P x a y).toReal :=
  show Continuous fun a : Finset ι ↦ (mihrspdKernel P x a y).toReal from
    continuous_of_discreteTopology

/-- In `MIHRSPD`, rewards depend continuously on the action `a : Finset ι`. -/
theorem mihrspdReward_continuous {ι : Type*} [TopologicalSpace (Finset ι)]
    [DiscreteTopology (Finset ι)] (P : PackageDeliveryProblem ι) (x : MIHRSPDState ι) :
    Continuous fun a : Finset ι ↦ mihrspdReward P x a :=
  show Continuous fun a : Finset ι ↦ mihrspdReward P x a from continuous_of_discreteTopology

private lemma sum_pmf_map_toReal {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (g : α → β)
    (f : β → ℝ) :
    ∑ b : β, ((p.map g) b).toReal * f b = ∑ a : α, (p a).toReal * f (g a) := by
  classical
  have hterm : ∀ b : β, ((p.map g) b).toReal = ∑ a : α, if g a = b then (p a).toReal else 0 := by
    intro b
    rw [PMF.map_apply, tsum_fintype]
    have hite : ∀ a : α, (if b = g a then p a else 0) = if g a = b then p a else 0 := fun a ↦ by
      simp [eq_comm]
    simp_rw [hite]
    rw [ENNReal.toReal_sum fun a _ ↦ by split_ifs <;> simp [p.apply_ne_top a]]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp

/-- Probability that one epoch from `.alive` under action `a` survives to `.succ a` equals
`epochSurvProb P (planOfAction P a).1`. -/
theorem mihrspdKernel_alive_succ_eq {ι : Type*} [Fintype ι] (P : PackageDeliveryProblem ι)
    (a : Finset ι) :
    (mihrspdKernel P .alive a (.succ a)).toReal = epochSurvProb P (planOfAction P a).1 := by
  classical
  rw [mihrspdKernel, PMF.map_apply]
  let C := planOfAction P a
  have hsingle : (∑' o : Option (Fin C.1.length × Bool),
      if MIHRSPDState.succ a =
          (match o with
          | none => .succ a
          | some p => .fail (deliveredFinset C.1 (some p))) then
        epochExecPMF P C.1 o
      else 0) = epochExecPMF P C.1 none := by
    refine (tsum_eq_single none fun o ho ↦ ?_).trans (by simp)
    cases o with
    | none => exact absurd rfl ho
    | some p => simp
  rw [hsingle, epochExecPMF_survProb_eq]

/-- One-step expected reward from `.alive` under action `a` equals
`epochExpectedReward P (planOfAction P a).1`. -/
theorem mihrspd_oneStep_expectedReward_alive {ι : Type*} [Fintype ι]
    (P : PackageDeliveryProblem ι) (a b : Finset ι) :
    ∑ s' : MIHRSPDState ι, (mihrspdKernel P .alive a s').toReal * mihrspdReward P s' b =
      epochExpectedReward P (planOfAction P a).1 := by
  classical
  rw [mihrspdKernel, sum_pmf_map_toReal, ← epochExecPMF_expectedReward_eq P (planOfAction P a).1]
  refine Finset.sum_congr rfl fun o _ ↦ congr_arg _ ?_
  cases o with
  | none =>
    have hnone := sum_deliveredFinset_eq P (planOfAction P a).2 none
    simp only [deliveredFinset, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      sub_zero] at hnone
    have heq_set : a = @List.toFinset ι (Classical.decEq ι) (planOfAction P a).1 := by
      ext i
      simp [List.mem_toFinset]
    simpa [mihrspdReward, ← heq_set] using hnone
  | some p =>
    exact sum_deliveredFinset_eq P (planOfAction P a).2 (some p)

end MIHRSPDKernelAndReward

/-! ### `MIHRSPD` Summability, Isomorphism, Lemma 5, and Corollary 4 -/

section MIHRSPDIsomorphism

private def mihrspdIsActive {ι : Type*} : MIHRSPDState ι → Bool
  | .alive => true
  | .succ _ => true
  | .dead => false
  | .fail _ => false

private lemma abs_mihrspdReward_le {ι : Type*} [Fintype ι] (P : PackageDeliveryProblem ι)
    (s : MIHRSPDState ι) (a : Finset ι) :
    |mihrspdReward P s a| ≤ (∑ i : ι, P.reward i) + P.failureCost := by
  have hsum_le : ∀ f : Finset ι, ∑ i ∈ f, P.reward i ≤ ∑ i : ι, P.reward i := fun f ↦
    Finset.sum_le_univ_sum_of_nonneg fun i ↦ (P.reward_pos i).le
  have hf_nn : ∀ f : Finset ι, 0 ≤ ∑ i ∈ f, P.reward i := fun f ↦
    Finset.sum_nonneg fun i _ ↦ (P.reward_pos i).le
  cases s with
  | alive =>
    simp only [mihrspdReward, abs_zero]
    exact add_nonneg (Finset.sum_nonneg fun i _ ↦ (P.reward_pos i).le) P.failureCost_nonneg
  | dead =>
    simp only [mihrspdReward, abs_zero]
    exact add_nonneg (Finset.sum_nonneg fun i _ ↦ (P.reward_pos i).le) P.failureCost_nonneg
  | fail f =>
    rw [mihrspdReward, abs_le]
    have h1 := hsum_le f
    have h2 := hf_nn f
    have hθ := P.failureCost_nonneg
    constructor <;> linarith
  | succ f =>
    rw [mihrspdReward, abs_of_nonneg (hf_nn f)]
    exact (hsum_le f).trans (le_add_of_nonneg_right P.failureCost_nonneg)

private lemma mihrspdKernel_active_prob {ι : Type*} [Fintype ι] (P : PackageDeliveryProblem ι)
    (s : MIHRSPDState ι) (a : Finset ι) :
    (∑ s' : MIHRSPDState ι,
        (mihrspdKernel P s a s').toReal * (if mihrspdIsActive s' then (1 : ℝ) else 0)) =
      match s with
      | .alive => epochSurvProb P (planOfAction P a).1
      | .succ _ => 1
      | .dead => 0
      | .fail _ => 0 := by
  classical
  cases s with
  | alive =>
    rw [mihrspdKernel, sum_pmf_map_toReal, Finset.sum_eq_single none]
    · simp [mihrspdIsActive, epochExecPMF_survProb_eq]
    · intro o _ ho
      cases o with
      | none => exact absurd rfl ho
      | some p => simp [mihrspdIsActive]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  | dead => simp [mihrspdKernel_dead, PMF.pure_apply, apply_ite ENNReal.toReal, mihrspdIsActive]
  | fail f => simp [mihrspdKernel_fail, PMF.pure_apply, apply_ite ENNReal.toReal, mihrspdIsActive]
  | succ f => simp [mihrspdKernel_succ, PMF.pure_apply, apply_ite ENNReal.toReal, mihrspdIsActive]

private lemma sum_pmf_bind_toReal_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → PMF β) (g : β → ℝ) :
    ∑ b : β, ((p.bind f) b).toReal * g b =
      ∑ a : α, (p a).toReal * ∑ b : β, (f a b).toReal * g b := by
  have hterm : ∀ b : β, ((p.bind f) b).toReal = ∑ a : α, (p a).toReal * (f a b).toReal := by
    intro b
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((f a).apply_ne_top b)]
    exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  simp_rw [hterm, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sum_historyPMF_succ_last {S A : Type*} [Fintype S] [Fintype A]
    (K : S → A → PMF S) (π : (t : ℕ) → (Fin (t + 1) → S) → PMF A) (x : S) (t : ℕ)
    (g : S → ℝ) :
    ∑ h' : Fin (t + 2) → S,
        (historyPMF K π x (t + 1) h').toReal * g (h' (Fin.last (t + 1))) =
      ∑ h : Fin (t + 1) → S, (historyPMF K π x t h).toReal *
        ∑ a : A, (π t h a).toReal * ∑ y : S, (K (h (Fin.last t)) a y).toReal * g y := by
  classical
  rw [historyPMF_succ, sum_pmf_bind_toReal_mul]
  refine Finset.sum_congr rfl fun h _ ↦ congr_arg _ ?_
  rw [sum_pmf_bind_toReal_mul]
  refine Finset.sum_congr rfl fun a _ ↦ congr_arg _ ?_
  rw [sum_pmf_bind_toReal_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_eq_single (Fin.snoc (α := fun _ ↦ S) h y)]
  · simp [PMF.pure_apply, Fin.snoc_last]
  · intro h' _ hh'
    simp [PMF.pure_apply, hh']
  · intro hm
    exact absurd (Finset.mem_univ _) hm

private lemma mihrspdReward_eq_empty {ι : Type*} (P : PackageDeliveryProblem ι)
    (s : MIHRSPDState ι) (a : Finset ι) :
    mihrspdReward P s a = mihrspdReward P s ∅ := by
  cases s <;> rfl

private lemma mihrspd_stageExpectedReward_succ {ι : Type*} [Fintype ι]
    (P : PackageDeliveryProblem ι)
    (π : (t : ℕ) → (Fin (t + 1) → MIHRSPDState ι) → PMF (Finset ι))
    (x : MIHRSPDState ι) (t : ℕ) :
    stageExpectedReward (mihrspdKernel P) (mihrspdReward P) π x (t + 1) =
      ∑ h : Fin (t + 1) → MIHRSPDState ι, (historyPMF (mihrspdKernel P) π x t h).toReal *
        ∑ a : Finset ι, (π t h a).toReal *
          ∑ s' : MIHRSPDState ι,
            (mihrspdKernel P (h (Fin.last t)) a s').toReal * mihrspdReward P s' ∅ := by
  classical
  rw [stageExpectedReward_def]
  have hinner : ∀ h' : Fin (t + 2) → MIHRSPDState ι,
      ∑ b : Finset ι, (π (t + 1) h' b).toReal * mihrspdReward P (h' (Fin.last (t + 1))) b =
        mihrspdReward P (h' (Fin.last (t + 1))) ∅ := fun h' ↦ by
    simp_rw [mihrspdReward_eq_empty P _ _, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  simp_rw [hinner]
  exact sum_historyPMF_succ_last (mihrspdKernel P) π x t (fun s' ↦ mihrspdReward P s' ∅)

private lemma mihrspd_oneStep_expectedReward_eq_zero {ι : Type*} [Fintype ι]
    (P : PackageDeliveryProblem ι) {s : MIHRSPDState ι} {a : Finset ι}
    (h : s ≠ .alive ∨ a = ∅) :
    ∑ s' : MIHRSPDState ι, (mihrspdKernel P s a s').toReal * mihrspdReward P s' ∅ = 0 := by
  classical
  cases s with
  | alive =>
    have ha : a = ∅ := h.resolve_left (fun hc ↦ hc rfl)
    subst ha
    rw [mihrspdKernel_alive_empty]
    simp [PMF.pure_apply, apply_ite ENNReal.toReal, mihrspdReward]
  | dead => simp [mihrspdKernel_dead, PMF.pure_apply, apply_ite ENNReal.toReal, mihrspdReward]
  | fail f => simp [mihrspdKernel_fail, PMF.pure_apply, apply_ite ENNReal.toReal, mihrspdReward]
  | succ f => simp [mihrspdKernel_succ, PMF.pure_apply, apply_ite ENNReal.toReal, mihrspdReward]

private def mihrspdStageAbs {ι : Type*} [Fintype ι] (P : PackageDeliveryProblem ι)
    (π : (t : ℕ) → (Fin (t + 1) → MIHRSPDState ι) → PMF (Finset ι))
    (x : MIHRSPDState ι) (t : ℕ) : ℝ :=
  ∑ h : Fin (t + 1) → MIHRSPDState ι, (historyPMF (mihrspdKernel P) π x t h).toReal *
    ∑ a : Finset ι, (π t h a).toReal * |mihrspdReward P (h (Fin.last t)) a|

private lemma mihrspdStageAbs_nonneg {ι : Type*} [Fintype ι] (P : PackageDeliveryProblem ι)
    (π : (t : ℕ) → (Fin (t + 1) → MIHRSPDState ι) → PMF (Finset ι))
    (x : MIHRSPDState ι) (t : ℕ) :
    0 ≤ mihrspdStageAbs P π x t :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))

private lemma abs_stageExpectedReward_le_mihrspdStageAbs {ι : Type*} [Fintype ι]
    (P : PackageDeliveryProblem ι)
    (π : (t : ℕ) → (Fin (t + 1) → MIHRSPDState ι) → PMF (Finset ι))
    (x : MIHRSPDState ι) (t : ℕ) :
    |stageExpectedReward (mihrspdKernel P) (mihrspdReward P) π x t| ≤ mihrspdStageAbs P π x t := by
  rw [stageExpectedReward_def, mihrspdStageAbs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]

private lemma mihrspdStageAbs_succ {ι : Type*} [Fintype ι] (P : PackageDeliveryProblem ι)
    (π : (t : ℕ) → (Fin (t + 1) → MIHRSPDState ι) → PMF (Finset ι))
    (x : MIHRSPDState ι) (t : ℕ) :
    mihrspdStageAbs P π x (t + 1) =
      ∑ h : Fin (t + 1) → MIHRSPDState ι, (historyPMF (mihrspdKernel P) π x t h).toReal *
        ∑ a : Finset ι, (π t h a).toReal *
          ∑ s' : MIHRSPDState ι,
            (mihrspdKernel P (h (Fin.last t)) a s').toReal * |mihrspdReward P s' ∅| := by
  classical
  rw [mihrspdStageAbs]
  have hinner : ∀ h' : Fin (t + 2) → MIHRSPDState ι,
      ∑ b : Finset ι, (π (t + 1) h' b).toReal * |mihrspdReward P (h' (Fin.last (t + 1))) b| =
        |mihrspdReward P (h' (Fin.last (t + 1))) ∅| := fun h' ↦ by
    simp_rw [mihrspdReward_eq_empty P _ _, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  simp_rw [hinner]
  exact sum_historyPMF_succ_last (mihrspdKernel P) π x t (fun s' ↦ |mihrspdReward P s' ∅|)

private lemma mihrspd_oneStep_absReward_eq_zero {ι : Type*} [Fintype ι]
    (P : PackageDeliveryProblem ι) {s : MIHRSPDState ι} {a : Finset ι}
    (h : s ≠ .alive ∨ a = ∅) :
    ∑ s' : MIHRSPDState ι, (mihrspdKernel P s a s').toReal * |mihrspdReward P s' ∅| = 0 := by
  classical
  cases s with
  | alive =>
    have ha : a = ∅ := h.resolve_left (fun hc ↦ hc rfl)
    subst ha
    rw [mihrspdKernel_alive_empty]
    simp [PMF.pure_apply, apply_ite ENNReal.toReal, mihrspdReward]
  | dead => simp [mihrspdKernel_dead, PMF.pure_apply, apply_ite ENNReal.toReal, mihrspdReward]
  | fail f => simp [mihrspdKernel_fail, PMF.pure_apply, apply_ite ENNReal.toReal, mihrspdReward]
  | succ f => simp [mihrspdKernel_succ, PMF.pure_apply, apply_ite ENNReal.toReal, mihrspdReward]

private lemma mihrspdStageAbs_summable {ι : Type*} [Fintype ι]
    (P : PackageDeliveryProblem ι) (hP : P.IsStrictlyRisky)
    (x : MIHRSPDState ι) (π : (t : ℕ) → (Fin (t + 1) → MIHRSPDState ι) → PMF (Finset ι)) :
    Summable fun t : ℕ ↦ mihrspdStageAbs P π x t := by
  classical
  by_cases hne : Nonempty ι
  · obtain ⟨hρ₀, hρ₁⟩ := max_survProb_sq_lt_one P hP
    set ρ := Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ P.survProb i ^ 2)
    set B := (∑ i : ι, P.reward i) + P.failureCost
    have hB₀ : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun i _ ↦ (P.reward_pos i).le)
      P.failureCost_nonneg
    let u : ℕ → ℝ := fun t ↦
      ∑ h : Fin (t + 1) → MIHRSPDState ι,
        if mihrspdIsActive (h (Fin.last t)) then
          (historyPMF (mihrspdKernel P) π x t h).toReal
        else 0
    let q : ℕ → ℝ := fun t ↦
      ∑ h : Fin (t + 1) → MIHRSPDState ι,
        if h (Fin.last t) = .alive then
          (historyPMF (mihrspdKernel P) π x t h).toReal *
            ∑ a : Finset ι, if a ≠ ∅ then (π t h a).toReal else 0
        else 0
    have hu_nonneg : ∀ t, 0 ≤ u t := fun t ↦ Finset.sum_nonneg fun h _ ↦ by
      split_ifs <;> simp
    have hu_le_one : ∀ t, u t ≤ 1 := fun t ↦ by
      calc
        u t ≤ ∑ h : Fin (t + 1) → MIHRSPDState ι, (historyPMF (mihrspdKernel P) π x t h).toReal :=
          Finset.sum_le_sum fun h _ ↦ by split_ifs <;> simp
        _ = 1 := PMF.sum_toReal_eq_one _
    have hu_step : ∀ t : ℕ, u (t + 1) ≤ u t - (1 - ρ) * q t := fun t ↦ by
      have hu_succ_eq : u (t + 1) =
          ∑ h : Fin (t + 1) → MIHRSPDState ι, (historyPMF (mihrspdKernel P) π x t h).toReal *
            ∑ a : Finset ι, (π t h a).toReal *
              (match h (Fin.last t) with
               | .alive => epochSurvProb P (planOfAction P a).1
               | .succ _ => 1
               | .dead => 0
               | .fail _ => 0) := by
        have hu_rew : u (t + 1) =
            ∑ h' : Fin (t + 2) → MIHRSPDState ι,
              (historyPMF (mihrspdKernel P) π x (t + 1) h').toReal *
                (if mihrspdIsActive (h' (Fin.last (t + 1))) then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun h' _ ↦ ?_
          split_ifs <;> simp
        rw [hu_rew, sum_historyPMF_succ_last _ _ _ _
          (fun s' ↦ if mihrspdIsActive s' then (1 : ℝ) else 0)]
        refine Finset.sum_congr rfl fun h _ ↦ congr_arg _ ?_
        refine Finset.sum_congr rfl fun a _ ↦ congr_arg _ ?_
        exact mihrspdKernel_active_prob P (h (Fin.last t)) a
      rw [hu_succ_eq]
      have hterm_le : ∀ h : Fin (t + 1) → MIHRSPDState ι,
          (historyPMF (mihrspdKernel P) π x t h).toReal *
            ∑ a : Finset ι, (π t h a).toReal *
              (match h (Fin.last t) with
               | .alive => epochSurvProb P (planOfAction P a).1
               | .succ _ => 1
               | .dead => 0
               | .fail _ => 0) ≤
          (if mihrspdIsActive (h (Fin.last t)) then
            (historyPMF (mihrspdKernel P) π x t h).toReal else 0) -
            (1 - ρ) * (if h (Fin.last t) = .alive then
              (historyPMF (mihrspdKernel P) π x t h).toReal *
                ∑ a : Finset ι, if a ≠ ∅ then (π t h a).toReal else 0 else 0) := fun h ↦ by
        cases hs : h (Fin.last t)
        · simp only [↓reduceIte, mihrspdIsActive]
          have hsum_a : ∑ a : Finset ι, (π t h a).toReal * epochSurvProb P (planOfAction P a).1 ≤
              1 - (1 - ρ) * ∑ a : Finset ι, if a ≠ ∅ then (π t h a).toReal else 0 := by
            have htot : (∑ a : Finset ι, (π t h a).toReal) = 1 := PMF.sum_toReal_eq_one _
            have hle_a : ∀ a : Finset ι, (π t h a).toReal * epochSurvProb P (planOfAction P a).1 ≤
                (π t h a).toReal - (1 - ρ) * (if a ≠ ∅ then (π t h a).toReal else 0) := fun a ↦ by
              by_cases ha : a = ∅
              · simp [ha]
              · have hne_nil : (planOfAction P a).1 ≠ [] := fun hnil ↦
                  ha ((planOfAction_eq_nil_iff P a).mp hnil)
                have hle_ρ := epochSurvProb_le_max_sq_of_ne_nil P hne_nil
                simp only [ne_eq, ha, not_false_eq_true, ↓reduceIte]
                have hpa : 0 ≤ (π t h a).toReal := ENNReal.toReal_nonneg
                nlinarith
            calc
              ∑ a : Finset ι, (π t h a).toReal * epochSurvProb P (planOfAction P a).1
                ≤ ∑ a : Finset ι,
                    ((π t h a).toReal - (1 - ρ) * (if a ≠ ∅ then (π t h a).toReal else 0)) :=
                  Finset.sum_le_sum fun a _ ↦ hle_a a
              _ = 1 - (1 - ρ) * ∑ a : Finset ι, if a ≠ ∅ then (π t h a).toReal else 0 := by
                  rw [Finset.sum_sub_distrib, Finset.mul_sum, htot]
          calc
            (historyPMF (mihrspdKernel P) π x t h).toReal *
                ∑ a : Finset ι, (π t h a).toReal * epochSurvProb P (planOfAction P a).1
              ≤ (historyPMF (mihrspdKernel P) π x t h).toReal *
                  (1 - (1 - ρ) * ∑ a : Finset ι, if a ≠ ∅ then (π t h a).toReal else 0) :=
                mul_le_mul_of_nonneg_left hsum_a ENNReal.toReal_nonneg
            _ = _ := by ring
        · simp [mihrspdIsActive]
        · simp [mihrspdIsActive]
        · simp [mihrspdIsActive, PMF.sum_toReal_eq_one]
      calc
        _ ≤ ∑ h : Fin (t + 1) → MIHRSPDState ι,
              ((if mihrspdIsActive (h (Fin.last t)) then
                (historyPMF (mihrspdKernel P) π x t h).toReal else 0) -
                (1 - ρ) * (if h (Fin.last t) = .alive then
                  (historyPMF (mihrspdKernel P) π x t h).toReal *
                    ∑ a : Finset ι, if a ≠ ∅ then (π t h a).toReal else 0 else 0)) :=
            Finset.sum_le_sum fun h _ ↦ hterm_le h
        _ = u t - (1 - ρ) * q t := by
            rw [Finset.sum_sub_distrib, Finset.mul_sum]
    have hstage_le : ∀ t : ℕ, mihrspdStageAbs P π x (t + 1) ≤ B * q t := fun t ↦ by
      rw [mihrspdStageAbs_succ]
      have hbound_h : ∀ h : Fin (t + 1) → MIHRSPDState ι,
          (historyPMF (mihrspdKernel P) π x t h).toReal *
              ∑ a : Finset ι, (π t h a).toReal *
                ∑ s' : MIHRSPDState ι,
                  (mihrspdKernel P (h (Fin.last t)) a s').toReal * |mihrspdReward P s' ∅| ≤
            B * (if h (Fin.last t) = .alive then
              (historyPMF (mihrspdKernel P) π x t h).toReal *
                ∑ a : Finset ι, if a ≠ ∅ then (π t h a).toReal else 0 else 0) := fun h ↦ by
        by_cases hal : h (Fin.last t) = .alive
        · simp only [hal, ↓reduceIte]
          have ha_bound : ∑ a : Finset ι, (π t h a).toReal *
              ∑ s' : MIHRSPDState ι,
                (mihrspdKernel P .alive a s').toReal * |mihrspdReward P s' ∅| ≤
              B * ∑ a : Finset ι, if a ≠ ∅ then (π t h a).toReal else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun a _ ↦ ?_
            by_cases ha : a = ∅
            · have hz := mihrspd_oneStep_absReward_eq_zero P (s := .alive) (Or.inr ha)
              rw [ha] at hz
              rw [ha, hz, mul_zero]
              simp
            · simp only [ne_eq, ha, not_false_eq_true, ↓reduceIte]
              have hstep_B : ∑ s' : MIHRSPDState ι,
                  (mihrspdKernel P .alive a s').toReal * |mihrspdReward P s' ∅| ≤ B := by
                calc
                  ∑ s' : MIHRSPDState ι,
                      (mihrspdKernel P .alive a s').toReal * |mihrspdReward P s' ∅|
                    ≤ ∑ s' : MIHRSPDState ι, (mihrspdKernel P .alive a s').toReal * B :=
                      Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
                        (abs_mihrspdReward_le P s' ∅) ENNReal.toReal_nonneg
                  _ = B := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
              calc
                (π t h a).toReal * ∑ s' : MIHRSPDState ι,
                    (mihrspdKernel P .alive a s').toReal * |mihrspdReward P s' ∅|
                  ≤ (π t h a).toReal * B :=
                    mul_le_mul_of_nonneg_left hstep_B ENNReal.toReal_nonneg
                _ = B * (π t h a).toReal := mul_comm _ _
          calc
            (historyPMF (mihrspdKernel P) π x t h).toReal * ∑ a : Finset ι, (π t h a).toReal *
                ∑ s' : MIHRSPDState ι,
                  (mihrspdKernel P .alive a s').toReal * |mihrspdReward P s' ∅|
              ≤ (historyPMF (mihrspdKernel P) π x t h).toReal *
                  (B * ∑ a : Finset ι, if a ≠ ∅ then (π t h a).toReal else 0) :=
                mul_le_mul_of_nonneg_left ha_bound ENNReal.toReal_nonneg
            _ = _ := by ring
        · have hz_a : ∀ a : Finset ι, ∑ s' : MIHRSPDState ι,
              (mihrspdKernel P (h (Fin.last t)) a s').toReal * |mihrspdReward P s' ∅| = 0 :=
            fun a ↦ mihrspd_oneStep_absReward_eq_zero P (Or.inl hal)
          simp [hal, hz_a]
      calc
        _ ≤ ∑ h : Fin (t + 1) → MIHRSPDState ι,
              B * (if h (Fin.last t) = .alive then
                (historyPMF (mihrspdKernel P) π x t h).toReal *
                  ∑ a : Finset ι, if a ≠ ∅ then (π t h a).toReal else 0 else 0) :=
            Finset.sum_le_sum fun h _ ↦ hbound_h h
        _ = B * q t := by rw [← Finset.mul_sum]
    have hq_sum_le : ∀ N : ℕ, ∑ t ∈ Finset.range N, q t ≤ 1 / (1 - ρ) := fun N ↦ by
      have htel : (1 - ρ) * ∑ t ∈ Finset.range N, q t ≤ 1 := by
        rw [Finset.mul_sum]
        calc
          ∑ t ∈ Finset.range N, (1 - ρ) * q t ≤ ∑ t ∈ Finset.range N, (u t - u (t + 1)) :=
            Finset.sum_le_sum fun t _ ↦ by linarith [hu_step t]
          _ = u 0 - u N := Finset.sum_range_sub' u N
          _ ≤ 1 := by linarith [hu_le_one 0, hu_nonneg N]
      exact (le_div_iff₀' (sub_pos.mpr hρ₁)).mpr htel
    have hshift_summ : Summable fun t : ℕ ↦ mihrspdStageAbs P π x (t + 1) := by
      refine summable_of_sum_range_le (c := B * (1 / (1 - ρ)))
        (fun t ↦ mihrspdStageAbs_nonneg P π x (t + 1)) fun N ↦ ?_
      calc
        ∑ t ∈ Finset.range N, mihrspdStageAbs P π x (t + 1)
          ≤ ∑ t ∈ Finset.range N, B * q t := Finset.sum_le_sum fun t _ ↦ hstage_le t
        _ = B * ∑ t ∈ Finset.range N, q t := by rw [← Finset.mul_sum]
        _ ≤ B * (1 / (1 - ρ)) := mul_le_mul_of_nonneg_left (hq_sum_le N) hB₀
    exact (summable_nat_add_iff 1).mp hshift_summ
  · have hemp : ∀ a : Finset ι, a = ∅ := fun a ↦ by
      ext i
      exact False.elim (hne ⟨i⟩)
    have hzero : ∀ t : ℕ, mihrspdStageAbs P π x (t + 1) = 0 := fun t ↦ by
      rw [mihrspdStageAbs_succ]
      refine Finset.sum_eq_zero fun h _ ↦ mul_eq_zero_of_right _ ?_
      refine Finset.sum_eq_zero fun a _ ↦ mul_eq_zero_of_right _ ?_
      exact mihrspd_oneStep_absReward_eq_zero P (Or.inr (hemp a))
    refine summable_of_ne_finset_zero (s := {0}) fun t ht ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.notMem_singleton.mp ht)
    exact hzero k

/-- Uniform stage-reward summability for `MIHRSPD` across all initial states and all
history-dependent randomized policies under `P.IsStrictlyRisky`. -/
theorem mihrspd_stageExpectedReward_summable {ι : Type*} [Fintype ι]
    (P : PackageDeliveryProblem ι) (hP : P.IsStrictlyRisky)
    (x : MIHRSPDState ι) (π : (t : ℕ) → (Fin (t + 1) → MIHRSPDState ι) → PMF (Finset ι)) :
    Summable fun t : ℕ ↦ stageExpectedReward (mihrspdKernel P) (mihrspdReward P) π x t :=
  Summable.of_norm_bounded (mihrspdStageAbs_summable P hP x π) fun t ↦ by
    simpa [Real.norm_eq_abs] using abs_stageExpectedReward_le_mihrspdStageAbs P π x t

/-- Deterministic non-stationary `MIHRSPD` policy executing action `a k` at epoch `k` (even steps
`2 * k`, while odd steps are outcome/reward absorption steps where actions do not affect transitions
or rewards). -/
def actionSeqPolicy {ι : Type*} (a : ℕ → Finset ι) :
    (t : ℕ) → (Fin (t + 1) → MIHRSPDState ι) → PMF (Finset ι) :=
  fun t _ ↦ PMF.pure (a (t / 2))

lemma actionSeqPolicy_def {ι : Type*} (a : ℕ → Finset ι) :
    actionSeqPolicy a = fun t _ ↦ PMF.pure (a (t / 2)) := by rfl

@[simp]
lemma actionSeqPolicy_apply {ι : Type*} (a : ℕ → Finset ι) (t : ℕ)
    (h : Fin (t + 1) → MIHRSPDState ι) :
    actionSeqPolicy a t h = PMF.pure (a (t / 2)) := by rfl

private lemma mihrspd_history_even_odd {ι : Type*} [Fintype ι] (P : PackageDeliveryProblem ι)
    (π : (t : ℕ) → (Fin (t + 1) → MIHRSPDState ι) → PMF (Finset ι)) :
    ∀ k : ℕ,
      (∀ h : Fin (2 * k + 1) → MIHRSPDState ι,
        historyPMF (mihrspdKernel P) π .alive (2 * k) h ≠ 0 →
          h (Fin.last (2 * k)) = .alive ∨ h (Fin.last (2 * k)) = .dead) ∧
      (∀ h : Fin (2 * k + 2) → MIHRSPDState ι,
        historyPMF (mihrspdKernel P) π .alive (2 * k + 1) h ≠ 0 →
          h (Fin.last (2 * k + 1)) ≠ .alive) := by
  have hkernel_not_alive : ∀ (a : Finset ι) (y : MIHRSPDState ι),
      mihrspdKernel P .alive a y ≠ 0 → y ≠ .alive := by
    intro a y hy
    rw [← PMF.mem_support_iff, mihrspdKernel, PMF.mem_support_map_iff] at hy
    obtain ⟨o, _, rfl⟩ := hy
    cases o <;> simp
  have hstep_odd : ∀ {s : MIHRSPDState ι} {a : Finset ι} {y : MIHRSPDState ι},
      s ≠ .alive → mihrspdKernel P s a y ≠ 0 → y = .alive ∨ y = .dead := by
    intro s a y hs hy
    cases s with
    | alive => exact absurd rfl hs
    | dead =>
      rw [mihrspdKernel_dead, PMF.pure_apply] at hy
      split_ifs at hy with heq
      · exact Or.inr heq
      · exact absurd rfl hy
    | fail f =>
      rw [mihrspdKernel_fail, PMF.pure_apply] at hy
      split_ifs at hy with heq
      · exact Or.inr heq
      · exact absurd rfl hy
    | succ f =>
      rw [mihrspdKernel_succ, PMF.pure_apply] at hy
      split_ifs at hy with heq
      · exact Or.inl heq
      · exact absurd rfl hy
  have hsucc_ne : ∀ {t : ℕ} {h : Fin (t + 2) → MIHRSPDState ι},
      historyPMF (mihrspdKernel P) π .alive (t + 1) h ≠ 0 →
      ∃ (hp : Fin (t + 1) → MIHRSPDState ι) (a : Finset ι) (y : MIHRSPDState ι),
        historyPMF (mihrspdKernel P) π .alive t hp ≠ 0 ∧
          mihrspdKernel P (hp (Fin.last t)) a y ≠ 0 ∧ h = Fin.snoc hp y := by
    intro t h hne
    rw [← PMF.mem_support_iff, historyPMF_succ, PMF.mem_support_bind_iff] at hne
    obtain ⟨hp, hhp, ha_mem⟩ := hne
    rw [PMF.mem_support_bind_iff] at ha_mem
    obtain ⟨a, _, hy_mem⟩ := ha_mem
    rw [PMF.mem_support_bind_iff] at hy_mem
    obtain ⟨y, hy, hpure⟩ := hy_mem
    rw [PMF.mem_support_iff] at hhp hy
    exact ⟨hp, a, y, hhp, hy, by simpa [PMF.mem_support_iff, PMF.pure_apply] using hpure⟩
  intro k
  induction k with
  | zero =>
    have hev : ∀ h : Fin 1 → MIHRSPDState ι,
        historyPMF (mihrspdKernel P) π .alive 0 h ≠ 0 →
          h (Fin.last 0) = .alive ∨ h (Fin.last 0) = .dead := by
      intro h hh
      rw [historyPMF_zero, PMF.pure_apply] at hh
      split_ifs at hh with heq
      · exact Or.inl (by simp [heq])
      · exact absurd rfl hh
    refine ⟨hev, fun h hh ↦ ?_⟩
    obtain ⟨hp, a, y, hhp, hy, rfl⟩ := hsucc_ne hh
    rcases hev hp hhp with hpal | hpdead
    · rw [hpal] at hy
      rw [Fin.snoc_last]
      exact hkernel_not_alive a y hy
    · rw [hpdead, mihrspdKernel_dead, PMF.pure_apply] at hy
      split_ifs at hy with heq
      · rw [Fin.snoc_last, heq]
        simp
      · exact absurd rfl hy
  | succ k ih =>
    have hev : ∀ h : Fin (2 * (k + 1) + 1) → MIHRSPDState ι,
        historyPMF (mihrspdKernel P) π .alive (2 * (k + 1)) h ≠ 0 →
          h (Fin.last (2 * (k + 1))) = .alive ∨ h (Fin.last (2 * (k + 1))) = .dead := by
      intro h hh
      obtain ⟨hp, a, y, hhp, hy, rfl⟩ := hsucc_ne (t := 2 * k + 1) hh
      rw [show Fin.last (2 * (k + 1)) = Fin.last ((2 * k + 1) + 1) from rfl, Fin.snoc_last]
      exact hstep_odd (ih.2 hp hhp) hy
    refine ⟨hev, fun h hh ↦ ?_⟩
    obtain ⟨hp, a, y, hhp, hy, rfl⟩ := hsucc_ne (t := 2 * (k + 1)) hh
    rcases hev hp hhp with hpal | hpdead
    · rw [hpal] at hy
      rw [Fin.snoc_last]
      exact hkernel_not_alive a y hy
    · rw [hpdead, mihrspdKernel_dead, PMF.pure_apply] at hy
      split_ifs at hy with heq
      · rw [Fin.snoc_last, heq]
        simp
      · exact absurd rfl hy

private lemma mihrspd_stageExpectedReward_even {ι : Type*} [Fintype ι]
    (P : PackageDeliveryProblem ι)
    (π : (t : ℕ) → (Fin (t + 1) → MIHRSPDState ι) → PMF (Finset ι)) (k : ℕ) :
    stageExpectedReward (mihrspdKernel P) (mihrspdReward P) π .alive (2 * k) = 0 := by
  rw [stageExpectedReward_def]
  refine Finset.sum_eq_zero fun h _ ↦ ?_
  by_cases hh : historyPMF (mihrspdKernel P) π .alive (2 * k) h = 0
  · simp [hh]
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ ↦ mul_eq_zero_of_right _ ?_)
    rcases (mihrspd_history_even_odd P π k).1 h hh with hal | hdead
    · simp [hal, mihrspdReward]
    · simp [hdead, mihrspdReward]

private def mihrspdIsAlive {ι : Type*} : MIHRSPDState ι → ℝ
  | .alive => 1
  | _ => 0

private def mihrspdIsSucc {ι : Type*} : MIHRSPDState ι → ℝ
  | .succ _ => 1
  | _ => 0

private def mihrspdIsDead {ι : Type*} : MIHRSPDState ι → ℝ
  | .dead => 1
  | _ => 0

private def mihrspdAliveProb {ι : Type*} [Fintype ι] (P : PackageDeliveryProblem ι)
    (π : (t : ℕ) → (Fin (t + 1) → MIHRSPDState ι) → PMF (Finset ι)) (t : ℕ) : ℝ :=
  ∑ h : Fin (t + 1) → MIHRSPDState ι,
    (historyPMF (mihrspdKernel P) π .alive t h).toReal * mihrspdIsAlive (h (Fin.last t))

private lemma mihrspdAliveProb_actionSeq_even {ι : Type*} [Fintype ι]
    (P : PackageDeliveryProblem ι) (a : ℕ → Finset ι) (k : ℕ) :
    mihrspdAliveProb P (actionSeqPolicy a) (2 * k) =
      ihrReachProb P (fun m ↦ planOfAction P (a m)) k := by
  classical
  induction k with
  | zero =>
    rw [mihrspdAliveProb, Finset.sum_eq_single (fun _ ↦ MIHRSPDState.alive)]
    · simp [historyPMF_zero, PMF.pure_apply, mihrspdIsAlive]
    · intro h _ hh
      simp [historyPMF_zero, PMF.pure_apply, hh]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  | succ k ih =>
    have hstep1 : ∀ (s' : MIHRSPDState ι) (b : Finset ι),
        ∑ s'' : MIHRSPDState ι, (mihrspdKernel P s' b s'').toReal * mihrspdIsAlive s'' =
          mihrspdIsSucc s' := fun s' b ↦ by
      cases s' with
      | alive =>
        rw [mihrspdKernel, sum_pmf_map_toReal]
        refine Finset.sum_eq_zero fun o _ ↦ ?_
        cases o <;> simp [mihrspdIsAlive]
      | dead => simp [mihrspdKernel_dead, PMF.pure_apply, apply_ite ENNReal.toReal,
          mihrspdIsAlive, mihrspdIsSucc]
      | fail f => simp [mihrspdKernel_fail, PMF.pure_apply, apply_ite ENNReal.toReal,
          mihrspdIsAlive, mihrspdIsSucc]
      | succ f => simp [mihrspdKernel_succ, PMF.pure_apply, apply_ite ENNReal.toReal,
          mihrspdIsAlive, mihrspdIsSucc]
    have hsucc1 :
        mihrspdAliveProb P (actionSeqPolicy a) (2 * (k + 1)) =
        ∑ h' : Fin (2 * k + 2) → MIHRSPDState ι,
          (historyPMF (mihrspdKernel P) (actionSeqPolicy a) .alive (2 * k + 1) h').toReal *
            mihrspdIsSucc (h' (Fin.last (2 * k + 1))) := by
      rw [mihrspdAliveProb, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        sum_historyPMF_succ_last _ _ _ _ mihrspdIsAlive]
      refine Finset.sum_congr rfl fun h' _ ↦ congr_arg _ ?_
      simp_rw [hstep1, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    have hstep2_alive : ∑ s' : MIHRSPDState ι,
        (mihrspdKernel P .alive (a k) s').toReal * mihrspdIsSucc s' =
        epochSurvProb P (planOfAction P (a k)).1 := by
      rw [mihrspdKernel, sum_pmf_map_toReal, Finset.sum_eq_single none]
      · simp [mihrspdIsSucc, epochExecPMF_survProb_eq]
      · intro o _ ho
        cases o with
        | none => exact absurd rfl ho
        | some p => simp [mihrspdIsSucc]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    rw [hsucc1, sum_historyPMF_succ_last _ _ _ _ mihrspdIsSucc, ihrReachProb_succ, ← ih,
      mihrspdAliveProb, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hact : ∀ g : Finset ι → ℝ,
        ∑ c : Finset ι, (actionSeqPolicy a (2 * k) h c).toReal * g c = g (a k) := fun g ↦ by
      rw [actionSeqPolicy_apply, show (2 * k) / 2 = k by omega]
      rw [Finset.sum_eq_single (a k)]
      · simp [PMF.pure_apply]
      · intro c _ hc; simp [PMF.pure_apply, hc]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hact]
    by_cases hh : historyPMF (mihrspdKernel P) (actionSeqPolicy a) .alive (2 * k) h = 0
    · simp [hh]
    · rcases (mihrspd_history_even_odd P (actionSeqPolicy a) k).1 h hh with hal | hdead
      · rw [hal]
        dsimp only [mihrspdIsAlive]
        rw [mul_one, hstep2_alive]
      · rw [hdead]
        dsimp only [mihrspdIsAlive]
        rw [mul_zero, zero_mul, mihrspdKernel_dead]
        simp [PMF.pure_apply, apply_ite ENNReal.toReal, mihrspdIsSucc]

private lemma mihrspd_stageExpectedReward_actionSeq_odd {ι : Type*} [Fintype ι]
    (P : PackageDeliveryProblem ι) (a : ℕ → Finset ι) (k : ℕ) :
    stageExpectedReward (mihrspdKernel P) (mihrspdReward P) (actionSeqPolicy a) .alive
        (2 * k + 1) =
      epochExpectedReward P (planOfAction P (a k)).1 *
        ihrReachProb P (fun m ↦ planOfAction P (a m)) k := by
  classical
  rw [mihrspd_stageExpectedReward_succ, ← mihrspdAliveProb_actionSeq_even P a k, mihrspdAliveProb,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hact : ∀ g : Finset ι → ℝ,
      ∑ c : Finset ι, (actionSeqPolicy a (2 * k) h c).toReal * g c = g (a k) := fun g ↦ by
    rw [actionSeqPolicy_apply, show (2 * k) / 2 = k by omega]
    rw [Finset.sum_eq_single (a k)]
    · simp [PMF.pure_apply]
    · intro c _ hc; simp [PMF.pure_apply, hc]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hact]
  by_cases hh : historyPMF (mihrspdKernel P) (actionSeqPolicy a) .alive (2 * k) h = 0
  · rw [hh, ENNReal.toReal_zero, zero_mul, zero_mul, mul_zero]
  · rcases (mihrspd_history_even_odd P (actionSeqPolicy a) k).1 h hh with hal | hdead
    · rw [hal]
      dsimp only [mihrspdIsAlive]
      rw [mul_one, mihrspd_oneStep_expectedReward_alive, mul_comm]
    · have hz := mihrspd_oneStep_expectedReward_eq_zero P (s := .dead) (a := a k)
        (Or.inl fun hc ↦ by cases hc)
      rw [hdead]
      dsimp only [mihrspdIsAlive]
      rw [mul_zero, mul_zero, hz, mul_zero]

/-- Exact total-reward correspondence: for any action sequence `a : ℕ → Finset ι`, executing
`actionSeqPolicy a` in `MIHRSPD` from `.alive` achieves total expected reward equal to
`ihrExpectedReward P (fun k ↦ planOfAction P (a k))`. -/
theorem mihrspd_totalReward_eq_ihrExpectedReward {ι : Type*} [Fintype ι]
    (P : PackageDeliveryProblem ι) (hP : P.IsStrictlyRisky) (a : ℕ → Finset ι) :
    totalReward (mihrspdKernel P) (mihrspdReward P) (actionSeqPolicy a) .alive =
      ihrExpectedReward P (fun k ↦ planOfAction P (a k)) := by
  have hsumm := mihrspd_stageExpectedReward_summable P hP .alive (actionSeqPolicy a)
  have hev : Summable fun k : ℕ ↦
      stageExpectedReward (mihrspdKernel P) (mihrspdReward P) (actionSeqPolicy a) .alive (2 * k) :=
    hsumm.comp_injective fun _ _ h ↦ by omega
  have hodd : Summable fun k : ℕ ↦
      stageExpectedReward (mihrspdKernel P) (mihrspdReward P) (actionSeqPolicy a) .alive
        (2 * k + 1) :=
    hsumm.comp_injective fun _ _ h ↦ by omega
  rw [totalReward_def, ← tsum_even_add_odd hev hodd]
  simp_rw [mihrspd_stageExpectedReward_even, tsum_zero, zero_add,
    mihrspd_stageExpectedReward_actionSeq_odd, ihrExpectedReward_def]

private lemma mihrspd_historyPMF_detStationary {ι : Type*} [Fintype ι]
    (P : PackageDeliveryProblem ι) (d : MIHRSPDState ι → Finset ι) (t : ℕ) :
    historyPMF (mihrspdKernel P) (detStationaryHistoryPolicy d) .alive t =
      historyPMF (mihrspdKernel P) (actionSeqPolicy (fun _ ↦ d .alive)) .alive t := by
  induction t with
  | zero => rw [historyPMF_zero, historyPMF_zero]
  | succ t ih =>
    rw [historyPMF_succ, historyPMF_succ, ih]
    refine congr_arg (PMF.bind _) (funext fun h ↦ ?_)
    simp only [detStationaryHistoryPolicy_apply, actionSeqPolicy_apply, PMF.pure_bind]
    cases h (Fin.last t) <;> rfl

/-- Evaluating a deterministic stationary `MIHRSPD` policy `d` from `.alive` reduces to executing
the constant action `d .alive` at every epoch of `IHRSPD`. -/
theorem mihrspd_totalReward_detStationary {ι : Type*} [Fintype ι]
    (P : PackageDeliveryProblem ι) (hP : P.IsStrictlyRisky) (d : MIHRSPDState ι → Finset ι) :
    totalReward (mihrspdKernel P) (mihrspdReward P) (detStationaryHistoryPolicy d) .alive =
      ihrExpectedReward P (fun _ ↦ planOfAction P (d .alive)) := by
  have hstage : ∀ t : ℕ,
      stageExpectedReward (mihrspdKernel P) (mihrspdReward P) (detStationaryHistoryPolicy d)
          .alive t =
        stageExpectedReward (mihrspdKernel P) (mihrspdReward P)
          (actionSeqPolicy (fun _ ↦ d .alive)) .alive t := fun t ↦ by
    simp only [stageExpectedReward_def, mihrspd_historyPMF_detStationary P d t]
    refine Finset.sum_congr rfl fun h _ ↦ congr_arg _ ?_
    simp only [detStationaryHistoryPolicy_apply, actionSeqPolicy_apply]
    have hpure : ∀ a₀ : Finset ι,
        ∑ a : Finset ι, ((PMF.pure a₀) a).toReal * mihrspdReward P (h (Fin.last t)) a =
          mihrspdReward P (h (Fin.last t)) ∅ := fun a₀ ↦ by
      rw [Finset.sum_eq_single a₀]
      · simp [PMF.pure_apply, mihrspdReward_eq_empty]
      · intro a _ ha; simp [PMF.pure_apply, ha]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hpure, hpure]
  rw [totalReward_def]
  simp_rw [hstage]
  rw [← totalReward_def]
  exact mihrspd_totalReward_eq_ihrExpectedReward P hP (fun _ ↦ d .alive)

private structure MIHRSPDAction (ι : Type*) where
  val : Finset ι
  deriving DecidableEq

private local instance instNonemptyMIHRSPDAction {ι : Type*} : Nonempty (MIHRSPDAction ι) :=
  ⟨⟨∅⟩⟩

private local instance instFintypeMIHRSPDAction {ι : Type*} [Fintype ι] :
    Fintype (MIHRSPDAction ι) :=
  Fintype.ofEquiv (Finset ι) ⟨MIHRSPDAction.mk, MIHRSPDAction.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

private local instance instMetricSpaceMIHRSPDAction {ι : Type*} [Fintype ι] :
    MetricSpace (MIHRSPDAction ι) :=
  MetricSpace.induced (fun a : MIHRSPDAction ι ↦ ((Fintype.equivFin (Finset ι) a.val : ℕ) : ℝ))
    (fun a b h ↦ by
      have h1 := Fin.val_injective (Nat.cast_injective h)
      have h2 := (Fintype.equivFin (Finset ι)).injective h1
      cases a; cases b; simpa using h2)
    (inferInstance : MetricSpace ℝ)

private local instance instDiscreteTopologyMIHRSPDAction {ι : Type*} [Fintype ι] :
    DiscreteTopology (MIHRSPDAction ι) :=
  discreteTopology_iff_isOpen_singleton.mpr fun b ↦ by
    have hb : ({b} : Set (MIHRSPDAction ι)) = Metric.ball b (1 / 2) := by
      ext c
      simp only [Set.mem_singleton_iff, Metric.mem_ball]
      change c = b ↔ dist ((Fintype.equivFin (Finset ι) c.val : ℕ) : ℝ)
        ((Fintype.equivFin (Finset ι) b.val : ℕ) : ℝ) < 1 / 2
      rw [Real.dist_eq]
      constructor
      · rintro rfl; simp
      · intro hc
        have hne : (Fintype.equivFin (Finset ι) c.val : ℕ) =
            (Fintype.equivFin (Finset ι) b.val : ℕ) := by
          by_contra hneq
          have hge : (1 : ℝ) ≤ |((Fintype.equivFin (Finset ι) c.val : ℕ) : ℝ) -
              ((Fintype.equivFin (Finset ι) b.val : ℕ) : ℝ)| := by
            rcases lt_or_gt_of_ne hneq with hlt | hgt
            · have : ((Fintype.equivFin (Finset ι) c.val : ℕ) : ℝ) + 1 ≤
                  ((Fintype.equivFin (Finset ι) b.val : ℕ) : ℝ) := by exact_mod_cast hlt
              rw [abs_of_neg (by linarith)]; linarith
            · have : ((Fintype.equivFin (Finset ι) b.val : ℕ) : ℝ) + 1 ≤
                  ((Fintype.equivFin (Finset ι) c.val : ℕ) : ℝ) := by exact_mod_cast hgt
              rw [abs_of_nonneg (by linarith)]; linarith
          linarith
        have h2 := (Fintype.equivFin (Finset ι)).injective (Fin.val_injective hne)
        cases c; cases b; simpa using h2
    rw [hb]
    exact Metric.isOpen_ball

private def mihrspdCompactActionMDP {ι : Type*} [Fintype ι] (P : PackageDeliveryProblem ι) :
    CompactActionMDP (MIHRSPDState ι) (MIHRSPDAction ι) where
  avail _ := Set.univ
  avail_nonempty _ := Set.univ_nonempty
  avail_compact _ := isCompact_univ
  trans s a := mihrspdKernel P s a.val
  trans_continuous _ _ := continuous_of_discreteTopology.continuousOn
  reward s a := (mihrspdReward P s a.val : EReal)
  reward_lt_top _ _ _ := EReal.coe_lt_top _
  reward_usc _ := continuous_of_discreteTopology.continuousOn.upperSemicontinuousOn

private lemma pmf_map_bind {α β γ : Type*} (p : PMF α) (g : α → β) (f : β → PMF γ) :
    (p.map g).bind f = p.bind (fun a ↦ f (g a)) := by
  rw [PMF.map, PMF.bind_bind]
  simp [Function.comp, PMF.pure_bind]

private lemma mihrspdCompact_stage_le_abs {ι : Type*} [Fintype ι] (P : PackageDeliveryProblem ι)
    (π' : AdmissiblePolicy (mihrspdCompactActionMDP P)) (x : MIHRSPDState ι) :
    let π_orig : (t : ℕ) → (Fin (t + 1) → MIHRSPDState ι) → PMF (Finset ι) :=
      fun t h ↦ (π'.act t h).map MIHRSPDAction.val
    ∀ t : ℕ,
      compactStagePos (mihrspdCompactActionMDP P) π' x t ≤
          ENNReal.ofReal (mihrspdStageAbs P π_orig x t) ∧
        compactStageNeg (mihrspdCompactActionMDP P) π' x t ≤
          ENNReal.ofReal (mihrspdStageAbs P π_orig x t) := by
  classical
  intro π_orig t
  let M := mihrspdCompactActionMDP P
  have hhist : historyPMF M.trans π'.act x t = historyPMF (mihrspdKernel P) π_orig x t := by
    induction t with
    | zero => rw [historyPMF_zero, historyPMF_zero]
    | succ m ih =>
      rw [historyPMF_succ, historyPMF_succ, ih]
      refine congr_arg (PMF.bind _) (funext fun h ↦ ?_)
      dsimp [M, mihrspdCompactActionMDP, π_orig]
      exact (pmf_map_bind (π'.act m h) MIHRSPDAction.val
        (fun a : Finset ι ↦ (mihrspdKernel P (h (Fin.last m)) a).bind fun y ↦
          PMF.pure (Fin.snoc (α := fun _ ↦ MIHRSPDState ι) h y))).symm
  have hbound : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      (∑' h : Fin (t + 1) → MIHRSPDState ι, historyPMF M.trans π'.act x t h *
        ∑' a : MIHRSPDAction ι,
          π'.act t h a * ENNReal.ofReal (sgn * mihrspdReward P (h (Fin.last t)) a.val)) ≤
        ENNReal.ofReal (mihrspdStageAbs P π_orig x t) := by
    intro sgn hsgn
    rw [tsum_fintype, hhist, mihrspdStageAbs,
      ENNReal.ofReal_sum_of_nonneg fun h _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    have ha_sum :
        (∑' a : MIHRSPDAction ι,
          π'.act t h a * ENNReal.ofReal (sgn * mihrspdReward P (h (Fin.last t)) a.val)) ≤
          ENNReal.ofReal (∑ a : Finset ι,
            (π_orig t h a).toReal * |mihrspdReward P (h (Fin.last t)) a|) := by
      rw [tsum_fintype]
      have ha_le : ∀ a : MIHRSPDAction ι,
          π'.act t h a * ENNReal.ofReal (sgn * mihrspdReward P (h (Fin.last t)) a.val) ≤
            ENNReal.ofReal ((π'.act t h a).toReal * |mihrspdReward P (h (Fin.last t)) a.val|) := by
        intro a
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal ((π'.act t h).apply_ne_top a)]
        refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le
        rcases hsgn with rfl | rfl
        · simpa using le_abs_self (mihrspdReward P (h (Fin.last t)) a.val)
        · simpa using neg_le_abs (mihrspdReward P (h (Fin.last t)) a.val)
      calc
        ∑ a : MIHRSPDAction ι,
            π'.act t h a * ENNReal.ofReal (sgn * mihrspdReward P (h (Fin.last t)) a.val)
          ≤ ∑ a : MIHRSPDAction ι,
              ENNReal.ofReal ((π'.act t h a).toReal * |mihrspdReward P (h (Fin.last t)) a.val|) :=
            Finset.sum_le_sum fun a _ ↦ ha_le a
        _ = ENNReal.ofReal (∑ a : MIHRSPDAction ι,
              (π'.act t h a).toReal * |mihrspdReward P (h (Fin.last t)) a.val|) :=
            (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
              mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)).symm
        _ = ENNReal.ofReal (∑ a : Finset ι,
              (π_orig t h a).toReal * |mihrspdReward P (h (Fin.last t)) a|) := by
            rw [← sum_pmf_map_toReal (π'.act t h) MIHRSPDAction.val
              (fun a ↦ |mihrspdReward P (h (Fin.last t)) a|)]
    calc
      (historyPMF (mihrspdKernel P) π_orig x t) h *
          ∑' a : MIHRSPDAction ι,
            π'.act t h a * ENNReal.ofReal (sgn * mihrspdReward P (h (Fin.last t)) a.val)
        ≤ (historyPMF (mihrspdKernel P) π_orig x t) h *
            ENNReal.ofReal (∑ a : Finset ι,
              (π_orig t h a).toReal * |mihrspdReward P (h (Fin.last t)) a|) :=
          mul_le_mul_of_nonneg_left ha_sum zero_le
      _ = ENNReal.ofReal (((historyPMF (mihrspdKernel P) π_orig x t) h).toReal *
            ∑ a : Finset ι, (π_orig t h a).toReal * |mihrspdReward P (h (Fin.last t)) a|) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal ((historyPMF (mihrspdKernel P) π_orig x t).apply_ne_top h)]
  constructor
  · have hpos := hbound 1 (Or.inl rfl)
    rw [compactStagePos_def]
    simpa [M, mihrspdCompactActionMDP, EReal.real_coe_toENNReal] using hpos
  · have hneg := hbound (-1) (Or.inr rfl)
    rw [compactStageNeg_def]
    simpa [M, mihrspdCompactActionMDP, ← EReal.coe_neg, EReal.real_coe_toENNReal] using hneg

/-- Deterministic stationary optimality on `MIHRSPD`: under `P.IsStrictlyRisky`, derived directly
from cited external Theorem 1 (`compactAction_stationary_optimal_totalReward`). -/
theorem mihrspd_optimal_stationary_policy {ι : Type*} [Fintype ι]
    (P : PackageDeliveryProblem ι) (hP : P.IsStrictlyRisky) :
    ∃ d : MIHRSPDState ι → Finset ι,
      ∀ (x : MIHRSPDState ι) (π : (t : ℕ) → (Fin (t + 1) → MIHRSPDState ι) → PMF (Finset ι)),
        totalReward (mihrspdKernel P) (mihrspdReward P) π x ≤
          totalReward (mihrspdKernel P) (mihrspdReward P) (detStationaryHistoryPolicy d) x := by
  classical
  let M := mihrspdCompactActionMDP P
  have hNum : Continuous (fun τ : StationaryPolicy M ↦ numPosRecurrentClasses (τ.transMatrix M)) :=
    continuous_of_discreteTopology
  have hFin : ∀ (x : MIHRSPDState ι) (π' : AdmissiblePolicy M),
      ∑' t : ℕ, compactStagePos M π' x t < ⊤ ∧ ∑' t : ℕ, compactStageNeg M π' x t < ⊤ := by
    intro x π'
    let π_orig : (t : ℕ) → (Fin (t + 1) → MIHRSPDState ι) → PMF (Finset ι) :=
      fun t h ↦ (π'.act t h).map MIHRSPDAction.val
    have hs := mihrspdStageAbs_summable P hP x π_orig
    have hnn := mihrspdStageAbs_nonneg P π_orig x
    constructor
    · refine lt_of_le_of_lt (tsum_le_tsum fun t ↦ (mihrspdCompact_stage_le_abs P π' x t).1) ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs]
      exact ENNReal.ofReal_lt_top
    · refine lt_of_le_of_lt (tsum_le_tsum fun t ↦ (mihrspdCompact_stage_le_abs P π' x t).2) ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs]
      exact ENNReal.ofReal_lt_top
  obtain ⟨τ, hτ⟩ := compactAction_stationary_optimal_totalReward M hNum fun x π' ↦ (hFin x π').1
  let d : MIHRSPDState ι → Finset ι := fun s ↦ (τ.1 s).val
  refine ⟨d, fun x π ↦ ?_⟩
  let π' : AdmissiblePolicy M :=
    { act := fun t h ↦ (π t h).map MIHRSPDAction.mk
      mem_avail := fun _ _ _ _ ↦ Set.mem_univ _ }
  have hpi_hist : ∀ t : ℕ, historyPMF M.trans π'.act x t = historyPMF (mihrspdKernel P) π x t := by
    intro t
    induction t with
    | zero => rw [historyPMF_zero, historyPMF_zero]
    | succ m ih =>
      rw [historyPMF_succ, historyPMF_succ, ih]
      refine congr_arg (PMF.bind _) (funext fun h ↦ ?_)
      dsimp [M, mihrspdCompactActionMDP, π']
      exact pmf_map_bind (π m h) MIHRSPDAction.mk
        (fun a : MIHRSPDAction ι ↦ (mihrspdKernel P (h (Fin.last m)) a.val).bind fun y ↦
          PMF.pure (Fin.snoc (α := fun _ ↦ MIHRSPDState ι) h y))
  have hpi_tot : totalReward M.trans (fun s a ↦ mihrspdReward P s a.val) π'.act x =
      totalReward (mihrspdKernel P) (mihrspdReward P) π x := by
    simp only [totalReward_def]
    refine tsum_congr fun t ↦ ?_
    simp only [stageExpectedReward_def, hpi_hist t]
    refine Finset.sum_congr rfl fun h _ ↦ congr_arg _ ?_
    exact sum_pmf_map_toReal (π t h) MIHRSPDAction.mk
      (fun a : MIHRSPDAction ι ↦ mihrspdReward P (h (Fin.last t)) a.val)
  have hdet_hist : ∀ t : ℕ,
      historyPMF M.trans (detStationaryAdmissiblePolicy M τ).act x t =
        historyPMF (mihrspdKernel P) (detStationaryHistoryPolicy d) x t := by
    intro t
    induction t with
    | zero => rw [historyPMF_zero, historyPMF_zero]
    | succ m ih =>
      rw [historyPMF_succ, historyPMF_succ, ih]
      refine congr_arg (PMF.bind _) (funext fun h ↦ ?_)
      simp only [detStationaryAdmissiblePolicy_act, detStationaryHistoryPolicy_apply, PMF.pure_bind]
      rfl
  have hdet_tot :
      totalReward M.trans (fun s a ↦ mihrspdReward P s a.val)
          (detStationaryAdmissiblePolicy M τ).act x =
        totalReward (mihrspdKernel P) (mihrspdReward P) (detStationaryHistoryPolicy d) x := by
    simp only [totalReward_def]
    refine tsum_congr fun t ↦ ?_
    simp only [stageExpectedReward_def, hdet_hist t]
    refine Finset.sum_congr rfl fun h _ ↦ congr_arg _ ?_
    rw [Finset.sum_eq_single (τ.1 (h (Fin.last t))), Finset.sum_eq_single (d (h (Fin.last t)))]
    · simp [PMF.pure_apply, d]
    · intro b _ hb; simp [PMF.pure_apply, hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro b _ hb; simp [PMF.pure_apply, hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hle := hτ x π'
  rw [compactTotalRewardFromZero_eq_totalReward M (fun s a ↦ mihrspdReward P s a.val)
      (fun _ _ ↦ rfl) π' x (hFin x π').1 (hFin x π').2,
    compactTotalRewardFromZero_eq_totalReward M (fun s a ↦ mihrspdReward P s a.val)
      (fun _ _ ↦ rfl) (detStationaryAdmissiblePolicy M τ) x
      (hFin x (detStationaryAdmissiblePolicy M τ)).1
      (hFin x (detStationaryAdmissiblePolicy M τ)).2,
    EReal.coe_le_coe_iff, hpi_tot, hdet_tot] at hle
  exact hle

/-- Once in `.dead`, `MIHRSPD` remains in `.dead` forever with probability `1` under any policy. -/
theorem mihrspd_historyPMF_dead {ι : Type*} [Fintype ι] (P : PackageDeliveryProblem ι)
    (π : (t : ℕ) → (Fin (t + 1) → MIHRSPDState ι) → PMF (Finset ι)) (t : ℕ) :
    historyPMF (mihrspdKernel P) π .dead t = PMF.pure (fun _ ↦ .dead) := by
  induction t with
  | zero => rw [historyPMF_zero]
  | succ t ih =>
    rw [historyPMF_succ, ih, PMF.pure_bind]
    have hstep : ((π t (fun _ : Fin (t + 1) ↦ MIHRSPDState.dead)).bind fun a ↦
        (mihrspdKernel P .dead a).bind fun y ↦
          PMF.pure (Fin.snoc (α := fun _ ↦ MIHRSPDState ι)
            (fun _ : Fin (t + 1) ↦ MIHRSPDState.dead) y)) =
        PMF.pure (fun _ : Fin (t + 2) ↦ MIHRSPDState.dead) := by
      simp_rw [mihrspdKernel_dead, PMF.pure_bind]
      have hsn : Fin.snoc (α := fun _ ↦ MIHRSPDState ι)
          (fun _ : Fin (t + 1) ↦ MIHRSPDState.dead) .dead =
          fun _ : Fin (t + 2) ↦ MIHRSPDState.dead := by
        ext i
        refine Fin.lastCases (by simp) (fun _ ↦ by simp) i
      simp [hsn]
    exact hstep

/-- Absorption into `.dead` for any stationary policy selecting a nonempty package set at
`.alive`: under `P.IsStrictlyRisky`, the probability of being in state `.dead` at epoch `k`
(step `2 * k`) tends to `1` as `k → ∞`. -/
theorem mihrspd_dead_absorption_of_ne_empty {ι : Type*} [Fintype ι]
    (P : PackageDeliveryProblem ι) (hP : P.IsStrictlyRisky)
    (d : MIHRSPDState ι → Finset ι) (hd : d .alive ≠ ∅) :
    Filter.Tendsto (fun k : ℕ ↦
        (((historyPMF (mihrspdKernel P) (detStationaryHistoryPolicy d) .alive (2 * k)).map
          fun h ↦ h (Fin.last (2 * k))) .dead).toReal)
      Filter.atTop (𝓝 1) := by
  have hne_nil : (planOfAction P (d .alive)).1 ≠ [] := fun hnil ↦
    hd ((planOfAction_eq_nil_iff P (d .alive)).mp hnil)
  set ρ := epochSurvProb P (planOfAction P (d .alive)).1
  have hρ₀ : 0 ≤ ρ := epochSurvProb_nonneg P _
  have hρ₁ : ρ < 1 := epochSurvProb_lt_one_of_ne_nil P hP hne_nil
  have hsplit : ∀ k : ℕ,
      (((historyPMF (mihrspdKernel P) (detStationaryHistoryPolicy d) .alive (2 * k)).map
        fun h ↦ h (Fin.last (2 * k))) .dead).toReal = 1 - ρ ^ k := fun k ↦ by
    have hmap_dead :
        (((historyPMF (mihrspdKernel P) (detStationaryHistoryPolicy d) .alive (2 * k)).map
          fun h ↦ h (Fin.last (2 * k))) .dead).toReal =
        ∑ h : Fin (2 * k + 1) → MIHRSPDState ι,
          (historyPMF (mihrspdKernel P) (detStationaryHistoryPolicy d) .alive (2 * k) h).toReal *
            mihrspdIsDead (h (Fin.last (2 * k))) := by
      classical
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun _ _ ↦ by split_ifs <;> simp [(historyPMF _ _ _ _).apply_ne_top _]]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      cases h (Fin.last (2 * k)) <;> simp [mihrspdIsDead]
    have halive : mihrspdAliveProb P (detStationaryHistoryPolicy d) (2 * k) = ρ ^ k := by
      rw [mihrspdAliveProb]
      simp_rw [mihrspd_historyPMF_detStationary P d (2 * k)]
      simpa [mihrspdAliveProb, ρ] using mihrspdAliveProb_actionSeq_even P (fun _ ↦ d .alive) k
    have hsum1 :
        (∑ h : Fin (2 * k + 1) → MIHRSPDState ι,
          ((historyPMF (mihrspdKernel P) (detStationaryHistoryPolicy d) .alive (2 * k) h).toReal *
            mihrspdIsDead (h (Fin.last (2 * k))) +
          (historyPMF (mihrspdKernel P) (detStationaryHistoryPolicy d) .alive (2 * k) h).toReal *
            mihrspdIsAlive (h (Fin.last (2 * k))))) = 1 := by
      rw [← PMF.sum_toReal_eq_one
        (historyPMF (mihrspdKernel P) (detStationaryHistoryPolicy d) .alive (2 * k))]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      by_cases hh : historyPMF (mihrspdKernel P) (detStationaryHistoryPolicy d) .alive (2 * k) h = 0
      · simp [hh]
      · rcases (mihrspd_history_even_odd P (detStationaryHistoryPolicy d) k).1 h hh with hal | hdead
        · simp [hal, mihrspdIsDead, mihrspdIsAlive]
        · simp [hdead, mihrspdIsDead, mihrspdIsAlive]
    rw [Finset.sum_add_distrib] at hsum1
    rw [hmap_dead]
    change _ + mihrspdAliveProb P (detStationaryHistoryPolicy d) (2 * k) = 1 at hsum1
    linarith [halive]
  simp_rw [hsplit]
  simpa only [sub_zero] using
    tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁)

/-- Stationary optimality for `IHRSPD`: for any finite strictly risky `IHRSPD` instance, there
exists a stationary package delivery plan `fun _ ↦ Cstar` maximizing `ihrExpectedReward P` over all
(possibly non-stationary) infinite-horizon plans `C : ℕ → EpochPlan ι`. -/
theorem exists_stationary_optimal_ihrPlan {ι : Type*} [Finite ι]
    (P : PackageDeliveryProblem ι) (hP : P.IsStrictlyRisky) :
    ∃ Cstar : EpochPlan ι,
      ∀ C : ℕ → EpochPlan ι, ihrExpectedReward P C ≤ ihrExpectedReward P (fun _ ↦ Cstar) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨d, hd⟩ := mihrspd_optimal_stationary_policy P hP
  refine ⟨planOfAction P (d .alive), fun C ↦ ?_⟩
  let a : ℕ → Finset ι := fun h ↦ @List.toFinset ι (Classical.decEq ι) (C h).1
  let C' : ℕ → EpochPlan ι := fun h ↦ planOfAction P (a h)
  have hreach : ∀ h : ℕ, ihrReachProb P C h = ihrReachProb P C' h := fun h ↦ by
    rw [ihrReachProb_def, ihrReachProb_def]
    exact Finset.prod_congr rfl fun l _ ↦
      (epochSurvProb_planOfAction_eq_and_expectedReward_le P (C l)).1.symm
  have hle_C' : ihrExpectedReward P C ≤ ihrExpectedReward P C' := by
    rw [ihrExpectedReward_def, ihrExpectedReward_def]
    refine Summable.tsum_le_tsum (fun h ↦ ?_) (ihrExpectedReward_summable P hP C)
      (ihrExpectedReward_summable P hP C')
    rw [hreach h]
    exact mul_le_mul_of_nonneg_right
      (epochSurvProb_planOfAction_eq_and_expectedReward_le P (C h)).2 (ihrReachProb_nonneg P C' h)
  calc
    ihrExpectedReward P C ≤ ihrExpectedReward P C' := hle_C'
    _ = totalReward (mihrspdKernel P) (mihrspdReward P) (actionSeqPolicy a) .alive :=
      (mihrspd_totalReward_eq_ihrExpectedReward P hP a).symm
    _ ≤ totalReward (mihrspdKernel P) (mihrspdReward P) (detStationaryHistoryPolicy d) .alive :=
      hd .alive (actionSeqPolicy a)
    _ = ihrExpectedReward P (fun _ ↦ planOfAction P (d .alive)) :=
      mihrspd_totalReward_detStationary P hP d

end MIHRSPDIsomorphism

end Papers.arxiv_2110_09917

end
end
