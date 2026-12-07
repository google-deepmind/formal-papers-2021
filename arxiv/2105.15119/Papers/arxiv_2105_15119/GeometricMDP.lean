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

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Papers.arxiv_2105_15119.Trajectory

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Dynamic Traveling Maintainer Problem with Alerts: Geometric $\mathbf{L}_3$ MDP Reduction

Reduction of the full-information ($\mathbf{L}_3$) Dynamic Traveling Maintainer Problem with Alerts
under geometric sojourn-time laws and uniformly bounded travel/maintenance delays to a finite-state
discounted Markov decision process on `FiniteHiddenState`, bridged to
`PaperLib.Probability.Decision.MarkovDecisionProcess`, together with a concrete witness on
`twoAssetWitness`, from da Costa et al. (`arXiv:2105.15119v2`), proved under standard Lean axioms.

## Main declarations

- `FiniteHiddenState`: elapsed-free finite hidden state space with `Fintype`,
  `DecidableEq`, and discrete `MeasurableSpace`.
- `HiddenState.toFinite`, `FiniteHiddenState.toHidden`:
  forgetting elapsed times and clamping remaining delay at `maxDelay`.
- `MaintenanceNetwork.IsGeometric`,
  `MaintenanceNetwork.IsWithinDelayBound`, `networkMaxDelay`,
  `isWithinDelayBound_networkMaxDelay`: geometric sojourn-law predicate and
  uniform travel/maintenance delay bounds.
- `finiteHiddenStepPMF`, `finiteHiddenCost`,
  `finiteAdmissibleActions`, `finiteEffectiveAction`,
  `finiteMDPKernel`, `finiteMDPReward`,
  `stationaryFinitePolicy`: elapsed-free finite transition kernel, cost,
  admissible projection, and stationary policy lift.
- `exists_optimal_stationary_geometric_L3`: existence of an admissible stationary
  deterministic finite-state policy achieving `optValue` and minimizing `discountedPolicyCost` over
  all admissible history-dependent policies.
- `twoAssetWitness_isGeometric`,
  `twoAssetWitness_isWithinDelayBound`,
  `twoAssetWitness_exists_optimal_stationary_L3`: concrete instantiation on
  `twoAssetWitness`.

## Source correspondence

In `numresults.tex` (`arXiv:2105.15119v2`, ``):

- `FiniteHiddenState`, `MaintenanceNetwork.IsGeometric`,
  `MaintenanceNetwork.IsWithinDelayBound`,
  `finiteHiddenStepPMF`, `finiteHiddenCost`,
  `exists_optimal_stationary_geometric_L3`,
  `twoAssetWitness_exists_optimal_stationary_L3`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2105_15119

open ProbabilityTheory

private lemma integrable_of_bounded_countable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (f : α → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ a, |f a| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun a ↦ by rw [Real.norm_eq_abs]; exact hC a)

/-! ### Subsection 1: Finite hidden state space and geometric delay assumptions -/

/-- Elapsed-free hidden state for geometric $\mathbf{L}_3$ networks with delay bound `maxDelay`. -/
@[ext]
structure FiniteHiddenState {M : ℕ} (net : MaintenanceNetwork M) (maxDelay : ℕ) where
  /-- Degradation state $x_m \in \mathcal{N}_m$ of each asset $m$. -/
  state : (m : Fin M) → Fin (net.assets m).numStates
  /-- Current location $\ell \in \mathcal{M}$ of the maintenance engineer. -/
  loc : Fin M
  /-- Indicator $\iota$ of whether the engineer is currently performing maintenance. -/
  maintaining : Bool
  /-- Remaining busy time $\delta \in \{0, \dots, \mathrm{maxDelay}\}$. -/
  remTime : Fin (maxDelay + 1)

/-- Canonical tuple equivalence for `FiniteHiddenState`. -/
def FiniteHiddenState.equivTuple {M : ℕ} (net : MaintenanceNetwork M) (maxDelay : ℕ) :
    FiniteHiddenState net maxDelay ≃
      ((m : Fin M) → Fin (net.assets m).numStates) × Fin M × Bool × Fin (maxDelay + 1) where
  toFun s := (s.state, s.loc, s.maintaining, s.remTime)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv s := by cases s; rfl
  right_inv t := by rcases t with ⟨_, _, _, _⟩; rfl

/-- Decidable equality on `FiniteHiddenState`. -/
instance instDecidableEqFiniteHiddenState {M : ℕ} {net : MaintenanceNetwork M} {maxDelay : ℕ} :
    DecidableEq (FiniteHiddenState net maxDelay) :=
  Equiv.decidableEq (FiniteHiddenState.equivTuple net maxDelay)

/-- Finite enumeration of `FiniteHiddenState`. -/
instance instFintypeFiniteHiddenState {M : ℕ} {net : MaintenanceNetwork M} {maxDelay : ℕ} :
    Fintype (FiniteHiddenState net maxDelay) :=
  Fintype.ofEquiv _ (FiniteHiddenState.equivTuple net maxDelay).symm

/-- Discrete measurable space (`⊤`) on `FiniteHiddenState`. -/
instance instMeasurableSpaceFiniteHiddenState {M : ℕ} {net : MaintenanceNetwork M}
    {maxDelay : ℕ} : MeasurableSpace (FiniteHiddenState net maxDelay) := ⊤

/-- Discrete measurable singletons on `FiniteHiddenState`. -/
instance instDiscreteMeasurableSpaceFiniteHiddenState {M : ℕ} {net : MaintenanceNetwork M}
    {maxDelay : ℕ} : DiscreteMeasurableSpace (FiniteHiddenState net maxDelay) := ⟨fun _ ↦ trivial⟩

/-- Nonemptiness of `MaintAction M` (since `MaintAction.maintain` exists). -/
instance instNonemptyMaintAction {M : ℕ} : Nonempty (MaintAction M) := ⟨.maintain⟩

section GeometricReduction

variable {M : ℕ}

/-- Projection from `HiddenState` to `FiniteHiddenState`, forgetting `elapsed`. -/
def HiddenState.toFinite {net : MaintenanceNetwork M} (maxDelay : ℕ) (h : HiddenState net) :
    FiniteHiddenState net maxDelay where
  state := h.state; loc := h.loc; maintaining := h.maintaining
  remTime := ⟨min h.remTime maxDelay, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Embedding of `FiniteHiddenState` into `HiddenState` with zero elapsed times. -/
def FiniteHiddenState.toHidden {net : MaintenanceNetwork M} {maxDelay : ℕ}
    (s : FiniteHiddenState net maxDelay) : HiddenState net where
  state := s.state; loc := s.loc; maintaining := s.maintaining
  remTime := s.remTime.1; elapsed _ := 0

@[simp] lemma HiddenState.toFinite_toHidden {net : MaintenanceNetwork M} {maxDelay : ℕ}
    (s : FiniteHiddenState net maxDelay) : s.toHidden.toFinite maxDelay = s := by
  ext m <;> simp [HiddenState.toFinite, FiniteHiddenState.toHidden,
    min_eq_left (Nat.lt_succ_iff.mp s.remTime.2)]

/-- Geometric sojourn condition across all machines and non-failed degradation states. -/
def MaintenanceNetwork.IsGeometric (net : MaintenanceNetwork M) : Prop :=
  ∀ (m : Fin M) (x : Fin ((net.assets m).healthyStates + (net.assets m).alertStates)),
    ∃ (p : ℝ) (hp : p ∈ Set.Ioo 0 1), (net.assets m).stepLaw x = geometricPNatPMF hp

lemma MaintenanceNetwork.isGeometric_hazardProb_eq_zero {net : MaintenanceNetwork M}
    (hgeom : net.IsGeometric) (m : Fin M)
    (x : Fin ((net.assets m).healthyStates + (net.assets m).alertStates)) (t : ℕ) :
    (net.assets m).hazardProb x t = (net.assets m).hazardProb x 0 := by
  obtain ⟨p, hp, hstep⟩ := hgeom m x
  rw [(net.assets m).hazardProb_eq_of_stepLaw_geometric x hp hstep t,
    (net.assets m).hazardProb_eq_of_stepLaw_geometric x hp hstep 0]

/-- Delay-bound condition ensuring all travel and maintenance durations are at most `maxDelay`. -/
def MaintenanceNetwork.IsWithinDelayBound (net : MaintenanceNetwork M) (maxDelay : ℕ) : Prop :=
  (∀ i j : Fin M, net.travelTime i j ≤ maxDelay) ∧
    (∀ m : Fin M, (net.assets m).pmDuration ≤ maxDelay ∧ (net.assets m).cmDuration ≤ maxDelay)

/-- Natural delay bound of a `MaintenanceNetwork M`. -/
def networkMaxDelay (net : MaintenanceNetwork M) : ℕ :=
  max (Finset.univ.sup fun p : Fin M × Fin M ↦ net.travelTime p.1 p.2)
    (Finset.univ.sup fun m : Fin M ↦ max ((net.assets m).pmDuration : ℕ) (net.assets m).cmDuration)

/-- Every `MaintenanceNetwork M` satisfies `IsWithinDelayBound (networkMaxDelay net)`. -/
theorem isWithinDelayBound_networkMaxDelay (net : MaintenanceNetwork M) :
    net.IsWithinDelayBound (networkMaxDelay net) := by
  refine ⟨fun i j ↦ (Finset.le_sup (f := fun p : Fin M × Fin M ↦ net.travelTime p.1 p.2)
      (Finset.mem_univ (i, j))).trans (le_max_left _ _), fun m ↦ ⟨?_, ?_⟩⟩
  · exact ((le_max_left ((net.assets m).pmDuration : ℕ) _).trans (Finset.le_sup
      (f := fun m : Fin M ↦ max ((net.assets m).pmDuration : ℕ) (net.assets m).cmDuration)
      (Finset.mem_univ m))).trans (le_max_right _ _)
  · exact ((le_max_right ((net.assets m).pmDuration : ℕ) _).trans (Finset.le_sup
      (f := fun m : Fin M ↦ max ((net.assets m).pmDuration : ℕ) (net.assets m).cmDuration)
      (Finset.mem_univ m))).trans (le_max_right _ _)

/-! ### Subsection 2: Elapsed-free finite MDP kernel, cost, and admissible projection -/

/-- Elapsed-free finite-state transition kernel `finiteHiddenStepPMF s u`. -/
noncomputable def finiteHiddenStepPMF {net : MaintenanceNetwork M} {maxDelay : ℕ}
    (s : FiniteHiddenState net maxDelay) (u : MaintAction M) :
    PMF (FiniteHiddenState net maxDelay) :=
  (stepPMF s.toHidden u).map (HiddenState.toFinite maxDelay)
lemma finiteHiddenStepPMF_def {net : MaintenanceNetwork M} {maxDelay : ℕ}
    (s : FiniteHiddenState net maxDelay) (u : MaintAction M) :
    finiteHiddenStepPMF s u = (stepPMF s.toHidden u).map (HiddenState.toFinite maxDelay) := rfl

/-- Elapsed-free one-step network cost on `FiniteHiddenState`. -/
def finiteHiddenCost (net : MaintenanceNetwork M) {maxDelay : ℕ}
    (s : FiniteHiddenState net maxDelay) (u : MaintAction M) : ℝ :=
  stepCost net s.toHidden u
lemma finiteHiddenCost_def (net : MaintenanceNetwork M) {maxDelay : ℕ}
    (s : FiniteHiddenState net maxDelay) (u : MaintAction M) :
    finiteHiddenCost net s u = stepCost net s.toHidden u := rfl

/-- Admissible action set on `FiniteHiddenState`. -/
def finiteAdmissibleActions {net : MaintenanceNetwork M} {maxDelay : ℕ}
    (s : FiniteHiddenState net maxDelay) : Finset (MaintAction M) :=
  if s.remTime.1 = 0 then Finset.univ else {.travel s.loc}
@[simp, grind =] lemma mem_finiteAdmissibleActions_iff {net : MaintenanceNetwork M}
    {maxDelay : ℕ} {s : FiniteHiddenState net maxDelay} {u : MaintAction M} :
    u ∈ finiteAdmissibleActions s ↔ s.remTime.1 = 0 ∨ u = .travel s.loc := by
  rw [finiteAdmissibleActions]; split_ifs with hs <;> simp [hs]

/-- Projection of arbitrary actions onto `finiteAdmissibleActions s`. -/
def finiteEffectiveAction {net : MaintenanceNetwork M} {maxDelay : ℕ}
    (s : FiniteHiddenState net maxDelay) (u : MaintAction M) : MaintAction M :=
  if s.remTime.1 = 0 then u else .travel s.loc
lemma finiteEffectiveAction_mem {net : MaintenanceNetwork M} {maxDelay : ℕ}
    (s : FiniteHiddenState net maxDelay) (u : MaintAction M) :
    finiteEffectiveAction s u ∈ finiteAdmissibleActions s := by
  rw [finiteEffectiveAction]; split_ifs with hs <;> simp [hs]
lemma finiteEffectiveAction_eq_self {net : MaintenanceNetwork M} {maxDelay : ℕ}
    {s : FiniteHiddenState net maxDelay} {u : MaintAction M}
    (hu : u ∈ finiteAdmissibleActions s) : finiteEffectiveAction s u = u := by
  rw [finiteEffectiveAction]; split_ifs with hs
  exacts [rfl, ((mem_finiteAdmissibleActions_iff.mp hu).resolve_left hs).symm]

/-- Admissible-projected transition kernel on `FiniteHiddenState net maxDelay`. -/
noncomputable def finiteMDPKernel (net : MaintenanceNetwork M) (maxDelay : ℕ)
    (s : FiniteHiddenState net maxDelay) (u : MaintAction M) :
    PMF (FiniteHiddenState net maxDelay) :=
  finiteHiddenStepPMF s (finiteEffectiveAction s u)

/-- Admissible-projected negative-cost reward on `FiniteHiddenState net maxDelay`. -/
def finiteMDPReward (net : MaintenanceNetwork M) (maxDelay : ℕ)
    (s : FiniteHiddenState net maxDelay) (u : MaintAction M) : ℝ :=
  - finiteHiddenCost net s (finiteEffectiveAction s u)

/-- Lift of a stationary deterministic finite-state decision rule $d$ to `HistoryPolicy`,
defaulting to `.travel h.loc` outside `remTime ≤ maxDelay` so admissibility holds everywhere. -/
noncomputable def stationaryFinitePolicy (net : MaintenanceNetwork M) (maxDelay : ℕ)
    (d : FiniteHiddenState net maxDelay → MaintAction M) : HistoryPolicy net :=
  HistoryPolicy.stationaryHidden fun h ↦
    if h.remTime ≤ maxDelay then PMF.pure (d (h.toFinite maxDelay)) else PMF.pure (.travel h.loc)

lemma stationaryFinitePolicy_choose (net : MaintenanceNetwork M) (maxDelay : ℕ)
    (d : FiniteHiddenState net maxDelay → MaintAction M) (t : ℕ)
    (hs : Fin (t + 1) → NetworkState net) (as : Fin t → MaintAction M) :
    (stationaryFinitePolicy net maxDelay d).choose t hs as =
      if (hs ⟨t, Nat.lt_succ_self t⟩).hidden.remTime ≤ maxDelay
      then PMF.pure (d ((hs ⟨t, Nat.lt_succ_self t⟩).hidden.toFinite maxDelay))
      else PMF.pure (.travel (hs ⟨t, Nat.lt_succ_self t⟩).hidden.loc) := rfl

lemma stationaryFinitePolicy_isAdmissible {net : MaintenanceNetwork M} {maxDelay : ℕ}
    {d : FiniteHiddenState net maxDelay → MaintAction M}
    (hd : ∀ s, d s ∈ finiteAdmissibleActions s) :
    (stationaryFinitePolicy net maxDelay d).IsAdmissible := by
  refine HistoryPolicy.isAdmissible_stationaryHidden _ fun h u hu ↦ ?_
  by_cases hrem : h.remTime ≤ maxDelay
  · simp only [hrem, ↓reduceIte, PMF.mem_support_iff, PMF.pure_apply] at hu
    have heq : u = d (h.toFinite maxDelay) := by by_contra hne; exact hu (ite_eq_right hne)
    rcases mem_finiteAdmissibleActions_iff.mp (heq ▸ hd (h.toFinite maxDelay)) with hr0 | hloc
    · refine mem_admissibleActions_iff.mpr (Or.inl ?_)
      change min h.remTime maxDelay = 0 at hr0; rwa [min_eq_left hrem] at hr0
    · exact mem_admissibleActions_iff.mpr (Or.inr hloc)
  · simp only [hrem, ↓reduceIte, PMF.mem_support_iff, PMF.pure_apply] at hu
    exact mem_admissibleActions_iff.mpr (Or.inr (by by_contra hne; exact hu (ite_eq_right hne)))

/-! ### Subsection 3: Geometric marginalization and telescoping optimality -/

private lemma finProdPMF_map_comp {N : ℕ} {α β : Fin N → Type*}
    (P : (m : Fin N) → PMF (α m)) (f : (m : Fin N) → α m → β m) :
    (finProdPMF P).map (fun w m ↦ f m (w m)) = finProdPMF fun m ↦ (P m).map (f m) := by
  induction N with
  | zero => rw [finProdPMF_zero, finProdPMF_zero, PMF.pure_map]; congr 1; funext m; exact m.elim0
  | succ N ih =>
    rw [finProdPMF_succ, finProdPMF_succ, PMF.map_bind]
    have hbind : (P 0).bind (fun x₀ ↦
        (((finProdPMF fun i ↦ P i.succ).map (Fin.cons x₀)).map fun w m ↦ f m (w m))) =
        (P 0).bind (fun x₀ ↦
          (finProdPMF fun i ↦ (P i.succ).map (f i.succ)).map (Fin.cons (f 0 x₀))) := by
      congr 1; funext x₀
      rw [PMF.map_comp, ← ih (fun i ↦ P i.succ) (fun i ↦ f i.succ), PMF.map_comp]
      congr 1; funext g m; exact Fin.cases rfl (fun _ ↦ rfl) m
    rw [hbind, PMF.bind_map]; rfl

private lemma bernoulliChoicePMF_map_fst {α : Type*} (a₀ a₁ : α) (b₀ b₁ : ℕ) (hb : b₀ ≠ b₁)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliChoicePMF (a₀, b₀) (a₁, b₁) p hp0 hp1).map Prod.fst =
      bernoulliChoicePMF a₀ a₁ p hp0 hp1 := by
  classical
  ext x; rw [PMF.map_apply, bernoulliChoicePMF_apply]
  have hne : (a₀, b₀) ≠ (a₁, b₁) := fun h ↦ hb (congrArg Prod.snd h)
  rw [tsum_eq_sum (s := {(a₀, b₀), (a₁, b₁)})]
  · rw [Finset.sum_pair hne, bernoulliChoicePMF_apply_left hne, bernoulliChoicePMF_apply_right hne]
  · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    rw [bernoulliChoicePMF_apply_other hz.1 hz.2, ite_self]

private lemma machineStepPMF_nonFailed_map_fst {net : MaintenanceNetwork M}
    (hgeom : net.IsGeometric) (k : Fin M) {x y : Fin (net.assets k).numStates} (heq : x = y)
    (hx : x ≠ (net.assets k).failedIdx) (hy : y ≠ (net.assets k).failedIdx) (e₁ e₂ : ℕ) :
    (bernoulliChoicePMF ((net.assets k).succState hx, 0) (x, e₁ + 1)
        ((net.assets k).hazardProb ((net.assets k).toNonFailed hx) e₁)
        ((net.assets k).hazardProb_nonneg _ _) ((net.assets k).hazardProb_le_one _ _)).map
        Prod.fst =
      (bernoulliChoicePMF ((net.assets k).succState hy, 0) (y, e₂ + 1)
        ((net.assets k).hazardProb ((net.assets k).toNonFailed hy) e₂)
        ((net.assets k).hazardProb_nonneg _ _) ((net.assets k).hazardProb_le_one _ _)).map
        Prod.fst := by
  subst heq
  rw [bernoulliChoicePMF_map_fst _ _ _ _ (Nat.succ_ne_zero _).symm,
    bernoulliChoicePMF_map_fst _ _ _ _ (Nat.succ_ne_zero _).symm]
  classical
  ext z
  simp only [bernoulliChoicePMF_apply,
    MaintenanceNetwork.isGeometric_hazardProb_eq_zero hgeom k _ e₁,
    MaintenanceNetwork.isGeometric_hazardProb_eq_zero hgeom k _ e₂]

private lemma stepPMF_map_toFinite_eq {net : MaintenanceNetwork M} {maxDelay : ℕ}
    (hgeom : net.IsGeometric) {h : HiddenState net} (hrem : h.remTime ≤ maxDelay)
    (u : MaintAction M) :
    (stepPMF h u).map (HiddenState.toFinite maxDelay) =
      finiteHiddenStepPMF (h.toFinite maxDelay) u := by
  let h₀ : HiddenState net := ⟨h.state, h.loc, h.maintaining, h.remTime, fun _ ↦ 0⟩
  have hh0 : h₀ = (h.toFinite maxDelay).toHidden :=
    HiddenState.ext rfl rfl rfl (min_eq_left hrem).symm rfl
  have actionStep_fields : (actionStep h u).state = (actionStep h₀ u).state ∧
      (actionStep h u).loc = (actionStep h₀ u).loc ∧
      (actionStep h u).maintaining = (actionStep h₀ u).maintaining ∧
      (actionStep h u).remTime = (actionStep h₀ u).remTime := by
    cases u with
    | travel _ => rw [actionStep_travel_def, actionStep_travel_def]; split_ifs <;> simp [h₀]
    | maintain =>
      by_cases hf : h.state h.loc = (net.assets h.loc).failedIdx
      · rw [actionStep_maintain_of_eq_failed h hf, actionStep_maintain_of_eq_failed h₀ hf]
        simp [h₀]
      · rw [actionStep_maintain_of_ne_failed h hf, actionStep_maintain_of_ne_failed h₀ hf]
        simp [h₀]
  rcases actionStep_fields with ⟨hs, hl, hm, hr⟩
  have hmach : ∀ k : Fin M, (machineStepPMF (actionStep h u) k).map Prod.fst =
      (machineStepPMF (actionStep h₀ u) k).map Prod.fst := by
    intro k
    have hcomp_iff : ((actionStep h u).loc = k ∧ (actionStep h u).maintaining = true ∧
        (actionStep h u).remTime = 1) ↔ ((actionStep h₀ u).loc = k ∧
        (actionStep h₀ u).maintaining = true ∧ (actionStep h₀ u).remTime = 1) := by rw [hl, hm, hr]
    by_cases hc : (actionStep h u).loc = k ∧ (actionStep h u).maintaining = true ∧
        (actionStep h u).remTime = 1
    · rw [machineStepPMF_of_completing hc, machineStepPMF_of_completing (hcomp_iff.mp hc)]
    · have hc0 := fun hc0 ↦ hc (hcomp_iff.mpr hc0)
      by_cases hf : (actionStep h u).state k = (net.assets k).failedIdx
      · rw [machineStepPMF_of_failed hc hf, machineStepPMF_of_failed hc0 (hs ▸ hf),
          PMF.pure_map, PMF.pure_map]
      · have hf0 : (actionStep h₀ u).state k ≠ (net.assets k).failedIdx := hs ▸ hf
        rw [machineStepPMF_of_nonFailed hc hf, machineStepPMF_of_nonFailed hc0 hf0]
        exact machineStepPMF_nonFailed_map_fst hgeom k (congr_fun hs k) hf hf0
          ((actionStep h u).elapsed k) ((actionStep h₀ u).elapsed k)
  rw [finiteHiddenStepPMF_def, ← hh0, stepPMF_def, stepPMF_def, PMF.map_comp, PMF.map_comp]
  let g : ((m : Fin M) → Fin (net.assets m).numStates) → FiniteHiddenState net maxDelay :=
    fun st ↦ ⟨st, (actionStep h₀ u).loc, (actionStep h₀ u).maintaining,
      ⟨min ((actionStep h₀ u).remTime - 1) maxDelay, Nat.lt_succ_of_le (min_le_right _ _)⟩⟩
  have h1 : (HiddenState.toFinite maxDelay ∘
      assembleHiddenState (actionStep h u).loc (actionStep h u).maintaining
        ((actionStep h u).remTime - 1)) = g ∘ fun w m ↦ (w m).1 := by
    funext w; exact FiniteHiddenState.ext rfl hl hm (Fin.ext (by rw [hr]; rfl))
  have h2 : (HiddenState.toFinite maxDelay ∘
      assembleHiddenState (actionStep h₀ u).loc (actionStep h₀ u).maintaining
        ((actionStep h₀ u).remTime - 1)) = g ∘ fun w m ↦ (w m).1 := rfl
  rw [h1, h2, ← PMF.map_comp, ← PMF.map_comp, finProdPMF_map_comp, finProdPMF_map_comp]
  congr 1; simp_rw [hmach]

private lemma stepCost_eq_finiteHiddenCost {net : MaintenanceNetwork M} {maxDelay : ℕ}
    {h : HiddenState net} (_hrem : h.remTime ≤ maxDelay) (u : MaintAction M) :
    stepCost net h u = finiteHiddenCost net (h.toFinite maxDelay) u := by
  rw [finiteHiddenCost_def]
  let o : ObsState M := ⟨h.obsPhase, h.loc, h.maintaining, h.remTime, fun _ ↦ 0⟩
  exact (obsStepCost_eq_stepCost net (h := h) (o := o) u (fun _ ↦ rfl) rfl).symm.trans
    (obsStepCost_eq_stepCost net (h := (h.toFinite maxDelay).toHidden) (o := o) u
      (fun _ ↦ rfl) rfl)

private lemma actionStep_remTime_le {net : MaintenanceNetwork M} {maxDelay : ℕ}
    (hdelay : net.IsWithinDelayBound maxDelay) {h : HiddenState net} (hrem : h.remTime ≤ maxDelay)
    (u : MaintAction M) : (actionStep h u).remTime ≤ maxDelay := by
  cases u with
  | travel _ => rw [actionStep_travel_def]; split_ifs; exacts [hrem, hdelay.1 h.loc _]
  | maintain =>
    by_cases hf : h.state h.loc = (net.assets h.loc).failedIdx
    · rw [actionStep_maintain_of_eq_failed h hf]; exact (hdelay.2 h.loc).2
    · rw [actionStep_maintain_of_ne_failed h hf]; exact (hdelay.2 h.loc).1

private lemma remTime_le_of_mem_support_stepPMF {net : MaintenanceNetwork M} {maxDelay : ℕ}
    (hdelay : net.IsWithinDelayBound maxDelay) {h h' : HiddenState net}
    (hrem : h.remTime ≤ maxDelay) {u : MaintAction M} (hs : h' ∈ (stepPMF h u).support) :
    h'.remTime ≤ maxDelay := by
  rw [PMF.mem_support_iff, stepPMF_apply] at hs; split_ifs at hs with heng
  · rw [heng.2.2]; exact (Nat.sub_le _ _).trans (actionStep_remTime_le hdelay hrem u)
  · exact absurd rfl hs

private lemma finiteHiddenState_abs_bound {net : MaintenanceNetwork M} {maxDelay : ℕ}
    (v : FiniteHiddenState net maxDelay → ℝ) :
    ∃ C : ℝ, ∀ s : FiniteHiddenState net maxDelay, |v s| ≤ C := by
  by_cases hne : Nonempty (FiniteHiddenState net maxDelay)
  · obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s ↦ |v s|)
    exact ⟨|v s|, fun s' ↦ hs ▸ Finset.le_sup' (fun s ↦ |v s|) (Finset.mem_univ s')⟩
  · exact ⟨0, fun s ↦ False.elim (hne ⟨s⟩)⟩

private lemma policyTrajMeasure_ae_invariant {net : MaintenanceNetwork M}
    (π : HistoryPolicy net) {maxDelay : ℕ} (hdelay : net.IsWithinDelayBound maxDelay)
    {s₀ : NetworkState net} (hs₀ : s₀.hidden.remTime ≤ maxDelay) (t : ℕ) :
    ∀ᵐ ω ∂(policyTrajMeasure net π s₀), (ω t).1.hidden.remTime ≤ maxDelay ∧
        (π.IsAdmissible → (ω t).2 ∈ admissibleActions (ω t).1.hidden) :=
  policyTrajMeasure_ae_of_step net π s₀
    (fun x ↦ x.1.hidden.remTime ≤ maxDelay ∧
      (π.IsAdmissible → x.2 ∈ admissibleActions x.1.hidden))
    (fun u₀ hu₀ ↦ ⟨hs₀, fun hadm ↦ hadm 0 _ _ u₀ hu₀⟩)
    (fun n xs s' u' hxs hs' hu' ↦ ⟨remTime_le_of_mem_support_stepPMF hdelay hxs.1
      (mem_support_networkStepPMF_iff.mp hs').1, fun hadm ↦ by
        have h := hadm (n + 1) _ _ u' hu'
        have hsnoc : ∀ (f : Fin (n + 1) → NetworkState net),
            @Fin.snoc (n + 1) (fun _ ↦ NetworkState net) f s'
              ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = s' :=
          fun f ↦ @Fin.snoc_last (n + 1) (fun _ ↦ NetworkState net) s' f
        rwa [hsnoc] at h⟩) t

private lemma integrable_traj_eval {net : MaintenanceNetwork M} (π : HistoryPolicy net)
    (s₀ : NetworkState net) (f : NetworkState net × MaintAction M → ℝ) (C : ℝ)
    (hC : ∀ p, |f p| ≤ C) (t : ℕ) :
    Integrable (fun ω : ℕ → NetworkState net × MaintAction M ↦ f (ω t))
      (policyTrajMeasure net π s₀) :=
  integrable_of_bounded_countable _ ((measurable_of_countable f).comp (measurable_pi_apply t)) C
    fun _ ↦ hC _

private lemma policyTrajMeasure_oneStep_identity {net : MaintenanceNetwork M}
    (π : HistoryPolicy net) {maxDelay : ℕ} (hgeom : net.IsGeometric)
    (hdelay : net.IsWithinDelayBound maxDelay) {γ : ℝ} (hγ0 : 0 ≤ γ)
    {s₀ : NetworkState net} (hs₀ : s₀.hidden.remTime ≤ maxDelay)
    (v : FiniteHiddenState net maxDelay → ℝ) (t : ℕ) :
    ∫ ω, stepCost net (ω t).1.hidden (ω t).2 ∂(policyTrajMeasure net π s₀) -
      ∫ ω, (- v ((ω t).1.hidden.toFinite maxDelay) +
        γ * v ((ω (t + 1)).1.hidden.toFinite maxDelay)) ∂(policyTrajMeasure net π s₀) =
      ∫ xs, (finiteHiddenCost net ((xs ⟨t, Finset.mem_Iic.2 le_rfl⟩).1.hidden.toFinite maxDelay)
          (xs ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 +
        v ((xs ⟨t, Finset.mem_Iic.2 le_rfl⟩).1.hidden.toFinite maxDelay) -
        γ * ∑ s' : FiniteHiddenState net maxDelay,
          (finiteHiddenStepPMF ((xs ⟨t, Finset.mem_Iic.2 le_rfl⟩).1.hidden.toFinite maxDelay)
            (xs ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 s').toReal * v s')
        ∂((policyTrajMeasure net π s₀).map (Preorder.frestrictLe t)) := by
  let idx_t : Finset.Iic t := ⟨t, Finset.mem_Iic.2 le_rfl⟩
  let f : (Π _ : Finset.Iic t, NetworkState net × MaintAction M) →
      (NetworkState net × MaintAction M) → ℝ :=
    fun xs y ↦ stepCost net (xs idx_t).1.hidden (xs idx_t).2 +
      v ((xs idx_t).1.hidden.toFinite maxDelay) - γ * v (y.1.hidden.toFinite maxDelay)
  obtain ⟨Cv, hCv⟩ := finiteHiddenState_abs_bound v
  have hf_int : Integrable f.uncurry
      ((policyTrajMeasure net π s₀).map (Preorder.frestrictLe t) ⊗ₘ policyTrajKernel net π t) := by
    refine integrable_of_bounded_countable _ (measurable_of_countable _)
      (networkCostBound net + Cv + γ * Cv) fun ⟨xs, y⟩ ↦ ?_
    have h1 : |stepCost net (xs idx_t).1.hidden (xs idx_t).2| ≤ networkCostBound net := by
      rw [abs_of_nonneg (stepCost_nonneg net _ _)]; exact stepCost_le_bound net _ _
    have h2 := hCv ((xs idx_t).1.hidden.toFinite maxDelay)
    have h3 := hCv (y.1.hidden.toFinite maxDelay)
    calc |f xs y| ≤ (|stepCost net (xs idx_t).1.hidden (xs idx_t).2| +
            |v ((xs idx_t).1.hidden.toFinite maxDelay)|) + γ * |v (y.1.hidden.toFinite maxDelay)| :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) (by rw [abs_mul, abs_of_nonneg hγ0]))
      _ ≤ networkCostBound net + Cv + γ * Cv := by gcongr
  have hf_map : AEStronglyMeasurable (Function.uncurry f)
      ((policyTrajMeasure net π s₀).map (fun ω ↦ (Preorder.frestrictLe t ω, ω (t + 1)))) := by
    rw [policyTrajMeasure_def, ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
    exact hf_int.1
  have hcomp_int := Measure.integral_compProd hf_int
  change _ = _ at hcomp_int
  rw [policyTrajMeasure_def, Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    integral_map ((Preorder.measurable_frestrictLe t).prodMk
      (measurable_pi_apply (t + 1))).aemeasurable hf_map] at hcomp_int
  rw [← policyTrajMeasure_def] at hcomp_int
  let costFn : NetworkState net × MaintAction M → ℝ := fun p ↦ stepCost net p.1.hidden p.2
  let phi : NetworkState net × MaintAction M → ℝ := fun p ↦ v (p.1.hidden.toFinite maxDelay)
  have hc_int := integrable_traj_eval π s₀ costFn (networkCostBound net)
    (fun p ↦ by rw [abs_of_nonneg (stepCost_nonneg net _ _)]; exact stepCost_le_bound net _ _) t
  have hv1_int := integrable_traj_eval π s₀ phi Cv (fun p ↦ hCv _) t
  have hv2_int := integrable_traj_eval π s₀ (fun p ↦ γ * phi p) (γ * Cv)
    (fun p ↦ by
      rw [abs_mul, abs_of_nonneg hγ0]; exact mul_le_mul_of_nonneg_left (hCv _) hγ0) (t + 1)
  have heq' : (fun ω : ℕ → NetworkState net × MaintAction M ↦
        f (Preorder.frestrictLe t ω) (ω (t + 1))) =
      (fun ω ↦ costFn (ω t)) - ((fun ω ↦ - phi (ω t)) + (fun ω ↦ γ * phi (ω (t + 1)))) := by
    ext ω; simp [f, costFn, phi, idx_t]; ring
  have hsub : ∫ ω : ℕ → NetworkState net × MaintAction M,
        f (Preorder.frestrictLe t ω) (ω (t + 1)) ∂(policyTrajMeasure net π s₀) =
      ∫ ω, costFn (ω t) ∂(policyTrajMeasure net π s₀) -
        ∫ ω, (- phi (ω t) + γ * phi (ω (t + 1))) ∂(policyTrajMeasure net π s₀) := by
    have hdiff := integral_sub hc_int (hv1_int.neg.add hv2_int)
    change _ = ∫ ω : ℕ → NetworkState net × MaintAction M, costFn (ω t) ∂_ -
      ∫ ω : ℕ → NetworkState net × MaintAction M, (- phi (ω t) + γ * phi (ω (t + 1))) ∂_ at hdiff
    rwa [heq']
  change ∫ ω, costFn (ω t) ∂(policyTrajMeasure net π s₀) -
    ∫ ω, (- phi (ω t) + γ * phi (ω (t + 1))) ∂(policyTrajMeasure net π s₀) = _
  dsimp only [Function.uncurry] at hcomp_int
  rw [← hsub, hcomp_int]
  refine integral_congr_ae ?_
  have hae_t : ∀ᵐ xs ∂((policyTrajMeasure net π s₀).map (Preorder.frestrictLe t)),
      (xs idx_t).1.hidden.remTime ≤ maxDelay := by
    rw [ae_iff, Measure.map_apply (Preorder.measurable_frestrictLe t) MeasurableSet.of_discrete]
    have hae := policyTrajMeasure_ae_invariant π hdelay hs₀ t; rw [ae_iff] at hae
    refine measure_mono_null (fun ω hω ↦ ?_) hae
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢; intro h; exact hω h.1
  filter_upwards [hae_t] with xs hrem_t
  set st := (xs idx_t).1; set ut := (xs idx_t).2; set ft := st.hidden.toFinite maxDelay
  have hint_y : ∫ y, f xs y ∂(policyTrajKernel net π t xs) = stepCost net st.hidden ut + v ft -
      γ * ∫ y, v (y.1.hidden.toFinite maxDelay) ∂(policyTrajKernel net π t xs) := by
    have hm_v := integrable_of_bounded_countable (μ := policyTrajKernel net π t xs)
      (fun y ↦ γ * v (y.1.hidden.toFinite maxDelay)) (measurable_of_countable _) (γ * Cv)
      fun y ↦ by rw [abs_mul, abs_of_nonneg hγ0]; exact mul_le_mul_of_nonneg_left (hCv _) hγ0
    change ∫ y, ((stepCost net st.hidden ut + v ft) -
        γ * v (y.1.hidden.toFinite maxDelay)) ∂(policyTrajKernel net π t xs) = _
    rw [integral_sub (integrable_const _) hm_v, integral_const_mul]; simp
  have hmarg : ∫ y, v (y.1.hidden.toFinite maxDelay) ∂(policyTrajKernel net π t xs) =
      ∑ s' : FiniteHiddenState net maxDelay, (finiteHiddenStepPMF ft ut s').toReal * v s' := by
    rw [policyTrajKernel_def, Kernel.ofFunOfCountable, Kernel.coe_mk]
    change ∫ y, (v ∘ fun y : NetworkState net × MaintAction M ↦ y.1.hidden.toFinite maxDelay) y
        ∂((networkStepPMF st ut).bind _).toMeasure = _
    have hmap_pmf : ∀ (q : NetworkState net → PMF (MaintAction M)),
        ((networkStepPMF st ut).bind fun s' ↦ (q s').map fun u' ↦ (s', u')).map
          (fun y : NetworkState net × MaintAction M ↦ y.1.hidden.toFinite maxDelay) =
          finiteHiddenStepPMF ft ut := by
      intro q
      rw [PMF.map_bind]
      have hstep1 : (networkStepPMF st ut).bind (fun s' ↦
          ((q s').map (fun u' ↦ (s', u'))).map
            (fun y ↦ y.1.hidden.toFinite maxDelay)) =
          (networkStepPMF st ut).map (fun s' ↦ s'.hidden.toFinite maxDelay) := by
        congr 1; funext s'; rw [PMF.map_comp]
        exact PMF.map_const (q s') (s'.hidden.toFinite maxDelay)
      have hcomp_fn : (fun s' : NetworkState net ↦ s'.hidden.toFinite maxDelay) =
          HiddenState.toFinite maxDelay ∘ NetworkState.hidden := rfl
      rw [hstep1, hcomp_fn, ← PMF.map_comp, map_hidden_networkStepPMF,
        stepPMF_map_toFinite_eq hgeom hrem_t ut]
    let p_step := (networkStepPMF st ut).bind fun s' ↦
      (π.choose (t + 1)
        (Fin.snoc (fun i : Fin (t + 1) ↦
          (xs ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩).1) s')
        (fun i : Fin (t + 1) ↦
          (xs ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩).2)).map fun u' ↦ (s', u')
    have hm_eq : p_step.toMeasure.map
        (fun y : NetworkState net × MaintAction M ↦ y.1.hidden.toFinite maxDelay) =
        (finiteHiddenStepPMF ft ut).toMeasure := by
      rw [PMF.toMeasure_map (f := fun y : NetworkState net × MaintAction M ↦
          y.1.hidden.toFinite maxDelay) p_step (measurable_of_countable _)]
      exact congrArg PMF.toMeasure (hmap_pmf _)
    have hint_v := integrable_of_bounded_countable (μ := (finiteHiddenStepPMF ft ut).toMeasure)
      v (measurable_of_countable _) Cv hCv
    have hint_v' : AEStronglyMeasurable v
        (p_step.toMeasure.map
          (fun y : NetworkState net × MaintAction M ↦ y.1.hidden.toFinite maxDelay)) := by
      rw [hm_eq]; exact hint_v.aestronglyMeasurable
    change ∫ y, v (y.1.hidden.toFinite maxDelay) ∂p_step.toMeasure = _
    rw [← integral_map (measurable_of_countable _).aemeasurable hint_v', hm_eq,
      PMF.integral_eq_sum]
    simp [smul_eq_mul]
  rw [hint_y, hmarg, stepCost_eq_finiteHiddenCost hrem_t ut]

private lemma tendsto_bellman_telescope {net : MaintenanceNetwork M}
    (π : HistoryPolicy net) {maxDelay : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s₀ : NetworkState net) (v : FiniteHiddenState net maxDelay → ℝ) :
    Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.range (T + 1), γ ^ t * ∫ ω,
        (- v ((ω t).1.hidden.toFinite maxDelay) + γ * v ((ω (t + 1)).1.hidden.toFinite maxDelay))
        ∂(policyTrajMeasure net π s₀))
      atTop (𝓝 (- v (s₀.hidden.toFinite maxDelay))) := by
  let μ := policyTrajMeasure net π s₀
  let phi : NetworkState net × MaintAction M → ℝ := fun p ↦ v (p.1.hidden.toFinite maxDelay)
  obtain ⟨Cv, hCv⟩ := finiteHiddenState_abs_bound v
  have hv_int (t : ℕ) := integrable_traj_eval π s₀ phi Cv (fun p ↦ hCv _) t
  have h0_eq : ∫ ω, phi (ω 0) ∂μ = v (s₀.hidden.toFinite maxDelay) := by
    have hae0 := policyTrajMeasure_ae_zero net π s₀ (fun x ↦ x.1 = s₀) (fun _ _ ↦ rfl)
    rw [integral_congr_ae (hae0.mono fun ω hω ↦ show phi (ω 0) = v (s₀.hidden.toFinite maxDelay)
      by simp [phi, hω])]; simp
  have htel : ∀ T : ℕ, (∑ t ∈ Finset.range (T + 1),
        γ ^ t * ∫ ω, (- phi (ω t) + γ * phi (ω (t + 1))) ∂μ) =
      - v (s₀.hidden.toFinite maxDelay) + γ ^ (T + 1) * ∫ ω, phi (ω (T + 1)) ∂μ := by
    intro T
    have hterm : ∀ t : ℕ, γ ^ t * ∫ ω, (- phi (ω t) + γ * phi (ω (t + 1))) ∂μ =
        γ ^ (t + 1) * ∫ ω, phi (ω (t + 1)) ∂μ - γ ^ t * ∫ ω, phi (ω t) ∂μ := fun t ↦ by
      have hadd := integral_add (hv_int t).neg ((hv_int (t + 1)).const_mul γ)
      have hadd' : ∫ ω, (- phi (ω t) + γ * phi (ω (t + 1))) ∂μ =
          - ∫ ω, phi (ω t) ∂μ + γ * ∫ ω, phi (ω (t + 1)) ∂μ := by
        simpa [Pi.add_apply, Pi.neg_apply, integral_neg, integral_const_mul] using hadd
      rw [hadd', pow_succ]; ring
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun k ↦ γ ^ k * ∫ ω, phi (ω k) ∂μ) (T + 1), pow_zero, one_mul, h0_eq]
    ring
  have hzero : Tendsto (fun T : ℕ ↦ γ ^ (T + 1) * ∫ ω, phi (ω (T + 1)) ∂μ) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound_pow : Tendsto (fun T : ℕ ↦ γ ^ (T + 1) * Cv) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).comp
        (tendsto_add_atTop_nat 1)).mul tendsto_const_nhds
    refine squeeze_zero (fun T ↦ norm_nonneg _) (fun T ↦ ?_) hbound_pow
    rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 _)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0 _)
    rw [← Real.norm_eq_abs]
    calc ‖∫ ω, phi (ω (T + 1)) ∂μ‖ ≤ ∫ ω, ‖phi (ω (T + 1))‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℕ → NetworkState net × MaintAction M, Cv ∂μ :=
          integral_mono (hv_int (T + 1)).norm (integrable_const _)
            (fun ω ↦ by rw [Real.norm_eq_abs]; exact hCv _)
      _ = Cv := by simp
  exact Tendsto.congr (fun T ↦ (htel T).symm) (by simpa using tendsto_const_nhds.add hzero)

private lemma sum_pow_mul_integral_stepCost_eq {net : MaintenanceNetwork M}
    (π : HistoryPolicy net) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s₀ : NetworkState net) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), γ ^ t * ∫ ω, stepCost net (ω t).1.hidden (ω t).2
        ∂(policyTrajMeasure net π s₀) =
      ∫ ω, finiteHorizonPathCost net γ T ω ∂(policyTrajMeasure net π s₀) := by
  let costFn : NetworkState net × MaintAction M → ℝ := fun p ↦ stepCost net p.1.hidden p.2
  have hc_int (t : ℕ) : Integrable (fun ω : ℕ → NetworkState net × MaintAction M ↦
      γ ^ t * costFn (ω t)) (policyTrajMeasure net π s₀) :=
    integrable_of_bounded_countable _ (measurable_const.mul
      ((measurable_of_countable costFn).comp (measurable_pi_apply t))) (networkCostBound net)
      fun ω ↦ by
        rw [abs_mul, abs_pow, abs_of_nonneg hγ0, abs_of_nonneg (stepCost_nonneg net _ _)]
        exact (mul_le_of_le_one_left (stepCost_nonneg net _ _)
          (pow_le_one₀ hγ0 hγ1.le)).trans (stepCost_le_bound net _ _)
  simp only [finiteHorizonPathCost_def]
  rw [integral_finsetSum _ fun t _ ↦ hc_int t]
  exact Finset.sum_congr rfl fun t _ ↦ (integral_const_mul _ _).symm

private lemma discountedPolicyCost_ge_neg_optValue {net : MaintenanceNetwork M}
    (π : HistoryPolicy net) {maxDelay : ℕ} (hgeom : net.IsGeometric)
    (hdelay : net.IsWithinDelayBound maxDelay) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {s₀ : NetworkState net} (hs₀ : s₀.hidden.remTime ≤ maxDelay) (hadm : π.IsAdmissible) :
    - optValue (finiteMDPKernel net maxDelay) (finiteMDPReward net maxDelay) hγ0 hγ1
        (s₀.hidden.toFinite maxDelay) ≤ discountedPolicyCost net π γ s₀ := by
  let P := finiteMDPKernel net maxDelay; let r := finiteMDPReward net maxDelay
  let v := optValue P r hγ0 hγ1; let μ := policyTrajMeasure net π s₀
  have hstep : ∀ t : ℕ, ∫ ω, (- v ((ω t).1.hidden.toFinite maxDelay) +
      γ * v ((ω (t + 1)).1.hidden.toFinite maxDelay)) ∂μ ≤
      ∫ ω, stepCost net (ω t).1.hidden (ω t).2 ∂μ := by
    intro t
    have hid := policyTrajMeasure_oneStep_identity π hgeom hdelay hγ0 hs₀ v t
    have hnonneg : 0 ≤ ∫ xs, (finiteHiddenCost net
          ((xs ⟨t, Finset.mem_Iic.2 le_rfl⟩).1.hidden.toFinite maxDelay)
          (xs ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 +
        v ((xs ⟨t, Finset.mem_Iic.2 le_rfl⟩).1.hidden.toFinite maxDelay) -
        γ * ∑ s' : FiniteHiddenState net maxDelay,
          (finiteHiddenStepPMF ((xs ⟨t, Finset.mem_Iic.2 le_rfl⟩).1.hidden.toFinite maxDelay)
            (xs ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 s').toReal * v s')
        ∂(μ.map (Preorder.frestrictLe t)) := by
      refine integral_nonneg_of_ae ?_
      have hae_t : ∀ᵐ xs ∂(μ.map (Preorder.frestrictLe t)),
          (xs ⟨t, Finset.mem_Iic.2 le_rfl⟩).1.hidden.remTime ≤ maxDelay ∧
          (xs ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 ∈
            admissibleActions (xs ⟨t, Finset.mem_Iic.2 le_rfl⟩).1.hidden := by
        rw [ae_iff, Measure.map_apply (Preorder.measurable_frestrictLe t) MeasurableSet.of_discrete]
        have hae := policyTrajMeasure_ae_invariant π hdelay hs₀ t; rw [ae_iff] at hae
        refine measure_mono_null (fun ω hω ↦ ?_) hae
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
        intro ⟨hr, ha⟩; exact hω ⟨hr, ha hadm⟩
      filter_upwards [hae_t] with xs ⟨_, hadm_t⟩
      set ft := (xs ⟨t, Finset.mem_Iic.2 le_rfl⟩).1.hidden.toFinite maxDelay
      set ut := (xs ⟨t, Finset.mem_Iic.2 le_rfl⟩).2
      have hadm_fin : ut ∈ finiteAdmissibleActions ft := by
        rw [mem_admissibleActions_iff] at hadm_t; rw [mem_finiteAdmissibleActions_iff]
        rcases hadm_t with hr | hl
        · left; simp [ft, HiddenState.toFinite, hr]
        · right; exact hl
      have hle := bellmanActionVal_le_optBellmanOp P r γ v ft ut
      rw [congr_fun (optBellmanOp_optValue P r hγ0 hγ1) ft] at hle
      have hle' : - finiteHiddenCost net ft ut +
          γ * ∑ s' : FiniteHiddenState net maxDelay, (finiteHiddenStepPMF ft ut s').toReal * v s' ≤
          v ft := by
        simpa [P, r, finiteMDPKernel, finiteMDPReward, finiteEffectiveAction_eq_self hadm_fin,
          bellmanActionVal_def] using hle
      change 0 ≤ finiteHiddenCost net ft ut + v ft -
        γ * ∑ s' : FiniteHiddenState net maxDelay, (finiteHiddenStepPMF ft ut s').toReal * v s'
      linarith
    linarith [hid, hnonneg]
  have hT_le : ∀ T : ℕ, (∑ t ∈ Finset.range (T + 1),
        γ ^ t * ∫ ω, (- v ((ω t).1.hidden.toFinite maxDelay) +
          γ * v ((ω (t + 1)).1.hidden.toFinite maxDelay)) ∂μ) ≤
      ∫ ω, finiteHorizonPathCost net γ T ω ∂μ := by
    intro T; rw [← sum_pow_mul_integral_stepCost_eq π hγ0 hγ1 s₀ T]
    exact Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hstep t) (pow_nonneg hγ0 t)
  exact le_of_tendsto_of_tendsto (tendsto_bellman_telescope π hγ0 hγ1 s₀ v)
    (tendsto_finiteHorizonExpectedCost net π hγ0 hγ1 s₀) (Eventually.of_forall hT_le)

/-- **Memoryless geometric $\mathbf{L}_3$ reduction**: when every sojourn time law `stepLaw` is
geometric and all travel and maintenance delays are bounded by `maxDelay`, the $\mathbf{L}_3$
DTMPA reduces to a finite-state MDP on `FiniteHiddenState net maxDelay`, and there exists a
stationary deterministic policy `d` (independent of elapsed times and history) that achieves
`optValue` and minimizes `discountedPolicyCost` over all admissible history-dependent policies. -/
theorem exists_optimal_stationary_geometric_L3 (net : MaintenanceNetwork M) (maxDelay : ℕ)
    (hgeom : net.IsGeometric) (hdelay : net.IsWithinDelayBound maxDelay)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ d : FiniteHiddenState net maxDelay → MaintAction M,
      (∀ s, d s ∈ finiteAdmissibleActions s) ∧
      (stationaryFinitePolicy net maxDelay d).IsAdmissible ∧
      policyValue (finiteMDPKernel net maxDelay) (finiteMDPReward net maxDelay) hγ0 hγ1 d =
        optValue (finiteMDPKernel net maxDelay) (finiteMDPReward net maxDelay) hγ0 hγ1 ∧
      (∀ d' : FiniteHiddenState net maxDelay → MaintAction M,
        policyValue (finiteMDPKernel net maxDelay) (finiteMDPReward net maxDelay) hγ0 hγ1 d' ≤
          policyValue (finiteMDPKernel net maxDelay) (finiteMDPReward net maxDelay) hγ0 hγ1 d) ∧
      ∀ (s₀ : NetworkState net), s₀.hidden.remTime ≤ maxDelay →
        discountedPolicyCost net (stationaryFinitePolicy net maxDelay d) γ s₀ =
          - optValue (finiteMDPKernel net maxDelay) (finiteMDPReward net maxDelay) hγ0 hγ1
            (s₀.hidden.toFinite maxDelay) ∧
        ∀ (π : HistoryPolicy net), π.IsAdmissible →
          discountedPolicyCost net (stationaryFinitePolicy net maxDelay d) γ s₀ ≤
            discountedPolicyCost net π γ s₀ := by
  let P := finiteMDPKernel net maxDelay; let r := finiteMDPReward net maxDelay
  obtain ⟨d₀, hd₀⟩ := exists_policyValue_eq_optValue P r hγ0 hγ1
  let d : FiniteHiddenState net maxDelay → MaintAction M := fun s ↦ finiteEffectiveAction s (d₀ s)
  have hd_adm : ∀ s, d s ∈ finiteAdmissibleActions s := fun s ↦ finiteEffectiveAction_mem s (d₀ s)
  have hpi_adm : (stationaryFinitePolicy net maxDelay d).IsAdmissible :=
    stationaryFinitePolicy_isAdmissible hd_adm
  have hd_val : policyValue P r hγ0 hγ1 d = optValue P r hγ0 hγ1 := by
    rw [← hd₀]; symm; refine policyValue_unique P r hγ0 hγ1 d ?_
    have hfix := policyBellmanOp_policyValue P r hγ0 hγ1 d₀
    ext s; have hs := congr_fun hfix s
    simpa [policyBellmanOp_apply, bellmanActionVal_def, P, r, finiteMDPKernel, finiteMDPReward, d,
      finiteEffectiveAction_eq_self (finiteEffectiveAction_mem s (d₀ s))] using hs
  have hd_max : ∀ d' : FiniteHiddenState net maxDelay → MaintAction M,
      policyValue P r hγ0 hγ1 d' ≤ policyValue P r hγ0 hγ1 d := fun d' ↦
    hd_val ▸ policyValue_le_optValue P r hγ0 hγ1 d'
  refine ⟨d, hd_adm, hpi_adm, hd_val, hd_max, fun s₀ hs₀ ↦ ?_⟩
  let v := optValue P r hγ0 hγ1
  let πd := stationaryFinitePolicy net maxDelay d
  let μ := policyTrajMeasure net πd s₀
  have hv_eq : ∀ s, v s = - finiteHiddenCost net s (d s) + γ *
      ∑ s' : FiniteHiddenState net maxDelay, (finiteHiddenStepPMF s (d s) s').toReal * v s' := by
    intro s; have hfix := congr_fun (policyBellmanOp_policyValue P r hγ0 hγ1 d) s
    rw [hd_val] at hfix; rw [policyBellmanOp_apply, bellmanActionVal_def] at hfix
    dsimp only [P, r, finiteMDPKernel, finiteMDPReward] at hfix
    rw [finiteEffectiveAction_eq_self (hd_adm s)] at hfix
    exact hfix.symm
  have hae_act : ∀ t : ℕ, ∀ᵐ ω ∂μ, (ω t).1.hidden.remTime ≤ maxDelay ∧
      (ω t).2 = d ((ω t).1.hidden.toFinite maxDelay) :=
    policyTrajMeasure_ae_of_step net πd s₀
      (fun x ↦ x.1.hidden.remTime ≤ maxDelay ∧ x.2 = d (x.1.hidden.toFinite maxDelay))
      (fun u₀ hu₀ ↦ by
        rw [stationaryFinitePolicy_choose, ite_eq_left hs₀, PMF.mem_support_iff,
          PMF.pure_apply] at hu₀
        exact ⟨hs₀, by by_contra hne; exact hu₀ (ite_eq_right hne)⟩)
      (fun n xs s' u' hxs hs' hu' ↦ by
        have hrem' := remTime_le_of_mem_support_stepPMF hdelay hxs.1
          (mem_support_networkStepPMF_iff.mp hs').1
        have hsnoc : ∀ (f : Fin (n + 1) → NetworkState net),
            @Fin.snoc (n + 1) (fun _ ↦ NetworkState net) f s'
              ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = s' :=
          fun f ↦ @Fin.snoc_last (n + 1) (fun _ ↦ NetworkState net) s' f
        rw [stationaryFinitePolicy_choose, hsnoc, ite_eq_left hrem', PMF.mem_support_iff,
          PMF.pure_apply] at hu'
        exact ⟨hrem', by by_contra hne; exact hu' (ite_eq_right hne)⟩)
  have hstep_eq : ∀ t : ℕ, ∫ ω, (- v ((ω t).1.hidden.toFinite maxDelay) +
      γ * v ((ω (t + 1)).1.hidden.toFinite maxDelay)) ∂μ =
      ∫ ω, stepCost net (ω t).1.hidden (ω t).2 ∂μ := by
    intro t
    have hid := policyTrajMeasure_oneStep_identity πd hgeom hdelay hγ0 hs₀ v t
    have hzero : ∫ xs, (finiteHiddenCost net
          ((xs ⟨t, Finset.mem_Iic.2 le_rfl⟩).1.hidden.toFinite maxDelay)
          (xs ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 +
        v ((xs ⟨t, Finset.mem_Iic.2 le_rfl⟩).1.hidden.toFinite maxDelay) -
        γ * ∑ s' : FiniteHiddenState net maxDelay,
          (finiteHiddenStepPMF ((xs ⟨t, Finset.mem_Iic.2 le_rfl⟩).1.hidden.toFinite maxDelay)
            (xs ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 s').toReal * v s')
        ∂(μ.map (Preorder.frestrictLe t)) = 0 := by
      refine integral_eq_zero_of_ae ?_
      have hae_t : ∀ᵐ xs ∂(μ.map (Preorder.frestrictLe t)),
          (xs ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 =
            d ((xs ⟨t, Finset.mem_Iic.2 le_rfl⟩).1.hidden.toFinite maxDelay) := by
        rw [ae_iff, Measure.map_apply (Preorder.measurable_frestrictLe t) MeasurableSet.of_discrete]
        have hact := hae_act t; rw [ae_iff] at hact
        refine measure_mono_null (fun ω hω ↦ ?_) hact
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢; intro h; exact hω h.2
      filter_upwards [hae_t] with xs hxs_eq
      change finiteHiddenCost net _ _ + v _ - γ * ∑ s', _ = 0
      rw [hxs_eq, hv_eq ((xs ⟨t, Finset.mem_Iic.2 le_rfl⟩).1.hidden.toFinite maxDelay)]; ring
    linarith [hid, hzero]
  have hT_eq : ∀ T : ℕ, (∑ t ∈ Finset.range (T + 1),
        γ ^ t * ∫ ω, (- v ((ω t).1.hidden.toFinite maxDelay) +
          γ * v ((ω (t + 1)).1.hidden.toFinite maxDelay)) ∂μ) =
      ∫ ω, finiteHorizonPathCost net γ T ω ∂μ := by
    intro T; rw [← sum_pow_mul_integral_stepCost_eq πd hγ0 hγ1 s₀ T]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [hstep_eq t]
  have hcost_eq : discountedPolicyCost net πd γ s₀ = - v (s₀.hidden.toFinite maxDelay) :=
    tendsto_nhds_unique ((tendsto_finiteHorizonExpectedCost net πd hγ0 hγ1 s₀).congr'
      (Eventually.of_forall fun T ↦ (hT_eq T).symm)) (tendsto_bellman_telescope πd hγ0 hγ1 s₀ v)
  refine ⟨hcost_eq, fun π hadm ↦ ?_⟩
  rw [hcost_eq]; exact discountedPolicyCost_ge_neg_optValue π hgeom hdelay hγ0 hγ1 hs₀ hadm

end GeometricReduction

/-! ### Subsection 4: Concrete witness on `twoAssetWitness` -/

section ConcreteWitness

/-- `twoAssetWitness` has geometric sojourn laws on all non-failed states. -/
theorem twoAssetWitness_isGeometric : twoAssetWitness.IsGeometric := by
  intro m x; fin_cases m <;> fin_cases x <;> exact ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩

/-- `twoAssetWitness` satisfies the uniform delay bound `maxDelay = 2`. -/
theorem twoAssetWitness_isWithinDelayBound : twoAssetWitness.IsWithinDelayBound 2 := by
  refine ⟨fun i j ↦ ?_, fun m ↦ ⟨?_, ?_⟩⟩
  · fin_cases i <;> fin_cases j
    exacts [by decide, twoAssetWitness_intended_domain.2.2.1.le,
      twoAssetWitness_intended_domain.2.2.2.le, by decide]
  · fin_cases m <;> decide
  · fin_cases m <;> decide

/-- Instantiation of `exists_optimal_stationary_geometric_L3` on `twoAssetWitness`
showing an admissible stationary finite-state policy beats `twoAssetGreedyObsPolicy`. -/
theorem twoAssetWitness_exists_optimal_stationary_L3 {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ d : FiniteHiddenState twoAssetWitness 2 → MaintAction 2,
      (∀ s, d s ∈ finiteAdmissibleActions s) ∧
      (stationaryFinitePolicy twoAssetWitness 2 d).IsAdmissible ∧
      discountedPolicyCost twoAssetWitness (stationaryFinitePolicy twoAssetWitness 2 d) γ
          twoAssetInitialNetworkState =
        - optValue (finiteMDPKernel twoAssetWitness 2) (finiteMDPReward twoAssetWitness 2)
            hγ0 hγ1 (twoAssetInitialNetworkState.hidden.toFinite 2) ∧
      discountedPolicyCost twoAssetWitness (stationaryFinitePolicy twoAssetWitness 2 d) γ
          twoAssetInitialNetworkState ≤
        discountedPolicyCost twoAssetWitness twoAssetGreedyObsPolicy γ
          twoAssetInitialNetworkState := by
  obtain ⟨d, hd_adm, hpi_adm, _, _, hopt⟩ := exists_optimal_stationary_geometric_L3
    twoAssetWitness 2 twoAssetWitness_isGeometric twoAssetWitness_isWithinDelayBound hγ0 hγ1
  have hrem : twoAssetInitialNetworkState.hidden.remTime ≤ 2 := by
    change twoAssetAlertState.remTime ≤ 2; exact Nat.zero_le 2
  obtain ⟨heq, hle⟩ := hopt twoAssetInitialNetworkState hrem
  exact ⟨d, hd_adm, hpi_adm, heq, hle twoAssetGreedyObsPolicy twoAssetGreedyObsPolicy_isAdmissible⟩

end ConcreteWitness

end Papers.arxiv_2105_15119

end
