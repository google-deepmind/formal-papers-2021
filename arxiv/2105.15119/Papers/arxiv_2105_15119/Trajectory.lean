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

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Papers.arxiv_2105_15119.Model

import PaperLib.Probability.Renewal.DiscountedReward

/-!
# Dynamic Traveling Maintainer Problem with Alerts: Trajectories, Policies, and Cycle Times

Formalization of joint hidden/observable state dynamics, history-dependent policies and information
levels ($\mathbf{L}_0$–$\mathbf{L}_3$), the Ionescu–Tulcea trajectory probability measure and
discounted cost objective (`eq: objective`), renewal cycle-counting and elapsed-time identities, and
a concrete greedy observable policy witness on `twoAssetWitness` from da Costa et al.
(`arXiv:2105.15119v2`), proved under standard Lean axioms.

## Main declarations

- `NetworkState`, `NetworkState.toObsState`,
  `nextObsElapsed`, `networkStepPMF`: joint hidden/observable
  state, censoring map, elapsed-time update, and one-step transition `PMF`.
- `HistoryPolicy`, `HistoryPolicy.IsAdmissible`,
  `HistoryPolicy.IsObsMeasurable`,
  `HistoryPolicy.IsAllowedAt`, `HistoryPolicy.stationaryObs`,
  `HistoryPolicy.stationaryHidden`: history-dependent policies, admissibility,
  observable measurability ($\mathbf{L}_0$–$\mathbf{L}_2$), and stationary lifts.
- `policyTrajInitMeasure`, `policyTrajKernel`,
  `policyTrajMeasure`, `discountedPathCost`,
  `finiteHorizonPathCost`, `discountedPolicyCost`,
  `summable_discountedPathCost`,
  `integrable_discountedPathCost`,
  `abs_discountedPolicyCost_sub_finiteHorizon_le`,
  `tendsto_finiteHorizonExpectedCost`,
  `sInf_discountedPolicyCost_antitone_infoLevel`,
  `sInf_discountedPolicyCost_obs_ge_hidden`: trajectory probability measure,
  discounted cost objective, truncation bounds, and $\mathbf{L}_3$ infimum dominance.
- `cycleCount`, `cycleStartTime`,
  `cycleStartTime_spec`, `obsElapsed_eq_sSup_cycle`:
  Appendix A renewal cycle count, start times, and elapsed-time supremum identity.
- `twoAssetGreedyObsPolicy`,
  `twoAssetGreedyObsPolicy_isAdmissible`,
  `twoAssetGreedyObsPolicy_isObsMeasurable`,
  `twoAssetGreedyObsPolicy_discountedPolicyCost_bounds`: concrete greedy policy
  witness and discounted cost bounds on `twoAssetWitness`.

## Source correspondence

In `problem.tex` (`arXiv:2105.15119v2`):

- ``, ``: `NetworkState`,
  `NetworkState.toObsState`, `nextObsElapsed`,
  `networkStepPMF`, `HistoryPolicy.IsObsMeasurable`.
- ``, ``: `HistoryPolicy`,
  `HistoryPolicy.IsAdmissible`, `policyTrajMeasure`,
  `discountedPathCost`, `finiteHorizonPathCost`,
  `discountedPolicyCost`, `summable_discountedPathCost`,
  `integrable_discountedPathCost`,
  `abs_discountedPolicyCost_sub_finiteHorizon_le`,
  `tendsto_finiteHorizonExpectedCost`,
  `sInf_discountedPolicyCost_obs_ge_hidden`.

In `appendix.tex`:

- ``: `cycleCount`, `cycleStartTime`,
  `cycleStartTime_spec`, `obsElapsed_eq_sSup_cycle`.

In `solutions.tex`:

- ``: `twoAssetGreedyObsPolicy`.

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

/-! ### Subsection 1: Joint state and observable elapsed-time dynamics -/

/-- Joint DTMPA trajectory state bundling `hidden` with observable elapsed times `obsElapsed`. -/
@[ext]
structure NetworkState {M : ℕ} (net : MaintenanceNetwork M) where
  /-- Underlying Markov network state $h \in \mathcal{H}$. -/
  hidden : HiddenState net
  /-- Observable elapsed time $\tilde{t}_m \in \mathbb{N}$ since entering the current phase. -/
  obsElapsed : Fin M → ℕ

/-- Canonical product equivalence for `NetworkState`. -/
def NetworkState.equivProd {M : ℕ} (net : MaintenanceNetwork M) :
    NetworkState net ≃ HiddenState net × (Fin M → ℕ) where
  toFun s := (s.hidden, s.obsElapsed)
  invFun p := ⟨p.1, p.2⟩
  left_inv s := by cases s; rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl

/-- Decidable equality on `NetworkState`. -/
instance instDecidableEqNetworkState {M : ℕ} {net : MaintenanceNetwork M} :
    DecidableEq (NetworkState net) := Equiv.decidableEq (NetworkState.equivProd net)

/-- Countability of `NetworkState`. -/
instance instCountableNetworkState {M : ℕ} {net : MaintenanceNetwork M} :
    Countable (NetworkState net) := (NetworkState.equivProd net).injective.countable

/-- Discrete measurable space (`⊤`) on `NetworkState`. -/
instance instMeasurableSpaceNetworkState {M : ℕ} {net : MaintenanceNetwork M} :
    MeasurableSpace (NetworkState net) := ⊤

/-- Discrete measurable singletons on `NetworkState`. -/
instance instDiscreteMeasurableSpaceNetworkState {M : ℕ} {net : MaintenanceNetwork M} :
    DiscreteMeasurableSpace (NetworkState net) := ⟨fun _ ↦ trivial⟩

section JointStateDynamics

variable {M : ℕ} {net : MaintenanceNetwork M}

/-- Censoring projection from `NetworkState` to `ObsState`. -/
def NetworkState.toObsState (s : NetworkState net) : ObsState M where
  phase := s.hidden.obsPhase; loc := s.hidden.loc
  maintaining := s.hidden.maintaining; remTime := s.hidden.remTime; obsElapsed := s.obsElapsed

lemma NetworkState.toObsState_def (s : NetworkState net) : s.toObsState =
    ⟨s.hidden.obsPhase, s.hidden.loc, s.hidden.maintaining, s.hidden.remTime, s.obsElapsed⟩ := rfl
@[simp, grind =] lemma NetworkState.toObsState_phase (s : NetworkState net) :
    s.toObsState.phase = s.hidden.obsPhase := rfl
@[simp, grind =] lemma NetworkState.toObsState_loc (s : NetworkState net) :
    s.toObsState.loc = s.hidden.loc := rfl
@[simp, grind =] lemma NetworkState.toObsState_maintaining (s : NetworkState net) :
    s.toObsState.maintaining = s.hidden.maintaining := rfl
@[simp, grind =] lemma NetworkState.toObsState_remTime (s : NetworkState net) :
    s.toObsState.remTime = s.hidden.remTime := rfl
@[simp, grind =] lemma NetworkState.toObsState_obsElapsed (s : NetworkState net) :
    s.toObsState.obsElapsed = s.obsElapsed := rfl

/-- Observable elapsed-time update $\tilde{t}'_m$: resets to $0$ on maintenance completion or
observable phase change, and increments by $1$ otherwise. -/
def nextObsElapsed (h hu h' : HiddenState net) (prevObsElapsed : Fin M → ℕ) (m : Fin M) : ℕ :=
  if (hu.loc = m ∧ hu.maintaining = true ∧ hu.remTime = 1) ∨ h.obsPhase m ≠ h'.obsPhase m then 0
  else prevObsElapsed m + 1

lemma nextObsElapsed_def (h hu h' : HiddenState net) (prevObsElapsed : Fin M → ℕ) (m : Fin M) :
    nextObsElapsed h hu h' prevObsElapsed m =
      if (hu.loc = m ∧ hu.maintaining = true ∧ hu.remTime = 1) ∨
          h.obsPhase m ≠ h'.obsPhase m then 0 else prevObsElapsed m + 1 := rfl
lemma nextObsElapsed_of_reset (h hu h' : HiddenState net) (prevObsElapsed : Fin M → ℕ)
    {m : Fin M}
    (hr : (hu.loc = m ∧ hu.maintaining = true ∧ hu.remTime = 1) ∨ h.obsPhase m ≠ h'.obsPhase m) :
    nextObsElapsed h hu h' prevObsElapsed m = 0 := ite_eq_left hr
lemma nextObsElapsed_of_stay (h hu h' : HiddenState net) (prevObsElapsed : Fin M → ℕ)
    {m : Fin M} (hnc : ¬ (hu.loc = m ∧ hu.maintaining = true ∧ hu.remTime = 1))
    (hph : h.obsPhase m = h'.obsPhase m) :
    nextObsElapsed h hu h' prevObsElapsed m = prevObsElapsed m + 1 :=
  ite_eq_right (not_or.mpr ⟨hnc, not_not.mpr hph⟩)

/-- One-step joint transition `PMF` on `NetworkState net`. -/
noncomputable def networkStepPMF (s : NetworkState net) (u : MaintAction M) :
    PMF (NetworkState net) :=
  (stepPMF s.hidden u).map fun h' ↦
    ⟨h', nextObsElapsed s.hidden (actionStep s.hidden u) h' s.obsElapsed⟩

lemma networkStepPMF_def (s : NetworkState net) (u : MaintAction M) : networkStepPMF s u =
    (stepPMF s.hidden u).map fun h' ↦
      ⟨h', nextObsElapsed s.hidden (actionStep s.hidden u) h' s.obsElapsed⟩ := rfl

/-- Exact point-mass formula for `networkStepPMF`. -/
@[simp, grind =] theorem networkStepPMF_apply (s : NetworkState net) (u : MaintAction M)
    (s' : NetworkState net) :
    networkStepPMF s u s' =
      if s'.obsElapsed = nextObsElapsed s.hidden (actionStep s.hidden u) s'.hidden s.obsElapsed
      then stepPMF s.hidden u s'.hidden else 0 := by
  classical
  rw [networkStepPMF_def, PMF.map_apply]
  split_ifs with hobs
  · rw [tsum_eq_single s'.hidden]
    · simp [NetworkState.ext_iff, hobs]
    · intro h' hh'; simp [NetworkState.ext_iff, hh'.symm]
  · simp [NetworkState.ext_iff, hobs]

/-- Support characterization of `networkStepPMF`. -/
theorem mem_support_networkStepPMF_iff {s s' : NetworkState net}
    {u : MaintAction M} :
    s' ∈ (networkStepPMF s u).support ↔ s'.hidden ∈ (stepPMF s.hidden u).support ∧
      s'.obsElapsed =
        nextObsElapsed s.hidden (actionStep s.hidden u) s'.hidden s.obsElapsed := by
  simp only [PMF.mem_support_iff, networkStepPMF_apply]; split_ifs with hobs <;> simp [hobs]

/-- Marginal distribution of the hidden state under `networkStepPMF`. -/
@[simp] theorem map_hidden_networkStepPMF (s : NetworkState net) (u : MaintAction M) :
    (networkStepPMF s u).map NetworkState.hidden = stepPMF s.hidden u := by
  rw [networkStepPMF_def, PMF.map_comp]; exact PMF.map_id _

end JointStateDynamics

/-! ### Subsection 2: History-dependent policies and information levels -/

/-- History-dependent randomized policy $\pi = (\pi_0, \pi_1, \dots)$ mapping time $t$, state
history $(s_0, \dots, s_t)$, and action history $(u_0, \dots, u_{t-1})$ to an action `PMF`. -/
@[ext]
structure HistoryPolicy {M : ℕ} (net : MaintenanceNetwork M) where
  /-- Decision rule $\pi_t$ at step $t \in \mathbb{N}$ given state and action histories. -/
  choose : (t : ℕ) → (Fin (t + 1) → NetworkState net) → (Fin t → MaintAction M) →
    PMF (MaintAction M)

section Policies

variable {M : ℕ} {net : MaintenanceNetwork M}

/-- Admissibility of a history-dependent policy: every action in the support at time $t$ lies in
$\mathcal{U}(h_t)$. -/
def HistoryPolicy.IsAdmissible (π : HistoryPolicy net) : Prop :=
  ∀ (t : ℕ) (hs : Fin (t + 1) → NetworkState net) (as : Fin t → MaintAction M)
    (u : MaintAction M),
    u ∈ (π.choose t hs as).support → u ∈ admissibleActions (hs ⟨t, Nat.lt_succ_self t⟩).hidden

lemma HistoryPolicy.isAdmissible_def (π : HistoryPolicy net) :
    π.IsAdmissible = (∀ (t : ℕ) (hs : Fin (t + 1) → NetworkState net) (as : Fin t → MaintAction M)
      (u : MaintAction M), u ∈ (π.choose t hs as).support →
        u ∈ admissibleActions (hs ⟨t, Nat.lt_succ_self t⟩).hidden) := rfl
@[simp, grind =] lemma HistoryPolicy.isAdmissible_iff (π : HistoryPolicy net) :
    π.IsAdmissible ↔ ∀ (t : ℕ) (hs : Fin (t + 1) → NetworkState net) (as : Fin t → MaintAction M)
      (u : MaintAction M), u ∈ (π.choose t hs as).support →
        u ∈ admissibleActions (hs ⟨t, Nat.lt_succ_self t⟩).hidden := Iff.rfl

/-- Observable measurability ($\mathbf{L}_0$–$\mathbf{L}_2$): action distribution depends only on
the censored observable history `toObsState`. -/
def HistoryPolicy.IsObsMeasurable (π : HistoryPolicy net) : Prop :=
  ∀ (t : ℕ) (hs₁ hs₂ : Fin (t + 1) → NetworkState net) (as : Fin t → MaintAction M),
    (∀ i, (hs₁ i).toObsState = (hs₂ i).toObsState) → π.choose t hs₁ as = π.choose t hs₂ as

lemma HistoryPolicy.isObsMeasurable_def (π : HistoryPolicy net) :
    π.IsObsMeasurable = (∀ (t : ℕ) (hs₁ hs₂ : Fin (t + 1) → NetworkState net)
      (as : Fin t → MaintAction M),
      (∀ i, (hs₁ i).toObsState = (hs₂ i).toObsState) →
        π.choose t hs₁ as = π.choose t hs₂ as) := rfl
@[simp, grind =] lemma HistoryPolicy.isObsMeasurable_iff (π : HistoryPolicy net) :
    π.IsObsMeasurable ↔ ∀ (t : ℕ) (hs₁ hs₂ : Fin (t + 1) → NetworkState net)
      (as : Fin t → MaintAction M),
      (∀ i, (hs₁ i).toObsState = (hs₂ i).toObsState) →
        π.choose t hs₁ as = π.choose t hs₂ as := Iff.rfl

/-- Information-level eligibility at $l \in \{\mathbf{L}_0, \dots, \mathbf{L}_3\}$. -/
def HistoryPolicy.IsAllowedAt (l : InfoLevel) (π : HistoryPolicy net) : Prop :=
  π.IsAdmissible ∧ (l < .L3 → π.IsObsMeasurable)
@[simp, grind =] lemma HistoryPolicy.isAllowedAt_iff (l : InfoLevel) (π : HistoryPolicy net) :
    π.IsAllowedAt l ↔ π.IsAdmissible ∧ (l < .L3 → π.IsObsMeasurable) := Iff.rfl
lemma HistoryPolicy.IsAllowedAt.mono {l₁ l₂ : InfoLevel} {π : HistoryPolicy net} (hl : l₁ ≤ l₂)
    (hπ : π.IsAllowedAt l₁) : π.IsAllowedAt l₂ := ⟨hπ.1, fun hlt ↦ hπ.2 (lt_of_le_of_lt hl hlt)⟩

/-- Stationary observable-state policy lifted to `HistoryPolicy`. -/
def HistoryPolicy.stationaryObs (d : ObsState M → PMF (MaintAction M)) : HistoryPolicy net where
  choose t hs _ := d (hs ⟨t, Nat.lt_succ_self t⟩).toObsState
lemma HistoryPolicy.stationaryObs_choose (d : ObsState M → PMF (MaintAction M)) (t : ℕ)
    (hs : Fin (t + 1) → NetworkState net) (as : Fin t → MaintAction M) :
    (HistoryPolicy.stationaryObs (net := net) d).choose t hs as =
      d (hs ⟨t, Nat.lt_succ_self t⟩).toObsState := rfl

/-- Every stationary observable policy is observable-measurable. -/
theorem HistoryPolicy.isObsMeasurable_stationaryObs (d : ObsState M → PMF (MaintAction M)) :
    (HistoryPolicy.stationaryObs (net := net) d).IsObsMeasurable := fun _ _ _ _ hobs ↦ by
  simp only [HistoryPolicy.stationaryObs_choose, hobs _]

/-- Admissibility criterion for `HistoryPolicy.stationaryObs` via `obsAdmissibleActions`. -/
theorem HistoryPolicy.isAdmissible_stationaryObs (d : ObsState M → PMF (MaintAction M))
    (hd : ∀ o : ObsState M, ∀ u ∈ (d o).support, u ∈ obsAdmissibleActions o) :
    (HistoryPolicy.stationaryObs (net := net) d).IsAdmissible := by
  intro t hs _ u hu
  have hmem := hd (hs ⟨t, Nat.lt_succ_self t⟩).toObsState u hu
  rwa [← obsAdmissibleActions_eq_admissibleActions (NetworkState.toObsState_loc _)
    (NetworkState.toObsState_remTime _)]

/-- Stationary hidden-state policy lifted to `HistoryPolicy`. -/
def HistoryPolicy.stationaryHidden (d : HiddenState net → PMF (MaintAction M)) :
    HistoryPolicy net where
  choose t hs _ := d (hs ⟨t, Nat.lt_succ_self t⟩).hidden
lemma HistoryPolicy.stationaryHidden_choose (d : HiddenState net → PMF (MaintAction M)) (t : ℕ)
    (hs : Fin (t + 1) → NetworkState net) (as : Fin t → MaintAction M) :
    (HistoryPolicy.stationaryHidden d).choose t hs as =
      d (hs ⟨t, Nat.lt_succ_self t⟩).hidden := rfl

/-- Admissibility criterion for `HistoryPolicy.stationaryHidden`. -/
theorem HistoryPolicy.isAdmissible_stationaryHidden (d : HiddenState net → PMF (MaintAction M))
    (hd : ∀ h : HiddenState net, ∀ u ∈ (d h).support, u ∈ admissibleActions h) :
    (HistoryPolicy.stationaryHidden d).IsAdmissible := fun _ hs _ u hu ↦
  hd (hs ⟨_, Nat.lt_succ_self _⟩).hidden u hu

end Policies

/-! ### Subsection 3: Ionescu–Tulcea trajectory measure and discounted cost objective -/

section TrajectoryMeasure

variable {M : ℕ} (net : MaintenanceNetwork M) (π : HistoryPolicy net)

/-- Initial distribution on `NetworkState net × MaintAction M` at $t = 0$ starting from `s₀`. -/
noncomputable def policyTrajInitMeasure (s₀ : NetworkState net) :
    Measure (NetworkState net × MaintAction M) :=
  ((π.choose 0 (fun _ ↦ s₀) Fin.elim0).map (fun u₀ ↦ (s₀, u₀))).toMeasure

lemma policyTrajInitMeasure_def (s₀ : NetworkState net) :
    policyTrajInitMeasure net π s₀ =
      ((π.choose 0 (fun _ ↦ s₀) Fin.elim0).map (fun u₀ ↦ (s₀, u₀))).toMeasure := rfl

instance instIsProbabilityMeasure_policyTrajInitMeasure (s₀ : NetworkState net) :
    IsProbabilityMeasure (policyTrajInitMeasure net π s₀) := by
  rw [policyTrajInitMeasure_def]; infer_instance

/-- One-step Ionescu–Tulcea Markov kernel on prefix trajectories `Iic n` into `t = n + 1`. -/
noncomputable def policyTrajKernel (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, NetworkState net × MaintAction M)
      (NetworkState net × MaintAction M) :=
  Kernel.ofFunOfCountable fun xs ↦
    ((networkStepPMF (xs ⟨n, Finset.mem_Iic.2 le_rfl⟩).1
        (xs ⟨n, Finset.mem_Iic.2 le_rfl⟩).2).bind fun s' ↦
      (π.choose (n + 1)
        (Fin.snoc (fun i : Fin (n + 1) ↦
          (xs ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩).1) s')
        (fun i : Fin (n + 1) ↦
          (xs ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩).2)).map
        fun u' ↦ (s', u')).toMeasure

lemma policyTrajKernel_def (n : ℕ) :
    policyTrajKernel net π n = Kernel.ofFunOfCountable fun xs ↦
      ((networkStepPMF (xs ⟨n, Finset.mem_Iic.2 le_rfl⟩).1
          (xs ⟨n, Finset.mem_Iic.2 le_rfl⟩).2).bind fun s' ↦
        (π.choose (n + 1)
          (Fin.snoc (fun i : Fin (n + 1) ↦
            (xs ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩).1) s')
          (fun i : Fin (n + 1) ↦
            (xs ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩).2)).map
          fun u' ↦ (s', u')).toMeasure := rfl

instance instIsMarkovKernel_policyTrajKernel (n : ℕ) :
    IsMarkovKernel (policyTrajKernel net π n) :=
  ⟨fun _ ↦ by rw [policyTrajKernel_def]; exact PMF.toMeasure.isProbabilityMeasure _⟩

/-- Infinite-horizon trajectory probability measure $\mathbb{P}_\pi(\cdot \mid S_0 = s_0)$ on
`ℕ → NetworkState net × MaintAction M`, constructed via `Kernel.trajMeasure`. -/
noncomputable def policyTrajMeasure (s₀ : NetworkState net) :
    Measure (ℕ → NetworkState net × MaintAction M) :=
  Kernel.trajMeasure (policyTrajInitMeasure net π s₀) (policyTrajKernel net π)

lemma policyTrajMeasure_def (s₀ : NetworkState net) :
    policyTrajMeasure net π s₀ =
      Kernel.trajMeasure (policyTrajInitMeasure net π s₀) (policyTrajKernel net π) := rfl

instance instIsProbabilityMeasure_policyTrajMeasure (s₀ : NetworkState net) :
    IsProbabilityMeasure (policyTrajMeasure net π s₀) := by
  rw [policyTrajMeasure_def]; infer_instance

lemma policyTrajMeasure_map_zero (s₀ : NetworkState net) :
    (policyTrajMeasure net π s₀).map (fun ω ↦ ω 0) = policyTrajInitMeasure net π s₀ := by
  let idx0 : Finset.Iic 0 := ⟨0, Finset.mem_Iic.2 le_rfl⟩
  let g0 : (Π _ : Finset.Iic 0, NetworkState net × MaintAction M) →
      NetworkState net × MaintAction M := fun x ↦ x idx0
  calc (policyTrajMeasure net π s₀).map (fun ω ↦ ω 0)
      = (policyTrajMeasure net π s₀).map (g0 ∘ Preorder.frestrictLe 0) := rfl
    _ = ((policyTrajMeasure net π s₀).map (Preorder.frestrictLe 0)).map g0 :=
        (Measure.map_map (measurable_pi_apply idx0) (Preorder.measurable_frestrictLe 0)).symm
    _ = ((policyTrajInitMeasure net π s₀).map (MeasurableEquiv.piUnique _).symm).map g0 := by
        rw [policyTrajMeasure_def, Kernel.trajMeasure,
          Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
          Kernel.partialTraj_self, Measure.id_comp]
    _ = (policyTrajInitMeasure net π s₀).map (g0 ∘ (MeasurableEquiv.piUnique _).symm) :=
        Measure.map_map (measurable_pi_apply idx0) (MeasurableEquiv.piUnique _).symm.measurable
    _ = policyTrajInitMeasure net π s₀ := by
        have hid : g0 ∘ (MeasurableEquiv.piUnique _).symm = id := funext fun _ ↦ rfl
        rw [hid, Measure.map_id]

lemma policyTrajMeasure_ae_zero (s₀ : NetworkState net)
    (P : NetworkState net × MaintAction M → Prop)
    (h0 : ∀ u₀ ∈ (π.choose 0 (fun _ ↦ s₀) Fin.elim0).support, P (s₀, u₀)) :
    ∀ᵐ ω ∂(policyTrajMeasure net π s₀), P (ω 0) := by
  let S : Set (NetworkState net × MaintAction M) := {x | P x}
  rw [ae_iff]
  change policyTrajMeasure net π s₀
    ((fun ω : ℕ → NetworkState net × MaintAction M ↦ ω 0) ⁻¹' Sᶜ) = 0
  rw [← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,
    policyTrajMeasure_map_zero, policyTrajInitMeasure_def,
    PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete,
    Set.disjoint_compl_right_iff_subset]
  intro x hx; rw [PMF.mem_support_map_iff] at hx; rcases hx with ⟨u₀, hu₀, rfl⟩; exact h0 u₀ hu₀

lemma policyTrajMeasure_ae_of_step (s₀ : NetworkState net)
    (P : NetworkState net × MaintAction M → Prop)
    (h0 : ∀ u₀ ∈ (π.choose 0 (fun _ ↦ s₀) Fin.elim0).support, P (s₀, u₀))
    (hstep : ∀ n (xs : Π _ : Finset.Iic n, NetworkState net × MaintAction M)
      (s' : NetworkState net) (u' : MaintAction M),
      P (xs ⟨n, Finset.mem_Iic.2 le_rfl⟩) →
      s' ∈ (networkStepPMF (xs ⟨n, Finset.mem_Iic.2 le_rfl⟩).1
        (xs ⟨n, Finset.mem_Iic.2 le_rfl⟩).2).support →
      u' ∈ (π.choose (n + 1)
        (Fin.snoc (fun i : Fin (n + 1) ↦
          (xs ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩).1) s')
        (fun i : Fin (n + 1) ↦
          (xs ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩).2)).support → P (s', u'))
    (t : ℕ) : ∀ᵐ ω ∂(policyTrajMeasure net π s₀), P (ω t) := by
  let S : Set (NetworkState net × MaintAction M) := {x | P x}
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  suffices hnull : ∀ t, policyTrajMeasure net π s₀ ((fun ω ↦ ω t) ⁻¹' Sᶜ) = 0 from
    ae_iff.2 (hnull t)
  intro t; induction t with
  | zero => exact ae_iff.1 (policyTrajMeasure_ae_zero net π s₀ P h0)
  | succ k ih =>
    have hcomp : ((fun ω : ℕ → NetworkState net × MaintAction M ↦ ω (k + 1)) ⁻¹' Sᶜ) =
        ((fun ω ↦ (Preorder.frestrictLe k ω, ω (k + 1))) ⁻¹' (Set.univ ×ˢ Sᶜ)) := by ext ω; simp
    rw [hcomp, ← Measure.map_apply ((Preorder.measurable_frestrictLe k).prodMk
      (measurable_pi_apply (k + 1))) (MeasurableSet.univ.prod hS.compl),
      policyTrajMeasure_def, ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.compProd_apply (MeasurableSet.univ.prod hS.compl)]
    have hpre : ∀ a : Π _ : Finset.Iic k, NetworkState net × MaintAction M,
        Prod.mk a ⁻¹' (Set.univ ×ˢ Sᶜ) = Sᶜ := fun _ ↦ by ext y; simp
    simp_rw [hpre]
    refine lintegral_eq_zero_iff' (Kernel.measurable_coe _ hS.compl).aemeasurable |>.mpr ?_
    have hae_k : ∀ᵐ xs : (Π _ : Finset.Iic k, NetworkState net × MaintAction M)
        ∂((policyTrajMeasure net π s₀).map (Preorder.frestrictLe k)),
        xs ⟨k, Finset.mem_Iic.2 le_rfl⟩ ∈ S := by
      rw [ae_iff, Measure.map_apply (Preorder.measurable_frestrictLe k) MeasurableSet.of_discrete]
      exact ih
    rw [policyTrajMeasure_def] at hae_k
    filter_upwards [hae_k] with xs hxs
    change policyTrajKernel net π k xs Sᶜ = 0
    rw [policyTrajKernel_def, Kernel.ofFunOfCountable, Kernel.coe_mk,
      PMF.toMeasure_apply_eq_zero_iff _ hS.compl, Set.disjoint_compl_right_iff_subset]
    intro y hy
    rw [PMF.mem_support_bind_iff] at hy; rcases hy with ⟨s', hs', hy'⟩
    rw [PMF.mem_support_map_iff] at hy'; rcases hy' with ⟨u', hu', rfl⟩
    exact hstep k xs s' u' hxs hs' hu'

/-- Infinite-horizon discounted path cost $\sum_{t=0}^\infty \gamma^t C(h_t, u_t)$. -/
noncomputable def discountedPathCost (γ : ℝ) (ω : ℕ → NetworkState net × MaintAction M) : ℝ :=
  ∑' t : ℕ, γ ^ t * stepCost net (ω t).1.hidden (ω t).2

lemma discountedPathCost_def (γ : ℝ) (ω : ℕ → NetworkState net × MaintAction M) :
    discountedPathCost net γ ω = ∑' t : ℕ, γ ^ t * stepCost net (ω t).1.hidden (ω t).2 := rfl

/-- Finite-horizon truncated discounted path cost $\sum_{t=0}^T \gamma^t C(h_t, u_t)$. -/
noncomputable def finiteHorizonPathCost (γ : ℝ) (T : ℕ)
    (ω : ℕ → NetworkState net × MaintAction M) : ℝ :=
  ∑ t ∈ Finset.range (T + 1), γ ^ t * stepCost net (ω t).1.hidden (ω t).2

lemma finiteHorizonPathCost_def (γ : ℝ) (T : ℕ) (ω : ℕ → NetworkState net × MaintAction M) :
    finiteHorizonPathCost net γ T ω =
      ∑ t ∈ Finset.range (T + 1), γ ^ t * stepCost net (ω t).1.hidden (ω t).2 := rfl
@[simp, grind =] lemma finiteHorizonPathCost_zero (γ : ℝ)
    (ω : ℕ → NetworkState net × MaintAction M) :
    finiteHorizonPathCost net γ 0 ω = stepCost net (ω 0).1.hidden (ω 0).2 := by
  simp [finiteHorizonPathCost_def]
@[simp, grind =] lemma finiteHorizonPathCost_succ (γ : ℝ) (T : ℕ)
    (ω : ℕ → NetworkState net × MaintAction M) :
    finiteHorizonPathCost net γ (T + 1) ω = finiteHorizonPathCost net γ T ω +
      γ ^ (T + 1) * stepCost net (ω (T + 1)).1.hidden (ω (T + 1)).2 := by
  simp [finiteHorizonPathCost_def, Finset.sum_range_succ]

/-- Expected infinite-horizon discounted cost $J(\pi)$ starting from $s_0$. -/
noncomputable def discountedPolicyCost (γ : ℝ) (s₀ : NetworkState net) : ℝ :=
  ∫ ω, discountedPathCost net γ ω ∂(policyTrajMeasure net π s₀)

lemma discountedPolicyCost_def (γ : ℝ) (s₀ : NetworkState net) : discountedPolicyCost net π γ s₀ =
    ∫ ω, discountedPathCost net γ ω ∂(policyTrajMeasure net π s₀) := rfl

/-- Pathwise summability of the discounted cost series for $0 \le \gamma < 1$. -/
theorem summable_discountedPathCost {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ω : ℕ → NetworkState net × MaintAction M) :
    Summable fun t : ℕ ↦ γ ^ t * stepCost net (ω t).1.hidden (ω t).2 := by
  refine Summable.of_norm_bounded (g := fun t ↦ networkCostBound net * γ ^ t)
    ((summable_geometric_of_lt_one hγ0 hγ1).mul_left _) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hγ0,
    abs_of_nonneg (stepCost_nonneg net _ _), mul_comm (networkCostBound net)]
  exact mul_le_mul_of_nonneg_left (stepCost_le_bound net _ _) (pow_nonneg hγ0 t)

theorem discountedPathCost_nonneg {γ : ℝ} (hγ0 : 0 ≤ γ)
    (ω : ℕ → NetworkState net × MaintAction M) : 0 ≤ discountedPathCost net γ ω :=
  tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg hγ0 t) (stepCost_nonneg net _ _)

theorem discountedPathCost_le_bound {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ω : ℕ → NetworkState net × MaintAction M) :
    discountedPathCost net γ ω ≤ networkCostBound net / (1 - γ) := by
  calc discountedPathCost net γ ω
      ≤ ∑' t : ℕ, networkCostBound net * γ ^ t :=
        (summable_discountedPathCost net hγ0 hγ1 ω).tsum_le_tsum (fun t ↦ by
          rw [mul_comm (networkCostBound net)]
          exact mul_le_mul_of_nonneg_left (stepCost_le_bound net _ _) (pow_nonneg hγ0 t))
          ((summable_geometric_of_lt_one hγ0 hγ1).mul_left _)
    _ = networkCostBound net / (1 - γ) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hγ0 hγ1, div_eq_mul_inv]

/-- Integrability of `discountedPathCost` under `policyTrajMeasure`. -/
theorem integrable_discountedPathCost {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s₀ : NetworkState net) :
    Integrable (discountedPathCost net γ) (policyTrajMeasure net π s₀) := by
  refine integrable_of_bounded_countable _ ?_ (networkCostBound net / (1 - γ)) fun ω ↦ ?_
  · simp only [funext (discountedPathCost_def net γ)]
    exact Measurable.tsum fun t ↦ measurable_const.mul
      ((measurable_of_countable fun p : NetworkState net × MaintAction M ↦
        stepCost net p.1.hidden p.2).comp (measurable_pi_apply t))
  · rw [abs_of_nonneg (discountedPathCost_nonneg net hγ0 ω)]
    exact discountedPathCost_le_bound net hγ0 hγ1 ω

lemma integrable_finiteHorizonPathCost {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (T : ℕ)
    (s₀ : NetworkState net) :
    Integrable (finiteHorizonPathCost net γ T) (policyTrajMeasure net π s₀) := by
  refine integrable_of_bounded_countable _ ?_ (((T + 1 : ℕ) : ℝ) * networkCostBound net)
      fun ω ↦ ?_
  · simp only [funext (finiteHorizonPathCost_def net γ T)]
    exact Finset.measurable_fun_sum _ fun t _ ↦ measurable_const.mul
      ((measurable_of_countable fun p : NetworkState net × MaintAction M ↦
        stepCost net p.1.hidden p.2).comp (measurable_pi_apply t))
  · rw [finiteHorizonPathCost_def, abs_of_nonneg (Finset.sum_nonneg fun t _ ↦
        mul_nonneg (pow_nonneg hγ0 t) (stepCost_nonneg net _ _))]
    calc ∑ t ∈ Finset.range (T + 1), γ ^ t * stepCost net (ω t).1.hidden (ω t).2
        ≤ ∑ _t ∈ Finset.range (T + 1), networkCostBound net := Finset.sum_le_sum fun t _ ↦
          (mul_le_of_le_one_left (stepCost_nonneg net _ _) (pow_le_one₀ hγ0 hγ1.le)).trans
            (stepCost_le_bound net _ _)
      _ = ((T + 1 : ℕ) : ℝ) * networkCostBound net := by simp [Finset.sum_const, nsmul_eq_mul]

lemma discountedPolicyCost_nonneg {γ : ℝ} (hγ0 : 0 ≤ γ) (s₀ : NetworkState net) :
    0 ≤ discountedPolicyCost net π γ s₀ :=
  integral_nonneg fun ω ↦ discountedPathCost_nonneg net hγ0 ω

lemma discountedPolicyCost_le_bound {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s₀ : NetworkState net) :
    discountedPolicyCost net π γ s₀ ≤ networkCostBound net / (1 - γ) := by
  calc discountedPolicyCost net π γ s₀
      ≤ ∫ _ : ℕ → NetworkState net × MaintAction M,
          (networkCostBound net / (1 - γ)) ∂(policyTrajMeasure net π s₀) :=
        integral_mono (integrable_discountedPathCost net π hγ0 hγ1 s₀) (integrable_const _)
          (fun ω ↦ discountedPathCost_le_bound net hγ0 hγ1 ω)
    _ = networkCostBound net / (1 - γ) := by simp

/-- Geometric truncation bound between infinite-horizon and finite-horizon expected costs. -/
theorem abs_discountedPolicyCost_sub_finiteHorizon_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s₀ : NetworkState net) (T : ℕ) :
    |discountedPolicyCost net π γ s₀ -
        ∫ ω, finiteHorizonPathCost net γ T ω ∂(policyTrajMeasure net π s₀)| ≤
      networkCostBound net * γ ^ (T + 1) / (1 - γ) := by
  have hint_inf := integrable_discountedPathCost net π hγ0 hγ1 s₀
  have hint_fin := integrable_finiteHorizonPathCost net π hγ0 hγ1 T s₀
  rw [discountedPolicyCost_def, ← integral_sub hint_inf hint_fin, ← Real.norm_eq_abs]
  calc ‖∫ ω, (discountedPathCost net γ ω - finiteHorizonPathCost net γ T ω)
          ∂(policyTrajMeasure net π s₀)‖
      ≤ ∫ ω, ‖discountedPathCost net γ ω - finiteHorizonPathCost net γ T ω‖
          ∂(policyTrajMeasure net π s₀) := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℕ → NetworkState net × MaintAction M,
          (networkCostBound net * γ ^ (T + 1) / (1 - γ)) ∂(policyTrajMeasure net π s₀) := by
        refine integral_mono (hint_inf.sub hint_fin).norm (integrable_const _) fun ω ↦ ?_
        rw [Real.norm_eq_abs, discountedPathCost_def, finiteHorizonPathCost_def]
        refine abs_tsum_pow_mul_sub_sum_le hγ0 hγ1 (fun t ↦ ?_) T
        rw [abs_of_nonneg (stepCost_nonneg net _ _)]; exact stepCost_le_bound net _ _
    _ = networkCostBound net * γ ^ (T + 1) / (1 - γ) := by simp

/-- Convergence of the finite-horizon expected discounted cost to `discountedPolicyCost` as
$T \to \infty$ when $0 \le \gamma < 1$. -/
theorem tendsto_finiteHorizonExpectedCost {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s₀ : NetworkState net) :
    Tendsto (fun T ↦ ∫ ω, finiteHorizonPathCost net γ T ω ∂(policyTrajMeasure net π s₀))
      atTop (𝓝 (discountedPolicyCost net π γ s₀)) := by
  have hlim : Tendsto (fun T : ℕ ↦ networkCostBound net * γ ^ (T + 1) / (1 - γ)) atTop (𝓝 0) :=
    by simpa using (tendsto_const_nhds.mul ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).comp
      (tendsto_add_atTop_nat 1))).div_const (1 - γ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun T ↦ norm_nonneg _) (fun T ↦ ?_) hlim
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact abs_discountedPolicyCost_sub_finiteHorizon_le net π hγ0 hγ1 s₀ T

end TrajectoryMeasure

section InfimumHierarchy

private noncomputable def idleObsPolicy {M : ℕ} (net : MaintenanceNetwork M) : HistoryPolicy net :=
  HistoryPolicy.stationaryObs fun o ↦ PMF.pure (.travel o.loc)

private lemma idleObsPolicy_isAdmissible {M : ℕ} (net : MaintenanceNetwork M) :
    (idleObsPolicy net).IsAdmissible := by
  refine HistoryPolicy.isAdmissible_stationaryObs _ fun o u hu ↦ ?_
  rw [PMF.mem_support_iff, PMF.pure_apply] at hu
  exact mem_obsAdmissibleActions_iff.mpr (Or.inr (by by_contra hne; exact hu (ite_eq_right hne)))

/-- Information-level monotonicity: higher information level yields lower optimal cost infimum. -/
theorem sInf_discountedPolicyCost_antitone_infoLevel {M : ℕ} (net : MaintenanceNetwork M)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (l₁ l₂ : InfoLevel) (hl : l₁ ≤ l₂) (s₀ : NetworkState net) :
    sInf {v : ℝ | ∃ π : HistoryPolicy net,
      π.IsAllowedAt l₂ ∧ v = discountedPolicyCost net π γ s₀} ≤
      sInf {v : ℝ | ∃ π : HistoryPolicy net,
        π.IsAllowedAt l₁ ∧ v = discountedPolicyCost net π γ s₀} := by
  refine csInf_le_csInf ⟨0, fun _ ⟨π, _, h⟩ ↦ h ▸ discountedPolicyCost_nonneg net π hγ0 s₀⟩
    ⟨_, idleObsPolicy net, ⟨idleObsPolicy_isAdmissible net,
      fun _ ↦ HistoryPolicy.isObsMeasurable_stationaryObs _⟩, rfl⟩ ?_
  rintro v ⟨π, hπ, rfl⟩; exact ⟨π, hπ.mono hl, rfl⟩

/-- Optimal full-information $\mathbf{L}_3$ discounted cost infimum is at most the optimal
observable-measurable ($\mathbf{L}_0$–$\mathbf{L}_2$) discounted cost infimum. -/
theorem sInf_discountedPolicyCost_obs_ge_hidden {M : ℕ} (net : MaintenanceNetwork M)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (s₀ : NetworkState net) :
    sInf {v : ℝ | ∃ π : HistoryPolicy net,
      π.IsAdmissible ∧ v = discountedPolicyCost net π γ s₀} ≤
      sInf {v : ℝ | ∃ π : HistoryPolicy net,
        π.IsAdmissible ∧ π.IsObsMeasurable ∧ v = discountedPolicyCost net π γ s₀} := by
  refine csInf_le_csInf ⟨0, fun _ ⟨π, _, h⟩ ↦ h ▸ discountedPolicyCost_nonneg net π hγ0 s₀⟩
    ⟨_, idleObsPolicy net, idleObsPolicy_isAdmissible net,
      HistoryPolicy.isObsMeasurable_stationaryObs _, rfl⟩ ?_
  rintro v ⟨π, hadm, _, rfl⟩; exact ⟨π, hadm, rfl⟩

end InfimumHierarchy

/-! ### Subsection 4: Renewal cycle-counting process and elapsed-time identity -/

section AppendixCycles

variable {M : ℕ}

/-- Renewal cycle counting process $N_m(t)$ recording entries into the healthy reset state
$(\tilde{x}_m^{\mathrm{h}}, 0)$ up to step $t$. -/
def cycleCount (O : ℕ → ObsState M) (m : Fin M) (t : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (t + 1), if (O s).phase m = .healthy ∧ (O s).obsElapsed m = 0 then 1 else 0

lemma cycleCount_def (O : ℕ → ObsState M) (m : Fin M) (t : ℕ) : cycleCount O m t =
    ∑ s ∈ Finset.range (t + 1),
      if (O s).phase m = .healthy ∧ (O s).obsElapsed m = 0 then 1 else 0 := rfl
lemma cycleCount_zero (O : ℕ → ObsState M) (m : Fin M) :
    cycleCount O m 0 = if (O 0).phase m = .healthy ∧ (O 0).obsElapsed m = 0 then 1 else 0 := by
  rw [cycleCount_def, Finset.range_one, Finset.sum_singleton]
lemma cycleCount_succ (O : ℕ → ObsState M) (m : Fin M) (t : ℕ) : cycleCount O m (t + 1) =
    cycleCount O m t +
      if (O (t + 1)).phase m = .healthy ∧ (O (t + 1)).obsElapsed m = 0 then 1 else 0 := by
  rw [cycleCount_def, Finset.sum_range_succ, ← cycleCount_def]
lemma monotone_cycleCount (O : ℕ → ObsState M) (m : Fin M) : Monotone (cycleCount O m) :=
  monotone_nat_of_le_succ fun t ↦ by rw [cycleCount_succ]; omega
lemma cycleCount_succ_le (O : ℕ → ObsState M) (m : Fin M) (t : ℕ) :
    cycleCount O m (t + 1) ≤ cycleCount O m t + 1 := by
  rw [cycleCount_succ]; split_ifs <;> omega

/-- Start time $S_m^n = \inf\{t \ge 0 : N_m(t) = n\}$ of the $n$-th renewal cycle of machine $m$. -/
noncomputable def cycleStartTime (O : ℕ → ObsState M) (m : Fin M) (n : ℕ) : ℕ :=
  sInf {t : ℕ | cycleCount O m t = n}

lemma cycleStartTime_def (O : ℕ → ObsState M) (m : Fin M) (n : ℕ) :
    cycleStartTime O m n = sInf {t : ℕ | cycleCount O m t = n} := rfl

private lemma exists_cycleCount_eq (O : ℕ → ObsState M) (m : Fin M)
    (h0 : (O 0).phase m = .healthy ∧ (O 0).obsElapsed m = 0) :
    ∀ T n, 1 ≤ n → n ≤ cycleCount O m T → ∃ t ≤ T, cycleCount O m t = n := by
  intro T; induction T with
  | zero =>
    intro n hn hle
    have hc0 : cycleCount O m 0 = 1 := by rw [cycleCount_zero, ite_eq_left h0]
    rw [hc0] at hle; exact ⟨0, le_rfl, by rw [hc0]; omega⟩
  | succ k ih =>
    intro n hn hle
    by_cases heq : cycleCount O m (k + 1) = n
    · exact ⟨k + 1, le_rfl, heq⟩
    · have := cycleCount_succ_le O m k
      obtain ⟨t, ht, hct⟩ := ih n hn (by omega); exact ⟨t, ht.trans (Nat.le_succ k), hct⟩

/-- Characterization of `cycleStartTime`: when $1 \le n$ is reached by
`cycleCount O m`, `cycleStartTime O m n` is the least time $t$ with `cycleCount O m t = n`, and
is itself a healthy reset period. -/
theorem cycleStartTime_spec (O : ℕ → ObsState M) (m : Fin M) {n : ℕ}
    (h0 : (O 0).phase m = .healthy ∧ (O 0).obsElapsed m = 0)
    (hn : 1 ≤ n) (hT : ∃ T, n ≤ cycleCount O m T) :
    cycleCount O m (cycleStartTime O m n) = n ∧
      (O (cycleStartTime O m n)).phase m = .healthy ∧
      (O (cycleStartTime O m n)).obsElapsed m = 0 ∧
      ∀ r < cycleStartTime O m n, cycleCount O m r < n := by
  obtain ⟨T, hT⟩ := hT
  obtain ⟨t, -, ht⟩ := exists_cycleCount_eq O m h0 T n hn hT
  have hmem : cycleCount O m (cycleStartTime O m n) = n :=
    Nat.sInf_mem (s := {u : ℕ | cycleCount O m u = n}) ⟨t, ht⟩
  have hlt : ∀ r < cycleStartTime O m n, cycleCount O m r < n := fun r hr ↦
    lt_of_le_of_ne (hmem ▸ monotone_cycleCount O m hr.le) (Nat.notMem_of_lt_sInf hr)
  refine ⟨hmem, ?_, ?_, hlt⟩
  · cases hcs : cycleStartTime O m n with
    | zero => exact h0.1
    | succ k =>
      have hk := hlt k (hcs ▸ Nat.lt_succ_self k)
      have hsucc := cycleCount_succ O m k; rw [← hcs, hmem] at hsucc
      by_contra hph; rw [← hcs] at hph; simp [hph] at hsucc; omega
  · cases hcs : cycleStartTime O m n with
    | zero => exact h0.2
    | succ k =>
      have hk := hlt k (hcs ▸ Nat.lt_succ_self k)
      have hsucc := cycleCount_succ O m k; rw [← hcs, hmem] at hsucc
      by_contra hel; rw [← hcs] at hel; simp [hel] at hsucc; omega

private def phaseRank : DegradationPhase → ℕ | .healthy => 0 | .alert => 1 | .failed => 2

private lemma phaseRank_phaseOf_mono {a : AssetDegradation} {x₁ x₂ : Fin a.numStates}
    (hx : (x₁ : ℕ) ≤ (x₂ : ℕ)) :
    phaseRank (a.phaseOf x₁) ≤ phaseRank (a.phaseOf x₂) := by
  rw [AssetDegradation.phaseOf_def, AssetDegradation.phaseOf_def]
  simp only [Fin.lt_def] at *; split_ifs <;> simp [phaseRank] <;> omega

private lemma phaseRank_step_le_of_not_complete {net : MaintenanceNetwork M}
    {h h' : HiddenState net} {u : MaintAction M} {m : Fin M}
    (hstep : h' ∈ (stepPMF h u).support)
    (hnc : ¬ ((actionStep h u).loc = m ∧ (actionStep h u).maintaining = true ∧
      (actionStep h u).remTime = 1)) :
    phaseRank (h.obsPhase m) ≤ phaseRank (h'.obsPhase m) := by
  have hm_supp : (h'.state m, h'.elapsed m) ∈ (machineStepPMF (actionStep h u) m).support := by
    rw [PMF.mem_support_iff, stepPMF_apply] at hstep
    split_ifs at hstep
    · exact (PMF.mem_support_iff _ _).mpr (Finset.prod_ne_zero_iff.mp hstep m (Finset.mem_univ m))
    · exact absurd rfl hstep
  by_cases hfail : (actionStep h u).state m = (net.assets m).failedIdx
  · rw [machineStepPMF_of_failed hnc hfail, PMF.mem_support_iff, PMF.pure_apply] at hm_supp
    have heq : (h'.state m, h'.elapsed m) = ((net.assets m).failedIdx,
        (actionStep h u).elapsed m + 1) := by by_contra hne; exact hm_supp (ite_eq_right hne)
    have hfst : h'.state m = (net.assets m).failedIdx := congrArg Prod.fst heq
    rw [HiddenState.obsPhase_apply, HiddenState.obsPhase_apply, hfst,
      (net.assets m).phaseOf_failedIdx]
    cases (net.assets m).phaseOf (h.state m) <;> decide
  · have hus : (actionStep h u).state m = h.state m := by
      cases u with
      | travel _ => simp
      | maintain =>
        rcases eq_or_ne m h.loc with rfl | hne
        · exact absurd (actionStep_maintain_state_loc h) hfail
        · exact actionStep_maintain_state_of_ne h hne
    rw [machineStepPMF_of_nonFailed hnc hfail, PMF.mem_support_iff] at hm_supp
    have hcase : h'.state m = (net.assets m).succState hfail ∨
        h'.state m = (actionStep h u).state m := by
      by_contra hneither; rw [not_or] at hneither
      exact hm_supp (bernoulliChoicePMF_apply_other
        (fun heq ↦ hneither.1 (congrArg Prod.fst heq))
        (fun heq ↦ hneither.2 (congrArg Prod.fst heq)) _ _ _)
    have hle : (h.state m : ℕ) ≤ (h'.state m : ℕ) := by
      rcases hcase with hsucc | hstay
      · rw [hsucc, AssetDegradation.val_succState, hus]; omega
      · rw [hstay, hus]
    exact phaseRank_phaseOf_mono hle

/-- Along any valid network trajectory starting with machine $m$ in a healthy reset state, the
observable elapsed time $\tilde{t}_m(t)$ equals
$\sup\{k \le t - S_m^{N_m(t)} : \tilde{X}_m(t - k) = \tilde{X}_m(t)\}$. -/
theorem obsElapsed_eq_sSup_cycle {net : MaintenanceNetwork M}
    (s : ℕ → NetworkState net) (u : ℕ → MaintAction M) (m : Fin M)
    (hstep : ∀ t, s (t + 1) ∈ (networkStepPMF (s t) (u t)).support)
    (h0 : (s 0).toObsState.phase m = .healthy ∧ (s 0).obsElapsed m = 0) (t : ℕ) :
    (s t).obsElapsed m =
      sSup {k : ℕ | k ≤ t - cycleStartTime (fun r ↦ (s r).toObsState) m
          (cycleCount (fun r ↦ (s r).toObsState) m t) ∧
        (s (t - k)).toObsState.phase m = (s t).toObsState.phase m} := by
  let O : ℕ → ObsState M := fun r ↦ (s r).toObsState
  let S : ℕ → ℕ := fun r ↦ cycleStartTime O m (cycleCount O m r)
  have hO0 : (O 0).phase m = .healthy ∧ (O 0).obsElapsed m = 0 := h0
  have hc0 : cycleCount O m 0 = 1 := by rw [cycleCount_zero, ite_eq_left hO0]
  have hinv : ∀ r : ℕ, S r ≤ r ∧ (s r).obsElapsed m ≤ r - S r ∧
      (∀ k ≤ (s r).obsElapsed m, (O (r - k)).phase m = (O r).phase m) ∧
      ((s r).obsElapsed m < r - S r →
        (O (r - ((s r).obsElapsed m + 1))).phase m ≠ (O r).phase m) ∧
      (∀ a b, S r ≤ a → a ≤ b → b ≤ r → phaseRank ((O a).phase m) ≤ phaseRank ((O b).phase m)) := by
    intro r; induction r with
    | zero =>
      have hS0 : S 0 = 0 := by
        simp only [S, hc0, cycleStartTime_def]; exact le_antisymm (Nat.sInf_le hc0) (Nat.zero_le _)
      refine ⟨hS0.le, by rw [hS0, h0.2], fun k hk ↦ ?_, fun hlt ↦ ?_, fun a b ha hab hb ↦ ?_⟩
      · obtain rfl : k = 0 := by rw [h0.2] at hk; omega
        rfl
      · exfalso; rw [hS0, h0.2] at hlt; omega
      · obtain rfl : a = 0 := by omega
        obtain rfl : b = 0 := by omega
        exact le_rfl
    | succ r ih =>
      rcases ih with ⟨ih_Sr, ih_le, ih_eq, ih_ne, ih_mono⟩
      have hs_supp := mem_support_networkStepPMF_iff.mp (hstep r)
      have hhidden := hs_supp.1; have hobs_next := congr_fun hs_supp.2 m
      set hu := actionStep (s r).hidden (u r)
      set c := hu.loc = m ∧ hu.maintaining = true ∧ hu.remTime = 1
      by_cases hreset : (O (r + 1)).phase m = .healthy ∧ (O (r + 1)).obsElapsed m = 0
      · have hSsucc : S (r + 1) = r + 1 := by
          have hc_le : 1 ≤ cycleCount O m (r + 1) := by
            have := monotone_cycleCount O m (Nat.zero_le (r + 1)); rwa [hc0] at this
          have hspec := cycleStartTime_spec O m hO0 hc_le ⟨r + 1, le_rfl⟩
          have heq_cnt : cycleCount O m (S (r + 1)) = cycleCount O m (r + 1) := hspec.1
          have hle_S : S (r + 1) ≤ r + 1 := Nat.sInf_le rfl
          by_contra hne
          have hcr : cycleCount O m r < cycleCount O m (r + 1) := by
            rw [cycleCount_succ, ite_eq_left hreset]; omega
          have hmono_cnt := monotone_cycleCount O m (Nat.lt_succ_iff.mp (lt_of_le_of_ne hle_S hne))
          omega
        have hel0 : (s (r + 1)).obsElapsed m = 0 := hreset.2
        refine ⟨hSsucc.le, by rw [hSsucc, hel0]; omega, fun k hk ↦ ?_, fun hlt ↦ ?_,
          fun a b ha hab hb ↦ ?_⟩
        · obtain rfl : k = 0 := by rw [hel0] at hk; omega
          rfl
        · exfalso; rw [hSsucc, hel0] at hlt; omega
        · obtain rfl : a = r + 1 := by omega
          obtain rfl : b = r + 1 := by omega
          exact le_rfl
      · have hc_count : cycleCount O m (r + 1) = cycleCount O m r := by
          rw [cycleCount_succ, ite_eq_right hreset, add_zero]
        have hSsucc : S (r + 1) = S r := by simp only [S, hc_count]
        have hnc : ¬ c := by
          intro hc; apply hreset
          have hm_supp : ((s (r + 1)).hidden.state m, (s (r + 1)).hidden.elapsed m) ∈
              (machineStepPMF hu m).support := by
            rw [PMF.mem_support_iff, stepPMF_apply] at hhidden
            split_ifs at hhidden
            · exact (PMF.mem_support_iff _ _).mpr
                (Finset.prod_ne_zero_iff.mp hhidden m (Finset.mem_univ m))
            · exact absurd rfl hhidden
          rw [machineStepPMF_of_completing hc, PMF.mem_support_iff, PMF.pure_apply] at hm_supp
          have hzero : (s (r + 1)).hidden.state m = 0 := by
            by_contra hne; exact hm_supp (ite_eq_right fun heq ↦ hne (congrArg Prod.fst heq))
          have hel : (O (r + 1)).obsElapsed m = 0 := by
            change (s (r + 1)).obsElapsed m = 0
            rw [hobs_next, nextObsElapsed_of_reset _ _ _ _ (Or.inl hc)]
          exact ⟨by simp [O, hzero], hel⟩
        have hrank := phaseRank_step_le_of_not_complete hhidden hnc
        have hmono' : ∀ a b, S (r + 1) ≤ a → a ≤ b → b ≤ r + 1 →
            phaseRank ((O a).phase m) ≤ phaseRank ((O b).phase m) := by
          intro a b ha hab hb; rw [hSsucc] at ha
          rcases Nat.eq_or_lt_of_le hb with rfl | hblt
          · rcases Nat.eq_or_lt_of_le hab with rfl | halt
            · exact le_rfl
            · exact (ih_mono a r ha (Nat.lt_succ_iff.mp halt) le_rfl).trans hrank
          · exact ih_mono a b ha hab (Nat.lt_succ_iff.mp hblt)
        by_cases hph_eq : (s r).hidden.obsPhase m = (s (r + 1)).hidden.obsPhase m
        · have hel_succ : (s (r + 1)).obsElapsed m = (s r).obsElapsed m + 1 := by
            rw [hobs_next, nextObsElapsed_of_stay _ _ _ _ hnc hph_eq]
          have hO_eq : (O (r + 1)).phase m = (O r).phase m := by simpa [O] using hph_eq.symm
          refine ⟨by omega, by omega, fun k hk ↦ ?_, fun hlt ↦ ?_, hmono'⟩
          · cases k with
            | zero => rfl
            | succ j => rw [Nat.succ_sub_succ_eq_sub, hO_eq]; exact ih_eq j (by omega)
          · rw [hel_succ] at hlt ⊢
            have hlt_r : (s r).obsElapsed m < r - S r := by rw [hSsucc] at hlt; omega
            rw [show r + 1 - ((s r).obsElapsed m + 1 + 1) = r - ((s r).obsElapsed m + 1) by omega,
              hO_eq]; exact ih_ne hlt_r
        · have hel_succ : (s (r + 1)).obsElapsed m = 0 := by
            rw [hobs_next, nextObsElapsed_of_reset _ _ _ _ (Or.inr hph_eq)]
          refine ⟨by omega, by omega, fun k hk ↦ ?_, fun _ ↦ ?_, hmono'⟩
          · obtain rfl : k = 0 := by omega
            rfl
          · rw [hel_succ]; simpa [O] using hph_eq
  obtain ⟨ht_S, ht_le, ht_eq, ht_ne, ht_mono⟩ := hinv t
  let K : Set ℕ := {k : ℕ | k ≤ t - S t ∧ (O (t - k)).phase m = (O t).phase m}
  have hmem : (s t).obsElapsed m ∈ K := ⟨ht_le, ht_eq _ le_rfl⟩
  refine le_antisymm (le_csSup ⟨t - S t, fun _ hk ↦ hk.1⟩ hmem)
    (csSup_le ⟨(s t).obsElapsed m, hmem⟩ fun k hk ↦ ?_)
  by_contra hlt_k
  have hk_le : k ≤ t - S t := hk.1
  have hge : (s t).obsElapsed m + 1 ≤ k := Nat.lt_of_not_ge hlt_k
  have hne_step := ht_ne (lt_of_lt_of_le (Nat.lt_of_not_ge hlt_k) hk_le)
  have hmono_k := ht_mono (t - k) (t - ((s t).obsElapsed m + 1)) (by omega) (by omega) (by omega)
  have hmono_t := ht_mono (t - ((s t).obsElapsed m + 1)) t (by omega) (by omega) le_rfl
  rw [hk.2] at hmono_k
  have heq_rank : phaseRank ((O (t - ((s t).obsElapsed m + 1))).phase m) =
      phaseRank ((O t).phase m) := le_antisymm hmono_t hmono_k
  apply hne_step
  cases h1 : (O (t - ((s t).obsElapsed m + 1))).phase m <;> cases h2 : (O t).phase m <;>
    simp_all [phaseRank]

end AppendixCycles

/-! ### Subsection 5: Concrete greedy observable witness on `twoAssetWitness` -/

section ConcreteWitness

/-- Greedy observable decision rule on a $2$-asset network: maintain when idle at a non-healthy
current asset, travel to the other asset if it is non-healthy, and idle otherwise. -/
def twoAssetGreedyObsAction (o : ObsState 2) : MaintAction 2 :=
  if o.remTime ≠ 0 then .travel o.loc
  else if o.phase o.loc ≠ .healthy then .maintain
  else if o.phase (1 - o.loc) ≠ .healthy then .travel (1 - o.loc)
  else .travel o.loc

/-- Greedy observable policy on `twoAssetWitness`. -/
noncomputable def twoAssetGreedyObsPolicy : HistoryPolicy twoAssetWitness :=
  HistoryPolicy.stationaryObs fun o ↦ PMF.pure (twoAssetGreedyObsAction o)

/-- `twoAssetGreedyObsPolicy` is admissible in every network state. -/
theorem twoAssetGreedyObsPolicy_isAdmissible : twoAssetGreedyObsPolicy.IsAdmissible := by
  refine HistoryPolicy.isAdmissible_stationaryObs _ fun o u hu ↦ ?_
  rw [PMF.mem_support_iff, PMF.pure_apply] at hu
  have heq : u = twoAssetGreedyObsAction o := by by_contra hne; exact hu (ite_eq_right hne)
  subst heq; rw [mem_obsAdmissibleActions_iff, twoAssetGreedyObsAction]
  split_ifs with hrem
  exacts [Or.inr rfl, Or.inl (Classical.not_not.mp hrem),
    Or.inl (Classical.not_not.mp hrem), Or.inl (Classical.not_not.mp hrem)]

/-- `twoAssetGreedyObsPolicy` is observable-measurable ($\mathbf{L}_0$). -/
theorem twoAssetGreedyObsPolicy_isObsMeasurable : twoAssetGreedyObsPolicy.IsObsMeasurable :=
  HistoryPolicy.isObsMeasurable_stationaryObs _

/-- Initial joint state on `twoAssetWitness` built from `twoAssetAlertState`. -/
noncomputable def twoAssetInitialNetworkState : NetworkState twoAssetWitness where
  hidden := twoAssetAlertState; obsElapsed _ := 0

/-- Concrete discounted cost bounds and $\mathbf{L}_3$ comparison for
`twoAssetGreedyObsPolicy` starting from `twoAssetInitialNetworkState`:
$2 \le J(\pi_{\mathrm{greedy}}) \le 6 / (1 - \gamma)$. -/
theorem twoAssetGreedyObsPolicy_discountedPolicyCost_bounds {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    2 ≤ discountedPolicyCost twoAssetWitness twoAssetGreedyObsPolicy γ
        twoAssetInitialNetworkState ∧
      discountedPolicyCost twoAssetWitness twoAssetGreedyObsPolicy γ
          twoAssetInitialNetworkState ≤ 6 / (1 - γ) ∧
      sInf {v : ℝ | ∃ π : HistoryPolicy twoAssetWitness,
          π.IsAdmissible ∧ v = discountedPolicyCost twoAssetWitness π γ
            twoAssetInitialNetworkState} ≤
        discountedPolicyCost twoAssetWitness twoAssetGreedyObsPolicy γ
          twoAssetInitialNetworkState := by
  have hbound_val : networkCostBound twoAssetWitness = 6 := by
    rw [networkCostBound_def, Fin.sum_univ_two]
    have huniv2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    have hsup_nn : (Finset.univ.sup fun m : Fin 2 ↦
        max (twoAssetWitness.assets m).cmCost (twoAssetWitness.assets m).pmCost) = 4 := by
      rw [huniv2, Finset.sup_insert, Finset.sup_singleton,
        show (twoAssetWitness.assets 0).cmCost = 4 from rfl,
        show (twoAssetWitness.assets 0).pmCost = 1 from rfl,
        show (twoAssetWitness.assets 1).cmCost = 4 from rfl,
        show (twoAssetWitness.assets 1).pmCost = 1 from rfl]; norm_num
    have hsup : ((Finset.univ.sup fun m : Fin 2 ↦
        max (twoAssetWitness.assets m).cmCost (twoAssetWitness.assets m).pmCost : NNReal) : ℝ) =
        4 := by exact_mod_cast hsup_nn
    rw [hsup, show ((twoAssetWitness.assets 0).dtCost : ℝ) = 1 from rfl,
      show ((twoAssetWitness.assets 1).dtCost : ℝ) = 1 from rfl]; norm_num
  have hupper : discountedPolicyCost twoAssetWitness twoAssetGreedyObsPolicy γ
      twoAssetInitialNetworkState ≤ 6 / (1 - γ) := by
    simpa [hbound_val] using discountedPolicyCost_le_bound twoAssetWitness
      twoAssetGreedyObsPolicy hγ0 hγ1 twoAssetInitialNetworkState
  have hsInf_le : sInf {v : ℝ | ∃ π : HistoryPolicy twoAssetWitness,
      π.IsAdmissible ∧ v = discountedPolicyCost twoAssetWitness π γ
        twoAssetInitialNetworkState} ≤
      discountedPolicyCost twoAssetWitness twoAssetGreedyObsPolicy γ
        twoAssetInitialNetworkState :=
    csInf_le ⟨0, fun _ ⟨π, _, h⟩ ↦ h ▸ discountedPolicyCost_nonneg twoAssetWitness π hγ0 _⟩
      ⟨twoAssetGreedyObsPolicy, twoAssetGreedyObsPolicy_isAdmissible, rfl⟩
  have hlower : 2 ≤ discountedPolicyCost twoAssetWitness twoAssetGreedyObsPolicy γ
      twoAssetInitialNetworkState := by
    let μ := policyTrajMeasure twoAssetWitness twoAssetGreedyObsPolicy twoAssetInitialNetworkState
    have h0_eq : ∀ᵐ ω ∂μ, ω 0 = (twoAssetInitialNetworkState, MaintAction.maintain) := by
      refine policyTrajMeasure_ae_zero twoAssetWitness twoAssetGreedyObsPolicy
        twoAssetInitialNetworkState (fun x ↦ x = (twoAssetInitialNetworkState, .maintain))
        fun u₀ hu₀ ↦ ?_
      have hact : twoAssetGreedyObsAction twoAssetInitialNetworkState.toObsState = .maintain := by
        have hrem : twoAssetInitialNetworkState.toObsState.remTime = 0 := rfl
        have hloc : twoAssetInitialNetworkState.toObsState.loc = 0 := rfl
        have hph : twoAssetInitialNetworkState.toObsState.phase 0 = .alert := by
          change (twoAssetWitness.assets 0).phaseOf ((twoAssetWitness.assets 0).alertIdx) = .alert
          exact (twoAssetWitness.assets 0).phaseOf_alertIdx
        rw [twoAssetGreedyObsAction, ite_eq_right (not_not.mpr hrem),
          ite_eq_left (by rw [hloc, hph]; decide)]
      rw [twoAssetGreedyObsPolicy, HistoryPolicy.stationaryObs_choose, hact,
        PMF.mem_support_iff, PMF.pure_apply] at hu₀
      simp [show u₀ = .maintain by by_contra hne; exact hu₀ (ite_eq_right hne)]
    have hae_le : ∀ᵐ ω ∂μ, (2 : ℝ) ≤ discountedPathCost twoAssetWitness γ ω := by
      filter_upwards [h0_eq] with ω hω
      have hsum := summable_discountedPathCost twoAssetWitness hγ0 hγ1 ω
      rw [discountedPathCost_def, hsum.tsum_eq_zero_add, pow_zero, one_mul, hω]
      dsimp only
      rw [show twoAssetInitialNetworkState.hidden = twoAssetAlertState from rfl,
        stepCost_twoAssetWitness_eval.1]
      exact le_add_of_nonneg_right (tsum_nonneg fun t ↦
        mul_nonneg (pow_nonneg hγ0 _) (stepCost_nonneg twoAssetWitness _ _))
    calc (2 : ℝ) = ∫ _ : ℕ → NetworkState twoAssetWitness × MaintAction 2, (2 : ℝ) ∂μ := by simp
      _ ≤ discountedPolicyCost twoAssetWitness twoAssetGreedyObsPolicy γ
            twoAssetInitialNetworkState :=
          integral_mono_ae (integrable_const 2)
            (integrable_discountedPathCost twoAssetWitness twoAssetGreedyObsPolicy hγ0 hγ1
              twoAssetInitialNetworkState) hae_le
  exact ⟨hlower, hupper, hsInf_le⟩

end ConcreteWitness

end Papers.arxiv_2105_15119

end
