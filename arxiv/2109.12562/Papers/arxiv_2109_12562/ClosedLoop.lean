module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Kang Huang, Daniel E.
   Quevedo, Branka Vucetic, Yonghui Li, Wanchun Liu, "Deep Reinforcement Learning for Wireless
   Scheduling in Distributed Networked Control", arXiv:2109.12562 (v5),
   https://arxiv.org/abs/2109.12562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12562.PlantDefs

import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Closed-Loop WNCS Policies, Trajectories, Measurability, and Decoupling

Defines controller-causal and stationary deterministic scheduling policies for a `WncsNetwork`,
constructs the coupled closed-loop sample-path trajectories driven by a `WncsRealization`, bridges
them to the single-plant trajectories in `PlantDefs.lean`, and proves noise moments,
measurability, $L^2$-integrability (`MemLp 2 P`), and shock-prefix independence (`IndepFun`).

## Main declarations

- `Papers.«arxiv-2109.12562».ControllerObs`, `Papers.«arxiv-2109.12562».CausalPolicy`,
  `Papers.«arxiv-2109.12562».StationaryDetPolicy`,
  `Papers.«arxiv-2109.12562».StationaryDetPolicy.toCausalPolicy`.
- `Papers.«arxiv-2109.12562».ClState`, `Papers.«arxiv-2109.12562».clState`,
  `Papers.«arxiv-2109.12562».clAction`, `Papers.«arxiv-2109.12562».clBeta`,
  `Papers.«arxiv-2109.12562».clGamma`, `Papers.«arxiv-2109.12562».clControl`,
  `Papers.«arxiv-2109.12562».clPlant`, `Papers.«arxiv-2109.12562».clSensorEst`,
  `Papers.«arxiv-2109.12562».clRemoteEst`.
- `Papers.«arxiv-2109.12562».WncsRealization.memLp_w`,
  `Papers.«arxiv-2109.12562».WncsRealization.vecMean_w`,
  `Papers.«arxiv-2109.12562».WncsRealization.vecCov_w`,
  `Papers.«arxiv-2109.12562».memLp_clPlant`,
  `Papers.«arxiv-2109.12562».indepFun_pastShockIndices`.

## Source correspondence

- `Manuscript.tex` (`arXiv:2109.12562v5`):
  - Sections II-A and II-E (Eqs. (1) and (11)): `WncsRealization` Gaussian moments,
    `clBeta`, `clGamma`.
  - Section III (lines 362–363, Theorem 1): `StationaryDetPolicy`, `CausalPolicy`,
    coupled closed-loop trajectory definitions.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2109_12562

/-! ### Controller observations, causal policies, and stationary deterministic policies -/

/-- Controller observation received at the end of a single slot for all plants:
uplink ACK `β`, downlink ACK `γ`, and received local sensor estimate (`0` on uplink dropout). -/
abbrev ControllerObs (net : WncsNetwork) : Type :=
  (i : Fin net.N) → Bool × Bool × (Fin (net.plants i).n → ℝ)

/-- General causal controller-side deterministic scheduling policy selecting an action at slot `k`
measurably from the history of controller observations `(β_t, γ_t, β_t · x^s_t)_{t < k}`. -/
structure CausalPolicy (net : WncsNetwork) where
  /-- Action selection rule at slot `k` from prior observations. -/
  choose : (k : ℕ) → (Fin k → ControllerObs net) → SchedAction net.N net.M
  /-- Measurability of the action rule for every slot `k` and scheduling action `a`. -/
  measurable_choose :
    ∀ k a, MeasurableSet {h : Fin k → ControllerObs net | choose k h = a}

/-- A stationary deterministic scheduling policy (`Manuscript.tex:362–363`) with controller state
space `S`, time-invariant action map `act : S → SchedAction net.N net.M`, and time-invariant ACK
state transition `step`. -/
structure StationaryDetPolicy (net : WncsNetwork) (S : Type*) where
  /-- Initial controller scheduler state at `k = 0`. -/
  init : S
  /-- Time-invariant deterministic action map. -/
  act : S → SchedAction net.N net.M
  /-- Time-invariant state update from slot ACK outcomes `(β, γ)`. -/
  step : S → (Fin net.N → Bool) → (Fin net.N → Bool) → S

namespace StationaryDetPolicy

/-- Unrolled trajectory of internal states for a `StationaryDetPolicy` driven by ACK pairs
`bg k i = (β_{i,k}, γ_{i,k})`. -/
def runState {net : WncsNetwork} {S : Type*} (π : StationaryDetPolicy net S)
    (bg : ℕ → Fin net.N → Bool × Bool) : ℕ → S
  | 0 => π.init
  | k + 1 => π.step (runState π bg k) (fun i ↦ (bg k i).1) (fun i ↦ (bg k i).2)

/-- Definitional characterization of `runState`. -/
lemma runState_def {net : WncsNetwork} {S : Type*} (π : StationaryDetPolicy net S)
    (bg : ℕ → Fin net.N → Bool × Bool) :
    runState π bg =
      Nat.rec π.init (fun k s ↦ π.step s (fun i ↦ (bg k i).1) (fun i ↦ (bg k i).2)) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [runState, ih]

@[simp, grind =]
lemma runState_zero {net : WncsNetwork} {S : Type*} (π : StationaryDetPolicy net S)
    (bg : ℕ → Fin net.N → Bool × Bool) :
    runState π bg 0 = π.init := by unfold runState; rfl

@[simp, grind =]
lemma runState_succ {net : WncsNetwork} {S : Type*} (π : StationaryDetPolicy net S)
    (bg : ℕ → Fin net.N → Bool × Bool) (k : ℕ) :
    runState π bg (k + 1) =
      π.step (runState π bg k) (fun i ↦ (bg k i).1) (fun i ↦ (bg k i).2) := by
  conv_lhs => unfold runState

private def runFinState {net : WncsNetwork} {S : Type*} (π : StationaryDetPolicy net S) :
    ∀ k : ℕ, (Fin k → Fin net.N → Bool × Bool) → S
  | 0, _ => π.init
  | k + 1, bg =>
    π.step (runFinState π k (fun t ↦ bg t.castSucc))
      (fun i ↦ (bg ⟨k, Nat.lt_succ_self k⟩ i).1)
      (fun i ↦ (bg ⟨k, Nat.lt_succ_self k⟩ i).2)

private lemma runFinState_eq_runState {net : WncsNetwork} {S : Type*}
    (π : StationaryDetPolicy net S) (bg : ℕ → Fin net.N → Bool × Bool) (k : ℕ) :
    runFinState π k (fun t ↦ bg t) = runState π bg k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runFinState, runState_succ, Fin.val_castSucc, ih]

/-- Every `StationaryDetPolicy` embeds canonically into `CausalPolicy`. -/
def toCausalPolicy {net : WncsNetwork} {S : Type*}
    (π : StationaryDetPolicy net S) : CausalPolicy net where
  choose k h :=
    π.act (runFinState π k fun t i ↦ ((h t i).1, (h t i).2.1))
  measurable_choose k a := by
    let proj : (Fin k → ControllerObs net) → (Fin k → Fin net.N → Bool × Bool) :=
      fun h t i ↦ ((h t i).1, (h t i).2.1)
    have hproj : Measurable proj := by
      refine Measurable.of_eval fun t ↦ Measurable.of_eval fun i ↦ ?_
      exact Measurable.prodMk
        (measurable_fst.comp ((measurable_pi_apply i).comp (measurable_pi_apply t)))
        ((measurable_fst.comp measurable_snd).comp
          ((measurable_pi_apply i).comp (measurable_pi_apply t)))
    change MeasurableSet (proj ⁻¹' {bg | π.act (runFinState π k bg) = a})
    exact hproj (.of_discrete)

end StationaryDetPolicy

/-! ### Coupled closed-loop WNCS trajectories -/

/-- Closed-loop plant, sensor, controller, buffer, and observation prefix at slot `k`. -/
structure ClState (net : WncsNetwork) where
  /-- Current plant states $\mathbf{x}_{i,k}$. -/
  x : (i : Fin net.N) → Fin (net.plants i).n → ℝ
  /-- Current smart-sensor Kalman filter estimates $\mathbf{x}^s_{i,k}$. -/
  xs : (i : Fin net.N) → Fin (net.plants i).n → ℝ
  /-- Current controller remote estimates $\hat{\mathbf{x}}_{i,k}$. -/
  xhat : (i : Fin net.N) → Fin (net.plants i).n → ℝ
  /-- Actuator buffers carried over from slot `k - 1` (initialized to `buf0` at `k = 0`). -/
  bufPrev : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ
  /-- Controller observation history recorded at slots `t < k`. -/
  obs : ℕ → ControllerObs net

/-- Deterministic one-slot closed-loop update given slot index `k`, previous state `st`,
channel indicators `(chS, chC)`, and noises `(w, vNext)`. -/
noncomputable def clStep (net : WncsNetwork) (π : CausalPolicy net) (k : ℕ) (st : ClState net)
    (chS chC : Fin net.M → Fin net.N → Bool)
    (w : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (vNext : (i : Fin net.N) → Fin (net.plants i).p → ℝ) : ClState net :=
  let a := π.choose k (fun t : Fin k ↦ st.obs t)
  let beta : Fin net.N → Bool := fun i ↦
    match a.uplinkFreq i with | some m => chS m i | none => false
  let gamma : Fin net.N → Bool := fun i ↦
    match a.downlinkFreq i with | some m => chC m i | none => false
  let buf : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ := fun i ↦
    if gamma i then predictiveCmd (net.plants i) (st.xhat i)
    else shiftBuffer (net.plants i) (st.bufPrev i)
  let u : (i : Fin net.N) → Fin (net.plants i).m → ℝ := fun i ↦
    buf i ⟨0, (net.plants i).hv⟩
  let xNext : (i : Fin net.N) → Fin (net.plants i).n → ℝ := fun i ↦
    (net.plants i).A *ᵥ st.x i + (net.plants i).B *ᵥ u i + w i
  let xhatNext : (i : Fin net.N) → Fin (net.plants i).n → ℝ := fun i ↦
    if beta i then (net.plants i).A *ᵥ st.xs i + (net.plants i).B *ᵥ u i
    else (net.plants i).A *ᵥ st.xhat i + (net.plants i).B *ᵥ u i
  let xsNext : (i : Fin net.N) → Fin (net.plants i).n → ℝ := fun i ↦
    let P := net.plants i
    let xPred := P.A *ᵥ st.xs i + P.B *ᵥ u i
    let y := P.C *ᵥ xNext i + vNext i
    xPred + P.steadyGain *ᵥ (y - P.C *ᵥ xPred)
  { x := xNext
    xs := xsNext
    xhat := xhatNext
    bufPrev := buf
    obs := fun t ↦
      if t = k then fun i ↦ (beta i, gamma i, if beta i then st.xs i else 0)
      else st.obs t }

/-- Closed-loop state trajectory on a `WncsRealization`, starting from deterministic initial
controller state `(xhat0, buf0)`. -/
noncomputable def clState {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (ω : Ω) : ℕ → ClState net
  | 0 =>
    { x := fun i ↦ R.x0 i ω
      xs := fun i ↦ R.x0 i ω - R.es0 i ω
      xhat := xhat0
      bufPrev := buf0
      obs := fun _ _ ↦ (false, false, 0) }
  | k + 1 =>
    clStep net π k (clState π R xhat0 buf0 ω k)
      (fun m i ↦ R.chS m i k ω) (fun m i ↦ R.chC m i k ω)
      (fun i ↦ R.w i k ω) (fun i ↦ R.v i (k + 1) ω)

@[simp, grind =]
lemma clState_zero {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (ω : Ω) :
    clState π R xhat0 buf0 ω 0 =
      { x := fun i ↦ R.x0 i ω
        xs := fun i ↦ R.x0 i ω - R.es0 i ω
        xhat := xhat0
        bufPrev := buf0
        obs := fun _ _ ↦ (false, false, 0) } := by
  unfold clState; rfl

lemma clState_succ {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (ω : Ω) (k : ℕ) :
    clState π R xhat0 buf0 ω (k + 1) =
      clStep net π k (clState π R xhat0 buf0 ω k)
        (fun m i ↦ R.chS m i k ω) (fun m i ↦ R.chC m i k ω)
        (fun i ↦ R.w i k ω) (fun i ↦ R.v i (k + 1) ω) := by
  conv_lhs => unfold clState

section ClosedLoopProjections

variable {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable (π : CausalPolicy net) (R : WncsRealization net Ω P)
variable (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
variable (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)

/-- Scheduling action $\mathbf{a}_k$ chosen by policy `π` at slot `k`. -/
noncomputable def clAction (k : ℕ) (ω : Ω) : SchedAction net.N net.M :=
  π.choose k fun t : Fin k ↦ (clState π R xhat0 buf0 ω k).obs t

lemma clAction_def (k : ℕ) (ω : Ω) :
    clAction π R xhat0 buf0 k ω =
      π.choose k (fun t : Fin k ↦ (clState π R xhat0 buf0 ω k).obs t) := by
  unfold clAction; rfl

/-- Uplink packet reception indicator $\beta_{i,k}$ at slot `k`. -/
noncomputable def clBeta (i : Fin net.N) (k : ℕ) (ω : Ω) : Bool :=
  match (clAction π R xhat0 buf0 k ω).uplinkFreq i with
  | some m => R.chS m i k ω
  | none => false

lemma clBeta_def (i : Fin net.N) (k : ℕ) (ω : Ω) :
    clBeta π R xhat0 buf0 i k ω =
      match (clAction π R xhat0 buf0 k ω).uplinkFreq i with
      | some m => R.chS m i k ω
      | none => false := by
  unfold clBeta; rfl

/-- Downlink packet reception indicator $\gamma_{i,k}$ at slot `k`. -/
noncomputable def clGamma (i : Fin net.N) (k : ℕ) (ω : Ω) : Bool :=
  match (clAction π R xhat0 buf0 k ω).downlinkFreq i with
  | some m => R.chC m i k ω
  | none => false

lemma clGamma_def (i : Fin net.N) (k : ℕ) (ω : Ω) :
    clGamma π R xhat0 buf0 i k ω =
      match (clAction π R xhat0 buf0 k ω).downlinkFreq i with
      | some m => R.chC m i k ω
      | none => false := by
  unfold clGamma; rfl

lemma clBeta_eq_true_iff (i : Fin net.N) (k : ℕ) (ω : Ω) :
    clBeta π R xhat0 buf0 i k ω = true ↔
      ∃ m : Fin net.M,
        (clAction π R xhat0 buf0 k ω).isUplink m i ∧ R.chS m i k ω = true := by
  unfold clBeta
  cases h : (clAction π R xhat0 buf0 k ω).uplinkFreq i with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro m hm _
    have hs := (SchedAction.uplinkFreq_eq_some_iff _ i m).mpr hm
    rw [h] at hs
    simp at hs
  | some m =>
    have hm := (SchedAction.uplinkFreq_eq_some_iff _ i m).mp h
    refine ⟨fun hch ↦ ⟨m, hm, hch⟩, fun ⟨m', hm', hch'⟩ ↦ ?_⟩
    have hs := (SchedAction.uplinkFreq_eq_some_iff _ i m').mpr hm'
    rw [h] at hs
    cases Option.some.inj hs
    exact hch'

lemma clGamma_eq_true_iff (i : Fin net.N) (k : ℕ) (ω : Ω) :
    clGamma π R xhat0 buf0 i k ω = true ↔
      ∃ m : Fin net.M,
        (clAction π R xhat0 buf0 k ω).isDownlink m i ∧ R.chC m i k ω = true := by
  unfold clGamma
  cases h : (clAction π R xhat0 buf0 k ω).downlinkFreq i with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro m hm _
    have hs := (SchedAction.downlinkFreq_eq_some_iff _ i m).mpr hm
    rw [h] at hs
    simp at hs
  | some m =>
    have hm := (SchedAction.downlinkFreq_eq_some_iff _ i m).mp h
    refine ⟨fun hch ↦ ⟨m, hm, hch⟩, fun ⟨m', hm', hch'⟩ ↦ ?_⟩
    have hs := (SchedAction.downlinkFreq_eq_some_iff _ i m').mpr hm'
    rw [h] at hs
    cases Option.some.inj hs
    exact hch'

/-- Closed-loop actuator control buffer $\mathcal{U}_{i,k}$. -/
noncomputable def clBuf (i : Fin net.N) (k : ℕ) (ω : Ω) :
    Fin (net.plants i).v → Fin (net.plants i).m → ℝ :=
  (clState π R xhat0 buf0 ω (k + 1)).bufPrev i

/-- Closed-loop applied control $\mathbf{u}_{i,k}$. -/
noncomputable def clControl (i : Fin net.N) (k : ℕ) (ω : Ω) : Fin (net.plants i).m → ℝ :=
  clBuf π R xhat0 buf0 i k ω ⟨0, (net.plants i).hv⟩

/-- Closed-loop plant state $\mathbf{x}_{i,k}$. -/
noncomputable def clPlant (i : Fin net.N) (k : ℕ) (ω : Ω) : Fin (net.plants i).n → ℝ :=
  (clState π R xhat0 buf0 ω k).x i

/-- Closed-loop smart-sensor estimate $\mathbf{x}^s_{i,k}$. -/
noncomputable def clSensorEst (i : Fin net.N) (k : ℕ) (ω : Ω) : Fin (net.plants i).n → ℝ :=
  (clState π R xhat0 buf0 ω k).xs i

/-- Closed-loop remote estimate $\hat{\mathbf{x}}_{i,k}$. -/
noncomputable def clRemoteEst (i : Fin net.N) (k : ℕ) (ω : Ω) : Fin (net.plants i).n → ℝ :=
  (clState π R xhat0 buf0 ω k).xhat i

/-- Closed-loop smart-sensor estimation error $\mathbf{e}^s_{i,k} =
\mathbf{x}_{i,k} - \mathbf{x}^s_{i,k}$. -/
noncomputable def clSensorErr (i : Fin net.N) (k : ℕ) (ω : Ω) : Fin (net.plants i).n → ℝ :=
  clPlant π R xhat0 buf0 i k ω - clSensorEst π R xhat0 buf0 i k ω

/-- Closed-loop remote estimation error $\mathbf{e}_{i,k} =
\mathbf{x}_{i,k} - \hat{\mathbf{x}}_{i,k}$. -/
noncomputable def clRemoteErr (i : Fin net.N) (k : ℕ) (ω : Ω) : Fin (net.plants i).n → ℝ :=
  clPlant π R xhat0 buf0 i k ω - clRemoteEst π R xhat0 buf0 i k ω

lemma clStep_obs_lt {k t : ℕ} (ht : t < k) (st : ClState net)
    (chS chC : Fin net.M → Fin net.N → Bool)
    (w : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (vNext : (i : Fin net.N) → Fin (net.plants i).p → ℝ) :
    (clStep net π k st chS chC w vNext).obs t = st.obs t := by
  simpa [ht.ne] using show (clStep net π k st chS chC w vNext).obs t =
    if t = k then _ else st.obs t from rfl

lemma clState_obs_lt (ω : Ω) {t k : ℕ} (ht : t < k) :
    (clState π R xhat0 buf0 ω k).obs t =
      fun i ↦ (clBeta π R xhat0 buf0 i t ω, clGamma π R xhat0 buf0 i t ω,
        if clBeta π R xhat0 buf0 i t ω then clSensorEst π R xhat0 buf0 i t ω else 0) := by
  induction k with
  | zero => exact (Nat.not_lt_zero t ht).elim
  | succ k ih =>
    rw [clState_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
    · rw [clStep_obs_lt π hlt, ih hlt]
    · simp only [clStep, ↓reduceIte]
      rfl

lemma clPlant_eq_plantState (i : Fin net.N) (k : ℕ) (ω : Ω) :
    clPlant π R xhat0 buf0 i k ω =
      plantState (net.plants i) (R.x0 i ω)
        (fun t ↦ clControl π R xhat0 buf0 i t ω) (fun t ↦ R.w i t ω) k := by
  induction k with
  | zero => simp [clPlant]
  | succ k ih =>
    simp only [clPlant, clState_succ, clStep, plantState_succ]
    rw [← ih]
    rfl

lemma clBuf_eq_controlBuffer (i : Fin net.N) (k : ℕ) (ω : Ω) :
    clBuf π R xhat0 buf0 i k ω =
      controlBuffer (net.plants i) (buf0 i)
        (fun t ↦ clRemoteEst π R xhat0 buf0 i t ω)
        (fun t ↦ clGamma π R xhat0 buf0 i t ω) k := by
  induction k with
  | zero =>
    simp only [clBuf, clState_succ, clStep, clState_zero, controlBuffer_zero]
    rfl
  | succ k ih =>
    simp only [clBuf, clState_succ, clStep, controlBuffer_succ]
    rw [← ih]
    rfl

lemma clControl_eq_appliedControl (i : Fin net.N) (k : ℕ) (ω : Ω) :
    clControl π R xhat0 buf0 i k ω =
      appliedControl (net.plants i) (buf0 i)
        (fun t ↦ clRemoteEst π R xhat0 buf0 i t ω)
        (fun t ↦ clGamma π R xhat0 buf0 i t ω) k := by
  unfold clControl
  rw [appliedControl_apply, clBuf_eq_controlBuffer]

lemma clSensorEst_eq_sensorEstimate (i : Fin net.N) (k : ℕ) (ω : Ω) :
    clSensorEst π R xhat0 buf0 i k ω =
      sensorEstimate (net.plants i) (R.x0 i ω) (R.x0 i ω - R.es0 i ω)
        (fun t ↦ clControl π R xhat0 buf0 i t ω) (fun t ↦ R.w i t ω)
        (fun t ↦ R.v i t ω) k := by
  induction k with
  | zero => simp [clSensorEst]
  | succ k ih =>
    simp only [clSensorEst, clState_succ, clStep, sensorEstimate_succ]
    rw [← ih, ← clPlant_eq_plantState]
    rfl

lemma clRemoteEst_eq_remoteEstimate (i : Fin net.N) (k : ℕ) (ω : Ω) :
    clRemoteEst π R xhat0 buf0 i k ω =
      remoteEstimate (net.plants i) (R.x0 i ω) (R.x0 i ω - R.es0 i ω) (xhat0 i)
        (fun t ↦ clControl π R xhat0 buf0 i t ω) (fun t ↦ R.w i t ω)
        (fun t ↦ R.v i t ω) (fun t ↦ clBeta π R xhat0 buf0 i t ω) k := by
  induction k with
  | zero => simp [clRemoteEst]
  | succ k ih =>
    simp only [clRemoteEst, clState_succ, clStep, remoteEstimate_succ]
    rw [← ih, ← clSensorEst_eq_sensorEstimate]
    rfl

lemma clSensorErr_eq_sensorError (i : Fin net.N) (k : ℕ) (ω : Ω) :
    clSensorErr π R xhat0 buf0 i k ω =
      sensorError (net.plants i) (R.x0 i ω) (R.x0 i ω - R.es0 i ω)
        (fun t ↦ clControl π R xhat0 buf0 i t ω) (fun t ↦ R.w i t ω)
        (fun t ↦ R.v i t ω) k := by
  unfold clSensorErr
  rw [sensorError_def, clPlant_eq_plantState, clSensorEst_eq_sensorEstimate]

lemma clRemoteErr_eq_remoteError (i : Fin net.N) (k : ℕ) (ω : Ω) :
    clRemoteErr π R xhat0 buf0 i k ω =
      remoteError (net.plants i) (R.x0 i ω) (R.x0 i ω - R.es0 i ω) (xhat0 i)
        (fun t ↦ clControl π R xhat0 buf0 i t ω) (fun t ↦ R.w i t ω)
        (fun t ↦ R.v i t ω) (fun t ↦ clBeta π R xhat0 buf0 i t ω) k := by
  unfold clRemoteErr
  rw [remoteError_def, clPlant_eq_plantState, clRemoteEst_eq_remoteEstimate]

@[simp]
lemma clSensorErr_zero (i : Fin net.N) (ω : Ω) :
    clSensorErr π R xhat0 buf0 i 0 ω = R.es0 i ω := by
  rw [clSensorErr_eq_sensorError, sensorError_zero]
  ext j; simp

theorem clAction_stationary {S : Type*} (π : StationaryDetPolicy net S) (k : ℕ) (ω : Ω) :
    clAction π.toCausalPolicy R xhat0 buf0 k ω =
      π.act (π.runState (fun t i ↦
        (clBeta π.toCausalPolicy R xhat0 buf0 i t ω,
          clGamma π.toCausalPolicy R xhat0 buf0 i t ω)) k) := by
  rw [clAction_def]
  have hobs : (fun t : Fin k ↦ fun i ↦
      (((clState π.toCausalPolicy R xhat0 buf0 ω k).obs t i).1,
        ((clState π.toCausalPolicy R xhat0 buf0 ω k).obs t i).2.1)) =
      fun t : Fin k ↦ fun i ↦
        (clBeta π.toCausalPolicy R xhat0 buf0 i (t : ℕ) ω,
          clGamma π.toCausalPolicy R xhat0 buf0 i (t : ℕ) ω) := by
    ext t i <;> rw [clState_obs_lt π.toCausalPolicy R xhat0 buf0 ω t.isLt]
  change π.act (StationaryDetPolicy.runFinState π k fun t i ↦
      (((clState π.toCausalPolicy R xhat0 buf0 ω k).obs t i).1,
        ((clState π.toCausalPolicy R xhat0 buf0 ω k).obs t i).2.1)) = _
  rw [hobs]
  exact congrArg π.act (StationaryDetPolicy.runFinState_eq_runState π
    (fun t i ↦ (clBeta π.toCausalPolicy R xhat0 buf0 i t ω,
      clGamma π.toCausalPolicy R xhat0 buf0 i t ω)) k)

end ClosedLoopProjections

/-! ### Gaussian disturbance moments, shock factorization, independence, and $L^2$ moments -/

section GaussianMoments

private lemma moments_of_hasLaw_zero_gaussian {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] {P : Measure Ω} {X : Ω → d → ℝ} {S : Matrix d d ℝ}
    (hS : S.PosSemidef)
    (hLaw : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω)) (ProbabilityTheory.multivariateGaussian 0 S) P) :
    (∀ i, MemLp (fun ω ↦ X ω i) 2 P) ∧
      ProbabilityTheory.vecMean P X = 0 ∧
      ProbabilityTheory.vecCov P X = S := by
  have : IsProbabilityMeasure P := hLaw.hasGaussianLaw.isProbabilityMeasure
  have h0 : (0 : EuclideanSpace ℝ d) = WithLp.toLp 2 (0 : d → ℝ) := rfl
  have hS_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω))
      (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 (0 : d → ℝ)) S) P := by
    simpa [← h0] using hLaw
  have hXi : ∀ i : d, HasLaw (fun ω ↦ X ω i) (gaussianReal 0 (S i i).toNNReal) P := fun i ↦
    (measurePreserving_eval_multivariateGaussian (μ := WithLp.toLp 2 0) hS (i := i)).hasLaw.comp
      hS_law
  refine ⟨fun i ↦ (hXi i).hasGaussianLaw.memLp_two,
    funext fun i ↦ by
      rw [vecMean_apply, (hXi i).integral_eq, integral_id_gaussianReal]; rfl, ?_⟩
  ext i j; rw [vecCov_apply]
  have hcov := covariance_map (μ := P)
    (X := fun z : EuclideanSpace ℝ d ↦ z i) (Y := fun z : EuclideanSpace ℝ d ↦ z j)
    (Z := fun ω ↦ WithLp.toLp 2 (X ω)) (by fun_prop) (by fun_prop) hLaw.aemeasurable
  simpa [Function.comp_def, hS_law.map_eq, covariance_eval_multivariateGaussian hS] using hcov.symm

lemma WncsRealization.memLp_w {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (i : Fin net.N) (k : ℕ)
    (j : Fin (net.plants i).n) : MemLp (fun ω ↦ R.w i k ω j) 2 P :=
  (moments_of_hasLaw_zero_gaussian (net.plants i).hQw (R.hw_gauss i k)).1 j

lemma WncsRealization.vecMean_w {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (i : Fin net.N) (k : ℕ) :
    ProbabilityTheory.vecMean P (R.w i k) = 0 :=
  (moments_of_hasLaw_zero_gaussian (net.plants i).hQw (R.hw_gauss i k)).2.1

lemma WncsRealization.vecCov_w {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (i : Fin net.N) (k : ℕ) :
    ProbabilityTheory.vecCov P (R.w i k) = (net.plants i).Qw :=
  (moments_of_hasLaw_zero_gaussian (net.plants i).hQw (R.hw_gauss i k)).2.2

lemma WncsRealization.memLp_v {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (i : Fin net.N) (k : ℕ)
    (j : Fin (net.plants i).p) : MemLp (fun ω ↦ R.v i k ω j) 2 P :=
  (moments_of_hasLaw_zero_gaussian (net.plants i).hQv.posSemidef (R.hv_gauss i k)).1 j

lemma WncsRealization.vecMean_v {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (i : Fin net.N) (k : ℕ) :
    ProbabilityTheory.vecMean P (R.v i k) = 0 :=
  (moments_of_hasLaw_zero_gaussian (net.plants i).hQv.posSemidef (R.hv_gauss i k)).2.1

lemma WncsRealization.vecCov_v {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (i : Fin net.N) (k : ℕ) :
    ProbabilityTheory.vecCov P (R.v i k) = (net.plants i).Qv :=
  (moments_of_hasLaw_zero_gaussian (net.plants i).hQv.posSemidef (R.hv_gauss i k)).2.2

end GaussianMoments

section ShockFactorization

/-- Finite collection of stochastic shock indices at times `< k`, together with initial data
`Sum.inl ()`. -/
noncomputable def pastShockIndices (net : WncsNetwork) (k : ℕ) :
    Finset (WncsShockIdx net.N net.M) := by
  classical
  exact ({(Sum.inl () : WncsShockIdx net.N net.M)} : Finset (WncsShockIdx net.N net.M)) ∪
    ((Finset.univ ×ˢ Finset.range k).image (fun p ↦ (Sum.inr (Sum.inl p) :
      WncsShockIdx net.N net.M)) ∪
     (Finset.univ ×ˢ Finset.range k).image (fun p ↦ (Sum.inr (Sum.inr (Sum.inl p)) :
      WncsShockIdx net.N net.M)) ∪
     (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.range k)).image
       (fun p ↦ (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) : WncsShockIdx net.N net.M)) ∪
     (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.range k)).image
       (fun p ↦ (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))) : WncsShockIdx net.N net.M)))

private lemma mem_pastShockIndices_iff (net : WncsNetwork) (k : ℕ)
    (x : WncsShockIdx net.N net.M) :
    x ∈ pastShockIndices net k ↔
      match x with
      | Sum.inl () => True
      | Sum.inr (Sum.inl (_, t)) => t < k
      | Sum.inr (Sum.inr (Sum.inl (_, t))) => t < k
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, _, t)))) => t < k
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, _, t)))) => t < k := by
  classical
  unfold pastShockIndices
  rcases x with ⟨⟩ | ⟨i, t⟩ | ⟨i, t⟩ | ⟨m, i, t⟩ | ⟨m, i, t⟩
  · simp
  · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, Finset.mem_range, true_and]
    constructor
    · rintro (h | (((⟨⟨_, _⟩, ht, h⟩ | ⟨⟨_, _⟩, _, h⟩) | ⟨⟨_, _, _⟩, _, h⟩) |
        ⟨⟨_, _, _⟩, _, h⟩)) <;> cases h; exact ht
    · intro ht
      exact Or.inr (Or.inl (Or.inl (Or.inl ⟨(i, t), ht, rfl⟩)))
  · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, Finset.mem_range, true_and]
    constructor
    · rintro (h | (((⟨⟨_, _⟩, _, h⟩ | ⟨⟨_, _⟩, ht, h⟩) | ⟨⟨_, _, _⟩, _, h⟩) |
        ⟨⟨_, _, _⟩, _, h⟩)) <;> cases h; exact ht
    · intro ht
      exact Or.inr (Or.inl (Or.inl (Or.inr ⟨(i, t), ht, rfl⟩)))
  · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, Finset.mem_range, true_and]
    constructor
    · rintro (h | (((⟨⟨_, _⟩, _, h⟩ | ⟨⟨_, _⟩, _, h⟩) | ⟨⟨_, _, _⟩, ht, h⟩) |
        ⟨⟨_, _, _⟩, _, h⟩)) <;> cases h; exact ht
    · intro ht
      exact Or.inr (Or.inl (Or.inr ⟨(m, i, t), ht, rfl⟩))
  · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, Finset.mem_range, true_and]
    constructor
    · rintro (h | (((⟨⟨_, _⟩, _, h⟩ | ⟨⟨_, _⟩, _, h⟩) | ⟨⟨_, _, _⟩, _, h⟩) |
        ⟨⟨_, _, _⟩, ht, h⟩)) <;> cases h; exact ht
    · intro ht
      exact Or.inr (Or.inr ⟨(m, i, t), ht, rfl⟩)

lemma pastShockIndices_mono (net : WncsNetwork) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    pastShockIndices net k₁ ⊆ pastShockIndices net k₂ := by
  intro x hx
  rw [mem_pastShockIndices_iff] at hx ⊢
  rcases x with ⟨⟩ | ⟨i, t⟩ | ⟨i, t⟩ | ⟨m, i, t⟩ | ⟨m, i, t⟩ <;>
    first | exact trivial | exact lt_of_lt_of_le hx hk

lemma mem_pastShockIndices_init (net : WncsNetwork) (k : ℕ) :
    (Sum.inl () : WncsShockIdx net.N net.M) ∈ pastShockIndices net k :=
  (mem_pastShockIndices_iff net k _).mpr trivial

lemma mem_pastShockIndices_w {net : WncsNetwork} (i : Fin net.N) {k t : ℕ} (ht : t < k) :
    (Sum.inr (Sum.inl (i, t)) : WncsShockIdx net.N net.M) ∈ pastShockIndices net k :=
  (mem_pastShockIndices_iff net k _).mpr ht

lemma mem_pastShockIndices_v {net : WncsNetwork} (i : Fin net.N) {k t : ℕ} (ht : t < k) :
    (Sum.inr (Sum.inr (Sum.inl (i, t))) : WncsShockIdx net.N net.M) ∈ pastShockIndices net k :=
  (mem_pastShockIndices_iff net k _).mpr ht

lemma mem_pastShockIndices_chS {net : WncsNetwork} (m : Fin net.M) (i : Fin net.N)
    {k t : ℕ} (ht : t < k) :
    (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, i, t)))) : WncsShockIdx net.N net.M) ∈
      pastShockIndices net k :=
  (mem_pastShockIndices_iff net k _).mpr ht

lemma mem_pastShockIndices_chC {net : WncsNetwork} (m : Fin net.M) (i : Fin net.N)
    {k t : ℕ} (ht : t < k) :
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, i, t)))) : WncsShockIdx net.N net.M) ∈
      pastShockIndices net k :=
  (mem_pastShockIndices_iff net k _).mpr ht

lemma notMem_pastShockIndices_w {net : WncsNetwork} (i : Fin net.N) {k t : ℕ} (hk : k ≤ t) :
    (Sum.inr (Sum.inl (i, t)) : WncsShockIdx net.N net.M) ∉ pastShockIndices net k := by
  rw [mem_pastShockIndices_iff]; omega

lemma notMem_pastShockIndices_v {net : WncsNetwork} (i : Fin net.N) {k t : ℕ} (hk : k ≤ t) :
    (Sum.inr (Sum.inr (Sum.inl (i, t))) : WncsShockIdx net.N net.M) ∉
      pastShockIndices net k := by
  rw [mem_pastShockIndices_iff]; omega

lemma notMem_pastShockIndices_chS {net : WncsNetwork} (m : Fin net.M) (i : Fin net.N)
    {k t : ℕ} (hk : k ≤ t) :
    (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, i, t)))) : WncsShockIdx net.N net.M) ∉
      pastShockIndices net k := by
  rw [mem_pastShockIndices_iff]; omega

lemma notMem_pastShockIndices_chC {net : WncsNetwork} (m : Fin net.M) (i : Fin net.N)
    {k t : ℕ} (hk : k ≤ t) :
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, i, t)))) : WncsShockIdx net.N net.M) ∉
      pastShockIndices net k := by
  rw [mem_pastShockIndices_iff]; omega

/-- Canonical shock family matching `WncsRealization.hIndep`. -/
def shockFun {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) :
    (idx : WncsShockIdx net.N net.M) → Ω → WncsShockType net idx
  | Sum.inl () => fun ω i ↦ (R.x0 i ω, R.es0 i ω)
  | Sum.inr (Sum.inl (i, k)) => R.w i k
  | Sum.inr (Sum.inr (Sum.inl (i, k))) => R.v i (k + 1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, i, k)))) => R.chS m i k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, i, k)))) => R.chC m i k

lemma aemeasurable_shockFun {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (idx : WncsShockIdx net.N net.M) :
    AEMeasurable (shockFun R idx) P := by
  rcases idx with ⟨⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨m, i, k⟩ | ⟨m, i, k⟩
  · exact (Measurable.of_eval fun i ↦
      Measurable.prodMk (R.hx0_meas i) (R.hes0_meas i)).aemeasurable
  · exact (WithLp.measurable_ofLp 2 (Fin (net.plants i).n → ℝ)).comp_aemeasurable
      (R.hw_gauss i k).aemeasurable
  · exact (WithLp.measurable_ofLp 2 (Fin (net.plants i).p → ℝ)).comp_aemeasurable
      (R.hv_gauss i (k + 1)).aemeasurable
  · exact (R.hchS_meas m i k).aemeasurable
  · exact (R.hchC_meas m i k).aemeasurable

/-- Every finite shock prefix `(shockFun R idx)_{idx ∈ pastShockIndices net k}` is independent of
any finite set `T` of disjoint shock indices. -/
theorem indepFun_pastShockIndices {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (k : ℕ)
    (T : Finset (WncsShockIdx net.N net.M)) (hdisj : Disjoint (pastShockIndices net k) T) :
    IndepFun
      (fun ω (idx : pastShockIndices net k) ↦ shockFun R idx.1 ω)
      (fun ω (idx : T) ↦ shockFun R idx.1 ω) P :=
  R.hIndep.indepFun_finset₀ (pastShockIndices net k) T hdisj (aemeasurable_shockFun R)

/-- Auxiliary deterministic state recursion given explicit shock sequences. -/
noncomputable def clStateFromSeq (net : WncsNetwork) (π : CausalPolicy net)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (init : (i : Fin net.N) → (Fin (net.plants i).n → ℝ) × (Fin (net.plants i).n → ℝ))
    (w : ℕ → (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (v : ℕ → (i : Fin net.N) → Fin (net.plants i).p → ℝ)
    (chS chC : ℕ → Fin net.M → Fin net.N → Bool) : ℕ → ClState net
  | 0 =>
    { x := fun i ↦ (init i).1
      xs := fun i ↦ (init i).1 - (init i).2
      xhat := xhat0
      bufPrev := buf0
      obs := fun _ _ ↦ (false, false, 0) }
  | k + 1 =>
    clStep net π k (clStateFromSeq net π xhat0 buf0 init w v chS chC k)
      (chS k) (chC k) (w k) (v k)

lemma clStateFromSeq_congr (net : WncsNetwork) (π : CausalPolicy net)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (init₁ init₂ : (i : Fin net.N) → (Fin (net.plants i).n → ℝ) × (Fin (net.plants i).n → ℝ))
    (w₁ w₂ : ℕ → (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (v₁ v₂ : ℕ → (i : Fin net.N) → Fin (net.plants i).p → ℝ)
    (chS₁ chS₂ chC₁ chC₂ : ℕ → Fin net.M → Fin net.N → Bool)
    {k : ℕ} (hinit : init₁ = init₂)
    (hw : ∀ t < k, w₁ t = w₂ t) (hv : ∀ t < k, v₁ t = v₂ t)
    (hS : ∀ t < k, chS₁ t = chS₂ t) (hC : ∀ t < k, chC₁ t = chC₂ t) :
    clStateFromSeq net π xhat0 buf0 init₁ w₁ v₁ chS₁ chC₁ k =
      clStateFromSeq net π xhat0 buf0 init₂ w₂ v₂ chS₂ chC₂ k := by
  induction k with
  | zero => simp [clStateFromSeq, hinit]
  | succ k ih =>
    simp only [clStateFromSeq]
    rw [ih (fun t ht ↦ hw t (Nat.lt_succ_of_lt ht))
        (fun t ht ↦ hv t (Nat.lt_succ_of_lt ht))
        (fun t ht ↦ hS t (Nat.lt_succ_of_lt ht))
        (fun t ht ↦ hC t (Nat.lt_succ_of_lt ht)),
      hw k (Nat.lt_succ_self k), hv k (Nat.lt_succ_self k),
      hS k (Nat.lt_succ_self k), hC k (Nat.lt_succ_self k)]

lemma clState_eq_clStateFromSeq {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (ω : Ω) (k : ℕ) :
    clState π R xhat0 buf0 ω k =
      clStateFromSeq net π xhat0 buf0 (fun i ↦ (R.x0 i ω, R.es0 i ω))
        (fun t i ↦ R.w i t ω) (fun t i ↦ R.v i (t + 1) ω)
        (fun t m i ↦ R.chS m i t ω) (fun t m i ↦ R.chC m i t ω) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [clState_succ]
    simp only [clStateFromSeq, ih]

/-- Deterministic map from the finite shock prefix of `pastShockIndices net k` to `ClState net`. -/
noncomputable def clStateFromPrefix (net : WncsNetwork) (π : CausalPolicy net)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (k : ℕ) (p : (idx : pastShockIndices net k) → WncsShockType net idx.1) : ClState net :=
  clStateFromSeq net π xhat0 buf0
    (p ⟨Sum.inl (), mem_pastShockIndices_init net k⟩)
    (fun t i ↦ if ht : t < k then p ⟨Sum.inr (Sum.inl (i, t)), mem_pastShockIndices_w i ht⟩
      else 0)
    (fun t i ↦ if ht : t < k then
      p ⟨Sum.inr (Sum.inr (Sum.inl (i, t))), mem_pastShockIndices_v i ht⟩ else 0)
    (fun t m i ↦ if ht : t < k then
      p ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, i, t)))), mem_pastShockIndices_chS m i ht⟩
      else false)
    (fun t m i ↦ if ht : t < k then
      p ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, i, t)))), mem_pastShockIndices_chC m i ht⟩
      else false)
    k

lemma clState_eq_clStateFromPrefix {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (ω : Ω) (k : ℕ) :
    clState π R xhat0 buf0 ω k =
      clStateFromPrefix net π xhat0 buf0 k
        (fun idx : pastShockIndices net k ↦ shockFun R idx.1 ω) := by
  rw [clState_eq_clStateFromSeq]
  unfold clStateFromPrefix
  refine clStateFromSeq_congr net π xhat0 buf0 _ _ _ _ _ _ _ _ _ _ rfl ?_ ?_ ?_ ?_
  · intro t ht; ext i j; simp [ht, shockFun]
  · intro t ht; ext i j; simp [ht, shockFun]
  · intro t ht; ext m i; simp [ht, shockFun]
  · intro t ht; ext m i; simp [ht, shockFun]

/-- Product comap measurable space structure on closed-loop state `ClState`. -/
local instance instMeasurableSpaceClState (net : WncsNetwork) :
    MeasurableSpace (ClState net) :=
  MeasurableSpace.comap (fun st : ClState net ↦
    (st.x, st.xs, st.xhat, st.bufPrev, st.obs)) inferInstance

private lemma measurable_clState_mk {net : WncsNetwork} {α : Type*} [MeasurableSpace α]
    {fx : α → (i : Fin net.N) → Fin (net.plants i).n → ℝ}
    {fxs : α → (i : Fin net.N) → Fin (net.plants i).n → ℝ}
    {fxhat : α → (i : Fin net.N) → Fin (net.plants i).n → ℝ}
    {fbuf : α → (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ}
    {fobs : α → ℕ → ControllerObs net}
    (hx : Measurable fx) (hxs : Measurable fxs) (hxhat : Measurable fxhat)
    (hbuf : Measurable fbuf) (hobs : Measurable fobs) :
    Measurable (fun a ↦ ClState.mk (fx a) (fxs a) (fxhat a) (fbuf a) (fobs a)) := by
  rw [measurable_iff_comap_le, instMeasurableSpaceClState, MeasurableSpace.comap_comp]
  exact (hx.prodMk (hxs.prodMk (hxhat.prodMk (hbuf.prodMk hobs)))).comap_le

private lemma measurable_clState_tuple {net : WncsNetwork} :
    Measurable (fun st : ClState net ↦ (st.x, st.xs, st.xhat, st.bufPrev, st.obs)) :=
  Measurable.of_comap_le le_rfl

private lemma measurable_clState_x {net : WncsNetwork} :
    Measurable (fun st : ClState net ↦ st.x) :=
  measurable_fst.comp measurable_clState_tuple

private lemma measurable_clState_xs {net : WncsNetwork} :
    Measurable (fun st : ClState net ↦ st.xs) :=
  (measurable_fst.comp measurable_snd).comp measurable_clState_tuple

private lemma measurable_clState_xhat {net : WncsNetwork} :
    Measurable (fun st : ClState net ↦ st.xhat) :=
  (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp measurable_clState_tuple

private lemma measurable_clState_bufPrev {net : WncsNetwork} :
    Measurable (fun st : ClState net ↦ st.bufPrev) :=
  (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp
    measurable_clState_tuple

private lemma measurable_clState_obs {net : WncsNetwork} :
    Measurable (fun st : ClState net ↦ st.obs) :=
  (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp
    measurable_clState_tuple

private lemma measurable_mulVec_apply {n m : Type*} [Fintype m]
    (M : Matrix n m ℝ) {α : Type*} [MeasurableSpace α] {f : α → m → ℝ}
    (hf : Measurable f) : Measurable (fun a ↦ M *ᵥ f a) := by
  refine Measurable.of_eval fun i ↦ ?_
  change Measurable (fun a ↦ ∑ j : m, M i j * f a j)
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul ((measurable_pi_apply j).comp hf)

private lemma measurable_clStep {net : WncsNetwork} (π : CausalPolicy net) (k : ℕ)
    {α : Type*} [MeasurableSpace α]
    {fst : α → ClState net} {fS fC : α → Fin net.M → Fin net.N → Bool}
    {fw : α → (i : Fin net.N) → Fin (net.plants i).n → ℝ}
    {fv : α → (i : Fin net.N) → Fin (net.plants i).p → ℝ}
    (hst : Measurable fst) (hS : Measurable fS) (hC : Measurable fC)
    (hw : Measurable fw) (hv : Measurable fv) :
    Measurable (fun a ↦ clStep net π k (fst a) (fS a) (fC a) (fw a) (fv a)) := by
  let _ : MeasurableSpace (SchedAction net.N net.M) := ⊤
  let _ : MeasurableSingletonClass (SchedAction net.N net.M) := ⟨fun _ ↦ trivial⟩
  have hobs_fin : Measurable (fun a (t : Fin k) ↦ (fst a).obs t) :=
    Measurable.of_eval fun t ↦ (measurable_pi_apply (t : ℕ)).comp
      (measurable_clState_obs.comp hst)
  let actAt : α → SchedAction net.N net.M := fun a ↦ π.choose k fun t : Fin k ↦ (fst a).obs t
  have ha : Measurable actAt :=
    measurable_to_countable fun a ↦ (π.measurable_choose k (actAt a)).preimage hobs_fin
  let betaAt : α → Fin net.N → Bool := fun a i ↦
    match (actAt a).uplinkFreq i with | some m => fS a m i | none => false
  let gammaAt : α → Fin net.N → Bool := fun a i ↦
    match (actAt a).downlinkFreq i with | some m => fC a m i | none => false
  have hbeta_set : ∀ (i : Fin net.N) (b : Bool), MeasurableSet {a | betaAt a i = b} := by
    intro i b
    have hset : {a | betaAt a i = b} =
        ⋃ act : SchedAction net.N net.M, {a | actAt a = act} ∩
          match act.uplinkFreq i with
          | some m => {a | fS a m i = b}
          | none => {a | false = b} := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h
        refine ⟨actAt a, rfl, ?_⟩
        cases hact : (actAt a).uplinkFreq i with
        | none => simpa [betaAt, hact] using h
        | some m => simpa [betaAt, hact] using h
      · rintro ⟨act, rfl, h⟩
        cases hact : (actAt a).uplinkFreq i with
        | none => simpa [betaAt, hact] using h
        | some m => simpa [betaAt, hact] using h
    rw [hset]
    refine MeasurableSet.iUnion fun act ↦ (ha (measurableSet_singleton act)).inter ?_
    rcases hact : act.uplinkFreq i with _ | m
    · by_cases hb : false = b <;> simp [hb]
    · exact ((measurable_pi_apply i).comp ((measurable_pi_apply m).comp hS))
        (measurableSet_singleton b)
  have hbeta : Measurable betaAt :=
    Measurable.of_eval fun i ↦ measurable_to_countable fun a ↦ hbeta_set i (betaAt a i)
  have hgamma_set : ∀ (i : Fin net.N) (b : Bool), MeasurableSet {a | gammaAt a i = b} := by
    intro i b
    have hset : {a | gammaAt a i = b} =
        ⋃ act : SchedAction net.N net.M, {a | actAt a = act} ∩
          match act.downlinkFreq i with
          | some m => {a | fC a m i = b}
          | none => {a | false = b} := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h
        refine ⟨actAt a, rfl, ?_⟩
        cases hact : (actAt a).downlinkFreq i with
        | none => simpa [gammaAt, hact] using h
        | some m => simpa [gammaAt, hact] using h
      · rintro ⟨act, rfl, h⟩
        cases hact : (actAt a).downlinkFreq i with
        | none => simpa [gammaAt, hact] using h
        | some m => simpa [gammaAt, hact] using h
    rw [hset]
    refine MeasurableSet.iUnion fun act ↦ (ha (measurableSet_singleton act)).inter ?_
    rcases hact : act.downlinkFreq i with _ | m
    · by_cases hb : false = b <;> simp [hb]
    · exact ((measurable_pi_apply i).comp ((measurable_pi_apply m).comp hC))
        (measurableSet_singleton b)
  have hgamma : Measurable gammaAt :=
    Measurable.of_eval fun i ↦ measurable_to_countable fun a ↦ hgamma_set i (gammaAt a i)
  let bufAt : α → (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ :=
    fun a i ↦ if gammaAt a i then predictiveCmd (net.plants i) ((fst a).xhat i)
      else shiftBuffer (net.plants i) ((fst a).bufPrev i)
  have hbuf : Measurable bufAt := by
    refine Measurable.of_eval fun i ↦ Measurable.ite ?_ ?_ ?_
    · exact ((measurable_pi_apply i).comp hgamma) (measurableSet_singleton true)
    · refine Measurable.of_eval fun j ↦ ?_
      simp only [predictiveCmd_apply]
      exact measurable_mulVec_apply _
        ((measurable_pi_apply i).comp (measurable_clState_xhat.comp hst))
    · refine Measurable.of_eval fun j ↦ ?_
      simp only [shiftBuffer_apply]
      split_ifs with h
      · exact (measurable_pi_apply ⟨(j : ℕ) + 1, h⟩).comp
          ((measurable_pi_apply i).comp (measurable_clState_bufPrev.comp hst))
      · exact measurable_const
  let idx0 (i : Fin net.N) : Fin (net.plants i).v := ⟨0, (net.plants i).hv⟩
  let uAt : α → (i : Fin net.N) → Fin (net.plants i).m → ℝ := fun a i ↦ bufAt a i (idx0 i)
  have hu : Measurable uAt := Measurable.of_eval fun i ↦
    (measurable_pi_apply (idx0 i)).comp ((measurable_pi_apply i).comp hbuf)
  let xNextAt : α → (i : Fin net.N) → Fin (net.plants i).n → ℝ := fun a i ↦
    (net.plants i).A *ᵥ (fst a).x i + (net.plants i).B *ᵥ uAt a i + fw a i
  have hxNext : Measurable xNextAt := by
    refine Measurable.of_eval fun i ↦ ?_
    have h1 := measurable_mulVec_apply (net.plants i).A
      ((measurable_pi_apply i).comp (measurable_clState_x.comp hst))
    have h2 := measurable_mulVec_apply (net.plants i).B ((measurable_pi_apply i).comp hu)
    exact (h1.add h2).add ((measurable_pi_apply i).comp hw)
  let xhatNextAt : α → (i : Fin net.N) → Fin (net.plants i).n → ℝ := fun a i ↦
    if betaAt a i then (net.plants i).A *ᵥ (fst a).xs i + (net.plants i).B *ᵥ uAt a i
    else (net.plants i).A *ᵥ (fst a).xhat i + (net.plants i).B *ᵥ uAt a i
  have hxhatNext : Measurable xhatNextAt := by
    refine Measurable.of_eval fun i ↦ Measurable.ite ?_ ?_ ?_
    · exact ((measurable_pi_apply i).comp hbeta) (measurableSet_singleton true)
    · exact (measurable_mulVec_apply (net.plants i).A
        ((measurable_pi_apply i).comp (measurable_clState_xs.comp hst))).add
        (measurable_mulVec_apply (net.plants i).B ((measurable_pi_apply i).comp hu))
    · exact (measurable_mulVec_apply (net.plants i).A
        ((measurable_pi_apply i).comp (measurable_clState_xhat.comp hst))).add
        (measurable_mulVec_apply (net.plants i).B ((measurable_pi_apply i).comp hu))
  let xsNextAt : α → (i : Fin net.N) → Fin (net.plants i).n → ℝ := fun a i ↦
    let P := net.plants i
    let xPred := P.A *ᵥ (fst a).xs i + P.B *ᵥ uAt a i
    let y := P.C *ᵥ xNextAt a i + fv a i
    xPred + P.steadyGain *ᵥ (y - P.C *ᵥ xPred)
  have hxsNext : Measurable xsNextAt := by
    refine Measurable.of_eval fun i ↦ ?_
    have hxPred : Measurable (fun a ↦
        (net.plants i).A *ᵥ (fst a).xs i + (net.plants i).B *ᵥ uAt a i) :=
      (measurable_mulVec_apply (net.plants i).A
        ((measurable_pi_apply i).comp (measurable_clState_xs.comp hst))).add
        (measurable_mulVec_apply (net.plants i).B ((measurable_pi_apply i).comp hu))
    have hy : Measurable (fun a ↦ (net.plants i).C *ᵥ xNextAt a i + fv a i) :=
      (measurable_mulVec_apply (net.plants i).C ((measurable_pi_apply i).comp hxNext)).add
        ((measurable_pi_apply i).comp hv)
    exact hxPred.add (measurable_mulVec_apply (net.plants i).steadyGain
      (hy.sub (measurable_mulVec_apply (net.plants i).C hxPred)))
  let obsNextAt : α → ℕ → ControllerObs net := fun a t ↦
    if t = k then fun i ↦ (betaAt a i, gammaAt a i, if betaAt a i then (fst a).xs i else 0)
    else (fst a).obs t
  have hobsNext : Measurable obsNextAt := by
    refine Measurable.of_eval fun t ↦ ?_
    by_cases htk : t = k
    · simp only [obsNextAt, htk, ↓reduceIte]
      refine Measurable.of_eval fun i ↦ ?_
      refine Measurable.prodMk ((measurable_pi_apply i).comp hbeta)
        (Measurable.prodMk ((measurable_pi_apply i).comp hgamma)
          (Measurable.ite (((measurable_pi_apply i).comp hbeta) (measurableSet_singleton true))
            ((measurable_pi_apply i).comp (measurable_clState_xs.comp hst)) measurable_const))
    · simp only [obsNextAt, htk, ↓reduceIte]
      exact (measurable_pi_apply t).comp (measurable_clState_obs.comp hst)
  exact measurable_clState_mk hxNext hxsNext hxhatNext hbuf hobsNext

theorem measurable_clStateFromPrefix (net : WncsNetwork) (π : CausalPolicy net)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (k : ℕ) :
    Measurable (clStateFromPrefix net π xhat0 buf0 k) := by
  let _ := instMeasurableSpaceClState net
  have hseq : ∀ t ≤ k, Measurable (fun p : (idx : pastShockIndices net k) →
      WncsShockType net idx.1 ↦
      clStateFromSeq net π xhat0 buf0
        (p ⟨Sum.inl (), mem_pastShockIndices_init net k⟩)
        (fun s i ↦ if hs : s < k then
          p ⟨Sum.inr (Sum.inl (i, s)), mem_pastShockIndices_w i hs⟩ else 0)
        (fun s i ↦ if hs : s < k then
          p ⟨Sum.inr (Sum.inr (Sum.inl (i, s))), mem_pastShockIndices_v i hs⟩ else 0)
        (fun s m i ↦ if hs : s < k then
          p ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, i, s)))), mem_pastShockIndices_chS m i hs⟩
          else false)
        (fun s m i ↦ if hs : s < k then
          p ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, i, s)))), mem_pastShockIndices_chC m i hs⟩
          else false)
        t) := by
    intro t htk
    induction t with
    | zero =>
      let initIdx : pastShockIndices net k := ⟨Sum.inl (), mem_pastShockIndices_init net k⟩
      refine measurable_clState_mk ?_ ?_ measurable_const measurable_const measurable_const
      · exact Measurable.of_eval fun i ↦
          measurable_fst.comp ((measurable_pi_apply i).comp (measurable_pi_apply initIdx))
      · exact Measurable.of_eval fun i ↦
          (measurable_fst.comp ((measurable_pi_apply i).comp
            (measurable_pi_apply initIdx))).sub
          (measurable_snd.comp ((measurable_pi_apply i).comp
            (measurable_pi_apply initIdx)))
    | succ t ih =>
      have ht : t < k := htk
      refine measurable_clStep π t (ih (Nat.le_of_succ_le htk)) ?_ ?_ ?_ ?_
      · refine Measurable.of_eval fun m ↦ Measurable.of_eval fun i ↦ ?_
        simp only [ht, ↓reduceDIte]
        let idx : pastShockIndices net k :=
          ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, i, t)))), mem_pastShockIndices_chS m i ht⟩
        exact measurable_pi_apply idx
      · refine Measurable.of_eval fun m ↦ Measurable.of_eval fun i ↦ ?_
        simp only [ht, ↓reduceDIte]
        let idx : pastShockIndices net k :=
          ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, i, t)))), mem_pastShockIndices_chC m i ht⟩
        exact measurable_pi_apply idx
      · refine Measurable.of_eval fun i ↦ ?_
        simp only [ht, ↓reduceDIte]
        let idx : pastShockIndices net k :=
          ⟨Sum.inr (Sum.inl (i, t)), mem_pastShockIndices_w i ht⟩
        exact measurable_pi_apply idx
      · refine Measurable.of_eval fun i ↦ ?_
        simp only [ht, ↓reduceDIte]
        let idx : pastShockIndices net k :=
          ⟨Sum.inr (Sum.inr (Sum.inl (i, t))), mem_pastShockIndices_v i ht⟩
        exact measurable_pi_apply idx
  exact hseq k le_rfl

lemma aemeasurable_clPrefix_measurable {net : WncsNetwork} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (k : ℕ) :
    (∀ i, AEMeasurable (clPlant π R xhat0 buf0 i k) P) ∧
    (∀ i, AEMeasurable (clSensorEst π R xhat0 buf0 i k) P) ∧
    (∀ i, AEMeasurable (clRemoteEst π R xhat0 buf0 i k) P) ∧
    (∀ i, AEMeasurable (clControl π R xhat0 buf0 i k) P) := by
  let _ := instMeasurableSpaceClState net
  have hst : ∀ m : ℕ, AEMeasurable (clState π R xhat0 buf0 · m) P := fun m ↦ by
    simp_rw [clState_eq_clStateFromPrefix]
    exact (measurable_clStateFromPrefix net π xhat0 buf0 m).comp_aemeasurable
      (AEMeasurable.of_eval fun idx ↦ aemeasurable_shockFun R idx.1)
  refine ⟨fun i ↦ ((measurable_pi_apply i).comp measurable_clState_x).comp_aemeasurable (hst k),
    fun i ↦ ((measurable_pi_apply i).comp measurable_clState_xs).comp_aemeasurable (hst k),
    fun i ↦ ((measurable_pi_apply i).comp measurable_clState_xhat).comp_aemeasurable (hst k),
    fun i ↦ ?_⟩
  exact ((measurable_pi_apply ⟨0, (net.plants i).hv⟩).comp
    ((measurable_pi_apply i).comp measurable_clState_bufPrev)).comp_aemeasurable (hst (k + 1))

lemma aemeasurable_clAction {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (k : ℕ) :
    let _ : MeasurableSpace (SchedAction net.N net.M) := ⊤
    AEMeasurable (clAction π R xhat0 buf0 k) P := by
  let _ : MeasurableSpace (SchedAction net.N net.M) := ⊤
  let _ : MeasurableSingletonClass (SchedAction net.N net.M) := ⟨fun _ ↦ trivial⟩
  let _ := instMeasurableSpaceClState net
  have hst : AEMeasurable (clState π R xhat0 buf0 · k) P := by
    simp_rw [clState_eq_clStateFromPrefix]
    exact (measurable_clStateFromPrefix net π xhat0 buf0 k).comp_aemeasurable
      (AEMeasurable.of_eval fun idx ↦ aemeasurable_shockFun R idx.1)
  have hchoose : Measurable (fun st : ClState net ↦ π.choose k fun t : Fin k ↦ st.obs t) := by
    refine measurable_to_countable fun st ↦ ?_
    exact (π.measurable_choose k (π.choose k fun t : Fin k ↦ st.obs t)).preimage
      (Measurable.of_eval fun t ↦ (measurable_pi_apply (t : ℕ)).comp measurable_clState_obs)
  exact hchoose.comp_aemeasurable hst

end ShockFactorization

section ClosedLoopMoments

private lemma memLp_ite_bound {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {b : Ω → Bool} {f g : Ω → E}
    (hfg : AEStronglyMeasurable (fun ω ↦ if b ω then f ω else g ω) P)
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    MemLp (fun ω ↦ if b ω then f ω else g ω) 2 P := by
  refine (hf.norm.add hg.norm).mono' hfg (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases hb : b ω = true
  · simp only [hb, ↓reduceIte]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact le_add_of_nonneg_left (norm_nonneg _)

private lemma memLp_x0_of_hasBoundedInitEnergy {net : WncsNetwork} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (R : WncsRealization net Ω P)
    (hInit : HasBoundedInitEnergy R) (i : Fin net.N) (j : Fin (net.plants i).n) :
    MemLp (fun ω ↦ R.x0 i ω j) 2 P := by
  have hint := (hasBoundedInitEnergy_iff_integrable_dotProduct R).mp hInit i
  have hm : AEStronglyMeasurable (fun ω ↦ R.x0 i ω j) P :=
    ((continuous_apply j).measurable.comp (R.hx0_meas i)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr ?_
  refine hint.mono' (hm.pow 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  simp only [dotProduct]
  exact Finset.single_le_sum (fun j' _ ↦ mul_self_nonneg (R.x0 i ω j')) (Finset.mem_univ j)

/-- Coordinatewise $L^2(P)$ moments for `clPlant`, `clSensorEst`, `clRemoteEst`, `clBuf`, and
`clControl` at every slot `k` under Assumption 1 (`HasBoundedInitEnergy R`). -/
theorem memLp_closedLoop_all {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (hInit : HasBoundedInitEnergy R)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (k : ℕ) (i : Fin net.N) :
    (∀ j, MemLp (fun ω ↦ clPlant π R xhat0 buf0 i k ω j) 2 P) ∧
    (∀ j, MemLp (fun ω ↦ clSensorEst π R xhat0 buf0 i k ω j) 2 P) ∧
    (∀ j, MemLp (fun ω ↦ clRemoteEst π R xhat0 buf0 i k ω j) 2 P) ∧
    (∀ r j, MemLp (fun ω ↦ clBuf π R xhat0 buf0 i k ω r j) 2 P) ∧
    (∀ j, MemLp (fun ω ↦ clControl π R xhat0 buf0 i k ω j) 2 P) := by
  have := R.hProb
  induction k with
  | zero =>
    have hx0 : ∀ j, MemLp (fun ω ↦ clPlant π R xhat0 buf0 i 0 ω j) 2 P :=
      fun j ↦ memLp_x0_of_hasBoundedInitEnergy R hInit i j
    have hxs0 : ∀ j, MemLp (fun ω ↦ clSensorEst π R xhat0 buf0 i 0 ω j) 2 P := fun j ↦ by
      rw [show (fun ω ↦ clSensorEst π R xhat0 buf0 i 0 ω j) =
          (fun ω ↦ clPlant π R xhat0 buf0 i 0 ω j) - fun ω ↦ R.es0 i ω j from
        funext fun ω ↦ by simp [clSensorEst, clPlant, Pi.sub_apply]]
      exact (hx0 j).sub (R.hes0_L2 i j)
    have hxhat0 : ∀ j, MemLp (fun ω ↦ clRemoteEst π R xhat0 buf0 i 0 ω j) 2 P := fun j ↦ by
      simpa [clRemoteEst] using memLp_const (xhat0 i j)
    have hbuf0 : ∀ r j, MemLp (fun ω ↦ clBuf π R xhat0 buf0 i 0 ω r j) 2 P := fun r j ↦ by
      have hm : AEStronglyMeasurable (fun ω ↦ clBuf π R xhat0 buf0 i 0 ω r j) P := by
        let _ := instMeasurableSpaceClState net
        have hst : AEMeasurable (clState π R xhat0 buf0 · 1) P := by
          simp_rw [clState_eq_clStateFromPrefix]
          exact (measurable_clStateFromPrefix net π xhat0 buf0 1).comp_aemeasurable
            (AEMeasurable.of_eval fun idx ↦ aemeasurable_shockFun R idx.1)
        exact (((measurable_pi_apply j).comp ((measurable_pi_apply r).comp
          ((measurable_pi_apply i).comp measurable_clState_bufPrev))).comp_aemeasurable
            hst).aestronglyMeasurable
      have hite : (fun ω ↦ clBuf π R xhat0 buf0 i 0 ω r j) = fun ω ↦
          if clGamma π R xhat0 buf0 i 0 ω then
            predictiveCmd (net.plants i) (xhat0 i) r j
          else shiftBuffer (net.plants i) (buf0 i) r j := by
        ext ω
        rw [clBuf_eq_controlBuffer, controlBuffer_zero]
        by_cases hγ : clGamma π R xhat0 buf0 i 0 ω = true <;>
          simp [hγ, clRemoteEst, clState_zero]
      rw [hite] at hm ⊢
      exact memLp_ite_bound hm (memLp_const _) (memLp_const _)
    exact ⟨hx0, hxs0, hxhat0, hbuf0, fun j ↦ hbuf0 ⟨0, (net.plants i).hv⟩ j⟩
  | succ k ih =>
    obtain ⟨hxk, hxsk, hxhatk, hbufk, huk⟩ := ih
    have hm := aemeasurable_clPrefix_measurable π R xhat0 buf0 (k + 1)
    have hxNext : ∀ j, MemLp (fun ω ↦ clPlant π R xhat0 buf0 i (k + 1) ω j) 2 P := fun j ↦ by
      have h1 : ∀ ω, clPlant π R xhat0 buf0 i (k + 1) ω j =
          ((net.plants i).A *ᵥ clPlant π R xhat0 buf0 i k ω) j +
            ((net.plants i).B *ᵥ clControl π R xhat0 buf0 i k ω) j + R.w i k ω j := fun ω ↦ by
        simp [clPlant, clState_succ, clStep, clControl, clBuf]
      simp_rw [h1]
      exact ((memLp_mulVec (net.plants i).A hxk j).add
        (memLp_mulVec (net.plants i).B huk j)).add (R.memLp_w i k j)
    have hxhatNext : ∀ j, MemLp (fun ω ↦ clRemoteEst π R xhat0 buf0 i (k + 1) ω j) 2 P :=
      fun j ↦ by
        have h1 : (fun ω ↦ clRemoteEst π R xhat0 buf0 i (k + 1) ω j) = fun ω ↦
            if clBeta π R xhat0 buf0 i k ω then
              ((net.plants i).A *ᵥ clSensorEst π R xhat0 buf0 i k ω +
                (net.plants i).B *ᵥ clControl π R xhat0 buf0 i k ω) j
            else
              ((net.plants i).A *ᵥ clRemoteEst π R xhat0 buf0 i k ω +
                (net.plants i).B *ᵥ clControl π R xhat0 buf0 i k ω) j := by
          ext ω
          rw [clRemoteEst_eq_remoteEstimate, remoteEstimate_succ,
            ← clSensorEst_eq_sensorEstimate, ← clRemoteEst_eq_remoteEstimate]
          by_cases hβ : clBeta π R xhat0 buf0 i k ω = true <;> simp [hβ]
        have hae : AEStronglyMeasurable
            (fun ω ↦ clRemoteEst π R xhat0 buf0 i (k + 1) ω j) P :=
          ((measurable_pi_apply j).comp_aemeasurable (hm.2.2.1 i)).aestronglyMeasurable
        rw [h1] at hae ⊢
        exact memLp_ite_bound hae
          ((memLp_mulVec (net.plants i).A hxsk j).add (memLp_mulVec (net.plants i).B huk j))
          ((memLp_mulVec (net.plants i).A hxhatk j).add (memLp_mulVec (net.plants i).B huk j))
    have hxsNext : ∀ j, MemLp (fun ω ↦ clSensorEst π R xhat0 buf0 i (k + 1) ω j) 2 P :=
      fun j ↦ by
        have h1 : ∀ ω, clSensorEst π R xhat0 buf0 i (k + 1) ω j =
            ((net.plants i).A *ᵥ clSensorEst π R xhat0 buf0 i k ω +
              (net.plants i).B *ᵥ clControl π R xhat0 buf0 i k ω) j +
              ((net.plants i).steadyGain *ᵥ
                (((net.plants i).C *ᵥ clPlant π R xhat0 buf0 i (k + 1) ω + R.v i (k + 1) ω) -
                  (net.plants i).C *ᵥ
                    ((net.plants i).A *ᵥ clSensorEst π R xhat0 buf0 i k ω +
                      (net.plants i).B *ᵥ clControl π R xhat0 buf0 i k ω))) j :=
          fun ω ↦ by
            simp [clSensorEst, clPlant, clState_succ, clStep, clControl, clBuf]
        simp_rw [h1]
        have hxPred : ∀ r, MemLp (fun ω ↦
            ((net.plants i).A *ᵥ clSensorEst π R xhat0 buf0 i k ω +
              (net.plants i).B *ᵥ clControl π R xhat0 buf0 i k ω) r) 2 P :=
          fun r ↦ (memLp_mulVec (net.plants i).A hxsk r).add (memLp_mulVec (net.plants i).B huk r)
        have hy : ∀ r, MemLp (fun ω ↦
            ((net.plants i).C *ᵥ clPlant π R xhat0 buf0 i (k + 1) ω + R.v i (k + 1) ω) r) 2 P :=
          fun r ↦ (memLp_mulVec (net.plants i).C hxNext r).add (R.memLp_v i (k + 1) r)
        have hinnov : ∀ r, MemLp (fun ω ↦
            (((net.plants i).C *ᵥ clPlant π R xhat0 buf0 i (k + 1) ω + R.v i (k + 1) ω) -
              (net.plants i).C *ᵥ
                ((net.plants i).A *ᵥ clSensorEst π R xhat0 buf0 i k ω +
                  (net.plants i).B *ᵥ clControl π R xhat0 buf0 i k ω)) r) 2 P :=
          fun r ↦ (hy r).sub (memLp_mulVec (net.plants i).C hxPred r)
        exact (hxPred j).add (memLp_mulVec (net.plants i).steadyGain hinnov j)
    have hbufNext : ∀ r j, MemLp (fun ω ↦ clBuf π R xhat0 buf0 i (k + 1) ω r j) 2 P :=
      fun r j ↦ by
        have hae : AEStronglyMeasurable (fun ω ↦ clBuf π R xhat0 buf0 i (k + 1) ω r j) P := by
          let _ := instMeasurableSpaceClState net
          have hst : AEMeasurable (clState π R xhat0 buf0 · (k + 2)) P := by
            simp_rw [clState_eq_clStateFromPrefix]
            exact (measurable_clStateFromPrefix net π xhat0 buf0 (k + 2)).comp_aemeasurable
              (AEMeasurable.of_eval fun idx ↦ aemeasurable_shockFun R idx.1)
          exact (((measurable_pi_apply j).comp ((measurable_pi_apply r).comp
            ((measurable_pi_apply i).comp measurable_clState_bufPrev))).comp_aemeasurable
              hst).aestronglyMeasurable
        have hite : (fun ω ↦ clBuf π R xhat0 buf0 i (k + 1) ω r j) = fun ω ↦
            if clGamma π R xhat0 buf0 i (k + 1) ω then
              predictiveCmd (net.plants i) (clRemoteEst π R xhat0 buf0 i (k + 1) ω) r j
            else shiftBuffer (net.plants i) (clBuf π R xhat0 buf0 i k ω) r j := by
          ext ω
          rw [clBuf_eq_controlBuffer, controlBuffer_succ, ← clBuf_eq_controlBuffer]
          by_cases hγ : clGamma π R xhat0 buf0 i (k + 1) ω = true <;> simp [hγ]
        rw [hite] at hae ⊢
        refine memLp_ite_bound hae ?_ ?_
        · simpa [predictiveCmd_apply] using memLp_mulVec
            ((net.plants i).Ktilde * (net.plants i).phi ^ (r : ℕ)) hxhatNext j
        · simp only [shiftBuffer_apply]
          split_ifs with hr
          · exact hbufk ⟨(r : ℕ) + 1, hr⟩ j
          · exact memLp_const 0
    exact ⟨hxNext, hxsNext, hxhatNext, hbufNext, fun j ↦ hbufNext ⟨0, (net.plants i).hv⟩ j⟩

lemma memLp_clPlant {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (π : CausalPolicy net) (R : WncsRealization net Ω P) (hInit : HasBoundedInitEnergy R)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (k : ℕ) (j : Fin (net.plants i).n) :
    MemLp (fun ω ↦ clPlant π R xhat0 buf0 i k ω j) 2 P :=
  (memLp_closedLoop_all π R hInit xhat0 buf0 k i).1 j

lemma integrable_clPlant_dotProduct {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (hInit : HasBoundedInitEnergy R)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (k : ℕ) :
    Integrable (fun ω ↦ clPlant π R xhat0 buf0 i k ω ⬝ᵥ clPlant π R xhat0 buf0 i k ω) P := by
  simp only [dotProduct]
  exact integrable_finsetSum Finset.univ fun j _ ↦
    (memLp_clPlant π R hInit xhat0 buf0 i k j).integrable_mul
      (memLp_clPlant π R hInit xhat0 buf0 i k j)

end ClosedLoopMoments

end Papers.arxiv_2109_12562
