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

public import Papers.arxiv_2109_12562.ClosedLoop
public import Papers.arxiv_2109_12562.StabilityDefs

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Probability.Independence.Integration

/-!
# Stabilizability Sufficiency (Theorem 1(a))

Formalizes the sufficient stabilizability theorem (Section III, Theorem 1(a), Eq. (13)) of
`arXiv:2109.12562v5` under standard Lean axioms:

1. **Persistent multi-frequency round-robin scheduler**: `PersistentStage`,
   `PersistentFreqState`, `PersistentState`, `persistentPolicy`, allocating each frequency `m`
   cyclically over the unstable plants `F m` through uplink, downlink, and `v_i - 1` wait slots.
2. **Stationary Kalman error moments & open-loop stability**: `vecMean_clSensorErr`,
   `vecCov_clSensorErr`, and uniform second-moment boundedness for Schur-stable open-loop plants.
3. **General-$v_i$ cycle reset identity**: `plantState_add_of_no_downlink`,
   `remoteError_of_uplink`, and `plantState_reset_of_downlink`.
4. **Geometric cycle tail bound & Theorem 1(a)**: `isMeanSquareStable_persistentPolicy`,
   `stabilizability_sufficient`, and `stabilizability_sufficient_exists`.

## Main declarations

- `Papers.«arxiv-2109.12562».PersistentStage`,
  `Papers.«arxiv-2109.12562».PersistentFreqState`,
  `Papers.«arxiv-2109.12562».PersistentState`,
  `Papers.«arxiv-2109.12562».persistentPolicy`.
- `Papers.«arxiv-2109.12562».vecMean_clSensorErr`,
  `Papers.«arxiv-2109.12562».vecCov_clSensorErr`.
- `Papers.«arxiv-2109.12562».plantState_add_of_no_downlink`,
  `Papers.«arxiv-2109.12562».remoteError_of_uplink`,
  `Papers.«arxiv-2109.12562».plantState_reset_of_downlink`.
- `Papers.«arxiv-2109.12562».isMeanSquareStable_persistentPolicy`,
  `Papers.«arxiv-2109.12562».stabilizability_sufficient`,
  `Papers.«arxiv-2109.12562».stabilizability_sufficient_exists`.

## Source correspondence

- `Manuscript.tex` (`arXiv:2109.12562v5`):
  - Section III (Theorem 1(a), Eq. (13), lines 392–415): `persistentPolicy`,
    `stabilizability_sufficient`, `stabilizability_sufficient_exists`.
  - Self-contained proof of Theorem 1(a) for arbitrary $v_i \ge 1$ (deferred to [28] in
    `Manuscript.tex:414`): `vecMean_clSensorErr`, `vecCov_clSensorErr`, cycle reset identities,
    and geometric tail bound yielding `IsMeanSquareStable`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MatrixOrder Topology

namespace Papers.arxiv_2109_12562

/-! ### Section 1: Persistent multi-frequency round-robin scheduler -/

/-- Ordered list of plants assigned to frequency `m` by a subset assignment `F`. -/
def plantList (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N)) (m : Fin net.M) :
    List (Fin net.N) :=
  (List.finRange net.N).filter fun i ↦ decide (i ∈ F m)

/-- Definitional unfolding of `plantList`. -/
lemma plantList_def (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N)) (m : Fin net.M) :
    plantList net F m = (List.finRange net.N).filter fun i ↦ decide (i ∈ F m) := by rfl

@[simp, grind =]
lemma mem_plantList_iff (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (m : Fin net.M) (i : Fin net.N) :
    i ∈ plantList net F m ↔ i ∈ F m := by
  rw [plantList_def net]
  simp

lemma nodup_plantList (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N)) (m : Fin net.M) :
    (plantList net F m).Nodup := by
  rw [plantList_def]
  exact (List.nodup_finRange net.N).filter _

/-- Maximum actuator prediction horizon $v_i$ across all plants in a `WncsNetwork`. -/
def maxWait (net : WncsNetwork) : ℕ :=
  Finset.univ.sup fun i : Fin net.N ↦ (net.plants i).v

/-- Definitional unfolding of `maxWait`. -/
lemma maxWait_def (net : WncsNetwork) :
    maxWait net = Finset.univ.sup fun i : Fin net.N ↦ (net.plants i).v := by rfl

lemma le_maxWait (net : WncsNetwork) (i : Fin net.N) : (net.plants i).v ≤ maxWait net := by
  rw [maxWait_def]
  exact Finset.le_sup (f := fun j : Fin net.N ↦ (net.plants j).v) (Finset.mem_univ i)

lemma one_le_maxWait (net : WncsNetwork) : 1 ≤ maxWait net :=
  le_trans (net.plants ⟨0, net.hN⟩).hv (le_maxWait net ⟨0, net.hN⟩)

/-- Per-frequency transmission stage in the persistent round-robin policy. -/
inductive PersistentStage (maxV : ℕ) : Type
  | uplink : PersistentStage maxV
  | downlink : PersistentStage maxV
  | wait : Fin maxV → PersistentStage maxV
  deriving DecidableEq

instance (maxV : ℕ) : Fintype (PersistentStage maxV) :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ Fin maxV)
    { toFun := fun s ↦ match s with
        | Sum.inl () => PersistentStage.uplink
        | Sum.inr (Sum.inl ()) => PersistentStage.downlink
        | Sum.inr (Sum.inr r) => PersistentStage.wait r
      invFun := fun s ↦ match s with
        | PersistentStage.uplink => Sum.inl ()
        | PersistentStage.downlink => Sum.inr (Sum.inl ())
        | PersistentStage.wait r => Sum.inr (Sum.inr r)
      left_inv := fun s ↦ by rcases s with ⟨⟩ | ⟨⟩ | _ <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }

/-- Per-frequency finite state `(idx, stage)` tracking the active plant index and stage. -/
structure PersistentFreqState (len maxV : ℕ) : Type where
  /-- Index of the currently scheduled plant inside `plantList net F m`. -/
  idx : Fin len
  /-- Current persistent transmission or waiting stage. -/
  stage : PersistentStage maxV
  deriving DecidableEq

instance (len maxV : ℕ) : Fintype (PersistentFreqState len maxV) :=
  Fintype.ofEquiv (Fin len × PersistentStage maxV)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun s ↦ (s.idx, s.stage)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Global state space of the persistent multi-frequency round-robin scheduler. -/
abbrev PersistentState (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N)) : Type :=
  (m : Fin net.M) → Option (PersistentFreqState (plantList net F m).length (maxWait net))

/-- Cyclic successor index on a nonempty `Fin len` list. -/
def nextPlantIdx {len : ℕ} (idx : Fin len) : Fin len :=
  ⟨(idx.1 + 1) % len, Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)⟩

@[simp]
lemma nextPlantIdx_val {len : ℕ} (idx : Fin len) :
    (nextPlantIdx idx).1 = (idx.1 + 1) % len := by
  unfold nextPlantIdx; rfl

/-- Single-slot state transition for one frequency channel of the persistent round-robin policy. -/
def freqStep (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N)) (m : Fin net.M)
    (st : PersistentFreqState (plantList net F m).length (maxWait net))
    (beta gamma : Fin net.N → Bool) :
    PersistentFreqState (plantList net F m).length (maxWait net) :=
  let j := (plantList net F m)[st.idx]
  match st.stage with
  | .uplink =>
    if beta j then ⟨st.idx, .downlink⟩ else ⟨st.idx, .uplink⟩
  | .downlink =>
    if gamma j then
      if hv : 2 ≤ (net.plants j).v then
        ⟨st.idx, .wait ⟨(net.plants j).v - 2, by
          have := le_maxWait net j; omega⟩⟩
      else ⟨nextPlantIdx st.idx, .uplink⟩
    else ⟨st.idx, .downlink⟩
  | .wait rem =>
    if _ : rem.1 = 0 then ⟨nextPlantIdx st.idx, .uplink⟩
    else ⟨st.idx, .wait ⟨rem.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) rem.isLt⟩⟩

/-- Scheduling action emitted by the persistent round-robin policy in state `s`. -/
def persistentAct (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (hF : IsUnstablePartition net F) (s : PersistentState net F) : SchedAction net.N net.M where
  alloc m := match s m with
    | none => 0
    | some st => match st.stage with
      | .uplink => ((plantList net F m)[st.idx] : ℤ) + 1
      | .downlink => -(((plantList net F m)[st.idx] : ℤ) + 1)
      | .wait _ => 0
  bounds m := by
    cases hsm : s m with
    | none => simp
    | some st =>
      have hj := ((plantList net F m)[st.idx]).isLt
      cases hst : st.stage <;> simp [hst] <;> omega
  injOn m₁ m₂ hne h0 heq := by
    cases hm₁ : s m₁ with
    | none => simp [hm₁] at h0
    | some st₁ =>
      cases hm₂ : s m₂ with
      | none =>
        rw [hm₁, hm₂] at heq
        cases hst₁ : st₁.stage <;> simp_all
      | some st₂ =>
        rw [hm₁] at h0; rw [hm₁, hm₂] at heq
        have hj₁ := (mem_plantList_iff net F m₁ _).mp (List.getElem_mem st₁.idx.isLt)
        have hj₂ := (mem_plantList_iff net F m₂ _).mp (List.getElem_mem st₂.idx.isLt)
        have hjeq : (plantList net F m₁)[st₁.idx] = (plantList net F m₂)[st₂.idx] := by
          cases hst₁ : st₁.stage <;> cases hst₂ : st₂.stage <;>
            simp only [hst₁, hst₂] at h0 heq <;> exact Fin.ext (by omega)
        exact Finset.disjoint_left.mp (((isUnstablePartition_iff net F).mp hF).1 m₁ m₂ hne)
          hj₁ (hjeq ▸ hj₂)

/-- Initial state of the persistent round-robin policy. -/
def persistentInit (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N)) :
    PersistentState net F :=
  fun m ↦ if h : 0 < (plantList net F m).length then some ⟨⟨0, h⟩, .uplink⟩ else none

/-- State transition of the persistent round-robin policy driven by slot ACKs `(beta, gamma)`. -/
def persistentStep (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (s : PersistentState net F) (beta gamma : Fin net.N → Bool) : PersistentState net F :=
  fun m ↦ (s m).map fun st ↦ freqStep net F m st beta gamma

/-- Persistent multi-frequency round-robin stationary deterministic scheduling policy
(`Manuscript.tex:411–413`). -/
def persistentPolicy (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (hF : IsUnstablePartition net F) : StationaryDetPolicy net (PersistentState net F) where
  init := persistentInit net F
  act := persistentAct net F hF
  step := persistentStep net F

/-- Definitional unfolding of `persistentPolicy`. -/
lemma persistentPolicy_def (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (hF : IsUnstablePartition net F) :
    persistentPolicy net F hF =
      ⟨persistentInit net F, persistentAct net F hF, persistentStep net F⟩ := by rfl

@[simp] lemma persistentPolicy_init (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (hF : IsUnstablePartition net F) :
    (persistentPolicy net F hF).init = persistentInit net F := by rfl

@[simp] lemma persistentPolicy_act (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (hF : IsUnstablePartition net F) :
    (persistentPolicy net F hF).act = persistentAct net F hF := by rfl

@[simp] lemma persistentPolicy_step (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (hF : IsUnstablePartition net F) :
    (persistentPolicy net F hF).step = persistentStep net F := by rfl

lemma persistentAct_link_iff (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (hF : IsUnstablePartition net F) (s : PersistentState net F) (i : Fin net.N) (m : Fin net.M) :
    ((persistentAct net F hF s).uplinkFreq i = some m ↔
      ∃ st, s m = some st ∧ (plantList net F m)[st.idx] = i ∧ st.stage = .uplink) ∧
    ((persistentAct net F hF s).downlinkFreq i = some m ↔
      ∃ st, s m = some st ∧ (plantList net F m)[st.idx] = i ∧ st.stage = .downlink) := by
  rw [SchedAction.uplinkFreq_eq_some_iff, SchedAction.isUplink_iff,
    SchedAction.downlinkFreq_eq_some_iff, SchedAction.isDownlink_iff]
  cases hsm : s m with
  | none =>
    refine ⟨⟨fun h ↦ ?_, fun ⟨_, hst, _⟩ ↦ ?_⟩, ⟨fun h ↦ ?_, fun ⟨_, hst, _⟩ ↦ ?_⟩⟩
    · simp only [persistentAct, hsm] at h; omega
    · simp at hst
    · simp only [persistentAct, hsm] at h; omega
    · simp at hst
  | some st =>
    have hlt := ((plantList net F m)[st.idx]).isLt
    cases hst : st.stage with
    | uplink =>
      refine ⟨?_, ?_⟩
      · simp only [persistentAct, hsm, hst]
        exact ⟨fun h ↦ ⟨st, rfl, Fin.ext (by omega), hst⟩,
          fun ⟨_, hst', hi, _⟩ ↦ by cases Option.some.inj hst'; rw [hi]⟩
      · simp only [persistentAct, hsm, hst]
        exact ⟨fun h ↦ by omega, fun ⟨_, hst', _, hc⟩ ↦ by
          cases Option.some.inj hst'; rw [hst] at hc; cases hc⟩
    | downlink =>
      refine ⟨?_, ?_⟩
      · simp only [persistentAct, hsm, hst]
        exact ⟨fun h ↦ by omega, fun ⟨_, hst', _, hc⟩ ↦ by
          cases Option.some.inj hst'; rw [hst] at hc; cases hc⟩
      · simp only [persistentAct, hsm, hst]
        exact ⟨fun h ↦ ⟨st, rfl, Fin.ext (by omega), hst⟩,
          fun ⟨_, hst', hi, _⟩ ↦ by cases Option.some.inj hst'; rw [hi]⟩
    | wait r =>
      refine ⟨?_, ?_⟩ <;> simp only [persistentAct, hsm, hst] <;>
        exact ⟨fun h ↦ by omega, fun ⟨_, hst', _, hc⟩ ↦ by
          cases Option.some.inj hst'; rw [hst] at hc; cases hc⟩

/-- Trajectory of a single frequency channel's persistent round-robin scheduler state. -/
def freqRunFrom (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (m : Fin net.M) (st₀ : PersistentFreqState (plantList net F m).length (maxWait net))
    (b c : ℕ → Fin net.N → Bool) : ℕ →
    PersistentFreqState (plantList net F m).length (maxWait net)
  | 0 => st₀
  | t + 1 => freqStep net F m (freqRunFrom net F m st₀ b c t) (b t) (c t)

lemma freqStep_def (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N)) (m : Fin net.M)
    (st : PersistentFreqState (plantList net F m).length (maxWait net))
    (beta gamma : Fin net.N → Bool) :
    freqStep net F m st beta gamma =
      let j := (plantList net F m)[st.idx]
      match st.stage with
      | .uplink => if beta j then ⟨st.idx, .downlink⟩ else ⟨st.idx, .uplink⟩
      | .downlink => if gamma j then
          if hv : 2 ≤ (net.plants j).v then
            ⟨st.idx, .wait ⟨(net.plants j).v - 2, by have := le_maxWait net j; omega⟩⟩
          else ⟨nextPlantIdx st.idx, .uplink⟩
        else ⟨st.idx, .downlink⟩
      | .wait rem => if _ : rem.1 = 0 then ⟨nextPlantIdx st.idx, .uplink⟩
        else ⟨st.idx, .wait ⟨rem.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) rem.isLt⟩⟩ := by
  unfold freqStep; rfl

@[simp]
lemma freqRunFrom_zero (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (m : Fin net.M) (st₀ : PersistentFreqState (plantList net F m).length (maxWait net))
    (b c : ℕ → Fin net.N → Bool) :
    freqRunFrom net F m st₀ b c 0 = st₀ := by rfl

@[simp]
lemma freqRunFrom_succ (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (m : Fin net.M) (st₀ : PersistentFreqState (plantList net F m).length (maxWait net))
    (b c : ℕ → Fin net.N → Bool) (t : ℕ) :
    freqRunFrom net F m st₀ b c (t + 1) =
      freqStep net F m (freqRunFrom net F m st₀ b c t) (b t) (c t) := by rfl

lemma freqStep_eq_of_eq_on (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (m : Fin net.M) (st : PersistentFreqState (plantList net F m).length (maxWait net))
    {β₁ γ₁ β₂ γ₂ : Fin net.N → Bool}
    (hβ : st.stage = .uplink → β₁ (plantList net F m)[st.idx] = β₂ (plantList net F m)[st.idx])
    (hγ : st.stage = .downlink → γ₁ (plantList net F m)[st.idx] = γ₂ (plantList net F m)[st.idx]) :
    freqStep net F m st β₁ γ₁ = freqStep net F m st β₂ γ₂ := by
  rw [freqStep_def net F m st β₁ γ₁, freqStep_def net F m st β₂ γ₂]
  cases hst : st.stage with
  | uplink => dsimp only; rw [hβ hst]
  | downlink => dsimp only; rw [hγ hst]
  | wait _ => rfl

lemma cl_persistent_runState_eq (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (hF : IsUnstablePartition net F) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (ω : Ω) (k : ℕ) (m : Fin net.M) :
    ((persistentPolicy net F hF).runState (fun t i ↦
      (clBeta (persistentPolicy net F hF).toCausalPolicy R xhat0 buf0 i t ω,
        clGamma (persistentPolicy net F hF).toCausalPolicy R xhat0 buf0 i t ω)) k m) =
      if h : 0 < (plantList net F m).length then
        some (freqRunFrom net F m ⟨⟨0, h⟩, .uplink⟩
          (fun t j ↦ R.chS m j t ω) (fun t j ↦ R.chC m j t ω) k)
      else none := by
  induction k with
  | zero => simp [persistentInit, freqRunFrom]
  | succ k ih =>
    rw [StationaryDetPolicy.runState_succ, persistentPolicy_step, persistentStep, ih]
    by_cases hlen : 0 < (plantList net F m).length
    · simp only [hlen, ↓reduceDIte, Option.map_some, Option.some.injEq, freqRunFrom]
      refine freqStep_eq_of_eq_on net F m _ (fun hup ↦ ?_) (fun hdn ↦ ?_)
      · rw [clBeta_def, clAction_stationary R xhat0 buf0 (persistentPolicy net F hF) k ω,
          persistentPolicy_act, (persistentAct_link_iff net F hF _ _ m).1.mpr
            ⟨_, by rw [ih]; simp [hlen], rfl, hup⟩]
      · rw [clGamma_def, clAction_stationary R xhat0 buf0 (persistentPolicy net F hF) k ω,
          persistentPolicy_act, (persistentAct_link_iff net F hF _ _ m).2.mpr
            ⟨_, by rw [ih]; simp [hlen], rfl, hdn⟩]
    · simp [hlen]

lemma clBeta_persistent_iff_mem (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (hF : IsUnstablePartition net F) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    {m : Fin net.M} {i : Fin net.N} (hi : i ∈ F m) (k : ℕ) (ω : Ω) :
    clBeta (persistentPolicy net F hF).toCausalPolicy R xhat0 buf0 i k ω = true ↔
      ∃ (hlen : 0 < (plantList net F m).length),
        let st := freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩
          (fun t j ↦ R.chS m j t ω) (fun t j ↦ R.chC m j t ω) k
        (plantList net F m)[st.idx] = i ∧ st.stage = .uplink ∧ R.chS m i k ω = true := by
  have hlen : 0 < (plantList net F m).length :=
    List.length_pos_of_mem ((mem_plantList_iff net F m i).mpr hi)
  rw [clBeta_def, clAction_stationary R xhat0 buf0 (persistentPolicy net F hF) k ω,
    persistentPolicy_act]
  cases hup : (persistentAct net F hF _).uplinkFreq i with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_exists]
    rintro _ ⟨hidx, hst, _⟩
    have hrun := cl_persistent_runState_eq net F hF R xhat0 buf0 ω k m
    simp only [hlen, ↓reduceDIte] at hrun
    have := (persistentAct_link_iff net F hF _ i m).1.mpr ⟨_, hrun, hidx, hst⟩
    simp_all
  | some m' =>
    obtain ⟨st', hrun', hj', hst'⟩ := (persistentAct_link_iff net F hF _ i m').1.mp hup
    have hm_eq : m' = m := by
      by_contra hne
      exact Finset.disjoint_left.mp (((isUnstablePartition_iff net F).mp hF).1 m' m hne)
        (hj' ▸ (mem_plantList_iff net F m' _).mp (List.getElem_mem _)) hi
    subst hm_eq
    rw [cl_persistent_runState_eq] at hrun'
    simp only [hlen, ↓reduceDIte, Option.some.injEq] at hrun'
    subst hrun'; exact ⟨fun h ↦ ⟨hlen, hj', hst', h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩

lemma clGamma_persistent_iff_mem (net : WncsNetwork) (F : Fin net.M → Finset (Fin net.N))
    (hF : IsUnstablePartition net F) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    {m : Fin net.M} {i : Fin net.N} (hi : i ∈ F m) (k : ℕ) (ω : Ω) :
    clGamma (persistentPolicy net F hF).toCausalPolicy R xhat0 buf0 i k ω = true ↔
      ∃ (hlen : 0 < (plantList net F m).length),
        let st := freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩
          (fun t j ↦ R.chS m j t ω) (fun t j ↦ R.chC m j t ω) k
        (plantList net F m)[st.idx] = i ∧ st.stage = .downlink ∧ R.chC m i k ω = true := by
  have hlen : 0 < (plantList net F m).length :=
    List.length_pos_of_mem ((mem_plantList_iff net F m i).mpr hi)
  rw [clGamma_def, clAction_stationary R xhat0 buf0 (persistentPolicy net F hF) k ω,
    persistentPolicy_act]
  cases hdn : (persistentAct net F hF _).downlinkFreq i with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_exists]
    rintro _ ⟨hidx, hst, _⟩
    have hrun := cl_persistent_runState_eq net F hF R xhat0 buf0 ω k m
    simp only [hlen, ↓reduceDIte] at hrun
    have := (persistentAct_link_iff net F hF _ i m).2.mpr ⟨_, hrun, hidx, hst⟩
    simp_all
  | some m' =>
    obtain ⟨st', hrun', hj', hst'⟩ := (persistentAct_link_iff net F hF _ i m').2.mp hdn
    have hm_eq : m' = m := by
      by_contra hne
      exact Finset.disjoint_left.mp (((isUnstablePartition_iff net F).mp hF).1 m' m hne)
        (hj' ▸ (mem_plantList_iff net F m' _).mp (List.getElem_mem _)) hi
    subst hm_eq
    rw [cl_persistent_runState_eq] at hrun'
    simp only [hlen, ↓reduceDIte, Option.some.injEq] at hrun'
    subst hrun'; exact ⟨fun h ↦ ⟨hlen, hj', hst', h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩

lemma clGamma_persistent_eq_false_of_notMem (net : WncsNetwork)
    (F : Fin net.M → Finset (Fin net.N)) (hF : IsUnstablePartition net F)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    {i : Fin net.N} (hi : i ∉ unstablePlants net) (k : ℕ) (ω : Ω) :
    clGamma (persistentPolicy net F hF).toCausalPolicy R xhat0 buf0 i k ω = false := by
  rw [Bool.eq_false_iff]; intro htrue
  obtain ⟨m, hm, _⟩ := (clGamma_eq_true_iff _ R xhat0 buf0 i k ω).mp htrue
  rw [clAction_stationary, persistentPolicy_act] at hm
  have hdn := (SchedAction.downlinkFreq_eq_some_iff _ i m).mpr hm
  obtain ⟨_, _, hj, _⟩ := (persistentAct_link_iff net F hF _ i m).2.mp hdn
  have hmem : i ∈ F m := hj ▸ (mem_plantList_iff net F m _).mp (List.getElem_mem _)
  exact hi (((isUnstablePartition_iff net F).mp hF).2 ▸
    Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, hmem⟩)

/-! ### Section 2: Shock-prefix factorization, sensor error moments, and open-loop bounds -/

/-- Finite set of initial and data disturbance shock indices strictly before slot `k`. -/
noncomputable def dataShockIndices (net : WncsNetwork) (k : ℕ) :
    Finset (WncsShockIdx net.N net.M) := by
  classical
  exact {Sum.inl ()} ∪
    ((Finset.univ ×ˢ Finset.range k).image (fun p ↦ Sum.inr (Sum.inl p)) ∪
     (Finset.univ ×ˢ Finset.range k).image (fun p ↦ Sum.inr (Sum.inr (Sum.inl p))))

/-- Finite set of uplink/downlink channel indicator indices in the half-open window `[a, b)`. -/
noncomputable def chanTimeRangeIndices (net : WncsNetwork) (a b : ℕ) :
    Finset (WncsShockIdx net.N net.M) := by
  classical
  exact (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.Ico a b)).image
      (fun p ↦ Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) ∪
    (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.Ico a b)).image
      (fun p ↦ Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))

lemma mem_dataShockIndices_iff (net : WncsNetwork) (k : ℕ)
    (x : WncsShockIdx net.N net.M) :
    x ∈ dataShockIndices net k ↔
      match x with
      | Sum.inl () => True
      | Sum.inr (Sum.inl (_, t)) => t < k
      | Sum.inr (Sum.inr (Sum.inl (_, t))) => t < k
      | Sum.inr (Sum.inr (Sum.inr _)) => False := by
  classical
  unfold dataShockIndices
  rcases x with ⟨⟩ | ⟨i, t⟩ | ⟨i, t⟩ | ⟨m, i, t⟩ | ⟨m, i, t⟩ <;> simp

lemma mem_chanTimeRangeIndices_iff (net : WncsNetwork) (a b : ℕ)
    (x : WncsShockIdx net.N net.M) :
    x ∈ chanTimeRangeIndices net a b ↔
      match x with
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, _, t)))) => a ≤ t ∧ t < b
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, _, t)))) => a ≤ t ∧ t < b
      | _ => False := by
  classical
  unfold chanTimeRangeIndices
  rcases x with ⟨⟩ | ⟨i, t⟩ | ⟨i, t⟩ | ⟨m, i, t⟩ | ⟨m, i, t⟩ <;> simp

lemma dataShockIndices_mono (net : WncsNetwork) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    dataShockIndices net k₁ ⊆ dataShockIndices net k₂ := by
  intro x hx; rw [mem_dataShockIndices_iff] at hx ⊢
  rcases x with ⟨⟩ | ⟨i, t⟩ | ⟨i, t⟩ | ⟨m, i, t⟩ | ⟨m, i, t⟩
  · exact trivial
  · exact lt_of_lt_of_le hx hk
  · exact lt_of_lt_of_le hx hk
  · exact False.elim hx
  · exact False.elim hx

lemma mem_dataShockIndices_init (net : WncsNetwork) (k : ℕ) :
    (Sum.inl () : WncsShockIdx net.N net.M) ∈ dataShockIndices net k :=
  (mem_dataShockIndices_iff net k _).mpr trivial

lemma mem_dataShockIndices_w {net : WncsNetwork} (i : Fin net.N) {k t : ℕ} (ht : t < k) :
    (Sum.inr (Sum.inl (i, t)) : WncsShockIdx net.N net.M) ∈ dataShockIndices net k :=
  (mem_dataShockIndices_iff net k _).mpr ht

lemma mem_dataShockIndices_v {net : WncsNetwork} (i : Fin net.N) {k t : ℕ} (ht : t < k) :
    (Sum.inr (Sum.inr (Sum.inl (i, t))) : WncsShockIdx net.N net.M) ∈ dataShockIndices net k :=
  (mem_dataShockIndices_iff net k _).mpr ht

lemma disjoint_dataShockIndices_chanTimeRangeIndices (net : WncsNetwork)
    (k a b : ℕ) : Disjoint (dataShockIndices net k) (chanTimeRangeIndices net a b) := by
  rw [Finset.disjoint_left]; intro x hx hc
  rw [mem_dataShockIndices_iff] at hx; rw [mem_chanTimeRangeIndices_iff] at hc
  rcases x with ⟨⟩ | ⟨i, t⟩ | ⟨i, t⟩ | ⟨m, i, t⟩ | ⟨m, i, t⟩ <;> simp_all

lemma disjoint_chanTimeRangeIndices {net : WncsNetwork} {a₁ b₁ a₂ b₂ : ℕ}
    (h : b₁ ≤ a₂) :
    Disjoint (chanTimeRangeIndices net a₁ b₁) (chanTimeRangeIndices net a₂ b₂) := by
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  rw [mem_chanTimeRangeIndices_iff] at hx₁ hx₂
  rcases x with ⟨⟩ | ⟨i, t⟩ | ⟨i, t⟩ | ⟨m, i, t⟩ | ⟨m, i, t⟩ <;> simp_all <;> omega

/-- Indexed family of stochastic primitives matching `WncsRealization.hIndep`. -/
def localShockFun {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) : (idx : WncsShockIdx net.N net.M) → Ω → WncsShockType net idx
  | Sum.inl () => fun ω i ↦ (R.x0 i ω, R.es0 i ω)
  | Sum.inr (Sum.inl (i, k)) => R.w i k
  | Sum.inr (Sum.inr (Sum.inl (i, k))) => R.v i (k + 1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, i, k)))) => R.chS m i k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, i, k)))) => R.chC m i k

@[simp]
lemma localShockFun_init {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (ω : Ω) :
    localShockFun R (Sum.inl ()) ω = fun i ↦ (R.x0 i ω, R.es0 i ω) := by rfl

@[simp]
lemma localShockFun_w {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (i : Fin net.N) (k : ℕ) (ω : Ω) :
    localShockFun R (Sum.inr (Sum.inl (i, k))) ω = R.w i k ω := by rfl

@[simp]
lemma localShockFun_v {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (i : Fin net.N) (k : ℕ) (ω : Ω) :
    localShockFun R (Sum.inr (Sum.inr (Sum.inl (i, k)))) ω = R.v i (k + 1) ω := by rfl

@[simp]
lemma localShockFun_chS {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (m : Fin net.M) (i : Fin net.N) (k : ℕ) (ω : Ω) :
    localShockFun R (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, i, k))))) ω = R.chS m i k ω :=
  by rfl

@[simp]
lemma localShockFun_chC {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (m : Fin net.M) (i : Fin net.N) (k : ℕ) (ω : Ω) :
    localShockFun R (Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, i, k))))) ω = R.chC m i k ω :=
  by rfl

lemma aemeasurable_localShockFun {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (idx : WncsShockIdx net.N net.M) :
    AEMeasurable (localShockFun R idx) P := by
  rcases idx with ⟨⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨m, i, k⟩ | ⟨m, i, k⟩
  · exact (Measurable.of_eval fun i ↦
      Measurable.prodMk (R.hx0_meas i) (R.hes0_meas i)).aemeasurable
  · exact (WithLp.measurable_ofLp 2 (Fin (net.plants i).n → ℝ)).comp_aemeasurable
      (R.hw_gauss i k).aemeasurable
  · exact (WithLp.measurable_ofLp 2 (Fin (net.plants i).p → ℝ)).comp_aemeasurable
      (R.hv_gauss i (k + 1)).aemeasurable
  · exact (R.hchS_meas m i k).aemeasurable
  · exact (R.hchC_meas m i k).aemeasurable

lemma indepFun_dataShock_chanTimeRange {net : WncsNetwork} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (R : WncsRealization net Ω P) (k a b : ℕ) :
    IndepFun
      (fun ω (idx : dataShockIndices net k) ↦ localShockFun R idx.1 ω)
      (fun ω (idx : chanTimeRangeIndices net a b) ↦ localShockFun R idx.1 ω) P :=
  R.hIndep.indepFun_finset₀ _ _ (disjoint_dataShockIndices_chanTimeRangeIndices net k a b)
    (aemeasurable_localShockFun R)

lemma indepFun_chanTimeRange {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) {a₁ b₁ a₂ b₂ : ℕ} (h : b₁ ≤ a₂) :
    IndepFun
      (fun ω (idx : chanTimeRangeIndices net a₁ b₁) ↦ localShockFun R idx.1 ω)
      (fun ω (idx : chanTimeRangeIndices net a₂ b₂) ↦ localShockFun R idx.1 ω) P :=
  R.hIndep.indepFun_finset₀ _ _ (disjoint_chanTimeRangeIndices h) (aemeasurable_localShockFun R)

lemma measurable_mulVec {n m : Type*} [Fintype m] (M : Matrix n m ℝ)
    {α : Type*} [MeasurableSpace α] {f : α → m → ℝ} (hf : Measurable f) :
    Measurable (fun a ↦ M *ᵥ f a) := by
  refine Measurable.of_eval fun i ↦ ?_
  change Measurable (fun a ↦ ∑ j : m, M i j * f a j)
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul ((measurable_pi_apply j).comp hf)

/-- Open-loop smart-sensor Kalman estimation error recursion independent of control actions. -/
noncomputable def pureSensorErr {Ω : Type*} (P : LinearPlant) (es0 : Ω → Fin P.n → ℝ)
    (w : ℕ → Ω → Fin P.n → ℝ) (v : ℕ → Ω → Fin P.p → ℝ) : ℕ → Ω → Fin P.n → ℝ
  | 0 => es0
  | k + 1 => fun ω ↦
    P.errProp *ᵥ pureSensorErr P es0 w v k ω +
      (1 - P.steadyGain * P.C) *ᵥ w k ω - P.steadyGain *ᵥ v (k + 1) ω

lemma clSensorErr_eq_pureSensorErr {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (k : ℕ) (ω : Ω) :
    clSensorErr π R xhat0 buf0 i k ω =
      pureSensorErr (net.plants i) (R.es0 i) (R.w i) (R.v i) k ω := by
  rw [clSensorErr_eq_sensorError]
  induction k with
  | zero => rw [sensorError_zero, pureSensorErr]; ext j; simp
  | succ k ih => rw [sensorError_succ, pureSensorErr, ih]

lemma pureSensorErr_eq_fromPrefix {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (i : Fin net.N) (k : ℕ) :
    ∃ (f : ((idx : dataShockIndices net k) → WncsShockType net idx.1) →
        Fin (net.plants i).n → ℝ),
      Measurable f ∧
      ∀ ω, pureSensorErr (net.plants i) (R.es0 i) (R.w i) (R.v i) k ω =
        f (fun idx ↦ localShockFun R idx.1 ω) := by
  induction k with
  | zero =>
    let idx0 : dataShockIndices net 0 := ⟨Sum.inl (), mem_dataShockIndices_init net 0⟩
    exact ⟨fun p ↦ (p idx0 i).2,
      measurable_snd.comp ((measurable_pi_apply i).comp (measurable_pi_apply idx0)),
      fun _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨g, hg_meas, hg_eq⟩ := ih
    let inc : ((idx : dataShockIndices net (k + 1)) → WncsShockType net idx.1) →
        ((idx : dataShockIndices net k) → WncsShockType net idx.1) :=
      fun p idx ↦ p ⟨idx.1, dataShockIndices_mono net (Nat.le_succ k) idx.2⟩
    have hinc : Measurable inc := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    let idxW : dataShockIndices net (k + 1) :=
      ⟨Sum.inr (Sum.inl (i, k)), mem_dataShockIndices_w i (Nat.lt_succ_self k)⟩
    let idxV : dataShockIndices net (k + 1) :=
      ⟨Sum.inr (Sum.inr (Sum.inl (i, k))), mem_dataShockIndices_v i (Nat.lt_succ_self k)⟩
    refine ⟨fun p ↦ (net.plants i).errProp *ᵥ g (inc p) +
        (1 - (net.plants i).steadyGain * (net.plants i).C) *ᵥ p idxW -
        (net.plants i).steadyGain *ᵥ p idxV,
      ((measurable_mulVec _ (hg_meas.comp hinc)).add
        (measurable_mulVec _ (measurable_pi_apply idxW))).sub
        (measurable_mulVec _ (measurable_pi_apply idxV)), fun ω ↦ ?_⟩
    simp only [pureSensorErr, hg_eq ω]; rfl

private lemma memLp_pureSensorErr {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (i : Fin net.N) (k : ℕ)
    (j : Fin (net.plants i).n) :
    MemLp (fun ω ↦ pureSensorErr (net.plants i) (R.es0 i) (R.w i) (R.v i) k ω j) 2 P := by
  induction k generalizing j with
  | zero => exact R.hes0_L2 i j
  | succ k ih =>
    simp only [pureSensorErr, Pi.sub_apply, Pi.add_apply]
    exact ((memLp_mulVec _ ih j).add (memLp_mulVec _ (R.memLp_w i k) j)).sub
      (memLp_mulVec _ (R.memLp_v i (k + 1)) j)

private lemma vecMean_pureSensorErr {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (i : Fin net.N) (k : ℕ) :
    vecMean P (pureSensorErr (net.plants i) (R.es0 i) (R.w i) (R.v i) k) = 0 := by
  have := R.hProb
  induction k with
  | zero => exact R.hes0_mean i
  | succ k ih =>
    have h1 := fun j ↦ (memLp_mulVec (net.plants i).errProp
      (memLp_pureSensorErr R i k) j).integrable one_le_two
    have h2 := fun j ↦ (memLp_mulVec (1 - (net.plants i).steadyGain * (net.plants i).C)
      (R.memLp_w i k) j).integrable one_le_two
    have h3 := fun j ↦ (memLp_mulVec (net.plants i).steadyGain
      (R.memLp_v i (k + 1)) j).integrable one_le_two
    change vecMean P (fun ω ↦ ((net.plants i).errProp *ᵥ
      pureSensorErr (net.plants i) (R.es0 i) (R.w i) (R.v i) k ω +
      (1 - (net.plants i).steadyGain * (net.plants i).C) *ᵥ R.w i k ω) -
      (net.plants i).steadyGain *ᵥ R.v i (k + 1) ω) = 0
    rw [vecMean_sub (X := fun ω ↦ (net.plants i).errProp *ᵥ
        pureSensorErr (net.plants i) (R.es0 i) (R.w i) (R.v i) k ω +
        (1 - (net.plants i).steadyGain * (net.plants i).C) *ᵥ R.w i k ω)
        (Y := fun ω ↦ (net.plants i).steadyGain *ᵥ R.v i (k + 1) ω)
        (fun j ↦ (h1 j).add (h2 j)) h3,
      vecMean_add (X := fun ω ↦ (net.plants i).errProp *ᵥ
        pureSensorErr (net.plants i) (R.es0 i) (R.w i) (R.v i) k ω)
        (Y := fun ω ↦ (1 - (net.plants i).steadyGain * (net.plants i).C) *ᵥ R.w i k ω) h1 h2,
      vecMean_mulVec _ (fun j ↦ (memLp_pureSensorErr R i k j).integrable one_le_two),
      vecMean_mulVec _ (fun j ↦ (R.memLp_w i k j).integrable one_le_two),
      vecMean_mulVec _ (fun j ↦ (R.memLp_v i (k + 1) j).integrable one_le_two),
      ih, R.vecMean_w, R.vecMean_v]
    simp

private lemma vecCov_neg {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ι → ℝ) : vecCov P (fun ω ↦ -X ω) = vecCov P X := by
  ext a b; simp [vecCov_apply]

private lemma vecCov_sub_of_isVecUncorrelated {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ι → ℝ}
    (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P)
    (hXY : IsVecUncorrelated P X Y) :
    vecCov P (fun ω ↦ X ω - Y ω) = vecCov P X + vecCov P Y := by
  have heq : (fun ω ↦ X ω - Y ω) = fun ω ↦ X ω + (fun ω' ↦ -Y ω') ω := by
    ext ω j; simp [sub_eq_add_neg]
  rw [heq]
  exact (vecCov_add_of_isVecUncorrelated (Y := fun ω ↦ -Y ω) hX (fun j ↦ (hY j).neg)
    (isVecUncorrelated_neg_right hXY)).trans (by rw [vecCov_neg])

private lemma unc_mulVec_of_indep {Ω ι₁ ι₂ κ₁ κ₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁]
    [Fintype ι₂] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ι₁ → ℝ} {Y : Ω → ι₂ → ℝ}
    (A : Matrix κ₁ ι₁ ℝ) (B : Matrix κ₂ ι₂ ℝ) (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hXY : X ⟂ᵢ[P] Y) :
    IsVecUncorrelated P (fun ω ↦ A *ᵥ X ω) (fun ω ↦ B *ᵥ Y ω) :=
  isVecUncorrelated_mulVec_right (fun j ↦ memLp_mulVec A hX j) hY
    (isVecUncorrelated_mulVec_left hX hY (hXY.isVecUncorrelated hX hY) A) B

private lemma vecCov_pureSensorErr {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (i : Fin net.N) (k : ℕ) :
    vecCov P (pureSensorErr (net.plants i) (R.es0 i) (R.w i) (R.v i) k) =
      (net.plants i).steadyErrCov := by
  classical
  have := R.hProb
  induction k with
  | zero => exact R.hes0_cov i
  | succ k ih =>
    let esK := pureSensorErr (net.plants i) (R.es0 i) (R.w i) (R.v i) k
    let Pl := net.plants i
    let X₁ : Ω → Fin Pl.n → ℝ := fun ω ↦ Pl.errProp *ᵥ esK ω
    let X₂ : Ω → Fin Pl.n → ℝ := fun ω ↦ (1 - Pl.steadyGain * Pl.C) *ᵥ R.w i k ω
    let X₃ : Ω → Fin Pl.n → ℝ := fun ω ↦ Pl.steadyGain *ᵥ R.v i (k + 1) ω
    have hL_esK : ∀ j, MemLp (fun ω ↦ esK ω j) 2 P := memLp_pureSensorErr R i k
    have hL₁ : ∀ j, MemLp (fun ω ↦ X₁ ω j) 2 P := fun j ↦ memLp_mulVec _ hL_esK j
    have hL₂ : ∀ j, MemLp (fun ω ↦ X₂ ω j) 2 P := fun j ↦ memLp_mulVec _ (R.memLp_w i k) j
    have hL₃ : ∀ j, MemLp (fun ω ↦ X₃ ω j) 2 P := fun j ↦ memLp_mulVec _ (R.memLp_v i (k + 1)) j
    obtain ⟨f, hf_meas, hf_eq⟩ := pureSensorErr_eq_fromPrefix R i k
    let idxW : WncsShockIdx net.N net.M := Sum.inr (Sum.inl (i, k))
    let idxV : WncsShockIdx net.N net.M := Sum.inr (Sum.inr (Sum.inl (i, k)))
    have hdisj : Disjoint (dataShockIndices net k) ({idxW, idxV} : Finset _) := by
      rw [Finset.disjoint_right]; rintro x hx
      rcases by simpa using hx with rfl | rfl <;> rw [mem_dataShockIndices_iff] <;> omega
    have hind_data := R.hIndep.indepFun_finset₀ (dataShockIndices net k) ({idxW, idxV} : Finset _)
      hdisj (aemeasurable_localShockFun R)
    have heq_esK : esK = f ∘ (fun ω (idx : dataShockIndices net k) ↦ localShockFun R idx.1 ω) := by
      ext ω j; exact congr_fun (hf_eq ω) j
    have hind_w : esK ⟂ᵢ[P] R.w i k := heq_esK ▸ hind_data.comp hf_meas
      (measurable_pi_apply (⟨idxW, by simp⟩ : ({idxW, idxV} : Finset _)))
    have hind_v : esK ⟂ᵢ[P] R.v i (k + 1) := heq_esK ▸ hind_data.comp hf_meas
      (measurable_pi_apply (⟨idxV, by simp⟩ : ({idxW, idxV} : Finset _)))
    have hind_wv : R.w i k ⟂ᵢ[P] R.v i (k + 1) :=
      R.hIndep.indepFun (i := idxW) (j := idxV) (by simp [idxW, idxV])
    have hunc12 :=
      unc_mulVec_of_indep Pl.errProp (1 - Pl.steadyGain * Pl.C) hL_esK (R.memLp_w i k) hind_w
    have hunc13 :=
      unc_mulVec_of_indep Pl.errProp Pl.steadyGain hL_esK (R.memLp_v i (k + 1)) hind_v
    have hunc23 := unc_mulVec_of_indep (1 - Pl.steadyGain * Pl.C) Pl.steadyGain
      (R.memLp_w i k) (R.memLp_v i (k + 1)) hind_wv
    change vecCov P (fun ω ↦ (X₁ ω + X₂ ω) - X₃ ω) = Pl.steadyErrCov
    rw [vecCov_sub_of_isVecUncorrelated (X := fun ω ↦ X₁ ω + X₂ ω) (Y := X₃)
        (fun j ↦ (hL₁ j).add (hL₂ j)) hL₃
        (isVecUncorrelated_add_left hL₁ hL₂ hL₃ hunc13 hunc23),
      vecCov_add_of_isVecUncorrelated hL₁ hL₂ hunc12,
      vecCov_mulVec _ hL_esK, vecCov_mulVec _ (R.memLp_w i k),
      vecCov_mulVec _ (R.memLp_v i (k + 1)), ih, R.vecCov_w, R.vecCov_v]
    exact Pl.steadyErrCov_fixed.symm

/-- `clSensorErr` is coordinatewise $L^2(P)$ at every slot `k`. -/
lemma memLp_clSensorErr {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (k : ℕ) (j : Fin (net.plants i).n) :
    MemLp (fun ω ↦ clSensorErr π R xhat0 buf0 i k ω j) 2 P := by
  simpa only [clSensorErr_eq_pureSensorErr] using memLp_pureSensorErr R i k j

/-- Under any causal policy, the closed-loop sensor error `clSensorErr` has zero mean at every
deterministic slot `k`. -/
theorem vecMean_clSensorErr {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (k : ℕ) :
    vecMean P (clSensorErr π R xhat0 buf0 i k) = 0 := by
  have heq : clSensorErr π R xhat0 buf0 i k =
      pureSensorErr (net.plants i) (R.es0 i) (R.w i) (R.v i) k := by
    ext ω j; exact congr_fun (clSensorErr_eq_pureSensorErr π R xhat0 buf0 i k ω) j
  rw [heq]; exact vecMean_pureSensorErr R i k

/-- Under any causal policy, the closed-loop sensor error `clSensorErr` has stationary Kalman
covariance `(net.plants i).steadyErrCov` at every deterministic slot `k`. -/
theorem vecCov_clSensorErr {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) (k : ℕ) :
    vecCov P (clSensorErr π R xhat0 buf0 i k) = (net.plants i).steadyErrCov := by
  have heq : clSensorErr π R xhat0 buf0 i k =
      pureSensorErr (net.plants i) (R.es0 i) (R.w i) (R.v i) k := by
    ext ω j; exact congr_fun (clSensorErr_eq_pureSensorErr π R xhat0 buf0 i k ω) j
  rw [heq]; exact vecCov_pureSensorErr R i k

/-- Second-moment matrix $\mathbb{E}[X X^\top]$ of a square-integrable random vector. -/
noncomputable def secMomentMat {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  vecCov P X + Matrix.of fun a b ↦ vecMean P X a * vecMean P X b

lemma secMomentMat_apply {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ι → ℝ) : secMomentMat P X =
      vecCov P X + Matrix.of fun a b ↦ vecMean P X a * vecMean P X b := by
  unfold secMomentMat; rfl

lemma outer_posSemidef {ι : Type*} [Finite ι] (μ : ι → ℝ) :
    (Matrix.of fun a b ↦ μ a * μ b).PosSemidef := by
  cases nonempty_fintype ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; ext a b; simp [mul_comm]
  · have hq : star x ⬝ᵥ ((Matrix.of fun a b ↦ μ a * μ b) *ᵥ x) =
        (∑ a : ι, x a * μ a) * (∑ b : ι, x b * μ b) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_; ring
    rw [hq]; exact mul_self_nonneg _

lemma secMomentMat_posSemidef {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ι → ℝ}
    (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) : (secMomentMat P X).PosSemidef := by
  cases nonempty_fintype ι
  exact (posSemidef_vecCov hX).add (outer_posSemidef _)

lemma secMomentMat_trace {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ι → ℝ}
    (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) :
    (secMomentMat P X).trace = ∫ ω, X ω ⬝ᵥ X ω ∂P := by
  rw [secMomentMat, Matrix.trace_add,
    integral_dotProduct_self_eq_vecMean_add_trace_vecCov hX]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, dotProduct]; ring

lemma outerSelf_mulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (μ : ι → ℝ) :
    (Matrix.of fun a b ↦ (A *ᵥ μ) a * (A *ᵥ μ) b) =
      A * (Matrix.of fun a b ↦ μ a * μ b) * Aᵀ := by
  ext a b
  simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_mul_sum]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_; ring

lemma secMomentMat_affine {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] (A Q : Matrix ι ι ℝ)
    {X W : Ω → ι → ℝ} (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 P)
    (hW : ∀ j, MemLp (fun ω ↦ W ω j) 2 P) (hW_mean : vecMean P W = 0)
    (hW_cov : vecCov P W = Q) (hXW : X ⟂ᵢ[P] W) :
    secMomentMat P (fun ω ↦ A *ᵥ X ω + W ω) = A * secMomentMat P X * Aᵀ + Q := by
  have hAX : ∀ j, MemLp (fun ω ↦ (A *ᵥ X ω) j) 2 P := fun j ↦ memLp_mulVec A hX j
  have hunc := isVecUncorrelated_mulVec_left hX hW (hXW.isVecUncorrelated hX hW) A
  have hmean : vecMean P (fun ω ↦ A *ᵥ X ω + W ω) = A *ᵥ vecMean P X := by
    rw [vecMean_add (fun j ↦ (hAX j).integrable one_le_two)
        (fun j ↦ (hW j).integrable one_le_two),
      vecMean_mulVec A (fun j ↦ (hX j).integrable one_le_two), hW_mean, add_zero]
  have hcov : vecCov P (fun ω ↦ A *ᵥ X ω + W ω) = A * vecCov P X * Aᵀ + Q := by
    rw [vecCov_add_of_isVecUncorrelated hAX hW hunc, vecCov_mulVec A hX, hW_cov]
  rw [secMomentMat, hcov, hmean, outerSelf_mulVec, secMomentMat, Matrix.mul_add, Matrix.add_mul]
  abel

lemma mulVec_sum_range_shift {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (f : ℕ → n → ℝ) (t d : ℕ) :
    A *ᵥ (∑ q ∈ Finset.range d, A ^ q *ᵥ f (t + d - 1 - q)) + f (t + d) =
      ∑ q ∈ Finset.range (d + 1), A ^ q *ᵥ f (t + d + 1 - 1 - q) := by
  rw [Matrix.mulVec_sum]
  symm
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mulVec, tsub_zero, Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqd : q < d := Finset.mem_range.mp hq
  rw [mulVec_mulVec, ← pow_succ', show t + d - (q + 1) = t + d - 1 - q by omega]

/-- Uncontrolled forward propagation `x_{s+d} = A x_{s+d-1} + w_{s+d-1}` from `x_init`. -/
def shockFreeFwd {Ω : Type*} (P : LinearPlant) (x_init : Ω → Fin P.n → ℝ)
    (w : ℕ → Ω → Fin P.n → ℝ) (s : ℕ) : ℕ → Ω → Fin P.n → ℝ
  | 0 => x_init
  | d + 1 => fun ω ↦ P.A *ᵥ shockFreeFwd P x_init w s d ω + w (s + d) ω

@[simp]
lemma shockFreeFwd_zero {Ω : Type*} (P : LinearPlant) (x_init : Ω → Fin P.n → ℝ)
    (w : ℕ → Ω → Fin P.n → ℝ) (s : ℕ) (ω : Ω) :
    shockFreeFwd P x_init w s 0 ω = x_init ω := by unfold shockFreeFwd; rfl

@[simp]
lemma shockFreeFwd_succ {Ω : Type*} (P : LinearPlant) (x_init : Ω → Fin P.n → ℝ)
    (w : ℕ → Ω → Fin P.n → ℝ) (s d : ℕ) (ω : Ω) :
    shockFreeFwd P x_init w s (d + 1) ω =
      P.A *ᵥ shockFreeFwd P x_init w s d ω + w (s + d) ω := by conv_lhs => unfold shockFreeFwd

lemma shockFreeFwd_add {Ω : Type*} (P : LinearPlant) (x_init : Ω → Fin P.n → ℝ)
    (w : ℕ → Ω → Fin P.n → ℝ) (s a b : ℕ) (ω : Ω) :
    shockFreeFwd P x_init w s (a + b) ω =
      shockFreeFwd P (shockFreeFwd P x_init w s a) w (s + a) b ω := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← add_assoc, shockFreeFwd_succ, shockFreeFwd_succ, ih, add_assoc]

lemma shockFreeFwd_eq_sum {Ω : Type*} (P : LinearPlant) (x_init : Ω → Fin P.n → ℝ)
    (w : ℕ → Ω → Fin P.n → ℝ) (s d : ℕ) (ω : Ω) :
    shockFreeFwd P x_init w s d ω =
      P.A ^ d *ᵥ x_init ω + ∑ q ∈ Finset.range d, P.A ^ q *ᵥ w (s + d - 1 - q) ω := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [shockFreeFwd_succ, ih, mulVec_add, mulVec_mulVec, ← pow_succ', add_assoc,
      mulVec_sum_range_shift P.A (fun r ↦ w r ω) s d]
    simp only [Nat.add_assoc]

lemma shockFreeFwd_fromPrefix {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (i : Fin net.N) (s d : ℕ)
    {x_init : Ω → Fin (net.plants i).n → ℝ}
    (hx_mem : ∃ f : ((idx : dataShockIndices net s) → WncsShockType net idx.1) →
        Fin (net.plants i).n → ℝ,
      Measurable f ∧ ∀ ω, x_init ω = f (fun idx ↦ localShockFun R idx.1 ω)) :
    ∃ g : ((idx : dataShockIndices net (s + d)) → WncsShockType net idx.1) →
        Fin (net.plants i).n → ℝ,
      Measurable g ∧ ∀ ω, shockFreeFwd (net.plants i) x_init (R.w i) s d ω =
        g (fun idx ↦ localShockFun R idx.1 ω) := by
  induction d with
  | zero =>
    simpa only [Nat.add_zero, shockFreeFwd_zero] using hx_mem
  | succ d ih =>
    obtain ⟨g, hg_meas, hg_eq⟩ := ih
    let inc : ((idx : dataShockIndices net (s + (d + 1))) → WncsShockType net idx.1) →
        ((idx : dataShockIndices net (s + d)) → WncsShockType net idx.1) :=
      fun p idx ↦ p ⟨idx.1, dataShockIndices_mono net (by omega) idx.2⟩
    have hinc : Measurable inc := Measurable.of_eval fun idx ↦ measurable_pi_apply _
    let idxW : dataShockIndices net (s + (d + 1)) :=
      ⟨Sum.inr (Sum.inl (i, s + d)), mem_dataShockIndices_w i (by omega)⟩
    refine ⟨fun p ↦ (net.plants i).A *ᵥ g (inc p) + p idxW,
      (measurable_mulVec _ (hg_meas.comp hinc)).add (measurable_pi_apply idxW), fun ω ↦ ?_⟩
    simp only [shockFreeFwd_succ, hg_eq ω]
    rfl

lemma memLp_shockFreeFwd {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (i : Fin net.N) (s d : ℕ)
    {x_init : Ω → Fin (net.plants i).n → ℝ}
    (hx : ∀ j, MemLp (fun ω ↦ x_init ω j) 2 P) (j : Fin (net.plants i).n) :
    MemLp (fun ω ↦ shockFreeFwd (net.plants i) x_init (R.w i) s d ω j) 2 P := by
  induction d generalizing j with
  | zero => exact hx j
  | succ d ih =>
    simp only [shockFreeFwd_succ, Pi.add_apply]
    exact (memLp_mulVec _ ih j).add (R.memLp_w i (s + d) j)

lemma secMomentMat_shockFreeFwd {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (i : Fin net.N) (s d : ℕ)
    {x_init : Ω → Fin (net.plants i).n → ℝ} (hx : ∀ j, MemLp (fun ω ↦ x_init ω j) 2 P)
    (hx_mem : ∃ f : ((idx : dataShockIndices net s) → WncsShockType net idx.1) →
        Fin (net.plants i).n → ℝ,
      Measurable f ∧ ∀ ω, x_init ω = f (fun idx ↦ localShockFun R idx.1 ω)) :
    secMomentMat P (shockFreeFwd (net.plants i) x_init (R.w i) s d) =
      lyapIter (net.plants i).A (net.plants i).Qw d (secMomentMat P x_init) := by
  have := R.hProb
  induction d with
  | zero => simp [shockFreeFwd]
  | succ d ih =>
    obtain ⟨g, hg_meas, hg_eq⟩ := shockFreeFwd_fromPrefix R i s d hx_mem
    let T : Finset (WncsShockIdx net.N net.M) := {Sum.inr (Sum.inl (i, s + d))}
    have hdisj : Disjoint (dataShockIndices net (s + d)) T := by
      rw [Finset.disjoint_right]
      rintro x hxT
      simp only [T, Finset.mem_singleton] at hxT
      rw [hxT, mem_dataShockIndices_iff]
      omega
    have hind_data :
        IndepFun
          (fun ω (idx : dataShockIndices net (s + d)) ↦ localShockFun R idx.1 ω)
          (fun ω (idx : T) ↦ localShockFun R idx.1 ω) P :=
      R.hIndep.indepFun_finset₀ (dataShockIndices net (s + d)) T hdisj
        (aemeasurable_localShockFun R)
    have heq : shockFreeFwd (net.plants i) x_init (R.w i) s d =
        g ∘ (fun ω (idx : dataShockIndices net (s + d)) ↦ localShockFun R idx.1 ω) := by
      ext ω j; exact congr_fun (hg_eq ω) j
    have hind : shockFreeFwd (net.plants i) x_init (R.w i) s d ⟂ᵢ[P] R.w i (s + d) := by
      rw [heq]
      exact hind_data.comp hg_meas
        (measurable_pi_apply ⟨Sum.inr (Sum.inl (i, s + d)), by simp [T]⟩)
    rw [lyapIter_succ, ← ih,
      show shockFreeFwd (net.plants i) x_init (R.w i) s (d + 1) =
        fun ω ↦ (net.plants i).A *ᵥ shockFreeFwd (net.plants i) x_init (R.w i) s d ω +
          R.w i (s + d) ω from rfl]
    exact secMomentMat_affine (net.plants i).A (net.plants i).Qw
      (memLp_shockFreeFwd R i s d hx) (R.memLp_w i (s + d))
      (R.vecMean_w i (s + d)) (R.vecCov_w i (s + d)) hind

lemma integral_dotProduct_shockFreeFwd {net : WncsNetwork} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (R : WncsRealization net Ω P) (i : Fin net.N) (s d : ℕ)
    {x_init : Ω → Fin (net.plants i).n → ℝ} (hx : ∀ j, MemLp (fun ω ↦ x_init ω j) 2 P)
    (hx_mem : ∃ f : ((idx : dataShockIndices net s) → WncsShockType net idx.1) →
        Fin (net.plants i).n → ℝ,
      Measurable f ∧ ∀ ω, x_init ω = f (fun idx ↦ localShockFun R idx.1 ω)) :
    ∫ ω, shockFreeFwd (net.plants i) x_init (R.w i) s d ω ⬝ᵥ
        shockFreeFwd (net.plants i) x_init (R.w i) s d ω ∂P =
      (lyapIter (net.plants i).A (net.plants i).Qw d (secMomentMat P x_init)).trace := by
  have := R.hProb
  rw [← secMomentMat_trace (memLp_shockFreeFwd R i s d hx),
    secMomentMat_shockFreeFwd R i s d hx hx_mem]

/-- Open-loop control input when no downlink packet ever arrives (shifted initial buffer). -/
def openLoopCtrl (P : LinearPlant) (b0 : Fin P.v → Fin P.m → ℝ) (r : ℕ) :
    Fin P.m → ℝ :=
  if h : r + 1 < P.v then b0 ⟨r + 1, h⟩ else 0

/-- Open-loop plant state trajectory under zero downlink receptions (`openLoopCtrl`). -/
def openLoopPlant (P : LinearPlant) (x0 : Fin P.n → ℝ)
    (b0 : Fin P.v → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ) (k : ℕ) : Fin P.n → ℝ :=
  plantState P x0 (openLoopCtrl P b0) w k

@[simp]
lemma openLoopPlant_zero (P : LinearPlant) (x0 : Fin P.n → ℝ)
    (b0 : Fin P.v → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ) :
    openLoopPlant P x0 b0 w 0 = x0 := by unfold openLoopPlant; simp

@[simp]
lemma openLoopPlant_succ (P : LinearPlant) (x0 : Fin P.n → ℝ)
    (b0 : Fin P.v → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ) (k : ℕ) :
    openLoopPlant P x0 b0 w (k + 1) =
      P.A *ᵥ openLoopPlant P x0 b0 w k + P.B *ᵥ openLoopCtrl P b0 k + w k := by
  unfold openLoopPlant; rw [plantState_succ]

private lemma controlBuffer_of_all_false (P : LinearPlant) (b0 : Fin P.v → Fin P.m → ℝ)
    (xhat : ℕ → Fin P.n → ℝ) (γ : ℕ → Bool) {r : ℕ} (hno : ∀ t ≤ r, γ t = false)
    (j : Fin P.v) :
    controlBuffer P b0 xhat γ r j =
      if h : (j : ℕ) + r + 1 < P.v then b0 ⟨(j : ℕ) + r + 1, h⟩ else 0 := by
  induction r generalizing j with
  | zero =>
    rw [controlBuffer_zero]
    simp [hno 0 le_rfl, shiftBuffer_apply]
  | succ r ih =>
    rw [controlBuffer_succ]
    simp only [hno (r + 1) le_rfl, Bool.false_eq_true, ↓reduceIte, shiftBuffer_apply]
    split_ifs with hj hlt
    · rw [ih (fun t ht ↦ hno t (by omega)) ⟨(j : ℕ) + 1, hj⟩]
      dsimp only
      have hlt' : (j : ℕ) + 1 + r + 1 < P.v := by omega
      simp only [hlt', ↓reduceDIte]
      congr 1; ext; dsimp only; omega
    · rw [ih (fun t ht ↦ hno t (by omega)) ⟨(j : ℕ) + 1, hj⟩]
      dsimp only
      have hnot : ¬ ((j : ℕ) + 1 + r + 1 < P.v) := by omega
      simp only [hnot, ↓reduceDIte]
    · exfalso; omega
    · rfl

private lemma appliedControl_of_all_false (P : LinearPlant) (b0 : Fin P.v → Fin P.m → ℝ)
    (xhat : ℕ → Fin P.n → ℝ) (γ : ℕ → Bool) {r : ℕ} (hno : ∀ t ≤ r, γ t = false) :
    appliedControl P b0 xhat γ r = openLoopCtrl P b0 r := by
  rw [appliedControl_apply, controlBuffer_of_all_false P b0 xhat γ hno ⟨0, P.hv⟩, openLoopCtrl]
  simp

lemma clPlant_eq_openLoopPlant_of_no_gamma {net : WncsNetwork} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (π : CausalPolicy net) (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) {k : ℕ} (ω : Ω)
    (hno : ∀ t < k, clGamma π R xhat0 buf0 i t ω = false) :
    clPlant π R xhat0 buf0 i k ω =
      openLoopPlant (net.plants i) (R.x0 i ω) (buf0 i) (fun t ↦ R.w i t ω) k := by
  rw [clPlant_eq_plantState, openLoopPlant]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [plantState_succ, plantState_succ, ih (fun t ht ↦ hno t (by omega)),
      clControl_eq_appliedControl,
      appliedControl_of_all_false (net.plants i) (buf0 i) _ _ (fun t ht ↦ hno t (by omega))]

private lemma openLoopPlant_eq_shockFree_add_det (P : LinearPlant) (x0 : Fin P.n → ℝ)
    (b0 : Fin P.v → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ) (k : ℕ) :
    openLoopPlant P x0 b0 w k =
      plantState P x0 0 w k + plantState P 0 (openLoopCtrl P b0) 0 k := by
  unfold openLoopPlant
  induction k with
  | zero => simp
  | succ k ih =>
    rw [plantState_succ, plantState_succ, plantState_succ, ih, mulVec_add]
    ext a; simp only [Pi.add_apply, Pi.zero_apply, mulVec_zero, add_zero]; ring

lemma dotProduct_add_le (n : Type*) [Fintype n] (a b : n → ℝ) :
    (a + b) ⬝ᵥ (a + b) ≤ 2 * (a ⬝ᵥ a) + 2 * (b ⬝ᵥ b) := by
  have h : 0 ≤ (a - b) ⬝ᵥ (a - b) := dotProduct_self_star_nonneg (a - b)
  simp only [dotProduct, Pi.add_apply, Pi.sub_apply] at h ⊢
  have hid : (∑ i : n, (a i + b i) * (a i + b i)) + ∑ i : n, (a i - b i) * (a i - b i) =
      2 * ∑ i : n, a i * a i + 2 * ∑ i : n, b i * b i := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  linarith

lemma memLp_x0_of_init {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (hInit : HasBoundedInitEnergy R)
    (i : Fin net.N) (j : Fin (net.plants i).n) :
    MemLp (fun ω ↦ R.x0 i ω j) 2 P := by
  have hint := (hasBoundedInitEnergy_iff_integrable_dotProduct R).mp hInit i
  have hm : AEStronglyMeasurable (fun ω ↦ R.x0 i ω j) P :=
    ((continuous_apply j).measurable.comp (R.hx0_meas i)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr ?_
  refine hint.mono' (hm.pow 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  simp only [dotProduct]
  exact Finset.single_le_sum (fun j' _ ↦ mul_self_nonneg (R.x0 i ω j')) (Finset.mem_univ j)

lemma openLoop_secondMoment_le {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P) (hInit : HasBoundedInitEnergy R)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (i : Fin net.N) {r : ℝ} (hr1 : 1 ≤ r) (hrρ : plantSpectralRadius (net.plants i) < r) :
    ∃ C > 0, ∀ k : ℕ,
      ∫ ω, openLoopPlant (net.plants i) (R.x0 i ω) (buf0 i) (fun t ↦ R.w i t ω) k ⬝ᵥ
          openLoopPlant (net.plants i) (R.x0 i ω) (buf0 i) (fun t ↦ R.w i t ω) k ∂P ≤
        C * (r ^ 2) ^ (k + 1) := by
  have := R.hProb
  let Pl := net.plants i
  have : Nonempty (Fin Pl.n) := Fin.pos_iff_nonempty.mp Pl.hn
  let xFree : ℕ → Ω → Fin Pl.n → ℝ := shockFreeFwd Pl (R.x0 i) (R.w i) 0
  have hxFree_eq : ∀ k ω, plantState Pl (R.x0 i ω) 0 (fun t ↦ R.w i t ω) k = xFree k ω := by
    intro k ω
    induction k with
    | zero => simp [xFree]
    | succ k ih =>
      rw [plantState_succ, Pi.zero_apply, mulVec_zero, add_zero, ih]
      dsimp only [xFree]; rw [shockFreeFwd_succ, Nat.zero_add]
  have hx0_L2 : ∀ j, MemLp (fun ω ↦ R.x0 i ω j) 2 P := memLp_x0_of_init R hInit i
  have hx0_mem : ∃ f : ((idx : dataShockIndices net 0) → WncsShockType net idx.1) →
      Fin Pl.n → ℝ, Measurable f ∧ ∀ ω, R.x0 i ω = f (fun idx ↦ localShockFun R idx.1 ω) :=
    ⟨fun (p : (idx : dataShockIndices net 0) → WncsShockType net idx.1) ↦
        (p ⟨Sum.inl (), mem_dataShockIndices_init net 0⟩ i).1,
      measurable_fst.comp ((measurable_pi_apply i).comp
        (measurable_pi_apply (⟨Sum.inl (), mem_dataShockIndices_init net 0⟩ :
          dataShockIndices net 0))),
      fun _ ↦ rfl⟩
  have hρ_mat : matSpectralRadius Pl.A < r := by rwa [← plantSpectralRadius_apply]
  obtain ⟨ζ₁, _, htr₁⟩ := trace_lyapIter_lt_of_ge_one Pl.A Pl.Qw (secMomentMat P (R.x0 i))
    (secMomentMat_posSemidef hx0_L2) Pl.hQw r hr1 hρ_mat
  let dDet : ℕ → Fin Pl.n → ℝ := fun k ↦ plantState Pl 0 (openLoopCtrl Pl (buf0 i)) 0 k
  have hdDet_shift : ∀ m : ℕ, dDet (Pl.v - 1 + m) = Pl.A ^ m *ᵥ dDet (Pl.v - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h0 : openLoopCtrl Pl (buf0 i) (Pl.v - 1 + m) = 0 := by
        have hv := Pl.hv
        simp only [openLoopCtrl, show ¬ (Pl.v - 1 + m + 1 < Pl.v) by omega, ↓reduceDIte]
      dsimp only [dDet]
      rw [← add_assoc, plantState_succ, h0, mulVec_zero, add_zero]
      change Pl.A *ᵥ dDet (Pl.v - 1 + m) + 0 = _
      rw [add_zero, ih, mulVec_mulVec, ← pow_succ']
  let Pd : Matrix (Fin Pl.n) (Fin Pl.n) ℝ :=
    Matrix.of fun a b ↦ dDet (Pl.v - 1) a * dDet (Pl.v - 1) b
  obtain ⟨ζ₂, hζ₂, htr₂⟩ := trace_lyapIter_lt_of_ge_one Pl.A 0 Pd (outer_posSemidef _)
    Matrix.PosSemidef.zero r hr1 hρ_mat
  let cPre : ℝ := ∑ j ∈ Finset.range Pl.v, dDet j ⬝ᵥ dDet j
  have hcPre_nn : 0 ≤ cPre := Finset.sum_nonneg fun j _ ↦ dotProduct_self_star_nonneg _
  have hr2_ge1 : 1 ≤ r ^ 2 := one_le_pow₀ hr1
  have hdDet_bound : ∀ k : ℕ, dDet k ⬝ᵥ dDet k ≤ (cPre + ζ₂) * (r ^ 2) ^ (k + 1) := by
    intro k
    by_cases hk : k < Pl.v - 1
    · have hle := Finset.single_le_sum (fun j _ ↦ dotProduct_self_star_nonneg (dDet j))
        (Finset.mem_range.mpr (by omega) : k ∈ Finset.range Pl.v)
      calc dDet k ⬝ᵥ dDet k ≤ cPre := hle
        _ ≤ cPre + ζ₂ := le_add_of_nonneg_right hζ₂.le
        _ ≤ (cPre + ζ₂) * (r ^ 2) ^ (k + 1) :=
          le_mul_of_one_le_right (add_nonneg hcPre_nn hζ₂.le) (one_le_pow₀ hr2_ge1)
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hk)
      rw [hm, hdDet_shift]
      have htr_eq : (Pl.A ^ m *ᵥ dDet (Pl.v - 1)) ⬝ᵥ (Pl.A ^ m *ᵥ dDet (Pl.v - 1)) =
          (lyapIter Pl.A 0 m Pd).trace := by
        rw [lyapIter_eq_sum]
        simp only [Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero, add_zero]
        rw [← Matrix.transpose_pow, ← outerSelf_mulVec]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, dotProduct]
      calc (Pl.A ^ m *ᵥ dDet (Pl.v - 1)) ⬝ᵥ (Pl.A ^ m *ᵥ dDet (Pl.v - 1))
          = (lyapIter Pl.A 0 m Pd).trace := htr_eq
        _ ≤ ζ₂ * (r ^ 2) ^ (m + 1) := (htr₂ m).le
        _ ≤ ζ₂ * (r ^ 2) ^ (Pl.v - 1 + m + 1) := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hr2_ge1 (by omega)) hζ₂.le
        _ ≤ (cPre + ζ₂) * (r ^ 2) ^ (Pl.v - 1 + m + 1) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hcPre_nn) (by positivity)
  refine ⟨2 * ζ₁ + 2 * (cPre + ζ₂), by linarith, fun k ↦ ?_⟩
  have hint_free : Integrable (fun ω ↦ xFree k ω ⬝ᵥ xFree k ω) P :=
    integrable_finsetSum Finset.univ fun j _ ↦
      (memLp_shockFreeFwd R i 0 k hx0_L2 j).integrable_mul (memLp_shockFreeFwd R i 0 k hx0_L2 j)
  have hint_ol : Integrable (fun ω ↦
      openLoopPlant Pl (R.x0 i ω) (buf0 i) (fun t ↦ R.w i t ω) k ⬝ᵥ
        openLoopPlant Pl (R.x0 i ω) (buf0 i) (fun t ↦ R.w i t ω) k) P := by
    simp_rw [openLoopPlant_eq_shockFree_add_det, hxFree_eq, dotProduct, Pi.add_apply]
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    have hsum : MemLp (fun ω ↦ xFree k ω j + dDet k j) 2 P :=
      (memLp_shockFreeFwd R i 0 k hx0_L2 j).add (memLp_const _)
    exact hsum.integrable_mul hsum
  have hpt : ∀ ω, openLoopPlant Pl (R.x0 i ω) (buf0 i) (fun t ↦ R.w i t ω) k ⬝ᵥ
        openLoopPlant Pl (R.x0 i ω) (buf0 i) (fun t ↦ R.w i t ω) k ≤
      2 * (xFree k ω ⬝ᵥ xFree k ω) + 2 * (dDet k ⬝ᵥ dDet k) := fun ω ↦ by
    rw [openLoopPlant_eq_shockFree_add_det, hxFree_eq]
    exact dotProduct_add_le (Fin Pl.n) (xFree k ω) (dDet k)
  have hint_mono := integral_mono hint_ol ((hint_free.const_mul 2).add (integrable_const _)) hpt
  change _ ≤ ∫ ω, 2 * (xFree k ω ⬝ᵥ xFree k ω) + 2 * (dDet k ⬝ᵥ dDet k) ∂P at hint_mono
  rw [integral_add (hint_free.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hint_mono
  have htr_free : ∫ ω, xFree k ω ⬝ᵥ xFree k ω ∂P ≤ ζ₁ * (r ^ 2) ^ (k + 1) := by
    rw [integral_dotProduct_shockFreeFwd R i 0 k hx0_L2 hx0_mem]
    exact (htr₁ k).le
  calc ∫ ω, openLoopPlant Pl (R.x0 i ω) (buf0 i) (fun t ↦ R.w i t ω) k ⬝ᵥ
        openLoopPlant Pl (R.x0 i ω) (buf0 i) (fun t ↦ R.w i t ω) k ∂P
      ≤ 2 * (∫ ω, xFree k ω ⬝ᵥ xFree k ω ∂P) + 2 * (dDet k ⬝ᵥ dDet k) := hint_mono
    _ ≤ 2 * (ζ₁ * (r ^ 2) ^ (k + 1)) + 2 * ((cPre + ζ₂) * (r ^ 2) ^ (k + 1)) :=
      add_le_add (mul_le_mul_of_nonneg_left htr_free zero_le_two)
        (mul_le_mul_of_nonneg_left (hdDet_bound k) zero_le_two)
    _ = (2 * ζ₁ + 2 * (cPre + ζ₂)) * (r ^ 2) ^ (k + 1) := by ring

lemma exists_bound_clPlant_stable {net : WncsNetwork} (F : Fin net.M → Finset (Fin net.N))
    (hF : IsUnstablePartition net F) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : WncsRealization net Ω P) (hInit : HasBoundedInitEnergy R)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    {i : Fin net.N} (hi : i ∉ unstablePlants net) :
    ∃ C : ℝ, ∀ k : ℕ,
      ∫ ω, clPlant (persistentPolicy net F hF).toCausalPolicy R xhat0 buf0 i k ω ⬝ᵥ
        clPlant (persistentPolicy net F hF).toCausalPolicy R xhat0 buf0 i k ω ∂P ≤ C := by
  have hρ : plantSpectralRadius (net.plants i) < 1 := by
    by_contra! hge; exact hi ((mem_unstablePlants net i).mpr hge)
  obtain ⟨C, _, hC⟩ := openLoop_secondMoment_le R hInit buf0 i (r := 1) le_rfl hρ
  refine ⟨C, fun k ↦ ?_⟩
  have heq : ∀ ω, clPlant (persistentPolicy net F hF).toCausalPolicy R xhat0 buf0 i k ω =
      openLoopPlant (net.plants i) (R.x0 i ω) (buf0 i) (fun t ↦ R.w i t ω) k := fun ω ↦
    clPlant_eq_openLoopPlant_of_no_gamma _ R xhat0 buf0 i ω fun t _ ↦
      clGamma_persistent_eq_false_of_notMem net F hF R xhat0 buf0 hi t ω
  simp_rw [heq]
  simpa only [one_pow, mul_one] using hC k

/-! ### Section 3: General-$v_i$ cycle reset identity -/

private lemma actuatorAoi_add_of_no_rec_pub (η₀ : ℕ) (γ : ℕ → Bool) {t d : ℕ}
    (ht : γ t = true) (hd : ∀ r, t < r → r ≤ t + d → γ r = false) :
    actuatorAoi η₀ γ (t + d) = d + 1 := by
  induction d with
  | zero => rcases t with _ | t <;> simp [ht]
  | succ d ih =>
    have hlast : γ (t + d + 1) = false := hd (t + d + 1) (by omega) (by omega)
    rw [show t + (d + 1) = (t + d) + 1 by omega, actuatorAoi_succ]
    simp only [hlast, Bool.false_eq_true, ↓reduceIte, ih fun r h1 h2 ↦ hd r h1 (by omega)]

private lemma appliedControl_of_no_downlink (P : LinearPlant) (buf₀ : Fin P.v → Fin P.m → ℝ)
    (xhat : ℕ → Fin P.n → ℝ) (γ : ℕ → Bool) {t j : ℕ}
    (ht : γ t = true) (hj : ∀ r, t < r → r ≤ t + j → γ r = false) :
    appliedControl P buf₀ xhat γ (t + j) = (P.Ktilde * P.phi ^ j) *ᵥ xhat t := by
  rw [appliedControl_eq P buf₀ xhat 2 γ ⟨t, Nat.le_add_right t j, ht⟩,
    actuatorAoi_add_of_no_rec_pub 2 γ ht hj]
  simp

/-- General wait-phase plant state expansion (`0 ≤ d`): whenever downlink succeeds at `t`
and no downlink occurs in `(t, t + d)`, `x (t + d)` is governed by `P.phi ^ d`, `P.A ^ d -
P.phi ^ d`, and the accumulated process noise. -/
theorem plantState_add_of_no_downlink (P : LinearPlant) (x₀ xs₀ xhat₀ : Fin P.n → ℝ)
    (buf₀ : Fin P.v → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ)
    (β γ : ℕ → Bool) (u : ℕ → Fin P.m → ℝ)
    (hu : ∀ k, u k = appliedControl P buf₀ (remoteEstimate P x₀ xs₀ xhat₀ u w v β) γ k)
    {t d : ℕ} (ht : γ t = true) (hd : ∀ r, t < r → r < t + d → γ r = false) :
    plantState P x₀ u w (t + d) =
      P.phi ^ d *ᵥ plantState P x₀ u w t +
        (P.A ^ d - P.phi ^ d) *ᵥ remoteError P x₀ xs₀ xhat₀ u w v β t +
        ∑ q ∈ Finset.range d, P.A ^ q *ᵥ w (t + d - 1 - q) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd' : ∀ r, t < r → r < t + d → γ r = false := fun r h1 h2 ↦ hd r h1 (by omega)
    have hu_td : u (t + d) = (P.Ktilde * P.phi ^ d) *ᵥ
        remoteEstimate P x₀ xs₀ xhat₀ u w v β t := by
      rw [hu (t + d)]
      exact appliedControl_of_no_downlink P buf₀ _ γ ht (fun r h1 h2 ↦ hd r h1 (by omega))
    have hxhat : remoteEstimate P x₀ xs₀ xhat₀ u w v β t =
        plantState P x₀ u w t - remoteError P x₀ xs₀ xhat₀ u w v β t := by
      rw [remoteError_def]; ext i; simp only [Pi.sub_apply]; ring
    rw [show t + (d + 1) = (t + d) + 1 by omega, plantState_succ, ih hd', hu_td, hxhat]
    have hBu : P.B *ᵥ ((P.Ktilde * P.phi ^ d) *ᵥ
        (plantState P x₀ u w t - remoteError P x₀ xs₀ xhat₀ u w v β t)) =
        (P.B * P.Ktilde * P.phi ^ d) *ᵥ plantState P x₀ u w t -
          (P.B * P.Ktilde * P.phi ^ d) *ᵥ remoteError P x₀ xs₀ xhat₀ u w v β t := by
      simp only [mulVec_sub, mulVec_mulVec, Matrix.mul_assoc]
    rw [mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec, hBu]
    have hAx : P.A * P.phi ^ d + P.B * P.Ktilde * P.phi ^ d = P.phi ^ (d + 1) := by
      rw [← Matrix.add_mul, ← LinearPlant.phi_def, pow_succ']
    have hAe : P.A * (P.A ^ d - P.phi ^ d) - P.B * P.Ktilde * P.phi ^ d =
        P.A ^ (d + 1) - P.phi ^ (d + 1) := by
      rw [Matrix.mul_sub, ← pow_succ', sub_sub, ← Matrix.add_mul, ← LinearPlant.phi_def,
        ← pow_succ']
    have hsum := mulVec_sum_range_shift P.A w t d
    calc (P.A * P.phi ^ d) *ᵥ plantState P x₀ u w t +
          (P.A * (P.A ^ d - P.phi ^ d)) *ᵥ remoteError P x₀ xs₀ xhat₀ u w v β t +
          P.A *ᵥ ∑ q ∈ Finset.range d, P.A ^ q *ᵥ w (t + d - 1 - q) +
          ((P.B * P.Ktilde * P.phi ^ d) *ᵥ plantState P x₀ u w t -
            (P.B * P.Ktilde * P.phi ^ d) *ᵥ remoteError P x₀ xs₀ xhat₀ u w v β t) +
          w (t + d)
        = (P.A * P.phi ^ d + P.B * P.Ktilde * P.phi ^ d) *ᵥ plantState P x₀ u w t +
            (P.A * (P.A ^ d - P.phi ^ d) - P.B * P.Ktilde * P.phi ^ d) *ᵥ
              remoteError P x₀ xs₀ xhat₀ u w v β t +
            (P.A *ᵥ ∑ q ∈ Finset.range d, P.A ^ q *ᵥ w (t + d - 1 - q) + w (t + d)) := by
          rw [add_mulVec, sub_mulVec]; ext a; simp only [Pi.add_apply, Pi.sub_apply]; ring
      _ = P.phi ^ (d + 1) *ᵥ plantState P x₀ u w t +
            (P.A ^ (d + 1) - P.phi ^ (d + 1)) *ᵥ remoteError P x₀ xs₀ xhat₀ u w v β t +
            ∑ q ∈ Finset.range (d + 1), P.A ^ q *ᵥ w (t + d + 1 - 1 - q) := by
          rw [hAx, hAe, hsum]

/-- Remote estimation error expansion from an uplink success at `s < t` with no intermediate
uplink successes in `(s, t)`. -/
theorem remoteError_of_uplink (P : LinearPlant) (x₀ xs₀ xhat₀ : Fin P.n → ℝ)
    (u : ℕ → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ) (β : ℕ → Bool)
    {s t : ℕ} (hst : s < t) (hs : β s = true) (hno : ∀ r, s < r → r < t → β r = false) :
    remoteError P x₀ xs₀ xhat₀ u w v β t =
      P.A ^ (t - s) *ᵥ sensorError P x₀ xs₀ u w v s +
        ∑ q ∈ Finset.range (t - s), P.A ^ q *ᵥ w (t - 1 - q) := by
  obtain ⟨c, rfl⟩ : ∃ c, t = s + (c + 1) := ⟨t - s - 1, by omega⟩
  rw [show s + (c + 1) - s = c + 1 by omega]
  induction c with
  | zero =>
    rw [show s + (0 + 1) = s + 1 by omega, remoteError_succ, hs]
    simp
  | succ c ih =>
    have hc : β (s + (c + 1)) = false := hno (s + (c + 1)) (by omega) (by omega)
    have ih' := ih (by omega) (fun r h1 h2 ↦ hno r h1 (by omega))
    rw [show s + (c + 1 + 1) = s + (c + 1) + 1 by omega, remoteError_succ, hc]
    simp only [Bool.false_eq_true, ↓reduceIte, ih', mulVec_add, mulVec_mulVec, ← pow_succ']
    have hsum := mulVec_sum_range_shift P.A w s (c + 1)
    simpa only [add_assoc] using
      congrArg (P.A ^ (c + 1 + 1) *ᵥ sensorError P x₀ xs₀ u w v s + ·) hsum

/-- General-$v_i$ cycle reset identity: whenever downlink succeeds at `t` after an uplink
success at `s < t` (with no uplink in `(s, t)`) and no downlink occurs in `(t, t + P.v)`,
the plant state at `t + P.v` resets purely in terms of `sensorError ... s` and process noise. -/
theorem plantState_reset_of_downlink (P : LinearPlant) (x₀ xs₀ xhat₀ : Fin P.n → ℝ)
    (buf₀ : Fin P.v → Fin P.m → ℝ) (w : ℕ → Fin P.n → ℝ) (v : ℕ → Fin P.p → ℝ)
    (β γ : ℕ → Bool) (u : ℕ → Fin P.m → ℝ)
    (hu : ∀ k, u k = appliedControl P buf₀ (remoteEstimate P x₀ xs₀ xhat₀ u w v β) γ k)
    {s t k : ℕ} (hst : s < t) (hs : β s = true) (hno_β : ∀ r, s < r → r < t → β r = false)
    (ht : γ t = true) (hk : t + P.v ≤ k) (hno_γ : ∀ r, t < r → r < k → γ r = false) :
    plantState P x₀ u w k =
      P.A ^ (k - s) *ᵥ sensorError P x₀ xs₀ u w v s +
        ∑ q ∈ Finset.range (k - s), P.A ^ q *ᵥ w (k - 1 - q) := by
  let d : ℕ := k - t
  have hkd : k = t + d := by omega
  have hdv : P.v ≤ d := by omega
  rw [hkd]
  have hwait := plantState_add_of_no_downlink P x₀ xs₀ xhat₀ buf₀ w v β γ u hu ht
    (fun r h1 h2 ↦ hno_γ r h1 (hkd ▸ h2))
  have hnil : P.phi ^ d = 0 := P.phi_pow_eq_zero_of_le hdv
  rw [hwait, hnil, zero_mulVec, zero_add, sub_zero, remoteError_of_uplink P x₀ xs₀ xhat₀ u w v β
    hst hs hno_β, mulVec_add, mulVec_mulVec, ← pow_add,
    show d + (t - s) = t + d - s by omega]
  have hsum_split : P.A ^ d *ᵥ (∑ q ∈ Finset.range (t - s), P.A ^ q *ᵥ w (t - 1 - q)) +
      ∑ q ∈ Finset.range d, P.A ^ q *ᵥ w (t + d - 1 - q) =
      ∑ q ∈ Finset.range (t + d - s), P.A ^ q *ᵥ w (t + d - 1 - q) := by
    rw [Matrix.mulVec_sum, show t + d - s = d + (t - s) by omega, Finset.sum_range_add,
      add_comm (∑ q ∈ Finset.range d, _)]
    congr 1
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq_lt : q < t - s := Finset.mem_range.mp hq
    rw [mulVec_mulVec, ← pow_add, show t + d - 1 - (d + q) = t - 1 - q by omega]
  rw [add_assoc, hsum_split]

end Papers.arxiv_2109_12562
