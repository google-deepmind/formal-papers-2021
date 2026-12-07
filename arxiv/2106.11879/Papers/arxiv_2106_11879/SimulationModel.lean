module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Cohen, Amit Daniely, Yoel Drori, Tomer
   Koren, Mariano Schain, "Asynchronous Stochastic Optimization Robust to Arbitrary Delays",
   arXiv:2106.11879v1, https://arxiv.org/abs/2106.11879. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11879.NonconvexModel
public import Mathlib.Logic.Relation

/-!
# Simulation and Multi-Worker Parameter-Server Models

Core state machines, schedule predicates, and operational definitions for the asynchronous
simulation environment (`\cref{sec:exp_detail}`) and the parameter-server worker protocol
(`\cref{S:efficient}`) in *Asynchronous Stochastic Optimization Robust to Arbitrary Delays*
(`arXiv:2106.11879v2`).

## Main declarations

* `Papers.arxiv_2106_11879.ValidSchedule`, `Papers.arxiv_2106_11879.scheduleReadStage`,
  `Papers.arxiv_2106_11879.scheduleDelay`, `Papers.arxiv_2106_11879.scheduleBatchPos`,
  `Papers.arxiv_2106_11879.asyncTraj`, `Papers.arxiv_2106_11879.pickyApply`,
  `Papers.arxiv_2106_11879.sgdApply`.
* `Papers.arxiv_2106_11879.SimGenPhase`, `Papers.arxiv_2106_11879.SimGenState`,
  `Papers.arxiv_2106_11879.simGenInit`, `Papers.arxiv_2106_11879.SimGenStep`,
  `Papers.arxiv_2106_11879.sortLex`: worker/master model for `\cref{alg:simgen}` and
  `\cref{alg:simgenmaster}`.
* `Papers.arxiv_2106_11879.SimAsyncState`, `Papers.arxiv_2106_11879.simInitState`,
  `Papers.arxiv_2106_11879.simLoop`, `Papers.arxiv_2106_11879.simComplete`,
  `Papers.arxiv_2106_11879.simCompleteTrajectory`: sequential simulator `\cref{alg:simgalg}` and
  its completed trajectory-logging version.
* `Papers.arxiv_2106_11879.WorkerPhase`, `Papers.arxiv_2106_11879.ClusterState`,
  `Papers.arxiv_2106_11879.clusterInit`, `Papers.arxiv_2106_11879.ClusterStep`,
  `Papers.arxiv_2106_11879.WorkerOp`, `Papers.arxiv_2106_11879.schedEventDelays`,
  `Papers.arxiv_2106_11879.execWorkerSched`: parameter-server multi-worker Picky SGD model
  (`\cref{alg:sgd-with-delays-worker}`).

## Source correspondence

* `supplementary_neurips.tex`, `` and ``:
  `SimGenPhase`, `SimGenState`, `SimGenStep`, `sortLex`.
* `supplementary_neurips.tex`, ``: `SimAsyncState`, `simLoop`, `simComplete`,
  `simCompleteTrajectory`.
* `supplementary_neurips.tex`, ``: `WorkerPhase`,
  `ClusterState`, `ClusterStep`, `WorkerOp`, `execWorkerSched`.

## Formalization Notes

* `` (`supplementary_neurips.tex:518-530`) omits the final catch-up flush
  `while S < T` after the `for [r, w] in Q` loop; `simComplete` and `simCompleteTrajectory`
  append that flush (`Q.length - st.stage` steps) to compute the final state `X_T`.
-/

@[expose] public section

namespace Papers.arxiv_2106_11879

section ScheduleDefinitions

/-- Lexicographical non-strict order on `(r, w) : ℕ × ℕ`. -/
def lexLe (a b : ℕ × ℕ) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

/-- Strict lexicographical order on `(r, w) : ℕ × ℕ`. -/
def lexLt (a b : ℕ × ℕ) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- Decidable instance for `lexLe`. -/
instance instDecidableRelLexLe : DecidableRel lexLe :=
  fun a b ↦ inferInstanceAs (Decidable (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)))

/-- Decidable instance for `lexLt`. -/
instance instDecidableRelLexLt : DecidableRel lexLt :=
  fun a b ↦ inferInstanceAs (Decidable (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)))

/-- A valid delay schedule of horizon `T`: lexicographically sorted pairs
`(r, w)` with `r ≤ w` whose write stages `w` form a permutation of `{0, ..., T - 1}`. -/
def ValidSchedule (T : ℕ) (Q : List (ℕ × ℕ)) : Prop :=
  Q.Pairwise lexLe ∧ (∀ p ∈ Q, p.1 ≤ p.2) ∧ (Q.map Prod.snd).Perm (List.range T)

/-- Unfolding characterization of `ValidSchedule`. -/
theorem validSchedule_iff (T : ℕ) (Q : List (ℕ × ℕ)) :
    ValidSchedule T Q ↔
      Q.Pairwise lexLe ∧ (∀ p ∈ Q, p.1 ≤ p.2) ∧ (Q.map Prod.snd).Perm (List.range T) := Iff.rfl

/-- Length of a valid schedule of horizon `T`. -/
theorem ValidSchedule.length_eq {T : ℕ} {Q : List (ℕ × ℕ)} (hQ : ValidSchedule T Q) :
    Q.length = T := by simpa using hQ.2.2.length_eq

/-- Write stages `w` in a valid schedule are pairwise distinct. -/
theorem ValidSchedule.snd_nodup {T : ℕ} {Q : List (ℕ × ℕ)} (hQ : ValidSchedule T Q) :
    (Q.map Prod.snd).Nodup := hQ.2.2.nodup_iff.mpr List.nodup_range

/-- Pairs in a valid schedule are pairwise distinct. -/
theorem ValidSchedule.nodup {T : ℕ} {Q : List (ℕ × ℕ)} (hQ : ValidSchedule T Q) : Q.Nodup :=
  List.Nodup.of_map Prod.snd hQ.snd_nodup

/-- Every write stage in `ValidSchedule T Q` satisfies `p.2 < T`. -/
theorem ValidSchedule.snd_lt {T : ℕ} {Q : List (ℕ × ℕ)} (hQ : ValidSchedule T Q) {p : ℕ × ℕ}
    (hp : p ∈ Q) : p.2 < T :=
  List.mem_range.mp (hQ.2.2.mem_iff.mp (List.mem_map.mpr ⟨p, hp, rfl⟩))

/-- Every read stage in `ValidSchedule T Q` satisfies `p.1 < T`. -/
theorem ValidSchedule.fst_lt {T : ℕ} {Q : List (ℕ × ℕ)} (hQ : ValidSchedule T Q) {p : ℕ × ℕ}
    (hp : p ∈ Q) : p.1 < T := Nat.lt_of_le_of_lt (hQ.2.1 p hp) (hQ.snd_lt hp)

/-- First coordinates along a valid schedule are non-decreasing. -/
theorem ValidSchedule.pairwise_fst_le {T : ℕ} {Q : List (ℕ × ℕ)} (hQ : ValidSchedule T Q) :
    Q.Pairwise (fun a b ↦ a.1 ≤ b.1) :=
  hQ.1.imp fun {a b} hab ↦ by rcases hab with hlt | ⟨heq, _⟩ <;> [exact hlt.le; exact heq.le]

/-- Valid schedules are strictly lexicographically ordered because write stages are distinct. -/
theorem ValidSchedule.pairwise_lexLt {T : ℕ} {Q : List (ℕ × ℕ)} (hQ : ValidSchedule T Q) :
    Q.Pairwise lexLt := by
  have hnodup := hQ.snd_nodup; have hpair := hQ.1; clear hQ
  induction Q with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.nodup_cons, List.pairwise_cons] at hnodup hpair ⊢
      refine ⟨fun b hb ↦ ?_, ih hnodup.2 hpair.2⟩
      rcases hpair.1 b hb with hlt | ⟨heq, hle⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, lt_of_le_of_ne hle fun h ↦ hnodup.1 (List.mem_map.mpr ⟨b, hb, h.symm⟩)⟩

/-- Every stage `w < T` appears as a write stage in `ValidSchedule T Q`. -/
theorem ValidSchedule.exists_mem_snd {T : ℕ} {Q : List (ℕ × ℕ)} (hQ : ValidSchedule T Q)
    {w : ℕ} (hw : w < T) : ∃ r, (r, w) ∈ Q := by
  rcases List.mem_map.mp (hQ.2.2.mem_iff.mpr (List.mem_range.mpr hw)) with ⟨p, hp, rfl⟩
  exact ⟨p.1, hp⟩

private lemma nodup_snd_unique {Q : List (ℕ × ℕ)} (hnodup : (Q.map Prod.snd).Nodup)
    {r₁ r₂ w : ℕ} (h₁ : (r₁, w) ∈ Q) (h₂ : (r₂, w) ∈ Q) : r₁ = r₂ := by
  induction Q with
  | nil => simp at h₁
  | cons p rest ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
      rcases List.mem_cons.mp h₁ with rfl | h₁'
      · rcases List.mem_cons.mp h₂ with h2 | h₂'
        · exact (congrArg Prod.fst h2).symm
        · exact absurd ⟨(r₂, w), h₂', rfl⟩ hnodup.1
      · rcases List.mem_cons.mp h₂ with rfl | h₂'
        · exact absurd ⟨(r₁, w), h₁', rfl⟩ hnodup.1
        · exact ih hnodup.2 h₁' h₂'

/-- Read stage `r` associated with write stage `w` in `Q` is unique. -/
theorem ValidSchedule.unique_fst {T : ℕ} {Q : List (ℕ × ℕ)} (hQ : ValidSchedule T Q)
    {r₁ r₂ w : ℕ} (h₁ : (r₁, w) ∈ Q) (h₂ : (r₂, w) ∈ Q) : r₁ = r₂ :=
  nodup_snd_unique hQ.snd_nodup h₁ h₂

/-- Read stage `r(w)` recorded in `Q` for write stage `w` (defaults to `w` outside `Q`). -/
def scheduleReadStage (Q : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
  match Q.find? (fun p ↦ p.2 == w) with | some p => p.1 | none => w

/-- Delay `d_w = w - r(w)` induced by schedule `Q`. -/
def scheduleDelay (Q : List (ℕ × ℕ)) (w : ℕ) : ℕ := w - scheduleReadStage Q w

/-- Position of write stage `w` in the sorted schedule `Q`. -/
def scheduleBatchPos (Q : List (ℕ × ℕ)) (w : ℕ) : ℕ := Q.findIdx (fun p ↦ p.2 == w)

/-- Unconditional causality `scheduleDelay Q w ≤ w`. -/
theorem scheduleDelay_le (Q : List (ℕ × ℕ)) (w : ℕ) : scheduleDelay Q w ≤ w :=
  Nat.sub_le w (scheduleReadStage Q w)

/-- In a valid schedule, `scheduleReadStage Q w ≤ w` for every `w : ℕ`. -/
theorem ValidSchedule.scheduleReadStage_le {T : ℕ} {Q : List (ℕ × ℕ)} (hQ : ValidSchedule T Q)
    (w : ℕ) : scheduleReadStage Q w ≤ w := by
  unfold scheduleReadStage; cases hfind : Q.find? (fun p ↦ p.2 == w) with
  | none => exact le_rfl
  | some p =>
      have hp_eq : p.2 = w := by simpa using List.find?_some hfind
      rw [← hp_eq]; exact hQ.2.1 p (List.mem_of_find?_eq_some hfind)

/-- In a valid schedule, if `(r, w) ∈ Q` then `scheduleReadStage Q w = r`. -/
theorem ValidSchedule.scheduleReadStage_eq_of_mem {T : ℕ} {Q : List (ℕ × ℕ)}
    (hQ : ValidSchedule T Q) {r w : ℕ} (hmem : (r, w) ∈ Q) : scheduleReadStage Q w = r := by
  unfold scheduleReadStage; cases hfind : Q.find? (fun p ↦ p.2 == w) with
  | none => have h := List.find?_eq_none.mp hfind (r, w) hmem; simp at h
  | some p =>
      have hp_eq : p.2 = w := by simpa using List.find?_some hfind
      exact hQ.unique_fst (by rw [← hp_eq]; exact List.mem_of_find?_eq_some hfind) hmem

/-- In a valid schedule, `scheduleBatchPos Q w < Q.length` for every `w < T`. -/
theorem ValidSchedule.scheduleBatchPos_lt {T : ℕ} {Q : List (ℕ × ℕ)} (hQ : ValidSchedule T Q)
    {w : ℕ} (hw : w < T) : scheduleBatchPos Q w < Q.length := by
  rcases hQ.exists_mem_snd hw with ⟨r, hr⟩
  exact List.findIdx_lt_length_of_exists ⟨(r, w), hr, by simp⟩

private lemma findIdx_append_eq {l rest : List (ℕ × ℕ)} {r w : ℕ} (hnone : ∀ p ∈ l, p.2 ≠ w) :
    (l ++ (r, w) :: rest).findIdx (fun p ↦ p.2 == w) = l.length := by
  induction l with
  | nil => simp [List.findIdx_cons]
  | cons a tl ih =>
      simp only [List.cons_append, List.findIdx_cons, beq_false_of_ne (hnone a (by simp))]
      simp [ih (fun p hp ↦ hnone p (by simp [hp]))]

/-- In a valid schedule, if `Q = seen ++ (r, w) :: rest` then `scheduleBatchPos Q w = seen.length`.
-/
theorem ValidSchedule.scheduleBatchPos_of_split {T : ℕ} {Q seen rest : List (ℕ × ℕ)}
    (hQ : ValidSchedule T Q) {r w : ℕ} (hsplit : Q = seen ++ (r, w) :: rest) :
    scheduleBatchPos Q w = seen.length := by
  have hnodup := hQ.snd_nodup
  rw [hsplit, List.map_append, List.map_cons, List.nodup_append] at hnodup
  unfold scheduleBatchPos; rw [hsplit]
  exact findIdx_append_eq fun p hp ↦ hnodup.2.2 p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩) w (by simp)

/-- Abstract asynchronous optimization trajectory. -/
def asyncTraj {E G : Type*} (x₀ : E) (r : ℕ → ℕ) (gradOracle : ℕ → E → G)
    (algApply : E → G → E → E) : ℕ → E
  | 0 => x₀
  | w + 1 =>
      let xw := asyncTraj x₀ r gradOracle algApply w
      let xrw := asyncTraj x₀ r gradOracle algApply (min (r w) w)
      algApply xw (gradOracle w xrw) xrw
termination_by w => w
decreasing_by · exact Nat.lt_succ_self w
              · exact Nat.lt_succ_of_le (Nat.min_le_right _ _)

/-- Unfolding of `asyncTraj` at `0`. -/
@[simp, grind =]
theorem asyncTraj_zero {E G : Type*} (x₀ : E) (r : ℕ → ℕ) (gradOracle : ℕ → E → G)
    (algApply : E → G → E → E) : asyncTraj x₀ r gradOracle algApply 0 = x₀ := by rw [asyncTraj]

/-- Step recurrence of `asyncTraj` when `r w ≤ w`. -/
theorem asyncTraj_succ {E G : Type*} (x₀ : E) (r : ℕ → ℕ) (gradOracle : ℕ → E → G)
    (algApply : E → G → E → E) {w : ℕ} (hr : r w ≤ w) :
    asyncTraj x₀ r gradOracle algApply (w + 1) = algApply (asyncTraj x₀ r gradOracle algApply w)
      (gradOracle w (asyncTraj x₀ r gradOracle algApply (r w)))
      (asyncTraj x₀ r gradOracle algApply (r w)) := by
  conv_lhs => rw [asyncTraj]; simp [Nat.min_eq_left hr]

/-- Picky SGD step operator as an `algApply` rule. -/
noncomputable def pickyApply {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (β ε η : ℝ) (x g xRef : E) : E := if ‖x - xRef‖ ≤ ε / (2 * β) then x - η • g else x

/-- Defining formula for `pickyApply`. -/
@[simp, grind =]
theorem pickyApply_apply {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (β ε η : ℝ) (x g xRef : E) :
    pickyApply β ε η x g xRef = if ‖x - xRef‖ ≤ ε / (2 * β) then x - η • g else x := rfl

/-- Standard delayed SGD step operator as an `algApply` rule. -/
def sgdApply {E : Type*} [Sub E] [SMul ℝ E] (η : ℝ) (x g _ : E) : E := x - η • g

/-- Defining formula for `sgdApply`. -/
@[simp, grind =]
theorem sgdApply_apply {E : Type*} [Sub E] [SMul ℝ E] (η : ℝ) (x g xRef : E) :
    sgdApply η x g xRef = x - η • g := rfl

end ScheduleDefinitions

section SimGenModels

/-- Local worker phase in the asynchronous schedule generator. -/
inductive SimGenPhase | idle | readingStage | computing (r : ℕ) | appending (r w : ℕ)
  deriving DecidableEq

/-- Shared state of the asynchronous schedule generator with `n` workers. -/
structure SimGenState (n : ℕ) where
  /-- Current shared stage counter `S`. -/
  stage : ℕ
  /-- Accumulated schedule pairs `(r, w)` appended by workers. -/
  queue : List (ℕ × ℕ)
  /-- Remaining task count `T` to claim. -/
  tasks : ℕ
  /-- Local phase of each worker `k : Fin n`. -/
  workers : Fin n → SimGenPhase

/-- Initial state of the asynchronous schedule generator for `n` workers and `T` steps. -/
def simGenInit (n T : ℕ) : SimGenState n :=
  { stage := 0, queue := [], tasks := T, workers := fun _ ↦ .idle }

@[simp, grind =]
theorem simGenInit_stage (n T : ℕ) : (simGenInit n T).stage = 0 := rfl

@[simp, grind =]
theorem simGenInit_queue (n T : ℕ) : (simGenInit n T).queue = [] := rfl

@[simp, grind =]
theorem simGenInit_tasks (n T : ℕ) : (simGenInit n T).tasks = T := rfl

@[simp, grind =]
theorem simGenInit_workers (n T : ℕ) (k : Fin n) : (simGenInit n T).workers k = .idle := rfl

/-- Atomic transitions of worker `k` in the asynchronous schedule generator. -/
inductive SimGenStep (n : ℕ) : SimGenState n → SimGenState n → Prop
  | claimTask (st : SimGenState n) (k : Fin n) : st.workers k = .idle → 0 < st.tasks →
      SimGenStep n st { st with tasks := st.tasks - 1
                                workers := Function.update st.workers k .readingStage }
  | readStage (st : SimGenState n) (k : Fin n) : st.workers k = .readingStage →
      SimGenStep n st { st with workers := Function.update st.workers k (.computing st.stage) }
  | writeStage (st : SimGenState n) (k : Fin n) (r : ℕ) : st.workers k = .computing r →
      SimGenStep n st { st with stage := st.stage + 1
                                workers := Function.update st.workers k (.appending r st.stage) }
  | appendPair (st : SimGenState n) (k : Fin n) (r w : ℕ) : st.workers k = .appending r w →
      SimGenStep n st { st with queue := st.queue ++ [(r, w)]
                                workers := Function.update st.workers k .idle }

/-- Insertion helper for lexicographical sorting. -/
def insertLex (a : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [a] | b :: bs => if decide (lexLe a b) then a :: b :: bs else b :: insertLex a bs

@[simp, grind =]
theorem insertLex_nil (a : ℕ × ℕ) : insertLex a [] = [a] := rfl

@[simp, grind =]
theorem insertLex_cons (a b : ℕ × ℕ) (bs : List (ℕ × ℕ)) :
    insertLex a (b :: bs) = if decide (lexLe a b) then a :: b :: bs else b :: insertLex a bs := rfl

/-- Lexicographical sorting of a schedule pair list. -/
def sortLex : List (ℕ × ℕ) → List (ℕ × ℕ) | [] => [] | a :: as => insertLex a (sortLex as)

@[simp, grind =]
theorem sortLex_nil : sortLex [] = [] := rfl

@[simp, grind =]
theorem sortLex_cons (a : ℕ × ℕ) (as : List (ℕ × ℕ)) :
    sortLex (a :: as) = insertLex a (sortLex as) := rfl

end SimGenModels

section SimulateAsyncModels

/-- State maintained by the sequential single-machine simulator. -/
structure SimAsyncState (E G : Type*) where
  /-- Current sequential write stage `S`. -/
  stage : ℕ
  /-- Map `G[(r, w)] = (g, x)` storing the gradient `g` computed at stage `r` and state `x`. -/
  gradients : ℕ × ℕ → Option (G × E)
  /-- Map `F[w] = r` recording the read stage `r` for write stage `w`. -/
  applyStage : ℕ → Option ℕ
  /-- Current simulated parameter state `X`. -/
  state : E

/-- Initial state of the sequential simulator (`S ← 0`, `G ← {}`, `F ← {}`, `X ← x₀`). -/
def simInitState {E G : Type*} (x₀ : E) : SimAsyncState E G :=
  { stage := 0, gradients := fun _ ↦ none, applyStage := fun _ ↦ none, state := x₀ }

@[simp, grind =]
theorem simInitState_stage {E G : Type*} (x₀ : E) : (simInitState (G := G) x₀).stage = 0 := rfl

@[simp, grind =]
theorem simInitState_gradients {E G : Type*} (x₀ : E) (p : ℕ × ℕ) :
    (simInitState (G := G) x₀).gradients p = none := rfl

@[simp, grind =]
theorem simInitState_applyStage {E G : Type*} (x₀ : E) (w : ℕ) :
    (simInitState (G := G) x₀).applyStage w = none := rfl

@[simp, grind =]
theorem simInitState_state {E G : Type*} (x₀ : E) : (simInitState (G := G) x₀).state = x₀ := rfl

/-- One iteration of the simulator catch-up `while S < r` loop. -/
def simCatchUpOne {E G : Type*} (algApply : E → G → E → E) (st : SimAsyncState E G) :
    Option (SimAsyncState E G) :=
  match st.applyStage st.stage with
  | none => none
  | some r' => match st.gradients (r', st.stage) with
      | none => none
      | some (g, x) => some { st with state := algApply st.state g x, stage := st.stage + 1 }

/-- Defining formula for `simCatchUpOne`. -/
theorem simCatchUpOne_def {E G : Type*} (algApply : E → G → E → E) (st : SimAsyncState E G) :
    simCatchUpOne algApply st =
      match st.applyStage st.stage with
      | none => none
      | some r' => match st.gradients (r', st.stage) with
          | none => none
          | some (g, x) =>
              some { st with state := algApply st.state g x, stage := st.stage + 1 } := rfl

/-- Fixed-count iteration of `simCatchUpOne` (`k = r - st.stage` models `while S < r`). -/
def simCatchUpSteps {E G : Type*} (algApply : E → G → E → E) :
    ℕ → SimAsyncState E G → Option (SimAsyncState E G)
  | 0, st => some st
  | k + 1, st => match simCatchUpOne algApply st with
      | none => none | some st' => simCatchUpSteps algApply k st'

@[simp, grind =]
theorem simCatchUpSteps_zero {E G : Type*} (algApply : E → G → E → E) (st : SimAsyncState E G) :
    simCatchUpSteps algApply 0 st = some st := rfl

@[simp, grind =]
theorem simCatchUpSteps_succ {E G : Type*} (algApply : E → G → E → E)
    (k : ℕ) (st : SimAsyncState E G) :
    simCatchUpSteps algApply (k + 1) st = match simCatchUpOne algApply st with
      | none => none | some st' => simCatchUpSteps algApply k st' := rfl

/-- Body of `for [r, w] in Q` in the sequential simulator given batch `b`. -/
def simStep {E G B : Type*} (algApply : E → G → E → E) (gradFn : B → E → G)
    (st : SimAsyncState E G) (item : B × ℕ × ℕ) : Option (SimAsyncState E G) :=
  let (b, r, w) := item
  let st1 := { st with applyStage := fun k ↦ if k = w then some r else st.applyStage k }
  match simCatchUpSteps algApply (r - st1.stage) st1 with
  | none => none
  | some st2 =>
      let g := some (gradFn b st2.state, st2.state)
      some { st2 with gradients := fun p ↦ if p = (st2.stage, w) then g else st2.gradients p }

/-- Defining formula for `simStep`. -/
theorem simStep_def {E G B : Type*} (algApply : E → G → E → E) (gradFn : B → E → G)
    (st : SimAsyncState E G) (b : B) (r w : ℕ) :
    simStep algApply gradFn st (b, r, w) =
      let st1 := { st with applyStage := fun k ↦ if k = w then some r else st.applyStage k }
      match simCatchUpSteps algApply (r - st1.stage) st1 with
      | none => none
      | some st2 =>
          let g := some (gradFn b st2.state, st2.state)
          some { st2 with gradients :=
            fun p ↦ if p = (st2.stage, w) then g else st2.gradients p } := rfl

/-- Sequential simulator loop processing pairs of `Q` with batches `batches idx`. -/
def simLoopAux {E G B : Type*} (algApply : E → G → E → E) (gradFn : B → E → G)
    (batches : ℕ → B) : ℕ → List (ℕ × ℕ) → SimAsyncState E G → Option (SimAsyncState E G)
  | _, [], st => some st
  | idx, (r, w) :: rest, st => match simStep algApply gradFn st (batches idx, r, w) with
      | none => none | some st' => simLoopAux algApply gradFn batches (idx + 1) rest st'

@[simp, grind =]
theorem simLoopAux_nil {E G B : Type*} (algApply : E → G → E → E) (gradFn : B → E → G)
    (batches : ℕ → B) (idx : ℕ) (st : SimAsyncState E G) :
    simLoopAux algApply gradFn batches idx [] st = some st := rfl

@[simp, grind =]
theorem simLoopAux_cons {E G B : Type*} (algApply : E → G → E → E) (gradFn : B → E → G)
    (batches : ℕ → B) (idx r w : ℕ) (rest : List (ℕ × ℕ)) (st : SimAsyncState E G) :
    simLoopAux algApply gradFn batches idx ((r, w) :: rest) st =
      match simStep algApply gradFn st (batches idx, r, w) with
      | none => none | some st' => simLoopAux algApply gradFn batches (idx + 1) rest st' := rfl

/-- The `for [r, w] in Q` phase of the sequential simulator starting from `simInitState x₀`. -/
def simLoop {E G B : Type*} (algApply : E → G → E → E) (gradFn : B → E → G)
    (x₀ : E) (batches : ℕ → B) (Q : List (ℕ × ℕ)) : Option (SimAsyncState E G) :=
  simLoopAux algApply gradFn batches 0 Q (simInitState x₀)

/-- Defining formula for `simLoop`. -/
theorem simLoop_def {E G B : Type*} (algApply : E → G → E → E) (gradFn : B → E → G)
    (x₀ : E) (batches : ℕ → B) (Q : List (ℕ × ℕ)) :
    simLoop algApply gradFn x₀ batches Q =
      simLoopAux algApply gradFn batches 0 Q (simInitState x₀) := rfl

/-- Completed sequential simulator appending the final catch-up flush `while S < Q.length`. -/
def simComplete {E G B : Type*} (algApply : E → G → E → E) (gradFn : B → E → G)
    (x₀ : E) (batches : ℕ → B) (Q : List (ℕ × ℕ)) : Option (SimAsyncState E G) :=
  match simLoop algApply gradFn x₀ batches Q with
  | none => none | some st => simCatchUpSteps algApply (Q.length - st.stage) st

/-- Defining formula for `simComplete`. -/
theorem simComplete_def {E G B : Type*} (algApply : E → G → E → E) (gradFn : B → E → G)
    (x₀ : E) (batches : ℕ → B) (Q : List (ℕ × ℕ)) :
    simComplete algApply gradFn x₀ batches Q =
      match simLoop algApply gradFn x₀ batches Q with
      | none => none | some st => simCatchUpSteps algApply (Q.length - st.stage) st := rfl

/-- Trajectory-logging catch-up loop recording each newly produced iterate `X_{S+1}`. -/
def simCatchUpStepsTrace {E G : Type*} (algApply : E → G → E → E) :
    ℕ → SimAsyncState E G → List E → Option (SimAsyncState E G × List E)
  | 0, st, acc => some (st, acc)
  | k + 1, st, acc => match simCatchUpOne algApply st with
      | none => none | some st' => simCatchUpStepsTrace algApply k st' (acc ++ [st'.state])

@[simp, grind =]
theorem simCatchUpStepsTrace_zero {E G : Type*} (algApply : E → G → E → E)
    (st : SimAsyncState E G) (acc : List E) :
    simCatchUpStepsTrace algApply 0 st acc = some (st, acc) := rfl

@[simp, grind =]
theorem simCatchUpStepsTrace_succ {E G : Type*} (algApply : E → G → E → E)
    (k : ℕ) (st : SimAsyncState E G) (acc : List E) :
    simCatchUpStepsTrace algApply (k + 1) st acc = match simCatchUpOne algApply st with
      | none => none | some st' => simCatchUpStepsTrace algApply k st' (acc ++ [st'.state]) := rfl

/-- Trajectory-logging step matching `simStep`. -/
def simStepTrace {E G B : Type*} (algApply : E → G → E → E) (gradFn : B → E → G)
    (st : SimAsyncState E G) (acc : List E) (item : B × ℕ × ℕ) :
    Option (SimAsyncState E G × List E) :=
  let (b, r, w) := item
  let st1 := { st with applyStage := fun k ↦ if k = w then some r else st.applyStage k }
  match simCatchUpStepsTrace algApply (r - st1.stage) st1 acc with
  | none => none
  | some (st2, acc2) =>
      let g := some (gradFn b st2.state, st2.state)
      some ({ st2 with gradients := fun p ↦ if p = (st2.stage, w) then g else st2.gradients p },
        acc2)

/-- Defining formula for `simStepTrace`. -/
theorem simStepTrace_def {E G B : Type*} (algApply : E → G → E → E) (gradFn : B → E → G)
    (st : SimAsyncState E G) (acc : List E) (b : B) (r w : ℕ) :
    simStepTrace algApply gradFn st acc (b, r, w) =
      let st1 := { st with applyStage := fun k ↦ if k = w then some r else st.applyStage k }
      match simCatchUpStepsTrace algApply (r - st1.stage) st1 acc with
      | none => none
      | some (st2, acc2) =>
          let g := some (gradFn b st2.state, st2.state)
          some ({ st2 with gradients :=
            fun p ↦ if p = (st2.stage, w) then g else st2.gradients p }, acc2) := rfl

/-- Trajectory-logging loop matching `simLoopAux`. -/
def simLoopAuxTrace {E G B : Type*} (algApply : E → G → E → E) (gradFn : B → E → G)
    (batches : ℕ → B) :
    ℕ → List (ℕ × ℕ) → SimAsyncState E G → List E → Option (SimAsyncState E G × List E)
  | _, [], st, acc => some (st, acc)
  | idx, (r, w) :: rest, st, acc =>
      match simStepTrace algApply gradFn st acc (batches idx, r, w) with
      | none => none | some (st', acc') => simLoopAuxTrace algApply gradFn batches (idx + 1)
          rest st' acc'

@[simp, grind =]
theorem simLoopAuxTrace_nil {E G B : Type*} (algApply : E → G → E → E) (gradFn : B → E → G)
    (batches : ℕ → B) (idx : ℕ) (st : SimAsyncState E G) (acc : List E) :
    simLoopAuxTrace algApply gradFn batches idx [] st acc = some (st, acc) := rfl

@[simp, grind =]
theorem simLoopAuxTrace_cons {E G B : Type*} (algApply : E → G → E → E) (gradFn : B → E → G)
    (batches : ℕ → B) (idx r w : ℕ) (rest : List (ℕ × ℕ))
    (st : SimAsyncState E G) (acc : List E) :
    simLoopAuxTrace algApply gradFn batches idx ((r, w) :: rest) st acc =
      match simStepTrace algApply gradFn st acc (batches idx, r, w) with
      | none => none | some (st', acc') => simLoopAuxTrace algApply gradFn batches (idx + 1)
          rest st' acc' := rfl

/-- Completed sequential simulator returning both the final `SimAsyncState` and `[X_0, ..., X_T]`.
-/
def simCompleteTrajectory {E G B : Type*} (algApply : E → G → E → E) (gradFn : B → E → G)
    (x₀ : E) (batches : ℕ → B) (Q : List (ℕ × ℕ)) : Option (SimAsyncState E G × List E) :=
  match simLoopAuxTrace algApply gradFn batches 0 Q (simInitState x₀) [x₀] with
  | none => none | some (st, acc) => simCatchUpStepsTrace algApply (Q.length - st.stage) st acc

/-- Defining formula for `simCompleteTrajectory`. -/
theorem simCompleteTrajectory_def {E G B : Type*} (algApply : E → G → E → E)
    (gradFn : B → E → G) (x₀ : E) (batches : ℕ → B) (Q : List (ℕ × ℕ)) :
    simCompleteTrajectory algApply gradFn x₀ batches Q =
      match simLoopAuxTrace algApply gradFn batches 0 Q (simInitState x₀) [x₀] with
      | none => none
      | some (st, acc) => simCatchUpStepsTrace algApply (Q.length - st.stage) st acc := rfl

/-- Gradient oracle corresponding to stage `w` under schedule `Q` and batch stream `batches`. -/
def gradAtStage {E G B : Type*} (Q : List (ℕ × ℕ)) (gradFn : B → E → G)
    (batches : ℕ → B) (w : ℕ) (x : E) : G := gradFn (batches (scheduleBatchPos Q w)) x

@[simp, grind =]
theorem gradAtStage_apply {E G B : Type*} (Q : List (ℕ × ℕ)) (gradFn : B → E → G)
    (batches : ℕ → B) (w : ℕ) (x : E) :
    gradAtStage Q gradFn batches w x = gradFn (batches (scheduleBatchPos Q w)) x := rfl

end SimulateAsyncModels

section WorkerClusterModels

/-- Local worker phase in the multi-worker parameter-server protocol. -/
inductive WorkerPhase (E : Type*)
  | uninit | ready (localX : E) (readEv readCm : ℕ) | computed (localX grad : E) (readEv readCm : ℕ)

/-- Parameter-server cluster state for `n` workers. -/
structure ClusterState (E : Type*) (n : ℕ) where
  /-- Current parameter vector maintained on the parameter server. -/
  serverX : E
  /-- Local state of each worker machine `k : Fin n`. -/
  workers : Fin n → WorkerPhase E
  /-- Chronological log of worker check events `(readEventIdx, grad)`. -/
  events : List (ℕ × E)
  /-- Chronological log of accepted server update commits `(readCommitIdx, grad)`. -/
  commits : List (ℕ × E)

/-- Initial parameter-server cluster state at `x₀` with `n` uninitialized workers. -/
def clusterInit {E : Type*} (x₀ : E) (n : ℕ) : ClusterState E n :=
  { serverX := x₀, workers := fun _ ↦ .uninit, events := [], commits := [] }

@[simp, grind =]
theorem clusterInit_serverX {E : Type*} (x₀ : E) (n : ℕ) : (clusterInit x₀ n).serverX = x₀ := rfl

@[simp, grind =]
theorem clusterInit_workers {E : Type*} (x₀ : E) (n : ℕ) (k : Fin n) :
    (clusterInit x₀ n).workers k = .uninit := rfl

@[simp, grind =]
theorem clusterInit_events {E : Type*} (x₀ : E) (n : ℕ) : (clusterInit x₀ n).events = [] := rfl

@[simp, grind =]
theorem clusterInit_commits {E : Type*} (x₀ : E) (n : ℕ) : (clusterInit x₀ n).commits = [] := rfl

/-- Atomic transitions of worker `k` and parameter server. -/
inductive ClusterStep {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (β ε η : ℝ) (n : ℕ) : ClusterState E n → ClusterState E n → Prop
  | initQuery (st : ClusterState E n) (k : Fin n) : st.workers k = .uninit →
      ClusterStep β ε η n st { st with workers := (Function.update st.workers k
        (.ready st.serverX st.events.length st.commits.length)) }
  | computeGrad (st : ClusterState E n) (k : Fin n) (x g : E) (rEv rCm : ℕ) :
      st.workers k = .ready x rEv rCm → ClusterStep β ε η n st
        { st with workers := (Function.update st.workers k (.computed x g rEv rCm)) }
  | checkAccept (st : ClusterState E n) (k : Fin n) (x g : E) (rEv rCm : ℕ) :
      st.workers k = .computed x g rEv rCm → ‖x - st.serverX‖ ≤ ε / (2 * β) →
      ClusterStep β ε η n st
        { serverX := st.serverX - η • g, workers := (Function.update st.workers k
            (.ready (st.serverX - η • g) (st.events.length + 1) (st.commits.length + 1))),
          events := st.events ++ [(rEv, g)], commits := st.commits ++ [(rCm, g)] }
  | checkReject (st : ClusterState E n) (k : Fin n) (x g : E) (rEv rCm : ℕ) :
      st.workers k = .computed x g rEv rCm → ε / (2 * β) < ‖x - st.serverX‖ →
      ClusterStep β ε η n st
        { serverX := st.serverX, workers := (Function.update st.workers k
            (.ready st.serverX (st.events.length + 1) st.commits.length)),
          events := st.events ++ [(rEv, g)], commits := st.commits }

/-- Delay `t - r` induced by an execution log `log : List (ℕ × E)` (`0` past end of log). -/
def logDelay {E : Type*} (log : List (ℕ × E)) (t : ℕ) : ℕ :=
  match log[t]? with | some (r, _) => t - r | none => 0

/-- Defining formula for `logDelay`. -/
theorem logDelay_def {E : Type*} (log : List (ℕ × E)) (t : ℕ) :
    logDelay log t = match log[t]? with | some (r, _) => t - r | none => 0 := rfl

@[simp, grind =]
theorem logDelay_append_singleton_length {E : Type*} (log : List (ℕ × E)) (r : ℕ) (g : E) :
    logDelay (log ++ [(r, g)]) log.length = log.length - r := by
  simp [logDelay_def]

/-- Gradient vector at index `t` of an execution log `log : List (ℕ × E)`. -/
def logGrad {E : Type*} [Zero E] (log : List (ℕ × E)) (t : ℕ) : E :=
  match log[t]? with | some (_, g) => g | none => 0

/-- Defining formula for `logGrad`. -/
theorem logGrad_def {E : Type*} [Zero E] (log : List (ℕ × E)) (t : ℕ) :
    logGrad log t = match log[t]? with | some (_, g) => g | none => 0 := rfl

@[simp, grind =]
theorem logGrad_append_singleton_length {E : Type*} [Zero E] (log : List (ℕ × E)) (r : ℕ) (g : E) :
    logGrad (log ++ [(r, g)]) log.length = g := by
  simp [logGrad_def]

/-- Every delay induced by `logDelay` is causal (`≤ t`). -/
theorem logDelay_le {E : Type*} (log : List (ℕ × E)) (t : ℕ) : logDelay log t ≤ t := by
  unfold logDelay; cases log[t]? <;> [exact Nat.zero_le t; exact Nat.sub_le t _]

/-- Operations in an oblivious multi-worker schedule. -/
inductive WorkerOp (n : ℕ) | init (k : Fin n) | compute (k : Fin n) | check (k : Fin n)
  deriving DecidableEq

/-- Auxiliary delay extraction for an oblivious multi-worker schedule `sched`. -/
def schedEventDelaysAux (n : ℕ) :
    List (WorkerOp n) → ℕ → (Fin n → Option ℕ) → (ℕ → ℕ) → (ℕ → ℕ)
  | [], _, _, d => d
  | .init k :: rest, evCnt, rEvs, d =>
      schedEventDelaysAux n rest evCnt (Function.update rEvs k (some evCnt)) d
  | .compute _ :: rest, evCnt, rEvs, d => schedEventDelaysAux n rest evCnt rEvs d
  | .check k :: rest, evCnt, rEvs, d =>
      let d' := fun t ↦ if t = evCnt then evCnt - (rEvs k).getD evCnt else d t
      schedEventDelaysAux n rest (evCnt + 1) (Function.update rEvs k (some (evCnt + 1))) d'

@[simp, grind =]
theorem schedEventDelaysAux_nil (n evCnt : ℕ) (rEvs : Fin n → Option ℕ) (d : ℕ → ℕ) :
    schedEventDelaysAux n [] evCnt rEvs d = d := rfl

@[simp, grind =]
theorem schedEventDelaysAux_init (n : ℕ) (k : Fin n) (rest : List (WorkerOp n))
    (evCnt : ℕ) (rEvs : Fin n → Option ℕ) (d : ℕ → ℕ) :
    schedEventDelaysAux n (.init k :: rest) evCnt rEvs d =
      schedEventDelaysAux n rest evCnt (Function.update rEvs k (some evCnt)) d := rfl

@[simp, grind =]
theorem schedEventDelaysAux_compute (n : ℕ) (k : Fin n) (rest : List (WorkerOp n))
    (evCnt : ℕ) (rEvs : Fin n → Option ℕ) (d : ℕ → ℕ) :
    schedEventDelaysAux n (.compute k :: rest) evCnt rEvs d =
      schedEventDelaysAux n rest evCnt rEvs d := rfl

@[simp, grind =]
theorem schedEventDelaysAux_check (n : ℕ) (k : Fin n) (rest : List (WorkerOp n))
    (evCnt : ℕ) (rEvs : Fin n → Option ℕ) (d : ℕ → ℕ) :
    schedEventDelaysAux n (.check k :: rest) evCnt rEvs d =
      schedEventDelaysAux n rest (evCnt + 1) (Function.update rEvs k (some (evCnt + 1)))
        (fun t ↦ if t = evCnt then evCnt - (rEvs k).getD evCnt else d t) := rfl

/-- Deterministic event-indexed delay sequence `d_t = t - r_t` induced by an oblivious schedule
`sched` (independent of `E`, `β`, `ε`, `η`, `x₀`, and gradient values). -/
def schedEventDelays (n : ℕ) (sched : List (WorkerOp n)) : ℕ → ℕ :=
  schedEventDelaysAux n sched 0 (fun _ ↦ none) (fun _ ↦ 0)

/-- Number of `.check` events in a worker schedule `sched`. -/
def schedNumChecks {n : ℕ} (sched : List (WorkerOp n)) : ℕ :=
  sched.countP (fun op ↦ match op with | .check _ => true | _ => false)

@[simp, grind =]
theorem schedNumChecks_nil {n : ℕ} : schedNumChecks ([] : List (WorkerOp n)) = 0 := rfl

@[simp, grind =]
theorem schedNumChecks_cons_init {n : ℕ} (k : Fin n) (rest : List (WorkerOp n)) :
    schedNumChecks (.init k :: rest) = schedNumChecks rest := rfl

@[simp, grind =]
theorem schedNumChecks_cons_compute {n : ℕ} (k : Fin n) (rest : List (WorkerOp n)) :
    schedNumChecks (.compute k :: rest) = schedNumChecks rest := rfl

@[simp, grind =]
theorem schedNumChecks_cons_check {n : ℕ} (k : Fin n) (rest : List (WorkerOp n)) :
    schedNumChecks (.check k :: rest) = schedNumChecks rest + 1 := by
  simp [schedNumChecks]

/-- Parameter-server and worker update for a `.check` operation. -/
noncomputable def clusterCheckUpdate {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (β ε η : ℝ) {n : ℕ} (st : ClusterState E n) (k : Fin n) (x g : E) (rEv rCm : ℕ) :
    ClusterState E n :=
  if ‖x - st.serverX‖ ≤ ε / (2 * β) then
    { serverX := st.serverX - η • g
      workers := (Function.update st.workers k
        (.ready (st.serverX - η • g) (st.events.length + 1) (st.commits.length + 1)))
      events := st.events ++ [(rEv, g)], commits := st.commits ++ [(rCm, g)] }
  else
    { serverX := st.serverX
      workers := (Function.update st.workers k
        (.ready st.serverX (st.events.length + 1) st.commits.length))
      events := st.events ++ [(rEv, g)], commits := st.commits }

/-- Defining formula for `clusterCheckUpdate`. -/
theorem clusterCheckUpdate_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (β ε η : ℝ) {n : ℕ} (st : ClusterState E n) (k : Fin n) (x g : E) (rEv rCm : ℕ) :
    clusterCheckUpdate β ε η st k x g rEv rCm =
      if ‖x - st.serverX‖ ≤ ε / (2 * β) then
        { serverX := st.serverX - η • g
          workers := (Function.update st.workers k
            (.ready (st.serverX - η • g) (st.events.length + 1) (st.commits.length + 1)))
          events := st.events ++ [(rEv, g)], commits := st.commits ++ [(rCm, g)] }
      else
        { serverX := st.serverX
          workers := (Function.update st.workers k
            (.ready st.serverX (st.events.length + 1) st.commits.length))
          events := st.events ++ [(rEv, g)], commits := st.commits } := rfl

/-- Executes an oblivious multi-worker schedule `sched` with step-indexed gradient oracle
`gradOracle`. -/
noncomputable def execWorkerSchedAux {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (β ε η : ℝ) {n : ℕ} (gradOracle : ℕ → E → E) :
    ℕ → List (WorkerOp n) → ClusterState E n → Option (ClusterState E n)
  | _, [], st => some st
  | idx, .init k :: rest, st => match st.workers k with
      | .uninit => execWorkerSchedAux β ε η gradOracle (idx + 1) rest
          { st with workers := (Function.update st.workers k
              (.ready st.serverX st.events.length st.commits.length)) }
      | _ => none
  | idx, .compute k :: rest, st => match st.workers k with
      | .ready x rEv rCm => execWorkerSchedAux β ε η gradOracle (idx + 1) rest
          { st with workers := (Function.update st.workers k
              (.computed x (gradOracle idx x) rEv rCm)) }
      | _ => none
  | idx, .check k :: rest, st => match st.workers k with
      | .computed x g rEv rCm => execWorkerSchedAux β ε η gradOracle (idx + 1) rest
          (clusterCheckUpdate β ε η st k x g rEv rCm)
      | _ => none

@[simp, grind =]
theorem execWorkerSchedAux_nil {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (β ε η : ℝ) {n : ℕ} (gradOracle : ℕ → E → E) (idx : ℕ) (st : ClusterState E n) :
    execWorkerSchedAux β ε η gradOracle idx [] st = some st := rfl

@[simp, grind =]
theorem execWorkerSchedAux_init {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (β ε η : ℝ) {n : ℕ} (gradOracle : ℕ → E → E) (idx : ℕ) (k : Fin n)
    (rest : List (WorkerOp n)) (st : ClusterState E n) :
    execWorkerSchedAux β ε η gradOracle idx (.init k :: rest) st =
      match st.workers k with
      | .uninit => execWorkerSchedAux β ε η gradOracle (idx + 1) rest
          { st with workers := (Function.update st.workers k
              (.ready st.serverX st.events.length st.commits.length)) }
      | _ => none := rfl

@[simp, grind =]
theorem execWorkerSchedAux_compute {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (β ε η : ℝ) {n : ℕ} (gradOracle : ℕ → E → E) (idx : ℕ) (k : Fin n)
    (rest : List (WorkerOp n)) (st : ClusterState E n) :
    execWorkerSchedAux β ε η gradOracle idx (.compute k :: rest) st =
      match st.workers k with
      | .ready x rEv rCm => execWorkerSchedAux β ε η gradOracle (idx + 1) rest
          { st with workers := (Function.update st.workers k
              (.computed x (gradOracle idx x) rEv rCm)) }
      | _ => none := rfl

@[simp, grind =]
theorem execWorkerSchedAux_check {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (β ε η : ℝ) {n : ℕ} (gradOracle : ℕ → E → E) (idx : ℕ) (k : Fin n)
    (rest : List (WorkerOp n)) (st : ClusterState E n) :
    execWorkerSchedAux β ε η gradOracle idx (.check k :: rest) st =
      match st.workers k with
      | .computed x g rEv rCm => execWorkerSchedAux β ε η gradOracle (idx + 1) rest
          (clusterCheckUpdate β ε η st k x g rEv rCm)
      | _ => none := rfl

/-- Executes an oblivious multi-worker schedule `sched` starting from `clusterInit x₀ n`. -/
noncomputable def execWorkerSched {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (β ε η : ℝ) {n : ℕ} (x₀ : E) (gradOracle : ℕ → E → E) (sched : List (WorkerOp n)) :
    Option (ClusterState E n) := execWorkerSchedAux β ε η gradOracle 0 sched (clusterInit x₀ n)

/-- Defining formula for `execWorkerSched`. -/
theorem execWorkerSched_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (β ε η : ℝ) {n : ℕ} (x₀ : E) (gradOracle : ℕ → E → E) (sched : List (WorkerOp n)) :
    execWorkerSched β ε η x₀ gradOracle sched =
      execWorkerSchedAux β ε η gradOracle 0 sched (clusterInit x₀ n) := rfl

end WorkerClusterModels

end Papers.arxiv_2106_11879
