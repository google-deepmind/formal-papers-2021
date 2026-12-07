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

public import Papers.arxiv_2106_11879.SimulationModel

import Mathlib.Algebra.BigOperators.Fin

/-!
# Asynchronous Simulation Verification (`alg:simgenmaster` and `alg:simgalg`)

Correctness proofs and non-vacuity witnesses for the asynchronous delay-schedule generator
(`\cref{alg:simgen}`, `\cref{alg:simgenmaster}`) and deterministic asynchronous simulation
(`\cref{alg:simgalg}`) in Appendix Section B (``) of `arXiv:2106.11879v2`.

## Main declarations

* `Papers.arxiv_2106_11879.asyncTraj_pickyApply_eq_pickyNonconvexIter`: equivalence between
  `asyncTraj` instantiated with `pickyApply` and `pickyNonconvexIter`.
* `Papers.arxiv_2106_11879.sortLex_pairwise`, `Papers.arxiv_2106_11879.sortLex_perm`,
  `Papers.arxiv_2106_11879.simgenmaster_valid_schedule`,
  `Papers.arxiv_2106_11879.simgenmaster_reachable_exists`: soundness and non-vacuity of
  `\cref{alg:simgenmaster}`.
* `Papers.arxiv_2106_11879.simLoop_eq_foldlM`,
  `Papers.arxiv_2106_11879.simCompleteTrajectory_fst`,
  `Papers.arxiv_2106_11879.simLoop_invariant`,
  `Papers.arxiv_2106_11879.simCompleteTrajectory_eq_asyncTraj`,
  `Papers.arxiv_2106_11879.simComplete_eq_asyncTraj`,
  `Papers.arxiv_2106_11879.simCompleteTrajectory_eq_pickyNonconvexIter`: invariant, completion,
  and Picky SGD equivalence theorems for `\cref{alg:simgalg}`.
* `Papers.arxiv_2106_11879.witness_simGen_and_simulateAsync`: concrete 2-worker trace witness
  exhibiting lexicographic sorting, early `simLoop` halt (`stage = 1 < 3`), shared read stage
  `r = 0`, non-strict inequality `r' = S`, and completed trajectory `[0, -1/4, -15/16, -23/16]`.

## Source correspondence

* `supplementary_neurips.tex`, `` and ``:
  `simgenmaster_valid_schedule`, `simgenmaster_reachable_exists`.
* `supplementary_neurips.tex`, ``: `simLoop_invariant`,
  `simCompleteTrajectory_eq_asyncTraj`, `simComplete_eq_asyncTraj`,
  `simCompleteTrajectory_eq_pickyNonconvexIter`, `witness_simGen_and_simulateAsync`.

## Formalization Notes

* `` (`supplementary_neurips.tex:502, 505, 518-530`):
  `witness_simGen_and_simulateAsync` simultaneously exhibits shared read stages (`(0, 0)` and
  `(0, 2)`), `F[S] = r' = S` at `S = 0`, and `simLoop` halting at `stage = 1 < 3` prior to the
  final flush in `simComplete`.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2106_11879

section AsyncTrajBridge

/-- Equivalence between `asyncTraj` instantiated with `pickyApply` and `pickyNonconvexIter`
whenever `∀ w, r w ≤ w`. -/
theorem asyncTraj_pickyApply_eq_pickyNonconvexIter {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (x₀ : E) (r : ℕ → ℕ) (hr : ∀ w, r w ≤ w) (gradOracle : ℕ → E → E)
    (β ε η : ℝ) (t : ℕ) (ω : Unit) :
    asyncTraj x₀ r gradOracle (pickyApply β ε η) t =
      pickyNonconvexIter (fun w ↦ w - r w) β ε η (fun _ ↦ x₀)
        (fun w _ ↦ gradOracle w (asyncTraj x₀ r gradOracle (pickyApply β ε η) (r w))) t ω := by
  induction t using Nat.strong_induction_on with
  | ind k ih => cases k with
      | zero => rw [asyncTraj_zero, pickyNonconvexIter_zero]
      | succ m =>
          rw [asyncTraj_succ x₀ r gradOracle (pickyApply β ε η) (hr m), pickyNonconvexIter_succ,
            Nat.sub_sub_self (hr m), ← ih m (Nat.lt_succ_self m),
            ← ih (r m) (Nat.lt_succ_of_le (hr m))]; rfl

end AsyncTrajBridge

section SimGenProofs

private lemma lexLe_trans {a b c : ℕ × ℕ} (hab : lexLe a b) (hbc : lexLe b c) : lexLe a c := by
  rcases hab with h1 | ⟨e1, h2⟩ <;> rcases hbc with h3 | ⟨e2, h4⟩
  · exact Or.inl (lt_trans h1 h3)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h3)
  · exact Or.inr ⟨e1.trans e2, le_trans h2 h4⟩

private lemma lexLe_total (a b : ℕ × ℕ) : lexLe a b ∨ lexLe b a := by
  rcases lt_trichotomy a.1 b.1 with h1 | heq | h2
  · exact Or.inl (Or.inl h1)
  · rcases le_total a.2 b.2 with h3 | h4
    · exact Or.inl (Or.inr ⟨heq, h3⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, h4⟩)
  · exact Or.inr (Or.inl h2)

private lemma insertLex_perm (a : ℕ × ℕ) (l : List (ℕ × ℕ)) : (insertLex a l).Perm (a :: l) := by
  induction l with
  | nil => simp
  | cons b bs ih =>
      simp only [insertLex_cons]; split_ifs
      · exact .refl _
      · exact (List.Perm.cons b ih).trans (.swap a b bs)

private lemma insertLex_pairwise {a : ℕ × ℕ} {l : List (ℕ × ℕ)} (hl : l.Pairwise lexLe) :
    (insertLex a l).Pairwise lexLe := by
  induction l with
  | nil => simp
  | cons b bs ih =>
      simp only [List.pairwise_cons, insertLex_cons] at hl ⊢; split_ifs with h
      · refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr hl⟩
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact of_decide_eq_true h
        · exact lexLe_trans (of_decide_eq_true h) (hl.1 x hmem)
      · have hba : lexLe b a := (lexLe_total a b).resolve_left fun h' ↦ h (decide_eq_true h')
        refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, ih hl.2⟩
        rcases ((insertLex_perm a bs).mem_iff.trans List.mem_cons).mp hx with rfl | hmem
        · exact hba
        · exact hl.1 x hmem

/-- `sortLex Q` is lexicographically sorted. -/
theorem sortLex_pairwise (Q : List (ℕ × ℕ)) : (sortLex Q).Pairwise lexLe := by
  induction Q with
  | nil => simp
  | cons a as ih => simp [insertLex_pairwise ih]

/-- `sortLex Q` is a permutation of `Q`. -/
theorem sortLex_perm (Q : List (ℕ × ℕ)) : (sortLex Q).Perm Q := by
  induction Q with
  | nil => simp
  | cons a _ ih => rw [sortLex_cons]; exact (insertLex_perm a _).trans (.cons a ih)

private def preWriteWeight : SimGenPhase → ℕ | .readingStage | .computing _ => 1 | _ => 0
private def phaseWBag : SimGenPhase → Multiset ℕ | .appending _ w => {w} | _ => 0

private lemma sum_update_fin {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : SimGenPhase → M) (w : Fin n → SimGenPhase) (k : Fin n) (a : SimGenPhase) :
    (∑ j : Fin n, f (Function.update w k a j)) + f (w k) = (∑ j : Fin n, f (w j)) + f a := by
  have h1 : ∑ j : Fin n, f (Function.update w k a j) =
      f a + ∑ j ∈ Finset.univ.erase k, f (Function.update w k a j) := by
    simpa [Function.update_self] using (Finset.add_sum_erase Finset.univ
      (fun j ↦ f (Function.update w k a j)) (Finset.mem_univ k)).symm
  have h2 : ∑ j ∈ Finset.univ.erase k, f (Function.update w k a j) =
      ∑ j ∈ Finset.univ.erase k, f (w j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h1, h2, (Finset.add_sum_erase Finset.univ (fun j ↦ f (w j)) (Finset.mem_univ k)).symm]; abel

private lemma update_worker_forall {n : ℕ} {P : SimGenPhase → Prop} {w : Fin n → SimGenPhase}
    (hw : ∀ j, P (w j)) {k : Fin n} {a : SimGenPhase} (ha : P a) :
    ∀ j, P (Function.update w k a j) := fun j ↦ by
  by_cases h : j = k <;> [subst h; skip] <;> [simpa using ha; rw [Function.update_of_ne h]]
  exact hw j

private def SimGenInv (n T : ℕ) (st : SimGenState n) : Prop :=
  st.tasks + (∑ k : Fin n, preWriteWeight (st.workers k)) + st.stage = T ∧
  (∀ k r, st.workers k = .computing r → r ≤ st.stage) ∧
  (∀ k r w, st.workers k = .appending r w → r ≤ w) ∧ (∀ p ∈ st.queue, p.1 ≤ p.2) ∧
  Multiset.ofList (st.queue.map Prod.snd) + (∑ k : Fin n, phaseWBag (st.workers k)) =
    Multiset.ofList (List.range st.stage)

private lemma simGenStep_preserves_inv {n T : ℕ} {st st' : SimGenState n}
    (hinv : SimGenInv n T st) (hstep : SimGenStep n st st') : SimGenInv n T st' := by
  rcases hinv with ⟨htask, hcomp, happ, hq, hbag⟩
  cases hstep with
  | claimTask k hk hpos =>
      have hpw := sum_update_fin preWriteWeight st.workers k .readingStage
      have hwb := sum_update_fin phaseWBag st.workers k .readingStage
      rw [hk] at hpw hwb; dsimp only [preWriteWeight, phaseWBag] at hpw hwb htask hbag
      simp only [add_zero] at hpw hwb
      refine ⟨by dsimp only [preWriteWeight]; omega, update_worker_forall (P := fun p ↦ ∀ r,
          p = .computing r → r ≤ st.stage) hcomp (fun _ h ↦ by simp at h),
        update_worker_forall (P := fun p ↦ ∀ r w, p = .appending r w → r ≤ w) happ
          (fun _ _ h ↦ by simp at h), hq,
        by dsimp only [phaseWBag]; rw [hwb]; exact hbag⟩
  | readStage k hk =>
      have hpw := sum_update_fin preWriteWeight st.workers k (.computing st.stage)
      have hwb := sum_update_fin phaseWBag st.workers k (.computing st.stage)
      rw [hk] at hpw hwb; dsimp only [preWriteWeight, phaseWBag] at hpw hwb htask hbag
      simp only [add_zero] at hwb
      refine ⟨by dsimp only [preWriteWeight]; omega, update_worker_forall (P := fun p ↦ ∀ r,
          p = .computing r → r ≤ st.stage) hcomp (fun r h ↦ by cases h; exact le_rfl),
        update_worker_forall (P := fun p ↦ ∀ r w, p = .appending r w → r ≤ w) happ
          (fun _ _ h ↦ by simp at h), hq,
        by dsimp only [phaseWBag]; rw [hwb]; exact hbag⟩
  | writeStage k r hk =>
      have hpw := sum_update_fin preWriteWeight st.workers k (.appending r st.stage)
      have hwb := sum_update_fin phaseWBag st.workers k (.appending r st.stage)
      rw [hk] at hpw hwb; dsimp only [preWriteWeight, phaseWBag] at hpw hwb htask hbag
      simp only [add_zero] at hpw hwb
      refine ⟨by dsimp only [preWriteWeight]; omega, update_worker_forall (P := fun p ↦ ∀ r',
          p = .computing r' → r' ≤ st.stage + 1) (fun j r' hr' ↦ (hcomp j r' hr').trans
          (Nat.le_succ _)) (fun _ h ↦ by simp at h), update_worker_forall (P := fun p ↦
          ∀ r' w, p = .appending r' w → r' ≤ w) happ (fun _ _ h ↦ by cases h; exact hcomp k r hk),
        hq, ?_⟩
      dsimp only [phaseWBag]; rw [hwb, List.range_succ, ← Multiset.coe_add, ← hbag, add_assoc]; rfl
  | appendPair k r w hk =>
      have hpw := sum_update_fin preWriteWeight st.workers k .idle
      have hwb := sum_update_fin phaseWBag st.workers k .idle
      rw [hk] at hpw hwb; dsimp only [preWriteWeight, phaseWBag] at hpw hwb htask hbag
      simp only [add_zero] at hpw hwb
      refine ⟨by dsimp only [preWriteWeight]; omega, update_worker_forall (P := fun p ↦ ∀ r',
          p = .computing r' → r' ≤ st.stage) hcomp (fun _ h ↦ by simp at h),
        update_worker_forall (P := fun p ↦ ∀ r' w', p = .appending r' w' → r' ≤ w') happ
          (fun _ _ h ↦ by simp at h), ?_, ?_⟩
      · intro p hp; simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl <;> [exact hq p hp; exact happ k r w hk]
      · have h1 : Multiset.ofList (st.queue.map Prod.snd ++ [w]) +
            ∑ j : Fin n, phaseWBag (Function.update st.workers k .idle j) =
            Multiset.ofList (st.queue.map Prod.snd) +
              (∑ j : Fin n, phaseWBag (Function.update st.workers k .idle j) + {w}) := by
          rw [← Multiset.coe_add, Multiset.coe_singleton]; abel
        dsimp only; rw [List.map_append, List.map_singleton]; change Multiset.ofList
          (st.queue.map Prod.snd ++ [w]) + _ = _; rw [h1]; dsimp only [phaseWBag]; rw [hwb, hbag]

/-- Schedule-generator correctness: any terminal execution trace of `n` workers over `T` tasks
produces a lexicographically sorted valid delay schedule `ValidSchedule T (sortLex st.queue)`. -/
theorem simgenmaster_valid_schedule {n T : ℕ} {st : SimGenState n}
    (hreach : Relation.ReflTransGen (SimGenStep n) (simGenInit n T) st)
    (htasks : st.tasks = 0) (hidle : ∀ k : Fin n, st.workers k = .idle) :
    ValidSchedule T (sortLex st.queue) := by
  have hinv : SimGenInv n T st := by
    clear htasks hidle; induction hreach with
    | refl => exact ⟨by simp [preWriteWeight], fun _ _ h ↦ by simp at h,
        fun _ _ _ h ↦ by simp at h, fun _ h ↦ by simp at h,
        by simp [phaseWBag]⟩
    | tail _ hstep ih => exact simGenStep_preserves_inv ih hstep
  rcases hinv with ⟨htask, _, _, hq, hbag⟩
  have hpre : ∑ k : Fin n, preWriteWeight (st.workers k) = 0 := by simp [hidle, preWriteWeight]
  have hwbag : ∑ k : Fin n, phaseWBag (st.workers k) = 0 := by simp [hidle, phaseWBag]
  rw [hwbag, add_zero, show st.stage = T by omega] at hbag
  have hperm_q : (st.queue.map Prod.snd).Perm (List.range T) := Multiset.coe_eq_coe.mp hbag
  have hsort_perm := sortLex_perm st.queue
  exact ⟨sortLex_pairwise st.queue, fun p hp ↦ hq p (hsort_perm.mem_iff.mp hp),
    (hsort_perm.map Prod.snd).trans hperm_q⟩

private lemma simgen_run_one_task {n : ℕ} (k : Fin n) (st : SimGenState n)
    (hk : st.workers k = .idle) (ht : 0 < st.tasks) :
    ∃ st', Relation.ReflTransGen (SimGenStep n) st st' ∧ st'.tasks = st.tasks - 1 ∧
      (∀ j, st'.workers j = if j = k then .idle else st.workers j) := by
  let st1 : SimGenState n :=
    { st with tasks := st.tasks - 1, workers := Function.update st.workers k .readingStage }
  let st2 : SimGenState n :=
    { st1 with workers := Function.update st1.workers k (.computing st1.stage) }
  let st3 : SimGenState n :=
    { st2 with stage := st2.stage + 1
               workers := Function.update st2.workers k (.appending st1.stage st2.stage) }
  let st4 : SimGenState n :=
    { st3 with queue := st3.queue ++ [(st1.stage, st2.stage)]
               workers := Function.update st3.workers k .idle }
  refine ⟨st4, .head (.claimTask st k hk ht) (.head (.readStage st1 k (by simp [st1]))
    (.head (.writeStage st2 k st1.stage (by simp [st2]))
      (.single (.appendPair st3 k st1.stage st2.stage (by simp [st3]))))), rfl,
    fun j ↦ by by_cases hjk : j = k <;> simp [st4, st3, st2, st1, hjk]⟩

/-- Schedule-generator reachability: for any `0 < n` workers and `T` tasks, a terminal
execution state is reachable. -/
theorem simgenmaster_reachable_exists {n : ℕ} (hn : 0 < n) (T : ℕ) :
    ∃ st : SimGenState n, Relation.ReflTransGen (SimGenStep n) (simGenInit n T) st ∧
      st.tasks = 0 ∧ (∀ k : Fin n, st.workers k = .idle) := by
  let k0 : Fin n := ⟨0, hn⟩
  suffices hgen : ∀ m : ℕ, ∀ st : SimGenState n, st.tasks = m →
      (∀ k : Fin n, st.workers k = .idle) → ∃ st', Relation.ReflTransGen (SimGenStep n) st st' ∧
        st'.tasks = 0 ∧ (∀ k : Fin n, st'.workers k = .idle) from
    hgen T (simGenInit n T) rfl (fun _ ↦ rfl)
  intro m; induction m with
  | zero => intro st ht hidle; exact ⟨st, .refl, ht, hidle⟩
  | succ m ih =>
      intro st ht hidle
      rcases simgen_run_one_task k0 st (hidle k0) (by omega) with ⟨st1, hr1, _, hw1⟩
      rcases ih st1 (by omega) (fun k ↦ by rw [hw1 k]; split_ifs <;> [rfl; exact hidle k]) with
        ⟨st2, hr2, ht2, hidle2⟩
      exact ⟨st2, hr1.trans hr2, ht2, hidle2⟩

end SimGenProofs

section SimulateAsyncProofs

/-- Equivalence between `simLoop` and `List.foldlM` over `Q.zipIdx`. -/
theorem simLoop_eq_foldlM {E G B : Type*} (algApply : E → G → E → E) (gradFn : B → E → G)
    (x₀ : E) (batches : ℕ → B) (Q : List (ℕ × ℕ)) :
    simLoop algApply gradFn x₀ batches Q =
      Q.zipIdx.foldlM (fun s ((r, w), idx) ↦ simStep algApply gradFn s (batches idx, r, w))
        (simInitState x₀) := by
  rw [simLoop_def]
  suffices h : ∀ k rem st, simLoopAux algApply gradFn batches k rem st = (rem.zipIdx k).foldlM
      (fun s ((r, w), idx) ↦ simStep algApply gradFn s (batches idx, r, w)) st from
    h 0 Q (simInitState x₀)
  intro k rem st; induction rem generalizing k st with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨r, w⟩; simp only [simLoopAux_cons, List.zipIdx_cons, List.foldlM_cons]
      cases simStep algApply gradFn st (batches k, r, w) with
      | none => rfl | some st' => exact ih (k + 1) st'

private lemma simCatchUpStepsTrace_fst {E G : Type*} (algApply : E → G → E → E)
    (k : ℕ) (st : SimAsyncState E G) (acc : List E) :
    (simCatchUpStepsTrace algApply k st acc).map Prod.fst = simCatchUpSteps algApply k st := by
  induction k generalizing st acc with
  | zero => rfl
  | succ k ih =>
      simp only [simCatchUpStepsTrace_succ, simCatchUpSteps_succ]
      cases simCatchUpOne algApply st <;> [rfl; exact ih _ _]

private lemma simStepTrace_fst {E G B : Type*} (algApply : E → G → E → E) (gradFn : B → E → G)
    (st : SimAsyncState E G) (acc : List E) (item : B × ℕ × ℕ) :
    (simStepTrace algApply gradFn st acc item).map Prod.fst = simStep algApply gradFn st item := by
  rcases item with ⟨b, r, w⟩; rw [simStepTrace_def, simStep_def]; dsimp only
  have hcu := simCatchUpStepsTrace_fst algApply (r - st.stage)
    { st with applyStage := fun k ↦ if k = w then some r else st.applyStage k } acc
  cases h : simCatchUpStepsTrace algApply (r - st.stage)
      { st with applyStage := fun k ↦ if k = w then some r else st.applyStage k } acc with
  | none => rw [h] at hcu; simp only [Option.map_none] at hcu; rw [← hcu]; rfl
  | some p => rw [h] at hcu; simp only [Option.map_some] at hcu; rw [← hcu]; rfl

private lemma simLoopAuxTrace_fst {E G B : Type*} (algApply : E → G → E → E) (gradFn : B → E → G)
    (batches : ℕ → B) (idx : ℕ) (rem : List (ℕ × ℕ)) (st : SimAsyncState E G) (acc : List E) :
    (simLoopAuxTrace algApply gradFn batches idx rem st acc).map Prod.fst =
      simLoopAux algApply gradFn batches idx rem st := by
  induction rem generalizing idx st acc with
  | nil => rfl
  | cons p _ ih =>
      rcases p with ⟨r, w⟩; simp only [simLoopAuxTrace_cons, simLoopAux_cons]
      have hs := simStepTrace_fst algApply gradFn st acc (batches idx, r, w)
      cases h : simStepTrace algApply gradFn st acc (batches idx, r, w) with
      | none => rw [h] at hs; simp only [Option.map_none] at hs; rw [← hs]; rfl
      | some q => rw [h] at hs; simp only [Option.map_some] at hs; rw [← hs]; exact ih _ _ _

/-- Projecting the first component of `simCompleteTrajectory` recovers `simComplete`. -/
theorem simCompleteTrajectory_fst {E G B : Type*} (algApply : E → G → E → E)
    (gradFn : B → E → G) (x₀ : E) (batches : ℕ → B) (Q : List (ℕ × ℕ)) :
    (simCompleteTrajectory algApply gradFn x₀ batches Q).map Prod.fst =
      simComplete algApply gradFn x₀ batches Q := by
  rw [simCompleteTrajectory_def, simComplete_def, simLoop_def]
  have hl := simLoopAuxTrace_fst algApply gradFn batches 0 Q (simInitState x₀) [x₀]
  cases h : simLoopAuxTrace algApply gradFn batches 0 Q (simInitState x₀) [x₀] with
  | none => rw [h] at hl; simp only [Option.map_none] at hl; rw [← hl]; rfl
  | some q => rw [h] at hl; simp only [Option.map_some] at hl; rw [← hl]
              exact simCatchUpStepsTrace_fst algApply _ _ _

private lemma simCatchUpStepsTrace_invariant {E G B : Type*} {T : ℕ} {Q : List (ℕ × ℕ)}
    (hQ : ValidSchedule T Q) (algApply : E → G → E → E) (gradFn : B → E → G) (x₀ : E)
    (batches : ℕ → B) (target : ℕ) :
    ∀ k st acc, st.stage + k ≤ target →
      st.state = asyncTraj x₀ (scheduleReadStage Q) (gradAtStage Q gradFn batches) algApply
        st.stage → acc.length = st.stage + 1 →
      (∀ s ≤ st.stage, acc[s]? = some (asyncTraj x₀ (scheduleReadStage Q)
        (gradAtStage Q gradFn batches) algApply s)) →
      (∀ s, st.stage ≤ s → s < target →
        let r' := scheduleReadStage Q s
        let X := asyncTraj x₀ (scheduleReadStage Q) (gradAtStage Q gradFn batches) algApply
        st.applyStage s = some r' ∧
        st.gradients (r', s) = some (gradAtStage Q gradFn batches s (X r'), X r')) →
      ∃ st' acc', simCatchUpStepsTrace algApply k st acc = some (st', acc') ∧
        st'.stage = st.stage + k ∧ st'.applyStage = st.applyStage ∧
        st'.gradients = st.gradients ∧ st'.state = asyncTraj x₀ (scheduleReadStage Q)
          (gradAtStage Q gradFn batches) algApply st'.stage ∧ acc'.length = st'.stage + 1 ∧
        (∀ s ≤ st'.stage, acc'[s]? = some (asyncTraj x₀ (scheduleReadStage Q)
          (gradAtStage Q gradFn batches) algApply s)) := by
  intro k; induction k with
  | zero => intro st acc _ h1 h2 h3 _; exact ⟨st, acc, rfl, rfl, rfl, rfl, h1, h2, h3⟩
  | succ k ih =>
      intro st acc hle hstate hlen hacc hcomp
      have hlook := hcomp st.stage le_rfl (by omega); dsimp only at hlook
      let X := asyncTraj x₀ (scheduleReadStage Q) (gradAtStage Q gradFn batches) algApply
      let nextX := algApply st.state (gradAtStage Q gradFn batches st.stage
        (X (scheduleReadStage Q st.stage))) (X (scheduleReadStage Q st.stage))
      let st1 : SimAsyncState E G := { st with state := nextX, stage := st.stage + 1 }
      have h1 : simCatchUpOne algApply st = some st1 := by
        rw [simCatchUpOne_def, hlook.1]; dsimp only; rw [hlook.2]
      have hstate1 : st1.state = X st1.stage := by
        dsimp only [st1, nextX, X]; rw [hstate, asyncTraj_succ x₀ (scheduleReadStage Q)
          (gradAtStage Q gradFn batches) algApply (hQ.scheduleReadStage_le st.stage)]
      have hlen1 : (acc ++ [st1.state]).length = st1.stage + 1 := by simp [hlen, st1]
      have hacc1 : ∀ s ≤ st1.stage, (acc ++ [st1.state])[s]? = some (X s) := fun s hs ↦ by
        by_cases hlt : s < acc.length
        · rw [List.getElem?_append_left hlt]; exact hacc s (by omega)
        · have heq : s = acc.length := by dsimp [st1] at hs; omega
          rw [heq, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
            show acc.length = st1.stage by dsimp [st1]; omega]; exact congrArg some hstate1
      rcases ih st1 (acc ++ [st1.state]) (by dsimp [st1]; omega) hstate1 hlen1 hacc1
        (fun s hs hst ↦ hcomp s (by dsimp [st1] at hs; omega) hst) with
        ⟨st', acc', htrace, hstage', happ', hgrad', hstate', hlen', hacc'⟩
      refine ⟨st', acc', ?_, by dsimp [st1] at hstage'; omega, happ', hgrad', hstate', hlen', hacc'⟩
      simp only [simCatchUpStepsTrace_succ, h1]; exact htrace

private def SimPrefixInv {E G B : Type*} (Q : List (ℕ × ℕ))
    (algApply : E → G → E → E) (gradFn : B → E → G) (x₀ : E) (batches : ℕ → B)
    (seen : List (ℕ × ℕ)) (st : SimAsyncState E G) (acc : List E) : Prop :=
  let X := asyncTraj x₀ (scheduleReadStage Q) (gradAtStage Q gradFn batches) algApply
  (seen = [] → st.stage = 0) ∧ (seen ≠ [] → ∃ p ∈ seen, p.1 = st.stage) ∧
  st.state = X st.stage ∧ acc.length = st.stage + 1 ∧ (∀ s ≤ st.stage, acc[s]? = some (X s)) ∧
  (∀ r' w', (r', w') ∈ seen → st.applyStage w' = some r' ∧
    st.gradients (r', w') = some (gradAtStage Q gradFn batches w' (X r'), X r'))

private lemma simLoopAuxTrace_inv {E G B : Type*} {T : ℕ} {Q : List (ℕ × ℕ)}
    (hQ : ValidSchedule T Q) (algApply : E → G → E → E) (gradFn : B → E → G)
    (x₀ : E) (batches : ℕ → B) :
    ∀ seen rem st acc, Q = seen ++ rem → SimPrefixInv Q algApply gradFn x₀ batches seen st acc →
      ∃ st' acc', simLoopAuxTrace algApply gradFn batches seen.length rem st acc =
        some (st', acc') ∧ SimPrefixInv Q algApply gradFn x₀ batches Q st' acc' := by
  intro seen rem; induction rem generalizing seen with
  | nil => intro st acc hs hi; rw [List.append_nil] at hs; subst hs; exact ⟨st, acc, rfl, hi⟩
  | cons p rest ih =>
      intro st acc hsplit hinv; rcases p with ⟨r, w⟩
      rcases hinv with ⟨hempty, hnonempty, hstate, hlen, hacc, hmaps⟩
      let X := asyncTraj x₀ (scheduleReadStage Q) (gradAtStage Q gradFn batches) algApply
      have hrw_mem : (r, w) ∈ Q := by rw [hsplit]; simp
      have hst_le_r : st.stage ≤ r := by
        by_cases hs : seen = []
        · rw [hempty hs]; exact Nat.zero_le r
        · rcases hnonempty hs with ⟨q, hq_mem, hq_eq⟩
          have hpair := hQ.pairwise_fst_le; rw [hsplit, List.pairwise_append] at hpair
          have hqr := hpair.2.2 q hq_mem (r, w) (by simp); omega
      have hw_fresh : ∀ r' w', (r', w') ∈ seen → w' ≠ w := fun r' w' hm hw ↦ by
        subst hw; have hn := hQ.snd_nodup; rw [hsplit, List.map_append, List.map_cons,
          List.nodup_append] at hn
        exact hn.2.2 w' (List.mem_map.mpr ⟨(r', w'), hm, rfl⟩) w' (by simp) rfl
      have hseen_complete : ∀ s, st.stage ≤ s → s < r →
          ∃ r', (r', s) ∈ seen ∧ r' = scheduleReadStage Q s := fun s _ hsr ↦ by
        have hs_lt : s < T := lt_trans hsr
          (Nat.lt_of_le_of_lt (hQ.2.1 (r, w) hrw_mem) (hQ.snd_lt hrw_mem))
        rcases hQ.exists_mem_snd hs_lt with ⟨r', hr'_mem⟩
        have hr'_read := (hQ.scheduleReadStage_eq_of_mem hr'_mem).symm
        have hmem_split : (r', s) ∈ seen ++ (r, w) :: rest := hsplit ▸ hr'_mem
        simp only [List.mem_append, List.mem_cons] at hmem_split
        rcases hmem_split with h_in_seen | h_eq | h_in_rest
        · exact ⟨r', h_in_seen, hr'_read⟩
        · exfalso; have := congrArg Prod.snd h_eq; have := hQ.2.1 (r, w) hrw_mem; omega
        · exfalso; have hpair := hQ.pairwise_fst_le
          rw [hsplit, List.pairwise_append, List.pairwise_cons] at hpair
          have hr_le_r' := hpair.2.1.1 (r', s) h_in_rest
          have hr'_le_s := hQ.2.1 (r', s) hr'_mem; omega
      let st1 : SimAsyncState E G :=
        { st with applyStage := fun k ↦ if k = w then some r else st.applyStage k }
      have hcomp1 : ∀ s, st1.stage ≤ s → s < r → st1.applyStage s = some (scheduleReadStage Q s) ∧
          st1.gradients (scheduleReadStage Q s, s) = some (gradAtStage Q gradFn batches s
            (X (scheduleReadStage Q s)), X (scheduleReadStage Q s)) := fun s hs1 hsr ↦ by
        rcases hseen_complete s hs1 hsr with ⟨r', hmem', hr'_eq⟩; dsimp only [st1]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hw_fresh r' s hmem'), ← hr'_eq]
        exact hmaps r' s hmem'
      rcases simCatchUpStepsTrace_invariant hQ algApply gradFn x₀ batches r (r - st1.stage) st1 acc
          (by dsimp [st1]; omega) hstate hlen hacc hcomp1 with
        ⟨st2, acc2, hcu, hst2_stage, hst2_app, hst2_grad, hst2_state, hlen2, hacc2⟩
      have hst2_eq_r : st2.stage = r := by dsimp [st1] at hst2_stage; omega
      have hg_eq : gradFn (batches seen.length) st2.state =
          gradAtStage Q gradFn batches w (X r) := by
        rw [gradAtStage_apply, hQ.scheduleBatchPos_of_split hsplit, hst2_state, hst2_eq_r]
      let g3 := some (gradFn (batches seen.length) st2.state, st2.state)
      let st3 : SimAsyncState E G :=
        { st2 with gradients := fun p ↦ if p = (st2.stage, w) then g3 else st2.gradients p }
      have hstep_eq : simStepTrace algApply gradFn st acc (batches seen.length, r, w) =
          some (st3, acc2) := by rw [simStepTrace_def]; dsimp only; rw [hcu]
      have hinv3 : SimPrefixInv Q algApply gradFn x₀ batches (seen ++ [(r, w)]) st3 acc2 := by
        refine ⟨fun h ↦ by simp at h, fun _ ↦ ⟨(r, w), by simp, hst2_eq_r.symm⟩,
          hst2_state, hlen2, hacc2, fun r' w' hmem' ↦ ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hmem'
        rcases hmem' with h_in | h_eq
        · have hne_w := hw_fresh r' w' h_in
          have hne_pair : (r', w') ≠ (st2.stage, w) := fun h ↦ hne_w (congrArg Prod.snd h)
          dsimp only [st3]; rw [hst2_app, hst2_grad]; dsimp only [st1]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_w,
            ite_eq_right_iff.mpr fun h ↦ absurd h hne_pair]; exact hmaps r' w' h_in
        · rcases Prod.mk.inj h_eq with ⟨rfl, rfl⟩; dsimp only [st3]; rw [hst2_app]
          dsimp only [st1, g3]; simp only [↓reduceIte, hst2_eq_r, true_and]
          rw [hg_eq, hst2_state, hst2_eq_r]
      rcases ih (seen ++ [(r, w)]) st3 acc2 (by simpa [List.append_assoc] using hsplit) hinv3 with
        ⟨st', acc', hloop', hinv'⟩
      refine ⟨st', acc', ?_, hinv'⟩
      simp only [simLoopAuxTrace_cons, hstep_eq]; simpa [List.length_append] using hloop'

private lemma simInit_prefixInv {E G B : Type*} (Q : List (ℕ × ℕ))
    (algApply : E → G → E → E) (gradFn : B → E → G) (x₀ : E) (batches : ℕ → B) :
    SimPrefixInv Q algApply gradFn x₀ batches [] (simInitState x₀) [x₀] :=
  ⟨fun _ ↦ rfl, fun h ↦ absurd rfl h, (asyncTraj_zero _ _ _ _).symm, rfl,
    fun s hs ↦ by change s ≤ 0 at hs; rw [Nat.eq_zero_of_le_zero hs]; simp [asyncTraj_zero],
    fun _ _ h ↦ by simp at h⟩

private lemma simPrefixInv_end {E G B : Type*} {T : ℕ} {Q : List (ℕ × ℕ)} (hQ : ValidSchedule T Q)
    (algApply : E → G → E → E) (gradFn : B → E → G) (x₀ : E) (batches : ℕ → B)
    {st : SimAsyncState E G} {acc : List E}
    (hinv : SimPrefixInv Q algApply gradFn x₀ batches Q st acc) :
    st.stage ≤ T ∧ st.state = asyncTraj x₀ (scheduleReadStage Q) (gradAtStage Q gradFn batches)
      algApply st.stage ∧ acc.length = st.stage + 1 ∧ (∀ s ≤ st.stage, acc[s]? =
        some (asyncTraj x₀ (scheduleReadStage Q) (gradAtStage Q gradFn batches) algApply s)) ∧
    (∀ w < T, st.applyStage w = some (scheduleReadStage Q w) ∧
      st.gradients (scheduleReadStage Q w, w) = some (gradAtStage Q gradFn batches w (asyncTraj x₀
        (scheduleReadStage Q) (gradAtStage Q gradFn batches) algApply (scheduleReadStage Q w)),
        asyncTraj x₀ (scheduleReadStage Q) (gradAtStage Q gradFn batches) algApply
          (scheduleReadStage Q w))) := by
  rcases hinv with ⟨hempty, hnonempty, hstate, hlen, hacc, hmaps⟩
  refine ⟨?_, hstate, hlen, hacc, fun w hw ↦ ?_⟩
  · by_cases hnil : Q = []
    · rw [hempty hnil]; exact Nat.zero_le T
    · rcases hnonempty hnil with ⟨p, hp, hpeq⟩; rw [← hpeq]; exact (hQ.fst_lt hp).le
  · rcases hQ.exists_mem_snd hw with ⟨r, hr⟩
    rw [hQ.scheduleReadStage_eq_of_mem hr]; exact hmaps r w hr

/-- Main loop invariant of the sequential simulator (`for [r, w] in Q`): for any valid schedule `Q`
of horizon `T`, `simLoop` succeeds (`some st`), reaches `st.stage ≤ T` with `st.state = X st.stage`,
and populates `applyStage w` and `gradients (scheduleReadStage Q w, w)` for every `w < T`. -/
theorem simLoop_invariant {E G B : Type*} {T : ℕ} {Q : List (ℕ × ℕ)}
    (hQ : ValidSchedule T Q) (algApply : E → G → E → E) (gradFn : B → E → G)
    (x₀ : E) (batches : ℕ → B) :
    let X := asyncTraj x₀ (scheduleReadStage Q) (gradAtStage Q gradFn batches) algApply
    ∃ st : SimAsyncState E G, simLoop algApply gradFn x₀ batches Q = some st ∧
      st.stage ≤ T ∧ st.state = X st.stage ∧ (∀ w < T, st.applyStage w =
        some (scheduleReadStage Q w) ∧ st.gradients (scheduleReadStage Q w, w) =
          some (gradAtStage Q gradFn batches w (X (scheduleReadStage Q w)),
            X (scheduleReadStage Q w))) := by
  rcases simLoopAuxTrace_inv hQ algApply gradFn x₀ batches [] Q (simInitState x₀) [x₀] rfl
      (simInit_prefixInv Q algApply gradFn x₀ batches) with ⟨st, acc, htrace, hinv⟩
  rcases simPrefixInv_end hQ algApply gradFn x₀ batches hinv with ⟨hle, hstate, _, _, hmaps⟩
  have hfst := simLoopAuxTrace_fst algApply gradFn batches 0 Q (simInitState x₀) [x₀]
  simp only [List.length_nil] at htrace; rw [htrace] at hfst; simp only [Option.map_some] at hfst
  exact ⟨st, (simLoop_def _ _ _ _ _).trans hfst.symm, hle, hstate, hmaps⟩

/-- Full trajectory correctness of the completed sequential simulator: for any valid schedule `Q`
of horizon `T`, `simCompleteTrajectory` succeeds, returns the final state `X_T`, and its logged
state list `[X_0, ..., X_T]` agrees element-by-element with `asyncTraj`. -/
theorem simCompleteTrajectory_eq_asyncTraj {E G B : Type*} {T : ℕ} {Q : List (ℕ × ℕ)}
    (hQ : ValidSchedule T Q) (algApply : E → G → E → E) (gradFn : B → E → G)
    (x₀ : E) (batches : ℕ → B) :
    let X := asyncTraj x₀ (scheduleReadStage Q) (gradAtStage Q gradFn batches) algApply
    ∃ st : SimAsyncState E G, ∃ traj : List E,
      simCompleteTrajectory algApply gradFn x₀ batches Q = some (st, traj) ∧
      st.stage = T ∧ st.state = X T ∧ traj.length = T + 1 ∧ (∀ s ≤ T, traj[s]? = some (X s)) := by
  rcases simLoopAuxTrace_inv hQ algApply gradFn x₀ batches [] Q (simInitState x₀) [x₀] rfl
      (simInit_prefixInv Q algApply gradFn x₀ batches) with ⟨st1, acc1, hloop, hinv1⟩
  rcases simPrefixInv_end hQ algApply gradFn x₀ batches hinv1 with
    ⟨hst1_le, hstate1, hlen1, hacc1, hmaps1⟩
  simp only [List.length_nil] at hloop
  rcases simCatchUpStepsTrace_invariant hQ algApply gradFn x₀ batches T (Q.length - st1.stage)
      st1 acc1 (by rw [hQ.length_eq]; omega) hstate1 hlen1 hacc1 (fun s _ hs ↦ hmaps1 s hs) with
    ⟨st2, acc2, hcu, hstage2, _, _, hstate2, hlen2, hacc2⟩
  have hstage2_eq : st2.stage = T := by rw [hstage2, hQ.length_eq]; omega
  refine ⟨st2, acc2, ?_, hstage2_eq, ?_, ?_, fun s hs ↦ hacc2 s (by omega)⟩
  · rw [simCompleteTrajectory_def, hloop]; exact hcu
  · simpa [hstage2_eq] using hstate2
  · simpa [hstage2_eq] using hlen2

/-- State-equivalence theorem for `simComplete`: the sequential simulator with final flush returns
`some st` with `st.stage = T` and `st.state = asyncTraj ... T`. -/
theorem simComplete_eq_asyncTraj {E G B : Type*} {T : ℕ} {Q : List (ℕ × ℕ)}
    (hQ : ValidSchedule T Q) (algApply : E → G → E → E) (gradFn : B → E → G)
    (x₀ : E) (batches : ℕ → B) :
    ∃ st : SimAsyncState E G, simComplete algApply gradFn x₀ batches Q = some st ∧ st.stage = T ∧
      st.state = asyncTraj x₀ (scheduleReadStage Q) (gradAtStage Q gradFn batches) algApply T := by
  rcases simCompleteTrajectory_eq_asyncTraj hQ algApply gradFn x₀ batches with
    ⟨st, traj, htraj, hstage, hstate, _, _⟩
  have hfst := simCompleteTrajectory_fst algApply gradFn x₀ batches Q
  rw [htraj] at hfst; exact ⟨st, hfst.symm, hstage, hstate⟩

/-- Exact equivalence between the completed sequential simulator instantiated with Picky SGD
(`pickyApply`) and `pickyNonconvexIter` across the entire trajectory `s = 0, ..., T`. -/
theorem simCompleteTrajectory_eq_pickyNonconvexIter {E B : Type*}
    [NormedAddCommGroup E] [Module ℝ E] {T : ℕ} {Q : List (ℕ × ℕ)} (hQ : ValidSchedule T Q)
    (gradFn : B → E → E) (x₀ : E) (batches : ℕ → B) (β ε η : ℝ) :
    let X := asyncTraj x₀ (scheduleReadStage Q) (gradAtStage Q gradFn batches) (pickyApply β ε η)
    let gSeq : ℕ → Unit → E := fun w _ ↦ gradAtStage Q gradFn batches w (X (scheduleReadStage Q w))
    ∃ st : SimAsyncState E E, ∃ traj : List E,
      simCompleteTrajectory (pickyApply β ε η) gradFn x₀ batches Q = some (st, traj) ∧
      st.stage = T ∧ traj.length = T + 1 ∧
      ∀ s ≤ T, traj[s]? =
        some (pickyNonconvexIter (scheduleDelay Q) β ε η (fun _ ↦ x₀) gSeq s ()) := by
  rcases simCompleteTrajectory_eq_asyncTraj hQ (pickyApply β ε η) gradFn x₀ batches with
    ⟨st, traj, htraj, hstage, _, hlen, hacc⟩
  refine ⟨st, traj, htraj, hstage, hlen, fun s hs ↦ ?_⟩
  rw [hacc s hs]
  exact congrArg some (asyncTraj_pickyApply_eq_pickyNonconvexIter x₀ (scheduleReadStage Q)
    hQ.scheduleReadStage_le (gradAtStage Q gradFn batches) β ε η s ())

end SimulateAsyncProofs

section SimulationWitness

/-- Concrete 2-worker concurrent schedule of horizon `T = 3` sorting lexicographically to
`Q = [(0, 0), (0, 2), (1, 1)]` (`ValidSchedule 3 Q`), where `simLoop` stops early at `stage = 1 < 3`
(with `F[0] = 0 = S < 1 = r` and two pairs sharing `r = 0`), and `simCompleteTrajectory`
produces the exact 4-state trajectory `[0, -1/4, -15/16, -23/16]`. -/
theorem witness_simGen_and_simulateAsync :
    let Q : List (ℕ × ℕ) := [(0, 0), (0, 2), (1, 1)]
    let gradFn : ℕ → ℝ → ℝ := fun b x ↦ (b + 1 : ℝ) + x
    let batches : ℕ → ℕ := fun i ↦ i
    ValidSchedule 3 Q ∧
    (∃ stGen : SimGenState 2, Relation.ReflTransGen (SimGenStep 2) (simGenInit 2 3) stGen ∧
      stGen.tasks = 0 ∧ (∀ k : Fin 2, stGen.workers k = .idle) ∧ sortLex stGen.queue = Q) ∧
    (∃ stLoop, simLoop (pickyApply 1 2 (1/4)) gradFn (0 : ℝ) batches Q = some stLoop ∧
      stLoop.stage = 1 ∧ stLoop.applyStage 0 = some 0) ∧
    (∃ stEnd, simCompleteTrajectory (pickyApply 1 2 (1/4)) gradFn (0 : ℝ) batches Q =
      some (stEnd, [0, -1/4, -15/16, -23/16]) ∧ stEnd.stage = 3) := by
  have hQ : ValidSchedule 3 [(0, 0), (0, 2), (1, 1)] :=
    ⟨by decide, by decide, List.Perm.symm (by decide : [0, 1, 2].Perm [0, 2, 1])⟩
  refine ⟨hQ, ?_, ?_, ?_⟩
  · let w0 : Fin 2 := 0; let w1 : Fin 2 := 1
    let u := @Function.update (Fin 2) (fun _ ↦ SimGenPhase)
    let s0 := simGenInit 2 3
    let st1 : SimGenState 2 := { s0 with tasks := 2, workers := u s0.workers w0 .readingStage }
    let st2 : SimGenState 2 := { st1 with workers := u st1.workers w0 (.computing 0) }
    let s3 : SimGenState 2 := { st2 with tasks := 1, workers := u st2.workers w1 .readingStage }
    let s4 : SimGenState 2 := { s3 with workers := u s3.workers w1 (.computing 0) }
    let s5 : SimGenState 2 := { s4 with stage := 1, workers := u s4.workers w0 (.appending 0 0) }
    let s6 : SimGenState 2 := { s5 with queue := [(0, 0)], workers := u s5.workers w0 .idle }
    let s7 : SimGenState 2 := { s6 with tasks := 0, workers := u s6.workers w0 .readingStage }
    let s8 : SimGenState 2 := { s7 with workers := u s7.workers w0 (.computing 1) }
    let s9 : SimGenState 2 := { s8 with stage := 2, workers := u s8.workers w0 (.appending 1 1) }
    let s10 : SimGenState 2 :=
      { s9 with queue := [(0, 0), (1, 1)], workers := u s9.workers w0 .idle }
    let s11 : SimGenState 2 := { s10 with stage := 3, workers := u s10.workers w1 (.appending 0 2) }
    let s12 : SimGenState 2 :=
      { s11 with queue := [(0, 0), (1, 1), (0, 2)], workers := u s11.workers w1 .idle }
    have hr : Relation.ReflTransGen (SimGenStep 2) s0 s12 :=
      .head (.claimTask s0 w0 rfl (by decide)) <| .head (.readStage st1 w0 rfl) <|
      .head (.claimTask st2 w1 rfl (by decide)) <| .head (.readStage s3 w1 rfl) <|
      .head (.writeStage s4 w0 0 rfl) <| .head (.appendPair s5 w0 0 0 rfl) <|
      .head (.claimTask s6 w0 rfl (by decide)) <| .head (.readStage s7 w0 rfl) <|
      .head (.writeStage s8 w0 1 rfl) <| .head (.appendPair s9 w0 1 1 rfl) <|
      .head (.writeStage s10 w1 0 rfl) <| .single (.appendPair s11 w1 0 2 rfl)
    exact ⟨s12, hr, rfl, fun k ↦ by fin_cases k <;> rfl, rfl⟩
  · rcases simLoop_invariant hQ (pickyApply 1 2 (1/4)) (fun b x ↦ (b + 1 : ℝ) + x)
      (0 : ℝ) (fun i ↦ i) with ⟨st, hloop, _, _, hmaps⟩
    have hl := hloop
    rw [simLoop_def] at hl
    simp only [simLoopAux_cons, simLoopAux_nil, simStep_def, simCatchUpSteps_zero,
      simCatchUpSteps_succ, simCatchUpOne_def, simInitState_stage, simInitState_state,
      Nat.sub_zero, ↓reduceIte, pickyApply_apply] at hl
    norm_num at hl
    exact ⟨st, hloop, by rw [← hl], (hmaps 0 (by decide)).1⟩
  · rcases simCompleteTrajectory_eq_asyncTraj hQ (pickyApply 1 2 (1/4))
        (fun b x ↦ (b + 1 : ℝ) + x) (0 : ℝ) (fun i ↦ i) with
      ⟨st, traj, htraj, hst, _, hlen, hacc⟩
    let Q : List (ℕ × ℕ) := [(0, 0), (0, 2), (1, 1)]
    let X := asyncTraj (0 : ℝ) (scheduleReadStage Q)
      (gradAtStage Q (fun b x ↦ (b + 1 : ℝ) + x) (fun i ↦ i)) (pickyApply 1 2 (1/4))
    have h1 : X 1 = -1 / 4 := by
      have hr0 : scheduleReadStage Q 0 = 0 := rfl; have hb0 : scheduleBatchPos Q 0 = 0 := rfl
      rw [show X 1 = _ from asyncTraj_succ 0 _ _ _ (w := 0) (by decide)]
      simp only [asyncTraj_zero, gradAtStage_apply, hr0, hb0, pickyApply_apply]; norm_num
    have h2 : X 2 = -15 / 16 := by
      have hr1 : scheduleReadStage Q 1 = 1 := rfl; have hb1 : scheduleBatchPos Q 1 = 2 := rfl
      rw [show X 2 = _ from asyncTraj_succ 0 _ _ _ (w := 1) (by decide), hr1]
      dsimp only [X] at h1 ⊢; rw [h1]; simp only [gradAtStage_apply, hb1, pickyApply_apply]
      norm_num
    have h3 : X 3 = -23 / 16 := by
      have hr2 : scheduleReadStage Q 2 = 0 := rfl; have hb2 : scheduleBatchPos Q 2 = 1 := rfl
      rw [show X 3 = _ from asyncTraj_succ 0 _ _ _ (w := 2) (by decide), hr2]
      dsimp only [X] at h2 ⊢; rw [h2]
      simp only [asyncTraj_zero, gradAtStage_apply, hb2, pickyApply_apply]
      norm_num
    have hlist : traj = [0, -1 / 4, -15 / 16, -23 / 16] := by
      have ht0 : traj[0]? = some (0 : ℝ) := by simpa [asyncTraj_zero] using hacc 0 (by decide)
      have ht1 := hacc 1 (by decide); have ht2 := hacc 2 (by decide); have ht3 := hacc 3 (by decide)
      dsimp only [X, Q] at h1 h2 h3; rw [h1] at ht1; rw [h2] at ht2; rw [h3] at ht3
      match traj, hlen with
      | [_, _, _, _], _ => simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at ht0 ht1 ht2 ht3; subst ht0 ht1 ht2 ht3; rfl
    exact ⟨st, hlist ▸ htraj, hst⟩

end SimulationWitness

end Papers.arxiv_2106_11879
