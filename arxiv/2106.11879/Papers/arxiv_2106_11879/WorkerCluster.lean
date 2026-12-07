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

/-!
# Parameter-Server Multi-Worker Picky SGD Verification (`alg:sgd-with-delays-worker`)

Correctness proofs, zero-extra-query invariant, schedule execution bridge to `NonconvexModel`,
and a 2-worker trace witness for the efficient worker implementation of Picky SGD
(`\cref{S:efficient}` / `\cref{alg:sgd-with-delays-worker}`) in `arXiv:2106.11879v2`, modeling each
worker's server query, threshold test, conditional gradient send, and local update as an atomic
server turn (`ClusterStep`).

## Main declarations

* `Papers.arxiv_2106_11879.pickyNonconvexIter_congr`: horizon congruence for
  `pickyNonconvexIter`.
* `Papers.arxiv_2106_11879.cluster_event_eq_pickyNonconvexIter` and
  `Papers.arxiv_2106_11879.cluster_commit_eq_pickyNonconvexIter`: event-indexed and
  commit-indexed equivalence between reachable `ClusterState` executions and `pickyNonconvexIter`.
* `Papers.arxiv_2106_11879.cluster_worker_no_extra_query`: verifies that after each check step,
  the worker's local state equals `st'.serverX` without a second server query.
* `Papers.arxiv_2106_11879.execWorkerSched_eq_pickyNonconvexIter` and
  `Papers.arxiv_2106_11879.workerSched_matches_nonconvexModel`: bridge from oblivious worker
  schedules to `IsDelayedStochasticGrad` and expected descent in `NonconvexModel.lean`.
* `Papers.arxiv_2106_11879.witness_worker_two_workers`: non-vacuity 2-worker cluster witness
  with both accepted and stale rejected updates.

## Source correspondence

* `supplementary_neurips.tex`, ``:
  `cluster_event_eq_pickyNonconvexIter`, `cluster_commit_eq_pickyNonconvexIter`,
  `cluster_worker_no_extra_query`, `execWorkerSched_eq_pickyNonconvexIter`,
  `workerSched_matches_nonconvexModel`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2106_11879

section WorkerClusterProofs

/-- Congruence for `pickyNonconvexIter` when delays, gradients, and initial point agree up to `N`.
-/
theorem pickyNonconvexIter_congr {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {d₁ d₂ : ℕ → ℕ} {β ε η : ℝ} {x₀₁ x₀₂ : Ω → E} {g₁ g₂ : ℕ → Ω → E} {ω : Ω} {N : ℕ}
    (hd : ∀ t < N, d₁ t = d₂ t) (hx₀ : x₀₁ ω = x₀₂ ω) (hg : ∀ t < N, g₁ t ω = g₂ t ω) :
    ∀ t ≤ N, pickyNonconvexIter d₁ β ε η x₀₁ g₁ t ω =
      pickyNonconvexIter d₂ β ε η x₀₂ g₂ t ω := by
  intro t ht; induction t using Nat.strong_induction_on with
  | ind k ih => cases k with
      | zero => rw [pickyNonconvexIter_zero, pickyNonconvexIter_zero, hx₀]
      | succ m =>
          have hm_lt : m < N := lt_of_lt_of_le (Nat.lt_succ_self m) ht
          have hmd : pickyNonconvexIter d₁ β ε η x₀₁ g₁ (m - d₁ m) ω =
              pickyNonconvexIter d₂ β ε η x₀₂ g₂ (m - d₂ m) ω := by
            rw [← hd m hm_lt]
            exact ih (m - d₁ m) (Nat.lt_succ_of_le (Nat.sub_le m (d₁ m)))
              (lt_of_le_of_lt (Nat.sub_le m (d₁ m)) hm_lt).le
          rw [pickyNonconvexIter_succ, pickyNonconvexIter_succ,
            ih m (Nat.lt_succ_self m) hm_lt.le, hmd, hg m hm_lt]

private lemma logDelay_append_left {E : Type*} (log : List (ℕ × E)) (p : ℕ × E)
    {t : ℕ} (ht : t < log.length) : logDelay (log ++ [p]) t = logDelay log t := by
  rw [logDelay_def, logDelay_def, List.getElem?_append_left ht]

private lemma logGrad_append_left {E : Type*} [Zero E] (log : List (ℕ × E)) (p : ℕ × E)
    {t : ℕ} (ht : t < log.length) : logGrad (log ++ [p]) t = logGrad log t := by
  rw [logGrad_def, logGrad_def, List.getElem?_append_left ht]

private lemma pickyNonconvexIter_append_congr {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (x₀ : E) (β ε η : ℝ) (log : List (ℕ × E)) (p : ℕ × E) :
    ∀ t ≤ log.length,
      pickyNonconvexIter (logDelay (log ++ [p])) β ε η (fun _ ↦ x₀)
        (fun s (_ : Unit) ↦ logGrad (log ++ [p]) s) t () =
      pickyNonconvexIter (logDelay log) β ε η (fun _ ↦ x₀)
        (fun s (_ : Unit) ↦ logGrad log s) t () :=
  pickyNonconvexIter_congr (fun _ ht ↦ logDelay_append_left log p ht) rfl
    (fun _ ht ↦ logGrad_append_left log p ht)

private def WorkerMatch {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (x₀ : E) (β ε η : ℝ) (ev cm : List (ℕ × E)) : WorkerPhase E → Prop
  | .uninit => True
  | .ready x rEv rCm | .computed x _ rEv rCm => rEv ≤ ev.length ∧ rCm ≤ cm.length ∧
      x = pickyNonconvexIter (logDelay ev) β ε η (fun _ ↦ x₀) (fun t _ ↦ logGrad ev t) rEv () ∧
      x = pickyNonconvexIter (logDelay cm) β ε η (fun _ ↦ x₀) (fun t _ ↦ logGrad cm t) rCm ()

private def ClusterInv {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (x₀ : E) (β ε η : ℝ) {n : ℕ} (st : ClusterState E n) : Prop :=
  st.serverX = pickyNonconvexIter (logDelay st.events) β ε η (fun _ ↦ x₀)
    (fun t _ ↦ logGrad st.events t) st.events.length () ∧
  st.serverX = pickyNonconvexIter (logDelay st.commits) β ε η (fun _ ↦ x₀)
    (fun t _ ↦ logGrad st.commits t) st.commits.length () ∧
  (∀ t < st.events.length, ∀ p, st.events[t]? = some p → p.1 ≤ t) ∧
  (∀ c < st.commits.length, ∀ p, st.commits[c]? = some p → p.1 ≤ c) ∧
  (∀ k : Fin n, WorkerMatch x₀ β ε η st.events st.commits (st.workers k))

private lemma workerMatch_append_ev {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (x₀ : E) (β ε η : ℝ) (ev cm : List (ℕ × E)) (p : ℕ × E) {ph : WorkerPhase E}
    (hm : WorkerMatch x₀ β ε η ev cm ph) : WorkerMatch x₀ β ε η (ev ++ [p]) cm ph := by
  have hc := pickyNonconvexIter_append_congr x₀ β ε η ev p
  cases ph with | uninit => trivial | ready _ rEv _ | computed _ _ rEv _ =>
    rcases hm with ⟨h1, h2, h3, h4⟩; exact ⟨by simp; omega, h2, h3.trans (hc rEv h1).symm, h4⟩

private lemma workerMatch_append_cm {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (x₀ : E) (β ε η : ℝ) (ev cm : List (ℕ × E)) (p : ℕ × E) {ph : WorkerPhase E}
    (hm : WorkerMatch x₀ β ε η ev cm ph) : WorkerMatch x₀ β ε η ev (cm ++ [p]) ph := by
  have hc := pickyNonconvexIter_append_congr x₀ β ε η cm p
  cases ph with | uninit => trivial | ready _ _ rCm | computed _ _ _ rCm =>
    rcases hm with ⟨h1, h2, h3, h4⟩; exact ⟨h1, by simp; omega, h3, h4.trans (hc rCm h2).symm⟩

private lemma log_append_bd {E : Type*} (log : List (ℕ × E)) (r : ℕ) (g : E)
    (hbd : ∀ t < log.length, ∀ p, log[t]? = some p → p.1 ≤ t) (hr : r ≤ log.length) :
    ∀ t < (log ++ [(r, g)]).length, ∀ p, (log ++ [(r, g)])[t]? = some p → p.1 ≤ t := by
  intro t ht p hp; rw [List.length_append, List.length_singleton] at ht
  by_cases htl : t < log.length
  · rw [List.getElem?_append_left htl] at hp; exact hbd t htl p hp
  · have hteq : t = log.length := by omega
    subst hteq; simp only [List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at hp; subst hp; exact hr

private lemma picky_append_accept_step {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (x₀ srv x g : E) (β ε η : ℝ) (log : List (ℕ × E)) (r : ℕ) (hr : r ≤ log.length)
    (hsrv : srv = pickyNonconvexIter (logDelay log) β ε η (fun _ ↦ x₀)
      (fun t _ ↦ logGrad log t) log.length ())
    (hx : x = pickyNonconvexIter (logDelay log) β ε η (fun _ ↦ x₀)
      (fun t _ ↦ logGrad log t) r ()) (hcond : ‖x - srv‖ ≤ ε / (2 * β)) :
    srv - η • g = pickyNonconvexIter (logDelay (log ++ [(r, g)])) β ε η (fun _ ↦ x₀)
      (fun t _ ↦ logGrad (log ++ [(r, g)]) t) (log.length + 1) () := by
  have hc := pickyNonconvexIter_append_congr x₀ β ε η log (r, g)
  rw [pickyNonconvexIter_succ, hc log.length le_rfl, ← hsrv,
    logDelay_append_singleton_length, Nat.sub_sub_self hr, hc r hr, ← hx,
    logGrad_append_singleton_length, norm_sub_rev srv x]
  exact (ite_eq_left_iff.mpr fun h ↦ absurd hcond h).symm

private lemma clusterStep_preserves_inv {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {x₀ : E} {β ε η : ℝ} {n : ℕ} {st st' : ClusterState E n}
    (hinv : ClusterInv x₀ β ε η st) (hstep : ClusterStep β ε η n st st') :
    ClusterInv x₀ β ε η st' := by
  rcases hinv with ⟨hsev, hscm, hev_bd, hcm_bd, hworkers⟩
  cases hstep with
  | initQuery k _ =>
      refine ⟨hsev, hscm, hev_bd, hcm_bd, fun j ↦ ?_⟩; by_cases hjk : j = k
      · subst hjk; simp only [Function.update_self]; exact ⟨le_rfl, le_rfl, hsev, hscm⟩
      · dsimp only; rw [Function.update_of_ne hjk]; exact hworkers j
  | computeGrad j x g rEv rCm hj =>
      refine ⟨hsev, hscm, hev_bd, hcm_bd, fun i ↦ ?_⟩; by_cases hij : i = j
      · subst hij; simp only [Function.update_self]; have h := hworkers i; rw [hj] at h; exact h
      · dsimp only; rw [Function.update_of_ne hij]; exact hworkers i
  | checkAccept k x g rEv rCm hk hcond =>
      have hwk := hworkers k; rw [hk] at hwk; rcases hwk with ⟨hrEv_le, hrCm_le, hx_ev, hx_cm⟩
      have hnext_ev := picky_append_accept_step x₀ st.serverX x g β ε η st.events rEv hrEv_le
        hsev hx_ev hcond
      have hnext_cm := picky_append_accept_step x₀ st.serverX x g β ε η st.commits rCm hrCm_le
        hscm hx_cm hcond
      refine ⟨by simpa using hnext_ev, by simpa using hnext_cm,
        log_append_bd st.events rEv g hev_bd hrEv_le,
        log_append_bd st.commits rCm g hcm_bd hrCm_le, fun j ↦ ?_⟩
      by_cases hjk : j = k
      · subst hjk; simp only [Function.update_self]; exact ⟨by simp, by simp, hnext_ev, hnext_cm⟩
      · dsimp only; rw [Function.update_of_ne hjk]
        exact workerMatch_append_cm x₀ β ε η (st.events ++ [(rEv, g)]) st.commits (rCm, g)
          (workerMatch_append_ev x₀ β ε η st.events st.commits (rEv, g) (hworkers j))
  | checkReject k x g rEv rCm hk hcond =>
      have hwk := hworkers k; rw [hk] at hwk; rcases hwk with ⟨hrEv_le, _, hx_ev, _⟩
      let ev' := st.events ++ [(rEv, g)]
      have hev_c := pickyNonconvexIter_append_congr x₀ β ε η st.events (rEv, g)
      have hnext_ev : st.serverX = pickyNonconvexIter (logDelay ev') β ε η (fun _ ↦ x₀)
          (fun t _ ↦ logGrad ev' t) (st.events.length + 1) () := by
        rw [pickyNonconvexIter_succ, hev_c st.events.length le_rfl, ← hsev,
          show logDelay ev' st.events.length = st.events.length - rEv by simp [ev'],
          Nat.sub_sub_self hrEv_le, hev_c rEv hrEv_le, ← hx_ev, norm_sub_rev st.serverX x]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hcond)).symm
      refine ⟨by simpa [ev'] using hnext_ev, hscm,
        log_append_bd st.events rEv g hev_bd hrEv_le, hcm_bd, fun j ↦ ?_⟩
      by_cases hjk : j = k
      · subst hjk; simp only [Function.update_self]; exact ⟨by simp, le_rfl, hnext_ev, hscm⟩
      · dsimp only; rw [Function.update_of_ne hjk]
        exact workerMatch_append_ev x₀ β ε η st.events st.commits (rEv, g) (hworkers j)

private lemma clusterReachable_inv {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {x₀ : E} {β ε η : ℝ} {n : ℕ} {st : ClusterState E n}
    (hreach : Relation.ReflTransGen (ClusterStep β ε η n) (clusterInit x₀ n) st) :
    ClusterInv x₀ β ε η st := by
  induction hreach with
  | refl => exact ⟨by simp, by simp,
      fun _ h ↦ by simp at h, fun _ h ↦ by simp at h,
      fun _ ↦ by simp [WorkerMatch]⟩
  | tail _ hstep ih => exact clusterStep_preserves_inv ih hstep

/-- Event-indexed equivalence: along any multi-worker execution reachable from `clusterInit x₀ n`,
the parameter server's state coincides with `pickyNonconvexIter` indexed by worker check events
with causal delays `logDelay st.events`. -/
theorem cluster_event_eq_pickyNonconvexIter {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {x₀ : E} {β ε η : ℝ} {n : ℕ} {st : ClusterState E n}
    (hreach : Relation.ReflTransGen (ClusterStep β ε η n) (clusterInit x₀ n) st) :
    (∀ t, logDelay st.events t ≤ t) ∧
    st.serverX = pickyNonconvexIter (logDelay st.events) β ε η (fun _ ↦ x₀)
      (fun t _ ↦ logGrad st.events t) st.events.length () :=
  ⟨logDelay_le st.events, (clusterReachable_inv hreach).1⟩

/-- Commit-indexed equivalence: along any reachable multi-worker execution, the parameter server's
state also coincides with `pickyNonconvexIter` compressed to accepted server updates `st.commits`,
with causal delays `logDelay st.commits`. -/
theorem cluster_commit_eq_pickyNonconvexIter {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {x₀ : E} {β ε η : ℝ} {n : ℕ} {st : ClusterState E n}
    (hreach : Relation.ReflTransGen (ClusterStep β ε η n) (clusterInit x₀ n) st) :
    (∀ c, logDelay st.commits c ≤ c) ∧
    st.serverX = pickyNonconvexIter (logDelay st.commits) β ε η (fun _ ↦ x₀)
      (fun c _ ↦ logGrad st.commits c) st.commits.length () :=
  ⟨logDelay_le st.commits, (clusterReachable_inv hreach).2.1⟩

/-- Zero-extra-query invariant: after any `checkAccept` or `checkReject` transition of worker `k`,
its local iterate matches `st'.serverX` without re-querying the server. -/
theorem cluster_worker_no_extra_query {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {x₀ : E} {β ε η : ℝ} {n : ℕ} {st st' : ClusterState E n} {k : Fin n}
    {x g x' : E} {rEv rCm rEv' rCm' : ℕ}
    (hreach : Relation.ReflTransGen (ClusterStep β ε η n) (clusterInit x₀ n) st)
    (hstep : ClusterStep β ε η n st st') (hpre : st.workers k = .computed x g rEv rCm)
    (hpost : st'.workers k = .ready x' rEv' rCm') :
    x' = st'.serverX ∧ rEv' = st'.events.length ∧ rCm' = st'.commits.length ∧
    st'.serverX = pickyNonconvexIter (logDelay st'.events) β ε η (fun _ ↦ x₀)
      (fun t _ ↦ logGrad st'.events t) st'.events.length () := by
  have hinv' := clusterStep_preserves_inv (clusterReachable_inv hreach) hstep
  cases hstep with
  | initQuery j hj | computeGrad j _ _ _ _ hj =>
      by_cases hjk : j = k <;> [subst hjk; skip]
      · rw [hj] at hpre; cases hpre
      · dsimp only at hpost; rw [Function.update_of_ne (Ne.symm hjk), hpre] at hpost; cases hpost
  | checkAccept j _ _ _ _ _ _ | checkReject j _ _ _ _ _ _ =>
      by_cases hjk : j = k <;> [subst hjk; skip]
      · simp only [Function.update_self, WorkerPhase.ready.injEq] at hpost
        rcases hpost with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, by simp, by simp, hinv'.1⟩
      · dsimp only at hpost; rw [Function.update_of_ne (Ne.symm hjk), hpre] at hpost; cases hpost

private lemma pickyNonconvexIter_unit_eq {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (d : ℕ → ℕ) (β ε η : ℝ) (x₀ : Ω → E) (g : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    pickyNonconvexIter d β ε η (fun _ ↦ x₀ ω) (fun s (_ : Unit) ↦ g s ω) t () =
      pickyNonconvexIter d β ε η x₀ g t ω := by
  induction t using Nat.strong_induction_on with | ind k ih => cases k with
  | zero => rw [pickyNonconvexIter_zero, pickyNonconvexIter_zero]
  | succ m => rw [pickyNonconvexIter_succ, pickyNonconvexIter_succ, ih m (Nat.lt_succ_self m),
      ih (m - d m) (Nat.lt_succ_of_le (Nat.sub_le m (d m)))]

private lemma clusterCheckUpdate_events {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (β ε η : ℝ) {n : ℕ} (st : ClusterState E n) (k : Fin n) (x g : E) (rEv rCm : ℕ) :
    (clusterCheckUpdate β ε η st k x g rEv rCm).events = st.events ++ [(rEv, g)] := by
  rw [clusterCheckUpdate_def]; split_ifs <;> rfl

private lemma clusterCheckUpdate_step {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (β ε η : ℝ) {n : ℕ} (st : ClusterState E n) (k : Fin n) (x g : E) (rEv rCm : ℕ)
    (hwk : st.workers k = .computed x g rEv rCm) :
    ClusterStep β ε η n st (clusterCheckUpdate β ε η st k x g rEv rCm) := by
  rw [clusterCheckUpdate_def]; by_cases hcond : ‖x - st.serverX‖ ≤ ε / (2 * β)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]; exact .checkAccept st k x g rEv rCm hwk hcond
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]; exact .checkReject st k x g rEv rCm hwk
      (not_le.mp hcond)

private lemma clusterCheckUpdate_worker_self {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (β ε η : ℝ) {n : ℕ} (st : ClusterState E n) (k : Fin n) (x g : E) (rEv rCm : ℕ) :
    ∃ x' rCm', (clusterCheckUpdate β ε η st k x g rEv rCm).workers k =
      .ready x' (st.events.length + 1) rCm' := by
  rw [clusterCheckUpdate_def]; split_ifs
  · exact ⟨st.serverX - η • g, st.commits.length + 1, by simp⟩
  · exact ⟨st.serverX, st.commits.length, by simp⟩

private lemma clusterCheckUpdate_worker_ne {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (β ε η : ℝ) {n : ℕ} (st : ClusterState E n) (k j : Fin n) (x g : E) (rEv rCm : ℕ)
    (hjk : j ≠ k) : (clusterCheckUpdate β ε η st k x g rEv rCm).workers j = st.workers j := by
  rw [clusterCheckUpdate_def]; split_ifs <;> simp [Function.update_of_ne hjk]

private lemma execWorkerSchedAux_spec {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (β ε η : ℝ) {n : ℕ} (gradOracle : ℕ → E → E) :
    ∀ idx sched st st' rEvs d, execWorkerSchedAux β ε η gradOracle idx sched st = some st' →
      (∀ t < st.events.length, d t = logDelay st.events t) →
      (∀ k : Fin n, match st.workers k with
        | .uninit => rEvs k = none
        | .ready _ rEv _ | .computed _ _ rEv _ => rEvs k = some rEv) →
      Relation.ReflTransGen (ClusterStep β ε η n) st st' ∧
      st'.events.length = st.events.length + schedNumChecks sched ∧
      (∀ t < st'.events.length, schedEventDelaysAux n sched st.events.length rEvs d t =
        logDelay st'.events t) := by
  intro idx sched; induction sched generalizing idx with
  | nil => intro st st' _ d hexec hd _
           simp only [execWorkerSchedAux_nil, Option.some.injEq] at hexec
           subst hexec; exact ⟨.refl, rfl, hd⟩
  | cons op rest ih =>
      intro st st' rEvs d hexec hd hr; cases op with
      | init k =>
          simp only [execWorkerSchedAux_init] at hexec; cases hwk : st.workers k with
          | ready | computed => rw [hwk] at hexec; cases hexec
          | uninit =>
              rw [hwk] at hexec
              let st1 : ClusterState E n := { st with workers := (Function.update st.workers k
                (.ready st.serverX st.events.length st.commits.length)) }
              have hr1 : ∀ j : Fin n, match st1.workers j with
                  | .uninit => Function.update rEvs k (some st.events.length) j = none
                  | .ready _ rEv _ | .computed _ _ rEv _ =>
                      Function.update rEvs k (some st.events.length) j = some rEv := fun j ↦ by
                by_cases hjk : j = k <;> [subst hjk; skip]
                · simp [st1]
                · simp only [st1, Function.update_of_ne hjk]; exact hr j
              rcases ih (idx + 1) st1 st' (Function.update rEvs k (some st.events.length)) d
                hexec hd hr1 with ⟨hreach, hlen, hdel⟩
              exact ⟨.head (.initQuery st k hwk) hreach, hlen, hdel⟩
      | compute k =>
          simp only [execWorkerSchedAux_compute] at hexec; cases hwk : st.workers k with
          | uninit | computed => rw [hwk] at hexec; cases hexec
          | ready x rEv rCm =>
              rw [hwk] at hexec
              let st1 : ClusterState E n := { st with workers := (Function.update st.workers k
                (.computed x (gradOracle idx x) rEv rCm)) }
              have hr1 : ∀ j : Fin n, match st1.workers j with
                  | .uninit => rEvs j = none
                  | .ready _ rEv' _ | .computed _ _ rEv' _ => rEvs j = some rEv' := fun j ↦ by
                by_cases hjk : j = k
                · subst hjk; simp only [st1, Function.update_self]; have h := hr j; rw [hwk] at h
                  exact h
                · simp only [st1, Function.update_of_ne hjk]; exact hr j
              rcases ih (idx + 1) st1 st' rEvs d hexec hd hr1 with ⟨hreach, hlen, hdel⟩
              exact ⟨.head (.computeGrad st k x (gradOracle idx x) rEv rCm hwk) hreach, hlen, hdel⟩
      | check k =>
          simp only [execWorkerSchedAux_check] at hexec; cases hwk : st.workers k with
          | uninit | ready => rw [hwk] at hexec; cases hexec
          | computed x g rEv rCm =>
              rw [hwk] at hexec
              have hrk : rEvs k = some rEv := by have h := hr k; rw [hwk] at h; exact h
              let st1 := clusterCheckUpdate β ε η st k x g rEv rCm
              let d' := fun t ↦ if t = st.events.length then
                st.events.length - (rEvs k).getD st.events.length else d t
              let rEvs' := Function.update rEvs k (some (st.events.length + 1))
              have hev1 := clusterCheckUpdate_events β ε η st k x g rEv rCm
              have hlen1 : st1.events.length = st.events.length + 1 := by
                rw [hev1, List.length_append, List.length_singleton]
              have hd1 : ∀ t < st1.events.length, d' t = logDelay st1.events t := fun t ht ↦ by
                rw [hev1] at ht ⊢; by_cases htl : t < st.events.length
                · dsimp only [d']; rw [ite_eq_right_iff.mpr fun h ↦ by omega, hd t htl]
                  exact (logDelay_append_left st.events (rEv, g) htl).symm
                · have hteq : t = st.events.length := by simp at ht; omega
                  subst hteq; dsimp only [d']
                  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hrk]; simp
              have hr1 : ∀ j : Fin n, match st1.workers j with
                  | .uninit => rEvs' j = none
                  | .ready _ rEv' _ | .computed _ _ rEv' _ => rEvs' j = some rEv' := fun j ↦ by
                by_cases hjk : j = k
                · subst hjk
                  rcases clusterCheckUpdate_worker_self β ε η st j x g rEv rCm with ⟨_, _, hph⟩
                  simp only [st1, hph, rEvs', Function.update_self]
                · simp only [st1, clusterCheckUpdate_worker_ne β ε η st k j x g rEv rCm hjk,
                    rEvs', Function.update_of_ne hjk]; exact hr j
              rcases ih (idx + 1) st1 st' rEvs' d' hexec hd1 hr1 with ⟨hreach, hlen, hdel⟩
              rw [hlen1] at hlen hdel
              exact ⟨.head (clusterCheckUpdate_step β ε η st k x g rEv rCm hwk) hreach,
                by rw [schedNumChecks_cons_check]; omega,
                by simpa [d', rEvs'] using hdel⟩

/-- Correctness of `execWorkerSched`: whenever an oblivious worker schedule `sched` completes, the
parameter server state equals `pickyNonconvexIter` driven by `schedEventDelays n sched`. -/
theorem execWorkerSched_eq_pickyNonconvexIter {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (β ε η : ℝ) {n : ℕ} (x₀ : E) (gradOracle : ℕ → E → E) (sched : List (WorkerOp n))
    {st : ClusterState E n} (hexec : execWorkerSched β ε η x₀ gradOracle sched = some st) :
    st.events.length = schedNumChecks sched ∧
    (∀ t < schedNumChecks sched, schedEventDelays n sched t = logDelay st.events t) ∧
    st.serverX = pickyNonconvexIter (schedEventDelays n sched) β ε η (fun _ ↦ x₀)
      (fun t _ ↦ logGrad st.events t) (schedNumChecks sched) () := by
  rw [execWorkerSched_def] at hexec
  rcases execWorkerSchedAux_spec β ε η gradOracle 0 sched (clusterInit x₀ n) st
      (fun _ ↦ none) (fun _ ↦ 0) hexec (fun _ h ↦ by simp at h)
      (fun _ ↦ by simp) with ⟨hreach, hlen, hdel⟩
  have hev_len : st.events.length = schedNumChecks sched := by simpa using hlen
  have hdel' : ∀ t < schedNumChecks sched, schedEventDelays n sched t = logDelay st.events t :=
    fun t ht ↦ hdel t (hev_len ▸ ht)
  have hcongr := pickyNonconvexIter_congr (d₁ := schedEventDelays n sched)
    (d₂ := logDelay st.events) (β := β) (ε := ε) (η := η) (x₀₁ := fun _ ↦ x₀)
    (x₀₂ := fun _ ↦ x₀) (g₁ := fun t _ ↦ logGrad st.events t)
    (g₂ := fun t _ ↦ logGrad st.events t) (ω := ())
    (fun t ht ↦ hdel' t (hev_len ▸ ht)) rfl (fun _ _ ↦ rfl) st.events.length le_rfl
  refine ⟨hev_len, hdel', ?_⟩
  rw [(cluster_event_eq_pickyNonconvexIter hreach).2, ← hcongr, hev_len]

/-- Bridge theorem from the multi-worker parameter-server implementation to the delayed stochastic
gradient model and expected one-step descent guarantee. -/
theorem workerSched_matches_nonconvexModel {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {β ε σ : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hσ0 : 0 ≤ σ)
    {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad β f gradf)
    {n : ℕ} (x₀ : Ω → E) (gradOracle : Ω → ℕ → E → E) (sched : List (WorkerOp n))
    (st : Ω → ClusterState E n)
    (hexec : ∀ ω, execWorkerSched β ε (pickyNonconvexStepSize β ε σ) (x₀ ω)
      (gradOracle ω) sched = some (st ω))
    (g : ℕ → Ω → E) (hg_eq : ∀ ω, ∀ t < schedNumChecks sched, g t ω = logGrad (st ω).events t)
    (hmodel : IsDelayedStochasticGrad P ℱ gradf (schedEventDelays n sched) x₀
      (pickyNonconvexIter (schedEventDelays n sched) β ε (pickyNonconvexStepSize β ε σ) x₀ g)
      g σ) :
    (∀ ω, (st ω).serverX = pickyNonconvexIter (schedEventDelays n sched) β ε
      (pickyNonconvexStepSize β ε σ) x₀ g (schedNumChecks sched) ω) ∧
    (∀ t, (pickyNonconvexStepSize β ε σ / 4) *
        ∫ ω, nonconvexUpdateInd gradf (schedEventDelays n sched) β ε
            (pickyNonconvexStepSize β ε σ) x₀ g t ω *
          ‖gradf (pickyNonconvexStoppedIter gradf (schedEventDelays n sched) β ε
            (pickyNonconvexStepSize β ε σ) x₀ g (t - schedEventDelays n sched t) ω)‖ ^ 2 ∂P ≤
      ∫ ω, nonconvexStepDrop f gradf (schedEventDelays n sched) β ε
        (pickyNonconvexStepSize β ε σ) x₀ g t ω ∂P) := by
  refine ⟨fun ω ↦ ?_, fun t ↦ nonconvexStepDrop_integral_ge hβ hε hσ0 hf hmodel t⟩
  rcases execWorkerSched_eq_pickyNonconvexIter β ε (pickyNonconvexStepSize β ε σ)
    (x₀ ω) (gradOracle ω) sched (hexec ω) with ⟨_, _, hsrv⟩
  have hunit := pickyNonconvexIter_unit_eq (schedEventDelays n sched) β ε
    (pickyNonconvexStepSize β ε σ) x₀ (fun t _ ↦ logGrad (st ω).events t) (schedNumChecks sched) ω
  have hcongr := pickyNonconvexIter_congr (d₁ := schedEventDelays n sched)
    (d₂ := schedEventDelays n sched) (β := β) (ε := ε) (η := pickyNonconvexStepSize β ε σ)
    (x₀₁ := x₀) (x₀₂ := x₀) (g₁ := fun t _ ↦ logGrad (st ω).events t) (g₂ := g) (ω := ω)
    (fun _ _ ↦ rfl) rfl (fun t ht ↦ (hg_eq ω t ht).symm) (schedNumChecks sched) le_rfl
  rw [hsrv, hunit, hcongr]

end WorkerClusterProofs

section WorkerWitness

/-- Concrete 2-worker parameter-server trace on `ℝ` (`β = 1`, `ε = 1`, `η = 1/4`, `x₀ = 0`)
executing an accepted update, a stale rejected update (`‖0 - (-1)‖ = 1 > 1/2`), and a second
accepted update, producing `serverX = -3/2` with `events.length = 3` and `commits.length = 2`. -/
theorem witness_worker_two_workers :
    let w0 : Fin 2 := 0; let w1 : Fin 2 := 1
    let sched : List (WorkerOp 2) :=
      [.init w0, .init w1, .compute w0, .check w0, .compute w1, .check w1, .compute w1, .check w1]
    let oracle : ℕ → ℝ → ℝ := fun idx _ ↦ if idx = 2 then 4 else if idx = 4 then 1 else 2
    ∃ st : ClusterState ℝ 2, execWorkerSched 1 1 (1 / 4) (0 : ℝ) oracle sched = some st ∧
      st.serverX = (-3 / 2 : ℝ) ∧ st.events.length = 3 ∧ st.commits.length = 2 ∧
      schedEventDelays 2 sched 0 = 0 ∧ schedEventDelays 2 sched 1 = 1 ∧
      schedEventDelays 2 sched 2 = 0 := by
  let w0 : Fin 2 := 0; let w1 : Fin 2 := 1
  let sched : List (WorkerOp 2) :=
    [.init w0, .init w1, .compute w0, .check w0, .compute w1, .check w1, .compute w1, .check w1]
  let oracle : ℕ → ℝ → ℝ := fun idx _ ↦ if idx = 2 then 4 else if idx = 4 then 1 else 2
  let stFin : ClusterState ℝ 2 :=
    { serverX := -3 / 2
      workers := Function.update (Function.update (fun _ ↦ .uninit) w0 (.ready (-1) 1 1)) w1
        (.ready (-3 / 2) 3 2)
      events := [(0, 4), (0, 1), (2, 2)], commits := [(0, 4), (1, 2)] }
  have hexec : execWorkerSched 1 1 (1 / 4) (0 : ℝ) oracle sched = some stFin := by
    dsimp only [sched, w0, w1, oracle]; rw [execWorkerSched_def]
    rw [execWorkerSchedAux_init, clusterInit_workers, execWorkerSchedAux_init]
    simp only [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), clusterInit_workers,
      clusterInit_serverX, clusterInit_events, clusterInit_commits, List.length_nil]
    rw [execWorkerSchedAux_compute]
    simp only [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self]
    rw [execWorkerSchedAux_check]
    simp only [clusterCheckUpdate_def, Function.update_self, Real.norm_eq_abs]
    rw [ite_eq_left_iff.mpr (by norm_num), execWorkerSchedAux_compute]
    simp only [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Function.update_self]
    rw [execWorkerSchedAux_check]
    simp only [clusterCheckUpdate_def, Function.update_self, Real.norm_eq_abs]
    rw [ite_eq_right_iff.mpr (by norm_num), execWorkerSchedAux_compute]
    simp only [Function.update_self]
    rw [execWorkerSchedAux_check]
    simp only [clusterCheckUpdate_def, Function.update_self, Real.norm_eq_abs]
    rw [ite_eq_left_iff.mpr (by norm_num), execWorkerSchedAux_nil]; congr 1
    simp only [stFin, ClusterState.mk.injEq]; refine ⟨by norm_num, funext fun k ↦ ?_, rfl, rfl⟩
    fin_cases k <;> [simp [w0, w1]; (simp [w0, w1]; norm_num)]
  exact ⟨stFin, hexec, rfl, rfl, rfl, by decide, by decide, by decide⟩

end WorkerWitness

end Papers.arxiv_2106_11879
