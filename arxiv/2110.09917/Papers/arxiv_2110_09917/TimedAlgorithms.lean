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

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import PaperLib.Computability.Complexity.AsymptoticCostBound
public import Papers.arxiv_2110_09917.FiniteHorizonOptimal

import Cslib.Algorithms.Lean.MergeSort.MergeSort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Timed Merge-Sort and Algorithm 1 (`solveRSPDTimed`)

Formalizes comparison-counted `mergeSortTimed` in `TimeM ℕ` and an index-based `TimeM ℕ`
implementation of Algorithm 1 (`solveRSPDTimed`), proving exact global optimality, epoch-to-epoch
monotonicity, exact operation-count upper bounds, and asymptotic complexity bounds in
`Cslib.CostIsBigO`.

## Main declarations

* `Papers.arxiv_2110_09917.mapTimed`, `Papers.arxiv_2110_09917.mergeTimed`,
  `Papers.arxiv_2110_09917.mergeSortTimed`: `TimeM ℕ` list mapping and merge sort for arbitrary
  Boolean comparators, returning a sorted permutation in at most `n * Nat.clog 2 n` comparisons.
* `Papers.arxiv_2110_09917.PrefixSchedule`, `Papers.arxiv_2110_09917.solveRSPDTimed`,
  `Papers.arxiv_2110_09917.solveRSPDTimedPlan`: index-based `TimeM ℕ` implementation of
  Algorithm 1 returning a sorted package list and a list of `K` prefix cutoff lengths without
  copying epoch lists.
* `Papers.arxiv_2110_09917.solveRSPDTimed_optimal`,
  `Papers.arxiv_2110_09917.solveRSPDTimed_sublist`,
  `Papers.arxiv_2110_09917.solveRSPDTimed_time_le`,
  `Papers.arxiv_2110_09917.solveRSPDTimed_costIsBigO`,
  `Papers.arxiv_2110_09917.solveRSPDTimed_fixedK_costIsBigO`: optimality, epoch monotonicity,
  `≤ K + 3 * n + n * Nat.clog 2 n` operation bound, joint `O(K + n log n)` bound, and
  fixed-horizon `O(n log n)` bound.

## Source correspondence

* `variants.tex` lines 73–95 (Algorithm 1): `solveRSPDTimed`, `solveRSPDTimed_optimal`,
  `solveRSPDTimed_sublist`, `solveRSPDTimed_costIsBigO`, `solveRSPDTimed_fixedK_costIsBigO`.
-/

public section
noncomputable section

open Asymptotics Cslib Filter Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM (clog2_floor_half_le clog2_half_le)

namespace Papers.arxiv_2110_09917

/-! ### Comparison-Counted `mergeSort` and List Mapping -/

section TimedPrimitives

private lemma length_take_half_lt {α : Type} (a b : α) (xs : List α) :
    ((a :: b :: xs).take ((a :: b :: xs).length / 2)).length < (a :: b :: xs).length := by
  simp; omega

private lemma length_drop_half_lt {α : Type} (a b : α) (xs : List α) :
    ((a :: b :: xs).drop ((a :: b :: xs).length / 2)).length < (a :: b :: xs).length := by
  simp; omega

/-- Linear map over a list charging `1` tick per element. -/
def mapTimed {α β : Type} (f : α → β) : List α → TimeM ℕ (List β)
  | [] => pure []
  | a :: l => do
    TimeM.tick 1
    let rest ← mapTimed f l
    pure (f a :: rest)

@[simp]
lemma mapTimed_ret {α β : Type} (f : α → β) (l : List α) :
    (mapTimed f l).ret = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [mapTimed, ih]

@[simp]
lemma mapTimed_time {α β : Type} (f : α → β) (l : List α) :
    (mapTimed f l).time = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [mapTimed, ih]; omega

/-- Comparison-counted merge on two lists for an arbitrary Boolean comparator `cmp`. -/
def mergeTimed {α : Type} (xs ys : List α) (cmp : α → α → Bool) : TimeM ℕ (List α) :=
  match xs, ys with
  | [], ys => pure ys
  | xs, [] => pure xs
  | x :: xs, y :: ys => do
    TimeM.tick 1
    if cmp x y then
      let rest ← mergeTimed xs (y :: ys) cmp
      pure (x :: rest)
    else
      let rest ← mergeTimed (x :: xs) ys cmp
      pure (y :: rest)

/-- Comparison-counted merge sort on a list for an arbitrary Boolean comparator `cmp`. -/
def mergeSortTimed {α : Type} (xs : List α) (cmp : α → α → Bool) : TimeM ℕ (List α) :=
  match xs with
  | [] => pure []
  | [a] => pure [a]
  | a :: b :: xs =>
    have h1 := length_take_half_lt a b xs
    have h2 := length_drop_half_lt a b xs
    do
      let l ← mergeSortTimed ((a :: b :: xs).take ((a :: b :: xs).length / 2)) cmp
      let r ← mergeSortTimed ((a :: b :: xs).drop ((a :: b :: xs).length / 2)) cmp
      mergeTimed l r cmp
termination_by xs.length

lemma mergeTimed_perm {α : Type} (xs ys : List α) (cmp : α → α → Bool) :
    List.Perm (mergeTimed xs ys cmp).ret (xs ++ ys) :=
  match xs, ys with
  | [], ys => by simp [mergeTimed]
  | x :: xs, [] => by simp [mergeTimed]
  | x :: xs, y :: ys => by
    unfold mergeTimed
    simp only [TimeM.ret_bind]
    split_ifs
    · exact (mergeTimed_perm xs (y :: ys) cmp).cons x
    · exact ((mergeTimed_perm (x :: xs) ys cmp).cons y).trans List.perm_middle.symm
termination_by xs.length + ys.length

lemma mergeSortTimed_perm {α : Type} (xs : List α) (cmp : α → α → Bool) :
    List.Perm (mergeSortTimed xs cmp).ret xs :=
  match xs with
  | [] => by simp [mergeSortTimed]
  | [a] => by simp [mergeSortTimed]
  | a :: b :: xs => by
    have h1 := length_take_half_lt a b xs
    have h2 := length_drop_half_lt a b xs
    unfold mergeSortTimed
    simp only [TimeM.ret_bind]
    refine (mergeTimed_perm _ _ cmp).trans ?_
    refine ((mergeSortTimed_perm _ cmp).append (mergeSortTimed_perm _ cmp)).trans ?_
    rw [List.take_append_drop]
termination_by xs.length

@[simp]
lemma mergeSortTimed_length {α : Type} (xs : List α) (cmp : α → α → Bool) :
    (mergeSortTimed xs cmp).ret.length = xs.length :=
  (mergeSortTimed_perm xs cmp).length_eq

lemma mergeTimed_pairwise {α : Type} (xs ys : List α) (cmp : α → α → Bool)
    (htot : ∀ a b, (cmp a b || cmp b a) = true)
    (htrans : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true)
    (hxs : xs.Pairwise (fun a b ↦ cmp a b = true))
    (hys : ys.Pairwise (fun a b ↦ cmp a b = true)) :
    (mergeTimed xs ys cmp).ret.Pairwise (fun a b ↦ cmp a b = true) :=
  match xs, ys with
  | [], ys => by simpa [mergeTimed] using hys
  | x :: xs, [] => by simpa [mergeTimed] using hxs
  | x :: xs, y :: ys => by
    unfold mergeTimed
    simp only [TimeM.ret_bind]
    split_ifs with h
    · simp only [TimeM.ret_bind, TimeM.ret_pure]
      rw [List.pairwise_cons]
      obtain ⟨hx_xs, hxs'⟩ := List.pairwise_cons.mp hxs
      refine ⟨fun z hz ↦ ?_, mergeTimed_pairwise xs (y :: ys) cmp htot htrans hxs' hys⟩
      have hz' := (mergeTimed_perm xs (y :: ys) cmp).mem_iff.mp hz
      rw [List.mem_append, List.mem_cons] at hz'
      rcases hz' with hzx | rfl | hzy
      · exact hx_xs z hzx
      · exact h
      · exact htrans x y z h ((List.pairwise_cons.mp hys).1 z hzy)
    · simp only [TimeM.ret_bind, TimeM.ret_pure]
      rw [List.pairwise_cons]
      obtain ⟨hy_ys, hys'⟩ := List.pairwise_cons.mp hys
      have hyx : cmp y x = true := by
        have ht := htot x y
        simp only [h, Bool.false_or] at ht
        exact ht
      refine ⟨fun z hz ↦ ?_, mergeTimed_pairwise (x :: xs) ys cmp htot htrans hxs hys'⟩
      have hz' := (mergeTimed_perm (x :: xs) ys cmp).mem_iff.mp hz
      rw [List.mem_append, List.mem_cons] at hz'
      rcases hz' with (rfl | hzx) | hzy
      · exact hyx
      · exact htrans y x z hyx ((List.pairwise_cons.mp hxs).1 z hzx)
      · exact hy_ys z hzy
termination_by xs.length + ys.length

lemma mergeSortTimed_pairwise {α : Type} (xs : List α) (cmp : α → α → Bool)
    (htot : ∀ a b, (cmp a b || cmp b a) = true)
    (htrans : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true) :
    (mergeSortTimed xs cmp).ret.Pairwise (fun a b ↦ cmp a b = true) :=
  match xs with
  | [] => by simp [mergeSortTimed]
  | [a] => by simp [mergeSortTimed]
  | a :: b :: xs => by
    have h1 := length_take_half_lt a b xs
    have h2 := length_drop_half_lt a b xs
    unfold mergeSortTimed
    simp only [TimeM.ret_bind]
    exact mergeTimed_pairwise _ _ cmp htot htrans
      (mergeSortTimed_pairwise _ cmp htot htrans)
      (mergeSortTimed_pairwise _ cmp htot htrans)
termination_by xs.length

lemma mergeTimed_time {α : Type} (xs ys : List α) (cmp : α → α → Bool) :
    (mergeTimed xs ys cmp).time ≤ xs.length + ys.length :=
  match xs, ys with
  | [], ys => by simp [mergeTimed]
  | x :: xs, [] => by simp [mergeTimed]
  | x :: xs, y :: ys => by
    unfold mergeTimed
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · have ih := mergeTimed_time xs (y :: ys) cmp
      simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
      simp only [List.length_cons] at ih
      omega
    · have ih := mergeTimed_time (x :: xs) ys cmp
      simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
      simp only [List.length_cons] at ih
      omega
termination_by xs.length + ys.length

/-- Total number of comparisons performed by `mergeSortTimed xs cmp` is at most
`xs.length * Nat.clog 2 xs.length`. -/
theorem mergeSortTimed_time {α : Type} (xs : List α) (cmp : α → α → Bool) :
    (mergeSortTimed xs cmp).time ≤ xs.length * Nat.clog 2 xs.length :=
  match xs with
  | [] => by simp [mergeSortTimed]
  | [a] => by simp [mergeSortTimed]
  | a :: b :: xs => by
    have h1 := length_take_half_lt a b xs
    have h2 := length_drop_half_lt a b xs
    unfold mergeSortTimed
    simp only [TimeM.time_bind]
    have ih1 := mergeSortTimed_time ((a :: b :: xs).take ((a :: b :: xs).length / 2)) cmp
    have ih2 := mergeSortTimed_time ((a :: b :: xs).drop ((a :: b :: xs).length / 2)) cmp
    have hm := mergeTimed_time
      (mergeSortTimed ((a :: b :: xs).take ((a :: b :: xs).length / 2)) cmp).ret
      (mergeSortTimed ((a :: b :: xs).drop ((a :: b :: xs).length / 2)) cmp).ret cmp
    rw [mergeSortTimed_length, mergeSortTimed_length] at hm
    let N := (a :: b :: xs).length
    have hN : N = xs.length + 2 := rfl
    have hlen1 : ((a :: b :: xs).take (N / 2)).length = N / 2 := by
      simp [N]; omega
    have hlen2 : ((a :: b :: xs).drop (N / 2)).length = (N + 1) / 2 := by
      simp [N]; omega
    rw [hlen1] at ih1
    rw [hlen2] at ih2
    rw [hlen1, hlen2] at hm
    have hb1 : Nat.clog 2 (N / 2) ≤ Nat.clog 2 N - 1 := clog2_floor_half_le N
    have hb2 : Nat.clog 2 ((N + 1) / 2) ≤ Nat.clog 2 N - 1 := clog2_half_le N
    have hk : 1 ≤ Nat.clog 2 N := Nat.clog_pos one_lt_two (by omega)
    have hm1 : (N / 2) * Nat.clog 2 (N / 2) ≤ (N / 2) * (Nat.clog 2 N - 1) :=
      Nat.mul_le_mul_left _ hb1
    have hm2 : ((N + 1) / 2) * Nat.clog 2 ((N + 1) / 2) ≤ ((N + 1) / 2) * (Nat.clog 2 N - 1) :=
      Nat.mul_le_mul_left _ hb2
    have hsplit : N / 2 + (N + 1) / 2 = N := by omega
    have hcomb : (N / 2) * (Nat.clog 2 N - 1) + ((N + 1) / 2) * (Nat.clog 2 N - 1) + N =
        N * Nat.clog 2 N := by
      rw [← Nat.add_mul, hsplit, ← Nat.mul_add_one, Nat.sub_add_cancel hk]
    have hstep1 := Nat.add_le_add (ih1.trans hm1) (Nat.add_le_add (ih2.trans hm2) hm)
    have hstep2 : (N / 2) * (Nat.clog 2 N - 1) +
        (((N + 1) / 2) * (Nat.clog 2 N - 1) + (N / 2 + (N + 1) / 2)) =
        N * Nat.clog 2 N := by
      rw [hsplit, ← Nat.add_assoc]
      exact hcomb
    exact hstep1.trans_eq hstep2
termination_by xs.length

end TimedPrimitives

/-! ### Algorithm 1 (`solveRSPDTimed`) and Monotonic Prefix-Index Stack -/

section RSPDTimed

private lemma list_take_succ_append {α : Type*} (L : List α) {k : ℕ} (hk : k < L.length) :
    L.take (k + 1) = L.take k ++ [L[k]] := by
  induction L generalizing k with
  | nil => simp at hk
  | cons a L ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.length_cons] at hk
      rw [List.take_succ_cons, ih (by omega), List.take_succ_cons, List.cons_append]
      rfl

/-- Cumulative prefix summary stored on the monotonic stack for Algorithm 1. -/
structure PrefixEntry (ι : Type) where
  /-- Package at the end of this prefix. -/
  pkg : ι
  /-- Reward-to-risk ratio of `pkg`. -/
  ratio : WithTop ℝ
  /-- Length of the prefix ending at `pkg`. -/
  prefixLen : ℕ
  /-- Conditional expected reward `epochExpectedReward P (sorted.take prefixLen)`. -/
  expReward : ℝ
  /-- Epoch survival probability `epochSurvProb P (sorted.take prefixLen)`. -/
  survProb : ℝ

/-- Index-based schedule returned by `solveRSPDTimed`: a single sorted list of packages and
one prefix cutoff length per epoch, avoiding $O(K n)$ copying of epoch lists. -/
structure PrefixSchedule (ι : Type) where
  /-- All packages sorted in non-increasing order of reward-to-risk ratio. -/
  sorted : List ι
  /-- Prefix cutoff lengths `[len_0, ..., len_{K-1}]`. -/
  cutoffs : List ℕ

private def mkPrefixEntry {ι : Type} (P : PackageDeliveryProblem ι) (pre : List ι) (i : ι) :
    PrefixEntry ι :=
  let C := pre ++ [i]
  PrefixEntry.mk i (rewardToRiskRatio P i) C.length (epochExpectedReward P C) (epochSurvProb P C)

private def specStackAux {ι : Type} (P : PackageDeliveryProblem ι) :
    List ι → List (PrefixEntry ι) → List ι → List (PrefixEntry ι)
  | _, acc, [] => acc
  | pre, acc, i :: rest =>
      specStackAux P (pre ++ [i]) (mkPrefixEntry P pre i :: acc) rest

private def specStack {ι : Type} (P : PackageDeliveryProblem ι) (L : List ι) :
    List (PrefixEntry ι) :=
  specStackAux P [] [] L

private lemma specStackAux_append {ι : Type} (P : PackageDeliveryProblem ι)
    (pre : List ι) (acc : List (PrefixEntry ι)) (l₁ l₂ : List ι) :
    specStackAux P pre acc (l₁ ++ l₂) =
      specStackAux P (pre ++ l₁) (specStackAux P pre acc l₁) l₂ := by
  induction l₁ generalizing pre acc with
  | nil => simp [specStackAux]
  | cons x xs ih =>
    simp only [List.cons_append, specStackAux]
    rw [ih, List.append_assoc, List.singleton_append]

private lemma specStack_append_singleton {ι : Type} (P : PackageDeliveryProblem ι)
    (pre : List ι) (x : ι) :
    specStack P (pre ++ [x]) = mkPrefixEntry P pre x :: specStack P pre := by
  unfold specStack
  rw [specStackAux_append]
  rfl

private lemma specStackAux_length {ι : Type} (P : PackageDeliveryProblem ι)
    (pre : List ι) (acc : List (PrefixEntry ι)) (rest : List ι) :
    (specStackAux P pre acc rest).length = acc.length + rest.length := by
  induction rest generalizing pre acc with
  | nil => simp [specStackAux]
  | cons x xs ih =>
    simp only [specStackAux, ih, List.length_cons]
    omega

private lemma specStack_length {ι : Type} (P : PackageDeliveryProblem ι) (L : List ι) :
    (specStack P L).length = L.length := by
  simpa [specStack] using specStackAux_length P [] [] L

/-- Forward linear pass building the cumulative prefix stack from `(i, γ_i)` pairs, charging
`1` tick per package. -/
def buildPrefixStackAux {ι : Type} (P : PackageDeliveryProblem ι)
    (len : ℕ) (gross surv : ℝ) (acc : List (PrefixEntry ι)) :
    List (ι × WithTop ℝ) → TimeM ℕ (List (PrefixEntry ι))
  | [] => pure acc
  | (i, γ) :: rest => do
    TimeM.tick 1
    let len' := len + 1
    let gross' := gross + surv * (P.reward i * P.survProb i)
    let surv' := surv * P.survProb i ^ 2
    let exp' := gross' - P.failureCost * (1 - surv')
    let entry := PrefixEntry.mk i γ len' exp' surv'
    buildPrefixStackAux P len' gross' surv' (entry :: acc) rest

private lemma buildPrefixStackAux_ret {ι : Type} (P : PackageDeliveryProblem ι)
    (pre : List ι) (acc : List (PrefixEntry ι)) (rest : List (ι × WithTop ℝ))
    (hγ : ∀ p ∈ rest, p.2 = rewardToRiskRatio P p.1) :
    (buildPrefixStackAux P pre.length (epochGrossReward P pre) (epochSurvProb P pre) acc rest).ret =
      specStackAux P pre acc (rest.map Prod.fst) := by
  induction rest generalizing pre acc with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨i, γ⟩
    have hpi : γ = rewardToRiskRatio P i := hγ (i, γ) (by simp)
    have hrest : ∀ q ∈ rest, q.2 = rewardToRiskRatio P q.1 :=
      fun q hq ↦ hγ q (by simp [hq])
    simp only [buildPrefixStackAux, TimeM.ret_bind, List.map_cons, specStackAux]
    have hlen : (pre ++ [i]).length = pre.length + 1 := by simp
    have hgross : epochGrossReward P (pre ++ [i]) =
        epochGrossReward P pre + epochSurvProb P pre * (P.reward i * P.survProb i) := by
      simp [epochGrossReward_append]
    have hsurv : epochSurvProb P (pre ++ [i]) = epochSurvProb P pre * P.survProb i ^ 2 := by
      simp [epochSurvProb_append]
    have hexp : epochExpectedReward P (pre ++ [i]) =
        (epochGrossReward P pre + epochSurvProb P pre * (P.reward i * P.survProb i)) -
          P.failureCost * (1 - epochSurvProb P pre * P.survProb i ^ 2) := by
      rw [epochExpectedReward_def, hgross, hsurv]
    have hentry : PrefixEntry.mk i γ (pre.length + 1)
        ((epochGrossReward P pre + epochSurvProb P pre * (P.reward i * P.survProb i)) -
          P.failureCost * (1 - epochSurvProb P pre * P.survProb i ^ 2))
        (epochSurvProb P pre * P.survProb i ^ 2) = mkPrefixEntry P pre i := by
      simp only [mkPrefixEntry, hpi, hlen, hexp, hsurv]
    rw [hentry]
    have ih' := ih (pre ++ [i]) (mkPrefixEntry P pre i :: acc) hrest
    rwa [hlen, hgross, hsurv] at ih'

private lemma buildPrefixStackAux_time {ι : Type} (P : PackageDeliveryProblem ι)
    (len : ℕ) (gross surv : ℝ) (acc : List (PrefixEntry ι)) (rest : List (ι × WithTop ℝ)) :
    (buildPrefixStackAux P len gross surv acc rest).time = rest.length := by
  induction rest generalizing len gross surv acc with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨i, γ⟩
    simp [buildPrefixStackAux, ih]
    omega

/-- Pops entries from the right end of the prefix stack while `ratio ≤ thresh`, charging `1` tick
per pop. -/
def popWhileLe {ι : Type} (thresh : ℝ) :
    List (PrefixEntry ι) → TimeM ℕ (List (PrefixEntry ι))
  | [] => pure []
  | e :: rest =>
    @ite _ (e.ratio ≤ (thresh : WithTop ℝ)) (Classical.propDecidable _)
      (do
        TimeM.tick 1
        popWhileLe thresh rest)
      (pure (e :: rest))

private lemma popWhileLe_time_add_length {ι : Type} (thresh : ℝ) (st : List (PrefixEntry ι)) :
    (popWhileLe thresh st).time + (popWhileLe thresh st).ret.length = st.length := by
  induction st with
  | nil => simp [popWhileLe]
  | cons e rest ih =>
    simp only [popWhileLe]
    split_ifs
    · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, List.length_cons]
      omega
    · simp

/-- Backward $K$-epoch loop maintaining the current Bellman value `v`, monotonic prefix stack
`st`, and accumulated epoch cutoff lengths `cutoffs`, charging `1` tick per epoch plus pops. -/
def rspdBackwardLoop {ι : Type} (P : PackageDeliveryProblem ι) :
    ℕ → ℝ → List (PrefixEntry ι) → List ℕ → TimeM ℕ (ℝ × List ℕ)
  | 0, v, _, cutoffs => pure (v, cutoffs)
  | m + 1, v, st, cutoffs => do
    TimeM.tick 1
    let st' ← popWhileLe (P.failureCost + v) st
    let len := match st' with | [] => 0 | e :: _ => e.prefixLen
    let exp := match st' with | [] => 0 | e :: _ => e.expReward
    let surv := match st' with | [] => 1 | e :: _ => e.survProb
    let v' := exp + surv * v
    rspdBackwardLoop P m v' st' (len :: cutoffs)

private lemma rspdBackwardLoop_time_le {ι : Type} (P : PackageDeliveryProblem ι)
    (m : ℕ) (v : ℝ) (st : List (PrefixEntry ι)) (cutoffs : List ℕ) :
    (rspdBackwardLoop P m v st cutoffs).time ≤ m + st.length := by
  induction m generalizing v st cutoffs with
  | zero => simp [rspdBackwardLoop]
  | succ m ih =>
    simp only [rspdBackwardLoop, TimeM.time_bind, TimeM.time_tick]
    have hpop := popWhileLe_time_add_length (P.failureCost + v) st
    refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (ih _ _ _) _) 1) ?_
    omega

private lemma rspdBackwardLoop_cutoffs_length {ι : Type} (P : PackageDeliveryProblem ι)
    (m : ℕ) (v : ℝ) (st : List (PrefixEntry ι)) (cutoffs : List ℕ) :
    (rspdBackwardLoop P m v st cutoffs).ret.2.length = m + cutoffs.length := by
  induction m generalizing v st cutoffs with
  | zero => simp [rspdBackwardLoop]
  | succ m ih =>
    simp only [rspdBackwardLoop, TimeM.ret_bind, ih, List.length_cons]
    omega

private lemma popWhileLe_spec {ι : Type} (P : PackageDeliveryProblem ι) (L : List ι)
    (hsort : L.Pairwise (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a))
    (t : ℝ) (k : ℕ) (hk : k ≤ L.length)
    (hdrop : ∀ x ∈ L.drop k, rewardToRiskRatio P x ≤ (t : WithTop ℝ)) :
    ∃ k' ≤ k,
      (popWhileLe t (specStack P (L.take k))).ret = specStack P (L.take k') ∧
      L.take k' = L.filter (fun i ↦ @decide ((t : WithTop ℝ) < rewardToRiskRatio P i)
        (Classical.propDecidable _)) := by
  induction k with
  | zero =>
    refine ⟨0, le_rfl, ?_, ?_⟩
    · simp only [List.take_zero, specStack, specStackAux, popWhileLe, TimeM.ret_pure]
    · rw [List.take_zero]
      symm
      rw [List.filter_eq_nil_iff]
      intro x hx
      simp only [decide_eq_true_eq, not_lt]
      exact hdrop x (by simpa using hx)
  | succ k ih =>
    have hkL : k < L.length := hk
    have htake : L.take (k + 1) = L.take k ++ [L[k]] := list_take_succ_append L hkL
    rw [htake, specStack_append_singleton]
    simp only [popWhileLe]
    split_ifs with hle
    · simp only [TimeM.ret_bind]
      have hle' : rewardToRiskRatio P L[k] ≤ (t : WithTop ℝ) := hle
      have hdrop' : ∀ x ∈ L.drop k, rewardToRiskRatio P x ≤ (t : WithTop ℝ) := by
        intro x hx
        have hcons : L.drop k = L[k] :: L.drop (k + 1) := List.drop_eq_getElem_cons hkL
        rw [hcons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hle'
        · exact hdrop x hx'
      obtain ⟨k', hk', hst', hfilt'⟩ := ih (Nat.le_of_lt hkL) hdrop'
      exact ⟨k', hk'.trans (Nat.le_succ k), hst', hfilt'⟩
    · have hlt' : (t : WithTop ℝ) < rewardToRiskRatio P L[k] := lt_of_not_ge hle
      simp only [TimeM.ret_pure]
      refine ⟨k + 1, le_rfl, ?_, ?_⟩
      · rw [htake, specStack_append_singleton]
      · have htake_filt : L.take (k + 1) =
            (L.take (k + 1)).filter (fun i ↦ @decide ((t : WithTop ℝ) < rewardToRiskRatio P i)
              (Classical.propDecidable _)) := by
          symm
          rw [List.filter_eq_self]
          intro x hx
          simp only [decide_eq_true_eq]
          have hmem_take : ∀ (j : ℕ) (hj : j < k + 1), L[j]'(Nat.lt_of_lt_of_le hj hk) = x →
              (t : WithTop ℝ) < rewardToRiskRatio P x := by
            intro j hj hxj
            subst hxj
            by_cases hjk : j = k
            · subst hjk; exact hlt'
            · have hpw := List.pairwise_iff_getElem.mp hsort j k (Nat.lt_of_lt_of_le hj hk) hkL
                (by omega)
              exact lt_of_lt_of_le hlt' hpw
          obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp hx
          have hj' : j < k + 1 := by rw [List.length_take] at hj; omega
          have hget : (L.take (k + 1))[j] = L[j]'(Nat.lt_of_lt_of_le hj' hk) := List.getElem_take
          rw [hget] at hxj
          exact hmem_take j hj' hxj
        have hdrop_nil : (L.drop (k + 1)).filter (fun i ↦
            @decide ((t : WithTop ℝ) < rewardToRiskRatio P i)
              (Classical.propDecidable _)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          simp only [decide_eq_true_eq, not_lt]
          exact hdrop x hx
        conv_rhs => rw [← List.take_append_drop (k + 1) L, List.filter_append, hdrop_nil,
          List.append_nil]
        exact htake_filt

private lemma rspdBackwardLoop_spec {ι : Type} [Fintype ι] (P : PackageDeliveryProblem ι)
    (L : List ι) (hperm : List.Perm L Finset.univ.toList)
    (hsort : L.Pairwise (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a))
    (m r : ℕ) (k : ℕ) (hk : k ≤ L.length) (cutoffs : List ℕ)
    (hdrop : ∀ x ∈ L.drop k,
      rewardToRiskRatio P x ≤ (P.failureCost + remainingBellmanValue P r : WithTop ℝ)) :
    (rspdBackwardLoop P m (remainingBellmanValue P r) (specStack P (L.take k)) cutoffs).ret.1 =
      remainingBellmanValue P (r + m) ∧
    (∀ j : Fin m,
      ∃ len,
        (rspdBackwardLoop P m (remainingBellmanValue P r) (specStack P (L.take k))
          cutoffs).ret.2.getD j.1 0 = len ∧
        len ≤ L.length ∧
        L.take len = L.filter (fun i ↦
          @decide ((P.failureCost + remainingBellmanValue P (r + m - 1 - j.1) : WithTop ℝ) <
            rewardToRiskRatio P i) (Classical.propDecidable _))) ∧
    (∀ j : Fin cutoffs.length,
      (rspdBackwardLoop P m (remainingBellmanValue P r) (specStack P (L.take k))
        cutoffs).ret.2.getD (m + j.1) 0 = cutoffs[j.1]) := by
  induction m generalizing r k cutoffs with
  | zero =>
    refine ⟨rfl, fun j ↦ Fin.elim0 j, fun j ↦ ?_⟩
    simp [rspdBackwardLoop]
  | succ m ih =>
    have hdrop' : ∀ x ∈ L.drop k,
        rewardToRiskRatio P x ≤
          (P.failureCost + remainingBellmanValue P r : WithTop ℝ) := hdrop
    obtain ⟨k', hk', hpop, hfilt⟩ :=
      popWhileLe_spec P L hsort (P.failureCost + remainingBellmanValue P r) k hk hdrop'
    have hk'L : k' ≤ L.length := hk'.trans hk
    let st' := (popWhileLe (P.failureCost + remainingBellmanValue P r)
      (specStack P (L.take k))).ret
    have hlen_st' : st'.length = k' := by
      dsimp [st']; rw [hpop, specStack_length, List.length_take_of_le hk'L]
    let len := match st' with | [] => 0 | e :: _ => e.prefixLen
    let exp := match st' with | [] => 0 | e :: _ => e.expReward
    let surv := match st' with | [] => 1 | e :: _ => e.survProb
    have hmatch : len = k' ∧ exp = epochExpectedReward P (L.take k') ∧
        surv = epochSurvProb P (L.take k') := by
      cases hk'_zero : k' with
      | zero =>
        have hnil : st' = [] := by
          rw [← List.length_eq_zero_iff, hlen_st', hk'_zero]
        dsimp [len, exp, surv]
        rw [hnil]
        simp
      | succ k₀ =>
        have hk₀L : k₀ < L.length := by omega
        have htake_k' : L.take (k₀ + 1) = L.take k₀ ++ [L[k₀]] :=
          list_take_succ_append L hk₀L
        have hst'_cons : st' = mkPrefixEntry P (L.take k₀) L[k₀] :: specStack P (L.take k₀) := by
          dsimp [st']
          rw [hpop, hk'_zero, htake_k', specStack_append_singleton]
        dsimp [len, exp, surv]
        rw [hst'_cons]
        simp [mkPrefixEntry, ← htake_k', List.length_take_of_le hk₀L]
    have hnodup_L : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
    let Ck' : EpochPlan ι := ⟨L.take k', hnodup_L.take⟩
    have hmem_Ck' : ∀ i : ι, i ∈ Ck'.1 ↔
        (P.failureCost + remainingBellmanValue P r : WithTop ℝ) < rewardToRiskRatio P i := by
      intro i
      dsimp [Ck']
      rw [hfilt, List.mem_filter, iff_of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))]
      have him : i ∈ L := hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ i))
      simp [him, WithTop.coe_add]
    have hsort_Ck' : Ck'.1.Pairwise (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a) :=
      hsort.take
    have hopt := optimal_plan_of_r2r_threshold P (remainingBellmanValue_nonneg P r)
      hmem_Ck' hsort_Ck'
    have hv' : exp + surv * remainingBellmanValue P r = remainingBellmanValue P (r + 1) := by
      rw [hmatch.2.1, hmatch.2.2, ← epochValue_def, remainingBellmanValue_succ]
      refine le_antisymm ?_ ?_
      · rw [epochValue_def]
        exact Finset.le_sup' (f := fun C : EpochPlan ι ↦
          epochExpectedReward P C.1 + epochSurvProb P C.1 * remainingBellmanValue P r)
          (Finset.mem_univ Ck')
      · exact Finset.sup'_le Finset.univ_nonempty _ fun D _ ↦ by
          have := hopt D
          rwa [epochValue_def] at this
    have hdrop_next : ∀ x ∈ L.drop k',
        rewardToRiskRatio P x ≤
          (P.failureCost + remainingBellmanValue P (r + 1) : WithTop ℝ) := by
      intro x hx
      have hx' : x ∉ L.take k' := by
        intro hmem
        have hdisj : (L.take k' ++ L.drop k').Nodup := by
          simpa [List.take_append_drop] using hnodup_L
        exact (List.nodup_append.mp hdisj).2.2 x hmem x hx rfl
      have hx_le : rewardToRiskRatio P x ≤
          (P.failureCost + remainingBellmanValue P r : WithTop ℝ) := by
        by_contra hlt
        rw [not_le] at hlt
        apply hx'
        rw [hfilt, List.mem_filter]
        refine ⟨hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ x)), ?_⟩
        exact @decide_eq_true _ (Classical.propDecidable _) hlt
      have hmono : remainingBellmanValue P r ≤ remainingBellmanValue P (r + 1) :=
        remainingBellmanValue_mono P (Nat.le_succ r)
      have hadd : (P.failureCost + remainingBellmanValue P r : ℝ) ≤
          P.failureCost + remainingBellmanValue P (r + 1) := by linarith
      exact hx_le.trans (WithTop.coe_le_coe.mpr hadd)
    have hstep_ih := ih (r + 1) k' hk'L (len :: cutoffs) hdrop_next
    have hbind : (rspdBackwardLoop P (m + 1) (remainingBellmanValue P r)
        (specStack P (L.take k)) cutoffs).ret =
        (rspdBackwardLoop P m (remainingBellmanValue P (r + 1))
          (specStack P (L.take k')) (len :: cutoffs)).ret := by
      simp only [rspdBackwardLoop, TimeM.ret_bind]
      change (rspdBackwardLoop P m (exp + surv * remainingBellmanValue P r)
        st' (len :: cutoffs)).ret = _
      dsimp only [st']
      rw [hv', hpop]
    refine ⟨?_, ?_, ?_⟩
    · rw [hbind, hstep_ih.1, show r + 1 + m = r + (m + 1) by omega]
    · intro j
      by_cases hj : j.1 < m
      · obtain ⟨lenj, hlenj_eq, hlenj_le, hlenj_filt⟩ := hstep_ih.2.1 ⟨j.1, hj⟩
        refine ⟨lenj, ?_, hlenj_le, ?_⟩
        · rw [hbind]; exact hlenj_eq
        · have hidx : r + (m + 1) - 1 - j.1 = r + 1 + m - 1 - j.1 := by omega
          rw [hidx]
          exact hlenj_filt
      · have hj_eq : j.1 = m := by omega
        refine ⟨k', ?_, hk'L, ?_⟩
        · rw [hbind, hj_eq]
          have hj0 := hstep_ih.2.2 ⟨0, by simp⟩
          simp only [add_zero, List.getElem_cons_zero] at hj0
          exact hj0.trans hmatch.1
        · have hidx : r + (m + 1) - 1 - j.1 = r := by omega
          rw [hidx]
          exact hfilt
    · intro j
      have h := hstep_ih.2.2 ⟨j.1 + 1, by simp⟩
      simp only [List.getElem_cons_succ] at h
      rw [hbind, show m + 1 + j.1 = m + (j.1 + 1) by omega]
      exact h

/-- Implementation of Algorithm 1 (`variants.tex` lines 77–95) in `TimeM ℕ`:
computes package ratios, sorts with `mergeSortTimed`, builds the prefix cumulative stack in one
linear pass, and runs the $K$-epoch backward monotonic-stack loop returning a `PrefixSchedule`. -/
def solveRSPDTimed {ι : Type} [Fintype ι] (P : PackageDeliveryProblem ι) (K : ℕ) :
    TimeM ℕ (PrefixSchedule ι) := do
  let pkgs := (Finset.univ : Finset ι).toList
  let withRatios ← mapTimed (fun i ↦ (i, rewardToRiskRatio P i)) pkgs
  let sortedPairs ← mergeSortTimed withRatios
    (fun a b ↦ @decide (b.2 ≤ a.2) (Classical.propDecidable _))
  let st ← buildPrefixStackAux P 0 0 1 [] sortedPairs
  let res ← rspdBackwardLoop P K 0 st []
  pure ⟨sortedPairs.map Prod.fst, res.2⟩

lemma sortedPairs_pairwise_r2r {ι : Type} (P : PackageDeliveryProblem ι) (pkgs : List ι) :
    let cmp : (ι × WithTop ℝ) → (ι × WithTop ℝ) → Bool :=
      fun a b ↦ @decide (b.2 ≤ a.2) (Classical.propDecidable _)
    let sortedPairs := (mergeSortTimed (pkgs.map fun i ↦ (i, rewardToRiskRatio P i)) cmp).ret
    (sortedPairs.map Prod.fst).Pairwise
      (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a) := by
  intro cmp sortedPairs
  have htot : ∀ a b : ι × WithTop ℝ, (cmp a b || cmp b a) = true := fun a b ↦ by
    simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total b.2 a.2
  have htrans : ∀ a b c : ι × WithTop ℝ, cmp a b = true → cmp b c = true → cmp a c = true :=
    fun a b c hab hbc ↦ by
      simp only [cmp, decide_eq_true_eq] at hab hbc ⊢
      exact hbc.trans hab
  have hpw_pairs : sortedPairs.Pairwise (fun a b ↦ cmp a b = true) :=
    mergeSortTimed_pairwise _ cmp htot htrans
  have hmem : ∀ p ∈ sortedPairs, p.2 = rewardToRiskRatio P p.1 := by
    intro p hp
    have hmp :=
      (mergeSortTimed_perm (pkgs.map fun i ↦ (i, rewardToRiskRatio P i)) cmp).mem_iff.mp hp
    rw [List.mem_map] at hmp
    rcases hmp with ⟨i, _, rfl⟩
    rfl
  rw [List.pairwise_map]
  refine hpw_pairs.imp_of_mem fun {a b} ha hb hab ↦ ?_
  simp only [cmp, decide_eq_true_eq] at hab
  rwa [← hmem a ha, ← hmem b hb]

/-- Duplicate-freeness of the single sorted package list produced by `solveRSPDTimed P K`. -/
lemma solveRSPDTimed_sorted_nodup {ι : Type} [Fintype ι] (P : PackageDeliveryProblem ι) (K : ℕ) :
    (solveRSPDTimed P K).ret.sorted.Nodup := by
  let pkgs := (Finset.univ : Finset ι).toList
  let cmp : (ι × WithTop ℝ) → (ι × WithTop ℝ) → Bool :=
    fun a b ↦ @decide (b.2 ≤ a.2) (Classical.propDecidable _)
  have hperm_pairs := mergeSortTimed_perm (pkgs.map fun i ↦ (i, rewardToRiskRatio P i)) cmp
  have hperm : List.Perm
      ((mergeSortTimed (pkgs.map fun i ↦ (i, rewardToRiskRatio P i)) cmp).ret.map Prod.fst)
      pkgs := by
    simpa [List.map_map, Function.comp_def] using hperm_pairs.map Prod.fst
  have hsort_eq : (solveRSPDTimed P K).ret.sorted =
      (mergeSortTimed (pkgs.map fun i ↦ (i, rewardToRiskRatio P i)) cmp).ret.map Prod.fst := by
    simp [solveRSPDTimed, pkgs, cmp]
  rw [hsort_eq]
  exact hperm.nodup_iff.mpr (Finset.nodup_toList _)

/-- Decodes epoch `h : Fin K` of `(solveRSPDTimed P K).ret` into an `EpochPlan ι`. -/
def solveRSPDTimedPlan {ι : Type} [Fintype ι] (P : PackageDeliveryProblem ι) (K : ℕ)
    (h : Fin K) : EpochPlan ι :=
  ⟨(solveRSPDTimed P K).ret.sorted.take ((solveRSPDTimed P K).ret.cutoffs.getD h.1 0),
    (solveRSPDTimed_sorted_nodup P K).take⟩

/-- Characterization of epoch `h` membership in `solveRSPDTimedPlan P K h`. -/
theorem mem_solveRSPDTimed_iff {ι : Type} [Fintype ι] (P : PackageDeliveryProblem ι) (K : ℕ)
    (h : Fin K) (i : ι) :
    i ∈ (solveRSPDTimedPlan P K h).1 ↔
      (P.failureCost + remainingBellmanValue P (K - 1 - h.1) : WithTop ℝ) <
        rewardToRiskRatio P i := by
  let pkgs := (Finset.univ : Finset ι).toList
  let cmp : (ι × WithTop ℝ) → (ι × WithTop ℝ) → Bool :=
    fun a b ↦ @decide (b.2 ≤ a.2) (Classical.propDecidable _)
  let sortedPairs := (mergeSortTimed (pkgs.map fun i ↦ (i, rewardToRiskRatio P i)) cmp).ret
  let L := sortedPairs.map Prod.fst
  have hperm_pairs : List.Perm sortedPairs (pkgs.map fun i ↦ (i, rewardToRiskRatio P i)) :=
    mergeSortTimed_perm _ _
  have hperm_L : List.Perm L pkgs := by
    simpa [L, List.map_map, Function.comp_def] using hperm_pairs.map Prod.fst
  have hpw_L : L.Pairwise (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a) :=
    sortedPairs_pairwise_r2r P pkgs
  have hγ : ∀ p ∈ sortedPairs, p.2 = rewardToRiskRatio P p.1 := by
    intro p hp
    rcases List.mem_map.mp (hperm_pairs.mem_iff.mp hp) with ⟨j, _, rfl⟩
    rfl
  have hst : (buildPrefixStackAux P 0 0 1 [] sortedPairs).ret = specStack P (L.take L.length) := by
    have h0 := buildPrefixStackAux_ret P [] [] sortedPairs hγ
    simp only [List.length_nil, epochGrossReward_nil, epochSurvProb_nil] at h0
    rwa [List.take_length]
  have hdrop0 : ∀ x ∈ L.drop L.length,
      rewardToRiskRatio P x ≤ (P.failureCost + remainingBellmanValue P 0 : WithTop ℝ) := by
    intro x hx; simp at hx
  have hspec := rspdBackwardLoop_spec P L hperm_L hpw_L K 0 L.length le_rfl [] hdrop0
  obtain ⟨len, hlen_eq, _, hlen_filt⟩ := hspec.2.1 h
  have hcut_eq : (solveRSPDTimed P K).ret.cutoffs.getD h.1 0 = len := by
    simp only [solveRSPDTimed, TimeM.ret_bind, TimeM.ret_pure, mapTimed_ret]
    simpa [pkgs, cmp, sortedPairs, L, hst, remainingBellmanValue_zero] using hlen_eq
  have hsort_eq : (solveRSPDTimed P K).ret.sorted = L := by
    simp [solveRSPDTimed, pkgs, cmp, sortedPairs, L]
  dsimp [solveRSPDTimedPlan]
  rw [hcut_eq, hsort_eq, hlen_filt, List.mem_filter]
  have hiL : i ∈ L := hperm_L.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ i))
  rw [iff_of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))]
  simp [hiL]

/-- Every epoch plan decoded from `(solveRSPDTimed P K).ret` is ordered non-increasingly by
`rewardToRiskRatio`. -/
theorem solveRSPDTimed_pairwise {ι : Type} [Fintype ι] (P : PackageDeliveryProblem ι) (K : ℕ)
    (h : Fin K) :
    (solveRSPDTimedPlan P K h).1.Pairwise
      (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a) := by
  have hsort_eq : (solveRSPDTimed P K).ret.sorted =
      ((mergeSortTimed ((Finset.univ : Finset ι).toList.map fun i ↦ (i, rewardToRiskRatio P i))
        (fun a b ↦ @decide (b.2 ≤ a.2) (Classical.propDecidable _))).ret).map Prod.fst := by
    simp [solveRSPDTimed]
  dsimp [solveRSPDTimedPlan]
  rw [hsort_eq]
  exact (sortedPairs_pairwise_r2r P (Finset.univ : Finset ι).toList).take

/-- Global optimality of `solveRSPDTimed`: the decoded schedule attains `remainingBellmanValue P K`
and maximizes `totalExpectedReward` over all `K`-epoch delivery plans. -/
theorem solveRSPDTimed_optimal {ι : Type} [Fintype ι] (P : PackageDeliveryProblem ι) (K : ℕ) :
    totalExpectedReward P (solveRSPDTimedPlan P K) = remainingBellmanValue P K ∧
      ∀ C : Fin K → EpochPlan ι,
        totalExpectedReward P C ≤ totalExpectedReward P (solveRSPDTimedPlan P K) := by
  have heq : totalExpectedReward P (solveRSPDTimedPlan P K) = remainingBellmanValue P K := by
    have hbell : ∀ (K' : ℕ) (C : Fin K' → EpochPlan ι),
        (∀ h : Fin K', ∀ i : ι, i ∈ (C h).1 ↔
          (P.failureCost + remainingBellmanValue P (K' - 1 - h.1) : WithTop ℝ) <
            rewardToRiskRatio P i) →
        (∀ h : Fin K', (C h).1.Pairwise
          (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a)) →
        totalExpectedReward P C = remainingBellmanValue P K' := by
      intro K' C hmem hpw
      induction K' with
      | zero => simp
      | succ K' ih =>
        rw [totalExpectedReward_succ]
        have htail := ih (fun h ↦ C h.succ) (fun h i ↦ by
          have hsub : K' + 1 - 1 - h.succ.1 = K' - 1 - h.1 := by
            simp only [Fin.val_succ]; omega
          rw [← hsub]
          exact hmem h.succ i) (fun h ↦ hpw h.succ)
        rw [htail, remainingBellmanValue_succ]
        have hopt := optimal_plan_of_r2r_threshold P (remainingBellmanValue_nonneg P K')
          (fun i ↦ by simpa [← WithTop.coe_add] using hmem 0 i) (hpw 0)
        refine le_antisymm ?_ ?_
        · exact Finset.le_sup' (f := fun D : EpochPlan ι ↦
            epochExpectedReward P D.1 + epochSurvProb P D.1 * remainingBellmanValue P K')
            (Finset.mem_univ (C 0))
        · exact Finset.sup'_le Finset.univ_nonempty _ fun D _ ↦ by
            have hD := hopt D
            rw [epochValue_def, epochValue_def] at hD
            exact hD
    exact hbell K _ (mem_solveRSPDTimed_iff P K) (solveRSPDTimed_pairwise P K)
  exact ⟨heq, fun C ↦ (totalExpectedReward_le_remainingBellmanValue P K C).trans_eq heq.symm⟩

/-- Epoch-to-epoch sublist monotonicity for `solveRSPDTimed` (Corollary 2). -/
theorem solveRSPDTimed_sublist {ι : Type} [Fintype ι] (P : PackageDeliveryProblem ι)
    {K : ℕ} (h : Fin K) :
    List.Sublist (solveRSPDTimedPlan P (K + 1) h.castSucc).1
      (solveRSPDTimedPlan P (K + 1) h.succ).1 := by
  let pkgs := (Finset.univ : Finset ι).toList
  let cmp : (ι × WithTop ℝ) → (ι × WithTop ℝ) → Bool :=
    fun a b ↦ @decide (b.2 ≤ a.2) (Classical.propDecidable _)
  let sortedPairs := (mergeSortTimed (pkgs.map fun i ↦ (i, rewardToRiskRatio P i)) cmp).ret
  let L := sortedPairs.map Prod.fst
  have hperm_pairs : List.Perm sortedPairs (pkgs.map fun i ↦ (i, rewardToRiskRatio P i)) :=
    mergeSortTimed_perm _ _
  have hperm_L : List.Perm L pkgs := by
    simpa [L, List.map_map, Function.comp_def] using hperm_pairs.map Prod.fst
  have hpw_L : L.Pairwise (fun a b ↦ rewardToRiskRatio P b ≤ rewardToRiskRatio P a) :=
    sortedPairs_pairwise_r2r P pkgs
  have hγ : ∀ p ∈ sortedPairs, p.2 = rewardToRiskRatio P p.1 := by
    intro p hp
    rcases List.mem_map.mp (hperm_pairs.mem_iff.mp hp) with ⟨j, _, rfl⟩
    rfl
  have hst : (buildPrefixStackAux P 0 0 1 [] sortedPairs).ret = specStack P (L.take L.length) := by
    have h0 := buildPrefixStackAux_ret P [] [] sortedPairs hγ
    simp only [List.length_nil, epochGrossReward_nil, epochSurvProb_nil] at h0
    rwa [List.take_length]
  have hdrop0 : ∀ x ∈ L.drop L.length,
      rewardToRiskRatio P x ≤ (P.failureCost + remainingBellmanValue P 0 : WithTop ℝ) := by
    intro x hx; simp at hx
  have hspec := rspdBackwardLoop_spec P L hperm_L hpw_L (K + 1) 0 L.length le_rfl [] hdrop0
  obtain ⟨l1, hl1_eq, _, hl1_filt⟩ := hspec.2.1 h.castSucc
  obtain ⟨l2, hl2_eq, _, hl2_filt⟩ := hspec.2.1 h.succ
  have hsort_eq : (solveRSPDTimed P (K + 1)).ret.sorted = L := by
    simp [solveRSPDTimed, pkgs, cmp, sortedPairs, L]
  have hcut1 : (solveRSPDTimed P (K + 1)).ret.cutoffs.getD h.castSucc.1 0 = l1 := by
    simp only [solveRSPDTimed, TimeM.ret_bind, TimeM.ret_pure, mapTimed_ret]
    simpa [pkgs, cmp, sortedPairs, L, hst, remainingBellmanValue_zero] using hl1_eq
  have hcut2 : (solveRSPDTimed P (K + 1)).ret.cutoffs.getD h.succ.1 0 = l2 := by
    simp only [solveRSPDTimed, TimeM.ret_bind, TimeM.ret_pure, mapTimed_ret]
    simpa [pkgs, cmp, sortedPairs, L, hst, remainingBellmanValue_zero] using hl2_eq
  dsimp [solveRSPDTimedPlan]
  simp only [Fin.val_castSucc, Fin.val_succ] at hcut1 hcut2
  rw [hsort_eq, hcut1, hcut2, hl1_filt, hl2_filt]
  refine list_filter_sublist_of_imp_local ?_ L
  intro a ha
  simp only [decide_eq_true_eq] at ha ⊢
  have hmono : remainingBellmanValue P (0 + (K + 1) - 1 - h.succ.1) ≤
      remainingBellmanValue P (0 + (K + 1) - 1 - h.castSucc.1) :=
    remainingBellmanValue_mono P (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
  exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr (add_le_add_right hmono P.failureCost)) ha
where
  list_filter_sublist_of_imp_local {α : Type} {p q : α → Bool}
      (hpq : ∀ a, q a = true → p a = true) : ∀ l : List α, List.Sublist (l.filter q) (l.filter p)
    | [] => .slnil
    | a :: l => by
      by_cases hq : q a = true
      · have hp := hpq a hq
        simp only [List.filter_cons, hq, hp]
        exact .cons_cons a (list_filter_sublist_of_imp_local hpq l)
      · have hqf : q a = false := Bool.eq_false_iff.mpr hq
        by_cases hp : p a = true
        · simp only [List.filter_cons, hqf, hp]
          exact .cons a (list_filter_sublist_of_imp_local hpq l)
        · have hpf : p a = false := Bool.eq_false_iff.mpr hp
          simp only [List.filter_cons, hqf, hpf]
          exact list_filter_sublist_of_imp_local hpq l

/-- Exact operation-count upper bound for Algorithm 1 (`solveRSPDTimed P K`):
at most `K + 3 * n + n * Nat.clog 2 n` operations, where `n = Fintype.card ι`. -/
theorem solveRSPDTimed_time_le {ι : Type} [Fintype ι] (P : PackageDeliveryProblem ι) (K : ℕ) :
    (solveRSPDTimed P K).time ≤
      K + 3 * Fintype.card ι + Fintype.card ι * Nat.clog 2 (Fintype.card ι) := by
  let pkgs := (Finset.univ : Finset ι).toList
  have hpkgs_len : pkgs.length = Fintype.card ι := Finset.length_toList _
  let cmp : (ι × WithTop ℝ) → (ι × WithTop ℝ) → Bool :=
    fun a b ↦ @decide (b.2 ≤ a.2) (Classical.propDecidable _)
  let wr := (mapTimed (fun i ↦ (i, rewardToRiskRatio P i)) pkgs).ret
  have hlen_wr : wr.length = pkgs.length := by simp [wr]
  have h2 : (mergeSortTimed wr cmp).time ≤ pkgs.length * Nat.clog 2 pkgs.length := by
    simpa [hlen_wr] using mergeSortTimed_time wr cmp
  have hlen_sp : (mergeSortTimed wr cmp).ret.length = pkgs.length := by
    simp [hlen_wr]
  have h3 : (buildPrefixStackAux P 0 0 1 [] (mergeSortTimed wr cmp).ret).time = pkgs.length := by
    rw [buildPrefixStackAux_time, hlen_sp]
  have hlen_st : (buildPrefixStackAux P 0 0 1 [] (mergeSortTimed wr cmp).ret).ret.length =
      pkgs.length := by
    have hγ : ∀ p ∈ (mergeSortTimed wr cmp).ret, p.2 = rewardToRiskRatio P p.1 := by
      intro p hp
      have hm := (mergeSortTimed_perm wr cmp).mem_iff.mp hp
      simp only [wr, mapTimed_ret, List.mem_map] at hm
      rcases hm with ⟨i, _, rfl⟩
      rfl
    have hret := buildPrefixStackAux_ret P [] [] (mergeSortTimed wr cmp).ret hγ
    simp only [List.length_nil, epochGrossReward_nil, epochSurvProb_nil] at hret
    rw [hret, show specStackAux P [] [] _ = specStack P _ by rfl, specStack_length, List.length_map,
      hlen_sp]
  have h4 : (rspdBackwardLoop P K 0
      (buildPrefixStackAux P 0 0 1 [] (mergeSortTimed wr cmp).ret).ret []).time ≤
      K + pkgs.length := by
    rw [← hlen_st]
    exact rspdBackwardLoop_time_le P K 0 _ []
  unfold solveRSPDTimed
  simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
  change (mapTimed (fun i ↦ (i, rewardToRiskRatio P i)) pkgs).time +
      ((mergeSortTimed wr cmp).time +
        ((buildPrefixStackAux P 0 0 1 [] (mergeSortTimed wr cmp).ret).time +
          (rspdBackwardLoop P K 0
            (buildPrefixStackAux P 0 0 1 [] (mergeSortTimed wr cmp).ret).ret []).time)) ≤ _
  rw [mapTimed_time, ← hpkgs_len]
  omega

/-- Bundled problem instance for asymptotic complexity quantification of Algorithm 1. -/
structure RSPDInput where
  /-- Number of epochs $K$. -/
  horizon : ℕ
  /-- Number of packages $n$. -/
  numPackages : ℕ
  /-- Underlying `PackageDeliveryProblem (Fin numPackages)`. -/
  problem : PackageDeliveryProblem (Fin numPackages)

lemma mul_log_monotone : Monotone (fun n : ℕ ↦ (n : ℝ) * Real.log n) := by
  intro a b hab
  by_cases ha : a ≤ 1
  · have hfa : (a : ℝ) * Real.log a = 0 := by
      interval_cases a <;> simp
    change (a : ℝ) * Real.log a ≤ (b : ℝ) * Real.log b
    rw [hfa]
    by_cases hb : b = 0
    · simp [hb]
    · have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hb)
      exact mul_nonneg (Nat.cast_nonneg b) (Real.log_nonneg hb1)
  · have ha1 : 1 < a := Nat.lt_of_not_le ha
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha1.le
    have ha_pos : (0 : ℝ) < a := by positivity
    have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact mul_le_mul habR (Real.log_le_log ha_pos habR) (Real.log_nonneg haR) (Nat.cast_nonneg b)

lemma mul_log_nonneg (n : ℕ) : 0 ≤ (n : ℝ) * Real.log n := by
  have h0 : (0 : ℕ) ≤ n := Nat.zero_le n
  simpa using mul_log_monotone h0

lemma linear_le_mul_log_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ≤ (1 / Real.log 2) * ((n : ℝ) * Real.log n) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h1 : 1 ≤ (1 / Real.log 2) * Real.log n := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hlog2_pos, one_mul]
    exact hle
  calc
    (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
    _ ≤ (n : ℝ) * ((1 / Real.log 2) * Real.log n) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
    _ = (1 / Real.log 2) * ((n : ℝ) * Real.log n) := by ring

/-- Joint asymptotic complexity of `solveRSPDTimed` in `(K, n)`: `O(K + n log n)` unconditionally
over `RSPDInput`. -/
theorem solveRSPDTimed_costIsBigO :
    CostIsBigO Filter.atTop (fun p : ℕ × ℕ ↦ (p.1 : ℝ) + (p.2 : ℝ) * Real.log p.2)
      (fun x : RSPDInput ↦ (x.horizon, x.numPackages))
      (fun x : RSPDInput ↦ (solveRSPDTimed x.problem x.horizon).time) := by
  let C : ℝ := 1 + 5 / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_gt_one : 1 < C := by
    dsimp [C]
    linarith [div_pos (by norm_num : (0 : ℝ) < 5) hlog2_pos]
  let f : ℕ × ℕ → ℝ := fun p ↦ C * ((p.1 : ℝ) + (p.2 : ℝ) * Real.log p.2) + 3
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    dsimp [f]
    have hK : (p.1 : ℝ) ≤ q.1 := by exact_mod_cast hpq.1
    have hn : (p.2 : ℝ) * Real.log p.2 ≤ (q.2 : ℝ) * Real.log q.2 := mul_log_monotone hpq.2
    have hC0 : 0 ≤ C := by linarith
    have hmul : C * ((p.1 : ℝ) + (p.2 : ℝ) * Real.log p.2) ≤
        C * ((q.1 : ℝ) + (q.2 : ℝ) * Real.log q.2) :=
      mul_le_mul_of_nonneg_left (add_le_add hK hn) hC0
    linarith
  · intro p
    dsimp [f]
    have hnonneg : 0 ≤ (p.1 : ℝ) + (p.2 : ℝ) * Real.log p.2 :=
      add_nonneg (Nat.cast_nonneg p.1) (mul_log_nonneg p.2)
    have hC0 : 0 ≤ C := by linarith
    linarith [mul_nonneg hC0 hnonneg]
  · refine Asymptotics.IsBigO.of_bound (C + 3) ?_
    filter_upwards [Filter.eventually_ge_atTop (1, 0)] with p hp
    have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp.1
    have hg_nonneg : 0 ≤ (p.1 : ℝ) + (p.2 : ℝ) * Real.log p.2 :=
      add_nonneg (Nat.cast_nonneg p.1) (mul_log_nonneg p.2)
    have hf_nonneg : 0 ≤ f p := by
      dsimp [f]; nlinarith [hC_gt_one]
    have h3 : (3 : ℝ) ≤ 3 * ((p.1 : ℝ) + (p.2 : ℝ) * Real.log p.2) := by
      have := mul_log_nonneg p.2
      nlinarith
    rw [Real.norm_of_nonneg hf_nonneg, Real.norm_of_nonneg hg_nonneg]
    dsimp [f]
    linarith
  · intro x
    have htime := solveRSPDTimed_time_le x.problem x.horizon
    rw [Fintype.card_fin] at htime
    have hR : ((solveRSPDTimed x.problem x.horizon).time : ℝ) ≤
        (x.horizon : ℝ) + 3 * (x.numPackages : ℝ) +
          (x.numPackages : ℝ) * (Nat.clog 2 x.numPackages : ℝ) := by
      exact_mod_cast htime
    refine hR.trans ?_
    dsimp [f]
    have hK_le : (x.horizon : ℝ) ≤ C * (x.horizon : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) hC_gt_one.le
    by_cases hn2 : 2 ≤ x.numPackages
    · have hlin := linear_le_mul_log_of_two_le hn2
      have hclog := PaperLib.Complexity.cast_clog_two_le_mul_log hn2
      have hmul_clog : (x.numPackages : ℝ) * (Nat.clog 2 x.numPackages : ℝ) ≤
          (2 / Real.log 2) * ((x.numPackages : ℝ) * Real.log x.numPackages) := by
        calc
          (x.numPackages : ℝ) * (Nat.clog 2 x.numPackages : ℝ)
            ≤ (x.numPackages : ℝ) * ((2 / Real.log 2) * Real.log x.numPackages) :=
              mul_le_mul_of_nonneg_left hclog (Nat.cast_nonneg _)
          _ = (2 / Real.log 2) * ((x.numPackages : ℝ) * Real.log x.numPackages) := by ring
      have h5_eq : 3 * (1 / Real.log 2) + 2 / Real.log 2 = 5 / Real.log 2 := by ring
      have h5_le_C : 3 * (1 / Real.log 2) + 2 / Real.log 2 ≤ C := by
        dsimp [C]; linarith
      have hn_part : 3 * (x.numPackages : ℝ) +
          (x.numPackages : ℝ) * (Nat.clog 2 x.numPackages : ℝ) ≤
          C * ((x.numPackages : ℝ) * Real.log x.numPackages) := by
        calc
          3 * (x.numPackages : ℝ) + (x.numPackages : ℝ) * (Nat.clog 2 x.numPackages : ℝ)
            ≤ (3 * (1 / Real.log 2) + 2 / Real.log 2) *
                ((x.numPackages : ℝ) * Real.log x.numPackages) := by linarith
          _ ≤ C * ((x.numPackages : ℝ) * Real.log x.numPackages) :=
              mul_le_mul_of_nonneg_right h5_le_C (mul_log_nonneg x.numPackages)
      linarith
    · have hn_le : x.numPackages ≤ 1 := by omega
      have hC_mul_log : 0 ≤ C * ((x.numPackages : ℝ) * Real.log x.numPackages) :=
        mul_nonneg (by linarith) (mul_log_nonneg x.numPackages)
      have hn1R : (x.numPackages : ℝ) ≤ 1 := by exact_mod_cast hn_le
      have hclog0 : Nat.clog 2 x.numPackages = 0 := by
        have hcases : x.numPackages = 0 ∨ x.numPackages = 1 := by omega
        rcases hcases with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hclog0]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      linarith

/-- Fixed-horizon `O(n log n)` specialization of `solveRSPDTimed`: for every fixed horizon `K`,
`solveRSPDTimed` has `Cslib.CostIsBigO` bound `n * Real.log n` in the package count `n`. -/
theorem solveRSPDTimed_fixedK_costIsBigO (K : ℕ) :
    CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ) * Real.log n)
      (fun x : (n : ℕ) × PackageDeliveryProblem (Fin n) ↦ x.1)
      (fun x : (n : ℕ) × PackageDeliveryProblem (Fin n) ↦ (solveRSPDTimed x.2 K).time) := by
  refine PaperLib.Complexity.costIsBigO_of_le_linear_add_mul_clog K 3 1 fun x ↦ ?_
  have h := solveRSPDTimed_time_le x.2 K
  rw [Fintype.card_fin] at h
  omega

end RSPDTimed

end Papers.arxiv_2110_09917

end
end
