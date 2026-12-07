module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan K. Mishra, Gautam K. Das,
   "Approximation Algorithms For The Dispersion Problems in a Metric Space", arXiv:2105.09313v2,
   https://arxiv.org/abs/2105.09313v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09313.EncodedDefs
public import Papers.arxiv_2105_09313.Runtime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Polynomial-Time Realization & Combined Theorem 3.5

This module delivers two complete formulations of **Theorem 3.5 (`main.tex`:L168–L185)** of
*Approximation Algorithms For The Dispersion Problems in a Metric Space* (`arXiv:2105.09313`):

1. **Arbitrary Metric Space Theorem 3.5 (`theorem_3_5_metric_approx_and_runtime`)**: combines
   `timedGreedy_isGreedyDispersionSeq`, `IsGreedyDispersionSeq.approx_ratio`, and
   `timedGreedy_steps_le` to establish that for every fixed $c \ge 1$, Algorithm 1 computes a
   $2c$-factor approximate $c$-dispersion solution on any $n$-point finite subset of any metric
   space in $O(n^{c+1})$ primitive operations.
2. **Machine-Level `MultiTapeTM` Polynomial-Time Theorem 3.5 (`theorem_3_5_polyTime_approx`)**:
   implements the executable list-based greedy algorithm `greedyDispersionMatrix c` on encoded
   finite metric spaces `MetricDispersionInstance`, proves that `greedyDispersionMatrix c` is
   `ComputableInPolyTime` on `Turing.MultiTapeTM` for every fixed $c \ge 1$, and proves that its
   output is a duplicate-free $k$-subset achieving the $2c$-factor approximation ratio on every
   valid `IsMetricMatrix`.

## Main definitions

- `Papers.arxiv_2105_09313.enumSublistsPoly`: polynomial-time enumeration of fixed-size sorted
  sublists.
- `Papers.arxiv_2105_09313.argmaxList`: executable list argmax maximizing a `ℕ`-valued score.
- `Papers.arxiv_2105_09313.greedyMatrixInit`, `Papers.arxiv_2105_09313.greedyMatrixStep`, and
  `Papers.arxiv_2105_09313.greedyDispersionMatrix`: executable realization of Algorithm 1 on
  encoded distance matrices.

## Main results

- `Papers.arxiv_2105_09313.theorem_3_5_metric_approx_and_runtime`: combined Theorem 3.5 +
  Lemma 3.4 ($2c$-approximation in $O(n^{c+1})$ primitive steps in any metric space).
- `Papers.arxiv_2105_09313.computableInPolyTime_greedyDispersionMatrix`: `MultiTapeTM`
  polynomial-time computability of `greedyDispersionMatrix c` for every fixed `c`.
- `Papers.arxiv_2105_09313.theorem_3_5_polyTime_approx`: machine-level polynomial-time
  $2c$-approximation guarantee on encoded finite metric spaces.
- `Papers.arxiv_2105_09313.theorem_3_5_encoded_witness`: unconditional non-degenerate witness on
  a 5-point encoded metric instance.
-/

public section

namespace Papers.arxiv_2105_09313

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Combined Theorem 3.5 in an Arbitrary Metric Space -/

/-- **Theorem 3.5 (combined approximation & $O(n^{c+1})$ running time, `main.tex`:L160–L185)**:
for every fixed $c \ge 1$, there exists an explicit constant `C > 0` depending only on `c` such
that for every metric space `(X, d)`, every finite point embedding `f : Fin n ↪ X`, and every `k`
with `c + 1 ≤ k ≤ n`, `timedGreedy c k f` runs in at most `C * n ^ (c + 1)` primitive operations
and outputs a `k`-element subset `S_k ⊆ Finset.univ.map f` with strictly positive $c$-dispersion
cost satisfying `cost_c(S*) / cost_c(S_k) ≤ 2c` for every `k`-element subset `S* ⊆ P` (and in
particular `optDispersionCost c k P / cost_c(S_k) ≤ 2c`). -/
theorem theorem_3_5_metric_approx_and_runtime (c : ℕ) (hc : 1 ≤ c) :
    ∃ C : ℕ, 0 < C ∧
      ∀ {X : Type*} [MetricSpace X] {n k : ℕ} (f : Fin n ↪ X), c + 1 ≤ k → k ≤ n →
        let S := ((timedGreedy c k f).val.toFinset).map f
        (timedGreedy c k f).steps ≤ C * n ^ (c + 1) ∧
          S ⊆ Finset.univ.map f ∧
          S.card = k ∧
          0 < dispersionCost c S ∧
          (∀ Sstar ⊆ Finset.univ.map f, Sstar.card = k →
            dispersionCost c Sstar / dispersionCost c S ≤ 2 * (c : ℝ)) ∧
          optDispersionCost c k (Finset.univ.map f) / dispersionCost c S ≤ 2 * (c : ℝ) := by
  obtain ⟨C, hCpos, hC⟩ := timedGreedy_steps_le c hc
  refine ⟨C, hCpos, ?_⟩
  intro X _ n k f hck hkn
  have hseq := timedGreedy_isGreedyDispersionSeq hc f hck hkn
  have hsub_card := hseq.subset_and_card k hck le_rfl
  rw [timedGreedyIter_eq] at hsub_card
  have hpos : 0 < dispersionCost c (((timedGreedy c k f).val.toFinset).map f) :=
    dispersionCost_pos hc (by omega)
  have happrox : ∀ Sstar ⊆ Finset.univ.map f, Sstar.card = k →
      dispersionCost c Sstar / dispersionCost c (((timedGreedy c k f).val.toFinset).map f) ≤
        2 * (c : ℝ) := by
    intro Sstar hsub hcard
    have hr := (hseq.approx_ratio hc hck hsub hcard).2
    rwa [timedGreedyIter_eq] at hr
  have hkP : k ≤ (Finset.univ.map f).card := by
    rw [Finset.card_map, Finset.card_fin]
    exact hkn
  obtain ⟨Sopt, hopt⟩ := exists_isOptimalDispersion (c := c) hkP
  have hopt_ratio :
      optDispersionCost c k (Finset.univ.map f) /
          dispersionCost c (((timedGreedy c k f).val.toFinset).map f) ≤ 2 * (c : ℝ) := by
    rw [← hopt.dispersionCost_eq]
    exact happrox Sopt hopt.subset hopt.card_eq
  exact ⟨hC f hck hkn, hsub_card.1, hsub_card.2, hpos, happrox, hopt_ratio⟩

/-! ### Executable Fixed-Size Sublist Enumeration (`enumSublistsPoly`) -/

/-- Executable enumeration of all strictly increasing `m`-element sublists of `l`. -/
def enumSublistsPoly : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | m + 1, l =>
    l.flatMap fun a ↦
      (enumSublistsPoly m (l.filter fun b ↦ decide (a < b))).map (a :: ·)

/-- Every list produced by `enumSublistsPoly m l` has length `m`, is strictly increasing, and has
all entries in `l`. -/
theorem mem_enumSublistsPoly_spec {m : ℕ} {l S : List ℕ} (hS : S ∈ enumSublistsPoly m l) :
    S.length = m ∧ S.Pairwise (· < ·) ∧ ∀ x ∈ S, x ∈ l := by
  induction m generalizing l S with
  | zero =>
    simp only [enumSublistsPoly, List.mem_singleton] at hS
    subst hS
    exact ⟨rfl, List.Pairwise.nil, fun _ h ↦ by cases h⟩
  | succ m ih =>
    simp only [enumSublistsPoly, List.mem_flatMap, List.mem_map] at hS
    obtain ⟨a, ha, T, hT, rfl⟩ := hS
    obtain ⟨hTlen, hTpw, hTmem⟩ := ih hT
    refine ⟨by simp [hTlen], List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hTpw⟩, fun x hx ↦ ?_⟩
    · exact of_decide_eq_true (List.mem_filter.mp (hTmem b hb)).2
    · rcases List.mem_cons.mp hx with rfl | hxT
      · exact ha
      · exact (List.mem_filter.mp (hTmem x hxT)).1

/-- Completeness of `enumSublistsPoly`: every `m`-element `Finset ℕ` whose elements belong to `l`
appears in `enumSublistsPoly m l` via its sorted list `T.sort (· ≤ ·)`. -/
theorem sort_mem_enumSublistsPoly {m : ℕ} {l : List ℕ} {T : Finset ℕ}
    (hcard : T.card = m) (hsub : ∀ x ∈ T, x ∈ l) :
    T.sort (· ≤ ·) ∈ enumSublistsPoly m l := by
  induction m generalizing l T with
  | zero =>
    have hT : T = ∅ := Finset.card_eq_zero.mp hcard
    subst hT
    simp [enumSublistsPoly]
  | succ m ih =>
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let a : ℕ := T.min' hne
    have haT : a ∈ T := Finset.min'_mem T hne
    have haL : a ∈ l := hsub a haT
    let T' : Finset ℕ := T.erase a
    have hT'card : T'.card = m := by
      rw [Finset.card_erase_of_mem haT, hcard]; omega
    have hT'sub : ∀ b ∈ T', b ∈ l.filter (fun x ↦ decide (a < x)) := by
      intro b hb
      have hbne : b ≠ a := (Finset.mem_erase.mp hb).1
      have hbT : b ∈ T := (Finset.mem_erase.mp hb).2
      have hle : a ≤ b := T.min'_le b hbT
      have hlt : a < b := lt_of_le_of_ne hle (Ne.symm hbne)
      exact List.mem_filter.mpr ⟨hsub b hbT, decide_eq_true hlt⟩
    have hT'mem : T'.sort (· ≤ ·) ∈ enumSublistsPoly m (l.filter fun b ↦ decide (a < b)) :=
      ih hT'card hT'sub
    have hsort_eq : T.sort (· ≤ ·) = a :: T'.sort (· ≤ ·) := by
      have hpw1 : (T.sort (· ≤ ·)).Pairwise (· ≤ ·) := T.pairwise_sort (· ≤ ·)
      have hpw2 : (a :: T'.sort (· ≤ ·)).Pairwise (· ≤ ·) := by
        refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, T'.pairwise_sort (· ≤ ·)⟩
        exact T.min'_le b (Finset.mem_of_mem_erase ((Finset.mem_sort _).mp hb))
      have hnd1 : (T.sort (· ≤ ·)).Nodup := T.sort_nodup _
      have hnd2 : (a :: T'.sort (· ≤ ·)).Nodup := by
        refine List.nodup_cons.mpr ⟨fun h ↦ ?_, T'.sort_nodup _⟩
        exact Finset.notMem_erase a T ((Finset.mem_sort _).mp h)
      have hperm : (T.sort (· ≤ ·)).Perm (a :: T'.sort (· ≤ ·)) := by
        rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
        intro x
        simp only [Finset.mem_sort, List.mem_cons, T', Finset.mem_erase]
        constructor
        · intro hx
          by_cases hxa : x = a
          · exact Or.inl hxa
          · exact Or.inr ⟨hxa, hx⟩
        · rintro (rfl | ⟨_, hx⟩)
          · exact haT
          · exact hx
      exact hperm.eq_of_pairwise' hpw1 hpw2
    rw [hsort_eq]
    simp only [enumSublistsPoly, List.mem_flatMap, List.mem_map]
    exact ⟨a, haL, T'.sort (· ≤ ·), hT'mem, rfl⟩

/-- `enumSublistsPoly m` is `MultiTapeTM` polynomial-time computable for every fixed `m : ℕ`. -/
@[fun_prop]
theorem computableInPolyTime_enumSublistsPoly (m : ℕ) :
    ComputableInPolyTime (enumSublistsPoly m)
      (encList encUnary) (encList (encList encUnary)) := by
  induction m with
  | zero => exact const [[]]
  | succ m ih =>
    have hfilt : ComputableInPolyTime
        (fun p : List ℕ × ℕ ↦ p.1.filter (fun b ↦ decide (p.2 < b)))
        (encPair (encList encUnary) encUnary) (encList encUnary) :=
      filterWithInput (fst _ _) (unary_lt' ((snd _ _).comp (fst _ _)) (snd _ _))
    have hsub : ComputableInPolyTime
        (fun p : List ℕ × ℕ ↦ enumSublistsPoly m (p.1.filter (fun b ↦ decide (p.2 < b))))
        (encPair (encList encUnary) encUnary) (encList (encList encUnary)) :=
      ih.comp hfilt
    have hmap : ComputableInPolyTime
        (fun p : List ℕ × ℕ ↦
          (enumSublistsPoly m (p.1.filter (fun b ↦ decide (p.2 < b)))).map (p.2 :: ·))
        (encPair (encList encUnary) encUnary) (encList (encList encUnary)) :=
      mapWithInput hsub
        ((cons encUnary).comp (((snd _ _).comp (fst _ _)).prod (snd _ _)))
    exact flatMapWithInput id' hmap

/-! ### Executable List Argmax (`argmaxList`) -/

/-- Select an element of `l` maximizing `score : α → ℕ`, returning `default` on `[]`. -/
def argmaxList {α : Type} (score : α → ℕ) (default : α) : List α → α
  | [] => default
  | a :: t =>
    t.foldl (fun best cand ↦ if score best < score cand then cand else best) a

/-- On a nonempty list, `argmaxList` returns an element of the list maximizing `score`. -/
theorem argmaxList_spec {α : Type} (score : α → ℕ) (default : α) {l : List α} (hne : l ≠ []) :
    argmaxList score default l ∈ l ∧
      ∀ y ∈ l, score y ≤ score (argmaxList score default l) := by
  cases l with
  | nil => exact (hne rfl).elim
  | cons a t =>
    simp only [argmaxList]
    have hfold : ∀ (best : α) (xs : List α),
        (xs.foldl (fun b c ↦ if score b < score c then c else b) best = best ∨
          xs.foldl (fun b c ↦ if score b < score c then c else b) best ∈ xs) ∧
        score best ≤ score (xs.foldl (fun b c ↦ if score b < score c then c else b) best) ∧
        ∀ y ∈ xs,
          score y ≤ score (xs.foldl (fun b c ↦ if score b < score c then c else b) best) := by
      intro best xs
      induction xs generalizing best with
      | nil => exact ⟨Or.inl rfl, le_rfl, fun _ h ↦ by cases h⟩
      | cons x xs ih =>
        dsimp only [List.foldl]
        set nxt := if score best < score x then x else best
        have hstep := ih nxt
        have hbest_le : score best ≤ score nxt := by
          dsimp only [nxt]; split_ifs <;> omega
        have hx_le : score x ≤ score nxt := by
          dsimp only [nxt]; split_ifs <;> omega
        refine ⟨?_, hbest_le.trans hstep.2.1, fun y hy ↦ ?_⟩
        · rcases hstep.1 with h | h
          · rw [h]
            dsimp only [nxt]
            split_ifs
            · exact Or.inr (List.mem_cons_self ..)
            · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem x h)
        · rcases List.mem_cons.mp hy with rfl | hxs
          · exact hx_le.trans hstep.2.1
          · exact hstep.2.2 y hxs
    have h := hfold a t
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rcases h.1 with heq | hmem
      · rw [heq]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem a hmem
    · rcases List.mem_cons.mp hy with rfl | ht
      · exact h.2.1
      · exact h.2.2 y ht

/-- Generic `MultiTapeTM` polynomial-time combinator for `argmaxList`. -/
theorem computableInPolyTime_argmaxList {γ π α : Type}
    {encIn : γ ↪ List Bool} {encP : π ↪ List Bool} {encA : α ↪ List Bool}
    {par : γ → π} {score : π → α → ℕ} {default : γ → α} {list : γ → List α}
    (hpar : ComputableInPolyTime par encIn encP)
    (hscore : ComputableInPolyTime (fun p : π × α ↦ score p.1 p.2) (encPair encP encA) encNat)
    (hdefault : ComputableInPolyTime default encIn encA)
    (hlist : ComputableInPolyTime list encIn (encList encA)) :
    ComputableInPolyTime (fun x ↦ argmaxList (score (par x)) (default x) (list x))
      encIn encA := by
  have hstep : ComputableInPolyTime
      (fun p : (π × α) × α ↦ if score p.1.1 p.1.2 < score p.1.1 p.2 then p.2 else p.1.2)
      (encPair (encPair encP encA) encA) encA := by
    have hs1 : ComputableInPolyTime (fun p : (π × α) × α ↦ score p.1.1 p.1.2)
        (encPair (encPair encP encA) encA) encNat :=
      hscore.comp (fst _ _)
    have hs2 : ComputableInPolyTime (fun p : (π × α) × α ↦ score p.1.1 p.2)
        (encPair (encPair encP encA) encA) encNat :=
      hscore.comp (((fst _ _).comp (fst _ _)).prod (snd _ _))
    exact (binary_lt' hs1 hs2).ite_decide (snd _ _) ((snd _ _).comp (fst _ _))
  have htail : ComputableInPolyTime (fun x ↦ (list x).tail) encIn (encList encA) :=
    (listTail encA).comp hlist
  have hhead : ComputableInPolyTime (fun x ↦ (list x).headD (default x)) encIn encA :=
    listHeadDWithInput hlist hdefault
  have hfold : ComputableInPolyTime
      (fun x ↦ (list x).tail.foldl
        (fun best cand ↦ if score (par x) best < score (par x) cand then cand else best)
        ((list x).headD (default x)))
      encIn encA := by
    refine (foldlWith_spec (encA := encA)
      (step := fun p best cand ↦ if score p best < score p cand then cand else best)
      hpar htail hhead hstep
      (fun x _ acc ↦ acc = (list x).headD (default x) ∨ acc ∈ list x)
      (fun _ ↦ Or.inl rfl)
      (fun x consumed acc y hpref hacc ↦ ?_)
      (hlist.polyBounded_length.add hdefault.polyBounded_length)
      (fun x _ acc _ hacc ↦ ?_)).1
    · have hy_mem : y ∈ list x := List.mem_of_mem_tail (hpref.subset (by simp))
      split_ifs
      · exact Or.inr hy_mem
      · exact hacc
    · rcases hacc with rfl | hmem
      · cases hl : list x with
        | nil =>
          simp only [List.headD_nil]
          exact Nat.le_add_left _ _
        | cons a t =>
          simp only [List.headD_cons]
          have hle := length_le_encList_of_mem encA (List.mem_cons_self (a := a) (l := t))
          exact hle.trans (Nat.le_add_right _ _)
      · exact (length_le_encList_of_mem encA hmem).trans (Nat.le_add_right _ _)
  have hite : ComputableInPolyTime
      (fun x ↦ if (list x).isEmpty then default x
        else (list x).tail.foldl
          (fun best cand ↦ if score (par x) best < score (par x) cand then cand else best)
          ((list x).headD (default x)))
      encIn encA :=
    ((listIsEmpty' encA).comp hlist).ite hdefault hfold
  have heq : (fun x ↦ if (list x).isEmpty then default x
        else (list x).tail.foldl
          (fun best cand ↦ if score (par x) best < score (par x) cand then cand else best)
          ((list x).headD (default x))) =
      fun x ↦ argmaxList (score (par x)) (default x) (list x) := by
    ext x
    cases list x <;> rfl
  rwa [heq] at hite

/-! ### Executable Greedy Algorithm on Encoded Distance Matrices -/

/-- Phase 1 of Algorithm 1 on an encoded distance matrix `D`: picks a `(c + 1)`-element subset of
`{0, …, D.length - 1}` maximizing `matrixDispersionCost c D`. -/
def greedyMatrixInit (c : ℕ) (D : List (List ℕ)) : List ℕ :=
  argmaxList (fun S ↦ matrixDispersionCost c D S) []
    (enumSublistsPoly (c + 1) (List.range D.length))

/-- One greedy step (Lines 3–4 of Algorithm 1) on an encoded distance matrix `D`: picks a point
`p ∈ {0, …, D.length - 1} \ S` maximizing `matrixDispersionCost c D (p :: S)` and prepends it. -/
def greedyMatrixStep (c : ℕ) (D : List (List ℕ)) (S : List ℕ) : List ℕ :=
  let cands := (List.range D.length).filter (fun p ↦ !(S.any fun q ↦ decide (q = p)))
  if cands.isEmpty then S
  else argmaxList (fun p ↦ matrixDispersionCost c D (p :: S)) 0 cands :: S

/-- Full executable Algorithm 1 on an encoded `MetricDispersionInstance` `x`. -/
def greedyDispersionMatrix (c : ℕ) (x : MetricDispersionInstance) : List ℕ :=
  (greedyMatrixStep c x.dist)^[min x.dist.length x.k - (c + 1)] (greedyMatrixInit c x.dist)

/-- `greedyMatrixInit c` is `MultiTapeTM` polynomial-time computable (unary point indices). -/
@[fun_prop]
theorem computableInPolyTime_greedyMatrixInit (c : ℕ) :
    ComputableInPolyTime (greedyMatrixInit c)
      (encList (encList encNat)) (encList encUnary) := by
  have hsubs : ComputableInPolyTime
      (fun D : List (List ℕ) ↦ enumSublistsPoly (c + 1) (List.range D.length))
      (encList (encList encNat)) (encList (encList encUnary)) :=
    (computableInPolyTime_enumSublistsPoly (c + 1)).comp (range.comp (length_list _))
  exact computableInPolyTime_argmaxList id'
    (computableInPolyTime_matrixDispersionCost c) (const []) hsubs

/-- `greedyMatrixStep c` is `MultiTapeTM` polynomial-time computable (unary point indices). -/
@[fun_prop]
theorem computableInPolyTime_greedyMatrixStep (c : ℕ) :
    ComputableInPolyTime (fun p : List (List ℕ) × List ℕ ↦ greedyMatrixStep c p.1 p.2)
      (encPair (encList (encList encNat)) (encList encUnary)) (encList encUnary) := by
  let encP := encPair (encList (encList encNat)) (encList encUnary)
  have hrange : ComputableInPolyTime (fun p : List (List ℕ) × List ℕ ↦ List.range p.1.length)
      encP (encList encUnary) :=
    range.comp ((length_list _).comp (fst _ _))
  have hany : ComputableInPolyTime
      (fun r : (List (List ℕ) × List ℕ) × ℕ ↦ r.1.2.any fun q ↦ decide (q = r.2))
      (encPair encP encUnary) encBool :=
    anyWithInput ((snd _ _).comp (fst _ _))
      (unary_eq' (snd _ _) ((snd _ _).comp (fst _ _)))
  have hcands : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ ↦
        (List.range p.1.length).filter (fun q ↦ !(p.2.any fun r ↦ decide (r = q))))
      encP (encList encUnary) :=
    filterWithInput hrange (bool_not.comp hany)
  have hscore : ComputableInPolyTime
      (fun r : (List (List ℕ) × List ℕ) × ℕ ↦ matrixDispersionCost c r.1.1 (r.2 :: r.1.2))
      (encPair encP encUnary) encNat :=
    (computableInPolyTime_matrixDispersionCost c).comp
      (((fst _ _).comp (fst _ _)).prod
        ((cons encUnary).comp ((snd _ _).prod ((snd _ _).comp (fst _ _)))))
  have hbest : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ ↦
        argmaxList (fun q ↦ matrixDispersionCost c p.1 (q :: p.2)) 0
          ((List.range p.1.length).filter (fun q ↦ !(p.2.any fun r ↦ decide (r = q)))))
      encP encUnary :=
    computableInPolyTime_argmaxList id' hscore (const 0) hcands
  have hcons : ComputableInPolyTime
      (fun p : List (List ℕ) × List ℕ ↦
        argmaxList (fun q ↦ matrixDispersionCost c p.1 (q :: p.2)) 0
          ((List.range p.1.length).filter (fun q ↦ !(p.2.any fun r ↦ decide (r = q)))) :: p.2)
      encP (encList encUnary) :=
    (cons encUnary).comp (hbest.prod (snd _ _))
  exact ((listIsEmpty' encUnary).comp hcands).ite (snd _ _) hcons

private lemma computableInPolyTime_unaryList_to_binary :
    ComputableInPolyTime (fun l : List ℕ ↦ l) (encList encUnary) (encList encNat) := by
  have h : ComputableInPolyTime (fun l : List ℕ ↦ l.map (fun n : ℕ ↦ n))
      (encList encUnary) (encList encNat) :=
    mapWithInput id' (unary_to_binary.comp (snd _ _))
  have heq : (fun l : List ℕ ↦ l.map (fun n : ℕ ↦ n)) = fun l : List ℕ ↦ l := by
    ext l; simp
  rwa [heq] at h

/-- **Polynomial-time computability of Algorithm 1**: for every fixed `c : ℕ`,
`greedyDispersionMatrix c` is `MultiTapeTM` polynomial-time computable from `encMetricDispersion`
to `encList encNat`. -/
@[fun_prop]
theorem computableInPolyTime_greedyDispersionMatrix (c : ℕ) :
    ComputableInPolyTime (greedyDispersionMatrix c) encMetricDispersion (encList encNat) := by
  have hD : ComputableInPolyTime (fun x : MetricDispersionInstance ↦ x.dist)
      encMetricDispersion (encList (encList encNat)) := by fun_prop
  have hk : ComputableInPolyTime (fun x : MetricDispersionInstance ↦ x.k)
      encMetricDispersion encNat := by fun_prop
  have hcount : ComputableInPolyTime
      (fun x : MetricDispersionInstance ↦ min x.dist.length x.k - (c + 1))
      encMetricDispersion encUnary :=
    unary_sub' (binary_min_unary' ((length_list _).comp hD) hk) (const (c + 1))
  have hinit : ComputableInPolyTime
      (fun x : MetricDispersionInstance ↦ greedyMatrixInit c x.dist)
      encMetricDispersion (encList encUnary) :=
    (computableInPolyTime_greedyMatrixInit c).comp hD
  have hunary : ComputableInPolyTime (greedyDispersionMatrix c)
      encMetricDispersion (encList encUnary) := by
    refine iterateWith_of_bounded_growth hD hcount hinit
      (computableInPolyTime_greedyMatrixStep c)
      (growth := fun x ↦ 2 * (encList (encList encNat) x.dist).length + 1)
      (((PolyBounded.const 2).mul hD.polyBounded_length).add (PolyBounded.const 1)) ?_
    intro x S
    dsimp only [greedyMatrixStep]
    set cands := (List.range x.dist.length).filter (fun p ↦ !(S.any fun q ↦ decide (q = p)))
    by_cases hemp : cands.isEmpty = true
    · simp only [hemp, ↓reduceIte]
      omega
    · have hne : cands ≠ [] := by
        intro h; rw [h] at hemp; simp at hemp
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      set p := argmaxList (fun p ↦ matrixDispersionCost c x.dist (p :: S)) 0 cands
      have hp_mem : p ∈ cands := (argmaxList_spec _ 0 hne).1
      have hp_lt : p < x.dist.length := List.mem_range.mp (List.mem_filter.mp hp_mem).1
      have hD_le : x.dist.length ≤ (encList (encList encNat) x.dist).length :=
        length_le_length_encList (encList encNat) x.dist
      have hlen_cons :
          (encList encUnary (p :: S)).length =
            (2 * p + 1) + (encList encUnary S).length := by
        simp only [length_encList, List.map_cons, List.sum_cons, encUnary_apply,
          List.length_replicate]
      omega
  exact computableInPolyTime_unaryList_to_binary.comp hunary

/-! ### Correctness & $2c$-Approximation Guarantee of `greedyDispersionMatrix` -/

private lemma greedyMatrixInit_spec (c : ℕ) {D : List (List ℕ)} (hD : IsMetricMatrix D)
    (hcn : c + 1 ≤ D.length) :
    (greedyMatrixInit c D).Nodup ∧
      (greedyMatrixInit c D).length = c + 1 ∧
      (∀ p ∈ greedyMatrixInit c D, p < D.length) ∧
      ∀ (hsub : ∀ p ∈ greedyMatrixInit c D, p < D.length),
        IsOptimalDispersion c (c + 1) (Finset.univ : Finset (MetricMatrixPoint D hD))
          (listToMetricFinset hD (greedyMatrixInit c D) hsub) := by
  have hsubs_ne : enumSublistsPoly (c + 1) (List.range D.length) ≠ [] := by
    have hmem : (Finset.range (c + 1)).sort (· ≤ ·) ∈
        enumSublistsPoly (c + 1) (List.range D.length) :=
      sort_mem_enumSublistsPoly (Finset.card_range (c + 1)) fun x hx ↦
        List.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) hcn)
    intro h; rw [h] at hmem; cases hmem
  have hspec := argmaxList_spec (fun S ↦ matrixDispersionCost c D S) [] hsubs_ne
  have hS_info := mem_enumSublistsPoly_spec hspec.1
  have hnd : (greedyMatrixInit c D).Nodup := hS_info.2.1.imp ne_of_lt
  have hlen : (greedyMatrixInit c D).length = c + 1 := hS_info.1
  have hlt : ∀ p ∈ greedyMatrixInit c D, p < D.length := fun p hp ↦
    List.mem_range.mp (hS_info.2.2 p hp)
  refine ⟨hnd, hlen, hlt, fun hsub ↦ ?_⟩
  refine ⟨Finset.subset_univ _, ?_, ?_⟩
  · rw [card_listToMetricFinset hD hnd hsub, hlen]
  · intro T _ hTcard
    let Tidx : Finset ℕ := T.image fun x ↦ (x.idx : ℕ)
    have hTidx_card : Tidx.card = c + 1 := by
      rw [Finset.card_image_of_injective T (fun x y h ↦ MetricMatrixPoint.ext (Fin.ext h)), hTcard]
    have hTidx_sub : ∀ i ∈ Tidx, i ∈ List.range D.length := by
      intro i hi
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
      exact List.mem_range.mpr x.idx.isLt
    set L := Tidx.sort (· ≤ ·)
    have hL_mem : L ∈ enumSublistsPoly (c + 1) (List.range D.length) :=
      sort_mem_enumSublistsPoly hTidx_card hTidx_sub
    have hL_nd : L.Nodup := Tidx.sort_nodup _
    have hL_lt : ∀ i ∈ L, i < D.length := fun i hi ↦
      List.mem_range.mp (hTidx_sub i ((Finset.mem_sort _).mp hi))
    have hL_len : L.length = c + 1 := by
      rw [Finset.length_sort, hTidx_card]
    have hL_finset : listToMetricFinset hD L hL_lt = T := by
      ext x
      rw [mem_listToMetricFinset]
      simp only [L, Finset.mem_sort, Tidx, Finset.mem_image]
      constructor
      · rintro ⟨y, hyT, hxy⟩
        have hyx : y = x := MetricMatrixPoint.ext (Fin.ext hxy)
        exact hyx ▸ hyT
      · intro hxT
        exact ⟨x, hxT, rfl⟩
    have hcost_le : matrixDispersionCost c D L ≤ matrixDispersionCost c D (greedyMatrixInit c D) :=
      hspec.2 L hL_mem
    have hreal_le : ((matrixDispersionCost c D L : ℕ) : ℝ) ≤
        ((matrixDispersionCost c D (greedyMatrixInit c D) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcost_le
    rw [matrixDispersionCost_cast_eq hD hL_nd hL_lt (by omega),
      matrixDispersionCost_cast_eq hD hnd hsub (by omega), hL_finset] at hreal_le
    exact hreal_le

private lemma greedyMatrixSeq_inv (c : ℕ) {D : List (List ℕ)} (hD : IsMetricMatrix D)
    (hcn : c + 1 ≤ D.length) (m : ℕ) (hm : c + 1 + m ≤ D.length) :
    let S := (greedyMatrixStep c D)^[m] (greedyMatrixInit c D)
    S.Nodup ∧ S.length = c + 1 + m ∧ ∀ p ∈ S, p < D.length := by
  induction m with
  | zero =>
    have hi := greedyMatrixInit_spec c hD hcn
    exact ⟨hi.1, by simpa using hi.2.1, hi.2.2.1⟩
  | succ m ih =>
    obtain ⟨hnd, hlen, hlt⟩ := ih (by omega)
    set S := (greedyMatrixStep c D)^[m] (greedyMatrixInit c D)
    have hstep_eq : (greedyMatrixStep c D)^[m + 1] (greedyMatrixInit c D) =
        greedyMatrixStep c D S := Function.iterate_succ_apply' _ _ _
    rw [hstep_eq]
    dsimp only [greedyMatrixStep]
    set cands := (List.range D.length).filter (fun p ↦ !(S.any fun q ↦ decide (q = p)))
    have hcands_ne : cands ≠ [] := by
      have hcard_lt : S.toFinset.card < (Finset.range D.length).card := by
        rw [List.toFinset_card_of_nodup hnd, Finset.card_range, hlen]
        omega
      have hsdiff_ne : (Finset.range D.length \ S.toFinset).Nonempty :=
        Finset.sdiff_nonempty.mpr fun hsub ↦
          not_le_of_gt hcard_lt (Finset.card_le_card hsub)
      obtain ⟨p, hp⟩ := hsdiff_ne
      rw [Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset] at hp
      have hp_mem : p ∈ cands := by
        refine List.mem_filter.mpr ⟨List.mem_range.mpr hp.1, ?_⟩
        simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
        intro q hq hqp
        exact hp.2 (hqp ▸ hq)
      intro h; rw [h] at hp_mem; cases hp_mem
    have hemp_false : cands.isEmpty = false := by
      cases hc : cands with
      | nil => exact (hcands_ne hc).elim
      | cons _ _ => rfl
    simp only [hemp_false, Bool.false_eq_true, ↓reduceIte]
    set p := argmaxList (fun q ↦ matrixDispersionCost c D (q :: S)) 0 cands
    have hp_mem : p ∈ cands := (argmaxList_spec _ 0 hcands_ne).1
    have hp_lt : p < D.length := List.mem_range.mp (List.mem_filter.mp hp_mem).1
    have hp_notMem : p ∉ S := by
      have hflt := (List.mem_filter.mp hp_mem).2
      simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hflt
      intro hpS
      exact hflt p hpS rfl
    refine ⟨List.nodup_cons.mpr ⟨hp_notMem, hnd⟩, by simp [hlen]; omega, fun q hq ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hqS
    · exact hp_lt
    · exact hlt q hqS

/-- **Theorem 3.5 (machine-level `MultiTapeTM` polynomial-time $2c$-approximation,
`main.tex`:L168–L185)**: for every fixed $c \ge 1$, `greedyDispersionMatrix c` is polynomial-time
computable on `MultiTapeTM`, and on every valid encoded metric instance `x` (`IsMetricMatrix x.dist`
with `c + 1 ≤ x.k ≤ x.dist.length`), it returns a duplicate-free `x.k`-element list of valid point
indices whose induced subset `S ⊆ MetricMatrixPoint x.dist hD` has strictly positive $c$-dispersion
cost and satisfies `cost_c(S*) / cost_c(S) ≤ 2c` for every `x.k`-element subset `S*` (and
`optDispersionCost c x.k Finset.univ / cost_c(S) ≤ 2c`). -/
theorem theorem_3_5_polyTime_approx (c : ℕ) (hc : 1 ≤ c) :
    ComputableInPolyTime (greedyDispersionMatrix c) encMetricDispersion (encList encNat) ∧
      ∀ (x : MetricDispersionInstance) (hD : IsMetricMatrix x.dist),
        c + 1 ≤ x.k → x.k ≤ x.dist.length →
        let L := greedyDispersionMatrix c x
        L.Nodup ∧
          L.length = x.k ∧
          ∃ (hL : ∀ p ∈ L, p < x.dist.length),
            let S := listToMetricFinset hD L hL
            0 < dispersionCost c S ∧
              (∀ Sstar : Finset (MetricMatrixPoint x.dist hD), Sstar.card = x.k →
                dispersionCost c Sstar / dispersionCost c S ≤ 2 * (c : ℝ)) ∧
              optDispersionCost c x.k (Finset.univ : Finset (MetricMatrixPoint x.dist hD)) /
                dispersionCost c S ≤ 2 * (c : ℝ) := by
  refine ⟨computableInPolyTime_greedyDispersionMatrix c, ?_⟩
  intro x hD hck hkn
  have hcn : c + 1 ≤ x.dist.length := hck.trans hkn
  have hmin : min x.dist.length x.k = x.k := min_eq_right hkn
  let seqList : ℕ → List ℕ := fun j ↦ (greedyMatrixStep c x.dist)^[j - (c + 1)]
    (greedyMatrixInit c x.dist)
  have hinv : ∀ j, c + 1 ≤ j → j ≤ x.k →
      (seqList j).Nodup ∧ (seqList j).length = j ∧ ∀ p ∈ seqList j, p < x.dist.length := by
    intro j hlo hhi
    have h := greedyMatrixSeq_inv c hD hcn (j - (c + 1)) (by omega)
    dsimp only [seqList]
    exact ⟨h.1, by have hlen := h.2.1; omega, h.2.2⟩
  let seqFin : ℕ → Finset (MetricMatrixPoint x.dist hD) := fun j ↦
    if h : ∀ p ∈ seqList j, p < x.dist.length then listToMetricFinset hD (seqList j) h else ∅
  have hseqFin_eq : ∀ j (h : ∀ p ∈ seqList j, p < x.dist.length),
      seqFin j = listToMetricFinset hD (seqList j) h := fun j h ↦ dite_eq_left h
  have hseq : IsGreedyDispersionSeq c x.k (Finset.univ : Finset (MetricMatrixPoint x.dist hD))
      seqFin := by
    rw [isGreedyDispersionSeq_iff]
    constructor
    · have hi := greedyMatrixInit_spec c hD hcn
      have h0 : seqList (c + 1) = greedyMatrixInit c x.dist := by
        simp [seqList]
      have hsub0 : ∀ p ∈ seqList (c + 1), p < x.dist.length := by
        rw [h0]; exact hi.2.2.1
      rw [hseqFin_eq (c + 1) hsub0]
      simpa only [h0] using hi.2.2.2 hi.2.2.1
    · intro j hlo hlt
      obtain ⟨hnd_j, hlen_j, hlt_j⟩ := hinv j hlo (le_of_lt hlt)
      set S := seqList j
      have hsucc : seqList (j + 1) = greedyMatrixStep c x.dist S := by
        dsimp only [seqList, S]
        rw [show j + 1 - (c + 1) = (j - (c + 1)) + 1 by omega, Function.iterate_succ_apply']
      set cands := (List.range x.dist.length).filter (fun p ↦ !(S.any fun q ↦ decide (q = p)))
      have hcands_ne : cands ≠ [] := by
        have hcard_lt : S.toFinset.card < (Finset.range x.dist.length).card := by
          rw [List.toFinset_card_of_nodup hnd_j, Finset.card_range, hlen_j]
          omega
        have hsdiff_ne : (Finset.range x.dist.length \ S.toFinset).Nonempty :=
          Finset.sdiff_nonempty.mpr fun hsub ↦
            not_le_of_gt hcard_lt (Finset.card_le_card hsub)
        obtain ⟨p, hp⟩ := hsdiff_ne
        rw [Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset] at hp
        have hp_mem : p ∈ cands := by
          refine List.mem_filter.mpr ⟨List.mem_range.mpr hp.1, ?_⟩
          simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
          intro q hq hqp
          exact hp.2 (hqp ▸ hq)
        intro h; rw [h] at hp_mem; cases hp_mem
      have hemp_false : cands.isEmpty = false := by
        cases hc' : cands with
        | nil => exact (hcands_ne hc').elim
        | cons _ _ => rfl
      set pstar := argmaxList (fun p ↦ matrixDispersionCost c x.dist (p :: S)) 0 cands
      have hmax := argmaxList_spec (fun p ↦ matrixDispersionCost c x.dist (p :: S)) 0 hcands_ne
      have hpstar_lt : pstar < x.dist.length :=
        List.mem_range.mp (List.mem_filter.mp hmax.1).1
      have hpstar_notMem : pstar ∉ S := by
        have hflt := (List.mem_filter.mp hmax.1).2
        simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hflt
        intro h; exact hflt pstar h rfl
      have hsucc_eq : seqList (j + 1) = pstar :: S := by
        rw [hsucc]
        dsimp only [greedyMatrixStep]
        change (if cands.isEmpty then S else pstar :: S) = pstar :: S
        simp only [hemp_false, Bool.false_eq_true, ↓reduceIte]
      have hlt_j1 : ∀ p ∈ seqList (j + 1), p < x.dist.length := (hinv (j + 1) (by omega) hlt).2.2
      have hnd_j1 : (pstar :: S).Nodup := List.nodup_cons.mpr ⟨hpstar_notMem, hnd_j⟩
      let xstar : MetricMatrixPoint x.dist hD := ⟨⟨pstar, hpstar_lt⟩⟩
      have hxstar_sdiff : xstar ∈ Finset.univ \ seqFin j := by
        rw [hseqFin_eq j hlt_j, Finset.mem_sdiff]
        exact ⟨Finset.mem_univ _, fun h ↦ hpstar_notMem (mem_listToMetricFinset.mp h)⟩
      have hinsert_eq : seqFin (j + 1) = insert xstar (seqFin j) := by
        rw [hseqFin_eq (j + 1) hlt_j1, hseqFin_eq j hlt_j]
        ext y
        simp only [mem_listToMetricFinset, Finset.mem_insert, hsucc_eq, List.mem_cons]
        constructor
        · rintro (hy | hy)
          · exact Or.inl (MetricMatrixPoint.ext (Fin.ext hy))
          · exact Or.inr hy
        · rintro (rfl | hy)
          · exact Or.inl rfl
          · exact Or.inr hy
      refine ⟨xstar, hxstar_sdiff, hinsert_eq, fun q hq ↦ ?_⟩
      rw [hseqFin_eq j hlt_j, Finset.mem_sdiff] at hq
      have hq_notMem : (q.idx : ℕ) ∉ S := fun h ↦ hq.2 (mem_listToMetricFinset.mpr h)
      have hq_cand : (q.idx : ℕ) ∈ cands := by
        refine List.mem_filter.mpr ⟨List.mem_range.mpr q.idx.isLt, ?_⟩
        simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
        intro r hr hrq
        exact hq_notMem (hrq ▸ hr)
      have hle_nat := hmax.2 q.idx hq_cand
      have hle_real : ((matrixDispersionCost c x.dist ((q.idx : ℕ) :: S) : ℕ) : ℝ) ≤
          ((matrixDispersionCost c x.dist (pstar :: S) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hle_nat
      have hq_lt_all : ∀ r ∈ (q.idx : ℕ) :: S, r < x.dist.length := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hrS
        · exact q.idx.isLt
        · exact hlt_j r hrS
      have hp_lt_all : ∀ r ∈ pstar :: S, r < x.dist.length := by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hrS
        · exact hpstar_lt
        · exact hlt_j r hrS
      have hq_nd : ((q.idx : ℕ) :: S).Nodup := List.nodup_cons.mpr ⟨hq_notMem, hnd_j⟩
      rw [matrixDispersionCost_cast_eq hD hq_nd hq_lt_all (by simp [hlen_j]; omega),
        matrixDispersionCost_cast_eq hD hnd_j1 hp_lt_all (by simp [hlen_j]; omega)] at hle_real
      have hq_fin : listToMetricFinset hD ((q.idx : ℕ) :: S) hq_lt_all = insert q (seqFin j) := by
        rw [hseqFin_eq j hlt_j]
        ext y
        simp only [mem_listToMetricFinset, List.mem_cons, Finset.mem_insert]
        constructor
        · rintro (hy | hy)
          · exact Or.inl (MetricMatrixPoint.ext (Fin.ext hy))
          · exact Or.inr hy
        · rintro (rfl | hy)
          · exact Or.inl rfl
          · exact Or.inr hy
      have hp_fin : listToMetricFinset hD (pstar :: S) hp_lt_all = seqFin (j + 1) := by
        rw [hseqFin_eq (j + 1) hlt_j1]
        ext y
        simp only [mem_listToMetricFinset, hsucc_eq]
      rwa [hq_fin, hp_fin] at hle_real
  have hLk : greedyDispersionMatrix c x = seqList x.k := by
    simp only [greedyDispersionMatrix, hmin, seqList]
  obtain ⟨hnd_k, hlen_k, hlt_k⟩ := hinv x.k hck le_rfl
  rw [← hLk] at hnd_k hlen_k hlt_k
  refine ⟨hnd_k, hlen_k, hlt_k, ?_⟩
  have hS_eq : listToMetricFinset hD (greedyDispersionMatrix c x) hlt_k = seqFin x.k := by
    rw [hseqFin_eq x.k (by rwa [← hLk])]
    ext y
    simp only [mem_listToMetricFinset, hLk]
  rw [hS_eq]
  have hpos : 0 < dispersionCost c (seqFin x.k) := by
    have hcard_k := (hseq.subset_and_card x.k hck le_rfl).2
    exact dispersionCost_pos hc (by omega)
  refine ⟨hpos, ?_, ?_⟩
  · intro Sstar hSstarCard
    exact (hseq.approx_ratio hc hck (Finset.subset_univ Sstar) hSstarCard).2
  · have hcard_univ : x.k ≤ (Finset.univ : Finset (MetricMatrixPoint x.dist hD)).card := by
      rw [card_univ_metricMatrixPoint]
      exact hkn
    obtain ⟨Sstar, hopt⟩ := exists_isOptimalDispersion (c := c) hcard_univ
    rw [← hopt.dispersionCost_eq]
    exact (hseq.approx_ratio hc hck hopt.subset hopt.card_eq).2

/-! ### Unconditional Non-Degenerate Encoded Witness for Theorem 3.5 -/

/-- Unconditional non-degenerate intended-domain witness for `theorem_3_5_polyTime_approx`:
the 5-point finite metric space `{0, 1, 3, 6, 10} ⊆ ℝ` encoded as an integer distance matrix with
`c = 2` and `k = 4` satisfies `IsMetricMatrix`, and `greedyDispersionMatrix 2` outputs a
duplicate-free 4-subset with strictly positive `2`-dispersion cost achieving approximation ratio
`≤ 4`. -/
theorem theorem_3_5_encoded_witness :
    let D : List (List ℕ) :=
      [ [0, 1, 3, 6, 10],
        [1, 0, 2, 5, 9],
        [3, 2, 0, 3, 7],
        [6, 5, 3, 0, 4],
        [10, 9, 7, 4, 0] ]
    let x : MetricDispersionInstance := ⟨D, 4, 0⟩
    ∃ (hD : IsMetricMatrix x.dist),
      (greedyDispersionMatrix 2 x).Nodup ∧
      (greedyDispersionMatrix 2 x).length = 4 ∧
      ∃ (hL : ∀ p ∈ greedyDispersionMatrix 2 x, p < x.dist.length),
        0 < dispersionCost 2 (listToMetricFinset hD (greedyDispersionMatrix 2 x) hL) ∧
        optDispersionCost 2 4 (Finset.univ : Finset (MetricMatrixPoint x.dist hD)) /
          dispersionCost 2 (listToMetricFinset hD (greedyDispersionMatrix 2 x) hL) ≤ 4 := by
  intro D x
  have hD : IsMetricMatrix D := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro i hi j hj
      have h5 : D.length = 5 := rfl
      rw [h5] at hi hj
      interval_cases i <;> interval_cases j <;> decide
    · intro i hi j hj l hl
      have h5 : D.length = 5 := rfl
      rw [h5] at hi hj hl
      interval_cases i <;> interval_cases j <;> interval_cases l <;> decide
    · intro i hi
      have h5 : D.length = 5 := rfl
      rw [h5] at hi
      interval_cases i <;> decide
    · intro i hi j hj hne
      have h5 : D.length = 5 := rfl
      rw [h5] at hi hj
      interval_cases i <;> interval_cases j <;> simp at hne <;> decide
  have hthm := (theorem_3_5_polyTime_approx 2 (by omega)).2 x hD (by decide) (by decide)
  obtain ⟨hnd, hlen, hL, hpos, _, hopt⟩ := hthm
  refine ⟨hD, hnd, hlen, hL, hpos, ?_⟩
  norm_num at hopt ⊢
  exact hopt

end Papers.arxiv_2105_09313
