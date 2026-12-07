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

public import Papers.arxiv_2105_09313.GreedyApproximation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Running-Time Analysis ($O(n^{c+1})$) of Algorithm 1 (Lemma 3.4)

This module formalizes **Lemma 3.4 (`\label{prev_lemma}`, `main.tex`:L160–L166)**: the running time
of Algorithm 1 (`GreedyDispersionAlgorithm`) is $O(n^{c+1})$ for every fixed $c \ge 1$.

We implement an operation-counted realization `timedGreedy` of Algorithm 1 on any finite point set
`f : Fin n ↪ X` in a metric space `(X, d)` using a `Timed α` cost-tracking pair `(val, steps)` that
charges every subset enumeration step, distance evaluation, comparison, and addition:

- **Phase 1 (Line 1, `main.tex`:L120)**: enumerates all $\binom{n}{c+1}$ subsets of size $c+1$ via
  `enumSublists`, evaluates $\mathrm{cost}_c(T)$ on each in $O(c^2)$ steps, and selects the
  maximizer $S_{c+1}$ in $O(n^{c+1})$ total steps.
- **Phase 2 (Lines 2–4, `main.tex`:L121–L124)**: maintains for each point $u \in P$ the sorted
  length-$c$ list of its $c$ smallest distances to the current set $S_j \setminus \{u\}$.
  - For $c = 1$, using the algebraic identity `dispersionCost_one_insert`, each greedy iteration
    scans and updates the table in $O(n)$ steps, giving $O(n^2) = O(n^{1+1})$ total steps.
  - For $c \ge 2$, each greedy iteration evaluates every candidate $p \notin S_j$ in $O(c n)$ steps
    (thus $O(c n^2)$ per iteration) and updates the table in $O(c n)$ steps, giving
    $O(c n^3) \le O(c n^{c+1})$ total steps.

## Main definitions

- `Papers.arxiv_2105_09313.Timed`: computation output paired with primitive operation count.
- `Papers.arxiv_2105_09313.enumSublists`: step-counted enumeration of all `m`-element sublists.
- `Papers.arxiv_2105_09313.timedGreedy`: full step-counted realization of Algorithm 1.

## Main results

- `Papers.arxiv_2105_09313.timedGreedy_isGreedyDispersionSeq`: the iterates produced by
  `timedGreedy` satisfy the Algorithm 1 specification `IsGreedyDispersionSeq` (and hence achieve
  the $2c$-factor approximation ratio of Theorem 3.5).
- `Papers.arxiv_2105_09313.timedGreedy_steps_le` (**Lemma 3.4, `\label{prev_lemma}`**,
  `main.tex`:L160–L166): for every fixed $c \ge 1$, there is an explicit constant $C_c$ such that
  for all $c + 1 \le k \le n$ and any metric point embedding `f : Fin n ↪ X`, the total primitive
  step count of `timedGreedy c k f` is at most $C_c \cdot n^{c+1}$.
-/

public section

namespace Papers.arxiv_2105_09313

/-- A computation result paired with its exact count of primitive operations (subset enumeration
steps, distance evaluations, comparisons, and additions). -/
@[ext]
structure Timed (α : Type*) where
  /-- The computed output value. -/
  val : α
  /-- The number of primitive operations performed. -/
  steps : ℕ

/-! ### Capped sorted insertion (`O(c)` per update) -/

/-- Insert a real distance `x` into a non-decreasing list `l`, retaining only the first `c`
smallest entries, while counting comparison/copy steps. -/
noncomputable def insertCapped : ℕ → ℝ → List ℝ → Timed (List ℝ)
  | 0, _, _ => ⟨[], 1⟩
  | _ + 1, x, [] => ⟨[x], 1⟩
  | m + 1, x, y :: ys => by
    classical
    exact if x ≤ y then
      ⟨x :: (y :: ys).take m, m + 1⟩
    else
      let r := insertCapped m x ys
      ⟨y :: r.val, r.steps + 1⟩

/-- Step bound for `insertCapped`: at most `c + 1` steps. -/
theorem insertCapped_steps_le (c : ℕ) (x : ℝ) (l : List ℝ) :
    (insertCapped c x l).steps ≤ c + 1 := by
  induction c generalizing l with
  | zero => simp [insertCapped]
  | succ m ih =>
    cases l with
    | nil => simp [insertCapped]
    | cons y ys =>
      classical
      simp only [insertCapped]
      split_ifs
      · dsimp only; omega
      · dsimp only; have h := ih ys; omega

/-- Value specification for `insertCapped`: equals `(l.orderedInsert (· ≤ ·) x).take c`. -/
theorem insertCapped_val (c : ℕ) (x : ℝ) (l : List ℝ) :
    (insertCapped c x l).val = (l.orderedInsert (· ≤ ·) x).take c := by
  induction c generalizing l with
  | zero => simp [insertCapped]
  | succ m ih =>
    cases l with
    | nil => simp [insertCapped]
    | cons y ys =>
      classical
      simp only [insertCapped, List.orderedInsert_cons]
      split_ifs with hxy
      · simp
      · simp [ih ys]

private lemma take_orderedInsert_take (c : ℕ) (x : ℝ) (l : List ℝ) :
    ((l.take c).orderedInsert (· ≤ ·) x).take c = (l.orderedInsert (· ≤ ·) x).take c := by
  induction c generalizing l with
  | zero => simp
  | succ m ih =>
    cases l with
    | nil => simp
    | cons y ys =>
      classical
      simp only [List.take_succ_cons, List.orderedInsert_cons]
      split_ifs with hxy
      · cases m with
        | zero => rfl
        | succ k => simp [List.take_take]
      · simp only [List.take_succ_cons, ih ys]

private lemma orderedInsert_mergeSort (x : ℝ) (l : List ℝ) :
    (l.mergeSort (· ≤ ·)).orderedInsert (· ≤ ·) x = (x :: l).mergeSort (· ≤ ·) := by
  classical
  have hperm :
      ((l.mergeSort (· ≤ ·)).orderedInsert (· ≤ ·) x).Perm ((x :: l).mergeSort (· ≤ ·)) := by
    have h1 : ((l.mergeSort (· ≤ ·)).orderedInsert (· ≤ ·) x).Perm (x :: l.mergeSort (· ≤ ·)) :=
      List.perm_orderedInsert (· ≤ ·) x (l.mergeSort (· ≤ ·))
    have h2 : (x :: l.mergeSort (· ≤ ·)).Perm (x :: l) := (List.mergeSort_perm l (· ≤ ·)).cons x
    exact (h1.trans h2).trans (List.mergeSort_perm (x :: l) (· ≤ ·)).symm
  have hs1 : ((l.mergeSort (· ≤ ·)).orderedInsert (· ≤ ·) x).Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort' (· ≤ ·) l).orderedInsert x
  have hs2 : ((x :: l).mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
    List.pairwise_mergeSort' (· ≤ ·) (x :: l)
  exact hperm.eq_of_pairwise' hs1 hs2

/-- Maintaining a `c`-capped sorted list via `insertCapped` stays synchronized with sorting the
full list and taking `c` entries. -/
theorem insertCapped_val_take_mergeSort (c : ℕ) (x : ℝ) (l : List ℝ) :
    (insertCapped c x ((l.mergeSort (· ≤ ·)).take c)).val =
      ((x :: l).mergeSort (· ≤ ·)).take c := by
  rw [insertCapped_val, take_orderedInsert_take, orderedInsert_mergeSort]

/-- Sum of a list of reals paired with its exact step count (`l.length + 1` additions/checks). -/
noncomputable def timedSum : List ℝ → Timed ℝ
  | [] => ⟨0, 1⟩
  | a :: t =>
    let r := timedSum t
    ⟨a + r.val, r.steps + 1⟩

private lemma timedSum_val (l : List ℝ) : (timedSum l).val = l.sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [timedSum, ih]

private lemma timedSum_steps (l : List ℝ) : (timedSum l).steps = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [timedSum, ih]

/-! ### Phase 1: Enumerating all `m`-element sublists in `O(n^m)` steps -/

/-- Step-counted enumeration of all `m`-element sublists of `xs`. -/
def enumSublists {α : Type*} : ℕ → List α → Timed (List (List α))
  | 0, _ => ⟨[[]], 1⟩
  | _ + 1, [] => ⟨[], 1⟩
  | m + 1, a :: xs =>
    let r1 := enumSublists m xs
    let r2 := enumSublists (m + 1) xs
    ⟨r1.val.map (a :: ·) ++ r2.val, r1.steps + r2.steps + r1.val.length + 1⟩

/-- Every list returned by `enumSublists m xs` has length `m`. -/
theorem enumSublists_length_elem {α : Type*} (m : ℕ) (xs : List α) :
    ∀ t ∈ (enumSublists m xs).val, t.length = m := by
  induction m generalizing xs with
  | zero =>
    intro t ht
    simp only [enumSublists, List.mem_singleton] at ht
    subst ht
    rfl
  | succ m ih =>
    induction xs with
    | nil =>
      intro t ht
      simp [enumSublists] at ht
    | cons a xs ihx =>
      intro t ht
      simp only [enumSublists, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨s, hs, rfl⟩ | ht2
      · simp [ih xs s hs]
      · exact ihx t ht2

/-- Every list returned by `enumSublists m xs` is a sublist of `xs`. -/
theorem enumSublists_sublist {α : Type*} (m : ℕ) (xs : List α) :
    ∀ t ∈ (enumSublists m xs).val, List.Sublist t xs := by
  induction m generalizing xs with
  | zero =>
    intro t ht
    simp only [enumSublists, List.mem_singleton] at ht
    subst ht
    exact List.nil_sublist xs
  | succ m ih =>
    induction xs with
    | nil =>
      intro t ht
      simp [enumSublists] at ht
    | cons a xs ihx =>
      intro t ht
      simp only [enumSublists, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨s, hs, rfl⟩ | ht2
      · exact (ih xs s hs).cons_cons a
      · exact (ihx t ht2).cons a

/-- Every `m`-element sublist of `xs` appears in `(enumSublists m xs).val`. -/
theorem mem_enumSublists_of_sublist {α : Type*} {m : ℕ} {t xs : List α}
    (hsub : List.Sublist t xs) (hlen : t.length = m) :
    t ∈ (enumSublists m xs).val := by
  induction hsub generalizing m with
  | slnil =>
    subst hlen
    simp [enumSublists]
  | cons a hsub ih =>
    cases m with
    | zero =>
      have ht : _ = [] := List.eq_nil_of_length_eq_zero hlen
      simp [ht, enumSublists]
    | succ m =>
      simp only [enumSublists, List.mem_append]
      exact Or.inr (ih hlen)
  | cons_cons a hsub ih =>
    cases m with
    | zero => simp at hlen
    | succ m =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [enumSublists, List.mem_append, List.mem_map]
      exact Or.inl ⟨_, ih hlen, rfl⟩

/-- Exact cardinality of `enumSublists`: `(enumSublists m xs).val.length = xs.length.choose m`. -/
theorem enumSublists_card {α : Type*} (m : ℕ) (xs : List α) :
    (enumSublists m xs).val.length = xs.length.choose m := by
  induction xs generalizing m with
  | nil =>
    cases m <;> simp [enumSublists]
  | cons a xs ih =>
    cases m with
    | zero => simp [enumSublists]
    | succ m =>
      simp only [enumSublists, List.length_append, List.length_map, ih m, ih (m + 1),
        List.length_cons, Nat.choose_succ_succ]

private def partialBinomSum (m n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (m + 1), n.choose j

private lemma partialBinomSum_zero (n : ℕ) : partialBinomSum 0 n = 1 := by
  simp [partialBinomSum]

private lemma partialBinomSum_ge_one (m n : ℕ) : 1 ≤ partialBinomSum m n := by
  have h0 : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
  calc 1 = n.choose 0 := (Nat.choose_zero_right n).symm
    _ ≤ partialBinomSum m n :=
      Finset.single_le_sum (f := fun j ↦ n.choose j) (fun _ _ ↦ Nat.zero_le _) h0

private lemma choose_le_partialBinomSum (m n : ℕ) : n.choose m ≤ partialBinomSum m n := by
  have hm : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
  exact Finset.single_le_sum (f := fun j ↦ n.choose j) (fun _ _ ↦ Nat.zero_le _) hm

private lemma partialBinomSum_succ_succ (m n : ℕ) :
    partialBinomSum (m + 1) (n + 1) = partialBinomSum m n + partialBinomSum (m + 1) n := by
  simp only [partialBinomSum]
  rw [Finset.sum_range_succ' (fun j ↦ (n + 1).choose j) (m + 1)]
  rw [Finset.sum_range_succ' (fun j ↦ n.choose j) (m + 1)]
  simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Nat.succ_eq_add_one]
  rw [Finset.sum_add_distrib]
  omega

private lemma choose_le_pow_self (j n : ℕ) : n.choose j ≤ n ^ j := by
  induction n generalizing j with
  | zero =>
    cases j <;> simp
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.choose_succ_succ]
      have h1 : n.choose j ≤ n ^ j := ih j
      have h2 : n.choose (j + 1) ≤ n ^ (j + 1) := ih (j + 1)
      have h3 : n ^ j ≤ (n + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ n) j
      calc n.choose j + n.choose (j + 1) ≤ n ^ j + n ^ (j + 1) := Nat.add_le_add h1 h2
        _ = n ^ j * (n + 1) := by rw [pow_succ]; ring
        _ ≤ (n + 1) ^ j * (n + 1) := Nat.mul_le_mul_right (n + 1) h3
        _ = (n + 1) ^ (j + 1) := (pow_succ (n + 1) j).symm

private lemma partialBinomSum_le_pow (m n : ℕ) (hn : 1 ≤ n) :
    partialBinomSum m n ≤ (m + 1) * n ^ m := by
  have hterm : ∀ j ∈ Finset.range (m + 1), n.choose j ≤ n ^ m := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc n.choose j ≤ n ^ j := choose_le_pow_self j n
      _ ≤ n ^ m := Nat.pow_le_pow_right hn hjm
  calc partialBinomSum m n ≤ ∑ _j ∈ Finset.range (m + 1), n ^ m := Finset.sum_le_sum hterm
    _ = (m + 1) * n ^ m := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Exact step bound for `enumSublists`: `(enumSublists m xs).steps + 1 ≤
(2 * m + 4) * partialBinomSum m xs.length`. -/
private theorem enumSublists_steps_le_partialBinomSum {α : Type*} (m : ℕ) (xs : List α) :
    (enumSublists m xs).steps + 1 ≤ (2 * m + 4) * partialBinomSum m xs.length := by
  induction xs generalizing m with
  | nil =>
    cases m with
    | zero => simp [enumSublists, partialBinomSum]
    | succ m =>
      have h1 := partialBinomSum_ge_one (m + 1) 0
      simp only [enumSublists, List.length_nil]
      nlinarith
  | cons a xs ih =>
    cases m with
    | zero => simp [enumSublists, partialBinomSum]
    | succ m =>
      simp only [enumSublists, List.length_cons]
      have h1 := ih m
      have h2 := ih (m + 1)
      have hcard := enumSublists_card m xs
      have hrec := partialBinomSum_succ_succ m xs.length
      have hge1 := partialBinomSum_ge_one m xs.length
      have hch := choose_le_partialBinomSum m xs.length
      rw [hcard, hrec]
      nlinarith

/-- Step bound for `enumSublists`: for `1 ≤ xs.length`,
`(enumSublists m xs).steps ≤ (2 * m + 4) * (m + 1) * xs.length ^ m`. -/
theorem enumSublists_steps_le {α : Type*} (m : ℕ) (xs : List α) (hxs : 1 ≤ xs.length) :
    (enumSublists m xs).steps ≤ (2 * m + 4) * (m + 1) * xs.length ^ m := by
  have h1 := enumSublists_steps_le_partialBinomSum m xs
  have h2 := partialBinomSum_le_pow m xs.length hxs
  calc (enumSublists m xs).steps ≤ (2 * m + 4) * partialBinomSum m xs.length := by omega
    _ ≤ (2 * m + 4) * ((m + 1) * xs.length ^ m) := Nat.mul_le_mul_left _ h2
    _ = (2 * m + 4) * (m + 1) * xs.length ^ m := by ring

/-! ### Full step-counted Algorithm 1 on `(Fin n, f : Fin n ↪ X)` -/

section MetricSpaceAlgorithm

variable {X : Type*} [PseudoMetricSpace X]

/-- Evaluate the dispersion cost of a `(c + 1)`-element duplicate-free list `T` directly (summing
all `c` distances from each `p ∈ T` to `T \ {p}` and taking the minimum), counting every lookup,
addition, and comparison. -/
noncomputable def evalInitSubset {n : ℕ} (f : Fin n ↪ X) (T : List (Fin n)) : Timed ℝ :=
  let costs : List (Timed ℝ) :=
    T.map fun p ↦
      let ds := (T.filter (fun q ↦ decide (q ≠ p))).map fun q ↦ dist (f p) (f q)
      let s := timedSum ds
      ⟨s.val, s.steps + T.length⟩
  match costs with
  | [] => ⟨0, 1⟩
  | first :: rest =>
    rest.foldl
      (fun acc item ↦ ⟨min acc.val item.val, acc.steps + item.steps + 1⟩)
      ⟨first.val, first.steps + 1⟩

private lemma evalInitSubset_steps_le {n : ℕ} (f : Fin n ↪ X) (T : List (Fin n)) :
    (evalInitSubset f T).steps ≤ (2 * T.length + 2) * T.length + 1 := by
  have hfold : ∀ (acc : Timed ℝ) (l : List (Timed ℝ)),
      (l.foldl (fun a b ↦ ⟨min a.val b.val, a.steps + b.steps + 1⟩) acc).steps =
        acc.steps + (l.map (fun b ↦ b.steps + 1)).sum := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons b bs ih =>
      simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      omega
  have hitem : ∀ p ∈ T,
      (timedSum ((T.filter (fun q ↦ decide (q ≠ p))).map fun q ↦ dist (f p) (f q))).steps +
          T.length + 1 ≤ 2 * T.length + 2 := by
    intro p _
    rw [timedSum_steps, List.length_map]
    have hfl : (T.filter (fun q ↦ decide (q ≠ p))).length ≤ T.length := List.length_filter_le _ _
    omega
  unfold evalInitSubset
  cases T with
  | nil => simp
  | cons a t =>
    simp only [List.map_cons, hfold, List.map_map, Function.comp_def]
    have hfirst :
        (timedSum (((a :: t).filter (fun q ↦ decide (q ≠ a))).map
            fun q ↦ dist (f a) (f q))).steps + (a :: t).length + 1 ≤
          2 * (a :: t).length + 2 := hitem a (List.mem_cons_self ..)
    have hrest :
        ((t.map fun p ↦
            (timedSum (((a :: t).filter (fun q ↦ decide (q ≠ p))).map
              fun q ↦ dist (f p) (f q))).steps + (a :: t).length + 1)).sum ≤
          t.length * (2 * (a :: t).length + 2) := by
      have hsub_le : ∀ (xs : List (Fin n)),
          (∀ p ∈ xs, p ∈ a :: t) →
          (xs.map fun p ↦
              (timedSum (((a :: t).filter (fun q ↦ decide (q ≠ p))).map
                fun q ↦ dist (f p) (f q))).steps + (a :: t).length + 1).sum ≤
            xs.length * (2 * (a :: t).length + 2) := by
        intro xs
        induction xs with
        | nil => intro _; simp
        | cons b bs ih =>
          intro hxs
          have hb := hitem b (hxs b (List.mem_cons_self ..))
          have hbs := ih fun p hp ↦ hxs p (List.mem_cons_of_mem b hp)
          simp only [List.map_cons, List.sum_cons, List.length_cons] at hb hbs ⊢
          nlinarith
      exact hsub_le t fun p hp ↦ List.mem_cons_of_mem a hp
    have hlen : (a :: t).length = t.length + 1 := rfl
    nlinarith

private lemma evalInitSubset_val {c n : ℕ} (f : Fin n ↪ X) {T : List (Fin n)}
    (hnd : T.Nodup) (hlen : T.length = c + 1) :
    (evalInitSubset f T).val = dispersionCost c (T.toFinset.map f) := by
  have hfold_val : ∀ (acc : Timed ℝ) (l : List (Timed ℝ)),
      (l.foldl (fun a b ↦ ⟨min a.val b.val, a.steps + b.steps + 1⟩) acc).val =
        (l.map Timed.val).foldl min acc.val := by
    intro acc l
    induction l generalizing acc with
    | nil => rfl
    | cons b bs ih => simp [List.foldl_cons, ih]
  have hmin_le : ∀ (a : ℝ) (l : List ℝ),
      l.foldl min a ≤ a ∧ ∀ x ∈ l, l.foldl min a ≤ x := by
    intro a l
    induction l generalizing a with
    | nil => exact ⟨le_rfl, fun _ h ↦ by cases h⟩
    | cons b bs ih =>
      have h := ih (min a b)
      refine ⟨h.1.trans (min_le_left _ _), fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxb
      · exact h.1.trans (min_le_right _ _)
      · exact h.2 x hxb
  have hle_min : ∀ (a r : ℝ) (l : List ℝ), r ≤ a → (∀ x ∈ l, r ≤ x) → r ≤ l.foldl min a := by
    intro a r l ha hl
    induction l generalizing a with
    | nil => exact ha
    | cons b bs ih =>
      exact ih (min a b) (le_min ha (hl b (List.mem_cons_self ..)))
        fun x hx ↦ hl x (List.mem_cons_of_mem b hx)
  have hitem_val : ∀ p ∈ T,
      (timedSum ((T.filter (fun q ↦ decide (q ≠ p))).map fun q ↦ dist (f p) (f q))).val =
        pointDispersionCost c (f p) (T.toFinset.map f) := by
    intro p hpT
    rw [timedSum_val]
    set Tf := T.filter (fun q ↦ decide (q ≠ p))
    have hTf_nodup : Tf.Nodup := hnd.filter _
    have hTf_toFinset : Tf.toFinset = T.toFinset.erase p := by
      ext q
      simp [Tf, List.mem_toFinset, Finset.mem_erase, and_comm]
    have hTf_card : Tf.toFinset.card = c := by
      rw [hTf_toFinset, Finset.card_erase_of_mem (List.mem_toFinset.mpr hpT),
        List.toFinset_card_of_nodup hnd, hlen]
      omega
    have hTf_len : Tf.length = c := by
      rw [← List.toFinset_card_of_nodup hTf_nodup, hTf_card]
    have hmap_nodup : (Tf.map f).Nodup := hTf_nodup.map f.injective
    have hmap_mem : ∀ q, q ∈ Tf.map f ↔ q ∈ T.toFinset.map f ∧ q ≠ f p := by
      intro q
      simp only [Tf, List.mem_map, List.mem_filter, decide_eq_true_eq, Finset.mem_map,
        List.mem_toFinset]
      constructor
      · rintro ⟨u, ⟨huT, hup⟩, rfl⟩
        exact ⟨⟨u, huT, rfl⟩, fun h ↦ hup (f.injective h)⟩
      · rintro ⟨⟨u, huT, rfl⟩, hup⟩
        exact ⟨u, ⟨huT, fun h ↦ hup (congrArg f h)⟩, rfl⟩
    rw [pointDispersionCost_eq_sum_take_sort hmap_nodup hmap_mem (by simp [hTf_len])]
    have hmap_len : ((Tf.map f).map (dist (f p))).length = c := by simp [hTf_len]
    have htake_all :
        (((Tf.map f).map (dist (f p))).mergeSort (· ≤ ·)).take c =
          ((Tf.map f).map (dist (f p))).mergeSort (· ≤ ·) := by
      rw [List.take_of_length_le]
      rw [List.length_mergeSort, hmap_len]
    rw [htake_all, (List.mergeSort_perm _ _).sum_eq, List.map_map]
    rfl
  cases T with
  | nil => simp at hlen
  | cons a t =>
    have hne : ((a :: t).toFinset.map f).Nonempty :=
      ⟨f a, Finset.mem_map.mpr ⟨a, List.mem_toFinset.mpr (List.mem_cons_self ..), rfl⟩⟩
    unfold evalInitSubset
    simp only [List.map_cons, hfold_val, List.map_map, Function.comp_def]
    apply le_antisymm
    · refine le_dispersionCost hne fun x hx ↦ ?_
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx
      have hpT : p ∈ a :: t := List.mem_toFinset.mp hp
      rw [← hitem_val p hpT]
      rcases List.mem_cons.mp hpT with rfl | hpt
      · exact (hmin_le _ _).1
      · exact (hmin_le _ _).2 _ (List.mem_map.mpr ⟨p, hpt, rfl⟩)
    · refine hle_min _ _ _ ?_ ?_
      · rw [hitem_val a (List.mem_cons_self ..)]
        exact dispersionCost_le_pointDispersionCost
          (Finset.mem_map.mpr ⟨a, List.mem_toFinset.mpr (List.mem_cons_self ..), rfl⟩)
      · intro v hv
        obtain ⟨p, hpt, rfl⟩ := List.mem_map.mp hv
        rw [hitem_val p (List.mem_cons_of_mem a hpt)]
        exact dispersionCost_le_pointDispersionCost
          (Finset.mem_map.mpr ⟨p, List.mem_toFinset.mpr (List.mem_cons_of_mem a hpt), rfl⟩)

/-- Step-counted maximization of a timed real-valued objective over a list of candidates. -/
noncomputable def argmaxTimed {α : Type*} (default : α) (score : α → Timed ℝ) :
    List α → Timed (α × ℝ)
  | [] => ⟨(default, 0), 1⟩
  | a :: rest => by
    classical
    exact
      let sa := score a
      rest.foldl
        (fun acc b ↦
          let sb := score b
          if acc.val.2 < sb.val then
            ⟨(b, sb.val), acc.steps + sb.steps + 1⟩
          else
            ⟨acc.val, acc.steps + sb.steps + 1⟩)
        ⟨(a, sa.val), sa.steps + 1⟩

private lemma argmaxTimed_spec {α : Type*} (default : α) (score : α → Timed ℝ)
    {l : List α} (hne : l ≠ []) :
    (argmaxTimed default score l).val.1 ∈ l ∧
      (argmaxTimed default score l).val.2 = (score (argmaxTimed default score l).val.1).val ∧
      ∀ b ∈ l, (score b).val ≤ (argmaxTimed default score l).val.2 := by
  classical
  have hfold : ∀ (acc : Timed (α × ℝ)) (xs : List α),
      (acc.val.1 ∈ l → acc.val.2 = (score acc.val.1).val →
        (∀ b ∈ xs, b ∈ l) →
        let r := xs.foldl
          (fun acc b ↦
            let sb := score b
            if acc.val.2 < sb.val then
              ⟨(b, sb.val), acc.steps + sb.steps + 1⟩
            else
              ⟨acc.val, acc.steps + sb.steps + 1⟩) acc
        r.val.1 ∈ l ∧ r.val.2 = (score r.val.1).val ∧
          acc.val.2 ≤ r.val.2 ∧ ∀ b ∈ xs, (score b).val ≤ r.val.2) := by
    intro acc xs
    induction xs generalizing acc with
    | nil =>
      intro hmem heq _
      exact ⟨hmem, heq, le_rfl, fun _ h ↦ by cases h⟩
    | cons x xs ih =>
      intro hmem heq hsub
      classical
      simp only [List.foldl_cons]
      have hx : x ∈ l := hsub x (List.mem_cons_self ..)
      have hxs : ∀ b ∈ xs, b ∈ l := fun b hb ↦ hsub b (List.mem_cons_of_mem x hb)
      split_ifs with hlt
      · obtain ⟨h1, h2, h3, h4⟩ := ih ⟨(x, (score x).val), acc.steps + (score x).steps + 1⟩
          hx rfl hxs
        refine ⟨h1, h2, (le_of_lt hlt).trans h3, fun b hb ↦ ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact h3
        · exact h4 b hb'
      · obtain ⟨h1, h2, h3, h4⟩ := ih ⟨acc.val, acc.steps + (score x).steps + 1⟩
          hmem heq hxs
        refine ⟨h1, h2, h3, fun b hb ↦ ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact (not_lt.mp hlt).trans h3
        · exact h4 b hb'
  cases l with
  | nil => exact (hne rfl).elim
  | cons a t =>
    have h := hfold ⟨(a, (score a).val), (score a).steps + 1⟩ t
      (List.mem_cons_self ..) rfl (fun b hb ↦ List.mem_cons_of_mem a hb)
    refine ⟨h.1, h.2.1, fun b hb ↦ ?_⟩
    rcases List.mem_cons.mp hb with rfl | hbt
    · exact h.2.2.1
    · exact h.2.2.2 b hbt

private lemma argmaxTimed_steps_le {α : Type*} (default : α) (score : α → Timed ℝ) (B : ℕ)
    {l : List α} (hB : ∀ a ∈ l, (score a).steps ≤ B) :
    (argmaxTimed default score l).steps ≤ l.length * (B + 1) + 1 := by
  classical
  have hfold : ∀ (acc : Timed (α × ℝ)) (xs : List α),
      (∀ a ∈ xs, (score a).steps ≤ B) →
      (xs.foldl
        (fun acc b ↦
          let sb := score b
          if acc.val.2 < sb.val then
            ⟨(b, sb.val), acc.steps + sb.steps + 1⟩
          else
            ⟨acc.val, acc.steps + sb.steps + 1⟩) acc).steps ≤
        acc.steps + xs.length * (B + 1) := by
    intro acc xs
    induction xs generalizing acc with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hxs
      classical
      simp only [List.foldl_cons, List.length_cons]
      have hx := hxs x (List.mem_cons_self ..)
      have hrest : ∀ a ∈ xs, (score a).steps ≤ B := fun a ha ↦ hxs a (List.mem_cons_of_mem x ha)
      split_ifs
      · have h := ih ⟨(x, (score x).val), acc.steps + (score x).steps + 1⟩ hrest
        dsimp only at h
        nlinarith
      · have h := ih ⟨acc.val, acc.steps + (score x).steps + 1⟩ hrest
        dsimp only at h
        nlinarith
  cases l with
  | nil => simp [argmaxTimed]
  | cons a t =>
    simp only [argmaxTimed, List.length_cons]
    have ha := hB a (List.mem_cons_self ..)
    have ht := hfold ⟨(a, (score a).val), (score a).steps + 1⟩ t
      fun b hb ↦ hB b (List.mem_cons_of_mem a hb)
    dsimp only at ht
    nlinarith

/-- Phase 1 of Algorithm 1 (`main.tex`:L120): enumerate all `(c + 1)`-sublists of `Fin n` and
return the one maximizing `dispersionCost c`. -/
noncomputable def timedGreedyInit {n : ℕ} (c : ℕ) (f : Fin n ↪ X) : Timed (List (Fin n) × ℝ) :=
  let subs := enumSublists (c + 1) (List.finRange n)
  let best := argmaxTimed [] (evalInitSubset f) subs.val
  ⟨best.val, subs.steps + best.steps⟩

/-- Initialize the incremental table `tbl : Fin n → List ℝ` storing for each `u : Fin n` its `c`
smallest distances to `S \ {u}`. -/
noncomputable def buildNearestTable {n : ℕ} (c : ℕ) (f : Fin n ↪ X) (S : List (Fin n)) :
    Timed (Fin n → List ℝ) :=
  let buildRow (u : Fin n) : Timed (List ℝ) :=
    S.foldl
      (fun acc q ↦
        if q = u then ⟨acc.val, acc.steps + 1⟩
        else
          let r := insertCapped c (dist (f u) (f q)) acc.val
          ⟨r.val, acc.steps + r.steps + 1⟩)
      ⟨[], 1⟩
  ⟨fun u ↦ (buildRow u).val, ((List.finRange n).map fun u ↦ (buildRow u).steps).sum + 1⟩

private def IsNearestTable {n : ℕ} (c : ℕ) (f : Fin n ↪ X) (S : List (Fin n))
    (tbl : Fin n → List ℝ) : Prop :=
  ∀ u : Fin n,
    tbl u = (((S.filter (fun q ↦ decide (q ≠ u))).map (fun q ↦ dist (f u) (f q))).mergeSort
      (· ≤ ·)).take c

private lemma buildNearestTable_inv {n : ℕ} (c : ℕ) (f : Fin n ↪ X) (S : List (Fin n)) :
    IsNearestTable c f S (buildNearestTable c f S).val := by
  intro u
  have hfold : ∀ (xs : List (Fin n)) (acc : Timed (List ℝ)) (seen : List (Fin n)),
      acc.val = (((seen.filter (fun q ↦ decide (q ≠ u))).map
          (fun q ↦ dist (f u) (f q))).mergeSort (· ≤ ·)).take c →
      (xs.foldl
        (fun acc q ↦
          if q = u then ⟨acc.val, acc.steps + 1⟩
          else
            let r := insertCapped c (dist (f u) (f q)) acc.val
            ⟨r.val, acc.steps + r.steps + 1⟩) acc).val =
        ((((xs.reverse ++ seen).filter (fun q ↦ decide (q ≠ u))).map
            (fun q ↦ dist (f u) (f q))).mergeSort (· ≤ ·)).take c := by
    intro xs
    induction xs with
    | nil =>
      intro acc seen hacc
      simpa using hacc
    | cons q qs ih =>
      intro acc seen hacc
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      split_ifs with hqu
      · refine ih ⟨acc.val, acc.steps + 1⟩ (q :: seen) ?_
        simpa [hqu] using hacc
      · refine ih ⟨(insertCapped c (dist (f u) (f q)) acc.val).val, _⟩ (q :: seen) ?_
        have hstep :
            ((q :: seen).filter (fun r ↦ decide (r ≠ u))).map (fun r ↦ dist (f u) (f r)) =
              dist (f u) (f q) ::
                (seen.filter (fun r ↦ decide (r ≠ u))).map (fun r ↦ dist (f u) (f r)) := by
          simp [hqu]
        rw [hstep, hacc]
        exact insertCapped_val_take_mergeSort c (dist (f u) (f q)) _
  have h0 := hfold S ⟨[], 1⟩ [] (by simp)
  have hperm :
      (((S.reverse ++ []).filter (fun q ↦ decide (q ≠ u))).map
          (fun q ↦ dist (f u) (f q))).Perm
        ((S.filter (fun q ↦ decide (q ≠ u))).map (fun q ↦ dist (f u) (f q))) := by
    rw [List.append_nil]
    exact ((List.reverse_perm S).filter _).map _
  have hsort_eq :
      (((S.reverse ++ []).filter (fun q ↦ decide (q ≠ u))).map
          (fun q ↦ dist (f u) (f q))).mergeSort (· ≤ ·) =
        ((S.filter (fun q ↦ decide (q ≠ u))).map
          (fun q ↦ dist (f u) (f q))).mergeSort (· ≤ ·) :=
    ((List.mergeSort_perm _ _).trans (hperm.trans (List.mergeSort_perm _ _).symm)).eq_of_pairwise'
      (List.pairwise_mergeSort' (· ≤ ·) _) (List.pairwise_mergeSort' (· ≤ ·) _)
  simpa only [buildNearestTable, hsort_eq] using h0

private lemma buildNearestTable_steps_le {n : ℕ} (c : ℕ) (f : Fin n ↪ X) (S : List (Fin n)) :
    (buildNearestTable c f S).steps ≤ n * (S.length * (c + 2) + 1) + 1 := by
  have hrow : ∀ (u : Fin n) (xs : List (Fin n)) (acc : Timed (List ℝ)),
      (xs.foldl
        (fun acc q ↦
          if q = u then ⟨acc.val, acc.steps + 1⟩
          else
            let r := insertCapped c (dist (f u) (f q)) acc.val
            ⟨r.val, acc.steps + r.steps + 1⟩) acc).steps ≤
        acc.steps + xs.length * (c + 2) := by
    intro u xs
    induction xs with
    | nil => intro acc; simp
    | cons q qs ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      split_ifs
      · have h := ih ⟨acc.val, acc.steps + 1⟩; dsimp only at h; nlinarith
      · have h := ih ⟨(insertCapped c (dist (f u) (f q)) acc.val).val,
          acc.steps + (insertCapped c (dist (f u) (f q)) acc.val).steps + 1⟩
        have hins := insertCapped_steps_le c (dist (f u) (f q)) acc.val
        dsimp only at h
        nlinarith
  have hsum : ∀ (l : List (Fin n)),
      (l.map fun u ↦ (S.foldl
        (fun (acc : Timed (List ℝ)) q ↦
          if q = u then ⟨acc.val, acc.steps + 1⟩
          else
            let r := insertCapped c (dist (f u) (f q)) acc.val
            ⟨r.val, acc.steps + r.steps + 1⟩) ⟨[], 1⟩).steps).sum ≤
        l.length * (S.length * (c + 2) + 1) := by
    intro l
    induction l with
    | nil => simp
    | cons u us ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hu := hrow u S ⟨[], 1⟩
      dsimp only at hu
      nlinarith
  have h := hsum (List.finRange n)
  rw [List.length_finRange] at h
  exact Nat.add_le_add_right h 1

/-- Update the incremental `c`-nearest table when adding `pstar` to `S`, taking at most
`n * (c + 2) + 1` steps. -/
noncomputable def updateNearestTable {n : ℕ} (c : ℕ) (f : Fin n ↪ X)
    (tbl : Fin n → List ℝ) (pstar : Fin n) : Timed (Fin n → List ℝ) :=
  let upd (u : Fin n) : Timed (List ℝ) :=
    if u = pstar then ⟨tbl u, 1⟩
    else
      let r := insertCapped c (dist (f u) (f pstar)) (tbl u)
      ⟨r.val, r.steps + 1⟩
  ⟨fun u ↦ (upd u).val, ((List.finRange n).map fun u ↦ (upd u).steps).sum + 1⟩

private lemma updateNearestTable_inv {n : ℕ} (c : ℕ) (f : Fin n ↪ X) {S : List (Fin n)}
    {tbl : Fin n → List ℝ} (htbl : IsNearestTable c f S tbl) (pstar : Fin n) :
    IsNearestTable c f (pstar :: S) (updateNearestTable c f tbl pstar).val := by
  intro u
  simp only [updateNearestTable]
  split_ifs with hup
  · subst hup
    simpa [List.filter_cons] using htbl u
  · have hne : pstar ≠ u := Ne.symm hup
    have hfilt :
        ((pstar :: S).filter (fun q ↦ decide (q ≠ u))).map (fun q ↦ dist (f u) (f q)) =
          dist (f u) (f pstar) ::
            (S.filter (fun q ↦ decide (q ≠ u))).map (fun q ↦ dist (f u) (f q)) := by
      simp [hne]
    rw [hfilt, htbl u]
    exact insertCapped_val_take_mergeSort c (dist (f u) (f pstar)) _

private lemma updateNearestTable_steps_le {n : ℕ} (c : ℕ) (f : Fin n ↪ X)
    (tbl : Fin n → List ℝ) (pstar : Fin n) :
    (updateNearestTable c f tbl pstar).steps ≤ n * (c + 2) + 1 := by
  have hsum : ∀ (l : List (Fin n)),
      (l.map fun u ↦
        (if u = pstar then (⟨tbl u, 1⟩ : Timed (List ℝ))
         else
           let r := insertCapped c (dist (f u) (f pstar)) (tbl u)
           ⟨r.val, r.steps + 1⟩).steps).sum
        ≤ l.length * (c + 2) := by
    intro l
    induction l with
    | nil => simp
    | cons u us ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hu :
          (if u = pstar then (⟨tbl u, 1⟩ : Timed (List ℝ))
           else let r := insertCapped c (dist (f u) (f pstar)) (tbl u)
                ⟨r.val, r.steps + 1⟩).steps ≤ c + 2 := by
        split_ifs
        · dsimp only; omega
        · dsimp only
          have := insertCapped_steps_le c (dist (f u) (f pstar)) (tbl u)
          omega
      nlinarith
  have h := hsum (List.finRange n)
  rw [List.length_finRange] at h
  exact Nat.add_le_add_right h 1

/-- Evaluate `dispersionCost c (insert (f p) S)` incrementally using the stored table `tbl`:
for `c = 1`, evaluates `min curCost (tbl p).headD 0` in `O(1)` steps (using
`dispersionCost_one_insert`); for `c ≥ 2`, updates each `q ∈ S` via `insertCapped` in `O(c |S|)`
steps. -/
noncomputable def evalCandidate {n : ℕ} (c : ℕ) (f : Fin n ↪ X) (S : List (Fin n))
    (tbl : Fin n → List ℝ) (curCost : ℝ) (p : Fin n) : Timed ℝ :=
  if c = 1 then
    ⟨min curCost ((tbl p).headD 0), 2⟩
  else
    let sp := timedSum (tbl p)
    S.foldl
      (fun acc q ↦
        let r := insertCapped c (dist (f q) (f p)) (tbl q)
        let sq := timedSum r.val
        ⟨min acc.val sq.val, acc.steps + r.steps + sq.steps + 1⟩)
      ⟨sp.val, sp.steps + 1⟩

private lemma evalCandidate_steps_one {n : ℕ} (f : Fin n ↪ X) (S : List (Fin n))
    (tbl : Fin n → List ℝ) (curCost : ℝ) (p : Fin n) :
    (evalCandidate 1 f S tbl curCost p).steps = 2 := by
  simp [evalCandidate]

private lemma evalCandidate_steps_ge_two {n : ℕ} {c : ℕ} (hc : 2 ≤ c) (f : Fin n ↪ X)
    {S : List (Fin n)} {tbl : Fin n → List ℝ} (htbl : IsNearestTable c f S tbl)
    (curCost : ℝ) (p : Fin n) :
    (evalCandidate c f S tbl curCost p).steps ≤ S.length * (2 * c + 3) + c + 2 := by
  have hcne : c ≠ 1 := by omega
  have hfold : ∀ (xs : List (Fin n)) (acc : Timed ℝ),
      (xs.foldl
        (fun acc q ↦
          let r := insertCapped c (dist (f q) (f p)) (tbl q)
          let sq := timedSum r.val
          ⟨min acc.val sq.val, acc.steps + r.steps + sq.steps + 1⟩) acc).steps ≤
        acc.steps + xs.length * (2 * c + 3) := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons q qs ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      set r := insertCapped c (dist (f q) (f p)) (tbl q)
      set sq := timedSum r.val
      have hr_steps : r.steps ≤ c + 1 := insertCapped_steps_le c _ _
      have hr_len : r.val.length ≤ c := by
        rw [insertCapped_val]
        exact List.length_take_le _ _
      have hsq_steps : sq.steps ≤ c + 1 := by
        rw [timedSum_steps]; omega
      have h := ih ⟨min acc.val sq.val, acc.steps + r.steps + sq.steps + 1⟩
      dsimp only at h
      nlinarith
  unfold evalCandidate
  rw [ite_eq_right hcne]
  have hsp_len : (tbl p).length ≤ c := by
    rw [htbl p]; exact List.length_take_le _ _
  have hsp_steps : (timedSum (tbl p)).steps ≤ c + 1 := by
    rw [timedSum_steps]; omega
  have h := hfold S ⟨(timedSum (tbl p)).val, (timedSum (tbl p)).steps + 1⟩
  dsimp only at h
  nlinarith

private lemma table_sum_eq_pointCost {n : ℕ} {c : ℕ} (f : Fin n ↪ X) {S : List (Fin n)}
    {tbl : Fin n → List ℝ} (htbl : IsNearestTable c f S tbl)
    (hnd : S.Nodup) (hcard : c + 1 ≤ S.length) (u : Fin n) :
    (tbl u).sum = pointDispersionCost c (f u) (S.toFinset.map f) := by
  rw [htbl u]
  set Sf := S.filter (fun q ↦ decide (q ≠ u))
  have hSf_nodup : Sf.Nodup := hnd.filter _
  have hmap_nodup : (Sf.map f).Nodup := hSf_nodup.map f.injective
  have hmap_mem : ∀ q, q ∈ Sf.map f ↔ q ∈ S.toFinset.map f ∧ q ≠ f u := by
    intro q
    simp only [Sf, List.mem_map, List.mem_filter, decide_eq_true_eq, Finset.mem_map,
      List.mem_toFinset]
    constructor
    · rintro ⟨v, ⟨hvS, hvu⟩, rfl⟩
      exact ⟨⟨v, hvS, rfl⟩, fun h ↦ hvu (f.injective h)⟩
    · rintro ⟨⟨v, hvS, rfl⟩, hvu⟩
      exact ⟨v, ⟨hvS, fun h ↦ hvu (congrArg f h)⟩, rfl⟩
  have hSf_len : c ≤ (Sf.map f).length := by
    rw [List.length_map]
    have htoF : Sf.toFinset = S.toFinset.erase u := by
      ext v; simp [Sf, List.mem_toFinset, Finset.mem_erase, and_comm]
    rw [← List.toFinset_card_of_nodup hSf_nodup, htoF]
    by_cases hu : u ∈ S.toFinset
    · rw [Finset.card_erase_of_mem hu, List.toFinset_card_of_nodup hnd]; omega
    · rw [Finset.erase_eq_of_notMem hu, List.toFinset_card_of_nodup hnd]; omega
  rw [pointDispersionCost_eq_sum_take_sort hmap_nodup hmap_mem hSf_len, List.map_map]
  rfl

private lemma evalCandidate_val {n : ℕ} {c : ℕ} [DecidableEq X] (f : Fin n ↪ X) {S : List (Fin n)}
    {tbl : Fin n → List ℝ} {curCost : ℝ} (htbl : IsNearestTable c f S tbl)
    (hnd : S.Nodup) (hcard : c + 1 ≤ S.length)
    (hcur : curCost = dispersionCost c (S.toFinset.map f)) {p : Fin n} (hpS : p ∉ S) :
    (evalCandidate c f S tbl curCost p).val =
      dispersionCost c (insert (f p) (S.toFinset.map f)) := by
  classical
  have hnd_cons : (p :: S).Nodup := List.nodup_cons.mpr ⟨hpS, hnd⟩
  have hfin_eq : (p :: S).toFinset.map f = insert (f p) (S.toFinset.map f) := by
    ext x
    simp [List.toFinset_cons]
  have hfp_notMem : f p ∉ S.toFinset.map f := by
    intro h
    obtain ⟨q, hq, hqp⟩ := Finset.mem_map.mp h
    exact hpS (f.injective hqp ▸ List.mem_toFinset.mp hq)
  unfold evalCandidate
  split_ifs with hc1
  · subst hc1
    have hcardS : 2 ≤ (S.toFinset.map f).card := by
      rw [Finset.card_map, List.toFinset_card_of_nodup hnd]; exact hcard
    rw [hcur, dispersionCost_one_insert hcardS hfp_notMem]
    have htbl_cons := updateNearestTable_inv 1 f htbl p
    have hp_sum := table_sum_eq_pointCost f htbl_cons hnd_cons (by simp; omega) p
    rw [hfin_eq] at hp_sum
    have hupd_p : (updateNearestTable 1 f tbl p).val p = tbl p := by
      simp [updateNearestTable]
    rw [hupd_p] at hp_sum
    have hlen_p : (tbl p).length = 1 := by
      rw [htbl p, List.length_take, List.length_mergeSort, List.length_map]
      have hfilt : S.filter (fun q ↦ decide (q ≠ p)) = S :=
        List.filter_eq_self.mpr fun q hq ↦ decide_eq_true (fun h ↦ hpS (h ▸ hq))
      rw [hfilt]
      omega
    obtain ⟨d0, hd0⟩ := List.length_eq_one_iff.mp hlen_p
    rw [hd0] at hp_sum ⊢
    simp only [List.headD_cons]
    exact congrArg (min _) (by simpa using hp_sum)
  · have hfold_val : ∀ (acc : Timed ℝ) (xs : List (Fin n)),
        (xs.foldl
          (fun acc q ↦
            let r := insertCapped c (dist (f q) (f p)) (tbl q)
            let sq := timedSum r.val
            ⟨min acc.val sq.val, acc.steps + r.steps + sq.steps + 1⟩) acc).val =
          (xs.map fun q ↦
            (timedSum (insertCapped c (dist (f q) (f p)) (tbl q)).val).val).foldl min acc.val := by
      intro acc xs
      induction xs generalizing acc with
      | nil => rfl
      | cons q qs ih => simp [List.foldl_cons, ih]
    rw [hfold_val]
    have htbl_cons := updateNearestTable_inv c f htbl p
    have hsp_val : (timedSum (tbl p)).val =
        pointDispersionCost c (f p) (insert (f p) (S.toFinset.map f)) := by
      rw [timedSum_val]
      have hupd_p : (updateNearestTable c f tbl p).val p = tbl p := by
        simp [updateNearestTable]
      have hp_sum := table_sum_eq_pointCost f htbl_cons hnd_cons (by simp; omega) p
      rwa [hupd_p, hfin_eq] at hp_sum
    have hq_val : ∀ q ∈ S,
        (timedSum (insertCapped c (dist (f q) (f p)) (tbl q)).val).val =
          pointDispersionCost c (f q) (insert (f p) (S.toFinset.map f)) := by
      intro q hqS
      rw [timedSum_val]
      have hqp : q ≠ p := fun h ↦ hpS (h ▸ hqS)
      have hupd_q :
          (updateNearestTable c f tbl p).val q =
            (insertCapped c (dist (f q) (f p)) (tbl q)).val := by
        simp [updateNearestTable, hqp]
      have hq_sum := table_sum_eq_pointCost f htbl_cons hnd_cons (by simp; omega) q
      rwa [hupd_q, hfin_eq] at hq_sum
    have hmin_le : ∀ (a : ℝ) (l : List ℝ),
        l.foldl min a ≤ a ∧ ∀ x ∈ l, l.foldl min a ≤ x := by
      intro a l
      induction l generalizing a with
      | nil => exact ⟨le_rfl, fun _ h ↦ by cases h⟩
      | cons b bs ih =>
        have h := ih (min a b)
        refine ⟨h.1.trans (min_le_left _ _), fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxb
        · exact h.1.trans (min_le_right _ _)
        · exact h.2 x hxb
    have hle_min : ∀ (a r : ℝ) (l : List ℝ), r ≤ a → (∀ x ∈ l, r ≤ x) → r ≤ l.foldl min a := by
      intro a r l ha hl
      induction l generalizing a with
      | nil => exact ha
      | cons b bs ih =>
        exact ih (min a b) (le_min ha (hl b (List.mem_cons_self ..)))
          fun x hx ↦ hl x (List.mem_cons_of_mem b hx)
    apply le_antisymm
    · refine le_dispersionCost (Finset.insert_nonempty _ _) fun x hx ↦ ?_
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · rw [← hsp_val]; exact (hmin_le _ _).1
      · obtain ⟨q, hqS, rfl⟩ := Finset.mem_map.mp hxS
        have hqL : q ∈ S := List.mem_toFinset.mp hqS
        rw [← hq_val q hqL]
        exact (hmin_le _ _).2 _ (List.mem_map.mpr ⟨q, hqL, rfl⟩)
    · refine hle_min _ _ _ ?_ ?_
      · rw [hsp_val]
        exact dispersionCost_le_pointDispersionCost (Finset.mem_insert_self _ _)
      · intro v hv
        obtain ⟨q, hqS, rfl⟩ := List.mem_map.mp hv
        rw [hq_val q hqS]
        exact dispersionCost_le_pointDispersionCost
          (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨q, List.mem_toFinset.mpr hqS, rfl⟩))

/-- State of the incremental greedy loop (Lines 2–4 of Algorithm 1). -/
private structure GreedyState (n : ℕ) where
  selected : List (Fin n)
  table : Fin n → List ℝ
  cost : ℝ

/-- One step of the greedy loop (Lines 3–4 of Algorithm 1, `main.tex`:L122–L123). -/
private noncomputable def timedGreedyStep {n : ℕ} (c : ℕ) (f : Fin n ↪ X)
    (st : GreedyState n) : Timed (GreedyState n) :=
  let cands := (List.finRange n).filter (fun p ↦ decide (p ∉ st.selected))
  match cands with
  | [] => ⟨st, 1⟩
  | p0 :: _ =>
    let best := argmaxTimed p0 (evalCandidate c f st.selected st.table st.cost) cands
    let upd := updateNearestTable c f st.table best.val.1
    ⟨⟨best.val.1 :: st.selected, upd.val, best.val.2⟩,
      n + best.steps + upd.steps + 1⟩

/-- Full step-counted execution of Algorithm 1 (`GreedyDispersionAlgorithm`, `main.tex`:L113–L127)
on `n` points `f : Fin n ↪ X` selecting `k` points. Returns the selected `List (Fin n)` paired
with its total primitive step count. -/
noncomputable def timedGreedy {n : ℕ} (c k : ℕ) (f : Fin n ↪ X) : Timed (List (Fin n)) :=
  let init := timedGreedyInit c f
  let tbl0 := buildNearestTable c f init.val.1
  let st0 : GreedyState n := ⟨init.val.1, tbl0.val, init.val.2⟩
  let loop : Timed (GreedyState n) := (List.range (k - (c + 1))).foldl
    (fun (acc : Timed (GreedyState n)) _ ↦
      let nxt := timedGreedyStep c f acc.val
      ⟨nxt.val, acc.steps + nxt.steps⟩)
    ⟨st0, init.steps + tbl0.steps⟩
  ⟨loop.val.selected, loop.steps⟩

/-- The sequence of iterates `(S_{c+1}, S_{c+2}, …, S_k)` traced by `timedGreedy`. -/
noncomputable def timedGreedyIter {n : ℕ} (c : ℕ) (f : Fin n ↪ X) (j : ℕ) : Finset X :=
  ((timedGreedy c j f).val.toFinset).map f

/-- Characterization of `timedGreedyIter` as the image of `(timedGreedy c j f).val`. -/
theorem timedGreedyIter_eq {n : ℕ} (c : ℕ) (f : Fin n ↪ X) (j : ℕ) :
    timedGreedyIter c f j = ((timedGreedy c j f).val.toFinset).map f := by
  rfl

/-- Correctness of Phase 1: `timedGreedyInit c f` returns a duplicate-free `(c + 1)`-element list
whose image under `f` is an optimal `(c + 1)`-dispersion subset of `Finset.univ.map f`. -/
private theorem timedGreedyInit_spec {n : ℕ} {c : ℕ} (f : Fin n ↪ X) (hcn : c + 1 ≤ n) :
    (timedGreedyInit c f).val.1.Nodup ∧
      (timedGreedyInit c f).val.1.length = c + 1 ∧
      (timedGreedyInit c f).val.2 =
        dispersionCost c ((timedGreedyInit c f).val.1.toFinset.map f) ∧
      IsOptimalDispersion c (c + 1) (Finset.univ.map f)
        ((timedGreedyInit c f).val.1.toFinset.map f) := by
  have hsubs_ne : (enumSublists (c + 1) (List.finRange n)).val ≠ [] := by
    intro h
    have hcard := enumSublists_card (c + 1) (List.finRange n)
    rw [h, List.length_nil, List.length_finRange] at hcard
    have hpos := Nat.choose_pos hcn
    omega
  have hmax := argmaxTimed_spec [] (evalInitSubset f) hsubs_ne
  set Tstar := (timedGreedyInit c f).val.1
  have hTstar_mem : Tstar ∈ (enumSublists (c + 1) (List.finRange n)).val := hmax.1
  have hTstar_sub : List.Sublist Tstar (List.finRange n) :=
    enumSublists_sublist (c + 1) (List.finRange n) Tstar hTstar_mem
  have hTstar_nd : Tstar.Nodup := (List.nodup_finRange n).sublist hTstar_sub
  have hTstar_len : Tstar.length = c + 1 :=
    enumSublists_length_elem (c + 1) (List.finRange n) Tstar hTstar_mem
  have hTstar_cost :
      (timedGreedyInit c f).val.2 = dispersionCost c (Tstar.toFinset.map f) := by
    have h1 : (timedGreedyInit c f).val.2 = (evalInitSubset f Tstar).val := hmax.2.1
    rw [h1, evalInitSubset_val f hTstar_nd hTstar_len]
  refine ⟨hTstar_nd, hTstar_len, hTstar_cost, ?_⟩
  refine ⟨Finset.map_subset_map.mpr (Finset.subset_univ _), ?_, ?_⟩
  · rw [Finset.card_map, List.toFinset_card_of_nodup hTstar_nd, hTstar_len]
  · intro S hSP hScard
    classical
    -- Pull `S` back to a sublist `T` of `List.finRange n` of length `c + 1`.
    let T := (List.finRange n).filter (fun i ↦ decide (f i ∈ S))
    have hT_sub : List.Sublist T (List.finRange n) := List.filter_sublist
    have hT_nd : T.Nodup := (List.nodup_finRange n).sublist hT_sub
    have hT_map : T.toFinset.map f = S := by
      ext x
      simp only [T, Finset.mem_map, List.mem_toFinset, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hxS
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (hSP hxS)
        exact ⟨i, hxS, rfl⟩
    have hT_len : T.length = c + 1 := by
      rw [← List.toFinset_card_of_nodup hT_nd, ← Finset.card_map f, hT_map, hScard]
    have hT_mem : T ∈ (enumSublists (c + 1) (List.finRange n)).val :=
      mem_enumSublists_of_sublist hT_sub hT_len
    have hle := hmax.2.2 T hT_mem
    rw [evalInitSubset_val f hT_nd hT_len, hT_map] at hle
    exact hle.trans_eq hTstar_cost

/-- Loop invariant for `timedGreedy`: after `m` iterations (`m ≤ n - (c + 1)`), the state satisfies
all data-structure invariants and bounds the step count per iteration. -/
private theorem timedGreedy_loop_spec {n : ℕ} {c : ℕ} (hc : 1 ≤ c) (f : Fin n ↪ X)
    (hcn : c + 1 ≤ n) (m : ℕ) (hm : c + 1 + m ≤ n) :
    let init := timedGreedyInit c f
    let tbl0 := buildNearestTable c f init.val.1
    let st0 : GreedyState n := ⟨init.val.1, tbl0.val, init.val.2⟩
    let loop : Timed (GreedyState n) := (List.range m).foldl
      (fun (acc : Timed (GreedyState n)) _ ↦
        let nxt := timedGreedyStep c f acc.val
        ⟨nxt.val, acc.steps + nxt.steps⟩)
      ⟨st0, init.steps + tbl0.steps⟩
    loop.val.selected.Nodup ∧
      loop.val.selected.length = c + 1 + m ∧
      IsNearestTable c f loop.val.selected loop.val.table ∧
      loop.val.cost = dispersionCost c (loop.val.selected.toFinset.map f) ∧
      (c = 1 → loop.steps ≤ init.steps + tbl0.steps + m * (7 * n + 5)) ∧
      (2 ≤ c → loop.steps ≤ init.steps + tbl0.steps +
        m * (n * (n * (2 * c + 3) + c + 3) + n * (c + 3) + 3)) := by
  classical
  induction m with
  | zero =>
    have hinit := timedGreedyInit_spec f hcn
    refine ⟨hinit.1, hinit.2.1, buildNearestTable_inv c f _, hinit.2.2.1,
      fun _ ↦ by simp, fun _ ↦ by simp⟩
  | succ m ih =>
    obtain ⟨hnd, hlen, htbl, hcost, hsteps1, hsteps2⟩ := ih (by omega)
    intro init tbl0 st0 loop
    have hfold_succ :
        loop =
          let prev : Timed (GreedyState n) := (List.range m).foldl
            (fun (acc : Timed (GreedyState n)) _ ↦
              let nxt := timedGreedyStep c f acc.val
              ⟨nxt.val, acc.steps + nxt.steps⟩)
            ⟨st0, init.steps + tbl0.steps⟩
          let nxt := timedGreedyStep c f prev.val
          ⟨nxt.val, prev.steps + nxt.steps⟩ := by
      simp only [loop, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev : Timed (GreedyState n) := (List.range m).foldl
      (fun (acc : Timed (GreedyState n)) _ ↦
        let nxt := timedGreedyStep c f acc.val
        ⟨nxt.val, acc.steps + nxt.steps⟩)
      ⟨st0, init.steps + tbl0.steps⟩
    set cands := (List.finRange n).filter (fun p ↦ decide (p ∉ prev.val.selected))
    have hcands_ne : cands ≠ [] := by
      intro hemp
      have hsub : Finset.univ ⊆ prev.val.selected.toFinset := by
        intro i _
        by_contra hi
        have hmem : i ∈ cands := List.mem_filter.mpr
          ⟨List.mem_finRange i, decide_eq_true (fun h ↦ hi (List.mem_toFinset.mpr h))⟩
        rw [hemp] at hmem
        cases hmem
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin, List.toFinset_card_of_nodup hnd, hlen] at hle
      omega
    cases hcands_eq : cands with
    | nil => exact (hcands_ne hcands_eq).elim
    | cons p0 ps =>
      have hmax := argmaxTimed_spec p0
        (evalCandidate c f prev.val.selected prev.val.table prev.val.cost)
        (hcands_eq ▸ hcands_ne)
      set best := argmaxTimed p0
        (evalCandidate c f prev.val.selected prev.val.table prev.val.cost) (p0 :: ps)
      have hbest_mem : best.val.1 ∈ cands := hcands_eq ▸ hmax.1
      have hbest_notMem : best.val.1 ∉ prev.val.selected :=
        of_decide_eq_true (List.mem_filter.mp hbest_mem).2
      have hstep_val :
          (timedGreedyStep c f prev.val).val =
            ⟨best.val.1 :: prev.val.selected,
              (updateNearestTable c f prev.val.table best.val.1).val,
              best.val.2⟩ := by
        unfold timedGreedyStep
        dsimp only
        rw [show (List.finRange n).filter (fun p ↦ decide (p ∉ prev.val.selected)) = p0 :: ps
          from hcands_eq]
      have hstep_steps :
          (timedGreedyStep c f prev.val).steps =
            n + best.steps + (updateNearestTable c f prev.val.table best.val.1).steps + 1 := by
        unfold timedGreedyStep
        dsimp only
        rw [show (List.finRange n).filter (fun p ↦ decide (p ∉ prev.val.selected)) = p0 :: ps
          from hcands_eq]
      have hloop_val : loop.val = (timedGreedyStep c f prev.val).val := by rw [hfold_succ]
      have hloop_steps : loop.steps = prev.steps + (timedGreedyStep c f prev.val).steps := by
        rw [hfold_succ]
      have hcands_len : (p0 :: ps).length ≤ n := by
        rw [← hcands_eq]
        exact (List.length_filter_le _ _).trans (by rw [List.length_finRange])
      have hupd_steps := updateNearestTable_steps_le c f prev.val.table best.val.1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hloop_val, hstep_val]
        exact List.nodup_cons.mpr ⟨hbest_notMem, hnd⟩
      · rw [hloop_val, hstep_val]
        simp only [List.length_cons, hlen]
        omega
      · rw [hloop_val, hstep_val]
        exact updateNearestTable_inv c f htbl best.val.1
      · rw [hloop_val, hstep_val]
        have hfin : (best.val.1 :: prev.val.selected).toFinset.map f =
            insert (f best.val.1) (prev.val.selected.toFinset.map f) := by
          ext x; simp [List.toFinset_cons]
        rw [hfin, hmax.2.1]
        exact evalCandidate_val f htbl hnd (by omega) hcost hbest_notMem
      · intro hc1
        subst hc1
        have hprev := hsteps1 rfl
        have hbest_steps : best.steps ≤ (p0 :: ps).length * (2 + 1) + 1 :=
          argmaxTimed_steps_le p0 _ 2 fun q _ ↦ by rw [evalCandidate_steps_one]
        rw [hloop_steps, hstep_steps]
        nlinarith
      · intro hc2
        have hprev := hsteps2 hc2
        have hB : ∀ q ∈ p0 :: ps,
            (evalCandidate c f prev.val.selected prev.val.table prev.val.cost q).steps ≤
              n * (2 * c + 3) + c + 2 := fun q _ ↦
          (evalCandidate_steps_ge_two hc2 f htbl prev.val.cost q).trans
            (by
              have hlen_le : prev.val.selected.length ≤ n := by omega
              nlinarith)
        have hbest_steps :
            best.steps ≤ n * (n * (2 * c + 3) + c + 3) + 1 :=
          (argmaxTimed_steps_le p0 _ (n * (2 * c + 3) + c + 2) hB).trans
            (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcands_len) 1)
        rw [hloop_steps, hstep_steps]
        nlinarith

/-- **Correctness of `timedGreedy`**: for any `1 ≤ c` and `c + 1 ≤ k ≤ n`, the iterates
`timedGreedyIter c f` satisfy the Algorithm 1 specification `IsGreedyDispersionSeq` on
`P = Finset.univ.map f` (and therefore achieve the $2c$-factor approximation ratio of Theorem 3.5).
-/
theorem timedGreedy_isGreedyDispersionSeq {n : ℕ} {c k : ℕ} (hc : 1 ≤ c) (f : Fin n ↪ X)
    (hck : c + 1 ≤ k) (hkn : k ≤ n) :
    IsGreedyDispersionSeq c k (Finset.univ.map f) (timedGreedyIter c f) := by
  classical
  have hcn : c + 1 ≤ n := hck.trans hkn
  have hinit := timedGreedyInit_spec f hcn
  rw [isGreedyDispersionSeq_iff]
  constructor
  · have h0 : timedGreedyIter c f (c + 1) = (timedGreedyInit c f).val.1.toFinset.map f := by
      simp [timedGreedyIter, timedGreedy]
    rw [h0]
    exact hinit.2.2.2
  · intro j hlo hlt
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hlo
    have hloop := timedGreedy_loop_spec hc f hcn m (by omega)
    set init := timedGreedyInit c f
    set tbl0 := buildNearestTable c f init.val.1
    set st0 : GreedyState n := ⟨init.val.1, tbl0.val, init.val.2⟩
    set prev : Timed (GreedyState n) := (List.range m).foldl
      (fun (acc : Timed (GreedyState n)) _ ↦
        let nxt := timedGreedyStep c f acc.val
        ⟨nxt.val, acc.steps + nxt.steps⟩)
      ⟨st0, init.steps + tbl0.steps⟩
    have hcur_eq : timedGreedyIter c f (c + 1 + m) = prev.val.selected.toFinset.map f := by
      simp only [timedGreedyIter, timedGreedy, Nat.add_sub_cancel_left]
      rfl
    have hnxt_eq :
        timedGreedyIter c f (c + 1 + m + 1) =
          ((timedGreedyStep c f prev.val).val.selected).toFinset.map f := by
      have hsub : c + 1 + m + 1 - (c + 1) = m + 1 := by omega
      simp only [timedGreedyIter, timedGreedy, hsub, List.range_succ, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      rfl
    set cands := (List.finRange n).filter (fun p ↦ decide (p ∉ prev.val.selected))
    have hcands_ne : cands ≠ [] := by
      intro hemp
      have hsub : Finset.univ ⊆ prev.val.selected.toFinset := by
        intro i _
        by_contra hi
        have hmem : i ∈ cands := List.mem_filter.mpr
          ⟨List.mem_finRange i, decide_eq_true (fun h ↦ hi (List.mem_toFinset.mpr h))⟩
        rw [hemp] at hmem
        cases hmem
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin, List.toFinset_card_of_nodup hloop.1, hloop.2.1] at hle
      omega
    cases hcands_eq : cands with
    | nil => exact (hcands_ne hcands_eq).elim
    | cons p0 ps =>
      have hmax := argmaxTimed_spec p0
        (evalCandidate c f prev.val.selected prev.val.table prev.val.cost)
        (hcands_eq ▸ hcands_ne)
      set best := argmaxTimed p0
        (evalCandidate c f prev.val.selected prev.val.table prev.val.cost) (p0 :: ps)
      have hbest_mem : best.val.1 ∈ cands := hcands_eq ▸ hmax.1
      have hbest_notMem : best.val.1 ∉ prev.val.selected :=
        of_decide_eq_true (List.mem_filter.mp hbest_mem).2
      have hstep_sel :
          (timedGreedyStep c f prev.val).val.selected = best.val.1 :: prev.val.selected := by
        unfold timedGreedyStep
        dsimp only
        rw [show (List.finRange n).filter (fun p ↦ decide (p ∉ prev.val.selected)) = p0 :: ps
          from hcands_eq]
      have hfp_sdiff : f best.val.1 ∈ Finset.univ.map f \ timedGreedyIter c f (c + 1 + m) := by
        rw [hcur_eq, Finset.mem_sdiff]
        refine ⟨Finset.mem_map.mpr ⟨best.val.1, Finset.mem_univ _, rfl⟩, fun h ↦ ?_⟩
        obtain ⟨q, hq, hqp⟩ := Finset.mem_map.mp h
        exact hbest_notMem (f.injective hqp ▸ List.mem_toFinset.mp hq)
      have hinsert_eq :
          timedGreedyIter c f (c + 1 + m + 1) =
            insert (f best.val.1) (timedGreedyIter c f (c + 1 + m)) := by
        rw [hnxt_eq, hstep_sel, hcur_eq]
        ext x
        simp [List.toFinset_cons]
      refine ⟨f best.val.1, hfp_sdiff, hinsert_eq, fun q hq ↦ ?_⟩
      rw [hcur_eq, Finset.mem_sdiff] at hq
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hq.1
      have hi_notMem : i ∉ prev.val.selected := fun hi ↦
        hq.2 (Finset.mem_map.mpr ⟨i, List.mem_toFinset.mpr hi, rfl⟩)
      have hi_cand : i ∈ p0 :: ps := by
        rw [← hcands_eq]
        exact List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi_notMem⟩
      have hle := hmax.2.2 i hi_cand
      rw [hmax.2.1] at hle
      rw [evalCandidate_val f hloop.2.2.1 hloop.1 (by omega) hloop.2.2.2.1 hi_notMem,
        evalCandidate_val f hloop.2.2.1 hloop.1 (by omega) hloop.2.2.2.1 hbest_notMem] at hle
      rwa [hinsert_eq, hcur_eq]

end MetricSpaceAlgorithm

/-- **Lemma 3.4 (`\label{prev_lemma}`, `main.tex`:L160–L166)**: for every fixed $c \ge 1$, the
running time (total primitive operation count) of Algorithm 1 (`timedGreedy`) is $O(n^{c+1})$:
specifically, there exists an explicit constant `C` depending only on `c` such that for every
metric space `X`, every `n` and `k` with `c + 1 ≤ k ≤ n`, and every embedding `f : Fin n ↪ X`,
`(timedGreedy c k f).steps ≤ C * n ^ (c + 1)`. -/
theorem timedGreedy_steps_le (c : ℕ) (hc : 1 ≤ c) :
    ∃ C : ℕ, 0 < C ∧
      ∀ {X : Type*} [MetricSpace X] {n k : ℕ} (f : Fin n ↪ X), c + 1 ≤ k → k ≤ n →
        (timedGreedy c k f).steps ≤ C * n ^ (c + 1) := by
  refine ⟨10 * (c + 3) ^ 2, by positivity, ?_⟩
  intro X _ n k f hck hkn
  have hcn : c + 1 ≤ n := hck.trans hkn
  have hn1 : 1 ≤ n := by omega
  have hloop := timedGreedy_loop_spec hc f hcn (k - (c + 1)) (by omega)
  have hinit_spec := timedGreedyInit_spec f hcn
  -- Step 1: Bound `timedGreedyInit c f` steps by `O(n^(c+1))`.
  set subs := enumSublists (c + 1) (List.finRange n)
  have hsubs_steps : subs.steps ≤ (2 * c + 6) * (c + 2) * n ^ (c + 1) := by
    have h := enumSublists_steps_le (c + 1) (List.finRange n) (by rw [List.length_finRange]; omega)
    rw [List.length_finRange] at h
    exact h.trans_eq (by ring)
  have hsubs_len : subs.val.length ≤ n ^ (c + 1) := by
    rw [enumSublists_card, List.length_finRange]
    exact choose_le_pow_self (c + 1) n
  have hbest_steps :
      (argmaxTimed [] (evalInitSubset f) subs.val).steps ≤
        n ^ (c + 1) * ((2 * (c + 1) + 2) * (c + 1) + 2) + 1 := by
    have hB : ∀ T ∈ subs.val, (evalInitSubset f T).steps ≤ (2 * (c + 1) + 2) * (c + 1) + 1 := by
      intro T hT
      have hlen := enumSublists_length_elem (c + 1) (List.finRange n) T hT
      simpa only [hlen] using evalInitSubset_steps_le f T
    have h := argmaxTimed_steps_le [] (evalInitSubset f) ((2 * (c + 1) + 2) * (c + 1) + 1) hB
    exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hsubs_len) 1)
  have hinit_steps :
      (timedGreedyInit c f).steps ≤
        (2 * c + 6) * (c + 2) * n ^ (c + 1) +
          n ^ (c + 1) * ((2 * (c + 1) + 2) * (c + 1) + 2) + 1 := by
    change subs.steps + (argmaxTimed [] (evalInitSubset f) subs.val).steps ≤ _
    omega
  -- Step 2: Bound `buildNearestTable` steps by `O(c^2 * n) ≤ O(c^2 * n^(c+1))`.
  have htbl_steps :
      (buildNearestTable c f (timedGreedyInit c f).val.1).steps ≤
        n * ((c + 1) * (c + 2) + 1) + 1 := by
    have h := buildNearestTable_steps_le c f (timedGreedyInit c f).val.1
    rwa [hinit_spec.2.1] at h
  have hn_le_pow : n ≤ n ^ (c + 1) := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ (c + 1) := Nat.pow_le_pow_right hn1 (by omega)
  have h1_le_pow : 1 ≤ n ^ (c + 1) := Nat.one_le_pow _ _ hn1
  have hm_le : k - (c + 1) ≤ n := by omega
  -- Step 3: Combine Phase 1, table init, and Phase 2 for `c = 1` vs `c ≥ 2`.
  rcases Nat.eq_or_lt_of_le hc with rfl | hc2
  · have hloop1 := hloop.2.2.2.2.1 rfl
    change _ ≤ _ at hloop1
    have hgoal : (timedGreedy 1 k f).steps ≤ 10 * (1 + 3) ^ 2 * n ^ (1 + 1) := by
      have hpow2 : n ^ (1 + 1) = n * n := by ring
      have h1 : (timedGreedy 1 k f).steps ≤
          (timedGreedyInit 1 f).steps +
            (buildNearestTable 1 f (timedGreedyInit 1 f).val.1).steps +
            (k - (1 + 1)) * (7 * n + 5) := hloop1
      nlinarith
    exact hgoal
  · have hloop2 := hloop.2.2.2.2.2 hc2
    have h3_le : 3 ≤ c + 1 := by omega
    have hpow3 : n * n * n ≤ n ^ (c + 1) := by
      calc n * n * n = n ^ 3 := by ring
        _ ≤ n ^ (c + 1) := Nat.pow_le_pow_right hn1 h3_le
    have hpow2 : n * n ≤ n ^ (c + 1) := by
      calc n * n = n ^ 2 := by ring
        _ ≤ n ^ (c + 1) := Nat.pow_le_pow_right hn1 (by omega)
    have hstep_loop :
        (k - (c + 1)) * (n * (n * (2 * c + 3) + c + 3) + n * (c + 3) + 3) ≤
          (4 * c + 12) * n ^ (c + 1) := by
      calc (k - (c + 1)) * (n * (n * (2 * c + 3) + c + 3) + n * (c + 3) + 3)
          ≤ n * (n * (n * (2 * c + 3) + c + 3) + n * (c + 3) + 3) :=
            Nat.mul_le_mul_right _ hm_le
        _ = (2 * c + 3) * (n * n * n) + (2 * c + 6) * (n * n) + 3 * n := by ring
        _ ≤ (2 * c + 3) * n ^ (c + 1) + (2 * c + 6) * n ^ (c + 1) + 3 * n ^ (c + 1) := by
            have a1 := Nat.mul_le_mul_left (2 * c + 3) hpow3
            have a2 := Nat.mul_le_mul_left (2 * c + 6) hpow2
            have a3 := Nat.mul_le_mul_left 3 hn_le_pow
            omega
        _ = (4 * c + 12) * n ^ (c + 1) := by ring
    have htbl_pow :
        (buildNearestTable c f (timedGreedyInit c f).val.1).steps ≤
          ((c + 1) * (c + 2) + 2) * n ^ (c + 1) := by
      calc (buildNearestTable c f (timedGreedyInit c f).val.1).steps
          ≤ n * ((c + 1) * (c + 2) + 1) + 1 := htbl_steps
        _ ≤ n ^ (c + 1) * ((c + 1) * (c + 2) + 1) + n ^ (c + 1) := by
            have := Nat.mul_le_mul_right ((c + 1) * (c + 2) + 1) hn_le_pow
            omega
        _ = ((c + 1) * (c + 2) + 2) * n ^ (c + 1) := by ring
    have hcoeff :
        (2 * c + 6) * (c + 2) + ((2 * (c + 1) + 2) * (c + 1) + 2) + 1 +
          ((c + 1) * (c + 2) + 2) + (4 * c + 12) ≤ 10 * (c + 3) ^ 2 := by
      nlinarith
    have hcomb :
        (timedGreedy c k f).steps ≤
          ((2 * c + 6) * (c + 2) + ((2 * (c + 1) + 2) * (c + 1) + 2) + 1 +
            ((c + 1) * (c + 2) + 2) + (4 * c + 12)) * n ^ (c + 1) := by
      have h1 : (timedGreedy c k f).steps ≤
          (timedGreedyInit c f).steps +
            (buildNearestTable c f (timedGreedyInit c f).val.1).steps +
            (k - (c + 1)) * (n * (n * (2 * c + 3) + c + 3) + n * (c + 3) + 3) := hloop2
      nlinarith
    exact hcomb.trans (Nat.mul_le_mul_right _ hcoeff)

end Papers.arxiv_2105_09313
