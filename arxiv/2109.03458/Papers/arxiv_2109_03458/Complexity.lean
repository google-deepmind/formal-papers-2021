module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khyodeno Mozhui, K. V. Krishna, "On the
   Representation Number of Bipartite Graphs", arXiv:2109.03458 (v1),
   https://arxiv.org/abs/2109.03458. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03458.ComputableAlgorithm
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime

/-!
# $O(mn)$ Operation-Count Complexity and Polynomial-Time Turing-Machine Certificates

Formalizes the complexity claims of `main.tex` (`arXiv:2109.03458v1`): Abstract, Section 1,
Section 3.1 Remark 4 ($O(mn)$ polynomial-time complexity), and Section 4.

1. **Cost-counted execution and `Cslib.CostIsBigO`**: `fastRelabelingExec` executes
   `fastRelabelingPerms` step-for-step while counting adjacency lookups and list operations
   (`fastRelabelingExec_fst`). `relabelingCost_le` proves a concrete $O((m+1)(m+n+1))$ bound,
   and `relabelingCost_isBigO_mul` establishes `Cslib.CostIsBigO` of $O(mn)$ under $1 \le m \le n$
   (matching the paper's standing hypothesis $|V_1| \le |V_2|$).
2. **Deterministic multi-tape Turing-machine polynomial time**:
   `computableInPolyTime_fastRelabelingPerms` and `computableInPolyTime_fastRelabelingWord`
   establish `Turing.MultiTapeTM.ComputableInPolyTime` relative to `encodeBipartiteInput`.
-/

public section

namespace Papers.arxiv_2109_03458

/-! ### 1. Cost-Counted $O(mn)$ Execution and `Cslib.CostIsBigO` -/

section CostComplexity

private def rangeC (n : ℕ) : List ℕ × ℕ := (List.range n, n + 1)

private def reverseC {α : Type*} (l : List α) : List α × ℕ := (l.reverse, l.length + 1)

private def appendC {α : Type*} (l₁ l₂ : List α) : List α × ℕ := (l₁ ++ l₂, l₁.length + 1)

private def tailC {α : Type*} (l : List α) : List α × ℕ := (l.tail, 1)

private def mapListC {α β : Type*} (f : α → β × ℕ) : List α → List β × ℕ
  | [] => ([], 1)
  | x :: xs =>
    let r := f x
    let rs := mapListC f xs
    (r.1 :: rs.1, r.2 + rs.2 + 1)

private def filterListC {α : Type*} (p : α → Bool × ℕ) : List α → List α × ℕ
  | [] => ([], 1)
  | x :: xs =>
    let r := p x
    let rs := filterListC p xs
    (if r.1 then x :: rs.1 else rs.1, r.2 + rs.2 + 1)

private def flatMapListC {α β : Type*} (f : α → List β × ℕ) : List α → List β × ℕ
  | [] => ([], 1)
  | x :: xs =>
    let r := f x
    let rs := flatMapListC f xs
    let ap := appendC r.1 rs.1
    (ap.1, r.2 + rs.2 + ap.2 + 1)

private def countPListC {α : Type*} (p : α → Bool × ℕ) : List α → ℕ × ℕ
  | [] => (0, 1)
  | x :: xs =>
    let r := p x
    let rs := countPListC p xs
    (if r.1 then rs.1 + 1 else rs.1, r.2 + rs.2 + 1)

private def anyListC {α : Type*} (p : α → Bool × ℕ) : List α → Bool × ℕ
  | [] => (false, 1)
  | x :: xs =>
    let r := p x
    if r.1 then (true, r.2 + 1)
    else
      let rs := anyListC p xs
      (rs.1, r.2 + rs.2 + 1)

private def allListC {α : Type*} (p : α → Bool × ℕ) : List α → Bool × ℕ
  | [] => (true, 1)
  | x :: xs =>
    let r := p x
    if r.1 then
      let rs := allListC p xs
      (rs.1, r.2 + rs.2 + 1)
    else (false, r.2 + 1)

private def findListC {α : Type*} (p : α → Bool × ℕ) : List α → Option α × ℕ
  | [] => (none, 1)
  | x :: xs =>
    let r := p x
    if r.1 then (some x, r.2 + 1)
    else
      let rs := findListC p xs
      (rs.1, r.2 + rs.2 + 1)

private lemma mapListC_fst {α β : Type*} (f : α → β × ℕ) (l : List α) :
    (mapListC f l).1 = l.map (fun x ↦ (f x).1) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [mapListC, ih]

private lemma mapListC_snd_le {α β : Type*} (f : α → β × ℕ) (l : List α) {B : ℕ}
    (hB : ∀ x ∈ l, (f x).2 ≤ B) : (mapListC f l).2 ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp [mapListC]
  | cons x xs ih =>
    have hx := hB x (by simp)
    have hxs := ih (fun y hy ↦ hB y (by simp [hy]))
    simp only [mapListC, List.length_cons, Nat.succ_mul]
    omega

private lemma filterListC_fst {α : Type*} (p : α → Bool × ℕ) (l : List α) :
    (filterListC p l).1 = l.filter (fun x ↦ (p x).1) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [filterListC, List.filter_cons]
    cases (p x).1 <;> simp [ih]

private lemma filterListC_snd_le {α : Type*} (p : α → Bool × ℕ) (l : List α) {B : ℕ}
    (hB : ∀ x ∈ l, (p x).2 ≤ B) : (filterListC p l).2 ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp [filterListC]
  | cons x xs ih =>
    have hx := hB x (by simp)
    have hxs := ih (fun y hy ↦ hB y (by simp [hy]))
    simp only [filterListC, List.length_cons, Nat.succ_mul]
    omega

private lemma flatMapListC_fst {α β : Type*} (f : α → List β × ℕ) (l : List α) :
    (flatMapListC f l).1 = l.flatMap (fun x ↦ (f x).1) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [flatMapListC, appendC, ih]

private lemma flatMapListC_snd_le {α β : Type*} (f : α → List β × ℕ) (l : List α) {B L : ℕ}
    (hB : ∀ x ∈ l, (f x).2 ≤ B) (hL : ∀ x ∈ l, (f x).1.length ≤ L) :
    (flatMapListC f l).2 ≤ l.length * (B + L + 2) + 1 := by
  induction l with
  | nil => simp [flatMapListC]
  | cons x xs ih =>
    have hxB := hB x (by simp)
    have hxL := hL x (by simp)
    have hxs := ih (fun y hy ↦ hB y (by simp [hy])) (fun y hy ↦ hL y (by simp [hy]))
    simp only [flatMapListC, appendC, List.length_cons, Nat.succ_mul]
    omega

private lemma countPListC_fst {α : Type*} (p : α → Bool × ℕ) (l : List α) :
    (countPListC p l).1 = l.countP (fun x ↦ (p x).1) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [countPListC, List.countP_cons]
    cases (p x).1 <;> simp [ih]

private lemma countPListC_snd_le {α : Type*} (p : α → Bool × ℕ) (l : List α) {B : ℕ}
    (hB : ∀ x ∈ l, (p x).2 ≤ B) : (countPListC p l).2 ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp [countPListC]
  | cons x xs ih =>
    have hx := hB x (by simp)
    have hxs := ih (fun y hy ↦ hB y (by simp [hy]))
    simp only [countPListC, List.length_cons, Nat.succ_mul]
    omega

private lemma anyListC_fst {α : Type*} (p : α → Bool × ℕ) (l : List α) :
    (anyListC p l).1 = l.any (fun x ↦ (p x).1) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [anyListC, List.any_cons]
    cases (p x).1 <;> simp [ih]

private lemma anyListC_snd_le {α : Type*} (p : α → Bool × ℕ) (l : List α) {B : ℕ}
    (hB : ∀ x ∈ l, (p x).2 ≤ B) : (anyListC p l).2 ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp [anyListC]
  | cons x xs ih =>
    have hx := hB x (by simp)
    have hxs := ih (fun y hy ↦ hB y (by simp [hy]))
    simp only [anyListC, List.length_cons, Nat.succ_mul]
    cases (p x).1 <;> simp <;> omega

private lemma allListC_fst {α : Type*} (p : α → Bool × ℕ) (l : List α) :
    (allListC p l).1 = l.all (fun x ↦ (p x).1) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [allListC, List.all_cons]
    cases (p x).1 <;> simp [ih]

private lemma allListC_snd_le {α : Type*} (p : α → Bool × ℕ) (l : List α) {B : ℕ}
    (hB : ∀ x ∈ l, (p x).2 ≤ B) : (allListC p l).2 ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp [allListC]
  | cons x xs ih =>
    have hx := hB x (by simp)
    have hxs := ih (fun y hy ↦ hB y (by simp [hy]))
    simp only [allListC, List.length_cons, Nat.succ_mul]
    cases (p x).1 <;> simp <;> omega

private lemma findListC_fst {α : Type*} (p : α → Bool × ℕ) (l : List α) :
    (findListC p l).1 = l.find? (fun x ↦ (p x).1) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [findListC, List.find?_cons]
    cases (p x).1 <;> simp [ih]

private lemma findListC_snd_le {α : Type*} (p : α → Bool × ℕ) (l : List α) {B : ℕ}
    (hB : ∀ x ∈ l, (p x).2 ≤ B) : (findListC p l).2 ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp [findListC]
  | cons x xs ih =>
    have hx := hB x (by simp)
    have hxs := ih (fun y hy ↦ hB y (by simp [hy]))
    simp only [findListC, List.length_cons, Nat.succ_mul]
    cases (p x).1 <;> simp <;> omega

/-- Cost-counted completeness check matching `BipartiteGraphInput.isComplete`. -/
private def isCompleteC (I : BipartiteGraphInput) : Bool × ℕ :=
  let rm := rangeC I.m
  let rn := rangeC I.n
  let res := allListC (fun i ↦ allListC (fun j ↦ (I.adjBit i j, 1)) rn.1) rm.1
  (res.1, rm.2 + rn.2 + res.2)

private lemma isCompleteC_fst (I : BipartiteGraphInput) : (isCompleteC I).1 = I.isComplete := by
  simp [isCompleteC, rangeC, allListC_fst, BipartiteGraphInput.isComplete_def]

private lemma isCompleteC_snd_le (I : BipartiteGraphInput) :
    (isCompleteC I).2 ≤ 2 * I.m * I.n + 3 * I.m + I.n + 3 := by
  simp only [isCompleteC, rangeC]
  have hinner : ∀ i ∈ List.range I.m,
      (allListC (fun j ↦ (I.adjBit i j, 1)) (List.range I.n)).2 ≤ 2 * I.n + 1 := fun i _ ↦ by
    have := allListC_snd_le (fun j ↦ (I.adjBit i j, 1)) (List.range I.n) (B := 1)
      fun _ _ ↦ le_refl 1
    rw [List.length_range] at this
    omega
  have houter := allListC_snd_le
    (fun i ↦ allListC (fun j ↦ (I.adjBit i j, 1)) (List.range I.n)) (List.range I.m)
    (B := 2 * I.n + 1) hinner
  rw [List.length_range] at houter
  have hmul : I.m * (2 * I.n + 1 + 1) = 2 * I.m * I.n + 2 * I.m := by ring
  omega

private def completeWordsC (I : BipartiteGraphInput) : List (List ℕ) × ℕ :=
  let rmn := rangeC (I.m + I.n)
  let rm := rangeC I.m
  let rmRev := reverseC rm.1
  let rn := rangeC I.n
  let rnShift := mapListC (fun j ↦ (I.m + j, 1)) rn.1
  let rnRev := reverseC rnShift.1
  let w2 := appendC rmRev.1 rnRev.1
  ([rmn.1, w2.1], rmn.2 + rm.2 + rmRev.2 + rn.2 + rnShift.2 + rnRev.2 + w2.2)

private lemma completeWordsC_fst (I : BipartiteGraphInput) :
    (completeWordsC I).1 =
      [List.range (I.m + I.n),
       (List.range I.m).reverse ++ ((List.range I.n).map (fun j ↦ I.m + j)).reverse] := by
  simp [completeWordsC, rangeC, reverseC, appendC, mapListC_fst]

private lemma completeWordsC_snd_le (I : BipartiteGraphInput) :
    (completeWordsC I).2 ≤ 4 * I.m + 5 * I.n + 7 := by
  simp only [completeWordsC, rangeC, reverseC, appendC, List.length_reverse, List.length_range]
  have hshift := mapListC_snd_le (fun j ↦ (I.m + j, 1)) (List.range I.n) (B := 1)
    fun _ _ ↦ le_refl 1
  rw [List.length_range] at hshift
  simp only [mapListC_fst, List.length_map, List.length_range]
  omega

private def fastC1C (I : BipartiteGraphInput) : ℕ × ℕ :=
  let rm := rangeC I.m
  let rn := rangeC I.n
  let res := findListC (fun i ↦ anyListC (fun j ↦ (!(I.adjBit i j), 1)) rn.1) rm.1
  (res.1.getD 0, rm.2 + rn.2 + res.2)

private lemma fastC1C_fst (I : BipartiteGraphInput) : (fastC1C I).1 = fastC1 I := by
  simp [fastC1C, rangeC, findListC_fst, anyListC_fst, fastC1_def]

private lemma fastC1C_snd_le (I : BipartiteGraphInput) :
    (fastC1C I).2 ≤ 2 * I.m * I.n + 3 * I.m + I.n + 3 := by
  simp only [fastC1C, rangeC]
  have hinner : ∀ i ∈ List.range I.m,
      (anyListC (fun j ↦ (!(I.adjBit i j), 1)) (List.range I.n)).2 ≤ 2 * I.n + 1 :=
    fun i _ ↦ by
      have := anyListC_snd_le (fun j ↦ (!(I.adjBit i j), 1)) (List.range I.n) (B := 1)
        fun _ _ ↦ le_refl 1
      rw [List.length_range] at this
      omega
  have houter := findListC_snd_le _ (List.range I.m) (B := 2 * I.n + 1) hinner
  rw [List.length_range] at houter
  have hmul : I.m * (2 * I.n + 1 + 1) = 2 * I.m * I.n + 2 * I.m := by ring
  omega

private def fastOrderV1C (I : BipartiteGraphInput) (c₁ : ℕ) : List ℕ × ℕ :=
  let rm := rangeC I.m
  let v1Tail := filterListC (fun i ↦ (!(i == c₁), 1)) rm.1
  (c₁ :: v1Tail.1, rm.2 + v1Tail.2)

private lemma fastOrderV1C_fst (I : BipartiteGraphInput) :
    (fastOrderV1C I (fastC1 I)).1 = fastOrderV1 I := by
  simp [fastOrderV1C, rangeC, filterListC_fst, fastOrderV1_def]

private lemma fastOrderV1C_snd_le (I : BipartiteGraphInput) (c₁ : ℕ) :
    (fastOrderV1C I c₁).2 ≤ 3 * I.m + 2 := by
  simp only [fastOrderV1C, rangeC]
  have hf := filterListC_snd_le (fun i ↦ (!(i == c₁), 1)) (List.range I.m) (B := 1)
    fun _ _ ↦ le_refl 1
  rw [List.length_range] at hf
  omega

private def fastDegPairsC (I : BipartiteGraphInput) : List (ℕ × ℕ) × ℕ :=
  let rm := rangeC I.m
  let rn := rangeC I.n
  let res := mapListC (fun j ↦
    let cnt := countPListC (fun i ↦ (I.adjBit i j, 1)) rm.1
    ((j, cnt.1), cnt.2 + 1)) rn.1
  (res.1, rm.2 + rn.2 + res.2)

private lemma fastDegPairsC_fst (I : BipartiteGraphInput) :
    (fastDegPairsC I).1 = fastDegPairs I := by
  simp [fastDegPairsC, rangeC, mapListC_fst, countPListC_fst, fastDegPairs_def]

private lemma fastDegPairsC_snd_le (I : BipartiteGraphInput) :
    (fastDegPairsC I).2 ≤ 2 * I.m * I.n + I.m + 4 * I.n + 3 := by
  simp only [fastDegPairsC, rangeC]
  have hinner : ∀ j ∈ List.range I.n,
      (countPListC (fun i ↦ (I.adjBit i j, 1)) (List.range I.m)).2 + 1 ≤ 2 * I.m + 2 :=
    fun j _ ↦ by
      have := countPListC_snd_le (fun i ↦ (I.adjBit i j, 1)) (List.range I.m) (B := 1)
        fun _ _ ↦ le_refl 1
      rw [List.length_range] at this
      omega
  have houter := mapListC_snd_le (fun j ↦
    ((j, (countPListC (fun i ↦ (I.adjBit i j, 1)) (List.range I.m)).1),
     (countPListC (fun i ↦ (I.adjBit i j, 1)) (List.range I.m)).2 + 1))
    (List.range I.n) (B := 2 * I.m + 2) hinner
  rw [List.length_range] at houter
  have hmul : I.n * (2 * I.m + 2 + 1) = 2 * I.m * I.n + 3 * I.n := by ring
  omega

private def fastNonNbrsC (I : BipartiteGraphInput) (c₁ : ℕ) : List ℕ × ℕ :=
  let rn := rangeC I.n
  let res := filterListC (fun j ↦ (!(I.adjBit c₁ j), 1)) rn.1
  (res.1, rn.2 + res.2)

private lemma fastNonNbrsC_fst (I : BipartiteGraphInput) :
    (fastNonNbrsC I (fastC1 I)).1 = fastNonNbrs I := by
  simp [fastNonNbrsC, rangeC, filterListC_fst, fastNonNbrs_def]

private lemma fastNonNbrsC_snd_le (I : BipartiteGraphInput) (c₁ : ℕ) :
    (fastNonNbrsC I c₁).2 ≤ 3 * I.n + 2 := by
  simp only [fastNonNbrsC, rangeC]
  have hf := filterListC_snd_le (fun j ↦ (!(I.adjBit c₁ j), 1)) (List.range I.n) (B := 1)
    fun _ _ ↦ le_refl 1
  rw [List.length_range] at hf
  omega

private def fastNbrsC (I : BipartiteGraphInput) (c₁ : ℕ) (dp : List (ℕ × ℕ)) : List ℕ × ℕ :=
  let rm1 := rangeC (I.m + 1)
  let degRange := reverseC rm1.1
  let res := flatMapListC (fun d ↦
    let filt := filterListC (fun p ↦ (I.adjBit c₁ p.1 && (p.2 == d), 1)) dp
    let mp := mapListC (fun p ↦ (p.1, 1)) filt.1
    (mp.1, filt.2 + mp.2)) degRange.1
  (res.1, rm1.2 + degRange.2 + res.2)

private lemma fastNbrsC_fst (I : BipartiteGraphInput) :
    (fastNbrsC I (fastC1 I) (fastDegPairs I)).1 = fastNbrs I := by
  simp [fastNbrsC, rangeC, reverseC, flatMapListC_fst, filterListC_fst, mapListC_fst, fastNbrs_def]

private lemma fastNbrsC_snd_le (I : BipartiteGraphInput) (c₁ : ℕ) {dp : List (ℕ × ℕ)}
    (hdp : dp.length = I.n) :
    (fastNbrsC I c₁ dp).2 ≤ 5 * I.m * I.n + 6 * I.m + 5 * I.n + 9 := by
  simp only [fastNbrsC, rangeC, reverseC, List.length_range]
  have hB : ∀ d ∈ (List.range (I.m + 1)).reverse,
      (let filt := filterListC (fun p ↦ (I.adjBit c₁ p.1 && (p.2 == d), 1)) dp
       let mp := mapListC (fun p ↦ (p.1, 1)) filt.1
       filt.2 + mp.2) ≤ 4 * I.n + 2 := fun d _ ↦ by
    have hf := filterListC_snd_le (fun p ↦ (I.adjBit c₁ p.1 && (p.2 == d), 1)) dp (B := 1)
      fun _ _ ↦ le_refl 1
    have hfl : (filterListC (fun p ↦ (I.adjBit c₁ p.1 && (p.2 == d), 1)) dp).1.length ≤ I.n := by
      rw [filterListC_fst, ← hdp]; exact List.length_filter_le _ dp
    have hm := mapListC_snd_le (fun p : ℕ × ℕ ↦ (p.1, 1))
      (filterListC (fun p ↦ (I.adjBit c₁ p.1 && (p.2 == d), 1)) dp).1 (B := 1)
      fun _ _ ↦ le_refl 1
    nlinarith
  have hL : ∀ d ∈ (List.range (I.m + 1)).reverse,
      (mapListC (fun p : ℕ × ℕ ↦ (p.1, 1))
        (filterListC (fun p ↦ (I.adjBit c₁ p.1 && (p.2 == d), 1)) dp).1).1.length ≤ I.n :=
    fun d _ ↦ by
      simp only [mapListC_fst, List.length_map, filterListC_fst, ← hdp]
      exact List.length_filter_le _ dp
  have hfm := flatMapListC_snd_le (fun d ↦
    let filt := filterListC (fun p ↦ (I.adjBit c₁ p.1 && (p.2 == d), 1)) dp
    let mp := mapListC (fun p ↦ (p.1, 1)) filt.1
    (mp.1, filt.2 + mp.2)) (List.range (I.m + 1)).reverse hB hL
  rw [List.length_reverse, List.length_range] at hfm
  nlinarith

private def w0C (I : BipartiteGraphInput) (c₁ : ℕ) (orderV₁ nonNbrs nbrs : List ℕ) :
    List ℕ × ℕ :=
  let tl := tailC orderV₁
  let tlRev := reverseC tl.1
  let nonNbrsShift := mapListC (fun j ↦ (I.m + j, 1)) nonNbrs
  let nbrsShift := mapListC (fun j ↦ (I.m + j, 1)) nbrs
  let w0a := appendC tlRev.1 nonNbrsShift.1
  let w0b := appendC w0a.1 [c₁]
  let w0c := appendC w0b.1 nbrsShift.1
  (w0c.1, tl.2 + tlRev.2 + nonNbrsShift.2 + nbrsShift.2 + w0a.2 + w0b.2 + w0c.2)

private lemma w0C_fst (I : BipartiteGraphInput) (c₁ : ℕ) (orderV₁ nonNbrs nbrs : List ℕ) :
    (w0C I c₁ orderV₁ nonNbrs nbrs).1 =
      orderV₁.tail.reverse ++ (nonNbrs.map (fun j ↦ I.m + j)) ++ [c₁] ++
        (nbrs.map (fun j ↦ I.m + j)) := by
  simp [w0C, tailC, reverseC, appendC, mapListC_fst]

private lemma w0C_snd_le (I : BipartiteGraphInput) (c₁ : ℕ) {orderV₁ nonNbrs nbrs : List ℕ}
    (h1 : orderV₁.length = I.m) (h2 : nonNbrs.length ≤ I.n) (h3 : nbrs.length ≤ I.n) :
    (w0C I c₁ orderV₁ nonNbrs nbrs).2 ≤ 4 * I.m + 6 * I.n + 8 := by
  simp only [w0C, tailC, reverseC, appendC, mapListC_fst, List.length_append, List.length_reverse,
    List.length_map, List.length_tail, List.length_cons, List.length_nil, h1]
  have hns := mapListC_snd_le (fun j ↦ (I.m + j, 1)) nonNbrs (B := 1) fun _ _ ↦ le_refl 1
  have hbs := mapListC_snd_le (fun j ↦ (I.m + j, 1)) nbrs (B := 1) fun _ _ ↦ le_refl 1
  omega

private def middleBodyC (I : BipartiteGraphInput) (orderV₁ v2Rev : List ℕ) (a : ℕ) :
    List (List ℕ) × ℕ :=
  let anyRes := anyListC (fun j ↦ (!(I.adjBit a j), 1)) v2Rev
  if anyRes.1 then
    let fV1 := filterListC (fun x ↦ (!(x == a), 1)) orderV₁
    let fNon := filterListC (fun j ↦ (!(I.adjBit a j), 1)) v2Rev
    let mNon := mapListC (fun j ↦ (I.m + j, 1)) fNon.1
    let fAdj := filterListC (fun j ↦ (I.adjBit a j, 1)) v2Rev
    let mAdj := mapListC (fun j ↦ (I.m + j, 1)) fAdj.1
    let p1 := appendC fV1.1 mNon.1
    let p2 := appendC p1.1 [a]
    let p3 := appendC p2.1 mAdj.1
    ([p3.1], anyRes.2 + fV1.2 + fNon.2 + mNon.2 + fAdj.2 + mAdj.2 + p1.2 + p2.2 + p3.2)
  else ([], anyRes.2)

private lemma middleBodyC_fst (I : BipartiteGraphInput) (orderV₁ v2Rev : List ℕ) (a : ℕ) :
    (middleBodyC I orderV₁ v2Rev a).1 =
      if v2Rev.any (fun j ↦ !(I.adjBit a j)) then
        [orderV₁.filter (fun x ↦ !(x == a)) ++
          ((v2Rev.filter fun j ↦ !(I.adjBit a j)).map (fun j ↦ I.m + j)) ++ [a] ++
          ((v2Rev.filter fun j ↦ I.adjBit a j).map (fun j ↦ I.m + j))]
      else [] := by
  by_cases h : v2Rev.any (fun j ↦ !(I.adjBit a j))
  · simp [middleBodyC, anyListC_fst, h, filterListC_fst, mapListC_fst, appendC]
  · simp [middleBodyC, anyListC_fst, h]

private lemma middleBodyC_len (I : BipartiteGraphInput) (orderV₁ v2Rev : List ℕ) (a : ℕ) :
    (middleBodyC I orderV₁ v2Rev a).1.length ≤ 1 := by
  simp only [middleBodyC]
  split_ifs <;> simp

private lemma middleBodyC_snd_le (I : BipartiteGraphInput) {orderV₁ v2Rev : List ℕ} (a : ℕ)
    (h1 : orderV₁.length = I.m) (h2 : v2Rev.length = I.n) :
    (middleBodyC I orderV₁ v2Rev a).2 ≤ 5 * I.m + 12 * I.n + 10 := by
  have hany := anyListC_snd_le (fun j ↦ (!(I.adjBit a j), 1)) v2Rev (B := 1) fun _ _ ↦ le_refl 1
  rw [h2] at hany
  simp only [middleBodyC]
  split_ifs
  · have hf1 := filterListC_snd_le (fun x ↦ (!(x == a), 1)) orderV₁ (B := 1) fun _ _ ↦ le_refl 1
    rw [h1] at hf1
    have hfN := filterListC_snd_le (fun j ↦ (!(I.adjBit a j), 1)) v2Rev (B := 1)
      fun _ _ ↦ le_refl 1
    rw [h2] at hfN
    have hflN : (filterListC (fun j ↦ (!(I.adjBit a j), 1)) v2Rev).1.length ≤ I.n := by
      rw [filterListC_fst]; exact (List.length_filter_le _ _).trans h2.le
    have hmN := mapListC_snd_le (fun j ↦ (I.m + j, 1))
      (filterListC (fun j ↦ (!(I.adjBit a j), 1)) v2Rev).1 (B := 1) fun _ _ ↦ le_refl 1
    have hfA := filterListC_snd_le (fun j ↦ (I.adjBit a j, 1)) v2Rev (B := 1)
      fun _ _ ↦ le_refl 1
    rw [h2] at hfA
    have hflA : (filterListC (fun j ↦ (I.adjBit a j, 1)) v2Rev).1.length ≤ I.n := by
      rw [filterListC_fst]; exact (List.length_filter_le _ _).trans h2.le
    have hmA := mapListC_snd_le (fun j ↦ (I.m + j, 1))
      (filterListC (fun j ↦ (I.adjBit a j, 1)) v2Rev).1 (B := 1) fun _ _ ↦ le_refl 1
    have hfl1 : (filterListC (fun x ↦ (!(x == a), 1)) orderV₁).1.length ≤ I.m := by
      rw [filterListC_fst]; exact (List.length_filter_le _ _).trans h1.le
    simp only [appendC, mapListC_fst, List.length_append, List.length_map, List.length_cons,
      List.length_nil] at hmN hmA ⊢
    omega
  · omega

private def middleC (I : BipartiteGraphInput) (orderV₁ v2Rev : List ℕ) : List (List ℕ) × ℕ :=
  let tl := tailC orderV₁
  let res := flatMapListC (middleBodyC I orderV₁ v2Rev) tl.1
  (res.1, tl.2 + res.2)

private lemma middleC_fst (I : BipartiteGraphInput) (orderV₁ v2Rev : List ℕ) :
    (middleC I orderV₁ v2Rev).1 =
      orderV₁.tail.flatMap fun a ↦
        if v2Rev.any (fun j ↦ !(I.adjBit a j)) then
          [orderV₁.filter (fun x ↦ !(x == a)) ++
            ((v2Rev.filter fun j ↦ !(I.adjBit a j)).map (fun j ↦ I.m + j)) ++ [a] ++
            ((v2Rev.filter fun j ↦ I.adjBit a j).map (fun j ↦ I.m + j))]
        else [] := by
  simp [middleC, tailC, flatMapListC_fst, middleBodyC_fst]

private lemma middleC_len (I : BipartiteGraphInput) (orderV₁ v2Rev : List ℕ) :
    (middleC I orderV₁ v2Rev).1.length ≤ orderV₁.length := by
  simp only [middleC, tailC, flatMapListC_fst]
  have hgen : ∀ (l : List ℕ), (l.flatMap fun a ↦ (middleBodyC I orderV₁ v2Rev a).1).length ≤
      l.length := fun l ↦ by
    induction l with
    | nil => simp
    | cons x xs ih =>
      have hx := middleBodyC_len I orderV₁ v2Rev x
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  exact (hgen orderV₁.tail).trans (by simp)

private lemma middleC_snd_le (I : BipartiteGraphInput) {orderV₁ v2Rev : List ℕ}
    (h1 : orderV₁.length = I.m) (h2 : v2Rev.length = I.n) :
    (middleC I orderV₁ v2Rev).2 ≤ 5 * I.m ^ 2 + 12 * I.m * I.n + 13 * I.m + 2 := by
  simp only [middleC, tailC]
  have hB : ∀ a ∈ orderV₁.tail, (middleBodyC I orderV₁ v2Rev a).2 ≤ 5 * I.m + 12 * I.n + 10 :=
    fun a _ ↦ middleBodyC_snd_le I a h1 h2
  have hL : ∀ a ∈ orderV₁.tail, (middleBodyC I orderV₁ v2Rev a).1.length ≤ 1 :=
    fun a _ ↦ middleBodyC_len I orderV₁ v2Rev a
  have hfm := flatMapListC_snd_le (middleBodyC I orderV₁ v2Rev) orderV₁.tail hB hL
  have htl : orderV₁.tail.length ≤ I.m := by rw [List.length_tail, h1]; omega
  nlinarith

private def univC (I : BipartiteGraphInput) (orderV₁ v2List orderV₂ : List ℕ) :
    List (List ℕ) × ℕ :=
  let cond := anyListC (fun a ↦ allListC (fun j ↦ (I.adjBit a j, 1)) v2List) orderV₁
  if cond.1 then
    let ov2Rev := reverseC orderV₂
    let uWord := appendC orderV₁ ov2Rev.1
    ([uWord.1], cond.2 + ov2Rev.2 + uWord.2)
  else ([], cond.2)

private lemma univC_fst (I : BipartiteGraphInput) (orderV₁ v2List orderV₂ : List ℕ) :
    (univC I orderV₁ v2List orderV₂).1 =
      if orderV₁.any (fun a ↦ v2List.all fun j ↦ I.adjBit a j) then
        [orderV₁ ++ orderV₂.reverse]
      else [] := by
  by_cases h : orderV₁.any (fun a ↦ v2List.all fun j ↦ I.adjBit a j)
  · simp [univC, anyListC_fst, allListC_fst, h, reverseC, appendC]
  · simp [univC, anyListC_fst, allListC_fst, h]

private lemma univC_snd_le (I : BipartiteGraphInput) {orderV₁ v2List orderV₂ : List ℕ}
    (h1 : orderV₁.length = I.m) (h2 : v2List.length = I.n) (h3 : orderV₂.length = I.n) :
    (univC I orderV₁ v2List orderV₂).2 ≤ 2 * I.m * I.n + 3 * I.m + I.n + 3 := by
  have hinner : ∀ a ∈ orderV₁, (allListC (fun j ↦ (I.adjBit a j, 1)) v2List).2 ≤ 2 * I.n + 1 :=
    fun a _ ↦ by
      have := allListC_snd_le (fun j ↦ (I.adjBit a j, 1)) v2List (B := 1) fun _ _ ↦ le_refl 1
      rw [h2] at this; omega
  have hcond := anyListC_snd_le (fun a ↦ allListC (fun j ↦ (I.adjBit a j, 1)) v2List) orderV₁
    (B := 2 * I.n + 1) hinner
  rw [h1] at hcond
  have hcond' : (anyListC (fun a ↦ allListC (fun j ↦ (I.adjBit a j, 1)) v2List) orderV₁).2 ≤
      2 * I.m * I.n + 2 * I.m + 1 := by
    have hmul : I.m * (2 * I.n + 1 + 1) = 2 * I.m * I.n + 2 * I.m := by ring
    omega
  simp only [univC]
  split_ifs
  · have hr : (reverseC orderV₂).2 = I.n + 1 := by simp [reverseC, h3]
    have ha : (appendC orderV₁ (reverseC orderV₂).1).2 = I.m + 1 := by simp [appendC, h1]
    omega
  · omega

/-- Cost-counted execution of `fastRelabelingPerms I`, returning `(output, elementaryOps)`. -/
def fastRelabelingExec (I : BipartiteGraphInput) : List (List ℕ) × ℕ :=
  let comp := isCompleteC I
  if comp.1 then
    let cw := completeWordsC I
    (cw.1, comp.2 + cw.2)
  else
    let c1R := fastC1C I
    let ov1R := fastOrderV1C I c1R.1
    let dpR := fastDegPairsC I
    let nnR := fastNonNbrsC I c1R.1
    let nbR := fastNbrsC I c1R.1 dpR.1
    let v2R := appendC nnR.1 nbR.1
    let v2RevR := reverseC v2R.1
    let ov2R := mapListC (fun j ↦ (I.m + j, 1)) v2R.1
    let w0R := w0C I c1R.1 ov1R.1 nnR.1 nbR.1
    let midR := middleC I ov1R.1 v2RevR.1
    let univR := univC I ov1R.1 v2R.1 ov2R.1
    let outR := appendC midR.1 univR.1
    (w0R.1 :: outR.1,
      comp.2 + c1R.2 + ov1R.2 + dpR.2 + nnR.2 + nbR.2 + v2R.2 + v2RevR.2 + ov2R.2 +
        w0R.2 + midR.2 + univR.2 + outR.2)

/-- Elementary operation count of `fastRelabelingExec I`. -/
def relabelingCost (I : BipartiteGraphInput) : ℕ :=
  (fastRelabelingExec I).2

/-- `fastRelabelingExec I` computes the exact output of `fastRelabelingPerms I`. -/
theorem fastRelabelingExec_fst (I : BipartiteGraphInput) :
    (fastRelabelingExec I).1 = fastRelabelingPerms I := by
  by_cases hc : I.isComplete
  · simp [fastRelabelingExec, isCompleteC_fst, hc, completeWordsC_fst,
      fastRelabelingPerms_of_complete]
  · have hnc : I.isComplete = false := Bool.eq_false_iff.mpr hc
    simp only [fastRelabelingExec, isCompleteC_fst, hnc, Bool.false_eq_true, ↓reduceIte,
      appendC, fastC1C_fst, fastOrderV1C_fst, fastDegPairsC_fst, fastNonNbrsC_fst,
      fastNbrsC_fst]
    have hv2 : fastNonNbrs I ++ fastNbrs I = fastV2List I := (fastV2List_def I).symm
    have hov2 : (mapListC (fun j ↦ (I.m + j, 1)) (fastV2List I)).1 = fastOrderV2 I := by
      simp [mapListC_fst, fastOrderV2_def]
    rw [hv2]
    simp only [reverseC]
    rw [w0C_fst, middleC_fst, hov2, univC_fst, fastRelabelingPerms_of_not_complete I hnc]
    dsimp only
    exact List.cons_append.symm

/-- Exact non-asymptotic operation-count bound for `fastRelabelingExec I`. -/
theorem relabelingCost_le (I : BipartiteGraphInput) :
    relabelingCost I ≤ 40 * (I.m + 1) * (I.m + I.n + 1) := by
  have hcomp := isCompleteC_snd_le I
  by_cases hc : (isCompleteC I).1
  · have hcw := completeWordsC_snd_le I
    have hrc : relabelingCost I ≤ (isCompleteC I).2 + (completeWordsC I).2 := by
      simp [relabelingCost, fastRelabelingExec, hc]
    nlinarith
  · have hc' : (isCompleteC I).1 = false := Bool.eq_false_iff.mpr hc
    have hc_eq : I.isComplete = false := by
      rw [← isCompleteC_fst I]; exact hc'
    have hV1 : (fastOrderV1 I).length = I.m := (fastOrderV1_props I hc_eq).2.2
    have hV2 : (fastV2List I).length = I.n := (fastV2List_props I).2.2
    have hc1R := fastC1C_snd_le I
    have hov1R : (fastOrderV1C I (fastC1C I).1).2 ≤ 3 * I.m + 2 := fastOrderV1C_snd_le I _
    have hdpR := fastDegPairsC_snd_le I
    have hdp_len : (fastDegPairsC I).1.length = I.n := by
      rw [fastDegPairsC_fst, fastDegPairs_def, List.length_map, List.length_range]
    have hnnR : (fastNonNbrsC I (fastC1C I).1).2 ≤ 3 * I.n + 2 := fastNonNbrsC_snd_le I _
    have hnbR := fastNbrsC_snd_le I (fastC1C I).1 hdp_len
    have hov1_eq : (fastOrderV1C I (fastC1C I).1).1 = fastOrderV1 I := by
      rw [fastC1C_fst, fastOrderV1C_fst]
    have hnn_eq : (fastNonNbrsC I (fastC1C I).1).1 = fastNonNbrs I := by
      rw [fastC1C_fst, fastNonNbrsC_fst]
    have hnb_eq : (fastNbrsC I (fastC1C I).1 (fastDegPairsC I).1).1 = fastNbrs I := by
      rw [fastC1C_fst, fastDegPairsC_fst, fastNbrsC_fst]
    have hv2_eq :
        (appendC (fastNonNbrsC I (fastC1C I).1).1
          (fastNbrsC I (fastC1C I).1 (fastDegPairsC I).1).1).1 = fastV2List I := by
      simp [appendC, hnn_eq, hnb_eq, fastV2List_def]
    have hv2_len : (fastV2List I).length = (fastNonNbrs I).length + (fastNbrs I).length := by
      simp [fastV2List_def]
    have hnn_len : (fastNonNbrsC I (fastC1C I).1).1.length ≤ I.n := by
      rw [hnn_eq]; omega
    have hnb_len : (fastNbrsC I (fastC1C I).1 (fastDegPairsC I).1).1.length ≤ I.n := by
      rw [hnb_eq]; omega
    have hv2R :
        (appendC (fastNonNbrsC I (fastC1C I).1).1
          (fastNbrsC I (fastC1C I).1 (fastDegPairsC I).1).1).2 ≤ I.n + 1 := by
      simp only [appendC]; omega
    have hv2Rev_eq :
        (reverseC (appendC (fastNonNbrsC I (fastC1C I).1).1
          (fastNbrsC I (fastC1C I).1 (fastDegPairsC I).1).1).1).1 = (fastV2List I).reverse := by
      simp [reverseC, hv2_eq]
    have hv2Rev_len :
        (reverseC (appendC (fastNonNbrsC I (fastC1C I).1).1
          (fastNbrsC I (fastC1C I).1 (fastDegPairsC I).1).1).1).1.length = I.n := by
      rw [hv2Rev_eq, List.length_reverse, hV2]
    have hv2RevR :
        (reverseC (appendC (fastNonNbrsC I (fastC1C I).1).1
          (fastNbrsC I (fastC1C I).1 (fastDegPairsC I).1).1).1).2 = I.n + 1 := by
      simp [reverseC, hv2_eq, hV2]
    have hov2_len :
        (mapListC (fun j ↦ (I.m + j, 1))
          (appendC (fastNonNbrsC I (fastC1C I).1).1
            (fastNbrsC I (fastC1C I).1 (fastDegPairsC I).1).1).1).1.length = I.n := by
      simp [mapListC_fst, hv2_eq, hV2]
    have hov2R :
        (mapListC (fun j ↦ (I.m + j, 1))
          (appendC (fastNonNbrsC I (fastC1C I).1).1
            (fastNbrsC I (fastC1C I).1 (fastDegPairsC I).1).1).1).2 ≤ 2 * I.n + 1 := by
      have h := mapListC_snd_le (fun j ↦ (I.m + j, 1))
        (appendC (fastNonNbrsC I (fastC1C I).1).1
          (fastNbrsC I (fastC1C I).1 (fastDegPairsC I).1).1).1 (B := 1) fun _ _ ↦ le_refl 1
      have hlen : (appendC (fastNonNbrsC I (fastC1C I).1).1
          (fastNbrsC I (fastC1C I).1 (fastDegPairsC I).1).1).1.length = I.n := by
        rw [hv2_eq, hV2]
      omega
    have hw0R := w0C_snd_le I (fastC1C I).1 (hov1_eq ▸ hV1) hnn_len hnb_len
    have hmidR := middleC_snd_le I (hov1_eq ▸ hV1) hv2Rev_len
    have hunivR := univC_snd_le I (hov1_eq ▸ hV1) (hv2_eq ▸ hV2) hov2_len
    have hmid_len :
        (middleC I (fastOrderV1C I (fastC1C I).1).1
          (reverseC (appendC (fastNonNbrsC I (fastC1C I).1).1
            (fastNbrsC I (fastC1C I).1 (fastDegPairsC I).1).1).1).1).1.length ≤ I.m :=
      (middleC_len I _ _).trans (by rw [hov1_eq, hV1])
    have houtR :
        (appendC (middleC I (fastOrderV1C I (fastC1C I).1).1
          (reverseC (appendC (fastNonNbrsC I (fastC1C I).1).1
            (fastNbrsC I (fastC1C I).1 (fastDegPairsC I).1).1).1).1).1
          (univC I (fastOrderV1C I (fastC1C I).1).1
            (appendC (fastNonNbrsC I (fastC1C I).1).1
              (fastNbrsC I (fastC1C I).1 (fastDegPairsC I).1).1).1
            (mapListC (fun j ↦ (I.m + j, 1))
              (appendC (fastNonNbrsC I (fastC1C I).1).1
                (fastNbrsC I (fastC1C I).1 (fastDegPairsC I).1).1).1).1).1).2 ≤ I.m + 1 := by
      change (middleC I (fastOrderV1C I (fastC1C I).1).1
        (reverseC (appendC (fastNonNbrsC I (fastC1C I).1).1
          (fastNbrsC I (fastC1C I).1 (fastDegPairsC I).1).1).1).1).1.length + 1 ≤ I.m + 1
      omega
    have hsum : relabelingCost I ≤
        5 * I.m ^ 2 + 25 * I.m * I.n + 37 * I.m + 25 * I.n + 39 := by
      simp only [relabelingCost, fastRelabelingExec, hc', Bool.false_eq_true, ↓reduceIte]
      linarith
    nlinarith only [hsum]

/-- Under `1 ≤ I.m ≤ I.n` (matching Remark 4 / Section 3 of `arXiv:2109.03458v1`),
`relabelingCost I` is bounded by a constant multiple of `I.m * I.n`. -/
theorem relabelingCost_le_mul (I : BipartiteGraphInput) (hm : 1 ≤ I.m) (hmn : I.m ≤ I.n) :
    relabelingCost I ≤ 240 * (I.m * I.n) := by
  have h1 : I.m + 1 ≤ 2 * I.m := by omega
  have h2 : I.m + I.n + 1 ≤ 3 * I.n := by omega
  have h3 := relabelingCost_le I
  nlinarith

/-- Unconditional `Cslib.CostIsBigO` bound: `relabelingCost I` is $O((m + 1)(m + n + 1))$. -/
theorem relabelingCost_isBigO :
    Cslib.CostIsBigO Filter.atTop
      (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + 1) * ((p.1 : ℝ) + (p.2 : ℝ) + 1))
      (fun I : BipartiteGraphInput ↦ (I.m, I.n)) relabelingCost := by
  refine Cslib.CostIsBigO.of_le_nat (F := fun p ↦ 40 * (p.1 + 1) * (p.1 + p.2 + 1))
    (fun a b hab ↦ ?_) ?_ relabelingCost_le
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left 40 (Nat.add_le_add_right hab.1 1))
      (Nat.add_le_add_right (Nat.add_le_add hab.1 hab.2) 1)
  · refine Asymptotics.IsBigO.of_bound 40 (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    linarith

/-- Exact $O(mn)$ `Cslib.CostIsBigO` bound for `fastRelabelingExec` under `1 ≤ m ≤ n`,
formalizing Remark 4 of `arXiv:2109.03458v1`. -/
theorem relabelingCost_isBigO_mul :
    Cslib.CostIsBigO Filter.atTop
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ))
      (fun I : {I : BipartiteGraphInput // 1 ≤ I.m ∧ I.m ≤ I.n} ↦ (I.1.m, I.1.n))
      (fun I ↦ relabelingCost I.1) := by
  refine Cslib.CostIsBigO.of_le_nat (F := fun p ↦ 240 * (p.1 * p.2))
    (fun a b hab ↦ Nat.mul_le_mul_left 240 (Nat.mul_le_mul hab.1 hab.2)) ?_
    (fun I ↦ relabelingCost_le_mul I.1 I.2.1 I.2.2)
  refine Asymptotics.IsBigO.of_bound 240 (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast
  linarith

end CostComplexity

/-! ### 2. Deterministic Multi-Tape Turing-Machine Polynomial Time -/

section TuringMachinePolyTime

open Turing.MultiTapeTM

private theorem poly_tuple :
    ComputableInPolyTime (fun I : BipartiteGraphInput ↦ (I.m, (I.n, I.adjBits)))
      encodeBipartiteInput (encPair encUnary (encPair encUnary encBits)) :=
  ComputableInPolyTime.id'.of_enc_eq fun _ ↦ rfl

private theorem poly_m :
    ComputableInPolyTime (fun I : BipartiteGraphInput ↦ I.m) encodeBipartiteInput encUnary :=
  ComputableInPolyTime.fst' poly_tuple

private theorem poly_n :
    ComputableInPolyTime (fun I : BipartiteGraphInput ↦ I.n) encodeBipartiteInput encUnary :=
  ComputableInPolyTime.fst' (ComputableInPolyTime.snd' poly_tuple)

private theorem poly_bits :
    ComputableInPolyTime (fun I : BipartiteGraphInput ↦ I.adjBits) encodeBipartiteInput encBits :=
  ComputableInPolyTime.snd' (ComputableInPolyTime.snd' poly_tuple)

private theorem poly_adjBit :
    ComputableInPolyTime (fun p : BipartiteGraphInput × ℕ × ℕ ↦ p.1.adjBit p.2.1 p.2.2)
      (encPair encodeBipartiteInput (encPair encUnary encUnary)) encBool := by
  have h_eq : (fun p : BipartiteGraphInput × ℕ × ℕ ↦ p.1.adjBit p.2.1 p.2.2) =
      fun p ↦ p.1.adjBits.getD (p.2.1 * p.1.n + p.2.2) false :=
    funext fun p ↦ BipartiteGraphInput.adjBit_def p.1 p.2.1 p.2.2
  rw [h_eq]
  have hm := poly_m
  have hn := poly_n
  have hb := poly_bits
  polytime

private theorem poly_isComplete :
    ComputableInPolyTime BipartiteGraphInput.isComplete encodeBipartiteInput encBool := by
  have h_eq : BipartiteGraphInput.isComplete =
      fun I ↦ (List.range I.m).all fun i ↦ (List.range I.n).all fun j ↦ I.adjBit i j :=
    funext BipartiteGraphInput.isComplete_def
  rw [h_eq]
  have hm := poly_m
  have hn := poly_n
  have hadj := poly_adjBit
  polytime

private theorem poly_fastC1 :
    ComputableInPolyTime fastC1 encodeBipartiteInput encUnary := by
  have h_eq : fastC1 = fun I ↦
      ((List.range I.m).find? fun i ↦ (List.range I.n).any fun j ↦ !(I.adjBit i j)).getD 0 :=
    funext fastC1_def
  rw [h_eq]
  have hm := poly_m
  have hn := poly_n
  have hadj := poly_adjBit
  polytime

private theorem poly_fastOrderV1 :
    ComputableInPolyTime fastOrderV1 encodeBipartiteInput (encList encUnary) := by
  have h_eq : fastOrderV1 = fun I ↦ fastC1 I :: (List.range I.m).filter fun i ↦ !(i == fastC1 I) :=
    funext fastOrderV1_def
  rw [h_eq]
  have hm := poly_m
  have hc1 := poly_fastC1
  polytime

private theorem poly_fastDegPairs :
    ComputableInPolyTime fastDegPairs encodeBipartiteInput
      (encList (encPair encUnary encUnary)) := by
  have h_eq : fastDegPairs = fun I ↦
      (List.range I.n).map fun j ↦ (j, (List.range I.m).countP fun i ↦ I.adjBit i j) :=
    funext fastDegPairs_def
  rw [h_eq]
  have hm := poly_m
  have hn := poly_n
  have hadj := poly_adjBit
  polytime

private theorem poly_fastNonNbrs :
    ComputableInPolyTime fastNonNbrs encodeBipartiteInput (encList encUnary) := by
  have h_eq : fastNonNbrs = fun I ↦ (List.range I.n).filter fun j ↦ !(I.adjBit (fastC1 I) j) :=
    funext fastNonNbrs_def
  rw [h_eq]
  have hn := poly_n
  have hc1 := poly_fastC1
  have hadj := poly_adjBit
  polytime

private theorem poly_fastNbrs :
    ComputableInPolyTime fastNbrs encodeBipartiteInput (encList encUnary) := by
  have h_eq : fastNbrs = fun I ↦
      (List.range (I.m + 1)).reverse.flatMap fun d ↦
        ((fastDegPairs I).filter fun p ↦ I.adjBit (fastC1 I) p.1 && (p.2 == d)).map Prod.fst :=
    funext fastNbrs_def
  rw [h_eq]
  have hm := poly_m
  have hc1 := poly_fastC1
  have hadj := poly_adjBit
  have hdp := poly_fastDegPairs
  polytime

private theorem poly_fastV2List :
    ComputableInPolyTime fastV2List encodeBipartiteInput (encList encUnary) := by
  have h_eq : fastV2List = fun I ↦ fastNonNbrs I ++ fastNbrs I := funext fastV2List_def
  rw [h_eq]
  have hnn := poly_fastNonNbrs
  have hnb := poly_fastNbrs
  polytime

private theorem poly_fastOrderV2 :
    ComputableInPolyTime fastOrderV2 encodeBipartiteInput (encList encUnary) := by
  have h_eq : fastOrderV2 = fun I ↦ (fastV2List I).map (fun j ↦ I.m + j) :=
    funext fastOrderV2_def
  rw [h_eq]
  have hm := poly_m
  have hv2 := poly_fastV2List
  polytime

private theorem poly_completeCase :
    ComputableInPolyTime (fun I : BipartiteGraphInput ↦
      [List.range (I.m + I.n),
       (List.range I.m).reverse ++ ((List.range I.n).map (fun j ↦ I.m + j)).reverse])
      encodeBipartiteInput (encList (encList encUnary)) := by
  have hm := poly_m
  have hn := poly_n
  polytime

private theorem poly_w0 :
    ComputableInPolyTime (fun I : BipartiteGraphInput ↦
      (fastOrderV1 I).tail.reverse ++ ((fastNonNbrs I).map (fun j ↦ I.m + j)) ++
        [fastC1 I] ++ ((fastNbrs I).map (fun j ↦ I.m + j)))
      encodeBipartiteInput (encList encUnary) := by
  have hm := poly_m
  have hc1 := poly_fastC1
  have hov1 := poly_fastOrderV1
  have hnn := poly_fastNonNbrs
  have hnb := poly_fastNbrs
  polytime

private theorem poly_middleCond :
    ComputableInPolyTime (fun p : BipartiteGraphInput × ℕ ↦
      (fastV2List p.1).reverse.any (fun j ↦ !(p.1.adjBit p.2 j)))
      (encPair encodeBipartiteInput encUnary) encBool := by
  have hv2 := poly_fastV2List
  have hadj := poly_adjBit
  polytime

private theorem poly_middleThen :
    ComputableInPolyTime (fun p : BipartiteGraphInput × ℕ ↦
      [(fastOrderV1 p.1).filter (fun x ↦ !(x == p.2)) ++
        (((fastV2List p.1).reverse.filter fun j ↦ !(p.1.adjBit p.2 j)).map
          (fun j ↦ p.1.m + j)) ++ [p.2] ++
        (((fastV2List p.1).reverse.filter fun j ↦ p.1.adjBit p.2 j).map
          (fun j ↦ p.1.m + j))])
      (encPair encodeBipartiteInput encUnary) (encList (encList encUnary)) := by
  have hm := poly_m
  have hov1 := poly_fastOrderV1
  have hv2 := poly_fastV2List
  have hadj := poly_adjBit
  polytime

private theorem poly_middleBody :
    ComputableInPolyTime (fun p : BipartiteGraphInput × ℕ ↦
      if (fastV2List p.1).reverse.any (fun j ↦ !(p.1.adjBit p.2 j)) then
        [(fastOrderV1 p.1).filter (fun x ↦ !(x == p.2)) ++
          (((fastV2List p.1).reverse.filter fun j ↦ !(p.1.adjBit p.2 j)).map
            (fun j ↦ p.1.m + j)) ++ [p.2] ++
          (((fastV2List p.1).reverse.filter fun j ↦ p.1.adjBit p.2 j).map
            (fun j ↦ p.1.m + j))]
      else [])
      (encPair encodeBipartiteInput encUnary) (encList (encList encUnary)) :=
  ComputableInPolyTime.ite poly_middleCond poly_middleThen (ComputableInPolyTime.const [])

private theorem poly_middle :
    ComputableInPolyTime (fun I : BipartiteGraphInput ↦
      (fastOrderV1 I).tail.flatMap fun a ↦
        if (fastV2List I).reverse.any (fun j ↦ !(I.adjBit a j)) then
          [(fastOrderV1 I).filter (fun x ↦ !(x == a)) ++
            (((fastV2List I).reverse.filter fun j ↦ !(I.adjBit a j)).map
              (fun j ↦ I.m + j)) ++ [a] ++
            (((fastV2List I).reverse.filter fun j ↦ I.adjBit a j).map
              (fun j ↦ I.m + j))]
        else [])
      encodeBipartiteInput (encList (encList encUnary)) :=
  ComputableInPolyTime.flatMapWithInput
    ((ComputableInPolyTime.listTail encUnary).comp poly_fastOrderV1) poly_middleBody

private theorem poly_univCond :
    ComputableInPolyTime (fun I : BipartiteGraphInput ↦
      (fastOrderV1 I).any (fun a ↦ (fastV2List I).all fun j ↦ I.adjBit a j))
      encodeBipartiteInput encBool := by
  have hov1 := poly_fastOrderV1
  have hv2 := poly_fastV2List
  have hadj := poly_adjBit
  polytime

private theorem poly_univThen :
    ComputableInPolyTime (fun I : BipartiteGraphInput ↦
      [fastOrderV1 I ++ (fastOrderV2 I).reverse])
      encodeBipartiteInput (encList (encList encUnary)) := by
  have hov1 := poly_fastOrderV1
  have hov2 := poly_fastOrderV2
  polytime

private theorem poly_univ :
    ComputableInPolyTime (fun I : BipartiteGraphInput ↦
      if (fastOrderV1 I).any (fun a ↦ (fastV2List I).all fun j ↦ I.adjBit a j) then
        [fastOrderV1 I ++ (fastOrderV2 I).reverse]
      else [])
      encodeBipartiteInput (encList (encList encUnary)) :=
  ComputableInPolyTime.ite poly_univCond poly_univThen (ComputableInPolyTime.const [])

private theorem poly_notCompleteCase :
    ComputableInPolyTime (fun I : BipartiteGraphInput ↦
      ((fastOrderV1 I).tail.reverse ++ ((fastNonNbrs I).map (fun j ↦ I.m + j)) ++
        [fastC1 I] ++ ((fastNbrs I).map (fun j ↦ I.m + j))) ::
      ((fastOrderV1 I).tail.flatMap fun a ↦
        if (fastV2List I).reverse.any (fun j ↦ !(I.adjBit a j)) then
          [(fastOrderV1 I).filter (fun x ↦ !(x == a)) ++
            (((fastV2List I).reverse.filter fun j ↦ !(I.adjBit a j)).map
              (fun j ↦ I.m + j)) ++ [a] ++
            (((fastV2List I).reverse.filter fun j ↦ I.adjBit a j).map
              (fun j ↦ I.m + j))]
        else []) ++
      (if (fastOrderV1 I).any (fun a ↦ (fastV2List I).all fun j ↦ I.adjBit a j) then
        [fastOrderV1 I ++ (fastOrderV2 I).reverse]
      else []))
      encodeBipartiteInput (encList (encList encUnary)) :=
  (ComputableInPolyTime.cons (encList encUnary)).comp
    (poly_w0.prod ((ComputableInPolyTime.listAppend (encList encUnary)).comp
      (poly_middle.prod poly_univ)))

/-- `fastRelabelingPerms` is computable in deterministic multi-tape Turing-machine polynomial time
relative to `encodeBipartiteInput`, formalizing the polynomial-time claim of the Abstract and
Section 3.1 Remark 4 of `arXiv:2109.03458v1`. -/
theorem computableInPolyTime_fastRelabelingPerms :
    ComputableInPolyTime fastRelabelingPerms encodeBipartiteInput
      (encList (encList encUnary)) := by
  have h_eq : fastRelabelingPerms = fun I ↦
      if I.isComplete then
        [List.range (I.m + I.n),
         (List.range I.m).reverse ++ ((List.range I.n).map (fun j ↦ I.m + j)).reverse]
      else
        ((fastOrderV1 I).tail.reverse ++ ((fastNonNbrs I).map (fun j ↦ I.m + j)) ++
          [fastC1 I] ++ ((fastNbrs I).map (fun j ↦ I.m + j))) ::
        ((fastOrderV1 I).tail.flatMap fun a ↦
          if (fastV2List I).reverse.any (fun j ↦ !(I.adjBit a j)) then
            [(fastOrderV1 I).filter (fun x ↦ !(x == a)) ++
              (((fastV2List I).reverse.filter fun j ↦ !(I.adjBit a j)).map
                (fun j ↦ I.m + j)) ++ [a] ++
              (((fastV2List I).reverse.filter fun j ↦ I.adjBit a j).map
                (fun j ↦ I.m + j))]
          else []) ++
        (if (fastOrderV1 I).any (fun a ↦ (fastV2List I).all fun j ↦ I.adjBit a j) then
          [fastOrderV1 I ++ (fastOrderV2 I).reverse]
        else []) := by
    funext I
    by_cases hc : I.isComplete
    · simp [fastRelabelingPerms_of_complete I hc, hc]
    · have hnc : I.isComplete = false := Bool.eq_false_iff.mpr hc
      simp [fastRelabelingPerms_of_not_complete I hnc, hnc]
  rw [h_eq]
  exact ComputableInPolyTime.ite poly_isComplete poly_completeCase poly_notCompleteCase

/-- `fastRelabelingWord` is computable in deterministic multi-tape Turing-machine polynomial time
relative to `encodeBipartiteInput`. -/
theorem computableInPolyTime_fastRelabelingWord :
    ComputableInPolyTime fastRelabelingWord encodeBipartiteInput (encList encUnary) :=
  (ComputableInPolyTime.flatten encUnary).comp computableInPolyTime_fastRelabelingPerms

end TuringMachinePolyTime

end Papers.arxiv_2109_03458
