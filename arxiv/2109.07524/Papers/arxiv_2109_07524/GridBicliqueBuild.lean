module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Anil Maheshwari,
   Michiel Smid, "Exact and Approximation Algorithms for Many-To-Many Point Matching in the
   Plane", arXiv:2109.07524, https://arxiv.org/abs/2109.07524. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_07524.MatchDSBase
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithmic `AVLTree`-Based Dyadic-Grid Bi-Clique Builder (`arXiv:2109.07524`, §6.1 / Theorem 3)

Constructs the bounded-aspect-ratio dyadic-grid bi-clique instance `gridBicliqueInstance`
algorithmically using verified `Cslib.DataStructure.AVLTree` dictionaries (`O(q² n log² n)`
across all `L + 1` dyadic scales) and proves full equivalence with `gridBicliqueInstance`
(`.graph`, `.cost`, `.coverSize`, `.wMax`, soundness, and `(1 + 2/q)`-approximation) together
with the exact `AVLTree` visit bound `gridBuildVisits`.
-/

public section

namespace Papers.arxiv_2109_07524

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.DataStructure

section AVLGridHelpers

/-- Lexicographic key `((cell_x, cell_y), id)` for grouping planar points by grid cell and
indexing occupied target cells inside an `AVLTree`. -/
abbrev CellPointKey := (ℤ ×ₗ ℤ) ×ₗ ℕ

/-- Inorder traversal of an `AVLTree` (visits each stored node exactly once). -/
def avlToList {α : Type*} : AVLTree α → List α
  | .nil => []
  | .node a _ l r => avlToList l ++ a :: avlToList r

theorem mem_avlToList {α : Type*} [LinearOrder α] (t : AVLTree α) (x : α) :
    x ∈ avlToList t ↔ x ∈ t.elements := by
  induction t with
  | nil => simp [avlToList]
  | node a _ l r ihl ihr =>
    simp only [avlToList, List.mem_append, List.mem_cons, AVLTree.elements_node,
      Finset.mem_insert, Finset.mem_union, ihl, ihr]
    tauto

theorem length_avlToList {α : Type*} (t : AVLTree α) :
    (avlToList t).length = t.numNodes := by
  induction t with
  | nil => rfl
  | node a h l r ihl ihr =>
    simp only [avlToList, List.length_append, List.length_cons, AVLTree.numNodes_node, ihl, ihr]
    omega

theorem length_avlToList_eq_card {α : Type*} [LinearOrder α] {t : AVLTree α} (ht : t.Ordered) :
    (avlToList t).length = t.elements.card := by
  rw [length_avlToList, AVLTree.card_elements ht]

theorem pairwise_avlToList {α : Type*} [LinearOrder α] {t : AVLTree α} (ht : t.Ordered) :
    (avlToList t).Pairwise (· < ·) := by
  induction t with
  | nil => simp [avlToList]
  | node a h l r ihl ihr =>
    obtain ⟨hl, hr, hlt, hgt⟩ := ht
    have hli := ihl hl
    have hri := ihr hr
    rw [avlToList, List.pairwise_append]
    refine ⟨hli, List.pairwise_cons.mpr ⟨fun x hx => ?_, hri⟩, fun x hx y hy => ?_⟩
    · exact hgt x ((mem_avlToList r x).mp hx)
    · have hxa : x < a := hlt x ((mem_avlToList l x).mp hx)
      rcases List.mem_cons.mp hy with rfl | hyr
      · exact hxa
      · exact lt_trans hxa (hgt y ((mem_avlToList r y).mp hyr))

/-- Insert `(c, i)` into a cell-grouped list whose cells are strictly increasing. -/
def insertCellBucket (c : ℤ × ℤ) (i : ℕ) :
    List ((ℤ × ℤ) × List ℕ) → List ((ℤ × ℤ) × List ℕ)
  | [] => [(c, [i])]
  | (c', is) :: rest =>
    if c = c' then (c', i :: is) :: rest
    else (c, [i]) :: (c', is) :: rest

/-- Group a cell-sorted list of `CellPointKey`s into `(cell, pointIndices)` buckets in `O(n)`
linear time. -/
def groupByCell : List CellPointKey → List ((ℤ × ℤ) × List ℕ)
  | [] => []
  | x :: xs =>
    let p := ofLex x
    insertCellBucket (ofLex p.1) p.2 (groupByCell xs)

private theorem groupByCell_length_le (xs : List CellPointKey) :
    (groupByCell xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [groupByCell]
  | cons x xs ih =>
    dsimp only [groupByCell]
    cases h : groupByCell xs with
    | nil => simp [insertCellBucket]
    | cons hd tl =>
      rw [h] at ih
      dsimp only [insertCellBucket, List.length_cons] at ih ⊢
      split_ifs <;> simp only [List.length_cons] <;> omega

private theorem groupByCell_spec : ∀ xs : List CellPointKey,
    xs.Pairwise (· < ·) →
    (groupByCell xs).Pairwise (fun a b => toLex a.1 < toLex b.1) ∧
    (∀ b ∈ groupByCell xs, b.2 ≠ []) ∧
    (∀ c i, (∃ b ∈ groupByCell xs, b.1 = c ∧ i ∈ b.2) ↔ toLex (toLex c, i) ∈ xs) := by
  intro xs hpw
  induction xs with
  | nil =>
    simp [groupByCell]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpw
    obtain ⟨hpw1, hpw2, hpw3⟩ := ih hpw.2
    set p := ofLex x
    set c : ℤ × ℤ := ofLex p.1
    set idx : ℕ := p.2
    have hx_eq : x = toLex (toLex c, idx) := rfl
    have hle_rest : ∀ b ∈ groupByCell xs, toLex c ≤ toLex b.1 := by
      intro b hb
      have hne : b.2 ≠ [] := hpw2 b hb
      obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil b.2 hne
      have hj_xs : toLex (toLex b.1, j) ∈ xs := (hpw3 b.1 j).mp ⟨b, hb, rfl, hj⟩
      have hlt : x < toLex (toLex b.1, j) := hpw.1 _ hj_xs
      rw [hx_eq, Prod.Lex.lt_iff] at hlt
      rcases hlt with h1 | ⟨h1, _⟩
      · exact h1.le
      · exact h1.le
    dsimp only [groupByCell]
    change (insertCellBucket c idx (groupByCell xs)).Pairwise (fun a b => toLex a.1 < toLex b.1) ∧
      (∀ b ∈ insertCellBucket c idx (groupByCell xs), b.2 ≠ []) ∧
      (∀ c' i', (∃ b ∈ insertCellBucket c idx (groupByCell xs), b.1 = c' ∧ i' ∈ b.2) ↔
        toLex (toLex c', i') ∈ x :: xs)
    cases hg : groupByCell xs with
    | nil =>
      simp only [insertCellBucket, List.pairwise_singleton, true_and]
      refine ⟨fun b hb => by simp [List.mem_singleton.mp hb], fun c' i' => ?_⟩
      simp only [List.mem_cons]
      have hnone : ∀ y, y ∉ xs := by
        intro y hy
        have h := (hpw3 (ofLex (ofLex y).1) (ofLex y).2).mpr (by simpa using hy)
        rw [hg] at h
        simp at h
      constructor
      · rintro ⟨b, hb_mem, hb_c, hb_i⟩
        rcases hb_mem with rfl | hb_nil
        · rcases List.mem_singleton.mp hb_i with rfl
          exact Or.inl (by simp [← hb_c, hx_eq])
        · cases hb_nil
      · rintro (h | h)
        · have heq := congrArg ofLex h
          have hc' : c' = c := by
            have := congrArg (fun z => ofLex z.1) heq
            simpa using this
          have hi' : i' = idx := by
            have := congrArg Prod.snd heq
            simpa using this
          exact ⟨(c, [idx]), Or.inl rfl, hc'.symm, List.mem_singleton.mpr hi'⟩
        · exact absurd h (hnone _)
    | cons hd tl =>
      rcases hd with ⟨c', is'⟩
      have hhd_mem : (c', is') ∈ groupByCell xs := by rw [hg]; exact List.mem_cons_self
      rw [hg] at hpw1 hpw2
      rw [List.pairwise_cons] at hpw1
      dsimp only [insertCellBucket]
      by_cases hcc' : c = c'
      · simp only [hcc', ↓reduceIte, List.pairwise_cons]
        refine ⟨⟨fun b hb => by
          have := hpw1.1 b hb
          simpa using this, hpw1.2⟩, fun b hb => ?_, fun c0 i0 => ?_⟩
        · rcases List.mem_cons.mp hb with rfl | hb'
          · simp
          · exact hpw2 b (List.mem_cons_of_mem _ hb')
        · simp only [List.mem_cons]
          constructor
          · rintro ⟨b, rfl | hb', rfl, hi0⟩
            · rcases List.mem_cons.mp hi0 with rfl | hi0'
              · exact Or.inl (by simp [hx_eq, hcc'])
              · exact Or.inr ((hpw3 c' i0).mp ⟨(c', is'), hhd_mem, rfl, hi0'⟩)
            · exact Or.inr ((hpw3 b.1 i0).mp ⟨b, hg ▸ List.mem_cons_of_mem _ hb', rfl, hi0⟩)
          · rintro (h | h)
            · have heq := congrArg ofLex h
              have hc0 : c0 = c := by
                have := congrArg (fun z => ofLex z.1) heq
                simpa using this
              have hi0 : i0 = idx := by
                have := congrArg Prod.snd heq
                simpa using this
              rw [hcc'] at hc0
              exact ⟨(c', idx :: is'), Or.inl rfl, hc0.symm, by simp [hi0]⟩
            · obtain ⟨b, hb, rfl, hi0⟩ := (hpw3 c0 i0).mpr h
              rw [hg] at hb
              rcases List.mem_cons.mp hb with rfl | hb'
              · exact ⟨(c', idx :: is'), Or.inl rfl, rfl, List.mem_cons_of_mem _ hi0⟩
              · exact ⟨b, Or.inr hb', rfl, hi0⟩
      · have hlt_cc' : toLex c < toLex c' := by
          have hle := hle_rest (c', is') hhd_mem
          exact lt_of_le_of_ne hle (fun h => hcc' (congrArg ofLex h))
        simp only [hcc', ↓reduceIte, List.pairwise_cons]
        refine ⟨⟨fun b hb => ?_, hpw1.1, hpw1.2⟩, fun b hb => ?_, fun c0 i0 => ?_⟩
        · rcases List.mem_cons.mp hb with rfl | hb'
          · exact hlt_cc'
          · exact lt_trans hlt_cc' (hpw1.1 b hb')
        · rcases List.mem_cons.mp hb with rfl | hb'
          · simp
          · rcases List.mem_cons.mp hb' with rfl | hb''
            · exact hpw2 (c', is') List.mem_cons_self
            · exact hpw2 b (List.mem_cons_of_mem _ hb'')
        · simp only [List.mem_cons]
          constructor
          · rintro ⟨b, rfl | rfl | hb', rfl, hi0⟩
            · rw [List.mem_singleton.mp hi0]
              exact Or.inl hx_eq.symm
            · exact Or.inr ((hpw3 c' i0).mp ⟨(c', is'), hhd_mem, rfl, hi0⟩)
            · exact Or.inr ((hpw3 b.1 i0).mp ⟨b, hg ▸ List.mem_cons_of_mem _ hb', rfl, hi0⟩)
          · rintro (h | h)
            · have heq := congrArg ofLex h
              have hc0 : c0 = c := by
                have := congrArg (fun z => ofLex z.1) heq
                simpa using this
              have hi0 : i0 = idx := by
                have := congrArg Prod.snd heq
                simpa using this
              exact ⟨(c, [idx]), Or.inl rfl, hc0.symm, by simp [hi0]⟩
            · obtain ⟨b, hb, rfl, hi0⟩ := (hpw3 c0 i0).mpr h
              rw [hg] at hb
              rcases List.mem_cons.mp hb with rfl | hb'
              · exact ⟨(c', is'), Or.inr (Or.inl rfl), rfl, hi0⟩
              · exact ⟨b, Or.inr (Or.inr hb'), rfl, hi0⟩

/-- Convert a list of natural-number vertex indices into a `Finset (Fin m)`. -/
def listToFinFinset (m : ℕ) : List ℕ → Finset (Fin m)
  | [] => ∅
  | i :: is =>
    if hi : i < m then insert ⟨i, hi⟩ (listToFinFinset m is) else listToFinFinset m is

theorem mem_listToFinFinset (m : ℕ) (is : List ℕ) (u : Fin m) :
    u ∈ listToFinFinset m is ↔ u.val ∈ is := by
  induction is with
  | nil => simp [listToFinFinset]
  | cons i is ih =>
    dsimp only [listToFinFinset]
    split_ifs with hi
    · simp only [Finset.mem_insert, List.mem_cons, Fin.ext_iff, ih]
    · simp only [List.mem_cons, ih]
      exact ⟨Or.inr, fun h => h.elim (fun he => absurd (he ▸ u.isLt) hi) id⟩

/-- Build `1`-based `CellPointKey`s indexing `tBuckets` into an `Array`. -/
def indexBucketKeys : ℕ → List ((ℤ × ℤ) × List ℕ) → List CellPointKey
  | _, [] => []
  | idx, (c, _) :: rest => toLex (toLex c, idx + 1) :: indexBucketKeys (idx + 1) rest

private theorem length_indexBucketKeys (idx : ℕ) (bs : List ((ℤ × ℤ) × List ℕ)) :
    (indexBucketKeys idx bs).length = bs.length := by
  induction bs generalizing idx with
  | nil => simp [indexBucketKeys]
  | cons _ _ ih => simp [indexBucketKeys, ih]

private theorem mem_indexBucketKeys_iff : ∀ (idx : ℕ) (bs : List ((ℤ × ℤ) × List ℕ))
    (c : ℤ × ℤ) (m : ℕ),
    toLex (toLex c, m) ∈ indexBucketKeys idx bs ↔
      ∃ (k : ℕ) (hk : k < bs.length), bs[k].1 = c ∧ m = idx + k + 1 := by
  intro idx bs
  induction bs generalizing idx with
  | nil => simp [indexBucketKeys]
  | cons b rest ih =>
    intro c m
    simp only [indexBucketKeys, List.mem_cons]
    constructor
    · rintro (h | h)
      · have heq := congrArg ofLex h
        have hc : c = b.1 := by
          have := congrArg (fun z => ofLex z.1) heq
          simpa using this
        have hm : m = idx + 1 := by
          have := congrArg Prod.snd heq
          simpa using this
        exact ⟨0, by simp, hc.symm, by omega⟩
      · obtain ⟨k, hk, hbc, hmk⟩ := (ih (idx + 1) c m).mp h
        exact ⟨k + 1, by simpa using Nat.succ_lt_succ hk, hbc, by omega⟩
    · rintro ⟨k, hk, hbc, rfl⟩
      cases k with
      | zero =>
        left
        simp at hbc
        simp [hbc]
      | succ k' =>
        right
        refine (ih (idx + 1) c (idx + (k' + 1) + 1)).mpr ⟨k', ?_, ?_, by omega⟩
        · simpa using Nat.lt_of_succ_lt_succ hk
        · simpa using hbc

/-- Look up cell `c` in `tBucketTree` using `AVLTree.successor` on sentinel `(c, 0)`. -/
def avlFindCell (c : ℤ × ℤ) (t : AVLTree CellPointKey) : Option ℕ × ℕ :=
  let visits := AVLTree.successorVisits (toLex (toLex c, 0)) t + 1
  match AVLTree.successor (toLex (toLex c, 0)) t with
  | none => (none, visits)
  | some kv =>
    if (ofLex kv).1 = toLex c then (some (ofLex kv).2, visits) else (none, visits)

theorem avlFindCell_visits_le (c : ℤ × ℤ) {t : AVLTree CellPointKey} (ht : t.Valid) :
    (avlFindCell c t).2 ≤ 2 * Nat.log 2 (t.elements.card + 1) + 1 := by
  have h1 := AVLTree.successorVisits_le_cachedHeight ht.heightConsistent (toLex (toLex c, 0))
  have h2 := ht.cachedHeight_le_two_mul_log
  dsimp only [avlFindCell]
  split
  · omega
  · split_ifs <;> omega

theorem avlFindCell_some {c : ℤ × ℤ} {t : AVLTree CellPointKey} (ht : t.Ordered) {m : ℕ}
    (h : (avlFindCell c t).1 = some m) :
    toLex (toLex c, m) ∈ t.elements := by
  have hspec := AVLTree.successor_spec ht (toLex (toLex c, 0))
  dsimp only [avlFindCell] at h
  cases hs : AVLTree.successor (toLex (toLex c, 0)) t with
  | none => simp [hs] at h
  | some kv =>
    rw [hs] at h hspec
    dsimp only at h
    split_ifs at h with heq
    simp only [Option.some.injEq] at h
    have hmem : kv ∈ t.elements := (Finset.mem_filter.mp hspec.1).1
    have hkv : kv = toLex (toLex c, m) := by
      apply ofLex.injective
      ext
      · simpa using heq
      · simpa using h
    rwa [← hkv]

theorem avlFindCell_none {c : ℤ × ℤ} {t : AVLTree CellPointKey} (ht : t.Ordered)
    (hpos : ∀ x ∈ t.elements, 0 < (ofLex x).2)
    (h : (avlFindCell c t).1 = none) :
    ∀ x ∈ t.elements, (ofLex x).1 ≠ toLex c := by
  intro x hx hxt
  have hlt : toLex (toLex c, 0) < x := by
    rw [Prod.Lex.lt_iff]
    right
    exact ⟨hxt.symm, hpos x hx⟩
  have hx_filt : x ∈ t.elements.filter (toLex (toLex c, 0) < ·) :=
    Finset.mem_filter.mpr ⟨hx, hlt⟩
  have hspec := AVLTree.successor_spec ht (toLex (toLex c, 0))
  dsimp only [avlFindCell] at h
  cases hs : AVLTree.successor (toLex (toLex c, 0)) t with
  | none =>
    rw [hs] at hspec
    dsimp only [OrderedSet.LeastResult] at hspec
    rw [hspec] at hx_filt
    exact Finset.notMem_empty _ hx_filt
  | some kv =>
    rw [hs] at h hspec
    dsimp only at h
    have hkv_lt : toLex (toLex c, 0) < kv := (Finset.mem_filter.mp hspec.1).2
    have hkv_le : kv ≤ x := hspec.2 x hx_filt
    have hge : toLex c ≤ (ofLex kv).1 := by
      rw [Prod.Lex.lt_iff] at hkv_lt
      simp only [ofLex_toLex] at hkv_lt
      rcases hkv_lt with h1 | ⟨h1, _⟩ <;> exact h1.le
    have hle : (ofLex kv).1 ≤ toLex c := by
      rw [Prod.Lex.le_iff] at hkv_le
      rcases hkv_le with h1 | ⟨h1, _⟩
      · exact h1.le.trans_eq hxt
      · rw [h1, hxt]
    have heq : (ofLex kv).1 = toLex c := le_antisymm hle hge
    simp [heq] at h

/-- Enumerate integer offsets `(dx, dy) ∈ [-12 q, 12 q]²` as a duplicate-free list. -/
def offsetList (q : ℕ) : List (ℤ × ℤ) :=
  (List.range (24 * q + 1)).flatMap fun (i : ℕ) =>
    (List.range (24 * q + 1)).map fun (j : ℕ) =>
      ((i : ℤ) - 12 * (q : ℤ), (j : ℤ) - 12 * (q : ℤ))

theorem length_offsetList (q : ℕ) : (offsetList q).length = (24 * q + 1) ^ 2 := by
  dsimp only [offsetList]
  rw [List.length_flatMap]
  have hmap : ((List.range (24 * q + 1)).map fun (i : ℕ) =>
      ((List.range (24 * q + 1)).map fun (j : ℕ) =>
        ((i : ℤ) - 12 * (q : ℤ), (j : ℤ) - 12 * (q : ℤ))).length) =
      List.replicate (24 * q + 1) (24 * q + 1) := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp, ?_⟩
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    simp
  rw [hmap, List.sum_replicate, smul_eq_mul]
  ring

theorem mem_offsetList_iff (q : ℕ) (d : ℤ × ℤ) :
    d ∈ offsetList q ↔ d ∈ offsetBox q := by
  rw [mem_offsetBox_iff, offsetList, List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, hj⟩
    rw [List.mem_map] at hj
    rcases hj with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hi hj
    have hi' : (i : ℤ) ≤ 24 * (q : ℤ) := by exact_mod_cast Nat.le_of_lt_succ hi
    have hj' : (j : ℤ) ≤ 24 * (q : ℤ) := by exact_mod_cast Nat.le_of_lt_succ hj
    have hq0 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
    have hi0 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i
    have hj0 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
    constructor <;> rw [abs_le] <;> omega
  · rintro ⟨hd1, hd2⟩
    rw [abs_le] at hd1 hd2
    have h1_nn : 0 ≤ d.1 + 12 * (q : ℤ) := by omega
    have h2_nn : 0 ≤ d.2 + 12 * (q : ℤ) := by omega
    refine ⟨(d.1 + 12 * (q : ℤ)).toNat,
      List.mem_range.mpr ((Int.toNat_lt h1_nn).mpr (by omega)), ?_⟩
    rw [List.mem_map]
    refine ⟨(d.2 + 12 * (q : ℤ)).toNat,
      List.mem_range.mpr ((Int.toNat_lt h2_nn).mpr (by omega)), ?_⟩
    ext <;> dsimp only <;> omega

theorem nodup_offsetList (q : ℕ) : (offsetList q).Nodup := by
  have hfin : (offsetList q).toFinset = offsetBox q := by
    ext d; simp [mem_offsetList_iff]
  have hlen : (offsetList q).dedup.length = (offsetList q).length := by
    rw [← List.card_toFinset, hfin, card_offsetBox, length_offsetList]
  have heq : (offsetList q).dedup = offsetList q := (List.dedup_sublist _).eq_of_length hlen
  rw [← heq]
  exact List.nodup_dedup _

end AVLGridHelpers

section AlgorithmicBuilder

variable {nS nT : ℕ}

/-- Probe all `(dx, dy) ∈ offsetList q` from a single occupied source cell `(c₁, P)`, looking up
`c₂ = (c₁.1 - dx, c₁.2 - dy)` in `tBucketTree` and returning `(cellPairs, totalQueryVisits)`. -/
noncomputable def probeCellOffsets {nS nT : ℕ} (c₁ : ℤ × ℤ) (P : Finset (Fin nS))
    (tBucketTree : AVLTree CellPointKey) (tArr : Array (Finset (Fin nT)))
    (α : ℝ) (q k : ℕ) : List (ℤ × ℤ) → List ((ℤ × ℤ) × (ℤ × ℤ) × Biclique nS nT) × ℕ
  | [] => ([], 0)
  | d :: ds =>
    let c₂ : ℤ × ℤ := (c₁.1 - d.1, c₁.2 - d.2)
    let qr := avlFindCell c₂ tBucketTree
    let rest := probeCellOffsets c₁ P tBucketTree tArr α q k ds
    let vis := qr.2 + rest.2
    match qr.1 with
    | none => (rest.1, vis)
    | some m =>
      if hm : m - 1 < tArr.size then
        let Q := tArr[m - 1]
        let δ := gridDelta α q k
        let w := max 1 (Nat.ceil (α * dist (gridCenter δ c₁) (gridCenter δ c₂) +
          (2 : ℝ) ^ k / (2 * (q : ℝ))))
        let b : Biclique nS nT := ⟨P, Q, w, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩
        ((c₁, c₂, b) :: rest.1, vis)
      else
        (rest.1, vis)

/-- Probe all occupied source cells in `sBuckets` against `tBucketTree`. -/
noncomputable def probeAllCells {nS nT : ℕ} (sBuckets : List ((ℤ × ℤ) × List ℕ))
    (tBucketTree : AVLTree CellPointKey) (tArr : Array (Finset (Fin nT)))
    (α : ℝ) (q k : ℕ) : List ((ℤ × ℤ) × (ℤ × ℤ) × Biclique nS nT) × ℕ :=
  match sBuckets with
  | [] => ([], 0)
  | (c₁, us) :: rest =>
    let P := listToFinFinset nS us
    let r1 := probeCellOffsets c₁ P tBucketTree tArr α q k (offsetList q)
    let r2 := probeAllCells rest tBucketTree tArr α q k
    (r1.1 ++ r2.1, r1.2 + r2.2)

/-- Algorithmic `AVLTree`-based single-scale dyadic-grid bi-clique builder, returning
`(bicliques, exactVisits)`. -/
noncomputable def scaleBicliquesAVL (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (α : ℝ) (q k : ℕ) : List (Biclique nS nT) × ℕ :=
  let δ := gridDelta α q k
  let sKeys := (List.finRange nS).map fun u => (toLex (toLex (gridCell δ (s u)), u.val) :
    CellPointKey)
  let sBuild := avlInsertMany sKeys .nil
  let sList := avlToList sBuild.1
  let sBuckets := groupByCell sList
  let tKeys := (List.finRange nT).map fun v => (toLex (toLex (gridCell δ (t v)), v.val) :
    CellPointKey)
  let tBuild := avlInsertMany tKeys .nil
  let tList := avlToList tBuild.1
  let tBuckets := groupByCell tList
  let tArr := (tBuckets.map fun p => listToFinFinset nT p.2).toArray
  let tbBuild := avlInsertMany (indexBucketKeys 0 tBuckets) .nil
  let probed := probeAllCells sBuckets tbBuild.1 tArr α q k
  let totalVisits :=
    sBuild.2 + sList.length + tBuild.2 + tList.length + tbBuild.2 + probed.2
  (probed.1.map fun x => x.2.2, totalVisits)

private theorem probeCellOffsets_spec {nS nT : ℕ} (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (α : ℝ) (q k : ℕ) (c₁ : ℤ × ℤ) (P : Finset (Fin nS))
    {tBucketTree : AVLTree CellPointKey} (htValid : tBucketTree.Valid)
    {tArr : Array (Finset (Fin nT))} {tBuckets : List ((ℤ × ℤ) × List ℕ)}
    (htArr : tArr = (tBuckets.map fun p => listToFinFinset nT p.2).toArray)
    (htTree : tBucketTree.elements = (indexBucketKeys 0 tBuckets).toFinset)
    (htBuckets_pw : tBuckets.Pairwise (fun a b => toLex a.1 < toLex b.1))
    (htBuckets_spec : ∀ v : Fin nT, ∀ c, gridCell (gridDelta α q k) (t v) = c ↔
      ∃ b ∈ tBuckets, b.1 = c ∧ v.val ∈ b.2)
    (htBuckets_props : ∀ b ∈ tBuckets, b.2 ≠ [] ∧ ∀ i ∈ b.2, i < nT)
    (_hP : P = Finset.univ.filter fun u => gridCell (gridDelta α q k) (s u) = c₁)
    (ds : List (ℤ × ℤ)) :
    let res := probeCellOffsets c₁ P tBucketTree tArr α q k ds
    (∀ x ∈ res.1, x.1 = c₁ ∧
      (∃ d ∈ ds, x.2.1 = (c₁.1 - d.1, c₁.2 - d.2)) ∧
      (∃ v : Fin nT, gridCell (gridDelta α q k) (t v) = x.2.1) ∧
      x.2.2 = ⟨P, Finset.univ.filter fun v => gridCell (gridDelta α q k) (t v) = x.2.1,
        max 1 (Nat.ceil (α * dist (gridCenter (gridDelta α q k) c₁)
          (gridCenter (gridDelta α q k) x.2.1) + (2 : ℝ) ^ k / (2 * (q : ℝ)))),
        lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩) ∧
    (∀ d ∈ ds, (∃ v : Fin nT, gridCell (gridDelta α q k) (t v) = (c₁.1 - d.1, c₁.2 - d.2)) →
      ∃ x ∈ res.1, x.1 = c₁ ∧ x.2.1 = (c₁.1 - d.1, c₁.2 - d.2)) ∧
    (ds.Nodup → (res.1.map fun x => (x.1, x.2.1)).Nodup) ∧
    res.2 ≤ ds.length * (2 * Nat.log 2 (tBucketTree.elements.card + 1) + 1) := by
  have hpos_tb : ∀ y ∈ tBucketTree.elements, 0 < (ofLex y).2 := by
    intro y hy
    rw [htTree, List.mem_toFinset] at hy
    obtain ⟨j, _, _, hm⟩ :=
      (mem_indexBucketKeys_iff 0 tBuckets (ofLex (ofLex y).1) (ofLex y).2).mp
        (by simpa using hy)
    simp only [hm]
    omega
  have htArr_size : tArr.size = tBuckets.length := by
    simp [htArr]
  have htArr_get : ∀ (j : ℕ) (hj : j < tArr.size),
      tArr[j] = listToFinFinset nT (tBuckets[j]'(by omega)).2 := by
    intro j hj
    simp [htArr]
  have htBuckets_nodup : (tBuckets.map Prod.fst).Nodup := by
    have hpw_fst : (tBuckets.map Prod.fst).Pairwise (fun a b => toLex a < toLex b) :=
      List.pairwise_map.mpr htBuckets_pw
    exact hpw_fst.imp (fun {a b} h heq => ne_of_lt h (congrArg toLex heq))
  induction ds with
  | nil =>
    simp [probeCellOffsets]
  | cons d ds ih =>
    dsimp only [probeCellOffsets]
    set c₂ : ℤ × ℤ := (c₁.1 - d.1, c₁.2 - d.2)
    set qr := avlFindCell c₂ tBucketTree
    set rest := probeCellOffsets c₁ P tBucketTree tArr α q k ds
    have hvis_q : qr.2 ≤ 2 * Nat.log 2 (tBucketTree.elements.card + 1) + 1 :=
      avlFindCell_visits_le c₂ htValid
    have ih1 := ih.1
    have ih2 := ih.2.1
    have ih3 := ih.2.2.1
    have ih4 := ih.2.2.2
    cases hqr : qr.1 with
    | none =>
      have hnone := avlFindCell_none htValid.ordered hpos_tb hqr
      have hc₂_absent : ¬ ∃ v : Fin nT, gridCell (gridDelta α q k) (t v) = c₂ := by
        rintro ⟨v, hv⟩
        obtain ⟨b, hb, hbc, _⟩ := (htBuckets_spec v c₂).mp hv
        obtain ⟨j, hj, hb_eq⟩ := List.mem_iff_getElem.mp hb
        have hjc : tBuckets[j].1 = c₂ := hb_eq.symm ▸ hbc
        have hmem : toLex (toLex tBuckets[j].1, j + 1) ∈ tBucketTree.elements := by
          rw [htTree, List.mem_toFinset]
          exact (mem_indexBucketKeys_iff 0 tBuckets tBuckets[j].1 (j + 1)).mpr
            ⟨j, hj, rfl, by omega⟩
        exact hnone _ hmem (by simp [hjc])
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨hx1, ⟨d', hd', hx2⟩, hv, hb⟩ := ih1 x hx
        exact ⟨hx1, ⟨d', List.mem_cons_of_mem d hd', hx2⟩, hv, hb⟩
      · intro d' hd' hv'
        rcases List.mem_cons.mp hd' with rfl | hd''
        · exact absurd hv' hc₂_absent
        · exact ih2 d' hd'' hv'
      · intro hnd
        exact ih3 (List.nodup_cons.mp hnd).2
      · simp only [List.length_cons]
        calc qr.2 + rest.2
            ≤ (2 * Nat.log 2 (tBucketTree.elements.card + 1) + 1) +
              ds.length * (2 * Nat.log 2 (tBucketTree.elements.card + 1) + 1) :=
              Nat.add_le_add hvis_q ih4
          _ = (ds.length + 1) * (2 * Nat.log 2 (tBucketTree.elements.card + 1) + 1) := by ring
    | some m =>
      have hmem_tb : toLex (toLex c₂, m) ∈ tBucketTree.elements :=
        avlFindCell_some htValid.ordered hqr
      rw [htTree, List.mem_toFinset] at hmem_tb
      obtain ⟨j, hj, hjc, hjm⟩ := (mem_indexBucketKeys_iff 0 tBuckets c₂ m).mp hmem_tb
      have hm_lt : m - 1 < tArr.size := by rw [htArr_size]; omega
      have hmj : m - 1 = j := by omega
      simp only [hm_lt, ↓reduceDIte]
      have hQ_eq : tArr[m - 1] =
          Finset.univ.filter fun v => gridCell (gridDelta α q k) (t v) = c₂ := by
        rw [htArr_get (m - 1) hm_lt]
        ext v
        rw [mem_listToFinFinset, Finset.mem_filter, htBuckets_spec v c₂]
        constructor
        · intro hv
          refine ⟨Finset.mem_univ v, tBuckets[m - 1]'(by omega), List.getElem_mem _, ?_, hv⟩
          simpa [hmj] using hjc
        · rintro ⟨_, b, hb, hbc, hvb⟩
          obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hb
          have hjj' : j = j' := by
            have hget : (tBuckets.map Prod.fst)[j]'(by simp [hj]) =
                (tBuckets.map Prod.fst)[j']'(by simp [hj']) := by
              simp [hjc, hbc]
            exact htBuckets_nodup.getElem_inj_iff.mp hget
          simpa [hmj, hjj'] using hvb
      have hv_exists : ∃ v : Fin nT, gridCell (gridDelta α q k) (t v) = c₂ := by
        obtain ⟨hb_ne, hb_lt⟩ := htBuckets_props tBuckets[j] (List.getElem_mem hj)
        obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil tBuckets[j].2 hb_ne
        have hi_lt : i < nT := hb_lt i hi
        exact ⟨⟨i, hi_lt⟩, (htBuckets_spec ⟨i, hi_lt⟩ c₂).mpr
          ⟨tBuckets[j], List.getElem_mem hj, hjc, hi⟩⟩
      let δ := gridDelta α q k
      let w := max 1 (Nat.ceil (α * dist (gridCenter δ c₁) (gridCenter δ c₂) +
        (2 : ℝ) ^ k / (2 * (q : ℝ))))
      let b : Biclique nS nT :=
        ⟨P, tArr[m - 1], w, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx_rest
        · refine ⟨rfl, ⟨d, List.mem_cons_self, rfl⟩, hv_exists, ?_⟩
          simp only [hQ_eq]
          rfl
        · obtain ⟨hx1, ⟨d', hd', hx2⟩, hv, hb⟩ := ih1 x hx_rest
          exact ⟨hx1, ⟨d', List.mem_cons_of_mem d hd', hx2⟩, hv, hb⟩
      · intro d' hd' hv'
        rcases List.mem_cons.mp hd' with rfl | hd''
        · exact ⟨(c₁, c₂, b), List.mem_cons_self, rfl, rfl⟩
        · obtain ⟨x, hx, hx1, hx2⟩ := ih2 d' hd'' hv'
          exact ⟨x, List.mem_cons_of_mem _ hx, hx1, hx2⟩
      · intro hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih3 (List.nodup_cons.mp hnd).2⟩
        intro hmem_map
        obtain ⟨x, hx, hxeq⟩ := List.mem_map.mp hmem_map
        obtain ⟨d', hd', hx2⟩ := (ih1 x hx).2.1
        have hce : c₂ = x.2.1 := congrArg Prod.snd hxeq.symm
        have hd_eq : d' = d := by
          have h1 : c₁.1 - d'.1 = c₁.1 - d.1 := by
            simpa [c₂, hx2] using congrArg Prod.fst hce.symm
          have h2 : c₁.2 - d'.2 = c₁.2 - d.2 := by
            simpa [c₂, hx2] using congrArg Prod.snd hce.symm
          ext <;> omega
        exact (List.nodup_cons.mp hnd).1 (hd_eq ▸ hd')
      · simp only [List.length_cons]
        calc qr.2 + rest.2
            ≤ (2 * Nat.log 2 (tBucketTree.elements.card + 1) + 1) +
              ds.length * (2 * Nat.log 2 (tBucketTree.elements.card + 1) + 1) :=
              Nat.add_le_add hvis_q ih4
          _ = (ds.length + 1) * (2 * Nat.log 2 (tBucketTree.elements.card + 1) + 1) := by ring

private theorem probeAllCells_spec {nS nT : ℕ} (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (α : ℝ) (q k : ℕ)
    {tBucketTree : AVLTree CellPointKey} (htValid : tBucketTree.Valid)
    {tArr : Array (Finset (Fin nT))} {tBuckets : List ((ℤ × ℤ) × List ℕ)}
    (htArr : tArr = (tBuckets.map fun p => listToFinFinset nT p.2).toArray)
    (htTree : tBucketTree.elements = (indexBucketKeys 0 tBuckets).toFinset)
    (htBuckets_pw : tBuckets.Pairwise (fun a b => toLex a.1 < toLex b.1))
    (htBuckets_spec : ∀ v : Fin nT, ∀ c, gridCell (gridDelta α q k) (t v) = c ↔
      ∃ b ∈ tBuckets, b.1 = c ∧ v.val ∈ b.2)
    (htBuckets_props : ∀ b ∈ tBuckets, b.2 ≠ [] ∧ ∀ i ∈ b.2, i < nT) :
    ∀ (sBuckets : List ((ℤ × ℤ) × List ℕ)),
      sBuckets.Pairwise (fun a b => toLex a.1 < toLex b.1) →
      (∀ u : Fin nS, ∀ b ∈ sBuckets, u.val ∈ b.2 ↔ gridCell (gridDelta α q k) (s u) = b.1) →
      let res := probeAllCells sBuckets tBucketTree tArr α q k
      (∀ x ∈ res.1,
        (∃ b ∈ sBuckets, b.1 = x.1) ∧
        (x.1.1 - x.2.1.1, x.1.2 - x.2.1.2) ∈ offsetBox q ∧
        (∃ v : Fin nT, gridCell (gridDelta α q k) (t v) = x.2.1) ∧
        x.2.2 =
          ⟨Finset.univ.filter fun u => gridCell (gridDelta α q k) (s u) = x.1,
           Finset.univ.filter fun v => gridCell (gridDelta α q k) (t v) = x.2.1,
           max 1 (Nat.ceil (α * dist (gridCenter (gridDelta α q k) x.1)
             (gridCenter (gridDelta α q k) x.2.1) + (2 : ℝ) ^ k / (2 * (q : ℝ)))),
           lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩) ∧
      (∀ b ∈ sBuckets, ∀ v : Fin nT,
        (b.1.1 - (gridCell (gridDelta α q k) (t v)).1,
         b.1.2 - (gridCell (gridDelta α q k) (t v)).2) ∈ offsetBox q →
        ∃ x ∈ res.1, x.1 = b.1 ∧ x.2.1 = gridCell (gridDelta α q k) (t v)) ∧
      (res.1.map fun x => (x.1, x.2.1)).Nodup ∧
      res.2 ≤ sBuckets.length * (24 * q + 1) ^ 2 *
        (2 * Nat.log 2 (tBucketTree.elements.card + 1) + 1) := by
  intro sBuckets hpw_s hmem_s
  induction sBuckets with
  | nil =>
    simp [probeAllCells]
  | cons hd rest ih =>
    rcases hd with ⟨c₁, us⟩
    rw [List.pairwise_cons] at hpw_s
    have hmem_rest : ∀ u : Fin nS, ∀ b ∈ rest,
        u.val ∈ b.2 ↔ gridCell (gridDelta α q k) (s u) = b.1 := fun u b hb =>
      hmem_s u b (List.mem_cons_of_mem _ hb)
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih hpw_s.2 hmem_rest
    have hP_eq : listToFinFinset nS us =
        Finset.univ.filter fun u => gridCell (gridDelta α q k) (s u) = c₁ := by
      ext u
      simp only [mem_listToFinFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hmem_s u (c₁, us) List.mem_cons_self
    have hpo := probeCellOffsets_spec s t α q k c₁ (listToFinFinset nS us) htValid htArr htTree
      htBuckets_pw htBuckets_spec htBuckets_props hP_eq (offsetList q)
    obtain ⟨hpo1, hpo2, hpo3, hpo4⟩ := hpo
    dsimp only [probeAllCells]
    set r1 := probeCellOffsets c₁ (listToFinFinset nS us) tBucketTree tArr α q k (offsetList q)
    set r2 := probeAllCells rest tBucketTree tArr α q k
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · obtain ⟨hx_c1, ⟨d, hd, hx_c2⟩, hv, hb⟩ := hpo1 x hx1
        have hoff : (x.1.1 - x.2.1.1, x.1.2 - x.2.1.2) ∈ offsetBox q := by
          have hd_eq : (x.1.1 - x.2.1.1, x.1.2 - x.2.1.2) = d := by
            ext <;> simp [hx_c1, hx_c2]
          rw [hd_eq]
          exact (mem_offsetList_iff q d).mp hd
        refine ⟨⟨(c₁, us), List.mem_cons_self, hx_c1.symm⟩, hoff, hv, ?_⟩
        rw [hb, hP_eq, hx_c1]
      · obtain ⟨⟨b, hb, hbx⟩, hoff, hv, hbic⟩ := ih1 x hx2
        exact ⟨⟨b, List.mem_cons_of_mem _ hb, hbx⟩, hoff, hv, hbic⟩
    · intro b hb v hv
      rcases List.mem_cons.mp hb with rfl | hb_rest
      · set d : ℤ × ℤ :=
          (c₁.1 - (gridCell (gridDelta α q k) (t v)).1,
           c₁.2 - (gridCell (gridDelta α q k) (t v)).2)
        have hd_mem : d ∈ offsetList q := (mem_offsetList_iff q d).mpr hv
        have hc2 : (c₁.1 - d.1, c₁.2 - d.2) = gridCell (gridDelta α q k) (t v) := by
          ext <;> simp [d]
        obtain ⟨x, hx, hx1, hx2⟩ := hpo2 d hd_mem ⟨v, hc2.symm⟩
        exact ⟨x, List.mem_append_left _ hx, hx1, hx2.trans hc2⟩
      · obtain ⟨x, hx, hx1, hx2⟩ := ih2 b hb_rest v hv
        exact ⟨x, List.mem_append_right _ hx, hx1, hx2⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨hpo3 (nodup_offsetList q), ih3, ?_⟩
      intro p hp1 q' hq2 hpq
      subst hpq
      obtain ⟨x1, hx1, rfl⟩ := List.mem_map.mp hp1
      obtain ⟨x2, hx2, heq⟩ := List.mem_map.mp hq2
      have h1 : x1.1 = c₁ := (hpo1 x1 hx1).1
      obtain ⟨b, hb, hb1⟩ := (ih1 x2 hx2).1
      have hbc : b.1 = c₁ := hb1.trans ((congrArg Prod.fst heq).trans h1)
      have hlt : toLex c₁ < toLex b.1 := hpw_s.1 b hb
      rw [hbc] at hlt
      exact lt_irrefl _ hlt
    · calc r1.2 + r2.2
          ≤ (offsetList q).length * (2 * Nat.log 2 (tBucketTree.elements.card + 1) + 1) +
            rest.length * (24 * q + 1) ^ 2 *
              (2 * Nat.log 2 (tBucketTree.elements.card + 1) + 1) := Nat.add_le_add hpo4 ih4
        _ = ((c₁, us) :: rest).length * (24 * q + 1) ^ 2 *
              (2 * Nat.log 2 (tBucketTree.elements.card + 1) + 1) := by
          rw [length_offsetList, List.length_cons]
          ring

private theorem groupByCell_keys_props {n : ℕ} {f : Fin n → ℤ × ℤ} :
    let keys := (List.finRange n).map fun u => (toLex (toLex (f u), u.val) : CellPointKey)
    let t := (avlInsertMany keys .nil).1
    let xs := avlToList t
    let bs := groupByCell xs
    bs.Pairwise (fun a b => toLex a.1 < toLex b.1) ∧
    (∀ b ∈ bs, b.2 ≠ [] ∧ ∀ i ∈ b.2, i < n) ∧
    (∀ (u : Fin n) (c : ℤ × ℤ), f u = c ↔ ∃ b ∈ bs, b.1 = c ∧ u.val ∈ b.2) ∧
    (∀ (u : Fin n) (b : (ℤ × ℤ) × List ℕ), b ∈ bs → (u.val ∈ b.2 ↔ f u = b.1)) ∧
    bs.length ≤ n := by
  intro keys t xs bs
  have htValid : t.Valid := valid_avlInsertMany keys AVLTree.valid_nil
  have hxs_pw : xs.Pairwise (· < ·) := pairwise_avlToList htValid.ordered
  have hxs_mem : ∀ y : CellPointKey, y ∈ xs ↔ y ∈ keys := by
    intro y
    rw [mem_avlToList, elements_avlInsertMany, AVLTree.elements_nil, Finset.empty_union,
      List.mem_toFinset]
  obtain ⟨hbs_pw, hbs_ne, hbs_spec⟩ := groupByCell_spec xs hxs_pw
  have hbs_lt : ∀ b ∈ bs, ∀ i ∈ b.2, i < n := by
    intro b hb i hi
    have hy : toLex (toLex b.1, i) ∈ keys :=
      (hxs_mem _).mp ((hbs_spec b.1 i).mp ⟨b, hb, rfl, hi⟩)
    obtain ⟨u, _, hu⟩ := List.mem_map.mp hy
    have hi_eq : u.val = i := by
      have := congrArg Prod.snd (congrArg ofLex hu)
      simpa using this
    exact hi_eq ▸ u.isLt
  have hbs_bicond : ∀ (u : Fin n) (c : ℤ × ℤ), f u = c ↔ ∃ b ∈ bs, b.1 = c ∧ u.val ∈ b.2 := by
    intro u c
    rw [hbs_spec c u.val, hxs_mem]
    simp only [keys, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro rfl
      exact ⟨u, rfl⟩
    · rintro ⟨u', hu'⟩
      have hu_eq : u' = u := Fin.ext (by
        have := congrArg (fun z => (ofLex z).2) hu'
        simpa using this)
      subst hu_eq
      have heq := congrArg (fun z => ofLex (ofLex z).1) hu'
      simpa using heq
  have hbs_nodup : (bs.map Prod.fst).Nodup :=
    (List.pairwise_map.mpr hbs_pw).imp (fun {a b} h heq => ne_of_lt h (congrArg toLex heq))
  have hbs_mem_bucket : ∀ (u : Fin n) (b : (ℤ × ℤ) × List ℕ),
      b ∈ bs → (u.val ∈ b.2 ↔ f u = b.1) := by
    intro u b hb
    constructor
    · intro hu
      exact (hbs_bicond u b.1).mpr ⟨b, hb, rfl, hu⟩
    · intro hfu
      obtain ⟨b', hb', hb'c, hu'⟩ := (hbs_bicond u b.1).mp hfu
      obtain ⟨j, hj, hb_eq⟩ := List.mem_iff_getElem.mp hb
      obtain ⟨j', hj', hb'_eq⟩ := List.mem_iff_getElem.mp hb'
      have hjj' : j = j' := by
        have hget : (bs.map Prod.fst)[j]'(by simp [hj]) =
            (bs.map Prod.fst)[j']'(by simp [hj']) := by
          simp [hb_eq, hb'_eq, hb'c]
        exact hbs_nodup.getElem_inj_iff.mp hget
      subst hjj'
      rw [← hb_eq]
      rw [← hb'_eq] at hu'
      exact hu'
  have hlen_xs : xs.length ≤ n := by
    have hcard_le : t.elements.card ≤ keys.length := by
      rw [elements_avlInsertMany, AVLTree.elements_nil, Finset.empty_union]
      exact List.toFinset_card_le keys
    rw [length_avlToList_eq_card htValid.ordered]
    simpa [keys] using hcard_le
  exact ⟨hbs_pw, fun b hb => ⟨hbs_ne b hb, hbs_lt b hb⟩, hbs_bicond, hbs_mem_bucket,
    le_trans (groupByCell_length_le xs) hlen_xs⟩

/-- **Correctness and `O((q² + 1) n log n)` single-scale visit bound** of `scaleBicliquesAVL`. -/
theorem scaleBicliquesAVL_spec (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (α : ℝ) (q k : ℕ) :
    (scaleBicliquesAVL s t α q k).1.Perm (scaleBicliques s t α q k) ∧
    (∀ b : Biclique nS nT, b ∈ (scaleBicliquesAVL s t α q k).1 ↔ b ∈ scaleBicliques s t α q k) ∧
    ((scaleBicliquesAVL s t α q k).1.map fun b => b.P.card + b.Q.card).sum ≤
      (24 * q + 1) ^ 2 * (nS + nT) ∧
    (scaleBicliquesAVL s t α q k).2 ≤
      ((24 * q + 1) ^ 2 + 5) * (nS + nT) * (2 * Nat.log 2 (nS + nT + 1) + 1) := by
  classical
  dsimp only [scaleBicliquesAVL]
  set δ := gridDelta α q k
  set sKeys := (List.finRange nS).map fun u => (toLex (toLex (gridCell δ (s u)), u.val) :
    CellPointKey)
  set sBuild := avlInsertMany sKeys .nil
  set sList := avlToList sBuild.1
  set sBuckets := groupByCell sList
  set tKeys := (List.finRange nT).map fun v => (toLex (toLex (gridCell δ (t v)), v.val) :
    CellPointKey)
  set tBuild := avlInsertMany tKeys .nil
  set tList := avlToList tBuild.1
  set tBuckets := groupByCell tList
  set tArr := (tBuckets.map fun p => listToFinFinset nT p.2).toArray
  set tbKeys := indexBucketKeys 0 tBuckets
  set tbBuild := avlInsertMany tbKeys .nil
  set probed := probeAllCells sBuckets tbBuild.1 tArr α q k
  obtain ⟨hs_pw, hs_props, hs_bicond, hs_mem_bucket, hs_len⟩ :=
    groupByCell_keys_props (f := fun u => gridCell δ (s u))
  obtain ⟨ht_pw, ht_props, ht_bicond, _, ht_len⟩ :=
    groupByCell_keys_props (f := fun v => gridCell δ (t v))
  have htb_valid : tbBuild.1.Valid := valid_avlInsertMany tbKeys AVLTree.valid_nil
  have htb_elems : tbBuild.1.elements = tbKeys.toFinset := by
    rw [elements_avlInsertMany, AVLTree.elements_nil, Finset.empty_union]
  obtain ⟨hp1, hp2, hp3, hp4⟩ := probeAllCells_spec s t α q k htb_valid rfl htb_elems ht_pw
    ht_bicond ht_props sBuckets hs_pw hs_mem_bucket
  let cellsS : Finset (ℤ × ℤ) := Finset.univ.image fun u => gridCell δ (s u)
  let cellsT : Finset (ℤ × ℤ) := Finset.univ.image fun v => gridCell δ (t v)
  let pairs : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    (cellsS ×ˢ cellsT).filter fun p => (p.1.1 - p.2.1, p.1.2 - p.2.2) ∈ offsetBox q
  let mkB : (ℤ × ℤ) × (ℤ × ℤ) → Biclique nS nT := fun p =>
    let P := Finset.univ.filter fun u => gridCell δ (s u) = p.1
    let Q := Finset.univ.filter fun v => gridCell δ (t v) = p.2
    let w := max 1 (Nat.ceil (α * dist (gridCenter δ p.1) (gridCenter δ p.2) +
      (2 : ℝ) ^ k / (2 * (q : ℝ))))
    ⟨P, Q, w, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩
  have hperm_pairs : (probed.1.map fun x => (x.1, x.2.1)).Perm pairs.toList := by
    refine (List.perm_ext_iff_of_nodup hp3 (Finset.nodup_toList pairs)).mpr ?_
    rintro ⟨c₁, c₂⟩
    rw [Finset.mem_toList]
    simp only [List.mem_map, pairs, Finset.mem_filter, Finset.mem_product, cellsS, cellsT,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, hxeq⟩
      obtain ⟨⟨b, hb, hbx⟩, hoff, ⟨v, hv⟩, _⟩ := hp1 x hx
      have hc1_eq : c₁ = x.1 := (congrArg Prod.fst hxeq).symm
      have hc2_eq : c₂ = x.2.1 := (congrArg Prod.snd hxeq).symm
      obtain ⟨hb_ne, hb_lt'⟩ := hs_props b hb
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil b.2 hb_ne
      let u : Fin nS := ⟨i, hb_lt' i hi⟩
      have hu : gridCell δ (s u) = x.1 := by
        rw [← hbx]
        exact (hs_mem_bucket u b hb).mp hi
      refine ⟨⟨⟨u, hu.trans hc1_eq.symm⟩, ⟨v, hv.trans hc2_eq.symm⟩⟩, ?_⟩
      simpa [hc1_eq, hc2_eq] using hoff
    · rintro ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, hoff⟩
      obtain ⟨b, hb, hbc, _⟩ := (hs_bicond u c₁).mp hu
      have hv_eq : gridCell (gridDelta α q k) (t v) = c₂ := hv
      obtain ⟨x, hx, hx1, hx2⟩ := hp2 b hb v (by simpa [hbc, hv_eq] using hoff)
      exact ⟨x, hx, by ext <;> simp [hx1, hbc, hx2, hv_eq]⟩
  have hmap_eq : probed.1.map (fun x => x.2.2) =
      (probed.1.map fun x => (x.1, x.2.1)).map mkB := by
    rw [List.map_map]
    refine List.map_congr_left fun x hx => ?_
    exact (hp1 x hx).2.2.2
  have hscale_eq : scaleBicliques s t α q k = pairs.toList.map mkB := by
    rw [scaleBicliques_eq]
  have hperm : (probed.1.map fun x => x.2.2).Perm (scaleBicliques s t α q k) := by
    rw [hmap_eq, hscale_eq]
    exact hperm_pairs.map mkB
  have hmem : ∀ b : Biclique nS nT,
      b ∈ probed.1.map (fun x => x.2.2) ↔ b ∈ scaleBicliques s t α q k :=
    fun b => hperm.mem_iff
  have hsize : ((probed.1.map fun x => x.2.2).map fun b => b.P.card + b.Q.card).sum ≤
      (24 * q + 1) ^ 2 * (nS + nT) := by
    rw [(hperm.map fun b => b.P.card + b.Q.card).sum_eq]
    exact scaleBicliques_size_le s t α q k
  have hsValid : sBuild.1.Valid := valid_avlInsertMany sKeys AVLTree.valid_nil
  have htValid : tBuild.1.Valid := valid_avlInsertMany tKeys AVLTree.valid_nil
  have hsBuild_le : sBuild.2 ≤ nS * (2 * Nat.log 2 (nS + nT + 1) + 1) := by
    have h := visits_avlInsertMany_le sKeys AVLTree.valid_nil (cap := nS)
      (by simp [sKeys])
    have hlogS : Nat.log 2 (nS + 1) ≤ Nat.log 2 (nS + nT + 1) :=
      Nat.log_mono_right (by omega)
    calc sBuild.2 ≤ nS * (2 * Nat.log 2 (nS + 1) + 1) := by simpa [sKeys] using h
      _ ≤ nS * (2 * Nat.log 2 (nS + nT + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
  have hsList_le : sList.length ≤ nS := by
    have hcard : sBuild.1.elements.card ≤ nS := by
      rw [elements_avlInsertMany, AVLTree.elements_nil, Finset.empty_union]
      exact (List.toFinset_card_le sKeys).trans (by simp [sKeys])
    simpa [sList, length_avlToList_eq_card hsValid.ordered] using hcard
  have hsList_mul : sList.length ≤ nS * (2 * Nat.log 2 (nS + nT + 1) + 1) := by
    calc sList.length ≤ nS := hsList_le
      _ ≤ nS * (2 * Nat.log 2 (nS + nT + 1) + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have htBuild_le : tBuild.2 ≤ nT * (2 * Nat.log 2 (nS + nT + 1) + 1) := by
    have h := visits_avlInsertMany_le tKeys AVLTree.valid_nil (cap := nT)
      (by simp [tKeys])
    have hlogT : Nat.log 2 (nT + 1) ≤ Nat.log 2 (nS + nT + 1) :=
      Nat.log_mono_right (by omega)
    calc tBuild.2 ≤ nT * (2 * Nat.log 2 (nT + 1) + 1) := by simpa [tKeys] using h
      _ ≤ nT * (2 * Nat.log 2 (nS + nT + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
  have htList_le : tList.length ≤ nT := by
    have hcard : tBuild.1.elements.card ≤ nT := by
      rw [elements_avlInsertMany, AVLTree.elements_nil, Finset.empty_union]
      exact (List.toFinset_card_le tKeys).trans (by simp [tKeys])
    simpa [tList, length_avlToList_eq_card htValid.ordered] using hcard
  have htList_mul : tList.length ≤ nT * (2 * Nat.log 2 (nS + nT + 1) + 1) := by
    calc tList.length ≤ nT := htList_le
      _ ≤ nT * (2 * Nat.log 2 (nS + nT + 1) + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have htb_len : tbKeys.length ≤ nT := by
    simpa [tbKeys, length_indexBucketKeys] using ht_len
  have htbBuild_le : tbBuild.2 ≤ nT * (2 * Nat.log 2 (nS + nT + 1) + 1) := by
    have h := visits_avlInsertMany_le tbKeys AVLTree.valid_nil (cap := nT)
      (by simpa using htb_len)
    have hlogT : Nat.log 2 (nT + 1) ≤ Nat.log 2 (nS + nT + 1) :=
      Nat.log_mono_right (by omega)
    calc tbBuild.2 ≤ tbKeys.length * (2 * Nat.log 2 (nT + 1) + 1) := h
      _ ≤ nT * (2 * Nat.log 2 (nS + nT + 1) + 1) :=
        Nat.mul_le_mul htb_len (by omega)
  have htb_card : tbBuild.1.elements.card ≤ nT := by
    rw [htb_elems]
    exact (List.toFinset_card_le tbKeys).trans htb_len
  have hp_le : probed.2 ≤ (24 * q + 1) ^ 2 * nS * (2 * Nat.log 2 (nS + nT + 1) + 1) := by
    have hlog_tb : Nat.log 2 (tbBuild.1.elements.card + 1) ≤ Nat.log 2 (nS + nT + 1) :=
      Nat.log_mono_right (by omega)
    calc probed.2
        ≤ sBuckets.length * (24 * q + 1) ^ 2 *
            (2 * Nat.log 2 (tbBuild.1.elements.card + 1) + 1) := hp4
      _ ≤ nS * (24 * q + 1) ^ 2 * (2 * Nat.log 2 (nS + nT + 1) + 1) := by
          refine Nat.mul_le_mul (Nat.mul_le_mul_right _ hs_len) (by omega)
      _ = (24 * q + 1) ^ 2 * nS * (2 * Nat.log 2 (nS + nT + 1) + 1) := by ring
  have htotal : sBuild.2 + sList.length + tBuild.2 + tList.length + tbBuild.2 + probed.2 ≤
      ((24 * q + 1) ^ 2 + 5) * (nS + nT) * (2 * Nat.log 2 (nS + nT + 1) + 1) := by
    set L := 2 * Nat.log 2 (nS + nT + 1) + 1
    calc sBuild.2 + sList.length + tBuild.2 + tList.length + tbBuild.2 + probed.2
        ≤ nS * L + nS * L + nT * L + nT * L + nT * L + (24 * q + 1) ^ 2 * nS * L := by
          omega
      _ ≤ ((24 * q + 1) ^ 2 + 5) * (nS + nT) * L := by
          nlinarith
  exact ⟨hperm, hmem, hsize, htotal⟩

/-- Algorithmic multi-scale dyadic-grid bi-clique builder returning `(cliques, totalVisits)`. -/
noncomputable def buildGridCliquesAVL (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (α : ℝ) (q : ℕ) : List ℕ → List (Biclique nS nT) × ℕ
  | [] => ([], 0)
  | k :: ks =>
    let r1 := scaleBicliquesAVL s t α q k
    let r2 := buildGridCliquesAVL s t α q ks
    (r1.1 ++ r2.1, r1.2 + r2.2)

private theorem buildGridCliquesAVL_mem (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (α : ℝ) (q : ℕ) (ks : List ℕ) (b : Biclique nS nT) :
    b ∈ (buildGridCliquesAVL s t α q ks).1 ↔
      b ∈ ks.flatMap fun k => scaleBicliques s t α q k := by
  induction ks with
  | nil => simp [buildGridCliquesAVL]
  | cons k ks ih =>
    simp only [buildGridCliquesAVL, List.flatMap_cons, List.mem_append, ih,
      (scaleBicliquesAVL_spec s t α q k).2.1]

private theorem buildGridCliquesAVL_coverSize (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (α : ℝ) (q : ℕ) (ks : List ℕ) :
    ((buildGridCliquesAVL s t α q ks).1.map fun b => b.P.card + b.Q.card).sum =
      ((ks.flatMap fun k => scaleBicliques s t α q k).map
        fun b => b.P.card + b.Q.card).sum := by
  induction ks with
  | nil => simp [buildGridCliquesAVL]
  | cons k ks ih =>
    simp only [buildGridCliquesAVL, List.flatMap_cons, List.map_append, List.sum_append, ih]
    rw [((scaleBicliquesAVL_spec s t α q k).1.map fun b => b.P.card + b.Q.card).sum_eq]

private theorem buildGridCliquesAVL_visits_le (s : Fin nS → Point2D) (t : Fin nT → Point2D)
    (α : ℝ) (q : ℕ) (ks : List ℕ) :
    (buildGridCliquesAVL s t α q ks).2 ≤
      ks.length * (((24 * q + 1) ^ 2 + 5) * (nS + nT) * (2 * Nat.log 2 (nS + nT + 1) + 1)) := by
  induction ks with
  | nil => simp [buildGridCliquesAVL]
  | cons k ks ih =>
    simp only [buildGridCliquesAVL, List.length_cons]
    have h1 := (scaleBicliquesAVL_spec s t α q k).2.2.2
    calc (scaleBicliquesAVL s t α q k).2 + (buildGridCliquesAVL s t α q ks).2
        ≤ ((24 * q + 1) ^ 2 + 5) * (nS + nT) * (2 * Nat.log 2 (nS + nT + 1) + 1) +
          ks.length * (((24 * q + 1) ^ 2 + 5) * (nS + nT) *
            (2 * Nat.log 2 (nS + nT + 1) + 1)) := Nat.add_le_add h1 ih
      _ = (ks.length + 1) * (((24 * q + 1) ^ 2 + 5) * (nS + nT) *
            (2 * Nat.log 2 (nS + nT + 1) + 1)) := by ring

/-- **Algorithmically constructed dyadic-grid bi-clique instance** built via `AVLTree` grouping,
cell indexing, and offset probing across all `L + 1` scales, parameterized by `C > 0` and
precomputed nearest-neighbor weights `e2w, e3w`. -/
noncomputable def gridBicliqueInstanceAVLOf (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (C : ℝ) (hC : 0 < C) (e2w : Fin nS → ℝ) (e3w : Fin nT → ℝ) : BicliqueInstance nS nT :=
  let α := gridAlpha nS nT q C
  let L := gridNumScales nS nT q
  let built := buildGridCliquesAVL s t α q (List.range (L + 1))
  { cliques := built.1
    wE1 := 1
    wE1_pos := Nat.zero_lt_one
    wE2 := fun u => min (gridWMax nS nT q) (max 1 (Nat.ceil (α * e2w u)))
    wE2_pos := fun _ =>
      lt_min (by simp [gridWMax_eq]) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    wE3 := fun v => min (gridWMax nS nT q) (max 1 (Nat.ceil (α * e3w v)))
    wE3_pos := fun _ =>
      lt_min (by simp [gridWMax_eq]) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    wMax := gridWMax nS nT q
    cliques_le := fun b hb => by
      have hb_orig : b ∈ (gridBicliqueInstanceOf hnS hnT s t q hq C hC e2w e3w).cliques := by
        rw [gridBicliqueInstanceOf_cliques]
        exact (buildGridCliquesAVL_mem s t α q (List.range (L + 1)) b).mp hb
      have hle := (gridBicliqueInstanceOf hnS hnT s t q hq C hC e2w e3w).cliques_le b hb_orig
      rw [gridBicliqueInstanceOf_wMax, ← gridWMax_eq nS nT q] at hle
      exact hle
    wE1_le := by simp [gridWMax_eq]
    wE2_le := fun _ => min_le_left _ _
    wE3_le := fun _ => min_le_left _ _ }

/-- **Algorithmically constructed dyadic-grid bi-clique instance** built via `AVLTree` grouping,
cell indexing, and offset probing across all `L + 1` scales. -/
noncomputable def gridBicliqueInstanceAVL (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (hC : 0 < twoApproxCost hnS hnT s t) : BicliqueInstance nS nT :=
  gridBicliqueInstanceAVLOf hnS hnT s t q hq (twoApproxCost hnS hnT s t) hC
    (fun u => nnIdxDist hnT t (s u)) (fun v => nnIdxDist hnS s (t v))

/-- Exact number of `AVLTree` + traversal steps executed while building
`gridBicliqueInstanceAVLOf`, including `nS + nT` work to populate `wE2` and `wE3`. -/
noncomputable def gridBuildVisitsOf (nS nT : ℕ)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (C : ℝ) : ℕ :=
  let α := gridAlpha nS nT q C
  let L := gridNumScales nS nT q
  (buildGridCliquesAVL s t α q (List.range (L + 1))).2 + (nS + nT)

/-- Exact number of `AVLTree` + traversal steps executed while building `gridBicliqueInstanceAVL`,
including `nS + nT` work to populate `wE2` and `wE3`. -/
noncomputable def gridBuildVisits (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) : ℕ :=
  gridBuildVisitsOf nS nT s t q (twoApproxCost hnS hnT s t)

/-- Exact work upper bound for `gridBuildVisitsOf` (dominated by `O(q² n (log n)²)`, hence
strictly within `O(q² n^{3/2} (log n)³)`). -/
theorem gridBuildVisitsOf_le (_hnS : 0 < nS) (_hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (C : ℝ) :
    gridBuildVisitsOf nS nT s t q C ≤
      ((24 * q + 1) ^ 2 + 6) * (nS + nT) * (2 * Nat.log 2 (nS + nT + 1) + 1) *
        (Nat.log 2 (4 * q * (nS + nT)) + 2) := by
  dsimp only [gridBuildVisitsOf]
  set α := gridAlpha nS nT q C
  set L := gridNumScales nS nT q
  have hbuilt := buildGridCliquesAVL_visits_le s t α q (List.range (L + 1))
  rw [List.length_range] at hbuilt
  have hL : L + 1 = Nat.log 2 (4 * q * (nS + nT)) + 2 := by
    simp [L, gridNumScales_eq]
  rw [hL] at hbuilt ⊢
  set M := Nat.log 2 (4 * q * (nS + nT)) + 2
  set K := 2 * Nat.log 2 (nS + nT + 1) + 1
  have hn_le : nS + nT ≤ (nS + nT) * K * M := by
    have hK : 1 ≤ K := by omega
    have hM : 1 ≤ M := by omega
    calc nS + nT = (nS + nT) * 1 * 1 := by ring
      _ ≤ (nS + nT) * K * M := Nat.mul_le_mul (Nat.mul_le_mul_left _ hK) hM
  calc (buildGridCliquesAVL s t α q (List.range M)).2 + (nS + nT)
      ≤ M * (((24 * q + 1) ^ 2 + 5) * (nS + nT) * K) + (nS + nT) * K * M :=
        Nat.add_le_add hbuilt hn_le
    _ = ((24 * q + 1) ^ 2 + 6) * (nS + nT) * K * M := by ring

/-- Exact work upper bound for `gridBuildVisits` (dominated by `O(q² n (log n)²)`, hence strictly
within `O(q² n^{3/2} (log n)³)`). -/
theorem gridBuildVisits_le (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) :
    gridBuildVisits hnS hnT s t q ≤
      ((24 * q + 1) ^ 2 + 6) * (nS + nT) * (2 * Nat.log 2 (nS + nT + 1) + 1) *
        (Nat.log 2 (4 * q * (nS + nT)) + 2) :=
  gridBuildVisitsOf_le hnS hnT s t q (twoApproxCost hnS hnT s t)

private theorem minBicliqueWeight_eq_fallback {u : Fin nS} {v : Fin nT} {fallback : ℕ} :
    ∀ l : List (Biclique nS nT), (¬ ∃ b ∈ l, u ∈ b.P ∧ v ∈ b.Q) →
      minBicliqueWeight u v fallback l = fallback
  | [], _ => minBicliqueWeight_nil u v fallback
  | b :: bs, h => by
    have hb : ¬ (u ∈ b.P ∧ v ∈ b.Q) := fun huv => h ⟨b, List.mem_cons_self, huv⟩
    have hbs : ¬ ∃ b' ∈ bs, u ∈ b'.P ∧ v ∈ b'.Q := fun ⟨b', hb', huv⟩ =>
      h ⟨b', List.mem_cons_of_mem _ hb', huv⟩
    rw [minBicliqueWeight_cons]
    simp only [hb, ↓reduceIte]
    exact minBicliqueWeight_eq_fallback bs hbs

theorem gridBicliqueInstanceAVLOf_wMax (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (C : ℝ) (hC : 0 < C) (e2w : Fin nS → ℝ) (e3w : Fin nT → ℝ) :
    (gridBicliqueInstanceAVLOf hnS hnT s t q hq C hC e2w e3w).wMax = 52 * q * (nS + nT) + 2 :=
  gridWMax_eq nS nT q

theorem gridBicliqueInstanceAVL_wMax (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (hC : 0 < twoApproxCost hnS hnT s t) :
    (gridBicliqueInstanceAVL hnS hnT s t q hq hC).wMax = 52 * q * (nS + nT) + 2 :=
  gridWMax_eq nS nT q

theorem gridBicliqueInstanceAVLOf_coverSize_eq (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (C : ℝ) (hC : 0 < C) (e2w : Fin nS → ℝ) (e3w : Fin nT → ℝ) :
    (gridBicliqueInstanceAVLOf hnS hnT s t q hq C hC e2w e3w).coverSize =
      (gridBicliqueInstanceOf hnS hnT s t q hq C hC e2w e3w).coverSize := by
  rw [BicliqueInstance.coverSize_eq, BicliqueInstance.coverSize_eq,
    gridBicliqueInstanceOf_cliques]
  exact buildGridCliquesAVL_coverSize s t _ q _

theorem gridBicliqueInstanceAVL_coverSize_eq (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (hC : 0 < twoApproxCost hnS hnT s t) :
    (gridBicliqueInstanceAVL hnS hnT s t q hq hC).coverSize =
      (gridBicliqueInstance hnS hnT s t q hq hC).coverSize := by
  rw [gridBicliqueInstance_eq_of]
  exact gridBicliqueInstanceAVLOf_coverSize_eq hnS hnT s t q hq _ hC _ _

theorem gridBicliqueInstanceAVLOf_coverSize_le (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (C : ℝ) (hC : 0 < C) (e2w : Fin nS → ℝ) (e3w : Fin nT → ℝ) :
    (gridBicliqueInstanceAVLOf hnS hnT s t q hq C hC e2w e3w).coverSize ≤
      (24 * q + 1) ^ 2 * (nS + nT) * (Nat.log 2 (4 * q * (nS + nT)) + 2) := by
  rw [gridBicliqueInstanceAVLOf_coverSize_eq]
  exact gridBicliqueInstanceOf_coverSize_le hnS hnT s t q hq C hC e2w e3w

theorem gridBicliqueInstanceAVL_coverSize_le (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (hC : 0 < twoApproxCost hnS hnT s t) :
    (gridBicliqueInstanceAVL hnS hnT s t q hq hC).coverSize ≤
      (24 * q + 1) ^ 2 * (nS + nT) * (Nat.log 2 (4 * q * (nS + nT)) + 2) :=
  gridBicliqueInstanceAVLOf_coverSize_le hnS hnT s t q hq _ hC _ _

theorem gridBicliqueInstanceAVLOf_graph_eq (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (C : ℝ) (hC : 0 < C) (e2w : Fin nS → ℝ) (e3w : Fin nT → ℝ)
    (e : LeftV nS nT × RightV nS nT) :
    (gridBicliqueInstanceAVLOf hnS hnT s t q hq C hC e2w e3w).graph e =
      (gridBicliqueInstanceOf hnS hnT s t q hq C hC e2w e3w).graph e := by
  rcases e with ⟨u | v, v | u⟩
  · rw [Bool.eq_iff_iff, BicliqueInstance.graph_inl_inl, BicliqueInstance.graph_inl_inl,
      gridBicliqueInstanceOf_cliques]
    constructor
    · rintro ⟨b, hb, huv⟩
      exact ⟨b, (buildGridCliquesAVL_mem s t _ q _ b).mp hb, huv⟩
    · rintro ⟨b, hb, huv⟩
      exact ⟨b, (buildGridCliquesAVL_mem s t _ q _ b).mpr hb, huv⟩
  · rw [Bool.eq_iff_iff, BicliqueInstance.graph_inl_inr, BicliqueInstance.graph_inl_inr]
  · rw [Bool.eq_iff_iff, BicliqueInstance.graph_inr_inl, BicliqueInstance.graph_inr_inl]
  · simp

theorem gridBicliqueInstanceAVL_graph_eq (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (hC : 0 < twoApproxCost hnS hnT s t) (e : LeftV nS nT × RightV nS nT) :
    (gridBicliqueInstanceAVL hnS hnT s t q hq hC).graph e =
      (gridBicliqueInstance hnS hnT s t q hq hC).graph e := by
  rw [gridBicliqueInstance_eq_of]
  exact gridBicliqueInstanceAVLOf_graph_eq hnS hnT s t q hq _ hC _ _ e

theorem gridBicliqueInstanceAVLOf_cost_eq (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (C : ℝ) (hC : 0 < C) (e2w : Fin nS → ℝ) (e3w : Fin nT → ℝ)
    (e : LeftV nS nT × RightV nS nT) :
    (gridBicliqueInstanceAVLOf hnS hnT s t q hq C hC e2w e3w).cost e =
      (gridBicliqueInstanceOf hnS hnT s t q hq C hC e2w e3w).cost e := by
  set inst1 := gridBicliqueInstanceAVLOf hnS hnT s t q hq C hC e2w e3w
  set inst2 := gridBicliqueInstanceOf hnS hnT s t q hq C hC e2w e3w
  rcases e with ⟨u | v, v | u⟩
  · simp only [BicliqueInstance.cost_eq_natCost]
    congr 1
    by_cases hG : inst1.graph (Sum.inl u, Sum.inl v) = true
    · have hG2 : inst2.graph (Sum.inl u, Sum.inl v) = true := by
        rwa [← gridBicliqueInstanceAVLOf_graph_eq hnS hnT s t q hq C hC e2w e3w]
      obtain ⟨b1, hb1, hu1, hv1, hw1⟩ := inst1.exists_biclique_eq_natCost hG
      obtain ⟨b2, hb2, hu2, hv2, hw2⟩ := inst2.exists_biclique_eq_natCost hG2
      have hb1' : b1 ∈ inst2.cliques := by
        rw [gridBicliqueInstanceOf_cliques]
        exact (buildGridCliquesAVL_mem s t _ q _ b1).mp hb1
      have hb2' : b2 ∈ inst1.cliques := by
        rw [gridBicliqueInstanceOf_cliques] at hb2
        exact (buildGridCliquesAVL_mem s t _ q _ b2).mpr hb2
      have h12 : inst2.natCost (Sum.inl u, Sum.inl v) ≤ inst1.natCost (Sum.inl u, Sum.inl v) := by
        rw [hw1]
        exact inst2.natCost_inl_inl_le hb1' hu1 hv1
      have h21 : inst1.natCost (Sum.inl u, Sum.inl v) ≤ inst2.natCost (Sum.inl u, Sum.inl v) := by
        rw [hw2]
        exact inst1.natCost_inl_inl_le hb2' hu2 hv2
      exact le_antisymm h21 h12
    · have hG2 : inst2.graph (Sum.inl u, Sum.inl v) = false := by
        rw [← gridBicliqueInstanceAVLOf_graph_eq hnS hnT s t q hq C hC e2w e3w]
        exact Bool.eq_false_iff.mpr hG
      have h1 : ¬ ∃ b ∈ inst1.cliques, u ∈ b.P ∧ v ∈ b.Q := by
        intro h
        exact hG ((BicliqueInstance.graph_inl_inl inst1 u v).mpr h)
      have h2 : ¬ ∃ b ∈ inst2.cliques, u ∈ b.P ∧ v ∈ b.Q := by
        intro h
        have htrue := (BicliqueInstance.graph_inl_inl inst2 u v).mpr h
        rw [hG2] at htrue
        cases htrue
      rw [inst1.natCost_inl_inl, inst2.natCost_inl_inl,
        minBicliqueWeight_eq_fallback _ h1, minBicliqueWeight_eq_fallback _ h2,
        gridBicliqueInstanceAVLOf_wMax, gridBicliqueInstanceOf_wMax]
  · rw [BicliqueInstance.cost_inl_inr, BicliqueInstance.cost_inl_inr,
      gridBicliqueInstanceOf_wE2]
    rfl
  · rw [BicliqueInstance.cost_inr_inl, BicliqueInstance.cost_inr_inl,
      gridBicliqueInstanceOf_wE3]
    rfl
  · rw [BicliqueInstance.cost_inr_inr, BicliqueInstance.cost_inr_inr,
      gridBicliqueInstanceOf_wE1]
    rfl

theorem gridBicliqueInstanceAVL_cost_eq (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (hC : 0 < twoApproxCost hnS hnT s t) (e : LeftV nS nT × RightV nS nT) :
    (gridBicliqueInstanceAVL hnS hnT s t q hq hC).cost e =
      (gridBicliqueInstance hnS hnT s t q hq hC).cost e := by
  rw [gridBicliqueInstance_eq_of]
  exact gridBicliqueInstanceAVLOf_cost_eq hnS hnT s t q hq _ hC _ _ e

theorem gridBicliqueInstanceAVLOf_sound (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (C : ℝ) (hC : 0 < C) (e2w : Fin nS → ℝ) (e3w : Fin nT → ℝ)
    (hOPT : reductionOptCost hnS hnT s t ≤ C)
    (he2 : ∀ u, e2w u = nnIdxDist hnT t (s u))
    (he3 : ∀ v, e3w v = nnIdxDist hnS s (t v))
    {e : LeftV nS nT × RightV nS nT}
    (he : (gridBicliqueInstanceAVLOf hnS hnT s t q hq C hC e2w e3w).graph e = true) :
    let α := gridAlpha nS nT q C
    reductionCost hnS hnT s t e ≤
      ((gridBicliqueInstanceAVLOf hnS hnT s t q hq C hC e2w e3w).cost e : ℝ) / α := by
  rw [gridBicliqueInstanceAVLOf_cost_eq]
  rw [gridBicliqueInstanceAVLOf_graph_eq] at he
  exact gridBicliqueInstanceOf_sound hnS hnT s t q hq C hC e2w e3w hOPT he2 he3 he

theorem gridBicliqueInstanceAVL_sound (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (hC : 0 < twoApproxCost hnS hnT s t)
    {e : LeftV nS nT × RightV nS nT}
    (he : (gridBicliqueInstanceAVL hnS hnT s t q hq hC).graph e = true) :
    let α := gridAlpha nS nT q (twoApproxCost hnS hnT s t)
    reductionCost hnS hnT s t e ≤
      ((gridBicliqueInstanceAVL hnS hnT s t q hq hC).cost e : ℝ) / α :=
  gridBicliqueInstanceAVLOf_sound hnS hnT s t q hq _ hC _ _
    (twoApproxCost_bounds hnS hnT s t).1 (fun _ => rfl) (fun _ => rfl) he

theorem gridBicliqueInstanceAVLOf_approx_opt (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (C : ℝ) (hC : 0 < C) (e2w : Fin nS → ℝ) (e3w : Fin nT → ℝ)
    (hOPT_le : reductionOptCost hnS hnT s t ≤ C)
    (hC_le : C ≤ 2 * reductionOptCost hnS hnT s t)
    (he2 : ∀ u, e2w u = nnIdxDist hnT t (s u))
    (he3 : ∀ v, e3w v = nnIdxDist hnS s (t v)) :
    let inst := gridBicliqueInstanceAVLOf hnS hnT s t q hq C hC e2w e3w
    let α := gridAlpha nS nT q C
    (∃ Mstar, IsPerfectMatching inst.graph Mstar ∧
      ((matchingCost inst.cost Mstar : ℤ) : ℝ) / α ≤
        (1 + 2 / (q : ℝ)) * reductionOptCost hnS hnT s t) ∧
    (∀ M, IsMinCostPerfectMatching inst.graph inst.cost M →
      IsPerfectMatching (reductionGraph nS nT) M ∧
      matchingCost (reductionCost hnS hnT s t) M ≤
        (1 + 2 / (q : ℝ)) * reductionOptCost hnS hnT s t) := by
  have horig := gridBicliqueInstanceOf_approx_opt hnS hnT s t q hq C hC e2w e3w
    hOPT_le hC_le he2 he3
  set inst := gridBicliqueInstanceAVLOf hnS hnT s t q hq C hC e2w e3w
  set inst0 := gridBicliqueInstanceOf hnS hnT s t q hq C hC e2w e3w
  have hg_eq : inst.graph = inst0.graph :=
    funext (gridBicliqueInstanceAVLOf_graph_eq hnS hnT s t q hq C hC e2w e3w)
  have hc_eq : inst.cost = inst0.cost :=
    funext (gridBicliqueInstanceAVLOf_cost_eq hnS hnT s t q hq C hC e2w e3w)
  simpa [inst, hg_eq, hc_eq] using horig

theorem gridBicliqueInstanceAVL_approx_opt (hnS : 0 < nS) (hnT : 0 < nT)
    (s : Fin nS → Point2D) (t : Fin nT → Point2D) (q : ℕ) (hq : 1 ≤ q)
    (hC : 0 < twoApproxCost hnS hnT s t) :
    let inst := gridBicliqueInstanceAVL hnS hnT s t q hq hC
    let α := gridAlpha nS nT q (twoApproxCost hnS hnT s t)
    (∃ Mstar, IsPerfectMatching inst.graph Mstar ∧
      ((matchingCost inst.cost Mstar : ℤ) : ℝ) / α ≤
        (1 + 2 / (q : ℝ)) * reductionOptCost hnS hnT s t) ∧
    (∀ M, IsMinCostPerfectMatching inst.graph inst.cost M →
      IsPerfectMatching (reductionGraph nS nT) M ∧
      matchingCost (reductionCost hnS hnT s t) M ≤
        (1 + 2 / (q : ℝ)) * reductionOptCost hnS hnT s t) :=
  gridBicliqueInstanceAVLOf_approx_opt hnS hnT s t q hq _ hC _ _
    (twoApproxCost_bounds hnS hnT s t).1 (twoApproxCost_bounds hnS hnT s t).2
    (fun _ => rfl) (fun _ => rfl)

end AlgorithmicBuilder

end Papers.arxiv_2109_07524
