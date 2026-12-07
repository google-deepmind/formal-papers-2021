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

public import Papers.arxiv_2109_07524.AspectRatioAndBiclique
public import CslibFrontier.Algorithms.Lean.MaxFlow.AugmentingPath
public import CslibFrontier.DataStructure.AVLTree.Erase
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Balanced-Tree Helpers and `MATCH` Construction (`arXiv:2109.07524`, Section 6.1)

Provides verified `Cslib.DataStructure.AVLTree` batch-insertion, key-successor search, and
multi-tree erasure helpers together with bi-clique vertex-index lists `I(u)`, `I(v)` and the
`MATCH` tree builders (Observation `main.tex:751-753`). Also reused by `HungarianSearchDS`.

## Main definitions

* `MatchKey`, `avlInsertMany`, `avlFindByKey`: lexicographic balanced-BST helpers.
* `IsEligibleAugmentingPath`, `IsMaximalDisjointEligibleAPs`: eligible augmenting path family.
* `allLeftV`, `matchPartner`, `initIdxR`, `initIdxB`: vertex enumeration and bi-clique index sets.
* `cliqueKey`, `e1Key`, `buildCliqueTree`, `buildE1Tree`, `eraseFromCliques`: `MATCH` trees.
* `matchBuildSpace`, `matchBuildVisits`: exact space and construction visit counts.

## Main results

* `sum_initIdx_eq_coverSize`: `∑ u, |I(u)| + ∑ v, |I(v)| = inst.coverSize` (`main.tex:792`).
* `matchDS_build_space_and_time`: Observation (`main.tex:751-753`), space `O(n + coverSize)` and
  construction visits `O((n + coverSize) log n)`.
-/

public section

namespace Papers.arxiv_2109_07524

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.DataStructure

section AVLHelpers

/-- Lexicographic key `(priority, id)` used in balanced BSTs so distinct vertices with equal
integer keys never collide. -/
abbrev MatchKey := ℤ ×ₗ ℕ

/-- Insert a list of keys into an `AVLTree`, accumulating node visits (`searchVisits + 1`). -/
def avlInsertMany {α : Type*} [LinearOrder α] : List α → AVLTree α → AVLTree α × ℕ
  | [], t => (t, 0)
  | x :: xs, t =>
    let v := AVLTree.searchVisits x t + 1
    let res := avlInsertMany xs (AVLTree.insert x t)
    (res.1, v + res.2)

theorem valid_avlInsertMany {α : Type*} [LinearOrder α] (xs : List α) {t : AVLTree α}
    (ht : t.Valid) : (avlInsertMany xs t).1.Valid := by
  induction xs generalizing t with
  | nil => exact ht
  | cons x xs ih => exact ih (AVLTree.valid_insert ht x)

theorem elements_avlInsertMany {α : Type*} [LinearOrder α] (xs : List α) (t : AVLTree α) :
    (avlInsertMany xs t).1.elements = t.elements ∪ xs.toFinset := by
  induction xs generalizing t with
  | nil => simp [avlInsertMany]
  | cons x xs ih =>
    simp only [avlInsertMany, ih, AVLTree.elements_insert, List.toFinset_cons]
    ext y
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

theorem visits_avlInsertMany_le {α : Type*} [LinearOrder α] (xs : List α) {t : AVLTree α}
    (ht : t.Valid) {cap : ℕ} (hcap : t.elements.card + xs.length ≤ cap) :
    (avlInsertMany xs t).2 ≤ xs.length * (2 * Nat.log 2 (cap + 1) + 1) := by
  induction xs generalizing t with
  | nil => simp [avlInsertMany]
  | cons x xs ih =>
    simp only [avlInsertMany, List.length_cons] at hcap ⊢
    have hv : AVLTree.searchVisits x t + 1 ≤ 2 * Nat.log 2 (cap + 1) + 1 := by
      have h1 := AVLTree.searchVisits_le_cachedHeight ht.heightConsistent x
      have h2 := ht.cachedHeight_le_two_mul_log
      have h3 : Nat.log 2 (t.elements.card + 1) ≤ Nat.log 2 (cap + 1) :=
        Nat.log_mono_right (by omega)
      omega
    have hcard_ins : (AVLTree.insert x t).elements.card + xs.length ≤ cap := by
      rw [AVLTree.elements_insert]
      have hle := Finset.card_insert_le x t.elements
      omega
    have hrest := ih (AVLTree.valid_insert ht x) hcard_ins
    calc AVLTree.searchVisits x t + 1 + (avlInsertMany xs (AVLTree.insert x t)).2
        ≤ (2 * Nat.log 2 (cap + 1) + 1) + xs.length * (2 * Nat.log 2 (cap + 1) + 1) := by omega
      _ = (xs.length + 1) * (2 * Nat.log 2 (cap + 1) + 1) := by ring

/-- Find any stored entry with first coordinate equal to `target` via a single `AVLTree.successor`
query at sentinel `(target, 0)`, returning the second coordinate and visit count. -/
def avlFindByKey (target : ℤ) (t : AVLTree MatchKey) : Option ℕ × ℕ :=
  let visits := AVLTree.successorVisits (toLex (target, 0)) t + 1
  match AVLTree.successor (toLex (target, 0)) t with
  | none => (none, visits)
  | some kv =>
    if (ofLex kv).1 = target then (some (ofLex kv).2, visits) else (none, visits)

theorem avlFindByKey_visits_le (target : ℤ) {t : AVLTree MatchKey} (ht : t.Valid) :
    (avlFindByKey target t).2 ≤ 2 * Nat.log 2 (t.elements.card + 1) + 1 := by
  have h1 := AVLTree.successorVisits_le_cachedHeight ht.heightConsistent (toLex (target, 0))
  have h2 := ht.cachedHeight_le_two_mul_log
  dsimp only [avlFindByKey]
  split
  · omega
  · split_ifs <;> omega

theorem avlFindByKey_some {target : ℤ} {t : AVLTree MatchKey} (ht : t.Ordered) {m : ℕ}
    (h : (avlFindByKey target t).1 = some m) :
    toLex (target, m) ∈ t.elements := by
  have hspec := AVLTree.successor_spec ht (toLex (target, 0))
  dsimp only [avlFindByKey] at h
  cases hs : AVLTree.successor (toLex (target, 0)) t with
  | none => simp [hs] at h
  | some kv =>
    rw [hs] at h hspec
    dsimp only at h
    split_ifs at h with heq
    simp only [Option.some.injEq] at h
    have hmem : kv ∈ t.elements := (Finset.mem_filter.mp hspec.1).1
    have hkv : kv = toLex (target, m) := by
      apply ofLex.injective
      ext
      · simpa using heq
      · simpa using h
    rwa [← hkv]

theorem avlFindByKey_none {target : ℤ} {t : AVLTree MatchKey} (ht : t.Ordered)
    (hpos : ∀ x ∈ t.elements, 0 < (ofLex x).2)
    (h : (avlFindByKey target t).1 = none) :
    ∀ x ∈ t.elements, (ofLex x).1 ≠ target := by
  intro x hx hxt
  have hlt : toLex (target, 0) < x := by
    rw [Prod.Lex.lt_iff]
    right
    exact ⟨hxt.symm, hpos x hx⟩
  have hx_filt : x ∈ t.elements.filter (toLex (target, 0) < ·) :=
    Finset.mem_filter.mpr ⟨hx, hlt⟩
  have hspec := AVLTree.successor_spec ht (toLex (target, 0))
  dsimp only [avlFindByKey] at h
  cases hs : AVLTree.successor (toLex (target, 0)) t with
  | none =>
    rw [hs] at hspec
    dsimp only [OrderedSet.LeastResult] at hspec
    rw [hspec] at hx_filt
    exact Finset.notMem_empty _ hx_filt
  | some kv =>
    rw [hs] at h hspec
    dsimp only at h
    have hkv_lt : toLex (target, 0) < kv := (Finset.mem_filter.mp hspec.1).2
    have hkv_le : kv ≤ x := hspec.2 x hx_filt
    have hge : target ≤ (ofLex kv).1 := by
      rw [Prod.Lex.lt_iff] at hkv_lt
      simp only [ofLex_toLex] at hkv_lt
      rcases hkv_lt with h1 | ⟨h1, _⟩ <;> omega
    have hle : (ofLex kv).1 ≤ target := by
      rw [Prod.Lex.le_iff] at hkv_le
      rcases hkv_le with h1 | ⟨h1, _⟩ <;> omega
    have heq : (ofLex kv).1 = target := le_antisymm hle hge
    simp [heq] at h

end AVLHelpers

section EligiblePaths

variable {nS nT : ℕ}

/-- An eligible `M`-augmenting path in a `BicliqueInstance` (`main.tex:638, 732`): an
`M`-augmenting path whose non-matching edges all satisfy `y u + z v = c(u, v) + 1`. -/
def IsEligibleAugmentingPath (inst : BicliqueInstance nS nT)
    (y : LeftV nS nT → ℤ) (z : RightV nS nT → ℤ)
    (M : Finset (LeftV nS nT × RightV nS nT))
    (p : List (LeftV nS nT × RightV nS nT)) : Prop :=
  IsAugmentingPath inst.graph M p ∧
    ∀ e ∈ p, y e.1 + z e.2 = inst.cost e + 1

theorem isEligibleAugmentingPath_iff {inst : BicliqueInstance nS nT}
    {y : LeftV nS nT → ℤ} {z : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)}
    {p : List (LeftV nS nT × RightV nS nT)} :
    IsEligibleAugmentingPath inst y z M p ↔
      IsAugmentingPath inst.graph M p ∧
        ∀ e ∈ p, y e.1 + z e.2 = inst.cost e + 1 := by
  rfl

/-- Under 1-feasibility, an edge satisfies `y u + z v = c(u, v) + 1` iff it is eligible and
unmatched (`main.tex:638, 734`). -/
theorem eligible_unmatched_iff {inst : BicliqueInstance nS nT}
    {y : LeftV nS nT → ℤ} {z : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)}
    (hfeas : IsOneFeasible inst.graph inst.cost y z M)
    {e : LeftV nS nT × RightV nS nT} :
    (inst.graph e = true ∧ y e.1 + z e.2 = inst.cost e + 1) ↔
      IsEligible inst.graph inst.cost y z M e ∧ e ∉ M := by
  rw [isOneFeasible_iff] at hfeas
  rw [isEligible_iff]
  constructor
  · rintro ⟨hG, heq⟩
    refine ⟨⟨hG, Or.inr heq⟩, fun heM => ?_⟩
    have hmatch := hfeas.2.2 e heM
    omega
  · rintro ⟨⟨hG, hM | heq⟩, hnotM⟩
    · exact absurd hM hnotM
    · exact ⟨hG, heq⟩

/-- **Maximal family of vertex-disjoint eligible augmenting paths** (`main.tex:640, 777`):
every path in `paths` is an eligible `M`-augmenting path, all left and right endpoints across all
paths are distinct (vertex-disjoint), and every eligible `M`-augmenting path shares at least one
vertex with `paths`. -/
def IsMaximalDisjointEligibleAPs (inst : BicliqueInstance nS nT)
    (y : LeftV nS nT → ℤ) (z : RightV nS nT → ℤ)
    (M : Finset (LeftV nS nT × RightV nS nT))
    (paths : List (List (LeftV nS nT × RightV nS nT))) : Prop :=
  (∀ p ∈ paths, IsEligibleAugmentingPath inst y z M p) ∧
    (paths.flatten.map Prod.fst).Nodup ∧
    (paths.flatten.map Prod.snd).Nodup ∧
    ∀ p, IsEligibleAugmentingPath inst y z M p →
      (∃ u ∈ p.map Prod.fst, u ∈ paths.flatten.map Prod.fst) ∨
      (∃ v ∈ p.map Prod.snd, v ∈ paths.flatten.map Prod.snd)

theorem isMaximalDisjointEligibleAPs_iff {inst : BicliqueInstance nS nT}
    {y : LeftV nS nT → ℤ} {z : RightV nS nT → ℤ}
    {M : Finset (LeftV nS nT × RightV nS nT)}
    {paths : List (List (LeftV nS nT × RightV nS nT))} :
    IsMaximalDisjointEligibleAPs inst y z M paths ↔
      (∀ p ∈ paths, IsEligibleAugmentingPath inst y z M p) ∧
        (paths.flatten.map Prod.fst).Nodup ∧
        (paths.flatten.map Prod.snd).Nodup ∧
        ∀ p, IsEligibleAugmentingPath inst y z M p →
          (∃ u ∈ p.map Prod.fst, u ∈ paths.flatten.map Prod.fst) ∨
          (∃ v ∈ p.map Prod.snd, v ∈ paths.flatten.map Prod.snd) := by
  rfl

end EligiblePaths

section IndicesAndTrees

variable {nS nT : ℕ}

/-- All left vertices of `LeftV nS nT` as a duplicate-free list of length `nS + nT`. -/
def allLeftV (nS nT : ℕ) : List (LeftV nS nT) :=
  (List.finRange nS).map Sum.inl ++ (List.finRange nT).map Sum.inr

theorem mem_allLeftV (u : LeftV nS nT) : u ∈ allLeftV nS nT := by
  cases u with
  | inl u => simp [allLeftV]
  | inr v => simp [allLeftV]

theorem length_allLeftV (nS nT : ℕ) : (allLeftV nS nT).length = nS + nT := by
  simp [allLeftV]

/-- Computable lookup of the left partner of `v` in `M`, if `v` is matched. -/
def matchPartner (M : Finset (LeftV nS nT × RightV nS nT)) (v : RightV nS nT) :
    Option (LeftV nS nT) :=
  (allLeftV nS nT).find? fun u => decide ((u, v) ∈ M)

theorem matchPartner_some {M : Finset (LeftV nS nT × RightV nS nT)} {v : RightV nS nT}
    {u : LeftV nS nT} (h : matchPartner M v = some u) : (u, v) ∈ M := by
  have hf := List.find?_some h
  simpa using hf

theorem matchPartner_none {M : Finset (LeftV nS nT × RightV nS nT)} {v : RightV nS nT}
    (h : matchPartner M v = none) : v ∉ matchedRight M := by
  rw [mem_matchedRight]
  rintro ⟨u, hu⟩
  have hnot := List.find?_eq_none.mp h u (mem_allLeftV u)
  simp [hu] at hnot

/-- Bijective array index `LeftV nS nT → Fin (nS + nT)` for `O(1)` left-mate lookups. -/
def leftIdx {nS nT : ℕ} : LeftV nS nT → Fin (nS + nT)
  | Sum.inl u => ⟨u.val, by omega⟩
  | Sum.inr v => ⟨nS + v.val, by omega⟩

/-- Inverse decoding `Fin (nS + nT) → LeftV nS nT` of `leftIdx`. -/
def leftOfIdx {nS nT : ℕ} (i : Fin (nS + nT)) : LeftV nS nT :=
  if h : i.val < nS then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - nS, by omega⟩

theorem leftOfIdx_leftIdx {nS nT : ℕ} (u : LeftV nS nT) :
    leftOfIdx (leftIdx u) = u := by
  cases u with
  | inl u => simp [leftIdx, leftOfIdx, u.isLt]
  | inr v =>
    have hnot : ¬ (nS + v.val < nS) := by omega
    simp [leftIdx, leftOfIdx, hnot]

theorem leftIdx_injective {nS nT : ℕ} :
    Function.Injective (leftIdx (nS := nS) (nT := nT)) := by
  intro u₁ u₂ h
  have := congrArg leftOfIdx h
  simpa [leftOfIdx_leftIdx] using this

/-- Bijective array index `RightV nS nT → Fin (nS + nT)` for `O(1)` mate-table lookups. -/
def rightIdx {nS nT : ℕ} : RightV nS nT → Fin (nS + nT)
  | Sum.inl v => ⟨v.val, by omega⟩
  | Sum.inr u => ⟨nT + u.val, by omega⟩

/-- Inverse decoding `Fin (nS + nT) → RightV nS nT` of `rightIdx`. -/
def rightOfIdx {nS nT : ℕ} (i : Fin (nS + nT)) : RightV nS nT :=
  if h : i.val < nT then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - nT, by omega⟩

theorem rightOfIdx_rightIdx {nS nT : ℕ} (v : RightV nS nT) :
    rightOfIdx (rightIdx v) = v := by
  cases v with
  | inl v => simp [rightIdx, rightOfIdx, v.isLt]
  | inr u =>
    have hnot : ¬ (nT + u.val < nT) := by omega
    simp [rightIdx, rightOfIdx, hnot]

theorem rightIdx_injective {nS nT : ℕ} :
    Function.Injective (rightIdx (nS := nS) (nT := nT)) := by
  intro v₁ v₂ h
  have := congrArg rightOfIdx h
  simpa [rightOfIdx_rightIdx] using this

/-- All right vertices of `RightV nS nT` as a duplicate-free list of length `nS + nT`. -/
def allRightV (nS nT : ℕ) : List (RightV nS nT) :=
  (List.finRange nT).map Sum.inl ++ (List.finRange nS).map Sum.inr

theorem mem_allRightV (v : RightV nS nT) : v ∈ allRightV nS nT := by
  cases v with
  | inl v => simp [allRightV]
  | inr u => simp [allRightV]

/-- Computable fallback lookup of the right partner of `u` in `M` (used only by
`MateTable.ofMatching`). -/
def matchPartnerLeft (M : Finset (LeftV nS nT × RightV nS nT)) (u : LeftV nS nT) :
    Option (RightV nS nT) :=
  (allRightV nS nT).find? fun v => decide ((u, v) ∈ M)

theorem matchPartnerLeft_some {M : Finset (LeftV nS nT × RightV nS nT)} {u : LeftV nS nT}
    {v : RightV nS nT} (h : matchPartnerLeft M u = some v) : (u, v) ∈ M := by
  have hf := List.find?_some h
  simpa using hf

theorem matchPartnerLeft_none {M : Finset (LeftV nS nT × RightV nS nT)} {u : LeftV nS nT}
    (h : matchPartnerLeft M u = none) : u ∉ matchedLeft M := by
  rw [mem_matchedLeft]
  rintro ⟨v, hv⟩
  have hnot := List.find?_eq_none.mp h v (mem_allRightV v)
  simp [hv] at hnot

/-- Two-sided `O(1)` random-access array table mapping each left vertex and each right vertex
to its matched partner in `M`, if any. -/
structure MateTable (nS nT : ℕ) where
  /-- Left-to-right mate array indexed by `leftIdx`. -/
  left : Vector (Option (RightV nS nT)) (nS + nT)
  /-- Right-to-left mate array indexed by `rightIdx`. -/
  right : Vector (Option (LeftV nS nT)) (nS + nT)

/-- Empty mate table corresponding to the empty matching `∅`. -/
def MateTable.empty (nS nT : ℕ) : MateTable nS nT where
  left := Vector.replicate (nS + nT) none
  right := Vector.replicate (nS + nT) none

/-- `O(1)` lookup of the right partner of `u` in `mate`. -/
def MateTable.getL (mate : MateTable nS nT) (u : LeftV nS nT) : Option (RightV nS nT) :=
  mate.left[(leftIdx u).val]'(leftIdx u).isLt

/-- `O(1)` lookup of the left partner of `v` in `mate`. -/
def MateTable.getR (mate : MateTable nS nT) (v : RightV nS nT) : Option (LeftV nS nT) :=
  mate.right[(rightIdx v).val]'(rightIdx v).isLt

/-- `O(1)` single-edge update setting `u ↦ some v` and `v ↦ some u`. -/
def MateTable.setPair (mate : MateTable nS nT) (u : LeftV nS nT) (v : RightV nS nT) :
    MateTable nS nT where
  left := Vector.set mate.left (leftIdx u).val (some v) (leftIdx u).isLt
  right := Vector.set mate.right (rightIdx v).val (some u) (rightIdx v).isLt

@[simp]
theorem MateTable.getL_empty (nS nT : ℕ) (u : LeftV nS nT) :
    (MateTable.empty nS nT).getL u = none := by
  simp [MateTable.empty, MateTable.getL, Vector.getElem_replicate]

@[simp]
theorem MateTable.getR_empty (nS nT : ℕ) (v : RightV nS nT) :
    (MateTable.empty nS nT).getR v = none := by
  simp [MateTable.empty, MateTable.getR, Vector.getElem_replicate]

theorem MateTable.getL_setPair_self (mate : MateTable nS nT) (u : LeftV nS nT)
    (v : RightV nS nT) :
    (mate.setPair u v).getL u = some v := by
  rcases mate with ⟨left, right⟩
  simp [MateTable.getL, MateTable.setPair, Vector.getElem_set_self]

theorem MateTable.getL_setPair_ne (mate : MateTable nS nT) {u u' : LeftV nS nT} (hu : u' ≠ u)
    (v : RightV nS nT) :
    (mate.setPair u v).getL u' = mate.getL u' := by
  have hne : (leftIdx u).val ≠ (leftIdx u').val := fun heq =>
    hu (leftIdx_injective (Fin.ext heq.symm))
  simp [MateTable.getL, MateTable.setPair, Vector.getElem_set_ne _ _ hne]

theorem MateTable.getR_setPair_self (mate : MateTable nS nT) (u : LeftV nS nT)
    (v : RightV nS nT) :
    (mate.setPair u v).getR v = some u := by
  rcases mate with ⟨left, right⟩
  simp [MateTable.getR, MateTable.setPair, Vector.getElem_set_self]

theorem MateTable.getR_setPair_ne (mate : MateTable nS nT) (u : LeftV nS nT)
    {v v' : RightV nS nT} (hv : v' ≠ v) :
    (mate.setPair u v).getR v' = mate.getR v' := by
  have hne : (rightIdx v).val ≠ (rightIdx v').val := fun heq =>
    hv (rightIdx_injective (Fin.ext heq.symm))
  simp [MateTable.getR, MateTable.setPair, Vector.getElem_set_ne _ _ hne]

/-- Update `mate` along a list of augmenting edges `es` (`O(|es|)` single-entry writes). -/
def MateTable.updateEdges (mate : MateTable nS nT) :
    List (LeftV nS nT × RightV nS nT) → MateTable nS nT
  | [] => mate
  | e :: es => MateTable.updateEdges (mate.setPair e.1 e.2) es

theorem MateTable.getL_updateEdges_of_not_mem (mate : MateTable nS nT)
    (es : List (LeftV nS nT × RightV nS nT)) {u : LeftV nS nT}
    (hu : u ∉ es.map Prod.fst) :
    (mate.updateEdges es).getL u = mate.getL u := by
  induction es generalizing mate with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hu
    rw [MateTable.updateEdges, ih _ hu.2, MateTable.getL_setPair_ne _ hu.1]

theorem MateTable.getL_updateEdges_of_mem (mate : MateTable nS nT)
    (es : List (LeftV nS nT × RightV nS nT)) (hnd : (es.map Prod.fst).Nodup)
    {u : LeftV nS nT} {v : RightV nS nT} (he : (u, v) ∈ es) :
    (mate.updateEdges es).getL u = some v := by
  induction es generalizing mate with
  | nil => cases he
  | cons e es ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | he'
    · rw [MateTable.updateEdges, MateTable.getL_updateEdges_of_not_mem _ es hnd.1,
        MateTable.getL_setPair_self]
    · exact ih _ hnd.2 he'

theorem MateTable.getR_updateEdges_of_not_mem (mate : MateTable nS nT)
    (es : List (LeftV nS nT × RightV nS nT)) {v : RightV nS nT}
    (hv : v ∉ es.map Prod.snd) :
    (mate.updateEdges es).getR v = mate.getR v := by
  induction es generalizing mate with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hv
    rw [MateTable.updateEdges, ih _ hv.2, MateTable.getR_setPair_ne _ _ hv.1]

theorem MateTable.getR_updateEdges_of_mem (mate : MateTable nS nT)
    (es : List (LeftV nS nT × RightV nS nT)) (hnd : (es.map Prod.snd).Nodup)
    {u : LeftV nS nT} {v : RightV nS nT} (he : (u, v) ∈ es) :
    (mate.updateEdges es).getR v = some u := by
  induction es generalizing mate with
  | nil => cases he
  | cons e es ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | he'
    · rw [MateTable.updateEdges, MateTable.getR_updateEdges_of_not_mem _ es hnd.1,
        MateTable.getR_setPair_self]
    · exact ih _ hnd.2 he'

private theorem eq_of_nodup_fst {α β : Type*} {l : List (α × β)} (hnd : (l.map Prod.fst).Nodup)
    {a : α} {b₁ b₂ : β} (h₁ : (a, b₁) ∈ l) (h₂ : (a, b₂) ∈ l) : b₁ = b₂ := by
  induction l with
  | nil => cases h₁
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h₁ with h₁' | h₁' <;> rcases List.mem_cons.mp h₂ with h₂' | h₂'
    · exact congrArg Prod.snd (h₁'.trans h₂'.symm)
    · have ha : x.1 = a := congrArg Prod.fst h₁'.symm
      exact absurd (ha ▸ List.mem_map.mpr ⟨(a, b₂), h₂', rfl⟩) hnd.1
    · have ha : x.1 = a := congrArg Prod.fst h₂'.symm
      exact absurd (ha ▸ List.mem_map.mpr ⟨(a, b₁), h₁', rfl⟩) hnd.1
    · exact ih hnd.2 h₁' h₂'

private theorem eq_of_nodup_snd {α β : Type*} {l : List (α × β)} (hnd : (l.map Prod.snd).Nodup)
    {a₁ a₂ : α} {b : β} (h₁ : (a₁, b) ∈ l) (h₂ : (a₂, b) ∈ l) : a₁ = a₂ := by
  induction l with
  | nil => cases h₁
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h₁ with h₁' | h₁' <;> rcases List.mem_cons.mp h₂ with h₂' | h₂'
    · exact congrArg Prod.fst (h₁'.trans h₂'.symm)
    · have hb : x.2 = b := congrArg Prod.snd h₁'.symm
      exact absurd (hb ▸ List.mem_map.mpr ⟨(a₂, b), h₂', rfl⟩) hnd.1
    · have hb : x.2 = b := congrArg Prod.snd h₂'.symm
      exact absurd (hb ▸ List.mem_map.mpr ⟨(a₁, b), h₁', rfl⟩) hnd.1
    · exact ih hnd.2 h₁' h₂'

/-- Invariant asserting that `mate` agrees pointwise with matching `M` on both sides. -/
def IsMateTable (M : Finset (LeftV nS nT × RightV nS nT)) (mate : MateTable nS nT) : Prop :=
  (∀ u v, mate.getL u = some v ↔ (u, v) ∈ M) ∧
    (∀ v u, mate.getR v = some u ↔ (u, v) ∈ M)

theorem isMateTable_empty (nS nT : ℕ) : IsMateTable (∅ : Finset _) (MateTable.empty nS nT) := by
  refine ⟨fun u v => ?_, fun v u => ?_⟩ <;> simp

theorem IsMateTable.some_mem {M : Finset (LeftV nS nT × RightV nS nT)} {mate : MateTable nS nT}
    (hm : IsMateTable M mate) {v : RightV nS nT} {u : LeftV nS nT} (h : mate.getR v = some u) :
    (u, v) ∈ M :=
  (hm.2 v u).mp h

theorem IsMateTable.none_not_mem {M : Finset (LeftV nS nT × RightV nS nT)}
    {mate : MateTable nS nT} (hm : IsMateTable M mate) {v : RightV nS nT}
    (h : mate.getR v = none) : v ∉ matchedRight M := by
  rw [mem_matchedRight]
  rintro ⟨u, hu⟩
  have hsome := (hm.2 v u).mpr hu
  rw [h] at hsome
  cases hsome

theorem IsMateTable.isNone_getL_iff {M : Finset (LeftV nS nT × RightV nS nT)}
    {mate : MateTable nS nT} (hm : IsMateTable M mate) (u : LeftV nS nT) :
    (mate.getL u).isNone = true ↔ u ∉ matchedLeft M := by
  rw [mem_matchedLeft]
  cases h : mate.getL u with
  | none =>
    simp only [Option.isNone_none, true_iff]
    rintro ⟨v, hv⟩
    have hsome := (hm.1 u v).mpr hv
    rw [h] at hsome
    cases hsome
  | some v =>
    simp only [Option.isNone_some, Bool.false_eq_true, false_iff, not_not]
    exact ⟨v, (hm.1 u v).mp h⟩

theorem isMateTable_updateEdges
    {M : Finset (LeftV nS nT × RightV nS nT)} {mate : MateTable nS nT}
    (hm : IsMateTable M mate)
    {es : List (LeftV nS nT × RightV nS nT)}
    (hndL : (es.map Prod.fst).Nodup) (hndR : (es.map Prod.snd).Nodup)
    (hcompat : ∀ u v, (u, v) ∈ M → (u ∈ matchedLeft es.toFinset ↔ v ∈ matchedRight es.toFinset)) :
    IsMateTable (augment M es.toFinset) (mate.updateEdges es) := by
  constructor
  · intro u v
    by_cases hu : u ∈ es.map Prod.fst
    · obtain ⟨e, he, heu⟩ := List.mem_map.mp hu
      have he_pair : (u, e.2) ∈ es := by
        simpa [← heu] using he
      have hget : (mate.updateEdges es).getL u = some e.2 :=
        mate.getL_updateEdges_of_mem es hndL he_pair
      rw [hget, Option.some.injEq, mem_augment]
      constructor
      · intro hve
        subst hve
        exact Or.inl (List.mem_toFinset.mpr he_pair)
      · rintro (heN | ⟨_, huNotL⟩)
        · exact eq_of_nodup_fst hndL he_pair (List.mem_toFinset.mp heN)
        · exact absurd (mem_matchedLeft.mpr ⟨e.2, List.mem_toFinset.mpr he_pair⟩) huNotL
    · have hget : (mate.updateEdges es).getL u = mate.getL u :=
        mate.getL_updateEdges_of_not_mem es hu
      have huNotL : u ∉ matchedLeft es.toFinset := by
        rw [mem_matchedLeft]
        rintro ⟨v', hv'⟩
        exact hu (List.mem_map.mpr ⟨(u, v'), List.mem_toFinset.mp hv', rfl⟩)
      rw [hget, hm.1 u v, mem_augment]
      constructor
      · intro heM
        exact Or.inr ⟨heM, huNotL⟩
      · rintro (heN | ⟨heM, _⟩)
        · exact absurd (mem_matchedLeft.mpr ⟨v, heN⟩) huNotL
        · exact heM
  · intro v u
    by_cases hv : v ∈ es.map Prod.snd
    · obtain ⟨e, he, hev⟩ := List.mem_map.mp hv
      have he_pair : (e.1, v) ∈ es := by
        simpa [← hev] using he
      have hget : (mate.updateEdges es).getR v = some e.1 :=
        mate.getR_updateEdges_of_mem es hndR he_pair
      have hvN : v ∈ matchedRight es.toFinset :=
        mem_matchedRight.mpr ⟨e.1, List.mem_toFinset.mpr he_pair⟩
      rw [hget, Option.some.injEq, mem_augment]
      constructor
      · intro hue
        subst hue
        exact Or.inl (List.mem_toFinset.mpr he_pair)
      · rintro (heN | ⟨heM, huNotL⟩)
        · exact eq_of_nodup_snd hndR he_pair (List.mem_toFinset.mp heN)
        · exact absurd ((hcompat u v heM).mpr hvN) huNotL
    · have hget : (mate.updateEdges es).getR v = mate.getR v :=
        mate.getR_updateEdges_of_not_mem es hv
      have hvNotN : v ∉ matchedRight es.toFinset := by
        rw [mem_matchedRight]
        rintro ⟨u', hu'⟩
        exact hv (List.mem_map.mpr ⟨(u', v), List.mem_toFinset.mp hu', rfl⟩)
      rw [hget, hm.2 v u, mem_augment]
      constructor
      · intro heM
        exact Or.inr ⟨heM, fun huL => hvNotN ((hcompat u v heM).mp huL)⟩
      · rintro (heN | ⟨heM, _⟩)
        · exact absurd (mem_matchedRight.mpr ⟨u, heN⟩) hvNotN
        · exact heM

/-- Build a `MateTable` from `M : Finset` (for standalone `M`-parameterized wrappers). -/
def MateTable.ofMatching (M : Finset (LeftV nS nT × RightV nS nT)) : MateTable nS nT where
  left := Vector.ofFn fun i => matchPartnerLeft M (leftOfIdx i)
  right := Vector.ofFn fun i => matchPartner M (rightOfIdx i)

theorem isMateTable_ofMatching {G : LeftV nS nT × RightV nS nT → Bool}
    {M : Finset (LeftV nS nT × RightV nS nT)} (hM : IsMatching G M) :
    IsMateTable M (MateTable.ofMatching M) := by
  constructor
  · intro u v
    have hget : (MateTable.ofMatching M).getL u = matchPartnerLeft M u := by
      simp [MateTable.ofMatching, MateTable.getL, leftOfIdx_leftIdx]
    rw [hget]
    constructor
    · exact matchPartnerLeft_some
    · intro huv
      cases hmp : matchPartnerLeft M u with
      | none => exact absurd (mem_matchedLeft.mpr ⟨v, huv⟩) (matchPartnerLeft_none hmp)
      | some v' =>
        have hv' := matchPartnerLeft_some hmp
        rw [hM.2.1 u v' v hv' huv]
  · intro v u
    have hget : (MateTable.ofMatching M).getR v = matchPartner M v := by
      simp [MateTable.ofMatching, MateTable.getR, rightOfIdx_rightIdx]
    rw [hget]
    constructor
    · exact matchPartner_some
    · intro huv
      cases hmp : matchPartner M v with
      | none => exact absurd (mem_matchedRight.mpr ⟨u, huv⟩) (matchPartner_none hmp)
      | some u' =>
        have hu' := matchPartner_some hmp
        rw [hM.2.2 u' u v hu' huv]


/-- Initial ordered list `I(u) = {k | u ∈ P_k}` of bi-clique indices containing `u ∈ R₀`
(`main.tex:749`). -/
def initIdxR (inst : BicliqueInstance nS nT) (u : Fin nS) : List (Fin inst.cliques.length) :=
  (List.finRange inst.cliques.length).filter fun k => decide (u ∈ (inst.cliques.get k).P)

/-- Initial ordered list `I(v) = {k | v ∈ Q_k}` of bi-clique indices containing `v ∈ B₀`
(`main.tex:749`). -/
def initIdxB (inst : BicliqueInstance nS nT) (v : Fin nT) : List (Fin inst.cliques.length) :=
  (List.finRange inst.cliques.length).filter fun k => decide (v ∈ (inst.cliques.get k).Q)

theorem mem_initIdxR {inst : BicliqueInstance nS nT} {u : Fin nS}
    {k : Fin inst.cliques.length} :
    k ∈ initIdxR inst u ↔ u ∈ (inst.cliques.get k).P := by
  simp [initIdxR]

theorem mem_initIdxB {inst : BicliqueInstance nS nT} {v : Fin nT}
    {k : Fin inst.cliques.length} :
    k ∈ initIdxB inst v ↔ v ∈ (inst.cliques.get k).Q := by
  simp [initIdxB]

theorem map_finRange_get_comp {α β : Type*} (l : List α) (f : α → β) :
    (List.finRange l.length).map (fun k => f (l.get k)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

private theorem sum_length_filter_finRange {α : Type*} [Fintype α] (m : ℕ)
    (p : α → Fin m → Bool) :
    ∑ a : α, ((List.finRange m).filter (p a)).length =
      ∑ k : Fin m, (Finset.univ.filter fun a : α => p a k = true).card := by
  have hlen : ∀ a : α, ((List.finRange m).filter (p a)).length =
      ∑ k : Fin m, if p a k = true then 1 else 0 := by
    intro a
    have hlist : ∀ l : List (Fin m), (l.filter (p a)).length =
        (l.map fun k => if p a k = true then 1 else 0).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons k ks ih =>
        cases hpk : p a k <;> simp [hpk, ih, add_comm]
    rw [hlist (List.finRange m), Fin.sum_univ_def]
  simp_rw [hlen]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.card_filter]

/-- Double-counting identity `∑ u, |I(u)| = ∑ |P_k|` (`main.tex:792`). -/
theorem sum_initIdxR_eq (inst : BicliqueInstance nS nT) :
    ∑ u : Fin nS, (initIdxR inst u).length = (inst.cliques.map fun b => b.P.card).sum := by
  have h1 : ∑ u : Fin nS, (initIdxR inst u).length =
      ∑ k : Fin inst.cliques.length,
        (Finset.univ.filter fun u : Fin nS => u ∈ (inst.cliques.get k).P).card := by
    simpa [initIdxR] using sum_length_filter_finRange (α := Fin nS) inst.cliques.length
      (fun u k => decide (u ∈ (inst.cliques.get k).P))
  rw [h1]
  have hfilt : ∀ k : Fin inst.cliques.length,
      (Finset.univ.filter fun u : Fin nS => u ∈ (inst.cliques.get k).P) =
        (inst.cliques.get k).P := fun k => by
    ext u; simp
  simp_rw [hfilt]
  rw [Fin.sum_univ_def]
  exact congrArg List.sum (map_finRange_get_comp inst.cliques (fun b => b.P.card))

/-- Double-counting identity `∑ v, |I(v)| = ∑ |Q_k|` (`main.tex:796`). -/
theorem sum_initIdxB_eq (inst : BicliqueInstance nS nT) :
    ∑ v : Fin nT, (initIdxB inst v).length = (inst.cliques.map fun b => b.Q.card).sum := by
  have h1 : ∑ v : Fin nT, (initIdxB inst v).length =
      ∑ k : Fin inst.cliques.length,
        (Finset.univ.filter fun v : Fin nT => v ∈ (inst.cliques.get k).Q).card := by
    simpa [initIdxB] using sum_length_filter_finRange (α := Fin nT) inst.cliques.length
      (fun v k => decide (v ∈ (inst.cliques.get k).Q))
  rw [h1]
  have hfilt : ∀ k : Fin inst.cliques.length,
      (Finset.univ.filter fun v : Fin nT => v ∈ (inst.cliques.get k).Q) =
        (inst.cliques.get k).Q := fun k => by
    ext v; simp
  simp_rw [hfilt]
  rw [Fin.sum_univ_def]
  exact congrArg List.sum (map_finRange_get_comp inst.cliques (fun b => b.Q.card))

theorem sum_initIdx_eq_coverSize (inst : BicliqueInstance nS nT) :
    (∑ u : Fin nS, (initIdxR inst u).length) + (∑ v : Fin nT, (initIdxB inst v).length) =
      inst.coverSize := by
  rw [sum_initIdxR_eq, sum_initIdxB_eq, BicliqueInstance.coverSize_eq]
  induction inst.cliques with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Key assigned to `v ∈ B₀` inside bi-clique tree `T_k`: `(w_k + 1 - z(v), v + 1)`
(`main.tex:749`). -/
def cliqueKey (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ)
    (k : Fin inst.cliques.length) (v : Fin nT) : MatchKey :=
  toLex (((inst.cliques.get k).weight : ℤ) + 1 - z (Sum.inl v), v.val + 1)

/-- Key assigned to `u ∈ B₁` inside tree `T_1`: `(w_{E1} + 1 - z(û), u + 1)` (`main.tex:749`). -/
def e1Key (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ) (u : Fin nS) : MatchKey :=
  toLex ((inst.wE1 : ℤ) + 1 - z (Sum.inr u), u.val + 1)

@[simp]
theorem ofLex_cliqueKey_fst (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ)
    (k : Fin inst.cliques.length) (v : Fin nT) :
    (ofLex (cliqueKey inst z k v)).1 =
      ((inst.cliques.get k).weight : ℤ) + 1 - z (Sum.inl v) := by rfl

@[simp]
theorem ofLex_cliqueKey_snd (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ)
    (k : Fin inst.cliques.length) (v : Fin nT) :
    (ofLex (cliqueKey inst z k v)).2 = v.val + 1 := by rfl

@[simp]
theorem ofLex_e1Key_fst (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ) (u : Fin nS) :
    (ofLex (e1Key inst z u)).1 = (inst.wE1 : ℤ) + 1 - z (Sum.inr u) := by rfl

@[simp]
theorem ofLex_e1Key_snd (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ) (u : Fin nS) :
    (ofLex (e1Key inst z u)).2 = u.val + 1 := by rfl

theorem cliqueKey_inj (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ)
    (k : Fin inst.cliques.length) : Function.Injective (cliqueKey inst z k) := by
  intro v₁ v₂ h
  have h2 := congrArg (fun x => (ofLex x).2)
    (h : cliqueKey inst z k v₁ = cliqueKey inst z k v₂)
  simp only [ofLex_cliqueKey_snd] at h2
  exact Fin.ext (by omega)

theorem e1Key_inj (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ) :
    Function.Injective (e1Key inst z) := by
  intro u₁ u₂ h
  have h2 := congrArg (fun x => (ofLex x).2) (h : e1Key inst z u₁ = e1Key inst z u₂)
  simp only [ofLex_e1Key_snd] at h2
  exact Fin.ext (by omega)

/-- Build tree `T_k` for bi-clique `k` by inserting all `v ∈ Q_k` (`main.tex:749`). -/
def buildCliqueTree (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ)
    (k : Fin inst.cliques.length) : AVLTree MatchKey × ℕ :=
  let vs := (List.finRange nT).filter fun v => decide (v ∈ (inst.cliques.get k).Q)
  avlInsertMany (vs.map (cliqueKey inst z k)) .nil

/-- Build tree `T_1` for `B_1` by inserting all `u ∈ Fin nS` (`main.tex:749`). -/
def buildE1Tree (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ) :
    AVLTree MatchKey × ℕ :=
  avlInsertMany ((List.finRange nS).map (e1Key inst z)) .nil

theorem valid_buildCliqueTree (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ)
    (k : Fin inst.cliques.length) : (buildCliqueTree inst z k).1.Valid := by
  dsimp only [buildCliqueTree]
  exact valid_avlInsertMany
    (((List.finRange nT).filter fun v => decide (v ∈ (inst.cliques.get k).Q)).map
      (cliqueKey inst z k))
    AVLTree.valid_nil

theorem elements_buildCliqueTree (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ)
    (k : Fin inst.cliques.length) :
    (buildCliqueTree inst z k).1.elements =
      (inst.cliques.get k).Q.image (cliqueKey inst z k) := by
  simp only [buildCliqueTree, elements_avlInsertMany, AVLTree.elements_nil, Finset.empty_union]
  have hQ : (inst.cliques.get k).Q.image (cliqueKey inst z k) =
      (((List.finRange nT).filter fun v => decide (v ∈ (inst.cliques.get k).Q)).map
        (cliqueKey inst z k)).toFinset := by
    ext x
    simp [List.mem_toFinset]
  exact hQ.symm

theorem visits_buildCliqueTree_le (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ)
    (k : Fin inst.cliques.length) :
    (buildCliqueTree inst z k).2 ≤
      (inst.cliques.get k).Q.card * (2 * Nat.log 2 (nT + 1) + 1) := by
  have hlen :
      ((List.finRange nT).filter fun v => decide (v ∈ (inst.cliques.get k).Q)).length =
        (inst.cliques.get k).Q.card := by
    have hnd : ((List.finRange nT).filter fun v => decide (v ∈ (inst.cliques.get k).Q)).Nodup :=
      (List.nodup_finRange nT).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext v
    simp
  have hle : (buildCliqueTree inst z k).2 ≤
      (((List.finRange nT).filter fun v => decide (v ∈ (inst.cliques.get k).Q)).map
        (cliqueKey inst z k)).length * (2 * Nat.log 2 (nT + 1) + 1) := by
    dsimp only [buildCliqueTree]
    apply visits_avlInsertMany_le _ AVLTree.valid_nil
    simp only [AVLTree.elements_nil, Finset.card_empty, zero_add, List.length_map]
    rw [hlen]
    simpa using Finset.card_le_univ (inst.cliques.get k).Q
  rw [List.length_map, hlen] at hle
  exact hle

theorem valid_buildE1Tree (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ) :
    (buildE1Tree inst z).1.Valid := by
  dsimp only [buildE1Tree]
  exact valid_avlInsertMany ((List.finRange nS).map (e1Key inst z)) AVLTree.valid_nil

theorem elements_buildE1Tree (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ) :
    (buildE1Tree inst z).1.elements =
      (Finset.univ : Finset (Fin nS)).image (e1Key inst z) := by
  simp only [buildE1Tree, elements_avlInsertMany, AVLTree.elements_nil, Finset.empty_union]
  have hE : (Finset.univ : Finset (Fin nS)).image (e1Key inst z) =
      ((List.finRange nS).map (e1Key inst z)).toFinset := by
    ext x
    simp [List.mem_toFinset]
  exact hE.symm

theorem visits_buildE1Tree_le (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ) :
    (buildE1Tree inst z).2 ≤ nS * (2 * Nat.log 2 (nS + 1) + 1) := by
  have hle : (buildE1Tree inst z).2 ≤
      ((List.finRange nS).map (e1Key inst z)).length * (2 * Nat.log 2 (nS + 1) + 1) := by
    apply visits_avlInsertMany_le _ AVLTree.valid_nil
    simp
  simpa using hle

/-- Total space used by `MATCH`: all `AVLTree` nodes (`T_k` and `T_1`), index lists `I(u)` and
`I(v)`, and linear arrays (`A_2`, `A_3`, flags) (`main.tex:751-755`). -/
def matchBuildSpace (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ) : ℕ :=
  (∑ k : Fin inst.cliques.length, (buildCliqueTree inst z k).1.numNodes) +
    (buildE1Tree inst z).1.numNodes +
    (∑ u : Fin nS, (initIdxR inst u).length) +
    (∑ v : Fin nT, (initIdxB inst v).length) +
    (nS + nT)

/-- Total construction visits of `MATCH` (`main.tex:751-755`). -/
def matchBuildVisits (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ) : ℕ :=
  (∑ k : Fin inst.cliques.length, (buildCliqueTree inst z k).2) +
    (buildE1Tree inst z).2 +
    (∑ u : Fin nS, (initIdxR inst u).length) +
    (∑ v : Fin nT, (initIdxB inst v).length) +
    (nS + nT)

/-- **Observation (`main.tex:751-753`)**: `MATCH` uses `O(n + coverSize)` space and
`O((n + coverSize) log n)` construction time. -/
theorem matchDS_build_space_and_time (inst : BicliqueInstance nS nT)
    (z : RightV nS nT → ℤ) :
    matchBuildSpace inst z ≤ 2 * inst.coverSize + 2 * (nS + nT) ∧
    matchBuildVisits inst z ≤
      (inst.coverSize + (nS + nT)) * (2 * Nat.log 2 (nS + nT + 1) + 2) := by
  have hQ_sum : (∑ k : Fin inst.cliques.length, (inst.cliques.get k).Q.card) =
      (inst.cliques.map fun b => b.Q.card).sum := by
    rw [Fin.sum_univ_def]
    exact congrArg List.sum (map_finRange_get_comp inst.cliques (fun b => b.Q.card))
  have hQ_le_cov : (∑ k : Fin inst.cliques.length, (inst.cliques.get k).Q.card) ≤
      inst.coverSize := by
    rw [hQ_sum, ← sum_initIdxB_eq, ← sum_initIdx_eq_coverSize]
    omega
  have hnodes_k : ∀ k : Fin inst.cliques.length,
      (buildCliqueTree inst z k).1.numNodes ≤ (inst.cliques.get k).Q.card := by
    intro k
    rw [← AVLTree.card_elements (valid_buildCliqueTree inst z k).ordered,
      elements_buildCliqueTree]
    exact Finset.card_image_le
  have hnodes_1 : (buildE1Tree inst z).1.numNodes ≤ nS := by
    rw [← AVLTree.card_elements (valid_buildE1Tree inst z).ordered, elements_buildE1Tree]
    exact Finset.card_image_le.trans (by simp)
  constructor
  · unfold matchBuildSpace
    have hs1 : ∑ k : Fin inst.cliques.length, (buildCliqueTree inst z k).1.numNodes ≤
        ∑ k : Fin inst.cliques.length, (inst.cliques.get k).Q.card :=
      Finset.sum_le_sum fun k _ => hnodes_k k
    have hidx := sum_initIdx_eq_coverSize inst
    omega
  · unfold matchBuildVisits
    have hlogT : Nat.log 2 (nT + 1) ≤ Nat.log 2 (nS + nT + 1) := Nat.log_mono_right (by omega)
    have hlogS : Nat.log 2 (nS + 1) ≤ Nat.log 2 (nS + nT + 1) := Nat.log_mono_right (by omega)
    have hv1 : ∑ k : Fin inst.cliques.length, (buildCliqueTree inst z k).2 ≤
        (∑ k : Fin inst.cliques.length, (inst.cliques.get k).Q.card) *
          (2 * Nat.log 2 (nS + nT + 1) + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => (visits_buildCliqueTree_le inst z k).trans ?_
      exact Nat.mul_le_mul_left _ (by omega)
    have hv2 : (buildE1Tree inst z).2 ≤ nS * (2 * Nat.log 2 (nS + nT + 1) + 1) :=
      (visits_buildE1Tree_le inst z).trans (Nat.mul_le_mul_left _ (by omega))
    have hv1' : ∑ k : Fin inst.cliques.length, (buildCliqueTree inst z k).2 ≤
        inst.coverSize * (2 * Nat.log 2 (nS + nT + 1) + 1) :=
      hv1.trans (Nat.mul_le_mul_right _ hQ_le_cov)
    have hidx := sum_initIdx_eq_coverSize inst
    calc (∑ k : Fin inst.cliques.length, (buildCliqueTree inst z k).2) +
          (buildE1Tree inst z).2 +
          (∑ u : Fin nS, (initIdxR inst u).length) +
          (∑ v : Fin nT, (initIdxB inst v).length) + (nS + nT)
        ≤ inst.coverSize * (2 * Nat.log 2 (nS + nT + 1) + 1) +
          (nS + nT) * (2 * Nat.log 2 (nS + nT + 1) + 1) + inst.coverSize + (nS + nT) := by
            have hns_le : nS * (2 * Nat.log 2 (nS + nT + 1) + 1) ≤
                (nS + nT) * (2 * Nat.log 2 (nS + nT + 1) + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
      _ = (inst.coverSize + (nS + nT)) * (2 * Nat.log 2 (nS + nT + 1) + 2) := by ring

/-- Erase `v ∈ B₀` from all trees `T_k` with `k ∈ ks`, accumulating `AVLTree.eraseVisits + 1`. -/
def eraseFromCliques (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ)
    (v : Fin nT) : List (Fin inst.cliques.length) →
    (Fin inst.cliques.length → AVLTree MatchKey) →
    (Fin inst.cliques.length → AVLTree MatchKey) × ℕ
  | [], trees => (trees, 0)
  | k :: rest, trees =>
    let key := cliqueKey inst z k v
    let t := trees k
    let vis := AVLTree.eraseVisits key t + 1
    let trees' := Function.update trees k (AVLTree.erase key t)
    let res := eraseFromCliques inst z v rest trees'
    (res.1, vis + res.2)

theorem valid_eraseFromCliques (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ)
    (v : Fin nT) (ks : List (Fin inst.cliques.length))
    {trees : Fin inst.cliques.length → AVLTree MatchKey}
    (ht : ∀ j, (trees j).Valid) :
    ∀ j, ((eraseFromCliques inst z v ks trees).1 j).Valid := by
  induction ks generalizing trees with
  | nil => exact ht
  | cons k rest ih =>
    intro j
    change ((eraseFromCliques inst z v rest _).1 j).Valid
    apply ih
    intro i
    by_cases hi : i = k
    · subst hi
      simp only [Function.update_self]
      exact AVLTree.valid_erase (ht i) _
    · simp only [Function.update_of_ne hi]
      exact ht i

theorem elements_eraseFromCliques (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ)
    (v : Fin nT) (ks : List (Fin inst.cliques.length))
    {trees : Fin inst.cliques.length → AVLTree MatchKey}
    (ht : ∀ j, (trees j).Valid) (j : Fin inst.cliques.length) :
    ((eraseFromCliques inst z v ks trees).1 j).elements =
      if j ∈ ks then (trees j).elements.erase (cliqueKey inst z j v) else (trees j).elements := by
  induction ks generalizing trees with
  | nil => simp [eraseFromCliques]
  | cons k rest ih =>
    have ht' : ∀ i,
        (Function.update trees k (AVLTree.erase (cliqueKey inst z k v) (trees k)) i).Valid := by
      intro i
      by_cases hi : i = k
      · subst hi; simp only [Function.update_self]; exact AVLTree.valid_erase (ht i) _
      · simp only [Function.update_of_ne hi]; exact ht i
    simp only [eraseFromCliques, List.mem_cons]
    rw [ih ht']
    by_cases hjk : j = k
    · subst hjk
      simp only [Function.update_self, AVLTree.elements_erase (ht j).ordered, true_or, ↓reduceIte]
      split_ifs
      · exact Finset.erase_idem
      · rfl
    · simp only [Function.update_of_ne hjk, hjk, false_or]

theorem visits_eraseFromCliques_le (inst : BicliqueInstance nS nT) (z : RightV nS nT → ℤ)
    (v : Fin nT) (ks : List (Fin inst.cliques.length))
    {trees : Fin inst.cliques.length → AVLTree MatchKey}
    (ht : ∀ j, (trees j).Valid)
    (hcard : ∀ j, (trees j).elements.card ≤ nT) :
    (eraseFromCliques inst z v ks trees).2 ≤ ks.length * (2 * Nat.log 2 (nT + 1) + 1) := by
  induction ks generalizing trees with
  | nil => simp [eraseFromCliques]
  | cons k rest ih =>
    simp only [eraseFromCliques, List.length_cons]
    have hv : AVLTree.eraseVisits (cliqueKey inst z k v) (trees k) + 1 ≤
        2 * Nat.log 2 (nT + 1) + 1 := by
      have h1 := AVLTree.eraseVisits_le_cachedHeight (ht k).heightConsistent (cliqueKey inst z k v)
      have h2 := (ht k).cachedHeight_le_two_mul_log
      have h3 : Nat.log 2 ((trees k).elements.card + 1) ≤ Nat.log 2 (nT + 1) :=
        Nat.log_mono_right (by have := hcard k; omega)
      omega
    have ht' : ∀ i,
        (Function.update trees k (AVLTree.erase (cliqueKey inst z k v) (trees k)) i).Valid := by
      intro i
      by_cases hi : i = k
      · subst hi; simp only [Function.update_self]; exact AVLTree.valid_erase (ht i) _
      · simp only [Function.update_of_ne hi]; exact ht i
    have hcard' : ∀ i,
        (Function.update trees k (AVLTree.erase (cliqueKey inst z k v) (trees k)) i).elements.card ≤
          nT := by
      intro i
      by_cases hi : i = k
      · subst hi
        simp only [Function.update_self, AVLTree.elements_erase (ht i).ordered]
        exact (Finset.card_erase_le).trans (hcard i)
      · simp only [Function.update_of_ne hi]
        exact hcard i
    have hrest := ih ht' hcard'
    calc AVLTree.eraseVisits (cliqueKey inst z k v) (trees k) + 1 +
          (eraseFromCliques inst z v rest _).2
        ≤ (2 * Nat.log 2 (nT + 1) + 1) + rest.length * (2 * Nat.log 2 (nT + 1) + 1) := by omega
      _ = (rest.length + 1) * (2 * Nat.log 2 (nT + 1) + 1) := by ring

end IndicesAndTrees

end Papers.arxiv_2109_07524
