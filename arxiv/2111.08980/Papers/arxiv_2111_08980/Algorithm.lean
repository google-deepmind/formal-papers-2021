module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iztok Banič, Andrej Taranenko, "Span of a
   Graph: Keeping the Safety Distance", arXiv:2111.08980, https://arxiv.org/abs/2111.08980, DOI:
   https://doi.org/10.46298/dmtcs.9859. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08980.AlgorithmCore
public import Cslib.Algorithms.Lean.TimeM

/-!
# Time-Instrumented Graph-Span Algorithms (`arXiv:2111.08980`)

This module instruments the algorithms of Section 5 of Banič and Taranenko, *Span of a Graph:
Keeping the Safety Distance* (`arXiv:2111.08980v5`, DMTCS 25:1, 2023) in the `TimeM ℕ` cost monad
(`Cslib.Algorithms.Lean.TimeM`), proving that the instrumented `Finset` algorithms return the
exact same values as `existsSafeWalkAtGivenDistance` and `computeSpan` while executing within
explicit `O(n^4)` (`≤ 11 * n^4`) and `O(n^5)` (`≤ 16 * n^5`) operation bounds.

## Main declarations

- **Timed Finset combinators**: `anyTimed`, `allTimed`, `filterTimed`, `tickFinset`.
- **Timed all-pairs BFS and radius**: `bfsLayerExpandM`, `bfsDistFromAuxM`, `bfsDistFromM`,
  `allPairsDistM`, `computeEccentFromDistM`, `computeRadiusM`.
- **Timed decision algorithm (`algCheckWalkD`, `thm:algD`)**: `safeVertsFromDistM`,
  `safeLayerExpandM`, `safeComponentInAuxM`, `safeComponentInM`, `componentSpansVertsM`,
  `labeledProjEdgesM`, `componentSpansEdgesM`, `componentSpansM`, `scanComponentsM`,
  `existsSafeWalkAtGivenDistanceM`, `algCheckWalkDSteps`, `algCheckWalkDSteps_le`.
- **Timed span algorithm (`algSpan`, `thm:algComputeSpan`)**: `computeSpanAuxM`,
  `computeSpanM`, `algSpanAuxSteps`, `algSpanSteps`, `algSpanSteps_le`.
- **Executable `TimeM` witness**: `timeM_complete3_witness`.

## Source correspondence

Corresponds to `dmtcs-final.tex` (`arXiv:2111.08980v5`):
- Section 5 (`dmtcs-final.tex`, lines 715–791): complexity proofs for Theorem `thm:algD`
  (lines 756–764) and Theorem `thm:algComputeSpan` (lines 784–790).

## Formalization Notes

Every elementary Finset scan, adjacency test, set-membership check, distance-table update, and
worklist inspection charges a unit tick directly inside the computable `TimeM ℕ` execution, and
`algCheckWalkDSteps` / `algSpanSteps` are defined directly as `.time` of the instrumented procedures
over `Finset.univ.toList`.
-/

public section

namespace Papers.arxiv_2111_08980

open Cslib.Algorithms.Lean TimeM SimpleGraph

private local instance instCommHAddNat : Std.Commutative (fun x y : ℕ ↦ x + y) := ⟨Nat.add_comm⟩
private local instance instAssocHAddNat : Std.Associative (fun x y : ℕ ↦ x + y) := ⟨Nat.add_assoc⟩

/-! ### 1. Timed Finset Fold Combinators -/

section TimedCombinators

/-- Unit-cost clock tick in `TimeM ℕ`. -/
@[expose] def tick1 : TimeM ℕ Unit := ⟨(), 1⟩

private lemma time_tick1 : tick1.time = 1 := rfl

@[simp] private lemma ret_timeM_bind {α : Type*} {β : Type*} (m : TimeM ℕ α)
    (f : α → TimeM ℕ β) : (TimeM.bind m f).ret = (f m.ret).ret := rfl

@[simp] private lemma time_timeM_bind {α : Type*} {β : Type*} (m : TimeM ℕ α)
    (f : α → TimeM ℕ β) : (TimeM.bind m f).time = m.time + (f m.ret).time := rfl

private def orTimeM (a b : TimeM ℕ Bool) : TimeM ℕ Bool :=
  ⟨a.ret || b.ret, a.time + b.time⟩

private def andTimeM (a b : TimeM ℕ Bool) : TimeM ℕ Bool :=
  ⟨a.ret && b.ret, a.time + b.time⟩

private def unionTimeM {α : Type*} [DecidableEq α] (a b : TimeM ℕ (Finset α)) :
    TimeM ℕ (Finset α) :=
  ⟨a.ret ∪ b.ret, a.time + b.time⟩

private def unitTimeM (a b : TimeM ℕ Unit) : TimeM ℕ Unit :=
  ⟨(), a.time + b.time⟩

private def maxNatTimeM (a b : TimeM ℕ ℕ) : TimeM ℕ ℕ :=
  ⟨max a.ret b.ret, a.time + b.time⟩

private def minOpt (a b : Option ℕ) : Option ℕ :=
  match a, b with
  | none, x => x
  | x, none => x
  | some x, some y => some (min x y)

private def minOptTimeM (a b : TimeM ℕ (Option ℕ)) : TimeM ℕ (Option ℕ) :=
  ⟨minOpt a.ret b.ret, a.time + b.time⟩

private local instance instCommOrBool : Std.Commutative (fun a b : Bool ↦ a || b) :=
  ⟨Bool.or_comm⟩
private local instance instAssocOrBool : Std.Associative (fun a b : Bool ↦ a || b) :=
  ⟨Bool.or_assoc⟩
private local instance instCommAndBool : Std.Commutative (fun a b : Bool ↦ a && b) :=
  ⟨Bool.and_comm⟩
private local instance instAssocAndBool : Std.Associative (fun a b : Bool ↦ a && b) :=
  ⟨Bool.and_assoc⟩

private local instance instCommOrTimeM : Std.Commutative orTimeM :=
  ⟨fun a b ↦ TimeM.ext (Bool.or_comm a.ret b.ret) (Nat.add_comm a.time b.time)⟩

private local instance instAssocOrTimeM : Std.Associative orTimeM :=
  ⟨fun a b c ↦ TimeM.ext (Bool.or_assoc a.ret b.ret c.ret) (Nat.add_assoc a.time b.time c.time)⟩

private local instance instCommAndTimeM : Std.Commutative andTimeM :=
  ⟨fun a b ↦ TimeM.ext (Bool.and_comm a.ret b.ret) (Nat.add_comm a.time b.time)⟩

private local instance instAssocAndTimeM : Std.Associative andTimeM :=
  ⟨fun a b c ↦ TimeM.ext (Bool.and_assoc a.ret b.ret c.ret) (Nat.add_assoc a.time b.time c.time)⟩

private local instance instCommUnionTimeM {α : Type*} [DecidableEq α] :
    Std.Commutative (unionTimeM (α := α)) :=
  ⟨fun a b ↦ TimeM.ext (Finset.union_comm a.ret b.ret) (Nat.add_comm a.time b.time)⟩

private local instance instAssocUnionTimeM {α : Type*} [DecidableEq α] :
    Std.Associative (unionTimeM (α := α)) :=
  ⟨fun a b c ↦ TimeM.ext (Finset.union_assoc a.ret b.ret c.ret)
    (Nat.add_assoc a.time b.time c.time)⟩

private local instance instCommUnitTimeM : Std.Commutative unitTimeM :=
  ⟨fun a b ↦ TimeM.ext rfl (Nat.add_comm a.time b.time)⟩

private local instance instAssocUnitTimeM : Std.Associative unitTimeM :=
  ⟨fun a b c ↦ TimeM.ext rfl (Nat.add_assoc a.time b.time c.time)⟩

private local instance instCommUnion {α : Type*} [DecidableEq α] :
    Std.Commutative (fun a b : Finset α ↦ a ∪ b) :=
  ⟨Finset.union_comm⟩

private local instance instAssocUnion {α : Type*} [DecidableEq α] :
    Std.Associative (fun a b : Finset α ↦ a ∪ b) :=
  ⟨Finset.union_assoc⟩

/-- Timed existential scan over a `Finset`, accumulating the time cost of all elements. -/
def anyTimed {α : Type*} (s : Finset α) (f : α → TimeM ℕ Bool) : TimeM ℕ Bool :=
  s.fold orTimeM ⟨false, 0⟩ f

private lemma anyTimed_ret {α : Type*} (s : Finset α) (f : α → TimeM ℕ Bool) :
    (anyTimed s f).ret = true ↔ ∃ x ∈ s, (f x).ret = true := by
  have hhom : (anyTimed s f).ret = s.fold (· || ·) false (fun x ↦ (f x).ret) := by
    rw [anyTimed]
    exact (Finset.fold_hom (op := orTimeM) (op' := (· || ·))
      (m := TimeM.ret) (b := ⟨false, 0⟩) (f := f) (s := s) fun _ _ ↦ rfl).symm
  rw [hhom]
  clear hhom
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    simp [ih]

private lemma anyTimed_time {α : Type*} (s : Finset α) (f : α → TimeM ℕ Bool) :
    (anyTimed s f).time = ∑ x ∈ s, (f x).time := by
  have hhom := (Finset.fold_hom (op := orTimeM) (op' := (· + ·))
    (m := TimeM.time) (b := ⟨false, 0⟩) (f := f) (s := s) fun _ _ ↦ rfl).symm
  rw [anyTimed, hhom, ← Finset.sum_eq_fold]

/-- Timed universal scan over a `Finset`, accumulating the time cost of all elements. -/
def allTimed {α : Type*} (s : Finset α) (f : α → TimeM ℕ Bool) : TimeM ℕ Bool :=
  s.fold andTimeM ⟨true, 0⟩ f

private lemma allTimed_ret {α : Type*} (s : Finset α) (f : α → TimeM ℕ Bool) :
    (allTimed s f).ret = true ↔ ∀ x ∈ s, (f x).ret = true := by
  have hhom : (allTimed s f).ret = s.fold (· && ·) true (fun x ↦ (f x).ret) := by
    rw [allTimed]
    exact (Finset.fold_hom (op := andTimeM) (op' := (· && ·))
      (m := TimeM.ret) (b := ⟨true, 0⟩) (f := f) (s := s) fun _ _ ↦ rfl).symm
  rw [hhom]
  clear hhom
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    simp [ih]

private lemma allTimed_time {α : Type*} (s : Finset α) (f : α → TimeM ℕ Bool) :
    (allTimed s f).time = ∑ x ∈ s, (f x).time := by
  have hhom := (Finset.fold_hom (op := andTimeM) (op' := (· + ·))
    (m := TimeM.time) (b := ⟨true, 0⟩) (f := f) (s := s) fun _ _ ↦ rfl).symm
  rw [allTimed, hhom, ← Finset.sum_eq_fold]

/-- Timed filter over a `Finset`, accumulating the time cost of testing each element. -/
def filterTimed {α : Type*} [DecidableEq α] (s : Finset α) (p : α → TimeM ℕ Bool) :
    TimeM ℕ (Finset α) :=
  s.fold unionTimeM ⟨∅, 0⟩ fun x ↦
    TimeM.bind (p x) fun ok ↦ pure (if ok then {x} else (∅ : Finset α))

private lemma filterTimed_ret {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → TimeM ℕ Bool) :
    (filterTimed s p).ret = s.filter fun x ↦ (p x).ret := by
  have hhom : (filterTimed s p).ret =
      s.fold (· ∪ ·) (∅ : Finset α) (fun x ↦ if (p x).ret then {x} else (∅ : Finset α)) := by
    have hf := (Finset.fold_hom (op := unionTimeM (α := α)) (op' := (· ∪ ·))
      (m := TimeM.ret) (b := ⟨∅, 0⟩)
      (f := fun x ↦ TimeM.bind (p x) fun ok ↦ pure (if ok then {x} else (∅ : Finset α)))
      (s := s) fun _ _ ↦ rfl).symm
    rw [filterTimed, hf]
    rfl
  rw [hhom]
  clear hhom
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, ih, Finset.filter_insert]
    split_ifs <;> simp

private lemma filterTimed_time {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → TimeM ℕ Bool) :
    (filterTimed s p).time = ∑ x ∈ s, (p x).time := by
  have hhom := (Finset.fold_hom (op := unionTimeM (α := α)) (op' := (· + ·))
    (m := TimeM.time) (b := ⟨∅, 0⟩)
    (f := fun x ↦ TimeM.bind (p x) fun ok ↦ pure (if ok then {x} else (∅ : Finset α)))
    (s := s) fun _ _ ↦ rfl).symm
  rw [filterTimed, hhom, ← Finset.sum_eq_fold]
  simp

/-- Timed iteration charging `1` tick for each element of a `Finset`. -/
def tickFinset {α : Type*} (s : Finset α) : TimeM ℕ Unit :=
  s.fold unitTimeM ⟨(), 0⟩ fun _ ↦ tick1

private lemma tickFinset_time {α : Type*} (s : Finset α) :
    (tickFinset s).time = s.card := by
  have hhom := (Finset.fold_hom (op := unitTimeM) (op' := (· + ·))
    (m := TimeM.time) (b := ⟨(), 0⟩) (f := fun _ ↦ tick1) (s := s)
    fun _ _ ↦ rfl).symm
  rw [tickFinset, hhom, ← Finset.sum_eq_fold]
  simp [time_tick1]

end TimedCombinators

/-! ### 2. Timed All-Pairs BFS and Radius -/

section TimedBFS

private local instance instCommMaxNatTimeM : Std.Commutative maxNatTimeM :=
  ⟨fun a b ↦ TimeM.ext (Nat.max_comm a.ret b.ret) (Nat.add_comm a.time b.time)⟩

private local instance instAssocMaxNatTimeM : Std.Associative maxNatTimeM :=
  ⟨fun a b c ↦ TimeM.ext (Nat.max_assoc a.ret b.ret c.ret) (Nat.add_assoc a.time b.time c.time)⟩

private local instance instCommMinOpt : Std.Commutative minOpt :=
  ⟨fun a b ↦ by cases a <;> cases b <;> simp [minOpt, Nat.min_comm]⟩

private local instance instAssocMinOpt : Std.Associative minOpt :=
  ⟨fun a b c ↦ by cases a <;> cases b <;> cases c <;> simp [minOpt, Nat.min_assoc]⟩

private local instance instCommMinOptTimeM : Std.Commutative minOptTimeM :=
  ⟨fun a b ↦ TimeM.ext (Std.Commutative.comm (op := minOpt) a.ret b.ret)
    (Nat.add_comm a.time b.time)⟩

private local instance instAssocMinOptTimeM : Std.Associative minOptTimeM :=
  ⟨fun a b c ↦ TimeM.ext (Std.Associative.assoc (op := minOpt) a.ret b.ret c.ret)
    (Nat.add_assoc a.time b.time c.time)⟩

private def maxDistMapTimeM {V : Type*} (a b : TimeM ℕ (V → V → ℕ)) :
    TimeM ℕ (V → V → ℕ) :=
  ⟨fun u v ↦ max (a.ret u v) (b.ret u v), a.time + b.time⟩

private local instance instCommMaxDistMapTimeM {V : Type*} :
    Std.Commutative (maxDistMapTimeM (V := V)) :=
  ⟨fun a b ↦ TimeM.ext (funext fun u ↦ funext fun v ↦ Nat.max_comm (a.ret u v) (b.ret u v))
    (Nat.add_comm a.time b.time)⟩

private local instance instAssocMaxDistMapTimeM {V : Type*} :
    Std.Associative (maxDistMapTimeM (V := V)) :=
  ⟨fun a b c ↦ TimeM.ext
    (funext fun u ↦ funext fun v ↦ Nat.max_assoc (a.ret u v) (b.ret u v) (c.ret u v))
    (Nat.add_assoc a.time b.time c.time)⟩

/-- Timed eccentricity of vertex `u` computed from an already built distance table. -/
def computeEccentFromDistM {V : Type*} [Fintype V] (distMap : V → V → ℕ) (u : V) :
    TimeM ℕ ℕ :=
  (Finset.univ : Finset V).fold maxNatTimeM ⟨0, 0⟩ fun v ↦
    TimeM.bind tick1 fun _ ↦ ⟨distMap u v, 0⟩

private lemma computeEccentFromDistM_ret {V : Type*} [Fintype V]
    (distMap : V → V → ℕ) (u : V) :
    (computeEccentFromDistM distMap u).ret = Finset.univ.sup fun v ↦ distMap u v := by
  have hhom := (Finset.fold_hom (op := maxNatTimeM) (op' := max)
    (m := TimeM.ret) (b := ⟨0, 0⟩)
    (f := fun v ↦ TimeM.bind tick1 fun _ ↦ ⟨distMap u v, 0⟩)
    (s := Finset.univ) fun _ _ ↦ rfl).symm
  rw [computeEccentFromDistM, hhom]
  rfl

private lemma computeEccentFromDistM_time {V : Type*} [Fintype V]
    (distMap : V → V → ℕ) (u : V) :
    (computeEccentFromDistM distMap u).time = Fintype.card V := by
  have hhom := (Finset.fold_hom (op := maxNatTimeM) (op' := (· + ·))
    (m := TimeM.time) (b := ⟨0, 0⟩)
    (f := fun v ↦ TimeM.bind tick1 fun _ ↦ ⟨distMap u v, 0⟩)
    (s := Finset.univ) fun _ _ ↦ rfl).symm
  rw [computeEccentFromDistM, hhom, ← Finset.sum_eq_fold]
  simp [time_tick1]

private lemma fold_minOpt_eq_inf' {α : Type*} (s : Finset α)
    (hs : s.Nonempty) (f : α → ℕ) :
    s.fold minOpt none (fun x ↦ some (f x)) = some (s.inf' hs f) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    by_cases hsn : s.Nonempty
    · rw [ih hsn]
      have hinf : (insert a s).inf' hs f = min (f a) (s.inf' hsn f) := by
        refine le_antisymm (le_min (Finset.inf'_le f (Finset.mem_insert_self a s))
          (Finset.le_inf' hsn _ fun x hx ↦ Finset.inf'_le f (Finset.mem_insert_of_mem hx)))
          (Finset.le_inf' hs _ fun x hx ↦ ?_)
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (Finset.inf'_le f hx)
      rw [hinf, minOpt]
    · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsn
      subst hse
      simp [minOpt]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Timed BFS layer expansion computing all unvisited neighbors of `frontier` in `H`. -/
def bfsLayerExpandM (H : SimpleGraph V) [DecidableRel H.Adj]
    (visited frontier : Finset V) : TimeM ℕ (Finset V) :=
  filterTimed (Finset.univ : Finset V) fun w ↦
    TimeM.bind tick1 fun _ ↦
      if w ∈ visited then pure false
      else anyTimed frontier fun x ↦
        TimeM.bind tick1 fun _ ↦ pure (decide (H.Adj x w))

private lemma mem_bfsLayerExpandM_ret (H : SimpleGraph V) [DecidableRel H.Adj]
    (visited frontier : Finset V) (w : V) :
    w ∈ (bfsLayerExpandM H visited frontier).ret ↔
      w ∉ visited ∧ ∃ x ∈ frontier, H.Adj x w := by
  rw [bfsLayerExpandM, filterTimed_ret, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, ret_timeM_bind]
  split_ifs with hw
  · simp [hw]
  · simp [hw, anyTimed_ret]

private lemma bfsLayerExpandM_time_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (visited frontier : Finset V) (hfr : frontier.Nonempty) :
    (bfsLayerExpandM H visited frontier).time ≤ 2 * frontier.card * Fintype.card V := by
  rw [bfsLayerExpandM, filterTimed_time]
  have h1 : 1 ≤ frontier.card := hfr.card_pos
  calc ∑ w : V, (TimeM.bind tick1 fun _ ↦
          if w ∈ visited then pure false
          else anyTimed frontier fun x ↦
            TimeM.bind tick1 fun _ ↦ pure (decide (H.Adj x w))).time
      ≤ ∑ _w : V, (1 + frontier.card) := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        simp only [time_timeM_bind, time_tick1]
        split_ifs
        · simp
        · simp [anyTimed_time, time_tick1]
    _ ≤ ∑ _w : V, 2 * frontier.card := Finset.sum_le_sum fun _ _ ↦ by omega
    _ = 2 * frontier.card * Fintype.card V := by simp [Nat.mul_comm]

/-- Tail-recursive frontier BFS computing shortest-path distances from a source vertex in `H`. -/
def bfsDistFromAuxM (H : SimpleGraph V) [DecidableRel H.Adj] :
    ℕ → ℕ → Finset V → Finset V → (V → ℕ) → TimeM ℕ (V → ℕ)
  | 0, _, _, _, distMap => ⟨distMap, 0⟩
  | fuel + 1, d, visited, frontier, distMap =>
    if frontier.Nonempty then
      TimeM.bind (bfsLayerExpandM H visited frontier) fun next ↦
        TimeM.bind (tickFinset next) fun _ ↦
          let distMap' : V → ℕ := fun w ↦ if w ∈ next then d + 1 else distMap w
          bfsDistFromAuxM H fuel (d + 1) (visited ∪ next) next distMap'
    else
      ⟨distMap, 0⟩

private lemma bfsDistFromAuxM_ret (H : SimpleGraph V) [DecidableRel H.Adj] (u : V)
    (fuel d : ℕ) (hbound : d + fuel = Fintype.card V)
    (visited frontier : Finset V)
    (hvis : visited = bfsBall H u d)
    (hfr_sub : frontier ⊆ visited)
    (hfr_bd : ∀ x ∈ visited, ∀ w, H.Adj x w → w ∉ visited → x ∈ frontier)
    (distMap : V → ℕ)
    (hmap : ∀ w, distMap w = if w ∈ visited then computeDist H u w else 0) :
    ∀ w, (bfsDistFromAuxM H fuel d visited frontier distMap).ret w = computeDist H u w := by
  induction fuel generalizing d visited frontier distMap with
  | zero =>
    intro w
    change distMap w = computeDist H u w
    have hd : d = Fintype.card V := by omega
    subst hd
    rw [hmap w]
    split_ifs with hw
    · rfl
    · exact (computeDist_eq_zero_of_not_mem_bfsBall H u w (hvis ▸ hw)).symm
  | succ fuel ih =>
    intro w
    dsimp [bfsDistFromAuxM]
    split_ifs with hfr
    · simp only [ret_timeM_bind]
      set next := (bfsLayerExpandM H visited frontier).ret
      have hvis' : visited ∪ next = bfsBall H u (d + 1) := by
        ext y
        rw [Finset.mem_union, mem_bfsLayerExpandM_ret, bfsBall_succ, mem_bfsStep_iff, hvis]
        constructor
        · rintro (hy | ⟨_, x, hx, hxy⟩)
          · exact Or.inl hy
          · exact Or.inr ⟨x, hvis ▸ hfr_sub hx, hxy⟩
        · rintro (hy | ⟨x, hx, hxy⟩)
          · exact Or.inl hy
          · by_cases hy' : y ∈ bfsBall H u d
            · exact Or.inl hy'
            · exact Or.inr ⟨hy', x, hfr_bd x (hvis ▸ hx) y hxy (hvis ▸ hy'), hxy⟩
      have hnext_sub : next ⊆ visited ∪ next := Finset.subset_union_right
      have hnext_bd : ∀ x ∈ visited ∪ next, ∀ z, H.Adj x z → z ∉ visited ∪ next → x ∈ next := by
        intro x hx z hxz hz
        rcases Finset.mem_union.mp hx with hxV | hxN
        · exfalso
          apply hz
          rw [hvis', bfsBall_succ, mem_bfsStep_iff, ← hvis]
          exact Or.inr ⟨x, hxV, hxz⟩
        · exact hxN
      have hmap' : ∀ z, (if z ∈ next then d + 1 else distMap z) =
          if z ∈ visited ∪ next then computeDist H u z else 0 := by
        intro z
        by_cases hzN : z ∈ next
        · have hz_not_vis : z ∉ visited :=
            ((mem_bfsLayerExpandM_ret H visited frontier z).mp hzN).1
          have hz_ball : z ∈ bfsBall H u (d + 1) := hvis' ▸ Finset.mem_union_right _ hzN
          have hz_min : ∀ j < d + 1, z ∉ bfsBall H u j := fun j hj ↦ by
            intro hmem
            have hle : z ∈ bfsBall H u d := bfsBall_subset_of_le H u (Nat.lt_succ_iff.mp hj) hmem
            exact hz_not_vis (hvis ▸ hle)
          have hcd : computeDist H u z = d + 1 :=
            computeDist_eq_of_mem_bfsBall H u z (by omega) hz_ball hz_min
          simp [hzN, hcd]
        · simp [hzN, hmap z]
      exact ih (d + 1) (by omega) (visited ∪ next) next hvis' hnext_sub hnext_bd _ hmap' w
    · simp only [hmap w]
      have hstep : bfsBall H u (d + 1) = bfsBall H u d := by
        ext y
        rw [bfsBall_succ, mem_bfsStep_iff]
        constructor
        · rintro (hy | ⟨x, hx, hxy⟩)
          · exact hy
          · by_contra hy'
            have hxF := hfr_bd x (hvis ▸ hx) y hxy (hvis ▸ hy')
            exact hfr ⟨x, hxF⟩
        · exact Or.inl
      have hfin : bfsBall H u (Fintype.card V) = bfsBall H u d := by
        have hadd : d + fuel + 1 = Fintype.card V := hbound
        rw [← hadd, Nat.add_assoc]
        exact bfsBall_add_eq_of_succ_eq H u hstep (fuel + 1)
      split_ifs with hw
      · rfl
      · exact (computeDist_eq_zero_of_not_mem_bfsBall H u w (hfin ▸ hvis ▸ hw)).symm

private lemma bfsDistFromAuxM_time_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (fuel d : ℕ) (visited frontier : Finset V) (hfr_sub : frontier ⊆ visited)
    (distMap : V → ℕ) :
    (bfsDistFromAuxM H fuel d visited frontier distMap).time ≤
      3 * (Fintype.card V - (visited \ frontier).card) * Fintype.card V := by
  induction fuel generalizing d visited frontier distMap with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    dsimp [bfsDistFromAuxM]
    split_ifs with hfr
    · simp only [time_timeM_bind]
      set next := (bfsLayerExpandM H visited frontier).ret
      have hsdiff : (visited ∪ next) \ next = visited := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨hy, hny⟩ ↦ hy.resolve_right hny,
          fun hy ↦ ⟨Or.inl hy,
            fun hyN ↦ ((mem_bfsLayerExpandM_ret H visited frontier y).mp hyN).1 hy⟩⟩
      have hcard_vis : visited.card = (visited \ frontier).card + frontier.card := by
        have h := Finset.card_sdiff_add_card_inter visited frontier
        rw [Finset.inter_eq_right.mpr hfr_sub] at h
        exact h.symm
      have hvis_le : visited.card ≤ Fintype.card V := Finset.card_le_univ _
      have htick : (tickFinset next).time ≤ frontier.card * Fintype.card V := by
        rw [tickFinset_time]
        exact (Finset.card_le_univ _).trans
          (Nat.le_mul_of_pos_left (Fintype.card V) hfr.card_pos)
      have hstep : (bfsLayerExpandM H visited frontier).time + (tickFinset next).time ≤
          3 * frontier.card * Fintype.card V := by
        calc (bfsLayerExpandM H visited frontier).time + (tickFinset next).time
            ≤ 2 * frontier.card * Fintype.card V + frontier.card * Fintype.card V :=
              Nat.add_le_add (bfsLayerExpandM_time_le H visited frontier hfr) htick
          _ = 3 * frontier.card * Fintype.card V := by ring
      have hsub : frontier.card + (Fintype.card V - visited.card) =
          Fintype.card V - (visited \ frontier).card := by omega
      have hrec := ih (d + 1) (visited ∪ next) next Finset.subset_union_right
        (fun w ↦ if w ∈ next then d + 1 else distMap w)
      rw [hsdiff] at hrec
      calc (bfsLayerExpandM H visited frontier).time +
            ((tickFinset next).time +
              (bfsDistFromAuxM H fuel (d + 1) (visited ∪ next) next
                fun w ↦ if w ∈ next then d + 1 else distMap w).time)
          = ((bfsLayerExpandM H visited frontier).time + (tickFinset next).time) +
              (bfsDistFromAuxM H fuel (d + 1) (visited ∪ next) next
                fun w ↦ if w ∈ next then d + 1 else distMap w).time := by ring
        _ ≤ 3 * frontier.card * Fintype.card V +
              3 * (Fintype.card V - visited.card) * Fintype.card V :=
            Nat.add_le_add hstep hrec
        _ = 3 * (frontier.card + (Fintype.card V - visited.card)) * Fintype.card V := by ring
        _ = 3 * (Fintype.card V - (visited \ frontier).card) * Fintype.card V := by rw [hsub]
    · exact Nat.zero_le _

/-- Timed single-source BFS computing `computeDist H u ·`. -/
def bfsDistFromM (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) : TimeM ℕ (V → ℕ) :=
  bfsDistFromAuxM H (Fintype.card V) 0 {u} {u} (fun _ ↦ 0)

private lemma bfsDistFromM_ret (H : SimpleGraph V) [DecidableRel H.Adj] (u v : V) :
    (bfsDistFromM H u).ret v = computeDist H u v := by
  refine bfsDistFromAuxM_ret H u (Fintype.card V) 0 (Nat.zero_add _) {u} {u}
    (bfsBall_zero H u).symm Finset.Subset.rfl ?_ (fun _ ↦ 0) ?_ v
  · intro x hx _ _ _
    exact hx
  · intro w
    by_cases hwu : w = u
    · subst hwu
      have h0 : computeDist H w w = 0 :=
        computeDist_eq_of_mem_bfsBall H w w (Nat.zero_le _)
          (by rw [bfsBall_zero]; exact Finset.mem_singleton_self w) (by simp)
      simp [h0]
    · simp [hwu]

private lemma bfsDistFromM_time_le (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) :
    (bfsDistFromM H u).time ≤ 3 * (Fintype.card V) ^ 2 := by
  have h := bfsDistFromAuxM_time_le H (Fintype.card V) 0 {u} {u} Finset.Subset.rfl (fun _ ↦ 0)
  simp only [Finset.sdiff_self, Finset.card_empty, Nat.sub_zero] at h
  calc (bfsDistFromM H u).time
      ≤ 3 * Fintype.card V * Fintype.card V := h
    _ = 3 * (Fintype.card V) ^ 2 := by ring

/-- Timed all-pairs BFS distance computation returning a total function agreeing with
`computeDist H`. -/
def allPairsDistM (H : SimpleGraph V) [DecidableRel H.Adj] : TimeM ℕ (V → V → ℕ) :=
  (Finset.univ : Finset V).fold maxDistMapTimeM ⟨fun _ _ ↦ 0, 0⟩ fun x ↦
    TimeM.bind (bfsDistFromM H x) fun d ↦ ⟨fun u v ↦ if u = x then d v else 0, 0⟩

private lemma fold_max_ite_eq {α : Type*} [DecidableEq α] (s : Finset α) (u : α) (g : α → ℕ) :
    s.fold max 0 (fun x ↦ if u = x then g x else 0) = if u ∈ s then g u else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, ih]
    by_cases hua : u = a
    · subst hua; simp [ha]
    · simp [hua]

private lemma allPairsDistM_ret (H : SimpleGraph V) [DecidableRel H.Adj] (u v : V) :
    (allPairsDistM H).ret u v = computeDist H u v := by
  have hhom := (Finset.fold_hom (op := maxDistMapTimeM (V := V)) (op' := max)
    (m := fun m : TimeM ℕ (V → V → ℕ) ↦ m.ret u v) (b := ⟨fun _ _ ↦ 0, 0⟩)
    (f := fun x ↦ TimeM.bind (bfsDistFromM H x) fun d ↦
      ⟨fun u v ↦ if u = x then d v else 0, 0⟩)
    (s := Finset.univ) fun _ _ ↦ rfl).symm
  change (allPairsDistM H).ret u v = _
  rw [allPairsDistM, hhom]
  simp only [ret_timeM_bind]
  rw [fold_max_ite_eq]
  simp [bfsDistFromM_ret]

private lemma allPairsDistM_time_le (H : SimpleGraph V) [DecidableRel H.Adj] :
    (allPairsDistM H).time ≤ 3 * (Fintype.card V) ^ 3 := by
  have hhom := (Finset.fold_hom (op := maxDistMapTimeM (V := V)) (op' := (· + ·))
    (m := TimeM.time) (b := ⟨fun _ _ ↦ 0, 0⟩)
    (f := fun x ↦ TimeM.bind (bfsDistFromM H x) fun d ↦
      ⟨fun u v ↦ if u = x then d v else 0, 0⟩)
    (s := Finset.univ) fun _ _ ↦ rfl).symm
  rw [allPairsDistM, hhom, ← Finset.sum_eq_fold]
  calc ∑ x : V, (TimeM.bind (bfsDistFromM H x) fun d ↦
          ⟨fun u v ↦ if u = x then d v else 0, 0⟩).time
      = ∑ x : V, (bfsDistFromM H x).time := by simp
    _ ≤ ∑ _x : V, 3 * (Fintype.card V) ^ 2 := Finset.sum_le_sum fun x _ ↦ bfsDistFromM_time_le H x
    _ = Fintype.card V * (3 * (Fintype.card V) ^ 2) := by simp
    _ = 3 * (Fintype.card V) ^ 3 := by ring

/-- Timed computation of the graph radius of `H` via all-pairs BFS. -/
def computeRadiusM (H : SimpleGraph V) [DecidableRel H.Adj] : TimeM ℕ ℕ :=
  TimeM.bind (allPairsDistM H) fun distMap ↦
    TimeM.bind ((Finset.univ : Finset V).fold minOptTimeM ⟨none, 0⟩ fun u ↦
      TimeM.bind (computeEccentFromDistM distMap u) fun e ↦ ⟨some e, 0⟩) fun minEcc ↦
      ⟨minEcc.getD 0, 0⟩

private lemma computeRadiusM_ret (H : SimpleGraph V) [DecidableRel H.Adj] :
    (computeRadiusM H).ret = computeRadius H := by
  rw [computeRadiusM, computeRadius_def]
  simp only [ret_timeM_bind]
  set distMap := (allPairsDistM H).ret
  have hhom := (Finset.fold_hom (op := minOptTimeM) (op' := minOpt)
    (m := TimeM.ret) (b := ⟨none, 0⟩)
    (f := fun u ↦ TimeM.bind (computeEccentFromDistM distMap u) fun e ↦ ⟨some e, 0⟩)
    (s := Finset.univ) fun _ _ ↦ rfl).symm
  change ((Finset.univ : Finset V).fold minOptTimeM ⟨none, 0⟩
    (fun u ↦ TimeM.bind (computeEccentFromDistM distMap u) fun e ↦ ⟨some e, 0⟩)).ret.getD 0 = _
  rw [hhom]
  simp only [ret_timeM_bind, computeEccentFromDistM_ret]
  have hecc : ∀ u : V, (Finset.univ.sup fun v ↦ distMap u v) = computeEccent H u := fun u ↦ by
    rw [computeEccent_def]
    congr 1 with v
    exact allPairsDistM_ret H u v
  simp only [hecc]
  split_ifs with h
  · rw [fold_minOpt_eq_inf' Finset.univ h]
    rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    rfl

private lemma computeRadiusM_time_le (H : SimpleGraph V) [DecidableRel H.Adj] :
    (computeRadiusM H).time ≤ 3 * (Fintype.card V) ^ 3 + (Fintype.card V) ^ 2 := by
  rw [computeRadiusM]
  set distMap := (allPairsDistM H).ret
  have hhom := (Finset.fold_hom (op := minOptTimeM) (op' := (· + ·))
    (m := TimeM.time) (b := ⟨none, 0⟩)
    (f := fun u ↦ TimeM.bind (computeEccentFromDistM distMap u) fun e ↦ ⟨some e, 0⟩)
    (s := Finset.univ) fun _ _ ↦ rfl).symm
  have hmin : ((Finset.univ : Finset V).fold minOptTimeM ⟨none, 0⟩
      (fun u ↦ TimeM.bind (computeEccentFromDistM distMap u) fun e ↦ ⟨some e, 0⟩)).time =
      (Fintype.card V) ^ 2 := by
    rw [hhom, ← Finset.sum_eq_fold]
    simp [computeEccentFromDistM_time, Nat.pow_two]
  simp only [time_timeM_bind]
  change (allPairsDistM H).time + (((Finset.univ : Finset V).fold minOptTimeM ⟨none, 0⟩
    (fun u ↦ TimeM.bind (computeEccentFromDistM distMap u) fun e ↦ ⟨some e, 0⟩)).time + 0) ≤ _
  rw [hmin, add_zero]
  exact Nat.add_le_add_right (allPairsDistM_time_le H) _

end TimedBFS

/-! ### 3. Timed Safe Subgraph Decision Algorithm (`algCheckWalkD`, `thm:algD`) -/

section TimedAlgD

private def unionPairTimeM {α : Type*} [DecidableEq α]
    (a b : TimeM ℕ (Finset α × Finset α)) : TimeM ℕ (Finset α × Finset α) :=
  ⟨(a.ret.1 ∪ b.ret.1, a.ret.2 ∪ b.ret.2), a.time + b.time⟩

private local instance instCommUnionPairTimeM {α : Type*} [DecidableEq α] :
    Std.Commutative (unionPairTimeM (α := α)) :=
  ⟨fun a b ↦ TimeM.ext (Prod.ext (Finset.union_comm a.ret.1 b.ret.1)
    (Finset.union_comm a.ret.2 b.ret.2)) (Nat.add_comm a.time b.time)⟩

private local instance instAssocUnionPairTimeM {α : Type*} [DecidableEq α] :
    Std.Associative (unionPairTimeM (α := α)) :=
  ⟨fun a b c ↦ TimeM.ext (Prod.ext (Finset.union_assoc a.ret.1 b.ret.1 c.ret.1)
    (Finset.union_assoc a.ret.2 b.ret.2 c.ret.2)) (Nat.add_assoc a.time b.time c.time)⟩

private local instance instCommUnion' {α : Type*} [DecidableEq α] :
    Std.Commutative (fun a b : Finset α ↦ a ∪ b) :=
  ⟨Finset.union_comm⟩

private local instance instAssocUnion' {α : Type*} [DecidableEq α] :
    Std.Associative (fun a b : Finset α ↦ a ∪ b) :=
  ⟨Finset.union_assoc⟩

section LocalDecidable

variable {V : Type*} [DecidableEq V]

/-- Single timed BFS layer expansion inside `verts` in `ruleProduct H R`. -/
def safeLayerExpandM (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts visited frontier : Finset (V × V)) : TimeM ℕ (Finset (V × V)) :=
  filterTimed verts fun q ↦
    TimeM.bind tick1 fun _ ↦
      if q ∈ visited then pure false
      else anyTimed frontier fun p ↦
        TimeM.bind tick1 fun _ ↦ pure (ruleAdj H R p q)

private lemma mem_safeLayerExpandM_ret (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts visited frontier : Finset (V × V)) (q : V × V) :
    q ∈ (safeLayerExpandM H R verts visited frontier).ret ↔
      q ∈ verts ∧ q ∉ visited ∧ ∃ p ∈ frontier, ruleAdj H R p q = true := by
  rw [safeLayerExpandM, filterTimed_ret, Finset.mem_filter]
  simp only [ret_timeM_bind]
  split_ifs with hq
  · simp [hq]
  · simp [hq, anyTimed_ret]

private lemma safeLayerExpandM_time_le (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts visited frontier : Finset (V × V)) (hfr : frontier.Nonempty) :
    (safeLayerExpandM H R verts visited frontier).time ≤ 2 * frontier.card * verts.card := by
  rw [safeLayerExpandM, filterTimed_time]
  have h1 : 1 ≤ frontier.card := hfr.card_pos
  calc ∑ q ∈ verts, (TimeM.bind tick1 fun _ ↦
          if q ∈ visited then pure false
          else anyTimed frontier fun p ↦
            TimeM.bind tick1 fun _ ↦ pure (ruleAdj H R p q)).time
      ≤ ∑ _q ∈ verts, (1 + frontier.card) := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        simp only [time_timeM_bind, time_tick1]
        split_ifs
        · simp
        · simp [anyTimed_time, time_tick1]
    _ ≤ ∑ _q ∈ verts, 2 * frontier.card := Finset.sum_le_sum fun _ _ ↦ by omega
    _ = 2 * frontier.card * verts.card := by simp [Nat.mul_comm]

/-- Tail-recursive timed frontier BFS extracting the connected component inside `verts`. -/
def safeComponentInAuxM (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts : Finset (V × V)) : ℕ → Finset (V × V) → Finset (V × V) → TimeM ℕ (Finset (V × V))
  | 0, visited, _ => ⟨visited, 0⟩
  | fuel + 1, visited, frontier =>
    if frontier.Nonempty then
      TimeM.bind (safeLayerExpandM H R verts visited frontier) fun next ↦
        safeComponentInAuxM H R verts fuel (visited ∪ next) next
    else
      ⟨visited, 0⟩

/-- Timed computation of `safeComponentIn H R verts p`. -/
def safeComponentInM (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts : Finset (V × V)) (p : V × V) : TimeM ℕ (Finset (V × V)) :=
  safeComponentInAuxM H R verts verts.card {p} {p}

private lemma safeComponentInAuxM_ret (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts : Finset (V × V)) (p₀ : V × V)
    (fuel k : ℕ) (hbound : k + fuel = verts.card)
    (visited frontier : Finset (V × V))
    (hvis : visited = (safeStep H R verts)^[k] {p₀})
    (hfr_sub : frontier ⊆ visited)
    (hfr_bd : ∀ p ∈ visited, ∀ q ∈ verts, ruleAdj H R p q = true → q ∉ visited → p ∈ frontier) :
    (safeComponentInAuxM H R verts fuel visited frontier).ret = safeComponentIn H R verts p₀ := by
  induction fuel generalizing k visited frontier with
  | zero =>
    change visited = _
    have hk : k = verts.card := by omega
    subst hk
    rw [hvis, safeComponentIn_eq_iterate]
  | succ fuel ih =>
    dsimp [safeComponentInAuxM]
    split_ifs with hfr
    · simp only [ret_timeM_bind]
      set next := (safeLayerExpandM H R verts visited frontier).ret
      have hvis' : visited ∪ next = (safeStep H R verts)^[k + 1] {p₀} := by
        rw [Function.iterate_succ_apply', ← hvis]
        ext q
        rw [Finset.mem_union, mem_safeLayerExpandM_ret, mem_safeStep_iff]
        constructor
        · rintro (hq | ⟨hqV, _, p, hpF, hpq⟩)
          · exact Or.inl hq
          · exact Or.inr ⟨hqV, p, hfr_sub hpF, (ruleAdj_eq_true_iff H R p q).mp hpq⟩
        · rintro (hq | ⟨hqV, p, hpV, hpq⟩)
          · exact Or.inl hq
          · by_cases hqV' : q ∈ visited
            · exact Or.inl hqV'
            · exact Or.inr ⟨hqV, hqV', p,
                hfr_bd p hpV q hqV ((ruleAdj_eq_true_iff H R p q).mpr hpq) hqV',
                (ruleAdj_eq_true_iff H R p q).mpr hpq⟩
      have hnext_sub : next ⊆ visited ∪ next := Finset.subset_union_right
      have hnext_bd : ∀ p ∈ visited ∪ next, ∀ q ∈ verts,
          ruleAdj H R p q = true → q ∉ visited ∪ next → p ∈ next := by
        intro p hp q hqV hpq hqN
        rcases Finset.mem_union.mp hp with hpV | hpN
        · exfalso
          apply hqN
          rw [hvis', Function.iterate_succ_apply', ← hvis, mem_safeStep_iff]
          exact Or.inr ⟨hqV, p, hpV, (ruleAdj_eq_true_iff H R p q).mp hpq⟩
        · exact hpN
      exact ih (k + 1) (by omega) (visited ∪ next) next hvis' hnext_sub hnext_bd
    · have hfix : safeStep H R verts visited = visited := by
        ext q
        rw [mem_safeStep_iff]
        constructor
        · rintro (hq | ⟨hqV, p, hpV, hpq⟩)
          · exact hq
          · by_contra hq'
            have hpF := hfr_bd p hpV q hqV ((ruleAdj_eq_true_iff H R p q).mpr hpq) hq'
            exact hfr ⟨p, hpF⟩
        · exact Or.inl
      rw [safeComponentIn_eq_iterate, ← hbound, Nat.add_comm k (fuel + 1),
        Function.iterate_add_apply, ← hvis, iterate_safeStep_eq_of_fix H R verts visited hfix]

private lemma safeComponentInAuxM_time_le (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts : Finset (V × V)) {p₀ : V × V} (hp₀ : p₀ ∈ verts)
    (fuel : ℕ) (visited frontier : Finset (V × V))
    (hfr_sub : frontier ⊆ visited)
    (hvis_sub : visited ⊆ safeComponentIn H R verts p₀) :
    (safeComponentInAuxM H R verts fuel visited frontier).time ≤
      2 * ((safeComponentIn H R verts p₀).card - (visited \ frontier).card) * verts.card := by
  induction fuel generalizing visited frontier with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    dsimp [safeComponentInAuxM]
    split_ifs with hfr
    · simp only [time_timeM_bind]
      set next := (safeLayerExpandM H R verts visited frontier).ret
      have hsdiff : (visited ∪ next) \ next = visited := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨hy, hny⟩ ↦ hy.resolve_right hny,
          fun hy ↦ ⟨Or.inl hy,
            fun hyN ↦ ((mem_safeLayerExpandM_ret H R verts visited frontier y).mp hyN).2.1 hy⟩⟩
      have hvis_sub' : visited ∪ next ⊆ safeComponentIn H R verts p₀ := by
        refine Finset.union_subset hvis_sub fun q hq ↦ ?_
        obtain ⟨hqV, _, p, hpF, hpq⟩ :=
          (mem_safeLayerExpandM_ret H R verts visited frontier q).mp hq
        exact safeStep_safeComponentIn_subset H R verts hp₀ Finset.Subset.rfl
          ((mem_safeStep_iff H R verts _ q).mpr
            (Or.inr ⟨hqV, p, hvis_sub (hfr_sub hpF), (ruleAdj_eq_true_iff H R p q).mp hpq⟩))
      have hcard_vis : visited.card = (visited \ frontier).card + frontier.card := by
        have h := Finset.card_sdiff_add_card_inter visited frontier
        rw [Finset.inter_eq_right.mpr hfr_sub] at h
        exact h.symm
      have hvis_le : visited.card ≤ (safeComponentIn H R verts p₀).card :=
        Finset.card_le_card hvis_sub
      have hsub : frontier.card + ((safeComponentIn H R verts p₀).card - visited.card) =
          (safeComponentIn H R verts p₀).card - (visited \ frontier).card := by omega
      have hrec := ih (visited ∪ next) next Finset.subset_union_right hvis_sub'
      rw [hsdiff] at hrec
      calc (safeLayerExpandM H R verts visited frontier).time +
            (safeComponentInAuxM H R verts fuel (visited ∪ next) next).time
          ≤ 2 * frontier.card * verts.card +
              2 * ((safeComponentIn H R verts p₀).card - visited.card) * verts.card :=
            Nat.add_le_add (safeLayerExpandM_time_le H R verts visited frontier hfr) hrec
        _ = 2 * (frontier.card + ((safeComponentIn H R verts p₀).card - visited.card)) *
              verts.card := by ring
        _ = 2 * ((safeComponentIn H R verts p₀).card - (visited \ frontier).card) *
              verts.card := by rw [hsub]
    · exact Nat.zero_le _

private lemma safeComponentInM_ret (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts : Finset (V × V)) (p₀ : V × V) :
    (safeComponentInM H R verts p₀).ret = safeComponentIn H R verts p₀ := by
  refine safeComponentInAuxM_ret H R verts p₀ verts.card 0 (Nat.zero_add _) {p₀} {p₀}
    rfl Finset.Subset.rfl ?_
  intro p hp _ _ _ _
  exact hp

private lemma safeComponentInM_time_le (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts : Finset (V × V)) {p₀ : V × V} (hp₀ : p₀ ∈ verts) :
    (safeComponentInM H R verts p₀).time ≤
      2 * (safeComponentIn H R verts p₀).card * verts.card := by
  have h := safeComponentInAuxM_time_le H R verts hp₀ verts.card {p₀} {p₀} Finset.Subset.rfl
    (Finset.singleton_subset_iff.mpr (mem_safeComponentIn_self H R verts hp₀))
  simpa [safeComponentInM] using h

/-- Timed single-pass edge-projection labeling over `C ×ˢ C`. -/
def labeledProjEdgesM (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (C : Finset (V × V)) : TimeM ℕ (Finset (V × V) × Finset (V × V)) :=
  (C ×ˢ C).fold unionPairTimeM ⟨(∅, ∅), 0⟩ fun pq ↦
    TimeM.bind tick1 fun _ ↦
      if ruleAdj H R pq.1 pq.2 then
        ⟨({(pq.1.1, pq.2.1)}, {(pq.1.2, pq.2.2)}), 0⟩
      else
        ⟨(∅, ∅), 0⟩

private lemma mem_fold_union_ite_iff {α β : Type*} [DecidableEq β] (s : Finset α)
    (p : α → Bool) (g : α → β) (y : β) :
    y ∈ s.fold (· ∪ ·) (∅ : Finset β) (fun x ↦ if p x then {g x} else (∅ : Finset β)) ↔
      ∃ x ∈ s, p x = true ∧ g x = y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    by_cases hpa : p a = true
    · simp only [hpa, ↓reduceIte, Finset.mem_union, Finset.mem_singleton, ih, Finset.mem_insert]
      constructor
      · rintro (rfl | ⟨x, hx, hp, hg⟩)
        · exact ⟨a, Or.inl rfl, hpa, rfl⟩
        · exact ⟨x, Or.inr hx, hp, hg⟩
      · rintro ⟨x, rfl | hx, hp, hg⟩
        · exact Or.inl hg.symm
        · exact Or.inr ⟨x, hx, hp, hg⟩
    · simp only [hpa, Bool.false_eq_true, ↓reduceIte, Finset.empty_union, ih, Finset.mem_insert]
      constructor
      · rintro ⟨x, hx, hp, hg⟩
        exact ⟨x, Or.inr hx, hp, hg⟩
      · rintro ⟨x, rfl | hx, hp, hg⟩
        · exact absurd hp hpa
        · exact ⟨x, hx, hp, hg⟩

private lemma labeledProjEdgesM_ret_fst (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (C : Finset (V × V)) (u v : V) :
    (u, v) ∈ (labeledProjEdgesM H R C).ret.1 ↔
      ∃ p ∈ C, ∃ q ∈ C, ruleAdj H R p q = true ∧ p.1 = u ∧ q.1 = v := by
  have hhom := (Finset.fold_hom (op := unionPairTimeM (α := V × V)) (op' := (· ∪ ·))
    (m := fun m : TimeM ℕ (Finset (V × V) × Finset (V × V)) ↦ m.ret.1) (b := ⟨(∅, ∅), 0⟩)
    (f := fun pq : (V × V) × (V × V) ↦ TimeM.bind tick1 fun _ ↦
      if ruleAdj H R pq.1 pq.2 then ⟨({(pq.1.1, pq.2.1)}, {(pq.1.2, pq.2.2)}), 0⟩
      else ⟨(∅, ∅), 0⟩)
    (s := C ×ˢ C) fun _ _ ↦ rfl).symm
  have heq : (labeledProjEdgesM H R C).ret.1 = (C ×ˢ C).fold (· ∪ ·) (∅ : Finset (V × V))
      (fun pq ↦ if ruleAdj H R pq.1 pq.2 then {(pq.1.1, pq.2.1)} else (∅ : Finset (V × V))) := by
    rw [labeledProjEdgesM, hhom]
    congr 1; funext pq; cases ruleAdj H R pq.1 pq.2 <;> rfl
  rw [heq, mem_fold_union_ite_iff]
  constructor
  · rintro ⟨⟨p, q⟩, hpq, hadj, heq'⟩
    rw [Finset.mem_product] at hpq
    exact ⟨p, hpq.1, q, hpq.2, hadj, (Prod.ext_iff.mp heq').1, (Prod.ext_iff.mp heq').2⟩
  · rintro ⟨p, hp, q, hq, hadj, hp1, hq1⟩
    exact ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, hadj, Prod.ext hp1 hq1⟩

private lemma labeledProjEdgesM_ret_snd (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (C : Finset (V × V)) (u v : V) :
    (u, v) ∈ (labeledProjEdgesM H R C).ret.2 ↔
      ∃ p ∈ C, ∃ q ∈ C, ruleAdj H R p q = true ∧ p.2 = u ∧ q.2 = v := by
  have hhom := (Finset.fold_hom (op := unionPairTimeM (α := V × V)) (op' := (· ∪ ·))
    (m := fun m : TimeM ℕ (Finset (V × V) × Finset (V × V)) ↦ m.ret.2) (b := ⟨(∅, ∅), 0⟩)
    (f := fun pq : (V × V) × (V × V) ↦ TimeM.bind tick1 fun _ ↦
      if ruleAdj H R pq.1 pq.2 then ⟨({(pq.1.1, pq.2.1)}, {(pq.1.2, pq.2.2)}), 0⟩
      else ⟨(∅, ∅), 0⟩)
    (s := C ×ˢ C) fun _ _ ↦ rfl).symm
  have heq : (labeledProjEdgesM H R C).ret.2 = (C ×ˢ C).fold (· ∪ ·) (∅ : Finset (V × V))
      (fun pq ↦ if ruleAdj H R pq.1 pq.2 then {(pq.1.2, pq.2.2)} else (∅ : Finset (V × V))) := by
    rw [labeledProjEdgesM, hhom]
    congr 1; funext pq; cases ruleAdj H R pq.1 pq.2 <;> rfl
  rw [heq, mem_fold_union_ite_iff]
  constructor
  · rintro ⟨⟨p, q⟩, hpq, hadj, heq'⟩
    rw [Finset.mem_product] at hpq
    exact ⟨p, hpq.1, q, hpq.2, hadj, (Prod.ext_iff.mp heq').1, (Prod.ext_iff.mp heq').2⟩
  · rintro ⟨p, hp, q, hq, hadj, hp2, hq2⟩
    exact ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, hadj, Prod.ext hp2 hq2⟩

private lemma labeledProjEdgesM_time (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (C : Finset (V × V)) :
    (labeledProjEdgesM H R C).time = C.card * C.card := by
  have hhom := (Finset.fold_hom (op := unionPairTimeM (α := V × V)) (op' := (· + ·))
    (m := TimeM.time) (b := ⟨(∅, ∅), 0⟩)
    (f := fun pq : (V × V) × (V × V) ↦ TimeM.bind tick1 fun _ ↦
      if ruleAdj H R pq.1 pq.2 then ⟨({(pq.1.1, pq.2.1)}, {(pq.1.2, pq.2.2)}), 0⟩
      else ⟨(∅, ∅), 0⟩)
    (s := C ×ˢ C) fun _ _ ↦ rfl).symm
  rw [labeledProjEdgesM, hhom, ← Finset.sum_eq_fold]
  have h1 : ∀ pq : (V × V) × (V × V),
      (TimeM.bind tick1 fun _ ↦
        if ruleAdj H R pq.1 pq.2 then
          (⟨({(pq.1.1, pq.2.1)}, {(pq.1.2, pq.2.2)}), 0⟩ :
            TimeM ℕ (Finset (V × V) × Finset (V × V)))
        else ⟨(∅, ∅), 0⟩).time = 1 := fun pq ↦ by
    cases ruleAdj H R pq.1 pq.2 <;> rfl
  simp [h1, Finset.card_product]

end LocalDecidable

section

variable {V : Type*} [Fintype V]

/-- Operation count for checking projection surjectivity of a single component `C` of `G_I`:
`2 * |V| * |C|` vertex checks for vertex span, or `|C|^2 + |V|^2` edge-labeling and verification
checks for edge span. -/
def componentCheckSteps (goal : SpanGoal) (C : Finset (V × V)) : ℕ :=
  match goal with
  | .vertex => 2 * Fintype.card V * C.card
  | .edge => C.card * C.card + Fintype.card V * Fintype.card V

theorem componentCheckSteps_def (goal : SpanGoal) (C : Finset (V × V)) :
    componentCheckSteps goal C = match goal with
      | .vertex => 2 * Fintype.card V * C.card
      | .edge => C.card * C.card + Fintype.card V * Fintype.card V := by rfl

end

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Timed construction of `safeVerts H D` from a precomputed distance table `distMap`. -/
def safeVertsFromDistM (distMap : V → V → ℕ) (D : ℕ) : TimeM ℕ (Finset (V × V)) :=
  filterTimed (Finset.univ : Finset (V × V)) fun p ↦
    TimeM.bind tick1 fun _ ↦ pure (decide (D ≤ distMap p.1 p.2))

private lemma safeVertsFromDistM_ret (distMap : V → V → ℕ) (D : ℕ) :
    (safeVertsFromDistM distMap D).ret =
      Finset.univ.filter fun p : V × V ↦ D ≤ distMap p.1 p.2 := by
  rw [safeVertsFromDistM, filterTimed_ret]
  simp

private lemma safeVertsFromDistM_time (distMap : V → V → ℕ) (D : ℕ) :
    (safeVertsFromDistM distMap D).time = (Fintype.card V) ^ 2 := by
  rw [safeVertsFromDistM, filterTimed_time]
  simp [time_tick1, Nat.pow_two]

/-- Timed check that component `C` projects surjectively onto `V` in both coordinates. -/
def componentSpansVertsM (C : Finset (V × V)) : TimeM ℕ Bool :=
  allTimed (Finset.univ : Finset V) fun v ↦
    TimeM.bind (anyTimed C fun p ↦ TimeM.bind tick1 fun _ ↦ pure (decide (p.1 = v))) fun h1 ↦
      TimeM.bind (anyTimed C fun p ↦ TimeM.bind tick1 fun _ ↦ pure (decide (p.2 = v))) fun h2 ↦
        pure (h1 && h2)

private lemma componentSpansVertsM_ret (C : Finset (V × V)) :
    (componentSpansVertsM C).ret = componentSpansVerts C := by
  rw [componentSpansVertsM, componentSpansVerts_def]
  apply Bool.eq_iff_iff.mpr
  rw [allTimed_ret, decide_eq_true_eq]
  simp only [Finset.mem_univ, forall_true_left, ret_timeM_bind, ret_pure, Bool.and_eq_true,
    anyTimed_ret, decide_eq_true_eq]

private lemma componentSpansVertsM_time (C : Finset (V × V)) :
    (componentSpansVertsM C).time = 2 * Fintype.card V * C.card := by
  rw [componentSpansVertsM, allTimed_time]
  simp only [time_timeM_bind, anyTimed_time, time_tick1, time_pure, add_zero,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

/-- Timed edge-surjectivity check for component `C` in `O(|V| |C| + |C|^2 + |V|^2)` steps. -/
def componentSpansEdgesM (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (C : Finset (V × V)) : TimeM ℕ Bool :=
  TimeM.bind (componentSpansVertsM C) fun hv ↦
    if !hv then pure false
    else
      TimeM.bind (labeledProjEdgesM H R C) fun edges ↦
        allTimed (Finset.univ : Finset (V × V)) fun uv ↦
          TimeM.bind tick1 fun _ ↦
            pure (!decide (H.Adj uv.1 uv.2) ||
              (decide (uv ∈ edges.1) && decide (uv ∈ edges.2)))

private lemma componentSpansEdgesM_ret (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (C : Finset (V × V)) :
    (componentSpansEdgesM H R C).ret = componentSpansEdges H R C := by
  rw [componentSpansEdgesM, componentSpansEdges_def]
  simp only [ret_timeM_bind, componentSpansVertsM_ret]
  cases h : componentSpansVerts C with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, ret_timeM_bind]
    apply Bool.eq_iff_iff.mpr
    rw [allTimed_ret, decide_eq_true_eq]
    simp only [Finset.mem_univ, forall_true_left, ret_timeM_bind, ret_pure,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true,
      decide_eq_true_eq, Prod.forall, labeledProjEdgesM_ret_fst, labeledProjEdgesM_ret_snd]
    constructor
    · intro hall u v huv
      rcases hall u v with hnot | hmem
      · exact absurd huv hnot
      · exact hmem
    · intro hall u v
      by_cases huv : H.Adj u v
      · exact Or.inr (hall u v huv)
      · exact Or.inl huv

private lemma componentSpansEdgesM_time_le (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (C : Finset (V × V)) :
    (componentSpansEdgesM H R C).time ≤
      2 * Fintype.card V * C.card + C.card * C.card + Fintype.card V * Fintype.card V := by
  rw [componentSpansEdgesM]
  simp only [time_timeM_bind, componentSpansVertsM_time]
  split_ifs
  · simp only [time_pure, add_zero]
    omega
  · simp only [time_timeM_bind, labeledProjEdgesM_time, allTimed_time, time_tick1, time_pure,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul, mul_one]
    omega

/-- Timed check that component `C` satisfies the projection condition for `goal`. -/
def componentSpansM (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (goal : SpanGoal) (C : Finset (V × V)) : TimeM ℕ Bool :=
  match goal with
  | .vertex => componentSpansVertsM C
  | .edge => componentSpansEdgesM H R C

private lemma componentSpansM_ret (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (goal : SpanGoal) (C : Finset (V × V)) :
    (componentSpansM H R goal C).ret = componentSpans H R goal C := by
  cases goal with
  | vertex => rw [componentSpansM, componentSpans_def, componentSpansVertsM_ret]
  | edge => rw [componentSpansM, componentSpans_def, componentSpansEdgesM_ret]

private lemma componentSpansM_time_le (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (goal : SpanGoal) (C : Finset (V × V)) :
    (componentSpansM H R goal C).time ≤
      2 * Fintype.card V * C.card + C.card * C.card + Fintype.card V * Fintype.card V := by
  cases goal with
  | vertex =>
    rw [componentSpansM, componentSpansVertsM_time]
    omega
  | edge => exact componentSpansEdgesM_time_le H R C

/-- Worklist-driven timed component scan ensuring each connected component of `verts` is
extracted and checked at most once. -/
def scanComponentsM (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule) (goal : SpanGoal)
    (verts : Finset (V × V)) : List (V × V) → Finset (V × V) → TimeM ℕ Bool
  | [], _ => pure false
  | p :: rest, remaining =>
    TimeM.bind tick1 fun _ ↦
      if p ∈ remaining then
        TimeM.bind (safeComponentInM H R verts p) fun C ↦
          TimeM.bind (componentSpansM H R goal C) fun ok ↦
            if ok then pure true
            else scanComponentsM H R goal verts rest (remaining \ C)
      else
        scanComponentsM H R goal verts rest remaining

theorem scanComponentsM_nil (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (goal : SpanGoal) (verts remaining : Finset (V × V)) :
    scanComponentsM H R goal verts [] remaining = pure false := by rfl

theorem scanComponentsM_cons (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (goal : SpanGoal) (verts : Finset (V × V)) (p : V × V) (rest : List (V × V))
    (remaining : Finset (V × V)) :
    scanComponentsM H R goal verts (p :: rest) remaining =
      TimeM.bind tick1 fun _ ↦
        if p ∈ remaining then
          TimeM.bind (safeComponentInM H R verts p) fun C ↦
            TimeM.bind (componentSpansM H R goal C) fun ok ↦
              if ok then pure true
              else scanComponentsM H R goal verts rest (remaining \ C)
        else
          scanComponentsM H R goal verts rest remaining := by rfl

private lemma scanComponentsM_ret (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (goal : SpanGoal) (verts : Finset (V × V)) (worklist : List (V × V))
    (remaining : Finset (V × V)) (hsub : remaining ⊆ verts)
    (hclosed : ∀ p ∈ remaining, safeComponentIn H R verts p ⊆ remaining) :
    (scanComponentsM H R goal verts worklist remaining).ret =
      decide (∃ p ∈ remaining, p ∈ worklist ∧
        componentSpans H R goal (safeComponentIn H R verts p) = true) := by
  induction worklist generalizing remaining with
  | nil => simp [scanComponentsM_nil]
  | cons p rest ih =>
    rw [scanComponentsM_cons]
    simp only [ret_timeM_bind]
    by_cases hp : p ∈ remaining
    · simp only [hp, ↓reduceIte, ret_timeM_bind, safeComponentInM_ret, componentSpansM_ret]
      set C := safeComponentIn H R verts p
      cases hok : componentSpans H R goal C with
      | true =>
        simp only [↓reduceIte, ret_pure]
        exact (decide_eq_true ⟨p, hp, List.mem_cons_self, hok⟩).symm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hsub' : remaining \ C ⊆ verts := Finset.sdiff_subset.trans hsub
        have hclosed' : ∀ q ∈ remaining \ C, safeComponentIn H R verts q ⊆ remaining \ C := by
          intro q hq r hr
          rw [Finset.mem_sdiff] at hq ⊢
          refine ⟨hclosed q hq.1 hr, fun hrC ↦ hq.2 ?_⟩
          have hqr : safeComponentIn H R verts q = C :=
            (safeComponentIn_eq_of_mem H R verts (hsub hq.1) hr).symm.trans
              (safeComponentIn_eq_of_mem H R verts (hsub hp) hrC)
          exact hqr ▸ mem_safeComponentIn_self H R verts (hsub hq.1)
        rw [ih (remaining \ C) hsub' hclosed']
        refine decide_eq_decide.mpr ⟨?_, ?_⟩
        · rintro ⟨q, hq, hqrest, hqspan⟩
          exact ⟨q, (Finset.mem_sdiff.mp hq).1, List.mem_cons_of_mem p hqrest, hqspan⟩
        · rintro ⟨q, hq, hqmem, hqspan⟩
          rcases List.mem_cons.mp hqmem with hqp | hqrest
          · subst hqp; rw [hok] at hqspan; cases hqspan
          · refine ⟨q, Finset.mem_sdiff.mpr ⟨hq, fun hqC ↦ ?_⟩, hqrest, hqspan⟩
            have hqc := safeComponentIn_eq_of_mem H R verts (hsub hp) hqC
            rw [hqc, hok] at hqspan; cases hqspan
    · simp only [hp, ↓reduceIte, ih remaining hsub hclosed]
      refine decide_eq_decide.mpr ⟨fun ⟨q, hq, hqr, hqs⟩ ↦ ⟨q, hq, List.mem_cons_of_mem p hqr, hqs⟩,
        fun ⟨q, hq, hqm, hqs⟩ ↦ ?_⟩
      rcases List.mem_cons.mp hqm with rfl | hqr
      · exact absurd hq hp
      · exact ⟨q, hq, hqr, hqs⟩

private def compCost (verts C : Finset (V × V)) : ℕ :=
  2 * C.card * verts.card + 2 * Fintype.card V * C.card + C.card * C.card +
    Fintype.card V * Fintype.card V

private lemma scanComponentsM_time_le (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (goal : SpanGoal) (verts : Finset (V × V)) (worklist : List (V × V))
    (remaining : Finset (V × V)) (hsub : remaining ⊆ verts) :
    (scanComponentsM H R goal verts worklist remaining).time ≤
      worklist.length +
        ∑ C ∈ remaining.image (safeComponentIn H R verts), compCost verts C := by
  induction worklist generalizing remaining with
  | nil => simp [scanComponentsM_nil]
  | cons p rest ih =>
    rw [scanComponentsM_cons]
    simp only [time_timeM_bind, time_tick1]
    by_cases hp : p ∈ remaining
    · simp only [hp, ↓reduceIte, time_timeM_bind, safeComponentInM_ret]
      set C := safeComponentIn H R verts p
      have hCmem : C ∈ remaining.image (safeComponentIn H R verts) :=
        Finset.mem_image.mpr ⟨p, hp, rfl⟩
      have hbfs := safeComponentInM_time_le H R verts (hsub hp)
      have hspan := componentSpansM_time_le H R goal C
      have hstep : (safeComponentInM H R verts p).time + (componentSpansM H R goal C).time ≤
          compCost verts C :=
        (Nat.add_le_add hbfs hspan).trans_eq (by rw [compCost]; ring)
      by_cases hok : (componentSpansM H R goal C).ret = true
      · simp only [hok, ↓reduceIte, time_pure, add_zero, List.length_cons]
        have hsingle : compCost verts C ≤
            ∑ C' ∈ remaining.image (safeComponentIn H R verts), compCost verts C' :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hCmem
        omega
      · simp only [hok, Bool.false_eq_true, ↓reduceIte]
        have himg : (remaining \ C).image (safeComponentIn H R verts) ⊆
            (remaining.image (safeComponentIn H R verts)).erase C := by
          intro C' hC'
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hC'
          rw [Finset.mem_sdiff] at hq
          refine Finset.mem_erase.mpr ⟨fun heq ↦ hq.2 ?_, Finset.mem_image.mpr ⟨q, hq.1, rfl⟩⟩
          exact heq ▸ mem_safeComponentIn_self H R verts (hsub hq.1)
        have hrec := ih (remaining \ C) (Finset.sdiff_subset.trans hsub)
        have hsum_erase : compCost verts C +
            ∑ C' ∈ (remaining \ C).image (safeComponentIn H R verts), compCost verts C' ≤
            ∑ C' ∈ remaining.image (safeComponentIn H R verts), compCost verts C' :=
          (Nat.add_le_add_left (Finset.sum_le_sum_of_subset himg) _).trans_eq
            (Finset.add_sum_erase _ _ hCmem)
        simp only [List.length_cons]
        omega
    · simp only [hp, ↓reduceIte]
      have hrec := ih remaining hsub
      simp only [List.length_cons]
      omega

/-- Timed decision procedure matching Algorithm 1 (`algCheckWalkD`) parameterized by a vertex
enumeration `enum : List V`. -/
def existsSafeWalkAtGivenDistanceM (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) (R : MoveRule) (goal : SpanGoal) (enum : List V) : TimeM ℕ Bool :=
  TimeM.bind (allPairsDistM H) fun distMap ↦
    TimeM.bind (safeVertsFromDistM distMap D) fun verts ↦
      let worklist := enum.flatMap fun u ↦ enum.map fun v ↦ (u, v)
      scanComponentsM H R goal verts worklist verts

/-- Exact return equivalence between `existsSafeWalkAtGivenDistanceM` and
`existsSafeWalkAtGivenDistance` whenever `enum` covers `V`. -/
theorem existsSafeWalkAtGivenDistanceM_ret (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) (R : MoveRule) (goal : SpanGoal) (enum : List V) (hc : ∀ v : V, v ∈ enum) :
    (existsSafeWalkAtGivenDistanceM H D R goal enum).ret =
      existsSafeWalkAtGivenDistance H D R goal := by
  rw [existsSafeWalkAtGivenDistanceM, existsSafeWalkAtGivenDistance_def]
  simp only [ret_timeM_bind, safeVertsFromDistM_ret]
  have hverts : (Finset.univ.filter fun p : V × V ↦ D ≤ (allPairsDistM H).ret p.1 p.2) =
      safeVerts H D := by
    rw [safeVerts_def]
    congr 1 with p
    simp [allPairsDistM_ret]
  rw [hverts]
  have hclosed : ∀ p ∈ safeVerts H D, safeComponentIn H R (safeVerts H D) p ⊆ safeVerts H D :=
    fun p hp ↦ safeComponentIn_subset H R (safeVerts H D) hp
  rw [scanComponentsM_ret H R goal (safeVerts H D) _ (safeVerts H D) Finset.Subset.rfl hclosed]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨p, hp, _, hspan⟩
    exact ⟨safeComponentIn H R (safeVerts H D) p,
      by rw [safeComponents_def, Finset.mem_image]; exact ⟨p, hp, rfl⟩, hspan⟩
  · rintro ⟨C, hC, hspan⟩
    rw [safeComponents_def, Finset.mem_image] at hC
    obtain ⟨p, hp, rfl⟩ := hC
    refine ⟨p, hp, ?_, hspan⟩
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨p.1, hc p.1, p.2, hc p.2, rfl⟩

private lemma pow_le_pow_four (n : ℕ) : n ^ 2 ≤ n ^ 4 ∧ n ^ 3 ≤ n ^ 4 := by
  cases n with
  | zero => simp
  | succ k =>
    exact ⟨Nat.pow_le_pow_right (Nat.succ_pos k) (by decide),
      Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)⟩

/-- Explicit `O(n^4)` operation-count upper bound for `existsSafeWalkAtGivenDistanceM` whenever
`enum.length ≤ Fintype.card V`. -/
theorem existsSafeWalkAtGivenDistanceM_time_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) (R : MoveRule) (goal : SpanGoal) (enum : List V)
    (hlen : enum.length ≤ Fintype.card V) :
    (existsSafeWalkAtGivenDistanceM H D R goal enum).time ≤ 11 * (Fintype.card V) ^ 4 := by
  rw [existsSafeWalkAtGivenDistanceM]
  simp only [time_timeM_bind, safeVertsFromDistM_ret, safeVertsFromDistM_time]
  have hverts : (Finset.univ.filter fun p : V × V ↦ D ≤ (allPairsDistM H).ret p.1 p.2) =
      safeVerts H D := by
    rw [safeVerts_def]
    congr 1 with p
    simp [allPairsDistM_ret]
  rw [hverts]
  set n := Fintype.card V
  set I := safeVerts H D
  set comps := safeComponents H D R
  have hall := allPairsDistM_time_le H
  have hscan := scanComponentsM_time_le H R goal I
    (enum.flatMap fun u ↦ enum.map fun v ↦ (u, v)) I Finset.Subset.rfl
  rw [← safeComponents_def] at hscan
  have hwork_len : (enum.flatMap fun u ↦ enum.map fun v ↦ (u, v)).length ≤ n ^ 2 := by
    have hflat : (enum.flatMap fun u ↦ enum.map fun v ↦ (u, v)).length =
        enum.length * enum.length := by
      simp [List.length_flatMap, List.length_map]
    rw [hflat]
    calc enum.length * enum.length ≤ n * n := Nat.mul_le_mul hlen hlen
      _ = n ^ 2 := by ring
  have hI : I.card ≤ n ^ 2 := by
    calc I.card ≤ (Finset.univ : Finset (V × V)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card (V × V) := Finset.card_univ
      _ = n * n := Fintype.card_prod V V
      _ = n ^ 2 := by ring
  have hsum_card : ∑ C ∈ comps, C.card = I.card := sum_card_safeComponents H D R
  have hcomps_card : comps.card ≤ n ^ 2 := by
    rw [show comps = I.image (safeComponentIn H R I) from safeComponents_def H D R]
    exact Finset.card_image_le.trans hI
  have hsum_comp : ∑ C ∈ comps, compCost I C ≤ 6 * n ^ 4 := by
    have h1 : ∑ C ∈ comps, 2 * C.card * I.card ≤ 2 * n ^ 4 := by
      have hmul : ∀ C : Finset (V × V), 2 * C.card * I.card = C.card * (2 * I.card) :=
        fun _ ↦ by ring
      simp_rw [hmul, ← Finset.sum_mul, hsum_card]
      calc I.card * (2 * I.card) ≤ n ^ 2 * (2 * n ^ 2) :=
            Nat.mul_le_mul hI (Nat.mul_le_mul_left 2 hI)
        _ = 2 * n ^ 4 := by ring
    have h2 : ∑ C ∈ comps, 2 * n * C.card ≤ 2 * n ^ 4 := by
      rw [← Finset.mul_sum, hsum_card]
      calc 2 * n * I.card ≤ 2 * n * n ^ 2 := Nat.mul_le_mul_left _ hI
        _ = 2 * n ^ 3 := by ring
        _ ≤ 2 * n ^ 4 := Nat.mul_le_mul_left 2 (pow_le_pow_four n).2
    have h3 : ∑ C ∈ comps, C.card * C.card ≤ n ^ 4 := by
      calc ∑ C ∈ comps, C.card * C.card ≤ ∑ C ∈ comps, C.card * I.card := by
            refine Finset.sum_le_sum fun C hC ↦ Nat.mul_le_mul_left C.card ?_
            rw [← hsum_card]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hC
        _ = I.card * I.card := by rw [← Finset.sum_mul, hsum_card]
        _ ≤ n ^ 2 * n ^ 2 := Nat.mul_le_mul hI hI
        _ = n ^ 4 := by ring
    have h4 : ∑ _C ∈ comps, n * n ≤ n ^ 4 := by
      rw [Finset.sum_const, smul_eq_mul]
      exact (Nat.mul_le_mul_right _ hcomps_card).trans_eq (by ring)
    simp only [compCost, Finset.sum_add_distrib]
    change (∑ C ∈ comps, 2 * C.card * I.card) + (∑ C ∈ comps, 2 * n * C.card) +
      (∑ C ∈ comps, C.card * C.card) + (∑ _C ∈ comps, n * n) ≤ 6 * n ^ 4
    omega
  have hpow := pow_le_pow_four n
  have hall' : (allPairsDistM H).time ≤ 3 * n ^ 4 := hall.trans (Nat.mul_le_mul_left 3 hpow.2)
  have hscan' := hscan.trans (Nat.add_le_add hwork_len hsum_comp)
  have h24 : n ^ 2 ≤ n ^ 4 := hpow.1
  change (allPairsDistM H).time + (n ^ 2 + (scanComponentsM H R goal I
    (enum.flatMap fun u ↦ enum.map fun v ↦ (u, v)) I).time) ≤ 11 * n ^ 4
  omega

/-- Instrumented operation count of `existsSafeWalkAtGivenDistanceM` over
`Finset.univ.toList`. -/
noncomputable def algCheckWalkDSteps (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) (R : MoveRule) (goal : SpanGoal) : ℕ :=
  (existsSafeWalkAtGivenDistanceM H D R goal Finset.univ.toList).time

theorem algCheckWalkDSteps_def (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) (R : MoveRule) (goal : SpanGoal) :
    algCheckWalkDSteps H D R goal =
      (existsSafeWalkAtGivenDistanceM H D R goal Finset.univ.toList).time := by rfl

/-- Explicit `O(n^4)` operation bound for `existsSafeWalkAtGivenDistanceM`. -/
theorem algCheckWalkDSteps_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) (R : MoveRule) (goal : SpanGoal) :
    algCheckWalkDSteps H D R goal ≤ 11 * (Fintype.card V) ^ 4 := by
  rw [algCheckWalkDSteps_def]
  have hlen : (Finset.univ : Finset V).toList.length ≤ Fintype.card V :=
    (Finset.nodup_toList _).length_le_card.trans_eq Finset.card_univ
  exact existsSafeWalkAtGivenDistanceM_time_le H D R goal Finset.univ.toList hlen

end TimedAlgD

/-! ### 4. Timed Span Computation Algorithm (`algSpan`, `thm:algComputeSpan`) -/

section TimedComputeSpanAlg

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Timed downward scan matching `computeSpanAux`. -/
def computeSpanAuxM (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : MoveRule) (goal : SpanGoal) (enum : List V) : ℕ → TimeM ℕ ℕ
  | 0 => pure 0
  | d + 1 =>
    TimeM.bind (existsSafeWalkAtGivenDistanceM H (d + 1) R goal enum) fun ok ↦
      if ok then pure (d + 1)
      else computeSpanAuxM H R goal enum d

theorem computeSpanAuxM_zero (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : MoveRule) (goal : SpanGoal) (enum : List V) :
    computeSpanAuxM H R goal enum 0 = pure 0 := by rfl

theorem computeSpanAuxM_succ (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : MoveRule) (goal : SpanGoal) (enum : List V) (d : ℕ) :
    computeSpanAuxM H R goal enum (d + 1) =
      TimeM.bind (existsSafeWalkAtGivenDistanceM H (d + 1) R goal enum) fun ok ↦
        if ok then pure (d + 1)
        else computeSpanAuxM H R goal enum d := by rfl

/-- Timed span algorithm matching Algorithm 2 (`algSpan`) parameterized by `enum : List V`. -/
def computeSpanM (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : MoveRule) (goal : SpanGoal) (enum : List V) : TimeM ℕ ℕ :=
  TimeM.bind (computeRadiusM H) fun r ↦
    computeSpanAuxM H R goal enum r

private lemma computeSpanAuxM_ret (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : MoveRule) (goal : SpanGoal) (enum : List V) (hc : ∀ v : V, v ∈ enum) (k : ℕ) :
    (computeSpanAuxM H R goal enum k).ret = computeSpanAux H R goal k := by
  induction k with
  | zero => rw [computeSpanAuxM_zero, computeSpanAux_zero, ret_pure]
  | succ k ih =>
    rw [computeSpanAuxM_succ, computeSpanAux_succ]
    simp only [ret_timeM_bind, existsSafeWalkAtGivenDistanceM_ret H (k + 1) R goal enum hc]
    split_ifs <;> simp [ih]

/-- Exact return equivalence between `computeSpanM` and `computeSpan` whenever `enum` covers
`V`. -/
theorem computeSpanM_ret (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : MoveRule) (goal : SpanGoal) (enum : List V) (hc : ∀ v : V, v ∈ enum) :
    (computeSpanM H R goal enum).ret = computeSpan H R goal := by
  rw [computeSpanM, computeSpan_def]
  simp only [ret_timeM_bind, computeRadiusM_ret]
  exact computeSpanAuxM_ret H R goal enum hc (computeRadius H)

private lemma computeSpanAuxM_time_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : MoveRule) (goal : SpanGoal) (enum : List V)
    (hlen : enum.length ≤ Fintype.card V) (k : ℕ) :
    (computeSpanAuxM H R goal enum k).time ≤ k * (11 * (Fintype.card V) ^ 4) := by
  induction k with
  | zero => simp [computeSpanAuxM_zero]
  | succ k ih =>
    rw [computeSpanAuxM_succ]
    simp only [time_timeM_bind]
    have hstep := existsSafeWalkAtGivenDistanceM_time_le H (k + 1) R goal enum hlen
    split_ifs
    · have : 1 * (11 * (Fintype.card V) ^ 4) ≤ (k + 1) * (11 * (Fintype.card V) ^ 4) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le k))
      simp only [time_pure, add_zero]
      omega
    · rw [Nat.succ_mul]
      omega

/-- Explicit `O(n^5)` operation-count upper bound for `computeSpanM` whenever
`enum.length ≤ Fintype.card V`. -/
theorem computeSpanM_time_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : MoveRule) (goal : SpanGoal) (enum : List V)
    (hlen : enum.length ≤ Fintype.card V) :
    (computeSpanM H R goal enum).time ≤ 16 * (Fintype.card V) ^ 5 := by
  rw [computeSpanM]
  simp only [time_timeM_bind, computeRadiusM_ret]
  set n := Fintype.card V
  have hrad := computeRadiusM_time_le H
  have hloop : (computeSpanAuxM H R goal enum (computeRadius H)).time ≤ 11 * n ^ 5 := by
    calc (computeSpanAuxM H R goal enum (computeRadius H)).time
        ≤ computeRadius H * (11 * n ^ 4) :=
          computeSpanAuxM_time_le H R goal enum hlen (computeRadius H)
      _ ≤ n * (11 * n ^ 4) := Nat.mul_le_mul_right _ (computeRadius_le_card H)
      _ = 11 * n ^ 5 := by ring
  have h25 : n ^ 2 ≤ n ^ 5 := by
    cases n with
    | zero => simp
    | succ k => exact Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
  have h35 : n ^ 3 ≤ n ^ 5 := by
    cases n with
    | zero => simp
    | succ k => exact Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
  have hrad' : (computeRadiusM H).time ≤ 3 * n ^ 5 + n ^ 5 :=
    hrad.trans (Nat.add_le_add (Nat.mul_le_mul_left 3 h35) h25)
  calc (computeRadiusM H).time + (computeSpanAuxM H R goal enum (computeRadius H)).time
      ≤ (3 * n ^ 5 + n ^ 5) + 11 * n ^ 5 := Nat.add_le_add hrad' hloop
    _ = 15 * n ^ 5 := by ring
    _ ≤ 16 * n ^ 5 := Nat.mul_le_mul_right _ (by decide)

/-- Instrumented operation count of the downward loop `computeSpanAuxM` over
`Finset.univ.toList`. -/
noncomputable def algSpanAuxSteps (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : MoveRule) (goal : SpanGoal) (k : ℕ) : ℕ :=
  (computeSpanAuxM H R goal Finset.univ.toList k).time

theorem algSpanAuxSteps_def (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : MoveRule) (goal : SpanGoal) (k : ℕ) :
    algSpanAuxSteps H R goal k =
      (computeSpanAuxM H R goal Finset.univ.toList k).time := by rfl

/-- Instrumented operation count of `computeSpanM` over `Finset.univ.toList`. -/
noncomputable def algSpanSteps (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : MoveRule) (goal : SpanGoal) : ℕ :=
  (computeSpanM H R goal Finset.univ.toList).time

theorem algSpanSteps_def (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : MoveRule) (goal : SpanGoal) :
    algSpanSteps H R goal =
      (computeSpanM H R goal Finset.univ.toList).time := by rfl

/-- Explicit `O(n^5)` operation bound for `computeSpanM`. -/
theorem algSpanSteps_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : MoveRule) (goal : SpanGoal) :
    algSpanSteps H R goal ≤ 16 * (Fintype.card V) ^ 5 := by
  rw [algSpanSteps_def]
  have hlen : (Finset.univ : Finset V).toList.length ≤ Fintype.card V :=
    (Finset.nodup_toList _).length_le_card.trans_eq Finset.card_univ
  exact computeSpanM_time_le H R goal Finset.univ.toList hlen

end TimedComputeSpanAlg

/-! ### 5. Executable `TimeM` Witness -/

section ExecutableWitnesses

/-- Executable `TimeM` verification on `K_3` (`⊤ : SimpleGraph (Fin 3)`) using `List.finRange 3`:
both decision and span computation return exact answers within the `O(n^4)` and `O(n^5)`
operation bounds. -/
theorem timeM_complete3_witness :
    (existsSafeWalkAtGivenDistanceM (⊤ : SimpleGraph (Fin 3)) 1 .traditional .vertex
      (List.finRange 3)).ret = true ∧
    (existsSafeWalkAtGivenDistanceM (⊤ : SimpleGraph (Fin 3)) 1 .traditional .vertex
      (List.finRange 3)).time ≤ 11 * 3 ^ 4 ∧
    (computeSpanM (⊤ : SimpleGraph (Fin 3)) .traditional .vertex (List.finRange 3)).ret = 1 ∧
    (computeSpanM (⊤ : SimpleGraph (Fin 3)) .traditional .vertex
      (List.finRange 3)).time ≤ 16 * 3 ^ 5 := by
  decide

end ExecutableWitnesses

end Papers.arxiv_2111_08980
