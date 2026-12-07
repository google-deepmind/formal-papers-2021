module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elod P. Csirmaz, Laszlo Csirmaz, "Algebra
   of Data Reconciliation", arXiv:2110.06313 (v3), https://arxiv.org/abs/2110.06313. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Extension.ForestPoset
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Logic.Relation

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.Order.WellFounded

/-!
# Node Structures, Value Partitions, and Filesystems

This module formalizes Sections 2.1–2.2 (``) of *Algebra of Data
Reconciliation* (`arXiv:2110.06313v3`), covering:
1. **Node structures**: a partial parent function `parent : N → Option N` without loops or infinite
   forward parent chains (`WellFounded`), inducing a forest partial order `T.le` (`n ⪯ m`, root
   minimal) and strict ancestor order `T.lt` (`n ≺ m`).
2. **Filesystem values and filesystems**: the disjoint value partition `FsValue D F E` with types
   `ValueType` (`dir`, `file`, `empty`), standing value assumptions
   `[Nonempty D] [Nonempty E] [Nontrivial F]`, and filesystems `Filesystem T D F E` satisfying the
   tree property (`T.IsTree`, proved equivalent to the branch characterization).

## Main declarations

* `NodeStructure`, `NodeStructure.lt`, `NodeStructure.le`, `NodeStructure.IsRoot`,
  `NodeStructure.IndepNodes`, `NodeStructure.isForestPoset_le`,
  `NodeStructure.exists_maximal_of_finset`, `NodeStructure.existsUnique_root_le`.
* `ValueType`, `FsValue`, `FsValue.defaultOfType`, `exists_ne_of_same_tp`.
* `NodeStructure.IsTreeTp`, `NodeStructure.IsTree`, `NodeStructure.isTree_iff_branch`,
  `Filesystem`, `Filesystem.allEmpty`, `Filesystem.update`.

## Source correspondence

* Section 2.1 (Node structure): `NodeStructure`, `NodeStructure.lt`, `NodeStructure.le`,
  `NodeStructure.IsRoot`, `NodeStructure.IndepNodes`.
* Section 2.2 (Filesystem values, filesystems): `ValueType`, `FsValue`, `NodeStructure.IsTree`,
  `NodeStructure.isTree_iff_branch`, `Filesystem`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_06313

section ExposedData

@[expose] public section

universe u v w z

/-- A node structure on `N` consists of a partial parent function `parent : N → Option N`
having no loops or infinite parent chains (captured by well-foundedness of the parent relation
`p` immediately above `c`, i.e., `parent c = some p`). -/
@[ext]
structure NodeStructure (N : Type u) where
  /-- Immediate parent of a non-root node (`none` on roots). -/
  parent : N → Option N
  /-- No loops or infinite forward `parent` chains. -/
  wf : WellFounded (fun p c : N ↦ parent c = some p)

/-- The three disjoint value types of a filesystem: directory (`D`), file (`F`), and empty (`E`). -/
inductive ValueType : Type
  | dir
  | file
  | empty
  deriving DecidableEq, Repr

/-- Linear rank on `ValueType` matching `E < F < D`. -/
def ValueType.rank : ValueType → ℕ
  | .empty => 0
  | .file => 1
  | .dir => 2

instance instFintypeValueType : Fintype ValueType where
  elems := ⟨{.dir, .file, .empty}, by decide⟩
  complete v := by cases v <;> decide

instance instLinearOrderValueType : LinearOrder ValueType :=
  LinearOrder.lift' ValueType.rank fun a b h ↦ by cases a <;> cases b <;> simp_all [ValueType.rank]

/-- A filesystem value in the disjoint union `D ⊔ F ⊔ E`. -/
inductive FsValue (D : Type v) (F : Type w) (E : Type z) : Type (max v w z)
  | dir : D → FsValue D F E
  | file : F → FsValue D F E
  | empty : E → FsValue D F E
  deriving DecidableEq

/-- The partition tag (`tp`) of a filesystem value. -/
def FsValue.tp {D : Type v} {F : Type w} {E : Type z} :
    FsValue D F E → ValueType
  | .dir _ => .dir
  | .file _ => .file
  | .empty _ => .empty

end

end ExposedData

public section

universe u v w z

section ValueAPI

variable {D : Type v} {F : Type w} {E : Type z}

@[simp]
theorem FsValue.tp_dir (d : D) : (FsValue.dir d : FsValue D F E).tp = .dir :=
  rfl

@[simp]
theorem FsValue.tp_file (f : F) : (FsValue.file f : FsValue D F E).tp = .file :=
  rfl

@[simp]
theorem FsValue.tp_empty (e : E) : (FsValue.empty e : FsValue D F E).tp = .empty :=
  rfl

@[simp]
theorem ValueType.rank_empty : ValueType.empty.rank = 0 :=
  rfl

@[simp]
theorem ValueType.rank_file : ValueType.file.rank = 1 :=
  rfl

@[simp]
theorem ValueType.rank_dir : ValueType.dir.rank = 2 :=
  rfl

/-- Canonical representative value of a given `ValueType` under `[Nonempty D]`, `[Nonempty F]`,
and `[Nonempty E]`. -/
noncomputable def FsValue.defaultOfType [Nonempty D] [Nonempty F] [Nonempty E] :
    ValueType → FsValue D F E
  | .dir => .dir (Classical.arbitrary D)
  | .file => .file (Classical.arbitrary F)
  | .empty => .empty (Classical.arbitrary E)

@[simp]
theorem FsValue.tp_defaultOfType [Nonempty D] [Nonempty F] [Nonempty E] (t : ValueType) :
    (FsValue.defaultOfType (D := D) (F := F) (E := E) t).tp = t := by
  cases t <;> rfl

/-- Given `[Nonempty D] [Nonempty F] [Nonempty E]`, every `ValueType` is inhabited. -/
theorem exists_fsValue_of_tp [Nonempty D] [Nonempty F] [Nonempty E] (t : ValueType) :
    ∃ x : FsValue D F E, x.tp = t :=
  ⟨FsValue.defaultOfType t, FsValue.tp_defaultOfType t⟩

/-- If `D`, `F`, and `E` are all nontrivial, every value has a distinct value of the same type. -/
theorem exists_ne_of_same_tp [Nontrivial D] [Nontrivial F] [Nontrivial E]
    (x : FsValue D F E) :
    ∃ y : FsValue D F E, y ≠ x ∧ y.tp = x.tp := by
  cases x with
  | dir d =>
    obtain ⟨d', hd'⟩ := exists_ne d
    exact ⟨.dir d', fun h ↦ hd' (FsValue.dir.inj h), rfl⟩
  | file f =>
    obtain ⟨f', hf'⟩ := exists_ne f
    exact ⟨.file f', fun h ↦ hf' (FsValue.file.inj h), rfl⟩
  | empty e =>
    obtain ⟨e', he'⟩ := exists_ne e
    exact ⟨.empty e', fun h ↦ he' (FsValue.empty.inj h), rfl⟩

end ValueAPI

section NodeStructureAPI

variable {N : Type u} (T : NodeStructure N)

/-- Immediate parent relation: `parentRel T p c` holds when `p` is the immediate parent of `c`. -/
def NodeStructure.parentRel (p c : N) : Prop :=
  T.parent c = some p

/-- Definitional equality expanding `NodeStructure.parentRel`. -/
theorem NodeStructure.parentRel_def (p c : N) :
    T.parentRel p c = (T.parent c = some p) := by
  unfold NodeStructure.parentRel; rfl

@[simp]
theorem NodeStructure.parentRel_iff {p c : N} :
    T.parentRel p c ↔ T.parent c = some p := by
  unfold NodeStructure.parentRel; rfl

/-- `T.lt n m` (`n ≺ m`) holds when `n` is strictly above `m`, i.e., `n = parent^i(m)` for
some `i ≥ 1`. -/
def NodeStructure.lt (n m : N) : Prop :=
  Relation.TransGen T.parentRel n m

/-- Definitional equality expanding `NodeStructure.lt`. -/
theorem NodeStructure.lt_def (n m : N) :
    T.lt n m = Relation.TransGen T.parentRel n m := by
  unfold NodeStructure.lt; rfl

/-- `T.le n m` (`n ⪯ m`) holds when `n ≺ m` or `n = m`. -/
def NodeStructure.le (n m : N) : Prop :=
  Relation.ReflTransGen T.parentRel n m

/-- Definitional equality expanding `NodeStructure.le`. -/
theorem NodeStructure.le_def (n m : N) :
    T.le n m = Relation.ReflTransGen T.parentRel n m := by
  unfold NodeStructure.le; rfl

/-- A node is a root if `parent n = none`. -/
def NodeStructure.IsRoot (n : N) : Prop :=
  T.parent n = none

/-- Definitional equality expanding `NodeStructure.IsRoot`. -/
theorem NodeStructure.isRoot_def (n : N) :
    T.IsRoot n = (T.parent n = none) := by
  unfold NodeStructure.IsRoot; rfl

@[simp]
theorem NodeStructure.isRoot_iff {n : N} :
    T.IsRoot n ↔ T.parent n = none := by
  unfold NodeStructure.IsRoot; rfl

/-- Two nodes are incomparable / independent (`n ∥ m`) when neither is an ancestor of the
other. -/
def NodeStructure.IndepNodes (n m : N) : Prop :=
  ¬ T.le n m ∧ ¬ T.le m n

/-- Definitional equality expanding `NodeStructure.IndepNodes`. -/
theorem NodeStructure.indepNodes_def (n m : N) :
    T.IndepNodes n m = (¬ T.le n m ∧ ¬ T.le m n) := by
  unfold NodeStructure.IndepNodes; rfl

@[simp]
theorem NodeStructure.indepNodes_iff {n m : N} :
    T.IndepNodes n m ↔ ¬ T.le n m ∧ ¬ T.le m n := by
  unfold NodeStructure.IndepNodes; rfl

theorem NodeStructure.indepNodes_symm {n m : N} (h : T.IndepNodes n m) :
    T.IndepNodes m n :=
  ⟨h.2, h.1⟩

theorem NodeStructure.not_indepNodes_self (n : N) :
    ¬ T.IndepNodes n n :=
  fun h ↦ h.1 Relation.ReflTransGen.refl

variable {T}

theorem NodeStructure.lt_of_parent {p c : N} (h : T.parent c = some p) :
    T.lt p c := by
  rw [NodeStructure.lt_def]
  exact Relation.TransGen.single h

theorem NodeStructure.le_of_parent {p c : N} (h : T.parent c = some p) :
    T.le p c := by
  rw [NodeStructure.le_def]
  exact Relation.ReflTransGen.single h

@[simp]
theorem NodeStructure.le_refl (n : N) : T.le n n := by
  rw [NodeStructure.le_def]

theorem NodeStructure.le_trans {a b c : N} (hab : T.le a b) (hbc : T.le b c) :
    T.le a c := by
  rw [NodeStructure.le_def] at hab hbc ⊢
  exact Relation.ReflTransGen.trans hab hbc

theorem NodeStructure.le_of_lt {a b : N} (h : T.lt a b) : T.le a b := by
  rw [NodeStructure.lt_def] at h
  rw [NodeStructure.le_def]
  exact Relation.TransGen.to_reflTransGen h

theorem NodeStructure.lt_trans {a b c : N} (hab : T.lt a b) (hbc : T.lt b c) :
    T.lt a c := by
  rw [NodeStructure.lt_def] at hab hbc ⊢
  exact Relation.TransGen.trans hab hbc

theorem NodeStructure.lt_of_lt_of_le {a b c : N} (hab : T.lt a b) (hbc : T.le b c) :
    T.lt a c := by
  rw [NodeStructure.le_def, Relation.reflTransGen_iff_eq_or_transGen] at hbc
  rcases hbc with rfl | hbc
  · exact hab
  · exact hab.trans hbc

theorem NodeStructure.lt_of_le_of_lt {a b c : N} (hab : T.le a b) (hbc : T.lt b c) :
    T.lt a c := by
  rw [NodeStructure.le_def, Relation.reflTransGen_iff_eq_or_transGen] at hab
  rcases hab with rfl | hab
  · exact hbc
  · exact hab.trans hbc

theorem NodeStructure.le_iff_eq_or_lt {a b : N} :
    T.le a b ↔ a = b ∨ T.lt a b := by
  rw [NodeStructure.le_def, NodeStructure.lt_def, Relation.reflTransGen_iff_eq_or_transGen, eq_comm]

/-- `T.lt` is well-founded because `T.parentRel` is well-founded. -/
theorem NodeStructure.wf_lt : WellFounded T.lt := by
  have hwf : WellFounded (Relation.TransGen T.parentRel) := T.wf.transGen
  have heq : T.lt = Relation.TransGen T.parentRel := by
    funext a b
    exact propext (by rw [NodeStructure.lt_def])
  rw [heq]
  exact hwf

theorem NodeStructure.lt_irrefl (n : N) : ¬ T.lt n n :=
  (WellFounded.irrefl T.wf_lt).irrefl n

theorem NodeStructure.lt_asymm {a b : N} (hab : T.lt a b) : ¬ T.lt b a :=
  fun hba ↦ T.lt_irrefl a (hab.trans hba)

theorem NodeStructure.le_antisymm {a b : N} (hab : T.le a b) (hba : T.le b a) :
    a = b := by
  rw [NodeStructure.le_iff_eq_or_lt] at hab hba
  rcases hab with rfl | h1
  · rfl
  · rcases hba with rfl | h2
    · rfl
    · exact absurd (h1.trans h2) (T.lt_irrefl a)

/-- The ancestor relation `T.le` forms a partial order on `N`. -/
theorem NodeStructure.isPartialOrder_le : IsPartialOrder N T.le where
  refl := T.le_refl
  trans _ _ _ := T.le_trans
  antisymm _ _ := T.le_antisymm

theorem NodeStructure.isRoot_iff_minimal (n : N) :
    T.IsRoot n ↔ ∀ m, T.le m n → m = n := by
  constructor
  · intro hn m hmn
    rw [NodeStructure.le_def] at hmn
    rcases (Relation.ReflTransGen.cases_tail hmn) with rfl | ⟨k, -, hkn⟩
    · rfl
    · simp only [NodeStructure.parentRel_iff, NodeStructure.isRoot_iff] at hkn hn
      rw [hn] at hkn
      cases hkn
  · intro hmin
    by_contra hn
    rw [NodeStructure.isRoot_iff] at hn
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hn
    have hpn : T.le p n := T.le_of_parent hp
    have heq : p = n := hmin p hpn
    subst heq
    exact T.lt_irrefl p (T.lt_of_parent hp)

/-- Any ancestor strictly above a node `m` lies at or above `m`'s immediate parent `p`. -/
theorem NodeStructure.le_parent_of_lt {n m p : N} (hnm : T.lt n m) (hp : T.parent m = some p) :
    T.le n p := by
  rw [NodeStructure.lt_def, Relation.TransGen.tail'_iff] at hnm
  obtain ⟨k, hnk, hkm⟩ := hnm
  simp only [NodeStructure.parentRel_iff, hp, Option.some.injEq] at hkm
  subst hkm
  rw [NodeStructure.le_def]
  exact hnk

/-- Any node strictly below `n` lies at or below some child `c` of `n`. -/
theorem NodeStructure.exists_child_le_of_lt {n m : N} (hnm : T.lt n m) :
    ∃ c : N, T.parent c = some n ∧ T.le c m := by
  rw [NodeStructure.lt_def, Relation.TransGen.head'_iff] at hnm
  obtain ⟨c, hnc, hcm⟩ := hnm
  exact ⟨c, hnc, hcm⟩

/-- The partial order `T.le` induced by `T : NodeStructure N` is a forest poset
(`Order.IsForestPoset` from `PaperLib.Order.Extension.ForestPoset`): any two ancestors of a
common node are comparable. -/
theorem NodeStructure.isForestPoset_le :
    @Order.IsForestPoset N ⟨T.le⟩ := by
  intro x x' y hxy hx'y
  induction y using T.wf.induction generalizing x x' with
  | h y ih =>
    rcases T.le_iff_eq_or_lt.mp hxy with rfl | hxylt
    · exact Or.inr hx'y
    · rcases T.le_iff_eq_or_lt.mp hx'y with rfl | hx'ylt
      · exact Or.inl hxy
      · rw [NodeStructure.lt_def, Relation.TransGen.tail'_iff] at hxylt
        obtain ⟨p, hxp, hpy⟩ := hxylt
        simp only [NodeStructure.parentRel_iff] at hpy
        exact ih p hpy hxp (T.le_parent_of_lt hx'ylt hpy)

/-- Any two nodes comparable to a common descendant are comparable to each other. -/
theorem NodeStructure.comparable_of_le_of_le {x x' y : N} (hxy : T.le x y) (hx'y : T.le x' y) :
    T.le x x' ∨ T.le x' x :=
  T.isForestPoset_le hxy hx'y

/-- A nonempty finite set of nodes has a `T.le`-maximal (lowest) node. -/
theorem NodeStructure.exists_maximal_of_finset {s : Finset N} (hs : s.Nonempty) :
    ∃ n ∈ s, ∀ m ∈ s, T.le n m → m = n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s' _ ih =>
    rcases s'.eq_empty_or_nonempty with rfl | hs'
    · refine ⟨a, Finset.mem_singleton_self a, fun m hm _ ↦ ?_⟩
      exact Finset.mem_singleton.mp hm
    · obtain ⟨n, hns', hmax⟩ := ih hs'
      by_cases hna : T.le n a
      · refine ⟨a, Finset.mem_insert_self a s', fun m hm ham ↦ ?_⟩
        rcases Finset.mem_insert.mp hm with rfl | hms'
        · rfl
        · have heq : m = n := hmax m hms' (hna.trans ham)
          subst heq
          exact T.le_antisymm hna ham
      · refine ⟨n, Finset.mem_insert_of_mem hns', fun m hm hnm ↦ ?_⟩
        rcases Finset.mem_insert.mp hm with rfl | hms'
        · exact absurd hnm hna
        · exact hmax m hms' hnm

/-- Every node `n` lies at or below a unique root `r`. -/
theorem NodeStructure.existsUnique_root_le (n : N) :
    ∃! r : N, T.IsRoot r ∧ T.le r n := by
  induction n using T.wf.induction with
  | h n ih =>
    cases h : T.parent n with
    | none =>
      refine ⟨n, ⟨h, T.le_refl n⟩, fun r' ⟨hr', hr'n⟩ ↦ ?_⟩
      rcases T.le_iff_eq_or_lt.mp hr'n with rfl | hlt
      · rfl
      · rw [NodeStructure.lt_def, Relation.TransGen.tail'_iff] at hlt
        obtain ⟨k, -, hkn⟩ := hlt
        simp only [NodeStructure.parentRel_iff, h] at hkn
        cases hkn
    | some p =>
      obtain ⟨r, ⟨hr_root, hrp⟩, huniq⟩ := ih p h
      refine ⟨r, ⟨hr_root, hrp.trans (T.le_of_parent h)⟩, fun r' ⟨hr'_root, hr'n⟩ ↦ ?_⟩
      rcases T.le_iff_eq_or_lt.mp hr'n with rfl | hlt
      · simp_all [NodeStructure.isRoot_iff]
      · exact huniq r' ⟨hr'_root, T.le_parent_of_lt hlt h⟩

end NodeStructureAPI

section FilesystemAPI

variable {N : Type u} {D : Type v} {F : Type w} {E : Type z}

/-- A branch starting from a root in `T`: a downward-closed partial sequence `b : ℕ → Option N`
whose index `0` is a root and each active step `b (k + 1) = some y` has `b k = some x` with
`T.parent y = some x`. -/
def NodeStructure.IsBranch (T : NodeStructure N) (b : ℕ → Option N) : Prop :=
  (∃ r, b 0 = some r ∧ T.IsRoot r) ∧
    ∀ k y, b (k + 1) = some y → ∃ x, b k = some x ∧ T.parent y = some x

private theorem isBranch_lt_of_lt {N : Type u} {T : NodeStructure N} {b : ℕ → Option N}
    (hb : T.IsBranch b) {i j : ℕ} (hij : i < j) :
    ∀ y, b j = some y → ∃ x, b i = some x ∧ T.lt x y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction k generalizing i with
  | zero =>
    intro y hy
    obtain ⟨x, hbx, hpar⟩ := hb.2 i y hy
    exact ⟨x, hbx, T.lt_of_parent hpar⟩
  | succ k ih =>
    intro y hy
    have hlt_step : i < i + k + 1 := by omega
    obtain ⟨z, hbz, hpar⟩ := hb.2 (i + k + 1) y hy
    obtain ⟨x, hbx, hxz⟩ := ih hlt_step z hbz
    exact ⟨x, hbx, hxz.trans (T.lt_of_parent hpar)⟩

/-- Construct a finite branch ending at a given node `m` by well-founded recursion on `T`. -/
private theorem exists_branch_mem {N : Type u} (T : NodeStructure N) (m : N) :
    ∃ (b : ℕ → Option N) (k : ℕ), T.IsBranch b ∧ b k = some m := by
  induction m using T.wf.induction with
  | h m ih =>
    cases h : T.parent m with
    | none =>
      refine ⟨fun i ↦ if i = 0 then some m else none, 0,
        ⟨⟨m, rfl, h⟩, fun k y hy ↦ by simp at hy⟩, rfl⟩
    | some p =>
      obtain ⟨b, k, ⟨hb0, hstep⟩, hbk⟩ := ih p h
      let b' : ℕ → Option N := fun i ↦ if i ≤ k then b i else if i = k + 1 then some m else none
      refine ⟨b', k + 1, ⟨?_, ?_⟩, ?_⟩
      · obtain ⟨r, hr0, hrr⟩ := hb0
        exact ⟨r, by simp [b', hr0], hrr⟩
      · intro j y hy
        dsimp [b'] at hy ⊢
        split_ifs at hy with hjk hjk1
        · obtain ⟨x, hbx, hpx⟩ := hstep j y hy
          have hjk_le : j ≤ k := Nat.le_of_succ_le hjk
          exact ⟨x, by simp [hjk_le, hbx], hpx⟩
        · obtain rfl := Option.some.inj hy
          have hjk_eq : j = k := by omega
          subst hjk_eq
          exact ⟨p, by simp [hbk], h⟩
      · simp [b']

/-- Along any branch `b` of `T`, each node appears at most once. -/
theorem NodeStructure.IsBranch.injective_some {T : NodeStructure N} {b : ℕ → Option N}
    (hb : T.IsBranch b) {i j : ℕ} {x : N} (hi : b i = some x) (hj : b j = some x) :
    i = j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · obtain ⟨x', hbx', hlt⟩ := isBranch_lt_of_lt hb hij x hj
    rw [hi, Option.some.injEq] at hbx'
    exact absurd (hbx' ▸ hlt) (T.lt_irrefl x)
  · rfl
  · obtain ⟨x', hbx', hlt⟩ := isBranch_lt_of_lt hb hij x hi
    rw [hj, Option.some.injEq] at hbx'
    exact absurd (hbx' ▸ hlt) (T.lt_irrefl x)

/-- Every node has finitely many ancestors under `T.le`, contained in a `Finset N`. -/
theorem NodeStructure.exists_finset_ancestors (T : NodeStructure N) (a : N) :
    ∃ s : Finset N, ∀ x, T.le x a → x ∈ s := by
  classical
  induction a using T.wf.induction with
  | h a ih =>
    cases hp : T.parent a with
    | none =>
      refine ⟨{a}, fun x hxa ↦ ?_⟩
      exact Finset.mem_singleton.mpr ((T.isRoot_iff_minimal a).mp hp x hxa)
    | some p =>
      obtain ⟨s, hs⟩ := ih p hp
      refine ⟨insert a s, fun x hxa ↦ ?_⟩
      rcases T.le_iff_eq_or_lt.mp hxa with rfl | hlt
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hs x (T.le_parent_of_lt hlt hp))

/-- Type-level tree property for a type assignment `τ : N → ValueType`: every non-empty node has
a directory parent, and every branch starting from a root is eventually empty. -/
def NodeStructure.IsTreeTp (T : NodeStructure N) (τ : N → ValueType) : Prop :=
  (∀ ⦃m p : N⦄, T.parent m = some p → τ m ≠ .empty → τ p = .dir) ∧
    (∀ b : ℕ → Option N, T.IsBranch b → ∃ k, ∀ x, b k = some x → τ x = .empty)

/-- Definitional equality expanding `NodeStructure.IsTreeTp`. -/
theorem NodeStructure.isTreeTp_def (T : NodeStructure N) (τ : N → ValueType) :
    T.IsTreeTp τ =
      ((∀ ⦃m p : N⦄, T.parent m = some p → τ m ≠ .empty → τ p = .dir) ∧
        (∀ b : ℕ → Option N, T.IsBranch b → ∃ k, ∀ x, b k = some x → τ x = .empty)) := by
  unfold NodeStructure.IsTreeTp; rfl

/-- A value assignment `Φ : N → FsValue D F E` satisfies the tree property when every non-empty
node has a directory parent and every branch starting from a root is eventually empty. -/
def NodeStructure.IsTree (T : NodeStructure N) (Φ : N → FsValue D F E) : Prop :=
  T.IsTreeTp (fun n ↦ (Φ n).tp)

/-- Definitional equality expanding `NodeStructure.IsTree`. -/
theorem NodeStructure.isTree_def (T : NodeStructure N) (Φ : N → FsValue D F E) :
    T.IsTree Φ =
      ((∀ ⦃m p : N⦄, T.parent m = some p → (Φ m).tp ≠ .empty → (Φ p).tp = .dir) ∧
        (∀ b : ℕ → Option N, T.IsBranch b → ∃ k, ∀ x, b k = some x → (Φ x).tp = .empty)) := by
  unfold NodeStructure.IsTree NodeStructure.IsTreeTp; rfl

/-- Equivalence between `T.IsTree Φ` and type-level `T.IsTreeTp (fun n ↦ (Φ n).tp)`. -/
theorem NodeStructure.isTree_iff_isTreeTp (T : NodeStructure N) (Φ : N → FsValue D F E) :
    T.IsTree Φ ↔ T.IsTreeTp (fun n ↦ (Φ n).tp) := by
  unfold NodeStructure.IsTree; rfl

theorem NodeStructure.IsTreeTp.parent_eq_dir {T : NodeStructure N} {τ : N → ValueType}
    (hτ : T.IsTreeTp τ) {m p : N} (hmp : T.parent m = some p) (hm : τ m ≠ .empty) :
    τ p = .dir :=
  hτ.1 hmp hm

theorem NodeStructure.IsTree.parent_tp_eq_dir {T : NodeStructure N} {Φ : N → FsValue D F E}
    (hΦ : T.IsTree Φ) {m p : N} (hmp : T.parent m = some p) (hm : (Φ m).tp ≠ .empty) :
    (Φ p).tp = .dir :=
  hΦ.1 hmp hm

theorem NodeStructure.IsTreeTp.eq_dir_of_lt {T : NodeStructure N} {τ : N → ValueType}
    (hτ : T.IsTreeTp τ) {n m : N} (hnm : T.lt n m) (hm : τ m ≠ .empty) :
    τ n = .dir := by
  rw [NodeStructure.lt_def] at hnm
  induction hnm using Relation.TransGen.head_induction_on with
  | single h => exact hτ.1 h hm
  | @head a b hab _ ihb =>
    have hb : τ b = .dir := ihb
    exact hτ.1 hab (by simp [hb])

theorem NodeStructure.IsTreeTp.eq_empty_of_lt {T : NodeStructure N} {τ : N → ValueType}
    (hτ : T.IsTreeTp τ) {n m : N} (hnm : T.lt n m) (hn : τ n ≠ .dir) :
    τ m = .empty := by
  by_contra hm
  exact hn (hτ.eq_dir_of_lt hnm hm)

theorem NodeStructure.IsTree.tp_eq_dir_of_lt {T : NodeStructure N} {Φ : N → FsValue D F E}
    (hΦ : T.IsTree Φ) {n m : N} (hnm : T.lt n m) (hm : (Φ m).tp ≠ .empty) :
    (Φ n).tp = .dir :=
  NodeStructure.IsTreeTp.eq_dir_of_lt hΦ hnm hm

theorem NodeStructure.IsTree.tp_eq_empty_of_lt {T : NodeStructure N} {Φ : N → FsValue D F E}
    (hΦ : T.IsTree Φ) {n m : N} (hnm : T.lt n m) (hn : (Φ n).tp ≠ .dir) :
    (Φ m).tp = .empty :=
  NodeStructure.IsTreeTp.eq_empty_of_lt hΦ hnm hn

theorem NodeStructure.IsTreeTp.eventually_empty_of_isBranch {T : NodeStructure N}
    {τ : N → ValueType} (hτ : T.IsTreeTp τ) {b : ℕ → Option N} (hb : T.IsBranch b) :
    ∃ k, ∀ m ≥ k, ∀ x, b m = some x → τ x = .empty := by
  obtain ⟨k, hk⟩ := hτ.2 b hb
  refine ⟨k, fun m hm x hbm ↦ ?_⟩
  rcases Nat.eq_or_lt_of_le hm with rfl | hlt
  · exact hk x hbm
  · obtain ⟨x₀, hbx₀, hx₀x⟩ := isBranch_lt_of_lt hb hlt x hbm
    exact hτ.eq_empty_of_lt hx₀x (by rw [hk x₀ hbx₀]; decide)

/-- Lifting type-level `IsTreeTp` from a base tree assignment `τ₀` when non-empty values lie
inside `τ₀`'s support plus a `Finset N`. -/
theorem NodeStructure.IsTreeTp.of_eventually_empty_subset {T : NodeStructure N}
    {τ τ₀ : N → ValueType} (hτ₀ : T.IsTreeTp τ₀)
    (hmono : ∀ ⦃m p : N⦄, T.parent m = some p → τ m ≠ .empty → τ p = .dir)
    (S : Finset N) (hsub : ∀ x, τ x ≠ .empty → τ₀ x ≠ .empty ∨ x ∈ S) :
    T.IsTreeTp τ := by
  refine ⟨hmono, fun b hb ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := hτ₀.eventually_empty_of_isBranch hb
  by_contra hne
  push Not at hne
  have hmem : ∀ i : ℕ, ∃ x, b (k₀ + i) = some x ∧ x ∈ S := by
    intro i
    obtain ⟨x, hbx, hτx⟩ := hne (k₀ + i)
    have hτ₀x := hk₀ (k₀ + i) (Nat.le_add_right k₀ i) x hbx
    exact ⟨x, hbx, (hsub x hτx).resolve_left (fun h ↦ h hτ₀x)⟩
  let f : ℕ → N := fun i ↦ Classical.choose (hmem i)
  have hfinj : Function.Injective f := fun i j hij ↦ by
    have hi := (Classical.choose_spec (hmem i)).1
    have hj := (Classical.choose_spec (hmem j)).1
    have hkeq := hb.injective_some hi (by simpa [f, hij] using hj)
    omega
  classical
  have himg : (Finset.range (S.card + 1)).image f ⊆ S := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (Classical.choose_spec (hmem i)).2
  have hcard := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ hfinj, Finset.card_range] at hcard
  omega

private theorem exists_finset_ancestors_finset {N : Type u} (T : NodeStructure N)
    (S : Finset N) : ∃ A : Finset N, ∀ x, (∃ a ∈ S, T.le x a) → x ∈ A := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, fun _ ⟨_, ha, _⟩ ↦ absurd ha (Finset.notMem_empty _)⟩
  | @insert a s _ ih =>
    obtain ⟨A₁, hA₁⟩ := T.exists_finset_ancestors a
    obtain ⟨A₂, hA₂⟩ := ih
    refine ⟨A₁ ∪ A₂, fun x ⟨b, hb, hxb⟩ ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact Finset.mem_union_left _ (hA₁ x hxb)
    · exact Finset.mem_union_right _ (hA₂ x ⟨b, hbs, hxb⟩)

/-- Every locally monotone type assignment with finite `Finset N` support satisfies `IsTreeTp`. -/
theorem NodeStructure.IsTreeTp.of_finite_support {T : NodeStructure N} {τ : N → ValueType}
    (hmono : ∀ ⦃m p : N⦄, T.parent m = some p → τ m ≠ .empty → τ p = .dir)
    (S : Finset N) (hsub : ∀ x, τ x ≠ .empty → x ∈ S) :
    T.IsTreeTp τ := by
  have hemp : T.IsTreeTp (fun _ : N ↦ ValueType.empty) :=
    ⟨fun _ _ _ h ↦ absurd rfl h, fun _ _ ↦ ⟨0, fun _ _ ↦ rfl⟩⟩
  exact NodeStructure.IsTreeTp.of_eventually_empty_subset hemp hmono S fun x hx ↦ Or.inr (hsub x hx)

/-- Every locally monotone type assignment whose non-empty support lies in the ancestors of a
`Finset N` satisfies `IsTreeTp`. -/
theorem NodeStructure.IsTreeTp.of_finite_le_support {T : NodeStructure N} {τ : N → ValueType}
    (hmono : ∀ ⦃m p : N⦄, T.parent m = some p → τ m ≠ .empty → τ p = .dir)
    (S : Finset N) (hsub : ∀ x, τ x ≠ .empty → ∃ a ∈ S, T.le x a) :
    T.IsTreeTp τ := by
  obtain ⟨A, hA⟩ := exists_finset_ancestors_finset T S
  exact NodeStructure.IsTreeTp.of_finite_support hmono A fun x hx ↦ hA x (hsub x hx)

/-- Characterization of `T.IsTree`: along every branch starting from a root, there are zero or
more directory values, then zero or one file value, followed by empty values only (every branch
is eventually empty, and every node strictly preceding a non-empty node has directory type). -/
theorem NodeStructure.isTree_iff_branch (T : NodeStructure N) (Φ : N → FsValue D F E) :
    T.IsTree Φ ↔
      ∀ b : ℕ → Option N, T.IsBranch b →
        (∀ i j x y, i < j → b i = some x → b j = some y →
          (Φ y).tp ≠ .empty → (Φ x).tp = .dir) ∧
        (∃ k, ∀ x, b k = some x → (Φ x).tp = .empty) := by
  constructor
  · intro hΦ b hb
    refine ⟨fun i j x y hij hbi hbj hy ↦ ?_, hΦ.2 b hb⟩
    obtain ⟨x', hbx', hlt⟩ := isBranch_lt_of_lt hb hij y hbj
    rw [hbi, Option.some.injEq] at hbx'
    subst hbx'
    exact hΦ.tp_eq_dir_of_lt hlt hy
  · intro hbr
    refine ⟨fun m p hmp hm ↦ ?_, fun b hb ↦ (hbr b hb).2⟩
    obtain ⟨b, k, hb, hbk⟩ := exists_branch_mem T p
    let b' : ℕ → Option N := fun i ↦ if i ≤ k then b i else if i = k + 1 then some m else none
    have hb' : T.IsBranch b' := by
      refine ⟨?_, ?_⟩
      · obtain ⟨r, hr0, hrr⟩ := hb.1
        exact ⟨r, by simp [b', hr0], hrr⟩
      · intro j y hy
        dsimp [b'] at hy ⊢
        split_ifs at hy with hjk hjk1
        · obtain ⟨x, hbx, hpx⟩ := hb.2 j y hy
          have hjk_le : j ≤ k := Nat.le_of_succ_le hjk
          exact ⟨x, by simp [hjk_le, hbx], hpx⟩
        · obtain rfl := Option.some.inj hy
          have hjk_eq : j = k := by omega
          subst hjk_eq
          exact ⟨p, by simp [hbk], hmp⟩
    exact (hbr b' hb').1 k (k + 1) p m (Nat.lt_succ_self k) (by simp [b', hbk]) (by simp [b']) hm

/-- A filesystem over `T` with values in `FsValue D F E` satisfying the tree property. -/
@[ext]
structure Filesystem {N : Type u} (T : NodeStructure N)
    (D : Type v) (F : Type w) (E : Type z) : Type (max u v w z) where
  /-- Assignment of filesystem values to nodes. -/
  toFun : N → FsValue D F E
  /-- Tree property along every root branch. -/
  isTree : T.IsTree toFun

instance instCoeFunFilesystem {N : Type u} {T : NodeStructure N}
    {D : Type v} {F : Type w} {E : Type z} :
    CoeFun (Filesystem T D F E) (fun _ ↦ N → FsValue D F E) :=
  ⟨Filesystem.toFun⟩

@[simp]
theorem Filesystem.coe_mk {N : Type u} {T : NodeStructure N}
    {D : Type v} {F : Type w} {E : Type z}
    (f : N → FsValue D F E) (hf : T.IsTree f) (n : N) :
    (Filesystem.mk f hf : Filesystem T D F E) n = f n :=
  rfl

/-- The all-empty filesystem assigning `FsValue.empty e` to every node. -/
def Filesystem.allEmpty {N : Type u} (T : NodeStructure N) {D : Type v} {F : Type w} {E : Type z}
    (e : E) : Filesystem T D F E where
  toFun _ := .empty e
  isTree := ⟨fun _ _ _ h ↦ absurd rfl h, fun _ _ ↦ ⟨0, fun _ _ ↦ rfl⟩⟩

@[simp]
theorem Filesystem.allEmpty_apply {N : Type u} (T : NodeStructure N)
    {D : Type v} {F : Type w} {E : Type z} (e : E) (n : N) :
    Filesystem.allEmpty T (D := D) (F := F) e n = .empty e := by
  unfold Filesystem.allEmpty; rfl

/-- Lifting `IsTree` from a base filesystem `Φ₀` when non-empty nodes lie in `Φ₀`'s support
plus a `Finset N`. -/
theorem NodeStructure.IsTree.of_eventually_empty_subset {T : NodeStructure N}
    {Φ : N → FsValue D F E} {Φ₀ : Filesystem T D F E}
    (hmono : ∀ ⦃m p : N⦄, T.parent m = some p → (Φ m).tp ≠ .empty → (Φ p).tp = .dir)
    (S : Finset N) (hsub : ∀ x, (Φ x).tp ≠ .empty → (Φ₀ x).tp ≠ .empty ∨ x ∈ S) :
    T.IsTree Φ :=
  NodeStructure.IsTreeTp.of_eventually_empty_subset Φ₀.isTree hmono S hsub

/-- Lifting `IsTree` from a base filesystem `Φ₀` when non-empty nodes lie in `Φ₀`'s support
plus the ancestors of a `Finset N`. -/
theorem NodeStructure.IsTree.of_eventually_empty_le_subset {T : NodeStructure N}
    {Φ : N → FsValue D F E} {Φ₀ : Filesystem T D F E}
    (hmono : ∀ ⦃m p : N⦄, T.parent m = some p → (Φ m).tp ≠ .empty → (Φ p).tp = .dir)
    (S : Finset N) (hsub : ∀ x, (Φ x).tp ≠ .empty → (Φ₀ x).tp ≠ .empty ∨ ∃ a ∈ S, T.le x a) :
    T.IsTree Φ := by
  obtain ⟨A, hA⟩ := exists_finset_ancestors_finset T S
  refine NodeStructure.IsTree.of_eventually_empty_subset (Φ₀ := Φ₀) hmono A fun x hx ↦ ?_
  exact (hsub x hx).imp id (hA x)

/-- Every locally monotone value assignment with `Finset N` non-empty support satisfies `IsTree`. -/
theorem NodeStructure.IsTree.of_finite_support {T : NodeStructure N} {Φ : N → FsValue D F E}
    (hmono : ∀ ⦃m p : N⦄, T.parent m = some p → (Φ m).tp ≠ .empty → (Φ p).tp = .dir)
    (S : Finset N) (hsub : ∀ x, (Φ x).tp ≠ .empty → x ∈ S) :
    T.IsTree Φ :=
  NodeStructure.IsTreeTp.of_finite_support hmono S hsub

/-- Every locally monotone value assignment whose non-empty support is contained in the ancestors
of a `Finset N` satisfies `IsTree`. -/
theorem NodeStructure.IsTree.of_finite_le_support {T : NodeStructure N} {Φ : N → FsValue D F E}
    (hmono : ∀ ⦃m p : N⦄, T.parent m = some p → (Φ m).tp ≠ .empty → (Φ p).tp = .dir)
    (S : Finset N) (hsub : ∀ x, (Φ x).tp ≠ .empty → ∃ a ∈ S, T.le x a) :
    T.IsTree Φ :=
  NodeStructure.IsTreeTp.of_finite_le_support hmono S hsub

/-- Over a finite node set `N`, local parent-child monotonicity suffices for `IsTree`. -/
theorem NodeStructure.IsTree.of_finite [Finite N] {T : NodeStructure N} {Φ : N → FsValue D F E}
    (hmono : ∀ ⦃m p : N⦄, T.parent m = some p → (Φ m).tp ≠ .empty → (Φ p).tp = .dir) :
    T.IsTree Φ := by
  let _ : Fintype N := Fintype.ofFinite N
  exact NodeStructure.IsTree.of_finite_support hmono Finset.univ fun x _ ↦ Finset.mem_univ x

/-- Updating a single node preserves `IsTreeTp` iff non-empty updates keep ancestors directories
and non-directory updates keep descendants empty. -/
theorem NodeStructure.isTreeTp_update_iff {T : NodeStructure N} {τ : N → ValueType}
    (hτ : T.IsTreeTp τ) (n : N) (t : ValueType) [DecidableEq N] :
    T.IsTreeTp (Function.update τ n t) ↔
      (t ≠ .empty → ∀ p, T.parent n = some p → τ p = .dir) ∧
      (t ≠ .dir → ∀ c, T.parent c = some n → τ c = .empty) := by
  constructor
  · intro hu
    refine ⟨fun ht p hp ↦ ?_, fun ht c hc ↦ ?_⟩
    · have hne : p ≠ n := fun hpn ↦ by
        have hlt := T.lt_of_parent hp
        rw [hpn] at hlt
        exact T.lt_irrefl n hlt
      have h1 := hu.1 hp (by simpa [Function.update_self] using ht)
      simpa [Function.update_of_ne hne] using h1
    · have hne : c ≠ n := fun hcn ↦ by
        have hlt := T.lt_of_parent hc
        rw [hcn] at hlt
        exact T.lt_irrefl n hlt
      by_contra hce
      have h1 := hu.1 hc (by simpa [Function.update_of_ne hne] using hce)
      rw [Function.update_self] at h1
      exact ht h1
  · rintro ⟨hup, hdown⟩
    refine ⟨fun m p hmp hm ↦ ?_, fun b hb ↦ ?_⟩
    · by_cases hmn : m = n
      · subst hmn
        have hpn : p ≠ m := fun hpm ↦ by
          have hlt := T.lt_of_parent hmp
          rw [hpm] at hlt
          exact T.lt_irrefl m hlt
        rw [Function.update_self] at hm
        rw [Function.update_of_ne hpn]
        exact hup hm p hmp
      · rw [Function.update_of_ne hmn] at hm
        by_cases hpn : p = n
        · subst hpn
          rw [Function.update_self]
          by_contra htd
          exact hm (hdown htd m hmp)
        · rw [Function.update_of_ne hpn]
          exact hτ.1 hmp hm
    · obtain ⟨k, hk⟩ := hτ.2 b hb
      by_cases hkn : b k = some n
      · refine ⟨k + 1, fun x hx ↦ ?_⟩
        have hne : x ≠ n := fun hxn ↦ by
          have hk1 := hb.injective_some hx (hxn ▸ hkn)
          omega
        rw [Function.update_of_ne hne]
        obtain ⟨x₀, hbx₀, hpx⟩ := hb.2 k x hx
        rw [hkn, Option.some.injEq] at hbx₀
        subst hbx₀
        by_contra htx
        have hdir := hτ.1 hpx htx
        rw [hk n hkn] at hdir
        cases hdir
      · refine ⟨k, fun x hx ↦ ?_⟩
        have hne : x ≠ n := fun hxn ↦ hkn (hxn ▸ hx)
        rw [Function.update_of_ne hne]
        exact hk x hx

/-- Updating a single node preserves `IsTree` iff non-empty updates keep ancestors directories
and non-directory updates keep descendants empty. -/
theorem NodeStructure.isTree_update_iff {T : NodeStructure N} (Φ : Filesystem T D F E) (n : N)
    (x : FsValue D F E) [DecidableEq N] :
    T.IsTree (Function.update Φ n x) ↔
      (x.tp ≠ .empty → ∀ p, T.parent n = some p → (Φ p).tp = .dir) ∧
      (x.tp ≠ .dir → ∀ c, T.parent c = some n → (Φ c).tp = .empty) := by
  have hup : (fun m ↦ (Function.update Φ n x m).tp) =
      Function.update (fun m ↦ (Φ m).tp) n x.tp := by
    ext m
    by_cases hm : m = n
    · subst hm; simp [Function.update_self]
    · simp [Function.update_of_ne hm]
  rw [T.isTree_iff_isTreeTp, hup]
  exact T.isTreeTp_update_iff ((T.isTree_iff_isTreeTp Φ).mp Φ.isTree) n x.tp

/-- Pointwise update of a filesystem at a single node when the tree property is preserved. -/
def Filesystem.update {N : Type u} {T : NodeStructure N} {D : Type v} {F : Type w} {E : Type z}
    [DecidableEq N] (Φ : Filesystem T D F E) (n : N) (x : FsValue D F E)
    (hx : T.IsTree (Function.update Φ n x)) : Filesystem T D F E where
  toFun := Function.update Φ n x
  isTree := hx

@[simp]
theorem Filesystem.update_apply {N : Type u} {T : NodeStructure N}
    {D : Type v} {F : Type w} {E : Type z} [DecidableEq N]
    (Φ : Filesystem T D F E) (n : N) (x : FsValue D F E)
    (hx : T.IsTree (Function.update Φ n x)) (m : N) :
    Φ.update n x hx m = if m = n then x else Φ m := by
  simp [Filesystem.update, Function.update_apply]

/-- Updating a filesystem at `n` with a value of the same type always preserves the tree
property. -/
theorem NodeStructure.isTree_update_of_tp_eq {T : NodeStructure N} {Φ : Filesystem T D F E}
    {n : N} {x : FsValue D F E} (hxt : x.tp = (Φ n).tp) [DecidableEq N] :
    T.IsTree (Function.update Φ n x) := by
  have hfn : (fun m ↦ (Function.update Φ n x m).tp) = (fun m ↦ (Φ m).tp) := by
    ext m
    by_cases h : m = n
    · subst h; simp [Function.update_self, hxt]
    · simp [Function.update_of_ne h]
  rw [NodeStructure.isTree_iff_isTreeTp, hfn]
  exact (NodeStructure.isTree_iff_isTreeTp T Φ).mp Φ.isTree

end FilesystemAPI

end

end Papers.arxiv_2110_06313
