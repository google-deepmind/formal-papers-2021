module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Labib Haddad, "A propos des nombres de
   Conway: Lettre \`a un ami", arXiv:2101.11790 (v2), https://arxiv.org/abs/2101.11790. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11790.Prologue
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Ordinal-Indexed Raw Cut Trees for Conway Numbers

This module builds the well-founded raw cut trees `SurrealRaw.{u}` underlying Sections 2 and 3 of
Labib Haddad's *A propos des nombres de Conway : Lettre à un ami* (`arXiv:2101.11790v2`),
together with hereditary cut equivalence `EquivCut`, Dedekind validity `IsValid`, maximal
generation representatives `topRaw`, and recursive negation `negRaw`.

## Main declarations

- `SurrealRaw`: inductive type of well-founded cut trees indexed by generation `gen : Ordinal.{u}`
  and a `Type u`-indexed family of left options of strictly smaller generation.
- `SurrealRaw.EquivCut`, `SurrealRaw.MemLeft`, `SurrealRaw.leRaw`, `SurrealRaw.IsValid`:
  hereditary equivalence, up-to-equivalence membership, raw order, and Dedekind cut validity.
- `SurrealRaw.topRaw`: canonical maximal element `(T_α | ∅)` of generation `α`, showing every
  cumulative generation is `Small.{u}`.
- `SurrealRaw.negRaw`: recursive negation `-(A | B) = (-B | -A)` on raw cut trees, preserving
  validity and `EquivCut`, involutive up to `EquivCut`, and order-reversing.
- `SurrealRaw.ValidRaw`, `SurrealRaw.validSetoid`: quotient setoid defining `SurrealNumber.{u}`.

## Source correspondence

- `Conway.tex` lines 351–363: transfinite inductive construction of generations `S_α = C(T_α)` and
  cumulative generations `T_α = ⋃_{β < α} S_β`.
- `Conway.tex` line 397: recursive negation `-x = (-B | -A)`.
- `Conway.tex` line 401: greatest element `(T_α | ∅)` of generation `α`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_11790

universe u

/-! ### Ordinal-Indexed Raw Cut Trees -/

/-- Well-founded raw cut trees indexed by generation `gen : Ordinal.{u}` and a `Type u`-indexed
family of left options. -/
inductive SurrealRaw : Type (u + 1)
  | mk (gen : Ordinal.{u}) (idx : Type u) (left : idx → SurrealRaw) : SurrealRaw

namespace SurrealRaw

/-- The generation ordinal of a raw cut tree. -/
def gen : SurrealRaw.{u} → Ordinal.{u}
  | .mk α _ _ => α

/-- The left set `rawLeft x : Set SurrealRaw.{u}` of a raw cut tree. -/
def rawLeft : SurrealRaw.{u} → Set SurrealRaw.{u}
  | .mk _ _ left => Set.range left

/-- `rawLeft x` is `Small.{u}` because it is indexed by `x.idx : Type u`. -/
instance instSmallRawLeft (x : SurrealRaw.{u}) : Small.{u} (rawLeft x) := by
  cases x with
  | mk _ idx left => exact small_range left

/-- Constructs a raw cut tree of generation `α` from any `Small.{u}` subset `L`. -/
noncomputable def mkOfSet (α : Ordinal.{u}) (L : Set SurrealRaw.{u}) [Small.{u} L] :
    SurrealRaw.{u} :=
  .mk α (Shrink.{u} L) (fun i ↦ ((equivShrink L).symm i).1)

@[simp]
theorem gen_mkOfSet (α : Ordinal.{u}) (L : Set SurrealRaw.{u}) [Small.{u} L] :
    (mkOfSet α L).gen = α := by
  rfl

@[simp]
theorem rawLeft_mkOfSet (α : Ordinal.{u}) (L : Set SurrealRaw.{u}) [Small.{u} L] :
    rawLeft (mkOfSet α L) = L := by
  ext z
  simp only [mkOfSet, rawLeft, Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ((equivShrink L).symm i).2
  · intro hz
    refine ⟨equivShrink L ⟨z, hz⟩, ?_⟩
    exact congrArg Subtype.val ((equivShrink L).symm_apply_apply ⟨z, hz⟩)

/-- Hereditary equivalence of raw cut trees (same generation and mutually matching left sets). -/
def EquivCut : SurrealRaw.{u} → SurrealRaw.{u} → Prop
  | .mk α _ left₁, .mk β _ left₂ =>
    α = β ∧
    (∀ i, ∃ j, EquivCut (left₁ i) (left₂ j)) ∧
    (∀ j, ∃ i, EquivCut (left₁ i) (left₂ j))

theorem equivCut_iff {x y : SurrealRaw.{u}} :
    EquivCut x y ↔
      x.gen = y.gen ∧
      (∀ z ∈ rawLeft x, ∃ w ∈ rawLeft y, EquivCut z w) ∧
      (∀ w ∈ rawLeft y, ∃ z ∈ rawLeft x, EquivCut z w) := by
  cases x with
  | mk α _ left₁ =>
    cases y with
    | mk β _ left₂ =>
      simp only [EquivCut, gen, rawLeft, Set.mem_range]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1,
          fun z ⟨i, hi⟩ ↦ by subst hi; obtain ⟨j, hj⟩ := h2 i; exact ⟨left₂ j, ⟨j, rfl⟩, hj⟩,
          fun w ⟨j, hj⟩ ↦ by subst hj; obtain ⟨i, hi⟩ := h3 j; exact ⟨left₁ i, ⟨i, rfl⟩, hi⟩⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1,
          fun i ↦ by obtain ⟨w, ⟨j, rfl⟩, hj⟩ := h2 (left₁ i) ⟨i, rfl⟩; exact ⟨j, hj⟩,
          fun j ↦ by obtain ⟨z, ⟨i, rfl⟩, hi⟩ := h3 (left₂ j) ⟨j, rfl⟩; exact ⟨i, hi⟩⟩⟩

theorem equivCut_refl (x : SurrealRaw.{u}) : EquivCut x x := by
  induction x with
  | mk α idx left ih =>
    exact ⟨rfl, fun i ↦ ⟨i, ih i⟩, fun j ↦ ⟨j, ih j⟩⟩

theorem equivCut_symm {x y : SurrealRaw.{u}} (h : EquivCut x y) : EquivCut y x := by
  induction x generalizing y with
  | mk α idx₁ left₁ ih =>
    cases y with
    | mk β idx₂ left₂ =>
      rcases h with ⟨hgen, h12, h21⟩
      refine ⟨hgen.symm, fun j ↦ ?_, fun i ↦ ?_⟩
      · obtain ⟨i, hij⟩ := h21 j
        exact ⟨i, ih i hij⟩
      · obtain ⟨j, hij⟩ := h12 i
        exact ⟨j, ih i hij⟩

theorem equivCut_trans {x y z : SurrealRaw.{u}} (hxy : EquivCut x y) (hyz : EquivCut y z) :
    EquivCut x z := by
  induction x generalizing y z with
  | mk α idx₁ left₁ ih =>
    cases y with
    | mk β idx₂ left₂ =>
      cases z with
      | mk γ idx₃ left₃ =>
        rcases hxy with ⟨h12, hL12, hR12⟩
        rcases hyz with ⟨h23, hL23, hR23⟩
        refine ⟨h12.trans h23, fun i ↦ ?_, fun k ↦ ?_⟩
        · obtain ⟨j, hij⟩ := hL12 i
          obtain ⟨k, hjk⟩ := hL23 j
          exact ⟨k, ih i hij hjk⟩
        · obtain ⟨j, hjk⟩ := hR23 k
          obtain ⟨i, hij⟩ := hR12 j
          exact ⟨i, ih i hij hjk⟩

/-- Up-to-equivalence membership in `rawLeft x`. -/
def MemLeft (z x : SurrealRaw.{u}) : Prop :=
  ∃ w ∈ rawLeft x, EquivCut z w

theorem memLeft_of_mem_rawLeft {z x : SurrealRaw.{u}} (hz : z ∈ rawLeft x) : MemLeft z x :=
  ⟨z, hz, equivCut_refl z⟩

theorem memLeft_congr_left {z₁ z₂ x : SurrealRaw.{u}} (hz : EquivCut z₁ z₂) :
    MemLeft z₁ x ↔ MemLeft z₂ x := by
  constructor
  · rintro ⟨w, hw, hzw⟩
    exact ⟨w, hw, equivCut_trans (equivCut_symm hz) hzw⟩
  · rintro ⟨w, hw, hzw⟩
    exact ⟨w, hw, equivCut_trans hz hzw⟩

theorem memLeft_congr_right {z x₁ x₂ : SurrealRaw.{u}} (hx : EquivCut x₁ x₂) :
    MemLeft z x₁ ↔ MemLeft z x₂ := by
  rw [equivCut_iff] at hx
  constructor
  · rintro ⟨w₁, hw₁, hzw₁⟩
    obtain ⟨w₂, hw₂, hw12⟩ := hx.2.1 w₁ hw₁
    exact ⟨w₂, hw₂, equivCut_trans hzw₁ hw12⟩
  · rintro ⟨w₂, hw₂, hzw₂⟩
    obtain ⟨w₁, hw₁, hw12⟩ := hx.2.2 w₂ hw₂
    exact ⟨w₁, hw₁, equivCut_trans hzw₂ (equivCut_symm hw12)⟩

/-- Order relation on `SurrealRaw.{u}` defined by generation comparison and up-to-equivalence
cut membership. -/
def leRaw (x y : SurrealRaw.{u}) : Prop :=
  if x.gen < y.gen then MemLeft x y
  else if y.gen < x.gen then ¬ MemLeft y x
  else ∀ z ∈ rawLeft x, MemLeft z y

theorem leRaw_of_lt {x y : SurrealRaw.{u}} (h : x.gen < y.gen) :
    leRaw x y ↔ MemLeft x y := by
  simp [leRaw, h]

theorem leRaw_of_gt {x y : SurrealRaw.{u}} (h : y.gen < x.gen) :
    leRaw x y ↔ ¬ MemLeft y x := by
  simp [leRaw, h, not_lt_of_gt h]

theorem leRaw_of_eq {x y : SurrealRaw.{u}} (h : x.gen = y.gen) :
    leRaw x y ↔ ∀ z ∈ rawLeft x, MemLeft z y := by
  simp [leRaw, h]

theorem leRaw_congr {x₁ x₂ y₁ y₂ : SurrealRaw.{u}}
    (hx : EquivCut x₁ x₂) (hy : EquivCut y₁ y₂) : leRaw x₁ y₁ ↔ leRaw x₂ y₂ := by
  have hgx := (equivCut_iff.mp hx).1
  have hgy := (equivCut_iff.mp hy).1
  rcases lt_trichotomy x₁.gen y₁.gen with hlt | heq | hgt
  · have hlt' : x₂.gen < y₂.gen := by rw [← hgx, ← hgy]; exact hlt
    rw [leRaw_of_lt hlt, leRaw_of_lt hlt', memLeft_congr_left hx, memLeft_congr_right hy]
  · have heq' : x₂.gen = y₂.gen := by rw [← hgx, ← hgy]; exact heq
    rw [leRaw_of_eq heq, leRaw_of_eq heq']
    constructor
    · intro h z₂ hz₂
      obtain ⟨z₁, hz₁, hz12⟩ := (equivCut_iff.mp hx).2.2 z₂ hz₂
      exact (memLeft_congr_left hz12).mp ((memLeft_congr_right hy).mp (h z₁ hz₁))
    · intro h z₁ hz₁
      obtain ⟨z₂, hz₂, hz12⟩ := (equivCut_iff.mp hx).2.1 z₁ hz₁
      exact (memLeft_congr_left hz12).mpr ((memLeft_congr_right hy).mpr (h z₂ hz₂))
  · have hgt' : y₂.gen < x₂.gen := by rw [← hgx, ← hgy]; exact hgt
    rw [leRaw_of_gt hgt, leRaw_of_gt hgt', memLeft_congr_left hy, memLeft_congr_right hx]

/-- Hereditary validity predicate selecting valid Dedekind cuts at every ordinal generation. -/
noncomputable def IsValid : SurrealRaw.{u} → Prop :=
  WellFounded.fix (InvImage.wf SurrealRaw.gen Ordinal.lt_wf) fun x rec ↦
    (∀ z ∈ rawLeft x, ∃ (hlt : z.gen < x.gen), rec z hlt) ∧
    (∀ z w, (hlt : z.gen < x.gen) → rec z hlt → w ∈ rawLeft x → leRaw z w → MemLeft z x)

theorem isValid_iff {x : SurrealRaw.{u}} :
    IsValid x ↔
      (∀ z ∈ rawLeft x, z.gen < x.gen ∧ IsValid z) ∧
      (∀ z w, z.gen < x.gen → IsValid z → w ∈ rawLeft x → leRaw z w → MemLeft z x) := by
  conv_lhs => dsimp only [IsValid]; rw [WellFounded.fix_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun z hz ↦ ⟨(h1 z hz).1, (h1 z hz).2⟩, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun z hz ↦ ⟨(h1 z hz).1, (h1 z hz).2⟩, h2⟩⟩

theorem gen_lt_of_mem_rawLeft {x z : SurrealRaw.{u}} (hx : IsValid x) (hz : z ∈ rawLeft x) :
    z.gen < x.gen :=
  ((isValid_iff.mp hx).1 z hz).1

theorem isValid_of_mem_rawLeft {x z : SurrealRaw.{u}} (hx : IsValid x) (hz : z ∈ rawLeft x) :
    IsValid z :=
  ((isValid_iff.mp hx).1 z hz).2

theorem isValid_congr {x y : SurrealRaw.{u}} (hxy : EquivCut x y) :
    IsValid x ↔ IsValid y := by
  induction x generalizing y with
  | mk α idx₁ left₁ ih =>
    cases y with
    | mk β idx₂ left₂ =>
      have hgen : α = β := hxy.1
      subst hgen
      rw [isValid_iff, isValid_iff]
      constructor
      · rintro ⟨hv1, hd1⟩
        refine ⟨?_, ?_⟩
        · rintro _ ⟨j, rfl⟩
          obtain ⟨i, hij⟩ := hxy.2.2 j
          have h1i := hv1 _ ⟨i, rfl⟩
          refine ⟨?_, (ih i hij).mp h1i.2⟩
          rw [← (equivCut_iff.mp hij).1]
          exact h1i.1
        · rintro z _ hzx hzv ⟨j, rfl⟩ hle
          obtain ⟨i, hij⟩ := hxy.2.2 j
          have hle' : leRaw z (left₁ i) := (leRaw_congr (equivCut_refl z) hij).mpr hle
          exact (memLeft_congr_right hxy).mp (hd1 z (left₁ i) hzx hzv ⟨i, rfl⟩ hle')
      · rintro ⟨hv2, hd2⟩
        refine ⟨?_, ?_⟩
        · rintro _ ⟨i, rfl⟩
          obtain ⟨j, hij⟩ := hxy.2.1 i
          have h2j := hv2 _ ⟨j, rfl⟩
          refine ⟨?_, (ih i hij).mpr h2j.2⟩
          rw [(equivCut_iff.mp hij).1]
          exact h2j.1
        · rintro z _ hzx hzv ⟨i, rfl⟩ hle
          obtain ⟨j, hij⟩ := hxy.2.1 i
          have hle' : leRaw z (left₂ j) := (leRaw_congr (equivCut_refl z) hij).mp hle
          exact (memLeft_congr_right hxy).mpr (hd2 z (left₂ j) hzx hzv ⟨j, rfl⟩ hle')

/-! ### Total Order Properties on Valid Raw Cut Trees -/

theorem leRaw_refl (x : SurrealRaw.{u}) : leRaw x x := by
  rw [leRaw_of_eq rfl]
  exact fun _ hz ↦ memLeft_of_mem_rawLeft hz

theorem equivCut_of_leRaw_antisymm {x y : SurrealRaw.{u}} (hxy : leRaw x y) (hyx : leRaw y x) :
    EquivCut x y := by
  rcases lt_trichotomy x.gen y.gen with hlt | heq | hgt
  · rw [leRaw_of_lt hlt] at hxy
    rw [leRaw_of_gt hlt] at hyx
    exact False.elim (hyx hxy)
  · rw [leRaw_of_eq heq] at hxy
    rw [leRaw_of_eq heq.symm] at hyx
    rw [equivCut_iff]
    exact ⟨heq, hxy, fun w hw ↦ by
      obtain ⟨z, hz, hwz⟩ := hyx w hw
      exact ⟨z, hz, equivCut_symm hwz⟩⟩
  · rw [leRaw_of_gt hgt] at hxy
    rw [leRaw_of_lt hgt] at hyx
    exact False.elim (hxy hyx)

theorem leRaw_total_aux (α : Ordinal.{u}) :
    ∀ (x y : SurrealRaw.{u}),
      max x.gen y.gen ≤ α → IsValid x → IsValid y → leRaw x y ∨ leRaw y x := by
  refine @WellFounded.induction Ordinal.{u} (· < ·) Ordinal.lt_wf
    (fun α ↦ ∀ (x y : SurrealRaw.{u}),
      max x.gen y.gen ≤ α → IsValid x → IsValid y → leRaw x y ∨ leRaw y x) α ?_
  intro α ih x y hmax hx hy
  rcases lt_trichotomy x.gen y.gen with hlt | heq | hgt
  · rw [leRaw_of_lt hlt, leRaw_of_gt hlt]
    exact Classical.em (MemLeft x y)
  · rw [leRaw_of_eq heq, leRaw_of_eq heq.symm]
    by_cases hsub : ∀ z ∈ rawLeft x, MemLeft z y
    · exact Or.inl hsub
    · right
      push Not at hsub
      obtain ⟨w, hwx, hwy⟩ := hsub
      intro u huy
      have hw_lt : w.gen < α := lt_of_lt_of_le (gen_lt_of_mem_rawLeft hx hwx)
        (le_trans (le_max_left _ _) hmax)
      have hu_lt : u.gen < α := lt_of_lt_of_le (gen_lt_of_mem_rawLeft hy huy)
        (le_trans (le_max_right _ _) hmax)
      have hvw := isValid_of_mem_rawLeft hx hwx
      have hvu := isValid_of_mem_rawLeft hy huy
      rcases ih (max u.gen w.gen) (max_lt hu_lt hw_lt) u w le_rfl hvu hvw with huw | hwu
      · exact (isValid_iff.mp hx).2 u w
          (lt_of_lt_of_eq (gen_lt_of_mem_rawLeft hy huy) heq.symm) hvu hwx huw
      · exact False.elim (hwy ((isValid_iff.mp hy).2 w u
          (lt_of_lt_of_eq (gen_lt_of_mem_rawLeft hx hwx) heq) hvw huy hwu))
  · rw [leRaw_of_gt hgt, leRaw_of_lt hgt]
    exact (Classical.em (MemLeft y x)).symm

theorem leRaw_trans {x y z : SurrealRaw.{u}}
    (hx : IsValid x) (hy : IsValid y) (hz : IsValid z)
    (hxy : leRaw x y) (hyz : leRaw y z) : leRaw x z := by
  rcases lt_trichotomy x.gen y.gen with hxy_lt | hxy_eq | hxy_gt <;>
  rcases lt_trichotomy y.gen z.gen with hyz_lt | hyz_eq | hyz_gt
  · have hyz0 := hyz
    rw [leRaw_of_lt hxy_lt] at hxy; rw [leRaw_of_lt hyz_lt] at hyz
    rw [leRaw_of_lt (lt_trans hxy_lt hyz_lt)]
    rcases hyz with ⟨w, hwz, hyw⟩
    have hxw : leRaw x w :=
      (leRaw_congr (equivCut_refl x) hyw).mp ((leRaw_of_lt hxy_lt).mpr hxy)
    exact (isValid_iff.mp hz).2 x w (lt_trans hxy_lt hyz_lt) hx hwz hxw
  · rw [leRaw_of_lt hxy_lt] at hxy; rw [leRaw_of_eq hyz_eq] at hyz
    rw [leRaw_of_lt (lt_of_lt_of_eq hxy_lt hyz_eq)]
    rcases hxy with ⟨w, hwy, hxw⟩
    exact (memLeft_congr_left hxw).mpr (hyz w hwy)
  · rw [leRaw_of_lt hxy_lt] at hxy; rw [leRaw_of_gt hyz_gt] at hyz
    rcases leRaw_total_aux (max x.gen z.gen) x z le_rfl hx hz with hxz | hzx
    · exact hxz
    · rcases hxy with ⟨w, hwy, hxw⟩
      have hzw : leRaw z w :=
        (leRaw_congr (equivCut_refl z) hxw).mp hzx
      exact False.elim (hyz ((isValid_iff.mp hy).2 z w hyz_gt hz hwy hzw))
  · have hxy0 := hxy
    rw [leRaw_of_eq hxy_eq] at hxy; rw [leRaw_of_lt hyz_lt] at hyz
    rw [leRaw_of_lt (lt_of_eq_of_lt hxy_eq hyz_lt)]
    rcases hyz with ⟨w, hwz, hyw⟩
    have hxw : leRaw x w :=
      (leRaw_congr (equivCut_refl x) hyw).mp hxy0
    exact (isValid_iff.mp hz).2 x w (lt_of_eq_of_lt hxy_eq hyz_lt) hx hwz hxw
  · rw [leRaw_of_eq hxy_eq] at hxy; rw [leRaw_of_eq hyz_eq] at hyz
    rw [leRaw_of_eq (hxy_eq.trans hyz_eq)]
    intro u hux
    rcases hxy u hux with ⟨w, hwy, huw⟩
    exact (memLeft_congr_left huw).mpr (hyz w hwy)
  · rw [leRaw_of_eq hxy_eq] at hxy; rw [leRaw_of_gt hyz_gt] at hyz
    rw [leRaw_of_gt (lt_of_lt_of_eq hyz_gt hxy_eq.symm)]
    rintro ⟨w, hwx, hzw⟩
    rcases hxy w hwx with ⟨u, huy, hwu⟩
    exact hyz ⟨u, huy, equivCut_trans hzw hwu⟩
  · have hyz0 := hyz
    rw [leRaw_of_gt hxy_gt] at hxy; rw [leRaw_of_lt hyz_lt] at hyz
    rcases lt_trichotomy x.gen z.gen with hxz_lt | hxz_eq | hxz_gt
    · rw [leRaw_of_lt hxz_lt]
      rcases leRaw_total_aux (max x.gen y.gen) x y le_rfl hx hy with hxy' | hyx
      · rcases hyz with ⟨w, hwz, hyw⟩
        have hvw := isValid_of_mem_rawLeft hz hwz
        rcases leRaw_total_aux (max x.gen w.gen) x w le_rfl hx hvw with hxw | hwx
        · exact (isValid_iff.mp hz).2 x w hxz_lt hx hwz hxw
        · have hwy : w.gen < x.gen := by
            rw [← (equivCut_iff.mp hyw).1]; exact hxy_gt
          have hmem_wx : MemLeft w x := (leRaw_of_lt hwy).mp hwx
          exact False.elim (hxy ((memLeft_congr_left hyw).mpr hmem_wx))
      · exact False.elim (hxy ((leRaw_of_lt hxy_gt).mp hyx))
    · rw [leRaw_of_eq hxz_eq]
      intro u hux
      have hvu := isValid_of_mem_rawLeft hx hux
      have huy : leRaw u y := by
        rcases leRaw_total_aux (max u.gen y.gen) u y le_rfl hvu hy with huy | hyu
        · exact huy
        · exact False.elim (hxy ((isValid_iff.mp hx).2 y u hxy_gt hy hux hyu))
      rcases hyz with ⟨w, hwz, hyw⟩
      have hvw := isValid_of_mem_rawLeft hz hwz
      rcases leRaw_total_aux (max u.gen w.gen) u w le_rfl hvu hvw with huw | hwu
      · exact (isValid_iff.mp hz).2 u w
          (lt_of_lt_of_eq (gen_lt_of_mem_rawLeft hx hux) hxz_eq) hvu hwz huw
      · have hwx_lt : w.gen < x.gen := by
          rw [← (equivCut_iff.mp hyw).1]; exact hxy_gt
        have hmem_wx : MemLeft w x := (isValid_iff.mp hx).2 w u hwx_lt hvw hux hwu
        exact False.elim (hxy ((memLeft_congr_left hyw).mpr hmem_wx))
    · rw [leRaw_of_gt hxz_gt]
      rintro ⟨w, hwx, hzw⟩
      have hyw : leRaw y w :=
        (leRaw_congr (equivCut_refl y) hzw).mp hyz0
      exact hxy ((isValid_iff.mp hx).2 y w hxy_gt hy hwx hyw)
  · have hyz0 := hyz
    rw [leRaw_of_gt hxy_gt] at hxy; rw [leRaw_of_eq hyz_eq] at hyz
    rw [leRaw_of_gt (lt_of_eq_of_lt hyz_eq.symm hxy_gt)]
    rintro ⟨w, hwx, hzw⟩
    have hyw : leRaw y w :=
      (leRaw_congr (equivCut_refl y) hzw).mp hyz0
    exact hxy ((isValid_iff.mp hx).2 y w hxy_gt hy hwx hyw)
  · have hyz0 := hyz
    rw [leRaw_of_gt hxy_gt] at hxy; rw [leRaw_of_gt hyz_gt] at hyz
    rw [leRaw_of_gt (lt_trans hyz_gt hxy_gt)]
    rintro ⟨w, hwx, hzw⟩
    have hyw : leRaw y w :=
      (leRaw_congr (equivCut_refl y) hzw).mp hyz0
    exact hxy ((isValid_iff.mp hx).2 y w hxy_gt hy hwx hyw)

/-! ### Top Elements of Each Generation and `Small.{u}` Witnesses -/

/-- Helper constructing the raw cut tree of generation `β` from a subset `S` of
`Shrink (rawLeft t)`. -/
noncomputable def mkFromShrink (β : Ordinal.{u}) (t : SurrealRaw.{u})
    (S : Set (Shrink.{u} (rawLeft t))) : SurrealRaw.{u} :=
  mkOfSet β ((fun j : Shrink.{u} (rawLeft t) ↦ ((equivShrink (rawLeft t)).symm j).1) '' S)

@[simp]
theorem gen_mkFromShrink (β : Ordinal.{u}) (t : SurrealRaw.{u})
    (S : Set (Shrink.{u} (rawLeft t))) : (mkFromShrink β t S).gen = β := by
  rfl

@[simp]
theorem rawLeft_mkFromShrink (β : Ordinal.{u}) (t : SurrealRaw.{u})
    (S : Set (Shrink.{u} (rawLeft t))) :
    rawLeft (mkFromShrink β t S) =
      (fun j : Shrink.{u} (rawLeft t) ↦ ((equivShrink (rawLeft t)).symm j).1) '' S :=
  rawLeft_mkOfSet _ _

/-- Auxiliary recursion constructing `topRaw α` together with `.gen = α`. Every valid raw cut
tree of generation `< α` is represented up to `EquivCut` inside `rawLeft (topRaw α)`. -/
noncomputable def topRawAux : ∀ α : Ordinal.{u}, {y : SurrealRaw.{u} // y.gen = α} :=
  WellFounded.fix Ordinal.lt_wf fun α rec ↦
    let F : Shrink.{u} (Set.Iio α) → Set SurrealRaw.{u} := fun i ↦
      let β := ((equivShrink (Set.Iio α)).symm i).1
      let hβ := ((equivShrink (Set.Iio α)).symm i).2
      let tβ := rec β hβ
      Set.range fun S : {S : Set (Shrink.{u} (rawLeft tβ.1)) //
          IsValid (mkFromShrink β tβ.1 S)} ↦
        mkFromShrink β tβ.1 S.1
    have : ∀ i, Small.{u} (F i) := fun _ ↦ small_range _
    let L : Set SurrealRaw.{u} := ⋃ i, F i
    have : Small.{u} L := small_iUnion F
    ⟨mkOfSet α L, gen_mkOfSet α L⟩

/-- Canonical maximal element `(T_α | ∅)` of generation `α`, whose left set `rawLeft (topRaw α)`
is `Small.{u}` and contains `EquivCut`-representatives of all valid elements of generation `< α`. -/
noncomputable def topRaw (α : Ordinal.{u}) : SurrealRaw.{u} :=
  (topRawAux α).1

@[simp]
theorem gen_topRaw (α : Ordinal.{u}) : (topRaw α).gen = α :=
  (topRawAux α).2

theorem rawLeft_topRaw (α : Ordinal.{u}) :
    rawLeft (topRaw α) =
      ⋃ (i : Shrink.{u} (Set.Iio α)),
        let β := ((equivShrink (Set.Iio α)).symm i).1
        Set.range fun S : {S : Set (Shrink.{u} (rawLeft (topRaw β))) //
            IsValid (mkFromShrink β (topRaw β) S)} ↦
          mkFromShrink β (topRaw β) S.1 := by
  have hdef : topRaw α = mkOfSet α
      (⋃ (i : Shrink.{u} (Set.Iio α)),
        let β := ((equivShrink (Set.Iio α)).symm i).1
        Set.range fun S : {S : Set (Shrink.{u} (rawLeft (topRaw β))) //
            IsValid (mkFromShrink β (topRaw β) S)} ↦
          mkFromShrink β (topRaw β) S.1) := by
    dsimp only [topRaw, topRawAux]
    rw [WellFounded.fix_eq]
  rw [hdef, rawLeft_mkOfSet]

theorem topRaw_properties (α : Ordinal.{u}) :
    IsValid (topRaw α) ∧
    (∀ w : SurrealRaw.{u}, IsValid w → w.gen < α → MemLeft w (topRaw α)) := by
  refine @WellFounded.induction Ordinal.{u} (· < ·) Ordinal.lt_wf
    (fun α ↦ IsValid (topRaw α) ∧
      (∀ w : SurrealRaw.{u}, IsValid w → w.gen < α → MemLeft w (topRaw α))) α ?_
  intro α ih
  have ih_mem : ∀ β < α, ∀ w : SurrealRaw.{u}, IsValid w → w.gen < β → MemLeft w (topRaw β) :=
    fun β hβ ↦ (ih β hβ).2
  have hmem_all : ∀ w : SurrealRaw.{u}, IsValid w → w.gen < α → MemLeft w (topRaw α) := by
    intro w hw hlt
    let β := w.gen
    let tβ := topRaw β
    let S : Set (Shrink.{u} (rawLeft tβ)) :=
      {j | MemLeft ((equivShrink (rawLeft tβ)).symm j).1 w}
    let w' : SurrealRaw.{u} := mkFromShrink β tβ S
    have heq : EquivCut w w' := by
      rw [equivCut_iff]
      refine ⟨rfl, ?_, ?_⟩
      · intro u hu
        have hvu := isValid_of_mem_rawLeft hw hu
        obtain ⟨z, hz_top, huz⟩ := ih_mem β hlt u hvu (gen_lt_of_mem_rawLeft hw hu)
        let j := equivShrink (rawLeft tβ) ⟨z, hz_top⟩
        have hj_val : ((equivShrink (rawLeft tβ)).symm j).1 = z :=
          congrArg Subtype.val ((equivShrink (rawLeft tβ)).symm_apply_apply ⟨z, hz_top⟩)
        have hjS : j ∈ S := by
          change MemLeft ((equivShrink (rawLeft tβ)).symm j).1 w
          rw [hj_val]
          exact (memLeft_congr_left huz).mp (memLeft_of_mem_rawLeft hu)
        refine ⟨((equivShrink (rawLeft tβ)).symm j).1, ?_, ?_⟩
        · rw [rawLeft_mkFromShrink]
          exact ⟨j, hjS, rfl⟩
        · rw [hj_val]
          exact huz
      · intro z hz
        rw [rawLeft_mkFromShrink] at hz
        rcases hz with ⟨j, hjS, rfl⟩
        obtain ⟨u, huw, hju⟩ := hjS
        exact ⟨u, huw, equivCut_symm hju⟩
    have hvw' : IsValid w' := (isValid_congr heq).mp hw
    refine ⟨w', ?_, heq⟩
    rw [rawLeft_topRaw, Set.mem_iUnion]
    let i := equivShrink (Set.Iio α) ⟨β, hlt⟩
    have hi : ((equivShrink (Set.Iio α)).symm i).1 = β :=
      congrArg Subtype.val ((equivShrink (Set.Iio α)).symm_apply_apply ⟨β, hlt⟩)
    refine ⟨i, ?_⟩
    dsimp only
    have hpair : ∃ (S₀ : Set (Shrink.{u} (rawLeft (topRaw ((equivShrink (Set.Iio α)).symm i).1))))
        (hv₀ : IsValid (mkFromShrink ((equivShrink (Set.Iio α)).symm i).1
          (topRaw ((equivShrink (Set.Iio α)).symm i).1) S₀)),
        mkFromShrink ((equivShrink (Set.Iio α)).symm i).1
          (topRaw ((equivShrink (Set.Iio α)).symm i).1) S₀ = w' := by
      dsimp only [w', tβ, β] at hvw' ⊢
      rw [hi]
      exact ⟨S, hvw', rfl⟩
    rcases hpair with ⟨S₀, hv₀, heq₀⟩
    exact ⟨⟨S₀, hv₀⟩, heq₀⟩
  refine ⟨?_, hmem_all⟩
  rw [isValid_iff]
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [rawLeft_topRaw, Set.mem_iUnion] at hz
    rcases hz with ⟨i, ⟨S, rfl⟩⟩
    refine ⟨?_, S.2⟩
    rw [gen_mkFromShrink, gen_topRaw]
    exact ((equivShrink (Set.Iio α)).symm i).2
  · intro z w hlt hzv _ _
    rw [gen_topRaw] at hlt
    exact hmem_all z hzv hlt

/-! ### Recursive Negation on Raw Cut Trees -/

/-- Auxiliary recursion constructing `negRaw x` together with `.gen = x.gen`. -/
noncomputable def negRawAux : ∀ x : SurrealRaw.{u}, {y : SurrealRaw.{u} // y.gen = x.gen} :=
  WellFounded.fix (InvImage.wf SurrealRaw.gen Ordinal.lt_wf) fun x rec ↦
    let L : Set SurrealRaw.{u} :=
      {z | ∃ w ∈ rawLeft (topRaw x.gen), ∃ (hw : w.gen < x.gen),
        IsValid w ∧ ¬ leRaw w x ∧ (rec w hw).1 = z}
    have hL_small : Small.{u} L := by
      let f : {p : rawLeft (topRaw x.gen) // p.1.gen < x.gen} → SurrealRaw.{u} :=
        fun p ↦ (rec p.1.1 p.2).1
      have : Small.{u} (Set.range f) := small_range f
      have hsub : L ⊆ Set.range f := by
        rintro z ⟨w, hw_top, hw, _, _, rfl⟩
        exact ⟨⟨⟨w, hw_top⟩, hw⟩, rfl⟩
      exact small_subset hsub
    ⟨mkOfSet x.gen L, gen_mkOfSet x.gen L⟩

/-- Recursive negation `negRaw` on `SurrealRaw.{u}`, preserving generation `x.gen`. -/
noncomputable def negRaw (x : SurrealRaw.{u}) : SurrealRaw.{u} :=
  (negRawAux x).1

@[simp]
theorem gen_negRaw (x : SurrealRaw.{u}) : (negRaw x).gen = x.gen :=
  (negRawAux x).2

theorem rawLeft_negRaw (x : SurrealRaw.{u}) :
    rawLeft (negRaw x) =
      {z | ∃ w ∈ rawLeft (topRaw x.gen), ∃ (_ : w.gen < x.gen),
        IsValid w ∧ ¬ leRaw w x ∧ negRaw w = z} := by
  let L : Set SurrealRaw.{u} :=
    {z | ∃ w ∈ rawLeft (topRaw x.gen), ∃ (_ : w.gen < x.gen),
      IsValid w ∧ ¬ leRaw w x ∧ negRaw w = z}
  have hL_small : Small.{u} L := by
    let f : {p : rawLeft (topRaw x.gen) // p.1.gen < x.gen} → SurrealRaw.{u} :=
      fun p ↦ negRaw p.1.1
    have : Small.{u} (Set.range f) := small_range f
    have hsub : L ⊆ Set.range f := by
      rintro z ⟨w, hw_top, hw, _, _, rfl⟩
      exact ⟨⟨⟨w, hw_top⟩, hw⟩, rfl⟩
    exact small_subset hsub
  have hdef : negRaw x = mkOfSet x.gen L := by
    dsimp only [negRaw, negRawAux]
    rw [WellFounded.fix_eq]
    rfl
  rw [hdef, rawLeft_mkOfSet]

theorem negRaw_properties (α : Ordinal.{u}) :
    (∀ x : SurrealRaw.{u}, x.gen ≤ α → IsValid x → IsValid (negRaw x)) ∧
    (∀ x y : SurrealRaw.{u}, x.gen ≤ α → y.gen ≤ α → IsValid x → IsValid y →
      EquivCut x y → EquivCut (negRaw x) (negRaw y)) ∧
    (∀ x : SurrealRaw.{u}, x.gen ≤ α → IsValid x → EquivCut (negRaw (negRaw x)) x) ∧
    (∀ x y : SurrealRaw.{u}, x.gen ≤ α → y.gen ≤ α → IsValid x → IsValid y →
      (leRaw x y ↔ leRaw (negRaw y) (negRaw x))) := by
  refine @WellFounded.induction Ordinal.{u} (· < ·) Ordinal.lt_wf
    (fun α ↦
      (∀ x : SurrealRaw.{u}, x.gen ≤ α → IsValid x → IsValid (negRaw x)) ∧
      (∀ x y : SurrealRaw.{u}, x.gen ≤ α → y.gen ≤ α → IsValid x → IsValid y →
        EquivCut x y → EquivCut (negRaw x) (negRaw y)) ∧
      (∀ x : SurrealRaw.{u}, x.gen ≤ α → IsValid x → EquivCut (negRaw (negRaw x)) x) ∧
      (∀ x y : SurrealRaw.{u}, x.gen ≤ α → y.gen ≤ α → IsValid x → IsValid y →
        (leRaw x y ↔ leRaw (negRaw y) (negRaw x)))) α ?_
  intro α ih
  have ih_valid : ∀ w : SurrealRaw.{u}, w.gen < α → IsValid w → IsValid (negRaw w) :=
    fun w hw hvw ↦ (ih w.gen hw).1 w le_rfl hvw
  have ih_congr : ∀ u v : SurrealRaw.{u}, u.gen < α → v.gen < α →
      IsValid u → IsValid v → EquivCut u v → EquivCut (negRaw u) (negRaw v) :=
    fun u v hu hv hvu hvv huv ↦ (ih (max u.gen v.gen) (max_lt hu hv)).2.1 u v
      (le_max_left _ _) (le_max_right _ _) hvu hvv huv
  have ih_invol : ∀ w : SurrealRaw.{u}, w.gen < α → IsValid w → EquivCut (negRaw (negRaw w)) w :=
    fun w hw hvw ↦ (ih w.gen hw).2.2.1 w le_rfl hvw
  have ih_le : ∀ u v : SurrealRaw.{u}, u.gen < α → v.gen < α →
      IsValid u → IsValid v → (leRaw u v ↔ leRaw (negRaw v) (negRaw u)) :=
    fun u v hu hv hvu hvv ↦ (ih (max u.gen v.gen) (max_lt hu hv)).2.2.2 u v
      (le_max_left _ _) (le_max_right _ _) hvu hvv
  have hmem_neg : ∀ x z : SurrealRaw.{u}, x.gen ≤ α → IsValid x → IsValid z → z.gen < x.gen →
      (MemLeft z (negRaw x) ↔ ∃ w : SurrealRaw.{u}, w.gen < x.gen ∧ IsValid w ∧ ¬ leRaw w x ∧
        EquivCut z (negRaw w)) := by
    intro x z hx hxval hzval hlt
    rw [MemLeft, rawLeft_negRaw]
    constructor
    · rintro ⟨u, ⟨w, _, hw, hvw, hnot, rfl⟩, hzu⟩
      exact ⟨w, hw, hvw, hnot, hzu⟩
    · rintro ⟨w, hw, hvw, hnot, hzw⟩
      obtain ⟨w', hw'_top, hww'⟩ := (topRaw_properties x.gen).2 w hvw hw
      have hw'_lt : w'.gen < x.gen := (equivCut_iff.mp hww').1 ▸ hw
      have hvw' : IsValid w' := (isValid_congr hww').mp hvw
      have hnot' : ¬ leRaw w' x := fun hle ↦ hnot ((leRaw_congr hww' (equivCut_refl x)).mpr hle)
      refine ⟨negRaw w', ⟨w', hw'_top, hw'_lt, hvw', hnot', rfl⟩, ?_⟩
      exact equivCut_trans hzw (ih_congr w w' (lt_of_lt_of_le hw hx) (lt_of_lt_of_le hw'_lt hx)
        hvw hvw' hww')
  have hvalid : ∀ x : SurrealRaw.{u}, x.gen ≤ α → IsValid x → IsValid (negRaw x) := by
    intro x hx hxval
    rw [isValid_iff]
    refine ⟨?_, ?_⟩
    · intro z hz
      rw [rawLeft_negRaw] at hz
      rcases hz with ⟨w, _, hwx, hvw, _, rfl⟩
      refine ⟨?_, ih_valid w (lt_of_lt_of_le hwx hx) hvw⟩
      rw [gen_negRaw, gen_negRaw]
      exact hwx
    · intro z u hzu hzv hu hle
      rw [gen_negRaw] at hzu
      rw [rawLeft_negRaw] at hu
      rcases hu with ⟨w, _, hwx, hvw, hnot, rfl⟩
      let z' := negRaw z
      have hz'_lt : z'.gen < x.gen := by rw [gen_negRaw]; exact hzu
      have hz'_val : IsValid z' := ih_valid z (lt_of_lt_of_le hzu hx) hzv
      have hzw : leRaw w z' :=
        (ih_le w z' (lt_of_lt_of_le hwx hx) (lt_of_lt_of_le hz'_lt hx) hvw hz'_val).mpr
          ((leRaw_congr (ih_invol z (lt_of_lt_of_le hzu hx) hzv)
            (equivCut_refl (negRaw w))).mpr hle)
      have hnot' : ¬ leRaw z' x := fun hzx ↦ hnot (leRaw_trans hvw hz'_val hxval hzw hzx)
      exact (hmem_neg x z hx hxval hzv hzu).mpr
        ⟨z', hz'_lt, hz'_val, hnot', equivCut_symm (ih_invol z (lt_of_lt_of_le hzu hx) hzv)⟩
  have hcongr : ∀ x y : SurrealRaw.{u}, x.gen ≤ α → y.gen ≤ α → IsValid x → IsValid y →
      EquivCut x y → EquivCut (negRaw x) (negRaw y) := by
    intro x y hx hy hxval hyval hxy
    rw [equivCut_iff]
    have hgen : x.gen = y.gen := (equivCut_iff.mp hxy).1
    refine ⟨by simp [hgen], ?_, ?_⟩
    · intro z hz
      have hvx := hvalid x hx hxval
      have hzv : IsValid z := isValid_of_mem_rawLeft hvx hz
      have hzx : z.gen < x.gen := by rw [← gen_negRaw x]; exact gen_lt_of_mem_rawLeft hvx hz
      obtain ⟨w, hw, hvw, hnot, hzw⟩ :=
        (hmem_neg x z hx hxval hzv hzx).mp (memLeft_of_mem_rawLeft hz)
      have hnoty : ¬ leRaw w y := fun hwy ↦ hnot ((leRaw_congr (equivCut_refl w) hxy).mpr hwy)
      obtain ⟨u, huy, hzu⟩ :=
        (hmem_neg y z hy hyval hzv (hgen ▸ hzx)).mpr ⟨w, hgen ▸ hw, hvw, hnoty, hzw⟩
      exact ⟨u, huy, hzu⟩
    · intro z hz
      have hvy := hvalid y hy hyval
      have hzv : IsValid z := isValid_of_mem_rawLeft hvy hz
      have hzy : z.gen < y.gen := by rw [← gen_negRaw y]; exact gen_lt_of_mem_rawLeft hvy hz
      obtain ⟨w, hw, hvw, hnot, hzw⟩ :=
        (hmem_neg y z hy hyval hzv hzy).mp (memLeft_of_mem_rawLeft hz)
      have hnotx : ¬ leRaw w x := fun hwx ↦ hnot ((leRaw_congr (equivCut_refl w) hxy).mp hwx)
      obtain ⟨u, hux, hzu⟩ :=
        (hmem_neg x z hx hxval hzv (hgen.symm ▸ hzy)).mpr ⟨w, hgen.symm ▸ hw, hvw, hnotx, hzw⟩
      exact ⟨u, hux, equivCut_symm hzu⟩
  have hinvol : ∀ x : SurrealRaw.{u}, x.gen ≤ α → IsValid x → EquivCut (negRaw (negRaw x)) x := by
    intro x hx hxval
    have hnx := hvalid x hx hxval
    have hnnx := hvalid _ (by simpa using hx) hnx
    rw [equivCut_iff]
    refine ⟨by simp, ?_, ?_⟩
    · intro z hz
      have hzv : IsValid z := isValid_of_mem_rawLeft hnnx hz
      have hznx : z.gen < (negRaw x).gen := by
        rw [← gen_negRaw (negRaw x)]; exact gen_lt_of_mem_rawLeft hnnx hz
      obtain ⟨w, hwnx, hvw, hnot, hzw⟩ :=
        (hmem_neg (negRaw x) z (by simpa using hx) hnx hzv hznx).mp (memLeft_of_mem_rawLeft hz)
      rw [gen_negRaw] at hwnx
      rw [leRaw_of_lt (by rw [gen_negRaw]; exact hwnx)] at hnot
      have hmem_nw : MemLeft (negRaw w) x := by
        by_contra hnot_nw
        have hnot_le : ¬ leRaw (negRaw w) x := by
          rw [leRaw_of_lt (by rw [gen_negRaw]; exact hwnx)]
          exact hnot_nw
        exact hnot ((hmem_neg x w hx hxval hvw hwnx).mpr
          ⟨negRaw w, by rw [gen_negRaw]; exact hwnx, ih_valid w (lt_of_lt_of_le hwnx hx) hvw,
            hnot_le, equivCut_symm (ih_invol w (lt_of_lt_of_le hwnx hx) hvw)⟩)
      obtain ⟨u, hux, hzu⟩ := (memLeft_congr_left hzw).mpr hmem_nw
      exact ⟨u, hux, hzu⟩
    · intro z hz
      have hzv : IsValid z := isValid_of_mem_rawLeft hxval hz
      have hzx := gen_lt_of_mem_rawLeft hxval hz
      have hwx : (negRaw z).gen < x.gen := by rw [gen_negRaw]; exact hzx
      have hvw : IsValid (negRaw z) := ih_valid z (lt_of_lt_of_le hzx hx) hzv
      have hnot : ¬ leRaw (negRaw z) (negRaw x) := by
        rw [leRaw_of_lt (by rw [gen_negRaw, gen_negRaw]; exact hzx)]
        intro hmem_nz
        obtain ⟨w, hwx', hvw', hnot_wx, hzw'⟩ :=
          (hmem_neg x (negRaw z) hx hxval hvw hwx).mp hmem_nz
        have hzw_eq : EquivCut z w :=
          equivCut_trans (equivCut_symm (ih_invol z (lt_of_lt_of_le hzx hx) hzv))
            (equivCut_trans (ih_congr _ _ (by rw [gen_negRaw]; exact lt_of_lt_of_le hzx hx)
              (by rw [gen_negRaw]; exact lt_of_lt_of_le hwx' hx) hvw
              (ih_valid w (lt_of_lt_of_le hwx' hx) hvw') hzw')
              (ih_invol w (lt_of_lt_of_le hwx' hx) hvw'))
        exact hnot_wx ((leRaw_of_lt hwx').mpr ⟨z, hz, equivCut_symm hzw_eq⟩)
      obtain ⟨u, hunnx, hzu⟩ :=
        (hmem_neg (negRaw x) z (by simpa using hx) hnx hzv
          (by rw [gen_negRaw]; exact hzx)).mpr
          ⟨negRaw z, by rw [gen_negRaw, gen_negRaw]; exact hzx, hvw, hnot,
            equivCut_symm (ih_invol z (lt_of_lt_of_le hzx hx) hzv)⟩
      exact ⟨u, hunnx, equivCut_symm hzu⟩
  have hle_iff : ∀ x y : SurrealRaw.{u}, x.gen ≤ α → y.gen ≤ α → IsValid x → IsValid y →
      (leRaw x y ↔ leRaw (negRaw y) (negRaw x)) := by
    intro x y hx hy hxval hyval
    have hnx := hvalid x hx hxval
    have hny := hvalid y hy hyval
    rcases lt_trichotomy x.gen y.gen with hlt | heq | hgt
    · rw [leRaw_of_lt hlt, leRaw_of_gt (by simp [hlt])]
      constructor
      · intro hxy hmem
        obtain ⟨w, hwy, hvw, hnot, hxw⟩ :=
          (hmem_neg y (negRaw x) hy hyval hnx (by simp [hlt])).mp hmem
        have hwx : EquivCut w x :=
          equivCut_trans (equivCut_symm (ih_invol w (lt_of_lt_of_le hwy hy) hvw))
            (equivCut_trans (ih_congr _ _ (by rw [gen_negRaw]; exact lt_of_lt_of_le hwy hy)
              (by rw [gen_negRaw]; exact lt_of_lt_of_le hlt hy)
              (ih_valid w (lt_of_lt_of_le hwy hy) hvw) hnx (equivCut_symm hxw))
              (ih_invol x (lt_of_lt_of_le hlt hy) hxval))
        exact hnot ((leRaw_congr (equivCut_symm hwx) (equivCut_refl y)).mp
          ((leRaw_of_lt hlt).mpr hxy))
      · intro hnot
        by_contra hxy
        exact hnot ((hmem_neg y (negRaw x) hy hyval hnx (by simp [hlt])).mpr
          ⟨x, hlt, hxval, fun h ↦ hxy ((leRaw_of_lt hlt).mp h), equivCut_refl (negRaw x)⟩)
    · rw [leRaw_of_eq heq, leRaw_of_eq (by simp [heq])]
      constructor
      · intro hsub z hz
        have hzv : IsValid z := isValid_of_mem_rawLeft hny hz
        have hzy : z.gen < y.gen := by rw [← gen_negRaw y]; exact gen_lt_of_mem_rawLeft hny hz
        obtain ⟨w, hwy, hvw, hnot, hzw⟩ :=
          (hmem_neg y z hy hyval hzv hzy).mp (memLeft_of_mem_rawLeft hz)
        have hnotx : ¬ leRaw w x := by
          intro hwx
          obtain ⟨u, hux, hwu⟩ := (leRaw_of_lt (lt_of_lt_of_eq hwy heq.symm)).mp hwx
          obtain ⟨v, hvy, huv⟩ := hsub u hux
          exact hnot ((leRaw_of_lt hwy).mpr ⟨v, hvy, equivCut_trans hwu huv⟩)
        exact (hmem_neg x z hx hxval hzv (heq ▸ hzy)).mpr ⟨w, heq ▸ hwy, hvw, hnotx, hzw⟩
      · intro hsub z hz
        have hzx : z.gen < x.gen := gen_lt_of_mem_rawLeft hxval hz
        have hzv : IsValid z := isValid_of_mem_rawLeft hxval hz
        by_contra hzy
        have hmem : MemLeft (negRaw z) (negRaw y) :=
          (hmem_neg y (negRaw z) hy hyval (ih_valid z (lt_of_lt_of_le hzx hx) hzv)
            (by simp [heq ▸ hzx])).mpr
            ⟨z, heq ▸ hzx, hzv, fun h ↦ hzy ((leRaw_of_lt (heq ▸ hzx)).mp h),
              equivCut_refl (negRaw z)⟩
        rcases hmem with ⟨u, huy, hzu⟩
        have hu_lt : u.gen < x.gen := by
          rw [heq, ← gen_negRaw y]; exact gen_lt_of_mem_rawLeft hny huy
        obtain ⟨w, hwx, hvw, hnot, huw⟩ :=
          (hmem_neg x u hx hxval (isValid_of_mem_rawLeft hny huy) hu_lt).mp (hsub u huy)
        have hzw : EquivCut w z :=
          equivCut_trans (equivCut_symm (ih_invol w (lt_of_lt_of_le hwx hx) hvw))
            (equivCut_trans (ih_congr _ _ (by rw [gen_negRaw]; exact lt_of_lt_of_le hwx hx)
              (by rw [gen_negRaw]; exact lt_of_lt_of_le hzx hx)
              (ih_valid w (lt_of_lt_of_le hwx hx) hvw)
              (ih_valid z (lt_of_lt_of_le hzx hx) hzv)
              (equivCut_symm (equivCut_trans hzu huw)))
              (ih_invol z (lt_of_lt_of_le hzx hx) hzv))
        exact hnot ((leRaw_congr (equivCut_symm hzw) (equivCut_refl x)).mp
          ((leRaw_of_lt hzx).mpr (memLeft_of_mem_rawLeft hz)))
    · rw [leRaw_of_gt hgt, leRaw_of_lt (by simp [hgt])]
      rw [hmem_neg x (negRaw y) hx hxval hny (by simp [hgt])]
      constructor
      · intro hnot
        exact ⟨y, hgt, hyval, fun hyx ↦ hnot ((leRaw_of_lt hgt).mp hyx), equivCut_refl (negRaw y)⟩
      · rintro ⟨w, hwx, hvw, hnot, hyw⟩ hyx
        have hwy : EquivCut w y :=
          equivCut_trans (equivCut_symm (ih_invol w (lt_of_lt_of_le hwx hx) hvw))
            (equivCut_trans (ih_congr _ _ (by rw [gen_negRaw]; exact lt_of_lt_of_le hwx hx)
              (by rw [gen_negRaw]; exact lt_of_lt_of_le hgt hx)
              (ih_valid w (lt_of_lt_of_le hwx hx) hvw) hny (equivCut_symm hyw))
              (ih_invol y (lt_of_lt_of_le hgt hx) hyval))
        exact hnot ((leRaw_congr (equivCut_symm hwy) (equivCut_refl x)).mp
          ((leRaw_of_lt hgt).mpr hyx))
  exact ⟨hvalid, hcongr, hinvol, hle_iff⟩

/-! ### Quotient Setoid for Conway Numbers -/

/-- Subtype of valid ordinal-indexed cut trees. -/
abbrev ValidRaw : Type (u + 1) := {x : SurrealRaw.{u} // IsValid x}

/-- Equivalence relation `EquivCut` on `ValidRaw.{u}`. -/
def validSetoid : Setoid ValidRaw.{u} where
  r x y := EquivCut x.1 y.1
  iseqv :=
    { refl := fun x ↦ equivCut_refl x.1
      symm := fun h ↦ equivCut_symm h
      trans := fun h₁ h₂ ↦ equivCut_trans h₁ h₂ }

@[simp]
theorem validSetoid_r {x y : ValidRaw.{u}} :
    validSetoid.r x y ↔ EquivCut x.1 y.1 :=
  Iff.rfl

theorem memLeft_iff {z x : SurrealRaw.{u}} :
    MemLeft z x ↔ ∃ w ∈ rawLeft x, EquivCut z w :=
  Iff.rfl

end SurrealRaw

end Papers.arxiv_2101_11790
