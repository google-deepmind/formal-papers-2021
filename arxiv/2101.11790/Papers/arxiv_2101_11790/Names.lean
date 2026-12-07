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

public import Papers.arxiv_2101_11790.CutNumbers
public import PaperLib.SetTheory.Game.Surreal
import Mathlib.SetTheory.Ordinal.Family

/-!
# Names, Synonyms, Mediator Numbers, and Order Isomorphism with Conway Surreals

This module formalizes Section 4 (*Noms et synonymes*) of Labib Haddad's *A propos des nombres de
Conway : Lettre à un ami* (`arXiv:2101.11790v2`) and constructs the canonical order isomorphism
between Haddad's generation-based Conway numbers `SurrealNumber.{u}` and Conway's combinatorial
surreal numbers `SetTheory.Surreal.{u}`.

## Main declarations

- `SurrealNumber.exists_older_between`: between any two numbers `x < y` of the same generation
  `α`, there exists a strictly older number `z` of generation `< α` with `x < z < y`.
- `SurrealNumber.mediator_exists_unique`, `SurrealNumber.mediator`: for any `Small.{u}` sets
  `X < Y`, there exists a unique oldest number (the *mediator*) in the open interval `]X, Y[`.
- `SurrealNumber.Name`, `SurrealNumber.Name.val`, `SurrealNumber.Name.IsNameOf`,
  `SurrealNumber.intimateName`: names `{X | Y}` with `X < Y`, the mediator named by `{X | Y}`,
  and the intimate name `{A | B}` of a number `a = (A | B)`.
- `SurrealNumber.isNameOf_iff_witness`, `SurrealNumber.isNameOf_iff_cofinal_coinitial`,
  `SurrealNumber.isNameOf_of_mutuallyCofinal_mutuallyCoinitial`: witness and cofinality/coinitiality
  characterizations of when `{X | Y}` names `a`.
- `SurrealNumber.Name.Synonymous`, `SurrealNumber.intimateName_synonymous_iff`,
  `SurrealNumber.synonymous_of_mutuallyCofinal_mutuallyCoinitial`, `SurrealNumber.truncateName`,
  `SurrealNumber.reconstruct_cutOf`: synonymy of names, interval truncation, and reconstruction
  of `cutOf a` from any name of `a`.
- `SurrealNumber.toConwaySurreal`: canonical order isomorphism
  `SurrealNumber.{u} ≃o SetTheory.Surreal.{u}` preserving `0`, `1`, negation, and the canonical
  ordinal embedding, and identifying `gen x` with the minimal pre-game birthday.

## Source correspondence

- `Conway.tex` lines 427–434: existence of an older number between two numbers of the same
  generation.
- `Conway.tex` lines 444–455: existence and uniqueness of the mediator number between `X < Y`.
- `Conway.tex` lines 461–478: names `{X | Y}` and the intimate name `{A | B}` of `a = (A | B)`.
- `Conway.tex` lines 488–516: witness and cofinality/coinitiality criteria for naming `a`.
- `Conway.tex` lines 521–544: synonymy, truncation example, and reconstruction of `(A | B)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_11790

universe u

namespace SurrealNumber

/-! ### Older Numbers Between Same-Generation Numbers and Mediator Existence -/

/-- Between any two distinct numbers `x < y` of the same generation, there exists an older number
`z` (`gen z < gen x`) strictly between `x` and `y` (`Conway.tex` lines 427–434). -/
theorem exists_older_between {x y : SurrealNumber.{u}} (hgen : gen x = gen y) (hlt : x < y) :
    ∃ z : SurrealNumber.{u}, gen z < gen x ∧ x < z ∧ z < y := by
  by_contra hnone
  push Not at hnone
  refine ne_of_lt hlt (ext_of_gen_eq hgen fun w hw ↦ ?_)
  refine ⟨fun hwx ↦ le_trans hwx (le_of_lt hlt), fun hwy ↦ ?_⟩
  by_contra hxw
  push Not at hxw
  exact not_lt_of_ge (hnone w hw hxw) (lt_of_le_of_gen_lt (lt_of_lt_of_eq hw hgen) hwy)

private theorem setOpenInterval_nonempty_of_setLtSet {X Y : Set SurrealNumber.{u}}
    [Small.{u} X] [Small.{u} Y] (hXY : SetLtSet X Y) :
    (setOpenInterval X Y).Nonempty := by
  rw [setLtSet_def] at hXY
  let αX : Ordinal.{u} := ⨆ p : Shrink.{u} X, Order.succ (gen ((equivShrink X).symm p).1)
  let αY : Ordinal.{u} := ⨆ q : Shrink.{u} Y, Order.succ (gen ((equivShrink Y).symm q).1)
  let α : Ordinal.{u} := max αX αY
  have hgen_X : ∀ x ∈ X, gen x < α := by
    intro x hx
    let p := equivShrink X ⟨x, hx⟩
    have hp : ((equivShrink X).symm p).1 = x :=
      congrArg Subtype.val ((equivShrink X).symm_apply_apply ⟨x, hx⟩)
    exact lt_of_lt_of_le (Order.lt_succ_iff.mpr (hp ▸ le_rfl))
      (le_trans (Ordinal.le_iSup _ p) (le_max_left αX αY))
  have hgen_Y : ∀ y ∈ Y, gen y < α := by
    intro y hy
    let q := equivShrink Y ⟨y, hy⟩
    have hq : ((equivShrink Y).symm q).1 = y :=
      congrArg Subtype.val ((equivShrink Y).symm_apply_apply ⟨y, hy⟩)
    exact lt_of_lt_of_le (Order.lt_succ_iff.mpr (hq ▸ le_rfl))
      (le_trans (Ordinal.le_iSup _ q) (le_max_right αX αY))
  let A : Set (Total α) := {t | ∃ x ∈ X, t.val ≤ x}
  have hA : IsLowerSet A := by rintro t₁ t₂ hle ⟨x, hx, htx⟩; exact ⟨x, hx, le_trans hle htx⟩
  let z : SurrealNumber.{u} := (ofCut α (Cut.ofIsLowerSet A hA)).val
  have hgz : gen z = α := gen_ofCut α (Cut.ofIsLowerSet A hA)
  refine ⟨z, mem_setOpenInterval_iff.mpr ⟨?_, ?_⟩⟩
  · rw [setLtEl_def]
    intro x hx
    have hgx : gen x < α := hgen_X x hx
    have hxz : x ≤ z := (mem_leftSet_ofCut_iff α (Cut.ofIsLowerSet A hA) ⟨x, hgx⟩).mpr
      (by rw [Cut.left_ofIsLowerSet]; exact ⟨x, hx, le_rfl⟩)
    exact lt_of_le_of_gen_lt (hgz.symm ▸ hgx) hxz
  · rw [elLtSet_def]
    intro y hy
    have hgy : gen y < α := hgen_Y y hy
    by_contra hzy
    have hyA : (⟨y, hgy⟩ : Total α) ∈ (Cut.ofIsLowerSet A hA).left :=
      (mem_leftSet_ofCut_iff α (Cut.ofIsLowerSet A hA) ⟨y, hgy⟩).mp (le_of_not_gt hzy)
    rw [Cut.left_ofIsLowerSet] at hyA
    obtain ⟨x, hx, hyx⟩ := hyA
    exact not_lt_of_ge hyx (hXY x hx y hy)

/-- **Mediator Theorem**: for any `Small.{u}` sets `X < Y`, there exists a unique number `z` in
the open interval `]X, Y[` having the oldest (minimal) generation (`Conway.tex` lines 444–455). -/
theorem mediator_exists_unique {X Y : Set SurrealNumber.{u}} [Small.{u} X] [Small.{u} Y]
    (hXY : SetLtSet X Y) :
    ∃! z : SurrealNumber.{u},
      z ∈ setOpenInterval X Y ∧ ∀ w ∈ setOpenInterval X Y, gen z ≤ gen w := by
  let G : Set (Ordinal.{u}) := gen '' setOpenInterval X Y
  obtain ⟨z₀, hz₀⟩ := setOpenInterval_nonempty_of_setLtSet hXY
  obtain ⟨z, hz_int, hz_sInf⟩ := csInf_mem (⟨gen z₀, z₀, hz₀, rfl⟩ : G.Nonempty)
  have hz_min : ∀ w ∈ setOpenInterval X Y, gen z ≤ gen w := fun w hw ↦
    hz_sInf ▸ csInf_le (OrderBot.bddBelow G) ⟨w, hw, rfl⟩
  refine ⟨z, ⟨hz_int, hz_min⟩, ?_⟩
  rintro z' ⟨hz'_int, hz'_min⟩
  have hgen_eq : gen z' = gen z := le_antisymm (hz'_min z hz_int) (hz_min z' hz'_int)
  rw [mem_setOpenInterval_iff, setLtEl_def, elLtSet_def] at hz_int hz'_int
  rcases lt_trichotomy z' z with hlt | rfl | hgt
  · obtain ⟨u, hug, hzu, huz⟩ := exists_older_between hgen_eq hlt
    have hu_int : u ∈ setOpenInterval X Y := by
      rw [mem_setOpenInterval_iff, setLtEl_def, elLtSet_def]
      exact ⟨fun x hx ↦ lt_trans (hz'_int.1 x hx) hzu, fun y hy ↦ lt_trans huz (hz_int.2 y hy)⟩
    exact False.elim (not_lt_of_ge (hz_min u hu_int) (hgen_eq ▸ hug))
  · rfl
  · obtain ⟨u, hug, hzu, huz⟩ := exists_older_between hgen_eq.symm hgt
    have hu_int : u ∈ setOpenInterval X Y := by
      rw [mem_setOpenInterval_iff, setLtEl_def, elLtSet_def]
      exact ⟨fun x hx ↦ lt_trans (hz_int.1 x hx) hzu, fun y hy ↦ lt_trans huz (hz'_int.2 y hy)⟩
    exact False.elim (not_lt_of_ge (hz_min u hu_int) hug)

/-- The mediator number between two `Small.{u}` sets `X < Y` (`Conway.tex` line 444). -/
noncomputable def mediator (X Y : Set SurrealNumber.{u}) [Small.{u} X] [Small.{u} Y]
    (hXY : SetLtSet X Y) : SurrealNumber.{u} :=
  (mediator_exists_unique hXY).choose

/-- The mediator between `X` and `Y` belongs to the open interval `]X, Y[`. -/
theorem mediator_mem_setOpenInterval {X Y : Set SurrealNumber.{u}} [Small.{u} X] [Small.{u} Y]
    (hXY : SetLtSet X Y) : mediator X Y hXY ∈ setOpenInterval X Y :=
  (mediator_exists_unique hXY).choose_spec.1.1

/-- The mediator between `X` and `Y` has minimal generation among all numbers in `]X, Y[`. -/
theorem gen_mediator_le {X Y : Set SurrealNumber.{u}} [Small.{u} X] [Small.{u} Y]
    (hXY : SetLtSet X Y) {w : SurrealNumber.{u}} (hw : w ∈ setOpenInterval X Y) :
    gen (mediator X Y hXY) ≤ gen w :=
  (mediator_exists_unique hXY).choose_spec.1.2 w hw

private theorem eq_mediator_of_mem_of_minimal {X Y : Set SurrealNumber.{u}}
    [Small.{u} X] [Small.{u} Y] (hXY : SetLtSet X Y) {z : SurrealNumber.{u}}
    (hz : z ∈ setOpenInterval X Y) (hmin : ∀ w ∈ setOpenInterval X Y, gen z ≤ gen w) :
    z = mediator X Y hXY :=
  (mediator_exists_unique hXY).choose_spec.2 z ⟨hz, hmin⟩

/-! ### Names, Intimate Names, and Witness / Cofinality Characterizations -/

/-- A name `{X | Y}` is a pair of `Small.{u}` sets of Conway numbers satisfying `X < Y`
(`Conway.tex` line 461). -/
@[ext]
structure Name : Type (u + 1) where
  /-- The left set `X` of the name. -/
  left : Set SurrealNumber.{u}
  /-- The right set `Y` of the name. -/
  right : Set SurrealNumber.{u}
  /-- `Small.{u}` witness for `left`. -/
  small_left : Small.{u} left
  /-- `Small.{u}` witness for `right`. -/
  small_right : Small.{u} right
  /-- Strict ordering `X < Y`. -/
  lt : SetLtSet left right

namespace Name

/-- The unique mediator number named by `n = {X | Y}` (`Conway.tex` line 469). -/
noncomputable def val (n : Name.{u}) : SurrealNumber.{u} :=
  @mediator n.left n.right n.small_left n.small_right n.lt

/-- Definitional unfolding of `Name.val`. -/
theorem val_def (n : Name.{u}) :
    n.val = @mediator n.left n.right n.small_left n.small_right n.lt := by
  rfl

/-- `n.val` lies in the open interval `]n.left, n.right[`. -/
theorem val_mem_setOpenInterval (n : Name.{u}) : n.val ∈ setOpenInterval n.left n.right :=
  @mediator_mem_setOpenInterval n.left n.right n.small_left n.small_right n.lt

/-- `n.val` has minimal generation among all elements of `]n.left, n.right[`. -/
theorem gen_val_le (n : Name.{u}) {w : SurrealNumber.{u}}
    (hw : w ∈ setOpenInterval n.left n.right) : gen n.val ≤ gen w :=
  @gen_mediator_le n.left n.right n.small_left n.small_right n.lt w hw

/-- `n.IsNameOf z` means that `n` is a name of `z`, i.e., `z` is the mediator of `n`
(`Conway.tex` line 469). -/
def IsNameOf (n : Name.{u}) (z : SurrealNumber.{u}) : Prop := n.val = z

/-- Definitional unfolding of `Name.IsNameOf`. -/
theorem isNameOf_def (n : Name.{u}) (z : SurrealNumber.{u}) :
    n.IsNameOf z = (n.val = z) := by
  rfl

@[simp]
theorem isNameOf_iff (n : Name.{u}) (z : SurrealNumber.{u}) :
    n.IsNameOf z ↔ n.val = z :=
  Iff.rfl

end Name

/-- The intimate name `{A | B}` of a Conway number `a = (A | B)` (`Conway.tex` line 478). -/
def intimateName (a : SurrealNumber.{u}) : Name.{u} where
  left := Total.val '' leftSet a
  right := Total.val '' rightSet a
  small_left := small_image Total.val (leftSet a)
  small_right := small_image Total.val (rightSet a)
  lt := by
    rw [setLtSet_def]
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    exact lt_of_le_of_lt (mem_leftSet_iff.mp ht₁) (mem_rightSet_iff.mp ht₂)

@[simp]
theorem intimateName_left (a : SurrealNumber.{u}) :
    (intimateName a).left = Total.val '' leftSet a := by
  rfl

@[simp]
theorem intimateName_right (a : SurrealNumber.{u}) :
    (intimateName a).right = Total.val '' rightSet a := by
  rfl

theorem isNameOf_iff_witness (n : Name.{u}) (z : SurrealNumber.{u}) :
    n.IsNameOf z ↔
      z ∈ setOpenInterval n.left n.right ∧
      (∀ t ∈ (cutOf z).left, ∃ x ∈ n.left, t.val ≤ x) ∧
      (∀ t ∈ (cutOf z).right, ∃ y ∈ n.right, y ≤ t.val) := by
  rw [Name.isNameOf_iff, cutOf_left, cutOf_right]
  constructor
  · rintro rfl
    have hval := mem_setOpenInterval_iff.mp n.val_mem_setOpenInterval
    rw [setLtEl_def, elLtSet_def] at hval
    refine ⟨n.val_mem_setOpenInterval, ?_, ?_⟩
    · intro t ht
      by_contra hnot
      push Not at hnot
      have hw_int : t.val ∈ setOpenInterval n.left n.right := by
        rw [mem_setOpenInterval_iff, setLtEl_def, elLtSet_def]
        exact ⟨hnot, fun y hy ↦ lt_of_le_of_lt (mem_leftSet_iff.mp ht) (hval.2 y hy)⟩
      exact not_lt_of_ge (n.gen_val_le hw_int) t.gen_lt
    · intro t ht
      by_contra hnot
      push Not at hnot
      have hw_int : t.val ∈ setOpenInterval n.left n.right := by
        rw [mem_setOpenInterval_iff, setLtEl_def, elLtSet_def]
        exact ⟨fun x hx ↦ lt_trans (hval.1 x hx) (mem_rightSet_iff.mp ht), hnot⟩
      exact not_lt_of_ge (n.gen_val_le hw_int) t.gen_lt
  · rintro ⟨hz, hL, hR⟩
    refine (@eq_mediator_of_mem_of_minimal n.left n.right n.small_left n.small_right n.lt z hz
      (fun w hw ↦ ?_)).symm
    have hw' := mem_setOpenInterval_iff.mp hw
    rw [setLtEl_def, elLtSet_def] at hw'
    by_contra hlt
    push Not at hlt
    let t : Total (gen z) := ⟨w, hlt⟩
    rcases le_or_gt w z with hwz | hzw
    · obtain ⟨x, hx, hwx⟩ := hL t (mem_leftSet_iff.mpr hwz)
      exact not_lt_of_ge hwx (hw'.1 x hx)
    · obtain ⟨y, hy, hyw⟩ := hR t (mem_rightSet_iff.mpr hzw)
      exact not_lt_of_ge hyw (hw'.2 y hy)

/-- Every Conway number `a` is named by its intimate name `{A | B}` (`Conway.tex` line 478). -/
theorem intimateName_isNameOf (a : SurrealNumber.{u}) : (intimateName a).IsNameOf a := by
  rw [isNameOf_iff_witness, mem_setOpenInterval_iff, setLtEl_def, elLtSet_def, cutOf_left,
    cutOf_right]
  refine ⟨⟨?_, ?_⟩, fun t ht ↦ ⟨t.val, ⟨t, ht, rfl⟩, le_rfl⟩,
    fun t ht ↦ ⟨t.val, ⟨t, ht, rfl⟩, le_rfl⟩⟩
  · rintro _ ⟨t, ht, rfl⟩; exact lt_of_le_of_gen_lt t.gen_lt (mem_leftSet_iff.mp ht)
  · rintro _ ⟨t, ht, rfl⟩; exact mem_rightSet_iff.mp ht

/-- Cofinality and coinitiality characterization of when `{X | Y}` names `a = (A | B)`
(`Conway.tex` lines 512–513). -/
theorem isNameOf_iff_cofinal_coinitial (n : Name.{u}) (a : SurrealNumber.{u}) :
    n.IsNameOf a ↔
      a ∈ setOpenInterval n.left n.right ∧
      IsCofinalTo n.left (intimateName a).left ∧
      IsCoinitialTo n.right (intimateName a).right := by
  rw [isNameOf_iff_witness, cutOf_left, cutOf_right, isCofinalTo_iff, isCoinitialTo_iff,
    intimateName_left, intimateName_right]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · constructor
    · rintro h _ ⟨t, ht, rfl⟩
      exact h t ht
    · intro h t ht
      exact h t.val ⟨t, ht, rfl⟩
  · constructor
    · rintro h _ ⟨t, ht, rfl⟩
      exact h t ht
    · intro h t ht
      exact h t.val ⟨t, ht, rfl⟩

/-- Mutual cofinality with `A` and mutual coinitiality with `B` is sufficient for `{X | Y}` to
name `a = (A | B)` (`Conway.tex` lines 514–516). -/
theorem isNameOf_of_mutuallyCofinal_mutuallyCoinitial (n : Name.{u}) (a : SurrealNumber.{u})
    (hL : MutuallyCofinal n.left (intimateName a).left)
    (hR : MutuallyCoinitial n.right (intimateName a).right) : n.IsNameOf a := by
  rw [isNameOf_iff_cofinal_coinitial, mem_setOpenInterval_iff, setLtEl_def, elLtSet_def]
  have hL' := mutuallyCofinal_iff.mp hL
  have hR' := mutuallyCoinitial_iff.mp hR
  have ha' := mem_setOpenInterval_iff.mp
    ((isNameOf_iff_cofinal_coinitial (intimateName a) a).mp (intimateName_isNameOf a)).1
  rw [setLtEl_def, elLtSet_def] at ha'
  refine ⟨⟨?_, ?_⟩, hL'.2, hR'.2⟩
  · intro x hx
    obtain ⟨u, hu, hxu⟩ := (isCofinalTo_iff.mp hL'.1) x hx
    exact lt_of_le_of_lt hxu (ha'.1 u hu)
  · intro y hy
    obtain ⟨v, hv, hvy⟩ := (isCoinitialTo_iff.mp hR'.1) y hy
    exact lt_of_lt_of_le (ha'.2 v hv) hvy

/-! ### Synonymy, Truncation, and Reconstruction -/

namespace Name

/-- Two names are *synonymous* when they designate the same Conway number
(`Conway.tex` lines 521–522). -/
def Synonymous (n₁ n₂ : Name.{u}) : Prop := n₁.val = n₂.val

/-- Definitional unfolding of `Name.Synonymous`. -/
theorem synonymous_def (n₁ n₂ : Name.{u}) :
    n₁.Synonymous n₂ = (n₁.val = n₂.val) := by
  rfl

@[simp]
theorem synonymous_iff (n₁ n₂ : Name.{u}) :
    n₁.Synonymous n₂ ↔ n₁.val = n₂.val :=
  Iff.rfl

/-- Synonymy is an equivalence relation on names (`Conway.tex` line 523). -/
theorem synonymous_equivalence :
    Equivalence (Name.Synonymous : Name.{u} → Name.{u} → Prop) where
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

end Name

/-- Two intimate names are synonymous if and only if the underlying Conway numbers are equal
(`Conway.tex` line 523). -/
theorem intimateName_synonymous_iff (a b : SurrealNumber.{u}) :
    (intimateName a).Synonymous (intimateName b) ↔ a = b := by
  rw [Name.synonymous_iff, (Name.isNameOf_iff (intimateName a) a).mp (intimateName_isNameOf a),
    (Name.isNameOf_iff (intimateName b) b).mp (intimateName_isNameOf b)]

/-- Mutually cofinal left parts and mutually coinitial right parts yield synonymous names
(`Conway.tex` lines 529–534). -/
theorem synonymous_of_mutuallyCofinal_mutuallyCoinitial {n₁ n₂ : Name.{u}}
    (hL : MutuallyCofinal n₁.left n₂.left)
    (hR : MutuallyCoinitial n₁.right n₂.right) :
    n₁.Synonymous n₂ := by
  let a := n₁.val
  have hL' := mutuallyCofinal_iff.mp hL
  have hR' := mutuallyCoinitial_iff.mp hR
  obtain ⟨ha_int, hL₁, hR₁⟩ := (isNameOf_iff_cofinal_coinitial n₁ a).mp rfl
  have ha_int' := mem_setOpenInterval_iff.mp ha_int
  rw [setLtEl_def, elLtSet_def] at ha_int'
  have hn₂ : n₂.IsNameOf a := by
    rw [isNameOf_iff_cofinal_coinitial, mem_setOpenInterval_iff, setLtEl_def, elLtSet_def]
    refine ⟨⟨?_, ?_⟩, IsCofinalTo.trans hL₁ hL'.1, IsCoinitialTo.trans hR₁ hR'.1⟩
    · intro x₂ hx₂
      obtain ⟨x₁, hx₁, hx₂₁⟩ := (isCofinalTo_iff.mp hL'.2) x₂ hx₂
      exact lt_of_le_of_lt hx₂₁ (ha_int'.1 x₁ hx₁)
    · intro y₂ hy₂
      obtain ⟨y₁, hy₁, hy₁₂⟩ := (isCoinitialTo_iff.mp hR'.2) y₂ hy₂
      exact lt_of_lt_of_le (ha_int'.2 y₁ hy₁) hy₁₂
  exact ((Name.isNameOf_iff n₂ a).mp hn₂).symm

/-- Truncation of a name `{X | Y}` to `{x ∈ X | u ≤ x}` and `{y ∈ Y | y ≤ v}`
(`Conway.tex` lines 538–540). -/
def truncateName (n : Name.{u}) (u v : SurrealNumber.{u}) : Name.{u} where
  left := {x ∈ n.left | u ≤ x}
  right := {y ∈ n.right | y ≤ v}
  small_left := by have := n.small_left; exact small_subset (fun _ h ↦ h.1)
  small_right := by have := n.small_right; exact small_subset (fun _ h ↦ h.1)
  lt := by
    have hlt := n.lt
    rw [setLtSet_def] at hlt ⊢
    exact fun x hx y hy ↦ hlt x hx.1 y hy.1

/-- Truncating `{X | Y}` at elements `u ∈ X` and `v ∈ Y` yields a synonymous name
(`Conway.tex` lines 538–540). -/
theorem truncateName_synonymous (n : Name.{u}) {u v : SurrealNumber.{u}}
    (hu : u ∈ n.left) (hv : v ∈ n.right) :
    (truncateName n u v).Synonymous n := by
  refine synonymous_of_mutuallyCofinal_mutuallyCoinitial (mutuallyCofinal_iff.mpr ⟨?_, ?_⟩)
    (mutuallyCoinitial_iff.mpr ⟨?_, ?_⟩)
  · rw [isCofinalTo_iff]; exact fun x hx ↦ ⟨x, (Set.mem_sep_iff.mp hx).1, le_rfl⟩
  · rw [isCofinalTo_iff]
    intro x hx
    rcases le_or_gt u x with hux | hxu
    · exact ⟨x, Set.mem_sep_iff.mpr ⟨hx, hux⟩, le_rfl⟩
    · exact ⟨u, Set.mem_sep_iff.mpr ⟨hu, le_rfl⟩, le_of_lt hxu⟩
  · rw [isCoinitialTo_iff]; exact fun y hy ↦ ⟨y, (Set.mem_sep_iff.mp hy).1, le_rfl⟩
  · rw [isCoinitialTo_iff]
    intro y hy
    rcases le_or_gt y v with hyv | hvy
    · exact ⟨y, Set.mem_sep_iff.mpr ⟨hy, hyv⟩, le_rfl⟩
    · exact ⟨v, Set.mem_sep_iff.mpr ⟨hv, le_rfl⟩, le_of_lt hvy⟩

/-- Reconstruction of the intimate cut `((cutOf a).left, (cutOf a).right)` of `a` from any name
`{X | Y}` of `a` (`Conway.tex` line 544). -/
theorem reconstruct_cutOf {n : Name.{u}} {a : SurrealNumber.{u}} (hn : n.IsNameOf a) :
    (cutOf a).left = {t : Total (gen a) | ∃ x ∈ n.left, t.val ≤ x} ∧
    (cutOf a).right = {t : Total (gen a) | ∃ y ∈ n.right, y ≤ t.val} := by
  obtain ⟨ha, hL, hR⟩ := (isNameOf_iff_witness n a).mp hn
  have ha' := mem_setOpenInterval_iff.mp ha
  rw [setLtEl_def, elLtSet_def] at ha'
  rw [cutOf_left] at hL ⊢
  rw [cutOf_right] at hR ⊢
  refine ⟨Set.Subset.antisymm hL ?_, Set.Subset.antisymm hR ?_⟩
  · rintro t ⟨x, hx, htx⟩
    exact mem_leftSet_iff.mpr (le_of_lt (lt_of_le_of_lt htx (ha'.1 x hx)))
  · rintro t ⟨y, hy, hyt⟩
    exact mem_rightSet_iff.mpr (lt_of_lt_of_le (ha'.2 y hy) hyt)

/-! ### Canonical Order Isomorphism with `SetTheory.Surreal.{u}` -/

private noncomputable def toPGameAux : SurrealNumber.{u} → SetTheory.PGame.{u} :=
  WellFounded.fix (InvImage.wf gen Ordinal.lt_wf) fun x rec ↦
    SetTheory.PGame.mk (Shrink.{u} (leftSet x)) (Shrink.{u} (rightSet x))
      (fun i ↦ let t := ((equivShrink (leftSet x)).symm i).1; rec t.val t.gen_lt)
      (fun j ↦ let t := ((equivShrink (rightSet x)).symm j).1; rec t.val t.gen_lt)

private theorem toPGameAux_def (x : SurrealNumber.{u}) :
    toPGameAux x =
      SetTheory.PGame.mk (Shrink.{u} (leftSet x)) (Shrink.{u} (rightSet x))
        (fun i ↦ toPGameAux ((equivShrink (leftSet x)).symm i).1.val)
        (fun j ↦ toPGameAux ((equivShrink (rightSet x)).symm j).1.val) :=
  WellFounded.fix_eq (InvImage.wf gen Ordinal.lt_wf) _ x

private theorem forall_leftMoves_toPGameAux (x : SurrealNumber.{u})
    (P : SetTheory.PGame.{u} → Prop) :
    (∀ i : (toPGameAux x).LeftMoves, P ((toPGameAux x).moveLeft i)) ↔
      ∀ t ∈ leftSet x, P (toPGameAux t.val) := by
  have hL : (toPGameAux x).LeftMoves = Shrink.{u} (leftSet x) := by
    rw [toPGameAux_def, SetTheory.PGame.leftMoves_mk]
  constructor
  · intro h t ht
    let p : leftSet x := ⟨t, ht⟩
    let i : (toPGameAux x).LeftMoves := (Equiv.cast hL).symm (equivShrink (leftSet x) p)
    have hi : (toPGameAux x).moveLeft i = toPGameAux t.val := by
      rw [SetTheory.PGame.moveLeft_of_eq_mk (toPGameAux_def x) hL i]; simp [i, p]
    exact hi ▸ h i
  · intro h i
    rw [SetTheory.PGame.moveLeft_of_eq_mk (toPGameAux_def x) hL i]
    let p := (equivShrink (leftSet x)).symm (Equiv.cast hL i)
    exact h p.1 p.2

private theorem forall_rightMoves_toPGameAux (x : SurrealNumber.{u})
    (P : SetTheory.PGame.{u} → Prop) :
    (∀ j : (toPGameAux x).RightMoves, P ((toPGameAux x).moveRight j)) ↔
      ∀ t ∈ rightSet x, P (toPGameAux t.val) := by
  have hR : (toPGameAux x).RightMoves = Shrink.{u} (rightSet x) := by
    rw [toPGameAux_def, SetTheory.PGame.rightMoves_mk]
  constructor
  · intro h t ht
    let p : rightSet x := ⟨t, ht⟩
    let j : (toPGameAux x).RightMoves := (Equiv.cast hR).symm (equivShrink (rightSet x) p)
    have hj : (toPGameAux x).moveRight j = toPGameAux t.val := by
      rw [SetTheory.PGame.moveRight_of_eq_mk (toPGameAux_def x) hR j]; simp [j, p]
    exact hj ▸ h j
  · intro h j
    rw [SetTheory.PGame.moveRight_of_eq_mk (toPGameAux_def x) hR j]
    let p := (equivShrink (rightSet x)).symm (Equiv.cast hR j)
    exact h p.1 p.2

private def PairLt (p q : Ordinal.{u} × Ordinal.{u}) : Prop :=
  (p.1 < q.1 ∧ p.2 ≤ q.2) ∨ (p.1 ≤ q.1 ∧ p.2 < q.2)

private theorem pairLt_wf : WellFounded (PairLt : Ordinal.{u} × Ordinal.{u} → _ → Prop) := by
  refine ⟨fun ⟨a, b⟩ ↦ ?_⟩
  revert b
  refine WellFoundedLT.induction (motive := fun a : Ordinal.{u} ↦
    ∀ b : Ordinal.{u}, Acc PairLt (a, b)) a fun a iha b ↦ ?_
  refine WellFoundedLT.induction (motive := fun b : Ordinal.{u} ↦
    Acc PairLt (a, b)) b fun b ihb ↦ Acc.intro (a, b) ?_
  rintro ⟨a', b'⟩ (⟨ha', hb'⟩ | ⟨ha', hb'⟩)
  · exact iha a' ha' b'
  · rcases eq_or_lt_of_le ha' with rfl | ha''
    · exact ihb b' hb'
    · exact iha a' ha'' b'

private def TripleLt (p q : Ordinal.{u} × Ordinal.{u}) : Prop :=
  max p.1 p.2 < max q.1 q.2 ∨ (max p.1 p.2 = max q.1 q.2 ∧ PairLt p q)

private theorem tripleLt_wf : WellFounded (TripleLt : Ordinal.{u} × Ordinal.{u} → _ → Prop) := by
  refine ⟨fun p ↦ ?_⟩
  generalize hm : max p.1 p.2 = m
  revert p
  refine WellFoundedLT.induction (motive := fun m : Ordinal.{u} ↦
    ∀ p : Ordinal.{u} × Ordinal.{u}, max p.1 p.2 = m → Acc TripleLt p) m fun m ihm p hp ↦ ?_
  refine WellFounded.induction pairLt_wf p (C := fun p : Ordinal.{u} × Ordinal.{u} ↦
    max p.1 p.2 = m → Acc TripleLt p) (fun p ihp hp ↦ Acc.intro p ?_) hp
  rintro q (hlt | ⟨heq, hpair⟩)
  · exact ihm (max q.1 q.2) (hp ▸ hlt) q rfl
  · exact ihp q hpair (hp ▸ heq)

private theorem le_iff_forall_leftSet_rightSet {x y : SurrealNumber.{u}} :
    x ≤ y ↔
      (∀ t₁ ∈ leftSet x, t₁.val < y) ∧ (∀ t₂ ∈ rightSet y, x < t₂.val) := by
  constructor
  · intro hxy
    exact ⟨fun t₁ ht₁ ↦ lt_of_lt_of_le (lt_of_le_of_gen_lt t₁.gen_lt (mem_leftSet_iff.mp ht₁)) hxy,
      fun t₂ ht₂ ↦ lt_of_le_of_lt hxy (mem_rightSet_iff.mp ht₂)⟩
  · rintro ⟨hL, hR⟩
    by_contra hyx
    push Not at hyx
    rcases lt_trichotomy (gen x) (gen y) with hlt | heq | hgt
    · exact lt_irrefl x (hR ⟨x, hlt⟩ (mem_rightSet_iff.mpr hyx))
    · obtain ⟨z, hzg, hyz, hzx⟩ := exists_older_between heq.symm hyx
      exact lt_asymm hzx (hR ⟨z, hzg⟩ (mem_rightSet_iff.mpr hyz))
    · exact lt_irrefl y (hL ⟨y, hgt⟩ (mem_leftSet_iff.mpr (le_of_lt hyx)))

private theorem toPGameAux_isNumeric_and_le :
    ∀ p : Ordinal.{u} × Ordinal.{u},
      (∀ x : SurrealNumber.{u}, gen x = p.1 → SetTheory.PGame.IsNumeric (toPGameAux x)) ∧
      (∀ y : SurrealNumber.{u}, gen y = p.2 → SetTheory.PGame.IsNumeric (toPGameAux y)) ∧
      (∀ x y : SurrealNumber.{u}, gen x = p.1 → gen y = p.2 →
        (toPGameAux x ≤ toPGameAux y ↔ x ≤ y) ∧ (toPGameAux y ≤ toPGameAux x ↔ y ≤ x)) := by
  intro p
  refine WellFounded.induction tripleLt_wf p (C := fun p ↦
    (∀ x : SurrealNumber.{u}, gen x = p.1 → SetTheory.PGame.IsNumeric (toPGameAux x)) ∧
    (∀ y : SurrealNumber.{u}, gen y = p.2 → SetTheory.PGame.IsNumeric (toPGameAux y)) ∧
    (∀ x y : SurrealNumber.{u}, gen x = p.1 → gen y = p.2 →
      (toPGameAux x ≤ toPGameAux y ↔ x ≤ y) ∧ (toPGameAux y ≤ toPGameAux x ↔ y ≤ x))) ?_
  rintro ⟨α, β⟩ ih
  have hnum_of_lt : ∀ γ : Ordinal.{u}, γ < max α β →
      ∀ z : SurrealNumber.{u}, gen z = γ → SetTheory.PGame.IsNumeric (toPGameAux z) := fun γ hγ ↦
    (ih (γ, 0) (Or.inl (by simpa [max_eq_left (zero_le (a := γ))] using hγ))).1
  have hle_of_lt : ∀ u v : SurrealNumber.{u}, max (gen u) (gen v) < max α β →
      (toPGameAux u ≤ toPGameAux v ↔ u ≤ v) := fun u v huv ↦
    ((ih (gen u, gen v) (Or.inl huv)).2.2 u v rfl rfl).1
  have hnum_gen : ∀ γ : Ordinal.{u}, γ ≤ max α β →
      ∀ z : SurrealNumber.{u}, gen z = γ → SetTheory.PGame.IsNumeric (toPGameAux z) := by
    intro γ hγ z hz
    rw [SetTheory.PGame.isNumeric_iff,
      forall_leftMoves_toPGameAux z (fun a ↦ ∀ j, a < (toPGameAux z).moveRight j),
      forall_leftMoves_toPGameAux z (fun a ↦ SetTheory.PGame.IsNumeric a),
      forall_rightMoves_toPGameAux z (fun b ↦ SetTheory.PGame.IsNumeric b)]
    refine ⟨fun t₁ ht₁ ↦ ?_,
      fun t₁ _ ↦ hnum_of_lt (gen t₁.val) (lt_of_lt_of_le (hz ▸ t₁.gen_lt) hγ) t₁.val rfl,
      fun t₂ _ ↦ hnum_of_lt (gen t₂.val) (lt_of_lt_of_le (hz ▸ t₂.gen_lt) hγ) t₂.val rfl⟩
    rw [forall_rightMoves_toPGameAux z (fun b ↦ toPGameAux t₁.val < b)]
    intro t₂ ht₂
    have hmax₁ : max (gen t₁.val) (gen t₂.val) < max α β :=
      max_lt (lt_of_lt_of_le (hz ▸ t₁.gen_lt) hγ) (lt_of_lt_of_le (hz ▸ t₂.gen_lt) hγ)
    have hmax₂ : max (gen t₂.val) (gen t₁.val) < max α β := by rwa [max_comm]
    have h12 : t₁.val < t₂.val :=
      lt_of_le_of_lt (mem_leftSet_iff.mp ht₁) (mem_rightSet_iff.mp ht₂)
    rw [SetTheory.PGame.lt_iff_le_and_lf, SetTheory.PGame.lf_iff_not_ge,
      hle_of_lt t₁.val t₂.val hmax₁, hle_of_lt t₂.val t₁.val hmax₂]
    exact ⟨le_of_lt h12, not_le_of_gt h12⟩
  have hnum₁ := hnum_gen α (le_max_left α β)
  have hnum₂ := hnum_gen β (le_max_right α β)
  have hstep : ∀ (u v : SurrealNumber.{u}),
      SetTheory.PGame.IsNumeric (toPGameAux u) → SetTheory.PGame.IsNumeric (toPGameAux v) →
      (∀ t₁ : Total (gen u), SetTheory.PGame.IsNumeric (toPGameAux t₁.val)) →
      (∀ t₂ : Total (gen v), SetTheory.PGame.IsNumeric (toPGameAux t₂.val)) →
      (∀ t₁ ∈ leftSet u, (toPGameAux v ≤ toPGameAux t₁.val ↔ v ≤ t₁.val)) →
      (∀ t₂ ∈ rightSet v, (toPGameAux t₂.val ≤ toPGameAux u ↔ t₂.val ≤ u)) →
      (toPGameAux u ≤ toPGameAux v ↔ u ≤ v) := by
    intro u v hnu hnv hnt₁ hnt₂ hL_ih hR_ih
    rw [SetTheory.PGame.IsNumeric.le_iff_forall_lt,
      forall_leftMoves_toPGameAux u (fun a ↦ a < toPGameAux v),
      forall_rightMoves_toPGameAux v (fun b ↦ toPGameAux u < b),
      le_iff_forall_leftSet_rightSet]
    refine and_congr (forall_congr' fun t₁ ↦ imp_congr_right fun ht₁ ↦ ?_)
      (forall_congr' fun t₂ ↦ imp_congr_right fun ht₂ ↦ ?_)
    · have := hnt₁ t₁
      rw [← SetTheory.PGame.IsNumeric.not_le_iff_lt, hL_ih t₁ ht₁, not_le]
    · have := hnt₂ t₂
      rw [← SetTheory.PGame.IsNumeric.not_le_iff_lt, hR_ih t₂ ht₂, not_le]
  have htrL : ∀ {x : SurrealNumber.{u}}, gen x = α → ∀ t₁ : Total (gen x),
      TripleLt (gen t₁.val, β) (α, β) := by
    intro x hx t₁
    have ht₁_lt : gen t₁.val < α := hx ▸ t₁.gen_lt
    rcases lt_or_eq_of_le (max_le (le_trans (le_of_lt ht₁_lt) (le_max_left α β))
      (le_max_right α β)) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, Or.inl ⟨ht₁_lt, le_rfl⟩⟩
  have htrR : ∀ {y : SurrealNumber.{u}}, gen y = β → ∀ t₂ : Total (gen y),
      TripleLt (α, gen t₂.val) (α, β) := by
    intro y hy t₂
    have ht₂_lt : gen t₂.val < β := hy ▸ t₂.gen_lt
    rcases lt_or_eq_of_le (max_le (le_max_left α β)
      (le_trans (le_of_lt ht₂_lt) (le_max_right α β))) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, Or.inr ⟨le_rfl, ht₂_lt⟩⟩
  refine ⟨hnum₁, hnum₂, fun x y hx hy ↦ ⟨?_, ?_⟩⟩
  · exact hstep x y (hnum₁ x hx) (hnum₂ y hy)
      (fun t₁ ↦ hnum_of_lt (gen t₁.val)
        (lt_of_lt_of_le (lt_of_lt_of_eq t₁.gen_lt hx) (le_max_left α β)) t₁.val rfl)
      (fun t₂ ↦ hnum_of_lt (gen t₂.val)
        (lt_of_lt_of_le (lt_of_lt_of_eq t₂.gen_lt hy) (le_max_right α β)) t₂.val rfl)
      (fun t₁ _ ↦ ((ih (gen t₁.val, β) (htrL hx t₁)).2.2 t₁.val y rfl hy).2)
      (fun t₂ _ ↦ ((ih (α, gen t₂.val) (htrR hy t₂)).2.2 x t₂.val hx rfl).2)
  · exact hstep y x (hnum₂ y hy) (hnum₁ x hx)
      (fun t₂ ↦ hnum_of_lt (gen t₂.val)
        (lt_of_lt_of_le (lt_of_lt_of_eq t₂.gen_lt hy) (le_max_right α β)) t₂.val rfl)
      (fun t₁ ↦ hnum_of_lt (gen t₁.val)
        (lt_of_lt_of_le (lt_of_lt_of_eq t₁.gen_lt hx) (le_max_left α β)) t₁.val rfl)
      (fun t₂ _ ↦ ((ih (α, gen t₂.val) (htrR hy t₂)).2.2 x t₂.val hx rfl).1)
      (fun t₁ _ ↦ ((ih (gen t₁.val, β) (htrL hx t₁)).2.2 t₁.val y rfl hy).1)

private instance instIsNumericToPGameAux (x : SurrealNumber.{u}) :
    SetTheory.PGame.IsNumeric (toPGameAux x) :=
  (toPGameAux_isNumeric_and_le (gen x, gen x)).1 x rfl

private theorem toPGameAux_le_iff {x y : SurrealNumber.{u}} :
    toPGameAux x ≤ toPGameAux y ↔ x ≤ y :=
  ((toPGameAux_isNumeric_and_le (gen x, gen y)).2.2 x y rfl rfl).1

private theorem toPGameAux_lt_iff {x y : SurrealNumber.{u}} :
    toPGameAux x < toPGameAux y ↔ x < y := by
  rw [← SetTheory.PGame.IsNumeric.not_le_iff_lt, toPGameAux_le_iff, not_le]

private theorem birthday_toPGameAux (x : SurrealNumber.{u}) :
    (toPGameAux x).birthday = gen x := by
  refine WellFoundedLT.induction (motive := fun α : Ordinal.{u} ↦
    ∀ x : SurrealNumber.{u}, gen x = α → (toPGameAux x).birthday = α) (gen x) ?_ x rfl
  intro α ih x hx
  refine le_antisymm ?_ ?_
  · rw [SetTheory.PGame.birthday_le_iff, forall_leftMoves_toPGameAux x (fun g ↦ g.birthday < α),
      forall_rightMoves_toPGameAux x (fun g ↦ g.birthday < α)]
    exact ⟨fun t _ ↦ (ih (gen t.val) (hx ▸ t.gen_lt) t.val rfl).trans_lt (hx ▸ t.gen_lt),
      fun t _ ↦ (ih (gen t.val) (hx ▸ t.gen_lt) t.val rfl).trans_lt (hx ▸ t.gen_lt)⟩
  · refine le_of_forall_lt fun β hβ ↦ ?_
    let o := ordinalToSurreal β
    have hgo : gen o = β := gen_ordinalToSurreal β
    have hlt_x : gen o < gen x := hx.symm ▸ (hgo.symm ▸ hβ)
    rcases le_or_gt o x with hox | hxo
    · have hL : (toPGameAux x).LeftMoves = Shrink.{u} (leftSet x) := by
        rw [toPGameAux_def, SetTheory.PGame.leftMoves_mk]
      let p : leftSet x := ⟨⟨o, hlt_x⟩, mem_leftSet_iff.mpr hox⟩
      let i : (toPGameAux x).LeftMoves := (Equiv.cast hL).symm (equivShrink (leftSet x) p)
      have hi : (toPGameAux x).moveLeft i = toPGameAux o := by
        rw [SetTheory.PGame.moveLeft_of_eq_mk (toPGameAux_def x) hL i]; simp [i, p]
      have hbi := SetTheory.PGame.birthday_moveLeft_lt (toPGameAux x) i
      rwa [hi, ih β hβ o hgo] at hbi
    · have hR : (toPGameAux x).RightMoves = Shrink.{u} (rightSet x) := by
        rw [toPGameAux_def, SetTheory.PGame.rightMoves_mk]
      let p : rightSet x := ⟨⟨o, hlt_x⟩, mem_rightSet_iff.mpr hxo⟩
      let j : (toPGameAux x).RightMoves := (Equiv.cast hR).symm (equivShrink (rightSet x) p)
      have hj : (toPGameAux x).moveRight j = toPGameAux o := by
        rw [SetTheory.PGame.moveRight_of_eq_mk (toPGameAux_def x) hR j]; simp [j, p]
      have hbj := SetTheory.PGame.birthday_moveRight_lt (toPGameAux x) j
      rwa [hj, ih β hβ o hgo] at hbj

private theorem exists_toPGameAux_equiv_and_gen_le :
    ∀ g : SetTheory.PGame.{u}, SetTheory.PGame.IsNumeric g →
      ∃ x : SurrealNumber.{u}, (toPGameAux x).Equiv g ∧ gen x ≤ g.birthday := by
  intro g
  generalize hβ : g.birthday = β
  revert g
  refine WellFoundedLT.induction (motive := fun β : Ordinal.{u} ↦
    ∀ g : SetTheory.PGame.{u}, g.birthday = β → SetTheory.PGame.IsNumeric g →
      ∃ x : SurrealNumber.{u}, (toPGameAux x).Equiv g ∧ gen x ≤ β) β ?_
  intro β ih g hβ hg
  have hL_ex : ∀ i : g.LeftMoves, ∃ a : SurrealNumber.{u},
      (toPGameAux a).Equiv (g.moveLeft i) ∧ gen a < β := by
    intro i
    have hbi : (g.moveLeft i).birthday < β := hβ ▸ SetTheory.PGame.birthday_moveLeft_lt g i
    obtain ⟨a, ha_eq, ha_gen⟩ := ih _ hbi (g.moveLeft i) rfl (hg.moveLeft g i)
    exact ⟨a, ha_eq, lt_of_le_of_lt ha_gen hbi⟩
  have hR_ex : ∀ j : g.RightMoves, ∃ b : SurrealNumber.{u},
      (toPGameAux b).Equiv (g.moveRight j) ∧ gen b < β := by
    intro j
    have hbj : (g.moveRight j).birthday < β := hβ ▸ SetTheory.PGame.birthday_moveRight_lt g j
    obtain ⟨b, hb_eq, hb_gen⟩ := ih _ hbj (g.moveRight j) rfl (hg.moveRight g j)
    exact ⟨b, hb_eq, lt_of_le_of_lt hb_gen hbj⟩
  choose xL hxL_eq hxL_gen using hL_ex
  choose xR hxR_eq hxR_gen using hR_ex
  let X : Set SurrealNumber.{u} := Set.range xL
  let Y : Set SurrealNumber.{u} := Set.range xR
  have hXY' : ∀ a ∈ X, ∀ b ∈ Y, a < b := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [← toPGameAux_lt_iff]
    exact ((hxL_eq i).lt_congr (hxR_eq j)).mpr (hg.moveLeft_lt_moveRight g i j)
  have hXY : SetLtSet X Y := (setLtSet_def (α := SurrealNumber.{u})).mpr hXY'
  let x : SurrealNumber.{u} := @mediator X Y (small_range xL) (small_range xR) hXY
  have hx_int := mem_setOpenInterval_iff.mp
    (@mediator_mem_setOpenInterval X Y (small_range xL) (small_range xR) hXY)
  rw [setLtEl_def, elLtSet_def] at hx_int
  have hx_gen_le : gen x ≤ β := by
    let A : Set (Total β) := {t | ∃ a ∈ X, t.val ≤ a}
    have hA : IsLowerSet A := by rintro t₁ t₂ hle ⟨a, ha, hta⟩; exact ⟨a, ha, le_trans hle hta⟩
    let z₀ : SurrealNumber.{u} := (ofCut β (Cut.ofIsLowerSet A hA)).val
    have hgz₀ : gen z₀ = β := gen_ofCut β (Cut.ofIsLowerSet A hA)
    have hz₀_int : z₀ ∈ setOpenInterval X Y := by
      rw [mem_setOpenInterval_iff, setLtEl_def, elLtSet_def]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨i, rfl⟩
        have hxz : xL i ≤ z₀ :=
          (mem_leftSet_ofCut_iff β (Cut.ofIsLowerSet A hA) ⟨xL i, hxL_gen i⟩).mpr
            (by rw [Cut.left_ofIsLowerSet]; exact ⟨xL i, ⟨i, rfl⟩, le_rfl⟩)
        exact lt_of_le_of_gen_lt (hgz₀.symm ▸ hxL_gen i) hxz
      · rintro _ ⟨j, rfl⟩
        by_contra hzy
        have hyA : (⟨xR j, hxR_gen j⟩ : Total β) ∈ (Cut.ofIsLowerSet A hA).left :=
          (mem_leftSet_ofCut_iff β (Cut.ofIsLowerSet A hA) ⟨xR j, hxR_gen j⟩).mp (le_of_not_gt hzy)
        rw [Cut.left_ofIsLowerSet] at hyA
        obtain ⟨_, ⟨i, rfl⟩, hji⟩ := hyA
        exact not_lt_of_ge hji (hXY' (xL i) ⟨i, rfl⟩ (xR j) ⟨j, rfl⟩)
    rw [← hgz₀]
    exact @gen_mediator_le X Y (small_range xL) (small_range xR) hXY z₀ hz₀_int
  refine ⟨x, SetTheory.PGame.equiv_iff_le_and_ge.mpr ⟨?_, ?_⟩, hx_gen_le⟩
  · let n : Name.{u} := ⟨X, Y, small_range xL, small_range xR, hXY⟩
    obtain ⟨_, hL_wit, _⟩ := (isNameOf_iff_witness n x).mp rfl
    rw [cutOf_left] at hL_wit
    rw [SetTheory.PGame.IsNumeric.le_iff_forall_lt, forall_leftMoves_toPGameAux x (fun a ↦ a < g)]
    refine ⟨fun t ht ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨_, ⟨i, rfl⟩, hti⟩ := hL_wit t ht
      exact lt_of_le_of_lt (toPGameAux_le_iff.mpr hti)
        (((hxL_eq i).lt_congr (SetTheory.PGame.Equiv.refl g)).mpr (hg.moveLeft_lt g i))
    · exact ((SetTheory.PGame.Equiv.refl _).lt_congr (hxR_eq j)).mp
        (toPGameAux_lt_iff.mpr (hx_int.2 (xR j) ⟨j, rfl⟩))
  · let n : Name.{u} := ⟨X, Y, small_range xL, small_range xR, hXY⟩
    obtain ⟨_, _, hR_wit⟩ := (isNameOf_iff_witness n x).mp rfl
    rw [cutOf_right] at hR_wit
    rw [SetTheory.PGame.IsNumeric.le_iff_forall_lt, forall_rightMoves_toPGameAux x (fun b ↦ g < b)]
    refine ⟨fun i ↦ ?_, fun t ht ↦ ?_⟩
    · exact ((hxL_eq i).lt_congr (SetTheory.PGame.Equiv.refl _)).mp
        (toPGameAux_lt_iff.mpr (hx_int.1 (xL i) ⟨i, rfl⟩))
    · obtain ⟨_, ⟨j, rfl⟩, hjt⟩ := hR_wit t ht
      exact lt_of_lt_of_le (((SetTheory.PGame.Equiv.refl g).lt_congr (hxR_eq j)).mpr
        (hg.lt_moveRight g j)) (toPGameAux_le_iff.mpr hjt)

private theorem exists_toPGameAux_eq (s : SetTheory.Surreal.{u}) :
    ∃ x : SurrealNumber.{u}, SetTheory.Surreal.mk (toPGameAux x) = s := by
  induction s using SetTheory.Surreal.ind with
  | h g =>
    obtain ⟨x, hx, _⟩ := exists_toPGameAux_equiv_and_gen_le g inferInstance
    exact ⟨x, SetTheory.Surreal.mk_eq_mk.mpr hx⟩

/-- Canonical order isomorphism between Haddad's generation-based Conway numbers
`SurrealNumber.{u}` and Conway's combinatorial surreal numbers `SetTheory.Surreal.{u}`. -/
noncomputable def toConwaySurreal : SurrealNumber.{u} ≃o SetTheory.Surreal.{u} where
  toFun x := SetTheory.Surreal.mk (toPGameAux x)
  invFun s := (exists_toPGameAux_eq s).choose
  left_inv x := by
    have h := SetTheory.Surreal.mk_eq_mk.mp
      (exists_toPGameAux_eq (SetTheory.Surreal.mk (toPGameAux x))).choose_spec
    exact le_antisymm (toPGameAux_le_iff.mp h.le) (toPGameAux_le_iff.mp h.ge)
  right_inv s := (exists_toPGameAux_eq s).choose_spec
  map_rel_iff' := SetTheory.Surreal.mk_le_mk.trans toPGameAux_le_iff

private theorem toPGameAux_zero_equiv : (toPGameAux (0 : SurrealNumber.{u})).Equiv 0 := by
  rw [SetTheory.PGame.equiv_iff_le_and_ge]
  refine ⟨?_, ?_⟩
  · rw [SetTheory.PGame.IsNumeric.le_iff_forall_lt,
      forall_leftMoves_toPGameAux 0 (fun a ↦ a < (0 : SetTheory.PGame.{u}))]
    exact ⟨fun t _ ↦ False.elim (not_lt_zero (lt_of_lt_of_eq t.gen_lt gen_zero)), isEmptyElim⟩
  · rw [SetTheory.PGame.IsNumeric.le_iff_forall_lt,
      forall_rightMoves_toPGameAux 0 (fun b ↦ (0 : SetTheory.PGame.{u}) < b)]
    exact ⟨isEmptyElim, fun t _ ↦ False.elim (not_lt_zero (lt_of_lt_of_eq t.gen_lt gen_zero))⟩

@[simp]
theorem toConwaySurreal_zero : toConwaySurreal (0 : SurrealNumber.{u}) = 0 :=
  SetTheory.Surreal.mk_eq_mk.mpr toPGameAux_zero_equiv

@[simp]
theorem toConwaySurreal_one : toConwaySurreal (1 : SurrealNumber.{u}) = 1 := by
  change SetTheory.Surreal.mk (toPGameAux 1) = SetTheory.Surreal.mk 1
  rw [SetTheory.Surreal.mk_eq_mk, SetTheory.PGame.equiv_iff_le_and_ge]
  refine ⟨?_, ?_⟩
  · rw [SetTheory.PGame.IsNumeric.le_iff_forall_lt,
      forall_leftMoves_toPGameAux 1 (fun a ↦ a < (1 : SetTheory.PGame.{u}))]
    refine ⟨fun t _ ↦ ?_, isEmptyElim⟩
    have hlt : gen t.val < 1 := gen_one ▸ t.gen_lt
    rw [Order.lt_one_iff] at hlt
    rw [eq_zero_of_gen_eq_zero hlt]
    exact (toPGameAux_zero_equiv.lt_congr (SetTheory.PGame.Equiv.refl 1)).mpr
      SetTheory.PGame.zero_lt_one
  · rw [SetTheory.PGame.IsNumeric.le_iff_forall_lt,
      forall_rightMoves_toPGameAux 1 (fun b ↦ (1 : SetTheory.PGame.{u}) < b)]
    refine ⟨fun _ ↦ ?_, fun t ht ↦ ?_⟩
    · rw [SetTheory.PGame.one_moveLeft]
      exact (toPGameAux_zero_equiv.lt_congr
        (SetTheory.PGame.Equiv.refl (toPGameAux 1))).mp (toPGameAux_lt_iff.mpr zero_lt_one)
    · have hlt : gen t.val < 1 := gen_one ▸ t.gen_lt
      rw [Order.lt_one_iff] at hlt
      have h1t := mem_rightSet_iff.mp ht
      rw [eq_zero_of_gen_eq_zero hlt] at h1t
      exact False.elim (lt_asymm zero_lt_one h1t)

private theorem toPGameAux_neg_equiv :
    ∀ x : SurrealNumber.{u}, (toPGameAux (-x)).Equiv (-toPGameAux x) := by
  intro x
  generalize hα : gen x = α
  revert x
  refine WellFoundedLT.induction (motive := fun α : Ordinal.{u} ↦
    ∀ x : SurrealNumber.{u}, gen x = α → (toPGameAux (-x)).Equiv (-toPGameAux x)) α ?_
  intro α ih x hx
  rw [SetTheory.PGame.equiv_iff_le_and_ge]
  refine ⟨?_, ?_⟩
  · rw [SetTheory.PGame.IsNumeric.le_iff_forall_lt,
      forall_leftMoves_toPGameAux (-x) (fun a ↦ a < -toPGameAux x),
      SetTheory.PGame.forall_rightMoves_neg]
    simp only [SetTheory.PGame.moveRight_neg]
    rw [forall_leftMoves_toPGameAux x (fun a ↦ toPGameAux (-x) < -a)]
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have ht_gen : gen t.val < gen x := gen_neg x ▸ t.gen_lt
      have hxt : x < -t.val := lt_of_le_of_gen_gt (by rw [gen_neg]; exact ht_gen)
        (le_neg_iff_le_neg.mp (mem_leftSet_iff.mp ht))
      have h2 := SetTheory.PGame.neg_lt_neg_iff.mpr (toPGameAux_lt_iff.mpr hxt)
      have h3 : (-toPGameAux (-t.val)).Equiv (toPGameAux t.val) := by
        simpa only [neg_neg] using (ih (gen t.val) (hx ▸ ht_gen) t.val rfl).neg
      exact (h3.lt_congr (SetTheory.PGame.Equiv.refl _)).mp h2
    · have hxt : -x < -t.val :=
        lt_of_le_of_gen_gt (by rw [gen_neg, gen_neg]; exact t.gen_lt)
          (neg_le_neg_iff.mpr (mem_leftSet_iff.mp ht))
      exact ((SetTheory.PGame.Equiv.refl _).lt_congr
        (ih (gen t.val) (hx ▸ t.gen_lt) t.val rfl)).mp (toPGameAux_lt_iff.mpr hxt)
  · rw [SetTheory.PGame.IsNumeric.le_iff_forall_lt, SetTheory.PGame.forall_leftMoves_neg]
    simp only [SetTheory.PGame.moveLeft_neg]
    rw [forall_rightMoves_toPGameAux x (fun b ↦ -b < toPGameAux (-x)),
      forall_rightMoves_toPGameAux (-x) (fun b ↦ -toPGameAux x < b)]
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have htx : -t.val < -x := neg_lt_neg_iff.mpr (mem_rightSet_iff.mp ht)
      exact ((ih (gen t.val) (hx ▸ t.gen_lt) t.val rfl).lt_congr
        (SetTheory.PGame.Equiv.refl _)).mp (toPGameAux_lt_iff.mpr htx)
    · have ht_gen : gen t.val < gen x := gen_neg x ▸ t.gen_lt
      have htx : -t.val < x := by
        simpa only [neg_neg] using neg_lt_neg_iff.mpr (mem_rightSet_iff.mp ht)
      have h2 := SetTheory.PGame.neg_lt_neg_iff.mpr (toPGameAux_lt_iff.mpr htx)
      have h3 : (-toPGameAux (-t.val)).Equiv (toPGameAux t.val) := by
        simpa only [neg_neg] using (ih (gen t.val) (hx ▸ ht_gen) t.val rfl).neg
      exact ((SetTheory.PGame.Equiv.refl _).lt_congr h3).mp h2

@[simp]
theorem toConwaySurreal_neg (x : SurrealNumber.{u}) :
    toConwaySurreal (-x) = -toConwaySurreal x := by
  change SetTheory.Surreal.mk (toPGameAux (-x)) = -SetTheory.Surreal.mk (toPGameAux x)
  rw [← SetTheory.Surreal.mk_neg, SetTheory.Surreal.mk_eq_mk]
  exact toPGameAux_neg_equiv x

private theorem toPGameAux_ordinalToSurreal_equiv :
    ∀ α : Ordinal.{u}, (toPGameAux (ordinalToSurreal α)).Equiv α.toPGame := by
  intro α
  refine WellFoundedLT.induction (motive := fun α : Ordinal.{u} ↦
    (toPGameAux (ordinalToSurreal α)).Equiv α.toPGame) α fun α ih ↦ ?_
  rw [SetTheory.PGame.equiv_iff_le_and_ge]
  refine ⟨?_, ?_⟩
  · rw [SetTheory.PGame.IsNumeric.le_iff_forall_lt,
      forall_leftMoves_toPGameAux (ordinalToSurreal α) (fun a ↦ a < α.toPGame)]
    refine ⟨fun t _ ↦ ?_, isEmptyElim⟩
    have hlt : gen t.val < α := by simpa [gen_ordinalToSurreal] using t.gen_lt
    have h1 := toPGameAux_le_iff.mpr (le_ordinalToSurreal_of_gen_le (le_rfl : gen t.val ≤ _))
    have h2 := ((ih (gen t.val) hlt).lt_congr (SetTheory.PGame.Equiv.refl _)).mpr
      (Ordinal.toPGame_lt_iff.mpr hlt)
    exact lt_of_le_of_lt h1 h2
  · rw [SetTheory.PGame.IsNumeric.le_iff_forall_lt, Ordinal.forall_leftMoves_toPGame,
      forall_rightMoves_toPGameAux (ordinalToSurreal α) (fun b ↦ α.toPGame < b)]
    refine ⟨fun b ↦ ?_, fun t ht ↦ ?_⟩
    · rw [Ordinal.toPGame_moveLeft]
      exact ((ih b.1 b.2).lt_congr (SetTheory.PGame.Equiv.refl _)).mp
        (toPGameAux_lt_iff.mpr (ordinalToSurreal.lt_iff_lt.mpr b.2))
    · have hlt : gen t.val < α := by simpa [gen_ordinalToSurreal] using t.gen_lt
      exact False.elim (not_lt_of_ge (le_ordinalToSurreal_of_gen_le (le_of_lt hlt))
        (mem_rightSet_iff.mp ht))

@[simp]
theorem toConwaySurreal_ordinalToSurreal (α : Ordinal.{u}) :
    toConwaySurreal (ordinalToSurreal α) = Ordinal.toSurreal α := by
  rw [Ordinal.toSurreal_def]
  change SetTheory.Surreal.mk (toPGameAux (ordinalToSurreal α)) = SetTheory.Surreal.mk α.toPGame
  exact SetTheory.Surreal.mk_eq_mk.mpr (toPGameAux_ordinalToSurreal_equiv α)

/-- Generation `gen x` equals the minimal ordinal birthday among all numeric pre-game
representatives of `toConwaySurreal x`. -/
theorem birthday_toConwaySurreal (x : SurrealNumber.{u}) :
    (∃ (g : SetTheory.PGame.{u}) (_ : SetTheory.PGame.IsNumeric g),
      SetTheory.Surreal.mk g = toConwaySurreal x ∧ g.birthday = gen x) ∧
    ∀ (g : SetTheory.PGame.{u}) [SetTheory.PGame.IsNumeric g],
      SetTheory.Surreal.mk g = toConwaySurreal x → gen x ≤ g.birthday := by
  refine ⟨⟨toPGameAux x, instIsNumericToPGameAux x, rfl, birthday_toPGameAux x⟩, ?_⟩
  intro g hg hmk
  obtain ⟨x', hx'_eq, hx'_gen⟩ := exists_toPGameAux_equiv_and_gen_le g hg
  have hxx' : x' = x := toConwaySurreal.injective
    ((SetTheory.Surreal.mk_eq_mk.mpr hx'_eq).trans hmk)
  rwa [← hxx']

end SurrealNumber

end Papers.arxiv_2101_11790
