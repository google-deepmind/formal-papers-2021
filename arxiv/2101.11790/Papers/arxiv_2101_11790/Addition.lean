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

public import Papers.arxiv_2101_11790.Names
public import Mathlib.Algebra.Order.Hom.Monoid

/-!
# Addition and Linearly Ordered Abelian Group Structure

Formalizes Section 5 (*L'addition*) of Labib Haddad's *A propos des nombres de Conway : Lettre à
un ami* (`arXiv:2101.11790v2`), transporting the ordered abelian group structure along
`toConwaySurreal` and proving Haddad's recursive name-addition, name-invariance, neutral-element,
inverse-name, and generation-2 arithmetic theorems on `SurrealNumber.{u}`.

## Main declarations

- `SurrealNumber.instAdd`, `SurrealNumber.instSub`, `SurrealNumber.instAddCommGroup`,
  `SurrealNumber.instIsOrderedAddMonoid`, `SurrealNumber.toConwaySurrealAddOrderIso`
- `SurrealNumber.setAddEl`, `SurrealNumber.elAddSet`, `SurrealNumber.setAddSet`,
  `SurrealNumber.setNeg`, `SurrealNumber.setSubSet`
- `SurrealNumber.addName`, `SurrealNumber.addName_isNameOf`, `SurrealNumber.addName_zero_left`,
  `SurrealNumber.addName_zero_right`, `SurrealNumber.negName`, `SurrealNumber.addName_neg_cancel`,
  `SurrealNumber.intimateDiffName`, `SurrealNumber.intimateDiffName_isNameOf_zero`
- `SurrealNumber.toConwaySurreal_half`, `SurrealNumber.half_add_half`,
  `SurrealNumber.one_add_one`, `SurrealNumber.half_add_name`

## Source correspondence

- `Conway.tex` lines 557–558, 583, 594–600, 603–606, 610.

## Formalization Notes

None in this module; the general name-addition formula (`Conway.tex` lines 603–604) is proved
here rather than the restricted intimate-name formula on line 579 (see
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2101_11790

universe u

namespace SurrealNumber

/-! ### Addition, Group Structure, and Ordered Group Isomorphism -/

/-- Addition on `SurrealNumber.{u}` transported from `SetTheory.Surreal.{u}` via
`toConwaySurreal`. -/
noncomputable instance instAdd : Add SurrealNumber.{u} where
  add x y := toConwaySurreal.symm (toConwaySurreal x + toConwaySurreal y)

theorem add_def (x y : SurrealNumber.{u}) :
    x + y = toConwaySurreal.symm (toConwaySurreal x + toConwaySurreal y) := by rfl

/-- Subtraction `x - y := x + -y` on `SurrealNumber.{u}`. -/
noncomputable instance instSub : Sub SurrealNumber.{u} where sub x y := x + -y

@[simp] theorem toConwaySurreal_add (x y : SurrealNumber.{u}) :
    toConwaySurreal (x + y) = toConwaySurreal x + toConwaySurreal y :=
  toConwaySurreal.apply_symm_apply _

@[simp] theorem toConwaySurreal_sub (x y : SurrealNumber.{u}) :
    toConwaySurreal (x - y) = toConwaySurreal x - toConwaySurreal y := by
  change toConwaySurreal (x + -y) = toConwaySurreal x - toConwaySurreal y
  rw [toConwaySurreal_add, toConwaySurreal_neg, sub_eq_add_neg]

noncomputable instance instAddCommGroup : AddCommGroup SurrealNumber.{u} where
  add_assoc a b c := toConwaySurreal.injective (by simp [add_assoc])
  zero_add a := toConwaySurreal.injective (by simp)
  add_zero a := toConwaySurreal.injective (by simp)
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel a := toConwaySurreal.injective (by simp)
  add_comm a b := toConwaySurreal.injective (by simp [add_comm])
  sub_eq_add_neg _ _ := rfl

noncomputable instance instIsOrderedAddMonoid : IsOrderedAddMonoid SurrealNumber.{u} where
  add_le_add_left a b hab c := by
    rw [← toConwaySurreal.le_iff_le, toConwaySurreal_add, toConwaySurreal_add]
    exact _root_.add_le_add_left (toConwaySurreal.le_iff_le.mpr hab) (toConwaySurreal c)

/-- Canonical ordered additive group isomorphism `SurrealNumber.{u} ≃+o SetTheory.Surreal.{u}`
(`Conway.tex` lines 605–606). -/
noncomputable def toConwaySurrealAddOrderIso : SurrealNumber.{u} ≃+o SetTheory.Surreal.{u} where
  toEquiv := toConwaySurreal.toEquiv; map_add' := toConwaySurreal_add
  map_le_map_iff' := toConwaySurreal.map_rel_iff'

@[simp] theorem toConwaySurrealAddOrderIso_apply (x : SurrealNumber.{u}) :
    toConwaySurrealAddOrderIso x = toConwaySurreal x := by rfl
@[simp] theorem toConwaySurrealAddOrderIso_symm_apply (s : SetTheory.Surreal.{u}) :
    toConwaySurrealAddOrderIso.symm s = toConwaySurreal.symm s := by rfl
theorem coe_toConwaySurrealAddOrderIso :
    ⇑(toConwaySurrealAddOrderIso.{u}) = toConwaySurreal := by rfl

protected theorem zero_add (a : SurrealNumber.{u}) : 0 + a = a := _root_.zero_add a
protected theorem add_zero (a : SurrealNumber.{u}) : a + 0 = a := _root_.add_zero a
protected theorem add_comm (a b : SurrealNumber.{u}) : a + b = b + a := _root_.add_comm a b
protected theorem add_assoc (a b c : SurrealNumber.{u}) : a + b + c = a + (b + c) :=
  _root_.add_assoc a b c
protected theorem neg_add_cancel (a : SurrealNumber.{u}) : -a + a = 0 := _root_.neg_add_cancel a
protected theorem add_neg_cancel (a : SurrealNumber.{u}) : a + -a = 0 := _root_.add_neg_cancel a
protected theorem add_le_add_iff_left (a b c : SurrealNumber.{u}) : c + a ≤ c + b ↔ a ≤ b :=
  _root_.add_le_add_iff_left c
protected theorem add_le_add_iff_right (a b c : SurrealNumber.{u}) : a + c ≤ b + c ↔ a ≤ b :=
  _root_.add_le_add_iff_right c
protected theorem add_le_add {a b x y : SurrealNumber.{u}} (hax : a ≤ x) (hby : b ≤ y) :
    a + b ≤ x + y := _root_.add_le_add hax hby

/-! ### Setwise Operations (`Conway.tex` lines 557–558) -/

/-- Setwise right translate `X + a = {x + a | x ∈ X}` (`Conway.tex` line 558). -/
noncomputable def setAddEl (X : Set SurrealNumber.{u}) (a : SurrealNumber.{u}) :
    Set SurrealNumber.{u} := (· + a) '' X
/-- Setwise left translate `a + Y = {a + y | y ∈ Y}` (`Conway.tex` line 558). -/
noncomputable def elAddSet (a : SurrealNumber.{u}) (Y : Set SurrealNumber.{u}) :
    Set SurrealNumber.{u} := (a + ·) '' Y
/-- Setwise sum `X + Y = {x + y | x ∈ X, y ∈ Y}` (`Conway.tex` line 558). -/
noncomputable def setAddSet (X Y : Set SurrealNumber.{u}) : Set SurrealNumber.{u} :=
  {z | ∃ x ∈ X, ∃ y ∈ Y, x + y = z}
/-- Setwise negation `-X = {-x | x ∈ X}` (`Conway.tex` line 397). -/
noncomputable def setNeg (X : Set SurrealNumber.{u}) : Set SurrealNumber.{u} := Neg.neg '' X
/-- Setwise difference `X - Y = {x - y | x ∈ X, y ∈ Y}` (`Conway.tex` line 600). -/
noncomputable def setSubSet (X Y : Set SurrealNumber.{u}) : Set SurrealNumber.{u} :=
  {z | ∃ x ∈ X, ∃ y ∈ Y, x - y = z}

theorem setAddEl_def (X : Set SurrealNumber.{u}) (a : SurrealNumber.{u}) :
    setAddEl X a = (· + a) '' X := by rfl
theorem elAddSet_def (a : SurrealNumber.{u}) (Y : Set SurrealNumber.{u}) :
    elAddSet a Y = (a + ·) '' Y := by rfl
theorem setAddSet_def (X Y : Set SurrealNumber.{u}) :
    setAddSet X Y = {z | ∃ x ∈ X, ∃ y ∈ Y, x + y = z} := by rfl
theorem setNeg_def (X : Set SurrealNumber.{u}) : setNeg X = Neg.neg '' X := by rfl
theorem setSubSet_def (X Y : Set SurrealNumber.{u}) :
    setSubSet X Y = {z | ∃ x ∈ X, ∃ y ∈ Y, x - y = z} := by rfl

@[simp] theorem mem_setAddEl_iff {X : Set SurrealNumber.{u}} {a z : SurrealNumber.{u}} :
    z ∈ setAddEl X a ↔ ∃ x ∈ X, x + a = z := Set.mem_image _ _ _
@[simp] theorem mem_elAddSet_iff {a : SurrealNumber.{u}} {Y : Set SurrealNumber.{u}}
    {z : SurrealNumber.{u}} : z ∈ elAddSet a Y ↔ ∃ y ∈ Y, a + y = z := Set.mem_image _ _ _
@[simp] theorem mem_setAddSet_iff {X Y : Set SurrealNumber.{u}} {z : SurrealNumber.{u}} :
    z ∈ setAddSet X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x + y = z := Iff.rfl
@[simp] theorem mem_setNeg_iff {X : Set SurrealNumber.{u}} {z : SurrealNumber.{u}} :
    z ∈ setNeg X ↔ ∃ x ∈ X, -x = z := Set.mem_image _ _ _
@[simp] theorem mem_setSubSet_iff {X Y : Set SurrealNumber.{u}} {z : SurrealNumber.{u}} :
    z ∈ setSubSet X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x - y = z := Iff.rfl

theorem add_mem_setAddEl {X : Set SurrealNumber.{u}} {x : SurrealNumber.{u}} (hx : x ∈ X)
    (a : SurrealNumber.{u}) : x + a ∈ setAddEl X a := ⟨x, hx, rfl⟩
theorem add_mem_elAddSet (a : SurrealNumber.{u}) {Y : Set SurrealNumber.{u}}
    {y : SurrealNumber.{u}} (hy : y ∈ Y) : a + y ∈ elAddSet a Y := ⟨y, hy, rfl⟩
theorem add_mem_setAddSet {X Y : Set SurrealNumber.{u}} {x y : SurrealNumber.{u}}
    (hx : x ∈ X) (hy : y ∈ Y) : x + y ∈ setAddSet X Y := ⟨x, hx, y, hy, rfl⟩

instance small_setAddEl (X : Set SurrealNumber.{u}) [Small.{u} X] (a : SurrealNumber.{u}) :
    Small.{u} (setAddEl X a) := small_image (· + a) X
instance small_elAddSet (a : SurrealNumber.{u}) (Y : Set SurrealNumber.{u}) [Small.{u} Y] :
    Small.{u} (elAddSet a Y) := small_image (a + ·) Y
instance small_setAddSet (X Y : Set SurrealNumber.{u}) [Small.{u} X] [Small.{u} Y] :
    Small.{u} (setAddSet X Y) := small_image2 (· + ·) X Y
instance small_setNeg (X : Set SurrealNumber.{u}) [Small.{u} X] :
    Small.{u} (setNeg X) := small_image Neg.neg X
instance small_setSubSet (X Y : Set SurrealNumber.{u}) [Small.{u} X] [Small.{u} Y] :
    Small.{u} (setSubSet X Y) := small_image2 (· - ·) X Y

@[simp] theorem setAddEl_empty (a : SurrealNumber.{u}) : setAddEl ∅ a = ∅ := Set.image_empty _
@[simp] theorem elAddSet_empty (a : SurrealNumber.{u}) : elAddSet a ∅ = ∅ := Set.image_empty _
@[simp] theorem setAddEl_zero (X : Set SurrealNumber.{u}) : setAddEl X 0 = X := by ext z; simp
@[simp] theorem zero_elAddSet (Y : Set SurrealNumber.{u}) : elAddSet 0 Y = Y := by ext z; simp
theorem setAddEl_comm (X : Set SurrealNumber.{u}) (a : SurrealNumber.{u}) :
    setAddEl X a = elAddSet a X := by ext z; simp [add_comm]

/-! ### Conway Sum Name and Name-Invariance Theorem (`Conway.tex` lines 603–604) -/

private theorem isNameOf_of_mem_of_minimal {n : Name.{u}} {z : SurrealNumber.{u}}
    (hz : z ∈ setOpenInterval n.left n.right)
    (hmin : ∀ w ∈ setOpenInterval n.left n.right, gen z ≤ gen w) : n.IsNameOf z := by
  have huniq := @mediator_exists_unique n.left n.right n.small_left n.small_right n.lt
  rw [Name.isNameOf_iff, Name.val_def]
  exact huniq.unique ⟨@mediator_mem_setOpenInterval _ _ n.small_left n.small_right n.lt,
    fun _ hw ↦ @gen_mediator_le _ _ n.small_left n.small_right n.lt _ hw⟩ ⟨hz, hmin⟩

/-- Conway's disjunctive sum name `{X + b, a + Y | U + b, a + V}` formed from names
`n₁ = {X | U}` of `a` and `n₂ = {Y | V}` of `b` (`Conway.tex` lines 603–604). -/
noncomputable def addName (n₁ n₂ : Name.{u}) (a b : SurrealNumber.{u})
    (hn₁ : n₁.IsNameOf a) (hn₂ : n₂.IsNameOf b) : Name.{u} where
  left := setAddEl n₁.left b ∪ elAddSet a n₂.left
  right := setAddEl n₁.right b ∪ elAddSet a n₂.right
  small_left := by have := n₁.small_left; have := n₂.small_left; infer_instance
  small_right := by have := n₁.small_right; have := n₂.small_right; infer_instance
  lt := by
    have h₁ := mem_setOpenInterval_iff.mp ((isNameOf_iff_witness n₁ a).mp hn₁).1
    have h₂ := mem_setOpenInterval_iff.mp ((isNameOf_iff_witness n₂ b).mp hn₂).1
    rw [setLtEl_def, elLtSet_def] at h₁ h₂
    refine SetLtEl.trans_elLtSet (z := a + b) ?_ ?_
    · rw [setLtEl_def]; rintro z (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      exacts [add_lt_add_left (h₁.1 x hx) b, add_lt_add_right (h₂.1 y hy) a]
    · rw [elLtSet_def]; rintro w (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
      exacts [add_lt_add_left (h₁.2 u hu) b, add_lt_add_right (h₂.2 v hv) a]

@[simp] theorem addName_left (n₁ n₂ : Name.{u}) (a b : SurrealNumber.{u})
    (hn₁ : n₁.IsNameOf a) (hn₂ : n₂.IsNameOf b) :
    (addName n₁ n₂ a b hn₁ hn₂).left = setAddEl n₁.left b ∪ elAddSet a n₂.left := by rfl
@[simp] theorem addName_right (n₁ n₂ : Name.{u}) (a b : SurrealNumber.{u})
    (hn₁ : n₁.IsNameOf a) (hn₂ : n₂.IsNameOf b) :
    (addName n₁ n₂ a b hn₁ hn₂).right = setAddEl n₁.right b ∪ elAddSet a n₂.right := by rfl

private noncomputable def repPGame (x : SurrealNumber.{u}) : SetTheory.PGame.{u} :=
  (birthday_toConwaySurreal x).1.choose
private instance instIsNumericRepPGame (x : SurrealNumber.{u}) :
    SetTheory.PGame.IsNumeric (repPGame x) := (birthday_toConwaySurreal x).1.choose_spec.choose
private theorem mk_repPGame (x : SurrealNumber.{u}) :
    SetTheory.Surreal.mk (repPGame x) = toConwaySurreal x :=
  (birthday_toConwaySurreal x).1.choose_spec.choose_spec.1
private theorem birthday_repPGame (x : SurrealNumber.{u}) : (repPGame x).birthday = gen x :=
  (birthday_toConwaySurreal x).1.choose_spec.choose_spec.2
private theorem repPGame_lt_iff {x y : SurrealNumber.{u}} : repPGame x < repPGame y ↔ x < y := by
  rw [← SetTheory.Surreal.mk_lt_mk, mk_repPGame, mk_repPGame, toConwaySurreal.lt_iff_lt]

private noncomputable def nameToPGame (n : Name.{u}) : SetTheory.PGame.{u} :=
  let _ := n.small_left; let _ := n.small_right
  SetTheory.PGame.mk (Shrink.{u} n.left) (Shrink.{u} n.right)
    (fun i ↦ repPGame ((equivShrink n.left).symm i).1)
    (fun j ↦ repPGame ((equivShrink n.right).symm j).1)

private theorem nameToPGame_def (n : Name.{u}) :
    nameToPGame n = @SetTheory.PGame.mk (@Shrink.{u} n.left n.small_left)
      (@Shrink.{u} n.right n.small_right)
      (fun i ↦ repPGame ((@equivShrink n.left n.small_left).symm i).1)
      (fun j ↦ repPGame ((@equivShrink n.right n.small_right).symm j).1) := by rfl

private theorem forall_leftMoves_nameToPGame (n : Name.{u}) (P : SetTheory.PGame.{u} → Prop) :
    (∀ i : (nameToPGame n).LeftMoves, P ((nameToPGame n).moveLeft i)) ↔
      ∀ x ∈ n.left, P (repPGame x) := by
  have _ := n.small_left
  have hL : (nameToPGame n).LeftMoves = Shrink.{u} n.left := by
    rw [nameToPGame_def, SetTheory.PGame.leftMoves_mk]
  refine ⟨fun h x hx ↦ ?_, fun h i ↦ ?_⟩
  · simpa [SetTheory.PGame.moveLeft_of_eq_mk (nameToPGame_def n) hL] using
      h ((Equiv.cast hL).symm (equivShrink n.left ⟨x, hx⟩))
  · rw [SetTheory.PGame.moveLeft_of_eq_mk (nameToPGame_def n) hL i]
    exact h _ ((equivShrink n.left).symm (Equiv.cast hL i)).2

private theorem forall_rightMoves_nameToPGame (n : Name.{u}) (P : SetTheory.PGame.{u} → Prop) :
    (∀ j : (nameToPGame n).RightMoves, P ((nameToPGame n).moveRight j)) ↔
      ∀ y ∈ n.right, P (repPGame y) := by
  have _ := n.small_right
  have hR : (nameToPGame n).RightMoves = Shrink.{u} n.right := by
    rw [nameToPGame_def, SetTheory.PGame.rightMoves_mk]
  refine ⟨fun h y hy ↦ ?_, fun h j ↦ ?_⟩
  · simpa [SetTheory.PGame.moveRight_of_eq_mk (nameToPGame_def n) hR] using
      h ((Equiv.cast hR).symm (equivShrink n.right ⟨y, hy⟩))
  · rw [SetTheory.PGame.moveRight_of_eq_mk (nameToPGame_def n) hR j]
    exact h _ ((equivShrink n.right).symm (Equiv.cast hR j)).2

private instance instIsNumericNameToPGame (n : Name.{u}) :
    SetTheory.PGame.IsNumeric (nameToPGame n) := by
  rw [SetTheory.PGame.isNumeric_iff,
    forall_leftMoves_nameToPGame n (fun a ↦ ∀ j, a < (nameToPGame n).moveRight j),
    forall_leftMoves_nameToPGame n SetTheory.PGame.IsNumeric,
    forall_rightMoves_nameToPGame n SetTheory.PGame.IsNumeric]
  refine ⟨fun x hx ↦ ?_, fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance⟩
  rw [forall_rightMoves_nameToPGame n (fun b ↦ repPGame x < b)]
  exact fun y hy ↦ repPGame_lt_iff.mpr (setLtSet_def.mp n.lt x hx y hy)

private theorem fits_nameToPGame_iff (n : Name.{u}) (w : SetTheory.PGame.{u})
    [SetTheory.PGame.IsNumeric w] :
    w.Fits (nameToPGame n) ↔
      toConwaySurreal.symm (SetTheory.Surreal.mk w) ∈ setOpenInterval n.left n.right := by
  rw [SetTheory.PGame.fits_iff, forall_leftMoves_nameToPGame n (fun a ↦ a < w),
    forall_rightMoves_nameToPGame n (fun b ↦ w < b), mem_setOpenInterval_iff, setLtEl_def,
    elLtSet_def]
  refine and_congr (forall₂_congr fun x _ ↦ ?_) (forall₂_congr fun y _ ↦ ?_) <;>
    rw [← SetTheory.Surreal.mk_lt_mk, mk_repPGame, ← toConwaySurreal.lt_iff_lt,
      toConwaySurreal.apply_symm_apply]

private theorem mk_nameToPGame_of_isNameOf {n : Name.{u}} {a : SurrealNumber.{u}}
    (hn : n.IsNameOf a) : SetTheory.Surreal.mk (nameToPGame n) = toConwaySurreal a := by
  have ha_fits : (repPGame a).Fits (nameToPGame n) := by
    rw [fits_nameToPGame_iff, mk_repPGame, toConwaySurreal.symm_apply_apply]
    exact ((isNameOf_iff_witness n a).mp hn).1
  have hmin : ∀ (w : SetTheory.PGame.{u}) [SetTheory.PGame.IsNumeric w],
      w.Fits (nameToPGame n) → (repPGame a).birthday ≤ w.birthday := by
    intro w hw hw_fits
    have hgen_a_le := n.gen_val_le ((fits_nameToPGame_iff n w).mp hw_fits)
    rw [(Name.isNameOf_iff n a).mp hn] at hgen_a_le
    exact (birthday_repPGame a).symm ▸ le_trans hgen_a_le
      ((birthday_toConwaySurreal _).2 w (toConwaySurreal.apply_symm_apply _).symm)
  exact (SetTheory.Surreal.mk_eq_mk.mpr
    (SetTheory.PGame.IsNumeric.equiv_of_fits_minimal_birthday ha_fits hmin).symm).trans
    (mk_repPGame a)

private theorem fits_nameToPGame_add_iff {n₁ n₂ : Name.{u}} {a b : SurrealNumber.{u}}
    (hn₁ : n₁.IsNameOf a) (hn₂ : n₂.IsNameOf b) (t : SurrealNumber.{u}) :
    (repPGame t).Fits (nameToPGame n₁ + nameToPGame n₂) ↔
      t ∈ setOpenInterval (addName n₁ n₂ a b hn₁ hn₂).left
        (addName n₁ n₂ a b hn₁ hn₂).right := by
  have hmk₁ := mk_nameToPGame_of_isNameOf hn₁; have hmk₂ := mk_nameToPGame_of_isNameOf hn₂
  rw [SetTheory.PGame.fits_iff, SetTheory.PGame.forall_leftMoves_add,
    SetTheory.PGame.forall_rightMoves_add]
  simp only [SetTheory.PGame.add_moveLeft_inl, SetTheory.PGame.add_moveLeft_inr,
    SetTheory.PGame.add_moveRight_inl, SetTheory.PGame.add_moveRight_inr]
  rw [forall_leftMoves_nameToPGame n₁ (fun u ↦ u + nameToPGame n₂ < repPGame t),
    forall_leftMoves_nameToPGame n₂ (fun v ↦ nameToPGame n₁ + v < repPGame t),
    forall_rightMoves_nameToPGame n₁ (fun u ↦ repPGame t < u + nameToPGame n₂),
    forall_rightMoves_nameToPGame n₂ (fun v ↦ repPGame t < nameToPGame n₁ + v)]
  simp only [← SetTheory.Surreal.mk_lt_mk, SetTheory.Surreal.mk_add, hmk₁, hmk₂, mk_repPGame,
    ← toConwaySurreal_add, toConwaySurreal.lt_iff_lt, mem_setOpenInterval_iff, setLtEl_def,
    elLtSet_def, addName_left, addName_right, Set.mem_union, mem_setAddEl_iff, mem_elAddSet_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦
      ⟨fun _ ↦ Or.rec (fun ⟨_, hx, e⟩ ↦ e ▸ h1 _ hx) (fun ⟨_, hy, e⟩ ↦ e ▸ h2 _ hy),
       fun _ ↦ Or.rec (fun ⟨_, hu, e⟩ ↦ e ▸ h3 _ hu) (fun ⟨_, hv, e⟩ ↦ e ▸ h4 _ hv)⟩,
    fun ⟨hL, hR⟩ ↦ ⟨⟨fun x hx ↦ hL _ (.inl ⟨x, hx, rfl⟩), fun y hy ↦ hL _ (.inr ⟨y, hy, rfl⟩)⟩,
      ⟨fun u hu ↦ hR _ (.inl ⟨u, hu, rfl⟩), fun v hv ↦ hR _ (.inr ⟨v, hv, rfl⟩)⟩⟩⟩

/-- **Recursive Name-Invariance Theorem for Addition**: for any names `{X | U}` of `a` and
`{Y | V}` of `b`, `{X + b, a + Y | U + b, a + V}` is a name of `a + b`
(`Conway.tex` lines 603–604). -/
theorem addName_isNameOf (n₁ n₂ : Name.{u}) (a b : SurrealNumber.{u})
    (hn₁ : n₁.IsNameOf a) (hn₂ : n₂.IsNameOf b) :
    (addName n₁ n₂ a b hn₁ hn₂).IsNameOf (a + b) := by
  let g : SetTheory.PGame.{u} := nameToPGame n₁ + nameToPGame n₂
  obtain ⟨z₀, _, _, hz₀_min, hz₀_eq⟩ := SetTheory.PGame.IsNumeric.exists_minimal_birthday_fits g
  have hmk_g : SetTheory.Surreal.mk g = toConwaySurreal (a + b) := by
    simp only [g, SetTheory.Surreal.mk_add, mk_nameToPGame_of_isNameOf hn₁,
      mk_nameToPGame_of_isNameOf hn₂, toConwaySurreal_add]
  have heqv : (repPGame (a + b)).Equiv g := by
    rw [← SetTheory.Surreal.mk_eq_mk, mk_repPGame, hmk_g]
  have hself := SetTheory.PGame.IsNumeric.fits_self g
  refine isNameOf_of_mem_of_minimal ((fits_nameToPGame_add_iff hn₁ hn₂ (a + b)).mp
    ⟨fun i ↦ ((SetTheory.PGame.Equiv.refl _).lt_congr heqv.symm).mp (hself.1 i),
     fun j ↦ (heqv.symm.lt_congr (SetTheory.PGame.Equiv.refl _)).mp (hself.2 j)⟩) fun t ht ↦
    le_trans ((birthday_toConwaySurreal (a + b)).2 z₀
        ((SetTheory.Surreal.mk_eq_mk.mpr hz₀_eq).trans hmk_g))
      (birthday_repPGame t ▸ hz₀_min (repPGame t) ((fits_nameToPGame_add_iff hn₁ hn₂ t).mpr ht))

/-- Conway's sum name formed from intimate names `{A | X}` of `a` and `{B | Y}` of `b` names
`a + b` (`Conway.tex` lines 579, 603–604). -/
theorem addName_intimate (a b : SurrealNumber.{u}) :
    (addName (intimateName a) (intimateName b) a b (intimateName_isNameOf a)
      (intimateName_isNameOf b)).IsNameOf (a + b) := addName_isNameOf _ _ a b _ _

/-- Any two choices of names for `a` and `b` yield synonymous sum names (`Conway.tex` line 604). -/
theorem addName_synonymous {n₁ n₁' n₂ n₂' : Name.{u}} {a b : SurrealNumber.{u}}
    (hn₁ : n₁.IsNameOf a) (hn₁' : n₁'.IsNameOf a)
    (hn₂ : n₂.IsNameOf b) (hn₂' : n₂'.IsNameOf b) :
    (addName n₁ n₂ a b hn₁ hn₂).Synonymous (addName n₁' n₂' a b hn₁' hn₂') := by
  rw [Name.synonymous_iff,
    (Name.isNameOf_iff _ (a + b)).mp (addName_isNameOf n₁ n₂ a b hn₁ hn₂),
    (Name.isNameOf_iff _ (a + b)).mp (addName_isNameOf n₁' n₂' a b hn₁' hn₂')]

/-! ### Neutral Element, Negation, and Inverse Name Identities (`Conway.tex` lines 583, 600) -/

@[simp] theorem leftSet_zero : leftSet (0 : SurrealNumber.{u}) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun t _ ↦ not_lt_zero (lt_of_lt_of_eq t.gen_lt gen_zero)
@[simp] theorem rightSet_zero : rightSet (0 : SurrealNumber.{u}) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun t _ ↦ not_lt_zero (lt_of_lt_of_eq t.gen_lt gen_zero)
theorem intimateName_zero_left : (intimateName (0 : SurrealNumber.{u})).left = ∅ := by simp
theorem intimateName_zero_right : (intimateName (0 : SurrealNumber.{u})).right = ∅ := by simp

/-- Base case `0 + 0 = 0` with empty sum name `{∅ | ∅}` (`Conway.tex` line 583). -/
theorem addName_zero_zero :
    addName (intimateName (0 : SurrealNumber.{u})) (intimateName 0) 0 0
      (intimateName_isNameOf 0) (intimateName_isNameOf 0) = intimateName 0 := by ext z <;> simp

/-- Left identity at the level of names (`Conway.tex` line 600). -/
theorem addName_zero_left (n : Name.{u}) (a : SurrealNumber.{u}) (hn : n.IsNameOf a) :
    addName (intimateName 0) n 0 a (intimateName_isNameOf 0) hn = n := by ext z <;> simp

/-- Right identity at the level of names (`Conway.tex` line 600). -/
theorem addName_zero_right (n : Name.{u}) (a : SurrealNumber.{u}) (hn : n.IsNameOf a) :
    addName n (intimateName 0) a 0 hn (intimateName_isNameOf 0) = n := by ext z <;> simp

/-- Negation `{-Y | -X}` of a name `n = {X | Y}`. -/
noncomputable def negName (n : Name.{u}) : Name.{u} where
  left := setNeg n.right; right := setNeg n.left
  small_left := @small_setNeg _ n.small_right
  small_right := @small_setNeg _ n.small_left
  lt := by
    rw [setLtSet_def]; rintro _ ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩
    exact neg_lt_neg_iff.mpr (setLtSet_def.mp n.lt x hx y hy)

@[simp] theorem negName_left (n : Name.{u}) : (negName n).left = setNeg n.right := by rfl
@[simp] theorem negName_right (n : Name.{u}) : (negName n).right = setNeg n.left := by rfl

/-- If `{X | Y}` names `a`, then `{-Y | -X}` names `-a`. -/
theorem negName_isNameOf {n : Name.{u}} {a : SurrealNumber.{u}} (hn : n.IsNameOf a) :
    (negName n).IsNameOf (-a) := by
  have ha := mem_setOpenInterval_iff.mp ((isNameOf_iff_witness n a).mp hn).1
  rw [setLtEl_def, elLtSet_def] at ha
  refine isNameOf_of_mem_of_minimal ?_ fun w hw ↦ ?_
  · rw [mem_setOpenInterval_iff, setLtEl_def, elLtSet_def]
    exact ⟨by rintro _ ⟨y, hy, rfl⟩; exact neg_lt_neg_iff.mpr (ha.2 y hy),
      by rintro _ ⟨x, hx, rfl⟩; exact neg_lt_neg_iff.mpr (ha.1 x hx)⟩
  · have hw' := mem_setOpenInterval_iff.mp hw; rw [setLtEl_def, elLtSet_def] at hw'
    have hneg_w : -w ∈ setOpenInterval n.left n.right := by
      rw [mem_setOpenInterval_iff, setLtEl_def, elLtSet_def]
      exact ⟨fun x hx ↦ neg_lt_neg_iff.mp (by simpa [neg_neg] using hw'.2 (-x) ⟨x, hx, rfl⟩),
        fun y hy ↦ neg_lt_neg_iff.mp (by simpa [neg_neg] using hw'.1 (-y) ⟨y, hy, rfl⟩)⟩
    have hgen := n.gen_val_le hneg_w
    rw [gen_neg a]; rwa [(Name.isNameOf_iff n a).mp hn, gen_neg] at hgen

/-- Sum name of `n` (naming `a`) and `negName n` (naming `-a`) names `0` (`Conway.tex` line 600).
-/
theorem addName_neg_cancel (n : Name.{u}) (a : SurrealNumber.{u}) (hn : n.IsNameOf a) :
    (addName n (negName n) a (-a) hn (negName_isNameOf hn)).IsNameOf 0 := by
  simpa only [_root_.add_neg_cancel] using addName_isNameOf _ _ _ _ hn (negName_isNameOf hn)

/-- The difference name `{A - B | B - A}` formed from the intimate name `{A | B}` of `a`
(`Conway.tex` line 600). -/
noncomputable def intimateDiffName (a : SurrealNumber.{u}) : Name.{u} where
  left := setSubSet (intimateName a).left (intimateName a).right
  right := setSubSet (intimateName a).right (intimateName a).left
  small_left := @small_setSubSet _ _ (intimateName a).small_left (intimateName a).small_right
  small_right := @small_setSubSet _ _ (intimateName a).small_right (intimateName a).small_left
  lt := by
    have ha := mem_setOpenInterval_iff.mp
      ((isNameOf_iff_witness (intimateName a) a).mp (intimateName_isNameOf a)).1
    rw [setLtEl_def, elLtSet_def] at ha; rw [setLtSet_def]
    rintro _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, x₂, hx₂, rfl⟩
    exact lt_trans (sub_lt_zero.mpr (lt_trans (ha.1 x₁ hx₁) (ha.2 y₁ hy₁)))
      (sub_pos.mpr (lt_trans (ha.1 x₂ hx₂) (ha.2 y₂ hy₂)))

/-- For every Conway number `a`, `{A - B | B - A}` names `0` (`Conway.tex` line 600). -/
theorem intimateDiffName_isNameOf_zero (a : SurrealNumber.{u}) :
    (intimateDiffName a).IsNameOf 0 := by
  have ha := mem_setOpenInterval_iff.mp
    ((isNameOf_iff_witness (intimateName a) a).mp (intimateName_isNameOf a)).1
  rw [setLtEl_def, elLtSet_def] at ha
  refine isNameOf_of_mem_of_minimal ?_ (fun w _ ↦ gen_zero.symm ▸ zero_le)
  rw [mem_setOpenInterval_iff, setLtEl_def, elLtSet_def]
  exact ⟨by rintro _ ⟨x, hx, y, hy, rfl⟩; exact sub_lt_zero.mpr (lt_trans (ha.1 x hx) (ha.2 y hy)),
    by rintro _ ⟨y, hy, x, hx, rfl⟩; exact sub_pos.mpr (lt_trans (ha.1 x hx) (ha.2 y hy))⟩

theorem intimateDiffName_isNameOf_add_neg (a : SurrealNumber.{u}) :
    (intimateDiffName a).IsNameOf (a + -a) := by
  simpa only [_root_.add_neg_cancel] using intimateDiffName_isNameOf_zero a

/-! ### Explicit Identities for Generations `0`, `1`, and `2` (`Conway.tex` lines 381, 610) -/

private theorem eq_one_of_gen_eq_one_of_zero_lt {w : SurrealNumber.{u}} (hg : gen w = 1)
    (hpos : 0 < w) : w = 1 := by
  refine ext_of_gen_eq (hg.trans gen_one.symm) (fun u hu ↦ ?_)
  rw [hg, Order.lt_one_iff] at hu; rw [eq_zero_of_gen_eq_zero hu]
  exact iff_of_true (le_of_lt hpos) (le_of_lt zero_lt_one)

private theorem eq_negOne_or_zero_or_one_of_gen_lt_two {w : SurrealNumber.{u}} (hg : gen w < 2) :
    w = -1 ∨ w = 0 ∨ w = 1 := by
  rw [Order.lt_two_iff] at hg
  rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{u}) ≤ gen w) with hz | hpos
  · exact Or.inr (Or.inl (eq_zero_of_gen_eq_zero hz.symm))
  · have hg1 : gen w = 1 := le_antisymm hg (Order.one_le_iff_pos.mpr hpos)
    rcases lt_trichotomy w 0 with hw0 | rfl | h0w
    · exact Or.inl (neg_eq_iff_eq_neg.mp
        (eq_one_of_gen_eq_one_of_zero_lt ((gen_neg w).trans hg1) (neg_pos.mpr hw0)))
    · simp at hg1
    · exact Or.inr (Or.inr (eq_one_of_gen_eq_one_of_zero_lt hg1 h0w))

theorem two_eq_ordinalToSurreal : (two : SurrealNumber.{u}) = ordinalToSurreal 2 := by
  refine ext_of_gen_eq (gen_two.trans (gen_ordinalToSurreal 2).symm) (fun w hw ↦ ?_)
  rw [gen_two] at hw
  have hle : w ≤ ordinalToSurreal 2 := le_ordinalToSurreal_of_gen_le (le_of_lt hw)
  have h02 := zero_lt_one.trans one_lt_two
  rcases eq_negOne_or_zero_or_one_of_gen_lt_two hw with rfl | rfl | rfl
  exacts [iff_of_true (le_of_lt ((neg_lt_zero.mpr zero_lt_one).trans h02)) hle,
    iff_of_true (le_of_lt h02) hle, iff_of_true (le_of_lt one_lt_two) hle]

theorem negHalf_eq_neg_half : (negHalf : SurrealNumber.{u}) = -half := by
  refine ext_of_gen_eq (gen_negHalf.trans ((gen_neg half).trans gen_half).symm) (fun w hw ↦ ?_)
  rw [gen_negHalf] at hw
  have h1 : (-1 : SurrealNumber.{u}) < negHalf :=
    negOne_eq_neg_one ▸ (gen_le_two_chain.{u, u, u, u}).2.1
  have h0 : (negHalf : SurrealNumber.{u}) < 0 := (gen_le_two_chain.{u, u, u, u}).2.2.1
  rcases eq_negOne_or_zero_or_one_of_gen_lt_two hw with rfl | rfl | rfl
  · exact iff_of_true (le_of_lt h1) (le_of_lt (neg_lt_neg_iff.mpr half_lt_one))
  · exact iff_of_false (not_le_of_gt h0) (not_le_of_gt (neg_lt_zero.mpr zero_lt_half))
  · exact iff_of_false (not_le_of_gt (lt_trans h0 zero_lt_one))
      (not_le_of_gt (lt_trans (neg_lt_zero.mpr zero_lt_half) zero_lt_one))

@[simp] theorem toConwaySurreal_two : toConwaySurreal (two : SurrealNumber.{u}) = 1 + 1 := by
  rw [two_eq_ordinalToSurreal, toConwaySurreal_ordinalToSurreal, Ordinal.toSurreal_def,
    ← SetTheory.Surreal.mk_one, ← SetTheory.Surreal.mk_add, SetTheory.Surreal.mk_eq_mk]
  refine ⟨?_, ?_⟩ <;> rw [SetTheory.PGame.IsNumeric.le_iff_forall_lt]
  · rw [Ordinal.forall_leftMoves_toPGame, SetTheory.PGame.forall_rightMoves_add]
    refine ⟨fun b ↦ ?_, ⟨isEmptyElim, isEmptyElim⟩⟩
    rw [Ordinal.toPGame_moveLeft, ← SetTheory.Surreal.mk_lt_mk, SetTheory.Surreal.mk_add,
      SetTheory.Surreal.mk_one, Ordinal.surrealMk_toPGame]
    exact lt_of_le_of_lt
      (Ordinal.toSurreal_one ▸ Ordinal.toSurreal_le_iff.mpr (Order.lt_two_iff.mp b.2))
      (lt_add_of_pos_right 1 SetTheory.Surreal.zero_lt_one)
  · rw [SetTheory.PGame.forall_leftMoves_add]
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, isEmptyElim⟩ <;>
      simp only [SetTheory.PGame.add_moveLeft_inl, SetTheory.PGame.add_moveLeft_inr,
        SetTheory.PGame.one_moveLeft, ← SetTheory.Surreal.mk_lt_mk, SetTheory.Surreal.mk_add,
        SetTheory.Surreal.mk_zero, SetTheory.Surreal.mk_one, Ordinal.surrealMk_toPGame,
        zero_add, add_zero, ← Ordinal.toSurreal_one, Ordinal.toSurreal_lt_iff] <;>
      exact_mod_cast (by decide : 1 < 2)

/-- `1 + 1 = 2` (`Conway.tex` line 381). -/
@[simp] theorem one_add_one : (1 : SurrealNumber.{u}) + 1 = two :=
  toConwaySurreal.injective (by rw [toConwaySurreal_add, toConwaySurreal_one, toConwaySurreal_two])

@[simp] theorem negOne_add_negOne : (negOne : SurrealNumber.{u}) + negOne = negTwo := by
  rw [negOne_eq_neg_one, negTwo_eq_neg_two, ← neg_add, one_add_one]

/-- The simple name `{0 | 1}` of `half`. -/
noncomputable def halfSimpleName : Name.{u} where
  left := {0}; right := {1}; small_left := small_single 0; small_right := small_single 1
  lt := by rw [setLtSet_def]; rintro _ rfl _ rfl; exact zero_lt_one

theorem halfSimpleName_isNameOf : halfSimpleName.IsNameOf half := by
  rw [isNameOf_iff_witness, mem_setOpenInterval_iff, setLtEl_def, elLtSet_def, cutOf_left,
    cutOf_right]
  refine ⟨⟨by rintro _ rfl; exact zero_lt_half, by rintro _ rfl; exact half_lt_one⟩,
    fun t ht ↦ ⟨0, rfl, ?_⟩, fun t ht ↦ ⟨1, rfl, ?_⟩⟩
  · rcases eq_negOne_or_zero_or_one_of_gen_lt_two (lt_of_lt_of_eq t.gen_lt gen_half) with
      h | h | h
    · rw [h]; exact le_of_lt (neg_lt_zero.mpr zero_lt_one)
    · rw [h]
    · exact absurd (mem_leftSet_iff.mp ht) (by rw [h]; exact not_le_of_gt half_lt_one)
  · rcases eq_negOne_or_zero_or_one_of_gen_lt_two (lt_of_lt_of_eq t.gen_lt gen_half) with
      h | h | h
    · exact absurd (mem_rightSet_iff.mp ht)
        (by rw [h]; exact lt_asymm (lt_trans (neg_lt_zero.mpr zero_lt_one) zero_lt_half))
    · exact absurd (mem_rightSet_iff.mp ht) (by rw [h]; exact lt_asymm zero_lt_half)
    · rw [h]

@[simp] theorem toConwaySurreal_half :
    toConwaySurreal (half : SurrealNumber.{u}) = SetTheory.Surreal.half := by
  rw [← mk_nameToPGame_of_isNameOf halfSimpleName_isNameOf, SetTheory.Surreal.half_def,
    SetTheory.Surreal.mk_eq_mk]
  refine ⟨?_, ?_⟩ <;> rw [SetTheory.PGame.IsNumeric.le_iff_forall_lt]
  · refine ⟨(forall_leftMoves_nameToPGame _ (fun a ↦ a < SetTheory.PGame.half)).mpr ?_, fun _ ↦ ?_⟩
    · rintro _ rfl; rw [← SetTheory.Surreal.mk_lt_mk, mk_repPGame, SetTheory.Surreal.mk_half,
        toConwaySurreal_zero]; exact SetTheory.Surreal.zero_lt_half
    · rw [SetTheory.PGame.half_moveRight, ← SetTheory.Surreal.mk_lt_mk,
        mk_nameToPGame_of_isNameOf halfSimpleName_isNameOf, SetTheory.Surreal.mk_one,
        ← toConwaySurreal_one, toConwaySurreal.lt_iff_lt]; exact half_lt_one
  · refine ⟨fun _ ↦ ?_, (forall_rightMoves_nameToPGame _ (fun b ↦ SetTheory.PGame.half < b)).mpr ?_⟩
    · rw [SetTheory.PGame.half_moveLeft, ← SetTheory.Surreal.mk_lt_mk, SetTheory.Surreal.mk_zero,
        mk_nameToPGame_of_isNameOf halfSimpleName_isNameOf, ← toConwaySurreal_zero,
        toConwaySurreal.lt_iff_lt]; exact zero_lt_half
    · rintro _ rfl; rw [← SetTheory.Surreal.mk_lt_mk, SetTheory.Surreal.mk_half, mk_repPGame,
        toConwaySurreal_one]; exact SetTheory.Surreal.half_lt_one

@[simp] theorem toConwaySurreal_negHalf :
    toConwaySurreal (negHalf : SurrealNumber.{u}) = -SetTheory.Surreal.half := by
  rw [negHalf_eq_neg_half, toConwaySurreal_neg, toConwaySurreal_half]

/-- `1/2 + 1/2 = 1` (`Conway.tex` lines 381, 610). -/
@[simp] theorem half_add_half : (half : SurrealNumber.{u}) + half = 1 :=
  toConwaySurreal.injective (by rw [toConwaySurreal_add, toConwaySurreal_half,
    SetTheory.Surreal.half_add_half, toConwaySurreal_one])

@[simp] theorem negHalf_add_negHalf : (negHalf : SurrealNumber.{u}) + negHalf = -1 := by
  rw [negHalf_eq_neg_half, ← neg_add, half_add_half]

theorem intimateName_half_left : (intimateName (half : SurrealNumber.{u})).left = {-1, 0} := by
  ext z; simp only [intimateName_left, Set.mem_image, mem_leftSet_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨t, hle, ht⟩ ↦ ?_, ?_⟩
  · subst ht; rcases eq_negOne_or_zero_or_one_of_gen_lt_two
      (lt_of_lt_of_eq t.gen_lt gen_half) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hle (by rw [h]; exact not_le_of_gt half_lt_one)
  · rintro (rfl | rfl)
    · refine ⟨⟨-1, ?_⟩, le_of_lt (lt_trans (neg_lt_zero.mpr zero_lt_one) zero_lt_half), rfl⟩
      rw [gen_half, gen_neg, gen_one]; exact_mod_cast (by decide : 1 < 2)
    · exact ⟨⟨0, by simp⟩, le_of_lt zero_lt_half, rfl⟩

theorem intimateName_half_right : (intimateName (half : SurrealNumber.{u})).right = {1} := by
  ext z; simp only [intimateName_right, Set.mem_image, mem_rightSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨t, hgt, ht⟩ ↦ ?_, fun ht ↦ ?_⟩
  · subst ht; rcases eq_negOne_or_zero_or_one_of_gen_lt_two
      (lt_of_lt_of_eq t.gen_lt gen_half) with h | h | h
    · exact absurd hgt (by rw [h]; exact lt_asymm (lt_trans (neg_lt_zero.mpr zero_lt_one)
        zero_lt_half))
    · exact absurd hgt (by rw [h]; exact lt_asymm zero_lt_half)
    · exact h
  · rw [ht]; refine ⟨⟨1, ?_⟩, half_lt_one, rfl⟩
    rw [gen_half, gen_one]; exact_mod_cast (by decide : 1 < 2)

/-- The explicit sum name `{-2, -1, 0 | 2}` from `Conway.tex` line 610. -/
noncomputable def halfAddSumName : Name.{u} where
  left := {negTwo, -1, 0}; right := {two}
  small_left := inferInstance; small_right := small_single two
  lt := by
    have h02 := zero_lt_one.trans one_lt_two
    rw [setLtSet_def]; rintro x (rfl | rfl | rfl) y rfl
    · rw [negTwo_eq_neg_two]; exact (neg_lt_zero.mpr h02).trans h02
    · exact (neg_lt_zero.mpr zero_lt_one).trans h02
    · exact h02

@[simp] theorem halfAddSumName_left : (halfAddSumName : Name.{u}).left = {negTwo, -1, 0} := by rfl
@[simp] theorem halfAddSumName_right : (halfAddSumName : Name.{u}).right = {two} := by rfl

theorem halfAddSumName_left_eq :
    (halfAddSumName : Name.{u}).left =
      setAddSet (intimateName (half : SurrealNumber.{u})).left (intimateName half).left := by
  rw [intimateName_half_left, halfAddSumName_left]; ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mem_setAddSet_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl)
    · exact ⟨-1, Or.inl rfl, -1, Or.inl rfl, by rw [← negOne_eq_neg_one, negOne_add_negOne]⟩
    · exact ⟨-1, Or.inl rfl, 0, Or.inr rfl, _root_.add_zero (-1)⟩
    · exact ⟨0, Or.inr rfl, 0, Or.inr rfl, _root_.add_zero 0⟩
  · rintro ⟨x, rfl | rfl, y, rfl | rfl, rfl⟩ <;> simp [← negOne_eq_neg_one]

theorem halfAddSumName_right_eq :
    (halfAddSumName : Name.{u}).right =
      setAddSet (intimateName (half : SurrealNumber.{u})).right (intimateName half).right := by
  rw [intimateName_half_right, halfAddSumName_right]; ext z
  simp only [Set.mem_singleton_iff, mem_setAddSet_iff]
  exact ⟨by rintro rfl; exact ⟨1, rfl, 1, rfl, one_add_one⟩,
    by rintro ⟨x, rfl, y, rfl, rfl⟩; exact one_add_one⟩

/-- `{-2, -1, 0 | 2}` is a name of `1 = (0 | ∅)` (`Conway.tex` line 610). -/
theorem half_add_name : (halfAddSumName : Name.{u}).IsNameOf 1 := by
  rw [isNameOf_iff_witness, mem_setOpenInterval_iff, setLtEl_def, elLtSet_def, cutOf_left,
    cutOf_right, halfAddSumName_left, halfAddSumName_right]
  have ht0 : ∀ t : Total (gen (1 : SurrealNumber.{u})), t.val = 0 := fun t ↦
    eq_zero_of_gen_eq_zero ((Order.lt_one_iff).mp (lt_of_lt_of_eq t.gen_lt gen_one))
  refine ⟨⟨?_, by rintro y rfl; exact one_lt_two⟩,
    fun t _ ↦ ⟨0, Or.inr (Or.inr rfl), le_of_eq (ht0 t)⟩,
    fun t ht ↦ absurd (ht0 t ▸ mem_rightSet_iff.mp ht) (lt_asymm zero_lt_one)⟩
  rintro x (rfl | rfl | rfl)
  · rw [negTwo_eq_neg_two]; exact (neg_lt_zero.mpr (zero_lt_one.trans one_lt_two)).trans zero_lt_one
  · exact (neg_lt_zero.mpr zero_lt_one).trans zero_lt_one
  · exact zero_lt_one

theorem addName_half_half :
    (addName (intimateName half) (intimateName half) half half
      (intimateName_isNameOf half) (intimateName_isNameOf half)).IsNameOf (1 : SurrealNumber.{u}) :=
  by simpa only [half_add_half] using addName_intimate (half : SurrealNumber.{u}) half

end SurrealNumber

end Papers.arxiv_2101_11790
