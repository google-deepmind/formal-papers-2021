/-
Copyright (c) 2026 Pedro Bonilla Nadal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Papers.bonilla_nadal_2021.Sec2Base

/-!
# Master Thesis §5.2: Finite Limits (Definition 5.2.1)

Formalization of Chapter 5, Section 5.2 of Pedro Bonilla Nadal,
*"Dependent Typing through Closed Cartesian Categories"* (UAM, 2021).
-/

public section

universe u v u₁ v₁ u₂ v₂ u₃ v₃
namespace Papers.bonilla_nadal_2021.Sec2

/-! ## Definition 5.2.1, literally: limits over finite index categories -/

/-- A type is finite if some `Fin n` surjects onto it. -/
def IsFiniteType (α : Type) : Prop := ∃ (n : Nat) (f : Fin n → α), ∀ a : α, ∃ i, f i = a

/-- A finite category: finitely many objects and arrows. -/
structure IsFiniteCategory (J : Category.{0}) : Prop where
  finObj : IsFiniteType J.Obj
  finHom : ∀ i j : J.Obj, IsFiniteType (J.Hom i j)

/-- Definition 5.2.1 as stated in the text: a (chosen) limit for every diagram indexed by a
finite category. -/
@[expose] def HasFiniteLimitsDef (C : Category.{u}) : Type (max 1 u) :=
  ∀ J : Category.{0}, IsFiniteCategory J → ∀ F : Functor J C, (c : Cone F) × IsLimit c

namespace FinLim

/-- The empty category. -/
@[expose] def emptyCat : Category.{0} where
  Obj := Empty
  Hom a _ := a.elim
  id a := a.elim
  comp {a} := a.elim
  id_comp {a} := a.elim
  comp_id {a} := a.elim
  assoc {a} := a.elim

theorem emptyCat_finite : IsFiniteCategory emptyCat where
  finObj := ⟨0, fun i => i.elim0, fun a => a.elim⟩
  finHom i := i.elim

/-- The empty diagram in `C`. -/
def emptyDiagram (C : Category.{u}) : Functor emptyCat C where
  obj a := a.elim
  map {a} := a.elim
  map_id a := a.elim
  map_comp {a} := a.elim

/-- Objects of the cospan category `left → base ← right`. -/
inductive CospanObj : Type
  | left
  | right
  | base

/-- Arrows of the cospan category. -/
inductive CospanHom : CospanObj → CospanObj → Type
  | id (j : CospanObj) : CospanHom j j
  | inl : CospanHom .left .base
  | inr : CospanHom .right .base

/-- Composition in the cospan category. -/
@[expose] def CospanHom.comp : {i j k : CospanObj} → CospanHom i j → CospanHom j k → CospanHom i k
  | _, _, _, .id _, g => g
  | _, _, _, .inl, .id _ => .inl
  | _, _, _, .inr, .id _ => .inr

/-- The cospan category `left → base ← right`. -/
@[expose] def cospanCat : Category.{0} where
  Obj := CospanObj
  Hom := CospanHom
  id := CospanHom.id
  comp := CospanHom.comp
  id_comp f := rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

theorem cospanCat_finite : IsFiniteCategory cospanCat where
  finObj := ⟨3, fun i => match i with
      | ⟨0, _⟩ => .left
      | ⟨1, _⟩ => .right
      | ⟨_ + 2, _⟩ => .base,
    fun a => by
      cases a
      · exact ⟨⟨0, by decide⟩, rfl⟩
      · exact ⟨⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨2, by decide⟩, rfl⟩⟩
  finHom i j := by
    cases i <;> cases j
    · exact ⟨1, fun _ => CospanHom.id _, fun h => by cases h; exact ⟨⟨0, by decide⟩, rfl⟩⟩
    · exact ⟨0, fun i => i.elim0, fun h => by cases h⟩
    · exact ⟨1, fun _ => CospanHom.inl, fun h => by cases h; exact ⟨⟨0, by decide⟩, rfl⟩⟩
    · exact ⟨0, fun i => i.elim0, fun h => by cases h⟩
    · exact ⟨1, fun _ => CospanHom.id _, fun h => by cases h; exact ⟨⟨0, by decide⟩, rfl⟩⟩
    · exact ⟨1, fun _ => CospanHom.inr, fun h => by cases h; exact ⟨⟨0, by decide⟩, rfl⟩⟩
    · exact ⟨0, fun i => i.elim0, fun h => by cases h⟩
    · exact ⟨0, fun i => i.elim0, fun h => by cases h⟩
    · exact ⟨1, fun _ => CospanHom.id _, fun h => by cases h; exact ⟨⟨0, by decide⟩, rfl⟩⟩

variable {C : Category.{u}}

/-- The cospan diagram `f : x → z ← y : g` in `C`. -/
def cospan {x y z : C.Obj} (f : C.Hom x z) (g : C.Hom y z) : Functor cospanCat C where
  obj
    | .left => x
    | .right => y
    | .base => z
  map
    | .id _ => C.id _
    | .inl => f
    | .inr => g
  map_id _ := rfl
  map_comp {i j k} a b := by
    cases a <;> cases b <;> simp [cospanCat, CospanHom.comp]

/-- A commutative square over `f, g` as a cone over the cospan diagram. -/
def squareCone {x y z w : C.Obj} (f : C.Hom x z) (g : C.Hom y z) (a : C.Hom w x)
    (b : C.Hom w y) (h : a ≫ f = b ≫ g) : Cone (cospan f g) where
  pt := w
  π
    | .left => a
    | .right => b
    | .base => a ≫ f
  w {i j} m := by
    cases m
    · simp [cospan, cospanCat]
    · rfl
    · exact h.symm

/-- A limit of the cospan diagram is a pullback. -/
def pullbackOfLimit {x y z : C.Obj} (f : C.Hom x z) (g : C.Hom y z) (c : Cone (cospan f g))
    (hc : IsLimit c) :
    (s : PullbackCone f g) × IsPullback s :=
  ⟨⟨c.pt, c.π .left, c.π .right,
      (c.w (i := .left) (j := .base) CospanHom.inl).trans
        (c.w (i := .right) (j := .base) CospanHom.inr).symm⟩,
    { lift := fun a b h => hc.lift (squareCone f g a b h)
      lift_fst := fun a b h => hc.fac (squareCone f g a b h) .left
      lift_snd := fun a b h => hc.fac (squareCone f g a b h) .right
      uniq := fun a b h m h1 h2 => hc.uniq (squareCone f g a b h) m (fun j => by
        cases j
        · exact h1
        · exact h2
        · exact (congrArg (fun t => m ≫ t) (c.w (i := .left) (j := .base) CospanHom.inl)).symm.trans
            ((C.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ f) h1))) }⟩

/-- A limit of the empty diagram is a terminal object. -/
def terminalOfLimit (c : Cone (emptyDiagram C)) (hc : IsLimit c) : IsTerminal C c.pt where
  lift x := hc.lift ⟨x, fun j => j.elim, fun {i} => i.elim⟩
  uniq {x} f g :=
    (hc.uniq ⟨x, fun j => j.elim, fun {i} => i.elim⟩ f (fun j => j.elim)).trans
      (hc.uniq ⟨x, fun j => j.elim, fun {i} => i.elim⟩ g (fun j => j.elim)).symm

end FinLim

/-- Definition 5.2.1 (as stated: limits over all finite categories) yields the chosen terminal
object and pullbacks of `FiniteLimits`, the form used in the rest of the formalization. -/
def HasFiniteLimitsDef.toFiniteLimits {C : Category.{u}} (H : HasFiniteLimitsDef C) :
    FiniteLimits C where
  terminal := (H FinLim.emptyCat FinLim.emptyCat_finite (FinLim.emptyDiagram C)).1.pt
  isTerminal := FinLim.terminalOfLimit _
    (H FinLim.emptyCat FinLim.emptyCat_finite (FinLim.emptyDiagram C)).2
  pullback f g := (FinLim.pullbackOfLimit f g _
    (H FinLim.cospanCat FinLim.cospanCat_finite (FinLim.cospan f g)).2).1
  isPullback f g := (FinLim.pullbackOfLimit f g _
    (H FinLim.cospanCat FinLim.cospanCat_finite (FinLim.cospan f g)).2).2

end Papers.bonilla_nadal_2021.Sec2
