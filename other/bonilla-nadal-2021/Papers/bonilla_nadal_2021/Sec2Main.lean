/-
Copyright (c) 2026 Pedro Bonilla Nadal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Papers.bonilla_nadal_2021.Sec2LCC
public import Papers.bonilla_nadal_2021.Sec2Frobenius
public import Papers.bonilla_nadal_2021.Sec2SliceAdj

/-!
# Master Thesis §5.2: Hyperdoctrines and Theorem 5.2.1 (LCC ↔ Hyperdoctrine)

Formalization of Chapter 5, Section 5.2 of Pedro Bonilla Nadal,
*"Dependent Typing through Closed Cartesian Categories"* (UAM, 2021).
-/

public section

universe u v u₁ v₁ u₂ v₂ u₃ v₃
namespace Papers.bonilla_nadal_2021.Sec2

/-! ## Definition 5.2.5: hyperdoctrines -/

/-- Definition 5.2.5. A `C`-indexed category `P` is a hyperdoctrine if
1. every fibre `P(a)` is Cartesian closed;
2. every reindexing functor `f^*` preserves (binary products and) exponential objects;
3. every `f^*` has adjoints `Σ_f ⊣ f^* ⊣ Π_f`;
4. the Beck condition holds: for every pullback square in `C`
   (`k : d → a`, `h : d → c` over `f : a → b`, `g : c → b`) and every `φ ∈ P(c)`,
   `Σ_k h^*(φ) ≅ f^* Σ_g(φ)`. -/
structure Hyperdoctrine {C : Category.{u}} (P : IndexedCategory.{u} C) where
  ccc : ∀ a : C.Obj, CCC (P.fib a)
  preservesExp : ∀ {a b : C.Obj} (f : C.Hom a b),
    PreservesExponentials (P.reindex f) (ccc b).prods (ccc b).exps (ccc a).prods (ccc a).exps
  sigma : ∀ {a b : C.Obj}, C.Hom a b → Functor (P.fib a) (P.fib b)
  sigmaAdj : ∀ {a b : C.Obj} (f : C.Hom a b), Adjunction (sigma f) (P.reindex f)
  pi : ∀ {a b : C.Obj}, C.Hom a b → Functor (P.fib a) (P.fib b)
  piAdj : ∀ {a b : C.Obj} (f : C.Hom a b), Adjunction (P.reindex f) (pi f)
  beck : ∀ {a b c : C.Obj} {f : C.Hom a b} {g : C.Hom c b} (sq : PullbackCone f g),
    IsPullback sq → ∀ φ : (P.fib c).Obj,
      Iso (P.fib a) ((sigma sq.fst).obj ((P.reindex sq.snd).obj φ))
        ((P.reindex f).obj ((sigma g).obj φ))

/-! ## Definition 5.2.2: locally Cartesian closed categories -/

/-- Definition 5.2.2. A locally Cartesian closed category: a category with finite limits
such that every slice `C/a` is Cartesian closed. -/
structure LCC (C : Category.{u}) where
  lim : FiniteLimits C
  sliceCCC : ∀ a : C.Obj, CCC (Slice C a)

/-! ## `f^* ⊣ Π_f` from Proposition 5.2.3 applied in `C/b` -/

section Pi

variable {C : Category.{u}} (L : FiniteLimits C)

/-- `x ∈ C/a` seen in `(C/b)/(f : a → b)`: the object `Σ_f x` with the map `x.hom` to `f`.
This is the identification `(C/b)/(a → b) ≅ C/a` of the text. -/
@[expose, reducible] def sliceOver {a b : C.Obj} (f : C.Hom a b) (x : (Slice C a).Obj) :
    (Slice (Slice C b) ⟨a, f⟩).Obj :=
  ⟨(sigmaFunctor f).obj x, ⟨x.hom, rfl⟩⟩

/-- Under the identification, a map `f^* y → x` in `C/a` is a map `×_f(y) → x` in
`(C/b)/f` (the text's `×_{b₁ → b₂} = f^*`). -/
def toProdHom {a b : C.Obj} (f : C.Hom a b) {y : (Slice C b).Obj} {x : (Slice C a).Obj}
    (g : (Slice C a).Hom ((pullbackFunctor L f).obj y) x) :
    (Slice (Slice C b) ⟨a, f⟩).Hom ((prodSliceFunctor (sliceProducts L b) ⟨a, f⟩).obj y)
      (sliceOver f x) :=
  ⟨⟨g.h, by
      show g.h ≫ x.hom ≫ f = (L.pullback y.hom f).fst ≫ y.hom
      rw [← C.assoc, g.w]
      exact (L.pullback y.hom f).w.symm⟩,
    SliceHom.ext g.w⟩

/-- `f^*(k)` and `×_f(k)` have the same underlying arrow. -/
theorem pullback_map_eq_prod_map {a b : C.Obj} (f : C.Hom a b) {y y' : (Slice C b).Obj}
    (k : (Slice C b).Hom y y') :
    ((pullbackFunctor L f).map k).h =
      (((prodSliceFunctor (sliceProducts L b) ⟨a, f⟩).map k).h).h := by
  apply L.hom_ext <;> simp [BinProducts.map]

/-- The functor `C/a → (C/b)/f`, `x ↦ (Σ_f x, x.hom)`. -/
@[expose, reducible] def sliceOverFunctor {a b : C.Obj} (f : C.Hom a b) :
    Functor (Slice C a) (Slice (Slice C b) ⟨a, f⟩) where
  obj x := sliceOver f x
  map k := ⟨(sigmaFunctor f).map k, SliceHom.ext k.w⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor `(C/b)/f → C/a`, `(X → b, X → a over b) ↦ (X → a)`. -/
@[expose, reducible] def sliceUnderFunctor {a b : C.Obj} (f : C.Hom a b) :
    Functor (Slice (Slice C b) ⟨a, f⟩) (Slice C a) where
  obj X := ⟨X.dom.dom, X.hom.h⟩
  map k := ⟨k.h.h, congrArg SliceHom.h k.w⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `(C/b)/(f : a → b) ≅ C/a`, first composite: an equality of functors. -/
theorem sliceOver_comp_sliceUnder {a b : C.Obj} (f : C.Hom a b) :
    sliceOverFunctor f ⋙ sliceUnderFunctor f = Functor.id (Slice C a) := rfl

/-- `(C/b)/(f : a → b) ≅ C/a`, second composite: naturally isomorphic to the identity, with
identity underlying arrows. -/
def sliceUnder_comp_sliceOver {a b : C.Obj} (f : C.Hom a b) :
    NatIso (sliceUnderFunctor f ⋙ sliceOverFunctor f) (Functor.id (Slice (Slice C b) ⟨a, f⟩)) where
  hom := ⟨fun X => ⟨⟨C.id _, (C.id_comp _).trans X.hom.w.symm⟩, SliceHom.ext (C.id_comp _)⟩,
    fun k => SliceHom.ext (SliceHom.ext ((C.comp_id _).trans (C.id_comp k.h.h).symm))⟩
  inv := ⟨fun X => ⟨⟨C.id _, (C.id_comp _).trans X.hom.w⟩, SliceHom.ext (C.id_comp _)⟩,
    fun k => SliceHom.ext (SliceHom.ext ((C.comp_id _).trans (C.id_comp k.h.h).symm))⟩
  hom_inv _ := SliceHom.ext (SliceHom.ext (C.id_comp _))
  inv_hom _ := SliceHom.ext (SliceHom.ext (C.id_comp _))

/-- Under the identification, `σ_f = Σ_f` (an equality of functors). -/
theorem sliceOver_forget_eq_sigma {a b : C.Obj} (f : C.Hom a b) :
    sliceOverFunctor f ⋙ sliceForget (Slice C b) ⟨a, f⟩ = sigmaFunctor f := rfl

/-- Under the identification, `×_f = f^*` (a natural isomorphism with identity underlying
arrows). -/
def pullback_iso_prodSlice {a b : C.Obj} (f : C.Hom a b) :
    NatIso (pullbackFunctor L f ⋙ sliceOverFunctor f)
      (prodSliceFunctor (sliceProducts L b) ⟨a, f⟩) where
  hom := ⟨fun y => ⟨⟨C.id _, (C.id_comp _).trans (L.pullback y.hom f).w⟩,
      SliceHom.ext (C.id_comp _)⟩,
    fun k => SliceHom.ext (SliceHom.ext (by
      show ((pullbackFunctor L f).map k).h ≫ C.id _ = C.id _ ≫ _
      rw [C.comp_id, C.id_comp, pullback_map_eq_prod_map]))⟩
  inv := ⟨fun y => ⟨⟨C.id _, (C.id_comp _).trans (L.pullback y.hom f).w.symm⟩,
      SliceHom.ext (C.id_comp _)⟩,
    fun k => SliceHom.ext (SliceHom.ext (by
      show _ ≫ C.id _ = C.id _ ≫ ((pullbackFunctor L f).map k).h
      rw [C.comp_id, C.id_comp, pullback_map_eq_prod_map]))⟩
  hom_inv _ := SliceHom.ext (SliceHom.ext (C.id_comp _))
  inv_hom _ := SliceHom.ext (SliceHom.ext (C.id_comp _))

/-- A right adjoint `Π_f` of `f^*`, from universal arrows of `×_f : C/b → (C/b)/f`. -/
def piOfUniversal {a b : C.Obj} (f : C.Hom a b)
    (U : ∀ x : (Slice C a).Obj, ProdRightUniversal (sliceProducts L b) ⟨a, f⟩ (sliceOver f x)) :
    (G : Functor (Slice C a) (Slice C b)) ×' Adjunction (pullbackFunctor L f) G :=
  Adjunction.ofRightUniversal (pullbackFunctor L f) (fun x => (U x).obj)
    (fun x => ⟨(U x).ev.h.h, congrArg SliceHom.h (U x).ev.w⟩)
    (fun {_ x} g => (U x).lift (toProdHom L f g))
    (fun {_ x} g => SliceHom.ext (by
      show ((pullbackFunctor L f).map ((U x).lift (toProdHom L f g))).h ≫ (U x).ev.h.h = g.h
      rw [pullback_map_eq_prod_map]
      exact congrArg (fun t => t.h.h) ((U x).lift_fac (toProdHom L f g))))
    (fun {_ x} g k hk => (U x).lift_uniq _ k (SliceHom.ext (SliceHom.ext (by
      show (((prodSliceFunctor (sliceProducts L b) ⟨a, f⟩).map k).h).h ≫ (U x).ev.h.h = g.h
      rw [← pullback_map_eq_prod_map]
      exact congrArg SliceHom.h hk))))

end Pi

/-! ## Theorem 5.2.1: LCC ⟺ the self-indexing is a hyperdoctrine -/

section Theorem521

variable {C : Category.{u}}

/-- The Cartesian closed structure on `C/a` used for the hyperdoctrine: terminal `1_a`,
products by chosen pullbacks, and the exponentials of the given CCC structure on `C/a`
re-expressed for these products. -/
def canonicalSliceCCC (L : FiniteLimits C) (K : ∀ a : C.Obj, CCC (Slice C a)) (a : C.Obj) :
    CCC (Slice C a) :=
  ⟨sliceTerminal a, sliceTerminal_isTerminal a, sliceProducts L a,
    (K a).exps.transfer (sliceProducts L a)⟩

/-- `Π_f` for an LCC: Proposition 5.2.3 applied to the Cartesian closed category `C/b`
(with finite limits by Remark 5.2.1) and the object `f ∈ C/b`. -/
def lccPi (L : FiniteLimits C) (K : ∀ a : C.Obj, CCC (Slice C a)) {a b : C.Obj}
    (f : C.Hom a b) :
    (G : Functor (Slice C a) (Slice C b)) ×' Adjunction (pullbackFunctor L f) G :=
  piOfUniversal L f (fun x => piUniversal (sliceFiniteLimits L b) (sliceProducts L b)
    ((K b).exps.transfer (sliceProducts L b)) ⟨a, f⟩ (sliceOver f x))

/-- Theorem 5.2.1 (⇒): if `C` (with finite limits `L`) is locally Cartesian closed, then the
self-indexing `a ↦ C/a` is a hyperdoctrine. -/
def lccToHyperdoctrine (L : FiniteLimits C) (K : ∀ a : C.Obj, CCC (Slice C a)) :
    Hyperdoctrine (selfIndexed L) where
  ccc a := canonicalSliceCCC L K a
  preservesExp {a b} f :=
    rightAdjoint_preservesExponentials (sigmaPullbackAdj L f) (sliceProducts L a)
      ((K a).exps.transfer (sliceProducts L a)) (sliceProducts L b)
      ((K b).exps.transfer (sliceProducts L b)) (sigmaFrobInv L f) (sigmaFrobInv_comp L f)
      (comp_sigmaFrobInv L f)
  sigma f := sigmaFunctor f
  sigmaAdj f := sigmaPullbackAdj L f
  pi f := (lccPi L K f).1
  piAdj f := (lccPi L K f).2
  beck sq hsq φ := beckIso L sq hsq φ

/-- Theorem 5.2.1 (⇐): if the self-indexing of `C` is a hyperdoctrine then every slice is
Cartesian closed (condition 1), so `C` is locally Cartesian closed. -/
def hyperdoctrineToLCC (L : FiniteLimits C) (H : Hyperdoctrine (selfIndexed L)) : LCC C :=
  ⟨L, fun a => H.ccc a⟩

/-- Theorem 5.2.1. If `C` has finite limits, then `C` is an LCC if, and only if, `C` as a
`C`-indexed category (Remark 5.2.2) is a hyperdoctrine. -/
theorem lcc_iff_hyperdoctrine (L : FiniteLimits C) :
    (∃ K : LCC C, K.lim = L) ↔ Nonempty (Hyperdoctrine (selfIndexed L)) := by
  constructor
  · rintro ⟨K, hK⟩
    subst hK
    exact ⟨lccToHyperdoctrine K.lim K.sliceCCC⟩
  · rintro ⟨H⟩
    exact ⟨hyperdoctrineToLCC L H, rfl⟩

end Theorem521

/-! ## Definition 5.2.6: equivalent indexed categories -/

/-- Definition 5.2.6. Two `C`-indexed categories are equivalent if each fibre `P₁(a)` is
isomorphic to `P₂(a)` (functors `F a`, `G a` inverse to each other) and these isomorphisms
commute with reindexing up to natural isomorphism: `F_a ∘ P₁(f) ≅ P₂(f) ∘ F_b`. -/
structure IndexedEquivalence {C : Category.{u}} (P₁ : IndexedCategory.{u} C)
    (P₂ : IndexedCategory.{u} C) where
  F : ∀ a : C.Obj, Functor (P₁.fib a) (P₂.fib a)
  G : ∀ a : C.Obj, Functor (P₂.fib a) (P₁.fib a)
  FG : ∀ a : C.Obj, F a ⋙ G a = Functor.id (P₁.fib a)
  GF : ∀ a : C.Obj, G a ⋙ F a = Functor.id (P₂.fib a)
  comm : ∀ {a b : C.Obj} (f : C.Hom a b), NatIso (P₁.reindex f ⋙ F a) (F b ⋙ P₂.reindex f)

/-! ## Definition 5.2.3: the category `LCC` -/

section LCCCat

/-- `(c, ev)` exhibits `e` as the exponential `z^y`: `c` is a product of `e` and `y`, and for
every product `d` of `x` and `y` and every `g : d → z` there is a unique `h : x → e` with
`(h × 1_y) ≫ ev = g` (stated choice-free through the mediating map `k = h × 1_y`). -/
def IsExponentialDiagram {A : Category.{u}} {e y z : A.Obj} (c : BinaryFan e y)
    (ev : A.Hom c.pt z) : Prop :=
  Nonempty (IsProduct c) ∧
    ∀ (x : A.Obj) (d : BinaryFan x y), Nonempty (IsProduct d) → ∀ g : A.Hom d.pt z,
      ExistsUnique' (fun h : A.Hom x e => ∃ k : A.Hom d.pt c.pt,
        k ≫ c.fst = d.fst ≫ h ∧ k ≫ c.snd = d.snd ∧ k ≫ ev = g)

/-- A functor sends exponential diagrams to exponential diagrams. -/
def MapsExponentialDiagrams {A : Category.{u₁}} {B : Category.{u₂}}
    (F : Functor A B) : Prop :=
  ∀ {e y z : A.Obj} (c : BinaryFan e y) (ev : A.Hom c.pt z),
    IsExponentialDiagram c ev → IsExponentialDiagram (F.mapFan c) (F.map ev)

/-- The functor `C/a → D/(F a)` induced by `F : C → D`. -/
def Functor.sliceMap {C : Category.{u₁}} {D : Category.{u₂}} (F : Functor C D)
    (a : C.Obj) : Functor (Slice C a) (Slice D (F.obj a)) where
  obj x := ⟨F.obj x.dom, F.map x.hom⟩
  map k := ⟨F.map k.h, by rw [← F.map_comp, k.w]⟩
  map_id _ := SliceHom.ext (F.map_id _)
  map_comp _ _ := SliceHom.ext (F.map_comp _ _)

/-- A structure-preserving functor between LCCs: it preserves terminal objects, pullbacks,
and exponentials in every slice. -/
structure IsLCCFunctor {C : Category.{u₁}} {D : Category.{u₂}} (F : Functor C D) :
    Prop where
  terminal : ∀ t : C.Obj, Nonempty (IsTerminal C t) → Nonempty (IsTerminal D (F.obj t))
  pullback : ∀ {x y z : C.Obj} {f : C.Hom x z} {g : C.Hom y z} (c : PullbackCone f g),
    Nonempty (IsPullback c) → Nonempty (IsPullback (F.mapPullbackCone c))
  sliceExp : ∀ a : C.Obj, MapsExponentialDiagrams (F.sliceMap a)

theorem IsLCCFunctor.id (C : Category.{u}) : IsLCCFunctor (Functor.id C) where
  terminal _ h := h
  pullback _ h := h
  sliceExp _ := fun {_ _ _} _ _ h => h

theorem IsLCCFunctor.comp {C : Category.{u₁}} {D : Category.{u₂}}
    {E : Category.{u₃}} {F : Functor C D} {G : Functor D E} (hF : IsLCCFunctor F)
    (hG : IsLCCFunctor G) : IsLCCFunctor (F ⋙ G) where
  terminal t h := hG.terminal _ (hF.terminal t h)
  pullback c h := hG.pullback _ (hF.pullback c h)
  sliceExp a := fun {_ _ _} c ev h => hG.sliceExp (F.obj a) _ _ (hF.sliceExp a c ev h)

/-- An object of the category `LCC`: a locally Cartesian closed category. -/
structure LCCObj where
  cat : Category.{u}
  lcc : LCC cat

/-- Definition 5.2.3. The category `LCC` of locally Cartesian closed categories and
structure-preserving functors. -/
def LCCCat : Category.{u + 1} where
  Obj := LCCObj.{u}
  Hom X Y := ULift.{u + 1} {F : Functor X.cat Y.cat // IsLCCFunctor F}
  id X := ULift.up ⟨Functor.id X.cat, IsLCCFunctor.id X.cat⟩
  comp F G := ULift.up ⟨F.down.1 ⋙ G.down.1, F.down.2.comp G.down.2⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end LCCCat

end Papers.bonilla_nadal_2021.Sec2
