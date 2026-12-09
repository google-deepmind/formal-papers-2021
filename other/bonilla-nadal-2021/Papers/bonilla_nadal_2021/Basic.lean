/-
Copyright (c) 2026 Pedro Bonilla Nadal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/-!
# Master Thesis Ch. 5 (Seely 1984): Core Categories, LCCCs, and Extensional Martin-Löf Theories

Foundational definitions for the formalization of R. A. G. Seely,
*"Locally cartesian closed categories and type theory"*
(*Mathematical Proceedings of the Cambridge Philosophical Society* 95(1), 1984, pp. 33–48):

* Heterogeneous equality helpers (`congr_dep`, `congr_dep_heq`, `tr`, `Bij`).
* Categories, functors, isomorphisms, natural isomorphisms, equivalences,
  slice categories, Cartesian / Cartesian closed categories, pullbacks,
  slice-CCC locally Cartesian closed categories (`SliceLCC`), indexed categories,
  and transport of CCC structure along an equivalence (`CCC.transport`).
* Universal-property locally Cartesian closed categories (`Cat.IsTerminal`,
  `Cat.IsPullback`, `Cat.IsDepProd`, `LCCStr`, `LCC`, `LCCFun`).
* Extensional Martin-Löf type theories in HOAS form (`Theory`) and their standard
  set-theoretic model (`Theory.stdModel`) witnessing consistency.
-/

public section

namespace Papers.bonilla_nadal_2021

universe u u' w₁ w₂ w₃

/-! ## Generic lemmas on heterogeneous equality -/

theorem congr_dep {α : Sort w₁} {β : α → Sort w₂} {R : Sort w₃}
    (k : (a : α) → β a → R) {a a' : α} (ha : a = a') {b : β a} {b' : β a'}
    (hb : HEq b b') : k a b = k a' b' := by
  subst ha; cases hb; rfl

theorem congr_dep_heq {α : Sort w₁} {β : α → Sort w₂} {γ : α → Sort w₃}
    (k : (a : α) → β a → γ a) {a a' : α} (ha : a = a') {b : β a} {b' : β a'}
    (hb : HEq b b') : HEq (k a b) (k a' b') := by
  subst ha; cases hb; rfl

/-- Transport along an equality of indices (a cast); see `tr_heq`. -/
@[expose] def tr {α : Sort w₁} (P : α → Sort w₂) {a b : α} (h : a = b) (x : P a) : P b :=
  h ▸ x

theorem tr_heq {α : Sort w₁} (P : α → Sort w₂) {a b : α} (h : a = b) (x : P a) :
    HEq (tr P h x) x := by
  subst h; rfl


/-- A bijection between two types. -/
structure Bij (α : Sort w₁) (β : Sort w₂) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

theorem Bij.ext {α : Sort w₁} {β : Sort w₂} {f g : Bij α β} (h1 : f.toFun = g.toFun)
    (h2 : f.invFun = g.invFun) : f = g := by
  cases f; cases g; cases h1; cases h2; rfl

theorem sigma_mk_eq {α : Type w₁} {β : α → Type w₂} {a a' : α} {b : β a} {b' : β a'}
    (ha : a = a') (hb : HEq b b') : (⟨a, b⟩ : Sigma β) = ⟨a', b'⟩ := by
  subst ha; cases hb; rfl


/-! ## Categorical preliminaries -/

/-- A (locally small) category. -/
structure Cat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : (a : Obj) → Hom a a
  comp : {a b c : Obj} → Hom b c → Hom a b → Hom a c
  id_comp : ∀ {a b : Obj} (f : Hom a b), comp (id b) f = f
  comp_id : ∀ {a b : Obj} (f : Hom a b), comp f (id a) = f
  assoc : ∀ {a b c d : Obj} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    comp h (comp g f) = comp (comp h g) f

namespace Cat

variable (C : Cat.{u})

theorem assoc' {a b c d : C.Obj} (h : C.Hom c d) (g : C.Hom b c) (f : C.Hom a b) :
    C.comp (C.comp h g) f = C.comp h (C.comp g f) := (C.assoc h g f).symm

end Cat

/-- A functor. -/
structure Functor (C : Cat.{u}) (D : Cat.{u'}) where
  obj : C.Obj → D.Obj
  map : {a b : C.Obj} → C.Hom a b → D.Hom (obj a) (obj b)
  map_id : ∀ a, map (C.id a) = D.id (obj a)
  map_comp : ∀ {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b),
    map (C.comp g f) = D.comp (map g) (map f)

/-- The identity functor. -/
@[expose] def Functor.idF (C : Cat.{u}) : Functor C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition `G ∘ F` of functors. -/
@[expose] def Functor.comp {C : Cat.{u}} {D : Cat.{u'}} {E : Cat.{w₁}}
    (G : Functor D E) (F : Functor C D) : Functor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id a := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- An isomorphism in a category. -/
structure Iso (C : Cat.{u}) (a b : C.Obj) where
  hom : C.Hom a b
  inv : C.Hom b a
  hom_inv : C.comp inv hom = C.id a
  inv_hom : C.comp hom inv = C.id b

/-- A natural isomorphism `F ≅ G`, with the naturality squares. -/
structure NatIso {C : Cat.{u}} {D : Cat.{u'}} (F G : Functor C D) where
  app : (X : C.Obj) → D.Hom (F.obj X) (G.obj X)
  inv : (X : C.Obj) → D.Hom (G.obj X) (F.obj X)
  hom_inv : ∀ X, D.comp (inv X) (app X) = D.id (F.obj X)
  inv_hom : ∀ X, D.comp (app X) (inv X) = D.id (G.obj X)
  naturality : ∀ {X Y : C.Obj} (h : C.Hom X Y),
    D.comp (G.map h) (app X) = D.comp (app Y) (F.map h)

/-- An equivalence of categories `C ≃ D`, given by `F : C → D`, `G : D → C`,
    a natural isomorphism `G ∘ F ≅ 1_C` (counit) and `1_D ≅ F ∘ G` (unit). -/
structure CatEquiv (C : Cat.{u}) (D : Cat.{u'}) where
  F : Functor C D
  G : Functor D C
  counit : NatIso (Functor.comp G F) (Functor.idF C)
  unit : NatIso (Functor.idF D) (Functor.comp F G)

/-- An object of the slice category `C/a`: an arrow `hom : dom → a`. -/
structure SliceObj (C : Cat.{u}) (a : C.Obj) where
  dom : C.Obj
  hom : C.Hom dom a

/-- The slice category `C/a`. -/
@[expose, reducible] def Slice (C : Cat.{u}) (a : C.Obj) : Cat.{u} where
  Obj := SliceObj C a
  Hom X Y := { h : C.Hom X.dom Y.dom // C.comp Y.hom h = X.hom }
  id X := ⟨C.id X.dom, C.comp_id _⟩
  comp g f := ⟨C.comp g.1 f.1, by rw [C.assoc, g.2, f.2]⟩
  id_comp f := Subtype.ext (C.id_comp f.1)
  comp_id f := Subtype.ext (C.comp_id f.1)
  assoc h g f := Subtype.ext (C.assoc h.1 g.1 f.1)

theorem Slice.hom_ext {C : Cat.{u}} {a : C.Obj} {X Y : (Slice C a).Obj}
    {f g : (Slice C a).Hom X Y} (h : f.1 = g.1) : f = g := Subtype.ext h

/-- A Cartesian category: a terminal object and binary products, with the
    universal properties (existence and uniqueness). -/
structure Cartesian (C : Cat.{u}) where
  term : C.Obj
  toTerm : (a : C.Obj) → C.Hom a term
  toTerm_uniq : ∀ {a : C.Obj} (f : C.Hom a term), f = toTerm a
  prod : C.Obj → C.Obj → C.Obj
  fst : {a b : C.Obj} → C.Hom (prod a b) a
  snd : {a b : C.Obj} → C.Hom (prod a b) b
  pair : {q a b : C.Obj} → C.Hom q a → C.Hom q b → C.Hom q (prod a b)
  fst_pair : ∀ {q a b : C.Obj} (f : C.Hom q a) (g : C.Hom q b), C.comp fst (pair f g) = f
  snd_pair : ∀ {q a b : C.Obj} (f : C.Hom q a) (g : C.Hom q b), C.comp snd (pair f g) = g
  pair_uniq : ∀ {q a b : C.Obj} (h : C.Hom q (prod a b)),
    h = pair (C.comp fst h) (C.comp snd h)

/-- A Cartesian closed category.  `exp b c` is `c^b`, `curry` is the bijection
    `ϕ : hom(a × b, c) → hom(a, c^b)` and `ev` is the evaluation `ε`.
    `ev_curry` and `curry_uniq` say that `ϕ` and `g ↦ ε ∘ (g × 1)` are mutually
    inverse, i.e. the universal property of the exponential. -/
structure CCC (C : Cat.{u}) extends Cartesian C where
  exp : C.Obj → C.Obj → C.Obj
  ev : {b c : C.Obj} → C.Hom (prod (exp b c) b) c
  curry : {a b c : C.Obj} → C.Hom (prod a b) c → C.Hom a (exp b c)
  ev_curry : ∀ {a b c : C.Obj} (t : C.Hom (prod a b) c),
    C.comp ev (pair (C.comp (curry t) fst) snd) = t
  curry_uniq : ∀ {a b c : C.Obj} (g : C.Hom a (exp b c)),
    curry (C.comp ev (pair (C.comp g fst) snd)) = g

/-- Chosen pullbacks, with explicit mediating arrows. -/
structure Pullbacks (C : Cat.{u}) where
  pb : {x y z : C.Obj} → C.Hom x z → C.Hom y z → C.Obj
  p1 : {x y z : C.Obj} → (f : C.Hom x z) → (g : C.Hom y z) → C.Hom (pb f g) x
  p2 : {x y z : C.Obj} → (f : C.Hom x z) → (g : C.Hom y z) → C.Hom (pb f g) y
  comm : ∀ {x y z : C.Obj} (f : C.Hom x z) (g : C.Hom y z),
    C.comp f (p1 f g) = C.comp g (p2 f g)
  lift : {x y z q : C.Obj} → (f : C.Hom x z) → (g : C.Hom y z) →
    (u : C.Hom q x) → (w : C.Hom q y) → C.comp f u = C.comp g w → C.Hom q (pb f g)
  lift_p1 : ∀ {x y z q : C.Obj} (f : C.Hom x z) (g : C.Hom y z) (u : C.Hom q x)
    (w : C.Hom q y) (h : C.comp f u = C.comp g w), C.comp (p1 f g) (lift f g u w h) = u
  lift_p2 : ∀ {x y z q : C.Obj} (f : C.Hom x z) (g : C.Hom y z) (u : C.Hom q x)
    (w : C.Hom q y) (h : C.comp f u = C.comp g w), C.comp (p2 f g) (lift f g u w h) = w
  lift_uniq : ∀ {x y z q : C.Obj} (f : C.Hom x z) (g : C.Hom y z) (u : C.Hom q x)
    (w : C.Hom q y) (h : C.comp f u = C.comp g w) (m : C.Hom q (pb f g)),
    C.comp (p1 f g) m = u → C.comp (p2 f g) m = w → m = lift f g u w h

/-- Def. 5.2.2: a locally Cartesian closed category has finite limits
    (a terminal object and pullbacks) and every slice `C/a` is Cartesian closed. -/
structure SliceLCC (C : Cat.{u}) where
  cart : Cartesian C
  pbs : Pullbacks C
  sliceCCC : (a : C.Obj) → CCC (Slice C a)

/-- Def. 5.2.4: a `C`-indexed category.  The functoriality equations
    `(1_a)^* = 1` and `(g f)^* = f^* g^*` hold strictly (on objects with `=`,
    on arrows with `HEq` because the arrow types depend on the objects). -/
structure IndexedCat (C : Cat.{u}) where
  fib : C.Obj → Cat.{u'}
  reindex : {a b : C.Obj} → C.Hom a b → Functor (fib b) (fib a)
  reindex_id_obj : ∀ (a : C.Obj) (X : (fib a).Obj), (reindex (C.id a)).obj X = X
  reindex_id_map : ∀ (a : C.Obj) {X Y : (fib a).Obj} (h : (fib a).Hom X Y),
    HEq ((reindex (C.id a)).map h) h
  reindex_comp_obj : ∀ {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b) (X : (fib c).Obj),
    (reindex (C.comp g f)).obj X = (reindex f).obj ((reindex g).obj X)
  reindex_comp_map : ∀ {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b)
    {X Y : (fib c).Obj} (h : (fib c).Hom X Y),
    HEq ((reindex (C.comp g f)).map h) ((reindex f).map ((reindex g).map h))

/-! ## Transport of Cartesian closed structure along `F : C → D` fully
    faithful and essentially surjective (used for Thm. 5.3.3) -/

/-- `F` is fully faithful: `F : hom(X, Y) → hom(F X, F Y)` is a bijection. -/
structure FullyFaithful {C : Cat.{u}} {D : Cat.{u'}} (F : Functor C D) where
  pre : {X Y : C.Obj} → D.Hom (F.obj X) (F.obj Y) → C.Hom X Y
  map_pre : ∀ {X Y : C.Obj} (g : D.Hom (F.obj X) (F.obj Y)), F.map (pre g) = g
  pre_map : ∀ {X Y : C.Obj} (f : C.Hom X Y), pre (F.map f) = f

/-- `F` is essentially surjective, with chosen preimages. -/
structure EssSurj {C : Cat.{u}} {D : Cat.{u'}} (F : Functor C D) where
  preObj : D.Obj → C.Obj
  iso : (B : D.Obj) → Iso D (F.obj (preObj B)) B

theorem FullyFaithful.map_inj {C : Cat.{u}} {D : Cat.{u'}} {F : Functor C D}
    (ff : FullyFaithful F) {X Y : C.Obj} {f f' : C.Hom X Y} (h : F.map f = F.map f') :
    f = f' := by
  rw [← ff.pre_map f, h, ff.pre_map]

theorem Iso.hom_inv_assoc {C : Cat.{u}} {a b c : C.Obj} (i : Iso C a b) (f : C.Hom c a) :
    C.comp i.inv (C.comp i.hom f) = f := by
  rw [C.assoc, i.hom_inv, C.id_comp]

theorem Iso.inv_hom_assoc {C : Cat.{u}} {a b c : C.Obj} (i : Iso C a b) (f : C.Hom c b) :
    C.comp i.hom (C.comp i.inv f) = f := by
  rw [C.assoc, i.inv_hom, C.id_comp]

namespace Cartesian

variable {C : Cat.{u}} (P : Cartesian C)

theorem pair_comp {q' q a b : C.Obj} (f : C.Hom q a) (g : C.Hom q b) (h : C.Hom q' q) :
    C.comp (P.pair f g) h = P.pair (C.comp f h) (C.comp g h) := by
  rw [P.pair_uniq (C.comp (P.pair f g) h), C.assoc, P.fst_pair, C.assoc, P.snd_pair]

theorem fst_pair_assoc {q' q a b : C.Obj} (f : C.Hom q a) (g : C.Hom q b) (h : C.Hom q' q) :
    C.comp P.fst (C.comp (P.pair f g) h) = C.comp f h := by
  rw [C.assoc, P.fst_pair]

theorem snd_pair_assoc {q' q a b : C.Obj} (f : C.Hom q a) (g : C.Hom q b) (h : C.Hom q' q) :
    C.comp P.snd (C.comp (P.pair f g) h) = C.comp g h := by
  rw [C.assoc, P.snd_pair]

theorem pair_eta {q a b : C.Obj} (h : C.Hom q (P.prod a b)) :
    P.pair (C.comp P.fst h) (C.comp P.snd h) = h := (P.pair_uniq h).symm

end Cartesian

namespace CCC

variable {C : Cat.{u}} (K : CCC C)

theorem ev_curry_comp {r q b c : C.Obj} (s : C.Hom (K.prod q b) c) (j : C.Hom r (K.prod q b)) :
    C.comp K.ev (K.pair (C.comp (K.curry s) (C.comp K.fst j)) (C.comp K.snd j)) = C.comp s j := by
  rw [C.assoc (K.curry s) K.fst j, ← K.pair_comp, C.assoc, K.ev_curry]

theorem curry_uniq' {q e b c : C.Obj} (a : C.Hom e (K.exp b c)) (g : C.Hom q e) :
    K.curry (C.comp K.ev (K.pair (C.comp a (C.comp g K.fst)) K.snd)) = C.comp a g := by
  rw [C.assoc]; exact K.curry_uniq _

end CCC

/-- If `F : C → D` is fully faithful and essentially surjective and `D` is
    Cartesian closed, then so is `C` (objects `X × Y := F⁻¹(F X × F Y)`,
    `Y^X := F⁻¹((F Y)^{F X})`, arrows transported along `F`). -/
def CCC.transport {C : Cat.{u}} {D : Cat.{u'}} {F : Functor C D} (ff : FullyFaithful F)
    (es : EssSurj F) (K : CCC D) : CCC C where
  term := es.preObj K.term
  toTerm X := ff.pre (D.comp (es.iso K.term).inv (K.toTerm (F.obj X)))
  toTerm_uniq {X} f := ff.map_inj (by
    rw [ff.map_pre, ← K.toTerm_uniq (D.comp (es.iso K.term).hom (F.map f)),
      Iso.hom_inv_assoc])
  prod X Y := es.preObj (K.prod (F.obj X) (F.obj Y))
  fst {X Y} := ff.pre (D.comp K.fst (es.iso (K.prod (F.obj X) (F.obj Y))).hom)
  snd {X Y} := ff.pre (D.comp K.snd (es.iso (K.prod (F.obj X) (F.obj Y))).hom)
  pair {Q X Y} f g := ff.pre (D.comp (es.iso (K.prod (F.obj X) (F.obj Y))).inv
    (K.pair (F.map f) (F.map g)))
  fst_pair f g := ff.map_inj (by
    rw [F.map_comp, ff.map_pre, ff.map_pre, D.assoc', Iso.inv_hom_assoc, K.fst_pair])
  snd_pair f g := ff.map_inj (by
    rw [F.map_comp, ff.map_pre, ff.map_pre, D.assoc', Iso.inv_hom_assoc, K.snd_pair])
  pair_uniq h := ff.map_inj (by
    simp only [ff.map_pre, F.map_comp, D.assoc', K.pair_eta, Iso.hom_inv_assoc])
  exp X Y := es.preObj (K.exp (F.obj X) (F.obj Y))
  ev {X Y} := ff.pre (D.comp K.ev (D.comp
    (K.pair (D.comp (es.iso (K.exp (F.obj X) (F.obj Y))).hom K.fst) K.snd)
    (es.iso (K.prod (F.obj (es.preObj (K.exp (F.obj X) (F.obj Y)))) (F.obj X))).hom))
  curry {Q X Y} t := ff.pre (D.comp (es.iso (K.exp (F.obj X) (F.obj Y))).inv
    (K.curry (D.comp (F.map t) (es.iso (K.prod (F.obj Q) (F.obj X))).inv)))
  ev_curry {Q X Y} t := ff.map_inj (by
    simp only [ff.map_pre, F.map_comp, D.assoc', Iso.inv_hom_assoc, K.pair_comp,
      K.fst_pair, K.snd_pair, K.ev_curry_comp, Iso.hom_inv, D.comp_id])
  curry_uniq {Q X Y} g := ff.map_inj (by
    simp only [ff.map_pre, F.map_comp, D.assoc', Iso.inv_hom_assoc, K.pair_comp,
      K.fst_pair, K.snd_pair, Iso.inv_hom, D.comp_id, K.curry_uniq',
      Iso.hom_inv_assoc])


/-! ## LCC categories in universal-property form -/

namespace Cat

variable (C : Cat.{u})

/-- `T` is terminal. -/
@[expose] def IsTerminal (T : C.Obj) : Prop :=
  ∀ X : C.Obj, ∃ f : C.Hom X T, ∀ g : C.Hom X T, g = f

/-- The square `f ∘ p1 = g ∘ p2` is a pullback (existence and uniqueness of the
    mediating arrow). -/
@[expose] def IsPullback {X Y Z P : C.Obj} (f : C.Hom X Z) (g : C.Hom Y Z) (p1 : C.Hom P X)
    (p2 : C.Hom P Y) : Prop :=
  C.comp f p1 = C.comp g p2 ∧
  ∀ (Q : C.Obj) (q1 : C.Hom Q X) (q2 : C.Hom Q Y), C.comp f q1 = C.comp g q2 →
    ∃ m : C.Hom Q P, (C.comp p1 m = q1 ∧ C.comp p2 m = q2) ∧
      ∀ m' : C.Hom Q P, C.comp p1 m' = q1 → C.comp p2 m' = q2 → m' = m

/-- `(P, pi) = Π_f(E, e)` for `f : X → Y`, `e : E → X`, with counit
    `ev : f^*(P) → E` over `X`, where `f^*(P)` is the pullback `(Q, q1, q2)`.
    Universal property: for every `(R, r)` over `Y`, every pullback
    `(S, s1, s2)` of `r` along `f` and every `h : S → E` over `X`, there is a
    unique `k : R → P` over `Y` with `ev ∘ f^*(k) = h` (`f^*(k)` is any arrow
    `m : S → Q` with `q1 ∘ m = s1` and `q2 ∘ m = k ∘ s2`). -/
@[expose] def IsDepProd {X Y E P Q : C.Obj} (f : C.Hom X Y) (e : C.Hom E X) (pi : C.Hom P Y)
    (q1 : C.Hom Q X) (q2 : C.Hom Q P) (ev : C.Hom Q E) : Prop :=
  C.IsPullback f pi q1 q2 ∧ C.comp e ev = q1 ∧
  ∀ (R : C.Obj) (r : C.Hom R Y) (S : C.Obj) (s1 : C.Hom S X) (s2 : C.Hom S R),
    C.IsPullback f r s1 s2 → ∀ h : C.Hom S E, C.comp e h = s1 →
    ∃ k : C.Hom R P, (C.comp pi k = r ∧
        ∀ m : C.Hom S Q, C.comp q1 m = s1 → C.comp q2 m = C.comp k s2 → C.comp ev m = h) ∧
      ∀ k' : C.Hom R P, C.comp pi k' = r →
        (∀ m : C.Hom S Q, C.comp q1 m = s1 → C.comp q2 m = C.comp k' s2 → C.comp ev m = h) →
        k' = k

variable {C}

/-- Replacing the leg `p2 : P → Y'` by `j ∘ p2` along an isomorphism
    `j : Y' ≅ Y` with `g ∘ j = g'` preserves pullbacks. -/
theorem IsPullback.comp_iso {X Y Y' Z P : C.Obj} {f : C.Hom X Z} {g : C.Hom Y Z}
    {g' : C.Hom Y' Z} {p1 : C.Hom P X} {p2 : C.Hom P Y'} (j : C.Hom Y' Y) (i : C.Hom Y Y')
    (hji : C.comp j i = C.id Y) (hij : C.comp i j = C.id Y') (hg : C.comp g j = g')
    (H : C.IsPullback f g' p1 p2) : C.IsPullback f g p1 (C.comp j p2) := by
  obtain ⟨hc, hu⟩ := H
  refine ⟨by rw [hc, ← hg, C.assoc], ?_⟩
  intro Q q1 q2 hq
  have hq' : C.comp f q1 = C.comp g' (C.comp i q2) := by
    rw [hq, ← hg, ← C.assoc, C.assoc j i q2, hji, C.id_comp]
  obtain ⟨m, ⟨h1, h2⟩, hm⟩ := hu Q q1 (C.comp i q2) hq'
  refine ⟨m, ⟨h1, by rw [← C.assoc, h2, C.assoc, hji, C.id_comp]⟩, ?_⟩
  intro m' h1' h2'
  apply hm m' h1'
  rw [← h2', C.assoc i, C.assoc i, hij, C.id_comp]

/-- Two pullbacks of the same cospan are isomorphic, compatibly with the legs. -/
theorem IsPullback.unique_iso {X Y Z P P' : C.Obj} {f : C.Hom X Z} {g : C.Hom Y Z}
    {p1 : C.Hom P X} {p2 : C.Hom P Y} {p1' : C.Hom P' X} {p2' : C.Hom P' Y}
    (H : C.IsPullback f g p1 p2) (H' : C.IsPullback f g p1' p2') :
    ∃ m : C.Hom P P', ∃ n : C.Hom P' P, C.comp p1' m = p1 ∧ C.comp p2' m = p2 ∧
      C.comp n m = C.id P ∧ C.comp m n = C.id P' := by
  obtain ⟨m, ⟨hm1, hm2⟩, -⟩ := H'.2 P p1 p2 H.1
  obtain ⟨n, ⟨hn1, hn2⟩, -⟩ := H.2 P' p1' p2' H'.1
  refine ⟨m, n, hm1, hm2, ?_, ?_⟩
  · obtain ⟨c, -, hc⟩ := H.2 P p1 p2 H.1
    rw [hc (C.comp n m) (by rw [C.assoc, hn1, hm1]) (by rw [C.assoc, hn2, hm2]),
      hc (C.id P) (C.comp_id _) (C.comp_id _)]
  · obtain ⟨c, -, hc⟩ := H'.2 P' p1' p2' H'.1
    rw [hc (C.comp m n) (by rw [C.assoc, hm1, hn1]) (by rw [C.assoc, hm2, hn2]),
      hc (C.id P') (C.comp_id _) (C.comp_id _)]

/-- Precomposing both legs with an isomorphism of apexes preserves pullbacks. -/
theorem IsPullback.of_iso_apex {X Y Z P P' : C.Obj} {f : C.Hom X Z} {g : C.Hom Y Z}
    {p1' : C.Hom P' X} {p2' : C.Hom P' Y} (H' : C.IsPullback f g p1' p2') (m : C.Hom P P')
    (n : C.Hom P' P) (hnm : C.comp n m = C.id P) (hmn : C.comp m n = C.id P') :
    C.IsPullback f g (C.comp p1' m) (C.comp p2' m) := by
  refine ⟨by rw [C.assoc, H'.1, ← C.assoc], ?_⟩
  intro Q q1 q2 hq
  obtain ⟨m0, ⟨h1, h2⟩, hm0⟩ := H'.2 Q q1 q2 hq
  refine ⟨C.comp n m0, ⟨?_, ?_⟩, ?_⟩
  · rw [← C.assoc, C.assoc m n m0, hmn, C.id_comp, h1]
  · rw [← C.assoc, C.assoc m n m0, hmn, C.id_comp, h2]
  · intro m' h1' h2'
    have := hm0 (C.comp m m') (by rw [C.assoc, h1']) (by rw [C.assoc, h2'])
    rw [← this, C.assoc, hnm, C.id_comp]

/-- The square `f ∘ 1 = 1 ∘ f` is a pullback. -/
theorem isPullback_id {X Y : C.Obj} (f : C.Hom X Y) : C.IsPullback f (C.id Y) (C.id X) f := by
  refine ⟨by rw [C.comp_id, C.id_comp], fun Q q1 q2 hq => ⟨q1, ⟨C.id_comp q1, ?_⟩, ?_⟩⟩
  · rw [hq, C.id_comp]
  · intro m' h1 _; rw [← h1, C.id_comp]

/-- Dependent products are invariant under isomorphism: if `(P', Q', ...)` is a
    dependent product of `e` along `f` and `k : P ≅ P'` (over `Y`),
    `m : Q ≅ Q'` are compatible with the legs and the counits, then
    `(P, Q, ...)` is a dependent product too. -/
theorem IsDepProd.of_iso {X Y E P P' Q Q' : C.Obj} {f : C.Hom X Y} {e : C.Hom E X}
    {pi : C.Hom P Y} {q1 : C.Hom Q X} {q2 : C.Hom Q P} {ev : C.Hom Q E}
    {pi' : C.Hom P' Y} {q1' : C.Hom Q' X} {q2' : C.Hom Q' P'} {ev' : C.Hom Q' E}
    (H' : C.IsDepProd f e pi' q1' q2' ev') (k : C.Hom P P') (kinv : C.Hom P' P)
    (hk1 : C.comp kinv k = C.id P) (hk2 : C.comp k kinv = C.id P') (hpi : C.comp pi' k = pi)
    (m : C.Hom Q Q') (minv : C.Hom Q' Q) (hm1 : C.comp minv m = C.id Q)
    (hm2 : C.comp m minv = C.id Q') (hq1 : C.comp q1' m = q1)
    (hq2 : C.comp q2' m = C.comp k q2) (hev : C.comp ev' m = ev) :
    C.IsDepProd f e pi q1 q2 ev := by
  obtain ⟨Hpb', Hev', Hu'⟩ := H'
  -- derived equations for the inverses
  have hpi' : C.comp pi kinv = pi' := by rw [← hpi, ← C.assoc, hk2, C.comp_id]
  have hq1' : C.comp q1 minv = q1' := by rw [← hq1, ← C.assoc, hm2, C.comp_id]
  have hq2' : C.comp q2 minv = C.comp kinv q2' :=
    calc C.comp q2 minv = C.comp (C.comp (C.comp kinv k) q2) minv := by rw [hk1, C.id_comp]
      _ = C.comp kinv q2' := by
        rw [← C.assoc kinv k q2, ← hq2, C.assoc', C.assoc', hm2, C.comp_id]
  have hev' : C.comp ev minv = ev' := by rw [← hev, ← C.assoc, hm2, C.comp_id]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := IsPullback.of_iso_apex Hpb' m minv hm1 hm2
    rw [hq1, hq2] at h1
    have h2 := IsPullback.comp_iso kinv k hk1 hk2 hpi' h1
    rw [C.assoc, hk1, C.id_comp] at h2
    exact h2
  · rw [← hev, C.assoc, Hev', hq1]
  · intro R r S s1 s2 hS h hh
    obtain ⟨k0, ⟨hk0a, hk0b⟩, hk0u⟩ := Hu' R r S s1 s2 hS h hh
    refine ⟨C.comp kinv k0, ⟨by rw [C.assoc, hpi', hk0a], ?_⟩, ?_⟩
    · intro m0 h1 h2
      have := hk0b (C.comp m m0) (by rw [C.assoc, hq1, h1])
        (by rw [C.assoc, hq2, ← C.assoc k, h2, C.assoc k, C.assoc k, hk2, C.id_comp])
      rw [← this, C.assoc, hev]
    · intro k'' hk''1 hk''2
      have := hk0u (C.comp k k'') (by rw [C.assoc, hpi, hk''1]) (fun m' h1 h2 => by
        have := hk''2 (C.comp minv m') (by rw [C.assoc, hq1', h1])
          (by rw [C.assoc, hq2', ← C.assoc kinv, h2, C.assoc kinv, C.assoc kinv, hk1, C.id_comp])
        rw [← this, C.assoc, hev'])
      rw [← this, C.assoc, hk1, C.id_comp]

/-- Two dependent products of `e` along `f` are isomorphic, compatibly with the
    projections, the pullback legs and the counits. -/
theorem IsDepProd.unique_iso {X Y E P P' Q Q' : C.Obj} {f : C.Hom X Y} {e : C.Hom E X}
    {pi : C.Hom P Y} {q1 : C.Hom Q X} {q2 : C.Hom Q P} {ev : C.Hom Q E}
    {pi' : C.Hom P' Y} {q1' : C.Hom Q' X} {q2' : C.Hom Q' P'} {ev' : C.Hom Q' E}
    (H : C.IsDepProd f e pi q1 q2 ev) (H' : C.IsDepProd f e pi' q1' q2' ev') :
    ∃ (k : C.Hom P P') (kinv : C.Hom P' P) (m : C.Hom Q Q') (minv : C.Hom Q' Q),
      C.comp kinv k = C.id P ∧ C.comp k kinv = C.id P' ∧ C.comp pi' k = pi ∧
      C.comp minv m = C.id Q ∧ C.comp m minv = C.id Q' ∧ C.comp q1' m = q1 ∧
      C.comp q2' m = C.comp k q2 ∧ C.comp ev' m = ev := by
  obtain ⟨Hpb, Hev, Hu⟩ := H
  obtain ⟨Hpb', Hev', Hu'⟩ := H'
  obtain ⟨k, ⟨hk_pi, hk_ev⟩, -⟩ := Hu' P pi Q q1 q2 Hpb ev Hev
  obtain ⟨kinv, ⟨hki_pi, hki_ev⟩, -⟩ := Hu P' pi' Q' q1' q2' Hpb' ev' Hev'
  obtain ⟨m, ⟨hm_1, hm_2⟩, -⟩ := Hpb'.2 Q q1 (C.comp k q2) (by rw [Hpb.1, ← hk_pi, C.assoc])
  obtain ⟨minv, ⟨hmi_1, hmi_2⟩, -⟩ :=
    Hpb.2 Q' q1' (C.comp kinv q2') (by rw [Hpb'.1, ← hki_pi, C.assoc])
  have hev_m : C.comp ev' m = ev := hk_ev m hm_1 hm_2
  have hev_mi : C.comp ev minv = ev' := hki_ev minv hmi_1 hmi_2
  -- `kinv ∘ k = 1`, by the uniqueness clause of `Π` for `(P, pi)`
  have hk1 : C.comp kinv k = C.id P := by
    obtain ⟨c, -, hcu⟩ := Hu P pi Q q1 q2 Hpb ev Hev
    have hid := hcu (C.id P) (C.comp_id _) (fun m0 h1 h2 => by
      obtain ⟨d, -, hdu⟩ := Hpb.2 Q q1 q2 Hpb.1
      rw [hdu m0 h1 (by rw [h2, C.id_comp]), ← hdu (C.id Q) (C.comp_id _) (C.comp_id _),
        C.comp_id])
    have hkk := hcu (C.comp kinv k) (by rw [C.assoc, hki_pi, hk_pi]) (fun m0 h1 h2 => by
      obtain ⟨d, -, hdu⟩ := Hpb.2 Q q1 (C.comp (C.comp kinv k) q2)
        (by rw [Hpb.1, C.assoc pi (C.comp kinv k) q2, C.assoc pi kinv k, hki_pi, hk_pi])
      have e1 := hdu m0 h1 h2
      have e2 := hdu (C.comp minv m) (by rw [C.assoc, hmi_1, hm_1])
        (by rw [C.assoc, hmi_2, ← C.assoc, hm_2, C.assoc])
      rw [e1, ← e2, C.assoc, hev_mi, hev_m])
    rw [hkk, hid]
  have hk2 : C.comp k kinv = C.id P' := by
    obtain ⟨c, -, hcu⟩ := Hu' P' pi' Q' q1' q2' Hpb' ev' Hev'
    have hid := hcu (C.id P') (C.comp_id _) (fun m0 h1 h2 => by
      obtain ⟨d, -, hdu⟩ := Hpb'.2 Q' q1' q2' Hpb'.1
      rw [hdu m0 h1 (by rw [h2, C.id_comp]), ← hdu (C.id Q') (C.comp_id _) (C.comp_id _),
        C.comp_id])
    have hkk := hcu (C.comp k kinv) (by rw [C.assoc, hk_pi, hki_pi]) (fun m0 h1 h2 => by
      obtain ⟨d, -, hdu⟩ := Hpb'.2 Q' q1' (C.comp (C.comp k kinv) q2')
        (by rw [Hpb'.1, C.assoc pi' (C.comp k kinv) q2', C.assoc pi' k kinv, hk_pi, hki_pi])
      have e1 := hdu m0 h1 h2
      have e2 := hdu (C.comp m minv) (by rw [C.assoc, hm_1, hmi_1])
        (by rw [C.assoc, hm_2, ← C.assoc, hmi_2, C.assoc])
      rw [e1, ← e2, C.assoc, hev_m, hev_mi])
    rw [hkk, hid]
  have hm1 : C.comp minv m = C.id Q := by
    obtain ⟨d, -, hdu⟩ := Hpb.2 Q q1 q2 Hpb.1
    rw [hdu (C.comp minv m) (by rw [C.assoc, hmi_1, hm_1])
        (by rw [C.assoc, hmi_2, ← C.assoc, hm_2, C.assoc, hk1, C.id_comp]),
      ← hdu (C.id Q) (C.comp_id _) (C.comp_id _)]
  have hm2 : C.comp m minv = C.id Q' := by
    obtain ⟨d, -, hdu⟩ := Hpb'.2 Q' q1' q2' Hpb'.1
    rw [hdu (C.comp m minv) (by rw [C.assoc, hm_1, hmi_1])
        (by rw [C.assoc, hm_2, ← C.assoc, hmi_2, C.assoc, hk2, C.id_comp]),
      ← hdu (C.id Q') (C.comp_id _) (C.comp_id _)]
  exact ⟨k, kinv, m, minv, hk1, hk2, hk_pi, hm1, hm2, hm_1, hm_2, hev_m⟩

end Cat

/-- An LCC structure on a category `cat`: a chosen terminal object, chosen
    pullbacks and chosen dependent products `Π_f`, each with its universal
    property. -/
structure LCCStr (cat : Cat.{u}) where
  term : cat.Obj
  term_is : cat.IsTerminal term
  pb : {X Y Z : cat.Obj} → cat.Hom X Z → cat.Hom Y Z → cat.Obj
  pb1 : {X Y Z : cat.Obj} → (f : cat.Hom X Z) → (g : cat.Hom Y Z) → cat.Hom (pb f g) X
  pb2 : {X Y Z : cat.Obj} → (f : cat.Hom X Z) → (g : cat.Hom Y Z) → cat.Hom (pb f g) Y
  pb_is : ∀ {X Y Z : cat.Obj} (f : cat.Hom X Z) (g : cat.Hom Y Z),
    cat.IsPullback f g (pb1 f g) (pb2 f g)
  /-- `Π_f(e)` -/
  dprod : {X Y E : cat.Obj} → cat.Hom X Y → cat.Hom E X → cat.Obj
  dprodHom : {X Y E : cat.Obj} → (f : cat.Hom X Y) → (e : cat.Hom E X) → cat.Hom (dprod f e) Y
  /-- the pullback `f^*(Π_f e)` used by the counit, with its two legs -/
  dpb : {X Y E : cat.Obj} → cat.Hom X Y → cat.Hom E X → cat.Obj
  dpb1 : {X Y E : cat.Obj} → (f : cat.Hom X Y) → (e : cat.Hom E X) → cat.Hom (dpb f e) X
  dpb2 : {X Y E : cat.Obj} → (f : cat.Hom X Y) → (e : cat.Hom E X) → cat.Hom (dpb f e) (dprod f e)
  /-- the counit `ev : f^*(Π_f e) → E` -/
  dev : {X Y E : cat.Obj} → (f : cat.Hom X Y) → (e : cat.Hom E X) → cat.Hom (dpb f e) E
  dprod_is : ∀ {X Y E : cat.Obj} (f : cat.Hom X Y) (e : cat.Hom E X),
    cat.IsDepProd f e (dprodHom f e) (dpb1 f e) (dpb2 f e) (dev f e)

/-- A locally Cartesian closed category: a category with an LCC structure. -/
structure LCC where
  cat : Cat.{u}
  str : LCCStr cat

namespace LCC

variable (C : LCC.{u})

@[expose, reducible] def term : C.cat.Obj := C.str.term
theorem term_is : C.cat.IsTerminal C.term := C.str.term_is
@[expose, reducible] def pb {X Y Z : C.cat.Obj} (f : C.cat.Hom X Z) (g : C.cat.Hom Y Z) :
    C.cat.Obj :=
  C.str.pb f g
@[expose, reducible] def pb1 {X Y Z : C.cat.Obj} (f : C.cat.Hom X Z) (g : C.cat.Hom Y Z) :
    C.cat.Hom (C.pb f g) X := C.str.pb1 f g
@[expose, reducible] def pb2 {X Y Z : C.cat.Obj} (f : C.cat.Hom X Z) (g : C.cat.Hom Y Z) :
    C.cat.Hom (C.pb f g) Y := C.str.pb2 f g
theorem pb_is {X Y Z : C.cat.Obj} (f : C.cat.Hom X Z) (g : C.cat.Hom Y Z) :
    C.cat.IsPullback f g (C.pb1 f g) (C.pb2 f g) := C.str.pb_is f g
@[expose, reducible] def dprod {X Y E : C.cat.Obj} (f : C.cat.Hom X Y) (e : C.cat.Hom E X) :
    C.cat.Obj :=
  C.str.dprod f e
@[expose, reducible] def dprodHom {X Y E : C.cat.Obj} (f : C.cat.Hom X Y) (e : C.cat.Hom E X) :
    C.cat.Hom (C.dprod f e) Y := C.str.dprodHom f e
@[expose, reducible] def dpb {X Y E : C.cat.Obj} (f : C.cat.Hom X Y) (e : C.cat.Hom E X) :
    C.cat.Obj :=
  C.str.dpb f e
@[expose, reducible] def dpb1 {X Y E : C.cat.Obj} (f : C.cat.Hom X Y) (e : C.cat.Hom E X) :
    C.cat.Hom (C.dpb f e) X := C.str.dpb1 f e
@[expose, reducible] def dpb2 {X Y E : C.cat.Obj} (f : C.cat.Hom X Y) (e : C.cat.Hom E X) :
    C.cat.Hom (C.dpb f e) (C.dprod f e) := C.str.dpb2 f e
@[expose, reducible] def dev {X Y E : C.cat.Obj} (f : C.cat.Hom X Y) (e : C.cat.Hom E X) :
    C.cat.Hom (C.dpb f e) E := C.str.dev f e
theorem dprod_is {X Y E : C.cat.Obj} (f : C.cat.Hom X Y) (e : C.cat.Hom E X) :
    C.cat.IsDepProd f e (C.dprodHom f e) (C.dpb1 f e) (C.dpb2 f e) (C.dev f e) :=
  C.str.dprod_is f e

end LCC

/-- Def. 5.2.3: an LCC functor: a functor that sends the chosen terminal
    object, the chosen pullbacks and the chosen dependent products to
    terminal objects, pullbacks and dependent products. -/
structure LCCFun (C : LCC.{u}) (D : LCC.{u'}) where
  obj : C.cat.Obj → D.cat.Obj
  map : {X Y : C.cat.Obj} → C.cat.Hom X Y → D.cat.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.cat.id X) = D.cat.id (obj X)
  map_comp : ∀ {X Y Z : C.cat.Obj} (g : C.cat.Hom Y Z) (f : C.cat.Hom X Y),
    map (C.cat.comp g f) = D.cat.comp (map g) (map f)
  pres_term : D.cat.IsTerminal (obj C.term)
  pres_pb : ∀ {X Y Z : C.cat.Obj} (f : C.cat.Hom X Z) (g : C.cat.Hom Y Z),
    D.cat.IsPullback (map f) (map g) (map (C.pb1 f g)) (map (C.pb2 f g))
  pres_dprod : ∀ {X Y E : C.cat.Obj} (f : C.cat.Hom X Y) (e : C.cat.Hom E X),
    D.cat.IsDepProd (map f) (map e) (map (C.dprodHom f e)) (map (C.dpb1 f e))
      (map (C.dpb2 f e)) (map (C.dev f e))

/-- An LCC functor preserves *every* pullback square, not only the chosen ones. -/
theorem LCCFun.pres_pb_all {C : LCC.{u}} {D : LCC.{u'}} (F : LCCFun C D)
    {X Y Z P : C.cat.Obj} {f : C.cat.Hom X Z} {g : C.cat.Hom Y Z} {p1 : C.cat.Hom P X}
    {p2 : C.cat.Hom P Y} (H : C.cat.IsPullback f g p1 p2) :
    D.cat.IsPullback (F.map f) (F.map g) (F.map p1) (F.map p2) := by
  obtain ⟨m, n, h1, h2, hnm, hmn⟩ := Cat.IsPullback.unique_iso H (C.pb_is f g)
  have := Cat.IsPullback.of_iso_apex (F.pres_pb f g) (F.map m) (F.map n)
    (by rw [← F.map_comp, hnm, F.map_id]) (by rw [← F.map_comp, hmn, F.map_id])
  rw [← F.map_comp, ← F.map_comp, h1, h2] at this
  exact this

/-- An LCC functor preserves every terminal object. -/
theorem LCCFun.pres_term_all {C : LCC.{u}} {D : LCC.{u'}} (F : LCCFun C D) {T : C.cat.Obj}
    (H : C.cat.IsTerminal T) : D.cat.IsTerminal (F.obj T) := by
  obtain ⟨u0, hu0⟩ := C.term_is T
  obtain ⟨v0, hv0⟩ := H C.term
  have hvu : C.cat.comp v0 u0 = C.cat.id T := by
    obtain ⟨c, hc⟩ := H T; rw [hc (C.cat.comp v0 u0), hc (C.cat.id T)]
  intro Y
  obtain ⟨c, hc⟩ := F.pres_term Y
  refine ⟨D.cat.comp (F.map v0) c, fun g => ?_⟩
  rw [← hc (D.cat.comp (F.map u0) g), D.cat.assoc, ← F.map_comp, hvu, F.map_id, D.cat.id_comp]

/-- An LCC functor preserves every dependent product, not only the chosen ones. -/
theorem LCCFun.pres_dprod_all {C : LCC.{u}} {D : LCC.{u'}} (F : LCCFun C D)
    {X Y E P Q : C.cat.Obj} {f : C.cat.Hom X Y} {e : C.cat.Hom E X} {pi : C.cat.Hom P Y}
    {q1 : C.cat.Hom Q X} {q2 : C.cat.Hom Q P} {ev : C.cat.Hom Q E}
    (H : C.cat.IsDepProd f e pi q1 q2 ev) :
    D.cat.IsDepProd (F.map f) (F.map e) (F.map pi) (F.map q1) (F.map q2) (F.map ev) := by
  obtain ⟨k, kinv, m, minv, hk1, hk2, hpi, hm1, hm2, hq1, hq2, hev⟩ :=
    Cat.IsDepProd.unique_iso H (C.dprod_is f e)
  exact Cat.IsDepProd.of_iso (F.pres_dprod f e) (F.map k) (F.map kinv)
    (by rw [← F.map_comp, hk1, F.map_id]) (by rw [← F.map_comp, hk2, F.map_id])
    (by rw [← F.map_comp, hpi]) (F.map m) (F.map minv)
    (by rw [← F.map_comp, hm1, F.map_id]) (by rw [← F.map_comp, hm2, F.map_id])
    (by rw [← F.map_comp, hq1]) (by rw [← F.map_comp, hq2, F.map_comp])
    (by rw [← F.map_comp, hev])

/-- The identity LCC functor. -/
def LCCFun.id (C : LCC.{u}) : LCCFun C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  pres_term := C.term_is
  pres_pb f g := C.pb_is f g
  pres_dprod f e := C.dprod_is f e

/-- Composition `G ∘ F` of LCC functors. -/
@[expose] def LCCFun.comp {C : LCC.{u}} {D : LCC.{u'}} {E : LCC.{w₁}} (G : LCCFun D E)
    (F : LCCFun C D) : LCCFun C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]
  pres_term := G.pres_term_all F.pres_term
  pres_pb f g := G.pres_pb_all (F.pres_pb f g)
  pres_dprod f e := G.pres_dprod_all (F.pres_dprod f e)


/-! ## Martin-Löf theories (Def. 5.1.1-5.1.3) -/

/-- An (extensional) Martin-Löf theory in HOAS form.  Every field is a
    formation, introduction, elimination or equality rule of Def. 5.1.1-5.1.3. -/
structure Theory where
  /-- closed types -/
  Ty : Type u
  /-- closed terms of a closed type -/
  Tm : Ty → Type u
  -- Rule 1: the unit type.
  Unit : Ty
  star : Tm Unit
  unit_eta : ∀ t : Tm Unit, t = star
  -- Rule 4: dependent products `Π x^A. B(x)`.
  Pi : (A : Ty) → (Tm A → Ty) → Ty
  lam : {A : Ty} → {B : Tm A → Ty} → ((x : Tm A) → Tm (B x)) → Tm (Pi A B)
  app : {A : Ty} → {B : Tm A → Ty} → Tm (Pi A B) → (x : Tm A) → Tm (B x)
  beta : ∀ {A : Ty} {B : Tm A → Ty} (t : (x : Tm A) → Tm (B x)) (a : Tm A),
    app (lam t) a = t a
  eta : ∀ {A : Ty} {B : Tm A → Ty} (f : Tm (Pi A B)), lam (fun x => app f x) = f
  -- Rule 5: dependent sums `Σ x^A. B(x)` with projections `π`, `π'`.
  Sigma : (A : Ty) → (Tm A → Ty) → Ty
  pair : {A : Ty} → {B : Tm A → Ty} → (a : Tm A) → Tm (B a) → Tm (Sigma A B)
  fst : {A : Ty} → {B : Tm A → Ty} → Tm (Sigma A B) → Tm A
  snd : {A : Ty} → {B : Tm A → Ty} → (c : Tm (Sigma A B)) → Tm (B (fst c))
  fst_pair : ∀ {A : Ty} {B : Tm A → Ty} (a : Tm A) (b : Tm (B a)), fst (pair a b) = a
  snd_pair : ∀ {A : Ty} {B : Tm A → Ty} (a : Tm A) (b : Tm (B a)), HEq (snd (pair a b)) b
  sigma_eta : ∀ {A : Ty} {B : Tm A → Ty} (c : Tm (Sigma A B)), pair (fst c) (snd c) = c
  -- Rule 3/6: identity types `I(a, b)` with `r(a)` and the reflection rule.
  Id : {A : Ty} → Tm A → Tm A → Ty
  refl : {A : Ty} → (a : Tm A) → Tm (Id a a)
  reflect : ∀ {A : Ty} {a b : Tm A}, Tm (Id a b) → a = b
  id_uniq : ∀ {A : Ty} {a : Tm A} (p : Tm (Id a a)), p = refl a

namespace Theory

/-- The standard model: Lean's `Type` universe.  It satisfies every rule, so
    the theory `Theory` is consistent. -/
def stdModel : Theory.{1} where
  Ty := Type
  Tm A := ULift.{1} A
  Unit := PUnit
  star := ⟨PUnit.unit⟩
  unit_eta _ := rfl
  Pi A B := (x : A) → B ⟨x⟩
  lam t := ⟨fun x => (t ⟨x⟩).down⟩
  app f x := ⟨f.down x.down⟩
  beta _ _ := rfl
  eta _ := rfl
  Sigma A B := (x : A) × B ⟨x⟩
  pair a b := ⟨⟨a.down, b.down⟩⟩
  fst c := ⟨c.down.1⟩
  snd c := ⟨c.down.2⟩
  fst_pair _ _ := rfl
  snd_pair _ _ := HEq.rfl
  sigma_eta _ := rfl
  Id a b := PLift (a = b)
  refl _ := ⟨⟨rfl⟩⟩
  reflect p := p.down.down
  id_uniq _ := rfl

variable (M : Theory.{u})

/-- `A → B := Π x^A. B`. -/
abbrev Arr (A B : M.Ty) : M.Ty := M.Pi A (fun _ => B)

/-- `A × B := Σ x^A. B`. -/
abbrev Prod (A B : M.Ty) : M.Ty := M.Sigma A (fun _ => B)

variable {M}

@[simp] theorem app_lam {A : M.Ty} {B : M.Tm A → M.Ty} (t : (x : M.Tm A) → M.Tm (B x))
    (a : M.Tm A) : M.app (M.lam t) a = t a := M.beta t a

@[simp] theorem fst_pair' {A : M.Ty} {B : M.Tm A → M.Ty} (a : M.Tm A) (b : M.Tm (B a)) :
    M.fst (M.pair a b) = a := M.fst_pair a b

@[simp] theorem snd_pair_const {A C : M.Ty} (a : M.Tm A) (c : M.Tm C) :
    M.snd (B := fun _ => C) (M.pair a c) = c := eq_of_heq (M.snd_pair (B := fun _ => C) a c)

/-- Pointwise equal functions are equal (from eta). -/
theorem fun_ext {A : M.Ty} {B : M.Tm A → M.Ty} {f g : M.Tm (M.Pi A B)}
    (h : ∀ x, M.app f x = M.app g x) : f = g := by
  rw [← M.eta f, ← M.eta g]
  exact congrArg M.lam (funext h)

/-- Two inhabitants of an identity type are equal (reflection + `id_uniq`). -/
theorem id_subsingleton {A : M.Ty} {a b : M.Tm A} (p q : M.Tm (M.Id a b)) : p = q := by
  have h := M.reflect p
  subst h
  rw [M.id_uniq p, M.id_uniq q]

/-- An inhabitant of `I(a, b)` built from a judgmental equality `a = b`. -/
@[expose] def ofEq {A : M.Ty} {a b : M.Tm A} (h : a = b) : M.Tm (M.Id a b) := h ▸ M.refl a

theorem id_heq {A : M.Ty} {a b a' b' : M.Tm A} (p : M.Tm (M.Id a b)) (q : M.Tm (M.Id a' b'))
    (ha : a = a') (hb : b = b') : HEq p q := by
  subst ha; subst hb; exact heq_of_eq (id_subsingleton p q)

theorem pair_congr {A : M.Ty} {B : M.Tm A → M.Ty} {a a' : M.Tm A} {b : M.Tm (B a)}
    {b' : M.Tm (B a')} (ha : a = a') (hb : HEq b b') : M.pair a b = M.pair a' b' := by
  subst ha; cases hb; rfl

theorem sigma_ext {A : M.Ty} {B : M.Tm A → M.Ty} {c d : M.Tm (M.Sigma A B)}
    (h1 : M.fst c = M.fst d) (h2 : HEq (M.snd c) (M.snd d)) : c = d := by
  rw [← M.sigma_eta c, ← M.sigma_eta d]
  exact pair_congr h1 h2

theorem snd_heq_of_eq {A : M.Ty} {B : M.Tm A → M.Ty} {c d : M.Tm (M.Sigma A B)}
    (h : c = d) : HEq (M.snd c) (M.snd d) := by subst h; rfl

/-- `fst` of heterogeneously equal elements of `Σ y^B. D(y)` and `Σ y^B. D'(y)`. -/
theorem fst_eq_of_heq {B : M.Ty} {D D' : M.Tm B → M.Ty} (hD : D = D')
    {c : M.Tm (M.Sigma B D)} {c' : M.Tm (M.Sigma B D')} (h : HEq c c') :
    M.fst c = M.fst c' := by
  subst hD; cases h; rfl

theorem sigma_heq {B : M.Ty} {D D' : M.Tm B → M.Ty} (hD : D = D')
    {c : M.Tm (M.Sigma B D)} {c' : M.Tm (M.Sigma B D')}
    (h1 : M.fst c = M.fst c') (h2 : HEq (M.snd c) (M.snd c')) : HEq c c' := by
  subst hD; exact heq_of_eq (sigma_ext h1 h2)

/-- Elements of `Σ y^B. I(l, r(y))` are determined by their first component. -/
theorem sig_id_heq {A B : M.Ty} {l l' : M.Tm A} {r : M.Tm B → M.Tm A}
    {c : M.Tm (M.Sigma B (fun y => M.Id l (r y)))}
    {c' : M.Tm (M.Sigma B (fun y => M.Id l' (r y)))}
    (hl : l = l') (hy : M.fst c = M.fst c') : HEq c c' := by
  subst hl
  exact heq_of_eq (sigma_ext hy (id_heq _ _ rfl (congrArg r hy)))

theorem sig_id_ext {A B : M.Ty} {l : M.Tm A} {r : M.Tm B → M.Tm A}
    {c c' : M.Tm (M.Sigma B (fun y => M.Id l (r y)))} (hy : M.fst c = M.fst c') : c = c' :=
  eq_of_heq (sig_id_heq rfl hy)

/-- `π (π' ⟨a, b⟩) = π b` when the second component is itself a pair. -/
@[simp] theorem fst_snd_pair {A B : M.Ty} {D : M.Tm A → M.Tm B → M.Ty} (a : M.Tm A)
    (b : M.Tm (M.Sigma B (D a))) :
    M.fst (M.snd (B := fun x => M.Sigma B (D x)) (M.pair a b)) = M.fst b :=
  fst_eq_of_heq (congrArg D (M.fst_pair (B := fun x => M.Sigma B (D x)) a b))
    (M.snd_pair (B := fun x => M.Sigma B (D x)) a b)

/-- Same, for the second component `Σ y^B. I(F x, G y)` used by pullbacks and `Φ`. -/
@[simp] theorem fst_snd_pair_id {A B C : M.Ty} {F : M.Tm A → M.Tm C} {G : M.Tm B → M.Tm C}
    (a : M.Tm A) (b : M.Tm (M.Sigma B (fun y => M.Id (F a) (G y)))) :
    M.fst (M.snd (B := fun x => M.Sigma B (fun y => M.Id (F x) (G y))) (M.pair a b)) = M.fst b :=
  fst_snd_pair (D := fun x y => M.Id (F x) (G y)) a b

/-- The `J` eliminator of Def. 5.1.2(6) is derivable from reflection ... -/
@[expose] def J {A : M.Ty} (C : (x y : M.Tm A) → M.Tm (M.Id x y) → M.Ty)
    (d : (x : M.Tm A) → M.Tm (C x x (M.refl x))) {a b : M.Tm A}
    (p : M.Tm (M.Id a b)) : M.Tm (C a b p) := by
  have h := M.reflect p
  subst h
  exact tr (fun q => M.Tm (C a a q)) (M.id_uniq p).symm (d a)

/-- ... and satisfies its computation rule `σd[a, a, r(a)] = d` of Def. 5.1.3(6). -/
theorem J_refl {A : M.Ty} (C : (x y : M.Tm A) → M.Tm (M.Id x y) → M.Ty)
    (d : (x : M.Tm A) → M.Tm (C x x (M.refl x))) (a : M.Tm A) :
    J C d (M.refl a) = d a := rfl


end Theory

end Papers.bonilla_nadal_2021
