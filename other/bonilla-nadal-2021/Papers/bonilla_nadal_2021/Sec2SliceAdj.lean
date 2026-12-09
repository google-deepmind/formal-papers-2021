/-
Copyright (c) 2026 Pedro Bonilla Nadal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Papers.bonilla_nadal_2021.Sec2Base

/-!
# Master Thesis §5.2: Slice Adjunctions σ_b ⊣ ×_b ⊣ Π_b

Formalization of Chapter 5, Section 5.2 of Pedro Bonilla Nadal,
*"Dependent Typing through Closed Cartesian Categories"* (UAM, 2021).
-/

public section

universe u v u₁ v₁ u₂ v₂ u₃ v₃
namespace Papers.bonilla_nadal_2021.Sec2

/-!
# Section 5.2, lines 425–466: the forgetful functor `σ_b`, `σ_b ⊣ ×_b`, and `×_b ⊣ Π_b`

* Corollary 5.2.2.1: `σ_b : C/b → C` preserves and reflects colimits, equalizers, pullbacks
  and monomorphisms.
* Proposition 5.2.2: `σ_b ⊣ ×_b`.
* Proposition 5.2.3: for `C` Cartesian closed (with finite limits), `×_b` has a right
  adjoint `Π_b`.
* The converse remark: if every `×_b` has a right adjoint `Π_b`, then `C` has exponentials
  `a^b := Π_b (×_b a)`.

Note on colimits. Preservation of *all* colimits by `σ_b` needs a hypothesis on `C`: for the
discrete category `C` on two objects `b, b'`, the slice `C/b` is the terminal category, so
`id_b` is initial in `C/b`, but `b` is not initial in `C` (there is no arrow `b → b'`).
We therefore prove preservation in the two standard forms: (a) whenever the underlying
diagram has a colimit in `C` (`sliceForget_preservesColimit`), and (b) whenever `C` has
binary products (`sliceForget_preservesColimit_of_binProducts`, the situation of
Proposition 5.2.2, where `σ_b` is a left adjoint). Reflection of colimits, and preservation
and reflection of pullbacks, equalizers and monomorphisms, need no hypothesis.
-/

namespace SliceAdj

variable {C : Category.{u}} {b : C.Obj}

/-- The cocone with apex `b` over `σ_b ∘ F`, given by the structure maps of the objects
`F j ∈ C/b`. -/
@[expose] def baseCocone {J : Category.{u₁}} (F : Functor J (Slice C b)) :
    Cocone (F ⋙ sliceForget C b) where
  pt := b
  ι j := (F.obj j).hom
  w f := (F.map f).w

/-- A colimit cocone `d` of `σ_b ∘ F` in `C` lifts to a cocone of `F` in `C/b`: its apex is
`d.pt → b`, the arrow induced by `baseCocone F`. -/
@[expose] def liftCocone {J : Category.{u₁}} (F : Functor J (Slice C b))
    (d : Cocone (F ⋙ sliceForget C b)) (hd : IsColimit d) : Cocone F where
  pt := ⟨d.pt, hd.desc (baseCocone F)⟩
  ι j := ⟨d.ι j, hd.fac (baseCocone F) j⟩
  w f := SliceHom.ext (d.w f)

/-- The comparison `d.pt → σ_b (c.pt)` is a morphism of `C/b` from the lifted cocone. -/
theorem desc_mapCocone_w {J : Category.{u₁}} {F : Functor J (Slice C b)} (c : Cocone F)
    (d : Cocone (F ⋙ sliceForget C b)) (hd : IsColimit d) :
    hd.desc ((sliceForget C b).mapCocone c) ≫ c.pt.hom = hd.desc (baseCocone F) :=
  hd.uniq (baseCocone F) _ (fun j => by
    erw [← C.assoc, hd.fac]
    exact (c.ι j).w)

/-- The comparison `σ_b (c.pt) → d.pt → σ_b (c.pt)` is the identity, for `c` a colimit
in `C/b`. -/
theorem desc_comp_desc {J : Category.{u₁}} {F : Functor J (Slice C b)} (c : Cocone F)
    (hc : IsColimit c) (d : Cocone (F ⋙ sliceForget C b)) (hd : IsColimit d) :
    (hc.desc (liftCocone F d hd)).h ≫ hd.desc ((sliceForget C b).mapCocone c) =
      C.id c.pt.dom := by
  let v : (Slice C b).Hom (liftCocone F d hd).pt c.pt :=
    ⟨hd.desc ((sliceForget C b).mapCocone c), desc_mapCocone_w c d hd⟩
  have e1 : hc.desc (liftCocone F d hd) ≫ v = hc.desc c :=
    hc.uniq c _ (fun j => by
      erw [← (Slice C b).assoc, hc.fac]
      exact SliceHom.ext (hd.fac ((sliceForget C b).mapCocone c) j))
  have e2 : (Slice C b).id c.pt = hc.desc c :=
    hc.uniq c _ (fun j => (Slice C b).comp_id _)
  exact congrArg SliceHom.h (e1.trans e2.symm)

/-- For `C` with binary products: a cocone `s` of `σ_b ∘ F` in `C` gives the cocone
`(s.pt × b → b)` of `F` in `C/b`. -/
def prodCocone (P : BinProducts C) {J : Category.{u₁}} (F : Functor J (Slice C b))
    (s : Cocone (F ⋙ sliceForget C b)) : Cocone F where
  pt := ⟨P.prod s.pt b, P.snd⟩
  ι j := ⟨P.pair (s.ι j) (F.obj j).hom, P.pair_snd _ _⟩
  w {i j} f := SliceHom.ext (by
    show (F.map f).h ≫ P.pair (s.ι j) (F.obj j).hom = P.pair (s.ι i) (F.obj i).hom
    have e : (F.map f).h ≫ s.ι j = s.ι i := s.w f
    erw [P.pair_comp, e, (F.map f).w])

/-- An arrow `k : w → x.dom` of `C`, seen as a morphism `(w → b) → x` of `C/b`. -/
def homOf {x : (Slice C b).Obj} {w : C.Obj} (k : C.Hom w x.dom) :
    (Slice C b).Hom ⟨w, k ≫ x.hom⟩ x :=
  ⟨k, rfl⟩

/-- For a commutative square `p ≫ f = q ≫ g` in `C` over the cospan `σ_b f, σ_b g`, the
arrow `q` as a morphism `(w → b) → y` of `C/b`, where `w → b` is `p ≫ x.hom`. -/
def pbSnd {x y z : (Slice C b).Obj} {f : (Slice C b).Hom x z} {g : (Slice C b).Hom y z}
    {w : C.Obj} (p : C.Hom w x.dom) (q : C.Hom w y.dom) (h : p ≫ f.h = q ≫ g.h) :
    (Slice C b).Hom ⟨w, p ≫ x.hom⟩ y :=
  ⟨q, by
    show q ≫ y.hom = p ≫ x.hom
    erw [← g.w, ← C.assoc, ← h, C.assoc, f.w]⟩

/-- Functoriality of `(-) × a` in the first variable. -/
theorem map_comp_id (P : BinProducts C) {x y z : C.Obj} (a : C.Obj) (f : C.Hom x y)
    (g : C.Hom y z) : P.map (f ≫ g) (C.id a) = P.map f (C.id a) ≫ P.map g (C.id a) := by
  erw [← P.map_comp, C.id_comp]

end SliceAdj

open SliceAdj

section Cor5221

variable {C : Category.{u}} {b : C.Obj}

/-! ## Corollary 5.2.2.1 -/

/-- Corollary 5.2.2.1, colimits (preservation): if `c` is a colimit of `F` in `C/b` and the
underlying diagram `σ_b ∘ F` has a colimit `d` in `C`, then `σ_b c` is a colimit in `C`. -/
def sliceForget_preservesColimit {J : Category.{u₁}} {F : Functor J (Slice C b)}
    (c : Cocone F) (hc : IsColimit c) {d : Cocone (F ⋙ sliceForget C b)} (hd : IsColimit d) :
    IsColimit ((sliceForget C b).mapCocone c) where
  desc s := (hc.desc (liftCocone F d hd)).h ≫ hd.desc s
  fac s j := by
    show (c.ι j).h ≫ (hc.desc (liftCocone F d hd)).h ≫ hd.desc s = s.ι j
    erw [← C.assoc]
    have e : (c.ι j).h ≫ (hc.desc (liftCocone F d hd)).h = d.ι j :=
      congrArg SliceHom.h (hc.fac (liftCocone F d hd) j)
    erw [e]
    exact hd.fac s j
  uniq s m hm := by
    have e : hd.desc ((sliceForget C b).mapCocone c) ≫ m = hd.desc s :=
      hd.uniq s _ (fun j => by
        erw [← C.assoc, hd.fac]
        exact hm j)
    erw [← e, ← C.assoc, desc_comp_desc c hc d hd, C.id_comp]

/-- Corollary 5.2.2.1, colimits (preservation), for `C` with binary products (the setting of
Proposition 5.2.2): `σ_b` sends every colimit cocone of `C/b` to a colimit cocone of `C`. -/
def sliceForget_preservesColimit_of_binProducts (P : BinProducts C) {J : Category.{u₁}}
    {F : Functor J (Slice C b)} (c : Cocone F) (hc : IsColimit c) :
    IsColimit ((sliceForget C b).mapCocone c) where
  desc s := (hc.desc (prodCocone P F s)).h ≫ P.fst
  fac s j := by
    show (c.ι j).h ≫ (hc.desc (prodCocone P F s)).h ≫ P.fst = s.ι j
    erw [← C.assoc]
    have e : (c.ι j).h ≫ (hc.desc (prodCocone P F s)).h = P.pair (s.ι j) (F.obj j).hom :=
      congrArg SliceHom.h (hc.fac (prodCocone P F s) j)
    erw [e, P.pair_fst]
  uniq s m hm := by
    let mm : (Slice C b).Hom c.pt (prodCocone P F s).pt :=
      ⟨P.pair m c.pt.hom, P.pair_snd _ _⟩
    have e : mm = hc.desc (prodCocone P F s) :=
      hc.uniq _ mm (fun j => SliceHom.ext (by
        show (c.ι j).h ≫ P.pair m c.pt.hom = P.pair (s.ι j) (F.obj j).hom
        have e' : (c.ι j).h ≫ m = s.ι j := hm j
        erw [P.pair_comp, e', (c.ι j).w]))
    erw [← e]
    exact (P.pair_fst _ _).symm

/-- Corollary 5.2.2.1, colimits (reflection): if `σ_b c` is a colimit in `C`, then `c` is a
colimit in `C/b`. -/
def sliceForget_reflectsColimit {J : Category.{u₁}} {F : Functor J (Slice C b)}
    (c : Cocone F) (hc : IsColimit ((sliceForget C b).mapCocone c)) : IsColimit c where
  desc s := ⟨hc.desc ((sliceForget C b).mapCocone s), by
    have e1 : hc.desc ((sliceForget C b).mapCocone s) ≫ s.pt.hom = hc.desc (baseCocone F) :=
      hc.uniq (baseCocone F) _ (fun j => by
        erw [← C.assoc, hc.fac]
        exact (s.ι j).w)
    have e2 : c.pt.hom = hc.desc (baseCocone F) :=
      hc.uniq (baseCocone F) _ (fun j => (c.ι j).w)
    erw [e1, e2]⟩
  fac s j := SliceHom.ext (hc.fac ((sliceForget C b).mapCocone s) j)
  uniq s m hm := SliceHom.ext
    (hc.uniq ((sliceForget C b).mapCocone s) m.h (fun j => congrArg SliceHom.h (hm j)))

/-- Corollary 5.2.2.1, pullbacks (preservation). -/
def sliceForget_preservesPullback {x y z : (Slice C b).Obj} {f : (Slice C b).Hom x z}
    {g : (Slice C b).Hom y z} (c : PullbackCone f g) (hc : IsPullback c) :
    IsPullback ((sliceForget C b).mapPullbackCone c) where
  lift p q h := (hc.lift (homOf p) (pbSnd p q h) (SliceHom.ext h)).h
  lift_fst p q h := congrArg SliceHom.h (hc.lift_fst (homOf p) (pbSnd p q h) (SliceHom.ext h))
  lift_snd p q h := congrArg SliceHom.h (hc.lift_snd (homOf p) (pbSnd p q h) (SliceHom.ext h))
  uniq {w} p q h m hm1 hm2 := congrArg SliceHom.h
    (hc.uniq (homOf p) (pbSnd p q h) (SliceHom.ext h) (⟨m,
      ((congrArg (fun t => m ≫ t) c.fst.w).symm.trans (C.assoc m c.fst.h x.hom).symm).trans
        (congrArg (fun t => t ≫ x.hom) (hm1 : m ≫ c.fst.h = p))⟩ :
          (Slice C b).Hom ⟨w, p ≫ x.hom⟩ c.pt)
      (SliceHom.ext hm1) (SliceHom.ext hm2))

/-- Corollary 5.2.2.1, pullbacks (reflection). -/
def sliceForget_reflectsPullback {x y z : (Slice C b).Obj} {f : (Slice C b).Hom x z}
    {g : (Slice C b).Hom y z} (c : PullbackCone f g)
    (hc : IsPullback ((sliceForget C b).mapPullbackCone c)) : IsPullback c where
  lift {w} p q h := ⟨hc.lift p.h q.h (congrArg SliceHom.h h), by
    erw [← c.fst.w, ← C.assoc]
    have e : hc.lift p.h q.h (congrArg SliceHom.h h) ≫ c.fst.h = p.h :=
      hc.lift_fst p.h q.h (congrArg SliceHom.h h)
    erw [e, p.w]⟩
  lift_fst p q h := SliceHom.ext (hc.lift_fst p.h q.h (congrArg SliceHom.h h))
  lift_snd p q h := SliceHom.ext (hc.lift_snd p.h q.h (congrArg SliceHom.h h))
  uniq p q h m hm1 hm2 := SliceHom.ext
    (hc.uniq p.h q.h (congrArg SliceHom.h h) m.h (congrArg SliceHom.h hm1)
      (congrArg SliceHom.h hm2))

/-- Corollary 5.2.2.1, equalizers (preservation). -/
def sliceForget_preservesEqualizer {x y : (Slice C b).Obj} {f g : (Slice C b).Hom x y}
    (c : Fork f g) (hc : IsEqualizer c) : IsEqualizer ((sliceForget C b).mapFork c) where
  lift k hk := (hc.lift (homOf k) (SliceHom.ext hk)).h
  fac k hk := congrArg SliceHom.h (hc.fac (homOf k) (SliceHom.ext hk))
  uniq {w} k hk m hm := congrArg SliceHom.h
    (hc.uniq (homOf k) (SliceHom.ext hk) (⟨m,
      ((congrArg (fun t => m ≫ t) c.ι.w).symm.trans (C.assoc m c.ι.h x.hom).symm).trans
        (congrArg (fun t => t ≫ x.hom) (hm : m ≫ c.ι.h = k))⟩ :
          (Slice C b).Hom ⟨w, k ≫ x.hom⟩ c.pt)
      (SliceHom.ext hm))

/-- Corollary 5.2.2.1, equalizers (reflection). -/
def sliceForget_reflectsEqualizer {x y : (Slice C b).Obj} {f g : (Slice C b).Hom x y}
    (c : Fork f g) (hc : IsEqualizer ((sliceForget C b).mapFork c)) : IsEqualizer c where
  lift k hk := ⟨hc.lift k.h (congrArg SliceHom.h hk), by
    erw [← c.ι.w, ← C.assoc]
    have e : hc.lift k.h (congrArg SliceHom.h hk) ≫ c.ι.h = k.h :=
      hc.fac k.h (congrArg SliceHom.h hk)
    erw [e, k.w]⟩
  fac k hk := SliceHom.ext (hc.fac k.h (congrArg SliceHom.h hk))
  uniq k hk m hm := SliceHom.ext
    (hc.uniq k.h (congrArg SliceHom.h hk) m.h (congrArg SliceHom.h hm))

/-- Corollary 5.2.2.1, monomorphisms: `σ_b` preserves and reflects monomorphisms. -/
theorem sliceForget_mono_iff {x y : (Slice C b).Obj} (f : (Slice C b).Hom x y) :
    Mono f ↔ Mono ((sliceForget C b).map f) := by
  constructor
  · intro hf w g h e
    have e' : g ≫ f.h = h ≫ f.h := e
    let h' : (Slice C b).Hom ⟨w, g ≫ x.hom⟩ x := ⟨h,
      ((((congrArg (fun t => h ≫ t) f.w).symm.trans (C.assoc h f.h y.hom).symm).trans
        (congrArg (fun t => t ≫ y.hom) e'.symm)).trans (C.assoc g f.h y.hom)).trans
        (congrArg (fun t => g ≫ t) f.w)⟩
    exact congrArg SliceHom.h (hf (homOf g) h' (SliceHom.ext e'))
  · intro hf w g h e
    exact SliceHom.ext (hf g.h h.h (congrArg SliceHom.h e))

end Cor5221

/-! ## Proposition 5.2.2: `σ_b ⊣ ×_b` -/

/-- Proposition 5.2.2: the forgetful functor `σ_b : C/b → C` is left adjoint to
`×_b : C → C/b`. The bijection sends `g : x.dom → a` to `⟨g, x.hom⟩ : x → (a × b → b)`. -/
@[expose] def sigmaProdAdj {C : Category.{u}} (P : BinProducts C) (b : C.Obj) :
    Adjunction (sliceForget C b) (prodSliceFunctor P b) where
  homEquiv x a :=
    { toFun := fun g => ⟨P.pair g x.hom, P.pair_snd _ _⟩
      invFun := fun k => k.h ≫ P.fst
      left_inv := fun g => P.pair_fst _ _
      right_inv := fun k => SliceHom.ext
        (P.pair_uniq _ _ k.h rfl k.w).symm }
  natL {x' x a} f g := SliceHom.ext (by
    show P.pair (f.h ≫ g) x'.hom = f.h ≫ P.pair g x.hom
    erw [P.pair_comp, f.w])
  natR {x a a'} g h := SliceHom.ext (by
    show P.pair (g ≫ h) x.hom = P.pair g x.hom ≫ P.map h (C.id b)
    erw [P.pair_map, C.comp_id])

/-! ## Proposition 5.2.3: `×_b ⊣ Π_b` for `C` Cartesian closed with finite limits -/

section Pi

variable {C : Category.{u}}

namespace SliceAdj

/-- The arrow `curry (ev ≫ x.hom) : (x.dom)^b → b^b` ("post-compose with `x.hom`"). -/
def postHom (P : BinProducts C) (E : Exponentials C P) (b : C.Obj) (x : (Slice C b).Obj) :
    C.Hom (E.exp b x.dom) (E.exp b b) :=
  E.curry (E.ev ≫ x.hom)

/-- The name `1 → b^b` of `id_b`, i.e. `curry (π₂ : 1 × b → b)`. -/
def idName (L : FiniteLimits C) (P : BinProducts C) (E : Exponentials C P) (b : C.Obj) :
    C.Hom L.terminal (E.exp b b) :=
  E.curry P.snd

/-- The chosen pullback of `postHom` along `idName`: the object of "sections" of `x → b`. -/
@[expose] def piCone (L : FiniteLimits C) (P : BinProducts C) (E : Exponentials C P) (b : C.Obj)
    (x : (Slice C b).Obj) : PullbackCone (postHom P E b x) (idName L P E b) :=
  L.pullback (postHom P E b x) (idName L P E b)

/-- `curry k ≫ postHom = curry (k ≫ x.hom)`. -/
theorem curry_postHom (P : BinProducts C) (E : Exponentials C P) (b : C.Obj)
    (x : (Slice C b).Obj) {y : C.Obj} (k : C.Hom (P.prod y b) x.dom) :
    E.curry k ≫ postHom P E b x = E.curry (k ≫ x.hom) := by
  apply E.curry_uniq
  erw [map_comp_id, C.assoc]
  unfold postHom
  erw [E.ev_curry, ← C.assoc, E.ev_curry]

/-- `t ≫ idName = curry π₂` for any `t : y → 1`. -/
theorem comp_idName (L : FiniteLimits C) (P : BinProducts C) (E : Exponentials C P)
    (b : C.Obj) {y : C.Obj} (t : C.Hom y L.terminal) :
    t ≫ idName L P E b = E.curry (P.snd : C.Hom (P.prod y b) b) := by
  apply E.curry_uniq
  erw [map_comp_id, C.assoc]
  unfold idName
  erw [E.ev_curry, P.map_snd, C.comp_id]

/-- The evaluation `×_b(Π_b x) → x` in `C/b`, as an arrow of `C`. -/
def piEvH (L : FiniteLimits C) (P : BinProducts C) (E : Exponentials C P) (b : C.Obj)
    (x : (Slice C b).Obj) : C.Hom (P.prod (piCone L P E b x).pt b) x.dom :=
  P.map (piCone L P E b x).fst (C.id b) ≫ E.ev

theorem piEvH_w (L : FiniteLimits C) (P : BinProducts C) (E : Exponentials C P) (b : C.Obj)
    (x : (Slice C b).Obj) : piEvH L P E b x ≫ x.hom = P.snd := by
  have e1 : E.curry (piEvH L P E b x ≫ x.hom) =
      (piCone L P E b x).fst ≫ postHom P E b x := by
    symm
    apply E.curry_uniq
    erw [map_comp_id, C.assoc]
    unfold postHom piEvH
    erw [E.ev_curry, C.assoc]
  have e2 : E.curry (P.snd : C.Hom (P.prod (piCone L P E b x).pt b) b) =
      (piCone L P E b x).snd ≫ idName L P E b :=
    (comp_idName L P E b _).symm
  have e : E.curry (piEvH L P E b x ≫ x.hom) =
      E.curry (P.snd : C.Hom (P.prod (piCone L P E b x).pt b) b) := by
    erw [e1, e2]
    exact (piCone L P E b x).w
  erw [← E.ev_curry (piEvH L P E b x ≫ x.hom), e, E.ev_curry]

end SliceAdj

/-- Proposition 5.2.3: for `C` Cartesian closed with finite limits, every `x ∈ C/b` has a
universal arrow from `×_b`. The object `Π_b x` is the pullback of
`curry (ev ≫ x.hom) : (x.dom)^b → b^b` along the name `1 → b^b` of `id_b`. -/
@[expose] def piUniversal (L : FiniteLimits C) (P : BinProducts C) (E : Exponentials C P)
    (b : C.Obj) (x : (Slice C b).Obj) : ProdRightUniversal P b x where
  obj := (piCone L P E b x).pt
  ev := ⟨piEvH L P E b x, piEvH_w L P E b x⟩
  lift {y} g := (L.isPullback (postHom P E b x) (idName L P E b)).lift (E.curry g.h)
    (L.isTerminal.lift y) (by
      erw [curry_postHom, comp_idName]
      exact congrArg E.curry g.w)
  lift_fac {y} g := SliceHom.ext (by
    show P.map _ (C.id b) ≫ P.map (piCone L P E b x).fst (C.id b) ≫ E.ev = g.h
    erw [← C.assoc, ← map_comp_id]
    unfold piCone
    erw [(L.isPullback _ _).lift_fst, E.ev_curry])
  lift_uniq {y} g h hh := by
    apply (L.isPullback (postHom P E b x) (idName L P E b)).uniq
    · apply E.curry_uniq
      have e : P.map h (C.id b) ≫ P.map (piCone L P E b x).fst (C.id b) ≫ E.ev = g.h :=
        congrArg SliceHom.h hh
      erw [map_comp_id, C.assoc]
      exact e
    · exact L.isTerminal.uniq _ _

/-- The data of the adjunction `×_b ⊣ Π_b`, built from the universal arrows `piUniversal`. -/
@[expose] def prodPiData (L : FiniteLimits C) (P : BinProducts C) (E : Exponentials C P)
    (b : C.Obj) : (G : Functor (Slice C b) C) ×' Adjunction (prodSliceFunctor P b) G :=
  Adjunction.ofRightUniversal (prodSliceFunctor P b) (fun x => (piUniversal L P E b x).obj)
    (fun x => (piUniversal L P E b x).ev) (fun g => (piUniversal L P E b _).lift g)
    (fun g => (piUniversal L P E b _).lift_fac g)
    (fun g h hh => (piUniversal L P E b _).lift_uniq g h hh)

/-- The functor `Π_b : C/b → C`. -/
@[expose] def piFunctor (L : FiniteLimits C) (P : BinProducts C) (E : Exponentials C P)
    (b : C.Obj) : Functor (Slice C b) C :=
  (prodPiData L P E b).1

theorem piFunctor_obj (L : FiniteLimits C) (P : BinProducts C) (E : Exponentials C P)
    (b : C.Obj) (x : (Slice C b).Obj) :
    (piFunctor L P E b).obj x = (piUniversal L P E b x).obj := rfl

/-- Proposition 5.2.3: `×_b ⊣ Π_b`. -/
@[expose] def prodPiAdj (L : FiniteLimits C) (P : BinProducts C) (E : Exponentials C P)
    (b : C.Obj) : Adjunction (prodSliceFunctor P b) (piFunctor L P E b) :=
  (prodPiData L P E b).2

end Pi

/-! ## The converse remark (lines 459–466) -/

section Converse

variable {C : Category.{u}}

namespace SliceAdj

/-- The composite bijection of the text, read backwards:
`C(y, Π_a(×_a c)) ≅ C/a(×_a y, ×_a c) ≅ C(σ_a(×_a y), c) = C(y × a, c)`. -/
theorem map_comp_ev (P : BinProducts C) (G : ∀ b : C.Obj, Functor (Slice C b) C)
    (adj : ∀ b, Adjunction (prodSliceFunctor P b) (G b)) {y a c : C.Obj}
    (k : C.Hom y ((G a).obj ((prodSliceFunctor P a).obj c))) :
    P.map k (C.id a) ≫
        ((sigmaProdAdj P a).homEquiv _ c).invFun ((adj a).counit ((prodSliceFunctor P a).obj c)) =
      ((sigmaProdAdj P a).homEquiv _ c).invFun
        (((adj a).homEquiv y ((prodSliceFunctor P a).obj c)).invFun k) := by
  show (sliceForget C a).map ((prodSliceFunctor P a).map k) ≫ _ = _
  erw [← (sigmaProdAdj P a).invFun_natL, ← (adj a).invFun_eq]

end SliceAdj

/-- The converse remark: if every `×_b` has a right adjoint `Π_b = G b`, then `C` has
exponentials `c^a := Π_a (×_a c)`, via
`C(y × a, c) = C(σ_a(×_a y), c) ≅ C/a(×_a y, ×_a c) ≅ C(y, Π_a(×_a c))`
(Proposition 5.2.2, then the adjunction `×_a ⊣ Π_a`). -/
@[expose] def exponentialsOfProdRightAdjoint (P : BinProducts C)
    (G : ∀ b : C.Obj, Functor (Slice C b) C)
    (adj : ∀ b, Adjunction (prodSliceFunctor P b) (G b)) : Exponentials C P where
  exp a c := (G a).obj ((prodSliceFunctor P a).obj c)
  ev {a c} :=
    ((sigmaProdAdj P a).homEquiv _ c).invFun ((adj a).counit ((prodSliceFunctor P a).obj c))
  curry {y a c} g :=
    ((adj a).homEquiv y ((prodSliceFunctor P a).obj c)).toFun
      (((sigmaProdAdj P a).homEquiv ((prodSliceFunctor P a).obj y) c).toFun g)
  ev_curry {y a c} g := by
    erw [map_comp_ev, ((adj a).homEquiv _ _).left_inv, ((sigmaProdAdj P a).homEquiv _ _).left_inv]
  curry_uniq {y a c} g h hh := by
    erw [← hh, map_comp_ev, ((sigmaProdAdj P a).homEquiv _ _).right_inv,
      ((adj a).homEquiv _ _).right_inv]

theorem exponentialsOfProdRightAdjoint_exp (P : BinProducts C)
    (G : ∀ b : C.Obj, Functor (Slice C b) C)
    (adj : ∀ b, Adjunction (prodSliceFunctor P b) (G b)) (a b : C.Obj) :
    (exponentialsOfProdRightAdjoint P G adj).exp a b = (G a).obj ((prodSliceFunctor P a).obj b) :=
  rfl

end Converse

end Papers.bonilla_nadal_2021.Sec2
