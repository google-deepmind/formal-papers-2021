/-
Copyright (c) 2026 Pedro Bonilla Nadal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Papers.bonilla_nadal_2021.Basic
public import Papers.bonilla_nadal_2021.SyntacticLCC
public import Papers.bonilla_nadal_2021.Interpretation

/-!
# Master Thesis Ch. 5 (Seely 1984): Naturality, Concrete Split LCCCs, and Seely's Correspondence

Naturality of `Int(M, ·) ≅ LCCFun(C(M), ·)` and Seely's correspondence theorems for
concrete split LCCCs:

* `Transfer`: transfer of terminal objects, pullbacks, and dependent products along a
  fully faithful, object-surjective functor.
* `Interp.postcomp`, `prop543_natural`, `prop543_natural_inv`: naturality of the
  bijection `Int(M, C) ≅ LCCFun(C(M), C)`.
* `TheoryEquiv`: equivalence of Martin-Löf theories via natural bijections on
  interpretations.
* `ConcreteSplitLCC`, `ConcreteSplitLCC.MOf`, `ConcreteSplitLCC.lcc`: concrete split
  LCCCs (full subcategories of `Type u` given by a universe `(U, El)` closed under
  `1`, `Σ`, `Π`, `I`) and their internal Martin-Löf theory `M(C)`.
* `ConcreteSplitLCC.thm541_to`, `ConcreteSplitLCC.thm541_from`: `C ≅ C(M(C))` for any
  concrete split LCCC `C` and any LCCC structure `K` on `C`.
* `splitOf`, `thm542`, `splitOf_MOf`, `thm542_equiv`: `M(C(M)) = M` on the nose,
  `splitOf (MOf S) = S`, and `TheoryEquiv M (splitOf M).MOf`.
* `typeSplit`: Lean's `Type` as a concrete split LCCC (non-vacuity witness).

## Scope Note (Clairambault–Dybjer / Coherence)

In an arbitrary LCCC, chosen pullbacks are only pseudo-functorial (`(t ∘ s)^* b ≅ s^* (t^* b)`,
not equal), whereas syntactic substitution is strictly associative. As shown by Curien (1993),
Hofmann (1994), and Clairambault–Dybjer (2011/2014), Seely's original correspondence fails as a
1-categorical equivalence for arbitrary LCCCs and holds instead as a biequivalence using
Hofmann's strictification. Here `thm541_*` and `thm542` are proved honestly for
`ConcreteSplitLCC` (which makes `M(C)` well-pointed under the HOAS encoding); non-well-pointed
LCCCs (such as `Set/Bool` or presheaf toposes) and general split CwFs over an arbitrary base
are outside the scope of this formalization.
-/

public section

namespace Papers.bonilla_nadal_2021

universe u u' w₁ w₂ w₃

open Theory

/-! ## Transfer of universal properties along a fully faithful functor that is
    surjective on objects (used to make a split LCC an LCC) -/

namespace Transfer

variable {C : Cat.{u}} {D : Cat.{u'}} {G : Functor C D} (ff : FullyFaithful G)
  (surj : ∀ Y : D.Obj, ∃ X : C.Obj, G.obj X = Y)
include ff surj

theorem terminal {T : C.Obj} (H : C.IsTerminal T) : D.IsTerminal (G.obj T) := by
  intro Y
  obtain ⟨X, rfl⟩ := surj Y
  obtain ⟨f, hf⟩ := H X
  exact ⟨G.map f, fun g => by rw [← ff.map_pre g, hf (ff.pre g)]⟩

omit surj in
theorem pullback_reflect {X Y Z P : C.Obj} {f : C.Hom X Z} {g : C.Hom Y Z} {p1 : C.Hom P X}
    {p2 : C.Hom P Y} (H : D.IsPullback (G.map f) (G.map g) (G.map p1) (G.map p2)) :
    C.IsPullback f g p1 p2 := by
  refine ⟨ff.map_inj (by rw [G.map_comp, G.map_comp]; exact H.1), ?_⟩
  intro Q q1 q2 hq
  obtain ⟨m, ⟨h1, h2⟩, hm⟩ := H.2 (G.obj Q) (G.map q1) (G.map q2)
    (by rw [← G.map_comp, ← G.map_comp, hq])
  refine ⟨ff.pre m, ⟨ff.map_inj (by rw [G.map_comp, ff.map_pre, h1]),
    ff.map_inj (by rw [G.map_comp, ff.map_pre, h2])⟩, fun m' h1' h2' => ff.map_inj ?_⟩
  rw [ff.map_pre]
  exact hm (G.map m') (by rw [← G.map_comp, h1']) (by rw [← G.map_comp, h2'])

theorem pullback {X Y Z P : C.Obj} {f : C.Hom X Z} {g : C.Hom Y Z} {p1 : C.Hom P X}
    {p2 : C.Hom P Y} (H : C.IsPullback f g p1 p2) :
    D.IsPullback (G.map f) (G.map g) (G.map p1) (G.map p2) := by
  refine ⟨by rw [← G.map_comp, ← G.map_comp, H.1], ?_⟩
  intro Q q1 q2 hq
  obtain ⟨Q', rfl⟩ := surj Q
  have hq' : C.comp f (ff.pre q1) = C.comp g (ff.pre q2) :=
    ff.map_inj (by rw [G.map_comp, G.map_comp, ff.map_pre, ff.map_pre]; exact hq)
  obtain ⟨m, ⟨h1, h2⟩, hm⟩ := H.2 Q' _ _ hq'
  refine ⟨G.map m, ⟨by rw [← G.map_comp, h1, ff.map_pre], by rw [← G.map_comp, h2, ff.map_pre]⟩,
    fun m' h1' h2' => ?_⟩
  rw [← ff.map_pre m', hm (ff.pre m')
    (ff.map_inj (by rw [G.map_comp, ff.map_pre, ff.map_pre, h1']))
    (ff.map_inj (by rw [G.map_comp, ff.map_pre, ff.map_pre, h2']))]

theorem depProd {X Y E P Q : C.Obj} {f : C.Hom X Y} {e : C.Hom E X} {pi : C.Hom P Y}
    {q1 : C.Hom Q X} {q2 : C.Hom Q P} {ev : C.Hom Q E} (H : C.IsDepProd f e pi q1 q2 ev) :
    D.IsDepProd (G.map f) (G.map e) (G.map pi) (G.map q1) (G.map q2) (G.map ev) := by
  obtain ⟨Hpb, Hev, Hu⟩ := H
  refine ⟨pullback ff surj Hpb, by rw [← G.map_comp, Hev], ?_⟩
  intro R r S s1 s2 hS h hh
  obtain ⟨R', rfl⟩ := surj R
  obtain ⟨S', rfl⟩ := surj S
  have hS' : C.IsPullback f (ff.pre r) (ff.pre s1) (ff.pre s2) :=
    pullback_reflect ff (by rw [ff.map_pre, ff.map_pre, ff.map_pre]; exact hS)
  have hh' : C.comp e (ff.pre h) = ff.pre s1 :=
    ff.map_inj (by rw [G.map_comp, ff.map_pre, ff.map_pre]; exact hh)
  obtain ⟨k, ⟨hk1, hk2⟩, hku⟩ := Hu R' (ff.pre r) S' (ff.pre s1) (ff.pre s2) hS' (ff.pre h) hh'
  refine ⟨G.map k, ⟨by rw [← G.map_comp, hk1, ff.map_pre], ?_⟩, ?_⟩
  · intro m hm1 hm2
    have := hk2 (ff.pre m) (ff.map_inj (by rw [G.map_comp, ff.map_pre, ff.map_pre]; exact hm1))
      (ff.map_inj (by rw [G.map_comp, G.map_comp, ff.map_pre, ff.map_pre]; exact hm2))
    rw [← ff.map_pre m, ← G.map_comp, this, ff.map_pre]
  · intro k' hk'1 hk'2
    rw [← ff.map_pre k', hku (ff.pre k')
      (ff.map_inj (by rw [G.map_comp, ff.map_pre, ff.map_pre]; exact hk'1))
      (fun m hm1 hm2 => ff.map_inj (by
        rw [G.map_comp, ff.map_pre]
        exact hk'2 (G.map m) (by rw [← G.map_comp, hm1, ff.map_pre])
          (by rw [← G.map_comp, hm2, G.map_comp, ff.map_pre, ff.map_pre])))]

end Transfer

/-! ## Remark 5.4.6: naturality of `Int(M, ·) ≅ hom_LCC(C(M), ·)` -/

namespace Interp

variable {M : Theory.{u}} {C : LCC.{u'}} {D : LCC.{w₁}}

/-- `Int(M, ·)` is functorial: an interpretation `⟦·⟧ : M → C` followed by an
    LCC functor `G : C → D` is an interpretation `M → D` (this uses that `G`
    preserves *all* terminal objects, pullbacks and dependent products). -/
@[expose] def postcomp (I : Interp M C) (G : LCCFun C D) : Interp M D where
  obj A := G.obj (I.obj A)
  arr t := G.map (I.arr t)
  arr_id A := by rw [I.arr_id, G.map_id]
  arr_comp g f := by rw [I.arr_comp, G.map_comp]
  unit_terminal := G.pres_term_all I.unit_terminal
  subst_pb t B := G.pres_pb_all (I.subst_pb t B)
  id_diag A := by
    have h := G.pres_pb_all (I.id_diag A)
    rw [G.map_id] at h
    exact h
  pi_dprod f e := G.pres_dprod_all (I.pi_dprod f e)

end Interp

/-- Remark 5.4.6: the bijection of Prop. 5.4.3 is natural in the LCC `C`. -/
theorem prop543_natural {M : Theory.{u}} {C : LCC.{u'}} {D : LCC.{w₁}} (I : Int M C)
    (G : LCCFun C D) :
    (prop543 M D).toFun (I.postcomp G) = LCCFun.comp G ((prop543 M C).toFun I) := rfl

theorem prop543_natural_inv {M : Theory.{u}} {C : LCC.{u'}} {D : LCC.{w₁}}
    (F : LCCFun (CM_LCC M) C) (G : LCCFun C D) :
    (prop543 M D).invFun (LCCFun.comp G F) = ((prop543 M C).invFun F).postcomp G := rfl

/-- Def. 5.4.7: `M` and `M'` are equivalent when `Int(M, ·)` and `Int(M', ·)`
    are naturally isomorphic (natural with respect to LCC functors). -/
structure TheoryEquiv (M M' : Theory.{u}) where
  iso : (C : LCC.{u'}) → Bij (Int M C) (Int M' C)
  natural : ∀ (C D : LCC.{u'}) (G : LCCFun C D) (I : Int M C),
    (iso D).toFun (I.postcomp G) = ((iso C).toFun I).postcomp G

def TheoryEquiv.refl (M : Theory.{u}) : TheoryEquiv.{u, u'} M M where
  iso _ := ⟨fun I => I, fun I => I, fun _ => rfl, fun _ => rfl⟩
  natural _ _ _ _ := rfl

def TheoryEquiv.ofEq {M M' : Theory.{u}} (h : M = M') : TheoryEquiv.{u, u'} M M' := by
  subst h; exact TheoryEquiv.refl M

/-! ## Def. 5.4.6 and Prop. 5.4.4: the theory `M(C)` of a concrete split LCC

    Scope (honest): `ConcreteSplitLCC` is NOT a general split LCC.  The HOAS
    encoding of `Theory` (a type depending on `x^a` is a *function* of the
    closed terms of `a`) forces well-pointedness: the theory `M(C)` can only be
    built when the families over `a` are functions of the global elements of
    `a`.  So `M(C)` is defined only for concrete split LCCs: full subcategories
    of `Type u` given by a universe `(U, El)` closed under `1`, `Σ`, `Π`, `=`.
    Non-well-pointed LCCs (e.g. `Set/Bool`, presheaf toposes) are excluded;
    for them one needs split categories with families over an arbitrary base
    and only a biequivalence holds (Clairambault-Dybjer), not formalized here.
    For the same reason `thm542` holds definitionally (`cases M; rfl`): a
    `ConcreteSplitLCC` carries the same data as a `Theory`, regrouped as
    bijections.  The non-trivial content in this part is that the category of
    such a universe *is an LCC* (`lccStr`) and that the comparison functors
    are LCC functors for *every* LCC structure on it (`thm541_to`,
    `thm541_from`). -/

/-- A concrete split LCC: a universe `El : U → Type u` closed (up to chosen
    bijections) under `1`, `Σ`, `Π` and equality.  Its category has the
    functions `El a → El b` as arrows.  Substitution is function composition,
    hence strictly associative ("split"). -/
structure ConcreteSplitLCC where
  U : Type u
  El : U → Type u
  one : U
  elOne : Bij (El one) Unit
  pi : (A : U) → (El A → U) → U
  elPi : (A : U) → (B : El A → U) → Bij (El (pi A B)) ((x : El A) → El (B x))
  sigma : (A : U) → (El A → U) → U
  elSigma : (A : U) → (B : El A → U) → Bij (El (sigma A B)) ((x : El A) × El (B x))
  eq : {A : U} → El A → El A → U
  elEq : {A : U} → (x y : El A) → Bij (El (eq x y)) (PLift (x = y))

namespace ConcreteSplitLCC

variable (S : ConcreteSplitLCC.{u})

/-- The underlying category: objects `a : U`, arrows the functions `El a → El b`. -/
@[expose, reducible] def cat : Cat.{u} where
  Obj := S.U
  Hom A B := S.El A → S.El B
  id _ := fun x => x
  comp g f := fun x => g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Def. 5.4.6 / Prop. 5.4.4: `M(C)` is a Martin-Löf theory.  Closed types are
    the objects of `C`, a type depending on `x^a` is a family `El a → U`, terms
    are elements; every rule of Def. 5.1.1-5.1.3 is checked from the chosen
    bijections. -/
@[expose, reducible] def MOf : Theory.{u} where
  Ty := S.U
  Tm := S.El
  Unit := S.one
  star := (S.elOne).invFun ()
  unit_eta t := ((S.elOne).left_inv t).symm
  Pi := S.pi
  lam t := (S.elPi _ _).invFun t
  app f x := (S.elPi _ _).toFun f x
  beta t a := congrFun ((S.elPi _ _).right_inv t) a
  eta f := (S.elPi _ _).left_inv f
  Sigma := S.sigma
  pair a b := (S.elSigma _ _).invFun ⟨a, b⟩
  fst c := ((S.elSigma _ _).toFun c).1
  snd c := ((S.elSigma _ _).toFun c).2
  fst_pair a b := congrArg Sigma.fst ((S.elSigma _ _).right_inv ⟨a, b⟩)
  snd_pair {A B} a b := by
    have h := (S.elSigma A B).right_inv ⟨a, b⟩
    generalize (S.elSigma A B).toFun ((S.elSigma A B).invFun ⟨a, b⟩) = p at h ⊢
    subst h; rfl
  sigma_eta c := (S.elSigma _ _).left_inv c
  Id x y := S.eq x y
  refl a := (S.elEq a a).invFun ⟨rfl⟩
  reflect p := ((S.elEq _ _).toFun p).down
  id_uniq p := ((S.elEq _ _).left_inv p).symm

/-- `t : El a → El b` as a closed term of `a → b` in `M(C)`. -/
@[expose] def toArr {A B : S.U} (t : S.El A → S.El B) : (MOf S).Tm ((MOf S).Arr A B) :=
  (S.elPi A (fun _ => B)).invFun t

/-- A closed term of `a → b` in `M(C)` as a function `El a → El b`. -/
@[expose] def ofArr {A B : S.U} (t : (MOf S).Tm ((MOf S).Arr A B)) : S.El A → S.El B :=
  (S.elPi A (fun _ => B)).toFun t

theorem ofArr_toArr {A B : S.U} (t : S.El A → S.El B) : S.ofArr (S.toArr t) = t :=
  (S.elPi A (fun _ => B)).right_inv t

theorem toArr_ofArr {A B : S.U} (t : (MOf S).Tm ((MOf S).Arr A B)) : S.toArr (S.ofArr t) = t :=
  (S.elPi A (fun _ => B)).left_inv t

/-- The functor `C(M(C)) → C`: identity on objects, `t ↦ ofArr t` on arrows. -/
@[expose, reducible] def fromCM : Functor (CM (MOf S)) S.cat where
  obj A := A
  map t := S.ofArr t
  map_id A := S.ofArr_toArr (fun x => x)
  map_comp g f := by
    show S.ofArr (S.toArr (fun x => S.ofArr g (S.ofArr f x))) = fun x => S.ofArr g (S.ofArr f x)
    exact S.ofArr_toArr _

def fromFF : FullyFaithful (S.fromCM) where
  pre t := S.toArr t
  map_pre t := S.ofArr_toArr t
  pre_map t := S.toArr_ofArr t

theorem fromSurj : ∀ Y : S.cat.Obj, ∃ X : (CM (MOf S)).Obj, (S.fromCM).obj X = Y :=
  fun Y => ⟨Y, rfl⟩

/-- The functor `C → C(M(C))`: identity on objects, `t ↦ toArr t` on arrows. -/
@[expose, reducible] def toCM : Functor S.cat (CM (MOf S)) where
  obj A := A
  map t := S.toArr t
  map_id _ := rfl
  map_comp g f := by
    show S.toArr (fun x => g (f x)) = comp (S.toArr g) (S.toArr f)
    unfold comp; congr 1; funext x
    show g (f x) = S.ofArr (S.toArr g) (S.ofArr (S.toArr f) x)
    rw [ofArr_toArr, ofArr_toArr]

def toFF : FullyFaithful (S.toCM) where
  pre t := S.ofArr t
  map_pre t := S.toArr_ofArr t
  pre_map t := S.ofArr_toArr t

theorem toSurj : ∀ Y : (CM (MOf S)).Obj, ∃ X : S.cat.Obj, (S.toCM).obj X = Y :=
  fun Y => ⟨Y, rfl⟩

/-- `C` is an LCC: one LCC structure on `C` is the image of the LCC structure of
    `C(M(C))` (Thm. 5.3.3) under `fromCM`.  (Thm. 5.4.1 below holds for *any*
    LCC structure on `C`; this one only shows that one exists.) -/
def lccStr : LCCStr S.cat where
  term := S.one
  term_is := Transfer.terminal S.fromFF S.fromSurj (term_is_CM (M := MOf S))
  pb f g := PbTy (S.toArr f) (S.toArr g)
  pb1 f g := S.ofArr (pbP1 (S.toArr f) (S.toArr g))
  pb2 f g := S.ofArr (pbP2 (S.toArr f) (S.toArr g))
  pb_is f g := by
    have H := Transfer.pullback S.fromFF S.fromSurj (pb_is_CM (S.toArr f) (S.toArr g))
    simp only [fromCM, ofArr_toArr] at H
    exact H
  dprod f e := (MOf S).Sigma _ (PiFam (S.toArr f) (S.toArr e))
  dprodHom f e := S.ofArr (sigFst (PiFam (S.toArr f) (S.toArr e)))
  dpb f e := PbTy (S.toArr f) (sigFst (PiFam (S.toArr f) (S.toArr e)))
  dpb1 f e := S.ofArr (pbP1 (S.toArr f) (sigFst (PiFam (S.toArr f) (S.toArr e))))
  dpb2 f e := S.ofArr (pbP2 (S.toArr f) (sigFst (PiFam (S.toArr f) (S.toArr e))))
  dev f e := S.ofArr (dev (S.toArr f) (S.toArr e))
  dprod_is f e := by
    have H := Transfer.depProd S.fromFF S.fromSurj (dprod_is_CM (S.toArr f) (S.toArr e))
    simp only [fromCM, ofArr_toArr] at H
    exact H

/-- `C` with the LCC structure `lccStr`. -/
@[expose, reducible] def lcc : LCC.{u} := ⟨S.cat, S.lccStr⟩

/-! ## Thm. 5.4.1: `C ≅ C(M(C))` for a concrete split LCC `C` -/

/-- The LCC functor `C → C(M(C))`, for an arbitrary LCC structure `K` on `C`. -/
@[expose, reducible] def thm541_to (K : LCCStr S.cat) : LCCFun ⟨S.cat, K⟩ (CM_LCC (MOf S)) where
  obj A := A
  map t := S.toArr t
  map_id A := (S.toCM).map_id A
  map_comp g f := (S.toCM).map_comp g f
  pres_term := Transfer.terminal S.toFF S.toSurj K.term_is
  pres_pb f g := Transfer.pullback S.toFF S.toSurj (K.pb_is f g)
  pres_dprod f e := Transfer.depProd S.toFF S.toSurj (K.dprod_is f e)

/-- The LCC functor `C(M(C)) → C`, for an arbitrary LCC structure `K` on `C`. -/
@[expose, reducible] def thm541_from (K : LCCStr S.cat) : LCCFun (CM_LCC (MOf S)) ⟨S.cat, K⟩ where
  obj A := A
  map t := S.ofArr t
  map_id A := (S.fromCM).map_id A
  map_comp g f := (S.fromCM).map_comp g f
  pres_term := Transfer.terminal S.fromFF S.fromSurj (term_is_CM (M := MOf S))
  pres_pb f g := Transfer.pullback S.fromFF S.fromSurj (pb_is_CM (M := MOf S) f g)
  pres_dprod f e := Transfer.depProd S.fromFF S.fromSurj (dprod_is_CM (M := MOf S) f e)

/-- Thm. 5.4.1: for every LCC structure `K` on `C`, the two LCC functors are
    mutually inverse (identity on objects, inverse bijections on arrows), so
    `C ≅ C(M(C))` as LCCs. -/
theorem thm541_from_to (K : LCCStr S.cat) {A B : S.U} (t : S.El A → S.El B) :
    (S.thm541_from K).map ((S.thm541_to K).map t) = t := S.ofArr_toArr t

theorem thm541_to_from (K : LCCStr S.cat) {A B : S.U} (t : (MOf S).Tm ((MOf S).Arr A B)) :
    (S.thm541_to K).map ((S.thm541_from K).map t) = t := S.toArr_ofArr t

theorem thm541_obj (K : LCCStr S.cat) (A : S.U) :
    (S.thm541_from K).obj ((S.thm541_to K).obj A) = A ∧
      (S.thm541_to K).obj ((S.thm541_from K).obj A) = A :=
  ⟨rfl, rfl⟩

end ConcreteSplitLCC

/-! ## Thm. 5.4.2: `M ≅ M(C(M))` -/

/-- `C(M)` as a concrete split LCC: `U := Ty`, `El := Tm`, with the bijections
    given by the rules of `M` (`λ`/application, pairing/projections,
    `r`/reflection). -/
@[expose] def splitOf (M : Theory.{u}) : ConcreteSplitLCC.{u} where
  U := M.Ty
  El := M.Tm
  one := M.Unit
  elOne := ⟨fun _ => (), fun _ => M.star, fun t => (M.unit_eta t).symm, fun _ => rfl⟩
  pi := M.Pi
  elPi _ _ := ⟨fun f x => M.app f x, fun t => M.lam t, fun f => M.eta f,
    fun t => funext (fun a => M.beta t a)⟩
  sigma := M.Sigma
  elSigma _ _ := ⟨fun c => ⟨M.fst c, M.snd c⟩, fun p => M.pair p.1 p.2,
    fun c => M.sigma_eta c, fun ⟨a, b⟩ => sigma_mk_eq (M.fst_pair a b) (M.snd_pair a b)⟩
  eq x y := M.Id x y
  elEq _ _ := ⟨fun p => ⟨M.reflect p⟩, fun h => ofEq h.down, fun _ => id_subsingleton _ _,
    fun _ => rfl⟩

/-- The category of `splitOf M` has arrows `Tm a → Tm b`; it is isomorphic to
    `C(M)` (arrows `Tm (a → b)`) by `λ`/application: this is Thm. 5.4.1 for
    `splitOf M`, whose theory is `M` by `thm542`. -/
theorem splitOf_cat_hom (M : Theory.{u}) (A B : M.Ty) :
    (splitOf M).cat.Hom A B = (M.Tm A → M.Tm B) := rfl

/-- Thm. 5.4.2: `M(C(M)) = M`, on the nose.  (It is definitional because a
    `ConcreteSplitLCC` regroups the data of a `Theory`; see the scope note.) -/
theorem thm542 (M : Theory.{u}) : (splitOf M).MOf = M := by
  cases M; rfl

/-- The other composite: `C(M(C)) = C` for a concrete split LCC `C`.  With
    `thm542`, `splitOf` and `ConcreteSplitLCC.MOf` are inverse bijections. -/
theorem splitOf_MOf (S : ConcreteSplitLCC.{u}) : splitOf S.MOf = S := by
  cases S with
  | mk U El one elOne pi elPi sigma elSigma eq elEq =>
    unfold splitOf
    congr
    funext A x y
    refine Bij.ext rfl ?_
    funext h
    cases h with
    | up hd => subst hd; rfl

/-- Thm. 5.4.2 in the form of Def. 5.4.7: `M` and `M(C(M))` are equivalent,
    with a natural isomorphism `Int(M, ·) ≅ Int(M(C(M)), ·)`. -/
def thm542_equiv (M : Theory.{u}) : TheoryEquiv.{u, u'} M (splitOf M).MOf :=
  TheoryEquiv.ofEq (thm542 M).symm

/-- A concrete split LCC: Lean's universe `Type` itself.  So the hypotheses of
    Thm. 5.4.1 are satisfiable. -/
def typeSplit : ConcreteSplitLCC.{1} where
  U := Type
  El A := ULift.{1} A
  one := PUnit
  elOne := ⟨fun _ => (), fun _ => ⟨PUnit.unit⟩, fun _ => rfl, fun _ => rfl⟩
  pi A B := (x : A) → B ⟨x⟩
  elPi _ _ := ⟨fun f x => ⟨f.down x.down⟩, fun g => ⟨fun x => (g ⟨x⟩).down⟩, fun _ => rfl,
    fun _ => rfl⟩
  sigma A B := (x : A) × B ⟨x⟩
  elSigma _ _ := ⟨fun c => ⟨⟨c.down.1⟩, ⟨c.down.2⟩⟩, fun p => ⟨⟨p.1.down, p.2.down⟩⟩,
    fun _ => rfl, fun _ => rfl⟩
  eq x y := PLift (x = y)
  elEq _ _ := ⟨fun p => p.down, fun h => ⟨h⟩, fun _ => rfl, fun _ => rfl⟩


end Papers.bonilla_nadal_2021
