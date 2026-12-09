/-
Copyright (c) 2026 Pedro Bonilla Nadal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Papers.bonilla_nadal_2021.Sec2Base

/-!
# Master Thesis §5.2: Locally Cartesian Closed Categories and Self-Indexing

Formalization of Chapter 5, Section 5.2 of Pedro Bonilla Nadal,
*"Dependent Typing through Closed Cartesian Categories"* (UAM, 2021).
-/

public section

universe u v u₁ v₁ u₂ v₂ u₃ v₃
namespace Papers.bonilla_nadal_2021.Sec2

/-! ## Simp lemmas for chosen pullbacks -/

namespace FiniteLimits

variable {C : Category.{u}} (L : FiniteLimits C)

@[simp] theorem lift_fst' {x y z : C.Obj} {f : C.Hom x z} {g : C.Hom y z} {w : C.Obj}
    (a : C.Hom w x) (b : C.Hom w y) (h : a ≫ f = b ≫ g) :
    (L.isPullback f g).lift a b h ≫ (L.pullback f g).fst = a :=
  (L.isPullback f g).lift_fst a b h

@[simp] theorem lift_snd' {x y z : C.Obj} {f : C.Hom x z} {g : C.Hom y z} {w : C.Obj}
    (a : C.Hom w x) (b : C.Hom w y) (h : a ≫ f = b ≫ g) :
    (L.isPullback f g).lift a b h ≫ (L.pullback f g).snd = b :=
  (L.isPullback f g).lift_snd a b h

@[simp] theorem lift_fst_assoc {x y z : C.Obj} {f : C.Hom x z} {g : C.Hom y z} {w t : C.Obj}
    (a : C.Hom w x) (b : C.Hom w y) (h : a ≫ f = b ≫ g) (r : C.Hom x t) :
    (L.isPullback f g).lift a b h ≫ (L.pullback f g).fst ≫ r = a ≫ r := by
  rw [← C.assoc, lift_fst']

@[simp] theorem lift_snd_assoc {x y z : C.Obj} {f : C.Hom x z} {g : C.Hom y z} {w t : C.Obj}
    (a : C.Hom w x) (b : C.Hom w y) (h : a ≫ f = b ≫ g) (r : C.Hom y t) :
    (L.isPullback f g).lift a b h ≫ (L.pullback f g).snd ≫ r = b ≫ r := by
  rw [← C.assoc, lift_snd']

theorem hom_ext {x y z : C.Obj} {f : C.Hom x z} {g : C.Hom y z} {w : C.Obj}
    {m m' : C.Hom w (L.pullback f g).pt}
    (h1 : m ≫ (L.pullback f g).fst = m' ≫ (L.pullback f g).fst)
    (h2 : m ≫ (L.pullback f g).snd = m' ≫ (L.pullback f g).snd) : m = m' :=
  (L.isPullback f g).hom_ext h1 h2

theorem w_assoc {x y z : C.Obj} (f : C.Hom x z) (g : C.Hom y z) {t : C.Obj} (r : C.Hom z t) :
    (L.pullback f g).fst ≫ f ≫ r = (L.pullback f g).snd ≫ g ≫ r := by
  rw [← C.assoc, (L.pullback f g).w, C.assoc]

end FiniteLimits

/-! ## Remark 5.2.1: slices of a category with finite limits have finite limits -/

section SliceLimits

variable {C : Category.{u}} (L : FiniteLimits C)

/-- The pullback in `C/a` of `f : x → z ← y : g`, computed by the chosen pullback in `C`. -/
def slicePullbackCone {a : C.Obj} {x y z : (Slice C a).Obj} (f : (Slice C a).Hom x z)
    (g : (Slice C a).Hom y z) : PullbackCone f g where
  pt := ⟨(L.pullback f.h g.h).pt, (L.pullback f.h g.h).fst ≫ x.hom⟩
  fst := ⟨(L.pullback f.h g.h).fst, rfl⟩
  snd := ⟨(L.pullback f.h g.h).snd, by
    show _ ≫ y.hom = _ ≫ x.hom
    rw [← g.w, ← f.w, L.w_assoc]⟩
  w := SliceHom.ext (L.pullback f.h g.h).w

/-- The square `slicePullbackCone` is a pullback in `C/a`. -/
def slicePullbackCone_isPullback {a : C.Obj} {x y z : (Slice C a).Obj}
    (f : (Slice C a).Hom x z) (g : (Slice C a).Hom y z) :
    IsPullback (slicePullbackCone L f g) where
  lift {w} p q h := ⟨(L.isPullback f.h g.h).lift p.h q.h (congrArg SliceHom.h h), by
    show _ ≫ (L.pullback f.h g.h).fst ≫ x.hom = w.hom
    rw [L.lift_fst_assoc, p.w]⟩
  lift_fst p q h := SliceHom.ext (L.lift_fst' _ _ _)
  lift_snd p q h := SliceHom.ext (L.lift_snd' _ _ _)
  uniq p q h m h1 h2 := SliceHom.ext
    ((L.isPullback f.h g.h).uniq _ _ _ m.h (congrArg SliceHom.h h1) (congrArg SliceHom.h h2))

/-- Remark 5.2.1: if `C` has finite limits then so does every slice `C/a`. -/
@[expose] def sliceFiniteLimits (a : C.Obj) : FiniteLimits (Slice C a) where
  terminal := sliceTerminal a
  isTerminal := sliceTerminal_isTerminal a
  pullback f g := slicePullbackCone L f g
  isPullback f g := slicePullbackCone_isPullback L f g

end SliceLimits

/-! ## `Σ_f ⊣ f^*` -/

section SigmaPullback

variable {C : Category.{u}} (L : FiniteLimits C)

@[simp] theorem pullbackFunctor_obj_dom {a b : C.Obj} (f : C.Hom a b) (y : (Slice C b).Obj) :
    ((pullbackFunctor L f).obj y).dom = (L.pullback y.hom f).pt := rfl

@[simp] theorem pullbackFunctor_obj_hom {a b : C.Obj} (f : C.Hom a b) (y : (Slice C b).Obj) :
    ((pullbackFunctor L f).obj y).hom = (L.pullback y.hom f).snd := rfl

@[simp] theorem pullbackFunctor_map_h {a b : C.Obj} (f : C.Hom a b) {y y' : (Slice C b).Obj}
    (k : (Slice C b).Hom y y') :
    ((pullbackFunctor L f).map k).h = (L.isPullback y'.hom f).lift
      ((L.pullback y.hom f).fst ≫ k.h) (L.pullback y.hom f).snd
      (by rw [C.assoc, k.w, (L.pullback y.hom f).w]) := rfl

@[simp] theorem sigmaFunctor_obj_dom {a b : C.Obj} (f : C.Hom a b) (x : (Slice C a).Obj) :
    ((sigmaFunctor f).obj x).dom = x.dom := rfl

@[simp] theorem sigmaFunctor_obj_hom {a b : C.Obj} (f : C.Hom a b) (x : (Slice C a).Obj) :
    ((sigmaFunctor f).obj x).hom = x.hom ≫ f := rfl

@[simp] theorem sigmaFunctor_map_h {a b : C.Obj} (f : C.Hom a b) {x x' : (Slice C a).Obj}
    (k : (Slice C a).Hom x x') : ((sigmaFunctor f).map k).h = k.h := rfl

/-- The adjunction `Σ_f ⊣ f^*` (the left adjoint of reindexing, Remark 5.2.3). -/
def sigmaPullbackAdj {a b : C.Obj} (f : C.Hom a b) :
    Adjunction (sigmaFunctor f) (pullbackFunctor L f) where
  homEquiv x y :=
    { toFun := fun g => ⟨(L.isPullback y.hom f).lift g.h x.hom g.w, L.lift_snd' _ _ _⟩
      invFun := fun k => ⟨k.h ≫ (L.pullback y.hom f).fst, by
        show (k.h ≫ (L.pullback y.hom f).fst) ≫ y.hom = x.hom ≫ f
        rw [C.assoc, (L.pullback y.hom f).w, ← C.assoc, k.w]
⟩
      left_inv := fun g => SliceHom.ext (L.lift_fst' _ _ _)
      right_inv := fun k => SliceHom.ext (by
        apply L.hom_ext
        · simp
        · simp only [L.lift_snd']
          exact k.w.symm) }
  natL {x' x y} k g := SliceHom.ext (by
    apply L.hom_ext <;> simp
    exact k.w.symm)
  natR {x y y'} g k := SliceHom.ext (by
    apply L.hom_ext <;> simp)

/-! ### Frobenius reciprocity for `Σ_f ⊣ f^*` (canonical slice products) -/

/-- Inverse of the Frobenius map `Σ_f (w × f^* y) → Σ_f w × y`; both sides are, up to the
canonical identification, the pullback `w ×_b y`. -/
def sigmaFrobInv {a b : C.Obj} (f : C.Hom a b) (w : (Slice C a).Obj) (y : (Slice C b).Obj) :
    (Slice C b).Hom ((sliceProducts L b).prod ((sigmaFunctor f).obj w) y)
      ((sigmaFunctor f).obj ((sliceProducts L a).prod w ((pullbackFunctor L f).obj y))) :=
  ⟨(L.isPullback w.hom (L.pullback y.hom f).snd).lift
      (L.pullback (w.hom ≫ f) y.hom).fst
      ((L.isPullback y.hom f).lift (L.pullback (w.hom ≫ f) y.hom).snd
        ((L.pullback (w.hom ≫ f) y.hom).fst ≫ w.hom)
        (by rw [← (L.pullback (w.hom ≫ f) y.hom).w, C.assoc]))
      (by simp),
    by simp⟩

theorem sigmaFrobInv_comp {a b : C.Obj} (f : C.Hom a b) (w : (Slice C a).Obj)
    (y : (Slice C b).Obj) :
    sigmaFrobInv L f w y ≫ frobeniusMap (sigmaPullbackAdj L f) (sliceProducts L a)
      (sliceProducts L b) w y = (Slice C b).id _ := by
  apply SliceHom.ext
  apply L.hom_ext
  · simp [sigmaFrobInv, frobeniusMap, sliceProducts]
  · simp [sigmaFrobInv, frobeniusMap, sliceProducts, Adjunction.counit, sigmaPullbackAdj]

theorem comp_sigmaFrobInv {a b : C.Obj} (f : C.Hom a b) (w : (Slice C a).Obj)
    (y : (Slice C b).Obj) :
    frobeniusMap (sigmaPullbackAdj L f) (sliceProducts L a) (sliceProducts L b) w y ≫
      sigmaFrobInv L f w y = (Slice C b).id _ := by
  apply SliceHom.ext
  apply L.hom_ext
  · simp [sigmaFrobInv, frobeniusMap, sliceProducts]
  · apply L.hom_ext
    · simp [sigmaFrobInv, frobeniusMap, sliceProducts, Adjunction.counit, sigmaPullbackAdj]
    · simp [sigmaFrobInv, frobeniusMap, sliceProducts, Adjunction.counit, sigmaPullbackAdj]
      exact (L.pullback w.hom (L.pullback y.hom f).snd).w

/-! ### Beck–Chevalley condition for the self-indexing -/

/-- Beck condition: for a pullback square `k : d → a`, `h : d → c` over `f : a → b`,
`g : c → b`, and `φ ∈ C/c`, we have `Σ_k h^*(φ) ≅ f^* Σ_g(φ)` in `C/a`. -/
def beckIso {a b c : C.Obj} {f : C.Hom a b} {g : C.Hom c b} (sq : PullbackCone f g)
    (hsq : IsPullback sq) (φ : (Slice C c).Obj) :
    Iso (Slice C a) ((sigmaFunctor sq.fst).obj ((pullbackFunctor L sq.snd).obj φ))
      ((pullbackFunctor L f).obj ((sigmaFunctor g).obj φ)) where
  hom := ⟨(L.isPullback (φ.hom ≫ g) f).lift (L.pullback φ.hom sq.snd).fst
      ((L.pullback φ.hom sq.snd).snd ≫ sq.fst)
      (by rw [L.w_assoc, ← sq.w, C.assoc]),
    L.lift_snd' _ _ _⟩
  inv := ⟨(L.isPullback φ.hom sq.snd).lift (L.pullback (φ.hom ≫ g) f).fst
      (hsq.lift (L.pullback (φ.hom ≫ g) f).snd ((L.pullback (φ.hom ≫ g) f).fst ≫ φ.hom)
        (by rw [C.assoc, (L.pullback (φ.hom ≫ g) f).w]))
      (by rw [hsq.lift_snd]),
    by
      show _ ≫ (L.pullback φ.hom sq.snd).snd ≫ sq.fst = (L.pullback (φ.hom ≫ g) f).snd
      rw [L.lift_snd_assoc, hsq.lift_fst]⟩
  hom_inv := SliceHom.ext (by
    show _ ≫ _ = C.id _
    apply L.hom_ext
    · simp
    · simp only [C.assoc, L.lift_snd', C.id_comp]
      apply hsq.hom_ext
      · simp [hsq.lift_fst]
      · simp only [C.assoc, hsq.lift_snd, L.lift_fst_assoc]
        exact (L.pullback φ.hom sq.snd).w)
  inv_hom := SliceHom.ext (by
    show _ ≫ _ = C.id _
    apply L.hom_ext
    · simp
    · simp [hsq.lift_fst])

end SigmaPullback

/-! ## Transport along equalities of objects -/

/-- The identity morphism transported along an equality of objects. -/
@[expose] def eqToHom' (A : Category.{u}) {x y : A.Obj} (e : x = y) : A.Hom x y := e ▸ A.id x

@[simp] theorem eqToHom'_refl (A : Category.{u}) (x : A.Obj) :
    eqToHom' A (rfl : x = x) = A.id x := rfl

theorem eqToHom'_trans (A : Category.{u}) {x y z : A.Obj} (e : x = y) (e' : y = z) :
    eqToHom' A e ≫ eqToHom' A e' = eqToHom' A (e.trans e') := by
  subst e; subst e'; simp

theorem eqToHom'_trans_assoc (A : Category.{u}) {x y z t : A.Obj} (e : x = y) (e' : y = z)
    (k : A.Hom z t) : eqToHom' A e ≫ eqToHom' A e' ≫ k = eqToHom' A (e.trans e') ≫ k := by
  subst e; subst e'; simp

theorem Functor.map_eqToHom' {A : Category.{u₁}} {B : Category.{u₂}} (F : Functor A B)
    {x y : A.Obj} (e : x = y) : F.map (eqToHom' A e) = eqToHom' B (congrArg F.obj e) := by
  subst e; simp

/-! ## Definition 5.2.4: indexed categories -/

/-- Definition 5.2.4, literally: a strict `C`-indexed category, i.e. a functor
`C^op → Cat` with `(1_a)^* = 1_{P(a)}` and `(g f)^* = f^* g^*` as equalities of functors. -/
structure StrictIndexedCategory (C : Category.{u}) where
  fib : C.Obj → Category.{u₁}
  reindex : ∀ {a b : C.Obj}, C.Hom a b → Functor (fib b) (fib a)
  reindex_id : ∀ a : C.Obj, reindex (C.id a) = Functor.id (fib a)
  reindex_comp : ∀ {a b c : C.Obj} (f : C.Hom a b) (g : C.Hom b c),
    reindex (f ≫ g) = reindex g ⋙ reindex f

/-- A (pseudo) `C`-indexed category: the laws of Definition 5.2.4 hold up to coherent
natural isomorphism. This is needed for Remark 5.2.2/Theorem 5.2.1: the self-indexing
`a ↦ C/a` by chosen pullbacks satisfies `(1_a)^* ≅ 1` and `(g f)^* ≅ f^* g^*` but not
the strict equalities. Every strict indexed category is one (`StrictIndexedCategory.toIndexed`). -/
structure IndexedCategory (C : Category.{u}) where
  fib : C.Obj → Category.{u₁}
  reindex : ∀ {a b : C.Obj}, C.Hom a b → Functor (fib b) (fib a)
  reindexId : ∀ a : C.Obj, NatIso (reindex (C.id a)) (Functor.id (fib a))
  reindexComp : ∀ {a b c : C.Obj} (f : C.Hom a b) (g : C.Hom b c),
    NatIso (reindex (f ≫ g)) (reindex g ⋙ reindex f)
  coh_assoc : ∀ {a b c d : C.Obj} (f : C.Hom a b) (g : C.Hom b c) (h : C.Hom c d)
    (x : (fib d).Obj),
    (reindexComp (f ≫ g) h).hom.app x ≫ (reindexComp f g).hom.app ((reindex h).obj x) =
      eqToHom' (fib a) (congrArg (fun k => (reindex k).obj x) (C.assoc f g h)) ≫
        (reindexComp f (g ≫ h)).hom.app x ≫ (reindex f).map ((reindexComp g h).hom.app x)
  coh_left : ∀ {a b : C.Obj} (f : C.Hom a b) (x : (fib b).Obj),
    (reindexComp (C.id a) f).hom.app x ≫ (reindexId a).hom.app ((reindex f).obj x) =
      eqToHom' (fib a) (congrArg (fun k => (reindex k).obj x) (C.id_comp f))
  coh_right : ∀ {a b : C.Obj} (f : C.Hom a b) (x : (fib b).Obj),
    (reindexComp f (C.id b)).hom.app x ≫ (reindex f).map ((reindexId b).hom.app x) =
      eqToHom' (fib a) (congrArg (fun k => (reindex k).obj x) (C.comp_id f))

/-- The identity natural isomorphism. -/
def NatIso.refl {A : Category.{u₁}} {B : Category.{u₂}} (F : Functor A B) :
    NatIso F F where
  hom := ⟨fun a => B.id (F.obj a), fun f => by simp⟩
  inv := ⟨fun a => B.id (F.obj a), fun f => by simp⟩
  hom_inv _ := by simp
  inv_hom _ := by simp

/-- The natural isomorphism induced by an equality of functors. -/
def NatIso.ofEq {A : Category.{u₁}} {B : Category.{u₂}} {F G : Functor A B}
    (h : F = G) : NatIso F G := h ▸ NatIso.refl F

theorem NatIso.ofEq_hom_app {A : Category.{u₁}} {B : Category.{u₂}}
    {F G : Functor A B} (h : F = G) (x : A.Obj) :
    (NatIso.ofEq h).hom.app x = eqToHom' B (congrArg (fun H => H.obj x) h) := by
  subst h; rfl

/-- A strict indexed category (Definition 5.2.4) is an indexed category. -/
def StrictIndexedCategory.toIndexed {C : Category.{u}}
    (P : StrictIndexedCategory.{u} C) : IndexedCategory.{u} C where
  fib := P.fib
  reindex := P.reindex
  reindexId a := NatIso.ofEq (P.reindex_id a)
  reindexComp f g := NatIso.ofEq (P.reindex_comp f g)
  coh_assoc f g h x := by
    simp only [NatIso.ofEq_hom_app, Functor.map_eqToHom', eqToHom'_trans]
  coh_left f x := by
    simp only [NatIso.ofEq_hom_app, eqToHom'_trans]
  coh_right f x := by
    simp only [NatIso.ofEq_hom_app, Functor.map_eqToHom', eqToHom'_trans]

/-! ## Remark 5.2.2: the self-indexing `a ↦ C/a` -/

section SelfIndexing

variable {C : Category.{u}} (L : FiniteLimits C)

/-- In the self-indexing, the transport of the identity along `k = k'` is the canonical
comparison map between the two chosen pullbacks. -/
theorem eqToHom'_pullback_h {a b : C.Obj} {k k' : C.Hom a b} (e : k = k')
    (x : (Slice C b).Obj) :
    (eqToHom' (Slice C a) (congrArg (fun k => (pullbackFunctor L k).obj x) e)).h =
      (L.isPullback x.hom k').lift (L.pullback x.hom k).fst (L.pullback x.hom k).snd
        (by rw [(L.pullback x.hom k).w, e]) := by
  subst e
  apply L.hom_ext <;> simp

/-- `(1_a)^* ≅ 1_{C/a}`. -/
@[expose] def selfReindexId (a : C.Obj) :
    NatIso (pullbackFunctor L (C.id a)) (Functor.id (Slice C a)) where
  hom := ⟨fun x => ⟨(L.pullback x.hom (C.id a)).fst, by
      rw [(L.pullback x.hom (C.id a)).w, C.comp_id]⟩,
    fun {x y} k => SliceHom.ext (by simp [Functor.id])⟩
  inv := ⟨fun x => ⟨(L.isPullback x.hom (C.id a)).lift (C.id x.dom) x.hom (by simp),
      L.lift_snd' _ _ _⟩,
    fun {x y} k => SliceHom.ext (by
      apply L.hom_ext
      · simp [Functor.id]
      · simp [Functor.id]
        exact k.w)⟩
  hom_inv x := SliceHom.ext (by
    apply L.hom_ext
    · simp
    · simp
      rw [(L.pullback x.hom (C.id a)).w, C.comp_id])
  inv_hom x := SliceHom.ext (by simp)

/-- `(f ≫ g)^* ≅ f^* ∘ g^*` (with `f^*` applied last). -/
@[expose] def selfReindexComp {a b c : C.Obj} (f : C.Hom a b) (g : C.Hom b c) :
    NatIso (pullbackFunctor L (f ≫ g)) (pullbackFunctor L g ⋙ pullbackFunctor L f) where
  hom := ⟨fun x => ⟨(L.isPullback (L.pullback x.hom g).snd f).lift
        ((L.isPullback x.hom g).lift (L.pullback x.hom (f ≫ g)).fst
          ((L.pullback x.hom (f ≫ g)).snd ≫ f) (by rw [(L.pullback x.hom (f ≫ g)).w, C.assoc]))
        (L.pullback x.hom (f ≫ g)).snd (by simp),
      by simp [Functor.comp]⟩,
    fun {x y} k => SliceHom.ext (by
      apply L.hom_ext
      · apply L.hom_ext <;> simp [Functor.comp]
      · simp [Functor.comp])⟩
  inv := ⟨fun x => ⟨(L.isPullback x.hom (f ≫ g)).lift
        ((L.pullback (L.pullback x.hom g).snd f).fst ≫ (L.pullback x.hom g).fst)
        (L.pullback (L.pullback x.hom g).snd f).snd
        (by rw [C.assoc, (L.pullback x.hom g).w, L.w_assoc]),
      by simp [Functor.comp]⟩,
    fun {x y} k => SliceHom.ext (by
      apply L.hom_ext <;> simp [Functor.comp])⟩
  hom_inv x := SliceHom.ext (by
    apply L.hom_ext <;> simp [Functor.comp])
  inv_hom x := SliceHom.ext (by
    apply L.hom_ext
    · apply L.hom_ext
      · simp [Functor.comp]
      · simp [Functor.comp]
        exact (L.pullback (L.pullback x.hom g).snd f).w.symm
    · simp [Functor.comp])

/-- Remark 5.2.2: a category with finite limits is self-indexed, `a ↦ C/a`,
`f ↦ f^*` (pullback along `f`). -/
@[expose] def selfIndexed : IndexedCategory.{u} C where
  fib a := Slice C a
  reindex f := pullbackFunctor L f
  reindexId a := selfReindexId L a
  reindexComp f g := selfReindexComp L f g
  coh_assoc f g h x := SliceHom.ext (by
    dsimp only
    rw [eqToHom'_pullback_h L (C.assoc f g h)]
    apply L.hom_ext
    · apply L.hom_ext
      · apply L.hom_ext
        · simp [selfReindexComp]
        · simp [selfReindexComp]
      · simp [selfReindexComp]
    · simp [selfReindexComp])
  coh_left f x := SliceHom.ext (by
    dsimp only
    rw [eqToHom'_pullback_h L (C.id_comp f)]
    apply L.hom_ext
    · simp [selfReindexComp, selfReindexId]
    · simp [selfReindexComp, selfReindexId])
  coh_right f x := SliceHom.ext (by
    dsimp only
    rw [eqToHom'_pullback_h L (C.comp_id f)]
    apply L.hom_ext
    · simp [selfReindexComp, selfReindexId]
    · simp [selfReindexComp, selfReindexId])

end SelfIndexing

end Papers.bonilla_nadal_2021.Sec2
