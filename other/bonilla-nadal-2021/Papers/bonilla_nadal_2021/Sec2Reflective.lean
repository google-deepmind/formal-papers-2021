/-
Copyright (c) 2026 Pedro Bonilla Nadal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Papers.bonilla_nadal_2021.Sec2Base

/-!
# Master Thesis §5.2: Reflective Subcategories and Freyd's Theorem

Formalization of Chapter 5, Section 5.2 of Pedro Bonilla Nadal,
*"Dependent Typing through Closed Cartesian Categories"* (UAM, 2021).
-/

public section

universe u v u₁ v₁ u₂ v₂ u₃ v₃
namespace Papers.bonilla_nadal_2021.Sec2

/-!
# Reflective subcategories (Proposition 5.2.1, Theorem 5.2.2)

Throughout, `R : ReflectiveSubcategory D`, `i := FullSub.incl D P` is the inclusion and
`T := R.reflector` is the reflector, with `T ⊣ i` and unit `η_x : x → i (T x)`.

The auxiliary definitions in `Refl` only restate existing data with types written in `D`
(`η`, `Tm`, `ε`, `fs`, `coneπ`, `coconeι`), so that rewriting works syntactically.
-/

namespace Refl

section Basic

variable {D : Category.{u}}

/-- A morphism of a full subcategory, seen as a morphism of `D`. -/
@[expose] def fs {Pred : D.Obj → Prop} {a b : (FullSub D Pred).Obj}
    (f : (FullSub D Pred).Hom a b) : D.Hom a.1 b.1 := f

variable {Pred : D.Obj → Prop} (R : ReflectiveSubcategory D Pred)

/-- The unit `η_x : x → i (T x)`, typed in `D`. -/
def η (x : D.Obj) : D.Hom x (R.reflector.obj x).1 := R.adj.unit x

/-- The action of the reflector on morphisms, typed in `D`. -/
def Tm {x y : D.Obj} (f : D.Hom x y) : D.Hom (R.reflector.obj x).1 (R.reflector.obj y).1 :=
  R.reflector.map f

/-- The counit `ε_c : T (i c) → c`, typed in `D`. -/
def ε (c : (FullSub D Pred).Obj) : D.Hom (R.reflector.obj c.1).1 c.1 := R.adj.counit c

theorem Tm_comp {x y z : D.Obj} (f : D.Hom x y) (g : D.Hom y z) :
    Tm R (f ≫ g) = Tm R f ≫ Tm R g := R.reflector.map_comp f g

theorem η_nat {x y : D.Obj} (f : D.Hom x y) : f ≫ η R y = η R x ≫ Tm R f :=
  R.adj.unit_naturality f

theorem Tm_η_ε (x : D.Obj) : Tm R (η R x) ≫ ε R (R.reflector.obj x) = D.id _ :=
  R.adj.counit_unit x

/-- The transpose of `f : x → i c` along `T ⊣ i`: the unique map `T x → c` with
`η_x ≫ lift f = f`. -/
def lift {x : D.Obj} {c : (FullSub D Pred).Obj} (f : D.Hom x c.1) :
    D.Hom (R.reflector.obj x).1 c.1 :=
  (R.adj.homEquiv x c).invFun f

theorem η_lift {x : D.Obj} {c : (FullSub D Pred).Obj} (f : D.Hom x c.1) :
    η R x ≫ lift R f = f :=
  (R.adj.toFun_eq ((R.adj.homEquiv x c).invFun f)).symm.trans
    ((R.adj.homEquiv x c).right_inv f)

/-- Maps out of `T x` into an object of the subcategory are determined by their
precomposite with the unit `η_x`. -/
theorem hom_ext {x : D.Obj} {c : (FullSub D Pred).Obj}
    {g g' : D.Hom (R.reflector.obj x).1 c.1} (h : η R x ≫ g = η R x ≫ g') : g = g' :=
  R.adj.toFun_injective ((R.adj.toFun_eq g).trans (h.trans (R.adj.toFun_eq g').symm))

end Basic

/-! ### Helpers for Proposition 5.2.1 -/

section Limits

variable {J : Category.{u₁}} {D : Category.{u}} {Pred : D.Obj → Prop}
  (R : ReflectiveSubcategory D Pred)

/-- The legs of a cone over `F ⋙ i`, typed in `D`. -/
def coneπ {F : Functor J (FullSub D Pred)} (s : Cone (F ⋙ FullSub.incl D Pred)) (j : J.Obj) :
    D.Hom s.pt (F.obj j).1 := s.π j

/-- The legs of a cocone under `F ⋙ i`, typed in `D`. -/
def coconeι {F : Functor J (FullSub D Pred)} (s : Cocone (F ⋙ FullSub.incl D Pred))
    (j : J.Obj) : D.Hom (F.obj j).1 s.pt := s.ι j

/-- From a cone `s` over `F ⋙ i` in `D`, the transposed cone over `F` with apex `T s.pt`. -/
@[expose] def transposeCone {F : Functor J (FullSub D Pred)} (s : Cone (F ⋙ FullSub.incl D Pred)) :
    Cone F where
  pt := R.reflector.obj s.pt
  π j := lift R (c := F.obj j) (coneπ s j)
  w {i j} f := by
    show lift R (c := F.obj i) (coneπ s i) ≫ fs (F.map f) = lift R (c := F.obj j) (coneπ s j)
    apply hom_ext R
    rw [← D.assoc, η_lift, η_lift]
    exact s.w f

theorem transposeCone_π {F : Functor J (FullSub D Pred)} (s : Cone (F ⋙ FullSub.incl D Pred))
    (j : J.Obj) : fs ((transposeCone R s).π j) = lift R (c := F.obj j) (coneπ s j) := rfl

/-- The limit lift of `hc'` for the image under `i` of a cone `s` of the subcategory. -/
def limLiftSub {F : Functor J (FullSub D Pred)} {c' : Cone (F ⋙ FullSub.incl D Pred)}
    (hc' : IsLimit c') (s : Cone F) : D.Hom s.pt.1 c'.pt :=
  hc'.lift ((FullSub.incl D Pred).mapCone s)

theorem limLiftSub_fac {F : Functor J (FullSub D Pred)} {c' : Cone (F ⋙ FullSub.incl D Pred)}
    (hc' : IsLimit c') (s : Cone F) (j : J.Obj) :
    limLiftSub hc' s ≫ coneπ c' j = fs (s.π j) := hc'.fac _ j

theorem limLiftSub_uniq {F : Functor J (FullSub D Pred)} {c' : Cone (F ⋙ FullSub.incl D Pred)}
    (hc' : IsLimit c') (s : Cone F) (m : D.Hom s.pt.1 c'.pt)
    (hm : ∀ j, m ≫ coneπ c' j = fs (s.π j)) : m = limLiftSub hc' s :=
  hc'.uniq ((FullSub.incl D Pred).mapCone s) m hm

/-- The colimit descent of `hc'` for the image under `i` of a cocone `s` of the
subcategory. -/
def colimDescSub {F : Functor J (FullSub D Pred)} {c' : Cocone (F ⋙ FullSub.incl D Pred)}
    (hc' : IsColimit c') (s : Cocone F) : D.Hom c'.pt s.pt.1 :=
  hc'.desc ((FullSub.incl D Pred).mapCocone s)

theorem colimDescSub_fac {F : Functor J (FullSub D Pred)}
    {c' : Cocone (F ⋙ FullSub.incl D Pred)} (hc' : IsColimit c') (s : Cocone F) (j : J.Obj) :
    coconeι c' j ≫ colimDescSub hc' s = fs (s.ι j) := hc'.fac _ j

theorem colimDescSub_uniq {F : Functor J (FullSub D Pred)}
    {c' : Cocone (F ⋙ FullSub.incl D Pred)} (hc' : IsColimit c') (s : Cocone F)
    (m : D.Hom c'.pt s.pt.1) (hm : ∀ j, coconeι c' j ≫ m = fs (s.ι j)) :
    m = colimDescSub hc' s :=
  hc'.uniq ((FullSub.incl D Pred).mapCocone s) m hm

/-- The limit lift of `hc` for the transposed cone of a cone `s` over `F ⋙ i`. -/
def limLiftT {F : Functor J (FullSub D Pred)} {c : Cone F} (hc : IsLimit c)
    (s : Cone (F ⋙ FullSub.incl D Pred)) : D.Hom (R.reflector.obj s.pt).1 c.pt.1 :=
  hc.lift (transposeCone R s)

theorem limLiftT_fac {F : Functor J (FullSub D Pred)} {c : Cone F} (hc : IsLimit c)
    (s : Cone (F ⋙ FullSub.incl D Pred)) (j : J.Obj) :
    limLiftT R hc s ≫ fs (c.π j) = lift R (c := F.obj j) (coneπ s j) := hc.fac _ j

theorem limLiftT_uniq {F : Functor J (FullSub D Pred)} {c : Cone F} (hc : IsLimit c)
    (s : Cone (F ⋙ FullSub.incl D Pred)) (m : D.Hom (R.reflector.obj s.pt).1 c.pt.1)
    (hm : ∀ j, m ≫ fs (c.π j) = lift R (c := F.obj j) (coneπ s j)) :
    m = limLiftT R hc s :=
  hc.uniq (transposeCone R s) m hm

end Limits

end Refl

/-! ## Proposition 5.2.1 -/

/-- Proposition 5.2.1 (preservation): the inclusion `i` of a reflective subcategory preserves
limits: the image under `i` of a limit cone in the subcategory is a limit cone in `D`. -/
def reflective_incl_preservesLimit {J : Category.{u₁}} {D : Category.{u}}
    {Pred : D.Obj → Prop} (R : ReflectiveSubcategory D Pred)
    {F : Functor J (FullSub D Pred)} (c : Cone F)
    (hc : IsLimit c) : IsLimit ((FullSub.incl D Pred).mapCone c) where
  lift s := D.comp (Refl.η R s.pt) (Refl.limLiftT R hc s)
  fac s j := by
    show (Refl.η R s.pt ≫ Refl.limLiftT R hc s) ≫ Refl.fs (c.π j) = Refl.coneπ s j
    rw [D.assoc, Refl.limLiftT_fac, Refl.η_lift]
  uniq := fun s => by
    show ∀ m : D.Hom s.pt c.pt.1, (∀ j, m ≫ Refl.fs (c.π j) = Refl.coneπ s j) →
      m = Refl.η R s.pt ≫ Refl.limLiftT R hc s
    intro m hm
    have e : Refl.lift R (c := c.pt) m = Refl.limLiftT R hc s := by
      apply Refl.limLiftT_uniq
      intro j
      apply Refl.hom_ext R
      rw [← D.assoc, Refl.η_lift, Refl.η_lift, hm]
    rw [← e, Refl.η_lift]

/-- Proposition 5.2.1 (reflection): since `i` is fully faithful, a cone in the subcategory
whose image under `i` is a limit cone is itself a limit cone. -/
def reflective_incl_reflectsLimit {J : Category.{u₁}} {D : Category.{u}}
    {Pred : D.Obj → Prop} (_R : ReflectiveSubcategory D Pred)
    {F : Functor J (FullSub D Pred)} (c : Cone F)
    (hc : IsLimit ((FullSub.incl D Pred).mapCone c)) : IsLimit c where
  lift s := hc.lift ((FullSub.incl D Pred).mapCone s)
  fac s j := hc.fac ((FullSub.incl D Pred).mapCone s) j
  uniq s m hm := hc.uniq ((FullSub.incl D Pred).mapCone s) m hm

/-- A lift of a limit cone `c'` of `F ⋙ i` (in `D`) to a limit cone of `F` in the
subcategory, together with an isomorphism of apexes compatible with the projections. -/
structure LiftedLimit {J : Category.{u₁}} {D : Category.{u}}
    {Pred : D.Obj → Prop} (R : ReflectiveSubcategory D Pred) {F : Functor J (FullSub D Pred)}
    (c' : Cone (F ⋙ FullSub.incl D Pred)) where
  cone : Cone F
  isLimit : IsLimit cone
  iso : Iso D c'.pt cone.pt.1
  comm : ∀ j, iso.hom ≫ cone.π j = c'.π j

/-- Proposition 5.2.1 (creation of limits): every limit in `D` of a diagram in the reflective
subcategory lifts to a limit in the subcategory. The apex `L` is isomorphic, via the unit
`η_L`, to the object `T L` of the subcategory. -/
def reflective_liftLimit {J : Category.{u₁}} {D : Category.{u}}
    {Pred : D.Obj → Prop} (R : ReflectiveSubcategory D Pred) {F : Functor J (FullSub D Pred)}
    (c' : Cone (F ⋙ FullSub.incl D Pred)) (hc' : IsLimit c') : LiftedLimit R c' :=
  let t := Refl.transposeCone R c'
  let r : D.Hom (R.reflector.obj c'.pt).1 c'.pt := hc'.lift ((FullSub.incl D Pred).mapCone t)
  have hr : ∀ j, r ≫ Refl.coneπ c' j = Refl.lift R (c := F.obj j) (Refl.coneπ c' j) :=
    fun j => hc'.fac _ j
  have h1 : Refl.η R c'.pt ≫ r = D.id c'.pt := by
    have a1 : Refl.η R c'.pt ≫ r = hc'.lift c' := by
      refine hc'.uniq _ _ (fun j => ?_)
      show (Refl.η R c'.pt ≫ r) ≫ Refl.coneπ c' j = Refl.coneπ c' j
      rw [D.assoc, hr, Refl.η_lift]
    have a2 : D.id c'.pt = hc'.lift c' := by
      refine hc'.uniq _ _ (fun j => ?_)
      show D.id c'.pt ≫ Refl.coneπ c' j = Refl.coneπ c' j
      rw [D.id_comp]
    rw [a1, a2]
  have h2 : r ≫ Refl.η R c'.pt = D.id (R.reflector.obj c'.pt).1 := by
    refine Refl.hom_ext R (x := c'.pt) (c := R.reflector.obj c'.pt) ?_
    rw [← D.assoc, h1, D.id_comp, D.comp_id]
  { cone := t
    isLimit :=
      { lift := fun s => D.comp (Refl.limLiftSub hc' s) (Refl.η R c'.pt)
        fac := fun s j => by
          show (Refl.limLiftSub hc' s ≫ Refl.η R c'.pt) ≫
            Refl.lift R (c := F.obj j) (Refl.coneπ c' j) = Refl.fs (s.π j)
          rw [D.assoc, Refl.η_lift, Refl.limLiftSub_fac]
        uniq := fun s => by
          show ∀ m : D.Hom s.pt.1 (R.reflector.obj c'.pt).1,
            (∀ j, m ≫ Refl.lift R (c := F.obj j) (Refl.coneπ c' j) = Refl.fs (s.π j)) →
            m = Refl.limLiftSub hc' s ≫ Refl.η R c'.pt
          intro m hm
          have e : m ≫ r = Refl.limLiftSub hc' s := by
            apply Refl.limLiftSub_uniq
            intro j
            rw [D.assoc, hr, hm]
          rw [← e, D.assoc, h2, D.comp_id] }
    iso := ⟨Refl.η R c'.pt, r, h1, h2⟩
    comm := fun j => Refl.η_lift R (c := F.obj j) (Refl.coneπ c' j) }

/-- The reflection `T c'` of a cocone `c'` under `F ⋙ i` in `D`: apex `T c'.pt`, legs
`c'.ι j ≫ η_{c'.pt}`. -/
def reflectCocone {J : Category.{u₁}} {D : Category.{u}}
    {Pred : D.Obj → Prop} (R : ReflectiveSubcategory D Pred) {F : Functor J (FullSub D Pred)}
    (c' : Cocone (F ⋙ FullSub.incl D Pred)) : Cocone F where
  pt := R.reflector.obj c'.pt
  ι j := D.comp (Refl.coconeι c' j) (Refl.η R c'.pt)
  w {i j} f := by
    show Refl.fs (F.map f) ≫ (Refl.coconeι c' j ≫ Refl.η R c'.pt) =
      Refl.coconeι c' i ≫ Refl.η R c'.pt
    rw [← D.assoc]
    exact congrArg (fun k => k ≫ Refl.η R c'.pt) (c'.w f)

/-- Proposition 5.2.1 (colimits): the reflective subcategory has every colimit that `D`
has. The reflection of a colimit cocone in `D` is a colimit cocone in the subcategory. -/
def reflectCocone_isColimit {J : Category.{u₁}} {D : Category.{u}}
    {Pred : D.Obj → Prop} (R : ReflectiveSubcategory D Pred) {F : Functor J (FullSub D Pred)}
    (c' : Cocone (F ⋙ FullSub.incl D Pred)) (hc' : IsColimit c') :
    IsColimit (reflectCocone R c') where
  desc s := Refl.lift R (c := s.pt) (Refl.colimDescSub hc' s)
  fac s j := by
    show (Refl.coconeι c' j ≫ Refl.η R c'.pt) ≫
      Refl.lift R (c := s.pt) (Refl.colimDescSub hc' s) = Refl.fs (s.ι j)
    rw [D.assoc, Refl.η_lift, Refl.colimDescSub_fac]
  uniq := fun s => by
    show ∀ m : D.Hom (R.reflector.obj c'.pt).1 s.pt.1,
      (∀ j, (Refl.coconeι c' j ≫ Refl.η R c'.pt) ≫ m = Refl.fs (s.ι j)) →
      m = Refl.lift R (c := s.pt) (Refl.colimDescSub hc' s)
    intro m hm
    apply Refl.hom_ext R
    rw [Refl.η_lift]
    apply Refl.colimDescSub_uniq
    intro j
    rw [← D.assoc]
    exact hm j

/-! ## Theorem 5.2.2 -/

namespace Refl

section Thm

variable {D : Category.{u}} {Pred : D.Obj → Prop} (R : ReflectiveSubcategory D Pred)

/-- `e` is local: every `x → e` factors uniquely through the unit `η_x`. -/
def Local (e : D.Obj) : Prop :=
  ∀ (x : D.Obj) (k : D.Hom x e),
    ∃ k' : D.Hom (R.reflector.obj x).1 e, η R x ≫ k' = k ∧
      ∀ k'' : D.Hom (R.reflector.obj x).1 e, η R x ≫ k'' = k → k'' = k'

theorem local_of_sub (c : (FullSub D Pred).Obj) : Local R c.1 :=
  fun _ k => ⟨lift R k, η_lift R k, fun _ h => hom_ext R (by rw [h, η_lift])⟩

theorem local_of_iso {e e' : D.Obj} (j : Iso D e e') (h : Local R e) : Local R e' := by
  intro x k
  obtain ⟨k', hk', hu⟩ := h x (k ≫ j.inv)
  refine ⟨k' ≫ j.hom, by rw [← D.assoc, hk', D.assoc, j.inv_hom, D.comp_id], ?_⟩
  intro k'' h2
  have e : k'' ≫ j.inv = k' := hu _ (by rw [← D.assoc, h2])
  rw [← e, D.assoc, j.inv_hom, D.comp_id]

/-- `f : s → t` is orthogonal to `c`: every `s → c` factors uniquely through `f`. -/
def Orth {s t : D.Obj} (f : D.Hom s t) (c : D.Obj) : Prop :=
  ∀ h : D.Hom s c, ∃ h' : D.Hom t c, f ≫ h' = h ∧ ∀ h'' : D.Hom t c, f ≫ h'' = h → h'' = h'

theorem orth_comp {s t r c : D.Obj} {f : D.Hom s t} {g : D.Hom t r} (hf : Orth f c)
    (hg : Orth g c) : Orth (f ≫ g) c := by
  intro h
  obtain ⟨h1, e1, u1⟩ := hf h
  obtain ⟨h2, e2, u2⟩ := hg h1
  refine ⟨h2, by rw [D.assoc, e2, e1], fun h3 e3 => u2 h3 (u1 _ ?_)⟩
  rw [← D.assoc]
  exact e3

theorem orth_iso {s t c : D.Obj} {f : D.Hom s t} (g : D.Hom t s) (hfg : f ≫ g = D.id s)
    (hgf : g ≫ f = D.id t) : Orth f c := by
  intro h
  refine ⟨g ≫ h, by rw [← D.assoc, hfg, D.id_comp], fun h' e => ?_⟩
  rw [← e, ← D.assoc, hgf, D.id_comp]

theorem map_comp_id (P : BinProducts D) {x y z : D.Obj} (f : D.Hom x y) (g : D.Hom y z)
    (a : D.Obj) : P.map (f ≫ g) (D.id a) = P.map f (D.id a) ≫ P.map g (D.id a) := by
  rw [← P.map_comp, D.id_comp]

/-- If `c^a` is local, then `η_x × 1_a` is orthogonal to `c`. -/
theorem orth_unit_prod (P : BinProducts D) (E : Exponentials D P) {c a : D.Obj}
    (hl : Local R (E.exp a c)) (x : D.Obj) :
    Orth (P.map (η R x) (D.id a)) c := by
  intro h
  obtain ⟨k', hk', hu⟩ := hl x (E.curry h)
  refine ⟨P.map k' (D.id a) ≫ E.ev, ?_, ?_⟩
  · rw [← D.assoc, ← map_comp_id, hk', E.ev_curry]
  · intro h'' e
    have h1 : η R x ≫ E.curry h'' = E.curry h := by
      apply E.curry_uniq
      rw [map_comp_id, D.assoc, E.ev_curry, e]
    rw [← hu _ h1, E.ev_curry]

/-- The symmetry `a × b → b × a`. -/
def swap (P : BinProducts D) (a b : D.Obj) : D.Hom (P.prod a b) (P.prod b a) :=
  P.pair P.snd P.fst

theorem swap_swap (P : BinProducts D) (a b : D.Obj) :
    swap P a b ≫ swap P b a = D.id (P.prod a b) :=
  P.hom_ext (by simp [swap]) (by simp [swap])

theorem map_id_eq_swap (P : BinProducts D) {w y y' : D.Obj} (f : D.Hom y y') :
    P.map (D.id w) f = swap P w y ≫ P.map f (D.id w) ≫ swap P y' w :=
  P.hom_ext (by simp [swap]) (by simp [swap])

theorem map_eq_comp (P : BinProducts D) {x x' y y' : D.Obj} (f : D.Hom x x')
    (g : D.Hom y y') : P.map f g = P.map f (D.id y) ≫ P.map (D.id x') g :=
  P.hom_ext (by simp) (by simp)

/-- Under the exponential-ideal hypothesis, `η_x × η_y` is orthogonal to every object of
the subcategory. -/
theorem orth_unit_prod_prod (P : BinProducts D) (E : Exponentials D P)
    (hI : ∀ (b : (FullSub D Pred).Obj) (a : D.Obj),
      ∃ c : (FullSub D Pred).Obj, Nonempty (Iso D c.1 (E.exp a b.1)))
    (x y : D.Obj) (c : (FullSub D Pred).Obj) :
    Orth (P.map (η R x) (η R y)) c.1 := by
  have hloc : ∀ a : D.Obj, Local R (E.exp a c.1) := by
    intro a
    obtain ⟨c', ⟨j⟩⟩ := hI c a
    exact local_of_iso R j (local_of_sub R c')
  rw [map_eq_comp, map_id_eq_swap]
  exact orth_comp (orth_unit_prod R P E (hloc y) x)
    (orth_comp (orth_iso _ (swap_swap P _ _) (swap_swap P _ _))
      (orth_comp (orth_unit_prod R P E (hloc _) y)
        (orth_iso _ (swap_swap P _ _) (swap_swap P _ _))))

theorem prod_hom_ext {C : Category.{u₁}} {a b : C.Obj} {c : BinaryFan a b}
    (hc : IsProduct c) {w : C.Obj} {m m' : C.Hom w c.pt} (h1 : m ≫ c.fst = m' ≫ c.fst)
    (h2 : m ≫ c.snd = m' ≫ c.snd) : m = m' :=
  (hc.uniq _ _ m h1 h2).trans (hc.uniq _ _ m' rfl rfl).symm

/-- (⇐) If the subcategory is an exponential ideal, the reflector preserves the binary
product `x × y`. -/
theorem preservesProduct_of_ideal (P : BinProducts D) (E : Exponentials D P)
    (hI : ∀ (b : (FullSub D Pred).Obj) (a : D.Obj),
      ∃ c : (FullSub D Pred).Obj, Nonempty (Iso D c.1 (E.exp a b.1)))
    (x y : D.Obj) : Nonempty (IsProduct (R.reflector.mapFan (P.fan x y))) := by
  have horth := orth_unit_prod_prod R P E hI x y
  obtain ⟨ψ, hψ, -⟩ := horth (R.reflector.obj (P.prod x y)) (η R (P.prod x y))
  have n1 : P.fst ≫ η R x = η R (P.prod x y) ≫ Tm R P.fst := η_nat R _
  have n2 : P.snd ≫ η R y = η R (P.prod x y) ≫ Tm R P.snd := η_nat R _
  have k1 : ψ ≫ Tm R P.fst = P.fst := by
    obtain ⟨_, -, u⟩ := horth (R.reflector.obj x) (P.fst ≫ η R x)
    rw [u (ψ ≫ Tm R P.fst) (by rw [← D.assoc, hψ, ← n1]),
      u P.fst (by rw [BinProducts.map_fst])]
  have k2 : ψ ≫ Tm R P.snd = P.snd := by
    obtain ⟨_, -, u⟩ := horth (R.reflector.obj y) (P.snd ≫ η R y)
    rw [u (ψ ≫ Tm R P.snd) (by rw [← D.assoc, hψ, ← n2]),
      u P.snd (by rw [BinProducts.map_snd])]
  have k3 : P.pair (Tm R P.fst) (Tm R P.snd) ≫ ψ =
      D.id (R.reflector.obj (P.prod x y)).1 := by
    refine hom_ext R (x := P.prod x y) (c := R.reflector.obj (P.prod x y)) ?_
    rw [← D.assoc, P.pair_comp, ← n1, ← n2, D.comp_id]
    exact hψ
  refine ⟨{
    lift := fun {w} f g => D.comp (P.pair (fs f) (fs g)) ψ
    lift_fst := fun {w} f g => ?_
    lift_snd := fun {w} f g => ?_
    uniq := fun {w} f g => ?_ }⟩
  · show (P.pair (fs f) (fs g) ≫ ψ) ≫ Tm R P.fst = fs f
    rw [D.assoc, k1, P.pair_fst]
  · show (P.pair (fs f) (fs g) ≫ ψ) ≫ Tm R P.snd = fs g
    rw [D.assoc, k2, P.pair_snd]
  · show ∀ m : D.Hom w.1 (R.reflector.obj (P.prod x y)).1, m ≫ Tm R P.fst = fs f →
      m ≫ Tm R P.snd = fs g → m = P.pair (fs f) (fs g) ≫ ψ
    intro m h1 h2
    rw [← h1, ← h2, ← P.pair_comp, D.assoc, k3, D.comp_id]

/-- (⇒) If the reflector preserves the products `z × a` for `z = b^a`, then the unit
`η_{b^a}` is an isomorphism, so `b^a ≅ i T (b^a)` lies in the subcategory up to
isomorphism. The inverse of `η_{b^a}` is the transpose of
`η ≫ ψ ≫ lift ev : (i T (b^a)) × a → b`, where `ψ` is a retraction of `T (η_{b^a} × 1_a)`. -/
def expIso (P : BinProducts D) (E : Exponentials D P) (b : (FullSub D Pred).Obj) (a : D.Obj)
    (Q : IsProduct (R.reflector.mapFan (P.fan (E.exp a b.1) a))) :
    Iso D (R.reflector.obj (E.exp a b.1)).1 (E.exp a b.1) :=
  let ψ : D.Hom (R.reflector.obj (P.prod (R.reflector.obj (E.exp a b.1)).1 a)).1
      (R.reflector.obj (P.prod (E.exp a b.1) a)).1 :=
    Q.lift (w := R.reflector.obj (P.prod (R.reflector.obj (E.exp a b.1)).1 a))
      (Tm R P.fst ≫ ε R (R.reflector.obj (E.exp a b.1))) (Tm R P.snd)
  have e1 : ψ ≫ Tm R P.fst = Tm R P.fst ≫ ε R (R.reflector.obj (E.exp a b.1)) :=
    Q.lift_fst _ _
  have e2 : ψ ≫ Tm R P.snd = Tm R P.snd := Q.lift_snd _ _
  have φψ : Tm R (P.map (η R (E.exp a b.1)) (D.id a)) ≫ ψ = D.id _ := by
    apply prod_hom_ext Q (w := R.reflector.obj (P.prod (E.exp a b.1) a))
    · show (Tm R (P.map (η R (E.exp a b.1)) (D.id a)) ≫ ψ) ≫ Tm R P.fst =
        D.id _ ≫ Tm R P.fst
      rw [D.assoc, e1, ← D.assoc, ← Tm_comp, BinProducts.map_fst, Tm_comp, D.assoc,
        Tm_η_ε, D.comp_id, D.id_comp]
    · show (Tm R (P.map (η R (E.exp a b.1)) (D.id a)) ≫ ψ) ≫ Tm R P.snd =
        D.id _ ≫ Tm R P.snd
      rw [D.assoc, e2, ← Tm_comp, BinProducts.map_snd, D.comp_id, D.id_comp]
  let r : D.Hom (R.reflector.obj (E.exp a b.1)).1 (E.exp a b.1) :=
    E.curry (η R (P.prod (R.reflector.obj (E.exp a b.1)).1 a) ≫ ψ ≫ lift R (c := b) E.ev)
  have h1 : η R (E.exp a b.1) ≫ r = D.id (E.exp a b.1) := by
    have hid : D.id (E.exp a b.1) = E.curry E.ev :=
      E.curry_uniq _ _ (by rw [P.map_id, D.id_comp])
    rw [hid]
    apply E.curry_uniq
    rw [map_comp_id, D.assoc, E.ev_curry, ← D.assoc, η_nat, D.assoc,
      ← D.assoc (Tm R _) ψ, φψ, D.id_comp, η_lift]
  have h2 : r ≫ η R (E.exp a b.1) = D.id (R.reflector.obj (E.exp a b.1)).1 := by
    refine hom_ext R (x := E.exp a b.1) (c := R.reflector.obj (E.exp a b.1)) ?_
    rw [← D.assoc, h1, D.id_comp, D.comp_id]
  ⟨r, η R (E.exp a b.1), h2, h1⟩

end Thm

end Refl

/-- Theorem 5.2.2 (Freyd, Proposition 1.31; Day's reflection theorem). Let `D` be Cartesian
closed and `R` a reflective full subcategory with reflector `T`. Then `T` preserves binary
products iff the subcategory is an *exponential ideal*: for every `b` in the subcategory and
every `a ∈ D` (arbitrary, not only in the subcategory), `b^a` is isomorphic to an object of
the subcategory.

Correction of the thesis statement: the thesis quantifies only over `a` in the subcategory.
That version is false. Counterexample: `D` = directed graphs (presheaves on the parallel
pair), subcategory = constant presheaves (discrete graphs), reflector `π₀` (connected
components). The subcategory is closed under its own exponentials, but `π₀` does not
preserve products. Here we prove Freyd's correct version with `a ∈ D` arbitrary. -/
theorem reflector_preserves_products_iff_exponential_ideal {D : Category.{u}} (K : CCC D)
    {Pred : D.Obj → Prop} (R : ReflectiveSubcategory D Pred) :
    (∀ x y : D.Obj, Nonempty (IsProduct (R.reflector.mapFan (K.prods.fan x y)))) ↔
      (∀ (b : (FullSub D Pred).Obj) (a : D.Obj),
        ∃ c : (FullSub D Pred).Obj, Nonempty (Iso D c.1 (K.exps.exp a b.1))) := by
  constructor
  · intro hprod b a
    obtain ⟨Q⟩ := hprod (K.exps.exp a b.1) a
    exact ⟨R.reflector.obj (K.exps.exp a b.1), ⟨Refl.expIso R K.prods K.exps b a Q⟩⟩
  · intro hI x y
    exact Refl.preservesProduct_of_ideal R K.prods K.exps hI x y

end Papers.bonilla_nadal_2021.Sec2
