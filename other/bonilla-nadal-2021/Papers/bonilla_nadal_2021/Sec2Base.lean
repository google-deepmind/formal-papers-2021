/-
Copyright (c) 2026 Pedro Bonilla Nadal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/-!
# Master Thesis §5.2: Core Categories, Limits, Slices, and Adjunctions

Formalization of Chapter 5, Section 5.2 of Pedro Bonilla Nadal,
*"Dependent Typing through Closed Cartesian Categories"* (UAM, 2021).
-/

public section

/-
  Ch5Base: shared category-theory library for Chapter 5, Section 5.2.
  Self-contained: uses only Lean 4 `Init`.
-/

universe u v u₁ v₁ u₂ v₂ u₃ v₃

namespace Papers.bonilla_nadal_2021.Sec2

/-! ## Bijections -/

/-- A bijection between two types, given by two inverse functions. -/
structure Bij (α : Sort u) (β : Sort v) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

/-- `∃!` (unique existence); core Lean 4 `Init` has no such notion. -/
@[expose] def ExistsUnique' {α : Sort u} (p : α → Prop) : Prop :=
  ∃ x, p x ∧ ∀ y, p y → y = x

/-! ## Categories -/

/-- A (locally small) category. Composition is written in diagrammatic order:
`f ≫ g` is "first `f`, then `g`". -/
structure Category where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : (a : Obj) → Hom a a
  comp : {a b c : Obj} → Hom a b → Hom b c → Hom a c
  id_comp : ∀ {a b : Obj} (f : Hom a b), comp (id a) f = f
  comp_id : ∀ {a b : Obj} (f : Hom a b), comp f (id b) = f
  assoc : ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)

infixr:80 " ≫ " => Category.comp _

attribute [simp] Category.id_comp Category.comp_id Category.assoc

section CatLemmas
variable {C : Category.{u}}

theorem Category.comp_assoc_left {a b c d : C.Obj} (f : C.Hom a b) (g : C.Hom b c)
    (h : C.Hom c d) : f ≫ g ≫ h = (f ≫ g) ≫ h := (C.assoc f g h).symm

/-- Rewrite helper: if `f ≫ g = h` then `f ≫ g ≫ k = h ≫ k`. -/
theorem Category.reassoc {a b c d : C.Obj} {f : C.Hom a b} {g : C.Hom b c}
    {h : C.Hom a c} (e : f ≫ g = h) (k : C.Hom c d) : f ≫ g ≫ k = h ≫ k := by
  rw [← e, C.assoc]

end CatLemmas

/-- An isomorphism `a ≅ b` in a category. -/
structure Iso (C : Category.{u}) (a b : C.Obj) where
  hom : C.Hom a b
  inv : C.Hom b a
  hom_inv : hom ≫ inv = C.id a
  inv_hom : inv ≫ hom = C.id b

/-- The identity isomorphism. -/
@[expose] def Iso.refl (C : Category.{u}) (a : C.Obj) : Iso C a a :=
  ⟨C.id a, C.id a, by simp, by simp⟩

/-- The inverse isomorphism. -/
@[expose] def Iso.symm {C : Category.{u}} {a b : C.Obj} (i : Iso C a b) : Iso C b a :=
  ⟨i.inv, i.hom, i.inv_hom, i.hom_inv⟩

/-- Composition of isomorphisms. -/
@[expose] def Iso.trans {C : Category.{u}} {a b c : C.Obj} (i : Iso C a b) (j : Iso C b c) :
    Iso C a c :=
  ⟨i.hom ≫ j.hom, j.inv ≫ i.inv,
    by rw [C.assoc, ← C.assoc j.hom, j.hom_inv, C.id_comp, i.hom_inv],
    by rw [C.assoc, ← C.assoc i.inv, i.inv_hom, C.id_comp, j.inv_hom]⟩

/-- A morphism is an isomorphism if it has a two-sided inverse. -/
@[expose] def IsIso {C : Category.{u}} {a b : C.Obj} (f : C.Hom a b) : Prop :=
  ∃ g : C.Hom b a, f ≫ g = C.id a ∧ g ≫ f = C.id b

/-- A monomorphism: left cancellable. -/
@[expose] def Mono {C : Category.{u}} {a b : C.Obj} (f : C.Hom a b) : Prop :=
  ∀ {w : C.Obj} (g h : C.Hom w a), g ≫ f = h ≫ f → g = h

/-! ## Functors and natural transformations -/

/-- A functor between categories. -/
structure Functor (C : Category.{u₁}) (D : Category.{u₂}) where
  obj : C.Obj → D.Obj
  map : {a b : C.Obj} → C.Hom a b → D.Hom (obj a) (obj b)
  map_id : ∀ a : C.Obj, map (C.id a) = D.id (obj a)
  map_comp : ∀ {a b c : C.Obj} (f : C.Hom a b) (g : C.Hom b c),
    map (f ≫ g) = map f ≫ map g

attribute [simp] Functor.map_id Functor.map_comp

/-- The identity functor. -/
@[expose, reducible] def Functor.id (C : Category.{u₁}) : Functor C C where
  obj a := a
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of functors, in diagrammatic order. -/
@[expose, reducible] def Functor.comp {C : Category.{u₁}} {D : Category.{u₂}} {E : Category.{u₃}}
    (F : Functor C D) (G : Functor D E) : Functor C E where
  obj a := G.obj (F.obj a)
  map f := G.map (F.map f)
  map_id a := by simp
  map_comp f g := by simp

infixr:80 " ⋙ " => Functor.comp

/-- A natural transformation `F ⟹ G`. -/
structure NatTrans {C : Category.{u₁}} {D : Category.{u₂}} (F G : Functor C D) where
  app : ∀ a : C.Obj, D.Hom (F.obj a) (G.obj a)
  naturality : ∀ {a b : C.Obj} (f : C.Hom a b), F.map f ≫ app b = app a ≫ G.map f

/-- A natural isomorphism `F ≅ G`. -/
structure NatIso {C : Category.{u₁}} {D : Category.{u₂}} (F G : Functor C D) where
  hom : NatTrans F G
  inv : NatTrans G F
  hom_inv : ∀ a : C.Obj, hom.app a ≫ inv.app a = D.id (F.obj a)
  inv_hom : ∀ a : C.Obj, inv.app a ≫ hom.app a = D.id (G.obj a)

/-! ## Adjunctions -/

/-- An adjunction `F ⊣ G`, as a bijection `D(F c, d) ≅ C(c, G d)` natural in `c` and `d`. -/
structure Adjunction {C : Category.{u₁}} {D : Category.{u₂}}
    (F : Functor C D) (G : Functor D C) where
  homEquiv : ∀ (c : C.Obj) (d : D.Obj), Bij (D.Hom (F.obj c) d) (C.Hom c (G.obj d))
  natL : ∀ {c' c : C.Obj} {d : D.Obj} (f : C.Hom c' c) (g : D.Hom (F.obj c) d),
    (homEquiv c' d).toFun (F.map f ≫ g) = f ≫ (homEquiv c d).toFun g
  natR : ∀ {c : C.Obj} {d d' : D.Obj} (g : D.Hom (F.obj c) d) (h : D.Hom d d'),
    (homEquiv c d').toFun (g ≫ h) = (homEquiv c d).toFun g ≫ G.map h

namespace Adjunction

variable {C : Category.{u₁}} {D : Category.{u₂}} {F : Functor C D} {G : Functor D C}

/-- The unit `c → G (F c)`. -/
@[expose] def unit (adj : Adjunction F G) (c : C.Obj) : C.Hom c (G.obj (F.obj c)) :=
  (adj.homEquiv c (F.obj c)).toFun (D.id (F.obj c))

/-- The counit `F (G d) → d`. -/
@[expose] def counit (adj : Adjunction F G) (d : D.Obj) : D.Hom (F.obj (G.obj d)) d :=
  (adj.homEquiv (G.obj d) d).invFun (C.id (G.obj d))

theorem toFun_eq (adj : Adjunction F G) {c : C.Obj} {d : D.Obj} (g : D.Hom (F.obj c) d) :
    (adj.homEquiv c d).toFun g = adj.unit c ≫ G.map g := by
  have h := adj.natR (D.id (F.obj c)) g
  rw [D.id_comp] at h
  exact h

theorem invFun_natL (adj : Adjunction F G) {c' c : C.Obj} {d : D.Obj} (f : C.Hom c' c)
    (k : C.Hom c (G.obj d)) :
    (adj.homEquiv c' d).invFun (f ≫ k) = F.map f ≫ (adj.homEquiv c d).invFun k := by
  have h := adj.natL f ((adj.homEquiv c d).invFun k)
  rw [(adj.homEquiv c d).right_inv] at h
  rw [← h, (adj.homEquiv c' d).left_inv]

theorem invFun_natR (adj : Adjunction F G) {c : C.Obj} {d d' : D.Obj}
    (k : C.Hom c (G.obj d)) (h : D.Hom d d') :
    (adj.homEquiv c d').invFun (k ≫ G.map h) = (adj.homEquiv c d).invFun k ≫ h := by
  have e := adj.natR ((adj.homEquiv c d).invFun k) h
  rw [(adj.homEquiv c d).right_inv] at e
  rw [← e, (adj.homEquiv c d').left_inv]

theorem invFun_eq (adj : Adjunction F G) {c : C.Obj} {d : D.Obj} (k : C.Hom c (G.obj d)) :
    (adj.homEquiv c d).invFun k = F.map k ≫ adj.counit d := by
  have h := adj.invFun_natL k (C.id (G.obj d))
  rw [C.comp_id] at h
  exact h

theorem toFun_injective (adj : Adjunction F G) {c : C.Obj} {d : D.Obj}
    {g g' : D.Hom (F.obj c) d} (h : (adj.homEquiv c d).toFun g = (adj.homEquiv c d).toFun g') :
    g = g' := by
  rw [← (adj.homEquiv c d).left_inv g, h, (adj.homEquiv c d).left_inv]

theorem invFun_injective (adj : Adjunction F G) {c : C.Obj} {d : D.Obj}
    {k k' : C.Hom c (G.obj d)} (h : (adj.homEquiv c d).invFun k = (adj.homEquiv c d).invFun k') :
    k = k' := by
  rw [← (adj.homEquiv c d).right_inv k, h, (adj.homEquiv c d).right_inv]

/-- Naturality of the unit. -/
theorem unit_naturality (adj : Adjunction F G) {c c' : C.Obj} (f : C.Hom c c') :
    f ≫ adj.unit c' = adj.unit c ≫ G.map (F.map f) := by
  unfold unit
  rw [← adj.natL, ← adj.natR, D.comp_id, D.id_comp]

/-- Naturality of the counit. -/
theorem counit_naturality (adj : Adjunction F G) {d d' : D.Obj} (h : D.Hom d d') :
    F.map (G.map h) ≫ adj.counit d' = adj.counit d ≫ h := by
  rw [← adj.invFun_eq]
  unfold counit
  rw [← adj.invFun_natR, C.id_comp]

/-- Triangle identity `η_{G d} ≫ G ε_d = id`. -/
theorem unit_counit (adj : Adjunction F G) (d : D.Obj) :
    adj.unit (G.obj d) ≫ G.map (adj.counit d) = C.id (G.obj d) := by
  rw [← adj.toFun_eq]
  unfold counit
  rw [(adj.homEquiv _ _).right_inv]

/-- Triangle identity `F η_c ≫ ε_{F c} = id`. -/
theorem counit_unit (adj : Adjunction F G) (c : C.Obj) :
    F.map (adj.unit c) ≫ adj.counit (F.obj c) = D.id (F.obj c) := by
  rw [← adj.invFun_eq]
  unfold unit
  rw [(adj.homEquiv _ _).left_inv]

/-- Build an adjunction `F ⊣ G` from a universal arrow `ε_d : F (G d) → d` for every `d`.
The right adjoint functor `G` is constructed. -/
@[expose] def ofRightUniversal (F : Functor C D) (Gobj : D.Obj → C.Obj)
    (ε : ∀ d : D.Obj, D.Hom (F.obj (Gobj d)) d)
    (lift : ∀ {c : C.Obj} {d : D.Obj}, D.Hom (F.obj c) d → C.Hom c (Gobj d))
    (lift_fac : ∀ {c : C.Obj} {d : D.Obj} (g : D.Hom (F.obj c) d), F.map (lift g) ≫ ε d = g)
    (lift_uniq : ∀ {c : C.Obj} {d : D.Obj} (g : D.Hom (F.obj c) d) (h : C.Hom c (Gobj d)),
      F.map h ≫ ε d = g → h = lift g) :
    (G : Functor D C) ×' Adjunction F G :=
  let G : Functor D C :=
    { obj := Gobj
      map := fun {d d'} h => lift (ε d ≫ h)
      map_id := fun d => (lift_uniq _ _ (by simp)).symm
      map_comp := fun {d d' d''} h k => by
        apply (lift_uniq _ _ _).symm
        rw [F.map_comp, D.assoc, lift_fac, ← D.assoc, lift_fac, D.assoc] }
  ⟨G,
    { homEquiv := fun c d =>
        { toFun := lift
          invFun := fun h => F.map h ≫ ε d
          left_inv := fun g => lift_fac g
          right_inv := fun h => (lift_uniq _ h rfl).symm }
      natL := fun {c' c d} f g => by
        apply (lift_uniq _ _ _).symm
        rw [F.map_comp, D.assoc, lift_fac]
      natR := fun {c d d'} g h => by
        apply (lift_uniq _ _ _).symm
        show F.map (lift g ≫ lift (ε d ≫ h)) ≫ ε d' = g ≫ h
        rw [F.map_comp, D.assoc, lift_fac, ← D.assoc, lift_fac] }⟩

end Adjunction

/-! ## Limits and colimits -/

/-- A terminal object. -/
structure IsTerminal (C : Category.{u}) (t : C.Obj) where
  lift : ∀ x : C.Obj, C.Hom x t
  uniq : ∀ {x : C.Obj} (f g : C.Hom x t), f = g

/-- A cone over a diagram `D : J ⥤ C`. -/
structure Cone {J : Category.{u₁}} {C : Category.{u}} (D : Functor J C) where
  pt : C.Obj
  π : ∀ j : J.Obj, C.Hom pt (D.obj j)
  w : ∀ {i j : J.Obj} (f : J.Hom i j), π i ≫ D.map f = π j

/-- A limit cone: every cone factors uniquely through it. -/
structure IsLimit {J : Category.{u₁}} {C : Category.{u}} {D : Functor J C}
    (c : Cone D) where
  lift : ∀ s : Cone D, C.Hom s.pt c.pt
  fac : ∀ (s : Cone D) (j : J.Obj), lift s ≫ c.π j = s.π j
  uniq : ∀ (s : Cone D) (m : C.Hom s.pt c.pt), (∀ j, m ≫ c.π j = s.π j) → m = lift s

/-- A cocone under a diagram `D : J ⥤ C`. -/
structure Cocone {J : Category.{u₁}} {C : Category.{u}} (D : Functor J C) where
  pt : C.Obj
  ι : ∀ j : J.Obj, C.Hom (D.obj j) pt
  w : ∀ {i j : J.Obj} (f : J.Hom i j), D.map f ≫ ι j = ι i

/-- A colimit cocone. -/
structure IsColimit {J : Category.{u₁}} {C : Category.{u}} {D : Functor J C}
    (c : Cocone D) where
  desc : ∀ s : Cocone D, C.Hom c.pt s.pt
  fac : ∀ (s : Cocone D) (j : J.Obj), c.ι j ≫ desc s = s.ι j
  uniq : ∀ (s : Cocone D) (m : C.Hom c.pt s.pt), (∀ j, c.ι j ≫ m = s.ι j) → m = desc s

/-- The image of a cone under a functor. -/
@[expose] def Functor.mapCone {J : Category.{u₁}} {C : Category.{u}} {E : Category.{u₂}}
    (G : Functor C E) {D : Functor J C} (c : Cone D) : Cone (D ⋙ G) where
  pt := G.obj c.pt
  π j := G.map (c.π j)
  w f := by
    show G.map (c.π _) ≫ G.map (D.map f) = G.map (c.π _)
    rw [← G.map_comp, c.w]

/-- The image of a cocone under a functor. -/
@[expose] def Functor.mapCocone {J : Category.{u₁}} {C : Category.{u}} {E : Category.{u₂}}
    (G : Functor C E) {D : Functor J C} (c : Cocone D) : Cocone (D ⋙ G) where
  pt := G.obj c.pt
  ι j := G.map (c.ι j)
  w f := by
    show G.map (D.map f) ≫ G.map (c.ι _) = G.map (c.ι _)
    rw [← G.map_comp, c.w]

/-- A commutative square over the cospan `f : x → z ← y : g`. -/
structure PullbackCone {C : Category.{u}} {x y z : C.Obj} (f : C.Hom x z)
    (g : C.Hom y z) where
  pt : C.Obj
  fst : C.Hom pt x
  snd : C.Hom pt y
  w : fst ≫ f = snd ≫ g

/-- The square is a pullback. -/
structure IsPullback {C : Category.{u}} {x y z : C.Obj} {f : C.Hom x z} {g : C.Hom y z}
    (c : PullbackCone f g) where
  lift : ∀ {w : C.Obj} (a : C.Hom w x) (b : C.Hom w y), a ≫ f = b ≫ g → C.Hom w c.pt
  lift_fst : ∀ {w : C.Obj} (a : C.Hom w x) (b : C.Hom w y) (h : a ≫ f = b ≫ g),
    lift a b h ≫ c.fst = a
  lift_snd : ∀ {w : C.Obj} (a : C.Hom w x) (b : C.Hom w y) (h : a ≫ f = b ≫ g),
    lift a b h ≫ c.snd = b
  uniq : ∀ {w : C.Obj} (a : C.Hom w x) (b : C.Hom w y) (h : a ≫ f = b ≫ g)
    (m : C.Hom w c.pt), m ≫ c.fst = a → m ≫ c.snd = b → m = lift a b h

theorem IsPullback.hom_ext {C : Category.{u}} {x y z : C.Obj} {f : C.Hom x z}
    {g : C.Hom y z} {c : PullbackCone f g} (hc : IsPullback c) {w : C.Obj}
    {m m' : C.Hom w c.pt} (h1 : m ≫ c.fst = m' ≫ c.fst) (h2 : m ≫ c.snd = m' ≫ c.snd) :
    m = m' := by
  have e : (m ≫ c.fst) ≫ f = (m ≫ c.snd) ≫ g := by rw [C.assoc, C.assoc, c.w]
  rw [hc.uniq _ _ e m rfl rfl, hc.uniq _ _ e m' h1.symm h2.symm]

/-- The image of a pullback square under a functor. -/
@[expose] def Functor.mapPullbackCone {C : Category.{u}} {E : Category.{u₂}} (G : Functor C E)
    {x y z : C.Obj} {f : C.Hom x z} {g : C.Hom y z} (c : PullbackCone f g) :
    PullbackCone (G.map f) (G.map g) where
  pt := G.obj c.pt
  fst := G.map c.fst
  snd := G.map c.snd
  w := by rw [← G.map_comp, ← G.map_comp, c.w]

/-- A fork over the parallel pair `f g : x ⇉ y`. -/
structure Fork {C : Category.{u}} {x y : C.Obj} (f g : C.Hom x y) where
  pt : C.Obj
  ι : C.Hom pt x
  w : ι ≫ f = ι ≫ g

/-- The fork is an equalizer. -/
structure IsEqualizer {C : Category.{u}} {x y : C.Obj} {f g : C.Hom x y} (c : Fork f g) where
  lift : ∀ {w : C.Obj} (k : C.Hom w x), k ≫ f = k ≫ g → C.Hom w c.pt
  fac : ∀ {w : C.Obj} (k : C.Hom w x) (h : k ≫ f = k ≫ g), lift k h ≫ c.ι = k
  uniq : ∀ {w : C.Obj} (k : C.Hom w x) (h : k ≫ f = k ≫ g) (m : C.Hom w c.pt),
    m ≫ c.ι = k → m = lift k h

/-- The image of a fork under a functor. -/
@[expose] def Functor.mapFork {C : Category.{u}} {E : Category.{u₂}} (G : Functor C E)
    {x y : C.Obj} {f g : C.Hom x y} (c : Fork f g) : Fork (G.map f) (G.map g) where
  pt := G.obj c.pt
  ι := G.map c.ι
  w := by rw [← G.map_comp, ← G.map_comp, c.w]

/-- A binary fan (candidate product) of `a` and `b`. -/
structure BinaryFan {C : Category.{u}} (a b : C.Obj) where
  pt : C.Obj
  fst : C.Hom pt a
  snd : C.Hom pt b

/-- The fan is a product. -/
structure IsProduct {C : Category.{u}} {a b : C.Obj} (c : BinaryFan a b) where
  lift : ∀ {w : C.Obj}, C.Hom w a → C.Hom w b → C.Hom w c.pt
  lift_fst : ∀ {w : C.Obj} (f : C.Hom w a) (g : C.Hom w b), lift f g ≫ c.fst = f
  lift_snd : ∀ {w : C.Obj} (f : C.Hom w a) (g : C.Hom w b), lift f g ≫ c.snd = g
  uniq : ∀ {w : C.Obj} (f : C.Hom w a) (g : C.Hom w b) (m : C.Hom w c.pt),
    m ≫ c.fst = f → m ≫ c.snd = g → m = lift f g

/-- The image of a binary fan under a functor. -/
@[expose] def Functor.mapFan {C : Category.{u}} {E : Category.{u₂}} (G : Functor C E)
    {a b : C.Obj} (c : BinaryFan a b) : BinaryFan (G.obj a) (G.obj b) where
  pt := G.obj c.pt
  fst := G.map c.fst
  snd := G.map c.snd

/-- Definition 5.2.1 (finite limits), in the standard form used throughout: a chosen
terminal object and chosen pullbacks of every cospan. (Terminal object + pullbacks
generate all limits over finite index categories.) -/
structure FiniteLimits (C : Category.{u}) where
  terminal : C.Obj
  isTerminal : IsTerminal C terminal
  pullback : ∀ {x y z : C.Obj} (f : C.Hom x z) (g : C.Hom y z), PullbackCone f g
  isPullback : ∀ {x y z : C.Obj} (f : C.Hom x z) (g : C.Hom y z), IsPullback (pullback f g)

/-! ## Chosen binary products, exponentials, Cartesian closed categories -/

/-- Chosen binary products. -/
structure BinProducts (C : Category.{u}) where
  prod : C.Obj → C.Obj → C.Obj
  fst : ∀ {a b : C.Obj}, C.Hom (prod a b) a
  snd : ∀ {a b : C.Obj}, C.Hom (prod a b) b
  pair : ∀ {w a b : C.Obj}, C.Hom w a → C.Hom w b → C.Hom w (prod a b)
  pair_fst : ∀ {w a b : C.Obj} (f : C.Hom w a) (g : C.Hom w b), pair f g ≫ fst = f
  pair_snd : ∀ {w a b : C.Obj} (f : C.Hom w a) (g : C.Hom w b), pair f g ≫ snd = g
  pair_uniq : ∀ {w a b : C.Obj} (f : C.Hom w a) (g : C.Hom w b) (m : C.Hom w (prod a b)),
    m ≫ fst = f → m ≫ snd = g → m = pair f g

attribute [simp] BinProducts.pair_fst BinProducts.pair_snd

namespace BinProducts

variable {C : Category.{u}} (P : BinProducts C)

/-- The functorial action `h × k`. -/
@[expose] def map {a a' b b' : C.Obj} (h : C.Hom a a') (k : C.Hom b b') :
    C.Hom (P.prod a b) (P.prod a' b') :=
  P.pair (P.fst ≫ h) (P.snd ≫ k)

theorem hom_ext {w a b : C.Obj} {m m' : C.Hom w (P.prod a b)}
    (h1 : m ≫ P.fst = m' ≫ P.fst) (h2 : m ≫ P.snd = m' ≫ P.snd) : m = m' := by
  rw [P.pair_uniq _ _ m h1 h2, ← P.pair_uniq _ _ m' rfl rfl]

@[simp] theorem map_fst {a a' b b' : C.Obj} (h : C.Hom a a') (k : C.Hom b b') :
    P.map h k ≫ P.fst = P.fst ≫ h := P.pair_fst _ _

@[simp] theorem map_snd {a a' b b' : C.Obj} (h : C.Hom a a') (k : C.Hom b b') :
    P.map h k ≫ P.snd = P.snd ≫ k := P.pair_snd _ _

@[simp] theorem pair_fst_assoc {w a b c : C.Obj} (f : C.Hom w a) (g : C.Hom w b)
    (r : C.Hom a c) : P.pair f g ≫ P.fst ≫ r = f ≫ r := by
  rw [← C.assoc, P.pair_fst]

@[simp] theorem pair_snd_assoc {w a b c : C.Obj} (f : C.Hom w a) (g : C.Hom w b)
    (r : C.Hom b c) : P.pair f g ≫ P.snd ≫ r = g ≫ r := by
  rw [← C.assoc, P.pair_snd]

@[simp] theorem map_fst_assoc {a a' b b' c : C.Obj} (h : C.Hom a a') (k : C.Hom b b')
    (r : C.Hom a' c) : P.map h k ≫ P.fst ≫ r = P.fst ≫ h ≫ r := by
  rw [← C.assoc, map_fst, C.assoc]

@[simp] theorem map_snd_assoc {a a' b b' c : C.Obj} (h : C.Hom a a') (k : C.Hom b b')
    (r : C.Hom b' c) : P.map h k ≫ P.snd ≫ r = P.snd ≫ k ≫ r := by
  rw [← C.assoc, map_snd, C.assoc]

theorem map_id (a b : C.Obj) : P.map (C.id a) (C.id b) = C.id (P.prod a b) :=
  P.hom_ext (by simp) (by simp)

theorem map_comp {a a' a'' b b' b'' : C.Obj} (h : C.Hom a a') (h' : C.Hom a' a'')
    (k : C.Hom b b') (k' : C.Hom b' b'') :
    P.map (h ≫ h') (k ≫ k') = P.map h k ≫ P.map h' k' :=
  P.hom_ext (by simp) (by simp)

theorem pair_comp {w' w a b : C.Obj} (e : C.Hom w' w) (f : C.Hom w a) (g : C.Hom w b) :
    e ≫ P.pair f g = P.pair (e ≫ f) (e ≫ g) :=
  P.pair_uniq _ _ _ (by simp) (by simp)

theorem pair_map {w a a' b b' : C.Obj} (f : C.Hom w a) (g : C.Hom w b) (h : C.Hom a a')
    (k : C.Hom b b') : P.pair f g ≫ P.map h k = P.pair (f ≫ h) (g ≫ k) :=
  P.pair_uniq _ _ _ (by rw [C.assoc, map_fst, ← C.assoc, pair_fst])
    (by rw [C.assoc, map_snd, ← C.assoc, pair_snd])

/-- The chosen product as a binary fan. -/
@[expose] def fan (a b : C.Obj) : BinaryFan a b := ⟨P.prod a b, P.fst, P.snd⟩

/-- The chosen product fan is a product. -/
@[expose] def fan_isProduct (a b : C.Obj) : IsProduct (P.fan a b) where
  lift f g := P.pair f g
  lift_fst f g := P.pair_fst f g
  lift_snd f g := P.pair_snd f g
  uniq f g m h1 h2 := P.pair_uniq f g m h1 h2

end BinProducts

/-- Chosen exponentials with respect to chosen binary products `P`.
`exp a b` is the exponential object `b^a` ("arrows from `a` to `b`"),
`ev : b^a × a → b`, and `curry` is the exponential transpose. -/
structure Exponentials (C : Category.{u}) (P : BinProducts C) where
  exp : C.Obj → C.Obj → C.Obj
  ev : ∀ {a b : C.Obj}, C.Hom (P.prod (exp a b) a) b
  curry : ∀ {x a b : C.Obj}, C.Hom (P.prod x a) b → C.Hom x (exp a b)
  ev_curry : ∀ {x a b : C.Obj} (g : C.Hom (P.prod x a) b),
    P.map (curry g) (C.id a) ≫ ev = g
  curry_uniq : ∀ {x a b : C.Obj} (g : C.Hom (P.prod x a) b) (h : C.Hom x (exp a b)),
    P.map h (C.id a) ≫ ev = g → h = curry g

/-- A Cartesian closed category structure: terminal object, binary products and
exponentials. -/
structure CCC (C : Category.{u}) where
  terminal : C.Obj
  isTerminal : IsTerminal C terminal
  prods : BinProducts C
  exps : Exponentials C prods

/-- Canonical comparison `F (a × b) → F a × F b`. -/
@[expose] def prodComparison {C : Category.{u₁}} {D : Category.{u₂}} (F : Functor C D)
    (PC : BinProducts C) (PD : BinProducts D) (a b : C.Obj) :
    D.Hom (F.obj (PC.prod a b)) (PD.prod (F.obj a) (F.obj b)) :=
  PD.pair (F.map PC.fst) (F.map PC.snd)

/-- `F` preserves binary products and exponential objects: the canonical comparison maps
`F (a × b) → F a × F b` and `F (b^a) → (F b)^(F a)` are isomorphisms (the inverse of the
first comparison is used to define the second one). -/
structure PreservesExponentials {C : Category.{u₁}} {D : Category.{u₂}}
    (F : Functor C D) (PC : BinProducts C) (EC : Exponentials C PC)
    (PD : BinProducts D) (ED : Exponentials D PD) where
  prodInv : ∀ a b : C.Obj, D.Hom (PD.prod (F.obj a) (F.obj b)) (F.obj (PC.prod a b))
  prodInv_comp : ∀ a b : C.Obj, prodInv a b ≫ prodComparison F PC PD a b = D.id _
  comp_prodInv : ∀ a b : C.Obj, prodComparison F PC PD a b ≫ prodInv a b = D.id _
  expInv : ∀ a b : C.Obj, D.Hom (ED.exp (F.obj a) (F.obj b)) (F.obj (EC.exp a b))
  expInv_comp : ∀ a b : C.Obj,
    expInv a b ≫ ED.curry (prodInv (EC.exp a b) a ≫ F.map EC.ev) = D.id _
  comp_expInv : ∀ a b : C.Obj,
    ED.curry (prodInv (EC.exp a b) a ≫ F.map EC.ev) ≫ expInv a b = D.id _

/-- The Frobenius map `L (w × R y) → L w × y` of an adjunction `L ⊣ R`. -/
@[expose] def frobeniusMap {C : Category.{u₁}} {D : Category.{u₂}} {L : Functor C D}
    {R : Functor D C} (adj : Adjunction L R) (PC : BinProducts C) (PD : BinProducts D)
    (w : C.Obj) (y : D.Obj) :
    D.Hom (L.obj (PC.prod w (R.obj y))) (PD.prod (L.obj w) y) :=
  PD.pair (L.map PC.fst) (L.map PC.snd ≫ adj.counit y)

/-! ## Slice categories -/

/-- An object of the slice `C/a`: an arrow into `a`. -/
structure SliceObj (C : Category.{u}) (a : C.Obj) where
  dom : C.Obj
  hom : C.Hom dom a

/-- A morphism of `C/a`: a commuting triangle. -/
structure SliceHom {C : Category.{u}} {a : C.Obj} (x y : SliceObj C a) where
  h : C.Hom x.dom y.dom
  w : h ≫ y.hom = x.hom

@[ext] theorem SliceHom.ext {C : Category.{u}} {a : C.Obj} {x y : SliceObj C a}
    {f g : SliceHom x y} (e : f.h = g.h) : f = g := by
  cases f; cases g; cases e; rfl

/-- The slice category `C/a`. -/
@[expose, reducible] def Slice (C : Category.{u}) (a : C.Obj) : Category.{u} where
  Obj := SliceObj C a
  Hom x y := SliceHom x y
  id x := ⟨C.id x.dom, C.id_comp _⟩
  comp f g := ⟨f.h ≫ g.h, by rw [C.assoc, g.w, f.w]⟩
  id_comp f := SliceHom.ext (C.id_comp _)
  comp_id f := SliceHom.ext (C.comp_id _)
  assoc f g h := SliceHom.ext (C.assoc _ _ _)

@[simp] theorem Slice.comp_h {C : Category.{u}} {a : C.Obj} {x y z : (Slice C a).Obj}
    (f : (Slice C a).Hom x y) (g : (Slice C a).Hom y z) : (f ≫ g).h = f.h ≫ g.h := rfl

@[simp] theorem Slice.id_h {C : Category.{u}} {a : C.Obj} (x : (Slice C a).Obj) :
    ((Slice C a).id x).h = C.id x.dom := rfl

/-- The forgetful functor `σ_b : C/b → C` (Corollary 5.2.2.1). -/
@[expose, reducible] def sliceForget (C : Category.{u}) (b : C.Obj) : Functor (Slice C b) C where
  obj x := x.dom
  map f := f.h
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `×_b : C → C/b`, `a ↦ (π₂ : a × b → b)`, `g ↦ g × 1_b`. -/
@[expose, reducible] def prodSliceFunctor {C : Category.{u}} (P : BinProducts C) (b : C.Obj) :
    Functor C (Slice C b) where
  obj a := ⟨P.prod a b, P.snd⟩
  map g := ⟨P.map g (C.id b), by rw [P.map_snd, C.comp_id]⟩
  map_id a := SliceHom.ext (P.map_id a b)
  map_comp g g' := SliceHom.ext (by
    show P.map (g ≫ g') (C.id b) = P.map g (C.id b) ≫ P.map g' (C.id b)
    rw [← P.map_comp, C.id_comp])

/-- A universal arrow from `×_b` to `x ∈ C/b`: an object `obj` of `C` with
`ev : ×_b(obj) → x` such that every `×_b(y) → x` factors uniquely as `×_b(h) ≫ ev`.
(This is exactly the data making `x ↦ obj` a right adjoint of `×_b`.) -/
structure ProdRightUniversal {C : Category.{u}} (P : BinProducts C) (b : C.Obj)
    (x : (Slice C b).Obj) where
  obj : C.Obj
  ev : (Slice C b).Hom ((prodSliceFunctor P b).obj obj) x
  lift : ∀ {y : C.Obj}, (Slice C b).Hom ((prodSliceFunctor P b).obj y) x → C.Hom y obj
  lift_fac : ∀ {y : C.Obj} (g : (Slice C b).Hom ((prodSliceFunctor P b).obj y) x),
    (prodSliceFunctor P b).map (lift g) ≫ ev = g
  lift_uniq : ∀ {y : C.Obj} (g : (Slice C b).Hom ((prodSliceFunctor P b).obj y) x)
    (h : C.Hom y obj), (prodSliceFunctor P b).map h ≫ ev = g → h = lift g

/-! ## Structure of slices induced by finite limits -/

section SliceStructure

variable {C : Category.{u}} (L : FiniteLimits C)

/-- The terminal object `1_a : a → a` of `C/a`. -/
@[expose, reducible] def sliceTerminal (a : C.Obj) : (Slice C a).Obj := ⟨a, C.id a⟩

/-- `1_a` is terminal in `C/a`. -/
@[expose] def sliceTerminal_isTerminal (a : C.Obj) : IsTerminal (Slice C a) (sliceTerminal a) where
  lift x := ⟨x.hom, C.comp_id _⟩
  uniq {x} f g := SliceHom.ext (by
    have hf := f.w
    have hg := g.w
    simp only [sliceTerminal, C.comp_id] at hf hg
    rw [hf, hg])

/-- Canonical binary products in `C/a`, computed by the chosen pullbacks of `C`:
`(x → a) × (y → a) = (x ×_a y → a)`. -/
@[expose, reducible] def sliceProducts (a : C.Obj) : BinProducts (Slice C a) where
  prod x y := ⟨(L.pullback x.hom y.hom).pt, (L.pullback x.hom y.hom).fst ≫ x.hom⟩
  fst {x y} := ⟨(L.pullback x.hom y.hom).fst, rfl⟩
  snd {x y} := ⟨(L.pullback x.hom y.hom).snd, (L.pullback x.hom y.hom).w.symm⟩
  pair {w x y} f g := ⟨(L.isPullback x.hom y.hom).lift f.h g.h (by rw [f.w, g.w]),
    by
      show _ ≫ (L.pullback x.hom y.hom).fst ≫ x.hom = w.hom
      rw [← C.assoc, (L.isPullback x.hom y.hom).lift_fst, f.w]⟩
  pair_fst {w x y} f g := SliceHom.ext ((L.isPullback x.hom y.hom).lift_fst _ _ _)
  pair_snd {w x y} f g := SliceHom.ext ((L.isPullback x.hom y.hom).lift_snd _ _ _)
  pair_uniq {w x y} f g m h1 h2 := SliceHom.ext
    ((L.isPullback x.hom y.hom).uniq _ _ _ m.h (congrArg SliceHom.h h1)
      (congrArg SliceHom.h h2))

/-- The pullback (reindexing) functor `f^* : C/b → C/a` for `f : a → b`, using the
chosen pullbacks: `f^*(y → b) = (y ×_b a → a)`. -/
@[expose, reducible] def pullbackFunctor {a b : C.Obj} (f : C.Hom a b) :
    Functor (Slice C b) (Slice C a) where
  obj y := ⟨(L.pullback y.hom f).pt, (L.pullback y.hom f).snd⟩
  map {y y'} k := ⟨(L.isPullback y'.hom f).lift ((L.pullback y.hom f).fst ≫ k.h)
      (L.pullback y.hom f).snd (by rw [C.assoc, k.w, (L.pullback y.hom f).w]),
    (L.isPullback y'.hom f).lift_snd _ _ _⟩
  map_id y := SliceHom.ext (by
    show _ = C.id _
    exact ((L.isPullback y.hom f).uniq _ _ _ _ (by simp) (by simp)).symm)
  map_comp {y y' y''} k k' := SliceHom.ext (by
    apply (L.isPullback y''.hom f).hom_ext
    · show (L.isPullback y''.hom f).lift ((L.pullback y.hom f).fst ≫ (k.h ≫ k'.h)) _ _ ≫ _ =
        ((L.isPullback y'.hom f).lift ((L.pullback y.hom f).fst ≫ k.h) _ _ ≫
          (L.isPullback y''.hom f).lift ((L.pullback y'.hom f).fst ≫ k'.h) _ _) ≫ _
      rw [(L.isPullback y''.hom f).lift_fst, C.assoc, (L.isPullback y''.hom f).lift_fst,
        ← C.assoc ((L.isPullback y'.hom f).lift _ _ _), (L.isPullback y'.hom f).lift_fst,
        C.assoc]
    · show (L.isPullback y''.hom f).lift ((L.pullback y.hom f).fst ≫ (k.h ≫ k'.h)) _ _ ≫ _ =
        ((L.isPullback y'.hom f).lift ((L.pullback y.hom f).fst ≫ k.h) _ _ ≫
          (L.isPullback y''.hom f).lift ((L.pullback y'.hom f).fst ≫ k'.h) _ _) ≫ _
      rw [(L.isPullback y''.hom f).lift_snd, C.assoc, (L.isPullback y''.hom f).lift_snd,
        (L.isPullback y'.hom f).lift_snd])

end SliceStructure

/-- `Σ_f : C/a → C/b` for `f : a → b`, by post-composition with `f` (Remark 5.2.3). -/
@[expose, reducible] def sigmaFunctor {C : Category.{u}} {a b : C.Obj} (f : C.Hom a b) :
    Functor (Slice C a) (Slice C b) where
  obj x := ⟨x.dom, x.hom ≫ f⟩
  map {x y} k := ⟨k.h, by rw [← C.assoc, k.w]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ## Full and reflective subcategories -/

/-- The full subcategory of `D` on the objects satisfying `P`. -/
@[expose, reducible] def FullSub (D : Category.{u}) (P : D.Obj → Prop) : Category.{u} where
  Obj := {x : D.Obj // P x}
  Hom x y := D.Hom x.1 y.1
  id x := D.id x.1
  comp f g := f ≫ g
  id_comp f := D.id_comp f
  comp_id f := D.comp_id f
  assoc f g h := D.assoc f g h

/-- The inclusion `i : C ↪ D` of a full subcategory. -/
@[expose, reducible] def FullSub.incl (D : Category.{u}) (P : D.Obj → Prop) :
    Functor (FullSub D P) D where
  obj x := x.1
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Definition 5.2.7: a full subcategory `i : C ↪ D` (here `C = FullSub D P`) is reflective
if the inclusion `i` has a left adjoint `T ⊣ i` (the reflector). -/
structure ReflectiveSubcategory (D : Category.{u}) (P : D.Obj → Prop) where
  reflector : Functor D (FullSub D P)
  adj : Adjunction reflector (FullSub.incl D P)

end Papers.bonilla_nadal_2021.Sec2
