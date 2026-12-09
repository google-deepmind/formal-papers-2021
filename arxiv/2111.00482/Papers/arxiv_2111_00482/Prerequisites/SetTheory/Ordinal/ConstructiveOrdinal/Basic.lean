module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization; shared prerequisite from arXiv:2501.14542
   imported by arxiv:2111.00482) from: Tom de Jong, Nicolai Kraus, Fredrik Nordvall Forsberg,
   Chuangjie Xu, "Constructive Ordinal Exponentiation", arXiv:2501.14542,
   https://arxiv.org/abs/2501.14542v6.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Order.InitialSeg

/-!
# Constructive Extensional Well-Founded Ordinals

Foundational theory of constructive extensional well-founded ordinals in type theory, following
Taylor and Escardó:

- **Pre-ordinals and initial segments** (`ConstructivePreOrdinal`, `initSeg`): types equipped with
  a transitive, extensional, well-founded strict ordering `lt`, strict initial segments `initSeg`,
  and rigidity of relation isomorphisms (`relIso_subsingleton`, `initSeg_relIso_eq`,
  `initSeg_relIso_self`).
- **Simulations** (`Simulation`): order-preserving initial-segment maps between pre-ordinals,
  uniqueness (`Simulation.subsingleton`), initial-segment restriction (`Simulation.initSegIso`),
  injectivity (`Simulation.injective`), order reflection (`Simulation.reflect_lt`), and
  isomorphism criterion (`Simulation.surjective_iff_exists_relIso`).
- **Constructive ordinals** (`ConstructiveOrd`): isomorphism classes of pre-ordinals with strict
  order `lt`, weak order `le`, constructive poset structure, well-foundedness (`wf`), and the
  Burali–Forti pre-ordinal `preOrdinal : ConstructivePreOrdinal.{u + 1}` (`preOrdinalInitSegIso`).
- **Universe lifting** (`liftPre`, `lift`): lifting across universe levels while preserving and
  reflecting equality, `<`, and `≤`.
- **Concrete ordinals** (`zero`, `one`, `two`, `three`, `ofProp`, `propOrd`, `finOrd`, `omegaOrd`):
  finite ordinals, propositional ordinals `ofProp P`, the ordinal of propositions `propOrd`, and
  `omegaOrd`.
- **Order-theoretic and constructive classifications** (`IsLeast`, `HasLeast`, `HasLeastOrd`,
  `PosSubtype`, `posRel`, `IsTrichotomousLeast`, `HasTrichotomousLeast`, `HasTrichotomousLeastOrd`,
  `IsDetachableLeast`, `HasDetachableLeast`, `HasDetachableLeastOrd`, `PosNonMinSubtype`,
  `posNonMinRel`, `IsDiscretePre`, `IsDiscrete`, `IsTrichotomousPre`, `IsTrichotomous`,
  `ExcludedMiddle`): least elements, positive and non-minimal subtypes, detachable and
  trichotomous least elements, discreteness, trichotomy, and equivalences with excluded middle.

## Main declarations

- `ConstructiveOrdinal.ConstructivePreOrdinal`, `ConstructiveOrdinal.initSeg`,
  `ConstructiveOrdinal.initSeg_relIso_self`, `ConstructiveOrdinal.initSeg_relIso_eq`,
  `ConstructiveOrdinal.relIso_subsingleton`
- `ConstructiveOrdinal.Simulation`, `ConstructiveOrdinal.Simulation.subsingleton`,
  `ConstructiveOrdinal.Simulation.initSegIso`, `ConstructiveOrdinal.Simulation.injective`,
  `ConstructiveOrdinal.Simulation.reflect_lt`,
  `ConstructiveOrdinal.Simulation.toRelIsoOfSurjective`
- `ConstructiveOrdinal.ConstructiveOrd`, `ConstructiveOrdinal.mk`, `ConstructiveOrdinal.sound`,
  `ConstructiveOrdinal.exact`, `ConstructiveOrdinal.lt`, `ConstructiveOrdinal.le`,
  `ConstructiveOrdinal.wf`, `ConstructiveOrdinal.preOrdinal`,
  `ConstructiveOrdinal.preOrdinalInitSegIso`
- `ConstructiveOrdinal.liftPre`, `ConstructiveOrdinal.liftPreRelIso`,
  `ConstructiveOrdinal.lift`, `ConstructiveOrdinal.lift_lt_iff`,
  `ConstructiveOrdinal.lift_le_iff`, `ConstructiveOrdinal.lift_inj`
- `ConstructiveOrdinal.zero`, `ConstructiveOrdinal.one`, `ConstructiveOrdinal.two`,
  `ConstructiveOrdinal.three`, `ConstructiveOrdinal.ofProp`, `ConstructiveOrdinal.propOrd`,
  `ConstructiveOrdinal.propOrdPreInitSegIso`, `ConstructiveOrdinal.finOrd`,
  `ConstructiveOrdinal.omegaOrd`
- `ConstructiveOrdinal.IsLeast`, `ConstructiveOrdinal.HasLeast`,
  `ConstructiveOrdinal.HasLeastOrd`, `ConstructiveOrdinal.PosSubtype`,
  `ConstructiveOrdinal.posRel`, `ConstructiveOrdinal.IsTrichotomousLeast`,
  `ConstructiveOrdinal.HasTrichotomousLeast`, `ConstructiveOrdinal.HasTrichotomousLeastOrd`,
  `ConstructiveOrdinal.IsDetachableLeast`, `ConstructiveOrdinal.HasDetachableLeast`,
  `ConstructiveOrdinal.HasDetachableLeastOrd`, `ConstructiveOrdinal.PosNonMinSubtype`,
  `ConstructiveOrdinal.posNonMinRel`, `ConstructiveOrdinal.IsDiscretePre`,
  `ConstructiveOrdinal.IsDiscrete`, `ConstructiveOrdinal.IsTrichotomousPre`,
  `ConstructiveOrdinal.IsTrichotomous`, `ConstructiveOrdinal.ExcludedMiddle`
-/

@[expose] public section

section Core

universe u v w

namespace ConstructiveOrdinal

/-! ### Constructive Pre-Ordinals and Initial Segments -/

/-- A constructive extensional well-founded pre-ordinal in universe `u`: a type `carrier : Type u`
equipped with a transitive, extensional, well-founded strict ordering `lt`. -/
structure ConstructivePreOrdinal : Type (u + 1) where
  /-- Underlying carrier type of the pre-ordinal. -/
  carrier : Type u
  /-- Strict ordering relation on `carrier`. -/
  lt : carrier → carrier → Prop
  /-- Transitivity of `lt`. -/
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  /-- Extensionality: elements with the same strict predecessors are equal. -/
  ext : ∀ {x y}, (∀ z, lt z x ↔ lt z y) → x = y
  /-- Well-foundedness of `lt`. -/
  wf : WellFounded lt

instance : CoeSort ConstructivePreOrdinal.{u} (Type u) where coe := ConstructivePreOrdinal.carrier

/-- Every element of a `ConstructivePreOrdinal` is irreflexive under `lt`. -/
theorem irrefl (α : ConstructivePreOrdinal.{u}) (x : α) : ¬ α.lt x x :=
  α.wf.induction (C := fun y => ¬ α.lt y y) x fun y IH hy => IH y hy hy

instance (α : ConstructivePreOrdinal.{u}) : Std.Irrefl α.lt where irrefl := irrefl α

/-- The strict ordering `lt` on a `ConstructivePreOrdinal` is asymmetric. -/
theorem asymm (α : ConstructivePreOrdinal.{u}) {x y : α} (hxy : α.lt x y) : ¬ α.lt y x :=
  fun hyx => irrefl α x (α.trans hxy hyx)

instance (α : ConstructivePreOrdinal.{u}) : Std.Asymm α.lt where asymm _ _ := asymm α

instance (α : ConstructivePreOrdinal.{u}) : IsTrans α α.lt where trans _ _ _ := α.trans

/-- Distinctness from strict inequality in a `ConstructivePreOrdinal`. -/
theorem ConstructivePreOrdinal.ne_of_lt (α : ConstructivePreOrdinal.{u}) {x y : α}
    (hxy : α.lt x y) : x ≠ y :=
  fun h => irrefl α x (h ▸ hxy)

/-- The strict initial segment `{x : α // α.lt x a}` below an element `a : α`. -/
def initSeg (α : ConstructivePreOrdinal.{u}) (a : α) : ConstructivePreOrdinal.{u} where
  carrier := {x : α // α.lt x a}
  lt x y := α.lt x.1 y.1
  trans := α.trans
  ext {x y} h := Subtype.ext (α.ext fun z =>
    ⟨fun hz => (h ⟨z, α.trans hz x.2⟩).mp hz, fun hz => (h ⟨z, α.trans hz y.2⟩).mpr hz⟩)
  wf := InvImage.wf Subtype.val α.wf

/-- Unfolding identity for the carrier of `ConstructiveOrdinal.initSeg`. -/
theorem initSeg_carrier_def (α : ConstructivePreOrdinal.{u}) (a : α) :
    (initSeg α a).carrier = {x : α // α.lt x a} := rfl

/-- Strict ordering in `initSeg α a` reduces to `α.lt` on underlying elements. -/
@[simp]
theorem initSeg_lt_iff (α : ConstructivePreOrdinal.{u}) (a : α) (x y : initSeg α a) :
    (initSeg α a).lt x y ↔ α.lt x.1 y.1 := Iff.rfl

/-- Any relation isomorphism between two `ConstructivePreOrdinal`s is unique. -/
instance relIso_subsingleton (α : ConstructivePreOrdinal.{u}) (β : ConstructivePreOrdinal.{v}) :
    Subsingleton (α.lt ≃r β.lt) where
  allEq f g := by
    ext x
    refine α.wf.induction (C := fun a => f a = g a) x fun a IH => β.ext fun b => ?_
    constructor
    · intro hb
      have hza : α.lt (f.symm b) a := f.map_rel_iff.mp (by rw [f.apply_symm_apply]; exact hb)
      rw [← f.apply_symm_apply b, IH (f.symm b) hza]; exact g.map_rel_iff.mpr hza
    · intro hb
      have hza : α.lt (g.symm b) a := g.map_rel_iff.mp (by rw [g.apply_symm_apply]; exact hb)
      rw [← g.apply_symm_apply b, ← IH (g.symm b) hza]; exact f.map_rel_iff.mpr hza

private theorem initSeg_relIso_val_eq {α : ConstructivePreOrdinal.{u}} {a b : α}
    (e : (initSeg α a).lt ≃r (initSeg α b).lt) (x : initSeg α a) : (e x).1 = x.1 := by
  refine (initSeg α a).wf.induction (C := fun y => (e y).1 = y.1) x fun y IH => α.ext fun w => ?_
  constructor
  · intro hw
    let w' : initSeg α b := ⟨w, α.trans hw (e y).2⟩
    have hez : e (e.symm w') = w' := e.apply_symm_apply w'
    have hzy : (initSeg α a).lt (e.symm w') y := e.map_rel_iff.mp (by rw [hez]; exact hw)
    have h1 : (e (e.symm w')).1 = (e.symm w').1 := IH (e.symm w') hzy
    change α.lt (e.symm w').1 y.1 at hzy; rwa [← h1, hez] at hzy
  · intro hw
    let w' : initSeg α a := ⟨w, α.trans hw y.2⟩
    have h1 : (e w').1 = w := IH w' hw
    have h2 : (initSeg α b).lt (e w') (e y) := e.map_rel_iff.mpr hw
    change α.lt (e w').1 (e y).1 at h2; rwa [h1] at h2

/-- If `initSeg α a` and `initSeg α b` are relation-isomorphic, then `a = b`. -/
theorem initSeg_relIso_eq {α : ConstructivePreOrdinal.{u}} {a b : α}
    (e : (initSeg α a).lt ≃r (initSeg α b).lt) : a = b :=
  α.ext fun w =>
    ⟨fun hwa => by
      have h1 := initSeg_relIso_val_eq e ⟨w, hwa⟩; have h2 := (e ⟨w, hwa⟩).2; rwa [h1] at h2,
     fun hwb => by
      have h1 := initSeg_relIso_val_eq e.symm ⟨w, hwb⟩; have h2 := (e.symm ⟨w, hwb⟩).2
      rwa [h1] at h2⟩

/-- No `ConstructivePreOrdinal` is relation-isomorphic to any of its own strict initial
segments. -/
theorem initSeg_relIso_self {α : ConstructivePreOrdinal.{u}} {a : α}
    (e : α.lt ≃r (initSeg α a).lt) : False := by
  have hval : ∀ x : α, (e x).1 = x := by
    intro x
    refine α.wf.induction (C := fun y => (e y).1 = y) x fun y IH => α.ext fun w => ?_
    constructor
    · intro hw
      let w' : initSeg α a := ⟨w, α.trans hw (e y).2⟩
      have hez : e (e.symm w') = w' := e.apply_symm_apply w'
      have hzy : α.lt (e.symm w') y := e.map_rel_iff.mp (by rw [hez]; exact hw)
      have h1 : (e (e.symm w')).1 = e.symm w' := IH (e.symm w') hzy
      rwa [← h1, hez] at hzy
    · intro hw
      have h1 : (e w).1 = w := IH w hw
      have h2 : (initSeg α a).lt (e w) (e y) := e.map_rel_iff.mpr hw
      change α.lt (e w).1 (e y).1 at h2; rwa [h1] at h2
  have ha : α.lt (e a).1 a := (e a).2; rw [hval a] at ha; exact irrefl α a ha

instance (α : ConstructivePreOrdinal.{u}) (a : α) : IsEmpty (α.lt ≃r (initSeg α a).lt) :=
  ⟨initSeg_relIso_self⟩

/-- Congruence of strict initial segments along a relation isomorphism `e : α.lt ≃r β.lt`. -/
def initSegCongr {α : ConstructivePreOrdinal.{u}} {β : ConstructivePreOrdinal.{v}}
    (e : α.lt ≃r β.lt) (a : α) : (initSeg α a).lt ≃r (initSeg β (e a)).lt where
  toFun x := ⟨e x.1, e.map_rel_iff.mpr x.2⟩
  invFun y := ⟨e.symm y.1, e.map_rel_iff.mp (by rw [e.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_rel_iff

/-- Unfolding identity for `ConstructiveOrdinal.initSegCongr`. -/
theorem initSegCongr_def {α : ConstructivePreOrdinal.{u}} {β : ConstructivePreOrdinal.{v}}
    (e : α.lt ≃r β.lt) (a : α) (x : initSeg α a) :
    (initSegCongr e a x).1 = e x.1 := rfl

/-- Application of `ConstructiveOrdinal.initSegCongr`. -/
@[simp] theorem initSegCongr_apply {α : ConstructivePreOrdinal.{u}} {β : ConstructivePreOrdinal.{v}}
    (e : α.lt ≃r β.lt) (a : α) (x : initSeg α a) :
    initSegCongr e a x = ⟨e x.1, e.map_rel_iff.mpr x.2⟩ := rfl

/-- Canonical relation isomorphism identifying `initSeg (initSeg α a) b` with
`initSeg α b.1`. -/
def initSegInitSeg (α : ConstructivePreOrdinal.{u}) (a : α) (b : initSeg α a) :
    (initSeg (initSeg α a) b).lt ≃r (initSeg α b.1).lt where
  toFun x := ⟨x.1.1, x.2⟩; invFun y := ⟨⟨y.1, α.trans y.2 b.2⟩, y.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

/-- Unfolding identity for `ConstructiveOrdinal.initSegInitSeg`. -/
theorem initSegInitSeg_def (α : ConstructivePreOrdinal.{u}) (a : α) (b : initSeg α a)
    (x : initSeg (initSeg α a) b) : (initSegInitSeg α a b x).1 = x.1.1 := rfl

/-- Application of `ConstructiveOrdinal.initSegInitSeg`. -/
@[simp] theorem initSegInitSeg_apply (α : ConstructivePreOrdinal.{u}) (a : α)
    (b : initSeg α a) (x : initSeg (initSeg α a) b) :
    initSegInitSeg α a b x = ⟨x.1.1, x.2⟩ := rfl

/-! ### Simulations -/

/-- A simulation from `α` to `β` is an order-preserving map whose image is downward-closed
below every image point. -/
structure Simulation (α : ConstructivePreOrdinal.{u}) (β : ConstructivePreOrdinal.{v}) :
    Type (max u v) where
  /-- Underlying function of the simulation. -/
  toFun : α → β
  /-- Order preservation along `lt`. -/
  map_lt : ∀ {x y : α}, α.lt x y → β.lt (toFun x) (toFun y)
  /-- Initial-segment downward closure below every image element. -/
  exists_lt : ∀ {x : α} {b : β}, β.lt b (toFun x) → ∃ y : α, α.lt y x ∧ toFun y = b

namespace Simulation

instance (α : ConstructivePreOrdinal.{u}) (β : ConstructivePreOrdinal.{v}) :
    FunLike (Simulation α β) α β where
  coe := Simulation.toFun; coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for simulations. -/
@[ext]
theorem ext {α : ConstructivePreOrdinal.{u}} {β : ConstructivePreOrdinal.{v}}
    {f g : Simulation α β} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- The identity simulation on a `ConstructivePreOrdinal`. -/
def id (α : ConstructivePreOrdinal.{u}) : Simulation α α :=
  ⟨fun x => x, fun h => h, fun h => ⟨_, h, rfl⟩⟩
/-- Unfolding identity for `Simulation.id`. -/
theorem id_def (α : ConstructivePreOrdinal.{u}) : (Simulation.id α : α → α) = _root_.id := rfl
/-- Application of `Simulation.id`. -/
@[simp] theorem id_apply (α : ConstructivePreOrdinal.{u}) (x : α) : Simulation.id α x = x := rfl

/-- Composition of simulations. -/
def comp {α : ConstructivePreOrdinal.{u}} {β : ConstructivePreOrdinal.{v}}
    {γ : ConstructivePreOrdinal.{w}} (g : Simulation β γ) (f : Simulation α β) :
    Simulation α γ where
  toFun x := g (f x); map_lt h := g.map_lt (f.map_lt h)
  exists_lt hc := by
    obtain ⟨b, hb, rfl⟩ := g.exists_lt hc; obtain ⟨y, hy, rfl⟩ := f.exists_lt hb; exact ⟨y, hy, rfl⟩
/-- Unfolding identity for `Simulation.comp`. -/
theorem comp_def {α : ConstructivePreOrdinal.{u}} {β : ConstructivePreOrdinal.{v}}
    {γ : ConstructivePreOrdinal.{w}} (g : Simulation β γ) (f : Simulation α β) :
    (g.comp f : α → γ) = g ∘ f := rfl
/-- Application of `Simulation.comp`. -/
@[simp] theorem comp_apply {α : ConstructivePreOrdinal.{u}} {β : ConstructivePreOrdinal.{v}}
    {γ : ConstructivePreOrdinal.{w}} (g : Simulation β γ) (f : Simulation α β) (x : α) :
    g.comp f x = g (f x) := rfl

/-- View a relation isomorphism `α.lt ≃r β.lt` as a simulation. -/
def ofRelIso {α : ConstructivePreOrdinal.{u}} {β : ConstructivePreOrdinal.{v}}
    (e : α.lt ≃r β.lt) : Simulation α β where
  toFun := e; map_lt := e.map_rel_iff.mpr
  exists_lt hb :=
    ⟨e.symm _, e.map_rel_iff.mp (by rw [e.apply_symm_apply]; exact hb), e.apply_symm_apply _⟩
/-- Unfolding identity for `Simulation.ofRelIso`. -/
theorem ofRelIso_def {α : ConstructivePreOrdinal.{u}} {β : ConstructivePreOrdinal.{v}}
    (e : α.lt ≃r β.lt) : (ofRelIso e : α → β) = e := rfl
/-- Application of `Simulation.ofRelIso`. -/
@[simp] theorem ofRelIso_apply {α : ConstructivePreOrdinal.{u}} {β : ConstructivePreOrdinal.{v}}
    (e : α.lt ≃r β.lt) (x : α) : ofRelIso e x = e x := rfl

/-- Canonical inclusion of `initSeg α a` into `α` as a simulation. -/
def initSeg (α : ConstructivePreOrdinal.{u}) (a : α) :
    Simulation (ConstructiveOrdinal.initSeg α a) α where
  toFun := Subtype.val; map_lt h := h; exists_lt {x b} hb := ⟨⟨b, α.trans hb x.2⟩, hb, rfl⟩
/-- Unfolding identity for `Simulation.initSeg`. -/
theorem initSeg_def (α : ConstructivePreOrdinal.{u}) (a : α) :
    (Simulation.initSeg α a : ConstructiveOrdinal.initSeg α a → α) = Subtype.val := rfl
/-- Application of `Simulation.initSeg`. -/
@[simp] theorem initSeg_apply (α : ConstructivePreOrdinal.{u}) (a : α)
    (x : ConstructiveOrdinal.initSeg α a) : Simulation.initSeg α a x = x.1 := rfl

/-- There is at most one simulation between any two `ConstructivePreOrdinal`s. -/
instance subsingleton (α : ConstructivePreOrdinal.{u}) (β : ConstructivePreOrdinal.{v}) :
    Subsingleton (Simulation α β) where
  allEq f g := by
    ext x; refine α.wf.induction (C := fun a => f a = g a) x fun a IH => β.ext fun b => ?_
    constructor
    · intro hb; obtain ⟨y, hya, hyb⟩ := f.exists_lt hb
      exact ((IH y hya).symm.trans hyb) ▸ g.map_lt hya
    · intro hb; obtain ⟨y, hya, hyb⟩ := g.exists_lt hb
      exact ((IH y hya).trans hyb) ▸ f.map_lt hya

/-- Every simulation is injective. -/
theorem injective {α : ConstructivePreOrdinal.{u}} {β : ConstructivePreOrdinal.{v}}
    (f : Simulation α β) : Function.Injective f := by
  intro x
  refine α.wf.induction (C := fun a => ∀ b, f a = f b → a = b) x fun a IH b hab => α.ext fun z => ?_
  constructor
  · intro hza
    have hfz : β.lt (f z) (f b) := hab ▸ f.map_lt hza
    obtain ⟨w, hwb, hfw⟩ := f.exists_lt hfz; exact (IH z hza w hfw.symm) ▸ hwb
  · intro hzb
    have hfz : β.lt (f z) (f a) := hab.symm ▸ f.map_lt hzb
    obtain ⟨w, hwa, hfw⟩ := f.exists_lt hfz; exact (IH w hwa z hfw) ▸ hwa

/-- Every simulation reflects the strict ordering `lt`. -/
theorem reflect_lt {α : ConstructivePreOrdinal.{u}} {β : ConstructivePreOrdinal.{v}}
    (f : Simulation α β) {x y : α} (h : β.lt (f x) (f y)) : α.lt x y := by
  obtain ⟨z, hzy, hfz⟩ := f.exists_lt h; rwa [f.injective hfz] at hzy

/-- A simulation restricts to a relation isomorphism between initial segments. -/
noncomputable def initSegIso {α : ConstructivePreOrdinal.{u}} {β : ConstructivePreOrdinal.{v}}
    (f : Simulation α β) (a : α) :
    (ConstructiveOrdinal.initSeg α a).lt ≃r (ConstructiveOrdinal.initSeg β (f a)).lt where
  toFun x := ⟨f x.1, f.map_lt x.2⟩
  invFun y := ⟨Classical.choose (f.exists_lt y.2), (Classical.choose_spec (f.exists_lt y.2)).1⟩
  left_inv x := Subtype.ext (f.injective (Classical.choose_spec (f.exists_lt (f.map_lt x.2))).2)
  right_inv y := Subtype.ext (Classical.choose_spec (f.exists_lt y.2)).2
  map_rel_iff' := ⟨fun h => f.reflect_lt h, fun h => f.map_lt h⟩
/-- Unfolding identity for `Simulation.initSegIso`. -/
theorem initSegIso_def {α : ConstructivePreOrdinal.{u}} {β : ConstructivePreOrdinal.{v}}
    (f : Simulation α β) (a : α) (x : ConstructiveOrdinal.initSeg α a) :
    (f.initSegIso a x).1 = f x.1 := rfl
/-- Application of `Simulation.initSegIso`. -/
@[simp] theorem initSegIso_apply {α : ConstructivePreOrdinal.{u}} {β : ConstructivePreOrdinal.{v}}
    (f : Simulation α β) (a : α) (x : ConstructiveOrdinal.initSeg α a) :
    f.initSegIso a x = ⟨f x.1, f.map_lt x.2⟩ := rfl

/-- A surjective simulation upgrades to a relation isomorphism. -/
noncomputable def toRelIsoOfSurjective {α : ConstructivePreOrdinal.{u}}
    {β : ConstructivePreOrdinal.{v}} (f : Simulation α β) (hf : Function.Surjective f) :
    α.lt ≃r β.lt where
  toEquiv := Equiv.ofBijective f ⟨f.injective, hf⟩
  map_rel_iff' := ⟨fun h => f.reflect_lt h, fun h => f.map_lt h⟩
/-- Unfolding identity for `Simulation.toRelIsoOfSurjective`. -/
theorem toRelIsoOfSurjective_def {α : ConstructivePreOrdinal.{u}}
    {β : ConstructivePreOrdinal.{v}} (f : Simulation α β) (hf : Function.Surjective f) :
    (f.toRelIsoOfSurjective hf : α → β) = f := rfl
/-- Application of `Simulation.toRelIsoOfSurjective`. -/
@[simp] theorem toRelIsoOfSurjective_apply {α : ConstructivePreOrdinal.{u}}
    {β : ConstructivePreOrdinal.{v}} (f : Simulation α β) (hf : Function.Surjective f)
    (x : α) : f.toRelIsoOfSurjective hf x = f x := rfl

/-- Existence of a surjective simulation from `α` to `β` is equivalent to existence of a
relation isomorphism `α.lt ≃r β.lt`. -/
theorem surjective_iff_exists_relIso (α : ConstructivePreOrdinal.{u})
    (β : ConstructivePreOrdinal.{v}) :
    (∃ f : Simulation α β, Function.Surjective f) ↔ Nonempty (α.lt ≃r β.lt) :=
  ⟨fun ⟨f, hf⟩ => ⟨f.toRelIsoOfSurjective hf⟩, fun ⟨e⟩ => ⟨Simulation.ofRelIso e, e.surjective⟩⟩

end Simulation

/-! ### Quotient Type `ConstructiveOrd`, Order Structure, and `preOrdinal` -/

/-- Setoid on `ConstructivePreOrdinal.{u}` given by existence of a relation isomorphism. -/
def ConstructivePreOrdinal.setoid : Setoid ConstructivePreOrdinal.{u} where
  r α β := Nonempty (α.lt ≃r β.lt)
  iseqv := ⟨fun α => ⟨RelIso.refl α.lt⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩
/-- Unfolding identity for `ConstructivePreOrdinal.setoid`. -/
theorem ConstructivePreOrdinal.setoid_def :
    ConstructivePreOrdinal.setoid.{u}.r = fun α β => Nonempty (α.lt ≃r β.lt) := rfl
/-- Equivalence in `ConstructivePreOrdinal.setoid` is existence of a relation isomorphism. -/
@[simp] theorem ConstructivePreOrdinal.setoid_iff (α β : ConstructivePreOrdinal.{u}) :
    ConstructivePreOrdinal.setoid.r α β ↔ Nonempty (α.lt ≃r β.lt) := Iff.rfl

/-- Constructive ordinals in universe `u`, defined as isomorphism classes of
`ConstructivePreOrdinal.{u}`. -/
def ConstructiveOrd : Type (u + 1) := Quotient ConstructivePreOrdinal.setoid.{u}
/-- Quotient projection sending a `ConstructivePreOrdinal.{u}` to its isomorphism class in
`ConstructiveOrd.{u}`. -/
def mk (α : ConstructivePreOrdinal.{u}) : ConstructiveOrd.{u} :=
  Quotient.mk ConstructivePreOrdinal.setoid α
/-- Unfolding identity for `ConstructiveOrdinal.mk`. -/
theorem mk_def (α : ConstructivePreOrdinal.{u}) :
    mk α = Quotient.mk ConstructivePreOrdinal.setoid α := rfl
/-- Relation-isomorphic pre-ordinals define the same `ConstructiveOrd`. -/
theorem sound {α β : ConstructivePreOrdinal.{u}} (e : α.lt ≃r β.lt) : mk α = mk β :=
  Quotient.sound ⟨e⟩
/-- Equal `ConstructiveOrd`s have relation-isomorphic pre-ordinal representatives. -/
theorem exact {α β : ConstructivePreOrdinal.{u}} (h : mk α = mk β) : Nonempty (α.lt ≃r β.lt) :=
  Quotient.exact h

/-- Strict ordering on `ConstructiveOrd.{u}`, where `mk α < mk β` holds when `α` is isomorphic
to a strict initial segment of `β`. -/
def lt : ConstructiveOrd.{u} → ConstructiveOrd.{u} → Prop :=
  Quotient.lift₂ (fun α β : ConstructivePreOrdinal.{u} =>
    ∃ b : β, Nonempty (α.lt ≃r (initSeg β b).lt))
    fun _ _ _ _ ⟨eα⟩ ⟨eβ⟩ => propext
      ⟨fun ⟨b, ⟨f⟩⟩ => ⟨eβ b, ⟨eα.symm.trans (f.trans (initSegCongr eβ b))⟩⟩,
       fun ⟨b, ⟨f⟩⟩ => ⟨eβ.symm b, ⟨eα.trans (f.trans (by simpa using initSegCongr eβ.symm b))⟩⟩⟩

/-- Weak ordering on `ConstructiveOrd.{u}`, where `mk α ≤ mk β` holds when there exists a
simulation from `α` to `β`. -/
def le : ConstructiveOrd.{u} → ConstructiveOrd.{u} → Prop :=
  Quotient.lift₂ (fun α β : ConstructivePreOrdinal.{u} => Nonempty (Simulation α β))
    fun _ _ _ _ ⟨eα⟩ ⟨eβ⟩ => propext
      ⟨fun ⟨f⟩ => ⟨(Simulation.ofRelIso eβ).comp (f.comp (Simulation.ofRelIso eα.symm))⟩,
       fun ⟨f⟩ => ⟨(Simulation.ofRelIso eβ.symm).comp (f.comp (Simulation.ofRelIso eα))⟩⟩

instance instLEConstructiveOrd : LE ConstructiveOrd.{u} := ⟨le⟩
instance instLTConstructiveOrd : LT ConstructiveOrd.{u} := ⟨lt⟩

/-- Unfolding identity for `<` on `ConstructiveOrd`. -/
theorem lt_def (x y : ConstructiveOrd.{u}) : (x < y) = lt x y := rfl
/-- Characterization of `<` on quotient representatives `mk α` and `mk β`. -/
@[simp] theorem lt_mk_iff {α β : ConstructivePreOrdinal.{u}} :
    mk α < mk β ↔ ∃ b : β, Nonempty (α.lt ≃r (initSeg β b).lt) := Iff.rfl
/-- Every strict initial segment `initSeg α a` represents an ordinal strictly below `mk α`. -/
theorem mk_initSeg_lt (α : ConstructivePreOrdinal.{u}) (a : α) : mk (initSeg α a) < mk α :=
  ⟨a, ⟨RelIso.refl _⟩⟩
/-- Unfolding identity for `≤` on `ConstructiveOrd`. -/
theorem le_def (x y : ConstructiveOrd.{u}) : (x ≤ y) = le x y := rfl
/-- Characterization of `≤` on quotient representatives `mk α` and `mk β`. -/
@[simp] theorem le_mk_iff {α β : ConstructivePreOrdinal.{u}} :
    mk α ≤ mk β ↔ Nonempty (Simulation α β) := Iff.rfl

/-- Reflexivity of `≤` on `ConstructiveOrd`. -/
@[refl]
theorem le_refl (x : ConstructiveOrd.{u}) : x ≤ x := by
  rcases Quotient.exists_rep x with ⟨α, rfl⟩
  exact ⟨Simulation.id α⟩

/-- Reflexivity of `≤` on `ConstructiveOrd` with an implicit argument. -/
theorem le_rfl {x : ConstructiveOrd.{u}} : x ≤ x := le_refl x

/-- Weak inequality from equality `x = y → x ≤ y`. -/
theorem le_of_eq {x y : ConstructiveOrd.{u}} (h : x = y) : x ≤ y := h ▸ le_refl x

/-- Weak inequality from equality `x = y → y ≤ x`. -/
theorem ge_of_eq {x y : ConstructiveOrd.{u}} (h : x = y) : y ≤ x := h ▸ le_refl x

/-- Transitivity of `≤` on `ConstructiveOrd`. -/
theorem le_trans {x y z : ConstructiveOrd.{u}} : x ≤ y → y ≤ z → x ≤ z := by
  rcases Quotient.exists_rep x with ⟨α, rfl⟩
  rcases Quotient.exists_rep y with ⟨β, rfl⟩
  rcases Quotient.exists_rep z with ⟨γ, rfl⟩
  intro hxy hyz
  obtain ⟨f⟩ := le_mk_iff.mp hxy
  obtain ⟨g⟩ := le_mk_iff.mp hyz
  exact ⟨g.comp f⟩

/-- Antisymmetry of `≤` on `ConstructiveOrd`. -/
theorem le_antisymm {x y : ConstructiveOrd.{u}} : x ≤ y → y ≤ x → x = y := by
  rcases Quotient.exists_rep x with ⟨α, rfl⟩
  rcases Quotient.exists_rep y with ⟨β, rfl⟩
  intro hxy hyx
  obtain ⟨f⟩ := le_mk_iff.mp hxy
  obtain ⟨g⟩ := le_mk_iff.mp hyx
  have hfg : f.comp g = Simulation.id β := Subsingleton.elim _ _
  exact sound (f.toRelIsoOfSurjective fun b => ⟨g b, DFunLike.congr_fun hfg b⟩)

/-- Strict ordering `<` on `ConstructiveOrd` is irreflexive. -/
theorem lt_irrefl (x : ConstructiveOrd.{u}) : ¬ x < x := by
  rcases Quotient.exists_rep x with ⟨α, rfl⟩
  rintro ⟨a, ⟨e⟩⟩
  exact initSeg_relIso_self e

/-- Strict ordering `<` on `ConstructiveOrd` is transitive. -/
theorem lt_trans {x y z : ConstructiveOrd.{u}} : x < y → y < z → x < z := by
  rcases Quotient.exists_rep x with ⟨α, rfl⟩
  rcases Quotient.exists_rep y with ⟨β, rfl⟩
  rcases Quotient.exists_rep z with ⟨γ, rfl⟩
  rintro ⟨b, ⟨f⟩⟩ ⟨c, ⟨g⟩⟩
  exact ⟨(g b).1, ⟨f.trans ((initSegCongr g b).trans (initSegInitSeg γ c (g b)))⟩⟩

/-- Mixed strict-weak transitivity `x < y → y ≤ z → x < z` on `ConstructiveOrd`. -/
theorem lt_of_lt_of_le {x y z : ConstructiveOrd.{u}} : x < y → y ≤ z → x < z := by
  rcases Quotient.exists_rep x with ⟨α, rfl⟩
  rcases Quotient.exists_rep y with ⟨β, rfl⟩
  rcases Quotient.exists_rep z with ⟨γ, rfl⟩
  intro hxy hyz
  obtain ⟨b, ⟨e⟩⟩ := lt_mk_iff.mp hxy
  obtain ⟨f⟩ := le_mk_iff.mp hyz
  exact ⟨f b, ⟨e.trans (f.initSegIso b)⟩⟩

/-- Strict inequality implies weak inequality on `ConstructiveOrd`. -/
theorem le_of_lt {x y : ConstructiveOrd.{u}} (h : x < y) : x ≤ y := by
  rcases Quotient.exists_rep x with ⟨α, rfl⟩
  rcases Quotient.exists_rep y with ⟨β, rfl⟩
  obtain ⟨b, ⟨e⟩⟩ := lt_mk_iff.mp h
  exact ⟨(Simulation.initSeg β b).comp (Simulation.ofRelIso e)⟩

/-- Strict inequality precludes the reversed weak inequality on `ConstructiveOrd`. -/
theorem not_le_of_lt {x y : ConstructiveOrd.{u}} (h : x < y) : ¬ y ≤ x :=
  fun hyx => lt_irrefl x (lt_of_lt_of_le h hyx)

/-- Strict ordering `<` on `ConstructiveOrd` is asymmetric. -/
theorem lt_asymm {x y : ConstructiveOrd.{u}} (h : x < y) : ¬ y < x :=
  fun hyx => lt_irrefl x (lt_trans h hyx)

/-- Strict inequality `x < y` implies `x ≠ y` on `ConstructiveOrd`. -/
theorem ne_of_lt {x y : ConstructiveOrd.{u}} (h : x < y) : x ≠ y :=
  fun heq => lt_irrefl x (heq ▸ h)

/-- Reverse strict inequality `y < x` implies `x ≠ y` on `ConstructiveOrd`. -/
theorem ne_of_gt {x y : ConstructiveOrd.{u}} (h : y < x) : x ≠ y :=
  (ne_of_lt h).symm

instance instTransConstructiveOrdLE :
    Trans (· ≤ · : ConstructiveOrd.{u} → ConstructiveOrd.{u} → Prop) (· ≤ ·) (· ≤ ·) :=
  ⟨le_trans⟩

instance instTransConstructiveOrdLTLT :
    Trans (· < · : ConstructiveOrd.{u} → ConstructiveOrd.{u} → Prop) (· < ·) (· < ·) :=
  ⟨lt_trans⟩

instance instTransConstructiveOrdLTLE :
    Trans (· < · : ConstructiveOrd.{u} → ConstructiveOrd.{u} → Prop) (· ≤ ·) (· < ·) :=
  ⟨lt_of_lt_of_le⟩

/-- Constructive principle of excluded middle `∀ P : Prop, P ∨ ¬ P`. -/
def ExcludedMiddle : Prop := ∀ P : Prop, P ∨ ¬ P
/-- Unfolding identity for `ConstructiveOrdinal.ExcludedMiddle`. -/
theorem excludedMiddle_def : ExcludedMiddle = ∀ P : Prop, P ∨ ¬ P := rfl
/-- Characterization of `ConstructiveOrdinal.ExcludedMiddle`. -/
theorem excludedMiddle_iff : ExcludedMiddle ↔ ∀ P : Prop, P ∨ ¬ P := Iff.rfl

/-- A pre-ordinal `α` is trichotomous if `α.lt x y ∨ x = y ∨ α.lt y x` holds constructively for
all `x, y : α`. -/
def IsTrichotomousPre (α : ConstructivePreOrdinal.{u}) : Prop :=
  ∀ x y : α, α.lt x y ∨ x = y ∨ α.lt y x
/-- Unfolding identity for `ConstructiveOrdinal.IsTrichotomousPre`. -/
theorem isTrichotomousPre_def (α : ConstructivePreOrdinal.{u}) :
    IsTrichotomousPre α = ∀ x y : α, α.lt x y ∨ x = y ∨ α.lt y x := rfl
/-- Characterization of `ConstructiveOrdinal.IsTrichotomousPre`. -/
theorem isTrichotomousPre_iff (α : ConstructivePreOrdinal.{u}) :
    IsTrichotomousPre α ↔ ∀ x y : α, α.lt x y ∨ x = y ∨ α.lt y x := Iff.rfl

/-- Under `ExcludedMiddle`, every `ConstructivePreOrdinal` is trichotomous. -/
theorem isTrichotomousPre_of_excludedMiddle (hem : ExcludedMiddle)
    (α : ConstructivePreOrdinal.{u}) : IsTrichotomousPre α := by
  intro x
  refine α.wf.induction (C := fun a => ∀ b, α.lt a b ∨ a = b ∨ α.lt b a) x fun a IHa y => ?_
  refine α.wf.induction (C := fun b => α.lt a b ∨ a = b ∨ α.lt b a) y fun b IHb => ?_
  rcases hem (∃ a', α.lt a' a ∧ (a' = b ∨ α.lt b a')) with ⟨a', ha'a, heq | hba'⟩ | ha
  · subst heq; exact Or.inr (Or.inr ha'a)
  · exact Or.inr (Or.inr (α.trans hba' ha'a))
  · rcases hem (∃ b', α.lt b' b ∧ (a = b' ∨ α.lt a b')) with ⟨b', hb'b, heq | hab'⟩ | hb
    · subst heq; exact Or.inl hb'b
    · exact Or.inl (α.trans hab' hb'b)
    · refine Or.inr (Or.inl (α.ext fun z => ⟨fun hza => ?_, fun hzb => ?_⟩))
      · rcases IHa z hza b with hzb | heq | hbz
        · exact hzb
        · exact False.elim (ha ⟨z, hza, Or.inl heq⟩)
        · exact False.elim (ha ⟨z, hza, Or.inr hbz⟩)
      · rcases IHb z hzb with haz | heq | hza
        · exact False.elim (hb ⟨z, hzb, Or.inr haz⟩)
        · exact False.elim (hb ⟨z, hzb, Or.inl heq⟩)
        · exact hza

private theorem acc_mk_initSeg (α : ConstructivePreOrdinal.{u}) (a : α) :
    Acc ((· < ·) : ConstructiveOrd.{u} → ConstructiveOrd.{u} → Prop) (mk (initSeg α a)) := by
  refine α.wf.induction
    (C := fun x => Acc ((· < ·) : ConstructiveOrd.{u} → ConstructiveOrd.{u} → Prop)
      (mk (initSeg α x))) a fun x IH => Acc.intro _ fun y hy => ?_
  rcases Quotient.exists_rep y with ⟨γ, rfl⟩
  change mk γ < mk (initSeg α x) at hy; obtain ⟨b, ⟨e⟩⟩ := lt_mk_iff.mp hy
  change Acc ((· < ·) : ConstructiveOrd.{u} → ConstructiveOrd.{u} → Prop) (mk γ)
  rw [sound (e.trans (initSegInitSeg α x b))]; exact IH b.1 b.2

/-- Strict ordering `<` on `ConstructiveOrd.{u}` is well-founded. -/
theorem wf : WellFounded ((· < ·) : ConstructiveOrd.{u} → ConstructiveOrd.{u} → Prop) := by
  refine ⟨fun x => ?_⟩
  rcases Quotient.exists_rep x with ⟨α, rfl⟩
  refine Acc.intro _ fun y hy => ?_
  rcases Quotient.exists_rep y with ⟨γ, rfl⟩
  change mk γ < mk α at hy; obtain ⟨a, ⟨e⟩⟩ := lt_mk_iff.mp hy
  change Acc ((· < ·) : ConstructiveOrd.{u} → ConstructiveOrd.{u} → Prop) (mk γ)
  rw [sound e]; exact acc_mk_initSeg α a

instance : WellFoundedLT ConstructiveOrd.{u} := ⟨wf.apply⟩

private theorem initSeg_relIso_lt {α : ConstructivePreOrdinal.{u}} {β : ConstructivePreOrdinal.{v}}
    {a₁ a₂ : α} (ha : α.lt a₁ a₂) {b₁ b₂ : β}
    (ea₁ : (initSeg α a₁).lt ≃r (initSeg β b₁).lt)
    (ea₂ : (initSeg α a₂).lt ≃r (initSeg β b₂).lt) : β.lt b₁ b₂ := by
  let u₁ : initSeg α a₂ := ⟨a₁, ha⟩
  have e₁ : (initSeg α a₁).lt ≃r (initSeg (initSeg α a₂) u₁).lt := (initSegInitSeg α a₂ u₁).symm
  have e₂ : (initSeg (initSeg α a₂) u₁).lt ≃r (initSeg (initSeg β b₂) (ea₂ u₁)).lt :=
    initSegCongr ea₂ u₁
  have e₃ : (initSeg (initSeg β b₂) (ea₂ u₁)).lt ≃r (initSeg β (ea₂ u₁).1).lt :=
    initSegInitSeg β b₂ (ea₂ u₁)
  exact (initSeg_relIso_eq (ea₁.symm.trans (e₁.trans (e₂.trans e₃)))) ▸ (ea₂ u₁).2

/-- The large constructive pre-ordinal `ConstructivePreOrdinal.{u + 1}` whose carrier is
`ConstructiveOrd.{u}` and whose ordering is `<`. -/
def preOrdinal : ConstructivePreOrdinal.{u + 1} where
  carrier := ConstructiveOrd.{u}
  lt := (· < ·)
  trans := lt_trans
  ext {x y} h := by
    rcases Quotient.exists_rep x with ⟨α, rfl⟩
    rcases Quotient.exists_rep y with ⟨β, rfl⟩
    have hα : ∀ a : α, ∃ b : β, Nonempty ((initSeg α a).lt ≃r (initSeg β b).lt) :=
      fun a => lt_mk_iff.mp ((h (mk (initSeg α a))).mp (mk_initSeg_lt α a))
    have hβ : ∀ b : β, ∃ a : α, Nonempty ((initSeg β b).lt ≃r (initSeg α a).lt) :=
      fun b => lt_mk_iff.mp ((h (mk (initSeg β b))).mpr (mk_initSeg_lt β b))
    let f : α → β := fun a => Classical.choose (hα a)
    let g : β → α := fun b => Classical.choose (hβ b)
    let ea : ∀ a : α, (initSeg α a).lt ≃r (initSeg β (f a)).lt :=
      fun a => Classical.choice (Classical.choose_spec (hα a))
    let eb : ∀ b : β, (initSeg β b).lt ≃r (initSeg α (g b)).lt :=
      fun b => Classical.choice (Classical.choose_spec (hβ b))
    have hgf : ∀ a : α, g (f a) = a :=
      fun a => (initSeg_relIso_eq ((ea a).trans (eb (f a)))).symm
    have hfg : ∀ b : β, f (g b) = b :=
      fun b => (initSeg_relIso_eq ((eb b).trans (ea (g b)))).symm
    exact sound {
      toFun := f, invFun := g, left_inv := hgf, right_inv := hfg
      map_rel_iff' := fun {a₁ a₂} =>
        ⟨fun hlt => by
            rw [← hgf a₁, ← hgf a₂]; exact initSeg_relIso_lt hlt (eb (f a₁)) (eb (f a₂)),
         fun hlt => initSeg_relIso_lt hlt (ea a₁) (ea a₂)⟩ }
  wf := wf

/-- Unfolding identity for `ConstructiveOrdinal.preOrdinal`. -/
theorem preOrdinal_def : preOrdinal.{u}.carrier = ConstructiveOrd.{u} := rfl
/-- Strict ordering in `preOrdinal.{u}` reduces to `<` on `ConstructiveOrd.{u}`. -/
@[simp] theorem preOrdinal_lt_iff (x y : ConstructiveOrd.{u}) :
    preOrdinal.{u}.lt x y ↔ x < y := Iff.rfl

theorem preOrdinal_lt_exists {α : ConstructivePreOrdinal.{u}}
    (y : initSeg preOrdinal.{u} (mk α)) :
    ∃ a : α, (mk (initSeg α a) : preOrdinal.{u}) = y.1 := by
  let z : ConstructiveOrd.{u} := y.1; have hz : z < mk α := y.2
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep z; have hγ' : mk γ = z := hγ; rw [← hγ'] at hz
  obtain ⟨a, ⟨e⟩⟩ := lt_mk_iff.mp hz
  exact ⟨a, by change mk (initSeg α a) = z; rw [← hγ']; exact sound e.symm⟩

/-- Canonical relation isomorphism between any small pre-ordinal `α : ConstructivePreOrdinal.{u}`
and the initial segment `initSeg preOrdinal.{u} (mk α)`. -/
noncomputable def preOrdinalInitSegIso (α : ConstructivePreOrdinal.{u}) :
    α.lt ≃r (initSeg preOrdinal.{u} (mk α)).lt where
  toFun a := ⟨mk (initSeg α a), mk_initSeg_lt α a⟩
  invFun y := Classical.choose (preOrdinal_lt_exists y)
  left_inv a := by
    have h := Classical.choose_spec
      (preOrdinal_lt_exists ⟨mk (initSeg α a), mk_initSeg_lt α a⟩)
    have h' : mk (initSeg α (Classical.choose
        (preOrdinal_lt_exists ⟨mk (initSeg α a), mk_initSeg_lt α a⟩))) = mk (initSeg α a) := h
    exact initSeg_relIso_eq (Classical.choice (exact h'))
  right_inv y := Subtype.ext (Classical.choose_spec (preOrdinal_lt_exists y))
  map_rel_iff' := fun {a₁ a₂} =>
    ⟨fun h => by
      obtain ⟨b, ⟨e⟩⟩ := lt_mk_iff.mp (show mk (initSeg α a₁) < mk (initSeg α a₂) from h)
      exact (initSeg_relIso_eq (e.trans (initSegInitSeg α a₂ b))) ▸ b.2,
     fun ha => ⟨⟨a₁, ha⟩, ⟨(initSegInitSeg α a₂ ⟨a₁, ha⟩).symm⟩⟩⟩

/-- Unfolding identity for `ConstructiveOrdinal.preOrdinalInitSegIso`. -/
theorem preOrdinalInitSegIso_def (α : ConstructivePreOrdinal.{u}) (a : α) :
    (preOrdinalInitSegIso α a).1 = (mk (initSeg α a) : preOrdinal.{u}) := rfl
/-- Application of `ConstructiveOrdinal.preOrdinalInitSegIso`. -/
@[simp] theorem preOrdinalInitSegIso_apply (α : ConstructivePreOrdinal.{u}) (a : α) :
    preOrdinalInitSegIso α a = ⟨mk (initSeg α a), mk_initSeg_lt α a⟩ := rfl

/-- Under `ExcludedMiddle`, `<` on `ConstructiveOrd.{u}` is trichotomous. -/
theorem lt_trichotomy_of_excludedMiddle (hem : ExcludedMiddle)
    (x y : ConstructiveOrd.{u}) : x < y ∨ x = y ∨ y < x :=
  isTrichotomousPre_of_excludedMiddle hem preOrdinal.{u} x y

/-- Under `ExcludedMiddle`, `¬ y < x` implies `x ≤ y` on `ConstructiveOrd.{u}`. -/
theorem le_of_not_gt_of_excludedMiddle (hem : ExcludedMiddle)
    {x y : ConstructiveOrd.{u}} (h : ¬ y < x) : x ≤ y := by
  rcases lt_trichotomy_of_excludedMiddle hem x y with hlt | rfl | hgt
  · exact le_of_lt hlt
  · exact le_rfl
  · exact False.elim (h hgt)

/-- Under `ExcludedMiddle`, `x ≤ y` and `¬ y ≤ x` imply `x < y` on `ConstructiveOrd.{u}`. -/
theorem lt_of_le_of_not_ge_of_excludedMiddle (hem : ExcludedMiddle)
    {x y : ConstructiveOrd.{u}} (hxy : x ≤ y) (hyx : ¬ y ≤ x) : x < y := by
  rcases lt_trichotomy_of_excludedMiddle hem x y with hlt | rfl | hgt
  · exact hlt
  · exact False.elim (hyx le_rfl)
  · exact False.elim (not_le_of_lt hgt hxy)

/-- Under `ExcludedMiddle`, mixed weak-strict transitivity `x ≤ y → y < z → x < z` holds on
`ConstructiveOrd.{u}`. -/
theorem lt_of_le_of_lt_of_excludedMiddle (hem : ExcludedMiddle)
    {x y z : ConstructiveOrd.{u}} (hxy : x ≤ y) (hyz : y < z) : x < z := by
  rcases lt_trichotomy_of_excludedMiddle hem x y with hlt | rfl | hgt
  · exact lt_trans hlt hyz
  · exact hyz
  · exact False.elim (not_le_of_lt hgt hxy)

end ConstructiveOrdinal

end Core

/-! ### Universe Lifting -/

section UniverseLift

universe v u

namespace ConstructiveOrdinal

/-- Universe-lift a pre-ordinal `α : ConstructivePreOrdinal.{u}` into
`ConstructivePreOrdinal.{max u v}` via `ULift.{v, u}`. -/
def liftPre (α : ConstructivePreOrdinal.{u}) : ConstructivePreOrdinal.{max u v} where
  carrier := ULift.{v, u} α
  lt x y := α.lt x.down y.down
  trans := α.trans
  ext {x y} h := by rcases x with ⟨x⟩; rcases y with ⟨y⟩; congr 1; exact α.ext fun z => h ⟨z⟩
  wf := InvImage.wf ULift.down α.wf

/-- Unfolding identity for `ConstructiveOrdinal.liftPre`. -/
theorem liftPre_def (α : ConstructivePreOrdinal.{u}) :
    (liftPre.{v, u} α).carrier = ULift.{v, u} α := rfl
/-- Strict ordering in `liftPre.{v, u} α` reduces to `α.lt`. -/
@[simp] theorem liftPre_lt_iff (α : ConstructivePreOrdinal.{u}) (x y : liftPre.{v, u} α) :
    (liftPre.{v, u} α).lt x y ↔ α.lt x.down y.down := Iff.rfl

/-- Canonical relation isomorphism between `α` and `liftPre.{v, u} α`. -/
def liftPreRelIso (α : ConstructivePreOrdinal.{u}) : α.lt ≃r (liftPre.{v, u} α).lt where
  toFun := ULift.up; invFun := ULift.down; left_inv _ := rfl; right_inv _ := rfl
  map_rel_iff' := Iff.rfl
/-- Unfolding identity for `ConstructiveOrdinal.liftPreRelIso`. -/
theorem liftPreRelIso_def (α : ConstructivePreOrdinal.{u}) :
    (liftPreRelIso.{v, u} α : α → liftPre.{v, u} α) = ULift.up := rfl
/-- Forward application of `ConstructiveOrdinal.liftPreRelIso`. -/
@[simp] theorem liftPreRelIso_apply (α : ConstructivePreOrdinal.{u}) (x : α) :
    liftPreRelIso.{v, u} α x = ULift.up x := rfl
/-- Inverse application of `ConstructiveOrdinal.liftPreRelIso`. -/
@[simp] theorem liftPreRelIso_symm_apply (α : ConstructivePreOrdinal.{u})
    (x : liftPre.{v, u} α) : (liftPreRelIso.{v, u} α).symm x = x.down := rfl

/-- Universe-lift a constructive ordinal from `ConstructiveOrd.{u}` to
`ConstructiveOrd.{max u v}`. -/
def lift : ConstructiveOrd.{u} → ConstructiveOrd.{max u v} :=
  Quotient.lift (fun α => mk (liftPre.{v, u} α)) fun α β h => by
    obtain ⟨e⟩ := h
    exact sound ((liftPreRelIso.{v, u} α).symm.trans (e.trans (liftPreRelIso.{v, u} β)))

/-- Unfolding identity for `ConstructiveOrdinal.lift`. -/
theorem lift_def (x : ConstructiveOrd.{u}) :
    lift.{v, u} x =
      Quotient.lift (fun α => mk (liftPre.{v, u} α))
        (fun α β h => by
          obtain ⟨e⟩ := h
          exact sound
            ((liftPreRelIso.{v, u} α).symm.trans (e.trans (liftPreRelIso.{v, u} β)))) x := rfl
/-- Action of `ConstructiveOrdinal.lift` on quotient representatives. -/
@[simp] theorem lift_mk (α : ConstructivePreOrdinal.{u}) :
    lift.{v, u} (mk α) = mk (liftPre.{v, u} α) := rfl

/-- `ConstructiveOrdinal.lift` preserves and reflects `<`. -/
@[simp]
theorem lift_lt_iff {x y : ConstructiveOrd.{u}} :
    lift.{v, u} x < lift.{v, u} y ↔ x < y := by
  rcases Quotient.exists_rep x with ⟨α, rfl⟩
  rcases Quotient.exists_rep y with ⟨β, rfl⟩
  change lift.{v, u} (mk α) < lift.{v, u} (mk β) ↔ mk α < mk β
  simp only [lift_mk, lt_mk_iff]
  constructor
  · rintro ⟨⟨b⟩, ⟨e⟩⟩
    exact ⟨b, ⟨(liftPreRelIso.{v, u} α).trans (e.trans
      { toFun := fun z => ⟨z.1.down, z.2⟩, invFun := fun z => ⟨ULift.up z.1, z.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl })⟩⟩
  · rintro ⟨b, ⟨e⟩⟩
    exact ⟨ULift.up b, ⟨(liftPreRelIso.{v, u} α).symm.trans (e.trans
      { toFun := fun z => ⟨ULift.up z.1, z.2⟩, invFun := fun z => ⟨z.1.down, z.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl })⟩⟩

/-- `ConstructiveOrdinal.lift` preserves and reflects `≤`. -/
@[simp]
theorem lift_le_iff {x y : ConstructiveOrd.{u}} :
    lift.{v, u} x ≤ lift.{v, u} y ↔ x ≤ y := by
  rcases Quotient.exists_rep x with ⟨α, rfl⟩
  rcases Quotient.exists_rep y with ⟨β, rfl⟩
  change lift.{v, u} (mk α) ≤ lift.{v, u} (mk β) ↔ mk α ≤ mk β
  simp only [lift_mk, le_mk_iff]
  exact ⟨fun ⟨f⟩ => ⟨(Simulation.ofRelIso (liftPreRelIso.{v, u} β).symm).comp
      (f.comp (Simulation.ofRelIso (liftPreRelIso.{v, u} α)))⟩,
    fun ⟨f⟩ => ⟨(Simulation.ofRelIso (liftPreRelIso.{v, u} β)).comp
      (f.comp (Simulation.ofRelIso (liftPreRelIso.{v, u} α).symm))⟩⟩

/-- `ConstructiveOrdinal.lift` is injective. -/
@[simp]
theorem lift_inj {x y : ConstructiveOrd.{u}} : lift.{v, u} x = lift.{v, u} y ↔ x = y :=
  ⟨fun h => le_antisymm (lift_le_iff.mp (le_of_eq h)) (lift_le_iff.mp (ge_of_eq h)),
   fun h => h ▸ rfl⟩

end ConstructiveOrdinal

end UniverseLift

/-! ### Concrete Constructive Ordinals -/

section ConcreteOrdinals

universe u

namespace ConstructiveOrdinal

/-- Empty pre-ordinal `0` in universe `u`. -/
@[reducible]
def zeroPre : ConstructivePreOrdinal.{u} where
  carrier := PEmpty.{u + 1}
  lt _ _ := False
  trans := False.elim
  ext {x} := PEmpty.elim x
  wf := ⟨fun x => PEmpty.elim x⟩
/-- Unfolding identity for `ConstructiveOrdinal.zeroPre`. -/
theorem zeroPre_def : zeroPre.{u}.carrier = PEmpty.{u + 1} := rfl
/-- Strict ordering in `zeroPre` is identically `False`. -/
@[simp] theorem zeroPre_lt_iff (x y : zeroPre.{u}) : zeroPre.{u}.lt x y ↔ False := Iff.rfl
/-- Zero constructive ordinal `0 : ConstructiveOrd.{u}`. -/
def zero : ConstructiveOrd.{u} := mk zeroPre.{u}
instance : Zero ConstructiveOrd.{u} := ⟨zero.{u}⟩
/-- Unfolding identity for `(0 : ConstructiveOrd.{u})`. -/
theorem zero_def : (0 : ConstructiveOrd.{u}) = zero.{u} := rfl
/-- Quotient representative identity for `(0 : ConstructiveOrd.{u})`. -/
theorem zero_eq_mk : (0 : ConstructiveOrd.{u}) = mk zeroPre.{u} := rfl

/-- Zero is the bottom element of `ConstructiveOrd.{u}`. -/
@[simp]
theorem zero_le (x : ConstructiveOrd.{u}) : (0 : ConstructiveOrd.{u}) ≤ x := by
  rcases Quotient.exists_rep x with ⟨α, rfl⟩
  change (0 : ConstructiveOrd.{u}) ≤ mk α; rw [zero_eq_mk, le_mk_iff]
  exact ⟨⟨fun x => PEmpty.elim x, fun {x} => PEmpty.elim x, fun {x} => PEmpty.elim x⟩⟩

/-- No ordinal is strictly less than `0`. -/
@[simp] theorem not_lt_zero (x : ConstructiveOrd.{u}) : ¬ x < 0 :=
  fun hx => lt_irrefl x (lt_of_lt_of_le hx (zero_le x))

/-- Singleton pre-ordinal `1` in universe `u`. -/
@[reducible]
def onePre : ConstructivePreOrdinal.{u} where
  carrier := PUnit.{u + 1}
  lt _ _ := False
  trans := False.elim
  ext := by rintro ⟨⟩ ⟨⟩ _; rfl
  wf := ⟨fun x => ⟨x, fun _ h => False.elim h⟩⟩
/-- Unfolding identity for `ConstructiveOrdinal.onePre`. -/
theorem onePre_def : onePre.{u}.carrier = PUnit.{u + 1} := rfl
/-- Strict ordering in `onePre` is identically `False`. -/
@[simp] theorem onePre_lt_iff (x y : onePre.{u}) : onePre.{u}.lt x y ↔ False := Iff.rfl
/-- Unit constructive ordinal `1 : ConstructiveOrd.{u}`. -/
def one : ConstructiveOrd.{u} := mk onePre.{u}
instance : One ConstructiveOrd.{u} := ⟨one.{u}⟩
/-- Unfolding identity for `(1 : ConstructiveOrd.{u})`. -/
theorem one_def : (1 : ConstructiveOrd.{u}) = one.{u} := rfl
/-- Quotient representative identity for `(1 : ConstructiveOrd.{u})`. -/
theorem one_eq_mk : (1 : ConstructiveOrd.{u}) = mk onePre.{u} := rfl

/-- Finite pre-ordinal on `Fin n` lifted to universe `u`. -/
def finOrdPre (n : ℕ) : ConstructivePreOrdinal.{u} where
  carrier := ULift.{u} (Fin n)
  lt x y := x.down < y.down
  trans := Nat.lt_trans
  ext {x y} h := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; congr 1; ext
    rcases Nat.lt_trichotomy x.val y.val with h1 | h2 | h3
    · exact False.elim (Nat.lt_irrefl x.val ((h ⟨x⟩).mpr h1))
    · exact h2
    · exact False.elim (Nat.lt_irrefl y.val ((h ⟨y⟩).mp h3))
  wf := InvImage.wf (fun x : ULift.{u} (Fin n) => x.down.val) Nat.lt_wfRel.wf
/-- Unfolding identity for `ConstructiveOrdinal.finOrdPre`. -/
theorem finOrdPre_def (n : ℕ) : (finOrdPre.{u} n).carrier = ULift.{u} (Fin n) := rfl
/-- Strict ordering in `finOrdPre n` reduces to `<` on `Fin n`. -/
@[simp] theorem finOrdPre_lt_iff (n : ℕ) (x y : finOrdPre.{u} n) :
    (finOrdPre.{u} n).lt x y ↔ x.down < y.down := Iff.rfl
/-- Finite constructive ordinal corresponding to `n : ℕ` in `ConstructiveOrd.{u}`. -/
def finOrd (n : ℕ) : ConstructiveOrd.{u} := mk (finOrdPre.{u} n)
/-- Unfolding identity for `ConstructiveOrdinal.finOrd`. -/
theorem finOrd_def (n : ℕ) : finOrd.{u} n = mk (finOrdPre.{u} n) := rfl

/-- Embedding of `ℕ` into `ConstructiveOrd.{u}` via `finOrd` is strictly monotone. -/
theorem finOrd_strictMono {m n : ℕ} (hmn : m < n) : finOrd.{u} m < finOrd.{u} n :=
  ⟨ULift.up ⟨_, hmn⟩, ⟨{
    toFun := fun x => ⟨ULift.up ⟨x.down.val, Nat.lt_trans x.down.isLt hmn⟩, x.down.isLt⟩
    invFun := fun y => ULift.up ⟨y.1.down.val, y.2⟩
    left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }⟩⟩

/-- Strict inequality on finite ordinals `finOrd m < finOrd n` reduces to `m < n`. -/
@[simp]
theorem finOrd_lt_finOrd_iff {m n : ℕ} : finOrd.{u} m < finOrd.{u} n ↔ m < n :=
  ⟨fun h => by
      rcases Nat.lt_trichotomy m n with hlt | rfl | hgt
      · exact hlt
      · exact False.elim (lt_irrefl _ h)
      · exact False.elim (lt_asymm h (finOrd_strictMono hgt)),
    fun h => finOrd_strictMono h⟩

/-- `finOrd 0` equals `(0 : ConstructiveOrd.{u})`. -/
@[simp]
theorem finOrd_zero : finOrd.{u} 0 = 0 :=
  sound {
    toFun := fun x => Fin.elim0 x.down
    invFun := fun x => PEmpty.elim x
    left_inv := fun x => Fin.elim0 x.down
    right_inv := fun x => PEmpty.elim x
    map_rel_iff' := fun {x} => Fin.elim0 x.down }

/-- `finOrd 1` equals `(1 : ConstructiveOrd.{u})`. -/
@[simp]
theorem finOrd_one : finOrd.{u} 1 = 1 :=
  sound {
    toFun := fun _ => PUnit.unit
    invFun := fun _ => ULift.up ⟨0, Nat.zero_lt_one⟩
    left_inv := by rintro ⟨x⟩; rcases x with ⟨i, hi⟩; apply ULift.ext; ext; omega
    right_inv := by rintro ⟨⟩; rfl
    map_rel_iff' := by
      rintro ⟨x⟩ ⟨y⟩; rcases x with ⟨i, hi⟩; rcases y with ⟨j, hj⟩
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0; exact ⟨False.elim, fun h => False.elim (Nat.lt_irrefl 0 h)⟩ }

/-- Two-element pre-ordinal `2` in universe `u`. -/
def twoPre : ConstructivePreOrdinal.{u} := finOrdPre.{u} 2
/-- Unfolding identity for `ConstructiveOrdinal.twoPre`. -/
theorem twoPre_def : twoPre.{u} = finOrdPre.{u} 2 := rfl
/-- Two-element constructive ordinal `2 : ConstructiveOrd.{u}`. -/
def two : ConstructiveOrd.{u} := mk twoPre.{u}
/-- Unfolding identity for `ConstructiveOrdinal.two`. -/
theorem two_def : two.{u} = mk twoPre.{u} := rfl
/-- Identification of `two` with `finOrd 2`. -/
theorem two_eq_finOrd : two.{u} = finOrd.{u} 2 := rfl
/-- Three-element pre-ordinal `3` in universe `u`. -/
def threePre : ConstructivePreOrdinal.{u} := finOrdPre.{u} 3
/-- Unfolding identity for `ConstructiveOrdinal.threePre`. -/
theorem threePre_def : threePre.{u} = finOrdPre.{u} 3 := rfl
/-- Three-element constructive ordinal `3 : ConstructiveOrd.{u}`. -/
def three : ConstructiveOrd.{u} := mk threePre.{u}
/-- Unfolding identity for `ConstructiveOrdinal.three`. -/
theorem three_def : three.{u} = mk threePre.{u} := rfl
/-- Identification of `three` with `finOrd 3`. -/
theorem three_eq_finOrd : three.{u} = finOrd.{u} 3 := rfl

/-- Strict inequality `0 < 1` in `ConstructiveOrd.{u}`. -/
@[simp] theorem zero_lt_one : (0 : ConstructiveOrd.{u}) < 1 := by
  rw [← finOrd_zero, ← finOrd_one]; exact finOrd_strictMono Nat.zero_lt_one
/-- Strict inequality `1 < two` in `ConstructiveOrd.{u}`. -/
@[simp] theorem one_lt_two : (1 : ConstructiveOrd.{u}) < two.{u} := by
  rw [← finOrd_one, two_eq_finOrd]; exact finOrd_strictMono Nat.one_lt_two
/-- Strict inequality `two < three` in `ConstructiveOrd.{u}`. -/
@[simp] theorem two_lt_three : two.{u} < three.{u} := by
  rw [two_eq_finOrd, three_eq_finOrd]; exact finOrd_strictMono (by omega)

/-- Subsingleton pre-ordinal `1_P` associated to a proposition `P : Prop`. -/
@[reducible]
def ofPropPre (P : Prop) : ConstructivePreOrdinal.{u} where
  carrier := ULift.{u} (PLift P)
  lt _ _ := False
  trans := False.elim
  ext := by rintro ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ _; rfl
  wf := ⟨fun x => ⟨x, fun _ h => False.elim h⟩⟩
/-- Unfolding identity for `ConstructiveOrdinal.ofPropPre`. -/
theorem ofPropPre_def (P : Prop) : (ofPropPre.{u} P).carrier = ULift.{u} (PLift P) := rfl
/-- Strict ordering in `ofPropPre P` is identically `False`. -/
@[simp] theorem ofPropPre_lt_iff (P : Prop) (x y : ofPropPre.{u} P) :
    (ofPropPre.{u} P).lt x y ↔ False := Iff.rfl
/-- Constructive ordinal `ofProp P` (`1_P`) associated to a proposition `P : Prop`. -/
def ofProp (P : Prop) : ConstructiveOrd.{u} := mk (ofPropPre.{u} P)
/-- Unfolding identity for `ConstructiveOrdinal.ofProp`. -/
theorem ofProp_def (P : Prop) : ofProp.{u} P = mk (ofPropPre.{u} P) := rfl

/-- Strict inequality `0 < ofProp P` holds if and only if `P` holds. -/
@[simp]
theorem zero_lt_ofProp_iff (P : Prop) : (0 : ConstructiveOrd.{u}) < ofProp.{u} P ↔ P :=
  ⟨fun ⟨⟨⟨h⟩⟩, _⟩ => h, fun h => ⟨ULift.up (PLift.up h), ⟨{
    toFun := fun x => PEmpty.elim x
    invFun := fun x => False.elim x.2
    left_inv := fun x => PEmpty.elim x
    right_inv := fun x => False.elim x.2
    map_rel_iff' := fun {x} => PEmpty.elim x }⟩⟩⟩

/-- When `P` holds, `ofProp P = 1`. -/
theorem ofProp_eq_one_of_pos {P : Prop} (h : P) : ofProp.{u} P = 1 :=
  sound {
    toFun := fun _ => PUnit.unit
    invFun := fun _ => ULift.up (PLift.up h)
    left_inv := by rintro ⟨⟨_⟩⟩; rfl
    right_inv := by rintro ⟨⟩; rfl
    map_rel_iff' := Iff.rfl }

/-- When `¬ P` holds, `ofProp P = 0`. -/
theorem ofProp_eq_zero_of_not {P : Prop} (h : ¬ P) : ofProp.{u} P = 0 :=
  sound {
    toFun := fun x => False.elim (h x.down.down)
    invFun := fun x => PEmpty.elim x
    left_inv := fun x => False.elim (h x.down.down)
    right_inv := fun x => PEmpty.elim x
    map_rel_iff' := fun {x} => False.elim (h x.down.down) }

/-- Every propositional ordinal `ofProp P` satisfies `ofProp P ≤ 1`. -/
@[simp] theorem ofProp_le_one (P : Prop) : ofProp.{u} P ≤ 1 :=
  le_mk_iff.mpr ⟨⟨fun _ => PUnit.unit, False.elim, fun h => False.elim h⟩⟩

/-- Pre-ordinal of propositions `Ω` in universe `u`, ordered by `P < Q ↔ ¬ P ∧ Q`. -/
@[reducible]
def propOrdPre : ConstructivePreOrdinal.{u} where
  carrier := ULift.{u} Prop
  lt P Q := ¬ P.down ∧ Q.down
  trans hPQ hQR := False.elim (hQR.1 hPQ.2)
  ext {P Q} h := by
    rcases P with ⟨P⟩; rcases Q with ⟨Q⟩; congr 1
    exact propext
      ⟨fun hP => ((h ⟨False⟩).mp ⟨False.elim, hP⟩).2,
       fun hQ => ((h ⟨False⟩).mpr ⟨False.elim, hQ⟩).2⟩
  wf := ⟨fun ⟨Q⟩ => Acc.intro _ fun ⟨P⟩ hPQ =>
    Acc.intro _ fun ⟨R⟩ hRP => False.elim (hPQ.1 hRP.2)⟩
/-- Unfolding identity for `ConstructiveOrdinal.propOrdPre`. -/
theorem propOrdPre_def : propOrdPre.{u}.carrier = ULift.{u} Prop := rfl
/-- Strict ordering in `propOrdPre` reduces to `¬ P.down ∧ Q.down`. -/
@[simp] theorem propOrdPre_lt_iff (P Q : propOrdPre.{u}) :
    propOrdPre.{u}.lt P Q ↔ ¬ P.down ∧ Q.down := Iff.rfl
/-- Constructive ordinal of propositions `Ω : ConstructiveOrd.{u}`. -/
def propOrd : ConstructiveOrd.{u} := mk propOrdPre.{u}
/-- Unfolding identity for `ConstructiveOrdinal.propOrd`. -/
theorem propOrd_def : propOrd.{u} = mk propOrdPre.{u} := rfl

/-- Canonical relation isomorphism between the initial segment `initSeg propOrdPre P` and
`ofPropPre P.down`. -/
def propOrdPreInitSegIso (P : propOrdPre.{u}) :
    (initSeg propOrdPre.{u} P).lt ≃r (ofPropPre.{u} P.down).lt where
  toFun x := ULift.up (PLift.up x.2.2)
  invFun y := ⟨ULift.up False, False.elim, y.down.down⟩
  left_inv := by
    rintro ⟨⟨Q⟩, hnotQ, _⟩; apply Subtype.ext; apply ULift.ext; exact propext ⟨False.elim, hnotQ⟩
  right_inv := by rintro ⟨⟨_⟩⟩; rfl
  map_rel_iff' := by
    rintro ⟨⟨Q₁⟩, hnotQ₁, _⟩ ⟨⟨Q₂⟩, hnotQ₂, _⟩
    exact ⟨fun h => False.elim h, fun h => False.elim (hnotQ₂ h.2)⟩
/-- Unfolding identity for `ConstructiveOrdinal.propOrdPreInitSegIso`. -/
theorem propOrdPreInitSegIso_def (P : propOrdPre.{u}) (x : initSeg propOrdPre.{u} P) :
    propOrdPreInitSegIso P x = ULift.up (PLift.up x.2.2) := rfl
/-- Forward application of `ConstructiveOrdinal.propOrdPreInitSegIso`. -/
@[simp] theorem propOrdPreInitSegIso_apply (P : propOrdPre.{u}) (x : initSeg propOrdPre.{u} P) :
    propOrdPreInitSegIso P x = ULift.up (PLift.up x.2.2) := rfl
/-- Inverse application of `ConstructiveOrdinal.propOrdPreInitSegIso`. -/
@[simp] theorem propOrdPreInitSegIso_symm_apply (P : propOrdPre.{u}) (y : ofPropPre.{u} P.down) :
    (propOrdPreInitSegIso P).symm y = ⟨ULift.up False, False.elim, y.down.down⟩ := rfl
/-- Every propositional ordinal `ofProp P` lies strictly below `propOrd`. -/
@[simp] theorem ofProp_lt_propOrd (P : Prop) : ofProp.{u} P < propOrd.{u} :=
  ⟨ULift.up P, ⟨(propOrdPreInitSegIso (ULift.up P)).symm⟩⟩

/-- Countable limit pre-ordinal `ω` in universe `u`. -/
def omegaOrdPre : ConstructivePreOrdinal.{u} where
  carrier := ULift.{u} ℕ
  lt x y := x.down < y.down
  trans := Nat.lt_trans
  ext {x y} h := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; congr 1
    rcases Nat.lt_trichotomy x y with h1 | h2 | h3
    · exact False.elim (Nat.lt_irrefl x ((h ⟨x⟩).mpr h1))
    · exact h2
    · exact False.elim (Nat.lt_irrefl y ((h ⟨y⟩).mp h3))
  wf := InvImage.wf ULift.down Nat.lt_wfRel.wf
/-- Unfolding identity for `ConstructiveOrdinal.omegaOrdPre`. -/
theorem omegaOrdPre_def : omegaOrdPre.{u}.carrier = ULift.{u} ℕ := rfl
/-- Strict ordering in `omegaOrdPre` reduces to `<` on `ℕ`. -/
@[simp] theorem omegaOrdPre_lt_iff (x y : omegaOrdPre.{u}) :
    omegaOrdPre.{u}.lt x y ↔ x.down < y.down := Iff.rfl
/-- First infinite constructive ordinal `ω : ConstructiveOrd.{u}`. -/
def omegaOrd : ConstructiveOrd.{u} := mk omegaOrdPre.{u}
/-- Unfolding identity for `ConstructiveOrdinal.omegaOrd`. -/
theorem omegaOrd_def : omegaOrd.{u} = mk omegaOrdPre.{u} := rfl

/-- Every finite ordinal `finOrd n` lies strictly below `omegaOrd`. -/
@[simp]
theorem finOrd_lt_omegaOrd (n : ℕ) : finOrd.{u} n < omegaOrd.{u} :=
  ⟨ULift.up n, ⟨{
    toFun := fun x => ⟨⟨x.down.val⟩, x.down.isLt⟩
    invFun := fun y => ⟨⟨y.1.down, y.2⟩⟩
    left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }⟩⟩

end ConstructiveOrdinal

end ConcreteOrdinals

/-! ### Order-Theoretic and Constructive Properties -/

section Properties

universe u

namespace ConstructiveOrdinal

private theorem liftPred_respects (P : ConstructivePreOrdinal.{u} → Prop)
    (hP : ∀ {α β : ConstructivePreOrdinal.{u}}, (α.lt ≃r β.lt) → P α → P β)
    (α β : ConstructivePreOrdinal.{u}) (h : ConstructivePreOrdinal.setoid.r α β) :
    P α = P β :=
  propext ⟨hP h.some, hP h.some.symm⟩

/-- An element `a : α` is a least element of `α` if no element of `α` is strictly below `a`. -/
def IsLeast (α : ConstructivePreOrdinal.{u}) (a : α) : Prop := ∀ x : α, ¬ α.lt x a
/-- Unfolding identity for `ConstructiveOrdinal.IsLeast`. -/
theorem isLeast_def (α : ConstructivePreOrdinal.{u}) (a : α) :
    IsLeast α a = ∀ x : α, ¬ α.lt x a := rfl
/-- Characterization of `ConstructiveOrdinal.IsLeast`. -/
theorem isLeast_iff (α : ConstructivePreOrdinal.{u}) (a : α) :
    IsLeast α a ↔ ∀ x : α, ¬ α.lt x a := Iff.rfl

/-- Least elements of a `ConstructivePreOrdinal` are unique. -/
theorem IsLeast.eq {α : ConstructivePreOrdinal.{u}} {a b : α}
    (ha : IsLeast α a) (hb : IsLeast α b) : a = b :=
  α.ext fun z => ⟨fun h => False.elim (ha z h), fun h => False.elim (hb z h)⟩

/-- A pre-ordinal `α` has a least element if `∃ a : α, IsLeast α a`. -/
def HasLeast (α : ConstructivePreOrdinal.{u}) : Prop := ∃ a : α, IsLeast α a
/-- Unfolding identity for `ConstructiveOrdinal.HasLeast`. -/
theorem hasLeast_def (α : ConstructivePreOrdinal.{u}) :
    HasLeast α = ∃ a : α, IsLeast α a := rfl
/-- Characterization of `ConstructiveOrdinal.HasLeast`. -/
theorem hasLeast_iff (α : ConstructivePreOrdinal.{u}) :
    HasLeast α ↔ ∃ a : α, IsLeast α a := Iff.rfl

/-- A constructive ordinal `x : ConstructiveOrd.{u}` has a least element if `1 ≤ x`. -/
def HasLeastOrd (x : ConstructiveOrd.{u}) : Prop := (1 : ConstructiveOrd.{u}) ≤ x
/-- Unfolding identity for `ConstructiveOrdinal.HasLeastOrd`. -/
theorem hasLeastOrd_def (x : ConstructiveOrd.{u}) :
    HasLeastOrd x = ((1 : ConstructiveOrd.{u}) ≤ x) := rfl

/-- Quotient characterization `HasLeastOrd (mk α) ↔ HasLeast α`. -/
@[simp]
theorem hasLeastOrd_mk_iff (α : ConstructivePreOrdinal.{u}) :
    HasLeastOrd (mk α) ↔ HasLeast α := by
  change (1 : ConstructiveOrd.{u}) ≤ mk α ↔ ∃ a : α, IsLeast α a
  rw [one_eq_mk, le_mk_iff]
  exact ⟨fun ⟨f⟩ => ⟨f PUnit.unit, fun x hx => by obtain ⟨_, hy, _⟩ := f.exists_lt hx; exact hy⟩,
    fun ⟨a, ha⟩ => ⟨⟨fun _ => a, False.elim, fun hb => False.elim (ha _ hb)⟩⟩⟩

/-- For any constructive ordinal `x`, `0 < x ↔ 1 ≤ x`. -/
theorem zero_lt_iff_one_le (x : ConstructiveOrd.{u}) :
    (0 : ConstructiveOrd.{u}) < x ↔ (1 : ConstructiveOrd.{u}) ≤ x := by
  rcases Quotient.exists_rep x with ⟨α, rfl⟩
  change (0 : ConstructiveOrd.{u}) < mk α ↔ (1 : ConstructiveOrd.{u}) ≤ mk α
  rw [zero_eq_mk, lt_mk_iff]
  trans HasLeast α
  · exact ⟨fun ⟨a, ⟨e⟩⟩ => ⟨a, fun z hz => PEmpty.elim (e.symm ⟨z, hz⟩)⟩,
      fun ⟨a, ha⟩ => ⟨a, ⟨{
        toFun := fun x => PEmpty.elim x, invFun := fun z => False.elim (ha z.1 z.2),
        left_inv := fun x => PEmpty.elim x, right_inv := fun z => False.elim (ha z.1 z.2),
        map_rel_iff' := fun {x} => PEmpty.elim x }⟩⟩⟩
  · exact (hasLeastOrd_mk_iff α).symm

/-- Positive subtype `{x : α // 0 < mk (initSeg α x)}` of elements lying above a least element. -/
def PosSubtype (α : ConstructivePreOrdinal.{u}) : Type u :=
  {x : α // (0 : ConstructiveOrd.{u}) < mk (initSeg α x)}
/-- Unfolding identity for `ConstructiveOrdinal.PosSubtype`. -/
theorem posSubtype_def (α : ConstructivePreOrdinal.{u}) :
    PosSubtype α = {x : α // (0 : ConstructiveOrd.{u}) < mk (initSeg α x)} := rfl
/-- Strict ordering relation inherited by `PosSubtype α`. -/
def posRel (α : ConstructivePreOrdinal.{u}) (x y : PosSubtype α) : Prop := α.lt x.1 y.1
/-- Unfolding identity for `ConstructiveOrdinal.posRel`. -/
theorem posRel_def (α : ConstructivePreOrdinal.{u}) (x y : PosSubtype α) :
    posRel α x y = α.lt x.1 y.1 := rfl
/-- Strict ordering on `PosSubtype α` reduces to `α.lt` on underlying elements. -/
@[simp] theorem posRel_iff (α : ConstructivePreOrdinal.{u}) (x y : PosSubtype α) :
    posRel α x y ↔ α.lt x.1 y.1 := Iff.rfl

/-- Membership in `PosSubtype α` is equivalent to lying strictly above a least element of `α`. -/
theorem mem_posSubtype_iff (α : ConstructivePreOrdinal.{u}) (x : α) :
    (0 : ConstructiveOrd.{u}) < mk (initSeg α x) ↔ ∃ x₀ : α, IsLeast α x₀ ∧ α.lt x₀ x :=
  ⟨fun ⟨⟨x₀, hx₀x⟩, ⟨e⟩⟩ => ⟨x₀, fun z hzx₀ =>
      PEmpty.elim (e.symm ⟨⟨z, α.trans hzx₀ hx₀x⟩, hzx₀⟩), hx₀x⟩,
   fun ⟨x₀, hx₀, hx₀x⟩ => ⟨⟨x₀, hx₀x⟩, ⟨{
      toFun := fun z => PEmpty.elim z, invFun := fun z => False.elim (hx₀ z.1.1 z.2),
      left_inv := fun z => PEmpty.elim z, right_inv := fun z => False.elim (hx₀ z.1.1 z.2),
      map_rel_iff' := fun {z} => PEmpty.elim z }⟩⟩⟩

/-- An element `a : α` is a trichotomous least element of `α` if `a` is least and comparable
with every element of `α`. -/
def IsTrichotomousLeast (α : ConstructivePreOrdinal.{u}) (a : α) : Prop :=
  IsLeast α a ∧ ∀ x : α, a = x ∨ α.lt a x
/-- Unfolding identity for `ConstructiveOrdinal.IsTrichotomousLeast`. -/
theorem isTrichotomousLeast_def (α : ConstructivePreOrdinal.{u}) (a : α) :
    IsTrichotomousLeast α a = (IsLeast α a ∧ ∀ x : α, a = x ∨ α.lt a x) := rfl
/-- Characterization of `ConstructiveOrdinal.IsTrichotomousLeast`. -/
theorem isTrichotomousLeast_iff (α : ConstructivePreOrdinal.{u}) (a : α) :
    IsTrichotomousLeast α a ↔ IsLeast α a ∧ ∀ x : α, a = x ∨ α.lt a x := Iff.rfl
/-- A pre-ordinal `α` has a trichotomous least element if `∃ a : α, IsTrichotomousLeast α a`. -/
def HasTrichotomousLeast (α : ConstructivePreOrdinal.{u}) : Prop :=
  ∃ a : α, IsTrichotomousLeast α a
/-- Unfolding identity for `ConstructiveOrdinal.HasTrichotomousLeast`. -/
theorem hasTrichotomousLeast_def (α : ConstructivePreOrdinal.{u}) :
    HasTrichotomousLeast α = ∃ a : α, IsTrichotomousLeast α a := rfl
/-- Characterization of `ConstructiveOrdinal.HasTrichotomousLeast`. -/
theorem hasTrichotomousLeast_iff (α : ConstructivePreOrdinal.{u}) :
    HasTrichotomousLeast α ↔ ∃ a : α, IsTrichotomousLeast α a := Iff.rfl

theorem hasTrichotomousLeast_respects :
    ∀ α β : ConstructivePreOrdinal.{u}, ConstructivePreOrdinal.setoid.r α β →
      HasTrichotomousLeast α = HasTrichotomousLeast β :=
  liftPred_respects HasTrichotomousLeast fun e ⟨a, ha, htri⟩ =>
    ⟨e a, fun y hy => ha (e.symm y) (e.map_rel_iff.mp (by rw [e.apply_symm_apply]; exact hy)),
     fun y => (htri (e.symm y)).imp (fun heq => by rw [heq, e.apply_symm_apply])
       (fun hlt => by rw [← e.apply_symm_apply y]; exact e.map_rel_iff.mpr hlt)⟩

/-- Property of a constructive ordinal possessing a trichotomous least element. -/
def HasTrichotomousLeastOrd : ConstructiveOrd.{u} → Prop :=
  Quotient.lift HasTrichotomousLeast hasTrichotomousLeast_respects
/-- Unfolding identity for `ConstructiveOrdinal.HasTrichotomousLeastOrd`. -/
theorem hasTrichotomousLeastOrd_def (x : ConstructiveOrd.{u}) :
    HasTrichotomousLeastOrd x =
      Quotient.lift HasTrichotomousLeast hasTrichotomousLeast_respects x := rfl
/-- Quotient characterization `HasTrichotomousLeastOrd (mk α) ↔ HasTrichotomousLeast α`. -/
@[simp] theorem hasTrichotomousLeastOrd_mk_iff (α : ConstructivePreOrdinal.{u}) :
    HasTrichotomousLeastOrd (mk α) ↔ HasTrichotomousLeast α := Iff.rfl

/-- An element `a : α` is a detachable least element of `α` if `a` is least and equality with
`a` is decidable across `α`. -/
def IsDetachableLeast (α : ConstructivePreOrdinal.{u}) (a : α) : Prop :=
  IsLeast α a ∧ ∀ x : α, a = x ∨ a ≠ x
/-- Unfolding identity for `ConstructiveOrdinal.IsDetachableLeast`. -/
theorem isDetachableLeast_def (α : ConstructivePreOrdinal.{u}) (a : α) :
    IsDetachableLeast α a = (IsLeast α a ∧ ∀ x : α, a = x ∨ a ≠ x) := rfl
/-- Characterization of `ConstructiveOrdinal.IsDetachableLeast`. -/
theorem isDetachableLeast_iff (α : ConstructivePreOrdinal.{u}) (a : α) :
    IsDetachableLeast α a ↔ IsLeast α a ∧ ∀ x : α, a = x ∨ a ≠ x := Iff.rfl
/-- A pre-ordinal `α` has a detachable least element if `∃ a : α, IsDetachableLeast α a`. -/
def HasDetachableLeast (α : ConstructivePreOrdinal.{u}) : Prop :=
  ∃ a : α, IsDetachableLeast α a
/-- Unfolding identity for `ConstructiveOrdinal.HasDetachableLeast`. -/
theorem hasDetachableLeast_def (α : ConstructivePreOrdinal.{u}) :
    HasDetachableLeast α = ∃ a : α, IsDetachableLeast α a := rfl
/-- Characterization of `ConstructiveOrdinal.HasDetachableLeast`. -/
theorem hasDetachableLeast_iff (α : ConstructivePreOrdinal.{u}) :
    HasDetachableLeast α ↔ ∃ a : α, IsDetachableLeast α a := Iff.rfl

theorem hasDetachableLeast_respects :
    ∀ α β : ConstructivePreOrdinal.{u}, ConstructivePreOrdinal.setoid.r α β →
      HasDetachableLeast α = HasDetachableLeast β :=
  liftPred_respects HasDetachableLeast fun e ⟨a, ha, hdet⟩ =>
    ⟨e a, fun y hy => ha (e.symm y) (e.map_rel_iff.mp (by rw [e.apply_symm_apply]; exact hy)),
     fun y => (hdet (e.symm y)).imp (fun heq => by rw [heq, e.apply_symm_apply])
       (fun hne h => hne (by rw [← h, e.symm_apply_apply]))⟩

/-- Property of a constructive ordinal possessing a detachable least element. -/
def HasDetachableLeastOrd : ConstructiveOrd.{u} → Prop :=
  Quotient.lift HasDetachableLeast hasDetachableLeast_respects
/-- Unfolding identity for `ConstructiveOrdinal.HasDetachableLeastOrd`. -/
theorem hasDetachableLeastOrd_def (x : ConstructiveOrd.{u}) :
    HasDetachableLeastOrd x =
      Quotient.lift HasDetachableLeast hasDetachableLeast_respects x := rfl
/-- Quotient characterization `HasDetachableLeastOrd (mk α) ↔ HasDetachableLeast α`. -/
@[simp] theorem hasDetachableLeastOrd_mk_iff (α : ConstructivePreOrdinal.{u}) :
    HasDetachableLeastOrd (mk α) ↔ HasDetachableLeast α := Iff.rfl

/-- Every trichotomous least element is detachable. -/
theorem IsTrichotomousLeast.isDetachableLeast {α : ConstructivePreOrdinal.{u}} {a : α}
    (h : IsTrichotomousLeast α a) : IsDetachableLeast α a :=
  ⟨h.1, fun x => (h.2 x).imp_right α.ne_of_lt⟩

/-- Having a trichotomous least element implies having a detachable least element. -/
theorem HasTrichotomousLeastOrd.hasDetachableLeastOrd {x : ConstructiveOrd.{u}}
    (h : HasTrichotomousLeastOrd x) : HasDetachableLeastOrd x := by
  rcases Quotient.exists_rep x with ⟨α, rfl⟩
  obtain ⟨a, ha⟩ := (hasTrichotomousLeastOrd_mk_iff α).mp h
  exact (hasDetachableLeastOrd_mk_iff α).mpr ⟨a, ha.isDetachableLeast⟩

/-- Having a detachable least element implies having a least element. -/
theorem HasDetachableLeastOrd.hasLeastOrd {x : ConstructiveOrd.{u}}
    (h : HasDetachableLeastOrd x) : HasLeastOrd x := by
  rcases Quotient.exists_rep x with ⟨α, rfl⟩
  obtain ⟨a, ha, _⟩ := (hasDetachableLeastOrd_mk_iff α).mp h
  exact (hasLeastOrd_mk_iff α).mpr ⟨a, ha⟩

/-- Subtype `{x : α // ¬ IsLeast α x}` of non-minimal elements in `α`. -/
def PosNonMinSubtype (α : ConstructivePreOrdinal.{u}) : Type u := {x : α // ¬ IsLeast α x}
/-- Unfolding identity for `ConstructiveOrdinal.PosNonMinSubtype`. -/
theorem posNonMinSubtype_def (α : ConstructivePreOrdinal.{u}) :
    PosNonMinSubtype α = {x : α // ¬ IsLeast α x} := rfl
/-- Strict ordering relation inherited by `PosNonMinSubtype α`. -/
def posNonMinRel (α : ConstructivePreOrdinal.{u}) (x y : PosNonMinSubtype α) : Prop :=
  α.lt x.1 y.1
/-- Unfolding identity for `ConstructiveOrdinal.posNonMinRel`. -/
theorem posNonMinRel_def (α : ConstructivePreOrdinal.{u}) (x y : PosNonMinSubtype α) :
    posNonMinRel α x y = α.lt x.1 y.1 := rfl
/-- Strict ordering on `PosNonMinSubtype α` reduces to `α.lt` on underlying elements. -/
@[simp] theorem posNonMinRel_iff (α : ConstructivePreOrdinal.{u}) (x y : PosNonMinSubtype α) :
    posNonMinRel α x y ↔ α.lt x.1 y.1 := Iff.rfl

/-- Canonical embedding from `PosSubtype α` into `PosNonMinSubtype α`. -/
def posSubtypeToPosNonMinSubtype (α : ConstructivePreOrdinal.{u}) (x : PosSubtype α) :
    PosNonMinSubtype α :=
  ⟨x.1, fun h => by
    obtain ⟨x₀, _, hx₀x⟩ := (mem_posSubtype_iff α x.1).mp x.2; exact h x₀ hx₀x⟩
/-- Unfolding identity for `ConstructiveOrdinal.posSubtypeToPosNonMinSubtype`. -/
theorem posSubtypeToPosNonMinSubtype_def (α : ConstructivePreOrdinal.{u}) (x : PosSubtype α) :
    (posSubtypeToPosNonMinSubtype α x).1 = x.1 := rfl

/-- A pre-ordinal `α` is discrete if equality on `α` is constructively decidable. -/
def IsDiscretePre (α : ConstructivePreOrdinal.{u}) : Prop := ∀ x y : α, x = y ∨ x ≠ y
/-- Unfolding identity for `ConstructiveOrdinal.IsDiscretePre`. -/
theorem isDiscretePre_def (α : ConstructivePreOrdinal.{u}) :
    IsDiscretePre α = ∀ x y : α, x = y ∨ x ≠ y := rfl
/-- Characterization of `ConstructiveOrdinal.IsDiscretePre`. -/
theorem isDiscretePre_iff (α : ConstructivePreOrdinal.{u}) :
    IsDiscretePre α ↔ ∀ x y : α, x = y ∨ x ≠ y := Iff.rfl

theorem isDiscretePre_respects :
    ∀ α β : ConstructivePreOrdinal.{u}, ConstructivePreOrdinal.setoid.r α β →
      IsDiscretePre α = IsDiscretePre β :=
  liftPred_respects IsDiscretePre fun e hd y₁ y₂ =>
    (hd (e.symm y₁) (e.symm y₂)).imp
      (fun he => by rw [← e.apply_symm_apply y₁, ← e.apply_symm_apply y₂, he])
      (fun hn h => hn (congrArg e.symm h))

/-- Property of a constructive ordinal having a discrete carrier. -/
def IsDiscrete : ConstructiveOrd.{u} → Prop :=
  Quotient.lift IsDiscretePre isDiscretePre_respects
/-- Unfolding identity for `ConstructiveOrdinal.IsDiscrete`. -/
theorem isDiscrete_def (x : ConstructiveOrd.{u}) :
    IsDiscrete x = Quotient.lift IsDiscretePre isDiscretePre_respects x := rfl
/-- Quotient characterization `IsDiscrete (mk α) ↔ IsDiscretePre α`. -/
@[simp] theorem isDiscrete_mk_iff (α : ConstructivePreOrdinal.{u}) :
    IsDiscrete (mk α) ↔ IsDiscretePre α := Iff.rfl

theorem isTrichotomousPre_respects :
    ∀ α β : ConstructivePreOrdinal.{u}, ConstructivePreOrdinal.setoid.r α β →
      IsTrichotomousPre α = IsTrichotomousPre β :=
  liftPred_respects IsTrichotomousPre fun e htri y₁ y₂ => by
    rcases htri (e.symm y₁) (e.symm y₂) with h1 | h2 | h3
    · exact Or.inl (by
        rw [← e.apply_symm_apply y₁, ← e.apply_symm_apply y₂]; exact e.map_rel_iff.mpr h1)
    · exact Or.inr (Or.inl (by rw [← e.apply_symm_apply y₁, ← e.apply_symm_apply y₂, h2]))
    · exact Or.inr (Or.inr (by
        rw [← e.apply_symm_apply y₁, ← e.apply_symm_apply y₂]; exact e.map_rel_iff.mpr h3))

/-- Property of a constructive ordinal being trichotomous. -/
def IsTrichotomous : ConstructiveOrd.{u} → Prop :=
  Quotient.lift IsTrichotomousPre isTrichotomousPre_respects
/-- Unfolding identity for `ConstructiveOrdinal.IsTrichotomous`. -/
theorem isTrichotomous_def (x : ConstructiveOrd.{u}) :
    IsTrichotomous x = Quotient.lift IsTrichotomousPre isTrichotomousPre_respects x := rfl
/-- Quotient characterization `IsTrichotomous (mk α) ↔ IsTrichotomousPre α`. -/
@[simp] theorem isTrichotomous_mk_iff (α : ConstructivePreOrdinal.{u}) :
    IsTrichotomous (mk α) ↔ IsTrichotomousPre α := Iff.rfl

/-- Every trichotomous pre-ordinal is discrete. -/
theorem IsTrichotomousPre.isDiscretePre {α : ConstructivePreOrdinal.{u}}
    (h : IsTrichotomousPre α) : IsDiscretePre α := fun x y =>
  match h x y with
  | Or.inl hlt => Or.inr (α.ne_of_lt hlt)
  | Or.inr (Or.inl heq) => Or.inl heq
  | Or.inr (Or.inr hgt) => Or.inr (α.ne_of_lt hgt).symm

/-- Every trichotomous constructive ordinal is discrete. -/
theorem IsTrichotomous.isDiscrete {x : ConstructiveOrd.{u}} (h : IsTrichotomous x) :
    IsDiscrete x := by
  rcases Quotient.exists_rep x with ⟨α, rfl⟩
  exact (isDiscrete_mk_iff α).mpr ((isTrichotomous_mk_iff α).mp h).isDiscretePre

/-- In a trichotomous pre-ordinal, any least element is trichotomous. -/
theorem IsTrichotomousPre.hasTrichotomousLeast {α : ConstructivePreOrdinal.{u}}
    (htri : IsTrichotomousPre α) (hleast : HasLeast α) : HasTrichotomousLeast α := by
  obtain ⟨a, ha⟩ := hleast; refine ⟨a, ha, fun x => ?_⟩
  rcases htri a x with hlt | heq | hgt
  · exact Or.inr hlt
  · exact Or.inl heq
  · exact False.elim (ha x hgt)

/-- A trichotomous constructive ordinal with a least element has a trichotomous least element. -/
theorem IsTrichotomous.hasTrichotomousLeastOrd {x : ConstructiveOrd.{u}}
    (htri : IsTrichotomous x) (hleast : HasLeastOrd x) : HasTrichotomousLeastOrd x := by
  rcases Quotient.exists_rep x with ⟨α, rfl⟩
  exact (hasTrichotomousLeastOrd_mk_iff α).mpr
    (((isTrichotomous_mk_iff α).mp htri).hasTrichotomousLeast ((hasLeastOrd_mk_iff α).mp hleast))

/-- In a discrete pre-ordinal, any least element is detachable. -/
theorem IsDiscretePre.hasDetachableLeast {α : ConstructivePreOrdinal.{u}}
    (hdisc : IsDiscretePre α) (hleast : HasLeast α) : HasDetachableLeast α :=
  let ⟨a, ha⟩ := hleast; ⟨a, ha, fun x => hdisc a x⟩

/-- A discrete constructive ordinal with a least element has a detachable least element. -/
theorem IsDiscrete.hasDetachableLeastOrd {x : ConstructiveOrd.{u}}
    (hdisc : IsDiscrete x) (hleast : HasLeastOrd x) : HasDetachableLeastOrd x := by
  rcases Quotient.exists_rep x with ⟨α, rfl⟩
  exact (hasDetachableLeastOrd_mk_iff α).mpr
    (((isDiscrete_mk_iff α).mp hdisc).hasDetachableLeast ((hasLeastOrd_mk_iff α).mp hleast))

/-- Under `ExcludedMiddle`, every `ConstructiveOrd` is trichotomous. -/
theorem isTrichotomous_of_excludedMiddle (hem : ExcludedMiddle)
    (x : ConstructiveOrd.{u}) : IsTrichotomous x := by
  rcases Quotient.exists_rep x with ⟨α, rfl⟩
  exact (isTrichotomous_mk_iff α).mpr (isTrichotomousPre_of_excludedMiddle hem α)

/-- Under `ExcludedMiddle`, every `ConstructiveOrd` is discrete. -/
theorem isDiscrete_of_excludedMiddle (hem : ExcludedMiddle)
    (x : ConstructiveOrd.{u}) : IsDiscrete x :=
  (isTrichotomous_of_excludedMiddle hem x).isDiscrete

/-- Discreteness of `propOrd` (`Ω`) is constructively equivalent to `ExcludedMiddle`. -/
theorem isDiscrete_propOrd_iff_excludedMiddle :
    IsDiscrete propOrd.{u} ↔ ExcludedMiddle := by
  constructor
  · intro h P
    rcases h (ULift.up True) (ULift.up P) with heq | hne
    · have h' : True = P := congrArg ULift.down heq; exact Or.inl (h' ▸ trivial)
    · exact Or.inr fun hP => hne (by congr 1; exact propext ⟨fun _ => hP, fun _ => trivial⟩)
  · exact fun hem => isDiscrete_of_excludedMiddle hem propOrd.{u}

/-- Trichotomy of `propOrd` (`Ω`) is constructively equivalent to `ExcludedMiddle`. -/
theorem isTrichotomous_propOrd_iff_excludedMiddle :
    IsTrichotomous propOrd.{u} ↔ ExcludedMiddle :=
  ⟨fun h => isDiscrete_propOrd_iff_excludedMiddle.mp h.isDiscrete,
    fun hem => isTrichotomous_of_excludedMiddle hem propOrd.{u}⟩

/-- Having a trichotomous least element in `propOrd` (`Ω`) is constructively equivalent to
`ExcludedMiddle`. -/
theorem hasTrichotomousLeastOrd_propOrd_iff_excludedMiddle :
    HasTrichotomousLeastOrd propOrd.{u} ↔ ExcludedMiddle := by
  constructor
  · rintro ⟨⟨a⟩, ha, htri⟩ P
    have haF : a = False :=
      propext ⟨fun haP => ha (ULift.up False) ⟨False.elim, haP⟩, False.elim⟩
    subst haF
    rcases htri (ULift.up P) with heq | hlt
    · have h' : False = P := congrArg ULift.down heq; exact Or.inr fun hP => h' ▸ hP
    · exact Or.inl hlt.2
  · intro hem
    exact (isTrichotomous_of_excludedMiddle hem propOrd.{u}).hasTrichotomousLeastOrd
      ((hasLeastOrd_mk_iff propOrdPre.{u}).mpr ⟨ULift.up False, fun _ h => h.2⟩)

end ConstructiveOrdinal

end Properties
