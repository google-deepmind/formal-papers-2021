module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bauer, "Instance reducibility and
   Weihrauch degrees", arXiv:2106.01734 (v5), https://arxiv.org/abs/2106.01734, DOI:
   https://doi.org/10.46298/lmcs-18(3:20)2022. Original paper copyright (c) 2022 Andrej Bauer,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Instance Reducibility, the Smyth Preorder, and Predicate Transfers

This file formalizes Section 1 and Sections 2.1–2.2 of Andrej Bauer,
*Instance reducibility and Weihrauch degrees* (`arXiv:2106.01734v5`).

Given predicates `φ` on `A` and `ψ` on `B`, `φ` is *instance reducible* to `ψ` (`φ ≤_I ψ`) when
`∀ x : A, ∃ y : B, ψ y → φ x`. Quotienting by mutual instance reducibility yields the poset of
*instance degrees*, which is equivalent to the reverse Smyth poset reflection `(UpperSet Prop)ᵒᵈ`.
Every declaration holds under standard Lean axioms; all core Section 2 constructions and theorems
avoid `Classical.choice` (`propext` and `Quot.sound` only), while the thin-category bridge
`PreorderEquiv.*CategoryEquivalence` (via `CategoryTheory`) and the introductory real-limit
motivation on `ℝ` use Mathlib's classical instances.

## Main declarations

* `InstancePred`, `InstancePred.InstanceLe`, `InstancePred.InstanceEquiv`, `InstanceDegree`,
  `InstanceDegree.orderIsoAntisymmetrization`: Bundled predicates, instance reducibility preorder,
  quotient poset of instance degrees, and antisymmetrization isomorphism.
* `PreorderEquiv`, `PreorderEquiv.equivCategoryEquivalence`,
  `PreorderEquiv.antisymmetrizationOrderIso`, `SmythSet`, `smythSet_le_iff`, `smythPosetIso`:
  Preorder equivalences, thin-category bridge, reverse Smyth preorder, and poset reflection.
* `InstancePred.toSmyth`, `InstancePred.ofSmyth`, `InstancePred.instancePredPreorderEquivSmyth`,
  `InstanceDegree.instanceDegreeOrderIsoUpperSet`: Essential smallness and constructive
  isomorphism `InstanceDegree.{u} ≃o (UpperSet Prop)ᵒᵈ`.
* `InstancePred.Witnesses`, `InstancePred.pullback`, `InstancePred.forallMap`,
  `InstancePred.existsMap`: Predicate transfers along maps and projection reduction chains.
* `InstancePred.lpoApproxMin`, `InstancePred.lpoReal`, `InstancePred.lpoPred_le_realOrderPred`,
  `InstancePred.real_trichotomy_imp_lpo`: Real-limit reduction from order trichotomy on `ℝ` to LPO.

## Source correspondence

* Section 1 (`introduction.tex`, ``): `InstancePred.forall_imp_of_le`,
  `` (`InstancePred.lpoApproxMin`, `InstancePred.lpoReal`,
  `InstancePred.tendsto_two_zpow_lpoApproxMin`, `InstancePred.lpo_of_lpoReal_le_zero_or_pos`,
  `InstancePred.lpoPred_le_realOrderPred`, `InstancePred.real_trichotomy_imp_lpo`), Definition 1.1
  (``, ``: `InstancePred`,
  `InstancePred.InstanceLe`, `InstancePred.InstanceEquiv`, `InstanceDegree`).
* Section 2.1 (`reducibility.tex`, ``): `PreorderEquiv`,
  `PreorderEquiv.antisymmetrizationOrderIso`, `SmythSet`, `smythSet_le_iff`, `smythPosetIso`, and
  Proposition 2.1 (``: `InstancePred.toSmyth`, `InstancePred.ofSmyth`,
  `InstancePred.instancePredPreorderEquivSmyth`, `InstanceDegree.instanceDegreeOrderIsoUpperSet`,
  `InstanceDegree.instanceDegreeOrderIsoUpperSet_eq_trans`).
* Section 2.2 (`reducibility.tex`, ``): `InstancePred.Witnesses`,
  `InstancePred.pullback`, `InstancePred.forallMap`, `InstancePred.existsMap`, and Lemma 2.2
  (``: `InstancePred.pullback_le`, `InstancePred.le_forallMap`,
  `InstancePred.le_pullback_of_surjective`, `InstancePred.pullback_equiv_of_surjective`,
  `InstancePred.existsMap_le_of_surjective`, `InstancePred.existsMap_snd_le`,
  `InstancePred.le_forallMap_snd`, `InstancePred.exists_fst_le`, `InstancePred.le_forall_fst`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_01734

universe u v w

/-- Scoped choice-free `PartialOrder Prop` instance definitionally equal to Mathlib's. -/
scoped instance (priority := high) instPartialOrderPropConstructive : PartialOrder Prop where
  le p q := p → q
  lt p q := (p → q) ∧ ¬ (q → p)
  le_refl _ := _root_.id
  le_trans _ _ _ h₁ h₂ hp := h₂ (h₁ hp)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h₁ h₂ := propext ⟨h₁, h₂⟩

/-- Scoped choice-free `PartialOrder (UpperSet α)` instance definitionally equal to Mathlib's. -/
scoped instance (priority := high) instPartialOrderUpperSetConstructive
    {α : Type u} [LE α] : PartialOrder (UpperSet α) where
  le s t := ∀ ⦃a : α⦄, a ∈ t → a ∈ s
  lt s t := (∀ ⦃a : α⦄, a ∈ t → a ∈ s) ∧ ¬ (∀ ⦃a : α⦄, a ∈ s → a ∈ t)
  le_refl _ _ h := h
  le_trans _ _ _ h₁ h₂ _ h := h₁ (h₂ h)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h₁ h₂ := UpperSet.ext (Set.ext fun _ ↦ ⟨fun h ↦ h₂ h, fun h ↦ h₁ h⟩)

/-- File-local choice-free thin `SmallCategory` instance on preorders. -/
local instance (priority := high) instSmallCategoryPreorderConstructive
    (α : Type u) [Preorder α] : CategoryTheory.SmallCategory α where
  Hom U V := ULift (PLift (U ≤ V))
  id X := ⟨⟨le_refl X⟩⟩
  comp f g := ⟨⟨le_trans f.down.down g.down.down⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-! ### Definition of instance predicates and instance degrees -/

/-- A bundled predicate consisting of a carrier type `carrier : Type u` and a proposition-valued
predicate `pred : carrier → Prop`. -/
structure InstancePred : Type (u + 1) where
  /-- The underlying domain of instances. -/
  carrier : Type u
  /-- The property to be established on each instance. -/
  pred : carrier → Prop

namespace InstancePred

/-- Coercion allowing an `InstancePred` `P` to be applied directly to elements of `P.carrier`. -/
instance instCoeFun : CoeFun InstancePred.{u} (fun P ↦ P.carrier → Prop) where
  coe P := P.pred

@[simp] theorem coe_mk (A : Type u) (φ : A → Prop) : ⇑(InstancePred.mk A φ) = φ := rfl

/-- Instance reducibility between bundled predicates: `P` reduces to `Q` when for every
`x : P.carrier` there exists `y : Q.carrier` with `Q y → P x`. -/
@[expose] def InstanceLe (P Q : InstancePred.{u}) : Prop :=
  ∀ x : P.carrier, ∃ y : Q.carrier, Q y → P x
theorem instanceLe_def (P Q : InstancePred.{u}) :
    P.InstanceLe Q ↔ ∀ x : P.carrier, ∃ y : Q.carrier, Q y → P x := Iff.rfl

/-- Instance reducibility makes `InstancePred.{u}` into a preorder. -/
instance instPreorder : Preorder InstancePred.{u} where
  le := InstanceLe
  le_refl P x := ⟨x, _root_.id⟩
  le_trans _ _ _ hPQ hQR x :=
    let ⟨y, hy⟩ := hPQ x; let ⟨z, hz⟩ := hQR y; ⟨z, fun hRz ↦ hy (hz hRz)⟩

theorem le_def (P Q : InstancePred.{u}) : (P ≤ Q) = P.InstanceLe Q := rfl
@[simp, grind =] theorem le_iff {P Q : InstancePred.{u}} :
    P ≤ Q ↔ ∀ x : P.carrier, ∃ y : Q.carrier, Q y → P x := Iff.rfl

/-- If `P` is instance reducible to `Q` and `Q` holds universally, then `P` holds universally. -/
theorem forall_imp_of_le {P Q : InstancePred.{u}} (h : P ≤ Q) (hQ : ∀ y : Q.carrier, Q y) :
    ∀ x : P.carrier, P x := fun x ↦ let ⟨y, hy⟩ := h x; hy (hQ y)

/-- Mutual instance reducibility `P ≤ Q ∧ Q ≤ P` between two bundled predicates. -/
@[expose] def InstanceEquiv (P Q : InstancePred.{u}) : Prop := P ≤ Q ∧ Q ≤ P
theorem instanceEquiv_def (P Q : InstancePred.{u}) : P.InstanceEquiv Q ↔ P ≤ Q ∧ Q ≤ P := Iff.rfl
@[simp, grind =] theorem instanceEquiv_iff {P Q : InstancePred.{u}} :
    P.InstanceEquiv Q ↔ (∀ x, ∃ y, Q y → P x) ∧ (∀ y, ∃ x, P x → Q y) := Iff.rfl
theorem instanceEquiv_iff_le {P Q : InstancePred.{u}} :
    P.InstanceEquiv Q ↔ P ≤ Q ∧ Q ≤ P := Iff.rfl

/-- Reflexivity of instance equivalence. -/
@[refl] theorem InstanceEquiv.refl (P : InstancePred.{u}) : P.InstanceEquiv P := ⟨le_rfl, le_rfl⟩

/-- Symmetry of instance equivalence. -/
@[symm] theorem InstanceEquiv.symm {P Q : InstancePred.{u}} (h : P.InstanceEquiv Q) :
    Q.InstanceEquiv P := ⟨h.2, h.1⟩

/-- Transitivity of instance equivalence. -/
@[trans] theorem InstanceEquiv.trans {P Q R : InstancePred.{u}}
    (hPQ : P.InstanceEquiv Q) (hQR : Q.InstanceEquiv R) : P.InstanceEquiv R :=
  ⟨hPQ.1.trans hQR.1, hQR.2.trans hPQ.2⟩

/-- The `Setoid` on `InstancePred.{u}` given by mutual instance reducibility `InstanceEquiv`. -/
instance setoid : Setoid InstancePred.{u} where
  r := InstanceEquiv
  iseqv := ⟨InstanceEquiv.refl, InstanceEquiv.symm, InstanceEquiv.trans⟩

@[simp, grind =] theorem equiv_iff_instanceEquiv {P Q : InstancePred.{u}} :
    (P ≈ Q) ↔ P.InstanceEquiv Q := Iff.rfl

end InstancePred

/-- An *instance degree* is an equivalence class of bundled predicates under `InstanceEquiv`. -/
@[expose] def InstanceDegree : Type (u + 1) := Quotient (@InstancePred.setoid.{u})

namespace InstanceDegree

/-- The instance degree of a bundled predicate `P`. -/
@[expose] def mk (P : InstancePred.{u}) : InstanceDegree.{u} := Quotient.mk' P

/-- Induction principle for `InstanceDegree`. -/
@[elab_as_elim] protected theorem ind {motive : InstanceDegree.{u} → Prop}
    (h : ∀ P : InstancePred.{u}, motive (mk P)) (d : InstanceDegree.{u}) : motive d :=
  Quotient.ind h d

/-- Two-argument induction principle for `InstanceDegree`. -/
@[elab_as_elim] protected theorem ind₂ {motive : InstanceDegree.{u} → InstanceDegree.{u} → Prop}
    (h : ∀ P Q : InstancePred.{u}, motive (mk P) (mk Q)) (a b : InstanceDegree.{u}) : motive a b :=
  Quotient.ind₂ h a b

/-- Three-argument induction principle for `InstanceDegree`. -/
@[elab_as_elim] protected theorem ind₃
    {motive : InstanceDegree.{u} → InstanceDegree.{u} → InstanceDegree.{u} → Prop}
    (h : ∀ P Q R : InstancePred.{u}, motive (mk P) (mk Q) (mk R))
    (a b c : InstanceDegree.{u}) : motive a b c :=
  Quotient.ind₂ (fun P Q ↦ Quotient.ind (fun R ↦ h P Q R) c) a b

/-- The partial order on instance degrees induced by instance reducibility. -/
instance instPartialOrder : PartialOrder InstanceDegree.{u} where
  le := Quotient.lift₂ (· ≤ ·) fun _ _ _ _ h₁ h₂ ↦
    propext ⟨fun h ↦ h₁.2.trans (h.trans h₂.1), fun h ↦ h₁.1.trans (h.trans h₂.2)⟩
  le_refl := InstanceDegree.ind fun _ ↦ le_rfl
  le_trans a b c := InstanceDegree.ind₃ (fun _ _ _ hab hbc ↦ hab.trans hbc) a b c
  le_antisymm a b := InstanceDegree.ind₂ (fun _ _ hab hba ↦ Quotient.sound ⟨hab, hba⟩) a b

@[simp, grind =] theorem mk_le_mk {P Q : InstancePred.{u}} : mk P ≤ mk Q ↔ P ≤ Q := Iff.rfl
theorem mk_eq_mk {P Q : InstancePred.{u}} : mk P = mk Q ↔ P.InstanceEquiv Q := Quotient.eq
@[simp, grind =] theorem mk_eq_mk_iff_le {P Q : InstancePred.{u}} :
    mk P = mk Q ↔ P ≤ Q ∧ Q ≤ P := Quotient.eq

/-- Canonical `OrderIso` with `Antisymmetrization InstancePred.{u} (· ≤ ·)`. -/
def orderIsoAntisymmetrization :
    InstanceDegree.{u} ≃o Antisymmetrization InstancePred.{u} (· ≤ ·) where
  toFun := Quotient.lift (toAntisymmetrization (· ≤ ·)) fun _ _ h ↦ Quotient.sound h
  invFun := Quotient.lift mk fun _ _ h ↦ Quotient.sound h
  left_inv := InstanceDegree.ind fun _ ↦ rfl
  right_inv := Quotient.ind fun _ ↦ rfl
  map_rel_iff' := @fun a b ↦ InstanceDegree.ind₂ (fun _ _ ↦ Iff.rfl) a b

@[simp, grind =] theorem orderIsoAntisymmetrization_apply_mk (P : InstancePred.{u}) :
    orderIsoAntisymmetrization (mk P) = toAntisymmetrization (· ≤ ·) P := by rfl
@[simp, grind =] theorem orderIsoAntisymmetrization_symm_apply (P : InstancePred.{u}) :
    orderIsoAntisymmetrization.symm (toAntisymmetrization (· ≤ ·) P) = mk P := by rfl

end InstanceDegree

/-! ### Preorder equivalences, the Smyth preorder, and poset reflection -/

/-- An equivalence of preorders `(L, ≤)` and `(K, ≤)`, consisting of monotone back-and-forth maps
whose composites are pointwise mutually reducible. -/
structure PreorderEquiv (L : Type u) (K : Type v) [Preorder L] [Preorder K] where
  /-- Forward monotone map. -/
  toFun : L → K
  /-- Inverse monotone map. -/
  invFun : K → L
  /-- Monotonicity of `toFun`. -/
  monotone_toFun : Monotone toFun
  /-- Monotonicity of `invFun`. -/
  monotone_invFun : Monotone invFun
  /-- Every element of `L` is mutually reducible with `invFun (toFun x)`. -/
  left_inv : ∀ x : L, invFun (toFun x) ≤ x ∧ x ≤ invFun (toFun x)
  /-- Every element of `K` is mutually reducible with `toFun (invFun y)`. -/
  right_inv : ∀ y : K, toFun (invFun y) ≤ y ∧ y ≤ toFun (invFun y)

namespace PreorderEquiv

section Basic

variable {L : Type u} {K : Type v} {M : Type w} [Preorder L] [Preorder K] [Preorder M]

variable (L) in
/-- Identity equivalence of a preorder with itself. -/
def refl : PreorderEquiv L L where
  toFun := _root_.id
  invFun := _root_.id
  monotone_toFun := monotone_id
  monotone_invFun := monotone_id
  left_inv _ := ⟨le_rfl, le_rfl⟩
  right_inv _ := ⟨le_rfl, le_rfl⟩

variable (L) in
@[simp, grind =] theorem refl_toFun : (refl L).toFun = _root_.id := by rfl

variable (L) in
@[simp, grind =] theorem refl_invFun : (refl L).invFun = _root_.id := by rfl

/-- Symmetry of preorder equivalence. -/
@[symm] def symm (e : PreorderEquiv L K) : PreorderEquiv K L where
  toFun := e.invFun
  invFun := e.toFun
  monotone_toFun := e.monotone_invFun
  monotone_invFun := e.monotone_toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

@[simp, grind =] theorem symm_toFun (e : PreorderEquiv L K) : e.symm.toFun = e.invFun := by rfl
@[simp, grind =] theorem symm_invFun (e : PreorderEquiv L K) : e.symm.invFun = e.toFun := by rfl

/-- Composition of preorder equivalences. -/
@[trans] def trans (e₁ : PreorderEquiv L K) (e₂ : PreorderEquiv K M) : PreorderEquiv L M where
  toFun := e₂.toFun ∘ e₁.toFun
  invFun := e₁.invFun ∘ e₂.invFun
  monotone_toFun := e₂.monotone_toFun.comp e₁.monotone_toFun
  monotone_invFun := e₁.monotone_invFun.comp e₂.monotone_invFun
  left_inv x :=
    ⟨(e₁.monotone_invFun (e₂.left_inv (e₁.toFun x)).1).trans (e₁.left_inv x).1,
      (e₁.left_inv x).2.trans (e₁.monotone_invFun (e₂.left_inv (e₁.toFun x)).2)⟩
  right_inv z :=
    ⟨(e₂.monotone_toFun (e₁.right_inv (e₂.invFun z)).1).trans (e₂.right_inv z).1,
      (e₂.right_inv z).2.trans (e₂.monotone_toFun (e₁.right_inv (e₂.invFun z)).2)⟩

@[simp, grind =] theorem trans_toFun (e₁ : PreorderEquiv L K) (e₂ : PreorderEquiv K M) :
    (e₁.trans e₂).toFun = e₂.toFun ∘ e₁.toFun := by rfl

@[simp, grind =] theorem trans_invFun (e₁ : PreorderEquiv L K) (e₂ : PreorderEquiv K M) :
    (e₁.trans e₂).invFun = e₁.invFun ∘ e₂.invFun := by rfl

/-- Forward map of a `PreorderEquiv` bundled as an `OrderHom`. -/
def toOrderHom (e : PreorderEquiv L K) : L →o K := ⟨e.toFun, e.monotone_toFun⟩

/-- Inverse map of a `PreorderEquiv` bundled as an `OrderHom`. -/
def invOrderHom (e : PreorderEquiv L K) : K →o L := ⟨e.invFun, e.monotone_invFun⟩

/-- A preorder equivalence `PreorderEquiv L K` induces a categorical equivalence `L ≌ K` between
the corresponding thin preorder categories. -/
def toCategoryEquivalence (e : PreorderEquiv L K) : CategoryTheory.Equivalence L K where
  functor := { obj := e.toFun, map := fun f ↦ ⟨⟨e.monotone_toFun f.down.down⟩⟩,
               map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl }
  inverse := { obj := e.invFun, map := fun f ↦ ⟨⟨e.monotone_invFun f.down.down⟩⟩,
               map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl }
  unitIso :=
    { hom := { app := fun x ↦ ⟨⟨(e.left_inv x).2⟩⟩, naturality := fun _ _ _ ↦ rfl }
      inv := { app := fun x ↦ ⟨⟨(e.left_inv x).1⟩⟩, naturality := fun _ _ _ ↦ rfl }
      hom_inv_id := rfl, inv_hom_id := rfl }
  counitIso :=
    { hom := { app := fun y ↦ ⟨⟨(e.right_inv y).1⟩⟩, naturality := fun _ _ _ ↦ rfl }
      inv := { app := fun y ↦ ⟨⟨(e.right_inv y).2⟩⟩, naturality := fun _ _ _ ↦ rfl }
      hom_inv_id := rfl, inv_hom_id := rfl }
  functor_unitIso_comp _ := rfl

/-- A categorical equivalence `L ≌ K` between thin preorder categories yields a
`PreorderEquiv L K`. -/
def ofCategoryEquivalence (E : CategoryTheory.Equivalence L K) : PreorderEquiv L K where
  toFun := E.functor.obj
  invFun := E.inverse.obj
  monotone_toFun _ _ h := (E.functor.map ⟨⟨h⟩⟩).down.down
  monotone_invFun _ _ h := (E.inverse.map ⟨⟨h⟩⟩).down.down
  left_inv x := ⟨(E.unitIso.inv.app x).down.down, (E.unitIso.hom.app x).down.down⟩
  right_inv y := ⟨(E.counitIso.hom.app y).down.down, (E.counitIso.inv.app y).down.down⟩

/-- Bijection between `PreorderEquiv L K` and categorical equivalences `L ≌ K` of thin preorder
categories. -/
def equivCategoryEquivalence : PreorderEquiv L K ≃ CategoryTheory.Equivalence L K where
  toFun := toCategoryEquivalence
  invFun := ofCategoryEquivalence
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalent preorders have order-isomorphic antisymmetrization posets. -/
def antisymmetrizationOrderIso (e : PreorderEquiv L K) :
    Antisymmetrization L (· ≤ ·) ≃o Antisymmetrization K (· ≤ ·) where
  toFun := e.toOrderHom.antisymmetrization
  invFun := e.invOrderHom.antisymmetrization
  left_inv := Quotient.ind fun x ↦ Quotient.sound (e.left_inv x)
  right_inv := Quotient.ind fun y ↦ Quotient.sound (e.right_inv y)
  map_rel_iff' := @fun a b ↦ Quotient.ind₂
    (fun x y ↦ ⟨fun h ↦ (e.left_inv x).2.trans ((e.monotone_invFun h).trans (e.left_inv y).1),
      fun h ↦ e.monotone_toFun h⟩) a b

@[simp, grind =] theorem antisymmetrizationOrderIso_apply (e : PreorderEquiv L K) (x : L) :
    e.antisymmetrizationOrderIso (toAntisymmetrization (· ≤ ·) x) =
      toAntisymmetrization (· ≤ ·) (e.toFun x) := by rfl

@[simp, grind =] theorem antisymmetrizationOrderIso_symm_apply (e : PreorderEquiv L K) (y : K) :
    e.antisymmetrizationOrderIso.symm (toAntisymmetrization (· ≤ ·) y) =
      toAntisymmetrization (· ≤ ·) (e.invFun y) := by rfl

end Basic

end PreorderEquiv

/-- Wrapper around `Set L` equipped with the reverse Smyth preorder
`S ≤ T ↔ (upperClosure S.toSet : Set L) ⊆ upperClosure T.toSet`. -/
@[ext] structure SmythSet (L : Type u) where
  /-- Construct a `SmythSet` from a subset of `L`. -/
  ofSet ::
  /-- The underlying subset of `L`. -/
  toSet : Set L

@[simp] theorem SmythSet.toSet_ofSet {L : Type u} (s : Set L) : (SmythSet.ofSet s).toSet = s := rfl
@[simp] theorem SmythSet.ofSet_toSet {L : Type u} (S : SmythSet L) : SmythSet.ofSet S.toSet = S :=
  rfl

section SmythPreorder

variable {L : Type u} [Preorder L]

/-- The reverse Smyth preorder on subsets of `L`: `S ≤ T` iff the upper closure of `S` is
contained in the upper closure of `T`. -/
instance instPreorderSmythSet : Preorder (SmythSet L) where
  le S T := (upperClosure S.toSet : Set L) ⊆ upperClosure T.toSet
  le_refl _ _ h := h
  le_trans _ _ _ hST hTU _ h := hTU (hST h)

theorem smythSet_le_def (S T : SmythSet L) :
    S ≤ T ↔ (upperClosure S.toSet : Set L) ⊆ upperClosure T.toSet := Iff.rfl

/-- Explicit elementwise characterization of the reverse Smyth preorder:
`S ≤ T` iff every `x ∈ S` is bounded below by some `y ∈ T`. -/
@[simp, grind =] theorem smythSet_le_iff {S T : SmythSet L} :
    S ≤ T ↔ ∀ x ∈ S.toSet, ∃ y ∈ T.toSet, y ≤ x :=
  ⟨fun h _ hx ↦ mem_upperClosure.mp (h (subset_upperClosure hx)),
   fun h _ hz ↦ let ⟨x, hx, hxz⟩ := mem_upperClosure.mp hz
     let ⟨y, hy, hyx⟩ := h x hx; mem_upperClosure.mpr ⟨y, hy, hyx.trans hxz⟩⟩

variable (L) in
/-- Poset reflection of the reverse Smyth preorder: the antisymmetrization of `SmythSet L` is
order-isomorphic via `upperClosure` to `(UpperSet L)ᵒᵈ` (upper sets of `L` ordered by `⊆`). -/
def smythPosetIso : Antisymmetrization (SmythSet L) (· ≤ ·) ≃o (UpperSet L)ᵒᵈ where
  toFun := Quotient.lift (fun S : SmythSet L ↦ OrderDual.toDual (upperClosure S.toSet))
    fun _ _ h ↦ congrArg OrderDual.toDual <| UpperSet.ext <|
      Set.ext fun _ ↦ ⟨fun hx ↦ h.1 hx, fun hx ↦ h.2 hx⟩
  invFun U := toAntisymmetrization (· ≤ ·) (SmythSet.ofSet (SetLike.coe (OrderDual.ofDual U)))
  left_inv := Quotient.ind fun S ↦ Quotient.sound
    ⟨fun _ hx ↦ let ⟨_, hy, hyx⟩ := mem_upperClosure.mp hx; (upperClosure S.toSet).upper hyx hy,
     fun _ hx ↦ subset_upperClosure hx⟩
  right_inv U := congrArg OrderDual.toDual <| UpperSet.ext <| Set.ext fun _ ↦
    ⟨fun hx ↦ let ⟨_, hy, hyx⟩ := mem_upperClosure.mp hx; (OrderDual.ofDual U).upper hyx hy,
     fun hx ↦ subset_upperClosure hx⟩
  map_rel_iff' := @fun a b ↦ Quotient.ind₂ (fun _ _ ↦ Iff.rfl) a b

@[simp, grind =] theorem smythPosetIso_apply_mk (S : SmythSet L) :
    smythPosetIso L (toAntisymmetrization (· ≤ ·) S) = OrderDual.toDual (upperClosure S.toSet) :=
  by rfl

@[simp, grind =] theorem smythPosetIso_symm_apply (U : (UpperSet L)ᵒᵈ) :
    (smythPosetIso L).symm U =
      toAntisymmetrization (· ≤ ·) (SmythSet.ofSet (SetLike.coe (OrderDual.ofDual U))) := by rfl

end SmythPreorder

/-! ### Essential smallness of instance predicates and `(UpperSet Prop)ᵒᵈ` isomorphism -/

namespace InstancePred

/-- Image of a bundled predicate `P` in `SmythSet Prop`, consisting of all truth values `P x`. -/
@[expose] def toSmyth (P : InstancePred.{u}) : SmythSet Prop := ⟨Set.range P.pred⟩

theorem toSmyth_def (P : InstancePred.{u}) : P.toSmyth = ⟨Set.range P.pred⟩ := rfl

@[simp, grind =] theorem mem_toSmyth_iff {P : InstancePred.{u}} {p : Prop} :
    p ∈ P.toSmyth.toSet ↔ ∃ x : P.carrier, P x = p := Iff.rfl

/-- Canonical bundled predicate in universe `u` associated to `S : SmythSet Prop`, with carrier
`ULift.{u} { p : Prop // p ∈ S.toSet }` and tautological evaluation `x ↦ x.down.1`. -/
@[expose] def ofSmyth (S : SmythSet Prop) : InstancePred.{u} :=
  ⟨ULift.{u} { p : Prop // p ∈ S.toSet }, fun x ↦ x.down.1⟩

theorem ofSmyth_def (S : SmythSet Prop) :
    ofSmyth.{u} S = ⟨ULift.{u} { p : Prop // p ∈ S.toSet }, fun x ↦ x.down.1⟩ := rfl

@[simp, grind =] theorem ofSmyth_carrier (S : SmythSet Prop) :
    (ofSmyth.{u} S).carrier = ULift.{u} { p : Prop // p ∈ S.toSet } := rfl

@[simp, grind =] theorem ofSmyth_apply (S : SmythSet Prop)
    (x : ULift.{u} { p : Prop // p ∈ S.toSet }) : (ofSmyth.{u} S) x = x.down.1 := rfl

@[simp, grind =] theorem toSmyth_ofSmyth (S : SmythSet Prop) : (ofSmyth.{u} S).toSmyth = S := by
  ext p; exact ⟨fun ⟨⟨⟨_, hq⟩⟩, h⟩ ↦ h ▸ hq, fun hp ↦ ⟨⟨⟨p, hp⟩⟩, rfl⟩⟩

/-- Monotonicity of `toSmyth` with respect to instance reducibility and the reverse Smyth
preorder. -/
theorem toSmyth_mono : Monotone (toSmyth.{u}) := fun _ Q hPQ ↦
  smythSet_le_iff.mpr fun _ ⟨x, h⟩ ↦ let ⟨y, hy⟩ := hPQ x; ⟨Q y, ⟨y, rfl⟩, h ▸ hy⟩

/-- Monotonicity of `ofSmyth` with respect to the reverse Smyth preorder and instance
reducibility. -/
theorem ofSmyth_mono : Monotone (ofSmyth.{u}) := fun _ _ hST ⟨⟨p, hp⟩⟩ ↦
  let ⟨q, hq, hqp⟩ := smythSet_le_iff.mp hST p hp; ⟨⟨⟨q, hq⟩⟩, hqp⟩

/-- Equivalence between the large preorder `InstancePred.{u}` (`Type (u + 1)`) and the small
reverse Smyth preorder `SmythSet Prop` (`Type 0`). -/
def instancePredPreorderEquivSmyth : PreorderEquiv InstancePred.{u} (SmythSet Prop) where
  toFun := toSmyth
  invFun := ofSmyth
  monotone_toFun := toSmyth_mono
  monotone_invFun := ofSmyth_mono
  left_inv P := ⟨fun ⟨⟨_, ⟨x, h⟩⟩⟩ ↦ ⟨x, fun hPx ↦ h ▸ hPx⟩,
    fun x ↦ ⟨⟨⟨P x, ⟨x, rfl⟩⟩⟩, _root_.id⟩⟩
  right_inv S := by rw [toSmyth_ofSmyth]; exact ⟨le_rfl, le_rfl⟩

/-- The map `InstancePred.toSmyth` both preserves and reflects the instance reducibility order. -/
@[grind =] theorem toSmyth_le_toSmyth_iff {P Q : InstancePred.{u}} :
    P.toSmyth ≤ Q.toSmyth ↔ P ≤ Q :=
  ⟨fun h x ↦ let ⟨_, ⟨y, rfl⟩, hq⟩ := smythSet_le_iff.mp h (P x) ⟨x, rfl⟩; ⟨y, hq⟩,
   fun h ↦ toSmyth_mono h⟩

end InstancePred

namespace InstanceDegree

/-- Constructive order isomorphism between `InstanceDegree.{u}` and the inclusion-ordered frame
`(UpperSet Prop)ᵒᵈ` of upper sets of propositions, built directly without `Classical.choice`. -/
def instanceDegreeOrderIsoUpperSet : InstanceDegree.{u} ≃o (UpperSet Prop)ᵒᵈ where
  toFun := Quotient.lift
    (fun P : InstancePred.{u} ↦ OrderDual.toDual (upperClosure P.toSmyth.toSet))
    fun _ _ h ↦ congrArg OrderDual.toDual <| UpperSet.ext <|
      Set.ext fun _ ↦ ⟨fun hx ↦ InstancePred.toSmyth_mono h.1 hx,
        fun hx ↦ InstancePred.toSmyth_mono h.2 hx⟩
  invFun U := mk (InstancePred.ofSmyth ⟨SetLike.coe (OrderDual.ofDual U)⟩)
  left_inv := InstanceDegree.ind fun P ↦ Quotient.sound <|
    show (InstancePred.ofSmyth _).InstanceEquiv P from
      ⟨fun ⟨⟨_, hp⟩⟩ ↦ let ⟨_, ⟨x, rfl⟩, hxp⟩ := mem_upperClosure.mp hp; ⟨x, hxp⟩,
       fun x ↦ ⟨⟨⟨P x, subset_upperClosure ⟨x, rfl⟩⟩⟩, _root_.id⟩⟩
  right_inv U := by
    change OrderDual.toDual
      (upperClosure (InstancePred.ofSmyth ⟨SetLike.coe (OrderDual.ofDual U)⟩).toSmyth.toSet) = U
    rw [InstancePred.toSmyth_ofSmyth]
    exact congrArg OrderDual.toDual <| UpperSet.ext <| Set.ext fun _ ↦
      ⟨fun hp ↦ let ⟨_, hq, hqp⟩ := mem_upperClosure.mp hp; (OrderDual.ofDual U).upper hqp hq,
       fun hp ↦ subset_upperClosure hp⟩
  map_rel_iff' := @fun a b ↦ InstanceDegree.ind₂
    (fun P Q ↦ InstancePred.toSmyth_le_toSmyth_iff (P := P) (Q := Q)) a b

@[simp, grind =] theorem instanceDegreeOrderIsoUpperSet_apply_mk (P : InstancePred.{u}) :
    instanceDegreeOrderIsoUpperSet (mk P) = OrderDual.toDual (upperClosure (Set.range P.pred)) :=
  by rfl

@[simp, grind =] theorem instanceDegreeOrderIsoUpperSet_symm_apply (U : (UpperSet Prop)ᵒᵈ) :
    instanceDegreeOrderIsoUpperSet.symm U =
      mk (InstancePred.ofSmyth ⟨SetLike.coe (OrderDual.ofDual U)⟩) := by rfl

/-- Agreement of `instanceDegreeOrderIsoUpperSet` with the composite of
`orderIsoAntisymmetrization`, `instancePredPreorderEquivSmyth`, and `smythPosetIso Prop`. -/
theorem instanceDegreeOrderIsoUpperSet_eq_trans :
    instanceDegreeOrderIsoUpperSet.{u} =
      (orderIsoAntisymmetrization.trans
        InstancePred.instancePredPreorderEquivSmyth.antisymmetrizationOrderIso).trans
        (smythPosetIso Prop) :=
  OrderIso.ext <| funext <| InstanceDegree.ind fun _ ↦ rfl

end InstanceDegree

/-! ### Transfer of predicates along maps -/

namespace InstancePred

/-- A function `f : P.carrier → Q.carrier` *witnesses* the instance reduction `P ≤ Q` when
`Q (f x) → P x` holds for every `x : P.carrier`. -/
@[expose] def Witnesses (P Q : InstancePred.{u}) (f : P.carrier → Q.carrier) : Prop :=
  ∀ x : P.carrier, Q (f x) → P x

theorem witnesses_def (P Q : InstancePred.{u}) (f : P.carrier → Q.carrier) :
    P.Witnesses Q f ↔ ∀ x : P.carrier, Q (f x) → P x := Iff.rfl
@[simp, grind =] theorem witnesses_iff {P Q : InstancePred.{u}} {f : P.carrier → Q.carrier} :
    P.Witnesses Q f ↔ ∀ x : P.carrier, Q (f x) → P x := Iff.rfl

/-- Any map witnessing `P.Witnesses Q f` establishes `P ≤ Q`. -/
theorem Witnesses.le {P Q : InstancePred.{u}} {f : P.carrier → Q.carrier}
    (hf : P.Witnesses Q f) : P ≤ Q := fun x ↦ ⟨f x, hf x⟩

/-- The identity map witnesses `P ≤ P`. -/
theorem Witnesses.id (P : InstancePred.{u}) : P.Witnesses P _root_.id := fun _ ↦ _root_.id

/-- Composition of reduction witnesses. -/
theorem Witnesses.comp {P Q R : InstancePred.{u}} {g : Q.carrier → R.carrier}
    {f : P.carrier → Q.carrier} (hg : Q.Witnesses R g) (hf : P.Witnesses Q f) :
    P.Witnesses R (g ∘ f) := fun x hR ↦ hf x (hg (f x) hR)

section Transfer

variable {A B : Type u}

/-- Inverse-image transfer `f^* Q` pulling a predicate `Q` back along `f : A → Q.carrier`. -/
@[expose] def pullback (Q : InstancePred.{u}) (f : A → Q.carrier) : InstancePred.{u} :=
  ⟨A, fun x ↦ Q (f x)⟩

theorem pullback_def (Q : InstancePred.{u}) (f : A → Q.carrier) :
    Q.pullback f = ⟨A, fun x ↦ Q (f x)⟩ := rfl
@[simp, grind =] theorem pullback_carrier (Q : InstancePred.{u}) (f : A → Q.carrier) :
    (Q.pullback f).carrier = A := rfl
@[simp, grind =] theorem pullback_apply (Q : InstancePred.{u}) (f : A → Q.carrier) (x : A) :
    (Q.pullback f) x = Q (f x) := rfl

/-- Universal transfer `∀_f P` pushing `P` forward along `f : P.carrier → B` via fiber `∀`. -/
@[expose] def forallMap (P : InstancePred.{u}) (f : P.carrier → B) : InstancePred.{u} :=
  ⟨B, fun y ↦ ∀ x : P.carrier, f x = y → P x⟩

theorem forallMap_def (P : InstancePred.{u}) (f : P.carrier → B) :
    P.forallMap f = ⟨B, fun y ↦ ∀ x : P.carrier, f x = y → P x⟩ := rfl
@[simp, grind =] theorem forallMap_carrier (P : InstancePred.{u}) (f : P.carrier → B) :
    (P.forallMap f).carrier = B := rfl
@[simp, grind =] theorem forallMap_apply (P : InstancePred.{u}) (f : P.carrier → B) (y : B) :
    (P.forallMap f) y ↔ ∀ x : P.carrier, f x = y → P x := Iff.rfl

/-- Existential transfer `∃_f P` pushing `P` forward along `f : P.carrier → B` via fiber `∃`. -/
@[expose] def existsMap (P : InstancePred.{u}) (f : P.carrier → B) : InstancePred.{u} :=
  ⟨B, fun y ↦ ∃ x : P.carrier, f x = y ∧ P x⟩

theorem existsMap_def (P : InstancePred.{u}) (f : P.carrier → B) :
    P.existsMap f = ⟨B, fun y ↦ ∃ x : P.carrier, f x = y ∧ P x⟩ := rfl
@[simp, grind =] theorem existsMap_carrier (P : InstancePred.{u}) (f : P.carrier → B) :
    (P.existsMap f).carrier = B := rfl
@[simp, grind =] theorem existsMap_apply (P : InstancePred.{u}) (f : P.carrier → B) (y : B) :
    (P.existsMap f) y ↔ ∃ x : P.carrier, f x = y ∧ P x := Iff.rfl

/-- The map `f` itself witnesses `Q.pullback f ≤ Q`. -/
theorem witnesses_pullback (Q : InstancePred.{u}) (f : A → Q.carrier) :
    (Q.pullback f).Witnesses Q f := fun _ ↦ _root_.id

/-- Pulling a predicate back along any map `f` yields `Q.pullback f ≤ Q`. -/
theorem pullback_le (Q : InstancePred.{u}) (f : A → Q.carrier) : Q.pullback f ≤ Q :=
  (witnesses_pullback Q f).le

/-- The map `f` itself witnesses `P ≤ P.forallMap f`. -/
theorem witnesses_forallMap (P : InstancePred.{u}) (f : P.carrier → B) :
    P.Witnesses (P.forallMap f) f := fun x h ↦ h x rfl

/-- Pushing a predicate forward by universal fiber quantification yields `P ≤ P.forallMap f`. -/
theorem le_forallMap (P : InstancePred.{u}) (f : P.carrier → B) : P ≤ P.forallMap f :=
  (witnesses_forallMap P f).le

/-- When `f : A → Q.carrier` is surjective, `Q` reduces to `Q.pullback f`. -/
theorem le_pullback_of_surjective (Q : InstancePred.{u}) {f : A → Q.carrier}
    (hf : Function.Surjective f) : Q ≤ Q.pullback f := by
  intro y; obtain ⟨x, rfl⟩ := hf y; exact ⟨x, _root_.id⟩

/-- Pulling back along a surjective map preserves `InstanceEquiv`. -/
theorem pullback_equiv_of_surjective (Q : InstancePred.{u}) {f : A → Q.carrier}
    (hf : Function.Surjective f) : (Q.pullback f).InstanceEquiv Q :=
  ⟨pullback_le Q f, le_pullback_of_surjective Q hf⟩

/-- When `f : P.carrier → B` is surjective, `P.existsMap f` reduces to `P`. -/
theorem existsMap_le_of_surjective (P : InstancePred.{u}) {f : P.carrier → B}
    (hf : Function.Surjective f) : P.existsMap f ≤ P := by
  intro y; obtain ⟨x, rfl⟩ := hf y; exact ⟨x, fun hPx ↦ ⟨x, rfl, hPx⟩⟩

/-- Existential transfer along `Prod.snd : A × B → B` when `A` is inhabited. -/
theorem existsMap_snd_le [hA : Nonempty A] (φ : A × B → Prop) :
    (InstancePred.mk (A × B) φ).existsMap Prod.snd ≤ ⟨A × B, φ⟩ :=
  let ⟨a₀⟩ := hA; existsMap_le_of_surjective _ fun b ↦ ⟨(a₀, b), rfl⟩

/-- Universal transfer along `Prod.snd : A × B → B`. -/
theorem le_forallMap_snd (φ : A × B → Prop) :
    (⟨A × B, φ⟩ : InstancePred.{u}) ≤ (InstancePred.mk (A × B) φ).forallMap Prod.snd :=
  le_forallMap ⟨A × B, φ⟩ Prod.snd

/-- Direct quantifier form `⟨B, fun y ↦ ∃ x : A, φ (x, y)⟩ ≤ ⟨A × B, φ⟩` when `A` is inhabited. -/
theorem exists_fst_le [hA : Nonempty A] (φ : A × B → Prop) :
    (⟨B, fun y ↦ ∃ x : A, φ (x, y)⟩ : InstancePred.{u}) ≤ ⟨A × B, φ⟩ :=
  let ⟨a₀⟩ := hA; fun b ↦ ⟨(a₀, b), fun h ↦ ⟨a₀, h⟩⟩

/-- Direct quantifier form `⟨A × B, φ⟩ ≤ ⟨B, fun y ↦ ∀ x : A, φ (x, y)⟩`. -/
theorem le_forall_fst (φ : A × B → Prop) :
    (⟨A × B, φ⟩ : InstancePred.{u}) ≤ ⟨B, fun y ↦ ∀ x : A, φ (x, y)⟩ :=
  fun xy ↦ ⟨xy.2, fun h ↦ h xy.1⟩

end Transfer

/-! ### Real order trichotomy and the Limited Principle of Omniscience -/

section LPOMotivation

/-- Truncated search witness `min { k ∈ ℕ | k ≤ n ∧ (α k = true ∨ k = n) }` at stage `n`. -/
noncomputable def lpoApproxMin (α : ℕ → Bool) (n : ℕ) : ℕ :=
  sInf { k : ℕ | k ≤ n ∧ (α k = true ∨ k = n) }

theorem lpoApproxMin_def (α : ℕ → Bool) (n : ℕ) :
    lpoApproxMin α n = sInf { k : ℕ | k ≤ n ∧ (α k = true ∨ k = n) } := by rfl

private lemma lpoApproxMin_set_nonempty (α : ℕ → Bool) (n : ℕ) :
    { k : ℕ | k ≤ n ∧ (α k = true ∨ k = n) }.Nonempty := ⟨n, le_rfl, Or.inr rfl⟩

/-- Agreement of `lpoApproxMin` with `sInf { k : ℕ | α k = true ∨ k = n }`. -/
theorem lpoApproxMin_eq_sInf_unbounded (α : ℕ → Bool) (n : ℕ) :
    lpoApproxMin α n = sInf { k : ℕ | α k = true ∨ k = n } :=
  have hne : { k : ℕ | α k = true ∨ k = n }.Nonempty := ⟨n, Or.inr rfl⟩
  le_antisymm (Nat.sInf_le ⟨Nat.sInf_le (Or.inr rfl), Nat.sInf_mem hne⟩)
    (Nat.sInf_le (Nat.sInf_mem (lpoApproxMin_set_nonempty α n)).2)

/-- Stage bound `lpoApproxMin α n ≤ n`. -/
theorem lpoApproxMin_le_self (α : ℕ → Bool) (n : ℕ) : lpoApproxMin α n ≤ n :=
  (Nat.sInf_mem (lpoApproxMin_set_nonempty α n)).1

/-- Defining disjunction for `lpoApproxMin α n`. -/
theorem lpoApproxMin_spec (α : ℕ → Bool) (n : ℕ) :
    α (lpoApproxMin α n) = true ∨ lpoApproxMin α n = n :=
  (Nat.sInf_mem (lpoApproxMin_set_nonempty α n)).2

/-- Upper bound on `lpoApproxMin α n` from `α k = true` at `k ≤ n`. -/
theorem lpoApproxMin_le_of_true {α : ℕ → Bool} {k n : ℕ} (hkn : k ≤ n) (hk : α k = true) :
    lpoApproxMin α n ≤ k := Nat.sInf_le ⟨hkn, Or.inl hk⟩

/-- Lower bound on `lpoApproxMin α n` when `α` vanishes below `m ≤ n`. -/
theorem le_lpoApproxMin_of_forall_false {α : ℕ → Bool} {m n : ℕ} (hmn : m ≤ n)
    (hm : ∀ k < m, α k = false) : m ≤ lpoApproxMin α n := by
  by_contra hlt; push Not at hlt
  rcases lpoApproxMin_spec α n with htrue | heq
  · exact Bool.false_ne_true (hm _ hlt ▸ htrue)
  · omega

/-- For the identically `false` sequence, `lpoApproxMin α n = n`. -/
theorem lpoApproxMin_eq_self_of_forall_false {α : ℕ → Bool} (h : ∀ k, α k = false) (n : ℕ) :
    lpoApproxMin α n = n :=
  le_antisymm (lpoApproxMin_le_self α n) (le_lpoApproxMin_of_forall_false le_rfl fun k _ ↦ h k)

private lemma two_zpow_neg_nat_eq (k : ℕ) : (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ)⁻¹) ^ k := by
  rw [zpow_neg, zpow_natCast, inv_pow]

/-- Existence of the real limit of `n ↦ 2^{-lpoApproxMin α n}` for any `α : ℕ → Bool`. -/
theorem exists_tendsto_two_zpow_lpoApproxMin (α : ℕ → Bool) :
    ∃ L : ℝ, Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(lpoApproxMin α n : ℤ)))
      Filter.atTop (nhds L) := by
  classical
  by_cases h : ∃ k : ℕ, α k = true
  · let k₀ := Nat.find h
    have hk₀ : α k₀ = true := Nat.find_spec h
    have hmin : ∀ m < k₀, α m = false := fun m hm ↦ by
      have hnot : ¬ α m = true := Nat.find_min h hm; cases hα : α m <;> simp_all
    refine ⟨(2 : ℝ) ^ (-(k₀ : ℤ)), tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Filter.eventually_ge_atTop k₀] with n hn
    rw [le_antisymm (lpoApproxMin_le_of_true hn hk₀) (le_lpoApproxMin_of_forall_false hn hmin)]
  · push Not at h
    have hfalse : ∀ k, α k = false := fun k ↦ by specialize h k; cases hα : α k <;> simp_all
    have hseq : (fun n : ℕ ↦ (2 : ℝ) ^ (-(lpoApproxMin α n : ℤ))) = fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n :=
      funext fun n ↦ by rw [lpoApproxMin_eq_self_of_forall_false hfalse n, two_zpow_neg_nat_eq]
    exact ⟨0, hseq ▸ tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)⟩

/-- Real limit `lim_{n → ∞} 2^{-lpoApproxMin α n}` associated to `α : ℕ → Bool`. -/
noncomputable def lpoReal (α : ℕ → Bool) : ℝ := (exists_tendsto_two_zpow_lpoApproxMin α).choose

/-- Convergence of `n ↦ 2^{-lpoApproxMin α n}` in `ℝ` to `lpoReal α`. -/
theorem tendsto_two_zpow_lpoApproxMin (α : ℕ → Bool) :
    Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(lpoApproxMin α n : ℤ)))
      Filter.atTop (nhds (lpoReal α)) := (exists_tendsto_two_zpow_lpoApproxMin α).choose_spec

/-- Uniqueness of `lpoReal α` as the limit of `n ↦ 2^{-lpoApproxMin α n}` in `ℝ`. -/
theorem eq_lpoReal_of_tendsto {α : ℕ → Bool} {x : ℝ}
    (hx : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(lpoApproxMin α n : ℤ))) Filter.atTop (nhds x)) :
    x = lpoReal α := tendsto_nhds_unique hx (tendsto_two_zpow_lpoApproxMin α)

/-- Comparing `lpoReal α` against `0` (`lpoReal α ≤ 0 ∨ 0 < lpoReal α`) decides LPO on `α`. -/
theorem lpo_of_lpoReal_le_zero_or_pos {α : ℕ → Bool} (h : lpoReal α ≤ 0 ∨ 0 < lpoReal α) :
    (∀ n : ℕ, α n = false) ∨ (∃ n : ℕ, α n = true) := by
  have htend := tendsto_two_zpow_lpoApproxMin α
  rcases h with hle | hpos
  · left; intro k; cases hα : α k with
    | false => rfl
    | true =>
      have hbound : ∀ᶠ n : ℕ in Filter.atTop,
          (2 : ℝ) ^ (-(k : ℤ)) ≤ (2 : ℝ) ^ (-(lpoApproxMin α n : ℤ)) := by
        filter_upwards [Filter.eventually_ge_atTop k] with n hn
        have hmin := lpoApproxMin_le_of_true hn hα
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hk_le : (2 : ℝ) ^ (-(k : ℤ)) ≤ lpoReal α := ge_of_tendsto htend hbound
      have hk_pos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := zpow_pos (by norm_num : (0 : ℝ) < 2) _
      linarith
  · right
    have hzero : Filter.Tendsto (fun N : ℕ ↦ ((2 : ℝ)⁻¹) ^ N) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    obtain ⟨N, hN⟩ := (hzero.eventually (gt_mem_nhds hpos)).exists
    by_cases hfin : ∃ k < N, α k = true
    · obtain ⟨k, _, hk⟩ := hfin; exact ⟨k, hk⟩
    · exfalso; push Not at hfin
      have hfalse : ∀ k < N, α k = false :=
        fun k hk ↦ by specialize hfin k hk; cases hα : α k <;> simp_all
      have hbound : ∀ᶠ n : ℕ in Filter.atTop,
          (2 : ℝ) ^ (-(lpoApproxMin α n : ℤ)) ≤ ((2 : ℝ)⁻¹) ^ N := by
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        rw [← two_zpow_neg_nat_eq]
        have hmin := le_lpoApproxMin_of_forall_false hn hfalse
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hle_N : lpoReal α ≤ ((2 : ℝ)⁻¹) ^ N := le_of_tendsto htend hbound
      linarith

/-- Bundled predicate for the Limited Principle of Omniscience on `ℕ → Bool`. -/
@[expose] def lpoPred : InstancePred.{0} :=
  ⟨ℕ → Bool, fun α ↦ (∀ n : ℕ, α n = false) ∨ (∃ n : ℕ, α n = true)⟩

/-- Bundled predicate for order trichotomy `x ≤ y ∨ y < x` on `ℝ × ℝ`. -/
@[expose] def realOrderPred : InstancePred.{0} := ⟨ℝ × ℝ, fun xy ↦ xy.1 ≤ xy.2 ∨ xy.2 < xy.1⟩

/-- The map `α ↦ (lpoReal α, 0)` witnesses `lpoPred ≤ realOrderPred`. -/
theorem witnesses_lpoPred_realOrderPred :
    lpoPred.Witnesses realOrderPred (fun α ↦ (lpoReal α, 0)) :=
  fun _ h ↦ lpo_of_lpoReal_le_zero_or_pos h

/-- Instance reducibility of `lpoPred` to `realOrderPred`. -/
theorem lpoPred_le_realOrderPred : lpoPred ≤ realOrderPred := witnesses_lpoPred_realOrderPred.le

/-- Total order comparison `x ≤ y ∨ y < x` on `ℝ` implies LPO on `ℕ → Bool`. -/
theorem real_trichotomy_imp_lpo (h : ∀ x y : ℝ, x ≤ y ∨ y < x) (α : ℕ → Bool) :
    (∀ n : ℕ, α n = false) ∨ (∃ n : ℕ, α n = true) :=
  forall_imp_of_le lpoPred_le_realOrderPred (fun xy ↦ h xy.1 xy.2) α

end LPOMotivation

end InstancePred

end Papers.arxiv_2106_01734

end
