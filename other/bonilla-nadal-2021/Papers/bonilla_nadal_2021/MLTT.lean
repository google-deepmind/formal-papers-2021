/-
Copyright (c) 2026 Pedro Bonilla Nadal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PaperLib.CategoryTheory.CategoricalLogic.CategoryWithFamilies.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Democratic Extensional Martin-Löf Type Theory via Categories with Families

This module formalizes extensional Martin-Löf type theory (Bonilla Nadal 2021, §5.1;
Seely 1984, §1; Clairambault–Dybjer 2014) as a democratic extensional category with families
(`DemExtCwF`) built directly on `PaperLib.CategoryTheory.CategoryWithFamilies` and Mathlib
`CategoryTheory`.

## Main definitions

* `Papers.bonilla_nadal_2021.DemExtCwF`: democratic extensional CwF with unit (`1`),
  dependent sum (`Σ`), dependent product (`Π`), extensional identity (`I`), and democracy.
* `Papers.bonilla_nadal_2021.DemExtCwF.CtxTel`: finite dependent telescopes and Seely's
  enlargement (`enlargeIso`, `enlargeTy`, `enlargeTmEquiv`, Definition 5.1.4).
* `Papers.bonilla_nadal_2021.DemExtCwF.J`: the Martin-Löf identity eliminator derived from
  equality reflection and uniqueness, together with its computation law `J_refl`.
* `Papers.bonilla_nadal_2021.FiberCat`: fiber category of types and open arrow terms
  `Tm Γ (arr A B)` over an arbitrary context `Γ`, with Mathlib `Category`,
  `CartesianMonoidalCategory`, and `MonoidalClosed` instances.
* `Papers.bonilla_nadal_2021.ClosedObj` (`C(M)`, Definition 5.3.1),
  `Papers.bonilla_nadal_2021.PMObj` (`P(M)(a)`, Definition 5.3.2), and
  `Papers.bonilla_nadal_2021.closedEquivBase : ClosedObj M ≌ C`.
-/

public section

open CategoryTheory
open PaperLib.CategoryTheory

namespace Papers.bonilla_nadal_2021

/-- A democratic extensional category with families (Clairambault–Dybjer 2014; Seely 1984, §1;
Bonilla Nadal 2021, Def. 5.1.1–5.1.3) over a base category `C`. -/
structure DemExtCwF.{w₁, w₂, v, u} (C : Type u) [Category.{v} C] :
    Type (max u v (w₁ + 1) (w₂ + 1)) where
  /-- The underlying category with families over `C`. -/
  cwf : CategoryWithFamilies.{w₁, w₂, v, u} C
  /-- The unit type `1` in context `Γ`. -/
  unitTy (Γ : C) : cwf.Ty Γ
  /-- Stability of the unit type under substitution. -/
  unitTy_subst {Δ Γ : C} (γ : Δ ⟶ Γ) : cwf.substTy (unitTy Γ) γ = unitTy Δ
  /-- The canonical term `* : 1` in context `Γ`. -/
  star (Γ : C) : cwf.Tm Γ (unitTy Γ)
  /-- The `η`-rule for the unit type: every term of `1` equals `*`. -/
  unit_eta {Γ : C} (t : cwf.Tm Γ (unitTy Γ)) : t = star Γ
  /-- Dependent sum type `Σ (x : A), B(x)` in context `Γ`. -/
  sigmaTy {Γ : C} (A : cwf.Ty Γ) (B : cwf.Ty (cwf.extObj Γ A)) : cwf.Ty Γ
  /-- Stability of dependent sum types under substitution. -/
  sigmaTy_subst {Δ Γ : C} (A : cwf.Ty Γ) (B : cwf.Ty (cwf.extObj Γ A)) (γ : Δ ⟶ Γ) :
    cwf.substTy (sigmaTy A B) γ =
      sigmaTy (cwf.substTy A γ) (cwf.substTy B (cwf.liftSub γ A))
  /-- Dependent pairing bijection for `Σ`-types. -/
  sigmaEquiv {Γ : C} (A : cwf.Ty Γ) (B : cwf.Ty (cwf.extObj Γ A)) :
    cwf.Tm Γ (sigmaTy A B) ≃ Σ a : cwf.Tm Γ A, cwf.Tm Γ (cwf.substTy B (cwf.secSub a))
  /-- Naturality of the first `Σ`-projection under substitution. -/
  sigma_fst_subst {Δ Γ : C} {A : cwf.Ty Γ} {B : cwf.Ty (cwf.extObj Γ A)}
      (p : cwf.Tm Γ (sigmaTy A B)) (γ : Δ ⟶ Γ) :
    (sigmaEquiv (cwf.substTy A γ) (cwf.substTy B (cwf.liftSub γ A))
      (cwf.castTm (sigmaTy_subst A B γ) (cwf.substTm p γ))).fst =
      cwf.substTm (sigmaEquiv A B p).fst γ
  /-- Naturality of the second `Σ`-projection under substitution. -/
  sigma_snd_subst {Δ Γ : C} {A : cwf.Ty Γ} {B : cwf.Ty (cwf.extObj Γ A)}
      (p : cwf.Tm Γ (sigmaTy A B)) (γ : Δ ⟶ Γ) :
    cwf.castTm
      ((congrArg (fun a ↦ cwf.substTy (cwf.substTy B (cwf.liftSub γ A)) (cwf.secSub a))
          (sigma_fst_subst p γ)).trans
        (((cwf.substTy_comp B (cwf.secSub (cwf.substTm (sigmaEquiv A B p).fst γ))
            (cwf.liftSub γ A)).symm.trans
          (congrArg (cwf.substTy B) (cwf.secSub_liftSub γ (sigmaEquiv A B p).fst))).trans
          (cwf.substTy_comp B γ (cwf.secSub (sigmaEquiv A B p).fst))))
      (sigmaEquiv (cwf.substTy A γ) (cwf.substTy B (cwf.liftSub γ A))
        (cwf.castTm (sigmaTy_subst A B γ) (cwf.substTm p γ))).snd =
      cwf.substTm (sigmaEquiv A B p).snd γ
  /-- Dependent product type `Π (x : A), B(x)` in context `Γ`. -/
  piTy {Γ : C} (A : cwf.Ty Γ) (B : cwf.Ty (cwf.extObj Γ A)) : cwf.Ty Γ
  /-- Stability of dependent product types under substitution. -/
  piTy_subst {Δ Γ : C} (A : cwf.Ty Γ) (B : cwf.Ty (cwf.extObj Γ A)) (γ : Δ ⟶ Γ) :
    cwf.substTy (piTy A B) γ =
      piTy (cwf.substTy A γ) (cwf.substTy B (cwf.liftSub γ A))
  /-- Abstraction/application bijection for `Π`-types. -/
  piEquiv {Γ : C} (A : cwf.Ty Γ) (B : cwf.Ty (cwf.extObj Γ A)) :
    cwf.Tm Γ (piTy A B) ≃ cwf.Tm (cwf.extObj Γ A) B
  /-- Naturality of `Π`-application under substitution. -/
  pi_app_subst {Δ Γ : C} {A : cwf.Ty Γ} {B : cwf.Ty (cwf.extObj Γ A)}
      (f : cwf.Tm Γ (piTy A B)) (γ : Δ ⟶ Γ) :
    piEquiv (cwf.substTy A γ) (cwf.substTy B (cwf.liftSub γ A))
      (cwf.castTm (piTy_subst A B γ) (cwf.substTm f γ)) =
      cwf.substTm (piEquiv A B f) (cwf.liftSub γ A)
  /-- Extensional identity type `I_A(a, b)` in context `Γ`. -/
  idTy {Γ : C} {A : cwf.Ty Γ} (a b : cwf.Tm Γ A) : cwf.Ty Γ
  /-- Stability of identity types under substitution. -/
  idTy_subst {Δ Γ : C} {A : cwf.Ty Γ} (a b : cwf.Tm Γ A) (γ : Δ ⟶ Γ) :
    cwf.substTy (idTy a b) γ = idTy (cwf.substTm a γ) (cwf.substTm b γ)
  /-- Reflexivity term `r(a) : I_A(a, a)`. -/
  refl {Γ : C} {A : cwf.Ty Γ} (a : cwf.Tm Γ A) : cwf.Tm Γ (idTy a a)
  /-- Equality reflection: an inhabitant of `I_A(a, b)` forces `a = b`. -/
  reflect {Γ : C} {A : cwf.Ty Γ} {a b : cwf.Tm Γ A} (p : cwf.Tm Γ (idTy a b)) : a = b
  /-- Uniqueness of identity proofs: every term of `I_A(a, a)` equals `refl a`. -/
  id_uniq {Γ : C} {A : cwf.Ty Γ} {a : cwf.Tm Γ A} (p : cwf.Tm Γ (idTy a a)) : p = refl a
  /-- Democracy: every context `Γ : C` has a representing closed type in the empty context. -/
  demTy : C → cwf.Ty cwf.emptyCtx
  /-- Democracy isomorphism `Γ ≅ 1.(demTy Γ)` for each context `Γ : C`. -/
  demIso (Γ : C) : Γ ≅ cwf.extObj cwf.emptyCtx (demTy Γ)

universe w₁ w₂ v u

namespace DemExtCwF

variable {C : Type u} [Category.{v} C] (M : DemExtCwF.{w₁, w₂, v, u} C)

/-! ### Generic CwF transport and comprehension helpers -/

/-- Inverse cancellation for `castTm`. -/
lemma castTm_symm {Γ : C} {A B : M.cwf.Ty Γ} (h : A = B) (t : M.cwf.Tm Γ A) :
    M.cwf.castTm h.symm (M.cwf.castTm h t) = t := by rw [M.cwf.castTm_trans, M.cwf.castTm_rfl]

/-- Injectivity of `castTm`. -/
lemma castTm_inj {Γ : C} {A B : M.cwf.Ty Γ} (h : A = B) {t₁ t₂ : M.cwf.Tm Γ A}
    (heq : M.cwf.castTm h t₁ = M.cwf.castTm h t₂) : t₁ = t₂ := by
  simpa [M.cwf.castTm_trans] using congrArg (M.cwf.castTm h.symm) heq

/-- Commutation of `substTm` with `castTm`. -/
@[simp] lemma substTm_castTm {Δ Γ : C} {A B : M.cwf.Ty Γ} (h : A = B) (t : M.cwf.Tm Γ A)
    (γ : Δ ⟶ Γ) : M.cwf.substTm (M.cwf.castTm h t) γ =
      M.cwf.castTm (congrArg (fun X ↦ M.cwf.substTy X γ) h) (M.cwf.substTm t γ) := by
  subst h; simp

/-- Term substitution respects equal context morphisms heterogeneously. -/
lemma substTm_heq_of_eq {Δ Γ : C} {A : M.cwf.Ty Γ} (t : M.cwf.Tm Γ A) {γ₁ γ₂ : Δ ⟶ Γ}
    (hγ : γ₁ = γ₂) : HEq (M.cwf.substTm t γ₁) (M.cwf.substTm t γ₂) := by subst hγ; rfl

/-- Term substitution preserves heterogeneous term equality over equal types. -/
lemma heq_substTm_of_heq {Δ Γ : C} {A₁ A₂ : M.cwf.Ty Γ} (hA : A₁ = A₂)
    {t₁ : M.cwf.Tm Γ A₁} {t₂ : M.cwf.Tm Γ A₂} (ht : HEq t₁ t₂) (γ : Δ ⟶ Γ) :
    HEq (M.cwf.substTm t₁ γ) (M.cwf.substTm t₂ γ) := by subst hA; cases eq_of_heq ht; rfl

/-- Heterogeneous identity law for term substitution. -/
lemma substTm_id_heq {Γ : C} {A : M.cwf.Ty Γ} (t : M.cwf.Tm Γ A) :
    HEq (M.cwf.substTm t (𝟙 Γ)) t :=
  (M.cwf.heq_castTm (M.cwf.substTy_id A) _).trans (heq_of_eq (M.cwf.substTm_id t))

/-- Heterogeneous composition law for term substitution. -/
lemma substTm_comp_heq {Θ Δ Γ : C} {A : M.cwf.Ty Γ} (t : M.cwf.Tm Γ A) (δ : Θ ⟶ Δ) (γ : Δ ⟶ Γ) :
    HEq (M.cwf.substTm t (δ ≫ γ)) (M.cwf.substTm (M.cwf.substTm t γ) δ) :=
  (M.cwf.heq_castTm (M.cwf.substTy_comp A δ γ) _).trans (heq_of_eq (M.cwf.substTm_comp t δ γ))

/-- Heterogeneous form of `var_cons`. -/
lemma var_cons_heq {Δ Γ : C} {A : M.cwf.Ty Γ} (γ : Δ ⟶ Γ) (t : M.cwf.Tm Δ (M.cwf.substTy A γ)) :
    HEq (M.cwf.substTm (M.cwf.var Γ A) (M.cwf.cons γ t)) t :=
  (M.cwf.heq_castTm _ _).trans (heq_of_eq (M.cwf.var_cons γ t))

/-- Heterogeneous form of `secSub_var`. -/
lemma secSub_var_heq {Γ : C} {A : M.cwf.Ty Γ} (a : M.cwf.Tm Γ A) :
    HEq (M.cwf.substTm (M.cwf.var Γ A) (M.cwf.secSub a)) a :=
  (M.cwf.heq_castTm _ _).trans (heq_of_eq (M.cwf.secSub_var a))

/-- Heterogeneous form of `liftSub_var`. -/
lemma liftSub_var_heq {Δ Γ : C} (γ : Δ ⟶ Γ) (A : M.cwf.Ty Γ) :
    HEq (M.cwf.substTm (M.cwf.var Γ A) (M.cwf.liftSub γ A))
      (M.cwf.var Δ (M.cwf.substTy A γ)) :=
  (M.cwf.heq_castTm _ _).trans (heq_of_eq (M.cwf.liftSub_var γ A))

/-- Compatibility of `eqToHom` on extended contexts with weakening projections. -/
lemma eqToHom_extObj_proj {Γ : C} {A B : M.cwf.Ty Γ} (h : A = B) :
    eqToHom (congrArg (M.cwf.extObj Γ) h) ≫ M.cwf.proj Γ B = M.cwf.proj Γ A := by subst h; simp

/-- Compatibility of `eqToHom` on extended contexts with generic variables. -/
lemma eqToHom_extObj_var {Γ : C} {A B : M.cwf.Ty Γ} (h : A = B) :
    HEq (M.cwf.substTm (M.cwf.var Γ B) (eqToHom (congrArg (M.cwf.extObj Γ) h)))
      (M.cwf.var Γ A) := by subst h; simpa using M.substTm_id_heq (M.cwf.var Γ A)

/-- Type substitution along `eqToHom` on extended contexts gives a heterogeneously equal type. -/
lemma substTy_eqToHom_extObj_heq {Γ : C} {A₁ A₂ : M.cwf.Ty Γ} (h : A₁ = A₂)
    (B : M.cwf.Ty (M.cwf.extObj Γ A₂)) :
    HEq (M.cwf.substTy B (eqToHom (congrArg (M.cwf.extObj Γ) h))) B := by subst h; simp

/-- Functoriality of `liftSub` expressed via `eqToHom` on extended contexts. -/
lemma liftSub_comp_eq {Θ Δ Γ : C} (δ : Θ ⟶ Δ) (γ : Δ ⟶ Γ) (A : M.cwf.Ty Γ) :
    M.cwf.liftSub δ (M.cwf.substTy A γ) ≫ M.cwf.liftSub γ A =
      eqToHom (congrArg (M.cwf.extObj Θ) (M.cwf.substTy_comp A δ γ).symm) ≫
        M.cwf.liftSub (δ ≫ γ) A := by
  refine M.cwf.ext_hom ?_ ?_
  · rw [Category.assoc, M.cwf.liftSub_proj, ← Category.assoc, M.cwf.liftSub_proj, Category.assoc,
      Category.assoc, M.cwf.liftSub_proj, ← Category.assoc, ← Category.assoc,
      M.eqToHom_extObj_proj (M.cwf.substTy_comp A δ γ).symm, Category.assoc]
  · have hL := (M.substTm_comp_heq (M.cwf.var Γ A) (M.cwf.liftSub δ _) (M.cwf.liftSub γ A)).trans
      ((M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp])
        (M.liftSub_var_heq γ A) _).trans (M.liftSub_var_heq δ _))
    have hR := (M.substTm_comp_heq (M.cwf.var Γ A)
        (eqToHom (congrArg (M.cwf.extObj Θ) (M.cwf.substTy_comp A δ γ).symm))
        (M.cwf.liftSub (δ ≫ γ) A)).trans
      ((M.heq_substTm_of_heq
        (by rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp A _ (δ ≫ γ)])
        (M.liftSub_var_heq (δ ≫ γ) A) _).trans
        (M.eqToHom_extObj_var (M.cwf.substTy_comp A δ γ).symm))
    exact hL.trans hR.symm

/-- Heterogeneous functoriality of dependent type substitution along `liftSub`. -/
lemma substTy_liftSub_comp_heq {Θ Δ Γ : C} (δ : Θ ⟶ Δ) (γ : Δ ⟶ Γ)
    (A : M.cwf.Ty Γ) (B : M.cwf.Ty (M.cwf.extObj Γ A)) :
    HEq (M.cwf.substTy (M.cwf.substTy B (M.cwf.liftSub γ A))
        (M.cwf.liftSub δ (M.cwf.substTy A γ)))
      (M.cwf.substTy B (M.cwf.liftSub (δ ≫ γ) A)) := by
  rw [← M.cwf.substTy_comp B, M.liftSub_comp_eq, M.cwf.substTy_comp B]
  exact M.substTy_eqToHom_extObj_heq (M.cwf.substTy_comp A δ γ).symm _

/-- Composition of a section with a context lift yields substitution extension `cons γ a`. -/
@[simp] lemma secSub_comp_liftSub {Δ Γ : C} {A : M.cwf.Ty Γ} (γ : Δ ⟶ Γ)
    (a : M.cwf.Tm Δ (M.cwf.substTy A γ)) :
    M.cwf.secSub a ≫ M.cwf.liftSub γ A = M.cwf.cons γ a := by
  refine M.cwf.ext_hom
    (by rw [Category.assoc, M.cwf.liftSub_proj, ← Category.assoc, M.cwf.secSub_proj,
      Category.id_comp, M.cwf.proj_cons]) ?_
  exact ((M.substTm_comp_heq (M.cwf.var Γ A) (M.cwf.secSub a) (M.cwf.liftSub γ A)).trans
    ((M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp])
      (M.liftSub_var_heq γ A) (M.cwf.secSub a)).trans (M.secSub_var_heq a))).trans
    (M.var_cons_heq γ a).symm

/-- Term bijection induced by a context isomorphism `e : Δ ≅ Γ`. -/
@[expose] def tmEquivOfIso {Δ Γ : C} (e : Δ ≅ Γ) (D : M.cwf.Ty Γ) :
    M.cwf.Tm Γ D ≃ M.cwf.Tm Δ (M.cwf.substTy D e.hom) where
  toFun t := M.cwf.substTm t e.hom
  invFun u := M.cwf.castTm (by rw [← M.cwf.substTy_comp, e.inv_hom_id, M.cwf.substTy_id])
    (M.cwf.substTm u e.inv)
  left_inv t := M.cwf.castTm_eq_of_heq _
    ((M.substTm_comp_heq t e.inv e.hom).symm.trans
      ((M.substTm_heq_of_eq t e.inv_hom_id).trans (M.substTm_id_heq t)))
  right_inv u := eq_of_heq
    ((M.heq_substTm_of_heq
      (by rw [← M.cwf.substTy_comp, e.inv_hom_id, M.cwf.substTy_id] : _ = _).symm
      (M.cwf.heq_castTm _ _).symm e.hom).trans
      ((M.substTm_comp_heq u e.hom e.inv).symm.trans
        ((M.substTm_heq_of_eq u e.hom_inv_id).trans (M.substTm_id_heq u))))

/-! ### Unit type derived operations -/

/-- Stability of the canonical unit term `*` under substitution. -/
@[simp] lemma star_subst {Δ Γ : C} (γ : Δ ⟶ Γ) :
    M.cwf.castTm (M.unitTy_subst γ) (M.cwf.substTm (M.star Γ) γ) = M.star Δ := M.unit_eta _

/-- Any two terms of the unit type in the same context are equal. -/
lemma unit_uniq {Γ : C} (t u : M.cwf.Tm Γ (M.unitTy Γ)) : t = u :=
  (M.unit_eta t).trans (M.unit_eta u).symm

/-- Context extension by the unit type is canonically isomorphic to the base context. -/
@[expose] def unitCtxIso (Γ : C) : M.cwf.extObj Γ (M.unitTy Γ) ≅ Γ where
  hom := M.cwf.proj Γ (M.unitTy Γ)
  inv := M.cwf.secSub (M.star Γ)
  hom_inv_id := by
    refine M.cwf.ext_hom (by rw [Category.assoc, M.cwf.secSub_proj, Category.comp_id,
      Category.id_comp]) ?_
    let p := M.cwf.proj Γ (M.unitTy Γ)
    have h1 := M.cwf.heq_castTm (M.unitTy_subst ((p ≫ M.cwf.secSub (M.star Γ)) ≫ p))
      (M.cwf.castTm (M.cwf.substTy_comp _ _ p).symm (M.cwf.substTm (M.cwf.var Γ _) _))
    have h2 := M.cwf.heq_castTm (M.unitTy_subst (𝟙 _ ≫ p))
      (M.cwf.castTm (M.cwf.substTy_comp _ _ p).symm (M.cwf.substTm (M.cwf.var Γ _) (𝟙 _)))
    exact (M.cwf.heq_castTm _ _).trans (h1.trans
      ((heq_of_eq (M.unit_uniq _ _)).trans (h2.symm.trans (M.cwf.heq_castTm _ _).symm)))
  inv_hom_id := M.cwf.secSub_proj (M.star Γ)

/-! ### Dependent sum (`Σ`) derived operations and Seely's enlargement (Def. 5.1.4) -/

/-- Dependent pairing constructor `⟨a, b⟩ : Tm Γ (Σ A B)`. -/
@[expose] def pair {Γ : C} {A : M.cwf.Ty Γ} {B : M.cwf.Ty (M.cwf.extObj Γ A)}
    (a : M.cwf.Tm Γ A) (b : M.cwf.Tm Γ (M.cwf.substTy B (M.cwf.secSub a))) :
    M.cwf.Tm Γ (M.sigmaTy A B) := (M.sigmaEquiv A B).symm ⟨a, b⟩

/-- First projection of a `Σ`-term. -/
@[expose] def fst {Γ : C} {A : M.cwf.Ty Γ} {B : M.cwf.Ty (M.cwf.extObj Γ A)}
    (p : M.cwf.Tm Γ (M.sigmaTy A B)) : M.cwf.Tm Γ A := (M.sigmaEquiv A B p).fst

/-- Second projection of a `Σ`-term. -/
@[expose] def snd {Γ : C} {A : M.cwf.Ty Γ} {B : M.cwf.Ty (M.cwf.extObj Γ A)}
    (p : M.cwf.Tm Γ (M.sigmaTy A B)) : M.cwf.Tm Γ (M.cwf.substTy B (M.cwf.secSub (M.fst p))) :=
  (M.sigmaEquiv A B p).snd

/-- First `β`-rule for `Σ`-types. -/
@[simp] lemma fst_pair {Γ : C} {A : M.cwf.Ty Γ} {B : M.cwf.Ty (M.cwf.extObj Γ A)}
    (a : M.cwf.Tm Γ A) (b : M.cwf.Tm Γ (M.cwf.substTy B (M.cwf.secSub a))) :
    M.fst (M.pair a b) = a := congrArg Sigma.fst ((M.sigmaEquiv A B).apply_symm_apply ⟨a, b⟩)

/-- Second `β`-rule for `Σ`-types (heterogeneous form). -/
lemma snd_pair_heq {Γ : C} {A : M.cwf.Ty Γ} {B : M.cwf.Ty (M.cwf.extObj Γ A)}
    (a : M.cwf.Tm Γ A) (b : M.cwf.Tm Γ (M.cwf.substTy B (M.cwf.secSub a))) :
    HEq (M.snd (M.pair a b)) b := (Sigma.ext_iff.mp ((M.sigmaEquiv A B).apply_symm_apply ⟨a, b⟩)).2

/-- Second `β`-rule for `Σ`-types (typed with `castTm`). -/
@[simp] lemma snd_pair {Γ : C} {A : M.cwf.Ty Γ} {B : M.cwf.Ty (M.cwf.extObj Γ A)}
    (a : M.cwf.Tm Γ A) (b : M.cwf.Tm Γ (M.cwf.substTy B (M.cwf.secSub a))) :
    M.cwf.castTm (congrArg (fun x ↦ M.cwf.substTy B (M.cwf.secSub x)) (M.fst_pair a b))
      (M.snd (M.pair a b)) = b := M.cwf.castTm_eq_of_heq _ (M.snd_pair_heq a b)

/-- `η`-rule for `Σ`-types. -/
@[simp] lemma pair_fst_snd {Γ : C} {A : M.cwf.Ty Γ} {B : M.cwf.Ty (M.cwf.extObj Γ A)}
    (p : M.cwf.Tm Γ (M.sigmaTy A B)) : M.pair (M.fst p) (M.snd p) = p :=
  (M.sigmaEquiv A B).symm_apply_apply p

/-- Extensionality for `Σ`-terms via their projections. -/
lemma sigma_ext {Γ : C} {A : M.cwf.Ty Γ} {B : M.cwf.Ty (M.cwf.extObj Γ A)}
    {p q : M.cwf.Tm Γ (M.sigmaTy A B)} (h1 : M.fst p = M.fst q)
    (h2 : HEq (M.snd p) (M.snd q)) : p = q := (M.sigmaEquiv A B).injective (Sigma.ext h1 h2)

/-- Naturality of `fst` under substitution. -/
@[simp] lemma fst_subst {Δ Γ : C} {A : M.cwf.Ty Γ} {B : M.cwf.Ty (M.cwf.extObj Γ A)}
    (p : M.cwf.Tm Γ (M.sigmaTy A B)) (γ : Δ ⟶ Γ) :
    M.fst (M.cwf.castTm (M.sigmaTy_subst A B γ) (M.cwf.substTm p γ)) =
      M.cwf.substTm (M.fst p) γ := M.sigma_fst_subst p γ

/-- Heterogeneous naturality of `snd` under substitution. -/
lemma snd_subst_heq {Δ Γ : C} {A : M.cwf.Ty Γ} {B : M.cwf.Ty (M.cwf.extObj Γ A)}
    (p : M.cwf.Tm Γ (M.sigmaTy A B)) (γ : Δ ⟶ Γ) :
    HEq (M.snd (M.cwf.castTm (M.sigmaTy_subst A B γ) (M.cwf.substTm p γ)))
      (M.cwf.substTm (M.snd p) γ) :=
  (M.cwf.heq_castTm _ _).trans (heq_of_eq (M.sigma_snd_subst p γ))

/-- `fst` respects heterogeneous equality across equal `Σ`-types. -/
lemma fst_heq_of_heq {Γ : C} {A₁ A₂ : M.cwf.Ty Γ}
    {B₁ : M.cwf.Ty (M.cwf.extObj Γ A₁)} {B₂ : M.cwf.Ty (M.cwf.extObj Γ A₂)}
    (hA : A₁ = A₂) (hB : HEq B₁ B₂)
    {p₁ : M.cwf.Tm Γ (M.sigmaTy A₁ B₁)} {p₂ : M.cwf.Tm Γ (M.sigmaTy A₂ B₂)}
    (hp : HEq p₁ p₂) : HEq (M.fst p₁) (M.fst p₂) := by
  subst hA; cases eq_of_heq hB; cases eq_of_heq hp; rfl

/-- `snd` respects heterogeneous equality across equal `Σ`-types. -/
lemma snd_heq_of_heq {Γ : C} {A₁ A₂ : M.cwf.Ty Γ}
    {B₁ : M.cwf.Ty (M.cwf.extObj Γ A₁)} {B₂ : M.cwf.Ty (M.cwf.extObj Γ A₂)}
    (hA : A₁ = A₂) (hB : HEq B₁ B₂)
    {p₁ : M.cwf.Tm Γ (M.sigmaTy A₁ B₁)} {p₂ : M.cwf.Tm Γ (M.sigmaTy A₂ B₂)}
    (hp : HEq p₁ p₂) : HEq (M.snd p₁) (M.snd p₂) := by
  subst hA; cases eq_of_heq hB; cases eq_of_heq hp; rfl

/-- Naturality of `pair` under substitution. -/
lemma pair_subst {Δ Γ : C} {A : M.cwf.Ty Γ} {B : M.cwf.Ty (M.cwf.extObj Γ A)}
    (a : M.cwf.Tm Γ A) (b : M.cwf.Tm Γ (M.cwf.substTy B (M.cwf.secSub a))) (γ : Δ ⟶ Γ) :
    M.cwf.castTm (M.sigmaTy_subst A B γ) (M.cwf.substTm (M.pair a b) γ) =
      M.pair (M.cwf.substTm a γ)
        (M.cwf.castTm
          (((M.cwf.substTy_comp B γ (M.cwf.secSub a)).symm.trans
            (congrArg (M.cwf.substTy B) (M.cwf.secSub_liftSub γ a).symm)).trans
            (M.cwf.substTy_comp B (M.cwf.secSub (M.cwf.substTm a γ)) (M.cwf.liftSub γ A)))
          (M.cwf.substTm b γ)) := by
  refine M.sigma_ext (by rw [M.fst_subst, M.fst_pair, M.fst_pair]) ?_
  exact (M.snd_subst_heq (M.pair a b) γ).trans
    ((M.heq_substTm_of_heq
      (congrArg (fun x ↦ M.cwf.substTy B (M.cwf.secSub x)) (M.fst_pair a b))
      (M.snd_pair_heq a b) γ).trans
      ((M.cwf.heq_castTm _ _).trans (M.snd_pair_heq _ _).symm))

/-- Representable bijection `(Δ ⟶ Γ.(Σ A B)) ≃ (Δ ⟶ (Γ.A).B)`. -/
@[expose] def sigmaHomEquiv {Γ : C} (A : M.cwf.Ty Γ) (B : M.cwf.Ty (M.cwf.extObj Γ A)) (Δ : C) :
    (Δ ⟶ M.cwf.extObj Γ (M.sigmaTy A B)) ≃ (Δ ⟶ M.cwf.extObj (M.cwf.extObj Γ A) B) where
  toFun σ :=
    let γ := σ ≫ M.cwf.proj Γ (M.sigmaTy A B)
    let q := M.cwf.castTm
      ((M.cwf.substTy_comp (M.sigmaTy A B) σ _).symm.trans (M.sigmaTy_subst A B γ))
      (M.cwf.substTm (M.cwf.var Γ (M.sigmaTy A B)) σ)
    M.cwf.cons (M.cwf.cons γ (M.fst q))
      (M.cwf.castTm
        ((M.cwf.substTy_comp B (M.cwf.secSub (M.fst q)) (M.cwf.liftSub γ A)).symm.trans
          (congrArg (M.cwf.substTy B) (M.secSub_comp_liftSub γ (M.fst q)))) (M.snd q))
  invFun τ :=
    let γ₁ := τ ≫ M.cwf.proj (M.cwf.extObj Γ A) B
    let γ := γ₁ ≫ M.cwf.proj Γ A
    let a : M.cwf.Tm Δ (M.cwf.substTy A γ) :=
      M.cwf.castTm (M.cwf.substTy_comp A γ₁ _).symm (M.cwf.substTm (M.cwf.var Γ A) γ₁)
    let b := M.cwf.castTm
      (((M.cwf.substTy_comp B τ _).symm.trans
        (congrArg (M.cwf.substTy B)
          ((M.secSub_comp_liftSub γ a).trans (M.cwf.cons_proj_var_comp γ₁)).symm)).trans
        (M.cwf.substTy_comp B (M.cwf.secSub a) (M.cwf.liftSub γ A)))
      (M.cwf.substTm (M.cwf.var (M.cwf.extObj Γ A) B) τ)
    M.cwf.cons γ (M.cwf.castTm (M.sigmaTy_subst A B γ).symm (M.pair a b))
  left_inv σ := by
    dsimp only
    let γ := σ ≫ M.cwf.proj Γ (M.sigmaTy A B)
    let q := M.cwf.castTm
      ((M.cwf.substTy_comp (M.sigmaTy A B) σ _).symm.trans (M.sigmaTy_subst A B γ))
      (M.cwf.substTm (M.cwf.var Γ (M.sigmaTy A B)) σ)
    let bcast := M.cwf.castTm
      ((M.cwf.substTy_comp B (M.cwf.secSub (M.fst q)) (M.cwf.liftSub γ A)).symm.trans
        (congrArg (M.cwf.substTy B) (M.secSub_comp_liftSub γ (M.fst q)))) (M.snd q)
    let τ := M.cwf.cons (M.cwf.cons γ (M.fst q)) bcast
    have hγ₁ : τ ≫ M.cwf.proj (M.cwf.extObj Γ A) B = M.cwf.cons γ (M.fst q) :=
      M.cwf.proj_cons _ _
    have hγ : (τ ≫ M.cwf.proj (M.cwf.extObj Γ A) B) ≫ M.cwf.proj Γ A = γ := by
      rw [hγ₁, M.cwf.proj_cons]
    refine M.cwf.ext_hom (by rw [M.cwf.proj_cons, hγ]) ?_
    refine (M.var_cons_heq _ _).trans ((M.cwf.heq_castTm _ _).symm.trans ?_)
    have ha : HEq (M.cwf.castTm (M.cwf.substTy_comp A (τ ≫ M.cwf.proj (M.cwf.extObj Γ A) B) _).symm
        (M.cwf.substTm (M.cwf.var Γ A) (τ ≫ M.cwf.proj (M.cwf.extObj Γ A) B))) (M.fst q) :=
      (M.cwf.heq_castTm _ _).symm.trans
        ((M.substTm_heq_of_eq (M.cwf.var Γ A) hγ₁).trans (M.var_cons_heq γ (M.fst q)))
    have hb : HEq (M.cwf.castTm
        (((M.cwf.substTy_comp B τ _).symm.trans (congrArg (M.cwf.substTy B)
          ((M.secSub_comp_liftSub _ _).trans (M.cwf.cons_proj_var_comp _)).symm)).trans
          (M.cwf.substTy_comp B _ _))
        (M.cwf.substTm (M.cwf.var (M.cwf.extObj Γ A) B) τ)) (M.snd q) :=
      (M.cwf.heq_castTm _ _).symm.trans
        ((M.var_cons_heq (M.cwf.cons γ (M.fst q)) bcast).trans (M.cwf.heq_castTm _ (M.snd q)).symm)
    have hpair : ∀ {γ' : Δ ⟶ Γ} (h : γ' = γ) (a' : M.cwf.Tm Δ (M.cwf.substTy A γ'))
        (b' : M.cwf.Tm Δ (M.cwf.substTy (M.cwf.substTy B (M.cwf.liftSub γ' A)) (M.cwf.secSub a'))),
        HEq a' (M.fst q) → HEq b' (M.snd q) → HEq (M.pair a' b') q := by
      rintro γ' rfl a' b' ha' hb'; cases eq_of_heq ha'; cases eq_of_heq hb'
      exact heq_of_eq (M.pair_fst_snd q)
    exact (hpair hγ _ _ ha hb).trans (M.cwf.heq_castTm _ _).symm
  right_inv τ := by
    dsimp only
    let γ₁ := τ ≫ M.cwf.proj (M.cwf.extObj Γ A) B; let γ := γ₁ ≫ M.cwf.proj Γ A
    let a : M.cwf.Tm Δ (M.cwf.substTy A γ) :=
      M.cwf.castTm (M.cwf.substTy_comp A γ₁ _).symm (M.cwf.substTm (M.cwf.var Γ A) γ₁)
    let b := M.cwf.castTm
      (((M.cwf.substTy_comp B τ _).symm.trans (congrArg (M.cwf.substTy B)
        ((M.secSub_comp_liftSub γ a).trans (M.cwf.cons_proj_var_comp γ₁)).symm)).trans
        (M.cwf.substTy_comp B (M.cwf.secSub a) (M.cwf.liftSub γ A)))
      (M.cwf.substTm (M.cwf.var (M.cwf.extObj Γ A) B) τ)
    let σ := M.cwf.cons γ (M.cwf.castTm (M.sigmaTy_subst A B γ).symm (M.pair a b))
    have hγ : σ ≫ M.cwf.proj Γ (M.sigmaTy A B) = γ := M.cwf.proj_cons _ _
    let q' := M.cwf.castTm
      ((M.cwf.substTy_comp (M.sigmaTy A B) σ _).symm.trans (M.sigmaTy_subst A B (σ ≫ _)))
      (M.cwf.substTm (M.cwf.var Γ (M.sigmaTy A B)) σ)
    have hq : HEq q' (M.pair a b) :=
      (M.cwf.heq_castTm _ _).symm.trans ((M.var_cons_heq γ _).trans (M.cwf.heq_castTm _ _).symm)
    have hB : HEq (M.cwf.substTy B (M.cwf.liftSub (σ ≫ M.cwf.proj Γ (M.sigmaTy A B)) A))
        (M.cwf.substTy B (M.cwf.liftSub γ A)) := by rw [hγ]
    have hfst : HEq (M.fst q') a :=
      (M.fst_heq_of_heq (congrArg (M.cwf.substTy A) hγ) hB hq).trans (heq_of_eq (M.fst_pair a b))
    have hsnd : HEq (M.snd q') b :=
      (M.snd_heq_of_heq (congrArg (M.cwf.substTy A) hγ) hB hq).trans (M.snd_pair_heq a b)
    have hbase : M.cwf.cons (σ ≫ M.cwf.proj Γ (M.sigmaTy A B)) (M.fst q') = γ₁ :=
      M.cwf.ext_hom (by rw [M.cwf.proj_cons, hγ])
        ((M.var_cons_heq _ _).trans (hfst.trans (M.cwf.heq_castTm _ _).symm))
    exact M.cwf.ext_hom (by rw [M.cwf.proj_cons, hbase])
      ((M.var_cons_heq _ _).trans
        ((M.cwf.heq_castTm _ _).symm.trans (hsnd.trans (M.cwf.heq_castTm _ _).symm)))

/-- Left naturality of `sigmaHomEquiv`. -/
lemma sigmaHomEquiv_naturality {Γ Δ' Δ : C} (A : M.cwf.Ty Γ) (B : M.cwf.Ty (M.cwf.extObj Γ A))
    (δ : Δ' ⟶ Δ) (σ : Δ ⟶ M.cwf.extObj Γ (M.sigmaTy A B)) :
    M.sigmaHomEquiv A B Δ' (δ ≫ σ) = δ ≫ M.sigmaHomEquiv A B Δ σ := by
  dsimp [sigmaHomEquiv]
  let γ := σ ≫ M.cwf.proj Γ (M.sigmaTy A B); let γ' := (δ ≫ σ) ≫ M.cwf.proj Γ (M.sigmaTy A B)
  let q := M.cwf.castTm
    ((M.cwf.substTy_comp (M.sigmaTy A B) σ _).symm.trans (M.sigmaTy_subst A B γ))
    (M.cwf.substTm (M.cwf.var Γ (M.sigmaTy A B)) σ)
  let q' := M.cwf.castTm
    ((M.cwf.substTy_comp (M.sigmaTy A B) (δ ≫ σ) _).symm.trans (M.sigmaTy_subst A B γ'))
    (M.cwf.substTm (M.cwf.var Γ (M.sigmaTy A B)) (δ ≫ σ))
  have hγ : γ' = δ ≫ γ := Category.assoc δ σ _
  have hA : M.cwf.substTy A γ' = M.cwf.substTy (M.cwf.substTy A γ) δ := by
    rw [hγ, M.cwf.substTy_comp]
  have hB : HEq (M.cwf.substTy B (M.cwf.liftSub γ' A))
      (M.cwf.substTy (M.cwf.substTy B (M.cwf.liftSub γ A))
        (M.cwf.liftSub δ (M.cwf.substTy A γ))) :=
    (by rw [hγ] : HEq _ (M.cwf.substTy B (M.cwf.liftSub (δ ≫ γ) A))).trans
      (M.substTy_liftSub_comp_heq δ γ A B).symm
  have hq : HEq q' (M.cwf.castTm (M.sigmaTy_subst _ _ δ) (M.cwf.substTm q δ)) :=
    (M.cwf.heq_castTm _ _).symm.trans
      ((M.substTm_comp_heq (M.cwf.var Γ (M.sigmaTy A B)) δ σ).trans
        ((M.heq_substTm_of_heq
          ((M.cwf.substTy_comp (M.sigmaTy A B) σ _).symm.trans (M.sigmaTy_subst A B γ))
          (M.cwf.heq_castTm _ (M.cwf.substTm (M.cwf.var Γ (M.sigmaTy A B)) σ)) δ).trans
          (M.cwf.heq_castTm _ _)))
  have hbase : M.cwf.cons γ' (M.fst q') = δ ≫ M.cwf.cons γ (M.fst q) := by
    refine M.cwf.ext_hom (by rw [M.cwf.proj_cons, Category.assoc, M.cwf.proj_cons, hγ]) ?_
    exact ((M.var_cons_heq γ' (M.fst q')).trans
      ((M.fst_heq_of_heq hA hB hq).trans (heq_of_eq (M.fst_subst q δ)))).trans
      ((M.substTm_comp_heq (M.cwf.var Γ A) δ (M.cwf.cons γ (M.fst q))).trans
        (M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.cwf.proj_cons])
          (M.var_cons_heq γ (M.fst q)) δ)).symm
  refine M.cwf.ext_hom (by rw [M.cwf.proj_cons, hbase, Category.assoc, M.cwf.proj_cons]) ?_
  let b := M.cwf.castTm
    ((M.cwf.substTy_comp B (M.cwf.secSub (M.fst q)) (M.cwf.liftSub γ A)).symm.trans
      (congrArg (M.cwf.substTy B) (M.secSub_comp_liftSub γ (M.fst q)))) (M.snd q)
  let b' := M.cwf.castTm
    ((M.cwf.substTy_comp B (M.cwf.secSub (M.fst q')) (M.cwf.liftSub γ' A)).symm.trans
      (congrArg (M.cwf.substTy B) (M.secSub_comp_liftSub γ' (M.fst q')))) (M.snd q')
  have hL := (M.var_cons_heq (A := B) (M.cwf.cons γ' (M.fst q')) b').trans
    ((M.cwf.heq_castTm _ (M.snd q')).symm.trans
      ((M.snd_heq_of_heq hA hB hq).trans (M.snd_subst_heq q δ)))
  have hR := (M.substTm_comp_heq (M.cwf.var (M.cwf.extObj Γ A) B) δ
    (M.cwf.cons (M.cwf.cons γ (M.fst q)) b)).trans
    (M.heq_substTm_of_heq
      (by rw [← M.cwf.substTy_comp, M.cwf.proj_cons, ← M.secSub_comp_liftSub, M.cwf.substTy_comp])
      ((M.var_cons_heq (A := B) (M.cwf.cons γ (M.fst q)) b).trans
        (M.cwf.heq_castTm _ (M.snd q)).symm) δ)
  exact hL.trans hR.symm

/-- Canonical isomorphism `Γ.(Σ A B) ≅ (Γ.A).B` relating `Σ`-types to nested context extension. -/
@[expose] def sigmaCtxIso {Γ : C} (A : M.cwf.Ty Γ) (B : M.cwf.Ty (M.cwf.extObj Γ A)) :
    M.cwf.extObj Γ (M.sigmaTy A B) ≅ M.cwf.extObj (M.cwf.extObj Γ A) B where
  hom := M.sigmaHomEquiv A B _ (𝟙 _)
  inv := (M.sigmaHomEquiv A B _).symm (𝟙 _)
  hom_inv_id := (M.sigmaHomEquiv A B _).injective (by
    rw [M.sigmaHomEquiv_naturality, Equiv.apply_symm_apply, Category.comp_id])
  inv_hom_id := by
    rw [← M.sigmaHomEquiv_naturality, Category.comp_id, Equiv.apply_symm_apply]

/-- `sigmaCtxIso.hom` commutes with the weakening projections to `Γ`. -/
@[simp] lemma sigmaCtxIso_hom_proj {Γ : C} (A : M.cwf.Ty Γ) (B : M.cwf.Ty (M.cwf.extObj Γ A)) :
    (M.sigmaCtxIso A B).hom ≫ M.cwf.proj (M.cwf.extObj Γ A) B ≫ M.cwf.proj Γ A =
      M.cwf.proj Γ (M.sigmaTy A B) := by
  dsimp [sigmaCtxIso, sigmaHomEquiv]
  rw [← Category.assoc, M.cwf.proj_cons, M.cwf.proj_cons, Category.id_comp]

/-- `sigmaCtxIso.inv` commutes with the weakening projections to `Γ`. -/
@[simp] lemma sigmaCtxIso_inv_proj {Γ : C} (A : M.cwf.Ty Γ) (B : M.cwf.Ty (M.cwf.extObj Γ A)) :
    (M.sigmaCtxIso A B).inv ≫ M.cwf.proj Γ (M.sigmaTy A B) =
      M.cwf.proj (M.cwf.extObj Γ A) B ≫ M.cwf.proj Γ A := by
  dsimp [sigmaCtxIso, sigmaHomEquiv]
  rw [M.cwf.proj_cons, Category.id_comp]

/-- Binary Seely enlargement of a type `D` over `(Γ.A).B` to a type over `Γ.(Σ A B)`
(Seely 1984, §1; Bonilla Nadal 2021, Def. 5.1.4). -/
@[expose] def enlargeTy {Γ : C} (A : M.cwf.Ty Γ) (B : M.cwf.Ty (M.cwf.extObj Γ A))
    (D : M.cwf.Ty (M.cwf.extObj (M.cwf.extObj Γ A) B)) :
    M.cwf.Ty (M.cwf.extObj Γ (M.sigmaTy A B)) :=
  M.cwf.substTy D (M.sigmaCtxIso A B).hom

/-- Equivalence of terms across binary Seely enlargement (Def. 5.1.4). -/
@[expose] def enlargeTmEquiv {Γ : C} (A : M.cwf.Ty Γ) (B : M.cwf.Ty (M.cwf.extObj Γ A))
    (D : M.cwf.Ty (M.cwf.extObj (M.cwf.extObj Γ A) B)) :
    M.cwf.Tm (M.cwf.extObj (M.cwf.extObj Γ A) B) D ≃
      M.cwf.Tm (M.cwf.extObj Γ (M.sigmaTy A B)) (M.enlargeTy A B D) :=
  M.tmEquivOfIso (M.sigmaCtxIso A B) D

/-- Finite dependent telescope of types over a base context `Γ : C`, formalizing multi-variable
contexts for Seely's enlargement (Seely 1984, §1; Bonilla Nadal 2021, Def. 5.1.4). -/
inductive CtxTel (M : DemExtCwF.{w₁, w₂, v, u} C) : C → Type (max u w₁)
  /-- The empty telescope over context `Γ`. -/
  | nil (Γ : C) : CtxTel M Γ
  /-- Extension of a context `Γ` by a type `A` followed by a telescope over `Γ.A`. -/
  | cons {Γ : C} (A : M.cwf.Ty Γ) (rest : CtxTel M (M.cwf.extObj Γ A)) : CtxTel M Γ

/-- The extended context obtained by appending a telescope to `Γ`. -/
@[expose] def CtxTel.extend {M : DemExtCwF.{w₁, w₂, v, u} C} {Γ : C} : CtxTel M Γ → C
  | .nil Γ => Γ
  | .cons _ rest => rest.extend

/-- Collapse a finite dependent telescope into a single iterated `Σ`/`1` type over `Γ`
(Seely 1984, §1; Bonilla Nadal 2021, Def. 5.1.4). -/
@[expose] def CtxTel.toSigma {M : DemExtCwF.{w₁, w₂, v, u} C} {Γ : C} :
    CtxTel M Γ → M.cwf.Ty Γ
  | .nil Γ => M.unitTy Γ
  | .cons A rest => M.sigmaTy A rest.toSigma

/-- Seely's enlargement isomorphism: extending `Γ` by the iterated `Σ`-type of a telescope
is isomorphic to extending `Γ` sequentially by the telescope (Def. 5.1.4). -/
@[expose] def CtxTel.enlargeIso {M : DemExtCwF.{w₁, w₂, v, u} C} {Γ : C} :
    (T : CtxTel M Γ) → M.cwf.extObj Γ T.toSigma ≅ T.extend
  | .nil Γ => M.unitCtxIso Γ
  | .cons A rest => M.sigmaCtxIso A rest.toSigma ≪≫ rest.enlargeIso

/-- Enlargement of a dependent type over a telescope `T` to a unary family over `Γ.T.toSigma`
(Def. 5.1.4). -/
@[expose] def CtxTel.enlargeTy {M : DemExtCwF.{w₁, w₂, v, u} C} {Γ : C}
    (T : CtxTel M Γ) (D : M.cwf.Ty T.extend) : M.cwf.Ty (M.cwf.extObj Γ T.toSigma) :=
  M.cwf.substTy D T.enlargeIso.hom

/-- Bijection of terms across telescopic Seely enlargement (Def. 5.1.4). -/
@[expose] def CtxTel.enlargeTmEquiv {M : DemExtCwF.{w₁, w₂, v, u} C} {Γ : C}
    (T : CtxTel M Γ) (D : M.cwf.Ty T.extend) :
    M.cwf.Tm T.extend D ≃ M.cwf.Tm (M.cwf.extObj Γ T.toSigma) (T.enlargeTy D) :=
  M.tmEquivOfIso T.enlargeIso D

/-! ### Non-dependent product type (`A × B`) -/

/-- Non-dependent binary product type `A × B := Σ (x : A), B[p]` in context `Γ`. -/
abbrev prodTy {Γ : C} (A B : M.cwf.Ty Γ) : M.cwf.Ty Γ :=
  M.sigmaTy A (M.cwf.substTy B (M.cwf.proj Γ A))

/-- Stability of non-dependent product types under substitution. -/
@[simp] lemma prodTy_subst {Δ Γ : C} (A B : M.cwf.Ty Γ) (γ : Δ ⟶ Γ) :
    M.cwf.substTy (M.prodTy A B) γ = M.prodTy (M.cwf.substTy A γ) (M.cwf.substTy B γ) := by
  dsimp [prodTy]
  rw [M.sigmaTy_subst, ← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp]

/-- Non-dependent pair constructor. -/
@[expose] def prodPair {Γ : C} {A B : M.cwf.Ty Γ} (a : M.cwf.Tm Γ A) (b : M.cwf.Tm Γ B) :
    M.cwf.Tm Γ (M.prodTy A B) :=
  M.pair a (M.cwf.castTm
    (by rw [← M.cwf.substTy_comp, M.cwf.secSub_proj, M.cwf.substTy_id]) b)

/-- First projection of a non-dependent product term. -/
@[expose] def prodFst {Γ : C} {A B : M.cwf.Ty Γ} (p : M.cwf.Tm Γ (M.prodTy A B)) :
    M.cwf.Tm Γ A :=
  M.fst p

/-- Second projection of a non-dependent product term. -/
@[expose] def prodSnd {Γ : C} {A B : M.cwf.Ty Γ} (p : M.cwf.Tm Γ (M.prodTy A B)) :
    M.cwf.Tm Γ B :=
  M.cwf.castTm (by rw [← M.cwf.substTy_comp, M.cwf.secSub_proj, M.cwf.substTy_id]) (M.snd p)

/-- Bijection `Tm Γ (A × B) ≃ Tm Γ A × Tm Γ B`. -/
@[expose] def prodEquiv {Γ : C} (A B : M.cwf.Ty Γ) :
    M.cwf.Tm Γ (M.prodTy A B) ≃ M.cwf.Tm Γ A × M.cwf.Tm Γ B where
  toFun p := (M.prodFst p, M.prodSnd p)
  invFun ab := M.prodPair ab.1 ab.2
  left_inv _ := M.sigma_ext (M.fst_pair _ _)
    ((M.snd_pair_heq _ _).trans ((M.cwf.heq_castTm _ _).symm.trans (M.cwf.heq_castTm _ _).symm))
  right_inv ab := Prod.ext (M.fst_pair ab.1 _)
    (M.cwf.castTm_eq_of_heq _ ((M.snd_pair_heq ab.1 _).trans (M.cwf.heq_castTm _ ab.2).symm))

/-- First `β`-rule for non-dependent products. -/
@[simp] lemma prodFst_prodPair {Γ : C} {A B : M.cwf.Ty Γ}
    (a : M.cwf.Tm Γ A) (b : M.cwf.Tm Γ B) : M.prodFst (M.prodPair a b) = a := M.fst_pair a _

/-- Second `β`-rule for non-dependent products. -/
@[simp] lemma prodSnd_prodPair {Γ : C} {A B : M.cwf.Ty Γ}
    (a : M.cwf.Tm Γ A) (b : M.cwf.Tm Γ B) : M.prodSnd (M.prodPair a b) = b :=
  M.cwf.castTm_eq_of_heq _ ((M.snd_pair_heq a _).trans (M.cwf.heq_castTm _ b).symm)

/-- `η`-rule for non-dependent products. -/
@[simp] lemma prodPair_fst_snd {Γ : C} {A B : M.cwf.Ty Γ} (p : M.cwf.Tm Γ (M.prodTy A B)) :
    M.prodPair (M.prodFst p) (M.prodSnd p) = p := (M.prodEquiv A B).left_inv p

/-- `prodFst` respects heterogeneous equality across equal product types. -/
lemma prodFst_heq_of_heq {Γ : C} {A₁ A₂ B₁ B₂ : M.cwf.Ty Γ} (hA : A₁ = A₂) (hB : B₁ = B₂)
    {p₁ : M.cwf.Tm Γ (M.prodTy A₁ B₁)} {p₂ : M.cwf.Tm Γ (M.prodTy A₂ B₂)} (hp : HEq p₁ p₂) :
    HEq (M.prodFst p₁) (M.prodFst p₂) := by subst hA hB; cases eq_of_heq hp; rfl

/-- `prodSnd` respects heterogeneous equality across equal product types. -/
lemma prodSnd_heq_of_heq {Γ : C} {A₁ A₂ B₁ B₂ : M.cwf.Ty Γ} (hA : A₁ = A₂) (hB : B₁ = B₂)
    {p₁ : M.cwf.Tm Γ (M.prodTy A₁ B₁)} {p₂ : M.cwf.Tm Γ (M.prodTy A₂ B₂)} (hp : HEq p₁ p₂) :
    HEq (M.prodSnd p₁) (M.prodSnd p₂) := by subst hA hB; cases eq_of_heq hp; rfl

/-- Naturality of `prodFst` under substitution. -/
@[simp] lemma prodFst_subst {Δ Γ : C} {A B : M.cwf.Ty Γ}
    (p : M.cwf.Tm Γ (M.prodTy A B)) (γ : Δ ⟶ Γ) :
    M.prodFst (M.cwf.castTm (M.prodTy_subst A B γ) (M.cwf.substTm p γ)) =
      M.cwf.substTm (M.prodFst p) γ :=
  eq_of_heq ((M.fst_heq_of_heq rfl
    (heq_of_eq (by rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp] : _ = _).symm)
    ((M.cwf.heq_castTm _ _).symm.trans (M.cwf.heq_castTm _ _))).trans
    (heq_of_eq (M.fst_subst (A := A) (B := M.cwf.substTy B (M.cwf.proj Γ A)) p γ)))

/-- Naturality of `prodSnd` under substitution. -/
@[simp] lemma prodSnd_subst {Δ Γ : C} {A B : M.cwf.Ty Γ}
    (p : M.cwf.Tm Γ (M.prodTy A B)) (γ : Δ ⟶ Γ) :
    M.prodSnd (M.cwf.castTm (M.prodTy_subst A B γ) (M.cwf.substTm p γ)) =
      M.cwf.substTm (M.prodSnd p) γ := by
  refine M.cwf.castTm_eq_of_heq _ ?_
  have h1 := M.snd_heq_of_heq rfl
    (heq_of_eq (by rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp] : _ = _).symm)
    (p₁ := M.cwf.castTm (M.prodTy_subst A B γ) (M.cwf.substTm p γ))
    (p₂ := M.cwf.castTm (M.sigmaTy_subst A (M.cwf.substTy B (M.cwf.proj Γ A)) γ)
      (M.cwf.substTm p γ))
    ((M.cwf.heq_castTm _ _).symm.trans (M.cwf.heq_castTm _ _))
  exact h1.trans ((M.snd_subst_heq p γ).trans
    (M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.cwf.secSub_proj, M.cwf.substTy_id])
      (M.cwf.heq_castTm _ (M.snd p)) γ))

/-! ### Dependent product (`Π`) and function type (`arr`) derived operations -/

/-- Dependent abstraction `λ x. b : Tm Γ (Π A B)`. -/
@[expose] def lam {Γ : C} {A : M.cwf.Ty Γ} {B : M.cwf.Ty (M.cwf.extObj Γ A)}
    (b : M.cwf.Tm (M.cwf.extObj Γ A) B) : M.cwf.Tm Γ (M.piTy A B) := (M.piEquiv A B).symm b

/-- Uncurried application `app f : Tm (Γ.A) B`. -/
@[expose] def app {Γ : C} {A : M.cwf.Ty Γ} {B : M.cwf.Ty (M.cwf.extObj Γ A)}
    (f : M.cwf.Tm Γ (M.piTy A B)) : M.cwf.Tm (M.cwf.extObj Γ A) B := M.piEquiv A B f

/-- Pointwise application `eval f a := (app f)[secSub a] : Tm Γ (B[secSub a])`. -/
@[expose] def eval {Γ : C} {A : M.cwf.Ty Γ} {B : M.cwf.Ty (M.cwf.extObj Γ A)}
    (f : M.cwf.Tm Γ (M.piTy A B)) (a : M.cwf.Tm Γ A) :
    M.cwf.Tm Γ (M.cwf.substTy B (M.cwf.secSub a)) := M.cwf.substTm (M.app f) (M.cwf.secSub a)

/-- `β`-rule for `Π`-types at the open-term level. -/
@[simp] lemma app_lam {Γ : C} {A : M.cwf.Ty Γ} {B : M.cwf.Ty (M.cwf.extObj Γ A)}
    (b : M.cwf.Tm (M.cwf.extObj Γ A) B) : M.app (M.lam b) = b := (M.piEquiv A B).apply_symm_apply b

/-- `η`-rule for `Π`-types. -/
@[simp] lemma lam_app {Γ : C} {A : M.cwf.Ty Γ} {B : M.cwf.Ty (M.cwf.extObj Γ A)}
    (f : M.cwf.Tm Γ (M.piTy A B)) : M.lam (M.app f) = f := (M.piEquiv A B).symm_apply_apply f

/-- Pointwise `β`-rule for `Π`-types: `eval (lam b) a = b[secSub a]`. -/
@[simp] lemma eval_lam {Γ : C} {A : M.cwf.Ty Γ} {B : M.cwf.Ty (M.cwf.extObj Γ A)}
    (b : M.cwf.Tm (M.cwf.extObj Γ A) B) (a : M.cwf.Tm Γ A) :
    M.eval (M.lam b) a = M.cwf.substTm b (M.cwf.secSub a) := by simp [eval]

/-- Naturality of `lam` under substitution. -/
@[simp] lemma lam_subst {Δ Γ : C} {A : M.cwf.Ty Γ} {B : M.cwf.Ty (M.cwf.extObj Γ A)}
    (b : M.cwf.Tm (M.cwf.extObj Γ A) B) (γ : Δ ⟶ Γ) :
    M.cwf.castTm (M.piTy_subst A B γ) (M.cwf.substTm (M.lam b) γ) =
      M.lam (M.cwf.substTm b (M.cwf.liftSub γ A)) := by
  apply (M.piEquiv _ _).injective; change M.app _ = M.app _; rw [M.app_lam]
  exact (M.pi_app_subst (M.lam b) γ).trans (congrArg (fun t ↦ M.cwf.substTm t _) (M.app_lam b))

/-- Naturality of `eval` under substitution (heterogeneous form). -/
lemma eval_subst_heq {Δ Γ : C} {A : M.cwf.Ty Γ} {B : M.cwf.Ty (M.cwf.extObj Γ A)}
    (f : M.cwf.Tm Γ (M.piTy A B)) (a : M.cwf.Tm Γ A) (γ : Δ ⟶ Γ) :
    HEq (M.eval (M.cwf.castTm (M.piTy_subst A B γ) (M.cwf.substTm f γ)) (M.cwf.substTm a γ))
      (M.cwf.substTm (M.eval f a) γ) := by
  dsimp [eval, app]; rw [M.pi_app_subst]
  exact (M.substTm_comp_heq (M.piEquiv A B f) (M.cwf.secSub (M.cwf.substTm a γ))
    (M.cwf.liftSub γ A)).symm.trans
    ((M.substTm_heq_of_eq (M.piEquiv A B f) (M.cwf.secSub_liftSub γ a)).trans
      (M.substTm_comp_heq (M.piEquiv A B f) γ (M.cwf.secSub a)))

/-- Transport of `app` across equal `Π`-types inserts `eqToHom` on the extended context. -/
lemma app_heq_of_heq {Γ : C} {A₁ A₂ : M.cwf.Ty Γ}
    {B₁ : M.cwf.Ty (M.cwf.extObj Γ A₁)} {B₂ : M.cwf.Ty (M.cwf.extObj Γ A₂)}
    (hA : A₁ = A₂) (hB : HEq B₁ B₂)
    {f₁ : M.cwf.Tm Γ (M.piTy A₁ B₁)} {f₂ : M.cwf.Tm Γ (M.piTy A₂ B₂)} (hf : HEq f₁ f₂) :
    HEq (M.app f₁) (M.cwf.substTm (M.app f₂) (eqToHom (congrArg (M.cwf.extObj Γ) hA))) := by
  subst hA; cases eq_of_heq hB; cases eq_of_heq hf
  simpa using (M.substTm_id_heq (M.app f₁)).symm

/-- Non-dependent function type `A → B := Π (x : A), B[p]` in context `Γ`. -/
abbrev arr {Γ : C} (A B : M.cwf.Ty Γ) : M.cwf.Ty Γ :=
  M.piTy A (M.cwf.substTy B (M.cwf.proj Γ A))

/-- Stability of non-dependent function types under substitution. -/
@[simp] lemma arr_subst {Δ Γ : C} (A B : M.cwf.Ty Γ) (γ : Δ ⟶ Γ) :
    M.cwf.substTy (M.arr A B) γ = M.arr (M.cwf.substTy A γ) (M.cwf.substTy B γ) := by
  dsimp [arr]
  rw [M.piTy_subst, ← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp]

/-- `app` on a substituted arrow term agrees heterogeneously with `app f` lifted along `γ`. -/
lemma app_subst_arr_heq {Δ Γ : C} {A B : M.cwf.Ty Γ}
    (f : M.cwf.Tm Γ (M.arr A B)) (γ : Δ ⟶ Γ) :
    HEq (M.app (M.cwf.castTm (M.arr_subst A B γ) (M.cwf.substTm f γ)))
      (M.cwf.substTm (M.app f) (M.cwf.liftSub γ A)) := by
  have hB : M.cwf.substTy (M.cwf.substTy B (M.cwf.proj Γ A)) (M.cwf.liftSub γ A) =
      M.cwf.substTy (M.cwf.substTy B γ) (M.cwf.proj Δ (M.cwf.substTy A γ)) := by
    rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp]
  exact (M.app_heq_of_heq rfl (heq_of_eq hB.symm)
    (f₁ := M.cwf.castTm (M.arr_subst A B γ) (M.cwf.substTm f γ))
    (f₂ := M.cwf.castTm (M.piTy_subst A (M.cwf.substTy B (M.cwf.proj Γ A)) γ) (M.cwf.substTm f γ))
    ((M.cwf.heq_castTm _ _).symm.trans (M.cwf.heq_castTm _ _))).trans
    ((M.substTm_id_heq _).trans (heq_of_eq (M.pi_app_subst f γ)))

/-- Pointwise evaluation of a non-dependent function term `f : Tm Γ (arr A B)` on `a : Tm Γ A`. -/
@[expose] def evalArr {Γ : C} {A B : M.cwf.Ty Γ}
    (f : M.cwf.Tm Γ (M.arr A B)) (a : M.cwf.Tm Γ A) : M.cwf.Tm Γ B :=
  M.cwf.castTm (by rw [← M.cwf.substTy_comp, M.cwf.secSub_proj, M.cwf.substTy_id]) (M.eval f a)

/-- Naturality of `evalArr` under substitution. -/
@[simp] lemma evalArr_subst {Δ Γ : C} {A B : M.cwf.Ty Γ}
    (f : M.cwf.Tm Γ (M.arr A B)) (a : M.cwf.Tm Γ A) (γ : Δ ⟶ Γ) :
    M.evalArr (M.cwf.castTm (M.arr_subst A B γ) (M.cwf.substTm f γ)) (M.cwf.substTm a γ) =
      M.cwf.substTm (M.evalArr f a) γ := by
  refine M.cwf.castTm_eq_of_heq _ ?_
  have h1 := M.heq_substTm_of_heq
    (by rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp] : _ = _).symm
    (M.app_subst_arr_heq f γ) (M.cwf.secSub (M.cwf.substTm a γ))
  have h2 := (M.substTm_comp_heq (M.app f) (M.cwf.secSub (M.cwf.substTm a γ))
    (M.cwf.liftSub γ A)).symm.trans
    ((M.substTm_heq_of_eq (M.app f) (M.cwf.secSub_liftSub γ a)).trans
      (M.substTm_comp_heq (M.app f) γ (M.cwf.secSub a)))
  exact h1.trans (h2.trans (M.heq_substTm_of_heq
    (by rw [← M.cwf.substTy_comp, M.cwf.secSub_proj, M.cwf.substTy_id])
    (M.cwf.heq_castTm _ (M.eval f a)) γ))

/-! ### Extensional identity type (`I`) and derived `J` eliminator -/

/-- Any two proofs of an identity type `I_A(a, b)` are equal. -/
lemma id_subsingleton {Γ : C} {A : M.cwf.Ty Γ} {a b : M.cwf.Tm Γ A}
    (p q : M.cwf.Tm Γ (M.idTy a b)) : p = q := by
  have h := M.reflect p; subst h; exact (M.id_uniq p).trans (M.id_uniq q).symm

/-- Stability of `refl` under substitution. -/
@[simp] lemma refl_subst {Δ Γ : C} {A : M.cwf.Ty Γ} (a : M.cwf.Tm Γ A) (γ : Δ ⟶ Γ) :
    M.cwf.castTm (M.idTy_subst a a γ) (M.cwf.substTm (M.refl a) γ) =
      M.refl (M.cwf.substTm a γ) :=
  M.id_uniq _

/-- Transport of both endpoints of an identity type across a type equality preserves the type. -/
@[simp] lemma idTy_castTm {Γ : C} {A B : M.cwf.Ty Γ} (h : A = B) (a b : M.cwf.Tm Γ A) :
    M.idTy (M.cwf.castTm h a) (M.cwf.castTm h b) = M.idTy a b := by subst h; simp

/-- The Martin-Löf identity motive context `Γ.A.(A[p₁]).I(q₁[p₂], q₂)`. -/
abbrev idCtx (Γ : C) (A : M.cwf.Ty Γ) : C :=
  let Γ₁ := M.cwf.extObj Γ A
  let A₁ := M.cwf.substTy A (M.cwf.proj Γ A)
  let Γ₂ := M.cwf.extObj Γ₁ A₁
  let p₂ := M.cwf.proj Γ₁ A₁
  M.cwf.extObj Γ₂ (M.idTy (M.cwf.substTm (M.cwf.var Γ A) p₂) (M.cwf.var Γ₁ A₁))

/-- Type equality for substituting the identity predicate along the diagonal section. -/
lemma idTy_subst_diag {Γ : C} (A : M.cwf.Ty Γ) :
    let Γ₁ := M.cwf.extObj Γ A; let A₁ := M.cwf.substTy A (M.cwf.proj Γ A)
    let p₂ := M.cwf.proj Γ₁ A₁
    M.cwf.substTy (M.idTy (M.cwf.substTm (M.cwf.var Γ A) p₂) (M.cwf.var Γ₁ A₁))
      (M.cwf.secSub (M.cwf.var Γ A)) = M.idTy (M.cwf.var Γ A) (M.cwf.var Γ A) := by
  intro Γ₁ A₁ p₂
  let δ := M.cwf.secSub (M.cwf.var Γ A)
  have hA : M.cwf.substTy (M.cwf.substTy A₁ p₂) δ = A₁ := by
    rw [← M.cwf.substTy_comp, M.cwf.secSub_proj, M.cwf.substTy_id]
  have h1 : M.cwf.substTm (M.cwf.substTm (M.cwf.var Γ A) p₂) δ =
      M.cwf.castTm hA.symm (M.cwf.var Γ A) :=
    (M.cwf.castTm_eq_of_heq hA.symm ((M.substTm_comp_heq (M.cwf.var Γ A) δ p₂).symm.trans
      ((M.substTm_heq_of_eq (M.cwf.var Γ A) (M.cwf.secSub_proj (M.cwf.var Γ A))).trans
        (M.substTm_id_heq (M.cwf.var Γ A)))).symm).symm
  have h2 : M.cwf.substTm (M.cwf.var Γ₁ A₁) δ = M.cwf.castTm hA.symm (M.cwf.var Γ A) :=
    (M.cwf.castTm_eq_of_heq hA.symm (M.secSub_var_heq (M.cwf.var Γ A)).symm).symm
  rw [M.idTy_subst, h1, h2, M.idTy_castTm]

/-- The diagonal substitution `Γ.A ⟶ idCtx Γ A` sending `x` to `(x, x, refl x)`. -/
@[expose] def idDiag (Γ : C) (A : M.cwf.Ty Γ) : M.cwf.extObj Γ A ⟶ M.idCtx Γ A :=
  M.cwf.cons (M.cwf.secSub (M.cwf.var Γ A))
    (M.cwf.castTm (M.idTy_subst_diag A).symm (M.refl (M.cwf.var Γ A)))

/-- Substitution `Γ ⟶ idCtx Γ A` determined by `a, b : Tm Γ A` and `p : Tm Γ (idTy a b)`. -/
@[expose] def idSub {Γ : C} {A : M.cwf.Ty Γ} (a b : M.cwf.Tm Γ A)
    (p : M.cwf.Tm Γ (M.idTy a b)) : Γ ⟶ M.idCtx Γ A :=
  let Γ₁ := M.cwf.extObj Γ A; let A₁ := M.cwf.substTy A (M.cwf.proj Γ A)
  let p₂ := M.cwf.proj Γ₁ A₁; let γ₁ := M.cwf.secSub a
  have hA₁ : M.cwf.substTy A₁ γ₁ = A := by
    rw [← M.cwf.substTy_comp, M.cwf.secSub_proj, M.cwf.substTy_id]
  let γ₂ := M.cwf.cons γ₁ (M.cwf.castTm hA₁.symm b)
  have hA₂ : M.cwf.substTy (M.cwf.substTy A₁ p₂) γ₂ = A := by
    rw [← M.cwf.substTy_comp, M.cwf.proj_cons, hA₁]
  have h1 : M.cwf.substTm (M.cwf.substTm (M.cwf.var Γ A) p₂) γ₂ = M.cwf.castTm hA₂.symm a :=
    (M.cwf.castTm_eq_of_heq hA₂.symm ((M.substTm_comp_heq (M.cwf.var Γ A) γ₂ p₂).symm.trans
      ((M.substTm_heq_of_eq (M.cwf.var Γ A) (M.cwf.proj_cons γ₁ _)).trans
        (M.secSub_var_heq a))).symm).symm
  have h2 : M.cwf.substTm (M.cwf.var Γ₁ A₁) γ₂ = M.cwf.castTm hA₂.symm b :=
    (M.cwf.castTm_eq_of_heq hA₂.symm
      ((M.var_cons_heq γ₁ _).trans (M.cwf.heq_castTm hA₁.symm b).symm).symm).symm
  M.cwf.cons γ₂ (M.cwf.castTm (by rw [M.idTy_subst, h1, h2, M.idTy_castTm]) p)

/-- In an extensional CwF, every identity substitution `idSub a b p` factors through `idDiag`. -/
lemma idSub_eq_secSub_comp_idDiag {Γ : C} {A : M.cwf.Ty Γ} {a b : M.cwf.Tm Γ A}
    (p : M.cwf.Tm Γ (M.idTy a b)) :
    M.idSub a b p = M.cwf.secSub a ≫ M.idDiag Γ A := by
  have hab := M.reflect p; subst hab; have hp := M.id_uniq p; subst hp
  let Γ₁ := M.cwf.extObj Γ A; let A₁ := M.cwf.substTy A (M.cwf.proj Γ A)
  let p₂ := M.cwf.proj Γ₁ A₁
  let idT := M.idTy (M.cwf.substTm (M.cwf.var Γ A) p₂) (M.cwf.var Γ₁ A₁)
  have hA₁ : M.cwf.substTy A₁ (M.cwf.secSub a) = A := by
    rw [← M.cwf.substTy_comp, M.cwf.secSub_proj, M.cwf.substTy_id]
  have hbase : M.cwf.cons (M.cwf.secSub a) (M.cwf.castTm hA₁.symm a) =
      M.cwf.secSub a ≫ M.cwf.secSub (M.cwf.var Γ A) := by
    refine M.cwf.ext_hom
      (by rw [M.cwf.proj_cons, Category.assoc, M.cwf.secSub_proj, Category.comp_id]) ?_
    exact ((M.var_cons_heq (M.cwf.secSub a) (M.cwf.castTm hA₁.symm a)).trans
      (M.cwf.heq_castTm hA₁.symm a).symm).trans
      ((M.substTm_comp_heq (M.cwf.var Γ₁ A₁) (M.cwf.secSub a)
          (M.cwf.secSub (M.cwf.var Γ A))).trans
        ((M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.cwf.secSub_proj, M.cwf.substTy_id])
          (M.secSub_var_heq (M.cwf.var Γ A)) (M.cwf.secSub a)).trans (M.secSub_var_heq a))).symm
  have hprojL : M.idSub a a (M.refl a) ≫ M.cwf.proj (M.cwf.extObj Γ₁ A₁) idT =
      M.cwf.cons (M.cwf.secSub a) (M.cwf.castTm hA₁.symm a) := M.cwf.proj_cons _ _
  have hprojR : M.idDiag Γ A ≫ M.cwf.proj (M.cwf.extObj Γ₁ A₁) idT =
      M.cwf.secSub (M.cwf.var Γ A) := M.cwf.proj_cons _ _
  have hdiagTy : M.cwf.substTy (M.cwf.substTy idT (M.cwf.proj (M.cwf.extObj Γ₁ A₁) idT))
      (M.idDiag Γ A) = M.idTy (M.cwf.var Γ A) (M.cwf.var Γ A) := by
    rw [← M.cwf.substTy_comp, hprojR]; exact M.idTy_subst_diag A
  refine M.cwf.ext_hom (by rw [hprojL, Category.assoc, hprojR, hbase]) ?_
  have hvarL : HEq (M.cwf.substTm (M.cwf.var (M.cwf.extObj Γ₁ A₁) idT)
      (M.idSub a a (M.refl a))) (M.refl a) :=
    (M.var_cons_heq _ _).trans (M.cwf.heq_castTm _ (M.refl a)).symm
  have hR := (M.substTm_comp_heq (M.cwf.var (M.cwf.extObj Γ₁ A₁) idT)
      (M.cwf.secSub a) (M.idDiag Γ A)).trans
    (M.heq_substTm_of_heq hdiagTy
      ((M.var_cons_heq _ _).trans (M.cwf.heq_castTm _ (M.refl (M.cwf.var Γ A))).symm)
      (M.cwf.secSub a))
  have hv : M.cwf.substTm (M.cwf.var Γ A) (M.cwf.secSub a) = M.cwf.castTm hA₁.symm a :=
    (M.cwf.castTm_eq_of_heq hA₁.symm (M.secSub_var_heq a).symm).symm
  have hty : M.cwf.substTy (M.idTy (M.cwf.var Γ A) (M.cwf.var Γ A)) (M.cwf.secSub a) =
      M.idTy a a := by rw [M.idTy_subst, hv, M.idTy_castTm]
  have hEq : M.cwf.castTm hty (M.cwf.substTm (M.refl (M.cwf.var Γ A)) (M.cwf.secSub a)) =
      M.refl a := M.id_subsingleton _ _
  exact hvarL.trans ((heq_of_eq hEq.symm).trans ((M.cwf.heq_castTm hty _).symm.trans hR.symm))

/-- Type equality connecting a motive at `idSub a b p` with its base case along `secSub a`. -/
lemma substTy_idSub_eq {Γ : C} {A : M.cwf.Ty Γ} (P : M.cwf.Ty (M.idCtx Γ A))
    {a b : M.cwf.Tm Γ A} (p : M.cwf.Tm Γ (M.idTy a b)) :
    M.cwf.substTy P (M.idSub a b p) =
      M.cwf.substTy (M.cwf.substTy P (M.idDiag Γ A)) (M.cwf.secSub a) := by
  rw [M.idSub_eq_secSub_comp_idDiag p, M.cwf.substTy_comp]

/-- The Martin-Löf identity eliminator `J` derived from equality reflection and uniqueness
(Bonilla Nadal 2021, Def. 5.1.2(6)). -/
@[expose] def J {Γ : C} {A : M.cwf.Ty Γ} (P : M.cwf.Ty (M.idCtx Γ A))
    (d : M.cwf.Tm (M.cwf.extObj Γ A) (M.cwf.substTy P (M.idDiag Γ A)))
    {a b : M.cwf.Tm Γ A} (p : M.cwf.Tm Γ (M.idTy a b)) :
    M.cwf.Tm Γ (M.cwf.substTy P (M.idSub a b p)) :=
  M.cwf.castTm (M.substTy_idSub_eq P p).symm (M.cwf.substTm d (M.cwf.secSub a))

/-- Computation rule `J_refl` for the derived Martin-Löf identity eliminator
(Bonilla Nadal 2021, Def. 5.1.3(6)). -/
@[simp] lemma J_refl {Γ : C} {A : M.cwf.Ty Γ} (P : M.cwf.Ty (M.idCtx Γ A))
    (d : M.cwf.Tm (M.cwf.extObj Γ A) (M.cwf.substTy P (M.idDiag Γ A)))
    (a : M.cwf.Tm Γ A) :
    M.cwf.castTm (M.substTy_idSub_eq P (M.refl a)) (M.J P d (M.refl a)) =
      M.cwf.substTm d (M.cwf.secSub a) := by
  dsimp [J]; rw [M.cwf.castTm_trans, M.cwf.castTm_rfl]

/-! ### Arrow terms and morphisms between extended contexts -/

/-- Interpret an open arrow term `f : Tm Γ (arr A B)` as a context morphism `Γ.A ⟶ Γ.B`
over `Γ`. -/
@[expose] def toExtHom {Γ : C} {A B : M.cwf.Ty Γ} (f : M.cwf.Tm Γ (M.arr A B)) :
    M.cwf.extObj Γ A ⟶ M.cwf.extObj Γ B :=
  M.cwf.cons (M.cwf.proj Γ A) (M.app f)

/-- `toExtHom f` commutes with the weakening projections to `Γ`. -/
@[simp] lemma toExtHom_proj {Γ : C} {A B : M.cwf.Ty Γ} (f : M.cwf.Tm Γ (M.arr A B)) :
    M.toExtHom f ≫ M.cwf.proj Γ B = M.cwf.proj Γ A :=
  M.cwf.proj_cons (M.cwf.proj Γ A) (M.app f)

/-- Recover an open arrow term `Tm Γ (arr A B)` from a context morphism `σ : Γ.A ⟶ Γ.B`
commuting with the projections to `Γ`. -/
@[expose] def ofExtHom {Γ : C} {A B : M.cwf.Ty Γ}
    (σ : M.cwf.extObj Γ A ⟶ M.cwf.extObj Γ B)
    (hσ : σ ≫ M.cwf.proj Γ B = M.cwf.proj Γ A) : M.cwf.Tm Γ (M.arr A B) :=
  M.lam (M.cwf.castTm (by rw [← M.cwf.substTy_comp, hσ]) (M.cwf.substTm (M.cwf.var Γ B) σ))

/-- Left inverse law: `ofExtHom (toExtHom f) _ = f`. -/
@[simp] lemma ofExtHom_toExtHom {Γ : C} {A B : M.cwf.Ty Γ} (f : M.cwf.Tm Γ (M.arr A B)) :
    M.ofExtHom (M.toExtHom f) (M.toExtHom_proj f) = f := by
  dsimp [ofExtHom, toExtHom]
  rw [M.cwf.castTm_eq_of_heq _ (M.var_cons_heq (M.cwf.proj Γ A) (M.app f))]
  exact M.lam_app f

/-- Right inverse law: `toExtHom (ofExtHom σ hσ) = σ`. -/
@[simp] lemma toExtHom_ofExtHom {Γ : C} {A B : M.cwf.Ty Γ}
    (σ : M.cwf.extObj Γ A ⟶ M.cwf.extObj Γ B) (hσ : σ ≫ M.cwf.proj Γ B = M.cwf.proj Γ A) :
    M.toExtHom (M.ofExtHom σ hσ) = σ := by
  dsimp [toExtHom, ofExtHom]; rw [M.app_lam]
  exact M.cwf.ext_hom (by rw [M.cwf.proj_cons, hσ])
    ((M.var_cons_heq _ _).trans (M.cwf.heq_castTm _ _).symm)

/-- `toExtHom` is injective on open arrow terms. -/
lemma toExtHom_injective {Γ : C} {A B : M.cwf.Ty Γ} :
    Function.Injective (M.toExtHom (Γ := Γ) (A := A) (B := B)) := fun f g h ↦ by
  rw [← M.ofExtHom_toExtHom f, ← M.ofExtHom_toExtHom g]; congr 1

/-- Identity arrow term `id_A : Tm Γ (arr A A)`. -/
@[expose] def fiberId {Γ : C} (A : M.cwf.Ty Γ) : M.cwf.Tm Γ (M.arr A A) := M.lam (M.cwf.var Γ A)

/-- Composition of arrow terms `f : Tm Γ (arr A B)` and `g : Tm Γ (arr B D)`. -/
@[expose] def fiberComp {Γ : C} {A B D : M.cwf.Ty Γ}
    (f : M.cwf.Tm Γ (M.arr A B)) (g : M.cwf.Tm Γ (M.arr B D)) : M.cwf.Tm Γ (M.arr A D) :=
  M.lam (M.cwf.castTm (by rw [← M.cwf.substTy_comp, M.toExtHom_proj])
    (M.cwf.substTm (M.app g) (M.toExtHom f)))

/-- `toExtHom` sends `fiberId A` to the identity morphism `𝟙 (Γ.A)`. -/
@[simp] lemma toExtHom_fiberId {Γ : C} (A : M.cwf.Ty Γ) :
    M.toExtHom (M.fiberId A) = 𝟙 (M.cwf.extObj Γ A) := by
  dsimp [toExtHom, fiberId]; rw [M.app_lam, M.cwf.cons_proj_var]

/-- `toExtHom` sends `fiberComp f g` to categorical composition `toExtHom f ≫ toExtHom g`. -/
@[simp] lemma toExtHom_fiberComp {Γ : C} {A B D : M.cwf.Ty Γ}
    (f : M.cwf.Tm Γ (M.arr A B)) (g : M.cwf.Tm Γ (M.arr B D)) :
    M.toExtHom (M.fiberComp f g) = M.toExtHom f ≫ M.toExtHom g := by
  refine M.cwf.ext_hom
    (by rw [M.toExtHom_proj, Category.assoc, M.toExtHom_proj, M.toExtHom_proj]) ?_
  have hL : HEq (M.cwf.substTm (M.cwf.var Γ D) (M.toExtHom (M.fiberComp f g)))
      (M.cwf.substTm (M.app g) (M.toExtHom f)) := by
    dsimp [toExtHom, fiberComp]; rw [M.app_lam]
    exact (M.var_cons_heq (M.cwf.proj Γ A) _).trans (M.cwf.heq_castTm _ _).symm
  exact hL.trans ((M.substTm_comp_heq (M.cwf.var Γ D) (M.toExtHom f) (M.toExtHom g)).trans
    (M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.cwf.proj_cons])
      (M.var_cons_heq (M.cwf.proj Γ B) (M.app g)) (M.toExtHom f))).symm

/-- First product projection arrow term `fst : Tm Γ (arr (A × B) A)`. -/
@[expose] def fiberFst {Γ : C} (A B : M.cwf.Ty Γ) : M.cwf.Tm Γ (M.arr (M.prodTy A B) A) :=
  M.lam (M.prodFst (M.cwf.castTm (M.prodTy_subst A B _) (M.cwf.var Γ (M.prodTy A B))))

/-- Second product projection arrow term `snd : Tm Γ (arr (A × B) B)`. -/
@[expose] def fiberSnd {Γ : C} (A B : M.cwf.Ty Γ) : M.cwf.Tm Γ (M.arr (M.prodTy A B) B) :=
  M.lam (M.prodSnd (M.cwf.castTm (M.prodTy_subst A B _) (M.cwf.var Γ (M.prodTy A B))))

/-- Product pairing of arrow terms `⟨f, g⟩ : Tm Γ (arr X (A × B))`. -/
@[expose] def fiberPair {Γ : C} {X A B : M.cwf.Ty Γ}
    (f : M.cwf.Tm Γ (M.arr X A)) (g : M.cwf.Tm Γ (M.arr X B)) :
    M.cwf.Tm Γ (M.arr X (M.prodTy A B)) :=
  M.lam (M.cwf.castTm (M.prodTy_subst A B _).symm (M.prodPair (M.app f) (M.app g)))

/-- Product variable substitution along `toExtHom h` agrees heterogeneously with `app h`. -/
lemma var_prodTy_subst_toExtHom_heq {Γ : C} {X A B : M.cwf.Ty Γ}
    (h : M.cwf.Tm Γ (M.arr X (M.prodTy A B))) :
    HEq (M.cwf.castTm (M.prodTy_subst _ _ (M.toExtHom h))
        (M.cwf.substTm (M.cwf.castTm (M.prodTy_subst A B _) (M.cwf.var Γ (M.prodTy A B)))
          (M.toExtHom h)))
      (M.cwf.castTm (M.prodTy_subst A B (M.cwf.proj Γ X)) (M.app h)) :=
  (M.cwf.heq_castTm _ _).symm.trans
    ((M.heq_substTm_of_heq (M.prodTy_subst A B _).symm
      (M.cwf.heq_castTm _ _).symm (M.toExtHom h)).trans
      ((M.var_cons_heq (M.cwf.proj Γ X) (M.app h)).trans (M.cwf.heq_castTm _ _)))

/-- Composition with `fiberFst A B` applies `prodFst` to the open term `app h`. -/
lemma app_fiberComp_fiberFst {Γ : C} {X A B : M.cwf.Ty Γ}
    (h : M.cwf.Tm Γ (M.arr X (M.prodTy A B))) :
    M.app (M.fiberComp h (M.fiberFst A B)) =
      M.prodFst (M.cwf.castTm (M.prodTy_subst A B (M.cwf.proj Γ X)) (M.app h)) := by
  dsimp [fiberComp, fiberFst]; rw [M.app_lam, M.app_lam]
  refine M.cwf.castTm_eq_of_heq _ ?_
  exact (heq_of_eq (M.prodFst_subst
    (M.cwf.castTm (M.prodTy_subst A B _) (M.cwf.var Γ (M.prodTy A B))) (M.toExtHom h)).symm).trans
    (M.prodFst_heq_of_heq (by rw [← M.cwf.substTy_comp, M.toExtHom_proj])
      (by rw [← M.cwf.substTy_comp, M.toExtHom_proj]) (M.var_prodTy_subst_toExtHom_heq h))

/-- Composition with `fiberSnd A B` applies `prodSnd` to the open term `app h`. -/
lemma app_fiberComp_fiberSnd {Γ : C} {X A B : M.cwf.Ty Γ}
    (h : M.cwf.Tm Γ (M.arr X (M.prodTy A B))) :
    M.app (M.fiberComp h (M.fiberSnd A B)) =
      M.prodSnd (M.cwf.castTm (M.prodTy_subst A B (M.cwf.proj Γ X)) (M.app h)) := by
  dsimp [fiberComp, fiberSnd]; rw [M.app_lam, M.app_lam]
  refine M.cwf.castTm_eq_of_heq _ ?_
  exact (heq_of_eq (M.prodSnd_subst
    (M.cwf.castTm (M.prodTy_subst A B _) (M.cwf.var Γ (M.prodTy A B))) (M.toExtHom h)).symm).trans
    (M.prodSnd_heq_of_heq (by rw [← M.cwf.substTy_comp, M.toExtHom_proj])
      (by rw [← M.cwf.substTy_comp, M.toExtHom_proj]) (M.var_prodTy_subst_toExtHom_heq h))

/-- `fiberPair f g ≫ fiberFst A B = f`. -/
@[simp] lemma fiberComp_fiberPair_fiberFst {Γ : C} {X A B : M.cwf.Ty Γ}
    (f : M.cwf.Tm Γ (M.arr X A)) (g : M.cwf.Tm Γ (M.arr X B)) :
    M.fiberComp (M.fiberPair f g) (M.fiberFst A B) = f := by
  apply (M.piEquiv _ _).injective; change M.app _ = M.app f
  rw [M.app_fiberComp_fiberFst]; dsimp [fiberPair]
  rw [M.app_lam, M.cwf.castTm_trans, M.cwf.castTm_rfl, M.prodFst_prodPair]

/-- `fiberPair f g ≫ fiberSnd A B = g`. -/
@[simp] lemma fiberComp_fiberPair_fiberSnd {Γ : C} {X A B : M.cwf.Ty Γ}
    (f : M.cwf.Tm Γ (M.arr X A)) (g : M.cwf.Tm Γ (M.arr X B)) :
    M.fiberComp (M.fiberPair f g) (M.fiberSnd A B) = g := by
  apply (M.piEquiv _ _).injective; change M.app _ = M.app g
  rw [M.app_fiberComp_fiberSnd]; dsimp [fiberPair]
  rw [M.app_lam, M.cwf.castTm_trans, M.cwf.castTm_rfl, M.prodSnd_prodPair]

/-- Uniqueness of product morphisms into `prodTy A B`. -/
lemma fiberPair_unique {Γ : C} {X A B : M.cwf.Ty Γ}
    (h : M.cwf.Tm Γ (M.arr X (M.prodTy A B))) :
    h = M.fiberPair (M.fiberComp h (M.fiberFst A B)) (M.fiberComp h (M.fiberSnd A B)) := by
  apply (M.piEquiv _ _).injective; change M.app h = M.app _; dsimp [fiberPair]
  rw [M.app_lam, M.app_fiberComp_fiberFst, M.app_fiberComp_fiberSnd, M.prodPair_fst_snd,
    M.castTm_symm]

/-- Symmetry arrow term `swap : Tm Γ (arr (A × X) (X × A))`. -/
@[expose] def prodSwap {Γ : C} (A X : M.cwf.Ty Γ) :
    M.cwf.Tm Γ (M.arr (M.prodTy A X) (M.prodTy X A)) :=
  M.fiberPair (M.fiberSnd A X) (M.fiberFst A X)

/-- `prodSwap` is self-inverse under `fiberComp`. -/
@[simp] lemma fiberComp_prodSwap {Γ : C} (A X : M.cwf.Ty Γ) :
    M.fiberComp (M.prodSwap A X) (M.prodSwap X A) = M.fiberId (M.prodTy A X) := by
  rw [M.fiberPair_unique (M.fiberComp (M.prodSwap A X) (M.prodSwap X A)),
    M.fiberPair_unique (M.fiberId (M.prodTy A X))]
  have hassoc : ∀ {W X₁ Y Z : M.cwf.Ty Γ} (f : M.cwf.Tm Γ (M.arr W X₁))
      (g : M.cwf.Tm Γ (M.arr X₁ Y)) (h : M.cwf.Tm Γ (M.arr Y Z)),
      M.fiberComp (M.fiberComp f g) h = M.fiberComp f (M.fiberComp g h) :=
    fun _ _ _ ↦ M.toExtHom_injective (by simp [Category.assoc])
  have hid : ∀ {X₁ Y : M.cwf.Ty Γ} (f : M.cwf.Tm Γ (M.arr X₁ Y)),
      M.fiberComp (M.fiberId X₁) f = f := fun _ ↦ M.toExtHom_injective (by simp)
  rw [hassoc, hassoc, hid, hid]; dsimp [prodSwap]
  rw [M.fiberComp_fiberPair_fiberFst, M.fiberComp_fiberPair_fiberSnd,
    M.fiberComp_fiberPair_fiberSnd, M.fiberComp_fiberPair_fiberFst]

/-- Swapped context isomorphism `Γ.(A × X) ≅ (Γ.X).(A[p_X])` over `Γ`, used for currying. -/
@[expose] def prodCtxIso {Γ : C} (A X : M.cwf.Ty Γ) :
    M.cwf.extObj Γ (M.prodTy A X) ≅
      M.cwf.extObj (M.cwf.extObj Γ X) (M.cwf.substTy A (M.cwf.proj Γ X)) where
  hom := M.toExtHom (M.prodSwap A X) ≫ (M.sigmaCtxIso X (M.cwf.substTy A (M.cwf.proj Γ X))).hom
  inv := (M.sigmaCtxIso X (M.cwf.substTy A (M.cwf.proj Γ X))).inv ≫ M.toExtHom (M.prodSwap X A)
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← M.toExtHom_fiberComp, M.fiberComp_prodSwap,
      M.toExtHom_fiberId]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (M.toExtHom (M.prodSwap X A)), ← M.toExtHom_fiberComp,
      M.fiberComp_prodSwap, M.toExtHom_fiberId, Category.id_comp, Iso.inv_hom_id]

/-- `prodCtxIso.hom` commutes with projections down to `Γ`. -/
@[simp] lemma prodCtxIso_hom_proj {Γ : C} (A X : M.cwf.Ty Γ) :
    (M.prodCtxIso A X).hom ≫
      M.cwf.proj (M.cwf.extObj Γ X) (M.cwf.substTy A (M.cwf.proj Γ X)) ≫ M.cwf.proj Γ X =
      M.cwf.proj Γ (M.prodTy A X) := by
  dsimp [prodCtxIso]; rw [Category.assoc, M.sigmaCtxIso_hom_proj, M.toExtHom_proj]

/-- `prodCtxIso.inv` commutes with projections down to `Γ`. -/
@[simp] lemma prodCtxIso_inv_proj {Γ : C} (A X : M.cwf.Ty Γ) :
    (M.prodCtxIso A X).inv ≫ M.cwf.proj Γ (M.prodTy A X) =
      M.cwf.proj (M.cwf.extObj Γ X) (M.cwf.substTy A (M.cwf.proj Γ X)) ≫ M.cwf.proj Γ X := by
  dsimp [prodCtxIso]; rw [Category.assoc, M.toExtHom_proj, M.sigmaCtxIso_inv_proj]

/-- Projection of `prodCtxIso.hom` onto `Γ.X` equals `toExtHom (fiberSnd A X)`. -/
lemma prodCtxIso_hom_proj_snd {Γ : C} (A X : M.cwf.Ty Γ) :
    (M.prodCtxIso A X).hom ≫
      M.cwf.proj (M.cwf.extObj Γ X) (M.cwf.substTy A (M.cwf.proj Γ X)) =
      M.toExtHom (M.fiberSnd A X) := by
  have hsig : (M.sigmaCtxIso X (M.cwf.substTy A (M.cwf.proj Γ X))).hom ≫
      M.cwf.proj (M.cwf.extObj Γ X) (M.cwf.substTy A (M.cwf.proj Γ X)) =
      M.toExtHom (M.fiberFst X A) := by
    dsimp [sigmaCtxIso, sigmaHomEquiv, toExtHom, fiberFst]; rw [M.cwf.proj_cons, M.app_lam]
    refine M.cwf.ext_hom
      (by rw [M.cwf.proj_cons, Category.id_comp]; exact (M.cwf.proj_cons _ _).symm) ?_
    have hB : HEq (M.cwf.substTy (M.cwf.substTy A (M.cwf.proj Γ X))
        (M.cwf.liftSub (𝟙 _ ≫ M.cwf.proj Γ (M.prodTy X A)) X))
        (M.cwf.substTy (M.cwf.substTy A (M.cwf.proj Γ (M.prodTy X A)))
          (M.cwf.proj _ (M.cwf.substTy X (M.cwf.proj Γ (M.prodTy X A))))) := by
      rw [Category.id_comp, ← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp]
    exact (M.var_cons_heq _ _).trans ((M.fst_heq_of_heq (by rw [Category.id_comp]) hB
      ((M.cwf.heq_castTm _ _).symm.trans ((M.substTm_id_heq _).trans (M.cwf.heq_castTm _ _)))).trans
      (M.var_cons_heq _ _).symm)
  dsimp [prodCtxIso]; rw [Category.assoc, hsig, ← M.toExtHom_fiberComp]
  dsimp [prodSwap]; rw [M.fiberComp_fiberPair_fiberFst]

/-- Substitution of the generic variable of `(Γ.X).(A[p_X])` along `prodCtxIso.hom`
yields `fiberFst`. -/
lemma prodCtxIso_hom_var_fst {Γ : C} (A X : M.cwf.Ty Γ) :
    HEq (M.cwf.substTm (M.cwf.var (M.cwf.extObj Γ X) (M.cwf.substTy A (M.cwf.proj Γ X)))
      (M.prodCtxIso A X).hom) (M.app (M.fiberFst A X)) := by
  have hsig : HEq (M.cwf.substTm
      (M.cwf.var (M.cwf.extObj Γ X) (M.cwf.substTy A (M.cwf.proj Γ X)))
      (M.sigmaCtxIso X (M.cwf.substTy A (M.cwf.proj Γ X))).hom)
      (M.app (M.fiberSnd X A)) := by
    dsimp [sigmaCtxIso, sigmaHomEquiv, fiberSnd]; rw [M.app_lam]
    have hB : HEq (M.cwf.substTy (M.cwf.substTy A (M.cwf.proj Γ X))
        (M.cwf.liftSub (𝟙 _ ≫ M.cwf.proj Γ (M.prodTy X A)) X))
        (M.cwf.substTy (M.cwf.substTy A (M.cwf.proj Γ (M.prodTy X A)))
          (M.cwf.proj _ (M.cwf.substTy X (M.cwf.proj Γ (M.prodTy X A))))) := by
      rw [Category.id_comp, ← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp]
    exact (M.var_cons_heq _ _).trans ((M.cwf.heq_castTm _ _).symm.trans
      ((M.snd_heq_of_heq (by rw [Category.id_comp]) hB
        ((M.cwf.heq_castTm _ _).symm.trans
          ((M.substTm_id_heq _).trans (M.cwf.heq_castTm _ _)))).trans
        (M.cwf.heq_castTm _ _)))
  dsimp [prodCtxIso]
  have h1 := (M.substTm_comp_heq _ (M.toExtHom (M.prodSwap A X))
      (M.sigmaCtxIso X (M.cwf.substTy A (M.cwf.proj Γ X))).hom).trans
    (M.heq_substTm_of_heq
      (by rw [← M.cwf.substTy_comp, ← M.cwf.substTy_comp, Category.assoc, M.sigmaCtxIso_hom_proj])
      hsig (M.toExtHom (M.prodSwap A X)))
  have h2 : M.app (M.fiberComp (M.prodSwap A X) (M.fiberSnd X A)) = M.app (M.fiberFst A X) := by
    dsimp [prodSwap]; rw [M.fiberComp_fiberPair_fiberSnd]
  dsimp [fiberComp] at h2; rw [M.app_lam] at h2
  exact h1.trans ((M.cwf.heq_castTm _ _).trans (heq_of_eq h2))

/-- Curry bijection `Tm Γ (arr (A × X) B) ≃ Tm Γ (arr X (arr A B))`. -/
@[expose] def arrCurryEquiv {Γ : C} (A X B : M.cwf.Ty Γ) :
    M.cwf.Tm Γ (M.arr (M.prodTy A X) B) ≃ M.cwf.Tm Γ (M.arr X (M.arr A B)) where
  toFun h :=
    M.lam (M.cwf.castTm (M.arr_subst A B (M.cwf.proj Γ X)).symm
      (M.lam (M.cwf.castTm
        (by rw [← M.cwf.substTy_comp, M.prodCtxIso_inv_proj, M.cwf.substTy_comp])
        (M.cwf.substTm (M.app h) (M.prodCtxIso A X).inv))))
  invFun k :=
    M.lam (M.cwf.castTm
      (by rw [← M.cwf.substTy_comp, ← M.cwf.substTy_comp, Category.assoc, M.prodCtxIso_hom_proj])
      (M.cwf.substTm
        (M.app (M.cwf.castTm (M.arr_subst A B (M.cwf.proj Γ X)) (M.app k)))
        (M.prodCtxIso A X).hom))
  left_inv h := by
    apply (M.piEquiv _ _).injective; change M.app _ = M.app h; dsimp only
    rw [M.app_lam, M.app_lam, M.cwf.castTm_trans, M.cwf.castTm_rfl, M.app_lam]
    exact M.cwf.castTm_eq_of_heq _
      ((M.heq_substTm_of_heq
        (by rw [← M.cwf.substTy_comp, M.prodCtxIso_inv_proj, M.cwf.substTy_comp] : _ = _).symm
        (M.cwf.heq_castTm _ _).symm (M.prodCtxIso A X).hom).trans
        ((M.substTm_comp_heq (M.app h) (M.prodCtxIso A X).hom (M.prodCtxIso A X).inv).symm.trans
          ((M.substTm_heq_of_eq (M.app h) (M.prodCtxIso A X).hom_inv_id).trans
            (M.substTm_id_heq (M.app h)))))
  right_inv k := by
    apply (M.piEquiv _ _).injective; change M.app _ = M.app k; dsimp only; rw [M.app_lam]
    refine M.castTm_inj (M.arr_subst A B (M.cwf.proj Γ X)) ?_
    rw [M.cwf.castTm_trans, M.cwf.castTm_rfl]
    apply (M.piEquiv _ _).injective; change M.app _ = M.app _; rw [M.app_lam, M.app_lam]
    exact M.cwf.castTm_eq_of_heq _
      ((M.heq_substTm_of_heq
        (by rw [← M.cwf.substTy_comp, ← M.cwf.substTy_comp, Category.assoc,
          M.prodCtxIso_hom_proj] : _ = _).symm
        (M.cwf.heq_castTm _ _).symm (M.prodCtxIso A X).inv).trans
        ((M.substTm_comp_heq _ (M.prodCtxIso A X).inv (M.prodCtxIso A X).hom).symm.trans
          ((M.substTm_heq_of_eq _ (M.prodCtxIso A X).inv_hom_id).trans (M.substTm_id_heq _))))

/-- Left naturality of `arrCurryEquiv`. -/
lemma arrCurryEquiv_naturality_left {Γ : C} (A X' X B : M.cwf.Ty Γ)
    (f : M.cwf.Tm Γ (M.arr X' X)) (g : M.cwf.Tm Γ (M.arr (M.prodTy A X) B)) :
    M.arrCurryEquiv A X' B
      (M.fiberComp (M.fiberPair (M.fiberFst A X') (M.fiberComp (M.fiberSnd A X') f)) g) =
      M.fiberComp f (M.arrCurryEquiv A X B g) := by
  let pX := M.cwf.proj Γ X; let pX' := M.cwf.proj Γ X'
  let AX := M.cwf.substTy A pX; let AX' := M.cwf.substTy A pX'
  have hA : M.cwf.substTy AX (M.toExtHom f) = AX' := by
    rw [← M.cwf.substTy_comp, M.toExtHom_proj]
  let ι := eqToHom (congrArg (M.cwf.extObj (M.cwf.extObj Γ X')) hA.symm)
  let mf := M.fiberPair (M.fiberFst A X') (M.fiberComp (M.fiberSnd A X') f)
  let L := M.cwf.liftSub (M.toExtHom f) AX
  have hcomm : M.toExtHom mf ≫ (M.prodCtxIso A X).hom = (M.prodCtxIso A X').hom ≫ ι ≫ L := by
    refine M.cwf.ext_hom ?_ ?_
    · rw [Category.assoc, M.prodCtxIso_hom_proj_snd, ← M.toExtHom_fiberComp,
        M.fiberComp_fiberPair_fiberSnd, M.toExtHom_fiberComp, Category.assoc, Category.assoc,
        M.cwf.liftSub_proj, ← Category.assoc, ← Category.assoc,
        Category.assoc (M.prodCtxIso A X').hom ι, M.eqToHom_extObj_proj hA.symm,
        M.prodCtxIso_hom_proj_snd]
    · have hL := (M.substTm_comp_heq (M.cwf.var (M.cwf.extObj Γ X) AX)
          (M.toExtHom mf) (M.prodCtxIso A X).hom).trans
        (M.heq_substTm_of_heq
          (by rw [← M.cwf.substTy_comp, ← M.cwf.substTy_comp, Category.assoc,
            M.prodCtxIso_hom_proj])
          (M.prodCtxIso_hom_var_fst A X) (M.toExtHom mf))
      have hL2 : HEq (M.cwf.substTm (M.app (M.fiberFst A X)) (M.toExtHom mf))
          (M.app (M.fiberFst A X')) := by
        have hc : M.app (M.fiberComp mf (M.fiberFst A X)) = M.app (M.fiberFst A X') := by
          rw [M.fiberComp_fiberPair_fiberFst]
        dsimp [fiberComp] at hc; rw [M.app_lam] at hc
        exact (M.cwf.heq_castTm _ _).trans (heq_of_eq hc)
      have hR := (M.substTm_heq_of_eq (M.cwf.var (M.cwf.extObj Γ X) AX)
          (Category.assoc _ _ _).symm).trans
        ((M.substTm_comp_heq (M.cwf.var (M.cwf.extObj Γ X) AX) ((M.prodCtxIso A X').hom ≫ ι)
            L).trans
          (M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp AX, M.cwf.liftSub_proj,
            M.cwf.substTy_comp]) (M.liftSub_var_heq (M.toExtHom f) AX) _))
      have hR2 := (M.substTm_comp_heq (M.cwf.var (M.cwf.extObj Γ X') _)
          (M.prodCtxIso A X').hom ι).trans
        (M.heq_substTm_of_heq
          (by rw [← M.cwf.substTy_comp, M.eqToHom_extObj_proj hA.symm, hA])
          (M.eqToHom_extObj_var hA.symm) _)
      exact hL.trans (hL2.trans ((M.prodCtxIso_hom_var_fst A X').symm.trans
        (hR2.symm.trans hR.symm)))
  have hB : HEq (M.cwf.substTy (M.cwf.substTy (M.cwf.substTy B pX)
        (M.cwf.proj (M.cwf.extObj Γ X) AX)) L)
      (M.cwf.substTy (M.cwf.substTy B pX') (M.cwf.proj (M.cwf.extObj Γ X') AX')) := by
    have hprojB : M.cwf.substTy (M.cwf.substTy (M.cwf.substTy B pX)
          (M.cwf.proj (M.cwf.extObj Γ X) AX)) L =
        M.cwf.substTy (M.cwf.substTy (M.cwf.substTy B pX')
          (M.cwf.proj (M.cwf.extObj Γ X') AX'))
          (eqToHom (congrArg (M.cwf.extObj (M.cwf.extObj Γ X')) hA)) := by
      rw [← M.cwf.substTy_comp (M.cwf.substTy B pX), ← M.cwf.substTy_comp B,
        M.cwf.liftSub_proj, Category.assoc, M.toExtHom_proj,
        ← M.cwf.substTy_comp (M.cwf.substTy B pX'), ← M.cwf.substTy_comp B,
        M.eqToHom_extObj_proj hA]
    rw [hprojB]; exact M.substTy_eqToHom_extObj_heq hA _
  let k := M.arrCurryEquiv A X B g
  have hRHS_inner : HEq (M.app (M.cwf.castTm (M.arr_subst A B pX')
        (M.cwf.castTm (by rw [← M.cwf.substTy_comp, M.toExtHom_proj])
          (M.cwf.substTm (M.app k) (M.toExtHom f)))))
      (M.cwf.substTm (M.app (M.cwf.castTm (M.arr_subst A B pX) (M.app k))) (ι ≫ L)) := by
    have h1 := M.heq_substTm_of_heq (M.arr_subst A B pX)
      (M.cwf.heq_castTm (M.arr_subst A B pX) (M.app k)) (M.toExtHom f)
    have happ := M.app_heq_of_heq hA.symm hB.symm
      (f₁ := M.cwf.castTm (M.arr_subst A B pX')
        (M.cwf.castTm (by rw [← M.cwf.substTy_comp, M.toExtHom_proj])
          (M.cwf.substTm (M.app k) (M.toExtHom f))))
      (f₂ := M.cwf.castTm (M.piTy_subst _ _ (M.toExtHom f))
        (M.cwf.substTm (M.cwf.castTm (M.arr_subst A B pX) (M.app k)) (M.toExtHom f)))
      ((M.cwf.heq_castTm _ _).symm.trans ((M.cwf.heq_castTm _ _).symm.trans
        (h1.trans (M.cwf.heq_castTm _ _))))
    have hpi := M.pi_app_subst (M.cwf.castTm (M.arr_subst A B pX) (M.app k)) (M.toExtHom f)
    exact happ.trans ((heq_of_eq (congrArg (fun t ↦ M.cwf.substTm t ι) hpi)).trans
      (M.substTm_comp_heq _ ι L).symm)
  have hBι : M.cwf.substTy (M.cwf.substTy (M.cwf.substTy B pX)
        (M.cwf.proj (M.cwf.extObj Γ X) AX)) (ι ≫ L) =
      M.cwf.substTy (M.cwf.substTy B pX') (M.cwf.proj (M.cwf.extObj Γ X') AX') := by
    rw [← M.cwf.substTy_comp (M.cwf.substTy B pX), ← M.cwf.substTy_comp B,
      ← M.cwf.substTy_comp B, Category.assoc ι, M.cwf.liftSub_proj, ← Category.assoc ι,
      M.eqToHom_extObj_proj hA.symm, Category.assoc, M.toExtHom_proj]
  have hback : M.cwf.castTm
      (by rw [← M.cwf.substTy_comp, ← M.cwf.substTy_comp, Category.assoc, M.prodCtxIso_hom_proj])
      (M.cwf.substTm (M.app (M.cwf.castTm (M.arr_subst A B pX) (M.app k)))
        (M.prodCtxIso A X).hom) = M.app g := by
    have hlr := congrArg M.app ((M.arrCurryEquiv A X B).left_inv g)
    change M.app (M.lam _) = M.app g at hlr; rwa [M.app_lam] at hlr
  rw [← Equiv.eq_symm_apply]
  apply (M.piEquiv _ _).injective
  change M.app (M.lam _) = M.app (M.lam _)
  rw [M.app_lam, M.app_lam]
  change _ = M.cwf.castTm _ (M.cwf.substTm (M.app (M.cwf.castTm _ (M.app (M.lam _)))) _)
  rw [M.app_lam]
  refine (M.cwf.castTm_eq_of_heq _ ?_).symm
  have hRHS := (M.heq_substTm_of_heq hBι.symm hRHS_inner (M.prodCtxIso A X').hom).trans
    ((M.substTm_comp_heq _ (M.prodCtxIso A X').hom (ι ≫ L)).symm.trans
      ((M.substTm_heq_of_eq _ hcomm.symm).trans
        (M.substTm_comp_heq _ (M.toExtHom mf) (M.prodCtxIso A X).hom)))
  exact hRHS.trans ((M.heq_substTm_of_heq
    (by rw [← M.cwf.substTy_comp, ← M.cwf.substTy_comp, Category.assoc, M.prodCtxIso_hom_proj])
    ((M.cwf.heq_castTm _ _).trans (heq_of_eq hback)) (M.toExtHom mf)).trans (M.cwf.heq_castTm _ _))

end DemExtCwF

/-! ### Fiber category `FiberCat M Γ` with Cartesian closed structure -/

/-- Object of the fiber category over `Γ : C` that wraps a semantic type `M.cwf.Ty Γ`. -/
@[ext] structure FiberCat {C : Type u} [Category.{v} C]
    (M : DemExtCwF.{w₁, w₂, v, u} C) (Γ : C) : Type w₁ where
  /-- The underlying semantic type in context `Γ`. -/
  ty : M.cwf.Ty Γ

section FiberCategory

variable {C : Type u} [Category.{v} C] (M : DemExtCwF.{w₁, w₂, v, u} C) (Γ : C)

/-- Genuine Mathlib `Category` instance on `FiberCat M Γ`, with morphisms `Tm Γ (arr A B)`. -/
instance instCategoryFiberCat : Category.{w₂, w₁} (FiberCat M Γ) where
  Hom A B := M.cwf.Tm Γ (M.arr A.ty B.ty)
  id A := M.fiberId A.ty
  comp f g := M.fiberComp f g
  id_comp f := M.toExtHom_injective (by simp)
  comp_id f := M.toExtHom_injective (by simp)
  assoc f g h := M.toExtHom_injective (by simp [Category.assoc])

/-- Identity morphisms in `FiberCat M Γ` unfold to `M.fiberId`. -/
@[simp] lemma fiberCat_id_eq (A : FiberCat M Γ) : 𝟙 A = M.fiberId A.ty := rfl

/-- Composition in `FiberCat M Γ` unfolds to `M.fiberComp`. -/
@[simp] lemma fiberCat_comp_eq {A B D : FiberCat M Γ} (f : A ⟶ B) (g : B ⟶ D) :
    f ≫ g = M.fiberComp f g := rfl

/-- Lift an isomorphism between extended contexts over `Γ` to an isomorphism in `FiberCat M Γ`. -/
@[expose] def ofExtIso {A B : FiberCat M Γ}
    (e : M.cwf.extObj Γ A.ty ≅ M.cwf.extObj Γ B.ty)
    (hhom : e.hom ≫ M.cwf.proj Γ B.ty = M.cwf.proj Γ A.ty) : A ≅ B where
  hom := M.ofExtHom e.hom hhom
  inv := M.ofExtHom e.inv (by rw [← hhom, Iso.inv_hom_id_assoc])
  hom_inv_id := M.toExtHom_injective (by simp)
  inv_hom_id := M.toExtHom_injective (by simp)

/-- Terminal limit cone on `⟨M.unitTy Γ⟩` in `FiberCat M Γ`. -/
@[expose] def fiberUnitCone : Limits.LimitCone (Functor.empty.{0} (FiberCat M Γ)) where
  cone := Limits.asEmptyCone (⟨M.unitTy Γ⟩ : FiberCat M Γ)
  isLimit := Limits.IsTerminal.ofUniqueHom
    (fun X ↦ M.lam (M.cwf.castTm (M.unitTy_subst (M.cwf.proj Γ X.ty)).symm
      (M.star (M.cwf.extObj Γ X.ty))))
    (fun X f ↦ by
      apply (M.piEquiv _ _).injective; change M.app f = M.app _; rw [M.app_lam]
      refine M.castTm_inj (M.unitTy_subst (M.cwf.proj Γ X.ty)) ?_
      rw [M.cwf.castTm_trans, M.cwf.castTm_rfl]; exact M.unit_eta _)

/-- Binary product limit cone on `⟨M.prodTy A.ty B.ty⟩` in `FiberCat M Γ`. -/
@[expose] def fiberProdCone (A B : FiberCat M Γ) : Limits.LimitCone (Limits.pair A B) where
  cone := Limits.BinaryFan.mk (P := (⟨M.prodTy A.ty B.ty⟩ : FiberCat M Γ))
    (M.fiberFst A.ty B.ty) (M.fiberSnd A.ty B.ty)
  isLimit := Limits.BinaryFan.IsLimit.mk _ (fun f g ↦ M.fiberPair f g)
    (fun f g ↦ M.fiberComp_fiberPair_fiberFst f g) (fun f g ↦ M.fiberComp_fiberPair_fiberSnd f g)
    (fun _ _ m h1 h2 ↦ by rw [M.fiberPair_unique m]; exact congrArg₂ M.fiberPair h1 h2)

/-- `FiberCat M Γ` is a Cartesian monoidal category with unit `unitTy Γ` and product `prodTy`. -/
instance instCartesianMonoidalFiberCat : CartesianMonoidalCategory (FiberCat M Γ) :=
  CartesianMonoidalCategory.ofChosenFiniteProducts (fiberUnitCone M Γ) (fiberProdCone M Γ)

/-- Tensor products in `FiberCat M Γ` wrap `M.prodTy`. -/
@[simp] lemma fiberCat_tensorObj_ty (A B : FiberCat M Γ) :
    (MonoidalCategory.tensorObj A B).ty = M.prodTy A.ty B.ty := rfl

/-- Curry bijection `(A ⊗ X ⟶ B) ≃ (X ⟶ ⟨arr A.ty B.ty⟩)` in `FiberCat M Γ`. -/
@[expose] def fiberCurryEquiv (A X B : FiberCat M Γ) :
    ((MonoidalCategory.tensorLeft A).obj X ⟶ B) ≃ (X ⟶ (⟨M.arr A.ty B.ty⟩ : FiberCat M Γ)) :=
  M.arrCurryEquiv A.ty X.ty B.ty

/-- Naturality of `fiberCurryEquiv` on the left (in `X`). -/
lemma fiberCurryEquiv_naturality_left (A X' X B : FiberCat M Γ)
    (f : X' ⟶ X) (g : (MonoidalCategory.tensorLeft A).obj X ⟶ B) :
    fiberCurryEquiv M Γ A X' B ((MonoidalCategory.tensorLeft A).map f ≫ g) =
      f ≫ fiberCurryEquiv M Γ A X B g := by
  have hmap : ((MonoidalCategory.tensorLeft A).map f :
      M.cwf.Tm Γ (M.arr (M.prodTy A.ty X'.ty) (M.prodTy A.ty X.ty))) =
      M.fiberPair (M.fiberFst A.ty X'.ty) (M.fiberComp (M.fiberSnd A.ty X'.ty) f) := by
    change CartesianMonoidalCategory.ofChosenFiniteProducts.tensorHom (fiberProdCone M Γ)
      (𝟙 A) f = _
    dsimp [CartesianMonoidalCategory.ofChosenFiniteProducts.tensorHom, fiberProdCone]
    have hid : M.fiberComp (M.fiberFst A.ty X'.ty) (M.fiberId A.ty) = M.fiberFst A.ty X'.ty :=
      M.toExtHom_injective (by simp)
    rw [hid]; rfl
  change M.arrCurryEquiv A.ty X'.ty B.ty (M.fiberComp _ g) = _
  rw [hmap]; exact M.arrCurryEquiv_naturality_left A.ty X'.ty X.ty B.ty f g

/-- Each object `A` in `FiberCat M Γ` is closed with right adjoint `B ↦ ⟨arr A.ty B.ty⟩`. -/
instance instClosedFiberCat (A : FiberCat M Γ) : Closed A where
  rightAdj := Adjunction.rightAdjointOfEquiv (fiberCurryEquiv M Γ A)
    (fiberCurryEquiv_naturality_left M Γ A)
  adj := Adjunction.adjunctionOfEquivRight (fiberCurryEquiv M Γ A)
    (fiberCurryEquiv_naturality_left M Γ A)

/-- `FiberCat M Γ` is monoidal closed (hence Cartesian closed) for every context `Γ : C`. -/
instance instMonoidalClosedFiberCat : MonoidalClosed (FiberCat M Γ) where
  closed A := instClosedFiberCat M Γ A

/-- Reindex functor `FiberCat M Γ ⥤ FiberCat M Δ` induced by a context morphism `γ : Δ ⟶ Γ`. -/
@[expose] def fiberReindex {Δ Γ : C} (γ : Δ ⟶ Γ) : FiberCat M Γ ⥤ FiberCat M Δ where
  obj A := ⟨M.cwf.substTy A.ty γ⟩
  map {A B} f := M.cwf.castTm (M.arr_subst A.ty B.ty γ) (M.cwf.substTm f γ)
  map_id A := by
    apply (M.piEquiv _ _).injective
    change M.app _ = M.app (M.fiberId (M.cwf.substTy A.ty γ))
    dsimp [DemExtCwF.fiberId]; rw [M.app_lam]
    exact eq_of_heq ((M.app_subst_arr_heq (M.fiberId A.ty) γ).trans
      ((by dsimp [DemExtCwF.fiberId]; rw [M.app_lam] :
        HEq (M.cwf.substTm (M.app (M.fiberId A.ty)) (M.cwf.liftSub γ A.ty))
          (M.cwf.substTm (M.cwf.var Γ A.ty) (M.cwf.liftSub γ A.ty))).trans
        (M.liftSub_var_heq γ A.ty)))
  map_comp {A B D} f g := by
    let f₀ : M.cwf.Tm Γ (M.arr A.ty B.ty) := f; let g₀ : M.cwf.Tm Γ (M.arr B.ty D.ty) := g
    let f' : M.cwf.Tm Δ (M.arr (M.cwf.substTy A.ty γ) (M.cwf.substTy B.ty γ)) :=
      M.cwf.castTm (M.arr_subst A.ty B.ty γ) (M.cwf.substTm f₀ γ)
    let g' : M.cwf.Tm Δ (M.arr (M.cwf.substTy B.ty γ) (M.cwf.substTy D.ty γ)) :=
      M.cwf.castTm (M.arr_subst B.ty D.ty γ) (M.cwf.substTm g₀ γ)
    have hsq : M.toExtHom f' ≫ M.cwf.liftSub γ B.ty = M.cwf.liftSub γ A.ty ≫ M.toExtHom f₀ := by
      refine M.cwf.ext_hom
        (by rw [Category.assoc, M.cwf.liftSub_proj, ← Category.assoc, M.toExtHom_proj,
          Category.assoc, M.toExtHom_proj, M.cwf.liftSub_proj]) ?_
      exact ((M.substTm_comp_heq (M.cwf.var Γ B.ty) (M.toExtHom f') (M.cwf.liftSub γ B.ty)).trans
        ((M.heq_substTm_of_heq
          (by rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp])
          (M.liftSub_var_heq γ B.ty) (M.toExtHom f')).trans
          (M.var_cons_heq (M.cwf.proj Δ (M.cwf.substTy A.ty γ)) (M.app f')))).trans
        ((M.app_subst_arr_heq f₀ γ).trans
          ((M.substTm_comp_heq (M.cwf.var Γ B.ty) (M.cwf.liftSub γ A.ty) (M.toExtHom f₀)).trans
            (M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.cwf.proj_cons])
              (M.var_cons_heq (M.cwf.proj Γ A.ty) (M.app f₀)) (M.cwf.liftSub γ A.ty))).symm)
    apply (M.piEquiv _ _).injective
    change M.app (M.cwf.castTm (M.arr_subst A.ty D.ty γ) (M.cwf.substTm (M.fiberComp f₀ g₀) γ)) =
      M.app (M.fiberComp f' g')
    have hL : HEq (M.app (M.cwf.castTm (M.arr_subst A.ty D.ty γ)
        (M.cwf.substTm (M.fiberComp f₀ g₀) γ)))
        (M.cwf.substTm (M.app g₀) (M.cwf.liftSub γ A.ty ≫ M.toExtHom f₀)) := by
      refine (M.app_subst_arr_heq (M.fiberComp f₀ g₀) γ).trans ?_
      dsimp [DemExtCwF.fiberComp]; rw [M.app_lam]
      exact (M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.toExtHom_proj])
        (M.cwf.heq_castTm _ _).symm _).trans
        (M.substTm_comp_heq (M.app g₀) (M.cwf.liftSub γ A.ty) (M.toExtHom f₀)).symm
    have hR : HEq (M.app (M.fiberComp f' g'))
        (M.cwf.substTm (M.app g₀) (M.toExtHom f' ≫ M.cwf.liftSub γ B.ty)) := by
      dsimp [DemExtCwF.fiberComp]; rw [M.app_lam]
      exact (M.cwf.heq_castTm _ _).symm.trans
        ((M.heq_substTm_of_heq
          (by rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp] : _ = _).symm
          (M.app_subst_arr_heq g₀ γ) (M.toExtHom f')).trans
          (M.substTm_comp_heq (M.app g₀) (M.toExtHom f') (M.cwf.liftSub γ B.ty)).symm)
    exact eq_of_heq (hL.trans ((M.substTm_heq_of_eq (M.app g₀) hsq.symm).trans hR.symm))

end FiberCategory

/-! ### Syntactic categories `C(M)` (Def. 5.3.1), `P(M)(a)` (Def. 5.3.2), and `C(M) ≌ C` -/

/-- The syntactic category `C(M)` of closed types and arrow terms of `M`
(Seely 1984, §2; Bonilla Nadal 2021, Def. 5.3.1). -/
abbrev ClosedObj {C : Type u} [Category.{v} C] (M : DemExtCwF.{w₁, w₂, v, u} C) : Type w₁ :=
  FiberCat M M.cwf.emptyCtx

/-- The syntactic fiber category `P(M)(a)` of types in context `1.a`
(Seely 1984, §2; Bonilla Nadal 2021, Def. 5.3.2). -/
abbrev PMObj {C : Type u} [Category.{v} C] (M : DemExtCwF.{w₁, w₂, v, u} C)
    (a : ClosedObj M) : Type w₁ :=
  FiberCat M (M.cwf.extObj M.cwf.emptyCtx a.ty)

/-- Functor `ClosedObj M ⥤ C` that sends a closed type `a` to the extended context `1.a`. -/
@[expose] def closedToBase {C : Type u} [Category.{v} C] (M : DemExtCwF.{w₁, w₂, v, u} C) :
    ClosedObj M ⥤ C where
  obj a := M.cwf.extObj M.cwf.emptyCtx a.ty
  map f := M.toExtHom f
  map_id a := M.toExtHom_fiberId a.ty
  map_comp f g := M.toExtHom_fiberComp f g

/-- Inverse functor `C ⥤ ClosedObj M` induced by democracy (`Γ ↦ ⟨demTy Γ⟩`). -/
@[expose] def baseToClosed {C : Type u} [Category.{v} C] (M : DemExtCwF.{w₁, w₂, v, u} C) :
    C ⥤ ClosedObj M where
  obj Γ := ⟨M.demTy Γ⟩
  map {Γ Δ} γ :=
    M.ofExtHom ((M.demIso Γ).inv ≫ γ ≫ (M.demIso Δ).hom)
      (M.cwf.isTerminalEmptyCtx.hom_ext _ _)
  map_id Γ := M.toExtHom_injective (by simp)
  map_comp {Γ Δ Θ} γ δ := M.toExtHom_injective (by simp [Category.assoc])

/-- Equivalence `C(M) ≌ C` between the syntactic category of closed types and the base context
category, established from comprehension and democracy. -/
@[expose] def closedEquivBase {C : Type u} [Category.{v} C] (M : DemExtCwF.{w₁, w₂, v, u} C) :
    ClosedObj M ≌ C where
  functor := closedToBase M
  inverse := baseToClosed M
  unitIso := NatIso.ofComponents
    (fun a ↦ ofExtIso M M.cwf.emptyCtx (M.demIso (M.cwf.extObj M.cwf.emptyCtx a.ty))
      (M.cwf.isTerminalEmptyCtx.hom_ext _ _))
    (fun {a b} f ↦ M.toExtHom_injective (by
      let f₀ : M.cwf.Tm M.cwf.emptyCtx (M.arr a.ty b.ty) := f
      change M.toExtHom (M.fiberComp f₀ (M.ofExtHom (M.demIso _).hom
          (M.cwf.isTerminalEmptyCtx.hom_ext _ _))) =
        M.toExtHom (M.fiberComp (M.ofExtHom (M.demIso _).hom
          (M.cwf.isTerminalEmptyCtx.hom_ext _ _))
          (M.ofExtHom ((M.demIso _).inv ≫ M.toExtHom f₀ ≫ (M.demIso _).hom)
            (M.cwf.isTerminalEmptyCtx.hom_ext _ _)))
      simp))
  counitIso := NatIso.ofComponents (fun Γ ↦ (M.demIso Γ).symm)
    (fun {Γ Δ} γ ↦ by dsimp [closedToBase, baseToClosed]; simp)
  functor_unitIso_comp a := by
    change M.toExtHom (M.ofExtHom (M.demIso _).hom (M.cwf.isTerminalEmptyCtx.hom_ext _ _)) ≫
      (M.demIso _).inv = 𝟙 _
    rw [M.toExtHom_ofExtHom, Iso.hom_inv_id]

end Papers.bonilla_nadal_2021
