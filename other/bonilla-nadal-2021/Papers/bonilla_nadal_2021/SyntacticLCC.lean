/-
Copyright (c) 2026 Pedro Bonilla Nadal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Papers.bonilla_nadal_2021.LCCC
public import Papers.bonilla_nadal_2021.MLTT

/-!
# Syntactic Locally Cartesian Closed Category `C(M)` and Slice Equivalence

This module proves that the syntactic category `ClosedObj M` (`C(M)`) of a democratic extensional
category with families `M` is locally Cartesian closed (Seely 1984, §2; Bonilla Nadal 2021, §5.3).

## Main definitions and results

* `Papers.bonilla_nadal_2021.pbObj`, `pbFst`, `pbSnd`, `pbLift`, `pbIsLimit`: explicit syntactic
  pullbacks `Σ x:a. Σ y:c. I(f x, g y)` in `ClosedObj M` (Proposition 5.3.2).
* `Papers.bonilla_nadal_2021.instChosenPullbacksClosedObj`, `instHasPullbacksClosedObj`,
  `instHasFiniteLimitsClosedObj`: finite completeness and chosen pullbacks of `ClosedObj M`.
* `Papers.bonilla_nadal_2021.pmIndexed`: strict indexed category `P(M)` with Cartesian closed
  fibers `PMObj M a` and reindex functors `fiberReindex` (Definition 5.3.2, Proposition 5.3.4).
* `Papers.bonilla_nadal_2021.seelyPhi`, `seelyPsi`, `prop535Equiv`: explicit equivalence
  `Over a ≌ PMObj M a` (Lemmas 5.3.1–5.3.2, Proposition 5.3.5).
* `Papers.bonilla_nadal_2021.overMonoidalClosedClosedObj`, `expMorphClosedObj`,
  `isLocallyCartesianClosed_closedObj`, `cmLCCC`: Cartesian closed slices, exponentiable
  morphisms, local Cartesian closure, and bundled `LCCC` for `C(M)` (Theorem 5.3.3).
-/

public section

open CategoryTheory CategoryTheory.Limits
open PaperLib.CategoryTheory

universe w₁ w₂ v u

namespace Papers.bonilla_nadal_2021

section Helpers

variable {C : Type u} [Category.{v} C] (M : DemExtCwF.{w₁, w₂, v, u} C)

/-- Variable substitution along `toExtHom f` yields `app f` heterogeneously. -/
lemma var_toExtHom_heq {Γ : C} {A B : M.cwf.Ty Γ} (f : M.cwf.Tm Γ (M.arr A B)) :
    HEq (M.cwf.substTm (M.cwf.var Γ B) (M.toExtHom f)) (M.app f) :=
  M.var_cons_heq (M.cwf.proj Γ A) (M.app f)

/-- Two context morphisms into `1.B` are equal if `var 1 B` substitutes to heterogeneously equal
terms along them. -/
lemma ext_hom_emptyCtx {Δ : C} {B : M.cwf.Ty M.cwf.emptyCtx}
    {σ₁ σ₂ : Δ ⟶ M.cwf.extObj M.cwf.emptyCtx B}
    (hv : HEq (M.cwf.substTm (M.cwf.var M.cwf.emptyCtx B) σ₁)
      (M.cwf.substTm (M.cwf.var M.cwf.emptyCtx B) σ₂)) : σ₁ = σ₂ :=
  M.cwf.ext_hom (M.cwf.isTerminalEmptyCtx.hom_ext _ _) hv

/-- Commutation with `eqToHom` in `FiberCat M Γ` matches heterogeneous equality of morphisms. -/
lemma fiberCat_eqToHom_comm {Γ : C} {A₁ A₂ B₁ B₂ : FiberCat M Γ}
    (hA : A₁.ty = A₂.ty) (hB : B₁.ty = B₂.ty) (u : A₁ ⟶ B₁) (v : A₂ ⟶ B₂) :
    u ≫ eqToHom (FiberCat.ext hB) = eqToHom (FiberCat.ext hA) ≫ v ↔ HEq u v := by
  cases A₁; cases A₂; cases B₁; cases B₂; dsimp only at hA hB; subst hA hB
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, heq_eq_eq]

end Helpers

/-! ### Propositions 5.3.1 & 5.3.3: `ClosedObj M` is Cartesian closed -/

section Prop531And533

variable {C : Type u} [Category.{v} C] (M : DemExtCwF.{w₁, w₂, v, u} C)

/-- `ClosedObj M` has a terminal object `⟨M.unitTy M.cwf.emptyCtx⟩` (Proposition 5.3.1). -/
instance instHasTerminalClosedObj : HasTerminal (ClosedObj M) :=
  haveI : HasLimit (Functor.empty.{0} (ClosedObj M)) := ⟨⟨fiberUnitCone M M.cwf.emptyCtx⟩⟩
  ⟨fun F ↦ hasLimit_of_iso (Functor.uniqueFromEmpty F).symm⟩

/-- Proposition 5.3.1: `ClosedObj M` is a Cartesian monoidal category. -/
@[expose, instance_reducible] def prop531CartesianMonoidal :
    CartesianMonoidalCategory (ClosedObj M) :=
  inferInstance

/-- Proposition 5.3.3: `ClosedObj M` is Cartesian closed (`MonoidalClosed`). -/
@[expose, instance_reducible] def prop533MonoidalClosed : MonoidalClosed (ClosedObj M) :=
  inferInstance

end Prop531And533

/-! ### Proposition 5.3.2: Explicit syntactic pullbacks `Σ x:a. Σ y:c. I(f x, g y)` -/

section SyntacticPullbacks

variable {C : Type u} [Category.{v} C] (M : DemExtCwF.{w₁, w₂, v, u} C)

/-- Weakened left leg `f(x)` in context `(1.a).(c[p_a])` for a cospan `a → b ← c`. -/
@[expose] def pbLhs {a b : ClosedObj M} (f : a ⟶ b) (c : ClosedObj M) :
    M.cwf.Tm
      (M.cwf.extObj (M.cwf.extObj M.cwf.emptyCtx a.ty)
        (M.cwf.substTy c.ty (M.cwf.proj M.cwf.emptyCtx a.ty)))
      (M.cwf.substTy (M.cwf.substTy b.ty (M.cwf.proj M.cwf.emptyCtx a.ty))
        (M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx a.ty)
          (M.cwf.substTy c.ty (M.cwf.proj M.cwf.emptyCtx a.ty)))) :=
  M.cwf.substTm (M.app f)
    (M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx a.ty)
      (M.cwf.substTy c.ty (M.cwf.proj M.cwf.emptyCtx a.ty)))

/-- Weakened right leg `g(y)` in context `(1.a).(c[p_a])` for a cospan `a → b ← c`. -/
@[expose] def pbRhs {c b : ClosedObj M} (g : c ⟶ b) (a : ClosedObj M) :
    M.cwf.Tm
      (M.cwf.extObj (M.cwf.extObj M.cwf.emptyCtx a.ty)
        (M.cwf.substTy c.ty (M.cwf.proj M.cwf.emptyCtx a.ty)))
      (M.cwf.substTy (M.cwf.substTy b.ty (M.cwf.proj M.cwf.emptyCtx a.ty))
        (M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx a.ty)
          (M.cwf.substTy c.ty (M.cwf.proj M.cwf.emptyCtx a.ty)))) :=
  M.cwf.castTm
    (by rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp])
    (M.cwf.substTm (M.app g) (M.cwf.liftSub (M.cwf.proj M.cwf.emptyCtx a.ty) c.ty))

/-- Identity predicate `I_b(f(x), g(y))` in context `(1.a).(c[p_a])` (Proposition 5.3.2). -/
abbrev pbEqTy {a c b : ClosedObj M} (f : a ⟶ b) (g : c ⟶ b) :
    M.cwf.Ty
      (M.cwf.extObj (M.cwf.extObj M.cwf.emptyCtx a.ty)
        (M.cwf.substTy c.ty (M.cwf.proj M.cwf.emptyCtx a.ty))) :=
  M.idTy (pbLhs M f c) (pbRhs M g a)

/-- Inner dependent sum `Σ (y : c[p_a]), I_b(f(x), g(y))` in context `1.a`. -/
abbrev pbInnerTy {a c b : ClosedObj M} (f : a ⟶ b) (g : c ⟶ b) :
    M.cwf.Ty (M.cwf.extObj M.cwf.emptyCtx a.ty) :=
  M.sigmaTy (M.cwf.substTy c.ty (M.cwf.proj M.cwf.emptyCtx a.ty)) (pbEqTy M f g)

/-- Closed syntactic pullback type `Σ (x : a), Σ (y : c[p_a]), I_b(f(x), g(y))`
(Proposition 5.3.2). -/
abbrev pbTy {a c b : ClosedObj M} (f : a ⟶ b) (g : c ⟶ b) : M.cwf.Ty M.cwf.emptyCtx :=
  M.sigmaTy a.ty (pbInnerTy M f g)

/-- Syntactic pullback object `⟨Σ x:a. Σ y:c. I_b(f x, g y)⟩` in `ClosedObj M`
(Proposition 5.3.2). -/
abbrev pbObj {a c b : ClosedObj M} (f : a ⟶ b) (g : c ⟶ b) : ClosedObj M :=
  ⟨pbTy M f g⟩

/-- Context isomorphism `1.(pbTy f g) ≅ ((1.a).(c[p_a])).(I_b(f x, g y))`. -/
@[expose] def pbCtxIso {a c b : ClosedObj M} (f : a ⟶ b) (g : c ⟶ b) :
    M.cwf.extObj M.cwf.emptyCtx (pbTy M f g) ≅
      M.cwf.extObj
        (M.cwf.extObj (M.cwf.extObj M.cwf.emptyCtx a.ty)
          (M.cwf.substTy c.ty (M.cwf.proj M.cwf.emptyCtx a.ty)))
        (pbEqTy M f g) :=
  M.sigmaCtxIso a.ty (pbInnerTy M f g) ≪≫
    M.sigmaCtxIso (M.cwf.substTy c.ty (M.cwf.proj M.cwf.emptyCtx a.ty)) (pbEqTy M f g)

/-- First projection `pbObj f g ⟶ a` of the syntactic pullback. -/
@[expose] def pbFst {a c b : ClosedObj M} (f : a ⟶ b) (g : c ⟶ b) : pbObj M f g ⟶ a :=
  M.ofExtHom
    ((pbCtxIso M f g).hom ≫
      M.cwf.proj _ (pbEqTy M f g) ≫
      M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx a.ty)
        (M.cwf.substTy c.ty (M.cwf.proj M.cwf.emptyCtx a.ty)))
    (M.cwf.isTerminalEmptyCtx.hom_ext _ _)

/-- Second projection `pbObj f g ⟶ c` of the syntactic pullback. -/
@[expose] def pbSnd {a c b : ClosedObj M} (f : a ⟶ b) (g : c ⟶ b) : pbObj M f g ⟶ c :=
  M.ofExtHom
    ((pbCtxIso M f g).hom ≫
      M.cwf.proj _ (pbEqTy M f g) ≫
      M.cwf.liftSub (M.cwf.proj M.cwf.emptyCtx a.ty) c.ty)
    (M.cwf.isTerminalEmptyCtx.hom_ext _ _)

/-- Substituting `pbLhs M f c` along `τ` matches `var 1 b` along `τ ≫ pD₁ ≫ toExtHom f`. -/
lemma substTm_pbLhs_heq {a c b : ClosedObj M} (f : a ⟶ b) {Δ : C}
    (τ : Δ ⟶ M.cwf.extObj (M.cwf.extObj M.cwf.emptyCtx a.ty)
      (M.cwf.substTy c.ty (M.cwf.proj M.cwf.emptyCtx a.ty))) :
    HEq (M.cwf.substTm (pbLhs M f c) τ)
      (M.cwf.substTm (M.cwf.var M.cwf.emptyCtx b.ty)
        (τ ≫ M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx a.ty)
          (M.cwf.substTy c.ty (M.cwf.proj M.cwf.emptyCtx a.ty)) ≫ M.toExtHom f)) := by
  let pD₁ := M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx a.ty)
    (M.cwf.substTy c.ty (M.cwf.proj M.cwf.emptyCtx a.ty))
  have h1 := (M.substTm_comp_heq (M.app f) τ pD₁).symm
  have h2 := (M.substTm_heq_of_eq (M.cwf.var M.cwf.emptyCtx b.ty)
      (Category.assoc τ pD₁ (M.toExtHom f)).symm).trans
    ((M.substTm_comp_heq (M.cwf.var M.cwf.emptyCtx b.ty) (τ ≫ pD₁) (M.toExtHom f)).trans
      (M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.toExtHom_proj])
        (var_toExtHom_heq M f) (τ ≫ pD₁)))
  exact h1.trans h2.symm

/-- Substituting `pbRhs M g a` along `τ` matches `var 1 b` along `τ ≫ liftSub pA c ≫ toExtHom g`. -/
lemma substTm_pbRhs_heq {a c b : ClosedObj M} (g : c ⟶ b) {Δ : C}
    (τ : Δ ⟶ M.cwf.extObj (M.cwf.extObj M.cwf.emptyCtx a.ty)
      (M.cwf.substTy c.ty (M.cwf.proj M.cwf.emptyCtx a.ty))) :
    HEq (M.cwf.substTm (pbRhs M g a) τ)
      (M.cwf.substTm (M.cwf.var M.cwf.emptyCtx b.ty)
        (τ ≫ M.cwf.liftSub (M.cwf.proj M.cwf.emptyCtx a.ty) c.ty ≫ M.toExtHom g)) := by
  let L := M.cwf.liftSub (M.cwf.proj M.cwf.emptyCtx a.ty) c.ty
  have hB : M.cwf.substTy (M.cwf.substTy b.ty (M.cwf.proj M.cwf.emptyCtx c.ty)) L =
      M.cwf.substTy (M.cwf.substTy b.ty (M.cwf.proj M.cwf.emptyCtx a.ty))
        (M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx a.ty)
          (M.cwf.substTy c.ty (M.cwf.proj M.cwf.emptyCtx a.ty))) := by
    rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp]
  have h0 := (M.heq_substTm_of_heq hB.symm
      (M.cwf.heq_castTm hB (M.cwf.substTm (M.app g) L)).symm τ).trans
    (M.substTm_comp_heq (M.app g) τ L).symm
  have h2 := (M.substTm_heq_of_eq (M.cwf.var M.cwf.emptyCtx b.ty)
      (Category.assoc τ L (M.toExtHom g)).symm).trans
    ((M.substTm_comp_heq (M.cwf.var M.cwf.emptyCtx b.ty) (τ ≫ L) (M.toExtHom g)).trans
      (M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.toExtHom_proj])
        (var_toExtHom_heq M g) (τ ≫ L)))
  exact h0.trans h2.symm

/-- Equality reflection on `pbEqTy M f g`: an inhabitant over `τ` equates the two legs into `1.b`.
-/
lemma pb_reflect_legs {a c b : ClosedObj M} {f : a ⟶ b} {g : c ⟶ b} {Δ : C}
    (τ : Δ ⟶ M.cwf.extObj (M.cwf.extObj M.cwf.emptyCtx a.ty)
      (M.cwf.substTy c.ty (M.cwf.proj M.cwf.emptyCtx a.ty)))
    (p : M.cwf.Tm Δ (M.cwf.substTy (pbEqTy M f g) τ)) :
    τ ≫ M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx a.ty)
        (M.cwf.substTy c.ty (M.cwf.proj M.cwf.emptyCtx a.ty)) ≫ M.toExtHom f =
      τ ≫ M.cwf.liftSub (M.cwf.proj M.cwf.emptyCtx a.ty) c.ty ≫ M.toExtHom g := by
  have heq : M.cwf.substTm (pbLhs M f c) τ = M.cwf.substTm (pbRhs M g a) τ :=
    M.reflect (M.cwf.castTm (M.idTy_subst _ _ τ) p)
  exact ext_hom_emptyCtx M ((substTm_pbLhs_heq M f τ).symm.trans
    ((heq_of_eq heq).trans (substTm_pbRhs_heq M g τ)))

/-- Commutativity of the syntactic pullback square: `pbFst f g ≫ f = pbSnd f g ≫ g`. -/
lemma pbCondition {a c b : ClosedObj M} (f : a ⟶ b) (g : c ⟶ b) :
    pbFst M f g ≫ f = pbSnd M f g ≫ g := by
  apply M.toExtHom_injective
  simp only [fiberCat_comp_eq, M.toExtHom_fiberComp, pbFst, pbSnd, M.toExtHom_ofExtHom]
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  exact congrArg ((pbCtxIso M f g).hom ≫ ·) (pb_reflect_legs M _ (M.cwf.var _ (pbEqTy M f g)))

/-- Mediating morphism `w ⟶ pbObj f g` into the syntactic pullback from a commuting cone. -/
@[expose] def pbLift {w a c b : ClosedObj M} {f : a ⟶ b} {g : c ⟶ b}
    (h₁ : w ⟶ a) (h₂ : w ⟶ c) (hh : h₁ ≫ f = h₂ ≫ g) : w ⟶ pbObj M f g :=
  let σ₁ := M.toExtHom h₁
  let σ₂ := M.toExtHom h₂
  let pA := M.cwf.proj M.cwf.emptyCtx a.ty
  let pD := M.cwf.proj M.cwf.emptyCtx c.ty
  let D₁ := M.cwf.substTy c.ty pA
  let Γₐ := M.cwf.extObj M.cwf.emptyCtx a.ty
  let hD : M.cwf.substTy (M.cwf.substTy c.ty pD) σ₂ = M.cwf.substTy D₁ σ₁ := by
    rw [← M.cwf.substTy_comp, ← M.cwf.substTy_comp,
      M.cwf.isTerminalEmptyCtx.hom_ext (σ₂ ≫ pD) (σ₁ ≫ pA)]
  let τ : M.cwf.extObj M.cwf.emptyCtx w.ty ⟶ M.cwf.extObj Γₐ D₁ :=
    M.cwf.cons σ₁ (M.cwf.castTm hD (M.cwf.substTm (M.cwf.var M.cwf.emptyCtx c.ty) σ₂))
  have hτ₁ : τ ≫ M.cwf.proj Γₐ D₁ = σ₁ := M.cwf.proj_cons _ _
  have hτ₂ : τ ≫ M.cwf.liftSub pA c.ty = σ₂ := ext_hom_emptyCtx M
    ((M.substTm_comp_heq (M.cwf.var M.cwf.emptyCtx c.ty) τ (M.cwf.liftSub pA c.ty)).trans
      ((M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp])
        (M.liftSub_var_heq pA c.ty) τ).trans
        ((M.var_cons_heq σ₁ _).trans (M.cwf.heq_castTm hD _).symm)))
  have hlegs : τ ≫ M.cwf.proj Γₐ D₁ ≫ M.toExtHom f =
      τ ≫ M.cwf.liftSub pA c.ty ≫ M.toExtHom g := by
    rw [← Category.assoc, hτ₁, ← Category.assoc, hτ₂, ← M.toExtHom_fiberComp,
      ← M.toExtHom_fiberComp]
    exact congrArg M.toExtHom hh
  have ht : M.cwf.substTm (pbLhs M f c) τ = M.cwf.substTm (pbRhs M g a) τ := eq_of_heq
    ((substTm_pbLhs_heq M f τ).trans
      ((M.substTm_heq_of_eq (M.cwf.var M.cwf.emptyCtx b.ty) hlegs).trans
        (substTm_pbRhs_heq M g τ).symm))
  have hTy : M.cwf.substTy (pbEqTy M f g) τ =
      M.idTy (M.cwf.substTm (pbLhs M f c) τ) (M.cwf.substTm (pbLhs M f c) τ) := by
    rw [M.idTy_subst, ht]
  let ρ := M.cwf.cons τ (M.cwf.castTm hTy.symm (M.refl (M.cwf.substTm (pbLhs M f c) τ)))
  M.ofExtHom (ρ ≫ (pbCtxIso M f g).inv) (M.cwf.isTerminalEmptyCtx.hom_ext _ _)

/-- First triangle of `pbLift`: `pbLift h₁ h₂ hh ≫ pbFst f g = h₁`. -/
lemma pbLift_fst {w a c b : ClosedObj M} {f : a ⟶ b} {g : c ⟶ b}
    (h₁ : w ⟶ a) (h₂ : w ⟶ c) (hh : h₁ ≫ f = h₂ ≫ g) :
    pbLift M h₁ h₂ hh ≫ pbFst M f g = h₁ := by
  apply M.toExtHom_injective
  dsimp only [fiberCat_comp_eq, pbLift, pbFst]
  rw [M.toExtHom_fiberComp, M.toExtHom_ofExtHom, M.toExtHom_ofExtHom, Category.assoc,
    Iso.inv_hom_id_assoc, ← Category.assoc, M.cwf.proj_cons, M.cwf.proj_cons]

/-- Second triangle of `pbLift`: `pbLift h₁ h₂ hh ≫ pbSnd f g = h₂`. -/
lemma pbLift_snd {w a c b : ClosedObj M} {f : a ⟶ b} {g : c ⟶ b}
    (h₁ : w ⟶ a) (h₂ : w ⟶ c) (hh : h₁ ≫ f = h₂ ≫ g) :
    pbLift M h₁ h₂ hh ≫ pbSnd M f g = h₂ := by
  apply M.toExtHom_injective
  dsimp only [fiberCat_comp_eq, pbLift, pbSnd]
  rw [M.toExtHom_fiberComp, M.toExtHom_ofExtHom, M.toExtHom_ofExtHom, Category.assoc,
    Iso.inv_hom_id_assoc, ← Category.assoc, M.cwf.proj_cons]
  exact ext_hom_emptyCtx M
    ((M.substTm_comp_heq (M.cwf.var M.cwf.emptyCtx c.ty) _ _).trans
      ((M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp])
        (M.liftSub_var_heq _ c.ty) _).trans
        ((M.var_cons_heq _ _).trans (M.cwf.heq_castTm _ _).symm)))

/-- Uniqueness of morphisms into `pbObj f g` from their two projections. -/
lemma pbHom_ext {w a c b : ClosedObj M} {f : a ⟶ b} {g : c ⟶ b}
    {u v : w ⟶ pbObj M f g} (h₁ : u ≫ pbFst M f g = v ≫ pbFst M f g)
    (h₂ : u ≫ pbSnd M f g = v ≫ pbSnd M f g) : u = v := by
  apply M.toExtHom_injective
  rw [← cancel_mono (pbCtxIso M f g).hom]
  let ρu := M.toExtHom u ≫ (pbCtxIso M f g).hom
  let ρv := M.toExtHom v ≫ (pbCtxIso M f g).hom
  let pA := M.cwf.proj M.cwf.emptyCtx a.ty
  let D₁ := M.cwf.substTy c.ty pA
  let Γₐ := M.cwf.extObj M.cwf.emptyCtx a.ty
  let pD₁ := M.cwf.proj Γₐ D₁
  let pEq := M.cwf.proj (M.cwf.extObj Γₐ D₁) (pbEqTy M f g)
  have h1 : (ρu ≫ pEq) ≫ pD₁ = (ρv ≫ pEq) ≫ pD₁ := by
    have := congrArg M.toExtHom h₁
    simpa [ρu, ρv, pbFst, pD₁, pEq, Category.assoc] using this
  have h2 : (ρu ≫ pEq) ≫ M.cwf.liftSub pA c.ty = (ρv ≫ pEq) ≫ M.cwf.liftSub pA c.ty := by
    have := congrArg M.toExtHom h₂
    simpa [ρu, ρv, pbSnd, pA, pEq, Category.assoc] using this
  have hbase : ρu ≫ pEq = ρv ≫ pEq := by
    refine M.cwf.ext_hom h1 ?_
    have hL := (M.heq_substTm_of_heq
        (by rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp])
        (M.liftSub_var_heq pA c.ty) (ρu ≫ pEq)).symm.trans
      (M.substTm_comp_heq (M.cwf.var M.cwf.emptyCtx c.ty) (ρu ≫ pEq) (M.cwf.liftSub pA c.ty)).symm
    have hR := (M.heq_substTm_of_heq
        (by rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp])
        (M.liftSub_var_heq pA c.ty) (ρv ≫ pEq)).symm.trans
      (M.substTm_comp_heq (M.cwf.var M.cwf.emptyCtx c.ty) (ρv ≫ pEq) (M.cwf.liftSub pA c.ty)).symm
    exact hL.trans ((M.substTm_heq_of_eq (M.cwf.var M.cwf.emptyCtx c.ty) h2).trans hR.symm)
  refine M.cwf.ext_hom hbase ?_
  have htyU : M.cwf.substTy (M.cwf.substTy (pbEqTy M f g) pEq) ρu =
      M.idTy (M.cwf.substTm (pbLhs M f c) (ρu ≫ pEq))
        (M.cwf.substTm (pbRhs M g a) (ρu ≫ pEq)) := by
    rw [← M.cwf.substTy_comp, M.idTy_subst]
  have htyV : M.cwf.substTy (M.cwf.substTy (pbEqTy M f g) pEq) ρv =
      M.idTy (M.cwf.substTm (pbLhs M f c) (ρu ≫ pEq))
        (M.cwf.substTm (pbRhs M g a) (ρu ≫ pEq)) := by
    rw [← M.cwf.substTy_comp, hbase, M.idTy_subst]
  exact (M.cwf.heq_castTm htyU _).trans
    ((heq_of_eq (M.id_subsingleton _ _)).trans (M.cwf.heq_castTm htyV _).symm)

/-- Explicit pullback cone on `pbObj f g` in `ClosedObj M` (Proposition 5.3.2). -/
@[expose] def pbCone {a c b : ClosedObj M} (f : a ⟶ b) (g : c ⟶ b) : PullbackCone f g :=
  PullbackCone.mk (pbFst M f g) (pbSnd M f g) (pbCondition M f g)

/-- The syntactic pullback cone `pbCone M f g` is a limit cone (Proposition 5.3.2). -/
@[expose] def pbIsLimit {a c b : ClosedObj M} (f : a ⟶ b) (g : c ⟶ b) : IsLimit (pbCone M f g) :=
  PullbackCone.IsLimit.mk (pbCondition M f g)
    (fun s ↦ pbLift M s.fst s.snd s.condition)
    (fun s ↦ pbLift_fst M s.fst s.snd s.condition)
    (fun s ↦ pbLift_snd M s.fst s.snd s.condition)
    (fun s _ h1 h2 ↦ pbHom_ext M (h1.trans (pbLift_fst M s.fst s.snd s.condition).symm)
      (h2.trans (pbLift_snd M s.fst s.snd s.condition).symm))

/-- Pullback functor `Over b ⥤ Over c` along `g : c ⟶ b` via syntactic pullbacks. -/
@[expose] def pbFunctor {c b : ClosedObj M} (g : c ⟶ b) : Over b ⥤ Over c where
  obj X := Over.mk (pbSnd M X.hom g)
  map {X Y} u :=
    Over.homMk
      (pbLift M (pbFst M X.hom g ≫ u.left) (pbSnd M X.hom g)
        (by rw [Category.assoc, Over.w u, pbCondition]))
      (pbLift_snd M _ _ _)
  map_id X := Over.OverMorphism.ext (pbHom_ext M
    (by simp only [Over.homMk_left, Over.id_left, pbLift_fst, Category.comp_id, Category.id_comp])
    (by simp only [Over.homMk_left, Over.id_left, pbLift_snd, Category.id_comp]))
  map_comp {X Y Z} u v := Over.OverMorphism.ext (pbHom_ext M
    (by
      simp only [Over.homMk_left, Over.comp_left, pbLift_fst, Category.assoc]
      rw [← Category.assoc (pbLift M _ _ _), pbLift_fst, Category.assoc])
    (by simp only [Over.homMk_left, Over.comp_left, pbLift_snd, Category.assoc]))

/-- Explicit computable `ChosenPullbacksAlong` on every morphism `g : c ⟶ b` in `ClosedObj M`,
given by the syntactic pullback `pbObj M X.hom g` (Proposition 5.3.2). -/
@[expose, instance_reducible] def chosenPullbacksAlongClosedObj {c b : ClosedObj M} (g : c ⟶ b) :
    ChosenPullbacksAlong g where
  pullback := pbFunctor M g
  mapPullbackAdj :=
    { unit :=
        { app := fun T ↦
            Over.homMk (pbLift M (𝟙 T.left) T.hom (Category.id_comp _)) (pbLift_snd M _ _ _)
          naturality := fun {T₁ T₂} u ↦ Over.OverMorphism.ext (pbHom_ext M
            (by
              dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
                pbFunctor]
              simp only [Over.comp_left, Over.homMk_left, Over.map_map_left, Category.assoc,
                pbLift_fst]
              rw [← Category.assoc (pbLift M _ _ _), pbLift_fst, Category.comp_id,
                Category.id_comp])
            (by
              dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
                pbFunctor]
              simp only [Over.comp_left, Over.homMk_left, Over.map_map_left, Category.assoc,
                pbLift_snd]
              exact Over.w u)) }
      counit :=
        { app := fun U ↦ Over.homMk (pbFst M U.hom g) (pbCondition M U.hom g)
          naturality := fun {U₁ U₂} u ↦ Over.OverMorphism.ext (by
            simp only [Functor.comp_map, Functor.id_map, Over.comp_left, Over.homMk_left,
              Over.map_map_left, pbFunctor, pbLift_fst]) }
      left_triangle_components := fun T ↦ Over.OverMorphism.ext (by
        simp only [Functor.id_obj, Functor.comp_obj, Over.comp_left, Over.homMk_left,
          Over.map_map_left, Over.id_left, Over.map_obj_left, pbFunctor, pbLift_fst])
      right_triangle_components := fun U ↦ Over.OverMorphism.ext (pbHom_ext M
        (by
          dsimp only [Functor.id_obj, Functor.comp_obj, pbFunctor]
          simp only [Over.comp_left, Over.homMk_left, Over.id_left, Category.assoc, pbLift_fst,
            Category.id_comp]
          rw [← Category.assoc (pbLift M _ _ _), pbLift_fst, Category.id_comp])
        (by
          dsimp only [Functor.id_obj, Functor.comp_obj, pbFunctor]
          simp only [Over.comp_left, Over.homMk_left, Over.id_left, Over.mk_hom, Category.assoc,
            pbLift_snd, Category.id_comp])) }

/-- Computable `ChosenPullbacks (ClosedObj M)` from syntactic pullbacks (Proposition 5.3.2). -/
instance instChosenPullbacksClosedObj : ChosenPullbacks (ClosedObj M) :=
  fun g ↦ chosenPullbacksAlongClosedObj M g

/-- `ClosedObj M` has all pullbacks (Proposition 5.3.2). -/
instance instHasPullbacksClosedObj : HasPullbacks (ClosedObj M) :=
  inferInstance

/-- `ClosedObj M` has all finite limits from terminal object and pullbacks (Proposition 5.3.2). -/
instance instHasFiniteLimitsClosedObj : HasFiniteLimits (ClosedObj M) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

end SyntacticPullbacks

/-! ### Definition 5.3.2 & Proposition 5.3.4: Indexed category `P(M)` -/

section IndexedPM

variable {C : Type u} [Category.{v} C] (M : DemExtCwF.{w₁, w₂, v, u} C)

/-- Identity coherence isomorphism for `fiberReindex` along `𝟙 a` in `P(M)`. -/
@[expose] def pmReindexIdIso (a : ClosedObj M) :
    fiberReindex M (M.toExtHom (𝟙 a)) ≅ 𝟭 (PMObj M a) :=
  NatIso.ofComponents
    (fun B ↦ eqToIso (FiberCat.ext
      (by dsimp only [fiberReindex, Functor.id_obj]
          rw [fiberCat_id_eq, M.toExtHom_fiberId, M.cwf.substTy_id])))
    (fun {B D} u ↦ by
      have hB : ((fiberReindex M (M.toExtHom (𝟙 a))).obj B).ty = ((𝟭 (PMObj M a)).obj B).ty := by
        dsimp only [fiberReindex, Functor.id_obj]
        rw [fiberCat_id_eq, M.toExtHom_fiberId, M.cwf.substTy_id]
      have hD : ((fiberReindex M (M.toExtHom (𝟙 a))).obj D).ty = ((𝟭 (PMObj M a)).obj D).ty := by
        dsimp only [fiberReindex, Functor.id_obj]
        rw [fiberCat_id_eq, M.toExtHom_fiberId, M.cwf.substTy_id]
      exact (fiberCat_eqToHom_comm M hB hD _ _).mpr
        ((M.cwf.heq_castTm _ _).symm.trans
          ((M.substTm_heq_of_eq u (M.toExtHom_fiberId a.ty)).trans (M.substTm_id_heq u))))

/-- Composition coherence isomorphism for `fiberReindex` along `f ≫ g` in `P(M)`. -/
@[expose] def pmReindexCompIso {a b c : ClosedObj M} (f : a ⟶ b) (g : b ⟶ c) :
    fiberReindex M (M.toExtHom (f ≫ g)) ≅
      fiberReindex M (M.toExtHom g) ⋙ fiberReindex M (M.toExtHom f) :=
  NatIso.ofComponents
    (fun D ↦ eqToIso (FiberCat.ext
      (by dsimp only [fiberReindex, Functor.comp_obj]
          rw [fiberCat_comp_eq, M.toExtHom_fiberComp, M.cwf.substTy_comp])))
    (fun {B D} u ↦ by
      have hB : ((fiberReindex M (M.toExtHom (f ≫ g))).obj B).ty =
          ((fiberReindex M (M.toExtHom g) ⋙ fiberReindex M (M.toExtHom f)).obj B).ty := by
        dsimp only [fiberReindex, Functor.comp_obj]
        rw [fiberCat_comp_eq, M.toExtHom_fiberComp, M.cwf.substTy_comp]
      have hD : ((fiberReindex M (M.toExtHom (f ≫ g))).obj D).ty =
          ((fiberReindex M (M.toExtHom g) ⋙ fiberReindex M (M.toExtHom f)).obj D).ty := by
        dsimp only [fiberReindex, Functor.comp_obj]
        rw [fiberCat_comp_eq, M.toExtHom_fiberComp, M.cwf.substTy_comp]
      exact (fiberCat_eqToHom_comm M hB hD _ _).mpr
        ((M.cwf.heq_castTm _ _).symm.trans
          ((M.substTm_heq_of_eq u (M.toExtHom_fiberComp f g)).trans
            ((M.substTm_comp_heq u (M.toExtHom f) (M.toExtHom g)).trans
              ((M.heq_substTm_of_heq (M.arr_subst B.ty D.ty (M.toExtHom g))
                (M.cwf.heq_castTm _ _) (M.toExtHom f)).trans
                (M.cwf.heq_castTm _ _))))))

/-- The syntactic indexed category `P(M)` over `ClosedObj M` with fibers `PMObj M a` and
substitution reindex functors `fiberReindex` (Definition 5.3.2, Proposition 5.3.4). -/
@[expose] def pmIndexed : IndexedCategory.{w₂, w₁, w₂, w₁} (ClosedObj M) where
  fib a := PMObj M a
  cat _ := inferInstance
  reindex _ _ f := fiberReindex M (M.toExtHom f)
  idIso a := pmReindexIdIso M a
  compIso _ _ _ f g := pmReindexCompIso M f g

/-- Proposition 5.3.4: each fiber `PMObj M a` is a Cartesian closed category. -/
@[expose, instance_reducible] def prop534MonoidalClosed (a : ClosedObj M) :
    MonoidalClosed (PMObj M a) :=
  inferInstance

end IndexedPM

/-! ### Lemmas 5.3.1–5.3.2 & Proposition 5.3.5: Equivalence `Over a ≌ PMObj M a` -/

section SeelySliceEquivalence

variable {C : Type u} [Category.{v} C] (M : DemExtCwF.{w₁, w₂, v, u} C)

/-- First projection `⟨Σ a B⟩ ⟶ a` in `ClosedObj M` for `B : PMObj M a` (Lemma 5.3.2). -/
@[expose] def seelyPsiProj (a : ClosedObj M) (B : PMObj M a) :
    (⟨M.sigmaTy a.ty B.ty⟩ : ClosedObj M) ⟶ a :=
  M.ofExtHom
    ((M.sigmaCtxIso a.ty B.ty).hom ≫ M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx a.ty) B.ty)
    (M.cwf.isTerminalEmptyCtx.hom_ext _ _)

/-- `toExtHom` of `seelyPsiProj M a B` equals `(sigmaCtxIso a B).hom ≫ proj (1.a) B`. -/
@[simp] lemma toExtHom_seelyPsiProj (a : ClosedObj M) (B : PMObj M a) :
    M.toExtHom (seelyPsiProj M a B) =
      (M.sigmaCtxIso a.ty B.ty).hom ≫ M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx a.ty) B.ty :=
  M.toExtHom_ofExtHom _ _

/-- Seely's functor `Ψ : PMObj M a ⥤ Over a` sending `B` to `Σ (x:a), B(x) ⟶ a`
(Lemma 5.3.2, Proposition 5.3.5). -/
@[expose] def seelyPsi (a : ClosedObj M) : PMObj M a ⥤ Over a where
  obj B := Over.mk (seelyPsiProj M a B)
  map {B D} h := Over.homMk
    (M.ofExtHom
      ((M.sigmaCtxIso a.ty B.ty).hom ≫ M.toExtHom h ≫ (M.sigmaCtxIso a.ty D.ty).inv)
      (M.cwf.isTerminalEmptyCtx.hom_ext _ _))
    (M.toExtHom_injective (by
      simp [seelyPsiProj, Category.assoc]))
  map_id B := Over.OverMorphism.ext (M.toExtHom_injective (by simp))
  map_comp {B D E} h k := Over.OverMorphism.ext (M.toExtHom_injective (by
    simp [Category.assoc]))

/-- Left endpoint `f(y)` of the fiber identity type `I_a(f(y), x)` in context `(1.a).(b[p_a])`. -/
@[expose] def phiLhs (a : ClosedObj M) (X : Over a) :
    M.cwf.Tm
      (M.cwf.extObj (M.cwf.extObj M.cwf.emptyCtx a.ty)
        (M.cwf.substTy X.left.ty (M.cwf.proj M.cwf.emptyCtx a.ty)))
      (M.cwf.substTy (M.cwf.substTy a.ty (M.cwf.proj M.cwf.emptyCtx a.ty))
        (M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx a.ty)
          (M.cwf.substTy X.left.ty (M.cwf.proj M.cwf.emptyCtx a.ty)))) :=
  M.cwf.castTm
    (by rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp])
    (M.cwf.substTm (M.app X.hom) (M.cwf.liftSub (M.cwf.proj M.cwf.emptyCtx a.ty) X.left.ty))

/-- Right endpoint `x` of the fiber identity type `I_a(f(y), x)` in context `(1.a).(b[p_a])`. -/
@[expose] def phiRhs (a : ClosedObj M) (X : Over a) :
    M.cwf.Tm
      (M.cwf.extObj (M.cwf.extObj M.cwf.emptyCtx a.ty)
        (M.cwf.substTy X.left.ty (M.cwf.proj M.cwf.emptyCtx a.ty)))
      (M.cwf.substTy (M.cwf.substTy a.ty (M.cwf.proj M.cwf.emptyCtx a.ty))
        (M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx a.ty)
          (M.cwf.substTy X.left.ty (M.cwf.proj M.cwf.emptyCtx a.ty)))) :=
  M.cwf.substTm (M.cwf.var M.cwf.emptyCtx a.ty)
    (M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx a.ty)
      (M.cwf.substTy X.left.ty (M.cwf.proj M.cwf.emptyCtx a.ty)))

/-- Fiber identity predicate `I_a(f(y), x)` in context `(1.a).(b[p_a])` (Lemma 5.3.1). -/
abbrev phiEqTy (a : ClosedObj M) (X : Over a) :
    M.cwf.Ty
      (M.cwf.extObj (M.cwf.extObj M.cwf.emptyCtx a.ty)
        (M.cwf.substTy X.left.ty (M.cwf.proj M.cwf.emptyCtx a.ty))) :=
  M.idTy (phiLhs M a X) (phiRhs M a X)

/-- Fiber object `Φ(b, f) := Σ (y : b[p_a]), I_a(f(y), x)` in `PMObj M a` (Lemma 5.3.1). -/
abbrev seelyPhiObj (a : ClosedObj M) (X : Over a) : PMObj M a :=
  ⟨M.sigmaTy (M.cwf.substTy X.left.ty (M.cwf.proj M.cwf.emptyCtx a.ty)) (phiEqTy M a X)⟩

/-- Substitution of `phiLhs` along `τ` matches `var 1 a` along `τ ≫ liftSub pA b ≫ toExtHom f`. -/
lemma substTm_phiLhs_heq (a : ClosedObj M) (X : Over a) {Δ : C}
    (τ : Δ ⟶ M.cwf.extObj (M.cwf.extObj M.cwf.emptyCtx a.ty)
      (M.cwf.substTy X.left.ty (M.cwf.proj M.cwf.emptyCtx a.ty))) :
    HEq (M.cwf.substTm (phiLhs M a X) τ)
      (M.cwf.substTm (M.cwf.var M.cwf.emptyCtx a.ty)
        (τ ≫ M.cwf.liftSub (M.cwf.proj M.cwf.emptyCtx a.ty) X.left.ty ≫ M.toExtHom X.hom)) := by
  let L := M.cwf.liftSub (M.cwf.proj M.cwf.emptyCtx a.ty) X.left.ty
  have hA : M.cwf.substTy (M.cwf.substTy a.ty (M.cwf.proj M.cwf.emptyCtx X.left.ty)) L =
      M.cwf.substTy (M.cwf.substTy a.ty (M.cwf.proj M.cwf.emptyCtx a.ty))
        (M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx a.ty)
          (M.cwf.substTy X.left.ty (M.cwf.proj M.cwf.emptyCtx a.ty))) := by
    rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp]
  have h0 := (M.heq_substTm_of_heq hA.symm
      (M.cwf.heq_castTm hA (M.cwf.substTm (M.app X.hom) L)).symm τ).trans
    (M.substTm_comp_heq (M.app X.hom) τ L).symm
  have h2 := (M.substTm_heq_of_eq (M.cwf.var M.cwf.emptyCtx a.ty)
      (Category.assoc τ L (M.toExtHom X.hom)).symm).trans
    ((M.substTm_comp_heq (M.cwf.var M.cwf.emptyCtx a.ty) (τ ≫ L) (M.toExtHom X.hom)).trans
      (M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.toExtHom_proj])
        (var_toExtHom_heq M X.hom) (τ ≫ L)))
  exact h0.trans h2.symm

/-- Substitution of `phiRhs` along `τ` matches `var 1 a` along `τ ≫ pB₁`. -/
lemma substTm_phiRhs_heq (a : ClosedObj M) (X : Over a) {Δ : C}
    (τ : Δ ⟶ M.cwf.extObj (M.cwf.extObj M.cwf.emptyCtx a.ty)
      (M.cwf.substTy X.left.ty (M.cwf.proj M.cwf.emptyCtx a.ty))) :
    HEq (M.cwf.substTm (phiRhs M a X) τ)
      (M.cwf.substTm (M.cwf.var M.cwf.emptyCtx a.ty)
        (τ ≫ M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx a.ty)
          (M.cwf.substTy X.left.ty (M.cwf.proj M.cwf.emptyCtx a.ty)))) :=
  (M.substTm_comp_heq (M.cwf.var M.cwf.emptyCtx a.ty) τ _).symm

/-- Graph substitution `1.b ⟶ (1.a).(b[p_a])` that sends `y` to `(f(y), y)`. -/
@[expose] def phiGraphSub (a : ClosedObj M) (X : Over a) :
    M.cwf.extObj M.cwf.emptyCtx X.left.ty ⟶
      M.cwf.extObj (M.cwf.extObj M.cwf.emptyCtx a.ty)
        (M.cwf.substTy X.left.ty (M.cwf.proj M.cwf.emptyCtx a.ty)) :=
  M.cwf.cons (M.toExtHom X.hom)
    (M.cwf.castTm
      (by rw [← M.cwf.substTy_comp, M.toExtHom_proj])
      (M.cwf.var M.cwf.emptyCtx X.left.ty))

/-- Projection of `phiGraphSub M a X` onto `1.a` is `M.toExtHom X.hom`. -/
@[simp] lemma phiGraphSub_proj (a : ClosedObj M) (X : Over a) :
    phiGraphSub M a X ≫
      M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx a.ty)
        (M.cwf.substTy X.left.ty (M.cwf.proj M.cwf.emptyCtx a.ty)) =
      M.toExtHom X.hom :=
  M.cwf.proj_cons _ _

/-- Composing `phiGraphSub M a X` with `liftSub pA b` yields `𝟙 (1.b)`. -/
@[simp] lemma phiGraphSub_liftSub (a : ClosedObj M) (X : Over a) :
    phiGraphSub M a X ≫ M.cwf.liftSub (M.cwf.proj M.cwf.emptyCtx a.ty) X.left.ty =
      𝟙 (M.cwf.extObj M.cwf.emptyCtx X.left.ty) :=
  ext_hom_emptyCtx M
    ((M.substTm_comp_heq (M.cwf.var M.cwf.emptyCtx X.left.ty) (phiGraphSub M a X) _).trans
      ((M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp])
        (M.liftSub_var_heq _ X.left.ty) (phiGraphSub M a X)).trans
        ((M.var_cons_heq _ _).trans
          ((M.cwf.heq_castTm _ _).symm.trans (M.substTm_id_heq _).symm))))

/-- `phiLhs` and `phiRhs` become equal after substitution along `phiGraphSub`. -/
lemma phiLhs_subst_graph (a : ClosedObj M) (X : Over a) :
    M.cwf.substTm (phiLhs M a X) (phiGraphSub M a X) =
      M.cwf.substTm (phiRhs M a X) (phiGraphSub M a X) := by
  have h1 := substTm_phiLhs_heq M a X (phiGraphSub M a X)
  have h2 := substTm_phiRhs_heq M a X (phiGraphSub M a X)
  have hEq : phiGraphSub M a X ≫
      M.cwf.liftSub (M.cwf.proj M.cwf.emptyCtx a.ty) X.left.ty ≫ M.toExtHom X.hom =
      phiGraphSub M a X ≫
        M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx a.ty)
          (M.cwf.substTy X.left.ty (M.cwf.proj M.cwf.emptyCtx a.ty)) := by
    rw [← Category.assoc, phiGraphSub_liftSub, Category.id_comp, phiGraphSub_proj]
  exact eq_of_heq (h1.trans ((M.substTm_heq_of_eq _ hEq).trans h2.symm))

/-- Context isomorphism `((1.a).(b[p_a])).(I_a(f(y), x)) ≅ 1.b` (Lemma 5.3.1). -/
@[expose] def phiRawIso (a : ClosedObj M) (X : Over a) :
    M.cwf.extObj
      (M.cwf.extObj (M.cwf.extObj M.cwf.emptyCtx a.ty)
        (M.cwf.substTy X.left.ty (M.cwf.proj M.cwf.emptyCtx a.ty)))
      (phiEqTy M a X) ≅
      M.cwf.extObj M.cwf.emptyCtx X.left.ty where
  hom := M.cwf.proj _ (phiEqTy M a X) ≫ M.cwf.liftSub (M.cwf.proj M.cwf.emptyCtx a.ty) X.left.ty
  inv := M.cwf.cons (phiGraphSub M a X)
    (M.cwf.castTm
      (by rw [M.idTy_subst, phiLhs_subst_graph M a X] :
        M.cwf.substTy (phiEqTy M a X) (phiGraphSub M a X) = _).symm
      (M.refl (M.cwf.substTm (phiLhs M a X) (phiGraphSub M a X))))
  inv_hom_id := by
    rw [← Category.assoc, M.cwf.proj_cons, phiGraphSub_liftSub]
  hom_inv_id := by
    let pA := M.cwf.proj M.cwf.emptyCtx a.ty
    let B₁ := M.cwf.substTy X.left.ty pA
    let Γₐ := M.cwf.extObj M.cwf.emptyCtx a.ty
    let pB₁ := M.cwf.proj Γₐ B₁
    let pEq := M.cwf.proj (M.cwf.extObj Γₐ B₁) (phiEqTy M a X)
    let hom := pEq ≫ M.cwf.liftSub pA X.left.ty
    let inv := M.cwf.cons (phiGraphSub M a X)
      (M.cwf.castTm
        (by rw [M.idTy_subst, phiLhs_subst_graph M a X] :
          M.cwf.substTy (phiEqTy M a X) (phiGraphSub M a X) = _).symm
        (M.refl (M.cwf.substTm (phiLhs M a X) (phiGraphSub M a X))))
    have href : M.cwf.substTm (phiLhs M a X) pEq = M.cwf.substTm (phiRhs M a X) pEq :=
      M.reflect (M.cwf.castTm (M.idTy_subst _ _ pEq) (M.cwf.var _ (phiEqTy M a X)))
    have hcomm : hom ≫ M.toExtHom X.hom = pEq ≫ pB₁ := by
      refine ext_hom_emptyCtx M ?_
      have h1 := substTm_phiLhs_heq M a X pEq
      have h2 := substTm_phiRhs_heq M a X pEq
      exact (M.substTm_heq_of_eq _ (Category.assoc pEq _ _)).trans
        (h1.symm.trans ((heq_of_eq href).trans h2))
    have hbase : hom ≫ phiGraphSub M a X = pEq := by
      refine M.cwf.ext_hom (by rw [Category.assoc, phiGraphSub_proj, hcomm]) ?_
      have hL := (M.substTm_comp_heq (M.cwf.var Γₐ B₁) hom (phiGraphSub M a X)).trans
        (M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.cwf.proj_cons, ← M.cwf.substTy_comp,
            M.toExtHom_proj])
          ((M.var_cons_heq _ _).trans (M.cwf.heq_castTm _ _).symm) hom)
      have hR := (M.substTm_comp_heq (M.cwf.var M.cwf.emptyCtx X.left.ty) pEq
          (M.cwf.liftSub pA X.left.ty)).trans
        (M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp])
          (M.liftSub_var_heq pA X.left.ty) pEq)
      exact hL.trans hR
    refine M.cwf.ext_hom (by rw [Category.assoc, M.cwf.proj_cons, hbase, Category.id_comp]) ?_
    have htyL : M.cwf.substTy (M.cwf.substTy (phiEqTy M a X) pEq) (hom ≫ inv) =
        M.idTy (M.cwf.substTm (phiLhs M a X) pEq) (M.cwf.substTm (phiRhs M a X) pEq) := by
      rw [← M.cwf.substTy_comp, Category.assoc, M.cwf.proj_cons, hbase, M.idTy_subst]
    have htyR : M.cwf.substTy (M.cwf.substTy (phiEqTy M a X) pEq) (𝟙 _) =
        M.idTy (M.cwf.substTm (phiLhs M a X) pEq) (M.cwf.substTm (phiRhs M a X) pEq) := by
      rw [← M.cwf.substTy_comp, Category.id_comp, M.idTy_subst]
    exact (M.cwf.heq_castTm htyL _).trans
      ((heq_of_eq (M.id_subsingleton _ _)).trans (M.cwf.heq_castTm htyR _).symm)

/-- `(phiRawIso M a X).hom` commutes with `M.toExtHom X.hom` and projection to `1.a`. -/
lemma phiRawIso_hom_comp (a : ClosedObj M) (X : Over a) :
    (phiRawIso M a X).hom ≫ M.toExtHom X.hom =
      M.cwf.proj _ (phiEqTy M a X) ≫
        M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx a.ty)
          (M.cwf.substTy X.left.ty (M.cwf.proj M.cwf.emptyCtx a.ty)) := by
  let pEq := M.cwf.proj _ (phiEqTy M a X)
  have href : M.cwf.substTm (phiLhs M a X) pEq = M.cwf.substTm (phiRhs M a X) pEq :=
    M.reflect (M.cwf.castTm (M.idTy_subst _ _ pEq) (M.cwf.var _ (phiEqTy M a X)))
  refine ext_hom_emptyCtx M ?_
  exact (M.substTm_heq_of_eq _ (Category.assoc pEq _ _)).trans
    ((substTm_phiLhs_heq M a X pEq).symm.trans
      ((heq_of_eq href).trans (substTm_phiRhs_heq M a X pEq)))

/-- Context isomorphism `(1.a).(Φ(b, f)) ≅ 1.b` over `1.a` (Lemma 5.3.1). -/
@[expose] def phiCtxIso (a : ClosedObj M) (X : Over a) :
    M.cwf.extObj (M.cwf.extObj M.cwf.emptyCtx a.ty) (seelyPhiObj M a X).ty ≅
      M.cwf.extObj M.cwf.emptyCtx X.left.ty :=
  M.sigmaCtxIso (M.cwf.substTy X.left.ty (M.cwf.proj M.cwf.emptyCtx a.ty)) (phiEqTy M a X) ≪≫
    phiRawIso M a X

/-- `(phiCtxIso M a X).hom` intertwines `M.toExtHom X.hom` with the weakening projection to `1.a`.
-/
@[simp] lemma phiCtxIso_hom_comp (a : ClosedObj M) (X : Over a) :
    (phiCtxIso M a X).hom ≫ M.toExtHom X.hom =
      M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx a.ty) (seelyPhiObj M a X).ty := by
  dsimp [phiCtxIso, seelyPhiObj]
  rw [Category.assoc, phiRawIso_hom_comp, M.sigmaCtxIso_hom_proj]

/-- `(phiCtxIso M a X).inv` intertwines the weakening projection to `1.a` with `M.toExtHom X.hom`.
-/
@[simp] lemma phiCtxIso_inv_proj (a : ClosedObj M) (X : Over a) :
    (phiCtxIso M a X).inv ≫
      M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx a.ty) (seelyPhiObj M a X).ty =
      M.toExtHom X.hom := by
  rw [← phiCtxIso_hom_comp, Iso.inv_hom_id_assoc]

/-- Seely's functor `Φ : Over a ⥤ PMObj M a` sending `(b, f)` to `Σ (y:b[p_a]), I_a(f(y), x)`
(Lemma 5.3.1, Proposition 5.3.5). -/
@[expose] def seelyPhi (a : ClosedObj M) : Over a ⥤ PMObj M a where
  obj X := seelyPhiObj M a X
  map {X Y} u :=
    M.ofExtHom
      ((phiCtxIso M a X).hom ≫ M.toExtHom u.left ≫ (phiCtxIso M a Y).inv)
      (by
        rw [Category.assoc, Category.assoc, phiCtxIso_inv_proj, ← M.toExtHom_fiberComp,
          ← fiberCat_comp_eq, Over.w u, phiCtxIso_hom_comp])
  map_id X := M.toExtHom_injective (by simp)
  map_comp {X Y Z} u v := M.toExtHom_injective (by simp [Category.assoc])

/-- Lemma 5.3.1: unit natural isomorphism `𝟭 (Over a) ≅ seelyPhi M a ⋙ seelyPsi M a`. -/
@[expose] def seelyUnitIso (a : ClosedObj M) :
    𝟭 (Over a) ≅ seelyPhi M a ⋙ seelyPsi M a :=
  NatIso.ofComponents
    (fun X ↦ Over.isoMk
      (ofExtIso M M.cwf.emptyCtx
        ((phiCtxIso M a X).symm ≪≫ (M.sigmaCtxIso a.ty (seelyPhiObj M a X).ty).symm)
        (M.cwf.isTerminalEmptyCtx.hom_ext _ _))
      (M.toExtHom_injective (by
        simp only [Functor.comp_obj, Functor.id_obj, seelyPhi, seelyPsi, Over.mk_hom, ofExtIso,
          fiberCat_comp_eq, M.toExtHom_fiberComp, M.toExtHom_ofExtHom, toExtHom_seelyPsiProj,
          Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
        exact phiCtxIso_inv_proj M a X)))
    (fun {X Y} u ↦ Over.OverMorphism.ext (M.toExtHom_injective (by
      simp only [Functor.id_map, Functor.comp_map, Over.comp_left, Over.isoMk_hom_left,
        Over.homMk_left, ofExtIso, seelyPsi, seelyPhi, fiberCat_comp_eq, M.toExtHom_fiberComp,
        M.toExtHom_ofExtHom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc])))

/-- Lemma 5.3.2: counit natural isomorphism `seelyPsi M a ⋙ seelyPhi M a ≅ 𝟭 (PMObj M a)`. -/
@[expose] def seelyCounitIso (a : ClosedObj M) :
    seelyPsi M a ⋙ seelyPhi M a ≅ 𝟭 (PMObj M a) :=
  NatIso.ofComponents
    (fun B ↦ ofExtIso M (M.cwf.extObj M.cwf.emptyCtx a.ty)
      (phiCtxIso M a ((seelyPsi M a).obj B) ≪≫ M.sigmaCtxIso a.ty B.ty)
      (by
        dsimp only [seelyPsi, seelyPhi, Functor.comp_obj, Functor.id_obj, Over.mk_left, Over.mk_hom,
          Iso.trans_hom]
        rw [Category.assoc, ← toExtHom_seelyPsiProj]
        exact phiCtxIso_hom_comp M a (Over.mk (seelyPsiProj M a B))))
    (fun {B D} h ↦ M.toExtHom_injective (by
      simp only [Functor.id_map, Functor.comp_map, Over.homMk_left, ofExtIso, seelyPhi, seelyPsi,
        fiberCat_comp_eq, M.toExtHom_fiberComp, M.toExtHom_ofExtHom, Iso.trans_hom, Category.assoc,
        Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]))

/-- Proposition 5.3.5: explicit categorical equivalence `Over a ≌ PMObj M a`
(Seely 1984, §2; Bonilla Nadal 2021, Proposition 5.3.5). -/
@[expose] def prop535Equiv (a : ClosedObj M) : Over a ≌ PMObj M a where
  functor := seelyPhi M a
  inverse := seelyPsi M a
  unitIso := seelyUnitIso M a
  counitIso := seelyCounitIso M a
  functor_unitIso_comp X := M.toExtHom_injective (by
    simp only [seelyPhi, seelyPsi, seelyUnitIso, seelyCounitIso, Functor.comp_obj,
      NatIso.ofComponents_hom_app, Over.isoMk_hom_left, Over.mk_left, ofExtIso, fiberCat_comp_eq,
      fiberCat_id_eq, M.toExtHom_fiberComp, M.toExtHom_fiberId, M.toExtHom_ofExtHom,
      Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id])

/-- Objectwise isomorphism `(seelyPsi a).obj (B[f]) ≅ (pullback f).obj ((seelyPsi b).obj B)`. -/
@[expose] def seelyPsiPullbackObjIso {a b : ClosedObj M} (f : a ⟶ b) (B : PMObj M b) :
    Over.mk (seelyPsiProj M a ⟨M.cwf.substTy B.ty (M.toExtHom f)⟩) ≅
      (ChosenPullbacksAlong.pullback f).obj (Over.mk (seelyPsiProj M b B)) :=
  let B' : PMObj M a := ⟨M.cwf.substTy B.ty (M.toExtHom f)⟩
  let leg₁ : (⟨M.sigmaTy a.ty B'.ty⟩ : ClosedObj M) ⟶ ⟨M.sigmaTy b.ty B.ty⟩ :=
    M.ofExtHom
      ((M.sigmaCtxIso a.ty B'.ty).hom ≫
        M.cwf.liftSub (M.toExtHom f) B.ty ≫
        (M.sigmaCtxIso b.ty B.ty).inv)
      (M.cwf.isTerminalEmptyCtx.hom_ext _ _)
  have hcomm : leg₁ ≫ seelyPsiProj M b B = seelyPsiProj M a B' ≫ f :=
    M.toExtHom_injective (by
      dsimp only [fiberCat_comp_eq, leg₁]
      rw [M.toExtHom_fiberComp, M.toExtHom_fiberComp, M.toExtHom_ofExtHom, toExtHom_seelyPsiProj,
        toExtHom_seelyPsiProj, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        M.cwf.liftSub_proj, Category.assoc])
  let toPb : Over.mk (seelyPsiProj M a B') ⟶
      (ChosenPullbacksAlong.pullback f).obj (Over.mk (seelyPsiProj M b B)) :=
    Over.homMk (ChosenPullbacksAlong.lift leg₁ (seelyPsiProj M a B') hcomm)
      (ChosenPullbacksAlong.lift_snd leg₁ (seelyPsiProj M a B') hcomm)
  let γ₁ := M.toExtHom (ChosenPullbacksAlong.fst (seelyPsiProj M b B) f) ≫
    (M.sigmaCtxIso b.ty B.ty).hom
  let γ₂ := M.toExtHom (ChosenPullbacksAlong.snd (seelyPsiProj M b B) f)
  have hγ : γ₁ ≫ M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx b.ty) B.ty = γ₂ ≫ M.toExtHom f := by
    have hsq := congrArg M.toExtHom
      (ChosenPullbacksAlong.condition (f := seelyPsiProj M b B) (g := f))
    simpa [γ₁, γ₂, toExtHom_seelyPsiProj, Category.assoc] using hsq
  have hB : M.cwf.substTy (M.cwf.substTy B.ty (M.cwf.proj _ B.ty)) γ₁ =
      M.cwf.substTy B'.ty γ₂ := by
    dsimp only [B']
    rw [← M.cwf.substTy_comp, hγ, M.cwf.substTy_comp]
  let τ : M.cwf.extObj M.cwf.emptyCtx (ChosenPullbacksAlong.pullbackObj (seelyPsiProj M b B) f).ty ⟶
      M.cwf.extObj (M.cwf.extObj M.cwf.emptyCtx a.ty) B'.ty :=
    M.cwf.cons γ₂ (M.cwf.castTm hB (M.cwf.substTm (M.cwf.var _ B.ty) γ₁))
  let fromPb : (ChosenPullbacksAlong.pullback f).obj (Over.mk (seelyPsiProj M b B)) ⟶
      Over.mk (seelyPsiProj M a B') :=
    Over.homMk
      (M.ofExtHom (τ ≫ (M.sigmaCtxIso a.ty B'.ty).inv) (M.cwf.isTerminalEmptyCtx.hom_ext _ _))
      (M.toExtHom_injective (by
        dsimp only [Over.mk_hom]
        rw [fiberCat_comp_eq, M.toExtHom_fiberComp, M.toExtHom_ofExtHom, toExtHom_seelyPsiProj,
          Category.assoc, Iso.inv_hom_id_assoc]
        exact M.cwf.proj_cons _ _))
  { hom := toPb
    inv := fromPb
    hom_inv_id := Over.OverMorphism.ext (M.toExtHom_injective (by
      simp only [toPb, fromPb, Over.comp_left, Over.homMk_left, Over.id_left, fiberCat_comp_eq,
        fiberCat_id_eq, M.toExtHom_fiberComp, M.toExtHom_ofExtHom, M.toExtHom_fiberId]
      rw [← cancel_mono (M.sigmaCtxIso a.ty B'.ty).hom, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Category.id_comp]
      have h1 : M.toExtHom (ChosenPullbacksAlong.lift leg₁ (seelyPsiProj M a B') hcomm) ≫ γ₂ =
          (M.sigmaCtxIso a.ty B'.ty).hom ≫ M.cwf.proj _ B'.ty := by
        dsimp only [γ₂]
        rw [← M.toExtHom_fiberComp, ← fiberCat_comp_eq,
          ChosenPullbacksAlong.lift_snd leg₁ (seelyPsiProj M a B') hcomm, toExtHom_seelyPsiProj]
      have h2 : M.toExtHom (ChosenPullbacksAlong.lift leg₁ (seelyPsiProj M a B') hcomm) ≫ γ₁ =
          (M.sigmaCtxIso a.ty B'.ty).hom ≫ M.cwf.liftSub (M.toExtHom f) B.ty := by
        dsimp only [γ₁]
        rw [← Category.assoc, ← M.toExtHom_fiberComp, ← fiberCat_comp_eq,
          ChosenPullbacksAlong.lift_fst leg₁ (seelyPsiProj M a B') hcomm]
        dsimp only [leg₁]
        rw [M.toExtHom_ofExtHom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      refine M.cwf.ext_hom (by rw [Category.assoc, M.cwf.proj_cons, h1]) ?_
      have hL := (M.substTm_comp_heq (M.cwf.var _ B'.ty)
          (M.toExtHom (ChosenPullbacksAlong.lift leg₁ (seelyPsiProj M a B') hcomm)) τ).trans
        ((M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.cwf.proj_cons]; exact hB.symm)
          ((M.var_cons_heq γ₂ _).trans (M.cwf.heq_castTm hB _).symm) _).trans
          ((M.substTm_comp_heq (M.cwf.var _ B.ty) _ γ₁).symm.trans
            (M.substTm_heq_of_eq (M.cwf.var _ B.ty) h2)))
      have hR := (M.substTm_comp_heq (M.cwf.var _ B.ty) (M.sigmaCtxIso a.ty B'.ty).hom
          (M.cwf.liftSub (M.toExtHom f) B.ty)).trans
        (M.heq_substTm_of_heq
          (by rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp])
          (M.liftSub_var_heq (M.toExtHom f) B.ty) (M.sigmaCtxIso a.ty B'.ty).hom)
      exact hL.trans hR))
    inv_hom_id := Over.OverMorphism.ext (ChosenPullbacksAlong.hom_ext (seelyPsiProj M b B) f
      (by
        simp only [toPb, fromPb, Over.comp_left, Over.homMk_left, Over.id_left, Category.assoc,
          ChosenPullbacksAlong.lift_fst leg₁ (seelyPsiProj M a B') hcomm, Category.id_comp]
        apply M.toExtHom_injective
        rw [fiberCat_comp_eq, M.toExtHom_fiberComp, ← cancel_mono (M.sigmaCtxIso b.ty B.ty).hom]
        dsimp only [leg₁]
        rw [M.toExtHom_ofExtHom, M.toExtHom_ofExtHom, Category.assoc, Category.assoc,
          Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        refine M.cwf.ext_hom
          (by rw [Category.assoc, M.cwf.liftSub_proj, ← Category.assoc, M.cwf.proj_cons, hγ]) ?_
        exact (M.substTm_comp_heq (M.cwf.var _ B.ty) τ
            (M.cwf.liftSub (M.toExtHom f) B.ty)).trans
          ((M.heq_substTm_of_heq
            (by rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp])
            (M.liftSub_var_heq (M.toExtHom f) B.ty) τ).trans
            ((M.var_cons_heq γ₂ _).trans (M.cwf.heq_castTm hB _).symm)))
      (by
        simp only [toPb, fromPb, Over.comp_left, Over.homMk_left, Over.id_left, Category.assoc,
          ChosenPullbacksAlong.lift_snd leg₁ (seelyPsiProj M a B') hcomm, Category.id_comp]
        apply M.toExtHom_injective
        rw [fiberCat_comp_eq, M.toExtHom_fiberComp, M.toExtHom_ofExtHom, toExtHom_seelyPsiProj,
          Category.assoc, Iso.inv_hom_id_assoc]
        exact M.cwf.proj_cons _ _)) }

/-- First pullback projection of `(seelyPsiPullbackObjIso M f B).hom.left`. -/
lemma seelyPsiPullbackObjIso_hom_left_fst {a b : ClosedObj M} (f : a ⟶ b) (B : PMObj M b) :
    (seelyPsiPullbackObjIso M f B).hom.left ≫
      ChosenPullbacksAlong.fst (seelyPsiProj M b B) f =
    M.ofExtHom
      ((M.sigmaCtxIso a.ty (M.cwf.substTy B.ty (M.toExtHom f))).hom ≫
        M.cwf.liftSub (M.toExtHom f) B.ty ≫
        (M.sigmaCtxIso b.ty B.ty).inv)
      (M.cwf.isTerminalEmptyCtx.hom_ext _ _) := by
  simp only [seelyPsiPullbackObjIso, Over.homMk_left]
  exact ChosenPullbacksAlong.lift_fst _ _ _

/-- Second pullback projection of `(seelyPsiPullbackObjIso M f B).hom.left`. -/
lemma seelyPsiPullbackObjIso_hom_left_snd {a b : ClosedObj M} (f : a ⟶ b) (B : PMObj M b) :
    (seelyPsiPullbackObjIso M f B).hom.left ≫
      ChosenPullbacksAlong.snd (seelyPsiProj M b B) f =
    seelyPsiProj M a ⟨M.cwf.substTy B.ty (M.toExtHom f)⟩ := by
  simp only [seelyPsiPullbackObjIso, Over.homMk_left]
  exact ChosenPullbacksAlong.lift_snd _ _ _

/-- Compatibility of `seelyPsi` with pullback along `f : a ⟶ b` and `fiberReindex`:
`fiberReindex (toExtHom f) ⋙ seelyPsi a ≅ seelyPsi b ⋙ ChosenPullbacksAlong.pullback f`. -/
@[expose] def seelyPsiPullbackIso {a b : ClosedObj M} (f : a ⟶ b) :
    fiberReindex M (M.toExtHom f) ⋙ seelyPsi M a ≅
      seelyPsi M b ⋙ ChosenPullbacksAlong.pullback f :=
  NatIso.ofComponents (fun B ↦ seelyPsiPullbackObjIso M f B)
    (fun {B D} h ↦ by
      dsimp only [Functor.comp_obj, Functor.comp_map, fiberReindex, seelyPsi]
      refine Over.OverMorphism.ext (ChosenPullbacksAlong.hom_ext (seelyPsiProj M b D) f ?_ ?_)
      · simp only [Over.comp_left, Category.assoc, seelyPsiPullbackObjIso_hom_left_fst]
        have hp : ((ChosenPullbacksAlong.pullback f).map ((seelyPsi M b).map h)).left ≫
            ChosenPullbacksAlong.fst (seelyPsiProj M b D) f =
            ChosenPullbacksAlong.fst (seelyPsiProj M b B) f ≫ ((seelyPsi M b).map h).left :=
          congrArg CommaMorphism.left
            ((ChosenPullbacksAlong.mapPullbackAdj f).counit.naturality ((seelyPsi M b).map h))
        dsimp only [seelyPsi] at hp
        rw [hp, ← Category.assoc (seelyPsiPullbackObjIso M f B).hom.left,
          seelyPsiPullbackObjIso_hom_left_fst]
        apply M.toExtHom_injective
        simp only [Over.homMk_left, fiberCat_comp_eq, M.toExtHom_fiberComp, M.toExtHom_ofExtHom,
          Category.assoc, Iso.inv_hom_id_assoc]
        congr 1
        rw [← Category.assoc (M.toExtHom _), ← Category.assoc (M.cwf.liftSub _ _)]
        congr 1
        let h' : (⟨M.cwf.substTy B.ty (M.toExtHom f)⟩ : PMObj M a) ⟶
            ⟨M.cwf.substTy D.ty (M.toExtHom f)⟩ :=
          (fiberReindex M (M.toExtHom f)).map h
        change M.toExtHom h' ≫ M.cwf.liftSub (M.toExtHom f) D.ty =
          M.cwf.liftSub (M.toExtHom f) B.ty ≫ M.toExtHom h
        refine M.cwf.ext_hom
          (by rw [Category.assoc, M.cwf.liftSub_proj, ← Category.assoc, M.toExtHom_proj,
            Category.assoc, M.toExtHom_proj, M.cwf.liftSub_proj]) ?_
        have hL := (M.substTm_comp_heq (M.cwf.var _ D.ty) (M.toExtHom h')
            (M.cwf.liftSub (M.toExtHom f) D.ty)).trans
          ((M.heq_substTm_of_heq
            (by rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp])
            (M.liftSub_var_heq (M.toExtHom f) D.ty) (M.toExtHom h')).trans
            (M.var_cons_heq _ (M.app h')))
        have hR := (M.substTm_comp_heq (M.cwf.var _ D.ty) (M.cwf.liftSub (M.toExtHom f) B.ty)
            (M.toExtHom h)).trans
          (M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.cwf.proj_cons])
            (M.var_cons_heq _ (M.app h)) (M.cwf.liftSub (M.toExtHom f) B.ty))
        exact hL.trans ((M.app_subst_arr_heq h (M.toExtHom f)).trans hR.symm)
      · simp only [Over.comp_left, Category.assoc, seelyPsiPullbackObjIso_hom_left_snd]
        have hs : ((ChosenPullbacksAlong.pullback f).map ((seelyPsi M b).map h)).left ≫
            ChosenPullbacksAlong.snd (seelyPsiProj M b D) f =
            ChosenPullbacksAlong.snd (seelyPsiProj M b B) f :=
          Over.w ((ChosenPullbacksAlong.pullback f).map ((seelyPsi M b).map h))
        dsimp only [seelyPsi] at hs
        rw [hs, seelyPsiPullbackObjIso_hom_left_snd]
        exact Over.w ((seelyPsi M a).map ((fiberReindex M (M.toExtHom f)).map h)))

end SeelySliceEquivalence

/-! ### Theorem 5.3.3: `ClosedObj M` is locally Cartesian closed (`cmLCCC M`) -/

section Theorem533

variable {C : Type u} [Category.{v} C] (M : DemExtCwF.{w₁, w₂, v, u} C)

/-- Cartesian closed structure on `Over a` in `ClosedObj M`, transported from `PMObj M a` along
`prop535Equiv M a` (Theorem 5.3.3). -/
@[expose, instance_reducible] noncomputable def overMonoidalClosedClosedObj (a : ClosedObj M) :
    @MonoidalClosed (Over a) _
      (ChosenPullbacksAlong.cartesianMonoidalCategoryOver a).toMonoidalCategory := by
  letI : CartesianMonoidalCategory (Over a) :=
    ChosenPullbacksAlong.cartesianMonoidalCategoryOver a
  let e := prop535Equiv M a
  haveI : e.functor.IsEquivalence := e.isEquivalence_functor
  haveI : PreservesFiniteProducts e.functor := inferInstance
  letI : e.functor.Monoidal := Functor.Monoidal.ofChosenFiniteProducts e.functor
  exact MonoidalClosed.ofEquiv e.functor e.toAdjunction

/-- Explicit exponentiable morphism structure on every `f : b ⟶ a` in `ClosedObj M`, constructed
from `overMonoidalClosedClosedObj` via PaperLib's `exponentiableMorphismOfClosed` (Theorem 5.3.3).
-/
@[expose, instance_reducible] noncomputable def expMorphClosedObj {b a : ClosedObj M} (f : b ⟶ a) :
    ExponentiableMorphism f := by
  letI : CartesianMonoidalCategory (Over a) :=
    ChosenPullbacksAlong.cartesianMonoidalCategoryOver a
  letI : MonoidalClosed (Over a) := overMonoidalClosedClosedObj M a
  exact PaperLib.CategoryTheory.ChosenPullbacksAlong.exponentiableMorphismOfClosed f

/-- Theorem 5.3.3: the syntactic category `ClosedObj M` satisfies `IsLocallyCartesianClosed`. -/
theorem isLocallyCartesianClosed_closedObj :
    PaperLib.CategoryTheory.IsLocallyCartesianClosed (ClosedObj M) :=
  PaperLib.CategoryTheory.isLocallyCartesianClosed_iff_forall_nonempty_monoidalClosed_over.mpr
    (fun a ↦ ⟨overMonoidalClosedClosedObj M a⟩)

/-- Bundled syntactic locally Cartesian closed category `C(M)` associated to a democratic
extensional CwF `M` (Seely 1984, Theorem 2.1; Bonilla Nadal 2021, Theorem 5.3.3). -/
@[expose] noncomputable def cmLCCC (M : DemExtCwF.{w₁, w₂, v, u} C) : LCCC.{w₂, w₁} where
  Obj := ClosedObj M
  cat := inferInstance
  hasFiniteLimits := inferInstance
  chosenPullbacks := inferInstance
  expMorph _ _ f := expMorphClosedObj M f

/-- The underlying object type of `cmLCCC M` is `ClosedObj M`. -/
@[simp] lemma cmLCCC_obj : (cmLCCC M).Obj = ClosedObj M := rfl

end Theorem533

end Papers.bonilla_nadal_2021
