/-
Copyright (c) 2026 Pedro Bonilla Nadal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import PaperLib.CategoryTheory.Closed.LocallyCartesianClosed.Over
public import PaperLib.CategoryTheory.Closed.LocallyCartesianClosed.Presheaf
public import Papers.bonilla_nadal_2021.InternalLanguage
public import Papers.bonilla_nadal_2021.Interpretation
public import Papers.bonilla_nadal_2021.LCCC
public import Papers.bonilla_nadal_2021.MLTT
public import Papers.bonilla_nadal_2021.SyntacticLCC

/-!
# Seely Equivalence and Concrete LCCC Models

This module proves Theorems 5.4.1 and 5.4.2 of Bonilla Nadal (2021) (Seely 1984;
Clairambault–Dybjer 2014) and builds concrete locally Cartesian closed models together with a
non-well-pointedness witness.

## Main definitions and results

* `Papers.bonilla_nadal_2021.thm541`: for any `C : LCCC`, an explicit LCCC equivalence
  `LCCEquiv (cmLCCC (internalLang C)) C`, together with induced functor-category and
  interpretation equivalences `thm541FunEquiv` and `thm541InterpEquiv` (Theorem 5.4.1).
* `Papers.bonilla_nadal_2021.DemExtCwFEquiv` and `Papers.bonilla_nadal_2021.thm542CwFEquiv`:
  genuine equivalence of democratic extensional CwFs between `M` and `internalLang (cmLCCC M)`
  with base equivalence, fiberwise equivalences, and natural reindex compatibility isomorphisms
  (Theorem 5.4.2, CwF form).
* `Papers.bonilla_nadal_2021.thm542IntEquiv`, `thm542IntEquivNatural`,
  `thm542IntEquivNaturalInv`: natural equivalence of interpretation categories
  `InterpCat M D ≌ InterpCat (internalLang (cmLCCC M)) D` (Definition 5.4.7 and Theorem 5.4.2).
* `Papers.bonilla_nadal_2021.thm542LCCEquiv`: LCCC equivalence between `cmLCCC M` and
  `cmLCCC (internalLang (cmLCCC M))`.
* Concrete bundled LCCC models: `boolLCCC`, `typeLCCC`, `functorToTypesLCCC`, and
  `setOverBoolLCCC` (`Discrete Bool ⥤ Type u`).
* `Papers.bonilla_nadal_2021.internalLang_setOverBool_not_wellPointed` and
  `internalLang_setOverBool_arr_not_equiv_fun`: explicit closed types `A, B` in
  `internalLang setOverBoolLCCC` with `IsEmpty (Tm 1 A)` and two distinct closed arrow terms
  `f ≠ g : Tm 1 (arr A B)`.

## References

* P. Bonilla Nadal, *Dependent Typing through Closed Cartesian Categories*, Master's Thesis,
  Universidad Autónoma de Madrid, 2021, Chapter 5, §5.4.
* R. A. G. Seely, *Locally cartesian closed categories and type theory*,
  Math. Proc. Cambridge Philos. Soc. **95** (1984), 33–48.
* M. Hofmann, *On the interpretation of type theory in locally cartesian closed categories*,
  CSL 1994, LNCS 933 (1995), 427–441.
* P. Clairambault and P. Dybjer, *The biequivalence of locally cartesian closed categories and
  Martin-Löf type theories*, Math. Struct. Comput. Sci. **24** (2014), e240606.
-/

public section

universe w w₁ w₂ w₁' w₂' v u v' u' v'' u''

namespace Papers.bonilla_nadal_2021

open CategoryTheory CategoryTheory.Limits

/-! ### Theorem 5.4.1: Equivalence `cmLCCC (internalLang C) ≃ C` -/

section Theorem541

/-- Theorem 5.4.1: for every bundled locally Cartesian closed category `C`, the syntactic LCCC
`cmLCCC (internalLang C)` of its internal language is LCCC-equivalent to `C`. -/
@[expose] noncomputable def thm541 (C : LCCC.{v, u}) :
    LCCEquiv (cmLCCC (internalLang C)) C :=
  LCCEquiv.ofEquivalence (internalLangClosedEquiv C)

/-- Forward naturality of `LCCEquiv.precompEquiv e` under postcomposition with `G : LCCFun D E`. -/
@[expose] def precompEquivNatural {C₁ : LCCC.{v, u}} {C₂ : LCCC.{v', u'}}
    (e : LCCEquiv C₁ C₂) {D : LCCC.{v'', u''}} {E : LCCC.{w₁, w₂}} (G : LCCFun D E) :
    (e.precompEquiv D).functor ⋙ LCCFun.postcompFunctor C₁ G ≅
      LCCFun.postcompFunctor C₂ G ⋙ (e.precompEquiv E).functor :=
  NatIso.ofComponents (fun F ↦ LCCFun.isoMk (Functor.associator _ F.toFunctor G.toFunctor))
    (fun _ ↦ LCCFun.hom_ext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Inverse naturality of `LCCEquiv.precompEquiv e` under postcomposition with `G : LCCFun D E`. -/
@[expose] def precompEquivNaturalInv {C₁ : LCCC.{v, u}} {C₂ : LCCC.{v', u'}}
    (e : LCCEquiv C₁ C₂) {D : LCCC.{v'', u''}} {E : LCCC.{w₁, w₂}} (G : LCCFun D E) :
    (e.precompEquiv D).inverse ⋙ LCCFun.postcompFunctor C₂ G ≅
      LCCFun.postcompFunctor C₁ G ⋙ (e.precompEquiv E).inverse :=
  NatIso.ofComponents (fun F ↦ LCCFun.isoMk (Functor.associator _ F.toFunctor G.toFunctor))
    (fun _ ↦ LCCFun.hom_ext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Corollary of Theorem 5.4.1: equivalence of LCCC functor categories
`LCCFunCat (cmLCCC (internalLang C)) D ≌ LCCFunCat C D`. -/
@[expose] noncomputable def thm541FunEquiv (C : LCCC.{v, u}) (D : LCCC.{v', u'}) :
    LCCFunCat (cmLCCC (internalLang C)) D ≌ LCCFunCat C D :=
  ((thm541 C).precompEquiv D).symm

/-- Naturality of `thm541FunEquiv C` under postcomposition with `G : LCCFun D E`. -/
@[expose] noncomputable def thm541FunEquivNatural (C : LCCC.{v, u})
    {D : LCCC.{v', u'}} {E : LCCC.{v'', u''}} (G : LCCFun D E) :
    (thm541FunEquiv C D).functor ⋙ LCCFun.postcompFunctor C G ≅
      LCCFun.postcompFunctor (cmLCCC (internalLang C)) G ⋙ (thm541FunEquiv C E).functor :=
  precompEquivNaturalInv (thm541 C) G

/-- Corollary of Theorem 5.4.1 and Proposition 5.4.3: equivalence
`InterpCat (internalLang C) D ≌ LCCFunCat C D`. -/
@[expose] noncomputable def thm541InterpEquiv (C : LCCC.{v, u}) (D : LCCC.{v', u'}) :
    InterpCat (internalLang C) D ≌ LCCFunCat C D :=
  (prop543Equiv (internalLang C) D).trans (thm541FunEquiv C D)

/-- Naturality of `thm541InterpEquiv C` under postcomposition with `G : LCCFun D E`. -/
@[expose] noncomputable def thm541InterpEquivNatural (C : LCCC.{v, u})
    {D : LCCC.{v', u'}} {E : LCCC.{v'', u''}} (G : LCCFun D E) :
    (thm541InterpEquiv C D).functor ⋙ LCCFun.postcompFunctor C G ≅
      Interp.postcompFunctor (internalLang C) G ⋙ (thm541InterpEquiv C E).functor :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (prop543Equiv (internalLang C) D).functor
      (thm541FunEquivNatural C G) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (prop543EquivNatural (internalLang C) G)
      (thm541FunEquiv C E).functor ≪≫
    Functor.associator _ _ _

end Theorem541

/-! ### Reindex Coherence for `FiberCat` and Hofmann's Evaluation Equivalence -/

section ReindexHelpers

/-- Identity coherence isomorphism `fiberReindex M (𝟙 Γ) ≅ 𝟭 (FiberCat M Γ)` for any context. -/
@[expose] def fiberReindexIdIso {B : Type u} [Category.{v} B]
    (M : DemExtCwF.{w₁, w₂, v, u} B) (Γ : B) :
    fiberReindex M (𝟙 Γ) ≅ 𝟭 (FiberCat M Γ) :=
  NatIso.ofComponents (fun A ↦ eqToIso (FiberCat.ext (M.cwf.substTy_id A.ty)))
    (fun {A D} u ↦ (fiberCat_eqToHom_comm M (M.cwf.substTy_id A.ty) (M.cwf.substTy_id D.ty) _ _).mpr
      ((M.cwf.heq_castTm _ _).symm.trans (M.substTm_id_heq u)))

/-- Composition coherence isomorphism
`fiberReindex M (δ ≫ γ) ≅ fiberReindex M γ ⋙ fiberReindex M δ` for arbitrary substitutions. -/
@[expose] def fiberReindexCompIso {B : Type u} [Category.{v} B]
    (M : DemExtCwF.{w₁, w₂, v, u} B) {Θ Δ Γ : B} (δ : Θ ⟶ Δ) (γ : Δ ⟶ Γ) :
    fiberReindex M (δ ≫ γ) ≅ fiberReindex M γ ⋙ fiberReindex M δ :=
  NatIso.ofComponents (fun A ↦ eqToIso (FiberCat.ext (M.cwf.substTy_comp A.ty δ γ)))
    (fun {A D} u ↦
      (fiberCat_eqToHom_comm M (M.cwf.substTy_comp A.ty δ γ) (M.cwf.substTy_comp D.ty δ γ) _ _).mpr
        ((M.cwf.heq_castTm _ _).symm.trans
          ((M.substTm_comp_heq u δ γ).trans
            ((M.heq_substTm_of_heq (M.arr_subst A.ty D.ty γ) (M.cwf.heq_castTm _ _) δ).trans
              (M.cwf.heq_castTm _ _)))))

/-- Natural isomorphism `fiberReindex M γ₁ ≅ fiberReindex M γ₂` from an equality `γ₁ = γ₂`. -/
@[expose] def fiberReindexEqIso {B : Type u} [Category.{v} B]
    (M : DemExtCwF.{w₁, w₂, v, u} B) {Δ Γ : B} {γ₁ γ₂ : Δ ⟶ Γ} (h : γ₁ = γ₂) :
    fiberReindex M γ₁ ≅ fiberReindex M γ₂ :=
  NatIso.ofComponents (fun A ↦ eqToIso (FiberCat.ext (congrArg (M.cwf.substTy A.ty) h)))
    (fun _ ↦ by subst h; simp only [eqToIso.hom, eqToHom_refl, Category.comp_id, Category.id_comp])

/-- Reindex equivalence `FiberCat M Γ ≌ FiberCat M Δ` induced by a context isomorphism `Δ ≅ Γ`. -/
@[expose] def fiberReindexEquivOfIso {B : Type u} [Category.{v} B]
    (M : DemExtCwF.{w₁, w₂, v, u} B) {Δ Γ : B} (e : Δ ≅ Γ) :
    FiberCat M Γ ≌ FiberCat M Δ where
  functor := fiberReindex M e.hom
  inverse := fiberReindex M e.inv
  unitIso :=
    (fiberReindexIdIso M Γ).symm ≪≫
      fiberReindexEqIso M e.inv_hom_id.symm ≪≫
      fiberReindexCompIso M e.inv e.hom
  counitIso :=
    (fiberReindexCompIso M e.hom e.inv).symm ≪≫
      fiberReindexEqIso M e.hom_inv_id ≪≫
      fiberReindexIdIso M Δ
  functor_unitIso_comp A := by
    let p₁ : A = (fiberReindex M (𝟙 Γ)).obj A := FiberCat.ext (M.cwf.substTy_id A.ty).symm
    let p₂ : (fiberReindex M (𝟙 Γ)).obj A = (fiberReindex M (e.inv ≫ e.hom)).obj A :=
      FiberCat.ext (congrArg (M.cwf.substTy A.ty) e.inv_hom_id.symm)
    let p₃ : (fiberReindex M (e.inv ≫ e.hom)).obj A =
        (fiberReindex M e.inv).obj ((fiberReindex M e.hom).obj A) :=
      FiberCat.ext (M.cwf.substTy_comp A.ty e.inv e.hom)
    let A' := (fiberReindex M e.hom).obj A
    let q₁ : (fiberReindex M e.hom).obj ((fiberReindex M e.inv).obj A') =
        (fiberReindex M (e.hom ≫ e.inv)).obj A' :=
      FiberCat.ext (M.cwf.substTy_comp _ e.hom e.inv).symm
    let q₂ : (fiberReindex M (e.hom ≫ e.inv)).obj A' = (fiberReindex M (𝟙 Δ)).obj A' :=
      FiberCat.ext (congrArg (M.cwf.substTy _) e.hom_inv_id)
    let q₃ : (fiberReindex M (𝟙 Δ)).obj A' = A' := FiberCat.ext (M.cwf.substTy_id _)
    change (fiberReindex M e.hom).map (eqToHom p₁ ≫ eqToHom p₂ ≫ eqToHom p₃) ≫
        eqToHom q₁ ≫ eqToHom q₂ ≫ eqToHom q₃ = 𝟙 _
    simp only [eqToHom_map, eqToHom_trans, eqToHom_refl]

/-- `toExtHom` on a reindexed fiber morphism commutes with `liftSub` in any `DemExtCwF`. -/
lemma toExtHom_fiberReindex_comp_liftSub {B : Type u} [Category.{v} B]
    (M : DemExtCwF.{w₁, w₂, v, u} B) {Δ Γ : B} (γ : Δ ⟶ Γ) {A D : FiberCat M Γ} (h : A ⟶ D) :
    M.toExtHom ((fiberReindex M γ).map h) ≫ M.cwf.liftSub γ D.ty =
      M.cwf.liftSub γ A.ty ≫ M.toExtHom h := by
  let h' : (⟨M.cwf.substTy A.ty γ⟩ : FiberCat M Δ) ⟶ ⟨M.cwf.substTy D.ty γ⟩ :=
    (fiberReindex M γ).map h
  change M.toExtHom h' ≫ M.cwf.liftSub γ D.ty = M.cwf.liftSub γ A.ty ≫ M.toExtHom h
  refine M.cwf.ext_hom
    (by rw [Category.assoc, M.cwf.liftSub_proj, ← Category.assoc, M.toExtHom_proj,
      Category.assoc, M.toExtHom_proj, M.cwf.liftSub_proj]) ?_
  have hL := (M.substTm_comp_heq (M.cwf.var _ D.ty) (M.toExtHom h') (M.cwf.liftSub γ D.ty)).trans
    ((M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp])
      (M.liftSub_var_heq γ D.ty) (M.toExtHom h')).trans (M.var_cons_heq _ (M.app h')))
  have hR := (M.substTm_comp_heq (M.cwf.var _ D.ty) (M.cwf.liftSub γ A.ty) (M.toExtHom h)).trans
    (M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.cwf.proj_cons])
      (M.var_cons_heq _ (M.app h)) (M.cwf.liftSub γ A.ty))
  exact hL.trans ((M.app_subst_arr_heq h γ).trans hR.symm)

/-- In `internalLang C`, every `liftSub` display square is a pullback in `C.Obj`. -/
lemma internalLang_liftSub_isPullback (C : LCCC.{v, u}) {a b : C.Obj} (f : a ⟶ b)
    (A : (internalLang C).cwf.Ty b) :
    IsPullback ((internalLang C).cwf.liftSub f A)
      ((internalLang C).cwf.proj a ((internalLang C).cwf.substTy A f))
      ((internalLang C).cwf.proj b A) f := by
  let A' : (splitCwF C).Ty b := A
  let A'' : SplitTy C b := A
  have h : IsPullback (SplitTy.toTop A'' (𝟙 a ≫ f)) (A''.proj (𝟙 a ≫ f)) (A''.proj (𝟙 b)) f :=
    (SplitTy.isPullback_toTop A'' (𝟙 a ≫ f)).flip.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  change IsPullback ((splitCwF C).liftSub f A') ((splitCwF C).proj a ((splitCwF C).substTy A' f))
    ((splitCwF C).proj b A') f
  rw [splitCwF_liftSub C f A', splitCwF_proj C ((splitCwF C).substTy A' f), splitCwF_proj C A']
  exact h

/-- Componentwise isomorphism between `splitEvalFunctor C a` after `fiberReindex` and
`ChosenPullbacksAlong.pullback f` after `splitEvalFunctor C b`. -/
@[expose] noncomputable def splitEvalPullbackObjIso (C : LCCC.{v, u}) {a b : C.Obj} (f : a ⟶ b)
    (A : FiberCat (internalLang C) b) :
    (fiberReindex (internalLang C) f ⋙ splitEvalFunctor C a).obj A ≅
      (splitEvalFunctor C b ⋙ ChosenPullbacksAlong.pullback f).obj A :=
  let hA := internalLang_liftSub_isPullback C f A.ty
  let hP := ChosenPullbacksAlong.isPullback ((internalLang C).cwf.proj b A.ty) f
  Over.isoMk (hA.isoIsPullback _ _ hP) (hA.isoIsPullback_hom_snd _ _ hP)

/-- Natural compatibility between Hofmann's evaluation functor and pullback along `f : a ⟶ b`. -/
@[expose] noncomputable def splitEvalPullbackIso (C : LCCC.{v, u}) {a b : C.Obj} (f : a ⟶ b) :
    fiberReindex (internalLang C) f ⋙ splitEvalFunctor C a ≅
      splitEvalFunctor C b ⋙ ChosenPullbacksAlong.pullback f :=
  NatIso.ofComponents (splitEvalPullbackObjIso C f) fun {A D} h ↦ by
    let pA := (internalLang C).cwf.proj b A.ty
    let pD := (internalLang C).cwf.proj b D.ty
    let iA : (internalLang C).cwf.extObj a ((internalLang C).cwf.substTy A.ty f) ⟶
        ChosenPullbacksAlong.pullbackObj pA f := (splitEvalPullbackObjIso C f A).hom.left
    let iD : (internalLang C).cwf.extObj a ((internalLang C).cwf.substTy D.ty f) ⟶
        ChosenPullbacksAlong.pullbackObj pD f := (splitEvalPullbackObjIso C f D).hom.left
    let h' : (⟨(internalLang C).cwf.substTy A.ty f⟩ : FiberCat (internalLang C) a) ⟶
        ⟨(internalLang C).cwf.substTy D.ty f⟩ := (fiberReindex (internalLang C) f).map h
    have hiA_fst : iA ≫ ChosenPullbacksAlong.fst pA f = (internalLang C).cwf.liftSub f A.ty :=
      (internalLang_liftSub_isPullback C f A.ty).isoIsPullback_hom_fst _ _
        (ChosenPullbacksAlong.isPullback pA f)
    have hiD_fst : iD ≫ ChosenPullbacksAlong.fst pD f = (internalLang C).cwf.liftSub f D.ty :=
      (internalLang_liftSub_isPullback C f D.ty).isoIsPullback_hom_fst _ _
        (ChosenPullbacksAlong.isPullback pD f)
    have hiA_snd : iA ≫ ChosenPullbacksAlong.snd pA f =
        (internalLang C).cwf.proj a ((internalLang C).cwf.substTy A.ty f) :=
      (internalLang_liftSub_isPullback C f A.ty).isoIsPullback_hom_snd _ _
        (ChosenPullbacksAlong.isPullback pA f)
    have hiD_snd : iD ≫ ChosenPullbacksAlong.snd pD f =
        (internalLang C).cwf.proj a ((internalLang C).cwf.substTy D.ty f) :=
      (internalLang_liftSub_isPullback C f D.ty).isoIsPullback_hom_snd _ _
        (ChosenPullbacksAlong.isPullback pD f)
    let m : ChosenPullbacksAlong.pullbackObj pA f ⟶ ChosenPullbacksAlong.pullbackObj pD f :=
      ((ChosenPullbacksAlong.pullback f).map ((splitEvalFunctor C b).map h)).left
    apply Over.OverMorphism.ext
    change (internalLang C).toExtHom h' ≫ iD = iA ≫ m
    apply ChosenPullbacksAlong.hom_ext pD f
    · have hfst : m ≫ ChosenPullbacksAlong.fst pD f =
          ChosenPullbacksAlong.fst pA f ≫ (internalLang C).toExtHom h :=
        congrArg CommaMorphism.left
          ((ChosenPullbacksAlong.mapPullbackAdj f).counit.naturality ((splitEvalFunctor C b).map h))
      rw [Category.assoc, hiD_fst, Category.assoc, hfst, ← Category.assoc, hiA_fst]
      exact toExtHom_fiberReindex_comp_liftSub (internalLang C) f h
    · have hsnd : m ≫ ChosenPullbacksAlong.snd pD f = ChosenPullbacksAlong.snd pA f :=
        Over.w ((ChosenPullbacksAlong.pullback f).map ((splitEvalFunctor C b).map h))
      rw [Category.assoc, hiD_snd, Category.assoc, hsnd, hiA_snd]
      exact (internalLang C).toExtHom_proj h'

/-- Natural compatibility between `overToSplitFunctor` and pullback along `f : a ⟶ b`, obtained
by conjugation of `splitEvalPullbackIso` along `splitFiberEquivOver`. -/
@[expose] noncomputable def overToSplitPullbackIso (C : LCCC.{v, u}) {a b : C.Obj} (f : a ⟶ b) :
    ChosenPullbacksAlong.pullback f ⋙ overToSplitFunctor C a ≅
      overToSplitFunctor C b ⋙ fiberReindex (internalLang C) f :=
  let eA := splitFiberEquivOver C a
  let eB := splitFiberEquivOver C b
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight eB.counitIso.symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft eB.inverse
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (splitEvalPullbackIso C f).symm eA.inverse ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (fiberReindex (internalLang C) f) eA.unitIso.symm ≪≫
        Functor.rightUnitor _)

end ReindexHelpers

/-! ### Theorem 5.4.2: CwF Equivalence and Seely Interpretation Equivalence -/

section Theorem542

/-- Genuine equivalence between two democratic extensional CwFs `M₁` over `B₁` and `M₂` over `B₂`:
an equivalence of base context categories, a fiberwise equivalence over every context `Γ : B₁`,
and a natural reindex compatibility isomorphism for every substitution `σ : Δ ⟶ Γ`. -/
structure DemExtCwFEquiv {B₁ : Type u} [Category.{v} B₁] {B₂ : Type u'} [Category.{v'} B₂]
    (M₁ : DemExtCwF.{w₁, w₂, v, u} B₁) (M₂ : DemExtCwF.{w₁', w₂', v', u'} B₂) where
  /-- Equivalence between the base context categories. -/
  baseEquiv : B₁ ≌ B₂
  /-- Equivalence between fiber categories over each context `Γ : B₁`. -/
  fiberEquiv : ∀ Γ : B₁, FiberCat M₁ Γ ≌ FiberCat M₂ (baseEquiv.functor.obj Γ)
  /-- Natural compatibility between substitution reindex functors in `M₁` and `M₂`. -/
  reindexIso : ∀ ⦃Δ Γ : B₁⦄ (σ : Δ ⟶ Γ),
    fiberReindex M₁ σ ⋙ (fiberEquiv Δ).functor ≅
      (fiberEquiv Γ).functor ⋙ fiberReindex M₂ (baseEquiv.functor.map σ)

/-- Base equivalence `B ≌ (cmLCCC M).Obj` obtained from `(closedEquivBase M).symm`. -/
@[expose] noncomputable def cmBaseEquiv {B : Type u} [Category.{v} B]
    (M : DemExtCwF.{w₁, w₂, v, u} B) : B ≌ (cmLCCC M).Obj :=
  (closedEquivBase M).symm

/-- Fiberwise equivalence `FiberCat M Γ ≌ FiberCat (internalLang (cmLCCC M)) ⟨M.demTy Γ⟩` formed
from democracy, Proposition 5.3.5 (`prop535Equiv`), and Hofmann's `splitFiberEquivOver`. -/
@[expose] noncomputable def thm542FiberEquiv {B : Type u} [Category.{v} B]
    (M : DemExtCwF.{w₁, w₂, v, u} B) (Γ : B) :
    FiberCat M Γ ≌ FiberCat (internalLang (cmLCCC M)) ((cmBaseEquiv M).functor.obj Γ) :=
  let aΓ : ClosedObj M := ⟨M.demTy Γ⟩
  let aΓ' : (cmLCCC M).Obj := (cmBaseEquiv M).functor.obj Γ
  let e1 : FiberCat M Γ ≌ PMObj M aΓ := fiberReindexEquivOfIso M (M.demIso Γ).symm
  let e2 : PMObj M aΓ ≌ Over aΓ' := (prop535Equiv M aΓ).symm
  let e3 : Over aΓ' ≌ FiberCat (internalLang (cmLCCC M)) aΓ' :=
    (splitFiberEquivOver (cmLCCC M) aΓ').symm
  e1.trans (e2.trans e3)

/-- Theorem 5.4.2 (CwF form, Clairambault–Dybjer): every democratic extensional CwF `M` is
equivalent to the internal language `internalLang (cmLCCC M)` of its syntactic LCCC, with
natural reindex compatibility for every substitution `σ : Δ ⟶ Γ`. -/
@[expose] noncomputable def thm542CwFEquiv {B : Type u} [Category.{v} B]
    (M : DemExtCwF.{w₁, w₂, v, u} B) :
    DemExtCwFEquiv M (internalLang (cmLCCC M)) where
  baseEquiv := cmBaseEquiv M
  fiberEquiv := thm542FiberEquiv M
  reindexIso {Δ Γ} σ :=
    let f : (⟨M.demTy Δ⟩ : ClosedObj M) ⟶ ⟨M.demTy Γ⟩ := (baseToClosed M).map σ
    let f' : (cmBaseEquiv M).functor.obj Δ ⟶ (cmBaseEquiv M).functor.obj Γ :=
      (cmBaseEquiv M).functor.map σ
    have hf : (M.demIso Δ).inv ≫ σ = M.toExtHom f ≫ (M.demIso Γ).inv := by
      dsimp only [f, baseToClosed]
      rw [M.toExtHom_ofExtHom, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    let sq1 : fiberReindex M σ ⋙ fiberReindex M (M.demIso Δ).inv ≅
        fiberReindex M (M.demIso Γ).inv ⋙ fiberReindex M (M.toExtHom f) :=
      (fiberReindexCompIso M (M.demIso Δ).inv σ).symm ≪≫
        fiberReindexEqIso M hf ≪≫
        fiberReindexCompIso M (M.toExtHom f) (M.demIso Γ).inv
    let psiΔ : PMObj M ⟨M.demTy Δ⟩ ⥤ Over ((cmBaseEquiv M).functor.obj Δ) :=
      seelyPsi M ⟨M.demTy Δ⟩
    let psiΓ : PMObj M ⟨M.demTy Γ⟩ ⥤ Over ((cmBaseEquiv M).functor.obj Γ) :=
      seelyPsi M ⟨M.demTy Γ⟩
    let sq2 : fiberReindex M (M.toExtHom f) ⋙ psiΔ ≅
        psiΓ ⋙ ChosenPullbacksAlong.pullback f' :=
      seelyPsiPullbackIso M f
    let sq3 : ChosenPullbacksAlong.pullback f' ⋙
          overToSplitFunctor (cmLCCC M) ((cmBaseEquiv M).functor.obj Δ) ≅
        overToSplitFunctor (cmLCCC M) ((cmBaseEquiv M).functor.obj Γ) ⋙
          fiberReindex (internalLang (cmLCCC M)) f' :=
      overToSplitPullbackIso (cmLCCC M) f'
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight sq1 _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (fiberReindex M (M.demIso Γ).inv)
        ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight sq2 _ ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft psiΓ sq3 ≪≫
          (Functor.associator _ _ _).symm) ≪≫
      (Functor.associator _ _ _).symm

/-- Theorem 5.4.2 (Seely interpretation form, Definition 5.4.7): for every LCCC `D`, the
interpretation categories `InterpCat M D` and `InterpCat (internalLang (cmLCCC M)) D` are
equivalent via `prop543Equiv` and `thm541`. -/
@[expose] noncomputable def thm542IntEquiv {B : Type u} [Category.{v} B]
    (M : DemExtCwF.{w₁, w₂, v, u} B) (D : LCCC.{v', u'}) :
    InterpCat M D ≌ InterpCat (internalLang (cmLCCC M)) D :=
  (prop543Equiv M D).trans
    (((thm541 (cmLCCC M)).precompEquiv D).trans
      (prop543Equiv (internalLang (cmLCCC M)) D).symm)

/-- Forward naturality of `thm542IntEquiv M` under postcomposition with `G : LCCFun D E`
(Remark 5.4.6 and Definition 5.4.7). -/
@[expose] noncomputable def thm542IntEquivNatural {B : Type u} [Category.{v} B]
    (M : DemExtCwF.{w₁, w₂, v, u} B) {D : LCCC.{v', u'}} {E : LCCC.{v'', u''}}
    (G : LCCFun D E) :
    (thm542IntEquiv M D).functor ⋙ Interp.postcompFunctor (internalLang (cmLCCC M)) G ≅
      Interp.postcompFunctor M G ⋙ (thm542IntEquiv M E).functor :=
  NatIso.ofComponents (fun I ↦ Interp.isoMk (Functor.associator _ I.toFunctor G.toFunctor))
    (fun _ ↦ Interp.hom_ext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Inverse naturality of `thm542IntEquiv M` under postcomposition with `G : LCCFun D E`. -/
@[expose] noncomputable def thm542IntEquivNaturalInv {B : Type u} [Category.{v} B]
    (M : DemExtCwF.{w₁, w₂, v, u} B) {D : LCCC.{v', u'}} {E : LCCC.{v'', u''}}
    (G : LCCFun D E) :
    (thm542IntEquiv M D).inverse ⋙ Interp.postcompFunctor M G ≅
      Interp.postcompFunctor (internalLang (cmLCCC M)) G ⋙ (thm542IntEquiv M E).inverse :=
  NatIso.ofComponents (fun I ↦ Interp.isoMk (Functor.associator _ I.toFunctor G.toFunctor))
    (fun _ ↦ Interp.hom_ext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Corollary of Theorems 5.4.1 and 5.4.2: `cmLCCC M` is LCCC-equivalent to
`cmLCCC (internalLang (cmLCCC M))`. -/
@[expose] noncomputable def thm542LCCEquiv {B : Type u} [Category.{v} B]
    (M : DemExtCwF.{w₁, w₂, v, u} B) :
    LCCEquiv (cmLCCC M) (cmLCCC (internalLang (cmLCCC M))) :=
  (thm541 (cmLCCC M)).symm

end Theorem542

/-! ### Concrete Bundled LCCC Models -/

section ConcreteModels

/-- Transport a bundled `LCCC` structure back along an equivalence `A ≌ C.Obj` when `A` has
finite limits and chosen pullbacks. -/
@[expose] noncomputable def lcccOfEquiv {A : Type u} [Category.{v} A]
    [HasFiniteLimits A] [ChosenPullbacks A] (C : LCCC.{v', u'}) (e : A ≌ C.Obj) :
    LCCC.{v, u} :=
  LCCC.ofIsLocallyCartesianClosed A
    (PaperLib.CategoryTheory.isLocallyCartesianClosed_iff.mpr fun {Y X} f ↦ by
      let eX : Over X ≌ Over (e.functor.obj X) := Over.postEquiv X e
      let eY : Over Y ≌ Over (e.functor.obj Y) := Over.postEquiv Y e
      have : (ChosenPullbacksAlong.pullback (e.functor.map f)).IsLeftAdjoint :=
        ExponentiableMorphism.isExponentiable (e.functor.map f)
      have : (eX.functor ⋙ ChosenPullbacksAlong.pullback (e.functor.map f) ⋙
          eY.inverse).IsLeftAdjoint := inferInstance
      let iso : eX.functor ⋙ ChosenPullbacksAlong.pullback (e.functor.map f) ⋙ eY.inverse ≅
          ChosenPullbacksAlong.pullback f :=
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (postPullbackIso e.functor f).symm eY.inverse ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (ChosenPullbacksAlong.pullback f) eY.unitIso.symm ≪≫
          Functor.rightUnitor _
      exact Functor.isLeftAdjoint_of_iso iso)

/-- Bundled LCCC for any functor-to-types category `D ⥤ Type (max w v u)` via PaperLib's
`FunctorToTypes.isLocallyCartesianClosed`. -/
@[expose] noncomputable def functorToTypesLCCC (D : Type u) [Category.{v} D] :
    LCCC.{max w v u, max w v u + 1} :=
  @LCCC.ofIsLocallyCartesianClosed (D ⥤ Type (max w v u)) _ inferInstance
    (PaperLib.CategoryTheory.FunctorToTypes.chosenPullbacks.{w, v, u} D)
    (PaperLib.CategoryTheory.FunctorToTypes.isLocallyCartesianClosed.{w, v, u} D)

/-- Canonical equivalence `Type u ≌ Discrete PUnit ⥤ Type u`. -/
@[expose] def typeEquivPUnitFunctor : Type u ≌ Discrete PUnit.{1} ⥤ Type u where
  functor := Functor.const (Discrete PUnit.{1})
  inverse := (evaluation (Discrete PUnit.{1}) (Type u)).obj ⟨PUnit.unit⟩
  unitIso := Iso.refl _
  counitIso := NatIso.ofComponents
    (fun F ↦ NatIso.ofComponents (fun ⟨PUnit.unit⟩ ↦ Iso.refl _)
      (fun {x y} h ↦ by
        obtain ⟨⟨⟩⟩ := x; obtain ⟨⟨⟩⟩ := y
        have hh : h = 𝟙 _ := Subsingleton.elim _ _
        subst hh; simp))
    (fun _ ↦ by ext ⟨⟨⟩⟩; simp)
  functor_unitIso_comp _ := by ext ⟨⟨⟩⟩; simp

/-- Bundled LCCC on `Type u`, transported from `Discrete PUnit ⥤ Type u` via `lcccOfEquiv`. -/
@[expose] noncomputable def typeLCCC : LCCC.{u, u + 1} :=
  letI : ChosenPullbacks (Type u) := fun {_ _} f ↦ ChosenPullbacksAlong.ofHasPullbacksAlong f
  lcccOfEquiv (functorToTypesLCCC.{u, 0, 0} (Discrete PUnit.{1})) typeEquivPUnitFunctor.{u}

/-- Bundled LCCC on the two-element Boolean algebra `Bool` via PaperLib's
`isLocallyCartesianClosed_bool`. -/
@[expose] noncomputable def boolLCCC : LCCC.{0, 0} :=
  letI : ChosenPullbacks Bool := PaperLib.CategoryTheory.SemilatticeInf.chosenPullbacks Bool
  haveI : HasTerminal Bool :=
    (IsTerminal.ofUniqueHom (fun _ ↦ homOfLE le_top) (fun _ _ ↦ Subsingleton.elim _ _)).hasTerminal
  haveI : HasPullbacks Bool := inferInstance
  haveI : HasFiniteLimits Bool := hasFiniteLimits_of_hasTerminal_and_pullbacks
  LCCC.ofIsLocallyCartesianClosed Bool PaperLib.CategoryTheory.isLocallyCartesianClosed_bool

/-- Bundled LCCC on `Discrete Bool ⥤ Type u` (sets over `Bool`, i.e., `Set × Set`). -/
@[expose] noncomputable def setOverBoolLCCC : LCCC.{u, u + 1} :=
  functorToTypesLCCC.{u, 0, 0} (Discrete Bool)

end ConcreteModels

/-! ### Non-Well-Pointedness Witness in `internalLang setOverBoolLCCC` -/

section NonWellPointedWitness

/-- Presheaf over `Discrete Bool` with `PUnit` at `true` and `PEmpty` at `false`. -/
@[expose] def nonWPPresheafA : Discrete Bool ⥤ Type u :=
  Discrete.functor fun b ↦ match b with
    | true => PUnit.{u + 1}
    | false => PEmpty.{u + 1}

/-- Presheaf over `Discrete Bool` with `ULift Bool` at `true` and `PUnit` at `false`. -/
@[expose] def nonWPPresheafB : Discrete Bool ⥤ Type u :=
  Discrete.functor fun b ↦ match b with
    | true => ULift.{u} Bool
    | false => PUnit.{u + 1}

/-- First morphism `nonWPPresheafA ⟶ nonWPPresheafB` (selects `true` on the `true` fiber). -/
@[expose] def nonWPMorTrue : nonWPPresheafA.{u} ⟶ nonWPPresheafB.{u} :=
  Discrete.natTrans fun ⟨b⟩ ↦ match b with
    | true => TypeCat.ofHom (fun _ ↦ ULift.up true)
    | false => TypeCat.ofHom PEmpty.elim

/-- Second morphism `nonWPPresheafA ⟶ nonWPPresheafB` (selects `false` on the `true` fiber). -/
@[expose] def nonWPMorFalse : nonWPPresheafA.{u} ⟶ nonWPPresheafB.{u} :=
  Discrete.natTrans fun ⟨b⟩ ↦ match b with
    | true => TypeCat.ofHom (fun _ ↦ ULift.up false)
    | false => TypeCat.ofHom PEmpty.elim

/-- `nonWPMorTrue` and `nonWPMorFalse` differ on the `true` fiber. -/
theorem nonWPMor_ne : nonWPMorTrue.{u} ≠ nonWPMorFalse.{u} := by
  intro h
  have happ := congrArg (fun α : nonWPPresheafA.{u} ⟶ nonWPPresheafB.{u} ↦
    (α.app ⟨true⟩ PUnit.unit).down) h
  cases happ

/-- Closed type `A` in `internalLang setOverBoolLCCC` that represents `nonWPPresheafA`. -/
@[expose] noncomputable def nonWPClosedA :
    (internalLang setOverBoolLCCC.{u}).cwf.Ty (internalLang setOverBoolLCCC.{u}).cwf.emptyCtx :=
  (internalLang setOverBoolLCCC.{u}).demTy nonWPPresheafA.{u}

/-- Closed type `B` in `internalLang setOverBoolLCCC` that represents `nonWPPresheafB`. -/
@[expose] noncomputable def nonWPClosedB :
    (internalLang setOverBoolLCCC.{u}).cwf.Ty (internalLang setOverBoolLCCC.{u}).cwf.emptyCtx :=
  (internalLang setOverBoolLCCC.{u}).demTy nonWPPresheafB.{u}

/-- First closed arrow term `Tm 1 (arr A B)` in `internalLang setOverBoolLCCC`. -/
@[expose] noncomputable def nonWPArrTrue :
    (internalLang setOverBoolLCCC.{u}).cwf.Tm (internalLang setOverBoolLCCC.{u}).cwf.emptyCtx
      ((internalLang setOverBoolLCCC.{u}).arr nonWPClosedA.{u} nonWPClosedB.{u}) :=
  let M := internalLang setOverBoolLCCC.{u}
  M.ofExtHom ((M.demIso nonWPPresheafA).inv ≫ nonWPMorTrue ≫ (M.demIso nonWPPresheafB).hom)
    (M.cwf.isTerminalEmptyCtx.hom_ext _ _)

/-- Second closed arrow term `Tm 1 (arr A B)` in `internalLang setOverBoolLCCC`. -/
@[expose] noncomputable def nonWPArrFalse :
    (internalLang setOverBoolLCCC.{u}).cwf.Tm (internalLang setOverBoolLCCC.{u}).cwf.emptyCtx
      ((internalLang setOverBoolLCCC.{u}).arr nonWPClosedA.{u} nonWPClosedB.{u}) :=
  let M := internalLang setOverBoolLCCC.{u}
  M.ofExtHom ((M.demIso nonWPPresheafA).inv ≫ nonWPMorFalse ≫ (M.demIso nonWPPresheafB).hom)
    (M.cwf.isTerminalEmptyCtx.hom_ext _ _)

/-- The closed type `nonWPClosedA` has no closed terms because its `false` fiber is empty. -/
theorem nonWPClosedA_tm_isEmpty :
    IsEmpty ((internalLang setOverBoolLCCC.{u}).cwf.Tm
      (internalLang setOverBoolLCCC.{u}).cwf.emptyCtx nonWPClosedA.{u}) :=
  ⟨fun t ↦ by
    let M := internalLang setOverBoolLCCC.{u}
    let K : Discrete Bool ⥤ Type u := (Functor.const (Discrete Bool)).obj PUnit.{u + 1}
    let u₀ : K ⟶ M.cwf.emptyCtx := M.cwf.isTerminalEmptyCtx.from K
    let φ : K ⟶ nonWPPresheafA.{u} := u₀ ≫ M.cwf.secSub t ≫ (M.demIso nonWPPresheafA).inv
    exact PEmpty.elim (φ.app ⟨false⟩ PUnit.unit)⟩

/-- `nonWPArrTrue` and `nonWPArrFalse` are distinct closed arrow terms. -/
theorem nonWPArr_ne : nonWPArrTrue.{u} ≠ nonWPArrFalse.{u} := by
  intro h
  let M := internalLang setOverBoolLCCC.{u}
  let xA : setOverBoolLCCC.{u}.Obj := nonWPPresheafA.{u}
  let xB : setOverBoolLCCC.{u}.Obj := nonWPPresheafB.{u}
  let eA : xA ≅ M.cwf.extObj M.cwf.emptyCtx (M.demTy xA) := M.demIso xA
  let eB : xB ≅ M.cwf.extObj M.cwf.emptyCtx (M.demTy xB) := M.demIso xB
  let mT : xA ⟶ xB := nonWPMorTrue.{u}
  let mF : xA ⟶ xB := nonWPMorFalse.{u}
  have hExt : eA.inv ≫ mT ≫ eB.hom = eA.inv ≫ mF ≫ eB.hom := by
    have h0 := congrArg M.toExtHom h
    dsimp only [nonWPArrTrue, nonWPArrFalse] at h0
    rw [M.toExtHom_ofExtHom, M.toExtHom_ofExtHom] at h0
    exact h0
  have h1 : mT = mF := by
    have h2 : eA.hom ≫ (eA.inv ≫ mT ≫ eB.hom) ≫ eB.inv =
        eA.hom ≫ (eA.inv ≫ mF ≫ eB.hom) ≫ eB.inv := congrArg (fun k ↦ eA.hom ≫ k ≫ eB.inv) hExt
    rwa [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc,
      Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc] at h2
  exact nonWPMor_ne h1

/-- Non-well-pointedness witness: `M := internalLang setOverBoolLCCC` contains closed types
`A, B` with no closed terms of `A` yet two distinct closed arrow terms of `M.arr A B`. -/
theorem internalLang_setOverBool_not_wellPointed :
    let M := internalLang setOverBoolLCCC.{u}
    ∃ A B : M.cwf.Ty M.cwf.emptyCtx,
      IsEmpty (M.cwf.Tm M.cwf.emptyCtx A) ∧
      ∃ f g : M.cwf.Tm M.cwf.emptyCtx (M.arr A B), f ≠ g :=
  ⟨nonWPClosedA.{u}, nonWPClosedB.{u}, nonWPClosedA_tm_isEmpty.{u},
    nonWPArrTrue.{u}, nonWPArrFalse.{u}, nonWPArr_ne.{u}⟩

/-- Corollary: `Tm 1 (arr A B)` is not in bijection with `Tm 1 A → Tm 1 B` in
`internalLang setOverBoolLCCC`, since the meta-level function space has one element. -/
theorem internalLang_setOverBool_arr_not_equiv_fun :
    let M := internalLang setOverBoolLCCC.{u}
    ∃ A B : M.cwf.Ty M.cwf.emptyCtx,
      IsEmpty (M.cwf.Tm M.cwf.emptyCtx (M.arr A B) ≃
        (M.cwf.Tm M.cwf.emptyCtx A → M.cwf.Tm M.cwf.emptyCtx B)) :=
  ⟨nonWPClosedA.{u}, nonWPClosedB.{u}, ⟨fun e ↦ by
    have : IsEmpty ((internalLang setOverBoolLCCC.{u}).cwf.Tm
        (internalLang setOverBoolLCCC.{u}).cwf.emptyCtx nonWPClosedA.{u}) :=
      nonWPClosedA_tm_isEmpty.{u}
    exact nonWPArr_ne.{u} (e.injective (Subsingleton.elim _ _))⟩⟩

/-- Non-vacuity check: Theorems 5.4.1 and 5.4.2 instantiate on `boolLCCC`, `typeLCCC`, and the
non-well-pointed model `setOverBoolLCCC`. -/
theorem seely_nonvacuity_models :
    Nonempty (LCCEquiv (cmLCCC (internalLang boolLCCC)) boolLCCC) ∧
    Nonempty (LCCEquiv (cmLCCC (internalLang typeLCCC.{u})) typeLCCC.{u}) ∧
    Nonempty (LCCEquiv (cmLCCC (internalLang setOverBoolLCCC.{u})) setOverBoolLCCC.{u}) ∧
    Nonempty (DemExtCwFEquiv (internalLang setOverBoolLCCC.{u})
      (internalLang (cmLCCC (internalLang setOverBoolLCCC.{u})))) ∧
    Nonempty (InterpCat (internalLang setOverBoolLCCC.{u}) typeLCCC.{u} ≌
      InterpCat (internalLang (cmLCCC (internalLang setOverBoolLCCC.{u}))) typeLCCC.{u}) :=
  ⟨⟨thm541 boolLCCC⟩, ⟨thm541 typeLCCC.{u}⟩, ⟨thm541 setOverBoolLCCC.{u}⟩,
    ⟨thm542CwFEquiv (internalLang setOverBoolLCCC.{u})⟩,
    ⟨thm542IntEquiv (internalLang setOverBoolLCCC.{u}) typeLCCC.{u}⟩⟩

end NonWellPointedWitness

end Papers.bonilla_nadal_2021
