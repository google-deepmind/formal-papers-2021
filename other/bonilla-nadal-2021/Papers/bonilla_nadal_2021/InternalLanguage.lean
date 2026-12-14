/-
Copyright (c) 2026 Pedro Bonilla Nadal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Papers.bonilla_nadal_2021.LCCC
public import Papers.bonilla_nadal_2021.MLTT

/-!
# Hofmann's Right-Adjoint Splitting and Internal Language `M(C)` of an Arbitrary LCCC

This module constructs the internal democratic extensional Martin-Löf type theory
`internalLang C : DemExtCwF C.Obj` (Definition 5.4.6, Proposition 5.4.4) for an **arbitrary**
Mathlib locally Cartesian closed category `C : LCCC.{v, u}` via Hofmann's right-adjoint
splitting (Hofmann 1995; Clairambault–Dybjer 2014).

Contexts are objects of `C`, substitutions are morphisms of `C`, types are coherent
pullback-stable families (`SplitTy C Γ`), and terms are sections (`SplitTm C Γ A`). Type
substitution is strictly functorial, and `1`, `Σ`, `Π`, extensional `I`, and democracy are
strictly stable under substitution.

## Main definitions

* `SplitTy`, `SplitTm`, `splitCwF`: Hofmann-split types, terms, and `CategoryWithFamilies C.Obj`.
* `splitUnitTy`, `splitSigmaTy`, `splitPiTy`, `splitIdTy`, `splitOfOver`: strict type formers.
* `internalLang`: Proposition 5.4.4 (`DemExtCwF C.Obj` for any `C : LCCC`).
* `splitFiberEquivOver`, `internalLangClosedEquiv`: Hofmann evaluation equivalences
  `FiberCat (internalLang C) Γ ≌ Over Γ` and `ClosedObj (internalLang C) ≌ C.Obj`.

## References

* P. Bonilla Nadal, *Dependent Typing through Closed Cartesian Categories*, Master's Thesis,
  UAM, 2021, Chapter 5, §5.4 (Definition 5.4.6, Proposition 5.4.4).
* R. A. G. Seely, *Locally cartesian closed categories and type theory*,
  Math. Proc. Cambridge Philos. Soc. **95** (1984), 33–48.
* M. Hofmann, *On the interpretation of type theory in locally cartesian closed categories*,
  CSL '94, LNCS **933**, Springer, 1995, pp. 427–441.
* P. Clairambault and P. Dybjer, *The biequivalence of locally cartesian closed categories and
  Martin-Löf type theories*, Math. Struct. Comput. Sci. **24** (2014), no. 6, e240606.
-/

public section

universe v u

namespace Papers.bonilla_nadal_2021

open CategoryTheory CategoryTheory.Category PaperLib.CategoryTheory
open ChosenPullbacksAlong (pullbackObj fst snd condition lift lift_fst lift_snd lift_fst_assoc
  lift_snd_assoc hom_ext mapPullbackAdj)
open ExponentiableMorphism (ev ev_def pushforwardCurry pushforwardUncurry
  pushforward_uncurry_curry pushforward_curry_uncurry pullbackPushforwardAdj)

/-! ## Chosen-Pullback Beck–Chevalley Isomorphism -/

section ChosenPullbackBC
variable {C : Type u} [Category.{v} C]
@[reassoc (attr := simp)] lemma chosenPullback_map_left_fst {X Y : C} (f : X ⟶ Y)
    [ChosenPullbacksAlong f] {U V : Over Y} (g : U ⟶ V) :
    ((ChosenPullbacksAlong.pullback f).map g).left ≫ fst V.hom f = fst U.hom f ≫ g.left :=
  congrArg Over.Hom.left ((mapPullbackAdj f).counit.naturality g)
@[reassoc (attr := simp)] lemma chosenPullback_map_left_snd {X Y : C} (f : X ⟶ Y)
    [ChosenPullbacksAlong f] {U V : Over Y} (g : U ⟶ V) :
    ((ChosenPullbacksAlong.pullback f).map g).left ≫ snd V.hom f = snd U.hom f :=
  Over.w ((ChosenPullbacksAlong.pullback f).map g)

/-- Canonical isomorphism `X ≅ pullbackObj f (𝟙 Γ)` for `f : X ⟶ Γ`. -/
@[expose] def pullbackIdIso {X Γ : C} (f : X ⟶ Γ) [ChosenPullbacksAlong (𝟙 Γ)] :
    X ≅ pullbackObj f (𝟙 Γ) where
  hom := lift (𝟙 X) f (by simp); inv := fst f (𝟙 Γ)
  hom_inv_id := lift_fst _ _ _
  inv_hom_id := hom_ext f (𝟙 Γ) (by simp) (by simpa using condition (f := f) (g := 𝟙 Γ))

section BCObj
variable {W X Y Z : C} {t : W ⟶ X} {l : W ⟶ Y} {r : X ⟶ Z} {b : Y ⟶ Z}
  [ChosenPullbacksAlong t] [ChosenPullbacksAlong b]

/-- Direct Beck–Chevalley isomorphism for chosen pullbacks across `h : IsPullback t l r b`. -/
@[expose] noncomputable def chosenPullbackBCObj (h : IsPullback t l r b) :
    ∀ U : Over X, (Over.map l).obj ((ChosenPullbacksAlong.pullback t).obj U) ≅
      (ChosenPullbacksAlong.pullback b).obj ((Over.map r).obj U)
  | ⟨_, ⟨⟨⟩⟩, u⟩ => Over.isoMk
      { hom := lift (fst u t) (snd u t ≫ l)
          (by change _ ≫ u ≫ r = _; rw [assoc, ← h.w, ← assoc, condition, assoc])
        inv := lift (fst (u ≫ r) b)
          (h.lift (fst (u ≫ r) b ≫ u) (snd (u ≫ r) b) (by rw [assoc, condition]))
          (by rw [h.lift_fst])
        hom_inv_id := hom_ext u t (by simp) (h.hom_ext (by simp [condition]) (by simp))
        inv_hom_id := hom_ext (u ≫ r) b (by simp) (by simp) }
      (by dsimp [Over.map]; exact lift_snd _ _ _)
@[reassoc (attr := simp)] lemma chosenPullbackBCObj_hom_left_fst (h : IsPullback t l r b)
    (U : Over X) : (chosenPullbackBCObj h U).hom.left ≫ fst (U.hom ≫ r) b = fst U.hom t := by
  rcases U with ⟨_, ⟨⟨⟩⟩, u⟩; simp [chosenPullbackBCObj]
@[reassoc (attr := simp)] lemma chosenPullbackBCObj_hom_left_snd (h : IsPullback t l r b)
    (U : Over X) : (chosenPullbackBCObj h U).hom.left ≫ snd (U.hom ≫ r) b = snd U.hom t ≫ l := by
  rcases U with ⟨_, ⟨⟨⟩⟩, u⟩; simp [chosenPullbackBCObj]
@[reassoc (attr := simp)] lemma chosenPullbackBCObj_inv_left_fst (h : IsPullback t l r b)
    (U : Over X) : (chosenPullbackBCObj h U).inv.left ≫ fst U.hom t = fst (U.hom ≫ r) b := by
  rcases U with ⟨_, ⟨⟨⟩⟩, u⟩; simp [chosenPullbackBCObj]
@[reassoc (attr := simp)] lemma chosenPullbackBCObj_inv_left_snd_comp_t (h : IsPullback t l r b)
    (U : Over X) :
    (chosenPullbackBCObj h U).inv.left ≫ snd U.hom t ≫ t = fst (U.hom ≫ r) b ≫ U.hom := by
  rcases U with ⟨_, ⟨⟨⟩⟩, u⟩; simp [chosenPullbackBCObj, ← assoc]
@[reassoc (attr := simp)] lemma chosenPullbackBCObj_inv_left_snd_comp_l (h : IsPullback t l r b)
    (U : Over X) : (chosenPullbackBCObj h U).inv.left ≫ snd U.hom t ≫ l = snd (U.hom ≫ r) b := by
  rcases U with ⟨_, ⟨⟨⟩⟩, u⟩; simp [chosenPullbackBCObj, ← assoc]
lemma chosenPullbackBCObj_inv_naturality (h : IsPullback t l r b) {U V : Over X} (k : U ⟶ V) :
    (ChosenPullbacksAlong.pullback b).map ((Over.map r).map k) ≫ (chosenPullbackBCObj h V).inv =
      (chosenPullbackBCObj h U).inv ≫
        (Over.map l).map ((ChosenPullbacksAlong.pullback t).map k) := by
  ext
  have hf₁ := chosenPullback_map_left_fst b ((Over.map r).map k)
  have hs₁ := chosenPullback_map_left_snd b ((Over.map r).map k)
  have hf₂ := chosenPullback_map_left_fst t k; have hs₂ := chosenPullback_map_left_snd t k
  dsimp only [Over.map_obj_hom, Over.map_map_left] at hf₁ hs₁ hf₂ hs₂
  apply hom_ext V.hom t
  · simp only [Over.comp_left, Over.map_map_left, assoc, chosenPullbackBCObj_inv_left_fst,
      hf₁, hf₂, chosenPullbackBCObj_inv_left_fst_assoc]
  · apply h.hom_ext
    · simp only [Over.comp_left, Over.map_map_left, assoc, chosenPullbackBCObj_inv_left_snd_comp_t,
        reassoc_of% hf₁, Over.w, reassoc_of% hs₂]
    · simp only [Over.comp_left, Over.map_map_left, assoc, chosenPullbackBCObj_inv_left_snd_comp_l,
        hs₁, reassoc_of% hs₂]
lemma chosenPullbackBCObj_hom_naturality (h : IsPullback t l r b) {U V : Over X} (k : U ⟶ V) :
    (Over.map l).map ((ChosenPullbacksAlong.pullback t).map k) ≫ (chosenPullbackBCObj h V).hom =
      (chosenPullbackBCObj h U).hom ≫
        (ChosenPullbacksAlong.pullback b).map ((Over.map r).map k) :=
  (Iso.eq_comp_inv _).mp (by
    rw [assoc, chosenPullbackBCObj_inv_naturality h k, Iso.hom_inv_id_assoc])
end BCObj
end ChosenPullbackBC
/-! ## Hofmann's Right-Adjoint Splitting: `SplitTy` and `SplitTm` -/

/-- A Hofmann-split semantic type in context `Γ : C.Obj` for an arbitrary `C : LCCC`:
a strictly coherent family of display morphisms `proj σ : obj σ ⟶ Δ` for all `σ : Δ ⟶ Γ`
equipped with pullback transition maps `mor δ σ : obj (δ ≫ σ) ⟶ obj σ`. -/
structure SplitTy (C : LCCC.{v, u}) (Γ : C.Obj) : Type (max u v) where
  /-- Total object `A(σ)` over `Δ` for each substitution `σ : Δ ⟶ Γ`. -/
  obj : ∀ {Δ : C.Obj}, (Δ ⟶ Γ) → C.Obj
  /-- Display projection `A(σ) ⟶ Δ`. -/
  proj : ∀ {Δ : C.Obj} (σ : Δ ⟶ Γ), obj σ ⟶ Δ
  /-- Coherent pullback transition map `A(δ ≫ σ) ⟶ A(σ)`. -/
  mor : ∀ {Θ Δ : C.Obj} (δ : Θ ⟶ Δ) (σ : Δ ⟶ Γ), obj (δ ≫ σ) ⟶ obj σ
  /-- Each transition square is a pullback in `C.Obj`. -/
  isPullback : ∀ {Θ Δ : C.Obj} (δ : Θ ⟶ Δ) (σ : Δ ⟶ Γ),
    IsPullback (proj (δ ≫ σ)) (mor δ σ) δ (proj σ)
  /-- Strict identity coherence for transition maps. -/
  mor_id : ∀ {Δ : C.Obj} (σ : Δ ⟶ Γ), mor (𝟙 Δ) σ = eqToHom (congrArg obj (id_comp σ))
  /-- Strict composition coherence for transition maps. -/
  mor_comp : ∀ {Ξ Θ Δ : C.Obj} (θ : Ξ ⟶ Θ) (δ : Θ ⟶ Δ) (σ : Δ ⟶ Γ),
    mor (θ ≫ δ) σ = eqToHom (congrArg obj (assoc θ δ σ)) ≫ mor θ (δ ≫ σ) ≫ mor δ σ

namespace SplitTy
variable {C : LCCC.{v, u}}
@[reassoc] lemma w {Γ Θ Δ : C.Obj} (A : SplitTy C Γ) (δ : Θ ⟶ Δ) (σ : Δ ⟶ Γ) :
    A.proj (δ ≫ σ) ≫ δ = A.mor δ σ ≫ A.proj σ := (A.isPullback δ σ).w
@[reassoc (attr := simp)] lemma eqToHom_proj {Γ Δ : C.Obj} (A : SplitTy C Γ) {σ₁ σ₂ : Δ ⟶ Γ}
    (h : σ₁ = σ₂) : eqToHom (congrArg A.obj h) ≫ A.proj σ₂ = A.proj σ₁ := by subst h; simp
lemma eqToHom_mor {Γ Θ Δ : C.Obj} (A : SplitTy C Γ) {δ₁ δ₂ : Θ ⟶ Δ} {σ₁ σ₂ : Δ ⟶ Γ}
    (hδ : δ₁ = δ₂) (hσ : σ₁ = σ₂) :
    eqToHom (congrArg A.obj (by rw [hδ, hσ])) ≫ A.mor δ₂ σ₂ =
      A.mor δ₁ σ₁ ≫ eqToHom (congrArg A.obj hσ) := by subst hδ hσ; simp
lemma mor_comp_eqToHom_mid {Γ Ξ Θ : C.Obj} (A : SplitTy C Γ) {α₁ α₂ : Θ ⟶ Γ} (hα : α₁ = α₂)
    (θ : Ξ ⟶ Θ) {Z : C.Obj} (f : A.obj α₂ ⟶ Z) {X : C.Obj}
    (h₁ : X = A.obj (θ ≫ α₂)) (h₂ : X = A.obj (θ ≫ α₁)) :
    eqToHom h₁ ≫ A.mor θ α₂ ≫ f =
      eqToHom h₂ ≫ A.mor θ α₁ ≫ eqToHom (congrArg A.obj hα) ≫ f := by subst hα h₁; simp
lemma mor_congr_left {Γ Θ Δ : C.Obj} (A : SplitTy C Γ) {δ₁ δ₂ : Θ ⟶ Δ} (hδ : δ₁ = δ₂)
    (σ : Δ ⟶ Γ) : A.mor δ₁ σ = eqToHom (congrArg A.obj (by rw [hδ])) ≫ A.mor δ₂ σ := by
  subst hδ; simp
lemma mor_eqToHom {Γ Θ Δ : C.Obj} (A : SplitTy C Γ) (h : Θ = Δ) (σ : Δ ⟶ Γ) :
    A.mor (eqToHom h) σ = eqToHom (by subst h; exact congrArg A.obj (id_comp σ)) := by
  subst h; simpa using A.mor_id σ
lemma mor_eqToHom_comp {Γ Ξ Θ Δ : C.Obj} (A : SplitTy C Γ) (h : Ξ = Θ) (δ : Θ ⟶ Δ) (σ : Δ ⟶ Γ) :
    A.mor (eqToHom h ≫ δ) σ =
      eqToHom (by subst h; exact congrArg A.obj (by simp)) ≫ A.mor δ σ := by
  subst h; simp only [eqToHom_refl]; exact A.mor_congr_left (id_comp δ) σ

/-- Extensionality for `SplitTy C Γ` expressed via `eqToHom`. -/
lemma ext {Γ : C.Obj} {A B : SplitTy C Γ}
    (hobj : ∀ {Δ : C.Obj} (σ : Δ ⟶ Γ), A.obj σ = B.obj σ)
    (hproj : ∀ {Δ : C.Obj} (σ : Δ ⟶ Γ), eqToHom (hobj σ).symm ≫ A.proj σ = B.proj σ)
    (hmor : ∀ {Θ Δ : C.Obj} (δ : Θ ⟶ Δ) (σ : Δ ⟶ Γ),
      A.mor δ σ ≫ eqToHom (hobj σ) = eqToHom (hobj (δ ≫ σ)) ≫ B.mor δ σ) : A = B := by
  have hfun : @SplitTy.obj C Γ A = @SplitTy.obj C Γ B := by funext Δ σ; exact hobj σ
  cases A; cases B; dsimp only at hfun; subst hfun; rename_i obj p₁ m₁ _ _ _ p₂ m₂ _ _ _
  have hp : @p₁ = @p₂ := by funext Δ σ; simpa using hproj σ
  have hm : @m₁ = @m₂ := by funext Θ Δ δ σ; simpa using hmor δ σ
  subst hp hm; rfl

/-- Canonical pullback morphism `A(σ) ⟶ A(𝟙 Γ)` into the top fiber of `A`. -/
@[expose] def toTop {Γ Δ : C.Obj} (A : SplitTy C Γ) (σ : Δ ⟶ Γ) : A.obj σ ⟶ A.obj (𝟙 Γ) :=
  eqToHom (congrArg A.obj (comp_id σ).symm) ≫ A.mor σ (𝟙 Γ)
@[reassoc] lemma toTop_proj {Γ Δ : C.Obj} (A : SplitTy C Γ) (σ : Δ ⟶ Γ) :
    A.toTop σ ≫ A.proj (𝟙 Γ) = A.proj σ ≫ σ := by
  dsimp [toTop]; rw [assoc, ← A.w σ (𝟙 Γ), A.eqToHom_proj_assoc (comp_id σ).symm]
lemma isPullback_toTop {Γ Δ : C.Obj} (A : SplitTy C Γ) (σ : Δ ⟶ Γ) :
    IsPullback (A.proj σ) (A.toTop σ) σ (A.proj (𝟙 Γ)) :=
  IsPullback.of_iso' (A.isPullback σ (𝟙 Γ)) (eqToIso (congrArg A.obj (comp_id σ).symm))
    (Iso.refl Δ) (Iso.refl (A.obj (𝟙 Γ))) (Iso.refl Γ)
    (by simp [A.eqToHom_proj]) (by simp [toTop]) (by simp) (by simp)
@[simp] lemma toTop_id {Γ : C.Obj} (A : SplitTy C Γ) : A.toTop (𝟙 Γ) = 𝟙 (A.obj (𝟙 Γ)) := by
  dsimp [toTop]; rw [A.mor_id, eqToHom_trans, eqToHom_refl]
@[reassoc (attr := simp)] lemma eqToHom_toTop {Γ Δ : C.Obj} (A : SplitTy C Γ) {σ₁ σ₂ : Δ ⟶ Γ}
    (h : σ₁ = σ₂) : eqToHom (congrArg A.obj h) ≫ A.toTop σ₂ = A.toTop σ₁ := by subst h; simp
@[reassoc (attr := simp)] lemma mor_comp_toTop {Γ Θ Δ : C.Obj} (A : SplitTy C Γ) (δ : Θ ⟶ Δ)
    (σ : Δ ⟶ Γ) : A.mor δ σ ≫ A.toTop σ = A.toTop (δ ≫ σ) := by
  dsimp [toTop]
  rw [← assoc (A.mor δ σ), ← A.eqToHom_mor (δ₁ := δ) (δ₂ := δ) rfl (comp_id σ).symm, assoc,
    A.mor_comp δ σ (𝟙 Γ), eqToHom_trans_assoc]

/-- Strict substitution `A[γ]` of a split type `A : SplitTy C Γ` along `γ : Δ ⟶ Γ`. -/
@[expose] def subst {Γ Δ : C.Obj} (A : SplitTy C Γ) (γ : Δ ⟶ Γ) : SplitTy C Δ where
  obj σ := A.obj (σ ≫ γ); proj σ := A.proj (σ ≫ γ)
  mor δ σ := eqToHom (congrArg A.obj (assoc δ σ γ)) ≫ A.mor δ (σ ≫ γ)
  isPullback δ σ := IsPullback.of_iso' (A.isPullback δ (σ ≫ γ))
    (eqToIso (congrArg A.obj (assoc δ σ γ))) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [A.eqToHom_proj]) (by simp) (by simp) (by simp)
  mor_id σ := by rw [A.mor_id, eqToHom_trans]
  mor_comp θ δ σ := by
    rw [A.mor_comp θ δ (σ ≫ γ), eqToHom_trans_assoc]
    simpa only [assoc, eqToHom_trans_assoc] using
      A.mor_comp_eqToHom_mid (assoc δ σ γ) θ (A.mor δ (σ ≫ γ))
        (congrArg A.obj (by simp [assoc])) (congrArg A.obj (by simp [assoc]))

/-- Strict identity law for split type substitution. -/
lemma subst_id {Γ : C.Obj} (A : SplitTy C Γ) : A.subst (𝟙 Γ) = A :=
  SplitTy.ext (fun σ ↦ congrArg A.obj (comp_id σ)) (fun σ ↦ A.eqToHom_proj (comp_id σ).symm)
    fun δ σ ↦ by
      dsimp [subst]; rw [assoc (eqToHom _), ← A.eqToHom_mor rfl (comp_id σ), eqToHom_trans_assoc]

/-- Strict composition law for split type substitution. -/
lemma subst_comp {Θ Δ Γ : C.Obj} (A : SplitTy C Γ) (δ : Θ ⟶ Δ) (γ : Δ ⟶ Γ) :
    A.subst (δ ≫ γ) = (A.subst γ).subst δ :=
  SplitTy.ext (fun σ ↦ congrArg A.obj (assoc σ δ γ).symm)
    (fun σ ↦ A.eqToHom_proj (assoc σ δ γ)) fun θ σ ↦ by
      dsimp [subst]; simp only [assoc]; rw [← A.eqToHom_mor rfl (assoc σ δ γ).symm]
      change eqToHom (congrArg A.obj (assoc θ σ (δ ≫ γ))) ≫
          eqToHom (congrArg A.obj (by rw [assoc])) ≫ A.mor θ ((σ ≫ δ) ≫ γ) =
        eqToHom (congrArg A.obj (assoc (θ ≫ σ) δ γ).symm) ≫
          eqToHom (congrArg A.obj (congrArg (· ≫ γ) (assoc θ σ δ))) ≫
          eqToHom (congrArg A.obj (assoc θ (σ ≫ δ) γ)) ≫ A.mor θ ((σ ≫ δ) ≫ γ)
      rw [eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_trans_assoc]

/-- Context-lifting morphism `(A.subst γ).obj (𝟙 Δ) ⟶ A.obj (𝟙 Γ)` (`A.toTop (𝟙 Δ ≫ γ)`). -/
@[expose] def liftMor {Δ Γ : C.Obj} (A : SplitTy C Γ) (γ : Δ ⟶ Γ) :
    (A.subst γ).obj (𝟙 Δ) ⟶ A.obj (𝟙 Γ) := A.toTop (𝟙 Δ ≫ γ)
@[reassoc (attr := simp)] lemma subst_toTop {Θ Δ Γ : C.Obj} (A : SplitTy C Γ) (γ : Δ ⟶ Γ)
    (σ : Θ ⟶ Δ) : (A.subst γ).toTop σ ≫ A.liftMor γ = A.toTop (σ ≫ γ) := by
  change (eqToHom (congrArg A.obj (by rw [comp_id])) ≫
      eqToHom (congrArg A.obj (assoc σ (𝟙 Δ) γ)) ≫ A.mor σ (𝟙 Δ ≫ γ)) ≫
      A.toTop (𝟙 Δ ≫ γ) = A.toTop (σ ≫ γ)
  simp only [assoc, eqToHom_trans_assoc, A.mor_comp_toTop]; exact A.eqToHom_toTop (by simp)
end SplitTy
/-- A term of a Hofmann-split type `A : SplitTy C Γ` is a section of `A.proj (𝟙 Γ)`. -/
@[ext] structure SplitTm (C : LCCC.{v, u}) (Γ : C.Obj) (A : SplitTy C Γ) : Type v where
  /-- Underlying section morphism `Γ ⟶ A(𝟙 Γ)`. -/
  sec : Γ ⟶ A.obj (𝟙 Γ)
  /-- Section equation `sec ≫ A.proj (𝟙 Γ) = 𝟙 Γ`. -/
  sec_proj : sec ≫ A.proj (𝟙 Γ) = 𝟙 Γ

namespace SplitTm
variable {C : LCCC.{v, u}}
attribute [reassoc (attr := simp)] sec_proj

/-- Evaluate a term `t : SplitTm C Γ A` along any substitution `σ : Δ ⟶ Γ`. -/
@[expose] noncomputable def evalAt {Γ Δ : C.Obj} {A : SplitTy C Γ} (t : SplitTm C Γ A)
    (σ : Δ ⟶ Γ) : Δ ⟶ A.obj σ :=
  (A.isPullback_toTop σ).lift (𝟙 Δ) (σ ≫ t.sec) (by simp [assoc])
@[reassoc (attr := simp)] lemma evalAt_proj {Γ Δ : C.Obj} {A : SplitTy C Γ} (t : SplitTm C Γ A)
    (σ : Δ ⟶ Γ) : t.evalAt σ ≫ A.proj σ = 𝟙 Δ := (A.isPullback_toTop σ).lift_fst _ _ _
@[reassoc (attr := simp)] lemma evalAt_toTop {Γ Δ : C.Obj} {A : SplitTy C Γ} (t : SplitTm C Γ A)
    (σ : Δ ⟶ Γ) : t.evalAt σ ≫ A.toTop σ = σ ≫ t.sec := (A.isPullback_toTop σ).lift_snd _ _ _
@[simp] lemma evalAt_id {Γ : C.Obj} {A : SplitTy C Γ} (t : SplitTm C Γ A) :
    t.evalAt (𝟙 Γ) = t.sec :=
  (A.isPullback_toTop (𝟙 Γ)).hom_ext (by simp)
    (by rw [evalAt_toTop, SplitTy.toTop_id, id_comp, comp_id])
@[reassoc (attr := simp)] lemma evalAt_comp_mor {Γ Θ Δ : C.Obj} {A : SplitTy C Γ}
    (t : SplitTm C Γ A) (δ : Θ ⟶ Δ) (σ : Δ ⟶ Γ) :
    t.evalAt (δ ≫ σ) ≫ A.mor δ σ = δ ≫ t.evalAt σ :=
  (A.isPullback_toTop σ).hom_ext
    (by rw [assoc, ← A.w δ σ, evalAt_proj_assoc, assoc, evalAt_proj, comp_id]) (by simp [assoc])
lemma evalAt_eqToHom {Γ Δ : C.Obj} {A : SplitTy C Γ} (t : SplitTm C Γ A) {σ₁ σ₂ : Δ ⟶ Γ}
    (h : σ₁ = σ₂) : t.evalAt σ₁ ≫ eqToHom (congrArg A.obj h) = t.evalAt σ₂ := by subst h; simp

/-- Term substitution `t[γ] : SplitTm C Δ (A.subst γ)` along `γ : Δ ⟶ Γ`. -/
@[expose] noncomputable def subst {Γ Δ : C.Obj} {A : SplitTy C Γ} (t : SplitTm C Γ A)
    (γ : Δ ⟶ Γ) : SplitTm C Δ (A.subst γ) := ⟨t.evalAt (𝟙 Δ ≫ γ), t.evalAt_proj (𝟙 Δ ≫ γ)⟩
@[simp] lemma evalAt_subst {Θ Δ Γ : C.Obj} {A : SplitTy C Γ} (t : SplitTm C Γ A) (γ : Δ ⟶ Γ)
    (σ : Θ ⟶ Δ) : (t.subst γ).evalAt σ = t.evalAt (σ ≫ γ) :=
  (A.isPullback_toTop (σ ≫ γ)).hom_ext
    (((t.subst γ).evalAt_proj σ).trans (t.evalAt_proj (σ ≫ γ)).symm)
    ((congrArg ((t.subst γ).evalAt σ ≫ ·) (A.subst_toTop γ σ).symm).trans
      ((assoc _ _ _).symm.trans ((congrArg (· ≫ A.liftMor γ) ((t.subst γ).evalAt_toTop σ)).trans
        ((assoc _ _ _).trans ((congrArg (σ ≫ ·) (t.evalAt_toTop (𝟙 Δ ≫ γ))).trans
          (by rw [id_comp, ← assoc, t.evalAt_toTop]))))))

/-- Transporting a `SplitTm` across an equality of split types. -/
@[expose] def cast {Γ : C.Obj} {A B : SplitTy C Γ} (h : A = B) (t : SplitTm C Γ A) :
    SplitTm C Γ B := h ▸ t
lemma cast_sec {Γ : C.Obj} {A B : SplitTy C Γ} (h : A = B) (t : SplitTm C Γ A) :
    (t.cast h).sec = t.sec ≫ eqToHom (congrArg (fun X : SplitTy C Γ ↦ X.obj (𝟙 Γ)) h) := by
  subst h; simp [cast]
lemma eqToHom_ty_proj {Γ : C.Obj} {A B : SplitTy C Γ} (h : A = B) :
    eqToHom (congrArg (fun X : SplitTy C Γ ↦ X.obj (𝟙 Γ)) h) ≫ B.proj (𝟙 Γ) = A.proj (𝟙 Γ) := by
  subst h; simp
lemma subst_id {Γ : C.Obj} {A : SplitTy C Γ} (t : SplitTm C Γ A) :
    (t.subst (𝟙 Γ)).cast A.subst_id = t := by
  ext; rw [cast_sec]
  change t.evalAt (𝟙 Γ ≫ 𝟙 Γ) ≫ eqToHom (congrArg A.obj (comp_id (𝟙 Γ))) = t.sec
  rw [t.evalAt_eqToHom (comp_id (𝟙 Γ)), t.evalAt_id]
lemma subst_comp {Θ Δ Γ : C.Obj} {A : SplitTy C Γ} (t : SplitTm C Γ A) (δ : Θ ⟶ Δ) (γ : Δ ⟶ Γ) :
    (t.subst (δ ≫ γ)).cast (A.subst_comp δ γ) = (t.subst γ).subst δ := by
  ext; rw [cast_sec]
  change t.evalAt (𝟙 Θ ≫ δ ≫ γ) ≫ eqToHom (congrArg A.obj (assoc (𝟙 Θ) δ γ).symm) =
    (t.subst γ).evalAt (𝟙 Θ ≫ δ)
  rw [t.evalAt_eqToHom (assoc (𝟙 Θ) δ γ).symm, evalAt_subst]
end SplitTm
/-! ## Category with Families `splitCwF C` via `CategoryWithFamilies.ofDybjer` -/

section SplitCwF
variable (C : LCCC.{v, u})
/-- Presheaf of Hofmann-split types `Γ ↦ SplitTy C Γ` on `C.Obj`. -/
@[expose] def splitTyPresheaf : C.Objᵒᵖ ⥤ Type (max u v) where
  obj Γ := SplitTy C Γ.unop; map γ := ↾fun A ↦ A.subst γ.unop
  map_id _ := by ext A; exact A.subst_id
  map_comp _ _ := by ext A; exact A.subst_comp _ _

/-- Covariant functor of Hofmann-split terms `(Γ, A) ↦ SplitTm C Γ A`. -/
@[expose] noncomputable def splitTmFunctor : (splitTyPresheaf C).Elements ⥤ Type v where
  obj ΓA := SplitTm C ΓA.obj.unop ΓA.val
  map φ := ↾fun t ↦ (t.subst φ.hom.unop).cast φ.map_val
  map_id _ := by ext t; exact congrArg SplitTm.sec t.subst_id
  map_comp φ ψ := by
    have aux : ∀ {Γ Δ Θ : C.Obj} {A : SplitTy C Γ} {B : SplitTy C Δ} {D : SplitTy C Θ}
        (f : Δ ⟶ Γ) (g : Θ ⟶ Δ) (h₁ : A.subst f = B) (h₂ : B.subst g = D)
        (h₃ : A.subst (g ≫ f) = D) (t : SplitTm C Γ A),
        ((t.subst (g ≫ f)).cast h₃).sec = (((t.subst f).cast h₁).subst g |>.cast h₂).sec := by
      rintro _ _ _ _ _ _ _ _ rfl rfl _ t; exact congrArg SplitTm.sec (t.subst_comp _ _)
    ext t; exact aux φ.hom.unop ψ.hom.unop φ.map_val ψ.map_val (φ ≫ ψ).map_val t

/-- Generic variable `q : SplitTm C (A.obj (𝟙 Γ)) (A.subst (A.proj (𝟙 Γ)))`. -/
@[expose] noncomputable def splitVar {C : LCCC.{v, u}} (Γ : C.Obj) (A : SplitTy C Γ) :
    SplitTm C (A.obj (𝟙 Γ)) (A.subst (A.proj (𝟙 Γ))) :=
  ⟨(A.isPullback_toTop (𝟙 (A.obj (𝟙 Γ)) ≫ A.proj (𝟙 Γ))).lift
    (𝟙 (A.obj (𝟙 Γ))) (𝟙 (A.obj (𝟙 Γ))) (by simp), (A.isPullback_toTop _).lift_fst _ _ _⟩
@[simp, reassoc] lemma splitVar_sec_toTop {C : LCCC.{v, u}} (Γ : C.Obj) (A : SplitTy C Γ) :
    (splitVar Γ A).sec ≫ A.toTop (𝟙 (A.obj (𝟙 Γ)) ≫ A.proj (𝟙 Γ)) = 𝟙 (A.obj (𝟙 Γ)) :=
  (A.isPullback_toTop _).lift_snd _ _ _

/-- Substitution extension `⟨γ, t⟩ : Δ ⟶ A.obj (𝟙 Γ)` in `splitCwF C`. -/
@[expose] def splitCons {C : LCCC.{v, u}} {Δ Γ : C.Obj} {A : SplitTy C Γ} (γ : Δ ⟶ Γ)
    (t : SplitTm C Δ (A.subst γ)) : Δ ⟶ A.obj (𝟙 Γ) := t.sec ≫ A.toTop (𝟙 Δ ≫ γ)
@[reassoc (attr := simp)] lemma splitProj_cons {C : LCCC.{v, u}} {Δ Γ : C.Obj} {A : SplitTy C Γ}
    (γ : Δ ⟶ Γ) (t : SplitTm C Δ (A.subst γ)) : splitCons γ t ≫ A.proj (𝟙 Γ) = γ := by
  let s : Δ ⟶ A.obj (𝟙 Δ ≫ γ) := t.sec; have hs : s ≫ A.proj (𝟙 Δ ≫ γ) = 𝟙 Δ := t.sec_proj
  change (s ≫ A.toTop (𝟙 Δ ≫ γ)) ≫ A.proj (𝟙 Γ) = γ
  rw [assoc, A.toTop_proj, reassoc_of% hs, id_comp]
lemma splitVar_cons {C : LCCC.{v, u}} {Δ Γ : C.Obj} {A : SplitTy C Γ} (γ : Δ ⟶ Γ)
    (t : SplitTm C Δ (A.subst γ))
    (h : (A.subst (A.proj (𝟙 Γ))).subst (splitCons γ t) = A.subst γ) :
    ((splitVar Γ A).subst (splitCons γ t)).cast h = t := by
  apply SplitTm.ext; rw [SplitTm.cast_sec]
  let s : Δ ⟶ A.obj (𝟙 Δ ≫ γ) := t.sec
  let v : Δ ⟶ ((A.subst (A.proj (𝟙 Γ))).subst (splitCons γ t)).obj (𝟙 Δ) :=
    ((splitVar Γ A).subst (splitCons γ t)).sec
  let e : ((A.subst (A.proj (𝟙 Γ))).subst (splitCons γ t)).obj (𝟙 Δ) ⟶ A.obj (𝟙 Δ ≫ γ) :=
    eqToHom (congrArg (fun X : SplitTy C Δ ↦ X.obj (𝟙 Δ)) h)
  change v ≫ e = s; apply (A.isPullback_toTop (𝟙 Δ ≫ γ)).hom_ext
  · have hp : e ≫ A.proj (𝟙 Δ ≫ γ) =
        ((A.subst (A.proj (𝟙 Γ))).subst (splitCons γ t)).proj (𝟙 Δ) := SplitTm.eqToHom_ty_proj h
    rw [assoc, hp]; exact ((splitVar Γ A).subst (splitCons γ t)).sec_proj.trans t.sec_proj.symm
  · have htop : e ≫ A.toTop (𝟙 Δ ≫ γ) = A.toTop ((𝟙 Δ ≫ splitCons γ t) ≫ A.proj (𝟙 Γ)) :=
      A.eqToHom_toTop (by rw [assoc, splitProj_cons])
    rw [assoc, htop]
    let v' : Δ ⟶ (A.subst (A.proj (𝟙 Γ))).obj (𝟙 Δ ≫ splitCons γ t) :=
      (splitVar Γ A).evalAt (𝟙 Δ ≫ splitCons γ t)
    change v' ≫ A.toTop ((𝟙 Δ ≫ splitCons γ t) ≫ A.proj (𝟙 Γ)) = s ≫ A.toTop (𝟙 Δ ≫ γ)
    rw [← A.subst_toTop (A.proj (𝟙 Γ)) (𝟙 Δ ≫ splitCons γ t), ← assoc,
      (splitVar Γ A).evalAt_toTop, assoc]
    change (𝟙 Δ ≫ splitCons γ t) ≫ (splitVar Γ A).sec ≫
        A.toTop (𝟙 (A.obj (𝟙 Γ)) ≫ A.proj (𝟙 Γ)) = s ≫ A.toTop (𝟙 Δ ≫ γ)
    rw [splitVar_sec_toTop, comp_id, id_comp]; rfl
lemma splitComp_cons {C : LCCC.{v, u}} {Θ Δ Γ : C.Obj} {A : SplitTy C Γ} (δ : Θ ⟶ Δ) (γ : Δ ⟶ Γ)
    (t : SplitTm C Δ (A.subst γ)) (h : (A.subst γ).subst δ = A.subst (δ ≫ γ)) :
    δ ≫ splitCons γ t = splitCons (δ ≫ γ) ((t.subst δ).cast h) := by
  let s : Δ ⟶ A.obj (𝟙 Δ ≫ γ) := t.sec; let u : Θ ⟶ A.obj ((𝟙 Θ ≫ δ) ≫ γ) := t.evalAt (𝟙 Θ ≫ δ)
  change δ ≫ s ≫ A.toTop (𝟙 Δ ≫ γ) = ((t.subst δ).cast h).sec ≫ A.toTop (𝟙 Θ ≫ δ ≫ γ)
  rw [SplitTm.cast_sec]
  change δ ≫ s ≫ A.toTop (𝟙 Δ ≫ γ) =
    (u ≫ eqToHom (congrArg A.obj (assoc (𝟙 Θ) δ γ))) ≫ A.toTop (𝟙 Θ ≫ δ ≫ γ)
  rw [assoc u, A.eqToHom_toTop (assoc (𝟙 Θ) δ γ)]
  let u' : Θ ⟶ (A.subst γ).obj (𝟙 Θ ≫ δ) := t.evalAt (𝟙 Θ ≫ δ)
  change δ ≫ s ≫ A.toTop (𝟙 Δ ≫ γ) = u' ≫ A.toTop ((𝟙 Θ ≫ δ) ≫ γ)
  rw [← A.subst_toTop γ (𝟙 Θ ≫ δ), ← assoc u', t.evalAt_toTop (𝟙 Θ ≫ δ), id_comp δ, assoc]; rfl

/-- Hofmann's right-adjoint splitting packaged as `CategoryWithFamilies C.Obj` via `ofDybjer`. -/
@[expose] noncomputable def splitCwF : CategoryWithFamilies.{max u v, v, v, u} C.Obj :=
  CategoryWithFamilies.ofDybjer
    (emptyCtx := Limits.terminal C.Obj) (isTerminalEmptyCtx := Limits.terminalIsTerminal)
    (ty := splitTyPresheaf C) (tm := splitTmFunctor C)
    (extObj := fun Γ (A : SplitTy C Γ) ↦ A.obj (𝟙 Γ))
    (proj := fun Γ (A : SplitTy C Γ) ↦ A.proj (𝟙 Γ))
    (var := fun Γ (A : SplitTy C Γ) ↦ splitVar Γ A)
    (cons := fun {Δ Γ} {A : SplitTy C Γ} γ (t : SplitTm C Δ (A.subst γ)) ↦ splitCons γ t)
    (proj_cons := fun γ t ↦ splitProj_cons γ t) (var_cons := fun γ t ↦ splitVar_cons γ t _)
    (comp_cons := fun δ γ t ↦ splitComp_cons δ γ t _)
    (cons_proj_var := fun Γ A ↦ splitVar_sec_toTop Γ A)
end SplitCwF
section SplitCwFSimp
variable (C : LCCC.{v, u})
@[simp] lemma splitCwF_proj {Γ : C.Obj} (A : (splitCwF C).Ty Γ) :
    (splitCwF C).proj Γ A = SplitTy.proj A (𝟙 Γ) :=
  CategoryWithFamilies.ofDybjer_proj _ _ _ _ _ _ _ _ _
    (fun γ t ↦ splitVar_cons γ t _) (fun δ γ t ↦ splitComp_cons δ γ t _) _ Γ A
lemma splitCwF_cons {Δ Γ : C.Obj} {A : (splitCwF C).Ty Γ} (γ : Δ ⟶ Γ)
    (t : (splitCwF C).Tm Δ ((splitCwF C).substTy A γ)) : (splitCwF C).cons γ t = splitCons γ t :=
  CategoryWithFamilies.ofDybjer_cons _ _ _ _ _ _ _ _ _
    (fun γ t ↦ splitVar_cons γ t _) (fun δ γ t ↦ splitComp_cons δ γ t _) _ γ t
lemma splitCwF_var_cast {Γ : C.Obj} (A : (splitCwF C).Ty Γ) :
    (splitCwF C).castTm (congrArg (fun f ↦ (splitCwF C).substTy A f) (splitCwF_proj C A))
      ((splitCwF C).var Γ A) = splitVar Γ A :=
  CategoryWithFamilies.ofDybjer_var _ _ _ _ _ _ _ _ _
    (fun γ t ↦ splitVar_cons γ t _) (fun δ γ t ↦ splitComp_cons δ γ t _) _ Γ A
lemma splitCwF_castTm_eq {Γ : C.Obj} {A B : (splitCwF C).Ty Γ} (h : A = B)
    (t : (splitCwF C).Tm Γ A) : (splitCwF C).castTm h t = SplitTm.cast h t := by
  subst h; rw [CategoryWithFamilies.castTm_rfl]; rfl
@[simp] lemma splitCwF_liftSub {Δ Γ : C.Obj} (γ : Δ ⟶ Γ) (A : (splitCwF C).Ty Γ) :
    (splitCwF C).liftSub γ A = SplitTy.liftMor A γ := by
  rw [(splitCwF C).liftSub_eq_cons, splitCwF_cons]; let A' : SplitTy C Γ := A
  let p : A'.obj (𝟙 Δ ≫ γ) ⟶ Δ := (splitCwF C).proj Δ ((splitCwF C).substTy A γ)
  have hp : p = A'.proj (𝟙 Δ ≫ γ) := splitCwF_proj C ((splitCwF C).substTy A γ)
  let v : A'.obj (𝟙 Δ ≫ γ) ⟶ A'.obj ((𝟙 (A'.obj (𝟙 Δ ≫ γ)) ≫ p) ≫ γ) :=
    SplitTm.sec ((splitCwF C).var Δ ((splitCwF C).substTy A γ))
  have hvar : v ≫ eqToHom (congrArg A'.obj (by rw [hp]; rfl)) = (splitVar Δ (A'.subst γ)).sec := by
    have hv := congrArg SplitTm.sec (splitCwF_var_cast C ((splitCwF C).substTy A γ))
    rw [splitCwF_castTm_eq] at hv; exact (SplitTm.cast_sec _ _).symm.trans hv
  have htop : eqToHom (congrArg A'.obj (assoc (𝟙 (A'.obj (𝟙 Δ ≫ γ))) p γ)) ≫
      A'.toTop (𝟙 (A'.obj (𝟙 Δ ≫ γ)) ≫ p ≫ γ) = eqToHom (congrArg A'.obj (by rw [hp])) ≫
      A'.toTop ((𝟙 (A'.obj (𝟙 Δ ≫ γ)) ≫ A'.proj (𝟙 Δ ≫ γ)) ≫ γ) :=
    (A'.eqToHom_toTop (assoc _ _ _)).trans (A'.eqToHom_toTop (by rw [hp])).symm
  dsimp only [splitCons]; rw [splitCwF_castTm_eq]
  refine (congrArg (· ≫ A'.toTop (𝟙 (A'.obj (𝟙 Δ ≫ γ)) ≫ p ≫ γ)) (SplitTm.cast_sec _ _)).trans ?_
  change (v ≫ eqToHom (congrArg A'.obj (assoc (𝟙 (A'.obj (𝟙 Δ ≫ γ))) p γ))) ≫
      A'.toTop (𝟙 (A'.obj (𝟙 Δ ≫ γ)) ≫ p ≫ γ) = A'.toTop (𝟙 Δ ≫ γ)
  rw [assoc, htop, ← assoc]
  refine (congrArg (· ≫ A'.toTop ((𝟙 (A'.obj (𝟙 Δ ≫ γ)) ≫ A'.proj (𝟙 Δ ≫ γ)) ≫ γ)) hvar).trans ?_
  rw [← A'.subst_toTop γ _]
  exact (assoc _ _ _).symm.trans
    ((congrArg (· ≫ A'.liftMor γ) (splitVar_sec_toTop Δ (A'.subst γ))).trans (id_comp _))
@[simp] lemma splitCwF_secSub {Γ : C.Obj} {A : (splitCwF C).Ty Γ} (a : (splitCwF C).Tm Γ A) :
    (splitCwF C).secSub a = SplitTm.sec a := by
  let A' : SplitTy C Γ := A; let a' := (splitCwF C).castTm ((splitCwF C).substTy_id A).symm a
  have hsec : (splitCwF C).secSub a = (splitCwF C).cons (𝟙 Γ) a' :=
    (splitCwF C).ext_hom (by rw [CategoryWithFamilies.secSub_proj, CategoryWithFamilies.proj_cons])
      ((((splitCwF C).heq_castTm _ _).trans (heq_of_eq ((splitCwF C).secSub_var a))).trans
        ((((splitCwF C).heq_castTm _ _).trans (heq_of_eq ((splitCwF C).var_cons (𝟙 Γ) a'))).trans
          ((splitCwF C).heq_castTm ((splitCwF C).substTy_id A).symm a).symm).symm)
  rw [hsec, splitCwF_cons]; dsimp only [splitCons, a']; rw [splitCwF_castTm_eq]
  refine (congrArg (· ≫ A'.toTop (𝟙 Γ ≫ 𝟙 Γ)) (SplitTm.cast_sec _ _)).trans ?_
  let s : Γ ⟶ A'.obj (𝟙 Γ) := SplitTm.sec a
  change (s ≫ eqToHom (congrArg A'.obj (comp_id (𝟙 Γ)).symm)) ≫ A'.toTop (𝟙 Γ ≫ 𝟙 Γ) = s
  rw [assoc, A'.eqToHom_toTop (comp_id (𝟙 Γ)).symm, A'.toTop_id, comp_id]
end SplitCwFSimp
/-! ## Strict Type Formers on `splitCwF C`: Unit, `Σ`, `Π`, `I`, Democracy -/

section UnitFormer
variable (C : LCCC.{v, u})
/-- The unit split type `1` in context `Γ`. -/
@[expose] def splitUnitTy (Γ : C.Obj) : SplitTy C Γ where
  obj {Δ} _ := Δ; proj {Δ} _ := 𝟙 Δ; mor δ _ := δ
  isPullback _ _ := IsPullback.of_horiz_isIso ⟨by simp⟩
  mor_id _ := (by simp); mor_comp _ _ _ := (by simp)

/-- The canonical term `* : 1` in `splitCwF C`. -/
@[expose] def splitStar (Γ : C.Obj) : SplitTm C Γ (splitUnitTy C Γ) := ⟨𝟙 Γ, id_comp _⟩

lemma splitUnitTy_subst {Δ Γ : C.Obj} (γ : Δ ⟶ Γ) : (splitUnitTy C Γ).subst γ = splitUnitTy C Δ :=
  SplitTy.ext (fun _ ↦ rfl) (fun _ ↦ by change eqToHom rfl ≫ 𝟙 _ = 𝟙 _; simp)
    (fun {Θ Δ'} δ _ ↦ by
      change (eqToHom (rfl : Θ = Θ) ≫ δ) ≫ eqToHom (rfl : Δ' = Δ') = eqToHom (rfl : Θ = Θ) ≫ δ
      simp)
lemma splitUnit_eta {Γ : C.Obj} (t : SplitTm C Γ (splitUnitTy C Γ)) : t = splitStar C Γ := by
  ext; simpa [splitUnitTy, splitStar] using t.sec_proj

end UnitFormer

section SigmaFormer
variable {C : LCCC.{v, u}}

lemma isPullback_B_mor_A {Γ Θ Δ : C.Obj} (A : SplitTy C Γ) (B : SplitTy C (A.obj (𝟙 Γ)))
    (δ : Θ ⟶ Δ) (σ : Δ ⟶ Γ) :
    IsPullback (B.proj (A.toTop (δ ≫ σ)))
      (eqToHom (congrArg B.obj (A.mor_comp_toTop δ σ).symm) ≫ B.mor (A.mor δ σ) (A.toTop σ))
      (A.mor δ σ) (B.proj (A.toTop σ)) :=
  IsPullback.of_iso' (B.isPullback (A.mor δ σ) (A.toTop σ))
    (eqToIso (congrArg B.obj (A.mor_comp_toTop δ σ).symm))
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

/-- Dependent sum `Σ A B` in `splitCwF C`. -/
@[expose] def splitSigmaTy {Γ : C.Obj} (A : SplitTy C Γ) (B : SplitTy C (A.obj (𝟙 Γ))) :
    SplitTy C Γ where
  obj σ := B.obj (A.toTop σ); proj σ := B.proj (A.toTop σ) ≫ A.proj σ
  mor δ σ := eqToHom (congrArg B.obj (A.mor_comp_toTop δ σ).symm) ≫ B.mor (A.mor δ σ) (A.toTop σ)
  isPullback δ σ := (isPullback_B_mor_A A B δ σ).paste_horiz (A.isPullback δ σ)
  mor_id σ := by
    rw [B.mor_congr_left (A.mor_id σ) (A.toTop σ), eqToHom_trans_assoc,
      B.mor_eqToHom (congrArg A.obj (id_comp σ)) (A.toTop σ), eqToHom_trans]
  mor_comp θ δ σ := by
    rw [B.mor_congr_left (A.mor_comp θ δ σ) (A.toTop σ), eqToHom_trans_assoc,
      B.mor_eqToHom_comp (congrArg A.obj (assoc θ δ σ)), eqToHom_trans_assoc,
      B.mor_comp (A.mor θ (δ ≫ σ)) (A.mor δ σ) (A.toTop σ), eqToHom_trans_assoc]
    simpa only [assoc, eqToHom_trans_assoc] using
      B.mor_comp_eqToHom_mid (X := B.obj (A.toTop ((θ ≫ δ) ≫ σ)))
        (A.mor_comp_toTop δ σ).symm (A.mor θ (δ ≫ σ)) (B.mor (A.mor δ σ) (A.toTop σ))
        (by rw [assoc, A.mor_comp_toTop, A.mor_comp_toTop]) (by rw [assoc, A.mor_comp_toTop])

/-- Strict substitution stability of `splitSigmaTy`. -/
lemma splitSigmaTy_subst {Δ Γ : C.Obj} (γ : Δ ⟶ Γ) (A : SplitTy C Γ)
    (B : SplitTy C (A.obj (𝟙 Γ))) :
    (splitSigmaTy A B).subst γ = splitSigmaTy (A.subst γ) (B.subst (A.liftMor γ)) := by
  refine SplitTy.ext (fun σ ↦ congrArg B.obj (A.subst_toTop γ σ).symm) (fun σ ↦
    (assoc _ _ _).symm.trans (congrArg (· ≫ A.proj (σ ≫ γ)) (B.eqToHom_proj (A.subst_toTop γ σ))))
    fun δ σ ↦ ?_
  let t₁ : A.obj (σ ≫ γ) ⟶ A.obj (𝟙 Γ) := (A.subst γ).toTop σ ≫ A.liftMor γ
  let t₂ : A.obj ((δ ≫ σ) ≫ γ) ⟶ A.obj (𝟙 Γ) := (A.subst γ).toTop (δ ≫ σ) ≫ A.liftMor γ
  let m : A.obj ((δ ≫ σ) ≫ γ) ⟶ A.obj (σ ≫ γ) :=
    eqToHom (congrArg A.obj (assoc δ σ γ)) ≫ A.mor δ (σ ≫ γ)
  have ht₁ : t₁ = A.toTop (σ ≫ γ) := A.subst_toTop γ σ
  have ht₂ : t₂ = A.toTop ((δ ≫ σ) ≫ γ) := A.subst_toTop γ (δ ≫ σ)
  change (eqToHom (congrArg (fun k ↦ B.obj (A.toTop k)) (assoc δ σ γ)) ≫
      eqToHom (congrArg B.obj (A.mor_comp_toTop δ (σ ≫ γ)).symm) ≫
      B.mor (A.mor δ (σ ≫ γ)) (A.toTop (σ ≫ γ))) ≫ eqToHom (congrArg B.obj ht₁.symm) =
    eqToHom (congrArg B.obj ht₂.symm) ≫ eqToHom (congrArg B.obj (congrArg (· ≫ A.liftMor γ)
        ((A.subst γ).mor_comp_toTop δ σ).symm)) ≫
      eqToHom (congrArg B.obj (assoc m ((A.subst γ).toTop σ) (A.liftMor γ))) ≫ B.mor m t₁
  simp only [assoc]
  rw [B.mor_eqToHom_comp (congrArg A.obj (assoc δ σ γ)), eqToHom_trans_assoc, eqToHom_trans_assoc,
    eqToHom_trans_assoc,
    ← B.eqToHom_mor (δ₁ := A.mor δ (σ ≫ γ)) (δ₂ := A.mor δ (σ ≫ γ)) rfl ht₁.symm,
    eqToHom_trans_assoc, eqToHom_trans_assoc]

/-- Dependent pairing bijection for `splitSigmaTy`. -/
@[expose] noncomputable def splitSigmaEquiv {Γ : C.Obj} (A : SplitTy C Γ)
    (B : SplitTy C (A.obj (𝟙 Γ))) :
    SplitTm C Γ (splitSigmaTy A B) ≃ Σ a : SplitTm C Γ A, SplitTm C Γ (B.subst a.sec) where
  toFun c :=
    let cs : Γ ⟶ B.obj (A.toTop (𝟙 Γ)) := c.sec
    let a : SplitTm C Γ A := ⟨cs ≫ B.proj (A.toTop (𝟙 Γ)), (assoc cs _ _).trans c.sec_proj⟩
    ⟨a, ⟨(B.isPullback_toTop (𝟙 Γ ≫ a.sec)).lift (𝟙 Γ) (cs ≫ eqToHom (congrArg B.obj A.toTop_id))
        (by rw [id_comp, id_comp, assoc, B.eqToHom_proj A.toTop_id]),
        (B.isPullback_toTop _).lift_fst _ _ _⟩⟩
  invFun p :=
    let bs : Γ ⟶ B.obj (𝟙 Γ ≫ p.1.sec) := p.2.sec
    ⟨bs ≫ B.toTop (𝟙 Γ ≫ p.1.sec) ≫ eqToHom (congrArg B.obj A.toTop_id.symm), by
      have hbs : bs ≫ B.proj (𝟙 Γ ≫ p.1.sec) = 𝟙 Γ := p.2.sec_proj
      change (bs ≫ B.toTop _ ≫ eqToHom (congrArg B.obj A.toTop_id.symm)) ≫
        B.proj (A.toTop (𝟙 Γ)) ≫ A.proj (𝟙 Γ) = 𝟙 Γ
      rw [assoc, assoc, B.eqToHom_proj_assoc A.toTop_id.symm, B.toTop_proj_assoc, reassoc_of% hbs,
        id_comp, p.1.sec_proj]⟩
  left_inv c := by
    ext; let cs : Γ ⟶ B.obj (A.toTop (𝟙 Γ)) := c.sec
    change ((B.isPullback_toTop _).lift (𝟙 Γ) (cs ≫ eqToHom (congrArg B.obj A.toTop_id)) _ ≫
        B.toTop _ ≫ eqToHom (congrArg B.obj A.toTop_id.symm)) = cs
    rw [← assoc, (B.isPullback_toTop _).lift_snd, assoc, eqToHom_trans, eqToHom_refl, comp_id]
  right_inv := by
    rintro ⟨a, b⟩; let bs : Γ ⟶ B.obj (𝟙 Γ ≫ a.sec) := b.sec
    have hbs : bs ≫ B.proj (𝟙 Γ ≫ a.sec) = 𝟙 Γ := b.sec_proj
    have hproj : (bs ≫ B.toTop (𝟙 Γ ≫ a.sec) ≫ eqToHom (congrArg B.obj A.toTop_id.symm)) ≫
        B.proj (A.toTop (𝟙 Γ)) = a.sec := by
      rw [assoc, assoc, B.eqToHom_proj A.toTop_id.symm, B.toTop_proj, reassoc_of% hbs, id_comp]
    let a' : SplitTm C Γ A := ⟨_, (congrArg (· ≫ A.proj (𝟙 Γ)) hproj).trans a.sec_proj⟩
    have ha : a' = a := SplitTm.ext hproj
    refine Sigma.ext ha (heq_of_eqRec_eq (congrArg (fun u : SplitTm C Γ A ↦
      SplitTm C Γ (B.subst u.sec)) ha) ?_)
    ext
    have hb : ∀ (u : SplitTm C Γ A) (h : u = a) (x : SplitTm C Γ (B.subst u.sec)),
        (congrArg (fun k : SplitTm C Γ A ↦ SplitTm C Γ (B.subst k.sec)) h ▸ x :
            SplitTm C Γ (B.subst a.sec)).sec =
          x.sec ≫ eqToHom (congrArg (fun k : SplitTm C Γ A ↦ (B.subst k.sec).obj (𝟙 Γ)) h) := by
      rintro _ rfl _; simp
    let b' : SplitTm C Γ (B.subst a'.sec) :=
      ⟨(B.isPullback_toTop (𝟙 Γ ≫ a'.sec)).lift (𝟙 Γ)
        ((bs ≫ B.toTop (𝟙 Γ ≫ a.sec) ≫ eqToHom (congrArg B.obj A.toTop_id.symm)) ≫
          eqToHom (congrArg B.obj A.toTop_id))
        (by rw [id_comp, id_comp, assoc, B.eqToHom_proj A.toTop_id]),
        (B.isPullback_toTop _).lift_fst _ _ _⟩
    change (congrArg (fun k : SplitTm C Γ A ↦ SplitTm C Γ (B.subst k.sec)) ha ▸ b').sec = b.sec
    rw [hb a' ha b']; let b's : Γ ⟶ B.obj (𝟙 Γ ≫ a'.sec) := b'.sec
    have hsecEq : 𝟙 Γ ≫ a'.sec = 𝟙 Γ ≫ a.sec := congrArg (fun k : SplitTm C Γ A ↦ 𝟙 Γ ≫ k.sec) ha
    change b's ≫ eqToHom (congrArg B.obj hsecEq) = bs
    exact (B.isPullback_toTop (𝟙 Γ ≫ a.sec)).hom_ext
      (by rw [assoc, B.eqToHom_proj hsecEq]
          exact ((B.isPullback_toTop _).lift_fst _ _ _).trans hbs.symm)
      (by rw [assoc, B.eqToHom_toTop hsecEq, (B.isPullback_toTop _).lift_snd, assoc, assoc,
        eqToHom_trans, eqToHom_refl, comp_id])

private lemma splitSigmaTy_toTop_proj {Δ Γ : C.Obj} (A : SplitTy C Γ)
    (B : SplitTy C (A.obj (𝟙 Γ))) (σ : Δ ⟶ Γ) :
    (splitSigmaTy A B).toTop σ ≫ (B.proj (A.toTop (𝟙 Γ)) : (splitSigmaTy A B).obj (𝟙 Γ) ⟶ _) =
      (B.proj (A.toTop σ) : (splitSigmaTy A B).obj σ ⟶ _) ≫ A.toTop σ := by
  have hproj : ∀ {τ₁ τ₂ : Δ ⟶ Γ} (h : τ₁ = τ₂),
      eqToHom (congrArg (fun k ↦ B.obj (A.toTop k)) h) ≫ B.proj (A.toTop τ₂) =
        B.proj (A.toTop τ₁) ≫ eqToHom (congrArg A.obj h) := by rintro _ _ rfl; simp
  have h1 : (eqToHom (congrArg (fun k ↦ B.obj (A.toTop k)) (comp_id σ).symm) ≫
      eqToHom (congrArg B.obj (A.mor_comp_toTop σ (𝟙 Γ)).symm) ≫
      B.mor (A.mor σ (𝟙 Γ)) (A.toTop (𝟙 Γ))) ≫ B.proj (A.toTop (𝟙 Γ)) =
      B.proj (A.toTop σ) ≫ A.toTop σ := by
    rw [assoc, assoc, ← B.w (A.mor σ (𝟙 Γ)) (A.toTop (𝟙 Γ)),
      B.eqToHom_proj_assoc (A.mor_comp_toTop σ (𝟙 Γ)).symm, reassoc_of% hproj (comp_id σ).symm]; rfl
  exact h1

/-- First projection naturality of `splitSigmaEquiv` under substitution. -/
lemma splitSigma_fst_subst {Δ Γ : C.Obj} {A : SplitTy C Γ} {B : SplitTy C (A.obj (𝟙 Γ))}
    (p : SplitTm C Γ (splitSigmaTy A B)) (γ : Δ ⟶ Γ) :
    (splitSigmaEquiv (A.subst γ) (B.subst (A.liftMor γ))
      ((p.subst γ).cast (splitSigmaTy_subst γ A B))).1 = (splitSigmaEquiv A B p).1.subst γ := by
  ext; dsimp [splitSigmaEquiv]; rw [SplitTm.cast_sec]
  let ps : Δ ⟶ B.obj (A.toTop (𝟙 Δ ≫ γ)) := p.evalAt (𝟙 Δ ≫ γ)
  have ht₁ : (A.subst γ).toTop (𝟙 Δ) ≫ A.liftMor γ = A.toTop (𝟙 Δ ≫ γ) := A.subst_toTop γ (𝟙 Δ)
  change (ps ≫ eqToHom (congrArg B.obj ht₁.symm)) ≫ B.proj _ =
    (splitSigmaEquiv A B p).1.evalAt (𝟙 Δ ≫ γ)
  rw [assoc, B.eqToHom_proj ht₁.symm]; apply (A.isPullback_toTop (𝟙 Δ ≫ γ)).hom_ext
  · exact ((assoc ps _ _).trans (p.evalAt_proj (𝟙 Δ ≫ γ))).trans (SplitTm.evalAt_proj _ _).symm
  · rw [assoc]; let g : (splitSigmaTy A B).obj (𝟙 Γ) ⟶ A.obj (𝟙 Γ) := B.proj (A.toTop (𝟙 Γ))
    exact (congrArg (p.evalAt (𝟙 Δ ≫ γ) ≫ ·) (splitSigmaTy_toTop_proj A B (𝟙 Δ ≫ γ)).symm).trans
      ((assoc _ _ _).symm.trans ((congrArg (· ≫ g) (p.evalAt_toTop (𝟙 Δ ≫ γ))).trans
        ((assoc _ _ _).trans (SplitTm.evalAt_toTop (splitSigmaEquiv A B p).1 (𝟙 Δ ≫ γ)).symm)))

private lemma splitSigmaTy_toTop_eqToHom {Δ Γ : C.Obj} (A : SplitTy C Γ)
    (B : SplitTy C (A.obj (𝟙 Γ))) (γ : Δ ⟶ Γ) :
    (eqToHom (congrArg B.obj (A.subst_toTop γ (𝟙 Δ)).symm) ≫
      eqToHom (congrArg B.obj (congrArg (· ≫ A.liftMor γ) (A.subst γ).toTop_id)) ≫
      B.toTop (𝟙 ((A.subst γ).obj (𝟙 Δ)) ≫ A.liftMor γ) :
        (splitSigmaTy A B).obj (𝟙 Δ ≫ γ) ⟶ B.obj (𝟙 (A.obj (𝟙 Γ)))) =
      (splitSigmaTy A B).toTop (𝟙 Δ ≫ γ) ≫
        (eqToHom (congrArg B.obj A.toTop_id) : (splitSigmaTy A B).obj (𝟙 Γ) ⟶ _) := by
  let t₁ : A.obj (𝟙 Δ ≫ γ) ⟶ A.obj (𝟙 Γ) := (A.subst γ).toTop (𝟙 Δ) ≫ A.liftMor γ
  let t₂ : A.obj (𝟙 Δ ≫ γ) ⟶ A.obj (𝟙 Γ) := 𝟙 ((A.subst γ).obj (𝟙 Δ)) ≫ A.liftMor γ
  have ht₁ : A.toTop (𝟙 Δ ≫ γ) = t₁ := (A.subst_toTop γ (𝟙 Δ)).symm
  have ht₂ : t₁ = t₂ := congrArg (· ≫ A.liftMor γ) (A.subst γ).toTop_id
  have hBtop : ∀ {X : C.Obj} (k : X ⟶ A.obj (𝟙 Γ)),
      B.mor k (𝟙 _) = eqToHom (congrArg B.obj (comp_id k)) ≫ B.toTop k := fun k ↦ by
    dsimp only [SplitTy.toTop]; rw [eqToHom_trans_assoc, eqToHom_refl, id_comp]
  have h1 : eqToHom (congrArg B.obj ht₁) ≫ eqToHom (congrArg B.obj ht₂) ≫ B.toTop t₂ =
      (eqToHom (congrArg (fun k ↦ B.obj (A.toTop k)) (comp_id (𝟙 Δ ≫ γ)).symm) ≫
        eqToHom (congrArg B.obj (A.mor_comp_toTop (𝟙 Δ ≫ γ) (𝟙 Γ)).symm) ≫
        B.mor (A.mor (𝟙 Δ ≫ γ) (𝟙 Γ)) (A.toTop (𝟙 Γ))) ≫ eqToHom (congrArg B.obj A.toTop_id) := by
    rw [eqToHom_trans_assoc, B.eqToHom_toTop (ht₁.trans ht₂), assoc (eqToHom _), assoc (eqToHom _),
      ← B.eqToHom_mor rfl A.toTop_id, ← assoc (eqToHom _), eqToHom_trans, eqToHom_trans_assoc,
      B.mor_congr_left (by simp [SplitTy.toTop] : A.mor (𝟙 Δ ≫ γ) (𝟙 Γ) =
        eqToHom (congrArg A.obj (comp_id (𝟙 Δ ≫ γ))) ≫ A.toTop (𝟙 Δ ≫ γ)) _,
      eqToHom_trans_assoc, B.mor_eqToHom_comp (congrArg A.obj (comp_id (𝟙 Δ ≫ γ))),
      eqToHom_trans_assoc, hBtop, eqToHom_trans_assoc, B.eqToHom_toTop rfl]
  exact h1

/-- Second projection naturality of `splitSigmaEquiv` under substitution. -/
lemma splitSigma_snd_subst {Δ Γ : C.Obj} {A : SplitTy C Γ} {B : SplitTy C (A.obj (𝟙 Γ))}
    (p : SplitTm C Γ (splitSigmaTy A B)) (γ : Δ ⟶ Γ)
    (h : (B.subst (A.liftMor γ)).subst (splitSigmaEquiv (A.subst γ) (B.subst (A.liftMor γ))
        ((p.subst γ).cast (splitSigmaTy_subst γ A B))).1.sec =
      (B.subst (splitSigmaEquiv A B p).1.sec).subst γ) :
    ((splitSigmaEquiv (A.subst γ) (B.subst (A.liftMor γ))
        ((p.subst γ).cast (splitSigmaTy_subst γ A B))).2).cast h =
      (splitSigmaEquiv A B p).2.subst γ := by
  ext; rw [SplitTm.cast_sec]
  let a := (splitSigmaEquiv A B p).1; let b := (splitSigmaEquiv A B p).2
  let a' := (splitSigmaEquiv (A.subst γ) (B.subst (A.liftMor γ))
    ((p.subst γ).cast (splitSigmaTy_subst γ A B))).1
  have hsec : (𝟙 Δ ≫ a'.sec) ≫ A.liftMor γ = (𝟙 Δ ≫ γ) ≫ a.sec := by
    rw [id_comp, show a' = a.subst γ from splitSigma_fst_subst p γ]; exact a.evalAt_toTop (𝟙 Δ ≫ γ)
  let lhs : Δ ⟶ B.obj ((𝟙 Δ ≫ a'.sec) ≫ A.liftMor γ) :=
    (splitSigmaEquiv (A.subst γ) (B.subst (A.liftMor γ))
      ((p.subst γ).cast (splitSigmaTy_subst γ A B))).2.sec
  change lhs ≫ eqToHom (congrArg B.obj hsec) = b.evalAt (𝟙 Δ ≫ γ)
  apply (B.isPullback_toTop ((𝟙 Δ ≫ γ) ≫ a.sec)).hom_ext
  · rw [assoc, B.eqToHom_proj hsec]
    exact ((splitSigmaEquiv _ _ _).2.sec_proj).trans (b.evalAt_proj (𝟙 Δ ≫ γ)).symm
  · rw [assoc, B.eqToHom_toTop hsec]
    have hLHS : lhs ≫ B.toTop ((𝟙 Δ ≫ a'.sec) ≫ A.liftMor γ) = p.evalAt (𝟙 Δ ≫ γ) ≫
        (eqToHom (congrArg B.obj (A.subst_toTop γ (𝟙 Δ)).symm) ≫
          eqToHom (congrArg B.obj (congrArg (· ≫ A.liftMor γ) (A.subst γ).toTop_id)) ≫
          B.toTop (𝟙 ((A.subst γ).obj (𝟙 Δ)) ≫ A.liftMor γ)) := by
      rw [← B.subst_toTop (A.liftMor γ) (𝟙 Δ ≫ a'.sec)]; refine (assoc _ _ _).symm.trans ?_
      have hl1 : lhs ≫ (B.subst (A.liftMor γ)).toTop (𝟙 Δ ≫ a'.sec) =
          ((p.subst γ).cast (splitSigmaTy_subst γ A B)).sec ≫
            eqToHom (congrArg B.obj (congrArg (· ≫ A.liftMor γ) (A.subst γ).toTop_id)) :=
        ((B.subst (A.liftMor γ)).isPullback_toTop (𝟙 Δ ≫ a'.sec)).lift_snd _ _ _
      exact (congrArg (· ≫ B.liftMor (A.liftMor γ))
        (hl1.trans (congrArg (· ≫ eqToHom _) (SplitTm.cast_sec _ _)))).trans
        ((assoc _ _ _).trans (assoc _ _ _))
    have hRHS : b.evalAt (𝟙 Δ ≫ γ) ≫ B.toTop ((𝟙 Δ ≫ γ) ≫ a.sec) = (𝟙 Δ ≫ γ) ≫ p.sec ≫
        (eqToHom (congrArg B.obj A.toTop_id) : (splitSigmaTy A B).obj (𝟙 Γ) ⟶ _) := by
      rw [← B.subst_toTop a.sec (𝟙 Δ ≫ γ)]; refine (assoc _ _ _).symm.trans ?_
      rw [b.evalAt_toTop, assoc]
      exact congrArg ((𝟙 Δ ≫ γ) ≫ ·) ((B.isPullback_toTop (𝟙 Γ ≫ a.sec)).lift_snd _ _ _)
    refine hLHS.trans ?_ |>.trans hRHS.symm
    exact (congrArg (p.evalAt (𝟙 Δ ≫ γ) ≫ ·) (splitSigmaTy_toTop_eqToHom A B γ)).trans
      ((assoc _ _ _).symm.trans ((congrArg (· ≫ (eqToHom (congrArg B.obj A.toTop_id) :
          (splitSigmaTy A B).obj (𝟙 Γ) ⟶ _)) (p.evalAt_toTop (𝟙 Δ ≫ γ))).trans (assoc _ _ _)))

lemma splitSigma_fst_subst_gen {Δ Γ : C.Obj} {A : SplitTy C Γ} {B : SplitTy C (A.obj (𝟙 Γ))}
    (p : SplitTm C Γ (splitSigmaTy A B)) (γ : Δ ⟶ Γ)
    (l : (A.subst γ).obj (𝟙 Δ) ⟶ A.obj (𝟙 Γ)) (hl : l = A.liftMor γ)
    (hTy : (splitSigmaTy A B).subst γ = splitSigmaTy (A.subst γ) (B.subst l)) :
    (splitSigmaEquiv (A.subst γ) (B.subst l) ((p.subst γ).cast hTy)).1 =
      (splitSigmaEquiv A B p).1.subst γ := by subst hl; exact splitSigma_fst_subst p γ
lemma splitSigma_snd_subst_gen {Δ Γ : C.Obj} {A : SplitTy C Γ} {B : SplitTy C (A.obj (𝟙 Γ))}
    (p : SplitTm C Γ (splitSigmaTy A B)) (γ : Δ ⟶ Γ)
    (l : (A.subst γ).obj (𝟙 Δ) ⟶ A.obj (𝟙 Γ)) (hl : l = A.liftMor γ)
    (hTy : (splitSigmaTy A B).subst γ = splitSigmaTy (A.subst γ) (B.subst l))
    (q : SplitTm C Δ (splitSigmaTy (A.subst γ) (B.subst l))) (hq : q = (p.subst γ).cast hTy)
    (s₁ : Γ ⟶ A.obj (𝟙 Γ)) (hs₁ : s₁ = (splitSigmaEquiv A B p).1.sec)
    (s₂ : Δ ⟶ (A.subst γ).obj (𝟙 Δ))
    (hs₂ : s₂ = (splitSigmaEquiv (A.subst γ) (B.subst l) q).1.sec)
    (h : (B.subst l).subst s₂ = (B.subst s₁).subst γ) :
    (((splitSigmaEquiv (A.subst γ) (B.subst l) q).2).cast
        (congrArg (B.subst l).subst hs₂.symm)).cast h =
      (((splitSigmaEquiv A B p).2).cast (congrArg B.subst hs₁.symm)).subst γ := by
  subst hl hq hs₁ hs₂; exact splitSigma_snd_subst p γ h

end SigmaFormer

section PiFormer

variable {C : LCCC.{v, u}}

private lemma pushforward_hom_ext {Y X : C.Obj} (f : Y ⟶ X) {U : Over X} {V : Over Y}
    {g₁ g₂ : U ⟶ (C.pushforward f).obj V}
    (h : (C.pullback f).map g₁ ≫ (ev f).app V = (C.pullback f).map g₂ ≫ (ev f).app V) : g₁ = g₂ :=
  ((pullbackPushforwardAdj f).homEquiv U V).symm.injective (by
    simpa [Adjunction.homEquiv_counit, ev_def] using h)

private lemma pushforward_uncurry_curry' {Y X : C.Obj} (f : Y ⟶ X) {U : Over X} {V : Over Y}
    (g : (C.pullback f).obj U ⟶ V) :
    (C.pullback f).map (pushforwardCurry (f := f) g) ≫ (ev f).app V = g := by
  simpa [pushforwardUncurry, ev_def, Adjunction.homEquiv_counit] using
    pushforward_uncurry_curry (f := f) g

private lemma pushforward_curry_uncurry' {Y X : C.Obj} (f : Y ⟶ X) {U : Over X} {V : Over Y}
    (g : U ⟶ (C.pushforward f).obj V) :
    pushforwardCurry (f := f) ((C.pullback f).map g ≫ (ev f).app V) = g := by
  simpa [pushforwardUncurry, ev_def, Adjunction.homEquiv_counit] using
    pushforward_curry_uncurry (f := f) g

private lemma over_eqToIso_hom_left {X : C.Obj} {α : Type*} (F : α → Over X) {a b : α} (h : a = b) :
    (eqToIso (congrArg F h)).hom.left = eqToHom (congrArg (Comma.left ∘ F) h) := by subst h; simp

/-- Canonical isomorphism `(C.pullback f).obj (Over.mk (𝟙 X)) ≅ Over.mk (𝟙 Y)` in `Over Y`. -/
@[expose] def pullbackTopIso {Y X : C.Obj} (f : Y ⟶ X) :
    (C.pullback f).obj (Over.mk (𝟙 X)) ≅ Over.mk (𝟙 Y) :=
  Over.isoMk
    { hom := snd (𝟙 X) f, inv := lift f (𝟙 Y) (by simp),
      hom_inv_id := hom_ext (𝟙 X) f (by simpa using (condition (f := 𝟙 X) (g := f)).symm) (by simp),
      inv_hom_id := lift_snd _ _ _ } (by simp)

/-- Underlying `Over Δ` object for the dependent product `Π A B` at `σ : Δ ⟶ Γ`. -/
abbrev splitPiOver {Γ Δ : C.Obj} (A : SplitTy C Γ) (B : SplitTy C (A.obj (𝟙 Γ))) (σ : Δ ⟶ Γ) :
    Over Δ := (C.pushforward (A.proj σ)).obj (Over.mk (B.proj (A.toTop σ)))

/-- Slice transition map `B(A.toTop τ) ⟶ B(A.toTop σ)` over `A.obj σ` for `m : A.obj τ ⟶ A.obj σ`.
-/
@[expose] def splitPiBaseHom {Γ Θ Δ : C.Obj} (A : SplitTy C Γ) (B : SplitTy C (A.obj (𝟙 Γ)))
    {τ : Θ ⟶ Γ} {σ : Δ ⟶ Γ} (m : A.obj τ ⟶ A.obj σ) (htop : A.toTop τ = m ≫ A.toTop σ) :
    (Over.map m).obj (Over.mk (B.proj (A.toTop τ))) ⟶ Over.mk (B.proj (A.toTop σ)) :=
  Over.homMk (eqToHom (congrArg B.obj htop) ≫ B.mor m (A.toTop σ))
    (by dsimp [Over.map]; rw [assoc, ← B.w, B.eqToHom_proj_assoc htop])

/-- Slice transition map `(Over.map δ).obj (splitPiOver A B (δ ≫ σ)) ⟶ splitPiOver A B σ`
induced by Beck–Chevalley and `pullbackPushforwardAdj`. -/
@[expose] noncomputable def splitPiMorOver {Γ Θ Δ : C.Obj} (A : SplitTy C Γ)
    (B : SplitTy C (A.obj (𝟙 Γ))) (δ : Θ ⟶ Δ) (σ : Δ ⟶ Γ) :
    (Over.map δ).obj (splitPiOver A B (δ ≫ σ)) ⟶ splitPiOver A B σ :=
  pushforwardCurry (f := A.proj σ)
    ((chosenPullbackBCObj (A.isPullback δ σ) (splitPiOver A B (δ ≫ σ))).inv ≫
      (Over.map (A.mor δ σ)).map ((ev (A.proj (δ ≫ σ))).app (Over.mk (B.proj (A.toTop (δ ≫ σ))))) ≫
      splitPiBaseHom A B (A.mor δ σ) (A.mor_comp_toTop δ σ).symm)

private lemma splitPiMorOver_uncurry {Γ Θ Δ : C.Obj} (A : SplitTy C Γ)
    (B : SplitTy C (A.obj (𝟙 Γ))) (δ : Θ ⟶ Δ) (σ : Δ ⟶ Γ) :
    (C.pullback (A.proj σ)).map (splitPiMorOver A B δ σ) ≫
        (ev (A.proj σ)).app (Over.mk (B.proj (A.toTop σ))) =
      (chosenPullbackBCObj (A.isPullback δ σ) (splitPiOver A B (δ ≫ σ))).inv ≫
        (Over.map (A.mor δ σ)).map
          ((ev (A.proj (δ ≫ σ))).app (Over.mk (B.proj (A.toTop (δ ≫ σ))))) ≫
        splitPiBaseHom A B (A.mor δ σ) (A.mor_comp_toTop δ σ).symm :=
  pushforward_uncurry_curry' (A.proj σ) _

/-- Identity coherence helper for `splitPiMorOver`. -/
lemma splitPiMorOver_id_aux {Γ Δ : C.Obj} (A : SplitTy C Γ) (B : SplitTy C (A.obj (𝟙 Γ)))
    (σ : Δ ⟶ Γ) : (splitPiMorOver A B (𝟙 Δ) σ).left =
      eqToHom (congrArg (fun τ ↦ (splitPiOver A B τ).left) (id_comp σ)) := by
  let e := eqToIso (congrArg (splitPiOver A B) (id_comp σ))
  let target : (Over.map (𝟙 Δ)).obj (splitPiOver A B (𝟙 Δ ≫ σ)) ⟶ splitPiOver A B σ :=
    Over.homMk e.hom.left (by change e.hom.left ≫ _ = _ ≫ 𝟙 Δ; rw [Over.w, comp_id])
  have hover : splitPiMorOver A B (𝟙 Δ) σ = target := by
    apply pushforward_hom_ext (A.proj σ); rw [splitPiMorOver_uncurry]
    have hmain : ∀ (τ : Δ ⟶ Γ) (hτ : τ = σ) (m : A.obj τ ⟶ A.obj σ)
        (htop : A.toTop τ = m ≫ A.toTop σ) (hm : m = eqToHom (congrArg A.obj hτ))
        (hpb : IsPullback (A.proj τ) m (𝟙 Δ) (A.proj σ)),
        (chosenPullbackBCObj hpb (splitPiOver A B τ)).inv ≫
          (Over.map m).map ((ev (A.proj τ)).app (Over.mk (B.proj (A.toTop τ)))) ≫
          splitPiBaseHom A B m htop =
        (C.pullback (A.proj σ)).map (Over.homMk (U := (Over.map (𝟙 Δ)).obj (splitPiOver A B τ))
            (V := splitPiOver A B σ) (eqToIso (congrArg (splitPiOver A B) hτ)).hom.left
            (by subst hτ; simp)) ≫ (ev (A.proj σ)).app (Over.mk (B.proj (A.toTop σ))) := by
      rintro τ rfl m htop hm hpb; simp only [eqToHom_refl] at hm; subst hm
      have hbc : (chosenPullbackBCObj hpb (splitPiOver A B τ)).inv =
          (C.pullback (A.proj τ)).map (Over.homMk (U := (Over.map (𝟙 Δ)).obj (splitPiOver A B τ))
            (V := splitPiOver A B τ) (𝟙 _) (by simp)) ≫ (Over.mapId (A.obj τ)).inv.app _ := by
        ext; apply hom_ext (splitPiOver A B τ).hom (A.proj τ)
        · simp [Over.map]
        · apply hpb.hom_ext
          · simp only [Over.comp_left, Over.mapId_inv_app_left, comp_id,
              chosenPullbackBCObj_inv_left_snd_comp_t, assoc, chosenPullback_map_left_snd]
            simpa [comp_id] using condition (f := (splitPiOver A B τ).hom ≫ 𝟙 Δ) (g := A.proj τ)
          · simpa [Over.comp_left, Over.mapId_inv_app_left, chosenPullback_map_left_snd] using
              chosenPullbackBCObj_inv_left_snd_comp_l hpb (splitPiOver A B τ)
      rw [hbc]; ext
      simp only [splitPiBaseHom, Over.comp_left, Over.map_map_left, Over.mapId_inv_app_left,
        Over.homMk_left, eqToIso_refl, Iso.refl_hom, Over.id_left, assoc, id_comp,
        B.mor_id (A.toTop τ), eqToHom_trans, eqToHom_refl, Over.map_obj_left, Over.mk_left]
      exact congrArg (_ ≫ ·) (comp_id _)
    exact hmain (𝟙 Δ ≫ σ) (id_comp σ) (A.mor (𝟙 Δ) σ) (A.mor_comp_toTop (𝟙 Δ) σ).symm
      (A.mor_id σ) (A.isPullback (𝟙 Δ) σ)
  exact (congrArg Over.Hom.left hover).trans (over_eqToIso_hom_left (splitPiOver A B) (id_comp σ))

/-- Composition coherence helper for `splitPiMorOver`. -/
lemma splitPiMorOver_comp_aux {Γ Ξ Θ Δ : C.Obj} (A : SplitTy C Γ)
    (B : SplitTy C (A.obj (𝟙 Γ))) (θ : Ξ ⟶ Θ) (δ : Θ ⟶ Δ) (σ : Δ ⟶ Γ) :
    (splitPiMorOver A B (θ ≫ δ) σ).left =
      eqToHom (congrArg (fun τ ↦ (splitPiOver A B τ).left) (assoc θ δ σ)) ≫
        (splitPiMorOver A B θ (δ ≫ σ)).left ≫ (splitPiMorOver A B δ σ).left := by
  let P₁' := splitPiOver A B (θ ≫ δ ≫ σ)
  let target : (Over.map (θ ≫ δ)).obj (splitPiOver A B ((θ ≫ δ) ≫ σ)) ⟶ splitPiOver A B σ :=
    (Over.map (θ ≫ δ)).map (eqToIso (congrArg (splitPiOver A B) (assoc θ δ σ))).hom ≫
      (Over.mapComp θ δ).hom.app P₁' ≫ (Over.map δ).map (splitPiMorOver A B θ (δ ≫ σ)) ≫
      splitPiMorOver A B δ σ
  have hover : splitPiMorOver A B (θ ≫ δ) σ = target := by
    apply pushforward_hom_ext (A.proj σ); rw [splitPiMorOver_uncurry]
    have hmain : ∀ (τ : Ξ ⟶ Γ) (hτ : τ = θ ≫ δ ≫ σ) (m : A.obj τ ⟶ A.obj σ)
        (htop : A.toTop τ = m ≫ A.toTop σ)
        (hm : m = eqToHom (congrArg A.obj hτ) ≫ A.mor θ (δ ≫ σ) ≫ A.mor δ σ)
        (hpb : IsPullback (A.proj τ) m (θ ≫ δ) (A.proj σ)),
        (chosenPullbackBCObj hpb (splitPiOver A B τ)).inv ≫
          (Over.map m).map ((ev (A.proj τ)).app (Over.mk (B.proj (A.toTop τ)))) ≫
          splitPiBaseHom A B m htop =
        (C.pullback (A.proj σ)).map ((Over.map (θ ≫ δ)).map
            (eqToIso (congrArg (splitPiOver A B) hτ)).hom ≫ (Over.mapComp θ δ).hom.app P₁' ≫
            (Over.map δ).map (splitPiMorOver A B θ (δ ≫ σ)) ≫ splitPiMorOver A B δ σ) ≫
          (ev (A.proj σ)).app (Over.mk (B.proj (A.toTop σ))) := by
      rintro _ rfl m htop hm hpb; simp only [eqToHom_refl, id_comp] at hm; subst hm
      simp only [eqToIso_refl, Iso.refl_hom, CategoryTheory.Functor.map_id, id_comp,
        Functor.map_comp, assoc, splitPiMorOver_uncurry]
      rw [← assoc ((C.pullback (A.proj σ)).map ((Over.map δ).map _)),
        chosenPullbackBCObj_inv_naturality (A.isPullback δ σ) (splitPiMorOver A B θ (δ ≫ σ)),
        assoc ((chosenPullbackBCObj _ _).inv), ← assoc ((Over.map (A.mor δ σ)).map _),
        ← Functor.map_comp, splitPiMorOver_uncurry]
      have hbc : (C.pullback (A.proj σ)).map ((Over.mapComp θ δ).hom.app P₁') ≫
          (chosenPullbackBCObj (A.isPullback δ σ) ((Over.map θ).obj P₁')).inv ≫
          (Over.map (A.mor δ σ)).map ((chosenPullbackBCObj (A.isPullback θ (δ ≫ σ)) P₁').inv) =
          (chosenPullbackBCObj hpb P₁').inv ≫ (Over.mapComp (A.mor θ (δ ≫ σ)) (A.mor δ σ)).hom.app
            ((C.pullback (A.proj (θ ≫ δ ≫ σ))).obj P₁') := by
        have hfst : ((C.pullback (A.proj σ)).map ((Over.mapComp θ δ).hom.app P₁')).left ≫
            fst ((P₁'.hom ≫ θ) ≫ δ) (A.proj σ) = fst (P₁'.hom ≫ θ ≫ δ) (A.proj σ) := by
          simpa using chosenPullback_map_left_fst (A.proj σ) ((Over.mapComp θ δ).hom.app P₁')
        have hsnd := chosenPullback_map_left_snd (A.proj σ) ((Over.mapComp θ δ).hom.app P₁')
        let Q₁ := (Over.map θ).obj P₁'; let hpbδ := A.isPullback δ σ
        have hb1 := chosenPullbackBCObj_inv_left_fst hpbδ Q₁
        have hb2 := chosenPullbackBCObj_inv_left_snd_comp_t hpbδ Q₁
        have hb3 := chosenPullbackBCObj_inv_left_snd_comp_l hpbδ Q₁
        dsimp only [Q₁, Over.map_obj_hom, Functor.comp_obj] at hsnd hb1 hb2 hb3
        ext; apply hom_ext P₁'.hom (A.proj (θ ≫ δ ≫ σ))
        · simp only [Over.comp_left, Over.map_map_left, Over.mapComp_hom_app_left, LCCC.pullback,
            assoc, chosenPullbackBCObj_inv_left_fst, hb1, hfst]
          exact (chosenPullbackBCObj_inv_left_fst hpb P₁').symm.trans
            (congrArg ((chosenPullbackBCObj hpb P₁').inv.left ≫ ·) (id_comp _).symm)
        · apply (A.isPullback θ (δ ≫ σ)).hom_ext
          · simp only [Over.comp_left, Over.map_map_left, Over.mapComp_hom_app_left, LCCC.pullback,
              assoc, chosenPullbackBCObj_inv_left_snd_comp_t, reassoc_of% hb1, reassoc_of% hfst]
            exact (chosenPullbackBCObj_inv_left_snd_comp_t hpb P₁').symm.trans
              (congrArg ((chosenPullbackBCObj hpb P₁').inv.left ≫ ·) (id_comp _).symm)
          · apply (A.isPullback δ σ).hom_ext
            · simp only [Over.comp_left, Over.map_map_left, Over.mapComp_hom_app_left,
                LCCC.pullback, assoc, chosenPullbackBCObj_inv_left_snd_comp_l_assoc, hb2,
                reassoc_of% hfst]
              rw [← A.w θ (δ ≫ σ)]
              exact (chosenPullbackBCObj_inv_left_snd_comp_t_assoc hpb P₁' θ).symm.trans
                (congrArg ((chosenPullbackBCObj hpb P₁').inv.left ≫ ·) (id_comp _).symm)
            · simp only [Over.comp_left, Over.map_map_left, Over.mapComp_hom_app_left,
                LCCC.pullback, assoc, chosenPullbackBCObj_inv_left_snd_comp_l_assoc, hb3, hsnd]
              exact (chosenPullbackBCObj_inv_left_snd_comp_l hpb P₁').symm.trans
                (congrArg ((chosenPullbackBCObj hpb P₁').inv.left ≫ ·) (id_comp _).symm)
      dsimp only [P₁'] at hbc; simp only [Functor.map_comp, assoc]
      rw [reassoc_of% hbc]
      ext; simp only [splitPiBaseHom, Over.comp_left, Over.map_map_left, Over.homMk_left,
        Over.mapComp_hom_app_left, assoc]
      refine congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ?_).trans (id_comp _).symm)
      rw [B.mor_comp (A.mor θ (δ ≫ σ)) (A.mor δ σ) (A.toTop σ), eqToHom_trans_assoc]
      simpa only [assoc] using B.mor_comp_eqToHom_mid (X := B.obj (A.toTop (θ ≫ δ ≫ σ)))
        (A.mor_comp_toTop δ σ).symm (A.mor θ (δ ≫ σ)) (B.mor (A.mor δ σ) (A.toTop σ))
        (by rw [A.mor_comp_toTop, A.mor_comp_toTop]) (by rw [A.mor_comp_toTop])
    exact hmain ((θ ≫ δ) ≫ σ) (assoc θ δ σ) (A.mor (θ ≫ δ) σ) (A.mor_comp_toTop (θ ≫ δ) σ).symm
      (A.mor_comp θ δ σ) (A.isPullback (θ ≫ δ) σ)
  rw [congrArg Over.Hom.left hover]
  simp only [target, P₁', Over.comp_left, Over.map_map_left, Over.mapComp_hom_app_left]
  rw [over_eqToIso_hom_left (splitPiOver A B) (assoc θ δ σ)]
  exact congrArg (eqToHom _ ≫ ·) (id_comp _)

/-- Dependent product `Π A B` in `splitCwF C`. -/
@[expose] noncomputable def splitPiTy {Γ : C.Obj} (A : SplitTy C Γ)
    (B : SplitTy C (A.obj (𝟙 Γ))) : SplitTy C Γ where
  obj σ := (splitPiOver A B σ).left
  proj σ := (splitPiOver A B σ).hom
  mor δ σ := (splitPiMorOver A B δ σ).left
  isPullback {Θ Δ} δ σ := by
    let P₁ := splitPiOver A B (δ ≫ σ); let P₂ := splitPiOver A B σ
    let Q := (C.pullback δ).obj P₂; let f₁ := A.proj (δ ≫ σ); let f₂ := A.proj σ
    let α : P₁ ⟶ Q := (mapPullbackAdj δ).homEquiv P₁ P₂ (splitPiMorOver A B δ σ)
    have hα_counit : (Over.map δ).map α ≫ (mapPullbackAdj δ).counit.app P₂ =
        splitPiMorOver A B δ σ := by
      have h := ((mapPullbackAdj δ).homEquiv P₁ P₂).symm_apply_apply (splitPiMorOver A B δ σ)
      rw [Adjunction.homEquiv_counit] at h; exact h
    have hB := isPullback_B_mor_A A B δ σ
    let ev₂ := (ev f₂).app (Over.mk (B.proj (A.toTop σ)))
    let ev₁ := (ev f₁).app (Over.mk (B.proj (A.toTop (δ ≫ σ))))
    let βSrc := (chosenPullbackBCObj (A.isPullback δ σ) Q).hom ≫
      (C.pullback f₂).map ((mapPullbackAdj δ).counit.app P₂) ≫ ev₂
    let βMap : (C.pullback f₁).obj Q ⟶ Over.mk (B.proj (A.toTop (δ ≫ σ))) :=
      Over.homMk (hB.lift ((C.pullback f₁).obj Q).hom βSrc.left
        (by simpa [βSrc, Over.comp_left, Over.map] using (Over.w βSrc).symm)) (hB.lift_fst _ _ _)
    let β : Q ⟶ P₁ := pushforwardCurry (f := f₁) βMap
    have hβev : (C.pullback f₁).map β ≫ ev₁ = βMap := pushforward_uncurry_curry' f₁ βMap
    have hβα : β ≫ α = 𝟙 Q := by
      apply ((mapPullbackAdj δ).homEquiv _ P₂).symm.injective; apply pushforward_hom_ext f₂
      have h1 : ((mapPullbackAdj δ).homEquiv _ P₂).symm (β ≫ α) =
          (Over.map δ).map β ≫ splitPiMorOver A B δ σ := by
        rw [Adjunction.homEquiv_counit, Functor.map_comp, assoc, hα_counit]
      have h2 : ((mapPullbackAdj δ).homEquiv _ P₂).symm (𝟙 _) = (mapPullbackAdj δ).counit.app P₂ :=
        by simp [Adjunction.homEquiv_counit]
      rw [h1, h2, Functor.map_comp, assoc, splitPiMorOver_uncurry, ← assoc ((C.pullback f₂).map _),
        chosenPullbackBCObj_inv_naturality (A.isPullback δ σ) β, assoc,
        ← assoc ((Over.map (A.mor δ σ)).map _), ← Functor.map_comp, hβev]
      ext; dsimp [βMap, βSrc, splitPiBaseHom]; simp only [Over.homMk_left, hB.lift_snd]
      simp [← assoc, ev₂, ev_def]
    have hαβ : α ≫ β = 𝟙 P₁ := by
      apply pushforward_hom_ext f₁
      rw [Functor.map_comp, assoc, hβev, CategoryTheory.Functor.map_id, id_comp]
      ext; apply hB.hom_ext
      · have hw₁ : βMap.left ≫ B.proj (A.toTop (δ ≫ σ)) = ((C.pullback f₁).obj Q).hom := Over.w βMap
        rw [Over.comp_left, assoc, hw₁, Over.w ((C.pullback f₁).map α)]; exact (Over.w ev₁).symm
      · rw [Over.comp_left, assoc]
        change Over.Hom.left ((C.pullback f₁).map α) ≫
            hB.lift _ _ _ ≫ eqToHom _ ≫ B.mor (A.mor δ σ) (A.toTop σ) = _
        rw [hB.lift_snd]
        have htotal : (Over.map (A.mor δ σ)).map ((C.pullback f₁).map α) ≫ βSrc =
            (Over.map (A.mor δ σ)).map ev₁ ≫
              splitPiBaseHom A B (A.mor δ σ) (A.mor_comp_toTop δ σ).symm := by
          dsimp only [βSrc]
          rw [← assoc ((Over.map (A.mor δ σ)).map _),
            chosenPullbackBCObj_hom_naturality (A.isPullback δ σ) α, assoc,
            ← assoc ((C.pullback f₂).map _), ← Functor.map_comp, hα_counit,
            splitPiMorOver_uncurry, ← assoc]
          dsimp only [P₁]; rw [Iso.hom_inv_id, id_comp]
        simpa [βSrc, Over.comp_left, assoc, splitPiBaseHom, ev₁, ev_def]
          using congrArg CommaMorphism.left htotal
    exact IsPullback.of_iso' (ChosenPullbacksAlong.isPullback P₂.hom δ).flip
      ((Over.forget Θ).mapIso ⟨α, β, hαβ, hβα⟩) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [P₁])
      (by exact (congrArg CommaMorphism.left hα_counit).trans (comp_id _).symm)
      (by simp) (by simp [P₂])
  mor_id σ := splitPiMorOver_id_aux A B σ
  mor_comp θ δ σ := splitPiMorOver_comp_aux A B θ δ σ

/-- Strict substitution stability of `splitPiTy`. -/
lemma splitPiTy_subst {Δ Γ : C.Obj} (γ : Δ ⟶ Γ) (A : SplitTy C Γ) (B : SplitTy C (A.obj (𝟙 Γ))) :
    (splitPiTy A B).subst γ = splitPiTy (A.subst γ) (B.subst (A.liftMor γ)) := by
  have hover : ∀ {Θ : C.Obj} (σ : Θ ⟶ Δ),
      splitPiOver A B (σ ≫ γ) = splitPiOver (A.subst γ) (B.subst (A.liftMor γ)) σ := fun σ ↦
    congrArg (fun k : A.obj (σ ≫ γ) ⟶ A.obj (𝟙 Γ) ↦
      (C.pushforward (A.proj (σ ≫ γ))).obj (Over.mk (B.proj k))) (A.subst_toTop γ σ).symm
  refine SplitTy.ext (fun σ ↦ congrArg Comma.left (hover σ)) (fun σ ↦ by
    have aux : ∀ {X : C.Obj} {U V : Over X} (h : U = V),
        eqToHom (congrArg Comma.left h).symm ≫ U.hom = V.hom := by rintro _ _ _ rfl; simp
    exact aux (hover σ)) fun δ σ ↦ ?_
  let m : A.obj ((δ ≫ σ) ≫ γ) ⟶ A.obj (σ ≫ γ) := (A.subst γ).mor δ σ
  let k₁ : A.obj ((δ ≫ σ) ≫ γ) ⟶ A.obj (𝟙 Γ) := (A.subst γ).toTop (δ ≫ σ) ≫ A.liftMor γ
  let k₂ : A.obj (σ ≫ γ) ⟶ A.obj (𝟙 Γ) := (A.subst γ).toTop σ ≫ A.liftMor γ
  have hmk : k₁ = m ≫ k₂ :=
    (congrArg (· ≫ A.liftMor γ) ((A.subst γ).mor_comp_toTop δ σ).symm).trans (assoc _ _ _)
  have aux : ∀ (τ : _ ⟶ Γ) (hτ : τ = δ ≫ σ ≫ γ) (m' : A.obj τ ⟶ A.obj (σ ≫ γ))
      (hm : m' = eqToHom (congrArg A.obj hτ) ≫ A.mor δ (σ ≫ γ))
      (hpb : IsPullback (A.proj τ) m' δ (A.proj (σ ≫ γ)))
      (j₁ : A.obj τ ⟶ A.obj (𝟙 Γ)) (hj₁ : A.toTop τ = j₁)
      (j₂ : A.obj (σ ≫ γ) ⟶ A.obj (𝟙 Γ)) (hj₂ : A.toTop (σ ≫ γ) = j₂) (hj : j₁ = m' ≫ j₂),
      (eqToHom (congrArg (fun t ↦ (splitPiOver A B t).left) hτ) ≫
        (splitPiMorOver A B δ (σ ≫ γ)).left) ≫ eqToHom (congrArg (fun k ↦
          ((C.pushforward (A.proj (σ ≫ γ))).obj (Over.mk (B.proj k))).left) hj₂) =
      eqToHom (congrArg (fun k ↦
          ((C.pushforward (A.proj τ)).obj (Over.mk (B.proj k))).left) hj₁) ≫
        (pushforwardCurry (f := A.proj (σ ≫ γ))
          ((chosenPullbackBCObj hpb ((C.pushforward (A.proj τ)).obj (Over.mk (B.proj j₁)))).inv ≫
            (Over.map m').map ((ev (A.proj τ)).app (Over.mk (B.proj j₁))) ≫
            Over.homMk (V := Over.mk (B.proj j₂)) (eqToHom (congrArg B.obj hj) ≫ B.mor m' j₂)
              (by dsimp [Over.map]; rw [assoc, ← B.w, B.eqToHom_proj_assoc hj]))).left := by
    rintro _ rfl m' hm hpb _ rfl _ rfl hj
    simp only [eqToHom_refl, id_comp] at hm; subst hm; simp [splitPiMorOver, splitPiBaseHom]
  refine (aux ((δ ≫ σ) ≫ γ) (assoc δ σ γ) m rfl ((A.subst γ).isPullback δ σ)
    k₁ (A.subst_toTop γ (δ ≫ σ)).symm k₂ (A.subst_toTop γ σ).symm hmk).trans ?_
  congr 1; apply congrArg CommaMorphism.left; dsimp [splitPiMorOver, splitPiBaseHom]
  congr 1; congr 1; congr 1; ext; exact (eqToHom_trans_assoc _ _ (B.mor m k₂)).symm

/-- Currying bijection `SplitTm C Γ (splitPiTy A B) ≃ SplitTm C (A.obj (𝟙 Γ)) B`. -/
@[expose] noncomputable def splitPiEquiv {Γ : C.Obj} (A : SplitTy C Γ)
    (B : SplitTy C (A.obj (𝟙 Γ))) :
    SplitTm C Γ (splitPiTy A B) ≃ SplitTm C (A.obj (𝟙 Γ)) B where
  toFun f :=
    let gOver : Over.mk (𝟙 (A.obj (𝟙 Γ))) ⟶ Over.mk (B.proj (A.toTop (𝟙 Γ))) :=
      (pullbackTopIso (A.proj (𝟙 Γ))).inv ≫
        (C.pullback (A.proj (𝟙 Γ))).map (Over.homMk f.sec f.sec_proj) ≫
        (ev (A.proj (𝟙 Γ))).app (Over.mk (B.proj (A.toTop (𝟙 Γ))))
    ⟨gOver.left ≫ eqToHom (congrArg B.obj A.toTop_id),
      by rw [assoc, B.eqToHom_proj A.toTop_id]; exact Over.w gOver⟩
  invFun g :=
    let fOver : Over.mk (𝟙 Γ) ⟶ splitPiOver A B (𝟙 Γ) :=
      pushforwardCurry (f := A.proj (𝟙 Γ)) ((pullbackTopIso (A.proj (𝟙 Γ))).hom ≫
        Over.homMk (g.sec ≫ eqToHom (congrArg B.obj A.toTop_id.symm))
          (by dsimp [Over.mk]; rw [assoc, B.eqToHom_proj A.toTop_id.symm, g.sec_proj]))
    ⟨fOver.left, Over.w fOver⟩
  left_inv f := by
    ext; dsimp only; let p := A.proj (𝟙 Γ); let Bt := Over.mk (B.proj (A.toTop (𝟙 Γ)))
    let fOver : Over.mk (𝟙 Γ) ⟶ splitPiOver A B (𝟙 Γ) := Over.homMk f.sec f.sec_proj
    let gOver : Over.mk (𝟙 (A.obj (𝟙 Γ))) ⟶ Bt :=
      (pullbackTopIso p).inv ≫ (C.pullback p).map fOver ≫ (ev p).app Bt
    have h1 : (pullbackTopIso p).hom ≫ Over.homMk (U := Over.mk (𝟙 (A.obj (𝟙 Γ)))) (V := Bt)
        ((gOver.left ≫ eqToHom (congrArg B.obj A.toTop_id)) ≫
          eqToHom (congrArg B.obj A.toTop_id.symm))
        (by dsimp [Bt, Over.mk]
            rw [assoc, assoc, B.eqToHom_proj A.toTop_id.symm, B.eqToHom_proj A.toTop_id]
            exact Over.w gOver) = (C.pullback p).map fOver ≫ (ev p).app Bt := by
      ext; simp only [gOver, Over.comp_left, Over.homMk_left, assoc, eqToHom_trans, eqToHom_refl,
        comp_id]
      rw [← assoc (pullbackTopIso p).hom.left, ← Over.comp_left, Iso.hom_inv_id, Over.id_left,
        id_comp]
    exact congrArg CommaMorphism.left ((congrArg (pushforwardCurry (f := p)) h1).trans
      (pushforward_curry_uncurry' p fOver))
  right_inv g := by
    ext; dsimp only; let p := A.proj (𝟙 Γ); let Bt := Over.mk (B.proj (A.toTop (𝟙 Γ)))
    let gOver : Over.mk (𝟙 (A.obj (𝟙 Γ))) ⟶ Bt :=
      Over.homMk (g.sec ≫ eqToHom (congrArg B.obj A.toTop_id.symm))
        (by dsimp [Bt, Over.mk]; rw [assoc, B.eqToHom_proj A.toTop_id.symm, g.sec_proj])
    let fOver : Over.mk (𝟙 Γ) ⟶ splitPiOver A B (𝟙 Γ) :=
      pushforwardCurry (f := p) ((pullbackTopIso p).hom ≫ gOver)
    have hη : (Over.homMk fOver.left (Over.w fOver) : Over.mk (𝟙 Γ) ⟶ splitPiOver A B (𝟙 Γ)) =
        fOver := by ext; rfl
    change ((pullbackTopIso p).inv ≫ (C.pullback p).map (Over.homMk fOver.left (Over.w fOver) :
        Over.mk (𝟙 Γ) ⟶ splitPiOver A B (𝟙 Γ)) ≫ (ev p).app _).left ≫
      eqToHom (congrArg B.obj A.toTop_id) = g.sec
    rw [hη, pushforward_uncurry_curry' p, Iso.inv_hom_id_assoc]; simp [gOver, assoc]

/-- Naturality of `splitPiEquiv` under substitution (`pi_app_subst`). -/
lemma splitPi_app_subst {Δ Γ : C.Obj} {A : SplitTy C Γ} {B : SplitTy C (A.obj (𝟙 Γ))}
    (f : SplitTm C Γ (splitPiTy A B)) (γ : Δ ⟶ Γ) :
    splitPiEquiv (A.subst γ) (B.subst (A.liftMor γ)) ((f.subst γ).cast (splitPiTy_subst γ A B)) =
      (splitPiEquiv A B f).subst (A.liftMor γ) := by
  ext
  change (splitPiEquiv (A.subst γ) (B.subst (A.liftMor γ))
      ((f.subst γ).cast (splitPiTy_subst γ A B))).sec =
    (splitPiEquiv A B f).evalAt (𝟙 ((A.subst γ).obj (𝟙 Δ)) ≫ A.liftMor γ)
  apply (B.isPullback_toTop (𝟙 ((A.subst γ).obj (𝟙 Δ)) ≫ A.liftMor γ)).hom_ext
  · exact (splitPiEquiv _ _ _).sec_proj.trans (SplitTm.evalAt_proj _ _).symm
  · rw [SplitTm.evalAt_toTop]; conv_rhs => rw [id_comp]
    let g := 𝟙 Δ ≫ γ; let p₁ := A.proj g; let p₀ := A.proj (𝟙 Γ)
    let B₁ := Over.mk (B.proj (A.toTop g)); let B₀ := Over.mk (B.proj (A.toTop (𝟙 Γ)))
    let f'sec : (Over.mk (𝟙 Δ)).left ⟶
        (splitPiOver (A.subst γ) (B.subst (A.liftMor γ)) (𝟙 Δ)).left :=
      ((f.subst γ).cast (splitPiTy_subst γ A B)).sec
    let f'over : Over.mk (𝟙 Δ) ⟶ splitPiOver (A.subst γ) (B.subst (A.liftMor γ)) (𝟙 Δ) :=
      Over.homMk f'sec ((f.subst γ).cast (splitPiTy_subst γ A B)).sec_proj
    let gL : (A.subst γ).obj (𝟙 Δ) ⟶ B.obj ((A.subst γ).toTop (𝟙 Δ) ≫ A.liftMor γ) :=
      ((pullbackTopIso p₁).inv ≫ (C.pullback p₁).map f'over ≫
        (ev p₁).app (Over.mk ((B.subst (A.liftMor γ)).proj ((A.subst γ).toTop (𝟙 Δ))))).left
    have hLtop : (gL ≫ eqToHom (congrArg B.obj (congrArg (· ≫ A.liftMor γ) (A.subst γ).toTop_id))) ≫
        B.toTop (𝟙 ((A.subst γ).obj (𝟙 Δ)) ≫ A.liftMor γ) =
        gL ≫ B.toTop ((A.subst γ).toTop (𝟙 Δ) ≫ A.liftMor γ) :=
      (assoc _ _ _).trans
        (congrArg (gL ≫ ·) (B.eqToHom_toTop (congrArg (· ≫ A.liftMor γ) (A.subst γ).toTop_id)))
    refine hLtop.trans ?_
    let f₁s : (Over.mk (𝟙 Δ)).left ⟶ (splitPiOver A B g).left := f.evalAt g
    let f₀s : (Over.mk (𝟙 Γ)).left ⟶ (splitPiOver A B (𝟙 Γ)).left := f.sec
    let f₁ : Over.mk (𝟙 Δ) ⟶ splitPiOver A B g := Over.homMk f₁s (f.evalAt_proj g)
    let f₀ : Over.mk (𝟙 Γ) ⟶ splitPiOver A B (𝟙 Γ) := Over.homMk f₀s f.sec_proj
    let mOver : (Over.map g).obj (Over.mk (𝟙 Δ)) ⟶ Over.mk (𝟙 Γ) := Over.homMk g (by simp)
    have hsq : (Over.map g).map f₁ ≫ (Over.map g).map
        (eqToIso (congrArg (splitPiOver A B) (comp_id g).symm)).hom ≫
        splitPiMorOver A B g (𝟙 Γ) = mOver ≫ f₀ := by
      ext
      exact (congrArg (f₁s ≫ ·) (congrArg (· ≫ (splitPiMorOver A B g (𝟙 Γ)).left)
        (over_eqToIso_hom_left (splitPiOver A B) (comp_id g).symm))).trans (f.evalAt_toTop g)
    have hpb := congrArg (· ≫ (ev p₀).app B₀) (congrArg (C.pullback p₀).map hsq)
    dsimp only [p₀, B₀] at hpb; simp only [Functor.map_comp, assoc, splitPiMorOver_uncurry] at hpb
    have hcomp : Over.homMk (A.toTop g) (by simp) ≫ (pullbackTopIso p₀).inv =
        (Over.map (A.toTop g)).map (pullbackTopIso p₁).inv ≫
          (chosenPullbackBCObj (A.isPullback_toTop g) (Over.mk (𝟙 Δ))).hom ≫
          (C.pullback p₀).map mOver := by
      have hfst := chosenPullback_map_left_fst p₀ mOver
      have hsnd := chosenPullback_map_left_snd p₀ mOver
      have hbc1 := chosenPullbackBCObj_hom_left_fst (A.isPullback_toTop g) (Over.mk (𝟙 Δ))
      have hbc2 := chosenPullbackBCObj_hom_left_snd (A.isPullback_toTop g) (Over.mk (𝟙 Δ))
      dsimp only [Over.mk_hom, Over.map_obj_hom, p₀, p₁, mOver] at hfst hsnd hbc1 hbc2; ext
      · simp only [LCCC.pullback, Over.comp_left, Over.homMk_left, Over.map_map_left, assoc,
          pullbackTopIso, Over.isoMk_inv_left, p₀, p₁, mOver, hfst, reassoc_of% hbc1, lift_fst,
          lift_fst_assoc, A.toTop_proj]
      · simp only [LCCC.pullback, Over.comp_left, Over.homMk_left, Over.map_map_left, assoc,
          pullbackTopIso, Over.isoMk_inv_left, p₀, p₁, mOver, hsnd, hbc2, lift_snd, lift_snd_assoc]
        exact (comp_id _).trans (id_comp _).symm
    have hpb' : (pullbackTopIso p₁).inv.left ≫ ((C.pullback p₁).map f₁).left ≫
        ((ev p₁).app B₁).left ≫ B.toTop (A.toTop g) = A.toTop g ≫ (pullbackTopIso p₀).inv.left ≫
        ((C.pullback p₀).map f₀).left ≫ ((ev p₀).app B₀).left ≫
        eqToHom (congrArg B.obj A.toTop_id) := by
      have hbc : ∀ (τ : Δ ⟶ Γ) (hτ : τ = g) (m : A.obj τ ⟶ A.obj (𝟙 Γ))
          (htop : A.toTop τ = m ≫ A.toTop (𝟙 Γ))
          (hm : m = eqToHom (congrArg A.obj hτ) ≫ A.toTop g)
          (hpb₁ : IsPullback (A.proj τ) m g p₀),
          (chosenPullbackBCObj (A.isPullback_toTop g) (Over.mk (𝟙 Δ))).hom ≫
          (C.pullback p₀).map
            ((Over.map g).map (f₁ ≫ (eqToIso (congrArg (splitPiOver A B) hτ.symm)).hom)) ≫
          (chosenPullbackBCObj hpb₁ (splitPiOver A B τ)).inv ≫
          (Over.map m).map ((ev (A.proj τ)).app (Over.mk (B.proj (A.toTop τ)))) ≫
          splitPiBaseHom A B m htop ≫ Over.homMk (V := Over.mk (B.proj (𝟙 (A.obj (𝟙 Γ)))))
            (eqToHom (congrArg B.obj A.toTop_id)) (by dsimp; exact B.eqToHom_proj A.toTop_id) =
          (Over.map (A.toTop g)).map ((C.pullback p₁).map f₁ ≫ (ev p₁).app B₁) ≫
          Over.homMk (V := Over.mk (B.proj (𝟙 (A.obj (𝟙 Γ))))) (B.toTop (A.toTop g))
            (by dsimp [Over.map]; exact B.toTop_proj (A.toTop g)) := by
        rintro _ rfl m htop hm hpb₁; simp only [eqToHom_refl, id_comp] at hm; subst hm
        simp only [eqToIso_refl, Iso.refl_hom, comp_id]
        rw [reassoc_of% chosenPullbackBCObj_inv_naturality hpb₁ f₁]
        have hcancel : (chosenPullbackBCObj (A.isPullback_toTop g) (Over.mk (𝟙 Δ))).hom ≫
            (chosenPullbackBCObj hpb₁ (Over.mk (𝟙 Δ))).inv = 𝟙 _ := by
          ext; exact hom_ext (𝟙 Δ) p₁ (by simp) (hpb₁.hom_ext (by simp) (by simp))
        rw [← assoc (chosenPullbackBCObj _ _).hom, hcancel]; refine (id_comp _).trans ?_
        ext; simp only [splitPiBaseHom, Functor.map_comp, Over.comp_left, Over.map_map_left,
          Over.homMk_left, assoc]
        congr 1; congr 1
        rw [← B.eqToHom_mor rfl A.toTop_id, eqToHom_trans_assoc]; simp [SplitTy.toTop]
      have hstepL := congrArg (fun x ↦ ((Over.map (A.toTop g)).map (pullbackTopIso p₁).inv ≫
          (chosenPullbackBCObj (A.isPullback_toTop g) (Over.mk (𝟙 Δ))).hom ≫ x ≫
          Over.homMk (V := Over.mk (B.proj (𝟙 (A.obj (𝟙 Γ)))))
            (eqToHom (congrArg B.obj A.toTop_id)) (by dsimp; exact B.eqToHom_proj A.toTop_id)).left)
        hpb
      have hbcL := congrArg CommaMorphism.left (hbc (g ≫ 𝟙 Γ) (comp_id g) (A.mor g (𝟙 Γ))
        (A.mor_comp_toTop g (𝟙 Γ)).symm (by dsimp [SplitTy.toTop]; simp) (A.isPullback g (𝟙 Γ)))
      have hcompL := congrArg CommaMorphism.left hcomp
      simp only [Functor.map_comp, Over.comp_left, Over.map_map_left, Over.homMk_left, assoc]
        at hstepL hbcL hcompL
      rw [← reassoc_of% hcompL, hbcL] at hstepL; exact hstepL
    have hLHS : gL ≫ B.toTop ((A.subst γ).toTop (𝟙 Δ) ≫ A.liftMor γ) =
        (pullbackTopIso p₁).inv.left ≫ ((C.pullback p₁).map f₁).left ≫
        ((ev p₁).app B₁).left ≫ B.toTop (A.toTop g) := by
      have aux : ∀ (k : A.obj g ⟶ A.obj (𝟙 Γ)) (hk : A.toTop g = k)
          (s : Δ ⟶ ((C.pushforward p₁).obj (Over.mk (B.proj k))).left)
          (hs : s ≫ ((C.pushforward p₁).obj (Over.mk (B.proj k))).hom = 𝟙 Δ)
          (hs_eq : s = f₁s ≫ eqToHom (congrArg
            (fun j ↦ ((C.pushforward p₁).obj (Over.mk (B.proj j))).left) hk)),
          ((pullbackTopIso p₁).inv ≫ (C.pullback p₁).map (Over.homMk s hs : Over.mk (𝟙 Δ) ⟶ _) ≫
            (ev p₁).app (Over.mk (B.proj k))).left ≫ B.toTop k =
          (pullbackTopIso p₁).inv.left ≫ ((C.pullback p₁).map f₁).left ≫
          ((ev p₁).app B₁).left ≫ B.toTop (A.toTop g) := by
        rintro _ rfl s hs hs_eq; simp only [eqToHom_refl, comp_id] at hs_eq; subst hs_eq
        simp only [Over.comp_left, assoc]; rfl
      exact aux ((A.subst γ).toTop (𝟙 Δ) ≫ A.liftMor γ) (A.subst_toTop γ (𝟙 Δ)).symm
        f'sec f'over.w (SplitTm.cast_sec _ _)
    have hfin := hLHS.trans hpb'
    dsimp only [splitPiEquiv]; simp only [Over.comp_left, assoc]; exact hfin

/-- Helper adapting `splitPi_app_subst` to an arbitrary lifting morphism `l = A.liftMor γ`. -/
lemma splitPi_app_subst_gen {Δ Γ : C.Obj} {A : SplitTy C Γ} {B : SplitTy C (A.obj (𝟙 Γ))}
    (f : SplitTm C Γ (splitPiTy A B)) (γ : Δ ⟶ Γ)
    (l : (A.subst γ).obj (𝟙 Δ) ⟶ A.obj (𝟙 Γ)) (hl : l = A.liftMor γ)
    (hTy : (splitPiTy A B).subst γ = splitPiTy (A.subst γ) (B.subst l)) :
    splitPiEquiv (A.subst γ) (B.subst l) ((f.subst γ).cast hTy) = (splitPiEquiv A B f).subst l := by
  subst hl; exact splitPi_app_subst f γ

end PiFormer

section IdFormer

open Limits (equalizer)

variable {C : LCCC.{v, u}}

private lemma equalizer_eqToHom_ι {X Y : C.Obj} {f₁ f₂ g₁ g₂ : X ⟶ Y} (hf : f₁ = f₂)
    (hg : g₁ = g₂) : eqToHom (by subst hf hg; rfl : equalizer f₁ g₁ = equalizer f₂ g₂) ≫
      equalizer.ι f₂ g₂ = equalizer.ι f₁ g₁ := by subst hf hg; simp

/-- Transporting `equalizer.ι` along an indexed family of parallel pairs. -/
lemma equalizer_eqToHom_ι_dep {α : Type*} {X : C.Obj} {Y : α → C.Obj}
    (f g : ∀ a, X ⟶ Y a) {a b : α} (h : a = b) :
    eqToHom (congrArg (fun k ↦ equalizer (f k) (g k)) h) ≫ equalizer.ι (f b) (g b) =
      equalizer.ι (f a) (g a) := by subst h; simp

/-- Extensional identity type `I_A(a, b)` in `splitCwF C`, realized by equalizers. -/
@[expose] noncomputable def splitIdTy {Γ : C.Obj} {A : SplitTy C Γ} (a b : SplitTm C Γ A) :
    SplitTy C Γ where
  obj σ := equalizer (a.evalAt σ) (b.evalAt σ); proj σ := equalizer.ι (a.evalAt σ) (b.evalAt σ)
  mor δ σ := equalizer.lift (equalizer.ι (a.evalAt (δ ≫ σ)) (b.evalAt (δ ≫ σ)) ≫ δ)
    (by rw [assoc, assoc, ← a.evalAt_comp_mor δ σ, ← b.evalAt_comp_mor δ σ, ← assoc,
          equalizer.condition, assoc])
  isPullback δ σ :=
    { w := (equalizer.lift_ι _ _).symm
      isLimit' := ⟨Limits.PullbackCone.IsLimit.mk (equalizer.lift_ι _ _).symm
        (fun s ↦ equalizer.lift s.fst ((A.isPullback δ σ).hom_ext
          (by rw [assoc, a.evalAt_proj, assoc, b.evalAt_proj])
          (by rw [assoc, a.evalAt_comp_mor, assoc, b.evalAt_comp_mor, ← assoc s.fst, s.condition,
                assoc, equalizer.condition, ← assoc s.snd, ← s.condition, assoc])))
        (fun _ ↦ equalizer.lift_ι _ _)
        (fun s ↦ equalizer.hom_ext (by
          rw [assoc, equalizer.lift_ι, equalizer.lift_ι_assoc, s.condition]))
        (fun _ _ hm₁ _ ↦ equalizer.hom_ext (by rw [equalizer.lift_ι, hm₁]))⟩ }
  mor_id σ := equalizer.hom_ext (by
    rw [equalizer.lift_ι, comp_id]
    exact (equalizer_eqToHom_ι_dep a.evalAt b.evalAt (id_comp σ)).symm)
  mor_comp θ δ σ := equalizer.hom_ext (by
    simp only [assoc, equalizer.lift_ι, equalizer.lift_ι_assoc]
    exact (congrArg (· ≫ θ ≫ δ)
      (equalizer_eqToHom_ι_dep a.evalAt b.evalAt (assoc θ δ σ))).symm.trans (assoc _ _ _))

/-- Strict substitution stability of `splitIdTy`. -/
lemma splitIdTy_subst {Δ Γ : C.Obj} (γ : Δ ⟶ Γ) {A : SplitTy C Γ} (a b : SplitTm C Γ A) :
    (splitIdTy a b).subst γ = splitIdTy (a.subst γ) (b.subst γ) := by
  have heq : ∀ {Θ : C.Obj} (σ : Θ ⟶ Δ), equalizer (a.evalAt (σ ≫ γ)) (b.evalAt (σ ≫ γ)) =
      equalizer ((a.subst γ).evalAt σ) ((b.subst γ).evalAt σ) := fun σ ↦ by
    have h1 := (SplitTm.evalAt_subst a γ σ).symm; have h2 := (SplitTm.evalAt_subst b γ σ).symm
    change equalizer (a.evalAt (σ ≫ γ)) (b.evalAt (σ ≫ γ)) =
      equalizer ((a.subst γ).evalAt σ : _ ⟶ A.obj (σ ≫ γ)) ((b.subst γ).evalAt σ)
    rw [h1, h2]; rfl
  refine SplitTy.ext (fun σ ↦ heq σ) (fun σ ↦ equalizer_eqToHom_ι (Y := A.obj (σ ≫ γ))
    (SplitTm.evalAt_subst a γ σ) (SplitTm.evalAt_subst b γ σ)) fun δ σ ↦ equalizer.hom_ext ?_
  change ((eqToHom (congrArg (fun k ↦ equalizer (a.evalAt k) (b.evalAt k)) (assoc δ σ γ)) ≫
      equalizer.lift (equalizer.ι (a.evalAt (δ ≫ σ ≫ γ)) (b.evalAt (δ ≫ σ ≫ γ)) ≫ δ) _) ≫
      eqToHom (heq σ)) ≫ equalizer.ι ((a.subst γ).evalAt σ) ((b.subst γ).evalAt σ) =
    (eqToHom (heq (δ ≫ σ)) ≫ equalizer.lift
        (equalizer.ι ((a.subst γ).evalAt (δ ≫ σ)) ((b.subst γ).evalAt (δ ≫ σ)) ≫ δ) _) ≫
      equalizer.ι ((a.subst γ).evalAt σ) ((b.subst γ).evalAt σ)
  have hσ : eqToHom (heq σ) ≫ equalizer.ι ((a.subst γ).evalAt σ) ((b.subst γ).evalAt σ) =
      equalizer.ι (a.evalAt (σ ≫ γ)) (b.evalAt (σ ≫ γ)) := equalizer_eqToHom_ι (Y := A.obj (σ ≫ γ))
    (SplitTm.evalAt_subst a γ σ).symm (SplitTm.evalAt_subst b γ σ).symm
  have hδσ : eqToHom (heq (δ ≫ σ)) ≫
      equalizer.ι ((a.subst γ).evalAt (δ ≫ σ)) ((b.subst γ).evalAt (δ ≫ σ)) =
      equalizer.ι (a.evalAt ((δ ≫ σ) ≫ γ)) (b.evalAt ((δ ≫ σ) ≫ γ)) :=
    equalizer_eqToHom_ι (Y := A.obj ((δ ≫ σ) ≫ γ)) (SplitTm.evalAt_subst a γ (δ ≫ σ)).symm
      (SplitTm.evalAt_subst b γ (δ ≫ σ)).symm
  rw [assoc (_ ≫ _), assoc (eqToHom (heq (δ ≫ σ))), hσ, assoc (eqToHom _), equalizer.lift_ι,
    equalizer.lift_ι, ← assoc (eqToHom (heq (δ ≫ σ))), hδσ, ← assoc (eqToHom _),
    equalizer_eqToHom_ι_dep a.evalAt b.evalAt (assoc δ σ γ)]

/-- Reflexivity term `r(a) : I_A(a, a)` in `splitCwF C`. -/
@[expose] noncomputable def splitRefl {Γ : C.Obj} {A : SplitTy C Γ} (a : SplitTm C Γ A) :
    SplitTm C Γ (splitIdTy a a) := ⟨equalizer.lift (𝟙 Γ) rfl, equalizer.lift_ι _ _⟩

/-- Equality reflection for `splitIdTy`: an inhabitant of `I_A(a, b)` forces `a = b`. -/
lemma splitReflect {Γ : C.Obj} {A : SplitTy C Γ} {a b : SplitTm C Γ A}
    (p : SplitTm C Γ (splitIdTy a b)) : a = b := by
  ext; let s : Γ ⟶ equalizer (a.evalAt (𝟙 Γ)) (b.evalAt (𝟙 Γ)) := p.sec
  have hsec : s ≫ equalizer.ι (a.evalAt (𝟙 Γ)) (b.evalAt (𝟙 Γ)) = 𝟙 Γ := p.sec_proj
  have h := congrArg (s ≫ ·) (equalizer.condition (a.evalAt (𝟙 Γ)) (b.evalAt (𝟙 Γ)))
  rw [← assoc s, ← assoc s, hsec, id_comp, id_comp, a.evalAt_id, b.evalAt_id] at h; exact h

/-- Uniqueness of identity proofs for `splitIdTy` (since `equalizer.ι` is a monomorphism). -/
lemma splitId_uniq {Γ : C.Obj} {A : SplitTy C Γ} {a : SplitTm C Γ A}
    (p : SplitTm C Γ (splitIdTy a a)) : p = splitRefl a := by
  ext; exact equalizer.hom_ext (p.sec_proj.trans (equalizer.lift_ι (𝟙 Γ) rfl).symm)

end IdFormer

section DemocracyAndSplitting

variable {C : LCCC.{v, u}}

/-- Lift any slice object `X : Over Γ` to a coherent `SplitTy C Γ` via chosen pullbacks. -/
@[expose] def splitOfOver {Γ : C.Obj} (X : Over Γ) : SplitTy C Γ where
  obj σ := pullbackObj X.hom σ; proj σ := snd X.hom σ
  mor δ σ := lift (fst X.hom (δ ≫ σ)) (snd X.hom (δ ≫ σ) ≫ δ) (by rw [assoc, condition])
  isPullback δ σ := (IsPullback.of_right (v₁₂ := snd X.hom σ)
    (by simpa only [lift_fst] using ChosenPullbacksAlong.isPullback X.hom (δ ≫ σ))
    (lift_snd _ _ _) (ChosenPullbacksAlong.isPullback X.hom σ)).flip
  mor_id σ := by
    have aux : ∀ (τ : _ ⟶ Γ) (hτ : τ = σ), lift (fst X.hom τ) (snd X.hom τ ≫ 𝟙 _)
        (by rw [assoc, id_comp, ← hτ, condition]) =
        eqToHom (congrArg (fun k ↦ pullbackObj X.hom k) hτ) := by
      rintro _ rfl; apply hom_ext X.hom _ <;> simp
    exact aux (𝟙 _ ≫ σ) (id_comp σ)
  mor_comp θ δ σ := by
    have aux : ∀ (τ : _ ⟶ Γ) (hτ : τ = θ ≫ δ ≫ σ), lift (fst X.hom τ) (snd X.hom τ ≫ θ ≫ δ)
        (by rw [assoc, assoc, ← hτ, condition]) =
        eqToHom (congrArg (fun k ↦ pullbackObj X.hom k) hτ) ≫
          lift (fst X.hom (θ ≫ δ ≫ σ)) (snd X.hom (θ ≫ δ ≫ σ) ≫ θ) (by rw [assoc, condition]) ≫
          lift (fst X.hom (δ ≫ σ)) (snd X.hom (δ ≫ σ) ≫ δ) (by rw [assoc, condition]) := by
      rintro _ rfl; apply hom_ext X.hom σ <;> simp [assoc]
    exact aux ((θ ≫ δ) ≫ σ) (assoc θ δ σ)

/-- Democracy type `demTy Γ : SplitTy C (terminal C.Obj)` representing `Γ : C.Obj`. -/
@[expose] noncomputable def splitDemTy (C : LCCC.{v, u}) (Γ : C.Obj) :
    SplitTy C (Limits.terminal C.Obj) := splitOfOver (Over.mk (Limits.terminal.from Γ))

/-- Democracy isomorphism `Γ ≅ (splitDemTy C Γ).obj (𝟙 ⊤)`. -/
@[expose] noncomputable def splitDemIso (C : LCCC.{v, u}) (Γ : C.Obj) :
    Γ ≅ (splitDemTy C Γ).obj (𝟙 (Limits.terminal C.Obj)) := pullbackIdIso (Limits.terminal.from Γ)

end DemocracyAndSplitting

/-! ## Proposition 5.4.4: Internal Language `internalLang C : DemExtCwF C.Obj` -/

/-- Proposition 5.4.4 (Definition 5.4.6): the internal democratic extensional Martin-Löf type theory
`M(C)` of an arbitrary Mathlib locally Cartesian closed category `C : LCCC.{v, u}`, constructed
via Hofmann's right-adjoint splitting. -/
@[expose] noncomputable def internalLang (C : LCCC.{v, u}) :
    DemExtCwF.{max u v, v, v, u} C.Obj where
  cwf := splitCwF C
  unitTy Γ := splitUnitTy C Γ; unitTy_subst γ := splitUnitTy_subst C γ
  star Γ := splitStar C Γ; unit_eta t := splitUnit_eta C t
  sigmaTy A B := splitSigmaTy A B
  sigmaTy_subst A B γ := by
    change (splitSigmaTy A B).subst γ =
      splitSigmaTy (SplitTy.subst A γ) (SplitTy.subst B ((splitCwF C).liftSub γ A))
    rw [splitCwF_liftSub]; exact splitSigmaTy_subst γ A B
  sigmaEquiv {Γ} A B := (splitSigmaEquiv A B).trans (Equiv.sigmaCongrRight fun a ↦
    ⟨SplitTm.cast (congrArg (SplitTy.subst B) (splitCwF_secSub C a).symm),
      SplitTm.cast (congrArg (SplitTy.subst B) (splitCwF_secSub C a)),
      fun t ↦ (show ∀ {X Y : SplitTy C Γ} (h : X = Y) (u : SplitTm C Γ X),
        (u.cast h).cast h.symm = u from fun h u ↦ by subst h; rfl) _ t,
      fun t ↦ (show ∀ {X Y : SplitTy C Γ} (h : X = Y) (u : SplitTm C Γ Y),
        (u.cast h.symm).cast h = u from fun h u ↦ by subst h; rfl) _ t⟩)
  sigma_fst_subst {Δ Γ A B} p γ := by
    have hTy : (splitSigmaTy A B).subst γ =
        splitSigmaTy (SplitTy.subst A γ) (SplitTy.subst B ((splitCwF C).liftSub γ A)) := by
      rw [splitCwF_liftSub]; exact splitSigmaTy_subst γ A B
    exact (congrArg (fun x ↦ (splitSigmaEquiv _ _ x).1)
      (splitCwF_castTm_eq C hTy ((splitCwF C).substTm p γ))).trans
      (splitSigma_fst_subst_gen (A := A) (B := B) p γ _ (splitCwF_liftSub C γ A) hTy)
  sigma_snd_subst {Δ Γ A B} p γ := by
    have hTy : (splitSigmaTy A B).subst γ =
        splitSigmaTy (SplitTy.subst A γ) (SplitTy.subst B ((splitCwF C).liftSub γ A)) := by
      rw [splitCwF_liftSub]; exact splitSigmaTy_subst γ A B
    let a₂ : (splitCwF C).Tm Δ ((splitCwF C).substTy A γ) :=
      (splitSigmaEquiv (SplitTy.subst A γ) (SplitTy.subst B ((splitCwF C).liftSub γ A))
        ((splitCwF C).castTm hTy ((splitCwF C).substTm p γ))).1
    refine (splitCwF_castTm_eq C _ _).trans ?_
    exact splitSigma_snd_subst_gen (A := A) (B := B) p γ _ (splitCwF_liftSub C γ A) hTy _
      (splitCwF_castTm_eq C hTy ((splitCwF C).substTm p γ))
      ((splitCwF C).secSub (splitSigmaEquiv A B p).1) (splitCwF_secSub C _)
      ((splitCwF C).secSub a₂) (splitCwF_secSub C a₂) _
  piTy A B := splitPiTy A B
  piTy_subst A B γ := by
    change (splitPiTy A B).subst γ =
      splitPiTy (SplitTy.subst A γ) (SplitTy.subst B ((splitCwF C).liftSub γ A))
    rw [splitCwF_liftSub]; exact splitPiTy_subst γ A B
  piEquiv A B := splitPiEquiv A B
  pi_app_subst {Δ Γ A B} f γ := by
    have hTy : (splitPiTy A B).subst γ =
        splitPiTy (SplitTy.subst A γ) (SplitTy.subst B ((splitCwF C).liftSub γ A)) := by
      rw [splitCwF_liftSub]; exact splitPiTy_subst γ A B
    exact (congrArg (splitPiEquiv _ _)
      (splitCwF_castTm_eq C hTy ((splitCwF C).substTm f γ))).trans
      (splitPi_app_subst_gen (A := A) (B := B) f γ _ (splitCwF_liftSub C γ A) hTy)
  idTy a b := splitIdTy a b; idTy_subst a b γ := splitIdTy_subst γ a b
  refl a := splitRefl a; reflect p := splitReflect p; id_uniq p := splitId_uniq p
  demTy Γ := splitDemTy C Γ; demIso Γ := splitDemIso C Γ

/-! ## Hofmann Evaluation Equivalence `FiberCat (internalLang C) Γ ≌ Over Γ` -/

section FiberEquivalence

variable (C : LCCC.{v, u}) (Γ : C.Obj)

/-- Evaluation functor `FiberCat (internalLang C) Γ ⥤ Over Γ` sending `A ↦ proj Γ A.ty`. -/
@[expose] noncomputable def splitEvalFunctor : FiberCat (internalLang C) Γ ⥤ Over Γ where
  obj A := Over.mk ((internalLang C).cwf.proj Γ A.ty)
  map f := Over.homMk ((internalLang C).toExtHom f) ((internalLang C).toExtHom_proj f)
  map_id A := by ext; exact (internalLang C).toExtHom_fiberId A.ty
  map_comp f g := by ext; exact (internalLang C).toExtHom_fiberComp f g

/-- Type in `internalLang C` obtained by lifting `X : Over Γ` along chosen pullbacks. -/
@[expose] noncomputable def splitOfOverTy (X : Over Γ) : (internalLang C).cwf.Ty Γ := splitOfOver X

private lemma internalLang_proj_ofOver (X : Over Γ) :
    (internalLang C).cwf.proj Γ (splitOfOverTy C Γ X) = snd X.hom (𝟙 Γ) :=
  splitCwF_proj C (splitOfOver X)

/-- Underlying pullback lift for a slice morphism `g : X ⟶ Y` over `Γ`. -/
@[expose] noncomputable def overToSplitMap {X Y : Over Γ} (g : X ⟶ Y) :
    (internalLang C).cwf.extObj Γ (splitOfOverTy C Γ X) ⟶
      (internalLang C).cwf.extObj Γ (splitOfOverTy C Γ Y) :=
  (lift (fst X.hom (𝟙 Γ) ≫ g.left) (snd X.hom (𝟙 Γ)) (by rw [assoc, Over.w, condition]) :
    pullbackObj X.hom (𝟙 Γ) ⟶ pullbackObj Y.hom (𝟙 Γ))

/-- Chosen-pullback lifting functor `Over Γ ⥤ FiberCat (internalLang C) Γ`. -/
@[expose] noncomputable def overToSplitFunctor : Over Γ ⥤ FiberCat (internalLang C) Γ where
  obj X := ⟨splitOfOverTy C Γ X⟩
  map {X Y} g := (internalLang C).ofExtHom (A := splitOfOverTy C Γ X) (B := splitOfOverTy C Γ Y)
    (overToSplitMap C Γ g)
    (by rw [internalLang_proj_ofOver, internalLang_proj_ofOver]; exact lift_snd _ _ _)
  map_id X := (internalLang C).toExtHom_injective (by
    rw [(internalLang C).toExtHom_ofExtHom, fiberCat_id_eq, (internalLang C).toExtHom_fiberId]
    change lift (fst X.hom (𝟙 Γ) ≫ 𝟙 X.left) (snd X.hom (𝟙 Γ)) _ = 𝟙 (pullbackObj X.hom (𝟙 Γ))
    apply hom_ext X.hom (𝟙 Γ) <;> simp)
  map_comp f g := (internalLang C).toExtHom_injective (by
    rw [(internalLang C).toExtHom_ofExtHom, fiberCat_comp_eq, (internalLang C).toExtHom_fiberComp,
      (internalLang C).toExtHom_ofExtHom, (internalLang C).toExtHom_ofExtHom]
    change lift (fst _ (𝟙 Γ) ≫ (f ≫ g).left) (snd _ (𝟙 Γ)) _ =
      lift (fst _ (𝟙 Γ) ≫ f.left) (snd _ (𝟙 Γ)) _ ≫ lift (fst _ (𝟙 Γ) ≫ g.left) (snd _ (𝟙 Γ)) _
    apply hom_ext _ (𝟙 Γ) <;> simp)

/-- Canonical isomorphism `extObj Γ A.ty ≅ pullbackObj (proj Γ A.ty) (𝟙 Γ)` over `Γ`. -/
@[expose] noncomputable def splitEvalUnitIso (A : FiberCat (internalLang C) Γ) :
    (internalLang C).cwf.extObj Γ A.ty ≅ (internalLang C).cwf.extObj Γ
      ((splitEvalFunctor C Γ ⋙ overToSplitFunctor C Γ).obj A).ty :=
  pullbackIdIso ((internalLang C).cwf.proj Γ A.ty)

/-- Canonical isomorphism `(overToSplitFunctor ⋙ splitEvalFunctor).obj X ≅ X` in `Over Γ`. -/
@[expose] noncomputable def overToSplitCounitIso (X : Over Γ) :
    (overToSplitFunctor C Γ ⋙ splitEvalFunctor C Γ).obj X ≅ X :=
  Over.isoMk (pullbackIdIso X.hom).symm (by
    change fst X.hom (𝟙 Γ) ≫ X.hom = (internalLang C).cwf.proj Γ (splitOfOverTy C Γ X)
    rw [internalLang_proj_ofOver]; simpa using condition (f := X.hom) (g := 𝟙 Γ))

/-- Unit isomorphism component `A ≅ (splitEvalFunctor ⋙ overToSplitFunctor).obj A`. -/
@[expose] noncomputable def splitFiberUnitApp (A : FiberCat (internalLang C) Γ) :
    A ≅ (splitEvalFunctor C Γ ⋙ overToSplitFunctor C Γ).obj A :=
  ofExtIso (internalLang C) Γ (splitEvalUnitIso C Γ A) (by
    change (pullbackIdIso ((internalLang C).cwf.proj Γ A.ty)).hom ≫
        (internalLang C).cwf.proj Γ
          (splitOfOverTy C Γ (Over.mk ((internalLang C).cwf.proj Γ A.ty))) =
      (internalLang C).cwf.proj Γ A.ty
    rw [internalLang_proj_ofOver]; dsimp only [pullbackIdIso, Over.mk_hom]; exact lift_snd _ _ _)

/-- Hofmann's evaluation equivalence `FiberCat (internalLang C) Γ ≌ Over Γ` for every context
`Γ : C.Obj` in an arbitrary LCCC `C`. -/
@[expose] noncomputable def splitFiberEquivOver : FiberCat (internalLang C) Γ ≌ Over Γ where
  functor := splitEvalFunctor C Γ
  inverse := overToSplitFunctor C Γ
  unitIso := NatIso.ofComponents (splitFiberUnitApp C Γ) fun {A B} f ↦
    (internalLang C).toExtHom_injective (by
      rw [fiberCat_comp_eq, fiberCat_comp_eq, (internalLang C).toExtHom_fiberComp,
        (internalLang C).toExtHom_fiberComp]
      dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map,
        splitFiberUnitApp, ofExtIso]
      rw [(internalLang C).toExtHom_ofExtHom, (internalLang C).toExtHom_ofExtHom]
      change (internalLang C).toExtHom f ≫ (pullbackIdIso ((internalLang C).cwf.proj Γ B.ty)).hom =
        (pullbackIdIso ((internalLang C).cwf.proj Γ A.ty)).hom ≫
          (internalLang C).toExtHom ((overToSplitFunctor C Γ).map ((splitEvalFunctor C Γ).map f))
      dsimp only [overToSplitFunctor]; rw [(internalLang C).toExtHom_ofExtHom]
      let g := (internalLang C).toExtHom f; let pA := (internalLang C).cwf.proj Γ A.ty
      let pB := (internalLang C).cwf.proj Γ B.ty
      have hg : g ≫ pB = pA := (internalLang C).toExtHom_proj f
      exact (hom_ext pB (𝟙 Γ) (by simp) (by simp [hg]) :
        g ≫ lift (f := pB) (g := 𝟙 Γ) (𝟙 _) pB (by simp) =
          lift (f := pA) (g := 𝟙 Γ) (𝟙 _) pA (by simp) ≫
            lift (f := pB) (g := 𝟙 Γ) (fst pA (𝟙 Γ) ≫ g) (snd pA (𝟙 Γ))
              (by rw [assoc, hg, condition])))
  counitIso := NatIso.ofComponents (overToSplitCounitIso C Γ) fun {X Y} g ↦ by
    ext
    have h : ((overToSplitFunctor C Γ ⋙ splitEvalFunctor C Γ).map g).left =
        overToSplitMap C Γ g := by
      change (internalLang C).toExtHom ((overToSplitFunctor C Γ).map g) = _
      dsimp only [overToSplitFunctor]; exact (internalLang C).toExtHom_ofExtHom _ _
    simp only [Over.comp_left, Functor.id_map, h]; exact lift_fst _ _ _
  functor_unitIso_comp A := by
    ext
    have h : ((splitEvalFunctor C Γ).map (splitFiberUnitApp C Γ A).hom).left =
        (splitEvalUnitIso C Γ A).hom := by
      change (internalLang C).toExtHom (splitFiberUnitApp C Γ A).hom = _
      dsimp only [splitFiberUnitApp, ofExtIso]; exact (internalLang C).toExtHom_ofExtHom _ _
    simp only [Over.comp_left, NatIso.ofComponents_hom_app, Over.id_left, h]
    exact (pullbackIdIso ((internalLang C).cwf.proj Γ A.ty)).hom_inv_id

/-- Canonical equivalence `ClosedObj (internalLang C) ≌ C.Obj` between the syntactic category of
closed types of `M(C)` and the original LCCC `C` (foundation for Theorem 5.4.1). -/
@[expose] noncomputable def internalLangClosedEquiv : ClosedObj (internalLang C) ≌ C.Obj :=
  closedEquivBase (internalLang C)

end FiberEquivalence

end Papers.bonilla_nadal_2021
