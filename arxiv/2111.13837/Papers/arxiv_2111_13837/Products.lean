module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Granda, Miguel Flores, "Category
   theory with examples in probability theory", arXiv:2111.13837,
   https://arxiv.org/abs/2111.13837. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.MeasureTheory.Category.MeasCat

/-!
# Categorical Products in Set and Meas

Formalization of Chapter 3, Section "Products" of Gabriel Granda and Miguel Flores, *Category
theory with examples in probability theory* (`arXiv:2111.13837v2`, lines 1053–1194 of
`Capitulos/03Categorias.tex`), covering binary products, uniqueness up to isomorphism, the
repaired Category **2** / discrete two-object counterexample, binary products in **Set** (`Type u`),
and binary products in **Meas** (`MeasCat`), all inside `namespace Papers.arxiv_2111_13837`.

## Main declarations

* `Papers.arxiv_2111_13837.binaryFan_isLimit_iff_existsUnique`: bridges the elementary universal
  property of a triple `(P, p₁, p₂)` to `CategoryTheory.Limits.IsLimit`.
* `Papers.arxiv_2111_13837.binaryFan_unique_up_to_iso`,
  `Papers.arxiv_2111_13837.binaryProduct_unique_up_to_iso`: canonical uniqueness up to unique
  isomorphism commuting with projections for any two limit binary fans.
* `Papers.arxiv_2111_13837.fin2BinaryFan`, `Papers.arxiv_2111_13837.fin2BinaryFanIsLimit`,
  `Papers.arxiv_2111_13837.hasBinaryProduct_fin2_zero_one`: in Category **2**
  (`Preorder.smallCategory (Fin 2)`), `(0 : Fin 2)` with legs `𝟙 0` and
  `homOfLE (by decide : (0 : Fin 2) ≤ 1)` is a binary product of `0` and `1`.
* `Papers.arxiv_2111_13837.isEmpty_binaryFan_discreteBool`,
  `Papers.arxiv_2111_13837.not_hasBinaryProduct_discreteBool`: in the discrete two-object
  category `Discrete Bool`, `⟨false⟩` and `⟨true⟩` admit no binary fan and hence no product.
* `Papers.arxiv_2111_13837.typesBinaryProduct_lift_apply`,
  `Papers.arxiv_2111_13837.typesBinaryProduct_universal`: exposed universal property of
  `Limits.Types.binaryProductCone` and `Limits.Types.binaryProductLimit` in `Type u`.
* `Papers.arxiv_2111_13837.measCatBinaryProductCone`,
  `Papers.arxiv_2111_13837.measCatBinaryProductCone_pt`,
  `Papers.arxiv_2111_13837.measCatBinaryProductCone_str`,
  `Papers.arxiv_2111_13837.measCatBinaryProductCone_fst_apply`,
  `Papers.arxiv_2111_13837.measCatBinaryProductCone_snd_apply`,
  `Papers.arxiv_2111_13837.measCatBinaryProductLimit`,
  `Papers.arxiv_2111_13837.measCatHasBinaryProducts`,
  `Papers.arxiv_2111_13837.measCatBinaryProductIso`,
  `Papers.arxiv_2111_13837.measCat_prod_lift_comp_binaryProductIso_hom`: binary product cone
  `(MeasCat.of (X × Y), Prod.fst, Prod.snd)` with `MeasurableSpace.prod`, limit proof,
  explicit `HasBinaryProducts MeasCat.{u}` witness, canonical isomorphism
  `X ⨯ Y ≅ MeasCat.of (X × Y)` for any `[HasBinaryProduct X Y]`, and `@[simp]`
  projection and lift lemmas.
* `Papers.arxiv_2111_13837.prodMk_preimage_prod`,
  `Papers.arxiv_2111_13837.measurableSet_preimage_prodMk_prod`,
  `Papers.arxiv_2111_13837.measCatBinaryProduct_lift_preimage_prod`: rectangle preimage identity
  `f⁻¹' (A ×ˢ B) = f₁⁻¹' A ∩ f₂⁻¹' B` establishing measurability of the mediating arrow.
* `Papers.arxiv_2111_13837.measCatBoolReal_product_witness`: concrete sanity check on
  `MeasCat.of Bool` and `MeasCat.of ℝ`.

## Source correspondence

* Section "Products" (`Capitulos/03Categorias.tex`, L1055–1088):
  `Papers.arxiv_2111_13837.binaryFan_isLimit_iff_existsUnique`.
* Remark on uniqueness up to isomorphism and Category **2** (L1090–1106):
  `Papers.arxiv_2111_13837.binaryProduct_unique_up_to_iso`,
  `Papers.arxiv_2111_13837.fin2BinaryFan`,
  `Papers.arxiv_2111_13837.fin2BinaryFanIsLimit`,
  `Papers.arxiv_2111_13837.hasBinaryProduct_fin2_zero_one`,
  `Papers.arxiv_2111_13837.isEmpty_binaryFan_discreteBool`,
  `Papers.arxiv_2111_13837.not_hasBinaryProduct_discreteBool`.
* Example of products in **Set** (L1110–1139):
  `CategoryTheory.Limits.Types.binaryProductCone`,
  `CategoryTheory.Limits.Types.binaryProductLimit`,
  `Papers.arxiv_2111_13837.typesBinaryProduct_lift_apply`,
  `Papers.arxiv_2111_13837.typesBinaryProduct_universal`.
* Example of products in **Meas** (L1143–1194, `\label{eqn:ejem13}`):
  `Papers.arxiv_2111_13837.measCatBinaryProductCone`,
  `Papers.arxiv_2111_13837.measCatBinaryProductLimit`,
  `Papers.arxiv_2111_13837.measCatHasBinaryProducts`,
  `Papers.arxiv_2111_13837.measCatBinaryProduct_lift_preimage_prod`,
  `Papers.arxiv_2111_13837.measCatBoolReal_product_witness`.
-/

@[expose] public section

universe v u

namespace Papers.arxiv_2111_13837

open CategoryTheory CategoryTheory.Limits

section General

variable {C : Type u} [Category.{v} C]

/-- A binary fan `(P, p₁, p₂)` over `A` and `B` admits an `IsLimit` witness if and only if for
every object `Z` and pair of morphisms `f₁ : Z ⟶ A`, `f₂ : Z ⟶ B`, there exists a unique
mediating morphism `m : Z ⟶ P` satisfying `m ≫ p₁ = f₁` and `m ≫ p₂ = f₂`. -/
theorem binaryFan_isLimit_iff_existsUnique {A B P : C} (p₁ : P ⟶ A) (p₂ : P ⟶ B) :
    Nonempty (IsLimit (BinaryFan.mk p₁ p₂)) ↔
      ∀ (Z : C) (f₁ : Z ⟶ A) (f₂ : Z ⟶ B),
        ∃! m : Z ⟶ P, m ≫ p₁ = f₁ ∧ m ≫ p₂ = f₂ := by
  constructor
  · rintro ⟨h⟩ Z f₁ f₂
    refine ⟨BinaryFan.IsLimit.lift h f₁ f₂,
      ⟨BinaryFan.IsLimit.lift_fst h f₁ f₂, BinaryFan.IsLimit.lift_snd h f₁ f₂⟩, ?_⟩
    rintro m ⟨hm₁, hm₂⟩
    exact BinaryFan.IsLimit.hom_ext h
      (hm₁.trans (BinaryFan.IsLimit.lift_fst h f₁ f₂).symm)
      (hm₂.trans (BinaryFan.IsLimit.lift_snd h f₁ f₂).symm)
  · intro h
    choose lift hfac huniq using h
    refine ⟨BinaryFan.IsLimit.mk (BinaryFan.mk p₁ p₂)
      (fun {Z} f₁ f₂ ↦ lift Z f₁ f₂)
      (fun {Z} f₁ f₂ ↦ (hfac Z f₁ f₂).1)
      (fun {Z} f₁ f₂ ↦ (hfac Z f₁ f₂).2)
      (fun {Z} f₁ f₂ m hm₁ hm₂ ↦ huniq Z f₁ f₂ m ⟨hm₁, hm₂⟩)⟩

/-- Any two `IsLimit` binary fans `s` and `t` over `A` and `B` admit a unique isomorphism
`s.pt ≅ t.pt` commuting with both projections. -/
theorem binaryFan_unique_up_to_iso {A B : C} {s t : BinaryFan A B}
    (hs : IsLimit s) (ht : IsLimit t) :
    ∃! e : s.pt ≅ t.pt, e.hom ≫ t.fst = s.fst ∧ e.hom ≫ t.snd = s.snd := by
  refine ⟨hs.conePointUniqueUpToIso ht,
    ⟨hs.conePointUniqueUpToIso_hom_comp ht ⟨WalkingPair.left⟩,
     hs.conePointUniqueUpToIso_hom_comp ht ⟨WalkingPair.right⟩⟩, ?_⟩
  rintro e ⟨he₁, he₂⟩
  ext1
  refine BinaryFan.IsLimit.hom_ext ht ?_ ?_
  · exact he₁.trans (hs.conePointUniqueUpToIso_hom_comp ht ⟨WalkingPair.left⟩).symm
  · exact he₂.trans (hs.conePointUniqueUpToIso_hom_comp ht ⟨WalkingPair.right⟩).symm

/-- Any two `IsLimit` binary product triples `(P, p₁, p₂)` and `(Q, q₁, q₂)` over `A` and `B`
admit a unique isomorphism `P ≅ Q` commuting with the projections. -/
theorem binaryProduct_unique_up_to_iso {A B P Q : C}
    {p₁ : P ⟶ A} {p₂ : P ⟶ B} {q₁ : Q ⟶ A} {q₂ : Q ⟶ B}
    (hP : IsLimit (BinaryFan.mk p₁ p₂)) (hQ : IsLimit (BinaryFan.mk q₁ q₂)) :
    ∃! e : P ≅ Q, e.hom ≫ q₁ = p₁ ∧ e.hom ≫ q₂ = p₂ :=
  binaryFan_unique_up_to_iso hP hQ

end General

section CategoryTwo

/-- In Category **2** (`Preorder.smallCategory (Fin 2)`), the binary fan over `0` and `1` with
cone point `(0 : Fin 2)` and projections `𝟙 0` and `homOfLE (by decide : (0 : Fin 2) ≤ 1)`. -/
def fin2BinaryFan : BinaryFan (0 : Fin 2) (1 : Fin 2) :=
  BinaryFan.mk (P := (0 : Fin 2)) (𝟙 (0 : Fin 2)) (homOfLE (by decide : (0 : Fin 2) ≤ 1))

/-- In Category **2** (`Preorder.smallCategory (Fin 2)`), `fin2BinaryFan` is a binary product
limit cone, refuting the claim in `Capitulos/03Categorias.tex` L1093–1102. -/
def fin2BinaryFanIsLimit : IsLimit fin2BinaryFan :=
  BinaryFan.isLimitMk
    (fun s ↦ s.fst)
    (fun _ ↦ Category.comp_id _)
    (fun s ↦ Subsingleton.elim _ s.snd)
    (fun _ _ _ _ ↦ Subsingleton.elim _ _)

/-- In Category **2** (`Preorder.smallCategory (Fin 2)`), objects `0` and `1` admit a binary
product (namely `0`), directly refuting `Capitulos/03Categorias.tex` L1093–1102. -/
theorem hasBinaryProduct_fin2_zero_one : HasBinaryProduct (0 : Fin 2) (1 : Fin 2) :=
  HasLimit.mk ⟨fin2BinaryFan, fin2BinaryFanIsLimit⟩

/-- In the discrete two-object category `Discrete Bool`, there exists no binary fan over
`Discrete.mk false` and `Discrete.mk true`. -/
theorem isEmpty_binaryFan_discreteBool :
    IsEmpty (BinaryFan (Discrete.mk false) (Discrete.mk true)) :=
  ⟨fun s ↦ Bool.false_ne_true ((Discrete.eq_of_hom s.fst).symm.trans (Discrete.eq_of_hom s.snd))⟩

/-- In the discrete two-object category `Discrete Bool`, `Discrete.mk false` and `Discrete.mk true`
have no binary product. -/
theorem not_hasBinaryProduct_discreteBool :
    ¬ HasBinaryProduct (Discrete.mk false) (Discrete.mk true) := by
  intro ⟨⟨cone, _⟩⟩
  exact isEmpty_binaryFan_discreteBool.false cone

end CategoryTwo

section TypesProducts

/-- Pointwise evaluation of the mediating morphism for `Types.binaryProductLimit`. -/
theorem typesBinaryProduct_lift_apply {X Y Z : Type u} (f : Z ⟶ X) (g : Z ⟶ Y) (z : Z) :
    BinaryFan.IsLimit.lift (Types.binaryProductLimit X Y) f g z = (f z, g z) :=
  rfl

/-- In `Type u` (**Set**), `(X × Y, Prod.fst, Prod.snd)` (`Types.binaryProductCone X Y`) satisfies
the universal property of the binary product with unique mediating morphism `fun z ↦ (f z, g z)`. -/
theorem typesBinaryProduct_universal {X Y Z : Type u} (f : Z ⟶ X) (g : Z ⟶ Y) :
    ∃! m : Z ⟶ (Types.binaryProductCone X Y).pt,
      (∀ z : Z, m z = (f z, g z)) ∧
      m ≫ (Types.binaryProductCone X Y).fst = f ∧
      m ≫ (Types.binaryProductCone X Y).snd = g := by
  refine ⟨BinaryFan.IsLimit.lift (Types.binaryProductLimit X Y) f g,
    ⟨fun _ ↦ rfl,
     BinaryFan.IsLimit.lift_fst (Types.binaryProductLimit X Y) f g,
     BinaryFan.IsLimit.lift_snd (Types.binaryProductLimit X Y) f g⟩, ?_⟩
  rintro m ⟨_, hm₁, hm₂⟩
  exact BinaryFan.IsLimit.hom_ext (Types.binaryProductLimit X Y)
    (hm₁.trans (BinaryFan.IsLimit.lift_fst (Types.binaryProductLimit X Y) f g).symm)
    (hm₂.trans (BinaryFan.IsLimit.lift_snd (Types.binaryProductLimit X Y) f g).symm)

end TypesProducts

section MeasCatProducts

/-- The binary product cone for measurable spaces `X` and `Y` in `MeasCat`, with point
`MeasCat.of (X × Y)` carrying `MeasurableSpace.prod` and projections `Prod.fst` and `Prod.snd`. -/
def measCatBinaryProductCone (X Y : MeasCat.{u}) : BinaryFan X Y :=
  BinaryFan.mk (P := MeasCat.of (X × Y))
    ⟨Prod.fst, measurable_fst⟩ ⟨Prod.snd, measurable_snd⟩

/-- The cone point of `measCatBinaryProductCone X Y` is `MeasCat.of (X × Y)`. -/
theorem measCatBinaryProductCone_pt (X Y : MeasCat.{u}) :
    (measCatBinaryProductCone X Y).pt = MeasCat.of (X × Y) :=
  rfl

/-- The measurable-space structure on `(measCatBinaryProductCone X Y).pt` is Mathlib's product
σ-algebra `MeasurableSpace.prod`. -/
theorem measCatBinaryProductCone_str (X Y : MeasCat.{u}) :
    (measCatBinaryProductCone X Y).pt.str = MeasurableSpace.prod X.str Y.str :=
  rfl

/-- Pointwise evaluation of the first projection of `measCatBinaryProductCone`. -/
@[simp]
theorem measCatBinaryProductCone_fst_apply (X Y : MeasCat.{u}) (p : X × Y) :
    (measCatBinaryProductCone X Y).fst p = p.1 :=
  rfl

/-- Pointwise evaluation of the second projection of `measCatBinaryProductCone`. -/
@[simp]
theorem measCatBinaryProductCone_snd_apply (X Y : MeasCat.{u}) (p : X × Y) :
    (measCatBinaryProductCone X Y).snd p = p.2 :=
  rfl

/-- Preimage of a measurable rectangle `A ×ˢ B` under the paired map `z ↦ (f₁ z, f₂ z)`. -/
theorem prodMk_preimage_prod {Z X Y : Type*} (f₁ : Z → X) (f₂ : Z → Y)
    (A : Set X) (B : Set Y) :
    (fun z ↦ (f₁ z, f₂ z)) ⁻¹' (A ×ˢ B) = f₁ ⁻¹' A ∩ f₂ ⁻¹' B := by
  ext z
  simp [Set.mem_prod]

/-- Preimage of a measurable rectangle `A ×ˢ B` under `z ↦ (f₁ z, f₂ z)` is measurable when
`f₁, f₂` are measurable and `A, B` are measurable sets. -/
theorem measurableSet_preimage_prodMk_prod {Z X Y : MeasCat.{u}}
    (f₁ : Z ⟶ X) (f₂ : Z ⟶ Y) {A : Set X} {B : Set Y}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasurableSet ((fun z ↦ (f₁ z, f₂ z)) ⁻¹' (A ×ˢ B)) := by
  rw [prodMk_preimage_prod]
  exact (f₁.2 hA).inter (f₂.2 hB)

/-- The binary fan `measCatBinaryProductCone X Y` is a limit cone in `MeasCat`, with mediating
morphism `z ↦ (s.fst z, s.snd z)` measurable by `s.fst.2.prodMk s.snd.2`. -/
def measCatBinaryProductLimit (X Y : MeasCat.{u}) : IsLimit (measCatBinaryProductCone X Y) :=
  BinaryFan.isLimitMk
    (fun s ↦ ⟨fun z ↦ (s.fst z, s.snd z), s.fst.2.prodMk s.snd.2⟩)
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)
    (fun _ _ h₁ h₂ ↦ Subtype.ext <| funext fun z ↦
      Prod.ext (congrArg (fun f ↦ f z) h₁) (congrArg (fun f ↦ f z) h₂))

/-- Pointwise evaluation of the mediating morphism `(measCatBinaryProductLimit X Y).lift s`. -/
@[simp]
theorem measCatBinaryProductLimit_lift_apply {X Y : MeasCat.{u}} (s : BinaryFan X Y) (z : s.pt) :
    (measCatBinaryProductLimit X Y).lift s z = (s.fst z, s.snd z) :=
  rfl

/-- First projection compatibility for the mediating morphism of `measCatBinaryProductLimit`. -/
@[simp, reassoc]
theorem measCatBinaryProductLimit_lift_fst {Z X Y : MeasCat.{u}} (f : Z ⟶ X) (g : Z ⟶ Y) :
    BinaryFan.IsLimit.lift (measCatBinaryProductLimit X Y) f g ≫
      (measCatBinaryProductCone X Y).fst = f :=
  rfl

/-- Second projection compatibility for the mediating morphism of `measCatBinaryProductLimit`. -/
@[simp, reassoc]
theorem measCatBinaryProductLimit_lift_snd {Z X Y : MeasCat.{u}} (f : Z ⟶ X) (g : Z ⟶ Y) :
    BinaryFan.IsLimit.lift (measCatBinaryProductLimit X Y) f g ≫
      (measCatBinaryProductCone X Y).snd = g :=
  rfl

/-- Rectangle preimage identity for the mediating morphism of `measCatBinaryProductLimit`. -/
theorem measCatBinaryProduct_lift_preimage_prod {Z X Y : MeasCat.{u}} (f₁ : Z ⟶ X) (f₂ : Z ⟶ Y)
    (A : Set X) (B : Set Y) :
    (BinaryFan.IsLimit.lift (measCatBinaryProductLimit X Y) f₁ f₂) ⁻¹' (A ×ˢ B) =
      f₁ ⁻¹' A ∩ f₂ ⁻¹' B :=
  prodMk_preimage_prod f₁ f₂ A B

/-- `MeasCat` admits all binary products, constructed explicitly from
`measCatBinaryProductLimit`. -/
theorem measCatHasBinaryProducts : HasBinaryProducts MeasCat.{u} where
  has_limit F :=
    have : HasLimit (pair (F.obj ⟨WalkingPair.left⟩) (F.obj ⟨WalkingPair.right⟩)) :=
      HasLimit.mk ⟨measCatBinaryProductCone _ _, measCatBinaryProductLimit _ _⟩
    hasLimit_of_iso (diagramIsoPair F).symm

/-- Canonical isomorphism between any categorical binary product `X ⨯ Y` in `MeasCat` and
`MeasCat.of (X × Y)` equipped with `MeasurableSpace.prod`. -/
noncomputable def measCatBinaryProductIso (X Y : MeasCat.{u}) [HasBinaryProduct X Y] :
    X ⨯ Y ≅ MeasCat.of (X × Y) :=
  (limit.isLimit _).conePointUniqueUpToIso (measCatBinaryProductLimit X Y)

/-- Forward compatibility of `measCatBinaryProductIso` with the first projection. -/
@[simp, reassoc]
theorem measCatBinaryProductIso_hom_comp_fst (X Y : MeasCat.{u}) [HasBinaryProduct X Y] :
    (measCatBinaryProductIso X Y).hom ≫ (⟨Prod.fst, measurable_fst⟩ : MeasCat.of (X × Y) ⟶ X) =
      Limits.prod.fst :=
  (limit.isLimit _).conePointUniqueUpToIso_hom_comp
    (measCatBinaryProductLimit X Y) ⟨WalkingPair.left⟩

/-- Forward compatibility of `measCatBinaryProductIso` with the second projection. -/
@[simp, reassoc]
theorem measCatBinaryProductIso_hom_comp_snd (X Y : MeasCat.{u}) [HasBinaryProduct X Y] :
    (measCatBinaryProductIso X Y).hom ≫ (⟨Prod.snd, measurable_snd⟩ : MeasCat.of (X × Y) ⟶ Y) =
      Limits.prod.snd :=
  (limit.isLimit _).conePointUniqueUpToIso_hom_comp
    (measCatBinaryProductLimit X Y) ⟨WalkingPair.right⟩

/-- Inverse compatibility of `measCatBinaryProductIso` with the first projection. -/
@[simp, reassoc]
theorem measCatBinaryProductIso_inv_comp_fst (X Y : MeasCat.{u}) [HasBinaryProduct X Y] :
    (measCatBinaryProductIso X Y).inv ≫ Limits.prod.fst =
      (⟨Prod.fst, measurable_fst⟩ : MeasCat.of (X × Y) ⟶ X) :=
  (limit.isLimit _).conePointUniqueUpToIso_inv_comp
    (measCatBinaryProductLimit X Y) ⟨WalkingPair.left⟩

/-- Inverse compatibility of `measCatBinaryProductIso` with the second projection. -/
@[simp, reassoc]
theorem measCatBinaryProductIso_inv_comp_snd (X Y : MeasCat.{u}) [HasBinaryProduct X Y] :
    (measCatBinaryProductIso X Y).inv ≫ Limits.prod.snd =
      (⟨Prod.snd, measurable_snd⟩ : MeasCat.of (X × Y) ⟶ Y) :=
  (limit.isLimit _).conePointUniqueUpToIso_inv_comp
    (measCatBinaryProductLimit X Y) ⟨WalkingPair.right⟩

/-- Transporting `Limits.prod.lift f g` along `measCatBinaryProductIso` yields the explicit
mediating morphism of `measCatBinaryProductLimit`. -/
theorem measCat_prod_lift_comp_binaryProductIso_hom {Z X Y : MeasCat.{u}}
    (f : Z ⟶ X) (g : Z ⟶ Y) [HasBinaryProduct X Y] :
    Limits.prod.lift f g ≫ (measCatBinaryProductIso X Y).hom =
      BinaryFan.IsLimit.lift (measCatBinaryProductLimit X Y) f g :=
  (limit.isLimit _).lift_comp_conePointUniqueUpToIso_hom (measCatBinaryProductLimit X Y)

/-- Concrete sanity check on `MeasCat.of Bool` and `MeasCat.of ℝ`: the product cone
`MeasCat.of (Bool × ℝ)` is a binary product in `MeasCat.{0}` (`MeasCat.of Bool ⨯ MeasCat.of ℝ`),
the mediating map `x ↦ (decide (0 ≤ x), x + 1)` is measurable and commutes with both projections,
and its preimage of `{true} ×ˢ Set.Ici (0 : ℝ)` equals `Set.Ici (0 : ℝ)`. -/
theorem measCatBoolReal_product_witness :
    let f : MeasCat.of ℝ ⟶ MeasCat.of Bool :=
      ⟨fun x ↦ decide (0 ≤ x), measurable_to_bool <| by
        simp only [Set.preimage, Set.mem_singleton_iff, Bool.decide_iff]
        exact measurableSet_Ici⟩
    let g : MeasCat.of ℝ ⟶ MeasCat.of ℝ := ⟨fun x ↦ x + 1, measurable_id.add_const 1⟩
    let m : MeasCat.of ℝ ⟶ (measCatBinaryProductCone (MeasCat.of Bool) (MeasCat.of ℝ)).pt :=
      BinaryFan.IsLimit.lift (measCatBinaryProductLimit (MeasCat.of Bool) (MeasCat.of ℝ)) f g
    Nonempty (HasBinaryProducts MeasCat.{0}) ∧
      (∀ [HasBinaryProduct (MeasCat.of Bool) (MeasCat.of ℝ)],
        Nonempty ((MeasCat.of Bool ⨯ MeasCat.of ℝ) ≅ MeasCat.of (Bool × ℝ)) ∧
          (measCatBinaryProductIso (MeasCat.of Bool) (MeasCat.of ℝ)).hom
            (Limits.prod.lift f g (2 : ℝ)) = (true, 3)) ∧
      m ≫ (measCatBinaryProductCone (MeasCat.of Bool) (MeasCat.of ℝ)).fst = f ∧
      m ≫ (measCatBinaryProductCone (MeasCat.of Bool) (MeasCat.of ℝ)).snd = g ∧
      m (-1 : ℝ) = (false, 0) ∧
      m (2 : ℝ) = (true, 3) ∧
      m ⁻¹' ({true} ×ˢ Set.Ici (0 : ℝ)) = Set.Ici (0 : ℝ) ∧
      MeasurableSet (m ⁻¹' ({true} ×ˢ Set.Ici (0 : ℝ))) := by
  intro f g m
  refine ⟨⟨measCatHasBinaryProducts⟩, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro _
    refine ⟨⟨measCatBinaryProductIso (MeasCat.of Bool) (MeasCat.of ℝ)⟩, ?_⟩
    have hcomp :
        Limits.prod.lift f g ≫
          (measCatBinaryProductIso (MeasCat.of Bool) (MeasCat.of ℝ)).hom = m :=
      measCat_prod_lift_comp_binaryProductIso_hom f g
    have hev : (measCatBinaryProductIso (MeasCat.of Bool) (MeasCat.of ℝ)).hom
        (Limits.prod.lift f g (2 : ℝ)) = m (2 : ℝ) :=
      congrArg (fun k : MeasCat.of ℝ ⟶ MeasCat.of (Bool × ℝ) ↦ k (2 : ℝ)) hcomp
    rw [hev]
    change (decide ((0 : ℝ) ≤ 2), (2 : ℝ) + 1) = (true, 3)
    norm_num
  · change (decide ((0 : ℝ) ≤ -1), (-1 : ℝ) + 1) = (false, 0)
    norm_num
  · change (decide ((0 : ℝ) ≤ 2), (2 : ℝ) + 1) = (true, 3)
    norm_num
  · rw [measCatBinaryProduct_lift_preimage_prod]
    ext x
    change (decide (0 ≤ x) = true ∧ 0 ≤ x + 1) ↔ 0 ≤ x
    rw [decide_eq_true_eq]
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, by linarith⟩⟩
  · exact measurableSet_preimage_prodMk_prod f g
      (measurableSet_singleton true) measurableSet_Ici

end MeasCatProducts

end Papers.arxiv_2111_13837
