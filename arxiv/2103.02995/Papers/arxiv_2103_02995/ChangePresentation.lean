module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert D. Gray, Nik Ruškuc, "ON GROUPS OF
   UNITS OF SPECIAL AND ONE-RELATOR INVERSE MONOIDS", arXiv:2103.02995v2,
   https://arxiv.org/abs/2103.02995, DOI: https://doi.org/10.1017/s1474748023000439. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02995.Sandwiched

import TauCeti.GroupTheory.PresentedGroup

/-!
# Section 3 (Part 1B): Presentation Change and Substitutions Free for Presentations

Formalizes Theorem 3.2 (L946–1037), Remarks 3.3–3.5 (L1041–1058), the
sharpness counterexample for reduced pieces (L1065–1068), Definition 3.6 (L1075–1087),
and Corollary 3.7 (L1099–1117) of Gray and Ruškuc,
*On groups of units of special and one-relator inverse monoids* (`arXiv:2103.02995v2`), under
standard Lean axioms.

## Main declarations

- `changePresSubst`, `changePresPieceSet`, `changePresRelOfWords`, `changePresRel`:
  signed-word substitution `π : FreeMonoid (β × Bool) →* FreeMonoid (α × Bool)`, candidate piece
  set `{π(y) : y ∈ \overline{Y}}`, and translated relators `π(r_{i,1}') ⋯ π(r_{i,k_i}')`.
- `changePres_conGen_eq_of_rewritesTo`, `changePresMulEquivOfRewritesTo`,
  `changePres_isInvertiblePieceSetOfRewritesTo`: weakened partial-reduction form of the
  presentation-change theorem where each piece `r_{i,j}` is obtained from `π(r_{i,j}')` via
  `FreeMonoid.RewritesTo (FreeMonoid.freeGroupCancelRel α)`.
- `changePres_conGen_eq_of_words`, `changePres_conGen_eq`, `changePresMulEquivOfWords`,
  `changePresMulEquiv`, `changePres_isInvertiblePieceSetOfWords`, `changePres_isInvertiblePieceSet`,
  `changePres_unitSubgroup_eq`, `exists_changePres_of_minimalPieces_reduced`: reduced-pieces
  presentation change and its basis reformulation.
- `nonReducedExRel`, `nonReducedEx_minPieces`, `nonReducedEx_freeSubgroup_eq_bot`,
  `nonReducedEx_not_mulEquiv_freeInverseMonoid`: sharpness of the reduced-pieces assumption on
  `Inv⟨x, y | x x⁻¹ y y⁻¹ x x⁻¹ = 1⟩`.
- `freeForSubstFreeGroupHom`, `FreeForSubstitutionFreeGroup`, `freeForSubstHom`,
  `freeForSubstSubgroup`, `freeForSubstToSubgroupHom`, `FreeForSubstitution`, `FreeForOneRelator`,
  `FreeForAllPresentations`: word families free for substitution in group presentations.
- `units_mulEquiv_sandwiched_of_freeForOneRelator`, `isOneRelatorGroup_units_of_freeForOneRelator`,
  `units_mulEquiv_presentedGroup_of_freeForOneRelator`: one-relator unit group presentation when
  the minimal-piece free subgroup admits a basis free for one-relator substitutions.

## Source correspondence

- Theorem 3.2 (`main.tex` L946–1037)
  and equations `(9)` (L960–964), `(10)` (L976–978), `(11)` (L1018–1019),
  and `(12)` (L1023–1024); note the harmless index-letter typo `$x \in \overline{X}$` for
  `$y \in \overline{Y}$` at L958.
- Remark 3.4 (L1046–1049: `changePres_conGen_eq_of_rewritesTo`, `changePresMulEquivOfRewritesTo`,
  `changePres_isInvertiblePieceSetOfRewritesTo`) and Remark 3.5 (L1051–1058:
  `exists_changePres_of_minimalPieces_reduced`).
- Sharpness counterexample L1065–1068 (`nonReducedEx_not_mulEquiv_freeInverseMonoid`).
- Definition 3.6 (L1075–1087) and Corollary 3.7 (L1099–1117).
-/

public section

namespace Papers.arxiv_2103_02995

open PaperLib

universe u v w

/-! ## 1. Change of Presentation for Reduced and Rewritable Pieces
(Theorem 3.2 & Remarks 3.3–3.5, L946–1058) -/

private lemma star_coe_unit_cp {M : Type*} [InverseMonoid M] (u : Mˣ) :
    star (u : M) = ((u⁻¹ : Mˣ) : M) :=
  (InverseMonoid.eq_star_of_mul_eq_one u.mul_inv).symm

private lemma rewritesTo_mul_left {α : Type*} {R : FreeMonoid α → FreeMonoid α → Prop}
    {u₁ u₂ : FreeMonoid α} (h : FreeMonoid.RewritesTo R u₁ u₂) (v : FreeMonoid α) :
    FreeMonoid.RewritesTo R (u₁ * v) (u₂ * v) := by
  rw [FreeMonoid.rewritesTo_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    refine Relation.ReflTransGen.tail ih ?_
    rcases FreeMonoid.rewriteStep_iff.mp hstep with ⟨p, q, l, r, hlr, rfl, rfl⟩
    exact FreeMonoid.rewriteStep_iff.mpr ⟨p, q * v, l, r, hlr, by simp [mul_assoc],
      by simp [mul_assoc]⟩

private lemma rewritesTo_mul_right {α : Type*} {R : FreeMonoid α → FreeMonoid α → Prop}
    (u : FreeMonoid α) {v₁ v₂ : FreeMonoid α} (h : FreeMonoid.RewritesTo R v₁ v₂) :
    FreeMonoid.RewritesTo R (u * v₁) (u * v₂) := by
  rw [FreeMonoid.rewritesTo_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    refine Relation.ReflTransGen.tail ih ?_
    rcases FreeMonoid.rewriteStep_iff.mp hstep with ⟨p, q, l, r, hlr, rfl, rfl⟩
    exact FreeMonoid.rewriteStep_iff.mpr ⟨u * p, q, l, r, hlr, by simp [mul_assoc],
      by simp [mul_assoc]⟩

private lemma rewritesTo_list_prod {α : Type*} {R : FreeMonoid α → FreeMonoid α → Prop}
    {ι₀ : Type*} (L : List ι₀) (f g : ι₀ → FreeMonoid α)
    (hfg : ∀ x ∈ L, FreeMonoid.RewritesTo R (f x) (g x)) :
    FreeMonoid.RewritesTo R (L.map f).prod (L.map g).prod := by
  induction L with
  | nil => exact FreeMonoid.RewritesTo.refl 1
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact (rewritesTo_mul_left (hfg x List.mem_cons_self) (xs.map f).prod).trans
      (rewritesTo_mul_right (g x) (ih fun y hy ↦ hfg y (List.mem_cons_of_mem _ hy)))

private lemma rewritesTo_freeGroupCancelRel_redWord {α : Type u} [DecidableEq α]
    (w : FreeMonoid (α × Bool)) :
    FreeMonoid.RewritesTo (FreeMonoid.freeGroupCancelRel α) w (redWord w) := by
  rw [redWord_def, freeGroupToWord_def, FreeMonoid.rewritesTo_freeGroupCancelRel_iff_red,
    FreeMonoid.toList_ofList, ← FreeMonoid.ofList_toList w, FreeMonoid.toFreeGroup_ofList,
    FreeGroup.toWord_mk]
  exact FreeGroup.reduce.red

/-- Signed-word substitution `FreeMonoid (β × Bool) →* FreeMonoid (α × Bool)` extending
`y ↦ freeGroupToWord (φ (FreeGroup.of y))` for a homomorphism `φ : FreeGroup β →* F.freeSubgroup`.
-/
def changePresSubst {α : Type u} [DecidableEq α] {ι : Type v} {β : Type w}
    (F : PieceFactorisation α ι) (φ : FreeGroup β →* F.freeSubgroup) :
    FreeMonoid (β × Bool) →* FreeMonoid (α × Bool) :=
  signedSubst fun y : β ↦ freeGroupToWord (φ (FreeGroup.of y)).1

/-- Definitional unfolding of `changePresSubst`. -/
theorem changePresSubst_def {α : Type u} [DecidableEq α] {ι : Type v} {β : Type w}
    (F : PieceFactorisation α ι) (φ : FreeGroup β →* F.freeSubgroup) :
    changePresSubst F φ = signedSubst fun y : β ↦ freeGroupToWord (φ (FreeGroup.of y)).1 := by rfl

@[simp] theorem changePresSubst_of_true {α : Type u} [DecidableEq α] {ι : Type v} {β : Type w}
    (F : PieceFactorisation α ι) (φ : FreeGroup β →* F.freeSubgroup) (y : β) :
    changePresSubst F φ (FreeMonoid.of (y, true)) = freeGroupToWord (φ (FreeGroup.of y)).1 := by
  rw [changePresSubst_def, signedSubst_of_true]

@[simp] theorem changePresSubst_of_false {α : Type u} [DecidableEq α] {ι : Type v} {β : Type w}
    (F : PieceFactorisation α ι) (φ : FreeGroup β →* F.freeSubgroup) (y : β) :
    changePresSubst F φ (FreeMonoid.of (y, false)) =
      FreeMonoid.wordInv (freeGroupToWord (φ (FreeGroup.of y)).1) := by
  rw [changePresSubst_def, signedSubst_of_false]

/-- Free-group evaluation of `changePresSubst F φ w` recovers `(φ (FreeMonoid.toFreeGroup w)).1`. -/
@[simp] theorem toFreeGroup_changePresSubst {α : Type u} [DecidableEq α] {ι : Type v} {β : Type w}
    (F : PieceFactorisation α ι) (φ : FreeGroup β →* F.freeSubgroup)
    (w : FreeMonoid (β × Bool)) :
    FreeMonoid.toFreeGroup (changePresSubst F φ w) = (φ (FreeMonoid.toFreeGroup w)).1 := by
  rw [changePresSubst_def, toFreeGroup_signedSubst]
  have hhom : FreeGroup.lift
      (fun y : β ↦ FreeMonoid.toFreeGroup (freeGroupToWord (φ (FreeGroup.of y)).1)) =
      F.freeSubgroup.subtype.comp φ := by ext y; simp
  rw [hhom]; rfl

/-- Set of signed generator images `{changePresSubst F φ (FreeMonoid.of yb) | yb : β × Bool}`. -/
def changePresPieceSet {α : Type u} [DecidableEq α] {ι : Type v} {β : Type w}
    (F : PieceFactorisation α ι) (φ : FreeGroup β →* F.freeSubgroup) :
    Set (FreeMonoid (α × Bool)) :=
  Set.range fun yb : β × Bool ↦ changePresSubst F φ (FreeMonoid.of yb)

/-- Definitional unfolding of `changePresPieceSet`. -/
theorem changePresPieceSet_def {α : Type u} [DecidableEq α] {ι : Type v} {β : Type w}
    (F : PieceFactorisation α ι) (φ : FreeGroup β →* F.freeSubgroup) :
    changePresPieceSet F φ =
      Set.range fun yb : β × Bool ↦ changePresSubst F φ (FreeMonoid.of yb) := by rfl

/-- Translated relator `∏_{p ∈ F.pieces i} changePresSubst F φ (w' i p)` obtained from signed-word
preimages `w'`. -/
def changePresRelOfWords {α : Type u} [DecidableEq α] {ι : Type v} {β : Type w}
    (F : PieceFactorisation α ι) (φ : FreeGroup β →* F.freeSubgroup)
    (w' : ∀ (i : ι) (_ : {p // p ∈ F.pieces i}), FreeMonoid (β × Bool)) (i : ι) :
    FreeMonoid (α × Bool) :=
  ((F.pieces i).attach.map fun p ↦ changePresSubst F φ (w' i p)).prod

/-- Definitional unfolding of `changePresRelOfWords`. -/
theorem changePresRelOfWords_def {α : Type u} [DecidableEq α] {ι : Type v} {β : Type w}
    (F : PieceFactorisation α ι) (φ : FreeGroup β →* F.freeSubgroup)
    (w' : ∀ (i : ι) (_ : {p // p ∈ F.pieces i}), FreeMonoid (β × Bool)) (i : ι) :
    changePresRelOfWords F φ w' i =
      ((F.pieces i).attach.map fun p ↦ changePresSubst F φ (w' i p)).prod := by rfl

/-- Translated relator `∏_{p ∈ F.pieces i} changePresSubst F φ (freeGroupToWord (r' i p))` obtained
from `FreeGroup β` preimages `r'`. -/
def changePresRel {α : Type u} [DecidableEq α] {ι : Type v} {β : Type w} [DecidableEq β]
    (F : PieceFactorisation α ι) (φ : FreeGroup β →* F.freeSubgroup)
    (r' : ∀ (i : ι) (_ : {p // p ∈ F.pieces i}), FreeGroup β) (i : ι) :
    FreeMonoid (α × Bool) :=
  changePresRelOfWords F φ (fun i p ↦ freeGroupToWord (r' i p)) i

/-- Definitional unfolding of `changePresRel`. -/
theorem changePresRel_def {α : Type u} [DecidableEq α] {ι : Type v} {β : Type w} [DecidableEq β]
    (F : PieceFactorisation α ι) (φ : FreeGroup β →* F.freeSubgroup)
    (r' : ∀ (i : ι) (_ : {p // p ∈ F.pieces i}), FreeGroup β) (i : ι) :
    changePresRel F φ r' i =
      changePresRelOfWords F φ (fun i p ↦ freeGroupToWord (r' i p)) i := by rfl

private lemma mk_changePresSubst_mem_pieceUnitSubgroup
    {α : Type u} [DecidableEq α] {ι : Type v} {β : Type w}
    (F : PieceFactorisation α ι) (φ : FreeGroup β →* F.freeSubgroup)
    (u : FreeMonoid (β × Bool)) :
    ∃ g : F.pieceUnitSubgroup,
      (((g : F.pieceUnitSubgroup) : (SpecialInverseMonoid F.relSet)ˣ) :
        SpecialInverseMonoid F.relSet) =
        SpecialInverseMonoid.mkWord F.relSet (changePresSubst F φ u) := by
  induction u using FreeMonoid.inductionOn' with
  | one => exact ⟨1, by simp⟩
  | of_mul yb v ih =>
    rcases yb with ⟨y, b⟩
    rcases ih with ⟨gv, hgv⟩
    cases b with
    | true =>
      refine ⟨F.freeSubgroupToPieceUnits (φ (FreeGroup.of y)) * gv, ?_⟩
      simp [map_mul, hgv]
    | false =>
      refine ⟨(F.freeSubgroupToPieceUnits (φ (FreeGroup.of y)))⁻¹ * gv, ?_⟩
      rw [map_mul, map_mul, changePresSubst_of_false, SpecialInverseMonoid.mkWord_wordInv,
        ← F.val_freeSubgroupToPieceUnits (φ (FreeGroup.of y)), star_coe_unit_cp, ← hgv]
      rfl

private lemma changePresSubst_mem_closure_pieceSet
    {α : Type u} [DecidableEq α] {ι : Type v} {β : Type w}
    (F : PieceFactorisation α ι) (φ : FreeGroup β →* F.freeSubgroup)
    (u : FreeMonoid (β × Bool)) :
    changePresSubst F φ u ∈ Submonoid.closure (changePresPieceSet F φ) := by
  induction u using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul yb v ih =>
    rw [map_mul]
    have hmem : changePresSubst F φ (FreeMonoid.of yb) ∈ changePresPieceSet F φ := by
      rw [changePresPieceSet_def]; exact ⟨yb, rfl⟩
    exact Submonoid.mul_mem _ (Submonoid.subset_closure hmem) ih

/-- If every piece `p ∈ F.pieces i` is obtained from `changePresSubst F φ (w' i p)` via partial
free-group reductions `FreeMonoid.RewritesTo (FreeMonoid.freeGroupCancelRel α)`, then `F.relSet`
and `Set.range (changePresRelOfWords F φ w')` generate the exact same inverse-monoid presentation
congruence on `FreeInverseMonoid α`. -/
theorem changePres_conGen_eq_of_rewritesTo {α : Type u} [DecidableEq α]
    {ι : Type v} {β : Type w}
    (F : PieceFactorisation α ι) (φ : FreeGroup β →* F.freeSubgroup)
    (w' : ∀ (i : ι) (_ : {p // p ∈ F.pieces i}), FreeMonoid (β × Bool))
    (hrew : ∀ (i : ι) (p : {p // p ∈ F.pieces i}),
      FreeMonoid.RewritesTo (FreeMonoid.freeGroupCancelRel α)
        (changePresSubst F φ (w' i p)) p.1) :
    conGen (specialInverseRel F.relSet) =
      conGen (specialInverseRel (Set.range (changePresRelOfWords F φ w'))) := by
  let Q' : Set (FreeMonoid (α × Bool)) := Set.range (changePresRelOfWords F φ w')
  refine SpecialInverseMonoid.conGen_specialInverseRel_eq ?_ ?_
  · rintro _ ⟨i, rfl⟩
    have hrel_Q' : SpecialInverseMonoid.mkWord Q' (changePresRelOfWords F φ w' i) = 1 :=
      SpecialInverseMonoid.mkWord_eq_one_of_mem _ ⟨i, rfl⟩
    have hright : FreeInverseMonoid.evalSignedWord (SpecialInverseMonoid.of Q')
        (changePresRelOfWords F φ w' i) ∈
        Monoid.rightUnitSubmonoid (SpecialInverseMonoid Q') := by
      rw [SpecialInverseMonoid.evalSignedWord_of, hrel_Q']
      exact (Monoid.rightUnitSubmonoid _).one_mem
    have hrew_rel : FreeMonoid.RewritesTo (FreeMonoid.freeGroupCancelRel α)
        (changePresRelOfWords F φ w' i) (F.rel i) := by
      rw [changePresRelOfWords_def, ← F.prod_eq i]
      have h1 := rewritesTo_list_prod (F.pieces i).attach
        (fun p ↦ changePresSubst F φ (w' i p)) Subtype.val fun p _ ↦ hrew i p
      rwa [List.attach_map_subtype_val] at h1
    have heq := InverseMonoid.evalSignedWord_eq_of_rewritesTo_freeGroupCancelRel
      (SpecialInverseMonoid.of Q') hright hrew_rel
    rw [SpecialInverseMonoid.evalSignedWord_of, SpecialInverseMonoid.evalSignedWord_of,
      hrel_Q'] at heq
    exact heq.symm
  · rintro _ ⟨i, rfl⟩
    rw [changePresRelOfWords_def, map_list_prod, List.map_map]
    have hpt : ∀ p : {p // p ∈ F.pieces i},
        SpecialInverseMonoid.mkWord F.relSet (changePresSubst F φ (w' i p)) =
          SpecialInverseMonoid.mkWord F.relSet p.1 := fun p ↦ by
      obtain ⟨g, hg⟩ := mk_changePresSubst_mem_pieceUnitSubgroup F φ (w' i p)
      have hunit :
          IsUnit (SpecialInverseMonoid.mkWord F.relSet (changePresSubst F φ (w' i p))) := by
        rw [← hg]; exact ((g : F.pieceUnitSubgroup) : (SpecialInverseMonoid F.relSet)ˣ).isUnit
      have hright : FreeInverseMonoid.evalSignedWord (SpecialInverseMonoid.of F.relSet)
          (changePresSubst F φ (w' i p)) ∈
          Monoid.rightUnitSubmonoid (SpecialInverseMonoid F.relSet) := by
        rw [SpecialInverseMonoid.evalSignedWord_of]
        rcases hunit.exists_right_inv with ⟨v, hv⟩
        exact Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr ⟨v, hv⟩
      have heq := InverseMonoid.evalSignedWord_eq_of_rewritesTo_freeGroupCancelRel
        (SpecialInverseMonoid.of F.relSet) hright (hrew i p)
      rwa [SpecialInverseMonoid.evalSignedWord_of, SpecialInverseMonoid.evalSignedWord_of] at heq
    have hmap : ((F.pieces i).attach.map
        ((SpecialInverseMonoid.mkWord F.relSet) ∘ fun p ↦ changePresSubst F φ (w' i p))) =
        (F.pieces i).map (SpecialInverseMonoid.mkWord F.relSet) := by
      change ((F.pieces i).attach.map fun p ↦
          SpecialInverseMonoid.mkWord F.relSet (changePresSubst F φ (w' i p))) =
        (F.pieces i).map (SpecialInverseMonoid.mkWord F.relSet)
      conv_lhs => arg 1; ext p; rw [hpt p]
      change List.map (SpecialInverseMonoid.mkWord F.relSet ∘ Subtype.val) (F.pieces i).attach = _
      rw [← List.map_map, List.attach_map_subtype_val]
    rw [hmap, ← map_list_prod, F.prod_eq i]
    exact SpecialInverseMonoid.mkWord_eq_one_of_mem _ (F.mem_relSet_iff.mpr ⟨i, rfl⟩)

/-- Canonical isomorphism `SpecialInverseMonoid F.relSet ≃* SpecialInverseMonoid Q'` under the
partial free-reduction hypothesis `hrew`. -/
def changePresMulEquivOfRewritesTo {α : Type u} [DecidableEq α] {ι : Type v} {β : Type w}
    (F : PieceFactorisation α ι) (φ : FreeGroup β →* F.freeSubgroup)
    (w' : ∀ (i : ι) (_ : {p // p ∈ F.pieces i}), FreeMonoid (β × Bool))
    (hrew : ∀ (i : ι) (p : {p // p ∈ F.pieces i}),
      FreeMonoid.RewritesTo (FreeMonoid.freeGroupCancelRel α)
        (changePresSubst F φ (w' i p)) p.1) :
    SpecialInverseMonoid F.relSet ≃*
      SpecialInverseMonoid (Set.range (changePresRelOfWords F φ w')) :=
  SpecialInverseMonoid.equivOfConEq (changePres_conGen_eq_of_rewritesTo F φ w' hrew)

/-- Under the partial free-reduction hypothesis `hrew`, `changePresPieceSet F φ` is a set of
invertible pieces for the translated presentation `Set.range (changePresRelOfWords F φ w')`. -/
theorem changePres_isInvertiblePieceSetOfRewritesTo {α : Type u} [DecidableEq α]
    {ι : Type v} {β : Type w}
    (F : PieceFactorisation α ι) (φ : FreeGroup β →* F.freeSubgroup)
    (w' : ∀ (i : ι) (_ : {p // p ∈ F.pieces i}), FreeMonoid (β × Bool))
    (hrew : ∀ (i : ι) (p : {p // p ∈ F.pieces i}),
      FreeMonoid.RewritesTo (FreeMonoid.freeGroupCancelRel α)
        (changePresSubst F φ (w' i p)) p.1) :
    IsInvertiblePieceSet (Set.range (changePresRelOfWords F φ w')) (changePresPieceSet F φ) := by
  rw [isInvertiblePieceSet_iff]
  refine ⟨?_, ?_⟩
  · intro p hp
    rw [changePresPieceSet_def] at hp
    rcases hp with ⟨yb, rfl⟩
    obtain ⟨g, hg⟩ := mk_changePresSubst_mem_pieceUnitSubgroup F φ (FreeMonoid.of yb)
    have hunit : IsUnit (SpecialInverseMonoid.mkWord F.relSet
        (changePresSubst F φ (FreeMonoid.of yb))) := by
      rw [← hg]; exact ((g : F.pieceUnitSubgroup) : (SpecialInverseMonoid F.relSet)ˣ).isUnit
    have heq := SpecialInverseMonoid.equivOfConEq_mkWord
      (changePres_conGen_eq_of_rewritesTo F φ w' hrew)
      (changePresSubst F φ (FreeMonoid.of yb))
    rw [← heq]
    exact hunit.map (SpecialInverseMonoid.equivOfConEq _)
  · rintro _ ⟨i, rfl⟩
    rw [changePresRelOfWords_def]
    have hprod : ∀ L : List {p // p ∈ F.pieces i},
        (L.map fun p ↦ changePresSubst F φ (w' i p)).prod ∈
          Submonoid.closure (changePresPieceSet F φ) := by
      intro L
      induction L with
      | nil => simp
      | cons p ps ih =>
        rw [List.map_cons, List.prod_cons]
        exact Submonoid.mul_mem _ (changePresSubst_mem_closure_pieceSet F φ (w' i p)) ih
    exact hprod (F.pieces i).attach

private lemma rewritesTo_of_isReduced_piece {α : Type u} [DecidableEq α] {ι : Type v} {β : Type w}
    (F : PieceFactorisation α ι) (hred : ∀ p ∈ F.pieceSet, FreeGroup.IsReduced p.toList)
    (φ : FreeGroup β →* F.freeSubgroup)
    (w' : ∀ (i : ι) (_ : {p // p ∈ F.pieces i}), FreeMonoid (β × Bool))
    (hw' : ∀ (i : ι) (p : {p // p ∈ F.pieces i}),
      (φ (FreeMonoid.toFreeGroup (w' i p))).1 = FreeMonoid.toFreeGroup p.1)
    (i : ι) (p : {p // p ∈ F.pieces i}) :
    FreeMonoid.RewritesTo (FreeMonoid.freeGroupCancelRel α)
      (changePresSubst F φ (w' i p)) p.1 := by
  have hred_eq : redWord (changePresSubst F φ (w' i p)) = p.1 := by
    rw [redWord_def, toFreeGroup_changePresSubst, hw' i p, ← redWord_def]
    exact redWord_eq_self_of_isReduced (hred p.1 (F.mem_pieceSet_iff.mpr ⟨i, p.2⟩))
  rw [← hred_eq]
  exact rewritesTo_freeGroupCancelRel_redWord (changePresSubst F φ (w' i p))

/-- If all pieces of `F` are freely reduced words and each signed word `w' i p` lifts `p` along
`φ`, then `F.relSet` and `Set.range (changePresRelOfWords F φ w')` generate the exact same
inverse-monoid presentation congruence on `FreeInverseMonoid α`. -/
theorem changePres_conGen_eq_of_words {α : Type u} [DecidableEq α] {ι : Type v} {β : Type w}
    (F : PieceFactorisation α ι) (hred : ∀ p ∈ F.pieceSet, FreeGroup.IsReduced p.toList)
    (φ : FreeGroup β →* F.freeSubgroup)
    (w' : ∀ (i : ι) (_ : {p // p ∈ F.pieces i}), FreeMonoid (β × Bool))
    (hw' : ∀ (i : ι) (p : {p // p ∈ F.pieces i}),
      (φ (FreeMonoid.toFreeGroup (w' i p))).1 = FreeMonoid.toFreeGroup p.1) :
    conGen (specialInverseRel F.relSet) =
      conGen (specialInverseRel (Set.range (changePresRelOfWords F φ w'))) :=
  changePres_conGen_eq_of_rewritesTo F φ w' (rewritesTo_of_isReduced_piece F hred φ w' hw')

/-- Presentation congruence equality between `F.relSet` and `Set.range (changePresRel F φ r')` when
all pieces of `F` are freely reduced and `r' i p ∈ FreeGroup β` lifts `p` along `φ`. -/
theorem changePres_conGen_eq {α : Type u} [DecidableEq α] {ι : Type v} {β : Type w}
    [DecidableEq β] (F : PieceFactorisation α ι)
    (hred : ∀ p ∈ F.pieceSet, FreeGroup.IsReduced p.toList)
    (φ : FreeGroup β →* F.freeSubgroup)
    (r' : ∀ (i : ι) (_ : {p // p ∈ F.pieces i}), FreeGroup β)
    (hr' : ∀ (i : ι) (p : {p // p ∈ F.pieces i}),
      (φ (r' i p)).1 = FreeMonoid.toFreeGroup p.1) :
    conGen (specialInverseRel F.relSet) =
      conGen (specialInverseRel (Set.range (changePresRel F φ r'))) :=
  changePres_conGen_eq_of_words F hred φ (fun i p ↦ freeGroupToWord (r' i p)) fun i p ↦ by
    rw [toFreeGroup_freeGroupToWord]; exact hr' i p

/-- Canonical isomorphism `SpecialInverseMonoid F.relSet ≃* SpecialInverseMonoid Q'` for reduced
pieces and signed-word preimages `w'`. -/
def changePresMulEquivOfWords {α : Type u} [DecidableEq α] {ι : Type v} {β : Type w}
    (F : PieceFactorisation α ι) (hred : ∀ p ∈ F.pieceSet, FreeGroup.IsReduced p.toList)
    (φ : FreeGroup β →* F.freeSubgroup)
    (w' : ∀ (i : ι) (_ : {p // p ∈ F.pieces i}), FreeMonoid (β × Bool))
    (hw' : ∀ (i : ι) (p : {p // p ∈ F.pieces i}),
      (φ (FreeMonoid.toFreeGroup (w' i p))).1 = FreeMonoid.toFreeGroup p.1) :
    SpecialInverseMonoid F.relSet ≃*
      SpecialInverseMonoid (Set.range (changePresRelOfWords F φ w')) :=
  SpecialInverseMonoid.equivOfConEq (changePres_conGen_eq_of_words F hred φ w' hw')

/-- Canonical isomorphism `SpecialInverseMonoid F.relSet ≃* SpecialInverseMonoid Q'` for reduced
pieces and `FreeGroup β` preimages `r'`. -/
def changePresMulEquiv {α : Type u} [DecidableEq α] {ι : Type v} {β : Type w} [DecidableEq β]
    (F : PieceFactorisation α ι) (hred : ∀ p ∈ F.pieceSet, FreeGroup.IsReduced p.toList)
    (φ : FreeGroup β →* F.freeSubgroup)
    (r' : ∀ (i : ι) (_ : {p // p ∈ F.pieces i}), FreeGroup β)
    (hr' : ∀ (i : ι) (p : {p // p ∈ F.pieces i}),
      (φ (r' i p)).1 = FreeMonoid.toFreeGroup p.1) :
    SpecialInverseMonoid F.relSet ≃*
      SpecialInverseMonoid (Set.range (changePresRel F φ r')) :=
  SpecialInverseMonoid.equivOfConEq (changePres_conGen_eq F hred φ r' hr')

/-- When all pieces of `F` are freely reduced and each `w' i p` lifts `p` along `φ`,
`changePresPieceSet F φ` is a set of invertible pieces for
`Set.range (changePresRelOfWords F φ w')`. -/
theorem changePres_isInvertiblePieceSetOfWords {α : Type u} [DecidableEq α]
    {ι : Type v} {β : Type w} (F : PieceFactorisation α ι)
    (hred : ∀ p ∈ F.pieceSet, FreeGroup.IsReduced p.toList)
    (φ : FreeGroup β →* F.freeSubgroup)
    (w' : ∀ (i : ι) (_ : {p // p ∈ F.pieces i}), FreeMonoid (β × Bool))
    (hw' : ∀ (i : ι) (p : {p // p ∈ F.pieces i}),
      (φ (FreeMonoid.toFreeGroup (w' i p))).1 = FreeMonoid.toFreeGroup p.1) :
    IsInvertiblePieceSet (Set.range (changePresRelOfWords F φ w')) (changePresPieceSet F φ) :=
  changePres_isInvertiblePieceSetOfRewritesTo F φ w'
    (rewritesTo_of_isReduced_piece F hred φ w' hw')

/-- `FreeGroup β`-preimage form of `changePres_isInvertiblePieceSetOfWords`. -/
theorem changePres_isInvertiblePieceSet {α : Type u} [DecidableEq α]
    {ι : Type v} {β : Type w} [DecidableEq β] (F : PieceFactorisation α ι)
    (hred : ∀ p ∈ F.pieceSet, FreeGroup.IsReduced p.toList)
    (φ : FreeGroup β →* F.freeSubgroup)
    (r' : ∀ (i : ι) (_ : {p // p ∈ F.pieces i}), FreeGroup β)
    (hr' : ∀ (i : ι) (p : {p // p ∈ F.pieces i}),
      (φ (r' i p)).1 = FreeMonoid.toFreeGroup p.1) :
    IsInvertiblePieceSet (Set.range (changePresRel F φ r')) (changePresPieceSet F φ) :=
  changePres_isInvertiblePieceSetOfWords F hred φ (fun i p ↦ freeGroupToWord (r' i p)) fun i p ↦ by
    rw [toFreeGroup_freeGroupToWord]; exact hr' i p

/-- For any surjective homomorphism `φ : FreeGroup β →* F.freeSubgroup`, the unit images of
`changePresPieceSet F φ` (and already of the positive generator images `y : β`) generate the exact
same subgroup of `(SpecialInverseMonoid F.relSet)ˣ` as `F.pieceUnitSubgroup`. -/
theorem changePres_unitSubgroup_eq {α : Type u} [DecidableEq α] {ι : Type v} {β : Type w}
    (F : PieceFactorisation α ι) (φ : FreeGroup β →* F.freeSubgroup)
    (hφ : Function.Surjective φ) :
    Subgroup.closure
        {u : (SpecialInverseMonoid F.relSet)ˣ |
          (u : SpecialInverseMonoid F.relSet) ∈
            SpecialInverseMonoid.mkWord F.relSet '' changePresPieceSet F φ} =
      F.pieceUnitSubgroup ∧
    Subgroup.closure
        {u : (SpecialInverseMonoid F.relSet)ˣ |
          ∃ y : β, (u : SpecialInverseMonoid F.relSet) =
            SpecialInverseMonoid.mkWord F.relSet (freeGroupToWord (φ (FreeGroup.of y)).1)} =
      F.pieceUnitSubgroup := by
  let S_pos : Set (SpecialInverseMonoid F.relSet)ˣ :=
    {u : (SpecialInverseMonoid F.relSet)ˣ |
      ∃ y : β, (u : SpecialInverseMonoid F.relSet) =
        SpecialInverseMonoid.mkWord F.relSet (freeGroupToWord (φ (FreeGroup.of y)).1)}
  let S_all : Set (SpecialInverseMonoid F.relSet)ˣ :=
    {u : (SpecialInverseMonoid F.relSet)ˣ |
      (u : SpecialInverseMonoid F.relSet) ∈
        SpecialInverseMonoid.mkWord F.relSet '' changePresPieceSet F φ}
  have hpos_sub : S_pos ⊆ S_all := by
    rintro u ⟨y, hy⟩
    refine ⟨changePresSubst F φ (FreeMonoid.of (y, true)), ?_, ?_⟩
    · rw [changePresPieceSet_def]
      exact ⟨(y, true), rfl⟩
    · rw [changePresSubst_of_true]
      exact hy.symm
  have hall_le : Subgroup.closure S_all ≤ F.pieceUnitSubgroup := by
    rw [Subgroup.closure_le]
    rintro u ⟨w, hw, hu⟩
    rw [changePresPieceSet_def] at hw
    rcases hw with ⟨yb, rfl⟩
    obtain ⟨g, hg⟩ := mk_changePresSubst_mem_pieceUnitSubgroup F φ (FreeMonoid.of yb)
    have hug : u = g.1 := Units.ext (by rw [← hu, hg])
    exact hug ▸ g.2
  have hpiece_le_pos : F.pieceUnitSubgroup ≤ Subgroup.closure S_pos := by
    intro u hu
    obtain ⟨g, hg⟩ := hφ (F.freeSubgroupToPieceUnits_surjective ⟨u, hu⟩).choose
    have hg_spec := (F.freeSubgroupToPieceUnits_surjective ⟨u, hu⟩).choose_spec
    have hhom_mem : ∀ x : FreeGroup β,
        ((F.freeSubgroupToPieceUnits (φ x)).1 : (SpecialInverseMonoid F.relSet)ˣ) ∈
          Subgroup.closure S_pos := by
      let ψ : FreeGroup β →* (SpecialInverseMonoid F.relSet)ˣ :=
        F.pieceUnitSubgroup.subtype.comp (F.freeSubgroupToPieceUnits.comp φ)
      intro x
      change ψ x ∈ Subgroup.closure S_pos
      induction x using FreeGroup.induction_on with
      | one => simp
      | of y =>
        refine Subgroup.subset_closure ⟨y, ?_⟩
        simp [ψ]
      | inv_of y ih =>
        rw [map_inv]
        exact Subgroup.inv_mem _ ih
      | mul a b iha ihb =>
        rw [map_mul]
        exact Subgroup.mul_mem _ iha ihb
    have hu_eq : ((F.freeSubgroupToPieceUnits (φ g)).1 : (SpecialInverseMonoid F.relSet)ˣ) = u := by
      rw [hg, hg_spec]
    exact hu_eq ▸ hhom_mem g
  have hpos_eq : Subgroup.closure S_pos = F.pieceUnitSubgroup :=
    le_antisymm ((Subgroup.closure_mono hpos_sub).trans hall_le) hpiece_le_pos
  have hall_eq : Subgroup.closure S_all = F.pieceUnitSubgroup :=
    le_antisymm hall_le (hpos_eq ▸ Subgroup.closure_mono hpos_sub)
  exact ⟨hall_eq, hpos_eq⟩

/-- For any presentation `r : ι → FreeMonoid (α × Bool)` whose minimal invertible pieces are
freely reduced words and any free basis `φ : FreeGroup β ≃* H` of the subgroup `H` generated by the
minimal invertible pieces, there exists an equivalent presentation `s : ι → FreeMonoid (α × Bool)`
on the same index type `ι` for which the signed basis words form a set of invertible pieces and the
basis `{φ(FreeGroup.of y) | y : β}` generates the full group of units
`(SpecialInverseMonoid (Set.range s))ˣ`. -/
theorem exists_changePres_of_minimalPieces_reduced {α : Type u} [DecidableEq α]
    {ι : Type v} {β : Type w} (r : ι → FreeMonoid (α × Bool))
    (hred : ∀ p ∈ relatorMinimalPieces (Set.range r), FreeGroup.IsReduced p.toList)
    (φ : FreeGroup β ≃* (minimalPieceFactorisation r).freeSubgroup) :
    ∃ s : ι → FreeMonoid (α × Bool),
      conGen (specialInverseRel (Set.range r)) = conGen (specialInverseRel (Set.range s)) ∧
      IsInvertiblePieceSet (Set.range s)
        (changePresPieceSet (minimalPieceFactorisation r) φ.toMonoidHom) ∧
      Subgroup.closure
        {u : (SpecialInverseMonoid (Set.range s))ˣ |
          ∃ y : β, (u : SpecialInverseMonoid (Set.range s)) =
            SpecialInverseMonoid.mkWord (Set.range s) (freeGroupToWord (φ (FreeGroup.of y)).1)} =
        ⊤ := by
  classical
  let F := minimalPieceFactorisation r
  have hredF : ∀ p ∈ F.pieceSet, FreeGroup.IsReduced p.toList := by
    rw [minimalPieceFactorisation_pieceSet]
    exact hred
  let r' : ∀ (i : ι) (_ : {p // p ∈ F.pieces i}), FreeGroup β :=
    fun i p ↦ φ.symm ⟨FreeMonoid.toFreeGroup p.1,
      F.toFreeGroup_mem_freeSubgroup (F.mem_pieceSet_iff.mpr ⟨i, p.2⟩)⟩
  have hr' : ∀ (i : ι) (p : {p // p ∈ F.pieces i}),
      (φ.toMonoidHom (r' i p)).1 = FreeMonoid.toFreeGroup p.1 := by
    intro i p
    simp [r']
  let s : ι → FreeMonoid (α × Bool) := changePresRel F φ.toMonoidHom r'
  have hcon : conGen (specialInverseRel F.relSet) = conGen (specialInverseRel (Set.range s)) :=
    changePres_conGen_eq F hredF φ.toMonoidHom r' hr'
  refine ⟨s, hcon, changePres_isInvertiblePieceSet F hredF φ.toMonoidHom r' hr', ?_⟩
  let e : SpecialInverseMonoid F.relSet ≃* SpecialInverseMonoid (Set.range s) :=
    SpecialInverseMonoid.equivOfConEq hcon
  let eU : (SpecialInverseMonoid F.relSet)ˣ ≃* (SpecialInverseMonoid (Set.range s))ˣ :=
    Units.mapEquiv e
  have hgen_r : Subgroup.closure
      {u : (SpecialInverseMonoid F.relSet)ˣ |
        ∃ y : β, (u : SpecialInverseMonoid F.relSet) =
          SpecialInverseMonoid.mkWord F.relSet (freeGroupToWord (φ (FreeGroup.of y)).1)} = ⊤ := by
    have hsub := (changePres_unitSubgroup_eq F φ.toMonoidHom φ.surjective).2
    simp only [MulEquiv.coe_toMonoidHom] at hsub
    rw [hsub, minimalPieceFactorisation_pieceUnitSubgroup_eq_top r]
  rw [eq_top_iff]
  intro u _
  have hu_pre : eU.symm u ∈ (⊤ : Subgroup (SpecialInverseMonoid F.relSet)ˣ) :=
    Subgroup.mem_top _
  rw [← hgen_r] at hu_pre
  have hle :
      Subgroup.closure
          {u : (SpecialInverseMonoid F.relSet)ˣ |
            ∃ y : β, (u : SpecialInverseMonoid F.relSet) =
              SpecialInverseMonoid.mkWord F.relSet (freeGroupToWord (φ (FreeGroup.of y)).1)} ≤
        Subgroup.comap eU.toMonoidHom
          (Subgroup.closure {v : (SpecialInverseMonoid (Set.range s))ˣ |
            ∃ y : β, (v : SpecialInverseMonoid (Set.range s)) =
              SpecialInverseMonoid.mkWord (Set.range s)
                (freeGroupToWord (φ (FreeGroup.of y)).1)}) := by
    rw [Subgroup.closure_le]
    rintro v ⟨y, hv⟩
    change eU v ∈ Subgroup.closure _
    refine Subgroup.subset_closure ⟨y, ?_⟩
    change e (v : SpecialInverseMonoid F.relSet) =
      SpecialInverseMonoid.mkWord (Set.range s) (freeGroupToWord (φ (FreeGroup.of y)).1)
    rw [hv, SpecialInverseMonoid.equivOfConEq_mkWord]
  have hmem := hle hu_pre
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at hmem
  exact hmem

/-! ## 2. Sharpness of the Reduced-Pieces Assumption (L1065–1068)

In `M = Inv⟨x, y | x x⁻¹ y y⁻¹ x x⁻¹ = 1⟩`, the minimal invertible pieces are `x x⁻¹` and `y y⁻¹`,
which generate the trivial subgroup `⊥` in `FreeGroup Bool`, yet `M` is not isomorphic to the free
inverse monoid `FreeInverseMonoid Bool`. -/

/-- Local decidable equality on `FreeMonoid` for finite word checks in concrete presentations. -/
private local instance instDecidableEqFreeMonoidChangePres {γ : Type*} [DecidableEq γ] :
    DecidableEq (FreeMonoid γ) :=
  FreeMonoid.toListEquiv.decidableEq

/-- Signed word `x x⁻¹` (`false` representing `x`) in the two-generator counterexample. -/
@[expose] def nonReducedExPieceX : FreeMonoid (Bool × Bool) :=
  FreeMonoid.of (false, true) * FreeMonoid.of (false, false)

/-- Signed word `y y⁻¹` (`true` representing `y`) in the two-generator counterexample. -/
@[expose] def nonReducedExPieceY : FreeMonoid (Bool × Bool) :=
  FreeMonoid.of (true, true) * FreeMonoid.of (true, false)

/-- Defining relator `x x⁻¹ y y⁻¹ x x⁻¹` on two generators `Bool`. -/
@[expose] def nonReducedExRel : FreeMonoid (Bool × Bool) :=
  nonReducedExPieceX * nonReducedExPieceY * nonReducedExPieceX

/-- Singleton relator set `{x x⁻¹ y y⁻¹ x x⁻¹}` on two generators `Bool`. -/
@[expose] def nonReducedExRelSet : Set (FreeMonoid (Bool × Bool)) :=
  {nonReducedExRel}

private lemma not_isUnit_bicyclic_p_changePres : ¬ IsUnit Semigroup.BicyclicMonoid.p := by
  rintro ⟨u, hup⟩
  have hmul : (↑u⁻¹ : Semigroup.BicyclicMonoid) * Semigroup.BicyclicMonoid.p = 1 := by
    rw [← hup]; exact u.inv_mul
  have h1 := congrArg Semigroup.BicyclicMonoid.left hmul
  have h2 := congrArg Semigroup.BicyclicMonoid.right hmul
  simp only [Semigroup.BicyclicMonoid.mul_left, Semigroup.BicyclicMonoid.mul_right,
    Semigroup.BicyclicMonoid.p_left, Semigroup.BicyclicMonoid.p_right,
    Semigroup.BicyclicMonoid.one_left, Semigroup.BicyclicMonoid.one_right] at h1 h2
  omega

private def nonReducedExToBicyclicX :
    SpecialInverseMonoid nonReducedExRelSet →* Semigroup.BicyclicMonoid :=
  SpecialInverseMonoid.lift nonReducedExRelSet
    (f := fun b : Bool ↦ cond b 1 Semigroup.BicyclicMonoid.p) fun r hr ↦ by
      change r ∈ {nonReducedExRel} at hr; rw [Set.mem_singleton_iff] at hr; subst hr
      simp [nonReducedExRel, nonReducedExPieceX, nonReducedExPieceY,
        Semigroup.BicyclicMonoid.star_p, Semigroup.BicyclicMonoid.p_mul_q]

private def nonReducedExToBicyclicY :
    SpecialInverseMonoid nonReducedExRelSet →* Semigroup.BicyclicMonoid :=
  SpecialInverseMonoid.lift nonReducedExRelSet
    (f := fun b : Bool ↦ cond b Semigroup.BicyclicMonoid.p 1) fun r hr ↦ by
      change r ∈ {nonReducedExRel} at hr; rw [Set.mem_singleton_iff] at hr; subst hr
      simp [nonReducedExRel, nonReducedExPieceX, nonReducedExPieceY,
        Semigroup.BicyclicMonoid.star_p, Semigroup.BicyclicMonoid.p_mul_q]

/-- Both `x x⁻¹` and `y y⁻¹` evaluate to `1` in `SpecialInverseMonoid nonReducedExRelSet`. -/
theorem nonReducedEx_mk_pieces_eq_one :
    SpecialInverseMonoid.mkWord nonReducedExRelSet nonReducedExPieceX = 1 ∧
      SpecialInverseMonoid.mkWord nonReducedExRelSet nonReducedExPieceY = 1 := by
  let ex := SpecialInverseMonoid.mkWord nonReducedExRelSet nonReducedExPieceX
  let ey := SpecialInverseMonoid.mkWord nonReducedExRelSet nonReducedExPieceY
  have hex_idem : ex * ex = ex := by
    have hmem : ex ∈ InverseSemigroup.idempotents (SpecialInverseMonoid nonReducedExRelSet) := by
      simpa [ex, nonReducedExPieceX, map_mul] using
        InverseSemigroup.mul_star_self_mem_idempotents
          (SpecialInverseMonoid.of nonReducedExRelSet false)
    exact InverseSemigroup.mem_idempotents_iff.mp hmem
  have hmem_rel : nonReducedExRel ∈ nonReducedExRelSet := Set.mem_singleton nonReducedExRel
  have hrel : ex * ey * ex = 1 := by
    simpa [ex, ey, nonReducedExRel, map_mul] using
      SpecialInverseMonoid.mkWord_eq_one_of_mem _ hmem_rel
  have hex1 : ex = 1 := by
    calc ex = ex * (ex * ey * ex) := by rw [hrel, mul_one]
      _ = (ex * ex) * ey * ex := by simp [mul_assoc]
      _ = ex * ey * ex := by rw [hex_idem]
      _ = 1 := hrel
  exact ⟨hex1, by simpa [hex1] using hrel⟩

private lemma isMinimalInvertible_of_length_two {γ M : Type*} [Monoid M]
    (π : FreeMonoid γ →* M) {a b : γ}
    (hunit : IsUnit (π (FreeMonoid.of a * FreeMonoid.of b)))
    (hnot : ¬ IsUnit (π (FreeMonoid.of a))) :
    FreeMonoid.IsMinimalInvertible π (FreeMonoid.of a * FreeMonoid.of b) := by
  refine ⟨fun h1 ↦ ?_, hunit, fun p q hpq hp1 hq1 hp_unit ↦ ?_⟩
  · have hlen := congrArg (fun w ↦ w.toList.length) h1; simp at hlen
  · have hlen : (FreeMonoid.of a * FreeMonoid.of b).toList.length =
        p.toList.length + q.toList.length := by
      rw [hpq, FreeMonoid.toList_mul, List.length_append]
    have hp_pos : 0 < p.toList.length :=
      Nat.pos_of_ne_zero fun h0 ↦ hp1 (FreeMonoid.ext (List.length_eq_zero_iff.mp h0))
    have hq_pos : 0 < q.toList.length :=
      Nat.pos_of_ne_zero fun h0 ↦ hq1 (FreeMonoid.ext (List.length_eq_zero_iff.mp h0))
    have hlen2 : (FreeMonoid.of a * FreeMonoid.of b).toList.length = 2 := by simp
    have hp_len1 : p.toList.length = 1 := by omega
    have hp_eq : p = FreeMonoid.of a := by
      have htake : FreeMonoid.ofList ((FreeMonoid.of a * FreeMonoid.of b).toList.take
          p.toList.length) = p := by
        rw [hpq, FreeMonoid.toList_mul, List.take_left, FreeMonoid.ofList_toList]
      rw [← htake, hp_len1]; rfl
    exact hnot (hp_eq ▸ hp_unit)

/-- Exact minimal invertible piece decomposition `[x x⁻¹, y y⁻¹, x x⁻¹]` and minimal piece set
`{x x⁻¹, y y⁻¹}` of `SpecialInverseMonoid nonReducedExRelSet`. -/
theorem nonReducedEx_minPieces :
    relatorMinPieceList nonReducedExRelSet nonReducedExRel
        (Set.mem_singleton nonReducedExRel) =
      [nonReducedExPieceX, nonReducedExPieceY, nonReducedExPieceX] ∧
    relatorMinimalPieces nonReducedExRelSet = {nonReducedExPieceX, nonReducedExPieceY} := by
  obtain ⟨hex1, hey1⟩ := nonReducedEx_mk_pieces_eq_one
  have hx_not : ¬ IsUnit (SpecialInverseMonoid.mkWord nonReducedExRelSet
      (FreeMonoid.of (false, true))) := fun hu ↦
    not_isUnit_bicyclic_p_changePres (by
      simpa [nonReducedExToBicyclicX] using hu.map nonReducedExToBicyclicX)
  have hy_not : ¬ IsUnit (SpecialInverseMonoid.mkWord nonReducedExRelSet
      (FreeMonoid.of (true, true))) := fun hu ↦
    not_isUnit_bicyclic_p_changePres (by
      simpa [nonReducedExToBicyclicY] using hu.map nonReducedExToBicyclicY)
  have hminX : FreeMonoid.IsMinimalInvertible (SpecialInverseMonoid.mkWord nonReducedExRelSet)
      nonReducedExPieceX := isMinimalInvertible_of_length_two _ (hex1 ▸ isUnit_one) hx_not
  have hminY : FreeMonoid.IsMinimalInvertible (SpecialInverseMonoid.mkWord nonReducedExRelSet)
      nonReducedExPieceY := isMinimalInvertible_of_length_two _ (hey1 ▸ isUnit_one) hy_not
  have hlist : relatorMinPieceList nonReducedExRelSet nonReducedExRel
      (Set.mem_singleton nonReducedExRel) =
      [nonReducedExPieceX, nonReducedExPieceY, nonReducedExPieceX] := by
    symm
    refine relatorMinPieceList_unique (Set.mem_singleton nonReducedExRel) ?_
      (by simp [nonReducedExRel, mul_assoc])
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  refine ⟨hlist, ?_⟩
  ext p
  simp only [mem_relatorMinimalPieces_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨r, hr, hp⟩
    have hr_eq : r = nonReducedExRel := hr; subst hr_eq
    rw [hlist] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl) <;>
      exact ⟨nonReducedExRel, Set.mem_singleton nonReducedExRel, by rw [hlist]; simp⟩

/-- In `FreeGroup Bool`, the minimal invertible pieces of `x x⁻¹ y y⁻¹ x x⁻¹` generate the trivial
subgroup `⊥`. -/
theorem nonReducedEx_freeSubgroup_eq_bot :
    (minimalPieceFactorisation (fun _ : Unit ↦ nonReducedExRel)).freeSubgroup = ⊥ := by
  have hset : Set.range (fun _ : Unit ↦ nonReducedExRel) = nonReducedExRelSet := Set.range_const
  rw [PieceFactorisation.freeSubgroup_def, minimalPieceFactorisation_pieceSet,
    hset, nonReducedEx_minPieces.2, Subgroup.closure_eq_bot_iff]
  rintro g ⟨p, hp, rfl⟩
  rcases hp with rfl | rfl <;> exact FreeGroup.toWord_injective (by decide)

private def emptySpecialEquivFreeInverseMonoid (γ : Type u) :
    SpecialInverseMonoid (∅ : Set (FreeMonoid (γ × Bool))) ≃* FreeInverseMonoid γ :=
  MonoidHom.toMulEquiv (SpecialInverseMonoid.lift ∅ (f := FreeInverseMonoid.of) (by simp))
    (FreeInverseMonoid.lift (SpecialInverseMonoid.of ∅))
    (SpecialInverseMonoid.hom_ext _ fun _ ↦ by simp) (FreeInverseMonoid.hom_ext fun _ ↦ by simp)

private lemma rightUnitSubmonoid_freeInverseMonoid_eq_bot (γ : Type u) :
    Monoid.rightUnitSubmonoid (FreeInverseMonoid γ) = ⊥ := by
  rw [eq_bot_iff]; intro z hz
  rw [Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one] at hz
  rcases hz with ⟨w, hzw⟩
  let e := (emptySpecialEquivFreeInverseMonoid γ).symm
  have hez : e z ∈ Monoid.rightUnitSubmonoid
      (SpecialInverseMonoid (∅ : Set (FreeMonoid (γ × Bool)))) := by
    rw [Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one]
    exact ⟨e w, by rw [← map_mul, hzw, map_one]⟩
  rw [SpecialInverseMonoid.rightUnitSubmonoid_eq_closure_prefixImages] at hez
  have hempty : SpecialInverseMonoid.prefixImages (∅ : Set (FreeMonoid (γ × Bool))) = ∅ := by
    ext x; simp [SpecialInverseMonoid.mem_prefixImages_iff]
  rw [hempty, Submonoid.closure_empty, Submonoid.mem_bot] at hez
  exact e.injective (hez.trans (map_one e).symm)

/-- Although the minimal invertible pieces of `Inv⟨x, y | x x⁻¹ y y⁻¹ x x⁻¹ = 1⟩` generate `⊥` in
`FreeGroup Bool`, `SpecialInverseMonoid nonReducedExRelSet` is not isomorphic to
`FreeInverseMonoid Bool` (nor to `SpecialInverseMonoid ∅`), showing that the reduced-pieces
assumption in the presentation-change theorem cannot be omitted. -/
theorem nonReducedEx_not_mulEquiv_freeInverseMonoid :
    ¬ Nonempty (SpecialInverseMonoid nonReducedExRelSet ≃* FreeInverseMonoid Bool) ∧
      ¬ Nonempty (SpecialInverseMonoid nonReducedExRelSet ≃*
        SpecialInverseMonoid (∅ : Set (FreeMonoid (Bool × Bool)))) := by
  have hnot_fim : ¬ Nonempty
      (SpecialInverseMonoid nonReducedExRelSet ≃* FreeInverseMonoid Bool) := by
    rintro ⟨e⟩
    let x : SpecialInverseMonoid nonReducedExRelSet :=
      SpecialInverseMonoid.of nonReducedExRelSet false
    have hx_right : e x ∈ Monoid.rightUnitSubmonoid (FreeInverseMonoid Bool) := by
      rw [Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one]
      refine ⟨e (star x), ?_⟩
      rw [← map_mul]
      have hxx : x * star x = 1 := by
        simpa [x, nonReducedExPieceX, map_mul] using nonReducedEx_mk_pieces_eq_one.1
      rw [hxx, map_one]
    rw [rightUnitSubmonoid_freeInverseMonoid_eq_bot Bool, Submonoid.mem_bot] at hx_right
    have hx1 : x = 1 := e.injective (hx_right.trans (map_one e).symm)
    have hp1 : Semigroup.BicyclicMonoid.p = 1 := by
      have h := congrArg nonReducedExToBicyclicX hx1
      simpa [x, nonReducedExToBicyclicX] using h
    have hright := congrArg Semigroup.BicyclicMonoid.right hp1
    simp [Semigroup.BicyclicMonoid.p_right, Semigroup.BicyclicMonoid.one_right] at hright
  refine ⟨hnot_fim, ?_⟩
  rintro ⟨e₀⟩
  exact hnot_fim ⟨e₀.trans (emptySpecialEquivFreeInverseMonoid Bool)⟩

/-! ## 3. Free Substitutions and One-Relator Unit Groups
(Definition 3.6 & Corollary 3.7, L1075–1117) -/

private lemma lift_mk_substFreeGroup_eq {α : Type u} {β : Type v}
    (p : β → FreeGroup α) (R : Set (FreeGroup β)) :
    FreeGroup.lift (fun x : β ↦ PresentedGroup.mk (FreeGroup.lift p '' R) (p x)) =
      (PresentedGroup.mk (FreeGroup.lift p '' R)).comp (FreeGroup.lift p) := by
  ext x; simp

private lemma freeForSubstFreeGroupHom_rel_eq_one {α : Type u} {β : Type v}
    (p : β → FreeGroup α) (R : Set (FreeGroup β)) :
    ∀ r ∈ R,
      FreeGroup.lift (fun x : β ↦ PresentedGroup.mk (FreeGroup.lift p '' R) (p x)) r = 1 := by
  intro r hr
  rw [lift_mk_substFreeGroup_eq p R, MonoidHom.comp_apply]
  exact PresentedGroup.one_of_mem ⟨r, hr, rfl⟩

/-- Canonical group homomorphism `PresentedGroup R →* PresentedGroup (FreeGroup.lift p '' R)`
induced on generators by `x ↦ p x`. -/
def freeForSubstFreeGroupHom {α : Type u} {β : Type v}
    (p : β → FreeGroup α) (R : Set (FreeGroup β)) :
    PresentedGroup R →* PresentedGroup (FreeGroup.lift p '' R) :=
  PresentedGroup.toGroup (freeForSubstFreeGroupHom_rel_eq_one p R)

private lemma freeForSubstFreeGroupHom_def {α : Type u} {β : Type v}
    (p : β → FreeGroup α) (R : Set (FreeGroup β)) :
    freeForSubstFreeGroupHom p R =
      PresentedGroup.toGroup (freeForSubstFreeGroupHom_rel_eq_one p R) := rfl

@[simp] theorem freeForSubstFreeGroupHom_of {α : Type u} {β : Type v}
    (p : β → FreeGroup α) (R : Set (FreeGroup β)) (x : β) :
    freeForSubstFreeGroupHom p R (PresentedGroup.of x) =
      PresentedGroup.mk (FreeGroup.lift p '' R) (p x) := by
  rw [freeForSubstFreeGroupHom_def, PresentedGroup.toGroup.of]

@[simp] theorem freeForSubstFreeGroupHom_mk {α : Type u} {β : Type v}
    (p : β → FreeGroup α) (R : Set (FreeGroup β)) (g : FreeGroup β) :
    freeForSubstFreeGroupHom p R (PresentedGroup.mk R g) =
      PresentedGroup.mk (FreeGroup.lift p '' R) (FreeGroup.lift p g) := by
  rw [freeForSubstFreeGroupHom_def, PresentedGroup.toGroup_mk, lift_mk_substFreeGroup_eq,
    MonoidHom.comp_apply]

/-- A family `p : β → FreeGroup α` is free for substitution in `PresentedGroup R` if the induced
substitution homomorphism `freeForSubstFreeGroupHom p R` is injective. -/
def FreeForSubstitutionFreeGroup {α : Type u} {β : Type v}
    (p : β → FreeGroup α) (R : Set (FreeGroup β)) : Prop :=
  Function.Injective (freeForSubstFreeGroupHom p R)

/-- Definitional unfolding of `FreeForSubstitutionFreeGroup`. -/
theorem freeForSubstitutionFreeGroup_def {α : Type u} {β : Type v}
    (p : β → FreeGroup α) (R : Set (FreeGroup β)) :
    FreeForSubstitutionFreeGroup p R = Function.Injective (freeForSubstFreeGroupHom p R) := by rfl

@[simp] theorem freeForSubstitutionFreeGroup_iff {α : Type u} {β : Type v}
    {p : β → FreeGroup α} {R : Set (FreeGroup β)} :
    FreeForSubstitutionFreeGroup p R ↔ Function.Injective (freeForSubstFreeGroupHom p R) := by
  rw [freeForSubstitutionFreeGroup_def]

private lemma lift_mk_substWord_eq {α : Type u} {β : Type v}
    (w : β → FreeMonoid (α × Bool)) (R : Set (FreeMonoid (β × Bool))) :
    FreeGroup.lift (fun x : β ↦
      PresentedGroup.mk (FreeMonoid.toFreeGroup '' (signedSubst w '' R))
        (FreeMonoid.toFreeGroup (w x))) =
      (PresentedGroup.mk (FreeMonoid.toFreeGroup '' (signedSubst w '' R))).comp
        (FreeGroup.lift fun x : β ↦ FreeMonoid.toFreeGroup (w x)) := by
  ext x; simp

private lemma freeForSubstHom_rel_eq_one {α : Type u} {β : Type v}
    (w : β → FreeMonoid (α × Bool)) (R : Set (FreeMonoid (β × Bool))) :
    ∀ g ∈ FreeMonoid.toFreeGroup '' R,
      FreeGroup.lift (fun x : β ↦
        PresentedGroup.mk (FreeMonoid.toFreeGroup '' (signedSubst w '' R))
          (FreeMonoid.toFreeGroup (w x))) g = 1 := by
  rintro _ ⟨r, hr, rfl⟩
  rw [lift_mk_substWord_eq w R, MonoidHom.comp_apply, ← toFreeGroup_signedSubst]
  exact PresentedGroup.one_of_mem ⟨signedSubst w r, ⟨r, hr, rfl⟩, rfl⟩

/-- Canonical group homomorphism `PresentedGroup (toFreeGroup '' R) →*
PresentedGroup (toFreeGroup '' (signedSubst w '' R))` induced by signed-word substitution `w`. -/
def freeForSubstHom {α : Type u} {β : Type v}
    (w : β → FreeMonoid (α × Bool)) (R : Set (FreeMonoid (β × Bool))) :
    PresentedGroup (FreeMonoid.toFreeGroup '' R) →*
      PresentedGroup (FreeMonoid.toFreeGroup '' (signedSubst w '' R)) :=
  PresentedGroup.toGroup (freeForSubstHom_rel_eq_one w R)

private lemma freeForSubstHom_def {α : Type u} {β : Type v}
    (w : β → FreeMonoid (α × Bool)) (R : Set (FreeMonoid (β × Bool))) :
    freeForSubstHom w R = PresentedGroup.toGroup (freeForSubstHom_rel_eq_one w R) := rfl

@[simp] theorem freeForSubstHom_of {α : Type u} {β : Type v}
    (w : β → FreeMonoid (α × Bool)) (R : Set (FreeMonoid (β × Bool))) (x : β) :
    freeForSubstHom w R (PresentedGroup.of x) =
      PresentedGroup.mk (FreeMonoid.toFreeGroup '' (signedSubst w '' R))
        (FreeMonoid.toFreeGroup (w x)) := by
  rw [freeForSubstHom_def, PresentedGroup.toGroup.of]

@[simp] theorem freeForSubstHom_mk {α : Type u} {β : Type v}
    (w : β → FreeMonoid (α × Bool)) (R : Set (FreeMonoid (β × Bool))) (g : FreeGroup β) :
    freeForSubstHom w R (PresentedGroup.mk _ g) =
      PresentedGroup.mk (FreeMonoid.toFreeGroup '' (signedSubst w '' R))
        (FreeGroup.lift (fun x : β ↦ FreeMonoid.toFreeGroup (w x)) g) := by
  rw [freeForSubstHom_def, PresentedGroup.toGroup_mk, lift_mk_substWord_eq, MonoidHom.comp_apply]

/-- Subgroup of `PresentedGroup (toFreeGroup '' (signedSubst w '' R))` generated by the images of
the substituted words `{w x | x : β}`. -/
def freeForSubstSubgroup {α : Type u} {β : Type v}
    (w : β → FreeMonoid (α × Bool)) (R : Set (FreeMonoid (β × Bool))) :
    Subgroup (PresentedGroup (FreeMonoid.toFreeGroup '' (signedSubst w '' R))) :=
  Subgroup.closure
    (Set.range fun x : β ↦
      PresentedGroup.mk (FreeMonoid.toFreeGroup '' (signedSubst w '' R))
        (FreeMonoid.toFreeGroup (w x)))

/-- Definitional unfolding of `freeForSubstSubgroup`. -/
theorem freeForSubstSubgroup_def {α : Type u} {β : Type v}
    (w : β → FreeMonoid (α × Bool)) (R : Set (FreeMonoid (β × Bool))) :
    freeForSubstSubgroup w R =
      Subgroup.closure
        (Set.range fun x : β ↦
          PresentedGroup.mk (FreeMonoid.toFreeGroup '' (signedSubst w '' R))
            (FreeMonoid.toFreeGroup (w x))) := by rfl

/-- Surjective homomorphism onto `freeForSubstSubgroup w R` obtained by restricting the codomain of
`freeForSubstHom w R`. -/
def freeForSubstToSubgroupHom {α : Type u} {β : Type v}
    (w : β → FreeMonoid (α × Bool)) (R : Set (FreeMonoid (β × Bool))) :
    PresentedGroup (FreeMonoid.toFreeGroup '' R) →* freeForSubstSubgroup w R :=
  (freeForSubstHom w R).codRestrict (freeForSubstSubgroup w R) fun k ↦ by
    induction k using QuotientGroup.induction_on with
    | H g =>
      change freeForSubstHom w R (PresentedGroup.mk _ g) ∈ freeForSubstSubgroup w R
      rw [freeForSubstHom_mk, freeForSubstSubgroup_def]
      induction g using FreeGroup.induction_on with
      | one => simp
      | of x => refine Subgroup.subset_closure ⟨x, ?_⟩; simp
      | inv_of x ih => rw [map_inv, map_inv]; exact Subgroup.inv_mem _ ih
      | mul a b iha ihb => rw [map_mul, map_mul]; exact Subgroup.mul_mem _ iha ihb

/-- `freeForSubstToSubgroupHom w R` maps surjectively onto `freeForSubstSubgroup w R`. -/
theorem freeForSubstToSubgroupHom_surjective {α : Type u} {β : Type v}
    (w : β → FreeMonoid (α × Bool)) (R : Set (FreeMonoid (β × Bool))) :
    Function.Surjective (freeForSubstToSubgroupHom w R) := by
  rintro ⟨g, hg⟩
  have hmem : g ∈ Subgroup.map (freeForSubstSubgroup w R).subtype
      (freeForSubstToSubgroupHom w R).range := by
    rw [freeForSubstSubgroup_def] at hg
    have hle :
        Subgroup.closure
            (Set.range fun x : β ↦
              PresentedGroup.mk (FreeMonoid.toFreeGroup '' (signedSubst w '' R))
                (FreeMonoid.toFreeGroup (w x))) ≤
          Subgroup.map (freeForSubstSubgroup w R).subtype
            (freeForSubstToSubgroupHom w R).range := by
      rw [Subgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      refine ⟨freeForSubstToSubgroupHom w R (PresentedGroup.of x),
        ⟨PresentedGroup.of x, rfl⟩, ?_⟩
      exact freeForSubstHom_of w R x
    exact hle hg
  rcases hmem with ⟨v, ⟨k, rfl⟩, hv⟩
  exact ⟨k, Subtype.ext hv⟩

/-- A family of signed words `w : β → FreeMonoid (α × Bool)` is free for substitution in `R` if
`freeForSubstHom w R` is injective (equivalently, `freeForSubstToSubgroupHom w R` is bijective). -/
def FreeForSubstitution {α : Type u} {β : Type v}
    (w : β → FreeMonoid (α × Bool)) (R : Set (FreeMonoid (β × Bool))) : Prop :=
  Function.Injective (freeForSubstHom w R)

/-- Definitional unfolding of `FreeForSubstitution`. -/
theorem freeForSubstitution_def {α : Type u} {β : Type v}
    (w : β → FreeMonoid (α × Bool)) (R : Set (FreeMonoid (β × Bool))) :
    FreeForSubstitution w R = Function.Injective (freeForSubstHom w R) := by rfl

@[simp] theorem freeForSubstitution_iff {α : Type u} {β : Type v}
    {w : β → FreeMonoid (α × Bool)} {R : Set (FreeMonoid (β × Bool))} :
    FreeForSubstitution w R ↔ Function.Injective (freeForSubstHom w R) := by
  rw [freeForSubstitution_def]

/-- `FreeForSubstitution w R` holds if and only if `freeForSubstToSubgroupHom w R` is bijective
onto `freeForSubstSubgroup w R`. -/
theorem freeForSubstitution_iff_bijective_toSubgroup {α : Type u} {β : Type v}
    {w : β → FreeMonoid (α × Bool)} {R : Set (FreeMonoid (β × Bool))} :
    FreeForSubstitution w R ↔ Function.Bijective (freeForSubstToSubgroupHom w R) := by
  have hcomp : freeForSubstHom w R =
      (freeForSubstSubgroup w R).subtype.comp (freeForSubstToSubgroupHom w R) := by ext x; rfl
  have hinj : Function.Injective (freeForSubstHom w R) ↔
      Function.Injective (freeForSubstToSubgroupHom w R) := by
    rw [hcomp, MonoidHom.coe_comp, Subgroup.coe_subtype]
    exact Subtype.val_injective.of_comp_iff (freeForSubstToSubgroupHom w R)
  rw [freeForSubstitution_iff]
  exact ⟨fun h ↦ ⟨hinj.mp h, freeForSubstToSubgroupHom_surjective w R⟩,
    fun h ↦ hinj.mpr h.1⟩

/-- Equivalence between `FreeForSubstitution` on signed words and `FreeForSubstitutionFreeGroup` on
their `FreeGroup` evaluations. -/
theorem freeForSubstitution_iff_freeForSubstitutionFreeGroup {α : Type u} {β : Type v}
    (w : β → FreeMonoid (α × Bool)) (R : Set (FreeMonoid (β × Bool))) :
    FreeForSubstitution w R ↔
      FreeForSubstitutionFreeGroup (fun x ↦ FreeMonoid.toFreeGroup (w x))
        (FreeMonoid.toFreeGroup '' R) := by
  have hset : FreeMonoid.toFreeGroup '' (signedSubst w '' R) =
      FreeGroup.lift (fun x ↦ FreeMonoid.toFreeGroup (w x)) '' (FreeMonoid.toFreeGroup '' R) := by
    ext g; simp only [Set.mem_image, exists_exists_and_eq_and, toFreeGroup_signedSubst]
  let e := PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure hset)
  have hcomm : e.toMonoidHom.comp (freeForSubstHom w R) =
      freeForSubstFreeGroupHom (fun x ↦ FreeMonoid.toFreeGroup (w x))
        (FreeMonoid.toFreeGroup '' R) := by
    apply PresentedGroup.ext; intro x; simp [e, PresentedGroup.equivOfNormalClosureEq_mk]
  rw [freeForSubstitution_iff, freeForSubstitutionFreeGroup_iff, ← hcomm, MonoidHom.coe_comp]
  exact (e.injective.of_comp_iff (freeForSubstHom w R)).symm

/-- Converse equivalence between `FreeForSubstitutionFreeGroup` and `FreeForSubstitution` via
`freeGroupToWord`. -/
theorem freeForSubstitutionFreeGroup_iff_freeForSubstitution
    {α : Type u} [DecidableEq α] {β : Type v} [DecidableEq β]
    (p : β → FreeGroup α) (R : Set (FreeGroup β)) :
    FreeForSubstitutionFreeGroup p R ↔
      FreeForSubstitution (fun x ↦ freeGroupToWord (p x)) (freeGroupToWord '' R) := by
  rw [freeForSubstitution_iff_freeForSubstitutionFreeGroup]
  have hp : (fun x ↦ FreeMonoid.toFreeGroup (freeGroupToWord (p x))) = p :=
    funext fun x ↦ toFreeGroup_freeGroupToWord (p x)
  have hR : FreeMonoid.toFreeGroup '' (freeGroupToWord '' R) = R := by
    ext g; simp [toFreeGroup_freeGroupToWord]
  rw [hp, hR]

/-- A family `p : β → FreeGroup α` is free for substitution into every one-relator group
presentation `{r}` (`r : FreeGroup β`). -/
def FreeForOneRelator {α : Type u} {β : Type v} (p : β → FreeGroup α) : Prop :=
  ∀ r : FreeGroup β, FreeForSubstitutionFreeGroup p {r}

/-- Definitional unfolding of `FreeForOneRelator`. -/
theorem freeForOneRelator_def {α : Type u} {β : Type v} (p : β → FreeGroup α) :
    FreeForOneRelator p = ∀ r : FreeGroup β, FreeForSubstitutionFreeGroup p {r} := by rfl

@[simp] theorem freeForOneRelator_iff {α : Type u} {β : Type v} {p : β → FreeGroup α} :
    FreeForOneRelator p ↔ ∀ r : FreeGroup β, FreeForSubstitutionFreeGroup p {r} := by
  rw [freeForOneRelator_def]

/-- A family `p : β → FreeGroup α` is free for substitution into every group presentation
`R : Set (FreeGroup β)`. -/
def FreeForAllPresentations {α : Type u} {β : Type v} (p : β → FreeGroup α) : Prop :=
  ∀ R : Set (FreeGroup β), FreeForSubstitutionFreeGroup p R

/-- Definitional unfolding of `FreeForAllPresentations`. -/
theorem freeForAllPresentations_def {α : Type u} {β : Type v} (p : β → FreeGroup α) :
    FreeForAllPresentations p = ∀ R : Set (FreeGroup β), FreeForSubstitutionFreeGroup p R := by rfl

@[simp] theorem freeForAllPresentations_iff {α : Type u} {β : Type v} {p : β → FreeGroup α} :
    FreeForAllPresentations p ↔ ∀ R : Set (FreeGroup β), FreeForSubstitutionFreeGroup p R := by
  rw [freeForAllPresentations_def]

/-- Every family satisfying `FreeForAllPresentations` also satisfies `FreeForOneRelator`. -/
theorem FreeForAllPresentations.freeForOneRelator {α : Type u} {β : Type v}
    {p : β → FreeGroup α} (h : FreeForAllPresentations p) : FreeForOneRelator p := by
  rw [freeForOneRelator_iff]; rw [freeForAllPresentations_iff] at h; exact fun r ↦ h {r}

private lemma sandwichedToGroupHom_unit_injective_of_freeForOneRelator
    {α : Type u} {β : Type v} (r : FreeMonoid (α × Bool))
    (φ : FreeGroup β ≃* (minimalPieceFactorisation (fun _ : Unit ↦ r)).freeSubgroup)
    (hp : FreeForOneRelator fun y : β ↦ (φ (FreeGroup.of y)).1) :
    Function.Injective
      (sandwichedToGroupHom (minimalPieceFactorisation (fun _ : Unit ↦ r)) φ) := by
  let F := minimalPieceFactorisation (fun _ : Unit ↦ r)
  let p : β → FreeGroup α := fun y ↦ (φ (FreeGroup.of y)).1
  let r₀ : FreeGroup β := sandwichedRelator F φ ()
  have hdom : Set.range (sandwichedRelator F φ) = ({r₀} : Set (FreeGroup β)) :=
    Set.ext fun x ↦ ⟨fun ⟨⟨⟩, h⟩ ↦ h.symm, fun h ↦ ⟨(), h.symm⟩⟩
  have hlift_eq : FreeGroup.lift p = F.freeSubgroup.subtype.comp φ.toMonoidHom := by
    ext y; simp [p]
  have hcod : FreeMonoid.toFreeGroup '' F.relSet =
      FreeGroup.lift p '' ({r₀} : Set (FreeGroup β)) := by
    have hrelSet : F.relSet = {r} := Set.range_const
    rw [hrelSet, Set.image_singleton, Set.image_singleton, hlift_eq, MonoidHom.comp_apply,
      Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom]
    exact congrArg Set.singleton (apply_sandwichedRelator F φ ()).symm
  let eDom := PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure hdom)
  let eCod := PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure hcod)
  have hcomm : eCod.toMonoidHom.comp (sandwichedToGroupHom F φ) =
      (freeForSubstFreeGroupHom p {r₀}).comp eDom.toMonoidHom := by
    apply PresentedGroup.ext; intro y
    change eCod (sandwichedToGroupHom F φ (PresentedGroup.of y)) =
      freeForSubstFreeGroupHom p {r₀} (eDom (PresentedGroup.mk _ (FreeGroup.of y)))
    rw [sandwichedToGroupHom_of, PresentedGroup.equivOfNormalClosureEq_mk,
      PresentedGroup.equivOfNormalClosureEq_mk]
    exact (freeForSubstFreeGroupHom_of p {r₀} y).symm
  have hinj_subst : Function.Injective (freeForSubstFreeGroupHom p {r₀}) :=
    freeForSubstitutionFreeGroup_iff.mp ((freeForOneRelator_iff.mp hp) r₀)
  have hinj_rhs : Function.Injective ((freeForSubstFreeGroupHom p {r₀}).comp eDom.toMonoidHom) :=
    hinj_subst.comp eDom.injective
  rw [← hcomm, MonoidHom.coe_comp] at hinj_rhs
  exact hinj_rhs.of_comp

/-- If `r` is a single signed word whose minimal-piece subgroup `H ≤ FreeGroup α` admits a free
basis `φ` satisfying `FreeForOneRelator`, then `(SpecialInverseMonoid {r})ˣ` is canonically
isomorphic to `SandwichedGroup (minimalPieceFactorisation (fun _ : Unit ↦ r)) φ`. -/
noncomputable def units_mulEquiv_sandwiched_of_freeForOneRelator
    {α : Type u} {β : Type v} (r : FreeMonoid (α × Bool))
    (φ : FreeGroup β ≃* (minimalPieceFactorisation (fun _ : Unit ↦ r)).freeSubgroup)
    (hp : FreeForOneRelator fun y : β ↦ (φ (FreeGroup.of y)).1) :
    SandwichedGroup (minimalPieceFactorisation (fun _ : Unit ↦ r)) φ ≃*
      (SpecialInverseMonoid ({r} : Set (FreeMonoid (α × Bool))))ˣ := by
  let F := minimalPieceFactorisation (fun _ : Unit ↦ r)
  have hζ : Function.Injective (sandwichedToGroupSubgroupHom F φ) :=
    (sandwichedToGroupHom_injective_iff F φ).mp
      (sandwichedToGroupHom_unit_injective_of_freeForOneRelator r φ hp)
  have hcon : conGen (specialInverseRel (Set.range (fun _ : Unit ↦ r))) =
      conGen (specialInverseRel ({r} : Set _)) := by
    rw [Set.range_const]
  exact (sandwiched_mulEquiv_units_of_minimal (fun _ : Unit ↦ r) φ hζ).trans
    (Units.mapEquiv (SpecialInverseMonoid.equivOfConEq hcon))

/-- If the minimal-piece subgroup of `r` admits a free basis `φ` satisfying `FreeForOneRelator`,
then `(SpecialInverseMonoid {r})ˣ` is a one-relator group. -/
theorem isOneRelatorGroup_units_of_freeForOneRelator
    {α : Type u} {β : Type v} (r : FreeMonoid (α × Bool))
    (φ : FreeGroup β ≃* (minimalPieceFactorisation (fun _ : Unit ↦ r)).freeSubgroup)
    (hp : FreeForOneRelator fun y : β ↦ (φ (FreeGroup.of y)).1) :
    Group.IsOneRelatorGroup (SpecialInverseMonoid ({r} : Set (FreeMonoid (α × Bool))))ˣ := by
  let F := minimalPieceFactorisation (fun _ : Unit ↦ r)
  let r₀ : FreeGroup β := sandwichedRelator F φ ()
  have hdom : ({r₀} : Set (FreeGroup β)) = Set.range (sandwichedRelator F φ) :=
    Set.ext fun x ↦ ⟨fun h ↦ ⟨(), h.symm⟩, fun ⟨⟨⟩, h⟩ ↦ h.symm⟩
  let e₀ : PresentedGroup ({r₀} : Set (FreeGroup β)) ≃* SandwichedGroup F φ :=
    PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure hdom)
  have h1 : Group.IsOneRelatorGroup (PresentedGroup ({r₀} : Set (FreeGroup β))) :=
    Group.isOneRelatorGroup_presentedGroup_singleton r₀
  exact @Group.IsOneRelatorGroup.of_mulEquiv _ _ _ _ h1
    (e₀.trans (units_mulEquiv_sandwiched_of_freeForOneRelator r φ hp))

/-- Explicit substituted one-relator presentation for `(SpecialInverseMonoid {r})ˣ`: if
`r = signedSubst q rOuter` where each `q j` is expressed in the basis `φ` via `q' j`
(`FreeGroup.lift p (toFreeGroup (q' j)) = toFreeGroup (q j)`), then `(SpecialInverseMonoid {r})ˣ`
is isomorphic to `PresentedGroup {toFreeGroup (signedSubst q' rOuter)}`. -/
noncomputable def units_mulEquiv_presentedGroup_of_freeForOneRelator
    {α : Type u} {β : Type v} {κ : Type w} (r : FreeMonoid (α × Bool))
    (φ : FreeGroup β ≃* (minimalPieceFactorisation (fun _ : Unit ↦ r)).freeSubgroup)
    (hp : FreeForOneRelator fun y : β ↦ (φ (FreeGroup.of y)).1)
    (q : κ → FreeMonoid (α × Bool)) (q' : κ → FreeMonoid (β × Bool))
    (hq' : ∀ j : κ,
      FreeGroup.lift (fun y : β ↦ (φ (FreeGroup.of y)).1) (FreeMonoid.toFreeGroup (q' j)) =
        FreeMonoid.toFreeGroup (q j))
    (rOuter : FreeMonoid (κ × Bool)) (hr : signedSubst q rOuter = r) :
    PresentedGroup ({FreeMonoid.toFreeGroup (signedSubst q' rOuter)} : Set (FreeGroup β)) ≃*
      (SpecialInverseMonoid ({r} : Set (FreeMonoid (α × Bool))))ˣ := by
  let F := minimalPieceFactorisation (fun _ : Unit ↦ r)
  let p : β → FreeGroup α := fun y ↦ (φ (FreeGroup.of y)).1
  have hlift_p : FreeGroup.lift p = F.freeSubgroup.subtype.comp φ.toMonoidHom := by ext y; simp [p]
  have hinj_p : Function.Injective (FreeGroup.lift p) := by
    rw [hlift_p, MonoidHom.coe_comp, Subgroup.coe_subtype]
    exact Subtype.val_injective.comp φ.injective
  have hrel_eq : FreeMonoid.toFreeGroup (signedSubst q' rOuter) = sandwichedRelator F φ () := by
    apply hinj_p
    have hcomp : (FreeGroup.lift p).comp
        (FreeGroup.lift fun j : κ ↦ FreeMonoid.toFreeGroup (q' j)) =
        FreeGroup.lift fun j : κ ↦ FreeMonoid.toFreeGroup (q j) := by ext j; simpa using hq' j
    calc FreeGroup.lift p (FreeMonoid.toFreeGroup (signedSubst q' rOuter))
        = ((FreeGroup.lift p).comp
            (FreeGroup.lift fun j : κ ↦ FreeMonoid.toFreeGroup (q' j)))
            (FreeMonoid.toFreeGroup rOuter) := by rw [toFreeGroup_signedSubst, MonoidHom.comp_apply]
      _ = FreeGroup.lift (fun j : κ ↦ FreeMonoid.toFreeGroup (q j))
            (FreeMonoid.toFreeGroup rOuter) := by rw [hcomp]
      _ = FreeMonoid.toFreeGroup r := by rw [← toFreeGroup_signedSubst, hr]
      _ = (φ (sandwichedRelator F φ ())).1 := (apply_sandwichedRelator F φ ()).symm
      _ = FreeGroup.lift p (sandwichedRelator F φ ()) := by rw [hlift_p]; rfl
  have hset : ({FreeMonoid.toFreeGroup (signedSubst q' rOuter)} : Set (FreeGroup β)) =
      Set.range (sandwichedRelator F φ) := by
    rw [hrel_eq]; exact Set.ext fun x ↦ ⟨fun h ↦ ⟨(), h.symm⟩, fun ⟨⟨⟩, h⟩ ↦ h.symm⟩
  exact (PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure hset)).trans
    (units_mulEquiv_sandwiched_of_freeForOneRelator r φ hp)

end Papers.arxiv_2103_02995
end
