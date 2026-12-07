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

public import PaperLib.GroupTheory.Semigroup.FinitelyPresented
public import PaperLib.GroupTheory.Semigroup.GrayEUnitary
public import Mathlib.Data.Set.Card

import Mathlib.GroupTheory.CoprodI
import Papers.arxiv_2103_02995.Basic

/-!
# Section 6: General Construction of $E$-Unitary Special Inverse Monoids

Formalizes Section 6 (L2501–2794) of Gray and Ruškuc, *On groups of
units of special and one-relator inverse monoids* (`arXiv:2103.02995v2`):

- **Section 6.1 Setup & `(M1)`–`(M5)`** (L2526–2605): `ConstructionGroupK` (equation `(25)`),
  `ConstructionGroupG` (equation `(26)`), `constructionGroupGEquivCoprod` ($G_Q \simeq^* K_Q \ast
  F_t$), `ConstructionMonoidN` (equation `(27)`), `ConstructionMonoidM` (equation `(28)`),
  `constructionSubmonoidT` ($T_W$), `constructionTheta`, `constructionThetaCoprod`, `(M1)`–`(M5)`.
- **Lemma 6.1 & Lemma 6.2** (L2608–2627):
  `submonoidClosureCoprodEquiv` and `subgroupClosureSelfConjCoprodEquiv`.
- **Theorem 6.3** (parts `(i)`–`(vi)`, L2631–2794):
  relator count (`finite_grayConstructionRelSet`, `ncard_grayConstructionRelSet_eq_ncard_insert`),
  $E$-unitarity, $R(M_{Q,W})$, $V_{Q,W} \simeq^* K_Q \ast T_W$ and ideal complement,
  $U(M_{Q,W}) \simeq^* K_Q \ast H_{W'}$ (plus $W = W^{-1}$), and finite presentability.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2103_02995

open PaperLib
open PaperLib.FreeMonoid (toFreeGroup wordInv)
open FreeMonoid (idempotentChainWord)
open Monoid (Coprod rightUnitSubmonoid)
open Semigroup (BicyclicMonoid IsTwoSidedIdeal IsEUnitary)
open SpecialInverseMonoid (grayEmbedWord grayPrefixWordList grayPrefixFactor
  grayConstructionRelSet grayConstructionAltRelSet grayConstructionEquivAlt
  grayMaxGroupQuotientEquiv grayToBicyclicHom)

universe u v

/-! ## 1. Construction Setup & Observations `(M1)`–`(M5)` (Section 6.1, L2526–2605) -/

/-- Free-group evaluation intertwines `grayEmbedWord` with `FreeGroup.map some`. -/
theorem toFreeGroup_grayEmbedWord {α : Type u} (w : FreeMonoid (α × Bool)) :
    toFreeGroup (grayEmbedWord w) = FreeGroup.map some (toFreeGroup w) := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul p _ ih => rcases p with ⟨_, false | true⟩ <;> simp [ih]

private lemma presentedGroup_mk_eq_one_of_mem {β : Type*} (rels : Set (FreeGroup β))
    {r : FreeGroup β} (hr : r ∈ rels) : PresentedGroup.mk rels r = 1 :=
  (QuotientGroup.eq_one_iff r).mpr (Subgroup.subset_normalClosure hr)

section GroupAndBaseMonoid

variable {α : Type u} (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool)))

/-- The group $K_Q = \mathrm{Gp}\langle \alpha \mid r = 1 \; (r \in \{r_1\} \cup Q') \rangle$. -/
abbrev ConstructionGroupK : Type u := PresentedGroup (toFreeGroup '' insert r₁ Q')

theorem constructionGroupK_def :
    ConstructionGroupK r₁ Q' = PresentedGroup (toFreeGroup '' insert r₁ Q') := by rfl

/-- The group $G_Q = \mathrm{Gp}\langle \alpha, t \mid r = 1 \; (r \in \{r_1\} \cup Q') \rangle$
over `Option α` (`some a` for $a \in \alpha$, `none` for $t$). -/
abbrev ConstructionGroupG : Type u :=
  PresentedGroup (toFreeGroup '' (grayEmbedWord '' insert r₁ Q'))

theorem constructionGroupG_def :
    ConstructionGroupG r₁ Q' = PresentedGroup (toFreeGroup '' (grayEmbedWord '' insert r₁ Q')) :=
  by rfl

private def constructionGroupGToCoprodGen :
    Option α → Coprod (ConstructionGroupK r₁ Q') (FreeGroup Unit)
  | some a => Coprod.inl (PresentedGroup.of a)
  | none => Coprod.inr (FreeGroup.of ())

private lemma lift_constructionGroupGToCoprodGen_map_some (g : FreeGroup α) :
    FreeGroup.lift (constructionGroupGToCoprodGen r₁ Q') (FreeGroup.map some g) =
      Coprod.inl (PresentedGroup.mk (toFreeGroup '' insert r₁ Q') g) := by
  have hhom : (FreeGroup.lift (constructionGroupGToCoprodGen r₁ Q')).comp (FreeGroup.map some) =
      (Coprod.inl (M := ConstructionGroupK r₁ Q') (N := FreeGroup Unit)).comp
        (FreeGroup.lift (PresentedGroup.of (rels := toFreeGroup '' insert r₁ Q'))) := by ext a; rfl
  simpa only [MonoidHom.comp_apply, PresentedGroup.lift_of_eq_mk] using DFunLike.congr_fun hhom g

private lemma constructionGroupGToCoprod_rels :
    ∀ r ∈ toFreeGroup '' (grayEmbedWord '' insert r₁ Q'),
      FreeGroup.lift (constructionGroupGToCoprodGen r₁ Q') r = 1 := by
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  rw [toFreeGroup_grayEmbedWord, lift_constructionGroupGToCoprodGen_map_some,
    presentedGroup_mk_eq_one_of_mem (toFreeGroup '' insert r₁ Q') ⟨q, hq, rfl⟩, map_one]

private lemma constructionGroupKToG_rels :
    ∀ r ∈ toFreeGroup '' insert r₁ Q',
      FreeGroup.lift (fun a : α ↦ PresentedGroup.of
        (rels := toFreeGroup '' (grayEmbedWord '' insert r₁ Q')) (some a)) r = 1 := by
  rintro _ ⟨q, hq, rfl⟩
  let relsG := toFreeGroup '' (grayEmbedWord '' insert r₁ Q')
  have hhom : FreeGroup.lift (fun a : α ↦ PresentedGroup.of (rels := relsG) (some a)) =
      (PresentedGroup.mk relsG).comp (FreeGroup.map some) := by ext a; rfl
  rw [DFunLike.congr_fun hhom _, MonoidHom.comp_apply, ← toFreeGroup_grayEmbedWord]
  exact presentedGroup_mk_eq_one_of_mem relsG ⟨grayEmbedWord q, ⟨q, hq, rfl⟩, rfl⟩

/-- Canonical free-product isomorphism $G_Q \simeq^* K_Q \ast F_t$ identifying `of (some a)` with
`inl (of a)` and `of none` with `inr (FreeGroup.of ())`. -/
noncomputable def constructionGroupGEquivCoprod :
    ConstructionGroupG r₁ Q' ≃* Coprod (ConstructionGroupK r₁ Q') (FreeGroup Unit) :=
  MonoidHom.toMulEquiv (PresentedGroup.toGroup (constructionGroupGToCoprod_rels r₁ Q'))
    (Coprod.lift (PresentedGroup.toGroup (constructionGroupKToG_rels r₁ Q'))
      (FreeGroup.lift fun _ : Unit ↦ PresentedGroup.of none))
    (by ext x; cases x <;> simp [constructionGroupGToCoprodGen])
    (Coprod.hom_ext (by ext a; simp [constructionGroupGToCoprodGen])
      (by ext ⟨⟩; simp [constructionGroupGToCoprodGen]))

@[simp] theorem constructionGroupGEquivCoprod_of_some (a : α) :
    constructionGroupGEquivCoprod r₁ Q' (PresentedGroup.of (some a)) =
      Coprod.inl (PresentedGroup.of a) := by
  change PresentedGroup.toGroup (constructionGroupGToCoprod_rels r₁ Q')
    (PresentedGroup.of (some a)) = _; rw [PresentedGroup.toGroup.of]; rfl

@[simp] theorem constructionGroupGEquivCoprod_of_none :
    constructionGroupGEquivCoprod r₁ Q' (PresentedGroup.of none) =
      Coprod.inr (FreeGroup.of ()) := by
  change PresentedGroup.toGroup (constructionGroupGToCoprod_rels r₁ Q')
    (PresentedGroup.of none) = _; rw [PresentedGroup.toGroup.of]; rfl

@[simp] theorem constructionGroupGEquivCoprod_mk_map_some (g : FreeGroup α) :
    constructionGroupGEquivCoprod r₁ Q' (PresentedGroup.mk _ (FreeGroup.map some g)) =
      Coprod.inl (PresentedGroup.mk _ g) := by
  change PresentedGroup.toGroup (constructionGroupGToCoprod_rels r₁ Q')
    (PresentedGroup.mk _ (FreeGroup.map some g)) = _
  rw [PresentedGroup.toGroup_mk, lift_constructionGroupGToCoprodGen_map_some]

@[simp] theorem constructionGroupGEquivCoprod_mk_grayEmbedWord (w : FreeMonoid (α × Bool)) :
    constructionGroupGEquivCoprod r₁ Q' (PresentedGroup.mk _ (toFreeGroup (grayEmbedWord w))) =
      Coprod.inl (PresentedGroup.mk _ (toFreeGroup w)) := by
  rw [toFreeGroup_grayEmbedWord, constructionGroupGEquivCoprod_mk_map_some]

@[simp] theorem constructionGroupGEquivCoprod_symm_inl_of (a : α) :
    (constructionGroupGEquivCoprod r₁ Q').symm (Coprod.inl (PresentedGroup.of a)) =
      PresentedGroup.of (some a) := (constructionGroupGEquivCoprod r₁ Q').injective (by simp)

@[simp] theorem constructionGroupGEquivCoprod_symm_inl_mk (g : FreeGroup α) :
    (constructionGroupGEquivCoprod r₁ Q').symm (Coprod.inl (PresentedGroup.mk _ g)) =
      PresentedGroup.mk _ (FreeGroup.map some g) :=
  (constructionGroupGEquivCoprod r₁ Q').injective (by simp)

@[simp] theorem constructionGroupGEquivCoprod_symm_inr_of :
    (constructionGroupGEquivCoprod r₁ Q').symm (Coprod.inr (FreeGroup.of ())) =
      PresentedGroup.of none := (constructionGroupGEquivCoprod r₁ Q').injective (by simp)

/-- The special inverse monoid $N_Q = \mathrm{Inv}\langle \alpha \mid r = 1 \; (r \in \{r_1\} \cup
Q') \rangle$. -/
abbrev ConstructionMonoidN : Type u := SpecialInverseMonoid (insert r₁ Q')

theorem constructionMonoidN_def : ConstructionMonoidN r₁ Q' = SpecialInverseMonoid (insert r₁ Q') :=
  by rfl

/-- Maximal group image isomorphism for $N_Q$. -/
noncomputable def constructionMonoidN_maxGroupQuotientEquiv :
    InverseSemigroup.MaxGroupQuotient (ConstructionMonoidN r₁ Q') ≃* ConstructionGroupK r₁ Q' :=
  SpecialInverseMonoid.maxGroupQuotientMulEquiv (insert r₁ Q')

end GroupAndBaseMonoid

/-- The submonoid $T_W \le K_Q$ generated by the images in $K_Q$ of the words $w \in W$. -/
def constructionSubmonoidT {α : Type u} (W : List (FreeMonoid (α × Bool)))
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool))) :
    Submonoid (ConstructionGroupK r₁ Q') :=
  Submonoid.closure
    {g | ∃ w ∈ W, PresentedGroup.mk (toFreeGroup '' insert r₁ Q') (toFreeGroup w) = g}

theorem constructionSubmonoidT_def {α : Type u} (W : List (FreeMonoid (α × Bool)))
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool))) :
    constructionSubmonoidT W r₁ Q' = Submonoid.closure
      {g | ∃ w ∈ W, PresentedGroup.mk (toFreeGroup '' insert r₁ Q') (toFreeGroup w) = g} := by rfl

theorem mem_constructionSubmonoidT_of_mem {α : Type u} {W : List (FreeMonoid (α × Bool))}
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool)))
    {w : FreeMonoid (α × Bool)} (hw : w ∈ W) :
    PresentedGroup.mk (toFreeGroup '' insert r₁ Q') (toFreeGroup w) ∈
      constructionSubmonoidT W r₁ Q' := Submonoid.subset_closure ⟨w, hw, rfl⟩

section ConstructionM

variable {α : Type u} (A : List α) (W : List (FreeMonoid (α × Bool)))
  (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool)))

/-- The special inverse monoid $M_{Q,W} = \mathrm{Inv}\langle \alpha, t \mid f r_1 = 1,\; r = 1 \;
(r \in Q') \rangle$. -/
abbrev ConstructionMonoidM : Type u := SpecialInverseMonoid (grayConstructionRelSet A W r₁ Q')

theorem constructionMonoidM_def :
    ConstructionMonoidM A W r₁ Q' = SpecialInverseMonoid (grayConstructionRelSet A W r₁ Q') :=
  by rfl

private lemma toFreeGroup_image_grayConstructionRelSet :
    toFreeGroup '' grayConstructionRelSet A W r₁ Q' =
      toFreeGroup '' (grayEmbedWord '' insert r₁ Q') := by
  rw [SpecialInverseMonoid.grayConstructionRelSet_def, Set.image_insert_eq, Set.image_insert_eq,
    Set.image_insert_eq, map_mul, SpecialInverseMonoid.toFreeGroup_grayPrefixFactor, one_mul]

/-- Canonical surjective homomorphism $\theta : M_{Q,W} \to G_Q$ onto the maximal group image. -/
noncomputable def constructionTheta : ConstructionMonoidM A W r₁ Q' →* ConstructionGroupG r₁ Q' :=
  (PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure
    (toFreeGroup_image_grayConstructionRelSet A W r₁ Q'))).toMonoidHom.comp
    (SpecialInverseMonoid.toPresentedGroupHom (grayConstructionRelSet A W r₁ Q'))

@[simp] theorem constructionTheta_mk (w : FreeMonoid (Option α × Bool)) :
    constructionTheta A W r₁ Q' (SpecialInverseMonoid.mkWord _ w) =
      PresentedGroup.mk _ (toFreeGroup w) := by simp [constructionTheta]

@[simp] theorem constructionTheta_of (x : Option α) :
    constructionTheta A W r₁ Q' (SpecialInverseMonoid.of _ x) = PresentedGroup.of x := by
  rw [← SpecialInverseMonoid.mkWord_of_true, constructionTheta_mk, FreeMonoid.toFreeGroup_of_true]
  rfl

theorem constructionTheta_surjective : Function.Surjective (constructionTheta A W r₁ Q') :=
  (PresentedGroup.equivOfNormalClosureEq _).surjective.comp
    (SpecialInverseMonoid.toPresentedGroupHom_surjective _)

/-- Canonical surjective homomorphism $M_{Q,W} \to K_Q \ast F_t$. -/
noncomputable def constructionThetaCoprod :
    ConstructionMonoidM A W r₁ Q' →* Coprod (ConstructionGroupK r₁ Q') (FreeGroup Unit) :=
  (constructionGroupGEquivCoprod r₁ Q').toMonoidHom.comp (constructionTheta A W r₁ Q')

@[simp] theorem constructionThetaCoprod_of_some (a : α) :
    constructionThetaCoprod A W r₁ Q' (SpecialInverseMonoid.of _ (some a)) =
      Coprod.inl (PresentedGroup.of a) := by simp [constructionThetaCoprod]

@[simp] theorem constructionThetaCoprod_of_none :
    constructionThetaCoprod A W r₁ Q' (SpecialInverseMonoid.of _ none) =
      Coprod.inr (FreeGroup.of ()) := by simp [constructionThetaCoprod]

@[simp] theorem constructionThetaCoprod_star_of (x : Option α) :
    constructionThetaCoprod A W r₁ Q' (star (SpecialInverseMonoid.of _ x)) =
      (constructionThetaCoprod A W r₁ Q' (SpecialInverseMonoid.of _ x))⁻¹ := by
  have h : SpecialInverseMonoid.of (grayConstructionRelSet A W r₁ Q') x =
      SpecialInverseMonoid.mkWord _ (FreeMonoid.of (x, true)) := rfl
  rw [← SpecialInverseMonoid.mkWord_of_false, h]
  simp only [constructionThetaCoprod, MonoidHom.comp_apply, constructionTheta_mk,
    FreeMonoid.toFreeGroup_of_false, FreeMonoid.toFreeGroup_of_true, map_inv]

@[simp] theorem constructionThetaCoprod_mk_grayEmbedWord (w : FreeMonoid (α × Bool)) :
    constructionThetaCoprod A W r₁ Q' (SpecialInverseMonoid.mkWord _ (grayEmbedWord w)) =
      Coprod.inl (PresentedGroup.mk _ (toFreeGroup w)) := by simp [constructionThetaCoprod]

/-- Maximal group image isomorphism for $M_{Q,W}$ onto $G_Q$. -/
noncomputable def constructionMonoidM_maxGroupQuotientEquiv :
    InverseSemigroup.MaxGroupQuotient (ConstructionMonoidM A W r₁ Q') ≃* ConstructionGroupG r₁ Q' :=
  grayMaxGroupQuotientEquiv A W r₁ Q'

/-- Maximal group image isomorphism for $M_{Q,W}$ onto $K_Q \ast F_t$. -/
noncomputable def constructionMonoidM_maxGroupQuotientEquivCoprod :
    InverseSemigroup.MaxGroupQuotient (ConstructionMonoidM A W r₁ Q') ≃*
      Coprod (ConstructionGroupK r₁ Q') (FreeGroup Unit) :=
  (constructionMonoidM_maxGroupQuotientEquiv A W r₁ Q').trans (constructionGroupGEquivCoprod r₁ Q')

/-- Presentation congruence equivalence for $M_{Q,W}$. -/
private lemma constructionMonoidM_conEqAlt :
    conGen (specialInverseRel (grayConstructionRelSet A W r₁ Q')) =
      conGen (specialInverseRel (grayConstructionAltRelSet A W r₁ Q')) :=
  SpecialInverseMonoid.grayConstructionConEqAlt A W r₁ Q'

/-- Canonical isomorphism between `ConstructionMonoidM A W r₁ Q'` and its expanded presentation. -/
def constructionMonoidMEquivAlt :
    ConstructionMonoidM A W r₁ Q' ≃* SpecialInverseMonoid (grayConstructionAltRelSet A W r₁ Q') :=
  grayConstructionEquivAlt A W r₁ Q'

/-- Every listed alphabet generator $a \in A$ represents a two-sided unit in $M_{Q,W}$. -/
private lemma isUnit_of_some_constructionMonoidM {a : α} (ha : a ∈ A) :
    IsUnit (SpecialInverseMonoid.of (grayConstructionRelSet A W r₁ Q') (some a)) :=
  SpecialInverseMonoid.isUnit_of_grayConstruction A W r₁ Q' ha

/-- Every conjugate word $t w t^{-1}$ ($w \in W$) represents a right unit in $M_{Q,W}$. -/
theorem mem_rightUnitSubmonoid_t_conj_constructionMonoidM {w : FreeMonoid (α × Bool)} (hw : w ∈ W) :
    SpecialInverseMonoid.mkWord (grayConstructionRelSet A W r₁ Q')
        (FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false)) ∈
      rightUnitSubmonoid (ConstructionMonoidM A W r₁ Q') :=
  SpecialInverseMonoid.mem_rightUnitSubmonoid_t_conj_grayConstruction A W r₁ Q' hw

/-- Natural homomorphism from $M_{Q,W}$ onto `Semigroup.BicyclicMonoid`. -/
def constructionToBicyclicHom : ConstructionMonoidM A W r₁ Q' →* BicyclicMonoid :=
  grayToBicyclicHom A W r₁ Q'

theorem constructionToBicyclicHom_def :
    constructionToBicyclicHom A W r₁ Q' = grayToBicyclicHom A W r₁ Q' := by rfl

@[simp] theorem constructionToBicyclicHom_some (a : α) :
    constructionToBicyclicHom A W r₁ Q' (SpecialInverseMonoid.of _ (some a)) = 1 :=
  SpecialInverseMonoid.grayToBicyclicHom_some A W r₁ Q' a

@[simp] theorem constructionToBicyclicHom_none :
    constructionToBicyclicHom A W r₁ Q' (SpecialInverseMonoid.of _ none) = BicyclicMonoid.p :=
  SpecialInverseMonoid.grayToBicyclicHom_none A W r₁ Q'

@[simp] theorem constructionToBicyclicHom_star_of (x : Option α) :
    constructionToBicyclicHom A W r₁ Q' (star (SpecialInverseMonoid.of _ x)) =
      star (constructionToBicyclicHom A W r₁ Q' (SpecialInverseMonoid.of _ x)) := by
  simpa using InverseSemigroup.map_star (constructionToBicyclicHom A W r₁ Q').toMulHom
    (SpecialInverseMonoid.of _ x)

@[simp] theorem constructionToBicyclicHom_grayEmbedWord (q : FreeMonoid (α × Bool)) :
    constructionToBicyclicHom A W r₁ Q' (SpecialInverseMonoid.mkWord _ (grayEmbedWord q)) = 1 := by
  induction q using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul p _ ih => rcases p with ⟨_, false | true⟩ <;> simp [ih]

/-- Surjectivity of `constructionToBicyclicHom` onto `Semigroup.BicyclicMonoid`. -/
theorem constructionToBicyclicHom_surjective :
    Function.Surjective (constructionToBicyclicHom A W r₁ Q') :=
  SpecialInverseMonoid.grayToBicyclicHom_surjective A W r₁ Q'

/-- The stable letter $t$ (`none`) is never invertible in $M_{Q,W}$. -/
private lemma not_isUnit_t_constructionMonoidM :
    ¬ IsUnit (SpecialInverseMonoid.of (grayConstructionRelSet A W r₁ Q') none) :=
  SpecialInverseMonoid.not_isUnit_t_grayConstruction A W r₁ Q'

end ConstructionM

/-- Whenever $W$ is nonempty, the stable letter $t$ represents a right unit in $M_{Q,W}$. -/
theorem mem_rightUnitSubmonoid_t_constructionMonoidM {α : Type u} (A : List α)
    {W : List (FreeMonoid (α × Bool))} (hW : W ≠ [])
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool))) :
    SpecialInverseMonoid.of (grayConstructionRelSet A W r₁ Q') none ∈
      rightUnitSubmonoid (ConstructionMonoidM A W r₁ Q') :=
  SpecialInverseMonoid.mem_rightUnitSubmonoid_t_grayConstruction A hW r₁ Q'

/-! ## 2. Submonoids and Conjugate Subgroups in Free Products
(Lemma 6.1 & Lemma 6.2, L2608–2627) -/

private noncomputable def mulEquivSubmonoidOfInj {M N : Type*} [Monoid M] [Monoid N]
    (f : M →* N) (hf : Function.Injective f) (S : Submonoid N)
    (hS : MonoidHom.mrange f = S) : M ≃* S :=
  MulEquiv.ofBijective (f.codRestrict S fun x ↦ hS ▸ ⟨x, rfl⟩)
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h),
      fun ⟨_, hy⟩ ↦ by rw [← hS] at hy; rcases hy with ⟨x, rfl⟩; exact ⟨x, rfl⟩⟩

private noncomputable def mulEquivSubgroupOfInj {G K : Type*} [Group G] [Group K]
    (f : G →* K) (hf : Function.Injective f) (S : Subgroup K) (hS : f.range = S) : G ≃* S :=
  MulEquiv.ofBijective (f.codRestrict S fun x ↦ hS ▸ ⟨x, rfl⟩)
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h),
      fun ⟨_, hy⟩ ↦ by rw [← hS] at hy; rcases hy with ⟨x, rfl⟩; exact ⟨x, rfl⟩⟩

private def submonoidUliftEquiv {G : Type u} [Monoid G] (M : Submonoid G) :
    M ≃* M.comap (MulEquiv.ulift (α := G)).toMonoidHom :=
  ⟨⟨fun x ↦ ⟨MulEquiv.ulift.symm x.1, x.2⟩, fun y ↦ ⟨MulEquiv.ulift y.1, y.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private lemma coprod_submonoid_map_injective {G : Type u} {H : Type v} [Monoid G] [Monoid H]
    (M : Submonoid G) (N : Submonoid H) : Function.Injective (Coprod.map M.subtype N.subtype) := by
  let eG : ULift.{v} G ≃* G := MulEquiv.ulift
  let eH : ULift.{u} H ≃* H := MulEquiv.ulift
  have hcomm : Coprod.map M.subtype N.subtype = (MulEquiv.coprodCongr eG eH).toMonoidHom.comp
      ((Coprod.map (M.comap eG.toMonoidHom).subtype (N.comap eH.toMonoidHom).subtype).comp
        (MulEquiv.coprodCongr (submonoidUliftEquiv.{u, v} M)
          (submonoidUliftEquiv.{v, u} N)).toMonoidHom) :=
    Coprod.hom_ext (by ext; rfl) (by ext; rfl)
  rw [hcomm]
  exact (MulEquiv.coprodCongr eG eH).injective.comp
    ((Coprod.map_injective_of_monoid Subtype.val_injective Subtype.val_injective).comp
      (MulEquiv.coprodCongr _ _).injective)

/-- For any groups `G` and `H` and submonoids `M ≤ G` and `N ≤ H`, the free product `M ∗ N` is
canonically isomorphic to the submonoid of `G ∗ H` generated by `inl '' M ∪ inr '' N`. -/
noncomputable def submonoidClosureCoprodEquiv {G : Type u} {H : Type v} [Group G] [Group H]
    (M : Submonoid G) (N : Submonoid H) :
    Coprod M N ≃* Submonoid.closure (Coprod.inl '' (M : Set G) ∪ Coprod.inr '' (N : Set H)) :=
  mulEquivSubmonoidOfInj (Coprod.map M.subtype N.subtype) (coprod_submonoid_map_injective M N) _ <|
    by
    have heq : Coprod.map M.subtype N.subtype =
        Coprod.lift ((Coprod.inl (M := G) (N := H)).comp M.subtype)
          ((Coprod.inr (M := G) (N := H)).comp N.subtype) := Coprod.hom_ext rfl rfl
    rw [heq, Coprod.mrange_lift, Submonoid.closure_union, MonoidHom.mrange_comp,
      Submonoid.mrange_subtype, MonoidHom.mrange_comp, Submonoid.mrange_subtype,
      ← MonoidHom.map_mclosure, Submonoid.closure_eq, ← MonoidHom.map_mclosure,
      Submonoid.closure_eq]

@[simp] theorem submonoidClosureCoprodEquiv_apply {G : Type u} {H : Type v} [Group G] [Group H]
    (M : Submonoid G) (N : Submonoid H) (x : Coprod M N) :
    ((submonoidClosureCoprodEquiv M N x :
      Submonoid.closure (Coprod.inl '' (M : Set G) ∪ Coprod.inr '' (N : Set H))) :
      Coprod G H) = Coprod.map M.subtype N.subtype x := by rfl

section SelfConjCoprod

open Monoid.CoprodI (Word)

private abbrev selfConjLeftFamily (H : Type u) : Bool → Type u := Bool.rec H H
private abbrev selfConjRightFamily (H : Type u) : Bool → Type u :=
  Bool.rec H (ULift.{u} (FreeGroup Unit))

@[instance_reducible]
private def instGroupSelfConjLeftFamily {H : Type u} [Group H] (b : Bool) :
    Group (selfConjLeftFamily H b) :=
  Bool.rec (motive := fun b ↦ Group (selfConjLeftFamily H b)) ‹Group H› ‹Group H› b

@[instance_reducible]
private def instGroupSelfConjRightFamily {H : Type u} [Group H] (b : Bool) :
    Group (selfConjRightFamily H b) :=
  Bool.rec (motive := fun b ↦ Group (selfConjRightFamily H b)) ‹Group H› inferInstance b

attribute [local instance] instGroupSelfConjLeftFamily instGroupSelfConjRightFamily

/-- Conjugation homomorphism $H \to H \ast F_t$ sending $h \mapsto t h t^{-1}$. -/
def coprodConjTHom (H : Type u) [Group H] : H →* Coprod H (FreeGroup Unit) where
  toFun h := Coprod.inr (FreeGroup.of ()) * Coprod.inl h * (Coprod.inr (FreeGroup.of ()))⁻¹
  map_one' := by simp
  map_mul' _ _ := by simp only [map_mul, mul_assoc, inv_mul_cancel_left]

@[simp] theorem coprodConjTHom_apply {H : Type u} [Group H] (h : H) :
    coprodConjTHom H h =
      Coprod.inr (FreeGroup.of ()) * Coprod.inl h * (Coprod.inr (FreeGroup.of ()))⁻¹ := by rfl

/-- Canonical homomorphism $H \ast H \to H \ast F_t$ sending the left factor to $H$ and the right
factor to $t H t^{-1}$. -/
def selfConjCoprodHom (H : Type u) [Group H] : Coprod H H →* Coprod H (FreeGroup Unit) :=
  Coprod.lift Coprod.inl (coprodConjTHom H)

@[simp] theorem selfConjCoprodHom_inl {H : Type u} [Group H] (h : H) :
    selfConjCoprodHom H (Coprod.inl h) = Coprod.inl h := Coprod.lift_apply_inl _ _ h

@[simp] theorem selfConjCoprodHom_inr {H : Type u} [Group H] (h : H) :
    selfConjCoprodHom H (Coprod.inr h) = coprodConjTHom H h := Coprod.lift_apply_inr _ _ h

/-- Injectivity of `selfConjCoprodHom H : H ∗ H →* H ∗ F_t` by reduced-word normal forms. -/
theorem selfConjCoprodHom_injective (H : Type u) [Group H] :
    Function.Injective (selfConjCoprodHom H) := by
  classical
  let F₁ := selfConjLeftFamily H
  let F₂ := selfConjRightFamily H
  let t₀ : F₂ true := ULift.up (FreeGroup.of ())
  have ht_ne : t₀ ≠ 1 := fun h ↦ FreeGroup.of_ne_one () (congrArg ULift.down h)
  let conjI : F₁ true →* Monoid.CoprodI F₂ :=
    ⟨⟨fun h ↦ Monoid.CoprodI.of (M := F₂) (i := true) t₀ *
        Monoid.CoprodI.of (M := F₂) (i := false) h *
        (Monoid.CoprodI.of (M := F₂) (i := true) t₀)⁻¹, by simp⟩,
      fun _ _ ↦ by simp only [map_mul, mul_assoc, inv_mul_cancel_left]⟩
  let φ : Monoid.CoprodI F₁ →* Monoid.CoprodI F₂ :=
    Monoid.CoprodI.lift (Bool.rec (Monoid.CoprodI.of (M := F₂) (i := false)) conjI)
  have hword : ∀ w : Word F₁, ∃ u : Word F₂, u.prod = φ w.prod ∧ u.fstIdx = w.fstIdx := fun w ↦ by
    refine Word.consRecOn w ⟨Word.empty, by simp, rfl⟩ fun i m _ hmw hm1 ⟨u, hu_prod, hu_fst⟩ ↦ ?_
    cases i with
    | false =>
      exact ⟨Word.cons (M := F₂) (i := false) m u (hu_fst ▸ hmw) hm1,
        by rw [Word.prod_cons, Word.prod_cons, map_mul, hu_prod]; simp [φ],
        by rw [Word.fstIdx_cons, Word.fstIdx_cons]⟩
    | true =>
      let u₁ := Word.cons (M := F₂) (i := true) t₀⁻¹ u (hu_fst ▸ hmw) (inv_ne_one.mpr ht_ne)
      let u₂ := Word.cons (M := F₂) (i := false) m u₁ (by rw [Word.fstIdx_cons]; decide) hm1
      refine ⟨Word.cons (M := F₂) (i := true) t₀ u₂ (by rw [Word.fstIdx_cons]; decide) ht_ne, ?_,
        by rw [Word.fstIdx_cons, Word.fstIdx_cons]⟩
      rw [Word.prod_cons, Word.prod_cons, Word.prod_cons, Word.prod_cons, map_mul, hu_prod]
      simp [φ, conjI, map_inv, mul_assoc]
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro x hx; rw [MonoidHom.mem_ker] at hx
    let w : Word F₁ := Word.equiv x
    have hw_prod : w.prod = x := Word.equiv.left_inv x
    obtain ⟨u, hu_prod, hu_fst⟩ := hword w
    have hu_eq : u = Word.empty := Word.equiv.symm.injective <| by
      change u.prod = Word.empty.prod; rw [hu_prod, hw_prod, hx, Word.prod_empty]
    have hw_nil : w.toList = [] := by
      cases hL : w.toList with
      | nil => rfl
      | cons l _ =>
        have hsome : w.fstIdx = some l.1 := by simp [Word.fstIdx, hL]
        rw [← hu_fst, hu_eq] at hsome; cases hsome
    rw [← hw_prod, (Word.ext hw_nil : w = Word.empty), Word.prod_empty]; rfl
  let e₁ : Coprod H H →* Monoid.CoprodI F₁ :=
    Coprod.lift (Monoid.CoprodI.of (M := F₁) (i := false)) (Monoid.CoprodI.of (M := F₁) (i := true))
  have he₁_inj : Function.Injective e₁ := by
    let e₁_inv : Monoid.CoprodI F₁ →* Coprod H H :=
      Monoid.CoprodI.lift (Bool.rec Coprod.inl Coprod.inr)
    have hleft : e₁_inv.comp e₁ = MonoidHom.id _ :=
      Coprod.hom_ext (by ext; simp [e₁, e₁_inv]) (by ext; simp [e₁, e₁_inv])
    exact Function.LeftInverse.injective fun z ↦ DFunLike.congr_fun hleft z
  let e₂_inv : Monoid.CoprodI F₂ →* Coprod H (FreeGroup Unit) :=
    Monoid.CoprodI.lift (Bool.rec Coprod.inl (Coprod.inr.comp MulEquiv.ulift.toMonoidHom))
  have he₂_inj : Function.Injective e₂_inv := by
    let e₂ : Coprod H (FreeGroup Unit) →* Monoid.CoprodI F₂ :=
      Coprod.lift (Monoid.CoprodI.of (M := F₂) (i := false))
        ((Monoid.CoprodI.of (M := F₂) (i := true)).comp MulEquiv.ulift.symm.toMonoidHom)
    have hleft : e₂.comp e₂_inv = MonoidHom.id _ := Monoid.CoprodI.ext_hom _ _
      (Bool.rec (by ext; simp [e₂, e₂_inv]) (by ext; simp [e₂, e₂_inv]))
    exact Function.LeftInverse.injective fun z ↦ DFunLike.congr_fun hleft z
  have hcomm : selfConjCoprodHom H = e₂_inv.comp (φ.comp e₁) :=
    Coprod.hom_ext (by ext h; simp [selfConjCoprodHom, e₁, φ, e₂_inv])
      (by ext h; simp [selfConjCoprodHom, coprodConjTHom, e₁, φ, conjI, e₂_inv, t₀, mul_assoc]; rfl)
  rw [hcomm]; exact he₂_inj.comp (hφ_inj.comp he₁_inj)

/-- For any group `H`, letting $t = \mathrm{inr}(\mathrm{of}\;())$ in $H \ast F_t$, the subgroup
of $H \ast F_t$ generated by $H \cup t H t^{-1}$ is canonically isomorphic to $H \ast H$. -/
noncomputable def subgroupClosureSelfConjCoprodEquiv (H : Type u) [Group H] :
    Subgroup.closure (Coprod.inl '' (Set.univ : Set H) ∪
      (fun h : H ↦ Coprod.inr (FreeGroup.of ()) * Coprod.inl h *
        (Coprod.inr (FreeGroup.of ()))⁻¹) '' Set.univ) ≃* Coprod H H :=
  (mulEquivSubgroupOfInj (selfConjCoprodHom H) (selfConjCoprodHom_injective H) _ <| by
    refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
    · rintro _ ⟨x, rfl⟩
      induction x using Coprod.induction_on with
      | inl h => exact Subgroup.subset_closure (Or.inl ⟨h, trivial, rfl⟩)
      | inr h => exact Subgroup.subset_closure (Or.inr ⟨h, trivial, rfl⟩)
      | mul _ _ ihx ihy => rw [map_mul]; exact Subgroup.mul_mem _ ihx ihy
    · rintro _ (⟨h, -, rfl⟩ | ⟨h, -, rfl⟩)
      · exact ⟨Coprod.inl h, selfConjCoprodHom_inl h⟩
      · exact ⟨Coprod.inr h, selfConjCoprodHom_inr h⟩).symm

@[simp] theorem subgroupClosureSelfConjCoprodEquiv_symm_apply {H : Type u} [Group H]
    (x : Coprod H H) :
    (((subgroupClosureSelfConjCoprodEquiv H).symm x :
      Subgroup.closure (Coprod.inl '' (Set.univ : Set H) ∪
        (fun h : H ↦ Coprod.inr (FreeGroup.of ()) * Coprod.inl h *
          (Coprod.inr (FreeGroup.of ()))⁻¹) '' Set.univ)) :
      Coprod H (FreeGroup Unit)) = selfConjCoprodHom H x := by rfl

end SelfConjCoprod

/-! ## 3. Properties of the Construction (Theorem 6.3, L2631–2794) -/

/-! ### Part `(i)` (Theorem 6.3(i), L2634–2635, L2676–2677): Relator Count -/

/-- `SpecialInverseMonoid.grayEmbedWord` is injective on `FreeMonoid (α × Bool)`. -/
theorem grayEmbedWord_injective {α : Type u} :
    Function.Injective (grayEmbedWord (α := α)) := fun u v huv ↦ by
  let f : α × Bool → Option α × Bool := Prod.map some id
  have hinj : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (Option.some_injective _ (congrArg Prod.fst h)) (congrArg Prod.snd h : _ = _)
  exact FreeMonoid.ext <| List.map_injective_iff.mpr hinj <| by
    simpa only [f, SpecialInverseMonoid.grayEmbedWord_def, FreeMonoid.toList_map] using
      congrArg FreeMonoid.toList huv

/-- Splitting an indexed relator family `r : ι → FreeMonoid (α × Bool)` at `i₀` recovers
`Set.range r`. -/
theorem insert_image_ne_eq_range {α : Type u} {ι : Type v}
    (r : ι → FreeMonoid (α × Bool)) (i₀ : ι) :
    insert (r i₀) (r '' {i : ι | i ≠ i₀}) = Set.range r := by
  ext w; simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred, Set.mem_range]
  refine ⟨by rintro (rfl | ⟨i, _, rfl⟩); exacts [⟨i₀, rfl⟩, ⟨i, rfl⟩], fun ⟨i, hi_eq⟩ ↦ ?_⟩
  subst hi_eq; by_cases hi : i = i₀ <;> [exact hi ▸ Or.inl rfl; exact Or.inr ⟨i, hi, rfl⟩]

/-- Indexed relator-count correspondence: for any family `r : ι → FreeMonoid (α × Bool)` with
distinguished index `i₀ : ι`, the defining relator set of $M_{Q,W}$ is indexed by `ι`. -/
theorem grayConstructionRelSet_eq_range {α : Type u} {ι : Type v} [DecidableEq ι] (A : List α)
    (W : List (FreeMonoid (α × Bool))) (r : ι → FreeMonoid (α × Bool)) (i₀ : ι) :
    grayConstructionRelSet A W (r i₀) (r '' {i : ι | i ≠ i₀}) =
      Set.range (fun i : ι ↦
        if i = i₀ then grayPrefixFactor A W * grayEmbedWord (r i₀) else grayEmbedWord (r i)) := by
  ext w; simp only [SpecialInverseMonoid.grayConstructionRelSet_def, Set.mem_insert_iff,
    Set.mem_image, Set.mem_ofPred, Set.mem_range]
  refine ⟨by rintro (rfl | ⟨_, ⟨i, hi, rfl⟩, rfl⟩); exacts [⟨i₀, by simp⟩, ⟨i, by simp [hi]⟩], ?_⟩
  rintro ⟨i, rfl⟩; by_cases hi : i = i₀
  · subst hi; simp
  · simp only [hi, ↓reduceIte]; exact Or.inr ⟨r i, ⟨i, hi, rfl⟩, rfl⟩

/-- One-relator specialisation: when `Q' = ∅`, `grayConstructionRelSet A W r₁ ∅` is a singleton. -/
@[simp] theorem grayConstructionRelSet_empty {α : Type u} (A : List α)
    (W : List (FreeMonoid (α × Bool))) (r₁ : FreeMonoid (α × Bool)) :
    grayConstructionRelSet A W r₁ ∅ = {grayPrefixFactor A W * grayEmbedWord r₁} := by
  simp [SpecialInverseMonoid.grayConstructionRelSet_def]

/-- Finiteness preservation: if `Q'` is finite, then `grayConstructionRelSet A W r₁ Q'` is
finite. -/
theorem finite_grayConstructionRelSet {α : Type u} (A : List α)
    (W : List (FreeMonoid (α × Bool))) (r₁ : FreeMonoid (α × Bool))
    {Q' : Set (FreeMonoid (α × Bool))} (hQ' : Q'.Finite) :
    (grayConstructionRelSet A W r₁ Q').Finite := by
  rw [SpecialInverseMonoid.grayConstructionRelSet_def]; exact (hQ'.image _).insert _

private lemma notMem_toList_grayEmbedWord_none {α : Type u} (q : FreeMonoid (α × Bool)) (b : Bool) :
    (none, b) ∉ (grayEmbedWord q).toList := by
  rw [SpecialInverseMonoid.grayEmbedWord_def, FreeMonoid.toList_map]
  rintro h; rcases List.mem_map.mp h with ⟨⟨_, _⟩, -, hab⟩; cases congrArg Prod.fst hab

private lemma mem_toList_idempotentChainWord_of_mem {β : Type u}
    {L : List (FreeMonoid (β × Bool))} {u : FreeMonoid (β × Bool)} (hu : u ∈ L)
    {x : β × Bool} (hx : x ∈ u.toList) : x ∈ (idempotentChainWord L).toList := by
  induction L with
  | nil => cases hu
  | cons _ _ ih =>
    rw [FreeMonoid.idempotentChainWord_cons, FreeMonoid.toList_mul, FreeMonoid.toList_mul]
    exact (List.mem_cons.mp hu).elim
      (fun h ↦ h ▸ List.mem_append_left _ (List.mem_append_left _ hx))
      (fun huvs ↦ List.mem_append_right _ (ih huvs))

private lemma grayPrefixFactor_mul_notMem_image_grayEmbedWord {α : Type u} (A : List α)
    {W : List (FreeMonoid (α × Bool))} (hW : W ≠ [])
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool))) :
    grayPrefixFactor A W * grayEmbedWord r₁ ∉ grayEmbedWord '' Q' := by
  rcases List.exists_mem_of_ne_nil W hW with ⟨w, hw⟩; rintro ⟨q, -, hq⟩
  let u := FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false)
  have hu : u ∈ grayPrefixWordList A W :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨w, hw, rfl⟩))
  have hnone : (none, true) ∈ (grayPrefixFactor A W * grayEmbedWord r₁).toList := by
    rw [FreeMonoid.toList_mul]
    exact List.mem_append_left _ (mem_toList_idempotentChainWord_of_mem hu (by simp [u]))
  exact notMem_toList_grayEmbedWord_none q true (hq ▸ hnone)

/-- Exact cardinal formula for `grayConstructionRelSet` when `W ≠ []` and `Q'` is finite. -/
theorem ncard_grayConstructionRelSet_eq_succ {α : Type u} (A : List α)
    {W : List (FreeMonoid (α × Bool))} (hW : W ≠ [])
    (r₁ : FreeMonoid (α × Bool)) {Q' : Set (FreeMonoid (α × Bool))} (hQ' : Q'.Finite) :
    (grayConstructionRelSet A W r₁ Q').ncard = Q'.ncard + 1 := by
  rw [SpecialInverseMonoid.grayConstructionRelSet_def,
    Set.ncard_insert_of_notMem (grayPrefixFactor_mul_notMem_image_grayEmbedWord A hW r₁ Q')
      (hQ'.image _), Set.ncard_image_of_injective Q' grayEmbedWord_injective]

/-- When `W ≠ []`, `Q'` is finite, and `r₁ ∉ Q'`, the relator sets of $M_{Q,W}$ and $K_Q$ have
the exact same cardinal. -/
theorem ncard_grayConstructionRelSet_eq_ncard_insert {α : Type u} (A : List α)
    {W : List (FreeMonoid (α × Bool))} (hW : W ≠ []) {r₁ : FreeMonoid (α × Bool)}
    {Q' : Set (FreeMonoid (α × Bool))} (hQ' : Q'.Finite) (hr₁ : r₁ ∉ Q') :
    (grayConstructionRelSet A W r₁ Q').ncard = (insert r₁ Q').ncard := by
  rw [ncard_grayConstructionRelSet_eq_succ A hW r₁ hQ', Set.ncard_insert_of_notMem hr₁ hQ']

/-! ### Part `(ii)` (Theorem 6.3(ii), L2636–2637): $E$-Unitarity -/

/-- Whenever `α` is listed by `A`, `ConstructionMonoidM A W r₁ Q'` is $E$-unitary. -/
theorem isEUnitary_constructionMonoidM {α : Type u} (A : List α) (hA : ∀ a : α, a ∈ A)
    (W : List (FreeMonoid (α × Bool))) (r₁ : FreeMonoid (α × Bool))
    (Q' : Set (FreeMonoid (α × Bool))) : IsEUnitary (ConstructionMonoidM A W r₁ Q') :=
  SpecialInverseMonoid.isEUnitary_grayConstruction A hA W r₁ Q'

/-- Injectivity of `constructionThetaCoprod` on the right-unit submonoid of $M_{Q,W}$. -/
theorem constructionThetaCoprod_injOn_rightUnitSubmonoid {α : Type u}
    (A : List α) (hA : ∀ a : α, a ∈ A) (W : List (FreeMonoid (α × Bool)))
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool))) :
    Set.InjOn (constructionThetaCoprod A W r₁ Q')
      (rightUnitSubmonoid (ConstructionMonoidM A W r₁ Q') : Set _) := fun _ hx _ hy hxy ↦
  SpecialInverseMonoid.toPresentedGroup_injOn_rightUnitSubmonoid_grayConstruction A hA W r₁ Q'
    hx hy ((PresentedGroup.equivOfNormalClosureEq _).injective
      ((constructionGroupGEquivCoprod r₁ Q').injective hxy))

/-! ### Part `(iii)` (Theorem 6.3(iii), L2639–2641, L2683–2714): Right Units $R(M_{Q,W})$ -/

private lemma isUnit_star_of_isUnit_inv {M : Type*} [InverseMonoid M] {x : M} (hx : IsUnit x) :
    IsUnit (star x) := by
  rcases hx with ⟨u, rfl⟩
  have hstar : star (↑u⁻¹ : M) = (u : M) := InverseMonoid.star_eq_of_mul_eq_one u.mul_inv
  exact ⟨⟨star (u : M), (u : M), by have h := congrArg star u.inv_mul; rwa [star_mul, hstar,
    star_one] at h, by have h := congrArg star u.mul_inv; rwa [star_mul, hstar, star_one] at h⟩,
    rfl⟩

private lemma mem_rightUnit_of_isUnit {M : Type*} [Monoid M] {x : M} (hx : IsUnit x) :
    x ∈ rightUnitSubmonoid M := by
  rcases hx with ⟨u, rfl⟩
  exact Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr ⟨↑u⁻¹, u.mul_inv⟩

private lemma hom_mem_closure_of_some_inv {α : Type u} {G : Type v} [Group G]
    {r₁ : FreeMonoid (α × Bool)} {Q' : Set (FreeMonoid (α × Bool))}
    (π : ConstructionGroupK r₁ Q' →* G) (S : Set G)
    (hsome : ∀ a : α, π (PresentedGroup.of a) ∈ Submonoid.closure S)
    (hsome_inv : ∀ a : α, (π (PresentedGroup.of a))⁻¹ ∈ Submonoid.closure S)
    (k : ConstructionGroupK r₁ Q') : π k ∈ Submonoid.closure S := by
  let Hsub : Subgroup (ConstructionGroupK r₁ Q') :=
    { carrier := {x | π x ∈ Submonoid.closure S ∧ (π x)⁻¹ ∈ Submonoid.closure S}
      one_mem' := by simp
      mul_mem' := fun ha hb ↦ ⟨by rw [map_mul]; exact Submonoid.mul_mem _ ha.1 hb.1,
        by rw [map_mul, mul_inv_rev]; exact Submonoid.mul_mem _ hb.2 ha.2⟩
      inv_mem' := fun ha ↦ ⟨by rw [map_inv]; exact ha.2, by rw [map_inv, inv_inv]; exact ha.1⟩ }
  exact (PresentedGroup.generated_by _ Hsub (fun a ↦ ⟨hsome a, hsome_inv a⟩) k).1

private lemma selfConjCoprodHom_comp_submonoid_injective {K : Type u} [Group K] (S : Submonoid K) :
    Function.Injective ((selfConjCoprodHom K).comp (Coprod.map (MonoidHom.id K) S.subtype)) := by
  have hid_eq : Coprod.map (MonoidHom.id K) S.subtype =
      (Coprod.map (⊤ : Submonoid K).subtype S.subtype).comp
        (MulEquiv.coprodCongr Submonoid.topEquiv.symm (MulEquiv.refl S)).toMonoidHom :=
    Coprod.hom_ext (by ext; rfl) (by ext; rfl)
  rw [hid_eq]
  exact (selfConjCoprodHom_injective K).comp ((coprod_submonoid_map_injective ⊤ S).comp
    (MulEquiv.coprodCongr Submonoid.topEquiv.symm (MulEquiv.refl S)).injective)

private lemma mrange_selfConjCoprodHom_comp_submonoid {K : Type u} [Group K] (S : Submonoid K) :
    MonoidHom.mrange ((selfConjCoprodHom K).comp (Coprod.map (MonoidHom.id K) S.subtype)) =
      Submonoid.closure (Coprod.inl '' (Set.univ : Set K) ∪ coprodConjTHom K '' (S : Set K)) := by
  have hlift : (selfConjCoprodHom K).comp (Coprod.map (MonoidHom.id K) S.subtype) =
      Coprod.lift Coprod.inl ((coprodConjTHom K).comp S.subtype) :=
    Coprod.hom_ext (by ext; simp) (by ext; simp)
  have hm1 : MonoidHom.mrange (Coprod.inl (M := K) (N := FreeGroup Unit)) =
      Submonoid.closure (Coprod.inl '' (Set.univ : Set K)) :=
    le_antisymm (fun _ ⟨k, hk⟩ ↦ hk ▸ Submonoid.subset_closure ⟨k, trivial, rfl⟩)
      (Submonoid.closure_le.mpr fun _ ⟨k, _, hk⟩ ↦ ⟨k, hk⟩)
  have hm2 : MonoidHom.mrange ((coprodConjTHom K).comp S.subtype) =
      Submonoid.closure (coprodConjTHom K '' (S : Set K)) := by
    rw [MonoidHom.mrange_comp, Submonoid.mrange_subtype, ← MonoidHom.map_mclosure,
      Submonoid.closure_eq]
  rw [hlift, Coprod.mrange_lift, Submonoid.closure_union, hm1, hm2]

section GenDefs

variable {α : Type u} (A : List α) (W : List (FreeMonoid (α × Bool)))
  (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool)))

private def constructionWordGenSet (S : Set (FreeMonoid (α × Bool))) :
    Set (ConstructionMonoidM A W r₁ Q') :=
  (fun a : α ↦ SpecialInverseMonoid.of _ (some a)) '' {a | a ∈ A} ∪
    (fun a : α ↦ star (SpecialInverseMonoid.of _ (some a))) '' {a | a ∈ A} ∪
    (fun w ↦ SpecialInverseMonoid.mkWord _
      (FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false))) '' S

/-- Generating subset $A \cup A^{-1} \cup t W t^{-1}$ inside `ConstructionMonoidM A W r₁ Q'`. -/
def constructionBaseWordGenSet : Set (ConstructionMonoidM A W r₁ Q') :=
  constructionWordGenSet A W r₁ Q' {w | w ∈ W}

theorem constructionBaseWordGenSet_def : constructionBaseWordGenSet A W r₁ Q' =
    (fun a : α ↦ SpecialInverseMonoid.of _ (some a)) '' {a | a ∈ A} ∪
      (fun a : α ↦ star (SpecialInverseMonoid.of _ (some a))) '' {a | a ∈ A} ∪
      (fun w ↦ SpecialInverseMonoid.mkWord _
        (FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false))) ''
        {w | w ∈ W} := by rfl

private lemma constructionBaseWordGenSet_subset_rightUnits :
    constructionBaseWordGenSet A W r₁ Q' ⊆
      (rightUnitSubmonoid (ConstructionMonoidM A W r₁ Q') : Set _) := by
  rintro _ ((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨w, hw, rfl⟩)
  · exact mem_rightUnit_of_isUnit (isUnit_of_some_constructionMonoidM A W r₁ Q' ha)
  · exact mem_rightUnit_of_isUnit
      (isUnit_star_of_isUnit_inv (isUnit_of_some_constructionMonoidM A W r₁ Q' ha))
  · exact mem_rightUnitSubmonoid_t_conj_constructionMonoidM A W r₁ Q' hw

private lemma rightUnitSubmonoid_le_closure_of_alt_prefixes
    {S : Set (ConstructionMonoidM A W r₁ Q')}
    (h : ∀ r ∈ grayConstructionAltRelSet A W r₁ Q', ∀ p : FreeMonoid (Option α × Bool),
      p.toList <+: r.toList → SpecialInverseMonoid.mkWord _ p ∈ Submonoid.closure S) :
    rightUnitSubmonoid (ConstructionMonoidM A W r₁ Q') ≤ Submonoid.closure S := by
  intro x hx
  let Q₂ := grayConstructionAltRelSet A W r₁ Q'
  let e := grayConstructionEquivAlt A W r₁ Q'
  have hex : e x ∈ rightUnitSubmonoid (SpecialInverseMonoid Q₂) := by
    rcases Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mp hx with ⟨y, hy⟩
    exact Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr
      ⟨e y, by rw [← map_mul, hy, map_one]⟩
  rw [SpecialInverseMonoid.rightUnitSubmonoid_eq_closure_prefixImages Q₂] at hex
  rw [← e.symm_apply_apply x]
  refine Submonoid.closure_induction (motive := fun z _ ↦ e.symm z ∈ Submonoid.closure S) ?_
    (by simp) (fun a b _ _ ha hb ↦ by rw [map_mul]; exact Submonoid.mul_mem _ ha hb) hex
  intro z hz; rw [SpecialInverseMonoid.mem_prefixImages_iff] at hz
  rcases hz with ⟨r, hr, p, hpr, rfl⟩
  rw [SpecialInverseMonoid.grayConstructionEquivAlt_symm_mk]; exact h r hr p hpr

private lemma mem_grayConstructionAltRelSet_cases {r : FreeMonoid (Option α × Bool)}
    (hr : r ∈ grayConstructionAltRelSet A W r₁ Q') :
    (∀ l ∈ r.toList, l.1.isSome) ∨ ∃ w ∈ W,
      r = (FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false)) *
        wordInv (FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false)) := by
  rcases hr with ⟨q, _, rfl⟩ | ⟨u, hu, rfl⟩
  · refine Or.inl fun l hl ↦ ?_
    rw [SpecialInverseMonoid.grayEmbedWord_def, FreeMonoid.toList_map] at hl
    rcases List.mem_map.mp hl with ⟨⟨_, _⟩, -, rfl⟩; rfl
  · rcases List.mem_append.mp hu with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨a, -, rfl⟩; refine Or.inl fun l hl ↦ ?_
        simp only [FreeMonoid.wordInv_of, FreeMonoid.signedInv_mk, Bool.not_true,
          FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append, List.mem_cons,
          List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> rfl
      · rcases List.mem_map.mp h2 with ⟨w, hw, rfl⟩; exact Or.inr ⟨w, hw, rfl⟩
    · rcases List.mem_map.mp h3 with ⟨a, -, rfl⟩; refine Or.inl fun l hl ↦ ?_
      simp only [FreeMonoid.wordInv_of, FreeMonoid.signedInv_mk, Bool.not_false,
        FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append, List.mem_cons,
        List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> rfl

private lemma constructionThetaCoprod_t_conj (w : FreeMonoid (α × Bool)) :
    constructionThetaCoprod A W r₁ Q' (SpecialInverseMonoid.mkWord _
      (FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false))) =
      coprodConjTHom (ConstructionGroupK r₁ Q') (PresentedGroup.mk _ (toFreeGroup w)) := by
  simp only [map_mul, SpecialInverseMonoid.mkWord_of_true, SpecialInverseMonoid.mkWord_of_false,
    constructionThetaCoprod_of_none, constructionThetaCoprod_mk_grayEmbedWord,
    constructionThetaCoprod_star_of, coprodConjTHom_apply]

end GenDefs

section RightUnitsClosure

variable {α : Type u} (A : List α) (hA : ∀ a : α, a ∈ A)
include hA

private lemma mk_mem_closure_base_of_forall_some (W : List (FreeMonoid (α × Bool)))
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool)))
    {p : FreeMonoid (Option α × Bool)} (hp : ∀ l ∈ p.toList, l.1.isSome) :
    SpecialInverseMonoid.mkWord (grayConstructionRelSet A W r₁ Q') p ∈
      Submonoid.closure (constructionBaseWordGenSet A W r₁ Q') := by
  induction p using FreeMonoid.inductionOn' with
  | one => exact Submonoid.one_mem _
  | of_mul l u ih =>
    rw [map_mul]; refine Submonoid.mul_mem _ ?_ (ih fun x hx ↦ hp x (by simp [hx]))
    rcases l with ⟨none | a, b⟩
    · exact absurd (hp (none, b) (by simp)) (by simp)
    · cases b <;>
        [rw [SpecialInverseMonoid.mkWord_of_false]; rw [SpecialInverseMonoid.mkWord_of_true]]
      · exact Submonoid.subset_closure (Or.inl (Or.inr ⟨a, hA a, rfl⟩))
      · exact Submonoid.subset_closure (Or.inl (Or.inl ⟨a, hA a, rfl⟩))

private lemma mk_mem_closure_insert_t_of_ne_none_false (W : List (FreeMonoid (α × Bool)))
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool)))
    {p : FreeMonoid (Option α × Bool)} (hp : ∀ l ∈ p.toList, l ≠ (none, false)) :
    SpecialInverseMonoid.mkWord (grayConstructionRelSet A W r₁ Q') p ∈
      Submonoid.closure (insert (SpecialInverseMonoid.of (grayConstructionRelSet A W r₁ Q') none)
        (constructionBaseWordGenSet A W r₁ Q')) := by
  induction p using FreeMonoid.inductionOn' with
  | one => exact Submonoid.one_mem _
  | of_mul l u ih =>
    rw [map_mul]; refine Submonoid.mul_mem _ ?_ (ih fun x hx ↦ hp x (by simp [hx]))
    rcases l with ⟨none | a, false | true⟩
    · exact absurd rfl (hp (none, false) (by simp))
    · rw [SpecialInverseMonoid.mkWord_of_true]; exact Submonoid.subset_closure (Set.mem_insert _ _)
    · rw [SpecialInverseMonoid.mkWord_of_false]
      exact Submonoid.subset_closure (Set.mem_insert_of_mem _ (Or.inl (Or.inr ⟨a, hA a, rfl⟩)))
    · rw [SpecialInverseMonoid.mkWord_of_true]
      exact Submonoid.subset_closure (Set.mem_insert_of_mem _ (Or.inl (Or.inl ⟨a, hA a, rfl⟩)))

private lemma prefix_t_conj_mem_closure (W : List (FreeMonoid (α × Bool)))
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool)))
    {w : FreeMonoid (α × Bool)} (hw : w ∈ W) {p : FreeMonoid (Option α × Bool)}
    (hp : p.toList <+:
      (FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false)).toList) :
    SpecialInverseMonoid.mkWord (grayConstructionRelSet A W r₁ Q') p ∈
      Submonoid.closure (insert (SpecialInverseMonoid.of (grayConstructionRelSet A W r₁ Q') none)
        (constructionBaseWordGenSet A W r₁ Q')) := by
  let u₀ := FreeMonoid.of (none, true) * grayEmbedWord w
  have hlist : (u₀ * FreeMonoid.of (none, false)).toList = u₀.toList ++ [(none, false)] := by
    simp [u₀]
  rw [hlist] at hp; rcases hp with ⟨s, hs⟩
  cases s using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at hs; rw [FreeMonoid.ext (hs.trans hlist.symm)]
    exact Submonoid.subset_closure (Set.mem_insert_of_mem _ (Or.inr ⟨w, hw, rfl⟩))
  | append_singleton s' last =>
    have hs' : (p.toList ++ s') ++ [last] = u₀.toList ++ [(none, false)] := by
      simpa [List.append_assoc] using hs
    have hpref_u₀ : p.toList <+: u₀.toList := ⟨s', List.append_inj_left' hs' rfl⟩
    refine mk_mem_closure_insert_t_of_ne_none_false A hA W r₁ Q' fun l hl ↦ ?_
    have hl_u₀ := hpref_u₀.subset hl
    simp only [u₀, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
      List.mem_cons] at hl_u₀
    exact hl_u₀.elim (fun h ↦ by subst h; rintro ⟨⟩)
      (fun hgw h ↦ notMem_toList_grayEmbedWord_none w false (h ▸ hgw))

/-- When `hA : ∀ a : α, a ∈ A` and `hW : W ≠ []`, the right-unit submonoid of
`ConstructionMonoidM A W r₁ Q'` is generated inside $M_{Q,W}$ by `{t} ∪ A ∪ A⁻¹ ∪ t W t⁻¹`. -/
theorem rightUnitSubmonoid_constructionMonoidM_eq_closure
    {W : List (FreeMonoid (α × Bool))} (hW : W ≠ [])
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool))) :
    rightUnitSubmonoid (ConstructionMonoidM A W r₁ Q') =
      Submonoid.closure (insert (SpecialInverseMonoid.of (grayConstructionRelSet A W r₁ Q') none)
        (constructionBaseWordGenSet A W r₁ Q')) := by
  let Q₁ := grayConstructionRelSet A W r₁ Q'
  refine le_antisymm (rightUnitSubmonoid_le_closure_of_alt_prefixes A W r₁ Q' fun r hr p hpr ↦ ?_)
    (Submonoid.closure_le.mpr fun z hz ↦ hz.elim
      (fun h ↦ h ▸ mem_rightUnitSubmonoid_t_constructionMonoidM A hW r₁ Q')
      (constructionBaseWordGenSet_subset_rightUnits A W r₁ Q' ·))
  rcases mem_grayConstructionAltRelSet_cases A W r₁ Q' hr with hsome | ⟨w, hw, rfl⟩
  · exact Submonoid.closure_mono (Set.subset_insert _ _)
      (mk_mem_closure_base_of_forall_some A hA W r₁ Q' fun l hl ↦ hsome l (hpr.subset hl))
  · let uw := FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false)
    rcases hpr with ⟨s, hs⟩; rw [FreeMonoid.toList_mul] at hs
    rcases List.append_eq_append_iff.mp hs with ⟨u', hu', _⟩ | ⟨p', hp', hp's⟩
    · exact prefix_t_conj_mem_closure A hA W r₁ Q' hw ⟨u', hu'.symm⟩
    · have hp_eq : p = uw * FreeMonoid.ofList p' :=
        FreeMonoid.ext (by rw [FreeMonoid.toList_mul, FreeMonoid.toList_ofList]; exact hp')
      let xw := wordInv (FreeMonoid.ofList s)
      let yw := wordInv (FreeMonoid.ofList p')
      have hxy : xw * yw = uw := by
        have hp's_eq : FreeMonoid.ofList p' * FreeMonoid.ofList s = wordInv uw :=
          FreeMonoid.ext (by rw [FreeMonoid.toList_mul, FreeMonoid.toList_ofList]; exact hp's.symm)
        dsimp only [xw, yw]; rw [← FreeMonoid.wordInv_mul, hp's_eq, FreeMonoid.wordInv_wordInv]
      have hright : SpecialInverseMonoid.mkWord Q₁ xw * SpecialInverseMonoid.mkWord Q₁ yw ∈
          rightUnitSubmonoid (ConstructionMonoidM A W r₁ Q') := by
        rw [← map_mul, hxy]; exact mem_rightUnitSubmonoid_t_conj_constructionMonoidM A W r₁ Q' hw
      have hcancel : SpecialInverseMonoid.mkWord Q₁ p = SpecialInverseMonoid.mkWord Q₁ xw := by
        have hyw : FreeMonoid.ofList p' = wordInv yw := by simp [yw]
        rw [hp_eq, ← hxy, hyw]
        simpa only [map_mul, SpecialInverseMonoid.mkWord_wordInv] using
          mul_mul_star_eq_of_mem_rightUnits hright
      rw [hcancel]
      exact prefix_t_conj_mem_closure A hA W r₁ Q' hw
        ⟨yw.toList, by rw [← FreeMonoid.toList_mul, hxy]⟩

/-- Companion for `W = []`: when `hA : ∀ a : α, a ∈ A`, the right-unit submonoid of
`ConstructionMonoidM A [] r₁ Q'` is generated by `A ∪ A⁻¹`. -/
theorem rightUnitSubmonoid_constructionMonoidM_nil_eq_closure
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool))) :
    rightUnitSubmonoid (ConstructionMonoidM A [] r₁ Q') =
      Submonoid.closure (constructionBaseWordGenSet A [] r₁ Q') :=
  le_antisymm
    (rightUnitSubmonoid_le_closure_of_alt_prefixes A [] r₁ Q' fun _ hr _ hpr ↦
      (mem_grayConstructionAltRelSet_cases A [] r₁ Q' hr).elim
        (fun hsome ↦ mk_mem_closure_base_of_forall_some A hA [] r₁ Q'
          fun l hl ↦ hsome l (hpr.subset hl)) fun ⟨_, hw, _⟩ ↦ by cases hw)
    (Submonoid.closure_le.mpr (constructionBaseWordGenSet_subset_rightUnits A [] r₁ Q'))

private lemma image_thetaCoprod_wordGenSet_closure (W : List (FreeMonoid (α × Bool)))
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool)))
    (S : Set (FreeMonoid (α × Bool))) :
    Submonoid.closure (constructionThetaCoprod A W r₁ Q' '' constructionWordGenSet A W r₁ Q' S) =
      Submonoid.closure (Coprod.inl '' (Set.univ : Set (ConstructionGroupK r₁ Q')) ∪
        coprodConjTHom (ConstructionGroupK r₁ Q') ''
          (Submonoid.closure
            ((fun w ↦ PresentedGroup.mk (toFreeGroup '' insert r₁ Q') (toFreeGroup w)) '' S) :
            Set (ConstructionGroupK r₁ Q'))) := by
  let θ := constructionThetaCoprod A W r₁ Q'
  let K := ConstructionGroupK r₁ Q'
  let mkK := fun w : FreeMonoid (α × Bool) ↦
    PresentedGroup.mk (toFreeGroup '' insert r₁ Q') (toFreeGroup w)
  refine le_antisymm (Submonoid.closure_le.mpr ?_) (Submonoid.closure_le.mpr ?_)
  · rintro _ ⟨z, ((⟨a, -, rfl⟩ | ⟨a, -, rfl⟩) | ⟨w, hw, rfl⟩), rfl⟩
    · exact Submonoid.subset_closure (Or.inl ⟨PresentedGroup.of a, trivial,
        (constructionThetaCoprod_of_some A W r₁ Q' a).symm⟩)
    · dsimp only [θ]; rw [constructionThetaCoprod_star_of, constructionThetaCoprod_of_some,
        ← map_inv]
      exact Submonoid.subset_closure (Or.inl ⟨(PresentedGroup.of a)⁻¹, trivial, rfl⟩)
    · dsimp only [θ]; rw [constructionThetaCoprod_t_conj]
      exact Submonoid.subset_closure (Or.inr ⟨_, Submonoid.subset_closure ⟨w, hw, rfl⟩, rfl⟩)
  · rintro _ (⟨k, -, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact hom_mem_closure_of_some_inv (Coprod.inl (M := K) (N := FreeGroup Unit))
        (θ '' constructionWordGenSet A W r₁ Q' S)
        (fun a ↦ Submonoid.subset_closure ⟨SpecialInverseMonoid.of _ (some a),
          Or.inl (Or.inl ⟨a, hA a, rfl⟩), constructionThetaCoprod_of_some A W r₁ Q' a⟩)
        (fun a ↦ Submonoid.subset_closure ⟨star (SpecialInverseMonoid.of _ (some a)),
          Or.inl (Or.inr ⟨a, hA a, rfl⟩), by
            dsimp only [θ]; rw [constructionThetaCoprod_star_of, constructionThetaCoprod_of_some]⟩)
        k
    · refine (Submonoid.closure_le.mpr ?_ : Submonoid.closure (mkK '' S) ≤
        (Submonoid.closure (θ '' constructionWordGenSet A W r₁ Q' S)).comap (coprodConjTHom K)) hx
      rintro _ ⟨w, hw, rfl⟩
      change coprodConjTHom K _ ∈ Submonoid.closure (θ '' constructionWordGenSet A W r₁ Q' S)
      rw [← constructionThetaCoprod_t_conj A W r₁ Q' w]
      exact Submonoid.subset_closure ⟨_, Or.inr ⟨w, hw, rfl⟩, rfl⟩

private lemma image_thetaCoprod_baseWordGenSet_closure (W : List (FreeMonoid (α × Bool)))
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool))) :
    Submonoid.closure
        (constructionThetaCoprod A W r₁ Q' '' constructionBaseWordGenSet A W r₁ Q') =
      Submonoid.closure (Coprod.inl '' (Set.univ : Set (ConstructionGroupK r₁ Q')) ∪
        coprodConjTHom (ConstructionGroupK r₁ Q') ''
          (constructionSubmonoidT W r₁ Q' : Set (ConstructionGroupK r₁ Q'))) :=
  image_thetaCoprod_wordGenSet_closure A hA W r₁ Q' {w | w ∈ W}

end RightUnitsClosure

/-- When `hA : ∀ a : α, a ∈ A` and `hW : W ≠ []`, the right-unit submonoid $R(M_{Q,W})$ is
canonically isomorphic to the submonoid of $K_Q \ast F_t$ generated by
$\{t\} \cup K_Q \cup t T_W t^{-1}$. -/
noncomputable def rightUnitSubmonoidConstructionEquiv {α : Type u}
    (A : List α) (hA : ∀ a : α, a ∈ A) {W : List (FreeMonoid (α × Bool))} (hW : W ≠ [])
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool))) :
    rightUnitSubmonoid (ConstructionMonoidM A W r₁ Q') ≃*
      Submonoid.closure ({Coprod.inr (FreeGroup.of ())} ∪
        Coprod.inl '' (Set.univ : Set (ConstructionGroupK r₁ Q')) ∪
        (fun x : ConstructionGroupK r₁ Q' ↦
          Coprod.inr (FreeGroup.of ()) * Coprod.inl x * (Coprod.inr (FreeGroup.of ()))⁻¹) ''
          (constructionSubmonoidT W r₁ Q' : Set (ConstructionGroupK r₁ Q'))) := by
  let R := rightUnitSubmonoid (ConstructionMonoidM A W r₁ Q')
  let θ := constructionThetaCoprod A W r₁ Q'
  have hinj := constructionThetaCoprod_injOn_rightUnitSubmonoid A hA W r₁ Q'
  refine mulEquivSubmonoidOfInj (θ.comp R.subtype)
    (fun x y hxy ↦ Subtype.ext (hinj x.2 y.2 hxy)) _ ?_
  dsimp only [R]
  rw [MonoidHom.mrange_comp, Submonoid.mrange_subtype,
    rightUnitSubmonoid_constructionMonoidM_eq_closure A hA hW r₁ Q', MonoidHom.map_mclosure,
    Set.image_insert_eq (f := θ), ← Set.singleton_union (a := θ (SpecialInverseMonoid.of _ none)),
    Submonoid.closure_union, image_thetaCoprod_baseWordGenSet_closure A hA W r₁ Q',
    ← Submonoid.closure_union]
  congr 1; ext z; simp [θ, coprodConjTHom_apply, or_assoc]

theorem rightUnitSubmonoidConstructionEquiv_apply {α : Type u}
    (A : List α) (hA : ∀ a : α, a ∈ A) {W : List (FreeMonoid (α × Bool))} (hW : W ≠ [])
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool)))
    (x : rightUnitSubmonoid (ConstructionMonoidM A W r₁ Q')) :
    ((rightUnitSubmonoidConstructionEquiv A hA hW r₁ Q' x : Submonoid.closure _) :
      Coprod (ConstructionGroupK r₁ Q') (FreeGroup Unit)) =
      constructionThetaCoprod A W r₁ Q' x.1 := by rfl

/-- Companion for `W = []`: when `hA : ∀ a : α, a ∈ A`, the right-unit submonoid
$R(M_{Q,\varnothing})$ is canonically isomorphic to $K_Q$. -/
noncomputable def rightUnitSubmonoidConstructionNilEquiv {α : Type u}
    (A : List α) (hA : ∀ a : α, a ∈ A)
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool))) :
    rightUnitSubmonoid (ConstructionMonoidM A [] r₁ Q') ≃* ConstructionGroupK r₁ Q' := by
  let R := rightUnitSubmonoid (ConstructionMonoidM A [] r₁ Q')
  let θ := constructionThetaCoprod A [] r₁ Q'
  have hT_bot : (constructionSubmonoidT [] r₁ Q' : Set (ConstructionGroupK r₁ Q')) = {1} := by
    have hbot : constructionSubmonoidT [] r₁ Q' = ⊥ := by simp [constructionSubmonoidT_def]
    rw [hbot]; rfl
  have hmap : R.map θ = MonoidHom.mrange Coprod.inl := by
    dsimp only [R]
    rw [rightUnitSubmonoid_constructionMonoidM_nil_eq_closure A hA r₁ Q', MonoidHom.map_mclosure,
      image_thetaCoprod_baseWordGenSet_closure A hA [] r₁ Q', hT_bot, Set.image_singleton, map_one]
    refine le_antisymm ?_
      fun _ ⟨k, hk⟩ ↦ hk ▸ Submonoid.subset_closure (Or.inl ⟨k, trivial, rfl⟩)
    rw [Submonoid.closure_le]; rintro _ (⟨k, -, rfl⟩ | rfl); exacts [⟨k, rfl⟩, ⟨1, map_one _⟩]
  have hinj_θ := constructionThetaCoprod_injOn_rightUnitSubmonoid A hA [] r₁ Q'
  refine MulEquiv.ofBijective (Coprod.fst.comp (θ.comp R.subtype)) ⟨fun x y hxy ↦ ?_, fun k ↦ ?_⟩
  · rcases (hmap ▸ ⟨x.1, x.2, rfl⟩ : θ x.1 ∈ MonoidHom.mrange Coprod.inl) with ⟨kx, hkx⟩
    rcases (hmap ▸ ⟨y.1, y.2, rfl⟩ : θ y.1 ∈ MonoidHom.mrange Coprod.inl) with ⟨ky, hky⟩
    have hkxy : kx = ky := by
      simpa only [MonoidHom.comp_apply, Submonoid.coe_subtype, ← hkx, ← hky,
        Coprod.fst_apply_inl] using hxy
    exact Subtype.ext (hinj_θ x.2 y.2 (by rw [← hkx, ← hky, hkxy]))
  · rcases (hmap.symm ▸ ⟨k, rfl⟩ : Coprod.inl k ∈ R.map θ) with ⟨m, hm, hm_eq⟩
    exact ⟨⟨m, hm⟩, by simpa only [MonoidHom.comp_apply, Submonoid.coe_subtype, hm_eq] using
      Coprod.fst_apply_inl k⟩

/-! ### Part `(iv)` (Theorem 6.3(iv), L2642–2653, L2718–2734): $V_{Q,W} \simeq^* K_Q \ast T_W$
and Ideal Complement -/

section SubmonoidV

variable {α : Type u} (A : List α) (W : List (FreeMonoid (α × Bool)))
  (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool)))

/-- Generating subset of $R(M_{Q,W})$ corresponding to $A \cup A^{-1} \cup t W t^{-1}$. -/
def constructionGeneratorsV : Set (rightUnitSubmonoid (ConstructionMonoidM A W r₁ Q')) :=
  {x | (x : ConstructionMonoidM A W r₁ Q') ∈ constructionBaseWordGenSet A W r₁ Q'}

/-- The submonoid $V_{Q,W} \le R(M_{Q,W})$ generated by $A \cup A^{-1} \cup t W t^{-1}$. -/
def constructionSubmonoidV : Submonoid (rightUnitSubmonoid (ConstructionMonoidM A W r₁ Q')) :=
  Submonoid.closure (constructionGeneratorsV A W r₁ Q')

theorem constructionSubmonoidV_def :
    constructionSubmonoidV A W r₁ Q' = Submonoid.closure (constructionGeneratorsV A W r₁ Q') :=
  by rfl

private lemma subtype_val_image_constructionGeneratorsV :
    Subtype.val '' constructionGeneratorsV A W r₁ Q' = constructionBaseWordGenSet A W r₁ Q' := by
  ext m; simp only [Set.mem_image, constructionGeneratorsV, Set.mem_ofPred]
  exact ⟨fun ⟨_, hx, hxm⟩ ↦ hxm ▸ hx, fun hm ↦
    ⟨⟨m, constructionBaseWordGenSet_subset_rightUnits A W r₁ Q' hm⟩, hm, rfl⟩⟩

private lemma bicyclic_eq_one_of_mem_constructionBaseWordGenSet {m : ConstructionMonoidM A W r₁ Q'}
    (hm : m ∈ constructionBaseWordGenSet A W r₁ Q') :
    constructionToBicyclicHom A W r₁ Q' m = 1 := by
  rcases hm with (⟨a, -, rfl⟩ | ⟨a, -, rfl⟩) | ⟨w, -, rfl⟩
  · simp
  · simp
  · simp only [map_mul, SpecialInverseMonoid.mkWord_of_true, SpecialInverseMonoid.mkWord_of_false,
      constructionToBicyclicHom_none, constructionToBicyclicHom_grayEmbedWord, mul_one,
      constructionToBicyclicHom_star_of, BicyclicMonoid.star_p, BicyclicMonoid.p_mul_q]

end SubmonoidV

/-- When `hA : ∀ a : α, a ∈ A`, the submonoid $V_{Q,W}$ is canonically isomorphic to the monoid
free product $K_Q \ast T_W$. -/
noncomputable def constructionSubmonoidVEquiv {α : Type u}
    (A : List α) (hA : ∀ a : α, a ∈ A) (W : List (FreeMonoid (α × Bool)))
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool))) :
    constructionSubmonoidV A W r₁ Q' ≃*
      Coprod (ConstructionGroupK r₁ Q') (constructionSubmonoidT W r₁ Q') := by
  let R := rightUnitSubmonoid (ConstructionMonoidM A W r₁ Q')
  let K := ConstructionGroupK r₁ Q'
  let TW := constructionSubmonoidT W r₁ Q'
  let θR : R →* Coprod K (FreeGroup Unit) := (constructionThetaCoprod A W r₁ Q').comp R.subtype
  have hθR_inj : Function.Injective θR := fun x y hxy ↦
    Subtype.ext (constructionThetaCoprod_injOn_rightUnitSubmonoid A hA W r₁ Q' x.2 y.2 hxy)
  refine (mulEquivSubmonoidOfInj (θR.comp (constructionSubmonoidV A W r₁ Q').subtype)
    (hθR_inj.comp Subtype.val_injective)
    (Submonoid.closure (Coprod.inl '' (Set.univ : Set K) ∪ coprodConjTHom K '' (TW : Set K)))
    ?_).trans (mulEquivSubmonoidOfInj _ (selfConjCoprodHom_comp_submonoid_injective TW) _
      (mrange_selfConjCoprodHom_comp_submonoid TW)).symm
  rw [MonoidHom.mrange_comp, Submonoid.mrange_subtype, constructionSubmonoidV_def,
    MonoidHom.map_mclosure, show (θR : R → _) = constructionThetaCoprod A W r₁ Q' ∘ Subtype.val
      from rfl, Set.image_comp, subtype_val_image_constructionGeneratorsV,
    image_thetaCoprod_baseWordGenSet_closure A hA W r₁ Q']

section IdealComplement

variable {α : Type u} (A : List α) (hA : ∀ a : α, a ∈ A) (W : List (FreeMonoid (α × Bool)))
  (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool)))
include hA

private lemma exists_bicyclic_pow_of_mem_rightUnits
    (x : rightUnitSubmonoid (ConstructionMonoidM A W r₁ Q')) :
    ∃ k : ℕ, constructionToBicyclicHom A W r₁ Q' x.1 = BicyclicMonoid.p ^ k ∧
      (k = 0 → x ∈ constructionSubmonoidV A W r₁ Q') := by
  by_cases hW : W = []
  · subst hW
    have hx_mem : x.1 ∈ Submonoid.closure (constructionBaseWordGenSet A [] r₁ Q') := by
      rw [← rightUnitSubmonoid_constructionMonoidM_nil_eq_closure A hA r₁ Q']; exact x.2
    have hV_top : x ∈ constructionSubmonoidV A [] r₁ Q' := by
      have hmap : (constructionSubmonoidV A [] r₁ Q').map
          (rightUnitSubmonoid (ConstructionMonoidM A [] r₁ Q')).subtype =
          Submonoid.closure (constructionBaseWordGenSet A [] r₁ Q') := by
        rw [constructionSubmonoidV_def, MonoidHom.map_mclosure]
        exact congrArg Submonoid.closure (subtype_val_image_constructionGeneratorsV A [] r₁ Q')
      rcases (hmap.symm ▸ hx_mem : x.1 ∈ _) with ⟨y, hy, hyx⟩; exact Subtype.ext hyx ▸ hy
    exact ⟨0, (pow_zero BicyclicMonoid.p).symm ▸ Submonoid.closure_induction
      (motive := fun m _ ↦ constructionToBicyclicHom A [] r₁ Q' m = 1)
      (fun _ hm ↦ bicyclic_eq_one_of_mem_constructionBaseWordGenSet A [] r₁ Q' hm) (map_one _)
      (fun a b _ _ ha hb ↦ by rw [map_mul, ha, hb, mul_one]) hx_mem, fun _ ↦ hV_top⟩
  · let R := rightUnitSubmonoid (ConstructionMonoidM A W r₁ Q')
    let tR : R := ⟨SpecialInverseMonoid.of _ none,
      mem_rightUnitSubmonoid_t_constructionMonoidM A hW r₁ Q'⟩
    let S : Set R := insert tR (constructionGeneratorsV A W r₁ Q')
    have hS_top : x ∈ Submonoid.closure S := by
      have hmap : (Submonoid.closure S).map R.subtype = R := by
        rw [MonoidHom.map_mclosure, Set.image_insert_eq,
          show (R.subtype : R → _) '' _ = _ from
            subtype_val_image_constructionGeneratorsV A W r₁ Q']
        exact (rightUnitSubmonoid_constructionMonoidM_eq_closure A hA hW r₁ Q').symm
      have hx_im : x.1 ∈ (Submonoid.closure S).map R.subtype := by rw [hmap]; exact x.2
      rcases hx_im with ⟨y, hy, hyx⟩; exact Subtype.ext hyx ▸ hy
    refine Submonoid.closure_induction (motive := fun z _ ↦
        ∃ k : ℕ, constructionToBicyclicHom A W r₁ Q' z.1 = BicyclicMonoid.p ^ k ∧
          (k = 0 → z ∈ constructionSubmonoidV A W r₁ Q'))
      ?_ ⟨0, by simp, fun _ ↦ Submonoid.one_mem _⟩ ?_ hS_top
    · rintro z (rfl | hz)
      · exact ⟨1, by simp [tR], fun _ ↦ by omega⟩
      · exact ⟨0, (pow_zero BicyclicMonoid.p).symm ▸
          bicyclic_eq_one_of_mem_constructionBaseWordGenSet A W r₁ Q' hz,
          fun _ ↦ Submonoid.subset_closure hz⟩
    · rintro a b - - ⟨k₁, hk₁, h0₁⟩ ⟨k₂, hk₂, h0₂⟩
      refine ⟨k₁ + k₂, ?_, fun _ ↦ Submonoid.mul_mem _ (h0₁ (by omega)) (h0₂ (by omega))⟩
      change constructionToBicyclicHom A W r₁ Q' (a.1 * b.1) = _; rw [map_mul, hk₁, hk₂, ← pow_add]

/-- Characterisation of $V_{Q,W}$ inside $R(M_{Q,W})$ as the preimage of `1` under
`constructionToBicyclicHom`. -/
theorem mem_constructionSubmonoidV_iff_bicyclic_eq_one
    (x : rightUnitSubmonoid (ConstructionMonoidM A W r₁ Q')) :
    x ∈ constructionSubmonoidV A W r₁ Q' ↔ constructionToBicyclicHom A W r₁ Q' x.1 = 1 := by
  refine ⟨fun hx ↦ Submonoid.closure_induction
    (motive := fun z _ ↦ constructionToBicyclicHom A W r₁ Q' z.1 = 1)
    (fun _ hz ↦ bicyclic_eq_one_of_mem_constructionBaseWordGenSet A W r₁ Q' hz) (map_one _)
    (fun a b _ _ ha hb ↦ by
      change constructionToBicyclicHom A W r₁ Q' (a.1 * b.1) = 1; rw [map_mul, ha, hb, mul_one]) hx,
    fun hx1 ↦ ?_⟩
  obtain ⟨k, hk, hk0⟩ := exists_bicyclic_pow_of_mem_rightUnits A hA W r₁ Q' x
  rw [hx1] at hk
  exact hk0 (by simpa [BicyclicMonoid.p_pow] using (congrArg BicyclicMonoid.right hk).symm)

/-- The complement $R(M_{Q,W}) \setminus V_{Q,W}$ is a two-sided ideal of $R(M_{Q,W})$. -/
theorem isTwoSidedIdeal_compl_constructionSubmonoidV :
    IsTwoSidedIdeal ((constructionSubmonoidV A W r₁ Q' :
      Set (rightUnitSubmonoid (ConstructionMonoidM A W r₁ Q')))ᶜ) := by
  rw [Semigroup.isTwoSidedIdeal_iff]
  have hmul : ∀ a b : rightUnitSubmonoid (ConstructionMonoidM A W r₁ Q'),
      a * b ∈ constructionSubmonoidV A W r₁ Q' →
        a ∈ constructionSubmonoidV A W r₁ Q' ∧ b ∈ constructionSubmonoidV A W r₁ Q' := fun a b hab ↦
    by
    obtain ⟨k₁, hk₁, h0₁⟩ := exists_bicyclic_pow_of_mem_rightUnits A hA W r₁ Q' a
    obtain ⟨k₂, hk₂, h0₂⟩ := exists_bicyclic_pow_of_mem_rightUnits A hA W r₁ Q' b
    have hab1 : constructionToBicyclicHom A W r₁ Q' (a.1 * b.1) = 1 :=
      (mem_constructionSubmonoidV_iff_bicyclic_eq_one A hA W r₁ Q' (a * b)).mp hab
    rw [map_mul, hk₁, hk₂, ← pow_add] at hab1
    have hsum : k₁ + k₂ = 0 := by
      simpa [BicyclicMonoid.p_pow] using congrArg BicyclicMonoid.right hab1
    exact ⟨h0₁ (by omega), h0₂ (by omega)⟩
  exact ⟨fun s x hx hsx ↦ hx (hmul s x hsx).2, fun x s hx hxs ↦ hx (hmul x s hxs).1⟩

end IdealComplement

/-! ### Part `(v)` (Theorem 6.3(v), L2656–2665, L2739–2782): Group of Units $U(M_{Q,W})$ -/

section UnitsDefs

variable {α : Type u} (A : List α) (W : List (FreeMonoid (α × Bool)))
  (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool)))

/-- The subset $W' = \{w \in W \mid t w t^{-1} \text{ is invertible in } M_{Q,W}\}$. -/
def constructionInvertibleWords : Set (FreeMonoid (α × Bool)) :=
  {w | w ∈ W ∧ IsUnit (SpecialInverseMonoid.mkWord (grayConstructionRelSet A W r₁ Q')
    (FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false)))}

theorem constructionInvertibleWords_def : constructionInvertibleWords A W r₁ Q' =
    {w | w ∈ W ∧ IsUnit (SpecialInverseMonoid.mkWord (grayConstructionRelSet A W r₁ Q')
      (FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false)))} := by rfl

@[simp] theorem mem_constructionInvertibleWords_iff {w : FreeMonoid (α × Bool)} :
    w ∈ constructionInvertibleWords A W r₁ Q' ↔ w ∈ W ∧ IsUnit
      (SpecialInverseMonoid.mkWord (grayConstructionRelSet A W r₁ Q')
        (FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false))) := by rfl

/-- The subgroup $H_{W'} \le K_Q$ generated by the images in $K_Q$ of
`constructionInvertibleWords`. -/
def constructionSubgroupH : Subgroup (ConstructionGroupK r₁ Q') :=
  Subgroup.closure ((fun w ↦ PresentedGroup.mk (toFreeGroup '' insert r₁ Q') (toFreeGroup w)) ''
    constructionInvertibleWords A W r₁ Q')

theorem constructionSubgroupH_def : constructionSubgroupH A W r₁ Q' =
    Subgroup.closure ((fun w ↦ PresentedGroup.mk (toFreeGroup '' insert r₁ Q') (toFreeGroup w)) ''
      constructionInvertibleWords A W r₁ Q') := by rfl

private abbrev constructionUnitWordGenSet : Set (ConstructionMonoidM A W r₁ Q') :=
  constructionWordGenSet A W r₁ Q' (constructionInvertibleWords A W r₁ Q')

/-- If both `w ∈ W` and `wordInv w ∈ W`, then $t w t^{-1}$ represents a two-sided unit in
`ConstructionMonoidM A W r₁ Q'`. -/
theorem isUnit_t_conj_of_wordInv_mem {w : FreeMonoid (α × Bool)}
    (hw : w ∈ W) (hwinv : wordInv w ∈ W) :
    IsUnit (SpecialInverseMonoid.mkWord (grayConstructionRelSet A W r₁ Q')
      (FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false))) := by
  let Q₁ := grayConstructionRelSet A W r₁ Q'
  let u := FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false)
  let v := FreeMonoid.of (none, true) * grayEmbedWord (wordInv w) * FreeMonoid.of (none, false)
  have huv : wordInv u = v := by simp [u, v, FreeMonoid.wordInv_mul, mul_assoc]
  have hu_right := Monoid.mem_rightUnitSubmonoid_iff_mul_star_eq_one.mp
    (mem_rightUnitSubmonoid_t_conj_constructionMonoidM A W r₁ Q' hw)
  have hv_right := Monoid.mem_rightUnitSubmonoid_iff_mul_star_eq_one.mp
    (mem_rightUnitSubmonoid_t_conj_constructionMonoidM A W r₁ Q' hwinv)
  have hv_eq : SpecialInverseMonoid.mkWord Q₁ v = star (SpecialInverseMonoid.mkWord Q₁ u) := by
    rw [← huv, SpecialInverseMonoid.mkWord_wordInv]
  exact ⟨⟨SpecialInverseMonoid.mkWord Q₁ u, star (SpecialInverseMonoid.mkWord Q₁ u), hu_right,
    by rwa [hv_eq, star_star] at hv_right⟩, rfl⟩

end UnitsDefs

private lemma units_val_mem_closure_unitWordGenSet {α : Type u}
    (A : List α) (hA : ∀ a : α, a ∈ A) (W : List (FreeMonoid (α × Bool)))
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool))) :
    IsUnit.submonoid (ConstructionMonoidM A W r₁ Q') =
      Submonoid.closure (constructionUnitWordGenSet A W r₁ Q') := by
  let M := ConstructionMonoidM A W r₁ Q'
  let R := rightUnitSubmonoid M
  let UR : Submonoid R := ⟨⟨{x : R | IsUnit (x : M)}, fun ha hb ↦ ha.mul hb⟩, isUnit_one⟩
  have hI : IsTwoSidedIdeal ((UR : Set R)ᶜ) := InverseMonoid.isTwoSidedIdeal_rightUnit_sdiff_units
  let GenR : Set R := {x : R | (x : M) = SpecialInverseMonoid.of _ none ∨
    (x : M) ∈ constructionBaseWordGenSet A W r₁ Q'}
  have hGenR_top : Submonoid.closure GenR = ⊤ := by
    rw [eq_top_iff]; intro x _; by_cases hW : W = []
    · subst hW
      have hx : x.1 ∈ Submonoid.closure (constructionBaseWordGenSet A [] r₁ Q') := by
        rw [← rightUnitSubmonoid_constructionMonoidM_nil_eq_closure A hA r₁ Q']; exact x.2
      rcases (Submonoid.closure_le.mpr (fun m hm ↦
        ⟨⟨m, constructionBaseWordGenSet_subset_rightUnits A [] r₁ Q' hm⟩,
          Submonoid.subset_closure (Or.inr hm), rfl⟩) : _ ≤ (Submonoid.closure GenR).map R.subtype)
          hx with ⟨y, hy, hyx⟩; exact Subtype.ext hyx ▸ hy
    · have hx : x.1 ∈ Submonoid.closure
          (insert (SpecialInverseMonoid.of _ none) (constructionBaseWordGenSet A W r₁ Q')) := by
        rw [← rightUnitSubmonoid_constructionMonoidM_eq_closure A hA hW r₁ Q']; exact x.2
      rcases (Submonoid.closure_le.mpr (fun m hm ↦ (Set.mem_insert_iff.mp hm).elim
        (fun h ↦ h ▸ ⟨⟨_, mem_rightUnitSubmonoid_t_constructionMonoidM A hW r₁ Q'⟩,
          Submonoid.subset_closure (Or.inl rfl), rfl⟩)
        fun hm' ↦ ⟨⟨m, constructionBaseWordGenSet_subset_rightUnits A W r₁ Q' hm'⟩,
          Submonoid.subset_closure (Or.inr hm'), rfl⟩) :
          _ ≤ (Submonoid.closure GenR).map R.subtype) hx with ⟨y, hy, hyx⟩
      exact Subtype.ext hyx ▸ hy
  have hUR_eq : UR = Submonoid.closure (GenR ∩ (UR : Set R)) := le_antisymm
    (fun x hx ↦ Submonoid.closure_induction
      (motive := fun z _ ↦ z ∈ UR → z ∈ Submonoid.closure (GenR ∩ (UR : Set R)))
      (fun _ hz hzU ↦ Submonoid.subset_closure ⟨hz, hzU⟩) (fun _ ↦ Submonoid.one_mem _)
      (fun a b _ _ iha ihb hab ↦ by
        obtain ⟨ha, hb⟩ := (Submonoid.mul_mem_iff_of_isTwoSidedIdeal_compl UR hI).mp hab
        exact Submonoid.mul_mem _ (iha ha) (ihb hb)) (hGenR_top.symm ▸ trivial) hx)
    (Submonoid.closure_le.mpr Set.inter_subset_right)
  have himg_inter : (R.subtype : R → M) '' (GenR ∩ (UR : Set R)) =
      constructionUnitWordGenSet A W r₁ Q' := by
    ext m; constructor
    · rintro ⟨x, ⟨hx1 | hx2, hxU⟩, rfl⟩
      · exact False.elim (not_isUnit_t_constructionMonoidM A W r₁ Q' (hx1 ▸ (hxU : IsUnit (x : M))))
      · rcases hx2 with (⟨a, ha, hma⟩ | ⟨a, ha, hma⟩) | ⟨w, hw, hmw⟩
        · exact Or.inl (Or.inl ⟨a, ha, hma⟩)
        · exact Or.inl (Or.inr ⟨a, ha, hma⟩)
        · have hxU' : IsUnit (x : M) := hxU; rw [← hmw] at hxU'; exact Or.inr ⟨w, ⟨hw, hxU'⟩, hmw⟩
    · rintro ((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨w, ⟨hw, hwU⟩, rfl⟩)
      · have hu := isUnit_of_some_constructionMonoidM A W r₁ Q' ha
        exact ⟨⟨_, mem_rightUnit_of_isUnit hu⟩, ⟨Or.inr (Or.inl (Or.inl ⟨a, ha, rfl⟩)), hu⟩, rfl⟩
      · have hu := isUnit_star_of_isUnit_inv (isUnit_of_some_constructionMonoidM A W r₁ Q' ha)
        exact ⟨⟨_, mem_rightUnit_of_isUnit hu⟩, ⟨Or.inr (Or.inl (Or.inr ⟨a, ha, rfl⟩)), hu⟩, rfl⟩
      · exact ⟨⟨_, mem_rightUnit_of_isUnit hwU⟩, ⟨Or.inr (Or.inr ⟨w, hw, rfl⟩), hwU⟩, rfl⟩
  have hmap_UR : UR.map R.subtype = IsUnit.submonoid M := by
    ext m; simp only [Submonoid.mem_map, Submonoid.coe_subtype, IsUnit.mem_submonoid_iff]
    exact ⟨fun ⟨_, hxU, hxm⟩ ↦ hxm ▸ hxU, fun hm ↦ ⟨⟨m, mem_rightUnit_of_isUnit hm⟩, hm, rfl⟩⟩
  rw [← hmap_UR, hUR_eq, MonoidHom.map_mclosure, himg_inter]

/-- When `hA : ∀ a : α, a ∈ A`, the group of units `(ConstructionMonoidM A W r₁ Q')ˣ` is
canonically isomorphic to $K_Q \ast H_{W'}$. -/
noncomputable def unitsConstructionEquiv {α : Type u}
    (A : List α) (hA : ∀ a : α, a ∈ A) (W : List (FreeMonoid (α × Bool)))
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool))) :
    (ConstructionMonoidM A W r₁ Q')ˣ ≃*
      Coprod (ConstructionGroupK r₁ Q') (constructionSubgroupH A W r₁ Q') := by
  let M := ConstructionMonoidM A W r₁ Q'
  let K := ConstructionGroupK r₁ Q'
  let HW := constructionSubgroupH A W r₁ Q'
  let θ := constructionThetaCoprod A W r₁ Q'
  let θU : Mˣ →* Coprod K (FreeGroup Unit) := θ.comp (Units.coeHom M)
  have hθU_inj : Function.Injective θU := fun u v huv ↦ Units.ext
    (constructionThetaCoprod_injOn_rightUnitSubmonoid A hA W r₁ Q'
      (mem_rightUnit_of_isUnit u.isUnit) (mem_rightUnit_of_isUnit v.isUnit) huv)
  let embedKH : Coprod K HW →* Coprod K (FreeGroup Unit) :=
    (selfConjCoprodHom K).comp (Coprod.map (MonoidHom.id K) HW.toSubmonoid.subtype)
  have hmrange_θU : MonoidHom.mrange θU =
      Submonoid.closure (θ '' constructionUnitWordGenSet A W r₁ Q') := by
    have hm1 : MonoidHom.mrange θU = (IsUnit.submonoid M).map θ := by
      ext g; simp only [MonoidHom.mem_mrange, θU, MonoidHom.comp_apply, Units.coeHom_apply,
        Submonoid.mem_map, IsUnit.mem_submonoid_iff]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, u.isUnit, hu⟩, fun ⟨_, ⟨u, rfl⟩, hu⟩ ↦ ⟨u, hu⟩⟩
    rw [hm1, units_val_mem_closure_unitWordGenSet A hA W r₁ Q', MonoidHom.map_mclosure]
  have hrange_eq : θU.range = embedKH.range := by
    refine Subgroup.toSubmonoid_injective ?_
    change MonoidHom.mrange θU = MonoidHom.mrange embedKH; dsimp only [embedKH, K]
    rw [hmrange_θU, image_thetaCoprod_wordGenSet_closure A hA W r₁ Q',
      mrange_selfConjCoprodHom_comp_submonoid HW.toSubmonoid]
    refine le_antisymm
      (Submonoid.closure_mono (Set.union_subset_union_right _
        (Set.image_mono (Submonoid.closure_le.mpr Subgroup.subset_closure)))) ?_
    rw [Submonoid.closure_le]; rintro _ (⟨k, -, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact Submonoid.subset_closure (Or.inl ⟨k, trivial, rfl⟩)
    · have hmem : coprodConjTHom K x ∈ MonoidHom.mrange θU := by
        have hH_le : HW ≤ θU.range.comap (coprodConjTHom K) := by
          dsimp only [HW]; rw [constructionSubgroupH_def, Subgroup.closure_le]
          rintro _ ⟨w, hw, rfl⟩; change coprodConjTHom K _ ∈ θU.range
          rw [← constructionThetaCoprod_t_conj A W r₁ Q' w]
          rcases (hw.2 : SpecialInverseMonoid.mkWord _ _ ∈ IsUnit.submonoid M) with ⟨u, hu⟩
          exact ⟨u, by simp [θU, hu, θ]⟩
        exact hH_le hx
      rwa [hmrange_θU, image_thetaCoprod_wordGenSet_closure A hA W r₁ Q'] at hmem
  exact (mulEquivSubgroupOfInj θU hθU_inj embedKH.range hrange_eq).trans
    (mulEquivSubgroupOfInj embedKH (selfConjCoprodHom_comp_submonoid_injective HW.toSubmonoid)
      embedKH.range rfl).symm

/-- When `W` is closed under formal word inversion (`∀ w ∈ W, wordInv w ∈ W`), every `w ∈ W` lies
in `constructionInvertibleWords A W r₁ Q'`, i.e. $W' = W$. -/
theorem constructionInvertibleWords_eq_of_symm {α : Type u} (A : List α)
    {W : List (FreeMonoid (α × Bool))} (hW_symm : ∀ w ∈ W, wordInv w ∈ W)
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool))) :
    constructionInvertibleWords A W r₁ Q' = {w | w ∈ W} := by
  ext w; simp only [mem_constructionInvertibleWords_iff, Set.mem_ofPred, and_iff_left_iff_imp]
  exact fun hw ↦ isUnit_t_conj_of_wordInv_mem A W r₁ Q' hw (hW_symm w hw)

/-- Symmetric specialisation ($W = W^{-1}$): if `∀ w ∈ W, wordInv w ∈ W`, then the group of units
`(ConstructionMonoidM A W r₁ Q')ˣ` is canonically isomorphic to $K_Q \ast H_W$. -/
noncomputable def unitsConstructionSymmetricEquiv {α : Type u}
    (A : List α) (hA : ∀ a : α, a ∈ A) {W : List (FreeMonoid (α × Bool))}
    (hW_symm : ∀ w ∈ W, wordInv w ∈ W)
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool))) :
    (ConstructionMonoidM A W r₁ Q')ˣ ≃* Coprod (ConstructionGroupK r₁ Q')
      (Subgroup.closure {g | ∃ w ∈ W,
        PresentedGroup.mk (toFreeGroup '' insert r₁ Q') (toFreeGroup w) = g}) := by
  have hH_eq : constructionSubgroupH A W r₁ Q' = Subgroup.closure {g | ∃ w ∈ W,
      PresentedGroup.mk (toFreeGroup '' insert r₁ Q') (toFreeGroup w) = g} := by
    rw [constructionSubgroupH_def, constructionInvertibleWords_eq_of_symm A hW_symm r₁ Q']; rfl
  exact (unitsConstructionEquiv A hA W r₁ Q').trans
    (MulEquiv.coprodCongr (MulEquiv.refl _) (MulEquiv.subgroupCongr hH_eq))

/-! ### Part `(vi)` (Theorem 6.3(vi), L2666–2667, L2786–2792): Finite Presentability -/

/-- If `hA : ∀ a : α, a ∈ A` and the right-unit submonoid $R(M_{Q,W})$ is finitely presented as a
monoid, then both the group $K_Q$ and the submonoid $T_W \le K_Q$ are finitely presented. -/
theorem isFinitelyPresented_of_rightUnitSubmonoid_constructionMonoidM {α : Type u}
    (A : List α) (hA : ∀ a : α, a ∈ A) (W : List (FreeMonoid (α × Bool)))
    (r₁ : FreeMonoid (α × Bool)) (Q' : Set (FreeMonoid (α × Bool)))
    (hfp : Monoid.IsFinitelyPresented (rightUnitSubmonoid (ConstructionMonoidM A W r₁ Q'))) :
    Group.IsFinitelyPresented (ConstructionGroupK r₁ Q') ∧
      Monoid.IsFinitelyPresented (constructionSubmonoidT W r₁ Q') := by
  have hfpV : Monoid.IsFinitelyPresented (constructionSubmonoidV A W r₁ Q') :=
    hfp.of_submonoid_isTwoSidedIdeal_compl
      (constructionSubmonoidV A W r₁ Q')
      (isTwoSidedIdeal_compl_constructionSubmonoidV A hA W r₁ Q')
  have hfpCoprod : Monoid.IsFinitelyPresented
      (Coprod (ConstructionGroupK r₁ Q') (constructionSubmonoidT W r₁ Q')) :=
    hfpV.of_mulEquiv (constructionSubmonoidVEquiv A hA W r₁ Q')
  exact ⟨Group.isFinitelyPresented_iff_monoid_isFinitelyPresented.mpr hfpCoprod.of_coprod_left,
    hfpCoprod.of_coprod_right⟩

end Papers.arxiv_2103_02995
end
