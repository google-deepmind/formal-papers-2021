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

public import PaperLib.GroupTheory.OneRelator.Coherence
public import PaperLib.GroupTheory.OneRelator.Homology
public import Papers.arxiv_2103_02995.Construction

import PaperLib.GroupTheory.Torsion.OneRelator.TorsionCoherence
import Papers.arxiv_2103_02995.Basic
import TauCeti.GroupTheory.PresentedGroup

/-!
# Section 7 (Part 1): Non-One-Relator Units and Non-Finitely-Presented Right Units

Formalizes Subsections 7.1 and 7.2 (through Campbell's modified construction) of Section 7
(L2803–2978) of Gray and Ruškuc, *On groups of units of special and
one-relator inverse monoids* (`arXiv:2103.02995v2`):

- **Transport helpers & coherent-units criterion**: `isEUnitary_of_mulEquiv`, `groupFP_congr`,
  `rightUnitSubmonoidCongr`, `mapSignedEquiv`, `specialInverseMonoidCongr`, and
  `isFinitelyPresented_units_of_isEUnitary_of_isCoherent`.
- **Subsection 7.1 (Theorem 7.1, L2853–2901)**: an $E$-unitary one-relator special
  inverse monoid `SurfaceOneRelatorMonoid` whose group of units is $K \ast K$ for the genus-$2$
  surface group $K$, hence torsion-free and not a one-relator group with respect to any generating
  set (`exists_oneRelator_specialInverseMonoid_units_not_isOneRelatorGroup`).
- **Subsection 7.2 (Theorem 7.2 L2924–2936 & Remark 7.3 L2966–2978)**: Campbell's positive-word
  one-relator special inverse monoid `CampbellOneRelatorMonoid` with finitely presented group of
  units and finitely generated but non-finitely-presented right-unit submonoid
  (`exists_oneRelator_units_fp_rightUnits_not_fp`), together with the modified idempotent-relator
  example `CampbellModifiedMonoid` having trivial units (via
  `isEUnitary_specialInverseMonoid_of_toFreeGroup_eq_one`) and non-finitely-presented right units.

The commutator right-unit example (Remark 7.4, L2981–2997), positive-relator non-finitely-presented
units (Subsection 7.3), coherence equivalences (Subsection 7.4), and Section 8 power-relator
observations are formalized in `Papers.arxiv_2103_02995.ApplicationsCoherence`.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2103_02995

open PaperLib
open scoped commutatorElement
open PaperLib.FreeMonoid (toFreeGroup wordInv)
open FreeMonoid (idempotentChainWord)
open Monoid (Coprod rightUnitSubmonoid)
open Semigroup (BicyclicMonoid IsTwoSidedIdeal IsEUnitary)
open SpecialInverseMonoid (grayEmbedWord grayPrefixWordList grayPrefixFactor
  grayConstructionRelSet grayConstructionAltRelSet grayConstructionEquivAlt)

universe u v

/-! ## 1. Transport Helpers, Alphabet Reindexing, and Coherent Units Criterion -/

private local instance instDecidableEqFreeMonoidApps {β : Type*} [DecidableEq β] :
    DecidableEq (FreeMonoid β) := FreeMonoid.toListEquiv.decidableEq

private noncomputable def mulEquivSubmonoidOfInjApp {M N : Type*} [Monoid M] [Monoid N]
    (f : M →* N) (hf : Function.Injective f) (S : Submonoid N)
    (hS : MonoidHom.mrange f = S) : M ≃* S :=
  MulEquiv.ofBijective (f.codRestrict S fun x ↦ hS ▸ ⟨x, rfl⟩)
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h),
      fun ⟨_, hy⟩ ↦ by rw [← hS] at hy; rcases hy with ⟨x, rfl⟩; exact ⟨x, rfl⟩⟩

/-- $E$-unitarity is invariant along semigroup isomorphisms. -/
theorem isEUnitary_of_mulEquiv {M : Type u} {N : Type v} [Semigroup M] [Semigroup N]
    (e : M ≃* N) (hM : IsEUnitary M) : IsEUnitary N := by
  rw [Semigroup.isEUnitary_iff] at hM ⊢; intro a b ha hab
  have hb := hM (show IsIdempotentElem (e.symm a) by change _ * _ = _; rw [← map_mul, ha.eq])
    (show IsIdempotentElem (e.symm a * e.symm b) by
      change _ * _ = _; rw [← map_mul, ← map_mul, hab.eq])
  exact e.symm.injective (by rw [map_mul]; exact hb.eq)

/-- Multiplicative isomorphism of right-unit submonoids induced by a monoid isomorphism. -/
def rightUnitSubmonoidCongr {M : Type u} {N : Type v} [Monoid M] [Monoid N]
    (e : M ≃* N) : rightUnitSubmonoid M ≃* rightUnitSubmonoid N where
  toFun x := ⟨e x.1, by
    rcases Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mp x.2 with ⟨y, hy⟩
    exact Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr
      ⟨e y, by rw [← map_mul, hy, map_one]⟩⟩
  invFun y := ⟨e.symm y.1, by
    rcases Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mp y.2 with ⟨x, hx⟩
    exact Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr
      ⟨e.symm x, by rw [← map_mul, hx, map_one]⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' a b := Subtype.ext (map_mul e a.1 b.1)

private lemma monoidFG_of_mulEquiv {M N : Type*} [Monoid M] [Monoid N]
    (e : M ≃* N) [Monoid.FG M] : Monoid.FG N :=
  Monoid.fg_of_surjective e.toMonoidHom e.surjective

private lemma isMulTorsionFree_of_mulEquiv {M N : Type*} [Monoid M] [Monoid N]
    (e : M ≃* N) [IsMulTorsionFree M] : IsMulTorsionFree N := by
  rw [isMulTorsionFree_iff]; intro n hn a b hab hpow
  have hcomm : Commute (e.symm a) (e.symm b) := by
    change e.symm a * e.symm b = e.symm b * e.symm a; rw [← map_mul, ← map_mul, hab.eq]
  exact e.symm.injective ((isMulTorsionFree_iff M).mp ‹_› hn hcomm
    (by rw [← map_pow, ← map_pow, hpow]))

/-- Finite presentability as a group is preserved by group isomorphisms. -/
theorem groupFP_congr {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H) :
    Group.IsFinitelyPresented G ↔ Group.IsFinitelyPresented H := by
  rw [Group.isFinitelyPresented_iff_monoid_isFinitelyPresented,
    Group.isFinitelyPresented_iff_monoid_isFinitelyPresented]
  exact Monoid.isFinitelyPresented_congr e

/-- Signed-word isomorphism induced by an alphabet bijection `e : α ≃ β`. -/
def mapSignedEquiv {α : Type u} {β : Type v} (e : α ≃ β) :
    FreeMonoid (α × Bool) ≃* FreeMonoid (β × Bool) :=
  MonoidHom.toMulEquiv (FreeMonoid.map (Prod.map e id)) (FreeMonoid.map (Prod.map e.symm id))
    (by ext ⟨a, b⟩; simp) (by ext ⟨a, b⟩; simp)

theorem mapSignedEquiv_def {α : Type u} {β : Type v} (e : α ≃ β) :
    mapSignedEquiv e = MonoidHom.toMulEquiv (FreeMonoid.map (Prod.map e id))
      (FreeMonoid.map (Prod.map e.symm id)) (by ext ⟨a, b⟩; simp) (by ext ⟨a, b⟩; simp) := by rfl

@[simp] theorem mapSignedEquiv_of {α : Type u} {β : Type v} (e : α ≃ β) (a : α) (b : Bool) :
    mapSignedEquiv e (FreeMonoid.of (a, b)) = FreeMonoid.of (e a, b) := by simp [mapSignedEquiv]

@[simp] theorem toList_mapSignedEquiv {α : Type u} {β : Type v} (e : α ≃ β)
    (w : FreeMonoid (α × Bool)) :
    (mapSignedEquiv e w).toList = w.toList.map (Prod.map e id) := FreeMonoid.toList_map _ w

private lemma evalSigned_mapSignedEquiv {α : Type u} {β : Type v} {M : Type*} [InverseMonoid M]
    (e : α ≃ β) (f : β → M) (w : FreeMonoid (α × Bool)) :
    FreeInverseMonoid.evalSignedWord f (mapSignedEquiv e w) =
      FreeInverseMonoid.evalSignedWord (f ∘ e) w := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul p u ih => rcases p with ⟨a, false | true⟩ <;> simp [ih]

/-- Special inverse monoid isomorphism induced by an alphabet bijection `e : α ≃ β`. -/
def specialInverseMonoidCongr {α : Type u} {β : Type v} (e : α ≃ β)
    (Q : Set (FreeMonoid (α × Bool))) :
    SpecialInverseMonoid Q ≃* SpecialInverseMonoid (mapSignedEquiv e '' Q) := by
  let Q' := mapSignedEquiv e '' Q
  let φ : SpecialInverseMonoid Q →* SpecialInverseMonoid Q' :=
    SpecialInverseMonoid.lift Q (f := fun a ↦ SpecialInverseMonoid.of Q' (e a)) fun r hr ↦ by
      have h := evalSigned_mapSignedEquiv e (SpecialInverseMonoid.of Q') r
      change FreeInverseMonoid.evalSignedWord (SpecialInverseMonoid.of Q' ∘ e) r = 1
      rw [← h, SpecialInverseMonoid.evalSignedWord_of]
      exact SpecialInverseMonoid.mkWord_eq_one_of_mem Q' (Set.mem_image_of_mem _ hr)
  let ψ : SpecialInverseMonoid Q' →* SpecialInverseMonoid Q :=
    SpecialInverseMonoid.lift Q' (f := fun b ↦ SpecialInverseMonoid.of Q (e.symm b)) fun r' hr' ↦ by
      rcases hr' with ⟨r, hr, rfl⟩
      rw [evalSigned_mapSignedEquiv]
      change FreeInverseMonoid.evalSignedWord
        (fun a ↦ SpecialInverseMonoid.of Q (e.symm (e a))) r = 1
      rw [show (fun a ↦ SpecialInverseMonoid.of Q (e.symm (e a))) = SpecialInverseMonoid.of Q from
        funext fun a ↦ by simp, SpecialInverseMonoid.evalSignedWord_of]
      exact SpecialInverseMonoid.mkWord_eq_one_of_mem Q hr
  refine MonoidHom.toMulEquiv φ ψ
    (SpecialInverseMonoid.hom_ext Q fun a ↦ ?_) (SpecialInverseMonoid.hom_ext Q' fun b ↦ ?_)
  · change ψ (φ (SpecialInverseMonoid.of Q a)) = _
    rw [SpecialInverseMonoid.lift_of, SpecialInverseMonoid.lift_of, e.symm_apply_apply]; rfl
  · change φ (ψ (SpecialInverseMonoid.of Q' b)) = _
    rw [SpecialInverseMonoid.lift_of, SpecialInverseMonoid.lift_of, e.apply_symm_apply]; rfl

/-- If `SpecialInverseMonoid Q` has finite relator set `Q`, is $E$-unitary, and its maximal group
quotient `PresentedGroup (toFreeGroup '' Q)` is coherent, then its group of units is finitely
presented. -/
theorem isFinitelyPresented_units_of_isEUnitary_of_isCoherent {α : Type u}
    {Q : Set (FreeMonoid (α × Bool))} (hQ : Q.Finite) (hE : IsEUnitary (SpecialInverseMonoid Q))
    [hCoh : Group.IsCoherent (PresentedGroup (toFreeGroup '' Q))] :
    Group.IsFinitelyPresented (SpecialInverseMonoid Q)ˣ := by
  let M := SpecialInverseMonoid Q
  have hcohU : Group.IsCoherent Mˣ := Group.IsCoherent.of_injective
    ((SpecialInverseMonoid.toPresentedGroupHom Q).comp (Units.coeHom M))
    (SpecialInverseMonoid.toPresentedGroupHom_units_injective hE)
  exact (groupFP_congr Subgroup.topEquiv).mp (hcohU.isFinitelyPresented_of_fg ⊤
    ((Subgroup.fg_iff (⊤ : Subgroup Mˣ)).mpr
      (Group.fg_iff.mp (SpecialInverseMonoid.fg_units_of_finite hQ))))

/-! ## 2. One-Relator Special Inverse Monoid Whose Units Are Not One-Relator -/

/-- Explicit signed word $a b a^{-1} b^{-1} c d c^{-1} d^{-1}$ over `Fin 4` representing the
genus-$2$ surface relator $[a, b][c, d]$. -/
def surfaceOneRelWord : FreeMonoid (Fin 4 × Bool) :=
  FreeMonoid.of (0, true) * FreeMonoid.of (1, true) *
    FreeMonoid.of (0, false) * FreeMonoid.of (1, false) *
    FreeMonoid.of (2, true) * FreeMonoid.of (3, true) *
    FreeMonoid.of (2, false) * FreeMonoid.of (3, false)

theorem surfaceOneRelWord_def : surfaceOneRelWord =
    FreeMonoid.of (0, true) * FreeMonoid.of (1, true) *
      FreeMonoid.of (0, false) * FreeMonoid.of (1, false) *
      FreeMonoid.of (2, true) * FreeMonoid.of (3, true) *
      FreeMonoid.of (2, false) * FreeMonoid.of (3, false) := by rfl

/-- Free-group evaluation sends `surfaceOneRelWord` to `PresentedGroup.surfaceGenusTwoRel`. -/
@[simp] theorem toFreeGroup_surfaceOneRelWord :
    toFreeGroup surfaceOneRelWord = PresentedGroup.surfaceGenusTwoRel := by
  simp only [surfaceOneRelWord_def, PresentedGroup.surfaceGenusTwoRel_def, commutatorElement_def,
    map_mul, FreeMonoid.toFreeGroup_of_true, FreeMonoid.toFreeGroup_of_false, mul_assoc]

/-- Complete list `[0, 1, 2, 3]` of the $4$-letter surface alphabet `Fin 4`. -/
def surfaceAlphabetList : List (Fin 4) := [0, 1, 2, 3]

/-- Symmetric generator word list $[a, a^{-1}, b, b^{-1}, c, c^{-1}, d, d^{-1}]$ on `Fin 4`. -/
def surfaceSymmGenList : List (FreeMonoid (Fin 4 × Bool)) :=
  [FreeMonoid.of (0, true), FreeMonoid.of (0, false), FreeMonoid.of (1, true),
   FreeMonoid.of (1, false), FreeMonoid.of (2, true), FreeMonoid.of (2, false),
   FreeMonoid.of (3, true), FreeMonoid.of (3, false)]

/-- Single defining relator word $f \cdot r_1$ on `Option (Fin 4)` for the surface-group
one-relator special inverse monoid construction. -/
def surfaceOneRelatorInvWord : FreeMonoid (Option (Fin 4) × Bool) :=
  grayPrefixFactor surfaceAlphabetList surfaceSymmGenList * grayEmbedWord surfaceOneRelWord

theorem surfaceOneRelatorInvWord_def : surfaceOneRelatorInvWord =
    grayPrefixFactor surfaceAlphabetList surfaceSymmGenList * grayEmbedWord surfaceOneRelWord := by
  rfl

/-- The one-relator special inverse monoid $\mathrm{Inv}\langle a,b,c,d,t \mid f \cdot
[a,b][c,d] = 1 \rangle$. -/
abbrev SurfaceOneRelatorMonoid : Type :=
  SpecialInverseMonoid ({surfaceOneRelatorInvWord} : Set (FreeMonoid (Option (Fin 4) × Bool)))

private def surfaceConstructionEquiv :
    ConstructionMonoidM surfaceAlphabetList surfaceSymmGenList surfaceOneRelWord ∅ ≃*
      SurfaceOneRelatorMonoid :=
  SpecialInverseMonoid.equivOfConEq
    (by rw [grayConstructionRelSet_empty, surfaceOneRelatorInvWord_def])

private lemma mem_surfaceAlphabetList (a : Fin 4) : a ∈ surfaceAlphabetList := by
  fin_cases a <;> decide

private lemma symm_surfaceSymmGenList :
    ∀ w ∈ surfaceSymmGenList, wordInv w ∈ surfaceSymmGenList := by decide

/-- The one-relator special inverse monoid `SurfaceOneRelatorMonoid` is $E$-unitary. -/
theorem isEUnitary_surfaceOneRelatorMonoid : IsEUnitary SurfaceOneRelatorMonoid :=
  isEUnitary_of_mulEquiv surfaceConstructionEquiv
    (isEUnitary_constructionMonoidM surfaceAlphabetList mem_surfaceAlphabetList
      surfaceSymmGenList surfaceOneRelWord ∅)

/-- The group of units of `SurfaceOneRelatorMonoid` is isomorphic to the free product
$K \ast K$ of two copies of the genus-$2$ surface group $K$. -/
noncomputable def unitsSurfaceOneRelatorMonoidEquiv :
    SurfaceOneRelatorMonoidˣ ≃*
      Coprod PresentedGroup.SurfaceGroupGenusTwo PresentedGroup.SurfaceGroupGenusTwo := by
  let eK : ConstructionGroupK surfaceOneRelWord ∅ ≃* PresentedGroup.SurfaceGroupGenusTwo :=
    PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure (by simp))
  have hsub_top : Subgroup.closure {g : ConstructionGroupK surfaceOneRelWord ∅ |
      ∃ w ∈ surfaceSymmGenList,
        PresentedGroup.mk (toFreeGroup '' insert surfaceOneRelWord ∅) (toFreeGroup w) = g} = ⊤ := by
    ext x; simp only [Subgroup.mem_top, iff_true]; revert x
    refine PresentedGroup.generated_by _ _ fun a ↦ Subgroup.subset_closure
      ⟨FreeMonoid.of (a, true), by fin_cases a <;> decide,
        by rw [FreeMonoid.toFreeGroup_of_true]; rfl⟩
  let eSub := ((MulEquiv.subgroupCongr hsub_top).trans Subgroup.topEquiv).trans eK
  exact (Units.mapEquiv surfaceConstructionEquiv.symm).trans
    ((unitsConstructionSymmetricEquiv surfaceAlphabetList mem_surfaceAlphabetList
      symm_surfaceSymmGenList surfaceOneRelWord ∅).trans (MulEquiv.coprodCongr eK eSub))

/-- The group of units of `SurfaceOneRelatorMonoid` is torsion-free. -/
theorem isMulTorsionFree_units_surfaceOneRelatorMonoid :
    IsMulTorsionFree SurfaceOneRelatorMonoidˣ := by
  have := PresentedGroup.isMulTorsionFree_surfaceGroupGenusTwo_coprod
  exact isMulTorsionFree_of_mulEquiv unitsSurfaceOneRelatorMonoidEquiv.symm

/-- The group of units of `SurfaceOneRelatorMonoid` is not a one-relator group with respect to any
generating set. -/
theorem not_isOneRelatorGroup_units_surfaceOneRelatorMonoid :
    ¬ Group.IsOneRelatorGroup SurfaceOneRelatorMonoidˣ := by
  rw [Group.isOneRelatorGroup_congr unitsSurfaceOneRelatorMonoidEquiv]
  exact PresentedGroup.not_isOneRelatorGroup_surfaceGroupGenusTwo_coprod

/-- There exists an $E$-unitary one-relator special inverse monoid on a finite alphabet `Fin n`
whose group of units is not a one-relator group with respect to any generating set. -/
theorem exists_oneRelator_specialInverseMonoid_units_not_isOneRelatorGroup :
    ∃ (n : ℕ) (w : FreeMonoid (Fin n × Bool)),
      IsEUnitary (SpecialInverseMonoid ({w} : Set (FreeMonoid (Fin n × Bool)))) ∧
        ¬ Group.IsOneRelatorGroup
          (SpecialInverseMonoid ({w} : Set (FreeMonoid (Fin n × Bool))))ˣ := by
  let e5 : Option (Fin 4) ≃ Fin 5 := Fintype.equivFin (Option (Fin 4))
  let w5 : FreeMonoid (Fin 5 × Bool) := mapSignedEquiv e5 surfaceOneRelatorInvWord
  let eMon : SurfaceOneRelatorMonoid ≃* SpecialInverseMonoid ({w5} : Set _) :=
    (specialInverseMonoidCongr e5 {surfaceOneRelatorInvWord}).trans
      (SpecialInverseMonoid.equivOfConEq (by rw [Set.image_singleton]))
  refine ⟨5, w5, isEUnitary_of_mulEquiv eMon isEUnitary_surfaceOneRelatorMonoid, ?_⟩
  rw [← Group.isOneRelatorGroup_congr (Units.mapEquiv eMon)]
  exact not_isOneRelatorGroup_units_surfaceOneRelatorMonoid

/-! ## 3. Finitely Presented Units Versus Right-Unit Submonoids -/

/-! ### 3A. Positive Word Embedding & Non-FP Right Units with FP Units -/

/-- Canonical embedding of positive words `FreeMonoid β` into signed words `FreeMonoid (β × Bool)`
mapping each letter `b` to `(b, true)`. -/
def posSignedEmbed {β : Type u} : FreeMonoid β →* FreeMonoid (β × Bool) :=
  FreeMonoid.map (fun b ↦ (b, true))

theorem posSignedEmbed_def {β : Type u} :
    (posSignedEmbed (β := β)) = FreeMonoid.map (fun b ↦ (b, true)) := by rfl

@[simp] theorem posSignedEmbed_of {β : Type u} (b : β) :
    posSignedEmbed (FreeMonoid.of b) = FreeMonoid.of (b, true) := by simp [posSignedEmbed]

@[simp] theorem toList_posSignedEmbed {β : Type u} (w : FreeMonoid β) :
    (posSignedEmbed w).toList = w.toList.map (fun b ↦ (b, true)) := FreeMonoid.toList_map _ w

/-- Every signed letter occurring in `posSignedEmbed w` carries polarity `true`. -/
theorem forall_snd_true_of_posSignedEmbed {β : Type u} (w : FreeMonoid β) :
    ∀ p ∈ (posSignedEmbed w).toList, p.2 = true := by
  intro p hp; rw [toList_posSignedEmbed] at hp; rcases List.mem_map.mp hp with ⟨_, -, rfl⟩; rfl

private lemma isReduced_of_forall_snd_true {β : Type u} {L : List (β × Bool)}
    (hpos : ∀ p ∈ L, p.2 = true) : FreeGroup.IsReduced L := by
  induction L with
  | nil => exact FreeGroup.IsReduced.nil
  | cons a tl ih =>
    cases tl with
    | nil => exact FreeGroup.IsReduced.singleton
    | cons b tl' =>
      rw [FreeGroup.isReduced_cons_cons]
      exact ⟨fun _ ↦ (hpos a List.mem_cons_self).trans
        (hpos b (List.mem_cons_of_mem _ List.mem_cons_self)).symm,
        ih fun p hp ↦ hpos p (List.mem_cons_of_mem _ hp)⟩

/-- Every signed word whose letters all carry positive sign `true` is cyclically reduced. -/
theorem isCyclicallyReduced_of_forall_snd_true {β : Type u} {L : List (β × Bool)}
    (hpos : ∀ p ∈ L, p.2 = true) : FreeGroup.IsCyclicallyReduced L := by
  rw [FreeGroup.isCyclicallyReduced_iff]
  exact ⟨isReduced_of_forall_snd_true hpos, fun a ha b hb _ ↦
    (hpos a (List.mem_of_mem_getLast? ha)).trans (hpos b (List.mem_of_mem_head? hb)).symm⟩

/-- The canonical monoid homomorphism `FreeMonoid β →* FreeGroup β` sending `b ↦ FreeGroup.of b`
is injective because positive words admit no free-group cancellation. -/
theorem toFreeGroup_posSignedEmbed_injective {β : Type u} :
    Function.Injective ((toFreeGroup (α := β)).comp posSignedEmbed) := by
  classical
  intro u v huv
  have hred : ∀ w : FreeMonoid β,
      (toFreeGroup (posSignedEmbed w)).toWord = w.toList.map (fun b ↦ (b, true)) := fun w ↦ by
    have hr := (isReduced_of_forall_snd_true (forall_snd_true_of_posSignedEmbed w)).reduce_eq
    rw [← FreeMonoid.ofList_toList (posSignedEmbed w), FreeMonoid.toFreeGroup_ofList,
      FreeGroup.toWord_mk, hr, toList_posSignedEmbed]
  have hword := congrArg FreeGroup.toWord huv
  change (toFreeGroup (posSignedEmbed u)).toWord = (toFreeGroup (posSignedEmbed v)).toWord at hword
  rw [hred u, hred v] at hword
  exact FreeMonoid.ext (List.map_injective_iff.mpr (fun _ _ h ↦ (Prod.mk.inj h).1) hword)

/-- Complete alphabet list `[0, 1, 2]` on `Fin 3`. -/
def campbellAlphabetList : List (Fin 3) := [0, 1, 2]

/-- The $5$ positive generating words $[x_0, x_0 x_1, x_1^2, x_1 x_2, x_2]$ of
`FreeMonoid.nonFPSubmonoid` embedded into `FreeMonoid (Fin 3 × Bool)`. -/
def campbellPosWordList : List (FreeMonoid (Fin 3 × Bool)) :=
  ([FreeMonoid.of 0, FreeMonoid.of 0 * FreeMonoid.of 1, FreeMonoid.of 1 * FreeMonoid.of 1,
    FreeMonoid.of 1 * FreeMonoid.of 2, FreeMonoid.of 2] : List (FreeMonoid (Fin 3))).map
    posSignedEmbed

/-- Single defining relator $e(a_1, a_2, a_3, t w_1 t^{-1}, \dots, t w_5 t^{-1}, a_1^{-1},
a_2^{-1}, a_3^{-1})$ on `Option (Fin 3)`. -/
def campbellOneRelWord : FreeMonoid (Option (Fin 3) × Bool) :=
  grayPrefixFactor campbellAlphabetList campbellPosWordList

theorem campbellOneRelWord_def : campbellOneRelWord =
    grayPrefixFactor campbellAlphabetList campbellPosWordList := by rfl

/-- The one-relator special inverse monoid on `Option (Fin 3)` defined by `campbellOneRelWord`. -/
abbrev CampbellOneRelatorMonoid : Type :=
  SpecialInverseMonoid ({campbellOneRelWord} : Set (FreeMonoid (Option (Fin 3) × Bool)))

private def campbellConstructionEquiv :
    ConstructionMonoidM campbellAlphabetList campbellPosWordList 1 ∅ ≃* CampbellOneRelatorMonoid :=
  SpecialInverseMonoid.equivOfConEq
    (by rw [grayConstructionRelSet_empty, map_one, mul_one, campbellOneRelWord_def])

private lemma mem_campbellAlphabetList (a : Fin 3) : a ∈ campbellAlphabetList := by
  fin_cases a <;> decide

private noncomputable def campbellSubmonoidTEquiv :
    FreeMonoid.nonFPSubmonoid ≃* constructionSubmonoidT campbellPosWordList 1 ∅ := by
  let rels1 : Set (FreeGroup (Fin 3)) := toFreeGroup '' insert (1 : FreeMonoid (Fin 3 × Bool)) ∅
  let ret : ConstructionGroupK (1 : FreeMonoid (Fin 3 × Bool)) ∅ →* FreeGroup (Fin 3) :=
    PresentedGroup.toGroup (f := FreeGroup.of) (by simp)
  have hret_mk : Function.LeftInverse ret (PresentedGroup.mk rels1) := fun g ↦ by
    have hcomp : FreeGroup.lift FreeGroup.of = MonoidHom.id (FreeGroup (Fin 3)) := by ext a; simp
    simpa [ret, hcomp] using PresentedGroup.toGroup_mk (f := FreeGroup.of) _ g
  let emb := (PresentedGroup.mk rels1).comp ((toFreeGroup (α := Fin 3)).comp posSignedEmbed)
  have hmap : FreeMonoid.nonFPSubmonoid.map emb =
      constructionSubmonoidT campbellPosWordList 1 ∅ := by
    rw [FreeMonoid.nonFPSubmonoid_def, MonoidHom.map_mclosure, constructionSubmonoidT_def]
    congr 1; ext g
    simp only [Set.mem_image, SetLike.mem_coe, FreeMonoid.mem_nonFPSubmonoidGens_iff,
      campbellPosWordList, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun ⟨u, hu, hgu⟩ ↦ ⟨posSignedEmbed u, ⟨u, hu, rfl⟩, hgu⟩,
      fun ⟨_, ⟨u, hu, rfl⟩, hgu⟩ ↦ ⟨u, hu, hgu⟩⟩
  exact mulEquivSubmonoidOfInjApp (emb.comp FreeMonoid.nonFPSubmonoid.subtype)
    ((hret_mk.injective.comp toFreeGroup_posSignedEmbed_injective).comp Subtype.val_injective) _
    (by rw [MonoidHom.mrange_comp, Submonoid.mrange_subtype, hmap])

/-- `CampbellOneRelatorMonoid` is $E$-unitary. -/
theorem isEUnitary_campbellOneRelatorMonoid : IsEUnitary CampbellOneRelatorMonoid :=
  isEUnitary_of_mulEquiv campbellConstructionEquiv
    (isEUnitary_constructionMonoidM campbellAlphabetList mem_campbellAlphabetList
      campbellPosWordList 1 ∅)

/-- The group of units of `CampbellOneRelatorMonoid` is finitely presented. -/
theorem isFinitelyPresented_units_campbellOneRelatorMonoid :
    Group.IsFinitelyPresented CampbellOneRelatorMonoidˣ := by
  have himg : toFreeGroup '' ({campbellOneRelWord} : Set _) =
      {(1 : FreeGroup (Option (Fin 3)))} := by
    rw [Set.image_singleton, campbellOneRelWord_def,
      SpecialInverseMonoid.toFreeGroup_grayPrefixFactor]
  have : Group.IsCoherent (PresentedGroup ({(1 : FreeGroup (Option (Fin 3)))} : Set _)) :=
    PresentedGroup.isCoherent_singleton_one (Option (Fin 3))
  have : Group.IsCoherent (PresentedGroup (toFreeGroup '' ({campbellOneRelWord} : Set _))) :=
    Group.IsCoherent.of_mulEquiv
      (PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure himg.symm))
  exact isFinitelyPresented_units_of_isEUnitary_of_isCoherent
    (Set.finite_singleton campbellOneRelWord) isEUnitary_campbellOneRelatorMonoid

/-- The group of units of `CampbellOneRelatorMonoid` is finitely presented as a monoid. -/
theorem monoidIsFinitelyPresented_units_campbellOneRelatorMonoid :
    Monoid.IsFinitelyPresented CampbellOneRelatorMonoidˣ :=
  Group.isFinitelyPresented_iff_monoid_isFinitelyPresented.mp
    isFinitelyPresented_units_campbellOneRelatorMonoid

/-- The right-unit submonoid of `CampbellOneRelatorMonoid` is finitely generated. -/
theorem fg_rightUnitSubmonoid_campbellOneRelatorMonoid :
    Monoid.FG (rightUnitSubmonoid CampbellOneRelatorMonoid) :=
  (Monoid.fg_iff_submonoid_fg _).mpr
    (SpecialInverseMonoid.fg_rightUnitSubmonoid_of_finite (Set.finite_singleton campbellOneRelWord))

/-- The right-unit submonoid of `CampbellOneRelatorMonoid` is not finitely presented. -/
theorem not_isFinitelyPresented_rightUnitSubmonoid_campbellOneRelatorMonoid :
    ¬ Monoid.IsFinitelyPresented (rightUnitSubmonoid CampbellOneRelatorMonoid) := by
  intro hfp
  have hfpM : Monoid.IsFinitelyPresented
      (rightUnitSubmonoid (ConstructionMonoidM campbellAlphabetList campbellPosWordList 1 ∅)) :=
    hfp.of_mulEquiv (rightUnitSubmonoidCongr campbellConstructionEquiv.symm)
  have hfpT : Monoid.IsFinitelyPresented (constructionSubmonoidT campbellPosWordList 1 ∅) :=
    (isFinitelyPresented_of_rightUnitSubmonoid_constructionMonoidM campbellAlphabetList
      mem_campbellAlphabetList campbellPosWordList 1 ∅ hfpM).2
  exact FreeMonoid.not_isFinitelyPresented_nonFPSubmonoid
    ((Monoid.isFinitelyPresented_congr campbellSubmonoidTEquiv).mpr hfpT)

/-- For every finitely presented monoid `N`, the right-unit submonoid of
`CampbellOneRelatorMonoid` is not isomorphic to `CampbellOneRelatorMonoidˣ ∗ N`. -/
theorem not_rightUnitSubmonoid_campbell_mulEquiv_coprod_fp (N : Type v) [Monoid N]
    (hN : Monoid.IsFinitelyPresented N) :
    ¬ Nonempty (rightUnitSubmonoid CampbellOneRelatorMonoid ≃*
      Coprod CampbellOneRelatorMonoidˣ N) := by
  rintro ⟨e⟩
  exact not_isFinitelyPresented_rightUnitSubmonoid_campbellOneRelatorMonoid
    ((monoidIsFinitelyPresented_units_campbellOneRelatorMonoid.coprod hN).of_mulEquiv e.symm)

private lemma finite_of_fg_freeMonoid {γ : Type v} [hfg : Monoid.FG (FreeMonoid γ)] :
    Finite γ := by
  rcases Monoid.fg_iff.mp hfg with ⟨S, hS_cl, hS_fin⟩
  let U : Set γ := ⋃ w ∈ S, {c : γ | c ∈ w.toList}
  have hU_fin : U.Finite := hS_fin.biUnion fun w _ ↦ List.finite_toSet w.toList
  have hmem : ∀ w ∈ Submonoid.closure S, ∀ c ∈ w.toList, c ∈ U := fun w hw ↦
    Submonoid.closure_induction (fun u hu c hc ↦ Set.mem_biUnion hu hc) (by simp)
      (fun u v _ _ hu hv c hc ↦
        (List.mem_append.mp (FreeMonoid.toList_mul u v ▸ hc)).elim (hu c) (hv c)) hw
  have hU : U = Set.univ := Set.eq_univ_of_forall fun c ↦
    hmem (FreeMonoid.of c) (hS_cl.symm ▸ Submonoid.mem_top _) c (by simp)
  exact Set.finite_univ_iff.mp (hU ▸ hU_fin)

/-- For every alphabet `γ`, the right-unit submonoid of `CampbellOneRelatorMonoid` is not
isomorphic to `CampbellOneRelatorMonoidˣ ∗ FreeMonoid γ`. -/
theorem not_rightUnitSubmonoid_campbell_mulEquiv_coprod_freeMonoid (γ : Type v) :
    ¬ Nonempty (rightUnitSubmonoid CampbellOneRelatorMonoid ≃*
      Coprod CampbellOneRelatorMonoidˣ (FreeMonoid γ)) := by
  rintro ⟨e⟩
  have : Monoid.FG (rightUnitSubmonoid CampbellOneRelatorMonoid) :=
    fg_rightUnitSubmonoid_campbellOneRelatorMonoid
  have : Monoid.FG (Coprod CampbellOneRelatorMonoidˣ (FreeMonoid γ)) := monoidFG_of_mulEquiv e
  have : Monoid.FG (FreeMonoid γ) :=
    (Monoid.FG.of_coprod (M := CampbellOneRelatorMonoidˣ) (N := FreeMonoid γ)).2
  have : Finite γ := finite_of_fg_freeMonoid
  exact not_rightUnitSubmonoid_campbell_mulEquiv_coprod_fp (FreeMonoid γ)
    (Monoid.isFinitelyPresented_freeMonoid_of_finite γ) ⟨e⟩

/-- Existential summary on `Fin n`: there exists an $E$-unitary one-relator special inverse monoid
whose group of units is finitely presented, while its right-unit submonoid is finitely generated,
not finitely presented, and not isomorphic to a free product of its units with any finitely
presented monoid or any free monoid. -/
theorem exists_oneRelator_units_fp_rightUnits_not_fp :
    ∃ (n : ℕ) (r : FreeMonoid (Fin n × Bool)),
      let M := SpecialInverseMonoid ({r} : Set (FreeMonoid (Fin n × Bool)))
      IsEUnitary M ∧ Group.IsFinitelyPresented Mˣ ∧ Monoid.FG (rightUnitSubmonoid M) ∧
        ¬ Monoid.IsFinitelyPresented (rightUnitSubmonoid M) ∧
        (∀ (N : Type v) [Monoid N], Monoid.IsFinitelyPresented N →
          ¬ Nonempty (rightUnitSubmonoid M ≃* Coprod Mˣ N)) ∧
        (∀ (γ : Type v), ¬ Nonempty (rightUnitSubmonoid M ≃* Coprod Mˣ (FreeMonoid γ))) := by
  let e4 : Option (Fin 3) ≃ Fin 4 := Fintype.equivFin (Option (Fin 3))
  let r4 : FreeMonoid (Fin 4 × Bool) := mapSignedEquiv e4 campbellOneRelWord
  let eMon : CampbellOneRelatorMonoid ≃* SpecialInverseMonoid ({r4} : Set _) :=
    (specialInverseMonoidCongr e4 {campbellOneRelWord}).trans
      (SpecialInverseMonoid.equivOfConEq (by rw [Set.image_singleton]))
  exact ⟨4, r4, isEUnitary_of_mulEquiv eMon isEUnitary_campbellOneRelatorMonoid,
    (groupFP_congr (Units.mapEquiv eMon)).mp isFinitelyPresented_units_campbellOneRelatorMonoid,
    @monoidFG_of_mulEquiv _ _ _ _ (rightUnitSubmonoidCongr eMon)
      fg_rightUnitSubmonoid_campbellOneRelatorMonoid,
    fun hfp ↦ not_isFinitelyPresented_rightUnitSubmonoid_campbellOneRelatorMonoid
      ((Monoid.isFinitelyPresented_congr (rightUnitSubmonoidCongr eMon)).mpr hfp),
    fun N _ hN ⟨eN⟩ ↦ not_rightUnitSubmonoid_campbell_mulEquiv_coprod_fp N hN
      ⟨(rightUnitSubmonoidCongr eMon).trans
        (eN.trans (MulEquiv.coprodCongr (Units.mapEquiv eMon.symm) (MulEquiv.refl N)))⟩,
    fun γ ⟨eF⟩ ↦ not_rightUnitSubmonoid_campbell_mulEquiv_coprod_freeMonoid γ
      ⟨(rightUnitSubmonoidCongr eMon).trans
        (eF.trans (MulEquiv.coprodCongr (Units.mapEquiv eMon.symm) (MulEquiv.refl _)))⟩⟩

/-! ### 3B. Modified Construction $\mathrm{Inv}\langle A, t \mid e(t w_1 t^{-1}, \dots,
t w_k t^{-1}) = 1 \rangle$ with Trivial Units -/

private lemma isIdempotentElem_mul_idem_mid {M : Type*} [InverseMonoid M]
    {a b e : M} (he : IsIdempotentElem e) (hab : IsIdempotentElem (a * b)) :
    IsIdempotentElem (a * e * b) := by
  have hcomm : (star a * a) * e = e * (star a * a) :=
    InverseSemigroup.comm_of_idempotent (InverseSemigroup.star_mul_self_mem_idempotents a) he
  have hconj_idem : IsIdempotentElem (a * e * star a) := by
    change (a * e * star a) * (a * e * star a) = a * e * star a
    calc (a * e * star a) * (a * e * star a)
        = a * (e * ((star a * a) * e)) * star a := by simp only [mul_assoc]
      _ = a * ((e * e) * (star a * a)) * star a := by rw [hcomm]; simp only [mul_assoc]
      _ = (a * star a * a) * e * star a := by rw [he.eq, ← hcomm]; simp only [mul_assoc]
      _ = a * e * star a := by rw [InverseSemigroup.mul_star_mul_self]
  have hprod_eq : (a * e * star a) * (a * b) = a * e * b := by
    calc (a * e * star a) * (a * b)
        = a * (e * (star a * a)) * b := by simp only [mul_assoc]
      _ = (a * star a * a) * e * b := by rw [← hcomm]; simp only [mul_assoc]
      _ = a * e * b := by rw [InverseSemigroup.mul_star_mul_self]
  exact hprod_eq ▸ InverseSemigroup.mul_mem_idempotents hconj_idem hab

/-- In any inverse monoid `M`, every signed word `w` that freely reduces to `1` in `FreeGroup β`
evaluates under `FreeInverseMonoid.evalSignedWord` to an idempotent element of `M`. -/
theorem isIdempotentElem_evalSigned_of_toFreeGroup_eq_one {β : Type u} {M : Type v}
    [InverseMonoid M] (f : β → M) {w : FreeMonoid (β × Bool)} (hw : toFreeGroup w = 1) :
    IsIdempotentElem (FreeInverseMonoid.evalSignedWord f w) := by
  have hred : FreeMonoid.RewritesTo (FreeMonoid.freeGroupCancelRel β) w 1 := by
    have hexact : FreeMonoid.toFreeGroup (FreeMonoid.ofList w.toList) =
        FreeMonoid.toFreeGroup (FreeMonoid.ofList ([] : List (β × Bool))) := by
      simpa [FreeMonoid.ofList_toList] using hw
    rw [FreeMonoid.toFreeGroup_ofList, FreeMonoid.toFreeGroup_ofList, FreeGroup.Red.exact] at hexact
    rcases hexact with ⟨L, hwL, hnilL⟩; cases FreeGroup.Red.nil_iff.mp hnilL
    exact FreeMonoid.rewritesTo_freeGroupCancelRel_iff_red.mpr hwL
  clear hw; rw [FreeMonoid.rewritesTo_iff_reflTransGen] at hred
  induction hred using Relation.ReflTransGen.head_induction_on with
  | refl => rw [FreeInverseMonoid.evalSignedWord_one]; exact IsIdempotentElem.one
  | head hstep _ ih =>
    rcases FreeMonoid.rewriteStep_iff.mp hstep with ⟨p, l, r, q, hlr, rfl, rfl⟩
    rcases FreeMonoid.freeGroupCancelRel_iff.mp hlr with ⟨rfl, c, rfl⟩
    rw [mul_one] at ih; simp only [FreeInverseMonoid.evalSignedWord_mul] at ih ⊢
    refine isIdempotentElem_mul_idem_mid ?_ ih
    rw [← FreeMonoid.wordInv_of, FreeInverseMonoid.evalSignedWord_wordInv]
    exact InverseSemigroup.mul_star_self_mem_idempotents _

/-- Every special inverse monoid whose defining relators all map to `1` in `FreeGroup β` is
$E$-unitary (proved unconditionally under standard Lean axioms). -/
theorem isEUnitary_specialInverseMonoid_of_toFreeGroup_eq_one {β : Type u}
    {Q : Set (FreeMonoid (β × Bool))} (hQ : ∀ r ∈ Q, toFreeGroup r = 1) :
    IsEUnitary (SpecialInverseMonoid Q) := by
  have hQ' : ∀ r ∈ Q, FreeGroup.lift FreeGroup.of r.signedToFreeGroup = 1 := fun r hr ↦ by
    have hid : FreeGroup.lift (FreeGroup.of (α := β)) = MonoidHom.id _ := by ext; simp
    rw [FreeMonoid.signedToFreeGroup_apply, hid]; exact hQ r hr
  let π : SpecialInverseMonoid Q →* FreeGroup β := SpecialInverseMonoid.toGroup Q hQ'
  rw [Semigroup.isEUnitary_iff]; intro e s he hes
  have he1 : π e = 1 := mul_eq_left.mp (by rw [← map_mul, he.eq])
  have hes1 : π (e * s) = 1 := mul_eq_left.mp (by rw [← map_mul, hes.eq])
  have hs1 : π s = 1 := by rwa [map_mul, he1, one_mul] at hes1
  obtain ⟨w, rfl⟩ := SpecialInverseMonoid.surjective_mkWord Q s
  have hw1 : toFreeGroup w = 1 := by
    have hid : FreeGroup.lift (FreeGroup.of (α := β)) = MonoidHom.id _ := by ext; simp
    simpa [π, SpecialInverseMonoid.toGroup_mkWord, FreeMonoid.signedToFreeGroup_apply, hid]
      using hs1
  rw [← SpecialInverseMonoid.evalSignedWord_of Q]
  exact isIdempotentElem_evalSigned_of_toFreeGroup_eq_one (SpecialInverseMonoid.of Q) hw1

/-- Single relator $e(t w_1 t^{-1}, \dots, t w_5 t^{-1})$ on `Option (Fin 3)` omitting the
alphabet unit factors $a a^{-1}$ and $a^{-1} a$. -/
def campbellModifiedRelWord : FreeMonoid (Option (Fin 3) × Bool) :=
  idempotentChainWord (campbellPosWordList.map
    (fun w ↦ FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false)))

theorem campbellModifiedRelWord_def : campbellModifiedRelWord =
    idempotentChainWord (campbellPosWordList.map
      (fun w ↦ FreeMonoid.of (none, true) * grayEmbedWord w *
        FreeMonoid.of (none, false))) := by rfl

/-- Modified one-relator special inverse monoid $\mathrm{Inv}\langle A, t \mid
e(t w_1 t^{-1}, \dots, t w_5 t^{-1}) = 1 \rangle$. -/
abbrev CampbellModifiedMonoid : Type :=
  SpecialInverseMonoid ({campbellModifiedRelWord} : Set (FreeMonoid (Option (Fin 3) × Bool)))

/-- `CampbellModifiedMonoid` is $E$-unitary. -/
theorem isEUnitary_campbellModifiedMonoid : IsEUnitary CampbellModifiedMonoid :=
  isEUnitary_specialInverseMonoid_of_toFreeGroup_eq_one fun r hr ↦ by
    rw [Set.mem_singleton_iff.mp hr, campbellModifiedRelWord_def]
    exact FreeMonoid.toFreeGroup_idempotentChainWord _

private lemma grayRelSet_nil_campbell_eq :
    grayConstructionRelSet ([] : List (Fin 3)) campbellPosWordList 1 ∅ =
      {campbellModifiedRelWord} := by
  simp [SpecialInverseMonoid.grayPrefixFactor_def, SpecialInverseMonoid.grayPrefixWordList_def,
    campbellModifiedRelWord_def]

private def campbellModifiedEquivConstruction :
    ConstructionMonoidM ([] : List (Fin 3)) campbellPosWordList 1 ∅ ≃* CampbellModifiedMonoid :=
  SpecialInverseMonoid.equivOfConEq (by rw [grayRelSet_nil_campbell_eq])

private def campbellModTConjSet :
    Set (ConstructionMonoidM ([] : List (Fin 3)) campbellPosWordList 1 ∅) :=
  (fun w ↦ SpecialInverseMonoid.mkWord _
    (FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false))) ''
    {w | w ∈ campbellPosWordList}

private lemma campbellMod_bicyclic_pow
    (x : rightUnitSubmonoid (ConstructionMonoidM ([] : List (Fin 3)) campbellPosWordList 1 ∅)) :
    ∃ k : ℕ, constructionToBicyclicHom [] campbellPosWordList 1 ∅ x.1 = BicyclicMonoid.p ^ k ∧
      (k = 0 → x.1 ∈ Submonoid.closure campbellModTConjSet) := by
  let eAlt := grayConstructionEquivAlt ([] : List (Fin 3)) campbellPosWordList 1 ∅
  have hex : eAlt x.1 ∈ Submonoid.closure (SpecialInverseMonoid.prefixImages
      (grayConstructionAltRelSet ([] : List (Fin 3)) campbellPosWordList 1 ∅)) := by
    rw [← SpecialInverseMonoid.rightUnitSubmonoid_eq_closure_prefixImages]
    exact (rightUnitSubmonoidCongr eAlt x).2
  rw [← eAlt.symm_apply_apply x.1]
  refine Submonoid.closure_induction
    (motive := fun z _ ↦ ∃ k : ℕ,
      constructionToBicyclicHom [] campbellPosWordList 1 ∅ (eAlt.symm z) = BicyclicMonoid.p ^ k ∧
        (k = 0 → eAlt.symm z ∈ Submonoid.closure campbellModTConjSet))
    ?_ ⟨0, by simp, fun _ ↦ by rw [map_one]; exact Submonoid.one_mem _⟩
    (fun a b _ _ ⟨k₁, hk₁, h0₁⟩ ⟨k₂, hk₂, h0₂⟩ ↦
      ⟨k₁ + k₂, by rw [map_mul, map_mul, hk₁, hk₂, ← pow_add],
        fun _ ↦ by rw [map_mul]; exact Submonoid.mul_mem _ (h0₁ (by omega)) (h0₂ (by omega))⟩) hex
  intro z hz
  rcases SpecialInverseMonoid.mem_prefixImages_iff.mp hz with ⟨r, hr, p, hpr, rfl⟩
  rw [show eAlt.symm (SpecialInverseMonoid.mkWord _ p) =
      SpecialInverseMonoid.mkWord (grayConstructionRelSet [] campbellPosWordList 1 ∅) p from
    SpecialInverseMonoid.grayConstructionEquivAlt_symm_mk [] campbellPosWordList 1 ∅ p]
  rcases hr with ⟨q, hq, rfl⟩ | ⟨u, hu, rfl⟩
  · have hq1 : q = 1 := by simpa using hq
    subst hq1; simp only [map_one, FreeMonoid.toList_one, List.prefix_nil] at hpr
    rw [FreeMonoid.ext hpr]; exact ⟨0, by simp, fun _ ↦ Submonoid.one_mem _⟩
  · simp only [SpecialInverseMonoid.grayPrefixWordList_def, List.map_nil, List.nil_append,
      List.append_nil, List.mem_map] at hu
    rcases hu with ⟨w, hw, rfl⟩
    let uw := FreeMonoid.of (none, true) * grayEmbedWord w * FreeMonoid.of (none, false)
    have hred_uw : ∃ q : FreeMonoid (Option (Fin 3) × Bool), q.toList <+: uw.toList ∧
        SpecialInverseMonoid.mkWord (grayConstructionRelSet [] campbellPosWordList 1 ∅) p =
          SpecialInverseMonoid.mkWord (grayConstructionRelSet [] campbellPosWordList 1 ∅) q := by
      rcases hpr with ⟨s, hs⟩; rw [FreeMonoid.toList_mul] at hs
      rcases List.append_eq_append_iff.mp hs with ⟨u', hu', _⟩ | ⟨p', hp', hp's⟩
      · exact ⟨p, ⟨u', hu'.symm⟩, rfl⟩
      · have hp_eq : p = uw * FreeMonoid.ofList p' :=
          FreeMonoid.ext (by rw [FreeMonoid.toList_mul, FreeMonoid.toList_ofList]; exact hp')
        let xw := wordInv (FreeMonoid.ofList s); let yw := wordInv (FreeMonoid.ofList p')
        have hxy : xw * yw = uw := by
          have hp's_eq : FreeMonoid.ofList p' * FreeMonoid.ofList s = wordInv uw :=
            FreeMonoid.ext
              (by rw [FreeMonoid.toList_mul, FreeMonoid.toList_ofList]; exact hp's.symm)
          dsimp only [xw, yw]; rw [← FreeMonoid.wordInv_mul, hp's_eq, FreeMonoid.wordInv_wordInv]
        have hru :
            SpecialInverseMonoid.mkWord (grayConstructionRelSet [] campbellPosWordList 1 ∅) xw *
            SpecialInverseMonoid.mkWord (grayConstructionRelSet [] campbellPosWordList 1 ∅) yw ∈
            rightUnitSubmonoid (ConstructionMonoidM [] campbellPosWordList 1 ∅) := by
          rw [← map_mul, hxy]
          exact mem_rightUnitSubmonoid_t_conj_constructionMonoidM [] campbellPosWordList 1 ∅ hw
        refine ⟨xw, ⟨yw.toList, by rw [← FreeMonoid.toList_mul, hxy]⟩, ?_⟩
        rw [hp_eq, ← hxy, show FreeMonoid.ofList p' = wordInv yw by simp [yw]]
        simpa only [map_mul, SpecialInverseMonoid.mkWord_wordInv] using
          mul_mul_star_eq_of_mem_rightUnits hru
    rcases hred_uw with ⟨q, hq_pref, hpq⟩; rw [hpq]
    let u₀ := FreeMonoid.of (none, true) * grayEmbedWord w
    have hlist_uw : uw.toList = u₀.toList ++ [(none, false)] := by simp [uw, u₀]
    rw [hlist_uw] at hq_pref; rcases hq_pref with ⟨s, hs⟩
    cases s using List.reverseRecOn with
    | nil =>
      rw [List.append_nil] at hs; rw [FreeMonoid.ext (hs.trans hlist_uw.symm)]
      refine ⟨0, ?_, fun _ ↦ Submonoid.subset_closure ⟨w, hw, rfl⟩⟩
      simp only [uw, map_mul, SpecialInverseMonoid.mkWord_of_true,
        SpecialInverseMonoid.mkWord_of_false, constructionToBicyclicHom_none,
        constructionToBicyclicHom_grayEmbedWord, mul_one, constructionToBicyclicHom_star_of,
        BicyclicMonoid.star_p, BicyclicMonoid.p_mul_q, pow_zero]
    | append_singleton s' last =>
      have hs' : (q.toList ++ s') ++ [last] = u₀.toList ++ [(none, false)] := by
        simpa [List.append_assoc] using hs
      have hq_u₀ : q.toList <+: u₀.toList := ⟨s', List.append_inj_left' hs' rfl⟩
      cases hql : q.toList with
      | nil => rw [FreeMonoid.ext hql]; exact ⟨0, by simp, fun _ ↦ Submonoid.one_mem _⟩
      | cons hd tl =>
        have hu₀_cons : u₀.toList = (none, true) :: (grayEmbedWord w).toList := by simp [u₀]
        rw [hql, hu₀_cons, List.cons_prefix_cons] at hq_u₀
        rcases hq_u₀ with ⟨rfl, rem, hrem⟩
        let v : FreeMonoid (Fin 3 × Bool) := FreeMonoid.ofList (w.toList.take tl.length)
        have hv_tl : (grayEmbedWord v).toList = tl := by
          rw [SpecialInverseMonoid.grayEmbedWord_def, FreeMonoid.toList_map,
            FreeMonoid.toList_ofList, List.map_take]
          rw [SpecialInverseMonoid.grayEmbedWord_def, FreeMonoid.toList_map] at hrem
          have htake := congrArg (List.take tl.length) hrem
          rw [List.take_left] at htake; exact htake.symm
        have hq_eq : q = FreeMonoid.of (none, true) * grayEmbedWord v :=
          FreeMonoid.ext (by simp [hql, hv_tl])
        refine ⟨1, ?_, fun _ ↦ by omega⟩
        rw [hq_eq, map_mul, map_mul, SpecialInverseMonoid.mkWord_of_true,
          constructionToBicyclicHom_none, constructionToBicyclicHom_grayEmbedWord, mul_one, pow_one]

private noncomputable def campbellModSubmonoidV :
    Submonoid (rightUnitSubmonoid (ConstructionMonoidM ([] : List (Fin 3)) campbellPosWordList 1 ∅))
  where
  carrier := {x | constructionToBicyclicHom [] campbellPosWordList 1 ∅ x.1 = 1}
  one_mem' := map_one _
  mul_mem' {a b} ha hb := by
    change constructionToBicyclicHom [] campbellPosWordList 1 ∅ (a.1 * b.1) = 1
    rw [map_mul, ha, hb, mul_one]

private lemma mul_mem_campbellModV_iff
    (a b : rightUnitSubmonoid (ConstructionMonoidM ([] : List (Fin 3)) campbellPosWordList 1 ∅)) :
    a * b ∈ campbellModSubmonoidV ↔ a ∈ campbellModSubmonoidV ∧ b ∈ campbellModSubmonoidV := by
  refine ⟨fun hab ↦ ?_, fun ⟨ha, hb⟩ ↦ campbellModSubmonoidV.mul_mem ha hb⟩
  obtain ⟨k₁, hk₁, _⟩ := campbellMod_bicyclic_pow a
  obtain ⟨k₂, hk₂, _⟩ := campbellMod_bicyclic_pow b
  have hab1 : constructionToBicyclicHom [] campbellPosWordList 1 ∅ (a.1 * b.1) = 1 := hab
  rw [map_mul, hk₁, hk₂, ← pow_add] at hab1
  have hsum : k₁ + k₂ = 0 := by
    simpa [BicyclicMonoid.p_pow] using congrArg BicyclicMonoid.right hab1
  exact ⟨by change _ = 1; rw [hk₁, show k₁ = 0 by omega, pow_zero],
    by change _ = 1; rw [hk₂, show k₂ = 0 by omega, pow_zero]⟩

private noncomputable def campbellModSubmonoidVEquiv :
    FreeMonoid.nonFPSubmonoid ≃* campbellModSubmonoidV := by
  let M₀ := ConstructionMonoidM ([] : List (Fin 3)) campbellPosWordList 1 ∅
  have hsub_ru : campbellModTConjSet ⊆ (rightUnitSubmonoid M₀ : Set _) := by
    rintro _ ⟨w, hw, rfl⟩
    exact mem_rightUnitSubmonoid_t_conj_constructionMonoidM [] campbellPosWordList 1 ∅ hw
  have hV_val : (campbellModSubmonoidV.map (rightUnitSubmonoid M₀).subtype : Set M₀) =
      (Submonoid.closure campbellModTConjSet : Set M₀) := by
    ext m; refine ⟨?_, fun hm ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨k, hk, hk0⟩ := campbellMod_bicyclic_pow x
      have hx1 : constructionToBicyclicHom [] campbellPosWordList 1 ∅ x.1 = 1 := hx
      rw [hx1] at hk
      exact hk0 (by simpa [BicyclicMonoid.p_pow] using (congrArg BicyclicMonoid.right hk).symm)
    · refine ⟨⟨m, Submonoid.closure_le.mpr hsub_ru hm⟩, Submonoid.closure_induction
        (motive := fun z _ ↦ constructionToBicyclicHom [] campbellPosWordList 1 ∅ z = 1) ?_
        (map_one _) (fun a b _ _ ha hb ↦ by rw [map_mul, ha, hb, mul_one]) hm, rfl⟩
      rintro _ ⟨w, -, rfl⟩
      simp only [map_mul, SpecialInverseMonoid.mkWord_of_true,
        SpecialInverseMonoid.mkWord_of_false, constructionToBicyclicHom_none,
        constructionToBicyclicHom_grayEmbedWord, mul_one, constructionToBicyclicHom_star_of,
        BicyclicMonoid.star_p, BicyclicMonoid.p_mul_q]
  have hE₀ : IsEUnitary M₀ :=
    isEUnitary_of_mulEquiv campbellModifiedEquivConstruction.symm isEUnitary_campbellModifiedMonoid
  let Q₁ := grayConstructionRelSet ([] : List (Fin 3)) campbellPosWordList 1 ∅
  let πF : M₀ →* FreeGroup (Option (Fin 3)) :=
    (PresentedGroup.toGroup (f := FreeGroup.of) fun g hg ↦ by
      rcases hg with ⟨r, hr, rfl⟩
      dsimp only [Q₁] at hr
      rw [grayRelSet_nil_campbell_eq, Set.mem_singleton_iff] at hr; subst hr
      have h1 : toFreeGroup campbellModifiedRelWord = 1 := by
        rw [campbellModifiedRelWord_def]; exact FreeMonoid.toFreeGroup_idempotentChainWord _
      have hid : FreeGroup.lift (FreeGroup.of (α := Option (Fin 3))) = MonoidHom.id _ := by
        ext x; simp
      rw [hid]; exact h1).comp (SpecialInverseMonoid.toPresentedGroupHom Q₁)
  have hπF_mk : ∀ w, πF (SpecialInverseMonoid.mkWord Q₁ w) = toFreeGroup w := fun w ↦ by
    have hid : FreeGroup.lift (FreeGroup.of (α := Option (Fin 3))) = MonoidHom.id _ := by
      ext x; simp
    dsimp only [πF]
    rw [MonoidHom.comp_apply, SpecialInverseMonoid.toPresentedGroupHom_mkWord,
      PresentedGroup.toGroup_mk, hid]
    rfl
  have hπF_inj : Set.InjOn πF (rightUnitSubmonoid M₀ : Set M₀) := fun x hx y hy hxy ↦ by
    obtain ⟨u, rfl⟩ := SpecialInverseMonoid.surjective_mkWord Q₁ x
    obtain ⟨v, rfl⟩ := SpecialInverseMonoid.surjective_mkWord Q₁ y
    have huv : toFreeGroup u = toFreeGroup v := (hπF_mk u).symm.trans (hxy.trans (hπF_mk v))
    exact SpecialInverseMonoid.toPresentedGroupHom_injOn_rightUnitSubmonoid hE₀ hx hy
      (by rw [SpecialInverseMonoid.toPresentedGroupHom_mkWord,
        SpecialInverseMonoid.toPresentedGroupHom_mkWord, huv])
  let conjEmb : FreeMonoid (Fin 3) →* FreeGroup (Option (Fin 3)) :=
    (MulAut.conj (FreeGroup.of (none : Option (Fin 3)))).toMonoidHom.comp
      ((FreeGroup.map some).comp ((toFreeGroup (α := Fin 3)).comp posSignedEmbed))
  have hmap_some_inj : Function.Injective (FreeGroup.map (Option.some : Fin 3 → Option (Fin 3))) :=
    Function.LeftInverse.injective
      (g := FreeGroup.lift fun x : Option (Fin 3) ↦ FreeGroup.of (x.getD 0)) fun g ↦ by
      have hcomp : (FreeGroup.lift fun x : Option (Fin 3) ↦ FreeGroup.of (x.getD 0)).comp
          (FreeGroup.map some) = MonoidHom.id _ := by ext a; simp
      exact DFunLike.congr_fun hcomp g
  have hconj_inj : Function.Injective conjEmb :=
    (MulAut.conj (FreeGroup.of none)).injective.comp
      (hmap_some_inj.comp toFreeGroup_posSignedEmbed_injective)
  have hπF_tconj : ∀ u : FreeMonoid (Fin 3),
      πF (SpecialInverseMonoid.mkWord Q₁
        (FreeMonoid.of (none, true) * grayEmbedWord (posSignedEmbed u) *
          FreeMonoid.of (none, false))) = conjEmb u := fun u ↦ by
    rw [hπF_mk, map_mul, map_mul, FreeMonoid.toFreeGroup_of_true, FreeMonoid.toFreeGroup_of_false,
      toFreeGroup_grayEmbedWord]
    simp [conjEmb, MulAut.conj_apply, mul_assoc]
  have himg_eq : FreeMonoid.nonFPSubmonoid.map conjEmb =
      (Submonoid.closure campbellModTConjSet).map πF := by
    rw [FreeMonoid.nonFPSubmonoid_def, MonoidHom.map_mclosure, MonoidHom.map_mclosure]
    congr 1; ext g
    simp only [Set.mem_image, SetLike.mem_coe, FreeMonoid.mem_nonFPSubmonoidGens_iff,
      campbellModTConjSet, Set.mem_ofPred, campbellPosWordList, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun ⟨u, hu, hgu⟩ ↦ ⟨_, ⟨posSignedEmbed u, ⟨u, hu, rfl⟩, rfl⟩,
        (hπF_tconj u).trans hgu⟩,
      fun ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, hgu⟩ ↦ ⟨u, hu, (hπF_tconj u).symm.trans hgu⟩⟩
  let θV : campbellModSubmonoidV →* FreeGroup (Option (Fin 3)) :=
    πF.comp ((rightUnitSubmonoid M₀).subtype.comp campbellModSubmonoidV.subtype)
  have hrange_θV : MonoidHom.mrange θV = FreeMonoid.nonFPSubmonoid.map conjEmb := by
    rw [himg_eq]; ext g; refine ⟨?_, ?_⟩
    · rintro ⟨v, rfl⟩; exact ⟨v.1.1, by rw [← hV_val]; exact ⟨v.1, v.2, rfl⟩, rfl⟩
    · rintro ⟨m, hm, rfl⟩; rcases (hV_val.symm ▸ hm : m ∈ _) with ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  exact (mulEquivSubmonoidOfInjApp (conjEmb.comp FreeMonoid.nonFPSubmonoid.subtype)
    (hconj_inj.comp Subtype.val_injective) (FreeMonoid.nonFPSubmonoid.map conjEmb)
    (by rw [MonoidHom.mrange_comp, Submonoid.mrange_subtype])).trans
    (mulEquivSubmonoidOfInjApp θV (fun x y hxy ↦ Subtype.ext (Subtype.ext
      (hπF_inj x.1.2 y.1.2 hxy))) _ hrange_θV).symm

/-- The group of units of `CampbellModifiedMonoid` is trivial. -/
theorem subsingleton_units_campbellModifiedMonoid : Subsingleton CampbellModifiedMonoidˣ := by
  let M₀ := ConstructionMonoidM ([] : List (Fin 3)) campbellPosWordList 1 ∅
  have hsub₀ : Subsingleton M₀ˣ := ⟨fun u₁ u₂ ↦ by
    suffices h1 : ∀ u : M₀ˣ, u = 1 by rw [h1 u₁, h1 u₂]
    intro u
    have hu_ru : (u : M₀) ∈ rightUnitSubmonoid M₀ :=
      Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr ⟨↑u⁻¹, u.mul_inv⟩
    have hinv_ru : (↑u⁻¹ : M₀) ∈ rightUnitSubmonoid M₀ :=
      Monoid.mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr ⟨u, u.inv_mul⟩
    have hmem1 : (⟨u, hu_ru⟩ : rightUnitSubmonoid M₀) * ⟨↑u⁻¹, hinv_ru⟩ ∈ campbellModSubmonoidV :=
      (Subtype.ext u.mul_inv : (⟨u, hu_ru⟩ : rightUnitSubmonoid M₀) * ⟨↑u⁻¹, hinv_ru⟩ = 1) ▸
        campbellModSubmonoidV.one_mem
    obtain ⟨huV, hinvV⟩ := (mul_mem_campbellModV_iff _ _).mp hmem1
    let v₁ : campbellModSubmonoidV := ⟨⟨u, hu_ru⟩, huV⟩
    let v₂ : campbellModSubmonoidV := ⟨⟨↑u⁻¹, hinv_ru⟩, hinvV⟩
    have hw_mul : campbellModSubmonoidVEquiv.symm v₁ * campbellModSubmonoidVEquiv.symm v₂ = 1 := by
      rw [← map_mul, show v₁ * v₂ = 1 from Subtype.ext (Subtype.ext u.mul_inv), map_one]
    have hw₁_one : campbellModSubmonoidVEquiv.symm v₁ = 1 := Subtype.ext <| FreeMonoid.ext <| by
      simpa using (List.append_eq_nil_iff.mp
        (congrArg (fun z : FreeMonoid.nonFPSubmonoid ↦ z.1.toList) hw_mul)).1
    exact Units.ext (congrArg (fun z : campbellModSubmonoidV ↦ z.1.1)
      (campbellModSubmonoidVEquiv.symm.injective (hw₁_one.trans (map_one _).symm)))⟩
  exact (Units.mapEquiv campbellModifiedEquivConstruction).symm.toEquiv.subsingleton

/-- The right-unit submonoid of `CampbellModifiedMonoid` is finitely generated. -/
theorem fg_rightUnitSubmonoid_campbellModifiedMonoid :
    Monoid.FG (rightUnitSubmonoid CampbellModifiedMonoid) :=
  (Monoid.fg_iff_submonoid_fg _).mpr
    (SpecialInverseMonoid.fg_rightUnitSubmonoid_of_finite
      (Set.finite_singleton campbellModifiedRelWord))

/-- The right-unit submonoid of `CampbellModifiedMonoid` is not finitely presented. -/
theorem not_isFinitelyPresented_rightUnitSubmonoid_campbellModifiedMonoid :
    ¬ Monoid.IsFinitelyPresented (rightUnitSubmonoid CampbellModifiedMonoid) := by
  intro hfp
  let M₀ := ConstructionMonoidM ([] : List (Fin 3)) campbellPosWordList 1 ∅
  have hfp₀ : Monoid.IsFinitelyPresented (rightUnitSubmonoid M₀) :=
    hfp.of_mulEquiv (rightUnitSubmonoidCongr campbellModifiedEquivConstruction.symm)
  have hI : IsTwoSidedIdeal ((campbellModSubmonoidV : Set (rightUnitSubmonoid M₀))ᶜ) :=
    Semigroup.isTwoSidedIdeal_iff.mpr
      ⟨fun s x hx hsx ↦ hx ((mul_mem_campbellModV_iff s x).mp hsx).2,
        fun x s hx hxs ↦ hx ((mul_mem_campbellModV_iff x s).mp hxs).1⟩
  have hfpV : Monoid.IsFinitelyPresented campbellModSubmonoidV :=
    hfp₀.of_submonoid_isTwoSidedIdeal_compl campbellModSubmonoidV hI
  exact FreeMonoid.not_isFinitelyPresented_nonFPSubmonoid
    ((Monoid.isFinitelyPresented_congr campbellModSubmonoidVEquiv).mpr hfpV)

end Papers.arxiv_2103_02995
end
