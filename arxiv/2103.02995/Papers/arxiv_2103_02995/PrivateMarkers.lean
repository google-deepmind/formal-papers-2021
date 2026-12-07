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

public import PaperLib.GroupTheory.FreeGroup.SubgroupDevissage
public import Papers.arxiv_2103_02995.MarkerSubstitutions

import PaperLib.GroupTheory.OneRelator.Homology
import PaperLib.GroupTheory.OneRelator.MagnusHelpers
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Order
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced
import TauCeti.GroupTheory.PresentedGroup

/-!
# Section 3 (Part 2B-1): Private-Marker Substitutions (Full-Support Case)

Formalizes the unconditional freeness of private-marker families, presentation invariance lemmas,
and the full-support case of Theorem 3.8 (L1130–1139, proof L1247–1305) of
Gray and Ruškuc, *On groups of units of special and one-relator inverse monoids*
(`arXiv:2103.02995v2`), building on `Papers.arxiv_2103_02995.MarkerSubstitutions` under standard
Lean axioms.

## Main declarations

- `lift_injective_of_private_markers`: unconditional freeness of a family with private markers.
- `freeForSubstitutionFreeGroup_of_private_markers_of_all_mem`: Theorem 3.8
  when all generators of `β` occur in `cyclicallyReduce r`.

## Source correspondence

- Theorem 3.8 (`main.tex` L1130–1139, proof
  L1247–1305). In L1298–1299, our induction tracks the sum `∑ i, (p i).toWord.length` instead of
  the freely reduced length `|r(p₁, …, pₙ)|`, avoiding adjacent-piece cancellations across pieces.
-/

public section

namespace Papers.arxiv_2103_02995

universe u v

/-! ## 1. Freeness of Private-Marker Families and Presentation Reductions -/

/-- Lifts a signed letter list `L : List (α × Bool)` whose letters all satisfy `P` into
`FreeGroup {a : α // P a}`. -/
def liftWordToSubtype {α : Type u} (P : α → Prop) :
    ∀ (L : List (α × Bool)), (∀ x ∈ L, P x.1) → FreeGroup {a : α // P a}
  | [], _ => 1
  | (a, b) :: tl, h =>
    cond b (FreeGroup.of ⟨a, h (a, b) List.mem_cons_self⟩)
        (FreeGroup.of ⟨a, h (a, b) List.mem_cons_self⟩)⁻¹ *
      liftWordToSubtype P tl (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

theorem map_liftWordToSubtype {α : Type u} (P : α → Prop) (L : List (α × Bool))
    (h : ∀ x ∈ L, P x.1) :
    FreeGroup.map Subtype.val (liftWordToSubtype P L h) = FreeGroup.mk L := by
  induction L with
  | nil => simp [liftWordToSubtype, ← FreeGroup.one_eq_mk]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    have hcons : FreeGroup.mk ((a, b) :: tl) = FreeGroup.mk [(a, b)] * FreeGroup.mk tl := by
      rw [FreeGroup.mul_mk, List.singleton_append]
    rw [liftWordToSubtype, map_mul, ih, hcons]
    cases b <;> rfl

/-- Lifts a word `g : FreeGroup α` whose reduced letters satisfy `P` into
`FreeGroup {a : α // P a}`. -/
def liftToSubtype {α : Type u} [DecidableEq α] (P : α → Prop) (g : FreeGroup α)
    (hg : ∀ a ∈ g.toWord.map Prod.fst, P a) : FreeGroup {a : α // P a} :=
  liftWordToSubtype P g.toWord (fun x hx ↦ hg x.1 (List.mem_map_of_mem hx))

theorem map_liftToSubtype {α : Type u} [DecidableEq α] (P : α → Prop) (g : FreeGroup α)
    (hg : ∀ a ∈ g.toWord.map Prod.fst, P a) :
    FreeGroup.map Subtype.val (liftToSubtype P g hg) = g := by
  rw [liftToSubtype, map_liftWordToSubtype, FreeGroup.mk_toWord]

theorem map_fst_toWord_liftToSubtype {α : Type u} [DecidableEq α] (P : α → Prop)
    (g : FreeGroup α) (hg : ∀ a ∈ g.toWord.map Prod.fst, P a) :
    ((liftToSubtype P g hg).toWord.map Prod.fst).map Subtype.val = g.toWord.map Prod.fst := by
  have h := congrArg (List.map Prod.fst)
    (FreeGroup.toWord_map_of_injective Subtype.val_injective (liftToSubtype P g hg))
  rw [map_liftToSubtype, List.map_map] at h
  rw [List.map_map]
  exact h.symm

theorem letterSet_map_of_injective {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (g : FreeGroup α) :
    letterSet (FreeGroup.map f g) = f '' letterSet g := by
  ext b
  simp [mem_letterSet_iff, FreeGroup.toWord_map_of_injective hf]

theorem isCyclicallyReduced_of_map_injective {α : Type u} {β : Type v}
    [DecidableEq α] [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    {w : FreeGroup α} (hcr : FreeGroup.IsCyclicallyReduced (FreeGroup.map f w).toWord) :
    FreeGroup.IsCyclicallyReduced w.toWord := by
  have htw : (FreeGroup.map f w).toWord = w.toWord.map (Prod.map f id) :=
    FreeGroup.toWord_map_of_injective hf w
  refine ⟨FreeGroup.isReduced_toWord, ?_⟩
  intro u hu v hv hfst
  cases hw : w.toWord with
  | nil => rw [hw] at hu; simp at hu
  | cons hd tl =>
    have hne : (hd :: tl).map (Prod.map f id) ≠ [] := by simp
    have hu' : Prod.map f id u ∈ (FreeGroup.map f w).toWord.getLast? := by
      rw [htw, hw, List.getLast?_eq_some_getLast hne, Option.mem_some_iff, List.getLast_map hne]
      rw [hw, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_some_iff] at hu
      rw [hu]
    have hv' : Prod.map f id v ∈ (FreeGroup.map f w).toWord.head? := by
      rw [htw, hw]
      rw [hw] at hv
      simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hv ⊢
      rw [hv]
    exact hcr.2 _ hu' _ hv' (congrArg f hfst)

/-- Unconditional freeness of a family with private markers: if every `p i` contains a letter
`a i` not occurring in any `p j` (`j ≠ i`), then `FreeGroup.lift p` is injective. -/
theorem lift_injective_of_private_markers {α : Type u} {β : Type v} [DecidableEq α]
    {p : β → FreeGroup α} {a : β → α}
    (ha_mem : ∀ i : β, a i ∈ letterSet (p i))
    (ha_priv : ∀ i j : β, j ≠ i → a i ∉ letterSet (p j)) :
    Function.Injective (FreeGroup.lift p) := by
  classical
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hw_ne
  let r := cyclicallyReduce w
  have hr_ne : r ≠ 1 := by
    intro hr1
    rcases isConj_iff.mp (isConj_cyclicallyReduce w) with ⟨c, hc⟩
    rw [show cyclicallyReduce w = r from rfl, hr1] at hc
    exact hw_ne (by simpa using hc)
  have hr_lift : FreeGroup.lift p r = 1 := by
    have hc := MonoidHom.map_isConj (FreeGroup.lift p) (isConj_cyclicallyReduce w)
    rw [hw] at hc
    rcases isConj_iff.mp hc with ⟨c, hc'⟩
    simpa [r] using hc'.symm
  have hS_ne : (letterSet r).Nonempty := by
    rw [Set.nonempty_iff_ne_empty, Ne, letterSet_eq_empty_iff]
    exact hr_ne
  obtain ⟨i₀, hi₀⟩ := hS_ne
  let r₀ : FreeGroup {i : β // i ∈ letterSet r} :=
    liftToSubtype (· ∈ letterSet r) r fun i hi ↦ (mem_letterSet_iff (g := r)).mpr hi
  have hr₀_map : FreeGroup.map Subtype.val r₀ = r := map_liftToSubtype (· ∈ letterSet r) r _
  have hr₀_cr : FreeGroup.IsCyclicallyReduced r₀.toWord :=
    isCyclicallyReduced_of_map_injective Subtype.val_injective
      (hr₀_map.symm ▸ isCyclicallyReduced_cyclicallyReduce w)
  have hr₀_all : ∀ i : {i : β // i ∈ letterSet r}, i ∈ letterSet r₀ := by
    intro i
    rw [mem_letterSet_iff]
    have hfst := map_fst_toWord_liftToSubtype (· ∈ letterSet r) r
      fun j hj ↦ (mem_letterSet_iff (g := r)).mpr hj
    have hi_mem : i.1 ∈ r.toWord.map Prod.fst := (mem_letterSet_iff (g := r)).mp i.2
    rw [← hfst, List.mem_map] at hi_mem
    rcases hi_mem with ⟨j, hj, hjeq⟩
    exact (Subtype.ext hjeq) ▸ hj
  have hmem := mem_letterSet_lift_of_private_markers hr₀_cr hr₀_all
    (fun i ↦ ha_mem i.1) (fun i j hne ↦ ha_priv i.1 j.1 (fun h ↦ hne (Subtype.ext h))) ⟨i₀, hi₀⟩
  have hcomp_val : FreeGroup.lift (fun i : {i : β // i ∈ letterSet r} ↦ p i.1) r₀ =
      FreeGroup.lift p (FreeGroup.map Subtype.val r₀) := by
    change _ = ((FreeGroup.lift p).comp (FreeGroup.map Subtype.val)) r₀
    have hc : (FreeGroup.lift p).comp (FreeGroup.map Subtype.val) =
        FreeGroup.lift (fun i : {i : β // i ∈ letterSet r} ↦ p i.1) := by ext x; rfl
    rw [hc]
  rw [hcomp_val, hr₀_map, hr_lift, letterSet_one] at hmem
  exact hmem

theorem equivOfIsConjSingleton_mk {α : Type*} {r₁ r₂ : FreeGroup α} (h : IsConj r₁ r₂)
    (v : FreeGroup α) :
    PresentedGroup.equivOfIsConjSingleton h (PresentedGroup.mk ({r₁} : Set (FreeGroup α)) v) =
      PresentedGroup.mk ({r₂} : Set (FreeGroup α)) v := by
  induction v using FreeGroup.induction_on with
  | one => simp
  | of a => exact PresentedGroup.equivOfIsConjSingleton_of h a
  | inv_of _ ih => rw [map_inv, map_inv, ih, map_inv]
  | mul _ _ ih₁ ih₂ => rw [map_mul, map_mul, ih₁, ih₂, map_mul]

private def presentedGroupHomOfFreeGroupHom {γ : Type v} {α : Type u}
    (Θ : FreeGroup γ →* FreeGroup α) {R : Set (FreeGroup γ)} {S : Set (FreeGroup α)}
    (hRS : Θ '' R ⊆ S) : PresentedGroup R →* PresentedGroup S :=
  PresentedGroup.toGroup (f := fun c ↦ PresentedGroup.mk S (Θ (FreeGroup.of c))) fun r hr ↦ by
    have hlift : FreeGroup.lift (fun c : γ ↦ PresentedGroup.mk S (Θ (FreeGroup.of c))) =
        (PresentedGroup.mk S).comp Θ := by ext c; simp
    rw [hlift, MonoidHom.comp_apply]
    exact PresentedGroup.one_of_mem (hRS ⟨r, hr, rfl⟩)

private lemma presentedGroupHomOfFreeGroupHom_mk {γ : Type v} {α : Type u}
    (Θ : FreeGroup γ →* FreeGroup α) {R : Set (FreeGroup γ)} {S : Set (FreeGroup α)}
    (hRS : Θ '' R ⊆ S) (g : FreeGroup γ) :
    presentedGroupHomOfFreeGroupHom Θ hRS (PresentedGroup.mk R g) =
      PresentedGroup.mk S (Θ g) := by
  rw [presentedGroupHomOfFreeGroupHom, PresentedGroup.toGroup_mk]
  have hlift : FreeGroup.lift (fun c : γ ↦ PresentedGroup.mk S (Θ (FreeGroup.of c))) =
      (PresentedGroup.mk S).comp Θ := by ext c; simp
  rw [hlift, MonoidHom.comp_apply]

/-- Group isomorphism `PresentedGroup R ≃* PresentedGroup S` induced by a free-group isomorphism
`Θ : FreeGroup γ ≃* FreeGroup α` mapping `R` onto `S`. -/
def presentedGroupEquivOfFreeGroupEquiv {γ : Type v} {α : Type u}
    (Θ : FreeGroup γ ≃* FreeGroup α) {R : Set (FreeGroup γ)} {S : Set (FreeGroup α)}
    (hRS : Θ '' R = S) : PresentedGroup R ≃* PresentedGroup S :=
  let h₁ : Θ.toMonoidHom '' R ⊆ S := hRS.subset
  let h₂ : Θ.symm.toMonoidHom '' S ⊆ R := by
    rintro _ ⟨t, ht, rfl⟩; rw [← hRS] at ht; rcases ht with ⟨r, hr, rfl⟩; simpa using hr
  MonoidHom.toMulEquiv
    (presentedGroupHomOfFreeGroupHom Θ.toMonoidHom h₁)
    (presentedGroupHomOfFreeGroupHom Θ.symm.toMonoidHom h₂)
    (by
      apply PresentedGroup.ext; intro c
      change presentedGroupHomOfFreeGroupHom Θ.symm.toMonoidHom h₂
        (presentedGroupHomOfFreeGroupHom Θ.toMonoidHom h₁
          (PresentedGroup.mk R (FreeGroup.of c))) =
        PresentedGroup.mk R (FreeGroup.of c)
      rw [presentedGroupHomOfFreeGroupHom_mk, presentedGroupHomOfFreeGroupHom_mk]; simp)
    (by
      apply PresentedGroup.ext; intro a
      change presentedGroupHomOfFreeGroupHom Θ.toMonoidHom h₁
        (presentedGroupHomOfFreeGroupHom Θ.symm.toMonoidHom h₂
          (PresentedGroup.mk S (FreeGroup.of a))) =
        PresentedGroup.mk S (FreeGroup.of a)
      rw [presentedGroupHomOfFreeGroupHom_mk, presentedGroupHomOfFreeGroupHom_mk]; simp)

theorem presentedGroupEquivOfFreeGroupEquiv_mk {γ : Type v} {α : Type u}
    (Θ : FreeGroup γ ≃* FreeGroup α) {R : Set (FreeGroup γ)} {S : Set (FreeGroup α)}
    (hRS : Θ '' R = S) (g : FreeGroup γ) :
    presentedGroupEquivOfFreeGroupEquiv Θ hRS (PresentedGroup.mk R g) =
      PresentedGroup.mk S (Θ g) :=
  presentedGroupHomOfFreeGroupHom_mk Θ.toMonoidHom hRS.subset g

theorem freeForSubstitutionFreeGroup_congr_alpha {α₁ α₂ β : Type*}
    (Θ : FreeGroup α₁ ≃* FreeGroup α₂) (p : β → FreeGroup α₁) (R : Set (FreeGroup β)) :
    FreeForSubstitutionFreeGroup (fun i ↦ Θ (p i)) R ↔ FreeForSubstitutionFreeGroup p R := by
  have hcomp_lift : FreeGroup.lift (fun i ↦ Θ (p i)) = Θ.toMonoidHom.comp (FreeGroup.lift p) := by
    ext i; simp
  have himg : Θ.symm '' (FreeGroup.lift (fun i ↦ Θ (p i)) '' R) = FreeGroup.lift p '' R := by
    ext w
    simp only [Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r, hr, by rw [hcomp_lift, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        Θ.symm_apply_apply]⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r, hr, by rw [hcomp_lift, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        Θ.symm_apply_apply]⟩
  let e := presentedGroupEquivOfFreeGroupEquiv Θ.symm himg
  have hcomm : e.toMonoidHom.comp (freeForSubstFreeGroupHom (fun i ↦ Θ (p i)) R) =
      freeForSubstFreeGroupHom p R := by
    apply PresentedGroup.ext; intro i
    change e (freeForSubstFreeGroupHom (fun i ↦ Θ (p i)) R (PresentedGroup.of i)) =
      freeForSubstFreeGroupHom p R (PresentedGroup.of i)
    rw [freeForSubstFreeGroupHom_of, freeForSubstFreeGroupHom_of,
      presentedGroupEquivOfFreeGroupEquiv_mk]
    simp
  rw [freeForSubstitutionFreeGroup_iff, freeForSubstitutionFreeGroup_iff, ← hcomm,
    MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom]
  exact (e.injective.of_comp_iff (freeForSubstFreeGroupHom (fun i ↦ Θ (p i)) R)).symm

theorem freeForSubstitutionFreeGroup_congr_beta {α β₁ β₂ : Type*}
    (e : β₁ ≃ β₂) (p : β₂ → FreeGroup α) (R : Set (FreeGroup β₁)) :
    FreeForSubstitutionFreeGroup (p ∘ e) R ↔
      FreeForSubstitutionFreeGroup p (FreeGroup.freeGroupCongr e '' R) := by
  let Θ := FreeGroup.freeGroupCongr e
  have hlift : (FreeGroup.lift p).comp Θ.toMonoidHom = FreeGroup.lift (p ∘ e) := by
    ext b; simp [Θ]
  have himg : FreeGroup.lift (p ∘ e) '' R = FreeGroup.lift p '' (Θ '' R) := by
    ext w; simp only [Set.mem_image, exists_exists_and_eq_and]
    constructor <;> rintro ⟨r, hr, rfl⟩ <;> exact ⟨r, hr, by rw [← hlift]; rfl⟩
  let eDom := presentedGroupEquivOfFreeGroupEquiv Θ (R := R) rfl
  let eCod := PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure himg)
  have hcomm : eCod.toMonoidHom.comp (freeForSubstFreeGroupHom (p ∘ e) R) =
      (freeForSubstFreeGroupHom p (Θ '' R)).comp eDom.toMonoidHom := by
    apply PresentedGroup.ext; intro b
    change eCod (freeForSubstFreeGroupHom (p ∘ e) R (PresentedGroup.mk R (FreeGroup.of b))) =
      freeForSubstFreeGroupHom p (Θ '' R) (eDom (PresentedGroup.mk R (FreeGroup.of b)))
    rw [freeForSubstFreeGroupHom_mk, PresentedGroup.equivOfNormalClosureEq_mk,
      presentedGroupEquivOfFreeGroupEquiv_mk, freeForSubstFreeGroupHom_mk, ← hlift]
    rfl
  rw [freeForSubstitutionFreeGroup_iff, freeForSubstitutionFreeGroup_iff]
  have h1 : Function.Injective (eCod.toMonoidHom.comp (freeForSubstFreeGroupHom (p ∘ e) R)) ↔
      Function.Injective (freeForSubstFreeGroupHom (p ∘ e) R) :=
    eCod.injective.of_comp_iff _
  have h2 : Function.Injective ((freeForSubstFreeGroupHom p (Θ '' R)).comp eDom.toMonoidHom) ↔
      Function.Injective (freeForSubstFreeGroupHom p (Θ '' R)) := by
    constructor
    · intro hinj x y hxy
      obtain ⟨x', rfl⟩ := eDom.surjective x
      obtain ⟨y', rfl⟩ := eDom.surjective y
      exact congrArg eDom (hinj hxy)
    · intro hinj; exact hinj.comp eDom.injective
  rw [← h1, hcomm, h2]

theorem freeForSubstitutionFreeGroup_singleton_of_isConj {α β : Type*}
    {p : β → FreeGroup α} {r₁ r₂ : FreeGroup β} (hconj : IsConj r₁ r₂) :
    FreeForSubstitutionFreeGroup p {r₁} ↔ FreeForSubstitutionFreeGroup p {r₂} := by
  let eDom := PresentedGroup.equivOfIsConjSingleton hconj
  let e1 := PresentedGroup.equivOfNormalClosureEq
    (congrArg Subgroup.normalClosure (Set.image_singleton (f := FreeGroup.lift p) (a := r₁)))
  let e2 := PresentedGroup.equivOfIsConjSingleton (MonoidHom.map_isConj (FreeGroup.lift p) hconj)
  let e3 := PresentedGroup.equivOfNormalClosureEq
    (congrArg Subgroup.normalClosure (Set.image_singleton (f := FreeGroup.lift p) (a := r₂)).symm)
  let eCod := e1.trans (e2.trans e3)
  have hcomm : eCod.toMonoidHom.comp (freeForSubstFreeGroupHom p {r₁}) =
      (freeForSubstFreeGroupHom p {r₂}).comp eDom.toMonoidHom := by
    apply PresentedGroup.ext; intro b
    change e3 (e2 (e1 (freeForSubstFreeGroupHom p {r₁} (PresentedGroup.of b)))) =
      freeForSubstFreeGroupHom p {r₂} (eDom (PresentedGroup.of b))
    rw [freeForSubstFreeGroupHom_of, PresentedGroup.equivOfNormalClosureEq_mk,
      equivOfIsConjSingleton_mk, PresentedGroup.equivOfNormalClosureEq_mk]
    simp [eDom]
  rw [freeForSubstitutionFreeGroup_iff, freeForSubstitutionFreeGroup_iff]
  have h1 : Function.Injective (eCod.toMonoidHom.comp (freeForSubstFreeGroupHom p {r₁})) ↔
      Function.Injective (freeForSubstFreeGroupHom p {r₁}) :=
    eCod.injective.of_comp_iff (freeForSubstFreeGroupHom p {r₁})
  have h2 : Function.Injective ((freeForSubstFreeGroupHom p {r₂}).comp eDom.toMonoidHom) ↔
      Function.Injective (freeForSubstFreeGroupHom p {r₂}) := by
    constructor
    · intro hinj x y hxy
      obtain ⟨x', rfl⟩ := eDom.surjective x
      obtain ⟨y', rfl⟩ := eDom.surjective y
      exact congrArg eDom (hinj hxy)
    · intro hinj; exact hinj.comp eDom.injective
  rw [← h1, hcomm, h2]

theorem freeForSubstitutionFreeGroup_singleton_of_finset {α : Type u} {β : Type v}
    (p : β → FreeGroup α) (r : FreeGroup β)
    (hfin : ∀ (B : Finset β) (rB : FreeGroup B),
      FreeGroup.map Subtype.val rB = r →
      FreeForSubstitutionFreeGroup (fun x : B ↦ p x.1) {rB}) :
    FreeForSubstitutionFreeGroup p {r} := by
  classical
  rw [freeForSubstitutionFreeGroup_iff, ← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro k hk
  induction k using QuotientGroup.induction_on with
  | H g =>
    change freeForSubstFreeGroupHom p {r} (PresentedGroup.mk {r} g) = 1 at hk
    rw [freeForSubstFreeGroupHom_mk, Set.image_singleton] at hk
    change (QuotientGroup.mk (FreeGroup.lift p g) :
      FreeGroup α ⧸ Subgroup.normalClosure {FreeGroup.lift p r}) = 1 at hk
    rw [QuotientGroup.eq_one_iff] at hk
    let B : Finset β := (g.toWord.map Prod.fst ++ r.toWord.map Prod.fst).toFinset
    let gB : FreeGroup B := liftToSubtype (· ∈ B) g fun b hb ↦
      List.mem_toFinset.mpr (List.mem_append_left _ hb)
    let rB : FreeGroup B := liftToSubtype (· ∈ B) r fun b hb ↦
      List.mem_toFinset.mpr (List.mem_append_right _ hb)
    have hgB_map : FreeGroup.map Subtype.val gB = g := map_liftToSubtype _ g _
    have hrB_map : FreeGroup.map Subtype.val rB = r := map_liftToSubtype _ r _
    let pB : B → FreeGroup α := fun x ↦ p x.1
    have hcomp_lift : (FreeGroup.lift p).comp (FreeGroup.map Subtype.val) = FreeGroup.lift pB := by
      ext x; rfl
    have hg_eq : FreeGroup.lift pB gB = FreeGroup.lift p g := by
      rw [← hcomp_lift, MonoidHom.comp_apply, hgB_map]
    have hr_eq : FreeGroup.lift pB rB = FreeGroup.lift p r := by
      rw [← hcomp_lift, MonoidHom.comp_apply, hrB_map]
    have hmk_B : freeForSubstFreeGroupHom pB {rB} (PresentedGroup.mk {rB} gB) = 1 := by
      rw [freeForSubstFreeGroupHom_mk, Set.image_singleton, hg_eq, hr_eq]
      exact (QuotientGroup.eq_one_iff (FreeGroup.lift p g)).mpr hk
    have hinjB := freeForSubstitutionFreeGroup_iff.mp (hfin B rB hrB_map)
    have hgB_eq1 : PresentedGroup.mk {rB} gB = 1 := hinjB (hmk_B.trans (map_one _).symm)
    have hgB_nc : gB ∈ Subgroup.normalClosure ({rB} : Set (FreeGroup B)) :=
      (QuotientGroup.eq_one_iff gB).mp hgB_eq1
    have hle : Subgroup.normalClosure ({rB} : Set (FreeGroup B)) ≤
        (Subgroup.normalClosure ({r} : Set (FreeGroup β))).comap (FreeGroup.map Subtype.val) :=
      Subgroup.normalClosure_le_normal fun w hw ↦ by
        rw [Set.mem_singleton_iff.mp hw]
        exact hrB_map ▸ Subgroup.subset_normalClosure rfl
    have hm := hle hgB_nc
    rw [Subgroup.mem_comap, hgB_map] at hm
    exact (QuotientGroup.eq_one_iff g).mpr hm

/-! ## 2. Theorem 3.8: Full-Support Case -/

theorem injective_of_private_markers {α : Type u} {β : Type v} [DecidableEq α]
    {p : β → FreeGroup α} {a : β → α}
    (ha_mem : ∀ i : β, a i ∈ letterSet (p i))
    (ha_priv : ∀ i j : β, j ≠ i → a i ∉ letterSet (p j)) :
    Function.Injective a := by
  intro i j hij
  by_contra hne
  exact ha_priv i j (Ne.symm hne) (hij ▸ ha_mem j)

private lemma freeForSubstitutionFreeGroup_of_length_le_one {α : Type u} {β : Type v}
    [DecidableEq α] {p : β → FreeGroup α} {a : β → α}
    (ha_mem : ∀ i : β, a i ∈ letterSet (p i))
    (ha_priv : ∀ i j : β, j ≠ i → a i ∉ letterSet (p j))
    (hlen : ∀ i : β, (p i).toWord.length ≤ 1) (R : Set (FreeGroup β)) :
    FreeForSubstitutionFreeGroup p R := by
  classical
  have hword : ∀ i : β, ∃ b : Bool, p i = cond b (FreeGroup.of (a i)) (FreeGroup.of (a i))⁻¹ := by
    intro i
    cases hw : (p i).toWord with
    | nil =>
      have hm := ha_mem i
      rw [mem_letterSet_iff, hw] at hm
      simp at hm
    | cons hd tl =>
      cases tl with
      | cons hd₂ tl₂ =>
        have hl := hlen i
        rw [hw] at hl
        simp at hl
      | nil =>
        have ha_i : a i ∈ (p i).toWord.map Prod.fst := (mem_letterSet_iff (g := p i)).mp (ha_mem i)
        rw [hw, List.map_singleton, List.mem_singleton] at ha_i
        refine ⟨hd.2, ?_⟩
        have hhd_eq : hd = (a i, hd.2) := Prod.ext ha_i.symm rfl
        rw [← FreeGroup.mk_toWord (x := p i), hw, hhd_eq]
        cases hd.2 <;> rfl
  choose b hb using hword
  have ha_inj := injective_of_private_markers ha_mem ha_priv
  let g : α → PresentedGroup R := fun x ↦
    if hx : ∃ i : β, a i = x then
      cond (b hx.choose) (PresentedGroup.of hx.choose) (PresentedGroup.of hx.choose)⁻¹
    else 1
  have hg_a : ∀ i : β, g (a i) = cond (b i) (PresentedGroup.of i) (PresentedGroup.of i)⁻¹ := by
    intro i
    have hex : ∃ j : β, a j = a i := ⟨i, rfl⟩
    have hch : hex.choose = i := ha_inj hex.choose_spec
    dsimp only [g]
    simp only [hex, ↓reduceDIte, hch]
  have hcomp_lift : (FreeGroup.lift g).comp (FreeGroup.lift p) = PresentedGroup.mk R := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, hb i]
    cases hbi : b i <;> simp [hg_a i, hbi, PresentedGroup.of]
  have hrels : ∀ w ∈ FreeGroup.lift p '' R, FreeGroup.lift g w = 1 := by
    rintro _ ⟨r, hr, rfl⟩
    rw [← MonoidHom.comp_apply, hcomp_lift]
    exact PresentedGroup.one_of_mem hr
  let Ψ : PresentedGroup (FreeGroup.lift p '' R) →* PresentedGroup R :=
    PresentedGroup.toGroup hrels
  have hret : Ψ.comp (freeForSubstFreeGroupHom p R) = MonoidHom.id (PresentedGroup R) := by
    apply PresentedGroup.ext; intro i
    change Ψ (freeForSubstFreeGroupHom p R (PresentedGroup.of i)) = PresentedGroup.of i
    rw [freeForSubstFreeGroupHom_of, PresentedGroup.toGroup_mk,
      ← FreeGroup.lift_apply_of (f := p) (x := i), ← MonoidHom.comp_apply, hcomp_lift]
    rfl
  rw [freeForSubstitutionFreeGroup_iff]
  exact Function.Injective.of_comp (f := Ψ)
    (by rw [← MonoidHom.coe_comp, hret]; exact fun _ _ h ↦ h)

theorem eq_zpow_of_subsingleton {β : Type v} [Subsingleton β] (i₀ : β) (r : FreeGroup β) :
    ∃ k : ℤ, r = FreeGroup.of i₀ ^ k := by
  induction r using FreeGroup.induction_on with
  | one => exact ⟨0, by simp⟩
  | of x => exact ⟨1, by simp [Subsingleton.elim x i₀]⟩
  | inv_of x _ => exact ⟨-1, by simp [Subsingleton.elim x i₀]⟩
  | mul u v ihu ihv =>
    rcases ihu with ⟨k₁, rfl⟩
    rcases ihv with ⟨k₂, rfl⟩
    exact ⟨k₁ + k₂, (zpow_add (FreeGroup.of i₀) k₁ k₂).symm⟩

theorem normalClosure_zpow_eq_natAbs {G : Type*} [Group G] (g : G) (k : ℤ) :
    Subgroup.normalClosure ({g ^ k} : Set G) = Subgroup.normalClosure ({g ^ k.natAbs} : Set G) := by
  cases k with
  | ofNat n => simp
  | negSucc n =>
    simp only [Int.natAbs_negSucc, zpow_negSucc]
    apply le_antisymm
    · refine Subgroup.normalClosure_le_normal ?_
      rintro _ rfl
      exact Subgroup.inv_mem _ (Subgroup.subset_normalClosure rfl)
    · refine Subgroup.normalClosure_le_normal ?_
      rintro _ rfl
      have hmem : (g ^ (n + 1))⁻¹ ∈ Subgroup.normalClosure ({(g ^ (n + 1))⁻¹} : Set G) :=
        Subgroup.subset_normalClosure rfl
      simpa using Subgroup.inv_mem _ hmem

private lemma freeForSubstitutionFreeGroup_of_empty {α : Type u} {β : Type v} [IsEmpty β]
    (p : β → FreeGroup α) (r : FreeGroup β) : FreeForSubstitutionFreeGroup p {r} := by
  rw [freeForSubstitutionFreeGroup_iff]
  let instSubFG : Subsingleton (FreeGroup β) :=
    ⟨fun x y ↦ by
      have h1 : ∀ z : FreeGroup β, z = 1 := fun z ↦ by
        induction z using FreeGroup.induction_on with
        | one => rfl
        | of a => exact IsEmpty.elim ‹IsEmpty β› a
        | inv_of a _ => exact IsEmpty.elim ‹IsEmpty β› a
        | mul _ _ ih₁ ih₂ => rw [ih₁, ih₂, mul_one]
      rw [h1 x, h1 y]⟩
  let instSubPG : Subsingleton (PresentedGroup {r}) := @Quot.Subsingleton _ _ instSubFG
  intro x y _
  exact @Subsingleton.elim _ instSubPG x y

theorem freeForSubstitutionFreeGroup_of_subsingleton {α : Type u} {β : Type v}
    [Subsingleton β] {p : β → FreeGroup α} (hp_ne : ∀ i : β, p i ≠ 1) (r : FreeGroup β) :
    FreeForSubstitutionFreeGroup p {r} := by
  by_cases hne : Nonempty β
  · obtain ⟨i₀⟩ := hne
    obtain ⟨k, rfl⟩ := eq_zpow_of_subsingleton i₀ r
    rw [freeForSubstitutionFreeGroup_iff, injective_iff_map_eq_one]
    intro x hx
    induction x using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨n, rfl⟩ := eq_zpow_of_subsingleton i₀ g
      change freeForSubstFreeGroupHom p {FreeGroup.of i₀ ^ k}
        (PresentedGroup.mk _ (FreeGroup.of i₀ ^ n)) = 1 at hx
      rw [freeForSubstFreeGroupHom_mk, map_zpow, FreeGroup.lift_apply_of, Set.image_singleton,
        map_zpow, FreeGroup.lift_apply_of] at hx
      by_cases hk0 : k = 0
      · subst hk0
        have hnc1 : Subgroup.normalClosure ({(p i₀) ^ (0 : ℤ)} : Set (FreeGroup α)) = ⊥ := by
          rw [eq_bot_iff]
          exact Subgroup.normalClosure_le_normal (by simp)
        change (QuotientGroup.mk (p i₀ ^ n) :
          FreeGroup α ⧸ Subgroup.normalClosure ({(p i₀) ^ (0 : ℤ)} : Set (FreeGroup α))) = 1 at hx
        rw [QuotientGroup.eq_one_iff, hnc1, Subgroup.mem_bot] at hx
        have hn0 : n = 0 := by
          by_contra hn
          cases n with
          | ofNat m =>
            have hm : m ≠ 0 := fun hm0 ↦ hn (by simp [hm0])
            have hpow : p i₀ ^ m = 1 := by simpa using hx
            exact hp_ne i₀ (FreeGroup.eq_one_of_isOfFinOrder
              (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, Nat.pos_of_ne_zero hm, hpow⟩))
          | negSucc m =>
            have hpow : p i₀ ^ (m + 1) = 1 := by
              simpa [zpow_negSucc, inv_eq_one] using hx
            exact hp_ne i₀ (FreeGroup.eq_one_of_isOfFinOrder
              (isOfFinOrder_iff_pow_eq_one.mpr ⟨m + 1, Nat.succ_pos m, hpow⟩))
        subst hn0
        change PresentedGroup.mk _ (FreeGroup.of i₀ ^ (0 : ℤ)) = 1
        simp
      · have hm_pos : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk0
        have hnc_cod := normalClosure_zpow_eq_natAbs (p i₀) k
        let eCod := PresentedGroup.equivOfNormalClosureEq hnc_cod
        have hx' : eCod (PresentedGroup.mk {(p i₀) ^ k} ((p i₀) ^ n)) = 1 := by
          rw [hx, map_one]
        rw [PresentedGroup.equivOfNormalClosureEq_mk] at hx'
        have hx_pow : (PresentedGroup.mk ({(p i₀) ^ k.natAbs} : Set (FreeGroup α)) (p i₀)) ^ n =
            1 := by
          simpa [map_zpow] using hx'
        have hord := PresentedGroup.orderOf_mk_pow_eq (hp_ne i₀) hm_pos
        have hdvd : (k.natAbs : ℤ) ∣ n := by
          rw [← hord]
          exact orderOf_dvd_iff_zpow_eq_one.mpr hx_pow
        rcases hdvd with ⟨q, rfl⟩
        have hnc_dom := normalClosure_zpow_eq_natAbs (FreeGroup.of i₀) k
        have hmem_dom : FreeGroup.of i₀ ^ ((k.natAbs : ℤ) * q) ∈
            Subgroup.normalClosure ({FreeGroup.of i₀ ^ k} : Set (FreeGroup β)) := by
          rw [hnc_dom, zpow_mul, zpow_natCast]
          exact Subgroup.zpow_mem _ (Subgroup.subset_normalClosure rfl) q
        exact (QuotientGroup.eq_one_iff _).mpr hmem_dom
  · exact @freeForSubstitutionFreeGroup_of_empty α β (not_nonempty_iff.mp hne) p r

private lemma isCyclicallyReduced_of_none_mul_inv_map_some {α : Type u} [DecidableEq α]
    {w : FreeGroup α} (hw : w ≠ 1) :
    FreeGroup.IsCyclicallyReduced (FreeGroup.of none * (FreeGroup.map some w)⁻¹).toWord := by
  have hwinv : w⁻¹ ≠ 1 := inv_ne_one.mpr hw
  have hmap_inv : (FreeGroup.map some w)⁻¹ = FreeGroup.map some w⁻¹ := (map_inv _ _).symm
  have htw : (FreeGroup.map some w⁻¹).toWord = w⁻¹.toWord.map (Prod.map some id) :=
    FreeGroup.toWord_map_of_injective (Option.some_injective α) w⁻¹
  have hne : (FreeGroup.map some w⁻¹).toWord ≠ [] := by
    rw [htw, Ne, List.map_eq_nil_iff, FreeGroup.toWord_eq_nil_iff]
    exact hwinv
  have hred_inv : FreeGroup.IsReduced ((none, true) :: (FreeGroup.map some w⁻¹).toWord) := by
    cases hL : (FreeGroup.map some w⁻¹).toWord with
    | nil => exact (hne hL).elim
    | cons hd tl =>
      have hhd_mem : hd ∈ (FreeGroup.map some w⁻¹).toWord := by rw [hL]; exact List.mem_cons_self
      rw [htw, List.mem_map] at hhd_mem
      rcases hhd_mem with ⟨⟨a₀, b₀⟩, _, rfl⟩
      have hred_tail : FreeGroup.IsReduced ((some a₀, b₀) :: tl) :=
        hL ▸ FreeGroup.isReduced_toWord
      exact FreeGroup.isReduced_cons_cons.mpr ⟨by simp, hred_tail⟩
  have htoWord : (FreeGroup.of none * (FreeGroup.map some w)⁻¹).toWord =
      (none, true) :: (FreeGroup.map some w⁻¹).toWord := by
    rw [hmap_inv]
    have hmk : FreeGroup.of (none : Option α) * FreeGroup.map some w⁻¹ =
        FreeGroup.mk ((none, true) :: (FreeGroup.map some w⁻¹).toWord) := by
      have h1 : FreeGroup.mk ((none, true) :: (FreeGroup.map some w⁻¹).toWord) =
          FreeGroup.mk [(none, true)] * FreeGroup.mk (FreeGroup.map some w⁻¹).toWord := by
        rw [FreeGroup.mul_mk, List.singleton_append]
      rw [h1, FreeGroup.mk_toWord]
      rfl
    rw [hmk, FreeGroup.toWord_mk, hred_inv.reduce_eq]
  rw [htoWord, FreeGroup.isCyclicallyReduced_iff]
  refine ⟨hred_inv, fun x hx y hy hxy ↦ ?_⟩
  rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  subst hy
  have hx_mem : x ∈ (FreeGroup.map some w⁻¹).toWord := by
    have hget : ((none, true) :: (FreeGroup.map some w⁻¹).toWord).getLast? =
        (FreeGroup.map some w⁻¹).toWord.getLast? := by
      cases hL : (FreeGroup.map some w⁻¹).toWord with
      | nil => exact (hne hL).elim
      | cons _ _ => rfl
    rw [hget] at hx
    exact List.mem_of_mem_getLast? hx
  rw [htw, List.mem_map] at hx_mem
  rcases hx_mem with ⟨⟨a₀, b₀⟩, _, rfl⟩
  exact absurd hxy (by simp)

private lemma letterSet_of_none_mul_inv_map_some {α : Type u} [DecidableEq α] (w : FreeGroup α) :
    letterSet (FreeGroup.of none * (FreeGroup.map some w)⁻¹) ⊆
      insert (none : Option α) (some '' letterSet w) := by
  intro x hx
  have hsub := letterSet_mul_subset (FreeGroup.of (none : Option α)) (FreeGroup.map some w)⁻¹ hx
  rw [letterSet_of, Set.mem_union, Set.mem_singleton_iff] at hsub
  rcases hsub with rfl | hinv
  · exact Set.mem_insert _ _
  · rw [letterSet_inv, letterSet_map_of_injective (Option.some_injective α)] at hinv
    exact Set.mem_insert_of_mem _ hinv

private lemma mem_letterSet_of_none_mul_inv_map_some {α : Type u} [DecidableEq α]
    {w : FreeGroup α} {a₀ : α} (ha₀ : a₀ ∈ letterSet w) :
    some a₀ ∈ letterSet (FreeGroup.of none * (FreeGroup.map some w)⁻¹) := by
  have hmem : (some a₀ : Option α) ∈ (FreeGroup.map some w⁻¹).toWord.map Prod.fst := by
    rw [← mem_letterSet_iff, letterSet_map_of_injective (Option.some_injective α), letterSet_inv]
    exact ⟨a₀, ha₀, rfl⟩
  rcases List.mem_map.mp hmem with ⟨⟨x, b⟩, hx_mem, hfst⟩
  dsimp at hfst; subst hfst
  have hmap_inv : (FreeGroup.map some w)⁻¹ = FreeGroup.map some w⁻¹ := (map_inv _ _).symm
  have hw_ne : w ≠ 1 := by
    intro h0; subst h0; simp at ha₀
  have hred_inv : FreeGroup.IsReduced ((none, true) :: (FreeGroup.map some w⁻¹).toWord) := by
    cases hL : (FreeGroup.map some w⁻¹).toWord with
    | nil =>
      have h0 : w⁻¹ = 1 := by
        have := congrArg FreeGroup.mk hL
        rw [FreeGroup.mk_toWord] at this
        exact (FreeGroup.map_injective (Option.some_injective α)) (this.trans (map_one _).symm)
      exact (hw_ne (inv_eq_one.mp h0)).elim
    | cons hd tl =>
      have htw_inv : (FreeGroup.map some w⁻¹).toWord = w⁻¹.toWord.map (Prod.map some id) :=
        FreeGroup.toWord_map_of_injective (Option.some_injective α) w⁻¹
      have hhd : hd ∈ (FreeGroup.map some w⁻¹).toWord := by rw [hL]; exact List.mem_cons_self
      rw [htw_inv, List.mem_map] at hhd
      rcases hhd with ⟨⟨a₁, b₁⟩, _, rfl⟩
      have hred_t : FreeGroup.IsReduced ((some a₁, b₁) :: tl) := hL ▸ FreeGroup.isReduced_toWord
      exact FreeGroup.isReduced_cons_cons.mpr ⟨by simp, hred_t⟩
  have htoWord : (FreeGroup.of none * (FreeGroup.map some w)⁻¹).toWord =
      (none, true) :: (FreeGroup.map some w⁻¹).toWord := by
    rw [hmap_inv]
    have h1 : FreeGroup.mk ((none, true) :: (FreeGroup.map some w⁻¹).toWord) =
        FreeGroup.mk [(none, true)] * FreeGroup.mk (FreeGroup.map some w⁻¹).toWord := by
      rw [FreeGroup.mul_mk, List.singleton_append]
    have hmk : FreeGroup.of (none : Option α) * FreeGroup.map some w⁻¹ =
        FreeGroup.mk ((none, true) :: (FreeGroup.map some w⁻¹).toWord) := by
      rw [h1, FreeGroup.mk_toWord]; rfl
    rw [hmk, FreeGroup.toWord_mk, hred_inv.reduce_eq]
  rw [mem_letterSet_iff, htoWord]
  exact List.mem_map.mpr ⟨(some a₀, b), List.mem_cons_of_mem _ hx_mem, rfl⟩

theorem tietzeElimOptionEquiv_mk {α : Type*} (w : FreeGroup α)
    (R₀ : Set (FreeGroup (Option α))) (x : FreeGroup (Option α)) :
    PresentedGroup.tietzeElimOptionEquiv w R₀ (PresentedGroup.mk _ x) =
      PresentedGroup.mk _ (PresentedGroup.elimSubst w x) := by
  induction x using FreeGroup.induction_on with
  | one => simp
  | of a =>
    cases a with
    | none =>
      change PresentedGroup.tietzeElimOptionEquiv w R₀ (PresentedGroup.of none) =
        PresentedGroup.mk _ (PresentedGroup.elimSubst w (FreeGroup.of none))
      rw [PresentedGroup.tietzeElimOptionEquiv_apply_of_none, PresentedGroup.elimSubst_of_none]
    | some b =>
      change PresentedGroup.tietzeElimOptionEquiv w R₀ (PresentedGroup.of (some b)) =
        PresentedGroup.mk _ (PresentedGroup.elimSubst w (FreeGroup.of (some b)))
      rw [PresentedGroup.tietzeElimOptionEquiv_apply_of_some, PresentedGroup.elimSubst_of_some]
      rfl
  | inv_of _ ih => simp only [map_inv, ih]
  | mul _ _ ih₁ ih₂ => simp only [map_mul, ih₁, ih₂]

private lemma freeForSubstitutionFreeGroup_of_private_markers_of_all_mem_aux
    {β : Type v} [Fintype β] [DecidableEq β]
    {r : FreeGroup β} (hcr : FreeGroup.IsCyclicallyReduced r.toWord)
    (hall : ∀ i : β, i ∈ letterSet r) :
    ∀ (N : ℕ) {α₀ : Type u} [DecidableEq α₀] (p : β → FreeGroup α₀) (a : β → α₀),
      (∑ i : β, (p i).toWord.length) = N →
      (∀ i : β, a i ∈ letterSet (p i)) →
      (∀ i j : β, j ≠ i → a i ∉ letterSet (p j)) →
      FreeForSubstitutionFreeGroup p {r} := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro α₀ _ p₀ a₀ hsum ha_m ha_p
    by_cases hsub : Subsingleton β
    · refine freeForSubstitutionFreeGroup_of_subsingleton (fun i h0 ↦ ?_) r
      have hm := ha_m i
      rw [h0, letterSet_one] at hm
      exact hm
    · let instNT : Nontrivial β := not_subsingleton_iff_nontrivial.mp hsub
      by_cases hle : ∀ i : β, (p₀ i).toWord.length ≤ 1
      · exact freeForSubstitutionFreeGroup_of_length_le_one ha_m ha_p hle {r}
      · push Not at hle
        obtain ⟨i₀, hi₀_len⟩ := hle
        obtain ⟨i₁, hi₁_ne⟩ := @exists_ne β instNT i₀
        let p' : β → FreeGroup (Option α₀) := fun i ↦
          if i = i₀ then FreeGroup.of none else FreeGroup.map some (p₀ i)
        let a' : β → Option α₀ := fun i ↦
          if i = i₀ then none else some (a₀ i)
        have ha'_mem : ∀ i : β, a' i ∈ letterSet (p' i) := by
          intro i
          by_cases hi : i = i₀
          · subst hi; simp [p', a']
          · simp only [p', a', hi, ↓reduceIte,
              letterSet_map_of_injective (Option.some_injective α₀)]
            exact ⟨a₀ i, ha_m i, rfl⟩
        have ha'_priv : ∀ i j : β, j ≠ i → a' i ∉ letterSet (p' j) := by
          intro i j hij
          by_cases hi : i = i₀
          · subst hi
            have hj : j ≠ i := hij
            simp only [p', a', hj, ↓reduceIte,
              letterSet_map_of_injective (Option.some_injective α₀), Set.mem_image]
            rintro ⟨x, _, hx⟩
            simp at hx
          · by_cases hj : j = i₀
            · subst hj; simp [p', a', hi]
            · simp only [p', a', hi, hj, ↓reduceIte,
                letterSet_map_of_injective (Option.some_injective α₀), Set.mem_image]
              rintro ⟨x, hx, hxeq⟩
              exact ha_p i j hij (Option.some.inj hxeq ▸ hx)
        let α₁ := {x : Option α₀ // x ≠ some (a₀ i₀)}
        have hp'_sub : ∀ (i : β) (x : Option α₀), x ∈ letterSet (p' i) → x ≠ some (a₀ i₀) := by
          intro i x hx hxeq
          subst hxeq
          by_cases hi : i = i₀
          · subst hi; simp [p'] at hx
          · simp only [p', hi, ↓reduceIte,
              letterSet_map_of_injective (Option.some_injective α₀), Set.mem_image] at hx
            rcases hx with ⟨y, hy, hy_eq⟩
            exact ha_p i₀ i hi (Option.some.inj hy_eq ▸ hy)
        let p_sub : β → FreeGroup α₁ := fun i ↦
          liftToSubtype (· ≠ some (a₀ i₀)) (p' i) fun x hx ↦
            hp'_sub i x ((mem_letterSet_iff (g := p' i)).mpr hx)
        have hp_sub_map : ∀ i : β, FreeGroup.map Subtype.val (p_sub i) = p' i :=
          fun i ↦ map_liftToSubtype (· ≠ some (a₀ i₀)) (p' i) _
        let a_sub : β → α₁ := fun i ↦
          ⟨a' i, by
            by_cases hi : i = i₀
            · subst hi; simp [a']
            · simp only [a', hi, ↓reduceIte, ne_eq, Option.some.injEq]
              exact (injective_of_private_markers ha_m ha_p).ne hi⟩
        have ha_sub_mem : ∀ i : β, a_sub i ∈ letterSet (p_sub i) := by
          intro i
          have hm := ha'_mem i
          rw [← hp_sub_map i, letterSet_map_of_injective Subtype.val_injective] at hm
          rcases hm with ⟨x, hx, hxeq⟩
          have hsub_eq : x = a_sub i := Subtype.ext hxeq
          rwa [← hsub_eq]
        have ha_sub_priv : ∀ i j : β, j ≠ i → a_sub i ∉ letterSet (p_sub j) := by
          intro i j hij hmem
          have hmem' : (a_sub i).1 ∈ letterSet (p' j) := by
            rw [← hp_sub_map j, letterSet_map_of_injective Subtype.val_injective]
            exact ⟨a_sub i, hmem, rfl⟩
          exact ha'_priv i j hij hmem'
        have hlen_sub : ∀ i : β, (p_sub i).toWord.length = (p' i).toWord.length := by
          intro i
          have htw := FreeGroup.toWord_map_of_injective Subtype.val_injective (p_sub i)
          rw [hp_sub_map i] at htw
          simpa using (congrArg List.length htw).symm
        have hsum_lt : (∑ i : β, (p_sub i).toWord.length) < N := by
          rw [← hsum]
          refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
          · rw [hlen_sub i]
            by_cases hi : i = i₀
            · subst hi; simp only [p', ↓reduceIte, FreeGroup.toWord_of, List.length_singleton]
              omega
            · simp only [p', hi, ↓reduceIte,
                FreeGroup.toWord_map_of_injective (Option.some_injective α₀), List.length_map]
              exact le_rfl
          · rw [hlen_sub i₀]
            simp only [p', ↓reduceIte, FreeGroup.toWord_of, List.length_singleton]
            omega
        have hIH : FreeForSubstitutionFreeGroup p_sub {r} :=
          ih _ hsum_lt p_sub a_sub rfl ha_sub_mem ha_sub_priv
        let r₁ : FreeGroup (Option α₀) := FreeGroup.of none * (FreeGroup.map some (p₀ i₀))⁻¹
        let r₂_sub_orig := FreeGroup.lift p_sub r
        let r₂_sub := cyclicallyReduce r₂_sub_orig
        let r₂ : FreeGroup (Option α₀) := FreeGroup.map Subtype.val r₂_sub
        have hp₀_ne : p₀ i₀ ≠ 1 := by
          intro h1
          have hm := ha_m i₀
          rw [h1, letterSet_one] at hm
          exact hm
        have hr₁_cr : FreeGroup.IsCyclicallyReduced r₁.toWord :=
          isCyclicallyReduced_of_none_mul_inv_map_some hp₀_ne
        have hr₂_cr : FreeGroup.IsCyclicallyReduced r₂.toWord := by
          rw [FreeGroup.toWord_map_of_injective Subtype.val_injective]
          exact FreeGroup.isCyclicallyReduced_map_prod_id Subtype.val_injective
            (isCyclicallyReduced_cyclicallyReduce r₂_sub_orig)
        have hlift_map : (FreeGroup.map Subtype.val).comp (FreeGroup.lift p_sub) =
            FreeGroup.lift p' := by
          ext i; simp [hp_sub_map]
        have hr₂_conj : IsConj (FreeGroup.lift p' r) r₂ := by
          have hc := MonoidHom.map_isConj (FreeGroup.map Subtype.val)
            (isConj_cyclicallyReduce r₂_sub_orig)
          rw [← MonoidHom.comp_apply, hlift_map] at hc
          exact hc
        have ha₁_mem : some (a₀ i₀) ∈ letterSet r₁ :=
          mem_letterSet_of_none_mul_inv_map_some (ha_m i₀)
        have ha₁_not : some (a₀ i₀) ∉ letterSet r₂ := by
          intro hmem
          have hmem' : some (a₀ i₀) ∈ letterSet (FreeGroup.lift p' r) :=
            letterSet_cyclicallyReduce_subset _ <| by
              have hcr' := isCyclicallyReduced_cyclicallyReduce (FreeGroup.lift p' r)
              have hc' := (isConj_cyclicallyReduce (FreeGroup.lift p' r)).symm.trans hr₂_conj
              rwa [letterSet_eq_of_isCyclicallyReduced_of_isConj hr₂_cr hcr' hc'.symm] at hmem
          rcases Set.mem_iUnion₂.mp (letterSet_lift_subset p' r hmem') with ⟨i, _, hi⟩
          exact hp'_sub i (some (a₀ i₀)) hi rfl
        have ha₂_mem : some (a₀ i₁) ∈ letterSet r₂ := by
          have ha'_eq : a' i₁ = some (a₀ i₁) := by simp [a', hi₁_ne]
          rw [← ha'_eq]
          exact @mem_letterSet_conj_of_private_markers (Option α₀) β _ _ instNT r hcr hall p' a'
            ha'_mem ha'_priv r₂ hr₂_cr hr₂_conj i₁
        have ha₂_not : some (a₀ i₁) ∉ letterSet r₁ := by
          intro hmem
          rcases letterSet_of_none_mul_inv_map_some (p₀ i₀) hmem with h0 | ⟨x, hx, hxeq⟩
          · simp at h0
          · exact ha_p i₁ i₀ hi₁_ne.symm (Option.some.inj hxeq ▸ hx)
        have hembed := twoRelator_embeds_right hr₁_cr hr₂_cr ha₁_mem ha₁_not ha₂_mem ha₂_not
          (r₂' := r₂_sub) rfl
        let he₁ := PresentedGroup.equivOfIsConjSingleton
          (isConj_cyclicallyReduce r₂_sub_orig)
        have hnc_pair : Subgroup.normalClosure ({r₁, r₂} : Set (FreeGroup (Option α₀))) =
            Subgroup.normalClosure
              (insert (FreeGroup.of none * (FreeGroup.map some (p₀ i₀))⁻¹)
                {FreeGroup.lift p' r}) := by
          apply le_antisymm
          · refine Subgroup.normalClosure_le_normal fun w hw ↦ ?_
            rcases hw with rfl | hw
            · exact Subgroup.subset_normalClosure (Set.mem_insert _ _)
            · rw [Set.mem_singleton_iff.mp hw]
              obtain ⟨c, hc⟩ := isConj_iff.mp hr₂_conj
              rw [← hc]
              exact Subgroup.normalClosure_normal.conj_mem _
                (Subgroup.subset_normalClosure (Set.mem_insert_of_mem _ rfl)) c
          · refine Subgroup.normalClosure_le_normal fun w hw ↦ ?_
            rcases Set.mem_insert_iff.mp hw with rfl | hw
            · exact Subgroup.subset_normalClosure (Set.mem_insert _ _)
            · rw [Set.mem_singleton_iff.mp hw]
              obtain ⟨c, hc⟩ := isConj_iff.mp hr₂_conj.symm
              rw [← hc]
              exact Subgroup.normalClosure_normal.conj_mem _
                (Subgroup.subset_normalClosure (Set.mem_insert_of_mem _ rfl)) c
        let e₂ := PresentedGroup.equivOfNormalClosureEq hnc_pair
        let e₃ := PresentedGroup.tietzeElimOptionEquiv (p₀ i₀) {FreeGroup.lift p' r}
        have helim_img : PresentedGroup.elimSubst (p₀ i₀) '' {FreeGroup.lift p' r} =
            {FreeGroup.lift p₀ r} := by
          rw [Set.image_singleton]
          congr 1
          have hcomp_elim : (PresentedGroup.elimSubst (p₀ i₀)).comp (FreeGroup.lift p') =
              FreeGroup.lift p₀ := by
            apply FreeGroup.ext_hom; intro i
            rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
            by_cases hi : i = i₀
            · subst hi; simp [p']
            · simp [p', hi]
          exact DFunLike.congr_fun hcomp_elim r
        have helim_img' : PresentedGroup.elimSubst (p₀ i₀) '' {FreeGroup.lift p' r} =
            FreeGroup.lift p₀ '' {r} := by
          rw [helim_img, Set.image_singleton]
        let e₄ := PresentedGroup.equivOfNormalClosureEq
          (congrArg Subgroup.normalClosure helim_img')
        have hlift_p_sub : FreeGroup.lift p_sub '' {r} = {r₂_sub_orig} := Set.image_singleton
        let e₀ := PresentedGroup.equivOfNormalClosureEq
          (congrArg Subgroup.normalClosure hlift_p_sub)
        let bigHom : PresentedGroup {r} →* PresentedGroup (FreeGroup.lift p₀ '' {r}) :=
          e₄.toMonoidHom.comp (e₃.toMonoidHom.comp (e₂.toMonoidHom.comp
            ((twoRelatorRightHom (r₁ := r₁) (r₂ := r₂) rfl).comp
              (he₁.toMonoidHom.comp (e₀.toMonoidHom.comp
                (freeForSubstFreeGroupHom p_sub {r}))))))
        have hbig_inj : Function.Injective bigHom :=
          e₄.injective.comp (e₃.injective.comp (e₂.injective.comp
            (hembed.comp (he₁.injective.comp (e₀.injective.comp
              (freeForSubstitutionFreeGroup_iff.mp hIH))))))
        have hbig_eq : bigHom = freeForSubstFreeGroupHom p₀ {r} := by
          apply PresentedGroup.ext; intro i
          change e₄ (e₃ (e₂ (twoRelatorRightHom (r₁ := r₁) (r₂ := r₂) rfl
            (he₁ (e₀ (freeForSubstFreeGroupHom p_sub {r} (PresentedGroup.of i))))))) =
            freeForSubstFreeGroupHom p₀ {r} (PresentedGroup.of i)
          rw [freeForSubstFreeGroupHom_of, PresentedGroup.equivOfNormalClosureEq_mk]
          dsimp only [he₁]
          rw [equivOfIsConjSingleton_mk, twoRelatorRightHom_mk, hp_sub_map i,
            PresentedGroup.equivOfNormalClosureEq_mk, tietzeElimOptionEquiv_mk,
            PresentedGroup.equivOfNormalClosureEq_mk, freeForSubstFreeGroupHom_of]
          by_cases hi : i = i₀
          · subst hi; simp [p']
          · simp [p', hi]
        rw [freeForSubstitutionFreeGroup_iff, ← hbig_eq]
        exact hbig_inj

/-- **Theorem 3.8 (Full-Support Case)** (L1130–1139, L1247–1305): if
every generator `i : β` appears in `cyclicallyReduce r` and `p : β → FreeGroup α` has private
markers `a : β → α`, then `p` is free for substitution into `PresentedGroup {r}`, without
requiring `[Nontrivial β]` or cyclic reduction of the pieces `p i`. -/
theorem freeForSubstitutionFreeGroup_of_private_markers_of_all_mem
    {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
    {r : FreeGroup β} (hall : ∀ i : β, i ∈ letterSet (cyclicallyReduce r))
    {p : β → FreeGroup α} {a : β → α}
    (ha_mem : ∀ i : β, a i ∈ letterSet (p i))
    (ha_priv : ∀ i j : β, j ≠ i → a i ∉ letterSet (p j)) :
    FreeForSubstitutionFreeGroup p {r} := by
  have hinj_fin : Function.Injective (fun i : β ↦
      (⟨i, (mem_letterSet_iff (g := cyclicallyReduce r)).mp (hall i)⟩ :
        {x : β // x ∈ (cyclicallyReduce r).toWord.map Prod.fst})) :=
    fun _ _ h ↦ congrArg Subtype.val h
  have hfin : Finite β := Finite.of_injective _ hinj_fin
  let instFin : Fintype β := @Fintype.ofFinite β hfin
  rw [freeForSubstitutionFreeGroup_singleton_of_isConj (isConj_cyclicallyReduce r)]
  exact @freeForSubstitutionFreeGroup_of_private_markers_of_all_mem_aux.{u, v} β instFin _
    (cyclicallyReduce r) (isCyclicallyReduced_cyclicallyReduce r) hall
    (∑ i ∈ instFin.elems, (p i).toWord.length) α _ p a rfl ha_mem ha_priv

end Papers.arxiv_2103_02995
end
