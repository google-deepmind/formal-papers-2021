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

public import Papers.arxiv_2103_02995.ChangePresentation
public import PaperLib.GroupTheory.OneRelator.Magnus

import PaperLib.GroupTheory.FreeGroup.SubgroupDevissage
import PaperLib.GroupTheory.OneRelator.Homology
import PaperLib.GroupTheory.OneRelator.MagnusHelpers
import PaperLib.GroupTheory.Pushout.Amalgamated
import Mathlib.GroupTheory.PushoutI
import TauCeti.GroupTheory.FreeGroup.Conjugacy.Basic
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced
import TauCeti.GroupTheory.PresentedGroup

/-!
# Section 3 (Part 2A): Two-Relator Embedding and Marker Persistence Lemmas

Formalizes the foundational letter-content, cyclic-reduction, two-relator embedding, and marker
persistence lemmas used in Section 3 (L1130–1305) of Gray and Ruškuc,
*On groups of units of special and one-relator inverse monoids* (`arXiv:2103.02995v2`), under
standard Lean axioms.

Downstream applications to Theorem 3.8, Theorem 3.11,
and Corollary 3.13 are formalized in
`Papers.arxiv_2103_02995.PrivateMarkers`, `Papers.arxiv_2103_02995.FreeSplitSubst`,
`Papers.arxiv_2103_02995.OmittedMarkers`, and `Papers.arxiv_2103_02995.PosetMarkers`.

## Main declarations

- `letterSet`, `cyclicallyReduce`: alphabet content and canonical cyclically reduced conjugate of
  a reduced word in `FreeGroup α`, together with power, conjugation, and single-occurrence
  persistence lemmas.
- `twoRelatorLeftHom`, `twoRelatorRightHom`, `twoRelator_embeds_left`, `twoRelator_embeds_right`,
  `twoRelator_embeds`: natural embeddings of `Gp⟨A \ {a₂} | r₁ = 1⟩` and `Gp⟨A \ {a₁} | r₂ = 1⟩`
  into `Gp⟨A | r₁ = 1, r₂ = 1⟩` when cyclically reduced relators `r₁, r₂` carry private letters.
- `mem_letterSet_conj_of_private_markers`,
  `mem_letterSet_cyclicallyReduce_lift_of_private_markers`,
  `mem_letterSet_conj_of_private_markers_cyclicallyReduce`,
  `mem_letterSet_lift_of_private_markers`, `lettersappear_single_letter_counterexample`:
  persistence of private marker letters in reduced and cyclically reduced forms of
  `r(p₁, …, pₙ)` and the single-generator boundary counterexample.

## Source correspondence

- Lemma 3.9 (`main.tex` L1147–1166).
- Lemma 3.10 (L1170–1245).

## Formalization notes

- In Lemma 3.10 (L1170–1186), when `|X| = 1` (`r = x₁`) and `p₁` is
  not cyclically reduced (`p₁ = b a b⁻¹` with private letter `a₁ = b`), the cyclic reduction `a`
  of `r(p₁)` omits `b` (`lettersappear_single_letter_counterexample`). The claim holds
  unconditionally whenever `|X| ≥ 2` (`Nontrivial β`) and for all `X` when `aᵢ` occurs in the
  cyclic reduction of `pᵢ` (`mem_letterSet_conj_of_private_markers_cyclicallyReduce`).
-/

public section

namespace Papers.arxiv_2103_02995

universe u v w

/-! ## 1. Letter Content and Cyclic Reduction (L1130–1139) -/

/-- Set of alphabet letters occurring in the reduced word of `g : FreeGroup α`. -/
def letterSet {α : Type u} [DecidableEq α] (g : FreeGroup α) : Set α :=
  {a : α | a ∈ g.toWord.map Prod.fst}

/-- Definitional unfolding of `letterSet`. -/
theorem letterSet_def {α : Type u} [DecidableEq α] (g : FreeGroup α) :
    letterSet g = {a : α | a ∈ g.toWord.map Prod.fst} := by
  rfl

@[simp] theorem mem_letterSet_iff {α : Type u} [DecidableEq α] {g : FreeGroup α} {a : α} :
    a ∈ letterSet g ↔ a ∈ g.toWord.map Prod.fst := by
  rfl

@[simp] theorem letterSet_one {α : Type u} [DecidableEq α] :
    letterSet (1 : FreeGroup α) = ∅ := by
  ext a; simp

@[simp] theorem letterSet_eq_empty_iff {α : Type u} [DecidableEq α] {g : FreeGroup α} :
    letterSet g = ∅ ↔ g = 1 := by
  rw [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ ?_, fun hg a ↦ by simp [hg]⟩
  apply FreeGroup.toWord_injective
  rw [FreeGroup.toWord_one]
  cases hw : g.toWord with
  | nil => rfl
  | cons hd tl => exact (h hd.1 (by simp [hw])).elim

@[simp] theorem letterSet_of {α : Type u} [DecidableEq α] (a : α) :
    letterSet (FreeGroup.of a) = {a} := by
  ext x; simp [FreeGroup.toWord_of]

private lemma map_fst_invRev {α : Type u} (L : List (α × Bool)) :
    (FreeGroup.invRev L).map Prod.fst = (L.map Prod.fst).reverse := by
  simp [FreeGroup.invRev]

@[simp] theorem letterSet_inv {α : Type u} [DecidableEq α] (g : FreeGroup α) :
    letterSet g⁻¹ = letterSet g := by
  ext a
  simp [FreeGroup.toWord_inv, map_fst_invRev]

/-- The letter content of a product is contained in the union of the letter contents. -/
theorem letterSet_mul_subset {α : Type u} [DecidableEq α] (g h : FreeGroup α) :
    letterSet (g * h) ⊆ letterSet g ∪ letterSet h := by
  intro a ha
  have hsub := (FreeGroup.toWord_mul_sublist g h).map Prod.fst
  have hmem := hsub.subset ha
  rwa [List.map_append, List.mem_append] at hmem

/-- Letter content of a substituted word `FreeGroup.lift p w`. -/
theorem letterSet_lift_subset {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
    (p : β → FreeGroup α) (w : FreeGroup β) :
    letterSet (FreeGroup.lift p w) ⊆ ⋃ i ∈ letterSet w, letterSet (p i) := by
  have haux : ∀ L : List (β × Bool),
      letterSet (FreeGroup.lift p (FreeGroup.mk L)) ⊆
        ⋃ i ∈ L.map Prod.fst, letterSet (p i) := by
    intro L
    induction L with
    | nil =>
      rw [← FreeGroup.one_eq_mk, map_one, letterSet_one]
      exact Set.empty_subset _
    | cons hd tl ih =>
      have hcons : FreeGroup.mk (hd :: tl) = FreeGroup.mk [hd] * FreeGroup.mk tl := by
        rw [FreeGroup.mul_mk, List.singleton_append]
      rw [hcons, map_mul]
      intro a ha
      rcases letterSet_mul_subset _ _ ha with ha₁ | ha₂
      · rcases hd with ⟨i, b⟩
        have hhd : FreeGroup.lift p (FreeGroup.mk [(i, b)]) = cond b (p i) (p i)⁻¹ := by
          cases b <;> simp
        rw [hhd] at ha₁
        have ha₁' : a ∈ letterSet (p i) := by
          cases b
          · simpa only [Bool.cond_false, letterSet_inv] using ha₁
          · simpa only [Bool.cond_true] using ha₁
        exact Set.mem_iUnion₂.mpr ⟨i, List.mem_cons_self, ha₁'⟩
      · rcases Set.mem_iUnion₂.mp (ih ha₂) with ⟨i, hi, hai⟩
        exact Set.mem_iUnion₂.mpr ⟨i, List.mem_cons_of_mem _ hi, hai⟩
  simpa only [FreeGroup.mk_toWord, mem_letterSet_iff] using haux w.toWord

private lemma toWord_pow_eq_reduce_replicate {α : Type u} [DecidableEq α] (g : FreeGroup α) :
    ∀ n : ℕ, (g ^ n).toWord = FreeGroup.reduce (List.replicate n g.toWord).flatten
  | 0 => by simp
  | n + 1 => by
    have hmk : g ^ (n + 1) = FreeGroup.mk ((List.replicate (n + 1) g.toWord).flatten) := by
      induction n with
      | zero => simp [FreeGroup.mk_toWord]
      | succ k ih =>
        rw [pow_succ', List.replicate_succ, List.flatten_cons, ← FreeGroup.mul_mk,
          FreeGroup.mk_toWord, ← ih]
    rw [hmk, FreeGroup.toWord_mk]

/-- Nonzero natural powers preserve `letterSet`. -/
theorem letterSet_pow_eq {α : Type u} [DecidableEq α] {g : FreeGroup α} {n : ℕ} (hn : n ≠ 0) :
    letterSet (g ^ n) = letterSet g := by
  ext a
  simp only [mem_letterSet_iff, toWord_pow_eq_reduce_replicate,
    FreeGroup.reduceCyclically.reduce_flatten_replicate FreeGroup.isReduced_toWord n,
    ite_eq_right_iff.mpr (fun h0 ↦ (hn h0).elim)]
  have hconj := congrArg (List.map Prod.fst)
    (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically g.toWord)
  rw [← hconj]
  simp [List.map_append, List.map_flatten, hn]

/-- Nonzero integer powers preserve `letterSet`. -/
theorem letterSet_zpow_eq {α : Type u} [DecidableEq α] {g : FreeGroup α} {n : ℤ} (hn : n ≠ 0) :
    letterSet (g ^ n) = letterSet g := by
  cases n with
  | ofNat k =>
    have hk : k ≠ 0 := fun hk0 ↦ hn (by simp [hk0])
    simpa using letterSet_pow_eq (g := g) hk
  | negSucc k =>
    rw [zpow_negSucc, letterSet_inv]
    exact letterSet_pow_eq (Nat.succ_ne_zero k)

/-- Canonical cyclically reduced conjugate `FreeGroup.mk (FreeGroup.reduceCyclically g.toWord)` of
`g : FreeGroup α`. -/
def cyclicallyReduce {α : Type u} [DecidableEq α] (g : FreeGroup α) : FreeGroup α :=
  FreeGroup.mk (FreeGroup.reduceCyclically g.toWord)

/-- Definitional unfolding of `cyclicallyReduce`. -/
theorem cyclicallyReduce_def {α : Type u} [DecidableEq α] (g : FreeGroup α) :
    cyclicallyReduce g = FreeGroup.mk (FreeGroup.reduceCyclically g.toWord) := by
  rfl

@[simp] theorem toWord_cyclicallyReduce {α : Type u} [DecidableEq α] (g : FreeGroup α) :
    (cyclicallyReduce g).toWord = FreeGroup.reduceCyclically g.toWord := by
  rw [cyclicallyReduce_def, FreeGroup.toWord_mk]
  exact (FreeGroup.reduceCyclically.isCyclicallyReduced
    (L := g.toWord) FreeGroup.isReduced_toWord).isReduced.reduce_eq

/-- `cyclicallyReduce g` has cyclically reduced normal word. -/
theorem isCyclicallyReduced_cyclicallyReduce {α : Type u} [DecidableEq α] (g : FreeGroup α) :
    FreeGroup.IsCyclicallyReduced (cyclicallyReduce g).toWord := by
  rw [toWord_cyclicallyReduce]
  exact FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord

/-- `g` is conjugate to `cyclicallyReduce g`. -/
theorem isConj_cyclicallyReduce {α : Type u} [DecidableEq α] (g : FreeGroup α) :
    IsConj g (cyclicallyReduce g) := by
  simpa only [cyclicallyReduce_def, FreeGroup.mk_toWord] using
    FreeGroup.isConj_mk_reduceCyclically g.toWord

/-- If `g.toWord` is already cyclically reduced, `cyclicallyReduce g = g`. -/
theorem cyclicallyReduce_eq_self {α : Type u} [DecidableEq α] {g : FreeGroup α}
    (hcr : FreeGroup.IsCyclicallyReduced g.toWord) :
    cyclicallyReduce g = g := by
  apply FreeGroup.toWord_injective
  rw [toWord_cyclicallyReduce]
  have hconj := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically g.toWord
  by_cases hc : FreeGroup.reduceCyclically.conjugator g.toWord = []
  · simpa [hc] using hconj
  · exfalso
    exact FreeGroup.not_isCyclicallyReduced_append_append_invRev hc
      (FreeGroup.reduceCyclically g.toWord) (hconj.symm ▸ hcr)

/-- Cyclic reduction can only remove letters from `letterSet g`. -/
theorem letterSet_cyclicallyReduce_subset {α : Type u} [DecidableEq α] (g : FreeGroup α) :
    letterSet (cyclicallyReduce g) ⊆ letterSet g := by
  intro a ha
  rw [mem_letterSet_iff, toWord_cyclicallyReduce] at ha
  have hconj := congrArg (List.map Prod.fst)
    (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically g.toWord)
  rw [mem_letterSet_iff, ← hconj, List.map_append, List.map_append]
  exact List.mem_append_left _ (List.mem_append_right _ ha)

/-- Any two cyclically reduced conjugates in `FreeGroup α` have identical `letterSet`. -/
theorem letterSet_eq_of_isCyclicallyReduced_of_isConj {α : Type u} [DecidableEq α]
    {c₁ c₂ : FreeGroup α} (hc₁ : FreeGroup.IsCyclicallyReduced c₁.toWord)
    (hc₂ : FreeGroup.IsCyclicallyReduced c₂.toWord) (hconj : IsConj c₁ c₂) :
    letterSet c₁ = letterSet c₂ := by
  have hrot : c₁.toWord ~r c₂.toWord :=
    (FreeGroup.isConj_mk_iff_isRotated hc₁ hc₂).mp
      (by simpa only [FreeGroup.mk_toWord] using hconj)
  ext a
  simp only [mem_letterSet_iff]
  exact (hrot.map Prod.fst).mem_iff

/-- Any letter occurring precisely once in `g.toWord` survives in `cyclicallyReduce g`. -/
theorem mem_letterSet_cyclicallyReduce_of_count_eq_one {α : Type u} [DecidableEq α]
    {g : FreeGroup α} {a : α} (hc : (g.toWord.map Prod.fst).count a = 1) :
    a ∈ letterSet (cyclicallyReduce g) := by
  rw [mem_letterSet_iff, toWord_cyclicallyReduce]
  have hconj := congrArg (fun L : List (α × Bool) ↦ (L.map Prod.fst).count a)
    (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically g.toWord)
  rw [hc, List.map_append, List.map_append, List.count_append, List.count_append,
    map_fst_invRev, List.count_reverse] at hconj
  have hpos : 0 < ((FreeGroup.reduceCyclically g.toWord).map Prod.fst).count a := by omega
  exact List.count_pos_iff.mp hpos

private lemma letterSet_map_of_injective {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (g : FreeGroup α) :
    letterSet (FreeGroup.map f g) = f '' letterSet g := by
  ext b
  simp [mem_letterSet_iff, FreeGroup.toWord_map_of_injective hf]

private lemma letterSet_cyclicallyReduce_map_of_injective {α : Type u} {β : Type v}
    [DecidableEq α] [DecidableEq β] {f : α → β} (hf : Function.Injective f) (g : FreeGroup α) :
    letterSet (cyclicallyReduce (FreeGroup.map f g)) = f '' letterSet (cyclicallyReduce g) := by
  have hcr₁ := isCyclicallyReduced_cyclicallyReduce (FreeGroup.map f g)
  have hcr₂ : FreeGroup.IsCyclicallyReduced (FreeGroup.map f (cyclicallyReduce g)).toWord := by
    rw [FreeGroup.toWord_map_of_injective hf]
    exact FreeGroup.isCyclicallyReduced_map_prod_id hf (isCyclicallyReduced_cyclicallyReduce g)
  have hconj : IsConj (cyclicallyReduce (FreeGroup.map f g))
      (FreeGroup.map f (cyclicallyReduce g)) :=
    (isConj_cyclicallyReduce (FreeGroup.map f g)).symm.trans
      (MonoidHom.map_isConj (FreeGroup.map f) (isConj_cyclicallyReduce g))
  rw [letterSet_eq_of_isCyclicallyReduced_of_isConj hcr₁ hcr₂ hconj,
    letterSet_map_of_injective hf]

private def liftListToSubtype {α : Type u} (P : α → Prop) :
    ∀ L : List (α × Bool), (∀ p ∈ L, P p.1) → List ({a : α // P a} × Bool)
  | [], _ => []
  | (a, b) :: tl, hL =>
    (⟨a, hL (a, b) List.mem_cons_self⟩, b) ::
      liftListToSubtype P tl fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)

private lemma map_liftListToSubtype {α : Type u} (P : α → Prop) :
    ∀ (L : List (α × Bool)) (hL : ∀ p ∈ L, P p.1),
      (liftListToSubtype P L hL).map (fun x ↦ (x.1.1, x.2)) = L
  | [], _ => rfl
  | (a, b) :: tl, hL => by
    simp [liftListToSubtype, map_liftListToSubtype P tl]

private def liftToLetterSubtype {α : Type u} [DecidableEq α] (P : α → Prop)
    (g : FreeGroup α) (hg : ∀ a ∈ letterSet g, P a) : FreeGroup {a : α // P a} :=
  FreeGroup.mk (liftListToSubtype P g.toWord fun p hp ↦
    hg p.1 (List.mem_map_of_mem (f := Prod.fst) hp))

private lemma map_liftToLetterSubtype {α : Type u} [DecidableEq α] (P : α → Prop)
    (g : FreeGroup α) (hg : ∀ a ∈ letterSet g, P a) :
    FreeGroup.map Subtype.val (liftToLetterSubtype P g hg) = g := by
  rw [liftToLetterSubtype, FreeGroup.map.mk, map_liftListToSubtype, FreeGroup.mk_toWord]

/-! ## 2. Embedding One-Relator Factors into Two-Relator Presentations
(Lemma 3.9, L1147–1166) -/

/-- Natural homomorphism `PresentedGroup {r₁'} →* PresentedGroup {r₁, r₂}` induced by the
inclusion `{a : α // a ≠ a₂} → α`. -/
def twoRelatorLeftHom {α : Type u} {a₂ : α} {r₁ r₂ : FreeGroup α}
    {r₁' : FreeGroup {a : α // a ≠ a₂}} (hr₁' : FreeGroup.map Subtype.val r₁' = r₁) :
    PresentedGroup ({r₁'} : Set (FreeGroup {a : α // a ≠ a₂})) →*
      PresentedGroup ({r₁, r₂} : Set (FreeGroup α)) :=
  PresentedGroup.toGroup (f := fun x ↦ PresentedGroup.of x.1) fun r hr ↦ by
    rw [Set.mem_singleton_iff] at hr
    subst hr
    have hcomm : FreeGroup.lift (fun x : {a : α // a ≠ a₂} ↦
        (PresentedGroup.of x.1 : PresentedGroup ({r₁, r₂} : Set (FreeGroup α)))) =
        (PresentedGroup.mk ({r₁, r₂} : Set (FreeGroup α))).comp (FreeGroup.map Subtype.val) := by
      ext x; rfl
    rw [hcomm, MonoidHom.comp_apply, hr₁']
    exact PresentedGroup.one_of_mem (Set.mem_insert r₁ {r₂})

/-- Definitional unfolding of `twoRelatorLeftHom`. -/
theorem twoRelatorLeftHom_def {α : Type u} {a₂ : α} {r₁ r₂ : FreeGroup α}
    {r₁' : FreeGroup {a : α // a ≠ a₂}} (hr₁' : FreeGroup.map Subtype.val r₁' = r₁) :
    twoRelatorLeftHom (r₂ := r₂) hr₁' =
      PresentedGroup.toGroup (f := fun x ↦ PresentedGroup.of x.1) fun r hr ↦ by
        rw [Set.mem_singleton_iff] at hr
        subst hr
        have hcomm : FreeGroup.lift (fun x : {a : α // a ≠ a₂} ↦
            (PresentedGroup.of x.1 : PresentedGroup ({r₁, r₂} : Set (FreeGroup α)))) =
            (PresentedGroup.mk ({r₁, r₂} : Set (FreeGroup α))).comp
              (FreeGroup.map Subtype.val) := by
          ext x; rfl
        rw [hcomm, MonoidHom.comp_apply, hr₁']
        exact PresentedGroup.one_of_mem (Set.mem_insert r₁ {r₂}) := by
  rfl

@[simp] theorem twoRelatorLeftHom_of {α : Type u} {a₂ : α} {r₁ r₂ : FreeGroup α}
    {r₁' : FreeGroup {a : α // a ≠ a₂}} (hr₁' : FreeGroup.map Subtype.val r₁' = r₁)
    (x : {a : α // a ≠ a₂}) :
    twoRelatorLeftHom (r₂ := r₂) hr₁' (PresentedGroup.of x) = PresentedGroup.of x.1 := by
  exact PresentedGroup.toGroup.of _

@[simp] theorem twoRelatorLeftHom_mk {α : Type u} {a₂ : α} {r₁ r₂ : FreeGroup α}
    {r₁' : FreeGroup {a : α // a ≠ a₂}} (hr₁' : FreeGroup.map Subtype.val r₁' = r₁)
    (w : FreeGroup {a : α // a ≠ a₂}) :
    twoRelatorLeftHom (r₂ := r₂) hr₁' (PresentedGroup.mk _ w) =
      PresentedGroup.mk _ (FreeGroup.map Subtype.val w) := by
  rw [twoRelatorLeftHom_def, PresentedGroup.toGroup_mk]
  have hcomm : FreeGroup.lift (fun x : {a : α // a ≠ a₂} ↦
      (PresentedGroup.of x.1 : PresentedGroup ({r₁, r₂} : Set (FreeGroup α)))) =
      (PresentedGroup.mk ({r₁, r₂} : Set (FreeGroup α))).comp (FreeGroup.map Subtype.val) := by
    ext x; rfl
  rw [hcomm, MonoidHom.comp_apply]

/-- Natural homomorphism `PresentedGroup {r₂'} →* PresentedGroup {r₁, r₂}` induced by the
inclusion `{a : α // a ≠ a₁} → α`. -/
def twoRelatorRightHom {α : Type u} {a₁ : α} {r₁ r₂ : FreeGroup α}
    {r₂' : FreeGroup {a : α // a ≠ a₁}} (hr₂' : FreeGroup.map Subtype.val r₂' = r₂) :
    PresentedGroup ({r₂'} : Set (FreeGroup {a : α // a ≠ a₁})) →*
      PresentedGroup ({r₁, r₂} : Set (FreeGroup α)) :=
  PresentedGroup.toGroup (f := fun x ↦ PresentedGroup.of x.1) fun r hr ↦ by
    rw [Set.mem_singleton_iff] at hr
    subst hr
    have hcomm : FreeGroup.lift (fun x : {a : α // a ≠ a₁} ↦
        (PresentedGroup.of x.1 : PresentedGroup ({r₁, r₂} : Set (FreeGroup α)))) =
        (PresentedGroup.mk ({r₁, r₂} : Set (FreeGroup α))).comp (FreeGroup.map Subtype.val) := by
      ext x; rfl
    rw [hcomm, MonoidHom.comp_apply, hr₂']
    exact PresentedGroup.one_of_mem (Set.mem_insert_of_mem r₁ (Set.mem_singleton r₂))

/-- Definitional unfolding of `twoRelatorRightHom`. -/
theorem twoRelatorRightHom_def {α : Type u} {a₁ : α} {r₁ r₂ : FreeGroup α}
    {r₂' : FreeGroup {a : α // a ≠ a₁}} (hr₂' : FreeGroup.map Subtype.val r₂' = r₂) :
    twoRelatorRightHom (r₁ := r₁) hr₂' =
      PresentedGroup.toGroup (f := fun x ↦ PresentedGroup.of x.1) fun r hr ↦ by
        rw [Set.mem_singleton_iff] at hr
        subst hr
        have hcomm : FreeGroup.lift (fun x : {a : α // a ≠ a₁} ↦
            (PresentedGroup.of x.1 : PresentedGroup ({r₁, r₂} : Set (FreeGroup α)))) =
            (PresentedGroup.mk ({r₁, r₂} : Set (FreeGroup α))).comp
              (FreeGroup.map Subtype.val) := by
          ext x; rfl
        rw [hcomm, MonoidHom.comp_apply, hr₂']
        exact PresentedGroup.one_of_mem (Set.mem_insert_of_mem r₁ (Set.mem_singleton r₂)) := by
  rfl

@[simp] theorem twoRelatorRightHom_of {α : Type u} {a₁ : α} {r₁ r₂ : FreeGroup α}
    {r₂' : FreeGroup {a : α // a ≠ a₁}} (hr₂' : FreeGroup.map Subtype.val r₂' = r₂)
    (x : {a : α // a ≠ a₁}) :
    twoRelatorRightHom (r₁ := r₁) hr₂' (PresentedGroup.of x) = PresentedGroup.of x.1 := by
  exact PresentedGroup.toGroup.of _

@[simp] theorem twoRelatorRightHom_mk {α : Type u} {a₁ : α} {r₁ r₂ : FreeGroup α}
    {r₂' : FreeGroup {a : α // a ≠ a₁}} (hr₂' : FreeGroup.map Subtype.val r₂' = r₂)
    (w : FreeGroup {a : α // a ≠ a₁}) :
    twoRelatorRightHom (r₁ := r₁) hr₂' (PresentedGroup.mk _ w) =
      PresentedGroup.mk _ (FreeGroup.map Subtype.val w) := by
  rw [twoRelatorRightHom_def, PresentedGroup.toGroup_mk]
  have hcomm : FreeGroup.lift (fun x : {a : α // a ≠ a₁} ↦
      (PresentedGroup.of x.1 : PresentedGroup ({r₁, r₂} : Set (FreeGroup α)))) =
      (PresentedGroup.mk ({r₁, r₂} : Set (FreeGroup α))).comp (FreeGroup.map Subtype.val) := by
    ext x; rfl
  rw [hcomm, MonoidHom.comp_apply]

private lemma isCyclicallyReduced_of_map_injective {α β : Type*} {f : α → β}
    (_hf : Function.Injective f) {L : List (α × Bool)} (hred : FreeGroup.IsReduced L)
    (hcr : FreeGroup.IsCyclicallyReduced (L.map (Prod.map f id))) :
    FreeGroup.IsCyclicallyReduced L := by
  rw [FreeGroup.isCyclicallyReduced_iff] at hcr ⊢
  refine ⟨hred, fun x hx y hy hxy ↦ ?_⟩
  have hx' : Prod.map f id x ∈ (L.map (Prod.map f id)).getLast? := by
    rw [List.getLast?_map]
    rw [Option.mem_def] at hx ⊢
    rw [hx]; rfl
  have hy' : Prod.map f id y ∈ (L.map (Prod.map f id)).head? := by
    rw [List.head?_map]
    rw [Option.mem_def] at hy ⊢
    rw [hy]; rfl
  exact hcr.2 _ hx' _ hy' (congrArg f hxy)

/-- If `r₁, r₂ : FreeGroup α` are cyclically reduced with private letters
`a₁ ∈ letterSet r₁ \ letterSet r₂` and `a₂ ∈ letterSet r₂ \ letterSet r₁`, then
`PresentedGroup {r₁'}` embeds naturally into `PresentedGroup {r₁, r₂}`. -/
theorem twoRelator_embeds_left {α : Type u} [DecidableEq α] {r₁ r₂ : FreeGroup α}
    (hcr₁ : FreeGroup.IsCyclicallyReduced r₁.toWord)
    (hcr₂ : FreeGroup.IsCyclicallyReduced r₂.toWord)
    {a₁ a₂ : α} (ha₁_mem : a₁ ∈ letterSet r₁) (ha₁_not : a₁ ∉ letterSet r₂)
    (ha₂_mem : a₂ ∈ letterSet r₂) (ha₂_not : a₂ ∉ letterSet r₁)
    {r₁' : FreeGroup {a : α // a ≠ a₂}} (hr₁' : FreeGroup.map Subtype.val r₁' = r₁) :
    Function.Injective (twoRelatorLeftHom (r₂ := r₂) hr₁') := by
  let r₂' : FreeGroup {a : α // a ≠ a₁} :=
    liftToLetterSubtype (· ≠ a₁) r₂ fun a ha h ↦ ha₁_not (h ▸ ha)
  have hr₂' : FreeGroup.map Subtype.val r₂' = r₂ :=
    map_liftToLetterSubtype (· ≠ a₁) r₂ _
  have ha₁₂ : a₁ ≠ a₂ := fun h ↦ ha₂_not (h ▸ ha₁_mem)
  have hr₁_word : r₁.toWord = r₁'.toWord.map (Prod.map Subtype.val id) := by
    rw [← hr₁', FreeGroup.toWord_map_of_injective Subtype.val_injective]
  have hr₂_word : r₂.toWord = r₂'.toWord.map (Prod.map Subtype.val id) := by
    rw [← hr₂', FreeGroup.toWord_map_of_injective Subtype.val_injective]
  have hcr₁' : FreeGroup.IsCyclicallyReduced r₁'.toWord :=
    isCyclicallyReduced_of_map_injective Subtype.val_injective FreeGroup.isReduced_toWord
      (hr₁_word ▸ hcr₁)
  have hcr₂' : FreeGroup.IsCyclicallyReduced r₂'.toWord :=
    isCyclicallyReduced_of_map_injective Subtype.val_injective FreeGroup.isReduced_toWord
      (hr₂_word ▸ hcr₂)
  have ha₁_mem' : (⟨a₁, ha₁₂⟩ : {a : α // a ≠ a₂}) ∈ r₁'.toWord.map Prod.fst := by
    rw [mem_letterSet_iff, hr₁_word, List.map_map] at ha₁_mem
    rcases List.mem_map.mp ha₁_mem with ⟨⟨⟨x, hx⟩, b⟩, hmem, hfst⟩
    dsimp at hfst; subst hfst
    exact List.mem_map.mpr ⟨(⟨x, hx⟩, b), hmem, rfl⟩
  have ha₂_mem' : (⟨a₂, ha₁₂.symm⟩ : {a : α // a ≠ a₁}) ∈ r₂'.toWord.map Prod.fst := by
    rw [mem_letterSet_iff, hr₂_word, List.map_map] at ha₂_mem
    rcases List.mem_map.mp ha₂_mem with ⟨⟨⟨x, hx⟩, b⟩, hmem, hfst⟩
    dsimp at hfst; subst hfst
    exact List.mem_map.mpr ⟨(⟨x, hx⟩, b), hmem, rfl⟩
  let H := FreeGroup {a : α // a ≠ a₁ ∧ a ≠ a₂}
  let G₁ := PresentedGroup ({r₁'} : Set (FreeGroup {a : α // a ≠ a₂}))
  let G₂ := PresentedGroup ({r₂'} : Set (FreeGroup {a : α // a ≠ a₁}))
  let e₁ : {a : α // a ≠ a₁ ∧ a ≠ a₂} ≃ {x : {a : α // a ≠ a₂} // x ≠ ⟨a₁, ha₁₂⟩} :=
    { toFun := fun a ↦ ⟨⟨a.1, a.2.2⟩, fun h ↦ a.2.1 (congrArg Subtype.val h)⟩
      invFun := fun x ↦ ⟨x.1.1, fun h ↦ x.2 (Subtype.ext h), x.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e₂ : {a : α // a ≠ a₁ ∧ a ≠ a₂} ≃ {x : {a : α // a ≠ a₁} // x ≠ ⟨a₂, ha₁₂.symm⟩} :=
    { toFun := fun a ↦ ⟨⟨a.1, a.2.1⟩, fun h ↦ a.2.2 (congrArg Subtype.val h)⟩
      invFun := fun x ↦ ⟨x.1.1, x.1.2, fun h ↦ x.2 (Subtype.ext h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let i₁ : H →* G₁ := FreeGroup.lift fun a ↦ PresentedGroup.of ⟨a.1, a.2.2⟩
  let i₂ : H →* G₂ := FreeGroup.lift fun a ↦ PresentedGroup.of ⟨a.1, a.2.1⟩
  have hi₁ : Function.Injective i₁ := by
    have hmag := PresentedGroup.magnus_freiheitssatz hcr₁' ha₁_mem'
    have hcomp : i₁ = (FreeGroup.lift fun x : {x : {a : α // a ≠ a₂} // x ≠ ⟨a₁, ha₁₂⟩} ↦
        (PresentedGroup.of x.1 : G₁)).comp (FreeGroup.freeGroupCongr e₁).toMonoidHom := by
      ext a; simp [i₁, e₁]
    rw [hcomp]
    exact hmag.comp (FreeGroup.freeGroupCongr e₁).injective
  have hi₂ : Function.Injective i₂ := by
    have hmag := PresentedGroup.magnus_freiheitssatz hcr₂' ha₂_mem'
    have hcomp : i₂ = (FreeGroup.lift fun x : {x : {a : α // a ≠ a₁} // x ≠ ⟨a₂, ha₁₂.symm⟩} ↦
        (PresentedGroup.of x.1 : G₂)).comp (FreeGroup.freeGroupCongr e₂).toMonoidHom := by
      ext a; simp [i₂, e₂]
    rw [hcomp]
    exact hmag.comp (FreeGroup.freeGroupCongr e₂).injective
  let N := Group.amalgamationRel i₁ i₂
  let ofLeft := (QuotientGroup.mk' N).comp Monoid.Coprod.inl
  let ofRight := (QuotientGroup.mk' N).comp Monoid.Coprod.inr
  have hsq := Group.isPushoutSquare_quotient_amalgamationRel.{u} i₁ i₂
  have hofLeft_inj : Function.Injective ofLeft := hsq.injective_left hi₁ hi₂
  have hcomm_sq :=
    (MonoidHom.isCommutingSquare_iff_forall i₁ i₂ ofLeft ofRight).mp hsq.1
  let f : α → _ := fun a ↦
    if ha₂ : a = a₂ then
      ofRight (PresentedGroup.of ⟨a, ha₂ ▸ ha₁₂.symm⟩)
    else
      ofLeft (PresentedGroup.of ⟨a, ha₂⟩)
  have hf_left : ∀ x : {a : α // a ≠ a₂}, f x.1 = ofLeft (PresentedGroup.of x) := by
    intro ⟨a, ha₂⟩; simp [f, ha₂]
  have hf_right : ∀ x : {a : α // a ≠ a₁}, f x.1 = ofRight (PresentedGroup.of x) := by
    intro ⟨a, ha₁⟩
    by_cases ha₂ : a = a₂
    · subst ha₂; simp [f]
    · have hfn : f a = ofLeft (PresentedGroup.of ⟨a, ha₂⟩) := by simp [f, ha₂]
      rw [hfn]
      have hmid := hcomm_sq (FreeGroup.of ⟨a, ha₁, ha₂⟩)
      have hi₁_of : i₁ (FreeGroup.of ⟨a, ha₁, ha₂⟩) = PresentedGroup.of ⟨a, ha₂⟩ :=
        FreeGroup.lift_apply_of
      have hi₂_of : i₂ (FreeGroup.of ⟨a, ha₁, ha₂⟩) = PresentedGroup.of ⟨a, ha₁⟩ :=
        FreeGroup.lift_apply_of
      rwa [hi₁_of, hi₂_of] at hmid
  have hrels : ∀ r ∈ ({r₁, r₂} : Set (FreeGroup α)), FreeGroup.lift f r = 1 := by
    intro r hr
    rcases hr with hr₁_eq | hr₂_eq
    · rw [hr₁_eq, ← hr₁']
      have hc : (FreeGroup.lift f).comp (FreeGroup.map Subtype.val) =
          ofLeft.comp (PresentedGroup.mk {r₁'}) := by
        ext x; simp [hf_left x, PresentedGroup.of]
      calc FreeGroup.lift f (FreeGroup.map Subtype.val r₁')
          = ((FreeGroup.lift f).comp (FreeGroup.map Subtype.val)) r₁' := rfl
        _ = ofLeft (PresentedGroup.mk {r₁'} r₁') := by rw [hc, MonoidHom.comp_apply]
        _ = 1 := by rw [PresentedGroup.one_of_mem rfl, map_one]
    · rw [Set.mem_singleton_iff.mp hr₂_eq, ← hr₂']
      have hc : (FreeGroup.lift f).comp (FreeGroup.map Subtype.val) =
          ofRight.comp (PresentedGroup.mk {r₂'}) := by
        ext x; simp [hf_right x, PresentedGroup.of]
      calc FreeGroup.lift f (FreeGroup.map Subtype.val r₂')
          = ((FreeGroup.lift f).comp (FreeGroup.map Subtype.val)) r₂' := rfl
        _ = ofRight (PresentedGroup.mk {r₂'} r₂') := by rw [hc, MonoidHom.comp_apply]
        _ = 1 := by rw [PresentedGroup.one_of_mem rfl, map_one]
  let Ψ := PresentedGroup.toGroup hrels
  have hcomp : Ψ.comp (twoRelatorLeftHom (r₂ := r₂) hr₁') = ofLeft := by
    apply PresentedGroup.ext
    intro x
    change Ψ (twoRelatorLeftHom (r₂ := r₂) hr₁' (PresentedGroup.of x)) =
      ofLeft (PresentedGroup.of x)
    rw [twoRelatorLeftHom_of, PresentedGroup.toGroup.of, hf_left x]
  exact Function.Injective.of_comp (f := Ψ) (by rwa [← MonoidHom.coe_comp, hcomp])

/-- If `r₁, r₂ : FreeGroup α` are cyclically reduced with private letters
`a₁ ∈ letterSet r₁ \ letterSet r₂` and `a₂ ∈ letterSet r₂ \ letterSet r₁`, then
`PresentedGroup {r₂'}` embeds naturally into `PresentedGroup {r₁, r₂}`. -/
theorem twoRelator_embeds_right {α : Type u} [DecidableEq α] {r₁ r₂ : FreeGroup α}
    (hcr₁ : FreeGroup.IsCyclicallyReduced r₁.toWord)
    (hcr₂ : FreeGroup.IsCyclicallyReduced r₂.toWord)
    {a₁ a₂ : α} (ha₁_mem : a₁ ∈ letterSet r₁) (ha₁_not : a₁ ∉ letterSet r₂)
    (ha₂_mem : a₂ ∈ letterSet r₂) (ha₂_not : a₂ ∉ letterSet r₁)
    {r₂' : FreeGroup {a : α // a ≠ a₁}} (hr₂' : FreeGroup.map Subtype.val r₂' = r₂) :
    Function.Injective (twoRelatorRightHom (r₁ := r₁) hr₂') := by
  have hswap : ({r₂, r₁} : Set (FreeGroup α)) = {r₁, r₂} := Set.pair_comm r₂ r₁
  let e : PresentedGroup ({r₂, r₁} : Set (FreeGroup α)) ≃*
      PresentedGroup ({r₁, r₂} : Set (FreeGroup α)) :=
    PresentedGroup.equivOfNormalClosureEq (by rw [hswap])
  have hleft := twoRelator_embeds_left hcr₂ hcr₁ ha₂_mem ha₂_not ha₁_mem ha₁_not hr₂'
  have hcomp : twoRelatorRightHom (r₁ := r₁) hr₂' =
      e.toMonoidHom.comp (twoRelatorLeftHom (r₂ := r₁) hr₂') := by
    apply PresentedGroup.ext
    intro x
    change twoRelatorRightHom (r₁ := r₁) hr₂' (PresentedGroup.of x) =
      e (twoRelatorLeftHom (r₂ := r₁) hr₂' (PresentedGroup.of x))
    rw [twoRelatorRightHom_of, twoRelatorLeftHom_of]
    exact (PresentedGroup.equivOfNormalClosureEq_mk (by rw [hswap]) (FreeGroup.of x.1)).symm
  rw [hcomp]
  exact e.injective.comp hleft

/-- Both one-relator groups `PresentedGroup {r₁'}` and `PresentedGroup {r₂'}` embed naturally into
`PresentedGroup {r₁, r₂}` when cyclically reduced relators `r₁, r₂` contain private letters
`a₁ ∈ letterSet r₁ \ letterSet r₂` and `a₂ ∈ letterSet r₂ \ letterSet r₁`. -/
theorem twoRelator_embeds {α : Type u} [DecidableEq α] {r₁ r₂ : FreeGroup α}
    (hcr₁ : FreeGroup.IsCyclicallyReduced r₁.toWord)
    (hcr₂ : FreeGroup.IsCyclicallyReduced r₂.toWord)
    {a₁ a₂ : α} (ha₁_mem : a₁ ∈ letterSet r₁) (ha₁_not : a₁ ∉ letterSet r₂)
    (ha₂_mem : a₂ ∈ letterSet r₂) (ha₂_not : a₂ ∉ letterSet r₁)
    {r₁' : FreeGroup {a : α // a ≠ a₂}} (hr₁' : FreeGroup.map Subtype.val r₁' = r₁)
    {r₂' : FreeGroup {a : α // a ≠ a₁}} (hr₂' : FreeGroup.map Subtype.val r₂' = r₂) :
    Function.Injective (twoRelatorLeftHom (r₂ := r₂) hr₁') ∧
      Function.Injective (twoRelatorRightHom (r₁ := r₁) hr₂') :=
  ⟨twoRelator_embeds_left hcr₁ hcr₂ ha₁_mem ha₁_not ha₂_mem ha₂_not hr₁',
    twoRelator_embeds_right hcr₁ hcr₂ ha₁_mem ha₁_not ha₂_mem ha₂_not hr₂'⟩

/-! ## 3. Persistence of Private Marker Letters (Lemma 3.10, L1170–1245) -/

private lemma exists_prefix_suffix_reduce_append {α : Type u} [DecidableEq α]
    {u v : List (α × Bool)} (hu : FreeGroup.IsReduced u) (hv : FreeGroup.IsReduced v) :
    ∃ u' v' : List (α × Bool),
      u' <+: u ∧ v' <:+ v ∧ FreeGroup.reduce (u ++ v) = u' ++ v' := by
  induction u using List.reverseRecOn generalizing v with
  | nil =>
    exact ⟨[], v, List.nil_prefix, List.suffix_refl v, by simp [hv.reduce_eq]⟩
  | append_singleton u₀ x ih =>
    have hu₀ : FreeGroup.IsReduced u₀ := (List.isChain_append.mp hu).1
    cases v with
    | nil =>
      exact ⟨u₀ ++ [x], [], List.prefix_refl _, List.nil_suffix, by simp [hu.reduce_eq]⟩
    | cons y v₀ =>
      by_cases hxy : x.1 = y.1 → x.2 = y.2
      · have hred_all : FreeGroup.IsReduced ((u₀ ++ [x]) ++ y :: v₀) := by
          refine List.isChain_append.mpr ⟨hu, hv, fun a ha b hb ↦ ?_⟩
          rw [List.getLast?_concat, Option.mem_def, Option.some.injEq] at ha
          rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          subst ha hb
          exact hxy
        exact ⟨u₀ ++ [x], y :: v₀, List.prefix_refl _, List.suffix_refl _, hred_all.reduce_eq⟩
      · have hy_eq : y = (x.1, !x.2) := by
          rcases x with ⟨ax, bx⟩
          rcases y with ⟨ay, by_⟩
          have hfst : ax = ay := Classical.not_imp.mp hxy |>.1
          have hsnd : bx ≠ by_ := Classical.not_imp.mp hxy |>.2
          subst hfst
          cases bx <;> cases by_ <;> simp_all
        have hcancel : FreeGroup.mk [x] * FreeGroup.mk [y] = 1 := by
          rw [hy_eq, ← FreeGroup.inv_mk_singleton x, mul_inv_cancel]
        have hmk_eq : FreeGroup.mk ((u₀ ++ [x]) ++ y :: v₀) = FreeGroup.mk (u₀ ++ v₀) := by
          have hy_cons : y :: v₀ = [y] ++ v₀ := rfl
          rw [hy_cons, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
            mul_assoc (FreeGroup.mk u₀), ← mul_assoc (FreeGroup.mk [x]), hcancel, one_mul,
            FreeGroup.mul_mk]
        have hv₀ : FreeGroup.IsReduced v₀ := by
          cases v₀ with
          | nil => exact List.IsChain.nil
          | cons z v₁ => exact (List.isChain_cons_cons.mp hv).2
        rcases ih hu₀ hv₀ with ⟨u', v', hu', hv', hred⟩
        refine ⟨u', v', hu'.trans (List.prefix_append u₀ [x]),
          hv'.trans (List.suffix_cons y v₀), ?_⟩
        rw [FreeGroup.reduce.sound hmk_eq, hred]

private lemma exists_rotate_head_ne_getLast {β : Type v}
    {L : List (β × Bool)} (hcr : FreeGroup.IsCyclicallyReduced L)
    {x₀ y₀ : β} (hxy : x₀ ≠ y₀) (hx : x₀ ∈ L.map Prod.fst) (hy : y₀ ∈ L.map Prod.fst) :
    ∃ L' : List (β × Bool), L ~r L' ∧ FreeGroup.IsCyclicallyReduced L' ∧
      L' ≠ [] ∧ ∀ p ∈ L'.head?, ∀ q ∈ L'.getLast?, p.1 ≠ q.1 := by
  classical
  cases L with
  | nil => simp at hx
  | cons hd tl =>
    have hex_diff : ∃ p ∈ tl, p.1 ≠ hd.1 := by
      have hz : ∃ z ∈ (hd :: tl).map Prod.fst, z ≠ hd.1 := by
        by_cases hxhd : x₀ = hd.1
        · exact ⟨y₀, hy, hxhd ▸ hxy.symm⟩
        · exact ⟨x₀, hx, hxhd⟩
      rcases hz with ⟨z, hz_mem, hz_ne⟩
      rcases List.mem_map.mp hz_mem with ⟨p, hp_mem, rfl⟩
      rcases List.mem_cons.mp hp_mem with rfl | hp_tl
      · exact (hz_ne rfl).elim
      · exact ⟨p, hp_tl, hz_ne⟩
    have hsplit : ∀ (a₀ : β) (M : List (β × Bool)),
        (∃ p ∈ M, p.1 ≠ a₀) →
        ∃ (P : List (β × Bool)) (q : β × Bool) (Q : List (β × Bool)),
          M = P ++ q :: Q ∧ (∀ p ∈ P, p.1 = a₀) ∧ q.1 ≠ a₀ := by
      intro a₀ M hM
      induction M with
      | nil => rcases hM with ⟨_, hp, _⟩; simp at hp
      | cons c M₀ ih =>
        by_cases hc : c.1 = a₀
        · have hM₀ : ∃ p ∈ M₀, p.1 ≠ a₀ := by
            rcases hM with ⟨p, hp, hp_ne⟩
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact (hp_ne hc).elim
            · exact ⟨p, hp', hp_ne⟩
          rcases ih hM₀ with ⟨P, q, Q, rfl, hP, hq⟩
          refine ⟨c :: P, q, Q, rfl, fun p hp ↦ ?_, hq⟩
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hc
          · exact hP p hp'
        · exact ⟨[], c, M₀, rfl, by simp, hc⟩
    rcases hsplit hd.1 tl hex_diff with ⟨P, q, Q, rfl, hP, hq⟩
    let L₁ := hd :: P
    let L' := (q :: Q) ++ L₁
    have hrot : hd :: (P ++ q :: Q) ~r L' := by
      simpa [L₁, L', List.cons_append] using List.isRotated_append (l := L₁) (l' := q :: Q)
    refine ⟨L', hrot, hrot.isCyclicallyReduced_iff.mp hcr, by simp [L'], ?_⟩
    intro p hp r hr
    have hp_eq : p = q := by
      simp only [L', List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hp
      exact hp.symm
    have hr_mem : r ∈ L₁ := by
      have hlast : L'.getLast? = L₁.getLast? :=
        List.getLast?_append_of_ne_nil (q :: Q) (by simp [L₁])
      rw [hlast] at hr
      exact List.mem_of_mem_getLast? hr
    have hr_fst : r.1 = hd.1 := by
      rcases List.mem_cons.mp hr_mem with rfl | hrP
      · rfl
      · exact hP r hrP
    rw [hp_eq, hr_fst]
    exact hq

private def syllables {β : Type v} [DecidableEq β] :
    List (β × Bool) → List (β × Bool × ℕ)
  | [] => []
  | (i, b) :: tl =>
    match syllables tl with
    | [] => [(i, b, 0)]
    | (j, c, n) :: rest =>
      if i = j ∧ b = c then (j, c, n + 1) :: rest
      else (i, b, 0) :: (j, c, n) :: rest

private def evalSyllable {α : Type u} {β : Type v} (p : β → FreeGroup α)
    (s : β × Bool × ℕ) : FreeGroup α :=
  (cond s.2.1 (p s.1) (p s.1)⁻¹) ^ (s.2.2 + 1)

private lemma syllables_spec {α : Type u} {β : Type v} [DecidableEq β]
    (p : β → FreeGroup α) :
    ∀ {L : List (β × Bool)}, FreeGroup.IsReduced L →
      ((syllables L).map (evalSyllable p)).prod = FreeGroup.lift p (FreeGroup.mk L) ∧
      List.IsChain (fun s₁ s₂ ↦ s₁.1 ≠ s₂.1) (syllables L) ∧
      (∀ i : β, i ∈ (syllables L).map Prod.fst ↔ i ∈ L.map Prod.fst) ∧
      ((syllables L).head?).map (fun s ↦ (s.1, s.2.1)) = L.head? ∧
      ((syllables L).getLast?).map Prod.fst = (L.getLast?).map Prod.fst
  | [], _ => by simp [syllables]
  | [(i, b)], _ => by
    refine ⟨?_, List.IsChain.singleton _, by simp [syllables], by simp [syllables],
      by simp [syllables]⟩
    cases b <;> simp [syllables, evalSyllable]
  | (i, b) :: (j, c) :: tl, hred => by
    have hred_tl : FreeGroup.IsReduced ((j, c) :: tl) := (List.isChain_cons_cons.mp hred).2
    have hij_red : i = j → b = c := (List.isChain_cons_cons.mp hred).1
    obtain ⟨hprod, hchain, hmem, hhead, hlast⟩ := syllables_spec p hred_tl
    cases hs : syllables ((j, c) :: tl) with
    | nil =>
      rw [hs] at hhead
      simp at hhead
    | cons s₀ rest =>
      rcases s₀ with ⟨j', c', n⟩
      have hjc : j' = j ∧ c' = c := by
        rw [hs] at hhead
        simpa using hhead
      rcases hjc with ⟨rfl, rfl⟩
      have hmk_cons : FreeGroup.lift p (FreeGroup.mk ((i, b) :: (j', c') :: tl)) =
          cond b (p i) (p i)⁻¹ * FreeGroup.lift p (FreeGroup.mk ((j', c') :: tl)) := by
        have hm : FreeGroup.mk ((i, b) :: (j', c') :: tl) =
            FreeGroup.mk [(i, b)] * FreeGroup.mk ((j', c') :: tl) := by
          rw [FreeGroup.mul_mk, List.singleton_append]
        rw [hm, map_mul]
        cases b <;> simp
      have hstep : syllables ((i, b) :: (j', c') :: tl) =
          if i = j' ∧ b = c' then (j', c', n + 1) :: rest
          else (i, b, 0) :: (j', c', n) :: rest := by
        rw [syllables.eq_2, hs]
      rw [hstep]
      by_cases hij : i = j'
      · subst hij
        have hbc : b = c' := hij_red rfl
        subst hbc
        simp only [and_self, ↓reduceIte]
        refine ⟨?_, ?_, ?_, by simp, ?_⟩
        · rw [hmk_cons, ← hprod, hs, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
            evalSyllable, evalSyllable, pow_succ', mul_assoc]
        · rw [hs] at hchain
          cases rest with
          | nil => exact List.IsChain.singleton _
          | cons s₁ rest' =>
            exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp hchain).1,
              (List.isChain_cons_cons.mp hchain).2⟩
        · intro x
          have hmem' := hmem x
          rw [hs] at hmem'
          simp only [List.map_cons, List.mem_cons] at hmem' ⊢
          tauto
        · rw [hs] at hlast
          cases rest with
          | nil => simpa using hlast
          | cons s₁ rest' => simpa using hlast
      · simp only [hij, false_and, ↓reduceIte]
        refine ⟨?_, ?_, ?_, by simp, ?_⟩
        · rw [hmk_cons, ← hprod, hs, List.map_cons, List.prod_cons, evalSyllable, pow_one]
        · rw [hs] at hchain
          exact List.isChain_cons_cons.mpr ⟨hij, hchain⟩
        · intro x
          have hmem' := hmem x
          rw [hs] at hmem'
          simp only [List.map_cons, List.mem_cons] at hmem' ⊢
          tauto
        · rw [hs] at hlast
          simpa using hlast

/-- For any alphabet `β` with at least two letters (`[Nontrivial β]`), if `r : FreeGroup β` is
cyclically reduced and contains every letter of `β`, and `a : β → α` picks a private letter
`a i ∈ letterSet (p i) \ ⋃_{j ≠ i} letterSet (p j)` for each `p i : FreeGroup α`, then every `a i`
appears in every cyclically reduced conjugate `c` of `FreeGroup.lift p r`. -/
theorem mem_letterSet_conj_of_private_markers {α : Type u} {β : Type v}
    [DecidableEq α] [DecidableEq β] [Nontrivial β]
    {r : FreeGroup β} (hcr : FreeGroup.IsCyclicallyReduced r.toWord)
    (hall : ∀ i : β, i ∈ letterSet r)
    {p : β → FreeGroup α} {a : β → α}
    (ha_mem : ∀ i : β, a i ∈ letterSet (p i))
    (ha_priv : ∀ i j : β, j ≠ i → a i ∉ letterSet (p j))
    {c : FreeGroup α} (hc_cr : FreeGroup.IsCyclicallyReduced c.toWord)
    (hc_conj : IsConj (FreeGroup.lift p r) c) :
    ∀ i : β, a i ∈ letterSet c := by
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne β
  obtain ⟨L', hrot, hcrL', hL'_ne, hhead_last_ne⟩ :=
    exists_rotate_head_ne_getLast hcr hxy₀ (hall x₀) (hall y₀)
  obtain ⟨hprodS, hchainS, hmemS, hheadS, hlastS⟩ := syllables_spec p hcrL'.isReduced
  let S := syllables L'
  have hS_ne : S ≠ [] := by
    intro h0
    change syllables L' = [] at h0
    rw [h0] at hheadS
    cases hL' : L' with
    | nil => exact hL'_ne hL'
    | cons hd tl => simp [hL'] at hheadS
  let k := S.length
  have hk_pos : 0 < k := List.length_pos_iff.mpr hS_ne
  have hhead_S_fst : (S[0]'hk_pos).1 = (L'.head hL'_ne).1 := by
    have hh : S.head? = some (S[0]'hk_pos) := by
      rw [List.head?_eq_some_head hS_ne, List.head_eq_getElem]
    have hhL : L'.head? = some (L'.head hL'_ne) := List.head?_eq_some_head hL'_ne
    change Option.map (fun s ↦ (s.1, s.2.1)) S.head? = L'.head? at hheadS
    rw [hh, hhL] at hheadS
    simpa using congrArg Prod.fst (Option.some.inj hheadS)
  have hlast_S_fst : (S[k - 1]'(Nat.sub_lt hk_pos Nat.one_pos)).1 = (L'.getLast hL'_ne).1 := by
    have hl : S.getLast? = some (S.getLast hS_ne) := List.getLast?_eq_some_getLast hS_ne
    have hlL : L'.getLast? = some (L'.getLast hL'_ne) := List.getLast?_eq_some_getLast hL'_ne
    change Option.map Prod.fst S.getLast? = Option.map Prod.fst L'.getLast? at hlastS
    rw [hl, hlL] at hlastS
    have heq := Option.some.inj hlastS
    rwa [List.getLast_eq_getElem hS_ne] at heq
  have hfirst_ne_last : (S[0]'hk_pos).1 ≠ (S[k - 1]'(Nat.sub_lt hk_pos Nat.one_pos)).1 := by
    rw [hhead_S_fst, hlast_S_fst]
    exact hhead_last_ne _ (Option.mem_def.mpr (List.head?_eq_some_head hL'_ne))
      _ (Option.mem_def.mpr (List.getLast?_eq_some_getLast hL'_ne))
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k - 1 = 0 := by omega
    exact hfirst_ne_last (by simp [hk1])
  let sFn : Fin k → β × Bool × ℕ := fun m ↦ S[m.1]
  let nxt : Fin k → Fin k := fun m ↦ ⟨(m.1 + 1) % k, Nat.mod_lt _ hk_pos⟩
  have hne : ∀ m : Fin k, (sFn m).1 ≠ (sFn (nxt m)).1 := fun m ↦ by
    by_cases hm : m.1 + 1 < k
    · have hmod : (m.1 + 1) % k = m.1 + 1 := Nat.mod_eq_of_lt hm
      dsimp [sFn, nxt]
      simp only [hmod]
      exact (List.isChain_iff_getElem.mp hchainS) m.1 hm
    · have hm_eq : m.1 = k - 1 := by omega
      have hnxt_eq : nxt m = ⟨0, hk_pos⟩ := by
        ext
        dsimp [nxt]
        have h1 : m.1 + 1 = k := by omega
        simp [h1]
      rw [hnxt_eq]
      dsimp [sFn]
      simp only [hm_eq]
      exact hfirst_ne_last.symm
  let g : Fin k → FreeGroup α := fun m ↦ evalSyllable p (sFn m)
  have hlet_g : ∀ m : Fin k, letterSet (g m) = letterSet (p (sFn m).1) := fun m ↦ by
    dsimp [g, evalSyllable]
    rw [letterSet_pow_eq (Nat.succ_ne_zero _)]
    cases (sFn m).2.1 <;> simp
  have hex_split : ∀ m : Fin k,
      ∃ (Lm Rm : List (α × Bool)) (bm : Bool),
        (g m).toWord = Lm ++ (a (sFn m).1, bm) :: Rm := fun m ↦ by
    have hmem_m : a (sFn m).1 ∈ (g m).toWord.map Prod.fst := by
      rw [← mem_letterSet_iff, hlet_g m]
      exact ha_mem (sFn m).1
    rcases List.mem_map.mp hmem_m with ⟨⟨x, bm⟩, hx_mem, hfst⟩
    dsimp at hfst; subst hfst
    rcases List.append_of_mem hx_mem with ⟨Lm, Rm, hLR⟩
    exact ⟨Lm, Rm, bm, hLR⟩
  choose Lm Rm bm hword using hex_split
  let um : Fin k → List (α × Bool) := fun m ↦ FreeGroup.reduce (Rm m ++ Lm (nxt m))
  let Bm : Fin k → List (α × Bool) := fun m ↦ (a (sFn m).1, bm m) :: um m
  have hred_Lm : ∀ m : Fin k, FreeGroup.IsReduced (Lm m) := fun m ↦ by
    have hw := FreeGroup.isReduced_toWord (x := g m)
    rw [hword m] at hw
    exact (List.isChain_append.mp hw).1
  have hred_Rm : ∀ m : Fin k, FreeGroup.IsReduced (Rm m) := fun m ↦ by
    have hw := FreeGroup.isReduced_toWord (x := g m)
    rw [hword m] at hw
    have hc := (List.isChain_append.mp hw).2.1
    cases hR : Rm m with
    | nil => exact List.IsChain.nil
    | cons _ _ =>
      rw [hR] at hc
      exact (List.isChain_cons_cons.mp hc).2
  have hred_Bm : ∀ m : Fin k, FreeGroup.IsReduced (Bm m) := fun m ↦ by
    obtain ⟨R', L'', hR', hL'', hum⟩ :=
      exists_prefix_suffix_reduce_append (hred_Rm m) (hred_Lm (nxt m))
    have hum_eq : um m = R' ++ L'' := hum
    have hum_red : FreeGroup.IsReduced (um m) :=
      FreeGroup.isReduced_iff_reduce_eq.mpr FreeGroup.reduce.idem
    change List.IsChain _ ([(a (sFn m).1, bm m)] ++ um m)
    refine List.isChain_append.mpr ⟨List.IsChain.singleton _, hum_red, fun x hx y hy hxy ↦ ?_⟩
    rw [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
    subst hx
    rw [hum_eq] at hy
    cases R' with
    | cons r₀ R₀ =>
      rw [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      rcases hR' with ⟨R_tail, hR_eq⟩
      have hw := FreeGroup.isReduced_toWord (x := g m)
      rw [hword m, ← hR_eq] at hw
      have hc := (List.isChain_append.mp hw).2.1
      exact (List.isChain_cons_cons.mp hc).1 hxy
    | nil =>
      rw [List.nil_append] at hy
      have hy_mem : y ∈ (g (nxt m)).toWord := by
        rw [hword (nxt m)]
        exact List.mem_append_left _ (hL''.subset (List.mem_of_mem_head? hy))
      have ha_in : a (sFn m).1 ∈ letterSet (g (nxt m)) := by
        rw [mem_letterSet_iff]
        change (a (sFn m).1, bm m).1 ∈ _
        rw [hxy]
        exact List.mem_map_of_mem hy_mem
      rw [hlet_g (nxt m)] at ha_in
      exact (ha_priv (sFn m).1 (sFn (nxt m)).1 (hne m).symm ha_in).elim
  have hnoCancel : ∀ m : Fin k,
      ∀ x ∈ (Bm m).getLast?, ∀ y ∈ (Bm (nxt m)).head?, x.1 = y.1 → x.2 = y.2 :=
    fun m x hx y hy hxy ↦ by
    have hy_eq : y = (a (sFn (nxt m)).1, bm (nxt m)) := by
      simp only [Bm, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      exact hy.symm
    subst hy_eq
    obtain ⟨R', L'', hR', hL'', hum⟩ :=
      exists_prefix_suffix_reduce_append (hred_Rm m) (hred_Lm (nxt m))
    have hBm_eq : Bm m = [(a (sFn m).1, bm m)] ++ R' ++ L'' := by
      change (a (sFn m).1, bm m) :: FreeGroup.reduce (Rm m ++ Lm (nxt m)) = _
      rw [hum]; simp
    by_cases hL''_ne : L'' = []
    · subst hL''_ne
      rw [List.append_nil] at hBm_eq
      by_cases hR'_ne : R' = []
      · subst hR'_ne
        rw [List.append_nil] at hBm_eq
        rw [hBm_eq, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
        subst hx
        dsimp at hxy
        have ha_in : a (sFn (nxt m)).1 ∈ letterSet (p (sFn m).1) := by
          rw [← hxy]; exact ha_mem (sFn m).1
        exact (ha_priv (sFn (nxt m)).1 (sFn m).1 (hne m) ha_in).elim
      · have hx_R' : x ∈ R' := by
          rw [hBm_eq, List.getLast?_append_of_ne_nil _ hR'_ne] at hx
          exact List.mem_of_mem_getLast? hx
        have hx_g : x ∈ (g m).toWord := by
          rw [hword m]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (hR'.subset hx_R'))
        dsimp at hxy
        have ha_in : a (sFn (nxt m)).1 ∈ letterSet (g m) := by
          rw [mem_letterSet_iff, ← hxy]
          exact List.mem_map_of_mem hx_g
        rw [hlet_g m] at ha_in
        exact (ha_priv (sFn (nxt m)).1 (sFn m).1 (hne m) ha_in).elim
    · have hx_last : x ∈ L''.getLast? := by
        rwa [hBm_eq, List.getLast?_append_of_ne_nil _ hL''_ne] at hx
      have hL''_split : L''.dropLast ++ [x] = L'' := by
        have h1 := List.dropLast_append_getLast hL''_ne
        rw [List.getLast?_eq_some_getLast hL''_ne, Option.mem_def, Option.some.injEq] at hx_last
        rwa [hx_last] at h1
      rcases hL'' with ⟨L_pref, hL_eq⟩
      have hw := FreeGroup.isReduced_toWord (x := g (nxt m))
      have hsub_eq : (g (nxt m)).toWord =
          (L_pref ++ L''.dropLast ++ [x]) ++ (a (sFn (nxt m)).1, bm (nxt m)) :: Rm (nxt m) := by
        calc (g (nxt m)).toWord
            = Lm (nxt m) ++ (a (sFn (nxt m)).1, bm (nxt m)) :: Rm (nxt m) := hword (nxt m)
          _ = (L_pref ++ L'') ++ (a (sFn (nxt m)).1, bm (nxt m)) :: Rm (nxt m) := by rw [← hL_eq]
          _ = (L_pref ++ (L''.dropLast ++ [x])) ++
                (a (sFn (nxt m)).1, bm (nxt m)) :: Rm (nxt m) := by rw [hL''_split]
          _ = (L_pref ++ L''.dropLast ++ [x]) ++
                (a (sFn (nxt m)).1, bm (nxt m)) :: Rm (nxt m) := by simp [List.append_assoc]
      rw [hsub_eq] at hw
      exact (List.isChain_append.mp hw).2.2 x (by simp)
        (a (sFn (nxt m)).1, bm (nxt m)) (by simp) hxy
  let Blist := List.ofFn Bm
  let W := Blist.flatten
  have hB_no_nil : [] ∉ Blist := by
    intro hnil
    rcases List.mem_ofFn.mp hnil with ⟨m, hm⟩
    simp [Bm] at hm
  have hW_red : FreeGroup.IsReduced W := by
    refine (List.isChain_flatten hB_no_nil).mpr ⟨?_, ?_⟩
    · intro l hl
      rcases List.mem_ofFn.mp hl with ⟨m, rfl⟩
      exact hred_Bm m
    · rw [List.isChain_iff_getElem]
      intro j hj
      rw [List.length_ofFn] at hj
      have hj_lt : j < k := by omega
      have hnxt : nxt ⟨j, hj_lt⟩ = ⟨j + 1, hj⟩ := by
        ext; exact Nat.mod_eq_of_lt hj
      simpa only [Blist, List.getElem_ofFn, hnxt] using hnoCancel ⟨j, hj_lt⟩
  have hW_cr : FreeGroup.IsCyclicallyReduced W := by
    rw [FreeGroup.isCyclicallyReduced_iff]
    refine ⟨hW_red, fun x hx y hy hxy ↦ ?_⟩
    have hB_len : Blist.length = k := List.length_ofFn
    have hhead_W : W.head? = (Bm ⟨0, hk_pos⟩).head? := by
      have hB_cons : Blist = Bm ⟨0, hk_pos⟩ :: (List.ofFn fun j : Fin (k - 1) ↦
          Bm ⟨j.1 + 1, by omega⟩) := by
        apply List.ext_getElem
        · simp [hB_len]; omega
        · intro idx h1 h2
          cases idx with
          | zero => simp [Blist]
          | succ idx' => simp [Blist]
      rw [show W = Blist.flatten from rfl, hB_cons, List.flatten_cons,
        List.head?_append_of_ne_nil _ (by simp [Bm])]
    have hlast_W : W.getLast? = (Bm ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩).getLast? := by
      have hB_snoc : Blist = (List.ofFn fun j : Fin (k - 1) ↦
          Bm ⟨j.1, by omega⟩) ++ [Bm ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩] := by
        apply List.ext_getElem
        · simp [hB_len]; omega
        · intro idx h1 h2
          by_cases hlt : idx < k - 1
          · rw [List.getElem_ofFn, List.getElem_append_left (by simpa using hlt),
              List.getElem_ofFn]
          · have hidx : idx = k - 1 := by rw [hB_len] at h1; omega
            subst hidx
            rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
            simp
      rw [show W = Blist.flatten from rfl, hB_snoc, List.flatten_append, List.flatten_singleton,
        List.getLast?_append_of_ne_nil _ (by simp [Bm])]
    rw [hlast_W] at hx
    rw [hhead_W] at hy
    have hnxt_last : nxt ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ = ⟨0, hk_pos⟩ := by
      ext
      dsimp [nxt]
      rw [Nat.sub_add_cancel hk_pos, Nat.mod_self]
    exact hnoCancel ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ x hx y (hnxt_last.symm ▸ hy) hxy
  let BmkList : List (FreeGroup α) := List.ofFn fun m ↦ FreeGroup.mk (Bm m)
  let glist : List (FreeGroup α) := List.ofFn g
  have htel : ∀ t : ℕ, t ≤ k →
      FreeGroup.mk (Lm ⟨0, hk_pos⟩) * (BmkList.take t).prod =
        (glist.take t).prod * FreeGroup.mk (Lm ⟨t % k, Nat.mod_lt _ hk_pos⟩) := by
    intro t ht
    induction t with
    | zero => simp [Nat.zero_mod]
    | succ t₀ ih =>
      have ht₀_lt : t₀ < k := Nat.lt_of_succ_le ht
      have hB_len : t₀ < BmkList.length := by simpa [BmkList] using ht₀_lt
      have hg_len : t₀ < glist.length := by simpa [glist] using ht₀_lt
      rw [List.take_succ_eq_append_getElem hB_len, List.prod_append, List.prod_singleton,
        List.take_succ_eq_append_getElem hg_len, List.prod_append, List.prod_singleton,
        ← mul_assoc, ih (le_of_lt ht₀_lt)]
      have hmod_t₀ : (⟨t₀ % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨t₀, ht₀_lt⟩ := by
        ext; exact Nat.mod_eq_of_lt ht₀_lt
      rw [hmod_t₀]
      simp only [BmkList, glist, List.getElem_ofFn]
      have hBm_mk : FreeGroup.mk (Bm ⟨t₀, ht₀_lt⟩) =
          FreeGroup.mk [(a (sFn ⟨t₀, ht₀_lt⟩).1, bm ⟨t₀, ht₀_lt⟩)] *
            FreeGroup.mk (Rm ⟨t₀, ht₀_lt⟩) *
            FreeGroup.mk (Lm (nxt ⟨t₀, ht₀_lt⟩)) := by
        have hc1 : Bm ⟨t₀, ht₀_lt⟩ =
            [(a (sFn ⟨t₀, ht₀_lt⟩).1, bm ⟨t₀, ht₀_lt⟩)] ++ um ⟨t₀, ht₀_lt⟩ := rfl
        rw [hc1, ← FreeGroup.mul_mk, show um ⟨t₀, ht₀_lt⟩ =
          FreeGroup.reduce (Rm ⟨t₀, ht₀_lt⟩ ++ Lm (nxt ⟨t₀, ht₀_lt⟩)) from rfl,
          FreeGroup.reduce.self, ← FreeGroup.mul_mk, mul_assoc]
      have hg_mk : FreeGroup.mk (Lm ⟨t₀, ht₀_lt⟩) *
          FreeGroup.mk [(a (sFn ⟨t₀, ht₀_lt⟩).1, bm ⟨t₀, ht₀_lt⟩)] *
          FreeGroup.mk (Rm ⟨t₀, ht₀_lt⟩) = g ⟨t₀, ht₀_lt⟩ := by
        rw [FreeGroup.mul_mk, FreeGroup.mul_mk, List.append_assoc, List.singleton_append,
          ← hword ⟨t₀, ht₀_lt⟩, FreeGroup.mk_toWord]
      calc ((glist.take t₀).prod * FreeGroup.mk (Lm ⟨t₀, ht₀_lt⟩)) *
              FreeGroup.mk (Bm ⟨t₀, ht₀_lt⟩)
          = (glist.take t₀).prod *
              (FreeGroup.mk (Lm ⟨t₀, ht₀_lt⟩) *
                FreeGroup.mk [(a (sFn ⟨t₀, ht₀_lt⟩).1, bm ⟨t₀, ht₀_lt⟩)] *
                FreeGroup.mk (Rm ⟨t₀, ht₀_lt⟩)) *
              FreeGroup.mk (Lm (nxt ⟨t₀, ht₀_lt⟩)) := by
            rw [hBm_mk]; simp [mul_assoc]
        _ = (glist.take t₀).prod * g ⟨t₀, ht₀_lt⟩ *
              FreeGroup.mk (Lm ⟨(t₀ + 1) % k, Nat.mod_lt _ hk_pos⟩) := by
            rw [hg_mk]
  have hmk_W_prod : BmkList.prod = FreeGroup.mk W := by
    have hmk_flatten : ∀ M : List (List (α × Bool)),
        (M.map FreeGroup.mk).prod = FreeGroup.mk M.flatten := by
      intro M
      induction M with
      | nil => rfl
      | cons l ls ihl =>
        rw [List.map_cons, List.prod_cons, ihl, FreeGroup.mul_mk, List.flatten_cons]
    rw [show W = Blist.flatten from rfl, ← hmk_flatten]
    congr 1
    simp [BmkList, Blist]
    rfl
  have hg_prod : glist.prod = FreeGroup.lift p (FreeGroup.mk L') := by
    rw [← hprodS]
    congr 1
    apply List.ext_getElem
    · simp [glist, k, S]
    · intro j hj1 hj2; simp [glist, g, sFn, S]
  have hconj_W : IsConj (FreeGroup.lift p (FreeGroup.mk L')) (FreeGroup.mk W) := by
    have htk := htel k (le_refl k)
    have hk_fin : (⟨k % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨0, hk_pos⟩ := by
      ext; exact Nat.mod_self k
    rw [List.take_of_length_le (by simp [BmkList]),
      List.take_of_length_le (by simp [glist]),
      hk_fin, hmk_W_prod, hg_prod] at htk
    refine isConj_iff.mpr ⟨(FreeGroup.mk (Lm ⟨0, hk_pos⟩))⁻¹, ?_⟩
    calc (FreeGroup.mk (Lm ⟨0, hk_pos⟩))⁻¹ * FreeGroup.lift p (FreeGroup.mk L') *
            ((FreeGroup.mk (Lm ⟨0, hk_pos⟩))⁻¹)⁻¹
        = (FreeGroup.mk (Lm ⟨0, hk_pos⟩))⁻¹ *
            (FreeGroup.lift p (FreeGroup.mk L') * FreeGroup.mk (Lm ⟨0, hk_pos⟩)) := by
          rw [inv_inv, mul_assoc]
      _ = (FreeGroup.mk (Lm ⟨0, hk_pos⟩))⁻¹ *
            (FreeGroup.mk (Lm ⟨0, hk_pos⟩) * FreeGroup.mk W) := by rw [← htk]
      _ = FreeGroup.mk W := inv_mul_cancel_left _ _
  have hconj_r_L' : IsConj (FreeGroup.lift p r) (FreeGroup.lift p (FreeGroup.mk L')) := by
    have hr_mk : IsConj r (FreeGroup.mk L') := by
      simpa only [FreeGroup.mk_toWord] using FreeGroup.isConj_mk_of_isRotated hrot
    exact MonoidHom.map_isConj (FreeGroup.lift p) hr_mk
  have hconj_W_c : IsConj (FreeGroup.mk W) c :=
    hconj_W.symm.trans (hconj_r_L'.symm.trans hc_conj)
  have htoWord_W : (FreeGroup.mk W).toWord = W := by
    rw [FreeGroup.toWord_mk, hW_cr.isReduced.reduce_eq]
  have hlet_eq : letterSet c = letterSet (FreeGroup.mk W) :=
    letterSet_eq_of_isCyclicallyReduced_of_isConj hc_cr (htoWord_W.symm ▸ hW_cr) hconj_W_c.symm
  intro i
  rw [hlet_eq, mem_letterSet_iff, htoWord_W]
  have hi_L' : i ∈ L'.map Prod.fst := (hrot.map Prod.fst).mem_iff.mp (hall i)
  have hi_S : i ∈ S.map Prod.fst := (hmemS i).mpr hi_L'
  rcases List.mem_map.mp hi_S with ⟨s, hs_mem, rfl⟩
  rcases List.getElem_of_mem hs_mem with ⟨idx, hidx, rfl⟩
  have hBm_mem : Bm ⟨idx, hidx⟩ ∈ Blist := List.mem_ofFn.mpr ⟨⟨idx, hidx⟩, rfl⟩
  have ha_in_W : (a (S[idx]).1, bm ⟨idx, hidx⟩) ∈ W :=
    List.mem_flatten.mpr ⟨Bm ⟨idx, hidx⟩, hBm_mem, List.mem_cons_self⟩
  exact List.mem_map_of_mem ha_in_W

/-- Specialization of `mem_letterSet_conj_of_private_markers` to
`cyclicallyReduce (FreeGroup.lift p r)`. -/
theorem mem_letterSet_cyclicallyReduce_lift_of_private_markers {α : Type u} {β : Type v}
    [DecidableEq α] [DecidableEq β] [Nontrivial β]
    {r : FreeGroup β} (hcr : FreeGroup.IsCyclicallyReduced r.toWord)
    (hall : ∀ i : β, i ∈ letterSet r)
    {p : β → FreeGroup α} {a : β → α}
    (ha_mem : ∀ i : β, a i ∈ letterSet (p i))
    (ha_priv : ∀ i j : β, j ≠ i → a i ∉ letterSet (p j)) :
    ∀ i : β, a i ∈ letterSet (cyclicallyReduce (FreeGroup.lift p r)) :=
  mem_letterSet_conj_of_private_markers hcr hall ha_mem ha_priv
    (isCyclicallyReduced_cyclicallyReduce _) (isConj_cyclicallyReduce _)

private lemma isCyclicallyReduced_invRev {α : Type u} {L : List (α × Bool)}
    (hcr : FreeGroup.IsCyclicallyReduced L) :
    FreeGroup.IsCyclicallyReduced (FreeGroup.invRev L) := by
  rw [FreeGroup.isCyclicallyReduced_iff] at hcr ⊢
  refine ⟨hcr.1.invRev, fun x hx y hy hxy ↦ ?_⟩
  have hx' : (x.1, !x.2) ∈ L.head? := by
    simp only [FreeGroup.invRev, List.getLast?_reverse, List.head?_map] at hx
    rcases hp : L.head? with _ | ⟨p, bp⟩
    · simp [hp] at hx
    · simp only [hp, Option.map_some, Option.mem_def, Option.some.injEq] at hx
      rcases hx with ⟨rfl, rfl⟩
      simp [Option.mem_def]
  have hy' : (y.1, !y.2) ∈ L.getLast? := by
    simp only [FreeGroup.invRev, List.head?_reverse, List.getLast?_map] at hy
    rcases hq : L.getLast? with _ | ⟨q, bq⟩
    · simp [hq] at hy
    · simp only [hq, Option.map_some, Option.mem_def, Option.some.injEq] at hy
      rcases hy with ⟨rfl, rfl⟩
      simp [Option.mem_def]
  have heq := hcr.2 _ hy' _ hx' hxy.symm
  exact Bool.not_inj heq.symm

private lemma eq_zpow_of_subsingleton {β : Type v} [Subsingleton β]
    (i₀ : β) (r : FreeGroup β) :
    ∃ k : ℤ, r = FreeGroup.of i₀ ^ k := by
  induction r using FreeGroup.induction_on with
  | one => exact ⟨0, by simp⟩
  | of x =>
    have hx : x = i₀ := Subsingleton.elim x i₀
    exact ⟨1, by simp [hx]⟩
  | inv_of x _ =>
    have hx : x = i₀ := Subsingleton.elim x i₀
    exact ⟨-1, by simp [hx]⟩
  | mul u v ihu ihv =>
    rcases ihu with ⟨k₁, rfl⟩
    rcases ihv with ⟨k₂, rfl⟩
    exact ⟨k₁ + k₂, (zpow_add (FreeGroup.of i₀) k₁ k₂).symm⟩

/-- For arbitrary index alphabets `β` (including singletons), if each private marker `a i` lies in
`letterSet (cyclicallyReduce (p i))`, then every `a i` appears in every cyclically reduced
conjugate `c` of `FreeGroup.lift p r`. -/
theorem mem_letterSet_conj_of_private_markers_cyclicallyReduce {α : Type u} {β : Type v}
    [DecidableEq α] [DecidableEq β]
    {r : FreeGroup β} (hcr : FreeGroup.IsCyclicallyReduced r.toWord)
    (hall : ∀ i : β, i ∈ letterSet r)
    {p : β → FreeGroup α} {a : β → α}
    (ha_cr : ∀ i : β, a i ∈ letterSet (cyclicallyReduce (p i)))
    (ha_priv : ∀ i j : β, j ≠ i → a i ∉ letterSet (p j))
    {c : FreeGroup α} (hc_cr : FreeGroup.IsCyclicallyReduced c.toWord)
    (hc_conj : IsConj (FreeGroup.lift p r) c) :
    ∀ i : β, a i ∈ letterSet c := by
  by_cases hnt : Nontrivial β
  · exact mem_letterSet_conj_of_private_markers hcr hall
      (fun i ↦ letterSet_cyclicallyReduce_subset (p i) (ha_cr i)) ha_priv hc_cr hc_conj
  · rw [not_nontrivial_iff_subsingleton] at hnt
    intro i₀
    obtain ⟨k, rfl⟩ := eq_zpow_of_subsingleton i₀ r
    have hk0 : k ≠ 0 := by
      intro h0; subst h0
      have hi₀ := hall i₀
      simp at hi₀
    let q₀ := cyclicallyReduce (p i₀)
    have hq₀_cr : FreeGroup.IsCyclicallyReduced q₀.toWord :=
      isCyclicallyReduced_cyclicallyReduce (p i₀)
    have hzk_cr : FreeGroup.IsCyclicallyReduced (q₀ ^ k).toWord := by
      have hpow_cr : ∀ m : ℕ, FreeGroup.IsCyclicallyReduced (q₀ ^ m).toWord := fun m ↦ by
        have hrep := hq₀_cr.flatten_replicate m
        rw [toWord_pow_eq_reduce_replicate, hrep.isReduced.reduce_eq]
        exact hrep
      cases k with
      | ofNat m => exact hpow_cr m
      | negSucc m =>
        rw [zpow_negSucc, FreeGroup.toWord_inv]
        exact isCyclicallyReduced_invRev (hpow_cr (m + 1))
    have hlift_eq : FreeGroup.lift p (FreeGroup.of i₀ ^ k) = (p i₀) ^ k := by simp
    have hconj_q : IsConj ((p i₀) ^ k) (q₀ ^ k) := by
      rcases isConj_iff.mp (isConj_cyclicallyReduce (p i₀)) with ⟨u, hu⟩
      refine isConj_iff.mpr ⟨u, ?_⟩
      change u * (p i₀) ^ k * u⁻¹ = (cyclicallyReduce (p i₀)) ^ k
      rw [← hu, conj_zpow]
    have hconj_qc : IsConj (q₀ ^ k) c :=
      hconj_q.symm.trans (hlift_eq ▸ hc_conj)
    rw [letterSet_eq_of_isCyclicallyReduced_of_isConj hc_cr hzk_cr hconj_qc.symm,
      letterSet_zpow_eq hk0]
    exact ha_cr i₀

/-- For arbitrary index alphabets `β` (without cyclic reduction of pieces or nontriviality of `β`),
if `r : FreeGroup β` is cyclically reduced and contains every letter of `β`, then every private
marker `a i` appears in the freely reduced word `FreeGroup.lift p r`. -/
theorem mem_letterSet_lift_of_private_markers {α : Type u} {β : Type v}
    [DecidableEq α] [DecidableEq β]
    {r : FreeGroup β} (hcr : FreeGroup.IsCyclicallyReduced r.toWord)
    (hall : ∀ i : β, i ∈ letterSet r)
    {p : β → FreeGroup α} {a : β → α}
    (ha_mem : ∀ i : β, a i ∈ letterSet (p i))
    (ha_priv : ∀ i j : β, j ≠ i → a i ∉ letterSet (p j)) :
    ∀ i : β, a i ∈ letterSet (FreeGroup.lift p r) := by
  by_cases hnt : Nontrivial β
  · intro i
    exact letterSet_cyclicallyReduce_subset _
      (mem_letterSet_cyclicallyReduce_lift_of_private_markers hcr hall ha_mem ha_priv i)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    intro i₀
    obtain ⟨k, rfl⟩ := eq_zpow_of_subsingleton i₀ r
    have hk0 : k ≠ 0 := by
      intro h0; subst h0
      have hi₀ := hall i₀
      simp at hi₀
    rw [map_zpow, FreeGroup.lift_apply_of, letterSet_zpow_eq hk0]
    exact ha_mem i₀

/-- Counterexample on a single-letter alphabet `β = Unit`: for `r = of ()` and
`p () = of true * of false * (of true)⁻¹` with private marker `a () = true`, `r` is cyclically
reduced and uses every letter of `Unit`, yet `true` disappears in
`cyclicallyReduce (FreeGroup.lift p r) = of false`. -/
theorem lettersappear_single_letter_counterexample :
    let r : FreeGroup Unit := FreeGroup.of ()
    let p : Unit → FreeGroup Bool :=
      fun _ ↦ FreeGroup.of true * FreeGroup.of false * (FreeGroup.of true)⁻¹
    let a : Unit → Bool := fun _ ↦ true
    FreeGroup.IsCyclicallyReduced r.toWord ∧
      (∀ i : Unit, i ∈ letterSet r) ∧
      (∀ i : Unit, a i ∈ letterSet (p i)) ∧
      (∀ i j : Unit, j ≠ i → a i ∉ letterSet (p j)) ∧
      a () ∉ letterSet (cyclicallyReduce (FreeGroup.lift p r)) := by
  refine ⟨FreeGroup.IsCyclicallyReduced.singleton, ?_, ?_, ?_, ?_⟩
  · intro ⟨⟩; simp
  · intro ⟨⟩; rw [mem_letterSet_iff]; decide
  · intro ⟨⟩ ⟨⟩ hne; exact (hne rfl).elim
  · rw [FreeGroup.lift_apply_of]
    have hconj : IsConj (cyclicallyReduce
        (FreeGroup.of true * FreeGroup.of false * (FreeGroup.of true)⁻¹))
        (FreeGroup.of false) :=
      (isConj_cyclicallyReduce _).symm.trans
        (isConj_iff.mpr ⟨(FreeGroup.of true)⁻¹, by simp [mul_assoc]⟩)
    have hcr_f : FreeGroup.IsCyclicallyReduced (FreeGroup.of false).toWord := by
      rw [FreeGroup.toWord_of]
      exact FreeGroup.IsCyclicallyReduced.singleton
    rw [letterSet_eq_of_isCyclicallyReduced_of_isConj
      (isCyclicallyReduced_cyclicallyReduce _) hcr_f hconj]
    simp

end Papers.arxiv_2103_02995
end
