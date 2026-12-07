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
public import PaperLib.GroupTheory.OneRelator.Homology
public import Mathlib.GroupTheory.Coprod.Basic

import PaperLib.GroupTheory.Pushout.Amalgamated
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.PresentedGroup

/-!
# Section 3 (Part 2B): Families Free for Substitutions into Arbitrary Presentations

Formalizes conditions `(F1)`–`(F3)` (L1409–1421), Theorem 3.14 (L1430–1528), and Corollary 3.15
(L1532–1545) of Gray and Ruškuc, *On groups of units of special and
one-relator inverse monoids* (`arXiv:2103.02995v2`), under standard Lean axioms.

## Main declarations

- `IsGeneratorPowerFamily`, `IsDisjointSupportFamily`, `HasTriangularSingleMarkers`:
  nonzero powers of distinct generators `(F1)`, nontrivial words over pairwise disjoint
  subalphabets `(F2)`, and families admitting triangular single-occurrence marker letters `(F3)`.
- `isDisjointSupportFamily_iff_exists_subalphabets`,
  `IsGeneratorPowerFamily.isDisjointSupportFamily`: equivalence of reduced-word disjointness with
  pairwise disjoint subalphabets, and the implication `(F1) → (F2)`.
- `freeForAllPresentations_of_disjointSupport`, `freeForAllPresentations_of_generatorPowers`,
  `presentedGroup_mulEquiv_coprod_of_triangularSingleMarkers`,
  `freeForAllPresentations_of_triangularSingleMarkers`,
  `freeForAllPresentations_of_F1_or_F2_or_F3`: Theorem 3.14 showing that any family satisfying
  `(F1)`, `(F2)`, or `(F3)` is free for substitution into every group presentation (along with the
  explicit free-product decomposition `Gp⟨A | R(p)⟩ ≃* Gp⟨X | R⟩ ∗ F_{A \ {a_i}}` in case `(F3)`),
  and the corresponding `FreeForOneRelator` specializations.
- `units_mulEquiv_sandwiched_of_freeForAllPresentations`,
  `units_mulEquiv_presentedGroup_of_freeForAllPresentations`,
  `units_mulEquiv_sandwiched_of_F1_or_F2_or_F3`,
  `units_mulEquiv_presentedGroup_of_F1_or_F2_or_F3`,
  `units_singleton_mulEquiv_sandwiched_of_F1_or_F2_or_F3`,
  `units_singleton_mulEquiv_presentedGroup_of_F1_or_F2_or_F3`,
  `isOneRelatorGroup_units_of_F1_or_F2_or_F3`: Corollary 3.15 giving presentations of the group of
  units of an arbitrary special inverse monoid (and its one-relator specialization) when the
  minimal-piece subgroup admits a free basis satisfying `(F1)`, `(F2)`, or `(F3)`.

## Source correspondence

- Conditions `(F1)` (L1412–1414), `(F2)` (L1416–1417), and
  `(F3)` (L1419–1420) in `main.tex` (with
  nontriviality `p i ≠ 1` in `(F1)`/`(F2)`, matching `{p_i}` being a free basis and Magnus–Karrass–
  Solitar Corollary 4.4.11 at L1468).
- Theorem 3.14 (L1430–1528) and equations `(19)` (L1443–1444),
  `(20)` (L1501–1502), `(21)` (L1506–1507), and `(22)`
  (L1511–1513).
- Corollary 3.15 (L1532–1545); note the harmless prose slip writing
  "generators `$A$`" at L1535 for the basis-indexed generators `$\{x_1, \dots, x_n\}$` explicitly
  displayed in L1539.
-/

public section

namespace Papers.arxiv_2103_02995

open PaperLib
open scoped Monoid.Coprod

universe u v w

/-! ## 1. Conditions `(F1)`, `(F2)`, and `(F3)` (L1409–1421) -/

/-- A family `p : β → FreeGroup α` consists of nonzero powers of distinct generators from `α`. -/
def IsGeneratorPowerFamily {α : Type u} {β : Type v} (p : β → FreeGroup α) : Prop :=
  ∃ (a : β → α) (k : β → ℤ),
    Function.Injective a ∧ (∀ i : β, k i ≠ 0) ∧ ∀ i : β, p i = FreeGroup.of (a i) ^ k i

/-- Definitional unfolding of `IsGeneratorPowerFamily`. -/
theorem isGeneratorPowerFamily_def {α : Type u} {β : Type v} (p : β → FreeGroup α) :
    IsGeneratorPowerFamily p =
      ∃ (a : β → α) (k : β → ℤ),
        Function.Injective a ∧ (∀ i : β, k i ≠ 0) ∧ ∀ i : β, p i = FreeGroup.of (a i) ^ k i := by
  rfl

@[simp] theorem isGeneratorPowerFamily_iff {α : Type u} {β : Type v} {p : β → FreeGroup α} :
    IsGeneratorPowerFamily p ↔
      ∃ (a : β → α) (k : β → ℤ),
        Function.Injective a ∧ (∀ i : β, k i ≠ 0) ∧ ∀ i : β, p i = FreeGroup.of (a i) ^ k i := by
  rw [isGeneratorPowerFamily_def]

/-- A family `p : β → FreeGroup α` consists of nontrivial words over pairwise disjoint
subalphabets of `α`. -/
def IsDisjointSupportFamily {α : Type u} [DecidableEq α] {β : Type v}
    (p : β → FreeGroup α) : Prop :=
  (∀ i : β, p i ≠ 1) ∧
    Pairwise fun i j : β ↦
      Disjoint {a : α | a ∈ (p i).toWord.map Prod.fst}
        {a : α | a ∈ (p j).toWord.map Prod.fst}

/-- Definitional unfolding of `IsDisjointSupportFamily`. -/
theorem isDisjointSupportFamily_def {α : Type u} [DecidableEq α] {β : Type v}
    (p : β → FreeGroup α) :
    IsDisjointSupportFamily p =
      ((∀ i : β, p i ≠ 1) ∧
        Pairwise fun i j : β ↦
          Disjoint {a : α | a ∈ (p i).toWord.map Prod.fst}
            {a : α | a ∈ (p j).toWord.map Prod.fst}) := by
  rfl

@[simp] theorem isDisjointSupportFamily_iff {α : Type u} [DecidableEq α] {β : Type v}
    {p : β → FreeGroup α} :
    IsDisjointSupportFamily p ↔
      (∀ i : β, p i ≠ 1) ∧
        Pairwise fun i j : β ↦
          Disjoint {a : α | a ∈ (p i).toWord.map Prod.fst}
            {a : α | a ∈ (p j).toWord.map Prod.fst} := by
  rw [isDisjointSupportFamily_def]

/-- `IsDisjointSupportFamily p` holds if and only if each `p i` is nontrivial and there exists a
pairwise disjoint family of subalphabets `A : β → Set α` containing the reduced-word letters of
`p i`. -/
theorem isDisjointSupportFamily_iff_exists_subalphabets {α : Type u} [DecidableEq α] {β : Type v}
    {p : β → FreeGroup α} :
    IsDisjointSupportFamily p ↔
      (∀ i : β, p i ≠ 1) ∧
        ∃ A : β → Set α,
          Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
          ∀ i : β, {a : α | a ∈ (p i).toWord.map Prod.fst} ⊆ A i := by
  rw [isDisjointSupportFamily_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨_, h, fun _ ↦ subset_rfl⟩, ?_⟩
  rintro ⟨A, hA, hsub⟩ i j hij
  exact (hA hij).mono (hsub i) (hsub j)

/-- A family `p : β → FreeGroup α` indexed by an ordered type `β` admits triangular
single-occurrence marker letters if for every `i : β` there exists a letter `a i : α` appearing
precisely once in the reduced word `(p i).toWord` and not appearing in `(p j).toWord` for any
`j < i`. -/
def HasTriangularSingleMarkers {α : Type u} [DecidableEq α] {β : Type v} [LT β]
    (p : β → FreeGroup α) : Prop :=
  ∃ a : β → α,
    (∀ i : β, ((p i).toWord.map Prod.fst).count (a i) = 1) ∧
    ∀ ⦃i j : β⦄, j < i → a i ∉ (p j).toWord.map Prod.fst

/-- Definitional unfolding of `HasTriangularSingleMarkers`. -/
theorem hasTriangularSingleMarkers_def {α : Type u} [DecidableEq α] {β : Type v} [LT β]
    (p : β → FreeGroup α) :
    HasTriangularSingleMarkers p =
      ∃ a : β → α,
        (∀ i : β, ((p i).toWord.map Prod.fst).count (a i) = 1) ∧
        ∀ ⦃i j : β⦄, j < i → a i ∉ (p j).toWord.map Prod.fst := by
  rfl

@[simp] theorem hasTriangularSingleMarkers_iff {α : Type u} [DecidableEq α] {β : Type v} [LT β]
    {p : β → FreeGroup α} :
    HasTriangularSingleMarkers p ↔
      ∃ a : β → α,
        (∀ i : β, ((p i).toWord.map Prod.fst).count (a i) = 1) ∧
        ∀ ⦃i j : β⦄, j < i → a i ∉ (p j).toWord.map Prod.fst := by
  rw [hasTriangularSingleMarkers_def]

private lemma of_zpow_ne_one {α : Type u} (a₀ : α) {k : ℤ} (hk : k ≠ 0) :
    FreeGroup.of a₀ ^ k ≠ 1 := by
  classical
  let ε : α → Multiplicative ℤ := fun x ↦ if x = a₀ then Multiplicative.ofAdd 1 else 1
  intro h1
  have heval : FreeGroup.lift ε (FreeGroup.of a₀ ^ k) = 1 := by rw [h1, map_one]
  rw [map_zpow, FreeGroup.lift_apply_of] at heval
  simp only [ε, ↓reduceIte] at heval
  have hk0 : Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ℤ)) ^ k) = 0 :=
    congrArg Multiplicative.toAdd heval
  rw [toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one] at hk0
  exact hk hk0

private lemma mem_map_fst_toWord_pow {α : Type u} [DecidableEq α] (g : FreeGroup α) :
    ∀ {n : ℕ} {x : α}, x ∈ (g ^ n).toWord.map Prod.fst → x ∈ g.toWord.map Prod.fst
  | 0, _, hx => by simp at hx
  | n + 1, x, hx => by
    rw [pow_succ] at hx
    have hsub := ((FreeGroup.toWord_mul_sublist (g ^ n) g).map Prod.fst).subset hx
    rw [List.map_append, List.mem_append] at hsub
    rcases hsub with h₁ | h₂
    · exact mem_map_fst_toWord_pow g h₁
    · exact h₂

private lemma mem_map_fst_toWord_zpow {α : Type u} [DecidableEq α] (g : FreeGroup α) :
    ∀ {k : ℤ} {x : α}, x ∈ (g ^ k).toWord.map Prod.fst → x ∈ g.toWord.map Prod.fst
  | Int.ofNat n, _, hx => mem_map_fst_toWord_pow g hx
  | Int.negSucc n, x, hx => by
    rw [zpow_negSucc, FreeGroup.toWord_inv] at hx
    have hrev : (FreeGroup.invRev (g ^ (n + 1)).toWord).map Prod.fst =
        ((g ^ (n + 1)).toWord.map Prod.fst).reverse := by
      simp [FreeGroup.invRev]
    rw [hrev, List.mem_reverse] at hx
    exact mem_map_fst_toWord_pow g hx

/-- Every family of nonzero powers of distinct generators satisfies `IsDisjointSupportFamily`. -/
theorem IsGeneratorPowerFamily.isDisjointSupportFamily {α : Type u} [DecidableEq α] {β : Type v}
    {p : β → FreeGroup α} (hp : IsGeneratorPowerFamily p) :
    IsDisjointSupportFamily p := by
  rw [isDisjointSupportFamily_iff]
  rcases hp with ⟨a, k, ha, hk, hp_eq⟩
  refine ⟨fun i ↦ hp_eq i ▸ of_zpow_ne_one (a i) (hk i), fun i j hij ↦ ?_⟩
  dsimp only
  rw [Set.disjoint_left]
  intro x hxi hxj
  rw [Set.mem_ofPred, hp_eq i] at hxi
  rw [Set.mem_ofPred, hp_eq j] at hxj
  have hi' := mem_map_fst_toWord_zpow (FreeGroup.of (a i)) hxi
  have hj' := mem_map_fst_toWord_zpow (FreeGroup.of (a j)) hxj
  rw [FreeGroup.toWord_of, List.map_singleton, List.mem_singleton] at hi' hj'
  exact hij (ha (hi'.symm.trans hj'))

/-! ## 2. Subtype Lifting, Free-Group Equivalences, and Compactness Helpers -/

private def liftWordToSubtype {α : Type u} (P : α → Prop) :
    ∀ (L : List (α × Bool)), (∀ x ∈ L, P x.1) → FreeGroup {a : α // P a}
  | [], _ => 1
  | (a, b) :: tl, h =>
    cond b (FreeGroup.of ⟨a, h (a, b) List.mem_cons_self⟩)
        (FreeGroup.of ⟨a, h (a, b) List.mem_cons_self⟩)⁻¹ *
      liftWordToSubtype P tl (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

private lemma map_liftWordToSubtype {α : Type u} (P : α → Prop) (L : List (α × Bool))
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

private def liftToSubtype {α : Type u} [DecidableEq α] (P : α → Prop) (g : FreeGroup α)
    (hg : ∀ a ∈ g.toWord.map Prod.fst, P a) : FreeGroup {a : α // P a} :=
  liftWordToSubtype P g.toWord (fun x hx ↦ hg x.1 (List.mem_map_of_mem hx))

private lemma map_liftToSubtype {α : Type u} [DecidableEq α] (P : α → Prop) (g : FreeGroup α)
    (hg : ∀ a ∈ g.toWord.map Prod.fst, P a) :
    FreeGroup.map Subtype.val (liftToSubtype P g hg) = g := by
  rw [liftToSubtype, map_liftWordToSubtype, FreeGroup.mk_toWord]

private lemma map_fst_toWord_liftToSubtype {α : Type u} [DecidableEq α] (P : α → Prop)
    (g : FreeGroup α) (hg : ∀ a ∈ g.toWord.map Prod.fst, P a) :
    ((liftToSubtype P g hg).toWord.map Prod.fst).map Subtype.val = g.toWord.map Prod.fst := by
  have h := congrArg (List.map Prod.fst)
    (FreeGroup.toWord_map_of_injective Subtype.val_injective (liftToSubtype P g hg))
  rw [map_liftToSubtype, List.map_map] at h
  rw [List.map_map]
  exact h.symm

private def presentedGroupHomOfFreeGroupHom {γ : Type v} {α : Type u}
    (Θ : FreeGroup γ →* FreeGroup α) {R : Set (FreeGroup γ)} {S : Set (FreeGroup α)}
    (hRS : Θ '' R ⊆ S) : PresentedGroup R →* PresentedGroup S :=
  PresentedGroup.toGroup (f := fun c ↦ PresentedGroup.mk S (Θ (FreeGroup.of c))) (by
    intro r hr
    have hlift : FreeGroup.lift (fun c : γ ↦ PresentedGroup.mk S (Θ (FreeGroup.of c))) =
        (PresentedGroup.mk S).comp Θ := by ext c; simp
    rw [hlift, MonoidHom.comp_apply]
    exact PresentedGroup.one_of_mem (hRS ⟨r, hr, rfl⟩))

private lemma presentedGroupHomOfFreeGroupHom_mk {γ : Type v} {α : Type u}
    (Θ : FreeGroup γ →* FreeGroup α) {R : Set (FreeGroup γ)} {S : Set (FreeGroup α)}
    (hRS : Θ '' R ⊆ S) (g : FreeGroup γ) :
    presentedGroupHomOfFreeGroupHom Θ hRS (PresentedGroup.mk R g) =
      PresentedGroup.mk S (Θ g) := by
  rw [presentedGroupHomOfFreeGroupHom, PresentedGroup.toGroup_mk]
  have hlift : FreeGroup.lift (fun c : γ ↦ PresentedGroup.mk S (Θ (FreeGroup.of c))) =
      (PresentedGroup.mk S).comp Θ := by ext c; simp
  rw [hlift, MonoidHom.comp_apply]

private def presentedGroupEquivOfFreeGroupEquiv {γ : Type v} {α : Type u}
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
        (presentedGroupHomOfFreeGroupHom Θ.toMonoidHom h₁ (PresentedGroup.mk R (FreeGroup.of c))) =
        PresentedGroup.mk R (FreeGroup.of c)
      rw [presentedGroupHomOfFreeGroupHom_mk, presentedGroupHomOfFreeGroupHom_mk]; simp)
    (by
      apply PresentedGroup.ext; intro a
      change presentedGroupHomOfFreeGroupHom Θ.toMonoidHom h₁
        (presentedGroupHomOfFreeGroupHom Θ.symm.toMonoidHom h₂
          (PresentedGroup.mk S (FreeGroup.of a))) = PresentedGroup.mk S (FreeGroup.of a)
      rw [presentedGroupHomOfFreeGroupHom_mk, presentedGroupHomOfFreeGroupHom_mk]; simp)

private lemma presentedGroupEquivOfFreeGroupEquiv_mk {γ : Type v} {α : Type u}
    (Θ : FreeGroup γ ≃* FreeGroup α) {R : Set (FreeGroup γ)} {S : Set (FreeGroup α)}
    (hRS : Θ '' R = S) (g : FreeGroup γ) :
    presentedGroupEquivOfFreeGroupEquiv Θ hRS (PresentedGroup.mk R g) =
      PresentedGroup.mk S (Θ g) :=
  presentedGroupHomOfFreeGroupHom_mk Θ.toMonoidHom hRS.subset g

private def presentedGroupSumInlToCoprodHom {β : Type v} {γ : Type u} (R : Set (FreeGroup β)) :
    PresentedGroup (FreeGroup.map (Sum.inl : β → β ⊕ γ) '' R) →*
      PresentedGroup R ∗ FreeGroup γ :=
  PresentedGroup.toGroup
    (f := Sum.elim (fun b ↦ Monoid.Coprod.inl (PresentedGroup.of b))
      (fun c ↦ Monoid.Coprod.inr (FreeGroup.of c)))
    (by
      rintro _ ⟨r, hr, rfl⟩
      have hf_inl : (FreeGroup.lift
          (Sum.elim (fun b : β ↦ (Monoid.Coprod.inl (PresentedGroup.of b) :
              PresentedGroup R ∗ FreeGroup γ))
            (fun c : γ ↦ Monoid.Coprod.inr (FreeGroup.of c)))).comp (FreeGroup.map Sum.inl) =
          Monoid.Coprod.inl.comp (PresentedGroup.mk R) := by ext b; simp [PresentedGroup.of]
      calc FreeGroup.lift _ (FreeGroup.map Sum.inl r)
          = ((FreeGroup.lift _).comp (FreeGroup.map Sum.inl)) r := rfl
        _ = Monoid.Coprod.inl (PresentedGroup.mk R r) := by rw [hf_inl, MonoidHom.comp_apply]
        _ = 1 := by rw [PresentedGroup.one_of_mem hr, map_one])

private def presentedGroupSumInlEquivCoprod {β : Type v} {γ : Type u} (R : Set (FreeGroup β)) :
    PresentedGroup (FreeGroup.map (Sum.inl : β → β ⊕ γ) '' R) ≃*
      PresentedGroup R ∗ FreeGroup γ :=
  let gInl : PresentedGroup R →* PresentedGroup (FreeGroup.map (Sum.inl : β → β ⊕ γ) '' R) :=
    presentedGroupHomOfFreeGroupHom (FreeGroup.map Sum.inl) subset_rfl
  let gInr : FreeGroup γ →* PresentedGroup (FreeGroup.map (Sum.inl : β → β ⊕ γ) '' R) :=
    FreeGroup.lift fun c ↦ PresentedGroup.of (Sum.inr c)
  MonoidHom.toMulEquiv (presentedGroupSumInlToCoprodHom R) (Monoid.Coprod.lift gInl gInr)
    (by
      apply PresentedGroup.ext; rintro (b | c)
      · change Monoid.Coprod.lift gInl gInr
          (presentedGroupSumInlToCoprodHom R (PresentedGroup.of (Sum.inl b))) =
          PresentedGroup.of (Sum.inl b)
        rw [presentedGroupSumInlToCoprodHom, PresentedGroup.toGroup.of]
        simp [gInl, presentedGroupHomOfFreeGroupHom, PresentedGroup.of]
      · change Monoid.Coprod.lift gInl gInr
          (presentedGroupSumInlToCoprodHom R (PresentedGroup.of (Sum.inr c))) =
          PresentedGroup.of (Sum.inr c)
        rw [presentedGroupSumInlToCoprodHom, PresentedGroup.toGroup.of]; simp [gInr])
    (by
      apply Monoid.Coprod.hom_ext
      · apply PresentedGroup.ext; intro b
        change presentedGroupSumInlToCoprodHom R (Monoid.Coprod.lift gInl gInr
          (Monoid.Coprod.inl (PresentedGroup.of b))) = Monoid.Coprod.inl (PresentedGroup.of b)
        simp [gInl, presentedGroupHomOfFreeGroupHom, presentedGroupSumInlToCoprodHom,
          PresentedGroup.of]
      · ext c
        change presentedGroupSumInlToCoprodHom R (Monoid.Coprod.lift gInl gInr
          (Monoid.Coprod.inr (FreeGroup.of c))) = Monoid.Coprod.inr (FreeGroup.of c)
        simp [gInr, presentedGroupSumInlToCoprodHom])

private lemma presentedGroupSumInlEquivCoprod_of_inl {β : Type v} {γ : Type u}
    (R : Set (FreeGroup β)) (b : β) :
    presentedGroupSumInlEquivCoprod (γ := γ) R (PresentedGroup.of (Sum.inl b)) =
      Monoid.Coprod.inl (PresentedGroup.of b) := by
  change presentedGroupSumInlToCoprodHom R (PresentedGroup.of (Sum.inl b)) = _
  rw [presentedGroupSumInlToCoprodHom, PresentedGroup.toGroup.of]
  rfl

private lemma freeForSubstitutionFreeGroup_comp_equiv {α : Type u} {β : Type v} {γ : Type w}
    (e : γ ≃ β) {p : β → FreeGroup α} (hp : FreeForAllPresentations (p ∘ e)) :
    FreeForAllPresentations p := by
  rw [freeForAllPresentations_iff] at hp ⊢
  intro R
  rw [freeForSubstitutionFreeGroup_iff]
  let R' : Set (FreeGroup γ) := FreeGroup.freeGroupCongr e.symm '' R
  have hlift : (FreeGroup.lift (p ∘ e)).comp (FreeGroup.freeGroupCongr e.symm).toMonoidHom =
      FreeGroup.lift p := by ext b; simp
  have himg : FreeGroup.lift (p ∘ e) '' R' = FreeGroup.lift p '' R := by
    ext w; simp only [R', Set.mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨r, hr, hw⟩ ↦ ⟨r, hr, hw ▸ (DFunLike.congr_fun hlift r).symm⟩,
      fun ⟨r, hr, hw⟩ ↦ ⟨r, hr, hw ▸ DFunLike.congr_fun hlift r⟩⟩
  let eDom := presentedGroupEquivOfFreeGroupEquiv (FreeGroup.freeGroupCongr e.symm) (R := R) rfl
  let eCod := PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure himg)
  have hcomm : freeForSubstFreeGroupHom p R =
      eCod.toMonoidHom.comp ((freeForSubstFreeGroupHom (p ∘ e) R').comp eDom.toMonoidHom) := by
    apply PresentedGroup.ext; intro b
    change freeForSubstFreeGroupHom p R (PresentedGroup.of b) =
      eCod (freeForSubstFreeGroupHom (p ∘ e) R' (eDom (PresentedGroup.mk R (FreeGroup.of b))))
    rw [freeForSubstFreeGroupHom_of, presentedGroupEquivOfFreeGroupEquiv_mk,
      freeForSubstFreeGroupHom_mk, PresentedGroup.equivOfNormalClosureEq_mk]; simp
  rw [hcomm, MonoidHom.coe_comp, MonoidHom.coe_comp]
  exact eCod.injective.comp ((freeForSubstitutionFreeGroup_iff.mp (hp R')).comp eDom.injective)

private lemma exists_list_subset_normalClosure {G : Type*} [Group G] {S : Set G} {w : G}
    (hw : w ∈ Subgroup.normalClosure S) :
    ∃ L : List G, (∀ s ∈ L, s ∈ S) ∧ w ∈ Subgroup.normalClosure {s : G | s ∈ L} := by
  let K : Subgroup G :=
    { carrier := {x : G | ∃ L : List G, (∀ s ∈ L, s ∈ S) ∧
        x ∈ Subgroup.normalClosure {s : G | s ∈ L}}
      one_mem' := ⟨[], by simp, Subgroup.one_mem _⟩
      mul_mem' := by
        rintro x y ⟨L₁, hL₁, hx⟩ ⟨L₂, hL₂, hy⟩
        exact ⟨L₁ ++ L₂, fun s hs ↦ (List.mem_append.mp hs).elim (hL₁ s) (hL₂ s),
          Subgroup.mul_mem _
            (Subgroup.normalClosure_mono (fun _ hs ↦ List.mem_append_left _ hs) hx)
            (Subgroup.normalClosure_mono (fun _ hs ↦ List.mem_append_right _ hs) hy)⟩
      inv_mem' := by rintro x ⟨L, hL, hx⟩; exact ⟨L, hL, Subgroup.inv_mem _ hx⟩ }
  have hK_norm : K.Normal :=
    ⟨by rintro x ⟨L, hL, hx⟩ g; exact ⟨L, hL, Subgroup.normalClosure_normal.conj_mem x hx g⟩⟩
  have hle : Subgroup.normalClosure S ≤ K :=
    Subgroup.normalClosure_le_normal fun s hs ↦
      ⟨[s], by simp [hs], Subgroup.subset_normalClosure (by simp)⟩
  exact hle hw

private lemma lift_image_list {α : Type*} {β : Type*} (f : β → α) {R : Set β} :
    ∀ (L : List α), (∀ s ∈ L, s ∈ f '' R) →
      ∃ L₀ : List β, (∀ r ∈ L₀, r ∈ R) ∧ {s : α | s ∈ L} ⊆ f '' {r : β | r ∈ L₀}
  | [], _ => ⟨[], by simp, by simp⟩
  | s :: tl, h => by
    rcases h s List.mem_cons_self with ⟨r, hr, rfl⟩
    rcases lift_image_list f tl (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)) with ⟨L₀, hL₀, hsub⟩
    refine ⟨r :: L₀, fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hr) (hL₀ x), fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨r, List.mem_cons_self, rfl⟩
    · rcases hsub hx' with ⟨r', hr', rfl⟩
      exact ⟨r', List.mem_cons_of_mem _ hr', rfl⟩

private lemma freeForAllPresentations_of_finset {α : Type u} {β : Type v} {p : β → FreeGroup α}
    (hfin : ∀ B : Finset β, FreeForAllPresentations (fun x : B ↦ p x.1)) :
    FreeForAllPresentations p := by
  classical
  rw [freeForAllPresentations_iff]; intro R
  rw [freeForSubstitutionFreeGroup_iff, ← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro k hk
  induction k using QuotientGroup.induction_on with
  | H g =>
    change freeForSubstFreeGroupHom p R (PresentedGroup.mk R g) = 1 at hk
    rw [freeForSubstFreeGroupHom_mk] at hk
    obtain ⟨L, hL, hgL⟩ := exists_list_subset_normalClosure ((QuotientGroup.eq_one_iff _).mp hk)
    obtain ⟨L₀, hL₀, hsubL⟩ := lift_image_list (FreeGroup.lift p) L hL
    have hgL₀ : FreeGroup.lift p g ∈
        Subgroup.normalClosure (FreeGroup.lift p '' {r : FreeGroup β | r ∈ L₀}) :=
      Subgroup.normalClosure_mono hsubL hgL
    let B : Finset β :=
      (g.toWord.map Prod.fst ++ (L₀.flatMap fun r ↦ r.toWord.map Prod.fst)).toFinset
    have hgB_mem : ∀ b ∈ g.toWord.map Prod.fst, b ∈ B := fun b hb ↦
      List.mem_toFinset.mpr (List.mem_append_left _ hb)
    let gB : FreeGroup B := liftToSubtype (· ∈ B) g hgB_mem
    have hgB_map : FreeGroup.map Subtype.val gB = g := map_liftToSubtype (· ∈ B) g hgB_mem
    let rB : {r : FreeGroup β // r ∈ L₀} → FreeGroup B := fun q ↦
      liftToSubtype (· ∈ B) q.1 fun b hb ↦
        List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q.1, q.2, hb⟩))
    have hrB_map : ∀ q : {r : FreeGroup β // r ∈ L₀}, FreeGroup.map Subtype.val (rB q) = q.1 :=
      fun q ↦ map_liftToSubtype _ q.1 _
    let RB : Set (FreeGroup B) := Set.range rB
    let pB : B → FreeGroup α := fun x ↦ p x.1
    have hcomp_lift : (FreeGroup.lift p).comp (FreeGroup.map Subtype.val) = FreeGroup.lift pB := by
      ext x; simp [pB]
    have himg_RB : FreeGroup.lift pB '' RB = FreeGroup.lift p '' {r : FreeGroup β | r ∈ L₀} := by
      ext w; simp only [RB, Set.mem_image, Set.mem_range, exists_exists_eq_and, Set.mem_ofPred]
      refine ⟨fun ⟨q, hq⟩ ↦ ⟨q.1, q.2, ?_⟩, fun ⟨r, hr, hw⟩ ↦ ⟨⟨r, hr⟩, ?_⟩⟩
      · rw [← hq, ← hcomp_lift, MonoidHom.comp_apply, hrB_map]
      · rw [← hw, ← hcomp_lift, MonoidHom.comp_apply, hrB_map]
    have hmk_B : freeForSubstFreeGroupHom pB RB (PresentedGroup.mk RB gB) = 1 := by
      rw [freeForSubstFreeGroupHom_mk, himg_RB,
        show FreeGroup.lift pB gB = FreeGroup.lift p g by
          rw [← hcomp_lift, MonoidHom.comp_apply, hgB_map]]
      exact (QuotientGroup.eq_one_iff _).mpr hgL₀
    have hinjB : Function.Injective (freeForSubstFreeGroupHom pB RB) :=
      freeForSubstitutionFreeGroup_iff.mp ((freeForAllPresentations_iff.mp (hfin B)) RB)
    have hgB_nc : gB ∈ Subgroup.normalClosure RB :=
      (QuotientGroup.eq_one_iff gB).mp (hinjB (hmk_B.trans (map_one _).symm))
    have hle : Subgroup.normalClosure RB ≤
        (Subgroup.normalClosure R).comap (FreeGroup.map Subtype.val) :=
      Subgroup.normalClosure_le_normal (by
        rintro _ ⟨q, rfl⟩
        exact Subgroup.subset_normalClosure (by rw [hrB_map q]; exact hL₀ q.1 q.2))
    have hm := hle hgB_nc
    rw [Subgroup.mem_comap, hgB_map] at hm
    exact (QuotientGroup.eq_one_iff g).mpr hm

/-! ## 3. Theorem 3.14 Part 1: `(F2)` and `(F1)` via Amalgamated Free Products (L1438–1488) -/

private def mkZModOrderHom {H : Type u} [Group H] (x : H) (d : ℕ) (hx : orderOf x = d + 1) :
    Multiplicative (ZMod (d + 1)) →* H where
  toFun z := x ^ ZMod.val (Multiplicative.toAdd z)
  map_one' := by simp
  map_mul' a b := by
    have hmod :
        (ZMod.val (Multiplicative.toAdd a) + ZMod.val (Multiplicative.toAdd b)) % (d + 1) =
          (ZMod.val (Multiplicative.toAdd a) + ZMod.val (Multiplicative.toAdd b)) % orderOf x := by
      rw [hx]
    rw [toAdd_mul, ZMod.val_add, hmod, pow_mod_orderOf, pow_add]

private lemma injective_mkZModOrderHom {H : Type u} [Group H] (x : H) {d : ℕ}
    (hx : orderOf x = d + 1) :
    Function.Injective (mkZModOrderHom x d hx) := by
  intro a b hab
  change x ^ ZMod.val (Multiplicative.toAdd a) = x ^ ZMod.val (Multiplicative.toAdd b) at hab
  have hdvd_le : ∀ {m₁ m₂ : ℕ}, m₂ ≤ m₁ → m₁ < d + 1 → x ^ m₁ = x ^ m₂ → m₁ = m₂ := by
    intro m₁ m₂ hle hlt heq
    have hmul : x ^ (m₁ - m₂) * x ^ m₂ = 1 * x ^ m₂ := by
      rw [← pow_add, Nat.sub_add_cancel hle, one_mul, heq]
    have hdvd : orderOf x ∣ (m₁ - m₂) := orderOf_dvd_of_pow_eq_one (mul_right_cancel hmul)
    rw [hx] at hdvd
    have h0 : m₁ - m₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  have hval_eq : ZMod.val (Multiplicative.toAdd a) = ZMod.val (Multiplicative.toAdd b) := by
    rcases le_total (ZMod.val (Multiplicative.toAdd b))
      (ZMod.val (Multiplicative.toAdd a)) with hle | hle
    · exact hdvd_le hle (ZMod.val_lt _) hab
    · exact (hdvd_le hle (ZMod.val_lt _) hab.symm).symm
  exact Multiplicative.toAdd.injective (ZMod.val_injective (d + 1) hval_eq)

private lemma mkZModOrderHom_one {H : Type u} [Group H] (x : H) {d : ℕ}
    (hx : orderOf x = d + 1) :
    mkZModOrderHom x d hx (Multiplicative.ofAdd 1) = x := by
  change x ^ ZMod.val (1 : ZMod (d + 1)) = x
  rcases d with _ | d'
  · simp [orderOf_eq_one_iff.mp hx]
  · have : Fact (1 < d' + 2) := ⟨by omega⟩
    rw [ZMod.val_one, pow_one]

private lemma exists_cyclic_embedding_of_orderOf_eq {G K : Type u} [Group G] [Group K]
    (g : G) (k : K) (hord : orderOf g = orderOf k) :
    ∃ (C : Type) (_ : Group C) (i₁ : C →* G) (i₂ : C →* K) (c₀ : C),
      Function.Injective i₁ ∧ Function.Injective i₂ ∧ i₁ c₀ = g ∧ i₂ c₀ = k := by
  cases hm : orderOf g with
  | zero =>
    have hk0 : orderOf k = 0 := hord.symm.trans hm
    have hg_inf : ¬ IsOfFinOrder g := by rw [← orderOf_pos_iff, hm]; omega
    have hk_inf : ¬ IsOfFinOrder k := by rw [← orderOf_pos_iff, hk0]; omega
    let mkZHom : ∀ {H : Type u} [Group H], H → (Multiplicative ℤ →* H) := fun x ↦
      { toFun := fun z ↦ x ^ Multiplicative.toAdd z
        map_one' := zpow_zero x
        map_mul' := fun a b ↦ zpow_add x (Multiplicative.toAdd a) (Multiplicative.toAdd b) }
    have hinjZ : ∀ {H : Type u} [Group H] (x : H), ¬ IsOfFinOrder x →
        Function.Injective (mkZHom x) := by
      intro H _ x hx_inf a b hab; by_contra hne
      have hsub : Multiplicative.toAdd a - Multiplicative.toAdd b ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hne (Multiplicative.toAdd.injective h)
      have hzpow : x ^ (Multiplicative.toAdd a - Multiplicative.toAdd b) = 1 := by
        rw [zpow_sub, mul_inv_eq_one]; exact hab
      have hpow : x ^ (Multiplicative.toAdd a - Multiplicative.toAdd b).natAbs = 1 := by
        rcases Int.natAbs_eq (Multiplicative.toAdd a - Multiplicative.toAdd b) with hpos | hneg
        · exact zpow_natCast x _ ▸ (hpos ▸ hzpow)
        · have hinv : (x ^ ((Multiplicative.toAdd a - Multiplicative.toAdd b).natAbs : ℤ))⁻¹ =
              1 := by rw [← zpow_neg, ← hneg]; exact hzpow
          exact zpow_natCast x _ ▸ inv_eq_one.mp hinv
      exact hx_inf (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Int.natAbs_pos.mpr hsub, hpow⟩)
    exact ⟨Multiplicative ℤ, inferInstance, mkZHom g, mkZHom k, Multiplicative.ofAdd 1,
      hinjZ g hg_inf, hinjZ k hk_inf, zpow_one g, zpow_one k⟩
  | succ d =>
    have hk_succ : orderOf k = d + 1 := hord.symm.trans hm
    exact ⟨Multiplicative (ZMod (d + 1)), inferInstance, mkZModOrderHom g d hm,
      mkZModOrderHom k d hk_succ, Multiplicative.ofAdd 1,
      injective_mkZModOrderHom g hm, injective_mkZModOrderHom k hk_succ,
      mkZModOrderHom_one g hm, mkZModOrderHom_one k hk_succ⟩

private lemma orderOf_mk_pow_all {Z : Type u} {w : FreeGroup Z} (hw : w ≠ 1) :
    ∀ m : ℕ, orderOf (PresentedGroup.mk ({w ^ m} : Set (FreeGroup Z)) w) = m
  | 0 => orderOf_eq_zero_iff.mpr (PresentedGroup.not_isOfFinOrder_mk_pow_zero hw)
  | d + 1 => PresentedGroup.orderOf_mk_pow_eq hw (Nat.succ_pos d)

private def optionSubstGen {Y Z : Type u} (w : FreeGroup Z) : Option Y → FreeGroup (Y ⊕ Z)
  | none => FreeGroup.map Sum.inr w
  | some y => FreeGroup.of (Sum.inl y)

private lemma singleGenSubst_injective {Y Z : Type u} (R : Set (FreeGroup (Option Y)))
    {w : FreeGroup Z} (hw : w ≠ 1) :
    Function.Injective (freeForSubstFreeGroupHom (optionSubstGen w) R) := by
  let G : Type u := PresentedGroup R
  let gx : G := PresentedGroup.of none
  let m : ℕ := orderOf gx
  let K : Type u := PresentedGroup ({w ^ m} : Set (FreeGroup Z))
  let kw : K := PresentedGroup.mk ({w ^ m} : Set (FreeGroup Z)) w
  obtain ⟨C, _, i₁, i₂, c₀, hi₁, hi₂, hc₁, hc₂⟩ :=
    exists_cyclic_embedding_of_orderOf_eq gx kw (orderOf_mk_pow_all hw m).symm
  let P := (G ∗ K) ⧸ Group.amalgamationRel i₁ i₂
  let ιG : G →* P := (QuotientGroup.mk' (Group.amalgamationRel i₁ i₂)).comp Monoid.Coprod.inl
  let ιK : K →* P := (QuotientGroup.mk' (Group.amalgamationRel i₁ i₂)).comp Monoid.Coprod.inr
  have hιG_inj : Function.Injective ιG :=
    (Group.isPushoutSquare_quotient_amalgamationRel i₁ i₂).injective_left hi₁ hi₂
  have hgx_eq_kw : ιG gx = ιK kw := by
    rw [← hc₁, ← hc₂]
    have hq : QuotientGroup.mk' (Group.amalgamationRel i₁ i₂)
        (Monoid.Coprod.inl (i₁ c₀) * (Monoid.Coprod.inr (i₂ c₀))⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Group.mul_inv_mem_amalgamationRel i₁ i₂ c₀)
    rwa [map_mul, map_inv, mul_inv_eq_one] at hq
  let f : Y ⊕ Z → P :=
    Sum.elim (fun y ↦ ιG (PresentedGroup.of (some y))) (fun z ↦ ιK (PresentedGroup.of z))
  have hf_inr : (FreeGroup.lift f).comp (FreeGroup.map Sum.inr) =
      ιK.comp (PresentedGroup.mk ({w ^ m} : Set (FreeGroup Z))) := by
    ext z; simp [f, PresentedGroup.of]
  have hf_subst : (FreeGroup.lift f).comp (FreeGroup.lift (optionSubstGen w)) =
      ιG.comp (PresentedGroup.mk R) := by
    ext x; cases x with
    | none =>
      simp only [MonoidHom.comp_apply, optionSubstGen, FreeGroup.lift_apply_of]
      calc FreeGroup.lift f (FreeGroup.map Sum.inr w)
          = ((FreeGroup.lift f).comp (FreeGroup.map Sum.inr)) w := rfl
        _ = ιK kw := by rw [hf_inr, MonoidHom.comp_apply]
        _ = ιG gx := hgx_eq_kw.symm
    | some y => simp [optionSubstGen, f, PresentedGroup.of]
  have hf_rels : ∀ r' ∈ FreeGroup.lift (optionSubstGen w) '' R, FreeGroup.lift f r' = 1 := by
    rintro _ ⟨r, hr, rfl⟩
    calc FreeGroup.lift f (FreeGroup.lift (optionSubstGen w) r)
        = ((FreeGroup.lift f).comp (FreeGroup.lift (optionSubstGen w))) r := rfl
      _ = ιG (PresentedGroup.mk R r) := by rw [hf_subst, MonoidHom.comp_apply]
      _ = 1 := by rw [PresentedGroup.one_of_mem hr, map_one]
  let Ψ : PresentedGroup (FreeGroup.lift (optionSubstGen w) '' R) →* P :=
    PresentedGroup.toGroup hf_rels
  have hcomp : Ψ.comp (freeForSubstFreeGroupHom (optionSubstGen w) R) = ιG := by
    apply PresentedGroup.ext; intro x
    change Ψ (freeForSubstFreeGroupHom (optionSubstGen w) R (PresentedGroup.of x)) =
      (ιG.comp (PresentedGroup.mk R)) (FreeGroup.of x)
    rw [freeForSubstFreeGroupHom_of, PresentedGroup.toGroup_mk]
    simpa only [MonoidHom.comp_apply, FreeGroup.lift_apply_of] using
      DFunLike.congr_fun hf_subst (FreeGroup.of x)
  rw [← hcomp, MonoidHom.coe_comp] at hιG_inj
  exact hιG_inj.of_comp

private lemma substWithPassive_injective_of_disjointSupport :
    ∀ (m : ℕ) {α γ : Type u} [DecidableEq α] {p : Fin m → FreeGroup α},
      IsDisjointSupportFamily p →
      ∀ R : Set (FreeGroup (Fin m ⊕ γ)),
        Function.Injective
          (freeForSubstFreeGroupHom
            (Sum.elim (fun i : Fin m ↦ FreeGroup.map Sum.inl (p i))
              (fun c : γ ↦ FreeGroup.of (Sum.inr c)))
            R)
  | 0, α, γ, _, p, _, R => by
    let subst0 : Fin 0 ⊕ γ → FreeGroup (α ⊕ γ) :=
      Sum.elim (fun i ↦ FreeGroup.map Sum.inl (p i)) (fun c ↦ FreeGroup.of (Sum.inr c))
    let eDom : Fin 0 ⊕ γ ≃ γ :=
      { toFun := Sum.elim Fin.elim0 id, invFun := Sum.inr
        left_inv := fun x ↦ by rcases x with i | _ <;> [exact i.elim0; rfl]
        right_inv := fun _ ↦ rfl }
    let eCod : α ⊕ γ ≃ γ ⊕ α := Equiv.sumComm α γ
    let Rγ : Set (FreeGroup γ) := FreeGroup.freeGroupCongr eDom '' R
    have hlift : (FreeGroup.freeGroupCongr eCod).toMonoidHom.comp (FreeGroup.lift subst0) =
        (FreeGroup.map (Sum.inl : γ → γ ⊕ α)).comp (FreeGroup.freeGroupCongr eDom).toMonoidHom := by
      ext x; rcases x with i | c <;> [exact i.elim0; rfl]
    have himg : FreeGroup.freeGroupCongr eCod '' (FreeGroup.lift subst0 '' R) =
        FreeGroup.map (Sum.inl : γ → γ ⊕ α) '' Rγ := by
      ext w; simp only [Rγ, Set.mem_image, exists_exists_and_eq_and]
      exact ⟨fun ⟨r, hr, hw⟩ ↦ ⟨r, hr, hw ▸ (DFunLike.congr_fun hlift r).symm⟩,
        fun ⟨r, hr, hw⟩ ↦ ⟨r, hr, hw ▸ DFunLike.congr_fun hlift r⟩⟩
    let isoDom := presentedGroupEquivOfFreeGroupEquiv (FreeGroup.freeGroupCongr eDom) (R := R) rfl
    let isoCod := presentedGroupEquivOfFreeGroupEquiv (FreeGroup.freeGroupCongr eCod) himg
    let isoCoprod := presentedGroupSumInlEquivCoprod (γ := α) Rγ
    have hcomm : (isoCoprod.toMonoidHom.comp isoCod.toMonoidHom).comp
        (freeForSubstFreeGroupHom subst0 R) =
        (Monoid.Coprod.inl (N := FreeGroup α)).comp isoDom.toMonoidHom := by
      apply PresentedGroup.ext; rintro (i | c)
      · exact i.elim0
      · change isoCoprod (isoCod
          (freeForSubstFreeGroupHom subst0 R (PresentedGroup.of (Sum.inr c)))) =
          Monoid.Coprod.inl (isoDom (PresentedGroup.mk R (FreeGroup.of (Sum.inr c))))
        rw [freeForSubstFreeGroupHom_of, presentedGroupEquivOfFreeGroupEquiv_mk,
          presentedGroupEquivOfFreeGroupEquiv_mk]
        exact presentedGroupSumInlEquivCoprod_of_inl Rγ c
    have hinj_rhs :
        Function.Injective ((Monoid.Coprod.inl (N := FreeGroup α)).comp isoDom.toMonoidHom) :=
      Monoid.Coprod.inl_injective.comp isoDom.injective
    rw [← hcomm, MonoidHom.coe_comp] at hinj_rhs
    exact hinj_rhs.of_comp
  | m + 1, α, γ, _, p, hp, R => by
    classical
    let S_last : Set α := {a : α | a ∈ (p (Fin.last m)).toWord.map Prod.fst}
    let Z : Type u := {a : α // a ∈ S_last}
    let α' : Type u := {a : α // a ∉ S_last}
    let w : FreeGroup Z := liftToSubtype (· ∈ S_last) (p (Fin.last m)) (fun _ ha ↦ ha)
    have hw_map : FreeGroup.map Subtype.val w = p (Fin.last m) :=
      map_liftToSubtype (· ∈ S_last) (p (Fin.last m)) (fun _ ha ↦ ha)
    have hw_ne : w ≠ 1 := fun h1 ↦ hp.1 (Fin.last m) (by rw [← hw_map, h1, map_one])
    have hp_disj : ∀ j : Fin m, ∀ a ∈ (p (Fin.castSucc j)).toWord.map Prod.fst, a ∉ S_last :=
      fun j _ ha ha_last ↦ Set.disjoint_left.mp (hp.2 (Fin.castSucc_ne_last j)) ha ha_last
    let p' : Fin m → FreeGroup α' := fun j ↦
      liftToSubtype (· ∉ S_last) (p (Fin.castSucc j)) (hp_disj j)
    have hp'_map : ∀ j : Fin m, FreeGroup.map Subtype.val (p' j) = p (Fin.castSucc j) :=
      fun j ↦ map_liftToSubtype (· ∉ S_last) (p (Fin.castSucc j)) (hp_disj j)
    have hp'_disj : IsDisjointSupportFamily p' := by
      rw [isDisjointSupportFamily_iff]
      refine ⟨fun j h1 ↦ hp.1 (Fin.castSucc j) (by rw [← hp'_map j, h1, map_one]),
        fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ ?_⟩
      have hxi' : x.1 ∈ (p (Fin.castSucc i)).toWord.map Prod.fst := by
        rw [← map_fst_toWord_liftToSubtype (· ∉ S_last) (p (Fin.castSucc i)) (hp_disj i)]
        exact List.mem_map_of_mem hxi
      have hxj' : x.1 ∈ (p (Fin.castSucc j)).toWord.map Prod.fst := by
        rw [← map_fst_toWord_liftToSubtype (· ∉ S_last) (p (Fin.castSucc j)) (hp_disj j)]
        exact List.mem_map_of_mem hxj
      exact Set.disjoint_left.mp (hp.2 ((Fin.castSucc_injective m).ne hij)) hxi' hxj'
    let eOptSum : Option (Fin m) ⊕ γ ≃ Option (Fin m ⊕ γ) :=
      { toFun := fun x ↦ match x with
          | Sum.inl none => none
          | Sum.inl (some j) => some (Sum.inl j)
          | Sum.inr c => some (Sum.inr c)
        invFun := fun x ↦ match x with
          | none => Sum.inl none
          | some (Sum.inl j) => Sum.inl (some j)
          | some (Sum.inr c) => Sum.inr c
        left_inv := fun x ↦ by rcases x with (_ | _) | _ <;> rfl
        right_inv := fun x ↦ by rcases x with _ | (_ | _) <;> rfl }
    let eDom : Fin (m + 1) ⊕ γ ≃ Option (Fin m ⊕ γ) :=
      (Equiv.sumCongr finSuccEquivLast (Equiv.refl γ)).trans eOptSum
    let eMid : (Fin m ⊕ γ) ⊕ Z ≃ Fin m ⊕ (γ ⊕ Z) := Equiv.sumAssoc (Fin m) γ Z
    let eOut : α' ⊕ (γ ⊕ Z) ≃ α ⊕ γ :=
      { toFun := fun x ↦ match x with
          | Sum.inl a' => Sum.inl a'.1
          | Sum.inr (Sum.inl c) => Sum.inr c
          | Sum.inr (Sum.inr z) => Sum.inl z.1
        invFun := fun x ↦ match x with
          | Sum.inl a => if ha : a ∈ S_last then Sum.inr (Sum.inr ⟨a, ha⟩) else Sum.inl ⟨a, ha⟩
          | Sum.inr c => Sum.inr (Sum.inl c)
        left_inv := fun x ↦ by
          rcases x with ⟨a, ha⟩ | (c | ⟨z, hz⟩) <;> [simp [ha]; rfl; simp [hz]]
        right_inv := fun x ↦ by
          rcases x with a | c <;> [by_cases ha : a ∈ S_last <;> simp [ha]; rfl] }
    let s₁ : Option (Fin m ⊕ γ) → FreeGroup ((Fin m ⊕ γ) ⊕ Z) := optionSubstGen w
    let s₂ : Fin m ⊕ (γ ⊕ Z) → FreeGroup (α' ⊕ (γ ⊕ Z)) :=
      Sum.elim (fun j ↦ FreeGroup.map Sum.inl (p' j)) (fun cz ↦ FreeGroup.of (Sum.inr cz))
    let sAll : Fin (m + 1) ⊕ γ → FreeGroup (α ⊕ γ) :=
      Sum.elim (fun i ↦ FreeGroup.map Sum.inl (p i)) (fun c ↦ FreeGroup.of (Sum.inr c))
    let R₀ : Set (FreeGroup (Option (Fin m ⊕ γ))) := FreeGroup.freeGroupCongr eDom '' R
    let R₁ : Set (FreeGroup ((Fin m ⊕ γ) ⊕ Z)) := FreeGroup.lift s₁ '' R₀
    let R₁' : Set (FreeGroup (Fin m ⊕ (γ ⊕ Z))) := FreeGroup.freeGroupCongr eMid '' R₁
    let R₂ : Set (FreeGroup (α' ⊕ (γ ⊕ Z))) := FreeGroup.lift s₂ '' R₁'
    have hchain_lift :
        (FreeGroup.freeGroupCongr eOut).toMonoidHom.comp
          ((FreeGroup.lift s₂).comp
            ((FreeGroup.freeGroupCongr eMid).toMonoidHom.comp
              ((FreeGroup.lift s₁).comp (FreeGroup.freeGroupCongr eDom).toMonoidHom))) =
        FreeGroup.lift sAll := by
      have h_eOut_inl : (FreeGroup.freeGroupCongr eOut).toMonoidHom.comp (FreeGroup.map Sum.inl) =
          (FreeGroup.map Sum.inl).comp (FreeGroup.map Subtype.val) := by ext a'; simp [eOut]
      have h_s₂_inr_inr : ((FreeGroup.freeGroupCongr eOut).toMonoidHom.comp
          ((FreeGroup.lift s₂).comp (FreeGroup.freeGroupCongr eMid).toMonoidHom)).comp
          (FreeGroup.map Sum.inr) =
          (FreeGroup.map Sum.inl).comp (FreeGroup.map Subtype.val) := by
        ext z; simp [eMid, s₂, eOut]
      apply FreeGroup.ext_hom; intro x
      rcases eDom.symm.surjective x with ⟨x', rfl⟩
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, FreeGroup.freeGroupCongr_apply,
        FreeGroup.map.of, Equiv.apply_symm_apply]
      rcases x' with _ | (j | c)
      · rw [show eDom.symm none = Sum.inl (Fin.last m) by simp [eDom, eOptSum]]
        simp only [s₁, optionSubstGen, sAll, Sum.elim_inl, FreeGroup.lift_apply_of]
        calc FreeGroup.freeGroupCongr eOut
              (FreeGroup.lift s₂ (FreeGroup.freeGroupCongr eMid (FreeGroup.map Sum.inr w)))
            = (((FreeGroup.freeGroupCongr eOut).toMonoidHom.comp
                ((FreeGroup.lift s₂).comp (FreeGroup.freeGroupCongr eMid).toMonoidHom)).comp
                (FreeGroup.map Sum.inr)) w := rfl
          _ = FreeGroup.map Sum.inl (FreeGroup.map Subtype.val w) := by
                rw [h_s₂_inr_inr, MonoidHom.comp_apply]
          _ = FreeGroup.map Sum.inl (p (Fin.last m)) := by rw [hw_map]
      · rw [show eDom.symm (some (Sum.inl j)) = Sum.inl (Fin.castSucc j) by simp [eDom, eOptSum]]
        simp only [s₁, optionSubstGen, FreeGroup.lift_apply_of,
          FreeGroup.map.of, eMid, Equiv.sumAssoc_apply_inl_inl, s₂, Sum.elim_inl, sAll]
        calc FreeGroup.freeGroupCongr eOut (FreeGroup.map Sum.inl (p' j))
            = ((FreeGroup.freeGroupCongr eOut).toMonoidHom.comp (FreeGroup.map Sum.inl)) (p' j) :=
                rfl
          _ = FreeGroup.map Sum.inl (FreeGroup.map Subtype.val (p' j)) := by
                rw [h_eOut_inl, MonoidHom.comp_apply]
          _ = FreeGroup.map Sum.inl (p (Fin.castSucc j)) := by rw [hp'_map j]
      · rw [show eDom.symm (some (Sum.inr c)) = Sum.inr c by simp [eDom, eOptSum]]
        simp [s₁, optionSubstGen, eMid, s₂, eOut, sAll]
    have himg_out : FreeGroup.freeGroupCongr eOut '' R₂ = FreeGroup.lift sAll '' R := by
      ext u; simp only [R₂, R₁', R₁, R₀, Set.mem_image, exists_exists_and_eq_and]
      exact ⟨fun ⟨r, hr, hu⟩ ↦ ⟨r, hr, hu ▸ (DFunLike.congr_fun hchain_lift r).symm⟩,
        fun ⟨r, hr, hu⟩ ↦ ⟨r, hr, hu ▸ DFunLike.congr_fun hchain_lift r⟩⟩
    let isoDom := presentedGroupEquivOfFreeGroupEquiv (FreeGroup.freeGroupCongr eDom) (R := R) rfl
    let φ₁ := freeForSubstFreeGroupHom s₁ R₀
    let isoMid := presentedGroupEquivOfFreeGroupEquiv (FreeGroup.freeGroupCongr eMid) (R := R₁) rfl
    let φ₂ := freeForSubstFreeGroupHom s₂ R₁'
    let isoOut := presentedGroupEquivOfFreeGroupEquiv (FreeGroup.freeGroupCongr eOut) himg_out
    have hcomm : freeForSubstFreeGroupHom sAll R =
        isoOut.toMonoidHom.comp
          (φ₂.comp (isoMid.toMonoidHom.comp (φ₁.comp isoDom.toMonoidHom))) := by
      apply PresentedGroup.ext; intro x
      change freeForSubstFreeGroupHom sAll R (PresentedGroup.mk R (FreeGroup.of x)) =
        isoOut (φ₂ (isoMid (φ₁ (isoDom (PresentedGroup.mk R (FreeGroup.of x))))))
      rw [freeForSubstFreeGroupHom_mk, presentedGroupEquivOfFreeGroupEquiv_mk,
        freeForSubstFreeGroupHom_mk, presentedGroupEquivOfFreeGroupEquiv_mk,
        freeForSubstFreeGroupHom_mk, presentedGroupEquivOfFreeGroupEquiv_mk]
      exact congrArg (PresentedGroup.mk _) (DFunLike.congr_fun hchain_lift (FreeGroup.of x)).symm
    have hinj₁ : Function.Injective φ₁ := singleGenSubst_injective R₀ hw_ne
    have hinj₂ : Function.Injective φ₂ :=
      substWithPassive_injective_of_disjointSupport m hp'_disj R₁'
    rw [hcomm, MonoidHom.coe_comp, MonoidHom.coe_comp, MonoidHom.coe_comp, MonoidHom.coe_comp]
    exact isoOut.injective.comp (hinj₂.comp (isoMid.injective.comp (hinj₁.comp isoDom.injective)))

private lemma freeForAllPresentations_fin_of_disjointSupport {n : ℕ} {α : Type u} [DecidableEq α]
    {p : Fin n → FreeGroup α} (hp : IsDisjointSupportFamily p) :
    FreeForAllPresentations p := by
  rw [freeForAllPresentations_iff]; intro R; rw [freeForSubstitutionFreeGroup_iff]
  let eDom : Fin n ≃ Fin n ⊕ PEmpty.{u + 1} := (Equiv.sumEmpty (Fin n) PEmpty.{u + 1}).symm
  let eCod : α ⊕ PEmpty.{u + 1} ≃ α := Equiv.sumEmpty α PEmpty.{u + 1}
  let s : Fin n ⊕ PEmpty.{u + 1} → FreeGroup (α ⊕ PEmpty.{u + 1}) :=
    Sum.elim (fun i ↦ FreeGroup.map Sum.inl (p i)) (fun c ↦ FreeGroup.of (Sum.inr c))
  let R' : Set (FreeGroup (Fin n ⊕ PEmpty.{u + 1})) := FreeGroup.freeGroupCongr eDom '' R
  have hlift : (FreeGroup.freeGroupCongr eCod).toMonoidHom.comp
      ((FreeGroup.lift s).comp (FreeGroup.freeGroupCongr eDom).toMonoidHom) =
      FreeGroup.lift p := by
    have hinl : (FreeGroup.freeGroupCongr eCod).toMonoidHom.comp (FreeGroup.map Sum.inl) =
        MonoidHom.id (FreeGroup α) := by ext a; simp [eCod]
    apply FreeGroup.ext_hom; intro i
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, FreeGroup.freeGroupCongr_apply,
      FreeGroup.map.of, eDom, Equiv.sumEmpty_symm_apply, s, Sum.elim_inl, FreeGroup.lift_apply_of]
    exact DFunLike.congr_fun hinl (p i)
  have himg : FreeGroup.freeGroupCongr eCod '' (FreeGroup.lift s '' R') =
      FreeGroup.lift p '' R := by
    ext w; simp only [R', Set.mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨r, hr, hw⟩ ↦ ⟨r, hr, hw ▸ (DFunLike.congr_fun hlift r).symm⟩,
      fun ⟨r, hr, hw⟩ ↦ ⟨r, hr, hw ▸ DFunLike.congr_fun hlift r⟩⟩
  let isoDom := presentedGroupEquivOfFreeGroupEquiv (FreeGroup.freeGroupCongr eDom) (R := R) rfl
  let isoCod := presentedGroupEquivOfFreeGroupEquiv (FreeGroup.freeGroupCongr eCod) himg
  have hcomm : freeForSubstFreeGroupHom p R =
      isoCod.toMonoidHom.comp ((freeForSubstFreeGroupHom s R').comp isoDom.toMonoidHom) := by
    apply PresentedGroup.ext; intro i
    change freeForSubstFreeGroupHom p R (PresentedGroup.mk R (FreeGroup.of i)) =
      isoCod (freeForSubstFreeGroupHom s R' (isoDom (PresentedGroup.mk R (FreeGroup.of i))))
    rw [freeForSubstFreeGroupHom_mk, presentedGroupEquivOfFreeGroupEquiv_mk,
      freeForSubstFreeGroupHom_mk, presentedGroupEquivOfFreeGroupEquiv_mk]
    exact congrArg (PresentedGroup.mk _) (DFunLike.congr_fun hlift (FreeGroup.of i)).symm
  rw [hcomm, MonoidHom.coe_comp, MonoidHom.coe_comp]
  exact isoCod.injective.comp
    ((substWithPassive_injective_of_disjointSupport n hp R').comp isoDom.injective)

/-- Every family of nontrivial words over pairwise disjoint subalphabets of `α` is free for
substitution into every group presentation. -/
theorem freeForAllPresentations_of_disjointSupport {α : Type u} [DecidableEq α] {β : Type v}
    {p : β → FreeGroup α} (hp : IsDisjointSupportFamily p) :
    FreeForAllPresentations p := by
  refine freeForAllPresentations_of_finset fun B ↦ ?_
  let e : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
  have hpB : IsDisjointSupportFamily (fun i : Fin (Fintype.card B) ↦ p (e i).1) := by
    rw [isDisjointSupportFamily_iff] at hp ⊢
    exact ⟨fun i ↦ hp.1 (e i).1, fun i j hij ↦
      hp.2 (Subtype.val_injective.ne (e.injective.ne hij))⟩
  exact freeForSubstitutionFreeGroup_comp_equiv e
    (freeForAllPresentations_fin_of_disjointSupport hpB)

/-- Every family satisfying `IsDisjointSupportFamily` is free for substitution into every
one-relator presentation. -/
theorem freeForOneRelator_of_disjointSupport {α : Type u} [DecidableEq α] {β : Type v}
    {p : β → FreeGroup α} (hp : IsDisjointSupportFamily p) :
    FreeForOneRelator p :=
  (freeForAllPresentations_of_disjointSupport hp).freeForOneRelator

/-- Every family of nonzero powers of distinct generators is free for substitution into every
group presentation. -/
theorem freeForAllPresentations_of_generatorPowers {α : Type u} {β : Type v}
    {p : β → FreeGroup α} (hp : IsGeneratorPowerFamily p) :
    FreeForAllPresentations p := by
  classical
  exact freeForAllPresentations_of_disjointSupport hp.isDisjointSupportFamily

/-- Every family satisfying `IsGeneratorPowerFamily` is free for substitution into every
one-relator presentation. -/
theorem freeForOneRelator_of_generatorPowers {α : Type u} {β : Type v}
    {p : β → FreeGroup α} (hp : IsGeneratorPowerFamily p) :
    FreeForOneRelator p :=
  (freeForAllPresentations_of_generatorPowers hp).freeForOneRelator

/-! ## 4. Theorem 3.14 Part 2: `(F3)` via Triangular Single-Occurrence Markers (L1490–1528) -/

private lemma list_split_of_count_fst_eq_one {α : Type u} [DecidableEq α] (a₀ : α) :
    ∀ (L : List (α × Bool)), (L.map Prod.fst).count a₀ = 1 →
      ∃ (L₁ L₂ : List (α × Bool)) (ε : Bool),
        L = L₁ ++ [(a₀, ε)] ++ L₂ ∧
        (∀ x ∈ L₁, x.1 ≠ a₀) ∧ (∀ x ∈ L₂, x.1 ≠ a₀)
  | [], h => by simp at h
  | (x, b) :: tl, h => by
    rw [List.map_cons, List.count_cons] at h
    by_cases hxa : x = a₀
    · subst hxa
      simp only [beq_self_eq_true, ↓reduceIte] at h
      have htl0 : (tl.map Prod.fst).count x = 0 := by omega
      refine ⟨[], tl, b, rfl, by simp, fun y hy hya ↦ ?_⟩
      have hmem : x ∈ tl.map Prod.fst := hya ▸ List.mem_map_of_mem hy
      exact absurd (List.count_pos_iff.mpr hmem) (by omega)
    · have hbeq : (x == a₀) = false := beq_false_of_ne hxa
      rw [hbeq] at h
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
      obtain ⟨L₁, L₂, ε, hsplit, hL₁, hL₂⟩ := list_split_of_count_fst_eq_one a₀ tl h
      refine ⟨(x, b) :: L₁, L₂, ε, by simp [hsplit], ?_, hL₂⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hxa
      · exact hL₁ y hy'

private lemma factor_single_occurrence {α : Type u} [DecidableEq α] {g : FreeGroup α} {a₀ : α}
    (hcount : (g.toWord.map Prod.fst).count a₀ = 1) :
    ∃ (q s : FreeGroup {x : α // x ≠ a₀}) (ε : Bool),
      g = FreeGroup.map Subtype.val q * (cond ε (FreeGroup.of a₀) (FreeGroup.of a₀)⁻¹) *
        FreeGroup.map Subtype.val s := by
  obtain ⟨L₁, L₂, ε, hsplit, hL₁, hL₂⟩ := list_split_of_count_fst_eq_one a₀ g.toWord hcount
  refine ⟨liftWordToSubtype (· ≠ a₀) L₁ hL₁, liftWordToSubtype (· ≠ a₀) L₂ hL₂, ε, ?_⟩
  rw [map_liftWordToSubtype, map_liftWordToSubtype]
  have hmid : cond ε (FreeGroup.of a₀) (FreeGroup.of a₀)⁻¹ = FreeGroup.mk [(a₀, ε)] := by
    cases ε <;> rfl
  rw [hmid, FreeGroup.mul_mk, FreeGroup.mul_mk, ← hsplit, FreeGroup.mk_toWord]

private def singleOccFwdGen {W : Type u} (q s : FreeGroup W) (ε : Bool) :
    Option W → FreeGroup (Option W)
  | none =>
    FreeGroup.map some q * (cond ε (FreeGroup.of none) (FreeGroup.of none)⁻¹) *
      FreeGroup.map some s
  | some w => FreeGroup.of (some w)

private def singleOccBwdGen {W : Type u} (q s : FreeGroup W) (ε : Bool) :
    Option W → FreeGroup (Option W)
  | none =>
    cond ε ((FreeGroup.map some q)⁻¹ * FreeGroup.of none * (FreeGroup.map some s)⁻¹)
      (FreeGroup.map some s * (FreeGroup.of none)⁻¹ * FreeGroup.map some q)
  | some w => FreeGroup.of (some w)

private def singleOccNielsenEquiv {W : Type u} (q s : FreeGroup W) (ε : Bool) :
    FreeGroup (Option W) ≃* FreeGroup (Option W) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift (singleOccFwdGen q s ε))
    (FreeGroup.lift (singleOccBwdGen q s ε))
    (by
      have hbwd_some : (FreeGroup.lift (singleOccBwdGen q s ε)).comp (FreeGroup.map some) =
          FreeGroup.map some := by ext w; rfl
      have hbwd_q : FreeGroup.lift (singleOccBwdGen q s ε) (FreeGroup.map some q) =
          FreeGroup.map some q := DFunLike.congr_fun hbwd_some q
      have hbwd_s : FreeGroup.lift (singleOccBwdGen q s ε) (FreeGroup.map some s) =
          FreeGroup.map some s := DFunLike.congr_fun hbwd_some s
      ext x
      cases x with
      | some w => rfl
      | none =>
        rw [MonoidHom.comp_apply, MonoidHom.id_apply, FreeGroup.lift_apply_of]
        dsimp only [singleOccFwdGen]
        cases ε <;>
        · dsimp only [Bool.cond_false, Bool.cond_true]
          simp only [map_mul, map_inv, hbwd_q, hbwd_s, FreeGroup.lift_apply_of, singleOccBwdGen,
            Bool.cond_false, Bool.cond_true]
          group)
    (by
      have hfwd_some : (FreeGroup.lift (singleOccFwdGen q s ε)).comp (FreeGroup.map some) =
          FreeGroup.map some := by ext w; rfl
      have hfwd_q : FreeGroup.lift (singleOccFwdGen q s ε) (FreeGroup.map some q) =
          FreeGroup.map some q := DFunLike.congr_fun hfwd_some q
      have hfwd_s : FreeGroup.lift (singleOccFwdGen q s ε) (FreeGroup.map some s) =
          FreeGroup.map some s := DFunLike.congr_fun hfwd_some s
      ext x
      cases x with
      | some w => rfl
      | none =>
        rw [MonoidHom.comp_apply, MonoidHom.id_apply, FreeGroup.lift_apply_of]
        dsimp only [singleOccBwdGen]
        cases ε <;>
        · dsimp only [Bool.cond_false, Bool.cond_true]
          simp only [map_mul, map_inv, hfwd_q, hfwd_s, FreeGroup.lift_apply_of, singleOccFwdGen,
            Bool.cond_false, Bool.cond_true]
          group)

private def optionCongrGen {X Y : Type u} (f : FreeGroup X →* FreeGroup Y) :
    Option X → FreeGroup (Option Y)
  | none => FreeGroup.of none
  | some x => FreeGroup.map some (f (FreeGroup.of x))

private def freeGroupOptionCongr {X Y : Type u} (e : FreeGroup X ≃* FreeGroup Y) :
    FreeGroup (Option X) ≃* FreeGroup (Option Y) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift (optionCongrGen e.toMonoidHom))
    (FreeGroup.lift (optionCongrGen e.symm.toMonoidHom))
    (by
      have hbwd : (FreeGroup.lift (optionCongrGen e.symm.toMonoidHom)).comp (FreeGroup.map some) =
          (FreeGroup.map some).comp e.symm.toMonoidHom := by ext y; simp [optionCongrGen]
      ext x; cases x with
      | none => rfl
      | some x =>
        rw [MonoidHom.comp_apply, MonoidHom.id_apply, FreeGroup.lift_apply_of]
        dsimp only [optionCongrGen]
        calc FreeGroup.lift (optionCongrGen e.symm.toMonoidHom)
              (FreeGroup.map some (e (FreeGroup.of x)))
            = ((FreeGroup.lift (optionCongrGen e.symm.toMonoidHom)).comp (FreeGroup.map some))
                (e (FreeGroup.of x)) := rfl
          _ = FreeGroup.map some (e.symm (e (FreeGroup.of x))) := by
                rw [hbwd, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
          _ = FreeGroup.of (some x) := by rw [e.symm_apply_apply, FreeGroup.map.of])
    (by
      have hfwd : (FreeGroup.lift (optionCongrGen e.toMonoidHom)).comp (FreeGroup.map some) =
          (FreeGroup.map some).comp e.toMonoidHom := by ext x; simp [optionCongrGen]
      ext y; cases y with
      | none => rfl
      | some y =>
        rw [MonoidHom.comp_apply, MonoidHom.id_apply, FreeGroup.lift_apply_of]
        dsimp only [optionCongrGen]
        calc FreeGroup.lift (optionCongrGen e.toMonoidHom)
              (FreeGroup.map some (e.symm (FreeGroup.of y)))
            = ((FreeGroup.lift (optionCongrGen e.toMonoidHom)).comp (FreeGroup.map some))
                (e.symm (FreeGroup.of y)) := rfl
          _ = FreeGroup.map some (e (e.symm (FreeGroup.of y))) := by
                rw [hfwd, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
          _ = FreeGroup.of (some y) := by rw [e.apply_symm_apply, FreeGroup.map.of])

private lemma injective_markers_of_triangular {α : Type u} [DecidableEq α] {β : Type v}
    [LinearOrder β] {p : β → FreeGroup α} {a : β → α}
    (hcount : ∀ i : β, ((p i).toWord.map Prod.fst).count (a i) = 1)
    (htri : ∀ ⦃i j : β⦄, j < i → a i ∉ (p j).toWord.map Prod.fst) :
    Function.Injective a := by
  intro i j haij; by_contra hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact htri hlt (haij ▸ List.count_pos_iff.mp (by rw [hcount i]; omega))
  · exact htri hgt (haij.symm ▸ List.count_pos_iff.mp (by rw [hcount j]; omega))

private lemma count_map_of_injective_lawful {α β : Type*} (bα : BEq α) (bβ : BEq β)
    [@LawfulBEq α bα] [@LawfulBEq β bβ] {f : α → β} (hf : Function.Injective f)
    (L : List α) (x : α) :
    @List.count β bβ (f x) (L.map f) = @List.count α bα x L := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, @List.count_cons α bα, @List.count_cons β bβ, ih]
    by_cases h : hd = x
    · subst h; rw [@beq_self_eq_true α bα _, @beq_self_eq_true β bβ _]
    · rw [@beq_false_of_ne α bα _ _ _ h, @beq_false_of_ne β bβ _ _ _ (hf.ne h)]

private def triangularLift {n : ℕ} {α : Type u} (p : Fin n → FreeGroup α) (a : Fin n → α) :
    FreeGroup (ULift.{u} (Fin n) ⊕ {x : α // ∀ i : Fin n, x ≠ a i}) →* FreeGroup α :=
  FreeGroup.lift (Sum.elim (fun i ↦ p i.down) (fun x ↦ FreeGroup.of x.1))

private lemma bijective_triangularLift :
    ∀ (n : ℕ) {α : Type u} [DecidableEq α] (p : Fin n → FreeGroup α) (a : Fin n → α),
      (∀ i : Fin n, ((p i).toWord.map Prod.fst).count (a i) = 1) →
      (∀ ⦃i j : Fin n⦄, j < i → a i ∉ (p j).toWord.map Prod.fst) →
      Function.Bijective (triangularLift p a)
  | 0, α, _, p, a, _, _ => by
    let e₀ : ULift.{u} (Fin 0) ⊕ {x : α // ∀ i : Fin 0, x ≠ a i} ≃ α :=
      { toFun := Sum.elim (fun i ↦ i.down.elim0) Subtype.val
        invFun := fun x ↦ Sum.inr ⟨x, fun i ↦ i.elim0⟩
        left_inv := fun s ↦ by rcases s with i | ⟨_, _⟩ <;> [exact i.down.elim0; rfl]
        right_inv := fun _ ↦ rfl }
    have heq : triangularLift p a = (FreeGroup.freeGroupCongr e₀).toMonoidHom := by
      ext s; rcases s with i | ⟨_, _⟩ <;> [exact i.down.elim0; rfl]
    rw [heq]; exact (FreeGroup.freeGroupCongr e₀).bijective
  | m + 1, α, _, p, a, hcount, htri => by
    have ha_inj : Function.Injective a := injective_markers_of_triangular hcount htri
    let a_last : α := a (Fin.last m)
    let α' : Type u := {x : α // x ≠ a_last}
    have hp_ne_last : ∀ (j : Fin m), ∀ x ∈ (p (Fin.castSucc j)).toWord.map Prod.fst,
        x ≠ a_last := by intro j x hx hxa; subst hxa; exact htri (Fin.castSucc_lt_last j) hx
    let p' : Fin m → FreeGroup α' := fun j ↦
      liftToSubtype (· ≠ a_last) (p (Fin.castSucc j)) (hp_ne_last j)
    have hp'_map : ∀ j : Fin m, FreeGroup.map Subtype.val (p' j) = p (Fin.castSucc j) :=
      fun j ↦ map_liftToSubtype (· ≠ a_last) (p (Fin.castSucc j)) (hp_ne_last j)
    let a' : Fin m → α' := fun j ↦ ⟨a (Fin.castSucc j), ha_inj.ne (Fin.castSucc_ne_last j)⟩
    have hfst_p' : ∀ j : Fin m,
        ((p' j).toWord.map Prod.fst).map Subtype.val =
          (p (Fin.castSucc j)).toWord.map Prod.fst :=
      fun j ↦ map_fst_toWord_liftToSubtype (· ≠ a_last) (p (Fin.castSucc j)) (hp_ne_last j)
    have hcount' : ∀ j : Fin m,
        @List.count α' (@instBEqOfDecidableEq α' inferInstance) (a' j)
          ((p' j).toWord.map Prod.fst) = 1 := by
      intro j
      rw [← count_map_of_injective_lawful (@instBEqOfDecidableEq α' inferInstance)
        (@instBEqOfDecidableEq α inferInstance) Subtype.val_injective
        ((p' j).toWord.map Prod.fst) (a' j), hfst_p' j]
      exact hcount (Fin.castSucc j)
    have htri' : ∀ ⦃i j : Fin m⦄, j < i → a' i ∉ (p' j).toWord.map Prod.fst := by
      intro i j hji hmem
      have hmem' : (a' i).1 ∈ ((p' j).toWord.map Prod.fst).map Subtype.val :=
        List.mem_map_of_mem hmem
      rw [hfst_p' j] at hmem'; exact htri (Fin.castSucc_lt_castSucc_iff.mpr hji) hmem'
    let eIH : FreeGroup (ULift.{u} (Fin m) ⊕ {y : α' // ∀ j : Fin m, y ≠ a' j}) ≃* FreeGroup α' :=
      MulEquiv.ofBijective (triangularLift p' a')
        (bijective_triangularLift m p' a' hcount' htri')
    obtain ⟨q, s, ε, hp_last⟩ := factor_single_occurrence (hcount (Fin.last m))
    let eSplitDom :
        (ULift.{u} (Fin (m + 1)) ⊕ {x : α // ∀ i : Fin (m + 1), x ≠ a i}) ≃
          Option (ULift.{u} (Fin m) ⊕ {y : α' // ∀ j : Fin m, y ≠ a' j}) :=
      { toFun := fun z ↦ match z with
          | Sum.inl i => match finSuccEquivLast i.down with
            | none => none
            | some j => some (Sum.inl ⟨j⟩)
          | Sum.inr ⟨x, hx⟩ =>
            some (Sum.inr ⟨⟨x, hx (Fin.last m)⟩,
              fun j hj ↦ hx (Fin.castSucc j) (congrArg Subtype.val hj)⟩)
        invFun := fun z ↦ match z with
          | none => Sum.inl ⟨Fin.last m⟩
          | some (Sum.inl j) => Sum.inl ⟨Fin.castSucc j.down⟩
          | some (Sum.inr ⟨⟨x, hx_last⟩, hx⟩) =>
            Sum.inr ⟨x, Fin.lastCases hx_last (fun j hj ↦ hx j (Subtype.ext hj))⟩
        left_inv := fun z ↦ by
          rcases z with i | ⟨x, hx⟩
          · rcases i with ⟨i⟩; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
          · rfl
        right_inv := fun z ↦ by rcases z with _ | (j | ⟨⟨x, _⟩, _⟩) <;> simp }
    let eOut : Option α' ≃ α :=
      { toFun := fun z ↦ match z with | none => a_last | some y => y.1
        invFun := fun x ↦ if hx : x = a_last then none else some ⟨x, hx⟩
        left_inv := fun z ↦ by rcases z with _ | ⟨x, hx⟩ <;> dsimp only <;> [simp; simp [hx]]
        right_inv := fun x ↦ by by_cases hx : x = a_last <;> simp [hx] }
    let E₁ := FreeGroup.freeGroupCongr eSplitDom
    let E₂ := freeGroupOptionCongr eIH
    let E₃ := (singleOccNielsenEquiv q s ε).trans (FreeGroup.freeGroupCongr eOut)
    let E := (E₁.trans E₂).trans E₃
    have hE_some : (FreeGroup.freeGroupCongr eOut).toMonoidHom.comp (FreeGroup.map some) =
        FreeGroup.map Subtype.val := by ext y; simp [eOut]
    have hE₃_some : E₃.toMonoidHom.comp (FreeGroup.map some) = FreeGroup.map Subtype.val := by
      ext y; simp [E₃, singleOccNielsenEquiv, singleOccFwdGen, eOut]
    have heq : triangularLift p a = E.toMonoidHom := by
      apply FreeGroup.ext_hom; intro z
      rcases eSplitDom.symm.surjective z with ⟨z', rfl⟩
      change triangularLift p a (FreeGroup.of (eSplitDom.symm z')) =
        E₃ (E₂ (E₁ (FreeGroup.of (eSplitDom.symm z'))))
      rw [show E₁ (FreeGroup.of (eSplitDom.symm z')) = FreeGroup.of z' by simp [E₁]]
      rcases z' with _ | (j | ⟨⟨x, hx_last⟩, hx⟩)
      · simp only [triangularLift, eSplitDom, Equiv.coe_fn_symm_mk, Sum.elim_inl,
          FreeGroup.lift_apply_of]
        have hE₂ : E₂ (FreeGroup.of none) = FreeGroup.of none := by
          simp [E₂, freeGroupOptionCongr, optionCongrGen]
        have hN : singleOccNielsenEquiv q s ε (FreeGroup.of none) =
            FreeGroup.map some q * (cond ε (FreeGroup.of none) (FreeGroup.of none)⁻¹) *
              FreeGroup.map some s := by simp [singleOccNielsenEquiv, singleOccFwdGen]
        have hq : FreeGroup.freeGroupCongr eOut (FreeGroup.map some q) =
            FreeGroup.map Subtype.val q := DFunLike.congr_fun hE_some q
        have hs : FreeGroup.freeGroupCongr eOut (FreeGroup.map some s) =
            FreeGroup.map Subtype.val s := DFunLike.congr_fun hE_some s
        rw [hE₂]
        change p (Fin.last m) =
          FreeGroup.freeGroupCongr eOut (singleOccNielsenEquiv q s ε (FreeGroup.of none))
        rw [hN, map_mul, map_mul, hq, hs]
        have hmid : FreeGroup.freeGroupCongr eOut
            (cond ε (FreeGroup.of none) (FreeGroup.of none)⁻¹) =
            cond ε (FreeGroup.of a_last) (FreeGroup.of a_last)⁻¹ := by cases ε <;> simp [eOut]
        rw [hmid, ← hp_last]
      · simp only [triangularLift, eSplitDom, Equiv.coe_fn_symm_mk, Sum.elim_inl,
          FreeGroup.lift_apply_of]
        have hE₂ : E₂ (FreeGroup.of (some (Sum.inl j))) = FreeGroup.map some (p' j.down) := by
          simp [E₂, freeGroupOptionCongr, optionCongrGen, eIH, triangularLift]
        rw [hE₂]
        change p (Fin.castSucc j.down) = (E₃.toMonoidHom.comp (FreeGroup.map some)) (p' j.down)
        rw [hE₃_some, hp'_map j.down]
      · simp only [triangularLift, eSplitDom, Equiv.coe_fn_symm_mk, Sum.elim_inr,
          FreeGroup.lift_apply_of]
        have hE₂ : E₂ (FreeGroup.of (some (Sum.inr ⟨⟨x, hx_last⟩, hx⟩))) =
            FreeGroup.of (some ⟨x, hx_last⟩) := by
          simp [E₂, freeGroupOptionCongr, optionCongrGen, eIH, triangularLift]
        rw [hE₂]; simp [E₃, singleOccNielsenEquiv, singleOccFwdGen, eOut]
    rw [heq]; exact E.bijective

private noncomputable def finOrderEquiv (β : Type v) [Fintype β] [LinearOrder β] :
    Fin (Finset.univ : Finset β).card ≃ β :=
  ((Finset.univ : Finset β).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeUnivEquiv Finset.mem_univ)

private lemma finOrderEquiv_strictMono {β : Type v} [Fintype β] [LinearOrder β]
    ⦃i j : Fin (Finset.univ : Finset β).card⦄ (hji : j < i) :
    finOrderEquiv β j < finOrderEquiv β i :=
  Subtype.coe_lt_coe.mp (((Finset.univ : Finset β).orderIsoOfFin rfl).lt_iff_lt.mpr hji)

private noncomputable def triangularFreeGroupEquiv
    {α : Type u} [DecidableEq α] {β : Type v} [Fintype β] [LinearOrder β]
    {p : β → FreeGroup α} {a : β → α}
    (hcount : ∀ i : β, ((p i).toWord.map Prod.fst).count (a i) = 1)
    (htri : ∀ ⦃i j : β⦄, j < i → a i ∉ (p j).toWord.map Prod.fst) :
    FreeGroup (β ⊕ {x : α // x ∉ Set.range a}) ≃* FreeGroup α :=
  let eFin := finOrderEquiv β
  let pF := p ∘ eFin
  let aF := a ∘ eFin
  let Θ₀ := MulEquiv.ofBijective (triangularLift pF aF)
    (bijective_triangularLift _ pF aF (fun i ↦ hcount (eFin i))
      (fun _ _ hji ↦ htri (finOrderEquiv_strictMono hji)))
  let eCompl : {x : α // x ∉ Set.range a} ≃ {x : α // ∀ i, x ≠ aF i} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, fun i h ↦ hx ⟨eFin i, h.symm⟩⟩
      invFun := fun ⟨x, hx⟩ ↦
        ⟨x, by rintro ⟨b, rfl⟩; exact hx (eFin.symm b) (congrArg a (eFin.apply_symm_apply b)).symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  (FreeGroup.freeGroupCongr (Equiv.sumCongr (eFin.symm.trans Equiv.ulift.symm) eCompl)).trans Θ₀

private lemma triangularFreeGroupEquiv_inl
    {α : Type u} [DecidableEq α] {β : Type v} [Fintype β] [LinearOrder β]
    {p : β → FreeGroup α} {a : β → α}
    (hcount : ∀ i : β, ((p i).toWord.map Prod.fst).count (a i) = 1)
    (htri : ∀ ⦃i j : β⦄, j < i → a i ∉ (p j).toWord.map Prod.fst) :
    (triangularFreeGroupEquiv hcount htri).toMonoidHom.comp (FreeGroup.map Sum.inl) =
      FreeGroup.lift p := by
  apply FreeGroup.ext_hom; intro b
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, FreeGroup.map.of,
    FreeGroup.lift_apply_of, triangularFreeGroupEquiv, MulEquiv.trans_apply,
    FreeGroup.freeGroupCongr_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply,
    MulEquiv.ofBijective_apply, triangularLift, Sum.elim_inl, Equiv.ulift_symm_down,
    Function.comp_apply, Equiv.apply_symm_apply]

private lemma triangularFreeGroupEquiv_image
    {α : Type u} [DecidableEq α] {β : Type v} [Fintype β] [LinearOrder β]
    {p : β → FreeGroup α} {a : β → α}
    (hcount : ∀ i : β, ((p i).toWord.map Prod.fst).count (a i) = 1)
    (htri : ∀ ⦃i j : β⦄, j < i → a i ∉ (p j).toWord.map Prod.fst)
    (R : Set (FreeGroup β)) :
    triangularFreeGroupEquiv hcount htri ''
        (FreeGroup.map (Sum.inl : β → β ⊕ {x : α // x ∉ Set.range a}) '' R) =
      FreeGroup.lift p '' R := by
  have hΘ := triangularFreeGroupEquiv_inl hcount htri
  ext w; simp only [Set.mem_image, exists_exists_and_eq_and]
  exact ⟨fun ⟨r, hr, hw⟩ ↦ ⟨r, hr, hw ▸ (DFunLike.congr_fun hΘ r).symm⟩,
    fun ⟨r, hr, hw⟩ ↦ ⟨r, hr, hw ▸ DFunLike.congr_fun hΘ r⟩⟩

/-- For any finite linearly ordered family `p : β → FreeGroup α` with triangular single-occurrence
marker letters `a : β → α` and any presentation `R : Set (FreeGroup β)`, the substituted group
`PresentedGroup (FreeGroup.lift p '' R)` decomposes as the free product of `PresentedGroup R` with
the free group on the non-marker letters `{x : α // x ∉ Set.range a}`. -/
noncomputable def presentedGroup_mulEquiv_coprod_of_triangularSingleMarkers
    {α : Type u} [DecidableEq α] {β : Type v} [Fintype β] [LinearOrder β]
    {p : β → FreeGroup α} {a : β → α}
    (hcount : ∀ i : β, ((p i).toWord.map Prod.fst).count (a i) = 1)
    (htri : ∀ ⦃i j : β⦄, j < i → a i ∉ (p j).toWord.map Prod.fst)
    (R : Set (FreeGroup β)) :
    PresentedGroup (FreeGroup.lift p '' R) ≃*
      PresentedGroup R ∗ FreeGroup {x : α // x ∉ Set.range a} :=
  (presentedGroupEquivOfFreeGroupEquiv (triangularFreeGroupEquiv hcount htri)
    (triangularFreeGroupEquiv_image hcount htri R)).symm.trans
    (presentedGroupSumInlEquivCoprod R)

/-- Action of `presentedGroup_mulEquiv_coprod_of_triangularSingleMarkers` on the image
`PresentedGroup.mk (FreeGroup.lift p '' R) (p b)` of a substituted generator word `p b`. -/
@[simp] theorem presentedGroup_mulEquiv_coprod_of_triangularSingleMarkers_mk
    {α : Type u} [DecidableEq α] {β : Type v} [Fintype β] [LinearOrder β]
    {p : β → FreeGroup α} {a : β → α}
    (hcount : ∀ i : β, ((p i).toWord.map Prod.fst).count (a i) = 1)
    (htri : ∀ ⦃i j : β⦄, j < i → a i ∉ (p j).toWord.map Prod.fst)
    (R : Set (FreeGroup β)) (b : β) :
    presentedGroup_mulEquiv_coprod_of_triangularSingleMarkers hcount htri R
        (PresentedGroup.mk (FreeGroup.lift p '' R) (p b)) =
      Monoid.Coprod.inl (PresentedGroup.of b) := by
  have hpb : triangularFreeGroupEquiv hcount htri (FreeGroup.of (Sum.inl b)) = p b := by
    simpa using DFunLike.congr_fun (triangularFreeGroupEquiv_inl hcount htri) (FreeGroup.of b)
  let iso := presentedGroupEquivOfFreeGroupEquiv (triangularFreeGroupEquiv hcount htri)
    (triangularFreeGroupEquiv_image hcount htri R)
  have hiso : iso.symm (PresentedGroup.mk (FreeGroup.lift p '' R) (p b)) =
      PresentedGroup.of (Sum.inl b) := by
    apply iso.injective
    rw [iso.apply_symm_apply, PresentedGroup.of, presentedGroupEquivOfFreeGroupEquiv_mk, hpb]
  rw [presentedGroup_mulEquiv_coprod_of_triangularSingleMarkers, MulEquiv.trans_apply]
  exact (congrArg (presentedGroupSumInlEquivCoprod R) hiso).trans
    (presentedGroupSumInlEquivCoprod_of_inl R b)

/-- Every linearly ordered family `p : β → FreeGroup α` admitting triangular single-occurrence
marker letters is free for substitution into every group presentation. -/
theorem freeForAllPresentations_of_triangularSingleMarkers {α : Type u} [DecidableEq α]
    {β : Type v} [LinearOrder β] {p : β → FreeGroup α}
    (hp : HasTriangularSingleMarkers p) :
    FreeForAllPresentations p := by
  rw [hasTriangularSingleMarkers_iff] at hp
  rcases hp with ⟨a, hcount, htri⟩
  refine freeForAllPresentations_of_finset fun B ↦ ?_
  rw [freeForAllPresentations_iff]
  intro R
  rw [freeForSubstitutionFreeGroup_iff]
  let pB : B → FreeGroup α := fun x ↦ p x.1
  let aB : B → α := fun x ↦ a x.1
  let iso := presentedGroup_mulEquiv_coprod_of_triangularSingleMarkers (p := pB) (a := aB)
    (fun x ↦ hcount x.1) (fun _ _ hji ↦ htri (Subtype.coe_lt_coe.mp hji)) R
  have hcomm : iso.toMonoidHom.comp (freeForSubstFreeGroupHom pB R) = Monoid.Coprod.inl := by
    apply PresentedGroup.ext; intro x
    change iso (freeForSubstFreeGroupHom pB R (PresentedGroup.of x)) =
      Monoid.Coprod.inl (PresentedGroup.of x)
    rw [freeForSubstFreeGroupHom_of]
    exact presentedGroup_mulEquiv_coprod_of_triangularSingleMarkers_mk _ _ R x
  have hinj : Function.Injective
      (Monoid.Coprod.inl : PresentedGroup R →*
        PresentedGroup R ∗ FreeGroup {x : α // x ∉ Set.range aB}) :=
    Monoid.Coprod.inl_injective
  rw [← hcomm, MonoidHom.coe_comp] at hinj
  exact hinj.of_comp

/-- Every linearly ordered family satisfying `HasTriangularSingleMarkers` is free for substitution
into every one-relator presentation. -/
theorem freeForOneRelator_of_triangularSingleMarkers {α : Type u} [DecidableEq α]
    {β : Type v} [LinearOrder β] {p : β → FreeGroup α}
    (hp : HasTriangularSingleMarkers p) :
    FreeForOneRelator p :=
  (freeForAllPresentations_of_triangularSingleMarkers hp).freeForOneRelator

/-- If a linearly ordered family `p : β → FreeGroup α` satisfies `IsGeneratorPowerFamily`,
`IsDisjointSupportFamily`, or `HasTriangularSingleMarkers`, then `p` is free for substitution into
every group presentation. -/
theorem freeForAllPresentations_of_F1_or_F2_or_F3 {α : Type u} [DecidableEq α]
    {β : Type v} [LinearOrder β] {p : β → FreeGroup α}
    (hp : IsGeneratorPowerFamily p ∨ IsDisjointSupportFamily p ∨ HasTriangularSingleMarkers p) :
    FreeForAllPresentations p := by
  rcases hp with h₁ | h₂ | h₃
  · exact freeForAllPresentations_of_generatorPowers h₁
  · exact freeForAllPresentations_of_disjointSupport h₂
  · exact freeForAllPresentations_of_triangularSingleMarkers h₃

/-- One-relator specialization of `freeForAllPresentations_of_F1_or_F2_or_F3`. -/
theorem freeForOneRelator_of_F1_or_F2_or_F3 {α : Type u} [DecidableEq α]
    {β : Type v} [LinearOrder β] {p : β → FreeGroup α}
    (hp : IsGeneratorPowerFamily p ∨ IsDisjointSupportFamily p ∨ HasTriangularSingleMarkers p) :
    FreeForOneRelator p :=
  (freeForAllPresentations_of_F1_or_F2_or_F3 hp).freeForOneRelator

/-! ## 5. Corollary 3.15: Unit Presentations of Special Inverse Monoids (L1532–1545) -/

private lemma sandwichedToGroupHom_injective_of_freeForAllPresentations
    {α : Type u} {ι : Type v} {β : Type w} (r : ι → FreeMonoid (α × Bool))
    (φ : FreeGroup β ≃* (minimalPieceFactorisation r).freeSubgroup)
    (hp : FreeForAllPresentations fun y : β ↦ (φ (FreeGroup.of y)).1) :
    Function.Injective (sandwichedToGroupHom (minimalPieceFactorisation r) φ) := by
  let F := minimalPieceFactorisation r
  let p : β → FreeGroup α := fun y ↦ (φ (FreeGroup.of y)).1
  have hlift_eq : FreeGroup.lift p = F.freeSubgroup.subtype.comp φ.toMonoidHom := by
    ext y; simp [p]
  have hcod : FreeMonoid.toFreeGroup '' F.relSet =
      FreeGroup.lift p '' Set.range (sandwichedRelator F φ) := by
    ext g
    simp only [F.relSet_def, Set.mem_image, Set.mem_range, exists_exists_eq_and]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩⟩
    · rw [← hi, hlift_eq, MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
        apply_sandwichedRelator]
    · rw [← hi, hlift_eq, MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
        apply_sandwichedRelator]
  let eCod := PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure hcod)
  have hcomm : eCod.toMonoidHom.comp (sandwichedToGroupHom F φ) =
      freeForSubstFreeGroupHom p (Set.range (sandwichedRelator F φ)) := by
    apply PresentedGroup.ext; intro y
    change eCod (sandwichedToGroupHom F φ (PresentedGroup.of y)) =
      freeForSubstFreeGroupHom p (Set.range (sandwichedRelator F φ)) (PresentedGroup.of y)
    rw [sandwichedToGroupHom_of, PresentedGroup.equivOfNormalClosureEq_mk,
      freeForSubstFreeGroupHom_of]
  have hinj : Function.Injective
      (freeForSubstFreeGroupHom p (Set.range (sandwichedRelator F φ))) :=
    freeForSubstitutionFreeGroup_iff.mp
      ((freeForAllPresentations_iff.mp hp) (Set.range (sandwichedRelator F φ)))
  rw [← hcomm, MonoidHom.coe_comp] at hinj
  exact hinj.of_comp

/-- For any special inverse monoid `SpecialInverseMonoid (Set.range r)` whose minimal-piece
subgroup admits a free basis `φ` satisfying `FreeForAllPresentations`, the group of units
`(SpecialInverseMonoid (Set.range r))ˣ` is canonically isomorphic to
`SandwichedGroup (minimalPieceFactorisation r) φ`. -/
noncomputable def units_mulEquiv_sandwiched_of_freeForAllPresentations
    {α : Type u} {ι : Type v} {β : Type w} (r : ι → FreeMonoid (α × Bool))
    (φ : FreeGroup β ≃* (minimalPieceFactorisation r).freeSubgroup)
    (hp : FreeForAllPresentations fun y : β ↦ (φ (FreeGroup.of y)).1) :
    SandwichedGroup (minimalPieceFactorisation r) φ ≃*
      (SpecialInverseMonoid (Set.range r))ˣ :=
  sandwiched_mulEquiv_units_of_minimal r φ
    ((sandwichedToGroupHom_injective_iff (minimalPieceFactorisation r) φ).mp
      (sandwichedToGroupHom_injective_of_freeForAllPresentations r φ hp))

/-- Explicit presentation of `(SpecialInverseMonoid (Set.range r))ˣ` on generators `β` and
`ι`-indexed defining relations `r_{i,1}' ⋯ r_{i,k_i}' = 1` when the minimal-piece subgroup admits
a free basis `φ` satisfying `FreeForAllPresentations` and each minimal piece `q ∈ pieces i` is
represented by a signed word `w' i q` over `β`. -/
noncomputable def units_mulEquiv_presentedGroup_of_freeForAllPresentations
    {α : Type u} {ι : Type v} {β : Type w} (r : ι → FreeMonoid (α × Bool))
    (φ : FreeGroup β ≃* (minimalPieceFactorisation r).freeSubgroup)
    (hp : FreeForAllPresentations fun y : β ↦ (φ (FreeGroup.of y)).1)
    (w' : ∀ (i : ι) (_ : {q // q ∈ (minimalPieceFactorisation r).pieces i}),
      FreeMonoid (β × Bool))
    (hw' : ∀ (i : ι) (q : {q // q ∈ (minimalPieceFactorisation r).pieces i}),
      FreeGroup.lift (fun y : β ↦ (φ (FreeGroup.of y)).1) (FreeMonoid.toFreeGroup (w' i q)) =
        FreeMonoid.toFreeGroup q.1) :
    PresentedGroup
        (Set.range fun i : ι ↦
          FreeMonoid.toFreeGroup (((minimalPieceFactorisation r).pieces i).attach.map (w' i)).prod)
      ≃* (SpecialInverseMonoid (Set.range r))ˣ := by
  let F := minimalPieceFactorisation r
  let p : β → FreeGroup α := fun y ↦ (φ (FreeGroup.of y)).1
  have hlift_p : FreeGroup.lift p = F.freeSubgroup.subtype.comp φ.toMonoidHom := by
    ext y; simp [p]
  have hinj_p : Function.Injective (FreeGroup.lift p) := by
    rw [hlift_p, MonoidHom.coe_comp, Subgroup.coe_subtype]
    exact Subtype.val_injective.comp φ.injective
  have hrel_eq : ∀ i : ι,
      FreeMonoid.toFreeGroup (((F.pieces i).attach.map (w' i)).prod) = sandwichedRelator F φ i := by
    intro i
    apply hinj_p
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
    have hmap : ((F.pieces i).attach.map fun q ↦ FreeGroup.lift p (FreeMonoid.toFreeGroup (w' i q)))
        = (F.pieces i).map FreeMonoid.toFreeGroup := by
      conv_lhs => arg 1; ext q; rw [hw' i q]
      change List.map (FreeMonoid.toFreeGroup ∘ Subtype.val) (F.pieces i).attach = _
      rw [← List.map_map, List.attach_map_subtype_val]
    change ((F.pieces i).attach.map
      fun q ↦ FreeGroup.lift p (FreeMonoid.toFreeGroup (w' i q))).prod =
      FreeGroup.lift p (sandwichedRelator F φ i)
    rw [hmap, ← map_list_prod, F.prod_eq i, hlift_p, MonoidHom.comp_apply, Subgroup.coe_subtype,
      MulEquiv.coe_toMonoidHom, apply_sandwichedRelator]
  have hset :
      (Set.range fun i : ι ↦ FreeMonoid.toFreeGroup (((F.pieces i).attach.map (w' i)).prod)) =
        Set.range (sandwichedRelator F φ) := by
    ext g; simp [hrel_eq]
  exact (PresentedGroup.equivOfNormalClosureEq (congrArg Subgroup.normalClosure hset)).trans
    (units_mulEquiv_sandwiched_of_freeForAllPresentations r φ hp)

/-- If the minimal-piece subgroup of `SpecialInverseMonoid (Set.range r)` admits a linearly ordered
free basis `φ` whose basis words `p y = (φ (FreeGroup.of y)).1` satisfy `IsGeneratorPowerFamily`,
`IsDisjointSupportFamily`, or `HasTriangularSingleMarkers`, then the group of units is isomorphic
to `SandwichedGroup (minimalPieceFactorisation r) φ` (with generators `β` and `ι`-indexed defining
relations). -/
noncomputable def units_mulEquiv_sandwiched_of_F1_or_F2_or_F3
    {α : Type u} [DecidableEq α] {ι : Type v} {β : Type w} [LinearOrder β]
    (r : ι → FreeMonoid (α × Bool))
    (φ : FreeGroup β ≃* (minimalPieceFactorisation r).freeSubgroup)
    (hp : IsGeneratorPowerFamily (fun y : β ↦ (φ (FreeGroup.of y)).1) ∨
      IsDisjointSupportFamily (fun y : β ↦ (φ (FreeGroup.of y)).1) ∨
      HasTriangularSingleMarkers (fun y : β ↦ (φ (FreeGroup.of y)).1)) :
    SandwichedGroup (minimalPieceFactorisation r) φ ≃*
      (SpecialInverseMonoid (Set.range r))ˣ :=
  units_mulEquiv_sandwiched_of_freeForAllPresentations r φ
    (freeForAllPresentations_of_F1_or_F2_or_F3 hp)

/-- Explicit piece-substituted group presentation `Gp⟨β | r_{i,1}' ⋯ r_{i,k_i}' = 1 (i : ι)⟩` for
the group of units `(SpecialInverseMonoid (Set.range r))ˣ` when the minimal-piece subgroup admits a
linearly ordered free basis `φ` satisfying `IsGeneratorPowerFamily`, `IsDisjointSupportFamily`, or
`HasTriangularSingleMarkers`. -/
noncomputable def units_mulEquiv_presentedGroup_of_F1_or_F2_or_F3
    {α : Type u} [DecidableEq α] {ι : Type v} {β : Type w} [LinearOrder β]
    (r : ι → FreeMonoid (α × Bool))
    (φ : FreeGroup β ≃* (minimalPieceFactorisation r).freeSubgroup)
    (hp : IsGeneratorPowerFamily (fun y : β ↦ (φ (FreeGroup.of y)).1) ∨
      IsDisjointSupportFamily (fun y : β ↦ (φ (FreeGroup.of y)).1) ∨
      HasTriangularSingleMarkers (fun y : β ↦ (φ (FreeGroup.of y)).1))
    (w' : ∀ (i : ι) (_ : {q // q ∈ (minimalPieceFactorisation r).pieces i}),
      FreeMonoid (β × Bool))
    (hw' : ∀ (i : ι) (q : {q // q ∈ (minimalPieceFactorisation r).pieces i}),
      FreeGroup.lift (fun y : β ↦ (φ (FreeGroup.of y)).1) (FreeMonoid.toFreeGroup (w' i q)) =
        FreeMonoid.toFreeGroup q.1) :
    PresentedGroup
        (Set.range fun i : ι ↦
          FreeMonoid.toFreeGroup (((minimalPieceFactorisation r).pieces i).attach.map (w' i)).prod)
      ≃* (SpecialInverseMonoid (Set.range r))ˣ :=
  units_mulEquiv_presentedGroup_of_freeForAllPresentations r φ
    (freeForAllPresentations_of_F1_or_F2_or_F3 hp) w' hw'

/-- One-relator specialization of `units_mulEquiv_sandwiched_of_F1_or_F2_or_F3` for
`SpecialInverseMonoid {r}`. -/
noncomputable def units_singleton_mulEquiv_sandwiched_of_F1_or_F2_or_F3
    {α : Type u} [DecidableEq α] {β : Type v} [LinearOrder β]
    (r : FreeMonoid (α × Bool))
    (φ : FreeGroup β ≃* (minimalPieceFactorisation (fun _ : Unit ↦ r)).freeSubgroup)
    (hp : IsGeneratorPowerFamily (fun y : β ↦ (φ (FreeGroup.of y)).1) ∨
      IsDisjointSupportFamily (fun y : β ↦ (φ (FreeGroup.of y)).1) ∨
      HasTriangularSingleMarkers (fun y : β ↦ (φ (FreeGroup.of y)).1)) :
    SandwichedGroup (minimalPieceFactorisation (fun _ : Unit ↦ r)) φ ≃*
      (SpecialInverseMonoid ({r} : Set (FreeMonoid (α × Bool))))ˣ :=
  units_mulEquiv_sandwiched_of_freeForOneRelator r φ (freeForOneRelator_of_F1_or_F2_or_F3 hp)

/-- One-relator substituted presentation for `(SpecialInverseMonoid {r})ˣ` when the minimal-piece
subgroup admits a linearly ordered free basis `φ` satisfying `IsGeneratorPowerFamily`,
`IsDisjointSupportFamily`, or `HasTriangularSingleMarkers`. -/
noncomputable def units_singleton_mulEquiv_presentedGroup_of_F1_or_F2_or_F3
    {α : Type u} [DecidableEq α] {β : Type v} [LinearOrder β] {κ : Type w}
    (r : FreeMonoid (α × Bool))
    (φ : FreeGroup β ≃* (minimalPieceFactorisation (fun _ : Unit ↦ r)).freeSubgroup)
    (hp : IsGeneratorPowerFamily (fun y : β ↦ (φ (FreeGroup.of y)).1) ∨
      IsDisjointSupportFamily (fun y : β ↦ (φ (FreeGroup.of y)).1) ∨
      HasTriangularSingleMarkers (fun y : β ↦ (φ (FreeGroup.of y)).1))
    (q : κ → FreeMonoid (α × Bool)) (q' : κ → FreeMonoid (β × Bool))
    (hq' : ∀ j : κ,
      FreeGroup.lift (fun y : β ↦ (φ (FreeGroup.of y)).1) (FreeMonoid.toFreeGroup (q' j)) =
        FreeMonoid.toFreeGroup (q j))
    (rOuter : FreeMonoid (κ × Bool)) (hr : signedSubst q rOuter = r) :
    PresentedGroup ({FreeMonoid.toFreeGroup (signedSubst q' rOuter)} : Set (FreeGroup β)) ≃*
      (SpecialInverseMonoid ({r} : Set (FreeMonoid (α × Bool))))ˣ :=
  units_mulEquiv_presentedGroup_of_freeForOneRelator r φ
    (freeForOneRelator_of_F1_or_F2_or_F3 hp) q q' hq' rOuter hr

/-- If the minimal-piece subgroup of `SpecialInverseMonoid {r}` admits a linearly ordered free
basis `φ` satisfying `IsGeneratorPowerFamily`, `IsDisjointSupportFamily`, or
`HasTriangularSingleMarkers`, then `(SpecialInverseMonoid {r})ˣ` is a one-relator group. -/
theorem isOneRelatorGroup_units_of_F1_or_F2_or_F3
    {α : Type u} [DecidableEq α] {β : Type v} [LinearOrder β]
    (r : FreeMonoid (α × Bool))
    (φ : FreeGroup β ≃* (minimalPieceFactorisation (fun _ : Unit ↦ r)).freeSubgroup)
    (hp : IsGeneratorPowerFamily (fun y : β ↦ (φ (FreeGroup.of y)).1) ∨
      IsDisjointSupportFamily (fun y : β ↦ (φ (FreeGroup.of y)).1) ∨
      HasTriangularSingleMarkers (fun y : β ↦ (φ (FreeGroup.of y)).1)) :
    Group.IsOneRelatorGroup (SpecialInverseMonoid ({r} : Set (FreeMonoid (α × Bool))))ˣ :=
  isOneRelatorGroup_units_of_freeForOneRelator r φ (freeForOneRelator_of_F1_or_F2_or_F3 hp)

end Papers.arxiv_2103_02995
end
