module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Andrea Švob, "Switching for
   2-designs", arXiv:2108.02529, https://arxiv.org/abs/2108.02529. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_02529.Designs

/-!
# Switching for `2`-Designs and Switching Equivalence

This module formalizes Definition 1 (``), Theorem 2 (``),
and switching equivalence (`lines 150–152`) of `arXiv:2108.02529v2` (Section 2).

## Main declarations

- `Papers.arxiv_2108_02529.IsSwitchingSetWith`,
  `Papers.arxiv_2108_02529.IsSwitchingSet`, `Papers.arxiv_2108_02529.switchingZeroPoints`,
  `Papers.arxiv_2108_02529.switchingOnePoints`,
  `Papers.arxiv_2108_02529.switchingActivePoints`,
  `Papers.arxiv_2108_02529.iso_isSwitchingSet_iff`: switching-set predicates, canonical point
  partitions, uniqueness for nonempty switching sets, and isomorphism invariance.
- `Papers.arxiv_2108_02529.switchBlocksWith`, `Papers.arxiv_2108_02529.switchBlocks`,
  `Papers.arxiv_2108_02529.switchBlocks_switchBlocks`,
  `Papers.arxiv_2108_02529.IsSwitchingSet.isSwitchingSet_switchBlocks`,
  `Papers.arxiv_2108_02529.iso_switchBlocks`: incidence switching transformation, involution
  property, and commutation with design isomorphisms.
- `Papers.arxiv_2108_02529.IsTwoDesign.isTwoDesign_switchBlocksWith`,
  `Papers.arxiv_2108_02529.IsTwoDesign.isTwoDesign_switchBlocks`,
  `Papers.arxiv_2108_02529.IsSymmetricTwoDesign.isSymmetricTwoDesign_switchBlocks`: preservation
  of `2-(v, k, l)` and symmetric `2-(v, k, l)` designs under switching.
- `Papers.arxiv_2108_02529.SingleSwitchStep`,
  `Papers.arxiv_2108_02529.IsSwitchingEquivalent`,
  `Papers.arxiv_2108_02529.IsSwitchingEquivalent.isTwoDesign_iff`,
  `Papers.arxiv_2108_02529.IsSwitchingEquivalent.isSymmetricTwoDesign`: single-step symmetry and
  multi-step switching equivalence on a common `(P, B)` carrier.

## Source correspondence

- `main.tex` (`arXiv:2108.02529v2`):
  - Section ``, Definition `` (lines 107–124):
    `IsSwitchingSetWith`, `IsSwitchingSet`, `IsSwitchingSetWith.eq_switchingZeroPoints`,
    `IsSwitchingSetWith.eq_switchingOnePoints`, `switchBlocksWith`, `switchBlocks`.
  - Theorem `` (lines 126–148):
    `IsSwitchingSetWith.two_mul_sub_eq_card_active`, `IsTwoDesign.isTwoDesign_switchBlocksWith`,
    `IsTwoDesign.isTwoDesign_switchBlocks`,
    `IsSymmetricTwoDesign.isSymmetricTwoDesign_switchBlocks`.
  - Lines 150–152: `switchBlocks_switchBlocks`, `IsSwitchingSet.isSwitchingSet_switchBlocks`,
    `SingleSwitchStep`, `singleSwitchStep_symm`, `IsSwitchingEquivalent`,
    `IsSwitchingEquivalent.isTwoDesign_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open BlockIncidence

namespace Papers.arxiv_2108_02529

section SwitchingDefs

variable {P B : Type*}

/-- A block subset `B₁ : Finset B` is a switching set of `blocks : B → Finset P` with point
partitions `P₁, P₂ : Finset P` when every point in `P₁` misses all blocks of `B₁`, every point in
`P₂` lies in all blocks of `B₁`, and every point outside `P₁ ∪ P₂` lies in equally many blocks and
non-blocks of `B₁`. -/
def IsSwitchingSetWith (blocks : B → Finset P) (B₁ : Finset B) (P₁ P₂ : Finset P) : Prop :=
  (∀ p ∈ P₁, ∀ b ∈ B₁, p ∉ blocks b) ∧
  (∀ p ∈ P₂, ∀ b ∈ B₁, p ∈ blocks b) ∧
  ∀ p : P, p ∉ P₁ → p ∉ P₂ →
    (by classical exact (B₁.filter (p ∈ blocks ·)).card = (B₁.filter (p ∉ blocks ·)).card)

/-- Definitional unfolding of `IsSwitchingSetWith`. -/
lemma isSwitchingSetWith_def (blocks : B → Finset P) (B₁ : Finset B) (P₁ P₂ : Finset P) :
    IsSwitchingSetWith blocks B₁ P₁ P₂ =
      ((∀ p ∈ P₁, ∀ b ∈ B₁, p ∉ blocks b) ∧
      (∀ p ∈ P₂, ∀ b ∈ B₁, p ∈ blocks b) ∧
      ∀ p : P, p ∉ P₁ → p ∉ P₂ →
        (by classical exact (B₁.filter (p ∈ blocks ·)).card =
          (B₁.filter (p ∉ blocks ·)).card)) :=
  rfl

/-- Characterization of `IsSwitchingSetWith`. -/
@[simp, grind =]
lemma isSwitchingSetWith_iff {blocks : B → Finset P} {B₁ : Finset B} {P₁ P₂ : Finset P} :
    IsSwitchingSetWith blocks B₁ P₁ P₂ ↔
      (∀ p ∈ P₁, ∀ b ∈ B₁, p ∉ blocks b) ∧
      (∀ p ∈ P₂, ∀ b ∈ B₁, p ∈ blocks b) ∧
      ∀ p : P, p ∉ P₁ → p ∉ P₂ →
        (by classical exact (B₁.filter (p ∈ blocks ·)).card =
          (B₁.filter (p ∉ blocks ·)).card) :=
  Iff.rfl

/-- Filter-cardinality characterization of `IsSwitchingSetWith` under `[DecidableEq P]`. -/
lemma isSwitchingSetWith_iff_filter [DecidableEq P] {blocks : B → Finset P} {B₁ : Finset B}
    {P₁ P₂ : Finset P} :
    IsSwitchingSetWith blocks B₁ P₁ P₂ ↔
      (∀ p ∈ P₁, ∀ b ∈ B₁, p ∉ blocks b) ∧
      (∀ p ∈ P₂, ∀ b ∈ B₁, p ∈ blocks b) ∧
      ∀ p : P, p ∉ P₁ → p ∉ P₂ →
        (B₁.filter (p ∈ blocks ·)).card = (B₁.filter (p ∉ blocks ·)).card := by
  rw [isSwitchingSetWith_def]; congr!

/-- The point subset `P₁` of all points absent from every block in `B₁`. -/
noncomputable def switchingZeroPoints [Fintype P] (blocks : B → Finset P) (B₁ : Finset B) :
    Finset P := by
  classical
  exact Finset.univ.filter fun p ↦ ∀ b ∈ B₁, p ∉ blocks b

/-- Definitional unfolding of `switchingZeroPoints`. -/
lemma switchingZeroPoints_def [Fintype P] (blocks : B → Finset P) (B₁ : Finset B) :
    switchingZeroPoints blocks B₁ =
      (by classical exact Finset.univ.filter fun p ↦ ∀ b ∈ B₁, p ∉ blocks b) :=
  rfl

/-- Membership in `switchingZeroPoints`. -/
@[simp, grind =]
lemma mem_switchingZeroPoints_iff [Fintype P] {blocks : B → Finset P} {B₁ : Finset B} {p : P} :
    p ∈ switchingZeroPoints blocks B₁ ↔ ∀ b ∈ B₁, p ∉ blocks b := by
  classical simp [switchingZeroPoints_def]

/-- The point subset `P₂` of all points contained in every block in `B₁`. -/
noncomputable def switchingOnePoints [Fintype P] (blocks : B → Finset P) (B₁ : Finset B) :
    Finset P := by
  classical
  exact Finset.univ.filter fun p ↦ ∀ b ∈ B₁, p ∈ blocks b

/-- Definitional unfolding of `switchingOnePoints`. -/
lemma switchingOnePoints_def [Fintype P] (blocks : B → Finset P) (B₁ : Finset B) :
    switchingOnePoints blocks B₁ =
      (by classical exact Finset.univ.filter fun p ↦ ∀ b ∈ B₁, p ∈ blocks b) :=
  rfl

/-- Membership in `switchingOnePoints`. -/
@[simp, grind =]
lemma mem_switchingOnePoints_iff [Fintype P] {blocks : B → Finset P} {B₁ : Finset B} {p : P} :
    p ∈ switchingOnePoints blocks B₁ ↔ ∀ b ∈ B₁, p ∈ blocks b := by
  classical simp [switchingOnePoints_def]

/-- The active point set `P \ (P₁ ∪ P₂)` of `B₁`: points present in at least one block of `B₁` and
absent from at least one block of `B₁`. -/
noncomputable def switchingActivePoints [Fintype P] (blocks : B → Finset P) (B₁ : Finset B) :
    Finset P := by
  classical
  exact Finset.univ.filter fun p ↦ (∃ b ∈ B₁, p ∈ blocks b) ∧ (∃ b ∈ B₁, p ∉ blocks b)

/-- Definitional unfolding of `switchingActivePoints`. -/
lemma switchingActivePoints_def [Fintype P] (blocks : B → Finset P) (B₁ : Finset B) :
    switchingActivePoints blocks B₁ =
      (by
        classical
        exact Finset.univ.filter fun p ↦ (∃ b ∈ B₁, p ∈ blocks b) ∧ (∃ b ∈ B₁, p ∉ blocks b)) :=
  rfl

/-- Membership in `switchingActivePoints`. -/
@[simp, grind =]
lemma mem_switchingActivePoints_iff [Fintype P] {blocks : B → Finset P} {B₁ : Finset B} {p : P} :
    p ∈ switchingActivePoints blocks B₁ ↔ (∃ b ∈ B₁, p ∈ blocks b) ∧ (∃ b ∈ B₁, p ∉ blocks b) := by
  classical simp [switchingActivePoints_def]

/-- A point outside `switchingActivePoints` lies either in all blocks of `B₁` or in none. -/
lemma notMem_switchingActivePoints_iff [Fintype P] {blocks : B → Finset P} {B₁ : Finset B}
    {p : P} :
    p ∉ switchingActivePoints blocks B₁ ↔ (∀ b ∈ B₁, p ∉ blocks b) ∨ (∀ b ∈ B₁, p ∈ blocks b) := by
  rw [mem_switchingActivePoints_iff]; push Not
  constructor
  · intro h
    by_cases h0 : ∀ b ∈ B₁, p ∉ blocks b
    · exact Or.inl h0
    · push Not at h0
      exact Or.inr (h h0)
  · rintro (h | h) ⟨b, hb, hp⟩
    · exact (h b hb hp).elim
    · exact h

namespace IsSwitchingSetWith

/-- For a nonempty switching set `B₁`, the zero-point set `P₁` and one-point set `P₂` are
disjoint. -/
lemma disjoint {blocks : B → Finset P} {B₁ : Finset B} {P₁ P₂ : Finset P}
    (hsw : IsSwitchingSetWith blocks B₁ P₁ P₂) (hB₁ : B₁.Nonempty) : Disjoint P₁ P₂ := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  obtain ⟨b, hb⟩ := hB₁
  exact (hsw.1 p hp₁ b hb) (hsw.2.1 p hp₂ b hb)

/-- For a nonempty switching set `B₁`, the zero-point set `P₁` is uniquely determined as
`switchingZeroPoints blocks B₁`. -/
theorem eq_switchingZeroPoints [Fintype P] {blocks : B → Finset P} {B₁ : Finset B}
    {P₁ P₂ : Finset P} (hsw : IsSwitchingSetWith blocks B₁ P₁ P₂) (hB₁ : B₁.Nonempty) :
    P₁ = switchingZeroPoints blocks B₁ := by
  classical
  ext p
  rw [mem_switchingZeroPoints_iff]
  refine ⟨fun hp b hb ↦ hsw.1 p hp b hb, fun hzero ↦ ?_⟩
  by_contra hp₁
  by_cases hp₂ : p ∈ P₂
  · obtain ⟨b, hb⟩ := hB₁
    exact (hzero b hb) (hsw.2.1 p hp₂ b hb)
  · have hbal := (isSwitchingSetWith_iff_filter.mp hsw).2.2 p hp₁ hp₂
    have hempty : (B₁.filter (p ∈ blocks ·)) = ∅ := by
      ext b; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact hzero b
    have hfull : (B₁.filter (p ∉ blocks ·)) = B₁ := by
      ext b; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact hzero b
    rw [hempty, hfull, Finset.card_empty] at hbal
    exact hB₁.card_pos.ne hbal

/-- For a nonempty switching set `B₁`, the one-point set `P₂` is uniquely determined as
`switchingOnePoints blocks B₁`. -/
theorem eq_switchingOnePoints [Fintype P] {blocks : B → Finset P} {B₁ : Finset B}
    {P₁ P₂ : Finset P} (hsw : IsSwitchingSetWith blocks B₁ P₁ P₂) (hB₁ : B₁.Nonempty) :
    P₂ = switchingOnePoints blocks B₁ := by
  classical
  ext p
  rw [mem_switchingOnePoints_iff]
  refine ⟨fun hp b hb ↦ hsw.2.1 p hp b hb, fun hone ↦ ?_⟩
  by_contra hp₂
  by_cases hp₁ : p ∈ P₁
  · obtain ⟨b, hb⟩ := hB₁
    exact (hsw.1 p hp₁ b hb) (hone b hb)
  · have hbal := (isSwitchingSetWith_iff_filter.mp hsw).2.2 p hp₁ hp₂
    have hfull : (B₁.filter (p ∈ blocks ·)) = B₁ := by
      ext b; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact hone b
    have hempty : (B₁.filter (p ∉ blocks ·)) = ∅ := by
      ext b; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
      exact hone b
    rw [hfull, hempty, Finset.card_empty] at hbal
    exact hB₁.card_pos.ne' hbal

/-- When `B₁` is nonempty, `p ∉ P₁ ∧ p ∉ P₂` holds iff `p ∈ switchingActivePoints blocks B₁`. -/
lemma notMem_and_notMem_iff_mem_switchingActivePoints [Fintype P] {blocks : B → Finset P}
    {B₁ : Finset B} {P₁ P₂ : Finset P} (hsw : IsSwitchingSetWith blocks B₁ P₁ P₂)
    (hB₁ : B₁.Nonempty) {p : P} :
    (p ∉ P₁ ∧ p ∉ P₂) ↔ p ∈ switchingActivePoints blocks B₁ := by
  rw [hsw.eq_switchingZeroPoints hB₁, hsw.eq_switchingOnePoints hB₁,
    mem_switchingZeroPoints_iff, mem_switchingOnePoints_iff, mem_switchingActivePoints_iff]
  push Not
  rfl

/-- For `B₁.Nonempty`, `Finset.univ \ (P₁ ∪ P₂) = switchingActivePoints blocks B₁`. -/
lemma sdiff_union_eq_switchingActivePoints [Fintype P] [DecidableEq P] {blocks : B → Finset P}
    {B₁ : Finset B} {P₁ P₂ : Finset P} (hsw : IsSwitchingSetWith blocks B₁ P₁ P₂)
    (hB₁ : B₁.Nonempty) :
    Finset.univ \ (P₁ ∪ P₂) = switchingActivePoints blocks B₁ := by
  ext p
  rw [Finset.mem_sdiff, Finset.mem_union, not_or, and_iff_right (Finset.mem_univ p)]
  exact hsw.notMem_and_notMem_iff_mem_switchingActivePoints hB₁

/-- On every active point `p ∉ P₁ ∪ P₂`, twice the number of containing blocks in `B₁` equals
`B₁.card`. -/
lemma two_mul_card_filter_eq [DecidableEq P] {blocks : B → Finset P} {B₁ : Finset B}
    {P₁ P₂ : Finset P} (hsw : IsSwitchingSetWith blocks B₁ P₁ P₂) {p : P}
    (hp₁ : p ∉ P₁) (hp₂ : p ∉ P₂) :
    2 * (B₁.filter (p ∈ blocks ·)).card = B₁.card := by
  have hsum := Finset.card_filter_add_card_filter_not (s := B₁) (p := (p ∈ blocks ·))
  have hbal := (isSwitchingSetWith_iff_filter.mp hsw).2.2 p hp₁ hp₂
  omega

end IsSwitchingSetWith

/-- Predicate asserting that `B₁ : Finset B` is a switching set of `blocks : B → Finset P`. -/
def IsSwitchingSet (blocks : B → Finset P) (B₁ : Finset B) : Prop :=
  ∃ P₁ P₂ : Finset P, IsSwitchingSetWith blocks B₁ P₁ P₂

/-- Definitional unfolding of `IsSwitchingSet`. -/
lemma isSwitchingSet_def (blocks : B → Finset P) (B₁ : Finset B) :
    IsSwitchingSet blocks B₁ = ∃ P₁ P₂ : Finset P, IsSwitchingSetWith blocks B₁ P₁ P₂ :=
  rfl

/-- Characterization of `IsSwitchingSet` as existence of `(P₁, P₂)`. -/
@[simp, grind =]
lemma isSwitchingSet_iff {blocks : B → Finset P} {B₁ : Finset B} :
    IsSwitchingSet blocks B₁ ↔ ∃ P₁ P₂ : Finset P, IsSwitchingSetWith blocks B₁ P₁ P₂ :=
  Iff.rfl

/-- Canonical witness characterization of `IsSwitchingSet` using `switchingZeroPoints` and
`switchingOnePoints`. -/
lemma isSwitchingSet_iff_with_canonical [Fintype P] {blocks : B → Finset P} {B₁ : Finset B} :
    IsSwitchingSet blocks B₁ ↔
      IsSwitchingSetWith blocks B₁ (switchingZeroPoints blocks B₁)
        (switchingOnePoints blocks B₁) := by
  classical
  constructor
  · rintro ⟨P₁, P₂, hsw⟩
    rcases B₁.eq_empty_or_nonempty with rfl | hB₁
    · refine ⟨fun _ _ _ hb ↦ (Finset.notMem_empty _ hb).elim,
        fun _ _ _ hb ↦ (Finset.notMem_empty _ hb).elim, fun p _ _ ↦ by simp⟩
    · rwa [← hsw.eq_switchingZeroPoints hB₁, ← hsw.eq_switchingOnePoints hB₁]
  · intro h
    exact ⟨_, _, h⟩

/-- Pointwise dichotomy characterization of `IsSwitchingSet` on finite point sets. -/
lemma isSwitchingSet_iff_forall [Finite P] {blocks : B → Finset P} {B₁ : Finset B} :
    IsSwitchingSet blocks B₁ ↔
      ∀ p : P, (∀ b ∈ B₁, p ∉ blocks b) ∨ (∀ b ∈ B₁, p ∈ blocks b) ∨
        (by classical exact (B₁.filter (p ∈ blocks ·)).card =
          (B₁.filter (p ∉ blocks ·)).card) := by
  classical
  have := Fintype.ofFinite P
  rw [isSwitchingSet_iff_with_canonical, isSwitchingSetWith_iff_filter]
  constructor
  · intro h p
    by_cases hp₁ : p ∈ switchingZeroPoints blocks B₁
    · exact Or.inl (mem_switchingZeroPoints_iff.mp hp₁)
    · by_cases hp₂ : p ∈ switchingOnePoints blocks B₁
      · exact Or.inr (Or.inl (mem_switchingOnePoints_iff.mp hp₂))
      · exact Or.inr (Or.inr (h.2.2 p hp₁ hp₂))
  · intro h
    refine ⟨fun p hp ↦ mem_switchingZeroPoints_iff.mp hp,
      fun p hp ↦ mem_switchingOnePoints_iff.mp hp, fun p hp₁ hp₂ ↦ ?_⟩
    rw [mem_switchingZeroPoints_iff] at hp₁
    rw [mem_switchingOnePoints_iff] at hp₂
    rcases h p with h0 | h1 | hbal
    · exact (hp₁ h0).elim
    · exact (hp₂ h1).elim
    · exact hbal

/-- Half-cardinality characterization of `IsSwitchingSet` under `[DecidableEq P]`. -/
lemma isSwitchingSet_iff_two_mul [Finite P] [DecidableEq P] {blocks : B → Finset P}
    {B₁ : Finset B} :
    IsSwitchingSet blocks B₁ ↔
      ∀ p : P, (∀ b ∈ B₁, p ∉ blocks b) ∨ (∀ b ∈ B₁, p ∈ blocks b) ∨
        2 * (B₁.filter (p ∈ blocks ·)).card = B₁.card := by
  rw [isSwitchingSet_iff_forall]
  refine forall_congr' fun p ↦ or_congr_right (or_congr_right ?_)
  have hsum := Finset.card_filter_add_card_filter_not (s := B₁) (p := (p ∈ blocks ·))
  constructor
  · intro hbal
    have hbal' : (B₁.filter (p ∈ blocks ·)).card = (B₁.filter (p ∉ blocks ·)).card := by
      convert hbal
    omega
  · intro htwo
    have : (B₁.filter (p ∈ blocks ·)).card = (B₁.filter (p ∉ blocks ·)).card := by omega
    convert this

/-- The empty block subset is always a switching set. -/
lemma isSwitchingSet_empty (blocks : B → Finset P) : IsSwitchingSet blocks ∅ :=
  ⟨∅, ∅, fun _ _ _ hb ↦ (Finset.notMem_empty _ hb).elim,
    fun _ _ _ hb ↦ (Finset.notMem_empty _ hb).elim, fun _ _ _ ↦ by classical simp⟩

private lemma card_map_filter_equiv {α β : Type*} (e : α ≃ β) (S : Finset α)
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ a, Q (e a) ↔ P a) :
    ((S.map e.toEmbedding).filter Q).card = (S.filter P).card := by
  refine Finset.card_bij (fun b _ ↦ e.symm b) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_
  · intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbS, hQb⟩
    rcases Finset.mem_map.mp hbS with ⟨a, ha, rfl⟩
    rw [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    exact Finset.mem_filter.mpr ⟨ha, (hPQ a).mp hQb⟩
  · intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haS, hPa⟩
    refine ⟨e a, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨a, haS, rfl⟩, (hPQ a).mpr hPa⟩,
      e.symm_apply_apply a⟩

/-- Transport of `IsSwitchingSetWith` along a design isomorphism `Iso blocks₁ blocks₂`. -/
lemma iso_isSwitchingSetWith_iff {P₁ B₁ P₂ B₂ : Type*} {blocks₁ : B₁ → Finset P₁}
    {blocks₂ : B₂ → Finset P₂} (e : Iso blocks₁ blocks₂) {S : Finset B₁} {Q₁ Q₂ : Finset P₁} :
    IsSwitchingSetWith blocks₁ S Q₁ Q₂ ↔
      IsSwitchingSetWith blocks₂ (S.map (Iso.blockEquiv e).toEmbedding)
        (Q₁.map e.pointEquiv.toEmbedding) (Q₂.map e.pointEquiv.toEmbedding) := by
  classical
  rw [isSwitchingSetWith_iff_filter, isSwitchingSetWith_iff_filter]
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor
    · intro h p hp b hb
      rcases Finset.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
      rcases Finset.mem_map.mp hb with ⟨b₀, hb₀, rfl⟩
      simpa only [Equiv.toEmbedding_apply, Iso.mem_blocks_iff] using h p₀ hp₀ b₀ hb₀
    · intro h p hp b hb
      have hp' := h (e.pointEquiv p) (Finset.mem_map.mpr ⟨p, hp, rfl⟩)
        (Iso.blockEquiv e b) (Finset.mem_map.mpr ⟨b, hb, rfl⟩)
      simpa only [Iso.mem_blocks_iff] using hp'
  · constructor
    · intro h p hp b hb
      rcases Finset.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
      rcases Finset.mem_map.mp hb with ⟨b₀, hb₀, rfl⟩
      exact (Iso.mem_blocks_iff e p₀ b₀).mpr (h p₀ hp₀ b₀ hb₀)
    · intro h p hp b hb
      exact (Iso.mem_blocks_iff e p b).mp
        (h (e.pointEquiv p) (Finset.mem_map.mpr ⟨p, hp, rfl⟩)
          (Iso.blockEquiv e b) (Finset.mem_map.mpr ⟨b, hb, rfl⟩))
  · constructor
    · intro h p hp₁ hp₂
      let p₀ := e.pointEquiv.symm p
      have hp₀₁ : p₀ ∉ Q₁ :=
        fun hm ↦ hp₁ (Finset.mem_map.mpr ⟨p₀, hm, e.pointEquiv.apply_symm_apply p⟩)
      have hp₀₂ : p₀ ∉ Q₂ :=
        fun hm ↦ hp₂ (Finset.mem_map.mpr ⟨p₀, hm, e.pointEquiv.apply_symm_apply p⟩)
      rw [card_map_filter_equiv (Iso.blockEquiv e) S (p₀ ∈ blocks₁ ·) (p ∈ blocks₂ ·)
          (fun b ↦ (Iso.mem_blocks_symm_iff e p b).symm),
        card_map_filter_equiv (Iso.blockEquiv e) S (p₀ ∉ blocks₁ ·) (p ∉ blocks₂ ·)
          (fun b ↦ not_congr (Iso.mem_blocks_symm_iff e p b).symm)]
      exact h p₀ hp₀₁ hp₀₂
    · intro h p hp₁ hp₂
      have hp₁' : e.pointEquiv p ∉ Q₁.map e.pointEquiv.toEmbedding := by simpa using hp₁
      have hp₂' : e.pointEquiv p ∉ Q₂.map e.pointEquiv.toEmbedding := by simpa using hp₂
      rw [← card_map_filter_equiv (Iso.blockEquiv e) S (p ∈ blocks₁ ·) (e.pointEquiv p ∈ blocks₂ ·)
          (fun b ↦ Iso.mem_blocks_iff e p b),
        ← card_map_filter_equiv (Iso.blockEquiv e) S (p ∉ blocks₁ ·) (e.pointEquiv p ∉ blocks₂ ·)
          (fun b ↦ not_congr (Iso.mem_blocks_iff e p b))]
      exact h (e.pointEquiv p) hp₁' hp₂'

/-- Design isomorphisms transport `IsSwitchingSet`. -/
theorem iso_isSwitchingSet_iff {P₁ B₁ P₂ B₂ : Type*} {blocks₁ : B₁ → Finset P₁}
    {blocks₂ : B₂ → Finset P₂} (e : Iso blocks₁ blocks₂) {S : Finset B₁} :
    IsSwitchingSet blocks₁ S ↔ IsSwitchingSet blocks₂ (S.map (Iso.blockEquiv e).toEmbedding) := by
  constructor
  · rintro ⟨Q₁, Q₂, hsw⟩
    exact ⟨_, _, (iso_isSwitchingSetWith_iff e).mp hsw⟩
  · rintro ⟨R₁, R₂, hsw⟩
    refine ⟨R₁.map e.pointEquiv.symm.toEmbedding, R₂.map e.pointEquiv.symm.toEmbedding, ?_⟩
    rw [iso_isSwitchingSetWith_iff e]
    have h1 : (R₁.map e.pointEquiv.symm.toEmbedding).map e.pointEquiv.toEmbedding = R₁ := by
      ext x; simp
    have h2 : (R₂.map e.pointEquiv.symm.toEmbedding).map e.pointEquiv.toEmbedding = R₂ := by
      ext x; simp
    rwa [h1, h2]

end SwitchingDefs

section SwitchOperation

variable {P B : Type*}

/-- Block-switching transformation with explicit zero- and one-point subsets `P₁, P₂`: flips
incidence on `B₁ × (P \ (P₁ ∪ P₂))` while leaving `B \ B₁` and `P₁ ∪ P₂` unchanged. -/
noncomputable def switchBlocksWith [Fintype P] (blocks : B → Finset P) (B₁ : Finset B)
    (P₁ P₂ : Finset P) : B → Finset P := by
  classical
  exact fun b ↦ if b ∈ B₁ then symmDiff (blocks b) (Finset.univ \ (P₁ ∪ P₂)) else blocks b

/-- Definitional unfolding of `switchBlocksWith`. -/
lemma switchBlocksWith_def [Fintype P] (blocks : B → Finset P) (B₁ : Finset B)
    (P₁ P₂ : Finset P) :
    switchBlocksWith blocks B₁ P₁ P₂ =
      (by
        classical
        exact fun b ↦
          if b ∈ B₁ then symmDiff (blocks b) (Finset.univ \ (P₁ ∪ P₂)) else blocks b) :=
  rfl

/-- Canonical block-switching transformation wrt `B₁`: flips incidence on `B₁ × activePoints`,
requiring no explicit choice of `P₁, P₂`. -/
noncomputable def switchBlocks [Fintype P] (blocks : B → Finset P) (B₁ : Finset B) :
    B → Finset P := by
  classical
  exact fun b ↦ if b ∈ B₁ then symmDiff (blocks b) (switchingActivePoints blocks B₁) else blocks b

/-- Definitional unfolding of `switchBlocks`. -/
lemma switchBlocks_def [Fintype P] (blocks : B → Finset P) (B₁ : Finset B) :
    switchBlocks blocks B₁ =
      (by
        classical
        exact fun b ↦
          if b ∈ B₁ then symmDiff (blocks b) (switchingActivePoints blocks B₁) else blocks b) :=
  rfl

/-- Outside `B₁`, `switchBlocksWith` leaves blocks unchanged. -/
lemma mem_switchBlocksWith_of_notMem [Fintype P] {blocks : B → Finset P} {B₁ : Finset B}
    {P₁ P₂ : Finset P} {b : B} (hb : b ∉ B₁) (p : P) :
    p ∈ switchBlocksWith blocks B₁ P₁ P₂ b ↔ p ∈ blocks b := by
  classical simp [switchBlocksWith_def, hb]

/-- On `P₁ ∪ P₂`, `switchBlocksWith` leaves incidences unchanged. -/
lemma mem_switchBlocksWith_of_mem_union [Fintype P] {blocks : B → Finset P}
    {B₁ : Finset B} {P₁ P₂ : Finset P} {p : P} (hp : p ∈ P₁ ∨ p ∈ P₂) (b : B) :
    p ∈ switchBlocksWith blocks B₁ P₁ P₂ b ↔ p ∈ blocks b := by
  classical
  simp only [switchBlocksWith_def]
  split_ifs with hb
  · simp [Finset.mem_symmDiff, hp]
  · rfl

/-- On `B₁ × (P \ (P₁ ∪ P₂))`, `switchBlocksWith` complements incidences. -/
lemma mem_switchBlocksWith_of_active [Fintype P] {blocks : B → Finset P} {B₁ : Finset B}
    {P₁ P₂ : Finset P} {b : B} (hb : b ∈ B₁) {p : P} (hp₁ : p ∉ P₁) (hp₂ : p ∉ P₂) :
    p ∈ switchBlocksWith blocks B₁ P₁ P₂ b ↔ p ∉ blocks b := by
  classical
  simp only [switchBlocksWith_def, hb, ↓reduceIte, Finset.mem_symmDiff, Finset.mem_sdiff,
    Finset.mem_univ, Finset.mem_union, hp₁, hp₂, or_self, not_false_eq_true, and_self]
  tauto

/-- Membership in `switchBlocks blocks B₁ b`. -/
@[simp, grind =]
lemma mem_switchBlocks_iff [Fintype P] {blocks : B → Finset P} {B₁ : Finset B} {b : B} {p : P} :
    p ∈ switchBlocks blocks B₁ b ↔
      Xor (p ∈ blocks b) (b ∈ B₁ ∧ p ∈ switchingActivePoints blocks B₁) := by
  classical
  simp only [switchBlocks_def, Xor]
  split_ifs with hb
  · rw [Finset.mem_symmDiff]
    simp only [hb, true_and]
  · simp [hb]

/-- Outside `B₁`, `switchBlocks` leaves blocks unchanged. -/
lemma switchBlocks_of_notMem [Fintype P] {blocks : B → Finset P} {B₁ : Finset B} {b : B}
    (hb : b ∉ B₁) : switchBlocks blocks B₁ b = blocks b := by
  classical simp [switchBlocks_def, hb]

/-- For any switching-set partition `(P₁, P₂)`, `switchBlocksWith` agrees with `switchBlocks`. -/
lemma IsSwitchingSetWith.switchBlocksWith_eq_switchBlocks [Fintype P] {blocks : B → Finset P}
    {B₁ : Finset B} {P₁ P₂ : Finset P} (hsw : IsSwitchingSetWith blocks B₁ P₁ P₂) :
    switchBlocksWith blocks B₁ P₁ P₂ = switchBlocks blocks B₁ := by
  funext b
  classical
  by_cases hb : b ∈ B₁
  · have hB₁ : B₁.Nonempty := ⟨b, hb⟩
    ext p
    simp only [switchBlocksWith_def, switchBlocks_def, hb, ↓reduceIte, Finset.mem_symmDiff]
    have hmem : p ∈ Finset.univ \ (P₁ ∪ P₂) ↔ p ∈ switchingActivePoints blocks B₁ := by
      rw [Finset.mem_sdiff, Finset.mem_union, not_or, and_iff_right (Finset.mem_univ p)]
      exact hsw.notMem_and_notMem_iff_mem_switchingActivePoints hB₁
    rw [hmem]
  · simp only [switchBlocksWith_def, switchBlocks_def, hb, ↓reduceIte]

/-- Switching wrt the empty set leaves `blocks` unchanged. -/
@[simp]
lemma switchBlocks_empty [Fintype P] (blocks : B → Finset P) :
    switchBlocks blocks ∅ = blocks := by
  funext b; classical simp [switchBlocks_def]

/-- Switching preserves `switchingActivePoints` unconditionally. -/
@[simp]
lemma switchingActivePoints_switchBlocks [Fintype P] (blocks : B → Finset P) (B₁ : Finset B) :
    switchingActivePoints (switchBlocks blocks B₁) B₁ = switchingActivePoints blocks B₁ := by
  ext p
  by_cases hp : p ∈ switchingActivePoints blocks B₁
  · have hmem := mem_switchingActivePoints_iff.mp hp
    obtain ⟨⟨b₁, hb₁, h1⟩, ⟨b₂, hb₂, h2⟩⟩ := hmem
    refine iff_of_true ?_ hp
    rw [mem_switchingActivePoints_iff]
    refine ⟨⟨b₂, hb₂, ?_⟩, ⟨b₁, hb₁, ?_⟩⟩
    · rw [mem_switchBlocks_iff, Xor]; exact Or.inr ⟨⟨hb₂, hp⟩, h2⟩
    · rw [mem_switchBlocks_iff, Xor]
      rintro (⟨_, hna⟩ | ⟨_, hnb⟩)
      · exact hna ⟨hb₁, hp⟩
      · exact hnb h1
  · refine iff_of_false ?_ hp
    intro hsw
    rw [mem_switchingActivePoints_iff] at hsw
    obtain ⟨⟨b₁, hb₁, h1⟩, ⟨b₂, hb₂, h2⟩⟩ := hsw
    rw [mem_switchBlocks_iff, Xor] at h1 h2
    have h1' : p ∈ blocks b₁ := by
      rcases h1 with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact (hp h.2).elim
    have h2' : p ∉ blocks b₂ := by
      intro hmem
      exact h2 (Or.inl ⟨hmem, fun ⟨_, h⟩ ↦ hp h⟩)
    exact hp (mem_switchingActivePoints_iff.mpr ⟨⟨b₁, hb₁, h1'⟩, ⟨b₂, hb₂, h2'⟩⟩)

/-- Switching twice with respect to the same block set `B₁` restores `blocks`. -/
@[simp]
lemma switchBlocks_switchBlocks [Fintype P] (blocks : B → Finset P) (B₁ : Finset B) :
    switchBlocks (switchBlocks blocks B₁) B₁ = blocks := by
  funext b
  ext p
  rw [mem_switchBlocks_iff, switchingActivePoints_switchBlocks, mem_switchBlocks_iff, Xor, Xor]
  by_cases hb : b ∈ B₁ <;> by_cases hp : p ∈ switchingActivePoints blocks B₁ <;>
    by_cases hmem : p ∈ blocks b <;> simp [hb, hp, hmem]

/-- Switching twice with explicit `(P₁, P₂)` restores `blocks`. -/
@[simp]
lemma switchBlocksWith_switchBlocksWith [Fintype P] (blocks : B → Finset P) (B₁ : Finset B)
    (P₁ P₂ : Finset P) :
    switchBlocksWith (switchBlocksWith blocks B₁ P₁ P₂) B₁ P₁ P₂ = blocks := by
  funext b
  classical
  simp only [switchBlocksWith_def]
  split_ifs with hb
  · simp [symmDiff_symmDiff_cancel_right]
  · rfl

/-- If `B₁` is a switching set wrt `(P₁, P₂)`, then `B₁` remains a switching set of the switched
design wrt the same `(P₁, P₂)`. -/
theorem IsSwitchingSetWith.isSwitchingSetWith_switchBlocksWith [Fintype P]
    {blocks : B → Finset P} {B₁ : Finset B} {P₁ P₂ : Finset P}
    (hsw : IsSwitchingSetWith blocks B₁ P₁ P₂) :
    IsSwitchingSetWith (switchBlocksWith blocks B₁ P₁ P₂) B₁ P₁ P₂ := by
  classical
  rw [isSwitchingSetWith_iff_filter]
  refine ⟨fun p hp b hb ↦ ?_, fun p hp b hb ↦ ?_, fun p hp₁ hp₂ ↦ ?_⟩
  · rw [mem_switchBlocksWith_of_mem_union (Or.inl hp)]
    exact hsw.1 p hp b hb
  · rw [mem_switchBlocksWith_of_mem_union (Or.inr hp)]
    exact hsw.2.1 p hp b hb
  · have hc₁ : (B₁.filter (p ∈ switchBlocksWith blocks B₁ P₁ P₂ ·)).card =
        (B₁.filter (p ∉ blocks ·)).card := by
      refine congrArg Finset.card (Finset.filter_congr fun b hb ↦ ?_)
      exact mem_switchBlocksWith_of_active hb hp₁ hp₂
    have hc₂ : (B₁.filter (p ∉ switchBlocksWith blocks B₁ P₁ P₂ ·)).card =
        (B₁.filter (p ∈ blocks ·)).card := by
      refine congrArg Finset.card (Finset.filter_congr fun b hb ↦ ?_)
      rw [mem_switchBlocksWith_of_active hb hp₁ hp₂, not_not]
    rw [hc₁, hc₂]
    exact ((isSwitchingSetWith_iff_filter.mp hsw).2.2 p hp₁ hp₂).symm

/-- If `B₁` is a switching set of `blocks`, then `B₁` is also a switching set of
`switchBlocks blocks B₁`. -/
theorem IsSwitchingSet.isSwitchingSet_switchBlocks [Fintype P] {blocks : B → Finset P}
    {B₁ : Finset B} (hsw : IsSwitchingSet blocks B₁) :
    IsSwitchingSet (switchBlocks blocks B₁) B₁ := by
  obtain ⟨P₁, P₂, h⟩ := hsw
  refine ⟨P₁, P₂, ?_⟩
  rw [← h.switchBlocksWith_eq_switchBlocks]
  exact h.isSwitchingSetWith_switchBlocksWith

/-- Switching commutes with design isomorphism. -/
noncomputable def iso_switchBlocks {P₁ B₁ P₂ B₂ : Type*} [Fintype P₁] [Fintype P₂]
    {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂} (e : Iso blocks₁ blocks₂)
    (S : Finset B₁) :
    Iso (switchBlocks blocks₁ S) (switchBlocks blocks₂ (S.map (Iso.blockEquiv e).toEmbedding)) := by
  refine Iso.mkOfEquivs e.pointEquiv (Iso.blockEquiv e) fun x b ↦ ?_
  have hact : e.pointEquiv x ∈
      switchingActivePoints blocks₂ (S.map (Iso.blockEquiv e).toEmbedding) ↔
      x ∈ switchingActivePoints blocks₁ S := by
    simp only [mem_switchingActivePoints_iff]
    constructor
    · rintro ⟨⟨b₁, hb₁, h1⟩, ⟨b₂, hb₂, h2⟩⟩
      rcases Finset.mem_map.mp hb₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_map.mp hb₂ with ⟨a₂, ha₂, rfl⟩
      exact ⟨⟨a₁, ha₁, (Iso.mem_blocks_iff e x a₁).mp h1⟩,
        ⟨a₂, ha₂, mt (Iso.mem_blocks_iff e x a₂).mpr h2⟩⟩
    · rintro ⟨⟨a₁, ha₁, h1⟩, ⟨a₂, ha₂, h2⟩⟩
      exact ⟨⟨Iso.blockEquiv e a₁, Finset.mem_map.mpr ⟨a₁, ha₁, rfl⟩,
          (Iso.mem_blocks_iff e x a₁).mpr h1⟩,
        ⟨Iso.blockEquiv e a₂, Finset.mem_map.mpr ⟨a₂, ha₂, rfl⟩,
          mt (Iso.mem_blocks_iff e x a₂).mp h2⟩⟩
  have hmemS : Iso.blockEquiv e b ∈ S.map (Iso.blockEquiv e).toEmbedding ↔ b ∈ S := by simp
  simp only [mem_switchBlocks_iff, Iso.mem_blocks_iff, hact, hmemS]

end SwitchOperation

section SwitchingTheorem

variable {P B : Type*}

private lemma split_block_partition_union [DecidableEq P] [Fintype P]
    {blocks : B → Finset P} {B₁ : Finset B} {P₁ P₂ : Finset P}
    (hsw : IsSwitchingSetWith blocks B₁ P₁ P₂) {b : B} (hb : b ∈ B₁) :
    blocks b ∩ (P₁ ∪ P₂) = P₂ ∧
      (blocks b ∩ (P₁ ∪ P₂)).card + (blocks b ∩ (Finset.univ \ (P₁ ∪ P₂))).card =
        (blocks b).card := by
  have hsub : P₂ ⊆ blocks b := fun p hp ↦ hsw.2.1 p hp b hb
  have hdisjP₁ : Disjoint P₁ (blocks b) :=
    Finset.disjoint_left.mpr fun p hp₁ hpB ↦ (hsw.1 p hp₁ b hb) hpB
  have hinter : blocks b ∩ (P₁ ∪ P₂) = P₂ := by
    ext p; simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hpB, hp₁ | hp₂⟩
      · exact (Finset.disjoint_left.mp hdisjP₁ hp₁ hpB).elim
      · exact hp₂
    · intro hp₂; exact ⟨hsub hp₂, Or.inr hp₂⟩
  have hdisj : Disjoint (blocks b ∩ (P₁ ∪ P₂)) (blocks b ∩ (Finset.univ \ (P₁ ∪ P₂))) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp2).2).2 (Finset.mem_inter.mp hp1).2
  have hunion : blocks b ∩ (P₁ ∪ P₂) ∪ blocks b ∩ (Finset.univ \ (P₁ ∪ P₂)) = blocks b := by
    ext p; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    tauto
  exact ⟨hinter, by rw [← Finset.card_union_of_disjoint hdisj, hunion]⟩

namespace IsSwitchingSetWith

/-- Double-counting identity on active points: for any nonempty switching set `B₁` in a block
family where every block in `B₁` has cardinality `k`,
`|P \ (P₁ ∪ P₂)| = 2 * (k - |P₂|)`. -/
theorem two_mul_sub_eq_card_active [Fintype P] [DecidableEq P] {blocks : B → Finset P}
    {B₁ : Finset B} {P₁ P₂ : Finset P} {k : ℕ} (hsw : IsSwitchingSetWith blocks B₁ P₁ P₂)
    (hB₁ : B₁.Nonempty) (hk : ∀ b ∈ B₁, (blocks b).card = k) :
    (Finset.univ \ (P₁ ∪ P₂)).card = 2 * (k - P₂.card) := by
  classical
  let active := Finset.univ \ (P₁ ∪ P₂)
  have hblock_active : ∀ b ∈ B₁, (blocks b ∩ active).card = k - P₂.card := by
    intro b hb
    obtain ⟨hinter, hsplit⟩ := split_block_partition_union hsw hb
    rw [hinter, hk b hb] at hsplit
    have hsub : P₂ ⊆ blocks b := fun p hp ↦ hsw.2.1 p hp b hb
    have hle : P₂.card ≤ k := by rw [← hk b hb]; exact Finset.card_le_card hsub
    change P₂.card + (blocks b ∩ active).card = k at hsplit
    omega
  have hdouble : ∑ b ∈ B₁, (blocks b ∩ active).card =
      ∑ p ∈ active, (B₁.filter (p ∈ blocks ·)).card := by
    calc ∑ b ∈ B₁, (blocks b ∩ active).card
        = ∑ b ∈ B₁, ∑ p ∈ active, (if p ∈ blocks b then 1 else 0) :=
          Finset.sum_congr rfl fun b _ ↦ by
            rw [← Finset.card_filter, Finset.inter_comm, Finset.filter_mem_eq_inter]
      _ = ∑ p ∈ active, ∑ b ∈ B₁, (if p ∈ blocks b then 1 else 0) := Finset.sum_comm
      _ = ∑ p ∈ active, (B₁.filter (p ∈ blocks ·)).card :=
          Finset.sum_congr rfl fun p _ ↦ by rw [Finset.card_filter]
  have hLHS : 2 * ∑ b ∈ B₁, (blocks b ∩ active).card = 2 * (B₁.card * (k - P₂.card)) := by
    rw [Finset.sum_congr rfl fun b hb ↦ hblock_active b hb, Finset.sum_const, smul_eq_mul]
  have hRHS : 2 * ∑ p ∈ active, (B₁.filter (p ∈ blocks ·)).card = active.card * B₁.card := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (g := fun _ ↦ B₁.card) fun p hp ↦ ?_,
      Finset.sum_const, smul_eq_mul]
    have hnot : p ∉ P₁ ∧ p ∉ P₂ := by
      have hp' := (Finset.mem_sdiff.mp hp).2
      rwa [Finset.mem_union, not_or] at hp'
    exact hsw.two_mul_card_filter_eq hnot.1 hnot.2
  have heq : 2 * (B₁.card * (k - P₂.card)) = active.card * B₁.card := by
    rw [← hLHS, hdouble, hRHS]
  have hmul : B₁.card * (2 * (k - P₂.card)) = B₁.card * active.card := by linarith
  exact (Nat.eq_of_mul_eq_mul_left hB₁.card_pos hmul).symm

end IsSwitchingSetWith

private lemma card_switchBlocksWith_eq [Fintype P] {blocks : B → Finset P} {B₁ : Finset B}
    {P₁ P₂ : Finset P} {k : ℕ} (hsw : IsSwitchingSetWith blocks B₁ P₁ P₂)
    (hk : ∀ b : B, (blocks b).card = k) (b : B) :
    (switchBlocksWith blocks B₁ P₁ P₂ b).card = k := by
  classical
  by_cases hb : b ∉ B₁
  · have hblk : switchBlocksWith blocks B₁ P₁ P₂ b = blocks b := by
      simp [switchBlocksWith_def, hb]
    rw [hblk, hk b]
  · rw [not_not] at hb
    let active := Finset.univ \ (P₁ ∪ P₂)
    have hact_card := hsw.two_mul_sub_eq_card_active ⟨b, hb⟩ fun b' _ ↦ hk b'
    obtain ⟨hinter, hsplit_old⟩ := split_block_partition_union hsw hb
    have hsub : P₂ ⊆ blocks b := fun p hp ↦ hsw.2.1 p hp b hb
    have hP₂_le : P₂.card ≤ k := by rw [← hk b]; exact Finset.card_le_card hsub
    rw [hinter, hk b] at hsplit_old
    have hblocks_act : (blocks b ∩ active).card = k - P₂.card := by
      change P₂.card + (blocks b ∩ active).card = k at hsplit_old
      omega
    have hsdiff_act : (active \ blocks b).card = k - P₂.card := by
      have hcard := Finset.card_sdiff_add_card_inter active (blocks b)
      rw [Finset.inter_comm, hblocks_act, hact_card] at hcard
      omega
    have hswitch_split : switchBlocksWith blocks B₁ P₁ P₂ b = P₂ ∪ (active \ blocks b) := by
      ext p
      simp only [switchBlocksWith_def, hb, ↓reduceIte, Finset.mem_symmDiff, Finset.mem_union,
        Finset.mem_sdiff, Finset.mem_univ, true_and, active]
      constructor
      · rintro (⟨hpB, hpa⟩ | ⟨hpa, hpB⟩)
        · have hp12 : p ∈ P₁ ∨ p ∈ P₂ := by tauto
          rcases hp12 with hp₁ | hp₂
          · exact (hsw.1 p hp₁ b hb hpB).elim
          · exact Or.inl hp₂
        · exact Or.inr ⟨hpa, hpB⟩
      · rintro (hp₂ | ⟨hpa, hpB⟩)
        · exact Or.inl ⟨hsub hp₂, by simp [hp₂]⟩
        · exact Or.inr ⟨hpa, hpB⟩
    have hdisj_new : Disjoint P₂ (active \ blocks b) := by
      rw [Finset.disjoint_left]
      intro p hp₂ hpa
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hpa).1).2 (Finset.mem_union_right P₁ hp₂)
    rw [hswitch_split, Finset.card_union_of_disjoint hdisj_new, hsdiff_act]
    omega

private lemma card_filter_univ_split_sdiff [Fintype B] [DecidableEq B] (B₁ : Finset B)
    (Q : B → Prop) [DecidablePred Q] :
    (Finset.univ.filter Q).card =
      (B₁.filter Q).card + ((Finset.univ \ B₁).filter Q).card := by
  have hdisj : Disjoint B₁ (Finset.univ \ B₁) := by
    rw [Finset.disjoint_left]
    intro b hb₁ hbs
    exact (Finset.mem_sdiff.mp hbs).2 hb₁
  have hunion : B₁ ∪ (Finset.univ \ B₁) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ B₁)
  have hdisjF : Disjoint (B₁.filter Q) ((Finset.univ \ B₁).filter Q) :=
    hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  conv_lhs => rw [← hunion]
  rw [Finset.filter_union, Finset.card_union_of_disjoint hdisjF]

private lemma card_filter_switchBlocksWith_subset_eq [DecidableEq P] [Fintype P]
    {blocks : B → Finset P} {B₁ : Finset B} {P₁ P₂ : Finset P}
    (hsw : IsSwitchingSetWith blocks B₁ P₁ P₂) (p₁ p₂ : P) :
    (B₁.filter fun b ↦ p₁ ∈ switchBlocksWith blocks B₁ P₁ P₂ b ∧
        p₂ ∈ switchBlocksWith blocks B₁ P₁ P₂ b).card =
      (B₁.filter fun b ↦ p₁ ∈ blocks b ∧ p₂ ∈ blocks b).card := by
  classical
  by_cases hp₁_zero : p₁ ∈ P₁
  · have hL : (B₁.filter fun b ↦ p₁ ∈ switchBlocksWith blocks B₁ P₁ P₂ b ∧
        p₂ ∈ switchBlocksWith blocks B₁ P₁ P₂ b) = ∅ := by
      ext b; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hb h1 _
      rw [mem_switchBlocksWith_of_mem_union (Or.inl hp₁_zero)] at h1
      exact hsw.1 p₁ hp₁_zero b hb h1
    have hR : (B₁.filter fun b ↦ p₁ ∈ blocks b ∧ p₂ ∈ blocks b) = ∅ := by
      ext b; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hb h1 _; exact hsw.1 p₁ hp₁_zero b hb h1
    rw [hL, hR]
  · by_cases hp₂_zero : p₂ ∈ P₁
    · have hL : (B₁.filter fun b ↦ p₁ ∈ switchBlocksWith blocks B₁ P₁ P₂ b ∧
          p₂ ∈ switchBlocksWith blocks B₁ P₁ P₂ b) = ∅ := by
        ext b; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hb _ h2
        rw [mem_switchBlocksWith_of_mem_union (Or.inl hp₂_zero)] at h2
        exact hsw.1 p₂ hp₂_zero b hb h2
      have hR : (B₁.filter fun b ↦ p₁ ∈ blocks b ∧ p₂ ∈ blocks b) = ∅ := by
        ext b; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hb _ h2; exact hsw.1 p₂ hp₂_zero b hb h2
      rw [hL, hR]
    · by_cases hp₁_one : p₁ ∈ P₂ <;> by_cases hp₂_one : p₂ ∈ P₂
      · refine congrArg Finset.card (Finset.filter_congr fun b hb ↦ ?_)
        rw [mem_switchBlocksWith_of_mem_union (Or.inr hp₁_one),
          mem_switchBlocksWith_of_mem_union (Or.inr hp₂_one)]
      · have hL : (B₁.filter fun b ↦ p₁ ∈ switchBlocksWith blocks B₁ P₁ P₂ b ∧
            p₂ ∈ switchBlocksWith blocks B₁ P₁ P₂ b) = B₁.filter (p₂ ∉ blocks ·) := by
          refine Finset.filter_congr fun b hb ↦ ?_
          rw [mem_switchBlocksWith_of_mem_union (Or.inr hp₁_one),
            mem_switchBlocksWith_of_active hb hp₂_zero hp₂_one,
            and_iff_right (hsw.2.1 p₁ hp₁_one b hb)]
        have hR : (B₁.filter fun b ↦ p₁ ∈ blocks b ∧ p₂ ∈ blocks b) =
            B₁.filter (p₂ ∈ blocks ·) :=
          Finset.filter_congr fun b hb ↦ and_iff_right (hsw.2.1 p₁ hp₁_one b hb)
        rw [hL, hR]
        exact ((isSwitchingSetWith_iff_filter.mp hsw).2.2 p₂ hp₂_zero hp₂_one).symm
      · have hL : (B₁.filter fun b ↦ p₁ ∈ switchBlocksWith blocks B₁ P₁ P₂ b ∧
            p₂ ∈ switchBlocksWith blocks B₁ P₁ P₂ b) = B₁.filter (p₁ ∉ blocks ·) := by
          refine Finset.filter_congr fun b hb ↦ ?_
          rw [mem_switchBlocksWith_of_mem_union (Or.inr hp₂_one),
            mem_switchBlocksWith_of_active hb hp₁_zero hp₁_one,
            and_iff_left (hsw.2.1 p₂ hp₂_one b hb)]
        have hR : (B₁.filter fun b ↦ p₁ ∈ blocks b ∧ p₂ ∈ blocks b) =
            B₁.filter (p₁ ∈ blocks ·) :=
          Finset.filter_congr fun b hb ↦ and_iff_left (hsw.2.1 p₂ hp₂_one b hb)
        rw [hL, hR]
        exact ((isSwitchingSetWith_iff_filter.mp hsw).2.2 p₁ hp₁_zero hp₁_one).symm
      · let A₁ := B₁.filter (p₁ ∈ blocks ·)
        let A₂ := B₁.filter (p₂ ∈ blocks ·)
        have hL_eq : (B₁.filter fun b ↦ p₁ ∈ switchBlocksWith blocks B₁ P₁ P₂ b ∧
            p₂ ∈ switchBlocksWith blocks B₁ P₁ P₂ b) = B₁ \ (A₁ ∪ A₂) := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, not_or, A₁, A₂]
          by_cases hb : b ∈ B₁
          · rw [mem_switchBlocksWith_of_active hb hp₁_zero hp₁_one,
              mem_switchBlocksWith_of_active hb hp₂_zero hp₂_one]
            simp [hb]
          · simp [hb]
        have hR_eq : (B₁.filter fun b ↦ p₁ ∈ blocks b ∧ p₂ ∈ blocks b) = A₁ ∩ A₂ := by
          ext b; simp only [Finset.mem_filter, Finset.mem_inter, A₁, A₂]; tauto
        have hsub : A₁ ∪ A₂ ⊆ B₁ :=
          Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hcard_ui := Finset.card_union_add_card_inter A₁ A₂
        have htwo₁ : 2 * A₁.card = B₁.card := by
          convert hsw.two_mul_card_filter_eq hp₁_zero hp₁_one
        have htwo₂ : 2 * A₂.card = B₁.card := by
          convert hsw.two_mul_card_filter_eq hp₂_zero hp₂_one
        have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
        rw [hL_eq, hR_eq]
        change (B₁ \ (A₁ ∪ A₂)).card = (A₁ ∩ A₂).card
        omega

/-- Switching a `2-(v, k, l)` design with respect to a switching set `(B₁, P₁, P₂)` yields a
`2-(v, k, l)` design. -/
theorem IsTwoDesign.isTwoDesign_switchBlocksWith [Fintype P] [Fintype B] {blocks : B → Finset P}
    {v k l : ℕ} (hD : IsTwoDesign blocks v k l) {B₁ : Finset B} {P₁ P₂ : Finset P}
    (hsw : IsSwitchingSetWith blocks B₁ P₁ P₂) :
    IsTwoDesign (switchBlocksWith blocks B₁ P₁ P₂) v k l := by
  classical
  rw [isTwoDesign_iff_filter]
  refine ⟨hD.card_ground, hD.one_lt_blockSize, hD.blockSize_lt_pred,
    fun b ↦ card_switchBlocksWith_eq hsw hD.card_block b, fun p₁ p₂ hne ↦ ?_⟩
  let blocks' := switchBlocksWith blocks B₁ P₁ P₂
  have hout : ((Finset.univ \ B₁).filter fun b : B ↦ p₁ ∈ blocks' b ∧ p₂ ∈ blocks' b).card =
      ((Finset.univ \ B₁).filter fun b : B ↦ p₁ ∈ blocks b ∧ p₂ ∈ blocks b).card := by
    refine congrArg Finset.card (Finset.filter_congr fun b hb ↦ ?_)
    have hnb : b ∉ B₁ := (Finset.mem_sdiff.mp hb).2
    rw [mem_switchBlocksWith_of_notMem hnb, mem_switchBlocksWith_of_notMem hnb]
  rw [card_filter_univ_split_sdiff B₁ (fun b : B ↦ p₁ ∈ blocks' b ∧ p₂ ∈ blocks' b),
    card_filter_switchBlocksWith_subset_eq hsw p₁ p₂, hout,
    ← card_filter_univ_split_sdiff B₁ (fun b : B ↦ p₁ ∈ blocks b ∧ p₂ ∈ blocks b)]
  exact hD.card_pair_filter_eq hne

/-- Switching a `2-(v, k, l)` design with respect to any switching set `B₁` produces a
`2-(v, k, l)` design. -/
theorem IsTwoDesign.isTwoDesign_switchBlocks [Fintype P] [Fintype B] {blocks : B → Finset P}
    {v k l : ℕ} (hD : IsTwoDesign blocks v k l) {B₁ : Finset B} (hsw : IsSwitchingSet blocks B₁) :
    IsTwoDesign (switchBlocks blocks B₁) v k l := by
  obtain ⟨P₁, P₂, h⟩ := hsw
  rw [← h.switchBlocksWith_eq_switchBlocks]
  exact hD.isTwoDesign_switchBlocksWith h

/-- Switching a symmetric `2-(v, k, l)` design with respect to a switching set `B₁` yields a
symmetric `2-(v, k, l)` design. -/
theorem IsSymmetricTwoDesign.isSymmetricTwoDesign_switchBlocks [Fintype P] [Fintype B]
    {blocks : B → Finset P} {v k l : ℕ} (hD : IsSymmetricTwoDesign blocks v k l) {B₁ : Finset B}
    (hsw : IsSwitchingSet blocks B₁) :
    IsSymmetricTwoDesign (switchBlocks blocks B₁) v k l :=
  ⟨hD.isTwoDesign.isTwoDesign_switchBlocks hsw, hD.card_blocks⟩

/-- Single-step switching relation on `(P, B)`: `blocks₂` is obtained from `blocks₁` by switching
on some switching set `B₁`. -/
def SingleSwitchStep [Fintype P] (blocks₁ blocks₂ : B → Finset P) : Prop :=
  ∃ B₁ : Finset B, IsSwitchingSet blocks₁ B₁ ∧ switchBlocks blocks₁ B₁ = blocks₂

/-- Single-step switching is symmetric on block families. -/
lemma singleSwitchStep_symm [Fintype P] {blocks₁ blocks₂ : B → Finset P}
    (h : SingleSwitchStep blocks₁ blocks₂) : SingleSwitchStep blocks₂ blocks₁ := by
  obtain ⟨B₁, hsw, rfl⟩ := h
  exact ⟨B₁, hsw.isSwitchingSet_switchBlocks, switchBlocks_switchBlocks blocks₁ B₁⟩

/-- Multi-step switching equivalence on `B → Finset P`: the equivalence closure of
`SingleSwitchStep`. -/
def IsSwitchingEquivalent [Fintype P] (blocks₁ blocks₂ : B → Finset P) : Prop :=
  Relation.EqvGen SingleSwitchStep blocks₁ blocks₂

/-- Reflexivity of `IsSwitchingEquivalent`. -/
lemma IsSwitchingEquivalent.refl [Fintype P] (blocks : B → Finset P) :
    IsSwitchingEquivalent blocks blocks :=
  Relation.EqvGen.refl blocks

/-- Symmetry of `IsSwitchingEquivalent`. -/
lemma IsSwitchingEquivalent.symm [Fintype P] {blocks₁ blocks₂ : B → Finset P}
    (h : IsSwitchingEquivalent blocks₁ blocks₂) : IsSwitchingEquivalent blocks₂ blocks₁ :=
  Relation.EqvGen.symm _ _ h

/-- Transitivity of `IsSwitchingEquivalent`. -/
lemma IsSwitchingEquivalent.trans [Fintype P] {blocks₁ blocks₂ blocks₃ : B → Finset P}
    (h₁ : IsSwitchingEquivalent blocks₁ blocks₂) (h₂ : IsSwitchingEquivalent blocks₂ blocks₃) :
    IsSwitchingEquivalent blocks₁ blocks₃ :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- A single switch yields switching-equivalent block families. -/
lemma IsSwitchingEquivalent.of_switch [Fintype P] {blocks : B → Finset P} {B₁ : Finset B}
    (hsw : IsSwitchingSet blocks B₁) :
    IsSwitchingEquivalent blocks (switchBlocks blocks B₁) :=
  Relation.EqvGen.rel _ _ ⟨B₁, hsw, rfl⟩

/-- `IsSwitchingEquivalent` preserves and reflects `IsTwoDesign`. -/
theorem IsSwitchingEquivalent.isTwoDesign_iff [Fintype P] [Fintype B]
    {blocks₁ blocks₂ : B → Finset P} {v k l : ℕ} (heq : IsSwitchingEquivalent blocks₁ blocks₂) :
    IsTwoDesign blocks₁ v k l ↔ IsTwoDesign blocks₂ v k l := by
  induction heq with
  | rel b₁ _ hstep =>
    obtain ⟨B₁, hsw, rfl⟩ := hstep
    exact ⟨fun h ↦ h.isTwoDesign_switchBlocks hsw, fun h ↦ by
      rw [← switchBlocks_switchBlocks b₁ B₁]
      exact h.isTwoDesign_switchBlocks hsw.isSwitchingSet_switchBlocks⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `IsSwitchingEquivalent` preserves `IsTwoDesign`. -/
theorem IsSwitchingEquivalent.isTwoDesign [Fintype P] [Fintype B] {blocks₁ blocks₂ : B → Finset P}
    {v k l : ℕ} (heq : IsSwitchingEquivalent blocks₁ blocks₂) (hD : IsTwoDesign blocks₁ v k l) :
    IsTwoDesign blocks₂ v k l :=
  heq.isTwoDesign_iff.mp hD

/-- `IsSwitchingEquivalent` preserves `IsSymmetricTwoDesign`. -/
theorem IsSwitchingEquivalent.isSymmetricTwoDesign [Fintype P] [Fintype B]
    {blocks₁ blocks₂ : B → Finset P} {v k l : ℕ} (heq : IsSwitchingEquivalent blocks₁ blocks₂)
    (hD : IsSymmetricTwoDesign blocks₁ v k l) :
    IsSymmetricTwoDesign blocks₂ v k l :=
  ⟨heq.isTwoDesign hD.isTwoDesign, hD.card_blocks⟩

end SwitchingTheorem

end Papers.arxiv_2108_02529

end
