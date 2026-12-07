module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Andrea Švob, "Switching for
   2-designs", arXiv:2108.02529, https://arxiv.org/abs/2108.02529. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_02529.Switching

/-!
# Combinatorial Trades, Dual Trade Subdesigns, and Size-`2` Switching Sets

This module formalizes combinatorial block trades (`Section 1`, lines 90–93), Remark 3
(``, lines 154–157), and Remark 4 (lines 160–162) of `arXiv:2108.02529v2`
(Section 2), together with concrete Fano plane witnesses and counterexamples.

## Main declarations

- `Papers.arxiv_2108_02529.IsBlockTrade`,
  `Papers.arxiv_2108_02529.IsBlockTrade.isBIBD_sdiff_union`,
  `Papers.arxiv_2108_02529.isBlockTrade_of_disjoint_subdesigns`,
  `Papers.arxiv_2108_02529.IsSymmetricTwoDesign.isBlockTrade_image_switchBlocks`: combinatorial
  `2`-trades, `Finset.IsBIBD` replacement, trades from disjoint subdesigns, and trades induced by
  switching symmetric `2`-designs on switching sets of size `4 ≤ B₁.card`.
- `Papers.arxiv_2108_02529.tradeDualBlocksWith`,
  `Papers.arxiv_2108_02529.tradeDualBlocks`,
  `Papers.arxiv_2108_02529.IsSymmetricTwoDesign.isTwoDesign_tradeDualBlocksWith`,
  `Papers.arxiv_2108_02529.IsSymmetricTwoDesign.isTwoDesign_tradeDualBlocks`,
  `Papers.arxiv_2108_02529.not_isTwoDesign_tradeDualBlocks_fano_pair`: repaired dual trade
  subdesign theorem (`4 ≤ B₁.card`) and Fano-pair counterexample for `|B₁| = 2`.
- `Papers.arxiv_2108_02529.IsSwitchingSetWith.even_card_of_exists_active`,
  `Papers.arxiv_2108_02529.IsSymmetricTwoDesign.even_card_of_isSwitchingSet`,
  `Papers.arxiv_2108_02529.isSwitchingSet_singleton`,
  `Papers.arxiv_2108_02529.isSwitchingSet_pair`,
  `Papers.arxiv_2108_02529.switchBlocksPairIso`,
  `Papers.arxiv_2108_02529.iso_of_switchBlocks_card_eq_two`,
  `Papers.arxiv_2108_02529.not_even_card_isSwitchingSet_fano_singleton`,
  `Papers.arxiv_2108_02529.not_isSwitchingSet_fano_three`: evenness on active sets, singleton and
  pair switching sets, isomorphism under size-`2` switching, Fano singleton parity counterexample,
  and negative Fano-triple witness.

## Source correspondence

- `main.tex` (`arXiv:2108.02529v2`):
  - Section 1 (lines 90–93): `IsBlockTrade`, `IsBlockTrade.isBIBD_sdiff_union`,
    `isBlockTrade_of_disjoint_subdesigns`, `IsSymmetricTwoDesign.isBlockTrade_image_switchBlocks`.
  - Remark `` (lines 154–157): `tradeDualBlocksWith`, `tradeDualBlocks`,
    `IsSymmetricTwoDesign.isTwoDesign_tradeDualBlocksWith`,
    `IsSymmetricTwoDesign.isTwoDesign_tradeDualBlocks`,
    `not_isTwoDesign_tradeDualBlocks_fano_pair`.
  - Remark 4 (lines 160–162): `IsSwitchingSetWith.even_card_of_exists_active`,
    `IsSymmetricTwoDesign.even_card_of_isSwitchingSet`, `isSwitchingSet_pair`,
    `switchBlocksPairIso`, `iso_of_switchBlocks_card_eq_two`,
    `not_even_card_isSwitchingSet_fano_singleton`.

## Formalization Notes

- Remark `` (lines 154–157) requires `4 ≤ |B₁|`: for `|B₁| = 2`, the induced
  structure has `2` points and block size `1`, failing `1 < k' < v' - 1` (and for the Fano plane
  `(7, 3, 1)` gives `l' = 0`), witnessed by `not_isTwoDesign_tradeDualBlocks_fano_pair`.
- Remark 4 (line 160) requires an active point `p ∈ P \ (P₁ ∪ P₂)` (equivalently `2 ≤ |B₁|` on
  symmetric designs): any singleton `{b}` satisfies Definition 1 with `P₁ = P \ b` and `P₂ = b`,
  giving `|B₁| = 1`, witnessed on the Fano plane by `not_even_card_isSwitchingSet_fano_singleton`.
-/

@[expose] public section

open BlockIncidence

namespace Papers.arxiv_2108_02529

section TradeSubdesigns

variable {P B : Type*}

/-- Sub-incidence structure of `dualBlocks blocks` on point set `{b : B // b ∈ B₁}` and block set
`{p : P // p ∉ P₁ ∧ p ∉ P₂}`. -/
noncomputable def tradeDualBlocksWith (blocks : B → Finset P) (B₁ : Finset B)
    (P₁ P₂ : Finset P) : {p : P // p ∉ P₁ ∧ p ∉ P₂} → Finset {b : B // b ∈ B₁} := by
  classical
  exact fun p ↦ Finset.univ.filter fun b : {b : B // b ∈ B₁} ↦ p.1 ∈ blocks b.1

/-- Definitional unfolding of `tradeDualBlocksWith`. -/
lemma tradeDualBlocksWith_def (blocks : B → Finset P) (B₁ : Finset B) (P₁ P₂ : Finset P) :
    tradeDualBlocksWith blocks B₁ P₁ P₂ =
      (by
        classical
        exact fun p : {p : P // p ∉ P₁ ∧ p ∉ P₂} ↦
          Finset.univ.filter fun b : {b : B // b ∈ B₁} ↦ p.1 ∈ blocks b.1) :=
  rfl

/-- Membership in `tradeDualBlocksWith` matches membership in `dualBlocks blocks`. -/
@[simp, grind =]
lemma mem_tradeDualBlocksWith_iff_mem_dualBlocks [Fintype B] (blocks : B → Finset P)
    (B₁ : Finset B) (P₁ P₂ : Finset P) (p : {p : P // p ∉ P₁ ∧ p ∉ P₂})
    (b : {b : B // b ∈ B₁}) :
    b ∈ tradeDualBlocksWith blocks B₁ P₁ P₂ p ↔ b.1 ∈ dualBlocks blocks p.1 := by
  classical simp [tradeDualBlocksWith_def, mem_dualBlocks_iff]

/-- Canonical dual trade subdesign on point set `{b : B // b ∈ B₁}` and active block set
`{p : P // p ∈ switchingActivePoints blocks B₁}`. -/
noncomputable def tradeDualBlocks [Fintype P] (blocks : B → Finset P) (B₁ : Finset B) :
    {p : P // p ∈ switchingActivePoints blocks B₁} → Finset {b : B // b ∈ B₁} := by
  classical
  exact fun p ↦ Finset.univ.filter fun b : {b : B // b ∈ B₁} ↦ p.1 ∈ blocks b.1

/-- Definitional unfolding of `tradeDualBlocks`. -/
lemma tradeDualBlocks_def [Fintype P] (blocks : B → Finset P) (B₁ : Finset B) :
    tradeDualBlocks blocks B₁ =
      (by
        classical
        exact fun p : {p : P // p ∈ switchingActivePoints blocks B₁} ↦
          Finset.univ.filter fun b : {b : B // b ∈ B₁} ↦ p.1 ∈ blocks b.1) :=
  rfl

/-- Membership in `tradeDualBlocks` matches membership in `dualBlocks blocks`. -/
@[simp, grind =]
lemma mem_tradeDualBlocks_iff [Fintype P] [Fintype B] (blocks : B → Finset P) (B₁ : Finset B)
    (p : {p : P // p ∈ switchingActivePoints blocks B₁}) (b : {b : B // b ∈ B₁}) :
    b ∈ tradeDualBlocks blocks B₁ p ↔ b.1 ∈ dualBlocks blocks p.1 := by
  classical simp [tradeDualBlocks_def, mem_dualBlocks_iff]

/-- Canonical equivalence between `tradeDualBlocksWith` and `tradeDualBlocks` for nonempty `B₁`. -/
noncomputable def tradeDualBlocksWithIso [Fintype P] (blocks : B → Finset P) {B₁ : Finset B}
    {P₁ P₂ : Finset P} (hsw : IsSwitchingSetWith blocks B₁ P₁ P₂) (hB₁ : B₁.Nonempty) :
    Iso (tradeDualBlocksWith blocks B₁ P₁ P₂) (tradeDualBlocks blocks B₁) :=
  Iso.mkOfEquivs (Equiv.refl _)
    (Equiv.subtypeEquivRight fun _ ↦ hsw.notMem_and_notMem_iff_mem_switchingActivePoints hB₁)
    fun b p ↦ by
      classical simp [tradeDualBlocksWith_def, tradeDualBlocks_def]

namespace IsSymmetricTwoDesign

private lemma exists_active_of_two_le [Fintype P] [Fintype B] {blocks : B → Finset P} {v k l : ℕ}
    (hD : IsSymmetricTwoDesign blocks v k l) {B₁ : Finset B} {P₁ P₂ : Finset P}
    (hsw : IsSwitchingSetWith blocks B₁ P₁ P₂) (h2 : 2 ≤ B₁.card) :
    ∃ p : P, p ∉ P₁ ∧ p ∉ P₂ := by
  by_contra hnone
  push Not at hnone
  obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < B₁.card)
  have hblocks : ∀ b ∈ B₁, blocks b = P₂ := fun b hb ↦ by
    ext p
    refine ⟨fun hp ↦ ?_, fun hp ↦ hsw.2.1 p hp b hb⟩
    by_cases hp₁ : p ∈ P₁
    · exact (hsw.1 p hp₁ b hb hp).elim
    · exact hnone p hp₁
  exact hne (hD.injective_blocks ((hblocks b₁ hb₁).trans (hblocks b₂ hb₂).symm))

/-- Dual trade subdesign theorem: for any symmetric `2-(v, k, l)` design and any switching set
`(B₁, P₁, P₂)` of size `4 ≤ |B₁|`, the dual trade incidence structure on `B₁` and
`P \ (P₁ ∪ P₂)` is a `2-(|B₁|, |B₁| / 2, l - |P₂|)` design. -/
theorem isTwoDesign_tradeDualBlocksWith [Fintype P] [Fintype B] [DecidableEq P]
    {blocks : B → Finset P} {v k l : ℕ} (hD : IsSymmetricTwoDesign blocks v k l) {B₁ : Finset B}
    {P₁ P₂ : Finset P} (hsw : IsSwitchingSetWith blocks B₁ P₁ P₂) (h4 : 4 ≤ B₁.card) :
    IsTwoDesign (tradeDualBlocksWith blocks B₁ P₁ P₂) B₁.card (B₁.card / 2) (l - P₂.card) := by
  classical
  obtain ⟨p₀, hp₀₁, hp₀₂⟩ := hD.exists_active_of_two_le hsw (by omega)
  have htwo₀ := hsw.two_mul_card_filter_eq hp₀₁ hp₀₂
  have hdiv : 2 ≤ B₁.card / 2 := by omega
  have hlt : B₁.card / 2 < B₁.card - 1 := by omega
  rw [isTwoDesign_iff_filter]
  refine ⟨Fintype.card_coe B₁, by omega, hlt, fun p ↦ ?_, fun b₁ b₂ hne ↦ ?_⟩
  · have htwo := hsw.two_mul_card_filter_eq p.2.1 p.2.2
    have hbij : (tradeDualBlocksWith blocks B₁ P₁ P₂ p).card =
        (B₁.filter (p.1 ∈ blocks ·)).card := by
      refine Finset.card_bij (fun b _ ↦ b.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      · intro b hb
        rw [mem_tradeDualBlocksWith_iff_mem_dualBlocks, mem_dualBlocks_iff] at hb
        exact Finset.mem_filter.mpr ⟨b.2, hb⟩
      · intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hbB₁, hpb⟩
        refine ⟨⟨b, hbB₁⟩, ?_, rfl⟩
        rw [mem_tradeDualBlocksWith_iff_mem_dualBlocks, mem_dualBlocks_iff]
        exact hpb
    rw [hbij]; omega
  · have hbne : b₁.1 ≠ b₂.1 := fun h ↦ hne (Subtype.ext h)
    have hinter := hD.blockInter_card_eq hbne
    have hP₂sub : P₂ ⊆ blocks b₁.1 ∩ blocks b₂.1 :=
      Finset.subset_inter (fun p hp ↦ hsw.2.1 p hp b₁.1 b₁.2)
        (fun p hp ↦ hsw.2.1 p hp b₂.1 b₂.2)
    have hbij : (Finset.univ.filter fun p : {p : P // p ∉ P₁ ∧ p ∉ P₂} ↦
        b₁ ∈ tradeDualBlocksWith blocks B₁ P₁ P₂ p ∧
          b₂ ∈ tradeDualBlocksWith blocks B₁ P₁ P₂ p).card =
        ((blocks b₁.1 ∩ blocks b₂.1) \ P₂).card := by
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, h1, h2⟩
        rw [mem_tradeDualBlocksWith_iff_mem_dualBlocks, mem_dualBlocks_iff] at h1
        rw [mem_tradeDualBlocksWith_iff_mem_dualBlocks, mem_dualBlocks_iff] at h2
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨h1, h2⟩, p.2.2⟩
      · intro p hp
        rcases Finset.mem_sdiff.mp hp with ⟨hpinter, hp₂⟩
        rcases Finset.mem_inter.mp hpinter with ⟨h1, h2⟩
        have hp₁ : p ∉ P₁ := fun hm ↦ hsw.1 p hm b₁.1 b₁.2 h1
        refine ⟨⟨p, hp₁, hp₂⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
        · rw [mem_tradeDualBlocksWith_iff_mem_dualBlocks, mem_dualBlocks_iff]; exact h1
        · rw [mem_tradeDualBlocksWith_iff_mem_dualBlocks, mem_dualBlocks_iff]; exact h2
    have hsdiff := Finset.card_sdiff_add_card_eq_card hP₂sub
    rw [hinter] at hsdiff
    rw [hbij]; omega

/-- The replication index `l - P₂.card` of the dual trade subdesign is strictly positive whenever
`4 ≤ B₁.card`. -/
theorem tradeDualBlocksWith_pos_lambda [Fintype P] [Fintype B]
    {blocks : B → Finset P} {v k l : ℕ} (hD : IsSymmetricTwoDesign blocks v k l) {B₁ : Finset B}
    {P₁ P₂ : Finset P} (hsw : IsSwitchingSetWith blocks B₁ P₁ P₂) (h4 : 4 ≤ B₁.card) :
    0 < l - P₂.card := by
  classical
  obtain ⟨p₀, hp₀₁, hp₀₂⟩ := hD.exists_active_of_two_le hsw (by omega)
  exact (hD.isTwoDesign_tradeDualBlocksWith hsw h4).pos_lambda_of_nonempty ⟨⟨p₀, hp₀₁, hp₀₂⟩⟩

/-- For `4 ≤ B₁.card`, `tradeDualBlocks blocks B₁` is a `2-(|B₁|, |B₁| / 2, l - |P₂|)` design. -/
theorem isTwoDesign_tradeDualBlocks [Fintype P] [Fintype B] {blocks : B → Finset P}
    {v k l : ℕ} (hD : IsSymmetricTwoDesign blocks v k l) {B₁ : Finset B}
    (hsw : IsSwitchingSet blocks B₁) (h4 : 4 ≤ B₁.card) :
    IsTwoDesign (tradeDualBlocks blocks B₁) B₁.card (B₁.card / 2)
      (l - (switchingOnePoints blocks B₁).card) := by
  classical
  obtain ⟨P₁, P₂, h⟩ := hsw
  have hB₁ : B₁.Nonempty := Finset.card_pos.mp (by omega)
  have h1 := hD.isTwoDesign_tradeDualBlocksWith h h4
  rw [← h.eq_switchingOnePoints hB₁]
  exact (iso_isTwoDesign_iff (tradeDualBlocksWithIso blocks h hB₁)).mp h1

end IsSymmetricTwoDesign

end TradeSubdesigns

section RemarkTwo

variable {P B : Type*}

/-- Any switching set `(B₁, P₁, P₂)` admitting at least one active point `p ∉ P₁ ∧ p ∉ P₂` has
even cardinality. -/
theorem IsSwitchingSetWith.even_card_of_exists_active {blocks : B → Finset P} {B₁ : Finset B}
    {P₁ P₂ : Finset P} (hsw : IsSwitchingSetWith blocks B₁ P₁ P₂)
    (hact : ∃ p : P, p ∉ P₁ ∧ p ∉ P₂) : Even B₁.card := by
  classical
  obtain ⟨p, hp₁, hp₂⟩ := hact
  have htwo := hsw.two_mul_card_filter_eq hp₁ hp₂
  exact ⟨(B₁.filter (p ∈ blocks ·)).card, by omega⟩

/-- On any symmetric `2-(v, k, l)` design, every switching set `B₁` with `2 ≤ B₁.card` has even
cardinality. -/
theorem IsSymmetricTwoDesign.even_card_of_isSwitchingSet [Fintype P] [Fintype B]
    {blocks : B → Finset P} {v k l : ℕ} (hD : IsSymmetricTwoDesign blocks v k l) {B₁ : Finset B}
    (hsw : IsSwitchingSet blocks B₁) (h2 : 2 ≤ B₁.card) : Even B₁.card := by
  obtain ⟨P₁, P₂, h⟩ := hsw
  exact h.even_card_of_exists_active (hD.exists_active_of_two_le h h2)

private lemma card_pair_filter_eq_one {α : Type*} [DecidableEq α] (b₁ b₂ : α) (hne : b₁ ≠ b₂)
    (P : α → Prop) [DecidablePred P] (h1 : P b₁) (h2 : ¬ P b₂) :
    (({b₁, b₂} : Finset α).filter P).card = 1 := by
  have heq : ({b₁, b₂} : Finset α).filter P = {b₁} := by
    ext b; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hb⟩
      · exact rfl
      · exact (h2 hb).elim
    · rintro rfl; exact ⟨Or.inl rfl, h1⟩
  rw [heq, Finset.card_singleton]

/-- Any pair of blocks `{b₁, b₂}` forms a switching set with `P₁ = univ \ (blocks b₁ ∪ blocks b₂)`
and `P₂ = blocks b₁ ∩ blocks b₂`. -/
theorem isSwitchingSetWith_pair [Fintype P] [DecidableEq P] [DecidableEq B]
    (blocks : B → Finset P) (b₁ b₂ : B) :
    IsSwitchingSetWith blocks {b₁, b₂} (Finset.univ \ (blocks b₁ ∪ blocks b₂))
      (blocks b₁ ∩ blocks b₂) := by
  rw [isSwitchingSetWith_iff_filter]
  refine ⟨fun p hp b hb ↦ ?_, fun p hp b hb ↦ ?_, fun p hp₁ hp₂ ↦ ?_⟩
  · have hnu := (Finset.mem_sdiff.mp hp).2
    rw [Finset.mem_union, not_or] at hnu
    rcases Finset.mem_insert.mp hb with rfl | hb₂
    · exact hnu.1
    · rw [Finset.mem_singleton.mp hb₂]; exact hnu.2
  · rw [Finset.mem_inter] at hp
    rcases Finset.mem_insert.mp hb with rfl | hb₂
    · exact hp.1
    · rw [Finset.mem_singleton.mp hb₂]; exact hp.2
  · rw [Finset.mem_sdiff, Finset.mem_union, not_and_or, not_not] at hp₁
    rw [Finset.mem_inter] at hp₂
    have hmem_or : p ∈ blocks b₁ ∨ p ∈ blocks b₂ := by
      rcases hp₁ with h | h
      · exact (h (Finset.mem_univ p)).elim
      · exact h
    by_cases hne : b₁ = b₂
    · subst hne; tauto
    · rcases hmem_or with h1 | h2
      · have h2 : p ∉ blocks b₂ := fun h2 ↦ hp₂ ⟨h1, h2⟩
        rw [card_pair_filter_eq_one b₁ b₂ hne (p ∈ blocks ·) h1 h2, Finset.pair_comm b₁ b₂,
          card_pair_filter_eq_one b₂ b₁ (Ne.symm hne) (p ∉ blocks ·) h2 (not_not.mpr h1)]
      · have h1 : p ∉ blocks b₁ := fun h1 ↦ hp₂ ⟨h1, h2⟩
        rw [Finset.pair_comm b₁ b₂,
          card_pair_filter_eq_one b₂ b₁ (Ne.symm hne) (p ∈ blocks ·) h2 h1,
          Finset.pair_comm b₂ b₁,
          card_pair_filter_eq_one b₁ b₂ hne (p ∉ blocks ·) h1 (not_not.mpr h2)]

/-- Every pair `{b₁, b₂}` of blocks in a finite-ground block family is a switching set. -/
theorem isSwitchingSet_pair [Finite P] [DecidableEq B] (blocks : B → Finset P) (b₁ b₂ : B) :
    IsSwitchingSet blocks {b₁, b₂} := by
  classical
  have := Fintype.ofFinite P
  exact ⟨_, _, isSwitchingSetWith_pair blocks b₁ b₂⟩

/-- Switching with respect to `{b₁, b₂}` yields a block family isomorphic to `blocks` via the
block transposition `Equiv.swap b₁ b₂`. -/
noncomputable def switchBlocksPairIso [Fintype P] [DecidableEq B] (blocks : B → Finset P)
    (b₁ b₂ : B) : Iso blocks (switchBlocks blocks {b₁, b₂}) := by
  refine Iso.mkOfEquivs (Equiv.refl P) (Equiv.swap b₁ b₂) fun x b ↦ ?_
  simp only [Equiv.refl_apply, mem_switchBlocks_iff, Xor, mem_switchingActivePoints_iff]
  by_cases h1 : b = b₁
  · subst h1
    rw [Equiv.swap_apply_left]
    by_cases hne : b = b₂
    · subst hne; simp
    · by_cases hx1 : x ∈ blocks b <;> by_cases hx2 : x ∈ blocks b₂ <;> simp [hx1, hx2]
  · by_cases h2 : b = b₂
    · subst h2
      rw [Equiv.swap_apply_right]
      by_cases hx1 : x ∈ blocks b₁ <;> by_cases hx2 : x ∈ blocks b <;> simp [hx1, hx2]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hnb : b ∉ ({b₁, b₂} : Finset B) := by simp [h1, h2]
      simp [hnb]

/-- Switching with respect to any block subset `B₁` of cardinality `2` produces a block family
isomorphic to `blocks`. -/
theorem iso_of_switchBlocks_card_eq_two [Fintype P] (blocks : B → Finset P) {B₁ : Finset B}
    (hcard : B₁.card = 2) : Nonempty (Iso blocks (switchBlocks blocks B₁)) := by
  classical
  obtain ⟨b₁, b₂, _, rfl⟩ := Finset.card_eq_two.mp hcard
  exact ⟨switchBlocksPairIso blocks b₁ b₂⟩

/-- Every singleton `{b}` is a switching set with `P₁ = univ \ blocks b` and `P₂ = blocks b`
(having empty active point set `P \ (P₁ ∪ P₂)`). -/
theorem isSwitchingSet_singleton [Finite P] (blocks : B → Finset P) (b : B) :
    IsSwitchingSet blocks {b} := by
  classical
  have := Fintype.ofFinite P
  refine ⟨Finset.univ \ blocks b, blocks b, ?_⟩
  rw [isSwitchingSetWith_iff_filter]
  refine ⟨fun p hp b' hb' ↦ ?_, fun p hp b' hb' ↦ ?_, fun p hp₁ hp₂ ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hb']; exact (Finset.mem_sdiff.mp hp).2
  · rw [Finset.mem_singleton.mp hb']; exact hp
  · exfalso; exact hp₁ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp₂⟩)

end RemarkTwo

section FanoSwitchingWitnesses

/-- On the Fano plane `2-(7, 3, 1)`, any pair of distinct blocks `b₁ ≠ b₂` forms a switching set
of cardinality `2`, yet the induced dual structure `tradeDualBlocks fanoBlocks {b₁, b₂}` is not a
`2`-design for any `(v', k', l')` (since `v' = 2` contradicts `1 < k' < v' - 1`, and
`1 - |fanoBlocks b₁ ∩ fanoBlocks b₂| = 0`). -/
theorem not_isTwoDesign_tradeDualBlocks_fano_pair
    {b₁ b₂ : Finset.paleySevenDiffSet.differenceSetDevelopment} (hne : b₁ ≠ b₂) :
    IsSwitchingSetWith fanoBlocks {b₁, b₂}
        (Finset.univ \ (fanoBlocks b₁ ∪ fanoBlocks b₂)) (fanoBlocks b₁ ∩ fanoBlocks b₂) ∧
      ({b₁, b₂} : Finset _).card = 2 ∧
      (1 - (fanoBlocks b₁ ∩ fanoBlocks b₂).card = 0) ∧
      ¬ ∃ v' k' l', IsTwoDesign (tradeDualBlocks fanoBlocks {b₁, b₂}) v' k' l' := by
  refine ⟨isSwitchingSetWith_pair fanoBlocks b₁ b₂, Finset.card_pair hne, ?_, ?_⟩
  · rw [isSymmetricTwoDesign_fano.blockInter_card_eq hne]
  · rintro ⟨v', k', l', hT⟩
    have hv : v' = 2 := by
      have hcard := hT.card_ground
      rw [Fintype.card_coe, Finset.card_pair hne] at hcard
      exact hcard.symm
    have hk1 := hT.one_lt_blockSize
    have hkv := hT.blockSize_lt_pred
    omega

/-- On the Fano plane `2-(7, 3, 1)`, every singleton `{b}` is a nonempty proper switching set
(`|{b}| = 1 < 7`) of odd cardinality whose active point set `switchingActivePoints` is
empty. -/
theorem not_even_card_isSwitchingSet_fano_singleton
    (b : Finset.paleySevenDiffSet.differenceSetDevelopment) :
    IsSymmetricTwoDesign fanoBlocks 7 3 1 ∧
      IsSwitchingSet fanoBlocks {b} ∧
      ({b} : Finset _).Nonempty ∧
      ({b} : Finset _).card < Fintype.card Finset.paleySevenDiffSet.differenceSetDevelopment ∧
      switchingActivePoints fanoBlocks {b} = ∅ ∧
      ¬ Even ({b} : Finset _).card := by
  refine ⟨isSymmetricTwoDesign_fano, isSwitchingSet_singleton fanoBlocks b,
    Finset.singleton_nonempty b, ?_, ?_, ?_⟩
  · rw [Finset.card_singleton, isSymmetricTwoDesign_fano.card_blocks]; decide
  · ext p; simp
  · rw [Finset.card_singleton]; decide

/-- Negative switching-set witness: no `3`-element subset of Fano plane blocks can be a switching
set. -/
theorem not_isSwitchingSet_fano_three
    {B₁ : Finset Finset.paleySevenDiffSet.differenceSetDevelopment} (h3 : B₁.card = 3) :
    ¬ IsSwitchingSet fanoBlocks B₁ := by
  intro hsw
  have heven := isSymmetricTwoDesign_fano.even_card_of_isSwitchingSet hsw (by omega)
  rw [h3] at heven
  exact (by decide : ¬ Even (3 : ℕ)) heven

end FanoSwitchingWitnesses

section CombinatorialTrades

variable {P B : Type*}

/-- A combinatorial `2`-trade `(T₁, T₂)` of block size `k` on `P` consists of two disjoint
nonempty collections `T₁, T₂ : Finset (Finset P)` of `k`-element blocks such that `1 < k` and
every pair of distinct points `p₁ ≠ p₂` lies in equally many blocks of `T₁` and of
`T₂`. -/
def IsBlockTrade (T₁ T₂ : Finset (Finset P)) (k : ℕ) : Prop :=
  Disjoint T₁ T₂ ∧ T₁.Nonempty ∧ 1 < k ∧
    (∀ β ∈ T₁, β.card = k) ∧ (∀ β ∈ T₂, β.card = k) ∧
    ∀ ⦃p₁ p₂ : P⦄, p₁ ≠ p₂ →
      (by classical
        exact (T₁.filter fun β ↦ p₁ ∈ β ∧ p₂ ∈ β).card =
          (T₂.filter fun β ↦ p₁ ∈ β ∧ p₂ ∈ β).card)

/-- Definitional unfolding of `IsBlockTrade`. -/
lemma isBlockTrade_def (T₁ T₂ : Finset (Finset P)) (k : ℕ) :
    IsBlockTrade T₁ T₂ k =
      (Disjoint T₁ T₂ ∧ T₁.Nonempty ∧ 1 < k ∧
        (∀ β ∈ T₁, β.card = k) ∧ (∀ β ∈ T₂, β.card = k) ∧
        ∀ ⦃p₁ p₂ : P⦄, p₁ ≠ p₂ →
          (by classical
            exact (T₁.filter fun β ↦ p₁ ∈ β ∧ p₂ ∈ β).card =
              (T₂.filter fun β ↦ p₁ ∈ β ∧ p₂ ∈ β).card)) := rfl

/-- Characterization of `IsBlockTrade`. -/
@[simp, grind =]
lemma isBlockTrade_iff {T₁ T₂ : Finset (Finset P)} {k : ℕ} :
    IsBlockTrade T₁ T₂ k ↔
      Disjoint T₁ T₂ ∧ T₁.Nonempty ∧ 1 < k ∧
        (∀ β ∈ T₁, β.card = k) ∧ (∀ β ∈ T₂, β.card = k) ∧
        ∀ ⦃p₁ p₂ : P⦄, p₁ ≠ p₂ →
          (by classical
            exact (T₁.filter fun β ↦ p₁ ∈ β ∧ p₂ ∈ β).card =
              (T₂.filter fun β ↦ p₁ ∈ β ∧ p₂ ∈ β).card) := Iff.rfl

/-- Filter characterization of `IsBlockTrade` under `[DecidableEq P]`. -/
lemma isBlockTrade_iff_filter [DecidableEq P] {T₁ T₂ : Finset (Finset P)} {k : ℕ} :
    IsBlockTrade T₁ T₂ k ↔
      Disjoint T₁ T₂ ∧ T₁.Nonempty ∧ 1 < k ∧
        (∀ β ∈ T₁, β.card = k) ∧ (∀ β ∈ T₂, β.card = k) ∧
        ∀ ⦃p₁ p₂ : P⦄, p₁ ≠ p₂ →
          (T₁.filter fun β ↦ p₁ ∈ β ∧ p₂ ∈ β).card =
            (T₂.filter fun β ↦ p₁ ∈ β ∧ p₂ ∈ β).card := by
  rw [isBlockTrade_def]; congr!

/-- Symmetry of `IsBlockTrade`. -/
theorem IsBlockTrade.symm {T₁ T₂ : Finset (Finset P)} {k : ℕ} (h : IsBlockTrade T₁ T₂ k) :
    IsBlockTrade T₂ T₁ k := by
  classical
  rw [isBlockTrade_iff_filter] at h ⊢
  rcases h with ⟨hdisj, ⟨β₀, hβ₀⟩, hk, hk₁, hk₂, hpair⟩
  have h1 : 1 < β₀.card := by rw [hk₁ β₀ hβ₀]; exact hk
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp h1
  have hpos : 0 < (T₂.filter fun β ↦ p₁ ∈ β ∧ p₂ ∈ β).card := by
    rw [← hpair hne]
    exact Finset.card_pos.mpr ⟨β₀, Finset.mem_filter.mpr ⟨hβ₀, hp₁, hp₂⟩⟩
  obtain ⟨γ₀, hγ₀⟩ := Finset.card_pos.mp hpos
  exact ⟨hdisj.symm, ⟨γ₀, (Finset.mem_filter.mp hγ₀).1⟩, hk, hk₂, hk₁,
    fun p₁ p₂ hne ↦ (hpair hne).symm⟩

/-- Block-replacement property of a combinatorial `2`-trade: if a simple `2-(v, k, l)` design `S`
(`S.IsBIBD v k l`) contains `T₁` and `S \ T₁` is disjoint from `T₂`, replacing `T₁` by `T₂`
yields another `2-(v, k, l)` design `(S \ T₁) ∪ T₂`. -/
theorem IsBlockTrade.isBIBD_sdiff_union [Fintype P] [DecidableEq P]
    {T₁ T₂ S : Finset (Finset P)} {v k l : ℕ} (hT : IsBlockTrade T₁ T₂ k)
    (hS : S.IsBIBD v k l) (hsub : T₁ ⊆ S) (hdisj : Disjoint (S \ T₁) T₂) :
    ((S \ T₁) ∪ T₂).IsBIBD v k l := by
  rcases isBlockTrade_iff_filter.mp hT with ⟨_, _, _, _, hk₂, hpair⟩
  rw [Finset.isBIBD_iff] at hS ⊢
  rcases hS with ⟨hv, hl, hkS, hpairS⟩
  refine ⟨hv, hl, fun β hβ ↦ ?_, fun U hU ↦ ?_⟩
  · rcases Finset.mem_union.mp hβ with hβ₁ | hβ₂
    · exact hkS β (Finset.mem_sdiff.mp hβ₁).1
    · exact hk₂ β hβ₂
  · obtain ⟨p₁, p₂, hne, rfl⟩ := Finset.card_eq_two.mp hU
    have hsplitS : S = (S \ T₁) ∪ T₁ := (Finset.sdiff_union_of_subset hsub).symm
    have hdisjS : Disjoint (S \ T₁) T₁ := Finset.sdiff_disjoint
    have hfilt : ∀ A : Finset (Finset P),
        A.filter ({p₁, p₂} ⊆ ·) = A.filter fun β ↦ p₁ ∈ β ∧ p₂ ∈ β := fun A ↦
      Finset.filter_congr fun β _ ↦ by
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    have hcard₁ : (S.filter ({p₁, p₂} ⊆ ·)).card =
        ((S \ T₁).filter fun β ↦ p₁ ∈ β ∧ p₂ ∈ β).card +
          (T₁.filter fun β ↦ p₁ ∈ β ∧ p₂ ∈ β).card := by
      conv_lhs => rw [hsplitS]
      rw [hfilt, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisjS.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hcard₂ : (((S \ T₁) ∪ T₂).filter ({p₁, p₂} ⊆ ·)).card =
        ((S \ T₁).filter fun β ↦ p₁ ∈ β ∧ p₂ ∈ β).card +
          (T₂.filter fun β ↦ p₁ ∈ β ∧ p₂ ∈ β).card := by
      rw [hfilt, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [hcard₂, ← hpair hne, ← hcard₁]
    exact hpairS {p₁, p₂} (Finset.card_pair hne)

/-- Two disjoint subdesigns on a common point subset `P₀ : Finset P` with identical parameters
`(v₀, k, l₀)` (`1 < k < v₀ - 1`, `0 < l₀`) form a combinatorial `2`-trade. -/
theorem isBlockTrade_of_disjoint_subdesigns [DecidableEq P] {P₀ : Finset P}
    {T₁ T₂ : Finset (Finset P)} {v₀ k l₀ : ℕ} (hP₀ : P₀.card = v₀) (hk1 : 1 < k)
    (hkv : k < v₀ - 1) (hl₀ : 0 < l₀) (hdisj : Disjoint T₁ T₂)
    (hsub₁ : ∀ β ∈ T₁, β ⊆ P₀) (hsub₂ : ∀ β ∈ T₂, β ⊆ P₀)
    (hkT₁ : ∀ β ∈ T₁, β.card = k) (hkT₂ : ∀ β ∈ T₂, β.card = k)
    (hpair₁ : ∀ p₁ ∈ P₀, ∀ p₂ ∈ P₀, p₁ ≠ p₂ →
      (T₁.filter fun β ↦ p₁ ∈ β ∧ p₂ ∈ β).card = l₀)
    (hpair₂ : ∀ p₁ ∈ P₀, ∀ p₂ ∈ P₀, p₁ ≠ p₂ →
      (T₂.filter fun β ↦ p₁ ∈ β ∧ p₂ ∈ β).card = l₀) :
    IsBlockTrade T₁ T₂ k := by
  rw [isBlockTrade_iff_filter]
  have h1 : 1 < P₀.card := by omega
  obtain ⟨q₁, hq₁, q₂, hq₂, hqne⟩ := Finset.one_lt_card.mp h1
  have hne₁ : T₁.Nonempty := by
    have hpos : 0 < (T₁.filter fun β ↦ q₁ ∈ β ∧ q₂ ∈ β).card := by
      rw [hpair₁ q₁ hq₁ q₂ hq₂ hqne]; exact hl₀
    obtain ⟨β, hβ⟩ := Finset.card_pos.mp hpos
    exact ⟨β, (Finset.mem_filter.mp hβ).1⟩
  refine ⟨hdisj, hne₁, hk1, hkT₁, hkT₂, fun p₁ p₂ hne ↦ ?_⟩
  by_cases hp : p₁ ∈ P₀ ∧ p₂ ∈ P₀
  · rw [hpair₁ p₁ hp.1 p₂ hp.2 hne, hpair₂ p₁ hp.1 p₂ hp.2 hne]
  · have hz₁ : (T₁.filter fun β ↦ p₁ ∈ β ∧ p₂ ∈ β) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun β hβ ⟨h1, h2⟩ ↦
        hp ⟨hsub₁ β hβ h1, hsub₁ β hβ h2⟩
    have hz₂ : (T₂.filter fun β ↦ p₁ ∈ β ∧ p₂ ∈ β) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun β hβ ⟨h1, h2⟩ ↦
        hp ⟨hsub₂ β hβ h1, hsub₂ β hβ h2⟩
    rw [hz₁, hz₂]

/-- Switching a symmetric `2-(v, k, l)` design on any switching set `B₁` of cardinality
`4 ≤ B₁.card` defines a combinatorial `2`-trade `(B₁.image blocks, B₁.image (switchBlocks ...))`,
and replacing the first block set by the second in `univ.image blocks` yields the switched block
set. -/
theorem IsSymmetricTwoDesign.isBlockTrade_image_switchBlocks [Fintype P] [Fintype B]
    [DecidableEq P] {blocks : B → Finset P} {v k l : ℕ} (hD : IsSymmetricTwoDesign blocks v k l)
    {B₁ : Finset B} (hsw : IsSwitchingSet blocks B₁) (h4 : 4 ≤ B₁.card) :
    IsBlockTrade (B₁.image blocks) (B₁.image (switchBlocks blocks B₁)) k ∧
      Disjoint ((Finset.univ.image blocks) \ (B₁.image blocks))
        (B₁.image (switchBlocks blocks B₁)) ∧
      ((Finset.univ.image blocks \ B₁.image blocks) ∪ B₁.image (switchBlocks blocks B₁)) =
        Finset.univ.image (switchBlocks blocks B₁) := by
  classical
  let blocks' := switchBlocks blocks B₁
  have hD' : IsSymmetricTwoDesign blocks' v k l := hD.isSymmetricTwoDesign_switchBlocks hsw
  have hinj : Function.Injective blocks := hD.injective_blocks
  have hinj' : Function.Injective blocks' := hD'.injective_blocks
  obtain ⟨P₁, P₂, hswW⟩ := hsw
  have hB₁_ne : B₁.Nonempty := Finset.card_pos.mp (by omega)
  have hP₂_lt : P₂.card < l := by
    have hpos := hD.tradeDualBlocksWith_pos_lambda hswW h4
    omega
  have hne_all : ∀ b₁ ∈ B₁, ∀ b₂ : B, blocks' b₁ ≠ blocks b₂ := by
    intro b₁ hb₁ b₂ heq
    by_cases hb₂ : b₂ ∈ B₁
    · by_cases hbb : b₁ = b₂
      · subst hbb
        obtain ⟨p, hp₁, hp₂⟩ := hD.exists_active_of_two_le hswW (by omega)
        have hpact : p ∈ switchingActivePoints blocks B₁ :=
          (hswW.notMem_and_notMem_iff_mem_switchingActivePoints hB₁_ne).mp ⟨hp₁, hp₂⟩
        have hmem := Finset.ext_iff.mp heq p
        rw [mem_switchBlocks_iff] at hmem
        by_cases hpb : p ∈ blocks b₁ <;> simp [Xor, hb₁, hpact, hpb] at hmem
      · have hinter_eq : blocks' b₁ ∩ blocks b₂ = P₂ ∪ (blocks b₂ \ blocks b₁) := by
          ext p
          rw [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, mem_switchBlocks_iff, Xor,
            ← hswW.notMem_and_notMem_iff_mem_switchingActivePoints hB₁_ne]
          constructor
          · rintro ⟨(⟨hpb₁, hna⟩ | ⟨⟨_, hp₁, hp₂⟩, hnpb₁⟩), hpb₂⟩
            · by_cases hp₂ : p ∈ P₂
              · exact Or.inl hp₂
              · exfalso
                by_cases hp₁ : p ∈ P₁
                · exact hswW.1 p hp₁ b₂ hb₂ hpb₂
                · exact hna ⟨hb₁, hp₁, hp₂⟩
            · exact Or.inr ⟨hpb₂, hnpb₁⟩
          · rintro (hp₂ | ⟨hpb₂, hnpb₁⟩)
            · exact ⟨Or.inl ⟨hswW.2.1 p hp₂ b₁ hb₁, fun ⟨_, _, h⟩ ↦ h hp₂⟩,
                hswW.2.1 p hp₂ b₂ hb₂⟩
            · have hp₁ : p ∉ P₁ := fun hm ↦ hswW.1 p hm b₂ hb₂ hpb₂
              have hp₂ : p ∉ P₂ := fun hm ↦ hnpb₁ (hswW.2.1 p hm b₁ hb₁)
              exact ⟨Or.inr ⟨⟨hb₁, hp₁, hp₂⟩, hnpb₁⟩, hpb₂⟩
        have hdisjP₂ : Disjoint P₂ (blocks b₂ \ blocks b₁) :=
          Finset.disjoint_left.mpr fun p hp₂ hsd ↦
            (Finset.mem_sdiff.mp hsd).2 (hswW.2.1 p hp₂ b₁ hb₁)
        have hsdiff := Finset.card_sdiff_add_card_inter (blocks b₂) (blocks b₁)
        rw [Finset.inter_comm, hD.blockInter_card_eq hbb, hD.isTwoDesign.card_block b₂] at hsdiff
        have hcard_inter : (blocks' b₁ ∩ blocks b₂).card = P₂.card + (k - l) := by
          rw [hinter_eq, Finset.card_union_of_disjoint hdisjP₂]
          omega
        rw [heq, Finset.inter_self, hD.isTwoDesign.card_block b₂] at hcard_inter
        have hlk := hD.lambda_lt_k
        omega
    · have hsame : blocks' b₂ = blocks b₂ := switchBlocks_of_notMem hb₂
      exact hb₂ (hinj' (heq.trans hsame.symm) ▸ hb₁)
  have hdisj_T : Disjoint (B₁.image blocks) (B₁.image blocks') := by
    rw [Finset.disjoint_left]
    intro β hβ₁ hβ₂
    rcases Finset.mem_image.mp hβ₁ with ⟨b₂, _, rfl⟩
    rcases Finset.mem_image.mp hβ₂ with ⟨b₁, hb₁, heq⟩
    exact hne_all b₁ hb₁ b₂ heq
  have hdisj_rem :
      Disjoint ((Finset.univ.image blocks) \ (B₁.image blocks)) (B₁.image blocks') := by
    rw [Finset.disjoint_left]
    intro β hβ₁ hβ₂
    rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hβ₁).1 with ⟨b₂, _, rfl⟩
    rcases Finset.mem_image.mp hβ₂ with ⟨b₁, hb₁, heq⟩
    exact hne_all b₁ hb₁ b₂ heq
  have htrade : IsBlockTrade (B₁.image blocks) (B₁.image blocks') k := by
    rw [isBlockTrade_iff_filter]
    refine ⟨hdisj_T, hB₁_ne.image blocks, hD.isTwoDesign.one_lt_blockSize, ?_, ?_, ?_⟩
    · intro β hβ
      rcases Finset.mem_image.mp hβ with ⟨b, _, rfl⟩
      exact hD.isTwoDesign.card_block b
    · intro β hβ
      rcases Finset.mem_image.mp hβ with ⟨b, _, rfl⟩
      exact hD'.isTwoDesign.card_block b
    · intro p₁ p₂ hne
      have himg : ∀ (f : B → Finset P), Function.Injective f →
          ((B₁.image f).filter fun β ↦ p₁ ∈ β ∧ p₂ ∈ β).card =
            (B₁.filter fun b ↦ p₁ ∈ f b ∧ p₂ ∈ f b).card := fun f hf ↦ by
        rw [Finset.filter_image, Finset.card_image_of_injective _ hf]
      rw [himg blocks hinj, himg blocks' hinj']
      have hsplit : ∀ f : B → Finset P,
          (Finset.univ.filter fun b : B ↦ p₁ ∈ f b ∧ p₂ ∈ f b).card =
            (B₁.filter fun b ↦ p₁ ∈ f b ∧ p₂ ∈ f b).card +
              ((Finset.univ \ B₁).filter fun b ↦ p₁ ∈ f b ∧ p₂ ∈ f b).card := fun f ↦ by
        have hu : B₁ ∪ (Finset.univ \ B₁) = Finset.univ :=
          Finset.union_sdiff_of_subset (Finset.subset_univ B₁)
        have hd : Disjoint B₁ (Finset.univ \ B₁) := Finset.disjoint_sdiff
        conv_lhs => rw [← hu]
        rw [Finset.filter_union, Finset.card_union_of_disjoint
          (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      have hout : ((Finset.univ \ B₁).filter fun b : B ↦ p₁ ∈ blocks' b ∧ p₂ ∈ blocks' b) =
          ((Finset.univ \ B₁).filter fun b : B ↦ p₁ ∈ blocks b ∧ p₂ ∈ blocks b) :=
        Finset.filter_congr fun b hb ↦ by
          dsimp only [blocks']
          rw [switchBlocks_of_notMem (Finset.mem_sdiff.mp hb).2]
      have htot := (hD.isTwoDesign.card_pair_filter_eq hne).trans
        (hD'.isTwoDesign.card_pair_filter_eq hne).symm
      rw [hsplit blocks, hsplit blocks', hout] at htot
      exact Nat.add_right_cancel htot
  refine ⟨htrade, hdisj_rem, ?_⟩
  ext β
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨⟨b, rfl⟩, hnot⟩ | ⟨b, hb, rfl⟩)
    · have hb : b ∉ B₁ := fun hm ↦ hnot ⟨b, hm, rfl⟩
      exact ⟨b, switchBlocks_of_notMem hb⟩
    · exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩
    by_cases hb : b ∈ B₁
    · exact Or.inr ⟨b, hb, rfl⟩
    · rw [switchBlocks_of_notMem hb]
      exact Or.inl ⟨⟨b, rfl⟩, fun ⟨b', hb', heq⟩ ↦ hb (hinj heq ▸ hb')⟩

end CombinatorialTrades

end Papers.arxiv_2108_02529

end
