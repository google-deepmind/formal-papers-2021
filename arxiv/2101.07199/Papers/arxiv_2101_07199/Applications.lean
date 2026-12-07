module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Protasov, "Selectors of discrete
   coarse spaces", arXiv:2101.07199, https://arxiv.org/abs/2101.07199. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Topology.Coarse.GroupAction
public import Papers.arxiv_2101_07199.Counterexample
public import Papers.arxiv_2101_07199.GeneralCoarseSpaces
public import Papers.arxiv_2101_07199.Theorem1

import Mathlib.Data.Set.Card
import Mathlib.Order.Zorn

/-!
# Corollary 3, Remark 6, and Finitary Coarse Spaces of Groups

This module formalizes the remaining results of Igor Protasov, *Selectors of discrete coarse
spaces* (`arXiv:2101.07199`):

- **Corollary 3** (`corollary3_hasSelector_of_hasLinearlyOrderedBase`, `main.tex:358-375`): if a
  bornology `ℬ` on `X` has a base linearly ordered by inclusion, then `ℬ` has a right well-ordered
  (hence boundedly extremal) interval base (`hasBoundedExtrIntervalBase_of_hasLinearlyOrderedBase`),
  so the discrete coarse space `X_ℬ` admits a selector.
- **Remark 4 complement** (`remark4_hasSelector_boundedFamily`): the space `ω* + ω₁` from Remark 4
  admits a selector on `X_ℬ` despite lacking a linearly ordered bornology base, showing that the
  converse of Corollary 3 does not hold.
- **Remark 6** (`metric_discreteCoarseSpace_hasSelector`, `remark6_converse_of_theorem5_false`,
  `main.tex:422-444`): for every pseudometric space `(X, d)`, the discrete coarse space `X_ℬ`
  admits a selector (by Corollary 3); combined with `remark6_intProd_not_hasSelector_pairFamily`,
  the converse of Theorem 5 fails on `(ℤ × ℤ, d_∞)`.
- **Section 3, Comment 2** (`finitaryGroupCoarseSpace`,
  `toBornology_finitaryGroupCoarseSpace_eq_cofinite`, `countable_of_hasIntervalBase_cofinite`,
  `comment2_countable_of_hasSelector_pairFamily_finitaryGroup`, `main.tex:481-491`): the finitary
  coarse space `(G, ℰ_G)` of a group `G` coincides with `CoarseSpace.ofMulAction G G`, is connected,
  has bounded bornology `Bornology.cofinite` (`[G]^{<ω}`), and if `(G, ℰ_G)` admits a 2-selector
  then `G` is countable.

## Main declarations

- `Papers.arxiv_2101_07199.hasBoundedExtrIntervalBase_of_hasLinearlyOrderedBase`
- `Papers.arxiv_2101_07199.corollary3_hasSelector_of_hasLinearlyOrderedBase`
- `Papers.arxiv_2101_07199.remark4_hasSelector_boundedFamily`
- `Papers.arxiv_2101_07199.metric_discreteCoarseSpace_hasLinearlyOrderedBase`
- `Papers.arxiv_2101_07199.metric_discreteCoarseSpace_hasSelector`
- `Papers.arxiv_2101_07199.remark6_converse_of_theorem5_false`
- `Papers.arxiv_2101_07199.finitaryGroupCoarseSpace`
- `Papers.arxiv_2101_07199.isBase_finitaryGroupCoarseSpace`
- `Papers.arxiv_2101_07199.isConnected_finitaryGroupCoarseSpace`
- `Papers.arxiv_2101_07199.toBornology_finitaryGroupCoarseSpace_eq_cofinite`
- `Papers.arxiv_2101_07199.countable_of_hasIntervalBase_cofinite`
- `Papers.arxiv_2101_07199.comment2_countable_of_hasSelector_pairFamily_finitaryGroup`

## Source correspondence

- `main.tex` (arXiv:2101.07199v3):
  - Section 2, Corollary 3, lines 358–375.
  - Section 2, Remark 4, lines 378–388.
  - Section 2, Remark 6, lines 422–444.
  - Section 3, Comment 2, lines 481–491.
-/

public section

open CoarseSpace Set

namespace Papers.arxiv_2101_07199

/-! ### 1. Corollary 3: Linearly ordered bornology bases (`main.tex:358-375`) -/

section Corollary3

private structure WellOrderedSubchain {X : Type*} (ℬ : Set (Set X)) where
  carrier : Set (Set X)
  subset_base : carrier ⊆ ℬ
  wellOrdered : IsRightWellOrdered (· ⊆ ·) carrier

private def wellOrderedSubchainLE {X : Type*} {ℬ : Set (Set X)}
    (W₁ W₂ : WellOrderedSubchain ℬ) : Prop :=
  W₁.carrier ⊆ W₂.carrier ∧
    ∀ A ∈ W₁.carrier, ∀ B ∈ W₂.carrier \ W₁.carrier, A ⊂ B

private lemma wellOrderedSubchainLE_refl {X : Type*} {ℬ : Set (Set X)}
    (W : WellOrderedSubchain ℬ) : wellOrderedSubchainLE W W :=
  ⟨Subset.rfl, fun _ _ _ hB ↦ (hB.2 hB.1).elim⟩

private lemma wellOrderedSubchainLE_trans {X : Type*} {ℬ : Set (Set X)}
    {W₁ W₂ W₃ : WellOrderedSubchain ℬ}
    (h₁₂ : wellOrderedSubchainLE W₁ W₂) (h₂₃ : wellOrderedSubchainLE W₂ W₃) :
    wellOrderedSubchainLE W₁ W₃ := by
  refine ⟨h₁₂.1.trans h₂₃.1, fun A hA B hB ↦ ?_⟩
  by_cases hBW₂ : B ∈ W₂.carrier
  · exact h₁₂.2 A hA B ⟨hBW₂, hB.2⟩
  · exact h₂₃.2 A (h₁₂.1 hA) B ⟨hB.1, hBW₂⟩

private lemma exists_wellOrdered_base_of_chain {X : Type*} [Bornology X]
    {ℬ : Set (Set X)} (hℬ_base : Bornology.IsBase ℬ) (hℬ_chain : IsChain (· ⊆ ·) ℬ) :
    ∃ 𝒲 : Set (Set X), 𝒲 ⊆ ℬ ∧ Bornology.IsBase 𝒲 ∧ IsRightWellOrdered (· ⊆ ·) 𝒲 := by
  classical
  have hchain_ub : ∀ c : Set (WellOrderedSubchain ℬ),
      IsChain wellOrderedSubchainLE c → ∃ ub, ∀ W ∈ c, wellOrderedSubchainLE W ub := by
    intro c hc
    let U : Set (Set X) := ⋃ W ∈ c, W.carrier
    have hU_sub : U ⊆ ℬ := by
      rintro A hA
      simp only [U, mem_iUnion] at hA
      obtain ⟨W, _, hAW⟩ := hA
      exact W.subset_base hAW
    have hU_wo : IsRightWellOrdered (· ⊆ ·) U := by
      rw [isRightWellOrdered_iff]
      refine ⟨fun _ _ ↦ Subset.rfl, fun _ _ _ _ h₁ h₂ ↦ Subset.antisymm h₁ h₂,
        fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂, fun Y hYU ⟨A₀, hA₀Y⟩ ↦ ?_⟩
      have hA₀U : A₀ ∈ U := hYU hA₀Y
      simp only [U, mem_iUnion] at hA₀U
      obtain ⟨W₀, hW₀c, hA₀W₀⟩ := hA₀U
      obtain ⟨M, ⟨hMY, hMW₀⟩, hMmin⟩ :=
        (isRightWellOrdered_iff.mp W₀.wellOrdered).2.2.2 (Y ∩ W₀.carrier) inter_subset_right
          ⟨A₀, hA₀Y, hA₀W₀⟩
      refine ⟨M, hMY, fun B hBY ↦ ?_⟩
      have htot : ∀ W₁ ∈ c, ∀ W₂ ∈ c, wellOrderedSubchainLE W₁ W₂ ∨ wellOrderedSubchainLE W₂ W₁ :=
        fun W₁ h₁ W₂ h₂ ↦ if heq : W₁ = W₂ then Or.inl (heq ▸ wellOrderedSubchainLE_refl W₁)
          else hc h₁ h₂ heq
      by_cases hBW₀ : B ∈ W₀.carrier
      · exact hMmin B ⟨hBY, hBW₀⟩
      · have hBU : B ∈ U := hYU hBY
        simp only [U, mem_iUnion] at hBU
        obtain ⟨W₁, hW₁c, hBW₁⟩ := hBU
        rcases htot W₀ hW₀c W₁ hW₁c with hle | hle
        · exact (hle.2 M hMW₀ B ⟨hBW₁, hBW₀⟩).subset
        · exact (hBW₀ (hle.1 hBW₁)).elim
    refine ⟨⟨U, hU_sub, hU_wo⟩, fun W hWc ↦ ⟨?_, fun A hAW B hB ↦ ?_⟩⟩
    · exact subset_biUnion_of_mem hWc
    · have hBU : B ∈ U := hB.1
      simp only [U, mem_iUnion] at hBU
      obtain ⟨W₁, hW₁c, hBW₁⟩ := hBU
      have htot : wellOrderedSubchainLE W W₁ ∨ wellOrderedSubchainLE W₁ W :=
        if heq : W = W₁ then Or.inl (heq ▸ wellOrderedSubchainLE_refl W)
        else hc hWc hW₁c heq
      rcases htot with hle | hle
      · exact hle.2 A hAW B ⟨hBW₁, hB.2⟩
      · exact (hB.2 (hle.1 hBW₁)).elim
  obtain ⟨Wmax, hmax⟩ := exists_maximal_of_chains_bounded hchain_ub
    (fun h₁₂ h₂₃ ↦ wellOrderedSubchainLE_trans h₁₂ h₂₃)
  refine ⟨Wmax.carrier, Wmax.subset_base, ?_, Wmax.wellOrdered⟩
  rw [Bornology.isBase_iff]
  refine ⟨fun A hA ↦ hℬ_base.isBounded (Wmax.subset_base hA), fun s hs ↦ ?_⟩
  obtain ⟨B₀, hB₀ℬ, hsB₀⟩ := hℬ_base.exists_subset hs
  by_cases hex : ∃ A ∈ Wmax.carrier, B₀ ⊆ A
  · obtain ⟨A, hAW, hB₀A⟩ := hex
    exact ⟨A, hAW, hsB₀.trans hB₀A⟩
  · push Not at hex
    have hlt : ∀ A ∈ Wmax.carrier, A ⊂ B₀ := by
      intro A hAW
      have hne : A ≠ B₀ := fun h ↦ hex A hAW (h ▸ Subset.rfl)
      rcases hℬ_chain (Wmax.subset_base hAW) hB₀ℬ hne with hsub | hsub
      · exact ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
      · exact (hex A hAW hsub).elim
    have hB₀_not_mem : B₀ ∉ Wmax.carrier := fun h ↦ hex B₀ h Subset.rfl
    let W' : WellOrderedSubchain ℬ :=
      { carrier := insert B₀ Wmax.carrier
        subset_base := insert_subset hB₀ℬ Wmax.subset_base
        wellOrdered := by
          rw [isRightWellOrdered_iff]
          refine ⟨fun _ _ ↦ Subset.rfl, fun _ _ _ _ h₁ h₂ ↦ Subset.antisymm h₁ h₂,
            fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂, fun Y hYsub hYne ↦ ?_⟩
          by_cases hYW : (Y ∩ Wmax.carrier).Nonempty
          · obtain ⟨M, ⟨hMY, hMW⟩, hMmin⟩ :=
              (isRightWellOrdered_iff.mp Wmax.wellOrdered).2.2.2 (Y ∩ Wmax.carrier)
                inter_subset_right hYW
            refine ⟨M, hMY, fun B hBY ↦ ?_⟩
            rcases mem_insert_iff.mp (hYsub hBY) with rfl | hBW
            · exact (hlt M hMW).subset
            · exact hMmin B ⟨hBY, hBW⟩
          · obtain ⟨A, hAY⟩ := hYne
            have hAB₀ : A = B₀ :=
              (mem_insert_iff.mp (hYsub hAY)).resolve_right (fun hAW ↦ hYW ⟨A, hAY, hAW⟩)
            refine ⟨B₀, hAB₀ ▸ hAY, fun B hBY ↦ ?_⟩
            have hBB₀ : B = B₀ :=
              (mem_insert_iff.mp (hYsub hBY)).resolve_right (fun hBW ↦ hYW ⟨B, hBY, hBW⟩)
            exact hBB₀ ▸ Subset.rfl }
    have hle' : wellOrderedSubchainLE Wmax W' := by
      refine ⟨subset_insert B₀ Wmax.carrier, fun A hAW B hB ↦ ?_⟩
      have hBB₀ : B = B₀ := (mem_insert_iff.mp hB.1).resolve_right hB.2
      exact hBB₀ ▸ hlt A hAW
    have hge' := hmax W' hle'
    exact (hB₀_not_mem (hge'.1 (mem_insert B₀ Wmax.carrier))).elim

private lemma exists_rightWellOrdered_bounded_linearOrder (X : Type*) :
    ∃ inst : LinearOrder X,
      @IsBoundedLinearOrder X inst.toLE ∧
      @IsRightWellOrdered X (fun x y ↦ @LE.le X inst.toLE x y) univ := by
  classical
  rcases isEmpty_or_nonempty X with hE | hNe
  · let inst : LinearOrder X :=
      LinearOrder.lift' (fun x : X ↦ ((hE.false x).elim : ℕ)) (fun x _ _ ↦ (hE.false x).elim)
    let _ : LinearOrder X := inst
    refine ⟨inst, by
        rw [isBoundedLinearOrder_iff, isLeftBoundedOrder_iff, isRightBoundedOrder_iff]
        exact ⟨Or.inl hE, Or.inl hE⟩, ?_⟩
    rw [isRightWellOrdered_iff]
    exact ⟨fun x ↦ (hE.false x).elim, fun x ↦ (hE.false x).elim,
      fun x ↦ (hE.false x).elim, fun _ _ ⟨x, _⟩ ↦ (hE.false x).elim⟩
  · obtain ⟨m⟩ := hNe
    let r : X → X → Prop := fun x y ↦
      (x ≠ m ∧ y = m) ∨ (x ≠ m ∧ y ≠ m ∧ WellOrderingRel x y)
    have hr_irrefl : ∀ x, ¬ r x x := by
      intro x h
      rcases h with ⟨hxm, rfl⟩ | ⟨_, _, hwo⟩
      · exact hxm rfl
      · exact irrefl x hwo
    have hr_trans : ∀ x y z, r x y → r y z → r x z := by
      intro x y z hxy hyz
      rcases hxy with ⟨hxm, rfl⟩ | ⟨hxm, hym, hwo1⟩
      · rcases hyz with ⟨hmm, _⟩ | ⟨hmm, _, _⟩ <;> exact (hmm rfl).elim
      · rcases hyz with ⟨_, rfl⟩ | ⟨_, hzm, hwo2⟩
        · exact Or.inl ⟨hxm, rfl⟩
        · exact Or.inr ⟨hxm, hzm, _root_.trans hwo1 hwo2⟩
    have hr_trich : ∀ x y, ¬ r x y → ¬ r y x → x = y := by
      intro x y hxy hyx
      by_contra hne
      by_cases hxm : x = m
      · exact hyx (Or.inl ⟨fun hym ↦ hne (hxm.trans hym.symm), hxm⟩)
      · by_cases hym : y = m
        · exact hxy (Or.inl ⟨hxm, hym⟩)
        · rcases trichotomous_of WellOrderingRel x y with h | h | h
          · exact hxy (Or.inr ⟨hxm, hym, h⟩)
          · exact hne h
          · exact hyx (Or.inr ⟨hym, hxm, h⟩)
    have : IsStrictTotalOrder X r :=
      { irrefl := hr_irrefl, trans := hr_trans, trichotomous := hr_trich }
    let inst : LinearOrder X := linearOrderOfSTO r
    let _ : LinearOrder X := inst
    have hle_iff : ∀ x y : X, x ≤ y ↔ r x y ∨ x = y := fun _ _ ↦ le_iff_lt_or_eq
    have hwo : IsRightWellOrdered (· ≤ ·) (univ : Set X) := by
      rw [isRightWellOrdered_iff]
      refine ⟨fun x _ ↦ le_refl x, fun x _ y _ h₁ h₂ ↦ le_antisymm h₁ h₂,
        fun x _ y _ z _ h₁ h₂ ↦ le_trans h₁ h₂, fun Y _ hYne ↦ ?_⟩
      by_cases hY' : (Y \ {m}).Nonempty
      · let wf := WellOrderingRel.isWellOrder.wf (α := X)
        let a := wf.min (Y \ {m}) hY'
        have ha_mem : a ∈ Y \ {m} := wf.min_mem (Y \ {m}) hY'
        refine ⟨a, ha_mem.1, fun y hyY ↦ ?_⟩
        rw [hle_iff]
        by_cases hym : y = m
        · exact Or.inl (Or.inl ⟨ha_mem.2, hym⟩)
        · by_cases hay : a = y
          · exact Or.inr hay
          · refine Or.inl (Or.inr ⟨ha_mem.2, hym, ?_⟩)
            rcases trichotomous_of WellOrderingRel a y with h | h | h
            · exact h
            · exact (hay h).elim
            · exact (wf.not_lt_min (Y \ {m}) ⟨hyY, hym⟩ h).elim
      · obtain ⟨y₀, hy₀⟩ := hYne
        have hy₀m : y₀ = m := by
          by_contra hne
          exact hY' ⟨y₀, hy₀, hne⟩
        refine ⟨m, hy₀m ▸ hy₀, fun y hyY ↦ ?_⟩
        have hym : y = m := by
          by_contra hne
          exact hY' ⟨y, hyY, hne⟩
        rw [hle_iff]
        exact Or.inr hym.symm
    obtain ⟨minX, _, hminX⟩ := (isRightWellOrdered_iff.mp hwo).2.2.2 univ Subset.rfl ⟨m, trivial⟩
    refine ⟨inst, ?_, hwo⟩
    rw [isBoundedLinearOrder_iff, isLeftBoundedOrder_iff, isRightBoundedOrder_iff]
    refine ⟨Or.inr ⟨minX, fun x ↦ hminX x trivial⟩, Or.inr ⟨m, fun x ↦ ?_⟩⟩
    rw [hle_iff]
    by_cases hxm : x = m
    · exact Or.inr hxm
    · exact Or.inl (Or.inl ⟨hxm, rfl⟩)

/-- **Corollary 3 (structural form, `main.tex:358-375`)**: if a bornology `ℬ` on `X` has a base
linearly ordered by inclusion, then `ℬ` has a boundedly extremal (in fact right well-ordered)
interval base. -/
theorem hasBoundedExtrIntervalBase_of_hasLinearlyOrderedBase {X : Type*} [b : Bornology X]
    (h : HasLinearlyOrderedBase X) :
    HasBoundedExtrIntervalBase X := by
  classical
  by_cases hbdd : Bornology.IsBounded (univ : Set X)
  · obtain ⟨inst, hbdOrd, hwo⟩ := exists_rightWellOrdered_bounded_linearOrder X
    rw [hasBoundedExtrIntervalBase_iff]
    refine ⟨inst, ?_, Or.inl fun Y _ hYne ↦
      (isRightWellOrdered_iff.mp hwo).2.2.2 Y (subset_univ Y) hYne⟩
    rw [Bornology.ext_iff_isBounded]
    intro s
    have huniv : @Bornology.IsBounded X (intervalBornology X) univ :=
      isBounded_univ_intervalBornology_iff.mpr hbdOrd
    exact ⟨fun _ ↦ huniv.subset (subset_univ s), fun _ ↦ hbdd.subset (subset_univ s)⟩
  · obtain ⟨ℬ, hℬ_base, hℬ_chain⟩ := (hasLinearlyOrderedBase_def X).mp h
    obtain ⟨𝒲, _, h𝒲_base, h𝒲_wo⟩ := exists_wellOrdered_base_of_chain hℬ_base hℬ_chain
    have h𝒲_spec : ∀ x : X, ∃ A ∈ 𝒲, x ∈ A ∧ ∀ B ∈ 𝒲, x ∈ B → A ⊆ B := by
      intro x
      obtain ⟨B₀, hB₀𝒲, hxB₀⟩ := h𝒲_base.exists_subset (Bornology.isBounded_singleton (x := x))
      obtain ⟨A, ⟨hA𝒲, hxA⟩, hAmin⟩ :=
        (isRightWellOrdered_iff.mp h𝒲_wo).2.2.2 {B ∈ 𝒲 | x ∈ B} (fun _ hB ↦ hB.1)
          ⟨B₀, hB₀𝒲, hxB₀ rfl⟩
      exact ⟨A, hA𝒲, hxA, fun B hB𝒲 hxB ↦ hAmin B ⟨hB𝒲, hxB⟩⟩
    choose rank hrank_mem hrank_in hrank_min using h𝒲_spec
    let r : X → X → Prop := fun x y ↦
      rank x ⊂ rank y ∨ (rank x = rank y ∧ WellOrderingRel x y)
    have hr_irrefl : ∀ x, ¬ r x x := by
      intro x h
      rcases h with hss | ⟨_, hwo⟩
      · exact hss.ne rfl
      · exact irrefl x hwo
    have hr_trans : ∀ x y z, r x y → r y z → r x z := by
      intro x y z hxy hyz
      rcases hxy with h1 | ⟨he1, hw1⟩
      · rcases hyz with h2 | ⟨he2, _⟩
        · exact Or.inl (h1.trans h2)
        · exact Or.inl (he2 ▸ h1)
      · rcases hyz with h2 | ⟨he2, hw2⟩
        · exact Or.inl (he1 ▸ h2)
        · exact Or.inr ⟨he1.trans he2, _root_.trans hw1 hw2⟩
    have hr_trich : ∀ x y, ¬ r x y → ¬ r y x → x = y := by
      intro x y hxy hyx
      by_contra hne
      by_cases heq : rank x = rank y
      · rcases trichotomous_of WellOrderingRel x y with h | h | h
        · exact hxy (Or.inr ⟨heq, h⟩)
        · exact hne h
        · exact hyx (Or.inr ⟨heq.symm, h⟩)
      · rcases h𝒲_wo.total (hrank_mem x) (hrank_mem y) with hsub | hsub
        · exact hxy (Or.inl (ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩))
        · exact hyx (Or.inl (ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm heq⟩))
    have : IsStrictTotalOrder X r :=
      { irrefl := hr_irrefl, trans := hr_trans, trichotomous := hr_trich }
    let inst : LinearOrder X := linearOrderOfSTO r
    let _ : LinearOrder X := inst
    have hle_iff : ∀ x y : X, x ≤ y ↔ r x y ∨ x = y := fun _ _ ↦ le_iff_lt_or_eq
    have hrank_mono : ∀ {x y : X}, x ≤ y → rank x ⊆ rank y := by
      intro x y hxy
      rcases (hle_iff x y).mp hxy with (hss | ⟨heq, _⟩) | rfl
      · exact hss.subset
      · exact heq.subset
      · exact Subset.rfl
    have hwo : IsRightWellOrdered (· ≤ ·) (univ : Set X) := by
      rw [isRightWellOrdered_iff]
      refine ⟨fun x _ ↦ le_refl x, fun x _ y _ h₁ h₂ ↦ le_antisymm h₁ h₂,
        fun x _ y _ z _ h₁ h₂ ↦ le_trans h₁ h₂, fun Y _ hYne ↦ ?_⟩
      obtain ⟨A₀, ⟨y₀, hy₀Y, hA₀eq⟩, hA₀min⟩ :=
        (isRightWellOrdered_iff.mp h𝒲_wo).2.2.2 (rank '' Y)
          (by rintro _ ⟨y, _, rfl⟩; exact hrank_mem y) (hYne.image rank)
      let S : Set X := {x ∈ Y | rank x = A₀}
      have hSne : S.Nonempty := ⟨y₀, hy₀Y, hA₀eq⟩
      let wf := WellOrderingRel.isWellOrder.wf (α := X)
      let m := wf.min S hSne
      have hmS : m ∈ S := wf.min_mem S hSne
      refine ⟨m, hmS.1, fun y hyY ↦ ?_⟩
      rw [hle_iff]
      by_cases hmy : m = y
      · exact Or.inr hmy
      · have hsub : A₀ ⊆ rank y := hA₀min (rank y) ⟨y, hyY, rfl⟩
        by_cases heq : rank m = rank y
        · refine Or.inl (Or.inr ⟨heq, ?_⟩)
          rcases trichotomous_of WellOrderingRel m y with h | h | h
          · exact h
          · exact (hmy h).elim
          · exact (wf.not_lt_min S ⟨hyY, heq.symm.trans hmS.2⟩ h).elim
        · exact Or.inl (Or.inl (ssubset_iff_subset_ne.mpr ⟨hmS.2.symm ▸ hsub, heq⟩))
    rw [hasBoundedExtrIntervalBase_iff]
    refine ⟨inst, ?_, Or.inl fun Y _ hYne ↦
      (isRightWellOrdered_iff.mp hwo).2.2.2 Y (subset_univ Y) hYne⟩
    rw [Bornology.ext_iff_isBounded]
    intro s
    rw [@isBounded_intervalBornology_iff X inst]
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
    · rcases s.eq_empty_or_nonempty with rfl | hsne
      · exact Or.inl rfl
      · obtain ⟨A, hA𝒲, hsA⟩ := h𝒲_base.exists_subset hs
        have hA_ne_univ : A ≠ univ := fun h ↦ hbdd (h ▸ h𝒲_base.isBounded hA𝒲)
        obtain ⟨b₀, hb₀A⟩ : ∃ b₀ : X, b₀ ∉ A := by
          by_contra hall
          push Not at hall
          exact hA_ne_univ (eq_univ_iff_forall.mpr hall)
        have hA_lt_b₀ : A ⊂ rank b₀ := by
          have hne : A ≠ rank b₀ := fun h ↦ hb₀A (h ▸ hrank_in b₀)
          rcases h𝒲_wo.total hA𝒲 (hrank_mem b₀) with hsub | hsub
          · exact ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
          · exact (hb₀A (hsub (hrank_in b₀))).elim
        obtain ⟨a₀, _, ha₀min⟩ :=
          (isRightWellOrdered_iff.mp hwo).2.2.2 univ Subset.rfl ⟨b₀, trivial⟩
        refine Or.inr ⟨a₀, b₀, ha₀min b₀ trivial, fun x hxs ↦ ⟨ha₀min x trivial, ?_⟩⟩
        rw [hle_iff]
        have hrxA : rank x ⊆ A := hrank_min x A hA𝒲 (hsA hxs)
        exact Or.inl (Or.inl (ssubset_of_subset_of_ssubset hrxA hA_lt_b₀))
    · rcases hs with rfl | ⟨a, b₀, _, hsub⟩
      · exact Bornology.isBounded_empty
      · refine (h𝒲_base.isBounded (hrank_mem b₀)).subset (fun x hxs ↦ ?_)
        exact hrank_mono (hsub hxs).2 (hrank_in x)

/-- **Corollary 3 (`main.tex:358-375`)**: if a bornology `ℬ` on a set `X` has a base linearly
ordered by inclusion, then the discrete coarse space `X_ℬ` admits a selector. -/
theorem corollary3_hasSelector_of_hasLinearlyOrderedBase {X : Type*} [Bornology X]
    (h : HasLinearlyOrderedBase X) :
    @CoarseSpace.HasSelector X (CoarseSpace.ofBornology X)
      (@CoarseSpace.boundedFamily X (CoarseSpace.ofBornology X)) :=
  hasSelector_boundedFamily_of_hasBoundedExtrIntervalBase
    (hasBoundedExtrIntervalBase_of_hasLinearlyOrderedBase h)

/-- Complement to Remark 4 (`main.tex:378-388`): the discrete coarse space associated to the
interval bornology of `ω* + ω₁` admits a selector, even though it has no linearly ordered base. -/
theorem remark4_hasSelector_boundedFamily :
    @CoarseSpace.HasSelector Remark4Space
      (@CoarseSpace.ofBornology Remark4Space (intervalBornology Remark4Space))
      (@CoarseSpace.boundedFamily Remark4Space
        (@CoarseSpace.ofBornology Remark4Space (intervalBornology Remark4Space))) :=
  @hasSelector_boundedFamily_of_hasBoundedExtrIntervalBase Remark4Space
    (intervalBornology Remark4Space) hasBoundedExtrIntervalBase_remark4Space

end Corollary3

/-! ### 2. Remark 6: Metric coarse spaces and failure of the converse of Theorem 5 -/

section Remark6

/-- In any pseudometric space `(X, d)`, the metric bornology has a base linearly ordered by
inclusion (`main.tex:422-425`). -/
theorem metric_discreteCoarseSpace_hasLinearlyOrderedBase (X : Type*) [PseudoMetricSpace X] :
    HasLinearlyOrderedBase X := by
  rw [hasLinearlyOrderedBase_def]
  rcases isEmpty_or_nonempty X with hE | hNe
  · refine ⟨{∅}, ?_, Set.subsingleton_singleton.isChain⟩
    rw [Bornology.isBase_iff]
    exact ⟨fun _ h ↦ h ▸ Bornology.isBounded_empty,
      fun s _ ↦ ⟨∅, rfl, by rw [eq_empty_of_isEmpty s]⟩⟩
  · obtain ⟨x₀⟩ := hNe
    refine ⟨Set.range (fun n : ℕ ↦ Metric.closedBall x₀ (n : ℝ)),
      Bornology.isBase_range_closedBall_nat x₀, ?_⟩
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
    rcases le_total m n with hmn | hnm
    · exact Or.inl (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn))
    · exact Or.inr (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hnm))

/-- **Remark 6 (`main.tex:424-425`)**: for every pseudometric space `(X, d)` with bounded bornology
`ℬ`, the discrete coarse space `X_ℬ` admits a selector (and hence a 2-selector) by Corollary 3. -/
theorem metric_discreteCoarseSpace_hasSelector (X : Type*) [PseudoMetricSpace X] :
    @CoarseSpace.HasSelector X (CoarseSpace.ofBornology X)
      (@CoarseSpace.boundedFamily X (CoarseSpace.ofBornology X)) :=
  corollary3_hasSelector_of_hasLinearlyOrderedBase
    (metric_discreteCoarseSpace_hasLinearlyOrderedBase X)

/-- **Remark 6 (`main.tex:426-444`)**: the converse of Theorem 5 does not hold — there exists a
connected coarse space `(X, ℰ)` (namely `(ℤ × ℤ, ℰ_d)` with the `L^∞` metric) whose discrete
coarse space `X_ℬ` admits a 2-selector (indeed a selector), while `(X, ℰ)` does not admit a
2-selector. -/
theorem remark6_converse_of_theorem5_false :
    ∃ (X : Type) (c : CoarseSpace X),
      @CoarseSpace.IsConnected X c ∧
      @CoarseSpace.HasSelector X (@CoarseSpace.ofBornology X (@CoarseSpace.toBornology X c))
        (CoarseSpace.pairFamily X) ∧
      ¬ @CoarseSpace.HasSelector X c (CoarseSpace.pairFamily X) := by
  refine ⟨ℤ × ℤ, CoarseSpace.ofPseudoMetricSpace (ℤ × ℤ),
    CoarseSpace.isConnected_ofPseudoMetricSpace (ℤ × ℤ), ?_,
    remark6_intProd_not_hasSelector_pairFamily⟩
  rw [CoarseSpace.toBornology_ofPseudoMetricSpace_eq (ℤ × ℤ)]
  exact @hasSelector_pairFamily_of_hasSelector_boundedFamily (ℤ × ℤ)
    (CoarseSpace.ofBornology (ℤ × ℤ)) (metric_discreteCoarseSpace_hasSelector (ℤ × ℤ))

end Remark6

/-! ### 3. Section 3, Comment 2: Finitary coarse spaces of groups (`main.tex:481-491`) -/

section FinitaryGroupCoarseSpace

/-- The **finitary coarse space** `(G, ℰ_G)` of a group `G` (`main.tex:481-482`), realized on the
canonical carrier `CoarseSpace.ofMulAction G G` (left translation action of `G` on itself). -/
@[instance_reducible]
def finitaryGroupCoarseSpace (G : Type*) [Group G] : CoarseSpace G :=
  CoarseSpace.ofMulAction G G

/-- Unfolding equation for `finitaryGroupCoarseSpace`. -/
theorem finitaryGroupCoarseSpace_def (G : Type*) [Group G] :
    finitaryGroupCoarseSpace G = CoarseSpace.ofMulAction G G := by
  rfl

/-- The family `{{(x, y) : y ∈ F * x} : F ∈ [G]^{<ω}, 1 ∈ F}` is a coarse base for the finitary
coarse space `(G, ℰ_G)` (`main.tex:482`). -/
theorem isBase_finitaryGroupCoarseSpace (G : Type*) [Group G] :
    @CoarseSpace.IsBase G (finitaryGroupCoarseSpace G)
      {E : SetRel G G | ∃ F : Finset G, (1 : G) ∈ F ∧
        E = {p : G × G | ∃ g ∈ F, p.2 = g * p.1}} := by
  classical
  let _ : CoarseSpace G := finitaryGroupCoarseSpace G
  rw [CoarseSpace.isBase_iff]
  refine ⟨?_, fun E hE ↦ ?_⟩
  · rintro _ ⟨F, _, rfl⟩
    rw [finitaryGroupCoarseSpace_def, CoarseSpace.isControlled_ofMulAction_iff]
    refine ⟨F, fun p hp ↦ ?_⟩
    obtain ⟨g, hgF, hEq⟩ := hp
    exact ⟨g, hgF, hEq.symm⟩
  · rw [finitaryGroupCoarseSpace_def, CoarseSpace.isControlled_ofMulAction_iff] at hE
    obtain ⟨F, hF⟩ := hE
    refine ⟨{p : G × G | ∃ g ∈ insert (1 : G) F, p.2 = g * p.1},
      ⟨insert (1 : G) F, Finset.mem_insert_self 1 F, rfl⟩, fun p hp ↦ ?_⟩
    obtain ⟨g, hgF, hgEq⟩ := hF p hp
    exact ⟨g, Finset.mem_insert_of_mem hgF, hgEq.symm⟩

/-- The finitary coarse space `(G, ℰ_G)` of any group `G` is connected. -/
theorem isConnected_finitaryGroupCoarseSpace (G : Type*) [Group G] :
    @CoarseSpace.IsConnected G (finitaryGroupCoarseSpace G) := by
  rw [finitaryGroupCoarseSpace_def, CoarseSpace.isConnected_ofMulAction_iff]
  exact ⟨fun x y ↦ ⟨y * x⁻¹, by simp⟩⟩

/-- The bornology of bounded subsets of `(G, ℰ_G)` is the finite bornology `[G]^{<ω}`
(`Bornology.cofinite`, `main.tex:486`). -/
theorem toBornology_finitaryGroupCoarseSpace_eq_cofinite (G : Type*) [Group G] :
    @CoarseSpace.toBornology G (finitaryGroupCoarseSpace G) = Bornology.cofinite := by
  classical
  let _ : CoarseSpace G := finitaryGroupCoarseSpace G
  have : CoarseSpace.IsConnected G := isConnected_finitaryGroupCoarseSpace G
  rw [Bornology.ext_iff_isBounded]
  intro s
  rw [CoarseSpace.isBounded_toBornology_iff, Bornology.isBounded_cofinite_iff]
  refine ⟨fun hs ↦ ?_, fun hs ↦ CoarseSpace.IsBounded.of_finite hs⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact finite_empty
  · have hsmall : @CoarseSpace.IsControlled G (finitaryGroupCoarseSpace G) (s ×ˢ s) :=
      CoarseSpace.isBounded_iff_isSmall.mp hs
    rw [finitaryGroupCoarseSpace_def, CoarseSpace.isControlled_ofMulAction_iff] at hsmall
    obtain ⟨F, hF⟩ := hsmall
    have hsub : s ⊆ (fun g : G ↦ g * x₀) '' (F : Set G) := by
      intro y hy
      obtain ⟨g, hgF, hEq⟩ := hF (x₀, y) ⟨hx₀, hy⟩
      exact ⟨g, hgF, hEq⟩
    exact (F.finite_toSet.image _).subset hsub

/-- If the finite bornology `[X]^{<ω}` (`Bornology.cofinite`) has an interval base, then `X` is
countable (`main.tex:486-491`). -/
theorem countable_of_hasIntervalBase_cofinite {X : Type*}
    (h : @HasIntervalBase X Bornology.cofinite) :
    Countable X := by
  classical
  rcases isEmpty_or_nonempty X with hE | hNe
  · exact inferInstance
  · obtain ⟨x₀⟩ := hNe
    obtain ⟨inst, hb⟩ := (@hasIntervalBase_def X Bornology.cofinite).mp h
    let _ : LinearOrder X := inst
    have hIcc_fin : ∀ a b : X, a ≤ b → (Icc a b).Finite := by
      intro a b hab
      rw [← Bornology.isBounded_cofinite_iff, hb, isBounded_intervalBornology_iff]
      exact Or.inr ⟨a, b, hab, Subset.rfl⟩
    let φ : X → ℤ := fun x ↦
      if x₀ ≤ x then ((Icc x₀ x).ncard : ℤ) else -((Icc x x₀).ncard : ℤ)
    have hφ_inj : Function.Injective φ := by
      have hpos : ∀ a b : X, a ≤ b → (0 : ℤ) < ((Icc a b).ncard : ℤ) := by
        intro a b hab
        exact Nat.cast_pos.mpr (Set.ncard_pos (hIcc_fin a b hab) |>.mpr ⟨a, le_rfl, hab⟩)
      have hlt_right : ∀ {x y : X}, x₀ ≤ x → x < y → φ x < φ y := by
        intro x y hx hxy
        have hy : x₀ ≤ y := hx.trans hxy.le
        simp only [φ, hx, hy, ↓reduceIte, Nat.cast_lt]
        refine Set.ncard_lt_ncard ?_ (hIcc_fin x₀ y hy)
        exact ssubset_iff_subset_ne.mpr
          ⟨Icc_subset_Icc_right hxy.le, fun heq ↦ by
            have hy' : y ∈ Icc x₀ x := heq.symm ▸ (⟨hy, le_rfl⟩ : y ∈ Icc x₀ y)
            exact not_le_of_gt hxy hy'.2⟩
      have hlt_left : ∀ {x y : X}, x < y → y < x₀ → φ x < φ y := by
        intro x y hxy hy
        have hx : x < x₀ := hxy.trans hy
        have hnx : ¬ x₀ ≤ x := not_le_of_gt hx
        have hny : ¬ x₀ ≤ y := not_le_of_gt hy
        simp only [φ, hnx, hny, ↓reduceIte, neg_lt_neg_iff, Nat.cast_lt]
        refine Set.ncard_lt_ncard ?_ (hIcc_fin x x₀ hx.le)
        exact ssubset_iff_subset_ne.mpr
          ⟨Icc_subset_Icc_left hxy.le, fun heq ↦ by
            have hx' : x ∈ Icc y x₀ := heq.symm ▸ (⟨le_rfl, hx.le⟩ : x ∈ Icc x x₀)
            exact not_le_of_gt hxy hx'.1⟩
      have hlt_cross : ∀ {x y : X}, x < x₀ → x₀ ≤ y → φ x < φ y := by
        intro x y hx hy
        have hnx : ¬ x₀ ≤ x := not_le_of_gt hx
        simp only [φ, hnx, hy, ↓reduceIte]
        linarith [hpos x x₀ hx.le, hpos x₀ y hy]
      intro x y hxy
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exfalso
        by_cases hx : x₀ ≤ x
        · exact ne_of_lt (hlt_right hx hlt) hxy
        · by_cases hy : x₀ ≤ y
          · exact ne_of_lt (hlt_cross (lt_of_not_ge hx) hy) hxy
          · exact ne_of_lt (hlt_left hlt (lt_of_not_ge hy)) hxy
      · rfl
      · exfalso
        by_cases hy : x₀ ≤ y
        · exact ne_of_lt (hlt_right hy hgt) hxy.symm
        · by_cases hx : x₀ ≤ x
          · exact ne_of_lt (hlt_cross (lt_of_not_ge hy) hx) hxy.symm
          · exact ne_of_lt (hlt_left hgt (lt_of_not_ge hx)) hxy.symm
    exact Function.Injective.countable hφ_inj

/-- **Section 3, Comment 2 (`main.tex:487-491`)**: if the finitary coarse space `(G, ℰ_G)` of a
group `G` admits a 2-selector, then `G` is countable. -/
theorem comment2_countable_of_hasSelector_pairFamily_finitaryGroup {G : Type*} [Group G]
    (h : @CoarseSpace.HasSelector G (finitaryGroupCoarseSpace G) (CoarseSpace.pairFamily G)) :
    Countable G := by
  let _ : CoarseSpace G := finitaryGroupCoarseSpace G
  have : CoarseSpace.IsConnected G := isConnected_finitaryGroupCoarseSpace G
  have hdisc : @CoarseSpace.HasSelector G
      (@CoarseSpace.ofBornology G (CoarseSpace.toBornology G)) (CoarseSpace.pairFamily G) :=
    theorem5_hasSelector_ofBornology_of_hasSelector h
  rw [toBornology_finitaryGroupCoarseSpace_eq_cofinite G] at hdisc
  exact countable_of_hasIntervalBase_cofinite
    (@hasIntervalBase_of_hasSelector_pairFamily G Bornology.cofinite hdisc)

end FinitaryGroupCoarseSpace

end Papers.arxiv_2101_07199
