module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Protasov, "Selectors of discrete
   coarse spaces", arXiv:2101.07199, https://arxiv.org/abs/2101.07199. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_07199.Defs

import Mathlib.Order.Zorn
import Mathlib.Order.WellFoundedSet

/-!
# Theorem 1 and Corollary 2 for Selectors of Discrete Coarse Spaces

This module formalizes Theorem 1 (`(ii) ⇔ (iii)` and the sharp repair of `(iii) ⇒ (i)`) and
Corollary 2 of Igor Protasov, *Selectors of discrete coarse spaces* (`arXiv:2101.07199`):

- `exists_linearOrder_isAntiordinalPlusOrdinal_of_hasSelector_pairFamily`: a 2-selector on `X_ℬ`
  yields a linear order `≤` on `X` that is the ordinal sum of an antiordinal and an ordinal with
  `ℬ = ℬ_≤`.
- `hasIntervalBase_of_hasSelector_pairFamily`, `hasSelector_pairFamily_of_hasIntervalBase`,
  `hasSelector_pairFamily_iff_hasIntervalBase`: `X_ℬ` admits a 2-selector iff `ℬ` has an interval
  base.
- `corollary2_of_hasSelector_boundedFamily`: Corollary 2 for selectors on `X^\flat`.
- `hasSelector_boundedFamily_of_hasBoundedExtrIntervalBase`: sharp repair of `(iii) ⇒ (i)`.

All proofs use standard Lean axioms only.

## Source correspondence

- `main.tex` (arXiv:2101.07199v3):
  - Theorem 1 (`main.tex:199-340`), Corollary 2 (`main.tex:348-355`).
-/

public section

open CoarseSpace Set

namespace Papers.arxiv_2101_07199

/-! ### 1. Selector characterization on `CoarseSpace.ofBornology` and order utilities -/

section Helpers

variable {X : Type*}

private lemma expRel_mono {E₁ E₂ : SetRel X X} (h : E₁ ⊆ E₂) : expRel E₁ ⊆ expRel E₂ := by
  intro ⟨A, B⟩ hAB
  rw [mem_expRel_iff] at hAB ⊢
  exact ⟨hAB.1.trans (SetRel.image_subset_image_left h),
    hAB.2.trans (SetRel.image_subset_image_left h)⟩

private lemma isSelector_ofBornology_iff [Bornology X] {ℱ : Set (Hyperballean X)} {f : ℱ → X} :
    @IsSelector X (ofBornology X) ℱ f ↔
      (∀ B : Set X, Bornology.IsBounded B →
        ∃ C : Set X, Bornology.IsBounded C ∧
          ∀ A A' : ℱ, (A.1, A'.1) ∈ expRel (discreteEntourage B) →
            (f A, f A') ∈ discreteEntourage C) ∧
      ∀ A : ℱ, f A ∈ (A.1 : Set X) := by
  let _ : CoarseSpace X := ofBornology X
  rw [isSelector_iff_forall_controlled]
  refine and_congr_left fun _ ↦ ⟨fun hf B hB ↦ ?_, fun hf E hE ↦ ?_⟩
  · obtain ⟨C, hC, hsub⟩ := isControlled_ofBornology_iff_discreteEntourage.mp
      (hf (isControlled_discreteEntourage_ofBornology hB))
    exact ⟨C, hC, fun A A' hAA' ↦ hsub ⟨(A, A'), hAA', rfl⟩⟩
  · obtain ⟨B, hB, hEB⟩ := isControlled_ofBornology_iff_discreteEntourage.mp hE
    obtain ⟨C, hC, hBC⟩ := hf B hB
    rw [isControlled_ofBornology_iff_discreteEntourage]
    exact ⟨C, hC, fun _ ⟨⟨A, A'⟩, hAA', heq⟩ ↦ heq ▸ hBC A A' (expRel_mono hEB hAA')⟩

@[instance_reducible]
private def dualLinearOrder (inst : LinearOrder X) : LinearOrder X :=
  @OrderDual.instLinearOrder X inst

private lemma intervalBornology_dualLinearOrder (inst : LinearOrder X) :
    @intervalBornology X (dualLinearOrder inst) = @intervalBornology X inst := by
  rw [Bornology.ext_iff_isBounded]
  intro s
  rw [@isBounded_intervalBornology_iff X (dualLinearOrder inst),
    @isBounded_intervalBornology_iff X inst]
  exact or_congr_right
    ⟨fun ⟨a, b, hab, hsub⟩ ↦ ⟨b, a, hab, fun x hx ↦ ⟨(hsub hx).2, (hsub hx).1⟩⟩,
     fun ⟨a, b, hab, hsub⟩ ↦ ⟨b, a, hab, fun x hx ↦ ⟨(hsub hx).2, (hsub hx).1⟩⟩⟩

private lemma isAntiordinalPlusOrdinal_dualLinearOrder {inst : LinearOrder X}
    (h : @IsAntiordinalPlusOrdinal X inst) :
    @IsAntiordinalPlusOrdinal X (dualLinearOrder inst) := by
  rw [@isAntiordinalPlusOrdinal_iff X inst] at h
  rw [@isAntiordinalPlusOrdinal_iff X (dualLinearOrder inst)]
  obtain ⟨X_l, X_r, huniv, hdisj, hlt, hlwo, hrwo⟩ := h
  exact ⟨X_r, X_l, union_comm X_r X_l ▸ huniv, hdisj.symm, fun x hx y hy ↦ hlt y hy x hx,
    (isLeftWellOrdered_def _ _).mpr hrwo, (isLeftWellOrdered_def _ _).mp hlwo⟩

private lemma isRightWellOrdered_of_linearOrder [LinearOrder X] {S : Set X}
    (hmin : ∀ Y ⊆ S, Y.Nonempty → ∃ m ∈ Y, ∀ y ∈ Y, m ≤ y) : IsRightWellOrdered (· ≤ ·) S :=
  isRightWellOrdered_iff.mpr ⟨fun _ _ ↦ le_rfl, fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂,
    fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂, hmin⟩

private lemma isLeftWellOrdered_of_linearOrder [LinearOrder X] {S : Set X}
    (hmax : ∀ Y ⊆ S, Y.Nonempty → ∃ m ∈ Y, ∀ y ∈ Y, y ≤ m) : IsLeftWellOrdered (· ≤ ·) S :=
  isLeftWellOrdered_iff.mpr ⟨fun _ _ ↦ le_rfl, fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂,
    fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂, hmax⟩

private lemma exists_wellOrdering_min {S : Set X} (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ y ∈ S, y ≠ m → WellOrderingRel m y := by
  let wf := WellOrderingRel.isWellOrder.wf (α := X)
  refine ⟨wf.min S hS, wf.min_mem S hS, fun y hy hne ↦ ?_⟩
  rcases trichotomous_of WellOrderingRel (wf.min S hS) y with h | h | h
  · exact h
  · exact (hne h.symm).elim
  · exact (wf.not_lt_min S hy h).elim

end Helpers

/-! ### 2. Bounded case for Theorem 1 `(ii) ⇒ (iii)` and Corollary 2 -/

section BoundedCase

private lemma exists_linearOrder_bounded_case {X : Type*} [b : Bornology X]
    (hU : Bornology.IsBounded (univ : Set X)) :
    ∃ (inst : LinearOrder X),
      b = @intervalBornology X inst ∧ @IsAntiordinalPlusOrdinal X inst := by
  classical
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · have : IsStrictTotalOrder X (fun _ _ ↦ False) :=
      { irrefl := fun _ h ↦ h, trans := fun _ _ _ h _ ↦ h,
        trichotomous := fun x _ _ _ ↦ (hEmpty.false x).elim }
    let inst : LinearOrder X := linearOrderOfSTO (fun _ _ ↦ False)
    refine ⟨inst, Bornology.ext_iff_isBounded.mpr fun s ↦ by rw [eq_empty_of_isEmpty s]; simp,
      (@isAntiordinalPlusOrdinal_iff X inst).mpr ⟨∅, univ, empty_union _, empty_disjoint _,
        fun _ h ↦ h.elim,
        @isLeftWellOrdered_of_linearOrder X inst ∅ fun _ _ h ↦ (hEmpty.false h.some).elim,
        @isRightWellOrdered_of_linearOrder X inst univ fun _ _ h ↦ (hEmpty.false h.some).elim⟩⟩
  · obtain ⟨m⟩ := hNe
    let lt : X → X → Prop := fun x y ↦ x ≠ m ∧ (y = m ∨ WellOrderingRel x y)
    have : IsStrictTotalOrder X lt :=
      { irrefl := fun x hx ↦ hx.2.elim hx.1 (irrefl x)
        trans := fun x y z hxy hyz ↦ ⟨hxy.1, hyz.2.elim Or.inl fun hyz' ↦
          hxy.2.elim (fun hmy ↦ (hyz.1 hmy).elim) fun hxy' ↦ Or.inr (_root_.trans hxy' hyz')⟩
        trichotomous := fun x y hxy hyx ↦ by
          by_contra hne
          by_cases hxm : x = m
          · exact hyx ⟨fun hym ↦ hne (hxm.trans hym.symm), Or.inl hxm⟩
          · by_cases hym : y = m
            · exact hxy ⟨hxm, Or.inl hym⟩
            · rcases trichotomous_of WellOrderingRel x y with h | h | h
              · exact hxy ⟨hxm, Or.inr h⟩
              · exact hne h
              · exact hyx ⟨hym, Or.inr h⟩ }
    let inst : LinearOrder X := linearOrderOfSTO lt
    let _ : LinearOrder X := inst
    have hrwo : IsRightWellOrdered (· ≤ ·) (univ : Set X) := by
      refine isRightWellOrdered_of_linearOrder fun Y _ hY ↦ ?_
      by_cases hne : (Y \ {m}).Nonempty
      · obtain ⟨a, ha, hmin⟩ := exists_wellOrdering_min hne
        refine ⟨a, ha.1, fun y hy ↦ ?_⟩
        by_cases hym : y = m
        · exact le_of_lt (show lt a y from ⟨ha.2, Or.inl hym⟩)
        · exact if hay : y = a then hay ▸ le_rfl
            else le_of_lt (show lt a y from ⟨ha.2, Or.inr (hmin y ⟨hy, hym⟩ hay)⟩)
      · obtain ⟨y₀, hy₀⟩ := hY
        have hEq : ∀ y ∈ Y, y = m := fun y hy ↦ by by_contra h'; exact hne ⟨y, hy, h'⟩
        exact ⟨m, hEq y₀ hy₀ ▸ hy₀, fun y hy ↦ hEq y hy ▸ le_rfl⟩
    obtain ⟨a₀, _, ha₀⟩ := (isRightWellOrdered_iff.mp hrwo).2.2.2 univ Subset.rfl ⟨m, mem_univ m⟩
    have hle_m : ∀ x : X, x ≤ m := fun x ↦
      if hxm : x = m then hxm ▸ le_rfl else le_of_lt (show lt x m from ⟨hxm, Or.inl rfl⟩)
    have hU' : @Bornology.IsBounded X (@intervalBornology X inst) univ :=
      (@isBounded_intervalBornology_iff X inst).mpr
        (Or.inr ⟨a₀, m, hle_m a₀, fun x _ ↦ ⟨ha₀ x (mem_univ x), hle_m x⟩⟩)
    refine ⟨inst, Bornology.ext_iff_isBounded.mpr fun s ↦
      ⟨fun _ ↦ hU'.subset (subset_univ s), fun _ ↦ hU.subset (subset_univ s)⟩,
      isAntiordinalPlusOrdinal_iff.mpr ⟨∅, univ, empty_union _, empty_disjoint _, fun _ h ↦ h.elim,
        isLeftWellOrdered_of_linearOrder fun _ hY ⟨x, hx⟩ ↦ (hY hx).elim, hrwo⟩⟩

end BoundedCase

/-! ### 3. Tournament relation `prec`, reversed 2-selector, and key observation `(*)` -/

section Tournament

variable {X : Type*}

private def prec (f : pairFamily X → X) (a b : X) : Prop :=
  a = b ∨ ∃ hne : a ≠ b, f (mkPair hne) = a

private lemma prec_refl (f : pairFamily X → X) (a : X) : prec f a a := Or.inl rfl

private lemma prec_antisymm {f : pairFamily X → X} {a b : X}
    (hab : prec f a b) (hba : prec f b a) : a = b := by
  rcases hab with rfl | ⟨hne, h1⟩
  · rfl
  · rcases hba with rfl | ⟨_, h2⟩
    · rfl
    · rw [mkPair_comm hne] at h1; exact h1.symm.trans h2

variable [b : Bornology X]

private lemma pair_sel_mem {f : pairFamily X → X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f) {x y : X} (hne : x ≠ y) :
    f (mkPair hne) = x ∨ f (mkPair hne) = y :=
  @IsSelector.mkPair_mem X (ofBornology X) f hf x y hne

private lemma prec_total {f : pairFamily X → X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f) (a c : X) :
    prec f a c ∨ prec f c a := by
  by_cases h : a = c
  · exact Or.inl (Or.inl h)
  · rcases pair_sel_mem hf h with h1 | h2
    · exact Or.inl (Or.inr ⟨h, h1⟩)
    · rw [mkPair_comm h] at h2; exact Or.inr (Or.inr ⟨Ne.symm h, h2⟩)

private lemma not_prec_iff {f : pairFamily X → X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f) {a c : X} :
    ¬ prec f a c ↔ a ≠ c ∧ prec f c a :=
  ⟨fun h ↦ ⟨fun heq ↦ h (Or.inl heq), (prec_total hf a c).resolve_left h⟩,
    fun ⟨hne, hca⟩ hac ↦ hne (prec_antisymm hac hca)⟩

private lemma exists_other_mem {f : pairFamily X → X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f) (A : pairFamily X) :
    ∃ y ∈ (A.1 : Set X), y ≠ f A := by
  let _ : CoarseSpace X := ofBornology X
  obtain ⟨x, y, hne, hA⟩ := mem_pairFamily_iff_exists_ne.mp A.2
  rcases (hA ▸ hf.mem A : f A ∈ ({x, y} : Set X)) with hfx | hfy
  · exact ⟨y, hA ▸ mem_insert_of_mem x rfl, fun hy ↦ hne (hfx.symm.trans hy.symm)⟩
  · exact ⟨x, hA ▸ mem_insert x {y}, fun hx ↦ hne (hx.trans (mem_singleton_iff.mp hfy))⟩

private noncomputable def revSelector {f : pairFamily X → X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f) (A : pairFamily X) : X :=
  Classical.choose (exists_other_mem hf A)

private lemma revSelector_spec {f : pairFamily X → X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f) (A : pairFamily X) :
    revSelector hf A ∈ (A.1 : Set X) ∧ revSelector hf A ≠ f A :=
  Classical.choose_spec (exists_other_mem hf A)

private lemma isSelector_revSelector {f : pairFamily X → X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f) :
    @IsSelector X (ofBornology X) (pairFamily X) (revSelector hf) := by
  let _ : CoarseSpace X := ofBornology X
  rw [isSelector_ofBornology_iff]
  refine ⟨fun B hB ↦ ?_, fun A ↦ (revSelector_spec hf A).1⟩
  obtain ⟨C₀, hC₀, hBC₀⟩ := (isSelector_ofBornology_iff.mp hf).1 B hB
  refine ⟨B ∪ C₀, hB.union hC₀, fun A A' hAA' ↦ ?_⟩
  rw [mem_discreteEntourage_iff]
  by_cases hmem : revSelector hf A ∈ B ∪ C₀ ∧ revSelector hf A' ∈ B ∪ C₀
  · exact Or.inr hmem
  · refine Or.inl ?_
    have hdiff := (mem_expRel_discreteEntourage_iff.mp hAA').1
    have hrel := mem_discreteEntourage_iff.mp (hBC₀ A A' hAA')
    have hstep : ∀ P Q : pairFamily X, (P.1 : Set X) \ B = (Q.1 : Set X) \ B →
        (f P = f Q ∨ (f P ∈ C₀ ∧ f Q ∈ C₀)) →
        revSelector hf P ∉ B ∪ C₀ → revSelector hf P = revSelector hf Q := by
      intro P Q hPQ hrelPQ hnot
      have hinQ : revSelector hf P ∈ (Q.1 : Set X) :=
        (hPQ ▸ ⟨(revSelector_spec hf P).1, fun h ↦ hnot (Or.inl h)⟩ :
          revSelector hf P ∈ (Q.1 : Set X) \ B).1
      obtain ⟨x, y, _, hQ⟩ := mem_pairFamily_iff_exists_ne.mp Q.2
      have hcover : revSelector hf P = f Q ∨ revSelector hf P = revSelector hf Q := by
        have h1 : f Q ∈ ({x, y} : Set X) := hQ ▸ hf.mem Q
        have h2 : revSelector hf Q ∈ ({x, y} : Set X) := hQ ▸ (revSelector_spec hf Q).1
        have h3 : revSelector hf P ∈ ({x, y} : Set X) := hQ ▸ hinQ
        have hneQ := (revSelector_spec hf Q).2
        rcases h3 with h3 | h3 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all
      refine hcover.resolve_left fun hEq ↦ hrelPQ.elim
        (fun hff ↦ (revSelector_spec hf P).2 (hEq.trans hff.symm))
        fun ⟨_, hfQC₀⟩ ↦ hnot (Or.inr (hEq ▸ hfQC₀))
    by_cases hA : revSelector hf A ∈ B ∪ C₀
    · exact (hstep A' A hdiff.symm (hrel.imp Eq.symm And.symm) fun h ↦ hmem ⟨hA, h⟩).symm
    · exact hstep A A' hdiff hrel hA

private lemma prec_revSelector_eq {f : pairFamily X → X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f) :
    prec (revSelector hf) = fun a c ↦ prec f c a := by
  ext a c
  by_cases h : a = c
  · subst h; simp [prec_refl]
  · refine ⟨fun hac ↦ ?_, fun hca ↦ ?_⟩
    · rcases hac with rfl | ⟨hne, hrev⟩
      · exact (h rfl).elim
      · rcases pair_sel_mem hf hne with h1 | h2
        · exact ((revSelector_spec hf (mkPair hne)).2 (hrev.trans h1.symm)).elim
        · rw [mkPair_comm hne] at h2; exact Or.inr ⟨Ne.symm hne, h2⟩
    · rcases hca with rfl | ⟨hne, hfca⟩
      · exact (h rfl).elim
      · rw [mkPair_comm hne] at hfca
        rcases ((revSelector_spec hf (mkPair h)).1 : revSelector hf (mkPair h) ∈ ({a, c} : Set X))
          with h1 | h2
        · exact Or.inr ⟨h, h1⟩
        · exact ((revSelector_spec hf (mkPair h)).2
            ((mem_singleton_iff.mp h2).trans hfca.symm)).elim

private lemma key_star {f : pairFamily X → X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f)
    {B : Set X} (hB : Bornology.IsBounded B) :
    ∃ C : Set X, Bornology.IsBounded C ∧ B ⊆ C ∧
      ∀ z ∉ C, (∀ x ∈ B, prec f x z) ∨ (∀ x ∈ B, prec f z x) := by
  obtain ⟨C₀, hC₀, hBC₀⟩ := (isSelector_ofBornology_iff.mp hf).1 B hB
  refine ⟨B ∪ C₀, hB.union hC₀, subset_union_left, fun z hz ↦ ?_⟩
  have hzB : z ∉ B := fun h ↦ hz (Or.inl h)
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨b₁, hb₁, h1⟩, ⟨b₂, hb₂, h2⟩⟩ := hnot
  have hne₁ : b₁ ≠ z := fun h ↦ hzB (h ▸ hb₁)
  have hne₂ : b₂ ≠ z := fun h ↦ hzB (h ▸ hb₂)
  have hf₁ : f (mkPair hne₁) = z :=
    (pair_sel_mem hf hne₁).resolve_left fun h ↦ h1 (Or.inr ⟨hne₁, h⟩)
  have hf₂ : f (mkPair hne₂) = b₂ :=
    (pair_sel_mem hf hne₂).resolve_right fun h ↦ by
      rw [mkPair_comm hne₂] at h; exact h2 (Or.inr ⟨Ne.symm hne₂, h⟩)
  have hexp : ((mkPair hne₁).1, (mkPair hne₂).1) ∈ expRel (discreteEntourage B) := by
    rw [mem_expRel_discreteEntourage_iff, coe_mkPair, coe_mkPair]
    refine ⟨ext fun x ↦ ?_,
      ⟨fun _ ↦ ⟨b₂, mem_insert b₂ {z}, hb₂⟩, fun _ ↦ ⟨b₁, mem_insert b₁ {z}, hb₁⟩⟩⟩
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨hx, hxB⟩ ↦ ⟨hx.elim (fun h ↦ (hxB (h ▸ hb₁)).elim) Or.inr, hxB⟩,
      fun ⟨hx, hxB⟩ ↦ ⟨hx.elim (fun h ↦ (hxB (h ▸ hb₂)).elim) Or.inr, hxB⟩⟩
  have hrel := mem_discreteEntourage_iff.mp (hBC₀ (mkPair hne₁) (mkPair hne₂) hexp)
  rw [hf₁, hf₂] at hrel
  rcases hrel with heq | ⟨hz', _⟩
  · dsimp at heq; exact hzB (heq ▸ hb₂)
  · exact hz (Or.inr hz')

private lemma isBounded_prec_Icc {f : pairFamily X → X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f) (a c : X) :
    Bornology.IsBounded {x : X | prec f a x ∧ prec f x c} := by
  obtain ⟨C, hC, hsub, hstar⟩ := key_star hf ((Bornology.isBounded_singleton (x := c)).insert a)
  refine hC.subset fun x ⟨hax, hxc⟩ ↦ ?_
  by_contra hxC
  have hxa : x ≠ a := fun h ↦ hxC (hsub (h ▸ mem_insert a {c}))
  have hxc' : x ≠ c := fun h ↦ hxC (hsub (h ▸ mem_insert_of_mem a rfl))
  exact (hstar x hxC).elim (fun h ↦ hxc' (prec_antisymm hxc (h c (mem_insert_of_mem a rfl))))
    fun h ↦ hxa (prec_antisymm (h a (mem_insert a {c})) hax)

end Tournament

/-! ### 4. Zorn maximal split `(L, R)` and tail lemmas -/

section ZornSplit

variable {X : Type*}

private structure Split (f : pairFamily X → X) (l r : X) where
  L : Set X
  R : Set X
  disj : Disjoint L R
  l_mem : l ∈ L
  r_mem : r ∈ R
  L_lwo : IsLeftWellOrdered (prec f) L
  l_max : ∀ x ∈ L, prec f x l
  R_rwo : IsRightWellOrdered (prec f) R
  r_min : ∀ y ∈ R, prec f r y
  L_lt_R : ∀ x ∈ L, ∀ y ∈ R, prec f x y

private def Split.le {f : pairFamily X → X} {l r : X} (s₁ s₂ : Split f l r) : Prop :=
  s₁.L ⊆ s₂.L ∧ s₁.R ⊆ s₂.R ∧
    (∀ x ∈ s₂.L \ s₁.L, ∀ y ∈ s₁.L, prec f x y) ∧
    (∀ x ∈ s₁.R, ∀ y ∈ s₂.R \ s₁.R, prec f x y)

private lemma Split.le_refl {f : pairFamily X → X} {l r : X} (s : Split f l r) : s.le s :=
  ⟨Subset.rfl, Subset.rfl, fun _ h ↦ (h.2 h.1).elim, fun _ _ _ h ↦ (h.2 h.1).elim⟩

private lemma Split.le_trans {f : pairFamily X → X} {l r : X} {s₁ s₂ s₃ : Split f l r}
    (h₁₂ : s₁.le s₂) (h₂₃ : s₂.le s₃) : s₁.le s₃ := by
  refine ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · by_cases hx₂ : x ∈ s₂.L
    · exact h₁₂.2.2.1 x ⟨hx₂, hx.2⟩ y hy
    · exact h₂₃.2.2.1 x ⟨hx.1, hx₂⟩ y (h₁₂.1 hy)
  · by_cases hy₂ : y ∈ s₂.R
    · exact h₁₂.2.2.2 x hx y ⟨hy₂, hy.2⟩
    · exact h₂₃.2.2.2 x (h₁₂.2.1 hx) y ⟨hy.1, hy₂⟩

private lemma rwo_singleton {r : X → X → Prop} (a : X) (h : r a a) : IsRightWellOrdered r {a} :=
  isRightWellOrdered_iff.mpr ⟨fun _ hx ↦ hx ▸ h, fun _ hx _ hy _ _ ↦ hx.trans hy.symm,
    fun _ hx _ _ _ hz _ _ ↦ hx.symm ▸ hz.symm ▸ h,
    fun _ hY ⟨y₀, hy₀⟩ ↦ ⟨y₀, hy₀, fun _ hy ↦ (hY hy).symm ▸ (hY hy₀).symm ▸ h⟩⟩

private lemma rwo_biUnion {ι : Type*} {r : X → X → Prop} {c : Set ι} {S : ι → Set X}
    (hrefl : ∀ x, r x x) (hanti : ∀ x y, r x y → r y x → x = y)
    (hrwo : ∀ i ∈ c, IsRightWellOrdered r (S i))
    (hchain : ∀ i ∈ c, ∀ j ∈ c,
      (S i ⊆ S j ∧ ∀ x ∈ S i, ∀ y ∈ S j \ S i, r x y) ∨
      (S j ⊆ S i ∧ ∀ x ∈ S j, ∀ y ∈ S i \ S j, r x y)) :
    IsRightWellOrdered r (⋃ i ∈ c, S i) := by
  rw [isRightWellOrdered_iff]
  refine ⟨fun x _ ↦ hrefl x, fun x _ y _ ↦ hanti x y, fun x hx y hy z hz hxy hyz ↦ ?_,
    fun Y hY ⟨y₀, hy₀⟩ ↦ ?_⟩
  · obtain ⟨i₁, hi₁, hx₁⟩ := mem_iUnion₂.mp hx
    obtain ⟨i₂, hi₂, hy₂⟩ := mem_iUnion₂.mp hy
    obtain ⟨i₃, hi₃, hz₃⟩ := mem_iUnion₂.mp hz
    have ⟨i, hi, hx', hy', hz'⟩ : ∃ i ∈ c, x ∈ S i ∧ y ∈ S i ∧ z ∈ S i := by
      rcases hchain i₁ hi₁ i₂ hi₂ with ⟨h12, _⟩ | ⟨h21, _⟩
      · rcases hchain i₂ hi₂ i₃ hi₃ with ⟨h23, _⟩ | ⟨h32, _⟩
        · exact ⟨i₃, hi₃, h23 (h12 hx₁), h23 hy₂, hz₃⟩
        · exact ⟨i₂, hi₂, h12 hx₁, hy₂, h32 hz₃⟩
      · rcases hchain i₁ hi₁ i₃ hi₃ with ⟨h13, _⟩ | ⟨h31, _⟩
        · exact ⟨i₃, hi₃, h13 hx₁, h13 (h21 hy₂), hz₃⟩
        · exact ⟨i₁, hi₁, hx₁, h21 hy₂, h31 hz₃⟩
    exact (isRightWellOrdered_iff.mp (hrwo i hi)).2.2.1 x hx' y hy' z hz' hxy hyz
  · obtain ⟨i, hi, hy₀i⟩ := mem_iUnion₂.mp (hY hy₀)
    obtain ⟨m, hm, hmin⟩ :=
      (isRightWellOrdered_iff.mp (hrwo i hi)).2.2.2 (Y ∩ S i) inter_subset_right ⟨y₀, hy₀, hy₀i⟩
    refine ⟨m, hm.1, fun y hy ↦ ?_⟩
    by_cases hyi : y ∈ S i
    · exact hmin y ⟨hy, hyi⟩
    · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp (hY hy)
      exact (hchain i hi j hj).elim (fun h ↦ h.2 m hm.2 y ⟨hyj, hyi⟩)
        fun h ↦ (hyi (h.1 hyj)).elim

private lemma exists_maximal_split {f : pairFamily X → X} {l r : X}
    (hne : l ≠ r) (hlr : prec f l r) :
    ∃ s : Split f l r, ∀ s' : Split f l r, s.le s' → s'.le s := by
  classical
  let s₀ : Split f l r :=
    { L := {l}, R := {r}, disj := disjoint_singleton.mpr hne, l_mem := rfl, r_mem := rfl
      L_lwo := (isLeftWellOrdered_def _ _).mpr (rwo_singleton l (prec_refl f l))
      l_max := fun _ h ↦ h ▸ prec_refl f l, R_rwo := rwo_singleton r (prec_refl f r)
      r_min := fun _ h ↦ h ▸ prec_refl f r, L_lt_R := fun _ hx _ hy ↦ hx.symm ▸ hy.symm ▸ hlr }
  refine exists_maximal_of_chains_bounded (r := Split.le) (fun c hc ↦ ?_) Split.le_trans
  rcases c.eq_empty_or_nonempty with rfl | ⟨s₁, hs₁⟩
  · exact ⟨s₀, fun _ h ↦ h.elim⟩
  · have hch : ∀ s ∈ c, ∀ t ∈ c, s.le t ∨ t.le s := fun s hs t ht ↦
      if heq : s = t then Or.inl (heq ▸ s.le_refl) else hc hs ht heq
    let su : Split f l r :=
      { L := ⋃ s ∈ c, s.L, R := ⋃ s ∈ c, s.R
        disj := disjoint_left.mpr fun x hxL hxR ↦ by
          obtain ⟨s, hs, hxLs⟩ := mem_iUnion₂.mp hxL
          obtain ⟨t, ht, hxRt⟩ := mem_iUnion₂.mp hxR
          exact (hch s hs t ht).elim (fun h ↦ disjoint_left.mp t.disj (h.1 hxLs) hxRt)
            fun h ↦ disjoint_left.mp s.disj hxLs (h.2.1 hxRt)
        l_mem := mem_iUnion₂.mpr ⟨s₁, hs₁, s₁.l_mem⟩, r_mem := mem_iUnion₂.mpr ⟨s₁, hs₁, s₁.r_mem⟩
        L_lwo := (isLeftWellOrdered_def _ _).mpr <|
          rwo_biUnion (prec_refl f) (fun _ _ h1 h2 ↦ prec_antisymm h2 h1)
            (fun s _ ↦ (isLeftWellOrdered_def _ _).mp s.L_lwo) fun s hs t ht ↦
              (hch s hs t ht).imp (fun h ↦ ⟨h.1, fun x hx y hy ↦ h.2.2.1 y hy x hx⟩)
                (fun h ↦ ⟨h.1, fun x hx y hy ↦ h.2.2.1 y hy x hx⟩)
        l_max := fun x hx ↦ let ⟨s, _, hxs⟩ := mem_iUnion₂.mp hx; s.l_max x hxs
        R_rwo := rwo_biUnion (prec_refl f) (fun _ _ ↦ prec_antisymm) (fun s _ ↦ s.R_rwo)
          fun s hs t ht ↦ (hch s hs t ht).imp (fun h ↦ ⟨h.2.1, h.2.2.2⟩)
            (fun h ↦ ⟨h.2.1, h.2.2.2⟩)
        r_min := fun y hy ↦ let ⟨s, _, hys⟩ := mem_iUnion₂.mp hy; s.r_min y hys
        L_lt_R := fun x hx y hy ↦ by
          obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
          obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.mp hy
          exact (hch s hs t ht).elim (fun h ↦ t.L_lt_R x (h.1 hxs) y hyt)
            fun h ↦ s.L_lt_R x hxs y (h.2.1 hyt) }
    refine ⟨su, fun s hs ↦ ⟨subset_biUnion_of_mem hs, subset_biUnion_of_mem hs,
      fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩⟩
    · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx.1
      exact (hch s hs t ht).elim (fun h ↦ h.2.2.1 x ⟨hxt, hx.2⟩ y hy) fun h ↦ (hx.2 (h.1 hxt)).elim
    · obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.mp hy.1
      exact (hch s hs t ht).elim (fun h ↦ h.2.2.2 x hx y ⟨hyt, hy.2⟩)
        fun h ↦ (hy.2 (h.2.1 hyt)).elim

private lemma Split.no_right_ext {f : pairFamily X → X} {l r : X}
    {s : Split f l r} (hmax : ∀ s' : Split f l r, s.le s' → s'.le s)
    {z : X} (hz : z ∉ s.L ∪ s.R)
    (hL : ∀ x ∈ s.L, prec f x z) (hR : ∀ y ∈ s.R, prec f y z) : False := by
  have hzL : z ∉ s.L := fun h ↦ hz (Or.inl h)
  have hzR : z ∉ s.R := fun h ↦ hz (Or.inr h)
  let s' : Split f l r :=
    { L := s.L, R := insert z s.R, disj := disjoint_insert_right.mpr ⟨hzL, s.disj⟩
      l_mem := s.l_mem, r_mem := mem_insert_of_mem z s.r_mem, L_lwo := s.L_lwo, l_max := s.l_max
      R_rwo := isRightWellOrdered_iff.mpr ⟨fun x _ ↦ prec_refl f x,
        fun _ _ _ _ ↦ prec_antisymm, fun x hx y hy z' hz' hxy hyz' ↦ by
          rcases hz' with rfl | hz'R
          · exact hx.elim (fun h ↦ h ▸ prec_refl f z') (hR x)
          · rcases hy with rfl | hyR
            · exact (hzR (prec_antisymm hyz' (hR z' hz'R) ▸ hz'R)).elim
            · exact hx.elim (fun h ↦ (hzR (prec_antisymm (h ▸ hxy) (hR y hyR) ▸ hyR)).elim)
                fun hxR ↦ (isRightWellOrdered_iff.mp s.R_rwo).2.2.1 x hxR y hyR z' hz'R hxy hyz',
        fun Y hY hneY ↦ by
          by_cases hYR : (Y ∩ s.R).Nonempty
          · obtain ⟨m, hm, hmin⟩ :=
              (isRightWellOrdered_iff.mp s.R_rwo).2.2.2 (Y ∩ s.R) inter_subset_right hYR
            exact ⟨m, hm.1, fun y hy ↦ (hY hy).elim (fun h ↦ h ▸ hR m hm.2) fun hyR ↦
              hmin y ⟨hy, hyR⟩⟩
          · obtain ⟨y₀, hy₀⟩ := hneY
            have hEq : ∀ y ∈ Y, y = z := fun y hy ↦ (hY hy).resolve_right fun hyR ↦ hYR ⟨y, hy, hyR⟩
            exact ⟨z, hEq y₀ hy₀ ▸ hy₀, fun y hy ↦ hEq y hy ▸ prec_refl f z⟩⟩
      r_min := fun y hy ↦ hy.elim (fun h ↦ h ▸ hR r s.r_mem) (s.r_min y)
      L_lt_R := fun x hx y hy ↦ hy.elim (fun h ↦ h ▸ hL x hx) (s.L_lt_R x hx y) }
  exact hzR ((hmax s' ⟨Subset.rfl, subset_insert z s.R, fun _ h ↦ (h.2 h.1).elim,
    fun x hx y hy ↦ (hy.1.resolve_right hy.2) ▸ hR x hx⟩).2.1 (mem_insert z s.R))

private lemma Split.trans_union {f : pairFamily X → X} {l r : X} (s : Split f l r)
    {x y z : X} (hx : x ∈ s.L ∪ s.R) (hy : y ∈ s.L ∪ s.R) (hz : z ∈ s.L ∪ s.R)
    (hxy : prec f x y) (hyz : prec f y z) : prec f x z := by
  rcases hx with hxL | hxR <;> rcases hz with hzL | hzR
  · exact hy.elim (fun hyL ↦ (isLeftWellOrdered_iff.mp s.L_lwo).2.2.1 x hxL y hyL z hzL hxy hyz)
      fun hyR ↦ (disjoint_left.mp s.disj hzL (prec_antisymm hyz (s.L_lt_R z hzL y hyR) ▸ hyR)).elim
  · exact s.L_lt_R x hxL z hzR
  · exact hy.elim
      (fun hyL ↦ (disjoint_left.mp s.disj hyL
        (prec_antisymm hxy (s.L_lt_R y hyL x hxR) ▸ hxR)).elim)
      fun hyR ↦ (disjoint_left.mp s.disj hzL (prec_antisymm hyz (s.L_lt_R z hzL y hyR) ▸ hyR)).elim
  · exact hy.elim
      (fun hyL ↦ (disjoint_left.mp s.disj hyL
        (prec_antisymm hxy (s.L_lt_R y hyL x hxR) ▸ hxR)).elim)
      fun hyR ↦ (isRightWellOrdered_iff.mp s.R_rwo).2.2.1 x hxR y hyR z hzR hxy hyz

private def Split.ofRev {f g : pairFamily X → X} {l r : X}
    (hfg : prec g = fun x y ↦ prec f y x) (s : Split f l r) : Split g r l :=
  { L := s.R, R := s.L, disj := s.disj.symm, l_mem := s.r_mem, r_mem := s.l_mem
    L_lwo := by rw [isLeftWellOrdered_def, hfg]; exact s.R_rwo
    l_max := fun x hx ↦ hfg ▸ s.r_min x hx
    R_rwo := by rw [hfg]; exact (isLeftWellOrdered_def _ _).mp s.L_lwo
    r_min := fun y hy ↦ hfg ▸ s.l_max y hy
    L_lt_R := fun x hx y hy ↦ hfg ▸ s.L_lt_R y hy x hx }

variable [b : Bornology X]

private lemma Split.dual_maximal {f : pairFamily X → X} {l r : X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f) {s : Split f l r}
    (hmax : ∀ s' : Split f l r, s.le s' → s'.le s) :
    ∀ t : Split (revSelector hf) r l,
      (s.ofRev (prec_revSelector_eq hf)).le t → t.le (s.ofRev (prec_revSelector_eq hf)) := by
  have hrev : prec f = fun x y ↦ prec (revSelector hf) y x := by
    rw [prec_revSelector_eq hf]
  intro t hle
  have h2 := hmax (t.ofRev hrev) ⟨hle.2.1, hle.1,
    fun x hx y hy ↦ hrev ▸ hle.2.2.2 y hy x hx, fun x hx y hy ↦ hrev ▸ hle.2.2.1 y hy x hx⟩
  exact ⟨h2.2.1, h2.1, fun x hx y hy ↦ (prec_revSelector_eq hf) ▸ h2.2.2.2 y hy x hx,
    fun x hx y hy ↦ (prec_revSelector_eq hf) ▸ h2.2.2.1 y hy x hx⟩

private lemma Split.no_left_ext {f : pairFamily X → X} {l r : X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f) {s : Split f l r}
    (hmax : ∀ s' : Split f l r, s.le s' → s'.le s)
    {z : X} (hz : z ∉ s.L ∪ s.R)
    (hL : ∀ x ∈ s.L, prec f z x) (hR : ∀ y ∈ s.R, prec f z y) : False :=
  (s.ofRev (prec_revSelector_eq hf)).no_right_ext (s.dual_maximal hf hmax)
    (fun h ↦ hz (union_comm s.R s.L ▸ h))
    (fun y hy ↦ (prec_revSelector_eq hf) ▸ hR y hy)
    (fun x hx ↦ (prec_revSelector_eq hf) ▸ hL x hx)

private lemma exists_tail_R {f : pairFamily X → X} {l r : X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f) (s : Split f l r)
    (hR : ¬ Bornology.IsBounded s.R) {B : Set X} (hB : Bornology.IsBounded B) :
    ∃ c ∈ s.R, ∀ y ∈ s.R, prec f c y → ∀ x ∈ B, prec f x y := by
  obtain ⟨C, hC, hBC, hstarC⟩ := key_star hf (hB.union (Bornology.isBounded_singleton (x := r)))
  obtain ⟨D, hD, hCD, hstarD⟩ := key_star hf hC
  have hne : (s.R \ D).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h; exact hR (hD.subset h)
  obtain ⟨c, hcR, hcD⟩ := hne
  have hrC : r ∈ C := hBC (Or.inr rfl)
  have hc_ge_C : ∀ u ∈ C, prec f u c := (hstarD c hcD).resolve_right fun h ↦
    hcD (hCD (prec_antisymm (h r hrC) (s.r_min c hcR) ▸ hrC))
  refine ⟨c, hcR, fun y hyR hcy x hxB ↦ ?_⟩
  have hyC : y ∉ C := fun hyC ↦ hcD (hCD (prec_antisymm (hc_ge_C y hyC) hcy ▸ hyC))
  exact (hstarC y hyC).elim (fun h ↦ h x (Or.inl hxB))
    fun h ↦ (hyC (prec_antisymm (h r (Or.inr rfl)) (s.r_min y hyR) ▸ hrC)).elim

private lemma exists_R_gt {f : pairFamily X → X} {l r : X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f) (s : Split f l r)
    (hR : ¬ Bornology.IsBounded s.R) {a : X} :
    ∃ c ∈ s.R, prec f a c ∧ a ≠ c := by
  have hI : Bornology.IsBounded {y : X | prec f r y ∧ prec f y a} := isBounded_prec_Icc hf r a
  have hne : (s.R \ {y : X | prec f r y ∧ prec f y a}).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h; exact hR (hI.subset h)
  obtain ⟨c, hcR, hcnot⟩ := hne
  have h := (not_prec_iff hf).mp fun hca ↦ hcnot ⟨s.r_min c hcR, hca⟩
  exact ⟨c, hcR, h.2, Ne.symm h.1⟩

private lemma exists_cR {f : pairFamily X → X} {l r : X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f) (s : Split f l r)
    (hR : ¬ Bornology.IsBounded s.R) (x : X) :
    ∃ c ∈ s.R, (∀ y ∈ s.R, prec f c y → prec f x y) ∧
      ∀ c' ∈ s.R, (∀ y ∈ s.R, prec f c' y → prec f x y) → prec f c c' := by
  obtain ⟨c₀, hc₀R, hc₀⟩ := exists_tail_R hf s hR (Bornology.isBounded_singleton (x := x))
  obtain ⟨c, ⟨hcR, hc⟩, hmin⟩ := (isRightWellOrdered_iff.mp s.R_rwo).2.2.2
    {c ∈ s.R | ∀ y ∈ s.R, prec f c y → prec f x y} (fun _ h ↦ h.1)
    ⟨c₀, hc₀R, fun y hyR hcy ↦ hc₀ y hyR hcy x rfl⟩
  exact ⟨c, hcR, hc, fun c' hc'R hc' ↦ hmin c' ⟨hc'R, hc'⟩⟩

private lemma exists_tail_L {f : pairFamily X → X} {l r : X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f) (s : Split f l r)
    (hL : ¬ Bornology.IsBounded s.L) {B : Set X} (hB : Bornology.IsBounded B) :
    ∃ d ∈ s.L, ∀ y ∈ s.L, prec f y d → ∀ x ∈ B, prec f y x := by
  have h := exists_tail_R (isSelector_revSelector hf) (s.ofRev (prec_revSelector_eq hf)) hL hB
  rw [prec_revSelector_eq hf] at h; exact h

private lemma exists_L_lt {f : pairFamily X → X} {l r : X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f) (s : Split f l r)
    (hL : ¬ Bornology.IsBounded s.L) {a : X} :
    ∃ d ∈ s.L, prec f d a ∧ d ≠ a := by
  have h := exists_R_gt (isSelector_revSelector hf) (s.ofRev (prec_revSelector_eq hf)) hL (a := a)
  rw [prec_revSelector_eq hf] at h
  obtain ⟨d, hd, hda, hne⟩ := h; exact ⟨d, hd, hda, Ne.symm hne⟩

private lemma exists_dL {f : pairFamily X → X} {l r : X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f) (s : Split f l r)
    (hL : ¬ Bornology.IsBounded s.L) (x : X) :
    ∃ d ∈ s.L, (∀ y ∈ s.L, prec f y d → prec f y x) ∧
      ∀ d' ∈ s.L, (∀ y ∈ s.L, prec f y d' → prec f y x) → prec f d' d := by
  have h := exists_cR (isSelector_revSelector hf) (s.ofRev (prec_revSelector_eq hf)) hL x
  rw [prec_revSelector_eq hf] at h; exact h

end ZornSplit

/-! ### 5. Fiber linear order on `X` from a projection `h : X → L ∪ R` -/

section FiberOrder

variable {X : Type*} [b : Bornology X]

@[instance_reducible]
private noncomputable def fiberLinearOrder {f : pairFamily X → X} {l r : X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f) (s : Split f l r)
    (h : X → X) (hmem : ∀ x : X, h x ∈ s.L ∪ s.R) : LinearOrder X := by
  classical
  let lt : X → X → Prop := fun x y ↦
    (h x ≠ h y ∧ prec f (h x) (h y)) ∨
    (h x = h y ∧ if h x ∈ s.R then WellOrderingRel x y else WellOrderingRel y x)
  have : IsStrictTotalOrder X lt :=
    { irrefl := fun x hx ↦ hx.elim (fun h ↦ h.1 rfl) fun ⟨_, hwo⟩ ↦ by
        split_ifs at hwo <;> exact irrefl x hwo
      trans := fun x y z hxy hyz ↦ by
        rcases hxy with ⟨hne1, hp1⟩ | ⟨heq1, hwo1⟩
        · rcases hyz with ⟨hne2, hp2⟩ | ⟨heq2, _⟩
          · exact Or.inl ⟨fun hxz ↦ hne1 (prec_antisymm hp1 (hxz ▸ hp2)),
              s.trans_union (hmem x) (hmem y) (hmem z) hp1 hp2⟩
          · exact Or.inl ⟨heq2 ▸ hne1, heq2 ▸ hp1⟩
        · rcases hyz with ⟨hne2, hp2⟩ | ⟨heq2, hwo2⟩
          · exact Or.inl ⟨heq1.symm ▸ hne2, heq1.symm ▸ hp2⟩
          · refine Or.inr ⟨heq1.trans heq2, ?_⟩
            rw [← heq1] at hwo2
            split_ifs at hwo1 hwo2 ⊢
            · exact _root_.trans hwo1 hwo2
            · exact _root_.trans hwo2 hwo1
      trichotomous := fun x y hxy hyx ↦ by
        by_contra hne
        by_cases heq : h x = h y
        · rcases trichotomous_of WellOrderingRel x y with hwo | hwo | hwo
          · by_cases hR : h x ∈ s.R
            · exact hxy (Or.inr ⟨heq, by simp [hR, hwo]⟩)
            · exact hyx (Or.inr ⟨heq.symm, by simp [heq ▸ hR, hwo]⟩)
          · exact hne hwo
          · by_cases hR : h x ∈ s.R
            · exact hyx (Or.inr ⟨heq.symm, by simp [heq ▸ hR, hwo]⟩)
            · exact hxy (Or.inr ⟨heq, by simp [hR, hwo]⟩)
        · exact (prec_total hf (h x) (h y)).elim (fun hp ↦ hxy (Or.inl ⟨heq, hp⟩))
            fun hp ↦ hyx (Or.inl ⟨Ne.symm heq, hp⟩) }
  exact linearOrderOfSTO lt

private lemma fiberLinearOrder_le_imp_prec {f : pairFamily X → X} {l r : X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f) (s : Split f l r)
    (h : X → X) (hmem : ∀ x : X, h x ∈ s.L ∪ s.R) {x y : X}
    (hle : @LE.le X (fiberLinearOrder hf s h hmem).toLE x y) : prec f (h x) (h y) := by
  let _ : LinearOrder X := fiberLinearOrder hf s h hmem
  rcases le_iff_lt_or_eq.mp hle with (⟨_, hp⟩ | ⟨heq, _⟩) | rfl
  · exact hp
  · exact heq ▸ prec_refl f (h x)
  · exact prec_refl f (h x)

private lemma fiberLinearOrder_lt {f : pairFamily X → X} {l r : X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f) (s : Split f l r)
    (h : X → X) (hmem : ∀ x : X, h x ∈ s.L ∪ s.R) (x y : X)
    (hne : h x ≠ h y) (hp : prec f (h x) (h y)) :
    @LT.lt X (fiberLinearOrder hf s h hmem).toLT x y :=
  Or.inl ⟨hne, hp⟩

private lemma fiberLinearOrder_rwo_R {f : pairFamily X → X} {l r : X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f) (s : Split f l r)
    (h : X → X) (hmem : ∀ x : X, h x ∈ s.L ∪ s.R) :
    @IsRightWellOrdered X (fun x y ↦ @LE.le X (fiberLinearOrder hf s h hmem).toLE x y)
      (h ⁻¹' s.R) := by
  let _ : LinearOrder X := fiberLinearOrder hf s h hmem
  refine isRightWellOrdered_of_linearOrder fun Y hY hneY ↦ ?_
  obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hc_min⟩ :=
    (isRightWellOrdered_iff.mp s.R_rwo).2.2.2 (h '' Y) (image_subset_iff.mpr hY) (hneY.image h)
  obtain ⟨m, hm, hmin⟩ := exists_wellOrdering_min (S := Y ∩ h ⁻¹' {h y₀}) ⟨y₀, hy₀, rfl⟩
  refine ⟨m, hm.1, fun y hy ↦ ?_⟩
  by_cases heq : h m = h y
  · exact if hmy : y = m then hmy ▸ le_rfl else le_of_lt (Or.inr ⟨heq, by
      have hmR : h m ∈ s.R := hY hm.1; simp [hmR, hmin y ⟨hy, heq.symm.trans hm.2⟩ hmy]⟩)
  · exact le_of_lt (fiberLinearOrder_lt hf s h hmem m y heq (hm.2.symm ▸ hc_min (h y) ⟨y, hy, rfl⟩))

private lemma fiberLinearOrder_isAntiordinalPlusOrdinal {f : pairFamily X → X} {l r : X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f) (s : Split f l r)
    (h : X → X) (hmem : ∀ x : X, h x ∈ s.L ∪ s.R) :
    @IsAntiordinalPlusOrdinal X (fiberLinearOrder hf s h hmem) := by
  let _ : LinearOrder X := fiberLinearOrder hf s h hmem
  rw [isAntiordinalPlusOrdinal_iff]
  refine ⟨h ⁻¹' s.L, h ⁻¹' s.R, ext fun x ↦ ⟨fun _ ↦ mem_univ x, fun _ ↦ hmem x⟩,
    s.disj.preimage h, fun x hx y hy ↦ fiberLinearOrder_lt hf s h hmem x y
      (fun heq ↦ disjoint_left.mp s.disj hx (heq ▸ hy)) (s.L_lt_R (h x) hx (h y) hy),
    ?_, fiberLinearOrder_rwo_R hf s h hmem⟩
  refine isLeftWellOrdered_of_linearOrder fun Y hY hneY ↦ ?_
  obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hd_max⟩ :=
    (isLeftWellOrdered_iff.mp s.L_lwo).2.2.2 (h '' Y) (image_subset_iff.mpr hY) (hneY.image h)
  obtain ⟨m, hm, hmin⟩ := exists_wellOrdering_min (S := Y ∩ h ⁻¹' {h y₀}) ⟨y₀, hy₀, rfl⟩
  refine ⟨m, hm.1, fun y hy ↦ ?_⟩
  by_cases heq : h y = h m
  · exact if hym : y = m then hym ▸ le_rfl else le_of_lt (Or.inr ⟨heq, by
      have hnotR : h y ∉ s.R := disjoint_left.mp s.disj (hY hy)
      simp [hnotR, hmin y ⟨hy, heq.trans hm.2⟩ hym]⟩)
  · exact le_of_lt (fiberLinearOrder_lt hf s h hmem y m heq (hm.2.symm ▸ hd_max (h y) ⟨y, hy, rfl⟩))

end FiberOrder

/-! ### 6. Unbounded Cases 1 and 2 -/

section UnboundedCases

variable {X : Type*} [b : Bornology X]

private lemma exists_linearOrder_case1 {f : pairFamily X → X} {l r : X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f) (s : Split f l r)
    (hL : ¬ Bornology.IsBounded s.L) (hR : ¬ Bornology.IsBounded s.R) :
    ∃ (inst : LinearOrder X),
      b = @intervalBornology X inst ∧ @IsAntiordinalPlusOrdinal X inst := by
  classical
  let cR : X → X := fun x ↦ Classical.choose (exists_cR hf s hR x)
  have hcR : ∀ x, cR x ∈ s.R ∧ (∀ y ∈ s.R, prec f (cR x) y → prec f x y) ∧
      ∀ c' ∈ s.R, (∀ y ∈ s.R, prec f c' y → prec f x y) → prec f (cR x) c' :=
    fun x ↦ Classical.choose_spec (exists_cR hf s hR x)
  let dL : X → X := fun x ↦ Classical.choose (exists_dL hf s hL x)
  have hdL : ∀ x, dL x ∈ s.L ∧ (∀ y ∈ s.L, prec f y (dL x) → prec f y x) ∧
      ∀ d' ∈ s.L, (∀ y ∈ s.L, prec f y d' → prec f y x) → prec f d' (dL x) :=
    fun x ↦ Classical.choose_spec (exists_dL hf s hL x)
  let h : X → X := fun x ↦ if x = r then r else if cR x = r then dL x else cR x
  have hmem : ∀ x, h x ∈ s.L ∪ s.R := fun x ↦ by
    dsimp only [h]
    by_cases hxr : x = r
    · simp only [hxr, ↓reduceIte]; exact Or.inr s.r_mem
    · by_cases hcr : cR x = r
      · simp only [hxr, hcr, ↓reduceIte]; exact Or.inl (hdL x).1
      · simp only [hxr, hcr, ↓reduceIte]; exact Or.inr (hcR x).1
  have h_on_R : ∀ x ∈ s.R, h x = x := fun x hxR ↦ by
    have hcx : cR x = x := prec_antisymm ((hcR x).2.2 x hxR fun _ _ h ↦ h)
      ((hcR x).2.1 (cR x) (hcR x).1 (prec_refl f (cR x)))
    dsimp only [h]; by_cases hxr : x = r <;> simp [hxr, hcx]
  have h_on_L : ∀ x ∈ s.L, h x = x := fun x hxL ↦ by
    have hxr : x ≠ r := fun heq ↦ disjoint_left.mp s.disj hxL (heq ▸ s.r_mem)
    have hcr : cR x = r := prec_antisymm
      ((hcR x).2.2 r s.r_mem fun y hyR _ ↦ s.L_lt_R x hxL y hyR) (s.r_min (cR x) (hcR x).1)
    have hdx : dL x = x := prec_antisymm
      ((hdL x).2.1 (dL x) (hdL x).1 (prec_refl f (dL x))) ((hdL x).2.2 x hxL fun _ _ h ↦ h)
    dsimp only [h]; simp [hxr, hcr, hdx]
  have hR_trans := (isRightWellOrdered_iff.mp s.R_rwo).2.2.1
  have hL_trans := (isLeftWellOrdered_iff.mp s.L_lwo).2.2.1
  have hpre_bdd : ∀ a ∈ s.L, ∀ c ∈ s.R,
      Bornology.IsBounded (h ⁻¹' {u ∈ s.L ∪ s.R | prec f a u ∧ prec f u c}) := by
    intro a haL c hcR_mem
    let I : Set X := {u ∈ s.L ∪ s.R | prec f a u ∧ prec f u c}
    have hI : Bornology.IsBounded I := (isBounded_prec_Icc hf a c).subset fun _ hu ↦ hu.2
    obtain ⟨C, hC, hIC, hstar⟩ := key_star hf hI
    refine hC.subset fun x hx ↦ ?_
    by_contra hxC
    have hxr : x ≠ r := fun heq ↦ hxC (hIC (heq ▸ ⟨Or.inr s.r_mem,
      s.L_lt_R a haL r s.r_mem, s.r_min c hcR_mem⟩))
    have haI : a ∈ I := ⟨Or.inl haL, prec_refl f a, s.L_lt_R a haL c hcR_mem⟩
    have hcI : c ∈ I := ⟨Or.inr hcR_mem, s.L_lt_R a haL c hcR_mem, prec_refl f c⟩
    rcases hstar x hxC with hge | hle
    · have hnot_xc : ¬ prec f x c := fun hxc' ↦
        hxC (hIC (prec_antisymm hxc' (hge c hcI) ▸ hcI))
      by_cases hcr : cR x = r
      · exact hnot_xc ((hcR x).2.1 c hcR_mem (hcr.symm ▸ s.r_min c hcR_mem))
      · have hhx : h x = cR x := by dsimp only [h]; simp [hxr, hcr]
        exact hnot_xc ((hcR x).2.1 c hcR_mem (hhx ▸ hx.2.2))
    · by_cases hcr : cR x = r
      · have hhx : h x = dL x := by dsimp only [h]; simp [hxr, hcr]
        exact hxC (hIC (prec_antisymm (hle a haI) ((hdL x).2.1 a haL (hhx ▸ hx.2.1)) ▸ haI))
      · have hhx : h x = cR x := by dsimp only [h]; simp [hxr, hcr]
        have hnot_all : ¬ ∀ y ∈ s.R, prec f r y → prec f x y := fun hall ↦
          hcr (prec_antisymm ((hcR x).2.2 r s.r_mem hall) (s.r_min (cR x) (hcR x).1))
        push Not at hnot_all
        obtain ⟨y, hyR, _, hnot_xy⟩ := hnot_all
        have hy_le_cr : prec f y (cR x) :=
          ((not_prec_iff hf).mp fun hcry ↦ hnot_xy ((hcR x).2.1 y hyR hcry)).2
        exact hnot_xy (hle y ⟨Or.inr hyR, s.L_lt_R a haL y hyR,
          hR_trans y hyR (cR x) (hcR x).1 c hcR_mem hy_le_cr (hhx ▸ hx.2.2)⟩)
  let inst := fiberLinearOrder hf s h hmem
  let _ : LinearOrder X := inst
  refine ⟨inst, Bornology.ext_iff_isBounded.mpr fun Y ↦ ?_,
    fiberLinearOrder_isAntiordinalPlusOrdinal hf s h hmem⟩
  rw [@isBounded_intervalBornology_iff X inst]
  refine ⟨fun hY ↦ ?_, fun hY ↦ ?_⟩
  · obtain ⟨b₀, hb₀R, hb₀⟩ := exists_tail_R hf s hR hY
    obtain ⟨c, hcR_mem, hb₀c, hne_c⟩ := exists_R_gt hf s hR (a := b₀)
    obtain ⟨a₀, ha₀L, ha₀⟩ := exists_tail_L hf s hL hY
    obtain ⟨a, haL, haa₀, hne_a⟩ := exists_L_lt hf s hL (a := a₀)
    refine Or.inr ⟨a, c, le_of_lt (fiberLinearOrder_lt hf s h hmem a c
      (by rw [h_on_L a haL, h_on_R c hcR_mem]
          exact fun heq ↦ disjoint_left.mp s.disj haL (heq ▸ hcR_mem))
      (by rw [h_on_L a haL, h_on_R c hcR_mem]; exact s.L_lt_R a haL c hcR_mem)),
      fun y hy ↦ ⟨?_, ?_⟩⟩
    · have hlt : a ≠ h y ∧ prec f a (h y) := by
        dsimp only [h]
        by_cases hyr : y = r
        · simp only [hyr, ↓reduceIte]
          exact ⟨fun heq ↦ disjoint_left.mp s.disj haL (heq ▸ s.r_mem), s.L_lt_R a haL r s.r_mem⟩
        · by_cases hcr : cR y = r
          · simp only [hyr, hcr, ↓reduceIte]
            have ha₀_le : prec f a₀ (dL y) :=
              (hdL y).2.2 a₀ ha₀L fun z hzL hza₀ ↦ ha₀ z hzL hza₀ y hy
            exact ⟨fun heq ↦ hne_a (prec_antisymm haa₀ (heq ▸ ha₀_le)),
              hL_trans a haL a₀ ha₀L (dL y) (hdL y).1 haa₀ ha₀_le⟩
          · simp only [hyr, hcr, ↓reduceIte]
            exact ⟨fun heq ↦ disjoint_left.mp s.disj haL (heq ▸ (hcR y).1),
              s.L_lt_R a haL (cR y) (hcR y).1⟩
      exact le_of_lt (fiberLinearOrder_lt hf s h hmem a y
        (by rw [h_on_L a haL]; exact hlt.1) (by rw [h_on_L a haL]; exact hlt.2))
    · have hlt : h y ≠ c ∧ prec f (h y) c := by
        dsimp only [h]
        by_cases hyr : y = r
        · simp only [hyr, ↓reduceIte]
          exact ⟨fun heq ↦ hne_c (prec_antisymm hb₀c (heq ▸ s.r_min b₀ hb₀R)), s.r_min c hcR_mem⟩
        · by_cases hcr : cR y = r
          · simp only [hyr, hcr, ↓reduceIte]
            exact ⟨fun heq ↦ disjoint_left.mp s.disj (hdL y).1 (heq ▸ hcR_mem),
              s.L_lt_R (dL y) (hdL y).1 c hcR_mem⟩
          · simp only [hyr, hcr, ↓reduceIte]
            have hcr_le : prec f (cR y) b₀ :=
              (hcR y).2.2 b₀ hb₀R fun z hzR hb₀z ↦ hb₀ z hzR hb₀z y hy
            exact ⟨fun heq ↦ hne_c (prec_antisymm hb₀c (heq ▸ hcr_le)),
              hR_trans (cR y) (hcR y).1 b₀ hb₀R c hcR_mem hcr_le hb₀c⟩
      exact le_of_lt (fiberLinearOrder_lt hf s h hmem y c
        (by rw [h_on_R c hcR_mem]; exact hlt.1) (by rw [h_on_R c hcR_mem]; exact hlt.2))
  · rcases hY with rfl | ⟨u, v, _, hsub⟩
    · exact Bornology.isBounded_empty
    · obtain ⟨a, haL, hau⟩ : ∃ a ∈ s.L, prec f a (h u) :=
        (hmem u).elim (fun huL ↦ ⟨h u, huL, prec_refl f (h u)⟩)
          fun huR ↦ ⟨l, s.l_mem, s.L_lt_R l s.l_mem (h u) huR⟩
      obtain ⟨c, hcR_mem, hvc⟩ : ∃ c ∈ s.R, prec f (h v) c :=
        (hmem v).elim (fun hvL ↦ ⟨r, s.r_mem, s.L_lt_R (h v) hvL r s.r_mem⟩)
          fun hvR ↦ ⟨h v, hvR, prec_refl f (h v)⟩
      exact (hpre_bdd a haL c hcR_mem).subset fun w hw ↦
        ⟨hmem w, s.trans_union (Or.inl haL) (hmem u) (hmem w) hau
            (fiberLinearOrder_le_imp_prec hf s h hmem (hsub hw).1),
          s.trans_union (hmem w) (hmem v) (Or.inr hcR_mem)
            (fiberLinearOrder_le_imp_prec hf s h hmem (hsub hw).2) hvc⟩

private lemma exists_linearOrder_case2 {f : pairFamily X → X} {l r : X}
    (hf : @IsSelector X (ofBornology X) (pairFamily X) f) (s : Split f l r)
    (hno_left : ∀ z ∉ s.L ∪ s.R, (∀ x ∈ s.L, prec f z x) → (∀ y ∈ s.R, prec f z y) → False)
    (hL : Bornology.IsBounded s.L) (hR : ¬ Bornology.IsBounded s.R) :
    ∃ (inst : LinearOrder X),
      b = @intervalBornology X inst ∧ @IsAntiordinalPlusOrdinal X inst := by
  classical
  let C₀ : Set X := {x : X | ∀ y ∈ s.R, prec f x y}
  have hC₀_bdd : Bornology.IsBounded C₀ := by
    obtain ⟨C, hC, hsub, hstar⟩ := key_star hf (hL.union (Bornology.isBounded_singleton (x := r)))
    refine hC.subset fun z hz ↦ ?_
    by_contra hzC
    have hzr : z ≠ r := fun h ↦ hzC (hsub (Or.inr h))
    have hzR : z ∉ s.R := fun h ↦ hzr (prec_antisymm (hz r s.r_mem) (s.r_min z h))
    exact (hstar z hzC).elim (fun h ↦ hzr (prec_antisymm (hz r s.r_mem) (h r (Or.inr rfl))))
      fun h ↦ hno_left z (fun hA ↦ hA.elim (fun hL' ↦ hzC (hsub (Or.inl hL'))) hzR)
        (fun x hxL ↦ h x (Or.inl hxL)) hz
  let h : X → X := fun x ↦ Classical.choose (exists_cR hf s hR x)
  have hh : ∀ x, h x ∈ s.R ∧ (∀ y ∈ s.R, prec f (h x) y → prec f x y) ∧
      ∀ c' ∈ s.R, (∀ y ∈ s.R, prec f c' y → prec f x y) → prec f (h x) c' :=
    fun x ↦ Classical.choose_spec (exists_cR hf s hR x)
  have hmem : ∀ x, h x ∈ s.L ∪ s.R := fun x ↦ Or.inr (hh x).1
  have h_on_R : ∀ x ∈ s.R, h x = x := fun x hxR ↦
    prec_antisymm ((hh x).2.2 x hxR fun _ _ h ↦ h) ((hh x).2.1 (h x) (hh x).1 (prec_refl f (h x)))
  have hR_trans := (isRightWellOrdered_iff.mp s.R_rwo).2.2.1
  have hpre_bdd : ∀ c ∈ s.R, Bornology.IsBounded (h ⁻¹' {u ∈ s.R | prec f r u ∧ prec f u c}) := by
    intro c hcR
    let I : Set X := {u ∈ s.R | prec f r u ∧ prec f u c}
    have hI : Bornology.IsBounded I := (isBounded_prec_Icc hf r c).subset fun _ hu ↦ hu.2
    obtain ⟨C, hC, hIC, hstar⟩ := key_star hf hI
    refine (hC.union hC₀_bdd).subset fun x hx ↦ ?_
    by_contra hxnot
    have hxC : x ∉ C := fun h ↦ hxnot (Or.inl h)
    have hhx_ne_r : h x ≠ r := fun hr ↦
      hxnot (Or.inr fun y hyR ↦ (hh x).2.1 y hyR (hr.symm ▸ s.r_min y hyR))
    have hcI : c ∈ I := ⟨hcR, s.r_min c hcR, prec_refl f c⟩
    rcases hstar x hxC with hge | hle
    · exact hxC (hIC (prec_antisymm ((hh x).2.1 c hcR hx.2.2) (hge c hcI) ▸ hcI))
    · have hnot_all : ¬ ∀ y ∈ s.R, prec f r y → prec f x y := fun hall ↦
        hhx_ne_r (prec_antisymm ((hh x).2.2 r s.r_mem hall) (s.r_min (h x) (hh x).1))
      push Not at hnot_all
      obtain ⟨y, hyR, _, hnot_xy⟩ := hnot_all
      have hy_le_hx : prec f y (h x) :=
        ((not_prec_iff hf).mp fun hxy ↦ hnot_xy ((hh x).2.1 y hyR hxy)).2
      exact hnot_xy (hle y ⟨hyR, s.r_min y hyR,
        hR_trans y hyR (h x) (hh x).1 c hcR hy_le_hx hx.2.2⟩)
  let inst := fiberLinearOrder hf s h hmem
  let _ : LinearOrder X := inst
  have hrwo := fiberLinearOrder_rwo_R hf s h hmem
  refine ⟨inst, Bornology.ext_iff_isBounded.mpr fun Y ↦ ?_,
    fiberLinearOrder_isAntiordinalPlusOrdinal hf s h hmem⟩
  rw [@isBounded_intervalBornology_iff X inst]
  refine ⟨fun hY ↦ ?_, fun hY ↦ ?_⟩
  · rcases Y.eq_empty_or_nonempty with rfl | hneY
    · exact Or.inl rfl
    · obtain ⟨a₀, ha₀Y, ha₀_min⟩ :=
        (isRightWellOrdered_iff.mp hrwo).2.2.2 Y (fun x _ ↦ (hh x).1) hneY
      obtain ⟨b₀, hb₀R, hb₀⟩ := exists_tail_R hf s hR hY
      obtain ⟨c, hcR, hb₀c, hne_c⟩ := exists_R_gt hf s hR (a := b₀)
      have hlt_c : ∀ y ∈ Y, y ≤ c := fun y hy ↦ by
        have hhy_le_b₀ : prec f (h y) b₀ :=
          (hh y).2.2 b₀ hb₀R fun z hzR hb₀z ↦ hb₀ z hzR hb₀z y hy
        exact le_of_lt (fiberLinearOrder_lt hf s h hmem y c
          (by rw [h_on_R c hcR]; exact fun heq ↦ hne_c (prec_antisymm hb₀c (heq ▸ hhy_le_b₀)))
          (by rw [h_on_R c hcR]; exact hR_trans (h y) (hh y).1 b₀ hb₀R c hcR hhy_le_b₀ hb₀c))
      exact Or.inr ⟨a₀, c, hlt_c a₀ ha₀Y, fun y hy ↦ ⟨ha₀_min y hy, hlt_c y hy⟩⟩
  · rcases hY with rfl | ⟨u, v, _, hsub⟩
    · exact Bornology.isBounded_empty
    · exact (hpre_bdd (h v) (hh v).1).subset fun w hw ↦
        ⟨(hh w).1, s.r_min (h w) (hh w).1, fiberLinearOrder_le_imp_prec hf s h hmem (hsub hw).2⟩

end UnboundedCases

/-! ### 7. Main theorems: Theorem 1, Corollary 2, and sharp repair -/

section MainTheorems

variable {X : Type*} [b : Bornology X]

/-- If the discrete coarse space of a bornology admits a 2-selector, then the bornology is the
interval bornology of a linear order that is the ordinal sum of an antiordinal and an ordinal. -/
theorem exists_linearOrder_isAntiordinalPlusOrdinal_of_hasSelector_pairFamily
    (h : @CoarseSpace.HasSelector X (CoarseSpace.ofBornology X) (CoarseSpace.pairFamily X)) :
    ∃ (inst : LinearOrder X),
      b = @intervalBornology X inst ∧ @IsAntiordinalPlusOrdinal X inst := by
  by_cases hU : Bornology.IsBounded (univ : Set X)
  · exact exists_linearOrder_bounded_case hU
  · obtain ⟨f, hf⟩ := h
    obtain ⟨x, _, y, _, hne_xy⟩ :=
      Set.not_subsingleton_iff.mp fun hsub ↦ hU hsub.finite.isBounded
    obtain ⟨l, r, hne_lr, hlr⟩ : ∃ l r : X, l ≠ r ∧ prec f l r :=
      (prec_total hf x y).elim (fun hxy ↦ ⟨x, y, hne_xy, hxy⟩)
        fun hyx ↦ ⟨y, x, Ne.symm hne_xy, hyx⟩
    obtain ⟨s, hmax⟩ := exists_maximal_split hne_lr hlr
    have hA_unbdd : ¬ Bornology.IsBounded (s.L ∪ s.R) := by
      intro hA
      obtain ⟨C, hC, hAC, hstar⟩ := key_star hf hA
      have hne : (Cᶜ : Set X).Nonempty := by
        by_contra h; rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h; exact hU (h ▸ hC)
      obtain ⟨z, hzC⟩ := hne
      have hzA : z ∉ s.L ∪ s.R := fun h ↦ hzC (hAC h)
      exact (hstar z hzC).elim
        (fun hge ↦ s.no_right_ext hmax hzA (fun x hx ↦ hge x (Or.inl hx))
          fun y hy ↦ hge y (Or.inr hy))
        fun hle ↦ s.no_left_ext hf hmax hzA (fun x hx ↦ hle x (Or.inl hx))
          fun y hy ↦ hle y (Or.inr hy)
    by_cases hL : Bornology.IsBounded s.L
    · exact exists_linearOrder_case2 hf s (fun z hz hzl hzr ↦ s.no_left_ext hf hmax hz hzl hzr)
        hL fun hR ↦ hA_unbdd (hL.union hR)
    · by_cases hR : Bornology.IsBounded s.R
      · let s' := s.ofRev (prec_revSelector_eq hf)
        obtain ⟨inst, hb, hanti⟩ := exists_linearOrder_case2 (isSelector_revSelector hf) s'
          (fun z hz hzl hzr ↦ s'.no_left_ext (isSelector_revSelector hf)
            (s.dual_maximal hf hmax) hz hzl hzr) hR hL
        exact ⟨dualLinearOrder inst, hb.trans (intervalBornology_dualLinearOrder inst).symm,
          isAntiordinalPlusOrdinal_dualLinearOrder hanti⟩
      · exact exists_linearOrder_case1 hf s hL hR

/-- If the discrete coarse space of a bornology admits a 2-selector, then the bornology has an
interval base. -/
theorem hasIntervalBase_of_hasSelector_pairFamily
    (h : @CoarseSpace.HasSelector X (CoarseSpace.ofBornology X) (CoarseSpace.pairFamily X)) :
    HasIntervalBase X :=
  let ⟨inst, hb, _⟩ := exists_linearOrder_isAntiordinalPlusOrdinal_of_hasSelector_pairFamily h
  (hasIntervalBase_def X).mpr ⟨inst, hb⟩

/-- If the discrete coarse space of a bornology admits a selector on nonempty bounded sets, then
the bornology is the interval bornology of a linear order that is the ordinal sum of an antiordinal
and an ordinal. -/
theorem corollary2_of_hasSelector_boundedFamily
    (h : @CoarseSpace.HasSelector X (CoarseSpace.ofBornology X)
      (@CoarseSpace.boundedFamily X (CoarseSpace.ofBornology X))) :
    ∃ (inst : LinearOrder X),
      b = @intervalBornology X inst ∧ @IsAntiordinalPlusOrdinal X inst :=
  exists_linearOrder_isAntiordinalPlusOrdinal_of_hasSelector_pairFamily
    (@hasSelector_pairFamily_of_hasSelector_boundedFamily X (CoarseSpace.ofBornology X) h)

/-- Theorem 1 `(i) ⇒ (iii)`: if the discrete coarse space of a bornology admits a selector on
nonempty bounded sets, then the bornology has an interval base. -/
theorem hasIntervalBase_of_hasSelector_boundedFamily
    (h : @CoarseSpace.HasSelector X (CoarseSpace.ofBornology X)
      (@CoarseSpace.boundedFamily X (CoarseSpace.ofBornology X))) :
    HasIntervalBase X :=
  hasIntervalBase_of_hasSelector_pairFamily
    (@hasSelector_pairFamily_of_hasSelector_boundedFamily X (CoarseSpace.ofBornology X) h)

private lemma hasSelector_of_exists_min (inst : LinearOrder X)
    (hb : b = @intervalBornology X inst) {ℱ : Set (Hyperballean X)}
    (hmin : ∀ A : ℱ, ∃ m ∈ (A.1 : Set X), ∀ y ∈ (A.1 : Set X), @LE.le X inst.toLE m y) :
    @CoarseSpace.HasSelector X (CoarseSpace.ofBornology X) ℱ := by
  let _ : LinearOrder X := inst
  let s : ℱ → X := fun A ↦ Classical.choose (hmin A)
  have hs_mem := fun A ↦ (Classical.choose_spec (hmin A)).1
  have hs_min := fun A ↦ (Classical.choose_spec (hmin A)).2
  refine ⟨s, isSelector_ofBornology_iff.mpr ⟨fun B hB ↦ ?_, hs_mem⟩⟩
  rw [hb, @isBounded_intervalBornology_iff X inst] at hB
  rcases hB with rfl | ⟨a, c, hac, hBsub⟩
  · refine ⟨∅, Bornology.isBounded_empty, fun A A' hAA' ↦ ?_⟩
    rw [mem_expRel_discreteEntourage_iff, sdiff_empty, sdiff_empty] at hAA'
    rw [Subtype.ext (Hyperballean.coe_injective hAA'.1), mem_discreteEntourage_iff]
    exact Or.inl rfl
  · refine ⟨Icc a c, hb.symm ▸ (@isBounded_intervalBornology_iff X inst).mpr
      (Or.inr ⟨a, c, hac, Subset.rfl⟩), fun A A' hAA' ↦ ?_⟩
    rw [mem_discreteEntourage_iff]
    by_cases hmem : s A ∈ Icc a c ∧ s A' ∈ Icc a c
    · exact Or.inr hmem
    · refine Or.inl ?_
      rw [mem_expRel_discreteEntourage_iff] at hAA'
      have hstep : ∀ P Q : ℱ, (P.1 : Set X) \ B = (Q.1 : Set X) \ B →
          (((P.1 : Set X) ∩ B).Nonempty ↔ ((Q.1 : Set X) ∩ B).Nonempty) →
          s P ∉ Icc a c → s P = s Q := by
        intro P Q hdiff hiff hnot
        have hsPQ : s P ∈ (Q.1 : Set X) :=
          (hdiff ▸ ⟨hs_mem P, fun h ↦ hnot (hBsub h)⟩ : s P ∈ (Q.1 : Set X) \ B).1
        have hQP : s Q ≤ s P := hs_min Q (s P) hsPQ
        rcases not_and_or.mp hnot with hlt_a | hgt_c
        · rw [not_le] at hlt_a
          have hsQ_notB : s Q ∉ B := fun h ↦
            not_lt_of_ge (hBsub h).1 (lt_of_le_of_lt hQP hlt_a)
          exact le_antisymm
            (hs_min P (s Q) (hdiff.symm ▸ ⟨hs_mem Q, hsQ_notB⟩ : s Q ∈ (P.1 : Set X) \ B).1) hQP
        · rw [not_le] at hgt_c
          have hPdisj : ¬ ((P.1 : Set X) ∩ B).Nonempty := fun ⟨u, huP, huB⟩ ↦
            not_lt_of_ge ((hs_min P u huP).trans (hBsub huB).2) hgt_c
          have hQdisj : ¬ ((Q.1 : Set X) ∩ B).Nonempty := fun h ↦ hPdisj (hiff.mpr h)
          have hPB : (P.1 : Set X) \ B = P.1 :=
            ext fun x ↦ ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun hxB ↦ hPdisj ⟨x, hx, hxB⟩⟩⟩
          have hQB : (Q.1 : Set X) \ B = Q.1 :=
            ext fun x ↦ ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun hxB ↦ hQdisj ⟨x, hx, hxB⟩⟩⟩
          have hEq : P = Q := Subtype.ext (Hyperballean.coe_injective (by rw [← hPB, ← hQB, hdiff]))
          rw [hEq]
      by_cases hA : s A ∈ Icc a c
      · exact (hstep A' A hAA'.1.symm hAA'.2.symm fun h ↦ hmem ⟨hA, h⟩).symm
      · exact hstep A A' hAA'.1 hAA'.2 hA

/-- If a bornology has an interval base, then its discrete coarse space admits a 2-selector. -/
theorem hasSelector_pairFamily_of_hasIntervalBase
    (h : HasIntervalBase X) :
    @CoarseSpace.HasSelector X (CoarseSpace.ofBornology X) (CoarseSpace.pairFamily X) := by
  obtain ⟨inst, hb⟩ := (hasIntervalBase_def X).mp h
  let _ : LinearOrder X := inst
  refine hasSelector_of_exists_min inst hb fun A ↦ ?_
  obtain ⟨x, y, _, hA⟩ := mem_pairFamily_iff_exists_ne.mp A.2
  refine ⟨min x y, ?_, fun z hz ↦ ?_⟩
  · rw [hA]
    exact (le_total x y).elim (fun hxy ↦ by rw [min_eq_left hxy]; exact mem_insert x {y})
      fun hyx ↦ by rw [min_eq_right hyx]; exact mem_insert_of_mem x rfl
  · rw [hA] at hz
    exact hz.elim (fun hzx ↦ hzx ▸ min_le_left x y)
      fun hzy ↦ (mem_singleton_iff.mp hzy) ▸ min_le_right x y

/-- A discrete coarse space admits a 2-selector if and only if its bornology has an interval
base. -/
theorem hasSelector_pairFamily_iff_hasIntervalBase :
    @CoarseSpace.HasSelector X (CoarseSpace.ofBornology X) (CoarseSpace.pairFamily X) ↔
      HasIntervalBase X :=
  ⟨hasIntervalBase_of_hasSelector_pairFamily, hasSelector_pairFamily_of_hasIntervalBase⟩

/-- If a bornology has a boundedly extremal interval base (every nonempty bounded set has a
least element, or every nonempty bounded set has a greatest element), then its discrete coarse
space admits a selector on all nonempty bounded sets. -/
theorem hasSelector_boundedFamily_of_hasBoundedExtrIntervalBase
    (h : HasBoundedExtrIntervalBase X) :
    @CoarseSpace.HasSelector X (CoarseSpace.ofBornology X)
      (@CoarseSpace.boundedFamily X (CoarseSpace.ofBornology X)) := by
  let _ : CoarseSpace X := ofBornology X
  obtain ⟨inst, hb, hextr⟩ := hasBoundedExtrIntervalBase_iff.mp h
  rcases hextr with hmin | hmax
  · exact hasSelector_of_exists_min inst hb fun A ↦
      hmin (A.1 : Set X) (isBounded_ofBornology_iff.mp (mem_boundedFamily_iff.mp A.2)) A.1.nonempty
  · exact hasSelector_of_exists_min (dualLinearOrder inst)
      (hb.trans (intervalBornology_dualLinearOrder inst).symm) fun A ↦
      hmax (A.1 : Set X) (isBounded_ofBornology_iff.mp (mem_boundedFamily_iff.mp A.2)) A.1.nonempty

end MainTheorems

end Papers.arxiv_2101_07199
