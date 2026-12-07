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
public import Mathlib.Order.Sum.Order
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Ordinal.Basic

import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Remark 4 and Refutation of Theorem 1 `(iii) ⇒ (i)` / `(ii) ⇒ (i)`

This module formalizes Remark 4 from Section 2 of Igor Protasov, *Selectors of discrete coarse
spaces* (`arXiv:2101.07199v3`), and proves under standard Lean axioms a refutation of Theorem 1
`(iii) ⇒ (i)` and `(ii) ⇒ (i)` as well as the explicit selector formula proposed on `ℤ`.

## Main declarations

- `Papers.arxiv_2101_07199.Remark4Space`,
  `Papers.arxiv_2101_07199.isAntiordinalPlusOrdinal_remark4Space`,
  `Papers.arxiv_2101_07199.remark4_not_hasLinearlyOrderedBase`,
  `Papers.arxiv_2101_07199.hasBoundedExtrIntervalBase_remark4Space`: Remark 4 (`ω* + ω₁`).
- `Papers.arxiv_2101_07199.Omega1`, `Papers.arxiv_2101_07199.Omega2`,
  `Papers.arxiv_2101_07199.CounterexampleSpace`: the ordinal sum `ω₁* + ω₂`.
- `Papers.arxiv_2101_07199.nonempty_counterexampleSpace`,
  `Papers.arxiv_2101_07199.not_isBounded_univ_counterexampleSpace`,
  `Papers.arxiv_2101_07199.hasIntervalBase_counterexampleSpace`,
  `Papers.arxiv_2101_07199.isAntiordinalPlusOrdinal_counterexampleSpace`,
  `Papers.arxiv_2101_07199.hasSelector_pairFamily_counterexampleSpace`: verification of all
  standing and local hypotheses of Theorem 1 on `CounterexampleSpace`.
- `Papers.arxiv_2101_07199.not_hasSelector_boundedFamily_counterexampleSpace`,
  `Papers.arxiv_2101_07199.theorem1_iii_imp_i_false`,
  `Papers.arxiv_2101_07199.theorem1_ii_imp_i_false`: refutation of Theorem 1 `(iii) ⇒ (i)` and
  `(ii) ⇒ (i)`.
- `Papers.arxiv_2101_07199.paperSelectorFormulaInt`,
  `Papers.arxiv_2101_07199.paperSelectorFormulaInt_isGreatest`,
  `Papers.arxiv_2101_07199.paperSelectorFormulaInt_isLeast`,
  `Papers.arxiv_2101_07199.paperSelectorFormulaInt_mem`,
  `Papers.arxiv_2101_07199.paperSelectorFormulaInt_not_isSelector`: disproof of the paper's
  explicit selector formula on `ℤ` with `intervalBornology ℤ`.

## Source correspondence

- `main.tex` (arXiv:2101.07199v3):
  - Remark 4 (`main.tex:378-388`): `Remark4Space`, `remark4_not_hasLinearlyOrderedBase`.
  - Theorem 1 (`main.tex:199-214, 322-340`): refuted implications `(iii) ⇒ (i)` and `(ii) ⇒ (i)`,
    and failure of macro-uniformity of the selector formula on `ℤ`.
-/

public section

open CoarseSpace Set Cardinal

namespace Papers.arxiv_2101_07199

/-! ### 0. Private ordinal, order-sum, and selector helpers -/

section Helpers

private noncomputable def toTypeZero {o : Ordinal.{0}} (ho : 0 < o) : o.ToType :=
  Ordinal.ToType.mk ⟨0, ho⟩

private lemma toTypeZero_le {o : Ordinal.{0}} (ho : 0 < o) (α : o.ToType) :
    toTypeZero ho ≤ α := by
  have h : (⟨0, ho⟩ : Set.Iio o) ≤ Ordinal.ToType.toOrd α :=
    Subtype.mk_le_mk.mpr zero_le
  simpa [toTypeZero] using (Ordinal.ToType.mk (o := o)).monotone h

private noncomputable def toTypeSucc {o : Ordinal.{0}} (ho : Order.IsSuccLimit o) (α : o.ToType) :
    o.ToType :=
  Ordinal.ToType.mk ⟨Order.succ (Ordinal.ToType.toOrd α).1, ho.succ_lt (Ordinal.ToType.toOrd α).2⟩

private lemma lt_toTypeSucc {o : Ordinal.{0}} (ho : Order.IsSuccLimit o) (α : o.ToType) :
    α < toTypeSucc ho α := by
  have h : (Ordinal.ToType.toOrd α).1 < Order.succ (Ordinal.ToType.toOrd α).1 := Order.lt_succ _
  simpa [toTypeSucc] using (Ordinal.ToType.mk (o := o)).strictMono
    (show Ordinal.ToType.toOrd α <
      ⟨Order.succ (Ordinal.ToType.toOrd α).1, ho.succ_lt (Ordinal.ToType.toOrd α).2⟩ from h)

private lemma exists_upper_bound_of_lt_cof {ι : Type} {o : Ordinal.{0}}
    (hcard : #ι < o.cof) (f : ι → o.ToType) :
    ∃ σ : o.ToType, ∀ i : ι, f i ≤ σ := by
  let g : ι → Ordinal.{0} := fun i ↦ (Ordinal.ToType.toOrd (f i)).1
  have hsup_lt : ⨆ i, g i < o :=
    Ordinal.iSup_lt_of_lt_cof hcard fun i ↦ (Ordinal.ToType.toOrd (f i)).2
  refine ⟨Ordinal.ToType.mk ⟨⨆ i, g i, hsup_lt⟩, fun i ↦ ?_⟩
  have hle : g i ≤ ⨆ j, g j := le_ciSup Ordinal.bddAbove_of_small i
  simpa [g] using (Ordinal.ToType.mk (o := o)).monotone
    (show Ordinal.ToType.toOrd (f i) ≤ ⟨⨆ j, g j, hsup_lt⟩ from hle)

private lemma exists_cofinal_fiber_of_lt_cof {ι : Type} {o : Ordinal.{0}}
    (ho : Order.IsSuccLimit o) (hcard : #ι < o.cof) (φ : o.ToType → ι) :
    ∃ c : ι, ∀ β : o.ToType, ∃ α : o.ToType, β < α ∧ φ α = c := by
  by_contra h
  push Not at h
  have hbound : ∀ c : ι, ∃ μ : o.ToType, ∀ α : o.ToType, φ α = c → α ≤ μ := fun c ↦
    let ⟨μ, hμ⟩ := h c
    ⟨μ, fun α hφα ↦ le_of_not_gt fun hlt ↦ hμ α hlt hφα⟩
  choose μ hμ using hbound
  obtain ⟨σ, hσ⟩ := exists_upper_bound_of_lt_cof hcard μ
  exact not_lt_of_ge ((hμ _ _ rfl).trans (hσ _)) (lt_toTypeSucc ho σ)

private lemma cof_omega_two : (Ordinal.omega 2 : Ordinal.{0}).cof = Cardinal.aleph 2 := by
  have h2 : (2 : Ordinal.{0}) = (1 : Ordinal.{0}) + 1 := by norm_num
  rw [h2, Cardinal.cof_omega_add_one]

private lemma sumLex_bounded_box {α β : Type*} [LinearOrder α] [LinearOrder β]
    (a₀ : α) (b₀ : β) {B : Set (αᵒᵈ ⊕ₗ β)}
    (hB : @Bornology.IsBounded (αᵒᵈ ⊕ₗ β) (intervalBornology (αᵒᵈ ⊕ₗ β)) B) :
    ∃ (a : α) (b : β), B ⊆ Icc (toLex (Sum.inl (OrderDual.toDual a))) (toLex (Sum.inr b)) := by
  have : Nonempty (αᵒᵈ ⊕ₗ β) := ⟨toLex (Sum.inl (OrderDual.toDual a₀))⟩
  obtain ⟨u, v, _, hsub⟩ := isBounded_intervalBornology_iff_nonempty.mp hB
  have hu : ∃ a : α, toLex (Sum.inl (OrderDual.toDual a)) ≤ u := by
    obtain ⟨u', rfl⟩ := toLex.surjective u
    rcases u' with a | b
    · exact ⟨OrderDual.ofDual a, le_rfl⟩
    · exact ⟨a₀, Sum.Lex.inl_le_inr _ _⟩
  have hv : ∃ b : β, v ≤ toLex (Sum.inr b) := by
    obtain ⟨v', rfl⟩ := toLex.surjective v
    rcases v' with a | b
    · exact ⟨b₀, Sum.Lex.inl_le_inr _ _⟩
    · exact ⟨b, le_rfl⟩
  obtain ⟨a, ha⟩ := hu; obtain ⟨b, hb⟩ := hv
  exact ⟨a, b, hsub.trans (Icc_subset_Icc ha hb)⟩

private lemma isAntiordinalPlusOrdinal_sumLex {α β : Type*}
    [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β] :
    IsAntiordinalPlusOrdinal (αᵒᵈ ⊕ₗ β) := by
  rw [isAntiordinalPlusOrdinal_iff]
  refine ⟨{x | ∃ a : α, x = toLex (Sum.inl (OrderDual.toDual a))},
    {x | ∃ b : β, x = toLex (Sum.inr b)}, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
    obtain ⟨x', rfl⟩ := toLex.surjective x
    rcases x' with a | b
    · exact Or.inl ⟨OrderDual.ofDual a, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  · rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h
  · rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩; exact Sum.Lex.inl_lt_inr _ _
  · rw [isLeftWellOrdered_iff]
    refine ⟨fun _ _ ↦ le_rfl, fun _ _ _ _ hxy hyx ↦ le_antisymm hxy hyx,
      fun _ _ _ _ _ _ hxy hyz ↦ hxy.trans hyz, fun Y hY hne ↦ ?_⟩
    let S : Set α := {a : α | toLex (Sum.inl (OrderDual.toDual a)) ∈ Y}
    have hSne : S.Nonempty := by obtain ⟨y, hy⟩ := hne; obtain ⟨a, rfl⟩ := hY hy; exact ⟨a, hy⟩
    let a₀ : α := WellFounded.min wellFounded_lt S hSne
    refine ⟨toLex (Sum.inl (OrderDual.toDual a₀)), WellFounded.min_mem wellFounded_lt S hSne,
      fun y hy ↦ ?_⟩
    obtain ⟨a, rfl⟩ := hY hy
    exact Sum.Lex.inl_le_inl_iff.mpr (not_lt.mp (WellFounded.not_lt_min wellFounded_lt S hy))
  · rw [isRightWellOrdered_iff]
    refine ⟨fun _ _ ↦ le_rfl, fun _ _ _ _ hxy hyx ↦ le_antisymm hxy hyx,
      fun _ _ _ _ _ _ hxy hyz ↦ hxy.trans hyz, fun Y hY hne ↦ ?_⟩
    let S : Set β := {b : β | toLex (Sum.inr b) ∈ Y}
    have hSne : S.Nonempty := by obtain ⟨y, hy⟩ := hne; obtain ⟨b, rfl⟩ := hY hy; exact ⟨b, hy⟩
    let b₀ : β := WellFounded.min wellFounded_lt S hSne
    refine ⟨toLex (Sum.inr b₀), WellFounded.min_mem wellFounded_lt S hSne, fun y hy ↦ ?_⟩
    obtain ⟨b, rfl⟩ := hY hy
    exact Sum.Lex.inr_le_inr_iff.mpr (not_lt.mp (WellFounded.not_lt_min wellFounded_lt S hy))

private lemma hasSelector_pairFamily_intervalBornology (X : Type*) [LinearOrder X] [Nonempty X] :
    @CoarseSpace.HasSelector X (@CoarseSpace.ofBornology X (intervalBornology X))
      (CoarseSpace.pairFamily X) := by
  let _ : Bornology X := intervalBornology X
  let _ : CoarseSpace X := CoarseSpace.ofBornology X
  have hex : ∀ A : pairFamily X, ∃ m ∈ (A.1 : Set X), ∀ z ∈ (A.1 : Set X), m ≤ z := by
    intro A
    obtain ⟨x, y, _, hxy⟩ := mem_pairFamily_iff_exists_ne.mp A.2
    refine ⟨min x y, ?_, fun z hz ↦ ?_⟩
    · rw [hxy]; rcases le_total x y with h | h
      · simp [min_eq_left h]
      · simp [min_eq_right h]
    · rw [hxy] at hz
      rcases mem_insert_iff.mp hz with hzx | hzy
      · rw [hzx]; exact min_le_left x y
      · rw [mem_singleton_iff.mp hzy]; exact min_le_right x y
  choose f hf_mem hf_min using hex
  refine ⟨f, isSelector_iff_forall_controlled.mpr ⟨fun E hE ↦ ?_, hf_mem⟩⟩
  obtain ⟨B, hB, hEB⟩ := isControlled_ofBornology_iff_discreteEntourage.mp hE
  obtain ⟨a, b, hab, hBIcc⟩ := isBounded_intervalBornology_iff_nonempty.mp hB
  rw [isControlled_ofBornology_iff_discreteEntourage]
  refine ⟨Icc a b, isBounded_intervalBornology_iff_nonempty.mpr ⟨a, b, hab, Subset.rfl⟩, ?_⟩
  rintro ⟨u, v⟩ ⟨⟨A, A'⟩, hAA', hEq⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  obtain ⟨hdiff, hiff⟩ := mem_expRel_discreteEntourage_iff.mp
    (expRel_mono (hEB.trans (discreteEntourage_mono hBIcc)) hAA')
  rw [mem_discreteEntourage_iff]
  have hle_of_notMem : ∀ {P Q : pairFamily X},
      (P.1 : Set X) \ Icc a b = (Q.1 : Set X) \ Icc a b →
      (((P.1 : Set X) ∩ Icc a b).Nonempty ↔ ((Q.1 : Set X) ∩ Icc a b).Nonempty) →
      f P ∉ Icc a b → f P = f Q := by
    intro P Q hd hi hnot
    have hQleP : f Q ≤ f P := hf_min Q (f P) ((Set.ext_iff.mp hd (f P)).mp ⟨hf_mem P, hnot⟩).1
    have hQnot : f Q ∉ Icc a b := by
      intro hQmem
      rcases not_and_or.mp hnot with ha | hb
      · exact ha (hQmem.1.trans hQleP)
      · obtain ⟨c, hcP, hcC⟩ := hi.mpr ⟨f Q, hf_mem Q, hQmem⟩
        exact hb ((hf_min P c hcP).trans hcC.2)
    exact le_antisymm (hf_min P (f Q) ((Set.ext_iff.mp hd.symm (f Q)).mp ⟨hf_mem Q, hQnot⟩).1)
      hQleP
  by_cases hA : f A ∈ Icc a b
  · by_cases hA' : f A' ∈ Icc a b
    · exact Or.inr ⟨hA, hA'⟩
    · exact Or.inl (hle_of_notMem hdiff.symm hiff.symm hA').symm
  · exact Or.inl (hle_of_notMem hdiff hiff hA)

end Helpers

/-! ### 1. Remark 4 (`ω* + ω₁`) -/

section Remark4

/-- The ordinal sum of the antiordinal of `ω` and the ordinal `ω₁`, used to exhibit an interval
bornology without a linearly ordered base. -/
abbrev Remark4Space : Type :=
  ℕᵒᵈ ⊕ₗ (Ordinal.omega 1 : Ordinal.{0}).ToType

private lemma omega1_pos : (0 : Ordinal.{0}) < Ordinal.omega 1 :=
  Ordinal.omega0_pos.trans_le (Ordinal.omega0_le_omega 1)

/-- `Remark4Space` is the ordinal sum of an antiordinal and an ordinal. -/
theorem isAntiordinalPlusOrdinal_remark4Space :
    IsAntiordinalPlusOrdinal Remark4Space :=
  isAntiordinalPlusOrdinal_sumLex

/-- The interval bornology of `Remark4Space` does not admit a base linearly ordered by
inclusion. -/
theorem remark4_not_hasLinearlyOrderedBase :
    ¬ @HasLinearlyOrderedBase Remark4Space (intervalBornology Remark4Space) := by
  let _ : Bornology Remark4Space := intervalBornology Remark4Space
  intro h
  obtain ⟨ℬ', hBase, hChain⟩ := (hasLinearlyOrderedBase_def Remark4Space).mp h
  let l : ℕ → Remark4Space := fun n ↦ toLex (Sum.inl (OrderDual.toDual n))
  let r : (Ordinal.omega 1 : Ordinal.{0}).ToType → Remark4Space := fun α ↦ toLex (Sum.inr α)
  have hchoose : ∀ α : (Ordinal.omega 1 : Ordinal.{0}).ToType,
      ∃ B ∈ ℬ', r α ∈ B ∧ ∃ n : ℕ, ∀ x ∈ B, l n ≤ x := by
    intro α
    obtain ⟨B, hBmem, hsub⟩ := hBase.exists_subset (Bornology.isBounded_singleton (x := r α))
    obtain ⟨n, _, hBIcc⟩ := sumLex_bounded_box 0 (toTypeZero omega1_pos) (hBase.isBounded hBmem)
    exact ⟨B, hBmem, hsub rfl, n, fun x hx ↦ (hBIcc hx).1⟩
  choose B hBmem hrB n hnB using hchoose
  have hcof : #ℕ < (Ordinal.omega 1 : Ordinal.{0}).cof := by
    rw [Cardinal.mk_nat, Cardinal.cof_omega_one]; exact Cardinal.aleph0_lt_aleph_one
  obtain ⟨m, hm⟩ := exists_cofinal_fiber_of_lt_cof (Cardinal.isSuccLimit_omega 1) hcof n
  obtain ⟨Bstar, hBstar_mem, hlm_in⟩ :=
    hBase.exists_subset (Bornology.isBounded_singleton (x := l (m + 1)))
  obtain ⟨_, βstar, hBstar_sub⟩ :=
    sumLex_bounded_box 0 (toTypeZero omega1_pos) (hBase.isBounded hBstar_mem)
  obtain ⟨α, hβ_lt, hnα⟩ := hm βstar
  rcases hChain.total (hBmem α) hBstar_mem with hsub | hsub
  · exact not_le_of_gt hβ_lt (Sum.Lex.inr_le_inr_iff.mp (hBstar_sub (hsub (hrB α))).2)
  · have hle : l (n α) ≤ l (m + 1) := hnB α (l (m + 1)) (hsub (hlm_in rfl))
    rw [hnα] at hle
    have hnat : m + 1 ≤ m := OrderDual.toDual_le_toDual.mp (Sum.Lex.inl_le_inl_iff.mp hle)
    omega

/-- Every nonempty bounded subset of `Remark4Space` has a least element, so its interval
bornology has a boundedly extremal interval base. -/
theorem hasBoundedExtrIntervalBase_remark4Space :
    @HasBoundedExtrIntervalBase Remark4Space (intervalBornology Remark4Space) := by
  let _ : Bornology Remark4Space := intervalBornology Remark4Space
  rw [hasBoundedExtrIntervalBase_iff]
  refine ⟨inferInstance, rfl, Or.inl fun Y hY hne ↦ ?_⟩
  obtain ⟨N, _, hYIcc⟩ := sumLex_bounded_box 0 (toTypeZero omega1_pos) hY
  let S : Set ℕ := {n : ℕ | toLex (Sum.inl (OrderDual.toDual n)) ∈ Y}
  by_cases hSne : S.Nonempty
  · have hS_le : ∀ n ∈ S, n ≤ N := fun n hn ↦
      OrderDual.toDual_le_toDual.mp (Sum.Lex.inl_le_inl_iff.mp (hYIcc hn).1)
    let D : Set ℕ := {d : ℕ | d ≤ N ∧ N - d ∈ S}
    have hDne : D.Nonempty := by
      obtain ⟨n, hn⟩ := hSne; have hle : n ≤ N := hS_le n hn
      exact ⟨N - n, Nat.sub_le N n, by simpa [Nat.sub_sub_self hle] using hn⟩
    classical
    let d₀ : ℕ := Nat.find hDne
    have hd₀ : d₀ ≤ N ∧ N - d₀ ∈ S := Nat.find_spec hDne
    refine ⟨toLex (Sum.inl (OrderDual.toDual (N - d₀))), hd₀.2, fun y hy ↦ ?_⟩
    obtain ⟨y', rfl⟩ := toLex.surjective y
    rcases y' with n | β
    · let k : ℕ := OrderDual.ofDual n
      have hk : k ∈ S := hy
      have hleN : k ≤ N := hS_le k hk
      have hd_le : d₀ ≤ N - k :=
        Nat.find_min' hDne ⟨Nat.sub_le N k, by simpa [Nat.sub_sub_self hleN] using hk⟩
      exact Sum.Lex.inl_le_inl_iff.mpr (show k ≤ N - d₀ by omega)
    · exact Sum.Lex.inl_le_inr _ _
  · let T : Set (Ordinal.omega 1 : Ordinal.{0}).ToType := {α | toLex (Sum.inr α) ∈ Y}
    have hTne : T.Nonempty := by
      obtain ⟨y, hy⟩ := hne; obtain ⟨y', rfl⟩ := toLex.surjective y
      rcases y' with n | α
      · exact (hSne ⟨OrderDual.ofDual n, hy⟩).elim
      · exact ⟨α, hy⟩
    let α₀ := WellFounded.min wellFounded_lt T hTne
    refine ⟨toLex (Sum.inr α₀), WellFounded.min_mem wellFounded_lt T hTne, fun y hy ↦ ?_⟩
    obtain ⟨y', rfl⟩ := toLex.surjective y
    rcases y' with n | α
    · exact (hSne ⟨OrderDual.ofDual n, hy⟩).elim
    · exact Sum.Lex.inr_le_inr_iff.mpr (not_lt.mp (WellFounded.not_lt_min wellFounded_lt T hy))

end Remark4

/-! ### 2. Counterexample `ω₁* + ω₂` and refutation of Theorem 1 `(iii) ⇒ (i)` / `(ii) ⇒ (i)` -/

section Counterexample

/-- The well-ordered type of ordinals below `ω₁`. -/
abbrev Omega1 : Type :=
  (Ordinal.omega 1 : Ordinal.{0}).ToType

/-- The well-ordered type of ordinals below `ω₂`. -/
abbrev Omega2 : Type :=
  (Ordinal.omega 2 : Ordinal.{0}).ToType

/-- The ordinal sum `ω₁* + ω₂`, refuting Theorem 1 `(iii) ⇒ (i)` and `(ii) ⇒ (i)`. -/
abbrev CounterexampleSpace : Type :=
  Omega1ᵒᵈ ⊕ₗ Omega2

private noncomputable abbrev csBorn : Bornology CounterexampleSpace :=
  intervalBornology CounterexampleSpace

private noncomputable abbrev csCoarse : CoarseSpace CounterexampleSpace :=
  @CoarseSpace.ofBornology CounterexampleSpace csBorn

private def leftPt (α : Omega1) : CounterexampleSpace :=
  toLex (Sum.inl (OrderDual.toDual α))

private def rightPt (β : Omega2) : CounterexampleSpace :=
  toLex (Sum.inr β)

private lemma omega2_pos : (0 : Ordinal.{0}) < Ordinal.omega 2 :=
  Ordinal.omega0_pos.trans_le (Ordinal.omega0_le_omega 2)

private noncomputable def zeroL : CounterexampleSpace :=
  leftPt (toTypeZero omega1_pos)

private noncomputable def zeroR : CounterexampleSpace :=
  rightPt (toTypeZero omega2_pos)

private lemma leftPt_le_leftPt_iff {α₁ α₂ : Omega1} :
    leftPt α₁ ≤ leftPt α₂ ↔ α₂ ≤ α₁ :=
  Sum.Lex.inl_le_inl_iff.trans OrderDual.toDual_le_toDual

private lemma rightPt_le_rightPt_iff {β₁ β₂ : Omega2} :
    rightPt β₁ ≤ rightPt β₂ ↔ β₁ ≤ β₂ :=
  Sum.Lex.inr_le_inr_iff

private lemma leftPt_le_rightPt (α : Omega1) (β : Omega2) : leftPt α ≤ rightPt β :=
  Sum.Lex.inl_le_inr _ _

private lemma leftPt_le_zeroL (α : Omega1) : leftPt α ≤ zeroL :=
  leftPt_le_leftPt_iff.mpr (toTypeZero_le omega1_pos α)

private lemma zeroR_le_rightPt (β : Omega2) : zeroR ≤ rightPt β :=
  rightPt_le_rightPt_iff.mpr (toTypeZero_le omega2_pos β)

private lemma leftPt_mem_box_iff {α γ : Omega1} {δ : Omega2} :
    leftPt α ∈ Icc (leftPt γ) (rightPt δ) ↔ α ≤ γ :=
  ⟨fun h ↦ leftPt_le_leftPt_iff.mp h.1,
   fun h ↦ ⟨leftPt_le_leftPt_iff.mpr h, leftPt_le_rightPt α δ⟩⟩

private lemma rightPt_mem_box_iff {γ : Omega1} {β δ : Omega2} :
    rightPt β ∈ Icc (leftPt γ) (rightPt δ) ↔ β ≤ δ :=
  ⟨fun h ↦ rightPt_le_rightPt_iff.mp h.2,
   fun h ↦ ⟨leftPt_le_rightPt γ β, rightPt_le_rightPt_iff.mpr h⟩⟩

/-- `CounterexampleSpace` is nonempty. -/
theorem nonempty_counterexampleSpace : Nonempty CounterexampleSpace :=
  ⟨zeroL⟩

/-- The interval bornology of `CounterexampleSpace` is unbounded (`univ` is not bounded). -/
theorem not_isBounded_univ_counterexampleSpace :
    ¬ @Bornology.IsBounded CounterexampleSpace (intervalBornology CounterexampleSpace)
      Set.univ := by
  intro h
  obtain ⟨_, δ, hsub⟩ := sumLex_bounded_box (toTypeZero omega1_pos) (toTypeZero omega2_pos) h
  have hle : rightPt (toTypeSucc (Cardinal.isSuccLimit_omega 2) δ) ≤ rightPt δ :=
    (hsub (mem_univ _)).2
  exact not_lt_of_ge (rightPt_le_rightPt_iff.mp hle)
    (lt_toTypeSucc (Cardinal.isSuccLimit_omega 2) δ)

/-- `CounterexampleSpace` equipped with `intervalBornology` has an interval base. -/
theorem hasIntervalBase_counterexampleSpace :
    @HasIntervalBase CounterexampleSpace (intervalBornology CounterexampleSpace) :=
  (@hasIntervalBase_def CounterexampleSpace (intervalBornology CounterexampleSpace)).mpr
    ⟨inferInstance, rfl⟩

/-- `CounterexampleSpace` is the ordinal sum of an antiordinal and an ordinal. -/
theorem isAntiordinalPlusOrdinal_counterexampleSpace :
    IsAntiordinalPlusOrdinal CounterexampleSpace :=
  isAntiordinalPlusOrdinal_sumLex

/-- The discrete coarse space on `CounterexampleSpace` admits a 2-selector. -/
theorem hasSelector_pairFamily_counterexampleSpace :
    @CoarseSpace.HasSelector CounterexampleSpace
      (@CoarseSpace.ofBornology CounterexampleSpace (intervalBornology CounterexampleSpace))
      (CoarseSpace.pairFamily CounterexampleSpace) := by
  have : Nonempty CounterexampleSpace := nonempty_counterexampleSpace
  exact hasSelector_pairFamily_intervalBornology CounterexampleSpace

private def mkBddIcc {a b : CounterexampleSpace} (hab : a ≤ b)
    (S : Set CounterexampleSpace) (hne : S.Nonempty) (hsub : S ⊆ Icc a b) :
    @boundedFamily CounterexampleSpace csCoarse :=
  ⟨⟨S, hne⟩, by
    let _ : Bornology CounterexampleSpace := csBorn
    exact isBounded_ofBornology_iff.mpr
      (isBounded_intervalBornology_iff.mpr (Or.inr ⟨a, b, hab, hsub⟩))⟩

private lemma selector_box_of_Icc
    {s : @boundedFamily CounterexampleSpace csCoarse → CounterexampleSpace}
    (hs : @IsSelector CounterexampleSpace csCoarse (@boundedFamily CounterexampleSpace csCoarse) s)
    {a b : CounterexampleSpace} (hab : a ≤ b) :
    ∃ (γ : Omega1) (δ : Omega2),
      Icc a b ⊆ Icc (leftPt γ) (rightPt δ) ∧
      ∀ Y Z : @boundedFamily CounterexampleSpace csCoarse,
        (Y.1, Z.1) ∈ expRel (discreteEntourage (Icc a b)) →
        s Y = s Z ∨
          (s Y ∈ Icc (leftPt γ) (rightPt δ) ∧ s Z ∈ Icc (leftPt γ) (rightPt δ)) := by
  let _ : Bornology CounterexampleSpace := csBorn
  let _ : CoarseSpace CounterexampleSpace := csCoarse
  have hB : Bornology.IsBounded (Icc a b) :=
    isBounded_intervalBornology_iff.mpr (Or.inr ⟨a, b, hab, Subset.rfl⟩)
  have hctrl := (isSelector_iff_forall_controlled.mp hs).1
    (isControlled_discreteEntourage_ofBornology hB)
  obtain ⟨C₀, hC₀, hsub⟩ := isControlled_ofBornology_iff_discreteEntourage.mp hctrl
  obtain ⟨γ, δ, hBC⟩ :=
    sumLex_bounded_box (toTypeZero omega1_pos) (toTypeZero omega2_pos) (hB.union hC₀)
  refine ⟨γ, δ, subset_union_left.trans hBC, fun Y Z hYZ ↦ ?_⟩
  rcases mem_discreteEntourage_iff.mp (hsub ⟨(Y, Z), hYZ, rfl⟩) with heq | ⟨hY, hZ⟩
  · exact Or.inl heq
  · exact Or.inr ⟨hBC (Or.inr hY), hBC (Or.inr hZ)⟩

private lemma tail_domination
    {s : @boundedFamily CounterexampleSpace csCoarse → CounterexampleSpace}
    (hs : @IsSelector CounterexampleSpace csCoarse (@boundedFamily CounterexampleSpace csCoarse) s)
    {o : Ordinal.{0}} (hlim : Order.IsSuccLimit o) (hcof : #ℕ < o.cof)
    (pt : o.ToType → CounterexampleSpace) (z : CounterexampleSpace)
    (a b : o.ToType → CounterexampleSpace) (hab : ∀ ξ, a ξ ≤ b ξ)
    (hpt_mem : ∀ ξ₁ ξ₂, pt ξ₁ ∈ Icc (a ξ₂) (b ξ₂) ↔ ξ₁ ≤ ξ₂)
    (hz_mem : ∀ ξ, z ∈ Icc (a ξ) (b ξ))
    (boundOf : Omega1 × Omega2 → o.ToType)
    (hpt_box : ∀ ξ γ δ, pt ξ ∈ Icc (leftPt γ) (rightPt δ) → ξ ≤ boundOf (γ, δ))
    (ξ₀ : o.ToType) :
    ∃ (T : Set CounterexampleSpace) (σ : o.ToType) (hTne : T.Nonempty)
      (hTsub : T ⊆ Icc (a σ) (b σ)),
      (∀ x ∈ T, ∃ ξ : o.ToType, ξ₀ < ξ ∧ x = pt ξ) ∧
      s (mkBddIcc (hab σ) (T ∪ {z}) (hTne.mono subset_union_left)
        (union_subset hTsub (singleton_subset_iff.mpr (hz_mem σ)))) = z := by
  let _ : Bornology CounterexampleSpace := csBorn
  let _ : CoarseSpace CounterexampleSpace := csCoarse
  choose γF δF hBF_sub hBF_sel using fun ξ : o.ToType ↦ selector_box_of_Icc hs (hab ξ)
  let seq : ℕ → o.ToType :=
    Nat.rec (toTypeSucc hlim ξ₀) fun _ prev ↦
      toTypeSucc hlim (max prev (boundOf (γF prev, δF prev)))
  have hseq_mono : StrictMono seq :=
    strictMono_nat_of_lt_succ fun n ↦ (le_max_left _ _).trans_lt (lt_toTypeSucc hlim _)
  obtain ⟨σ, hσ⟩ := exists_upper_bound_of_lt_cof hcof seq
  let A : Set CounterexampleSpace := Set.range (fun n ↦ pt (seq n))
  have hAsub : A ⊆ Icc (a σ) (b σ) := by
    rintro _ ⟨n, rfl⟩; exact (hpt_mem (seq n) σ).mpr (hσ n)
  let Ab := mkBddIcc (hab σ) A ⟨pt (seq 0), 0, rfl⟩ hAsub
  obtain ⟨k, hk⟩ : ∃ k, pt (seq k) = s Ab := hs.mem Ab
  let T : Set CounterexampleSpace := {x | ∃ m, k < m ∧ x = pt (seq m)}
  have hTne : T.Nonempty := ⟨pt (seq (k + 1)), k + 1, Nat.lt_succ_self k, rfl⟩
  have hTsub : T ⊆ Icc (a σ) (b σ) := fun _ ⟨m, _, hx⟩ ↦ hx ▸ hAsub ⟨m, rfl⟩
  let Tzb := mkBddIcc (hab σ) (T ∪ {z}) (hTne.mono subset_union_left)
    (union_subset hTsub (singleton_subset_iff.mpr (hz_mem σ)))
  refine ⟨T, σ, hTne, hTsub, fun _ ⟨m, _, hx⟩ ↦
    ⟨seq m, (lt_toTypeSucc hlim ξ₀).trans_le (hseq_mono.monotone (Nat.zero_le m)), hx⟩, ?_⟩
  have hrel : (Ab.1, Tzb.1) ∈ expRel (discreteEntourage (Icc (a (seq k)) (b (seq k)))) := by
    rw [mem_expRel_discreteEntourage_iff]
    refine ⟨?_, ⟨fun _ ↦ ⟨z, Or.inr rfl, hz_mem (seq k)⟩,
      fun _ ↦ ⟨pt (seq k), ⟨k, rfl⟩, (hpt_mem _ _).mpr le_rfl⟩⟩⟩
    ext x
    simp only [Ab, Tzb, mkBddIcc, Hyperballean.coe_mk, mem_sdiff, mem_union, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨m, rfl⟩, hnot⟩
      refine ⟨Or.inl ⟨m, ?_, rfl⟩, hnot⟩
      by_contra hle
      exact hnot ((hpt_mem _ _).mpr (hseq_mono.monotone (not_lt.mp hle)))
    · rintro ⟨⟨m, _, rfl⟩ | rfl, hnot⟩
      · exact ⟨⟨m, rfl⟩, hnot⟩
      · exact (hnot (hz_mem (seq k))).elim
  have hsTzb_in : s Tzb ∈ Icc (leftPt (γF (seq k))) (rightPt (δF (seq k))) := by
    rcases hBF_sel (seq k) Ab Tzb hrel with heq | ⟨_, h2⟩
    · rw [← heq, ← hk]; exact hBF_sub (seq k) ((hpt_mem _ _).mpr le_rfl)
    · exact h2
  rcases hs.mem Tzb with ⟨m, hkm, hm⟩ | hzero
  · rw [hm] at hsTzb_in
    have hlt : boundOf (γF (seq k), δF (seq k)) < seq m :=
      ((le_max_right _ _).trans_lt (lt_toTypeSucc hlim _)).trans_le (hseq_mono.monotone hkm)
    exact (not_lt_of_ge (hpt_box _ _ _ hsTzb_in) hlt).elim
  · exact hzero

/-- The discrete coarse space on `CounterexampleSpace` admits no coarse selector on
`boundedFamily`. -/
theorem not_hasSelector_boundedFamily_counterexampleSpace :
    ¬ @CoarseSpace.HasSelector CounterexampleSpace
      (@CoarseSpace.ofBornology CounterexampleSpace (intervalBornology CounterexampleSpace))
      (@CoarseSpace.boundedFamily CounterexampleSpace
        (@CoarseSpace.ofBornology CounterexampleSpace
          (intervalBornology CounterexampleSpace))) := by
  let _ : Bornology CounterexampleSpace := csBorn
  let _ : CoarseSpace CounterexampleSpace := csCoarse
  rintro ⟨s, hs⟩
  have hcof1 : #ℕ < (Ordinal.omega 1 : Ordinal.{0}).cof := by
    rw [Cardinal.mk_nat, Cardinal.cof_omega_one]; exact Cardinal.aleph0_lt_aleph_one
  have hcof2 : #ℕ < (Ordinal.omega 2 : Ordinal.{0}).cof := by
    rw [Cardinal.mk_nat, cof_omega_two]
    exact Cardinal.aleph0_lt_aleph_one.trans
      (Cardinal.aleph_lt_aleph.mpr (by norm_num : (1 : Ordinal.{0}) < 2))
  choose U τ hUne hUsub hUgt hsU using fun δ : Omega2 ↦
    tail_domination hs (Cardinal.isSuccLimit_omega 2) hcof2 rightPt zeroR (fun _ ↦ zeroR) rightPt
      zeroR_le_rightPt
      (fun _ _ ↦ ⟨fun h ↦ rightPt_le_rightPt_iff.mp h.2,
        fun h ↦ ⟨zeroR_le_rightPt _, rightPt_le_rightPt_iff.mpr h⟩⟩)
      (fun β ↦ ⟨le_rfl, zeroR_le_rightPt β⟩) Prod.snd (fun _ _ _ h ↦ rightPt_mem_box_iff.mp h) δ
  choose γB ηB hBsub hBsel using fun δ : Omega2 ↦
    selector_box_of_Icc hs (leftPt_le_rightPt (toTypeZero omega1_pos) (τ δ))
  have hcof12 : #Omega1 < (Ordinal.omega 2 : Ordinal.{0}).cof := by
    rw [Cardinal.mk_toType, Ordinal.card_omega, cof_omega_two]
    exact Cardinal.aleph_lt_aleph.mpr (by norm_num : (1 : Ordinal.{0}) < 2)
  obtain ⟨γstar, hγstar⟩ :=
    exists_cofinal_fiber_of_lt_cof (Cardinal.isSuccLimit_omega 2) hcof12 γB
  obtain ⟨T, σ, hTne, hTsub, hTgt, hsT⟩ :=
    tail_domination hs (Cardinal.isSuccLimit_omega 1) hcof1 leftPt zeroL leftPt (fun _ ↦ zeroL)
      leftPt_le_zeroL
      (fun _ _ ↦ ⟨fun h ↦ leftPt_le_leftPt_iff.mp h.1,
        fun h ↦ ⟨leftPt_le_leftPt_iff.mpr h, leftPt_le_zeroL _⟩⟩)
      (fun α ↦ ⟨leftPt_le_zeroL α, le_rfl⟩) Prod.fst (fun _ _ _ h ↦ leftPt_mem_box_iff.mp h) γstar
  obtain ⟨γ', δ', hBstar_sub, hBstar_sel⟩ :=
    selector_box_of_Icc hs (leftPt_le_rightPt σ (toTypeZero omega2_pos))
  obtain ⟨δ, hδ_gt, hγδ⟩ := hγstar δ'
  let TUb := mkBddIcc (leftPt_le_rightPt σ (τ δ)) (T ∪ U δ) (hTne.mono subset_union_left)
    (union_subset (hTsub.trans (Icc_subset_Icc_right (leftPt_le_rightPt _ _)))
      ((hUsub δ).trans (Icc_subset_Icc_left (leftPt_le_rightPt _ _))))
  let Tzb := mkBddIcc (leftPt_le_zeroL σ) (T ∪ {zeroL}) (hTne.mono subset_union_left)
    (union_subset hTsub (singleton_subset_iff.mpr ⟨leftPt_le_zeroL σ, le_rfl⟩))
  let Uzb := mkBddIcc (zeroR_le_rightPt (τ δ)) (U δ ∪ {zeroR}) ((hUne δ).mono subset_union_left)
    (union_subset (hUsub δ) (singleton_subset_iff.mpr ⟨le_rfl, zeroR_le_rightPt (τ δ)⟩))
  have hU_sub_B : U δ ⊆ Icc zeroL (rightPt (τ δ)) :=
    (hUsub δ).trans (Icc_subset_Icc_left (leftPt_le_rightPt _ _))
  have hrel1 : (Tzb.1, TUb.1) ∈ expRel (discreteEntourage (Icc zeroL (rightPt (τ δ)))) := by
    rw [mem_expRel_discreteEntourage_iff]
    refine ⟨?_, ⟨fun _ ↦ let ⟨u, hu⟩ := hUne δ; ⟨u, Or.inr hu, hU_sub_B hu⟩,
      fun _ ↦ ⟨zeroL, Or.inr rfl, le_rfl, leftPt_le_rightPt _ _⟩⟩⟩
    ext x
    simp only [Tzb, TUb, mkBddIcc, Hyperballean.coe_mk, mem_sdiff, mem_union, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hxT | rfl, hnot⟩
      · exact ⟨Or.inl hxT, hnot⟩
      · exact (hnot ⟨le_rfl, leftPt_le_rightPt _ _⟩).elim
    · rintro ⟨hxT | hxU, hnot⟩
      · exact ⟨Or.inl hxT, hnot⟩
      · exact (hnot (hU_sub_B hxU)).elim
  have hsTU_in_Cδ : s TUb ∈ Icc (leftPt (γB δ)) (rightPt (ηB δ)) := by
    rcases hBsel δ Tzb TUb hrel1 with heq | ⟨_, h2⟩
    · rw [← heq, hsT]; exact hBsub δ ⟨le_rfl, leftPt_le_rightPt _ _⟩
    · exact h2
  have hsTU_in_U : s TUb ∈ U δ := by
    rcases hs.mem TUb with hTmem | hUmem
    · obtain ⟨α, hα, heq⟩ := hTgt (s TUb) hTmem
      rw [heq, leftPt_mem_box_iff, hγδ] at hsTU_in_Cδ
      exact (not_lt_of_ge hsTU_in_Cδ hα).elim
    · exact hUmem
  have hT_sub_Bstar : T ⊆ Icc (leftPt σ) zeroR :=
    hTsub.trans (Icc_subset_Icc_right (leftPt_le_rightPt _ _))
  have hrel2 : (TUb.1, Uzb.1) ∈ expRel (discreteEntourage (Icc (leftPt σ) zeroR)) := by
    rw [mem_expRel_discreteEntourage_iff]
    refine ⟨?_, ⟨fun _ ↦ ⟨zeroR, Or.inr rfl, leftPt_le_rightPt _ _, le_rfl⟩,
      fun _ ↦ let ⟨t, ht⟩ := hTne; ⟨t, Or.inl ht, hT_sub_Bstar ht⟩⟩⟩
    ext x
    simp only [TUb, Uzb, mkBddIcc, Hyperballean.coe_mk, mem_sdiff, mem_union, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hxT | hxU, hnot⟩
      · exact (hnot (hT_sub_Bstar hxT)).elim
      · exact ⟨Or.inl hxU, hnot⟩
    · rintro ⟨hxU | rfl, hnot⟩
      · exact ⟨Or.inr hxU, hnot⟩
      · exact (hnot ⟨leftPt_le_rightPt _ _, le_rfl⟩).elim
  have hsTU_in_Cstar : s TUb ∈ Icc (leftPt γ') (rightPt δ') := by
    rcases hBstar_sel TUb Uzb hrel2 with heq | ⟨h1, _⟩
    · rw [heq, hsU δ]; exact hBstar_sub ⟨leftPt_le_rightPt _ _, le_rfl⟩
    · exact h1
  obtain ⟨β, hβ, heq⟩ := hUgt δ (s TUb) hsTU_in_U
  rw [heq, rightPt_mem_box_iff] at hsTU_in_Cstar
  exact not_lt_of_ge hsTU_in_Cstar (hδ_gt.trans hβ)

/-- Non-vacuity of the standing and local hypotheses of Theorem 1: `CounterexampleSpace` is a
nonempty type with an unbounded bornology whose discrete coarse space is connected and discrete,
whose bornology has an interval base (in fact `IsAntiordinalPlusOrdinal`), and which admits a
2-selector. -/
theorem counterexampleSpace_standing_hypotheses :
    Nonempty CounterexampleSpace ∧
    ¬ @Bornology.IsBounded CounterexampleSpace (intervalBornology CounterexampleSpace) Set.univ ∧
    @CoarseSpace.IsConnected CounterexampleSpace
      (@CoarseSpace.ofBornology CounterexampleSpace (intervalBornology CounterexampleSpace)) ∧
    @IsDiscreteCoarseSpace CounterexampleSpace
      (@CoarseSpace.ofBornology CounterexampleSpace (intervalBornology CounterexampleSpace)) ∧
    @HasIntervalBase CounterexampleSpace (intervalBornology CounterexampleSpace) ∧
    IsAntiordinalPlusOrdinal CounterexampleSpace ∧
    @CoarseSpace.HasSelector CounterexampleSpace
      (@CoarseSpace.ofBornology CounterexampleSpace (intervalBornology CounterexampleSpace))
      (CoarseSpace.pairFamily CounterexampleSpace) :=
  ⟨nonempty_counterexampleSpace, not_isBounded_univ_counterexampleSpace,
    @CoarseSpace.isConnected_ofBornology CounterexampleSpace
      (intervalBornology CounterexampleSpace),
    @instIsDiscreteCoarseSpaceOfBornology CounterexampleSpace
      (intervalBornology CounterexampleSpace),
    hasIntervalBase_counterexampleSpace, isAntiordinalPlusOrdinal_counterexampleSpace,
    hasSelector_pairFamily_counterexampleSpace⟩

/-- Refutation of the universal implication `(iii) ⇒ (i)` of Theorem 1: having an interval base
does not imply the existence of a coarse selector on `boundedFamily`. -/
theorem theorem1_iii_imp_i_false :
    ¬ (∀ (X : Type) [Bornology X], HasIntervalBase X →
      @CoarseSpace.HasSelector X (CoarseSpace.ofBornology X)
        (@CoarseSpace.boundedFamily X (CoarseSpace.ofBornology X))) := fun h ↦
  not_hasSelector_boundedFamily_counterexampleSpace
    (@h CounterexampleSpace (intervalBornology CounterexampleSpace)
      hasIntervalBase_counterexampleSpace)

/-- Refutation of the universal implication `(ii) ⇒ (i)` of Theorem 1: admitting a 2-selector on
`pairFamily` does not imply admitting a coarse selector on `boundedFamily`. -/
theorem theorem1_ii_imp_i_false :
    ¬ (∀ (X : Type) [Bornology X],
      @CoarseSpace.HasSelector X (CoarseSpace.ofBornology X) (CoarseSpace.pairFamily X) →
      @CoarseSpace.HasSelector X (CoarseSpace.ofBornology X)
        (@CoarseSpace.boundedFamily X (CoarseSpace.ofBornology X))) := fun h ↦
  not_hasSelector_boundedFamily_counterexampleSpace
    (@h CounterexampleSpace (intervalBornology CounterexampleSpace)
      hasSelector_pairFamily_counterexampleSpace)

end Counterexample

/-! ### 3. Disproof of the paper's explicit selector formula on `ℤ` -/

section PaperSelectorFormulaInt

private lemma int_exists_isGreatest {S : Set ℤ} (hne : S.Nonempty) {b : ℤ}
    (hb : ∀ x ∈ S, x ≤ b) : ∃ m : ℤ, IsGreatest S m := by
  let D : Set ℕ := {n : ℕ | b - (n : ℤ) ∈ S}
  have hDne : D.Nonempty := by
    obtain ⟨x, hx⟩ := hne; have hle := hb x hx
    exact ⟨(b - x).toNat, by
      change b - ((b - x).toNat : ℤ) ∈ S
      rwa [show b - ((b - x).toNat : ℤ) = x by omega]⟩
  classical
  let n₀ : ℕ := Nat.find hDne
  refine ⟨b - (n₀ : ℤ), Nat.find_spec hDne, fun x hx ↦ ?_⟩
  have hle := hb x hx
  have hmin : n₀ ≤ (b - x).toNat := Nat.find_min' hDne
    (by change b - ((b - x).toNat : ℤ) ∈ S; rwa [show b - ((b - x).toNat : ℤ) = x by omega])
  omega

private lemma int_exists_isLeast {S : Set ℤ} (hne : S.Nonempty) {a : ℤ}
    (ha : ∀ x ∈ S, a ≤ x) : ∃ m : ℤ, IsLeast S m := by
  let D : Set ℕ := {n : ℕ | a + (n : ℤ) ∈ S}
  have hDne : D.Nonempty := by
    obtain ⟨x, hx⟩ := hne; have hle := ha x hx
    exact ⟨(x - a).toNat, by
      change a + ((x - a).toNat : ℤ) ∈ S
      rwa [show a + ((x - a).toNat : ℤ) = x by omega]⟩
  classical
  let n₀ : ℕ := Nat.find hDne
  refine ⟨a + (n₀ : ℤ), Nat.find_spec hDne, fun x hx ↦ ?_⟩
  have hle := ha x hx
  have hmin : n₀ ≤ (x - a).toNat := Nat.find_min' hDne
    (by change a + ((x - a).toNat : ℤ) ∈ S; rwa [show a + ((x - a).toNat : ℤ) = x by omega])
  omega

private lemma int_right_nonempty
    (Y : @CoarseSpace.boundedFamily ℤ (@CoarseSpace.ofBornology ℤ (intervalBornology ℤ)))
    (hL : ¬ ((Y.1 : Set ℤ) ∩ {x : ℤ | x ≤ 0}).Nonempty) :
    ((Y.1 : Set ℤ) ∩ {x : ℤ | 1 ≤ x}).Nonempty := by
  obtain ⟨y, hy⟩ := Y.1.nonempty
  refine ⟨y, hy, ?_⟩
  by_contra hnot
  have hgt : ¬ (1 : ℤ) ≤ y := hnot
  exact hL ⟨y, hy, show y ≤ 0 by omega⟩

/-- The explicit selector candidate on `ℤ` with `intervalBornology ℤ` choosing the greatest
element of `Y ∩ {x : ℤ | x ≤ 0}` when nonempty and otherwise the least element of
`Y ∩ {x : ℤ | 1 ≤ x}`. -/
noncomputable def paperSelectorFormulaInt
    (Y : @CoarseSpace.boundedFamily ℤ (@CoarseSpace.ofBornology ℤ (intervalBornology ℤ))) : ℤ :=
  @dite ℤ ((Y.1 : Set ℤ) ∩ {x : ℤ | x ≤ 0}).Nonempty (Classical.propDecidable _)
    (fun hL ↦ Classical.choose (int_exists_isGreatest hL (b := 0) fun _ hx ↦ hx.2))
    (fun hL ↦ Classical.choose
      (int_exists_isLeast (int_right_nonempty Y hL) (a := 1) fun _ hx ↦ hx.2))

/-- When `Y ∩ {x : ℤ | x ≤ 0}` is nonempty, `paperSelectorFormulaInt Y` is its greatest
element. -/
theorem paperSelectorFormulaInt_isGreatest
    (Y : @CoarseSpace.boundedFamily ℤ (@CoarseSpace.ofBornology ℤ (intervalBornology ℤ)))
    (hL : ((Y.1 : Set ℤ) ∩ {x : ℤ | x ≤ 0}).Nonempty) :
    IsGreatest ((Y.1 : Set ℤ) ∩ {x : ℤ | x ≤ 0}) (paperSelectorFormulaInt Y) := by
  rw [paperSelectorFormulaInt, dite_eq_left_of_eq_true (eq_true hL)]
  exact Classical.choose_spec (int_exists_isGreatest hL (b := 0) fun _ hx ↦ hx.2)

/-- When `Y ∩ {x : ℤ | x ≤ 0}` is empty, `paperSelectorFormulaInt Y` is the least element of
`Y ∩ {x : ℤ | 1 ≤ x}`. -/
theorem paperSelectorFormulaInt_isLeast
    (Y : @CoarseSpace.boundedFamily ℤ (@CoarseSpace.ofBornology ℤ (intervalBornology ℤ)))
    (hL : ¬ ((Y.1 : Set ℤ) ∩ {x : ℤ | x ≤ 0}).Nonempty) :
    IsLeast ((Y.1 : Set ℤ) ∩ {x : ℤ | 1 ≤ x}) (paperSelectorFormulaInt Y) := by
  rw [paperSelectorFormulaInt, dite_eq_right_of_eq_false (eq_false hL)]
  exact Classical.choose_spec
    (int_exists_isLeast (int_right_nonempty Y hL) (a := 1) fun _ hx ↦ hx.2)

/-- `paperSelectorFormulaInt` always selects an element of its input set. -/
theorem paperSelectorFormulaInt_mem
    (Y : @CoarseSpace.boundedFamily ℤ (@CoarseSpace.ofBornology ℤ (intervalBornology ℤ))) :
    paperSelectorFormulaInt Y ∈ (Y.1 : Set ℤ) := by
  by_cases hL : ((Y.1 : Set ℤ) ∩ {x : ℤ | x ≤ 0}).Nonempty
  · exact (paperSelectorFormulaInt_isGreatest Y hL).1.1
  · exact (paperSelectorFormulaInt_isLeast Y hL).1.1

/-- `paperSelectorFormulaInt` is not macro-uniform, hence fails to be a coarse selector on `ℤ`
with `intervalBornology ℤ`. -/
theorem paperSelectorFormulaInt_not_isSelector :
    ¬ @CoarseSpace.IsSelector ℤ (@CoarseSpace.ofBornology ℤ (intervalBornology ℤ))
      (@CoarseSpace.boundedFamily ℤ (@CoarseSpace.ofBornology ℤ (intervalBornology ℤ)))
      paperSelectorFormulaInt := by
  let _ : Bornology ℤ := intervalBornology ℤ
  let _ : CoarseSpace ℤ := CoarseSpace.ofBornology ℤ
  intro hs
  have hB : @Bornology.IsBounded ℤ (intervalBornology ℤ) (Icc (-1 : ℤ) 1) :=
    isBounded_intervalBornology_iff.mpr (Or.inr ⟨-1, 1, by omega, Subset.rfl⟩)
  have hctrl := (isSelector_iff_forall_controlled.mp hs).1
    (isControlled_discreteEntourage_ofBornology hB)
  obtain ⟨C, hC, hsub⟩ := isControlled_ofBornology_iff_discreteEntourage.mp hctrl
  obtain ⟨a, b, _, hCIcc⟩ := isBounded_intervalBornology_iff_nonempty.mp hC
  let k : ℤ := min (-2) (a - 1)
  have hk_le : k ≤ -2 := min_le_left _ _
  have hk_lt_a : k < a := by have := min_le_right (-2 : ℤ) (a - 1); omega
  let Yk : @boundedFamily ℤ (CoarseSpace.ofBornology ℤ) :=
    ⟨⟨{k, -1}, insert_nonempty k {-1}⟩,
      isBounded_ofBornology_iff.mpr (isBounded_intervalBornology_iff.mpr
        (Or.inr ⟨k, -1, by omega, fun x hx ↦ by
          rcases hx with rfl | h
          · exact ⟨by omega, by omega⟩
          · rw [mem_singleton_iff.mp h]; exact ⟨by omega, by omega⟩⟩))⟩
  let Zk : @boundedFamily ℤ (CoarseSpace.ofBornology ℤ) :=
    ⟨⟨{k, 1}, insert_nonempty k {1}⟩,
      isBounded_ofBornology_iff.mpr (isBounded_intervalBornology_iff.mpr
        (Or.inr ⟨k, 1, by omega, fun x hx ↦ by
          rcases hx with rfl | h
          · exact ⟨by omega, by omega⟩
          · rw [mem_singleton_iff.mp h]; exact ⟨by omega, by omega⟩⟩))⟩
  have hrel : (Yk.1, Zk.1) ∈ expRel (discreteEntourage (Icc (-1 : ℤ) 1)) := by
    rw [mem_expRel_discreteEntourage_iff]
    refine ⟨?_, ⟨fun _ ↦ ⟨1, Or.inr rfl, by omega, by omega⟩,
      fun _ ↦ ⟨-1, Or.inr rfl, by omega, by omega⟩⟩⟩
    ext x
    simp only [Yk, Zk, Hyperballean.coe_mk, mem_sdiff, mem_insert_iff, mem_singleton_iff, mem_Icc]
    exact ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx.elim Or.inl fun h ↦ (hnot ⟨by omega, by omega⟩).elim, hnot⟩,
      fun ⟨hx, hnot⟩ ↦ ⟨hx.elim Or.inl fun h ↦ (hnot ⟨by omega, by omega⟩).elim, hnot⟩⟩
  have hsY : paperSelectorFormulaInt Yk = -1 := by
    have hL : ((Yk.1 : Set ℤ) ∩ {x : ℤ | x ≤ 0}).Nonempty :=
      ⟨-1, Or.inr rfl, by change (-1 : ℤ) ≤ 0; omega⟩
    have hg := paperSelectorFormulaInt_isGreatest Yk hL
    have hle1 : -1 ≤ paperSelectorFormulaInt Yk :=
      hg.2 ⟨Or.inr rfl, by change (-1 : ℤ) ≤ 0; omega⟩
    have hmemY : paperSelectorFormulaInt Yk ∈ ({k, -1} : Set ℤ) := hg.1.1
    simp only [mem_insert_iff, mem_singleton_iff] at hmemY
    rcases hmemY with h | h <;> omega
  have hsZ : paperSelectorFormulaInt Zk = k := by
    have hL : ((Zk.1 : Set ℤ) ∩ {x : ℤ | x ≤ 0}).Nonempty :=
      ⟨k, Or.inl rfl, by change k ≤ 0; omega⟩
    have hg := paperSelectorFormulaInt_isGreatest Zk hL
    have hmemZ : paperSelectorFormulaInt Zk ∈ ({k, 1} : Set ℤ) := hg.1.1
    have hle0 : paperSelectorFormulaInt Zk ≤ 0 := hg.1.2
    simp only [mem_insert_iff, mem_singleton_iff] at hmemZ
    rcases hmemZ with h | h <;> omega
  have hpair : (paperSelectorFormulaInt Yk, paperSelectorFormulaInt Zk) ∈ discreteEntourage C :=
    hsub ⟨(Yk, Zk), hrel, rfl⟩
  rw [hsY, hsZ, mem_discreteEntourage_iff] at hpair
  rcases hpair with heq | ⟨_, hkC⟩
  · omega
  · exact not_le_of_gt hk_lt_a (hCIcc hkC).1

end PaperSelectorFormulaInt

end Papers.arxiv_2101_07199
