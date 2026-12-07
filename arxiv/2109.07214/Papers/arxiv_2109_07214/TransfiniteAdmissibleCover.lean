/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Ordinal
public import Papers.arxiv_2109_07214.HomeoAdmissible
public import Papers.arxiv_2109_07214.HomeomorphTowerRec
public import Papers.arxiv_2109_07214.Negligible

import Mathlib.SetTheory.Ordinal.Arithmetic
import Papers.arxiv_2109_07214.IrreducibleReduction
import Papers.arxiv_2109_07214.NowhereDenseSupport

/-!
# Transfinite Admissible Filtration on Uncountable Cantor Cubes (Section 4)

For closed $\#A$-negligible subsets $P, K \subseteq (A \to \mathrm{Bool})$ with $\aleph_0 < \#A$
and a homeomorphism $f : P \simeqₜ K$, this module constructs a continuous well-ordered cover
$\{A(\alpha) : \alpha \in \omega(\#A)\}$ of $A$ by $f$-admissible subsets of cardinality $< \#A$
such that $A(0)$ and every successor increment $A(\alpha + 1) \setminus A(\alpha)$ are countably
infinite with nowhere-dense projections of both $P$ and $K$.

## Main declarations

- `Papers.arxiv_2109_07214.exists_transfinite_admissible_cover_bool`

## Source correspondence

- Specification file: `main.tex` (`arXiv:2109.07214v2`), Section 4
  (Proof of Theorem 4.1, case $\lambda = \tau > \aleph_0$, lines 431–438).

## Formalization Notes

None.
-/

public section

open TopologicalSpace Filter Function Set Cardinal Ordinal Topology

namespace Papers.arxiv_2109_07214

universe u

section TransfiniteAdmissibleCover

private lemma ord_succ_lt_of_uncountable {τ : Cardinal.{u}} (hunc : Cardinal.aleph0 < τ)
    (α : τ.ord.ToType) : α < Order.succ α := by
  have hsucc_lt : Order.succ (Ordinal.ToType.mk.symm α).1 < τ.ord :=
    (Cardinal.isSuccLimit_ord hunc.le).succ_lt (Ordinal.ToType.mk.symm α).2
  let β : τ.ord.ToType := Ordinal.ToType.mk ⟨Order.succ (Ordinal.ToType.mk.symm α).1, hsucc_lt⟩
  have hαβ : α < β := by
    rw [← Ordinal.ToType.mk.apply_symm_apply α]
    exact Ordinal.ToType.mk.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr (Order.lt_succ _))
  exact Order.lt_succ_of_not_isMax (not_isMax_of_lt hαβ)

private lemma ord_zero_le {τ : Cardinal.{u}} (hunc : Cardinal.aleph0 < τ) (α : τ.ord.ToType) :
    towerZeroIdx hunc ≤ α := by
  rw [← Ordinal.ToType.mk.apply_symm_apply α]
  exact Ordinal.ToType.mk.le_iff_le.mpr (Subtype.mk_le_mk.mpr bot_le)

private lemma ord_succ_eq_of_eq {τ : Cardinal.{u}} (hunc : Cardinal.aleph0 < τ)
    {γ β : τ.ord.ToType} (h : Order.succ γ = Order.succ β) : γ = β := by
  have hlt := ord_succ_lt_of_uncountable hunc
  rcases lt_trichotomy γ β with hlt' | heq | hgt
  · exfalso; exact not_lt_of_ge ((le_of_eq h.symm).trans (Order.succ_le_of_lt hlt')) (hlt β)
  · exact heq
  · exfalso; exact not_lt_of_ge ((le_of_eq h).trans (Order.succ_le_of_lt hgt)) (hlt γ)

private lemma exists_countable_infinite_sdiff_of_card_lt {A : Type u} {tau : Cardinal.{u}}
    (hgt : Cardinal.aleph0 < tau) (hA : #A = tau) {C : Set A} (hC : #C < tau) :
    ∃ D : Set A, D.Countable ∧ D.Infinite ∧ D ⊆ Cᶜ := by
  have hcompl_ge : tau ≤ #(Cᶜ : Set A) := by
    by_contra! hlt
    have hsum : #(Cᶜ : Set A) + #C < tau :=
      Cardinal.add_lt_of_lt hgt.le hlt hC
    have heq : #C + #(Cᶜ : Set A) = #A := Cardinal.mk_sum_compl C
    rw [add_comm, heq, hA] at hsum
    exact lt_irrefl tau hsum
  have hinf : Infinite ↥(Cᶜ : Set A) := Cardinal.infinite_iff.mpr (hgt.le.trans hcompl_ge)
  let emb : ℕ ↪ ↥(Cᶜ : Set A) := Infinite.natEmbedding ↥(Cᶜ : Set A)
  let D : Set A := Set.range (fun n : ℕ ↦ (emb n).1)
  refine ⟨D, Set.countable_range _, ?_, ?_⟩
  · have hinj : Function.Injective (fun n : ℕ ↦ (emb n).1) := fun _ _ h ↦
      emb.injective (Subtype.ext h)
    exact Set.infinite_range_of_injective hinj
  · rintro _ ⟨n, rfl⟩
    exact (emb n).2

private lemma card_Iio_ord_toType_lt {A : Type u}
    (α : (#A).ord.ToType) : #(Set.Iio α) < #A := by
  let e := (Ordinal.ToType.mk (o := (#A).ord)).symm
  have hinj : Function.Injective (fun p : ULift.{u + 1} (Set.Iio α) ↦
      (⟨(e p.down.1).1, e.strictMono p.down.2⟩ : Set.Iio (e α).1)) := fun _ _ h ↦
    ULift.ext (Subtype.ext (e.injective (Subtype.ext
      (congrArg (fun q : Set.Iio (e α).1 ↦ q.1) h))))
  have hlt : Ordinal.card (e α).1 < #A := Cardinal.lt_ord.mp (e α).2
  exact Cardinal.lift_lt.mp <| (Cardinal.mk_le_of_injective hinj).trans_lt <|
    (Ordinal.cardinalMk_Iio (e α).1).trans_lt <| Cardinal.lift_lt.mpr hlt

private lemma card_Iic_ord_toType_mul_aleph0_lt {A : Type u} (hunc : Cardinal.aleph0 < #A)
    (α : (#A).ord.ToType) : (#(Set.Iio α) + 1) * Cardinal.aleph0 < #A := by
  have hIio := card_Iio_ord_toType_lt α
  have hadd : #(Set.Iio α) + 1 < #A :=
    Cardinal.add_lt_of_lt hunc.le hIio (Cardinal.one_lt_aleph0.trans hunc)
  exact Cardinal.mul_lt_of_lt hunc.le hadd hunc

private lemma card_Iio_succ_eq {τ : Cardinal.{u}} (hunc : Cardinal.aleph0 < τ)
    {β α : τ.ord.ToType} (hβ : Order.succ β = α) :
    #(Set.Iio α) = #(Set.Iio β) + 1 := by
  have hlt : β < α := hβ ▸ ord_succ_lt_of_uncountable hunc β
  have heq : Set.Iio α = insert β (Set.Iio β) := by
    ext γ
    simp only [Set.mem_Iio, Set.mem_insert_iff]
    refine ⟨fun hγ ↦ ?_, fun hγ ↦ ?_⟩
    · have hle : γ ≤ β := Order.le_of_lt_succ (hβ.symm ▸ hγ)
      exact eq_or_lt_of_le hle
    · rcases hγ with rfl | hγβ
      · exact hlt
      · exact hγβ.trans hlt
  rw [heq, Cardinal.mk_insert (lt_irrefl β)]

private lemma aleph0_le_card_Iio_of_limit {τ : Cardinal.{u}} (hunc : Cardinal.aleph0 < τ)
    {α : τ.ord.ToType} (hlim : α ≠ towerZeroIdx hunc ∧ ∀ β, Order.succ β ≠ α) :
    Cardinal.aleph0 ≤ #(Set.Iio α) := by
  let seq : ℕ → Set.Iio α := Nat.rec
    ⟨towerZeroIdx hunc, lt_of_le_of_ne (ord_zero_le hunc α) hlim.1.symm⟩
    fun _ prev ↦ ⟨Order.succ prev.1,
      lt_of_le_of_ne (Order.succ_le_of_lt prev.2) (hlim.2 prev.1)⟩
  have hmono : StrictMono seq := strictMono_nat_of_lt_succ fun n ↦
    Subtype.mk_lt_mk.mpr (ord_succ_lt_of_uncountable hunc (seq n).1)
  have hinj : Function.Injective (fun n : ULift.{u} ℕ ↦ seq n.down) :=
    fun _ _ h ↦ ULift.ext (hmono.injective h)
  have hmk := Cardinal.mk_le_of_injective hinj
  simpa using hmk

private lemma exists_enlarge_step_bool {A : Type u}
    {P K : Set (A → Bool)} (hP : IsClosed P) (hK : IsClosed K) (f : P ≃ₜ K)
    (hunc : Cardinal.aleph0 < #A)
    (hP_neg : IsCardNegligible (#A) P) (hK_neg : IsCardNegligible (#A) K)
    (a_pick : A) {C : Set A} (hC_lt : #C < #A) (hC_adm : IsHomeoAdmissible f C) :
    ∃ B : Set A, C ⊆ B ∧ a_pick ∈ B ∧ (B \ C).Countable ∧ (B \ C).Infinite ∧
      #B < #A ∧ IsHomeoAdmissible f B ∧
      IsNowhereDense ((B \ C).domRestrict '' P) ∧ IsNowhereDense ((B \ C).domRestrict '' K) := by
  classical
  have _ : T2Space (A → Bool) := inferInstance
  have hC1_lt : #(insert a_pick C : Set A) < #A :=
    (Cardinal.mk_insert_le.trans (add_le_add le_rfl le_rfl)).trans_lt
      (Cardinal.add_lt_of_lt hunc.le hC_lt (Cardinal.one_lt_aleph0.trans hunc))
  obtain ⟨D, hD_cnt, hD_inf, hD_sub⟩ :=
    exists_countable_infinite_sdiff_of_card_lt hunc rfl hC1_lt
  obtain ⟨E, hE_cnt, hE_sub, hE_adm⟩ := exists_countable_isHomeoAdmissible_bool hP hK f
    (hD_cnt.insert a_pick)
  let C₁ : Set A := C ∪ E
  have hC₁_lt : #C₁ < #A := (Cardinal.mk_union_le _ _).trans_lt
    (Cardinal.add_lt_of_lt hunc.le hC_lt
      ((Cardinal.le_aleph0_iff_set_countable.mpr hE_cnt).trans_lt hunc))
  have hC₁_adm : IsHomeoAdmissible f C₁ := by
    have hCE_eq : C₁ = ⋃ b : Bool, if b then C else E := by
      ext a
      simp only [C₁, Set.mem_union, Set.mem_iUnion]
      exact ⟨fun h ↦ h.elim (fun hc ↦ ⟨true, hc⟩) (fun he ↦ ⟨false, he⟩),
        fun ⟨b, hb⟩ ↦ by cases b <;> simp_all⟩
    rw [hCE_eq]
    exact isHomeoAdmissible_iUnion hP hK fun b ↦ by cases b <;> assumption
  obtain ⟨B, hC₁B, hBC₁_cnt, hB_adm, hndP₁, hndK₁⟩ :=
    exists_countable_diff_both_nowhereDense_isHomeoAdmissible_bool hP hK f hunc hP_neg hK_neg
      hC₁_lt hC₁_adm
  have hCB : C ⊆ B := Set.subset_union_left.trans hC₁B
  have haB : a_pick ∈ B := hC₁B (Or.inr (hE_sub (Set.mem_insert a_pick D)))
  have hBC_diff : B \ C ⊆ (B \ C₁) ∪ E := fun a ⟨haB', haC⟩ ↦ by
    by_cases haE : a ∈ E
    · exact Or.inr haE
    · exact Or.inl ⟨haB', fun h ↦ h.elim haC haE⟩
  have hBC_cnt : (B \ C).Countable := (hBC₁_cnt.union hE_cnt).mono hBC_diff
  have hD_sub_BC : D ⊆ B \ C := fun d hd ↦
    ⟨hC₁B (Or.inr (hE_sub (Set.mem_insert_of_mem a_pick hd))),
      fun hdC ↦ hD_sub hd (Or.inr hdC : d ∈ insert a_pick C)⟩
  have hBC_inf : (B \ C).Infinite := hD_inf.mono hD_sub_BC
  have hB_lt : #B < #A := by
    have hBun : B ⊆ C ∪ (B \ C) := fun a ha ↦ by
      by_cases hc : a ∈ C
      · exact Or.inl hc
      · exact Or.inr ⟨ha, hc⟩
    exact (Cardinal.mk_le_mk_of_subset hBun).trans_lt ((Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt hunc.le hC_lt
        ((Cardinal.le_aleph0_iff_set_countable.mpr hBC_cnt).trans_lt hunc)))
  have hndP : IsNowhereDense ((B \ C).domRestrict '' P) :=
    isNowhereDense_image_domRestrict_of_subset hP
      (Set.sdiff_subset_sdiff_right Set.subset_union_left) hndP₁
  have hndK : IsNowhereDense ((B \ C).domRestrict '' K) :=
    isNowhereDense_image_domRestrict_of_subset hK
      (Set.sdiff_subset_sdiff_right Set.subset_union_left) hndK₁
  exact ⟨B, hCB, haB, hBC_cnt, hBC_inf, hB_lt, hB_adm, hndP, hndK⟩

/-- Transfinite $f$-admissible filtration of an uncountable index type $A$ ($\#A > \aleph_0$)
supporting both nowhere-dense base projections on $A(0)$ and countably infinite nowhere-dense
increments $A(\alpha + 1) \setminus A(\alpha)$. -/
theorem exists_transfinite_admissible_cover_bool {A : Type u}
    {P K : Set (A → Bool)} (hP : IsClosed P) (hK : IsClosed K) (f : P ≃ₜ K)
    (hunc : Cardinal.aleph0 < #A)
    (hP_neg : IsCardNegligible (#A) P) (hK_neg : IsCardNegligible (#A) K) :
    ∃ A_seq : (#A).ord.ToType → Set A,
      (⋃ α, A_seq α) = Set.univ ∧
      Monotone A_seq ∧
      (∀ α, #(A_seq α) < #A) ∧
      (∀ α, IsHomeoAdmissible f (A_seq α)) ∧
      (A_seq (towerZeroIdx hunc)).Countable ∧
      (A_seq (towerZeroIdx hunc)).Infinite ∧
      IsNowhereDense ((A_seq (towerZeroIdx hunc)).domRestrict '' P) ∧
      IsNowhereDense ((A_seq (towerZeroIdx hunc)).domRestrict '' K) ∧
      (∀ α, (A_seq (Order.succ α) \ A_seq α).Countable ∧
        (A_seq (Order.succ α) \ A_seq α).Infinite ∧
        IsNowhereDense ((A_seq (Order.succ α) \ A_seq α).domRestrict '' P) ∧
        IsNowhereDense ((A_seq (Order.succ α) \ A_seq α).domRestrict '' K)) ∧
      (∀ α, (α ≠ towerZeroIdx hunc ∧ ∀ β, Order.succ β ≠ α) →
        A_seq α = ⋃ γ : Set.Iio α, A_seq γ.1) := by
  classical
  let τ : Cardinal.{u} := #A
  let I : Type u := τ.ord.ToType
  have hI : #I = #A := Cardinal.mk_ord_toType τ
  obtain ⟨eAI⟩ := Cardinal.eq.mp hI.symm
  obtain ⟨CP, hCP_cnt, hCP_nd⟩ :=
    exists_countable_isNowhereDense_image_domRestrict_bool hP (hP_neg.isNowhereDense_of_isClosed hP)
  obtain ⟨CK, hCK_cnt, hCK_nd⟩ :=
    exists_countable_isNowhereDense_image_domRestrict_bool hK (hK_neg.isNowhereDense_of_isClosed hK)
  obtain ⟨D₀, hD₀_cnt, hD₀_inf, -⟩ :=
    exists_countable_infinite_sdiff_of_card_lt hunc rfl
      ((Cardinal.le_aleph0_iff_set_countable.mpr (hCP_cnt.union hCK_cnt)).trans_lt hunc)
  obtain ⟨A₀, hA₀_cnt, hA₀_sub, hA₀_adm⟩ :=
    exists_countable_isHomeoAdmissible_bool hP hK f ((hCP_cnt.union hCK_cnt).union hD₀_cnt)
  have hA₀_inf : A₀.Infinite := hD₀_inf.mono (Set.subset_union_right.trans hA₀_sub)
  have hA₀_ndP : IsNowhereDense (A₀.domRestrict '' P) :=
    hCP_nd A₀ (Set.subset_union_left.trans (Set.subset_union_left.trans hA₀_sub))
  have hA₀_ndK : IsNowhereDense (A₀.domRestrict '' K) :=
    hCK_nd A₀ (Set.subset_union_right.trans (Set.subset_union_left.trans hA₀_sub))
  let α₀ : I := towerZeroIdx hunc
  let Inv (α : I) (S : Set A) : Prop :=
    #S ≤ (#(Set.Iio α) + 1) * Cardinal.aleph0 ∧ IsHomeoAdmissible f S
  have hInv_lt : ∀ {α : I} {S : Set A}, Inv α S → #S < #A := fun h ↦
    h.1.trans_lt (card_Iic_ord_toType_mul_aleph0_lt hunc _)
  let Node (α : I) := {S : Set A // Inv α S}
  have hA₀_card : #A₀ ≤ (#(Set.Iio α₀) + 1) * Cardinal.aleph0 :=
    (Cardinal.le_aleph0_iff_set_countable.mpr hA₀_cnt).trans
      (le_mul_of_one_le_left zero_le (le_add_of_nonneg_left zero_le))
  let succInv (β α : I) (hβ : Order.succ β = α) (prev : Node β) : Node α :=
    let ex := exists_enlarge_step_bool hP hK f hunc hP_neg hK_neg
      (eAI.symm β) (hInv_lt prev.2) prev.2.2
    let B_set : Set A := ex.choose
    ⟨B_set, by
      have hBC_cnt : (B_set \ prev.1).Countable := ex.choose_spec.2.2.1
      have hBun : B_set ⊆ prev.1 ∪ (B_set \ prev.1) := fun a ha ↦
        by_cases (fun h : a ∈ prev.1 ↦ Or.inl h) (fun h ↦ Or.inr ⟨ha, h⟩)
      have hdiff_le : #(B_set \ prev.1 : Set A) ≤ Cardinal.aleph0 :=
        Cardinal.le_aleph0_iff_set_countable.mpr hBC_cnt
      calc #B_set ≤ #(prev.1 ∪ (B_set \ prev.1) : Set A) := Cardinal.mk_le_mk_of_subset hBun
        _ ≤ #(prev.1 : Set A) + #(B_set \ prev.1 : Set A) := Cardinal.mk_union_le _ _
        _ ≤ (#(Set.Iio β) + 1) * Cardinal.aleph0 + Cardinal.aleph0 :=
            add_le_add prev.2.1 hdiff_le
        _ = ((#(Set.Iio β) + 1) + 1) * Cardinal.aleph0 := by simp [add_mul]
        _ ≤ (#(Set.Iio α) + 1) * Cardinal.aleph0 :=
            mul_le_mul_of_nonneg_right
              (add_le_add (card_Iio_succ_eq hunc hβ).ge le_rfl) zero_le,
      ex.choose_spec.2.2.2.2.2.1⟩
  let limInv (α : I) (hlim : α ≠ α₀ ∧ ∀ β, Order.succ β ≠ α)
      (rec : ∀ γ : I, γ < α → Node γ) : Node α :=
    let U : Set A := ⋃ γ : Set.Iio α, (rec γ.1 γ.2).1
    have hU_card : #U ≤ (#(Set.Iio α) + 1) * Cardinal.aleph0 := by
      have hinf : Cardinal.aleph0 ≤ #(Set.Iio α) := aleph0_le_card_Iio_of_limit hunc hlim
      have hadd1 : #(Set.Iio α) + 1 = #(Set.Iio α) :=
        Cardinal.add_eq_left hinf (Cardinal.one_le_aleph0.trans hinf)
      calc #U ≤ Cardinal.sum fun γ : Set.Iio α ↦ #(rec γ.1 γ.2).1 :=
            Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum fun _ : Set.Iio α ↦ (#(Set.Iio α) + 1) * Cardinal.aleph0 := by
            refine Cardinal.sum_le_sum _ _ fun γ ↦ ?_
            refine (rec γ.1 γ.2).2.1.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
            refine add_le_add (Cardinal.mk_le_mk_of_subset fun δ hδ ↦ ?_) le_rfl
            exact Set.mem_Iio.mpr ((Set.mem_Iio.mp hδ).trans (Set.mem_Iio.mp γ.2))
        _ = #(Set.Iio α) * ((#(Set.Iio α) + 1) * Cardinal.aleph0) := Cardinal.sum_const' _ _
        _ = (#(Set.Iio α) * #(Set.Iio α)) * Cardinal.aleph0 := by rw [hadd1, mul_assoc]
        _ = #(Set.Iio α) * Cardinal.aleph0 := by rw [Cardinal.mul_eq_self hinf]
        _ ≤ (#(Set.Iio α) + 1) * Cardinal.aleph0 :=
            mul_le_mul_of_nonneg_right le_self_add zero_le
    have hU_adm : IsHomeoAdmissible f U :=
      isHomeoAdmissible_iUnion hP hK fun γ ↦ (rec γ.1 γ.2).2.2
    ⟨U, hU_card, hU_adm⟩
  let step : ∀ α : I, (∀ γ : I, γ < α → Node γ) → Node α := fun α rec ↦
    if h0 : α = α₀ then
      ⟨A₀, h0 ▸ hA₀_card, hA₀_adm⟩
    else if hsucc : ∃ β : I, Order.succ β = α then
      have hlt : hsucc.choose < α := by
        have h1 := ord_succ_lt_of_uncountable hunc hsucc.choose
        rwa [hsucc.choose_spec] at h1
      succInv hsucc.choose α hsucc.choose_spec (rec hsucc.choose hlt)
    else
      limInv α ⟨h0, fun β hβ ↦ hsucc ⟨β, hβ⟩⟩ rec
  let nodes : ∀ α : I, Node α := wellFounded_lt.fix step
  let A_seq : I → Set A := fun α ↦ (nodes α).1
  have hnodes_zero : A_seq α₀ = A₀ := by
    have hfix : nodes α₀ = step α₀ fun γ _ ↦ nodes γ := WellFounded.fix_eq wellFounded_lt step α₀
    exact congrArg Subtype.val (hfix.trans (dite_eq_left rfl))
  have hnodes_succ (β : I) :
      A_seq (Order.succ β) =
        (exists_enlarge_step_bool hP hK f hunc hP_neg hK_neg
          (eAI.symm β) (hInv_lt (nodes β).2) (nodes β).2.2).choose := by
    have hne0 : Order.succ β ≠ α₀ := fun h ↦ by
      have hlt' : β < α₀ := h ▸ ord_succ_lt_of_uncountable hunc β
      exact not_lt_of_ge (ord_zero_le hunc β) hlt'
    have hsucc : ∃ γ : I, Order.succ γ = Order.succ β := ⟨β, rfl⟩
    have hfix : nodes (Order.succ β) = step (Order.succ β) fun γ _ ↦ nodes γ :=
      WellFounded.fix_eq wellFounded_lt step (Order.succ β)
    have hstep : step (Order.succ β) (fun γ _ ↦ nodes γ) =
        succInv hsucc.choose (Order.succ β) hsucc.choose_spec (nodes hsucc.choose) := by
      dsimp only [step]
      rw [dite_eq_right hne0, dite_eq_left hsucc]
    have hγβ : hsucc.choose = β := ord_succ_eq_of_eq hunc hsucc.choose_spec
    have hsuc_eq : A_seq (Order.succ β) =
        (succInv hsucc.choose (Order.succ β) hsucc.choose_spec (nodes hsucc.choose)).1 :=
      congrArg Subtype.val (hfix.trans hstep)
    rw [hsuc_eq]
    dsimp only [succInv]
    congr 1
    rw [hγβ]
  have hnodes_lim (α : I) (hlim : α ≠ α₀ ∧ ∀ β, Order.succ β ≠ α) :
      A_seq α = ⋃ γ : Set.Iio α, A_seq γ.1 := by
    have hnot : ¬ ∃ β : I, Order.succ β = α := fun ⟨β, hβ⟩ ↦ hlim.2 β hβ
    have hfix : nodes α = step α fun γ _ ↦ nodes γ := WellFounded.fix_eq wellFounded_lt step α
    have hstep : step α (fun γ _ ↦ nodes γ) =
        limInv α ⟨hlim.1, fun β hβ ↦ hnot ⟨β, hβ⟩⟩ (fun γ _ ↦ nodes γ) := by
      dsimp only [step]
      rw [dite_eq_right hlim.1, dite_eq_right hnot]
    exact congrArg Subtype.val (hfix.trans hstep)
  have hsucc_props (β : I) :
      A_seq β ⊆ A_seq (Order.succ β) ∧
      eAI.symm β ∈ A_seq (Order.succ β) ∧
      (A_seq (Order.succ β) \ A_seq β).Countable ∧
      (A_seq (Order.succ β) \ A_seq β).Infinite ∧
      IsNowhereDense ((A_seq (Order.succ β) \ A_seq β).domRestrict '' P) ∧
      IsNowhereDense ((A_seq (Order.succ β) \ A_seq β).domRestrict '' K) := by
    rw [hnodes_succ β]
    have hspec := (exists_enlarge_step_bool hP hK f hunc hP_neg hK_neg
      (eAI.symm β) (hInv_lt (nodes β).2) (nodes β).2.2).choose_spec
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1,
      hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2⟩
  have hmono : Monotone A_seq := by
    suffices h : ∀ α γ : I, γ ≤ α → A_seq γ ⊆ A_seq α from fun γ α hγα ↦ h α γ hγα
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro γ hγα
      rcases eq_or_lt_of_le hγα with rfl | hlt
      · exact Subset.rfl
      · by_cases h0 : α = α₀
        · have hlt' : γ < α₀ := h0 ▸ hlt
          exact False.elim (not_lt_of_ge (ord_zero_le hunc γ) hlt')
        · by_cases hsucc : ∃ β : I, Order.succ β = α
          · obtain ⟨β, rfl⟩ := hsucc
            exact (ih β (ord_succ_lt_of_uncountable hunc β) γ (Order.le_of_lt_succ hlt)).trans
              (hsucc_props β).1
          · have hlim : α ≠ α₀ ∧ ∀ β, Order.succ β ≠ α := ⟨h0, fun β hβ ↦ hsucc ⟨β, hβ⟩⟩
            rw [hnodes_lim α hlim]
            exact Set.subset_iUnion (fun δ : Set.Iio α ↦ A_seq δ.1) ⟨γ, hlt⟩
  have hcov : (⋃ α, A_seq α) = Set.univ := Set.eq_univ_of_forall fun a ↦
    Set.mem_iUnion.mpr ⟨Order.succ (eAI a), by
      have hm := (hsucc_props (eAI a)).2.1
      simpa using hm⟩
  refine ⟨A_seq, hcov, hmono, fun α ↦ hInv_lt (nodes α).2, fun α ↦ (nodes α).2.2,
    hnodes_zero ▸ hA₀_cnt, hnodes_zero ▸ hA₀_inf,
    hnodes_zero ▸ hA₀_ndP, hnodes_zero ▸ hA₀_ndK,
    fun β ↦ ⟨(hsucc_props β).2.2.1, (hsucc_props β).2.2.2.1,
      (hsucc_props β).2.2.2.2.1, (hsucc_props β).2.2.2.2.2⟩,
    hnodes_lim⟩

end TransfiniteAdmissibleCover

end Papers.arxiv_2109_07214
