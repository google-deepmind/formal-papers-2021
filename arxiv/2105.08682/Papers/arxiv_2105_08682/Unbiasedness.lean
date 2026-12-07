module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Witter, Conor Houghton, "A note on the
   unbiased estimation of mutual information", arXiv:2105.08682 (v1),
   https://arxiv.org/abs/2105.08682. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08682.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Finite-Sample and Independence Unbiasedness of `unbiasedMIEstimate`

Proves that the bias-corrected Kozachenko–Leonenko discrete-metric mutual information estimator
`unbiasedMIEstimate` has exact zero expectation under random label permutations (when the metric
distances at radius `h` have no boundary ties) and under statistical independence `X ⟂ᵢ[P] Y`
with exchangeable (in particular, i.i.d.) discrete labels (`arXiv:2105.08682v1`), verified under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_08682.card_powersetCard_filter_inter_card_eq`: hypergeometric counting
  identity for `m`-subsets of an `N`-set intersecting a `K`-subset in `k` elements.
- `Papers.arxiv_2105_08682.perm_prob_sameLabelBallCount_eq_marginalNullProb`: exact finite-sample
  permutation distribution of `sameLabelBallCount`.
- `Papers.arxiv_2105_08682.perm_avg_rawMIEstimate_eq_biasEstimate`: exact permutation average of
  `rawMIEstimate` equals `biasEstimate`.
- `Papers.arxiv_2105_08682.perm_avg_unbiasedMIEstimate_eq_zero`: exact permutation average of
  `unbiasedMIEstimate` equals `0`.
- `Papers.arxiv_2105_08682.integral_unbiasedMIEstimate_eq_zero`: Bochner expectation of
  `unbiasedMIEstimate (X ω) (Y ω) h` vanishes when `X ⟂ᵢ[P] Y`, `X` is exchangeable, and `Y` is
  almost surely tie-free at `h`.
- `Papers.arxiv_2105_08682.isExchangeable_of_iIndepFun_identDistrib`: i.i.d. discrete random
  variables form an exchangeable random vector.
-/

public section

namespace Papers.arxiv_2105_08682

section Combinatorics

/-- The number of `m`-element subsets `T ⊆ U` meeting a `K`-element subset `C ⊆ U` in exactly `k`
elements equals `K.choose k * (N - K).choose (m - k)`. -/
theorem card_powersetCard_filter_inter_card_eq
    {α : Type*} [DecidableEq α] {U C : Finset α} {N K m k : ℕ}
    (hCU : C ⊆ U) (hU : U.card = N) (hC : C.card = K) (hkm : k ≤ m) :
    ((U.powersetCard m).filter fun T ↦ (T ∩ C).card = k).card =
      K.choose k * (N - K).choose (m - k) := by
  have hsdiff : (U \ C).card = N - K := by rw [Finset.card_sdiff_of_subset hCU, hU, hC]
  rw [← hsdiff, ← hC, ← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_product]
  symm
  have hinter_eq : ∀ {A B : Finset α}, A ⊆ C → B ⊆ U \ C → (A ∪ B) ∩ C = A := fun hA hB ↦ by
    ext x; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨hx, hxC⟩ ↦ hx.elim id fun hxB ↦ False.elim
      ((Finset.mem_sdiff.mp (hB hxB)).2 hxC), fun hx ↦ ⟨Or.inl hx, hA hx⟩⟩
  have hsdiff_eq : ∀ {A B : Finset α}, A ⊆ C → B ⊆ U \ C → (A ∪ B) \ C = B := fun hA hB ↦ by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hx, hxC⟩ ↦ hx.elim (fun hxA ↦ False.elim (hxC (hA hxA))) id,
      fun hx ↦ ⟨Or.inr hx, (Finset.mem_sdiff.mp (hB hx)).2⟩⟩
  refine Finset.card_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_powersetCard.mp hp1 with ⟨hA, hAc⟩
    rcases Finset.mem_powersetCard.mp hp2 with ⟨hB, hBc⟩
    have hdisj := Finset.disjoint_left.mpr fun x hxA hxB ↦
      (Finset.mem_sdiff.mp (hB hxB)).2 (hA hxA)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.union_subset (hA.trans hCU) (hB.trans Finset.sdiff_subset), ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hAc, hBc]; omega
    · rw [hinter_eq hA hB, hAc]
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨hp1₁, hp2₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hp1₂, hp2₂⟩
    have h1 := congrArg (· ∩ C) heq
    rw [hinter_eq (Finset.mem_powersetCard.mp hp1₁).1 (Finset.mem_powersetCard.mp hp2₁).1,
      hinter_eq (Finset.mem_powersetCard.mp hp1₂).1 (Finset.mem_powersetCard.mp hp2₂).1] at h1
    have h2 := congrArg (· \ C) heq
    rw [hsdiff_eq (Finset.mem_powersetCard.mp hp1₁).1 (Finset.mem_powersetCard.mp hp2₁).1,
      hsdiff_eq (Finset.mem_powersetCard.mp hp1₂).1 (Finset.mem_powersetCard.mp hp2₂).1] at h2
    exact Prod.ext h1 h2
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTm, hinter⟩
    rcases Finset.mem_powersetCard.mp hTm with ⟨hTU, hTcard⟩
    refine ⟨(T ∩ C, T \ C), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.inter_subset_right, hinter⟩, Finset.mem_powersetCard.mpr
      ⟨Finset.sdiff_subset_sdiff hTU (Finset.Subset.refl C), ?_⟩⟩, ?_⟩
    · change (T \ C).card = m - k
      have hadd := Finset.card_sdiff_add_card_inter T C; omega
    · ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hxC : x ∈ C <;> [simp [hxC]; simp [hxC]]

end Combinatorics

section PermutationDistribution

private lemma card_perm_eval_eq (n : ℕ) (i a : Fin n) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = a).card * n =
      Fintype.card (Equiv.Perm (Fin n)) := by
  classical
  have hconst : ∀ b : Fin n,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = b).card =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = a).card := fun b ↦
    Finset.card_bij (fun σ _ ↦ Equiv.swap a b * σ)
      (fun _ hσ ↦ by simp [Equiv.Perm.mul_apply, (Finset.mem_filter.mp hσ).2])
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun τ hτ ↦ ⟨Equiv.swap a b * τ,
        by simp [Equiv.Perm.mul_apply, (Finset.mem_filter.mp hτ).2],
        by rw [← mul_assoc, Equiv.swap_mul_self, one_mul]⟩)
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
      ∑ b : Fin n, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = b).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) ↦ σ i)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ] at hpart; rw [hpart]; simp_rw [hconst]; simp [Nat.mul_comm]

private lemma card_perm_eval_image_eq
    {n : ℕ} (i a : Fin n) {B₀ T₁ T₂ : Finset (Fin n)}
    (hT₁ : T₁ ∈ ((Finset.univ : Finset (Fin n)).erase a).powersetCard B₀.card)
    (hT₂ : T₂ ∈ ((Finset.univ : Finset (Fin n)).erase a).powersetCard B₀.card) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = a ∧ B₀.image σ = T₁).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = a ∧ B₀.image σ = T₂).card := by
  classical
  let U : Finset (Fin n) := (Finset.univ : Finset (Fin n)).erase a
  rcases Finset.mem_powersetCard.mp hT₁ with ⟨hT₁U, hT₁c⟩
  rcases Finset.mem_powersetCard.mp hT₂ with ⟨hT₂U, hT₂c⟩
  let S₁ : Finset U := U.attach.filter fun u ↦ u.1 ∈ T₁
  let S₂ : Finset U := U.attach.filter fun u ↦ u.1 ∈ T₂
  have hS_card : ∀ {T : Finset (Fin n)} (hTU : T ⊆ U),
      (U.attach.filter fun u ↦ u.1 ∈ T).card = T.card := fun {T} hTU ↦
    Finset.card_bij (fun u _ ↦ u.1) (fun _ hu ↦ (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, hTU hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx⟩, rfl⟩)
  let eU : Equiv.Perm U := (Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, hS_card hT₁U, hS_card hT₂U, hT₁c, hT₂c] :
    Fintype.card S₁ = Fintype.card S₂)).extendSubtype
  let eA : Equiv.Perm {x : Fin n // x = a} := Equiv.refl _
  let τ : Equiv.Perm (Fin n) := (eA.subtypeCongr
    ((Equiv.subtypeEquivRight fun x ↦ by simp [U]).trans
      (eU.trans (Equiv.subtypeEquivRight fun x ↦ by simp [U]).symm)))
  have hτ_a : τ a = a := by simp [τ, eA]
  have hτ_img : T₁.image τ = T₂ := Finset.eq_of_subset_of_card_le
    (fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
      have huU : u ∈ U := hT₁U hu
      have hua : u ≠ a := (Finset.mem_erase.mp huU).1
      have hmem : (⟨u, huU⟩ : U) ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hu⟩
      have heU_mem : eU ⟨u, huU⟩ ∈ S₂ := Equiv.extendSubtype_mem _ _ hmem
      have hval : τ u = (eU ⟨u, huU⟩).1 := by simp [τ, hua]; rfl
      rw [hval]; exact (Finset.mem_filter.mp heU_mem).2)
    (by rw [Finset.card_image_of_injective _ τ.injective, hT₁c, hT₂c])
  refine Finset.card_bij (fun σ _ ↦ τ * σ) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
  · intro σ hσ
    rcases (Finset.mem_filter.mp hσ).2 with ⟨hσi, hσimg⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Equiv.Perm.mul_apply, hσi, hτ_a], ?_⟩
    have himg : B₀.image (⇑(τ * σ)) = (B₀.image (⇑σ)).image (⇑τ) := by ext; simp
    rw [himg, hσimg, hτ_img]
  · intro σ' hσ'
    rcases (Finset.mem_filter.mp hσ').2 with ⟨hσ'i, hσ'img⟩
    refine ⟨τ⁻¹ * σ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
      by rw [← mul_assoc, mul_inv_cancel, one_mul]⟩
    · have hτinv_a : (τ⁻¹ : Equiv.Perm (Fin n)) a = a := Equiv.Perm.inv_eq_iff_eq.mpr hτ_a.symm
      simp [Equiv.Perm.mul_apply, hσ'i, hτinv_a]
    · have himg : B₀.image (⇑(τ⁻¹ * σ')) =
          (B₀.image (⇑σ')).image (⇑(τ⁻¹ : Equiv.Perm (Fin n))) := by ext; simp
      rw [himg, hσ'img, ← hτ_img]
      ext y; simp only [Finset.mem_image]
      refine ⟨?_, fun hy ↦ ⟨τ y, ⟨y, hy, rfl⟩, τ.symm_apply_apply y⟩⟩
      rintro ⟨z, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu

private lemma perm_prob_eval_and_sameLabel_eq
    {n : ℕ} {𝒳 : Type*} [DecidableEq 𝒳] {𝒴 : Type*} [PseudoMetricSpace 𝒴]
    (x₀ : Fin n → 𝒳) (y : Fin n → 𝒴) {h : ℕ}
    (hh1 : 1 ≤ h) (hhn : h ≤ n) (htie : IsTieFreeAt y h)
    (i a : Fin n) {r : ℕ} (hr1 : 1 ≤ r) (hrh : r ≤ h) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        σ i = a ∧ sameLabelBallCount (x₀ ∘ σ) y h i = (r : ℝ)).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      (1 / (n : ℝ)) * condNullProb n (labelCount x₀ (x₀ a)) h r := by
  classical
  let B₀ : Finset (Fin n) := (nnBall y h i).erase i
  have hi_mem : i ∈ nnBall y h i := self_mem_nnBall y hh1 hhn i
  have hB₀_notMem : i ∉ B₀ := Finset.notMem_erase i _
  have hB₀_card : B₀.card = h - 1 := by
    rw [Finset.card_erase_of_mem hi_mem, card_nnBall_of_isTieFreeAt y hh1 hhn htie i]
  let U : Finset (Fin n) := (Finset.univ : Finset (Fin n)).erase a
  have hU_card : U.card = n - 1 := by simp [U]
  let C : Finset (Fin n) := U.filter fun u : Fin n ↦ x₀ u = x₀ a
  have hCU : C ⊆ U := Finset.filter_subset _ _
  have hlc_eq : labelCount x₀ (x₀ a) = (Finset.univ.filter fun u : Fin n ↦ x₀ u = x₀ a).card := rfl
  have hC_card : C.card = labelCount x₀ (x₀ a) - 1 := by
    have hC_eq : C = (Finset.univ.filter fun u : Fin n ↦ x₀ u = x₀ a).erase a := by
      ext u; simp [C, U, and_comm]
    rw [hC_eq, Finset.card_erase_of_mem (by simp), hlc_eq]
  have hfilt_eq :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        σ i = a ∧ sameLabelBallCount (x₀ ∘ σ) y h i = (r : ℝ)) =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        σ i = a ∧ ((B₀.image (⇑σ)) ∩ C).card = r - 1) := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun hσi ↦ ?_
    rw [sameLabelBallCount_eq_card_of_isTieFreeAt (x₀ ∘ σ) y hh1 hhn htie i, Nat.cast_inj]
    have hins : ((nnBall y h i).filter fun j : Fin n ↦ (x₀ ∘ σ) j = (x₀ ∘ σ) i) =
        insert i (B₀.filter fun j : Fin n ↦ x₀ (σ j) = x₀ a) := by
      ext j; simp only [B₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase,
        Function.comp_apply, hσi]
      by_cases hji : j = i
      · subst hji; simp [hi_mem, hσi]
      · simp [hji]
    have himg_inter :
        (B₀.filter fun j : Fin n ↦ x₀ (σ j) = x₀ a).card = ((B₀.image (⇑σ)) ∩ C).card := by
      rw [← Finset.card_image_of_injective _ σ.injective]; congr 1; ext u
      simp only [C, U, Finset.mem_image, Finset.mem_filter, Finset.mem_inter, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun ⟨j, ⟨hjB, hjx⟩, heq⟩ ↦ ⟨⟨j, hjB, heq⟩,
          fun hσj ↦ hB₀_notMem (σ.injective ((heq.trans hσj).trans hσi.symm) ▸ hjB), heq ▸ hjx⟩,
        fun ⟨⟨j, hjB, heq⟩, _, hjx⟩ ↦ ⟨j, ⟨hjB, heq.symm ▸ hjx⟩, heq⟩⟩
    rw [hins, Finset.card_insert_of_notMem (by simp [hB₀_notMem]), himg_inter]; omega
  rw [hfilt_eq]
  rcases Finset.powersetCard_nonempty.mpr (by rw [hU_card]; omega : h - 1 ≤ U.card) with ⟨T₀, hT₀⟩
  let F := (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = a ∧ B₀.image (⇑σ) = T₀).card
  have hfiber_const : ∀ T ∈ U.powersetCard (h - 1),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = a ∧ B₀.image (⇑σ) = T).card = F := by
    intro T hT; rw [← hB₀_card] at hT hT₀; exact card_perm_eval_image_eq i a hT hT₀
  have hmap_mem : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = a),
      B₀.image (⇑σ) ∈ U.powersetCard (h - 1) := fun σ hσ ↦ by
    refine Finset.mem_powersetCard.mpr ⟨fun u hu ↦ ?_,
      by rw [Finset.card_image_of_injective _ σ.injective, hB₀_card]⟩
    rcases Finset.mem_image.mp hu with ⟨j, hjB, rfl⟩
    exact Finset.mem_erase.mpr ⟨fun hσj ↦ hB₀_notMem
      (σ.injective (hσj.trans (Finset.mem_filter.mp hσ).2.symm) ▸ hjB), Finset.mem_univ _⟩
  have hfib_card :
      ∀ (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P] (S : Finset (Finset (Fin n))),
      S ⊆ U.powersetCard (h - 1) →
      (∀ σ ∈ Finset.univ.filter P, B₀.image (⇑σ) ∈ S) →
      (∀ T ∈ S, ∀ σ : Equiv.Perm (Fin n), B₀.image (⇑σ) = T → (P σ ↔ σ i = a)) →
      (Finset.univ.filter P).card = S.card * F := fun P _ S hSU hmap hiff ↦ by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) ↦ B₀.image (⇑σ)) hmap]
    have hcongr : ∀ T ∈ S, ((Finset.univ.filter P).filter
        (fun σ : Equiv.Perm (Fin n) ↦ B₀.image (⇑σ) = T)).card = F := fun T hT ↦ by
      have hset : (Finset.univ.filter P).filter (fun σ : Equiv.Perm (Fin n) ↦ B₀.image (⇑σ) = T) =
          Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = a ∧ B₀.image (⇑σ) = T := by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hp, hB⟩ ↦ ⟨(hiff T hT σ hB).mp hp, hB⟩,
          fun ⟨ha, hB⟩ ↦ ⟨(hiff T hT σ hB).mpr ha, hB⟩⟩
      rw [hset]; exact hfiber_const T (hSU hT)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  have htotal_a : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = a).card =
      (n - 1).choose (h - 1) * F := by
    rw [hfib_card _ (U.powersetCard (h - 1)) (Finset.Subset.refl _) hmap_mem
      (fun _ _ _ _ ↦ Iff.rfl), Finset.card_powersetCard, hU_card]
  have hgood_a : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        σ i = a ∧ ((B₀.image (⇑σ)) ∩ C).card = r - 1).card =
      ((labelCount x₀ (x₀ a) - 1).choose (r - 1) *
        (n - labelCount x₀ (x₀ a)).choose (h - r)) * F := by
    rw [hfib_card _ ((U.powersetCard (h - 1)).filter fun T ↦ (T ∩ C).card = r - 1)
      (Finset.filter_subset _ _)
      (fun σ hσ ↦ Finset.mem_filter.mpr
        ⟨hmap_mem σ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2.1⟩),
          (Finset.mem_filter.mp hσ).2.2⟩)
      (fun T hT σ hB ↦ ⟨And.left, fun ha ↦ ⟨ha, hB ▸ (Finset.mem_filter.mp hT).2⟩⟩)]
    have hlc1 : 1 ≤ labelCount x₀ (x₀ a) := by
      rw [hlc_eq]; exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hlcn : labelCount x₀ (x₀ a) ≤ n := by
      rw [hlc_eq]
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (Fintype.card_fin n).le
    have hS := card_powersetCard_filter_inter_card_eq hCU hU_card hC_card
      (by omega : r - 1 ≤ h - 1)
    have hsub1 : (n - 1) - (labelCount x₀ (x₀ a) - 1) = n - labelCount x₀ (x₀ a) := by omega
    have hsub2 : (h - 1) - (r - 1) = h - r := by omega
    rw [hsub1, hsub2] at hS; rw [hS]
  have hF_ne : F ≠ 0 := fun hF0 ↦ by
    have hpos : 0 < (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = a).card :=
      Finset.card_pos.mpr ⟨Equiv.swap i a, by simp⟩
    rw [htotal_a, hF0, mul_zero] at hpos; omega
  rw [hgood_a, ← card_perm_eval_eq n i a, htotal_a, condNullProb_def hr1 hrh]
  push_cast
  have hF_real : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF_ne
  rw [mul_assoc (((n - 1).choose (h - 1) : ℝ)) (F : ℝ) (n : ℝ),
    mul_comm (F : ℝ) (n : ℝ), ← mul_assoc (((n - 1).choose (h - 1) : ℝ)) (n : ℝ) (F : ℝ),
    mul_div_mul_right _ _ hF_real]
  ring

/-- For a tie-free target dataset `y` at radius `h`, the uniform permutation distribution of
`sameLabelBallCount (x₀ ∘ σ) y h i` at `r ∈ {1, ..., h}` equals `marginalNullProb x₀ h r`. -/
theorem perm_prob_sameLabelBallCount_eq_marginalNullProb
    {n : ℕ} {𝒳 : Type*} [Fintype 𝒳] [DecidableEq 𝒳] {𝒴 : Type*} [PseudoMetricSpace 𝒴]
    (x₀ : Fin n → 𝒳) (y : Fin n → 𝒴) {h : ℕ}
    (hh1 : 1 ≤ h) (hhn : h ≤ n) (htie : IsTieFreeAt y h)
    (i : Fin n) {r : ℕ} (hr1 : 1 ≤ r) (hrh : r ≤ h) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        sameLabelBallCount (x₀ ∘ σ) y h i = (r : ℝ)).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      marginalNullProb x₀ h r := by
  classical
  have hpart : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        sameLabelBallCount (x₀ ∘ σ) y h i = (r : ℝ)).card =
      ∑ a : Fin n, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        σ i = a ∧ sameLabelBallCount (x₀ ∘ σ) y h i = (r : ℝ)).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun σ : Equiv.Perm (Fin n) ↦ σ i) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun _ _ ↦ by congr 1; ext; simp [and_comm]
  rw [hpart, Nat.cast_sum, Finset.sum_div]
  simp_rw [perm_prob_eval_and_sameLabel_eq x₀ y hh1 hhn htie i _ hr1 hrh]
  rw [marginalNullProb_def]
  have hgroup : (∑ a : Fin n, (1 / (n : ℝ)) * condNullProb n (labelCount x₀ (x₀ a)) h r) =
      ∑ c : 𝒳, ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ x₀ a = c),
        (1 / (n : ℝ)) * condNullProb n (labelCount x₀ (x₀ a)) h r := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext; simp
    · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ ha₁ ha₂ ↦
        hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
  rw [hgroup]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hinner : (∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ x₀ a = c),
      (1 / (n : ℝ)) * condNullProb n (labelCount x₀ (x₀ a)) h r) =
      ∑ _a ∈ Finset.univ.filter (fun a : Fin n ↦ x₀ a = c),
        (1 / (n : ℝ)) * condNullProb n (labelCount x₀ c) h r :=
    Finset.sum_congr rfl fun _ ha ↦ by rw [(Finset.mem_filter.mp ha).2]
  rw [hinner, Finset.sum_const, nsmul_eq_mul]
  change (labelCount x₀ c : ℝ) * ((1 / (n : ℝ)) * condNullProb n (labelCount x₀ c) h r) = _
  ring

end PermutationDistribution

section FiniteSampleUnbiasedness

/-- Averaging `rawMIEstimate (x₀ ∘ σ) y h` uniformly over all permutations `σ : Equiv.Perm (Fin n)`
recovers `biasEstimate x₀ h` whenever `y` is tie-free at `h`. -/
theorem perm_avg_rawMIEstimate_eq_biasEstimate
    {n : ℕ} {𝒳 : Type*} [Fintype 𝒳] [DecidableEq 𝒳] {𝒴 : Type*} [PseudoMetricSpace 𝒴]
    (x₀ : Fin n → 𝒳) (y : Fin n → 𝒴) {h : ℕ}
    (hh1 : 1 ≤ h) (hhn : h ≤ n) (htie : IsTieFreeAt y h) :
    (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
      ∑ σ : Equiv.Perm (Fin n), rawMIEstimate (x₀ ∘ σ) y h =
      biasEstimate x₀ h := by
  classical
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hperm_ne : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [rawMIEstimate_def]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hi_term : ∀ i : Fin n,
      (∑ σ : Equiv.Perm (Fin n),
        Real.logb 2 ((Fintype.card 𝒳 : ℝ) * sameLabelBallCount (x₀ ∘ σ) y h i / (h : ℝ))) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * biasEstimate x₀ h := fun i ↦ by
    let countFn : Equiv.Perm (Fin n) → ℕ := fun σ ↦
      ((nnBall y h i).filter fun j : Fin n ↦ (x₀ ∘ σ) j = (x₀ ∘ σ) i).card
    have hmap_Icc : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        countFn σ ∈ Finset.Icc 1 h := fun σ _ ↦ by
      have hpos : (0 : ℝ) < (countFn σ : ℝ) := by
        rw [← sameLabelBallCount_eq_card_of_isTieFreeAt (x₀ ∘ σ) y hh1 hhn htie i]
        exact sameLabelBallCount_pos (x₀ ∘ σ) y hh1 hhn i
      have hle : (countFn σ : ℝ) ≤ (h : ℝ) := by
        rw [← sameLabelBallCount_eq_card_of_isTieFreeAt (x₀ ∘ σ) y hh1 hhn htie i]
        exact sameLabelBallCount_le (x₀ ∘ σ) y hh1 hhn i
      exact Finset.mem_Icc.mpr ⟨Nat.cast_pos.mp hpos, Nat.cast_le.mp hle⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap_Icc, biasEstimate_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hrh⟩
    have hfilt_eq : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ countFn σ = r) =
        Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          sameLabelBallCount (x₀ ∘ σ) y h i = (r : ℝ) := by
      ext σ; simp only [countFn, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [sameLabelBallCount_eq_card_of_isTieFreeAt (x₀ ∘ σ) y hh1 hhn htie i, Nat.cast_inj]
    have hconst_summand : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
          sameLabelBallCount (x₀ ∘ σ) y h i = (r : ℝ)),
        Real.logb 2 ((Fintype.card 𝒳 : ℝ) * sameLabelBallCount (x₀ ∘ σ) y h i / (h : ℝ)) =
          Real.logb 2 ((Fintype.card 𝒳 : ℝ) * (r : ℝ) / (h : ℝ)) :=
      fun _ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
    rw [hfilt_eq, Finset.sum_congr rfl hconst_summand, Finset.sum_const, nsmul_eq_mul,
      ← perm_prob_sameLabelBallCount_eq_marginalNullProb x₀ y hh1 hhn htie i hr1 hrh]
    field_simp [hperm_ne]
  simp_rw [hi_term]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_ne, hperm_ne]

/-- The uniform permutation average of `unbiasedMIEstimate (x₀ ∘ σ) y h` is identically `0`
whenever `y` is tie-free at `h`. -/
theorem perm_avg_unbiasedMIEstimate_eq_zero
    {n : ℕ} {𝒳 : Type*} [Fintype 𝒳] [DecidableEq 𝒳] {𝒴 : Type*} [PseudoMetricSpace 𝒴]
    (x₀ : Fin n → 𝒳) (y : Fin n → 𝒴) {h : ℕ}
    (hh1 : 1 ≤ h) (hhn : h ≤ n) (htie : IsTieFreeAt y h) :
    (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
      ∑ σ : Equiv.Perm (Fin n), unbiasedMIEstimate (x₀ ∘ σ) y h = 0 := by
  simp_rw [unbiasedMIEstimate_def, biasEstimate_comp_perm, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub]
  rw [perm_avg_rawMIEstimate_eq_biasEstimate x₀ y hh1 hhn htie]
  have hperm_ne : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hperm_ne]
  ring

end FiniteSampleUnbiasedness

section MeasureTheoreticUnbiasedness

private noncomputable def nnBallIndicator {n : ℕ} {𝒴 : Type*} [PseudoMetricSpace 𝒴]
    (y : Fin n → 𝒴) (h : ℕ) : Fin n → Fin n → Bool :=
  fun i j ↦ decide (j ∈ nnBall y h i)

private lemma measurable_nnBallIndicator
    {n : ℕ} {𝒴 : Type*} [PseudoMetricSpace 𝒴] [MeasurableSpace 𝒴]
    [OpensMeasurableSpace 𝒴] [SecondCountableTopology 𝒴]
    {h : ℕ} (hh1 : 1 ≤ h) (hhn : h ≤ n) :
    Measurable (fun y : Fin n → 𝒴 ↦ nnBallIndicator y h) := by
  classical
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  have hrad_meas : Measurable (fun y : Fin n → 𝒴 ↦ kthRadius y h i) := by
    refine measurable_of_Iic fun t ↦ ?_
    have hpre : (fun y : Fin n → 𝒴 ↦ kthRadius y h i) ⁻¹' Set.Iic t =
        {y : Fin n → 𝒴 |
          h ≤ (Finset.univ.filter fun k : Fin n ↦ dist (y i) (y k) ≤ t).card} := by
      ext y; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
      let S := Finset.univ.image fun k : Fin n ↦ toLex (dist (y i) (y k), k)
      set e : Fin n ≃o S := S.orderIsoOfFin (by
        rw [Finset.card_image_of_injective _ (fun j₁ j₂ h12 ↦
          (Prod.mk.inj (Equiv.injective toLex h12)).2)]; simp)
      set idx : Fin n := ⟨h - 1, by omega⟩
      have hrad_eq : kthRadius y h i = (ofLex (e idx).1).1 := kthRadius_def y hh1 hhn i
      have hlex : ∀ {p q : ℝ ×ₗ Fin n}, p ≤ q → (ofLex p).1 ≤ (ofLex q).1 := fun hpq ↦ by
        rcases le_iff_lt_or_eq.mp hpq with hlt | heq
        · exact (Prod.Lex.lt_iff.mp hlt).elim le_of_lt (le_of_eq ∘ And.left)
        · rw [heq]
      constructor
      · intro hle
        have hball : h ≤ (nnBall y h i).card := by
          have ⟨_, h2⟩ := strictInnerCount_lt_and_le_add_boundaryCount y hh1 hhn i
          have h1 : (Finset.univ.filter fun k : Fin n ↦ dist (y i) (y k) < kthRadius y h i).card +
              (Finset.univ.filter fun k : Fin n ↦ dist (y i) (y k) = kthRadius y h i).card =
              (nnBall y h i).card := by
            rw [← Finset.card_filter_add_card_filter_not
              (fun k : Fin n ↦ dist (y i) (y k) < kthRadius y h i) (s := nnBall y h i)]
            refine congrArg₂ (· + ·) (congrArg Finset.card ?_) (congrArg Finset.card ?_) <;>
              ext k <;> simp only [mem_nnBall, Finset.mem_filter, Finset.mem_univ, true_and]
            · exact ⟨fun h ↦ ⟨le_of_lt h, h⟩, And.right⟩
            · exact ⟨fun h ↦ ⟨le_of_eq h, not_lt_of_ge (le_of_eq h.symm)⟩,
                fun ⟨h1, h2⟩ ↦ le_antisymm h1 (not_lt.mp h2)⟩
          have hc1 : strictInnerCount y h i =
              (Finset.univ.filter fun k ↦ dist (y i) (y k) < kthRadius y h i).card :=
            strictInnerCount_def y h i
          have hc2 : boundaryCount y h i =
              (Finset.univ.filter fun k ↦ dist (y i) (y k) = kthRadius y h i).card :=
            boundaryCount_def y h i
          omega
        exact hball.trans (Finset.card_le_card fun k hk ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (mem_nnBall y h i k).mp hk |>.trans hle⟩)
      · intro hcard
        by_contra hnot
        have hgt : t < (ofLex (e idx).1).1 := by linarith [lt_of_not_ge hnot]
        have hsub : (Finset.univ.filter fun k : Fin n ↦ dist (y i) (y k) ≤ t) ⊆
            (Finset.Iio idx).image fun a : Fin n ↦ (ofLex (e a).1).2 := by
          intro k hk
          have hdj : dist (y i) (y k) < (ofLex (e idx).1).1 :=
            lt_of_le_of_lt (Finset.mem_filter.mp hk).2 hgt
          rcases e.surjective ⟨toLex (dist (y i) (y k), k),
            Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩ with ⟨a, ha⟩
          have ha' : ofLex (e a).1 = (dist (y i) (y k), k) := congrArg (fun z : S ↦ ofLex z.1) ha
          have ha_lt : a < idx := by
            by_contra hnot_a
            have hfst := hlex (Subtype.coe_le_coe.mpr (e.monotone (Nat.not_lt.mp hnot_a)))
            rw [ha'] at hfst; linarith
          exact Finset.mem_image.mpr ⟨a, Finset.mem_Iio.mpr ha_lt, by rw [ha']⟩
        have hle_card :
            (Finset.univ.filter fun k : Fin n ↦ dist (y i) (y k) ≤ t).card ≤ h - 1 :=
          (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [idx]))
        omega
    rw [hpre]
    have hc : Measurable fun y : Fin n → 𝒴 ↦
        (Finset.univ.filter fun k : Fin n ↦ dist (y i) (y k) ≤ t).card := by
      simp_rw [Finset.card_filter]
      exact Finset.measurable_sum _ fun k _ ↦ measurable_const.ite
        (((measurable_pi_apply i).dist (measurable_pi_apply k)) measurableSet_Iic) measurable_const
    exact hc measurableSet_Ici
  have hite : (fun y : Fin n → 𝒴 ↦ nnBallIndicator y h i j) =
      fun y ↦ if dist (y i) (y j) ≤ kthRadius y h i then true else false := by
    ext y; simp [nnBallIndicator, mem_nnBall]
  rw [hite]
  exact measurable_const.ite
    (measurableSet_le ((measurable_pi_apply i).dist (measurable_pi_apply j)) hrad_meas)
    measurable_const

/-- Under independence `X ⟂ᵢ[P] Y`, exchangeability of `X`, and almost-sure tie-freeness of `Y`
at radius `h`, the expectation of `unbiasedMIEstimate (X ω) (Y ω) h` is `0`. -/
theorem integral_unbiasedMIEstimate_eq_zero
    {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    {n : ℕ} {𝒳 : Type*} [Fintype 𝒳] [DecidableEq 𝒳]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    {𝒴 : Type*} [PseudoMetricSpace 𝒴] [MeasurableSpace 𝒴]
    [OpensMeasurableSpace 𝒴] [SecondCountableTopology 𝒴]
    (X : Ω → Fin n → 𝒳) (Y : Ω → Fin n → 𝒴) {h : ℕ}
    (hIndep : ProbabilityTheory.IndepFun X Y P)
    (hMeasX : Measurable X) (hMeasY : AEMeasurable Y P)
    (hExch : ∀ σ : Equiv.Perm (Fin n), P.map (fun ω ↦ X ω ∘ σ) = P.map X)
    (hTie : ∀ᵐ ω ∂P, IsTieFreeAt (Y ω) h)
    (hh1 : 1 ≤ h) (hhn : h ≤ n) :
    ∫ ω, unbiasedMIEstimate (X ω) (Y ω) h ∂P = 0 := by
  classical
  let discreteEst : (Fin n → 𝒳) × (Fin n → Fin n → Bool) → ℝ := fun p ↦
    (1 / (n : ℝ)) *
      (∑ i : Fin n,
        Real.logb 2 ((Fintype.card 𝒳 : ℝ) *
          ((Finset.univ.filter fun j : Fin n ↦ p.2 i j = true ∧ p.1 j = p.1 i).card : ℝ) /
            (h : ℝ))) -
      biasEstimate p.1 h
  have hd_meas : Measurable discreteEst := measurable_of_countable discreteEst
  have hB_meas : AEMeasurable (fun ω ↦ nnBallIndicator (Y ω) h) P :=
    (measurable_nnBallIndicator hh1 hhn).comp_aemeasurable hMeasY
  have hae_eq_σ : ∀ σ : Equiv.Perm (Fin n),
      (fun ω ↦ unbiasedMIEstimate (X ω ∘ σ) (Y ω) h) =ᵐ[P]
        fun ω ↦ discreteEst (X ω ∘ σ, nnBallIndicator (Y ω) h) := fun σ ↦ by
    filter_upwards [hTie] with ω hω
    simp only [discreteEst, nnBallIndicator, unbiasedMIEstimate_def, rawMIEstimate_def]
    congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sameLabelBallCount_eq_card_of_isTieFreeAt (X ω ∘ σ) (Y ω) hh1 hhn hω i]
    have hcard_eq : ((nnBall (Y ω) h i).filter fun j : Fin n ↦ (X ω ∘ σ) j = (X ω ∘ σ) i) =
        Finset.univ.filter fun j : Fin n ↦
          decide (j ∈ nnBall (Y ω) h i) = true ∧ (X ω ∘ σ) j = (X ω ∘ σ) i := by
      ext j; simp [Finset.mem_filter]
    rw [hcard_eq]; rfl
  have hperm_pair : ∀ σ : Equiv.Perm (Fin n),
      ProbabilityTheory.IdentDistrib
        (fun ω ↦ (X ω ∘ σ, nnBallIndicator (Y ω) h))
        (fun ω ↦ (X ω, nnBallIndicator (Y ω) h)) P P := fun σ ↦ by
    have hperm_meas : Measurable (fun x : Fin n → 𝒳 ↦ x ∘ σ) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)
    have hXσ_meas : Measurable (fun ω ↦ X ω ∘ σ) := hperm_meas.comp hMeasX
    have hIndepB : ProbabilityTheory.IndepFun X (fun ω ↦ nnBallIndicator (Y ω) h) P :=
      hIndep.comp measurable_id (measurable_nnBallIndicator hh1 hhn)
    have hIndepBσ : ProbabilityTheory.IndepFun (fun ω ↦ X ω ∘ σ)
        (fun ω ↦ nnBallIndicator (Y ω) h) P := hIndepB.comp hperm_meas measurable_id
    refine ⟨hXσ_meas.aemeasurable.prodMk hB_meas, hMeasX.aemeasurable.prodMk hB_meas, ?_⟩
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
          hXσ_meas.aemeasurable hB_meas).mp hIndepBσ,
      hExch σ,
      ← (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
          hMeasX.aemeasurable hB_meas).mp hIndepB]
  have hae_id : (fun ω ↦ unbiasedMIEstimate (X ω) (Y ω) h) =ᵐ[P]
      fun ω ↦ discreteEst (X ω, nnBallIndicator (Y ω) h) := hae_eq_σ 1
  have hInt_d : MeasureTheory.Integrable (fun ω ↦ discreteEst (X ω, nnBallIndicator (Y ω) h)) P :=
    MeasureTheory.Integrable.of_bound
      (hd_meas.comp_aemeasurable (hMeasX.aemeasurable.prodMk hB_meas)).aestronglyMeasurable
      (∑ p : (Fin n → 𝒳) × (Fin n → Fin n → Bool), ‖discreteEst p‖)
      (Filter.Eventually.of_forall fun ω ↦ Finset.single_le_sum
        (fun p _ ↦ norm_nonneg (discreteEst p)) (Finset.mem_univ _))
  have hperm_int_eq : ∀ σ : Equiv.Perm (Fin n),
      ∫ ω, unbiasedMIEstimate (X ω ∘ σ) (Y ω) h ∂P =
        ∫ ω, unbiasedMIEstimate (X ω) (Y ω) h ∂P := fun σ ↦ by
    rw [MeasureTheory.integral_congr_ae (hae_eq_σ σ), MeasureTheory.integral_congr_ae hae_id]
    exact ((hperm_pair σ).comp hd_meas).integral_eq
  have hperm_integrable : ∀ σ : Equiv.Perm (Fin n),
      MeasureTheory.Integrable (fun ω ↦ unbiasedMIEstimate (X ω ∘ σ) (Y ω) h) P := fun σ ↦
    (((hperm_pair σ).comp hd_meas).integrable_iff.mpr hInt_d).congr (hae_eq_σ σ).symm
  let C : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hC_ne : C ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have havg_eq :
      ∫ ω, unbiasedMIEstimate (X ω) (Y ω) h ∂P =
        ∫ ω, ((1 / C) * ∑ σ : Equiv.Perm (Fin n), unbiasedMIEstimate (X ω ∘ σ) (Y ω) h) ∂P := by
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun σ _ ↦ hperm_integrable σ]
    simp_rw [hperm_int_eq]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change _ = (1 / C) * (C * ∫ ω, unbiasedMIEstimate (X ω) (Y ω) h ∂P)
    field_simp [hC_ne]
  have hae_zero :
      (fun ω ↦ (1 / C) * ∑ σ : Equiv.Perm (Fin n), unbiasedMIEstimate (X ω ∘ σ) (Y ω) h)
        =ᵐ[P] 0 := by
    filter_upwards [hTie] with ω hω
    exact perm_avg_unbiasedMIEstimate_eq_zero (X ω) (Y ω) hh1 hhn hω
  rw [havg_eq, MeasureTheory.integral_eq_zero_of_ae hae_zero]

/-- Mutually independent and identically distributed random variables `X₀ : Fin n → Ω → 𝒳` form
an exchangeable random vector `fun ω i ↦ X₀ i ω`. -/
theorem isExchangeable_of_iIndepFun_identDistrib
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {P : MeasureTheory.Measure Ω}
    {n : ℕ} {X₀ : Fin n → Ω → 𝒳}
    (hIndep : ProbabilityTheory.iIndepFun X₀ P)
    (hIdent : ∀ i j : Fin n, ProbabilityTheory.IdentDistrib (X₀ i) (X₀ j) P P)
    (hMeas : ∀ i : Fin n, Measurable (X₀ i))
    (σ : Equiv.Perm (Fin n)) :
    P.map (fun ω i ↦ X₀ (σ i) ω) = P.map (fun ω i ↦ X₀ i ω) := by
  have hMeas' : ∀ i : Fin n, AEMeasurable (X₀ i) P := fun i ↦ (hMeas i).aemeasurable
  rw [(hIndep.precomp σ.injective).map_fun_eq_pi_map (fun i ↦ hMeas' (σ i)),
    hIndep.map_fun_eq_pi_map hMeas']
  congr 1; ext i : 1; exact (hIdent (σ i) i).map_eq

end MeasureTheoreticUnbiasedness

end Papers.arxiv_2105_08682
