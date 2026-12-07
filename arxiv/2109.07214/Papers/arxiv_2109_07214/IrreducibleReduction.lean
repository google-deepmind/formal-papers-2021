/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2109_07214.HomeoAdmissible
public import Papers.arxiv_2109_07214.Negligible

import PaperLib.Topology.Cardinal.IrreducibleMap
import PaperLib.Topology.Cardinal.SetPiCharacter
import Mathlib.Data.Nat.Pairing
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.IsClosedRestrict
import Papers.arxiv_2109_07214.SetPiCharacter

/-!
# Irreducible Maps and Coordinate Reduction for Negligible Sets

This module proves Zorn's lemma on minimal closed surjections admitting irreducible
restrictions, monotonicity of nowhere-dense coordinate projections
(`isNowhereDense_image_domRestrict_of_subset`), the repaired fiber non-surjectivity lemma
(`exists_image_domRestrict_compl_ne_univ`, Lemma 2.2), and the countable coordinate reduction
corollaries (`exists_closure_nowhereDense_image_domRestrict`,
`exists_countable_diff_nowhereDense_image_domRestrict`, and the $f$-admissible reduction
`exists_countable_diff_nowhereDense_isHomeoAdmissible`, Corollary 2.3).

## Main declarations

- `Papers.arxiv_2109_07214.isNowhereDense_image_domRestrict_of_subset`
- `Papers.arxiv_2109_07214.exists_image_domRestrict_compl_ne_univ`
- `Papers.arxiv_2109_07214.exists_closure_nowhereDense_image_domRestrict`
- `Papers.arxiv_2109_07214.exists_countable_diff_nowhereDense_image_domRestrict`
- `Papers.arxiv_2109_07214.exists_countable_diff_nowhereDense_isHomeoAdmissible`
- `Papers.arxiv_2109_07214.exists_countable_diff_both_nowhereDense_isHomeoAdmissible`

## Source correspondence

- Specification file: `main.tex` (`arXiv:2109.07214v2`), Section 2
  (Lemma 2.2 and Corollary 2.3).

## Formalization Notes

- Lemma 2.2 and Corollary 2.3 in `arXiv:2109.07214v2` omit the finite-factor guard
  `Cardinal.aleph0 < tau ∨ ∀ a ∈ C, Finite (F a)` (respectively `∀ a, Finite (F a)`); see
  `Papers.arxiv_2109_07214.CounterexamplesAleph0` and `README.md#formalization-notes`.
-/

public section

open TopologicalSpace Set Cardinal

namespace Papers.arxiv_2109_07214

universe u

section ProjectionOpenAndMonotone

private lemma isOpenMap_domRestrict₂ {A : Type*} {F : A → Type*} [∀ a, TopologicalSpace (F a)]
    {S₁ S₂ : Set A} (hsub : S₁ ⊆ S₂) :
    IsOpenMap (Set.domRestrict₂ hsub : (∀ s : S₂, F s) → (∀ s : S₁, F s)) := by
  classical
  intro W hW
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨w, hwW, hwz⟩
  obtain ⟨I, V, hV, hVsub⟩ := exists_finset_open_pi_subset hW hwW
  let U₁ : Set (∀ s : S₁, F s) :=
    {z' | ∀ s : ↥S₂, s ∈ I → ∀ h : s.1 ∈ S₁, z' ⟨s.1, h⟩ ∈ V s}
  have hU₁_eq : U₁ = ⋂ s : ↥I, ⋂ h : s.1.1 ∈ S₁,
      (fun z' : ∀ t : S₁, F t ↦ z' ⟨s.1.1, h⟩) ⁻¹' V s.1 := by
    ext z'; simp [U₁]
  have hU₁_open : IsOpen U₁ := by
    rw [hU₁_eq]
    exact isOpen_iInter_of_finite fun s ↦ isOpen_iInter_of_finite fun h ↦
      (hV s.1).1.preimage (continuous_apply (⟨s.1.1, h⟩ : ↥S₁))
  refine ⟨U₁, fun z' hz' ↦ ?_, hU₁_open, fun s hsI h ↦ ?_⟩
  · let w' : ∀ s : S₂, F s := fun s ↦ if h : s.1 ∈ S₁ then z' ⟨s.1, h⟩ else w s
    refine ⟨w', hVsub fun s hsI ↦ ?_, by funext ⟨s, hs⟩; exact dite_eq_left hs⟩
    by_cases h : s.1 ∈ S₁
    · simpa [w', h] using hz' s (Finset.mem_coe.mp hsI) h
    · simpa [w', h] using (hV s).2
  · rw [← hwz]; exact (hV s).2

/-- If a closed subset $P$ of a compact product has nowhere dense projection onto
$S_1 \subseteq S_2$, then its projection onto $S_2$ is also nowhere dense. -/
theorem isNowhereDense_image_domRestrict_of_subset {A : Type*} {F : A → Type*}
    [∀ a, TopologicalSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, T2Space (F a)]
    {P : Set (∀ a, F a)} (hP : IsClosed P) {S₁ S₂ : Set A} (hsub : S₁ ⊆ S₂)
    (hnd : IsNowhereDense (S₁.domRestrict '' P)) :
    IsNowhereDense (S₂.domRestrict '' P) := by
  have hclosed₁ : IsClosed (S₁.domRestrict '' P) :=
    (hP.isCompact.image (Pi.continuous_domRestrict S₁)).isClosed
  have hclosed₂ : IsClosed (S₂.domRestrict '' P) :=
    (hP.isCompact.image (Pi.continuous_domRestrict S₂)).isClosed
  rw [hclosed₁.isNowhereDense_iff] at hnd
  rw [hclosed₂.isNowhereDense_iff, eq_empty_iff_forall_notMem]
  intro y hy
  have him : Set.domRestrict₂ hsub '' (S₂.domRestrict '' P) = S₁.domRestrict '' P := by
    ext z; simp only [Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, ⟨x, hxP, rfl⟩, rfl⟩; exact ⟨x, hxP, rfl⟩
    · rintro ⟨x, hxP, rfl⟩; exact ⟨S₂.domRestrict x, ⟨x, hxP, rfl⟩, rfl⟩
  have hy_int : Set.domRestrict₂ hsub y ∈ interior (S₁.domRestrict '' P) := by
    rw [← him]
    exact (isOpenMap_domRestrict₂ hsub).image_interior_subset (S₂.domRestrict '' P)
      (Set.mem_image_of_mem _ hy)
  rw [hnd] at hy_int
  exact hy_int

end ProjectionOpenAndMonotone

section IrreducibleRestriction

private lemma chain_finset_min {K : Type*} {c : Set (Set K)} (hchain : IsChain (· ⊆ ·) c)
    {s : Finset (Set K)} (hs : (↑s : Set (Set K)) ⊆ c) (hne : s.Nonempty) :
    ∃ F_min ∈ s, ∀ F ∈ s, F_min ⊆ F := by
  classical
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hne)
  | insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · exact ⟨a, Finset.mem_insert_self _ _, fun F hF ↦ (Finset.mem_singleton.mp hF) ▸ Subset.rfl⟩
    · obtain ⟨m, hm, hle⟩ := ih ((Finset.coe_subset.mpr (Finset.subset_insert _ _)).trans hs) hsne
      rcases hchain.total (hs (Finset.mem_insert_self _ _)) (hs (Finset.mem_insert_of_mem hm))
        with h | h
      · exact ⟨a, Finset.mem_insert_self _ _, fun F hF ↦ (Finset.mem_insert.mp hF).elim
          (· ▸ Subset.rfl) fun hFs ↦ h.trans (hle F hFs)⟩
      · exact ⟨m, Finset.mem_insert_of_mem hm, fun F hF ↦ (Finset.mem_insert.mp hF).elim
          (· ▸ h) (hle F)⟩

private theorem exists_isClosed_subset_isIrreducibleMap {K Y : Type*} [TopologicalSpace K]
    [TopologicalSpace Y] [CompactSpace K] [T2Space Y] {P : Set K} (hP : IsClosed P)
    {f : K → Y} (hf : Continuous f) (him : f '' P = Set.univ) :
    ∃ Q : Set K, Q ⊆ P ∧ IsClosed Q ∧ IsIrreducibleMap (fun q : ↥Q ↦ f q.1) := by
  classical
  let ℱ : Set (Set K) := {F : Set K | F ⊆ P ∧ IsClosed F ∧ f '' F = Set.univ}
  have hzorn : ∀ c ⊆ ℱ, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ ℱ, ∀ F ∈ c, lb ⊆ F := by
    intro c hc hchain ⟨F₀, hF₀⟩
    refine ⟨⋂₀ c, ⟨(sInter_subset_of_mem hF₀).trans (hc hF₀).1,
      isClosed_sInter fun F hF ↦ (hc hF).2.1, Subset.antisymm (subset_univ _) fun y _ ↦ ?_⟩,
      fun F hF ↦ sInter_subset_of_mem hF⟩
    have hinter : ((f ⁻¹' {y}) ∩ ⋂₀ c).Nonempty := by
      refine (isClosed_singleton.preimage hf).isCompact.nonempty_inter_sInter
        (fun F hF ↦ (hc hF).2.1) fun t htc htfin ↦ ?_
      rcases t.eq_empty_or_nonempty with rfl | htne
      · obtain ⟨k, -, hfk⟩ := (hc hF₀).2.2.symm ▸ Set.mem_univ y
        exact ⟨k, hfk, Set.mem_sInter.mpr fun _ h ↦ False.elim h⟩
      · obtain ⟨F_min, hF_mint, hF_min_le⟩ :=
          chain_finset_min hchain (by simpa using htc) (htfin.coe_toFinset.symm ▸ htne)
        obtain ⟨k, hkF, hfk⟩ := (hc (htc (htfin.mem_toFinset.mp hF_mint))).2.2.symm ▸ Set.mem_univ y
        exact ⟨k, hfk, Set.mem_sInter.mpr fun F hFt ↦ hF_min_le F (htfin.mem_toFinset.mpr hFt) hkF⟩
    rcases hinter with ⟨k, hfk, hkc⟩; exact ⟨k, hkc, hfk⟩
  obtain ⟨Q, hQP, hQmin⟩ := zorn_superset_nonempty ℱ hzorn P ⟨Subset.rfl, hP, him⟩
  have hQ_closed : IsClosed Q := hQmin.prop.2.1
  refine ⟨Q, hQP, hQ_closed, hf.comp continuous_subtype_val, fun y ↦ ?_, fun G hG hGim ↦ ?_⟩
  · obtain ⟨q, hqQ, hfq⟩ := hQmin.prop.2.2.symm ▸ Set.mem_univ y; exact ⟨⟨q, hqQ⟩, hfq⟩
  · let F : Set K := Subtype.val '' G
    have hFQ : F ⊆ Q := Subtype.coe_image_subset Q G
    have hQF : Q ⊆ F := hQmin.le_of_le ⟨hFQ.trans hQP,
      hQ_closed.isClosedEmbedding_subtypeVal.isClosedMap G hG,
      by ext y; simpa [F, Set.mem_image] using congr_arg (y ∈ ·) hGim⟩ hFQ
    ext ⟨q, hqQ⟩; simp only [Set.mem_univ, iff_true]
    obtain ⟨q', hq'G, hq'eq⟩ := hQF hqQ
    exact (Subtype.ext hq'eq : q' = ⟨q, hqQ⟩) ▸ hq'G

/-- Repaired fiber non-surjectivity lemma (Lemma 2.2): for a closed subset $P$ of a product
$X = \prod_{a \in A} F_a$ of nonempty compact metric spaces, a cardinal $\tau \ge \aleph_0$, and a
coordinate subset $C \subseteq A$ with $\#C < \tau$, if either $\aleph_0 < \tau$ or every factor
$F_a$ ($a \in C$) is finite, and every fiber $\pi_{A \setminus C}(P \cap \pi_C^{-1}(\{z\}))$
($z \in \pi_C(P)$) is $\tau$-negligible in $X_{A \setminus C}$, then
$\pi_{A \setminus C}(P) \ne X_{A \setminus C}$. -/
theorem exists_image_domRestrict_compl_ne_univ {A : Type u} {F : A → Type u}
    [∀ a, MetricSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, Nonempty (F a)]
    {P : Set (∀ a, F a)} (hP_closed : IsClosed P) {C : Set A} {tau : Cardinal.{u}}
    (hC : #C < tau) (htau : Cardinal.aleph0 ≤ tau)
    (htau_or : Cardinal.aleph0 < tau ∨ ∀ a ∈ C, Finite (F a))
    (hfiber : ∀ z ∈ C.domRestrict '' P,
      IsCardNegligible tau ((Cᶜ).domRestrict '' {x ∈ P | C.domRestrict x = z})) :
    (Cᶜ).domRestrict '' P ≠ Set.univ := by
  classical
  intro him
  let X_C := ∀ c : C, F c; let X_Cc := ∀ a : ↥(Cᶜ : Set A), F a
  obtain ⟨Q, hQP, hQ_closed, hQ_irr⟩ :=
    exists_isClosed_subset_isIrreducibleMap hP_closed (Pi.continuous_domRestrict Cᶜ) him
  have : CompactSpace ↥Q := isCompact_iff_compactSpace.mp hQ_closed.isCompact
  obtain ⟨q₀, hq₀⟩ : Q.Nonempty := by
    obtain ⟨w⟩ := (inferInstance : Nonempty X_Cc)
    obtain ⟨⟨q, hqQ⟩, -⟩ := hQ_irr.surjective w; exact ⟨q, hqQ⟩
  let z : X_C := C.domRestrict q₀
  let S_Q : Set ↥Q := {q : ↥Q | C.domRestrict q.1 = z}
  have hS_Q_closed : IsClosed S_Q :=
    isClosed_singleton.preimage ((Pi.continuous_domRestrict C).comp continuous_subtype_val)
  let p : ↥Q → ↥(C.domRestrict '' Q) := fun q ↦ ⟨C.domRestrict q.1, ⟨q.1, q.2, rfl⟩⟩
  have hp_cont : Continuous p :=
    ((Pi.continuous_domRestrict C).comp continuous_subtype_val).subtype_mk _
  let zZ : ↥(C.domRestrict '' Q) := ⟨z, ⟨q₀, hq₀, rfl⟩⟩
  have hfib_eq : p ⁻¹' {zZ} = S_Q := by ext ⟨q, _⟩; simp [p, zZ, S_Q, Subtype.ext_iff]
  have hpc_sub : pointCharacter zZ ≤ pointCharacter z := by
    obtain ⟨ℬ, ⟨hℬsub, hℬbase⟩, hℬcard⟩ := exists_eq_pointCharacter z
    refine (pointCharacter_le_of_isBase (ℬ := (Set.preimage Subtype.val) '' ℬ)
      (by rintro _ ⟨B, hB, rfl⟩; exact ⟨(hℬsub hB).1.preimage continuous_subtype_val, (hℬsub hB).2⟩)
      fun W ⟨hWo, hzW⟩ ↦ ?_).trans (Cardinal.mk_image_le.trans_eq hℬcard)
    obtain ⟨U, hUo, rfl⟩ := isOpen_induced_iff.mp hWo
    obtain ⟨B, hB, hBU⟩ := hℬbase U ⟨hUo, hzW⟩
    exact ⟨Subtype.val ⁻¹' B, mem_image_of_mem _ hB, Set.preimage_mono hBU⟩
  have hpc_lt : pointCharacter z < tau := by
    by_cases hgt : Cardinal.aleph0 < tau
    · exact (pointCharacter_pi_le_max_aleph0 z).trans_lt (max_lt hgt hC)
    · have htau_eq : tau = Cardinal.aleph0 := le_antisymm (le_of_not_gt hgt) htau
      have hfin : ∀ a ∈ C, Finite (F a) := htau_or.resolve_left hgt
      have : Finite ↥C := Cardinal.lt_aleph0_iff_finite.mp (htau_eq ▸ hC)
      have : ∀ c : C, Finite (F c.1) := fun c ↦ hfin c.1 c.2
      have : Finite X_C := Pi.finite; have : DiscreteTopology X_C := inferInstance
      have hle1 : pointCharacter z ≤ 1 := by
        simpa using pointCharacter_le_of_isBase (ℬ := {({z} : Set X_C)})
          (fun _ hU ↦ (Set.mem_singleton_iff.mp hU) ▸ ⟨isOpen_discrete _, rfl⟩)
          fun _ hW ↦ ⟨{z}, rfl, Set.singleton_subset_iff.mpr hW.2⟩
      exact hle1.trans_lt (Cardinal.one_lt_aleph0.trans_le htau)
  let g : ↥Q → X_Cc := fun q ↦ (Cᶜ).domRestrict q.1
  have hS_Q_ne : S_Q.Nonempty := ⟨⟨q₀, hq₀⟩, rfl⟩
  have hpi_lt : setPiCharacter (g '' S_Q) < tau := calc
    setPiCharacter (g '' S_Q) ≤ setPiCharacter S_Q :=
      setPiCharacter_image_le_of_isIrreducibleMap hQ_irr hS_Q_ne
    _ = setPiCharacter (p ⁻¹' {zZ}) := by rw [hfib_eq]
    _ ≤ pointCharacter zZ := setPiCharacter_preimage_singleton_le_pointCharacter hp_cont
      hp_cont.isClosedMap (fun ⟨_, q, hqQ, rfl⟩ ↦ ⟨⟨q, hqQ⟩, rfl⟩) zZ
    _ ≤ pointCharacter z := hpc_sub
    _ < tau := hpc_lt
  have hsub : g '' S_Q ⊆ (Cᶜ).domRestrict '' {x ∈ P | C.domRestrict x = z} := by
    rintro _ ⟨q, hq, rfl⟩; exact ⟨q.1, ⟨hQP q.2, hq⟩, rfl⟩
  exact not_le_of_gt hpi_lt ((isCardNegligible_iff_le_setPiCharacter
    (hS_Q_closed.isCompact.image hQ_irr.continuous).isClosed (hS_Q_ne.image g) htau).mp
      ((hfiber z ⟨q₀, hQP hq₀, rfl⟩).mono hsub))

end IrreducibleRestriction

section CoordinateReduction

private lemma exists_disjoint_finset_domRestrict_ne_univ {A : Type u} {F : A → Type u}
    [∀ a, MetricSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, Nonempty (F a)]
    {P : Set (∀ a, F a)} (hP_closed : IsClosed P) {tau : Cardinal.{u}}
    (hgt : Cardinal.aleph0 < tau) (hP_neg : IsCardNegligible tau P)
    {D : Set A} (hD : #D < tau) :
    ∃ K : Finset A, (K : Set A) ⊆ Dᶜ ∧ (K : Set A).domRestrict '' P ≠ Set.univ := by
  classical
  let X := ∀ a, F a
  have hfiber : ∀ z ∈ D.domRestrict '' P,
      IsCardNegligible tau ((Dᶜ).domRestrict '' {x ∈ P | D.domRestrict x = z}) := by
    intro z _; refine ⟨hP_neg.1, fun lam hlam ↦ eq_empty_iff_forall_notMem.mpr fun x' hx' ↦ ?_⟩
    rcases hx' with ⟨⟨x₁, ⟨hx₁P, hx₁D⟩, hx₁x'⟩, U, hUo, hUcard, hx'U, hUQ⟩
    obtain ⟨𝒱, h𝒱o, h𝒱card, h𝒱eq⟩ := exists_open_sInter_eq_preimage_domRestrict_singleton D z
    let 𝒲 : Set (Set X) := ((Set.preimage (Dᶜ).domRestrict) '' U) ∪ 𝒱
    have h𝒲o : ∀ w ∈ 𝒲, IsOpen w := by
      rintro w (⟨u, hu, rfl⟩ | hw)
      · exact (hUo u hu).preimage (Pi.continuous_domRestrict Dᶜ)
      · exact h𝒱o w hw
    have hx₁𝒲 : x₁ ∈ ⋂₀ 𝒲 := Set.mem_sInter.mpr fun w hw ↦ by
      rcases hw with ⟨u, hu, rfl⟩ | hw
      · change (Dᶜ).domRestrict x₁ ∈ u; rw [hx₁x']; exact hx'U u hu
      · exact (h𝒱eq.symm ▸ hx₁D : x₁ ∈ ⋂₀ 𝒱) w hw
    have h𝒲P : ⋂₀ 𝒲 ⊆ P := fun y hy ↦ by
      have hyU : (Dᶜ).domRestrict y ∈ ⋂₀ U := fun u hu ↦
        hy ((Dᶜ).domRestrict ⁻¹' u) (Or.inl ⟨u, hu, rfl⟩)
      have hyD : D.domRestrict y = z := by
        have hy𝒱 : y ∈ ⋂₀ 𝒱 := fun v hv ↦ hy v (Or.inr hv); rwa [h𝒱eq] at hy𝒱
      obtain ⟨p, ⟨hpP, hpD⟩, hpDc⟩ := hUQ hyU
      have hyp : y = p := funext fun a ↦ by
        by_cases ha : a ∈ D
        · exact (congr_fun hyD ⟨a, ha⟩).trans (congr_fun hpD ⟨a, ha⟩).symm
        · exact (congr_fun hpDc ⟨a, ha⟩).symm
      exact hyp ▸ hpP
    have h𝒲card : #𝒲 < tau := (Cardinal.mk_union_le _ _).trans_lt
      ((add_le_add Cardinal.mk_image_le le_rfl).trans_lt (Cardinal.add_lt_of_lt hP_neg.1
        (hUcard.trans_lt (max_lt (Cardinal.one_lt_aleph0.trans hgt) hlam))
        (h𝒱card.trans_lt (Cardinal.mul_lt_of_lt hP_neg.1 hD hgt))))
    have hx₁_int : x₁ ∈ cardInterior (#𝒲) P := ⟨hx₁P, 𝒲, h𝒲o, le_max_right 1 (#𝒲), hx₁𝒲, h𝒲P⟩
    rw [((isCardNegligible_iff tau P).mp hP_neg).2 (#𝒲) h𝒲card] at hx₁_int; exact hx₁_int
  have hne : (Dᶜ).domRestrict '' P ≠ Set.univ :=
    exists_image_domRestrict_compl_ne_univ hP_closed hD hP_neg.1 (Or.inl hgt) hfiber
  have hcomp_closed : IsClosed ((Dᶜ).domRestrict '' P) :=
    (hP_closed.isCompact.image (Pi.continuous_domRestrict Dᶜ)).isClosed
  obtain ⟨y₀, hy₀⟩ := Set.nonempty_compl.mpr hne
  obtain ⟨I, V, hV, hVsub⟩ := exists_finset_open_pi_subset hcomp_closed.isOpen_compl hy₀
  refine ⟨I.image Subtype.val, fun a ha ↦ ?_, fun huniv ↦ ?_⟩
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha); exact t.2
  · let x₀ : X := fun a ↦ if h : a ∈ Dᶜ then y₀ ⟨a, h⟩ else Classical.arbitrary (F a)
    obtain ⟨p, hpP, hpx⟩ := (huniv.symm ▸ Set.mem_univ _ :
      (I.image Subtype.val : Set A).domRestrict x₀ ∈ (I.image Subtype.val : Set A).domRestrict '' P)
    refine hVsub (fun t ht ↦ ?_) ⟨p, hpP, rfl⟩
    have htK : t.1 ∈ (I.image Subtype.val : Finset A) :=
      Finset.mem_image.mpr ⟨t, Finset.mem_coe.mp ht, rfl⟩
    have hpt : p t.1 = x₀ t.1 := congr_fun hpx ⟨t.1, htK⟩
    have hx₀t : x₀ t.1 = y₀ t := dite_eq_left t.2
    change p t.1 ∈ V t; rw [hpt, hx₀t]; exact (hV t).2

private lemma exists_closure_nowhereDense_of_aleph0_lt {A : Type u} {F : A → Type u}
    [∀ a, MetricSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, Nonempty (F a)]
    {P : Set (∀ a, F a)} (hP_closed : IsClosed P) {tau : Cardinal.{u}}
    (hgt : Cardinal.aleph0 < tau) (hP_neg : IsCardNegligible tau P)
    {C : Set A} (hC : #C < tau) (env : A → Set A)
    (henv : ∀ a, a ∈ env a ∧ (env a).Countable) :
    ∃ C_seq : ℕ → Finset A,
      let B := C ∪ ⋃ n : ℕ, ⋃ a ∈ C_seq n, env a
      C ⊆ B ∧ (B \ C).Countable ∧ IsNowhereDense ((B \ C).domRestrict '' P) := by
  classical
  let D_type := {D : Set A // #D < tau}
  let step : D_type → Finset A × D_type := fun D ↦
    let K := (exists_disjoint_finset_domRestrict_ne_univ hP_closed hgt hP_neg D.2).choose
    have hK_lt : #(⋃ a ∈ K, env a) < tau := (Cardinal.le_aleph0_iff_set_countable.mpr
      (K.finite_toSet.countable.biUnion fun a _ ↦ (henv a).2)).trans_lt hgt
    (K, ⟨D.1 ∪ ⋃ a ∈ K, env a,
      (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hP_neg.1 D.2 hK_lt)⟩)
  let D_seq : ℕ → D_type := Nat.rec ⟨C, hC⟩ fun _ d ↦ (step d).2
  let C_seq : ℕ → Finset A := fun n ↦ (step (D_seq n)).1
  have hC_sub : ∀ n, (C_seq n : Set A) ⊆ (D_seq n).1ᶜ := fun n ↦
    (exists_disjoint_finset_domRestrict_ne_univ hP_closed hgt hP_neg (D_seq n).2).choose_spec.1
  have hC_ne : ∀ n, (C_seq n : Set A).domRestrict '' P ≠ Set.univ := fun n ↦
    (exists_disjoint_finset_domRestrict_ne_univ hP_closed hgt hP_neg (D_seq n).2).choose_spec.2
  have hD_mono : ∀ {m n}, m ≤ n → (D_seq m).1 ⊆ (D_seq n).1 := fun hmn ↦ by
    induction hmn with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans Set.subset_union_left
  let B : Set A := C ∪ ⋃ n : ℕ, ⋃ a ∈ C_seq n, env a
  have hC_BC : ∀ n, (C_seq n : Set A) ⊆ B \ C := fun n a ha ↦
    ⟨Or.inr (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr ⟨a, ha, (henv a).1⟩⟩),
      fun haC ↦ hC_sub n ha (hD_mono (Nat.zero_le n) haC)⟩
  have hC_disj : ∀ {m n}, m ≠ n → Disjoint (C_seq m : Set A) (C_seq n : Set A) := by
    intro m n hne; wlog hlt : m < n generalizing m n
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    exact Set.disjoint_left.mpr fun a ham han ↦
      hC_sub n han (hD_mono hlt (Or.inr (Set.mem_iUnion₂.mpr ⟨a, ham, (henv a).1⟩)))
  have hclosed : IsClosed ((B \ C).domRestrict '' P) :=
    (hP_closed.isCompact.image (Pi.continuous_domRestrict (B \ C))).isClosed
  refine ⟨C_seq, Set.subset_union_left, (Set.countable_iUnion fun n ↦
    (C_seq n).finite_toSet.countable.biUnion fun a _ ↦ (henv a).2).mono
      fun _ ⟨haB, haC⟩ ↦ haB.resolve_left haC, hclosed.isNowhereDense_iff.mpr ?_⟩
  rw [eq_empty_iff_forall_notMem]; intro y hy
  obtain ⟨L, w, hV, hLsub⟩ := exists_finset_open_pi_subset isOpen_interior hy
  let L' : Finset A := L.image Subtype.val
  have hex_n : ∃ n : ℕ, Disjoint (C_seq n : Set A) (L' : Set A) := by
    by_contra! hno
    choose f hfC hfL using fun n ↦ Set.not_disjoint_iff.mp (hno n)
    have hinj : Function.Injective (fun n : ℕ ↦ (⟨f n, hfL n⟩ : ↥(L' : Set A))) :=
      fun m n h ↦ by
        by_contra hne; have hfeq : f m = f n := congr_arg Subtype.val h
        exact Set.disjoint_left.mp (hC_disj hne) (hfC m) (hfeq ▸ hfC n)
    exact absurd (Finite.of_injective _ hinj) (not_finite_iff_infinite.mpr inferInstance)
  obtain ⟨n, hdisj⟩ := hex_n
  obtain ⟨z₀, hz₀⟩ := Set.nonempty_compl.mpr (hC_ne n)
  let y' : ∀ b : ↥(B \ C), F b.1 := fun b ↦ if h : b.1 ∈ C_seq n then z₀ ⟨b.1, h⟩ else y b
  have hy'_mem : y' ∈ Set.pi (↑L) w := fun b hb ↦ by
    have hbCn : b.1 ∉ C_seq n := fun h ↦
      Set.disjoint_left.mp hdisj h (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hb))
    simpa [y', hbCn] using (hV b).2
  obtain ⟨p, hpP, hpy'⟩ := interior_subset (hLsub hy'_mem)
  refine hz₀ ⟨p, hpP, by
    ext ⟨a, ha⟩
    have ha' : a ∈ C_seq n := Finset.mem_coe.mp ha
    have hpy'_a : (B \ C).domRestrict p ⟨a, hC_BC n ha⟩ = y' ⟨a, hC_BC n ha⟩ :=
      congr_fun hpy' ⟨a, hC_BC n ha⟩
    change p a = z₀ ⟨a, ha⟩
    dsimp only [y'] at hpy'_a; rwa [dite_eq_left ha'] at hpy'_a⟩

private lemma exists_countable_exhaust_step {A : Type u} {F : A → Type u}
    [∀ a, MetricSpace (F a)] [∀ a, Nonempty (F a)] (hfin : ∀ a, Finite (F a))
    {C : Set A} {Q : Set (∀ a : ↥(Cᶜ : Set A), F a.1)}
    (hQ_closed : IsClosed Q) (hQ_int : interior Q = ∅)
    (env : A → Set A) (henv : ∀ a, a ∈ env a ∧ (env a).Countable)
    (E : Set ↥(Cᶜ : Set A)) (hE : E.Countable) :
    ∃ (E' : Set ↥(Cᶜ : Set A)) (J : ℕ → Finset A),
      E ⊆ E' ∧ E'.Countable ∧
      E' = E ∪ Subtype.val ⁻¹' (⋃ m : ℕ, ⋃ a ∈ J m, env a) ∧
      (∀ m, (J m : Set A) ⊆ Subtype.val '' E') ∧
      ∀ (L : Finset ↥E) (c : ∀ i : L, F i.1.1),
        ∃ (m : ℕ) (x : ∀ a : ↥(Cᶜ : Set A), F a.1), (∀ i : L, x i.1.1 = c i) ∧
          ∀ y : ∀ a : ↥(Cᶜ : Set A), F a.1,
            (∀ a ∈ J m, ∀ ha : a ∈ Cᶜ, y ⟨a, ha⟩ = x ⟨a, ha⟩) → y ∉ Q := by
  classical
  have : Countable ↥E := hE.to_subtype
  have : ∀ a, Finite (F a) := hfin
  have : ∀ a, DiscreteTopology (F a) := fun _ ↦ inferInstance
  let Idx := Σ L : Finset ↥E, (∀ i : L, F i.1.1)
  have : Nonempty Idx := ⟨⟨∅, fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)⟩⟩
  obtain ⟨u, hu⟩ := exists_surjective_nat Idx
  have hpick : ∀ p : Idx, ∃ (K : Finset ↥(Cᶜ : Set A)) (x : ∀ a : ↥(Cᶜ : Set A), F a.1),
      (∀ i : p.1, x i.1.1 = p.2 i) ∧ ∀ y, (∀ k ∈ K, y k = x k) → y ∉ Q := by
    rintro ⟨L, c⟩
    let U : Set (∀ a : ↥(Cᶜ : Set A), F a.1) := {x | ∀ i : L, x i.1.1 = c i}
    have hUo : IsOpen U := by
      have heq : U = ⋂ i : L, (fun x : ∀ a : ↥(Cᶜ : Set A), F a.1 ↦ x i.1.1) ⁻¹' {c i} := by
        ext x; simp [U]
      rw [heq]
      exact isOpen_iInter_of_finite fun i ↦ (isOpen_discrete _).preimage (continuous_apply _)
    have hUne : U.Nonempty := ⟨fun a ↦ if ha : a ∈ E then
        (if hL : ⟨a, ha⟩ ∈ L then c ⟨⟨a, ha⟩, hL⟩ else Classical.arbitrary _)
      else Classical.arbitrary _, fun i ↦ by dsimp only; rw [dite_eq_left i.1.2, dite_eq_left i.2]⟩
    have hUQ : (U \ Q).Nonempty := by
      by_contra hE_emp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hE_emp
      have hsub : U ⊆ interior Q := interior_maximal hE_emp hUo
      rw [hQ_int] at hsub; obtain ⟨x, hx⟩ := hUne; exact hsub hx
    obtain ⟨x_u, hx_u⟩ := hUQ
    obtain ⟨K, V, hV, hVsub⟩ := exists_finset_open_pi_subset (hUo.sdiff hQ_closed) hx_u
    exact ⟨K, x_u, hx_u.1, fun y hy ↦
      (hVsub fun k hk ↦ (hy k (Finset.mem_coe.mp hk)).symm ▸ (hV k).2).2⟩
  choose K_fn x_fn hx_agree hx_out using hpick
  let J : ℕ → Finset A := fun m ↦ (K_fn (u m)).image Subtype.val
  let E' : Set ↥(Cᶜ : Set A) := E ∪ Subtype.val ⁻¹' (⋃ m : ℕ, ⋃ a ∈ J m, env a)
  refine ⟨E', J, Set.subset_union_left,
    hE.union ((Set.countable_iUnion fun m ↦
      (J m).finite_toSet.countable.biUnion fun a _ ↦ (henv a).2).preimage
        Subtype.coe_injective), rfl, ?_, ?_⟩
  · rintro m a ha; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    exact ⟨k, Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion₂.mpr ⟨k.1, ha, (henv k.1).1⟩⟩), rfl⟩
  · intro L c; obtain ⟨m, hm⟩ := hu ⟨L, c⟩
    refine ⟨m, x_fn ⟨L, c⟩, hx_agree ⟨L, c⟩, fun y hy ↦
      hx_out ⟨L, c⟩ y fun k hk ↦ ?_⟩
    have hkm : k.1 ∈ J m := by dsimp only [J]; rw [hm]; exact Finset.mem_image_of_mem _ hk
    exact hy k.1 hkm k.2

private lemma exists_closure_nowhereDense_of_finite_factors {A : Type u} {F : A → Type u}
    [∀ a, MetricSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, Nonempty (F a)]
    (hfin : ∀ a, Finite (F a)) {P : Set (∀ a, F a)} (hP_closed : IsClosed P)
    (hP_neg : IsCardNegligible Cardinal.aleph0 P) {C : Set A} (hC : #C < Cardinal.aleph0)
    (env : A → Set A) (henv : ∀ a, a ∈ env a ∧ (env a).Countable) :
    ∃ C_seq : ℕ → Finset A,
      let B := C ∪ ⋃ n : ℕ, ⋃ a ∈ C_seq n, env a
      C ⊆ B ∧ (B \ C).Countable ∧ IsNowhereDense ((B \ C).domRestrict '' P) := by
  classical
  have : Finite ↥C := Cardinal.lt_aleph0_iff_finite.mp hC
  have : ∀ c : C, Finite (F c.1) := fun c ↦ hfin c.1
  have : Finite (∀ c : C, F c.1) := Pi.finite
  let X_Cc := ∀ a : ↥(Cᶜ : Set A), F a.1
  let Q : Set X_Cc := (Cᶜ).domRestrict '' P
  have hQ_closed : IsClosed Q := (hP_closed.isCompact.image (Pi.continuous_domRestrict Cᶜ)).isClosed
  have hQz_nd : ∀ z : ∀ c : C, F c.1,
      IsNowhereDense ((Cᶜ).domRestrict '' {x ∈ P | C.domRestrict x = z}) := fun z ↦ by
    let Qz : Set X_Cc := (Cᶜ).domRestrict '' {x ∈ P | C.domRestrict x = z}
    have hQz_closed : IsClosed Qz := ((hP_closed.inter (isClosed_singleton.preimage
      (Pi.continuous_domRestrict C))).isCompact.image (Pi.continuous_domRestrict Cᶜ)).isClosed
    rw [hQz_closed.isNowhereDense_iff, eq_empty_iff_forall_notMem]; intro y hy
    let W' : Set (∀ a, F a) := (Cᶜ).domRestrict ⁻¹' interior Qz ∩ C.domRestrict ⁻¹' {z}
    have hW'_open : IsOpen W' := (isOpen_interior.preimage (Pi.continuous_domRestrict Cᶜ)).inter
      ((isOpen_discrete {z}).preimage (Pi.continuous_domRestrict C))
    have hW'_sub : W' ⊆ P := fun x hx ↦ by
      obtain ⟨p, ⟨hpP, hpz⟩, hpx⟩ := interior_subset hx.1
      have hyp : x = p := funext fun a ↦ by
        by_cases ha : a ∈ C
        · exact (congr_fun hx.2 ⟨a, ha⟩).trans (congr_fun hpz ⟨a, ha⟩).symm
        · exact (congr_fun hpx ⟨a, ha⟩).symm
      exact hyp ▸ hpP
    let x₀ : ∀ a, F a := fun a ↦ if ha : a ∈ C then z ⟨a, ha⟩ else y ⟨a, ha⟩
    have hres : (Cᶜ).domRestrict x₀ = y := by ext ⟨a, ha⟩; exact dite_eq_right ha
    have hx₀ : x₀ ∈ W' := ⟨by change (Cᶜ).domRestrict x₀ ∈ interior Qz; rw [hres]; exact hy,
      by ext ⟨a, ha⟩; exact dite_eq_left ha⟩
    exact (hP_neg.interior_eq_empty ▸ interior_maximal hW'_sub hW'_open hx₀ : x₀ ∈ (∅ : Set _))
  have hQ_int : interior Q = ∅ := by
    have hQeq : Q = ⋃ z : ∀ c : C, F c.1, (Cᶜ).domRestrict '' {x ∈ P | C.domRestrict x = z} := by
      ext y; simp only [Q, Set.mem_image, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨C.domRestrict x, x, ⟨hx, rfl⟩, hxy⟩,
        fun ⟨_, x, ⟨hx, _⟩, hxy⟩ ↦ ⟨x, hx, hxy⟩⟩
    exact hQ_closed.isNowhereDense_iff.mp (hQeq ▸ IsNowhereDense.iUnion hQz_nd)
  let stepData := fun E : {E : Set ↥(Cᶜ : Set A) // E.Countable} ↦
    exists_countable_exhaust_step hfin hQ_closed hQ_int env henv E.1 E.2
  let E_seq : ℕ → {E : Set ↥(Cᶜ : Set A) // E.Countable} :=
    Nat.rec ⟨∅, Set.countable_empty⟩ fun _ e ↦
      ⟨(stepData e).choose, (stepData e).choose_spec.choose_spec.2.1⟩
  let J_seq : ℕ → ℕ → Finset A := fun n ↦ (stepData (E_seq n)).choose_spec.choose
  let C_seq : ℕ → Finset A := fun k ↦ J_seq (Nat.unpair k).1 (Nat.unpair k).2
  let B : Set A := C ∪ ⋃ k : ℕ, ⋃ a ∈ C_seq k, env a
  have hE_mono : ∀ {m n}, m ≤ n → (E_seq m).1 ⊆ (E_seq n).1 := by
    intro m n hmn; induction hmn with
    | refl => exact Subset.rfl
    | @step k _ ih => exact ih.trans (stepData (E_seq k)).choose_spec.choose_spec.1
  have hE_sub : ∀ n, Subtype.val '' (E_seq n).1 ⊆ B \ C := fun n ↦ by
    induction n with
    | zero => simp [E_seq]
    | succ n ih =>
      rintro _ ⟨a', ha', rfl⟩
      have heq := (stepData (E_seq n)).choose_spec.choose_spec.2.2.1
      change a' ∈ (stepData (E_seq n)).choose at ha'; rw [heq] at ha'
      rcases ha' with ha'E | ha'U
      · exact ih ⟨a', ha'E, rfl⟩
      · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha'U
        exact ⟨Or.inr (Set.mem_iUnion.mpr ⟨Nat.pair n m, by simpa [C_seq] using hm⟩), a'.2⟩
  have hE_inf_eq : Subtype.val '' (⋃ n : ℕ, (E_seq n).1) = B \ C := by
    refine Subset.antisymm ?_ fun a ⟨haB, haC⟩ ↦ ?_
    · rintro _ ⟨a', ha', rfl⟩; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha'; exact hE_sub n ⟨a', hn, rfl⟩
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (haB.resolve_left haC)
      have ha' : (⟨a, haC⟩ : ↥(Cᶜ : Set A)) ∈ (E_seq ((Nat.unpair k).1 + 1)).1 := by
        have heq := (stepData (E_seq (Nat.unpair k).1)).choose_spec.choose_spec.2.2.1
        change (⟨a, haC⟩ : ↥(Cᶜ : Set A)) ∈ (stepData (E_seq (Nat.unpair k).1)).choose
        rw [heq]; exact Or.inr (Set.mem_iUnion.mpr ⟨(Nat.unpair k).2, hk⟩)
      exact ⟨⟨a, haC⟩, Set.mem_iUnion.mpr ⟨(Nat.unpair k).1 + 1, ha'⟩, rfl⟩
  have hclosed : IsClosed ((B \ C).domRestrict '' P) :=
    (hP_closed.isCompact.image (Pi.continuous_domRestrict (B \ C))).isClosed
  refine ⟨C_seq, Set.subset_union_left, (Set.countable_iUnion fun k ↦
    (C_seq k).finite_toSet.countable.biUnion fun a _ ↦ (henv a).2).mono
      fun _ ⟨haB, haC⟩ ↦ haB.resolve_left haC, hclosed.isNowhereDense_iff.mpr ?_⟩
  rw [eq_empty_iff_forall_notMem]; intro y hy
  obtain ⟨L₀, w, hV, hLsub⟩ := exists_finset_open_pi_subset isOpen_interior hy
  have hLn : ∀ b : ↥L₀, ∃ n : ℕ, (⟨b.1.1, b.1.2.2⟩ : ↥(Cᶜ : Set A)) ∈ (E_seq n).1 := fun b ↦ by
    have hb_mem : b.1.1 ∈ Subtype.val '' (⋃ n : ℕ, (E_seq n).1) := hE_inf_eq.symm ▸ b.1.2
    obtain ⟨a', ha', ha'eq⟩ := hb_mem; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha'
    exact ⟨n, (Subtype.ext ha'eq : a' = ⟨b.1.1, b.1.2.2⟩) ▸ hn⟩
  choose fn hfn using hLn
  let n : ℕ := L₀.attach.sup fn
  have hLn_mem : ∀ b ∈ L₀, (⟨b.1, b.2.2⟩ : ↥(Cᶜ : Set A)) ∈ (E_seq n).1 := fun b hb ↦
    hE_mono (Finset.le_sup (f := fn) (Finset.mem_attach L₀ ⟨b, hb⟩)) (hfn ⟨b, hb⟩)
  let L : Finset ↥((E_seq n).1) := L₀.attach.image fun b ↦ ⟨⟨b.1.1, b.1.2.2⟩, hLn_mem b.1 b.2⟩
  let c : ∀ i : L, F i.1.1.1 := fun i ↦ y ⟨i.1.1.1, hE_sub n ⟨i.1.1, i.1.2, rfl⟩⟩
  obtain ⟨m, x_good, hxc, hxdisj⟩ := (stepData (E_seq n)).choose_spec.choose_spec.2.2.2.2 L c
  let y' : ∀ b : ↥(B \ C), F b.1 := fun b ↦ x_good ⟨b.1, b.2.2⟩
  have hy'_mem : y' ∈ Set.pi (↑L₀) w := fun b hb ↦ by
    let i : L :=
      ⟨⟨⟨b.1, b.2.2⟩, hLn_mem b hb⟩, Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩⟩
    have hyeq : y' b = y b := hxc i; rw [hyeq]; exact (hV b).2
  obtain ⟨p, hpP, hpy'⟩ := interior_subset (hLsub hy'_mem)
  refine hxdisj ((Cᶜ).domRestrict p) (fun a haJ haCc ↦ ?_) ⟨p, hpP, rfl⟩
  have haE : ⟨a, haCc⟩ ∈ (E_seq (n + 1)).1 := by
    obtain ⟨a', ha', ha'eq⟩ := (stepData (E_seq n)).choose_spec.choose_spec.2.2.2.1 m haJ
    exact (Subtype.ext ha'eq : a' = ⟨a, haCc⟩) ▸ ha'
  exact congr_fun hpy' ⟨a, hE_sub (n + 1) ⟨⟨a, haCc⟩, haE, rfl⟩⟩

/-- Repaired closure-operator coordinate reduction theorem: for a closed $\tau$-negligible
subset $P$ of a product $X = \prod_{a \in A} F_a$ of nonempty compact metric spaces with
$\aleph_0 < \tau \lor \forall a,\, \mathrm{Finite}\,(F\,a)$, a subset $C \subseteq A$ with
$\#C < \tau$, and an enclosure map $\mathrm{env} : A \to \mathcal{P}(A)$ assigning a countable
set containing $a$ to each $a \in A$, there exists a sequence $(C_n)_{n \in \mathbb{N}}$ of
finite subsets of $A$ such that $B = C \cup \bigcup_{n \in \mathbb{N}} \bigcup_{a \in C_n}
\mathrm{env}(a)$ satisfies $C \subseteq B$, $B \setminus C$ is countable, and
$\pi_{B \setminus C}(P)$ is nowhere dense in $\prod_{b \in B \setminus C} F_b$. -/
theorem exists_closure_nowhereDense_image_domRestrict {A : Type u} {F : A → Type u}
    [∀ a, MetricSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, Nonempty (F a)]
    {P : Set (∀ a, F a)} (hP_closed : IsClosed P) {tau : Cardinal.{u}}
    (htau_or : Cardinal.aleph0 < tau ∨ ∀ a, Finite (F a))
    (hP_neg : IsCardNegligible tau P) {C : Set A} (hC : #C < tau)
    (env : A → Set A) (henv : ∀ a, a ∈ env a ∧ (env a).Countable) :
    ∃ C_seq : ℕ → Finset A,
      let B := C ∪ ⋃ n : ℕ, ⋃ a ∈ C_seq n, env a
      C ⊆ B ∧ (B \ C).Countable ∧ IsNowhereDense ((B \ C).domRestrict '' P) := by
  by_cases hgt : Cardinal.aleph0 < tau
  · exact exists_closure_nowhereDense_of_aleph0_lt hP_closed hgt hP_neg hC env henv
  · have htau_eq : tau = Cardinal.aleph0 := le_antisymm (le_of_not_gt hgt) hP_neg.1
    exact exists_closure_nowhereDense_of_finite_factors (htau_or.resolve_left hgt) hP_closed
      (htau_eq ▸ hP_neg) (htau_eq ▸ hC) env henv

/-- Repaired coordinate reduction corollary (plain form): for a closed $\tau$-negligible subset
$P$ of a product $X = \prod_{a \in A} F_a$ of nonempty compact metric spaces with
$\aleph_0 < \tau \lor \forall a,\, \mathrm{Finite}\,(F\,a)$ and a subset $C \subseteq A$ with
$\#C < \tau$, there exists $B \subseteq A$ containing $C$ such that $B \setminus C$ is countable
and $\pi_{B \setminus C}(P)$ is nowhere dense in $\prod_{b \in B \setminus C} F_b$. -/
theorem exists_countable_diff_nowhereDense_image_domRestrict {A : Type u} {F : A → Type u}
    [∀ a, MetricSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, Nonempty (F a)]
    {P : Set (∀ a, F a)} (hP_closed : IsClosed P) {tau : Cardinal.{u}}
    (htau_or : Cardinal.aleph0 < tau ∨ ∀ a, Finite (F a))
    (hP_neg : IsCardNegligible tau P) {C : Set A} (hC : #C < tau) :
    ∃ B : Set A, C ⊆ B ∧ (B \ C).Countable ∧ IsNowhereDense ((B \ C).domRestrict '' P) := by
  obtain ⟨C_seq, hCB, hBC, hnd⟩ := exists_closure_nowhereDense_image_domRestrict
    hP_closed htau_or hP_neg hC (fun a ↦ {a}) (fun a ↦ ⟨rfl, Set.countable_singleton a⟩)
  exact ⟨_, hCB, hBC, hnd⟩

/-- Repaired $f$-admissible coordinate reduction corollary (Corollary 2.3): for a homeomorphism
$f : P \simeqₜ K$ from a closed subset $P$ onto a subset $K$ of a product of nonempty compact
metric spaces, an $f$-admissible coordinate set $C \subseteq A$ with $\#C < \tau$, and
$\tau$-negligible $P$ (with $\aleph_0 < \tau \lor \forall a,\, \mathrm{Finite}\,(F\,a)$), there
exists an $f$-admissible set $B \supseteq C$ with $B \setminus C$ countable and
$\pi_{B \setminus C}(P)$ nowhere dense. -/
theorem exists_countable_diff_nowhereDense_isHomeoAdmissible {A : Type u} {F : A → Type u}
    [∀ a, MetricSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, Nonempty (F a)]
    {P K : Set (∀ a, F a)} (hP_closed : IsClosed P)
    (f : P ≃ₜ K) {tau : Cardinal.{u}}
    (htau_or : Cardinal.aleph0 < tau ∨ ∀ a, Finite (F a))
    (hP_neg : IsCardNegligible tau P) {C : Set A} (hC : #C < tau)
    (hC_adm : IsHomeoAdmissible f C) :
    ∃ B : Set A, C ⊆ B ∧ (B \ C).Countable ∧ IsHomeoAdmissible f B ∧
      IsNowhereDense ((B \ C).domRestrict '' P) := by
  classical
  have _ : CompactSpace P := isCompact_iff_compactSpace.mp hP_closed.isCompact
  have _ : CompactSpace K := f.compactSpace
  have hK_closed : IsClosed K := (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  have henv : ∀ a : A, ∃ E : Set A, E.Countable ∧ a ∈ E ∧ IsHomeoAdmissible f E := fun a ↦
    let ⟨E, hEc, haE, hEa⟩ :=
      exists_countable_isHomeoAdmissible hP_closed hK_closed f (Set.countable_singleton a)
    ⟨E, hEc, haE rfl, hEa⟩
  choose env henv_cnt ha_env henv_adm using henv
  obtain ⟨C_seq, hCB, hBC, hnd⟩ := exists_closure_nowhereDense_image_domRestrict
    hP_closed htau_or hP_neg hC env fun a ↦ ⟨ha_env a, henv_cnt a⟩
  refine ⟨C ∪ ⋃ n : ℕ, ⋃ a ∈ C_seq n, env a, hCB, hBC, ?_, hnd⟩
  have heq : (C ∪ ⋃ n : ℕ, ⋃ a ∈ C_seq n, env a) =
      ⋃₀ (insert C (Set.range fun p : Σ n : ℕ, ↥(C_seq n) ↦ env p.2.1)) := by
    ext a
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_sUnion, Set.mem_insert_iff,
      Set.mem_range, Sigma.exists, exists_prop]
    constructor
    · rintro (haC | ⟨n, a', ha', hae⟩)
      · exact ⟨C, Or.inl rfl, haC⟩
      · exact ⟨env a', Or.inr ⟨n, ⟨a', ha'⟩, rfl⟩, hae⟩
    · rintro ⟨S, rfl | ⟨n, ⟨a', ha'⟩, rfl⟩, haS⟩
      · exact Or.inl haS
      · exact Or.inr ⟨n, a', ha', haS⟩
  rw [heq]
  refine isHomeoAdmissible_sUnion hP_closed hK_closed ?_
  rintro S (rfl | ⟨p, rfl⟩)
  · exact hC_adm
  · exact henv_adm p.2.1

/-- Simultaneous $f$-admissible coordinate reduction for both $P$ and $K$: when both $P$ and $K$
are closed and $\tau$-negligible and $C \subseteq A$ is $f$-admissible with $\#C < \tau$, there
exists an $f$-admissible set $B \supseteq C$ with $B \setminus C$ countable such that both
$\pi_{B \setminus C}(P)$ and $\pi_{B \setminus C}(K)$ are nowhere dense. -/
theorem exists_countable_diff_both_nowhereDense_isHomeoAdmissible {A : Type u} {F : A → Type u}
    [∀ a, MetricSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, Nonempty (F a)]
    {P K : Set (∀ a, F a)} (hP_closed : IsClosed P) (hK_closed : IsClosed K)
    (f : P ≃ₜ K) {tau : Cardinal.{u}}
    (htau_or : Cardinal.aleph0 < tau ∨ ∀ a, Finite (F a))
    (hP_neg : IsCardNegligible tau P) (hK_neg : IsCardNegligible tau K)
    {C : Set A} (hC : #C < tau) (hC_adm : IsHomeoAdmissible f C) :
    ∃ B : Set A, C ⊆ B ∧ (B \ C).Countable ∧ IsHomeoAdmissible f B ∧
      IsNowhereDense ((B \ C).domRestrict '' P) ∧ IsNowhereDense ((B \ C).domRestrict '' K) := by
  classical
  obtain ⟨B₁, hCB₁, hB₁C, hB₁_adm, hndP₁⟩ := exists_countable_diff_nowhereDense_isHomeoAdmissible
    hP_closed f htau_or hP_neg hC hC_adm
  obtain ⟨B₂, hCB₂, hB₂C, hB₂_adm, hndK₂⟩ := exists_countable_diff_nowhereDense_isHomeoAdmissible
    hK_closed f.symm htau_or hK_neg hC hC_adm.symm
  have henv : ∀ a : A, ∃ E : Set A, E.Countable ∧ a ∈ E ∧ IsHomeoAdmissible f E := fun a ↦
    let ⟨E, hEc, haE, hEa⟩ :=
      exists_countable_isHomeoAdmissible hP_closed hK_closed f (Set.countable_singleton a)
    ⟨E, hEc, haE rfl, hEa⟩
  choose env henv_cnt _ henv_adm using henv
  let E₀ : Set A := (B₁ \ C) ∪ (B₂ \ C)
  have hE₀ : E₀.Countable := hB₁C.union hB₂C
  let B : Set A := (B₁ ∪ B₂) ∪ ⋃ a ∈ E₀, env a
  have hCB : C ⊆ B := hCB₁.trans (Set.subset_union_left.trans Set.subset_union_left)
  have hB₁B : B₁ ⊆ B := Set.subset_union_left.trans Set.subset_union_left
  have hB₂B : B₂ ⊆ B := Set.subset_union_right.trans Set.subset_union_left
  have hBC : (B \ C).Countable := by
    have hsub : B \ C ⊆ E₀ ∪ ⋃ a ∈ E₀, env a := by
      rintro a ⟨(ha12 | haU), haC⟩
      · rcases ha12 with h1 | h2
        · exact Or.inl (Or.inl ⟨h1, haC⟩)
        · exact Or.inl (Or.inr ⟨h2, haC⟩)
      · exact Or.inr haU
    exact (hE₀.union (hE₀.biUnion fun a _ ↦ henv_cnt a)).mono hsub
  have hBadm : IsHomeoAdmissible f B := by
    have heq : B = ⋃₀ ({B₁, B₂} ∪ Set.range fun a : ↥E₀ ↦ env a.1) := by
      ext a
      simp only [B, Set.mem_union, Set.mem_iUnion, Set.mem_sUnion, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_range, Subtype.exists, exists_prop]
      constructor
      · rintro ((h1 | h2) | ⟨b, hb, hab⟩)
        · exact ⟨B₁, Or.inl (Or.inl rfl), h1⟩
        · exact ⟨B₂, Or.inl (Or.inr rfl), h2⟩
        · exact ⟨env b, Or.inr ⟨b, hb, rfl⟩, hab⟩
      · rintro ⟨S, (rfl | rfl) | ⟨b, hb, rfl⟩, haS⟩
        · exact Or.inl (Or.inl haS)
        · exact Or.inl (Or.inr haS)
        · exact Or.inr ⟨b, hb, haS⟩
    rw [heq]
    refine isHomeoAdmissible_sUnion hP_closed hK_closed ?_
    rintro S ((rfl | rfl) | ⟨a, rfl⟩)
    · exact hB₁_adm
    · exact hB₂_adm.symm
    · exact henv_adm a.1
  exact ⟨B, hCB, hBC, hBadm,
    isNowhereDense_image_domRestrict_of_subset hP_closed (Set.sdiff_subset_sdiff_left hB₁B) hndP₁,
    isNowhereDense_image_domRestrict_of_subset hK_closed (Set.sdiff_subset_sdiff_left hB₂B) hndK₂⟩

end CoordinateReduction

end Papers.arxiv_2109_07214
