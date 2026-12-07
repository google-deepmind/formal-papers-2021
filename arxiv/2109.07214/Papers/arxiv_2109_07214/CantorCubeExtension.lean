/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Ordinal
public import Papers.arxiv_2109_07214.Negligible

import PaperLib.Topology.Cardinal.EfimovSupport
import PaperLib.Topology.Cardinal.Tightness
import PaperLib.Topology.Homeomorph.KnasterReichbach
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Urysohn
import Papers.arxiv_2109_07214.FiberExtensionProduct
import Papers.arxiv_2109_07214.HomeoAdmissible
import Papers.arxiv_2109_07214.HomeomorphExtensor
import Papers.arxiv_2109_07214.HomeomorphTowerRec
import Papers.arxiv_2109_07214.NowhereDenseSupport
import Papers.arxiv_2109_07214.TransfiniteTower

/-!
# Extending Homeomorphisms Between Closed Negligible Subsets of Cantor Cubes

This module proves the main extension theorems on Cantor cubes $D^\tau \cong (A \to \mathrm{Bool})$
of `arXiv:2109.07214`:
1. **Theorem 4.1** (`exists_homeomorph_cantorCube_extend_of_isCardNegligible`): any homeomorphism
   $f : P \simeqₜ K$ between closed $\lambda$-negligible subsets $P, K \subseteq (A \to
   \mathrm{Bool})$ with $\lambda \le \#A$, $P = P^{(\lambda)}$, and $K = K^{(\lambda)}$ extends to
   an autohomeomorphism of $A \to \mathrm{Bool}$.
2. **Theorem 1.2 (``)** (`exists_homeomorph_cantorCube_extend_of_isNegligible`): any
   homeomorphism between closed negligible subsets of an infinite Cantor cube extends to an
   autohomeomorphism of the whole cube.
3. **Corollary 1.3** (`exists_homeomorph_cantorCube_extend_of_topologicalWeight_lt`): any
   homeomorphism between closed subsets of weight $< \#A$ extends to an autohomeomorphism.
4. **Joint non-vacuity**: `exists_nontrivial_cantorCube_extension_witness` (Theorem 1.2 on
   $\omega_1 \to \mathrm{Bool}$) and `exists_nontrivial_cardNegligible_lt_extension_witness`
   (strict $\lambda = \aleph_0 < \aleph_1 = \#A$ regime of Theorem 4.1).

## Main declarations

- `Papers.arxiv_2109_07214.cardInterior_topologicalWeight_eq_self`
- `Papers.arxiv_2109_07214.exists_homeomorph_cantorCube_extend_of_isCardNegligible` (Theorem 4.1)
- `Papers.arxiv_2109_07214.exists_homeomorph_cantorCube_extend_of_isNegligible` (Theorem 1.2)
- `Papers.arxiv_2109_07214.exists_homeomorph_cantorCube_extend_of_topologicalWeight_lt`
  (Corollary 1.3)
- `Papers.arxiv_2109_07214.exists_nontrivial_cantorCube_extension_witness`
- `Papers.arxiv_2109_07214.exists_nontrivial_cardNegligible_lt_extension_witness`

## Source correspondence

- Specification file: `main.tex` (`arXiv:2109.07214v2`), Section 1
  (Theorem 1.2 `` and Corollary 1.3, lines 176–185) and Section 4 (Theorem 4.1 and its
  proof, lines 389–462).

## Formalization Notes

None.
-/

public section

open TopologicalSpace Filter Function Set Cardinal Ordinal Topology

namespace Papers.arxiv_2109_07214

universe u

section CantorCubeExtension

private lemma mk_iUnion_le_of_card_le {ι A : Type u} {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) (hι : #ι ≤ κ) {E : ι → Set A} (hE : ∀ i, #(E i) ≤ κ) :
    #(⋃ i, E i) ≤ κ :=
  Cardinal.mk_iUnion_le_sum_mk.trans <|
    ((Cardinal.sum_le_sum _ _ hE).trans_eq (Cardinal.sum_const' _ _)).trans <|
      (mul_le_mul' hι le_rfl).trans_eq (Cardinal.mul_eq_self hκ)

private lemma mk_iUnion_finset_le {ι A : Type u} {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) (hι : #ι ≤ κ) (I : ι → Finset A) :
    #(⋃ i, (I i : Set A)) ≤ κ :=
  mk_iUnion_le_of_card_le hκ hι fun i ↦ (I i).finite_toSet.countable.le_aleph0.trans hκ

/-- In any infinite Cantor cube $A \to \mathrm{Bool}$, every subset $P$ equals its
$\#A$-interior $P^{(\#A)}$. -/
theorem cardInterior_topologicalWeight_eq_self {A : Type u} [Infinite A] (P : Set (A → Bool)) :
    cardInterior (#A) P = P := by
  refine Subset.antisymm (cardInterior_subset (#A) P) fun x hxP ↦ ?_
  have _ : MetrizableSpace (ULift.{u} Bool) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable (ULift.{u} Bool)
  let _ : MetricSpace (ULift.{u} Bool) := TopologicalSpace.metrizableSpaceMetric (ULift.{u} Bool)
  let e : (A → Bool) ≃ₜ (A → ULift.{u} Bool) :=
    Homeomorph.piCongrRight fun _ ↦ Homeomorph.ulift.symm
  let x' : A → ULift.{u} Bool := e x
  obtain ⟨𝒱', h𝒱'o, h𝒱'c, h𝒱'inter⟩ :=
    exists_open_sInter_eq_preimage_domRestrict_singleton (F := fun _ : A ↦ ULift.{u} Bool)
      (Set.univ : Set A) ((Set.univ : Set A).domRestrict x')
  let 𝒱 : Set (Set (A → Bool)) := (fun u ↦ e ⁻¹' u) '' 𝒱'
  have h𝒱o : ∀ v ∈ 𝒱, IsOpen v := by
    rintro _ ⟨u, hu, rfl⟩
    exact (h𝒱'o u hu).preimage e.continuous
  have h𝒱_le : #𝒱 ≤ max 1 (#A) := by
    refine Cardinal.mk_image_le.trans (h𝒱'c.trans ?_)
    have hmul : #(Set.univ : Set A) * Cardinal.aleph0 = #A := by
      rw [Cardinal.mk_univ]
      exact Cardinal.mul_eq_left (Cardinal.aleph0_le_mk (α := A))
        (Cardinal.aleph0_le_mk (α := A)) Cardinal.aleph0_pos.ne'
    rw [hmul]
    exact le_max_right 1 (#A)
  have hx𝒱 : x ∈ ⋂₀ 𝒱 := by
    refine Set.mem_sInter.mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    have hx' : x' ∈ ⋂₀ 𝒱' := by rw [h𝒱'inter]; rfl
    exact Set.mem_sInter.mp hx' u hu
  have hsub : ⋂₀ 𝒱 ⊆ P := by
    intro y hy
    have hy' : e y ∈ ⋂₀ 𝒱' := Set.mem_sInter.mpr fun u hu ↦
      Set.mem_sInter.mp hy (e ⁻¹' u) ⟨u, hu, rfl⟩
    rw [h𝒱'inter] at hy'
    have hyx' : e y = x' := funext fun a ↦ congr_fun hy' ⟨a, Set.mem_univ a⟩
    have hyx : y = x := e.injective hyx'
    rwa [hyx]
  exact ⟨hxP, 𝒱, h𝒱o, h𝒱_le, hx𝒱, hsub⟩

private theorem exists_homeomorph_cantorCube_extend_of_top_card {A : Type u}
    {P K : Set (A → Bool)} (hP : IsClosed P) (hK : IsClosed K)
    (hP_neg : IsCardNegligible (#A) P) (hK_neg : IsCardNegligible (#A) K)
    (f : P ≃ₜ K) :
    ∃ F : (A → Bool) ≃ₜ (A → Bool), ∀ x : P, F x.1 = (f x).1 := by
  rcases eq_or_lt_of_le hP_neg.1 with hAleph | hunc
  · have _ : Countable A := Cardinal.mk_le_aleph0_iff.mp hAleph.symm.le
    have _ : Infinite A := Cardinal.infinite_iff.mpr hP_neg.1
    obtain ⟨e⟩ := nonempty_homeomorph_pi_bool_of_countable_infinite A
    let P' : Set (ℕ → Bool) := e '' P
    let K' : Set (ℕ → Bool) := e '' K
    have hP'c : IsClosed P' := e.isClosed_image.mpr hP
    have hK'c : IsClosed K' := e.isClosed_image.mpr hK
    have hP'nd : IsNowhereDense P' :=
      e.isInducing.isNowhereDense_image (hP_neg.isNowhereDense_of_isClosed hP)
    have hK'nd : IsNowhereDense K' :=
      e.isInducing.isNowhereDense_image (hK_neg.isNowhereDense_of_isClosed hK)
    let f' : P' ≃ₜ K' := ((e.image P).symm.trans f).trans (e.image K)
    obtain ⟨F', hF'⟩ := exists_homeomorph_cantor_extend_of_isNowhereDense
      hP'c hP'nd hK'c hK'nd f'
    refine ⟨(e.trans F').trans e.symm, fun x ↦ ?_⟩
    have hval := hF' (e.image P x)
    change e.symm (F' ((e.image P x : P') : ℕ → Bool)) = (f x).1
    rw [hval]
    change e.symm (e (f ((e.image P).symm (e.image P x))).1) = (f x).1
    rw [(e.image P).symm_apply_apply x, e.symm_apply_apply]
  · exact exists_homeomorph_cantorCube_extend_of_uncountable hP hK hunc hP_neg hK_neg f

private lemma exists_card_le_support_of_cardInterior_eq {A : Type u}
    {P : Set (A → Bool)} (hP : IsClosed P)
    {lam : Cardinal.{u}} (hlam : Cardinal.aleph0 ≤ lam)
    (hPint : cardInterior lam P = P) :
    ∃ B : Set A, #B ≤ lam ∧ B.domRestrict ⁻¹' (B.domRestrict '' P) = P := by
  classical
  refine exists_card_le_preimage_image_domRestrict_eq hP hlam fun x hxP ↦ ?_
  have hxint : x ∈ cardInterior lam P := hPint.symm ▸ hxP
  obtain ⟨_, U, hUo, hUcard, hxU, hUP⟩ := hxint
  have hUle : #U ≤ lam := hUcard.trans_eq (max_eq_right (Cardinal.one_le_aleph0.trans hlam))
  choose I V hV hVsub using fun u : ↥U ↦
    exists_finset_open_pi_subset (hUo u.1 u.2) (Set.mem_sInter.mp hxU u.1 u.2)
  let S : Set A := ⋃ u : ↥U, (I u : Set A)
  refine ⟨S, mk_iUnion_finset_le hlam hUle I, fun y hyx ↦ hUP (Set.mem_sInter.mpr fun u hu ↦ ?_)⟩
  refine hVsub ⟨u, hu⟩ fun a ha ↦ ?_
  have haS : a ∈ S := Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Finset.mem_coe.mp ha⟩
  have hya : y a = x a := congr_fun hyx ⟨a, haS⟩
  rw [hya]
  exact (hV ⟨u, hu⟩ a).2

private lemma isCardNegligible_image_domRestrict_of_preimage_eq {A : Type u}
    {P : Set (A → Bool)} {B : Set A}
    {lam : Cardinal.{u}} (hP_neg : IsCardNegligible lam P)
    (hPB : B.domRestrict ⁻¹' (B.domRestrict '' P) = P) :
    IsCardNegligible lam (B.domRestrict '' P) := by
  classical
  rw [isCardNegligible_iff_forall_sInter hP_neg.1]
  intro U hUo hUcard ⟨z₀, hz₀U⟩ hUsub
  let 𝒱 : Set (Set (A → Bool)) := (fun u ↦ B.domRestrict ⁻¹' u) '' U
  have h𝒱o : ∀ v ∈ 𝒱, IsOpen v := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hUo u hu).preimage (Pi.continuous_domRestrict B)
  have h𝒱c : #𝒱 < lam := (Cardinal.mk_image_le).trans_lt hUcard
  let x₀ : A → Bool := fun a ↦ if h : a ∈ B then z₀ ⟨a, h⟩ else false
  have hx₀_res : B.domRestrict x₀ = z₀ := by
    ext ⟨b, hb⟩
    change (if h : b ∈ B then z₀ ⟨b, h⟩ else false) = z₀ ⟨b, hb⟩
    exact dite_eq_left hb
  have h𝒱ne : (⋂₀ 𝒱).Nonempty := by
    refine ⟨x₀, Set.mem_sInter.mpr ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    change B.domRestrict x₀ ∈ u
    rw [hx₀_res]
    exact hz₀U u hu
  have h𝒱sub : ⋂₀ 𝒱 ⊆ P := by
    intro x hx
    rw [← hPB]
    refine hUsub (Set.mem_sInter.mpr fun u hu ↦ ?_)
    exact Set.mem_sInter.mp hx (B.domRestrict ⁻¹' u) ⟨u, hu, rfl⟩
  exact (isCardNegligible_iff_forall_sInter hP_neg.1 P).mp hP_neg 𝒱 h𝒱o h𝒱c h𝒱ne h𝒱sub

/-- **Theorem 4.1**: Let $f : P \simeqₜ K$ be a homeomorphism between closed
$\lambda$-negligible subsets $P, K \subseteq (A \to \mathrm{Bool})$ with $\lambda \le \#A$ such that
$P = P^{(\lambda)}$ and $K = K^{(\lambda)}$. Then $f$ extends to an autohomeomorphism of
$A \to \mathrm{Bool}$. -/
theorem exists_homeomorph_cantorCube_extend_of_isCardNegligible {A : Type u}
    {P K : Set (A → Bool)} (hP : IsClosed P) (hK : IsClosed K)
    {lam : Cardinal.{u}} (hlam_le : lam ≤ #A)
    (hP_neg : IsCardNegligible lam P) (hK_neg : IsCardNegligible lam K)
    (hPint : cardInterior lam P = P) (hKint : cardInterior lam K = K)
    (f : P ≃ₜ K) :
    ∃ F : (A → Bool) ≃ₜ (A → Bool), ∀ x : P, F x.1 = (f x).1 := by
  classical
  rcases eq_or_lt_of_le hlam_le with rfl | hlam_lt
  · exact exists_homeomorph_cantorCube_extend_of_top_card hP hK hP_neg hK_neg f
  · have hlam : Cardinal.aleph0 ≤ lam := hP_neg.1
    obtain ⟨BP, hBP_card, hBP_supp⟩ := exists_card_le_support_of_cardInterior_eq hP hlam hPint
    obtain ⟨BK, hBK_card, hBK_supp⟩ := exists_card_le_support_of_cardInterior_eq hK hlam hKint
    obtain ⟨S₀, hS₀_card⟩ := Cardinal.le_mk_iff_exists_set.mp hlam_le
    let C₀ : Set A := (BP ∪ BK) ∪ S₀
    have hC₀_card : #C₀ = lam := by
      refine le_antisymm ?_ (hS₀_card ▸ Cardinal.mk_le_mk_of_subset Set.subset_union_right)
      calc #C₀ ≤ #(BP ∪ BK : Set A) + #S₀ := Cardinal.mk_union_le _ _
        _ ≤ (#BP + #BK) + #S₀ := add_le_add (Cardinal.mk_union_le _ _) le_rfl
        _ ≤ (lam + lam) + lam := add_le_add (add_le_add hBP_card hBK_card) hS₀_card.le
        _ = lam := by rw [Cardinal.add_eq_self hlam, Cardinal.add_eq_self hlam]
    have hadm_pt : ∀ c : ↥C₀, ∃ E : Set A, E.Countable ∧ c.1 ∈ E ∧ IsHomeoAdmissible f E := by
      intro c
      obtain ⟨E, hEc, hsub, hadm⟩ :=
        exists_countable_isHomeoAdmissible_bool hP hK f (Set.countable_singleton c.1)
      exact ⟨E, hEc, hsub (Set.mem_singleton c.1), hadm⟩
    choose E hEc hcE hEadm using hadm_pt
    let B : Set A := ⋃ c : ↥C₀, E c
    have hC₀B : C₀ ⊆ B := fun a ha ↦
      Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hcE ⟨a, ha⟩⟩
    have hB_card : #B = lam :=
      le_antisymm
        (mk_iUnion_le_of_card_le hlam hC₀_card.le
          (fun c ↦ (Cardinal.le_aleph0_iff_set_countable.mpr (hEc c)).trans hlam))
        (hC₀_card ▸ Cardinal.mk_le_mk_of_subset hC₀B)
    have hBadm : IsHomeoAdmissible f B := isHomeoAdmissible_iUnion hP hK hEadm
    obtain ⟨fB, hfB⟩ := hBadm
    have hBPB : BP ⊆ B := (Set.subset_union_left.trans Set.subset_union_left).trans hC₀B
    have hBKB : BK ⊆ B := (Set.subset_union_right.trans Set.subset_union_left).trans hC₀B
    have hPB_supp : B.domRestrict ⁻¹' (B.domRestrict '' P) = P := by
      refine Subset.antisymm (fun y ⟨x, hxP, hyx⟩ ↦ ?_) (Set.subset_preimage_image _ _)
      rw [← hBP_supp]
      refine ⟨x, hxP, ?_⟩
      ext ⟨a, ha⟩
      exact congr_fun hyx ⟨a, hBPB ha⟩
    have hKB_supp : B.domRestrict ⁻¹' (B.domRestrict '' K) = K := by
      refine Subset.antisymm (fun y ⟨x, hxK, hyx⟩ ↦ ?_) (Set.subset_preimage_image _ _)
      rw [← hBK_supp]
      refine ⟨x, hxK, ?_⟩
      ext ⟨a, ha⟩
      exact congr_fun hyx ⟨a, hBKB ha⟩
    have hPB_closed : IsClosed (B.domRestrict '' P) :=
      (hP.isCompact.image (Pi.continuous_domRestrict B)).isClosed
    have hKB_closed : IsClosed (B.domRestrict '' K) :=
      (hK.isCompact.image (Pi.continuous_domRestrict B)).isClosed
    have hPB_neg : IsCardNegligible (#↥B) (B.domRestrict '' P) :=
      hB_card.symm ▸ isCardNegligible_image_domRestrict_of_preimage_eq hP_neg hPB_supp
    have hKB_neg : IsCardNegligible (#↥B) (B.domRestrict '' K) :=
      hB_card.symm ▸ isCardNegligible_image_domRestrict_of_preimage_eq hK_neg hKB_supp
    obtain ⟨fB_ext, hfB_ext⟩ :=
      exists_homeomorph_cantorCube_extend_of_top_card hPB_closed hKB_closed hPB_neg hKB_neg fB
    obtain ⟨F, hF_ext, -⟩ := exists_homeomorph_extend_of_prod_factor_bool
      hP f hPB_supp hKB_supp hfB fB_ext hfB_ext
    exact ⟨F, hF_ext⟩

private lemma exists_homeomorph_extend_of_finite_discrete {X : Type u} [TopologicalSpace X]
    [Finite X] [DiscreteTopology X] {P K : Set X} (f : P ≃ₜ K) :
    ∃ F : X ≃ₜ X, ∀ x : P, F x.1 = (f x).1 := by
  classical
  have _ : Fintype X := Fintype.ofFinite X
  have hsumP : Fintype.card P + Fintype.card ↥(Pᶜ) = Fintype.card X := by
    rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl (· ∈ P))
  have hsumK : Fintype.card K + Fintype.card ↥(Kᶜ) = Fintype.card X := by
    rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl (· ∈ K))
  have hcard_eq : Fintype.card ↥(Pᶜ) = Fintype.card ↥(Kᶜ) := by
    have hPK : Fintype.card P = Fintype.card K := Fintype.card_congr f.toEquiv
    omega
  let g : ↥(Pᶜ) ≃ ↥(Kᶜ) := Fintype.equivOfCardEq hcard_eq
  let E : X ≃ X :=
    (Equiv.sumCompl (· ∈ P)).symm.trans ((f.toEquiv.sumCongr g).trans (Equiv.sumCompl (· ∈ K)))
  refine ⟨{ toEquiv := E
            continuous_toFun := continuous_of_discreteTopology
            continuous_invFun := continuous_of_discreteTopology }, fun x ↦ ?_⟩
  change (Equiv.sumCompl (· ∈ K)) ((f.toEquiv.sumCongr g)
    ((Equiv.sumCompl (· ∈ P)).symm x.1)) = (f x).1
  have hsymm : (Equiv.sumCompl (· ∈ P)).symm x.1 = Sum.inl x := by
    apply (Equiv.sumCompl (· ∈ P)).injective
    simp
  rw [hsymm]
  rfl

/-- **Theorem 1.2 (``)**: Every homeomorphism $f : P \simeqₜ K$ between closed
negligible subsets $P, K$ of a Cantor cube $A \to \mathrm{Bool}$ extends to an autohomeomorphism of
$A \to \mathrm{Bool}$. -/
theorem exists_homeomorph_cantorCube_extend_of_isNegligible {A : Type u}
    {P K : Set (A → Bool)} (hP : IsClosed P) (hK : IsClosed K)
    (hP_neg : IsNegligible P) (hK_neg : IsNegligible K)
    (f : P ≃ₜ K) :
    ∃ F : (A → Bool) ≃ₜ (A → Bool), ∀ x : P, F x.1 = (f x).1 := by
  by_cases hinf : Infinite A
  · have hw_eq : topologicalWeight (A → Bool) = #A := topologicalWeight_cantorCube A
    have hw_inf : Cardinal.aleph0 ≤ topologicalWeight (A → Bool) :=
      hw_eq ▸ Cardinal.aleph0_le_mk (α := A)
    have hP_card : IsCardNegligible (#A) P :=
      hw_eq ▸ (isNegligible_iff_isCardNegligible_topologicalWeight hw_inf P).mp hP_neg
    have hK_card : IsCardNegligible (#A) K :=
      hw_eq ▸ (isNegligible_iff_isCardNegligible_topologicalWeight hw_inf K).mp hK_neg
    exact exists_homeomorph_cantorCube_extend_of_isCardNegligible hP hK le_rfl hP_card hK_card
      (cardInterior_topologicalWeight_eq_self P) (cardInterior_topologicalWeight_eq_self K) f
  · have _ : Finite A := not_infinite_iff_finite.mp hinf
    exact exists_homeomorph_extend_of_finite_discrete f

/-- **Corollary 1.3**: If $P, K \subseteq (A \to \mathrm{Bool})$ are closed subsets of a Cantor
cube with topological weight $w(P) < \#A$ and $w(K) < \#A$, then every homeomorphism
$f : P \simeqₜ K$ extends to an autohomeomorphism of $A \to \mathrm{Bool}$. -/
theorem exists_homeomorph_cantorCube_extend_of_topologicalWeight_lt {A : Type u}
    {P K : Set (A → Bool)} (hP : IsClosed P) (hK : IsClosed K)
    (hwP : topologicalWeight ↥P < #A) (hwK : topologicalWeight ↥K < #A)
    (f : P ≃ₜ K) :
    ∃ F : (A → Bool) ≃ₜ (A → Bool), ∀ x : P, F x.1 = (f x).1 := by
  by_cases hinf : Infinite A
  · exact exists_homeomorph_cantorCube_extend_of_isNegligible hP hK
      (isNegligible_of_topologicalWeight_lt hwP) (isNegligible_of_topologicalWeight_lt hwK) f
  · have _ : Finite A := not_infinite_iff_finite.mp hinf
    exact exists_homeomorph_extend_of_finite_discrete f

/-- **Joint non-vacuity witness** for Theorem 1.2 on the uncountable Cantor cube
$\omega_1 \to \mathrm{Bool}$: two distinct nonempty nontrivial closed negligible Cantor
subspaces $P \neq K$ of weight $\aleph_0 < \aleph_1$ and a homeomorphism $f : P \simeqₜ K$
admitting an extending autohomeomorphism $F$. -/
theorem exists_nontrivial_cantorCube_extension_witness :
    let A := (Order.succ Cardinal.aleph0.{0}).ord.ToType
    ∃ (P K : Set (A → Bool)),
      P.Nonempty ∧ K.Nonempty ∧ Nontrivial P ∧ Nontrivial K ∧ P ≠ K ∧
      IsClosed P ∧ IsClosed K ∧
      IsNegligible P ∧ IsNegligible K ∧
      ∃ (f : P ≃ₜ K) (F : (A → Bool) ≃ₜ (A → Bool)), ∀ x : P, F x.1 = (f x).1 := by
  classical
  let A := (Order.succ Cardinal.aleph0.{0}).ord.ToType
  have hA_card : #A = Order.succ Cardinal.aleph0.{0} :=
    Cardinal.mk_ord_toType (Order.succ Cardinal.aleph0.{0})
  have hA_unc : Cardinal.aleph0.{0} < #A := hA_card ▸ Order.lt_succ Cardinal.aleph0.{0}
  have _ : Infinite A := Cardinal.infinite_iff.mpr hA_unc.le
  let ι : ℕ ↪ A := Infinite.natEmbedding A
  let P : Set (A → Bool) := {x | ∀ a : A, a ∉ Set.range ι → x a = false}
  let K : Set (A → Bool) := {x | ∀ a : A, a ∉ Set.range ι → x a = true}
  have hP_closed : IsClosed P := by
    have heq : P = ⋂ a : {a : A // a ∉ Set.range ι},
        (fun x : A → Bool ↦ x a.1) ⁻¹' ({false} : Set Bool) := by
      ext x; simp [P]
    rw [heq]
    exact isClosed_iInter fun a ↦ isClosed_singleton.preimage (continuous_apply a.1)
  have hK_closed : IsClosed K := by
    have heq : K = ⋂ a : {a : A // a ∉ Set.range ι},
        (fun x : A → Bool ↦ x a.1) ⁻¹' ({true} : Set Bool) := by
      ext x; simp [K]
    rw [heq]
    exact isClosed_iInter fun a ↦ isClosed_singleton.preimage (continuous_apply a.1)
  let p₀ : A → Bool := fun _ ↦ false
  let p₁ : A → Bool := fun a ↦ decide (a = ι 0)
  let k₀ : A → Bool := fun _ ↦ true
  let k₁ : A → Bool := fun a ↦ decide (a ≠ ι 0)
  have hp₀ : p₀ ∈ P := fun _ _ ↦ rfl
  have hp₁ : p₁ ∈ P := fun a ha ↦ decide_eq_false (fun h ↦ ha ⟨0, h.symm⟩)
  have hk₀ : k₀ ∈ K := fun _ _ ↦ rfl
  have hk₁ : k₁ ∈ K := fun a ha ↦ decide_eq_true (fun h ↦ ha ⟨0, h.symm⟩)
  have hp₀₁ : (⟨p₀, hp₀⟩ : P) ≠ ⟨p₁, hp₁⟩ := fun h ↦ by
    have h0 := congr_fun (congr_arg Subtype.val h) (ι 0)
    simp [p₀, p₁] at h0
  have hk₀₁ : (⟨k₀, hk₀⟩ : K) ≠ ⟨k₁, hk₁⟩ := fun h ↦ by
    have h0 := congr_fun (congr_arg Subtype.val h) (ι 0)
    simp [k₀, k₁] at h0
  let eP : (ℕ → Bool) → P := fun s ↦
    ⟨fun a ↦ if h : ∃ n : ℕ, ι n = a then s h.choose else false, fun a ha ↦
      dite_eq_right ha⟩
  let rP : P → (ℕ → Bool) := fun x n ↦ x.1 (ι n)
  have hP_li : Function.LeftInverse rP eP := fun s ↦ by
    ext n; dsimp [rP, eP]
    have hex : ∃ m : ℕ, ι m = ι n := ⟨n, rfl⟩
    rw [dite_eq_left hex, ι.injective hex.choose_spec]
  have hP_ri : Function.RightInverse rP eP := fun x ↦ by
    apply Subtype.ext; ext a; dsimp [rP, eP]
    by_cases ha : ∃ n : ℕ, ι n = a
    · rw [dite_eq_left ha, ha.choose_spec]
    · rw [dite_eq_right ha, x.2 a ha]
  have heP_cont : Continuous eP := Continuous.subtype_mk (continuous_pi fun a ↦ by
    by_cases ha : ∃ n : ℕ, ι n = a
    · simp only [dite_eq_left ha]; exact continuous_apply ha.choose
    · simp only [dite_eq_right ha]; exact continuous_const) _
  have hrP_cont : Continuous rP :=
    continuous_pi fun n ↦ (continuous_apply (ι n)).comp continuous_subtype_val
  let hP_homeo : (ℕ → Bool) ≃ₜ P :=
    { toFun := eP, invFun := rP, left_inv := hP_li, right_inv := hP_ri
      continuous_toFun := heP_cont, continuous_invFun := hrP_cont }
  let eK : (ℕ → Bool) → K := fun s ↦
    ⟨fun a ↦ if h : ∃ n : ℕ, ι n = a then !(s h.choose) else true, fun a ha ↦
      dite_eq_right ha⟩
  let rK : K → (ℕ → Bool) := fun y n ↦ !(y.1 (ι n))
  have hK_li : Function.LeftInverse rK eK := fun s ↦ by
    ext n; dsimp [rK, eK]
    have hex : ∃ m : ℕ, ι m = ι n := ⟨n, rfl⟩
    rw [dite_eq_left hex, ι.injective hex.choose_spec, Bool.not_not]
  have hK_ri : Function.RightInverse rK eK := fun y ↦ by
    apply Subtype.ext; ext a; dsimp [rK, eK]
    by_cases ha : ∃ n : ℕ, ι n = a
    · rw [dite_eq_left ha, ha.choose_spec, Bool.not_not]
    · rw [dite_eq_right ha, y.2 a ha]
  have heK_cont : Continuous eK := Continuous.subtype_mk (continuous_pi fun a ↦ by
    by_cases ha : ∃ n : ℕ, ι n = a
    · simp only [dite_eq_left ha]; exact continuous_bot.comp (continuous_apply ha.choose)
    · simp only [dite_eq_right ha]; exact continuous_const) _
  have hrK_cont : Continuous rK :=
    continuous_pi fun n ↦ continuous_bot.comp ((continuous_apply (ι n)).comp continuous_subtype_val)
  let hK_homeo : (ℕ → Bool) ≃ₜ K :=
    { toFun := eK, invFun := rK, left_inv := hK_li, right_inv := hK_ri
      continuous_toFun := heK_cont, continuous_invFun := hrK_cont }
  have hwP : topologicalWeight ↥P < #A := by
    rw [hP_homeo.symm.topologicalWeight_eq, topologicalWeight_cantorCube ℕ, Cardinal.mk_nat]
    exact hA_unc
  have hwK : topologicalWeight ↥K < #A := by
    rw [hK_homeo.symm.topologicalWeight_eq, topologicalWeight_cantorCube ℕ, Cardinal.mk_nat]
    exact hA_unc
  have hP_neg : IsNegligible P := isNegligible_of_topologicalWeight_lt hwP
  have hK_neg : IsNegligible K := isNegligible_of_topologicalWeight_lt hwK
  have hPK_ne : P ≠ K := fun h ↦ by
    have hmem : p₀ ∈ K := h ▸ hp₀
    have ⟨a, ha⟩ : ∃ a : A, a ∉ Set.range ι := by
      by_contra! hall
      have hcard : #A ≤ #(Set.range ι) :=
        Cardinal.mk_univ.symm.trans_le (Cardinal.mk_le_mk_of_subset fun a _ ↦ hall a)
      exact not_lt_of_ge (hcard.trans Cardinal.mk_range_le) (by simpa using hA_unc)
    have hcontra := hmem a ha
    simp [p₀] at hcontra
  let f : P ≃ₜ K := hP_homeo.symm.trans hK_homeo
  obtain ⟨F, hF⟩ := exists_homeomorph_cantorCube_extend_of_isNegligible
    hP_closed hK_closed hP_neg hK_neg f
  exact ⟨P, K, ⟨p₀, hp₀⟩, ⟨k₀, hk₀⟩, ⟨⟨⟨p₀, hp₀⟩, ⟨p₁, hp₁⟩, hp₀₁⟩⟩,
    ⟨⟨⟨k₀, hk₀⟩, ⟨k₁, hk₁⟩, hk₀₁⟩⟩, hPK_ne, hP_closed, hK_closed, hP_neg, hK_neg, f, F, hF⟩

/-- **Joint non-vacuity witness** for the strict $\lambda < \tau$ regime ($\lambda = \aleph_0 <
\aleph_1 = \#A$) of Theorem 4.1 on $\omega_1 \to \mathrm{Bool}$. -/
theorem exists_nontrivial_cardNegligible_lt_extension_witness :
    let A := (Order.succ Cardinal.aleph0.{0}).ord.ToType
    ∃ (P K : Set (A → Bool)),
      P.Nonempty ∧ K.Nonempty ∧ P ≠ K ∧
      IsClosed P ∧ IsClosed K ∧
      Cardinal.aleph0.{0} < #A ∧
      IsCardNegligible Cardinal.aleph0.{0} P ∧ IsCardNegligible Cardinal.aleph0.{0} K ∧
      cardInterior Cardinal.aleph0.{0} P = P ∧ cardInterior Cardinal.aleph0.{0} K = K ∧
      ∃ (f : P ≃ₜ K) (F : (A → Bool) ≃ₜ (A → Bool)), ∀ x : P, F x.1 = (f x).1 := by
  classical
  let A := (Order.succ Cardinal.aleph0.{0}).ord.ToType
  have hA_card : #A = Order.succ Cardinal.aleph0.{0} :=
    Cardinal.mk_ord_toType (Order.succ Cardinal.aleph0.{0})
  have hA_unc : Cardinal.aleph0.{0} < #A := hA_card ▸ Order.lt_succ Cardinal.aleph0.{0}
  have _ : Infinite A := Cardinal.infinite_iff.mpr hA_unc.le
  let ι : ℕ ↪ A := Infinite.natEmbedding A
  let P : Set (A → Bool) := {x | ∀ n : ℕ, x (ι n) = false}
  let K : Set (A → Bool) := {x | ∀ n : ℕ, x (ι n) = true}
  have hP_cl : IsClosed P := by
    have heq : P = ⋂ n : ℕ, (fun x : A → Bool ↦ x (ι n)) ⁻¹' ({false} : Set Bool) := by
      ext x; simp [P]
    rw [heq]
    exact isClosed_iInter fun n ↦ isClosed_singleton.preimage (continuous_apply (ι n))
  have hK_cl : IsClosed K := by
    have heq : K = ⋂ n : ℕ, (fun x : A → Bool ↦ x (ι n)) ⁻¹' ({true} : Set Bool) := by
      ext x; simp [K]
    rw [heq]
    exact isClosed_iInter fun n ↦ isClosed_singleton.preimage (continuous_apply (ι n))
  have hP_int_emp : interior P = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨I, V, hV, hVsub⟩ := exists_finset_open_pi_subset isOpen_interior hx
    have hnot : ∃ n : ℕ, ι n ∉ I := by
      by_contra! hall
      have hinj : Function.Injective (fun n : ℕ ↦ (⟨ι n, hall n⟩ : ↥I)) := fun _ _ h ↦
        ι.injective (congrArg Subtype.val h)
      exact not_finite_iff_infinite.mpr inferInstance (Finite.of_injective _ hinj)
    obtain ⟨n, hn⟩ := hnot
    let y : A → Bool := fun a ↦ if a = ι n then true else x a
    have hyV : y ∈ Set.pi (↑I) V := fun a ha ↦ by
      have hne : a ≠ ι n := fun h ↦ hn (h ▸ Finset.mem_coe.mp ha)
      simp only [y, hne, ↓reduceIte]
      exact (hV a).2
    have hyP : y ∈ P := interior_subset (hVsub hyV)
    have hfalse := hyP n
    simp [y] at hfalse
  have hK_int_emp : interior K = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨I, V, hV, hVsub⟩ := exists_finset_open_pi_subset isOpen_interior hx
    have hnot : ∃ n : ℕ, ι n ∉ I := by
      by_contra! hall
      have hinj : Function.Injective (fun n : ℕ ↦ (⟨ι n, hall n⟩ : ↥I)) := fun _ _ h ↦
        ι.injective (congrArg Subtype.val h)
      exact not_finite_iff_infinite.mpr inferInstance (Finite.of_injective _ hinj)
    obtain ⟨n, hn⟩ := hnot
    let y : A → Bool := fun a ↦ if a = ι n then false else x a
    have hyV : y ∈ Set.pi (↑I) V := fun a ha ↦ by
      have hne : a ≠ ι n := fun h ↦ hn (h ▸ Finset.mem_coe.mp ha)
      simp only [y, hne, ↓reduceIte]
      exact (hV a).2
    have hyK : y ∈ K := interior_subset (hVsub hyV)
    have htrue := hyK n
    simp [y] at htrue
  have hP_neg : IsCardNegligible Cardinal.aleph0.{0} P :=
    (isCardNegligible_aleph0_iff_isNowhereDense_of_isClosed hP_cl).mpr
      (hP_cl.isNowhereDense_iff.mpr hP_int_emp)
  have hK_neg : IsCardNegligible Cardinal.aleph0.{0} K :=
    (isCardNegligible_aleph0_iff_isNowhereDense_of_isClosed hK_cl).mpr
      (hK_cl.isNowhereDense_iff.mpr hK_int_emp)
  have hPint : cardInterior Cardinal.aleph0.{0} P = P := by
    refine Subset.antisymm (cardInterior_subset _ _) fun x hxP ↦ ?_
    let fam : ℕ → Set (A → Bool) := fun n ↦ (fun y : A → Bool ↦ y (ι n)) ⁻¹' ({false} : Set Bool)
    refine ⟨hxP, Set.range fam, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact (isOpen_discrete _).preimage (continuous_apply (ι n))
    · exact (Cardinal.mk_range_le.trans_eq Cardinal.mk_nat).trans (le_max_right _ _)
    · refine Set.mem_sInter.mpr ?_
      rintro _ ⟨n, rfl⟩
      exact hxP n
    · intro y hy n
      exact Set.mem_sInter.mp hy (fam n) ⟨n, rfl⟩
  have hKint : cardInterior Cardinal.aleph0.{0} K = K := by
    refine Subset.antisymm (cardInterior_subset _ _) fun x hxK ↦ ?_
    let fam : ℕ → Set (A → Bool) := fun n ↦ (fun y : A → Bool ↦ y (ι n)) ⁻¹' ({true} : Set Bool)
    refine ⟨hxK, Set.range fam, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact (isOpen_discrete _).preimage (continuous_apply (ι n))
    · exact (Cardinal.mk_range_le.trans_eq Cardinal.mk_nat).trans (le_max_right _ _)
    · refine Set.mem_sInter.mpr ?_
      rintro _ ⟨n, rfl⟩
      exact hxK n
    · intro y hy n
      exact Set.mem_sInter.mp hy (fam n) ⟨n, rfl⟩
  let flip : (A → Bool) ≃ₜ (A → Bool) :=
    { toFun := fun x a ↦ if a ∈ Set.range ι then !(x a) else x a
      invFun := fun x a ↦ if a ∈ Set.range ι then !(x a) else x a
      left_inv := fun x ↦ funext fun a ↦ by by_cases h : a ∈ Set.range ι <;> simp [h]
      right_inv := fun x ↦ funext fun a ↦ by by_cases h : a ∈ Set.range ι <;> simp [h]
      continuous_toFun := continuous_pi fun a ↦ by
        by_cases h : a ∈ Set.range ι
        · simp only [h, ↓reduceIte]
          exact (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply a)
        · simp only [h, ↓reduceIte]
          exact continuous_apply a
      continuous_invFun := continuous_pi fun a ↦ by
        by_cases h : a ∈ Set.range ι
        · simp only [h, ↓reduceIte]
          exact (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply a)
        · simp only [h, ↓reduceIte]
          exact continuous_apply a }
  have hflip_mem (x : A → Bool) : x ∈ P ↔ flip x ∈ K := by
    refine ⟨fun hx n ↦ ?_, fun hx n ↦ ?_⟩
    · have hmem : ι n ∈ Set.range ι := ⟨n, rfl⟩
      change (if ι n ∈ Set.range ι then !(x (ι n)) else x (ι n)) = true
      simp [hmem, hx n]
    · have hmem : ι n ∈ Set.range ι := ⟨n, rfl⟩
      have h' : !(x (ι n)) = true := by simpa [flip, hmem] using hx n
      simpa using h'
  let f : P ≃ₜ K :=
    { toFun := fun x ↦ ⟨flip x.1, (hflip_mem x.1).mp x.2⟩
      invFun := fun y ↦ ⟨flip.symm y.1, (hflip_mem (flip.symm y.1)).mpr (by simp)⟩
      left_inv := fun x ↦ Subtype.ext (flip.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (flip.apply_symm_apply y.1)
      continuous_toFun := (flip.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (flip.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hPK_ne : P ≠ K := by
    intro h
    have hmem : (fun _ : A ↦ false) ∈ K := h ▸ fun _ ↦ rfl
    have h0 := hmem 0
    simp at h0
  obtain ⟨F, hF⟩ := exists_homeomorph_cantorCube_extend_of_isCardNegligible
    hP_cl hK_cl hA_unc.le hP_neg hK_neg hPint hKint f
  exact ⟨P, K, ⟨fun _ ↦ false, fun _ ↦ rfl⟩, ⟨fun _ ↦ true, fun _ ↦ rfl⟩, hPK_ne,
    hP_cl, hK_cl, hA_unc, hP_neg, hK_neg, hPint, hKint, f, F, hF⟩

end CantorCubeExtension

end Papers.arxiv_2109_07214
