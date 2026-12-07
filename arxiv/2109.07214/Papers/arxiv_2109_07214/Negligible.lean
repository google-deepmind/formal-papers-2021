/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Topology.Cardinal.Tightness
public import Mathlib.Topology.MetricSpace.Basic

import PaperLib.Topology.Cardinal.EfimovSupport
import PaperLib.Topology.Cardinal.ProductWeightCellularity
import Mathlib.Topology.IsClosedRestrict

/-!
# $G_\lambda$-Sets, $\lambda$-Interiors, $\tau$-Negligibility, and Character of Negligible Points

This module develops $G_\lambda$-sets (`IsGCardSet`), $\lambda$-interiors (`cardInterior`),
$\tau$-negligible and negligible sets (`IsCardNegligible`, `IsNegligible`), their equivalence with
nowhere density on metric compacta, topological invariance under homeomorphisms, weight bounds on
Cantor cubes $D^\tau$, and the characterization of negligible singletons via point character.

## Main declarations

- `Papers.arxiv_2109_07214.IsGCardSet`, `Papers.arxiv_2109_07214.cardInterior`,
  `Papers.arxiv_2109_07214.IsCardNegligible`, `Papers.arxiv_2109_07214.IsNegligible`
- `Papers.arxiv_2109_07214.isNegligible_iff_isNowhereDense_of_compactSpace_metricSpace`
- `Papers.arxiv_2109_07214.topologicalWeight_cantorCube`,
  `Papers.arxiv_2109_07214.isCardNegligible_of_topologicalWeight_lt`,
  `Papers.arxiv_2109_07214.isNegligible_of_topologicalWeight_lt`
- `Papers.arxiv_2109_07214.isNegligible_singleton_iff_pointCharacter_eq`,
  `Papers.arxiv_2109_07214.isNegligible_singleton_cantorCube`

## Source correspondence

- Specification file: `main.tex` (`arXiv:2109.07214v2`), Section 1
  (lines 161–163, 174, 180–184) and Section 2 (line 191).

## Formalization Notes

None.
-/

@[expose] public section

open TopologicalSpace Set Cardinal

namespace Papers.arxiv_2109_07214

universe u

section CardinalHelpers

private lemma mk_finset_le_max_aleph0 (α : Type u) :
    #(Finset α) ≤ max Cardinal.aleph0 #α := by
  by_cases h : Infinite α
  · rw [Cardinal.mk_finset_of_infinite]; exact le_max_right _ _
  · have : Finite α := not_infinite_iff_finite.mp h
    let _ := Fintype.ofFinite α
    exact (Cardinal.lt_aleph0_of_finite (Finset α)).le.trans (le_max_left _ _)

private lemma mk_iUnion_finset_le {ι A : Type u} {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) (hι : #ι ≤ κ) (I : ι → Finset A) :
    #(⋃ i, (I i : Set A)) ≤ κ :=
  Cardinal.mk_iUnion_le_sum_mk.trans <|
    ((Cardinal.sum_le_sum _ _ fun i ↦
      (I i).finite_toSet.countable.le_aleph0.trans hκ).trans_eq (Cardinal.sum_const' _ _)).trans <|
      (mul_le_mul' hι le_rfl).trans_eq (Cardinal.mul_eq_self hκ)

private lemma mk_iUnion_finset_lt {ι A : Type u} {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) (hι : #ι < κ) (I : ι → Finset A) :
    #(⋃ i, (I i : Set A)) < κ := by
  by_cases hfin : Finite ι
  · exact (Cardinal.lt_aleph0_iff_set_finite.mpr
      (Set.finite_iUnion fun i ↦ (I i).finite_toSet)).trans_le hκ
  · have hinf : Cardinal.aleph0 ≤ #ι :=
      Cardinal.aleph0_le_mk_iff.mpr (not_finite_iff_infinite.mp hfin)
    have hlt : Cardinal.aleph0 < κ := hinf.trans_lt hι
    exact Cardinal.mk_iUnion_le_sum_mk.trans_lt <|
      ((Cardinal.sum_le_sum _ _ fun i ↦
        (I i).finite_toSet.countable.le_aleph0).trans_eq (Cardinal.sum_const' _ _)).trans_lt
        (Cardinal.mul_lt_of_lt hκ hι hlt)

end CardinalHelpers

section ProductOpenHelpers

/-- Any open neighborhood of a point in a product space contains a basic open box over a
`Finset` of coordinates. -/
theorem exists_finset_open_pi_subset {ι : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] {U : Set (∀ i, Y i)} (hU : IsOpen U) {x : ∀ i, Y i}
    (hx : x ∈ U) : ∃ (I : Finset ι) (V : ∀ i, Set (Y i)),
      (∀ i, IsOpen (V i) ∧ x i ∈ V i) ∧ Set.pi (↑I) V ⊆ U := by
  classical
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hU x hx
  refine ⟨I, fun i ↦ if i ∈ I then u i else Set.univ, fun i ↦ ?_, fun y hy ↦ hsub fun i hi ↦ ?_⟩
  · dsimp only; split_ifs with hi
    · exact hu i hi
    · exact ⟨isOpen_univ, trivial⟩
  · have hyi := hy i hi; simp only [Finset.mem_coe.mp hi, ↓reduceIte] at hyi; exact hyi

/-- In a product of metric spaces, the point character at any point is at most `max ℵ₀ (#ι)`. -/
theorem pointCharacter_pi_le_max_aleph0 {ι : Type u} {Y : ι → Type u}
    [∀ i, MetricSpace (Y i)] (z : ∀ i, Y i) : pointCharacter z ≤ max Cardinal.aleph0 #ι := by
  classical
  let ballFam : Finset (ι × ℕ) → Set (∀ i, Y i) := fun F ↦
    ⋂ p ∈ F, (fun y : ∀ i, Y i ↦ y p.1) ⁻¹' Metric.ball (z p.1) (1 / ((p.2 : ℝ) + 1))
  have hsub : Set.range ballFam ⊆ openNhds z := by
    rintro _ ⟨F, rfl⟩
    exact ⟨isOpen_biInter_finset fun p _ ↦ Metric.isOpen_ball.preimage (continuous_apply p.1),
      by simp only [ballFam, Set.mem_iInter, Set.mem_preimage]
         exact fun _ _ ↦ Metric.mem_ball_self (by positivity)⟩
  have hbase : ∀ W ∈ openNhds z, ∃ B ∈ Set.range ballFam, B ⊆ W := by
    rintro W ⟨hWo, hzW⟩; obtain ⟨I, V, hV, hVsub⟩ := exists_finset_open_pi_subset hWo hzW
    have hnat : ∀ i : ↥I, ∃ n : ℕ, Metric.ball (z i.1) (1 / ((n : ℝ) + 1)) ⊆ V i.1 := fun i ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hV i.1).1 (z i.1) (hV i.1).2
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact ⟨n, (Metric.ball_subset_ball hn.le).trans hball⟩
    choose n hn using hnat
    refine ⟨ballFam (I.attach.image fun i ↦ (i.1, n i)), ⟨_, rfl⟩, fun y hy ↦ ?_⟩
    exact hVsub fun i hi ↦ hn ⟨i, Finset.mem_coe.mp hi⟩ (Set.mem_iInter₂.mp hy
      (i, n ⟨i, Finset.mem_coe.mp hi⟩) (Finset.mem_image.mpr
        ⟨⟨i, Finset.mem_coe.mp hi⟩, Finset.mem_attach I ⟨i, Finset.mem_coe.mp hi⟩, rfl⟩))
  have hcard : #(Set.range ballFam) ≤ max Cardinal.aleph0 #ι := by
    refine Cardinal.mk_range_le.trans ((mk_finset_le_max_aleph0 _).trans ?_)
    rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact max_le (le_max_left _ _) ((mul_le_mul' (le_max_right _ _) le_rfl).trans_eq
      (Cardinal.mul_eq_left (le_max_left _ _) (le_max_left _ _) Cardinal.aleph0_pos.ne'))
  exact (pointCharacter_le_of_isBase hsub hbase).trans hcard

/-- A fiber `D.domRestrict ⁻¹' {z}` in a product of metric spaces is an intersection of at most
`#D * ℵ₀` open sets. -/
theorem exists_open_sInter_eq_preimage_domRestrict_singleton
    {A : Type u} {F : A → Type u} [∀ a, MetricSpace (F a)] (D : Set A) (z : ∀ d : D, F d) :
    ∃ 𝒱 : Set (Set (∀ a, F a)),
      (∀ v ∈ 𝒱, IsOpen v) ∧ #𝒱 ≤ #D * Cardinal.aleph0 ∧ ⋂₀ 𝒱 = D.domRestrict ⁻¹' {z} := by
  let g : ↥D × ℕ → Set (∀ a, F a) := fun p ↦
    (fun y : ∀ a, F a ↦ y p.1.1) ⁻¹' Metric.ball (z p.1) (1 / ((p.2 : ℝ) + 1))
  refine ⟨Set.range g, ?_, Cardinal.mk_range_le.trans_eq (by
      rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]), ?_⟩
  · rintro _ ⟨p, rfl⟩; exact Metric.isOpen_ball.preimage (continuous_apply p.1.1)
  ext y; simp only [Set.mem_sInter, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_ball, g]
  refine ⟨fun hy ↦ funext fun d ↦ eq_of_dist_eq_zero (by_contra fun hne ↦ ?_), fun hy ⟨d, n⟩ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_of_le_of_ne dist_nonneg (Ne.symm hne))
    exact not_lt_of_ge hn.le (hy (d, n))
  · have hyd : y d.1 = z d := congr_fun hy d; rw [hyd, dist_self]; positivity

end ProductOpenHelpers

section CardInteriorAndNegligible

section BasicDefs

variable {X : Type u} [TopologicalSpace X]

/-- A subset $K \subseteq X$ is a *$G_\lambda$-set* if $K = \bigcap \mathcal{U}$ for a family
$\mathcal{U}$ of open subsets of $X$ of cardinality at most $\lambda$. -/
def IsGCardSet (lam : Cardinal.{u}) (K : Set X) : Prop :=
  ∃ U : Set (Set X), (∀ u ∈ U, IsOpen u) ∧ #U ≤ lam ∧ ⋂₀ U = K

lemma isGCardSet_def (lam : Cardinal.{u}) (K : Set X) :
    IsGCardSet lam K = ∃ U : Set (Set X), (∀ u ∈ U, IsOpen u) ∧ #U ≤ lam ∧ ⋂₀ U = K := rfl

@[simp, grind =] lemma isGCardSet_iff (lam : Cardinal.{u}) (K : Set X) :
    IsGCardSet lam K ↔ ∃ U : Set (Set X), (∀ u ∈ U, IsOpen u) ∧ #U ≤ lam ∧ ⋂₀ U = K := Iff.rfl

lemma IsGCardSet.mono {lam₁ lam₂ : Cardinal.{u}} {K : Set X} (h : IsGCardSet lam₁ K)
    (hle : lam₁ ≤ lam₂) : IsGCardSet lam₂ K :=
  let ⟨U, hUo, hUc, hUe⟩ := h; ⟨U, hUo, hUc.trans hle, hUe⟩

/-- A subset $K \subseteq X$ is a $G_\delta$-set if and only if it is a $G_{\aleph_0}$-set. -/
theorem isGδ_iff_isGCardSet_aleph0 {K : Set X} : IsGδ K ↔ IsGCardSet Cardinal.aleph0 K :=
  ⟨fun ⟨U, hUo, hUc, h⟩ ↦ ⟨U, hUo, Cardinal.le_aleph0_iff_set_countable.mpr hUc, h.symm⟩,
   fun ⟨U, hUo, hUc, h⟩ ↦ ⟨U, hUo, Cardinal.le_aleph0_iff_set_countable.mp hUc, h.symm⟩⟩

/-- The *$\lambda$-interior* $P^{(\lambda)}$ of a subset $P \subseteq X$, consisting of all
$x \in P$ contained in an intersection $\bigcap \mathcal{U} \subseteq P$ of at most
$\max(1, \lambda)$ open subsets of $X$. -/
def cardInterior (lam : Cardinal.{u}) (P : Set X) : Set X :=
  {x ∈ P | ∃ U : Set (Set X), (∀ u ∈ U, IsOpen u) ∧ #U ≤ max 1 lam ∧ x ∈ ⋂₀ U ∧ ⋂₀ U ⊆ P}

lemma cardInterior_def (lam : Cardinal.{u}) (P : Set X) : cardInterior lam P =
    {x ∈ P | ∃ U : Set (Set X), (∀ u ∈ U, IsOpen u) ∧ #U ≤ max 1 lam ∧ x ∈ ⋂₀ U ∧ ⋂₀ U ⊆ P} := rfl

@[simp, grind =] lemma mem_cardInterior_iff {lam : Cardinal.{u}} {P : Set X} {x : X} :
    x ∈ cardInterior lam P ↔ x ∈ P ∧
      ∃ U : Set (Set X), (∀ u ∈ U, IsOpen u) ∧ #U ≤ max 1 lam ∧ x ∈ ⋂₀ U ∧ ⋂₀ U ⊆ P := Iff.rfl

lemma cardInterior_subset (lam : Cardinal.{u}) (P : Set X) : cardInterior lam P ⊆ P := fun _ h ↦ h.1

lemma cardInterior_mono {lam : Cardinal.{u}} {P Q : Set X} (hPQ : P ⊆ Q) :
    cardInterior lam P ⊆ cardInterior lam Q := fun _ ⟨hxP, U, hUo, hUc, hxU, hUP⟩ ↦
  ⟨hPQ hxP, U, hUo, hUc, hxU, hUP.trans hPQ⟩

lemma cardInterior_mono_card {lam₁ lam₂ : Cardinal.{u}} (hle : lam₁ ≤ lam₂) (P : Set X) :
    cardInterior lam₁ P ⊆ cardInterior lam₂ P := fun _ ⟨hxP, U, hUo, hUc, hxU, hUP⟩ ↦
  ⟨hxP, U, hUo, hUc.trans (max_le_max le_rfl hle), hxU, hUP⟩

/-- For any finite cardinal $\lambda < \aleph_0$, the $\lambda$-interior coincides with the
ordinary topological interior. -/
theorem cardInterior_eq_interior_of_lt_aleph0 {lam : Cardinal.{u}} (hlam : lam < Cardinal.aleph0)
    (P : Set X) : cardInterior lam P = interior P := by
  refine Subset.antisymm (fun x ⟨_, U, hUo, hUcard, hxU, hUP⟩ ↦ interior_maximal hUP
    ((Cardinal.lt_aleph0_iff_set_finite.mp (hUcard.trans_lt
      (max_lt Cardinal.one_lt_aleph0 hlam))).isOpen_sInter hUo) hxU) fun x hx ↦
    ⟨interior_subset hx, {interior P}, fun _ hu ↦ (mem_singleton_iff.mp hu) ▸ isOpen_interior,
      by simp, by simpa using hx, by simpa using interior_subset⟩

/-- The $0$-interior coincides with the ordinary topological interior. -/
theorem cardInterior_zero (P : Set X) : cardInterior 0 P = interior P :=
  cardInterior_eq_interior_of_lt_aleph0 Cardinal.aleph0_pos P

lemma interior_subset_cardInterior (lam : Cardinal.{u}) (P : Set X) :
    interior P ⊆ cardInterior lam P := (cardInterior_zero P) ▸ cardInterior_mono_card zero_le P

/-- A subset $P \subseteq X$ is *$\tau$-negligible* if $\aleph_0 \le \tau$ and $P^{(\lambda)}$ is
empty for every $\lambda < \tau$. -/
def IsCardNegligible (tau : Cardinal.{u}) (P : Set X) : Prop :=
  Cardinal.aleph0 ≤ tau ∧ ∀ lam : Cardinal.{u}, lam < tau → cardInterior lam P = ∅

lemma isCardNegligible_def (tau : Cardinal.{u}) (P : Set X) : IsCardNegligible tau P =
    (Cardinal.aleph0 ≤ tau ∧ ∀ lam : Cardinal.{u}, lam < tau → cardInterior lam P = ∅) := rfl

@[simp, grind =] lemma isCardNegligible_iff (tau : Cardinal.{u}) (P : Set X) :
    IsCardNegligible tau P ↔
      Cardinal.aleph0 ≤ tau ∧ ∀ lam : Cardinal.{u}, lam < tau → cardInterior lam P = ∅ := Iff.rfl

/-- Characterization of $\tau$-negligibility directly via intersections of families of open sets of
cardinality strictly less than $\tau$. -/
theorem isCardNegligible_iff_forall_sInter {tau : Cardinal.{u}} (htau : Cardinal.aleph0 ≤ tau)
    (P : Set X) : IsCardNegligible tau P ↔
      ∀ U : Set (Set X), (∀ u ∈ U, IsOpen u) → #U < tau → (⋂₀ U).Nonempty → ¬ (⋂₀ U ⊆ P) := by
  refine ⟨fun h U hUo hUcard ⟨x, hxU⟩ hUP ↦ ?_, fun h ↦ ⟨htau, fun lam hlam ↦ ?_⟩⟩
  · have hmem : x ∈ cardInterior (#U) P := ⟨hUP hxU, U, hUo, le_max_right 1 (#U), hxU, hUP⟩
    rw [((isCardNegligible_iff tau P).mp h).2 (#U) hUcard] at hmem; exact hmem
  · exact eq_empty_iff_forall_notMem.mpr fun x ⟨_, U, hUo, hUcard, hxU, hUP⟩ ↦
      h U hUo (hUcard.trans_lt (max_lt (Cardinal.one_lt_aleph0.trans_le htau) hlam)) ⟨x, hxU⟩ hUP

lemma IsCardNegligible.mono {tau : Cardinal.{u}} {P Q : Set X} (hQ : IsCardNegligible tau Q)
    (hPQ : P ⊆ Q) : IsCardNegligible tau P := ⟨hQ.1, fun lam hlam ↦ eq_empty_of_subset_empty
  ((cardInterior_mono hPQ).trans_eq (((isCardNegligible_iff _ _).mp hQ).2 lam hlam))⟩

lemma IsCardNegligible.of_le {tau₁ tau₂ : Cardinal.{u}} {P : Set X}
    (h : IsCardNegligible tau₂ P) (htau₁ : Cardinal.aleph0 ≤ tau₁) (hle : tau₁ ≤ tau₂) :
    IsCardNegligible tau₁ P :=
  ⟨htau₁, fun lam hlam ↦ ((isCardNegligible_iff _ _).mp h).2 lam (hlam.trans_le hle)⟩

lemma IsCardNegligible.interior_eq_empty {tau : Cardinal.{u}} {P : Set X}
    (h : IsCardNegligible tau P) : interior P = ∅ :=
  (cardInterior_zero P) ▸ ((isCardNegligible_iff _ _).mp h).2 0 (Cardinal.aleph0_pos.trans_le h.1)

lemma IsCardNegligible.isNowhereDense_of_isClosed {tau : Cardinal.{u}} {P : Set X}
    (h : IsCardNegligible tau P) (hP : IsClosed P) : IsNowhereDense P :=
  hP.isNowhereDense_iff.mpr h.interior_eq_empty

/-- A closed subset is $\aleph_0$-negligible if and only if it is nowhere dense. -/
theorem isCardNegligible_aleph0_iff_isNowhereDense_of_isClosed {P : Set X} (hP : IsClosed P) :
    IsCardNegligible Cardinal.aleph0 P ↔ IsNowhereDense P :=
  ⟨fun h ↦ h.isNowhereDense_of_isClosed hP, fun h ↦ ⟨le_rfl, fun _ hlam ↦
    (cardInterior_eq_interior_of_lt_aleph0 hlam P).trans (hP.isNowhereDense_iff.mp h)⟩⟩

/-- A subset $P \subseteq X$ is *negligible* if it contains no nonempty intersection of fewer than
$w(X)$ open subsets of $X$. -/
def IsNegligible (P : Set X) : Prop :=
  ∀ U : Set (Set X), (∀ u ∈ U, IsOpen u) → #U < topologicalWeight X → (⋂₀ U).Nonempty →
    ¬ (⋂₀ U ⊆ P)

lemma isNegligible_def (P : Set X) : IsNegligible P = ∀ U : Set (Set X),
    (∀ u ∈ U, IsOpen u) → #U < topologicalWeight X → (⋂₀ U).Nonempty → ¬ (⋂₀ U ⊆ P) := rfl

@[simp, grind =] lemma isNegligible_iff (P : Set X) : IsNegligible P ↔ ∀ U : Set (Set X),
    (∀ u ∈ U, IsOpen u) → #U < topologicalWeight X → (⋂₀ U).Nonempty → ¬ (⋂₀ U ⊆ P) := Iff.rfl

/-- In a topological space with infinite weight $\aleph_0 \le w(X)$, negligibility is equivalent to
$w(X)$-negligibility. -/
theorem isNegligible_iff_isCardNegligible_topologicalWeight
    (hw : Cardinal.aleph0 ≤ topologicalWeight X) (P : Set X) :
    IsNegligible P ↔ IsCardNegligible (topologicalWeight X) P := by
  rw [isNegligible_iff, isCardNegligible_iff_forall_sInter hw]

/-- In a topological space of countable infinite weight $w(X) = \aleph_0$, a closed subset is
negligible if and only if it is nowhere dense. -/
theorem isNegligible_iff_isNowhereDense_of_topologicalWeight_eq_aleph0
    (hw : topologicalWeight X = Cardinal.aleph0) {P : Set X} (hP : IsClosed P) :
    IsNegligible P ↔ IsNowhereDense P := by
  rw [isNegligible_iff_isCardNegligible_topologicalWeight hw.ge, hw]
  exact isCardNegligible_aleph0_iff_isNowhereDense_of_isClosed hP

end BasicDefs

/-- For every metric compactum $X$ (finite or infinite), a closed subset $P \subseteq X$ is
negligible if and only if it is nowhere dense. -/
theorem isNegligible_iff_isNowhereDense_of_compactSpace_metricSpace
    {X : Type u} [MetricSpace X] [CompactSpace X] {P : Set X} (hP : IsClosed P) :
    IsNegligible P ↔ IsNowhereDense P := by
  by_cases hinf : Infinite X
  · have hle : topologicalWeight X ≤ Cardinal.aleph0 := by
      obtain ⟨ℬ, hℬcnt, _, hℬ⟩ := exists_countable_basis X
      exact (topologicalWeight_le_card_of_isTopologicalBasis hℬ).trans
        (Cardinal.le_aleph0_iff_set_countable.mpr hℬcnt)
    have hge : Cardinal.aleph0 ≤ topologicalWeight X :=
      aleph0_le_piWeight.trans (piWeight_le_topologicalWeight X)
    exact isNegligible_iff_isNowhereDense_of_topologicalWeight_eq_aleph0
      (le_antisymm hle hge) hP
  · have : Finite X := not_infinite_iff_finite.mp hinf
    have : DiscreteTopology X :=
      ⟨eq_bot_iff.mpr fun s _ ↦ isClosed_compl_iff.mp (Set.toFinite sᶜ).isClosed⟩
    rcases P.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp [isNegligible_iff, Set.nonempty_iff_ne_empty]
    · refine iff_of_false (fun hneg ↦ ?_) fun hnd ↦ ?_
      · have : Nonempty X := ⟨x⟩
        by_cases hsub : Subsingleton X
        · have hwpos : (0 : Cardinal.{u}) < topologicalWeight X := pos_iff_ne_zero.mpr
            ((topologicalWeight_eq_zero_iff X).not.mpr (not_isEmpty_of_nonempty X))
          refine hneg ∅ (fun _ h ↦ False.elim h) (by simpa using hwpos)
            ⟨x, Set.mem_sInter.mpr fun _ h ↦ False.elim h⟩ fun y _ ↦ ?_
          exact (Subsingleton.elim y x).symm ▸ hx
        · have hnt : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
          have h1lt : (1 : Cardinal.{u}) < topologicalWeight X := by
            obtain ⟨ℬ, hℬbas, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
            have hmem : ∀ y : X, ({y} : Set X) ∈ ℬ := fun y ↦ by
              obtain ⟨B, hBℬ, hyB, hBy⟩ := hℬbas.exists_subset_of_mem_open
                (Set.mem_singleton y) (isOpen_discrete _)
              exact (Subset.antisymm hBy (Set.singleton_subset_iff.mpr hyB)) ▸ hBℬ
            have hinj : Function.Injective (fun y : X ↦ (⟨{y}, hmem y⟩ : ↥ℬ)) :=
              fun y₁ y₂ h ↦ Set.singleton_eq_singleton_iff.mp (congrArg Subtype.val h)
            have h1X : (1 : Cardinal.{u}) < #X := Cardinal.one_lt_iff_nontrivial.mpr hnt
            exact h1X.trans_le ((Cardinal.mk_le_of_injective hinj).trans_eq hℬcard)
          exact hneg {{x}} (fun _ h ↦ (Set.mem_singleton_iff.mp h) ▸ isOpen_discrete _)
            (by simpa using h1lt) ⟨x, by simp⟩ (by simpa using hx)
      · have heq : interior (closure P) = P := by
          rw [hP.closure_eq, (isOpen_discrete P).interior_eq]
        rw [IsNowhereDense, heq] at hnd
        exact (Set.nonempty_iff_ne_empty.mp ⟨x, hx⟩) hnd

section HomeomorphInvariance

private lemma image_sInter_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (U : Set (Set X)) : e '' ⋂₀ U = ⋂₀ ((Set.image e) '' U) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩ v ⟨u, hu, rfl⟩; exact ⟨x, hx u hu, rfl⟩
  · intro hy; refine ⟨e.symm y, fun u hu ↦ ?_, e.apply_symm_apply y⟩
    rcases hy (e '' u) ⟨u, hu, rfl⟩ with ⟨x, hxu, hxy⟩; rw [← hxy, e.symm_apply_apply]; exact hxu

private lemma isOpen_image_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {U : Set (Set X)} (hU : ∀ u ∈ U, IsOpen u) :
    ∀ v ∈ (Set.image e) '' U, IsOpen v := by rintro _ ⟨u, hu, rfl⟩; exact e.isOpenMap u (hU u hu)

private lemma homeomorph_image_symm_eq_preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (S : Set Y) : e.symm '' S = e ⁻¹' S := by
  ext x; exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ (by simpa using hy), fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩⟩

private lemma homeomorph_image_eq_preimage_symm {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (S : Set X) : e '' S = e.symm ⁻¹' S := by
  ext y
  exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ (by simpa using hx), fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homeomorphisms preserve $G_\lambda$-sets under direct image. -/
theorem homeomorph_isGCardSet_image_iff (e : X ≃ₜ Y) {lam : Cardinal.{u}} {K : Set X} :
    IsGCardSet lam (e '' K) ↔ IsGCardSet lam K := by
  refine ⟨fun ⟨V, hVo, hVc, hVe⟩ ↦ ?_, fun ⟨U, hUo, hUc, hUe⟩ ↦ ?_⟩
  · refine ⟨(Set.image e.symm) '' V, isOpen_image_homeomorph e.symm hVo,
      (Cardinal.mk_image_eq e.symm.injective.image_injective).symm ▸ hVc, ?_⟩
    rw [← image_sInter_homeomorph e.symm V, hVe]; ext x; simp
  · refine ⟨(Set.image e) '' U, isOpen_image_homeomorph e hUo,
      (Cardinal.mk_image_eq e.injective.image_injective).symm ▸ hUc, ?_⟩
    rw [← image_sInter_homeomorph e U, hUe]

/-- Homeomorphisms preserve $G_\lambda$-sets under preimage. -/
theorem homeomorph_isGCardSet_preimage_iff (e : X ≃ₜ Y) {lam : Cardinal.{u}} {K : Set Y} :
    IsGCardSet lam (e ⁻¹' K) ↔ IsGCardSet lam K :=
  (homeomorph_image_symm_eq_preimage e K) ▸ homeomorph_isGCardSet_image_iff e.symm

private lemma preimage_cardInterior_subset (e : X ≃ₜ Y) (lam : Cardinal.{u}) (Q : Set Y) :
    e ⁻¹' cardInterior lam Q ⊆ cardInterior lam (e ⁻¹' Q) := by
  rintro x ⟨hxQ, V, hVo, hVcard, hxV, hVQ⟩
  refine ⟨hxQ, (Set.image e.symm) '' V, isOpen_image_homeomorph e.symm hVo,
    (Cardinal.mk_image_eq e.symm.injective.image_injective).symm ▸ hVcard, ?_, ?_⟩
  · rw [← image_sInter_homeomorph e.symm V]; exact ⟨e x, hxV, e.symm_apply_apply x⟩
  · rw [← image_sInter_homeomorph e.symm V, homeomorph_image_symm_eq_preimage]
    exact Set.preimage_mono hVQ

/-- Homeomorphisms commute with `cardInterior` under preimage. -/
theorem homeomorph_preimage_cardInterior (e : X ≃ₜ Y) (lam : Cardinal.{u}) (Q : Set Y) :
    e ⁻¹' cardInterior lam Q = cardInterior lam (e ⁻¹' Q) := by
  refine Subset.antisymm (preimage_cardInterior_subset e lam Q) fun x hx ↦ ?_
  have hx' : e x ∈ e.symm ⁻¹' cardInterior lam (e ⁻¹' Q) := by
    change e.symm (e x) ∈ cardInterior lam (e ⁻¹' Q); simp [hx]
  have hsub := preimage_cardInterior_subset e.symm lam (e ⁻¹' Q) hx'
  rwa [(by ext y; simp : e.symm ⁻¹' (e ⁻¹' Q) = Q)] at hsub

/-- Homeomorphisms commute with `cardInterior` under direct image. -/
theorem homeomorph_image_cardInterior (e : X ≃ₜ Y) (lam : Cardinal.{u}) (P : Set X) :
    e '' cardInterior lam P = cardInterior lam (e '' P) := by
  rw [homeomorph_image_eq_preimage_symm, homeomorph_preimage_cardInterior e.symm,
    homeomorph_image_eq_preimage_symm]

/-- Homeomorphisms preserve $\tau$-negligibility under direct image. -/
theorem homeomorph_isCardNegligible_image_iff (e : X ≃ₜ Y) {tau : Cardinal.{u}}
    {P : Set X} : IsCardNegligible tau (e '' P) ↔ IsCardNegligible tau P := by
  simp only [isCardNegligible_iff, ← homeomorph_image_cardInterior e, Set.image_eq_empty]

/-- Homeomorphisms preserve $\tau$-negligibility under preimage. -/
theorem homeomorph_isCardNegligible_preimage_iff (e : X ≃ₜ Y) {tau : Cardinal.{u}}
    {Q : Set Y} : IsCardNegligible tau (e ⁻¹' Q) ↔ IsCardNegligible tau Q :=
  (homeomorph_image_symm_eq_preimage e Q) ▸ homeomorph_isCardNegligible_image_iff e.symm

private lemma isNegligible_image_of_isNegligible (e : X ≃ₜ Y) {P : Set X} (hP : IsNegligible P) :
    IsNegligible (e '' P) := by
  intro V hVo hVcard ⟨y, hyV⟩ hVP
  refine hP ((Set.image e.symm) '' V) (isOpen_image_homeomorph e.symm hVo)
    (by simpa [Cardinal.mk_image_eq e.symm.injective.image_injective, e.topologicalWeight_eq]
      using hVcard) ?_ ?_
  · rw [← image_sInter_homeomorph e.symm V]; exact ⟨e.symm y, mem_image_of_mem e.symm hyV⟩
  · rw [← image_sInter_homeomorph e.symm V, ← (by ext x; simp : e.symm '' (e '' P) = P)]
    exact image_mono hVP

/-- Homeomorphisms preserve negligibility under direct image. -/
theorem homeomorph_isNegligible_image_iff (e : X ≃ₜ Y) {P : Set X} :
    IsNegligible (e '' P) ↔ IsNegligible P :=
  ⟨fun h ↦ (by ext x; simp : e.symm '' (e '' P) = P) ▸ isNegligible_image_of_isNegligible e.symm h,
    isNegligible_image_of_isNegligible e⟩

/-- Homeomorphisms preserve negligibility under preimage. -/
theorem homeomorph_isNegligible_preimage_iff (e : X ≃ₜ Y) {Q : Set Y} :
    IsNegligible (e ⁻¹' Q) ↔ IsNegligible Q :=
  (homeomorph_image_symm_eq_preimage e Q) ▸ homeomorph_isNegligible_image_iff e.symm

end HomeomorphInvariance

section CantorCube

private def boolListCylinder {A : Type*} (l : List (A × Bool)) : Set (A → Bool) :=
  {x : A → Bool | ∀ p ∈ l, x p.1 = p.2}

private lemma isTopologicalBasis_range_boolListCylinder (A : Type*) :
    IsTopologicalBasis (Set.range (boolListCylinder (A := A))) := by
  classical
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨l, rfl⟩
    have heq : boolListCylinder l = ⋂ p ∈ l.toFinset, (fun x : A → Bool ↦ x p.1) ⁻¹' {p.2} := by
      ext x; simp [boolListCylinder]
    rw [heq]
    exact isOpen_biInter_finset fun p _ ↦ (isOpen_discrete _).preimage (continuous_apply p.1)
  · intro x W hxW hWo; obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hWo x hxW
    refine ⟨boolListCylinder (I.toList.map fun a ↦ (a, x a)), Set.mem_range_self _, ?_,
      fun y hy ↦ hsub fun a ha ↦ ?_⟩
    · intro p hp; rcases List.mem_map.mp hp with ⟨a, -, rfl⟩; rfl
    · have haI : a ∈ I := Finset.mem_coe.mp ha
      exact (hy _ (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr haI, rfl⟩)) ▸ (hu a haI).2

/-- The topological weight of the Cantor cube $A \to \mathrm{Bool}$ over an infinite index type $A$
equals $\#A$. -/
theorem topologicalWeight_cantorCube (A : Type u) [Infinite A] :
    topologicalWeight (A → Bool) = #A := by
  classical
  have hinfPi : Infinite (A → Bool) :=
    Infinite.of_injective (fun a i ↦ decide (i = a)) fun a₁ a₂ h ↦ by
      have h1 : decide (a₁ = a₁) = decide (a₁ = a₂) := congr_fun h a₁
      simp only [decide_true] at h1; exact of_decide_eq_true h1.symm
  have haleph : Cardinal.aleph0 ≤ topologicalWeight (A → Bool) :=
    aleph0_le_piWeight.trans (piWeight_le_topologicalWeight (A → Bool))
  have hAinf : Cardinal.aleph0 ≤ #A := Cardinal.aleph0_le_mk (α := A)
  refine le_antisymm ?_ ?_
  · have h2lt : Cardinal.lift.{u} #Bool < Cardinal.aleph0 :=
      Cardinal.lift_lt_aleph0.mpr (Cardinal.lt_aleph0_of_finite Bool)
    rw [Cardinal.mk_bool, Cardinal.lift_ofNat] at h2lt
    have hprod : #(A × Bool) ≤ #A := by
      rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_bool, Cardinal.lift_ofNat]
      exact (mul_le_mul' le_rfl (h2lt.le.trans hAinf)).trans_eq
        (Cardinal.mul_eq_left hAinf le_rfl (Cardinal.aleph0_pos.trans_le hAinf).ne')
    exact ((topologicalWeight_le_card_of_isTopologicalBasis
      (isTopologicalBasis_range_boolListCylinder A)).trans Cardinal.mk_range_le).trans
      ((Cardinal.mk_list_le_max _).trans (max_le hAinf hprod))
  · obtain ⟨ℬ, hℬbasis, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight (A → Bool)
    have hU : ∀ a : A, ∃ F : Finset ↥ℬ,
        ⋃ B ∈ F, B.1 = (fun x : A → Bool ↦ x a) ⁻¹' {true} := by
      intro a; let S : Set (A → Bool) := (fun x : A → Bool ↦ x a) ⁻¹' {true}
      have hSsub : S ⊆ ⋃ B : {B : ↥ℬ // B.1 ⊆ S}, B.1.1 := fun x hx ↦ by
        obtain ⟨B, hBℬ, hxB, hBS⟩ := hℬbasis.exists_subset_of_mem_open hx
          ((isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply a))
        exact Set.mem_iUnion.mpr ⟨⟨⟨B, hBℬ⟩, hBS⟩, hxB⟩
      obtain ⟨t, ht⟩ :=
        (isClosed_singleton.preimage (continuous_apply a)).isCompact.elim_finite_subcover
          (fun B : {B : ↥ℬ // B.1 ⊆ S} ↦ B.1.1) (fun B ↦ hℬbasis.isOpen B.1.2) hSsub
      refine ⟨t.image Subtype.val, Subset.antisymm ?_ fun x hx ↦ ?_⟩
      · rintro x hx; obtain ⟨B, hBt, hxB⟩ := Set.mem_iUnion₂.mp hx
        obtain ⟨B₀, -, rfl⟩ := Finset.mem_image.mp hBt; exact B₀.2 hxB
      · obtain ⟨B₀, hB₀t, hxB₀⟩ := Set.mem_iUnion₂.mp (ht hx)
        exact Set.mem_iUnion₂.mpr ⟨B₀.1, Finset.mem_image_of_mem _ hB₀t, hxB₀⟩
    choose F hF using hU
    have hinj : Function.Injective F := fun a₁ a₂ h ↦ by
      by_contra hne
      have heq : (fun x : A → Bool ↦ x a₁) ⁻¹' {true} =
          (fun x : A → Bool ↦ x a₂) ⁻¹' {true} := by rw [← hF a₁, ← hF a₂, h]
      have hmem : (fun i ↦ decide (i = a₁)) ∈ (fun x : A → Bool ↦ x a₁) ⁻¹' {true} := by simp
      rw [heq] at hmem; exact hne (by simpa using hmem : a₂ = a₁).symm
    calc #A ≤ #(Finset ↥ℬ) := Cardinal.mk_le_of_injective hinj
      _ ≤ max Cardinal.aleph0 #↥ℬ := mk_finset_le_max_aleph0 _
      _ = #↥ℬ := max_eq_right (hℬcard ▸ haleph)
      _ = topologicalWeight (A → Bool) := hℬcard

/-- Every subset $P \subseteq (A \to \mathrm{Bool})$ of topological weight strictly less than
$\#A$ (with $A$ infinite) is $\#A$-negligible in $A \to \mathrm{Bool}$. -/
theorem isCardNegligible_of_topologicalWeight_lt {A : Type u} [Infinite A]
    {P : Set (A → Bool)} (hwP : topologicalWeight ↥P < #A) : IsCardNegligible (#A) P := by
  classical
  have hAinf : Cardinal.aleph0 ≤ #A := Cardinal.aleph0_le_mk (α := A)
  rw [isCardNegligible_iff_forall_sInter hAinf]; intro U hUo hUcard ⟨x, hxU⟩ hUP
  choose I V hV hVsub using fun u : ↥U ↦ exists_finset_open_pi_subset (hUo u.1 u.2) (hxU u.1 u.2)
  let S : Set A := ⋃ u : ↥U, (I u : Set A)
  have hS_lt : #S < #A := mk_iUnion_finset_lt hAinf hUcard I
  let T : Set A := Sᶜ
  have hT_ge : #A ≤ #T := by
    by_contra! hT_lt; exact (Cardinal.add_lt_of_lt hAinf hS_lt hT_lt).ne (Cardinal.mk_sum_compl S)
  have hT_eq : #T = #A := le_antisymm (Cardinal.mk_set_le T) hT_ge
  have : Infinite T := Cardinal.infinite_iff.mpr (hAinf.trans hT_ge)
  let ψ : (↥T → Bool) → (A → Bool) := fun y a ↦ if h : a ∈ T then y ⟨a, h⟩ else x a
  have hψ_mem : ∀ y : ↥T → Bool, ψ y ∈ P := fun y ↦
    hUP (Set.mem_sInter.mpr fun u hu ↦ hVsub ⟨u, hu⟩ fun a ha ↦ by
      have haT : a ∉ T := fun h ↦ h (Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Finset.mem_coe.mp ha⟩)
      simpa [ψ, haT] using (hV ⟨u, hu⟩ a).2)
  have hψ_cont : Continuous ψ := continuous_pi fun a ↦ by
    by_cases ha : a ∈ T
    · simpa [ψ, ha] using continuous_apply (⟨a, ha⟩ : ↥T)
    · simpa [ψ, ha] using continuous_const
  have hli : Function.LeftInverse (T.domRestrict : (A → Bool) → (↥T → Bool)) ψ := fun y ↦ by
    ext t; exact dite_eq_left t.2
  have hφ_emb : Topology.IsEmbedding (fun y : ↥T → Bool ↦ (⟨ψ y, hψ_mem y⟩ : ↥P)) :=
    Topology.IsEmbedding.of_comp (hψ_cont.subtype_mk _) continuous_subtype_val
      (hli.isEmbedding (Pi.continuous_domRestrict T) hψ_cont)
  have hle := (topologicalWeight_le_of_isEmbedding hφ_emb).trans_eq'
    (topologicalWeight_cantorCube ↥T)
  rw [hT_eq] at hle; exact not_lt_of_ge hle hwP

/-- Every subset $P \subseteq (A \to \mathrm{Bool})$ of topological weight strictly less than
$\#A$ (with $A$ infinite) is negligible in $A \to \mathrm{Bool}$. -/
theorem isNegligible_of_topologicalWeight_lt {A : Type u} [Infinite A]
    {P : Set (A → Bool)} (hwP : topologicalWeight ↥P < #A) : IsNegligible P := by
  rw [isNegligible_iff_isCardNegligible_topologicalWeight, topologicalWeight_cantorCube]
  · exact isCardNegligible_of_topologicalWeight_lt hwP
  · rw [topologicalWeight_cantorCube]; exact Cardinal.aleph0_le_mk (α := A)

end CantorCube

section PointNegligibility

private lemma biInter_openNhds_eq_singleton {X : Type*} [TopologicalSpace X] [T1Space X] (x : X) :
    (⋂ U ∈ openNhds x, U) = ({x} : Set X) := by
  ext y; simp only [Set.mem_iInter, mem_openNhds_iff, Set.mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hy _ hU ↦ hy ▸ hU.2⟩
  by_contra hne; exact hy {y}ᶜ ⟨isClosed_singleton.isOpen_compl, Ne.symm hne⟩ rfl

private lemma pointPseudocharacter_eq_pointCharacter {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Nontrivial X] (x : X) :
    pointPseudocharacter x = pointCharacter x := by
  refine le_antisymm (pointPseudocharacter_le_pointCharacter x) ?_
  rw [pointPseudocharacter_def]; refine le_csInf (nonempty_pointPseudocharacter_set x) ?_
  rintro _ ⟨𝒰, ⟨h𝒰sub, h𝒰inter⟩, rfl⟩
  have hinter : ⋂₀ 𝒰 = ({x} : Set X) := by
    rw [Set.sInter_eq_biInter, h𝒰inter, biInter_openNhds_eq_singleton]
  have h𝒰ne : 𝒰.Nonempty := by
    by_contra hE; rw [Set.not_nonempty_iff_eq_empty] at hE; rw [hE, Set.sInter_empty] at hinter
    obtain ⟨y, hy⟩ := exists_ne x; exact hy (Set.mem_singleton_iff.mp (hinter ▸ Set.mem_univ y))
  by_cases hfin : 𝒰.Finite
  · have hxopen : IsOpen ({x} : Set X) := hinter ▸ hfin.isOpen_sInter fun U hU ↦ (h𝒰sub hU).1
    have hle1 : pointCharacter x ≤ 1 := by
      simpa using pointCharacter_le_of_isBase (ℬ := {({x} : Set X)})
        (fun _ hU ↦ (Set.mem_singleton_iff.mp hU) ▸ ⟨hxopen, rfl⟩)
        fun W hW ↦ ⟨{x}, rfl, Set.singleton_subset_iff.mpr hW.2⟩
    exact hle1.trans (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr h𝒰ne.to_subtype))
  · classical
    have hinf : Cardinal.aleph0 ≤ #↥𝒰 :=
      Cardinal.aleph0_le_mk_iff.mpr (Set.infinite_coe_iff.mpr hfin)
    have hshrink : ∀ U : ↥𝒰, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U.1 := fun U ↦ by
      obtain ⟨V, ⟨hxV, hVo⟩, hclV⟩ :=
        (hasBasis_opens_closure x).mem_iff.mp ((h𝒰sub U.2).1.mem_nhds (h𝒰sub U.2).2)
      exact ⟨V, hVo, hxV, hclV⟩
    choose V hVo hxV hVcl using hshrink
    let ℬ : Set (Set X) := Set.range fun F : {F : Finset ↥𝒰 // F.Nonempty} ↦ ⋂ u ∈ F.1, V u
    have hsub : ℬ ⊆ openNhds x := by
      rintro _ ⟨F, rfl⟩
      exact ⟨isOpen_biInter_finset fun u _ ↦ hVo u, Set.mem_iInter₂.mpr fun u _ ↦ hxV u⟩
    have hbase : ∀ W ∈ openNhds x, ∃ B ∈ ℬ, B ⊆ W := by
      rintro W ⟨hWo, hxW⟩
      have hdisj : Disjoint Wᶜ (⋂ u : ↥𝒰, closure (V u)) := by
        rw [Set.disjoint_left]; intro y hyW hycl
        have hyU : y ∈ ⋂₀ 𝒰 := Set.mem_sInter.mpr fun u hu ↦
          hVcl ⟨u, hu⟩ (Set.mem_iInter.mp hycl ⟨u, hu⟩)
        rw [hinter] at hyU; exact hyW (hyU ▸ hxW)
      obtain ⟨F, hF⟩ := hWo.isClosed_compl.isCompact.elim_finite_subfamily_closed
        (fun u : ↥𝒰 ↦ closure (V u)) (fun _ ↦ isClosed_closure) hdisj
      obtain ⟨u₀, hu₀⟩ := h𝒰ne
      refine ⟨_, ⟨⟨insert ⟨u₀, hu₀⟩ F, Finset.insert_nonempty _ _⟩, rfl⟩, fun y hy ↦ ?_⟩
      by_contra hyW
      exact Set.disjoint_left.mp hF hyW (Set.mem_iInter₂.mpr fun u hu ↦
        subset_closure (Set.mem_iInter₂.mp hy u (Finset.mem_insert_of_mem hu)))
    have hcard : #ℬ ≤ #↥𝒰 := (Cardinal.mk_range_le.trans (Cardinal.mk_subtype_le _)).trans
      ((mk_finset_le_max_aleph0 _).trans_eq (max_eq_right hinf))
    exact (pointCharacter_le_of_isBase hsub hbase).trans hcard

/-- In a compact Hausdorff space $X$ of infinite weight $\aleph_0 \le w(X)$, a singleton $\{x\}$
is negligible if and only if $\chi(x, X) = w(X)$. -/
theorem isNegligible_singleton_iff_pointCharacter_eq {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (hw : Cardinal.aleph0 ≤ topologicalWeight X) (x : X) :
    IsNegligible ({x} : Set X) ↔ pointCharacter x = topologicalWeight X := by
  have : Nontrivial X := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have hbasis : IsTopologicalBasis ({Set.univ} : Set (Set X)) :=
      isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ (Set.mem_singleton_iff.mp h) ▸ isOpen_univ)
        fun y _ hyW _ ↦ ⟨Set.univ, rfl, trivial, fun z _ ↦ (Subsingleton.elim z y).symm ▸ hyW⟩
    exact not_le_of_gt (Cardinal.one_lt_aleph0.trans_le hw)
      (by simpa using topologicalWeight_le_card_of_isTopologicalBasis hbasis)
  have hle : pointCharacter x ≤ topologicalWeight X :=
    (pointCharacter_le_spaceCharacter x).trans (spaceCharacter_le_topologicalWeight X)
  have hps : pointPseudocharacter x = pointCharacter x := pointPseudocharacter_eq_pointCharacter x
  constructor
  · intro hneg; refine le_antisymm hle ?_; by_contra! hlt
    rw [← hps, pointPseudocharacter_def] at hlt
    obtain ⟨𝒰, ⟨h𝒰sub, h𝒰inter⟩, h𝒰card⟩ := csInf_mem (nonempty_pointPseudocharacter_set x)
    have hinter : ⋂₀ 𝒰 = ({x} : Set X) := by
      rw [Set.sInter_eq_biInter, h𝒰inter, biInter_openNhds_eq_singleton]
    exact hneg 𝒰 (fun u hu ↦ (h𝒰sub hu).1) (h𝒰card.symm ▸ hlt)
      ⟨x, hinter ▸ rfl⟩ (hinter ▸ Subset.rfl)
  · intro heq U hUo hUcard ⟨y, hyU⟩ hUsingle
    have hinter : ⋂₀ U = ({x} : Set X) :=
      Subset.antisymm hUsingle (Set.singleton_subset_iff.mpr (hUsingle hyU ▸ hyU))
    have hps_le : pointPseudocharacter x ≤ #U := csInf_le (bddBelow_pointPseudocharacter_set x)
      ⟨U, ⟨fun u hu ↦ ⟨hUo u hu, Set.mem_sInter.mp (hinter ▸ rfl) u hu⟩,
        by rw [← Set.sInter_eq_biInter, hinter, biInter_openNhds_eq_singleton]⟩, rfl⟩
    exact not_le_of_gt hUcard ((heq.symm.trans hps.symm).trans_le hps_le)

/-- Every singleton in an infinite Cantor cube $A \to \mathrm{Bool}$ is negligible. -/
theorem isNegligible_singleton_cantorCube {A : Type u} [Infinite A] (x : A → Bool) :
    IsNegligible ({x} : Set (A → Bool)) := by
  classical
  have hw_eq : topologicalWeight (A → Bool) = #A := topologicalWeight_cantorCube A
  have hw_inf : Cardinal.aleph0 ≤ topologicalWeight (A → Bool) :=
    hw_eq ▸ Cardinal.aleph0_le_mk (α := A)
  rw [isNegligible_singleton_iff_pointCharacter_eq hw_inf x]
  refine le_antisymm
    ((pointCharacter_le_spaceCharacter x).trans (spaceCharacter_le_topologicalWeight _)) ?_
  rw [hw_eq]
  obtain ⟨ℬ, ⟨hℬsub, hℬbase⟩, hℬcard⟩ := exists_eq_pointCharacter x
  have hfin : ∀ B : ↥ℬ, ∃ I : Finset A, ∀ y : A → Bool, (∀ a ∈ I, y a = x a) → y ∈ B.1 := fun B ↦ by
    obtain ⟨I, V, hV, hVsub⟩ := exists_finset_open_pi_subset (hℬsub B.2).1 (hℬsub B.2).2
    exact ⟨I, fun y hy ↦ hVsub fun a ha ↦ (hy a (Finset.mem_coe.mp ha)).symm ▸ (hV a).2⟩
  choose I hI using hfin
  have huniv : (⋃ B : ↥ℬ, (I B : Set A)) = Set.univ := by
    refine Set.eq_univ_of_forall fun a ↦ ?_
    obtain ⟨B, hB, hBsub⟩ := hℬbase ((fun y : A → Bool ↦ y a) ⁻¹' {x a})
      ⟨(isOpen_discrete ({x a} : Set Bool)).preimage (continuous_apply a), rfl⟩
    refine Set.mem_iUnion.mpr ⟨⟨B, hB⟩, ?_⟩
    by_contra haI
    have hmem : Function.update x a (!x a) ∈ B := hI ⟨B, hB⟩ _ fun b hb ↦ by
      have hba : b ≠ a := fun h ↦ haI (h ▸ hb)
      simp [Function.update, hba]
    have heq : Function.update x a (!x a) a = x a := hBsub hmem
    simp at heq
  by_cases hℬfin : #↥ℬ < Cardinal.aleph0
  · have : Finite ↥ℬ := Cardinal.lt_aleph0_iff_finite.mp hℬfin
    have hAfin : (Set.univ : Set A).Finite :=
      huniv ▸ Set.finite_iUnion fun B : ↥ℬ ↦ (I B).finite_toSet
    have : Finite A := Set.finite_univ_iff.mp hAfin
    exact False.elim (_root_.not_finite A)
  · have hℬinf : Cardinal.aleph0 ≤ #↥ℬ := le_of_not_gt hℬfin
    calc #A = #(Set.univ : Set A) := (Cardinal.mk_univ (α := A)).symm
      _ = #(⋃ B : ↥ℬ, (I B : Set A)) := by rw [huniv]
      _ ≤ #↥ℬ := mk_iUnion_finset_le hℬinf le_rfl I
      _ = pointCharacter x := hℬcard

end PointNegligibility

end CardInteriorAndNegligible

end Papers.arxiv_2109_07214
