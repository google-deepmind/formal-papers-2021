module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egor Lappo, Noah A. Rosenberg, "A lattice
   structure for ancestral configurations arising from the relationship between gene trees and
   species trees", arXiv:2111.10456 (v3), https://arxiv.org/abs/2111.10456, DOI:
   https://doi.org/10.1016/j.dam.2023.09.033. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10456.Realizations
public import Mathlib.Order.Bounds.Basic

/-!
# Coalescence Poset and Bounded Distributive Lattice of Root Configurations

This module formalizes Section 3 and the concrete 6-leaf realization
and lattice example of Egor Lappo (Alimpiev) and Noah A. Rosenberg, *A lattice structure for
ancestral configurations arising from the relationship between gene trees and species trees*
(`arXiv:2111.10456v3`), under standard Lean axioms, building on and re-exporting `Defs` and
`Realizations`:

1. **Poset and bounded distributive lattice of root configurations**:
   single coalescence steps (`CoalescesStep`), the partial order $\prec$ (`ConfigLe`), the order
   isomorphism between `RootConfig S` and `coalescenceIdeals S` (`rootConfigOrderIsoIdeals`),
   Proposition 1 (`\label{prop:acs_are_lattices}`, `instBoundedOrderRootConfig`,
   `instDistribLatticeRootConfig`, `instLatticeRootConfig`,
   `root_ancestral_configs_are_bounded_lattice`, `isLeast_minConfig_rootConfig`,
   `isGreatest_maxConfig_rootConfig`, `isLUB_rootConfig_sup`, `isGLB_rootConfig_inf`).
2. **Concrete 6-leaf example**:
   `fig1Tree`, `fig1_realizationA_configs`, `fig1_realizationB_configs`, `fig1_rootConfigs_eq`,
   `fig1_numConfigs`, and `fig1_order_relations`.

## Main declarations

- `Papers.arxiv_2111_10456.CoalescesStep`, `Papers.arxiv_2111_10456.ConfigLe`,
  `Papers.arxiv_2111_10456.RootConfig`, `Papers.arxiv_2111_10456.rootConfigOrderIsoIdeals`,
  `Papers.arxiv_2111_10456.instBoundedOrderRootConfig`,
  `Papers.arxiv_2111_10456.instDistribLatticeRootConfig`,
  `Papers.arxiv_2111_10456.instLatticeRootConfig`,
  `Papers.arxiv_2111_10456.root_ancestral_configs_are_bounded_lattice`
- `Papers.arxiv_2111_10456.fig1Tree`, `Papers.arxiv_2111_10456.fig1_realizationA_configs`,
  `Papers.arxiv_2111_10456.fig1_realizationB_configs`,
  `Papers.arxiv_2111_10456.fig1_rootConfigs_eq`, `Papers.arxiv_2111_10456.fig1_numConfigs`,
  `Papers.arxiv_2111_10456.fig1_order_relations`

## Source correspondence

- `main.tex`:
  - Section 2, Figure 1 (`\label{fig:realizations}`, lines 104–116): `fig1Tree`,
    `fig1RealizationA`, `fig1_realizationA_configs`, `fig1RealizationB`,
    `fig1_realizationB_configs`.
  - Section 3 (`\label{sec:construction}`, lines 124–170) & Proposition 1: `CoalescesStep`,
    `ConfigLe`, `RootConfig`,
    `instPartialOrderRootConfig`, `instBoundedOrderRootConfig`, `instDistribLatticeRootConfig`,
    `instLatticeRootConfig`, `root_ancestral_configs_are_bounded_lattice`,
    `isLeast_minConfig_rootConfig`, `isGreatest_maxConfig_rootConfig`, `isLUB_rootConfig_sup`,
    `isGLB_rootConfig_inf`, `fig1_rootConfigs_eq`, `fig1_numConfigs`, `fig1_order_relations`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2111_10456

variable {α : Type*} [DecidableEq α]

/-! ### 1. Partial Order and Bounded Distributive Lattice Structure on $C(S)$ -/

/-- A single coalescence step on configurations of `G`: replacing two distinct sibling lineages
`l, r ∈ a` with their coalesced parent lineage `.branch l r ∈ nonRootInternalSubtrees G` (not
already present in `a`). -/
def CoalescesStep (G : BinaryTreeShape α) (a b : Finset (BinaryTreeShape α)) : Prop :=
  ∃ l r, .branch l r ∈ nonRootInternalSubtrees G ∧
    l ∈ a ∧ r ∈ a ∧ l ≠ r ∧ .branch l r ∉ a ∧ b = insert (.branch l r) ((a.erase l).erase r)

lemma coalescesStep_def (G : BinaryTreeShape α) (a b : Finset (BinaryTreeShape α)) :
    CoalescesStep G a b = (∃ l r, .branch l r ∈ nonRootInternalSubtrees G ∧
      l ∈ a ∧ r ∈ a ∧ l ≠ r ∧ .branch l r ∉ a ∧
      b = insert (.branch l r) ((a.erase l).erase r)) := rfl

theorem CoalescesStep.card_add_one {G : BinaryTreeShape α} {a b : Finset (BinaryTreeShape α)}
    (h : CoalescesStep G a b) : b.card + 1 = a.card := by
  rcases h with ⟨l, r, _, hla, hra, hne, hnot, rfl⟩
  have hr_mem : r ∈ a.erase l := mem_erase.mpr ⟨hne.symm, hra⟩
  have hnot_er : .branch l r ∉ (a.erase l).erase r :=
    fun hm ↦ hnot (erase_subset _ _ (erase_subset _ _ hm))
  rw [card_insert_of_notMem hnot_er, card_erase_of_mem hr_mem, card_erase_of_mem hla]
  have hpos : 2 ≤ a.card := by
    have := card_le_card (insert_subset hla (singleton_subset_iff.mpr hra))
    rwa [card_pair hne] at this
  omega

/-- The partial order `a ≼ b` ($\prec$) on configurations of `G`: `b` is obtained from `a` by zero
or more single coalescence steps. -/
def ConfigLe (G : BinaryTreeShape α) (a b : Finset (BinaryTreeShape α)) : Prop :=
  Relation.ReflTransGen (CoalescesStep G) a b

lemma configLe_def (G : BinaryTreeShape α) (a b : Finset (BinaryTreeShape α)) :
    ConfigLe G a b = Relation.ReflTransGen (CoalescesStep G) a b := rfl

theorem ConfigLe.refl (G : BinaryTreeShape α) (a : Finset (BinaryTreeShape α)) : ConfigLe G a a :=
  Relation.ReflTransGen.refl

theorem ConfigLe.trans {G : BinaryTreeShape α} {a b c : Finset (BinaryTreeShape α)}
    (hab : ConfigLe G a b) (hbc : ConfigLe G b c) : ConfigLe G a c :=
  Relation.ReflTransGen.trans hab hbc

theorem ConfigLe.card_le {G : BinaryTreeShape α} {a b : Finset (BinaryTreeShape α)}
    (h : ConfigLe G a b) : b.card ≤ a.card := by
  induction h with | refl => exact le_rfl | tail _ hstep _ => have := hstep.card_add_one; omega

theorem ConfigLe.eq_of_card_le {G : BinaryTreeShape α} {a b : Finset (BinaryTreeShape α)}
    (h : ConfigLe G a b) (hcard : a.card ≤ b.card) : a = b := by
  induction h with
  | refl => rfl
  | tail h1 hstep _ => have := ConfigLe.card_le h1; have := hstep.card_add_one; omega

theorem ConfigLe.antisymm {G : BinaryTreeShape α} {a b : Finset (BinaryTreeShape α)}
    (hab : ConfigLe G a b) (hba : ConfigLe G b a) : a = b :=
  hab.eq_of_card_le hba.card_le

/-- The carrier type of root ancestral configurations $C(S)$ of a species tree `S`. -/
@[ext]
structure RootConfig (S : BinaryTreeShape α) where
  /-- The underlying finite set of lineages of the configuration. -/
  val : Finset (BinaryTreeShape α)
  /-- Proof that `val` is a root ancestral configuration of `S`. -/
  property : val ∈ matchingAncestralConfigs S

/-- Decidable equality on `RootConfig S`. -/
instance instDecidableEqRootConfig (S : BinaryTreeShape α) : DecidableEq (RootConfig S) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) RootConfig.ext_iff.symm

/-- Canonical equivalence between `RootConfig S` and the subtype of `matchingAncestralConfigs S`. -/
def RootConfig.equivSubtype (S : BinaryTreeShape α) :
    RootConfig S ≃ {c : Finset (BinaryTreeShape α) // c ∈ matchingAncestralConfigs S} where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite type instance on `RootConfig S`. -/
noncomputable instance instFintypeRootConfig (S : BinaryTreeShape α) : Fintype (RootConfig S) :=
  Fintype.ofEquiv {c // c ∈ matchingAncestralConfigs S} (RootConfig.equivSubtype S).symm

/-- Partial order instance on `RootConfig S` defined by `ConfigLe S`. -/
instance instPartialOrderRootConfig (S : BinaryTreeShape α) : PartialOrder (RootConfig S) where
  le x y := ConfigLe S x.val y.val
  le_refl x := ConfigLe.refl S x.val
  le_trans _ _ _ := ConfigLe.trans
  le_antisymm _ _ h1 h2 := RootConfig.ext (ConfigLe.antisymm h1 h2)

@[simp, grind =] theorem rootConfig_le_iff {S : BinaryTreeShape α} (x y : RootConfig S) :
    x ≤ y ↔ ConfigLe S x.val y.val := .rfl

private theorem configOfCoalescences_insert_of_notMem_internalSubtrees
    {t u : BinaryTreeShape α} {I : Finset (BinaryTreeShape α)} (hnot : u ∉ internalSubtrees t) :
    configOfCoalescences t (insert u I) = configOfCoalescences t I := by
  induction t with
  | leaf a => rfl
  | branch l r ihl ihr =>
    simp only [internalSubtrees_branch, mem_insert, mem_union, not_or] at hnot
    rcases hnot with ⟨hne, hnl, hnr⟩
    have hiff : .branch l r ∈ insert u I ↔ .branch l r ∈ I := by simp [Ne.symm hne]
    simp only [configOfCoalescences_branch, hiff, ihl hnl, ihr hnr]

private theorem mem_and_configOfCoalescences_insert_branch {t l r : BinaryTreeShape α}
    (ht : IsLeafLabeledTree t) {I : Finset (BinaryTreeShape α)}
    (hmem : .branch l r ∈ internalSubtrees t)
    (hdown : ∀ u ∈ I ∩ internalSubtrees t, .branch l r ∉ internalSubtrees u)
    (hl : internalSubtrees l ⊆ I) (hr : internalSubtrees r ⊆ I) :
    l ∈ configOfCoalescences t I ∧ r ∈ configOfCoalescences t I ∧
      configOfCoalescences t (insert (.branch l r) I) =
        insert (.branch l r) (((configOfCoalescences t I).erase l).erase r) := by
  induction t with
  | leaf a => simp at hmem
  | branch t₁ t₂ ih₁ ih₂ =>
    rcases isLeafLabeledTree_branch.mp ht with ⟨ht₁, ht₂, hdisj⟩
    have hroot_not : .branch t₁ t₂ ∉ I :=
      fun hroot ↦ hdown (.branch t₁ t₂) (mem_inter.mpr ⟨hroot, by simp⟩) hmem
    simp only [internalSubtrees_branch, mem_insert, mem_union] at hmem
    rcases hmem with heq | hm₁ | hm₂
    · injection heq with h1 h2; subst h1 h2
      have hne : l ≠ r := by
        rintro rfl; obtain ⟨a, ha⟩ := leafFinset_nonempty l
        exact Finset.disjoint_left.mp hdisj ha ha
      have hcfg_l := configOfCoalescences_eq_singleton_of_internalSubtrees_subset hl
      have hcfg_r := configOfCoalescences_eq_singleton_of_internalSubtrees_subset hr
      simp only [configOfCoalescences_branch, hroot_not, ↓reduceIte, mem_insert_self,
        hcfg_l, hcfg_r, mem_union, mem_singleton, true_or, or_true, true_and]
      ext x; simp only [mem_singleton, mem_insert, mem_erase, mem_union]; grind
    · have hne_root : (.branch l r : BinaryTreeShape α) ≠ .branch t₁ t₂ :=
        fun heq ↦ not_branch_mem_subtrees_left t₁ t₂ (heq ▸ internalSubtrees_subset_subtrees t₁ hm₁)
      have hnot₂ : .branch l r ∉ internalSubtrees t₂ :=
        fun h ↦ Finset.disjoint_left.mp
          (disjoint_internalSubtrees_of_disjoint_leafFinset hdisj) hm₁ h
      have hdown₁ : ∀ u ∈ I ∩ internalSubtrees t₁, .branch l r ∉ internalSubtrees u :=
        fun u hu ↦ hdown u (mem_inter.mpr ⟨(mem_inter.mp hu).1, by simp [(mem_inter.mp hu).2]⟩)
      rcases ih₁ ht₁ hm₁ hdown₁ with ⟨hl₁, hr₁, heq₁⟩
      have hcfg₂ := configOfCoalescences_insert_of_notMem_internalSubtrees (I := I) hnot₂
      have hl_not₂ : l ∉ configOfCoalescences t₂ I :=
        fun h ↦ Finset.disjoint_left.mp (disjoint_subtrees_of_disjoint_leafFinset hdisj)
          (configOfCoalescences_subset_subtrees t₁ I hl₁)
          (configOfCoalescences_subset_subtrees t₂ I h)
      have hr_not₂ : r ∉ configOfCoalescences t₂ I :=
        fun h ↦ Finset.disjoint_left.mp (disjoint_subtrees_of_disjoint_leafFinset hdisj)
          (configOfCoalescences_subset_subtrees t₁ I hr₁)
          (configOfCoalescences_subset_subtrees t₂ I h)
      have hroot_not' : .branch t₁ t₂ ∉ insert (.branch l r) I := by
        simp [Ne.symm hne_root, hroot_not]
      simp only [configOfCoalescences_branch, hroot_not, hroot_not', ↓reduceIte, mem_union,
        hl₁, hr₁, true_or, true_and, heq₁, hcfg₂]
      ext x; simp only [mem_union, mem_insert, mem_erase]; grind
    · have hne_root : (.branch l r : BinaryTreeShape α) ≠ .branch t₁ t₂ :=
        fun heq ↦ not_branch_mem_subtrees_right t₁ t₂
          (heq ▸ internalSubtrees_subset_subtrees t₂ hm₂)
      have hnot₁ : .branch l r ∉ internalSubtrees t₁ :=
        fun h ↦ Finset.disjoint_left.mp
          (disjoint_internalSubtrees_of_disjoint_leafFinset hdisj) h hm₂
      have hdown₂ : ∀ u ∈ I ∩ internalSubtrees t₂, .branch l r ∉ internalSubtrees u :=
        fun u hu ↦ hdown u (mem_inter.mpr ⟨(mem_inter.mp hu).1, by simp [(mem_inter.mp hu).2]⟩)
      rcases ih₂ ht₂ hm₂ hdown₂ with ⟨hl₂, hr₂, heq₂⟩
      have hcfg₁ := configOfCoalescences_insert_of_notMem_internalSubtrees (I := I) hnot₁
      have hl_not₁ : l ∉ configOfCoalescences t₁ I :=
        fun h ↦ Finset.disjoint_left.mp (disjoint_subtrees_of_disjoint_leafFinset hdisj)
          (configOfCoalescences_subset_subtrees t₁ I h)
          (configOfCoalescences_subset_subtrees t₂ I hl₂)
      have hr_not₁ : r ∉ configOfCoalescences t₁ I :=
        fun h ↦ Finset.disjoint_left.mp (disjoint_subtrees_of_disjoint_leafFinset hdisj)
          (configOfCoalescences_subset_subtrees t₁ I h)
          (configOfCoalescences_subset_subtrees t₂ I hr₂)
      have hroot_not' : .branch t₁ t₂ ∉ insert (.branch l r) I := by
        simp [Ne.symm hne_root, hroot_not]
      simp only [configOfCoalescences_branch, hroot_not, hroot_not', ↓reduceIte, mem_union,
        hl₂, hr₂, or_true, true_and, heq₂, hcfg₁]
      ext x; simp only [mem_union, mem_insert, mem_erase]; grind

theorem coalescesStep_configOfCoalescences_insert {S l r : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) {I : Finset (BinaryTreeShape α)} (hI : IsCoalescenceIdeal S I)
    (hmem : .branch l r ∈ nonRootInternalSubtrees S) (hnot : .branch l r ∉ I)
    (hl : internalSubtrees l ⊆ I) (hr : internalSubtrees r ⊆ I) :
    IsCoalescenceIdeal S (insert (.branch l r) I) ∧
      CoalescesStep S (configOfCoalescences S I)
        (configOfCoalescences S (insert (.branch l r) I)) := by
  have hI' : IsCoalescenceIdeal S (insert (.branch l r) I) := by
    refine ⟨insert_subset hmem hI.1, fun u hu ↦ ?_⟩
    rcases mem_insert.mp hu with rfl | huI
    · rw [internalSubtrees_branch]; exact insert_subset_insert _ (union_subset hl hr)
    · exact (hI.2 u huI).trans (subset_insert _ _)
  have hdown : ∀ u ∈ I ∩ internalSubtrees S, .branch l r ∉ internalSubtrees u :=
    fun u hu hbr ↦ hnot (hI.2 u (mem_inter.mp hu).1 hbr)
  rcases mem_and_configOfCoalescences_insert_branch hS
    (nonRootInternalSubtrees_subset_internalSubtrees S hmem) hdown hl hr with ⟨hl_c, hr_c, heq⟩
  have hbr_tree : IsLeafLabeledTree (.branch l r) :=
    isLeafLabeledTree_of_mem_subtrees hS (nonRootInternalSubtrees_subset_subtrees S hmem)
  have hne : l ≠ r := by
    rintro rfl; obtain ⟨a, ha⟩ := leafFinset_nonempty l
    exact Finset.disjoint_left.mp (isLeafLabeledTree_branch.mp hbr_tree).2.2 ha ha
  have hbr_not_c : .branch l r ∉ configOfCoalescences S I := by
    intro hbr_c; exact hnot (by
      rw [← coalescencesOfConfig_configOfCoalescences hI, coalescencesOfConfig_def]
      exact mem_biUnion.mpr ⟨.branch l r, hbr_c, by simp⟩)
  exact ⟨hI', l, r, hmem, hl_c, hr_c, hne, hbr_not_c, heq⟩

theorem coalescesStep_configOfCoalescences_iff {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) {I : Finset (BinaryTreeShape α)} (hI : IsCoalescenceIdeal S I)
    {b : Finset (BinaryTreeShape α)} :
    CoalescesStep S (configOfCoalescences S I) b ↔
      ∃ l r, .branch l r ∈ nonRootInternalSubtrees S ∧ .branch l r ∉ I ∧
        internalSubtrees l ⊆ I ∧ internalSubtrees r ⊆ I ∧
        b = configOfCoalescences S (insert (.branch l r) I) := by
  constructor
  · rintro ⟨l, r, hmem, hl_c, hr_c, _, _, rfl⟩
    have hl : internalSubtrees l ⊆ I := by
      rw [← coalescencesOfConfig_configOfCoalescences hI, coalescencesOfConfig_def]
      exact fun u hu ↦ mem_biUnion.mpr ⟨l, hl_c, hu⟩
    have hr : internalSubtrees r ⊆ I := by
      rw [← coalescencesOfConfig_configOfCoalescences hI, coalescencesOfConfig_def]
      exact fun u hu ↦ mem_biUnion.mpr ⟨r, hr_c, hu⟩
    have hnot : .branch l r ∉ I := by
      intro hbrI
      rw [← coalescencesOfConfig_configOfCoalescences hI, coalescencesOfConfig_def,
        mem_biUnion] at hbrI
      rcases hbrI with ⟨w, hw_c, hbr_w⟩
      have hlw : l ∈ subtrees w :=
        mem_subtrees_trans (by simp) (internalSubtrees_subset_subtrees w hbr_w)
      have hne_lw : l ≠ w := fun heq ↦ by
        subst heq; exact not_branch_mem_subtrees_left l r (internalSubtrees_subset_subtrees l hbr_w)
      exact not_mem_subtrees_of_mem_configOfCoalescences hS hl_c hw_c hne_lw hlw
    have hdown : ∀ u ∈ I ∩ internalSubtrees S, .branch l r ∉ internalSubtrees u :=
      fun u hu hbr ↦ hnot (hI.2 u (mem_inter.mp hu).1 hbr)
    rcases mem_and_configOfCoalescences_insert_branch hS
      (nonRootInternalSubtrees_subset_internalSubtrees S hmem) hdown hl hr with ⟨_, _, heq⟩
    exact ⟨l, r, hmem, hnot, hl, hr, heq.symm⟩
  · rintro ⟨l, r, hmem, hnot, hl, hr, rfl⟩
    exact (coalescesStep_configOfCoalescences_insert hS hI hmem hnot hl hr).2

theorem configLe_of_isCoalescenceIdeal_subset {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) {I₁ I₂ : Finset (BinaryTreeShape α)}
    (hI₁ : IsCoalescenceIdeal S I₁) (hI₂ : IsCoalescenceIdeal S I₂) (hsub : I₁ ⊆ I₂) :
    ConfigLe S (configOfCoalescences S I₁) (configOfCoalescences S I₂) := by
  obtain ⟨k, hk⟩ : ∃ k, (I₂ \ I₁).card = k := ⟨_, rfl⟩
  induction k generalizing I₁ with
  | zero =>
    have heq : I₁ = I₂ := Subset.antisymm hsub (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hk))
    rw [heq]; exact ConfigLe.refl _ _
  | succ k ih =>
    have hne : (I₂ \ I₁).Nonempty := card_pos.mp (by omega)
    obtain ⟨u, hu_mem, hu_min⟩ := (I₂ \ I₁).exists_min_image BinaryTreeShape.numBranches hne
    rcases mem_sdiff.mp hu_mem with ⟨hu₂, hu₁⟩
    have hu_branch : IsBranch u :=
      (mem_internalSubtrees_iff.mp
        (nonRootInternalSubtrees_subset_internalSubtrees S (hI₂.1 hu₂))).2
    rcases isBranch_iff_exists_branch.mp hu_branch with ⟨l, r, rfl⟩
    have hl : internalSubtrees l ⊆ I₁ := by
      intro w hw; have hw₂ : w ∈ I₂ := hI₂.2 (.branch l r) hu₂ (by simp [hw])
      by_contra hw₁
      have hle := hu_min w (mem_sdiff.mpr ⟨hw₂, hw₁⟩)
      have hlt := numBranches_le_of_mem_subtrees (internalSubtrees_subset_subtrees l hw)
      simp only [BinaryTreeShape.numBranches_branch] at hle; omega
    have hr : internalSubtrees r ⊆ I₁ := by
      intro w hw; have hw₂ : w ∈ I₂ := hI₂.2 (.branch l r) hu₂ (by simp [hw])
      by_contra hw₁
      have hle := hu_min w (mem_sdiff.mpr ⟨hw₂, hw₁⟩)
      have hlt := numBranches_le_of_mem_subtrees (internalSubtrees_subset_subtrees r hw)
      simp only [BinaryTreeShape.numBranches_branch] at hle; omega
    rcases coalescesStep_configOfCoalescences_insert hS hI₁ (hI₂.1 hu₂) hu₁ hl hr with
      ⟨hI₁', hstep⟩
    have hcard' : (I₂ \ insert (.branch l r) I₁).card = k := by
      have heq_sdiff : I₂ \ insert (.branch l r) I₁ = (I₂ \ I₁).erase (.branch l r) := by
        ext x; simp [mem_sdiff, mem_erase, mem_insert]; tauto
      rw [heq_sdiff, card_erase_of_mem hu_mem, hk]; rfl
    exact Relation.ReflTransGen.head hstep (ih hI₁' (insert_subset hu₂ hsub) hcard')

theorem isCoalescenceIdeal_and_subset_of_configLe {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) {I₁ : Finset (BinaryTreeShape α)}
    (hI₁ : IsCoalescenceIdeal S I₁) {b : Finset (BinaryTreeShape α)}
    (hle : ConfigLe S (configOfCoalescences S I₁) b) :
    ∃ I₂, IsCoalescenceIdeal S I₂ ∧ I₁ ⊆ I₂ ∧ b = configOfCoalescences S I₂ := by
  generalize ha : configOfCoalescences S I₁ = a at hle
  induction hle generalizing I₁ with
  | refl => exact ⟨I₁, hI₁, Subset.rfl, ha.symm⟩
  | tail _ hstep ih =>
    rcases ih hI₁ ha with ⟨I₂, hI₂, hsub₁₂, rfl⟩
    rcases (coalescesStep_configOfCoalescences_iff hS hI₂).mp hstep with
      ⟨l, r, hmem, hnot, hl, hr, rfl⟩
    have hI₃ := (coalescesStep_configOfCoalescences_insert hS hI₂ hmem hnot hl hr).1
    exact ⟨insert (.branch l r) I₂, hI₃, hsub₁₂.trans (subset_insert _ _), rfl⟩

/-- Under `IsLeafLabeledTree S`, the partial order `ConfigLe S` on root configurations generated by
coalescence ideals corresponds to subset inclusion of the underlying coalescence ideals. -/
theorem configLe_configOfCoalescences_iff {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) {I₁ I₂ : Finset (BinaryTreeShape α)}
    (hI₁ : IsCoalescenceIdeal S I₁) (hI₂ : IsCoalescenceIdeal S I₂) :
    ConfigLe S (configOfCoalescences S I₁) (configOfCoalescences S I₂) ↔ I₁ ⊆ I₂ := by
  refine ⟨fun hle ↦ ?_, configLe_of_isCoalescenceIdeal_subset hS hI₁ hI₂⟩
  rcases isCoalescenceIdeal_and_subset_of_configLe hS hI₁ hle with ⟨I₂', hI₂', hsub, heq⟩
  have hI_eq : I₂ = I₂' := configOfCoalescences_injOn S hI₂ hI₂' heq
  rwa [hI_eq]

theorem isCoalescenceIdeal_coalescencesOfConfig {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (x : RootConfig S) :
    IsCoalescenceIdeal S (coalescencesOfConfig x.val) := by
  rcases (mem_matchingAncestralConfigs_iff hS).mp x.property with ⟨_, I, hI, hx⟩
  rwa [hx, coalescencesOfConfig_configOfCoalescences hI]

@[simp] theorem configOfCoalescences_coalescencesOfConfig {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (x : RootConfig S) :
    configOfCoalescences S (coalescencesOfConfig x.val) = x.val := by
  rcases (mem_matchingAncestralConfigs_iff hS).mp x.property with ⟨_, I, hI, hx⟩
  rw [hx, coalescencesOfConfig_configOfCoalescences hI]

theorem rootConfig_le_iff_coalescencesOfConfig_subset {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (x y : RootConfig S) :
    x ≤ y ↔ coalescencesOfConfig x.val ⊆ coalescencesOfConfig y.val := by
  have hx := isCoalescenceIdeal_coalescencesOfConfig hS x
  have hy := isCoalescenceIdeal_coalescencesOfConfig hS y
  conv_lhs =>
    rw [rootConfig_le_iff, ← configOfCoalescences_coalescencesOfConfig hS x,
      ← configOfCoalescences_coalescencesOfConfig hS y]
  exact configLe_configOfCoalescences_iff hS hx hy

/-- Order isomorphism between the poset of root ancestral configurations `RootConfig S` and the
poset of coalescence ideals `{I // I ∈ coalescenceIdeals S}` ordered by subset inclusion. -/
noncomputable def rootConfigOrderIsoIdeals {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) :
    RootConfig S ≃o {I : Finset (BinaryTreeShape α) // I ∈ coalescenceIdeals S} where
  toFun x := ⟨coalescencesOfConfig x.val,
    mem_coalescenceIdeals_iff.mpr (isCoalescenceIdeal_coalescencesOfConfig hS x)⟩
  invFun I := ⟨configOfCoalescences S I.1,
    (mem_matchingAncestralConfigs_iff hS).mpr ⟨hB, I.1, mem_coalescenceIdeals_iff.mp I.2, rfl⟩⟩
  left_inv x := RootConfig.ext (configOfCoalescences_coalescencesOfConfig hS x)
  right_inv I := Subtype.ext (coalescencesOfConfig_configOfCoalescences
    (mem_coalescenceIdeals_iff.mp I.2))
  map_rel_iff' {x y} := (rootConfig_le_iff_coalescencesOfConfig_subset hS x y).symm

/-- The minimal root configuration $c_{\min}$ of `S`, consisting of all single-leaf subtrees. -/
def minConfig (S : BinaryTreeShape α) : Finset (BinaryTreeShape α) := leafSubtrees S

lemma minConfig_def (S : BinaryTreeShape α) : minConfig S = leafSubtrees S := rfl

/-- The maximal root configuration $c_{\max}$ of `S`, consisting of the two immediate descendant
subtrees of the root when `S` is a branch. -/
def maxConfig (S : BinaryTreeShape α) : Finset (BinaryTreeShape α) :=
  configOfCoalescences S (nonRootInternalSubtrees S)

lemma maxConfig_def (S : BinaryTreeShape α) :
    maxConfig S = configOfCoalescences S (nonRootInternalSubtrees S) := rfl

@[simp] theorem maxConfig_branch (l r : BinaryTreeShape α) : maxConfig (.branch l r) = {l, r} :=
  configOfCoalescences_nonRootInternalSubtrees l r

theorem minConfig_mem_matchingAncestralConfigs {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) :
    minConfig S ∈ matchingAncestralConfigs S :=
  (mem_matchingAncestralConfigs_iff hS).mpr
    ⟨hB, ∅, isCoalescenceIdeal_empty S, (configOfCoalescences_empty S).symm⟩

theorem maxConfig_mem_matchingAncestralConfigs {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) :
    maxConfig S ∈ matchingAncestralConfigs S :=
  (mem_matchingAncestralConfigs_iff hS).mpr
    ⟨hB, nonRootInternalSubtrees S, isCoalescenceIdeal_nonRootInternalSubtrees S, rfl⟩

/-- Bounded order structure on `RootConfig S` with least element `minConfig S` ($c_{\min}$) and
greatest element `maxConfig S` ($c_{\max}$). -/
@[instance_reducible]
noncomputable def instBoundedOrderRootConfig {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) : BoundedOrder (RootConfig S) where
  top := ⟨maxConfig S, maxConfig_mem_matchingAncestralConfigs hS hB⟩
  le_top x := by
    rw [rootConfig_le_iff_coalescencesOfConfig_subset hS]
    change coalescencesOfConfig x.val ⊆
      coalescencesOfConfig (configOfCoalescences S (nonRootInternalSubtrees S))
    rw [coalescencesOfConfig_configOfCoalescences (isCoalescenceIdeal_nonRootInternalSubtrees S)]
    exact (isCoalescenceIdeal_coalescencesOfConfig hS x).1
  bot := ⟨minConfig S, minConfig_mem_matchingAncestralConfigs hS hB⟩
  bot_le x := by
    rw [rootConfig_le_iff_coalescencesOfConfig_subset hS]
    change coalescencesOfConfig (leafSubtrees S) ⊆ coalescencesOfConfig x.val
    rw [← configOfCoalescences_empty S,
      coalescencesOfConfig_configOfCoalescences (isCoalescenceIdeal_empty S)]
    exact empty_subset _

/-- Join (least upper bound) of two root ancestral configurations in `RootConfig S`. -/
noncomputable def RootConfig.sup {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S)
    (hB : IsBranch S) (x y : RootConfig S) : RootConfig S :=
  ⟨configOfCoalescences S (coalescencesOfConfig x.val ∪ coalescencesOfConfig y.val),
    (mem_matchingAncestralConfigs_iff hS).mpr ⟨hB, _,
      (isCoalescenceIdeal_coalescencesOfConfig hS x).union
        (isCoalescenceIdeal_coalescencesOfConfig hS y), rfl⟩⟩

/-- Meet (greatest lower bound) of two root ancestral configurations in `RootConfig S`. -/
noncomputable def RootConfig.inf {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S)
    (hB : IsBranch S) (x y : RootConfig S) : RootConfig S :=
  ⟨configOfCoalescences S (coalescencesOfConfig x.val ∩ coalescencesOfConfig y.val),
    (mem_matchingAncestralConfigs_iff hS).mpr ⟨hB, _,
      (isCoalescenceIdeal_coalescencesOfConfig hS x).inter
        (isCoalescenceIdeal_coalescencesOfConfig hS y), rfl⟩⟩

@[simp] theorem coalescencesOfConfig_rootConfig_sup {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) (x y : RootConfig S) :
    coalescencesOfConfig (RootConfig.sup hS hB x y).val =
      coalescencesOfConfig x.val ∪ coalescencesOfConfig y.val :=
  coalescencesOfConfig_configOfCoalescences ((isCoalescenceIdeal_coalescencesOfConfig hS x).union
    (isCoalescenceIdeal_coalescencesOfConfig hS y))

@[simp] theorem coalescencesOfConfig_rootConfig_inf {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) (x y : RootConfig S) :
    coalescencesOfConfig (RootConfig.inf hS hB x y).val =
      coalescencesOfConfig x.val ∩ coalescencesOfConfig y.val :=
  coalescencesOfConfig_configOfCoalescences ((isCoalescenceIdeal_coalescencesOfConfig hS x).inter
    (isCoalescenceIdeal_coalescencesOfConfig hS y))

/-- Distributive lattice structure on `RootConfig S` for any uniquely leaf-labeled branch tree
`S`. -/
@[instance_reducible]
noncomputable def instDistribLatticeRootConfig {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) : DistribLattice (RootConfig S) where
  sup := RootConfig.sup hS hB
  le_sup_left x y := by
    rw [rootConfig_le_iff_coalescencesOfConfig_subset hS, coalescencesOfConfig_rootConfig_sup]
    exact subset_union_left
  le_sup_right x y := by
    rw [rootConfig_le_iff_coalescencesOfConfig_subset hS, coalescencesOfConfig_rootConfig_sup]
    exact subset_union_right
  sup_le x y z hxz hyz := by
    rw [rootConfig_le_iff_coalescencesOfConfig_subset hS] at hxz hyz ⊢
    rw [coalescencesOfConfig_rootConfig_sup]; exact union_subset hxz hyz
  inf := RootConfig.inf hS hB
  inf_le_left x y := by
    rw [rootConfig_le_iff_coalescencesOfConfig_subset hS, coalescencesOfConfig_rootConfig_inf]
    exact inter_subset_left
  inf_le_right x y := by
    rw [rootConfig_le_iff_coalescencesOfConfig_subset hS, coalescencesOfConfig_rootConfig_inf]
    exact inter_subset_right
  le_inf x y z hxy hxz := by
    rw [rootConfig_le_iff_coalescencesOfConfig_subset hS] at hxy hxz ⊢
    rw [coalescencesOfConfig_rootConfig_inf]; exact subset_inter hxy hxz
  le_sup_inf x y z := by
    rw [rootConfig_le_iff_coalescencesOfConfig_subset hS]
    change coalescencesOfConfig (RootConfig.inf hS hB (RootConfig.sup hS hB x y)
      (RootConfig.sup hS hB x z)).val ⊆
      coalescencesOfConfig (RootConfig.sup hS hB x (RootConfig.inf hS hB y z)).val
    simp [union_inter_distrib_left]

/-- Lattice structure on `RootConfig S` for any uniquely leaf-labeled branch tree `S`. -/
@[instance_reducible]
noncomputable def instLatticeRootConfig {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) : Lattice (RootConfig S) :=
  (instDistribLatticeRootConfig hS hB).toLattice

/-- The minimal root ancestral configuration `minConfig S` is the least element of `RootConfig S`
with respect to the coalescence partial order `ConfigLe S`. -/
theorem isLeast_minConfig_rootConfig {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) :
    IsLeast (Set.univ : Set (RootConfig S))
      ⟨minConfig S, minConfig_mem_matchingAncestralConfigs hS hB⟩ :=
  ⟨Set.mem_univ _, fun x _ ↦ (instBoundedOrderRootConfig hS hB).bot_le x⟩

/-- The maximal root ancestral configuration `maxConfig S` is the greatest element of
`RootConfig S` with respect to the coalescence partial order `ConfigLe S`. -/
theorem isGreatest_maxConfig_rootConfig {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) :
    IsGreatest (Set.univ : Set (RootConfig S))
      ⟨maxConfig S, maxConfig_mem_matchingAncestralConfigs hS hB⟩ :=
  ⟨Set.mem_univ _, fun x _ ↦ (instBoundedOrderRootConfig hS hB).le_top x⟩

/-- Every pair of root ancestral configurations `x, y : RootConfig S` has `RootConfig.sup hS hB x y`
as its least upper bound with respect to `ConfigLe S`. -/
theorem isLUB_rootConfig_sup {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) (x y : RootConfig S) :
    IsLUB {x, y} (RootConfig.sup hS hB x y) := by
  let L := instLatticeRootConfig hS hB
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rcases Set.mem_insert_iff.mp hz with hzx | hzy
    · rw [hzx]; exact L.le_sup_left x y
    · rw [Set.mem_singleton_iff.mp hzy]; exact L.le_sup_right x y
  · exact L.sup_le x y z (hz (Set.mem_insert x {y}))
      (hz (Set.mem_insert_of_mem x (Set.mem_singleton y)))

/-- Every pair of root ancestral configurations `x, y : RootConfig S` has `RootConfig.inf hS hB x y`
as its greatest lower bound with respect to `ConfigLe S`. -/
theorem isGLB_rootConfig_inf {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) (x y : RootConfig S) :
    IsGLB {x, y} (RootConfig.inf hS hB x y) := by
  let L := instLatticeRootConfig hS hB
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rcases Set.mem_insert_iff.mp hz with hzx | hzy
    · rw [hzx]; exact L.inf_le_left x y
    · rw [Set.mem_singleton_iff.mp hzy]; exact L.inf_le_right x y
  · exact L.le_inf z x y (hz (Set.mem_insert x {y}))
      (hz (Set.mem_insert_of_mem x (Set.mem_singleton y)))

/-- The set $C(S)$ of root ancestral configurations for a matching pair of labeled topologies
$(S, S)$ forms a bounded distributive lattice whose underlying partial order is the coalescence
order `instPartialOrderRootConfig S` (`ConfigLe S`). -/
theorem root_ancestral_configs_are_bounded_lattice {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) :
    ∃ (L : DistribLattice (RootConfig S)) (B : BoundedOrder (RootConfig S)),
      L.toPartialOrder = instPartialOrderRootConfig S ∧
        B.bot.val = minConfig S ∧ B.top.val = maxConfig S :=
  ⟨instDistribLatticeRootConfig hS hB, instBoundedOrderRootConfig hS hB, rfl, rfl, rfl⟩

/-! ### 2. Concrete 6-Leaf Realization and Lattice Example -/

/-- Node $g = (0, 1)$ of the 6-leaf tree $S = ((0, 1)_g, ((2, 3)_h, (4, 5)_i)_\ell)_m$. -/
def fig1NodeG : BinaryTreeShape ℕ := .branch (.leaf 0) (.leaf 1)
/-- Node $h = (2, 3)$ of the 6-leaf tree `fig1Tree`. -/
def fig1NodeH : BinaryTreeShape ℕ := .branch (.leaf 2) (.leaf 3)
/-- Node $i = (4, 5)$ of the 6-leaf tree `fig1Tree`. -/
def fig1NodeI : BinaryTreeShape ℕ := .branch (.leaf 4) (.leaf 5)
/-- Node $\ell = ((2, 3)_h, (4, 5)_i)$ of the 6-leaf tree `fig1Tree`. -/
def fig1NodeL : BinaryTreeShape ℕ := .branch fig1NodeH fig1NodeI
/-- The 6-leaf tree $S = ((0, 1)_g, ((2, 3)_h, (4, 5)_i)_\ell)_m$. -/
def fig1Tree : BinaryTreeShape ℕ := .branch fig1NodeG fig1NodeL

theorem isLeafLabeledTree_fig1Tree : IsLeafLabeledTree fig1Tree := by decide
theorem isBranch_fig1Tree : IsBranch fig1Tree := by decide

/-- First example realization of `fig1Tree` in `fig1Tree`: coalescence $h$ occurs below $\ell$, $g$
occurs on the branch above $g$ below $m$, $i$ occurs on the branch above $\ell$ below $m$, and
$\ell, m$ occur above root $m$. -/
def fig1RealizationA : Realization fig1Tree fig1Tree where
  host u := if u = fig1NodeH then fig1NodeH else if u = fig1NodeG then fig1NodeG
    else if u = fig1NodeI then fig1NodeL else fig1Tree
  host_mem := by decide
  leafFinset_subset := by decide
  host_mono := by decide

/-- Node ancestral configurations in `fig1RealizationA`: $\{2, 3\}$ at $h$, $\{4, 5\}$ at $i$,
$\{0, 1\}$ at $g$, $\{h, 4, 5\}$ at $\ell$, and $\{g, h, i\}$ at root $m$. -/
theorem fig1_realizationA_configs :
    nodeConfig fig1NodeH fig1Tree fig1RealizationA = {.leaf 2, .leaf 3} ∧
      nodeConfig fig1NodeI fig1Tree fig1RealizationA = {.leaf 4, .leaf 5} ∧
      nodeConfig fig1NodeG fig1Tree fig1RealizationA = {.leaf 0, .leaf 1} ∧
      nodeConfig fig1NodeL fig1Tree fig1RealizationA = {fig1NodeH, .leaf 4, .leaf 5} ∧
      nodeConfig fig1Tree fig1Tree fig1RealizationA = {fig1NodeG, fig1NodeH, fig1NodeI} := by
  decide

/-- Second example realization of `fig1Tree` in `fig1Tree`: coalescence $i$ occurs below $\ell$, $h$
occurs on the branch above $\ell$ below $m$, and $g, \ell, m$ occur above root $m$. -/
def fig1RealizationB : Realization fig1Tree fig1Tree where
  host u := if u = fig1NodeI then fig1NodeI else if u = fig1NodeH then fig1NodeL else fig1Tree
  host_mem := by decide
  leafFinset_subset := by decide
  host_mono := by decide

/-- Node ancestral configurations in `fig1RealizationB`: $\{2, 3\}$ at $h$, $\{4, 5\}$ at $i$,
$\{0, 1\}$ at $g$, $\{2, 3, i\}$ at $\ell$, and $\{0, 1, h, i\}$ at root $m$. -/
theorem fig1_realizationB_configs :
    nodeConfig fig1NodeH fig1Tree fig1RealizationB = {.leaf 2, .leaf 3} ∧
      nodeConfig fig1NodeI fig1Tree fig1RealizationB = {.leaf 4, .leaf 5} ∧
      nodeConfig fig1NodeG fig1Tree fig1RealizationB = {.leaf 0, .leaf 1} ∧
      nodeConfig fig1NodeL fig1Tree fig1RealizationB = {.leaf 2, .leaf 3, fig1NodeI} ∧
      nodeConfig fig1Tree fig1Tree fig1RealizationB =
        {.leaf 0, .leaf 1, fig1NodeH, fig1NodeI} := by decide

/-- The 10-element set of root ancestral configurations of `fig1Tree`. -/
def fig1ExpectedConfigs : Finset (Finset (BinaryTreeShape ℕ)) :=
  { {fig1NodeG, fig1NodeL}, {.leaf 0, .leaf 1, fig1NodeL},
    {fig1NodeG, .leaf 2, .leaf 3, .leaf 4, .leaf 5}, {fig1NodeG, .leaf 2, .leaf 3, fig1NodeI},
    {.leaf 0, .leaf 1, .leaf 2, .leaf 3, .leaf 4, .leaf 5},
    {fig1NodeG, fig1NodeH, .leaf 4, .leaf 5}, {.leaf 0, .leaf 1, fig1NodeH, .leaf 4, .leaf 5},
    {.leaf 0, .leaf 1, .leaf 2, .leaf 3, fig1NodeI}, {fig1NodeG, fig1NodeH, fig1NodeI},
    {.leaf 0, .leaf 1, fig1NodeH, fig1NodeI} }

/-- The set $C(S)$ of root ancestral configurations of `fig1Tree` equals `fig1ExpectedConfigs`. -/
theorem fig1_rootConfigs_eq : matchingAncestralConfigs fig1Tree = fig1ExpectedConfigs := by
  rw [matchingAncestralConfigs_eq_image_coalescenceIdeals
    isLeafLabeledTree_fig1Tree isBranch_fig1Tree]; decide

/-- The 6-leaf tree `fig1Tree` has $c(S) = 10$ root ancestral configurations. -/
theorem fig1_numConfigs : numMatchingAncestralConfigs fig1Tree = 10 := by
  rw [numMatchingAncestralConfigs_eq_card_coalescenceIdeals
    isLeafLabeledTree_fig1Tree isBranch_fig1Tree]; decide

/-- Explicit coalescence-order relations on `fig1Tree`:
$\{0,1,h,i\} \prec \{0,1,\ell\}$, $\{g,2,3,4,5\} \prec \{g,2,3,i\}$, and
$\{g,2,3,4,5\} \prec \{g,h,4,5\}$. -/
theorem fig1_order_relations :
    ConfigLe fig1Tree {.leaf 0, .leaf 1, fig1NodeH, fig1NodeI} {.leaf 0, .leaf 1, fig1NodeL} ∧
      ConfigLe fig1Tree {fig1NodeG, .leaf 2, .leaf 3, .leaf 4, .leaf 5}
        {fig1NodeG, .leaf 2, .leaf 3, fig1NodeI} ∧
      ConfigLe fig1Tree {fig1NodeG, .leaf 2, .leaf 3, .leaf 4, .leaf 5}
        {fig1NodeG, fig1NodeH, .leaf 4, .leaf 5} := by
  refine ⟨Relation.ReflTransGen.single ⟨fig1NodeH, fig1NodeI, by decide, by decide, by decide,
      by decide, by decide, by decide⟩,
    Relation.ReflTransGen.single ⟨.leaf 4, .leaf 5, by decide, by decide, by decide,
      by decide, by decide, by decide⟩,
    Relation.ReflTransGen.single ⟨.leaf 2, .leaf 3, by decide, by decide, by decide,
      by decide, by decide, by decide⟩⟩

end Papers.arxiv_2111_10456
