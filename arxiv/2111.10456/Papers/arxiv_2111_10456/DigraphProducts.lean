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

public import Papers.arxiv_2111_10456.BranchingCounts

/-!
# Configuration Tensor Product, Digraph Cartesian Product, and Hat/Check Operators

This module formalizes the set-of-sets tensor product $\otimes$, the recursive enumeration of root
ancestral configurations, the Cartesian product of directed graphs, caterpillar-like maximal
nodes, and the hat/check/hat-box digraph operators from Section 7 of Egor Lappo (Alimpiev) and
Noah A. Rosenberg, *A lattice
structure for ancestral configurations arising from the relationship between gene trees and
species trees* (`arXiv:2111.10456v3`), under standard Lean axioms:

1. **Configuration tensor product and recursive enumeration**: `configTensorProd`,
   `matchingAncestralConfigs_branch_eq_tensorProd_insert`, `matchingAncestralConfigs_branch`, and
   `numMatchingAncestralConfigs_branch_of_tensorProd`.
2. **Digraph Cartesian product and maximal/minimal nodes**:
   `digraphBoxProd`, `digraphBoxProdIsoCongr`, `digraphBoxProdComm`, `digraphBoxProdAssoc`,
   `IsMaximalNode`, `IsMinimalNode`, and `HasCaterpillarLikeMaxNode`.
3. **Hat, check, and $\widehat{\square}$ operators on digraphs with distinguished maximal node**:
   `digraphHat`, `digraphCheck`, `digraphCheck_digraphHat_iso`, `digraphHat_digraphCheck_iso`,
   `DigraphWithMax`, `DigraphWithMax.Iso`, `emptyGraph`, `unitGraph`, `DigraphWithMax.hat`,
   `DigraphWithMax.boxProd`, `DigraphWithMax.hatBox`, `emptyGraph_hat_iso_unitGraph`, and
   `hatBox_emptyGraph_iso_hat`.

## Main declarations

- `Papers.arxiv_2111_10456.configTensorProd`,
  `Papers.arxiv_2111_10456.matchingAncestralConfigs_branch_eq_tensorProd_insert`,
  `Papers.arxiv_2111_10456.matchingAncestralConfigs_branch`,
  `Papers.arxiv_2111_10456.numMatchingAncestralConfigs_branch_of_tensorProd`
- `Papers.arxiv_2111_10456.digraphBoxProd`, `Papers.arxiv_2111_10456.digraphBoxProdIsoCongr`,
  `Papers.arxiv_2111_10456.digraphBoxProdComm`, `Papers.arxiv_2111_10456.digraphBoxProdAssoc`
- `Papers.arxiv_2111_10456.IsMaximalNode`, `Papers.arxiv_2111_10456.IsMinimalNode`,
  `Papers.arxiv_2111_10456.HasCaterpillarLikeMaxNode`, `Papers.arxiv_2111_10456.digraphHat`,
  `Papers.arxiv_2111_10456.digraphCheck`,
  `Papers.arxiv_2111_10456.digraphCheck_digraphHat_iso`,
  `Papers.arxiv_2111_10456.digraphHat_digraphCheck_iso`
- `Papers.arxiv_2111_10456.DigraphWithMax`, `Papers.arxiv_2111_10456.DigraphWithMax.Iso`,
  `Papers.arxiv_2111_10456.emptyGraph`, `Papers.arxiv_2111_10456.unitGraph`,
  `Papers.arxiv_2111_10456.DigraphWithMax.hat`,
  `Papers.arxiv_2111_10456.DigraphWithMax.boxProd`,
  `Papers.arxiv_2111_10456.DigraphWithMax.hatBox`,
  `Papers.arxiv_2111_10456.emptyGraph_hat_iso_unitGraph`,
  `Papers.arxiv_2111_10456.hatBox_emptyGraph_iso_hat`

## Source correspondence

- `main.tex`:
  - Section 7 (`\label{sec:structure_description}`, lines 373–388), Eq. (2) & Eq. (3):
    `configTensorProd`,
    `matchingAncestralConfigs_branch_eq_tensorProd_insert`, `matchingAncestralConfigs_branch`,
    `numMatchingAncestralConfigs_branch_of_tensorProd`.
  - Section 7, Definition 4 (`\label{def:cart_product}`, lines 392–398): `digraphBoxProd`,
    `digraphBoxProdIsoCongr`, `digraphBoxProdComm`, `digraphBoxProdAssoc`,
    `DigraphWithMax.boxProd`.
  - Section 7 (lines 401–409 & 430–440): `IsMaximalNode`, `IsMinimalNode`,
    `HasCaterpillarLikeMaxNode`, `digraphHat`, `digraphCheck`, `digraphCheck_digraphHat_iso`,
    `digraphHat_digraphCheck_iso`, `DigraphWithMax`, `DigraphWithMax.hat`,
    `DigraphWithMax.hatBox`, `emptyGraph`, `unitGraph`, `emptyGraph_hat_iso_unitGraph`,
    `hatBox_emptyGraph_iso_hat`.

## Formalization Notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2111_10456

/-! ### 1. Configuration Tensor Product and Recursive Enumeration -/

section ConfigTensor

variable {γ : Type*} [DecidableEq γ]

/-- Elementwise union tensor product $A \otimes B = \{a \cup b \mid a \in A,\, b \in B\}$ on
finite families of finite sets. -/
@[expose] def configTensorProd (A B : Finset (Finset γ)) : Finset (Finset γ) :=
  (A ×ˢ B).image fun p ↦ p.1 ∪ p.2

theorem configTensorProd_def (A B : Finset (Finset γ)) :
    configTensorProd A B = (A ×ˢ B).image fun p ↦ p.1 ∪ p.2 := rfl

@[simp, grind =] theorem mem_configTensorProd_iff {A B : Finset (Finset γ)} {c : Finset γ} :
    c ∈ configTensorProd A B ↔ ∃ a ∈ A, ∃ b ∈ B, a ∪ b = c := by
  simp only [configTensorProd_def, mem_image, mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

@[simp] theorem configTensorProd_empty_left (B : Finset (Finset γ)) :
    configTensorProd ∅ B = ∅ := by ext; simp

@[simp] theorem configTensorProd_empty_right (A : Finset (Finset γ)) :
    configTensorProd A ∅ = ∅ := by ext; simp

@[simp] theorem configTensorProd_singleton (a b : Finset γ) :
    configTensorProd {a} {b} = {a ∪ b} := by ext; simp [eq_comm]

theorem configTensorProd_comm (A B : Finset (Finset γ)) :
    configTensorProd A B = configTensorProd B A := by
  ext c; simp only [mem_configTensorProd_iff]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, union_comm b a ▸ h⟩,
    fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, union_comm a b ▸ h⟩⟩

theorem configTensorProd_assoc (A B C : Finset (Finset γ)) :
    configTensorProd (configTensorProd A B) C = configTensorProd A (configTensorProd B C) := by
  ext x; simp only [mem_configTensorProd_iff]
  exact ⟨by rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
            exact ⟨a, ha, b ∪ c, ⟨b, hb, c, hc, rfl⟩, (union_assoc a b c).symm⟩,
         by rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
            exact ⟨a ∪ b, ⟨a, ha, b, hb, rfl⟩, c, hc, union_assoc a b c⟩⟩

theorem configTensorProd_union_left (A₁ A₂ B : Finset (Finset γ)) :
    configTensorProd (A₁ ∪ A₂) B = configTensorProd A₁ B ∪ configTensorProd A₂ B := by
  ext c; simp only [mem_union, mem_configTensorProd_iff]
  exact ⟨by rintro ⟨a, ha | ha, b, hb, h⟩
            exacts [.inl ⟨a, ha, b, hb, h⟩, .inr ⟨a, ha, b, hb, h⟩],
    by rintro (⟨a, ha, b, hb, h⟩ | ⟨a, ha, b, hb, h⟩)
       exacts [⟨a, .inl ha, b, hb, h⟩, ⟨a, .inr ha, b, hb, h⟩]⟩

theorem configTensorProd_union_right (A B₁ B₂ : Finset (Finset γ)) :
    configTensorProd A (B₁ ∪ B₂) = configTensorProd A B₁ ∪ configTensorProd A B₂ := by
  rw [configTensorProd_comm, configTensorProd_union_left, configTensorProd_comm B₁ A,
    configTensorProd_comm B₂ A]

end ConfigTensor

section RecurrenceEnumeration

variable {α : Type*} [DecidableEq α]

private theorem image_configOfCoalescences_fullCoalescenceIdeals {t : BinaryTreeShape α}
    (ht : IsLeafLabeledTree t) :
    (fullCoalescenceIdeals t).image (configOfCoalescences t) =
      insert {t} (matchingAncestralConfigs t) := by
  cases t with
  | leaf a =>
    ext c; simp only [mem_image, mem_fullCoalescenceIdeals_iff, internalSubtrees_leaf,
      subset_empty, mem_insert, matchingAncestralConfigs_leaf, notMem_empty, or_false]
    exact ⟨by rintro ⟨_, ⟨rfl, _⟩, rfl⟩; simp,
      by rintro rfl; exact ⟨∅, ⟨rfl, fun _ h ↦ (notMem_empty _ h).elim⟩, by simp⟩⟩
  | branch l r =>
    ext c; simp only [mem_image, mem_fullCoalescenceIdeals_iff, mem_insert,
      matchingAncestralConfigs_eq_image_coalescenceIdeals ht (isBranch_branch l r),
      mem_coalescenceIdeals_iff, isCoalescenceIdeal_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨I, ⟨hsub, hdown⟩, rfl⟩
      by_cases hroot : .branch l r ∈ I
      · exact .inl (by rw [Subset.antisymm hsub (hdown _ hroot),
          configOfCoalescences_eq_singleton_of_internalSubtrees_subset Subset.rfl])
      · refine .inr ⟨I, ⟨fun u hu ↦ ?_, hdown⟩, rfl⟩
        rw [nonRootInternalSubtrees_eq_erase, mem_erase]
        exact ⟨fun h ↦ hroot (h ▸ hu), hsub hu⟩
    · rintro (rfl | ⟨I, ⟨hsub, hdown⟩, rfl⟩)
      · exact ⟨internalSubtrees (.branch l r),
          ⟨Subset.rfl, fun _ hu ↦ internalSubtrees_subset_of_mem_internalSubtrees hu⟩,
          configOfCoalescences_eq_singleton_of_internalSubtrees_subset Subset.rfl⟩
      · exact ⟨I, ⟨hsub.trans (nonRootInternalSubtrees_subset_internalSubtrees _), hdown⟩, rfl⟩

/-- Compact tensor-product recurrence expressing the root ancestral configurations of
`.branch l r` as the elementwise union product of the extended root configuration sets of `l` and
`r`. -/
theorem matchingAncestralConfigs_branch_eq_tensorProd_insert {l r : BinaryTreeShape α}
    (ht : IsLeafLabeledTree (.branch l r)) :
    matchingAncestralConfigs (.branch l r) =
      configTensorProd (insert {l} (matchingAncestralConfigs l))
        (insert {r} (matchingAncestralConfigs r)) := by
  rcases isLeafLabeledTree_branch.mp ht with ⟨hl, hr, hdisj⟩
  have hdisj_int := disjoint_internalSubtrees_of_disjoint_leafFinset hdisj
  rw [matchingAncestralConfigs_eq_image_coalescenceIdeals ht (isBranch_branch l r),
    ← image_configOfCoalescences_fullCoalescenceIdeals hl,
    ← image_configOfCoalescences_fullCoalescenceIdeals hr]
  ext c; simp only [mem_image, mem_coalescenceIdeals_iff, isCoalescenceIdeal_iff,
    nonRootInternalSubtrees_branch, mem_configTensorProd_iff, mem_fullCoalescenceIdeals_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨I, ⟨hsub, hdown⟩, rfl⟩
    have hnot : .branch l r ∉ I := fun h ↦ (mem_union.mp (hsub h)).elim
      (fun h' ↦ not_branch_mem_subtrees_left l r (internalSubtrees_subset_subtrees l h'))
      (fun h' ↦ not_branch_mem_subtrees_right l r (internalSubtrees_subset_subtrees r h'))
    have hmk : ∀ s, (I ∩ internalSubtrees s) ⊆ internalSubtrees s ∧
        ∀ u ∈ I ∩ internalSubtrees s, internalSubtrees u ⊆ I ∩ internalSubtrees s := fun s ↦
      ⟨inter_subset_right, fun u hu ↦ subset_inter (hdown u (mem_inter.mp hu).1)
        (internalSubtrees_subset_of_mem_internalSubtrees (mem_inter.mp hu).2)⟩
    refine ⟨configOfCoalescences l (I ∩ internalSubtrees l), ⟨_, hmk l, rfl⟩,
      configOfCoalescences r (I ∩ internalSubtrees r), ⟨_, hmk r, rfl⟩, ?_⟩
    rw [configOfCoalescences_branch, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim,
      configOfCoalescences_congr_inter_internalSubtrees l (I₁ := I ∩ internalSubtrees l) (I₂ := I)
        (by rw [inter_assoc, inter_self]),
      configOfCoalescences_congr_inter_internalSubtrees r (I₁ := I ∩ internalSubtrees r) (I₂ := I)
        (by rw [inter_assoc, inter_self])]
  · rintro ⟨_, ⟨Il, ⟨hsub_l, hdown_l⟩, rfl⟩, _, ⟨Ir, ⟨hsub_r, hdown_r⟩, rfl⟩, rfl⟩
    have hnot : .branch l r ∉ Il ∪ Ir := by
      simp only [mem_union, not_or]
      exact ⟨fun h ↦ not_branch_mem_subtrees_left l r
          (internalSubtrees_subset_subtrees l (hsub_l h)),
        fun h ↦ not_branch_mem_subtrees_right l r
          (internalSubtrees_subset_subtrees r (hsub_r h))⟩
    refine ⟨Il ∪ Ir, ⟨union_subset_union hsub_l hsub_r, fun u hu ↦ (mem_union.mp hu).elim
      (fun h ↦ (hdown_l u h).trans subset_union_left)
      (fun h ↦ (hdown_r u h).trans subset_union_right)⟩, ?_⟩
    rw [configOfCoalescences_branch, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim,
      configOfCoalescences_congr_inter_internalSubtrees l (I₁ := Il ∪ Ir) (I₂ := Il)
        (by rw [union_inter_distrib_right,
          disjoint_iff_inter_eq_empty.mp (hdisj_int.symm.mono_left hsub_r), union_empty]),
      configOfCoalescences_congr_inter_internalSubtrees r (I₁ := Il ∪ Ir) (I₂ := Ir)
        (by rw [union_inter_distrib_right,
          disjoint_iff_inter_eq_empty.mp (hdisj_int.mono_left hsub_l), empty_union])]

/-- Four-term decomposition of the root ancestral configurations of `.branch l r` into
configurations formed from internal coalescences in both subtrees, only the right subtree, only
the left subtree, or neither subtree. -/
theorem matchingAncestralConfigs_branch {l r : BinaryTreeShape α}
    (ht : IsLeafLabeledTree (.branch l r)) :
    matchingAncestralConfigs (.branch l r) =
      configTensorProd (matchingAncestralConfigs l) (matchingAncestralConfigs r) ∪
        configTensorProd {{l}} (matchingAncestralConfigs r) ∪
        configTensorProd (matchingAncestralConfigs l) {{r}} ∪ {{l, r}} := by
  rw [matchingAncestralConfigs_branch_eq_tensorProd_insert ht,
    show insert ({l} : Finset (BinaryTreeShape α)) (matchingAncestralConfigs l) =
      matchingAncestralConfigs l ∪ {{l}} by rw [union_comm, insert_eq],
    show insert ({r} : Finset (BinaryTreeShape α)) (matchingAncestralConfigs r) =
      matchingAncestralConfigs r ∪ {{r}} by rw [union_comm, insert_eq],
    configTensorProd_union_left, configTensorProd_union_right,
    configTensorProd_union_right, configTensorProd_singleton,
    show ({l} : Finset (BinaryTreeShape α)) ∪ {r} = {l, r} by ext; simp]
  ext c; simp only [mem_union, mem_singleton]; tauto

/-- Multiplicative branching recurrence $c(\mathrm{branch}\ l\ r) = (c(l) + 1)(c(r) + 1)$ for the
number of root ancestral configurations. -/
theorem numMatchingAncestralConfigs_branch_of_tensorProd {l r : BinaryTreeShape α}
    (ht : IsLeafLabeledTree (.branch l r)) :
    numMatchingAncestralConfigs (.branch l r) =
      (numMatchingAncestralConfigs l + 1) * (numMatchingAncestralConfigs r + 1) :=
  numMatchingAncestralConfigs_branch ht

end RecurrenceEnumeration

/-! ### 2. Digraph Cartesian Product, Caterpillar-Like Maximal Nodes, and Hat/Check Operators -/

section DigraphOps

/-- Cartesian product $G \square H$ of two directed graphs `G` and `H` on `U × V`. -/
@[expose] def digraphBoxProd {U V : Type*} (G : Digraph U) (H : Digraph V) : Digraph (U × V) where
  Adj p q := (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (p.2 = q.2 ∧ G.Adj p.1 q.1)

theorem digraphBoxProd_def {U V : Type*} (G : Digraph U) (H : Digraph V) : digraphBoxProd G H =
    ⟨fun p q ↦ (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (p.2 = q.2 ∧ G.Adj p.1 q.1)⟩ := rfl

@[simp, grind =] theorem digraphBoxProd_adj {U V : Type*} (G : Digraph U) (H : Digraph V)
    (p q : U × V) : (digraphBoxProd G H).Adj p q ↔
      (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (p.2 = q.2 ∧ G.Adj p.1 q.1) := .rfl

/-- Congruence isomorphism for `digraphBoxProd`. -/
def digraphBoxProdIsoCongr {U₁ U₂ V₁ V₂ : Type*} {G₁ : Digraph U₁} {G₂ : Digraph U₂}
    {H₁ : Digraph V₁} {H₂ : Digraph V₂} (e₁ : G₁.Iso G₂) (e₂ : H₁.Iso H₂) :
    (digraphBoxProd G₁ H₁).Iso (digraphBoxProd G₂ H₂) where
  toEquiv := Equiv.prodCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' := by
    simp only [Equiv.prodCongr_apply, Prod.map, digraphBoxProd_adj, Equiv.apply_eq_iff_eq]
    exact or_congr (and_congr Iff.rfl e₂.map_rel_iff) (and_congr Iff.rfl e₁.map_rel_iff)

@[simp] theorem digraphBoxProdIsoCongr_apply {U₁ U₂ V₁ V₂ : Type*} {G₁ : Digraph U₁}
    {G₂ : Digraph U₂} {H₁ : Digraph V₁} {H₂ : Digraph V₂} (e₁ : G₁.Iso G₂) (e₂ : H₁.Iso H₂)
    (p : U₁ × V₁) : digraphBoxProdIsoCongr e₁ e₂ p = (e₁ p.1, e₂ p.2) := by rfl

/-- Commutativity isomorphism for `digraphBoxProd`. -/
def digraphBoxProdComm {U V : Type*} (G : Digraph U) (H : Digraph V) :
    (digraphBoxProd G H).Iso (digraphBoxProd H G) where
  toEquiv := Equiv.prodComm U V
  map_rel_iff' := by simp [or_comm]

/-- Associativity isomorphism for `digraphBoxProd`. -/
def digraphBoxProdAssoc {U V W : Type*} (G : Digraph U) (H : Digraph V) (K : Digraph W) :
    (digraphBoxProd (digraphBoxProd G H) K).Iso (digraphBoxProd G (digraphBoxProd H K)) where
  toEquiv := Equiv.prodAssoc U V W
  map_rel_iff' {p q} := by
    rcases p with ⟨⟨_, _⟩, _⟩; rcases q with ⟨⟨_, _⟩, _⟩
    simp only [Equiv.prodAssoc_apply, digraphBoxProd_adj, Prod.mk.injEq]; tauto

/-- Unique sink `m` of `D`. -/
@[expose] def IsMaximalNode {V : Type*} (D : Digraph V) (m : V) : Prop :=
  (∀ w, ¬ D.Adj m w) ∧ ∀ v, (∀ w, ¬ D.Adj v w) → v = m

theorem isMaximalNode_def {V : Type*} (D : Digraph V) (m : V) :
    IsMaximalNode D m = ((∀ w, ¬ D.Adj m w) ∧ ∀ v, (∀ w, ¬ D.Adj v w) → v = m) := rfl

/-- Unique source `b` of `D`. -/
@[expose] def IsMinimalNode {V : Type*} (D : Digraph V) (b : V) : Prop :=
  (∀ w, ¬ D.Adj w b) ∧ ∀ v, (∀ w, ¬ D.Adj w v) → v = b

theorem isMinimalNode_def {V : Type*} (D : Digraph V) (b : V) :
    IsMinimalNode D b = ((∀ w, ¬ D.Adj w b) ∧ ∀ v, (∀ w, ¬ D.Adj w v) → v = b) := rfl

theorem isMinimalNode_map {U V : Type*} {D₁ : Digraph U} {D₂ : Digraph V} (e : D₁.Iso D₂)
    {b₁ : U} {b₂ : V} (h₁ : IsMinimalNode D₁ b₁) (h₂ : ∀ w, ¬ D₂.Adj w b₂) : e b₁ = b₂ := by
  symm; rw [← e.apply_symm_apply b₂]; congr 1
  exact h₁.2 (e.symm b₂) fun w hw ↦ h₂ (e w) (by simpa [← e.map_rel_iff] using hw)

theorem isMinimalNode_digraphBoxProd {U V : Type*} {G : Digraph U} {H : Digraph V}
    {b₁ : U} {b₂ : V} (hG : IsMinimalNode G b₁) (hH : IsMinimalNode H b₂) :
    IsMinimalNode (digraphBoxProd G H) (b₁, b₂) :=
  ⟨fun ⟨u, v⟩ h ↦ ((digraphBoxProd_adj G H _ _).mp h).elim (fun h' ↦ hH.1 v h'.2)
     (fun h' ↦ hG.1 u h'.2),
   fun ⟨u, v⟩ h ↦ Prod.ext (hG.2 u fun w hw ↦ h (w, v) (.inr ⟨rfl, hw⟩))
     (hH.2 v fun w hw ↦ h (u, w) (.inl ⟨rfl, hw⟩))⟩

/-- A directed graph `D` has a caterpillar-like maximal node at `m` if `m` is the unique maximal
node of `D` and has a unique incoming arc. -/
@[expose] def HasCaterpillarLikeMaxNode {V : Type*} (D : Digraph V) (m : V) : Prop :=
  IsMaximalNode D m ∧ ∃! u, D.Adj u m

theorem hasCaterpillarLikeMaxNode_def {V : Type*} (D : Digraph V) (m : V) :
    HasCaterpillarLikeMaxNode D m = (IsMaximalNode D m ∧ ∃! u, D.Adj u m) := rfl

/-- Hat operator $\widehat{D}$ adjoining a new vertex `none` with an arc from `u` whenever
`m? = some u` (and no new arcs when `m? = none`). -/
@[expose] def digraphHat {V : Type*} (D : Digraph V) (m? : Option V) : Digraph (Option V) where
  Adj x y := match x, y with
    | some u, some v => D.Adj u v | some u, none => m? = some u | none, _ => False

@[simp, grind =] theorem digraphHat_adj_some_some {V : Type*} (D : Digraph V) (m? : Option V)
    (u v : V) : (digraphHat D m?).Adj (some u) (some v) ↔ D.Adj u v := .rfl

@[simp, grind =] theorem digraphHat_adj_some_none {V : Type*} (D : Digraph V) (m? : Option V)
    (u : V) : (digraphHat D m?).Adj (some u) none ↔ m? = some u := .rfl

@[simp] theorem digraphHat_adj_none {V : Type*} (D : Digraph V) (m? : Option V)
    (y : Option V) : ¬ (digraphHat D m?).Adj none y := by cases y <;> simp [digraphHat]

theorem isMaximalNode_digraphHat {V : Type*} (D : Digraph V) (m : V) (hm : IsMaximalNode D m) :
    IsMaximalNode (digraphHat D (some m)) none :=
  ⟨fun w ↦ digraphHat_adj_none D (some m) w,
   (fun | none => fun _ ↦ rfl
        | some u => fun hx ↦ by
            have hu := hm.2 u fun w h ↦ hx (some w) h
            subst hu; exact (hx none rfl).elim)⟩

theorem isMinimalNode_digraphHat {V : Type*} (D : Digraph V) {m b : V} (hb : IsMinimalNode D b) :
    IsMinimalNode (digraphHat D (some m)) (some b) :=
  ⟨(fun | none => fun hx ↦ digraphHat_adj_none D _ _ hx | some u => fun hx ↦ hb.1 u hx),
   (fun | none => fun hx ↦ (hx (some m) rfl).elim
        | some u => fun hx ↦ congrArg some (hb.2 u fun w hw ↦ hx (some w) hw))⟩

theorem hasCaterpillarLikeMaxNode_digraphHat {V : Type*} (D : Digraph V) (m : V)
    (hm : IsMaximalNode D m) : HasCaterpillarLikeMaxNode (digraphHat D (some m)) none :=
  ⟨isMaximalNode_digraphHat D m hm, some m, rfl,
   (fun | none => fun hx ↦ (digraphHat_adj_none D (some m) none hx).elim
        | some _ => fun hx ↦
            congrArg some (Option.some.inj ((digraphHat_adj_some_none _ _ _).mp hx)).symm)⟩

/-- Inverse check operator $\widecheck{D}$ restricting `D` to `{v : V // v ≠ m}` by removing a
vertex `m` and its incident arcs. -/
@[expose] def digraphCheck {V : Type*} (D : Digraph V) (m : V) : Digraph {v : V // v ≠ m} where
  Adj u v := D.Adj u.1 v.1

@[simp, grind =] theorem digraphCheck_adj {V : Type*} (D : Digraph V) (m : V)
    (u v : {v : V // v ≠ m}) : (digraphCheck D m).Adj u v ↔ D.Adj u.1 v.1 := .rfl

/-- Removing the added maximal node from $\widehat{D}$ recovers $D$. -/
def digraphCheck_digraphHat_iso {V : Type*} (D : Digraph V) (m? : Option V) :
    (digraphCheck (digraphHat D m?) none).Iso D where
  toEquiv := ⟨fun x ↦ x.1.get (Option.isSome_iff_ne_none.mpr x.2),
    fun v ↦ ⟨some v, Option.some_ne_none v⟩,
    fun ⟨x, hx⟩ ↦ by cases x with | none => exact (hx rfl).elim | some _ => rfl, fun _ ↦ rfl⟩
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    cases x with | none => exact (hx rfl).elim | some _ =>
    cases y with | none => exact (hy rfl).elim | some _ => rfl

/-- Appending a hat node to $\widecheck{D}$ recovers $D$ when $m$ is caterpillar-like. -/
def digraphHat_digraphCheck_iso {V : Type*} [DecidableEq V] {D : Digraph V} {m : V}
    (hloop : D.IsLoopless) (hcat : HasCaterpillarLikeMaxNode D m) {u : V} (hu : D.Adj u m) :
    (digraphHat (digraphCheck D m) (some ⟨u, hloop.ne_of_adj hu⟩)).Iso D := by
  let f : Option {v : V // v ≠ m} → V := fun | some v => v.1 | none => m
  let g : V → Option {v : V // v ≠ m} := fun v ↦ if hv : v = m then none else some ⟨v, hv⟩
  refine { toEquiv := ⟨f, g, ?_, ?_⟩, map_rel_iff' := ?_ }
  · intro x; cases x with | none => simp [f, g] | some v => simp [f, g, v.2]
  · intro v; by_cases hv : v = m <;> simp [f, g, hv]
  · intro x y; cases x with
    | none =>
      change D.Adj m (f y) ↔ _; simp only [digraphHat_adj_none, iff_false]
      cases y with | none => exact hloop m | some w => exact hcat.1.1 w.1
    | some v => cases y with
      | none =>
        change D.Adj v.1 m ↔ _; simp only [digraphHat_adj_some_none, Option.some.injEq]
        exact ⟨fun h ↦ Subtype.ext (hcat.2.unique h hu).symm, fun h ↦ by rw [← h]; exact hu⟩
      | some w => rfl

/-- Digraph paired with an optional distinguished maximal vertex (`none` when empty). -/
structure DigraphWithMax (V : Type*) where
  /-- Underlying digraph. -/
  digraph : Digraph V
  /-- Optional distinguished maximal vertex. -/
  max? : Option V

/-- Isomorphism of `DigraphWithMax` preserving adjacency and `max?`. -/
structure DigraphWithMax.Iso {U V : Type*} (G : DigraphWithMax U) (H : DigraphWithMax V) where
  /-- Underlying digraph isomorphism. -/
  toIso : G.digraph.Iso H.digraph
  /-- Compatibility with `max?`. -/
  map_max? : G.max?.map toIso = H.max?

/-- Reflexive `DigraphWithMax.Iso`. -/
def DigraphWithMax.Iso.refl {V : Type*} (G : DigraphWithMax V) : G.Iso G where
  toIso := RelIso.refl _
  map_max? := by cases G.max? <;> rfl

/-- Symmetric `DigraphWithMax.Iso`. -/
def DigraphWithMax.Iso.symm {U V : Type*} {G : DigraphWithMax U} {H : DigraphWithMax V}
    (e : G.Iso H) : H.Iso G where
  toIso := e.toIso.symm
  map_max? := by rw [← e.map_max?, Option.map_map]; simp

/-- Transitive composition of `DigraphWithMax.Iso`. -/
def DigraphWithMax.Iso.trans {U V W : Type*} {G : DigraphWithMax U} {H : DigraphWithMax V}
    {K : DigraphWithMax W} (e₁ : G.Iso H) (e₂ : H.Iso K) : G.Iso K where
  toIso := e₁.toIso.trans e₂.toIso
  map_max? := by rw [← e₂.map_max?, ← e₁.map_max?, Option.map_map]; rfl

/-- Empty directed graph $\emptyset$ on `Empty` with no distinguished maximal vertex. -/
@[expose] def emptyGraph : DigraphWithMax Empty := ⟨⊥, none⟩

/-- Single-vertex edgeless directed graph $I$ on `Unit` with maximal vertex `some ()`. -/
@[expose] def unitGraph : DigraphWithMax Unit := ⟨⊥, some ()⟩

@[simp] theorem emptyGraph_digraph : emptyGraph.digraph = ⊥ := rfl
@[simp] theorem emptyGraph_max? : emptyGraph.max? = none := rfl
@[simp] theorem unitGraph_digraph : unitGraph.digraph = ⊥ := rfl
@[simp] theorem unitGraph_max? : unitGraph.max? = some () := rfl

/-- Hat operator lifted to `DigraphWithMax`. -/
@[expose] def DigraphWithMax.hat {V : Type*} (G : DigraphWithMax V) : DigraphWithMax (Option V) :=
  ⟨digraphHat G.digraph G.max?, some none⟩

/-- Cartesian product lifted to `DigraphWithMax`. -/
@[expose] def DigraphWithMax.boxProd {U V : Type*} (G : DigraphWithMax U) (H : DigraphWithMax V) :
    DigraphWithMax (U × V) :=
  ⟨digraphBoxProd G.digraph H.digraph, Option.map₂ Prod.mk G.max? H.max?⟩

/-- Combined hat-product operator $G \widehat{\square} H = \widehat{G} \square \widehat{H}$
applying the hat operator to both operands before taking their Cartesian product. -/
@[expose] def DigraphWithMax.hatBox {U V : Type*} (G : DigraphWithMax U) (H : DigraphWithMax V) :
    DigraphWithMax (Option U × Option V) := G.hat.boxProd H.hat

@[simp] theorem DigraphWithMax.hat_digraph {V : Type*} (G : DigraphWithMax V) :
    G.hat.digraph = digraphHat G.digraph G.max? := rfl

@[simp] theorem DigraphWithMax.hat_max? {V : Type*} (G : DigraphWithMax V) :
    G.hat.max? = some none := rfl

@[simp] theorem DigraphWithMax.boxProd_digraph {U V : Type*}
    (G : DigraphWithMax U) (H : DigraphWithMax V) :
    (G.boxProd H).digraph = digraphBoxProd G.digraph H.digraph := rfl

@[simp] theorem DigraphWithMax.boxProd_max? {U V : Type*}
    (G : DigraphWithMax U) (H : DigraphWithMax V) :
    (G.boxProd H).max? = Option.map₂ Prod.mk G.max? H.max? := rfl

theorem DigraphWithMax.hatBox_def {U V : Type*} (G : DigraphWithMax U) (H : DigraphWithMax V) :
    G.hatBox H = G.hat.boxProd H.hat := rfl

@[simp] theorem DigraphWithMax.hatBox_digraph {U V : Type*}
    (G : DigraphWithMax U) (H : DigraphWithMax V) :
    (G.hatBox H).digraph =
      digraphBoxProd (digraphHat G.digraph G.max?) (digraphHat H.digraph H.max?) := rfl

@[simp] theorem DigraphWithMax.hatBox_max? {U V : Type*}
    (G : DigraphWithMax U) (H : DigraphWithMax V) :
    (G.hatBox H).max? = some (none, none) := rfl

/-- Functoriality of `DigraphWithMax.hat` on isomorphisms. -/
def DigraphWithMax.Iso.hat {U V : Type*} {G : DigraphWithMax U} {H : DigraphWithMax V}
    (e : G.Iso H) : G.hat.Iso H.hat where
  toIso :=
    { toEquiv := Equiv.optionCongr e.toIso.toEquiv
      map_rel_iff' {x y} := by cases x with
        | none => simp
        | some u => cases y with
          | none =>
            simp only [DigraphWithMax.hat_digraph, Equiv.optionCongr_apply, Option.map_some,
              Option.map_none, digraphHat_adj_some_none]
            rw [← e.map_max?]; cases G.max? <;> simp
          | some v => simp [e.toIso.map_rel_iff] }
  map_max? := rfl

/-- Functoriality of `DigraphWithMax.boxProd` on isomorphisms. -/
def DigraphWithMax.Iso.boxProd {U₁ U₂ V₁ V₂ : Type*} {G₁ : DigraphWithMax U₁}
    {G₂ : DigraphWithMax U₂} {H₁ : DigraphWithMax V₁} {H₂ : DigraphWithMax V₂}
    (e₁ : G₁.Iso H₁) (e₂ : G₂.Iso H₂) : (G₁.boxProd G₂).Iso (H₁.boxProd H₂) where
  toIso := digraphBoxProdIsoCongr e₁.toIso e₂.toIso
  map_max? := by
    simp only [DigraphWithMax.boxProd_max?, ← e₁.map_max?, ← e₂.map_max?]
    cases G₁.max? <;> cases G₂.max? <;> rfl

@[simp] theorem DigraphWithMax.Iso.refl_toIso_apply {V : Type*} (G : DigraphWithMax V) (v : V) :
    (DigraphWithMax.Iso.refl G).toIso v = v := by rfl

@[simp] theorem DigraphWithMax.Iso.boxProd_toIso_apply {U₁ U₂ V₁ V₂ : Type*}
    {G₁ : DigraphWithMax U₁} {G₂ : DigraphWithMax U₂} {H₁ : DigraphWithMax V₁}
    {H₂ : DigraphWithMax V₂} (e₁ : G₁.Iso H₁) (e₂ : G₂.Iso H₂) (p : U₁ × U₂) :
    (e₁.boxProd e₂).toIso p = (e₁.toIso p.1, e₂.toIso p.2) := by rfl

/-- Functoriality of `DigraphWithMax.hatBox` on isomorphisms. -/
def DigraphWithMax.Iso.hatBox {U₁ U₂ V₁ V₂ : Type*} {G₁ : DigraphWithMax U₁}
    {G₂ : DigraphWithMax U₂} {H₁ : DigraphWithMax V₁} {H₂ : DigraphWithMax V₂}
    (e₁ : G₁.Iso H₁) (e₂ : G₂.Iso H₂) :
    (G₁.hatBox G₂).Iso (H₁.hatBox H₂) := e₁.hat.boxProd e₂.hat

/-- Canonical isomorphism $\widehat{\emptyset} \simeq I$. -/
def emptyGraph_hat_iso_unitGraph : emptyGraph.hat.Iso unitGraph where
  toIso :=
    { toEquiv := ⟨fun _ ↦ (), fun _ ↦ none, fun | none => rfl | some e => e.elim, fun _ ↦ rfl⟩
      map_rel_iff' {x _} := by cases x with | some e => exact e.elim | none => simp }
  map_max? := rfl

/-- Canonical right-empty simplification $(G \widehat{\square} \emptyset) \simeq \widehat{G}$. -/
def hatBox_emptyGraph_iso_hat {V : Type*} (G : DigraphWithMax V) :
    (G.hatBox emptyGraph).Iso G.hat where
  toIso :=
    { toEquiv := ⟨fun p ↦ p.1, fun x ↦ (x, none),
        fun ⟨_, y⟩ ↦ by cases y with | none => rfl | some e => exact e.elim, fun _ ↦ rfl⟩
      map_rel_iff' {p q} := by
        rcases p with ⟨x, y₁⟩; rcases q with ⟨z, y₂⟩
        cases y₁ with | some e => exact e.elim | none =>
        cases y₂ with | some e => exact e.elim | none => simp }
  map_max? := rfl

end DigraphOps

end Papers.arxiv_2111_10456
