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

public import Papers.arxiv_2111_10456.StructureTheorem

/-!
# Leaf-Label Relabeling Invariance and Cartesian-Product Path Interleaving

This module formalizes injective leaf-relabeling invariance of root ancestral configurations,
labeled histories, and Hasse diagrams, directed paths in general digraphs, the correspondence
between maximal paths in $\widehat{D(S)}$ and labeled histories $H(S)$, and the combinatorial
bijection decomposing directed paths in a Cartesian product $D \square P_{k+1}$ into pairs of a
path in $D$ and a step-interleaving bitstring, supporting Section 8 and
Proposition 8 of Egor Lappo (Alimpiev) and Noah A.
Rosenberg, *A lattice structure for ancestral configurations arising from the relationship between
gene trees and species trees* (`arXiv:2111.10456v3`), under standard Lean axioms:

1. **Injective leaf-relabeling invariance**: `mapTreeLabels`, `IsCaterpillarTree.mapTreeLabels`,
   `numMatchingAncestralConfigs_mapTreeLabels`, `numLabeledHistories_mapTreeLabels`,
   `treeDigraphWithMax_mapTreeLabels_iso`, `shiftTreeLabels`, `shiftTreeLabels_arg_injective`, and
   `shiftTreeLabels_injective`.
2. **Directed paths and hat-extended Hasse paths**: `DigraphPath`,
   `DigraphPath.cast`, `DigraphPath.isoCongr`, `maximalDigraphPathEquivDigraphPath`,
   `digraphPath_hat_equiv`, `hatBottom`, `isMinimalNode_treeDigraphWithMax_hat`,
   `digraphPath_treeDigraphWithMax_hat_equiv_labeledHistory`, and
   `length_digraphPath_treeDigraphWithMax_hat`.
3. **Cartesian-product path interleaving**:
   `digraphPath_boxProd_pathDigraph_equiv` and `natCard_boolList_count`.

## Main declarations

- `Papers.arxiv_2111_10456.mapTreeLabels`,
  `Papers.arxiv_2111_10456.IsCaterpillarTree.mapTreeLabels`,
  `Papers.arxiv_2111_10456.treeDigraphWithMax_mapTreeLabels_iso`,
  `Papers.arxiv_2111_10456.shiftTreeLabels`,
  `Papers.arxiv_2111_10456.shiftTreeLabels_arg_injective`,
  `Papers.arxiv_2111_10456.shiftTreeLabels_injective`
- `Papers.arxiv_2111_10456.DigraphPath`, `Papers.arxiv_2111_10456.DigraphPath.cast`,
  `Papers.arxiv_2111_10456.DigraphPath.isoCongr`,
  `Papers.arxiv_2111_10456.maximalDigraphPathEquivDigraphPath`,
  `Papers.arxiv_2111_10456.digraphPath_hat_equiv`, `Papers.arxiv_2111_10456.hatBottom`,
  `Papers.arxiv_2111_10456.isMinimalNode_treeDigraphWithMax_hat`,
  `Papers.arxiv_2111_10456.digraphPath_treeDigraphWithMax_hat_equiv_labeledHistory`,
  `Papers.arxiv_2111_10456.length_digraphPath_treeDigraphWithMax_hat`
- `Papers.arxiv_2111_10456.digraphPath_boxProd_pathDigraph_equiv`,
  `Papers.arxiv_2111_10456.natCard_boolList_count`

## Source correspondence

- `main.tex`:
  - Section 5, Theorem 3 (`\label{thm:histories_paths}`, lines 235–245) & Section 7
    (`\label{sec:structure_description}`, lines 406–417): `DigraphPath`,
    `maximalDigraphPathEquivDigraphPath`, `digraphPath_hat_equiv`, `hatBottom`,
    `digraphPath_treeDigraphWithMax_hat_equiv_labeledHistory`,
    `length_digraphPath_treeDigraphWithMax_hat`.
  - Section 8 (`\label{sec:families}`, lines 450–453) & Section 8.2, Proposition 8
    (`\label{prop:house_with_caterpillar}`, proof lines 558–560): `mapTreeLabels`,
    `shiftTreeLabels`, `treeDigraphWithMax_mapTreeLabels_iso`,
    `digraphPath_boxProd_pathDigraph_equiv`, `natCard_boolList_count`.

## Formalization Notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2111_10456

/-! ### 1. Injective Leaf-Relabeling Invariance -/

section LabelMapAndPaths

/-- Map `f : β → γ` over all leaf labels of a `BinaryTreeShape`. -/
@[expose] def mapTreeLabels {β γ : Type*} (f : β → γ) : BinaryTreeShape β → BinaryTreeShape γ
  | .leaf a => .leaf (f a)
  | .branch l r => .branch (mapTreeLabels f l) (mapTreeLabels f r)

@[simp] theorem mapTreeLabels_leaf {β γ : Type*} (f : β → γ) (a : β) :
    mapTreeLabels f (.leaf a) = .leaf (f a) := rfl

@[simp] theorem mapTreeLabels_branch {β γ : Type*} (f : β → γ) (l r : BinaryTreeShape β) :
    mapTreeLabels f (.branch l r) = .branch (mapTreeLabels f l) (mapTreeLabels f r) := rfl

theorem mapTreeLabels_injective {β γ : Type*} {f : β → γ} (hf : Injective f) :
    Injective (mapTreeLabels f)
  | .leaf _, .leaf _, h => by
    simp only [mapTreeLabels_leaf, BinaryTreeShape.leaf.injEq] at h; rw [hf h]
  | .branch _ _, .branch _ _, h => by
    simp only [mapTreeLabels_branch, BinaryTreeShape.branch.injEq] at h
    rw [mapTreeLabels_injective hf h.1, mapTreeLabels_injective hf h.2]

@[simp] theorem numBranches_mapTreeLabels {β γ : Type*} (f : β → γ) (t : BinaryTreeShape β) :
    (mapTreeLabels f t).numBranches = t.numBranches := by
  induction t with
  | leaf _ => rfl
  | branch _ _ ihl ihr => simp [ihl, ihr]

@[simp] theorem leafFinset_mapTreeLabels {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (f : β → γ) (t : BinaryTreeShape β) :
    leafFinset (mapTreeLabels f t) = (leafFinset t).image f := by
  induction t with
  | leaf _ => simp
  | branch _ _ ihl ihr => simp [ihl, ihr, Finset.image_union]

theorem IsCaterpillarTree.mapTreeLabels {β γ : Type*} (f : β → γ) {t : BinaryTreeShape β}
    (ht : IsCaterpillarTree t) :
    IsCaterpillarTree (Papers.arxiv_2111_10456.mapTreeLabels f t) := by
  induction t with
  | leaf _ => simp
  | branch l r ihl ihr =>
    simp only [mapTreeLabels_branch, isCaterpillarTree_branch_iff] at ht ⊢
    rcases ht with ⟨⟨a, rfl⟩, hr⟩ | ⟨⟨b, rfl⟩, hl⟩
    exacts [.inl ⟨⟨f a, rfl⟩, ihr hr⟩, .inr ⟨⟨f b, rfl⟩, ihl hl⟩]

theorem isLeafLabeledTree_mapTreeLabels {β γ : Type*} {f : β → γ} (hf : Injective f)
    {t : BinaryTreeShape β} (ht : IsLeafLabeledTree t) :
    IsLeafLabeledTree (mapTreeLabels f t) := by
  classical induction t with
  | leaf _ => simp
  | branch l r ihl ihr =>
    rcases isLeafLabeledTree_branch.mp ht with ⟨hl, hr, hdisj⟩
    rw [mapTreeLabels_branch, isLeafLabeledTree_branch, leafFinset_mapTreeLabels,
      leafFinset_mapTreeLabels, Finset.disjoint_image hf]
    exact ⟨ihl hl, ihr hr, hdisj⟩

@[simp] theorem numMatchingAncestralConfigs_mapTreeLabels {β γ : Type*}
    [DecidableEq β] [DecidableEq γ] {f : β → γ} (hf : Injective f) {t : BinaryTreeShape β}
    (ht : IsLeafLabeledTree t) :
    numMatchingAncestralConfigs (mapTreeLabels f t) = numMatchingAncestralConfigs t := by
  induction t with
  | leaf _ => simp
  | branch l r ihl ihr =>
    have hm := isLeafLabeledTree_mapTreeLabels hf ht
    rcases isLeafLabeledTree_branch.mp ht with ⟨hl, hr, _⟩
    rw [mapTreeLabels_branch] at hm ⊢
    rw [numMatchingAncestralConfigs_branch hm, numMatchingAncestralConfigs_branch ht,
      ihl hl, ihr hr]

@[simp] theorem numLabeledHistories_mapTreeLabels {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {f : β → γ} (hf : Injective f) {t : BinaryTreeShape β} (ht : IsLeafLabeledTree t) :
    numLabeledHistories (mapTreeLabels f t) = numLabeledHistories t := by
  induction t with
  | leaf _ => simp
  | branch l r ihl ihr =>
    have hm := isLeafLabeledTree_mapTreeLabels hf ht
    rcases isLeafLabeledTree_branch.mp ht with ⟨hl, hr, _⟩
    rw [mapTreeLabels_branch] at hm ⊢
    rw [numLabeledHistories_branch hm, numLabeledHistories_branch ht,
      numBranches_mapTreeLabels, numBranches_mapTreeLabels, ihl hl, ihr hr]

/-- Relabeling leaves by an injection `f` induces an isomorphism of `treeDigraphWithMax`. -/
noncomputable def treeDigraphWithMax_mapTreeLabels_iso {β γ : Type*} [DecidableEq β]
    [DecidableEq γ] {f : β → γ} (hf : Injective f) :
    ∀ {t : BinaryTreeShape β}, IsLeafLabeledTree t →
      (treeDigraphWithMax (mapTreeLabels f t)).Iso (treeDigraphWithMax t)
  | .leaf a, _ =>
    (treeDigraphWithMax_leaf_iso_emptyGraph (f a)).trans
      (treeDigraphWithMax_leaf_iso_emptyGraph a).symm
  | .branch l r, ht => by
    have hm := isLeafLabeledTree_mapTreeLabels hf ht
    rcases isLeafLabeledTree_branch.mp ht with ⟨hl, hr, _⟩
    rw [mapTreeLabels_branch] at hm ⊢
    exact (treeDigraphWithMax_branch_iso hm).trans
      (((treeDigraphWithMax_mapTreeLabels_iso hf hl).hatBox
        (treeDigraphWithMax_mapTreeLabels_iso hf hr)).trans
          (treeDigraphWithMax_branch_iso ht).symm)

/-- Shift all `ℕ` leaf labels upward by `k`. -/
abbrev shiftTreeLabels (k : ℕ) (t : BinaryTreeShape ℕ) : BinaryTreeShape ℕ :=
  mapTreeLabels (· + k) t

theorem shiftTreeLabels_def (k : ℕ) (t : BinaryTreeShape ℕ) :
    shiftTreeLabels k t = mapTreeLabels (· + k) t := rfl

theorem shiftTreeLabels_arg_injective (k : ℕ) : Injective (· + k) :=
  fun _ _ ↦ Nat.add_right_cancel

theorem shiftTreeLabels_injective (k : ℕ) : Injective (shiftTreeLabels k) :=
  mapTreeLabels_injective (shiftTreeLabels_arg_injective k)

/-! ### 2. Directed Paths and Hat-Extended Hasse Paths -/

/-- A directed path in `D` from `s` to `t`. -/
@[ext] structure DigraphPath {V : Type*} (D : Digraph V) (s t : V) where
  /-- Sequence of vertices along the path. -/
  vertices : List V
  /-- Initial vertex equals `s`. -/
  head_eq : vertices.head? = some s
  /-- Terminal vertex equals `t`. -/
  getLast_eq : vertices.getLast? = some t
  /-- Consecutive vertices are joined by directed arcs in `D`. -/
  isChain : vertices.IsChain D.Adj

/-- Equivalence of `DigraphPath` types across equalities of digraphs and endpoints. -/
def DigraphPath.cast {V : Type*} {D₁ D₂ : Digraph V} {s₁ s₂ t₁ t₂ : V}
    (hD : D₁ = D₂) (hs : s₁ = s₂) (ht : t₁ = t₂) :
    DigraphPath D₁ s₁ t₁ ≃ DigraphPath D₂ s₂ t₂ := by
  subst hD hs ht; exact Equiv.refl _

private theorem isChain_map {U V : Type*} {R : U → U → Prop} {S : V → V → Prop}
    (f : U → V) (h : ∀ a b, R a b → S (f a) (f b)) :
    ∀ {l : List U}, l.IsChain R → (l.map f).IsChain S
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | _ :: _ :: _, hc => by
    rcases List.isChain_cons_cons.mp hc with ⟨hab, hr⟩
    exact List.isChain_cons_cons.mpr ⟨h _ _ hab, isChain_map f h hr⟩

/-- Transport `DigraphPath` across a digraph isomorphism. -/
def DigraphPath.isoCongr {U V : Type*} {D₁ : Digraph U} {D₂ : Digraph V}
    (e : D₁.Iso D₂) (s t : U) : DigraphPath D₁ s t ≃ DigraphPath D₂ (e s) (e t) where
  toFun p := ⟨p.vertices.map e, by rw [List.head?_map, p.head_eq]; rfl,
    by rw [List.getLast?_map, p.getLast_eq]; rfl,
    isChain_map e (fun _ _ h ↦ e.map_rel_iff.mpr h) p.isChain⟩
  invFun q := ⟨q.vertices.map e.symm, by rw [List.head?_map, q.head_eq]; simp,
    by rw [List.getLast?_map, q.getLast_eq]; simp,
    isChain_map e.symm (fun _ _ h ↦ e.symm.map_rel_iff.mpr h) q.isChain⟩
  left_inv p := by ext1; simp [List.map_map]
  right_inv q := by ext1; simp [List.map_map]

/-- Canonical equivalence between `MaximalDigraphPath S` and `DigraphPath (treeDigraph S)`. -/
def maximalDigraphPathEquivDigraphPath {α : Type*} [DecidableEq α] {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) :
    MaximalDigraphPath S ≃
      DigraphPath (treeDigraph S) (botRootConfig hS hB) (topRootConfig hS hB) where
  toFun p :=
    { vertices := p.vertices
      head_eq := by
        have h := p.head_val
        cases hhd : p.vertices.head? with
        | none => rw [hhd] at h; cases h
        | some _ => rw [hhd] at h; exact congrArg some (RootConfig.ext (Option.some.inj h))
      getLast_eq := by
        have h := p.getLast_val
        cases hlt : p.vertices.getLast? with
        | none => rw [hlt] at h; cases h
        | some _ => rw [hlt] at h; exact congrArg some (RootConfig.ext (Option.some.inj h))
      isChain := p.isChain }
  invFun q := ⟨q.vertices, by rw [q.head_eq]; rfl, by rw [q.getLast_eq]; rfl, q.isChain⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem digraphHat_chain_split {V : Type*} (D : Digraph V) (m : V) :
    ∀ {xs : List (Option V)} {s : V},
      xs.IsChain (digraphHat D (some m)).Adj → xs.head? = some (some s) →
      xs.getLast? = some none →
      ∃ ys : List V, xs = ys.map some ++ [none] ∧
        ys.head? = some s ∧ ys.getLast? = some m ∧ ys.IsChain D.Adj
  | [], _, _, hhd, _ => by cases hhd
  | [_], _, _, hhd, hlt => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhd hlt
    rw [hhd] at hlt; cases hlt
  | x :: y :: rest, s, hc, hhd, hlt => by
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    rcases List.isChain_cons_cons.mp hc with ⟨hxy, hrest⟩
    rcases rest with _ | ⟨z, zs⟩
    · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlt
      subst hlt; have hsm := Option.some.inj ((digraphHat_adj_some_none D (some m) s).mp hxy)
      subst hsm; exact ⟨[m], rfl, rfl, rfl, List.IsChain.singleton m⟩
    · rcases y with _ | v
      · exact (digraphHat_adj_none D (some m) z (List.isChain_cons_cons.mp hrest).1).elim
      · rw [List.getLast?_cons_of_ne_nil (by simp)] at hlt
        rcases digraphHat_chain_split D m hrest rfl hlt with ⟨ys, hys, hy_hd, hy_lt, hy_ch⟩
        rcases ys with _ | ⟨y₀, ys'⟩
        · cases hy_hd
        · simp only [List.head?_cons, Option.some.injEq] at hy_hd; subst hy_hd
          refine ⟨s :: y₀ :: ys', by simp [hys], rfl, ?_, List.isChain_cons_cons.mpr ⟨hxy, hy_ch⟩⟩
          rw [List.getLast?_cons_of_ne_nil (by simp)]; exact hy_lt

private theorem digraphHat_chain_append {V : Type*} (D : Digraph V) (m : V) :
    ∀ {ys : List V}, ys.IsChain D.Adj → ys.getLast? = some m →
      (ys.map some ++ [none]).IsChain (digraphHat D (some m)).Adj
  | [], _, hlt => by cases hlt
  | [_], _, hlt => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hlt; subst hlt
    exact List.isChain_cons_cons.mpr ⟨rfl, List.IsChain.singleton none⟩
  | _ :: _ :: _, hc, hlt => by
    rcases List.isChain_cons_cons.mp hc with ⟨hy, hrest⟩
    rw [List.getLast?_cons_of_ne_nil (by simp)] at hlt
    exact List.isChain_cons_cons.mpr ⟨hy, digraphHat_chain_append D m hrest hlt⟩

/-- Equivalence between paths to `none` in `digraphHat D (some m)` and paths to `m` in `D`. -/
noncomputable def digraphPath_hat_equiv {V : Type*} (D : Digraph V) (m s : V) :
    DigraphPath (digraphHat D (some m)) (some s) none ≃ DigraphPath D s m where
  toFun p :=
    have hsp := digraphHat_chain_split D m p.isChain p.head_eq p.getLast_eq
    { vertices := p.vertices.dropLast.map (·.getD s)
      head_eq := by
        rcases hsp with ⟨_, hys, h, _⟩
        rw [hys, List.dropLast_concat, List.map_map]; simpa using h
      getLast_eq := by
        rcases hsp with ⟨_, hys, _, h, _⟩
        rw [hys, List.dropLast_concat, List.map_map]; simpa using h
      isChain := by
        rcases hsp with ⟨_, hys, _, _, h⟩
        rw [hys, List.dropLast_concat, List.map_map]; simpa using h }
  invFun q := ⟨q.vertices.map some ++ [none],
    by
      have hq := q.head_eq
      cases h : q.vertices with
      | nil => rw [h] at hq; cases hq
      | cons _ _ => rw [h] at hq; simp at hq; simp [hq],
    by simp, digraphHat_chain_append D m q.isChain q.getLast_eq⟩
  left_inv p := by
    rcases digraphHat_chain_split D m p.isChain p.head_eq p.getLast_eq with ⟨_, hys, _, _, _⟩
    ext1; dsimp only; rw [hys, List.dropLast_concat, List.map_map]; simp
  right_inv q := by ext1; simp [List.map_map]

/-- Bottom vertex of `(treeDigraphWithMax S).hat`. -/
@[expose] noncomputable def hatBottom {α : Type*} [DecidableEq α] (S : BinaryTreeShape α)
    (hS : IsLeafLabeledTree S) : Option (RootConfig S) := by
  classical exact if hB : IsBranch S then some (botRootConfig hS hB) else none

@[simp] theorem hatBottom_leaf {α : Type*} [DecidableEq α] (a : α)
    (hS : IsLeafLabeledTree (.leaf a)) : hatBottom (.leaf a) hS = none := by
  classical simp [hatBottom]

theorem hatBottom_of_branch {α : Type*} [DecidableEq α] {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) :
    hatBottom S hS = some (botRootConfig hS hB) := by
  classical simp [hatBottom, hB]

theorem isMinimalNode_treeDigraphWithMax_hat {α : Type*} [DecidableEq α]
    {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S) :
    IsMinimalNode (treeDigraphWithMax S).hat.digraph (hatBottom S hS) := by
  classical cases S with
  | leaf a =>
    rw [hatBottom_leaf]
    exact ⟨(fun | none => fun hx ↦ digraphHat_adj_none _ _ none hx
                | some u => fun _ ↦ ((isEmpty_rootConfig_leaf a).false u).elim),
           (fun | none => fun _ ↦ rfl
                | some u => fun _ ↦ ((isEmpty_rootConfig_leaf a).false u).elim)⟩
  | branch l r =>
    have hB : IsBranch (.branch l r) := isBranch_branch l r
    rw [DigraphWithMax.hat_digraph, treeDigraphWithMax_digraph,
      treeDigraphWithMax_max?_of_branch hS hB, hatBottom_of_branch hS hB]
    exact isMinimalNode_digraphHat _ (isMinimalNode_treeDigraph_bot hS hB)

/-- Equivalence between maximal paths in `(treeDigraphWithMax S).hat` and `LabeledHistory S`. -/
noncomputable def digraphPath_treeDigraphWithMax_hat_equiv_labeledHistory {α : Type*}
    [DecidableEq α] {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S) :
    DigraphPath (treeDigraphWithMax S).hat.digraph (hatBottom S hS) none ≃ LabeledHistory S := by
  classical cases S with
  | leaf a =>
    rw [hatBottom_leaf]
    have huniq_p : ∀ p : DigraphPath (treeDigraphWithMax (.leaf a)).hat.digraph none none,
        p.vertices = [none] := fun p ↦ by
      rcases p with ⟨vs, hhd, _, hc⟩; rcases vs with _ | ⟨x, xs⟩
      · cases hhd
      · rcases xs with _ | ⟨y, _⟩
        · cases hhd; rfl
        · rcases List.isChain_cons_cons.mp hc with ⟨hadj, _⟩; rcases x with _ | u
          · exact (digraphHat_adj_none _ _ y hadj).elim
          · exact ((isEmpty_rootConfig_leaf a).false u).elim
    have huniq_h : ∀ H : LabeledHistory (.leaf a), H.val = [] := fun H ↦ by
      have hm := mem_labeledHistories_iff.mpr H.property
      rw [labeledHistories_leaf, mem_singleton] at hm; exact hm
    exact ⟨fun _ ↦ ⟨[], mem_labeledHistories_iff.mp (by simp [labeledHistories_leaf])⟩,
      fun _ ↦ ⟨[none], rfl, rfl, List.IsChain.singleton none⟩,
      fun p ↦ DigraphPath.ext (huniq_p p).symm, fun H ↦ LabeledHistory.ext (huniq_h H).symm⟩
  | branch l r =>
    have hB : IsBranch (.branch l r) := isBranch_branch l r
    rw [DigraphWithMax.hat_digraph, treeDigraphWithMax_digraph,
      treeDigraphWithMax_max?_of_branch hS hB, hatBottom_of_branch hS hB]
    exact (digraphPath_hat_equiv (treeDigraph (.branch l r))
        (topRootConfig hS hB) (botRootConfig hS hB)).trans
      ((maximalDigraphPathEquivDigraphPath hS hB).symm.trans
        (digraphPathEquivLabeledHistory hS hB))

theorem length_digraphPath_treeDigraphWithMax_hat {α : Type*} [DecidableEq α]
    {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S)
    (p : DigraphPath (treeDigraphWithMax S).hat.digraph (hatBottom S hS) none) :
    p.vertices.length = S.numBranches + 1 := by
  classical cases S with
  | leaf a =>
    rcases p with ⟨vs, hhd, _, hc⟩
    rw [hatBottom_leaf] at hhd
    rcases vs with _ | ⟨x, xs⟩
    · cases hhd
    · rcases xs with _ | ⟨y, _⟩
      · simp
      · rcases List.isChain_cons_cons.mp hc with ⟨hadj, _⟩; rcases x with _ | u
        · exact (digraphHat_adj_none _ _ y hadj).elim
        · exact ((isEmpty_rootConfig_leaf a).false u).elim
  | branch l r =>
    have hB : IsBranch (.branch l r) := isBranch_branch l r
    rcases p with ⟨vs, hhd, hlt, hc⟩
    rw [DigraphWithMax.hat_digraph, treeDigraphWithMax_digraph,
      treeDigraphWithMax_max?_of_branch hS hB] at hc
    rw [hatBottom_of_branch hS hB] at hhd
    rcases digraphHat_chain_split (treeDigraph (.branch l r)) (topRootConfig hS hB)
        hc hhd hlt with ⟨ys, hys, hy_hd, hy_lt, hy_ch⟩
    let q : MaximalDigraphPath (.branch l r) :=
      ⟨ys, by rw [hy_hd]; rfl, by rw [hy_lt]; rfl, hy_ch⟩
    have hlen := MaximalChain.length_configs hS hB ((maximalChainEquivDigraphPath _).symm q)
    rw [card_nonRootInternalSubtrees hS] at hlen
    have hys_len : ys.length = (.branch l r : BinaryTreeShape α).numBranches := by
      have : ((maximalChainEquivDigraphPath (.branch l r)).symm q).configs = ys := rfl
      rw [this] at hlen; have : 1 ≤ (.branch l r : BinaryTreeShape α).numBranches := hB; omega
    simp [hys, hys_len]

/-! ### 3. Cartesian-Product Path Interleaving and Bitstring Counting -/

/-- Extract the projected path in `U` from a path in `U × Fin m`. -/
@[expose] def boxExtractVerts {U : Type*} {m : ℕ} : List (U × Fin m) → List U
  | [] => []
  | [(u, _)] => [u]
  | (u₁, i₁) :: (u₂, i₂) :: rest =>
    if i₁ = i₂ then u₁ :: boxExtractVerts ((u₂, i₂) :: rest)
    else boxExtractVerts ((u₂, i₂) :: rest)

/-- Extract step flags (`false` = `D`-step, `true` = `P_m`-step) from a path in `U × Fin m`. -/
@[expose] def boxExtractFlags {U : Type*} {m : ℕ} : List (U × Fin m) → List Bool
  | [] => []
  | [_] => []
  | (_, i₁) :: (u₂, i₂) :: rest => decide (i₁ ≠ i₂) :: boxExtractFlags ((u₂, i₂) :: rest)

/-- Wrap `i : ℕ` into `Fin (k + 1)`. -/
@[expose] def finMod (k i : ℕ) : Fin (k + 1) := ⟨i % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩

theorem finMod_eq_mk {k i : ℕ} (hi : i < k + 1) : finMod k i = ⟨i, hi⟩ :=
  Fin.ext (Nat.mod_eq_of_lt hi)

/-- Interleave a path in `U` with `P_{k+1}`-steps guided by Boolean flags. -/
@[expose] def boxInterleave {U : Type*} (k : ℕ) : List U → ℕ → List Bool → List (U × Fin (k + 1))
  | [], _, _ => []
  | u :: _, i, [] => [(u, finMod k i)]
  | u :: us, i, false :: bs => (u, finMod k i) :: boxInterleave k us i bs
  | u :: us, i, true :: bs => (u, finMod k i) :: boxInterleave k (u :: us) (i + 1) bs

private theorem boxExtract_props {U : Type*} (D : Digraph U) (k : ℕ) :
    ∀ {xs : List (U × Fin (k + 1))} {u₀ u₁ : U} {i₀ i₁ : Fin (k + 1)},
      xs.IsChain (digraphBoxProd D (pathDigraph (k + 1))).Adj →
      xs.head? = some (u₀, i₀) → xs.getLast? = some (u₁, i₁) →
      (boxExtractVerts xs).head? = some u₀ ∧ (boxExtractVerts xs).getLast? = some u₁ ∧
        (boxExtractVerts xs).IsChain D.Adj ∧
        (boxExtractFlags xs).count false + 1 = (boxExtractVerts xs).length ∧
        i₀.val + (boxExtractFlags xs).count true = i₁.val ∧
        boxInterleave k (boxExtractVerts xs) i₀.val (boxExtractFlags xs) = xs
  | [], _, _, _, _, _, hhd, _ => by cases hhd
  | [(u, i)], _, _, _, _, _, hhd, hlt => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq,
      Prod.mk.injEq] at hhd hlt
    rcases hhd with ⟨rfl, rfl⟩; rcases hlt with ⟨rfl, rfl⟩
    refine ⟨rfl, rfl, List.IsChain.singleton _, rfl, rfl, ?_⟩
    dsimp only [boxExtractVerts, boxExtractFlags, boxInterleave]; rw [finMod_eq_mk i.isLt]
  | (u, i) :: (v, j) :: rest, _, _, _, _, hc, hhd, hlt => by
    simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hhd
    rcases hhd with ⟨rfl, rfl⟩; rw [List.getLast?_cons_of_ne_nil (by simp)] at hlt
    rcases List.isChain_cons_cons.mp hc with ⟨hadj, hrest⟩
    rcases boxExtract_props D k hrest rfl hlt with ⟨ih_hd, ih_lt, ih_ch, ih_f, ih_t, ih_int⟩
    simp only [digraphBoxProd_adj, pathDigraph_adj] at hadj
    rcases hadj with ⟨rfl, hij⟩ | ⟨rfl, huv⟩
    · have hne : i ≠ j := fun h ↦ by subst h; omega
      simp only [boxExtractVerts, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, boxExtractFlags,
        decide_eq_true hne, List.count_cons_self]
      refine ⟨ih_hd, ih_lt, ih_ch, ih_f, by omega, ?_⟩
      obtain ⟨w, ws, hxs⟩ : ∃ w ws, boxExtractVerts ((u, j) :: rest) = w :: ws :=
        match h : boxExtractVerts ((u, j) :: rest) with
        | [] => by rw [h] at ih_hd; cases ih_hd
        | w :: ws => ⟨w, ws, rfl⟩
      rw [hxs] at ih_hd; have hw : w = u := Option.some.inj ih_hd; subst hw
      rw [hxs]; dsimp only [boxInterleave]; rw [← hxs, hij, ih_int, finMod_eq_mk i.isLt]
    · simp only [boxExtractVerts, ↓reduceIte, boxExtractFlags,
        decide_eq_false (not_not.mpr rfl), List.count_cons_self]
      obtain ⟨w, ws, hxs⟩ : ∃ w ws, boxExtractVerts ((v, i) :: rest) = w :: ws :=
        match h : boxExtractVerts ((v, i) :: rest) with
        | [] => by rw [h] at ih_hd; cases ih_hd
        | w :: ws => ⟨w, ws, rfl⟩
      rw [hxs] at ih_hd ih_lt ih_ch; have hw : w = v := Option.some.inj ih_hd; subst hw
      refine ⟨rfl, by rw [hxs, List.getLast?_cons_of_ne_nil (by simp)]; exact ih_lt,
        by rw [hxs]; exact List.isChain_cons_cons.mpr ⟨huv, ih_ch⟩,
        by simp [ih_f], by simpa using ih_t, ?_⟩
      rw [hxs]; dsimp only [boxInterleave]; rw [← hxs, ih_int, finMod_eq_mk i.isLt]

private theorem boxInterleave_props {U : Type*} (D : Digraph U) (k : ℕ) :
    ∀ {bs : List Bool} {us : List U} {u₀ u₁ : U} {i : ℕ},
      bs.count false + 1 = us.length → i + bs.count true = k →
      us.head? = some u₀ → us.getLast? = some u₁ → us.IsChain D.Adj →
      (boxInterleave k us i bs).head? = some (u₀, finMod k i) ∧
        (boxInterleave k us i bs).getLast? = some (u₁, Fin.last k) ∧
        (boxInterleave k us i bs).IsChain (digraphBoxProd D (pathDigraph (k + 1))).Adj ∧
        boxExtractVerts (boxInterleave k us i bs) = us ∧
        boxExtractFlags (boxInterleave k us i bs) = bs
  | [], us, _, _, i, hf, ht, hhd, hlt, _ => by
    rcases us with _ | ⟨u, rest⟩
    · simp at hf
    · rcases rest with _ | ⟨_, _⟩
      · simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhd hlt
        subst hhd hlt; simp only [List.count_nil, add_zero] at ht
        simp only [boxInterleave, List.head?_cons, List.getLast?_singleton, Option.some.injEq,
          Prod.mk.injEq, true_and, List.isChain_singleton, boxExtractVerts, boxExtractFlags,
          and_true]
        exact Fin.ext (by simp [finMod, ht])
      · simp at hf
  | false :: bs, us, _, u₁, i, hf, ht, hhd, hlt, hc => by
    rcases us with _ | ⟨u, rest⟩
    · simp at hf
    · rcases rest with _ | ⟨v, vs⟩
      · simp at hf
      · simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
        rw [List.getLast?_cons_of_ne_nil (by simp)] at hlt
        rcases List.isChain_cons_cons.mp hc with ⟨huv, hrest⟩
        simp only [List.count_cons_self] at hf ht
        rcases boxInterleave_props D k (bs := bs) (us := v :: vs) (u₀ := v) (u₁ := u₁) (i := i)
          (by simp at hf ⊢; omega) (by simpa using ht) rfl hlt hrest with
            ⟨ih_hd, ih_lt, ih_ch, ih_v, ih_fl⟩
        simp only [boxInterleave]
        cases hbs : boxInterleave k (v :: vs) i bs with
        | nil => rw [hbs] at ih_hd; cases ih_hd
        | cons p ps =>
          rw [hbs] at ih_hd ih_lt ih_ch ih_v ih_fl
          have hp : p = (v, finMod k i) := Option.some.inj ih_hd; subst hp
          refine ⟨rfl, by rw [List.getLast?_cons_of_ne_nil (by simp)]; exact ih_lt,
            List.isChain_cons_cons.mpr ⟨.inr ⟨rfl, huv⟩, ih_ch⟩, ?_, ?_⟩
          · simp only [boxExtractVerts, ↓reduceIte]; exact congrArg (u :: ·) ih_v
          · simp only [boxExtractFlags, decide_eq_false (not_not.mpr rfl)]
            exact congrArg (false :: ·) ih_fl
  | true :: bs, us, u₀, u₁, i, hf, ht, hhd, hlt, hc => by
    rcases us with _ | ⟨u, rest⟩
    · simp at hf
    · simp only [List.count_cons_self] at hf ht
      rcases boxInterleave_props D k (bs := bs) (us := u :: rest) (u₀ := u₀) (u₁ := u₁)
        (i := i + 1) (by simpa using hf) (by omega) hhd hlt hc with
          ⟨ih_hd, ih_lt, ih_ch, ih_v, ih_fl⟩
      simp only [boxInterleave]
      cases hbs : boxInterleave k (u :: rest) (i + 1) bs with
      | nil => rw [hbs] at ih_hd; cases ih_hd
      | cons p ps =>
        rw [hbs] at ih_hd ih_lt ih_ch ih_v ih_fl
        have hu : u = u₀ := by cases rest <;> simp_all
        subst hu; have hp : p = (u, finMod k (i + 1)) := Option.some.inj ih_hd; subst hp
        have hi : i + 1 < k + 1 := by omega
        have hne : finMod k i ≠ finMod k (i + 1) := by
          rw [finMod_eq_mk (by omega), finMod_eq_mk hi]; intro h; simp [Fin.ext_iff] at h
        have hadj : (pathDigraph (k + 1)).Adj (finMod k i) (finMod k (i + 1)) := by
          rw [pathDigraph_adj, finMod_eq_mk (by omega), finMod_eq_mk hi]
        refine ⟨rfl, by rw [List.getLast?_cons_of_ne_nil (by simp)]; exact ih_lt,
          List.isChain_cons_cons.mpr ⟨.inl ⟨rfl, hadj⟩, ih_ch⟩, ?_, ?_⟩
        · simp only [boxExtractVerts, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]; exact ih_v
        · simp only [boxExtractFlags, decide_eq_true hne]; exact congrArg (true :: ·) ih_fl

/-- Decompose paths in $D \square P_{k+1}$ into paths in $D$ and interleaving bitstrings. -/
def digraphPath_boxProd_pathDigraph_equiv {U : Type*} (D : Digraph U) (s t : U) (k : ℕ) :
    DigraphPath (digraphBoxProd D (pathDigraph (k + 1))) (s, 0) (t, Fin.last k) ≃
      Σ q : DigraphPath D s t,
        {bs : List Bool // bs.count false + 1 = q.vertices.length ∧ bs.count true = k} where
  toFun p :=
    have h := boxExtract_props D k p.isChain p.head_eq p.getLast_eq
    ⟨⟨boxExtractVerts p.vertices, h.1, h.2.1, h.2.2.1⟩,
      ⟨boxExtractFlags p.vertices, h.2.2.2.1, by simpa using h.2.2.2.2.1⟩⟩
  invFun x :=
    have h := boxInterleave_props D k (bs := x.2.1) (us := x.1.vertices)
      x.2.2.1 ((Nat.zero_add _).trans x.2.2.2) x.1.head_eq x.1.getLast_eq x.1.isChain
    ⟨boxInterleave k x.1.vertices 0 x.2.1,
      by simpa [finMod, Fin.ext_iff] using h.1, h.2.1, h.2.2.1⟩
  left_inv p := DigraphPath.ext (by
    simpa using (boxExtract_props D k p.isChain p.head_eq p.getLast_eq).2.2.2.2.2)
  right_inv x := by
    rcases x with ⟨q, ⟨bs, h1, h2⟩⟩
    have h := boxInterleave_props D k (bs := bs) (us := q.vertices)
      h1 ((Nat.zero_add _).trans h2) q.head_eq q.getLast_eq q.isChain
    refine Sigma.ext (DigraphPath.ext h.2.2.2.1) ?_
    dsimp only; exact (Subtype.heq_iff_coe_eq (fun _ ↦ by rw [h.2.2.2.1])).mpr h.2.2.2.2

private lemma list_count_false_add_true (bs : List Bool) :
    bs.count false + bs.count true = bs.length := by
  induction bs with
  | nil => rfl
  | cons b _ ih => cases b <;> simp <;> omega

private theorem finite_boolList_count (n k : ℕ) :
    Finite {bs : List Bool // bs.count false = n ∧ bs.count true = k} :=
  Finite.of_injective
    (f := fun x (i : Fin (n + k)) ↦ x.1[i.val]'(by have := list_count_false_add_true x.1; omega))
    fun ⟨a, ha1, ha2⟩ ⟨b, hb1, hb2⟩ heq ↦ by
      dsimp only at heq
      have ha : a.length = n + k := by have := list_count_false_add_true a; omega
      have hb : b.length = n + k := by have := list_count_false_add_true b; omega
      exact Subtype.ext
        (List.ext_getElem (ha.trans hb.symm) fun i hi _ ↦ congrFun heq ⟨i, ha ▸ hi⟩)

private theorem natCard_boolList_replicate (b : Bool) (m : ℕ) :
    Nat.card {bs : List Bool // bs.count (!b) = 0 ∧ bs.count b = m} = 1 := by
  have e : {bs : List Bool // bs.count (!b) = 0 ∧ bs.count b = m} ≃ Unit :=
    ⟨fun _ ↦ (), fun _ ↦ ⟨List.replicate m b,
      by rw [List.count_replicate]; simp, by rw [List.count_replicate]; simp⟩,
     fun ⟨bs, h1, h2⟩ ↦ by
       have hb := list_count_false_add_true bs; cases b
       · simp only [Bool.not_false] at h1
         exact Subtype.ext (List.eq_replicate_iff.mpr ⟨by dsimp only; omega, fun x hm ↦ by
           cases x with
           | false => rfl
           | true => exact ((List.count_eq_zero.mp h1) hm).elim⟩).symm
       · simp only [Bool.not_true] at h1
         exact Subtype.ext (List.eq_replicate_iff.mpr ⟨by dsimp only; omega, fun x hm ↦ by
           cases x with
           | true => rfl
           | false => exact ((List.count_eq_zero.mp h1) hm).elim⟩).symm,
     fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_unique]

theorem natCard_boolList_count (n k : ℕ) :
    Nat.card {bs : List Bool // bs.count false = n ∧ bs.count true = k} = (n + k).choose k := by
  induction n generalizing k with
  | zero => simpa using natCard_boolList_replicate true k
  | succ n ihn => induction k with
    | zero => simpa [and_comm] using natCard_boolList_replicate false (n + 1)
    | succ k ihk =>
      have := finite_boolList_count n (k + 1); have := finite_boolList_count (n + 1) k
      let e : {bs : List Bool // bs.count false = n + 1 ∧ bs.count true = k + 1} ≃
          {bs : List Bool // bs.count false = n ∧ bs.count true = k + 1} ⊕
          {bs : List Bool // bs.count false = n + 1 ∧ bs.count true = k} :=
        ⟨fun | ⟨[], h1, _⟩ => by simp at h1
             | ⟨false :: rest, h1, h2⟩ => .inl ⟨rest, by simpa using h1, by simpa using h2⟩
             | ⟨true :: rest, h1, h2⟩ => .inr ⟨rest, by simpa using h1, by simpa using h2⟩,
         fun | .inl ⟨rest, h1, h2⟩ => ⟨false :: rest, by simpa using h1, by simpa using h2⟩
             | .inr ⟨rest, h1, h2⟩ => ⟨true :: rest, by simpa using h1, by simpa using h2⟩,
         fun ⟨bs, h1, _⟩ ↦ by cases bs with | nil => simp at h1 | cons b _ => cases b <;> rfl,
         fun y ↦ by rcases y with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl⟩
      rw [Nat.card_congr e, Nat.card_sum, ihn (k + 1), ihk,
        show n + 1 + (k + 1) = (n + k + 1) + 1 by omega, Nat.choose_succ_succ,
        show n + (k + 1) = n + k + 1 by omega, show n + 1 + k = n + k + 1 by omega, Nat.add_comm]

end LabelMapAndPaths

end Papers.arxiv_2111_10456
