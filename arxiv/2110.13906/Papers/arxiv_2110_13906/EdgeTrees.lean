module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Irving, Amarpreet Rattan,
   "$k$-Factorizations of the full cycle and generalized Mahonian statistics on $k$-forests",
   arXiv:2110.13906 (v2), https://arxiv.org/abs/2110.13906, DOI:
   https://doi.org/10.1016/j.aam.2023.102566. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13906.Defs

import Mathlib.Data.Fintype.Card

/-!
# Vertex-Rooted Edge-Labelled Trees and the Cayley Bijection

Formalizes `EdgeLabelledTree n`, the Cayley bijection `cayleyEquiv n : EdgeLabelledTree n ≃
RootedForestN n`, edge-tree hook and Mahonian statistics (`edgeTreeHookLength`,
`edgeTreeLeftHookLength`, `edgeTreeRightHookLength`, `edgeTreeMaj`, `edgeTreeComaj`), the
Cayley identities, and embedding concrete rooted edge-labelled trees via `cayleyPush` and
`ofConcreteRootedEdgeTree`.

All results are proved under standard Lean axioms.

## Main declarations

* `EdgeLabelledTree`, `cayleyEquiv`, `card_edgeLabelledTree`: vertex-rooted edge-labelled trees
  and the Cayley bijection `𝓔_n ≃ 𝓡_n`.
* `edgeTreeHookLength`, `edgeTreeLeftHookLength`, `edgeTreeRightHookLength`, `edgeTreeMaj`,
  `edgeTreeComaj`, `edgeTreeMaj_eq_cayley`, `edgeTreeComaj_eq_cayley`: hook and Mahonian
  statistics on `EdgeLabelledTree n` and compatibility with `cayleyEquiv`.
* `cayleyPush`, `cayleyVertexEquiv`, `ofConcreteRootedEdgeTree`: embedding concrete rooted
  edge-labelled trees into `EdgeLabelledTree n`.

## Source correspondence

* `kparking.tex` (`arXiv:2110.13906v2`), Section 2.1: vertex-rooted edge-labelled trees
  `\mathcal{E}_n` and `\mathsc{cay}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_13906

/-! ### 1. Vertex-Rooted Edge-Labelled Trees and the Cayley Bijection -/

/-- Vertex-rooted edge-labelled tree `T ∈ 𝓔_n` on `Option (Fin n)` with root `none` and child
`some i` for edge `i : Fin n`. -/
@[ext] structure EdgeLabelledTree (n : ℕ) where
  /-- Underlying tree graph on `Option (Fin n)` rooted at `none`. -/
  graph : SimpleGraph (Option (Fin n))
  /-- Proof that `graph` is a tree. -/
  isTree : graph.IsTree

/-- Cayley bijection `𝓔_n ≃ 𝓡_n` pushing edge label `i` onto `some i` and deleting `none`. -/
noncomputable def cayleyEquiv (n : ℕ) : EdgeLabelledTree n ≃ RootedForestN n where
  toFun T := SimpleGraph.rootedForestEquivTreeOption.symm ⟨T.graph, T.isTree⟩
  invFun F := let T := SimpleGraph.rootedForestEquivTreeOption F; ⟨T.1, T.2⟩
  left_inv T := EdgeLabelledTree.ext <| congrArg Subtype.val
    (SimpleGraph.rootedForestEquivTreeOption.apply_symm_apply ⟨T.graph, T.isTree⟩)
  right_inv F := Subtype.ext <| congrArg Subtype.val
    (SimpleGraph.rootedForestEquivTreeOption.symm_apply_apply F)

/-- Adjacency in `cayleyEquiv n T` agrees with adjacency on `some`-vertices of `T`. -/
@[simp, grind =] theorem cayleyEquiv_apply_adj {n : ℕ} (T : EdgeLabelledTree n) (u v : Fin n) :
    (cayleyEquiv n T).1.1.Adj u v ↔ T.graph.Adj (some u) (some v) := by rfl

/-- Roots of `cayleyEquiv n T` are the `some`-neighbors of `none` in `T`. -/
@[simp, grind =] theorem cayleyEquiv_apply_mem_roots {n : ℕ} (T : EdgeLabelledTree n)
    (r : Fin n) : r ∈ (cayleyEquiv n T).1.2 ↔ T.graph.Adj none (some r) := by rfl

/-- Adjacency between `some`-vertices in `(cayleyEquiv n).symm F`. -/
@[simp, grind =] theorem cayleyEquiv_symm_apply_adj_some {n : ℕ} (F : RootedForestN n)
    (u v : Fin n) :
    ((cayleyEquiv n).symm F).graph.Adj (some u) (some v) ↔ F.1.1.Adj u v := by rfl

/-- Adjacency from `none` to `some r` in `(cayleyEquiv n).symm F`. -/
@[simp, grind =] theorem cayleyEquiv_symm_apply_adj_none_some {n : ℕ} (F : RootedForestN n)
    (r : Fin n) : ((cayleyEquiv n).symm F).graph.Adj none (some r) ↔ r ∈ F.1.2 := by rfl

/-- Adjacency from `some r` to `none` in `(cayleyEquiv n).symm F`. -/
@[simp, grind =] theorem cayleyEquiv_symm_apply_adj_some_none {n : ℕ} (F : RootedForestN n)
    (r : Fin n) : ((cayleyEquiv n).symm F).graph.Adj (some r) none ↔ r ∈ F.1.2 := by rfl

/-- Finite type instance on `EdgeLabelledTree n` inherited from `RootedForestN n`. -/
noncomputable instance instFintypeEdgeLabelledTree (n : ℕ) : Fintype (EdgeLabelledTree n) :=
  Fintype.ofEquiv (RootedForestN n) (cayleyEquiv n).symm

/-- Enumeration `|𝓔_n| = (n + 1) ^ (n - 1)` for `1 ≤ n`. -/
theorem card_edgeLabelledTree (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (EdgeLabelledTree n) = (n + 1) ^ (n - 1) := by
  rw [Fintype.card_congr (cayleyEquiv n), card_rootedForestN n hn]

/-- At `n = 0`, `EdgeLabelledTree 0` has cardinality `1`. -/
theorem card_edgeLabelledTree_zero : Fintype.card (EdgeLabelledTree 0) = 1 := by
  have hsub : Subsingleton (Option (Fin 0)) := Fintype.card_le_one_iff_subsingleton.mp (by simp)
  refine Fintype.card_eq_one_iff.mpr
    ⟨⟨⊥, ⟨⟨fun x y ↦ by rw [hsub.elim x y]⟩, SimpleGraph.isAcyclic_bot⟩⟩, fun T ↦ ?_⟩
  ext x y; exact iff_of_false (fun h ↦ h.ne (hsub.elim x y)) (fun h ↦ h.ne (hsub.elim x y))

/-- Canonical bijection `Fin n ≃ T.graph.edgeSet` sending `i` to the parent edge of `some i`. -/
noncomputable def EdgeLabelledTree.edgeEquiv {n : ℕ} (T : EdgeLabelledTree n) :
    Fin n ≃ T.graph.edgeSet :=
  let optEquiv : Fin n ≃ {x : Option (Fin n) // x ∉ ({none} : Set (Option (Fin n)))} :=
    ⟨fun i ↦ ⟨some i, by simp⟩, fun | ⟨none, h⟩ => absurd rfl h | ⟨some i, _⟩ => i,
      fun _ ↦ rfl, fun | ⟨none, h⟩ => absurd rfl h | ⟨some _, _⟩ => rfl⟩
  optEquiv.trans (T.isTree.isRootedForest_singleton none).edgeEquivNonRoot.symm

/-- Edge `T.edgeEquiv i` has endpoints `some i` and its forest parent in `T`. -/
theorem EdgeLabelledTree.edgeEquiv_apply_coe {n : ℕ} (T : EdgeLabelledTree n) (i : Fin n) :
    (T.edgeEquiv i : Sym2 (Option (Fin n))) =
      s(some i, (T.isTree.isRootedForest_singleton none).forestParent (some i)) :=
  (T.isTree.isRootedForest_singleton none).edgeEquivNonRoot_symm_apply ⟨some i, by simp⟩

/-- Child edges of `some i` in `T : EdgeLabelledTree n`. -/
noncomputable def EdgeLabelledTree.children {n : ℕ} (T : EdgeLabelledTree n) (i : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦
    (T.isTree.isRootedForest_singleton none).IsChild (some i) (some j)

/-- Membership in `T.children i`. -/
@[simp, grind =] theorem EdgeLabelledTree.mem_children {n : ℕ} (T : EdgeLabelledTree n)
    (i j : Fin n) :
    j ∈ T.children i ↔ (T.isTree.isRootedForest_singleton none).IsChild (some i) (some j) := by
  classical
  simp [EdgeLabelledTree.children]

/-- An edge `j ≠ i` lies in `T.children i` iff edge `j` is incident to `some i`. -/
theorem EdgeLabelledTree.mem_children_iff_edge {n : ℕ} (T : EdgeLabelledTree n) (i j : Fin n) :
    j ∈ T.children i ↔ j ≠ i ∧ some i ∈ (T.edgeEquiv j : Sym2 (Option (Fin n))) := by
  rw [T.mem_children, T.edgeEquiv_apply_coe, Sym2.mem_iff, SimpleGraph.IsRootedForest.isChild_iff]
  refine ⟨fun ⟨_, hpar⟩ ↦ ⟨fun heq ↦ ?_, Or.inr hpar.symm⟩,
    fun ⟨hne, h⟩ ↦ ⟨by simp, (h.resolve_left (fun heq ↦ hne (Option.some.inj heq.symm))).symm⟩⟩
  subst heq
  have hadj := (T.isTree.isRootedForest_singleton none).adj_forestParent_of_notMem_roots
    (v := some j) (by simp)
  rw [hpar] at hadj; exact hadj.ne rfl

/-- Hook length `h(i) = |H(d(i))|` of edge `i` in `T : EdgeLabelledTree n`. -/
noncomputable def edgeTreeHookLength {n : ℕ} (T : EdgeLabelledTree n) (i : Fin n) : ℕ :=
  (T.isTree.isRootedForest_singleton none).hookLength (some i)

/-- Definitional unfolding of `edgeTreeHookLength`. -/
theorem edgeTreeHookLength_def {n : ℕ} (T : EdgeLabelledTree n) (i : Fin n) :
    edgeTreeHookLength T i = (T.isTree.isRootedForest_singleton none).hookLength (some i) := by
  rfl

/-- Left hook length `h_L(i) = ∑_{j ∈ C_L(i)} h(j)` of edge `i` in `T : EdgeLabelledTree n`. -/
noncomputable def edgeTreeLeftHookLength {n : ℕ} (T : EdgeLabelledTree n) (i : Fin n) : ℕ :=
  ∑ j ∈ (T.children i).filter (· < i), edgeTreeHookLength T j

/-- Definitional unfolding of `edgeTreeLeftHookLength`. -/
theorem edgeTreeLeftHookLength_def {n : ℕ} (T : EdgeLabelledTree n) (i : Fin n) :
    edgeTreeLeftHookLength T i =
      ∑ j ∈ (T.children i).filter (· < i), edgeTreeHookLength T j := by rfl

/-- Right hook length `h_R(i) = ∑_{j ∈ C_R(i)} h(j)` of edge `i` in `T : EdgeLabelledTree n`. -/
noncomputable def edgeTreeRightHookLength {n : ℕ} (T : EdgeLabelledTree n) (i : Fin n) : ℕ :=
  ∑ j ∈ (T.children i).filter (i < ·), edgeTreeHookLength T j

/-- Definitional unfolding of `edgeTreeRightHookLength`. -/
theorem edgeTreeRightHookLength_def {n : ℕ} (T : EdgeLabelledTree n) (i : Fin n) :
    edgeTreeRightHookLength T i =
      ∑ j ∈ (T.children i).filter (i < ·), edgeTreeHookLength T j := by rfl

/-- Major index `maj(T) = ∑ i, h_L(i)` of `T : EdgeLabelledTree n`. -/
noncomputable def edgeTreeMaj {n : ℕ} (T : EdgeLabelledTree n) : ℕ :=
  ∑ i : Fin n, edgeTreeLeftHookLength T i

/-- Definitional unfolding of `edgeTreeMaj`. -/
theorem edgeTreeMaj_def {n : ℕ} (T : EdgeLabelledTree n) :
    edgeTreeMaj T = ∑ i : Fin n, edgeTreeLeftHookLength T i := by rfl

/-- Comajor index `comaj(T) = ∑ i, h_R(i)` of `T : EdgeLabelledTree n`. -/
noncomputable def edgeTreeComaj {n : ℕ} (T : EdgeLabelledTree n) : ℕ :=
  ∑ i : Fin n, edgeTreeRightHookLength T i

/-- Definitional unfolding of `edgeTreeComaj`. -/
theorem edgeTreeComaj_def {n : ℕ} (T : EdgeLabelledTree n) :
    edgeTreeComaj T = ∑ i : Fin n, edgeTreeRightHookLength T i := by rfl

/-- Adjacency in a rooted forest is equivalent to a directed parent-child relation. -/
theorem isRootedForest_adj_iff_isChild {V : Type*} {F : SimpleGraph V} {roots : Set V}
    (hF : F.IsRootedForest roots) {u v : V} : F.Adj u v ↔ hF.IsChild u v ∨ hF.IsChild v u := by
  refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim (fun hc ↦ hc.adj) (fun hc ↦ hc.adj.symm)⟩
  have hroot := hF.rootOf_eq_of_adj hadj
  have hstep : F.dist u (hF.rootOf u) = F.dist v (hF.rootOf u) + 1 ∨
      F.dist v (hF.rootOf u) = F.dist u (hF.rootOf u) + 1 := by
    simpa only [SimpleGraph.dist_comm] using hF.isAcyclic.dist_eq_dist_add_one_of_adj_of_reachable
      (hF.rootOf u) hadj (hF.reachable_rootOf u).symm
  rcases hstep with hu | hv
  · exact Or.inr ((hF.isChild_iff_adj_and_dist_lt v u).mpr ⟨hadj.symm, by rw [← hroot]; omega⟩)
  · exact Or.inl ((hF.isChild_iff_adj_and_dist_lt u v).mpr ⟨hadj, by omega⟩)

/-- Every child in a finite rooted forest has strictly smaller hook length than its parent. -/
theorem hookLength_lt_of_isChild {V : Type*} [Fintype V] {T : SimpleGraph V}
    {roots : Set V} (hF : T.IsRootedForest roots) {u v : V} (h : hF.IsChild u v) :
    hF.hookLength v < hF.hookLength u := by
  classical
  rw [hF.hookLength_eq_one_add_sum_children u]
  have hle : hF.hookLength v ≤ ∑ w ∈ hF.children u, hF.hookLength w :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ((hF.mem_children u v).mpr h)
  omega

/-- Child relation characterized via adjacency and strictly decreasing hook length. -/
theorem isChild_iff_adj_and_hookLength_lt {V : Type*} [Fintype V] {F : SimpleGraph V}
    {roots : Set V} (hF : F.IsRootedForest roots) {u v : V} :
    hF.IsChild u v ↔ F.Adj u v ∧ hF.hookLength v < hF.hookLength u := by
  refine ⟨fun h ↦ ⟨h.adj, hookLength_lt_of_isChild hF h⟩, fun ⟨hadj, hlt⟩ ↦ ?_⟩
  rcases (isRootedForest_adj_iff_isChild hF).mp hadj with h | h
  exacts [h, absurd (lt_trans hlt (hookLength_lt_of_isChild hF h)) (lt_irrefl _)]

/-- Hook length in `T : EdgeLabelledTree n` equals hook length in `cayleyEquiv n T`. -/
theorem edgeTreeHookLength_eq_cayley {n : ℕ} (T : EdgeLabelledTree n) (i : Fin n) :
    edgeTreeHookLength T i = (cayleyEquiv n T).2.hookLength i := by
  let F := cayleyEquiv n T
  have hT_eq : T.graph = SimpleGraph.optionTreeOfForest F.1.1 F.1.2 :=
    (congrArg EdgeLabelledTree.graph ((cayleyEquiv n).left_inv T)).symm
  let φ : T.graph ≃g SimpleGraph.optionTreeOfForest F.1.1 F.1.2 := ⟨Equiv.refl _, hT_eq ▸ Iff.rfl⟩
  rw [edgeTreeHookLength_def, ← F.2.hookLength_optionTree_some i]
  exact ((T.isTree.isRootedForest_singleton none).hookLength_iso
    ((SimpleGraph.isTree_optionTreeOfForest F.2).isRootedForest_singleton none)
    φ (by simp [φ]) (some i)).symm

/-- Child relation on `some`-vertices in `T : EdgeLabelledTree n` matches `cayleyEquiv n T`. -/
theorem edgeTree_isChild_some_iff {n : ℕ} (T : EdgeLabelledTree n) (i j : Fin n) :
    (T.isTree.isRootedForest_singleton none).IsChild (some i) (some j) ↔
      (cayleyEquiv n T).2.IsChild i j := by
  rw [isChild_iff_adj_and_hookLength_lt, isChild_iff_adj_and_hookLength_lt,
    ← cayleyEquiv_apply_adj, ← edgeTreeHookLength_def, ← edgeTreeHookLength_def,
    edgeTreeHookLength_eq_cayley, edgeTreeHookLength_eq_cayley]

/-- Left hook length in `T : EdgeLabelledTree n` equals `leftHookLength` in `cayleyEquiv n T`. -/
theorem edgeTreeLeftHookLength_eq_cayley {n : ℕ} (T : EdgeLabelledTree n) (i : Fin n) :
    edgeTreeLeftHookLength T i = (cayleyEquiv n T).2.leftHookLength i := by
  classical
  rw [edgeTreeLeftHookLength_def, SimpleGraph.IsRootedForest.leftHookLength_def]
  refine Finset.sum_congr ?_ fun j _ ↦ edgeTreeHookLength_eq_cayley T j
  ext j
  simp only [Finset.mem_filter, EdgeLabelledTree.mem_children, edgeTree_isChild_some_iff,
    SimpleGraph.IsRootedForest.mem_children]

/-- Right hook length in `T : EdgeLabelledTree n` equals `rightHookLength` in `cayleyEquiv n T`. -/
theorem edgeTreeRightHookLength_eq_cayley {n : ℕ} (T : EdgeLabelledTree n) (i : Fin n) :
    edgeTreeRightHookLength T i = (cayleyEquiv n T).2.rightHookLength i := by
  classical
  rw [edgeTreeRightHookLength_def, SimpleGraph.IsRootedForest.rightHookLength_def]
  refine Finset.sum_congr ?_ fun j _ ↦ edgeTreeHookLength_eq_cayley T j
  ext j
  simp only [Finset.mem_filter, EdgeLabelledTree.mem_children, edgeTree_isChild_some_iff,
    SimpleGraph.IsRootedForest.mem_children]

/-- Edge-tree major index identity (`eq:edgerooted`): `maj(T) = maj(cay(T))`. -/
theorem edgeTreeMaj_eq_cayley {n : ℕ} (T : EdgeLabelledTree n) :
    edgeTreeMaj T = (cayleyEquiv n T).2.maj := by
  rw [edgeTreeMaj_def, SimpleGraph.IsRootedForest.maj_def]
  exact Finset.sum_congr rfl fun i _ ↦ edgeTreeLeftHookLength_eq_cayley T i

/-- Edge-tree comajor index identity (`eq:edgerooted`): `comaj(T) = comaj(cay(T))`. -/
theorem edgeTreeComaj_eq_cayley {n : ℕ} (T : EdgeLabelledTree n) :
    edgeTreeComaj T = (cayleyEquiv n T).2.comaj := by
  rw [edgeTreeComaj_def, SimpleGraph.IsRootedForest.comaj_def]
  exact Finset.sum_congr rfl fun i _ ↦ edgeTreeRightHookLength_eq_cayley T i

/-- Decomposition `edgeTreeHookLength T i = 1 + ∑ j ∈ T.children i, edgeTreeHookLength T j`. -/
theorem edgeTreeHookLength_eq_one_add_sum_children {n : ℕ} (T : EdgeLabelledTree n) (i : Fin n) :
    edgeTreeHookLength T i = 1 + ∑ j ∈ T.children i, edgeTreeHookLength T j := by
  classical
  rw [edgeTreeHookLength_eq_cayley, (cayleyEquiv n T).2.hookLength_eq_one_add_sum_children]
  congr 1
  refine Finset.sum_congr ?_ fun j _ ↦ (edgeTreeHookLength_eq_cayley T j).symm
  ext j
  simp only [EdgeLabelledTree.mem_children, edgeTree_isChild_some_iff,
    SimpleGraph.IsRootedForest.mem_children]

/-- Decomposition `h(i) = h_L(i) + h_R(i) + 1` on `EdgeLabelledTree n`. -/
theorem edgeTreeHookLength_eq_left_add_right_add_one {n : ℕ} (T : EdgeLabelledTree n)
    (i : Fin n) :
    edgeTreeHookLength T i = edgeTreeLeftHookLength T i + edgeTreeRightHookLength T i + 1 := by
  rw [edgeTreeHookLength_eq_cayley, edgeTreeLeftHookLength_eq_cayley,
    edgeTreeRightHookLength_eq_cayley]
  exact (cayleyEquiv n T).2.hookLength_eq_leftHookLength_add_rightHookLength_add_one i

/-- Sum identity `maj(T) + comaj(T) = depth(cay(T))`. -/
theorem edgeTreeMaj_add_comaj_eq_depth {n : ℕ} (T : EdgeLabelledTree n) :
    edgeTreeMaj T + edgeTreeComaj T = (cayleyEquiv n T).2.depth := by
  rw [edgeTreeMaj_eq_cayley, edgeTreeComaj_eq_cayley]
  exact (cayleyEquiv n T).2.maj_add_comaj_eq_depth

/-! ### 2. Concrete Rooted Edge-Labelled Trees (`cayleyPush`, `ofConcreteRootedEdgeTree`) -/

/-- Rooted-tree isomorphism transports `forestParent` equivariantly. -/
theorem isTree_forestParent_iso {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    {r₁ : V₁} {r₂ : V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (φ : T₁ ≃g T₂) (hr : φ r₁ = r₂) (x : V₁) :
    (hT₂.isRootedForest_singleton r₂).forestParent (φ x) =
      φ ((hT₁.isRootedForest_singleton r₁).forestParent x) := by
  let hF₁ := hT₁.isRootedForest_singleton r₁
  let hF₂ := hT₂.isRootedForest_singleton r₂
  by_cases hx : x = r₁
  · subst hx
    rw [hr, hF₁.forestParent_of_mem_roots (Set.mem_singleton _),
      hF₂.forestParent_of_mem_roots (Set.mem_singleton _), hr]
  have hr₁ : hF₁.rootOf x = r₁ := Set.mem_singleton_iff.mp (hF₁.rootOf_mem_roots x)
  have hr₂ : hF₂.rootOf (φ x) = r₂ := Set.mem_singleton_iff.mp (hF₂.rootOf_mem_roots (φ x))
  refine (hF₂.forestParent_eq_iff (φ x) (φ (hF₁.forestParent x))).mpr (Or.inr
    ⟨fun h ↦ hx (φ.injective (h.trans (hr₂.trans hr.symm))),
      φ.map_rel_iff.mpr (hF₁.adj_forestParent_of_notMem_roots hx), ?_⟩)
  rw [hr₂, ← hr, φ.dist_eq, φ.dist_eq]
  have hd := hF₁.dist_forestParent_add_one (v := x) hx; rw [hr₁] at hd; omega

/-- Rooted-tree isomorphism preserves the directed child relation. -/
theorem isTree_isChild_iso {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    {r₁ : V₁} {r₂ : V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (φ : T₁ ≃g T₂) (hr : φ r₁ = r₂) (u v : V₁) :
    (hT₂.isRootedForest_singleton r₂).IsChild (φ u) (φ v) ↔
      (hT₁.isRootedForest_singleton r₁).IsChild u v := by
  rw [SimpleGraph.IsRootedForest.isChild_iff, SimpleGraph.IsRootedForest.isChild_iff,
    isTree_forestParent_iso hT₁ hT₂ φ hr v]
  simp only [Set.mem_singleton_iff, ← hr, φ.injective.eq_iff]

/-- Rooted-tree isomorphism preserves the ancestor relation. -/
theorem isTree_isAncestor_iso {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    {r₁ : V₁} {r₂ : V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (φ : T₁ ≃g T₂) (hr : φ r₁ = r₂) (u v : V₁) :
    (hT₂.isRootedForest_singleton r₂).IsAncestor (φ u) (φ v) ↔
      (hT₁.isRootedForest_singleton r₁).IsAncestor u v := by
  have hiter : ∀ k z, ((hT₂.isRootedForest_singleton r₂).forestParent)^[k] (φ z) =
      φ (((hT₁.isRootedForest_singleton r₁).forestParent)^[k] z) := fun k z ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply', ih, isTree_forestParent_iso hT₁ hT₂ φ hr]
  simp only [SimpleGraph.IsRootedForest.isAncestor_iff, hiter, φ.injective.eq_iff]

/-- Child endpoint `d(i)` of edge `i : Fin n` in tree `T` rooted at `r`. -/
noncomputable def cayleyPush {V : Type*} {n : ℕ} (T : SimpleGraph V) (hT : T.IsTree) (r : V)
    (edgeBij : Fin n ≃ T.edgeSet) (i : Fin n) : V :=
  ((hT.isRootedForest_singleton r).edgeEquivNonRoot (edgeBij i)).1

/-- Definitional unfolding of `cayleyPush`. -/
theorem cayleyPush_def {V : Type*} {n : ℕ} (T : SimpleGraph V) (hT : T.IsTree) (r : V)
    (edgeBij : Fin n ≃ T.edgeSet) (i : Fin n) :
    cayleyPush T hT r edgeBij i =
      ((hT.isRootedForest_singleton r).edgeEquivNonRoot (edgeBij i)).1 := by rfl

/-- Every pushed endpoint `cayleyPush T hT r edgeBij i` is distinct from the root `r`. -/
theorem cayleyPush_ne_root {V : Type*} {n : ℕ} (T : SimpleGraph V) (hT : T.IsTree) (r : V)
    (edgeBij : Fin n ≃ T.edgeSet) (i : Fin n) : cayleyPush T hT r edgeBij i ≠ r :=
  ((hT.isRootedForest_singleton r).edgeEquivNonRoot (edgeBij i)).2

/-- `cayleyPush` is injective on `Fin n`. -/
theorem cayleyPush_injective {V : Type*} {n : ℕ} (T : SimpleGraph V) (hT : T.IsTree) (r : V)
    (edgeBij : Fin n ≃ T.edgeSet) : Function.Injective (cayleyPush T hT r edgeBij) :=
  fun _ _ hij ↦ edgeBij.injective ((hT.isRootedForest_singleton r).edgeEquivNonRoot.injective
    (Subtype.ext hij))

/-- Bijection `Fin n ≃ {v : V // v ≠ r}` induced by `cayleyPush`. -/
noncomputable def cayleyPushEquiv {V : Type*} {n : ℕ} (T : SimpleGraph V) (hT : T.IsTree) (r : V)
    (edgeBij : Fin n ≃ T.edgeSet) : Fin n ≃ {v : V // v ≠ r} :=
  edgeBij.trans ((hT.isRootedForest_singleton r).edgeEquivNonRoot.trans
    (Equiv.subtypeEquivRight (by simp)))

/-- Vertex bijection `Option (Fin n) ≃ V` sending `none ↦ r`, `some i ↦ cayleyPush ... i`. -/
noncomputable def cayleyVertexEquiv {V : Type*} {n : ℕ} (T : SimpleGraph V) (hT : T.IsTree)
    (r : V) (edgeBij : Fin n ≃ T.edgeSet) : Option (Fin n) ≃ V where
  toFun | none => r | some i => cayleyPush T hT r edgeBij i
  invFun v := by
    classical
    exact if hv : v = r then none else some ((cayleyPushEquiv T hT r edgeBij).symm ⟨v, hv⟩)
  left_inv
    | none => by
      classical
      simp
    | some i => by
      classical
      dsimp only
      split_ifs with h
      exacts [absurd h (cayleyPush_ne_root T hT r edgeBij i),
        congrArg some ((cayleyPushEquiv T hT r edgeBij).left_inv i)]
  right_inv v := by
    classical
    dsimp only
    split_ifs with hv
    exacts [hv.symm, congrArg Subtype.val ((cayleyPushEquiv T hT r edgeBij).right_inv ⟨v, hv⟩)]

/-- `cayleyVertexEquiv` maps `none` to `r`. -/
@[simp, grind =] theorem cayleyVertexEquiv_none {V : Type*} {n : ℕ} (T : SimpleGraph V)
    (hT : T.IsTree) (r : V) (edgeBij : Fin n ≃ T.edgeSet) :
    cayleyVertexEquiv T hT r edgeBij none = r := by rfl

/-- `cayleyVertexEquiv` maps `some i` to `cayleyPush T hT r edgeBij i`. -/
@[simp, grind =] theorem cayleyVertexEquiv_some {V : Type*} {n : ℕ} (T : SimpleGraph V)
    (hT : T.IsTree) (r : V) (edgeBij : Fin n ≃ T.edgeSet) (i : Fin n) :
    cayleyVertexEquiv T hT r edgeBij (some i) = cayleyPush T hT r edgeBij i := by rfl

/-- Embed any concrete rooted edge-labelled tree `(T, r, edgeBij)` into `EdgeLabelledTree n`. -/
noncomputable def ofConcreteRootedEdgeTree {V : Type*} {n : ℕ} (T : SimpleGraph V)
    (hT : T.IsTree) (r : V) (edgeBij : Fin n ≃ T.edgeSet) : EdgeLabelledTree n where
  graph := T.comap (cayleyVertexEquiv T hT r edgeBij)
  isTree := (SimpleGraph.Iso.isTree_iff
    ({ toEquiv := cayleyVertexEquiv T hT r edgeBij, map_rel_iff' := Iff.rfl } :
      T.comap (cayleyVertexEquiv T hT r edgeBij) ≃g T)).mpr hT

/-- Graph isomorphism `(ofConcreteRootedEdgeTree T hT r edgeBij).graph ≃g T`. -/
noncomputable def ofConcreteRootedEdgeTreeIso {V : Type*} {n : ℕ} (T : SimpleGraph V)
    (hT : T.IsTree) (r : V) (edgeBij : Fin n ≃ T.edgeSet) :
    (ofConcreteRootedEdgeTree T hT r edgeBij).graph ≃g T where
  toEquiv := cayleyVertexEquiv T hT r edgeBij
  map_rel_iff' := Iff.rfl

/-- Pointwise evaluation of `ofConcreteRootedEdgeTreeIso`. -/
@[simp, grind =] theorem ofConcreteRootedEdgeTreeIso_apply {V : Type*} {n : ℕ}
    (T : SimpleGraph V) (hT : T.IsTree) (r : V) (edgeBij : Fin n ≃ T.edgeSet)
    (x : Option (Fin n)) :
    ofConcreteRootedEdgeTreeIso T hT r edgeBij x = cayleyVertexEquiv T hT r edgeBij x := by rfl

/-- Adjacency in `ofConcreteRootedEdgeTree T hT r edgeBij`. -/
@[simp, grind =] theorem ofConcreteRootedEdgeTree_adj {V : Type*} {n : ℕ} (T : SimpleGraph V)
    (hT : T.IsTree) (r : V) (edgeBij : Fin n ≃ T.edgeSet) (x y : Option (Fin n)) :
    (ofConcreteRootedEdgeTree T hT r edgeBij).graph.Adj x y ↔
      T.Adj (cayleyVertexEquiv T hT r edgeBij x) (cayleyVertexEquiv T hT r edgeBij y) := by rfl

/-- Edge `edgeBij i` connects `cayleyPush ... i` to its parent in `(T, r)`. -/
theorem cayleyPush_forestParent_mem_edge {V : Type*} {n : ℕ} (T : SimpleGraph V) (hT : T.IsTree)
    (r : V) (edgeBij : Fin n ≃ T.edgeSet) (i : Fin n) :
    (edgeBij i : Sym2 V) =
      s(cayleyPush T hT r edgeBij i,
        (hT.isRootedForest_singleton r).forestParent (cayleyPush T hT r edgeBij i)) := by
  let hF := hT.isRootedForest_singleton r
  have h1 := hF.edgeEquivNonRoot_symm_apply (hF.edgeEquivNonRoot (edgeBij i))
  rwa [Equiv.symm_apply_apply] at h1

/-- Adjacency in `cayleyEquiv n (ofConcreteRootedEdgeTree T hT r edgeBij)`. -/
theorem cayleyEquiv_ofConcreteRootedEdgeTree_adj {V : Type*} {n : ℕ} (T : SimpleGraph V)
    (hT : T.IsTree) (r : V) (edgeBij : Fin n ≃ T.edgeSet) (i j : Fin n) :
    (cayleyEquiv n (ofConcreteRootedEdgeTree T hT r edgeBij)).1.1.Adj i j ↔
      T.Adj (cayleyPush T hT r edgeBij i) (cayleyPush T hT r edgeBij j) := by rfl

/-- Root membership in `cayleyEquiv n (ofConcreteRootedEdgeTree T hT r edgeBij)`. -/
theorem cayleyEquiv_ofConcreteRootedEdgeTree_mem_roots {V : Type*} {n : ℕ} (T : SimpleGraph V)
    (hT : T.IsTree) (r : V) (edgeBij : Fin n ≃ T.edgeSet) (i : Fin n) :
    i ∈ (cayleyEquiv n (ofConcreteRootedEdgeTree T hT r edgeBij)).1.2 ↔
      T.Adj r (cayleyPush T hT r edgeBij i) := by rfl

/-- Hook length in `ofConcreteRootedEdgeTree T hT r edgeBij` matches `(T, r)`. -/
theorem edgeTreeHookLength_ofConcreteRootedEdgeTree {V : Type*} [Fintype V] {n : ℕ}
    (T : SimpleGraph V) (hT : T.IsTree) (r : V) (edgeBij : Fin n ≃ T.edgeSet) (i : Fin n) :
    edgeTreeHookLength (ofConcreteRootedEdgeTree T hT r edgeBij) i =
      (hT.isRootedForest_singleton r).hookLength (cayleyPush T hT r edgeBij i) := by
  let T₀ := ofConcreteRootedEdgeTree T hT r edgeBij
  let iso := ofConcreteRootedEdgeTreeIso T hT r edgeBij
  have hroots : ∀ x : Option (Fin n), iso x ∈ ({r} : Set V) ↔
      x ∈ ({none} : Set (Option (Fin n))) := fun x ↦ by
    cases x with
    | none => simp [iso]
    | some j => simp [iso, cayleyPush_ne_root]
  exact ((T₀.isTree.isRootedForest_singleton none).hookLength_iso
    (hT.isRootedForest_singleton r) iso hroots (some i)).symm

/-- Hook length in `cayleyEquiv n (ofConcreteRootedEdgeTree T hT r edgeBij)` matches `(T, r)`. -/
theorem cayley_hookLength_ofConcreteRootedEdgeTree {V : Type*} [Fintype V] {n : ℕ}
    (T : SimpleGraph V) (hT : T.IsTree) (r : V) (edgeBij : Fin n ≃ T.edgeSet) (i : Fin n) :
    (cayleyEquiv n (ofConcreteRootedEdgeTree T hT r edgeBij)).2.hookLength i =
      (hT.isRootedForest_singleton r).hookLength (cayleyPush T hT r edgeBij i) := by
  rw [← edgeTreeHookLength_eq_cayley, edgeTreeHookLength_ofConcreteRootedEdgeTree]

/-- Child relation in `cayleyEquiv n (ofConcreteRootedEdgeTree T hT r edgeBij)` matches `(T, r)`. -/
theorem cayley_isChild_ofConcreteRootedEdgeTree {V : Type*} {n : ℕ}
    (T : SimpleGraph V) (hT : T.IsTree) (r : V) (edgeBij : Fin n ≃ T.edgeSet) (i j : Fin n) :
    (cayleyEquiv n (ofConcreteRootedEdgeTree T hT r edgeBij)).2.IsChild i j ↔
      (hT.isRootedForest_singleton r).IsChild
        (cayleyPush T hT r edgeBij i) (cayleyPush T hT r edgeBij j) := by
  rw [← edgeTree_isChild_some_iff]
  exact (isTree_isChild_iso (ofConcreteRootedEdgeTree T hT r edgeBij).isTree hT
    (ofConcreteRootedEdgeTreeIso T hT r edgeBij) rfl (some i) (some j)).symm

/-- Embedding `T : EdgeLabelledTree n` via `none` and `T.edgeEquiv` recovers `T`. -/
theorem ofConcreteRootedEdgeTree_self {n : ℕ} (T : EdgeLabelledTree n) :
    ofConcreteRootedEdgeTree T.graph T.isTree none T.edgeEquiv = T := by
  ext x y
  have heq : ∀ z : Option (Fin n),
      cayleyVertexEquiv T.graph T.isTree none T.edgeEquiv z = z := fun z ↦ by
    cases z with
    | none => rfl
    | some i =>
      exact congrArg Subtype.val
        ((T.isTree.isRootedForest_singleton none).edgeEquivNonRoot.apply_symm_apply
          ⟨some i, by simp⟩)
  simp [ofConcreteRootedEdgeTree_adj, heq]

/-- Characterization of `ofConcreteRootedEdgeTree` via any root-preserving graph isomorphism. -/
theorem eq_ofConcreteRootedEdgeTree_of_iso {V : Type*} {n : ℕ} {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (edgeBij : Fin n ≃ T.edgeSet) {T₁ : EdgeLabelledTree n}
    (φ : T₁.graph ≃g T) (hnone : φ none = r)
    (hsome : ∀ i : Fin n, φ (some i) = cayleyPush T hT r edgeBij i) :
    T₁ = ofConcreteRootedEdgeTree T hT r edgeBij := by
  ext x y
  have heq : ∀ z : Option (Fin n), φ z = cayleyVertexEquiv T hT r edgeBij z :=
    fun | none => hnone | some i => hsome i
  rw [ofConcreteRootedEdgeTree_adj, ← heq x, ← heq y]; exact φ.map_rel_iff.symm

end Papers.arxiv_2110_13906
