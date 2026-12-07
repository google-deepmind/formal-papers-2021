module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui-Ray Zhang, "When Janson meets
   McDiarmid: Bounded difference inequalities under graph-dependence", arXiv:2110.05374,
   https://arxiv.org/abs/2110.05374, DOI: https://doi.org/10.1016/j.spl.2021.109272. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic

/-!
# Rooted Topological Orderings and Parent Maps on Finite Forests

Constructs canonical minimum-weight component roots (`forestCompRoot`), contiguous component
topological vertex orderings (`forestOrder`), root predicates (`forestIsRoot`), and tree-parent
indices (`forestParentIdx`) on finite acyclic graphs (`SimpleGraph.IsAcyclic`) and trees
(`SimpleGraph.IsTree`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_05374.forestCompRoot`, `forestCompRoot_mem_supp`,
  `connectedComponentMk_forestCompRoot`, `forestCompRoot_le`, `c_forestCompRoot_eq_sInf`.
- `Papers.arxiv_2110_05374.forestOrder`, `connectedComponentMk_forestOrder_eq_of_le`,
  `dist_forestCompRoot_anti_of_same_comp`, `lt_of_same_comp_of_dist_lt`,
  `lt_symm_forestCompRoot_of_ne`.
- `Papers.arxiv_2110_05374.forestIsRoot`, `forestRootFinset`, `forestLast_isRoot`,
  `forestIsRoot_iff_of_isTree`, `forestParentIdx`, `forestParentIdx_eq_none_iff`,
  `forestParentIdx_eq_some_iff`, `lt_of_forestParentIdx_eq_some`,
  `adj_of_forestParentIdx_eq_some`, `forestParentIdx_of_adj_dist`.

## Source correspondence

Corresponds to `main1.tex` (`arXiv:2110.05374v2`):
- Section 3 (`\textsf{Rooted}` and `\textsf{Ordered}`, lines 861--874 and 925):
  `forestCompRoot`, `forestOrder`, `forestIsRoot`, `forestLast_isRoot`,
  `forestIsRoot_iff_of_isTree`, `forestParentIdx`, `lt_of_forestParentIdx_eq_some`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_05374

open SimpleGraph

/-! ### 1. Component Roots and Topological Ordering -/

section ForestOrdering

variable {V : Type*} [Fintype V]

private noncomputable def compSuppFinset (G : SimpleGraph V) (C : G.ConnectedComponent) :
    Finset V := by
  classical
  exact Finset.univ.filter fun v : V ↦ v ∈ C.supp

private lemma mem_compSuppFinset {G : SimpleGraph V} {C : G.ConnectedComponent} {v : V} :
    v ∈ compSuppFinset G C ↔ v ∈ C.supp := by
  classical simp [compSuppFinset]

private lemma compSuppFinset_nonempty (G : SimpleGraph V) (C : G.ConnectedComponent) :
    (compSuppFinset G C).Nonempty := by
  obtain ⟨v, hv⟩ := C.nonempty_supp
  exact ⟨v, mem_compSuppFinset.mpr hv⟩

/-- A vertex in connected component `C` of `G` minimizing the Lipschitz weight function `c`. -/
noncomputable def forestCompRoot (G : SimpleGraph V) (c : V → ℝ) (C : G.ConnectedComponent) : V :=
  (Finset.exists_min_image (compSuppFinset G C) c (compSuppFinset_nonempty G C)).choose

/-- The chosen component root `forestCompRoot G c C` lies in `C.supp`. -/
theorem forestCompRoot_mem_supp (G : SimpleGraph V) (c : V → ℝ) (C : G.ConnectedComponent) :
    forestCompRoot G c C ∈ C.supp :=
  mem_compSuppFinset.mp
    (Finset.exists_min_image (compSuppFinset G C) c (compSuppFinset_nonempty G C)).choose_spec.1

@[simp]
theorem connectedComponentMk_forestCompRoot (G : SimpleGraph V) (c : V → ℝ)
    (C : G.ConnectedComponent) : G.connectedComponentMk (forestCompRoot G c C) = C :=
  (C.mem_supp_iff (forestCompRoot G c C)).mp (forestCompRoot_mem_supp G c C)

/-- The chosen component root `forestCompRoot G c C` minimizes `c` over all vertices in `C.supp`. -/
theorem forestCompRoot_le (G : SimpleGraph V) (c : V → ℝ) (C : G.ConnectedComponent)
    {v : V} (hv : v ∈ C.supp) : c (forestCompRoot G c C) ≤ c v :=
  (Finset.exists_min_image (compSuppFinset G C) c (compSuppFinset_nonempty G C)).choose_spec.2
    v (mem_compSuppFinset.mpr hv)

/-- The weight `c (forestCompRoot G c C)` equals `sInf (c '' C.supp)`. -/
theorem c_forestCompRoot_eq_sInf (G : SimpleGraph V) (c : V → ℝ) (C : G.ConnectedComponent) :
    c (forestCompRoot G c C) = sInf (c '' C.supp) := by
  refine Eq.symm (IsLeast.csInf_eq ⟨⟨forestCompRoot G c C, forestCompRoot_mem_supp G c C, rfl⟩, ?_⟩)
  rintro _ ⟨v, hv, rfl⟩
  exact forestCompRoot_le G c C hv

private noncomputable def forestBaseEquiv : V ≃ Fin (Fintype.card V) := Fintype.equivFin V

private noncomputable def forestCompKey (G : SimpleGraph V) (C : G.ConnectedComponent) :
    Fin (Fintype.card V) :=
  ((compSuppFinset G C).image (forestBaseEquiv (V := V))).min'
    ((compSuppFinset_nonempty G C).image _)

private lemma forestCompKey_injective (G : SimpleGraph V) :
    Function.Injective (forestCompKey G) := by
  intro C₁ C₂ hEq
  have hm₁ := Finset.min'_mem ((compSuppFinset G C₁).image (forestBaseEquiv (V := V)))
    ((compSuppFinset_nonempty G C₁).image _)
  have hm₂ := Finset.min'_mem ((compSuppFinset G C₂).image (forestBaseEquiv (V := V)))
    ((compSuppFinset_nonempty G C₂).image _)
  obtain ⟨v₁, hv₁, hfv₁⟩ := Finset.mem_image.mp hm₁
  obtain ⟨v₂, hv₂, hfv₂⟩ := Finset.mem_image.mp hm₂
  have hv : v₁ = v₂ := (forestBaseEquiv (V := V)).injective
    (hfv₁.trans ((hEq : forestCompKey G C₁ = forestCompKey G C₂).trans hfv₂.symm))
  exact ((C₁.mem_supp_iff v₁).mp (mem_compSuppFinset.mp hv₁)).symm.trans
    (hv ▸ (C₂.mem_supp_iff v₂).mp (mem_compSuppFinset.mp hv₂))

private noncomputable def forestVertexKey (G : SimpleGraph V) (c : V → ℝ) (v : V) :
    Fin (Fintype.card V) ×ₗ (ℕᵒᵈ ×ₗ Fin (Fintype.card V)) :=
  toLex (forestCompKey G (G.connectedComponentMk v),
    toLex (OrderDual.toDual (G.dist (forestCompRoot G c (G.connectedComponentMk v)) v),
      forestBaseEquiv (V := V) v))

private lemma forestVertexKey_injective (G : SimpleGraph V) (c : V → ℝ) :
    Function.Injective (forestVertexKey G c) := fun _ _ hEq ↦
  (forestBaseEquiv (V := V)).injective (congrArg (fun x ↦ (ofLex (ofLex x).2).2) hEq)

private noncomputable def forestKeyFinset (G : SimpleGraph V) (c : V → ℝ) :
    Finset (Fin (Fintype.card V) ×ₗ (ℕᵒᵈ ×ₗ Fin (Fintype.card V))) := by
  classical exact Finset.univ.image (forestVertexKey G c)

private lemma card_forestKeyFinset (G : SimpleGraph V) (c : V → ℝ) :
    (forestKeyFinset G c).card = Fintype.card V := by
  classical
  rw [forestKeyFinset, Finset.card_image_of_injective _ (forestVertexKey_injective G c),
    Finset.card_univ]

private noncomputable def forestKeyEquiv (G : SimpleGraph V) (c : V → ℝ) :
    V ≃ forestKeyFinset G c :=
  Equiv.ofBijective
    (fun v ↦ ⟨forestVertexKey G c v, by
      classical exact Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩)
    ⟨fun _ _ h ↦ forestVertexKey_injective G c (congrArg Subtype.val h),
     fun ⟨_, hy⟩ ↦ by classical obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨v, rfl⟩⟩

/-- Canonical vertex ordering of a finite graph `G` grouping vertices into contiguous blocks by
connected component, and within each component ordering vertices in nonincreasing distance from
`forestCompRoot G c C` so that `forestCompRoot G c C` appears last in its component block. -/
noncomputable def forestOrder (G : SimpleGraph V) (c : V → ℝ) : Fin (Fintype.card V) ≃ V :=
  ((forestKeyFinset G c).orderIsoOfFin (card_forestKeyFinset G c)).toEquiv.trans
    (forestKeyEquiv G c).symm

private lemma forestVertexKey_forestOrder (G : SimpleGraph V) (c : V → ℝ)
    (i : Fin (Fintype.card V)) :
    forestVertexKey G c (forestOrder G c i) =
      ((forestKeyFinset G c).orderIsoOfFin (card_forestKeyFinset G c) i).1 :=
  congrArg Subtype.val ((forestKeyEquiv G c).apply_symm_apply
    ((forestKeyFinset G c).orderIsoOfFin (card_forestKeyFinset G c) i))

private lemma forestOrder_lt_iff (G : SimpleGraph V) (c : V → ℝ) {i j : Fin (Fintype.card V)} :
    i < j ↔ forestVertexKey G c (forestOrder G c i) < forestVertexKey G c (forestOrder G c j) := by
  rw [forestVertexKey_forestOrder, forestVertexKey_forestOrder, Subtype.coe_lt_coe]
  exact ((forestKeyFinset G c).orderIsoOfFin (card_forestKeyFinset G c)).lt_iff_lt.symm

private lemma forestOrder_le_iff (G : SimpleGraph V) (c : V → ℝ) {i j : Fin (Fintype.card V)} :
    i ≤ j ↔ forestVertexKey G c (forestOrder G c i) ≤ forestVertexKey G c (forestOrder G c j) := by
  rw [forestVertexKey_forestOrder, forestVertexKey_forestOrder, Subtype.coe_le_coe]
  exact ((forestKeyFinset G c).orderIsoOfFin (card_forestKeyFinset G c)).le_iff_le.symm

/-- Connected components form contiguous intervals under `forestOrder G c`. -/
theorem connectedComponentMk_forestOrder_eq_of_le (G : SimpleGraph V) (c : V → ℝ)
    {i k j : Fin (Fintype.card V)} (hik : i ≤ k) (hkj : k ≤ j)
    (hij : G.connectedComponentMk (forestOrder G c i) =
      G.connectedComponentMk (forestOrder G c j)) :
    G.connectedComponentMk (forestOrder G c k) = G.connectedComponentMk (forestOrder G c i) := by
  have h1 := Prod.Lex.monotone_fst _ _ ((forestOrder_le_iff G c).mp hik)
  have h2 := Prod.Lex.monotone_fst _ _ ((forestOrder_le_iff G c).mp hkj)
  change forestCompKey G _ ≤ forestCompKey G _ at h1 h2
  rw [← hij] at h2
  exact forestCompKey_injective G (le_antisymm h2 h1)

/-- Within a connected component, graph distance to `forestCompRoot` is nonincreasing along
`forestOrder G c`. -/
theorem dist_forestCompRoot_anti_of_same_comp (G : SimpleGraph V) (c : V → ℝ)
    {i j : Fin (Fintype.card V)} (hij : i ≤ j)
    (hcomp : G.connectedComponentMk (forestOrder G c i) =
      G.connectedComponentMk (forestOrder G c j)) :
    G.dist (forestCompRoot G c (G.connectedComponentMk (forestOrder G c i))) (forestOrder G c j) ≤
      G.dist (forestCompRoot G c (G.connectedComponentMk (forestOrder G c i)))
        (forestOrder G c i) := by
  have hle := (forestOrder_le_iff G c).mp hij
  rw [forestVertexKey, forestVertexKey, Prod.Lex.toLex_le_toLex] at hle
  rcases hle with hlt | ⟨_, h2⟩
  · exfalso; rw [hcomp] at hlt; exact lt_irrefl _ hlt
  · rw [← hcomp] at h2; exact OrderDual.ofDual_le_ofDual.mp (Prod.Lex.monotone_fst _ _ h2)

/-- For two vertices in the same connected component, strictly smaller distance to the component
root yields a strictly larger index under `(forestOrder G c).symm`. -/
theorem lt_of_same_comp_of_dist_lt (G : SimpleGraph V) (c : V → ℝ)
    {C : G.ConnectedComponent} {u v : V} (hu : u ∈ C.supp) (hv : v ∈ C.supp)
    (hdist : G.dist (forestCompRoot G c C) v < G.dist (forestCompRoot G c C) u) :
    (forestOrder G c).symm u < (forestOrder G c).symm v := by
  rw [forestOrder_lt_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hcu : G.connectedComponentMk u = C := (C.mem_supp_iff u).mp hu
  have hcv : G.connectedComponentMk v = C := (C.mem_supp_iff v).mp hv
  rw [forestVertexKey, forestVertexKey, hcu, hcv, Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.mpr (Or.inl (OrderDual.toDual_lt_toDual.mpr hdist))⟩

/-- Every non-root vertex in a connected component precedes `forestCompRoot G c C` under
`forestOrder G c`. -/
theorem lt_symm_forestCompRoot_of_ne (G : SimpleGraph V) (c : V → ℝ)
    {C : G.ConnectedComponent} {v : V} (hv : v ∈ C.supp) (hne : v ≠ forestCompRoot G c C) :
    (forestOrder G c).symm v < (forestOrder G c).symm (forestCompRoot G c C) := by
  apply lt_of_same_comp_of_dist_lt G c hv (forestCompRoot_mem_supp G c C)
  rw [dist_self]
  exact (C.reachable_of_mem_supp (forestCompRoot_mem_supp G c C) hv).pos_dist_of_ne hne.symm

end ForestOrdering

/-! ### 2. Component Distance Preservation, Roots, and Parent Indices -/

section RootAndParent

private def walkToComponent {V : Type*} {G : SimpleGraph V} (C : G.ConnectedComponent) :
    ∀ {u v : V}, G.Walk u v → ∀ (hu : u ∈ C.supp) (hv : v ∈ C.supp),
      C.toSimpleGraph.Walk ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, .nil, _, _ => .nil
  | _, _, .cons hadj tail, hu, hv =>
      let hw := C.mem_supp_of_adj_mem_supp hu hadj
      .cons ((C.toSimpleGraph_adj hu hw).mpr hadj) (walkToComponent C tail hw hv)

private lemma length_walkToComponent {V : Type*} {G : SimpleGraph V} (C : G.ConnectedComponent)
    {u v : V} (p : G.Walk u v) (hu : u ∈ C.supp) (hv : v ∈ C.supp) :
    (walkToComponent C p hu hv).length = p.length := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => simp [walkToComponent, ih (C.mem_supp_of_adj_mem_supp hu hadj) hv]

/-- Graph distance inside `C.toSimpleGraph` agrees with ambient graph distance in `G`. -/
theorem dist_connectedComponent_toSimpleGraph {V : Type*} {G : SimpleGraph V}
    (C : G.ConnectedComponent) {u v : V} (hu : u ∈ C.supp) (hv : v ∈ C.supp) :
    C.toSimpleGraph.dist ⟨u, hu⟩ ⟨v, hv⟩ = G.dist u v := by
  apply le_antisymm
  · obtain ⟨q, hq⟩ := (C.reachable_of_mem_supp hu hv).exists_walk_length_eq_dist
    rw [← hq, ← length_walkToComponent C q hu hv]
    exact dist_le _
  · obtain ⟨p, hp⟩ := C.connected_toSimpleGraph.exists_walk_length_eq_dist ⟨u, hu⟩ ⟨v, hv⟩
    rw [← hp, ← Walk.length_map C.toSimpleGraph_hom]
    exact dist_le (p.map C.toSimpleGraph_hom)

variable {V : Type*} [Fintype V]

/-- Index `i` is a component root under `forestOrder G c` if `forestOrder G c i` is the chosen
minimum-weight root of its connected component. -/
def forestIsRoot (G : SimpleGraph V) (c : V → ℝ) (i : Fin (Fintype.card V)) : Prop :=
  forestOrder G c i = forestCompRoot G c (G.connectedComponentMk (forestOrder G c i))

theorem forestIsRoot_def (G : SimpleGraph V) (c : V → ℝ) (i : Fin (Fintype.card V)) :
    forestIsRoot G c i ↔
      forestOrder G c i = forestCompRoot G c (G.connectedComponentMk (forestOrder G c i)) :=
  Iff.rfl

@[simp]
theorem forestIsRoot_symm_forestCompRoot (G : SimpleGraph V) (c : V → ℝ)
    (C : G.ConnectedComponent) :
    forestIsRoot G c ((forestOrder G c).symm (forestCompRoot G c C)) := by
  simp [forestIsRoot_def]

/-- The finset of component-root indices under `forestOrder G c`. -/
noncomputable def forestRootFinset (G : SimpleGraph V) (c : V → ℝ) :
    Finset (Fin (Fintype.card V)) := by
  classical exact Finset.univ.filter (forestIsRoot G c)

@[simp, grind =]
theorem mem_forestRootFinset_iff (G : SimpleGraph V) (c : V → ℝ) {i : Fin (Fintype.card V)} :
    i ∈ forestRootFinset G c ↔ forestIsRoot G c i := by
  classical simp [forestRootFinset]

/-- On any nonempty finite graph, the final index `Fintype.card V - 1` is a component root. -/
theorem forestLast_isRoot [Nonempty V] (G : SimpleGraph V) (c : V → ℝ) :
    forestIsRoot G c ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let lastIdx : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  by_contra hnot
  have hlt := lt_symm_forestCompRoot_of_ne G c
    ((G.connectedComponentMk (forestOrder G c lastIdx)).mem_supp_iff _ |>.mpr rfl) hnot
  rw [Equiv.symm_apply_apply] at hlt
  have hlt' : Fintype.card V - 1 < ((forestOrder G c).symm _).1 := hlt
  have hbound := ((forestOrder G c).symm
    (forestCompRoot G c (G.connectedComponentMk (forestOrder G c lastIdx)))).2
  omega

/-- On a finite tree, the unique component root is the last vertex index `Fintype.card V - 1`. -/
theorem forestIsRoot_iff_of_isTree {G : SimpleGraph V} (hG : G.IsTree) (c : V → ℝ)
    (i : Fin (Fintype.card V)) :
    forestIsRoot G c i ↔
      i = ⟨Fintype.card V - 1,
        Nat.sub_lt (@Fintype.card_pos V _ hG.connected.nonempty) Nat.one_pos⟩ := by
  have := hG.connected.nonempty
  refine ⟨fun hi ↦ ?_, fun h ↦ h ▸ forestLast_isRoot G c⟩
  let lastIdx : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have hlast := forestLast_isRoot G c
  have hcomp : G.connectedComponentMk (forestOrder G c i) =
      G.connectedComponentMk (forestOrder G c lastIdx) :=
    ConnectedComponent.eq.mpr (hG.connected _ _)
  rw [forestIsRoot_def] at hi hlast
  exact (forestOrder G c).injective (by rw [hi, hlast, hcomp])

/-- On a finite tree, `i` is a root iff `(i : ℕ) = Fintype.card V - 1`. -/
theorem forestIsRoot_iff_val_eq_of_isTree {G : SimpleGraph V} (hG : G.IsTree) (c : V → ℝ)
    (i : Fin (Fintype.card V)) : forestIsRoot G c i ↔ (i : ℕ) = Fintype.card V - 1 := by
  rw [forestIsRoot_iff_of_isTree hG c i, Fin.ext_iff]

/-- The parent index of `i` in a rooted acyclic graph `(G, forestOrder G c)`: `none` when `i` is
the root of its connected component, and `some p` where `forestOrder G c p` is the unique tree
parent of `forestOrder G c i` in `C.toSimpleGraph` rooted at `forestCompRoot G c C`. -/
noncomputable def forestParentIdx (G : SimpleGraph V) (hG : G.IsAcyclic) (c : V → ℝ)
    (i : Fin (Fintype.card V)) : Option (Fin (Fintype.card V)) := by
  classical
  let u := forestOrder G c i
  let C := G.connectedComponentMk u
  let r := forestCompRoot G c C
  exact if u = r then none else
    let pSub := (hG.isTree_connectedComponent C).treeParent
      ⟨r, forestCompRoot_mem_supp G c C⟩ ⟨u, rfl⟩
    some ((forestOrder G c).symm pSub.1)

theorem forestParentIdx_eq_none_iff {G : SimpleGraph V} (hG : G.IsAcyclic) (c : V → ℝ)
    (i : Fin (Fintype.card V)) : forestParentIdx G hG c i = none ↔ forestIsRoot G c i := by
  dsimp only [forestParentIdx, forestIsRoot]
  split_ifs with h <;> [exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩; exact ⟨False.elim, fun hc ↦ absurd hc h⟩]

theorem forestParentIdx_isSome_iff {G : SimpleGraph V} (hG : G.IsAcyclic) (c : V → ℝ)
    (i : Fin (Fintype.card V)) : (forestParentIdx G hG c i).isSome ↔ ¬ forestIsRoot G c i := by
  rw [Option.isSome_iff_ne_none, ne_eq, forestParentIdx_eq_none_iff]

/-- Exact characterization of `forestParentIdx G hG c i = some p` in terms of adjacency and
distance to the component root. -/
theorem forestParentIdx_eq_some_iff {G : SimpleGraph V} (hG : G.IsAcyclic) (c : V → ℝ)
    {i p : Fin (Fintype.card V)} :
    forestParentIdx G hG c i = some p ↔
      G.Adj (forestOrder G c i) (forestOrder G c p) ∧
        G.dist (forestCompRoot G c (G.connectedComponentMk (forestOrder G c i)))
            (forestOrder G c p) + 1 =
          G.dist (forestCompRoot G c (G.connectedComponentMk (forestOrder G c i)))
            (forestOrder G c i) := by
  let u := forestOrder G c i
  let C := G.connectedComponentMk u
  let r := forestCompRoot G c C
  let hr : r ∈ C.supp := forestCompRoot_mem_supp G c C
  let hC := hG.isTree_connectedComponent C
  constructor
  · intro hp
    dsimp only [forestParentIdx] at hp
    split_ifs at hp with hur
    have hp' : (forestOrder G c).symm (hC.treeParent ⟨r, hr⟩ ⟨u, rfl⟩).1 = p := Option.some.inj hp
    have hpv : (hC.treeParent ⟨r, hr⟩ ⟨u, rfl⟩).1 = forestOrder G c p := by
      rw [← hp', Equiv.apply_symm_apply]
    have hne : (⟨u, rfl⟩ : C) ≠ ⟨r, hr⟩ := fun h ↦ hur (congrArg Subtype.val h)
    have hlen := hC.vertexLength_treeParent_add_one hne
    rw [vertexLength_def, vertexLength_def,
      dist_connectedComponent_toSimpleGraph C hr (hC.treeParent ⟨r, hr⟩ ⟨u, rfl⟩).2,
      dist_connectedComponent_toSimpleGraph C hr rfl, hpv] at hlen
    have hp_supp : forestOrder G c p ∈ C.supp := hpv ▸ (hC.treeParent ⟨r, hr⟩ ⟨u, rfl⟩).2
    have hadj' : C.toSimpleGraph.Adj ⟨u, rfl⟩ ⟨forestOrder G c p, hp_supp⟩ := by
      have hsub : (⟨forestOrder G c p, hp_supp⟩ : C) = hC.treeParent ⟨r, hr⟩ ⟨u, rfl⟩ :=
        Subtype.ext hpv.symm
      rw [hsub]
      exact (hC.adj_treeParent hne).symm
    exact ⟨(C.toSimpleGraph_adj rfl hp_supp).mp hadj', hlen⟩
  · rintro ⟨hadj, hdist⟩
    have hur : u ≠ r := fun h ↦ by
      have hu0 : G.dist r u = 0 := by nth_rw 1 [← h]; exact dist_self
      change G.dist r (forestOrder G c p) + 1 = G.dist r u at hdist
      omega
    have hp_supp : forestOrder G c p ∈ C.supp := C.mem_supp_of_adj_mem_supp rfl hadj
    have hchild : hC.IsChild ⟨r, hr⟩ ⟨forestOrder G c p, hp_supp⟩ ⟨u, rfl⟩ := by
      rw [hC.isChild_iff_adj_and_dist_eq]
      refine ⟨(C.toSimpleGraph_adj hp_supp rfl).mpr hadj.symm, ?_⟩
      rw [dist_connectedComponent_toSimpleGraph C hr rfl,
        dist_connectedComponent_toSimpleGraph C hr hp_supp]
      exact hdist.symm
    have hne : (⟨u, rfl⟩ : C) ≠ ⟨r, hr⟩ := fun h ↦ hur (congrArg Subtype.val h)
    have hpar : hC.treeParent ⟨r, hr⟩ ⟨u, rfl⟩ = ⟨forestOrder G c p, hp_supp⟩ :=
      (hC.treeParent_eq_iff hne).mpr hchild
    dsimp only [forestParentIdx]
    split_ifs with h
    · exact False.elim (hur h)
    · congr 1
      rw [hpar]
      exact (forestOrder G c).symm_apply_apply p

/-- Every non-root vertex strictly precedes its parent in `forestOrder G c`. -/
theorem lt_of_forestParentIdx_eq_some {G : SimpleGraph V} (hG : G.IsAcyclic) (c : V → ℝ)
    {i p : Fin (Fintype.card V)} (hp : forestParentIdx G hG c i = some p) : i < p := by
  obtain ⟨hadj, hdist⟩ := (forestParentIdx_eq_some_iff hG c).mp hp
  let C := G.connectedComponentMk (forestOrder G c i)
  have hi : forestOrder G c i ∈ C.supp := rfl
  have hp_supp : forestOrder G c p ∈ C.supp := C.mem_supp_of_adj_mem_supp hi hadj
  change G.dist (forestCompRoot G c C) (forestOrder G c p) + 1 =
      G.dist (forestCompRoot G c C) (forestOrder G c i) at hdist
  simpa only [Equiv.symm_apply_apply] using lt_of_same_comp_of_dist_lt G c hi hp_supp (by omega)

/-- Every non-root vertex is adjacent in `G` to its parent under `forestOrder G c`. -/
theorem adj_of_forestParentIdx_eq_some {G : SimpleGraph V} (hG : G.IsAcyclic) (c : V → ℝ)
    {i p : Fin (Fintype.card V)} (hp : forestParentIdx G hG c i = some p) :
    G.Adj (forestOrder G c i) (forestOrder G c p) :=
  ((forestParentIdx_eq_some_iff hG c).mp hp).1

/-- If `u` and `v` are adjacent and `v` is one step farther from the component root than `u`,
then `(forestOrder G c).symm u` is the parent index of `(forestOrder G c).symm v`. -/
theorem forestParentIdx_of_adj_dist {G : SimpleGraph V} (hG : G.IsAcyclic) (c : V → ℝ)
    {u v : V} (hadj : G.Adj u v)
    (hdist : G.dist (forestCompRoot G c (G.connectedComponentMk v)) v =
      G.dist (forestCompRoot G c (G.connectedComponentMk v)) u + 1) :
    forestParentIdx G hG c ((forestOrder G c).symm v) = some ((forestOrder G c).symm u) := by
  rw [forestParentIdx_eq_some_iff]
  simp only [Equiv.apply_symm_apply]
  exact ⟨hadj.symm, hdist.symm⟩

end RootAndParent

end Papers.arxiv_2110_05374
