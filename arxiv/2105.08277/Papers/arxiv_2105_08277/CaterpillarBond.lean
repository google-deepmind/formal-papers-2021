module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takao Komatsu, "Asymmetric Circular Graph
   with Hosoya Index and Negative Continued Fractions", arXiv:2105.08277,
   https://arxiv.org/abs/2105.08277. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Parameterized
public import PaperLib.Combinatorics.MatchingEnumeration.MultigraphHosoyaWedge
public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2105_08277.ContinuedFractions

import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.Graph.Delete

/-!
# Caterpillar-Bond Graphs, Simple Caterpillars, and Lemma 1

Formalization of the caterpillar-bond multigraph `D_n(a_0, ..., a_{n-1}; b_1, ..., b_{n-1})`,
Lemma 1 (``), the root-deletion denominator identity, and the simple-graph
bridges to `SimpleGraph.caterpillarGraph` and `SimpleGraph.pathGraph` (`\eqref{caterpillar-cf}`,
`Z(S_n) = F_{n+1}`) from Sections 1–2 of Komatsu (`arXiv:2105.08277v2`).

## Main declarations

- `Papers.arxiv_2105_08277.graphOfEnds`, `Papers.arxiv_2105_08277.isoGraphOfEnds`,
  `Papers.arxiv_2105_08277.isoGraphOfEndsOfBijective`: multigraph constructors and
  isomorphisms from endpoint maps `E → Sym2 V`.
- `Papers.arxiv_2105_08277.hosoyaIndex_induce_split`,
  `Papers.arxiv_2105_08277.hosoyaIndex_induce_eq_of_no_outside_edges`: vertex-induced splitting
  and isolated-vertex reduction lemmas for `Graph.hosoyaIndex`.
- `Papers.arxiv_2105_08277.caterpillarBondGraph`,
  `Papers.arxiv_2105_08277.hosoyaIndex_caterpillarBondGraph`,
  `Papers.arxiv_2105_08277.hosoyaIndex_deleteVerts_head_caterpillarBondGraph`: construction of
  `D_n`, Lemma 1 (`Z(D_n) = p_{n-1}`), and root-deleted denominator (`Z(D_n - {0}) = q_{n-1}`).
- `Papers.arxiv_2105_08277.hosoyaIndex_caterpillarGraph_eq_continuantNum`,
  `Papers.arxiv_2105_08277.coprime_continuantNum_continuantDen_one`,
  `Papers.arxiv_2105_08277.hosoyaIndex_pathGraph`: bridges to `SimpleGraph.caterpillarGraph`,
  `SimpleGraph.pathGraph`, and `Nat.fib`.

## Source correspondence

- `\eqref{caterpillar-cf}` and `Z(S_n) = F_{n+1}` (Section 1, lines 104–115 of
  `main.tex`).
- Definition of `D_n(x_1, ..., x_n; y_1, ..., y_{n-1})` and Lemma 1 (``,
  Section 2, lines 153–186).

## Formalization Notes

None for the results formalized in this module.
-/

public section

open Set
open scoped Graph Finset

namespace Papers.arxiv_2105_08277

/-! ### Multigraph Construction from Endpoint Maps and Splitting Helpers -/

section GraphHelpers

/-- Construct a multigraph with full vertex set `V` and full edge set `E` where each edge
`e : E` links the unordered pair `ends e : Sym2 V`. -/
@[expose] def graphOfEnds {V E : Type*} (ends : E → Sym2 V) : Graph V E where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := ends e = s(x, y)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.trans Sym2.eq_swap⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    have h := h₁.symm.trans h₂
    rw [Sym2.eq_iff] at h
    exact h.elim (fun h' ↦ Or.inl h'.1) (fun h' ↦ Or.inr h'.1)
  edge_mem_iff_exists_isLink e := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
    induction h : ends e using Sym2.ind with
    | _ x y => exact ⟨x, y, rfl⟩

@[simp]
theorem vertexSet_graphOfEnds {V E : Type*} (ends : E → Sym2 V) :
    V(graphOfEnds ends) = Set.univ := rfl

@[simp]
theorem edgeSet_graphOfEnds {V E : Type*} (ends : E → Sym2 V) :
    E(graphOfEnds ends) = Set.univ := rfl

@[simp]
theorem isLink_graphOfEnds {V E : Type*} (ends : E → Sym2 V) (e : E) (x y : V) :
    (graphOfEnds ends).IsLink e x y ↔ ends e = s(x, y) := Iff.rfl

/-- A `graphOfEnds` multigraph is loopless when no edge has a diagonal endpoint pair. -/
theorem loopless_graphOfEnds_of_not_isDiag {V E : Type*} {ends : E → Sym2 V}
    (h : ∀ e : E, ¬ (ends e).IsDiag) : (graphOfEnds ends).Loopless where
  not_isLoopAt e x hloop := by
    apply h e
    have hlink : ends e = s(x, x) := (isLink_graphOfEnds ends e x x).mp hloop
    rw [hlink]
    exact Sym2.mk_isDiag_iff.mpr rfl

/-- Link bundle of `graphOfEnds ends` between `u` and `v`. -/
theorem linkEdgeSet_graphOfEnds {V E : Type*} (ends : E → Sym2 V) (u v : V) :
    (graphOfEnds ends).linkEdgeSet u v = {e : E | ends e = s(u, v)} := by
  ext e
  simp

/-- Build a `Graph.Iso` between two `graphOfEnds` multigraphs from vertex and edge equivalences
compatible with `ends`. -/
def isoGraphOfEnds {V₁ E₁ V₂ E₂ : Type*} {ends₁ : E₁ → Sym2 V₁} {ends₂ : E₂ → Sym2 V₂}
    (φV : V₁ ≃ V₂) (φE : E₁ ≃ E₂)
    (hmap : ∀ e : E₁, ends₂ (φE e) = Sym2.map φV (ends₁ e)) :
    (graphOfEnds ends₁).Iso (graphOfEnds ends₂) where
  vertexEquiv :=
    { toFun := fun v ↦ ⟨φV v.1, trivial⟩
      invFun := fun v ↦ ⟨φV.symm v.1, trivial⟩
      left_inv := fun v ↦ Subtype.ext (φV.symm_apply_apply v.1)
      right_inv := fun v ↦ Subtype.ext (φV.apply_symm_apply v.1) }
  edgeEquiv :=
    { toFun := fun e ↦ ⟨φE e.1, trivial⟩
      invFun := fun e ↦ ⟨φE.symm e.1, trivial⟩
      left_inv := fun e ↦ Subtype.ext (φE.symm_apply_apply e.1)
      right_inv := fun e ↦ Subtype.ext (φE.apply_symm_apply e.1) }
  map_isLink_iff e x y := by
    simp only [Equiv.coe_fn_mk, isLink_graphOfEnds, hmap]
    exact ⟨fun h ↦ (Sym2.map.injective φV.injective).eq_iff.mp h, fun h ↦ congrArg _ h⟩

/-- Build a `Graph.Iso` from `graphOfEnds ends₂` onto an arbitrary graph `G` using bijective
vertex and edge maps `V₂ → V(G)` and `E₂ → E(G)`. -/
noncomputable def isoGraphOfEndsOfBijective {V₁ E₁ V₂ E₂ : Type*}
    (G : Graph V₁ E₁) (ends₂ : E₂ → Sym2 V₂)
    (vMap : V₂ → V(G)) (hv : Function.Bijective vMap)
    (eMap : E₂ → E(G)) (he : Function.Bijective eMap)
    (hlink : ∀ (e : E₂) (x y : V₂),
      G.IsLink (eMap e).1 (vMap x).1 (vMap y).1 ↔ ends₂ e = s(x, y)) :
    (graphOfEnds ends₂).Iso G where
  vertexEquiv :=
    { toFun := fun x ↦ vMap x.1
      invFun := fun y ↦ ⟨(Equiv.ofBijective vMap hv).symm y, trivial⟩
      left_inv := fun x ↦ Subtype.ext ((Equiv.ofBijective vMap hv).symm_apply_apply x.1)
      right_inv := fun y ↦ (Equiv.ofBijective vMap hv).apply_symm_apply y }
  edgeEquiv :=
    { toFun := fun e ↦ eMap e.1
      invFun := fun f ↦ ⟨(Equiv.ofBijective eMap he).symm f, trivial⟩
      left_inv := fun e ↦ Subtype.ext ((Equiv.ofBijective eMap he).symm_apply_apply e.1)
      right_inv := fun f ↦ (Equiv.ofBijective eMap he).apply_symm_apply f }
  map_isLink_iff e x y := hlink e.1 x.1 y.1

/-- Transport `Graph.hosoyaIndex` across a bijective embedding of `graphOfEnds ends₂` into `G`. -/
theorem hosoyaIndex_eq_of_bijective {V₁ E₁ V₂ E₂ : Type*}
    (G : Graph V₁ E₁) (ends₂ : E₂ → Sym2 V₂)
    (vMap : V₂ → V(G)) (hv : Function.Bijective vMap)
    (eMap : E₂ → E(G)) (he : Function.Bijective eMap)
    (hlink : ∀ (e : E₂) (x y : V₂),
      G.IsLink (eMap e).1 (vMap x).1 (vMap y).1 ↔ ends₂ e = s(x, y)) :
    G.hosoyaIndex = (graphOfEnds ends₂).hosoyaIndex :=
  (isoGraphOfEndsOfBijective G ends₂ vMap hv eMap he hlink).hosoyaIndex_eq.symm

/-- If `L` and `R` partition `V(G)` and no edge links `L` to `R`,
then `Z(G) = Z(G[L]) · Z(G[R])`. -/
theorem hosoyaIndex_induce_split {α β : Type*} (G : Graph α β) (L R : Set α)
    (hL : L ⊆ V(G)) (hR : R ⊆ V(G)) (hLR : L ∪ R = V(G)) (hdisj : Disjoint L R)
    (hnoCross : ∀ e x y, G.IsLink e x y → (x ∈ L ∧ y ∈ L) ∨ (x ∈ R ∧ y ∈ R)) :
    G.hosoyaIndex = (G.induce L).hosoyaIndex * (G.induce R).hosoyaIndex := by
  have hcomp : (G.induce L).Compatible (G.induce R) :=
    Graph.Compatible.of_le_le (G.induce_le hL) (G.induce_le hR)
  have hunion : hcomp.union = G := by
    apply Graph.ext
    · rw [hcomp.vertexSet_union, Graph.vertexSet_induce, Graph.vertexSet_induce, hLR]
    · intro e x y
      simp only [Graph.Compatible.union_isLink, Graph.induce_isLink]
      refine ⟨fun h ↦ h.elim (fun h₁ ↦ h₁.1) (fun h₂ ↦ h₂.1), fun he ↦ ?_⟩
      rcases hnoCross e x y he with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨he, hx, hy⟩
      · exact Or.inr ⟨he, hx, hy⟩
  conv_lhs => rw [← hunion]
  exact hcomp.hosoyaIndex_union_of_disjoint (by simpa [Graph.induce_vertexSet] using hdisj)

/-- If all edges of `G` have both endpoints in `L ⊆ V(G)`, then `Z(G) = Z(G[L])`. -/
theorem hosoyaIndex_induce_eq_of_no_outside_edges {α β : Type*} (G : Graph α β) (L : Set α)
    (hL : L ⊆ V(G)) (hinside : ∀ e x y, G.IsLink e x y → x ∈ L ∧ y ∈ L) :
    G.hosoyaIndex = (G.induce L).hosoyaIndex := by
  let R : Set α := V(G) \ L
  have hR : R ⊆ V(G) := Set.sdiff_subset
  have hLR : L ∪ R = V(G) := Set.union_sdiff_cancel hL
  have hdisj : Disjoint L R := disjoint_sdiff_self_right
  have hnoEdge : G.induce R = Graph.noEdge R β := by
    apply Graph.ext
    · simp
    · intro e x y
      simp only [Graph.induce_isLink, Graph.noEdge_isLink, iff_false, not_and]
      intro hxy hx _
      exact hx.2 (hinside e x y hxy).1
  rw [hosoyaIndex_induce_split G L R hL hR hLR hdisj (fun e x y h ↦ Or.inl (hinside e x y h)),
    hnoEdge, Graph.hosoyaIndex_noEdge, mul_one]

/-- In a `graphOfEnds` multigraph, any edge bundle `linkEdgeSet u v` indexed injectively by
`Fin k` has `edgeMultiplicity u v = k`. -/
theorem edgeMultiplicity_graphOfEnds_of_equiv {V E : Type*} (ends : E → Sym2 V) (u v : V)
    {k : ℕ} (f : Fin k ↪ E) (himg : Set.range f = {e : E | ends e = s(u, v)}) :
    (graphOfEnds ends).edgeMultiplicity u v = k := by
  rw [Graph.edgeMultiplicity_def, linkEdgeSet_graphOfEnds, ← himg, ← Set.image_univ,
    Set.ncard_image_of_injective _ f.injective, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

end GraphHelpers

/-! ### Caterpillar-Bond Graph `D_n` and Lemma 1 (``) -/

section CaterpillarBond

/-- Vertex type of the caterpillar-bond graph `D_n(a_0, ..., a_{n-1}; b_1, ..., b_{n-1})`:
spine vertices `Fin n` plus `a i.val - 1` pendant leaves attached to each spine vertex `i`. -/
abbrev CBVert (a : ℕ → ℕ) (n : ℕ) : Type :=
  Fin n ⊕ Σ i : Fin n, Fin (a i.val - 1)

/-- Edge type of `D_n`: pendant leaf edges at each `i : Fin n` plus `b (i + 1)` parallel bond
edges between spine vertices `i` and `i + 1` for each `i : Fin (n - 1)`. -/
abbrev CBEdge (a b : ℕ → ℕ) (n : ℕ) : Type :=
  (Σ i : Fin n, Fin (a i.val - 1)) ⊕ (Σ i : Fin (n - 1), Fin (b (i.val + 1)))

/-- Endpoint map for `caterpillarBondGraph a b n`. -/
@[expose] def cbEnds (a b : ℕ → ℕ) (n : ℕ) : CBEdge a b n → Sym2 (CBVert a n)
  | .inl ⟨i, k⟩ => s(.inl i, .inr ⟨i, k⟩)
  | .inr ⟨i, _⟩ => s(.inl ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩, .inl ⟨i.val + 1, by omega⟩)

@[simp]
theorem cbEnds_inl (a b : ℕ → ℕ) (n : ℕ) (i : Fin n) (k : Fin (a i.val - 1)) :
    cbEnds a b n (.inl ⟨i, k⟩) = s(.inl i, .inr ⟨i, k⟩) := rfl

@[simp]
theorem cbEnds_inr (a b : ℕ → ℕ) (n : ℕ) (i : Fin (n - 1)) (j : Fin (b (i.val + 1))) :
    cbEnds a b n (.inr ⟨i, j⟩) =
      s(.inl ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩, .inl ⟨i.val + 1, by omega⟩) := rfl

/-- The caterpillar-bond multigraph `D_n(a_0, ..., a_{n-1}; b_1, ..., b_{n-1})`. -/
@[expose] def caterpillarBondGraph (a b : ℕ → ℕ) (n : ℕ) :
    Graph (CBVert a n) (CBEdge a b n) :=
  graphOfEnds (cbEnds a b n)

/-- Unfolding characterization of `caterpillarBondGraph`. -/
theorem caterpillarBondGraph_def (a b : ℕ → ℕ) (n : ℕ) :
    caterpillarBondGraph a b n = graphOfEnds (cbEnds a b n) := rfl

@[simp]
theorem vertexSet_caterpillarBondGraph (a b : ℕ → ℕ) (n : ℕ) :
    V(caterpillarBondGraph a b n) = Set.univ := rfl

@[simp]
theorem edgeSet_caterpillarBondGraph (a b : ℕ → ℕ) (n : ℕ) :
    E(caterpillarBondGraph a b n) = Set.univ := rfl

@[simp]
theorem isLink_caterpillarBondGraph (a b : ℕ → ℕ) (n : ℕ)
    (e : CBEdge a b n) (x y : CBVert a n) :
    (caterpillarBondGraph a b n).IsLink e x y ↔ cbEnds a b n e = s(x, y) := Iff.rfl

instance instLooplessCaterpillarBondGraph (a b : ℕ → ℕ) (n : ℕ) :
    (caterpillarBondGraph a b n).Loopless := by
  refine loopless_graphOfEnds_of_not_isDiag fun e ↦ ?_
  rcases e with ⟨i, k⟩ | ⟨i, m⟩
  · simp [cbEnds]
  · simp only [cbEnds, Sym2.mk_isDiag_iff, Sum.inl.injEq, Fin.ext_iff]
    omega

/-- Congruence isomorphism for `caterpillarBondGraph` when `a` and `b` agree on the relevant
spine indices. -/
def caterpillarBondGraphIsoOfEq {a₁ a₂ b₁ b₂ : ℕ → ℕ} {n : ℕ}
    (ha : ∀ i : ℕ, i < n → a₁ i = a₂ i)
    (hb : ∀ i : ℕ, 1 ≤ i → i < n → b₁ i = b₂ i) :
    (caterpillarBondGraph a₁ b₁ n).Iso (caterpillarBondGraph a₂ b₂ n) := by
  let leafEquiv (i : Fin n) : Fin (a₁ i.val - 1) ≃ Fin (a₂ i.val - 1) :=
    Equiv.cast (congrArg (fun x ↦ Fin (x - 1)) (ha i.val i.isLt))
  let bondEquiv (i : Fin (n - 1)) : Fin (b₁ (i.val + 1)) ≃ Fin (b₂ (i.val + 1)) :=
    Equiv.cast (congrArg Fin (hb (i.val + 1) (by omega) (by omega)))
  let φV : CBVert a₁ n ≃ CBVert a₂ n :=
    Equiv.sumCongr (Equiv.refl (Fin n)) (Equiv.sigmaCongrRight leafEquiv)
  let φE : CBEdge a₁ b₁ n ≃ CBEdge a₂ b₂ n :=
    Equiv.sumCongr (Equiv.sigmaCongrRight leafEquiv) (Equiv.sigmaCongrRight bondEquiv)
  refine isoGraphOfEnds φV φE fun e ↦ ?_
  rcases e with ⟨i, k⟩ | ⟨i, m⟩ <;> rfl

private def cbSpineIdx {a : ℕ → ℕ} {n : ℕ} : CBVert a n → ℕ
  | .inl i => i.val
  | .inr ⟨i, _⟩ => i.val

/-- Empty caterpillar-bond graph `D_0` has Hosoya index `1`. -/
@[simp]
theorem hosoyaIndex_caterpillarBondGraph_zero (a b : ℕ → ℕ) :
    (caterpillarBondGraph a b 0).hosoyaIndex = 1 := by
  have hempty : caterpillarBondGraph a b 0 = Graph.noEdge Set.univ (CBEdge a b 0) := by
    apply Graph.ext
    · rfl
    · intro e _ _; exact e.elim (fun p ↦ Fin.elim0 p.1) (fun p ↦ Fin.elim0 p.1)
  rw [hempty, Graph.hosoyaIndex_noEdge]

/-- Single-spine caterpillar-bond graph `D_1(a_0)` is a star with `a_0 - 1` leaves, so
`Z(D_1(a_0)) = a_0` when `1 ≤ a_0`. -/
theorem hosoyaIndex_caterpillarBondGraph_one (a b : ℕ → ℕ) (ha : 1 ≤ a 0) :
    (caterpillarBondGraph a b 1).hosoyaIndex = a 0 := by
  classical
  let G := caterpillarBondGraph a b 1
  have hfinV : Finite V(G) := inferInstance
  have hfinE : Finite E(G) := inferInstance
  rw [Graph.hosoyaIndex_eq_deleteVerts_add_sum_neighbors G (.inl 0)]
  have hdel0 : G.deleteVerts {.inl 0} = Graph.noEdge (V(G) \ {.inl 0}) (CBEdge a b 1) := by
    apply Graph.ext
    · simp
    · intro e x y
      simp only [Graph.deleteVerts_isLink, Graph.noEdge_isLink, iff_false, not_and]
      intro hxy hx hy
      rcases e with ⟨i, k⟩ | ⟨i, _⟩
      · have hi : i = 0 := Fin.ext (by omega)
        subst hi
        simp only [G, caterpillarBondGraph, isLink_graphOfEnds, cbEnds, Sym2.eq_iff] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hx hy
      · exact Fin.elim0 i
  have hnbrSet : (V(G) ∩ {u | G.Adj (.inl 0) u}) =
      Set.range (fun k : Fin (a 0 - 1) ↦ (Sum.inr ⟨0, k⟩ : CBVert a 1)) := by
    ext u
    simp only [mem_inter_iff, vertexSet_graphOfEnds, mem_univ, mem_ofPred_eq, true_and,
      Set.mem_range, Graph.Adj, G, caterpillarBondGraph, isLink_graphOfEnds]
    constructor
    · rintro ⟨e, he⟩
      rcases e with ⟨i, k⟩ | ⟨i, _⟩
      · have hi : i = 0 := Fin.ext (by omega)
        subst hi
        simp only [cbEnds, Sym2.eq_iff, reduceCtorEq] at he
        rcases he with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact ⟨k, rfl⟩
        · contradiction
      · exact Fin.elim0 i
    · rintro ⟨k, rfl⟩
      exact ⟨.inl ⟨0, k⟩, rfl⟩
  have hinj : Function.Injective (fun k : Fin (a 0 - 1) ↦ (Sum.inr ⟨0, k⟩ : CBVert a 1)) :=
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
  have hcard : (Set.toFinite (V(G) ∩ {u | G.Adj (.inl 0) u})).toFinset.card = a 0 - 1 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hnbrSet, ← Set.image_univ,
      Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hterm : ∀ u ∈ (Set.toFinite (V(G) ∩ {u | G.Adj (.inl 0) u})).toFinset,
      G.edgeMultiplicity (.inl 0) u * (G.deleteVerts {.inl 0, u}).hosoyaIndex = 1 := by
    intro u hu
    rw [Set.Finite.mem_toFinset, hnbrSet, Set.mem_range] at hu
    obtain ⟨k, rfl⟩ := hu
    have hmult : G.edgeMultiplicity (.inl 0) (.inr ⟨0, k⟩) = 1 := by
      let f : Fin 1 ↪ CBEdge a b 1 :=
        ⟨fun _ ↦ .inl ⟨0, k⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩
      refine edgeMultiplicity_graphOfEnds_of_equiv (cbEnds a b 1) (.inl 0) (.inr ⟨0, k⟩) f ?_
      ext e
      simp only [Set.mem_range, mem_ofPred_eq]
      constructor
      · rintro ⟨_, rfl⟩; rfl
      · intro he
        rcases e with ⟨i, k'⟩ | ⟨i, _⟩
        · have hi : i = 0 := Fin.ext (by omega)
          subst hi
          simp only [cbEnds, Sym2.eq_iff, Sum.inr.injEq, reduceCtorEq, and_false,
            or_false, true_and] at he
          have hk' : k' = k := eq_of_heq (Sigma.mk.inj_iff.mp he).2
          subst hk'
          exact ⟨0, rfl⟩
        · exact Fin.elim0 i
    have hdelu : G.deleteVerts {.inl 0, .inr ⟨0, k⟩} =
        Graph.noEdge (V(G) \ {.inl 0, .inr ⟨0, k⟩}) (CBEdge a b 1) := by
      apply Graph.ext
      · simp
      · intro e x y
        simp only [Graph.deleteVerts_isLink, Graph.noEdge_isLink, iff_false, not_and]
        intro hxy hx hy
        rcases e with ⟨i, k'⟩ | ⟨i, _⟩
        · have hi : i = 0 := Fin.ext (by omega)
          subst hi
          simp only [G, caterpillarBondGraph, isLink_graphOfEnds, cbEnds, Sym2.eq_iff] at hxy
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hx hy
        · exact Fin.elim0 i
    rw [hmult, hdelu, Graph.hosoyaIndex_noEdge, mul_one]
  rw [hdel0, Graph.hosoyaIndex_noEdge, Finset.sum_congr rfl hterm, Finset.sum_const,
    smul_eq_mul, mul_one, hcard]
  omega

private theorem caterpillarBond_edgeMultiplicity_last (a b : ℕ → ℕ) (m : ℕ) :
    (caterpillarBondGraph a b (m + 2)).edgeMultiplicity
        (.inl ⟨m, by omega⟩) (.inl ⟨m + 1, by omega⟩) = b (m + 1) := by
  let f : Fin (b (m + 1)) ↪ CBEdge a b (m + 2) :=
    ⟨fun j ↦ .inr ⟨⟨m, by omega⟩, j⟩, fun _ _ h ↦
      eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2⟩
  refine edgeMultiplicity_graphOfEnds_of_equiv (cbEnds a b (m + 2))
    (.inl ⟨m, by omega⟩) (.inl ⟨m + 1, by omega⟩) f ?_
  ext e
  simp only [Set.mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨j, rfl⟩; rfl
  · intro he
    rcases e with ⟨i, k⟩ | ⟨i, j⟩
    · simp only [cbEnds, Sym2.eq_iff, Sum.inl.injEq, reduceCtorEq, and_false, or_self] at he
    · simp only [cbEnds, Sym2.eq_iff, Sum.inl.injEq, Fin.ext_iff] at he
      rcases he with ⟨hi, _⟩ | ⟨hi, hi'⟩
      · obtain ⟨iv, hil⟩ := i
        dsimp at hi
        subst hi
        exact ⟨j, rfl⟩
      · exfalso
        have := i.isLt
        omega

/-- Deleting the final bond bundle from `D_{m+2}` decomposes `D_{m+2}` into `D_{m+1}` and a
single star `D_1(a_{m+1})`, yielding the three-term recurrence
`Z(D_{m+2}) = a_{m+1} Z(D_{m+1}) + b_{m+1} Z(D_m)`. -/
theorem hosoyaIndex_caterpillarBondGraph_step (a b : ℕ → ℕ) (m : ℕ) (ha : 1 ≤ a (m + 1)) :
    (caterpillarBondGraph a b (m + 2)).hosoyaIndex =
      a (m + 1) * (caterpillarBondGraph a b (m + 1)).hosoyaIndex +
        b (m + 1) * (caterpillarBondGraph a b m).hosoyaIndex := by
  let G := caterpillarBondGraph a b (m + 2)
  let u : CBVert a (m + 2) := .inl ⟨m, by omega⟩
  let v : CBVert a (m + 2) := .inl ⟨m + 1, by omega⟩
  have huv : u ≠ v := by simp [u, v, Fin.ext_iff]
  have hfinE : Finite E(G) := inferInstance
  rw [Graph.hosoyaIndex_deleteEdges_linkBundle (G := G) huv,
    caterpillarBond_edgeMultiplicity_last]
  have hdelE : (G.deleteEdges (G.linkEdgeSet u v)).hosoyaIndex =
      a (m + 1) * (caterpillarBondGraph a b (m + 1)).hosoyaIndex := by
    let G' := G.deleteEdges (G.linkEdgeSet u v)
    let L : Set (CBVert a (m + 2)) := {x | cbSpineIdx x ≤ m}
    let R : Set (CBVert a (m + 2)) := {x | cbSpineIdx x = m + 1}
    have hLR : L ∪ R = V(G') := by
      ext x
      simp only [mem_union, mem_ofPred_eq, L, R, G', Graph.vertexSet_deleteEdges, G,
        caterpillarBondGraph, vertexSet_graphOfEnds, mem_univ, iff_true]
      rcases x with i | ⟨i, _⟩
      · have := i.isLt; simp only [cbSpineIdx]; omega
      · have := i.isLt; simp only [cbSpineIdx]; omega
    have hdisj : Disjoint L R := Set.disjoint_left.mpr fun x hxL hxR ↦ by
      simp only [L, R, mem_ofPred_eq] at hxL hxR; omega
    have hnoCross : ∀ e x y, G'.IsLink e x y → (x ∈ L ∧ y ∈ L) ∨ (x ∈ R ∧ y ∈ R) := by
      intro e x y hxy
      simp only [G', Graph.deleteEdges_isLink, Graph.mem_linkEdgeSet_iff, G, caterpillarBondGraph,
        isLink_graphOfEnds] at hxy
      rcases hxy with ⟨hlink, hnot⟩
      rcases e with ⟨i, k⟩ | ⟨i, j⟩
      · simp only [cbEnds, Sym2.eq_iff] at hlink
        have hcase : i.val ≤ m ∨ i.val = m + 1 := by have := i.isLt; omega
        rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcase with hm | hm
        · exact Or.inl ⟨hm, hm⟩
        · exact Or.inr ⟨hm, hm⟩
        · exact Or.inl ⟨hm, hm⟩
        · exact Or.inr ⟨hm, hm⟩
      · have hne : i.val ≠ m := fun him ↦ hnot (by
          obtain ⟨iv, hil⟩ := i
          dsimp at him
          subst him
          rfl)
        have hi : i.val + 1 ≤ m := by have := i.isLt; omega
        simp only [cbEnds, Sym2.eq_iff] at hlink
        rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact Or.inl ⟨by simp [L, cbSpineIdx]; omega, by simp [L, cbSpineIdx]; omega⟩
    have hLsub : L ⊆ V(G') := fun _ _ ↦ trivial
    have hRsub : R ⊆ V(G') := fun _ _ ↦ trivial
    rw [hosoyaIndex_induce_split G' L R hLsub hRsub hLR hdisj hnoCross]
    have hL : (G'.induce L).hosoyaIndex = (caterpillarBondGraph a b (m + 1)).hosoyaIndex := by
      let vMap : CBVert a (m + 1) → V(G'.induce L) := fun
        | .inl i => ⟨.inl ⟨i.val, by omega⟩, Nat.le_of_lt_succ i.isLt⟩
        | .inr ⟨i, k⟩ => ⟨.inr ⟨⟨i.val, by omega⟩, k⟩, Nat.le_of_lt_succ i.isLt⟩
      have hvBij : Function.Bijective vMap := by
        refine ⟨fun x y h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
        · have hval := congrArg Subtype.val h
          rcases x with i | ⟨i, k⟩ <;> rcases y with j | ⟨j, l⟩
          · simp only [vMap, Sum.inl.injEq, Fin.ext_iff] at hval
            exact congrArg Sum.inl (Fin.ext hval)
          · simp [vMap] at hval
          · simp [vMap] at hval
          · simp only [vMap, Sum.inr.injEq, Sigma.mk.inj_iff, Fin.ext_iff] at hval
            have hij : i = j := Fin.ext hval.1
            subst hij
            cases eq_of_heq hval.2
            rfl
        · rcases x with i | ⟨i, k⟩
          · exact ⟨.inl ⟨i.val, Nat.lt_succ_of_le hx⟩, rfl⟩
          · exact ⟨.inr ⟨⟨i.val, Nat.lt_succ_of_le hx⟩, k⟩, rfl⟩
      let eMap : CBEdge a b (m + 1) → E(G'.induce L) := fun
        | .inl ⟨i, k⟩ => ⟨.inl ⟨⟨i.val, by omega⟩, k⟩, by
            rw [Graph.edgeSet_induce]
            refine ⟨.inl ⟨i.val, by omega⟩, .inr ⟨⟨i.val, by omega⟩, k⟩, ?_,
              Nat.le_of_lt_succ i.isLt, Nat.le_of_lt_succ i.isLt⟩
            rw [Graph.deleteEdges_isLink]
            exact ⟨rfl, by simp [G, caterpillarBondGraph, cbEnds, u, v]⟩⟩
        | .inr ⟨i, j⟩ => ⟨.inr ⟨⟨i.val, by omega⟩, j⟩, by
            rw [Graph.edgeSet_induce]
            have hi1 : i.val ≤ m := by have := i.isLt; omega
            have hi2 : i.val + 1 ≤ m := by have := i.isLt; omega
            refine ⟨.inl ⟨i.val, by omega⟩, .inl ⟨i.val + 1, by omega⟩, ?_, hi1, hi2⟩
            rw [Graph.deleteEdges_isLink]
            refine ⟨rfl, ?_⟩
            rw [Graph.mem_linkEdgeSet_iff]
            simp only [G, caterpillarBondGraph, isLink_graphOfEnds, cbEnds, u, v, Sym2.eq_iff,
              Sum.inl.injEq, Fin.ext_iff]
            rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> have := i.isLt <;> omega⟩
      have heBij : Function.Bijective eMap := by
        refine ⟨fun e₁ e₂ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
        · have hval := congrArg Subtype.val h
          rcases e₁ with ⟨i₁, k₁⟩ | ⟨i₁, j₁⟩ <;> rcases e₂ with ⟨i₂, k₂⟩ | ⟨i₂, j₂⟩
          · simp only [eMap, Sum.inl.injEq, Sigma.mk.inj_iff, Fin.ext_iff] at hval
            have hi : i₁ = i₂ := Fin.ext hval.1
            subst hi
            cases eq_of_heq hval.2
            rfl
          · simp [eMap] at hval
          · simp [eMap] at hval
          · simp only [eMap, Sum.inr.injEq, Sigma.mk.inj_iff, Fin.ext_iff] at hval
            have hi : i₁ = i₂ := Fin.ext hval.1
            subst hi
            cases eq_of_heq hval.2
            rfl
        · rw [Graph.edgeSet_induce] at he
          rcases he with ⟨x, y, hxy, hxL, _⟩
          simp only [G', Graph.deleteEdges_isLink, Graph.mem_linkEdgeSet_iff, G,
            caterpillarBondGraph, isLink_graphOfEnds] at hxy
          rcases e with ⟨i, k⟩ | ⟨i, j⟩
          · have hi : i.val ≤ m := by
              rcases Sym2.eq_iff.mp hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hxL
            exact ⟨.inl ⟨⟨i.val, Nat.lt_succ_of_le hi⟩, k⟩, rfl⟩
          · have hne : i.val ≠ m := fun him ↦ hxy.2 (by
              obtain ⟨iv, hil⟩ := i
              dsimp at him
              subst him
              rfl)
            have hi : i.val < m := by have := i.isLt; omega
            exact ⟨.inr ⟨⟨i.val, hi⟩, j⟩, rfl⟩
      refine hosoyaIndex_eq_of_bijective (G'.induce L) (cbEnds a b (m + 1)) vMap hvBij eMap
        heBij fun e x y ↦ ?_
      rw [Graph.induce_isLink, Graph.deleteEdges_isLink, Graph.mem_linkEdgeSet_iff]
      have hxmem : (vMap x).1 ∈ L := (vMap x).2
      have hymem : (vMap y).1 ∈ L := (vMap y).2
      simp only [hxmem, hymem, and_true]
      refine ⟨fun h ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
      · rcases e with ⟨i, k⟩ | ⟨i, j⟩ <;>
          rcases x with ix | ⟨ix, kx⟩ <;> rcases y with iy | ⟨iy, ky⟩ <;>
          simp only [G, caterpillarBondGraph, isLink_graphOfEnds, vMap, eMap, cbEnds, Sym2.eq_iff,
            Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, Fin.ext_iff, reduceCtorEq,
            and_false, false_and, or_self] at h ⊢
        · exact h.1
        · exact h.1
        · exact h.1
      · rcases e with ⟨i, k⟩ | ⟨i, j⟩ <;>
          rcases x with ix | ⟨ix, kx⟩ <;> rcases y with iy | ⟨iy, ky⟩ <;>
          simp only [G, caterpillarBondGraph, isLink_graphOfEnds, vMap, eMap, cbEnds, Sym2.eq_iff,
            Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, Fin.ext_iff, reduceCtorEq,
            and_false, false_and, or_self] at h ⊢
        · exact h
        · exact h
        · exact h
      · rcases e with ⟨i, k⟩ | ⟨i, j⟩
        · simp [G, caterpillarBondGraph, eMap, cbEnds, u, v]
        · simp only [G, caterpillarBondGraph, isLink_graphOfEnds, eMap, cbEnds, u, v, Sym2.eq_iff,
            Sum.inl.injEq, Fin.ext_iff]
          have := i.isLt
          rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> omega
    have hR : (G'.induce R).hosoyaIndex =
        (caterpillarBondGraph (fun _ ↦ a (m + 1)) b 1).hosoyaIndex := by
      let vMap : CBVert (fun _ ↦ a (m + 1)) 1 → V(G'.induce R) := fun
        | .inl _ => ⟨.inl ⟨m + 1, by omega⟩, rfl⟩
        | .inr ⟨_, k⟩ => ⟨.inr ⟨⟨m + 1, by omega⟩, k⟩, rfl⟩
      have hvBij : Function.Bijective vMap := by
        refine ⟨fun x y h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
        · have hval := congrArg Subtype.val h
          rcases x with i | ⟨i, k⟩ <;> rcases y with j | ⟨j, l⟩
          · exact congrArg Sum.inl (Subsingleton.elim i j)
          · simp [vMap] at hval
          · simp [vMap] at hval
          · simp only [vMap, Sum.inr.injEq, Sigma.mk.inj_iff] at hval
            have hij : i = j := Subsingleton.elim i j
            subst hij
            have hkl : k = l := eq_of_heq hval.2
            subst hkl
            rfl
        · rcases x with i | ⟨i, k⟩
          · exact ⟨.inl 0, Subtype.ext (congrArg Sum.inl (Fin.ext hx.symm))⟩
          · obtain ⟨iv, hil⟩ := i
            have hx' : iv = m + 1 := hx
            subst hx'
            exact ⟨.inr ⟨0, k⟩, rfl⟩
      let eMap : CBEdge (fun _ ↦ a (m + 1)) b 1 → E(G'.induce R) := fun
        | .inl ⟨_, k⟩ => ⟨.inl ⟨⟨m + 1, by omega⟩, k⟩, by
            rw [Graph.edgeSet_induce]
            refine ⟨.inl ⟨m + 1, by omega⟩, .inr ⟨⟨m + 1, by omega⟩, k⟩, ?_, rfl, rfl⟩
            rw [Graph.deleteEdges_isLink]
            exact ⟨rfl, by simp [G, caterpillarBondGraph, cbEnds, u, v]⟩⟩
        | .inr ⟨i, _⟩ => Fin.elim0 i
      have heBij : Function.Bijective eMap := by
        refine ⟨fun e₁ e₂ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
        · have hval := congrArg Subtype.val h
          rcases e₁ with ⟨i₁, k₁⟩ | ⟨i₁, _⟩
          · rcases e₂ with ⟨i₂, k₂⟩ | ⟨i₂, _⟩
            · simp only [eMap, Sum.inl.injEq, Sigma.mk.inj_iff] at hval
              have hi : i₁ = i₂ := Subsingleton.elim i₁ i₂
              subst hi
              have hk : k₁ = k₂ := eq_of_heq hval.2
              subst hk
              rfl
            · exact Fin.elim0 i₂
          · exact Fin.elim0 i₁
        · rw [Graph.edgeSet_induce] at he
          rcases he with ⟨x, y, hxy, hxR, _⟩
          simp only [G', Graph.deleteEdges_isLink, Graph.mem_linkEdgeSet_iff, G,
            caterpillarBondGraph, isLink_graphOfEnds] at hxy
          rcases e with ⟨i, k⟩ | ⟨i, _⟩
          · obtain ⟨iv, hil⟩ := i
            have hi : iv = m + 1 := by
              rcases Sym2.eq_iff.mp hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hxR
            subst hi
            exact ⟨.inl ⟨0, k⟩, rfl⟩
          · exfalso
            have hil := i.isLt
            rcases Sym2.eq_iff.mp hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have hxR' : i.val = m + 1 := hxR
              omega
            · have hxR' : i.val + 1 = m + 1 := hxR
              have hne : i.val ≠ m := fun him ↦ hxy.2 (by
                obtain ⟨iv, hil'⟩ := i
                dsimp at him
                subst him
                rfl)
              omega
      refine hosoyaIndex_eq_of_bijective (G'.induce R) (cbEnds (fun _ ↦ a (m + 1)) b 1)
        vMap hvBij eMap heBij fun e x y ↦ ?_
      rw [Graph.induce_isLink, Graph.deleteEdges_isLink, Graph.mem_linkEdgeSet_iff]
      have hxmem : (vMap x).1 ∈ R := (vMap x).2
      have hymem : (vMap y).1 ∈ R := (vMap y).2
      simp only [hxmem, hymem, and_true]
      rcases e with ⟨i, k⟩ | ⟨i, _⟩
      · have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have hnot : ¬ G.IsLink (eMap (.inl ⟨0, k⟩)).1 u v := by
          simp [G, caterpillarBondGraph, eMap, cbEnds, u, v]
        simp only [hnot, not_false_eq_true, and_true]
        rcases x with ix | ⟨ix, kx⟩ <;> rcases y with iy | ⟨iy, ky⟩
        · change cbEnds a b (m + 2) (.inl ⟨⟨m + 1, _⟩, k⟩) = _ ↔ _
          simp [vMap, cbEnds]
        · have hiy : iy = 0 := Subsingleton.elim iy 0
          subst hiy
          simp only [G, caterpillarBondGraph, isLink_graphOfEnds, vMap, eMap, cbEnds, Sym2.eq_iff,
            Sum.inr.injEq, Sigma.mk.inj_iff, Subsingleton.elim ix 0, reduceCtorEq,
            and_false, or_false, true_and, heq_eq_eq]
        · have hix : ix = 0 := Subsingleton.elim ix 0
          subst hix
          simp only [G, caterpillarBondGraph, isLink_graphOfEnds, vMap, eMap, cbEnds, Sym2.eq_iff,
            Sum.inr.injEq, Sigma.mk.inj_iff, Subsingleton.elim iy 0, reduceCtorEq,
            and_false, false_or, true_and, heq_eq_eq]
        · change cbEnds a b (m + 2) (.inl ⟨⟨m + 1, _⟩, k⟩) = _ ↔ _
          simp [vMap, cbEnds]
      · exact Fin.elim0 i
    rw [hL, hR, hosoyaIndex_caterpillarBondGraph_one _ b ha, mul_comm]
  have hdelV : (G.deleteVerts {u, v}).hosoyaIndex = (caterpillarBondGraph a b m).hosoyaIndex := by
    let G'' := G.deleteVerts {u, v}
    let L' : Set (CBVert a (m + 2)) := {x | cbSpineIdx x < m}
    have hL'sub : L' ⊆ V(G'') := by
      intro x hx
      simp only [G'', Graph.vertexSet_deleteVerts, mem_sdiff, mem_insert_iff, mem_singleton_iff,
        G, caterpillarBondGraph, vertexSet_graphOfEnds, mem_univ, true_and]
      rcases x with i | ⟨i, k⟩
      · rintro (h | h) <;> simp [u, v, Fin.ext_iff] at h <;>
          simp [L', cbSpineIdx] at hx <;> omega
      · rintro (h | h) <;> simp [u, v] at h
    have hinside : ∀ e x y, G''.IsLink e x y → x ∈ L' ∧ y ∈ L' := by
      intro e x y hxy
      simp only [G'', Graph.deleteVerts_isLink, mem_insert_iff, mem_singleton_iff, not_or,
        G, caterpillarBondGraph, isLink_graphOfEnds] at hxy
      rcases hxy with ⟨hlink, hxne, hyne⟩
      rcases e with ⟨i, k⟩ | ⟨i, j⟩
      · have hi : i.val < m := by
          have him : i.val ≠ m := fun h ↦ by
            have hieq : Sum.inl i = u := congrArg Sum.inl (Fin.ext h)
            rcases Sym2.eq_iff.mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hxne.1 hieq
            · exact hyne.1 hieq
          have him1 : i.val ≠ m + 1 := fun h ↦ by
            have hieq : Sum.inl i = v := congrArg Sum.inl (Fin.ext h)
            rcases Sym2.eq_iff.mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hxne.2 hieq
            · exact hyne.2 hieq
          have := i.isLt
          omega
        rcases Sym2.eq_iff.mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨hi, hi⟩
      · have hne1 : i.val ≠ m := fun him ↦ by
          have hieq : (Sum.inl ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : CBVert a (m + 2)) = u :=
            congrArg Sum.inl (Fin.ext him)
          rcases Sym2.eq_iff.mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hxne.1 hieq
          · exact hyne.1 hieq
        have hne2 : i.val + 1 ≠ m := fun him ↦ by
          have hieq : (Sum.inl ⟨i.val + 1, by omega⟩ : CBVert a (m + 2)) = u :=
            congrArg Sum.inl (Fin.ext him)
          rcases Sym2.eq_iff.mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hyne.1 hieq
          · exact hxne.1 hieq
        have hi : i.val + 1 < m := by have := i.isLt; omega
        rcases Sym2.eq_iff.mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨by simp [L', cbSpineIdx]; omega, by simp [L', cbSpineIdx]; omega⟩
    rw [hosoyaIndex_induce_eq_of_no_outside_edges G'' L' hL'sub hinside]
    let vMap : CBVert a m → V(G''.induce L') := fun
      | .inl i => ⟨.inl ⟨i.val, by omega⟩, i.isLt⟩
      | .inr ⟨i, k⟩ => ⟨.inr ⟨⟨i.val, by omega⟩, k⟩, i.isLt⟩
    have hvBij : Function.Bijective vMap := by
      refine ⟨fun x y h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
      · have hval := congrArg Subtype.val h
        rcases x with i | ⟨i, k⟩ <;> rcases y with j | ⟨j, l⟩
        · simp only [vMap, Sum.inl.injEq, Fin.ext_iff] at hval
          exact congrArg Sum.inl (Fin.ext hval)
        · simp [vMap] at hval
        · simp [vMap] at hval
        · simp only [vMap, Sum.inr.injEq, Sigma.mk.inj_iff, Fin.ext_iff] at hval
          have hij : i = j := Fin.ext hval.1
          subst hij
          have hkl : k = l := eq_of_heq hval.2
          subst hkl
          rfl
      · rcases x with i | ⟨i, k⟩
        · exact ⟨.inl ⟨i.val, hx⟩, rfl⟩
        · exact ⟨.inr ⟨⟨i.val, hx⟩, k⟩, rfl⟩
    let eMap : CBEdge a b m → E(G''.induce L') := fun
      | .inl ⟨i, k⟩ => ⟨.inl ⟨⟨i.val, by omega⟩, k⟩, by
          rw [Graph.edgeSet_induce]
          refine ⟨.inl ⟨i.val, by omega⟩, .inr ⟨⟨i.val, by omega⟩, k⟩, ?_, i.isLt, i.isLt⟩
          rw [Graph.deleteVerts_isLink]
          refine ⟨rfl, ?_, ?_⟩ <;> simp [u, v, Fin.ext_iff]; omega⟩
      | .inr ⟨i, j⟩ => ⟨.inr ⟨⟨i.val, by omega⟩, j⟩, by
          rw [Graph.edgeSet_induce]
          refine ⟨.inl ⟨i.val, by omega⟩, .inl ⟨i.val + 1, by omega⟩, ?_,
            by simp [L', cbSpineIdx]; omega, by simp [L', cbSpineIdx]; omega⟩
          rw [Graph.deleteVerts_isLink]
          have := i.isLt
          refine ⟨rfl, ?_, ?_⟩ <;> simp [u, v, Fin.ext_iff] <;> omega⟩
    have heBij : Function.Bijective eMap := by
      refine ⟨fun e₁ e₂ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
      · have hval := congrArg Subtype.val h
        rcases e₁ with ⟨i₁, k₁⟩ | ⟨i₁, j₁⟩ <;> rcases e₂ with ⟨i₂, k₂⟩ | ⟨i₂, j₂⟩
        · simp only [eMap, Sum.inl.injEq, Sigma.mk.inj_iff, Fin.ext_iff] at hval
          have hi : i₁ = i₂ := Fin.ext hval.1
          subst hi
          cases eq_of_heq hval.2
          rfl
        · simp [eMap] at hval
        · simp [eMap] at hval
        · simp only [eMap, Sum.inr.injEq, Sigma.mk.inj_iff, Fin.ext_iff] at hval
          have hi : i₁ = i₂ := Fin.ext hval.1
          subst hi
          cases eq_of_heq hval.2
          rfl
      · rw [Graph.edgeSet_induce] at he
        rcases he with ⟨x, y, hxy, hxL, hyL⟩
        simp only [G'', Graph.deleteVerts_isLink, G, caterpillarBondGraph,
          isLink_graphOfEnds] at hxy
        rcases e with ⟨i, k⟩ | ⟨i, j⟩
        · have hi : i.val < m := by
            rcases Sym2.eq_iff.mp hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hxL
          exact ⟨.inl ⟨⟨i.val, hi⟩, k⟩, rfl⟩
        · have hi : i.val + 1 < m := by
            rcases Sym2.eq_iff.mp hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hyL
            · exact hxL
          exact ⟨.inr ⟨⟨i.val, by omega⟩, j⟩, rfl⟩
    refine hosoyaIndex_eq_of_bijective (G''.induce L') (cbEnds a b m) vMap hvBij eMap heBij
      fun e x y ↦ ?_
    rw [Graph.induce_isLink, Graph.deleteVerts_isLink]
    have hxmem : (vMap x).1 ∈ L' := (vMap x).2
    have hymem : (vMap y).1 ∈ L' := (vMap y).2
    have hxG'' : (vMap x).1 ∈ V(G) \ {u, v} := by
      simpa only [G'', Graph.vertexSet_deleteVerts] using hL'sub hxmem
    have hyG'' : (vMap y).1 ∈ V(G) \ {u, v} := by
      simpa only [G'', Graph.vertexSet_deleteVerts] using hL'sub hymem
    have hxnot : (vMap x).1 ∉ ({u, v} : Set (CBVert a (m + 2))) := hxG''.2
    have hynot : (vMap y).1 ∉ ({u, v} : Set (CBVert a (m + 2))) := hyG''.2
    simp only [hxmem, hymem, hxnot, hynot, not_false_eq_true, and_true]
    rcases e with ⟨i, k⟩ | ⟨i, j⟩ <;>
      rcases x with ix | ⟨ix, kx⟩ <;> rcases y with iy | ⟨iy, ky⟩ <;>
      simp only [G, caterpillarBondGraph, isLink_graphOfEnds, vMap, eMap, cbEnds, Sym2.eq_iff,
        Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, Fin.ext_iff, reduceCtorEq,
        and_false, false_and, or_self]
  rw [hdelE, hdelV]

/-- For `n ≥ 1` and `1 ≤ a k` (`k < n`), the Hosoya index of the caterpillar-bond multigraph
`D_n(a_0, ..., a_{n-1}; b_1, ..., b_{n-1})` equals the numerator continuant `p_{n-1}`. -/
theorem hosoyaIndex_caterpillarBondGraph (a b : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ k, k < n → 1 ≤ a k) :
    (caterpillarBondGraph a b n).hosoyaIndex = continuantNum a b (n - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · omega
    · simpa using hosoyaIndex_caterpillarBondGraph_one a b (ha 0 (by omega))
    · rw [hosoyaIndex_caterpillarBondGraph_step a b m (ha (m + 1) (by omega))]
      have hm1 : (caterpillarBondGraph a b (m + 1)).hosoyaIndex = continuantNum a b m :=
        ih (m + 1) (by omega) (by omega) (fun k hk ↦ ha k (by omega))
      rw [hm1]
      rcases m with _ | m'
      · simp [mul_comm]
      · have hm0 : (caterpillarBondGraph a b (m' + 1)).hosoyaIndex = continuantNum a b m' :=
          ih (m' + 1) (by omega) (by omega) (fun k hk ↦ ha k (by omega))
        rw [hm0]
        change a (m' + 2) * continuantNum a b (m' + 1) + b (m' + 2) * continuantNum a b m' =
          continuantNum a b (m' + 2)
        rfl

/-- Deleting the root spine vertex `0` of `D_n(a_0, ..., a_{n-1}; b_1, ..., b_{n-1})` (`n ≥ 1`)
yields the denominator continuant `q_{n-1}`. -/
theorem hosoyaIndex_deleteVerts_head_caterpillarBondGraph (a b : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ k, k < n → 1 ≤ a k) :
    ((caterpillarBondGraph a b n).deleteVerts {.inl ⟨0, hn⟩}).hosoyaIndex =
      continuantDen a b (n - 1) := by
  rcases n with _ | _ | m
  · omega
  · have hdel : (caterpillarBondGraph a b 1).deleteVerts {.inl ⟨0, hn⟩} =
        Graph.noEdge (V(caterpillarBondGraph a b 1) \ {.inl ⟨0, hn⟩}) (CBEdge a b 1) := by
      apply Graph.ext
      · simp
      · intro e x y
        simp only [Graph.deleteVerts_isLink, Graph.noEdge_isLink, iff_false, not_and]
        intro hxy hx hy
        rcases e with ⟨i, k⟩ | ⟨i, _⟩
        · have hi : i = ⟨0, hn⟩ := Subsingleton.elim i ⟨0, hn⟩
          subst hi
          simp only [caterpillarBondGraph, isLink_graphOfEnds, cbEnds, Sym2.eq_iff] at hxy
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hx hy
        · exact Fin.elim0 i
    rw [hdel, Graph.hosoyaIndex_noEdge]
    rfl
  · let G := caterpillarBondGraph a b (m + 2)
    let v₀ : CBVert a (m + 2) := .inl ⟨0, hn⟩
    let G'' := G.deleteVerts {v₀}
    let L : Set (CBVert a (m + 2)) := {x | 1 ≤ cbSpineIdx x}
    have hLsub : L ⊆ V(G'') := by
      intro x hx
      simp only [G'', Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff, G,
        caterpillarBondGraph, vertexSet_graphOfEnds, mem_univ, true_and]
      rintro rfl
      simp [L, cbSpineIdx, v₀] at hx
    have hinside : ∀ e x y, G''.IsLink e x y → x ∈ L ∧ y ∈ L := by
      intro e x y hxy
      simp only [G'', Graph.deleteVerts_isLink, mem_singleton_iff, G, caterpillarBondGraph,
        isLink_graphOfEnds] at hxy
      rcases hxy with ⟨hlink, hxne, hyne⟩
      rcases e with ⟨i, k⟩ | ⟨i, j⟩
      · have hi : 1 ≤ i.val := by
          by_contra h0
          have hi0 : Sum.inl i = v₀ := congrArg Sum.inl (Fin.ext (show i.val = 0 by omega))
          rcases Sym2.eq_iff.mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hxne hi0
          · exact hyne hi0
        rcases Sym2.eq_iff.mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨hi, hi⟩
      · have hi : 1 ≤ i.val := by
          by_contra h0
          have hi0 : (Sum.inl ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : CBVert a (m + 2)) = v₀ :=
            congrArg Sum.inl (Fin.ext (show i.val = 0 by omega))
          rcases Sym2.eq_iff.mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hxne hi0
          · exact hyne hi0
        have hi2 : 1 ≤ i.val + 1 := by omega
        rcases Sym2.eq_iff.mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hi, hi2⟩
        · exact ⟨hi2, hi⟩
    rw [hosoyaIndex_induce_eq_of_no_outside_edges G'' L hLsub hinside]
    let vMap : CBVert (fun k ↦ a (k + 1)) (m + 1) → V(G''.induce L) := fun
      | .inl i => ⟨.inl ⟨i.val + 1, by omega⟩, by simp [L, cbSpineIdx]⟩
      | .inr ⟨i, k⟩ => ⟨.inr ⟨⟨i.val + 1, by omega⟩, k⟩, by simp [L, cbSpineIdx]⟩
    have hvBij : Function.Bijective vMap := by
      refine ⟨fun x y h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
      · have hval := congrArg Subtype.val h
        rcases x with i | ⟨i, k⟩ <;> rcases y with j | ⟨j, l⟩
        · simp only [vMap, Sum.inl.injEq, Fin.ext_iff] at hval
          exact congrArg Sum.inl (Fin.ext (by omega))
        · simp [vMap] at hval
        · simp [vMap] at hval
        · simp only [vMap, Sum.inr.injEq, Sigma.mk.inj_iff, Fin.ext_iff] at hval
          have hij : i = j := Fin.ext (by omega)
          subst hij
          have hkl : k = l := eq_of_heq hval.2
          subst hkl
          rfl
      · rcases x with i | ⟨i, k⟩
        · have hi : 1 ≤ i.val := hx
          exact ⟨.inl ⟨i.val - 1, by have := i.isLt; omega⟩,
            Subtype.ext (congrArg Sum.inl (Fin.ext (by simp; omega)))⟩
        · obtain ⟨iv, hil⟩ := i
          rcases iv with _ | iv'
          · simp [L, cbSpineIdx] at hx
          · exact ⟨.inr ⟨⟨iv', by omega⟩, k⟩, rfl⟩
    let eMap : CBEdge (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) (m + 1) → E(G''.induce L) := fun
      | .inl ⟨i, k⟩ => ⟨.inl ⟨⟨i.val + 1, by omega⟩, k⟩, by
          rw [Graph.edgeSet_induce]
          refine ⟨.inl ⟨i.val + 1, by omega⟩, .inr ⟨⟨i.val + 1, by omega⟩, k⟩, ?_,
            Nat.le_add_left 1 i.val, Nat.le_add_left 1 i.val⟩
          rw [Graph.deleteVerts_isLink]
          refine ⟨rfl, ?_, ?_⟩
          · intro h
            have h' : i.val + 1 = 0 := Fin.mk.inj (Sum.inl.inj h)
            omega
          · intro h
            exact nomatch h⟩
      | .inr ⟨i, j⟩ => ⟨.inr ⟨⟨i.val + 1, by omega⟩, j⟩, by
          rw [Graph.edgeSet_induce]
          refine ⟨.inl ⟨i.val + 1, by omega⟩, .inl ⟨i.val + 2, by omega⟩, ?_,
            Nat.le_add_left 1 i.val, by change 1 ≤ i.val + 2; omega⟩
          rw [Graph.deleteVerts_isLink]
          refine ⟨rfl, ?_, ?_⟩
          · intro h
            have h' : i.val + 1 = 0 := Fin.mk.inj (Sum.inl.inj h)
            omega
          · intro h
            have h' : i.val + 2 = 0 := Fin.mk.inj (Sum.inl.inj h)
            omega⟩
    have heBij : Function.Bijective eMap := by
      refine ⟨fun e₁ e₂ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
      · have hval := congrArg Subtype.val h
        rcases e₁ with ⟨i₁, k₁⟩ | ⟨i₁, j₁⟩ <;> rcases e₂ with ⟨i₂, k₂⟩ | ⟨i₂, j₂⟩
        · simp only [eMap, Sum.inl.injEq, Sigma.mk.inj_iff, Fin.ext_iff] at hval
          have hi : i₁ = i₂ := Fin.ext (by omega)
          subst hi
          cases eq_of_heq hval.2
          rfl
        · simp [eMap] at hval
        · simp [eMap] at hval
        · simp only [eMap, Sum.inr.injEq, Sigma.mk.inj_iff, Fin.ext_iff] at hval
          have hi : i₁ = i₂ := Fin.ext (by omega)
          subst hi
          cases eq_of_heq hval.2
          rfl
      · rw [Graph.edgeSet_induce] at he
        rcases he with ⟨x, y, hxy, hxL, hyL⟩
        simp only [G'', Graph.deleteVerts_isLink, G, caterpillarBondGraph,
          isLink_graphOfEnds] at hxy
        rcases e with ⟨i, k⟩ | ⟨i, j⟩
        · obtain ⟨iv, hil⟩ := i
          have hi : 1 ≤ iv := by
            rcases Sym2.eq_iff.mp hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hxL
          rcases iv with _ | iv'
          · omega
          · exact ⟨.inl ⟨⟨iv', by omega⟩, k⟩, rfl⟩
        · obtain ⟨iv, hil⟩ := i
          have hi : 1 ≤ iv := by
            rcases Sym2.eq_iff.mp hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hxL
            · exact hyL
          rcases iv with _ | iv'
          · omega
          · exact ⟨.inr ⟨⟨iv', by omega⟩, j⟩, rfl⟩
    have hEq : (G''.induce L).hosoyaIndex =
        (caterpillarBondGraph (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) (m + 1)).hosoyaIndex := by
      refine hosoyaIndex_eq_of_bijective (G''.induce L)
        (cbEnds (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) (m + 1))
        vMap hvBij eMap heBij fun e x y ↦ ?_
      rw [Graph.induce_isLink, Graph.deleteVerts_isLink]
      have hxmem : (vMap x).1 ∈ L := (vMap x).2
      have hymem : (vMap y).1 ∈ L := (vMap y).2
      have hxG'' : (vMap x).1 ∈ V(G) \ {v₀} := by
        simpa only [G'', Graph.vertexSet_deleteVerts] using hLsub hxmem
      have hyG'' : (vMap y).1 ∈ V(G) \ {v₀} := by
        simpa only [G'', Graph.vertexSet_deleteVerts] using hLsub hymem
      have hxnot : (vMap x).1 ∉ ({v₀} : Set (CBVert a (m + 2))) := hxG''.2
      have hynot : (vMap y).1 ∉ ({v₀} : Set (CBVert a (m + 2))) := hyG''.2
      simp only [hxmem, hymem, hxnot, hynot, not_false_eq_true, and_true]
      rcases e with ⟨i, k⟩ | ⟨i, j⟩ <;>
        rcases x with ix | ⟨ix, kx⟩ <;> rcases y with iy | ⟨iy, ky⟩ <;>
        simp only [G, caterpillarBondGraph, isLink_graphOfEnds, vMap, eMap, cbEnds, Sym2.eq_iff,
          Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, Fin.ext_iff, Nat.add_right_cancel_iff,
          reduceCtorEq, and_false, false_and, or_self]
    rw [hEq, hosoyaIndex_caterpillarBondGraph (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1))
      (by omega) (fun k hk ↦ ha (k + 1) (by omega))]
    simpa using (continuantDen_succ_eq_shift a b m).symm

end CaterpillarBond

/-! ### Simple-Graph Caterpillars, Paths, and Coprimality (`\eqref{caterpillar-cf}`) -/

section SimpleGraphBridges

/-- When `b = 1`, `caterpillarBondGraph a (fun _ ↦ 1) n` is isomorphic to the multigraph
associated with `SimpleGraph.caterpillarGraph (fun i : Fin n ↦ a i.val - 1)`. -/
noncomputable def caterpillarBondGraphOneIsoSimple (a : ℕ → ℕ) (n : ℕ) :
    (caterpillarBondGraph a (fun _ ↦ 1) n).Iso
      (Graph.ofSimpleGraph (SimpleGraph.caterpillarGraph (fun i : Fin n ↦ a i.val - 1))) := by
  let G := Graph.ofSimpleGraph (SimpleGraph.caterpillarGraph (fun i : Fin n ↦ a i.val - 1))
  let vMap : CBVert a n → V(G) := fun x ↦ ⟨x, trivial⟩
  have hvBij : Function.Bijective vMap := ⟨fun _ _ h ↦ Subtype.mk.inj h, fun ⟨x, _⟩ ↦ ⟨x, rfl⟩⟩
  let eMap : CBEdge a (fun _ ↦ 1) n → E(G) := fun
    | .inl ⟨i, k⟩ => ⟨s(.inl i, .inr ⟨i, k⟩), by simp [G]⟩
    | .inr ⟨i, _⟩ => ⟨s(.inl ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩, .inl ⟨i.val + 1, by omega⟩), by
        simp [G, SimpleGraph.pathGraph_adj]⟩
  have heBij : Function.Bijective eMap := by
    refine ⟨fun e₁ e₂ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · rcases e₁ with ⟨i₁, k₁⟩ | ⟨i₁, j₁⟩ <;> rcases e₂ with ⟨i₂, k₂⟩ | ⟨i₂, j₂⟩
      · simp only [eMap, Subtype.mk.injEq, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, Sigma.mk.inj_iff, and_false, or_false] at h
        have hi : i₁ = i₂ := h.1
        subst hi
        cases eq_of_heq h.2.2
        rfl
      · simp [eMap] at h
      · simp [eMap] at h
      · simp only [eMap, Subtype.mk.injEq, Sym2.eq_iff, Sum.inl.injEq, Fin.ext_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
        · have hi : i₁ = i₂ := Fin.ext h1
          subst hi
          exact congrArg Sum.inr (congrArg (Sigma.mk i₁) (Subsingleton.elim j₁ j₂))
        · exfalso; omega
    · induction e using Sym2.ind with
      | _ u v =>
        simp only [G, Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet] at he
        rcases u with iu | ⟨iu, ku⟩ <;> rcases v with iv | ⟨iv, kv⟩
        · simp only [SimpleGraph.caterpillarGraph_adj_inl_inl, SimpleGraph.pathGraph_adj] at he
          rcases he with hlt | hgt
          · refine ⟨.inr ⟨⟨iu.val, by have := iv.isLt; omega⟩, 0⟩, Subtype.ext ?_⟩
            simp [eMap, hlt]
          · refine ⟨.inr ⟨⟨iv.val, by have := iu.isLt; omega⟩, 0⟩, Subtype.ext ?_⟩
            simp [eMap, hgt, Sym2.eq_swap]
        · simp only [SimpleGraph.caterpillarGraph_adj_inl_inr] at he
          subst he
          exact ⟨.inl ⟨iu, kv⟩, rfl⟩
        · simp only [SimpleGraph.caterpillarGraph_adj_inr_inl] at he
          subst he
          exact ⟨.inl ⟨iu, ku⟩, Subtype.ext (by simp [eMap, Sym2.eq_swap])⟩
        · simp at he
  refine isoGraphOfEndsOfBijective G (cbEnds a (fun _ ↦ 1) n) vMap hvBij eMap heBij
    fun e x y ↦ ?_
  rcases e with ⟨i, k⟩ | ⟨i, _⟩
  · simp [G, Graph.ofSimpleGraph_isLink, vMap, eMap, cbEnds]
  · simp [G, Graph.ofSimpleGraph_isLink, vMap, eMap, cbEnds, SimpleGraph.pathGraph_adj]

/-- For `n ≥ 1` and `1 ≤ a k` (`k < n`), the Hosoya index of
`SimpleGraph.caterpillarGraph (fun i : Fin n ↦ a i.val - 1)` equals `continuantNum a 1 (n - 1)`. -/
theorem hosoyaIndex_caterpillarGraph_eq_continuantNum (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ k, k < n → 1 ≤ a k) :
    (SimpleGraph.caterpillarGraph (fun i : Fin n ↦ a i.val - 1)).hosoyaIndex =
      continuantNum a (fun _ ↦ 1) (n - 1) := by
  rw [← Graph.ofSimpleGraph_hosoyaIndex,
    ← (caterpillarBondGraphOneIsoSimple a n).hosoyaIndex_eq,
    hosoyaIndex_caterpillarBondGraph a (fun _ ↦ 1) hn ha]

/-- Determinant identity `(p_{k+1} * q_k - p_k * q_{k+1}) = (-1)^k` for simple continued
fractions (`b = 1`). -/
theorem continuant_det_simple (a : ℕ → ℕ) (k : ℕ) :
    ((continuantNum a (fun _ ↦ 1) (k + 1) : ℕ) : ℤ) * (continuantDen a (fun _ ↦ 1) k : ℕ) -
      ((continuantNum a (fun _ ↦ 1) k : ℕ) : ℤ) * (continuantDen a (fun _ ↦ 1) (k + 1) : ℕ) =
        (-1 : ℤ) ^ k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hnum : ((continuantNum a (fun _ ↦ 1) (k + 2) : ℕ) : ℤ) =
        (a (k + 2) : ℤ) * (continuantNum a (fun _ ↦ 1) (k + 1) : ℕ) +
          (continuantNum a (fun _ ↦ 1) k : ℕ) := by
      simp [continuantNum_succ_succ]
    have hden : ((continuantDen a (fun _ ↦ 1) (k + 2) : ℕ) : ℤ) =
        (a (k + 2) : ℤ) * (continuantDen a (fun _ ↦ 1) (k + 1) : ℕ) +
          (continuantDen a (fun _ ↦ 1) k : ℕ) := by
      simp [continuantDen_succ_succ]
    rw [hnum, hden, pow_succ]
    linear_combination -ih

/-- Numerator and denominator continuants of a simple continued fraction (`b = 1`) are coprime. -/
theorem coprime_continuantNum_continuantDen_one (a : ℕ → ℕ) (k : ℕ) :
    Nat.Coprime (continuantNum a (fun _ ↦ 1) k) (continuantDen a (fun _ ↦ 1) k) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let d := Nat.gcd (continuantNum a (fun _ ↦ 1) (m + 1)) (continuantDen a (fun _ ↦ 1) (m + 1))
    have hd1 : d ∣ continuantNum a (fun _ ↦ 1) (m + 1) := Nat.gcd_dvd_left _ _
    have hd2 : d ∣ continuantDen a (fun _ ↦ 1) (m + 1) := Nat.gcd_dvd_right _ _
    have hdZ : (d : ℤ) ∣ (-1 : ℤ) ^ m := by
      rw [← continuant_det_simple a m]
      exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd1) _)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd2) _)
    have hd_one : (d : ℤ) ∣ 1 := by
      have hp : (-1 : ℤ) ^ m = 1 ∨ (-1 : ℤ) ^ m = -1 := neg_one_pow_eq_or ℤ m
      rcases hp with h | h <;> rw [h] at hdZ
      · exact hdZ
      · exact Int.dvd_neg.mp hdZ
    have : d = 1 := Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hd_one)
    exact hne this

/-- Continuants with all coefficients equal to `1` compute shifted Fibonacci numbers:
`continuantNum 1 1 k = Nat.fib (k + 2)`. -/
theorem continuantNum_one_one (k : ℕ) :
    continuantNum (fun _ ↦ 1) (fun _ ↦ 1) k = Nat.fib (k + 2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · simp [Nat.fib_two]
    · rw [continuantNum_one]
      change 1 * 1 + 1 = Nat.fib (1 + 2)
      rw [Nat.fib_add_two, Nat.fib_one, Nat.fib_two]
    · rw [continuantNum_succ_succ, ih (m + 1) (by omega), ih m (by omega), one_mul, one_mul]
      have hfib : Nat.fib (m + 2 + 2) = Nat.fib (m + 2) + Nat.fib (m + 3) :=
        Nat.fib_add_two
      rw [hfib, add_comm]

/-- For every `n : ℕ`, the Hosoya index of the `n`-vertex path graph `SimpleGraph.pathGraph n`
equals the shifted Fibonacci number `Nat.fib (n + 1)`. -/
theorem hosoyaIndex_pathGraph (n : ℕ) :
    (SimpleGraph.pathGraph n).hosoyaIndex = Nat.fib (n + 1) := by
  rcases n with _ | m
  · have hbot : Graph.ofSimpleGraph (SimpleGraph.pathGraph 0) = Graph.noEdge Set.univ _ := by
      apply Graph.ext
      · rfl
      · intro e x _; exact Fin.elim0 x
    rw [← Graph.ofSimpleGraph_hosoyaIndex, hbot, Graph.hosoyaIndex_noEdge]
    rfl
  · let iso : SimpleGraph.caterpillarGraph (fun _ : Fin (m + 1) ↦ 0) ≃g
        SimpleGraph.pathGraph (m + 1) :=
      { toFun := fun x ↦ match x with | .inl i => i | .inr ⟨_, k⟩ => Fin.elim0 k
        invFun := fun i ↦ .inl i
        left_inv := fun | .inl _ => rfl | .inr ⟨_, k⟩ => Fin.elim0 k
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by
          rintro (a | ⟨_, k⟩) (b | ⟨_, k⟩)
          · simp
          · exact Fin.elim0 k
          · exact Fin.elim0 k
          · exact Fin.elim0 k }
    rw [← iso.hosoyaIndex_eq,
      hosoyaIndex_caterpillarGraph_eq_continuantNum (fun _ ↦ 1) (by omega) (fun _ _ ↦ le_rfl),
      continuantNum_one_one]
    simp

end SimpleGraphBridges

end Papers.arxiv_2105_08277
