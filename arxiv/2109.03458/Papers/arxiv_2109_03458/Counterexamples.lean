module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khyodeno Mozhui, K. V. Krishna, "On the
   Representation Number of Bipartite Graphs", arXiv:2109.03458 (v1),
   https://arxiv.org/abs/2109.03458. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WordRepresentable.Comparability
public import Papers.arxiv_2109_03458.Algorithm
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Counterexamples for Isolated-Vertex Insertion, Unrefined Relabeling, and Upper Bounds

Explicit Lean counterexamples on canonical graph and poset carriers satisfying all standing
assumptions of `main.tex` (`arXiv:2109.03458v1`), documenting the
four compiled-source discrepancies:

1. **Isolated-vertex insertion for $k = 1$** (`isolatedCounterexampleGraph` on `Fin 3`, $K_2 \sqcup
   K_1$): for $k = 1$ (odd), inserting $u = [2]$ into the $1$-permutation word $w_1 = [0, 1]$ of
   $H = G[\{0, 1\}] \cong K_2$ yields $[0, 1, 2]$, in which $0$ and $2$ alternate even though $2$ is
   isolated; moreover $\mathcal{R}^p(H) = 1 \ne 2 = \mathcal{R}^p(G)$.
2. **Arbitrary neighborhood ordering in the relabeling algorithm** (`pathFiveGraph` on
   `Fin 2 ⊕ Fin 3`, the five-vertex path $P_5$): starting from $c_1 = \mathrm{inl}\,0$, every
   intermediate set $A_1, A_2, A$ is a singleton, uniquely determining `pathFiveBadEquiv`; the
   resulting two-permutation word `pathFiveBadWord` makes the non-adjacent vertices
   $\mathrm{inr}\,1$ and $\mathrm{inr}\,2$ alternate, whereas the degree-ordered `relabelingWord`
   from `Algorithm.lean` represents $P_5$.
3. **Upper bounds when $m = 1$** (`starGraph` on `Fin 1 ⊕ Fin 2`, $K_{1, 2}$, and `starPoset`):
   $K_{1, 2}$ is connected and bipartite with $|V_1| = 1 \le 2 = |V_2|$ and no isolated vertices,
   yet $\mathcal{R}^p(K_{1, 2}) = \mathcal{R}(K_{1, 2}) = \dim(P_{K_{1, 2}}) = 2 > 1 = m$.
4. **Universal-vertex bound when $k = m$** (`kTwoTwoGraph` on `Fin 2 ⊕ Fin 2`, $K_{2, 2}$):
   $K_{2, 2}$ is connected and bipartite with $|V_1| = 2 \le 2 = |V_2|$, no isolated vertices, and
   all $k = 2$ vertices of $V_1$ adjacent to all of $V_2$, yet
   $\mathcal{R}^p(K_{2, 2}) = 2 > 1 = m - k + 1$.

## Main declarations

- **Counterexample 1 ($k = 1$ isolated-vertex insertion)**: `isolatedCounterexampleGraph`,
  `isolatedCounterexampleGraph_adj`, `isolatedCounterexampleGraph_card`,
  `isolatedCounterexampleGraph_isIsolated`, `isolatedCounterexampleGraph_induce_eq_top`,
  `isolatedCounterexampleGraph_induce_isPermKRepresentable_one`,
  `isolatedCounterexampleGraph_induce_permRepNum`, `isolatedCounterexampleSubWord`,
  `isolatedCounterexampleSubWord_isPermWord`, `isolatedCounterexampleSubWord_represents`,
  `isolatedCounterexample_odd_word_eq`, `isolatedCounterexample_insertIsolatedPerms_eq`,
  `isolatedCounterexample_not_wordRepresents`,
  `isolatedCounterexample_not_wordRepresents_insertIsolatedPerms`,
  `isolatedCounterexampleGraph_not_isPermKRepresentable_one`,
  `isolatedCounterexampleGraph_isPermKRepresentable_two`,
  `isolatedCounterexampleGraph_permRepNum`, `isolatedCounterexampleGraph_permRepNum_ne_induce`.
- **Counterexample 2 (unrefined relabeling on $P_5$)**: `pathFiveGraph`,
  `pathFiveGraph_adj_inl_inr`, `pathFiveGraph_adj_inr_inl`, `pathFiveGraph_adj_inl_inl`,
  `pathFiveGraph_adj_inr_inr`, `pathFiveV₁`, `pathFiveV₂`, `pathFiveV₁_card`, `pathFiveV₂_card`,
  `pathFiveV₁_card_le_pathFiveV₂_card`, `disjoint_pathFiveV₁_pathFiveV₂`,
  `pathFiveV₁_union_pathFiveV₂`, `pathFiveGraph_isBipartiteWith`, `pathFiveGraph_not_isIsolated`,
  `pathFiveBadEquiv`, `pathFive_sdiff_neighbor_inl_zero`, `pathFive_sdiff_neighbor_inl_one`,
  `pathFive_remaining_singleton`, `pathFiveBadPerms`, `pathFiveBadPerms_eq`, `pathFiveBadWord`,
  `pathFiveBadWord_eq_flatten_stepSixPerms`, `pathFiveBadPerms_isPermWord`,
  `pathFiveGraph_not_adj_inr_one_inr_two`, `pathFiveBadWord_alternatesIn_inr_one_inr_two`,
  `pathFiveGraph_not_wordRepresents_badWord`, `pathFiveGraph_relabelingWord_represents`.
- **Counterexample 3 ($m = 1$ upper bounds on $K_{1, 2}$)**: `starGraph`, `starV₁`, `starV₂`,
  `starV₁_card`, `starV₂_card`, `starV₁_card_le_starV₂_card`, `starGraph_isBipartiteWith`,
  `starGraph_not_isIsolated`, `starGraph_isPermKRepresentable_two`,
  `starGraph_not_isPermKRepresentable_one`, `starGraph_not_isKWordRepresentable_one`,
  `starGraph_permRepNum`, `starGraph_repNum`, `starGraph_permRepNum_violates_ub`,
  `starGraph_repNum_violates_ub`, `starPosetLe`, `starPoset`, `starPoset_lt_inl_inr`,
  `comparabilityGraph_starPoset`, `posetDim_starPoset`, `starPoset_dim_violates_ub`.
- **Counterexample 4 ($k = m$ universal-vertex bound on $K_{2, 2}$)**: `kTwoTwoGraph`,
  `kTwoTwoV₁`, `kTwoTwoV₂`, `kTwoTwoV₁_card`, `kTwoTwoV₂_card`,
  `kTwoTwoV₁_card_le_kTwoTwoV₂_card`, `kTwoTwoGraph_isBipartiteWith`,
  `kTwoTwoGraph_not_isIsolated`, `kTwoTwoGraph_universal_filter`,
  `kTwoTwoGraph_universal_card`, `kTwoTwoGraph_claimed_bound_eq_one`,
  `kTwoTwoGraph_isPermKRepresentable_two`, `kTwoTwoGraph_not_isPermKRepresentable_one`,
  `kTwoTwoGraph_permRepNum`, `kTwoTwoGraph_violates_universal_bound`.

## Source correspondence

`main.tex` (`arXiv:2109.03458v1`):
- Section 3, Remark 3 (lines 109–117): `isolatedCounterexampleGraph` and
  its associated lemmas.
- Section 3.1, Step 5(b)–(c) and Section 3.2, Theorem 1 (lines 144–157, 295–329):
  `pathFiveGraph`, `pathFiveBadEquiv`, `pathFiveBadWord`, and their associated lemmas.
- Section 3.3, Corollary 1 and Corollary 2 (lines 338–346): `starGraph`, `starPoset`,
  and their associated lemmas.
- Section 3.3, Corollary 3 (lines 351–353): `kTwoTwoGraph` and its associated lemmas.

## Formalization Notes

1. Remark 3 (`arXiv:2109.03458v1`, lines 109–117) states that inserting
   isolated vertices preserves $\mathcal{R}^p(G)$ and gives $w = w_1 u$ for $k = 1$; this fails
   when $k = 1$ and the isolated set is nonempty (`isolatedCounterexampleGraph`).
2. Step 5(b)–(c) and Theorem 1 (`arXiv:2109.03458v1`, lines 144–157, 295–329) permit
   arbitrary ordering of each $A_i$ and the remaining set $A$, which fails on $P_5$
   (`pathFiveGraph` with `pathFiveBadEquiv`).
3. Corollary 1 and Corollary 2 (`arXiv:2109.03458v1`, lines 338–346) state
   $\mathcal{R}^p(G) \le m$, $\mathcal{R}(G) \le m$, and $\dim(P) \le m$ for all bipartite graphs
   with $|V_1| = m \le |V_2|$; this fails for $m = 1$ on $K_{1, 2}$ (`starGraph`, `starPoset`).
4. Corollary 3 (`arXiv:2109.03458v1`, lines 351–353) states $\mathcal{R}^p(G) \le m - k + 1$
   without requiring $k < m$; this fails when $k = m$ on $K_{2, 2}$ (`kTwoTwoGraph`).
-/

public section

namespace Papers.arxiv_2109_03458

/-! ### 1. Isolated-Vertex Insertion for $k = 1$ ($K_2 \sqcup K_1$) -/

section IsolatedVertexCounterexample

/-- Three-vertex graph $K_2 \sqcup K_1$ on `Fin 3` with single edge `0 ~ 1` and isolated vertex `2`.
-/
@[expose] def isolatedCounterexampleGraph : SimpleGraph (Fin 3) where
  Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
  symm.symm _ _ h := h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)
  loopless.irrefl x h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;> exact absurd h2 (by decide)

/-- Adjacency characterization for `isolatedCounterexampleGraph`. -/
@[simp, grind =]
theorem isolatedCounterexampleGraph_adj (x y : Fin 3) :
    isolatedCounterexampleGraph.Adj x y ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) :=
  Iff.rfl

/-- Decidable adjacency instance for `isolatedCounterexampleGraph`. -/
instance instDecidableRelIsolatedCounterexampleGraphAdj :
    DecidableRel isolatedCounterexampleGraph.Adj :=
  fun x y ↦ inferInstanceAs (Decidable ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)))

/-- The vertex type `Fin 3` of `isolatedCounterexampleGraph` has at least `3` vertices. -/
theorem isolatedCounterexampleGraph_card : 3 ≤ Fintype.card (Fin 3) := by
  simp

/-- Vertex `2` is isolated in `isolatedCounterexampleGraph`. -/
theorem isolatedCounterexampleGraph_isIsolated :
    ∀ v ∈ ({2} : Set (Fin 3)), isolatedCounterexampleGraph.IsIsolated v := by
  rintro v rfl w hw
  fin_cases w <;> simp at hw

/-- Deleting the isolated vertex `2` from `isolatedCounterexampleGraph` leaves the complete graph
`⊤` on the remaining two vertices. -/
theorem isolatedCounterexampleGraph_induce_eq_top :
    isolatedCounterexampleGraph.induce ({2} : Set (Fin 3))ᶜ = ⊤ := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq,
    isolatedCounterexampleGraph_adj]
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx hy
  fin_cases x <;> fin_cases y <;> simp_all

/-- The induced subgraph of `isolatedCounterexampleGraph` on `{2}ᶜ` is permutation
`1`-representable. -/
theorem isolatedCounterexampleGraph_induce_isPermKRepresentable_one :
    (isolatedCounterexampleGraph.induce ({2} : Set (Fin 3))ᶜ).IsPermKRepresentable 1 := by
  rw [isolatedCounterexampleGraph_induce_eq_top]
  exact SimpleGraph.isPermKRepresentable_top_one

/-- The induced subgraph of `isolatedCounterexampleGraph` on `{2}ᶜ` has permutation representation
number `1`. -/
theorem isolatedCounterexampleGraph_induce_permRepNum :
    (isolatedCounterexampleGraph.induce ({2} : Set (Fin 3))ᶜ).permRepNum = 1 := by
  rw [isolatedCounterexampleGraph_induce_eq_top]
  exact SimpleGraph.permRepNum_top

/-- The single-block permutation word `[0, 1]` over `{2}ᶜ : Set (Fin 3)`. -/
@[expose] def isolatedCounterexampleSubWord : List {v : Fin 3 // v ∉ ({2} : Set (Fin 3))} :=
  [⟨0, by decide⟩, ⟨1, by decide⟩]

/-- `isolatedCounterexampleSubWord` is a permutation word over `{2}ᶜ`. -/
theorem isolatedCounterexampleSubWord_isPermWord :
    isolatedCounterexampleSubWord.IsPermWord := by
  rw [List.isPermWord_iff]
  refine ⟨by decide, fun ⟨v, hv⟩ ↦ ?_⟩
  simp only [Set.mem_singleton_iff] at hv
  fin_cases v <;> simp_all [isolatedCounterexampleSubWord]

/-- `isolatedCounterexampleSubWord` represents the induced subgraph of
`isolatedCounterexampleGraph` on `{2}ᶜ`. -/
theorem isolatedCounterexampleSubWord_represents :
    (isolatedCounterexampleGraph.induce ({2} : Set (Fin 3))ᶜ).WordRepresents
      isolatedCounterexampleSubWord := by
  rw [isolatedCounterexampleGraph_induce_eq_top, SimpleGraph.wordRepresents_iff ⊤]
  refine ⟨isolatedCounterexampleSubWord_isPermWord.2, fun a b hab ↦ ?_⟩
  rw [SimpleGraph.top_adj]
  exact ⟨fun _ ↦ isolatedCounterexampleSubWord_isPermWord.alternatesIn hab, fun _ ↦ hab⟩

/-- Appending the isolated vertex list `[2]` to the embedded word `[0, 1]` yields `[0, 1, 2]`. -/
theorem isolatedCounterexample_odd_word_eq :
    isolatedCounterexampleSubWord.map Subtype.val ++ [2] = [0, 1, 2] :=
  rfl

/-- Applying `insertIsolatedPerms` with $k = 1$ and $u = [2]$ to `isolatedCounterexampleSubWord`
yields `[0, 1, 2]`. -/
theorem isolatedCounterexample_insertIsolatedPerms_eq :
    (List.ofFn (insertIsolatedPerms [2] (fun _ : Fin 1 ↦ isolatedCounterexampleSubWord))).flatten =
      [0, 1, 2] :=
  rfl

/-- The word `[0, 1, 2]` does not represent `isolatedCounterexampleGraph`, because `0` and `2`
alternate in `[0, 1, 2]` while `2` is isolated. -/
theorem isolatedCounterexample_not_wordRepresents :
    ¬ isolatedCounterexampleGraph.WordRepresents [0, 1, 2] := by
  intro hrep
  have halt : ([0, 1, 2] : List (Fin 3)).AlternatesIn 0 2 := by
    rw [List.alternatesIn_iff_filter]
    decide
  have hadj : isolatedCounterexampleGraph.Adj 0 2 :=
    (((SimpleGraph.wordRepresents_iff isolatedCounterexampleGraph).mp hrep).2
      0 2 (by decide)).mpr halt
  simp at hadj

/-- The `1`-block word produced by `insertIsolatedPerms` for $k = 1$ does not represent
`isolatedCounterexampleGraph`. -/
theorem isolatedCounterexample_not_wordRepresents_insertIsolatedPerms :
    ¬ isolatedCounterexampleGraph.WordRepresents
      (List.ofFn
        (insertIsolatedPerms [2] (fun _ : Fin 1 ↦ isolatedCounterexampleSubWord))).flatten := by
  rw [isolatedCounterexample_insertIsolatedPerms_eq]
  exact isolatedCounterexample_not_wordRepresents

/-- `isolatedCounterexampleGraph` is not permutation `1`-representable. -/
theorem isolatedCounterexampleGraph_not_isPermKRepresentable_one :
    ¬ isolatedCounterexampleGraph.IsPermKRepresentable 1 := by
  intro h1
  have htop : isolatedCounterexampleGraph = ⊤ :=
    (SimpleGraph.isPermKRepresentable_one_iff_eq_top isolatedCounterexampleGraph).mp h1
  have hadj : isolatedCounterexampleGraph.Adj 0 2 := by
    rw [htop, SimpleGraph.top_adj]
    decide
  simp at hadj

/-- `isolatedCounterexampleGraph` is permutation `2`-representable, witnessed by `[0, 1, 2]`
followed by `[2, 0, 1]`. -/
theorem isolatedCounterexampleGraph_isPermKRepresentable_two :
    isolatedCounterexampleGraph.IsPermKRepresentable 2 := by
  let ws : Fin 2 → List (Fin 3)
    | ⟨0, _⟩ => [0, 1, 2]
    | ⟨1, _⟩ => [2, 0, 1]
    | ⟨n + 2, h⟩ => absurd h (by omega)
  have hflat : (List.ofFn ws).flatten = [0, 1, 2, 2, 0, 1] := by
    simp [ws, List.ofFn_succ]
  refine ⟨by omega, ws, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> rw [List.isPermWord_iff] <;> decide
  · rw [hflat, SimpleGraph.wordRepresents_iff isolatedCounterexampleGraph]
    refine ⟨fun v ↦ by fin_cases v <;> decide, fun a b hab ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

/-- The permutation representation number of `isolatedCounterexampleGraph` is `2`. -/
theorem isolatedCounterexampleGraph_permRepNum :
    isolatedCounterexampleGraph.permRepNum = 2 := by
  have h2 : isolatedCounterexampleGraph.IsPermKRepresentable 2 :=
    isolatedCounterexampleGraph_isPermKRepresentable_two
  have hperm : isolatedCounterexampleGraph.IsPermRepresentable := ⟨2, h2⟩
  have hle : isolatedCounterexampleGraph.permRepNum ≤ 2 := hperm.permRepNum_le_iff.mpr h2
  have hge : 1 ≤ isolatedCounterexampleGraph.permRepNum := hperm.one_le_permRepNum
  have hne1 : isolatedCounterexampleGraph.permRepNum ≠ 1 := fun h1 ↦
    isolatedCounterexampleGraph_not_isPermKRepresentable_one (hperm.permRepNum_le_iff.mp h1.le)
  omega

/-- Deleting the isolated vertex `2` changes the permutation representation number from `2` to
`1`. -/
theorem isolatedCounterexampleGraph_permRepNum_ne_induce :
    isolatedCounterexampleGraph.permRepNum ≠
      (isolatedCounterexampleGraph.induce ({2} : Set (Fin 3))ᶜ).permRepNum := by
  rw [isolatedCounterexampleGraph_permRepNum, isolatedCounterexampleGraph_induce_permRepNum]
  decide

end IsolatedVertexCounterexample

/-! ### 2. Unrefined Relabeling on the Five-Vertex Path $P_5$ -/

section PathFiveCounterexample

/-- The five-vertex path graph $P_5$ on `Fin 2 ⊕ Fin 3` with edges forming the path
`inr 0 - inl 1 - inr 1 - inl 0 - inr 2`. -/
@[expose] def pathFiveGraph : SimpleGraph (Fin 2 ⊕ Fin 3) where
  Adj
    | .inl i, .inr j => (i = 0 ∧ j ≠ 0) ∨ (i = 1 ∧ j ≠ 2)
    | .inr j, .inl i => (i = 0 ∧ j ≠ 0) ∨ (i = 1 ∧ j ≠ 2)
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm.symm u v h := by
    cases u <;> cases v <;> exact h
  loopless.irrefl u h := by
    cases u <;> exact h

/-- Adjacency characterization for `pathFiveGraph` between `Sum.inl` and `Sum.inr`. -/
@[simp, grind =]
theorem pathFiveGraph_adj_inl_inr (i : Fin 2) (j : Fin 3) :
    pathFiveGraph.Adj (Sum.inl i) (Sum.inr j) ↔ (i = 0 ∧ j ≠ 0) ∨ (i = 1 ∧ j ≠ 2) :=
  Iff.rfl

/-- Adjacency characterization for `pathFiveGraph` between `Sum.inr` and `Sum.inl`. -/
@[simp, grind =]
theorem pathFiveGraph_adj_inr_inl (j : Fin 3) (i : Fin 2) :
    pathFiveGraph.Adj (Sum.inr j) (Sum.inl i) ↔ (i = 0 ∧ j ≠ 0) ∨ (i = 1 ∧ j ≠ 2) :=
  Iff.rfl

/-- Left-part vertices of `pathFiveGraph` are pairwise non-adjacent. -/
@[simp, grind =]
theorem pathFiveGraph_adj_inl_inl (i₁ i₂ : Fin 2) :
    pathFiveGraph.Adj (Sum.inl i₁) (Sum.inl i₂) ↔ False :=
  Iff.rfl

/-- Right-part vertices of `pathFiveGraph` are pairwise non-adjacent. -/
@[simp, grind =]
theorem pathFiveGraph_adj_inr_inr (j₁ j₂ : Fin 3) :
    pathFiveGraph.Adj (Sum.inr j₁) (Sum.inr j₂) ↔ False :=
  Iff.rfl

/-- Decidable adjacency instance for `pathFiveGraph`. -/
instance instDecidableRelPathFiveGraphAdj : DecidableRel pathFiveGraph.Adj
  | .inl i, .inr j => inferInstanceAs (Decidable ((i = 0 ∧ j ≠ 0) ∨ (i = 1 ∧ j ≠ 2)))
  | .inr j, .inl i => inferInstanceAs (Decidable ((i = 0 ∧ j ≠ 0) ∨ (i = 1 ∧ j ≠ 2)))
  | .inl _, .inl _ => isFalse id
  | .inr _, .inr _ => isFalse id

/-- Left part $V_1 = \{\mathrm{inl}\,0, \mathrm{inl}\,1\}$ of `pathFiveGraph`. -/
@[expose] def pathFiveV₁ : Finset (Fin 2 ⊕ Fin 3) := {Sum.inl 0, Sum.inl 1}

/-- Right part $V_2 = \{\mathrm{inr}\,0, \mathrm{inr}\,1, \mathrm{inr}\,2\}$ of `pathFiveGraph`. -/
@[expose] def pathFiveV₂ : Finset (Fin 2 ⊕ Fin 3) := {Sum.inr 0, Sum.inr 1, Sum.inr 2}

/-- Cardinality $|V_1| = 2$ of the left part of `pathFiveGraph`. -/
theorem pathFiveV₁_card : pathFiveV₁.card = 2 := by
  decide

/-- Cardinality $|V_2| = 3$ of the right part of `pathFiveGraph`. -/
theorem pathFiveV₂_card : pathFiveV₂.card = 3 := by
  decide

/-- The bipartition of `pathFiveGraph` satisfies $|V_1| \le |V_2|$. -/
theorem pathFiveV₁_card_le_pathFiveV₂_card : pathFiveV₁.card ≤ pathFiveV₂.card := by
  decide

/-- The parts `pathFiveV₁` and `pathFiveV₂` are disjoint. -/
theorem disjoint_pathFiveV₁_pathFiveV₂ : Disjoint pathFiveV₁ pathFiveV₂ := by
  decide

/-- The parts `pathFiveV₁` and `pathFiveV₂` cover `Finset.univ`. -/
theorem pathFiveV₁_union_pathFiveV₂ : pathFiveV₁ ∪ pathFiveV₂ = Finset.univ := by
  decide

/-- `pathFiveGraph` is bipartite with bipartition `(pathFiveV₁, pathFiveV₂)`. -/
theorem pathFiveGraph_isBipartiteWith :
    pathFiveGraph.IsBipartiteWith
      (pathFiveV₁ : Set (Fin 2 ⊕ Fin 3)) (pathFiveV₂ : Set (Fin 2 ⊕ Fin 3)) := by
  refine ⟨Finset.disjoint_coe.mpr disjoint_pathFiveV₁_pathFiveV₂, ?_⟩
  rintro (i | j) (i' | j') h
  · exact False.elim h
  · exact Or.inl ⟨by fin_cases i <;> decide, by fin_cases j' <;> decide⟩
  · exact Or.inr ⟨by fin_cases j <;> decide, by fin_cases i' <;> decide⟩
  · exact False.elim h

/-- `pathFiveGraph` has no isolated vertices. -/
theorem pathFiveGraph_not_isIsolated : ∀ v, ¬ pathFiveGraph.IsIsolated v := by
  rintro (i | j)
  · fin_cases i
    · exact SimpleGraph.exists_adj_iff_not_isIsolated.mp ⟨Sum.inr 1, by simp⟩
    · exact SimpleGraph.exists_adj_iff_not_isIsolated.mp ⟨Sum.inr 0, by simp⟩
  · fin_cases j
    · exact SimpleGraph.exists_adj_iff_not_isIsolated.mp ⟨Sum.inl 1, by simp⟩
    · exact SimpleGraph.exists_adj_iff_not_isIsolated.mp ⟨Sum.inl 0, by simp⟩
    · exact SimpleGraph.exists_adj_iff_not_isIsolated.mp ⟨Sum.inl 0, by simp⟩

/-- The relabeling `(Fin 2 ⊕ Fin 3) ≃ Fin 5` uniquely determined by the unrefined neighborhood
partition starting from $c_1 = \mathrm{inl}\,0$:
$\mathrm{inl}\,0 \mapsto 0$, $\mathrm{inl}\,1 \mapsto 1$, $\mathrm{inr}\,0 \mapsto 2$,
$\mathrm{inr}\,2 \mapsto 3$, and $\mathrm{inr}\,1 \mapsto 4$. -/
@[expose] def pathFiveBadEquiv : (Fin 2 ⊕ Fin 3) ≃ Fin 5 where
  toFun
    | .inl i => if i = 0 then 0 else 1
    | .inr j =>
      match j.1 with
      | 0 => 2
      | 1 => 4
      | _ => 3
  invFun
    | ⟨0, _⟩ => Sum.inl 0
    | ⟨1, _⟩ => Sum.inl 1
    | ⟨2, _⟩ => Sum.inr 0
    | ⟨3, _⟩ => Sum.inr 2
    | ⟨4, _⟩ => Sum.inr 1
    | ⟨n + 5, h⟩ => absurd h (by omega)
  left_inv := by
    rintro (i | j)
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
  right_inv := by
    intro k
    fin_cases k <;> rfl

/-- Computable decidable adjacency instance for the pulled-back graph of `pathFiveGraph` along
`pathFiveBadEquiv.symm`. -/
instance instDecidableRelComapPathFive :
    DecidableRel (pathFiveGraph.comap pathFiveBadEquiv.symm).Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable (pathFiveGraph.Adj (pathFiveBadEquiv.symm x) (pathFiveBadEquiv.symm y)))

/-- The first unrefined non-neighborhood set $A_1 = V_2 \setminus N(\mathrm{inl}\,0)$ is the
singleton $\{\mathrm{inr}\,0\}$. -/
theorem pathFive_sdiff_neighbor_inl_zero :
    pathFiveV₂ \ pathFiveGraph.neighborFinset (Sum.inl 0) = {Sum.inr 0} := by
  decide

/-- The second unrefined non-neighborhood set $(V_2 \setminus A_1) \setminus N(\mathrm{inl}\,1)$ is
the singleton $\{\mathrm{inr}\,2\}$. -/
theorem pathFive_sdiff_neighbor_inl_one :
    (pathFiveV₂ \ {Sum.inr 0}) \ pathFiveGraph.neighborFinset (Sum.inl 1) = {Sum.inr 2} := by
  decide

/-- The remaining set after removing $A_1$ and $A_2$ from $V_2$ is the singleton
$\{\mathrm{inr}\,1\}$. -/
theorem pathFive_remaining_singleton :
    (pathFiveV₂ \ {Sum.inr 0}) \ {Sum.inr 2} = {Sum.inr 1} := by
  decide

/-- The two permutation blocks produced from `pathFiveBadEquiv` with $m = 2$, $n = 3$, and
$k_1 = 1$. -/
@[expose] def pathFiveBadPerms : List (List (Fin 2 ⊕ Fin 3)) :=
  (stepSixPerms (m := 2) (n := 3)
    (pathFiveGraph.comap pathFiveBadEquiv.symm) 1).map (List.map pathFiveBadEquiv.symm)

/-- Explicit value of `pathFiveBadPerms`. -/
theorem pathFiveBadPerms_eq :
    pathFiveBadPerms =
      [[Sum.inl 1, Sum.inr 0, Sum.inl 0, Sum.inr 2, Sum.inr 1],
       [Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 1, Sum.inr 0]] := by
  decide

/-- The ten-letter word produced by the unrefined relabeling algorithm on `pathFiveGraph` under
`pathFiveBadEquiv`. -/
@[expose] def pathFiveBadWord : List (Fin 2 ⊕ Fin 3) :=
  [Sum.inl 1, Sum.inr 0, Sum.inl 0, Sum.inr 2, Sum.inr 1,
   Sum.inl 0, Sum.inr 2, Sum.inl 1, Sum.inr 1, Sum.inr 0]

/-- `pathFiveBadWord` coincides with the flattened word of `stepSixPerms` mapped back along
`pathFiveBadEquiv.symm`. -/
theorem pathFiveBadWord_eq_flatten_stepSixPerms :
    pathFiveBadWord =
      (stepSixPerms (m := 2) (n := 3)
        (pathFiveGraph.comap pathFiveBadEquiv.symm) 1).flatten.map pathFiveBadEquiv.symm := by
  decide

/-- Both blocks of `pathFiveBadPerms` are permutation words over `Fin 2 ⊕ Fin 3`. -/
theorem pathFiveBadPerms_isPermWord : ∀ w ∈ pathFiveBadPerms, w.IsPermWord := by
  intro w hw
  obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
  exact (stepSixPerms_isPermWord (m := 2) (n := 3)
    (pathFiveGraph.comap pathFiveBadEquiv.symm) 1 le_rfl hw').map_equiv pathFiveBadEquiv.symm

/-- `Sum.inr 1` and `Sum.inr 2` are non-adjacent in `pathFiveGraph`. -/
theorem pathFiveGraph_not_adj_inr_one_inr_two :
    ¬ pathFiveGraph.Adj (Sum.inr 1) (Sum.inr 2) := by
  simp

/-- `Sum.inr 1` and `Sum.inr 2` alternate in `pathFiveBadWord`. -/
theorem pathFiveBadWord_alternatesIn_inr_one_inr_two :
    pathFiveBadWord.AlternatesIn (Sum.inr 1) (Sum.inr 2) := by
  rw [List.alternatesIn_iff_filter]
  decide

/-- `pathFiveBadWord` does not represent `pathFiveGraph`. -/
theorem pathFiveGraph_not_wordRepresents_badWord :
    ¬ pathFiveGraph.WordRepresents pathFiveBadWord := by
  intro hrep
  have hadj : pathFiveGraph.Adj (Sum.inr 1) (Sum.inr 2) :=
    (((SimpleGraph.wordRepresents_iff pathFiveGraph).mp hrep).2
      (Sum.inr 1) (Sum.inr 2) (by decide)).mpr pathFiveBadWord_alternatesIn_inr_one_inr_two
  exact pathFiveGraph_not_adj_inr_one_inr_two hadj

/-- The repaired degree-ordered `relabelingWord` from `Algorithm.lean` represents
`pathFiveGraph`. -/
theorem pathFiveGraph_relabelingWord_represents :
    pathFiveGraph.WordRepresents
      (relabelingWord pathFiveGraph pathFiveV₁ pathFiveV₂
        disjoint_pathFiveV₁_pathFiveV₂ pathFiveV₁_union_pathFiveV₂) :=
  relabelingWord_represents pathFiveGraph pathFiveV₁ pathFiveV₂
    disjoint_pathFiveV₁_pathFiveV₂ pathFiveV₁_union_pathFiveV₂
    pathFiveGraph_isBipartiteWith pathFiveGraph_not_isIsolated

end PathFiveCounterexample

/-! ### 3. Upper Bounds for $m = 1$ on the Star Graph $K_{1, 2}$ -/

section StarCounterexample

/-- The star graph $K_{1, 2}$ on `Fin 1 ⊕ Fin 2`. -/
@[expose] def starGraph : SimpleGraph (Fin 1 ⊕ Fin 2) :=
  completeBipartiteGraph (Fin 1) (Fin 2)

/-- Decidable adjacency instance for `starGraph`. -/
instance instDecidableRelStarGraphAdj : DecidableRel starGraph.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x.isLeft ∧ y.isRight ∨ x.isRight ∧ y.isLeft))

/-- Left part $V_1 = \{\mathrm{inl}\,0\}$ of `starGraph` ($m = 1$). -/
@[expose] def starV₁ : Finset (Fin 1 ⊕ Fin 2) := {Sum.inl 0}

/-- Right part $V_2 = \{\mathrm{inr}\,0, \mathrm{inr}\,1\}$ of `starGraph` ($n = 2$). -/
@[expose] def starV₂ : Finset (Fin 1 ⊕ Fin 2) := {Sum.inr 0, Sum.inr 1}

/-- Cardinality $|V_1| = 1$ of the left part of `starGraph`. -/
theorem starV₁_card : starV₁.card = 1 :=
  rfl

/-- Cardinality $|V_2| = 2$ of the right part of `starGraph`. -/
theorem starV₂_card : starV₂.card = 2 := by
  decide

/-- The bipartition of `starGraph` satisfies $|V_1| \le |V_2|$. -/
theorem starV₁_card_le_starV₂_card : starV₁.card ≤ starV₂.card := by
  decide

private lemma disjoint_starV₁_starV₂ : Disjoint starV₁ starV₂ := by
  decide

private lemma starV₁_union_starV₂ : starV₁ ∪ starV₂ = Finset.univ := by
  decide

/-- `starGraph` is bipartite with bipartition `(starV₁, starV₂)`. -/
theorem starGraph_isBipartiteWith :
    starGraph.IsBipartiteWith
      (starV₁ : Set (Fin 1 ⊕ Fin 2)) (starV₂ : Set (Fin 1 ⊕ Fin 2)) := by
  refine ⟨Finset.disjoint_coe.mpr disjoint_starV₁_starV₂, ?_⟩
  rintro (i | j) (i' | j') h
  · rw [starGraph, completeBipartiteGraph_adj] at h
    simp at h
  · exact Or.inl ⟨by fin_cases i; decide, by fin_cases j' <;> decide⟩
  · exact Or.inr ⟨by fin_cases j <;> decide, by fin_cases i'; decide⟩
  · rw [starGraph, completeBipartiteGraph_adj] at h
    simp at h

/-- `starGraph` has no isolated vertices. -/
theorem starGraph_not_isIsolated : ∀ v, ¬ starGraph.IsIsolated v := by
  rintro (i | j)
  · fin_cases i
    exact SimpleGraph.exists_adj_iff_not_isIsolated.mp
      ⟨Sum.inr 0, by rw [starGraph, completeBipartiteGraph_adj]; simp⟩
  · fin_cases j
    · exact SimpleGraph.exists_adj_iff_not_isIsolated.mp
        ⟨Sum.inl 0, by rw [starGraph, completeBipartiteGraph_adj]; simp⟩
    · exact SimpleGraph.exists_adj_iff_not_isIsolated.mp
        ⟨Sum.inl 0, by rw [starGraph, completeBipartiteGraph_adj]; simp⟩

/-- `starGraph` is permutation `2`-representable. -/
theorem starGraph_isPermKRepresentable_two : starGraph.IsPermKRepresentable 2 := by
  refine isPermKRepresentable_two_of_complete_bipartite
    disjoint_starV₁_starV₂ starV₁_union_starV₂ starGraph_isBipartiteWith fun a ha b hb ↦ ?_
  rw [starGraph.mem_neighborFinset, starGraph, completeBipartiteGraph_adj]
  have ha' : a = Sum.inl 0 := by simpa [starV₁] using ha
  have hb' : b = Sum.inr 0 ∨ b = Sum.inr 1 := by simpa [starV₂] using hb
  rcases ha' with rfl
  rcases hb' with rfl | rfl <;> simp

/-- `starGraph` is not permutation `1`-representable. -/
theorem starGraph_not_isPermKRepresentable_one : ¬ starGraph.IsPermKRepresentable 1 := by
  intro h1
  have htop : starGraph = ⊤ :=
    (SimpleGraph.isPermKRepresentable_one_iff_eq_top starGraph).mp h1
  have hadj : starGraph.Adj (Sum.inr 0) (Sum.inr 1) := by
    rw [htop, SimpleGraph.top_adj]
    decide
  rw [starGraph, completeBipartiteGraph_adj] at hadj
  simp at hadj

/-- `starGraph` is not `1`-word-representable. -/
theorem starGraph_not_isKWordRepresentable_one : ¬ starGraph.IsKWordRepresentable 1 := by
  intro h1
  have htop : starGraph = ⊤ :=
    (SimpleGraph.isKWordRepresentable_one_iff_eq_top starGraph).mp h1
  have hadj : starGraph.Adj (Sum.inr 0) (Sum.inr 1) := by
    rw [htop, SimpleGraph.top_adj]
    decide
  rw [starGraph, completeBipartiteGraph_adj] at hadj
  simp at hadj

/-- The permutation representation number of $K_{1, 2}$ is `2`. -/
theorem starGraph_permRepNum : starGraph.permRepNum = 2 := by
  have h2 : starGraph.IsPermKRepresentable 2 := starGraph_isPermKRepresentable_two
  have hperm : starGraph.IsPermRepresentable := ⟨2, h2⟩
  have hle : starGraph.permRepNum ≤ 2 := hperm.permRepNum_le_iff.mpr h2
  have hge : 1 ≤ starGraph.permRepNum := hperm.one_le_permRepNum
  have hne1 : starGraph.permRepNum ≠ 1 := fun h1 ↦
    starGraph_not_isPermKRepresentable_one (hperm.permRepNum_le_iff.mp h1.le)
  omega

/-- The representation number of $K_{1, 2}$ is `2`. -/
theorem starGraph_repNum : starGraph.repNum = 2 := by
  have hperm : starGraph.IsPermRepresentable := ⟨2, starGraph_isPermKRepresentable_two⟩
  have hword : starGraph.IsWordRepresentable := hperm.isWordRepresentable
  have hle : starGraph.repNum ≤ 2 :=
    le_trans hperm.repNum_le_permRepNum (le_of_eq starGraph_permRepNum)
  have hge : 1 ≤ starGraph.repNum := hword.one_le_repNum
  have hne1 : starGraph.repNum ≠ 1 := fun h1 ↦
    starGraph_not_isKWordRepresentable_one (hword.repNum_le_iff.mp h1.le)
  omega

/-- For $K_{1, 2}$, $|V_1| = 1 < 2 = \mathcal{R}^p(K_{1, 2})$. -/
theorem starGraph_permRepNum_violates_ub : starV₁.card < starGraph.permRepNum := by
  rw [starV₁_card, starGraph_permRepNum]
  omega

/-- For $K_{1, 2}$, $|V_1| = 1 < 2 = \mathcal{R}(K_{1, 2})$. -/
theorem starGraph_repNum_violates_ub : starV₁.card < starGraph.repNum := by
  rw [starV₁_card, starGraph_repNum]
  omega

/-- Underlying order relation of the star poset on `Fin 1 ⊕ Fin 2`, placing `Sum.inl 0` below
both `Sum.inr 0` and `Sum.inr 1`. -/
@[expose] def starPosetLe : Fin 1 ⊕ Fin 2 → Fin 1 ⊕ Fin 2 → Prop
  | .inl _, _ => True
  | .inr i, .inr j => i = j
  | .inr _, .inl _ => False

/-- Canonical star partial order on `Fin 1 ⊕ Fin 2` with unique minimum `Sum.inl 0` strictly
below both `Sum.inr 0` and `Sum.inr 1`. -/
@[instance_reducible] def starPoset : PartialOrder (Fin 1 ⊕ Fin 2) where
  le := starPosetLe
  lt a b := starPosetLe a b ∧ ¬ starPosetLe b a
  le_refl
    | .inl _ => trivial
    | .inr _ => rfl
  le_trans
    | .inl _, _, _, _, _ => trivial
    | .inr _, .inr _, .inr _, h1, h2 => h1.trans h2
    | .inr _, .inl _, _, h1, _ => False.elim h1
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm
    | .inl i, .inl j, _, _ => congrArg Sum.inl (Subsingleton.elim i j)
    | .inl _, .inr _, _, h2 => False.elim h2
    | .inr _, .inl _, h1, _ => False.elim h1
    | .inr _, .inr _, h1, _ => congrArg Sum.inr h1

/-- In `starPoset`, `Sum.inl i` is strictly below `Sum.inr j`. -/
theorem starPoset_lt_inl_inr (i : Fin 1) (j : Fin 2) :
    starPoset.lt (Sum.inl i) (Sum.inr j) :=
  ⟨trivial, id⟩

/-- The comparability graph of `starPoset` is `starGraph` ($K_{1, 2}$). -/
theorem comparabilityGraph_starPoset :
    @Order.comparabilityGraph (Fin 1 ⊕ Fin 2) starPoset = starGraph := by
  ext u v
  rw [@Order.comparabilityGraph_adj (Fin 1 ⊕ Fin 2) starPoset]
  rcases u with i | i <;> rcases v with j | j
  · fin_cases i; fin_cases j
    refine ⟨fun h ↦ False.elim ?_, fun h ↦ ?_⟩
    · rcases h with h | h <;> exact h.2 h.1
    · rw [starGraph, completeBipartiteGraph_adj] at h
      simp at h
  · exact iff_of_true (Or.inl (starPoset_lt_inl_inr i j))
      (by rw [starGraph, completeBipartiteGraph_adj]; simp)
  · exact iff_of_true (Or.inr (starPoset_lt_inl_inr j i))
      (by rw [starGraph, completeBipartiteGraph_adj]; simp)
  · refine ⟨fun h ↦ False.elim ?_, fun h ↦ ?_⟩
    · rcases h with h | h <;> exact h.2 (h.1.symm ▸ rfl)
    · rw [starGraph, completeBipartiteGraph_adj] at h
      simp at h

/-- The Dushnik–Miller order dimension of `starPoset` is `2`. -/
theorem posetDim_starPoset :
    @Order.posetDim (Fin 1 ⊕ Fin 2) starPoset _ = 2 := by
  have hge : 2 ≤ @Order.posetDim (Fin 1 ⊕ Fin 2) starPoset _ := by
    rw [@Order.two_le_posetDim_iff (Fin 1 ⊕ Fin 2) starPoset _]
    refine ⟨Sum.inr 0, Sum.inr 1, ?_, ?_⟩
    · intro h
      exact absurd (show (0 : Fin 2) = 1 from h) (by decide)
    · intro h
      exact absurd (show (1 : Fin 2) = 0 from h) (by decide)
  have hle : @Order.posetDim (Fin 1 ⊕ Fin 2) starPoset _ ≤ 2 := by
    rw [@Order.posetDim_le_iff_nonempty_orderEmbedding_nat (Fin 1 ⊕ Fin 2) starPoset _ 2]
    refine ⟨{
      toFun := fun u k ↦ match u with
        | .inl _ => 0
        | .inr j => if j = k then 1 else 2
      inj' := fun u v h ↦ ?_
      map_rel_iff' := fun {u v} ↦ ?_
    }⟩
    · rcases u with i | i <;> rcases v with j | j
      · fin_cases i; fin_cases j; rfl
      · have h0 := congr_fun h j
        simp at h0
      · have h0 := congr_fun h i
        simp at h0
      · have h0 := congr_fun h j
        simp only [↓reduceIte] at h0
        split_ifs at h0 with hij
        · exact congrArg Sum.inr hij
        · omega
    · rcases u with i | i <;> rcases v with j | j
      · fin_cases i; fin_cases j
        change (∀ k : Fin 2, (0 : ℕ) ≤ 0) ↔ True
        simp
      · change (∀ k : Fin 2, (0 : ℕ) ≤ if j = k then 1 else 2) ↔ True
        refine iff_of_true (fun k ↦ ?_) trivial
        split_ifs <;> omega
      · change (∀ k : Fin 2, (if i = k then 1 else 2) ≤ 0) ↔ False
        refine iff_of_false (fun h ↦ ?_) id
        have hi := h i
        simp at hi
      · change (∀ k : Fin 2, (if i = k then 1 else 2) ≤ (if j = k then 1 else 2)) ↔ i = j
        refine ⟨fun h ↦ ?_, fun h k ↦ h ▸ le_rfl⟩
        have hj := h j
        simp only [↓reduceIte] at hj
        split_ifs at hj with hij
        · exact hij
        · omega
  exact le_antisymm hle hge

/-- For `starPoset` corresponding to $K_{1, 2}$, $|V_1| = 1 < 2 = \dim(P)$. -/
theorem starPoset_dim_violates_ub :
    starV₁.card < @Order.posetDim (Fin 1 ⊕ Fin 2) starPoset _ := by
  rw [starV₁_card, posetDim_starPoset]
  omega

end StarCounterexample

/-! ### 4. Universal-Vertex Bound for $k = m$ on $K_{2, 2}$ -/

section CompleteBipartiteTwoTwoCounterexample

/-- The complete bipartite graph $K_{2, 2}$ on `Fin 2 ⊕ Fin 2`. -/
@[expose] def kTwoTwoGraph : SimpleGraph (Fin 2 ⊕ Fin 2) :=
  completeBipartiteGraph (Fin 2) (Fin 2)

/-- Decidable adjacency instance for `kTwoTwoGraph`. -/
instance instDecidableRelKTwoTwoGraphAdj : DecidableRel kTwoTwoGraph.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x.isLeft ∧ y.isRight ∨ x.isRight ∧ y.isLeft))

/-- Left part $V_1 = \{\mathrm{inl}\,0, \mathrm{inl}\,1\}$ of `kTwoTwoGraph` ($m = 2$). -/
@[expose] def kTwoTwoV₁ : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 0, Sum.inl 1}

/-- Right part $V_2 = \{\mathrm{inr}\,0, \mathrm{inr}\,1\}$ of `kTwoTwoGraph` ($n = 2$). -/
@[expose] def kTwoTwoV₂ : Finset (Fin 2 ⊕ Fin 2) := {Sum.inr 0, Sum.inr 1}

/-- Cardinality $|V_1| = 2$ of the left part of `kTwoTwoGraph`. -/
theorem kTwoTwoV₁_card : kTwoTwoV₁.card = 2 := by
  decide

/-- Cardinality $|V_2| = 2$ of the right part of `kTwoTwoGraph`. -/
theorem kTwoTwoV₂_card : kTwoTwoV₂.card = 2 := by
  decide

/-- The bipartition of `kTwoTwoGraph` satisfies $|V_1| \le |V_2|$. -/
theorem kTwoTwoV₁_card_le_kTwoTwoV₂_card : kTwoTwoV₁.card ≤ kTwoTwoV₂.card := by
  decide

private lemma disjoint_kTwoTwoV₁_kTwoTwoV₂ : Disjoint kTwoTwoV₁ kTwoTwoV₂ := by
  decide

private lemma kTwoTwoV₁_union_kTwoTwoV₂ : kTwoTwoV₁ ∪ kTwoTwoV₂ = Finset.univ := by
  decide

/-- `kTwoTwoGraph` is bipartite with bipartition `(kTwoTwoV₁, kTwoTwoV₂)`. -/
theorem kTwoTwoGraph_isBipartiteWith :
    kTwoTwoGraph.IsBipartiteWith
      (kTwoTwoV₁ : Set (Fin 2 ⊕ Fin 2)) (kTwoTwoV₂ : Set (Fin 2 ⊕ Fin 2)) := by
  refine ⟨Finset.disjoint_coe.mpr disjoint_kTwoTwoV₁_kTwoTwoV₂, ?_⟩
  rintro (i | j) (i' | j') h
  · rw [kTwoTwoGraph, completeBipartiteGraph_adj] at h
    simp at h
  · exact Or.inl ⟨by fin_cases i <;> decide, by fin_cases j' <;> decide⟩
  · exact Or.inr ⟨by fin_cases j <;> decide, by fin_cases i' <;> decide⟩
  · rw [kTwoTwoGraph, completeBipartiteGraph_adj] at h
    simp at h

/-- `kTwoTwoGraph` has no isolated vertices. -/
theorem kTwoTwoGraph_not_isIsolated : ∀ v, ¬ kTwoTwoGraph.IsIsolated v := by
  rintro (i | j)
  · fin_cases i
    · exact SimpleGraph.exists_adj_iff_not_isIsolated.mp
        ⟨Sum.inr 0, by rw [kTwoTwoGraph, completeBipartiteGraph_adj]; simp⟩
    · exact SimpleGraph.exists_adj_iff_not_isIsolated.mp
        ⟨Sum.inr 0, by rw [kTwoTwoGraph, completeBipartiteGraph_adj]; simp⟩
  · fin_cases j
    · exact SimpleGraph.exists_adj_iff_not_isIsolated.mp
        ⟨Sum.inl 0, by rw [kTwoTwoGraph, completeBipartiteGraph_adj]; simp⟩
    · exact SimpleGraph.exists_adj_iff_not_isIsolated.mp
        ⟨Sum.inl 0, by rw [kTwoTwoGraph, completeBipartiteGraph_adj]; simp⟩

/-- Every vertex in `kTwoTwoV₁` is adjacent to all of `kTwoTwoV₂`. -/
theorem kTwoTwoGraph_universal_filter :
    kTwoTwoV₁.filter (fun a ↦ kTwoTwoV₂ ⊆ kTwoTwoGraph.neighborFinset a) = kTwoTwoV₁ := by
  rw [Finset.filter_eq_self]
  intro a ha b hb
  rw [kTwoTwoGraph.mem_neighborFinset, kTwoTwoGraph, completeBipartiteGraph_adj]
  have ha' : a = Sum.inl 0 ∨ a = Sum.inl 1 := by simpa [kTwoTwoV₁] using ha
  have hb' : b = Sum.inr 0 ∨ b = Sum.inr 1 := by simpa [kTwoTwoV₂] using hb
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp

/-- All $k = 2$ vertices in `kTwoTwoV₁` are universal to `kTwoTwoV₂`. -/
theorem kTwoTwoGraph_universal_card :
    (kTwoTwoV₁.filter (fun a ↦ kTwoTwoV₂ ⊆ kTwoTwoGraph.neighborFinset a)).card = 2 := by
  rw [kTwoTwoGraph_universal_filter, kTwoTwoV₁_card]

/-- For $K_{2, 2}$ ($m = 2$, $k = 2$), the expression $m - k + 1$ equals `1`. -/
theorem kTwoTwoGraph_claimed_bound_eq_one :
    kTwoTwoV₁.card -
      (kTwoTwoV₁.filter (fun a ↦ kTwoTwoV₂ ⊆ kTwoTwoGraph.neighborFinset a)).card + 1 = 1 := by
  rw [kTwoTwoV₁_card, kTwoTwoGraph_universal_card]

/-- `kTwoTwoGraph` is permutation `2`-representable. -/
theorem kTwoTwoGraph_isPermKRepresentable_two : kTwoTwoGraph.IsPermKRepresentable 2 := by
  refine isPermKRepresentable_two_of_complete_bipartite
    disjoint_kTwoTwoV₁_kTwoTwoV₂ kTwoTwoV₁_union_kTwoTwoV₂ kTwoTwoGraph_isBipartiteWith
    fun a ha b hb ↦ ?_
  rw [kTwoTwoGraph.mem_neighborFinset, kTwoTwoGraph, completeBipartiteGraph_adj]
  have ha' : a = Sum.inl 0 ∨ a = Sum.inl 1 := by simpa [kTwoTwoV₁] using ha
  have hb' : b = Sum.inr 0 ∨ b = Sum.inr 1 := by simpa [kTwoTwoV₂] using hb
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp

/-- `kTwoTwoGraph` is not permutation `1`-representable. -/
theorem kTwoTwoGraph_not_isPermKRepresentable_one : ¬ kTwoTwoGraph.IsPermKRepresentable 1 := by
  intro h1
  have htop : kTwoTwoGraph = ⊤ :=
    (SimpleGraph.isPermKRepresentable_one_iff_eq_top kTwoTwoGraph).mp h1
  have hadj : kTwoTwoGraph.Adj (Sum.inl 0) (Sum.inl 1) := by
    rw [htop, SimpleGraph.top_adj]
    decide
  rw [kTwoTwoGraph, completeBipartiteGraph_adj] at hadj
  simp at hadj

/-- The permutation representation number of $K_{2, 2}$ is `2`. -/
theorem kTwoTwoGraph_permRepNum : kTwoTwoGraph.permRepNum = 2 := by
  have h2 : kTwoTwoGraph.IsPermKRepresentable 2 := kTwoTwoGraph_isPermKRepresentable_two
  have hperm : kTwoTwoGraph.IsPermRepresentable := ⟨2, h2⟩
  have hle : kTwoTwoGraph.permRepNum ≤ 2 := hperm.permRepNum_le_iff.mpr h2
  have hge : 1 ≤ kTwoTwoGraph.permRepNum := hperm.one_le_permRepNum
  have hne1 : kTwoTwoGraph.permRepNum ≠ 1 := fun h1 ↦
    kTwoTwoGraph_not_isPermKRepresentable_one (hperm.permRepNum_le_iff.mp h1.le)
  omega

/-- For $K_{2, 2}$, $m - k + 1 = 1 < 2 = \mathcal{R}^p(K_{2, 2})$. -/
theorem kTwoTwoGraph_violates_universal_bound :
    kTwoTwoV₁.card -
      (kTwoTwoV₁.filter (fun a ↦ kTwoTwoV₂ ⊆ kTwoTwoGraph.neighborFinset a)).card + 1 <
      kTwoTwoGraph.permRepNum := by
  rw [kTwoTwoGraph_claimed_bound_eq_one, kTwoTwoGraph_permRepNum]
  omega

end CompleteBipartiteTwoTwoCounterexample

end Papers.arxiv_2109_03458
