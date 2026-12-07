module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hany Ibrahim, "Characterisations for split
   graphs and unbalanced split graphs" (source metadata: "Characterizations for split graphs and
   unbalanced split graphs"), arXiv:2107.10660v2, https://arxiv.org/abs/2107.10660. Original paper
   copyright (c) 2021 Hany Ibrahim, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Forbidden Graphs, Induced Embeddings, and Contraction Helpers for Split Graphs

Foundational graph definitions, induced-subgraph embedding constructors, structural properties of
the seven minimal non-split edge-contractible forbidden-graph families, canonical `PaperLib`
bridges, and single-edge contraction projection injectivity for Hany Ibrahim's edge-contraction
characterization of split graphs (`arXiv:2107.10660v2`).

## Main declarations

- **Stars and claw**: `Papers.arxiv_2107_10660.starGraph`,
  `Papers.arxiv_2107_10660.starGraph_def`, `Papers.arxiv_2107_10660.starGraph_adj`,
  `Papers.arxiv_2107_10660.instDecidableRelStarGraphAdj`,
  `Papers.arxiv_2107_10660.starGraphIsoOptionStarGraph`,
  `Papers.arxiv_2107_10660.starGraphIsoCompleteBipartite`,
  `Papers.arxiv_2107_10660.clawGraph`, `Papers.arxiv_2107_10660.clawGraph_def`,
  `Papers.arxiv_2107_10660.clawGraph_adj`,
  `Papers.arxiv_2107_10660.instDecidableRelClawGraphAdj`,
  `Papers.arxiv_2107_10660.clawGraphIsoOptionStarGraph`,
  `Papers.arxiv_2107_10660.clawEmbeddingOfEdges`,
  `Papers.arxiv_2107_10660.nonempty_clawGraph_embedding_iff`,
  `Papers.arxiv_2107_10660.isEmpty_clawGraph_embedding_iff_isClawFree`.
- **Forbidden graph families**: `Papers.arxiv_2107_10660.wheelFourGraph`,
  `Papers.arxiv_2107_10660.wheelFourGraphIsoWheelGraph`,
  `Papers.arxiv_2107_10660.connected_wheelFourGraph`,
  `Papers.arxiv_2107_10660.twoJoinCycleFourGraph`,
  `Papers.arxiv_2107_10660.connected_twoJoinCycleFourGraph`,
  `Papers.arxiv_2107_10660.hammerGraph`, `Papers.arxiv_2107_10660.hammerEmbeddingOfEdges`,
  `Papers.arxiv_2107_10660.connected_hammerGraph`,
  `Papers.arxiv_2107_10660.butterflyGraph`,
  `Papers.arxiv_2107_10660.butterflyEmbeddingOfEdges`,
  `Papers.arxiv_2107_10660.connected_butterflyGraph`,
  `Papers.arxiv_2107_10660.IsFigureOneGraph`,
  `Papers.arxiv_2107_10660.isFigureOneGraph_def`,
  `Papers.arxiv_2107_10660.isFigureOneGraph_iff`,
  `Papers.arxiv_2107_10660.Iso.isFigureOneGraph_iff`.
- **Induced embedding constructors**: `Papers.arxiv_2107_10660.twoK2EmbeddingOfEdges`,
  `Papers.arxiv_2107_10660.cycleFourEmbeddingOfEdges`,
  `Papers.arxiv_2107_10660.cycleFiveEmbeddingOfEdges`,
  `Papers.arxiv_2107_10660.cycleSixEmbeddingOfEdges`.
- **Forbidden-graph properties**:
  `Papers.arxiv_2107_10660.isEmpty_twoK2Graph_completeBipartite_fin_two`,
  `Papers.arxiv_2107_10660.isEmpty_twoK2Graph_wheelFourGraph`,
  `Papers.arxiv_2107_10660.isEmpty_twoK2Graph_twoJoinCycleFourGraph`,
  `Papers.arxiv_2107_10660.isFigureOneGraph_narrow_of_nonempty_twoK2Graph`,
  `Papers.arxiv_2107_10660.not_isEmpty_twoK2Graph_twoK2Graph`,
  `Papers.arxiv_2107_10660.not_isEmpty_twoK2Graph_pathGraph_five`,
  `Papers.arxiv_2107_10660.not_isEmpty_twoK2Graph_hammerGraph`,
  `Papers.arxiv_2107_10660.not_isEmpty_twoK2Graph_butterflyGraph`,
  `Papers.arxiv_2107_10660.indepNum_completeBipartite_fin_two`,
  `Papers.arxiv_2107_10660.indepNum_completeBipartite_fin_two_two`,
  `Papers.arxiv_2107_10660.not_isEmpty_clawGraph_completeBipartite_fin_two`,
  `Papers.arxiv_2107_10660.indepNum_wheelFourGraph_le_two`,
  `Papers.arxiv_2107_10660.indepNum_twoJoinCycleFourGraph_le_two`,
  `Papers.arxiv_2107_10660.not_isFigureOneGraph_of_isEmpty_twoK2_claw_three_le_indepNum`.
- **Contraction helpers**: `Papers.arxiv_2107_10660.contractProj_injOn_of_notMem`.

## Source correspondence

- Figure 1 (`splitGraphs.tex:84-200`): `wheelFourGraph` ($H_2 = W_4$),
  `wheelFourGraphIsoWheelGraph`, `twoJoinCycleFourGraph` ($H_3 = E_2 \vee C_4$),
  `hammerGraph` ($H_6$), `butterflyGraph` ($H_7$), and `IsFigureOneGraph`.
- Section 3 (`splitGraphs.tex:433-582`): `clawGraph`, `clawGraphIsoOptionStarGraph`,
  `clawEmbeddingOfEdges`, `nonempty_clawGraph_embedding_iff`,
  `isEmpty_clawGraph_embedding_iff_isClawFree`, and Claims 12.1–12.4 in the proof of Theorem 12
  (`splitGraphs.tex:453-472`):
  `not_isEmpty_twoK2Graph_*`, `not_isEmpty_clawGraph_completeBipartite_fin_two`,
  `indepNum_wheelFourGraph_le_two`, `indepNum_twoJoinCycleFourGraph_le_two`, and
  `not_isFigureOneGraph_of_isEmpty_twoK2_claw_three_le_indepNum`.
- Section 4 (`splitGraphs.tex:584-650`): `starGraph` ($S_n = E_1 \vee E_n$, parameterized by
  `n : ℕ`), `starGraphIsoOptionStarGraph`, `starGraphIsoCompleteBipartite`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_10660

open SimpleGraph

/-! ### 1. Stars and Claw -/

section StarsAndClaw

/-- The star graph $S_n = E_1 \vee E_n$ on `Fin 1 ⊕ Fin n`. -/
@[expose] def starGraph (n : ℕ) : SimpleGraph (Fin 1 ⊕ Fin n) :=
  (⊥ : SimpleGraph (Fin 1)).join (⊥ : SimpleGraph (Fin n))

/-- Definitional expansion of `starGraph`. -/
lemma starGraph_def (n : ℕ) :
    starGraph n = (⊥ : SimpleGraph (Fin 1)).join (⊥ : SimpleGraph (Fin n)) := rfl

/-- Adjacency characterization of `starGraph`: two vertices are adjacent iff one lies on the left
(`Fin 1`) and the other on the right (`Fin n`). -/
@[simp, grind =]
lemma starGraph_adj (n : ℕ) (x y : Fin 1 ⊕ Fin n) :
    (starGraph n).Adj x y ↔ (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft) := by
  cases x <;> cases y <;> simp [starGraph_def]

/-- Decidable adjacency instance for `starGraph`. -/
scoped instance instDecidableRelStarGraphAdj (n : ℕ) : DecidableRel (starGraph n).Adj
  | .inl _, .inl _ => isFalse (by simp)
  | .inl _, .inr _ => isTrue (by simp)
  | .inr _, .inl _ => isTrue (by simp)
  | .inr _, .inr _ => isFalse (by simp)

/-- Canonical graph isomorphism between `starGraph n` and `optionStarGraph n`. -/
@[expose] def starGraphIsoOptionStarGraph (n : ℕ) : starGraph n ≃g optionStarGraph n where
  toFun
    | .inl _ => none
    | .inr j => some j
  invFun
    | none => .inl 0
    | some j => .inr j
  left_inv
    | .inl i => congrArg Sum.inl (Subsingleton.elim 0 i)
    | .inr _ => rfl
  right_inv
    | none => rfl
    | some _ => rfl
  map_rel_iff' {x y} := by
    cases x <;> cases y <;> simp [optionStarGraph_adj]

@[simp]
lemma starGraphIsoOptionStarGraph_apply_inl (n : ℕ) (i : Fin 1) :
    starGraphIsoOptionStarGraph n (.inl i) = none := rfl

@[simp]
lemma starGraphIsoOptionStarGraph_apply_inr (n : ℕ) (j : Fin n) :
    starGraphIsoOptionStarGraph n (.inr j) = some j := rfl

@[simp]
lemma starGraphIsoOptionStarGraph_symm_apply_none (n : ℕ) :
    (starGraphIsoOptionStarGraph n).symm none = .inl 0 := rfl

@[simp]
lemma starGraphIsoOptionStarGraph_symm_apply_some (n : ℕ) (j : Fin n) :
    (starGraphIsoOptionStarGraph n).symm (some j) = .inr j := rfl

/-- Canonical graph isomorphism between `starGraph n` and
`completeBipartiteGraph (Fin 1) (Fin n)`. -/
@[expose] def starGraphIsoCompleteBipartite (n : ℕ) :
    starGraph n ≃g completeBipartiteGraph (Fin 1) (Fin n) where
  toEquiv := Equiv.refl (Fin 1 ⊕ Fin n)
  map_rel_iff' {x y} := by cases x <;> cases y <;> simp [completeBipartiteGraph_adj]

@[simp]
lemma starGraphIsoCompleteBipartite_apply (n : ℕ) (x : Fin 1 ⊕ Fin n) :
    starGraphIsoCompleteBipartite n x = x := rfl

@[simp]
lemma starGraphIsoCompleteBipartite_symm_apply (n : ℕ) (x : Fin 1 ⊕ Fin n) :
    (starGraphIsoCompleteBipartite n).symm x = x := rfl

/-- The claw graph $K_{1,3} = S_3$ on `Fin 1 ⊕ Fin 3`. -/
@[expose] def clawGraph : SimpleGraph (Fin 1 ⊕ Fin 3) :=
  starGraph 3

/-- Definitional expansion of `clawGraph`. -/
lemma clawGraph_def : clawGraph = starGraph 3 := rfl

/-- Adjacency characterization of `clawGraph`. -/
@[simp, grind =]
lemma clawGraph_adj (x y : Fin 1 ⊕ Fin 3) :
    clawGraph.Adj x y ↔ (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft) :=
  starGraph_adj 3 x y

/-- Decidable adjacency instance for `clawGraph`. -/
scoped instance instDecidableRelClawGraphAdj : DecidableRel clawGraph.Adj :=
  instDecidableRelStarGraphAdj 3

/-- Canonical graph isomorphism between `clawGraph` and `optionStarGraph 3`. -/
@[expose] def clawGraphIsoOptionStarGraph : clawGraph ≃g optionStarGraph 3 :=
  starGraphIsoOptionStarGraph 3

@[simp]
lemma clawGraphIsoOptionStarGraph_apply_inl (i : Fin 1) :
    clawGraphIsoOptionStarGraph (.inl i) = none := rfl

@[simp]
lemma clawGraphIsoOptionStarGraph_apply_inr (j : Fin 3) :
    clawGraphIsoOptionStarGraph (.inr j) = some j := rfl

@[simp]
lemma clawGraphIsoOptionStarGraph_symm_apply_none :
    clawGraphIsoOptionStarGraph.symm none = .inl 0 := rfl

@[simp]
lemma clawGraphIsoOptionStarGraph_symm_apply_some (j : Fin 3) :
    clawGraphIsoOptionStarGraph.symm (some j) = .inr j := rfl

/-- Construct an induced embedding `clawGraph ↪g G` from a center `c` and three pairwise distinct,
pairwise non-adjacent neighbors `x₁, x₂, x₃` of `c`. -/
@[expose] def clawEmbeddingOfEdges {V : Type*} {G : SimpleGraph V} {c x₁ x₂ x₃ : V}
    (hne₁₂ : x₁ ≠ x₂) (hne₁₃ : x₁ ≠ x₃) (hne₂₃ : x₂ ≠ x₃)
    (hc₁ : G.Adj c x₁) (hc₂ : G.Adj c x₂) (hc₃ : G.Adj c x₃)
    (h₁₂ : ¬ G.Adj x₁ x₂) (h₁₃ : ¬ G.Adj x₁ x₃) (h₂₃ : ¬ G.Adj x₂ x₃) :
    clawGraph ↪g G where
  toFun
    | .inl _ => c
    | .inr 0 => x₁
    | .inr 1 => x₂
    | .inr 2 => x₃
  inj' := by
    rintro (a | a) (b | b) heq
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · fin_cases b <;> dsimp only at heq
      · exact absurd heq hc₁.ne
      · exact absurd heq hc₂.ne
      · exact absurd heq hc₃.ne
    · fin_cases a <;> dsimp only at heq
      · exact absurd heq.symm hc₁.ne
      · exact absurd heq.symm hc₂.ne
      · exact absurd heq.symm hc₃.ne
    · fin_cases a <;> fin_cases b <;> dsimp only at heq <;>
        first
        | rfl
        | exact absurd heq hne₁₂ | exact absurd heq.symm hne₁₂
        | exact absurd heq hne₁₃ | exact absurd heq.symm hne₁₃
        | exact absurd heq hne₂₃ | exact absurd heq.symm hne₂₃
  map_rel_iff' {u v} := by
    have h₁c := hc₁.symm
    have h₂c := hc₂.symm
    have h₃c := hc₃.symm
    have h₂₁ : ¬ G.Adj x₂ x₁ := fun h ↦ h₁₂ h.symm
    have h₃₁ : ¬ G.Adj x₃ x₁ := fun h ↦ h₁₃ h.symm
    have h₃₂ : ¬ G.Adj x₃ x₂ := fun h ↦ h₂₃ h.symm
    rcases u with a | a <;> rcases v with b | b
    · simp
    · fin_cases b <;> simp [hc₁, hc₂, hc₃]
    · fin_cases a <;> simp [h₁c, h₂c, h₃c]
    · fin_cases a <;> fin_cases b <;>
        simp [h₁₂, h₁₃, h₂₁, h₂₃, h₃₁, h₃₂]

/-- Tuple characterization for `Nonempty (clawGraph ↪g G)`. -/
theorem nonempty_clawGraph_embedding_iff {V : Type*} (G : SimpleGraph V) :
    Nonempty (clawGraph ↪g G) ↔
      ∃ c x₁ x₂ x₃ : V, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
        G.Adj c x₁ ∧ G.Adj c x₂ ∧ G.Adj c x₃ ∧
        ¬ G.Adj x₁ x₂ ∧ ¬ G.Adj x₁ x₃ ∧ ¬ G.Adj x₂ x₃ := by
  refine ⟨fun ⟨f⟩ ↦ ⟨f (.inl 0), f (.inr 0), f (.inr 1), f (.inr 2), ?_⟩, ?_⟩
  · refine ⟨f.injective.ne (by decide), f.injective.ne (by decide), f.injective.ne (by decide),
      f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide),
      mt f.map_adj_iff.mp (by decide), mt f.map_adj_iff.mp (by decide),
      mt f.map_adj_iff.mp (by decide)⟩
  · rintro ⟨c, x₁, x₂, x₃, hne₁₂, hne₁₃, hne₂₃, hc₁, hc₂, hc₃, h₁₂, h₁₃, h₂₃⟩
    exact ⟨clawEmbeddingOfEdges hne₁₂ hne₁₃ hne₂₃ hc₁ hc₂ hc₃ h₁₂ h₁₃ h₂₃⟩

/-- Absence of an induced `clawGraph` embedding is equivalent to `SimpleGraph.IsClawFree`. -/
theorem isEmpty_clawGraph_embedding_iff_isClawFree {V : Type*} (G : SimpleGraph V) :
    IsEmpty (clawGraph ↪g G) ↔ G.IsClawFree := by
  classical
  rw [← not_nonempty_iff, nonempty_clawGraph_embedding_iff, isClawFree_iff]
  refine ⟨fun h v t hsub hnt ↦ ?_, fun h ⟨c, x₁, x₂, x₃, h12, h13, h23, hc1, hc2, hc3,
      hn12, hn13, hn23⟩ ↦ ?_⟩
  · obtain ⟨x₁, x₂, x₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hnt.card_eq
    have hx1 : x₁ ∈ ({x₁, x₂, x₃} : Finset V) := by simp
    have hx2 : x₂ ∈ ({x₁, x₂, x₃} : Finset V) := by simp
    have hx3 : x₃ ∈ ({x₁, x₂, x₃} : Finset V) := by simp
    exact h ⟨v, x₁, x₂, x₃, h12, h13, h23, hsub hx1, hsub hx2, hsub hx3,
      hnt.isIndepSet hx1 hx2 h12, hnt.isIndepSet hx1 hx3 h13, hnt.isIndepSet hx2 hx3 h23⟩
  · let t : Finset V := {x₁, x₂, x₃}
    have ht_card : t.card = 3 := Finset.card_eq_three.mpr ⟨x₁, x₂, x₃, h12, h13, h23, rfl⟩
    have ht_sub : (t : Set V) ⊆ G.neighborSet c := by
      rintro z hz; simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have ht_ind : G.IsIndepSet (t : Set V) := by
      rintro u hu w hw huw
      simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hw
      rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
      exacts [absurd rfl huw, hn12, hn13, fun hadj ↦ hn12 hadj.symm, absurd rfl huw, hn23,
        fun hadj ↦ hn13 hadj.symm, fun hadj ↦ hn23 hadj.symm, absurd rfl huw]
    exact h c t ht_sub ⟨ht_ind, ht_card⟩

end StarsAndClaw

/-! ### 2. Minimal Non-Split Edge-Contractible Forbidden Graphs -/

section FigureOneGraphs

private lemma connected_join_of_nonempty {V W : Type*} [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) : (G.join H).Connected := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have hreach : ∀ x : V ⊕ W, (G.join H).Reachable (.inl v₀) x := by
    rintro (v | w)
    · exact ((join_adj_inl_inr (G := G) (H := H) v₀ w₀).reachable).trans
        ((join_adj_inr_inl (G := G) (H := H) w₀ v).reachable)
    · exact (join_adj_inl_inr (G := G) (H := H) v₀ w).reachable
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

/-- The 4-wheel $H_2 = W_4 = E_1 \vee C_4$ on `Fin 1 ⊕ Fin 4`. -/
@[expose] def wheelFourGraph : SimpleGraph (Fin 1 ⊕ Fin 4) :=
  (⊥ : SimpleGraph (Fin 1)).join (cycleGraph 4)

/-- Definitional expansion of `wheelFourGraph`. -/
lemma wheelFourGraph_def :
    wheelFourGraph = (⊥ : SimpleGraph (Fin 1)).join (cycleGraph 4) := rfl

/-- Adjacency characterization of `wheelFourGraph`. -/
@[simp, grind =]
lemma wheelFourGraph_adj (x y : Fin 1 ⊕ Fin 4) :
    wheelFourGraph.Adj x y ↔
      (∃ u v : Fin 4, x = .inr u ∧ y = .inr v ∧ (cycleGraph 4).Adj u v) ∨
        (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft) := by
  cases x <;> cases y <;> simp [wheelFourGraph_def]

/-- Decidable adjacency instance for `wheelFourGraph`. -/
scoped instance instDecidableRelWheelFourGraphAdj : DecidableRel wheelFourGraph.Adj
  | .inl _, .inl _ => isFalse (by simp)
  | .inl _, .inr _ => isTrue (by simp)
  | .inr _, .inl _ => isTrue (by simp)
  | .inr u, .inr v => decidable_of_iff' ((cycleGraph 4).Adj u v) (by simp)

/-- Canonical graph isomorphism between `wheelFourGraph` and `SimpleGraph.wheelGraph 4`. -/
@[expose] def wheelFourGraphIsoWheelGraph : wheelFourGraph ≃g wheelGraph 4 where
  toFun
    | .inl _ => none
    | .inr j => some j
  invFun
    | none => .inl 0
    | some j => .inr j
  left_inv
    | .inl i => congrArg Sum.inl (Subsingleton.elim 0 i)
    | .inr _ => rfl
  right_inv
    | none => rfl
    | some _ => rfl
  map_rel_iff' {x y} := by
    cases x <;> cases y <;> simp [wheelGraph_adj]

@[simp]
lemma wheelFourGraphIsoWheelGraph_apply_inl (i : Fin 1) :
    wheelFourGraphIsoWheelGraph (.inl i) = none := rfl

@[simp]
lemma wheelFourGraphIsoWheelGraph_apply_inr (j : Fin 4) :
    wheelFourGraphIsoWheelGraph (.inr j) = some j := rfl

@[simp]
lemma wheelFourGraphIsoWheelGraph_symm_apply_none :
    wheelFourGraphIsoWheelGraph.symm none = .inl 0 := rfl

@[simp]
lemma wheelFourGraphIsoWheelGraph_symm_apply_some (j : Fin 4) :
    wheelFourGraphIsoWheelGraph.symm (some j) = .inr j := rfl

/-- The 4-wheel `wheelFourGraph` is connected. -/
theorem connected_wheelFourGraph : wheelFourGraph.Connected :=
  connected_join_of_nonempty ⊥ (cycleGraph 4)

/-- The graph $H_3 = E_2 \vee C_4$ on `Fin 2 ⊕ Fin 4`. -/
@[expose] def twoJoinCycleFourGraph : SimpleGraph (Fin 2 ⊕ Fin 4) :=
  (⊥ : SimpleGraph (Fin 2)).join (cycleGraph 4)

/-- Definitional expansion of `twoJoinCycleFourGraph`. -/
lemma twoJoinCycleFourGraph_def :
    twoJoinCycleFourGraph = (⊥ : SimpleGraph (Fin 2)).join (cycleGraph 4) := rfl

/-- Adjacency characterization of `twoJoinCycleFourGraph`. -/
@[simp, grind =]
lemma twoJoinCycleFourGraph_adj (x y : Fin 2 ⊕ Fin 4) :
    twoJoinCycleFourGraph.Adj x y ↔
      (∃ u v : Fin 4, x = .inr u ∧ y = .inr v ∧ (cycleGraph 4).Adj u v) ∨
        (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft) := by
  cases x <;> cases y <;> simp [twoJoinCycleFourGraph_def]

/-- Decidable adjacency instance for `twoJoinCycleFourGraph`. -/
scoped instance instDecidableRelTwoJoinCycleFourGraphAdj : DecidableRel twoJoinCycleFourGraph.Adj
  | .inl _, .inl _ => isFalse (by simp)
  | .inl _, .inr _ => isTrue (by simp)
  | .inr _, .inl _ => isTrue (by simp)
  | .inr u, .inr v => decidable_of_iff' ((cycleGraph 4).Adj u v) (by simp)

/-- The graph `twoJoinCycleFourGraph` is connected. -/
theorem connected_twoJoinCycleFourGraph : twoJoinCycleFourGraph.Connected :=
  connected_join_of_nonempty ⊥ (cycleGraph 4)

/-- The hammer graph on `Fin 5`: triangle `{2, 3, 4}` with pendant path `0 - 1 - 2` attached at
vertex `2`. -/
@[expose] def hammerGraph : SimpleGraph (Fin 5) where
  Adj i j :=
    s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨
      s(i, j) = s(2, 3) ∨ s(i, j) = s(3, 4) ∨ s(i, j) = s(2, 4)
  symm.symm _ _ h := by simpa only [Sym2.eq_swap] using h
  loopless.irrefl i h := by fin_cases i <;> revert h <;> decide

/-- Definitional expansion of adjacency in `hammerGraph`. -/
lemma hammerGraph_def (i j : Fin 5) :
    hammerGraph.Adj i j =
      (s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨
        s(i, j) = s(2, 3) ∨ s(i, j) = s(3, 4) ∨ s(i, j) = s(2, 4)) := rfl

/-- Adjacency characterization of `hammerGraph`. -/
@[simp, grind =]
lemma hammerGraph_adj (i j : Fin 5) :
    hammerGraph.Adj i j ↔
      s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨
        s(i, j) = s(2, 3) ∨ s(i, j) = s(3, 4) ∨ s(i, j) = s(2, 4) := Iff.rfl

/-- Decidable adjacency instance for `hammerGraph`. -/
scoped instance instDecidableRelHammerGraphAdj : DecidableRel hammerGraph.Adj :=
  fun i j ↦ decidable_of_iff' _ (hammerGraph_adj i j)

/-- Construct an induced embedding `hammerGraph ↪g G` from five vertices with the five hammer
edges `{0,1}, {1,2}, {2,3}, {3,4}, {2,4}` and five non-edges. -/
@[expose] def hammerEmbeddingOfEdges {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h24 : G.Adj v₂ v₄)
    (h02 : ¬ G.Adj v₀ v₂) (h03 : ¬ G.Adj v₀ v₃) (h04 : ¬ G.Adj v₀ v₄)
    (h13 : ¬ G.Adj v₁ v₃) (h14 : ¬ G.Adj v₁ v₄) :
    hammerGraph ↪g G :=
  let fn : Fin 5 → V | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄
  have hrel : ∀ i j : Fin 5, G.Adj (fn i) (fn j) ↔ hammerGraph.Adj i j := by
    intro i j
    suffices hlt : ∀ a b : Fin 5, a < b → (G.Adj (fn a) (fn b) ↔ hammerGraph.Adj a b) by
      rcases lt_trichotomy i j with h | rfl | h
      · exact hlt i j h
      · simp
      · rw [G.adj_comm, hammerGraph.adj_comm]; exact hlt j i h
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [fn] <;>
      first
      | exact absurd hab (by decide)
      | exact iff_of_true (by assumption) (by decide)
      | exact iff_of_false (by assumption) (by decide)
  { toFun := fn
    inj' x y hxy := (by decide : ∀ i j : Fin 5,
        (∀ k : Fin 5, hammerGraph.Adj i k ↔ hammerGraph.Adj j k) → i = j) x y fun z ↦ by
      rw [← hrel x z, ← hrel y z, hxy]
    map_rel_iff' := hrel _ _ }

/-- The hammer graph `hammerGraph` is connected. -/
theorem connected_hammerGraph : hammerGraph.Connected := by
  have h01 : hammerGraph.Adj 0 1 := by decide
  have h12 : hammerGraph.Adj 1 2 := by decide
  have h23 : hammerGraph.Adj 2 3 := by decide
  have h24 : hammerGraph.Adj 2 4 := by decide
  have hreach : ∀ v : Fin 5, hammerGraph.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact .refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · exact (h01.reachable.trans h12.reachable).trans h24.reachable
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- The butterfly graph on `Fin 5`: triangles `{0, 1, 2}` and `{2, 3, 4}` sharing vertex `2`. -/
@[expose] def butterflyGraph : SimpleGraph (Fin 5) where
  Adj i j :=
    s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(0, 2) ∨
      s(i, j) = s(2, 3) ∨ s(i, j) = s(3, 4) ∨ s(i, j) = s(2, 4)
  symm.symm _ _ h := by simpa only [Sym2.eq_swap] using h
  loopless.irrefl i h := by fin_cases i <;> revert h <;> decide

/-- Definitional expansion of adjacency in `butterflyGraph`. -/
lemma butterflyGraph_def (i j : Fin 5) :
    butterflyGraph.Adj i j =
      (s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(0, 2) ∨
        s(i, j) = s(2, 3) ∨ s(i, j) = s(3, 4) ∨ s(i, j) = s(2, 4)) := rfl

/-- Adjacency characterization of `butterflyGraph`. -/
@[simp, grind =]
lemma butterflyGraph_adj (i j : Fin 5) :
    butterflyGraph.Adj i j ↔
      s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(0, 2) ∨
        s(i, j) = s(2, 3) ∨ s(i, j) = s(3, 4) ∨ s(i, j) = s(2, 4) := Iff.rfl

/-- Decidable adjacency instance for `butterflyGraph`. -/
scoped instance instDecidableRelButterflyGraphAdj : DecidableRel butterflyGraph.Adj :=
  fun i j ↦ decidable_of_iff' _ (butterflyGraph_adj i j)

/-- Construct an induced embedding `butterflyGraph ↪g G` from five vertices with the six
butterfly edges `{0,1}, {1,2}, {0,2}, {2,3}, {3,4}, {2,4}` and four cross non-edges. -/
@[expose] def butterflyEmbeddingOfEdges {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h02 : G.Adj v₀ v₂)
    (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄) (h24 : G.Adj v₂ v₄)
    (h03 : ¬ G.Adj v₀ v₃) (h04 : ¬ G.Adj v₀ v₄)
    (h13 : ¬ G.Adj v₁ v₃) (h14 : ¬ G.Adj v₁ v₄) :
    butterflyGraph ↪g G :=
  let fn : Fin 5 → V | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄
  have hrel : ∀ i j : Fin 5, G.Adj (fn i) (fn j) ↔ butterflyGraph.Adj i j := by
    intro i j
    suffices hlt : ∀ a b : Fin 5, a < b → (G.Adj (fn a) (fn b) ↔ butterflyGraph.Adj a b) by
      rcases lt_trichotomy i j with h | rfl | h
      · exact hlt i j h
      · simp
      · rw [G.adj_comm, butterflyGraph.adj_comm]; exact hlt j i h
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [fn] <;>
      first
      | exact absurd hab (by decide)
      | exact iff_of_true (by assumption) (by decide)
      | exact iff_of_false (by assumption) (by decide)
  { toFun := fn
    inj' x y hxy := (by decide : ∀ i j : Fin 5,
        (∀ k : Fin 5, butterflyGraph.Adj i k ↔ butterflyGraph.Adj j k) → i = j) x y fun z ↦ by
      rw [← hrel x z, ← hrel y z, hxy]
    map_rel_iff' := hrel _ _ }

/-- The butterfly graph `butterflyGraph` is connected. -/
theorem connected_butterflyGraph : butterflyGraph.Connected := by
  have h20 : butterflyGraph.Adj 2 0 := by decide
  have h21 : butterflyGraph.Adj 2 1 := by decide
  have h23 : butterflyGraph.Adj 2 3 := by decide
  have h24 : butterflyGraph.Adj 2 4 := by decide
  have hreach : ∀ v : Fin 5, butterflyGraph.Reachable 2 v := fun v ↦ by
    fin_cases v
    · exact h20.reachable
    · exact h21.reachable
    · exact .refl _
    · exact h23.reachable
    · exact h24.reachable
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- Predicate characterizing the seven minimal non-split edge-contractible graph families:
$K_{2,l}$ ($l \ge 2$), $W_4$, $E_2 \vee C_4$, $2K_2$, $P_5$, `hammerGraph`, and `butterflyGraph`. -/
@[expose] def IsFigureOneGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  (∃ l ≥ 2, Nonempty (G ≃g completeBipartiteGraph (Fin 2) (Fin l))) ∨
    Nonempty (G ≃g wheelFourGraph) ∨
    Nonempty (G ≃g twoJoinCycleFourGraph) ∨
    Nonempty (G ≃g twoK2Graph) ∨
    Nonempty (G ≃g pathGraph 5) ∨
    Nonempty (G ≃g hammerGraph) ∨
    Nonempty (G ≃g butterflyGraph)

/-- Definitional expansion of `IsFigureOneGraph`. -/
lemma isFigureOneGraph_def {V : Type*} (G : SimpleGraph V) :
    IsFigureOneGraph G =
      ((∃ l ≥ 2, Nonempty (G ≃g completeBipartiteGraph (Fin 2) (Fin l))) ∨
        Nonempty (G ≃g wheelFourGraph) ∨
        Nonempty (G ≃g twoJoinCycleFourGraph) ∨
        Nonempty (G ≃g twoK2Graph) ∨
        Nonempty (G ≃g pathGraph 5) ∨
        Nonempty (G ≃g hammerGraph) ∨
        Nonempty (G ≃g butterflyGraph)) := rfl

/-- Logical characterization of `IsFigureOneGraph`. -/
@[simp, grind =]
lemma isFigureOneGraph_iff {V : Type*} (G : SimpleGraph V) :
    IsFigureOneGraph G ↔
      (∃ l ≥ 2, Nonempty (G ≃g completeBipartiteGraph (Fin 2) (Fin l))) ∨
        Nonempty (G ≃g wheelFourGraph) ∨
        Nonempty (G ≃g twoJoinCycleFourGraph) ∨
        Nonempty (G ≃g twoK2Graph) ∨
        Nonempty (G ≃g pathGraph 5) ∨
        Nonempty (G ≃g hammerGraph) ∨
        Nonempty (G ≃g butterflyGraph) := Iff.rfl

private lemma iso_nonempty_congr {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph U} (e : G ≃g H) : Nonempty (G ≃g K) ↔ Nonempty (H ≃g K) :=
  ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

/-- Graph isomorphisms preserve and reflect `IsFigureOneGraph`. -/
theorem Iso.isFigureOneGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsFigureOneGraph G ↔ IsFigureOneGraph H := by
  rw [Papers.arxiv_2107_10660.isFigureOneGraph_iff,
    Papers.arxiv_2107_10660.isFigureOneGraph_iff]
  simp_rw [iso_nonempty_congr e]

end FigureOneGraphs

/-! ### 3. Induced Embedding Constructors -/

section Embeddings

/-- Construct an induced embedding `twoK2Graph ↪g G` from two edges `{a, b}` and `{c, d}` with no
cross-edges between `{a, b}` and `{c, d}`. -/
@[expose] def twoK2EmbeddingOfEdges {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hbc : ¬ G.Adj b c) (hbd : ¬ G.Adj b d) :
    twoK2Graph ↪g G :=
  let fn : Fin 2 ⊕ Fin 2 → V | .inl 0 => a | .inl 1 => b | .inr 0 => c | .inr 1 => d
  have hrel : ∀ x y : Fin 2 ⊕ Fin 2, G.Adj (fn x) (fn y) ↔ twoK2Graph.Adj x y := by
    have hba := hab.symm
    have hdc := hcd.symm
    have hca : ¬ G.Adj c a := fun h ↦ hac h.symm
    have hda : ¬ G.Adj d a := fun h ↦ had h.symm
    have hcb : ¬ G.Adj c b := fun h ↦ hbc h.symm
    have hdb : ¬ G.Adj d b := fun h ↦ hbd h.symm
    intro x y
    rcases x with u | u <;> rcases y with v | v <;> fin_cases u <;> fin_cases v <;>
      dsimp only [fn] <;>
      first
      | exact iff_of_false (G.loopless.irrefl _) (by decide)
      | exact iff_of_true (by assumption) (by decide)
      | exact iff_of_false (by assumption) (by decide)
  { toFun := fn
    inj' x y hxy := (by decide : ∀ u v : Fin 2 ⊕ Fin 2,
        (∀ z : Fin 2 ⊕ Fin 2, twoK2Graph.Adj u z ↔ twoK2Graph.Adj v z) → u = v) x y fun z ↦ by
      rw [← hrel x z, ← hrel y z, hxy]
    map_rel_iff' := hrel _ _ }

/-- Construct an induced embedding `cycleGraph 4 ↪g G` from four vertices `(v₀, v₁, v₂, v₃)` with
distinct diagonals, four cycle edges, and two diagonal non-edges. -/
@[expose] def cycleFourEmbeddingOfEdges {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ : V}
    (hne02 : v₀ ≠ v₂) (hne13 : v₁ ≠ v₃)
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h30 : G.Adj v₃ v₀)
    (h02 : ¬ G.Adj v₀ v₂) (h13 : ¬ G.Adj v₁ v₃) :
    cycleGraph 4 ↪g G :=
  let fn : Fin 4 → V | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃
  { toFun := fn
    inj' := fun i j heq ↦ by
      fin_cases i <;> fin_cases j <;> dsimp only [fn] at heq <;>
        first
        | rfl
        | exact absurd heq (by first
          | exact h01.ne | exact h01.ne.symm | exact h12.ne | exact h12.ne.symm
          | exact h23.ne | exact h23.ne.symm | exact h30.ne | exact h30.ne.symm
          | exact hne02 | exact hne02.symm | exact hne13 | exact hne13.symm)
    map_rel_iff' := by
      have h03 := h30.symm
      intro i j
      suffices hlt : ∀ a b : Fin 4, a < b → (G.Adj (fn a) (fn b) ↔ (cycleGraph 4).Adj a b) by
        rcases lt_trichotomy i j with h | rfl | h
        · exact hlt i j h
        · simp
        · rw [G.adj_comm, (cycleGraph 4).adj_comm]; exact hlt j i h
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp only [fn] <;>
        first
        | exact absurd hab (by decide)
        | exact iff_of_true (by assumption) (by decide)
        | exact iff_of_false (by assumption) (by decide) }

/-- Construct an induced embedding `cycleGraph 5 ↪g G` from five vertices `(v₀, v₁, v₂, v₃, v₄)`
with five cycle edges and all five non-consecutive non-edges. -/
@[expose] def cycleFiveEmbeddingOfEdges {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀)
    (h02 : ¬ G.Adj v₀ v₂) (h03 : ¬ G.Adj v₀ v₃) (h13 : ¬ G.Adj v₁ v₃)
    (h14 : ¬ G.Adj v₁ v₄) (h24 : ¬ G.Adj v₂ v₄) :
    cycleGraph 5 ↪g G :=
  let fn : Fin 5 → V | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄
  have h04 := h40.symm
  have hrel : ∀ i j : Fin 5, G.Adj (fn i) (fn j) ↔ (cycleGraph 5).Adj i j := by
    intro i j
    suffices hlt : ∀ a b : Fin 5, a < b → (G.Adj (fn a) (fn b) ↔ (cycleGraph 5).Adj a b) by
      rcases lt_trichotomy i j with h | rfl | h
      · exact hlt i j h
      · simp
      · rw [G.adj_comm, (cycleGraph 5).adj_comm]; exact hlt j i h
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [fn] <;>
      first
      | exact absurd hab (by decide)
      | exact iff_of_true (by assumption) (by decide)
      | exact iff_of_false (by assumption) (by decide)
  { toFun := fn
    inj' x y hxy := (by decide : ∀ i j : Fin 5,
        (∀ k : Fin 5, (cycleGraph 5).Adj i k ↔ (cycleGraph 5).Adj j k) → i = j) x y fun z ↦ by
      rw [← hrel x z, ← hrel y z, hxy]
    map_rel_iff' := hrel _ _ }

/-- Construct an induced embedding `cycleGraph 6 ↪g G` from six vertices with six cycle edges and
all nine chord non-edges. -/
@[expose] def cycleSixEmbeddingOfEdges {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h45 : G.Adj v₄ v₅) (h50 : G.Adj v₅ v₀)
    (h02 : ¬ G.Adj v₀ v₂) (h03 : ¬ G.Adj v₀ v₃) (h04 : ¬ G.Adj v₀ v₄)
    (h13 : ¬ G.Adj v₁ v₃) (h14 : ¬ G.Adj v₁ v₄) (h15 : ¬ G.Adj v₁ v₅)
    (h24 : ¬ G.Adj v₂ v₄) (h25 : ¬ G.Adj v₂ v₅) (h35 : ¬ G.Adj v₃ v₅) :
    cycleGraph 6 ↪g G :=
  let fn : Fin 6 → V | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄ | 5 => v₅
  have h05 := h50.symm
  have hrel : ∀ i j : Fin 6, G.Adj (fn i) (fn j) ↔ (cycleGraph 6).Adj i j := by
    intro i j
    suffices hlt : ∀ a b : Fin 6, a < b → (G.Adj (fn a) (fn b) ↔ (cycleGraph 6).Adj a b) by
      rcases lt_trichotomy i j with h | rfl | h
      · exact hlt i j h
      · simp
      · rw [G.adj_comm, (cycleGraph 6).adj_comm]; exact hlt j i h
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [fn] <;>
      first
      | exact absurd hab (by decide)
      | exact iff_of_true (by assumption) (by decide)
      | exact iff_of_false (by assumption) (by decide)
  { toFun := fn
    inj' x y hxy := by
      have htwin : ∀ z : Fin 6, (cycleGraph 6).Adj x z ↔ (cycleGraph 6).Adj y z := fun z ↦ by
        rw [← hrel x z, ← hrel y z, hxy]
      fin_cases x <;> fin_cases y <;>
        first
        | rfl
        | exact absurd (htwin 0) (by decide)
        | exact absurd (htwin 1) (by decide)
        | exact absurd (htwin 2) (by decide)
        | exact absurd (htwin 3) (by decide)
    map_rel_iff' := hrel _ _ }

end Embeddings

/-! ### 4. Properties of Figure 1 Graphs -/

section FigureOneProperties

/-- Every complete bipartite graph `completeBipartiteGraph (Fin 2) (Fin l)` is $2K_2$-free. -/
theorem isEmpty_twoK2Graph_completeBipartite_fin_two (l : ℕ) :
    IsEmpty (twoK2Graph ↪g completeBipartiteGraph (Fin 2) (Fin l)) := by
  refine ⟨fun f ↦ ?_⟩
  have hab := f.map_adj_iff.mpr (twoK2Graph_adj_inl.mpr (by decide : (0 : Fin 2) ≠ 1))
  have hcd := f.map_adj_iff.mpr (twoK2Graph_adj_inr.mpr (by decide : (0 : Fin 2) ≠ 1))
  have hac : ¬ (completeBipartiteGraph (Fin 2) (Fin l)).Adj (f (.inl 0)) (f (.inr 0)) :=
    mt f.map_adj_iff.mp (not_twoK2Graph_adj_inl_inr 0 0)
  have had : ¬ (completeBipartiteGraph (Fin 2) (Fin l)).Adj (f (.inl 0)) (f (.inr 1)) :=
    mt f.map_adj_iff.mp (not_twoK2Graph_adj_inl_inr 0 1)
  have hbc : ¬ (completeBipartiteGraph (Fin 2) (Fin l)).Adj (f (.inl 1)) (f (.inr 0)) :=
    mt f.map_adj_iff.mp (not_twoK2Graph_adj_inl_inr 1 0)
  have hbd : ¬ (completeBipartiteGraph (Fin 2) (Fin l)).Adj (f (.inl 1)) (f (.inr 1)) :=
    mt f.map_adj_iff.mp (not_twoK2Graph_adj_inl_inr 1 1)
  simp only [completeBipartiteGraph_adj] at hab hcd hac had hbc hbd
  rcases hab with ⟨haL, hbR⟩ | ⟨haR, hbL⟩ <;> rcases hcd with ⟨hcL, hdR⟩ | ⟨hcR, hdL⟩
  · exact had (Or.inl ⟨haL, hdR⟩)
  · exact hac (Or.inl ⟨haL, hcR⟩)
  · exact hbd (Or.inl ⟨hbL, hdR⟩)
  · exact hbc (Or.inl ⟨hbL, hcR⟩)

private lemma isEmpty_twoK2Graph_bot_join {V W : Type*} {H : SimpleGraph W}
    (hH : IsEmpty (twoK2Graph ↪g H)) :
    IsEmpty (twoK2Graph ↪g (⊥ : SimpleGraph V).join H) := by
  refine ⟨fun f ↦ ?_⟩
  have not_inl : ∀ (u : Fin 2 ⊕ Fin 2) (v₁ v₂ : Fin 2 ⊕ Fin 2),
      twoK2Graph.Adj v₁ v₂ → ¬ twoK2Graph.Adj u v₁ → ¬ twoK2Graph.Adj u v₂ →
      ∀ x : V, f u ≠ .inl x := by
    intro u v₁ v₂ hv₁₂ huv₁ huv₂ x hux
    have hnv₁ : ¬ ((⊥ : SimpleGraph V).join H).Adj (f u) (f v₁) := mt f.map_adj_iff.mp huv₁
    have hnv₂ : ¬ ((⊥ : SimpleGraph V).join H).Adj (f u) (f v₂) := mt f.map_adj_iff.mp huv₂
    have hv₁₂' : ((⊥ : SimpleGraph V).join H).Adj (f v₁) (f v₂) := f.map_adj_iff.mpr hv₁₂
    rw [hux] at hnv₁ hnv₂
    cases hv₁ : f v₁ with
    | inl y₁ =>
      cases hv₂ : f v₂ with
      | inl y₂ =>
        rw [hv₁, hv₂, join_adj_inl] at hv₁₂'
        exact (bot_adj y₁ y₂).mp hv₁₂'
      | inr w₂ =>
        rw [hv₂] at hnv₂
        exact hnv₂ (join_adj_inl_inr x w₂)
    | inr w₁ =>
      rw [hv₁] at hnv₁
      exact hnv₁ (join_adj_inl_inr x w₁)
  have hmem : ∀ z : Fin 2 ⊕ Fin 2, ∃ w : W, f z = .inr w := by
    intro z
    rcases z with i | i
    · have := not_inl (.inl i) (.inr 0) (.inr 1)
        (twoK2Graph_adj_inr.mpr (by decide : (0 : Fin 2) ≠ 1))
        (not_twoK2Graph_adj_inl_inr i 0) (not_twoK2Graph_adj_inl_inr i 1)
      cases hfz : f (.inl i) with
      | inl x => exact absurd hfz (this x)
      | inr w => exact ⟨w, rfl⟩
    · have := not_inl (.inr i) (.inl 0) (.inl 1)
        (twoK2Graph_adj_inl.mpr (by decide : (0 : Fin 2) ≠ 1))
        (not_twoK2Graph_adj_inr_inl i 0) (not_twoK2Graph_adj_inr_inl i 1)
      cases hfz : f (.inr i) with
      | inl x => exact absurd hfz (this x)
      | inr w => exact ⟨w, rfl⟩
  let fn : Fin 2 ⊕ Fin 2 → W := fun z ↦ (hmem z).choose
  have hrel : ∀ z₁ z₂ : Fin 2 ⊕ Fin 2, H.Adj (fn z₁) (fn z₂) ↔ twoK2Graph.Adj z₁ z₂ := by
    intro z₁ z₂
    rw [← join_adj_inr (G := (⊥ : SimpleGraph V)) (H := H),
      ← (hmem z₁).choose_spec, ← (hmem z₂).choose_spec, f.map_adj_iff]
  let g : twoK2Graph ↪g H :=
    { toFun := fn
      inj' := fun z₁ z₂ h ↦ f.injective ((hmem z₁).choose_spec.trans
        (congrArg Sum.inr h |>.trans (hmem z₂).choose_spec.symm))
      map_rel_iff' := hrel _ _ }
  exact hH.false g

/-- The 4-wheel `wheelFourGraph` ($H_2 = W_4$) is $2K_2$-free. -/
theorem isEmpty_twoK2Graph_wheelFourGraph : IsEmpty (twoK2Graph ↪g wheelFourGraph) :=
  isEmpty_twoK2Graph_bot_join isEmpty_twoK2Graph_embedding_cycleGraph_four

/-- The graph `twoJoinCycleFourGraph` ($H_3 = E_2 \vee C_4$) is $2K_2$-free. -/
theorem isEmpty_twoK2Graph_twoJoinCycleFourGraph :
    IsEmpty (twoK2Graph ↪g twoJoinCycleFourGraph) :=
  isEmpty_twoK2Graph_bot_join isEmpty_twoK2Graph_embedding_cycleGraph_four

/-- If `IsFigureOneGraph G` holds and `G` contains an induced $2K_2$, then `G` is isomorphic to one
of `twoK2Graph`, `pathGraph 5`, `hammerGraph`, or `butterflyGraph`. -/
theorem isFigureOneGraph_narrow_of_nonempty_twoK2Graph {V : Type*} {G : SimpleGraph V}
    (hFig : IsFigureOneGraph G) (h2K2 : Nonempty (twoK2Graph ↪g G)) :
    Nonempty (G ≃g twoK2Graph) ∨ Nonempty (G ≃g pathGraph 5) ∨
      Nonempty (G ≃g hammerGraph) ∨ Nonempty (G ≃g butterflyGraph) := by
  obtain ⟨f⟩ := h2K2
  rcases (isFigureOneGraph_iff G).mp hFig with
    ⟨l, _, ⟨e⟩⟩ | h | h | h | h | h | h
  · exact ((isEmpty_twoK2Graph_completeBipartite_fin_two l).false (e.toEmbedding.comp f)).elim
  · obtain ⟨e⟩ := h
    exact (isEmpty_twoK2Graph_wheelFourGraph.false (e.toEmbedding.comp f)).elim
  · obtain ⟨e⟩ := h
    exact (isEmpty_twoK2Graph_twoJoinCycleFourGraph.false (e.toEmbedding.comp f)).elim
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- `twoK2Graph` ($H_4$) is not $2K_2$-free. -/
theorem not_isEmpty_twoK2Graph_twoK2Graph : ¬ IsEmpty (twoK2Graph ↪g twoK2Graph) :=
  not_isEmpty_iff.mpr ⟨Embedding.refl⟩

/-- `pathGraph 5` ($H_5 = P_5$) is not $2K_2$-free. -/
theorem not_isEmpty_twoK2Graph_pathGraph_five : ¬ IsEmpty (twoK2Graph ↪g pathGraph 5) :=
  not_isEmpty_iff.mpr ⟨twoK2EmbeddingOfEdges
    (a := (0 : Fin 5)) (b := 1) (c := 3) (d := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- `hammerGraph` ($H_6$) is not $2K_2$-free. -/
theorem not_isEmpty_twoK2Graph_hammerGraph : ¬ IsEmpty (twoK2Graph ↪g hammerGraph) :=
  not_isEmpty_iff.mpr ⟨twoK2EmbeddingOfEdges
    (a := (0 : Fin 5)) (b := 1) (c := 3) (d := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- `butterflyGraph` ($H_7$) is not $2K_2$-free. -/
theorem not_isEmpty_twoK2Graph_butterflyGraph : ¬ IsEmpty (twoK2Graph ↪g butterflyGraph) :=
  not_isEmpty_iff.mpr ⟨twoK2EmbeddingOfEdges
    (a := (0 : Fin 5)) (b := 1) (c := 3) (d := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private lemma indepNum_join_eq {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).indepNum = max G.indepNum H.indepNum := by
  rw [← cliqueNum_compl, compl_join_eq_sum_compl, cliqueNum_sum, cliqueNum_compl, cliqueNum_compl]

private lemma indepNum_bot_fin (n : ℕ) : (⊥ : SimpleGraph (Fin n)).indepNum = n := by
  rw [← cliqueNum_compl, compl_bot, cliqueNum_top, Nat.card_fin]

/-- Exact independence number of `completeBipartiteGraph (Fin 2) (Fin l)`: it equals `max 2 l`. -/
theorem indepNum_completeBipartite_fin_two (l : ℕ) :
    (completeBipartiteGraph (Fin 2) (Fin l)).indepNum = max 2 l := by
  have heq : completeBipartiteGraph (Fin 2) (Fin l) =
      (⊥ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin l)) := by
    ext (u | u) (v | v) <;> simp
  rw [heq, indepNum_join_eq, indepNum_bot_fin, indepNum_bot_fin]

/-- For $l = 2$, $K_{2,2}$ has independence number at most `2`. -/
theorem indepNum_completeBipartite_fin_two_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).indepNum ≤ 2 := by
  rw [indepNum_completeBipartite_fin_two]
  decide

/-- For $l \ge 2$, if $\alpha(K_{2,l}) \ge 3$, then `completeBipartiteGraph (Fin 2) (Fin l)`
contains an induced claw `clawGraph`. -/
theorem not_isEmpty_clawGraph_completeBipartite_fin_two {l : ℕ} (hl : 2 ≤ l)
    (hind : 3 ≤ (completeBipartiteGraph (Fin 2) (Fin l)).indepNum) :
    ¬ IsEmpty (clawGraph ↪g completeBipartiteGraph (Fin 2) (Fin l)) := by
  rcases Nat.eq_or_lt_of_le hl with rfl | hgt
  · exact absurd (hind.trans indepNum_completeBipartite_fin_two_two) (by decide)
  · refine not_isEmpty_iff.mpr ⟨clawEmbeddingOfEdges
      (c := (Sum.inl 0 : Fin 2 ⊕ Fin l))
      (x₁ := Sum.inr ⟨0, by omega⟩) (x₂ := Sum.inr ⟨1, by omega⟩) (x₃ := Sum.inr ⟨2, by omega⟩)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)⟩

private lemma indepNum_cycleGraph_four_le_two : (cycleGraph 4).indepNum ≤ 2 := by
  obtain ⟨s, hs⟩ := (cycleGraph 4).exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  have hsub : s ⊆ ({0, 1} : Finset (Fin 4)) ∪ ({2, 3} : Finset (Fin 4)) := by
    intro x _
    fin_cases x <;> decide
  have hc01 : (s ∩ {0, 1}).card ≤ 1 := by
    by_contra! hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    have ha01 : a = 0 ∨ a = 1 := by simpa using (Finset.mem_inter.mp ha).2
    have hb01 : b = 0 ∨ b = 1 := by simpa using (Finset.mem_inter.mp hb).2
    have hadj : (cycleGraph 4).Adj a b := by
      rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl
      · exact absurd rfl hab
      · decide
      · decide
      · exact absurd rfl hab
    exact hs.isIndepSet (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 hab hadj
  have hc23 : (s ∩ {2, 3}).card ≤ 1 := by
    by_contra! hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    have ha23 : a = 2 ∨ a = 3 := by simpa using (Finset.mem_inter.mp ha).2
    have hb23 : b = 2 ∨ b = 3 := by simpa using (Finset.mem_inter.mp hb).2
    have hadj : (cycleGraph 4).Adj a b := by
      rcases ha23 with rfl | rfl <;> rcases hb23 with rfl | rfl
      · exact absurd rfl hab
      · decide
      · decide
      · exact absurd rfl hab
    exact hs.isIndepSet (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 hab hadj
  calc s.card
      = (s ∩ ({0, 1} ∪ {2, 3})).card := by rw [Finset.inter_eq_left.mpr hsub]
    _ = ((s ∩ {0, 1}) ∪ (s ∩ {2, 3})).card := by rw [Finset.inter_union_distrib_left]
    _ ≤ (s ∩ {0, 1}).card + (s ∩ {2, 3}).card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add hc01 hc23

/-- The 4-wheel `wheelFourGraph` ($H_2 = W_4$) has independence number at most `2`. -/
theorem indepNum_wheelFourGraph_le_two : wheelFourGraph.indepNum ≤ 2 := by
  rw [wheelFourGraph_def, indepNum_join_eq, indepNum_bot_fin]
  exact max_le (by omega) indepNum_cycleGraph_four_le_two

/-- The graph `twoJoinCycleFourGraph` ($H_3 = E_2 \vee C_4$) has independence number at most `2`. -/
theorem indepNum_twoJoinCycleFourGraph_le_two : twoJoinCycleFourGraph.indepNum ≤ 2 := by
  rw [twoJoinCycleFourGraph_def, indepNum_join_eq, indepNum_bot_fin]
  exact max_le (by omega) indepNum_cycleGraph_four_le_two

/-- Any ($2K_2$, claw)-free graph `G` with $\alpha(G) \ge 3$ satisfies `¬ IsFigureOneGraph G`. -/
theorem not_isFigureOneGraph_of_isEmpty_twoK2_claw_three_le_indepNum {V : Type*}
    {G : SimpleGraph V} (h2K2 : IsEmpty (twoK2Graph ↪g G))
    (hClaw : IsEmpty (clawGraph ↪g G)) (hAlpha : 3 ≤ G.indepNum) :
    ¬ IsFigureOneGraph G := by
  intro hFig
  rcases (isFigureOneGraph_iff G).mp hFig with
    ⟨l, hl, ⟨e⟩⟩ | h | h | h | h | h | h
  · have hAlpha' : 3 ≤ (completeBipartiteGraph (Fin 2) (Fin l)).indepNum := by
      rwa [← indepNum_congr e]
    refine not_isEmpty_clawGraph_completeBipartite_fin_two hl hAlpha' ⟨fun f ↦ ?_⟩
    exact hClaw.false (e.symm.toEmbedding.comp f)
  · obtain ⟨e⟩ := h
    have hAlpha' : 3 ≤ wheelFourGraph.indepNum := by rwa [← indepNum_congr e]
    exact absurd (hAlpha'.trans indepNum_wheelFourGraph_le_two) (by decide)
  · obtain ⟨e⟩ := h
    have hAlpha' : 3 ≤ twoJoinCycleFourGraph.indepNum := by rwa [← indepNum_congr e]
    exact absurd (hAlpha'.trans indepNum_twoJoinCycleFourGraph_le_two) (by decide)
  · obtain ⟨e⟩ := h
    exact not_isEmpty_twoK2Graph_twoK2Graph ⟨fun f ↦ h2K2.false (e.symm.toEmbedding.comp f)⟩
  · obtain ⟨e⟩ := h
    exact not_isEmpty_twoK2Graph_pathGraph_five ⟨fun f ↦ h2K2.false (e.symm.toEmbedding.comp f)⟩
  · obtain ⟨e⟩ := h
    exact not_isEmpty_twoK2Graph_hammerGraph ⟨fun f ↦ h2K2.false (e.symm.toEmbedding.comp f)⟩
  · obtain ⟨e⟩ := h
    exact not_isEmpty_twoK2Graph_butterflyGraph ⟨fun f ↦ h2K2.false (e.symm.toEmbedding.comp f)⟩

end FigureOneProperties

/-! ### 5. Contraction Helpers -/

section ContractionHelpers

/-- If `v ∉ C`, then the single-edge contraction projection `contractProj s(u, v)` is injective
on `C`. -/
theorem contractProj_injOn_of_notMem {V : Type*} {u v : V} {C : Set V} (hv : v ∉ C) :
    Set.InjOn (contractProj s(u, v)) C := by
  intro x hx y hy hxy
  rcases contractProj_eq_iff.mp hxy with rfl | hpair
  · rfl
  · rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact absurd hy hv
    · exact absurd hx hv

end ContractionHelpers

end Papers.arxiv_2107_10660
