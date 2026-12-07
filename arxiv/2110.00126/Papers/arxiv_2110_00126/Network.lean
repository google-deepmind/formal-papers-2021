module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Legat, Julien M. Hendrickx,
   "Path-Based Conditions for Local Network Identifiability -- Full Version", arXiv:2110.00126,
   https://arxiv.org/abs/2110.00126. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.UniformSpace.Matrix

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Instances.Matrix

/-!
# Dynamical Network Topology, Selection Matrices, and Transfer Resolvent

Formalization of Section 1 (Equation `(1)`, selection matrices $B, C$, known/unknown edge
decomposition $E^0, E^\Delta$, network matrix $G = G^0 + G^\Delta$, well-posedness, transfer
resolvent $T(G) = (I - G)^{-1}$, and closed-loop input-output matrix $C T(G) B$) of Antoine Legat
and Julien M. Hendrickx, *Path-Based Conditions for Local Network Identifiability -- Full Version*
(`arXiv:2110.00126v1`, 2021-09-30).

## Main declarations

- **Topology & selection matrices**: `Papers.arxiv_2110_00126.NetworkTopology`,
  `Papers.arxiv_2110_00126.KnownEdge`, `Papers.arxiv_2110_00126.UnknownEdge`,
  `Papers.arxiv_2110_00126.NetworkTopology.totalDigraph`, `Papers.arxiv_2110_00126.TotalEdge`,
  `Papers.arxiv_2110_00126.totalEdgeEquivSum`, `Papers.arxiv_2110_00126.excitationMatrix`,
  `Papers.arxiv_2110_00126.excitationMatrix_rank`,
  `Papers.arxiv_2110_00126.mulVec_injective_excitationMatrix`,
  `Papers.arxiv_2110_00126.measurementMatrix`, `Papers.arxiv_2110_00126.measurementMatrix_rank`.
- **Network & transfer matrices**: `Papers.arxiv_2110_00126.IsSupportedOn`,
  `Papers.arxiv_2110_00126.HasSameKnownAndZero`, `Papers.arxiv_2110_00126.edgeMatrix`,
  `Papers.arxiv_2110_00126.knownMatrix`, `Papers.arxiv_2110_00126.unknownMatrix`,
  `Papers.arxiv_2110_00126.NetworkTopology.networkMatrix`,
  `Papers.arxiv_2110_00126.networkMatrix_isSupportedOn`,
  `Papers.arxiv_2110_00126.networkMatrix_hasSameKnownAndZero`,
  `Papers.arxiv_2110_00126.exists_gDelta_eq_sub_of_hasSameKnownAndZero`,
  `Papers.arxiv_2110_00126.unknownMatrix_injective`, `Papers.arxiv_2110_00126.IsWellPosed`,
  `Papers.arxiv_2110_00126.transferMatrix`, `Papers.arxiv_2110_00126.closedLoopMatrix`,
  `Papers.arxiv_2110_00126.transferMatrix_sub_transferMatrix`,
  `Papers.arxiv_2110_00126.closedLoopMatrix_sub_closedLoopMatrix`,
  `Papers.arxiv_2110_00126.network_io_eq_closedLoopMatrix`.

## Source correspondence

- `1-intro.tex`: Eq. `(1)`, selection
  matrices $B, C$, partition $E^0, E^\Delta$, and network matrix $G = G^0 + G^\Delta$:
  `NetworkTopology`, `excitationMatrix`, `measurementMatrix`, `knownMatrix`, `unknownMatrix`,
  `NetworkTopology.networkMatrix`, `IsWellPosed`, `transferMatrix`, `closedLoopMatrix`,
  `network_io_eq_closedLoopMatrix`.

## Implementation notes

None.
-/

public section

namespace Papers.arxiv_2110_00126

open Complex Matrix Topology

/-! ### 1. Network topology and selection matrices -/

section Topology

variable {V B C : Type*}

/-- Dynamical network topology on vertex type `V` with `B`-indexed excited nodes, `C`-indexed
measured nodes, and disjoint digraphs of known and unknown directed edges. -/
@[ext]
structure NetworkTopology (V B C : Type*) where
  /-- Injection assigning each excitation channel to an excited node. -/
  excNode : B ↪ V
  /-- Injection assigning each measurement channel to a measured node. -/
  measNode : C ↪ V
  /-- Directed graph of edges whose transfer functions are known a priori. -/
  knownEdges : Digraph V
  /-- Directed graph of edges whose transfer functions are unknown. -/
  unknownEdges : Digraph V
  /-- Known and unknown edge sets are disjoint. -/
  disjoint_edges : Disjoint knownEdges unknownEdges

/-- Unknown edge `(e.1, e.2)` (`e.1` start, `e.2` end, matrix entry `(e.2, e.1)`). -/
abbrev UnknownEdge (N : NetworkTopology V B C) := {e : V × V // N.unknownEdges.Adj e.1 e.2}

/-- Known edge `(e.1, e.2)` (`e.1` start, `e.2` end, matrix entry `(e.2, e.1)`). -/
abbrev KnownEdge (N : NetworkTopology V B C) := {e : V × V // N.knownEdges.Adj e.1 e.2}

namespace NetworkTopology

/-- Total edge digraph of `N`, given by the union of known and unknown edges. -/
@[expose] def totalDigraph (N : NetworkTopology V B C) : Digraph V := N.knownEdges ⊔ N.unknownEdges

lemma totalDigraph_def (N : NetworkTopology V B C) :
    N.totalDigraph = N.knownEdges ⊔ N.unknownEdges := rfl

@[simp, grind =] theorem totalDigraph_adj (N : NetworkTopology V B C) (u v : V) :
    N.totalDigraph.Adj u v ↔ N.knownEdges.Adj u v ∨ N.unknownEdges.Adj u v := Iff.rfl

/-- Known edges form a spanning subdigraph of `N.totalDigraph`. -/
theorem knownEdges_le_totalDigraph (N : NetworkTopology V B C) :
    N.knownEdges ≤ N.totalDigraph := by
  rw [N.totalDigraph_def]
  exact le_sup_left

/-- Unknown edges form a spanning subdigraph of `N.totalDigraph`. -/
theorem unknownEdges_le_totalDigraph (N : NetworkTopology V B C) :
    N.unknownEdges ≤ N.totalDigraph := by
  rw [N.totalDigraph_def]
  exact le_sup_right

end NetworkTopology

/-- Known edges are disjoint from unknown edges. -/
theorem not_unknownEdges_adj_of_knownEdges_adj {N : NetworkTopology V B C} {u v : V}
    (h : N.knownEdges.Adj u v) : ¬ N.unknownEdges.Adj u v := fun hu ↦
  (disjoint_iff.1 N.disjoint_edges).le ⟨h, hu⟩

/-- Unknown edges are disjoint from known edges. -/
theorem not_knownEdges_adj_of_unknownEdges_adj {N : NetworkTopology V B C} {u v : V}
    (h : N.unknownEdges.Adj u v) : ¬ N.knownEdges.Adj u v := fun hk ↦
  (disjoint_iff.1 N.disjoint_edges).le ⟨hk, h⟩

/-- Any directed edge (known or unknown) of `N`. -/
abbrev TotalEdge (N : NetworkTopology V B C) := {e : V × V // N.totalDigraph.Adj e.1 e.2}

/-- Canonical equivalence splitting `TotalEdge N` into `KnownEdge N ⊕ UnknownEdge N`. -/
@[expose] noncomputable def totalEdgeEquivSum (N : NetworkTopology V B C) :
    TotalEdge N ≃ KnownEdge N ⊕ UnknownEdge N where
  toFun e := by
    classical
    exact if h : N.knownEdges.Adj e.1.1 e.1.2 then Sum.inl ⟨e.1, h⟩
      else Sum.inr ⟨e.1, (N.totalDigraph_adj _ _ |>.mp e.2).resolve_left h⟩
  invFun := Sum.elim (fun e ↦ ⟨e.1, Or.inl e.2⟩) (fun e ↦ ⟨e.1, Or.inr e.2⟩)
  left_inv e := by classical ext <;> dsimp <;> split_ifs <;> rfl
  right_inv s := by
    classical
    rcases s with e | e <;> [simp [e.2]; simp [not_knownEdges_adj_of_unknownEdges_adj e.2]]

@[simp] theorem totalEdgeEquivSum_symm_inl (N : NetworkTopology V B C) (e : KnownEdge N) :
    (totalEdgeEquivSum N).symm (Sum.inl e) = ⟨e.1, Or.inl e.2⟩ := rfl

@[simp] theorem totalEdgeEquivSum_symm_inr (N : NetworkTopology V B C) (e : UnknownEdge N) :
    (totalEdgeEquivSum N).symm (Sum.inr e) = ⟨e.1, Or.inr e.2⟩ := rfl

/-- Evaluating `totalEdgeEquivSum N` on a known edge. -/
theorem totalEdgeEquivSum_of_known (N : NetworkTopology V B C) (e : TotalEdge N)
    (h : N.knownEdges.Adj e.1.1 e.1.2) : totalEdgeEquivSum N e = Sum.inl ⟨e.1, h⟩ := by
  classical
  have hk : N.knownEdges.Adj e.1.1 e.1.2 := h
  simp [totalEdgeEquivSum, hk]

/-- Evaluating `totalEdgeEquivSum N` on an unknown edge. -/
theorem totalEdgeEquivSum_of_unknown (N : NetworkTopology V B C) (e : TotalEdge N)
    (h : N.unknownEdges.Adj e.1.1 e.1.2) : totalEdgeEquivSum N e = Sum.inr ⟨e.1, h⟩ := by
  classical simp [totalEdgeEquivSum, not_knownEdges_adj_of_unknownEdges_adj h]

end Topology

section SelectionMatrices

variable {V B C : Type*} [DecidableEq V]

/-- Binary excitation selection matrix `B ∈ ℂ^{V × B}` (`1` at `(N.excNode b, b)`). -/
@[expose] def excitationMatrix (N : NetworkTopology V B C) : Matrix V B ℂ :=
  Matrix.of fun v b ↦ if v = N.excNode b then 1 else 0

lemma excitationMatrix_def (N : NetworkTopology V B C) :
    excitationMatrix N = Matrix.of fun v b ↦ if v = N.excNode b then 1 else 0 := rfl

@[simp, grind =] theorem excitationMatrix_apply (N : NetworkTopology V B C) (v : V) (b : B) :
    excitationMatrix N v b = if v = N.excNode b then 1 else 0 := rfl

/-- Every entry of `excitationMatrix N` is `0` or `1`. -/
theorem excitationMatrix_zero_or_one (N : NetworkTopology V B C) (v : V) (b : B) :
    excitationMatrix N v b = 0 ∨ excitationMatrix N v b = 1 := by
  by_cases h : v = N.excNode b <;> simp [h]

theorem excitationMatrix_eq_one_iff (N : NetworkTopology V B C) (v : V) (b : B) :
    excitationMatrix N v b = 1 ↔ v = N.excNode b := by by_cases h : v = N.excNode b <;> simp [h]

theorem excitationMatrix_eq_zero_iff (N : NetworkTopology V B C) (v : V) (b : B) :
    excitationMatrix N v b = 0 ↔ v ≠ N.excNode b := by by_cases h : v = N.excNode b <;> simp [h]

/-- Each column `b` of `excitationMatrix N` has a unique `1` entry (at `N.excNode b`). -/
theorem existsUnique_excitationMatrix_eq_one (N : NetworkTopology V B C) (b : B) :
    ∃! v : V, excitationMatrix N v b = 1 :=
  ⟨N.excNode b, (excitationMatrix_eq_one_iff N _ _).2 rfl,
    fun _ hv ↦ (excitationMatrix_eq_one_iff N _ _).1 hv⟩

theorem sum_excitationMatrix_col [Fintype V] (N : NetworkTopology V B C) (b : B) :
    ∑ v : V, excitationMatrix N v b = 1 := by
  simp [excitationMatrix_apply, Fintype.sum_ite_eq' (N.excNode b)]

/-- Each column of `excitationMatrix N` has exactly one `1` entry. -/
theorem ncard_excitationMatrix_col_eq_one (N : NetworkTopology V B C) (b : B) :
    {v : V | excitationMatrix N v b = 1}.ncard = 1 := by
  have hset : {v : V | excitationMatrix N v b = 1} = {N.excNode b} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, excitationMatrix_eq_one_iff]
  rw [hset, Set.ncard_singleton]

@[simp] theorem transpose_excitationMatrix_mul_excitationMatrix [Fintype V] [DecidableEq B]
    (N : NetworkTopology V B C) : (excitationMatrix N)ᵀ * excitationMatrix N = 1 := by
  ext b₁ b₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, excitationMatrix_apply, Matrix.one_apply]
  by_cases h : b₁ = b₂
  · subst h; simp [Fintype.sum_eq_single (N.excNode b₁)]
  · simp only [h, ite_false]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : v = N.excNode b₁
    · subst hv; simp [N.excNode.injective.ne h]
    · simp [hv]

@[simp] theorem mulVec_excitationMatrix_excNode [Fintype B] (N : NetworkTopology V B C)
    (x : B → ℂ) (b : B) : ((excitationMatrix N) *ᵥ x) (N.excNode b) = x b := by
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.sum_eq_single b ?_ ?_).trans (by simp)
  · intro b' _ hb'; simp [N.excNode.injective.ne hb'.symm]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- `excitationMatrix N` has injective `mulVec` (full column rank). -/
theorem mulVec_injective_excitationMatrix [Fintype B] (N : NetworkTopology V B C) :
    Function.Injective (excitationMatrix N).mulVec := fun _ _ hxy ↦ by
  ext b; simpa using congrFun hxy (N.excNode b)

/-- `excitationMatrix N` has full column rank `Fintype.card B`. -/
theorem excitationMatrix_rank [Fintype B] (N : NetworkTopology V B C) :
    (excitationMatrix N).rank = Fintype.card B := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj (mulVec_injective_excitationMatrix N),
    Module.finrank_fintype_fun_eq_card]

/-- Binary measurement selection matrix `C ∈ ℂ^{C × V}` (`1` at `(c, N.measNode c)`). -/
@[expose] def measurementMatrix (N : NetworkTopology V B C) : Matrix C V ℂ :=
  Matrix.of fun c v ↦ if v = N.measNode c then 1 else 0

lemma measurementMatrix_def (N : NetworkTopology V B C) :
    measurementMatrix N = Matrix.of fun c v ↦ if v = N.measNode c then 1 else 0 := rfl

@[simp, grind =] theorem measurementMatrix_apply (N : NetworkTopology V B C) (c : C) (v : V) :
    measurementMatrix N c v = if v = N.measNode c then 1 else 0 := rfl

/-- Every entry of `measurementMatrix N` is `0` or `1`. -/
theorem measurementMatrix_zero_or_one (N : NetworkTopology V B C) (c : C) (v : V) :
    measurementMatrix N c v = 0 ∨ measurementMatrix N c v = 1 := by
  by_cases h : v = N.measNode c <;> simp [h]

theorem measurementMatrix_eq_one_iff (N : NetworkTopology V B C) (c : C) (v : V) :
    measurementMatrix N c v = 1 ↔ v = N.measNode c := by by_cases h : v = N.measNode c <;> simp [h]

theorem measurementMatrix_eq_zero_iff (N : NetworkTopology V B C) (c : C) (v : V) :
    measurementMatrix N c v = 0 ↔ v ≠ N.measNode c := by by_cases h : v = N.measNode c <;> simp [h]

/-- Each row `c` of `measurementMatrix N` has a unique `1` entry (at `N.measNode c`). -/
theorem existsUnique_measurementMatrix_eq_one (N : NetworkTopology V B C) (c : C) :
    ∃! v : V, measurementMatrix N c v = 1 :=
  ⟨N.measNode c, (measurementMatrix_eq_one_iff N _ _).2 rfl,
    fun _ hv ↦ (measurementMatrix_eq_one_iff N _ _).1 hv⟩

theorem sum_measurementMatrix_row [Fintype V] (N : NetworkTopology V B C) (c : C) :
    ∑ v : V, measurementMatrix N c v = 1 := by
  simp [measurementMatrix_apply, Fintype.sum_ite_eq' (N.measNode c)]

/-- Each row of `measurementMatrix N` has exactly one `1` entry. -/
theorem ncard_measurementMatrix_row_eq_one (N : NetworkTopology V B C) (c : C) :
    {v : V | measurementMatrix N c v = 1}.ncard = 1 := by
  have hset : {v : V | measurementMatrix N c v = 1} = {N.measNode c} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, measurementMatrix_eq_one_iff]
  rw [hset, Set.ncard_singleton]

@[simp] theorem measurementMatrix_mul_transpose_measurementMatrix [Fintype V] [DecidableEq C]
    (N : NetworkTopology V B C) : measurementMatrix N * (measurementMatrix N)ᵀ = 1 := by
  ext c₁ c₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, measurementMatrix_apply, Matrix.one_apply]
  by_cases h : c₁ = c₂
  · subst h; simp [Fintype.sum_eq_single (N.measNode c₁)]
  · simp only [h, ite_false]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : v = N.measNode c₁
    · subst hv; simp [N.measNode.injective.ne h]
    · simp [hv]

@[simp] theorem vecMul_measurementMatrix_measNode [Fintype C] (N : NetworkTopology V B C)
    (y : C → ℂ) (c : C) : (y ᵥ* measurementMatrix N) (N.measNode c) = y c := by
  rw [Matrix.vecMul, dotProduct]
  refine (Finset.sum_eq_single c ?_ ?_).trans (by simp)
  · intro c' _ hc'; simp [N.measNode.injective.ne hc'.symm]
  · intro hc; exact absurd (Finset.mem_univ c) hc

/-- `measurementMatrix N` has injective `vecMul`. -/
theorem vecMul_injective_measurementMatrix [Fintype C] (N : NetworkTopology V B C) :
    Function.Injective (measurementMatrix N).vecMul := fun _ _ hy ↦ by
  ext c; simpa using congrFun hy (N.measNode c)

/-- `measurementMatrix N` has surjective `mulVec`. -/
theorem mulVec_surjective_measurementMatrix [Fintype V] (N : NetworkTopology V B C) :
    Function.Surjective (measurementMatrix N).mulVec := by
  classical
  intro y
  refine ⟨fun v ↦ if h : ∃ c : C, v = N.measNode c then y h.choose else 0, ?_⟩
  ext c; rw [Matrix.mulVec, dotProduct]
  refine (Finset.sum_eq_single (N.measNode c) ?_ ?_).trans ?_
  · intro v _ hv; simp [hv]
  · intro hc; exact absurd (Finset.mem_univ (N.measNode c)) hc
  · simp only [measurementMatrix_apply, ite_true, one_mul]
    split_ifs with hs
    · exact congrArg y (N.measNode.injective hs.choose_spec.symm)
    · exact absurd ⟨c, rfl⟩ hs

/-- `measurementMatrix N` has full row rank `Fintype.card C`. -/
theorem measurementMatrix_rank [Fintype V] [Fintype C] (N : NetworkTopology V B C) :
    (measurementMatrix N).rank = Fintype.card C := by
  rw [← Matrix.mulVec_surjective_iff_rank_eq_card]
  exact mulVec_surjective_measurementMatrix N

end SelectionMatrices

/-! ### 2. Network matrices, support, well-posedness, and transfer matrix -/

section NetworkMatrices

variable {V B C : Type*}

/-- Matrix `G` is supported on `D` if `G i j = 0` whenever `¬ D.Adj j i`. -/
@[expose] def IsSupportedOn (D : Digraph V) (G : Matrix V V ℂ) : Prop :=
  ∀ i j, ¬ D.Adj j i → G i j = 0

lemma isSupportedOn_def (D : Digraph V) (G : Matrix V V ℂ) :
    IsSupportedOn D G ↔ ∀ i j, ¬ D.Adj j i → G i j = 0 := Iff.rfl

/-- Entry `(i, j)` of a `D`-supported matrix vanishes when `¬ D.Adj j i`. -/
theorem IsSupportedOn.eq_zero_of_not_adj {D : Digraph V} {G : Matrix V V ℂ}
    (hG : IsSupportedOn D G) {i j : V} (hn : ¬ D.Adj j i) : G i j = 0 := hG i j hn

/-- Support on a digraph is monotone under spanning subdigraph inclusion. -/
theorem IsSupportedOn.mono {D₁ D₂ : Digraph V} {G : Matrix V V ℂ}
    (hD : D₁ ≤ D₂) (hG : IsSupportedOn D₁ G) : IsSupportedOn D₂ G :=
  fun i j hn ↦ hG i j fun h1 ↦ hn (hD h1)

@[simp] theorem isSupportedOn_zero (D : Digraph V) : IsSupportedOn D 0 := fun _ _ _ ↦ rfl

/-- Sum of `D`-supported matrices is `D`-supported. -/
theorem IsSupportedOn.add {D : Digraph V} {G₁ G₂ : Matrix V V ℂ}
    (h₁ : IsSupportedOn D G₁) (h₂ : IsSupportedOn D G₂) : IsSupportedOn D (G₁ + G₂) :=
  fun i j hn ↦ by simp [h₁ i j hn, h₂ i j hn]

/-- Negation of a `D`-supported matrix is `D`-supported. -/
theorem IsSupportedOn.neg {D : Digraph V} {G : Matrix V V ℂ} (hG : IsSupportedOn D G) :
    IsSupportedOn D (-G) := fun i j hn ↦ by simp [hG i j hn]

/-- Difference of `D`-supported matrices is `D`-supported. -/
theorem IsSupportedOn.sub {D : Digraph V} {G₁ G₂ : Matrix V V ℂ}
    (h₁ : IsSupportedOn D G₁) (h₂ : IsSupportedOn D G₂) : IsSupportedOn D (G₁ - G₂) :=
  fun i j hn ↦ by simp [h₁ i j hn, h₂ i j hn]

/-- Scalar multiple of a `D`-supported matrix is `D`-supported. -/
theorem IsSupportedOn.smul {D : Digraph V} {G : Matrix V V ℂ} (c : ℂ) (hG : IsSupportedOn D G) :
    IsSupportedOn D (c • G) := fun i j hn ↦ by simp [hG i j hn]

/-- `G` has the same zero and known entries as `G0` for topology `N`. -/
@[expose] def HasSameKnownAndZero (N : NetworkTopology V B C) (G0 G : Matrix V V ℂ) : Prop :=
  IsSupportedOn N.totalDigraph G ∧ ∀ i j, ¬ N.unknownEdges.Adj j i → G i j = G0 i j

lemma hasSameKnownAndZero_def (N : NetworkTopology V B C) (G0 G : Matrix V V ℂ) :
    HasSameKnownAndZero N G0 G ↔
      IsSupportedOn N.totalDigraph G ∧ ∀ i j, ¬ N.unknownEdges.Adj j i → G i j = G0 i j := by rfl

/-- Every `N.totalDigraph`-supported matrix satisfies `HasSameKnownAndZero` with itself. -/
theorem hasSameKnownAndZero_self {N : NetworkTopology V B C} {G : Matrix V V ℂ}
    (hG : IsSupportedOn N.totalDigraph G) : HasSameKnownAndZero N G G := ⟨hG, fun _ _ _ ↦ rfl⟩

/-- `HasSameKnownAndZero N G0 G` implies `G` is supported on `N.totalDigraph`. -/
theorem HasSameKnownAndZero.isSupportedOn {N : NetworkTopology V B C} {G0 G : Matrix V V ℂ}
    (h : HasSameKnownAndZero N G0 G) : IsSupportedOn N.totalDigraph G := h.1

/-- `HasSameKnownAndZero N G0 G` implies `G` agrees with `G0` off `N.unknownEdges`. -/
theorem HasSameKnownAndZero.eq_of_not_unknownAdj {N : NetworkTopology V B C} {G0 G : Matrix V V ℂ}
    (h : HasSameKnownAndZero N G0 G) {i j : V} (hn : ¬ N.unknownEdges.Adj j i) :
    G i j = G0 i j := h.2 i j hn

/-- `HasSameKnownAndZero N G0 G` implies `G` agrees with `G0` on known edges. -/
theorem HasSameKnownAndZero.eq_of_knownAdj {N : NetworkTopology V B C} {G0 G : Matrix V V ℂ}
    (h : HasSameKnownAndZero N G0 G) {i j : V} (hk : N.knownEdges.Adj j i) :
    G i j = G0 i j := h.2 i j (not_unknownEdges_adj_of_knownEdges_adj hk)

/-- `HasSameKnownAndZero N G0 G` implies `G - G0` is supported on `N.unknownEdges`. -/
theorem HasSameKnownAndZero.isSupportedOn_sub {N : NetworkTopology V B C} {G0 G : Matrix V V ℂ}
    (h : HasSameKnownAndZero N G0 G) : IsSupportedOn N.unknownEdges (G - G0) :=
  fun i j hn ↦ sub_eq_zero.mpr (h.2 i j hn)

/-- Symmetry of `HasSameKnownAndZero` when `G0` is supported on `N.totalDigraph`. -/
theorem HasSameKnownAndZero.symm {N : NetworkTopology V B C} {G0 G : Matrix V V ℂ}
    (hG0 : IsSupportedOn N.totalDigraph G0) (h : HasSameKnownAndZero N G0 G) :
    HasSameKnownAndZero N G G0 := ⟨hG0, fun i j hn ↦ (h.2 i j hn).symm⟩

/-- Transitivity of `HasSameKnownAndZero`. -/
theorem HasSameKnownAndZero.trans {N : NetworkTopology V B C} {G0 G1 G2 : Matrix V V ℂ}
    (h01 : HasSameKnownAndZero N G0 G1) (h12 : HasSameKnownAndZero N G1 G2) :
    HasSameKnownAndZero N G0 G2 := ⟨h12.1, fun i j hn ↦ (h12.2 i j hn).trans (h01.2 i j hn)⟩

/-- Matrix supported on `D` with `(i, j)` entry `w ⟨(j, i), h⟩` for `h : D.Adj j i`. -/
@[expose] noncomputable def edgeMatrix (D : Digraph V)
    (w : {e : V × V // D.Adj e.1 e.2} → ℂ) : Matrix V V ℂ := by
  classical exact Matrix.of fun i j ↦ if h : D.Adj j i then w ⟨(j, i), h⟩ else 0

lemma edgeMatrix_def (D : Digraph V) (w : {e : V × V // D.Adj e.1 e.2} → ℂ) :
    edgeMatrix D w = by
      classical exact Matrix.of fun i j ↦ if h : D.Adj j i then w ⟨(j, i), h⟩ else 0 := rfl

@[simp, grind =] theorem edgeMatrix_apply_of_adj {D : Digraph V}
    (w : {e : V × V // D.Adj e.1 e.2} → ℂ) {i j : V} (h : D.Adj j i) :
    edgeMatrix D w i j = w ⟨(j, i), h⟩ := by classical simp [edgeMatrix, h]

@[simp, grind =] theorem edgeMatrix_apply_of_not_adj {D : Digraph V}
    (w : {e : V × V // D.Adj e.1 e.2} → ℂ) {i j : V} (hn : ¬ D.Adj j i) :
    edgeMatrix D w i j = 0 := by classical simp [edgeMatrix, hn]

/-- `edgeMatrix D w` is supported on `D`. -/
theorem edgeMatrix_isSupportedOn (D : Digraph V) (w : {e : V × V // D.Adj e.1 e.2} → ℂ) :
    IsSupportedOn D (edgeMatrix D w) := fun _ _ hn ↦ edgeMatrix_apply_of_not_adj w hn

@[simp] theorem edgeMatrix_zero (D : Digraph V) : edgeMatrix D 0 = 0 := by
  ext i j; by_cases h : D.Adj j i <;> simp [h]

@[simp] theorem edgeMatrix_add (D : Digraph V) (w₁ w₂ : {e : V × V // D.Adj e.1 e.2} → ℂ) :
    edgeMatrix D (w₁ + w₂) = edgeMatrix D w₁ + edgeMatrix D w₂ := by
  ext i j; by_cases h : D.Adj j i <;> simp [h]

@[simp] theorem edgeMatrix_neg (D : Digraph V) (w : {e : V × V // D.Adj e.1 e.2} → ℂ) :
    edgeMatrix D (-w) = -edgeMatrix D w := by ext i j; by_cases h : D.Adj j i <;> simp [h]

@[simp] theorem edgeMatrix_sub (D : Digraph V) (w₁ w₂ : {e : V × V // D.Adj e.1 e.2} → ℂ) :
    edgeMatrix D (w₁ - w₂) = edgeMatrix D w₁ - edgeMatrix D w₂ := by
  ext i j; by_cases h : D.Adj j i <;> simp [h]

@[simp] theorem edgeMatrix_smul (D : Digraph V) (c : ℂ) (w : {e : V × V // D.Adj e.1 e.2} → ℂ) :
    edgeMatrix D (c • w) = c • edgeMatrix D w := by ext i j; by_cases h : D.Adj j i <;> simp [h]

/-- `edgeMatrix D` is injective on edge weight vectors. -/
theorem edgeMatrix_injective (D : Digraph V) : Function.Injective (edgeMatrix D) := by
  intro w₁ w₂ hw; ext ⟨⟨j, i⟩, h⟩; simpa [h] using congrFun (congrFun hw i) j

/-- Every `D`-supported matrix arises as `edgeMatrix D w`. -/
theorem exists_edgeMatrix_eq_of_isSupportedOn {D : Digraph V} {G : Matrix V V ℂ}
    (hG : IsSupportedOn D G) :
    ∃ w : {e : V × V // D.Adj e.1 e.2} → ℂ, edgeMatrix D w = G := by
  refine ⟨fun e ↦ G e.1.2 e.1.1, ?_⟩
  ext i j; by_cases h : D.Adj j i <;> simp [h, hG i j]

/-- Known-edge transfer matrix `G⁰` associated with `g0 : KnownEdge N → ℂ`. -/
@[expose] noncomputable def knownMatrix (N : NetworkTopology V B C) (g0 : KnownEdge N → ℂ) :
    Matrix V V ℂ := edgeMatrix N.knownEdges g0

lemma knownMatrix_def (N : NetworkTopology V B C) (g0 : KnownEdge N → ℂ) :
    knownMatrix N g0 = edgeMatrix N.knownEdges g0 := rfl

@[simp, grind =] theorem knownMatrix_apply_of_adj {N : NetworkTopology V B C}
    (g0 : KnownEdge N → ℂ) {i j : V} (h : N.knownEdges.Adj j i) :
    knownMatrix N g0 i j = g0 ⟨(j, i), h⟩ := edgeMatrix_apply_of_adj g0 h

@[simp, grind =] theorem knownMatrix_apply_of_not_adj {N : NetworkTopology V B C}
    (g0 : KnownEdge N → ℂ) {i j : V} (hn : ¬ N.knownEdges.Adj j i) :
    knownMatrix N g0 i j = 0 := edgeMatrix_apply_of_not_adj g0 hn

/-- `knownMatrix N g0` is supported on `N.knownEdges`. -/
theorem knownMatrix_isSupportedOn (N : NetworkTopology V B C) (g0 : KnownEdge N → ℂ) :
    IsSupportedOn N.knownEdges (knownMatrix N g0) := edgeMatrix_isSupportedOn N.knownEdges g0

/-- `knownMatrix N` is injective on known-edge weight vectors. -/
theorem knownMatrix_injective (N : NetworkTopology V B C) :
    Function.Injective (knownMatrix N) := edgeMatrix_injective N.knownEdges

@[simp] theorem knownMatrix_zero (N : NetworkTopology V B C) : knownMatrix N 0 = 0 :=
  edgeMatrix_zero N.knownEdges

@[simp] theorem knownMatrix_add (N : NetworkTopology V B C) (g₁ g₂ : KnownEdge N → ℂ) :
    knownMatrix N (g₁ + g₂) = knownMatrix N g₁ + knownMatrix N g₂ :=
  edgeMatrix_add N.knownEdges g₁ g₂

@[simp] theorem knownMatrix_sub (N : NetworkTopology V B C) (g₁ g₂ : KnownEdge N → ℂ) :
    knownMatrix N (g₁ - g₂) = knownMatrix N g₁ - knownMatrix N g₂ :=
  edgeMatrix_sub N.knownEdges g₁ g₂

@[simp] theorem knownMatrix_smul (N : NetworkTopology V B C) (c : ℂ) (g : KnownEdge N → ℂ) :
    knownMatrix N (c • g) = c • knownMatrix N g := edgeMatrix_smul N.knownEdges c g

/-- Unknown-edge transfer matrix `G^\Delta` associated with `gDelta : UnknownEdge N → ℂ`. -/
@[expose] noncomputable def unknownMatrix (N : NetworkTopology V B C)
    (gDelta : UnknownEdge N → ℂ) : Matrix V V ℂ := edgeMatrix N.unknownEdges gDelta

lemma unknownMatrix_def (N : NetworkTopology V B C) (gDelta : UnknownEdge N → ℂ) :
    unknownMatrix N gDelta = edgeMatrix N.unknownEdges gDelta := rfl

@[simp, grind =] theorem unknownMatrix_apply_of_adj {N : NetworkTopology V B C}
    (gDelta : UnknownEdge N → ℂ) {i j : V} (h : N.unknownEdges.Adj j i) :
    unknownMatrix N gDelta i j = gDelta ⟨(j, i), h⟩ := edgeMatrix_apply_of_adj gDelta h

@[simp, grind =] theorem unknownMatrix_apply_of_not_adj {N : NetworkTopology V B C}
    (gDelta : UnknownEdge N → ℂ) {i j : V} (hn : ¬ N.unknownEdges.Adj j i) :
    unknownMatrix N gDelta i j = 0 := edgeMatrix_apply_of_not_adj gDelta hn

/-- `unknownMatrix N gDelta` is supported on `N.unknownEdges`. -/
theorem unknownMatrix_isSupportedOn (N : NetworkTopology V B C) (gDelta : UnknownEdge N → ℂ) :
    IsSupportedOn N.unknownEdges (unknownMatrix N gDelta) :=
  edgeMatrix_isSupportedOn N.unknownEdges gDelta

/-- `unknownMatrix N` is injective on unknown-edge weight vectors. -/
theorem unknownMatrix_injective (N : NetworkTopology V B C) :
    Function.Injective (unknownMatrix N) := edgeMatrix_injective N.unknownEdges

@[simp] theorem unknownMatrix_zero (N : NetworkTopology V B C) : unknownMatrix N 0 = 0 :=
  edgeMatrix_zero N.unknownEdges

@[simp] theorem unknownMatrix_eq_zero_iff (N : NetworkTopology V B C)
    (gDelta : UnknownEdge N → ℂ) : unknownMatrix N gDelta = 0 ↔ gDelta = 0 := by
  rw [← unknownMatrix_zero N, (unknownMatrix_injective N).eq_iff]

@[simp] theorem unknownMatrix_add (N : NetworkTopology V B C) (g₁ g₂ : UnknownEdge N → ℂ) :
    unknownMatrix N (g₁ + g₂) = unknownMatrix N g₁ + unknownMatrix N g₂ :=
  edgeMatrix_add N.unknownEdges g₁ g₂

@[simp] theorem unknownMatrix_sub (N : NetworkTopology V B C) (g₁ g₂ : UnknownEdge N → ℂ) :
    unknownMatrix N (g₁ - g₂) = unknownMatrix N g₁ - unknownMatrix N g₂ :=
  edgeMatrix_sub N.unknownEdges g₁ g₂

@[simp] theorem unknownMatrix_smul (N : NetworkTopology V B C) (c : ℂ) (g : UnknownEdge N → ℂ) :
    unknownMatrix N (c • g) = c • unknownMatrix N g := edgeMatrix_smul N.unknownEdges c g

/-- Full network matrix `G = G⁰ + G^\Delta` assembled from known and unknown edge weights. -/
@[expose] noncomputable def NetworkTopology.networkMatrix (N : NetworkTopology V B C)
    (g0 : KnownEdge N → ℂ) (gDelta : UnknownEdge N → ℂ) : Matrix V V ℂ :=
  knownMatrix N g0 + unknownMatrix N gDelta

lemma networkMatrix_def (N : NetworkTopology V B C)
    (g0 : KnownEdge N → ℂ) (gDelta : UnknownEdge N → ℂ) :
    N.networkMatrix g0 gDelta = knownMatrix N g0 + unknownMatrix N gDelta := rfl

@[simp] theorem networkMatrix_apply_of_knownAdj {N : NetworkTopology V B C}
    (g0 : KnownEdge N → ℂ) (gDelta : UnknownEdge N → ℂ) {i j : V} (h : N.knownEdges.Adj j i) :
    N.networkMatrix g0 gDelta i j = g0 ⟨(j, i), h⟩ := by
  simp [NetworkTopology.networkMatrix, h, not_unknownEdges_adj_of_knownEdges_adj h]

@[simp] theorem networkMatrix_apply_of_unknownAdj {N : NetworkTopology V B C}
    (g0 : KnownEdge N → ℂ) (gDelta : UnknownEdge N → ℂ) {i j : V} (h : N.unknownEdges.Adj j i) :
    N.networkMatrix g0 gDelta i j = gDelta ⟨(j, i), h⟩ := by
  simp [NetworkTopology.networkMatrix, h, not_knownEdges_adj_of_unknownEdges_adj h]

theorem networkMatrix_apply_of_not_totalAdj {N : NetworkTopology V B C}
    (g0 : KnownEdge N → ℂ) (gDelta : UnknownEdge N → ℂ)
    {i j : V} (hn : ¬ N.totalDigraph.Adj j i) : N.networkMatrix g0 gDelta i j = 0 := by
  have h1 : ¬ N.knownEdges.Adj j i := fun hk ↦ hn (Or.inl hk)
  have h2 : ¬ N.unknownEdges.Adj j i := fun hu ↦ hn (Or.inr hu)
  simp [NetworkTopology.networkMatrix, h1, h2]

/-- Every assembled network matrix `N.networkMatrix g0 gDelta` is supported on `N.totalDigraph`. -/
theorem networkMatrix_isSupportedOn (N : NetworkTopology V B C)
    (g0 : KnownEdge N → ℂ) (gDelta : UnknownEdge N → ℂ) :
    IsSupportedOn N.totalDigraph (N.networkMatrix g0 gDelta) :=
  fun _ _ hn ↦ networkMatrix_apply_of_not_totalAdj (N := N) g0 gDelta hn

/-- Two network matrices sharing `g0` satisfy `HasSameKnownAndZero`. -/
theorem networkMatrix_hasSameKnownAndZero (N : NetworkTopology V B C)
    (g0 : KnownEdge N → ℂ) (gDelta₁ gDelta₂ : UnknownEdge N → ℂ) :
    HasSameKnownAndZero N (N.networkMatrix g0 gDelta₁) (N.networkMatrix g0 gDelta₂) :=
  ⟨networkMatrix_isSupportedOn N g0 gDelta₂, fun _ _ hn ↦ by
    simp [NetworkTopology.networkMatrix, hn]⟩

theorem networkMatrix_eq_iff (N : NetworkTopology V B C) (g0 : KnownEdge N → ℂ)
    (gDelta₁ gDelta₂ : UnknownEdge N → ℂ) :
    N.networkMatrix g0 gDelta₁ = N.networkMatrix g0 gDelta₂ ↔ gDelta₁ = gDelta₂ := by
  simp [NetworkTopology.networkMatrix, (unknownMatrix_injective N).eq_iff]

/-- Characterization of `HasSameKnownAndZero N G0 G` when `G0` is supported on `N.totalDigraph`:
`G` differs from `G0` by an unknown-edge matrix `unknownMatrix N δ`. -/
theorem exists_gDelta_eq_sub_of_hasSameKnownAndZero {N : NetworkTopology V B C}
    {G0 G : Matrix V V ℂ} (hG0 : IsSupportedOn N.totalDigraph G0) :
    HasSameKnownAndZero N G0 G ↔ ∃ δ : UnknownEdge N → ℂ, G = G0 + unknownMatrix N δ := by
  constructor
  · intro h; obtain ⟨δ, hδ⟩ := exists_edgeMatrix_eq_of_isSupportedOn h.isSupportedOn_sub
    exact ⟨δ, by rw [unknownMatrix_def, hδ, add_sub_cancel]⟩
  · rintro ⟨δ, rfl⟩
    refine ⟨hG0.add ((unknownMatrix_isSupportedOn N δ).mono N.unknownEdges_le_totalDigraph), ?_⟩
    intro i j hn; simp [hn]

theorem hasSameKnownAndZero_networkMatrix_iff (N : NetworkTopology V B C)
    (g0 : KnownEdge N → ℂ) (gDelta : UnknownEdge N → ℂ) (G : Matrix V V ℂ) :
    HasSameKnownAndZero N (N.networkMatrix g0 gDelta) G ↔
      ∃ δ : UnknownEdge N → ℂ, G = N.networkMatrix g0 δ := by
  rw [exists_gDelta_eq_sub_of_hasSameKnownAndZero (networkMatrix_isSupportedOn N g0 gDelta)]
  constructor
  · rintro ⟨δ, rfl⟩; exact ⟨gDelta + δ, by simp [NetworkTopology.networkMatrix, add_assoc]⟩
  · rintro ⟨δ, rfl⟩; exact ⟨δ - gDelta, by simp [NetworkTopology.networkMatrix, add_assoc]⟩

end NetworkMatrices

section TransferMatrix

variable {V B C : Type*} [Fintype V] [DecidableEq V]

/-- A network matrix `G` is well-posed if `I - G` is invertible. -/
def IsWellPosed (G : Matrix V V ℂ) : Prop := IsUnit (1 - G).det

theorem isWellPosed_iff (G : Matrix V V ℂ) : IsWellPosed G ↔ (1 - G).det ≠ 0 := isUnit_iff_ne_zero

theorem isWellPosed_iff_isUnit (G : Matrix V V ℂ) : IsWellPosed G ↔ IsUnit (1 - G) :=
  (Matrix.isUnit_iff_isUnit_det (1 - G)).symm

@[simp] theorem isWellPosed_zero : IsWellPosed (0 : Matrix V V ℂ) := by simp [IsWellPosed]

/-- The set of well-posed matrices is open in `Matrix V V ℂ`. -/
theorem isOpen_isWellPosed :
    @IsOpen (Matrix V V ℂ) Pi.topologicalSpace {G : Matrix V V ℂ | IsWellPosed G} := by
  let _ : TopologicalSpace (Matrix V V ℂ) := Pi.topologicalSpace
  have hcont : Continuous fun G : Matrix V V ℂ ↦ (1 - G).det :=
    (continuous_const.sub continuous_id).matrix_det
  have hopen : IsOpen ((fun G : Matrix V V ℂ ↦ (1 - G).det) ⁻¹' ({0} : Set ℂ)ᶜ) :=
    isOpen_compl_singleton.preimage hcont
  convert hopen using 1; ext G; exact isWellPosed_iff G

/-- Every matrix sufficiently close to a well-posed matrix is well-posed. -/
theorem IsWellPosed.eventually_isWellPosed {G : Matrix V V ℂ} (hG : IsWellPosed G) :
    ∀ᶠ Gtilde in @nhds (Matrix V V ℂ) Pi.topologicalSpace G, IsWellPosed Gtilde :=
  isOpen_isWellPosed.mem_nhds hG

/-- The node-to-node transfer matrix `T(G) = (I - G)⁻¹`. -/
@[expose] noncomputable def transferMatrix (G : Matrix V V ℂ) : Matrix V V ℂ := (1 - G)⁻¹

lemma transferMatrix_def (G : Matrix V V ℂ) : transferMatrix G = (1 - G)⁻¹ := rfl

@[simp] theorem transferMatrix_zero : transferMatrix (0 : Matrix V V ℂ) = 1 := by
  simp [transferMatrix]

/-- Left inverse identity `(1 - G) * T(G) = 1` for well-posed `G`. -/
theorem IsWellPosed.one_sub_mul_transferMatrix {G : Matrix V V ℂ} (hG : IsWellPosed G) :
    (1 - G) * transferMatrix G = 1 := Matrix.mul_nonsing_inv (1 - G) hG

/-- Right inverse identity `T(G) * (1 - G) = 1` for well-posed `G`. -/
theorem IsWellPosed.transferMatrix_mul_one_sub {G : Matrix V V ℂ} (hG : IsWellPosed G) :
    transferMatrix G * (1 - G) = 1 := Matrix.nonsing_inv_mul (1 - G) hG

/-- For well-posed `G`, `transferMatrix G` is invertible. -/
theorem IsWellPosed.isUnit_transferMatrix {G : Matrix V V ℂ} (hG : IsWellPosed G) :
    IsUnit (transferMatrix G) := Matrix.isUnit_nonsing_inv_iff.2 ((isWellPosed_iff_isUnit G).1 hG)

/-- Resolvent identity `T(Gtilde) - T(G) = T(Gtilde) * (Gtilde - G) * T(G)`. -/
theorem transferMatrix_sub_transferMatrix {G Gtilde : Matrix V V ℂ}
    (hG : IsWellPosed G) (hGt : IsWellPosed Gtilde) :
    transferMatrix Gtilde - transferMatrix G =
      transferMatrix Gtilde * (Gtilde - G) * transferMatrix G := by
  have hunit : IsUnit (1 - Gtilde) ↔ IsUnit (1 - G) := by
    simp [(isWellPosed_iff_isUnit _).1 hGt, (isWellPosed_iff_isUnit _).1 hG]
  have hsub : (1 - G) - (1 - Gtilde) = Gtilde - G := by abel
  simpa [transferMatrix, hsub] using Matrix.inv_sub_inv hunit

/-- Symmetric resolvent identity `T(Gtilde) - T(G) = T(G) * (Gtilde - G) * T(Gtilde)`. -/
theorem transferMatrix_sub_transferMatrix' {G Gtilde : Matrix V V ℂ}
    (hG : IsWellPosed G) (hGt : IsWellPosed Gtilde) :
    transferMatrix Gtilde - transferMatrix G =
      transferMatrix G * (Gtilde - G) * transferMatrix Gtilde := by
  have h := transferMatrix_sub_transferMatrix hGt hG
  calc transferMatrix Gtilde - transferMatrix G
      = -(transferMatrix G - transferMatrix Gtilde) := by abel
    _ = -(transferMatrix G * (G - Gtilde) * transferMatrix Gtilde) := by rw [h]
    _ = transferMatrix G * (Gtilde - G) * transferMatrix Gtilde := by
          rw [← Matrix.neg_mul, ← Matrix.mul_neg, neg_sub]

/-- Closed-loop input-output transfer matrix `C * T(G) * B`. -/
@[expose] noncomputable def closedLoopMatrix (N : NetworkTopology V B C) (G : Matrix V V ℂ) :
    Matrix C B ℂ := measurementMatrix N * transferMatrix G * excitationMatrix N

lemma closedLoopMatrix_def (N : NetworkTopology V B C) (G : Matrix V V ℂ) :
    closedLoopMatrix N G = measurementMatrix N * transferMatrix G * excitationMatrix N := rfl

@[simp] theorem closedLoopMatrix_zero (N : NetworkTopology V B C) :
    closedLoopMatrix N 0 = measurementMatrix N * excitationMatrix N := by
  simp [closedLoopMatrix_def N]

/-- Difference of closed-loop matrices factored via the resolvent identity. -/
theorem closedLoopMatrix_sub_closedLoopMatrix (N : NetworkTopology V B C)
    {G Gtilde : Matrix V V ℂ} (hG : IsWellPosed G) (hGt : IsWellPosed Gtilde) :
    closedLoopMatrix N Gtilde - closedLoopMatrix N G =
      measurementMatrix N * transferMatrix Gtilde * (Gtilde - G) *
        transferMatrix G * excitationMatrix N := by
  simp only [closedLoopMatrix_def N, ← Matrix.mul_sub, ← Matrix.sub_mul,
    transferMatrix_sub_transferMatrix hG hGt, Matrix.mul_assoc]

/-- Deterministic network equation `w = G w + B r` solves to `w = T(G) B r` when well-posed. -/
theorem network_eq_transferMatrix_mulVec [Fintype B] (N : NetworkTopology V B C)
    {G : Matrix V V ℂ} (hG : IsWellPosed G) {w : V → ℂ} {r : B → ℂ}
    (hw : w = G *ᵥ w + excitationMatrix N *ᵥ r) :
    w = transferMatrix G *ᵥ (excitationMatrix N *ᵥ r) := by
  have h1 : (1 - G) *ᵥ w = excitationMatrix N *ᵥ r := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; exact sub_eq_of_eq_add (hw.trans (add_comm _ _))
  calc w = (transferMatrix G * (1 - G)) *ᵥ w := by
          rw [hG.transferMatrix_mul_one_sub, Matrix.one_mulVec]
    _ = transferMatrix G *ᵥ ((1 - G) *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = transferMatrix G *ᵥ (excitationMatrix N *ᵥ r) := by rw [h1]

/-- Deterministic input-output relation: `w = G w + B r` and `y = C w` imply
`y = (C T(G) B) r`. -/
theorem network_io_eq_closedLoopMatrix [Fintype B] (N : NetworkTopology V B C)
    {G : Matrix V V ℂ} (hG : IsWellPosed G) {w : V → ℂ} {r : B → ℂ} {y : C → ℂ}
    (hw : w = G *ᵥ w + excitationMatrix N *ᵥ r) (hy : y = measurementMatrix N *ᵥ w) :
    y = closedLoopMatrix N G *ᵥ r := by
  rw [hy, network_eq_transferMatrix_mulVec N hG hw, closedLoopMatrix,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

end TransferMatrix

end Papers.arxiv_2110_00126
