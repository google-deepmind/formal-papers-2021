module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iztok Banič, Andrej Taranenko, "Span of a
   Graph: Keeping the Safety Distance", arXiv:2111.08980, https://arxiv.org/abs/2111.08980, DOI:
   https://doi.org/10.46298/dmtcs.9859. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08980.SpanEquiv

/-!
# Core Graph-Span Algorithms and Correctness Proofs (`arXiv:2111.08980`)

This module formalizes the core computable algorithms and exact correctness proofs for Section 5
of Banič and Taranenko, *Span of a Graph: Keeping the Safety Distance* (`arXiv:2111.08980v5`,
DMTCS 25:1, 2023). Complexity instrumentation (`TimeM`) and Turing-machine polynomial-time
certificates are provided in `Papers.arxiv_2111_08980.Algorithm` and
`Papers.arxiv_2111_08980.AlgorithmPolyTime`.

## Main declarations

- **Movement rules and span dispatch**: `MoveRule`, `SpanGoal`, `ruleProduct`, `ruleAdj`,
  `targetSpan`, `SubgraphSpansGoal`, `le_targetSpan_iff_exists_subgraph`, `IsRuleWalk`,
  `le_targetSpan_iff_exists_walk`.
- **Computable distances and radius**: `bfsStep`, `bfsBall`, `computeDist`, `computeEccent`,
  `computeRadius`, `computeDist_eq_dist`, `computeRadius_eq_toNat_radius`,
  `computeRadius_le_card`.
- **Safe subgraph and decision algorithm (`algCheckWalkD`, `thm:algD`)**:
  `safeDistanceSubgraph`, `safeVerts`, `safeComponentIn`, `safeComponents`,
  `componentSpansVerts`, `componentSpansEdges`, `componentSpans`,
  `existsSafeWalkAtGivenDistance`, `existsSafeWalkAtGivenDistance_eq_true_iff`,
  `existsSafeWalkAtGivenDistance_eq_true_iff_exists_walk`.
- **Span algorithm (`algSpan`, `thm:algComputeSpan`)**:
  `computeSpanAux`, `computeSpan`, `computeSpan_eq_targetSpan`.

## Source correspondence

Corresponds to `dmtcs-final.tex` (`arXiv:2111.08980v5`):
- Section 5 (`dmtcs-final.tex`, lines 715–791):
  Algorithm 1 (`algCheckWalkD`, lines 719–754), Theorem `thm:algD` (lines 756–764),
  Algorithm 2 (`algSpan`, lines 766–782), and Theorem `thm:algComputeSpan` (lines 784–790).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_08980

open SimpleGraph

/-! ### 1. Movement Rules, Goals, Product Graphs, and Target Spans -/

section MovementRules

/-- Movement rules governing the two players: `traditional` (strong product), `active` (direct
product), and `lazy` (Cartesian product). -/
inductive MoveRule
  | traditional
  | active
  | lazy
  deriving DecidableEq, Repr

/-- Traversal objective for the two players: visiting all `vertex`es or traversing all `edge`s
of the host graph. -/
inductive SpanGoal
  | vertex
  | edge
  deriving DecidableEq, Repr

variable {V : Type*}

/-- Product graph associated with movement rule `R`: `H ⊠ H` for traditional, `H.tensorProd H`
for active, and `H □ H` for lazy movement rules. -/
def ruleProduct (H : SimpleGraph V) : MoveRule → SimpleGraph (V × V)
  | .traditional => H ⊠ H
  | .active => H.tensorProd H
  | .lazy => H □ H

theorem ruleProduct_def (H : SimpleGraph V) (R : MoveRule) :
    ruleProduct H R = match R with
      | .traditional => H ⊠ H
      | .active => H.tensorProd H
      | .lazy => H □ H := by
  cases R <;> rfl

@[simp, grind =]
theorem ruleProduct_traditional (H : SimpleGraph V) :
    ruleProduct H .traditional = (H ⊠ H) := by rfl

@[simp, grind =]
theorem ruleProduct_active (H : SimpleGraph V) :
    ruleProduct H .active = H.tensorProd H := by rfl

@[simp, grind =]
theorem ruleProduct_lazy (H : SimpleGraph V) :
    ruleProduct H .lazy = (H □ H) := by rfl

/-- Computable Boolean adjacency predicate for `ruleProduct H R`. -/
@[expose]
def ruleAdj [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : MoveRule) (p q : V × V) : Bool :=
  match R with
  | .traditional =>
      (p != q) &&
        (decide (H.Adj p.1 q.1) || (p.1 == q.1)) &&
        (decide (H.Adj p.2 q.2) || (p.2 == q.2))
  | .active =>
      decide (H.Adj p.1 q.1) && decide (H.Adj p.2 q.2)
  | .lazy =>
      (decide (H.Adj p.1 q.1) && (p.2 == q.2)) ||
        (decide (H.Adj p.2 q.2) && (p.1 == q.1))

theorem ruleAdj_def [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : MoveRule) (p q : V × V) :
    ruleAdj H R p q = match R with
      | .traditional =>
          (p != q) &&
            (decide (H.Adj p.1 q.1) || (p.1 == q.1)) &&
            (decide (H.Adj p.2 q.2) || (p.2 == q.2))
      | .active =>
          decide (H.Adj p.1 q.1) && decide (H.Adj p.2 q.2)
      | .lazy =>
          (decide (H.Adj p.1 q.1) && (p.2 == q.2)) ||
            (decide (H.Adj p.2 q.2) && (p.1 == q.1)) := by rfl

/-- The computable adjacency predicate `ruleAdj` agrees with adjacency in `ruleProduct H R`. -/
@[simp, grind =]
theorem ruleAdj_eq_true_iff [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : MoveRule) (p q : V × V) :
    ruleAdj H R p q = true ↔ (ruleProduct H R).Adj p q := by
  cases R with
  | traditional =>
    simp only [ruleAdj_def, ruleProduct_traditional, strongProd_adj, Bool.and_eq_true,
      Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, and_assoc]
    tauto
  | active =>
    simp only [ruleAdj_def, ruleProduct_active, tensorProd_adj, Bool.and_eq_true,
      decide_eq_true_eq]
  | lazy =>
    simp only [ruleAdj_def, ruleProduct_lazy, boxProd_adj, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq]

/-- Unified dispatch to the six graph spans indexed by movement rule `R` and traversal `goal`. -/
noncomputable def targetSpan (H : SimpleGraph V) : MoveRule → SpanGoal → ℕ
  | .traditional, .vertex => H.strongVertexSpan
  | .traditional, .edge => strongEdgeSpan H
  | .active, .vertex => H.directVertexSpan
  | .active, .edge => directEdgeSpan H
  | .lazy, .vertex => H.cartesianVertexSpan
  | .lazy, .edge => cartesianEdgeSpan H

theorem targetSpan_def (H : SimpleGraph V) (R : MoveRule) (goal : SpanGoal) :
    targetSpan H R goal = match R, goal with
      | .traditional, .vertex => H.strongVertexSpan
      | .traditional, .edge => strongEdgeSpan H
      | .active, .vertex => H.directVertexSpan
      | .active, .edge => directEdgeSpan H
      | .lazy, .vertex => H.cartesianVertexSpan
      | .lazy, .edge => cartesianEdgeSpan H := by
  cases R <;> cases goal <;> rfl

@[simp, grind =]
theorem targetSpan_traditional_vertex (H : SimpleGraph V) :
    targetSpan H .traditional .vertex = H.strongVertexSpan := by rfl

@[simp, grind =]
theorem targetSpan_traditional_edge (H : SimpleGraph V) :
    targetSpan H .traditional .edge = strongEdgeSpan H := by rfl

@[simp, grind =]
theorem targetSpan_active_vertex (H : SimpleGraph V) :
    targetSpan H .active .vertex = H.directVertexSpan := by rfl

@[simp, grind =]
theorem targetSpan_active_edge (H : SimpleGraph V) :
    targetSpan H .active .edge = directEdgeSpan H := by rfl

@[simp, grind =]
theorem targetSpan_lazy_vertex (H : SimpleGraph V) :
    targetSpan H .lazy .vertex = H.cartesianVertexSpan := by rfl

@[simp, grind =]
theorem targetSpan_lazy_edge (H : SimpleGraph V) :
    targetSpan H .lazy .edge = cartesianEdgeSpan H := by rfl

/-- Spanning predicate on a subgraph `Z` of `ruleProduct H R` corresponding to `goal`. -/
def SubgraphSpansGoal (H : SimpleGraph V) (R : MoveRule) (goal : SpanGoal)
    (Z : (ruleProduct H R).Subgraph) : Prop :=
  match goal with
  | .vertex => Z.SpansBothFactors
  | .edge => Subgraph.EdgeSpansBothFactors Z H

theorem subgraphSpansGoal_def (H : SimpleGraph V) (R : MoveRule) (goal : SpanGoal)
    (Z : (ruleProduct H R).Subgraph) :
    SubgraphSpansGoal H R goal Z = match goal with
      | .vertex => Z.SpansBothFactors
      | .edge => Subgraph.EdgeSpansBothFactors Z H := by rfl

@[simp, grind =]
theorem subgraphSpansGoal_vertex {H : SimpleGraph V} {R : MoveRule}
    {Z : (ruleProduct H R).Subgraph} :
    SubgraphSpansGoal H R .vertex Z ↔ Z.SpansBothFactors := Iff.rfl

@[simp, grind =]
theorem subgraphSpansGoal_edge {H : SimpleGraph V} {R : MoveRule}
    {Z : (ruleProduct H R).Subgraph} :
    SubgraphSpansGoal H R .edge Z ↔ Subgraph.EdgeSpansBothFactors Z H := Iff.rfl

/-- Every span variant of a finite connected graph is bounded above by `H.radius.toNat`. -/
theorem targetSpan_le_toNat_radius [Finite V] {H : SimpleGraph V} (hH : H.Connected)
    (R : MoveRule) (goal : SpanGoal) :
    targetSpan H R goal ≤ H.radius.toNat := by
  cases R <;> cases goal
  · exact hH.strongVertexSpan_le_toNat_radius
  · exact strongEdgeSpan_le_toNat_radius hH
  · exact hH.directVertexSpan_le_toNat_radius
  · exact directEdgeSpan_le_toNat_radius hH
  · exact hH.cartesianVertexSpan_le_toNat_radius
  · exact cartesianEdgeSpan_le_toNat_radius hH

/-- Unified product-subgraph characterization of `d ≤ targetSpan H R goal` across all six
movement-rule and traversal-goal variants. -/
theorem le_targetSpan_iff_exists_subgraph [Finite V] {H : SimpleGraph V} (hH : H.Connected)
    (R : MoveRule) (goal : SpanGoal) (d : ℕ) :
    d ≤ targetSpan H R goal ↔
      ∃ Z : (ruleProduct H R).Subgraph,
        Z.Connected ∧ SubgraphSpansGoal H R goal Z ∧ d ≤ Z.projDistMin H := by
  cases R <;> cases goal
  · exact le_strongVertexSpan_iff_exists_subgraph hH d
  · exact le_strongEdgeSpan_iff_exists_subgraph hH d
  · exact le_directVertexSpan_iff_exists_subgraph hH d
  · exact le_directEdgeSpan_iff_exists_subgraph hH d
  · exact le_cartesianVertexSpan_iff_exists_subgraph hH d
  · exact le_cartesianEdgeSpan_iff_exists_subgraph hH d

/-- Predicate expressing that `f, g : W → V` form a valid two-player traversal from `K` to `H`
under movement rules `R` and traversal objective `goal`. -/
def IsRuleWalk {W : Type*} (K : SimpleGraph W) (H : SimpleGraph V)
    (R : MoveRule) (goal : SpanGoal) (f g : W → V) : Prop :=
  (match R with
    | .traditional => IsWeakHom K H f ∧ IsWeakHom K H g
    | .active => IsAlignedWeakHom K H f g
    | .lazy => IsOppositeWeakHom K H f g) ∧
  (match goal with
    | .vertex => Function.Surjective f ∧ Function.Surjective g
    | .edge => IsEdgeSurjective K H f ∧ IsEdgeSurjective K H g)

theorem isRuleWalk_def {W : Type*} (K : SimpleGraph W) (H : SimpleGraph V)
    (R : MoveRule) (goal : SpanGoal) (f g : W → V) :
    IsRuleWalk K H R goal f g =
      ((match R with
        | .traditional => IsWeakHom K H f ∧ IsWeakHom K H g
        | .active => IsAlignedWeakHom K H f g
        | .lazy => IsOppositeWeakHom K H f g) ∧
      (match goal with
        | .vertex => Function.Surjective f ∧ Function.Surjective g
        | .edge => IsEdgeSurjective K H f ∧ IsEdgeSurjective K H g)) := by rfl

@[simp, grind =]
theorem isRuleWalk_iff {W : Type*} {K : SimpleGraph W} {H : SimpleGraph V}
    {R : MoveRule} {goal : SpanGoal} {f g : W → V} :
    IsRuleWalk K H R goal f g ↔
      (match R with
        | .traditional => IsWeakHom K H f ∧ IsWeakHom K H g
        | .active => IsAlignedWeakHom K H f g
        | .lazy => IsOppositeWeakHom K H f g) ∧
      (match goal with
        | .vertex => Function.Surjective f ∧ Function.Surjective g
        | .edge => IsEdgeSurjective K H f ∧ IsEdgeSurjective K H g) := Iff.rfl

private lemma isRuleWalk_of_isStrictTraversalPair {W : Type*} {K : SimpleGraph W}
    {H : SimpleGraph V} {R : MoveRule} {goal : SpanGoal} {f g : W → V}
    (hs : IsStrictTraversalPair (ruleProduct H R) K f g)
    (hgoal : match goal with
      | .vertex => True
      | .edge => IsEdgeSurjective K H f ∧ IsEdgeSurjective K H g) :
    IsRuleWalk K H R goal f g := by
  have htp := IsStrictTraversalPair.isTraversalPair hs
  refine isRuleWalk_iff.mpr ⟨?_, ?_⟩
  · cases R with
    | traditional =>
      exact ⟨isWeakHom_iff.mpr fun _ _ hxy ↦
          (strongProd_adjOrEq_iff.mp (IsTraversalPair.map_adj htp hxy)).1,
        isWeakHom_iff.mpr fun _ _ hxy ↦
          (strongProd_adjOrEq_iff.mp (IsTraversalPair.map_adj htp hxy)).2⟩
    | active =>
      exact isAlignedWeakHom_iff_adjOrEq_tensorProd.mpr fun _ _ hxy ↦
        IsTraversalPair.map_adj htp hxy
    | lazy =>
      exact isOppositeWeakHom_iff_adj_boxProd.mpr fun _ _ hxy ↦
        (isStrictTraversalPair_iff.mp hs).2.2.2 hxy
  · cases goal with
    | vertex =>
      exact ⟨(isStrictTraversalPair_iff.mp hs).2.1, (isStrictTraversalPair_iff.mp hs).2.2.1⟩
    | edge => exact hgoal

/-- Path-walk characterization of `D ≤ targetSpan H R goal` across all movement rules and goals. -/
theorem le_targetSpan_iff_exists_walk [Finite V] {H : SimpleGraph V} (hH : H.Connected)
    (R : MoveRule) (goal : SpanGoal) (D : ℕ) :
    D ≤ targetSpan H R goal ↔
      ∃ (n : ℕ) (f g : Fin (n + 1) → V),
        IsRuleWalk (pathGraph (n + 1)) H R goal f g ∧
        ∀ i : Fin (n + 1), D ≤ H.dist (f i) (g i) := by
  constructor
  · intro hD
    obtain ⟨Z, hZconn, hZspan, hZdist⟩ :=
      (le_targetSpan_iff_exists_subgraph hH R goal D).mp hD
    cases goal with
    | vertex =>
      obtain ⟨l, f, g, hs, hdist⟩ :=
        hZconn.exists_isStrictTraversalPair (subgraphSpansGoal_vertex.mp hZspan)
      have hne0 : l ≠ 0 := fun hl0 ↦ by
        subst hl0
        exact not_isEmpty_iff.mpr (isStrictTraversalPair_iff.mp hs).1.nonempty inferInstance
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne0
      refine ⟨n, f, g, isRuleWalk_of_isStrictTraversalPair hs trivial, fun i ↦ ?_⟩
      exact (hZdist.trans hdist.symm.le).trans (H.pairDistMin_le f g i)
    | edge =>
      obtain ⟨n, f, g, hs, hfe, hge, hdist⟩ :=
        Subgraph.Connected.exists_strict_edgeSurjective_path hZconn
          (subgraphSpansGoal_edge.mp hZspan)
      refine ⟨n, f, g, isRuleWalk_of_isStrictTraversalPair hs ⟨hfe, hge⟩, fun i ↦ ?_⟩
      exact (hZdist.trans hdist.symm.le).trans (H.pairDistMin_le f g i)
  · rintro ⟨n, f, g, hrw, hdist⟩
    have hmin : D ≤ H.pairDistMin f g := (H.le_pairDistMin_iff).mpr hdist
    have hconn := connected_pathGraph_add_one n
    rcases isRuleWalk_iff.mp hrw with ⟨hm, hg⟩
    refine hmin.trans ?_
    cases R <;> cases goal
    · exact le_strongVertexSpan_of_connected hH hconn hm.1 hm.2 hg.1 hg.2
    · exact le_strongEdgeSpan_of_connected hH hconn hm.1 hm.2 hg.1 hg.2
    · exact le_directVertexSpan_of_connected hH hconn hm hg.1 hg.2
    · exact le_directEdgeSpan_of_connected hH hconn hm hg.1 hg.2
    · exact le_cartesianVertexSpan_of_connected hH hconn hm hg.1 hg.2
    · exact le_cartesianEdgeSpan_of_connected hH hconn hm hg.1 hg.2

end MovementRules

/-! ### 2. Computable Shortest-Path Distances and Radius -/

section ComputableMetric

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single breadth-first expansion step adding all `H`-neighbors of `S`. -/
def bfsStep (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) : Finset V :=
  S ∪ Finset.univ.filter fun w ↦ decide (∃ x ∈ S, H.Adj x w)

theorem bfsStep_def (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) :
    bfsStep H S = S ∪ Finset.univ.filter fun w ↦ decide (∃ x ∈ S, H.Adj x w) := by rfl

@[simp, grind =]
theorem mem_bfsStep_iff (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) (w : V) :
    w ∈ bfsStep H S ↔ w ∈ S ∨ ∃ x ∈ S, H.Adj x w := by
  simp [bfsStep_def]

/-- Breadth-first closed ball of radius `k` centered at `u` in `H`. -/
def bfsBall (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) : ℕ → Finset V
  | 0 => {u}
  | k + 1 => bfsStep H (bfsBall H u k)

theorem bfsBall_zero (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) :
    bfsBall H u 0 = {u} := by rfl

theorem bfsBall_succ (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) (k : ℕ) :
    bfsBall H u (k + 1) = bfsStep H (bfsBall H u k) := by rfl

/-- Monotonicity of breadth-first balls in the radius parameter. -/
theorem bfsBall_subset_of_le (H : SimpleGraph V) [DecidableRel H.Adj] (u : V)
    {j k : ℕ} (hjk : j ≤ k) :
    bfsBall H u j ⊆ bfsBall H u k := by
  induction k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hjk
    exact Finset.Subset.rfl
  | succ k ih =>
    rcases Nat.le_succ_iff.mp hjk with hle | rfl
    · intro w hw
      rw [bfsBall_succ, mem_bfsStep_iff]
      exact Or.inl (ih hle hw)
    · exact Finset.Subset.rfl

/-- Stabilization of breadth-first balls once one step adds no new vertices. -/
theorem bfsBall_add_eq_of_succ_eq (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) {d : ℕ}
    (hs : bfsBall H u (d + 1) = bfsBall H u d) (m : ℕ) :
    bfsBall H u (d + m) = bfsBall H u d := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, bfsBall_succ, ih]
    exact hs

/-- Membership in `bfsBall H u k` is equivalent to `H.edist u v ≤ k`. -/
theorem mem_bfsBall_iff_edist_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) (k : ℕ) :
    v ∈ bfsBall H u k ↔ H.edist u v ≤ (k : ℕ∞) := by
  induction k generalizing v with
  | zero =>
    simp only [bfsBall_zero, Finset.mem_singleton, Nat.cast_zero, nonpos_iff_eq_zero,
      SimpleGraph.edist_eq_zero_iff]
    exact eq_comm
  | succ k ih =>
    rw [bfsBall_succ, mem_bfsStep_iff]
    constructor
    · rintro (hv | ⟨x, hx, hxv⟩)
      · exact (ih v).mp hv |>.trans (by exact_mod_cast Nat.le_succ k)
      · have hux : H.edist u x ≤ (k : ℕ∞) := (ih x).mp hx
        have hstep : H.edist x v ≤ 1 := hxv.toWalk.edist_le
        calc H.edist u v ≤ H.edist u x + H.edist x v := SimpleGraph.edist_triangle
          _ ≤ (k : ℕ∞) + 1 := add_le_add hux hstep
          _ = ((k + 1 : ℕ) : ℕ∞) := by simp
    · intro hle
      have hne : H.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top (k + 1)) hle
      have hr : H.Reachable u v := edist_ne_top_iff_reachable.mp hne
      obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      have hplen : p.length ≤ k + 1 := by
        rw [hp]
        have hcoe : (H.dist u v : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := by
          rw [hr.coe_dist_eq_edist]
          exact hle
        exact_mod_cast hcoe
      cases hrev : p.reverse with
      | nil => exact Or.inl ((ih _).mpr (by simp [SimpleGraph.edist_self]))
      | @cons _ x _ hvx q =>
        right
        refine ⟨x, (ih x).mpr ?_, hvx.symm⟩
        have hqlen : q.reverse.length ≤ k := by
          have hl : p.reverse.length = p.length := Walk.length_reverse p
          rw [hrev, Walk.length_cons] at hl
          rw [Walk.length_reverse]
          omega
        exact q.reverse.edist_le.trans (by exact_mod_cast hqlen)

/-- Tail-recursive search returning the least distance `d` in `[cur, cur + fuel]` at which `v`
first enters the breadth-first ball. -/
def findDistAux (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    ℕ → ℕ → Finset V → Option ℕ
  | 0, d, S => if v ∈ S then some d else none
  | fuel + 1, d, S =>
      if v ∈ S then some d
      else findDistAux H v fuel (d + 1) (bfsStep H S)

private lemma findDistAux_eq_some_iff (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) (fuel d k : ℕ) (hprev : ∀ j < d, v ∉ bfsBall H u j) :
    findDistAux H v fuel d (bfsBall H u d) = some k ↔
      d ≤ k ∧ k ≤ d + fuel ∧ v ∈ bfsBall H u k ∧ ∀ j < k, v ∉ bfsBall H u j := by
  induction fuel generalizing d with
  | zero =>
    simp only [findDistAux, add_zero]
    split_ifs with hv
    · constructor
      · intro h
        obtain rfl := Option.some.inj h
        exact ⟨le_rfl, le_rfl, hv, hprev⟩
      · rintro ⟨h1, h2, _, _⟩
        have : d = k := le_antisymm h1 h2
        rw [this]
    · constructor
      · intro h; cases h
      · rintro ⟨h1, h2, hvk, _⟩
        have : k = d := le_antisymm h2 h1
        exact absurd (this ▸ hvk) hv
  | succ fuel ih =>
    simp only [findDistAux]
    split_ifs with hv
    · constructor
      · intro h
        obtain rfl := Option.some.inj h
        exact ⟨le_rfl, Nat.le_add_right d (fuel + 1), hv, hprev⟩
      · rintro ⟨h1, _, _, hmin⟩
        have heq : d = k := by
          by_contra hne
          exact hmin d (lt_of_le_of_ne h1 hne) hv
        rw [heq]
    · have hprev' : ∀ j < d + 1, v ∉ bfsBall H u j := fun j hj ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hprev j hlt
        · exact hv
      rw [← bfsBall_succ, ih (d + 1) hprev']
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨by omega, by omega, h3, h4⟩
      · rintro ⟨h1, h2, h3, h4⟩
        have hne : d ≠ k := fun heq ↦ hv (heq ▸ h3)
        exact ⟨by omega, by omega, h3, h4⟩

/-- Computable shortest-path distance in `H` from `u` to `v` via breadth-first search. -/
def computeDist (H : SimpleGraph V) [DecidableRel H.Adj] (u v : V) : ℕ :=
  (findDistAux H v (Fintype.card V) 0 {u}).getD 0

theorem computeDist_def (H : SimpleGraph V) [DecidableRel H.Adj] (u v : V) :
    computeDist H u v = (findDistAux H v (Fintype.card V) 0 {u}).getD 0 := by rfl

/-- If `k ≤ Fintype.card V` is the least radius at which `v ∈ bfsBall H u k`, then
`computeDist H u v = k`. -/
theorem computeDist_eq_of_mem_bfsBall (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) {k : ℕ} (hk : k ≤ Fintype.card V) (hv : v ∈ bfsBall H u k)
    (hmin : ∀ j < k, v ∉ bfsBall H u j) :
    computeDist H u v = k := by
  have hfind : findDistAux H v (Fintype.card V) 0 {u} = some k := by
    rw [← bfsBall_zero H u, findDistAux_eq_some_iff H u v (Fintype.card V) 0 k (by simp)]
    exact ⟨Nat.zero_le k, by simpa using hk, hv, hmin⟩
  rw [computeDist_def, hfind]
  rfl

/-- If `v ∉ bfsBall H u (Fintype.card V)`, then `computeDist H u v = 0`. -/
theorem computeDist_eq_zero_of_not_mem_bfsBall (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) (hv : v ∉ bfsBall H u (Fintype.card V)) :
    computeDist H u v = 0 := by
  rw [computeDist_def]
  cases h : findDistAux H v (Fintype.card V) 0 {u} with
  | none => rfl
  | some k =>
    have hspec := (findDistAux_eq_some_iff H u v (Fintype.card V) 0 k (by simp)).mp h
    have hmem : v ∈ bfsBall H u (Fintype.card V) :=
      bfsBall_subset_of_le H u (by simpa using hspec.2.1) hspec.2.2.1
    exact absurd hmem hv

/-- `computeDist H u v` is always bounded above by `Fintype.card V`. -/
theorem computeDist_le_card (H : SimpleGraph V) [DecidableRel H.Adj] (u v : V) :
    computeDist H u v ≤ Fintype.card V := by
  rw [computeDist_def]
  cases h : findDistAux H v (Fintype.card V) 0 {u} with
  | none => exact Nat.zero_le _
  | some k =>
    have hspec := (findDistAux_eq_some_iff H u v (Fintype.card V) 0 k (by simp)).mp h
    simpa using hspec.2.1

/-- For any reachable pair `u, v`, the computable BFS distance `computeDist H u v` equals
`H.dist u v`. -/
theorem computeDist_eq_dist_of_reachable (H : SimpleGraph V) [DecidableRel H.Adj]
    {u v : V} (hr : H.Reachable u v) :
    computeDist H u v = H.dist u v := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hpath : p.toPath.1.length ≤ Fintype.card V := by
    have hnodup : p.toPath.1.support.Nodup := p.toPath.2.support_nodup
    have hcard : p.toPath.1.support.length ≤ Fintype.card V := hnodup.length_le_card
    rw [Walk.length_support] at hcard
    omega
  have hdist_le : H.dist u v ≤ Fintype.card V :=
    (SimpleGraph.dist_le p.toPath.1).trans hpath
  exact computeDist_eq_of_mem_bfsBall H u v hdist_le
    ((mem_bfsBall_iff_edist_le H u v _).mpr (by rw [hr.coe_dist_eq_edist]))
    fun j hj ↦ by
      rw [mem_bfsBall_iff_edist_le, ← hr.coe_dist_eq_edist]
      exact not_le.mpr (by exact_mod_cast hj)

/-- For a connected finite graph `H`, `computeDist H u v` equals `H.dist u v`. -/
theorem computeDist_eq_dist {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : H.Connected) (u v : V) :
    computeDist H u v = H.dist u v :=
  computeDist_eq_dist_of_reachable H (hH u v)

/-- Computable eccentricity of vertex `u` in `H`. -/
def computeEccent (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) : ℕ :=
  Finset.univ.sup fun v ↦ computeDist H u v

theorem computeEccent_def (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) :
    computeEccent H u = Finset.univ.sup fun v ↦ computeDist H u v := by rfl

/-- `computeEccent H u` is bounded above by `Fintype.card V`. -/
theorem computeEccent_le_card (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) :
    computeEccent H u ≤ Fintype.card V := by
  rw [computeEccent_def]
  exact Finset.sup_le fun v _ ↦ computeDist_le_card H u v

/-- For a connected finite graph `H`, `computeEccent H u` equals `(H.eccent u).toNat`. -/
theorem computeEccent_eq_toNat_eccent {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : H.Connected) (u : V) :
    computeEccent H u = (H.eccent u).toNat := by
  rw [computeEccent_def]
  apply le_antisymm
  · exact Finset.sup_le fun v _ ↦ by
      rw [computeDist_eq_dist hH]
      exact hH.dist_le_toNat_eccent u v
  · obtain ⟨v, hv⟩ := hH.exists_dist_eq_toNat_eccent u
    rw [← hv, ← computeDist_eq_dist hH u v]
    exact Finset.le_sup (f := fun v ↦ computeDist H u v) (Finset.mem_univ v)

/-- Computable radius of a finite graph `H` (minimum eccentricity over all vertices, `0` if
empty). -/
def computeRadius (H : SimpleGraph V) [DecidableRel H.Adj] : ℕ :=
  if h : (Finset.univ : Finset V).Nonempty then
    Finset.univ.inf' h fun u ↦ computeEccent H u
  else 0

theorem computeRadius_def (H : SimpleGraph V) [DecidableRel H.Adj] :
    computeRadius H =
      if h : (Finset.univ : Finset V).Nonempty then
        Finset.univ.inf' h fun u ↦ computeEccent H u
      else 0 := by rfl

/-- `computeRadius H` is always bounded above by `Fintype.card V`. -/
theorem computeRadius_le_card (H : SimpleGraph V) [DecidableRel H.Adj] :
    computeRadius H ≤ Fintype.card V := by
  rw [computeRadius_def]
  split_ifs with h
  · obtain ⟨u, hu⟩ := h
    exact (Finset.inf'_le (f := fun u ↦ computeEccent H u) hu).trans (computeEccent_le_card H u)
  · exact Nat.zero_le _

/-- For a connected finite graph `H`, `computeRadius H` equals `H.radius.toNat`. -/
theorem computeRadius_eq_toNat_radius {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : H.Connected) :
    computeRadius H = H.radius.toNat := by
  obtain ⟨u₀⟩ := hH.nonempty
  have hne : (Finset.univ : Finset V).Nonempty := ⟨u₀, Finset.mem_univ u₀⟩
  rw [computeRadius_def]
  split_ifs
  apply le_antisymm
  · obtain ⟨u, _, hu⟩ := hH.exists_mem_center_toNat_eccent_eq
    rw [← hu, ← computeEccent_eq_toNat_eccent hH u]
    exact Finset.inf'_le (f := fun u ↦ computeEccent H u) (Finset.mem_univ u)
  · exact Finset.le_inf' hne _ fun u _ ↦ by
      rw [computeEccent_eq_toNat_eccent hH]
      exact hH.toNat_radius_le_toNat_eccent u

end ComputableMetric

/-! ### 3. Safe Distance Subgraph, Component Decomposition, and Decision Algorithm -/

section SafeSubgraphAndAlgD

variable {V : Type*}

/-- The maximal induced subgraph `G_I` of `ruleProduct H R` on vertex pairs at `H`-distance at
least `D`. -/
noncomputable def safeDistanceSubgraph (H : SimpleGraph V) (D : ℕ) (R : MoveRule) :
    (ruleProduct H R).Subgraph :=
  (⊤ : (ruleProduct H R).Subgraph).induce {p : V × V | D ≤ H.dist p.1 p.2}

theorem safeDistanceSubgraph_def (H : SimpleGraph V) (D : ℕ) (R : MoveRule) :
    safeDistanceSubgraph H D R =
      (⊤ : (ruleProduct H R).Subgraph).induce {p : V × V | D ≤ H.dist p.1 p.2} := by rfl

@[simp, grind =]
theorem safeDistanceSubgraph_verts (H : SimpleGraph V) (D : ℕ) (R : MoveRule) :
    (safeDistanceSubgraph H D R).verts = {p : V × V | D ≤ H.dist p.1 p.2} := by rfl

@[simp, grind =]
theorem safeDistanceSubgraph_adj (H : SimpleGraph V) (D : ℕ) (R : MoveRule) {p q : V × V} :
    (safeDistanceSubgraph H D R).Adj p q ↔
      D ≤ H.dist p.1 p.2 ∧ D ≤ H.dist q.1 q.2 ∧ (ruleProduct H R).Adj p q := by
  simp [safeDistanceSubgraph_def, Subgraph.induce_adj]

/-- Induced subgraph of `ruleProduct H R` on a finite subset `verts : Finset (V × V)`. -/
abbrev inducedProdSubgraph (H : SimpleGraph V) (R : MoveRule) (verts : Finset (V × V)) :
    (ruleProduct H R).Subgraph :=
  (⊤ : (ruleProduct H R).Subgraph).induce (verts : Set (V × V))

private lemma subgraphSpansGoal_mono {H : SimpleGraph V} {R : MoveRule} {goal : SpanGoal}
    {Z₁ Z₂ : (ruleProduct H R).Subgraph} (hle : Z₁ ≤ Z₂)
    (hspan : SubgraphSpansGoal H R goal Z₁) :
    SubgraphSpansGoal H R goal Z₂ := by
  cases goal with
  | vertex =>
    rw [subgraphSpansGoal_vertex, Subgraph.spansBothFactors_iff] at hspan ⊢
    intro v
    obtain ⟨⟨w, hw⟩, ⟨u, hu⟩⟩ := hspan v
    exact ⟨⟨w, hle.1 hw⟩, ⟨u, hle.1 hu⟩⟩
  | edge =>
    rw [subgraphSpansGoal_edge, Subgraph.edgeSpansBothFactors_iff,
      Subgraph.spansBothFactors_iff] at hspan ⊢
    refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
    · obtain ⟨⟨w, hw⟩, ⟨u, hu⟩⟩ := hspan.1 v
      exact ⟨⟨w, hle.1 hw⟩, ⟨u, hle.1 hu⟩⟩
    · obtain ⟨p, q, hpq, hp1, hq1⟩ := hspan.2.1 huv
      exact ⟨p, q, hle.2 hpq, hp1, hq1⟩
    · obtain ⟨p, q, hpq, hp2, hq2⟩ := hspan.2.2 huv
      exact ⟨p, q, hle.2 hpq, hp2, hq2⟩

section DecidableSteps

variable [DecidableEq V]

/-- Single breadth-first expansion step inside a subset `verts` of `ruleProduct H R`. -/
def safeStep (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts S : Finset (V × V)) : Finset (V × V) :=
  S ∪ verts.filter fun q ↦ decide (∃ p ∈ S, ruleAdj H R p q = true)

theorem safeStep_def (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts S : Finset (V × V)) :
    safeStep H R verts S =
      S ∪ verts.filter fun q ↦ decide (∃ p ∈ S, ruleAdj H R p q = true) := by rfl

@[simp, grind =]
theorem mem_safeStep_iff (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts S : Finset (V × V)) (q : V × V) :
    q ∈ safeStep H R verts S ↔
      q ∈ S ∨ (q ∈ verts ∧ ∃ p ∈ S, (ruleProduct H R).Adj p q) := by
  simp [safeStep_def]

/-- Iterated breadth-first closure inside `verts` with early termination upon reaching a fixed
point. -/
def safeReach (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts : Finset (V × V)) : ℕ → Finset (V × V) → Finset (V × V)
  | 0, S => S
  | k + 1, S =>
      let S' := safeStep H R verts S
      if S' = S then S else safeReach H R verts k S'

private lemma safeReach_eq_iterate (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts : Finset (V × V)) (k : ℕ) (S : Finset (V × V)) :
    safeReach H R verts k S = (safeStep H R verts)^[k] S := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    simp only [safeReach, Function.iterate_succ_apply]
    split_ifs with hfix
    · clear ih
      induction k with
      | zero => exact hfix.symm
      | succ k ihk => rw [Function.iterate_succ_apply', ← ihk, hfix]
    · exact ih (safeStep H R verts S)

private lemma iterate_safeStep_subset (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts S : Finset (V × V)) (hS : S ⊆ verts) (k : ℕ) :
    (safeStep H R verts)^[k] S ⊆ verts := by
  induction k generalizing S with
  | zero => exact hS
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine ih _ fun q hq ↦ ?_
    rcases (mem_safeStep_iff H R verts S q).mp hq with hqS | ⟨hqV, _⟩
    · exact hS hqS
    · exact hqV

private lemma mem_iterate_safeStep_iff (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts : Finset (V × V)) {p : V × V} (hp : p ∈ verts) (q : V × V) (k : ℕ) :
    q ∈ (safeStep H R verts)^[k] {p} ↔
      ∃ hq : q ∈ verts,
        ∃ w : (inducedProdSubgraph H R verts).coe.Walk ⟨p, hp⟩ ⟨q, hq⟩, w.length ≤ k := by
  induction k generalizing q with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Finset.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl
      exact ⟨hp, .nil, rfl⟩
    · rintro ⟨hq, w, hlen⟩
      cases w with
      | nil => rfl
      | cons _ _ => simp at hlen
  | succ k ih =>
    rw [Function.iterate_succ_apply', mem_safeStep_iff]
    constructor
    · rintro (hq | ⟨hq, r, hr, hrq⟩)
      · obtain ⟨hq', w, hw⟩ := (ih q).mp hq
        exact ⟨hq', w, hw.trans (Nat.le_succ k)⟩
      · obtain ⟨hr', w, hw⟩ := (ih r).mp hr
        have hadj : (inducedProdSubgraph H R verts).coe.Adj ⟨r, hr'⟩ ⟨q, hq⟩ :=
          ⟨hr', hq, hrq⟩
        exact ⟨hq, w.append (Walk.cons hadj .nil), by simp [Walk.length_append]; omega⟩
    · rintro ⟨hq, w, hw⟩
      cases hrev : w.reverse with
      | nil => exact Or.inl ((ih _).mpr ⟨hp, .nil, Nat.zero_le k⟩)
      | @cons _ r _ hqr w' =>
        right
        refine ⟨hq, r.1, (ih r.1).mpr ⟨r.2, w'.reverse, ?_⟩, hqr.2.2.symm⟩
        have hl : w.reverse.length = w.length := Walk.length_reverse w
        rw [hrev, Walk.length_cons] at hl
        rw [Walk.length_reverse]
        omega

/-- Computable connected component of `p` inside `verts` in `ruleProduct H R`. -/
def safeComponentIn (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts : Finset (V × V)) (p : V × V) : Finset (V × V) :=
  safeReach H R verts verts.card {p}

theorem safeComponentIn_def (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts : Finset (V × V)) (p : V × V) :
    safeComponentIn H R verts p = safeReach H R verts verts.card {p} := by rfl

/-- Iteration characterization of `safeComponentIn`. -/
theorem safeComponentIn_eq_iterate (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts : Finset (V × V)) (p : V × V) :
    safeComponentIn H R verts p = (safeStep H R verts)^[verts.card] {p} := by
  rw [safeComponentIn_def, safeReach_eq_iterate]

/-- Stabilization of `safeStep` iteration once a fixed point is reached. -/
theorem iterate_safeStep_eq_of_fix (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts S : Finset (V × V)) (hfix : safeStep H R verts S = S) (m : ℕ) :
    (safeStep H R verts)^[m] S = S := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, hfix, ih]

/-- Membership in `safeComponentIn H R verts p` is equivalent to reachability from `p` inside the
induced subgraph on `verts`. -/
theorem mem_safeComponentIn_iff (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts : Finset (V × V)) {p : V × V} (hp : p ∈ verts) (q : V × V) :
    q ∈ safeComponentIn H R verts p ↔
      ∃ hq : q ∈ verts, (inducedProdSubgraph H R verts).coe.Reachable ⟨p, hp⟩ ⟨q, hq⟩ := by
  rw [safeComponentIn_def, safeReach_eq_iterate, mem_iterate_safeStep_iff H R verts hp]
  constructor
  · rintro ⟨hq, w, _⟩
    exact ⟨hq, ⟨w⟩⟩
  · rintro ⟨hq, ⟨w⟩⟩
    refine ⟨hq, w.toPath.1, ?_⟩
    have hnodup : (w.toPath.1.support.map Subtype.val).Nodup :=
      w.toPath.2.support_nodup.map Subtype.val_injective
    have hsub : (w.toPath.1.support.map Subtype.val).toFinset ⊆ verts := by
      intro x hx
      simp only [List.mem_toFinset, List.mem_map] at hx
      rcases hx with ⟨y, _, rfl⟩
      exact y.2
    have hcard : w.toPath.1.support.length ≤ verts.card := by
      calc w.toPath.1.support.length
          = (w.toPath.1.support.map Subtype.val).length := (List.length_map _).symm
        _ = (w.toPath.1.support.map Subtype.val).toFinset.card :=
          (List.toFinset_card_of_nodup hnodup).symm
        _ ≤ verts.card := Finset.card_le_card hsub
    rw [Walk.length_support] at hcard
    omega

/-- Connected components in `verts` are subsets of `verts`. -/
theorem safeComponentIn_subset (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts : Finset (V × V)) {p : V × V} (hp : p ∈ verts) :
    safeComponentIn H R verts p ⊆ verts := by
  rw [safeComponentIn_def, safeReach_eq_iterate]
  exact iterate_safeStep_subset H R verts {p} (Finset.singleton_subset_iff.mpr hp) verts.card

/-- Every vertex `p ∈ verts` belongs to its own component `safeComponentIn H R verts p`. -/
theorem mem_safeComponentIn_self (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts : Finset (V × V)) {p : V × V} (hp : p ∈ verts) :
    p ∈ safeComponentIn H R verts p :=
  (mem_safeComponentIn_iff H R verts hp p).mpr ⟨hp, Reachable.refl _⟩

/-- Two vertices in the same component of `verts` determine identical components. -/
theorem safeComponentIn_eq_of_mem (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts : Finset (V × V)) {p q : V × V} (hp : p ∈ verts)
    (hq : q ∈ safeComponentIn H R verts p) :
    safeComponentIn H R verts q = safeComponentIn H R verts p := by
  obtain ⟨hqV, hpq⟩ := (mem_safeComponentIn_iff H R verts hp q).mp hq
  ext r
  rw [mem_safeComponentIn_iff H R verts hqV, mem_safeComponentIn_iff H R verts hp]
  exact ⟨fun ⟨hrV, hqr⟩ ↦ ⟨hrV, hpq.trans hqr⟩, fun ⟨hrV, hpr⟩ ↦ ⟨hrV, hpq.symm.trans hpr⟩⟩

/-- Closure of `safeComponentIn`: any step from a vertex in `safeComponentIn H R verts p` inside
`verts` stays within `safeComponentIn H R verts p`. -/
theorem safeStep_safeComponentIn_subset (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (verts : Finset (V × V)) {p : V × V} (hp : p ∈ verts) {S : Finset (V × V)}
    (hS : S ⊆ safeComponentIn H R verts p) :
    safeStep H R verts S ⊆ safeComponentIn H R verts p := by
  intro q hq
  rcases (mem_safeStep_iff H R verts S q).mp hq with hqS | ⟨hqV, r, hrS, hrq⟩
  · exact hS hqS
  · obtain ⟨hrV, hpr⟩ := (mem_safeComponentIn_iff H R verts hp r).mp (hS hrS)
    have hadj : (inducedProdSubgraph H R verts).coe.Adj ⟨r, hrV⟩ ⟨q, hqV⟩ :=
      ⟨hrV, hqV, hrq⟩
    exact (mem_safeComponentIn_iff H R verts hp q).mpr ⟨hqV, hpr.trans hadj.reachable⟩

private lemma connected_induced_safeComponentIn (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : MoveRule) (verts : Finset (V × V)) {p : V × V} (hp : p ∈ verts) :
    (inducedProdSubgraph H R (safeComponentIn H R verts p)).Connected := by
  have hmem_self : p ∈ safeComponentIn H R verts p := mem_safeComponentIn_self H R verts hp
  have : Nonempty (inducedProdSubgraph H R (safeComponentIn H R verts p)).verts :=
    ⟨⟨p, hmem_self⟩⟩
  refine ⟨⟨?_⟩⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨haV, hpa⟩ := (mem_safeComponentIn_iff H R verts hp a).mp ha
  obtain ⟨hbV, hpb⟩ := (mem_safeComponentIn_iff H R verts hp b).mp hb
  obtain ⟨w⟩ := hpa.symm.trans hpb
  have hlift : ∀ {x y : (inducedProdSubgraph H R verts).verts}
      (hx : x.1 ∈ safeComponentIn H R verts p) (hy : y.1 ∈ safeComponentIn H R verts p)
      (q : (inducedProdSubgraph H R verts).coe.Walk x y),
      (inducedProdSubgraph H R (safeComponentIn H R verts p)).coe.Reachable
        ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
    intro x y hx hy q
    induction q with
    | nil => exact Reachable.refl _
    | @cons x₁ x₂ x₃ h₁₂ q' ih =>
      have hx₁ : (inducedProdSubgraph H R verts).coe.Reachable ⟨p, hp⟩ x₁ :=
        ((mem_safeComponentIn_iff H R verts hp x₁.1).mp hx).2
      have hx₂ : x₂.1 ∈ safeComponentIn H R verts p :=
        (mem_safeComponentIn_iff H R verts hp x₂.1).mpr ⟨x₂.2, hx₁.trans ⟨Walk.cons h₁₂ .nil⟩⟩
      have hadj : (inducedProdSubgraph H R (safeComponentIn H R verts p)).coe.Adj
          ⟨x₁.1, hx⟩ ⟨x₂.1, hx₂⟩ := ⟨hx, hx₂, h₁₂.2.2⟩
      exact hadj.reachable.trans (ih hx₂ hy)
  exact hlift (x := ⟨a, haV⟩) (y := ⟨b, hbV⟩) ha hb w

end DecidableSteps

section FintypeSteps

variable [Fintype V] [DecidableEq V]

/-- Computable check that component `C` projects surjectively onto `V` in both coordinates. -/
def componentSpansVerts (C : Finset (V × V)) : Bool :=
  decide (∀ v : V, (∃ p ∈ C, p.1 = v) ∧ (∃ p ∈ C, p.2 = v))

theorem componentSpansVerts_def (C : Finset (V × V)) :
    componentSpansVerts C =
      decide (∀ v : V, (∃ p ∈ C, p.1 = v) ∧ (∃ p ∈ C, p.2 = v)) := by rfl

/-- Computable finite set `I` of vertex pairs `(u, v)` with `computeDist H u v ≥ D`. -/
def safeVerts (H : SimpleGraph V) [DecidableRel H.Adj] (D : ℕ) : Finset (V × V) :=
  Finset.univ.filter fun p : V × V ↦ D ≤ computeDist H p.1 p.2

theorem safeVerts_def (H : SimpleGraph V) [DecidableRel H.Adj] (D : ℕ) :
    safeVerts H D = Finset.univ.filter fun p : V × V ↦ D ≤ computeDist H p.1 p.2 := by rfl

@[simp, grind =]
theorem mem_safeVerts_iff (H : SimpleGraph V) [DecidableRel H.Adj] (D : ℕ) (p : V × V) :
    p ∈ safeVerts H D ↔ D ≤ computeDist H p.1 p.2 := by
  simp [safeVerts_def]

/-- Computable finite set of all connected components of `G_I`. -/
def safeComponents (H : SimpleGraph V) [DecidableRel H.Adj] (D : ℕ) (R : MoveRule) :
    Finset (Finset (V × V)) :=
  let I := safeVerts H D
  I.image (safeComponentIn H R I)

theorem safeComponents_def (H : SimpleGraph V) [DecidableRel H.Adj] (D : ℕ) (R : MoveRule) :
    safeComponents H D R = (safeVerts H D).image (safeComponentIn H R (safeVerts H D)) := by rfl

private lemma safeComponents_pairwiseDisjoint (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) (R : MoveRule) :
    (safeComponents H D R : Set (Finset (V × V))).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  rw [Finset.mem_coe, safeComponents_def, Finset.mem_image] at hC₁ hC₂
  obtain ⟨p₁, hp₁, rfl⟩ := hC₁
  obtain ⟨p₂, hp₂, rfl⟩ := hC₂
  dsimp only [Function.onFun, id_eq]
  rw [Finset.disjoint_left]
  intro q hq₁ hq₂
  have h1 := safeComponentIn_eq_of_mem H R (safeVerts H D) hp₁ hq₁
  have h2 := safeComponentIn_eq_of_mem H R (safeVerts H D) hp₂ hq₂
  exact hne (h1.symm.trans h2)

private lemma biUnion_safeComponents (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) (R : MoveRule) :
    (safeComponents H D R).biUnion id = safeVerts H D := by
  ext p
  simp only [Finset.mem_biUnion, id_eq, safeComponents_def, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, hpq⟩
    exact safeComponentIn_subset H R (safeVerts H D) hq hpq
  · intro hp
    exact ⟨safeComponentIn H R (safeVerts H D) p, ⟨p, hp, rfl⟩,
      mem_safeComponentIn_self H R (safeVerts H D) hp⟩

/-- The cardinalities of all connected components of `G_I` sum to `|(safeVerts H D)|`. -/
theorem sum_card_safeComponents (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) (R : MoveRule) :
    ∑ C ∈ safeComponents H D R, C.card = (safeVerts H D).card := by
  have hbi := Finset.card_biUnion (safeComponents_pairwiseDisjoint H D R)
  simp only [id_eq] at hbi
  rw [← hbi, biUnion_safeComponents]

/-- Computable check that the induced subgraph on `C` projects edge-surjectively onto `H` in both
coordinates. -/
def componentSpansEdges (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (C : Finset (V × V)) : Bool :=
  componentSpansVerts C &&
    decide (∀ u v : V, H.Adj u v →
      (∃ p ∈ C, ∃ q ∈ C, ruleAdj H R p q = true ∧ p.1 = u ∧ q.1 = v) ∧
      (∃ p ∈ C, ∃ q ∈ C, ruleAdj H R p q = true ∧ p.2 = u ∧ q.2 = v))

theorem componentSpansEdges_def (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (C : Finset (V × V)) :
    componentSpansEdges H R C =
      (componentSpansVerts C &&
        decide (∀ u v : V, H.Adj u v →
          (∃ p ∈ C, ∃ q ∈ C, ruleAdj H R p q = true ∧ p.1 = u ∧ q.1 = v) ∧
          (∃ p ∈ C, ∃ q ∈ C, ruleAdj H R p q = true ∧ p.2 = u ∧ q.2 = v))) := by rfl

/-- Computable check that component `C` satisfies the projection condition for `goal`. -/
def componentSpans (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (goal : SpanGoal) (C : Finset (V × V)) : Bool :=
  match goal with
  | .vertex => componentSpansVerts C
  | .edge => componentSpansEdges H R C

theorem componentSpans_def (H : SimpleGraph V) [DecidableRel H.Adj] (R : MoveRule)
    (goal : SpanGoal) (C : Finset (V × V)) :
    componentSpans H R goal C = match goal with
      | .vertex => componentSpansVerts C
      | .edge => componentSpansEdges H R C := by rfl

private lemma componentSpans_eq_true_iff (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : MoveRule) (goal : SpanGoal) (C : Finset (V × V)) :
    componentSpans H R goal C = true ↔
      SubgraphSpansGoal H R goal (inducedProdSubgraph H R C) := by
  cases goal with
  | vertex =>
    simp only [componentSpans_def, componentSpansVerts_def, decide_eq_true_eq,
      subgraphSpansGoal_vertex, Subgraph.spansBothFactors_iff, inducedProdSubgraph,
      Subgraph.induce_verts, Finset.mem_coe]
    refine forall_congr' fun v ↦ and_congr ?_ ?_
    · exact ⟨fun ⟨p, hp, hp1⟩ ↦ ⟨p.2, hp1 ▸ hp⟩, fun ⟨w, hw⟩ ↦ ⟨(v, w), hw, rfl⟩⟩
    · exact ⟨fun ⟨p, hp, hp2⟩ ↦ ⟨p.1, hp2 ▸ hp⟩, fun ⟨u, hu⟩ ↦ ⟨(u, v), hu, rfl⟩⟩
  | edge =>
    simp only [componentSpans_def, componentSpansEdges_def, componentSpansVerts_def,
      Bool.and_eq_true, decide_eq_true_eq, ruleAdj_eq_true_iff, subgraphSpansGoal_edge,
      Subgraph.edgeSpansBothFactors_iff, Subgraph.spansBothFactors_iff, inducedProdSubgraph,
      Subgraph.induce_verts, Subgraph.induce_adj, Subgraph.top_adj, Finset.mem_coe]
    constructor
    · rintro ⟨hv, he⟩
      refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
      · obtain ⟨⟨p, hp, hp1⟩, ⟨q, hq, hq2⟩⟩ := hv v
        exact ⟨⟨p.2, hp1 ▸ hp⟩, ⟨q.1, hq2 ▸ hq⟩⟩
      · obtain ⟨p, hp, q, hq, hadj, hp1, hq1⟩ := (he u v huv).1
        exact ⟨p, q, ⟨hp, hq, hadj⟩, hp1, hq1⟩
      · obtain ⟨p, hp, q, hq, hadj, hp2, hq2⟩ := (he u v huv).2
        exact ⟨p, q, ⟨hp, hq, hadj⟩, hp2, hq2⟩
    · rintro ⟨hv, he1, he2⟩
      refine ⟨fun v ↦ ?_, fun u v huv ↦ ⟨?_, ?_⟩⟩
      · obtain ⟨⟨w, hw⟩, ⟨u, hu⟩⟩ := hv v
        exact ⟨⟨(v, w), hw, rfl⟩, ⟨(u, v), hu, rfl⟩⟩
      · obtain ⟨p, q, ⟨hp, hq, hadj⟩, hp1, hq1⟩ := he1 huv
        exact ⟨p, hp, q, hq, hadj, hp1, hq1⟩
      · obtain ⟨p, q, ⟨hp, hq, hadj⟩, hp2, hq2⟩ := he2 huv
        exact ⟨p, hp, q, hq, hadj, hp2, hq2⟩

/-- Computable decision procedure checking whether two players can traverse all vertices or edges
of `H` under movement rules `R` while maintaining distance at least `D`. -/
def existsSafeWalkAtGivenDistance (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) (R : MoveRule) (goal : SpanGoal) : Bool :=
  decide (∃ C ∈ safeComponents H D R, componentSpans H R goal C = true)

theorem existsSafeWalkAtGivenDistance_def (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) (R : MoveRule) (goal : SpanGoal) :
    existsSafeWalkAtGivenDistance H D R goal =
      decide (∃ C ∈ safeComponents H D R, componentSpans H R goal C = true) := by rfl

/-- Exact correctness of `existsSafeWalkAtGivenDistance` on any finite connected graph `H`:
returns `true` if and only if `D ≤ targetSpan H R goal`. -/
theorem existsSafeWalkAtGivenDistance_eq_true_iff {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : H.Connected) (D : ℕ) (R : MoveRule) (goal : SpanGoal) :
    existsSafeWalkAtGivenDistance H D R goal = true ↔ D ≤ targetSpan H R goal := by
  rw [existsSafeWalkAtGivenDistance_def, decide_eq_true_eq,
    le_targetSpan_iff_exists_subgraph hH R goal D]
  constructor
  · rintro ⟨C, hC, hspanC⟩
    rw [safeComponents_def, Finset.mem_image] at hC
    obtain ⟨p, hp, rfl⟩ := hC
    let Z : (ruleProduct H R).Subgraph :=
      inducedProdSubgraph H R (safeComponentIn H R (safeVerts H D) p)
    have hZconn : Z.Connected := connected_induced_safeComponentIn H R (safeVerts H D) hp
    have hZspan : SubgraphSpansGoal H R goal Z :=
      (componentSpans_eq_true_iff H R goal _).mp hspanC
    have hZdist : D ≤ Z.projDistMin H := by
      rw [Subgraph.le_projDistMin_iff hZconn.nonempty]
      intro q hq
      have hqI : q ∈ safeVerts H D := safeComponentIn_subset H R (safeVerts H D) hp hq
      rw [← computeDist_eq_dist hH]
      exact (mem_safeVerts_iff H D q).mp hqI
    exact ⟨Z, hZconn, hZspan, hZdist⟩
  · rintro ⟨Z, hZconn, hZspan, hZdist⟩
    obtain ⟨p₀, hp₀⟩ := hZconn.nonempty
    have hZverts : ∀ q ∈ Z.verts, q ∈ safeVerts H D := fun q hq ↦ by
      rw [mem_safeVerts_iff, computeDist_eq_dist hH]
      exact hZdist.trans (Z.projDistMin_le H hq)
    have hp₀I : p₀ ∈ safeVerts H D := hZverts p₀ hp₀
    let C : Finset (V × V) := safeComponentIn H R (safeVerts H D) p₀
    have hZle : Z ≤ inducedProdSubgraph H R C := by
      have hsub : ∀ q ∈ Z.verts, q ∈ C := fun q hq ↦ by
        rw [mem_safeComponentIn_iff H R (safeVerts H D) hp₀I]
        refine ⟨hZverts q hq, ?_⟩
        let φ : Z.coe →g (inducedProdSubgraph H R (safeVerts H D)).coe :=
          ⟨fun x ↦ ⟨x.1, hZverts x.1 x.2⟩,
            fun hxy ↦ ⟨hZverts _ hxy.fst_mem, hZverts _ hxy.snd_mem, Z.adj_sub hxy⟩⟩
        exact (hZconn.coe ⟨p₀, hp₀⟩ ⟨q, hq⟩).map φ
      refine ⟨fun q hq ↦ hsub q hq, fun a b hab ↦ ?_⟩
      exact ⟨hsub a hab.fst_mem, hsub b hab.snd_mem, Z.adj_sub hab⟩
    refine ⟨C, ?_, (componentSpans_eq_true_iff H R goal C).mpr (subgraphSpansGoal_mono hZle hZspan)⟩
    rw [safeComponents_def, Finset.mem_image]
    exact ⟨p₀, hp₀I, rfl⟩

/-- Walk-existence characterization of `existsSafeWalkAtGivenDistance` (`thm:algD`): returns
`true` if and only if there exist two-player walks `f, g : Fin (n + 1) → V` satisfying
`IsRuleWalk (pathGraph (n + 1)) H R goal f g` and keeping `D ≤ H.dist (f i) (g i)` at every
step. -/
theorem existsSafeWalkAtGivenDistance_eq_true_iff_exists_walk {H : SimpleGraph V}
    [DecidableRel H.Adj] (hH : H.Connected) (D : ℕ) (R : MoveRule) (goal : SpanGoal) :
    existsSafeWalkAtGivenDistance H D R goal = true ↔
      ∃ (n : ℕ) (f g : Fin (n + 1) → V),
        IsRuleWalk (pathGraph (n + 1)) H R goal f g ∧
        ∀ i : Fin (n + 1), D ≤ H.dist (f i) (g i) := by
  rw [existsSafeWalkAtGivenDistance_eq_true_iff hH D R goal,
    le_targetSpan_iff_exists_walk hH R goal D]

end FintypeSteps

end SafeSubgraphAndAlgD

/-! ### 4. Span Computation Algorithm -/

section ComputeSpanAlg

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Downward scan from `d` to `1`, returning the largest distance `i ≤ d` for which
`existsSafeWalkAtGivenDistance H i R goal = true`, or `0` if none exists. -/
def computeSpanAux (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : MoveRule) (goal : SpanGoal) : ℕ → ℕ
  | 0 => 0
  | d + 1 =>
      if existsSafeWalkAtGivenDistance H (d + 1) R goal then d + 1
      else computeSpanAux H R goal d

theorem computeSpanAux_zero (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : MoveRule) (goal : SpanGoal) :
    computeSpanAux H R goal 0 = 0 := by rfl

theorem computeSpanAux_succ (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : MoveRule) (goal : SpanGoal) (d : ℕ) :
    computeSpanAux H R goal (d + 1) =
      if existsSafeWalkAtGivenDistance H (d + 1) R goal then d + 1
      else computeSpanAux H R goal d := by rfl

/-- Computable algorithm returning the span of `H` under movement rules `R` and traversal `goal`
by scanning downward from `computeRadius H` to `1`. -/
def computeSpan (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : MoveRule) (goal : SpanGoal) : ℕ :=
  computeSpanAux H R goal (computeRadius H)

theorem computeSpan_def (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : MoveRule) (goal : SpanGoal) :
    computeSpan H R goal = computeSpanAux H R goal (computeRadius H) := by rfl

private lemma computeSpanAux_eq_targetSpan {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : H.Connected) (R : MoveRule) (goal : SpanGoal) (k : ℕ)
    (hle : targetSpan H R goal ≤ k) :
    computeSpanAux H R goal k = targetSpan H R goal := by
  induction k with
  | zero => exact (Nat.eq_zero_of_le_zero hle).symm
  | succ k ih =>
    rw [computeSpanAux_succ]
    cases h : existsSafeWalkAtGivenDistance H (k + 1) R goal with
    | true =>
      have hge : k + 1 ≤ targetSpan H R goal :=
        (existsSafeWalkAtGivenDistance_eq_true_iff hH (k + 1) R goal).mp h
      simp only [↓reduceIte]
      omega
    | false =>
      have hnot : ¬ k + 1 ≤ targetSpan H R goal := fun hge ↦ by
        have ht := (existsSafeWalkAtGivenDistance_eq_true_iff hH (k + 1) R goal).mpr hge
        rw [h] at ht
        cases ht
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega)

/-- Exact correctness of `computeSpan`: on any finite connected graph `H`, `computeSpan H R goal`
equals `targetSpan H R goal`. -/
theorem computeSpan_eq_targetSpan {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : H.Connected) (R : MoveRule) (goal : SpanGoal) :
    computeSpan H R goal = targetSpan H R goal := by
  rw [computeSpan_def]
  refine computeSpanAux_eq_targetSpan hH R goal (computeRadius H) ?_
  rw [computeRadius_eq_toNat_radius hH]
  exact targetSpan_le_toNat_radius hH R goal

end ComputeSpanAlg

/-! ### 5. Executable Non-Vacuity Witnesses -/

section ExecutableWitnesses

/-- Computable verification that the radius of `pathGraph 4` is `2`. -/
theorem computeRadius_pathGraph4 : computeRadius (pathGraph 4) = 2 := by
  decide

/-- Computable verification of all six spans of `pathGraph 4` (`1, 1, 1, 1, 0, 0`). -/
theorem computeSpan_pathGraph4_witnesses :
    computeSpan (pathGraph 4) .traditional .vertex = 1 ∧
      computeSpan (pathGraph 4) .traditional .edge = 1 ∧
      computeSpan (pathGraph 4) .active .vertex = 1 ∧
      computeSpan (pathGraph 4) .active .edge = 1 ∧
      computeSpan (pathGraph 4) .lazy .vertex = 0 ∧
      computeSpan (pathGraph 4) .lazy .edge = 0 := by
  decide

/-- Computable verification that the radius of `K_3` (`⊤ : SimpleGraph (Fin 3)`) is `1`. -/
theorem computeRadius_complete3 : computeRadius (⊤ : SimpleGraph (Fin 3)) = 1 := by
  decide

/-- Computable verification of all six spans of `K_3` (`1, 1, 1, 1, 1, 1`). -/
theorem computeSpan_complete3_witnesses :
    computeSpan (⊤ : SimpleGraph (Fin 3)) .traditional .vertex = 1 ∧
      computeSpan (⊤ : SimpleGraph (Fin 3)) .traditional .edge = 1 ∧
      computeSpan (⊤ : SimpleGraph (Fin 3)) .active .vertex = 1 ∧
      computeSpan (⊤ : SimpleGraph (Fin 3)) .active .edge = 1 ∧
      computeSpan (⊤ : SimpleGraph (Fin 3)) .lazy .vertex = 1 ∧
      computeSpan (⊤ : SimpleGraph (Fin 3)) .lazy .edge = 1 := by
  decide

/-- Decision-procedure witness on `pathGraph 4`: safety distance `1` is achievable under
traditional and active rules but not lazy rules, while distance `2` is unachievable. -/
theorem existsSafeWalkAtGivenDistance_pathGraph4_witnesses :
    existsSafeWalkAtGivenDistance (pathGraph 4) 1 .traditional .vertex = true ∧
      existsSafeWalkAtGivenDistance (pathGraph 4) 1 .active .edge = true ∧
      existsSafeWalkAtGivenDistance (pathGraph 4) 1 .lazy .vertex = false ∧
      existsSafeWalkAtGivenDistance (pathGraph 4) 2 .traditional .vertex = false := by
  decide

end ExecutableWitnesses

end Papers.arxiv_2111_08980
