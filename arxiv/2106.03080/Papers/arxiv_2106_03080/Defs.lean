module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Jannesari, "On minimal doubly
   resolving sets in graphs", arXiv:2106.03080 (arXiv:2106.03080v2),
   https://arxiv.org/abs/2106.03080. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SimpleGraph.DoublyMetric.Basic
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import PaperLib.Combinatorics.StructuralDecomposition.Twin
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Set.Card

/-!
# Paper-Specific Definitions for Doubly Resolving Sets in Graphs

This module provides the paper-specific definitions from Mohsen Jannesari, *On doubly resolving
sets in graphs* (`arXiv:2106.03080v2`), building directly on the canonical `PaperLib` carriers
`SimpleGraph.DoublyResolves`, `SimpleGraph.IsDoublyResolvingSet`, `SimpleGraph.doublyMetricDim`,
`SimpleGraph.IsDoublyResolvingBasis`, `SimpleGraph.leaves`, `SimpleGraph.IsUnicyclic`,
`SimpleGraph.IsMetricGenerator`, `SimpleGraph.metricDim`, and `SimpleGraph.AreTwins`:

1. **Ordered metric representations**: `metricRepr` and its injectivity equivalence with
   `SimpleGraph.IsMetricGenerator` (`injective_metricRepr_iff_isMetricGenerator`).
2. **Unicyclic cycle--branch carriers**: `cycleVerts`, `uniqueCycleSubgraph`, `cycleOrder`,
   `cycleBranchVerts`, and `cycleBranchTree`, together with definitional expansions, membership
   `@[simp]` lemmas, and graph-isomorphism invariance.

## Main declarations

* `Papers.arxiv_2106_03080.metricRepr`,
  `Papers.arxiv_2106_03080.injective_metricRepr_iff_isMetricGenerator`
* `Papers.arxiv_2106_03080.cycleVerts`, `Papers.arxiv_2106_03080.uniqueCycleSubgraph`,
  `Papers.arxiv_2106_03080.cycleOrder`, `Papers.arxiv_2106_03080.cycleBranchVerts`,
  `Papers.arxiv_2106_03080.cycleBranchTree`

## Source correspondence

* Section 1 (`main.tex`, lines 79--89): `metricRepr`,
  `injective_metricRepr_iff_isMetricGenerator`.
* Section 4 preliminaries (lines 363--370): `cycleVerts`, `uniqueCycleSubgraph`, `cycleOrder`,
  `cycleBranchVerts`, `cycleBranchTree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_03080

open SimpleGraph

/-! ### 1. Ordered Metric Representation -/

section MetricRepresentation

variable {V : Type*}

/-- The ordered metric representation $r(v \mid W) = (d_G(v, w_1), \ldots, d_G(v, w_k))$ of a
vertex `v` with respect to an indexed tuple `w : Fin k → V` in a simple graph `G`. -/
noncomputable def metricRepr (G : SimpleGraph V) {k : ℕ} (w : Fin k → V) (v : V) : Fin k → ℕ :=
  fun i ↦ G.dist v (w i)

/-- Definitional expansion of `metricRepr`. -/
theorem metricRepr_def (G : SimpleGraph V) {k : ℕ} (w : Fin k → V) (v : V) :
    metricRepr G w v = fun i ↦ G.dist v (w i) := by rfl

@[simp, grind =]
theorem metricRepr_apply (G : SimpleGraph V) {k : ℕ} (w : Fin k → V) (v : V) (i : Fin k) :
    metricRepr G w v i = G.dist v (w i) := by rfl

/-- On a connected graph `G`, the ordered metric representation `metricRepr G w` is injective if
and only if `Set.range w` is a metric generator (`SimpleGraph.IsMetricGenerator`) of `G`. -/
theorem injective_metricRepr_iff_isMetricGenerator {G : SimpleGraph V} (hconn : G.Connected)
    {k : ℕ} (w : Fin k → V) :
    Function.Injective (metricRepr G w) ↔ G.IsMetricGenerator (Set.range w) := by
  rw [hconn.isMetricGenerator_iff_dist]
  refine ⟨fun hinj x y hxy ↦ ?_, fun hgen x y heq ↦ ?_⟩
  · have hne : metricRepr G w x ≠ metricRepr G w y := hinj.ne hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine ⟨w i, ⟨i, rfl⟩, ?_⟩
    simpa only [metricRepr_apply, G.dist_comm] using hi
  · by_contra hxy
    obtain ⟨z, ⟨i, rfl⟩, hdist⟩ := hgen hxy
    have hval : G.dist x (w i) = G.dist y (w i) := congrFun heq i
    rw [G.dist_comm (u := x), G.dist_comm (u := y)] at hval
    exact hdist hval

end MetricRepresentation

/-! ### 2. Unicyclic Cycle--Branch Carriers -/

section UnicyclicCarriers

variable {V V' : Type*}

/-- The set of vertices of `G` lying on at least one simple cycle; for a unicyclic graph `G`, this
is the vertex set $V(C(G))$ of the unique cycle of `G`. -/
def cycleVerts (G : SimpleGraph V) : Set V :=
  {v : V | ∃ c : G.Walk v v, c.IsCycle}

/-- Definitional expansion of `cycleVerts`. -/
theorem cycleVerts_def (G : SimpleGraph V) :
    cycleVerts G = {v : V | ∃ c : G.Walk v v, c.IsCycle} := by rfl

@[simp, grind =]
theorem mem_cycleVerts_iff {G : SimpleGraph V} {v : V} :
    v ∈ cycleVerts G ↔ ∃ c : G.Walk v v, c.IsCycle := by exact Iff.rfl

/-- Graph isomorphisms map `cycleVerts G` onto `cycleVerts H`. -/
theorem cycleVerts_image_iso {G : SimpleGraph V} {H : SimpleGraph V'} (e : G ≃g H) :
    e '' cycleVerts G = cycleVerts H := by
  ext w
  refine ⟨?_, fun ⟨c, hc⟩ ↦ ⟨e.symm w, ⟨c.map e.symm.toHom, ?_⟩, e.apply_symm_apply w⟩⟩
  · rintro ⟨v, ⟨c, hc⟩, rfl⟩
    exact ⟨c.map e.toHom, hc.map e.injective⟩
  · exact hc.map e.symm.injective

/-- The induced subgraph $C(G)$ on `cycleVerts G`; when `G` is unicyclic, this is the unique cycle
subgraph of `G`. -/
def uniqueCycleSubgraph (G : SimpleGraph V) : SimpleGraph (cycleVerts G) :=
  G.induce (cycleVerts G)

/-- Definitional expansion of `uniqueCycleSubgraph`. -/
theorem uniqueCycleSubgraph_def (G : SimpleGraph V) :
    uniqueCycleSubgraph G = G.induce (cycleVerts G) := by rfl

@[simp]
theorem uniqueCycleSubgraph_adj {G : SimpleGraph V} {u v : cycleVerts G} :
    (uniqueCycleSubgraph G).Adj u v ↔ G.Adj u.1 v.1 := by exact Iff.rfl

/-- The number of cycle vertices $|V(C(G))|$ of a simple graph `G` (as `Set.ncard`, equal to `0` if
`cycleVerts G` is empty or infinite). -/
noncomputable def cycleOrder (G : SimpleGraph V) : ℕ :=
  (cycleVerts G).ncard

/-- Definitional expansion of `cycleOrder`. -/
theorem cycleOrder_def (G : SimpleGraph V) :
    cycleOrder G = (cycleVerts G).ncard := by rfl

/-- Graph isomorphisms preserve `cycleOrder`. -/
theorem cycleOrder_congr {G : SimpleGraph V} {H : SimpleGraph V'}
    (e : G ≃g H) : cycleOrder G = cycleOrder H := by
  rw [cycleOrder_def, cycleOrder_def, ← cycleVerts_image_iso e,
    Set.ncard_image_of_injective _ e.injective]

/-- The branch vertex set $V(x)$ attached to a vertex `x` in `G`, consisting of non-cycle vertices
strictly closer to `x` than to every other cycle vertex $y \neq x$. -/
def cycleBranchVerts (G : SimpleGraph V) (x : V) : Set V :=
  {v : V | v ∉ cycleVerts G ∧ ∀ y ∈ cycleVerts G, y ≠ x → G.dist v x < G.dist v y}

/-- Definitional expansion of `cycleBranchVerts`. -/
theorem cycleBranchVerts_def (G : SimpleGraph V) (x : V) :
    cycleBranchVerts G x =
      {v : V | v ∉ cycleVerts G ∧ ∀ y ∈ cycleVerts G, y ≠ x → G.dist v x < G.dist v y} := by rfl

@[simp, grind =]
theorem mem_cycleBranchVerts_iff {G : SimpleGraph V} {x v : V} :
    v ∈ cycleBranchVerts G x ↔
      v ∉ cycleVerts G ∧ ∀ y ∈ cycleVerts G, y ≠ x → G.dist v x < G.dist v y := by exact Iff.rfl

/-- Graph isomorphisms transport `cycleBranchVerts G x` onto `cycleBranchVerts H (e x)`. -/
theorem cycleBranchVerts_image_iso {G : SimpleGraph V} {H : SimpleGraph V'} (e : G ≃g H) (x : V) :
    e '' cycleBranchVerts G x = cycleBranchVerts H (e x) := by
  ext w
  refine ⟨?_, fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
  · rintro ⟨v, ⟨hv_not, hv_lt⟩, rfl⟩
    rw [mem_cycleBranchVerts_iff]
    refine ⟨fun hc ↦ hv_not ?_, fun y hy hyx ↦ ?_⟩
    · rw [← cycleVerts_image_iso e] at hc
      obtain ⟨z, hz, hzeq⟩ := hc
      exact e.injective hzeq ▸ hz
    · rw [← cycleVerts_image_iso e] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      simpa using hv_lt z hz (fun hzx ↦ hyx (congrArg e hzx))
  · rw [mem_cycleBranchVerts_iff] at hw ⊢
    refine ⟨fun hc ↦ hw.1 (cycleVerts_image_iso e ▸ ⟨e.symm w, hc, e.apply_symm_apply w⟩),
      fun y hy hyx ↦ ?_⟩
    have hy' : e y ∈ cycleVerts H := cycleVerts_image_iso e ▸ Set.mem_image_of_mem e hy
    have hlt := hw.2 (e y) hy' (e.injective.ne hyx)
    simpa [← e.dist_eq (e.symm w), e.apply_symm_apply] using hlt

/-- The rooted branch subgraph $T(x) = G[\{x\} \cup V(x)]$ induced on `{x} ∪ cycleBranchVerts G x`.
In a unicyclic graph `G`, `cycleBranchTree G x` is the hanging tree rooted at `x`. -/
def cycleBranchTree (G : SimpleGraph V) (x : V) :
    SimpleGraph (({x} ∪ cycleBranchVerts G x : Set V)) :=
  G.induce ({x} ∪ cycleBranchVerts G x)

/-- Definitional expansion of `cycleBranchTree`. -/
theorem cycleBranchTree_def (G : SimpleGraph V) (x : V) :
    cycleBranchTree G x = G.induce ({x} ∪ cycleBranchVerts G x) := by rfl

@[simp]
theorem cycleBranchTree_adj {G : SimpleGraph V} {x : V}
    {u v : ({x} ∪ cycleBranchVerts G x : Set V)} :
    (cycleBranchTree G x).Adj u v ↔ G.Adj u.1 v.1 := by exact Iff.rfl

end UnicyclicCarriers

end Papers.arxiv_2106_03080
