/-
Copyright (c) 2026 Jeffrey Arnold. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Arnold
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Harshaw, Fredrik Sävje, David
   Eisenstat, Vahab Mirrokni, Jean Pouget-Abadie, "Design and Analysis of Bipartite Experiments
   under a Linear Exposure-Response Model", arXiv:2103.06392 (v3),
   https://arxiv.org/abs/2103.06392. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06392.Causalean.Stat.FiniteDesign.ProductMeasure
public import PaperLib.Probability.Independence.DependencyGraph

/-
Dependency graphs for product designs over blocks.

Under a product design `prodDesign D` over blocks `k : K`, a statistic that reads only a set
of blocks (`ReadsOnly R F`) is independent of any statistic reading a disjoint set of blocks.
So for a family `X i` that reads the blocks `R i`, the graph joining distinct `i` and `j` whose
block sets meet (`blockGraph`) is a strong dependency graph in PaperLib's sense
(`isStrongDependencyGraph_blockGraph`). `Bipartite/CLT.lean` applies it with clusters as
blocks, and PaperLib's bridge `IsStrongDependencyGraph.isPairDependencyNeighborhood_of_adj`
turns it into the dependency neighbourhoods of Lemma A.4 for Thm 4.3.
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace NetworkInterference
namespace Saturation

/-! ### The block-overlap graph -/

/-- The [block-overlap graph](goal) of [a family of block sets](hyp:R): distinct `i` and `j` are
adjacent iff their block sets meet. -/
def blockGraph {K ι : Type*} (R : ι → Finset K) : SimpleGraph ι :=
  SimpleGraph.fromRel fun i j => ¬ Disjoint (R i) (R j)

/-- [Adjacency in `blockGraph`](goal): `i ≠ j` and the block sets of `i` and `j` meet. -/
theorem blockGraph_adj {K ι : Type*} (R : ι → Finset K) {i j : ι} :
    (blockGraph R).Adj i j ↔ i ≠ j ∧ ¬ Disjoint (R i) (R j) := by
  simp only [blockGraph, SimpleGraph.fromRel_adj]
  exact and_congr_right fun _ => or_iff_left_of_imp fun h hd => h hd.symm

/-! ### Statistics that read a set of blocks -/

section Blocks

variable {K : Type*} [Fintype K] [DecidableEq K] {α : K → Type*} [∀ k, Fintype (α k)]

/-- A function of a block assignment [reads only the blocks in `R`](goal): it agrees on any two
assignments that agree on [those blocks](hyp:R). -/
@[expose] def ReadsOnly {β : Type*} (R : Finset K) (F : (∀ k, α k) → β) : Prop :=
  ∀ ω ω' : ∀ k, α k, (∀ k ∈ R, ω k = ω' k) → F ω = F ω'

open MeasureTheory ProbabilityTheory in
/-- **Block dependency graph.** Under [a product design](hyp:D), if [each member of a
family reads only the blocks `R i`](hyp:hX), then [`blockGraph R` is a strong dependency graph
for the family](goal): disjoint index sets with no edge between them read disjoint sets of
blocks, so their tuples are independent. -/
theorem isStrongDependencyGraph_blockGraph [∀ k, MeasurableSpace (α k)]
    [∀ k, MeasurableSingletonClass (α k)] {ι : Type*}
    (D : ∀ k, FiniteDesign (α k)) (R : ι → Finset K) (X : ι → (∀ k, α k) → ℝ)
    (hX : ∀ i, ReadsOnly (R i) (X i)) :
    IsStrongDependencyGraph (blockGraph R) X (prodDesign D).toMeasure := by
  classical
  refine isStrongDependencyGraph_iff.mpr ⟨fun _ => measurable_of_countable _,
    fun A B hAB hsep => ?_⟩
  have hdisj : Disjoint (A.biUnion R) (B.biUnion R) := by
    rw [Finset.disjoint_biUnion_left]
    intro a ha
    rw [Finset.disjoint_biUnion_right]
    intro b hb
    by_contra hd
    exact hsep a ha b hb ((blockGraph_adj R).2
      ⟨fun hab => Finset.disjoint_left.mp hAB ha (hab ▸ hb), hd⟩)
  exact indepFun_prodDesign_of_depends_on_disjoint_blocks _ hdisj _ _
    (fun w w' h => funext fun k => hX k w w' fun c hc =>
      h c (Finset.mem_biUnion.mpr ⟨k, k.2, hc⟩))
    (fun w w' h => funext fun k => hX k w w' fun c hc =>
      h c (Finset.mem_biUnion.mpr ⟨k, k.2, hc⟩))

end Blocks

end Saturation
end NetworkInterference

end Papers.arxiv_2103_06392
