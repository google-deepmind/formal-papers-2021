module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Bousquet, Quentin Deschamps, Aline
   Parreau, Ignacio M. Pelayo, "Metric dimension on sparse graphs and its applications to zero
   forcing sets", arXiv:2111.07845, https://arxiv.org/abs/2111.07845. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing
public import Papers.arxiv_2111_07845.CactusZeroForcing
public import Papers.arxiv_2111_07845.LowerBoundDefs
public import Papers.arxiv_2111_07845.SpanningTreeQuestions

import PaperLib.Combinatorics.SimpleGraph.PendantPruning
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Papers.arxiv_2111_07845.ComponentSizeBound
import Papers.arxiv_2111_07845.FeedbackDecomposition
import Papers.arxiv_2111_07845.LowerBoundEdge
import Papers.arxiv_2111_07845.ResolvingTypeBC
import Papers.arxiv_2111_07845.TreeBasis
import Papers.arxiv_2111_07845.TreeZeroForcing
import Papers.arxiv_2111_07845.ZeroForcingCycles

/-!
# Main Cycle-Rank Amortization Bounds for Metric Dimension and Zero Forcing
(`thm:mainbis`, `cor:ST`, `thm:main`)

Proves the paper's main theorems for finite connected simple graphs `G` from
`arXiv:2111.07845v2` (`main.tex`) under standard Lean axioms:

* `metricDim_le_lowerBoundL_add_six_mul_cyclomaticNumber`:
  `G.metricDim ≤ lowerBoundL G + 6 * G.cyclomaticNumber`.
* `lowerBoundL_le_metricDim_and_le_add_six_mul_cyclomaticNumber` (``):
  `lowerBoundL G ≤ G.metricDim ∧ G.metricDim ≤ lowerBoundL G + 6 * G.cyclomaticNumber`
  under `[Nontrivial V]` (as `pathGraph 1` has `dim(P_1) = 0 < 1 = L(P_1)`).
* `metricDim_le_of_isTree_le_add_six_mul_cyclomaticNumber` and
  `metricDim_le_spanningTree_add_six_mul_cyclomaticNumber` (``):
  `G.metricDim ≤ T.metricDim + 6 * G.cyclomaticNumber` for every spanning tree `T`.
* `metricDim_le_zeroForcingNumber_add_six_mul_cyclomaticNumber` (``):
  `G.metricDim ≤ G.zeroForcingNumber + 6 * G.cyclomaticNumber`.
* Intended-domain instantiations on the `c = 2` witnesses `bowtieGraph` and
  `c4BouquetTwoGraph` (`G_2`).

## Source correspondence

* `` (`main.tex` lines 138–140, 373, 709–713 of `arXiv:2111.07845v2`):
  `metricDim_le_lowerBoundL_add_six_mul_cyclomaticNumber`,
  `lowerBoundL_le_metricDim_and_le_add_six_mul_cyclomaticNumber`.
* `` (`main.tex` lines 146–149, 377–381 of `arXiv:2111.07845v2`):
  `metricDim_le_of_isTree_le_add_six_mul_cyclomaticNumber`,
  `metricDim_le_spanningTree_add_six_mul_cyclomaticNumber`.
* `` (`main.tex` lines 214–217, 789–794 of `arXiv:2111.07845v2`):
  `metricDim_le_zeroForcingNumber_add_six_mul_cyclomaticNumber`.

## Formalization Notes

As documented in `LowerBoundEdge.lean` (`pathGraph_one_counterexample_lowerbound`), the lower
bound `lowerBoundL G ≤ G.metricDim` in `` fails on `pathGraph 1`
(`dim(P_1) = 0 < 1 = L(P_1)`), so `lowerBoundL_le_metricDim_and_le_add_six_mul_cyclomaticNumber`
requires `[Nontrivial V]`. The upper bound `G.metricDim ≤ lowerBoundL G + 6 * G.cyclomaticNumber`,
Corollary ``, and Theorem `` hold for all finite connected simple
graphs with no `[Nontrivial V]` restriction.
-/

public section

namespace Papers.arxiv_2111_07845

open SimpleGraph

/-! ### 1. Main Cycle-Rank Upper and Two-Sided Bounds (`thm:mainbis`, `cor:ST`, `thm:main`) -/

section MainTheorems

variable {V : Type*} [Fintype V]

private lemma isUnicyclic_of_cyclomaticNumber_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc1 : G.cyclomaticNumber = 1) : G.IsUnicyclic := by
  have he : G.cyclomaticNumber + Fintype.card V = G.edgeFinset.card + 1 :=
    hG.cyclomaticNumber_add_card_verts
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
  exact isUnicyclic_iff.mpr ⟨hG, by omega⟩

/-- Upper bound `G.metricDim ≤ lowerBoundL G + 6 * G.cyclomaticNumber` for every finite
connected simple graph `G` (splitting on `c(G) = 0`, `c(G) = 1`, and `c(G) ≥ 2`). -/
theorem metricDim_le_lowerBoundL_add_six_mul_cyclomaticNumber {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.metricDim ≤ lowerBoundL G + 6 * G.cyclomaticNumber := by
  by_cases hc0 : G.cyclomaticNumber = 0
  · rw [hc0, mul_zero, add_zero]
    have hT : G.IsTree := ⟨hG, cyclomaticNumber_eq_zero_iff_isAcyclic.mp hc0⟩
    by_cases hnt : Nontrivial V
    · exact (isTree_metricDim_eq_lowerBoundL hT).le
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have hgen : G.IsMetricGenerator ((∅ : Finset V) : Set V) := fun x y hxy ↦
        (hxy (Subsingleton.elim x y)).elim
      exact ((metricDim_le_of_isMetricGenerator hgen).trans_eq Finset.card_empty).trans
        (Nat.zero_le _)
  · by_cases hc1 : G.cyclomaticNumber = 1
    · rw [hc1, mul_one]
      have huni := isUnicyclic_of_cyclomaticNumber_eq_one hG hc1
      exact (isUnicyclic_metricDim_le_lowerBoundL_add_three huni).trans (by omega)
    · have hc2 : 2 ≤ G.cyclomaticNumber := by omega
      exact (metricDim_le_of_isMetricGenerator (isMetricGenerator_resolvingSetS hG hc2)).trans
        (card_resolvingSetS_le hG hc2)

/-- **Main metric-dimension bound** (``): for every nontrivial finite
connected simple graph `G`,
`lowerBoundL G ≤ G.metricDim ≤ lowerBoundL G + 6 * G.cyclomaticNumber`. -/
theorem lowerBoundL_le_metricDim_and_le_add_six_mul_cyclomaticNumber [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    lowerBoundL G ≤ G.metricDim ∧
      G.metricDim ≤ lowerBoundL G + 6 * G.cyclomaticNumber :=
  ⟨lowerBoundL_le_metricDim hG, metricDim_le_lowerBoundL_add_six_mul_cyclomaticNumber hG⟩

/-- **Spanning-tree metric-dimension bound** (``, unbundled tree form): for every
finite simple graph `G` and every spanning tree `T ≤ G`,
`G.metricDim ≤ T.metricDim + 6 * G.cyclomaticNumber`. -/
theorem metricDim_le_of_isTree_le_add_six_mul_cyclomaticNumber {G T : SimpleGraph V}
    [DecidableRel G.Adj] (hTG : T ≤ G) (hT : T.IsTree) :
    G.metricDim ≤ T.metricDim + 6 * G.cyclomaticNumber := by
  have hG : G.Connected :=
    let _ : Nonempty V := hT.connected.nonempty
    ⟨fun u v ↦ (hT.connected.preconnected u v).mono hTG⟩
  exact metricDim_le_of_isTree_le_of_le_lowerBoundL_add
    (metricDim_le_lowerBoundL_add_six_mul_cyclomaticNumber hG) hTG hT

/-- **Spanning-tree metric-dimension bound** (``, bundled `SimpleGraph.SpanningTree`
form): for every finite simple graph `G` and every `T : G.SpanningTree`,
`G.metricDim ≤ T.toSimpleGraph.metricDim + 6 * G.cyclomaticNumber`. -/
theorem metricDim_le_spanningTree_add_six_mul_cyclomaticNumber {G : SimpleGraph V}
    [DecidableRel G.Adj] (T : G.SpanningTree) :
    G.metricDim ≤ T.toSimpleGraph.metricDim + 6 * G.cyclomaticNumber :=
  metricDim_le_of_isTree_le_add_six_mul_cyclomaticNumber T.le T.isTree

/-- **Weak cycle-rank theorem for zero forcing** (``): for every finite connected
simple graph `G`, `G.metricDim ≤ G.zeroForcingNumber + 6 * G.cyclomaticNumber`. -/
theorem metricDim_le_zeroForcingNumber_add_six_mul_cyclomaticNumber {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.metricDim ≤ G.zeroForcingNumber + 6 * G.cyclomaticNumber := by
  obtain ⟨T, hTG, hTtree, hTZ⟩ := exists_spanningTree_zeroForcingNumber_le hG
  have hst := metricDim_le_of_isTree_le_add_six_mul_cyclomaticNumber hTG hTtree
  have htree := isTree_metricDim_le_zeroForcingNumber hTtree
  omega

end MainTheorems

/-! ### 2. Concrete Intended-Domain Witnesses (`c ≥ 2`) -/

section NonVacuityWitnesses

/-- Joint intended-domain instantiation of all main cycle-rank theorems on the `c = 2` bouquet
cactus `c4BouquetTwoGraph` (`G_2`) and its spanning tree `c4BouquetTwoSpanningTree`. -/
theorem mainTheorems_witness_c4BouquetTwoGraph :
    c4BouquetTwoGraph.Connected ∧
      c4BouquetTwoGraph.cyclomaticNumber = 2 ∧
      lowerBoundL c4BouquetTwoGraph ≤ c4BouquetTwoGraph.metricDim ∧
      c4BouquetTwoGraph.metricDim ≤
        lowerBoundL c4BouquetTwoGraph + 6 * c4BouquetTwoGraph.cyclomaticNumber ∧
      c4BouquetTwoGraph.metricDim ≤
        c4BouquetTwoSpanningTree.toSimpleGraph.metricDim +
          6 * c4BouquetTwoGraph.cyclomaticNumber ∧
      c4BouquetTwoGraph.metricDim ≤
        c4BouquetTwoGraph.zeroForcingNumber + 6 * c4BouquetTwoGraph.cyclomaticNumber := by
  have hmain := lowerBoundL_le_metricDim_and_le_add_six_mul_cyclomaticNumber
    c4BouquetTwoGraph_connected
  exact ⟨c4BouquetTwoGraph_connected, c4BouquetTwoGraph_cyclomaticNumber, hmain.1, hmain.2,
    metricDim_le_spanningTree_add_six_mul_cyclomaticNumber c4BouquetTwoSpanningTree,
    metricDim_le_zeroForcingNumber_add_six_mul_cyclomaticNumber c4BouquetTwoGraph_connected⟩

/-- Joint intended-domain instantiation of the main metric-dimension and zero-forcing bounds on
the 5-vertex bowtie cactus `bowtieGraph` (`c = 2`). -/
theorem mainTheorems_witness_bowtieGraph :
    bowtieGraph.Connected ∧
      bowtieGraph.cyclomaticNumber = 2 ∧
      lowerBoundL bowtieGraph ≤ bowtieGraph.metricDim ∧
      bowtieGraph.metricDim ≤ lowerBoundL bowtieGraph + 6 * bowtieGraph.cyclomaticNumber ∧
      bowtieGraph.metricDim ≤
        bowtieGraph.zeroForcingNumber + 6 * bowtieGraph.cyclomaticNumber := by
  have hmain := lowerBoundL_le_metricDim_and_le_add_six_mul_cyclomaticNumber bowtieGraph_connected
  exact ⟨bowtieGraph_connected, bowtieGraph_cyclomaticNumber, hmain.1, hmain.2,
    metricDim_le_zeroForcingNumber_add_six_mul_cyclomaticNumber bowtieGraph_connected⟩

end NonVacuityWitnesses

end Papers.arxiv_2111_07845
