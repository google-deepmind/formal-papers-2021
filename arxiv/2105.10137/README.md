# Bijections for Ranked Tree-Child Networks (`arXiv:2105.10137v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alessandra Caraceni, Michael Fuchs, and Guan-Ru Yu, *Bijections for Ranked
Tree-Child Networks*, `arXiv:2105.10137v2` (*Discrete Mathematics* 345(9), 112944, 2022), exported
by `Papers.arxiv_2105_10137` (`Papers/arxiv_2105_10137.lean`).

## Source & Attribution

- **Title**: *Bijections for Ranked Tree-Child Networks*
- **Authors**: Alessandra Caraceni, Michael Fuchs, and Guan-Ru Yu
- **Copyright**: Copyright © 2021–2022 Alessandra Caraceni, Michael Fuchs, and Guan-Ru Yu (retained
  under CC BY 4.0)
- **Source**: `arXiv:2105.10137v2` (<https://arxiv.org/abs/2105.10137>); published in *Discrete
  Mathematics* 345(9), 112944 (2022), <https://doi.org/10.1016/j.disc.2022.112944>
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work is licensed "as is" without warranties or
  representations of any kind, as set forth in Section 5 of `CC BY 4.0`.
- **Modification / Adaptation Notice**: The Lean 4 source files (`Papers/arxiv_2105_10137.lean` and
  `Papers/arxiv_2105_10137/*.lean`) and companion documentation (`README.md`) are an AI-generated
  formalization adapted from `arXiv:2105.10137v2`, translating the informal combinatorial and
  probabilistic definitions, bijections, theorems, and figure examples into machine-checked Lean 4
  definitions and proofs.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies endorsement by the
  original authors or licensors.

## Section-to-Module Mapping

All declarations reside strictly inside `namespace Papers.arxiv_2105_10137`.

| Module | Source (`bijection-RTCN-rev.tex`, `arXiv:2105.10137v2`) | Main Formalized Constructions & Theorems |
| :--- | :--- | :--- |
| `Papers/arxiv_2105_10137/RankedNetwork.lean` | Section 1 (``, ``, lines 58–100); Section 2 (``, ``, ``, lines 120–158); Section 3 (lines 220–227) | Bottom-up planar lineage coordinates (`RtcnBottomEvent`, `RtcnCoords`, `RtcnBinaryTreeCoords`), `RtcnBinaryTreeCoords.card_eq` ($\mathrm{RT}_\ell = \ell!(\ell - 1)!/2^{\ell - 1}$), `RtcnCoords.profile`, `RtcnCoords.relabelLeaves`, Operations `(O-i)` and `(O-ii)` (`RtcnExtOp`, `RtcnExtOpIcc`), Proposition 1 (`RtcnCoords.extStepEquiv`, `RtcnCoords.extStepIccEquiv`), and Corollary 1 (`RtcnCoords.two_pow_mul_card`, `RtcnCoords.card_eq`). |
| `Papers/arxiv_2105_10137/CanonicalNetworkIso.lean` | Section 1 (lines 58–65); Section 3 (line 226) | Forward/inverse coordinate maps (`RtcnCoords.toForwardPair`, `RtcnCoords.toCanonicalRtcn`, `forwardPairToRtcnCoords`), round-trip identity (`forwardPairToRtcnCoords_toForwardPair`), and isomorphism/flip-action invariance (`forwardPairToRtcnCoords_eq_of_rankedNetworkIso`, `forwardPairToRtcnCoords_flipAction`) bridging `RtcnCoords ℓ` to `PhylogeneticTree.RankedTreeChildNetwork ℓ`. |
| `Papers/arxiv_2105_10137/CanonicalNetwork.lean` | Section 1 (lines 58–76); Section 2 (``, ``, lines 135–157) | Canonical equivalence `coordsEquivRtcn` / `rtcnEquivCoords` (`RtcnCoords ℓ ≃ PhylogeneticTree.RankedTreeChildNetwork ℓ`), DAG reticulation vertex count agreement (`card_isReticNode_eq_numReticulations`), `canonicalNumReticulations`, `canonicalNumBranchingEvents`, `canonicalProfile`, `CanonicalRankedBinaryTree`, `coordsBinaryTreeEquivCanonical`, Proposition 1 & Corollary 1 on canonical networks (`canonicalExtStepEquiv`, `canonicalExtStepIccEquiv`, `canonicalCard_eq`), and measure-preserving transport (`measurePreserving_coordsEquivRtcn`, `measurePreserving_rtcnEquivCoords`) with `PhylogeneticTree.rtcMeasure`. |
| `Papers/arxiv_2105_10137/BoatSequence.lean` | Section 1 (``, lines 77–93); Section 2 (``, ``, lines 167–191, 211) | `BoatSequence`, shore invariants (`leftShore`, `rightShore`, `leftShoreAfterSend`, `rightShoreAfterSend`), most-skilled return count $X_\ell$ (`BoatSequence.mostSkilledReturns`), 1-based relative rank (`relRankOrderIso`), `BoatRankArray` and bijection $r$ (`BoatSequence.rankArrayEquiv`), Proposition 2 (`BoatSequence.extStepEquiv`), OEIS A167484 count (`BoatSequence.card_eq`), and Figures 5–6 (`boat_decom.pdf`, `extend1.pdf`) benchmarks (`fig5BoatSequence_spec`, `fig6ExtendedBoatSequence_spec`). |
| `Papers/arxiv_2105_10137/BoatBijection.lean` | Section 1 (``, lines 77–86); Section 2 (``, lines 199–212) | Synchronized operation equivalence (`rtcnExtOpEquivBoatExtOp`, `rtcnExtOpIccEquivBoatExtOp`), recursive bijections (`RtcnCoords.boatSequenceEquiv`, `canonicalBoatSequenceEquiv`), exact statistic identity $B_\ell = X_\ell + 1$ (`canonicalNumBranchingEvents_eq_mostSkilledReturns_add_one`), fiber equivalences (`canonicalBranchingFiberEquivBoatFiber`, `canonicalBinaryTreeBoatSequenceAllMostSkilledEquiv`), Figure 2 (`bij.pdf`, all 6 $\ell = 3$ networks), and Figure 7 (`wholestep1.pdf`, `boatSequenceEquiv_fig7Network`, `canonicalBoatSequenceEquiv_fig7Network`) benchmarks. |
| `Papers/arxiv_2105_10137/CentralLimit.lean` | Section 1 (Theorem 1 ``, lines 85–93); Section 2 (lines 171–174, 211) | Discrete uniform probability measures (`BoatSequence.uniformMeasure`, `BoatRankArray.uniformMeasure`, `RtcnCoords.uniformMeasure`, `PhylogeneticTree.rtcMeasure`), measure-preserving bijections (`measurePreserving_canonicalBoatSequenceEquiv`), mutually independent Bernoulli decomposition of $X_\ell$ (`BoatSequence.iIndepFun_returnMaxInd`, `BoatSequence.cast_mostSkilledReturns_eq_sum_returnMaxInd`), harmonic mean/variance asymptotics (`integral_canonicalNumBranchingEvents`), Theorem 1 (`BoatSequence.tendstoInDistribution_mostSkilledReturns`), and Bienvenu–Lambert–Steel Corollary 2.7 (`tendstoInDistribution_canonicalNumBranchingEvents`, `RtcnCoords.tendstoInDistribution_numBranchingEvents`). |
| `Papers/arxiv_2105_10137/RisingTransposition.lean` | Section 3 (Lemma 1 ``, ``, lines 252–286) | Right-action transposition product (`rightSwapProd`), cycle-maximum invariants, `RisingTranspositionSeq`, Lemma 1 (`orbitCount_eq_sub_iff_existsUnique_risingTranspositionSeq`, `RisingTranspositionSeq.equivPermOrbitCount`), `ReticOffsetSeq` (`ReticOffsetSeq.equivPermOrbitCount`), unsigned Stirling first-kind count (`RisingTranspositionSeq.card_eq_stirlingFirst`), and Figure 9 permutation benchmark (`RisingTranspositionSeq.fig9RisingSeq_toPerm_spec`). |
| `Papers/arxiv_2105_10137/CycleBijection.lean` | Section 1 (lines 95–100); Section 3 (``, ``, ``, ``, lines 213–262, 280–292) | Local reticulation-to-branching equivalence (`RtcnCoords.localReticToBranchEquiv`), bottom-to-top tree-and-offset bijection (`RtcnCoords.reticCountEquivTreeOffset`), canonical cycle-stratified and unstratified bijections (`canonicalReticCountEquivTreePerm`, `canonicalBranchCountEquivTreePerm`, `canonicalEquivTreeProdPerm`), Stirling enumeration $\mathrm{RTC}_{\ell, b} = \genfrac{[}{]}{0pt}{}{\ell - 1}{b} \cdot \mathrm{RT}_\ell$ (`canonicalCard_filter_numBranchingEvents_eq`, `canonicalCard_filter_numBranchingEvents_eq_explicit`), and Figures 8–9 (`redraw8.pdf`, `redraw10.pdf`) benchmarks (`RtcnCoords.fig9Network_spec`, `canonicalReticCountEquivTreePerm_fig9Network`). |
| `Papers/arxiv_2105_10137/GrowthTree.lean` | Section 4 (``, ``, lines 307–331) | Per-rank containment choices (`RankContainmentChoice`, `card_pi_rankContainmentChoice`), labeled growth trees under Rules `(a)` and `(b)` (`LabeledGrowthTree`, `CanonicalGrowthTree`, `CanonicalGrowthTree.growthStepEquiv`, `CanonicalGrowthTree.choicesEquiv`), largest-leaf contraction (`contractMaxLeaf`, `CanonicalGrowthTree.equivPhylogeneticTree`), Semple–Steel count (`card_phylogeneticTree_eq_doubleFactorial`), and Figures 11–12 (`grow.pdf`, `bijj.pdf`) tree benchmarks. |
| `Papers/arxiv_2105_10137/TreeContainment.lean` | Section 1 (``, ``, lines 101–115); Section 4 (``, ``, ``, ``, lines 293–331) | Ranked tree containment $T \sqsubset N$ (`RtcnCoords.DisplaysTree`, `RtcnBinaryTreeCoords.ContainedIn`, `CanonicalContainedIn`), odd double-factorial enumeration $\#\{N : T \sqsubset N\} = (2\ell - 3)!!$ (`canonicalCard_containedIn`, `RtcnBinaryTreeCoords.card_containedIn`), Section 4 bijection onto phylogenetic trees (`canonicalContainedInEquivPhylogeneticTree`, `RtcnBinaryTreeCoords.containedInEquivPhylogeneticTree`), and Figures 3 & 10–12 (`allcase.pdf`, `reverse.pdf`, `grow.pdf`, `bijj.pdf`) benchmarks (`card_containedIn_fig3Tree`, `fig10_containedInEquivPhylogeneticTree`, `fig10_canonicalContainedIn`). |

## Foundational Library Reuse

- **Canonical ranked tree-child networks and uniform measure**: `PhylogeneticTree.PhylogeneticNetwork`,
  `PhylogeneticTree.ForwardHistory`, `PhylogeneticTree.RankedTreeChildNetwork`, and
  `PhylogeneticTree.rtcMeasure` (`PaperLib.Combinatorics.PhylogeneticTree.FringePattern`,
  `PaperLib.Combinatorics.PhylogeneticTree.RankedTreeChild`).
- **Permutations, disjoint cycle counts, and Stirling numbers**: `Equiv.Perm`, `Nat.stirlingFirst`
  (`Mathlib.Combinatorics.Enumerative.Stirling`), `TauCeti.orbitCount`
  (`TauCeti.GroupTheory.Perm.OrbitCount.Basic`), `TauCeti.GroupTheory.Perm.SwapFactors`, and
  `Equiv.Perm.card_filter_orbitCount_eq` (`PaperLib.Combinatorics.Enumerative.Twelvefold`).
- **Phylogenetic trees and odd double factorials**: `BinaryTreeShape`, `IsPhylogeneticTree`, and
  `PhylogeneticTree` (`PaperLib.Combinatorics.PhylogeneticTree.Shape`), together with
  `Nat.doubleFactorial_two_mul_sub_one_eq_prod_fin` (`PaperLib.Order.Partition.PairingRotation`).
- **Probability, convergence in distribution, and central limit theorems**:
  `MeasureTheory.TendstoInDistribution`, `ProbabilityTheory.gaussianReal`, `PMF.ofFintype`,
  `uniformOn` (`Mathlib`, `TauCeti.Probability.Distributions.Uniform.Finite`), Lyapunov's central
  limit theorem `ProbabilityTheory.tendstoInDistribution_sum_of_lyapunov`
  (`PaperLib.Probability.CentralLimitTheorem.LindebergFeller`), and metric Slutsky perturbation
  `ProbabilityTheory.tendstoInDistribution_of_tendsto_measure_dist_ge`
  (`PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky`).

## Formalization Notes

None.
