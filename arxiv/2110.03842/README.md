# Formalization of *A Short Note on the Exact Counting of Tree-Child Networks* (`arXiv:2110.03842v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Michael Fuchs, Hexuan Liu, Guan-Ru Yu
- **Paper**: *A Short Note on the Exact Counting of Tree-Child Networks*, `arXiv:2110.03842v1` (2021), https://arxiv.org/abs/2110.03842
- **Namespace**: `Papers.arxiv_2110_03842`
- **Axioms**: Proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Overview & Module Map

Every definition, construction, lemma, proposition, theorem, and corollary from the compiled TeX source (`bij-OTCs.tex`) is formalized faithfully:

- [`Papers/arxiv_2110_03842.lean`](Papers/arxiv_2110_03842/): Root umbrella importing and exporting all modules below.
- [`Papers/arxiv_2110_03842/Network.lean`](Papers/arxiv_2110_03842/Network.lean): Definitions 1 and 3 and Remark 1 — finite digraph node categories (`IsRootNode`, `IsLeafNode`, `IsTreeNode`, `IsReticulationNode`), tree-child networks (`IsTreeChildDAG`, $\mathcal{TC}_{n, k}$), one-component tree-child networks (`IsOneComponentTreeChildDAG`, `OneComponentTreeChildNetwork`, $\mathcal{OTC}_{n, k}$), and the disjoint union `OneComponentTreeChildNetworkWithLeaves` ($\mathcal{OTC}_n$).
- [`Papers/arxiv_2110_03842/Words.lean`](Papers/arxiv_2110_03842/Words.lean): Definitions 2 and 4 and Lemma 1 — prefix-occurrence-ordered words (`IsCWord`, `CWord`, $\mathcal{C}_{n, k}$), third-occurrence-constrained words (`IsHWord`, `HWord`, $\mathcal{H}_{n, k}$), injective $k$-tuples (`KTuple`, $\{1, \dots, n\}^{\underline{k}}$), and the bijection `hWordEquivCWordZeroProdPowersetCard` ($\mathcal{H}_{n, k} \simeq \mathcal{C}_{n, 0} \times \binom{\{1, \dots, n\}}{k}$).
- [`Papers/arxiv_2110_03842/TreeDecomposition.lean`](Papers/arxiv_2110_03842/TreeDecomposition.lean): Section 2 first step — deletion of reticulation nodes and their incident edges/leaves from an OTC $N$ to obtain the underlying rooted tree `removedReticulationTree`, unary reticulation parents, and induced leaf-label assignments.
- [`Papers/arxiv_2110_03842/PathDecomposition.lean`](Papers/arxiv_2110_03842/PathDecomposition.lean): Section 2 second step — greedy leaf-sorted path decomposition (`indexedPath`, `newInternalPath`, `junction`) of the reduced tree.
- [`Papers/arxiv_2110_03842/ForwardBijection.lean`](Papers/arxiv_2110_03842/ForwardBijection.lean): Section 2 forward construction (`forwardMap : OneComponentTreeChildNetwork n k → HWord (n - 1) k × KTuple n k`), canonical second-occurrence renaming, and invariance under labeled DAG isomorphism.
- [`Papers/arxiv_2110_03842/WordSplitting.lean`](Papers/arxiv_2110_03842/WordSplitting.lean): Section 2 inverse word-splitting decomposition (`splitCutPos`, `splitSubword`) of $\omega \in \mathcal{C}_{n - 1, 0}$ at the second occurrences of letters outside $A$, plus canonical second-occurrence renaming properties.
- [`Papers/arxiv_2110_03842/InverseConstruction.lean`](Papers/arxiv_2110_03842/InverseConstruction.lean): Section 2 inverse construction (`reconstructedDAG`, `inverseMap : HWord (n - 1) k × KTuple n k → OneComponentTreeChildNetwork n k`) reconstructing the tree from subwords, reattaching reticulation nodes and tuple-labeled leaves, and verifying the OTC axioms.
- [`Papers/arxiv_2110_03842/RightInverse.lean`](Papers/arxiv_2110_03842/RightInverse.lean): Proof of the right-inverse identity `forwardMap_inverseMap` (`forwardMap (inverseMap hk p) = p`).
- [`Papers/arxiv_2110_03842/LeftInverse.lean`](Papers/arxiv_2110_03842/LeftInverse.lean): Proof of the left-inverse identity `inverseMap_forwardMap` (`inverseMap hk (forwardMap N) = N`) via an explicit labeled DAG isomorphism.
- [`Papers/arxiv_2110_03842/WordEnumeration.lean`](Papers/arxiv_2110_03842/WordEnumeration.lean): Section 3 Lemma 2 — exact enumeration `card_cWord_zero` ($|\mathcal{C}_{n, 0}| = (2n - 1)!!$) and `card_hWord` ($|\mathcal{H}_{n, k}| = \binom{n}{k} (2n - 1)!!$), plus the third-occurrence adjacency property in $\mathcal{H}_{n, n}$.
- [`Papers/arxiv_2110_03842/GeneratingPoly.lean`](Papers/arxiv_2110_03842/GeneratingPoly.lean): Section 3 generating polynomial $P_n(X) = \sum_{k = 0}^{n - 1} \frac{n!}{(n - k)!} \binom{n - 1}{k} X^k$, real-rootedness via generalized Laguerre polynomials $L_{n - 1}^{(1)}$, exact polynomial mean and variance identities via the Laguerre ODE and recurrence, quantitative lower bound $\sigma^2(P_n) \ge \sqrt{n} / 27$ for $n \ge 2$, and variance divergence $\sigma^2(P_n) \to \infty$.
- [`Papers/arxiv_2110_03842/CentralLimit.lean`](Papers/arxiv_2110_03842/CentralLimit.lean): Section 3 Harper--Darroch CLT for `otcGenPoly`, uniform probability measure `uniformOTCMeasure n` on $\mathcal{OTC}_n$, and boundary specializations at $k = 0$ and $k = n - 1$.
- [`Papers/arxiv_2110_03842/ReconstructedDAG.lean`](Papers/arxiv_2110_03842/ReconstructedDAG.lean): Section 2 inverse vertex type `ReconstructedVert n k` ($2n + 2k$ vertices), position-to-vertex assignment `posVert`, reconstructed digraph `reconstructedDAG`, and proof of acyclicity (`isAcyclic_reconstructedDAG`).
- [`Papers/arxiv_2110_03842/MainTheorem.lean`](Papers/arxiv_2110_03842/MainTheorem.lean): Headline results — Theorem 1 (`oneComponentTreeChildNetworkEquiv`, `card_oneComponentTreeChildNetwork`), Corollary 1 (`card_oneComponentTreeChildNetwork_eq`), and Theorem 2 (`tendstoInDistribution_standardized_randomReticulationCount`).
- [`Papers/arxiv_2110_03842/PhylogeneticTreeDAG.lean`](Papers/arxiv_2110_03842/PhylogeneticTreeDAG.lean): Canonical path-based embedding (`treeDAG`, `treeDAGLeaf`) of `PhylogeneticTree m` into $k = 0$ tree-child DAGs (`IsTreeChildDAG`).
- [`Papers/arxiv_2110_03842/PhylogeneticTreeZero.lean`](Papers/arxiv_2110_03842/PhylogeneticTreeZero.lean): Extraction of canonical `PhylogeneticTree m` from any $k = 0$ tree-child DAG (`dagToPhylogeneticTree`) and leaf-preserving digraph isomorphism back from `treeDAG` (`treeDAG_dagToPhylogeneticTree_iso`).
- [`Papers/arxiv_2110_03842/PhylogeneticTreeBridge.lean`](Papers/arxiv_2110_03842/PhylogeneticTreeBridge.lean): Remark 1 (`treeChildNetworkZeroEquivPhylogeneticTree`, `oneComponentTreeChildNetworkZeroEquivPhylogeneticTree`), Equation (1) (`treeChildNetworkZeroEquivCWordZero`, `card_treeChildNetwork_zero_eq_card_cWord_zero`), Semple--Steel counting (`card_phylogeneticTree`), strict inclusion $\mathcal{OTC}_{3, 1} \subsetneq \mathcal{TC}_{3, 1}$ (`exists_treeChildNetwork_not_oneComponent`), and the open Pons--Batle conjecture (`PonsBatleConjecture` as a `Prop` definition, plus unconditional $k = 0$ verification `ponsBatleConjecture_at_zero`).
- [`Papers/arxiv_2110_03842/RunningExample.lean`](Papers/arxiv_2110_03842/RunningExample.lean): End-to-end verification of the Section 2 running example ($n = 7, k = 2$, Figures 1--3: `forwardMap_exampleOTCNetwork72`, `inverseMap_example72`, `splitSubword_exampleWord60`) and Section 3 map comparisons (`forwardMap_zero_fst_eq_treeChildNetworkZeroEquivCWordZero` at $k = 0$ and `forwardMap_max_reticulations_adjacent`, `not_isHWord_append_finRange`, `exists_cWord_self_not_isHWord` at $k = n - 1$).
- `## Formalization Notes`: Formalization notes (`None.`).

## Scope & Verification

All formal statements and proofs in `Papers.arxiv_2110_03842` are proved unconditionally from the definitions under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or conjecture axioms. The open Pons--Batle conjecture (`PonsBatleConjecture`) is formalized strictly as a named `Prop` definition in [`PhylogeneticTreeBridge.lean`](Papers/arxiv_2110_03842/PhylogeneticTreeBridge.lean), with its $k = 0$ base case proved unconditionally in `ponsBatleConjecture_at_zero`.

## Source & Attribution

- **Title**: *A Short Note on the Exact Counting of Tree-Child Networks*
- **Author(s)**: Michael Fuchs, Hexuan Liu, Guan-Ru Yu
- **Copyright**: Copyright © 2021 Michael Fuchs, Hexuan Liu, Guan-Ru Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.03842 (`arXiv:2110.03842v1`); arXiv q-bio.PE (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
