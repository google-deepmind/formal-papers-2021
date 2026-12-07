# Formalization of arXiv:2102.10704 — *On Well-Connected Sets of Strings*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Peter Frankl and János Pach
- **Source**: `main.tex` (*The Electronic Journal of Combinatorics* 29(1), P1.17, 2022; arXiv:2102.10704)
- **Umbrella target**: `Papers.arxiv_2102_10704` (`Papers/arxiv_2102_10704.lean`)

## Source & Attribution

- **Title**: *On well-connected sets of strings*
- **Author(s)**: Peter Frankl and Janos Pach
- **Source**: [https://arxiv.org/abs/2102.10704](https://arxiv.org/abs/2102.10704) (latest arXiv record: [`arXiv:2102.10704v2`](https://arxiv.org/abs/2102.10704v2), 2021-12-21; DOI: [`10.37236/10291`](https://doi.org/10.37236/10291))
- **Copyright**: Copyright © 2021 Peter Frankl and Janos Pach (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2102_10704.lean` and `Papers/arxiv_2102_10704/**/*.lean`) and accompanying `README.md` file are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (with any formalization notes recorded under `## Formalization Notes` below). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Overview

Given finite coordinate alphabets $X_1, \dots, X_n$ with $|X_i| = d_i > 1$, a subset
$W \subseteq X_1 \times \dots \times X_n$ of strings is *well-connected* (respectively
*odd-well-connected*) if for every $x \in W$ and every coordinate $i$, there exists at least one
(respectively an odd number of) $x' \in W$ differing from $x$ exclusively in coordinate $i$.
Frankl and Pach resolve a conjecture of Wu and Xiong by proving that every subset $T$ of cardinality
strictly exceeding $\prod_{i=1}^n d_i - \prod_{i=1}^n (d_i - 1)$ contains a nonempty
odd-well-connected (hence well-connected) subset, and that this bound is tight.

Both proofs from the paper are formalized in full:
1. **Simplicial join exact sequence (Section 2)**: identifying the augmented set system
   $\bigcup_{k=0}^n S_k$ with the faces of the canonical indexed simplicial join
   `TauCeti.indexedJoin X : AbstractSimplicialComplex (Σ i : Fin n, X i)`, establishing exactness of
   the $\mathrm{GF}(2)$ boundary sequence
   $V_n \xrightarrow{\partial_n} V_{n-1} \xrightarrow{\partial_{n-1}} \dots \xrightarrow{\partial_1}
   V_0 \xrightarrow{\partial_0} 0$ for arbitrary nonempty factor types in `PaperLib`, and deducing
   the alternating kernel-dimension formula and top codimension
   $\prod_i d_i - \prod_i (d_i - 1)$.
2. **Direct $\mathrm{GF}(2)$ basis argument (Section 3)**: proving directly via binary subcubes
   $T(z)$ that $\{\partial_n v_x : x \in T_0(y)\}$ is a $\mathrm{GF}(2)$-basis of
   $\mathrm{im}(\partial_n)$, yielding $\mathrm{GF}(2)$-linear dependence of the $T$-indexed family
   $(\partial_n v_x)_{x \in T}$ whenever $|T| > |T_0(y)|$ and hence a nonempty odd-well-connected
   subset without appealing to exactness in lower degrees.

## Module Layout

- `PaperLib/AlgebraicTopology/SimplicialComplex/IndexedJoinChain.lean`: paper-independent
  augmented simplices `AlgebraicTopology.IndexedJoinSimplex` over `TauCeti.indexedJoin X`,
  top-simplex tuple equivalence `AlgebraicTopology.piEquivIndexedJoinSimplex`, coordinate deletion
  `AlgebraicTopology.eraseCoordIndexedJoinSimplex`, $\mathrm{GF}(2)$ chain spaces
  `AlgebraicTopology.IndexedJoinChain` and `AlgebraicTopology.IndexedJoinPrevChain`, dimension
  formulas, and boundary maps `AlgebraicTopology.indexedJoinBoundary` with
  $\partial_m \circ \partial_{m+1} = 0$.
- `PaperLib/AlgebraicTopology/SimplicialComplex/IndexedJoinExactness.lean`: exactness
  `AlgebraicTopology.range_indexedJoinBoundary_eq_ker` and
  `AlgebraicTopology.exact_indexedJoinBoundary` for nonempty factor types, rank-nullity and
  alternating-sum kernel dimensions (`AlgebraicTopology.finrank_ker_indexedJoinBoundary`,
  `AlgebraicTopology.finrank_ker_indexedJoinBoundary_top`,
  `AlgebraicTopology.finrank_indexedJoinChain_sub_finrank_ker`), and degree-bound sharpness.
- `Papers/arxiv_2102_10704/Defs.lean`: string neighbor sets
  `Papers.arxiv_2102_10704.coordNeighbors`, `Papers.arxiv_2102_10704.IsWellConnected`,
  `Papers.arxiv_2102_10704.IsOddWellConnected`, the extremal avoiding complement
  `Papers.arxiv_2102_10704.avoidingComplSet` and `Papers.arxiv_2102_10704.coordMatchCount`,
  and 1-to-1 recalls (`Papers.arxiv_2102_10704.JoinSimplex`,
  `Papers.arxiv_2102_10704.stringEquivJoinSimplex`,
  `Papers.arxiv_2102_10704.eraseCoordSimplex`, `Papers.arxiv_2102_10704.JoinChain`,
  `Papers.arxiv_2102_10704.joinBasisVec`, `Papers.arxiv_2102_10704.JoinPrevChain`,
  `Papers.arxiv_2102_10704.joinBoundary`, `Papers.arxiv_2102_10704.finrank_joinChain_eq_sum`,
  `Papers.arxiv_2102_10704.joinBoundary_succ_basisVec`).
- `Papers/arxiv_2102_10704/ChainSubspaces.lean`: indicator chains
  `Papers.arxiv_2102_10704.stringSetChain`, subspace membership and dimension
  `Papers.arxiv_2102_10704.mem_span_joinBasisVec_image_iff` and
  `Papers.arxiv_2102_10704.finrank_span_joinBasisVec_image`, odd-well-connectedness
  characterization `Papers.arxiv_2102_10704.joinBoundary_stringSetChain_eq_zero_iff`, and linear
  independence equivalence `Papers.arxiv_2102_10704.linearIndepOn_joinBoundary_iff`.
- `Papers/arxiv_2102_10704/ExactSequence.lean`: tightness of $T_0(y)$
  (`Papers.arxiv_2102_10704.not_isWellConnected_of_subset_avoidingComplSet`), recalled chain-complex
  exactness (`Papers.arxiv_2102_10704.range_joinBoundary_eq_ker`,
  `Papers.arxiv_2102_10704.exact_joinBoundary`), alternating-sum and top kernel dimensions
  (`Papers.arxiv_2102_10704.finrank_ker_joinBoundary`,
  `Papers.arxiv_2102_10704.finrank_joinChain_sub_finrank_ker`), and sharp existence and tightness
  theorems for odd-well-connected and well-connected subsets.
- `Papers/arxiv_2102_10704/DirectProof.lean`: binary subcubes
  `Papers.arxiv_2102_10704.binaryStringCube`, $\mathrm{GF}(2)$-basis
  `Papers.arxiv_2102_10704.avoidingComplRangeBasis` of $\mathrm{im}(\partial_n)$, direct
  codimension and linear-dependence theorems
  (`Papers.arxiv_2102_10704.finrank_joinChain_sub_finrank_ker_direct`,
  `Papers.arxiv_2102_10704.not_linearIndependent_joinBoundary_of_ncard_gt`), direct existence
  theorems (`Papers.arxiv_2102_10704.exists_oddWellConnected_subset_of_ncard_avoidingComplSet_lt`,
  `Papers.arxiv_2102_10704.exists_oddWellConnected_subset_of_ncard_gt_direct`), and the explicit
  intended-domain joint non-vacuity witness `Papers.arxiv_2102_10704.ternaryGrid_joint_witness`
  on `Fin 2 → Fin 3`.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Theorem 1 (existence & tightness, lines 86–87) | `Papers.arxiv_2102_10704.exists_wellConnected_subset_of_ncard_gt`, `Papers.arxiv_2102_10704.exists_ncard_eq_and_not_exists_wellConnected_subset` |
| Eq. (0) & tightness of $T_0$ (lines 90–95) | `Papers.arxiv_2102_10704.avoidingComplSet`, `Papers.arxiv_2102_10704.ncard_avoidingComplSet`, `Papers.arxiv_2102_10704.not_isWellConnected_of_subset_avoidingComplSet`, `Papers.arxiv_2102_10704.not_exists_wellConnected_subset_avoidingComplSet`, `Papers.arxiv_2102_10704.not_exists_oddWellConnected_subset_avoidingComplSet` |
| Eq. (1) ($\dim V_k = \lvert S_k \rvert$, line 116) | `Papers.arxiv_2102_10704.finrank_joinChain`, `Papers.arxiv_2102_10704.finrank_joinChain_eq_sum`, `Papers.arxiv_2102_10704.finrank_joinChain_top` |
| Definition 2 ($\partial_k : V_k \to V_{k-1}$, lines 123–127) | `Papers.arxiv_2102_10704.JoinPrevChain`, `Papers.arxiv_2102_10704.joinBoundary`, `Papers.arxiv_2102_10704.joinBoundary_zero`, `Papers.arxiv_2102_10704.joinBoundary_succ_basisVec` |
| Chain-complex containment ($\mathrm{im}(\partial_k) \subseteq \ker(\partial_{k-1})$, lines 140–144) | `Papers.arxiv_2102_10704.joinBoundary_comp_joinBoundary`, `Papers.arxiv_2102_10704.range_joinBoundary_le_ker` |
| Lemma 3 (exactness of $\partial$, lines 135–137) | `Papers.arxiv_2102_10704.range_joinBoundary_eq_ker`, `Papers.arxiv_2102_10704.exact_joinBoundary` |
| Eq. (2) (rank-nullity, line 166) | `Papers.arxiv_2102_10704.finrank_joinChain_eq_finrank_ker_add_range` |
| Corollary 4 ($\dim \ker(\partial_k)$, lines 160–161) | `Papers.arxiv_2102_10704.finrank_ker_joinBoundary` |
| Corollary 5 ($\dim V_n - \dim \ker(\partial_n)$, lines 184–185) | `Papers.arxiv_2102_10704.finrank_ker_joinBoundary_top`, `Papers.arxiv_2102_10704.finrank_joinChain_sub_finrank_ker`, `Papers.arxiv_2102_10704.finrank_joinChain_sub_finrank_ker_direct` |
| Theorem 6 (odd-well-connected existence & tightness, lines 198–200) | `Papers.arxiv_2102_10704.exists_oddWellConnected_subset_of_ncard_gt`, `Papers.arxiv_2102_10704.exists_ncard_eq_and_not_exists_oddWellConnected_subset`, `Papers.arxiv_2102_10704.exists_oddWellConnected_subset_of_ncard_gt_direct` |
| Lemma 7 & Section 3 basis proof (lines 223–238) | `Papers.arxiv_2102_10704.avoidingComplRangeBasis`, `Papers.arxiv_2102_10704.finrank_range_joinBoundary_eq_ncard_avoidingComplSet`, `Papers.arxiv_2102_10704.not_linearIndependent_joinBoundary_of_ncard_avoidingComplSet_lt`, `Papers.arxiv_2102_10704.not_linearIndependent_joinBoundary_of_ncard_gt`, `Papers.arxiv_2102_10704.exists_oddWellConnected_subset_of_ncard_avoidingComplSet_lt` |

## Intended-Domain Non-Vacuity Witness

`Papers.arxiv_2102_10704.ternaryGrid_joint_witness` (`Papers/arxiv_2102_10704/DirectProof.lean`)
instantiates all hypotheses and conclusions jointly on the non-degenerate ternary grid
`Fin 2 → Fin 3` ($n = 2$, $d_1 = d_2 = 3 > 1$, threshold $3^2 - 2^2 = 5$), certifying a proper
subset `Papers.arxiv_2102_10704.ternaryGridWitnessSet` of size $6 > 5$ containing the $4$-element
odd-well-connected binary subgrid `Papers.arxiv_2102_10704.ternarySubgridWitness` ($\{0, 1\}^2$).

## Formalization Notes

None.
