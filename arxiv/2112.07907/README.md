# On a Transversal Theorem of Montejano and Karasev (`arXiv:2112.07907`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On a transversal theorem of Montejano and Karasev* (published as *Some New Results on Geometric Transversals*)
- **Author**: Andreas F. Holmsen
- **Journal / Publication Reference**: *Discrete & Computational Geometry* (2023-11-16), DOI `https://doi.org/10.1007/s00454-023-00573-2`
- **Source Preprint**: `https://arxiv.org/abs/2112.07907` (`arXiv:2112.07907v2`; no version suffix is recorded in the local staged metadata `SOURCE_LICENSE.txt`)
- **Copyright**: Copyright © 2021–2023 Andreas F. Holmsen (retained under the source license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL `https://creativecommons.org/licenses/by/4.0/`, legal code `https://creativecommons.org/licenses/by/4.0/legalcode`
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is without warranties of any kind (see Section 5 of `CC BY 4.0`, `https://creativecommons.org/licenses/by/4.0/legalcode`)
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2112_07907.lean`, `Papers/arxiv_2112_07907/*.lean`) and companion documents (`README.md`) constitute an AI-generated Lean 4 formalization adapted from the source article above, translating its definitions, lemmas, optimality construction, and Borsuk–Ulam transversal proof into formal machine-checked proofs. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, lemmas, optimality counterexamples, main theorem, and Remarks (a)–(e) from the compiled source (`main.tex`, lines 1–287 before `\end{document}`). Section 5 consists solely of informal commentary and an open question about Corollary 7 of Montejano and Karasev and introduces no new proved theorems.

## Structure & Source-to-Module Mapping

| Source Section / Item | Formalized Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Defs) | Colorful intersection property and $k$-dimensional affine transversals | [`Defs.lean`](Papers/arxiv_2112_07907/Defs.lean) | `Papers.arxiv_2112_07907.HasColorfulIntersection`, `Papers.arxiv_2112_07907.HasColorfulIntersectionSet`, `Papers.arxiv_2112_07907.HasAffineTransversal`, `Papers.arxiv_2112_07907.HasAffineTransversalSet` |
| Section 2 (Optimality) | Projection fibers in $\mathbb{R}^{n+m}$ ($m = \sum_i k_i$) showing sharpness of $n + m - 1$ | [`Optimality.lean`](Papers/arxiv_2112_07907/Optimality.lean) | `Papers.arxiv_2112_07907.projFiberFamily`, `Papers.arxiv_2112_07907.optimalityFiberFamily`, `Papers.arxiv_2112_07907.exists_hasColorfulIntersection_not_hasAffineTransversal_euclidean`, `Papers.arxiv_2112_07907.exists_hasColorfulIntersectionSet_not_hasAffineTransversalSet_finrank` |
| Section 3 (`separation`) | Goodman–Pollack Radon criterion for $k$-transversals | [`GeometricLemmas.lean`](Papers/arxiv_2112_07907/GeometricLemmas.lean) | `Papers.arxiv_2112_07907.hasAffineTransversal_iff_exists_partition_convexHull`, `Papers.arxiv_2112_07907.hasAffineTransversalSet_iff_exists_partition_convexHull` |
| Section 3 (`acyclic`) | Acyclic half-space separation lemma | [`GeometricLemmas.lean`](Papers/arxiv_2112_07907/GeometricLemmas.lean) | `Papers.arxiv_2112_07907.exists_inner_pos_of_lt_inner`, `Papers.arxiv_2112_07907.zero_notMem_convexHull_of_lt_inner`, `Papers.arxiv_2112_07907.zero_notMem_convexHull_of_lt_inner_finset` |
| Section 4 (`K`, `\upsilon`, Claim*) | Join complex $K = K_1 * \dots * K_n$ of proper subset chains, equivariant tent realization, and Borsuk–Ulam zero theorem | [`SimplicialJoin.lean`](Papers/arxiv_2112_07907/SimplicialJoin.lean) | `Papers.arxiv_2112_07907.ProperSubset`, `Papers.arxiv_2112_07907.joinComplex`, `Papers.arxiv_2112_07907.joinInvolution`, `Papers.arxiv_2112_07907.tentRealization`, `Papers.arxiv_2112_07907.exists_zero_mem_convexHull_maximalSimplex_of_equivariant` |
| Section 1 (`main`, Remarks (a)–(e)) & Section 4 | Polytope reduction, strict separation, Claim*, Theorem `main`, Remarks (a)–(e), and $R^3$ witnesses | [`MainTheorem.lean`](Papers/arxiv_2112_07907/MainTheorem.lean) | `Papers.arxiv_2112_07907.exists_hasAffineTransversal_of_hasColorfulIntersection`, `Papers.arxiv_2112_07907.exists_hasAffineTransversalSet_of_hasColorfulIntersectionSet`, `Papers.arxiv_2112_07907.exists_hasAffineTransversal_two_colors`, `Papers.arxiv_2112_07907.exists_hasAffineTransversal_uniform_montejano_karasev`, `Papers.arxiv_2112_07907.exists_colorfulIntersection_line_transversal_R3` |

## Proof Highlights

1. **No extra compactness or nonemptiness assumptions on the main theorem**: The Section 4 proof strictly separates the unions $\bigcup_{j \in \sigma} C_j$ and $\bigcup_{j \notin \sigma} C_j$ by hyperplanes. In Lean, any unbounded disjoint convex sets need not admit a *strictly* separating hyperplane without additional topological hypotheses. To match the paper's exact statement with no extra compactness/closedness hypotheses on `F i j`, the proof in [`MainTheorem.lean`](Papers/arxiv_2112_07907/MainTheorem.lean) selects one intersection witness `x choice ∈ ⋂ i, F i (choice i)` per rainbow choice and passes to the finite polytopes `C i j := convexHull ℝ S_{i, j} ⊆ F i j`. Finite unions of these polytopes remain compact and closed, enabling strict Hahn–Banach separation (`geometric_hahn_banach_compact_closed`) while preserving colorful intersection and the absence of $k_i$-transversals.
2. **Direct finite-complex realization**: Continuity of the equivariant map from the unit sphere of the $(n + m)$-dimensional zero-sum space `Papers.arxiv_2112_07907.zeroSumSpace k` to `Realization (Papers.arxiv_2112_07907.joinComplex k)` is proved directly via finiteness of the join complex (`AbstractSimplicialComplex.isClosedEmbedding_realization_coe`), and combined with the Euclidean Borsuk–Ulam theorem (`exists_zero_of_continuous_odd_sphere_finrank`).
