# Weak Saturation of Multipartite Hypergraphs (`arXiv:2109.03703`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Weak Saturation of Multipartite Hypergraphs*
- **Authors**: Denys Bulavka, Martin Tancer, Mykhaylo Tyomkyn
- **Reference**: [`arXiv:2109.03703v1`](https://arxiv.org/abs/2109.03703v1), published in *Combinatorica* 43 (2023), DOI [`10.1007/s00493-023-00049-0`](https://doi.org/10.1007/s00493-023-00049-0)
- **Original Copyright & License**: Original paper copyright (c) 2023 the author(s), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), provided without warranties (see the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation Notice**: This Lean 4 formalization is an AI-generated adaptation of the source paper (`main.tex`). Modifications consist of translating and formalizing the mathematical definitions, statements, and proofs into Lean 4. No endorsement by the original authors is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries of `main.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

All results are stated on canonical hypergraph, simple graph, and exterior algebra carriers (`TauCeti.UniformHypergraph`, `SimpleGraph`, and `ExteriorAlgebra`), using reusable library foundations in:

- `PaperLib.Combinatorics.Hypergraph.Multipartite` — complete multipartite and equipartite hypergraphs, link hypergraphs, minimum positive codegree $\delta^*(H)$, and hypergraph tensor products.
- `PaperLib.Combinatorics.Hypergraph.PatternWeakSaturation` — weak saturation lists, `IsWeaklySaturatedIn`, `wsatNumber`, pattern covering, isomorphism invariance, tensoring, and link/codegree induction bounds.
- `PaperLib.LinearAlgebra.ExteriorAlgebra.LeftInteriorProduct` — induced bilinear form on `ExteriorAlgebra`, left interior product (Lemmas 3.1, 3.2, and 3.3), and orthonormal basis expansions.
- `PaperLib.LinearAlgebra.Matrix.GenericOrthogonal` — existence of real orthogonal matrices whose square submatrices all have nonzero determinant.
- `PaperLib.Analysis.Subadditive.PositiveFekete` — Fekete's subadditive lemma for sequences on positive integers.

For Theorem 1.3 (Equation (2)), the paper cites the Moshkovitz–Shapira asymptotic for $\operatorname{wsat}(K^d(n; d), K^d_{r_1,\dots,r_d})$; here its lower bound is proved directly from Corollary 1.2 and pattern covering, so both Equation (2) and the matching asymptotic for $K^d(n; d)$ hold unconditionally under standard Lean axioms.

## Formalization Notes

- **Tacit non-edgeless-graph hypothesis on Theorem 1.3 (Equation (1)) and Lemma 5.1**:
  - In Theorem 1.3, Equation (1) (`main.tex:320-324`, `arXiv:2109.03703`) is stated for "every bipartite $2$-uniform graph $H$", while Section 5 (`main.tex:1020`) assumes $H$ has no isolated vertices. If $H$ has no edges ($E(H) = \emptyset$), then no copy of $H$ can contain a missing edge, so $\operatorname{wsat}(K_n, H) = \binom{n}{2}$ and $\operatorname{wsat}(K_{n,n}, H) = n^2$ and the normalized limits $\operatorname{wsat}(n, H)/n$ and $\operatorname{wsat}(K_{n,n}, H)/(2n)$ do not exist in $\mathbb{R}$ (formally proved in `Papers.arxiv_2109_03703.not_tendsto_wsatNumber_complete_two_of_edgeSet_empty` in `TensorBipartite.lean`). Accordingly, `Papers.arxiv_2109_03703.tendsto_wsatNumber_complete_two_eq_bipartite` (`TensorBipartite.lean`) and `Papers.arxiv_2109_03703.theorem_tensor` (`TensorMultipartite.lean`) include the sharp non-edgeless hypothesis `(hH : H.edgeSet.Nonempty)` (strictly weaker than having no isolated vertices on nonempty vertex sets $V(H) \neq \emptyset$).
  - Similarly, Lemma 5.1 (`main.tex:1029-1032`, `arXiv:2109.03703`) relies on the Section 5 standing assumption (`main.tex:1020`) so that $\delta^*(H) = \min\{d_H(W) : W \in \binom{V(H)}{q-1},\, d_H(W) > 0\}$ is taken over a nonempty set; when $E(H) = \emptyset$, $\delta^*(H) = 0$ and the bound fails for large $n$ (formally proved in `Papers.arxiv_2109_03703.not_wsatNumber_complete_le_minPosCodegree_of_edges_empty` in `CodegreeAndTensor.lean`). `Papers.arxiv_2109_03703.wsatNumber_complete_le_minPosCodegree` and `Papers.arxiv_2109_03703.wsatNumber_complete_sub_minPosCodegree_isBigO` (`CodegreeAndTensor.lean`) explicitly carry `(hH : H.edges.Nonempty)`.

## Section-to-Module Mapping

| Paper Location (`main.tex`) | Mathematical Content | Lean Module / Main Declarations |
| --- | --- | --- |
| Sections 1–2 | Multipartite vertices, symmetric sums, fiber sizes, directed weak saturation $\operatorname{mwsat}$ | `Papers.arxiv_2109_03703.Defs` (`PartiteVertex`, `elemSymSum`, `powersetCardLeSum`, `HasFiberSizes`, `IsDirectedWeaklySaturated`, `wsatDirected`) |
| Section 2, Lemma 2.1 | Rainbow-missing upper bound construction for $\operatorname{mwsat}(K^q_{\mathbf{n}}, K^q_{\mathbf{r}})$ | `Papers.arxiv_2109_03703.UpperBound` (`upperSatGraph`, `isDirectedWeaklySaturated_upperSatGraph`, `wsatDirected_le_upper`) |
| Section 3.2, Lemmas 3.1, 3.2, 3.3 | Left interior product existence, uniqueness, double interior product, and basis expansions | `PaperLib.LinearAlgebra.ExteriorAlgebra.LeftInteriorProduct` (`leftInteriorProduct`, `exteriorAlgebra_leftInteriorProduct`, `leftInteriorProduct_leftInteriorProduct`, `leftInteriorProduct_basis_basis`, `leftInteriorProduct_basis_basis_other`) |
| Section 3.3, Lemma 3.4, Proposition 3.5 | Colorful orthonormal generic bases, block-union sign identity, colorful left interior product | `Papers.arxiv_2109_03703.ColorfulExterior` (`exists_colorful_orthonormal_generic_basis`, `crossSign_block_union`, `leftInteriorProduct_colorful_prod_exact`, `leftInteriorProduct_colorful_prod`) |
| Section 4, Lemmas 4.1, 4.2, Eq. (14) | Edge span, exterior support, rank lower bound, element $g$, subspace $U$, orthogonal projection $\Gamma$ | `Papers.arxiv_2109_03703.LowerBoundRank` (`spanKqn`, `extSupp`, `finrank_range_le_wsatDirected`, `gElem`, `leftInteriorProduct_gElem_basis_eq_zero`, `euclidBilin_gElem_basis`, `orthoProjGamma`, `finrank_range_orthoProjGamma_ge`) |
| Section 4, Lemma 4.3; Section 1, Theorem 1.1, Corollary 1.2 | Non-vanishing exterior support, exact directed weak saturation number, unordered balanced corollary | `Papers.arxiv_2109_03703.LowerBound` (`exists_ker_orthoProjGamma_extSupp_eq`, `wsatDirected_eq`, `wsatNumber_partiteComplete_const_eq`) |
| Section 5, Eqs. (23), (24); Section 1, Theorem 1.3 (Eq. (1)) | Clique–bipartite comparison, Alon subadditivity, equal limiting constants for bipartite $2$-graphs | `Papers.arxiv_2109_03703.TensorBipartite` (`wsatNumber_complete_two_mul_le`, `wsatNumber_bipartite_le_two_mul`, `posSubadditive_wsatNumber_complete_two`, `posSubadditive_wsatNumber_bipartite`, `tendsto_wsatNumber_complete_two_eq_bipartite`) |
| Section 5, Lemmas 5.1, 5.2, Eq. (25) | Minimum positive codegree upper bound, multipartite tensor saturation, factorial tensoring bound | `Papers.arxiv_2109_03703.CodegreeAndTensor` (`wsatNumber_complete_le_minPosCodegree`, `exists_tensorProd_equipartite_weaklySaturated`, `wsatNumber_equipartiteComplete_le_factorial_mul`) |
| Section 5 & Section 1, Theorem 1.3 (Eq. (2)) | Asymptotic $\operatorname{wsat}(n, K^d_{r_1,\dots,r_d}) = \frac{r_1 - 1}{(d-1)!} n^{d-1} + O(n^{d-2})$ and combined Theorem 1.3 | `Papers.arxiv_2109_03703.TensorMultipartite` (`wsatNumber_equipartiteComplete_const_eq`, `wsatNumber_equipartiteComplete_partiteComplete_isBigO`, `wsatNumber_complete_partiteComplete_isBigO`, `wsatNumber_complete_partiteComplete_isBigO_of_monotone`, `theorem_tensor`) |

## Entry Point

Import `Papers.arxiv_2109_03703.TensorMultipartite` to access all declarations in `namespace Papers.arxiv_2109_03703`.
