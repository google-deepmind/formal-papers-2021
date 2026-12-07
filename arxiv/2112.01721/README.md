# Sharp bounds of the $A_\alpha$-spectral radii of mixed trees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yen-Jen Cheng, Louis Kao, and Chih-Wen Weng,
*Sharp bounds of the $A_\alpha$-spectral radii of mixed trees* (`arXiv:2112.01721v1`).

## Source & Attribution

- **Title**: *Sharp bounds of the $A_\alpha$-spectral radii of mixed trees*
- **Author(s)**: Yen-Jen Cheng, Louis Kao, Chih-Wen Weng
- **Copyright**: Copyright © 2021 Yen-Jen Cheng, Louis Kao, Chih-Wen Weng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.01721 (`arXiv:2112.01721v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries in the
compiled LaTeX source `2021_12_3_mixed_tree_spectral-radius.tex`
(`arXiv:2112.01721v1`, submitted 2021-12-03), including direct Lean 4 proofs of the cited matrix
Kelmans monotonicity theorem (Kao–Weng), the nonnegative equitable quotient spectral-radius theorem,
and the undirected tree path lower bound (Nikiforov–Pastén–Rojo–Soto). Three minor statement
discrepancies in the preprint are documented with compiling Lean 4 counterexamples and sharp
repaired statements under `## Formalization Notes` below.

## Formalization Notes

1. **Block-triangular characteristic polynomial (Lemma 2.3, `2021_12_3_mixed_tree_spectral-radius.tex:326–332`, `arXiv:2112.01721v1`)**:
   - *Compiled source statement*: For an $n \times n$ nonnegative block-triangular matrix
     $M = \begin{pmatrix} M_1 & M_2 \\ 0 & M_3 \end{pmatrix}$ or
     $\begin{pmatrix} M_1 & 0 \\ M_2 & M_3 \end{pmatrix}$ with $M_1, M_3$ square, Lemma 2.3
     prints ${\rm char}(M) = {\rm char}(M_1) \cdot {\rm char}(M_2)$.
   - *Formalization note & counterexample*: The second factor should be ${\rm char}(M_3)$ rather than
     ${\rm char}(M_2)$ (indeed $M_2$ need not be square when $M_1$ and $M_3$ have different orders,
     and when $M_2$ is square its characteristic polynomial is independent of $M_3$; the proof of
     Lemma 5.1 at line 462 uses the second diagonal block).
     `Papers.arxiv_2112_01721.erratum_lemma_l2_6_counterexample` (`GraphPoset.lean`) exhibits
     $1 \times 1$ nonnegative blocks $M_1 = (0)$, $M_2 = (1)$, $M_3 = (0)$, for which both
     block-triangular matrices have characteristic polynomial $\lambda^2 \neq \lambda(\lambda - 1) =
     {\rm char}(M_1) \cdot {\rm char}(M_2)$.
   - *Sharp repair & dependents*: `Papers.arxiv_2112_01721.charpoly_fromBlocks_upper` and
     `Papers.arxiv_2112_01721.charpoly_fromBlocks_lower` prove
     ${\rm char}(M) = {\rm char}(M_1) \cdot {\rm char}(M_3)$ over any commutative ring, and all
     downstream results (`Papers.arxiv_2112_01721.charpoly_aAlphaMatrix_eq_prod_digon_components`,
     `Papers.arxiv_2112_01721.charpoly_aAlphaMatrix_of_mixedSize_eq_pred`,
     `Papers.arxiv_2112_01721.aAlphaRadius_of_mixedSize_eq_pred`) are proved in full.

2. **Diagonal Kelmans shift on undirected edges (Lemma 3.3, `2021_12_3_mixed_tree_spectral-radius.tex:382–384`, `arXiv:2112.01721v1`)**:
   - *Compiled source statement*: For $\alpha \in [0, 1]$ and distinct vertices $a, b \in V(G)$
     having no arc between them, Lemma 3.3 sets
     $k := \alpha |N^+_G(b) - N^+_G(a)|$ and asserts $A_\alpha(G)_b^a = A_\alpha(G_b^a)$.
   - *Formalization note & counterexample*: Having no oriented arc between $a$ and $b$ still permits
     $ab$ to be an undirected edge (digon), in which case $a \in N^+_G(b) \setminus N^+_G(a)$,
     whereas the Kelmans transformation preserves the adjacency between $a$ and $b$ and transfers
     only out-neighbors of $b$ outside $\{a, b\}$ that are not already out-neighbors of $a$. Thus
     $\alpha d^+_G(a) + \alpha |N^+_G(b) \setminus N^+_G(a)|$ overcounts $\alpha d^+_{G_b^a}(a)$ by
     $\alpha$ whenever $ab$ is a digon.
     `Papers.arxiv_2112_01721.erratum_lemma_l2_4_counterexample` (`GraphPoset.lean`) takes the
     $2$-vertex undirected graph $K_2$ on `Fin 2` with $a = 0$, $b = 1$, and $\alpha = 1/2$
     (satisfying all hypotheses of Lemma 3.3): the $(0, 0)$ entry of $A_\alpha(G)_b^a$
     with $k = \alpha |N^+_G(b) \setminus N^+_G(a)|$ is $1$, whereas the $(0, 0)$ entry of
     $A_\alpha(G_b^a)$ is $1/2$.
   - *Sharp repair & dependents*: Replacing $k$ by
     $k := \alpha |(N^+_G(b) \setminus \{a\}) \setminus N^+_G(a)|$ establishes both the matrix
     identity `Papers.arxiv_2112_01721.aAlphaMatrix_kelmans_eq` and the parameter-range
     inequalities `Papers.arxiv_2112_01721.aAlphaMatrix_kelmans_params_valid` for all mixed graphs
     and all distinct $a, b$ with no arc between them, and all downstream results
     (`Papers.arxiv_2112_01721.aAlphaRadius_kelmansGraph_le`,
     `Papers.arxiv_2112_01721.aAlphaRadius_le_of_kelmansLe`,
     `Papers.arxiv_2112_01721.aAlphaRadiusClass_mono`,
     `Papers.arxiv_2112_01721.theorem_upr_upper_bound`) are proved in full.

3. **Boundary case $n = 1$ for mixed stars (Proposition 5.3, `2021_12_3_mixed_tree_spectral-radius.tex:476–479`; Theorem 1.1 attainment, `2021_12_3_mixed_tree_spectral-radius.tex:135–137, 553`, `arXiv:2112.01721v1`)**:
   - *Compiled source statements*: Proposition 5.3 states that for any mixed star $S$ of
     order $n$, size $m$, and maximum out-degree $m - n + k + 1$ ($0 \le k \le 2n - m - 2$) and
     $\alpha \in [0, 1]$, $\rho_\alpha(S)$ is the maximal root of
     $(\lambda - \alpha)(\lambda - \alpha(m - n + k + 1)) - (1 - \alpha)^2(m - n + 1)$.
     Theorem 1.1 asserts that every mixed star of order $n$ and size $m$ with maximum
     out-degree $n - 1$ attains the upper bound
     $\frac{1}{2}\left(\alpha n + \sqrt{\alpha^2 n^2 - 4\alpha^2(n - 1) + 4(1 - \alpha)^2(m - n + 1)}\right)$.
   - *Formalization note & counterexample*: For $n = 1$ ($m = 0$, $k = 0$), the unique $1$-vertex
     mixed graph $S$ is a mixed star of maximum out-degree $0 = n - 1 = m - n + k + 1$ with
     $\rho_\alpha(S) = 0$. For $\alpha \in (0, 1]$, however, the quadratic polynomial reduces to
     $\lambda(\lambda - \alpha)$ with maximal root $\alpha > 0$, and the upper-bound expression also
     evaluates to $\frac{1}{2}(\alpha + \sqrt{\alpha^2}) = \alpha > 0$ (line 553 simplifies
     $\sqrt{\alpha^2(n - 2)^2} = \alpha(n - 2)$, which requires $n \ge 2$ when $\alpha > 0$).
     `Papers.arxiv_2112_01721.erratum_n_eq_one_counterexample` (`UpperBound.lean`) exhibits the
     $1$-vertex mixed star on `Fin 1` at $\alpha = 1/2$, proving $\rho_{1/2}(S) = 0 \neq 1/2$ for
     both the upper bound and the greatest root of `mixedStarQuadPoly 1 0 0 (1/2)`.
   - *Sharp repair & dependents*: Requiring $n \ge 2$ yields
     `Papers.arxiv_2112_01721.proposition_p3_3_isGreatest_root`,
     `Papers.arxiv_2112_01721.proposition_p3_3_eq_max_root`,
     `Papers.arxiv_2112_01721.theorem_upr_attainment`, and the explicit extremal construction
     `Papers.arxiv_2112_01721.extremalMixedStar_attains_upper_bound` for all $n \ge 2$ and
     $n - 1 \le m \le 2n - 2$, while the upper-bound inequality
     `Papers.arxiv_2112_01721.theorem_upr_upper_bound` holds for all $n \ge 1$.

## Module Map

All paper declarations live inside `namespace Papers.arxiv_2112_01721` and are re-exported by
`Papers/arxiv_2112_01721.lean`.

- [`Defs.lean`](Papers/arxiv_2112_01721/Defs.lean): mixed-graph neighborhoods (`outNeighbors`, `inNeighbors`,
  `allNeighbors`), degrees (`outDeg`, `inDeg`, `totalDeg`, `maxOutDeg`), size (`mixedSize`),
  descending degree sequence (`degSeq`), $A_\alpha$-matrix and spectral radius (`aAlphaMatrix`,
  `aAlphaRadius`), mixed trees, mixed stars, mixed paths (`IsMixedTree`, `IsMixedStar`,
  `mixedPath`), and the mixed-graph Kelmans transformation (`NoArcBetween`, `kelmansGraph`).
- [`GraphPoset.lean`](Papers/arxiv_2112_01721/GraphPoset.lean): matrix spectral-radius tools (`matrix_kelmans_perronRoot_le`,
  `charpoly_fromBlocks_upper`, `charpoly_fromBlocks_lower`, `equitableQuotient_perronRoot_eq`,
  `perronRoot_mono_entrywise`, `perronRoot_mono_submatrix`), involution and degree-sequence
  properties of $G_b^a$ (`kelmansGraph_swap_iso`, `kelmansGraph_degSeq_ge`,
  `kelmansGraph_degSeq_eq_tfae`), the Kelmans poset $(\mathcal{G}(n, m), \le)$ (`GraphClass`,
  `instPartialOrderGraphClass`), compatibility with $A_\alpha(G)$ (`aAlphaMatrix_kelmans_eq`,
  `aAlphaMatrix_kelmans_params_valid`), monotonicity of $\rho_\alpha$ (`aAlphaRadius_le_of_kelmansLe`,
  `aAlphaRadiusClass_mono`), and counterexamples `erratum_lemma_l2_6_counterexample` and
  `erratum_lemma_l2_4_counterexample`.
- [`TreePoset.lean`](Papers/arxiv_2112_01721/TreePoset.lean): characterization of tree-preserving Kelmans transformations
  (`TreeKelmansAdmissible`, `isMixedTree_kelmansGraph_iff`), the mixed-tree order (`TreeKelmansLe`),
  existence of maximal elements above every finite mixed tree (`exists_treeKelmansLe_maximal`), and
  classification of maximal mixed trees (`isMaximalMixedTree_iff`).
- [`CharPoly.lean`](Papers/arxiv_2112_01721/CharPoly.lean): poset structure and order-preserving embedding
  $\mathcal{T}(n, m) \hookrightarrow \mathcal{G}(n, m)$ (`TreeClass`, `instPartialOrderTreeClass`,
  `treeClassToGraphClass`, `isMax_mkTreeClass_iff`), digon-component factorization of
  $\mathrm{char}(A_\alpha(T))$ (`charpoly_aAlphaMatrix_eq_prod_digon_components`), and evaluation
  when $m = n - 1$ (`charpoly_aAlphaMatrix_of_mixedSize_eq_pred`,
  `aAlphaRadius_of_mixedSize_eq_pred`).
- [`UpperBound.lean`](Papers/arxiv_2112_01721/UpperBound.lean): quadratic spectral-radius characterization for mixed stars
  (`mixedStarQuadPoly`, `proposition_p3_3_isGreatest_root`, `proposition_p3_3_eq_max_root`), the
  sharp upper bound on $\rho_\alpha(T)$ (`mixedTreeUpperBound`, `theorem_upr_upper_bound`),
  attainment by mixed stars of maximum out-degree $n - 1$ for $n \ge 2$ (`theorem_upr_attainment`),
  explicit extremal family for every valid $(n, m)$ with $n \ge 2$ (`extremalMixedStar`,
  `extremalMixedStar_attains_upper_bound`), and the $n = 1$ boundary counterexample
  (`erratum_n_eq_one_counterexample`).
- [`LowerBound.lean`](Papers/arxiv_2112_01721/LowerBound.lean): digon-component counting (`IsMixedTree.card_digon_components`,
  `IsMixedTree.exists_digon_component_card_ge_ceil`), undirected tree path lower bound
  (`theorem_tnprs_lower_bound`, `theorem_tnprs_eq_iff_mixedIso`), and the sharp lower bound for
  mixed trees with attainment by $P_n$ (`theorem_lwr_lower_bound`, `theorem_lwr_attainment`).

## Source-to-Lean Correspondence

| Source item (`arXiv:2112.01721v1`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 1.1 | `theorem_upr_upper_bound`, `theorem_upr_attainment`, `extremalMixedStar_attains_upper_bound` | `UpperBound.lean` |
| Theorem 1.2 | `theorem_lwr_lower_bound`, `theorem_lwr_attainment` | `LowerBound.lean` |
| Theorem 2.1 | `matrix_kelmans_perronRoot_le` | `GraphPoset.lean` |
| Lemma 2.2 | `kelmansGraph_swap_iso`, `kelmansGraph_degSeq_ge`, `kelmansGraph_degSeq_eq_tfae` | `GraphPoset.lean` |
| Lemma 2.3 | `charpoly_fromBlocks_upper`, `charpoly_fromBlocks_lower` | `GraphPoset.lean` |
| Lemma 2.4 | `equitableQuotient_perronRoot_eq` | `GraphPoset.lean` |
| Lemma 2.5 | `perronRoot_mono_entrywise`, `perronRoot_mono_submatrix` | `GraphPoset.lean` |
| Definition 3.1 | `KelmansLe` | `GraphPoset.lean` |
| Lemma 3.2 | `GraphClass`, `instPartialOrderGraphClass` | `GraphPoset.lean` |
| Lemma 3.3 | `aAlphaMatrix_kelmans_eq`, `aAlphaMatrix_kelmans_params_valid` | `GraphPoset.lean` |
| Proposition 3.4 | `aAlphaRadius_le_of_kelmansLe`, `aAlphaRadiusClass_mono` | `GraphPoset.lean` |
| Lemma 4.1 | `TreeKelmansAdmissible`, `isMixedTree_kelmansGraph_iff` | `TreePoset.lean` |
| Proposition 4.2 | `isMaximalMixedTree_iff`, `isMax_mkTreeClass_iff` | `TreePoset.lean`, `CharPoly.lean` |
| Lemma 5.1 | `charpoly_aAlphaMatrix_eq_prod_digon_components` | `CharPoly.lean` |
| Corollary 5.2 | `charpoly_aAlphaMatrix_of_mixedSize_eq_pred`, `aAlphaRadius_of_mixedSize_eq_pred` | `CharPoly.lean` |
| Proposition 5.3 | `proposition_p3_3_isGreatest_root`, `proposition_p3_3_eq_max_root` | `UpperBound.lean` |
| Theorem 6.1 | `theorem_tnprs_lower_bound`, `theorem_tnprs_eq_iff_mixedIso` | `LowerBound.lean` |

## Reusable Library Support

Three paper-independent spectral graph and matrix analysis results used by this formalization were
contributed as reusable modules:

- `PaperLib.LinearAlgebra.Matrix.MatrixKelmans`: nonnegative matrix Kelmans transformation and
  Perron root monotonicity.
- `PaperLib.LinearAlgebra.Matrix.NonnegEquitable`: equitable quotient spectral-radius theorem for
  arbitrary nonnegative square matrices and `Matrix.perronRoot` characteristic-root bridges.
- `PaperLib.Combinatorics.SpectralGraph.TreeConvexRadius`: path minimality of the $A_\alpha$-spectral
  radius among trees of a given order (Nikiforov–Pastén–Rojo–Soto).
