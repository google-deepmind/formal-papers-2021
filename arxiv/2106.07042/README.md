# Formalization of arXiv:2106.07042v1 — *Adjacency energy of hypergraphs*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record six statement discrepancies identified while formalizing
`Energia_hipergrafos.tex` (*Adjacency energy of hypergraphs*, Kauê
Cardoso, Renata Del-Vecchio, Lucas Portugal, and Vilmar Trevisan, `arXiv:2106.07042v1`). For each
item we give the compiled TeX location, a brief mathematical explanation, the compiling Lean 4
counterexample inside `namespace Papers.arxiv_2106_07042`, and the amended theorem(s) proved
under standard Lean axioms.

---

### 1. Multiplicity additivity in the hypergraph sum $\mathcal{G} \oplus \mathcal{H}$ (Section 4, Proposition 5, lines 318–322)

- **Source location**: `Energia_hipergrafos.tex`, Section 4, Proposition 5 (lines 318–322).
- **Mathematical note**: Proposition 5 states that if $\mathcal{G}$ and $\mathcal{H}$ are $k$-graphs having eigenvalues $\mu$ and $\lambda$ with multiplicities $m_1$ and $m_2$, then $\mu + \lambda$ is an eigenvalue of $\mathbf{A}(\mathcal{G} \oplus \mathcal{H})$ with multiplicity $m_1 \cdot m_2$. Since $\mathbf{A}(\mathcal{G} \oplus \mathcal{H}) = \mathbf{A}(\mathcal{G}) \otimes \mathbf{I} + \mathbf{I} \otimes \mathbf{A}(\mathcal{H})$, its eigenvalue multiset is the full pairwise sum multiset $\{\mu_i + \lambda_j\}$; when distinct pairs $(\mu', \lambda') \ne (\mu, \lambda)$ satisfy $\mu' + \lambda' = \mu + \lambda$, their multiplicities sum so the multiplicity is at least $m_1 \cdot m_2$. Explicitly, for $\mathcal{G} = \mathcal{H} = K_2$ (`completeUniform 2 2`, $k = 2$), $\mu = 1$ has multiplicity $m_1 = 1$ and $\lambda = -1$ has multiplicity $m_2 = 1$, while $1 + (-1) = (-1) + 1 = 0$ has multiplicity $2 \ne 1 \cdot 1$ in $K_2 \oplus K_2 \cong C_4$.
- **Compiling Lean counterexample** (`Papers/arxiv_2106_07042/NeverOdd.lean`):
  - `Papers.arxiv_2106_07042.Hypergraph.not_forall_boxProd_rootMultiplicity_eq_mul`
- **Amended theorems** (`Papers/arxiv_2106_07042/NeverOdd.lean`):
  - `Papers.arxiv_2106_07042.Hypergraph.roots_charpoly_boxProd`
  - `Papers.arxiv_2106_07042.Hypergraph.rootMultiplicity_add_le_boxProd`
  - `Papers.arxiv_2106_07042.Hypergraph.eval_charpoly_boxProd_add_eq_zero`

---

### 2. $(k - 2)!$ scaling factor and multiplicity additivity in the ordered product $\mathcal{G} \otimes \mathcal{H}$ (Section 4, Proposition 6, lines 360–365)

- **Source location**: `Energia_hipergrafos.tex`, Section 4, Proposition 6 (lines 360–365) and proof (line 370).
- **Mathematical note**: Proposition 6 states that if $\mathcal{G}$ and $\mathcal{H}$ are $k$-graphs with eigenvalues $\mu$ (multiplicity $m_1$) and $\lambda$ (multiplicity $m_2$), then $\mu \lambda$ is an eigenvalue of $\mathbf{A}(\mathcal{G} \otimes \mathcal{H})$ with multiplicity $m_1 \cdot m_2$. Two adjustments are needed:
  - **$(k - 2)!$ combinatorial scaling for $k \ge 4$**: Given distinct vertices $v_1 \ne v_2$ in a $k$-edge $a \in E(\mathcal{G})$ and $u_1 \ne u_2$ in a $k$-edge $e \in E(\mathcal{H})$, fixing $(v_1, u_1)$ and $(v_2, u_2)$ in an ordered product edge $\alpha \otimes \beta$ leaves $(k - 2)!$ bijections between $a \setminus \{v_1, v_2\}$ and $e \setminus \{u_1, u_2\}$, each producing a distinct $k$-subset of $V(\mathcal{G}) \times V(\mathcal{H})$. Thus $\mathbf{A}(\mathcal{G} \otimes \mathcal{H}) = (k - 2)! \, (\mathbf{A}(\mathcal{G}) \otimes \mathbf{A}(\mathcal{H}))$, with eigenvalues $(k - 2)! \, \mu_i \lambda_j$. For $k = 4$ and $\mathcal{G} = \mathcal{H} = K_4^{[4]}$ (`completeUniform 4 4`), $\mu = \lambda = -1$ are eigenvalues, whereas $\mu \lambda = 1$ is not an eigenvalue of $K_4^{[4]} \otimes K_4^{[4]}$ (whose eigenvalues are $2 \cdot \{9, -3, 1\} = \{18, -6, 2\}$).
  - **Multiplicity additivity when $(k - 2)! = 1$ ($k \in \{2, 3\}$)**: For $k = 2$ and $\mathcal{G} = \mathcal{H} = K_2$ (`completeUniform 2 2`), $\mu = \lambda = 1$ each have multiplicity $1$, while $1 \cdot 1 = (-1) \cdot (-1) = 1$ has multiplicity $2 \ne 1 \cdot 1$ in $K_2 \otimes K_2 \cong 2 K_2$.
  - Theorems 8 and 9 hold unconditionally as stated in the paper via closure of algebraic integers (`IsIntegral ℤ`) under sums and powers.
- **Compiling Lean counterexamples** (`Papers/arxiv_2106_07042/NeverOdd.lean`):
  - `Papers.arxiv_2106_07042.Hypergraph.not_forall_orderedProd_eval_charpoly_mul_eq_zero` ($k = 4$)
  - `Papers.arxiv_2106_07042.Hypergraph.not_forall_orderedProd_two_rootMultiplicity_eq_mul` ($k = 2$)
- **Amended theorems** (`Papers/arxiv_2106_07042/NeverOdd.lean`):
  - `Papers.arxiv_2106_07042.Hypergraph.reindex_orderedProd_adjMatrix`
  - `Papers.arxiv_2106_07042.Hypergraph.roots_charpoly_orderedProd`
  - `Papers.arxiv_2106_07042.Hypergraph.rootMultiplicity_mul_le_orderedProd`
  - `Papers.arxiv_2106_07042.Hypergraph.eval_charpoly_orderedProd_eq_zero`
  - `Papers.arxiv_2106_07042.Hypergraph.rootMultiplicity_mul_le_orderedProd_of_le_three`
  - `Papers.arxiv_2106_07042.Hypergraph.exists_even_int_of_energy_eq_rat`, `Papers.arxiv_2106_07042.Hypergraph.energy_ne_two_pow_mul_odd_rpow`

---

### 3. Single-spanning-hyperedge equality case $K_r^{[r]}$ ($r \ge 3$) in the Koolen–Moulton upper bound (Section 7, Theorem 22, lines 753–770)

- **Source location**: `Energia_hipergrafos.tex`, Section 7, Theorem 22 (line 756) and proof (line 769).
- **Mathematical note**: Theorem 22 proves $\mathcal{E}(\mathcal{H}) \le \lambda_1 + \sqrt{(n - 1)[(r - 1)Z(\mathcal{H}) - \lambda_1^2]}$ and states that equality holds if and only if $\mathcal{H}$ is a $2$-graph with isolated edges and no isolated vertices or $\mathcal{H}$ is edgeless. In line 769, among uniform hypergraphs made of isolated edges, $|\lambda_2| = \dots = |\lambda_n|$ also holds when $\mathcal{H} = K_r^{[r]}$ ($E(\mathcal{H}) = \{V(\mathcal{H})\}$, a single spanning hyperedge on $n = r \ge 3$ vertices), because separating $\lambda_1 = r - 1$ before Cauchy–Schwarz leaves $\lambda_2 = \dots = \lambda_r = -1$ with $|\lambda_2| = \dots = |\lambda_r| = 1$. In particular, for $K_3^{[3]}$ (`completeUniform 3 3`), $n = r = 3$, $Z = 3$, $\lambda_1 = 2$, and $\mathcal{E}(K_3^{[3]}) = 4 = 2 + \sqrt{2(2 \cdot 3 - 4)}$.
- **Compiling Lean counterexample** (`Papers/arxiv_2106_07042/UpperBounds.lean`):
  - `Papers.arxiv_2106_07042.Hypergraph.not_forall_energy_eq_maxEigenvalue_add_sqrt_iff`
- **Amended theorems** (`Papers/arxiv_2106_07042/UpperBounds.lean`):
  - `Papers.arxiv_2106_07042.Hypergraph.energy_le_maxEigenvalue_add_sqrt`
  - `Papers.arxiv_2106_07042.Hypergraph.energy_eq_maxEigenvalue_add_sqrt_iff` (adds `E(H) = {V(H)}`)

---

### 4. Cauchy–Schwarz denominator ($n$ vs $n - 1$) in the Zagreb lower-bound equality characterization (Section 7, Theorem 27, lines 834–846)

- **Source location**: `Energia_hipergrafos.tex`, Section 7, Theorem 27 (lines 835–838) and proof step `(4)` (lines 843–845).
- **Mathematical note**: Theorem 27 establishes $\mathcal{E}(\mathcal{H}) \ge \sqrt{\frac{2(s - 1)^2}{n} Z(\mathcal{H})}$ and states that equality holds if and only if $\mathcal{H}$ is the $2$-uniform hypergraph with one edge and no isolated vertices ($K_2$) or $\mathcal{H}$ has no edges. In line 843, step `(4)` applies the $n$-term Cauchy–Schwarz inequality $\sum_{j=1}^n d(i, j)^2 \ge \frac{1}{n}(\sum_{j=1}^n d(i, j))^2$ including the zero diagonal entry $a_{ii} = 0$, rather than the $(n - 1)$-term inequality over $j \ne i$. Consequently, on $K_2$ (`completeUniform 2 2`, $n = 2$, $s = 2$, $Z(K_2) = 2$), $\mathcal{E}(K_2) = 2 \ne \sqrt{2} = \sqrt{\frac{2(2 - 1)^2}{2} \cdot 2}$: equality with denominator $n$ holds if and only if $E(\mathcal{H}) = \emptyset$, whereas the sharper $(n - 1)$-denominator bound $\mathcal{E}(\mathcal{H}) \ge \sqrt{\frac{2(s - 1)^2}{n - 1} Z(\mathcal{H})}$ has the exact equality characterization stated in the paper.
- **Compiling Lean counterexample** (`Papers/arxiv_2106_07042/LowerBounds.lean`):
  - `Papers.arxiv_2106_07042.Hypergraph.not_forall_energy_eq_sqrt_two_mul_coRank_sub_one_sq_div_order_mul_zagrebIndex_iff`
- **Amended theorems** (`Papers/arxiv_2106_07042/LowerBounds.lean`):
  - `Papers.arxiv_2106_07042.Hypergraph.sqrt_two_mul_coRank_sub_one_sq_div_order_mul_zagrebIndex_le_energy`
  - `Papers.arxiv_2106_07042.Hypergraph.energy_eq_sqrt_two_mul_coRank_sub_one_sq_div_order_mul_zagrebIndex_iff`
  - `Papers.arxiv_2106_07042.Hypergraph.sqrt_two_mul_coRank_sub_one_sq_div_order_sub_one_mul_zagrebIndex_le_energy`
  - `Papers.arxiv_2106_07042.Hypergraph.energy_eq_sqrt_two_mul_coRank_sub_one_sq_div_order_sub_one_mul_zagrebIndex_iff`

---

### 5. Equality family in the determinant AM-GM lower bound (Section 7, Lemma 30, line 908)

- **Source location**: `Energia_hipergrafos.tex`, Section 7, Lemma 30 (line 908: *"Equality holds if $|\lambda_i| = |\lambda_j|$ for every $i \ne j$, that is, if $\mathcal{H}$ is the graph with one edge and two vertices"*).
- **Mathematical note**: Equality in $\mathcal{E}(\mathcal{H})^2 \ge \sum_{i=1}^n \lambda_i^2 + n(n - 1)|\det(\mathbf{A})|^{2/n}$ holds if and only if $|\lambda_i| = |\lambda_j|$ for all $i, j$. In addition to $K_2$, every finite $2$-uniform hypergraph with isolated edges and no isolated vertices ($m K_2$, whose adjacency matrix is orthogonal with $|\lambda_i| = 1$ for all $i$) and every edgeless hypergraph ($|\lambda_i| = 0$) satisfies this spectral condition. Explicitly, on $2 K_2$ (`twoDisjointEdgesFour`, $n = 4$, $m = 2$), $\mathcal{E}(2 K_2)^2 = 16 = 4 + 4 \cdot 3 \cdot 1^{2/4}$ with $n = 4 \ne 2$.
- **Compiling Lean counterexample** (`Papers/arxiv_2106_07042/DeterminantBounds.lean`):
  - `Papers.arxiv_2106_07042.Hypergraph.not_forall_order_eq_two_of_energy_sq_eq_adjDet_bound`
- **Amended theorems** (`Papers/arxiv_2106_07042/DeterminantBounds.lean`):
  - `Papers.arxiv_2106_07042.Hypergraph.sum_adjEigenvalues_sq_add_mul_abs_adjDet_rpow_le_energy_sq`
  - `Papers.arxiv_2106_07042.Hypergraph.energy_sq_eq_sum_adjEigenvalues_sq_add_mul_abs_adjDet_rpow_iff`
  - `Papers.arxiv_2106_07042.Hypergraph.completeUniform_two_two_energy_sq_eq_adjDet_bound`
  - `Papers.arxiv_2106_07042.Hypergraph.HasIsolatedEdges.energy_sq_eq_adjDet_bound`

---

### 6. Edge-collision deduplication in vertex deletion $\mathcal{H} - v$ on non-uniform simple hypergraphs (Section 5, Definition 5.1 & Theorem 10, lines 409–423)

- **Source location**: `Energia_hipergrafos.tex`, Section 5, Definition 5.1 and Theorem 10 (lines 409–423).
- **Mathematical note**: Definition 5.1 defines vertex deletion on a simple hypergraph via set union $E(\mathcal{H} - v) = (E(\mathcal{H}) \setminus \{e_1, \dots, e_d\}) \cup \{e_1 \setminus \{v\}, \dots, e_d \setminus \{v\}\}$, and Theorem 10 asserts $\mathcal{E}(\mathcal{H}) \ge \mathcal{E}(\mathcal{H} - v)$ by taking $\mathbf{A}(\mathcal{H} - v)$ to be a principal submatrix of $\mathbf{A}(\mathcal{H})$. However, on a non-uniform simple hypergraph, if an incident edge $e \in E(\mathcal{H})$ with $v \in e$ shrinks onto an already existing edge $e \setminus \{v\} \in E(\mathcal{H})$, set union deduplicates the colliding edges and decreases the off-diagonal pair degrees among vertices of $e \setminus \{v\}$; thus $\mathbf{A}(\mathcal{H} - v)$ is no longer a principal submatrix of $\mathbf{A}(\mathcal{H})$, and $\mathcal{E}(\mathcal{H} - v) \le \mathcal{E}(\mathcal{H})$ can strictly fail. Explicitly, on the $7$-vertex, $18$-edge hypergraph `shrinkDeleteVertexCounterexample` at vertex $v = 0$ (where $\{0, 1, 2\} \setminus \{0\} = \{1, 2\}$ collides with $\{1, 2\}$), $\mathcal{E}(\mathcal{H}) < 26 < 2 + \sqrt{41} + \sqrt{313} = \mathcal{E}(\mathcal{H} - 0)$. The statement is repaired unconditionally by interpreting $\mathcal{H} - v$ as a multi-hypergraph (`MultiHypergraph.deleteVertex`, `Hypergraph.deleteVertexMulti`), where parallel shrunk edges are retained and $\mathbf{A}(\mathcal{H} - v)$ is an exact principal submatrix, and on simple hypergraphs (`Hypergraph.shrinkDeleteVertex`) under the non-collision guard $\forall e \in E(\mathcal{H}),\, v \in e \to e \setminus \{v\} \notin E(\mathcal{H})$ (which holds automatically for every uniform hypergraph).
- **Compiling Lean counterexample** (`Papers/arxiv_2106_07042/DeletionWitnesses.lean`):
  - `Papers.arxiv_2106_07042.Hypergraph.not_forall_shrinkDeleteVertex_energy_le`
- **Amended theorems** (`Papers/arxiv_2106_07042/Deletion.lean`):
  - `Papers.arxiv_2106_07042.MultiHypergraph.deleteVertex_energy_le`
  - `Papers.arxiv_2106_07042.Hypergraph.deleteVertexMulti_energy_le`
  - `Papers.arxiv_2106_07042.Hypergraph.shrinkDeleteVertex_energy_le`
  - `Papers.arxiv_2106_07042.Hypergraph.IsUniform.shrinkDeleteVertex_energy_le`

## Source & Attribution

- **Title**: *Adjacency energy of hypergraphs*
- **Author(s)**: Kauê Cardoso, Renata Del-Vecchio, Lucas Portugal, Vilmar Trevisan
- **Copyright**: Copyright © 2022 Kauê Cardoso, Renata Del-Vecchio, Lucas Portugal, Vilmar Trevisan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.07042 (`arXiv:2106.07042v1`, `arXiv:2106.07042`); DOI: https://doi.org/10.1016/j.laa.2022.04.018; *Linear Algebra and its Applications* 648 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Staged TeX source**: `Energia_hipergrafos.tex` (`arXiv:2106.07042v1`)
- **Root namespace**: `namespace Papers.arxiv_2106_07042` (`13` modules under `Papers/arxiv_2106_07042/`, no umbrella `.lean`)
- **Axioms & hypotheses**: Verified **solely under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero** `PaperLib` megatheorems and **zero** conditional or open-conjecture hypotheses. All compiled definitions, lemmas, propositions, theorems, corollaries, examples, and mathematical remarks in Sections 2–7 of `Energia_hipergrafos.tex` are formalized on the shared `Hypergraph V`, `MultiHypergraph V E`, `SimpleGraph V`, and `Matrix.nuclearNorm` carriers; statement discrepancies in the preprint are documented with compiling counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Map & Mathematical Highlights

1. **`Defs.lean` & `Energy.lean` (Section 2 & Spectral Foundations)**:
   - Formalizes co-rank (`Hypergraph.coRank`), complete uniform hypergraphs (`completeUniformOn`, `completeUniform`), isolated edges (`HasIsolatedEdges`), average degree (`avgDegree`), Zagreb index (`zagrebIndex`), vertex-subset codegrees (`setDegree`), integer and real adjacency matrices (`adjMatrixInt`, `adjMatrix`), characteristic polynomials (`charpolyInt`, `charpoly`), ordered eigenvalues (`adjEigenvalues`), spectral radius (`adjSpectralRadius_eq_maxEigenvalue`), determinant (`adjDet`), and adjacency energy (`Hypergraph.energy`, proved equal to both `Matrix.nuclearNorm (adjMatrix H)` and $2 \sum_{\lambda_i > 0} \lambda_i$), alongside isomorphism invariance, `MultiHypergraph` spectral invariants, and `Hypergraph.toMultiHypergraph`.
2. **`Hyperstar.lean` (Section 3 — Hyperstars)**:
   - Formalizes $k$-power hypergraphs `SimpleGraph.powerHypergraph`, canonical stars `SimpleGraph.finStarGraph`, hyperstars `Hypergraph.hyperstar` / `Hypergraph.IsHyperstar`, twin-vertex eigenvector equality (`eq_of_incEdges_eq_of_mulVec_adjMatrix`), the exact characteristic polynomial and eigenvalue multiset of $(S_n)^k$ for $n \ge 2$ (`hyperstar_charpoly`, `hyperstar_roots_charpoly`), the closed-form energy `hyperstar_energy`, the extremal chain $2\sqrt{t - 1} = \mathcal{E}(S_t) \le \mathcal{E}(\mathcal{S}) \le \mathcal{E}((S_2)^t) = 2(t - 1)$ (`IsHyperstar.extremal_energy`), and the $(S_4)^3$ benchmark (`hyperstar_four_three_strict_bounds`).
3. **`NeverOdd.lean` (Section 4 — Hypergraph Energy Is Never Odd)**:
   - Formalizes Kronecker-sum diagonalization for `boxProd` ($\mathcal{G} \oplus \mathcal{H}$) and ordered hypergraph products `orderedProd` ($\mathcal{G} \otimes \mathcal{H}$, establishing $\mathbf{A}(\mathcal{G} \otimes \mathcal{H}) = (k - 2)! (\mathbf{A}(\mathcal{G}) \otimes \mathbf{A}(\mathcal{H}))$), compiling disproofs and adjusted formulations for Propositions 5 and 6 (`## Formalization Notes`), unconditional proofs under standard Lean axioms that rational hypergraph energies are even integers (`exists_even_int_of_energy_eq_rat`) and that $\mathcal{E}(\mathcal{H}) \ne (2^q t)^{1/p}$ for $1 \le p$, $0 \le q \le p - 1$, and odd $t$ (`energy_ne_two_pow_mul_odd_rpow`), and the $3$-uniform examples `twoEdgeThreeGraph` and `singleEdgeThreeGraph`.
4. **`Deletion.lean` & `DeletionWitnesses.lean` (Section 5 — Vertex & Edge Deletion)**:
   - Formalizes vertex deletion on `MultiHypergraph` (`MultiHypergraph.deleteVertex`, `Hypergraph.deleteVertexMulti`, where $\mathbf{A}(\mathcal{H} - v)$ is an exact principal submatrix of $\mathbf{A}(\mathcal{H})$) and set-based `Hypergraph.shrinkDeleteVertex` (with the non-collision guard and counterexample documented in `## Formalization Notes`), proving Cauchy eigenvalue interlacing and $\mathcal{E}(\mathcal{H} - v) \le \mathcal{E}(\mathcal{H})$, the single-edge deletion bound $|\mathcal{E}(\mathcal{H}) - \mathcal{E}(\mathcal{H} - e)| \le 2|e| - 2$, and exact spectral proofs under standard Lean axioms of all three edge-deletion phenomena in Example 5.3 (`completeUniform 5 3`, `completeTripartiteThree`, and `bridgedTwoCompleteFiveThree`).
5. **`Division.lean`, `WeakCut.lean`, `DivisionWitnesses.lean` (Section 6 — Edge Division & Weak Cuts)**:
   - Formalizes hyperedge division (`MultiHypergraph.divideEdges`, `Hypergraph.divideEdges`, `divideEdge`), Example 6.2 (`figEx3Hypergraph`), the bipartite all-ones block spectrum (`Matrix.bipartiteOnesBlock`), the bound $|\mathcal{E}(\mathcal{H}) - \mathcal{E}(\mathcal{H} \triangleleft e)| \le 2\sqrt{|e'||e''|}$, the isolated-edge identity $\mathcal{E}(\mathcal{H}) - \mathcal{E}(\mathcal{H} \triangleleft e) = 2$ and $|e| = 2$ equality characterization, the Day–So partitioned matrix nuclear-norm equality theorem (`Matrix.nuclearNorm_add_eq_nuclearNorm_fromBlocks_iff`), the positive semidefinite zero-diagonal lemma (`Matrix.PosSemidef.diag_eq_zero_iff`), weak-cut monotonicity $\mathcal{E}(\mathcal{H} \triangleleft F) \le \mathcal{E}(\mathcal{H})$, strict energy decrease $\mathcal{E}(\mathcal{H} \triangleleft (e, e \setminus \{v\}, \{v\})) < \mathcal{E}(\mathcal{H})$ with hypertree and degree-$1$ corollaries, and all three edge-division phenomena in Example 6.8 (`completeUniform 5 4`, `completeQuadripartiteFour`, and `bridgedTwoCompleteFiveThree`).
6. **`UpperBounds.lean`, `CompleteBipartite.lean`, `LowerBounds.lean`, `DeterminantBounds.lean` (Section 7 — Sharp Upper & Lower Bounds)**:
   - Formalizes the McClelland–Zagreb and Koolen–Moulton upper bounds (Theorems 21 and 22, with the $K_3^{[3]}$ counterexample and amended equality characterization), the degree interval $(s - 1)\delta \le \lambda_1 \le (r - 1)\Delta$ (Lemma 23) and regular uniform bound (Corollary 24), the complete-bipartite-plus-isolated-vertices characterization (`IsAtMostOneCompleteBipartite`) of $\mathcal{E}(\mathcal{H})^2 \ge 2 \sum \lambda_i^2$ (Lemma 25) and $\mathcal{E}(\mathcal{H}) \ge \sqrt{2n(s - 1)d(\mathcal{H})}$ (Theorem 26), the Zagreb lower bound (Theorem 27, with the $K_2$ counterexample and both $n$- and $(n - 1)$-denominator sharp characterizations), the comparison chains of Remark 7.2 with $3$-uniform benchmarks, the spectral-radius lower bound (Theorem 28), Lemma 29, the determinant AM-GM lower bound (Lemma 30, with exact $|\lambda_i| = |\lambda_j|$ characterization and $2 K_2$ witness), the determinant-augmented bounds (Theorems 31–33), and all four parts of Remark 7.3 including the $8$-vertex, $9$-edge counterexample `detCounterexampleEight` ($|\det \mathbf{A}| = 252$, $\sum \lambda_i^2 = 254 > 253 > 224 > 56 \cdot 252^{1/4}$).

## Source-to-Lean Correspondence

All declarations below reside inside `namespace Papers.arxiv_2106_07042`.

| Paper Item (`Energia_hipergrafos.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2 Preliminaries (lines 111–136) & Def. 7.1 (line 721) | `Defs.lean`, `Energy.lean` | `Hypergraph.coRank`, `completeUniform`, `HasIsolatedEdges`, `avgDegree`, `zagrebIndex`, `setDegree`, `adjMatrix`, `mulVec_adjMatrix_apply`, `charpoly`, `adjEigenvalues`, `adjSpectralRadius_eq_maxEigenvalue`, `energy`, `toMultiHypergraph` |
| Sec. 3 Def. 3.1, Ex. 3.2 (Fig. 1), Lem. 1, Thm. 2, Cors. 3–4 (lines 139–284) | `Hyperstar.lean` | `SimpleGraph.powerHypergraph`, `Hypergraph.hyperstar`, `IsHyperstar`, `eq_of_incEdges_eq_of_mulVec_adjMatrix`, `hyperstar_charpoly`, `hyperstar_roots_charpoly`, `hyperstar_energy`, `IsHyperstar.extremal_energy`, `hyperstar_four_three_strict_bounds` |
| Sec. 4 Defs. 4.1 & 4.3, Exs. 4.2 & 4.4, Props. 5–6, Lem. 7, Rem. 4.5, Thms. 8–9 (lines 293–399) | `Defs.lean`, `Energy.lean`, `NeverOdd.lean` | `energy_eq_two_mul_sum_pos_eigenvalues`, `exists_int_of_eval_charpoly_rat_eq_zero`, `roots_charpoly_boxProd`, `orderedProd`, `roots_charpoly_orderedProd`, `exists_even_int_of_energy_eq_rat`, `energy_ne_two_pow_mul_odd_rpow`, `twoEdgeThreeGraph`, `singleEdgeThreeGraph` |
| Sec. 5 Defs. 5.1–5.2, Thm. 10, Lem. 11, Thm. 12, Ex. 5.3 (lines 406–491) | `Deletion.lean`, `DeletionWitnesses.lean` | `MultiHypergraph.deleteVertex_energy_le`, `Hypergraph.deleteVertexMulti_energy_le`, `shrinkDeleteVertex_energy_le`, `not_forall_shrinkDeleteVertex_energy_le`, `abs_energy_sub_deleteEdge_energy_le`, `completeUniform_five_three_deleteEdge_energy_lt`, `completeTripartiteThree_energy_lt_deleteEdge`, `bridgedTwoCompleteFiveThree_energy_eq_deleteEdge_zero` |
| Sec. 6 Def. 6.1, Ex. 6.2 (Fig. 2), Rem. 6.3, Thm. 13, Lem. 14, Rem. 6.4 (lines 495–611) | `Division.lean` | `MultiHypergraph.divideEdges`, `Hypergraph.divideEdges`, `divideEdge`, `figEx3Hypergraph`, `Matrix.bipartiteOnesBlock`, `abs_energy_sub_divideEdge_energy_le`, `abs_energy_sub_divideEdge_energy_of_isolated`, `abs_energy_sub_divideEdge_energy_eq_iff_ncard_eq_two` |
| Sec. 6 Defs. 6.5–6.6, Thm. 15, Thm. 16, Lem. 17, Thm. 18, Cor. 19, Rem. 6.7, Cor. 20, Ex. 6.8 (lines 614–714) | `WeakCut.lean`, `DivisionWitnesses.lean` | `Matrix.nuclearNorm_add_eq_nuclearNorm_fromBlocks_iff`, `Matrix.PosSemidef.diag_eq_zero_iff`, `Hypergraph.IsWeakCut.divideEdges_energy_le`, `IsWeakCut.divideEdge_singleton_energy_lt`, `IsHypertree.divideEdge_singleton_energy_lt`, `divideEdge_singleton_energy_lt_of_degree_eq_one`, `completeUniform_five_four_divideEdge_energy_lt`, `completeQuadripartiteFour_energy_lt_divideEdge_energy`, `bridgedTwoCompleteFiveThree_energy_eq_divideEdge_zero` |
| Sec. 7 Thms. 21–22, Lem. 23, Cor. 24 (lines 727–792) | `UpperBounds.lean` | `energy_le_sqrt_order_mul_maxRank_sub_one_mul_zagrebIndex`, `energy_le_sqrt_order_mul_size_mul_maxRank_sq_sub_mul_maxDegree`, `energy_eq_sqrt_order_mul_maxRank_sub_one_mul_zagrebIndex_iff`, `energy_le_maxEigenvalue_add_sqrt`, `energy_eq_maxEigenvalue_add_sqrt_iff`, `maxEigenvalue_mem_Icc_degree_bounds`, `IsUniform.energy_le_of_isRegularOfDegree` |
| Sec. 7 Lem. 25, Thms. 26–28, Rem. 7.2, Lem. 29 (lines 800–902) | `CompleteBipartite.lean`, `LowerBounds.lean` | `IsAtMostOneCompleteBipartite`, `two_mul_sum_adjEigenvalues_sq_le_energy_sq`, `energy_sq_eq_two_mul_sum_adjEigenvalues_sq_iff`, `sqrt_two_mul_order_mul_coRank_sub_one_mul_avgDegree_le_energy`, `sqrt_two_mul_coRank_sub_one_sq_div_order_mul_zagrebIndex_le_energy`, `energy_eq_sqrt_two_mul_coRank_sub_one_sq_div_order_sub_one_mul_zagrebIndex_iff`, `avgDegreeLowerBound_le_zagrebLowerBound_of_div_ge`, `sqrt_two_mul_order_div_order_sub_one_mul_maxEigenvalue_sq_le_energy` |
| Sec. 7 Lem. 30, Thms. 31–33, Rem. 7.3 (lines 905–991) | `DeterminantBounds.lean` | `sum_adjEigenvalues_sq_add_mul_abs_adjDet_rpow_le_energy_sq`, `energy_sq_eq_sum_adjEigenvalues_sq_add_mul_abs_adjDet_rpow_iff`, `sqrt_order_mul_coRank_sub_one_mul_avgDegree_add_adjDet_le_energy`, `sqrt_coRank_sub_one_sq_div_order_mul_zagrebIndex_add_adjDet_le_energy`, `sqrt_order_div_sub_one_mul_maxEigenvalue_sq_add_adjDet_le_energy`, `adjDet_bound_le_two_mul_sum_sq_of_exists_zero_eigenvalue`, `two_mul_sum_sq_le_adjDet_bound_of_isUniform_two`, `detCounterexampleEight_adjDet_bound_chain`, `two_mul_sum_sq_le_adjDet_bound_of_maxRank_maxDegree_le` |
