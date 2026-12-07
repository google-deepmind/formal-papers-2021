# Lower Bounds for the $\mathcal{A}_{\alpha}$-Spectral Radius of Uniform Hypergraphs (`arXiv:2109.03507v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peng-Li Zhang and Xiao-Dong Zhang, *"Lower bounds for the $\mathcal{A}_{\alpha}$-spectral radius of uniform hypergraphs"*, `arXiv:2109.03507v1` (2021), inside `namespace Papers.arxiv_2109_03507`.

## Formalization Notes

The following minor statement and intermediate-step discrepancies were noted while formalizing `main.tex` (`arXiv:2109.03507v1`). None of them affect the main spectral lower bounds of the paper; in each case both a machine-checked counterexample to the literal side clause or intermediate step and the sharp amended statement are proved inside `namespace Papers.arxiv_2109_03507`.

1. **Equality clause in Lemma 2.7 (`main.tex` lines 360–364)**:
   - **Preprint statement**: For nonnegative real numbers $y_1, \dots, y_n$ ($n \ge 2$), $\frac{1}{n}\sum_{i=1}^n y_i - (y_1 \cdots y_n)^{1/n} \ge \frac{1}{n(n-1)}\sum_{1 \le i < j \le n}(\sqrt{y_i} - \sqrt{y_j})^2$, with equality if and only if $y_1 = \dots = y_n$.
   - **Discrepancy & counterexamples**: The inequality itself holds unconditionally for all $n \ge 2$ and $y_i \ge 0$ (`arith_sub_geom_ge_sum_sq_sqrt`), which is the direction used in Section 4 (Lemma 4.14). In the auxiliary equality clause, when $n = 2$ both sides equal $\frac{1}{2}(\sqrt{y_1} - \sqrt{y_2})^2$ identically (witnessed at $y = (1, 4)$ in `square_inequality_eq_counterexample_n_eq_two`), and for $n \ge 3$ equality also holds whenever at most one $y_i$ is nonzero (witnessed at $n = 3$, $y = (1, 0, 0)$ in `square_inequality_eq_counterexample_three_nonneg`).
   - **Formalization**: In `Preliminaries.lean`, `arith_sub_geom_eq_sum_sq_sqrt_iff_of_pos` proves that for $n \ge 3$ and strictly positive $y_i > 0$, equality holds if and only if all $y_i$ are equal, and `arith_sub_geom_eq_sum_sq_sqrt_iff_of_nonneg` characterizes all nonnegative equality cases.

2. **Sign hypothesis in Lemma 2.8 (`main.tex` lines 366–370)**:
   - **Preprint statement**: For arbitrary real numbers $y_1, \dots, y_n$ ($n \ge 2$), $\frac{1}{n}\sum_{i=1}^n y_i^n \ge \left(\frac{1}{n}\sum_{i=1}^n y_i\right)^n$, with equality if and only if $y_1 = \dots = y_n$.
   - **Discrepancy & counterexample**: Because $t \mapsto t^n$ is convex on all of $\mathbb{R}$ only when $n$ is even, the inequality fails for odd $n \ge 3$ when negative entries are allowed: for $n = 3$ and $y = (-2, 0, 0)$, $\frac{1}{3}\sum_{i=1}^3 y_i^3 = -\frac{8}{3} < -\frac{8}{27} = \left(\frac{1}{3}\sum_{i=1}^3 y_i\right)^3$ (`jensen_pow_counterexample_neg_odd`). Section 4 (Lemma 4.19) applies this lemma exclusively to coordinates $x_i \ge 0$ of a nonnegative unit vector.
   - **Formalization**: `Preliminaries.lean` proves both the nonnegative version for all $n \ge 2$ (`jensen_pow_div_le_of_nonneg`, `jensen_pow_div_eq_iff_of_nonneg`) and the arbitrary-real version for even $n \ge 2$ (`jensen_pow_div_le_of_even`, `jensen_pow_div_eq_iff_of_even`).

3. **Endpoint $\alpha = 0$ in Corollary 4.8 (`main.tex` lines 842–852)**:
   - **Preprint statement**: Under the standing range $0 \le \alpha < 1$, for a connected $k$-uniform hypergraph $G$ ($k \ge 3$) and vertices $i, j$ with $d_i > d_j$, the second step of the displayed chain asserts strict inequality (`>`) when replacing $2 / (d_i^{\frac{k}{k-1}} + d_j^{\frac{k}{k-1}})$ by $1 / d_i^{\frac{k}{k-1}}$ inside the $\frac{\alpha}{cn}$-weighted term.
   - **Discrepancy & counterexample**: At $\alpha = 0$, the prefactor $\frac{\alpha}{cn}$ vanishes so the two right-hand expressions coincide (witnessed on the connected $3$-uniform hypergraph `tightTwoEdgeWitness` with $i = 0$, $j = 2$, $d_0 = 2 > 1 = d_2$, and $\alpha = 0$ in `two_distinct_vertices_strict_step_counterexample_alpha_zero`).
   - **Formalization**: `MainTheorems.lean` proves the weak inequality across the full range $0 \le \alpha < 1$ (`alphaSpectralRadius_sub_avg_ge_two_vertices`) and the strict inequality for $0 < \alpha < 1$ (`alphaSpectralRadius_sub_avg_gt_two_vertices_of_pos`).

4. **Intermediate Chebyshev normalization in Remark 4.21 (`main.tex` lines 1112–1121, following Theorem 4.20)**:
   - **Preprint statement**: Line 1114 writes $\sum_{i \in S} d_i (a_i + k - 1)^k \ge \left(\sum_{i \in S} d_i\right)\left(\sum_{i \in S} (a_i + k - 1)^k\right) \ge k^k \sum_{i \in S} d_i$, attributing the first inequality to the rearrangement/Chebyshev inequality without the $\frac{1}{|S|}$ factor.
   - **Discrepancy & counterexample**: Whenever $|S| \ge 2$ and $\sum_{i \in S} d_i > 0$, omitting $\frac{1}{|S|}$ makes the middle product exceed the left-hand side: on the connected $3$-uniform hypergraph `tightTwoEdgeWitness` with $S = \{0, 1\}$ ($d_0 = d_1 = 2$, $a_0 = a_1 = 1$), the left-hand side is $108$ while the unnormalized middle product is $216$ (`remark_kpow_unnormalized_step_counterexample`).
   - **Formalization**: `ConvexityBounds.lean` proves both the $\frac{1}{|S|}$-normalized Chebyshev step (`chebyshev_kpow_degree_div_card_le`) and the unconditional outer inequality $\sum_{i \in S} d_i (a_i + k - 1)^k \ge k^k \sum_{i \in S} d_i$ (`sum_degree_mul_kpow_ge_pow_mul_sum_degree`, via Bernoulli's and Hölder's inequalities), establishing `main3_bound_nonneg` and `alphaSpectralRadius_ge_main3_ge_avg` across the full generality of the remark.

## Source & Attribution

- **Title**: *Lower bounds for the $\mathcal{A}_{\alpha}$-spectral radius of uniform hypergraphs*
- **Author(s)**: Peng-Li Zhang, Xiao-Dong Zhang
- **Copyright**: Copyright © 2021 Peng-Li Zhang, Xiao-Dong Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.03507 (`arXiv:2109.03507`, `arXiv:2109.03507v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and mathematical remarks across Sections 1–4 of `arXiv:2109.03507v1` are formalized on canonical `TauCeti.UniformHypergraph k V`, `Hypergraph V`, and `Hypermatrix k V ℝ` carriers and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture hypotheses. Four minor statement and intermediate-step discrepancies in the preprint are documented with machine-checked counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2109_03507.lean`: Root re-export module for `Papers.arxiv_2109_03507`.
- `Papers/arxiv_2109_03507/Defs.lean`: Hypergraph degree, complement, strong and weak independence ($\alpha_s(G)$, $\alpha(G)$), Berge's inequality $\chi(G)\alpha(G) \ge n$, clique duality $\omega(\overline{G}) = \alpha(G)$, vertex cuts ($\nu(G)$), the convex-combination tensor $\mathcal{A}_{\alpha}(G) = \alpha \mathcal{D}(G) + (1 - \alpha)\mathcal{A}(G)$ and spectral radius $\rho_{\alpha}(G)$, Shao's hypergraph direct product $G \times H$, and Kronecker decompositions for $\mathcal{D}$, $\mathcal{A}$, $\mathcal{L}$, and $\mathcal{A}_{\alpha}$.
- `Papers/arxiv_2109_03507/Preliminaries.lean`: Nonsymmetric Perron–Frobenius theorem (via Brouwer's fixed-point theorem), symmetric weakly irreducible Perron–Frobenius uniqueness, Qi's Rayleigh–Ritz maximization on the nonnegative $\ell_k$ unit sphere, Kronecker and Shao general tensor product identities, Li–Cooper–Chang's quadratic square-root AM–GM refinement, power-mean Jensen inequalities, and comonotone Chebyshev, Hölder, and Bernoulli degree inequalities.
- `Papers/arxiv_2109_03507/DirectProduct.lean`: Connectedness of $G \times H$ for $k \ge 3$ (with a $k = 2$ sharpness witness), Laplacian and $\mathcal{A}_{\alpha}$-eigenpair transfer for $G \times H$ when $H$ is $d$-regular, $\rho_{\alpha}(G \times K_k^k) = (k - 1)!\,\rho_{\alpha}(G)$, Kang–Liu–Shan's $\alpha = 0$ product identity without connectivity, and spectral-radius invariance under the disjoint double copy $G^* = G \cup G'$.
- `Papers/arxiv_2109_03507/RefinedLemmas.lean`: Average-degree bound $\rho_{\alpha}(G) \ge km / n$ and regularity equality characterization, canonical Hölder test vectors, and the three strong independent set lower bounds on $\rho_{\alpha}(G) - km / n$ together with the $\alpha_s(G)$ corollary.
- `Papers/arxiv_2109_03507/MainTheorems.lean`: Primary subset degree-power lower bound on $\rho_{\alpha}(G) - km / n$ via $G \times K_k^k$, excess nonnegativity and constant-degree characterization, whole-vertex-set specialization, Kang–Liu–Shan's $\alpha = 0$ bound and regularity characterization, two-vertex, extremal-degree ($\Delta, \delta$), $\alpha(G)$, $\chi(G)$, $\omega(\overline{G})$, $\nu(G)$, transversal, and dominating-set corollaries, and the unconditional $(\Delta, \delta)$ lower bound via $G^* = G \cup G'$ with adjacency comparisons.
- `Papers/arxiv_2109_03507/ConvexityBounds.lean`: General subset quadratic square-root AM–GM and $k$-th power Jensen lower bounds on $\rho_{\alpha}(G) - km / n$, whole-vertex-set corollaries, signless Laplacian $\rho(\mathcal{Q}(G))$ and odd-colorable Laplacian $\rho(\mathcal{L}(G))$ bounds, dominance of the first main bound over the quadratic and $k$-th power bounds, and combinatorial subset specializations.
