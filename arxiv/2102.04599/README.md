# On the Minimax Spherical Designs (`arXiv:2102.04599`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Weibo Fu, Guanyang Wang, and Jun Yan, *"On the minimax spherical designs"* (`arXiv:2102.04599`, *Random Structures & Algorithms* 61(4), 2022, 680–701, DOI `https://doi.org/10.1002/rsa.21087`).

## Formalization Notes

The notes below record minor typographical, boundary-dimension, normalization, and constant discrepancies identified in the compiled LaTeX source `journal_submission.tex` (`arXiv:2102.04599`). Every item below is accompanied by a counterexample theorem proved under standard Lean axioms together with the corresponding amended theorem in `namespace Papers.arxiv_2102_04599`.

---

### 1. Subscript Transposition in Theorem 2.7 (`journal_submission.tex:955`)

- **Source statement** (`journal_submission.tex:955`): In the final bullet of Theorem 2.7, under the case *"When $p = 3$ and $n = 4$"*, the displayed minimum energy is written $\mathcal{E}_{3,4} = \sqrt{5}$.
- **Note**: Throughout the paper (equation (1.1), `journal_submission.tex:59`), the first subscript of $\mathcal{E}_{n,p}$ is the number of points $n$ and the second subscript is the ambient dimension $p$. When $n = 3$ and $p = 4$, $n \le p$ holds, so Proposition 2.2 gives $\mathcal{E}_{3,4} = \sqrt{3} \ne \sqrt{5}$. The intended quantity in the $p = 3, n = 4$ bullet (proved in Proposition 2.6) is $\mathcal{E}_{4,3} = \sqrt{5}$.
- **Lean counterexample (standard Lean axioms)**: `Papers.arxiv_2102_04599.minimalEnergy_three_four_ne_sqrt_five` (`Papers/arxiv_2102_04599/Case3Classification.lean`).
- **Lean amended theorems**: `Papers.arxiv_2102_04599.minimalEnergy_four_three` and `Papers.arxiv_2102_04599.exact_minimax_spherical_designs` (`Papers/arxiv_2102_04599/Case3Classification.lean`).

---

### 2. Degenerate Dimension $p = 1$ in Lemma 3.1 (`journal_submission.tex:978`)

- **Source statement** (`journal_submission.tex:975`–`982`): Lemma 3.1 states for $v = (v_1, \dots, v_p) \sim \operatorname{Unif}(S^{p-1})$ without restricting $p \ge 2$ that $v_1$ has Lebesgue probability density $f(s) = (1 - s^2)^{p/2 - 3/2} / \operatorname{Beta}((p - 1)/2, 1/2)$ on $(-1, 1)$ and $\mathbb{E}[\lvert v \cdot u \rvert] = \Gamma(p/2) / (\sqrt{\pi}\,\Gamma((p+1)/2))$.
- **Note**: At $p = 1$, $S^0 = \{-1, 1\}$ is discrete, so $v_1$ follows the Rademacher law $\frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1$, which is singular with respect to Lebesgue measure on $\mathbb{R}$ (and $\operatorname{Beta}(0, 1/2)$ has a pole at $0$). The continuous density formula holds for all $p \ge 2$, while the expected projection identity $\mathbb{E}[\lvert v \cdot u \rvert] = \Gamma(p/2) / (\sqrt{\pi}\,\Gamma((p+1)/2))$ remains valid for all $p \ge 1$ (evaluating to $1$ at $p = 1$).
- **Lean counterexample (standard Lean axioms)**: `Papers.arxiv_2102_04599.not_hasPDF_firstCoord_uniformSphereMeasure_one` (with exact Rademacher pushforward `Papers.arxiv_2102_04599.map_firstCoord_uniformSphereMeasure_one`, `Papers/arxiv_2102_04599/Asymptotics.lean`).
- **Lean amended theorems**: `Papers.arxiv_2102_04599.hasPDF_firstCoord_uniformSphereMeasure`, `Papers.arxiv_2102_04599.pdf_firstCoord_uniformSphereMeasure` ($p \ge 2$), and `Papers.arxiv_2102_04599.integral_abs_inner_uniformSphereMeasure` ($p \ge 1$) (`Papers/arxiv_2102_04599/Asymptotics.lean`).

---

### 3. Degenerate Dimension $p = 1$ in Lemma 3.2 (`journal_submission.tex:1005`)

- **Source statement** (`journal_submission.tex:1003`–`1008`): Lemma 3.2 (citing Bourgain–Lindenstrauss, 1988 and Kuijlaars–Saff, 1998) states for positive integers $n, p$ without excluding $p = 1$ that $S^{p-1}$ can be partitioned into $n$ equal-area regions $\mathcal{R}_1, \dots, \mathcal{R}_n$ of diameter bounded by $C_p n^{-1/p}$.
- **Note**: When $p = 1$, $S^0 = \{-1, 1\}$ has only two points, so every subset has normalized uniform measure in $\{0, 1/2, 1\}$; hence no $n$ subsets can each have normalized measure $1/n$ for any $n \ge 3$ (the cited constructions work on $S^{p-1} \subset \mathbb{R}^p$ for $p \ge 2$, i.e., spheres of intrinsic dimension $d = p - 1 \ge 1$). Note that Theorem 3.3 still holds for all $p \ge 1$ because $\mathcal{E}_{n,1} / n = 1 = \gamma_1$ identically.
- **Lean counterexamples (standard Lean axioms)**: `Papers.arxiv_2102_04599.not_exists_equalMeasure_unitSphere_one` and `Papers.arxiv_2102_04599.not_exists_isAreaRegularSpherePartition_one` (`Papers/arxiv_2102_04599/Asymptotics.lean`).
- **Lean amended theorems**: `Papers.arxiv_2102_04599.exists_areaRegularSpherePartition_euclidDiam_le`, `Papers.arxiv_2102_04599.exists_areaRegularSpherePartition_euclidDiam_le_sharp`, `Papers.arxiv_2102_04599.exists_disjoint_areaRegularSpherePartition_euclidDiam_le` ($p \ge 2$), and `Papers.arxiv_2102_04599.minimalEnergy_div_asymptotics` ($p \ge 1$) (`Papers/arxiv_2102_04599/Asymptotics.lean`).

---

### 4. Orthogonal-Regime Average Energy in Conjecture 1 Discussion (`journal_submission.tex:1121`)

- **Source statement** (`journal_submission.tex:1119`–`1121`): Defining $R_p(n) := \mathcal{E}_{n,p} / n$, the paragraph following Conjecture 1 remarks: *"Firstly, the first $p$ terms of $R_p(n)$ equals exactly $1$, while its limit equals $\frac{\Gamma(p/2)}{\sqrt{\pi}\Gamma((p+1)/2)} < 1$."*
- **Note**: By Proposition 2.2, $\mathcal{E}_{n,p} = \sqrt{n}$ for $1 \le n \le p$, so $R_p(n) = \mathcal{E}_{n,p} / n = 1 / \sqrt{n}$ for $1 \le n \le p$. Thus $R_p(1) = 1$, whereas for $2 \le n \le p$ one has $R_p(n) = 1 / \sqrt{n} < 1$ (matching the paper's own value $R_3(3) = \sqrt{3}/3$ two sentences later on the same line). In particular, $R_p(n)$ is strictly decreasing across $1 \le n \le p$, which continues to support Conjecture 1.
- **Lean counterexample (standard Lean axioms)**: `Papers.arxiv_2102_04599.averageEnergy_two_two_ne_one` (`Papers/arxiv_2102_04599/Asymptotics.lean`).
- **Lean amended theorems**: `Papers.arxiv_2102_04599.averageEnergy_one`, `Papers.arxiv_2102_04599.averageEnergy_eq_inv_sqrt_of_le`, and `Papers.arxiv_2102_04599.strictAntiOn_averageEnergy_Icc` (`Papers/arxiv_2102_04599/Asymptotics.lean`).

---

### 5. Omitted Regime Condition in Proposition 4.1 (`journal_submission.tex:1147`–`1150`)

- **Source statement** (`journal_submission.tex:1147`–`1150`): Proposition 4.1 states that for arbitrary positive integers $n, p > 0$,
  $$\sqrt{\frac{2}{\pi(p+1)}} \le \frac{\min_{\{x_1,\dots,x_n\} \in (S^{p-1})^n} \max_{v \in S^{p-1}} \lVert X v \rVert_1}{n} \le \sqrt{\frac{5}{4p}}.$$
- **Note**: Proposition 4.1 is deduced from Theorem 3.4, which assumes $n > p$. While the lower bound $\sqrt{2 / (\pi(p+1))} < \mathcal{E}_{n,p} / n$ holds unconditionally for all $n, p \ge 1$, when $1 \le n \le p$ one has $\mathcal{E}_{n,p} / n = 1 / \sqrt{n}$, which exceeds $\sqrt{5 / (4p)}$ whenever $5n < 4p$ (for instance at $n = 1, p = 2$, where $1 > \sqrt{5/8}$). Across all $n, p \ge 1$, the upper bound holds if and only if $4p \le 5n$ (and strictly whenever $n > p$).
- **Lean counterexample (standard Lean axioms)**: `Papers.arxiv_2102_04599.not_l1Pca_arbitrary_dim_upper_one_two` (`Papers/arxiv_2102_04599/Applications.lean`).
- **Lean amended theorems**: `Papers.arxiv_2102_04599.l1Pca_arbitrary_dim_lower` (unconditional lower bound for all $n, p \ge 1$), `Papers.arxiv_2102_04599.l1Pca_arbitrary_dim_upper_iff` (exact characterization $4p \le 5n$), `Papers.arxiv_2102_04599.l1Pca_arbitrary_dim_strict_bounds` ($p < n$), and `Papers.arxiv_2102_04599.l1Pca_arbitrary_dim_bounds` ($4p \le 5n$) (`Papers/arxiv_2102_04599/Applications.lean`).

---

### 6. Unit-Ball Normalization and Intrinsic Sphere Dimension in Theorem 4.2 (`journal_submission.tex:1162`–`1168`)

- **Source statement** (`journal_submission.tex:1162`–`1168`): Reformulating Theorem 24 of Brauchart, Saff, Sloan, and Womersley (*Math. Comp.* 83(290), 2014), Theorem 4.2 writes for points $(u_1, \dots, u_n) \in (S^{p-1})^n$ jittered-sampled from an area-regular partition and $s \in (p/2, p/2 + 1)$:
  $$\frac{\beta'}{n^{s/p}} \le \sqrt{\mathbb{E}\!\left(\sup_{f \in \mathbb{H}^s(S^{p-1})} \left(\frac{1}{n}\sum_{i=1}^n f(u_i) - I(f)\right)^2\right)} \le \frac{\beta}{n^{s/p}}.$$
- **Note**: Two conventions from Brauchart–Saff–Sloan–Womersley (who work on the unit ball of $\mathbb{H}^s(\mathbb{S}^d)$ over the $d$-dimensional sphere $\mathbb{S}^d \subset \mathbb{R}^{d+1}$) are conflated in the reformulation:
  1. **Omitted unit-ball constraint**: Because $f \mapsto \frac{1}{n}\sum_{i=1}^n f(u_i) - I(f)$ is $1$-homogeneous, taking the supremum over the entire linear space $\mathbb{H}^s(S^{p-1})$ instead of the unit ball $\{f \in \mathbb{H}^s(S^{p-1}) : \lVert f \rVert_{\mathbb{H}^s} \le 1\}$ yields $+\infty$ for every $p \ge 2$, $n \ge 1$, $s \in \mathbb{R}$, and configuration $u$ (witnessed by rescaling the nonnegative polynomial $\prod_{i=1}^n \lVert x - u_i \rVert^2$).
  2. **Ambient dimension $p$ in place of intrinsic dimension $d = p - 1$**: In Brauchart–Saff–Sloan–Womersley Theorem 24, the Sobolev embedding threshold and optimal QMC exponent on $S^{p-1}$ use the intrinsic manifold dimension $d = p - 1$: $s \in ((p - 1)/2, (p - 1)/2 + 1)$ and $n^{-s/(p - 1)}$ (under cell diameter $O(n^{-1/(p - 1)})$). At $p = 2$ ($S^1$, $d = 1$) and $s = 7/4 \in (p/2, p/2 + 1) = (1, 2)$, unit-ball functions in $\mathbb{H}^{7/4}(S^1)$ are uniformly Lipschitz on $S^1$, so equal-arc jittered QMC achieves root-mean-square worst-case error $O(n^{-1}) = o(n^{-7/8}) = o(n^{-s/p})$, providing a counterexample to the literal lower bound $\beta' n^{-s/p}$.
- **Lean counterexamples (standard Lean axioms)**: `Papers.arxiv_2102_04599.not_bddAbove_unnormalized_sphereSobolev_error`, `Papers.arxiv_2102_04599.exists_circle_qmcRmse_seven_quarters_le`, and `Papers.arxiv_2102_04599.not_qmc_literal_dim_exponent_lower_bound` (`Papers/arxiv_2102_04599/Applications.lean`; see also `Quadrature.not_qmcJitteredRmse_upper_bound_circle_sobolev_two` in `PaperLib/NumericalAnalysis/SphericalDesign/QmcDesignError.lean` showing failure of the upper rate $N^{-s/d}$ once $s \ge d/2 + 1$).
- **Lean amended theorems**: `Papers.arxiv_2102_04599.qmc_design_sobolev_error_bounds`, `Papers.arxiv_2102_04599.exists_asymptotic_minimax_qmc_design`, and `Papers.arxiv_2102_04599.exists_deterministic_minimax_qmc_nodes` (`Papers/arxiv_2102_04599/Applications.lean`).

---

### 7. Polar-Cap Diameter Order and Test-Integral $\pi$ Factors in Example 1 (`journal_submission.tex:1173`, `1191`–`1192`)

- **Source statement** (`journal_submission.tex:1173` and `1189`–`1194`):
  1. For $S^2 \subset \mathbb{R}^3$ partitioned into $n = m^2$ pieces by dividing both $z \in [-1, 1]$ and longitude $\theta \in [0, 2\pi]$ into $m$ equal intervals (written $n = (k+1)^2$ in the prose, with $k$ intervals producing $k^2$ cells or $k+1$ intervals producing $(k+1)^2$ cells), line 1173 states that *"each piece has diameter less than $4\pi n^{-1/2}$"*.
  2. Lines 1191–1193 state the analytical spherical surface integrals of $f_1(x) = x_1^2$, $f_2(x) = 1 / \lVert x - (1, 1, 1) \rVert$, and $f_3(x) = \exp(x_1 - x_2)$ on $S^2$ as:
     $$\int_{S^2} f_1(x)\,\sigma(dx) = \frac{4\pi^2}{3}, \qquad \int_{S^2} f_2(x)\,\sigma(dx) = \frac{4\pi^2}{\sqrt{3}}, \qquad \int_{S^2} f_3(x)\,\sigma(dx) = 2^{3/2}\pi\sinh(\sqrt{2}).$$
- **Note**:
  1. **Polar-cap chordal diameter**: On the polar latitude band $z \in [-1, -1 + 2/m]$, the circular rim at $z = -1 + 2/m$ has radius $\sqrt{1 - (-1 + 2/m)^2} = \sqrt{4/m - 4/m^2}$, so the chordal distance from the South pole $(0, 0, -1)$ to $(\sqrt{4/m - 4/m^2}, 0, -1 + 2/m)$ equals $\sqrt{(4/m - 4/m^2) + 4/m^2} = 2 / \sqrt{m} = 2 n^{-1/4}$. For all $m \ge 40$ ($n \ge 1600$, including the numerical range $n \in [10^4, 10^6]$), $2 / \sqrt{m} > 4\pi / m = 4\pi n^{-1/2}$. Nevertheless, every cell has chordal diameter at most $(4 + 2\pi) / \sqrt{m} = (4 + 2\pi) n^{-1/4} \to 0$, so jittered and deterministic selections from this equal-area grid are indeed asymptotically minimax spherical designs of $S^2$ as $m \to \infty$.
  2. **Extraneous $\pi$ factors in $f_1$ and $f_2$**: With respect to the standard unnormalized surface area measure $\sigma$ on $S^2$ of total area $4\pi$ (the normalization confirmed by the third integral $\int_{S^2} \exp(x_1 - x_2)\,d\sigma = 2\pi \int_{-1}^1 e^{\sqrt{2}t}\,dt = 2^{3/2}\pi\sinh(\sqrt{2})$), one has $\int_{S^2} x_1^2\,d\sigma = \frac{4\pi}{3}$ and $\int_{S^2} \lVert x - (1,1,1)\rVert^{-1}\,d\sigma = 2\pi \int_{-1}^1 (4 - 2\sqrt{3}t)^{-1/2}\,dt = \frac{4\pi}{\sqrt{3}}$, without the extra factor of $\pi$ printed in lines 1191–1192.
- **Lean counterexamples (standard Lean axioms)**: `Papers.arxiv_2102_04599.two_div_sqrt_le_euclidDiam_polar_cell`, `Papers.arxiv_2102_04599.four_pi_div_lt_euclidDiam_latLonGridPartition`, `Papers.arxiv_2102_04599.integral_toSphere_sq_firstCoord_ne`, and `Papers.arxiv_2102_04599.integral_toSphere_inv_norm_sub_ones_ne` (`Papers/arxiv_2102_04599/SphereExample.lean`).
- **Lean amended theorems**: `Papers.arxiv_2102_04599.isAreaRegularSpherePartition_latLonGridPartition`, `Papers.arxiv_2102_04599.euclidDiam_latLonGridPartition_le`, `Papers.arxiv_2102_04599.tendsto_latLonGridPartition_asymptotic_minimax`, `Papers.arxiv_2102_04599.integral_toSphere_sq_firstCoord`, `Papers.arxiv_2102_04599.integral_toSphere_inv_norm_sub_ones`, and `Papers.arxiv_2102_04599.integral_toSphere_exp_sub` (`Papers/arxiv_2102_04599/SphereExample.lean`).

## Source & Attribution

- **Title**: *On the minimax spherical designs*
- **Author(s)**: Weibo Fu, Guanyang Wang, Jun Yan
- **Copyright**: Copyright © 2022 Weibo Fu, Guanyang Wang, Jun Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.04599 (`arXiv:2102.04599v2`); Random Structures & Algorithms (`https://doi.org/10.1002/rsa.21087`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All mathematical definitions, lemmas, propositions, theorems, corollaries, and examples from the compiled LaTeX source (`journal_submission.tex`) are formalized in `namespace Papers.arxiv_2102_04599`:

- **Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - **Section 1 & Section 2 (Exact Minimax Spherical Designs)**: spherical projection energies (`Papers.arxiv_2102_04599.directionalEnergy`, `Papers.arxiv_2102_04599.maxEnergy`, `Papers.arxiv_2102_04599.minimalEnergy`, `Papers.arxiv_2102_04599.IsMinimaxSphericalDesign`), discrete sign-hypercube reformulation (`Papers.arxiv_2102_04599.maxEnergy_eq_discreteEnergy`), orthogonal regime $n \le p$ (`Papers.arxiv_2102_04599.minimalEnergy_eq_sqrt_iff_le`), planar cosine-sum optimization and complete $S^1$ design classification $\mathcal{E}_{n,2} = (\sin(\pi/(2n)))^{-1}$ (`Papers.arxiv_2102_04599.isMaxOn_cosSum_angleSimplex`, `Papers.arxiv_2102_04599.minimalEnergy_two_right`, `Papers.arxiv_2102_04599.isMinimaxSphericalDesign_two_iff_so2`), first- and second-order Riemannian tangent optimality conditions (`Papers.arxiv_2102_04599.exists_convex_comb_signedSum_eq_zero`, `Papers.arxiv_2102_04599.not_isLocalMin_of_second_order_descent`), and the full $(S^2)^4$ local-minimum classification and global exact value $\mathcal{E}_{4,3} = \sqrt{5}$ (`Papers.arxiv_2102_04599.isCubeType_or_isTriangularPyramidType_of_isLocalMin`, `Papers.arxiv_2102_04599.minimalEnergy_four_three`, `Papers.arxiv_2102_04599.exact_minimax_spherical_designs`).
  - **Section 3 (Asymptotics and Average-Energy Evidence)**: uniform sphere coordinate Beta density for $p \ge 2$ (`Papers.arxiv_2102_04599.pdf_firstCoord_uniformSphereMeasure`) and projection expectation $\gamma_p$ (`Papers.arxiv_2102_04599.integral_abs_inner_uniformSphereMeasure`), area-regular sphere partition existence for $p \ge 2$ (`Papers.arxiv_2102_04599.exists_areaRegularSpherePartition_euclidDiam_le`, `Papers.arxiv_2102_04599.exists_areaRegularSpherePartition_euclidDiam_le_sharp`), fixed-$p$ asymptotics $\mathcal{E}_{n,p} / n = \gamma_p + O(n^{-1/p})$ (`Papers.arxiv_2102_04599.minimalEnergy_div_asymptotics`), arbitrary-dimension bounds $\sqrt{2/\pi}\,n/\sqrt{p+1} < \mathcal{E}_{n,p} < (\sqrt{5}/2)\,n/\sqrt{p}$ for $1 \le p < n$ (`Papers.arxiv_2102_04599.minimalEnergy_arbitrary_dim_bounds`), and supporting results for the open conjecture `Papers.arxiv_2102_04599.AverageEnergyMonotoneConjecture` (`Papers.arxiv_2102_04599.averageEnergy_two_mul_le`, `Papers.arxiv_2102_04599.averageEnergyMonotoneConjecture_two`, `Papers.arxiv_2102_04599.averageEnergy_three_four_lt_three_three`).
  - **Section 4 ($L^1$-PCA Analysis, Jittered Minimax Sampling, Sobolev Embedding, QMC Error Bounds, Counterexamples, and Example 1 on $S^2$)**: $L^2$-PCA and $L^1$-PCA objectives, collinear best-case characterization, and fixed-$p$ and arbitrary-$p$ $L^1$-PCA bounds (`Papers.arxiv_2102_04599.l2PcaObjective_sq_eq_quadForm`, `Papers.arxiv_2102_04599.l1Pca_collinear_best_case`, `Papers.arxiv_2102_04599.l1Pca_fixed_dim_bounds`, `Papers.arxiv_2102_04599.l1Pca_arbitrary_dim_upper_iff`, `Papers.arxiv_2102_04599.l1Pca_arbitrary_dim_strict_bounds`), probabilistic jittered asymptotic minimaxity (`Papers.arxiv_2102_04599.exists_probabilistic_asymptotic_minimax_design`), spherical Sobolev embedding, worst-case error continuity, and two-sided spherical Sobolev QMC error bounds (`Quadrature.continuousMap_norm_le_const_mul_sphereSobolevNorm`, `Quadrature.continuous_sphereSobolevWceSq`, `Quadrature.brauchart_qmc_jittered_error_bounds`, `Quadrature.exists_jittered_qmc_error_bounds`, `Papers.arxiv_2102_04599.qmc_design_sobolev_error_bounds`, `Papers.arxiv_2102_04599.exists_asymptotic_minimax_qmc_design`, `Papers.arxiv_2102_04599.exists_deterministic_minimax_qmc_nodes`), all seven formalization notes counterexample witnesses (`## Formalization Notes`), and the explicit $m \times m$ equal-area grid on $S^2$, sharp chordal diameter analysis, asymptotic minimaxity, and analytical surface integrals of Example 1 (`Papers.arxiv_2102_04599.isAreaRegularSpherePartition_latLonGridPartition`, `Papers.arxiv_2102_04599.tendsto_latLonGridPartition_asymptotic_minimax`, `Papers.arxiv_2102_04599.integral_toSphere_sq_firstCoord`, `Papers.arxiv_2102_04599.integral_toSphere_inv_norm_sub_ones`, `Papers.arxiv_2102_04599.integral_toSphere_exp_sub`).
- **Allowlisted `PaperLib` megatheorem used**: None.
- **Open Conjecture Formalized as Predicate**:
  - Conjecture 1 (`journal_submission.tex:1118`) is formalized as `Papers.arxiv_2102_04599.AverageEnergyMonotoneConjecture`, stating that $n \mapsto \mathcal{E}_{n,p} / n$ is antitone on $\{n \ge 1\}$ for fixed $p$, together with proofs of all supporting cases noted in the paper ($1 \le n \le p$, $2n$ vs. $n$, $p = 2$, and $(n, p) = (4, 3)$ vs. $(3, 3)$).

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2102_04599.lean` | Umbrella re-exporting all eight paper modules |
| `Papers/arxiv_2102_04599/Defs.lean` | Core energy definitions, discrete hypercube reformulation, orthogonal case ($n \le p$), and 3D cube / triangular-pyramid configurations |
| `Papers/arxiv_2102_04599/PlanarDesign.lean` | Cyclic angle-simplex cosine maximization and complete planar ($p = 2$) minimax spherical designs |
| `Papers/arxiv_2102_04599/LocalMinima.lean` | Smooth sphere-product retraction, first- and second-order local optimality conditions, and active sign-set cardinality bounds |
| `Papers/arxiv_2102_04599/Case3Exclusions.lean` | Exclusion of cardinality-1, 2, 3, and Case-1 cardinality-4 sign sets on $(S^2)^4$, and cube-type identification for cardinality $\ge 5$ |
| `Papers/arxiv_2102_04599/Case3Classification.lean` | Case-2 cardinality-4 triangular-pyramid classification, $\mathcal{E}_{4,3} = \sqrt{5}$, and combined Theorem `exact_minimax_spherical_designs` |
| `Papers/arxiv_2102_04599/Asymptotics.lean` | Uniform sphere coordinate density, area-regular partitions, fixed-$p$ and arbitrary-$p$ asymptotics, and `AverageEnergyMonotoneConjecture` |
| `Papers/arxiv_2102_04599/Applications.lean` | $L^2$-PCA and $L^1$-PCA analysis, probabilistic jittered minimax designs, Sobolev QMC counterexamples, and repaired QMC convergence rates |
| `Papers/arxiv_2102_04599/SphereExample.lean` | $S^2$ equal-height / equal-longitude partition, sharp chordal diameter bounds, asymptotic minimaxity, and analytical surface integrals |
| `PaperLib/NumericalAnalysis/SphericalDesign/SphereSobolevWce.lean` | Shared library module: jittered sampling measures, worst-case spherical Sobolev error, Sobolev embedding into $C(S^d, \mathbb{R})$, continuity, and first-moment node extraction |
| `PaperLib/NumericalAnalysis/SphericalDesign/QmcDesignError.lean` | Shared library module: base case (under standard Lean axioms) ($N = 1$), $S^0$ and $H^2(S^1)$ sharpness counterexamples, and Brauchart–Saff–Sloan–Womersley jittered QMC error bounds |
